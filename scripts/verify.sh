#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

SKIP_BUILD=0
CLEAN_BUILD=0
for arg in "$@"; do
  case "$arg" in
    --skip-build)
      SKIP_BUILD=1
      ;;
    --clean)
      CLEAN_BUILD=1
      ;;
    *)
      echo "Unknown argument: $arg" >&2
      echo "Usage: $0 [--clean] [--skip-build]" >&2
      exit 2
      ;;
  esac
done

if [ "$CLEAN_BUILD" -eq 1 ] && [ "$SKIP_BUILD" -eq 1 ]; then
  echo "Error: --clean and --skip-build cannot be used together." >&2
  echo "Usage: $0 [--clean] [--skip-build]" >&2
  exit 2
fi

if [ -n "${LAKE_EXTRA_ARGS:-}" ]; then
  echo "Error: LAKE_EXTRA_ARGS must be empty for verified runs (got: '${LAKE_EXTRA_ARGS}')." >&2
  exit 2
fi

if [ -n "${LEAN_EXTRA_ARGS:-}" ]; then
  echo "Error: LEAN_EXTRA_ARGS must be empty for verified runs (got: '${LEAN_EXTRA_ARGS}')." >&2
  exit 2
fi

if [ -n "${ELAN_TOOLCHAIN:-}" ]; then
  echo "Error: ELAN_TOOLCHAIN must be empty for verified runs (got: '${ELAN_TOOLCHAIN}')." >&2
  exit 2
fi

echo "=== Von Koch RH Equivalence Formalization Verification ==="
echo "Working directory: $(pwd)"
echo "Toolchain: $(cat lean-toolchain)"
EXPECTED_TOOLCHAIN="$(tr -d '[:space:]' < lean-toolchain)"
EXPECTED_VERSION="${EXPECTED_TOOLCHAIN##*:}"
EXPECTED_VERSION="${EXPECTED_VERSION#v}"
ACTUAL_LEAN_VERSION="$(lake env lean --version)"
echo "$ACTUAL_LEAN_VERSION"
if [ -z "$EXPECTED_VERSION" ]; then
  echo "Error: failed to parse expected version from lean-toolchain ('$EXPECTED_TOOLCHAIN')." >&2
  exit 2
fi
case " $ACTUAL_LEAN_VERSION " in
  *"(version ${EXPECTED_VERSION}"[!0-9A-Za-z.+_-]*)
    ;;
  *)
    echo "Error: lake env lean --version ('$ACTUAL_LEAN_VERSION') does not match lean-toolchain version '$EXPECTED_VERSION' (from '$EXPECTED_TOOLCHAIN')." >&2
    exit 2
    ;;
esac

if [ "$CLEAN_BUILD" -eq 1 ]; then
  echo ""
  echo "[0/5] Cleaning cached VonKoch build outputs (--clean)..."
  rm -rf .lake/build/lib/lean/VonKoch* .lake/build/ir/VonKoch*
fi

LEAN_FILES=()
while IFS= read -r f; do
  LEAN_FILES+=("$f")
done < <(find VonKoch -name '*.lean' | LC_ALL=C sort)
LEAN_FILES+=("VonKoch.lean")

if [ "$SKIP_BUILD" -eq 0 ]; then
  echo ""
  echo "[1/5] Building entire project..."
  lake build VonKoch
else
  echo ""
  echo "[1/5] Skipping lake build (--skip-build); verifying content-hash artifact freshness via lake build --no-build..."
  if ! lake build --no-build VonKoch; then
    echo "STALE BUILD ARTIFACT: lake build --no-build VonKoch reported out-of-date or missing targets; run without --skip-build." >&2
    exit 1
  fi
  for f in "${LEAN_FILES[@]}"; do
    olean=".lake/build/lib/lean/${f%.lean}.olean"
    if [ ! -f "$olean" ]; then
      echo "STALE BUILD ARTIFACT: missing $olean for $f; run without --skip-build." >&2
      exit 1
    fi
  done
  echo "All ${#LEAN_FILES[@]} .olean build artifacts are present and content-hash up to date."
fi

echo ""
echo "[2/5] Checking all ${#LEAN_FILES[@]} Lean modules with -DwarningAsError=true..."
for f in "${LEAN_FILES[@]}"; do
  lake env lean -DwarningAsError=true "$f"
done
echo "Zero warnings across all ${#LEAN_FILES[@]} files."

echo ""
echo "[3/5] Auditing axioms for all public theorems..."
AXIOM_LOG="$(mktemp)"
trap 'rm -f "$AXIOM_LOG"' EXIT

lake env lean --stdin <<'EOF' > "$AXIOM_LOG"
import VonKoch

-- Kernel definitional-unfolding checks for core predicates and definitions
example : @VonKoch.piReal = fun (x : ℝ) => (_root_.Nat.primeCounting ⌊x⌋₊ : ℝ) := rfl
example : @VonKoch.Li = fun (x : ℝ) => ∫ t in (2 : ℝ)..x, (_root_.Real.log t)⁻¹ := rfl
example : VonKoch.KochBound = (∃ C > 0, ∀ x : ℝ, 2 ≤ x → |VonKoch.piReal x - VonKoch.Li x| ≤ C * _root_.Real.sqrt x * _root_.Real.log x) := rfl
example : VonKoch.ThetaBound = (∃ K > 0, ∀ x : ℝ, 2 ≤ x → |_root_.Chebyshev.theta x - x| ≤ K * _root_.Real.sqrt x * (_root_.Real.log x) ^ 2) := rfl
example : VonKoch.PsiBound = (∃ M > 0, ∀ x : ℝ, 2 ≤ x → |_root_.Chebyshev.psi x - x| ≤ M * _root_.Real.sqrt x * (_root_.Real.log x) ^ 2) := rfl

-- Kernel type ascriptions guaranteeing unshadowed _root_.RiemannHypothesis/_root_.riemannZeta and exact theorem types for all 14 audited theorems
example : _root_.RiemannHypothesis ↔ VonKoch.KochBound := VonKoch.von_koch_equivalence
example : VonKoch.KochBound → _root_.RiemannHypothesis := VonKoch.von_koch_necessity
example : _root_.RiemannHypothesis → VonKoch.KochBound := VonKoch.von_koch_sufficiency
example : (VonKoch.KochBound ↔ VonKoch.ThetaBound) ∧ (VonKoch.ThetaBound ↔ VonKoch.PsiBound) :=
  VonKoch.von_koch_elementary_equiv
example :
    _root_.RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
      |_root_.Chebyshev.psi x - x| ≤ 1000 * _root_.Real.sqrt x * (_root_.Real.log x) ^ 2 :=
  VonKoch.von_koch_explicit_psi
example :
    _root_.RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
      |_root_.Chebyshev.theta x - x| ≤ 1003 * _root_.Real.sqrt x * (_root_.Real.log x) ^ 2 :=
  VonKoch.von_koch_explicit_theta
example :
    _root_.RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
      |VonKoch.piReal x - VonKoch.Li x| ≤ 4000 * _root_.Real.sqrt x * _root_.Real.log x :=
  VonKoch.von_koch_explicit
example :
    ∀ {z : ℂ}, 0 < z.re → z.re < 1 → |z.im| ≤ 7 / 4 → _root_.riemannZeta z ≠ 0 :=
  @VonKoch.riemannZeta_ne_zero_of_im_le_seven_fourths
example :
    ∃ A > 0, ∀ T : ℝ, 2 ≤ T →
      (∑ ρ ∈ (VonKoch.zetaNontrivialZerosUpTo T).filter (fun ρ => 0 < ρ.im),
        (VonKoch.zetaZeroMult ρ : ℝ)) ≤ A * T * Real.log T :=
  VonKoch.zero_count_bound_unconditional
example : _root_.RiemannHypothesis → VonKoch.PsiBound :=
  VonKoch.psiBound_of_riemannHypothesis
example : _root_.RiemannHypothesis → VonKoch.KochBound :=
  VonKoch.kochBound_of_riemannHypothesis
example : ∀ {x : ℝ}, (¬ ∃ n : ℕ, (x : ℂ) = -2 * ((n : ℂ) + 1)) → _root_.riemannZeta (x : ℂ) ≠ 0 :=
  @VonKoch.riemannZeta_ne_zero_of_real
example :
    ∃ C₆ > 0, ∀ t : ℝ,
      _root_.riemannZeta (-(1 / 4 : ℝ) + Complex.I * t) ≠ 0 ∧
      ‖logDeriv _root_.riemannZeta (-(1 / 4 : ℝ) + Complex.I * t)‖ ≤ C₆ * Real.log (|t| + 10) :=
  VonKoch.logDeriv_zeta_bound_neg_quarter
example :
    ∃ C_err > 0, ∀ (k : ℕ), 2 ≤ k → ∃ T ∈ Set.Icc (k : ℝ) (k + 1),
      (∀ ρ ∈ VonKoch.zetaNontrivialZerosUpTo ((k : ℝ) + 2), |ρ.im| ≠ T) ∧
      ∀ y : ℝ, 2 ≤ y → y ^ 2 ≤ k →
        ‖(VonKoch.psi1 y : ℂ) - ((y : ℂ) ^ 2 / 2 + (-deriv _root_.riemannZeta 0 / _root_.riemannZeta 0) * (y : ℂ) -
          ∑ ρ ∈ VonKoch.zetaNontrivialZerosUpTo T,
            (VonKoch.zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤ C_err * y :=
  VonKoch.psi1_explicit_formula

#check VonKoch.von_koch_elementary_equiv
#check VonKoch.von_koch_necessity
#check VonKoch.von_koch_sufficiency
#check VonKoch.von_koch_equivalence
#check VonKoch.von_koch_explicit_psi
#check VonKoch.von_koch_explicit_theta
#check VonKoch.von_koch_explicit
#check VonKoch.riemannZeta_ne_zero_of_im_le_seven_fourths
#check VonKoch.zero_count_bound_unconditional
#check VonKoch.psiBound_of_riemannHypothesis
#check VonKoch.kochBound_of_riemannHypothesis
#check VonKoch.riemannZeta_ne_zero_of_real
#check VonKoch.logDeriv_zeta_bound_neg_quarter
#check VonKoch.psi1_explicit_formula

#print axioms VonKoch.von_koch_elementary_equiv
#print axioms VonKoch.von_koch_necessity
#print axioms VonKoch.von_koch_sufficiency
#print axioms VonKoch.von_koch_equivalence
#print axioms VonKoch.von_koch_explicit_psi
#print axioms VonKoch.von_koch_explicit_theta
#print axioms VonKoch.von_koch_explicit
#print axioms VonKoch.riemannZeta_ne_zero_of_im_le_seven_fourths
#print axioms VonKoch.zero_count_bound_unconditional
#print axioms VonKoch.psiBound_of_riemannHypothesis
#print axioms VonKoch.kochBound_of_riemannHypothesis
#print axioms VonKoch.riemannZeta_ne_zero_of_real
#print axioms VonKoch.logDeriv_zeta_bound_neg_quarter
#print axioms VonKoch.psi1_explicit_formula
EOF

cat "$AXIOM_LOG"

python3 - "$AXIOM_LOG" <<'PY'
import re
import sys

log_path = sys.argv[1]
with open(log_path, "r", encoding="utf-8") as f:
    text = f.read()

expected = [
    "VonKoch.von_koch_elementary_equiv",
    "VonKoch.von_koch_necessity",
    "VonKoch.von_koch_sufficiency",
    "VonKoch.von_koch_equivalence",
    "VonKoch.von_koch_explicit_psi",
    "VonKoch.von_koch_explicit_theta",
    "VonKoch.von_koch_explicit",
    "VonKoch.riemannZeta_ne_zero_of_im_le_seven_fourths",
    "VonKoch.zero_count_bound_unconditional",
    "VonKoch.psiBound_of_riemannHypothesis",
    "VonKoch.kochBound_of_riemannHypothesis",
    "VonKoch.riemannZeta_ne_zero_of_real",
    "VonKoch.logDeriv_zeta_bound_neg_quarter",
    "VonKoch.psi1_explicit_formula",
]
allowed = {"propext", "Classical.choice", "Quot.sound"}

expected_set = set(expected)
found = {}
errors = []

def record_axioms(thm: str, axioms: list) -> None:
    if thm not in expected_set:
        errors.append(f"Unexpected '#print axioms' output for {thm}")
        return
    if thm in found:
        errors.append(f"Duplicate '#print axioms' output for {thm}")
        return
    found[thm] = axioms

for line in text.splitlines():
    stripped = line.strip()
    if not stripped:
        continue
    m_dep = re.match(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$", stripped)
    if m_dep:
        thm = m_dep.group(1)
        axioms = [x.strip() for x in m_dep.group(2).split(",") if x.strip()]
        record_axioms(thm, axioms)
        continue
    m_none = re.match(r"^'([^']+)'\s+does not depend on any axioms\s*$", stripped)
    if m_none:
        record_axioms(m_none.group(1), [])
        continue
    if "depends on axioms:" in stripped or "does not depend on any axioms" in stripped:
        errors.append(f"Unrecognized '#print axioms' output line: {stripped}")

for thm in expected:
    if thm not in found:
        errors.append(f"Missing '#print axioms' output for {thm}")
        continue
    disallowed = [ax for ax in found[thm] if ax not in allowed]
    if disallowed:
        errors.append(f"{thm} uses disallowed axioms: {disallowed}")

if errors:
    for err in errors:
        print(f"AXIOM AUDIT FAILED: {err}", file=sys.stderr)
    sys.exit(1)

# Assert exact normalized #check type signatures across all 14 audited theorems
expected_sigs = {
    "VonKoch.von_koch_elementary_equiv":
        "VonKoch.von_koch_elementary_equiv : (VonKoch.KochBound ↔ VonKoch.ThetaBound) ∧ (VonKoch.ThetaBound ↔ VonKoch.PsiBound)",
    "VonKoch.von_koch_necessity":
        "VonKoch.von_koch_necessity : VonKoch.KochBound → RiemannHypothesis",
    "VonKoch.von_koch_sufficiency":
        "VonKoch.von_koch_sufficiency : RiemannHypothesis → VonKoch.KochBound",
    "VonKoch.von_koch_equivalence":
        "VonKoch.von_koch_equivalence : RiemannHypothesis ↔ VonKoch.KochBound",
    "VonKoch.von_koch_explicit_psi":
        "VonKoch.von_koch_explicit_psi : RiemannHypothesis → ∀ (x : ℝ), 2 ≤ x → |Chebyshev.psi x - x| ≤ 1000 * √x * Real.log x ^ 2",
    "VonKoch.von_koch_explicit_theta":
        "VonKoch.von_koch_explicit_theta : RiemannHypothesis → ∀ (x : ℝ), 2 ≤ x → |Chebyshev.theta x - x| ≤ 1003 * √x * Real.log x ^ 2",
    "VonKoch.von_koch_explicit":
        "VonKoch.von_koch_explicit : RiemannHypothesis → ∀ (x : ℝ), 2 ≤ x → |VonKoch.piReal x - VonKoch.Li x| ≤ 4000 * √x * Real.log x",
    "VonKoch.riemannZeta_ne_zero_of_im_le_seven_fourths":
        "VonKoch.riemannZeta_ne_zero_of_im_le_seven_fourths {z : ℂ} (hre0 : 0 < z.re) (hre1 : z.re < 1) (him : |z.im| ≤ 7 / 4) : riemannZeta z ≠ 0",
    "VonKoch.zero_count_bound_unconditional":
        "VonKoch.zero_count_bound_unconditional : ∃ A > 0, ∀ (T : ℝ), 2 ≤ T → ∑ ρ ∈ VonKoch.zetaNontrivialZerosUpTo T with 0 < ρ.im, ↑(VonKoch.zetaZeroMult ρ) ≤ A * T * Real.log T",
    "VonKoch.psiBound_of_riemannHypothesis":
        "VonKoch.psiBound_of_riemannHypothesis (hRH : RiemannHypothesis) : VonKoch.PsiBound",
    "VonKoch.kochBound_of_riemannHypothesis":
        "VonKoch.kochBound_of_riemannHypothesis (hRH : RiemannHypothesis) : VonKoch.KochBound",
    "VonKoch.riemannZeta_ne_zero_of_real":
        "VonKoch.riemannZeta_ne_zero_of_real {x : ℝ} (hnot_triv : ¬∃ n, ↑x = -2 * (↑n + 1)) : riemannZeta ↑x ≠ 0",
    "VonKoch.logDeriv_zeta_bound_neg_quarter":
        "VonKoch.logDeriv_zeta_bound_neg_quarter : ∃ C₆ > 0, ∀ (t : ℝ), riemannZeta (-↑(1 / 4) + Complex.I * ↑t) ≠ 0 ∧ ‖logDeriv riemannZeta (-↑(1 / 4) + Complex.I * ↑t)‖ ≤ C₆ * Real.log (|t| + 10)",
    "VonKoch.psi1_explicit_formula":
        "VonKoch.psi1_explicit_formula : ∃ C_err > 0, ∀ (k : ℕ), 2 ≤ k → ∃ T ∈ Set.Icc (↑k) (↑k + 1), (∀ ρ ∈ VonKoch.zetaNontrivialZerosUpTo (↑k + 2), |ρ.im| ≠ T) ∧ ∀ (y : ℝ), 2 ≤ y → y ^ 2 ≤ ↑k → ‖↑(VonKoch.psi1 y) - (↑y ^ 2 / 2 + -deriv riemannZeta 0 / riemannZeta 0 * ↑y - ∑ ρ ∈ VonKoch.zetaNontrivialZerosUpTo T, ↑(VonKoch.zetaZeroMult ρ) * ↑y ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤ C_err * y",
}

check_blocks = {}
cur_thm = None
cur_lines = []
sig_errors = []

def flush_check_block() -> None:
    global cur_thm, cur_lines
    if cur_thm is not None:
        if cur_thm in check_blocks:
            sig_errors.append(f"Duplicate '#check' output for {cur_thm}")
        else:
            check_blocks[cur_thm] = " ".join(cur_lines)
        cur_thm = None
        cur_lines = []

for raw_line in text.splitlines():
    stripped = raw_line.strip()
    if not stripped:
        continue
    if stripped.startswith("'") and ("depends on axioms:" in stripped or "does not depend on any axioms" in stripped):
        m_ax_thm = re.match(r"^'([^']+)'", stripped)
        if not m_ax_thm or m_ax_thm.group(1) not in expected_set:
            sig_errors.append(f"Unexpected axiom line in #check audit: {stripped}")
        flush_check_block()
        continue
    if not raw_line[:1].isspace():
        m_head = re.match(r"^@?(VonKoch\.[A-Za-z0-9_']+)\b(.*)$", stripped)
        if m_head:
            thm = m_head.group(1)
            flush_check_block()
            if thm in expected_set:
                cur_thm = thm
                cur_lines = [stripped]
            else:
                sig_errors.append(f"Unexpected '#check' header for {thm}: {stripped}")
        elif cur_thm is not None:
            cur_lines.append(stripped)
        else:
            sig_errors.append(f"Unexpected untracked line in #check audit: {stripped}")
    else:
        if cur_thm is not None:
            cur_lines.append(stripped)
        else:
            sig_errors.append(f"Unexpected untracked continuation line in #check audit: {stripped}")
flush_check_block()

for thm, exp_sig in expected_sigs.items():
    sig = re.sub(r"\s+", " ", check_blocks.get(thm, "")).strip()
    if not sig:
        sig_errors.append(f"Missing '#check' signature output for {thm}")
        continue
    if sig != exp_sig:
        sig_errors.append(f"{thm} signature mismatch:\n  expected: {exp_sig}\n  got:      {sig}")

if sig_errors:
    for err in sig_errors:
        print(f"SIGNATURE AUDIT FAILED: {err}", file=sys.stderr)
    sys.exit(1)

print("AXIOM & SIGNATURE AUDIT PASSED: all 14 theorems depend only on standard Lean axioms {propext, Classical.choice, Quot.sound} and exact signatures verified.")
PY

echo ""
echo "[4/5] Running heuristic lexical scan on Lean sources (complementing kernel checks in [2/5]-[3/5])..."
python3 - <<'PY'
import pathlib
import re
import sys

FORBIDDEN = (
    "sorry|admit|axiom|sorryAx|unsafe|implemented_by|native_decide|partial|"
    "csimp|ofReduceBool|trustCompiler|opaque|extern|set_option|nlinarith|"
    "ring_nf|macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat|"
    "initialize|builtin_initialize|run_cmd|run_elab|run_meta|by_elab|"
    "notation|infix|infixl|infixr|prefix|postfix"
)

def strip_lean_comments_and_strings(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    block_depth = 0
    # Stack entries:
    #   ("plain", None) for normal "..."
    #   ("interp_str", None) for interpolated "..." / ...}... inside s!"...", m!"...", f!"..."
    #   ("interp_brace", depth) for {...} expression inside an interpolated string
    str_stack = []

    def is_ident_char(c: str) -> bool:
        return bool(c) and (c.isalnum() or c in "_'₀₁₂₃₄₅₆₇₈₉")

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if str_stack and str_stack[-1][0] in ("plain", "interp_str"):
            mode = str_stack[-1][0]
            if ch == "\\" and i + 1 < n:
                out.append(" \n" if src[i + 1] == "\n" else "  ")
                i += 2
            elif mode == "interp_str" and ch == "{":
                str_stack.append(["interp_brace", 1])
                out.append(" ")
                i += 1
            elif ch == '"':
                str_stack.pop()
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        # Guillemet-escaped identifiers «...» are atomic tokens outside comments/string bodies (including inside interp_brace)
        if ch == "«":
            j = i + 1
            while j < n and src[j] != "»":
                j += 1
            if j < n and src[j] == "»":
                inner = src[i + 1 : j]
                if re.fullmatch(FORBIDDEN, inner.strip()):
                    out.append(f"«{inner}»")
                else:
                    newlines = "\n" * inner.count("\n")
                    out.append(f" «_» {newlines}")
                i = j + 1
            else:
                out.append(ch)
                i += 1
            continue

        if str_stack and str_stack[-1][0] == "interp_brace":
            if ch == "{":
                str_stack[-1][1] += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                str_stack[-1][1] -= 1
                out.append(" ")
                i += 1
                if str_stack[-1][1] == 0:
                    str_stack.pop()
                continue

        prev_char = src[i - 1] if i > 0 else ""
        is_ident_start = not is_ident_char(prev_char) and prev_char != "."

        # Raw string literal: r"..." or r#"..."# (0 or more '#')
        if ch == "r" and is_ident_start:
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j >= i + 1 and j < n and src[j] == '"':
                hashes = "#" * (j - (i + 1))
                end_delim = '"' + hashes
                k = j + 1
                out.append(" " * (k - i))
                found = False
                while k < n:
                    if src.startswith(end_delim, k):
                        out.append(" " * len(end_delim))
                        i = k + len(end_delim)
                        found = True
                        break
                    out.append("\n" if src[k] == "\n" else " ")
                    k += 1
                if not found:
                    i = n
                continue

        # Interpolated string literal: s!"...", m!"...", f!"..."
        # Skip optional whitespace and Lean comments (--...\n, nested /-...-/) between ! and '"'
        if ch in ("s", "m", "f") and is_ident_start and nxt == "!":
            j = i + 2
            while j < n:
                if src[j] in (" ", "\t", "\r", "\n"):
                    j += 1
                elif src[j : j + 2] == "--":
                    j += 2
                    while j < n and src[j] != "\n":
                        j += 1
                elif src[j : j + 2] == "/-":
                    depth = 1
                    j += 2
                    while j < n and depth > 0:
                        if src[j : j + 2] == "/-":
                            depth += 1
                            j += 2
                        elif src[j : j + 2] == "-/":
                            depth -= 1
                            j += 2
                        else:
                            j += 1
                else:
                    break
            if j < n and src[j] == '"':
                str_stack.append(("interp_str", None))
                for k in range(i, j + 1):
                    out.append("\n" if src[k] == "\n" else " ")
                i = j + 1
                continue

        # Char literals: '\xHH', '\uHHHH', '\c', or 'c'
        if ch == "'" and is_ident_start:
            if (
                i + 5 < n
                and nxt == "\\"
                and src[i + 2] == "x"
                and all(c in "0123456789abcdefABCDEF" for c in src[i + 3 : i + 5])
                and src[i + 5] == "'"
            ):
                out.append("      ")
                i += 6
                continue
            if (
                i + 7 < n
                and nxt == "\\"
                and src[i + 2] == "u"
                and all(c in "0123456789abcdefABCDEF" for c in src[i + 3 : i + 7])
                and src[i + 7] == "'"
            ):
                out.append("        ")
                i += 8
                continue
            if i + 3 < n and nxt == "\\" and src[i + 3] == "'" and src[i + 2] != "\n":
                out.append("    ")
                i += 4
                continue
            if i + 2 < n and src[i + 2] == "'" and nxt not in ("\n", "\\"):
                out.append("   ")
                i += 3
                continue
        if ch == '"':
            str_stack.append(("plain", None))
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)

pattern = re.compile(
    rf"(?:«\s*(?:{FORBIDDEN})\s*»"
    rf"|(?<![\w'₀-₉])({FORBIDDEN})(?![\w'₀-₉])"
    rf"|#eval(?![\w'₀-₉])"
    rf"|@\[[^\]]*\binit\b(?![\w'₀-₉]))"
)

files = sorted(pathlib.Path("VonKoch").rglob("*.lean")) + [pathlib.Path("VonKoch.lean")]
hits = []
for p in files:
    raw = p.read_text(encoding="utf-8")
    stripped = strip_lean_comments_and_strings(raw)
    for m in pattern.finditer(stripped):
        lineno = stripped.count("\n", 0, m.start()) + 1
        tok = re.sub(r"\s+", " ", (m.group(1) or m.group(0))).strip()
        hits.append(f"{p}:{lineno}: forbidden token '{tok}'")

if hits:
    for h in hits:
        print(f"CHEAT SCAN FAILED: {h}", file=sys.stderr)
    sys.exit(1)

print(f"CHEAT SCAN PASSED (heuristic lexical scan): {len(files)} Lean files clean (0 forbidden tokens).")
PY

echo ""
echo "[5/5] Generating SHA-256 checksums for independent/baseline verification..."
if command -v sha256sum >/dev/null 2>&1; then
  SHA_CMD="sha256sum"
elif command -v shasum >/dev/null 2>&1; then
  SHA_CMD="shasum -a 256"
else
  echo "Neither sha256sum nor shasum found" >&2
  exit 1
fi

$SHA_CMD "${LEAN_FILES[@]}" lean-toolchain lakefile.toml lake-manifest.json
echo ""
echo "Verification complete."
