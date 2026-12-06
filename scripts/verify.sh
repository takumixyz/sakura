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

if [ -n "${LEAN_EXTRA_ARGS:-}" ]; then
  echo "Error: LEAN_EXTRA_ARGS must be empty for verified runs (got: '${LEAN_EXTRA_ARGS}')." >&2
  exit 2
fi

echo "=== Von Koch RH Equivalence Formalization Verification ==="
echo "Working directory: $(pwd)"
echo "Toolchain: $(cat lean-toolchain)"
lean --version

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
  echo "[1/5] Skipping lake build (--skip-build); verifying .olean artifact freshness..."
  python3 - "${LEAN_FILES[@]}" <<'PY'
import os
import pathlib
import sys

lean_files = sys.argv[1:]
manifest_files = ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]
for mf in manifest_files:
    if not os.path.isfile(mf):
        print(f"STALE BUILD ARTIFACT: required manifest missing: {mf}", file=sys.stderr)
        sys.exit(1)

manifest_mtime = max(os.stat(mf).st_mtime for mf in manifest_files)

def lean_to_olean(lean_path: str) -> str:
    rel = pathlib.PurePosixPath(lean_path).with_suffix(".olean")
    return os.path.join(".lake", "build", "lib", "lean", *rel.parts)

root_olean = os.path.join(".lake", "build", "lib", "lean", "VonKoch.olean")
if not os.path.isfile(root_olean):
    print(f"STALE BUILD ARTIFACT: missing {root_olean}; run without --skip-build.", file=sys.stderr)
    sys.exit(1)

all_lean_mtime = max(os.stat(f).st_mtime for f in lean_files) if lean_files else 0.0
root_mtime = os.stat(root_olean).st_mtime
req_root_mtime = max(manifest_mtime, all_lean_mtime)
if root_mtime < req_root_mtime:
    print(
        f"STALE BUILD ARTIFACT: {root_olean} (mtime={root_mtime:.3f}) is older than sources/manifests (mtime={req_root_mtime:.3f}); run without --skip-build.",
        file=sys.stderr,
    )
    sys.exit(1)

for f in lean_files:
    if not os.path.isfile(f):
        print(f"STALE BUILD ARTIFACT: missing Lean source {f}", file=sys.stderr)
        sys.exit(1)
    olean = lean_to_olean(f)
    if not os.path.isfile(olean):
        print(f"STALE BUILD ARTIFACT: missing {olean} for {f}; run without --skip-build.", file=sys.stderr)
        sys.exit(1)
    olean_mtime = os.stat(olean).st_mtime
    req_mtime = max(os.stat(f).st_mtime, manifest_mtime)
    if olean_mtime < req_mtime:
        print(
            f"STALE BUILD ARTIFACT: {olean} (mtime={olean_mtime:.3f}) is older than {f} or manifests (mtime={req_mtime:.3f}); run without --skip-build.",
            file=sys.stderr,
        )
        sys.exit(1)

print(f"All {len(lean_files)} .olean build artifacts are present and up to date.")
PY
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

-- Kernel type ascriptions guaranteeing unshadowed _root_.RiemannHypothesis/_root_.riemannZeta and exact theorem types for all 10 audited theorems
example : _root_.RiemannHypothesis ↔ VonKoch.KochBound := VonKoch.von_koch_equivalence
example : VonKoch.KochBound → _root_.RiemannHypothesis := VonKoch.von_koch_necessity
example : _root_.RiemannHypothesis → VonKoch.KochBound := VonKoch.von_koch_sufficiency
example : (VonKoch.KochBound ↔ VonKoch.ThetaBound) ∧ (VonKoch.ThetaBound ↔ VonKoch.PsiBound) :=
  VonKoch.von_koch_elementary_equiv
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
    m_dep = re.match(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$", line.strip())
    if m_dep:
        thm = m_dep.group(1)
        axioms = [x.strip() for x in m_dep.group(2).split(",") if x.strip()]
        record_axioms(thm, axioms)
        continue
    m_none = re.match(r"^'([^']+)'\s+does not depend on any axioms\s*$", line.strip())
    if m_none:
        record_axioms(m_none.group(1), [])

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

# Assert exact normalized #check type signatures across all 10 audited theorems
expected_sigs = {
    "VonKoch.von_koch_elementary_equiv":
        "VonKoch.von_koch_elementary_equiv : (VonKoch.KochBound ↔ VonKoch.ThetaBound) ∧ (VonKoch.ThetaBound ↔ VonKoch.PsiBound)",
    "VonKoch.von_koch_necessity":
        "VonKoch.von_koch_necessity : VonKoch.KochBound → RiemannHypothesis",
    "VonKoch.von_koch_sufficiency":
        "VonKoch.von_koch_sufficiency : RiemannHypothesis → VonKoch.KochBound",
    "VonKoch.von_koch_equivalence":
        "VonKoch.von_koch_equivalence : RiemannHypothesis ↔ VonKoch.KochBound",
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
    if stripped.startswith("'") and ("depends on axioms:" in stripped or "does not depend on any axioms" in stripped):
        flush_check_block()
        continue
    m_head = re.match(r"^(VonKoch\.[A-Za-z0-9_']+)\b(.*)$", stripped)
    if m_head and m_head.group(1) in expected_set:
        flush_check_block()
        cur_thm = m_head.group(1)
        cur_lines = [stripped]
    elif cur_thm is not None and stripped:
        cur_lines.append(stripped)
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

print("AXIOM & SIGNATURE AUDIT PASSED: all 10 theorems depend only on standard Lean axioms {propext, Classical.choice, Quot.sound} and exact signatures verified.")
PY

echo ""
echo "[4/5] Running heuristic lexical scan on Lean sources (complementing kernel checks in [2/5]-[3/5])..."
python3 - <<'PY'
import pathlib
import re
import sys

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
                out.append("  ")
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

        # Guillemet-escaped identifiers «...» are atomic tokens outside comments/string bodies (including inside interp_brace)
        if ch == "«":
            out.append(ch)
            i += 1
            while i < n:
                c = src[i]
                out.append(c)
                i += 1
                if c == "»":
                    break
            continue

        prev_char = src[i - 1] if i > 0 else ""
        is_ident_start = not is_ident_char(prev_char)

        # Raw string literal: r#"..."# (Lean 4 requires >= 1 '#')
        if ch == "r" and is_ident_start:
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j > i + 1 and j < n and src[j] == '"':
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
        if ch in ("s", "m", "f") and is_ident_start and i + 2 < n and nxt == "!" and src[i + 2] == '"':
            str_stack.append(("interp_str", None))
            out.append("   ")
            i += 3
            continue

        if ch == "'" and is_ident_start and i + 3 < n and nxt == "\\" and src[i + 3] == "'":
            out.append("    ")
            i += 4
            continue
        if ch == "'" and is_ident_start and i + 2 < n and src[i + 2] == "'" and nxt not in ("\n", "\\"):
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

FORBIDDEN = (
    "sorry|admit|axiom|sorryAx|unsafe|implemented_by|native_decide|partial|"
    "csimp|ofReduceBool|trustCompiler|opaque|extern|set_option|nlinarith|"
    "ring_nf|macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat|"
    "initialize|builtin_initialize"
)
pattern = re.compile(
    rf"(?:«\s*(?:{FORBIDDEN})\s*»|(?<![A-Za-z0-9_'₀₁₂₃₄₅₆₇₈₉])({FORBIDDEN})(?![A-Za-z0-9_'₀₁₂₃₄₅₆₇₈₉]))"
)

files = sorted(pathlib.Path("VonKoch").rglob("*.lean")) + [pathlib.Path("VonKoch.lean")]
hits = []
for p in files:
    raw = p.read_text(encoding="utf-8")
    stripped = strip_lean_comments_and_strings(raw)
    for lineno, line in enumerate(stripped.splitlines(), 1):
        for m in pattern.finditer(line):
            tok = m.group(1) or m.group(0)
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
