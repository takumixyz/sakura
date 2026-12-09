# A Local-Analytic Formalization of Helge von Koch's Equivalence in Lean 4

An **unconditional** machine-checked formalization, **free of custom axioms**, in Lean 4 and Mathlib of **Helge von Koch's Equivalence Theorem** (combining von Koch's 1901 $\mathrm{RH} \implies O(\sqrt{x}\ln x)$ implication with the classical Mellin/Landau converse):

$$\mathrm{RH} \iff \exists C > 0,\ \forall x \ge 2,\ |\pi(x) - \operatorname{Li}(x)| \le C \sqrt{x} \ln x.$$

Both directions (**necessity** $\mathrm{KochBound} \implies \mathrm{RH}$ and **sufficiency** $\mathrm{RH} \implies \mathrm{KochBound}$) are proved unconditionally from Mathlib's definitions of `riemannZeta`, `RiemannHypothesis`, `Nat.primeCounting`, `Chebyshev.theta`, and `Chebyshev.psi`, without custom axioms, hypotheses, `sorry`, or `admit`.

## Top-Level Unconditional Theorems (`VonKoch.lean`)

```lean
theorem VonKoch.von_koch_elementary_equiv :
    (VonKoch.KochBound ↔ VonKoch.ThetaBound) ∧ (VonKoch.ThetaBound ↔ VonKoch.PsiBound)

theorem VonKoch.von_koch_necessity :
    VonKoch.KochBound → RiemannHypothesis

theorem VonKoch.von_koch_sufficiency :
    RiemannHypothesis → VonKoch.KochBound

theorem VonKoch.von_koch_equivalence :
    RiemannHypothesis ↔ VonKoch.KochBound
```

Core predicates in `VonKoch/Defs.lean`:

- `piReal (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)`
- `Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹`
- `KochBound : Prop := ∃ C > 0, ∀ x : ℝ, 2 ≤ x → |piReal x - Li x| ≤ C * Real.sqrt x * Real.log x`
- `ThetaBound : Prop := ∃ K > 0, ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2`
- `PsiBound : Prop := ∃ M > 0, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ M * Real.sqrt x * (Real.log x) ^ 2`

## Toolchain & Verification Summary

- **Package Version (`lakefile.toml`)**: `1.0.0` (Zenodo archive DOI `10.5281/zenodo.24963291`, LF line endings enforced via `.gitattributes`)
- **Lean Toolchain**: `leanprover/lean4:v4.37.0-rc2` (`Lake version 5.0.0-src+97c12b4`)
- **Mathlib Commit**: `0c9743b742bce5484695aad72d336732b36bdd54` (pinned explicitly in `lakefile.toml` and `lake-manifest.json`; `VonKoch/AbelSummation.lean` is rebased onto `Mathlib.NumberTheory.AbelSummation`, with zero manual `Finset.induction_on` loops across all 10 modules)
- **GitHub Actions CI (`.github/workflows/lean_action_ci.yml`, `ubuntu-latest`, verified Runs `47750210792` on `df189588` and `47985334369` on `1d7db425`)**: `leanprover/lean-action@v1` (`LEAN_NUM_THREADS: "1"`) passes with `build-args: VonKoch` atop the pinned Mathlib `.olean` cache, **`leanchecker: true`** (`leanchecker-args: VonKoch` full-environment kernel replay), **`axiom-audit: true`** (`517` declarations audited in `[propext, Classical.choice, Quot.sound]`), and `bash scripts/verify.sh` (`[1/5]`–`[5/5]`).
- **Strict Compiler Check (`lake env lean -DwarningAsError=true`)**: Passed on all 10 `.lean` files with **0 errors, 0 warnings** (`Zero warnings across all 10 files.`, `exit 0`), and **146/146 (100%)** public declarations carry docstrings.
- **Axiom & Signature Audit (`[3/5]`: 5 kernel `rfl` unfolding checks + 10 kernel `example` ascriptions + duplicate-free `#check` & `#print axioms`)**: Verifies the **10** exported `VonKoch.*` key theorems and their transitive dependencies (complementing CI's `leanchecker: true` and `axiom-audit: true` over `517` declarations). All **10** key exported theorems depend solely on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]` (and `piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound` unfold definitionally via `rfl`):
  - `VonKoch.von_koch_elementary_equiv`
  - `VonKoch.von_koch_necessity`
  - `VonKoch.von_koch_sufficiency`
  - `VonKoch.von_koch_equivalence`
  - `VonKoch.zero_count_bound_unconditional`
  - `VonKoch.psiBound_of_riemannHypothesis`
  - `VonKoch.kochBound_of_riemannHypothesis`
  - `VonKoch.riemannZeta_ne_zero_of_real`
  - `VonKoch.logDeriv_zeta_bound_neg_quarter`
  - `VonKoch.psi1_explicit_formula`
- **Heuristic Lexical Cheat-Scan (`[4/5]`)**: Complementing the kernel checks in `[2/5]`–`[3/5]`, the comment-, string- (including raw `r"..."` / `r#"..."#` with `>= 0` `#` and interpolated `s!"..."` / `m!"..."` / `f!"..."` with optional whitespace and Lean comments before `"`), char-literal- (including `\xHH` and `\uHHHH` escapes), and guillemet-safe (`«...»` preserving forbidden keywords verbatim while neutralizing benign multi-word identifiers) Python heuristic scanner in `scripts/verify.sh` reports **0 hits** for `sorry`, `admit`, `axiom`, `sorryAx`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `csimp`, `ofReduceBool`, `trustCompiler`, `opaque`, `extern`, `set_option`, `nlinarith`, `ring_nf`, `macro`, `macro_rules`, `elab`, `elab_rules`, `syntax`, `declare_syntax_cat`, `initialize`, `builtin_initialize`, `run_cmd`, `run_elab`, `run_meta`, `by_elab`, `notation`, `infix`, `infixl`, `infixr`, `prefix`, `postfix`, `#eval`, `@[...init...]`, and guillemet-escaped forbidden keywords across all 10 `.lean` files.

## Module Architecture

| Module | LOC | Bytes | Decls (Pub / Total) | Docstrings | Summary |
|---|---:|---:|---|---|---|
| `VonKoch/Defs.lean` | 149 | 7,053 | `15 / 15` (`0/10/5`) | `15/15` | Definitions of `piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound`, derivative of `Li`, shared `ofReal_cpow` helpers |
| `VonKoch/AbelSummation.lean` | 477 | 27,450 | `17 / 22` (`8/9/0` pub, `5` priv) | `17/17` | Bidirectional Abel/Stieltjes summation equivalences between `KochBound`, `ThetaBound`, and `PsiBound` (rebased onto `Mathlib.NumberTheory.AbelSummation`) |
| `VonKoch/MellinTransform.lean` | 450 | 26,010 | `7 / 11` (`4/2/1` pub, `4` priv) | `7/7` | Mellin transform identity relating `ψ(x)` to `-(ζ'/ζ)(s)` and holomorphic continuation to `Re(s) > 1/2` |
| `VonKoch/Necessity.lean` | 270 | 14,624 | `8 / 11` (`3/3/2` pub, `3` priv) | `8/8` | Unconditional zero-freeness on `Re(s) > 1/2`, functional-equation reflection, and `KochBound → RH` |
| `VonKoch/EulerMaclaurinZeta.lean` | 905 | 48,265 | `35 / 44` (`17/14/4` pub, `9` priv) | `35/35` | Periodic Bernoulli kernel `P₂`, Euler–Maclaurin continuation of `(s - 1)ζ(s)`, and `Re(s) = 2` lower bounds |
| `VonKoch/RectResidue.lean` | 633 | 34,682 | `10 / 18` (`2/7/1` pub, `8` priv) | `10/10` | Counterclockwise rectangular contour integration and finite-pole residue theorem (`rectIntegral`) |
| `VonKoch/SmoothedPerron.lean` | 764 | 42,202 | `9 / 22` (`6/1/2` pub, `13` priv) | `9/9` | Smoothed Perron kernel `y^(s+1)/(s(s+1))` and contour representation for the integrated `ψ₁(x)` |
| `VonKoch/ZeroCountAndLogDeriv.lean` | 2,209 | 132,677 | `27 / 53` (`10/13/4` pub, `26` priv) | `27/27` | Euler–Maclaurin real-axis non-vanishing, wider strip bound, Jensen zero-count bound `N(T) = O(T log T)`, local Blaschke/Borel–Carathéodory `ζ'/ζ` bounds, and unconditional `Re(s) = -1/4` bound |
| `VonKoch/Sufficiency.lean` | 1,862 | 117,532 | `14 / 52` (`3/5/6` pub, `38` priv) | `14/14` | Unconditional finite-height explicit formula (`psi1_explicit_formula`), Stieltjes zero-sum bound under `RH`, and `RH → KochBound` |
| `VonKoch.lean` | 37 | 1,464 | `4 / 4` (`4/0/0`) | `4/4` | Public top-level re-exports (`von_koch_elementary_equiv`, `von_koch_necessity`, `von_koch_sufficiency`, `von_koch_equivalence`) |
| **Total** | **7,756** | **451,959** | **146 / 252** (`57` thm / `170` lem [`64` pub, `106` priv] / `25` def) | **146/146 (100%)** | **10 modules, 0 `Finset.induction_on` loops, 0 warnings, `leanchecker` + `axiom-audit` (517 decls) passed** |

## Reproducible Verification

Fetch prebuilt Mathlib `.olean` caches and run the full clean verification suite:

```bash
lake exe cache get && bash scripts/verify.sh --clean
```

Alternatively, run `bash scripts/verify.sh --skip-build` after `lake build VonKoch` (passing `--clean --skip-build`, non-empty `LAKE_EXTRA_ARGS`, `LEAN_EXTRA_ARGS`, `ELAN_TOOLCHAIN`, or a `lake env lean --version` mismatch against `lean-toolchain` exits with code `2`; keep those environment variables unset). Standalone kernel replay (`leanchecker VonKoch`) and full 517-declaration `axiom-audit` run automatically in GitHub Actions (`.github/workflows/lean_action_ci.yml`) via `leanprover/lean-action@v1`, followed by `bash scripts/verify.sh`.

`scripts/verify.sh` deletes `VonKoch*` build outputs under `--clean` (or verifies content-hash freshness via `lake build --no-build VonKoch` and `.olean` presence under `--skip-build`), builds `VonKoch`, verifies `lake env lean -DwarningAsError=true` on all 10 `.lean` files, checks 5 kernel `rfl` definitional-unfolding checks (`piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound`), 10 kernel-type `example` ascriptions (using unshadowed `_root_.RiemannHypothesis` and `_root_.riemannZeta`), duplicate-free `#check` signatures and `#print axioms` across the 10 exported key theorems (`[3/5]`), executes the heuristic lexical scan (`[4/5]`), and prints SHA-256 digests (`sha256sum`) across all 10 source files and toolchain manifests (`[5/5]`).

## Citation

If you use this formalization in your research, please cite it using [`CITATION.cff`](CITATION.cff) or the following BibTeX entry:

```bibtex
@software{vonKochLean4,
  author       = {Chan, Haruto},
  title        = {{von-koch-lean4}: A Local-Analytic Formalization of Helge von Koch's Equivalence in Lean 4},
  version      = {1.0.0},
  year         = {2026},
  month        = dec,
  url          = {https://github.com/takumixyz/sakura},
  doi          = {10.5281/zenodo.24963291},
  license      = {Apache-2.0}
}
```

## License

Licensed under the verbatim [Apache License, Version 2.0](LICENSE) (`Apache-2.0`).

## AI-Assistance Disclosure

Portions of the Lean 4 proof engineering, tactic refactoring, and release packaging for this repository were developed with AI coding assistance (Google Gemini models via the Antigravity agentic coding workflow). All mathematical definitions, theorem statements, and proofs were independently type-checked by the Lean 4 kernel (`leanprover/lean4:v4.37.0-rc2`) under `-DwarningAsError=true` and verified via `leanchecker` and `axiom-audit` to depend strictly on `[propext, Classical.choice, Quot.sound]`.
