# Helge von Koch's Equivalence Theorem in Lean 4 + Mathlib4

An **unconditional** machine-checked formalization, **free of custom axioms**, in Lean 4 and Mathlib4 of **Helge von Koch's Equivalence Theorem** (combining von Koch's 1901 $\mathrm{RH} \implies O(\sqrt{x}\ln x)$ implication with the classical Mellin/Landau converse):

$$\mathrm{RH} \iff \exists C > 0,\ \forall x \ge 2,\ |\pi(x) - \operatorname{Li}(x)| \le C \sqrt{x} \ln x.$$

Both directions—**necessity** ($\mathrm{KochBound} \implies \mathrm{RH}$) and **sufficiency** ($\mathrm{RH} \implies \mathrm{KochBound}$)—are proved unconditionally from Mathlib4's definitions of `riemannZeta`, `RiemannHypothesis`, `Nat.primeCounting`, `Chebyshev.theta`, and `Chebyshev.psi`, without any custom axioms, hypotheses, `sorry`, or `admit`.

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

- **Package Version (`lakefile.toml`)**: `1.0.0` (LF line endings enforced via `.gitattributes`)
- **Lean Toolchain**: `leanprover/lean4:v4.37.0-rc2` (`Lake version 5.0.0-src+97c12b4`)
- **Mathlib4 Commit**: `0c9743b742bce5484695aad72d336732b36bdd54` (pinned explicitly in `lakefile.toml` and `lake-manifest.json`)
- **Single-Core Clean Rebuild (`taskset -c 0 lake build VonKoch`, pinning CPU affinity to core 0)**: `Build completed successfully (7593 jobs)` in **51.03 s** wall-clock time (`45.41 s` user, `3.33 s` sys; `Intel Core i9-14900K`, 47 GiB RAM, Ubuntu 24.04 LTS on WSL2; `exit 0`); these `7,593` Lake jobs include prebuilt Mathlib cache hits and Lake overlaps short dependency jobs even under `taskset -c 0` (while full `scripts/verify.sh` verification under `v4.37.0-rc2` on `i9-14900K` used `taskset -c 20-23`, and GitHub Actions CI passes on `ubuntu-latest` without CPU affinity flags)
- **Strict Compiler Check (`lake env lean -DwarningAsError=true`)**: Passed on all 10 `.lean` files with **0 errors, 0 warnings** (`Zero warnings across all 10 files.`, `exit 0`)
- **Axiom & Signature Audit (`[3/5]`: 5 kernel `rfl` unfolding checks + 10 kernel `example` ascriptions + duplicate-free `#check` & `#print axioms`)**: Verifies the **10** exported `VonKoch.*` theorems and their transitive dependencies atop the pinned Mathlib4 `.olean` cache (GitHub Actions CI in `.github/workflows/lean_action_ci.yml` uses `leanprover/lean-action@v1` with default `leanchecker: false`; independent kernel replay via `lean4checker` can optionally be run locally). All **10** key exported theorems depend solely on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]` (and `piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound` unfold definitionally via `rfl`):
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
- **Heuristic Lexical Cheat-Scan (`[4/5]`)**: Complementing the kernel checks in `[2/5]`–`[3/5]`, the comment-, string- (including raw `r"..."` / `r#"..."#` with `>= 0` `#` and interpolated `s!"..."` / `m!"..."` / `f!"..."` with optional whitespace and Lean comments before `"`), char-literal- (including `\xHH` and `\uHHHH` escapes), and guillemet-safe (`«...»` preserving forbidden keywords verbatim while neutralizing benign multi-word identifiers) Python heuristic scanner in `scripts/verify.sh` (with Unicode-aware identifier boundaries and multiline/compound `@[...init...]` matching) reports **0 hits** for `sorry`, `admit`, `axiom`, `sorryAx`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `csimp`, `ofReduceBool`, `trustCompiler`, `opaque`, `extern`, `set_option`, `nlinarith`, `ring_nf`, `macro`, `macro_rules`, `elab`, `elab_rules`, `syntax`, `declare_syntax_cat`, `initialize`, `builtin_initialize`, `run_cmd`, `run_elab`, `run_meta`, `by_elab`, `notation`, `infix`, `infixl`, `infixr`, `prefix`, `postfix`, `#eval`, `@[...init...]`, and guillemet-escaped forbidden keywords across all 10 `.lean` files.

## Module Architecture

| Module | LOC | Bytes | Clean Build (`taskset -c 0`) | Summary |
|---|---:|---:|---:|---|
| `VonKoch/Defs.lean` | 142 | 6,601 | 3.8 s | Definitions of `piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound`, derivative of `Li`, shared `ofReal_cpow` helpers |
| `VonKoch/AbelSummation.lean` | 627 | 35,537 | 10.0 s | Bidirectional Abel/Stieltjes summation equivalences between `KochBound`, `ThetaBound`, and `PsiBound` |
| `VonKoch/MellinTransform.lean` | 444 | 25,467 | 21.0 s | Mellin transform identity relating `ψ(x)` to `-(ζ'/ζ)(s)` and holomorphic continuation to `Re(s) > 1/2` |
| `VonKoch/Necessity.lean` | 263 | 14,070 | 7.8 s | Unconditional zero-freeness on `Re(s) > 1/2`, functional-equation reflection, and `KochBound → RH` |
| `VonKoch/EulerMaclaurinZeta.lean` | 875 | 45,999 | 11.0 s | Periodic Bernoulli kernel `P₂`, Euler–Maclaurin continuation of `(s - 1)ζ(s)`, and `Re(s) = 2` lower bounds |
| `VonKoch/RectResidue.lean` | 641 | 34,861 | 11.0 s | Counterclockwise rectangular contour integration and finite-pole residue theorem (`rectIntegral`) |
| `VonKoch/SmoothedPerron.lean` | 793 | 43,894 | 8.6 s | Smoothed Perron kernel `y^(s+1)/(s(s+1))` and contour representation for the integrated `ψ₁(x)` |
| `VonKoch/ZeroCountAndLogDeriv.lean` | 2,229 | 133,382 | 18.0 s | Euler–Maclaurin real-axis non-vanishing, Jensen zero-count bound `N(T) = O(T log T)`, local Blaschke/Borel–Carathéodory `ζ'/ζ` bounds, and unconditional `Re(s) = -1/4` bound |
| `VonKoch/Sufficiency.lean` | 1,910 | 120,096 | 13.0 s | Unconditional finite-height explicit formula (`psi1_explicit_formula`), Stieltjes zero-sum bound under `RH`, and `RH → KochBound` |
| `VonKoch.lean` | 37 | 1,464 | 0.5 s | Public top-level re-exports (`von_koch_elementary_equiv`, `von_koch_necessity`, `von_koch_sufficiency`, `von_koch_equivalence`) |
| **Total** | **7,961** | **461,371** | **51.03 s** | **10 modules, 246 decls (57 thm / 164 lem / 25 def), 0 warnings, standard axioms only** |

## Reproducible Verification

Fetch prebuilt Mathlib4 `.olean` caches and run the full clean verification suite:

```bash
lake exe cache get && bash scripts/verify.sh --clean
```

Or run `bash scripts/verify.sh --skip-build` after `lake build VonKoch` (or `taskset -c 0 bash scripts/verify.sh --clean` to constrain CPU affinity for single-core reproducibility; `--clean --skip-build`, non-empty `LAKE_EXTRA_ARGS`, non-empty `LEAN_EXTRA_ARGS`, non-empty `ELAN_TOOLCHAIN`, and boundary-safe `lake env lean --version` mismatches against `lean-toolchain` are rejected with exit code `2`—keep `LAKE_EXTRA_ARGS=""`, `LEAN_EXTRA_ARGS=""`, and `ELAN_TOOLCHAIN=""`). `scripts/verify.sh` deletes `VonKoch*` build artifacts when invoked with `--clean` (or verifies content-hash freshness via `lake build --no-build VonKoch` and `.olean` presence under `--skip-build`), builds `VonKoch` (`lake build VonKoch`, atop the pinned Mathlib4 `.olean` cache), verifies `lake env lean -DwarningAsError=true` on all 10 `.lean` files, checks 5 kernel `rfl` definitional-unfolding checks (`piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound`), 10 kernel-type `example` ascriptions (using unshadowed `_root_.RiemannHypothesis` and `_root_.riemannZeta`), duplicate-free exact `#check` theorem signatures, and duplicate-free `#print axioms` across the 10 exported `VonKoch.*` theorems and their transitive dependencies (`[3/5]`, failing on any unexpected `VonKoch.*` block or axiom line; CI runs `leanprover/lean-action@v1` with default `leanchecker: false`, while `lean4checker` can optionally be run locally for independent full-environment kernel replay), runs a heuristic lexical scan (`[4/5]`, guillemet-safe `«...»` preserving forbidden keywords verbatim, raw `r"..."`/`r#"..."#` with `>= 0` `#`, interpolated `s!"..."`/`m!"..."`/`f!"..."` with optional whitespace and comments before `"`, `\xHH`/`\uHHHH` char escapes, Unicode-aware identifier boundaries, multiline/compound `@[...init...]`, and `macro_rules`/`elab_rules`/`declare_syntax_cat`/`builtin_initialize`/`run_cmd`/`run_elab`/`run_meta`/`by_elab`/`notation`/`infix`/`infixl`/`infixr`/`prefix`/`postfix`/`#eval`) complementing the kernel checks, and prints SHA-256 digests across all 10 source files and toolchain manifests for independent/baseline verification (`[5/5]`).

## Citation

If you use this formalization in your research, please cite it using [`CITATION.cff`](CITATION.cff) or the following BibTeX entry (update the author/URL fields as appropriate):

```bibtex
@software{vonKochLean4,
  author       = {Author Name},
  title        = {{von-koch-lean4}: Unconditional Lean 4 Formalization of Helge von Koch's Equivalence Theorem},
  version      = {1.0.0},
  year         = {2026},
  month        = dec,
  url          = {https://github.com/YOUR_GITHUB_USERNAME/von-koch-lean4},
  doi          = {10.5281/zenodo.XXXXXXX},
  license      = {Apache-2.0}
}
```

## License

Licensed under the verbatim [Apache License, Version 2.0](LICENSE) (`Apache-2.0`).

## AI-Assistance Disclosure

Portions of the Lean 4 proof engineering, tactic refactoring, and release packaging for this repository were developed with AI coding assistance (Google Gemini models via the Antigravity agentic coding workflow). All mathematical definitions, theorem statements, and proofs were independently type-checked by the Lean 4 kernel (`leanprover/lean4:v4.37.0-rc2`) under `-DwarningAsError=true` and verified via `#print axioms` to depend strictly on `[propext, Classical.choice, Quot.sound]`.
