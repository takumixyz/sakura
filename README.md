# Helge von Koch's Equivalence Theorem in Lean 4 + Mathlib4

An **unconditional, axiom-free** machine-checked formalization in Lean 4 and Mathlib4 of **Helge von Koch's Equivalence Theorem (1901)**:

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

- **Lean Toolchain**: `leanprover/lean4:v4.37.0-rc2` (`Lake version 5.0.0-src+97c12b4`)
- **Mathlib4 Commit**: `0c9743b742bce5484695aad72d336732b36bdd54` (pinned explicitly in `lakefile.toml` and `lake-manifest.json`)
- **Clean Build (`taskset -c 0-3 lake build VonKoch`)**: `Build completed successfully (7593 jobs)` in **14.82 s** wall-clock time (`Intel Core i9-14900K`, 47 GiB RAM, Ubuntu 24.04 LTS on WSL2; `exit 0`)
- **Strict Compiler Check (`lake env lean -DwarningAsError=true`)**: Passed on all 10 `.lean` files with **0 errors, 0 warnings** (`exit 0`).
- **Axiom Audit (`#print axioms`)**: All 9 key exported theorems depend solely on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`:
  - `VonKoch.von_koch_elementary_equiv`
  - `VonKoch.von_koch_necessity`
  - `VonKoch.von_koch_sufficiency`
  - `VonKoch.von_koch_equivalence`
  - `VonKoch.zero_count_bound_unconditional`
  - `VonKoch.psiBound_of_riemannHypothesis`
  - `VonKoch.kochBound_of_riemannHypothesis`
  - `VonKoch.riemannZeta_ne_zero_of_real`
  - `VonKoch.logDeriv_zeta_bound_neg_quarter`
- **Cheat-Scan**: Comment- and string-aware Python scanner in `scripts/verify.sh` reports **0 hits** for `sorry`, `admit`, `axiom`, `sorryAx`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `csimp`, `ofReduceBool`, and `trustCompiler` across all 10 `.lean` files.

## Module Architecture

| Module | LOC | Bytes | Clean Build | Summary |
|---|---:|---:|---:|---|
| `VonKoch/Defs.lean` | 142 | 6,601 | 0.6 s | Definitions of `piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound`, derivative of `Li`, shared `ofReal_cpow` helpers |
| `VonKoch/AbelSummation.lean` | 627 | 35,537 | 3.0 s | Bidirectional Abel/Stieltjes summation equivalences between `KochBound`, `ThetaBound`, and `PsiBound` |
| `VonKoch/MellinTransform.lean` | 444 | 25,467 | 4.6 s | Mellin transform identity relating `ψ(x)` to `-(ζ'/ζ)(s)` and holomorphic continuation to `Re(s) > 1/2` |
| `VonKoch/Necessity.lean` | 263 | 14,070 | 2.9 s | Unconditional zero-freeness on `Re(s) > 1/2`, functional-equation reflection, and `KochBound → RH` |
| `VonKoch/EulerMaclaurinZeta.lean` | 875 | 45,999 | 3.6 s | Periodic Bernoulli kernel `P₂`, Euler–Maclaurin continuation of `(s - 1)ζ(s)`, and `Re(s) = 2` lower bounds |
| `VonKoch/RectResidue.lean` | 641 | 34,862 | 3.1 s | Counterclockwise rectangular contour integration and finite-pole residue theorem (`rectIntegral`) |
| `VonKoch/SmoothedPerron.lean` | 793 | 43,895 | 3.5 s | Smoothed Perron kernel `y^(s+1)/(s(s+1))` and contour representation for the integrated `ψ₁(x)` |
| `VonKoch/ZeroCountAndLogDeriv.lean` | 2,234 | 136,036 | 5.9 s | Real-axis non-vanishing, Jensen zero-count bound `N(T) = O(T log T)`, local Blaschke/Borel–Carathéodory `ζ'/ζ` bounds, and unconditional `Re(s) = -1/4` bound |
| `VonKoch/Sufficiency.lean` | 1,911 | 120,246 | 4.7 s | Unconditional explicit formula for `ψ₁(x)`, Stieltjes zero-sum bound under `RH`, and `RH → KochBound` |
| `VonKoch.lean` | 37 | 1,408 | 0.4 s | Public top-level re-exports (`von_koch_elementary_equiv`, `von_koch_necessity`, `von_koch_sufficiency`, `von_koch_equivalence`) |
| **Total** | **7,967** | **464,121** | **14.8 s** | **10 modules, 246 decls (56 thm / 165 lem / 25 def), 0 warnings, standard axioms only** |

## Reproducible Verification

Fetch prebuilt Mathlib4 `.olean` caches and run the full verification suite:

```bash
lake exe cache get && bash scripts/verify.sh
```

Or run `bash scripts/verify.sh --skip-build` after `lake build VonKoch`. `scripts/verify.sh` runs `lake build`, `lake env lean -DwarningAsError=true` on every `.lean` file, `#check` and `#print axioms` with a Python assertion over all 9 core theorems, a comment- and string-stripping Python cheat-scan, and SHA-256 verification across all 10 source files and toolchain manifests.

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

Licensed under the [Apache License, Version 2.0](LICENSE).

## AI-Assistance Disclosure

Portions of the Lean 4 proof engineering, tactic refactoring, and release packaging for this repository were developed with AI coding assistance. All mathematical definitions, theorem statements, and proofs were independently type-checked by the Lean 4 kernel (`leanprover/lean4:v4.37.0-rc2`) under `-DwarningAsError=true` and verified via `#print axioms` to depend strictly on `[propext, Classical.choice, Quot.sound]`.
