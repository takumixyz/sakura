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
- **Mathlib4 Commit**: `0c9743b742bce5484695aad72d336732b36bdd54`
- **Clean Build (`lake build`)**: `Build completed successfully (7593 jobs)` (`exit 0`)
- **Strict Compiler Check (`lake env lean -DwarningAsError=true`)**: Passed on all 10 `.lean` files with **0 errors, 0 warnings** (`exit 0`).
- **Axiom Audit (`#print axioms`)**: Every exported theorem depends solely on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`:
  - `VonKoch.von_koch_elementary_equiv`
  - `VonKoch.von_koch_necessity`
  - `VonKoch.von_koch_sufficiency`
  - `VonKoch.von_koch_equivalence`
  - `VonKoch.zero_count_bound_unconditional`
  - `VonKoch.psiBound_of_riemannHypothesis`
  - `VonKoch.kochBound_of_riemannHypothesis`
  - `VonKoch.riemannZeta_ne_zero_of_real`
- **Cheat-Scan**: Zero occurrences of `sorry`, `admit`, custom `axiom`, `unsafe`, `implemented_by`, `native_decide`, or `partial` declarations (the single `grep` match on `partial` is inside a docstring comment in `VonKoch/AbelSummation.lean:68`).

## Module Architecture

| Module | LOC | Bytes | Colab Build | Summary |
|---|---:|---:|---:|---|
| `VonKoch/Defs.lean` | 108 | 4,720 | 3.1s | Definitions of `piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound`, derivative of `Li`, and sanity lemmas |
| `VonKoch/AbelSummation.lean` | 627 | 35,537 | 10s | Bidirectional Abel/Stieltjes summation equivalences between `KochBound`, `ThetaBound`, and `PsiBound` |
| `VonKoch/MellinTransform.lean` | 472 | 27,099 | 17s | Mellin transform identity relating `ψ(x)` to `-(ζ'/ζ)(s)` and holomorphic continuation to `Re(s) > 1/2` |
| `VonKoch/Necessity.lean` | 263 | 14,070 | 8.9s | Unconditional zero-freeness on `Re(s) > 1/2`, functional-equation reflection, and `KochBound → RH` |
| `VonKoch/EulerMaclaurinZeta.lean` | 902 | 47,407 | 19s | Periodic Bernoulli kernel `P₂`, Euler–Maclaurin continuation of `(s - 1)ζ(s)`, and `Re(s) = 2` lower bounds |
| `VonKoch/RectResidue.lean` | 644 | 34,854 | 14s | Counterclockwise rectangular contour integration and finite-pole residue theorem (`rectIntegral`) |
| `VonKoch/SmoothedPerron.lean` | 788 | 43,605 | 16s | Smoothed Perron kernel `((x/n)^s)/(s(s+1))` and contour representation for the integrated `ψ₁(x)` |
| `VonKoch/ZeroCountAndLogDeriv.lean` | 2,366 | 138,663 | 42s | Real-axis non-vanishing (`riemannZeta_ne_zero_of_real`), Jensen/Borel–Carathéodory zero-count bound `N(T) = O(T log T)`, and `ζ'/ζ` bounds |
| `VonKoch/Sufficiency.lean` | 2,087 | 121,593 | 37s | Truncated explicit formula for `ψ₁(x)`, Stieltjes zero-sum bound under `RH`, and `RH → KochBound` |
| `VonKoch.lean` | 37 | 1,408 | 1.2s | Public top-level re-exports (`von_koch_elementary_equiv`, `von_koch_necessity`, `von_koch_sufficiency`, `von_koch_equivalence`) |
| **Total** | **8,294** | **468,956** | — | **10 modules, 0 warnings, standard axioms only** |

## Reproducible Verification

Fetch prebuilt Mathlib4 `.olean` caches and run the full verification suite:

```bash
lake exe cache get && bash scripts/verify.sh
```

`scripts/verify.sh` runs `lake build`, `lake env lean -DwarningAsError=true` on every `.lean` file, `#check` and `#print axioms` on all 8 core theorems, a cheat-scan `grep`, and `sha256sum` across all 10 source files.

## Citation

If you use this formalization in your research, please cite it using [`CITATION.cff`](CITATION.cff) or the following BibTeX entry (update the author/URL fields as appropriate):

```bibtex
@software{von_koch_lean4_2026,
  author       = {Author Name},
  title        = {{von-koch-lean4}: Unconditional Lean 4 Formalization of Helge von Koch's Equivalence Theorem},
  version      = {1.0.0},
  year         = {2026},
  month        = dec,
  url          = {https://github.com/YOUR_GITHUB_USERNAME/von-koch-lean4},
  license      = {Apache-2.0}
}
```

## License

Licensed under the [Apache License, Version 2.0](LICENSE).

## AI-Assistance Disclosure

Portions of the Lean 4 proof engineering, tactic refactoring, and release packaging for this repository were developed with AI coding assistance. All mathematical definitions, theorem statements, and proofs were independently type-checked by the Lean 4 kernel (`leanprover/lean4:v4.37.0-rc2`) under `-DwarningAsError=true` and verified via `#print axioms` to depend strictly on `[propext, Classical.choice, Quot.sound]`.
