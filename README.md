# von-koch-lean4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24963290.svg)](https://doi.org/10.5281/zenodo.24963290)
[![Lean 4 CI](https://github.com/takumixyz/sakura/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/takumixyz/sakura/actions/workflows/lean_action_ci.yml)

A Lean 4 / Mathlib formalization of **Helge von Koch's equivalence** for the Riemann Hypothesis, together with explicit numerical constants for all real $x \ge 2$:

$$\mathrm{RH} \iff \exists C > 0,\ \forall x \ge 2,\ |\pi(x) - \operatorname{Li}(x)| \le C \sqrt{x} \log x,$$
$$\mathrm{RH} \implies \forall x \ge 2,\ |\pi(x) - \operatorname{Li}(x)| \le 4000 \sqrt{x} \log x.$$

Built purely on Mathlib (`leanprover/lean4:v4.37.0-rc2`, Mathlib `0c9743b7`) without external packages, prime tables, Hadamard products, or custom axioms.

## Main Theorems (`VonKoch.lean`)

```lean
theorem VonKoch.von_koch_equivalence :
    RiemannHypothesis ↔ VonKoch.KochBound

theorem VonKoch.von_koch_explicit_psi :
    RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ 1000 * Real.sqrt x * (Real.log x) ^ 2

theorem VonKoch.von_koch_explicit_theta :
    RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ 1003 * Real.sqrt x * (Real.log x) ^ 2

theorem VonKoch.von_koch_explicit :
    RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
      |piReal x - Li x| ≤ 4000 * Real.sqrt x * Real.log x
```

where `piReal x := (Nat.primeCounting ⌊x⌋₊ : ℝ)`, `Li x := ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹`, and `KochBound := ∃ C > 0, ∀ x : ℝ, 2 ≤ x → |piReal x - Li x| ≤ C * Real.sqrt x * Real.log x` (defined in `VonKoch/Defs.lean`, alongside `von_koch_elementary_equiv`, `von_koch_necessity`, and `von_koch_sufficiency`).

## Build & Verify

```bash
lake exe cache get
lake build VonKoch
bash scripts/verify.sh --skip-build   # or --clean for a full rebuild
```

GitHub Actions CI checks `lake build VonKoch` (`-DwarningAsError=true`), `leanchecker VonKoch`, `axiom-audit` (only `[propext, Classical.choice, Quot.sound]`), and `scripts/verify.sh`.

## Structure

14 modules, 8,269 LOC:

| Module | LOC | Role |
|---|---:|---|
| `VonKoch/Defs.lean` | 149 | Predicates (`piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound`) |
| `VonKoch/AbelSummation.lean` | 492 | Abel summation transfers between $\pi - \operatorname{Li}$, $\theta$, and $\psi$ |
| `VonKoch/MellinTransform.lean` | 450 | Mellin transform of $\psi$ and continuation to $\operatorname{Re}(s) > 1/2$ |
| `VonKoch/Necessity.lean` | 270 | `KochBound → RiemannHypothesis` |
| `VonKoch/EulerMaclaurinZeta.lean` | 905 | Two-step Euler–Maclaurin continuation and strip bounds for $(s-1)\zeta(s)$ |
| `VonKoch/RectResidue.lean` | 633 | Rectangular contour integration and finite-pole residue theorem |
| `VonKoch/SmoothedPerron.lean` | 764 | Smoothed Perron kernel and contour integral for $\psi_1$ |
| `VonKoch/ZeroCount.lean` | 698 | Zero-free box $|\operatorname{Im}(z)| \le 7/4$ and explicit Jensen zero counts |
| `VonKoch/LocalLogDeriv.lean` | 1,144 | Local Blaschke factorization and Borel–Carathéodory bound for $\zeta'/\zeta$ |
| `VonKoch/ContourBounds.lean` | 473 | Good horizontal heights and unconditional bound on $\operatorname{Re}(s) = -1/4$ |
| `VonKoch/StieltjesZeroSum.lean` | 576 | Explicit Stieltjes bounds for zero sums |
| `VonKoch/ExplicitFormula.lean` | 1,103 | Refined finite-height explicit formula for $\psi_1$ |
| `VonKoch/Sufficiency.lean` | 550 | Explicit `1000` / `1003` / `4000` bounds under `RiemannHypothesis` |
| `VonKoch.lean` | 62 | Public top-level exports |

## Citation

See [`CITATION.cff`](CITATION.cff), or cite via Zenodo (`10.5281/zenodo.24963290`):

```bibtex
@software{vonKochLean4,
  author  = {Chan, Haruto},
  title   = {{von-koch-lean4}: A Local-Analytic Formalization of Helge von Koch's Equivalence in Lean 4},
  version = {1.1.0},
  year    = {2026},
  url     = {https://github.com/takumixyz/sakura},
  doi     = {10.5281/zenodo.24963290}
}
```

## License & Note

Apache-2.0 (see [LICENSE](LICENSE)). AI coding assistants (Google Gemini) were used during proof engineering and refactoring; all proofs are checked by the Lean 4 kernel, `leanchecker`, and `axiom-audit`.
