# von-koch-lean4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24963290.svg)](https://doi.org/10.5281/zenodo.24963290)
[![Lean 4 CI](https://github.com/takumixyz/sakura/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/takumixyz/sakura/actions/workflows/lean_action_ci.yml)

A pure-Mathlib Lean 4 formalization of **Helge von Koch's equivalence** for the Riemann Hypothesis, with explicit numerical constants for all real $x \ge 2$:

$$\mathrm{RH} \iff \exists C > 0,\ \forall x \ge 2,\ |\pi(x) - \operatorname{Li}(x)| \le C \sqrt{x} \log x,$$
$$\mathrm{RH} \implies \forall x \ge 2,\ |\pi(x) - \operatorname{Li}(x)| \le 4000 \sqrt{x} \log x.$$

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

Definitions live in `VonKoch/Defs.lean` (`piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound`); the proof spans 14 modules (8,269 LOC) under `leanprover/lean4:v4.37.0-rc2` (Mathlib `0c9743b7`).

## Build & Verify

```bash
lake exe cache get && lake build VonKoch && bash scripts/verify.sh --skip-build
```

CI runs `lake build VonKoch`, `leanchecker VonKoch`, `axiom-audit` (only `[propext, Classical.choice, Quot.sound]`), and `scripts/verify.sh` (checking all 14 files with `-DwarningAsError=true`).

## Citation & License

See [`CITATION.cff`](CITATION.cff) or Zenodo ([`10.5281/zenodo.24963290`](https://doi.org/10.5281/zenodo.24963290)). Licensed under [Apache-2.0](LICENSE). AI coding assistants (Google Gemini) were used during proof engineering and refactoring; all proofs are checked by the Lean 4 kernel, `leanchecker`, and `axiom-audit`.
