# A Local-Analytic Formalization of Helge von Koch's Equivalence in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24963290.svg)](https://doi.org/10.5281/zenodo.24963290)

An **unconditional** machine-checked formalization, **free of custom axioms**, in Lean 4 and Mathlib of **Helge von Koch's Equivalence Theorem** (combining von Koch's 1901 $\mathrm{RH} \implies O(\sqrt{x}\ln x)$ implication with the classical Mellin/Landau converse) together with **100% explicit numerical constants for all real $x \ge 2$**:

$$\mathrm{RH} \iff \exists C > 0,\ \forall x \ge 2,\ |\pi(x) - \operatorname{Li}(x)| \le C \sqrt{x} \ln x,$$
$$\mathrm{RH} \implies \forall x \ge 2,\ |\pi(x) - \operatorname{Li}(x)| \le 4000 \sqrt{x} \ln x.$$

Both directions (**necessity** $\mathrm{KochBound} \implies \mathrm{RH}$ and **sufficiency** $\mathrm{RH} \implies \mathrm{KochBound}$, plus the explicit bounds `1000` for $\psi$, `1003` for $\theta$, and `4000` for $\pi_{\mathbb{R}} - \operatorname{Li}$) are proved unconditionally from Mathlib's definitions of `riemannZeta`, `RiemannHypothesis`, `Nat.primeCounting`, `Chebyshev.theta`, and `Chebyshev.psi`, without custom axioms, prime tables, digamma asymptotics, Hadamard products, `sorry`, or `admit`.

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

Core predicates in `VonKoch/Defs.lean`:

- `piReal (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)`
- `Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹`
- `KochBound : Prop := ∃ C > 0, ∀ x : ℝ, 2 ≤ x → |piReal x - Li x| ≤ C * Real.sqrt x * Real.log x`
- `ThetaBound : Prop := ∃ K > 0, ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2`
- `PsiBound : Prop := ∃ M > 0, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ M * Real.sqrt x * (Real.log x) ^ 2`

## Toolchain & Verification Summary

- **Package Version (`lakefile.toml`)**: `1.1.0` (Zenodo concept DOI `10.5281/zenodo.24963290`, LF line endings enforced via `.gitattributes`)
- **Lean Toolchain**: `leanprover/lean4:v4.37.0-rc2` (`Lake version 5.0.0-src+97c12b4`)
- **Mathlib Commit**: `0c9743b742bce5484695aad72d336732b36bdd54` (pinned explicitly in `lakefile.toml` and `lake-manifest.json`; `VonKoch/AbelSummation.lean` is rebased onto `Mathlib.NumberTheory.AbelSummation`, with zero manual `Finset.induction_on` loops across all 14 modules)
- **GitHub Actions CI (`.github/workflows/lean_action_ci.yml`, `ubuntu-latest`)**: `leanprover/lean-action@v1` (`LEAN_NUM_THREADS: "1"`) runs `build-args: VonKoch` atop the pinned Mathlib `.olean` cache, **`leanchecker: true`** (`leanchecker-args: VonKoch` full-environment kernel replay), **`axiom-audit: true`** (all declarations audited in `[propext, Classical.choice, Quot.sound]`), and `bash scripts/verify.sh` (`[1/5]`–`[5/5]`).
- **Strict Compiler Check (`lake env lean -DwarningAsError=true`)**: Passed on all 14 `.lean` files with **0 errors, 0 warnings** (`Zero warnings across all 14 files.`, `exit 0`; sequential single-module wall-clock total `175.9 s` on a 2-vCPU Intel Xeon @ 2.20 GHz / 12 GiB RAM runner), and **166/166 (100%)** public declarations carry docstrings.
- **Axiom & Signature Audit (`[3/5]`: 5 kernel `rfl` unfolding checks + 14 kernel `example` ascriptions + duplicate-free `#check` & `#print axioms`)**: Verifies all **14** exported `VonKoch.*` key theorems and their transitive dependencies (complementing CI's `leanchecker: true` and `axiom-audit: true`). All **14** key exported theorems depend solely on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]` (and `piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound` unfold definitionally via `rfl`):
  - `VonKoch.von_koch_elementary_equiv`
  - `VonKoch.von_koch_necessity`
  - `VonKoch.von_koch_sufficiency`
  - `VonKoch.von_koch_equivalence`
  - `VonKoch.von_koch_explicit_psi`
  - `VonKoch.von_koch_explicit_theta`
  - `VonKoch.von_koch_explicit`
  - `VonKoch.riemannZeta_ne_zero_of_im_le_seven_fourths`
  - `VonKoch.zero_count_bound_unconditional`
  - `VonKoch.psiBound_of_riemannHypothesis`
  - `VonKoch.kochBound_of_riemannHypothesis`
  - `VonKoch.riemannZeta_ne_zero_of_real`
  - `VonKoch.logDeriv_zeta_bound_neg_quarter`
  - `VonKoch.psi1_explicit_formula`
- **Heuristic Lexical Cheat-Scan (`[4/5]`)**: Complementing the kernel checks in `[2/5]`–`[3/5]`, the comment-, string- (including raw `r"..."` / `r#"..."#` and interpolated `s!"..."` / `m!"..."` / `f!"..."`), char-literal-, and guillemet-safe Python heuristic scanner in `scripts/verify.sh` reports **0 hits** for `sorry`, `admit`, `axiom`, `sorryAx`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `csimp`, `ofReduceBool`, `trustCompiler`, `opaque`, `extern`, `set_option`, `nlinarith`, `ring_nf`, `macro`, `macro_rules`, `elab`, `elab_rules`, `syntax`, `declare_syntax_cat`, `initialize`, `builtin_initialize`, `run_cmd`, `run_elab`, `run_meta`, `by_elab`, `notation`, `infix`, `infixl`, `infixr`, `prefix`, `postfix`, `#eval`, `@[...init...]`, and guillemet-escaped forbidden keywords across all 14 `.lean` files.

## Module Architecture

| Module | LOC | Bytes | Decls (Pub / Total) | Docstrings | Time (s) | Summary |
|---|---:|---:|---|---|---:|---|
| `VonKoch/Defs.lean` | 149 | 7,053 | `15 / 15` (`0/10/5`) | `15/15` | 3.3 | Definitions of `piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound`, derivative of `Li`, shared `ofReal_cpow` helpers |
| `VonKoch/AbelSummation.lean` | 492 | 28,327 | `19 / 24` (`10/9/0` pub, `5` priv) | `19/19` | 9.0 | Explicit and asymptotic Abel/Stieltjes summation transfers between `piReal - Li`, `θ - id`, and `ψ - id` |
| `VonKoch/MellinTransform.lean` | 450 | 26,010 | `7 / 11` (`4/2/1` pub, `4` priv) | `7/7` | 13.7 | Mellin transform identity relating `ψ(x)` to `-(ζ'/ζ)(s)` and holomorphic continuation to `Re(s) > 1/2` |
| `VonKoch/Necessity.lean` | 270 | 14,624 | `8 / 11` (`3/3/2` pub, `3` priv) | `8/8` | 6.2 | Unconditional zero-freeness on `Re(s) > 1/2`, functional-equation reflection, and `KochBound → RH` |
| `VonKoch/EulerMaclaurinZeta.lean` | 905 | 48,265 | `35 / 44` (`17/14/4` pub, `9` priv) | `35/35` | 14.6 | Periodic Bernoulli kernel `P₂`, Euler–Maclaurin continuation of `(s - 1)ζ(s)`, and `Re(s) = 2` lower bounds |
| `VonKoch/RectResidue.lean` | 633 | 34,682 | `10 / 18` (`2/7/1` pub, `8` priv) | `10/10` | 9.6 | Counterclockwise rectangular contour integration and finite-pole residue theorem (`rectIntegral`) |
| `VonKoch/SmoothedPerron.lean` | 764 | 42,202 | `9 / 22` (`6/1/2` pub, `13` priv) | `9/9` | 10.3 | Smoothed Perron kernel `y^(s+1)/(s(s+1))` and contour representation for the integrated `ψ₁(x)` |
| `VonKoch/ZeroCount.lean` | 698 | 38,108 | `29 / 33` (`10/15/4` pub, `4` priv) | `29/29` | 10.4 | Euler–Maclaurin zero-free box `|Im(z)| ≤ 7/4`, wider strip bound, and explicit Jensen zero counts (`B = 22`, `B₀ = 92`, `A = 176`) |
| `VonKoch/LocalLogDeriv.lean` | 1,144 | 72,987 | `3 / 22` (`2/1/0` pub, `19` priv) | `3/3` | 18.9 | Local Blaschke factorization, `HasPrimitives`, Borel–Carathéodory, and explicit `logDeriv ζ` approximation (`C₄ = 103000`) |
| `VonKoch/ContourBounds.lean` | 473 | 26,607 | `5 / 7` (`5/0/0` pub, `2` priv) | `5/5` | 12.7 | Pigeonhole good heights (`C₅ = 215000`) and unconditional `Re(s) = -1/4` bound (`C₆ = 104000`) |
| `VonKoch/StieltjesZeroSum.lean` | 576 | 33,422 | `9 / 21` (`3/3/3` pub, `12` priv) | `9/9` | 10.1 | Explicit Stieltjes zero-sum bounds `∑ m(ρ)/|γ| ≤ 1270 (log T)^2` and `∑_{S<|γ|≤T} m(ρ)/γ^2 ≤ 2740 log S / S` |
| `VonKoch/ExplicitFormula.lean` | 1,103 | 67,872 | `5 / 25` (`4/0/1` pub, `20` priv) | `5/5` | 30.6 | Explicit `‖-ζ'(0)/ζ(0)‖ ≤ 9/4`, `‖-ζ'(2+it)/ζ(2+it)‖ ≤ 4`, and refined finite-height `ψ₁` formula (`6500000 y^3/T + 1850000 y^(3/4)`) |
| `VonKoch/Sufficiency.lean` | 550 | 34,964 | `5 / 15` (`5/0/0` pub, `10` priv) | `5/5` | 22.8 | Explicit von Koch sufficiency under RH (`1000` for `ψ`, `1003` for `θ`, `4000` for `π - Li` for all real `x ≥ 2`) |
| `VonKoch.lean` | 62 | 2,655 | `7 / 7` (`7/0/0`) | `7/7` | 3.6 | Public top-level re-exports (equivalence theorems + explicit-constant bounds) |
| **Total** | **8,269** | **477,778** | **166 / 275** (`78` thm / `174` lem [`65` pub, `109` priv] / `23` def) | **166/166 (100%)** | **175.9** | **14 modules (max 1,144 LOC), 0 `Finset.induction_on` loops, 0 warnings, 14-theorem kernel & axiom audit passed** |

*Per-module `Time (s)` reports single-file `lake env lean -DwarningAsError=true` wall-clock time on a 2-vCPU Intel Xeon @ 2.20 GHz / 12 GiB RAM Linux runner with prebuilt `.olean` dependencies.*

## Reproducible Verification

Fetch prebuilt Mathlib `.olean` caches and run the full clean verification suite:

```bash
lake exe cache get && bash scripts/verify.sh --clean
```

Alternatively, run `bash scripts/verify.sh --skip-build` after `lake build VonKoch` (passing `--clean --skip-build`, non-empty `LAKE_EXTRA_ARGS`, `LEAN_EXTRA_ARGS`, `ELAN_TOOLCHAIN`, or a `lake env lean --version` mismatch against `lean-toolchain` exits with code `2`; keep those environment variables unset). Standalone kernel replay (`leanchecker VonKoch`) and full-environment `axiom-audit` run automatically in GitHub Actions (`.github/workflows/lean_action_ci.yml`) via `leanprover/lean-action@v1`, followed by `bash scripts/verify.sh`.

`scripts/verify.sh` deletes `VonKoch*` build outputs under `--clean` (or verifies content-hash freshness via `lake build --no-build VonKoch` and `.olean` presence under `--skip-build`), builds `VonKoch`, verifies `lake env lean -DwarningAsError=true` on all 14 `.lean` files, checks 5 kernel `rfl` definitional-unfolding checks (`piReal`, `Li`, `KochBound`, `ThetaBound`, `PsiBound`), 14 kernel-type `example` ascriptions (using unshadowed `_root_.RiemannHypothesis` and `_root_.riemannZeta`), duplicate-free `#check` signatures and `#print axioms` across the 14 exported key theorems (`[3/5]`), executes the heuristic lexical scan (`[4/5]`), and prints SHA-256 digests (`sha256sum`) across all 14 source files and toolchain manifests (`[5/5]`).

## Citation

If you use this formalization in your research, please cite it using [`CITATION.cff`](CITATION.cff) or the following BibTeX entry:

```bibtex
@software{vonKochLean4,
  author       = {Chan, Haruto},
  title        = {{von-koch-lean4}: A Local-Analytic Formalization of Helge von Koch's Equivalence in Lean 4},
  version      = {1.1.0},
  year         = {2026},
  month        = dec,
  url          = {https://github.com/takumixyz/sakura},
  doi          = {10.5281/zenodo.24963290},
  license      = {Apache-2.0}
}
```

## License

Licensed under the verbatim [Apache License, Version 2.0](LICENSE) (`Apache-2.0`).

## AI-Assistance Disclosure

Portions of the Lean 4 proof engineering, tactic refactoring, and release packaging for this repository were developed with AI coding assistance (Google Gemini models via the Antigravity agentic workflow). All mathematical definitions, theorem statements, and proofs were independently type-checked by the Lean 4 kernel (`leanprover/lean4:v4.37.0-rc2`) under `-DwarningAsError=true` and verified via `leanchecker` and `axiom-audit` to depend strictly on `[propext, Classical.choice, Quot.sound]`.
