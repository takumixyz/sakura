module

public import VonKoch.Defs
public import VonKoch.AbelSummation
public import VonKoch.MellinTransform
public import VonKoch.Necessity
public import VonKoch.EulerMaclaurinZeta
public import VonKoch.RectResidue
public import VonKoch.SmoothedPerron
public import VonKoch.ZeroCount
public import VonKoch.LocalLogDeriv
public import VonKoch.ContourBounds
public import VonKoch.StieltjesZeroSum
public import VonKoch.ExplicitFormula
public import VonKoch.Sufficiency

@[expose] public section

namespace VonKoch

/-- Quantitative bidirectional equivalence between the remainder bounds for `π - Li`, `θ - id`, and `ψ - id`. -/
theorem von_koch_elementary_equiv :
    (KochBound ↔ ThetaBound) ∧ (ThetaBound ↔ PsiBound) :=
  ⟨thetaBound_iff_kochBound.symm, psiBound_iff_thetaBound.symm⟩

/-- **Necessity (100% unconditional, without custom axioms)**:
    Helge von Koch's inequality implies the Riemann Hypothesis. -/
theorem von_koch_necessity : KochBound → RiemannHypothesis :=
  riemannHypothesis_of_kochBound

/-- **Sufficiency (100% unconditional, without custom axioms)**:
    The Riemann Hypothesis implies Helge von Koch's inequality. -/
theorem von_koch_sufficiency : RiemannHypothesis → KochBound :=
  kochBound_of_riemannHypothesis

/-- **Helge von Koch's Equivalence Theorem (von Koch 1901 + Mellin/Landau converse, 100% unconditional)**:
    The Riemann Hypothesis holds if and only if `|π(x) - Li(x)| ≤ C * √x * log x` for some `C > 0`. -/
theorem von_koch_equivalence : RiemannHypothesis ↔ KochBound :=
  ⟨von_koch_sufficiency, von_koch_necessity⟩

/-- **Explicit Von Koch bound for Chebyshev's `ψ` (100% unconditional)**:
    Under `RiemannHypothesis`, `|ψ(x) - x| ≤ 1000 * √x * (log x)^2` for all real `x ≥ 2`. -/
theorem von_koch_explicit_psi :
    RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ 1000 * Real.sqrt x * (Real.log x) ^ 2 :=
  psi_sub_id_le_explicit

/-- **Explicit Von Koch bound for Chebyshev's `θ` (100% unconditional)**:
    Under `RiemannHypothesis`, `|θ(x) - x| ≤ 1003 * √x * (log x)^2` for all real `x ≥ 2`. -/
theorem von_koch_explicit_theta :
    RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ 1003 * Real.sqrt x * (Real.log x) ^ 2 :=
  theta_sub_id_le_explicit

/-- **Explicit Helge von Koch Theorem (100% unconditional)**:
    Under `RiemannHypothesis`, `|π(x) - Li(x)| ≤ 4000 * √x * log x` for all real `x ≥ 2`. -/
theorem von_koch_explicit :
    RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
      |piReal x - Li x| ≤ 4000 * Real.sqrt x * Real.log x :=
  piReal_sub_Li_le_explicit

end VonKoch
