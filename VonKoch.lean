module

public import VonKoch.Defs
public import VonKoch.AbelSummation
public import VonKoch.MellinTransform
public import VonKoch.Necessity
public import VonKoch.EulerMaclaurinZeta
public import VonKoch.RectResidue
public import VonKoch.SmoothedPerron
public import VonKoch.ZeroCountAndLogDeriv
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

end VonKoch
