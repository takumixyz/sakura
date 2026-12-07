module

public import VonKoch.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

open Real Complex MeasureTheory intervalIntegral Finset Filter
open scoped Topology

namespace VonKoch

/-! ### Part 1: Second periodic Bernoulli polynomial `P2` -/

/-- Second periodic Bernoulli-type kernel `P₂(u) = (1/2) * ({u}² - {u})`. -/
noncomputable def P2 (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((Int.fract u) ^ 2 - Int.fract u)

/-- Period-1 vanishing at integer arguments: `P₂(n) = 0` for `n : ℤ`. -/
lemma P2_intCast (n : ℤ) : P2 (n : ℝ) = 0 := by
  simp [P2]

/-- Period-1 vanishing at natural number arguments: `P₂(n) = 0` for `n : ℕ`. -/
lemma P2_natCast (n : ℕ) : P2 (n : ℝ) = 0 := by
  simp [P2]

/-- Integer translation invariance: `P₂(u + n) = P₂(u)` for `n : ℤ`. -/
lemma P2_add_intCast (u : ℝ) (n : ℤ) : P2 (u + n) = P2 u := by
  simp [P2, Int.fract_add_intCast]

/-- Nonpositivity of `P₂`: `P₂(u) ≤ 0` for all `u : ℝ`. -/
lemma P2_nonpos (u : ℝ) : P2 u ≤ 0 := by
  have h0 : 0 ≤ Int.fract u := Int.fract_nonneg u
  have h1 : Int.fract u < 1 := Int.fract_lt_one u
  have hsq : (Int.fract u) ^ 2 ≤ Int.fract u := by
    calc (Int.fract u) ^ 2 = Int.fract u * Int.fract u := sq _
      _ ≤ 1 * Int.fract u := mul_le_mul_of_nonneg_right h1.le h0
      _ = Int.fract u := one_mul _
  have hsub : (Int.fract u) ^ 2 - Int.fract u ≤ 0 := sub_nonpos.mpr hsq
  unfold P2
  linarith

/-- Lower bound `-1/8 ≤ P₂(u)` for all `u : ℝ`. -/
lemma P2_ge_neg_one_eighth (u : ℝ) : -(1 / 8 : ℝ) ≤ P2 u := by
  have h0 : 0 ≤ (Int.fract u - 1 / 2 : ℝ) ^ 2 := sq_nonneg _
  have hid : (Int.fract u) ^ 2 - Int.fract u = (Int.fract u - 1 / 2) ^ 2 - 1 / 4 := by ring
  unfold P2
  rw [hid]
  linarith

/-- Uniform bound `|P₂(u)| ≤ 1/8` for all `u : ℝ`. -/
lemma abs_P2_le (u : ℝ) : |P2 u| ≤ (1 / 8 : ℝ) := by
  rw [abs_le]
  exact ⟨P2_ge_neg_one_eighth u, le_trans (P2_nonpos u) (by norm_num)⟩

/-- Explicit quadratic formula for `P₂(u)` on `[n, n + 1)`. -/
lemma P2_eq_on_Ico (n : ℤ) {u : ℝ} (hu1 : (n : ℝ) ≤ u) (hu2 : u < (n : ℝ) + 1) :
    P2 u = (1 / 2 : ℝ) * ((u - n) ^ 2 - (u - n)) := by
  have hfl : ⌊u⌋ = n := Int.floor_eq_iff.mpr ⟨hu1, hu2⟩
  have hfr : Int.fract u = u - n := by rw [Int.fract, hfl]
  simp [P2, hfr]

/-- Explicit quadratic formula for `P₂(u)` on `[n, n + 1]`. -/
lemma P2_eq_on_Icc (n : ℤ) {u : ℝ} (hu1 : (n : ℝ) ≤ u) (hu2 : u ≤ (n : ℝ) + 1) :
    P2 u = (1 / 2 : ℝ) * ((u - n) ^ 2 - (u - n)) := by
  rcases lt_or_eq_of_le hu2 with hlt | rfl
  · exact P2_eq_on_Ico n hu1 hlt
  · have h1 : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [← h1, P2_intCast, h1]
    ring

/-- Global continuity of the periodic kernel `P₂`. -/
lemma continuous_P2 : Continuous P2 := by
  rw [continuous_iff_continuousAt]
  intro u
  set n : ℤ := ⌊u⌋
  have hfl1 : (n : ℝ) ≤ u := Int.floor_le u
  have hfl2 : u < (n : ℝ) + 1 := Int.lt_floor_add_one u
  rcases lt_or_eq_of_le hfl1 with hgt | hEq
  · have hopen : IsOpen (Set.Ioo (n : ℝ) ((n : ℝ) + 1)) := isOpen_Ioo
    have hmem : u ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) := ⟨hgt, hfl2⟩
    have hpoly : Continuous (fun t : ℝ => (1 / 2 : ℝ) * ((t - n) ^ 2 - (t - n))) := by
      fun_prop
    have heq : Set.EqOn P2 (fun t : ℝ => (1 / 2 : ℝ) * ((t - n) ^ 2 - (t - n)))
        (Set.Ioo (n : ℝ) ((n : ℝ) + 1)) :=
      fun t ht => P2_eq_on_Ico n ht.1.le ht.2
    exact hpoly.continuousAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) heq)
  · have hleft : ContinuousOn P2 (Set.Icc ((n - 1 : ℤ) : ℝ) (n : ℝ)) := by
      have hpoly : ContinuousOn
          (fun t : ℝ => (1 / 2 : ℝ) * ((t - ((n - 1 : ℤ) : ℝ)) ^ 2 - (t - ((n - 1 : ℤ) : ℝ))))
          (Set.Icc ((n - 1 : ℤ) : ℝ) (n : ℝ)) := by fun_prop
      refine hpoly.congr (fun t ht => ?_)
      have ht2 : t ≤ ((n - 1 : ℤ) : ℝ) + 1 := by
        have := ht.2
        push_cast at this ⊢
        linarith
      exact P2_eq_on_Icc (n - 1) ht.1 ht2
    have hright : ContinuousOn P2 (Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ)) := by
      have hpoly : ContinuousOn (fun t : ℝ => (1 / 2 : ℝ) * ((t - n) ^ 2 - (t - n)))
          (Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ)) := by fun_prop
      refine hpoly.congr (fun t ht => ?_)
      have ht2 : t ≤ (n : ℝ) + 1 := by
        have := ht.2
        push_cast at this ⊢
        linarith
      exact P2_eq_on_Icc n ht.1 ht2
    have hunion : ContinuousOn P2
        (Set.Icc ((n - 1 : ℤ) : ℝ) (n : ℝ) ∪ Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ)) :=
      hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
    have hsub : Set.Icc ((n - 1 : ℤ) : ℝ) ((n + 1 : ℤ) : ℝ) ⊆
        Set.Icc ((n - 1 : ℤ) : ℝ) (n : ℝ) ∪ Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ) := by
      intro t ht
      rcases le_total t (n : ℝ) with htn | hnt
      · exact Or.inl ⟨ht.1, htn⟩
      · exact Or.inr ⟨hnt, ht.2⟩
    have hIcc : ContinuousOn P2 (Set.Icc ((n - 1 : ℤ) : ℝ) ((n + 1 : ℤ) : ℝ)) :=
      hunion.mono hsub
    have hnhds : Set.Icc ((n - 1 : ℤ) : ℝ) ((n + 1 : ℤ) : ℝ) ∈ 𝓝 u := by
      rw [← hEq]
      refine Icc_mem_nhds ?_ ?_ <;> (push_cast; linarith)
    exact hIcc.continuousAt hnhds

/-- Derivative `P₂'(u) = {u} - 1/2` on each open unit interval `(n, n + 1)` for `n : ℤ`. -/
lemma hasDerivAt_P2_Ioo (n : ℤ) {u : ℝ} (hu1 : (n : ℝ) < u) (hu2 : u < (n : ℝ) + 1) :
    HasDerivAt P2 (Int.fract u - 1 / 2) u := by
  have hfl : ⌊u⌋ = n := Int.floor_eq_iff.mpr ⟨hu1.le, hu2⟩
  have hfr : Int.fract u = u - n := by rw [Int.fract, hfl]
  have hpoly : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ((t - n) ^ 2 - (t - n)))
      (u - n - 1 / 2) u := by
    have h1 : HasDerivAt (fun t : ℝ => t - (n : ℝ)) 1 u := (hasDerivAt_id u).sub_const _
    have h2 : HasDerivAt (fun t : ℝ => (t - (n : ℝ)) ^ 2) (2 * (u - n) ^ (2 - 1) * 1) u :=
      h1.pow 2
    have h3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ((t - n) ^ 2 - (t - n)))
        ((1 / 2 : ℝ) * (2 * (u - n) ^ (2 - 1) * 1 - 1)) u :=
      (h2.sub h1).const_mul _
    refine h3.congr_deriv ?_
    ring
  have heq : P2 =ᶠ[𝓝 u] (fun t : ℝ => (1 / 2 : ℝ) * ((t - n) ^ 2 - (t - n))) := by
    refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hu1, hu2⟩) (fun t ht => ?_)
    exact P2_eq_on_Ico n ht.1.le ht.2
  rw [hfr]
  exact hpoly.congr_of_eventuallyEq heq

/-- Derivative `P₂'(u) = {u} - 1/2` on each open unit interval `(n, n + 1)` for `n : ℕ`. -/
lemma hasDerivAt_P2_Ioo_nat (n : ℕ) {u : ℝ} (hu1 : (n : ℝ) < u) (hu2 : u < (n : ℝ) + 1) :
    HasDerivAt P2 (Int.fract u - 1 / 2) u :=
  hasDerivAt_P2_Ioo (n : ℤ) (by exact_mod_cast hu1) (by exact_mod_cast hu2)

/-! ### Part 2 & 3: `zetaMulSubOne` and entire holomorphicity -/

/-- The entire continuation of `(z - 1) * ζ(z)`, defined to be `1` at `z = 1`. -/
noncomputable def zetaMulSubOne (z : ℂ) : ℂ :=
  if z = 1 then 1 else (z - 1) * riemannZeta z

/-- Value of `zetaMulSubOne` at the removable singularity `z = 1`. -/
@[simp]
lemma zetaMulSubOne_one : zetaMulSubOne 1 = 1 := by simp [zetaMulSubOne]

/-- Off `z = 1`, `zetaMulSubOne z = (z - 1) * ζ(z)`. -/
lemma zetaMulSubOne_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    zetaMulSubOne z = (z - 1) * riemannZeta z := by simp [zetaMulSubOne, hz]

/-- `zetaMulSubOne` is entire (complex differentiable on all of `ℂ`). -/
theorem differentiable_zetaMulSubOne : Differentiable ℂ zetaMulSubOne := by
  rw [← differentiableOn_univ]
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := (1 : ℂ)) Filter.univ_mem).mp
    ⟨?_, ?_⟩
  · intro z hz
    have hne : z ≠ 1 := by simpa using hz
    have hdiff : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) z :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hne)
    have hev : zetaMulSubOne =ᶠ[𝓝 z] (fun w : ℂ => (w - 1) * riemannZeta w) := by
      refine Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hne) (fun w hw => ?_)
      exact zetaMulSubOne_of_ne_one hw
    exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt
  · rw [← continuousWithinAt_compl_self]
    have htend : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (𝓝[≠] 1) (𝓝 1) :=
      riemannZeta_residue_one
    rw [ContinuousWithinAt, zetaMulSubOne_one]
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (zetaMulSubOne_of_ne_one hw).symm

/-- `zetaMulSubOne` is complex differentiable on the half-plane `Re(z) > -1`. -/
theorem differentiableOn_zetaMulSubOne_re_gt_neg_one :
    DifferentiableOn ℂ zetaMulSubOne {z : ℂ | -1 < z.re} :=
  differentiable_zetaMulSubOne.differentiableOn

/-- `zetaMulSubOne` is analytic on all of `ℂ`. -/
theorem analyticOnNhd_zetaMulSubOne :
    AnalyticOnNhd ℂ zetaMulSubOne Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr differentiable_zetaMulSubOne

/-- `zetaMulSubOne` is analytic on the half-plane `Re(z) > -1`. -/
theorem analyticOnNhd_zetaMulSubOne_re_gt_neg_one :
    AnalyticOnNhd ℂ zetaMulSubOne {z : ℂ | -1 < z.re} :=
  analyticOnNhd_zetaMulSubOne.mono (Set.subset_univ _)

/-! ### Part 4: 2-step Euler-Maclaurin integral and analytic continuation -/

private lemma continuousOn_ofReal_cpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (w : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ w) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  intro x hx
  exact (hasDerivAt_ofReal_cpow (lt_of_lt_of_le ha hx.1) w).continuousAt.continuousWithinAt

/-- The 2-step Euler-Maclaurin remainder integral `∫ u > 1, P₂(u) * u^(-(z + 2)) du`. -/
noncomputable def emIntegral (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (1 : ℝ), (P2 u : ℂ) * (u : ℂ) ^ (-(z + 2))

/-- The 2-step Euler-Maclaurin formula for `(z - 1) * ζ(z)`. -/
noncomputable def emZetaMulSubOne (z : ℂ) : ℂ :=
  1 + (1 / 2 : ℂ) * (z - 1) - (z - 1) * z * (z + 1) * emIntegral z

/-- Integrability of `P₂(u) * u^(-(z + 2))` on `(1, ∞)` for `Re(z) > -1`. -/
lemma integrableOn_P2_mul_cpow {z : ℂ} (hz : -1 < z.re) :
    IntegrableOn (fun u : ℝ => (P2 u : ℂ) * (u : ℂ) ^ (-(z + 2))) (Set.Ioi (1 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => (P2 u : ℂ) * (u : ℂ) ^ (-(z + 2)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hP2 : AEStronglyMeasurable (fun u : ℝ => (P2 u : ℂ)) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (Complex.continuous_ofReal.comp continuous_P2).aestronglyMeasurable
    exact hP2.mul (aestronglyMeasurable_ofReal_cpow (-(z + 2)))
  have hdom : IntegrableOn (fun u : ℝ => (1 / 8 : ℝ) * u ^ (-(z.re + 2))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(z.re + 2) < -1) zero_lt_one).const_mul (1 / 8)
  refine hdom.mono' hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
  have hu_pos : 0 < u := lt_trans zero_lt_one hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow hu_pos]
  have hre : (-(z + 2)).re = -(z.re + 2) := by simp
  rw [hre]
  exact mul_le_mul_of_nonneg_right (abs_P2_le u) (Real.rpow_nonneg hu_pos.le _)

/-- Holomorphicity of `emIntegral` on the half-plane `Re(z) > -1` via dominated differentiation. -/
theorem differentiableOn_emIntegral :
    DifferentiableOn ℂ emIntegral {z : ℂ | -1 < z.re} := by
  intro z₀ hz₀
  set δ : ℝ := (z₀.re + 1) / 3
  have hδ : 0 < δ := by
    have : -1 < z₀.re := hz₀
    dsimp [δ]; linarith
  set ε : ℝ := δ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  let F : ℂ → ℝ → ℂ := fun z u => (P2 u : ℂ) * (u : ℂ) ^ (-(z + 2))
  let F' : ℂ → ℝ → ℂ := fun z u => (P2 u : ℂ) * ((u : ℂ) ^ (-(z + 2)) * (-Complex.log (u : ℂ)))
  let bound : ℝ → ℝ := fun u => (1 / 8 : ℝ) * ε⁻¹ * u ^ (-(1 + 3 * δ / 2))
  have hball : Metric.ball z₀ δ ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hδ
  have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z => by
    have hP2 : AEStronglyMeasurable (fun u : ℝ => (P2 u : ℂ)) μ :=
      (Complex.continuous_ofReal.comp continuous_P2).aestronglyMeasurable
    exact hP2.mul (aestronglyMeasurable_ofReal_cpow (-(z + 2)))
  have hF_int : Integrable (F z₀) μ := integrableOn_P2_mul_cpow hz₀
  have hmeas_F' : AEStronglyMeasurable (F' z₀) μ := by
    have hlog : AEStronglyMeasurable (fun u : ℝ => -Complex.log (u : ℂ)) μ := by
      have hcont : ContinuousOn (fun u : ℝ => -(Real.log u : ℂ)) (Set.Ioi (1 : ℝ)) :=
        (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono (fun _ hu => ne_of_gt (lt_trans zero_lt_one hu)))).neg
      refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
      dsimp only
      rw [Complex.ofReal_log (lt_trans zero_lt_one hu).le]
    have hP2 : AEStronglyMeasurable (fun u : ℝ => (P2 u : ℂ)) μ :=
      (Complex.continuous_ofReal.comp continuous_P2).aestronglyMeasurable
    exact hP2.mul ((aestronglyMeasurable_ofReal_cpow (-(z₀ + 2))).mul hlog)
  have hbound_int : Integrable bound μ :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 3 * δ / 2) < -1) zero_lt_one).const_mul _
  have h_bound : ∀ᵐ u ∂μ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z u‖ ≤ bound u := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu z hz => ?_)
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    have hu1 : 1 ≤ u := hu.le
    have hre_z : -1 + 2 * δ < z.re := by
      have hdist : |z.re - z₀.re| < δ := by
        calc |z.re - z₀.re| = |(z - z₀).re| := by simp
          _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
          _ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hz
      have := abs_sub_lt_iff.1 hdist
      dsimp [δ] at *; linarith
    have hlog : Real.log u ≤ ε⁻¹ * u ^ ε := by
      have h1 := Real.log_le_rpow_div hu_pos.le hε
      linarith [show u ^ ε / ε = ε⁻¹ * u ^ ε by ring]
    have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hnorm_log : ‖-Complex.log (u : ℂ)‖ = Real.log u := by
      rw [norm_neg, ← Complex.ofReal_log hu_pos.le, Complex.norm_real, Real.norm_of_nonneg hlog_nonneg]
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow hu_pos, hnorm_log,
      show (-(z + 2)).re = -(z.re + 2) by simp]
    have hpow_z : u ^ (-(z.re + 2)) ≤ u ^ (-(1 + 2 * δ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
      linarith
    calc |P2 u| * (u ^ (-(z.re + 2)) * Real.log u)
        ≤ (1 / 8 : ℝ) * (u ^ (-(1 + 2 * δ)) * (ε⁻¹ * u ^ ε)) := by
          gcongr
          exact abs_P2_le u
      _ = (1 / 8 : ℝ) * ε⁻¹ * (u ^ (-(1 + 2 * δ)) * u ^ ε) := by ring
      _ = (1 / 8 : ℝ) * ε⁻¹ * u ^ (-(1 + 3 * δ / 2)) := by
          rw [← Real.rpow_add hu_pos]
          congr 2
          dsimp [ε]
          ring
  have h_diff : ∀ᵐ u ∂μ, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (fun z => F z u) (F' z u) z := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu z _ => ?_)
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hu))
    have h_exp : HasDerivAt (fun z : ℂ => -(z + 2)) (-1) z :=
      ((hasDerivAt_id z).add_const 2).neg
    have h_cpow := h_exp.const_cpow (Or.inl hu0)
    have h_mul := h_cpow.const_mul (P2 u : ℂ)
    refine h_mul.congr_deriv ?_
    dsimp only [F']
    ring
  have h_main := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    (Eventually.of_forall hmeas_F) hF_int hmeas_F' h_bound hbound_int h_diff
  exact h_main.2.differentiableAt.differentiableWithinAt

/-- Analyticity of `emIntegral` on `Re(z) > -1`. -/
theorem analyticOnNhd_emIntegral :
    AnalyticOnNhd ℂ emIntegral {z : ℂ | -1 < z.re} :=
  differentiableOn_emIntegral.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

/-- Holomorphicity of `emZetaMulSubOne` on `Re(z) > -1`. -/
theorem differentiableOn_emZetaMulSubOne :
    DifferentiableOn ℂ emZetaMulSubOne {z : ℂ | -1 < z.re} := by
  have hpoly1 : DifferentiableOn ℂ (fun z : ℂ => 1 + (1 / 2 : ℂ) * (z - 1)) {z : ℂ | -1 < z.re} := by
    fun_prop
  have hpoly2 : DifferentiableOn ℂ (fun z : ℂ => (z - 1) * z * (z + 1)) {z : ℂ | -1 < z.re} := by
    fun_prop
  exact hpoly1.sub (hpoly2.mul differentiableOn_emIntegral)

/-- Analyticity of `emZetaMulSubOne` on `Re(z) > -1`. -/
theorem analyticOnNhd_emZetaMulSubOne :
    AnalyticOnNhd ℂ emZetaMulSubOne {z : ℂ | -1 < z.re} :=
  differentiableOn_emZetaMulSubOne.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

/-! ### Step-by-step Euler-Maclaurin IBP on `[n, n + 1]` for `1 < z.re` -/

private lemma fract_sub_half_ae_eq (n : ℕ) :
    ∀ᵐ x ∂volume, x ∈ Set.uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ) →
      Int.fract x - 1 / 2 = x - (n : ℝ) - 1 / 2 := by
  have hne : ∀ᵐ x ∂volume, x ≠ ((n + 1 : ℕ) : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hxn hx
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  rw [Set.uIoc_of_le hle] at hx
  have hx1 : ((n : ℤ) : ℝ) ≤ x := by exact_mod_cast hx.1.le
  have hx2 : x < ((n : ℤ) : ℝ) + 1 := by
    have : x ≤ ((n + 1 : ℕ) : ℝ) := hx.2
    push_cast at this ⊢
    exact lt_of_le_of_ne this (by simpa using hxn)
  have hfl : ⌊x⌋ = (n : ℤ) := Int.floor_eq_iff.mpr ⟨hx1, hx2⟩
  rw [Int.fract, hfl]
  push_cast
  ring

private lemma ibp_step1 (z : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-z) =
      (1 / 2 : ℂ) * ((n : ℂ) ^ (-z) + ((n + 1 : ℕ) : ℂ) ^ (-z)) +
        z * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          ((Int.fract x - 1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1)) := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let u : ℝ → ℂ := fun x => ((x - (n : ℝ) - 1 / 2 : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun _ => 1
  let v : ℝ → ℂ := fun x => (x : ℂ) ^ (-z)
  let v' : ℝ → ℂ := fun x => -z * (x : ℂ) ^ (-(z + 1))
  have hu : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt u (u' x) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => t - (n : ℝ) - 1 / 2) 1 x :=
      ((hasDerivAt_id x).sub_const _).sub_const _
    simpa [u, u'] using h1.ofReal_comp
  have hv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt v (v' x) x := fun x hx => by
    rw [Set.uIcc_of_le hle] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    refine (hasDerivAt_ofReal_cpow hx_pos (-z)).congr_deriv ?_
    dsimp [v']
    rw [show (-z - 1 : ℂ) = -(z + 1) by ring]
  have hu' : IntervalIntegrable u' volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    intervalIntegrable_const
  have hv' : IntervalIntegrable v' volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    ((continuousOn_ofReal_cpow hn_pos hle (-(z + 1))).const_mul (-z)).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hLHS : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), u x * v' x =
      (-z) * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), u x * (x : ℂ) ^ (-(z + 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    dsimp [v']; ring
  have hcongr : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), u x * (x : ℂ) ^ (-(z + 1)) =
      ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((Int.fract x - 1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [fract_sub_half_ae_eq n] with x hx hmem
    rw [hx hmem]
  have hu1 : u ((n + 1 : ℕ) : ℝ) = (1 / 2 : ℂ) := by
    dsimp [u]; push_cast; ring
  have hu0 : u (n : ℝ) = (-1 / 2 : ℂ) := by
    dsimp [u]; push_cast; ring
  have hv1 : v ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℂ) ^ (-z) := by simp [v]
  have hv0 : v (n : ℝ) = (n : ℂ) ^ (-z) := by simp [v]
  have hRHS1 : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), u' x * v x =
      ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-z) := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    dsimp [u', v]; ring
  rw [hLHS, hcongr, hu1, hu0, hv1, hv0, hRHS1] at hibp
  linear_combination hibp

private lemma ibp_step2 (z : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((Int.fract x - 1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1)) =
      (z + 1) * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (P2 x : ℂ) * (x : ℂ) ^ (-(z + 2)) := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let w : ℝ → ℂ := fun x => (((1 / 2 : ℝ) * ((x - (n : ℝ)) ^ 2 - (x - (n : ℝ))) : ℝ) : ℂ)
  let w' : ℝ → ℂ := fun x => ((x - (n : ℝ) - 1 / 2 : ℝ) : ℂ)
  let q : ℝ → ℂ := fun x => (x : ℂ) ^ (-(z + 1))
  let q' : ℝ → ℂ := fun x => -(z + 1) * (x : ℂ) ^ (-(z + 2))
  have hw : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt w (w' x) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => t - (n : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
    have h2 : HasDerivAt (fun t : ℝ => (t - (n : ℝ)) ^ 2) (2 * (x - n) ^ (2 - 1) * 1) x := h1.pow 2
    have h3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ((t - (n : ℝ)) ^ 2 - (t - (n : ℝ))))
        (x - (n : ℝ) - 1 / 2) x := by
      refine ((h2.sub h1).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      ring
    simpa [w, w'] using h3.ofReal_comp
  have hq : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt q (q' x) x := fun x hx => by
    rw [Set.uIcc_of_le hle] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    refine (hasDerivAt_ofReal_cpow hx_pos (-(z + 1))).congr_deriv ?_
    dsimp [q']
    rw [show (-(z + 1) - 1 : ℂ) = -(z + 2) by ring]
  have hw' : IntervalIntegrable w' volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    have hcont : Continuous w' := by fun_prop
    exact hcont.continuousOn.intervalIntegrable
  have hq' : IntervalIntegrable q' volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    ((continuousOn_ofReal_cpow hn_pos hle (-(z + 2))).const_mul (-(z + 1))).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hw hq hw' hq'
  have hw1 : w ((n + 1 : ℕ) : ℝ) = 0 := by
    dsimp [w]; push_cast; norm_num
  have hw0 : w (n : ℝ) = 0 := by
    dsimp [w]; push_cast; norm_num
  have hLHS : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), w x * q' x =
      -(z + 1) * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (P2 x : ℂ) * (x : ℂ) ^ (-(z + 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [Set.uIoc_of_le hle] at hx
    have hx1 : ((n : ℤ) : ℝ) ≤ x := by exact_mod_cast hx.1.le
    have hx2 : x ≤ ((n : ℤ) : ℝ) + 1 := by
      have := hx.2
      push_cast at this ⊢
      exact this
    have hP2 : (P2 x : ℂ) = w x := by
      rw [P2_eq_on_Icc (n : ℤ) hx1 hx2]
      dsimp [w]
      push_cast
      rfl
    dsimp [q']
    rw [hP2]
    ring
  have hRHS : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), w' x * q x =
      ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((Int.fract x - 1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [fract_sub_half_ae_eq n] with x hx hmem
    dsimp [w', q]
    rw [hx hmem]
  rw [hLHS, hRHS, hw1, hw0] at hibp
  linear_combination hibp

private lemma eulerMaclaurin_step (z : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-z) =
      (1 / 2 : ℂ) * ((n : ℂ) ^ (-z) + ((n + 1 : ℕ) : ℂ) ^ (-z)) +
        z * (z + 1) * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (P2 x : ℂ) * (x : ℂ) ^ (-(z + 2)) := by
  rw [ibp_step1 z n hn, ibp_step2 z n hn]
  ring

private lemma sum_half_pair_telescope (z : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Ico 1 (N + 1),
        (1 / 2 : ℂ) * ((n : ℂ) ^ (-z) + ((n + 1 : ℕ) : ℂ) ^ (-z)) =
      (∑ n ∈ Finset.Icc 1 (N + 1), (n : ℂ) ^ (-z)) - (1 / 2 : ℂ) -
        (1 / 2 : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-z) := by
  induction N with
  | zero =>
    simp
    ring
  | succ N ih =>
    have hIco : Finset.Ico 1 (N + 2) = insert (N + 1) (Finset.Ico 1 (N + 1)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hIcc : Finset.Icc 1 (N + 2) = insert (N + 2) (Finset.Icc 1 (N + 1)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIco, Finset.sum_insert (by simp), ih, hIcc, Finset.sum_insert (by simp)]
    rw [show (((N + 1 : ℕ) + 1 : ℕ) : ℂ) = (N : ℂ) + 2 by push_cast; ring]
    ring

private lemma integral_one_to_succ_cpow {z : ℂ} (hz : z ≠ 1) (N : ℕ) :
    ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (x : ℂ) ^ (-z) =
      (z - 1)⁻¹ * (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - z)) := by
  have h1z : (1 - z : ℂ) ≠ 0 := sub_ne_zero.mpr hz.symm
  have hle : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) ((N + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => (1 - z)⁻¹ * (t : ℂ) ^ (1 - z)) ((x : ℂ) ^ (-z)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    refine ((hasDerivAt_ofReal_cpow hx_pos (1 - z)).const_mul (1 - z)⁻¹).congr_deriv ?_
    rw [← mul_assoc, inv_mul_cancel₀ h1z, one_mul, show (1 - z - 1 : ℂ) = -z by ring]
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-z)) volume 1 ((N + 1 : ℕ) : ℝ) :=
    (continuousOn_ofReal_cpow zero_lt_one hle (-z)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one]
  push_cast
  have hinv : (1 - z : ℂ)⁻¹ = -(z - 1)⁻¹ := by
    rw [← inv_neg]
    congr 1
    ring
  rw [hinv]
  ring

private lemma sum_Icc_one_succ_eq_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 (N + 1), f n = ∑ k ∈ Finset.range (N + 1), f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 2) = insert (N + 2) (Finset.Icc 1 (N + 1)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    conv_rhs => rw [show N + 2 = (N + 1) + 1 from rfl, Finset.sum_range_succ]
    abel

/-- Agreement of `zetaMulSubOne` and `emZetaMulSubOne` on `Re(z) > 1` by Euler-Maclaurin summation. -/
theorem eulerMaclaurin_zeta_of_re_gt_one {z : ℂ} (hz : 1 < z.re) :
    zetaMulSubOne z = emZetaMulSubOne z := by
  have hz_ne1 : z ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hz
    linarith
  have hfin : ∀ N : ℕ,
      (z - 1)⁻¹ * (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - z)) =
        (∑ n ∈ Finset.Icc 1 (N + 1), (n : ℂ) ^ (-z)) - (1 / 2 : ℂ) -
          (1 / 2 : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-z) +
          z * (z + 1) * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (P2 x : ℂ) * (x : ℂ) ^ (-(z + 2)) := by
    intro N
    have h1 : ((1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
    have hsumL : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (x : ℂ) ^ (-z) =
        ∑ n ∈ Finset.Ico 1 (N + 1), ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-z) := by
      rw [← h1]
      symm
      refine intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.le_add_left 1 N) (fun n hn => ?_)
      have hn1 : 1 ≤ n := hn.1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hle_n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      exact (continuousOn_ofReal_cpow hn_pos hle_n (-z)).intervalIntegrable
    have hsumR : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (P2 x : ℂ) * (x : ℂ) ^ (-(z + 2)) =
        ∑ n ∈ Finset.Ico 1 (N + 1),
          ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (P2 x : ℂ) * (x : ℂ) ^ (-(z + 2)) := by
      rw [← h1]
      symm
      refine intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.le_add_left 1 N) (fun n hn => ?_)
      have hn1 : 1 ≤ n := hn.1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hle_n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hP2 : ContinuousOn (fun x : ℝ => (P2 x : ℂ)) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
        (Complex.continuous_ofReal.comp continuous_P2).continuousOn
      exact (hP2.mul (continuousOn_ofReal_cpow hn_pos hle_n (-(z + 2)))).intervalIntegrable
    rw [← integral_one_to_succ_cpow hz_ne1 N, hsumL]
    have h_each : ∑ n ∈ Finset.Ico 1 (N + 1), ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-z) =
        ∑ n ∈ Finset.Ico 1 (N + 1),
          ((1 / 2 : ℂ) * ((n : ℂ) ^ (-z) + ((n + 1 : ℕ) : ℂ) ^ (-z)) +
            z * (z + 1) * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (P2 x : ℂ) * (x : ℂ) ^ (-(z + 2))) :=
      Finset.sum_congr rfl (fun n hn => eulerMaclaurin_step z n (Finset.mem_Ico.1 hn).1)
    rw [h_each, Finset.sum_add_distrib, sum_half_pair_telescope, ← Finset.mul_sum, ← hsumR]
  have hpow1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun x : ℝ => x ^ (-(z.re - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)
    refine (h0.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr (fun N => ?_)
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    dsimp only [Function.comp_def]
    rw [show (((N + 1 : ℕ) : ℂ)) = ((((N + 1 : ℕ) : ℝ)) : ℂ) by norm_cast, norm_ofReal_cpow hpos]
    simp [show -(z.re - 1) = 1 - z.re by ring]
  have hpow2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (-z)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun x : ℝ => x ^ (-z.re)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < z.re)
    refine (h0.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr (fun N => ?_)
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    dsimp only [Function.comp_def]
    rw [show (((N + 1 : ℕ) : ℂ)) = ((((N + 1 : ℕ) : ℝ)) : ℂ) by norm_cast, norm_ofReal_cpow hpos]
    simp
  have hsum_zeta : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 (N + 1), (n : ℂ) ^ (-z))
      atTop (𝓝 (riemannZeta z)) := by
    have hsumm : Summable (fun k : ℕ => 1 / ((k : ℂ) + 1) ^ z) := by
      refine Summable.of_norm ?_
      have hr : Summable (fun n : ℕ => ((n : ℝ) ^ z.re)⁻¹) := Real.summable_nat_rpow_inv.mpr hz
      have hr1 := (summable_nat_add_iff 1).mpr hr
      refine hr1.congr (fun k => ?_)
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [one_div, norm_inv, show ((k : ℂ) + 1) = ((((k + 1 : ℕ) : ℝ)) : ℂ) by push_cast; rfl,
        norm_ofReal_cpow hk_pos]
    have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℂ) + 1) ^ z)
        atTop (𝓝 (∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ z)) :=
      hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [← zeta_eq_tsum_one_div_nat_add_one_cpow hz] at htend
    refine htend.congr (fun N => ?_)
    rw [sum_Icc_one_succ_eq_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [one_div, Complex.cpow_neg]
    push_cast
    rfl
  have hint_em : Tendsto
      (fun N : ℕ => ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (P2 x : ℂ) * (x : ℂ) ^ (-(z + 2)))
      atTop (𝓝 (emIntegral z)) := by
    refine intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_P2_mul_cpow (by linarith)) ?_
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hLHS_t : Tendsto (fun N : ℕ => (z - 1)⁻¹ * (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - z)))
      atTop (𝓝 ((z - 1)⁻¹ * (1 - 0))) :=
    (tendsto_const_nhds.sub hpow1).const_mul _
  have hRHS_t : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 (N + 1), (n : ℂ) ^ (-z)) - (1 / 2 : ℂ) -
        (1 / 2 : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-z) +
        z * (z + 1) * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (P2 x : ℂ) * (x : ℂ) ^ (-(z + 2)))
      atTop (𝓝 (riemannZeta z - (1 / 2 : ℂ) - (1 / 2 : ℂ) * 0 + z * (z + 1) * emIntegral z)) :=
    (((hsum_zeta.sub tendsto_const_nhds).sub (hpow2.const_mul _)).add (hint_em.const_mul _))
  have hlim := tendsto_nhds_unique (hLHS_t.congr (fun N => hfin N)) hRHS_t
  simp only [sub_zero, mul_one, mul_zero] at hlim
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
  have hmul : (z - 1) * (z - 1)⁻¹ = (z - 1) * (riemannZeta z - 1 / 2 + z * (z + 1) * emIntegral z) :=
    congr_arg (fun w => (z - 1) * w) hlim
  rw [mul_inv_cancel₀ hz1] at hmul
  rw [zetaMulSubOne_of_ne_one hz_ne1, emZetaMulSubOne]
  linear_combination -hmul

private lemma isPreconnected_re_gt_neg_one :
    IsPreconnected {z : ℂ | -1 < z.re} := by
  have hconv : Convex ℝ {z : ℂ | -1 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by
      simp [Complex.add_re, Complex.real_smul]
    rw [hre]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
    · have ha1 : 0 < a * (x.re + 1) := mul_pos ha_pos (by linarith)
      have hb1 : 0 ≤ b * (y.re + 1) := mul_nonneg hb (by linarith)
      linarith
  exact hconv.isPreconnected

/-- **2-step Euler-Maclaurin identity** for `(z - 1) * ζ(z)` on the half-plane `Re(z) > -1`. -/
theorem eulerMaclaurin_zetaMulSubOne {z : ℂ} (hz : -1 < z.re) :
    zetaMulSubOne z = 1 + (1 / 2 : ℂ) * (z - 1) -
      (z - 1) * z * (z + 1) * ∫ u in Set.Ioi (1 : ℝ), (P2 u : ℂ) * (u : ℂ) ^ (-(z + 2)) := by
  change zetaMulSubOne z = emZetaMulSubOne z
  have hev : zetaMulSubOne =ᶠ[𝓝 (2 : ℂ)] emZetaMulSubOne := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
      (fun w hw => ?_)
    have hre : 1 < w.re := by
      have hdist : |w.re - (2 : ℂ).re| < 1 / 2 := by
        calc |w.re - (2 : ℂ).re| = |(w - 2).re| := by simp
          _ ≤ ‖w - 2‖ := Complex.abs_re_le_norm _
          _ < 1 / 2 := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hw
      simp only [Complex.re_ofNat] at hdist
      linarith [(abs_sub_lt_iff.1 hdist).2]
    exact eulerMaclaurin_zeta_of_re_gt_one hre
  exact analyticOnNhd_zetaMulSubOne_re_gt_neg_one.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_emZetaMulSubOne isPreconnected_re_gt_neg_one (by norm_num : (-1 : ℝ) < (2 : ℂ).re)
    hev hz

/-- Parameterized norm bound on `emIntegral z` for `-1 + δ ≤ Re(z)` (`δ > 0`). -/
theorem norm_emIntegral_le_of_re_ge {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hz : -1 + δ ≤ z.re) :
    ‖emIntegral z‖ ≤ (8 * δ)⁻¹ := by
  have hz' : -1 < z.re := by linarith
  have hle1 : ‖emIntegral z‖ ≤ ∫ u in Set.Ioi (1 : ℝ), ‖(P2 u : ℂ) * (u : ℂ) ^ (-(z + 2))‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hint_dom : IntegrableOn (fun u : ℝ => (1 / 8 : ℝ) * u ^ (-(z.re + 2))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(z.re + 2) < -1) zero_lt_one).const_mul (1 / 8)
  have hle2 : ∫ u in Set.Ioi (1 : ℝ), ‖(P2 u : ℂ) * (u : ℂ) ^ (-(z + 2))‖ ≤
      ∫ u in Set.Ioi (1 : ℝ), (1 / 8 : ℝ) * u ^ (-(z.re + 2)) := by
    refine MeasureTheory.setIntegral_mono_on (integrableOn_P2_mul_cpow hz').norm hint_dom
      measurableSet_Ioi (fun u hu => ?_)
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow hu_pos,
      show (-(z + 2)).re = -(z.re + 2) by simp]
    exact mul_le_mul_of_nonneg_right (abs_P2_le u) (Real.rpow_nonneg hu_pos.le _)
  have heval : ∫ u in Set.Ioi (1 : ℝ), (1 / 8 : ℝ) * u ^ (-(z.re + 2)) =
      (1 / 8 : ℝ) * (z.re + 1)⁻¹ := by
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith : -(z.re + 2) < -1) zero_lt_one, Real.one_rpow]
    have hnz : z.re + 1 ≠ 0 := by linarith
    have hnz2 : -(z.re + 2) + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hinv_le : (z.re + 1)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith)
  calc ‖emIntegral z‖
      ≤ ∫ u in Set.Ioi (1 : ℝ), (1 / 8 : ℝ) * u ^ (-(z.re + 2)) := le_trans hle1 hle2
    _ = (1 / 8 : ℝ) * (z.re + 1)⁻¹ := heval
    _ ≤ (1 / 8 : ℝ) * δ⁻¹ := by gcongr
    _ = (8 * δ)⁻¹ := by ring

/-- Uniform bound `‖emIntegral z‖ ≤ 1/2` on `Re(z) ≥ -3/4`. -/
theorem norm_emIntegral_le {z : ℂ} (hz : -(3 / 4 : ℝ) ≤ z.re) :
    ‖emIntegral z‖ ≤ (1 / 2 : ℝ) :=
  (norm_emIntegral_le_of_re_ge (by norm_num : (0 : ℝ) < 1 / 4) (by linarith)).trans_eq (by norm_num)

/-- Polynomial-in-`z` norm bound on `zetaMulSubOne z` for `Re(z) ≥ -3/4`. -/
theorem norm_zetaMulSubOne_le {z : ℂ} (hz : -(3 / 4 : ℝ) ≤ z.re) :
    ‖zetaMulSubOne z‖ ≤ 1 + (1 / 2 : ℝ) * ‖z - 1‖ + (1 / 2 : ℝ) * ‖z - 1‖ * ‖z‖ * ‖z + 1‖ := by
  have hz' : -1 < z.re := by linarith
  rw [eulerMaclaurin_zetaMulSubOne hz']
  change ‖1 + (1 / 2 : ℂ) * (z - 1) - (z - 1) * z * (z + 1) * emIntegral z‖ ≤ _
  have htri1 : ‖1 + (1 / 2 : ℂ) * (z - 1) - (z - 1) * z * (z + 1) * emIntegral z‖ ≤
      ‖1 + (1 / 2 : ℂ) * (z - 1)‖ + ‖(z - 1) * z * (z + 1) * emIntegral z‖ :=
    norm_sub_le _ _
  have htri2 : ‖1 + (1 / 2 : ℂ) * (z - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖(1 / 2 : ℂ) * (z - 1)‖ :=
    norm_add_le _ _
  have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have htail : ‖(z - 1) * z * (z + 1) * emIntegral z‖ ≤
      (1 / 2 : ℝ) * ‖z - 1‖ * ‖z‖ * ‖z + 1‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖z - 1‖ * ‖z‖ * ‖z + 1‖ * ‖emIntegral z‖
        ≤ ‖z - 1‖ * ‖z‖ * ‖z + 1‖ * (1 / 2 : ℝ) := by gcongr; exact norm_emIntegral_le hz
      _ = (1 / 2 : ℝ) * ‖z - 1‖ * ‖z‖ * ‖z + 1‖ := by ring
  calc ‖1 + (1 / 2 : ℂ) * (z - 1) - (z - 1) * z * (z + 1) * emIntegral z‖
      ≤ (1 + (1 / 2 : ℝ) * ‖z - 1‖) + (1 / 2 : ℝ) * ‖z - 1‖ * ‖z‖ * ‖z + 1‖ := by
        have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
        rw [norm_mul, h12] at htri2
        linarith [htri1, htri2, htail]
    _ = 1 + (1 / 2 : ℝ) * ‖z - 1‖ + (1 / 2 : ℝ) * ‖z - 1‖ * ‖z‖ * ‖z + 1‖ := by ring

/-- Cubic imaginary-part growth bound `‖zetaMulSubOne z‖ ≤ (|Im(z)| + 5)³` on `-3/4 ≤ Re(z) ≤ 5`. -/
theorem norm_zetaMulSubOne_le_im_add_five_cube {z : ℂ}
    (hz1 : -(3 / 4 : ℝ) ≤ z.re) (hz2 : z.re ≤ 5) :
    ‖zetaMulSubOne z‖ ≤ (|z.im| + 5) ^ 3 := by
  have hz_sub : ‖z - 1‖ ≤ |z.im| + 5 := by
    have hre : |z.re - 1| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |z.re - 1| + |z.im| := by simp
      _ ≤ 5 + |z.im| := by linarith
      _ = |z.im| + 5 := by ring
  have hz_norm : ‖z‖ ≤ |z.im| + 5 := by
    have hre : |z.re| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ 5 + |z.im| := by linarith
      _ = |z.im| + 5 := by ring
  have hz_add : ‖z + 1‖ ≤ |z.im| + 6 := by
    have hre : |z.re + 1| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ‖z + 1‖ ≤ |(z + 1).re| + |(z + 1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |z.re + 1| + |z.im| := by simp
      _ ≤ 6 + |z.im| := by linarith
      _ = |z.im| + 6 := by ring
  have hpoly : 1 + (1 / 2 : ℝ) * (|z.im| + 5) +
      (1 / 2 : ℝ) * (|z.im| + 5) * (|z.im| + 5) * (|z.im| + 6) ≤ (|z.im| + 5) ^ 3 := by
    set t : ℝ := |z.im|
    have ht : 0 ≤ t := abs_nonneg _
    have h1 : 20 * (t + 5) ≤ (t + 5) * (t + 5) * (t + 4) := by
      have h20 : 20 ≤ (t + 5) * (t + 4) := by
        have : 0 ≤ t * t + 9 * t := by positivity
        linarith
      calc 20 * (t + 5) ≤ ((t + 5) * (t + 4)) * (t + 5) :=
          mul_le_mul_of_nonneg_right h20 (by linarith)
        _ = (t + 5) * (t + 5) * (t + 4) := by ring
    have hpos2 : 0 ≤ (t + 5) * (t + 5) * (t + 4) - (t + 5) - 2 := by linarith
    have hdiff : (t + 5) ^ 3 - (1 + (1 / 2 : ℝ) * (t + 5) +
        (1 / 2 : ℝ) * (t + 5) * (t + 5) * (t + 6)) =
        (1 / 2 : ℝ) * ((t + 5) * (t + 5) * (t + 4) - (t + 5) - 2) := by ring
    linarith
  calc ‖zetaMulSubOne z‖
      ≤ 1 + (1 / 2 : ℝ) * ‖z - 1‖ + (1 / 2 : ℝ) * ‖z - 1‖ * ‖z‖ * ‖z + 1‖ :=
        norm_zetaMulSubOne_le hz1
    _ ≤ 1 + (1 / 2 : ℝ) * (|z.im| + 5) +
        (1 / 2 : ℝ) * (|z.im| + 5) * (|z.im| + 5) * (|z.im| + 6) := by
        gcongr
    _ ≤ (|z.im| + 5) ^ 3 := hpoly

/-! ### Part 5: Lower bound on `Re(z) = 2` -/

/-- Uniform lower bound `1/4 ≤ ‖ζ(2 + i t)‖` along the vertical line `Re(z) = 2`. -/
theorem norm_riemannZeta_two_add_I_mul_ge (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta (2 + Complex.I * t)‖ := by
  set z : ℂ := 2 + Complex.I * t
  have hz_re : z.re = 2 := by simp [z]
  have hz1 : 1 < z.re := by linarith
  have hsumm_r : Summable (fun k : ℕ => 1 / ((k : ℝ) + 2) ^ 2) := by
    have hr : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    refine ((summable_nat_add_iff 2).mpr hr).congr (fun k => ?_)
    rw [one_div]
    norm_cast
  have hsumm_c : Summable (fun k : ℕ => 1 / ((k : ℂ) + 1) ^ z) := by
    refine Summable.of_norm ?_
    have hr : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    refine ((summable_nat_add_iff 1).mpr hr).congr (fun k => ?_)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [one_div, norm_inv, show ((k : ℂ) + 1) = ((((k + 1 : ℕ) : ℝ)) : ℂ) by push_cast; rfl,
      norm_ofReal_cpow hk_pos, hz_re]
  have hsumm_tail : Summable (fun k : ℕ => ‖1 / ((k : ℂ) + 2) ^ z‖) := by
    refine hsumm_r.congr (fun k => ?_)
    have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    simp only [one_div, norm_inv]
    rw [show ((k : ℂ) + 2) = ((((k + 2 : ℕ) : ℝ)) : ℂ) by push_cast; rfl,
      norm_ofReal_cpow hk_pos, hz_re]
    norm_cast
  have hsplit : riemannZeta z = 1 + ∑' k : ℕ, 1 / ((k : ℂ) + 2) ^ z := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz1, hsumm_c.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one]
    congr 1
    refine tsum_congr (fun k => ?_)
    congr 2
    push_cast
    ring
  have htail_bound : ∑' k : ℕ, (1 / ((k : ℝ) + 2) ^ 2) ≤ (3 / 4 : ℝ) := by
    have hsumm3 : Summable (fun k : ℕ => 1 / ((k : ℝ) + 3) ^ 2) := by
      refine ((summable_nat_add_iff 1).mpr hsumm_r).congr (fun k => ?_)
      push_cast
      rw [show ((k : ℝ) + 1 + 2) = ((k : ℝ) + 3) by ring]
    rw [hsumm_r.tsum_eq_zero_add]
    have h0 : (1 / (((0 : ℕ) : ℝ) + 2) ^ 2) = (1 / 4 : ℝ) := by norm_num
    have h3_le : ∑' k : ℕ, (1 / ((k : ℝ) + 3) ^ 2) ≤ (1 / 2 : ℝ) := by
      have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 3) ^ 2) ≤ (1 / 2 : ℝ) := by
        intro N
        have hstep : ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 3) ^ 2) ≤
            ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
          have hsub : 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) =
              1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
            field_simp
            ring
          rw [hsub]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hmul : ((k : ℝ) + 2) * ((k : ℝ) + 3) ≤ ((k : ℝ) + 3) * ((k : ℝ) + 3) :=
            mul_le_mul_of_nonneg_right (by linarith) hk3.le
          linarith [sq ((k : ℝ) + 3)]
        have htele : ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) =
            (1 / 2 : ℝ) - 1 / ((N : ℝ) + 2) := by
          have hsub := Finset.sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) + 2)) N
          have hcast : (fun k : ℕ => 1 / ((k : ℝ) + 2) - 1 / (((k + 1 : ℕ) : ℝ) + 2)) =
              (fun k : ℕ => 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) := by
            ext k
            congr 2
            push_cast
            ring
          rw [← hcast]
          simpa using hsub
        have hnonneg : (0 : ℝ) ≤ 1 / ((N : ℝ) + 2) := by positivity
        linarith
      exact le_of_tendsto hsumm3.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart)
    have htsum_eq : ∑' k : ℕ, (1 / (((k + 1 : ℕ) : ℝ) + 2) ^ 2) =
        ∑' k : ℕ, (1 / ((k : ℝ) + 3) ^ 2) := by
      refine tsum_congr (fun k => ?_)
      push_cast
      rw [show ((k : ℝ) + 1 + 2) = ((k : ℝ) + 3) by ring]
    rw [h0, htsum_eq]
    linarith
  have hnorm_tail : ‖∑' k : ℕ, 1 / ((k : ℂ) + 2) ^ z‖ ≤ (3 / 4 : ℝ) := by
    calc ‖∑' k : ℕ, 1 / ((k : ℂ) + 2) ^ z‖
        ≤ ∑' k : ℕ, ‖1 / ((k : ℂ) + 2) ^ z‖ := norm_tsum_le_tsum_norm hsumm_tail
      _ = ∑' k : ℕ, (1 / ((k : ℝ) + 2) ^ 2) := by
          refine tsum_congr (fun k => ?_)
          have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
          simp only [one_div, norm_inv]
          rw [show ((k : ℂ) + 2) = ((((k + 2 : ℕ) : ℝ)) : ℂ) by push_cast; rfl,
            norm_ofReal_cpow hk_pos, hz_re]
          norm_cast
      _ ≤ (3 / 4 : ℝ) := htail_bound
  have htri : (1 : ℝ) - ‖∑' k : ℕ, 1 / ((k : ℂ) + 2) ^ z‖ ≤
      ‖1 + ∑' k : ℕ, 1 / ((k : ℂ) + 2) ^ z‖ := by
    have h1 := norm_sub_le (1 + ∑' k : ℕ, 1 / ((k : ℂ) + 2) ^ z) (∑' k : ℕ, 1 / ((k : ℂ) + 2) ^ z)
    simp only [add_sub_cancel_right, norm_one] at h1
    linarith
  rw [hsplit]
  linarith

/-- Uniform lower bound `1/4 ≤ ‖zetaMulSubOne (2 + i t)‖` along `Re(z) = 2`. -/
theorem norm_zetaMulSubOne_two_add_I_mul_ge (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖zetaMulSubOne (2 + Complex.I * t)‖ := by
  set z : ℂ := 2 + Complex.I * t
  have hz_ne1 : z ≠ 1 := by
    intro h
    have hre := congr_arg Complex.re h
    simp [z] at hre
  have hz_sub_ge : (1 : ℝ) ≤ ‖z - 1‖ := by
    have hre : (z - 1).re = 1 := by simp [z]; norm_num
    calc (1 : ℝ) = |(z - 1).re| := by rw [hre, abs_one]
      _ ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
  have hzeta_ge : (1 / 4 : ℝ) ≤ ‖riemannZeta z‖ := norm_riemannZeta_two_add_I_mul_ge t
  rw [zetaMulSubOne_of_ne_one hz_ne1, norm_mul]
  calc (1 / 4 : ℝ) = 1 * (1 / 4 : ℝ) := by ring
    _ ≤ ‖z - 1‖ * ‖riemannZeta z‖ :=
        mul_le_mul hz_sub_ge hzeta_ge (by norm_num) (norm_nonneg _)

/-- Nonvanishing of `zetaMulSubOne` on the vertical line `Re(z) = 2`. -/
theorem zetaMulSubOne_two_add_I_mul_ne_zero (t : ℝ) :
    zetaMulSubOne (2 + Complex.I * t) ≠ 0 := by
  intro h
  have hge := norm_zetaMulSubOne_two_add_I_mul_ge t
  rw [h, norm_zero] at hge
  linarith

end VonKoch
