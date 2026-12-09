module

public import VonKoch.ZeroCount
public import Mathlib.Analysis.Complex.CanonicalDecomposition
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section

open Real Complex MeasureTheory Metric Finset Filter MeromorphicOn
open scoped Topology Classical Pointwise

namespace VonKoch

/-!
### Local Blaschke / canonical decomposition representation for `logDeriv ζ`
-/

private lemma logDeriv_zetaMulSubOne_eq {s : ℂ} (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    logDeriv zetaMulSubOne s = logDeriv riemannZeta s + (s - 1)⁻¹ := by
  have hev : zetaMulSubOne =ᶠ[𝓝 s] (fun w : ℂ => (w - 1) * riemannZeta w) := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
    simp [zetaMulSubOne, hw]
  have h1 : logDeriv zetaMulSubOne s = logDeriv (fun w : ℂ => (w - 1) * riemannZeta w) s :=
    (logDeriv_congr_nhds hev).eq_of_nhds
  rw [h1]
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hd_sub : DifferentiableAt ℂ (fun w : ℂ => w - 1) s :=
    differentiableAt_id.sub (differentiableAt_const 1)
  have hd_zeta : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hmul := logDeriv_fun_mul (x := s) hsub_ne hζ hd_sub hd_zeta
  have hld_sub : logDeriv (fun w : ℂ => w - 1) s = (s - 1)⁻¹ := by
    rw [logDeriv_apply]
    have hd : deriv (fun w : ℂ => w - 1) s = 1 := by
      simp
    rw [hd, one_div]
  rw [hmul, hld_sub, add_comm]

private lemma logDeriv_canonicalFactor_eq {R : ℝ} (hR : 0 < R) {u z : ℂ}
    (hu : u ∈ Metric.ball 0 R) (hz : z ∈ Metric.closedBall 0 R) (hzu : z ≠ u) :
    logDeriv (Complex.canonicalFactor R u) z =
      -(starRingEnd ℂ u) / ((R : ℂ) ^ 2 - starRingEnd ℂ u * z) - (z - u)⁻¹ := by
  have hnum_ne : (R : ℂ) ^ 2 - starRingEnd ℂ u * z ≠ 0 := by
    simp only [Metric.mem_ball, dist_zero_right, Metric.mem_closedBall] at hu hz
    intro h0
    have heq : (R : ℂ) ^ 2 = starRingEnd ℂ u * z := sub_eq_zero.mp h0
    have hnorm := congrArg norm heq
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hnorm
    have hlt : ‖u‖ * ‖z‖ < R * R := by
      calc ‖u‖ * ‖z‖ ≤ ‖u‖ * R := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
        _ < R * R := mul_lt_mul_of_pos_right hu hR
    rw [sq] at hnorm
    linarith
  have hden_ne : (R : ℂ) * (z - u) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (sub_ne_zero.mpr hzu)
  have hdiv : Complex.canonicalFactor R u =
      (fun w => (R : ℂ) ^ 2 - starRingEnd ℂ u * w) / (fun w => (R : ℂ) * (w - u)) := rfl
  rw [hdiv, logDeriv_div z hnum_ne hden_ne (by fun_prop) (by fun_prop)]
  rw [logDeriv_const_mul z (R : ℂ) (Complex.ofReal_ne_zero.mpr hR.ne')]
  have hd_num : deriv (fun w : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ u * w) z = -starRingEnd ℂ u := by
    have h : HasDerivAt (fun w : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ u * w) (-starRingEnd ℂ u) z := by
      have := ((hasDerivAt_id z).const_mul (starRingEnd ℂ u)).const_sub ((R : ℂ) ^ 2)
      simpa using this
    exact h.deriv
  have hd_den : deriv (fun w : ℂ => w - u) z = 1 := by
    simp
  simp only [logDeriv_apply, hd_num, hd_den, one_div]

/-- Generic divisor translation helper for `f w = g (c + w)`. -/
private lemma divisor_add_const_eq {g : ℂ → ℂ} {c : ℂ} {U V : Set ℂ}
    (hset : U + ({c} : Set ℂ) = V) (u : ℂ) :
    MeromorphicOn.divisor (fun w => g (c + w)) U u = MeromorphicOn.divisor g V (c + u) := by
  have h3 := MeromorphicOn.divisor_fun_comp_add_const_eq_divisor
    (U := U) (c := c) (x := c + u) (f := g)
  rw [hset] at h3
  have hsub : c + u - c = u := by ring
  rw [hsub] at h3
  simpa only [add_comm c] using h3

/-- Helper: divisor translation on `closedBall 0 r`. -/
private lemma divisor_fun_add_const {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (u : ℂ) :
    MeromorphicOn.divisor (fun w => g (c + w)) (Metric.closedBall 0 r) u =
      MeromorphicOn.divisor g (Metric.closedBall c r) (c + u) := by
  refine divisor_add_const_eq ?_ u
  ext y
  simp only [Set.mem_add, Set.mem_singleton_iff, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨w, hw, z, rfl, rfl⟩; simpa [add_sub_cancel_right] using hw
  · intro hy; exact ⟨y - c, by simpa using hy, c, rfl, by ring⟩

/-- Helper: divisor translation on `ball 0 r`. -/
private lemma divisor_ball_fun_add_const {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (u : ℂ) :
    MeromorphicOn.divisor (fun w => g (c + w)) (Metric.ball 0 r) u =
      MeromorphicOn.divisor g (Metric.ball c r) (c + u) := by
  refine divisor_add_const_eq ?_ u
  ext y
  simp only [Set.mem_add, Set.mem_singleton_iff, Metric.mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨w, hw, z, rfl, rfl⟩; simpa [add_sub_cancel_right] using hw
  · intro hy; exact ⟨y - c, by simpa using hy, c, rfl, by ring⟩

/-- Analyticity of shifted `zetaMulSubOne` on `ℂ`. -/
private lemma analyticOnNhd_zetaMulSubOne_shift (c : ℂ) :
    AnalyticOnNhd ℂ (fun w => zetaMulSubOne (c + w)) Set.univ := by
  intro w _
  exact (analyticOnNhd_zetaMulSubOne (c + w) (Set.mem_univ _)).comp
    (analyticAt_const.add (analyticAt_id (𝕜 := ℂ) (z := w)))

/-- Helper: divisor sum bounds on open `ball 0 (11/4)` and `sphere 0 (11/4)` from the closed-ball bound. -/
private lemma ecanonical_divisor_bounds (B₀ : ℝ)
    (hB₀ : ∀ t : ℝ, ∑ᶠ v, (MeromorphicOn.divisor zetaMulSubOne
      (Metric.closedBall (2 + Complex.I * t) (11 / 4 : ℝ)) v : ℝ) ≤ B₀ * Real.log (|t| + 10))
    (t : ℝ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) h (11 / 4 : ℝ)) :
    (∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10)) ∧
    (∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10)) := by
  let c : ℂ := 2 + Complex.I * t
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  have hf_ana_univ : AnalyticOnNhd ℂ f Set.univ := analyticOnNhd_zetaMulSubOne_shift c
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
    hf_ana_univ.mono (Set.subset_univ _)
  have hfin_cb := divisor_real_hasFiniteSupport (f := f) (isCompact_closedBall 0 (11 / 4 : ℝ))
  have hdiv_f_closedBall :
      ∑ᶠ u, (MeromorphicOn.divisor f (Metric.closedBall 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10) := by
    have hbi :
        ∑ᶠ u, (MeromorphicOn.divisor f (Metric.closedBall 0 (11 / 4 : ℝ)) u : ℝ) =
          ∑ᶠ v, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c (11 / 4 : ℝ)) v : ℝ) := by
      refine finsum_eq_of_bijective (c + ·) (Equiv.addLeft c).bijective (fun u => ?_)
      dsimp [f]
      rw [divisor_fun_add_const]
    rw [hbi]
    exact hB₀ t
  constructor
  · have hfin_b : (fun u => (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ)).HasFiniteSupport := by
      refine D.meromorphicOn.divisor_ball_support_finite.subset (fun u hu => ?_)
      intro h0; apply hu; dsimp [f, c]; simp [h0]
    refine le_trans (finsum_le_finsum hfin_b hfin_cb (fun u => ?_)) hdiv_f_closedBall
    by_cases hub : u ∈ Metric.ball 0 (11 / 4 : ℝ)
    · have hucb : u ∈ Metric.closedBall 0 (11 / 4 : ℝ) := Metric.ball_subset_closedBall hub
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf_ana.mono Metric.ball_subset_closedBall) hub,
        MeromorphicOn.AnalyticOnNhd.divisor_apply hf_ana hucb]
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem, hub]
      exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_ana u
  · have hfin_s := divisor_real_hasFiniteSupport (f := f) (isCompact_sphere 0 (11 / 4 : ℝ))
    refine le_trans (finsum_le_finsum hfin_s hfin_cb (fun u => ?_)) hdiv_f_closedBall
    by_cases hus : u ∈ Metric.sphere 0 (11 / 4 : ℝ)
    · have hucb : u ∈ Metric.closedBall 0 (11 / 4 : ℝ) := Metric.sphere_subset_closedBall hus
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf_ana.mono Metric.sphere_subset_closedBall) hus,
        MeromorphicOn.AnalyticOnNhd.divisor_apply hf_ana hucb]
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hus]
      exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_ana u

/-- Step A: Upper bound on `Real.log ‖h w‖` on `ball 0 (5 / 2)` via Poisson kernel integral. -/
private lemma ecanonical_h_log_upper (B₀ : ℝ) (t : ℝ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) h (11 / 4 : ℝ))
    (hdiv_sphere_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (5 / 2 : ℝ)) :
    Real.log ‖h w‖ ≤ (3 + Real.log 4 * B₀) * Real.log (|t| + 10) := by
  let c : ℂ := 2 + Complex.I * t
  let f : ℂ → ℂ := fun z => zetaMulSubOne (c + z)
  have hR_pos : (0 : ℝ) < (11 / 4 : ℝ) := by norm_num
  have ht10_ge : (10 : ℝ) ≤ |t| + 10 := by linarith [abs_nonneg t]
  have hlog10_pos : 0 < Real.log (|t| + 10) := Real.log_pos (by linarith)
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
    (analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)
  have hwR : w ∈ Metric.ball (0 : ℂ) (11 / 4 : ℝ) := Metric.ball_subset_ball (by norm_num) hw
  have hPJ := Complex.ECanonicalDecomp.circleAverage_poissonKernel_smul_log_norm D hwR
  have hPJ_le : Real.circleAverage (poissonKernel 0 w • (Real.log ‖f ·‖)) 0 (11 / 4 : ℝ) ≤
      3 * Real.log (|t| + 10) := by
    let M : ℝ := (|t| + 10) ^ 3
    have hM_log : Real.log M = 3 * Real.log (|t| + 10) := by
      dsimp [M]; rw [Real.log_pow]; norm_num
    have hpk_cont : ContinuousOn (poissonKernel 0 w) (Metric.sphere (0 : ℂ) |(11 / 4 : ℝ)|) := by
      rw [abs_of_pos hR_pos]
      intro z hz
      have hzw : (z - 0) - (w - 0) ≠ 0 := by
        rw [Metric.mem_sphere, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right] at hwR
        intro h0
        have : z = w := by linear_combination h0
        subst this; linarith
      change ContinuousWithinAt (fun x => poissonKernel 0 w x) (Metric.sphere 0 (11 / 4 : ℝ)) z
      simp_rw [poissonKernel_def]
      refine ContinuousAt.continuousWithinAt ?_
      fun_prop (disch := simpa using hzw)
    have hci_f : CircleIntegrable (fun z => Real.log ‖f z‖) 0 (11 / 4 : ℝ) := by
      have hm : MeromorphicOn f (Metric.sphere (0 : ℂ) |(11 / 4 : ℝ)|) := by
        rw [abs_of_pos hR_pos]
        exact (hf_ana.mono Metric.sphere_subset_closedBall).meromorphicOn
      exact hm.circleIntegrable_log_norm
    have hci1 : CircleIntegrable (poissonKernel 0 w • (fun z => Real.log ‖f z‖)) 0 (11 / 4 : ℝ) :=
      hci_f.continuousOn_smul hpk_cont
    have hci_const : CircleIntegrable (fun _ : ℂ => Real.log M) 0 (11 / 4 : ℝ) :=
      intervalIntegrable_const
    have hci2 : CircleIntegrable (poissonKernel 0 w • (fun _ : ℂ => Real.log M)) 0 (11 / 4 : ℝ) :=
      hci_const.continuousOn_smul hpk_cont
    have hmono := Real.circleAverage_mono hci1 hci2 (fun z hz => ?_)
    · have hharm : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => Real.log M)
          (Metric.closedBall 0 (11 / 4 : ℝ)) :=
        fun _ _ => InnerProductSpace.harmonicAt_const (Real.log M)
      rw [InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hharm hwR] at hmono
      linarith [hM_log]
    · rw [abs_of_pos hR_pos, Metric.mem_sphere, dist_zero_right] at hz
      have hw_norm : ‖w‖ < (11 / 4 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hwR
      have hpk_nn : 0 ≤ poissonKernel 0 w z := by
        rw [poissonKernel_def, sub_zero, sub_zero]
        have hsq : ‖w‖ ^ 2 ≤ (11 / 4 : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg w]) hw_norm.le
        have hnum : 0 ≤ ‖z‖ ^ 2 - ‖w‖ ^ 2 := by rw [hz]; linarith
        exact div_nonneg hnum (sq_nonneg _)
      have hfz_le : ‖f z‖ ≤ M := by
        have hre_sub : |(c + z).re - c.re| ≤ ‖z‖ := by
          simpa [Complex.add_re] using Complex.abs_re_le_norm z
        have hc_re : c.re = 2 := by simp [c]
        have hc_im : c.im = t := by simp [c]
        have hre_bnd := abs_le.1 (le_trans hre_sub hz.le)
        have hz_re1 : -(3 / 4 : ℝ) ≤ (c + z).re := by linarith [hre_bnd.1]
        have hz_re2 : (c + z).re ≤ 5 := by linarith [hre_bnd.2]
        have hz_im : |(c + z).im| + 5 ≤ |t| + 10 := by
          have htri : |(c + z).im| ≤ |z.im| + |c.im| := by
            simpa [Complex.add_im] using (abs_add_le c.im z.im).trans_eq (add_comm _ _)
          have him_z : |z.im| ≤ (11 / 4 : ℝ) := le_trans (Complex.abs_im_le_norm z) hz.le
          rw [hc_im] at htri
          linarith
        have hbd := norm_zetaMulSubOne_le_im_add_five_cube hz_re1 hz_re2
        exact le_trans hbd (pow_le_pow_left₀ (by positivity) hz_im 3)
      have hlog_fz : Real.log ‖f z‖ ≤ Real.log M := by
        by_cases hfz0 : ‖f z‖ = 0
        · rw [hfz0, Real.log_zero, hM_log]; positivity
        · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfz0)) hfz_le
      simp only [Pi.smul_apply', smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hlog_fz hpk_nn
  have hsph_lb : -(Real.log 4 * B₀ * Real.log (|t| + 10)) ≤
      ∑ᶠ u, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) * Real.log ‖w - u‖ := by
    have hfin_s := divisor_real_hasFiniteSupport (f := f) (isCompact_sphere 0 (11 / 4 : ℝ))
    have hfin_sm : (fun u => (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) *
        Real.log ‖w - u‖).HasFiniteSupport :=
      hfin_s.subset (fun u hu => by intro h0; apply hu; simp [h0])
    have hfin_mul : (fun u => -(Real.log 4 *
        (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ))).HasFiniteSupport :=
      hfin_s.subset (fun u hu => by intro h0; apply hu; simp [h0])
    have hterm : ∀ u, -(Real.log 4 * (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ)) ≤
        (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) * Real.log ‖w - u‖ := by
      intro u
      by_cases hus : u ∈ Metric.sphere (0 : ℂ) (11 / 4 : ℝ)
      · have hu_norm : ‖u‖ = (11 / 4 : ℝ) := by simpa [Metric.mem_sphere, dist_zero_right] using hus
        have hw_norm : ‖w‖ < (5 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hwu : (1 / 4 : ℝ) ≤ ‖w - u‖ := by
          have htri := norm_sub_norm_le u w
          rw [norm_sub_rev w u]
          linarith
        have hlog_wu : -Real.log 4 ≤ Real.log ‖w - u‖ := by
          rw [show -Real.log 4 = Real.log (1 / 4 : ℝ) by rw [one_div, Real.log_inv]]
          exact Real.log_le_log (by norm_num) hwu
        have hdn : (0 : ℝ) ≤ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) := by
          exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg
            ((analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)) u
        calc -(Real.log 4 * (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ))
            = (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) * (-Real.log 4) := by ring
          _ ≤ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) * Real.log ‖w - u‖ :=
              mul_le_mul_of_nonneg_left hlog_wu hdn
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hus]
        simp
    have hsum_le := finsum_le_finsum hfin_mul hfin_sm hterm
    have hmul_sum :
        ∑ᶠ u, -(Real.log 4 * (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ)) =
          -Real.log 4 * ∑ᶠ u, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) := by
      have hfin_s_set : (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).support.Finite :=
        (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).finiteSupport (isCompact_sphere 0 (11 / 4 : ℝ))
      lift (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).support to Finset ℂ
        using hfin_s_set with ts hts
      have h1 : ∑ᶠ u, -(Real.log 4 * (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ)) =
          ∑ u ∈ ts, -(Real.log 4 * (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ)) := by
        refine finsum_eq_sum_of_support_subset _ (fun u hu => ?_)
        rw [hts]; intro h0; apply hu; simp [h0]
      have h2 : ∑ᶠ u, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) =
          ∑ u ∈ ts, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) := by
        refine finsum_eq_sum_of_support_subset _ (fun u hu => ?_)
        rw [hts]; intro h0; apply hu; simp [h0]
      rw [h1, h2, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [hmul_sum] at hsum_le
    have hl4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hmul_le := mul_le_mul_of_nonneg_left hdiv_sphere_le hl4_pos
    linarith
  linarith

/-- Canonical factor norm identity and `1 ≤ ‖canonicalFactor (11/4) i 0‖ ≤ 11/4`
    for points `i` in the divisor support of shifted `zetaMulSubOne`. -/
private lemma norm_canonicalFactor_at_zero_of_mem_divisor_ball {c i : ℂ} (hc : c.re = 2)
    (hib : i ∈ (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.ball 0 (11 / 4 : ℝ))).support) :
    ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ = (11 / 4 : ℝ) / ‖i‖ ∧
      1 ≤ ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ ∧
      ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ ≤ 11 / 4 := by
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  have hR_pos : (0 : ℝ) < (11 / 4 : ℝ) := by norm_num
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
    (analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)
  have hi_mem : i ∈ Metric.ball 0 (11 / 4 : ℝ) :=
    (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain hib
  have hi_ne0 : f i = 0 := by
    by_contra hne
    have h0 := (hf_ana i (Metric.ball_subset_closedBall hi_mem)).analyticOrderAt_eq_zero.2 hne
    have hdiv0 : MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i = 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf_ana.mono Metric.ball_subset_closedBall) hi_mem, h0]
      simp
    rw [Function.mem_support, hdiv0] at hib
    exact hib rfl
  have hre_lt1 : (c + i).re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 hge) (zetaMulSubOne_eq_zero_iff.1 hi_ne0).2
  have hi_re : i.re < -1 := by simp only [Complex.add_re] at hre_lt1; linarith
  have hi_gt1 : 1 < ‖i‖ := by
    have : 1 < |i.re| := by rw [abs_of_neg (by linarith)]; linarith
    exact lt_of_lt_of_le this (Complex.abs_re_le_norm i)
  have hi_ltR : ‖i‖ < (11 / 4 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hi_mem
  have hcf_norm : ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ = (11 / 4 : ℝ) / ‖i‖ := by
    rw [Complex.canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hR_pos.le, norm_neg]
    have hi_pos : 0 < ‖i‖ := by linarith
    field_simp
  refine ⟨hcf_norm, ?_, ?_⟩
  · rw [hcf_norm, one_le_div (by linarith)]; exact hi_ltR.le
  · rw [hcf_norm]; exact div_le_self hR_pos.le hi_gt1.le

/-- Step B1: Bound on the ball canonical-factor sum at `0`. -/
private lemma ecanonical_h_log_zero_ball_term (B₀ : ℝ) (hB₀_pos : 0 < B₀) (t : ℝ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) h (11 / 4 : ℝ))
    (hdiv_ball_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10)) :
    |∑ᶠ i, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
      Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖| ≤
      Real.log (11 / 4) * B₀ * Real.log (|t| + 10) := by
  let c : ℂ := 2 + Complex.I * t
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  have hdiv_nonneg : ∀ u, (0 : ℝ) ≤ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) := by
    intro u
    have hd : 0 ≤ MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        ((analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)) u
    exact_mod_cast hd
  have hfin_b : (fun i => (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ)).HasFiniteSupport := by
    refine D.meromorphicOn.divisor_ball_support_finite.subset (fun u hu => ?_)
    intro h0; apply hu; dsimp [f, c]; simp [h0]
  have hfin_bm : (fun i => (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
      Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖).HasFiniteSupport :=
    hfin_b.subset (fun i hi => by intro h0; apply hi; simp [h0])
  have hnonneg : ∀ i, 0 ≤ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
      Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ := by
    intro i
    by_cases hib : i ∈ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support
    · exact mul_nonneg (hdiv_nonneg i) (Real.log_nonneg
        (norm_canonicalFactor_at_zero_of_mem_divisor_ball (by simp [c]) hib).2.1)
    · have h0 : (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) = 0 := by
        simp [Function.notMem_support.1 hib]
      simp [h0]
  have hle_top : ∀ i, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
      Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ ≤
      Real.log (11 / 4) * (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) := by
    intro i
    by_cases hib : i ∈ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support
    · obtain ⟨_, hge1, hleR⟩ := norm_canonicalFactor_at_zero_of_mem_divisor_ball (by simp [c]) hib
      have hlog_le := Real.log_le_log (by linarith) hleR
      exact (mul_le_mul_of_nonneg_left hlog_le (hdiv_nonneg i)).trans_eq (mul_comm _ _)
    · have h0 : (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) = 0 := by
        simp [Function.notMem_support.1 hib]
      simp [h0]
  rw [abs_le]
  constructor
  · have h0_le := finsum_nonneg hnonneg
    have hpos_prod : 0 ≤ Real.log (11 / 4) * B₀ * Real.log (|t| + 10) := by
      have : 0 ≤ B₀ := hB₀_pos.le
      have hl10 : 0 ≤ Real.log (|t| + 10) := Real.log_nonneg (by linarith [abs_nonneg t])
      have hl11 : 0 ≤ Real.log (11 / 4) := Real.log_nonneg (by norm_num)
      positivity
    linarith
  · have hfin_mul : (fun i => Real.log (11 / 4) *
        (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ)).HasFiniteSupport :=
      hfin_b.subset (fun i hi => by intro h0; apply hi; simp [h0])
    have hs := finsum_le_finsum hfin_bm hfin_mul hle_top
    lift (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support to Finset ℂ
      using D.meromorphicOn.divisor_ball_support_finite with tb htb
    have hmul_b : ∑ᶠ i, Real.log (11 / 4) * (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) =
        Real.log (11 / 4) * ∑ᶠ i, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) := by
      rw [finsum_eq_sum_of_support_subset _ (fun i hi => by rw [htb]; intro h0; apply hi; simp [h0]),
        finsum_eq_sum_of_support_subset _ (fun i hi => by rw [htb]; intro h0; apply hi; simp [h0]),
        ← Finset.mul_sum]
    rw [hmul_b] at hs
    have hmul_le := mul_le_mul_of_nonneg_left hdiv_ball_le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11 / 4))
    linarith

/-- Step B2: Bound on the boundary-sphere divisor sum at `0`. -/
private lemma ecanonical_h_log_zero_sphere_term (B₀ : ℝ) (t : ℝ)
    (hdiv_sphere_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10)) :
    |∑ᶠ i, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) * Real.log ‖(0 : ℂ) - i‖| ≤
      Real.log (11 / 4) * B₀ * Real.log (|t| + 10) := by
  let c : ℂ := 2 + Complex.I * t
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  have hdiv_nonneg : ∀ u, (0 : ℝ) ≤ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) := by
    intro u
    have hd : 0 ≤ MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        ((analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)) u
    exact_mod_cast hd
  have heq_s : ∑ᶠ i, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) *
        Real.log ‖(0 : ℂ) - i‖ =
      Real.log (11 / 4) * ∑ᶠ i, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) := by
    lift (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).support to Finset ℂ
      using divisor_sphere_support_finite with ts hts
    rw [finsum_eq_sum_of_support_subset _ (fun i hi => by rw [hts]; intro h0; apply hi; simp [h0]),
      finsum_eq_sum_of_support_subset _ (fun i hi => by rw [hts]; intro h0; apply hi; simp [h0]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have his : i ∈ Metric.sphere (0 : ℂ) (11 / 4 : ℝ) :=
      (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).supportWithinDomain (by rw [← hts]; exact hi)
    have hi_norm : ‖(0 : ℂ) - i‖ = 11 / 4 := by
      rw [zero_sub, norm_neg]
      simpa [Metric.mem_sphere, dist_zero_right] using his
    rw [hi_norm, mul_comm]
  rw [heq_s, abs_mul, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11 / 4)),
    abs_of_nonneg (finsum_nonneg hdiv_nonneg)]
  have hmul_le := mul_le_mul_of_nonneg_left hdiv_sphere_le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11 / 4))
  linarith

/-- Step B3: Lower/upper magnitude bound `|log ‖f 0‖| ≤ 3 log(|t| + 10)` at the ball center. -/
private lemma ecanonical_h_log_zero_f0_term (t : ℝ) :
    |Real.log ‖zetaMulSubOne (2 + Complex.I * t)‖| ≤ 3 * Real.log (|t| + 10) := by
  let c : ℂ := 2 + Complex.I * t
  have hlo : (1 / 4 : ℝ) ≤ ‖zetaMulSubOne c‖ := norm_zetaMulSubOne_two_add_I_mul_ge t
  have hhi : ‖zetaMulSubOne c‖ ≤ (|t| + 10) ^ 3 := by
    have h5 := norm_zetaMulSubOne_le_im_add_five_cube (z := c) (by norm_num [c]) (by norm_num [c])
    have him5 : |c.im| + 5 ≤ |t| + 10 := by simp [c]; linarith
    exact le_trans h5 (pow_le_pow_left₀ (by positivity) him5 3)
  have hf0_pos : 0 < ‖zetaMulSubOne c‖ := lt_of_lt_of_le (by norm_num) hlo
  rw [abs_le]
  constructor
  · have hlog_lo : -Real.log 4 ≤ Real.log ‖zetaMulSubOne c‖ := by
      rw [show -Real.log 4 = Real.log (1 / 4 : ℝ) by rw [one_div, Real.log_inv]]
      exact Real.log_le_log (by norm_num) hlo
    have h4_le : (4 : ℝ) ≤ (|t| + 10) ^ 3 := by
      have ht4 : (4 : ℝ) ≤ |t| + 10 := by linarith [abs_nonneg t]
      have h13 : (|t| + 10 : ℝ) ^ 1 ≤ (|t| + 10) ^ 3 :=
        pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by norm_num)
      linarith [pow_one (|t| + 10)]
    have hlog4 : Real.log 4 ≤ 3 * Real.log (|t| + 10) := by
      calc Real.log 4 ≤ Real.log ((|t| + 10) ^ 3) := Real.log_le_log (by norm_num) h4_le
        _ = 3 * Real.log (|t| + 10) := by rw [Real.log_pow]; norm_num
    linarith
  · have hlog_hi : Real.log ‖zetaMulSubOne c‖ ≤ Real.log ((|t| + 10) ^ 3) :=
      Real.log_le_log hf0_pos hhi
    rw [Real.log_pow] at hlog_hi
    norm_num at hlog_hi
    exact hlog_hi

/-- Step B: Absolute bound on `Real.log ‖h 0‖`. -/
private lemma ecanonical_h_log_zero_abs (B₀ : ℝ) (hB₀_pos : 0 < B₀) (t : ℝ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) h (11 / 4 : ℝ))
    (hf0_ord : meromorphicOrderAt (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) 0 = 0)
    (hdiv_ball_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10))
    (hdiv_sphere_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10)) :
    |Real.log ‖h 0‖| ≤ (2 * Real.log (11 / 4) * B₀ + 3) * Real.log (|t| + 10) := by
  let c : ℂ := 2 + Complex.I * t
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  have hR_pos : (0 : ℝ) < (11 / 4 : ℝ) := by norm_num
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
    (analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)
  have hf0_ne : f 0 ≠ 0 := by simpa [f, c] using zetaMulSubOne_two_add_I_mul_ne_zero t
  have h0_eq := D.log_norm_eq (by simp [hR_pos.le]) hf0_ord hR_pos
  have hterm_b := ecanonical_h_log_zero_ball_term B₀ hB₀_pos t D hdiv_ball_le
  have hterm_s := ecanonical_h_log_zero_sphere_term B₀ t hdiv_sphere_le
  have hterm_f0 : |Real.log ‖f 0‖| ≤ 3 * Real.log (|t| + 10) := by
    simpa [f, c] using ecanonical_h_log_zero_f0_term t
  have htrail : meromorphicTrailingCoeffAt f 0 = f 0 :=
    (hf_ana 0 (by simp [hR_pos.le])).meromorphicTrailingCoeffAt_of_ne_zero hf0_ne
  rw [h0_eq, htrail]
  calc |∑ᶠ i, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
          Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ -
        ∑ᶠ i, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) *
          Real.log ‖(0 : ℂ) - i‖ + Real.log ‖f 0‖|
      ≤ |∑ᶠ i, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
          Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ -
        ∑ᶠ i, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) *
          Real.log ‖(0 : ℂ) - i‖| + |Real.log ‖f 0‖| := abs_add_le _ _
    _ ≤ (|∑ᶠ i, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
            Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖| +
          |∑ᶠ i, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) *
            Real.log ‖(0 : ℂ) - i‖|) + |Real.log ‖f 0‖| := by gcongr; exact abs_sub _ _
    _ ≤ (2 * Real.log (11 / 4) * B₀ + 3) * Real.log (|t| + 10) := by linarith

/-- Step C: Bound `‖logDeriv h z‖` on `closedBall 0 (9/4)` via Borel-Carathéodory + Cauchy. -/
private lemma ecanonical_logDeriv_h_bound (B₀ : ℝ) (hB₀_pos : 0 < B₀) (t : ℝ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) h (11 / 4 : ℝ))
    (h_log_h_ub : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2 : ℝ),
      Real.log ‖h w‖ ≤ (3 + Real.log 4 * B₀) * Real.log (|t| + 10))
    (h_log_h0_abs : |Real.log ‖h 0‖| ≤ (2 * Real.log (11 / 4) * B₀ + 3) * Real.log (|t| + 10))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) (9 / 4 : ℝ)) :
    ‖logDeriv h z‖ ≤
      304 * ((3 + Real.log 4 * B₀) + (2 * Real.log (11 / 4) * B₀ + 3)) * Real.log (|t| + 10) := by
  have hR_pos : (0 : ℝ) < (11 / 4 : ℝ) := by norm_num
  have hr₁_pos : (0 : ℝ) < (5 / 2 : ℝ) := by norm_num
  have ht10_ge : (10 : ℝ) ≤ |t| + 10 := by linarith [abs_nonneg t]
  have hlog10_pos : 0 < Real.log (|t| + 10) := Real.log_pos (by linarith)
  have hlogh_diff : DifferentiableOn ℂ (logDeriv h) (Metric.ball 0 (11 / 4 : ℝ)) := by
    intro w hw
    have hana_w : AnalyticAt ℂ h w := D.analyticOnNhd w (Metric.ball_subset_closedBall hw)
    have hne_w : h w ≠ 0 := D.ne_zero w (Metric.ball_subset_closedBall hw)
    exact ((hana_w.deriv.differentiableAt).div hana_w.differentiableAt hne_w).differentiableWithinAt
  obtain ⟨L, hL⟩ := hlogh_diff.isExactOn_ball
  let L₁ : ℂ → ℂ := fun w => L w - L 0
  have hL₁_0 : L₁ 0 = 0 := by simp [L₁]
  have hL₁_deriv : ∀ w ∈ Metric.ball (0 : ℂ) (11 / 4 : ℝ), HasDerivAt L₁ (logDeriv h w) w := by
    intro w hw
    simpa [L₁] using (hL w hw).sub_const (L 0)
  have h_const_prod : ∀ w ∈ Metric.ball (0 : ℂ) (11 / 4 : ℝ),
      h w * Complex.exp (-L₁ w) = h 0 := by
    let g : ℂ → ℂ := fun w => h w * Complex.exp (-L₁ w)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (11 / 4 : ℝ)) := by
      intro w hw
      have hdw := (D.analyticOnNhd w (Metric.ball_subset_closedBall hw)).differentiableAt
      have hdl := (hL₁_deriv w hw).differentiableAt
      exact (hdw.mul (hdl.neg.cexp)).differentiableWithinAt
    have hg_deriv0 : Set.EqOn (deriv g) 0 (Metric.ball 0 (11 / 4 : ℝ)) := by
      intro w hw
      have hdh := (D.analyticOnNhd w (Metric.ball_subset_closedBall hw)).differentiableAt.hasDerivAt
      have hdg' : HasDerivAt (fun x => h x * Complex.exp (-L₁ x))
          (deriv h w * Complex.exp (-L₁ w) +
            h w * (Complex.exp (-L₁ w) * -(logDeriv h w))) w := by
        simpa only [Pi.neg_apply] using hdh.fun_mul (hL₁_deriv w hw).neg.cexp
      change deriv (fun x => h x * Complex.exp (-L₁ x)) w = 0
      rw [hdg'.deriv]
      have hne_w : h w ≠ 0 := D.ne_zero w (Metric.ball_subset_closedBall hw)
      simp only [logDeriv_apply]
      field_simp [hne_w]
      ring
    obtain ⟨a, ha⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball 0 (11 / 4 : ℝ)).isPreconnected hg_diff hg_deriv0
    intro w hw
    have hw_a := ha w hw
    have h0_a := ha (0 : ℂ) (@Metric.mem_ball_self ℂ _ 0 (11 / 4 : ℝ) hR_pos)
    have hg0 : g 0 = h 0 := by simp [g, hL₁_0]
    change g w = h 0
    rw [hw_a, ← h0_a, hg0]
  have hL₁_re_eq : ∀ w ∈ Metric.ball (0 : ℂ) (11 / 4 : ℝ),
      (L₁ w).re = Real.log ‖h w‖ - Real.log ‖h 0‖ := by
    intro w hw
    have heq := congrArg norm (h_const_prod w hw)
    rw [norm_mul, Complex.norm_exp, Complex.neg_re] at heq
    have hhw_pos : 0 < ‖h w‖ := norm_pos_iff.mpr (D.ne_zero w (Metric.ball_subset_closedBall hw))
    have hlog := congrArg Real.log heq
    rw [Real.log_mul hhw_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith
  let C_L : ℝ := (3 + Real.log 4 * B₀) + (2 * Real.log (11 / 4) * B₀ + 3)
  let M_L : ℝ := C_L * Real.log (|t| + 10)
  have hM_L_pos : 0 < M_L := by
    have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hl11 : 0 < Real.log (11 / 4) := Real.log_pos (by norm_num)
    dsimp [M_L, C_L]
    positivity
  have hL₁_re_le : Set.MapsTo L₁ (Metric.ball 0 (5 / 2 : ℝ)) {w : ℂ | w.re ≤ M_L} := by
    intro w hw
    have hwR : w ∈ Metric.ball 0 (11 / 4 : ℝ) := Metric.ball_subset_ball (by norm_num) hw
    rw [Set.mem_ofPred_eq, hL₁_re_eq w hwR]
    have h1 := h_log_h_ub w hw
    have h2 := (abs_le.1 h_log_h0_abs).1
    have hsub : Real.log ‖h w‖ - Real.log ‖h 0‖ ≤ C_L * Real.log (|t| + 10) := by
      dsimp [C_L]; linarith
    simpa [M_L] using hsub
  have hL₁_diff_r₁ : DifferentiableOn ℂ L₁ (Metric.ball 0 (5 / 2 : ℝ)) := by
    intro w hw
    exact (hL₁_deriv w (Metric.ball_subset_ball (by norm_num) hw)).differentiableAt.differentiableWithinAt
  have hL₁_norm_bound : ∀ w ∈ Metric.closedBall (0 : ℂ) (19 / 8 : ℝ), ‖L₁ w‖ ≤ 38 * M_L := by
    intro w hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) (5 / 2 : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hbc := Complex.borelCaratheodory_zero hM_L_pos hL₁_diff_r₁ hL₁_re_le hr₁_pos hw_ball hL₁_0
    have hw_le : ‖w‖ ≤ 19 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hden_ge : (1 / 8 : ℝ) ≤ (5 / 2 : ℝ) - ‖w‖ := by linarith
    calc ‖L₁ w‖ ≤ 2 * M_L * ‖w‖ / ((5 / 2 : ℝ) - ‖w‖) := hbc
      _ ≤ 2 * M_L * (19 / 8) / (1 / 8) := by gcongr
      _ = 38 * M_L := by ring
  have hz_norm : ‖z‖ ≤ 9 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hsub_ball : Metric.closedBall z (1 / 8 : ℝ) ⊆ Metric.ball 0 (5 / 2 : ℝ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right]
    have htri := norm_le_norm_sub_add w z
    linarith
  have hd_ball : DiffContOnCl ℂ L₁ (Metric.ball z (1 / 8 : ℝ)) := by
    have hdiff_cb : DifferentiableOn ℂ L₁ (Metric.closedBall z (1 / 8 : ℝ)) :=
      hL₁_diff_r₁.mono hsub_ball
    refine ⟨hdiff_cb.mono Metric.ball_subset_closedBall, ?_⟩
    exact hdiff_cb.continuousOn.mono (by rw [closure_ball z (by norm_num)])
  have h_sph : ∀ w ∈ Metric.sphere z (1 / 8 : ℝ), ‖L₁ w‖ ≤ 38 * M_L := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    apply hL₁_norm_bound
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_le_norm_sub_add w z
    linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 8) hd_ball h_sph
  have hzR : z ∈ Metric.ball 0 (11 / 4 : ℝ) :=
    Metric.ball_subset_ball (by norm_num) (hsub_ball (Metric.mem_closedBall_self (by norm_num)))
  rw [(hL₁_deriv z hzR).deriv] at hcauchy
  calc ‖logDeriv h z‖ ≤ (38 * M_L) / (1 / 8) := hcauchy
    _ = 304 * C_L * Real.log (|t| + 10) := by dsimp [M_L]; ring

/-- Step D1: Local neighborhood coincidence of shifted `zetaMulSubOne` with its canonical product. -/
private lemma ecanonical_eventuallyEq_prod (c z : ℂ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne (c + w)) h (11 / 4 : ℝ))
    (t_b t_s : Finset ℂ)
    (ht_b : (t_b : Set ℂ) = (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.ball 0 (11 / 4 : ℝ))).support)
    (ht_s : (t_s : Set ℂ) = (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.sphere 0 (11 / 4 : ℝ))).support)
    (hz_cb0 : z ∈ Metric.closedBall (0 : ℂ) (9 / 4 : ℝ))
    (hz_not_tb : z ∉ t_b) (hz_not_ts : z ∉ t_s) :
    (fun w => zetaMulSubOne (c + w)) =ᶠ[𝓝 z] fun w =>
      ((∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
          (-MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.ball 0 (11 / 4 : ℝ)) u)) *
        (∏ u ∈ t_s, (w - u) ^
          (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.sphere 0 (11 / 4 : ℝ)) u))) * h w := by
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  let P : ℂ → ℂ := fun w =>
    ((∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
        (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) *
      (∏ u ∈ t_s, (w - u) ^ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u))) * h w
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
    (analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)
  have hz_ballR : z ∈ Metric.ball (0 : ℂ) (11 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz_cb0
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hcod : f =ᶠ[codiscreteWithin (Metric.closedBall 0 (11 / 4 : ℝ))] P := by
    filter_upwards [D.eventuallyEq] with w hw
    have hw_f : f w = ((∏ᶠ u, (Complex.canonicalFactor (11 / 4 : ℝ) u) ^
        (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) *
        Function.factorizedRational (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)))) w • h w :=
      hw
    dsimp [P]
    rw [hw_f]
    simp only [smul_eq_mul, Pi.mul_apply]
    congr 1
    rw [Function.factorizedRational]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := t_b),
      finprod_eq_prod_of_mulSupport_subset _ (s := t_s)]
    · rw [Finset.prod_apply, Finset.prod_apply]; rfl
    · intro u hu; rw [ht_s, Function.mem_support]; intro h0
      dsimp only [f] at hu; simp [Function.mem_mulSupport, h0] at hu
    · intro u hu; rw [ht_b, Function.mem_support]; intro h0
      dsimp only [f] at hu; simp [Function.mem_mulSupport, h0] at hu
  have hnhdsNE : f =ᶠ[𝓝[≠] z] P := by
    have hball_mem : Metric.ball (0 : ℂ) (11 / 4 : ℝ) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz_ballR
    have hcod_ne := mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hcod z (Metric.ball_subset_closedBall hz_ballR)
    filter_upwards [hcod_ne, nhdsWithin_le_nhds hball_mem] with w hw1 hw2
    exact hw1.resolve_right (not_not_intro (Metric.ball_subset_closedBall hw2))
  have hP_cont : ContinuousAt P z := by
    have h1 : ContinuousAt (fun w => ∏ u ∈ t_b,
        (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^ (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) z := by
      refine tendsto_finsetProd t_b (fun u hu => ?_)
      have hzu : z ≠ u := fun h => hz_not_tb (by subst h; exact hu)
      have hu_b : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
        (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain (by rw [← ht_b]; exact hu)
      exact (Complex.analyticOnNhd_canonicalFactor (11 / 4 : ℝ) u z hzu).continuousAt.zpow₀ _
        (Or.inl (Complex.canonicalFactor_ne_zero hu_b (Metric.ball_subset_closedBall hz_ballR) hzu))
    have h2 : ContinuousAt (fun w => ∏ u ∈ t_s,
        (w - u) ^ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u)) z :=
      tendsto_finsetProd t_s (fun u hu => (continuousAt_id.sub continuousAt_const).zpow₀ _
        (Or.inl (sub_ne_zero.mpr (fun h => hz_not_ts (by subst h; exact hu)))))
    exact (h1.mul h2).mul (D.analyticOnNhd z (Metric.ball_subset_closedBall hz_ballR)).continuousAt
  have hfz_eq_Pz : f z = P z := tendsto_nhds_unique
    ((hf_ana z (Metric.ball_subset_closedBall hz_ballR)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hP_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hnhdsNE.symm)
  filter_upwards [eventually_nhdsWithin_iff.1 hnhdsNE] with w hw
  by_cases hwz : w = z
  · subst hwz; exact hfz_eq_Pz
  · exact hw hwz

/-- Step D2: Logarithmic derivative expansion of the finite canonical product `P`. -/
private lemma ecanonical_logDeriv_prod_eq (c z : ℂ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne (c + w)) h (11 / 4 : ℝ))
    (t_b t_s : Finset ℂ)
    (ht_b : (t_b : Set ℂ) = (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.ball 0 (11 / 4 : ℝ))).support)
    (hz_ballR : z ∈ Metric.ball (0 : ℂ) (11 / 4 : ℝ))
    (hz_not_tb : z ∉ t_b) (hz_not_ts : z ∉ t_s) :
    logDeriv (fun w =>
      ((∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
          (-MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.ball 0 (11 / 4 : ℝ)) u)) *
        (∏ u ∈ t_s, (w - u) ^
          (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.sphere 0 (11 / 4 : ℝ)) u))) * h w) z =
      (∑ u ∈ t_b, (-(MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ)) *
          logDeriv (Complex.canonicalFactor (11 / 4 : ℝ) u) z) +
        (∑ u ∈ t_s, (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) *
          (z - u)⁻¹) + logDeriv h z := by
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  have h1_ne : (∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u z) ^
      (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun u hu => zpow_ne_zero _ <|
      Complex.canonicalFactor_ne_zero ((MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain
        (by rw [← ht_b]; exact hu)) (Metric.ball_subset_closedBall hz_ballR)
        (fun h => hz_not_tb (by subst h; exact hu)))
  have h2_ne : (∏ u ∈ t_s, (z - u) ^ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun u hu => zpow_ne_zero _ (sub_ne_zero.mpr (fun h => hz_not_ts (by subst h; exact hu))))
  have hh_ne : h z ≠ 0 := D.ne_zero z (Metric.ball_subset_closedBall hz_ballR)
  have hd1 : DifferentiableAt ℂ (fun w => ∏ u ∈ t_b,
      (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^ (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) z :=
    DifferentiableAt.fun_finsetProd (u := t_b) (fun u hu =>
      ((Complex.analyticOnNhd_canonicalFactor (11 / 4 : ℝ) u z (fun h => hz_not_tb (by subst h; exact hu))).differentiableAt).zpow
        (Or.inl (Complex.canonicalFactor_ne_zero
          ((MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain (by rw [← ht_b]; exact hu))
          (Metric.ball_subset_closedBall hz_ballR) (fun h => hz_not_tb (by subst h; exact hu)))))
  have hd2 : DifferentiableAt ℂ (fun w => ∏ u ∈ t_s,
      (w - u) ^ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u)) z :=
    DifferentiableAt.fun_finsetProd (u := t_s) (fun u hu => (differentiableAt_id.sub (differentiableAt_const u)).zpow
      (Or.inl (sub_ne_zero.mpr (fun h => hz_not_ts (by subst h; exact hu)))))
  have hd3 : DifferentiableAt ℂ h z := (D.analyticOnNhd z (Metric.ball_subset_closedBall hz_ballR)).differentiableAt
  have hstep1 := logDeriv_fun_mul (x := z)
    (f := fun w =>
      (∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
        (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) *
      (∏ u ∈ t_s, (w - u) ^
        (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u)))
    (g := h) (mul_ne_zero h1_ne h2_ne) hh_ne (hd1.mul hd2) hd3
  have hstep2 := logDeriv_fun_mul (x := z)
    (f := fun w => ∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
      (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u))
    (g := fun w => ∏ u ∈ t_s, (w - u) ^
      (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u))
    h1_ne h2_ne hd1 hd2
  change logDeriv (fun w =>
    ((∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
        (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) *
      (∏ u ∈ t_s, (w - u) ^
        (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u))) * h w) z = _
  rw [hstep1, hstep2]
  have hprod1 : logDeriv (fun w => ∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
          (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) z =
      ∑ u ∈ t_b, (-(MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ)) *
        logDeriv (Complex.canonicalFactor (11 / 4 : ℝ) u) z := by
    have hlp1 := logDeriv_fun_prod (s := t_b) (x := z)
      (f := fun u w => (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
        (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u))
      (fun u hu => zpow_ne_zero _ <|
        Complex.canonicalFactor_ne_zero ((MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain
          (by rw [← ht_b]; exact hu)) (Metric.ball_subset_closedBall hz_ballR) (fun h => hz_not_tb (by subst h; exact hu)))
      (fun u hu => ((Complex.analyticOnNhd_canonicalFactor (11 / 4 : ℝ) u z
          (fun h => hz_not_tb (by subst h; exact hu))).differentiableAt).zpow
        (Or.inl (Complex.canonicalFactor_ne_zero
          ((MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain (by rw [← ht_b]; exact hu))
          (Metric.ball_subset_closedBall hz_ballR) (fun h => hz_not_tb (by subst h; exact hu)))))
    rw [hlp1]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hzp1 := logDeriv_fun_zpow (x := z)
      (f := fun w : ℂ => Complex.canonicalFactor (11 / 4 : ℝ) u w)
      (n := -MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)
      (Complex.analyticOnNhd_canonicalFactor (11 / 4 : ℝ) u z
        (fun h => hz_not_tb (by subst h; exact hu))).differentiableAt
    rw [hzp1]
    push_cast; rfl
  have hprod2 : logDeriv (fun w => ∏ u ∈ t_s, (w - u) ^
          (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u)) z =
      ∑ u ∈ t_s, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) * (z - u)⁻¹ := by
    have hlp2 := logDeriv_fun_prod (s := t_s) (x := z)
      (f := fun u w => (w - u) ^ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u))
      (fun u hu => zpow_ne_zero _ (sub_ne_zero.mpr (fun h => hz_not_ts (by subst h; exact hu))))
      (fun u hu => ((differentiableAt_id.sub_const u) : DifferentiableAt ℂ (fun w : ℂ => w - u) z).zpow
        (Or.inl (sub_ne_zero.mpr (fun h => hz_not_ts (by subst h; exact hu)))))
    rw [hlp2]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hzp2 := logDeriv_fun_zpow (x := z) (f := fun w : ℂ => w - u)
      (n := MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u)
      (differentiableAt_id.sub_const u)
    rw [hzp2]
    have hld_sub : logDeriv (fun w : ℂ => w - u) z = (z - u)⁻¹ := by
      rw [logDeriv_apply, show deriv (fun w : ℂ => w - u) z = 1 by simp, one_div]
    rw [hld_sub]
  rw [hprod1, hprod2]

/-- Step D3: Match the shifted ball-divisor pole sum with `riemannZetaZerosInBall c (11/4)`. -/
private lemma ecanonical_ball_divisor_sum_eq (c s : ℂ) (hc : c.re = 2) (t_b : Finset ℂ)
    (ht_b : (t_b : Set ℂ) = (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.ball 0 (11 / 4 : ℝ))).support) :
    (∑ u ∈ t_b, (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) /
        ((s - c) - u)) =
      ∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ) := by
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  let z : ℂ := s - c
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
    (analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)
  have hu_zero : ∀ u ∈ t_b, f u = 0 := by
    intro u hu
    have hu_mem : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
      (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain (by rw [← ht_b]; exact hu)
    by_contra hne
    have h0 := (hf_ana u (Metric.ball_subset_closedBall hu_mem)).analyticOrderAt_eq_zero.2 hne
    have hsup : u ∈ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support := by rw [← ht_b]; exact hu
    rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (hf_ana.mono Metric.ball_subset_closedBall) hu_mem, h0] at hsup
    exact hsup (by simp)
  have hbij : (∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) / (z - u)) =
      ∑ ρ ∈ t_b.image (c + ·), (zetaZeroMult ρ : ℂ) / (s - ρ) := by
    rw [Finset.sum_image (f := fun ρ => (zetaZeroMult ρ : ℂ) / (s - ρ)) (fun _ _ _ _ h => add_left_cancel h)]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hu_mem : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
      (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain (by rw [← ht_b]; exact hu)
    have hcu_mem : c + u ∈ Metric.ball c (11 / 4 : ℝ) := by simpa [Metric.mem_ball, dist_eq_norm] using hu_mem
    have hcu_ne1 : c + u ≠ 1 := (zetaMulSubOne_eq_zero_iff.1 (hu_zero u hu)).1
    have hdiv_eq : MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u = (zetaZeroMult (c + u) : ℤ) := by
      dsimp [f]; rw [divisor_ball_fun_add_const]
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (analyticOnNhd_zetaMulSubOne.mono (Set.subset_univ _)) hcu_mem]
      have heq_ord := analyticOrderAt_zetaMulSubOne_eq_riemannZeta hcu_ne1
      have hne_top : analyticOrderAt riemannZeta (c + u) ≠ ⊤ := by
        rw [← heq_ord]; exact analyticOrderAt_zetaMulSubOne_ne_top (c + u)
      rw [heq_ord, ← Nat.cast_analyticOrderNatAt hne_top]; rfl
    rw [hdiv_eq, show s - (c + u) = z - u by dsimp [z]; ring]; push_cast; rfl
  rw [hbij]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ρ
  simp only [Finset.mem_image, mem_riemannZetaZerosInBall_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu_mem : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
      (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain (by rw [← ht_b]; exact hu)
    have hcu_mem : c + u ∈ Metric.ball c (11 / 4 : ℝ) := by simpa [Metric.mem_ball, dist_eq_norm] using hu_mem
    have hζ0 : riemannZeta (c + u) = 0 := (zetaMulSubOne_eq_zero_iff.1 (hu_zero u hu)).2
    have hnt : ¬ ∃ n : ℕ, c + u = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have hre_cu : -(3 / 4 : ℝ) < (c + u).re := by
        have hre_sub : |(c + u).re - c.re| ≤ ‖u‖ := by simpa [Complex.add_re] using Complex.abs_re_le_norm u
        have hu_lt : ‖u‖ < (11 / 4 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hu_mem
        have hlo := (abs_lt.1 (lt_of_le_of_lt hre_sub hu_lt)).1
        rw [Complex.add_re] at hlo ⊢; linarith
      rw [hn] at hre_cu
      simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.neg_im,
        Complex.im_ofNat, Complex.add_re, Complex.natCast_re, Complex.one_re] at hre_cu
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨hζ0, hnt, hcu_mem⟩
  · rintro ⟨hζ0, hnt, hρ_ball⟩
    refine ⟨ρ - c, ?_, by ring⟩
    have hne1 : ρ ≠ 1 := by
      have hre := riemannZeta_re_pos_and_lt_one_of_nontrivial_zero hζ0 hnt
      intro h; rw [h] at hre; norm_num at hre
    have hpos : 0 < zetaZeroMult ρ := by
      have hne0 := (analyticOn_riemannZeta ρ (by simp [hne1])).analyticOrderAt_ne_zero.2 hζ0
      have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
        rw [← analyticOrderAt_zetaMulSubOne_eq_riemannZeta hne1]; exact analyticOrderAt_zetaMulSubOne_ne_top ρ
      exact Nat.pos_of_ne_zero (fun h0 => hne0 <| by rw [← Nat.cast_analyticOrderNatAt hne_top]; exact congrArg Nat.cast h0)
    have hsup : ρ - c ∈ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support := by
      rw [Function.mem_support]
      have hdiv_eq : MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) (ρ - c) = (zetaZeroMult ρ : ℤ) := by
        dsimp [f]; rw [divisor_ball_fun_add_const, show c + (ρ - c) = ρ by ring]
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (analyticOnNhd_zetaMulSubOne.mono (Set.subset_univ _)) hρ_ball]
        have heq_ord := analyticOrderAt_zetaMulSubOne_eq_riemannZeta hne1
        have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
          rw [← heq_ord]; exact analyticOrderAt_zetaMulSubOne_ne_top ρ
        rw [heq_ord, ← Nat.cast_analyticOrderNatAt hne_top]; rfl
      rw [hdiv_eq]; exact_mod_cast hpos.ne'
    rw [← Finset.mem_coe, ht_b]; exact hsup

/-- Step D4: Bound the analytic canonical-factor tail sum over the interior ball and sphere zeros. -/
private lemma ecanonical_ball_sphere_remainder_norm_le (B₀ : ℝ) (t : ℝ) (c z : ℂ) (t_b t_s : Finset ℂ)
    (ht_b : (t_b : Set ℂ) = (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.ball 0 (11 / 4 : ℝ))).support)
    (ht_s : (t_s : Set ℂ) = (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.sphere 0 (11 / 4 : ℝ))).support)
    (hz_cb0 : z ∈ Metric.closedBall (0 : ℂ) (9 / 4 : ℝ))
    (hdiv_ball_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) ≤
        B₀ * Real.log (|t| + 10))
    (hdiv_sphere_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) ≤
        B₀ * Real.log (|t| + 10)) :
    ‖(∑ u ∈ t_b, (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) *
          (starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z))) +
        (∑ u ∈ t_s, (MeromorphicOn.divisor (fun w => zetaMulSubOne (c + w)) (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) *
          (z - u)⁻¹)‖ ≤
      4 * B₀ * Real.log (|t| + 10) := by
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  have hR_pos : (0 : ℝ) < (11 / 4 : ℝ) := by norm_num
  have hdiv_nonneg : ∀ U u, (0 : ℝ) ≤ (MeromorphicOn.divisor f U u : ℝ) := by
    intro U u
    have hd : 0 ≤ MeromorphicOn.divisor f U u :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        ((analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ U)) u
    exact_mod_cast hd
  have hz_le : ‖z‖ ≤ (9 / 4 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_cb0
  have hb_norm : ‖∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) *
      (starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z))‖ ≤ 2 * B₀ * Real.log (|t| + 10) := by
    calc ‖∑ u ∈ t_b, _‖
        ≤ ∑ u ∈ t_b, ‖(MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) *
            (starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z))‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ t_b, 2 * (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hu_b : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
            (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain (by rw [← ht_b]; exact hu)
          have hu_lt : ‖u‖ < (11 / 4 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hu_b
          have hden_ge : 11 / 8 ≤ ‖((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z‖ := by
            have htri := norm_sub_norm_le (((11 / 4 : ℝ) : ℂ) ^ 2) (starRingEnd ℂ u * z)
            have hR2 : ‖((11 / 4 : ℝ) : ℂ) ^ 2‖ = (11 / 4 : ℝ) ^ 2 := by
              rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
            have hprod : ‖starRingEnd ℂ u * z‖ ≤ (11 / 4 : ℝ) * (9 / 4 : ℝ) := by
              rw [norm_mul, Complex.norm_conj]; exact mul_le_mul hu_lt.le hz_le (norm_nonneg _) hR_pos.le
            linarith
          have hfrac_le : ‖starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z)‖ ≤ 2 := by
            rw [norm_div, Complex.norm_conj]
            calc ‖u‖ / ‖((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z‖
                ≤ (11 / 4 : ℝ) / ‖((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z‖ := by gcongr
              _ ≤ (11 / 4 : ℝ) / (11 / 8) := by gcongr
              _ = 2 := by norm_num
          have hd_nn := hdiv_nonneg (Metric.ball 0 (11 / 4 : ℝ)) u
          rw [norm_mul, show ‖(MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ)‖ =
              |(MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ)| by simp, abs_of_nonneg hd_nn]
          linarith [mul_le_mul_of_nonneg_left hfrac_le hd_nn]
      _ = 2 * ∑ᶠ u, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) := by
          rw [← Finset.mul_sum]; congr 1
          exact (finsum_eq_sum_of_support_subset _ (fun u hu => by
            rw [ht_b]; intro h0; apply hu; dsimp only [f]; simp [h0])).symm
      _ ≤ 2 * (B₀ * Real.log (|t| + 10)) := by gcongr
      _ = 2 * B₀ * Real.log (|t| + 10) := by ring
  have hs_norm : ‖∑ u ∈ t_s, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) * (z - u)⁻¹‖ ≤
      2 * B₀ * Real.log (|t| + 10) := by
    calc ‖∑ u ∈ t_s, _‖
        ≤ ∑ u ∈ t_s, ‖(MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) * (z - u)⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ t_s, 2 * (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hu_s : u ∈ Metric.sphere 0 (11 / 4 : ℝ) :=
            (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).supportWithinDomain (by rw [← ht_s]; exact hu)
          have hu_eq : ‖u‖ = (11 / 4 : ℝ) := by simpa [Metric.mem_sphere, dist_zero_right] using hu_s
          have hzu_ge : (1 / 2 : ℝ) ≤ ‖z - u‖ := by
            have htri := norm_sub_norm_le u z; rw [norm_sub_rev z u]; linarith
          have hinv_le : ‖(z - u)⁻¹‖ ≤ 2 := by
            rw [norm_inv]
            calc ‖z - u‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hzu_ge
              _ = 2 := by norm_num
          have hd_nn := hdiv_nonneg (Metric.sphere 0 (11 / 4 : ℝ)) u
          rw [norm_mul, show ‖(MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ)‖ =
              |(MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ)| by simp, abs_of_nonneg hd_nn]
          linarith [mul_le_mul_of_nonneg_left hinv_le hd_nn]
      _ = 2 * ∑ᶠ u, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) := by
          rw [← Finset.mul_sum]; congr 1
          exact (finsum_eq_sum_of_support_subset _ (fun u hu => by
            rw [ht_s]; intro h0; apply hu; dsimp only [f]; simp [h0])).symm
      _ ≤ 2 * (B₀ * Real.log (|t| + 10)) := by gcongr
      _ = 2 * B₀ * Real.log (|t| + 10) := by ring
  exact le_trans (norm_add_le _ _) (by linarith [hb_norm, hs_norm])

/-- Step D: Assemble local Blaschke-canonical decomposition approximation at `s ∈ closedBall c (9/4)`. -/
private lemma ecanonical_logDeriv_approx_step (B₀ : ℝ) (t : ℝ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) h (11 / 4 : ℝ))
    (hdiv_ball_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10))
    (hdiv_sphere_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10))
    {C_logh : ℝ}
    (h_logDeriv_h_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) (9 / 4 : ℝ),
      ‖logDeriv h z‖ ≤ C_logh * Real.log (|t| + 10))
    {s : ℂ} (hs : s ∈ Metric.closedBall (2 + Complex.I * t) (9 / 4 : ℝ))
    (hζ_ne : riemannZeta s ≠ 0) (hs1 : s ≠ 1) :
    ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)‖ ≤
      (4 * B₀ + C_logh) * Real.log (|t| + 10) := by
  let c : ℂ := 2 + Complex.I * t
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  have hR_pos : (0 : ℝ) < (11 / 4 : ℝ) := by norm_num
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
    (analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)
  let z : ℂ := s - c
  have hz_cb0 : z ∈ Metric.closedBall (0 : ℂ) (9 / 4 : ℝ) := by
    simpa [z, Metric.mem_closedBall, dist_eq_norm] using hs
  have hz_ballR : z ∈ Metric.ball (0 : ℂ) (11 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz_cb0
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hcz : c + z = s := by simp [z]
  have hfz_ne : f z ≠ 0 := by dsimp [f]; rw [hcz, zetaMulSubOne_eq_zero_iff]; exact fun h => hζ_ne h.2
  have hld_f : logDeriv f z = logDeriv riemannZeta s + (s - 1)⁻¹ := by
    have hcomp : logDeriv f z = logDeriv zetaMulSubOne s := by
      have hcomp_eq := logDeriv_comp (f := zetaMulSubOne) (g := fun w => c + w) (x := z)
        (analyticOnNhd_zetaMulSubOne _ (Set.mem_univ _)).differentiableAt
        ((differentiableAt_const _).add differentiableAt_id)
      rw [show (f = zetaMulSubOne ∘ (fun w => c + w)) from rfl, hcomp_eq,
        show deriv (fun w : ℂ => c + w) z = 1 by simp, mul_one, hcz]
    rw [hcomp, logDeriv_zetaMulSubOne_eq hs1 hζ_ne]
  lift (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support to Finset ℂ
    using D.meromorphicOn.divisor_ball_support_finite with t_b ht_b
  lift (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).support to Finset ℂ
    using divisor_sphere_support_finite with t_s ht_s
  have hz_not_tb : z ∉ t_b := by
    intro hmem
    have h0 := (hf_ana z (Metric.ball_subset_closedBall hz_ballR)).analyticOrderAt_eq_zero.2 hfz_ne
    have hsup : z ∈ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support := by rw [← ht_b]; exact hmem
    rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (hf_ana.mono Metric.ball_subset_closedBall) hz_ballR, h0] at hsup
    exact hsup (by simp)
  have hz_not_ts : z ∉ t_s := by
    intro hmem
    have hzu := (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).supportWithinDomain (by rw [← ht_s]; exact hmem)
    rw [Metric.mem_sphere, dist_zero_right] at hzu
    rw [Metric.mem_closedBall, dist_zero_right] at hz_cb0
    linarith
  have hev_fP := ecanonical_eventuallyEq_prod c z D t_b t_s ht_b ht_s hz_cb0 hz_not_tb hz_not_ts
  have hP_parts := ecanonical_logDeriv_prod_eq c z D t_b t_s ht_b hz_ballR hz_not_tb hz_not_ts
  have hsum_zeros_eq := ecanonical_ball_divisor_sum_eq c s (by simp [c]) t_b ht_b
  have herr_eq : logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ) =
      ((∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) *
          (starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z))) +
        (∑ u ∈ t_s, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) * (z - u)⁻¹)) +
        logDeriv h z := by
    rw [← hld_f, (logDeriv_congr_nhds hev_fP).eq_of_nhds, hP_parts, ← hsum_zeros_eq]
    have htb_expand : (∑ u ∈ t_b, (-(MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ)) *
          logDeriv (Complex.canonicalFactor (11 / 4 : ℝ) u) z) =
        (∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) / (z - u)) +
          (∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) *
            (starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hu_b : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
        (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain (by rw [← ht_b]; exact hu)
      rw [logDeriv_canonicalFactor_eq hR_pos hu_b (Metric.ball_subset_closedBall hz_ballR)
        (fun h => hz_not_tb (by subst h; exact hu))]
      ring
    rw [htb_expand]; ring
  have hrem := ecanonical_ball_sphere_remainder_norm_le B₀ t c z t_b t_s ht_b ht_s hz_cb0 hdiv_ball_le hdiv_sphere_le
  have hh_norm := h_logDeriv_h_bound z hz_cb0
  rw [herr_eq, add_mul]
  exact le_trans (norm_add_le _ _) (add_le_add hrem hh_norm)

/-- Shared triangle inequality decomposing `logDeriv ζ(s)` into local remainder, nearby zeros, and pole. -/
lemma norm_logDeriv_triangle (s c : ℂ) :
    ‖logDeriv riemannZeta s‖ ≤
      ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ)‖ +
      ‖∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ)‖ +
      ‖(s - 1)⁻¹‖ := by
  have hid : logDeriv riemannZeta s =
      ((logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ)) +
      (∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ))) - (s - 1)⁻¹ := by ring
  conv_lhs => rw [hid]
  calc ‖((logDeriv riemannZeta s + (s - 1)⁻¹ -
          ∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ)) +
        (∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ))) - (s - 1)⁻¹‖
      ≤ ‖(logDeriv riemannZeta s + (s - 1)⁻¹ -
          ∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ)) +
        (∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ))‖ + ‖(s - 1)⁻¹‖ :=
          norm_sub_le _ _
    _ ≤ ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
          ∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ)‖ +
        ‖∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ)‖ +
        ‖(s - 1)⁻¹‖ := by
          gcongr
          exact norm_add_le _ _

/-- Explicit local Blaschke / canonical decomposition representation for `logDeriv riemannZeta`
    on `closedBall (2 + I * t) (9 / 4)` with constant `103000`. -/
theorem logDeriv_riemannZeta_local_approx_explicit (t : ℝ)
    {s : ℂ} (hs : s ∈ Metric.closedBall (2 + Complex.I * t) (9 / 4 : ℝ))
    (hζ_ne : riemannZeta s ≠ 0) (hs1 : s ≠ 1) :
    ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
        (zetaZeroMult ρ : ℂ) / (s - ρ)‖ ≤ 103000 * Real.log (|t| + 10) := by
  let B₀ : ℝ := 92
  have hB₀_pos : (0 : ℝ) < B₀ := by norm_num
  have hB₀ : ∀ u : ℝ, ∑ᶠ v, (MeromorphicOn.divisor zetaMulSubOne
      (Metric.closedBall (2 + Complex.I * u) (11 / 4 : ℝ)) v : ℝ) ≤ B₀ * Real.log (|u| + 10) :=
    local_zero_count_closedBall_bound_explicit
  let C_h : ℝ := 3 + Real.log 4 * B₀
  let C₀ : ℝ := 2 * Real.log (11 / 4) * B₀ + 3
  let C_L : ℝ := C_h + C₀
  let C_logh : ℝ := 304 * C_L
  let C₄ : ℝ := 4 * B₀ + C_logh
  let c : ℂ := 2 + Complex.I * t
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  have hR_pos : (0 : ℝ) < (11 / 4 : ℝ) := by norm_num
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
    (analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)
  have hf_mero : MeromorphicOn f (Metric.closedBall 0 (11 / 4 : ℝ)) := hf_ana.meromorphicOn
  have hf0_ne : f 0 ≠ 0 := by simpa [f, c] using zetaMulSubOne_two_add_I_mul_ne_zero t
  have hf0_ord : meromorphicOrderAt f 0 = 0 := by
    have h0mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (11 / 4 : ℝ) := by simp [hR_pos.le]
    rw [(hf_ana 0 h0mem).meromorphicOrderAt_eq,
      (hf_ana 0 h0mem).analyticOrderAt_eq_zero.2 hf0_ne]
    rfl
  have hf_ord : ∀ u : Metric.closedBall (0 : ℂ) (11 / 4 : ℝ), meromorphicOrderAt f u ≠ ⊤ := by
    rw [← hf_mero.exists_meromorphicOrderAt_ne_top_iff_forall (isConnected_closedBall hR_pos.le)]
    exact ⟨⟨0, by simp [hR_pos.le]⟩, by simp [hf0_ord]⟩
  obtain ⟨h, D⟩ := hf_mero.exists_ecanonicalDecomp hf_ord
  obtain ⟨hdiv_ball_le, hdiv_sphere_le⟩ := ecanonical_divisor_bounds B₀ hB₀ t D
  have h_log_h_ub : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2 : ℝ),
      Real.log ‖h w‖ ≤ C_h * Real.log (|t| + 10) :=
    fun w hw => ecanonical_h_log_upper B₀ t D hdiv_sphere_le hw
  have h_log_h0_abs : |Real.log ‖h 0‖| ≤ C₀ * Real.log (|t| + 10) :=
    ecanonical_h_log_zero_abs B₀ hB₀_pos t D hf0_ord hdiv_ball_le hdiv_sphere_le
  have h_logDeriv_h_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) (9 / 4 : ℝ),
      ‖logDeriv h z‖ ≤ C_logh * Real.log (|t| + 10) :=
    fun z hz => ecanonical_logDeriv_h_bound B₀ hB₀_pos t D h_log_h_ub h_log_h0_abs hz
  have hstep := ecanonical_logDeriv_approx_step B₀ t D hdiv_ball_le hdiv_sphere_le
    h_logDeriv_h_bound hs hζ_ne hs1
  have hlog2_lt : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
  have hlog4_lt : Real.log 4 < 1.388 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have hlog11_4_lt : Real.log (11 / 4 : ℝ) < 1.069 := by
    have hsplit : Real.log (11 / 4 : ℝ) = Real.log 2 + Real.log (11 / 8 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h118 : Real.log (11 / 8 : ℝ) ≤ 3 / 8 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 8)
      linarith
    linarith
  have hC₄_le : C₄ ≤ 103000 := by
    dsimp [C₄, C_logh, C_L, C_h, C₀, B₀]
    linarith
  have hlog10_nn : 0 ≤ Real.log (|t| + 10) := Real.log_nonneg (by linarith [abs_nonneg t])
  exact le_trans hstep (mul_le_mul_of_nonneg_right hC₄_le hlog10_nn)

/-- **Goal 3**: Local Blaschke / canonical decomposition representation for `logDeriv riemannZeta`
    on `closedBall (2 + I * t) (9 / 4)`. -/
theorem logDeriv_riemannZeta_local_approx :
    ∃ C₄ > 0, ∀ t : ℝ, ∀ s ∈ Metric.closedBall (2 + Complex.I * t) (9 / 4 : ℝ),
      riemannZeta s ≠ 0 → s ≠ 1 →
      ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)‖ ≤ C₄ * Real.log (|t| + 10) :=
  ⟨103000, by norm_num, fun t _ hs hζ hs1 => logDeriv_riemannZeta_local_approx_explicit t hs hζ hs1⟩

end VonKoch
