module

public import VonKoch.Defs
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

open Real Complex MeasureTheory intervalIntegral Finset Filter
open scoped Topology ArithmeticFunction.vonMangoldt

namespace VonKoch

/-- Mellin transform of `ψ(x) - x` shifted by `s + 1`: `∫ x > 1, (ψ(x) - x) * x^(-(s+1)) dx`. -/
noncomputable def mellinPsiSubX (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (1 : ℝ), ((Chebyshev.psi x - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

private lemma cpow_ofReal_add_one {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (x : ℂ) ^ (-s) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  conv_lhs => lhs; rw [← Complex.cpow_one (x : ℂ)]
  rw [← Complex.cpow_add _ _ hx0]
  congr 1
  ring

private lemma hasDerivAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have hmem : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have hg : HasFDerivAt (fun z : ℂ => z ^ w) (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (w * (x : ℂ) ^ (w - 1))) (x : ℂ) :=
    (Complex.hasStrictDerivAt_cpow_const hmem).hasDerivAt.hasFDerivAt
  have hgR : HasFDerivAt (fun z : ℂ => z ^ w)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (w * (x : ℂ) ^ (w - 1))).restrictScalars ℝ) (x : ℂ) :=
    hg.restrictScalars ℝ
  have hcomp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ w)
      ((ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (w * (x : ℂ) ^ (w - 1)))) ((1 : ℝ) : ℂ)) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      hgR.comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
  refine hcomp.congr_deriv ?_
  simp

private lemma norm_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖(x : ℂ) ^ w‖ = x ^ w.re := by
  simpa [Real.norm_eq_abs, abs_of_pos hx] using Complex.norm_cpow_eq_rpow_re_of_pos hx w

private lemma aestronglyMeasurable_ofReal_cpow (w : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ w) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro x hx
  have hcont : ContinuousAt (fun t : ℝ => (t : ℂ) ^ w) x :=
    (hasDerivAt_ofReal_cpow (lt_trans zero_lt_one hx) w).continuousAt
  exact hcont.continuousWithinAt

lemma integrableOn_psi_mul_cpow {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) volume := by
  have hdom : IntegrableOn (fun x : ℝ => (Real.log 4 + 4) * x ^ (-s.re))
      (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (Real.log 4 + 4)
  refine hdom.mono' ?_ ?_
  · exact (Complex.continuous_ofReal.measurable.comp Chebyshev.psi_mono.measurable).aestronglyMeasurable.mul
      (aestronglyMeasurable_ofReal_cpow (-(s + 1)))
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_)
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Chebyshev.psi_nonneg x),
      norm_ofReal_cpow hx_pos]
    have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [hre]
    have hpsi : Chebyshev.psi x ≤ (Real.log 4 + 4) * x :=
      Chebyshev.psi_le_const_mul_self (le_of_lt hx_pos)
    have hx_pow_nonneg : 0 ≤ x ^ (-s.re - 1) := Real.rpow_nonneg (le_of_lt hx_pos) _
    calc Chebyshev.psi x * x ^ (-s.re - 1)
        ≤ ((Real.log 4 + 4) * x) * x ^ (-s.re - 1) := mul_le_mul_of_nonneg_right hpsi hx_pow_nonneg
      _ = (Real.log 4 + 4) * (x * x ^ (-s.re - 1)) := by ring
      _ = (Real.log 4 + 4) * x ^ (-s.re) := by
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hx_pos]
          congr 1
          ring

lemma integrableOn_id_mul_cpow {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) volume := by
  have hdom : IntegrableOn (fun x : ℝ => x ^ (-s.re)) (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hdom.mono' ?_ ?_
  · exact (Complex.continuous_ofReal.aestronglyMeasurable).mul (aestronglyMeasurable_ofReal_cpow _)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_)
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    rw [cpow_ofReal_add_one hx_pos, norm_ofReal_cpow hx_pos]
    simp

private lemma psi_cpow_step_integral {s : ℂ} (hs0 : s ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    s * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) =
      (Chebyshev.psi k : ℂ) * ((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)) := by
  have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcongr : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) =
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (Chebyshev.psi k : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    rw [intervalIntegral.integral_of_le hkle, intervalIntegral.integral_of_le hkle]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    have hfl : ⌊x⌋₊ = k := by
      rw [Nat.floor_eq_iff (by linarith [hk_pos, hx.1])]
      exact ⟨le_of_lt hx.1, by simpa [Nat.cast_add, Nat.cast_one] using hx.2⟩
    rw [Chebyshev.psi_eq_psi_coe_floor x, hfl]
  rw [hcongr, intervalIntegral.integral_const_mul]
  let F : ℝ → ℂ := fun x => -(x : ℂ) ^ (-s) / s
  have hF : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt F ((x : ℂ) ^ (-(s + 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le hkle] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
    have hd := ((hasDerivAt_ofReal_cpow hx_pos (-s)).neg).div_const s
    refine hd.congr_deriv ?_
    field_simp [hs0]
    congr 1
    ring
  have hF' : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1)))
      (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hkle]
    intro x hx
    exact (hasDerivAt_ofReal_cpow (lt_of_lt_of_le hk_pos hx.1) (-(s + 1))).continuousAt.continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hF'.intervalIntegrable
  rw [hFTC]
  simp only [F]
  have hcast : (((k + 1 : ℕ) : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by norm_cast
  have hcastk : ((k : ℝ) : ℂ) = (k : ℂ) := by norm_cast
  rw [hcast, hcastk]
  field_simp [hs0]
  ring

private lemma psi_mellin_telescope (s : ℂ) :
    ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.Ico 1 (N + 1),
        (Chebyshev.psi k : ℂ) * ((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s))) =
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)) -
        (Chebyshev.psi N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Nat.Ico_succ_singleton, Finset.Icc_self, Chebyshev.psi_one]
  | succ N hN ih =>
    have hIco : Finset.Ico 1 (N + 2) = insert (N + 1) (Finset.Ico 1 (N + 1)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIco, Finset.sum_insert (by simp), hIcc, Finset.sum_insert (by simp), ih]
    have hpsi_diff : Chebyshev.psi (N + 1 : ℕ) - Chebyshev.psi N =
        ArithmeticFunction.vonMangoldt (N + 1) := by
      rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
      simp only [Nat.floor_natCast]
      have hIcc0 : Finset.Icc 0 (N + 1) = insert (N + 1) (Finset.Icc 0 N) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc0, Finset.sum_insert (by simp)]
      ring
    have hpsi_c : (Chebyshev.psi (N + 1 : ℕ) : ℂ) =
        (Chebyshev.psi N : ℂ) + (ArithmeticFunction.vonMangoldt (N + 1) : ℂ) := by
      exact_mod_cast (by linarith [hpsi_diff] :
        Chebyshev.psi (N + 1 : ℕ) = Chebyshev.psi N + ArithmeticFunction.vonMangoldt (N + 1))
    push_cast at hpsi_c ⊢
    rw [hpsi_c]
    ring

theorem LSeries_vonMangoldt_eq_mellin_psi {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s =
      s * ∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp only [Complex.zero_re] at hs; linarith
  have hint_Ioi := integrableOn_psi_mul_cpow hs
  have hfin : ∀ N : ℕ, 1 ≤ N →
      s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) =
        (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)) -
          (Chebyshev.psi N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) := by
    intro N hN
    have h1 : ((1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
    have hsum : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) =
        ∑ k ∈ Finset.Ico 1 (N + 1),
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
      rw [← h1]
      symm
      refine intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega) (fun k hk => ?_)
      have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hkle]
      exact hint_Ioi.mono_set (fun x hx => lt_of_le_of_lt hk1 hx.1)
    rw [hsum, Finset.mul_sum]
    have h_each : ∑ k ∈ Finset.Ico 1 (N + 1),
          s * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) =
        ∑ k ∈ Finset.Ico 1 (N + 1),
          (Chebyshev.psi k : ℂ) * ((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)) :=
      Finset.sum_congr rfl (fun k hk => psi_cpow_step_integral hs0 k (Finset.mem_Ico.1 hk).1)
    rw [h_each, psi_mellin_telescope s N hN]
  have hLHS_tendsto : Tendsto
      (fun N : ℕ => s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)))
      atTop (𝓝 (s * ∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)))) := by
    refine Tendsto.const_mul s ?_
    refine intervalIntegral_tendsto_integral_Ioi 1 hint_Ioi ?_
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have htail_tendsto : Tendsto
      (fun N : ℕ => (Chebyshev.psi N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun N : ℕ => (Real.log 4 + 4) * ((N + 1 : ℕ) : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ => (Real.log 4 + 4) * x ^ (1 - s.re)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).const_mul (Real.log 4 + 4)
      exact this.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h0
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Chebyshev.psi_nonneg N),
      show (((N + 1 : ℕ) : ℂ)) = ((((N + 1 : ℕ) : ℝ)) : ℂ) by norm_cast,
      norm_ofReal_cpow hN1_pos, Complex.neg_re]
    have hpsi : Chebyshev.psi N ≤ (Real.log 4 + 4) * ((N + 1 : ℕ) : ℝ) := by
      calc Chebyshev.psi N ≤ (Real.log 4 + 4) * (N : ℝ) :=
            Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
        _ ≤ (Real.log 4 + 4) * ((N + 1 : ℕ) : ℝ) := by
            gcongr; omega
    calc Chebyshev.psi N * ((N + 1 : ℕ) : ℝ) ^ (-s.re)
        ≤ ((Real.log 4 + 4) * ((N + 1 : ℕ) : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hpsi (Real.rpow_nonneg (le_of_lt hN1_pos) _)
      _ = (Real.log 4 + 4) * (((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re)) := by ring
      _ = (Real.log 4 + 4) * ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one ((N + 1 : ℕ) : ℝ)]
          rw [← Real.rpow_add hN1_pos]
          rfl
  have hsum_tendsto : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s))
      atTop (𝓝 (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s)) := by
    have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum.tendsto_sum_nat
    have hL' := hL.comp (tendsto_add_atTop_nat 1)
    refine hL'.congr (fun N => ?_)
    dsimp only [Function.comp_def]
    have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
    simp [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, Complex.cpow_neg]
  have hRHS_tendsto : Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)) -
          (Chebyshev.psi N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s - 0)) :=
    hsum_tendsto.sub htail_tendsto
  have h_eq : (fun N : ℕ =>
      s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1))) =ᶠ[atTop]
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)) -
          (Chebyshev.psi N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact hfin N hN
  have hlim := tendsto_nhds_unique (hLHS_tendsto.congr' h_eq) hRHS_tendsto
  rw [sub_zero] at hlim
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  exact hlim.symm

theorem mellin_id_eq {s : ℂ} (hs : 1 < s.re) :
    s * ∫ x in Set.Ioi (1 : ℝ), (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = s / (s - 1) := by
  have hs1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1s : 1 - s ≠ 0 := by intro h; exact hs1 (by linear_combination -h)
  let F : ℝ → ℂ := fun x => (x : ℂ) ^ (1 - s) / (1 - s)
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt F ((x : ℂ) * (x : ℂ) ^ (-(s + 1))) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hd := (hasDerivAt_ofReal_cpow hx_pos (1 - s)).div_const (1 - s)
    refine hd.congr_deriv ?_
    rw [cpow_ofReal_add_one hx_pos]
    field_simp [h1s]
    congr 1; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun x : ℝ => x ^ (1 - s.re) / ‖1 - s‖) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).div_const ‖1 - s‖
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [F, norm_div, norm_ofReal_cpow hx, Complex.sub_re, Complex.one_re, le_refl]
  have hint_eq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_id_mul_cpow hs) htend
  have hF1 : F 1 = (1 - s)⁻¹ := by simp [F]
  rw [hint_eq, hF1, zero_sub]
  field_simp [hs1, h1s]
  ring

theorem neg_deriv_riemannZeta_div_sub_eq {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s - s / (s - 1) = s * mellinPsiSubX s := by
  rw [LSeries_vonMangoldt_eq_mellin_psi hs, ← mellin_id_eq hs]
  have h1 := integrableOn_psi_mul_cpow hs
  have h2 := integrableOn_id_mul_cpow hs
  have hsub := MeasureTheory.integral_sub h1 h2
  have hcongr : (∫ x in Set.Ioi (1 : ℝ),
      ((Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) - (x : ℂ) * (x : ℂ) ^ (-(s + 1)))) =
      mellinPsiSubX s := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    push_cast
    ring
  rw [← hcongr, hsub]
  ring

private lemma log_le_rpow_div {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ δ⁻¹ * x ^ δ := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpow_pos : 0 < x ^ δ := Real.rpow_pos_of_pos hx_pos δ
  have h1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hx_pos] at h1
  have h2 : δ * Real.log x ≤ x ^ δ := by linarith
  calc Real.log x = δ⁻¹ * (δ * Real.log x) := by field_simp [ne_of_gt hδ]
    _ ≤ δ⁻¹ * x ^ δ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem differentiableOn_mellinPsiSubX (hψ : PsiBound) :
    DifferentiableOn ℂ mellinPsiSubX {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  rcases hψ with ⟨M, hM, hbound⟩
  intro s₀ hs₀
  have hs₀_re : (1 / 2 : ℝ) < s₀.re := hs₀
  let δ : ℝ := (s₀.re - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let ε : ℝ := δ / 6
  have hε_eq : ε = δ / 6 := rfl
  have hε : 0 < ε := by rw [hε_eq]; linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  let F : ℂ → ℝ → ℂ := fun s x => ((Chebyshev.psi x - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s x =>
    ((Chebyshev.psi x - x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)) * (-Complex.log (x : ℂ)))
  let C_dom : ℝ := 2 * ε⁻¹ + M * ε⁻¹ ^ 3
  let bound : ℝ → ℝ := fun x => C_dom * x ^ (-(1 + δ / 2))
  have hball : Metric.ball s₀ δ ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hδ
  have hmeas_F : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := by
    intro s
    have hm1 : AEStronglyMeasurable (fun x : ℝ => ((Chebyshev.psi x - x : ℝ) : ℂ)) μ :=
      (Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).aestronglyMeasurable
    simpa only [F, Pi.mul_def] using hm1.mul (aestronglyMeasurable_ofReal_cpow (-(s + 1)))
  have hmeas_F' : AEStronglyMeasurable (F' s₀) μ := by
    have hm_rlog : AEStronglyMeasurable (fun x : ℝ => ((-Real.log x : ℝ) : ℂ)) μ := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      refine Complex.continuous_ofReal.continuousWithinAt.comp ?_ (Set.mapsTo_univ _ _)
      exact (Real.continuousAt_log (ne_of_gt (lt_trans zero_lt_one hx))).neg.continuousWithinAt
    have hm_clog : AEStronglyMeasurable (fun x : ℝ => -Complex.log (x : ℂ)) μ := by
      refine hm_rlog.congr (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_))
      dsimp only
      rw [← Complex.ofReal_log (le_of_lt (lt_trans zero_lt_one hx))]
      push_cast; rfl
    simpa only [F', F, Pi.mul_def, mul_assoc] using (hmeas_F s₀).mul hm_clog
  have h_psi_sub_x : ∀ x : ℝ, 1 < x →
      |Chebyshev.psi x - x| ≤ 2 + M * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
    intro x hx
    by_cases hx2 : 2 ≤ x
    · have hb := hbound x hx2
      rw [Real.sqrt_eq_rpow] at hb
      linarith
    · have hlt : x < 2 := not_le.1 hx2
      rw [Chebyshev.psi_eq_zero_of_lt_two hlt, zero_sub, abs_neg, abs_of_pos (by linarith)]
      have hsq_nonneg : 0 ≤ M * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by positivity
      linarith
  have hF_dom_s₀ : Integrable (F s₀) μ := by
    have hdom0 : Integrable (fun x : ℝ => (2 + M * ε⁻¹ ^ 2) * x ^ (-(1 + δ))) μ :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + δ) < -1) zero_lt_one).const_mul _
    refine hdom0.mono' (hmeas_F s₀) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_)
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hx1 : 1 ≤ x := le_of_lt hx
    rw [norm_mul, Complex.norm_real, norm_ofReal_cpow hx_pos,
      show (-(s₀ + 1)).re = -s₀.re - 1 by simp; ring]
    have hlog := log_le_rpow_div hx1 hε
    have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlog_sq : (Real.log x) ^ 2 ≤ ε⁻¹ ^ 2 * x ^ (2 * ε) := by
      calc (Real.log x) ^ 2 ≤ (ε⁻¹ * x ^ ε) ^ 2 := pow_le_pow_left₀ hlog_nonneg hlog 2
        _ = ε⁻¹ ^ 2 * (x ^ ε) ^ (2 : ℕ) := by ring
        _ = ε⁻¹ ^ 2 * (x ^ ε) ^ (2 : ℝ) := by rw [← Real.rpow_natCast (x ^ ε) 2]; norm_num
        _ = ε⁻¹ ^ 2 * x ^ (2 * ε) := by rw [← Real.rpow_mul (le_of_lt hx_pos)]; congr 2; ring
    have hle1 : (1 : ℝ) ≤ x ^ (1 / 2 + 2 * ε) := Real.one_le_rpow hx1 (by positivity)
    have hpow_s₀ : x ^ (-s₀.re - 1) ≤ x ^ (-(3 / 2 + 2 * δ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hx1
      dsimp [δ]; linarith
    have h1 : 2 ≤ 2 * x ^ (1 / 2 + 2 * ε) := by linarith
    have h2 : M * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 ≤
        M * ε⁻¹ ^ 2 * x ^ (1 / 2 + 2 * ε) := by
      calc M * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2
          ≤ M * x ^ (1 / 2 : ℝ) * (ε⁻¹ ^ 2 * x ^ (2 * ε)) := by gcongr
        _ = M * ε⁻¹ ^ 2 * (x ^ (1 / 2 : ℝ) * x ^ (2 * ε)) := by ring
        _ = M * ε⁻¹ ^ 2 * x ^ (1 / 2 + 2 * ε) := by rw [← Real.rpow_add hx_pos]
    calc |Chebyshev.psi x - x| * x ^ (-s₀.re - 1)
        ≤ (2 + M * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2) * x ^ (-(3 / 2 + 2 * δ)) :=
          mul_le_mul (h_psi_sub_x x hx) hpow_s₀ (Real.rpow_nonneg (le_of_lt hx_pos) _) (by positivity)
      _ ≤ (2 * x ^ (1 / 2 + 2 * ε) + M * ε⁻¹ ^ 2 * x ^ (1 / 2 + 2 * ε)) * x ^ (-(3 / 2 + 2 * δ)) := by
          gcongr
      _ = (2 + M * ε⁻¹ ^ 2) * (x ^ (1 / 2 + 2 * ε) * x ^ (-(3 / 2 + 2 * δ))) := by ring
      _ = (2 + M * ε⁻¹ ^ 2) * x ^ (1 / 2 + 2 * ε + -(3 / 2 + 2 * δ)) := by
          rw [← Real.rpow_add hx_pos]
      _ ≤ (2 + M * ε⁻¹ ^ 2) * x ^ (-(1 + δ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by positivity)
          linarith [hε_eq]
  have hbound_int : Integrable bound μ :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + δ / 2) < -1) zero_lt_one).const_mul C_dom
  have h_bound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ δ, ‖F' s x‖ ≤ bound x := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx s hs => ?_)
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hx1 : 1 ≤ x := le_of_lt hx
    have hre_s : 1 / 2 + δ < s.re := by
      have hdist : |s.re - s₀.re| < δ := by
        calc |s.re - s₀.re| = |(s - s₀).re| := by simp
          _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
          _ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hs
      have := abs_sub_lt_iff.1 hdist
      dsimp [δ] at *; linarith
    have hlog := log_le_rpow_div hx1 hε
    have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlog_cu : (Real.log x) ^ 3 ≤ ε⁻¹ ^ 3 * x ^ (3 * ε) := by
      calc (Real.log x) ^ 3 ≤ (ε⁻¹ * x ^ ε) ^ 3 := pow_le_pow_left₀ hlog_nonneg hlog 3
        _ = ε⁻¹ ^ 3 * (x ^ ε) ^ (3 : ℕ) := by ring
        _ = ε⁻¹ ^ 3 * (x ^ ε) ^ (3 : ℝ) := by rw [← Real.rpow_natCast (x ^ ε) 3]; norm_num
        _ = ε⁻¹ ^ 3 * x ^ (3 * ε) := by rw [← Real.rpow_mul (le_of_lt hx_pos)]; congr 2; ring
    have hnorm_log : ‖-Complex.log (x : ℂ)‖ = Real.log x := by
      rw [norm_neg, ← Complex.ofReal_log (le_of_lt hx_pos), Complex.norm_real, Real.norm_of_nonneg hlog_nonneg]
    rw [show F' s x = ((Chebyshev.psi x - x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)) * (-Complex.log (x : ℂ))) from rfl]
    rw [norm_mul, norm_mul, Complex.norm_real, norm_ofReal_cpow hx_pos, hnorm_log,
      show (-(s + 1)).re = -s.re - 1 by simp; ring]
    have hpow_s : x ^ (-s.re - 1) ≤ x ^ (-(3 / 2 + δ)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hle1 : (1 : ℝ) ≤ x ^ (1 / 2 + 2 * ε) := Real.one_le_rpow hx1 (by positivity)
    have ht1 : 2 * Real.log x ≤ 2 * ε⁻¹ * x ^ (1 / 2 + 3 * ε) := by
      calc 2 * Real.log x ≤ 2 * (ε⁻¹ * x ^ ε) := by gcongr
        _ = 2 * ε⁻¹ * (1 * x ^ ε) := by ring
        _ ≤ 2 * ε⁻¹ * (x ^ (1 / 2 + 2 * ε) * x ^ ε) := by gcongr
        _ = 2 * ε⁻¹ * x ^ (1 / 2 + 3 * ε) := by
            rw [← Real.rpow_add hx_pos]
            congr 2
            ring
    have ht2 : M * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 * Real.log x ≤
        M * ε⁻¹ ^ 3 * x ^ (1 / 2 + 3 * ε) := by
      calc M * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 * Real.log x
          = M * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 3 := by ring
        _ ≤ M * x ^ (1 / 2 : ℝ) * (ε⁻¹ ^ 3 * x ^ (3 * ε)) := by gcongr
        _ = M * ε⁻¹ ^ 3 * (x ^ (1 / 2 : ℝ) * x ^ (3 * ε)) := by ring
        _ = M * ε⁻¹ ^ 3 * x ^ (1 / 2 + 3 * ε) := by rw [← Real.rpow_add hx_pos]
    have hsum_le : |Chebyshev.psi x - x| * Real.log x ≤ C_dom * x ^ (1 / 2 + 3 * ε) := by
      calc |Chebyshev.psi x - x| * Real.log x
          ≤ (2 + M * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2) * Real.log x := by
            gcongr; exact h_psi_sub_x x hx
        _ = 2 * Real.log x + M * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 * Real.log x := by ring
        _ ≤ 2 * ε⁻¹ * x ^ (1 / 2 + 3 * ε) + M * ε⁻¹ ^ 3 * x ^ (1 / 2 + 3 * ε) :=
            add_le_add ht1 ht2
        _ = C_dom * x ^ (1 / 2 + 3 * ε) := by dsimp [C_dom]; ring
    calc |Chebyshev.psi x - x| * (x ^ (-s.re - 1) * Real.log x)
        = (|Chebyshev.psi x - x| * Real.log x) * x ^ (-s.re - 1) := by ring
      _ ≤ (C_dom * x ^ (1 / 2 + 3 * ε)) * x ^ (-(3 / 2 + δ)) :=
          mul_le_mul hsum_le hpow_s (Real.rpow_nonneg (le_of_lt hx_pos) _) (by positivity)
      _ = C_dom * (x ^ (1 / 2 + 3 * ε) * x ^ (-(3 / 2 + δ))) := by ring
      _ = C_dom * x ^ (-(1 + δ / 2)) := by
          rw [← Real.rpow_add hx_pos]
          congr 2; linarith [hε_eq]
  have h_diff : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (fun s => F s x) (F' s x) s := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx s _ => ?_)
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hx))
    have h_exp : HasDerivAt (fun s : ℂ => -(s + 1)) (-1) s :=
      ((hasDerivAt_id s).add_const 1).neg
    have h_cpow := h_exp.const_cpow (Or.inl hx0)
    have h_mul := h_cpow.const_mul ((Chebyshev.psi x - x : ℝ) : ℂ)
    refine h_mul.congr_deriv ?_
    dsimp only [F']
    ring
  have h_main := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    (Eventually.of_forall (fun s => hmeas_F s)) hF_dom_s₀ hmeas_F' h_bound hbound_int h_diff
  exact h_main.2.differentiableAt.differentiableWithinAt

end VonKoch
