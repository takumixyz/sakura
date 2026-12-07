module

public import VonKoch.AbelSummation
public import VonKoch.MellinTransform
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

open Complex Filter Topology

namespace VonKoch

/-- The punctured right half-plane `{s : ℂ | 1/2 < s.re} \ {1}`. -/
def rightHalfPlanePunctured : Set ℂ :=
  {s : ℂ | (1 / 2 : ℝ) < s.re} \ {1}

/-- Openness of the punctured half-plane `rightHalfPlanePunctured`. -/
lemma isOpen_rightHalfPlanePunctured : IsOpen rightHalfPlanePunctured :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton

/-- Preconnectedness of `rightHalfPlanePunctured`. -/
lemma isPreconnected_rightHalfPlanePunctured : IsPreconnected rightHalfPlanePunctured := by
  let U₁ : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re ∧ 0 < s.im}
  let U₂ : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re ∧ s.im < 0}
  let U₃ : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re ∧ s.re < 1}
  let U₄ : Set ℂ := {s : ℂ | 1 < s.re}
  have hU₁ : Convex ℝ U₁ :=
    (convex_halfSpace_gt Complex.reLm.isLinear _).inter
      (convex_halfSpace_gt Complex.imLm.isLinear _)
  have hU₂ : Convex ℝ U₂ :=
    (convex_halfSpace_gt Complex.reLm.isLinear _).inter
      (convex_halfSpace_lt Complex.imLm.isLinear _)
  have hU₃ : Convex ℝ U₃ :=
    (convex_halfSpace_gt Complex.reLm.isLinear _).inter
      (convex_halfSpace_lt Complex.reLm.isLinear _)
  have hU₄ : Convex ℝ U₄ := convex_halfSpace_gt Complex.reLm.isLinear _
  have h13 : (U₁ ∩ U₃).Nonempty := ⟨⟨3 / 4, 1⟩, by norm_num [U₁, U₃]⟩
  have h23 : (U₂ ∩ U₃).Nonempty := ⟨⟨3 / 4, -1⟩, by norm_num [U₂, U₃]⟩
  have h14 : (U₁ ∩ U₄).Nonempty := ⟨⟨2, 1⟩, by norm_num [U₁, U₄]⟩
  have h13_p : IsPreconnected (U₁ ∪ U₃) := hU₁.isPreconnected.union' h13 hU₃.isPreconnected
  have h132_p : IsPreconnected ((U₁ ∪ U₃) ∪ U₂) := by
    refine h13_p.union' ?_ hU₂.isPreconnected
    rcases h23 with ⟨z, hz2, hz3⟩
    exact ⟨z, Or.inr hz3, hz2⟩
  have hall_p : IsPreconnected (((U₁ ∪ U₃) ∪ U₂) ∪ U₄) := by
    refine h132_p.union' ?_ hU₄.isPreconnected
    rcases h14 with ⟨z, hz1, hz4⟩
    exact ⟨z, Or.inl (Or.inl hz1), hz4⟩
  have heq : rightHalfPlanePunctured = ((U₁ ∪ U₃) ∪ U₂) ∪ U₄ := by
    ext s
    simp only [rightHalfPlanePunctured, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_union, U₁, U₂, U₃, U₄]
    constructor
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy s.im 0 with him | him | him
      · exact Or.inl (Or.inr ⟨hre, him⟩)
      · rcases lt_trichotomy s.re 1 with hs1 | hs1 | hs1
        · exact Or.inl (Or.inl (Or.inr ⟨hre, hs1⟩))
        · exfalso; apply hne; exact Complex.ext hs1 (by simpa using him)
        · exact Or.inr hs1
      · exact Or.inl (Or.inl (Or.inl ⟨hre, him⟩))
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h1)
      · exact ⟨h1, fun h => by rw [h] at h2; norm_num at h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; norm_num at h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; norm_num at h2⟩
      · exact ⟨by linarith, fun h => by rw [h] at h1; norm_num at h1⟩
  rw [heq]
  exact hall_p

/-- Analytic continuation of `-ζ'(s) / ζ(s)` on `Re(s) > 1/2` under `PsiBound`. -/
noncomputable def H (s : ℂ) : ℂ :=
  s * mellinPsiSubX s + s / (s - 1)

private lemma differentiableOn_H (hψ : PsiBound) :
    DifferentiableOn ℂ H rightHalfPlanePunctured := by
  have hm := (differentiableOn_mellinPsiSubX hψ).mono (Set.sdiff_subset : rightHalfPlanePunctured ⊆ _)
  refine (differentiableOn_id.mul hm).add ?_
  refine differentiableOn_id.div (differentiableOn_id.sub (differentiableOn_const 1)) ?_
  intro s hs
  exact sub_ne_zero.mpr hs.2

private lemma analyticOnNhd_riemannZeta_punctured :
    AnalyticOnNhd ℂ riemannZeta rightHalfPlanePunctured := by
  have hdiff : DifferentiableOn ℂ riemannZeta rightHalfPlanePunctured :=
    fun s hs => (differentiableAt_riemannZeta hs.2).differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_rightHalfPlanePunctured

private lemma analyticOnNhd_H (hψ : PsiBound) :
    AnalyticOnNhd ℂ H rightHalfPlanePunctured :=
  (differentiableOn_H hψ).analyticOnNhd isOpen_rightHalfPlanePunctured

/-- Identity `-ζ'(s) = ζ(s) * H(s)` on `rightHalfPlanePunctured` by analytic continuation. -/
lemma neg_deriv_riemannZeta_eq_mul_H (hψ : PsiBound) :
    Set.EqOn (fun s => -deriv riemannZeta s) (fun s => riemannZeta s * H s)
      rightHalfPlanePunctured := by
  have hf : AnalyticOnNhd ℂ (fun s => -deriv riemannZeta s) rightHalfPlanePunctured :=
    analyticOnNhd_riemannZeta_punctured.deriv.neg
  have hg : AnalyticOnNhd ℂ (fun s => riemannZeta s * H s) rightHalfPlanePunctured :=
    analyticOnNhd_riemannZeta_punctured.mul (analyticOnNhd_H hψ)
  have h2 : (2 : ℂ) ∈ rightHalfPlanePunctured := by
    refine ⟨by norm_num, ?_⟩
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hev : (fun s => -deriv riemannZeta s) =ᶠ[𝓝 (2 : ℂ)] (fun s => riemannZeta s * H s) := by
    have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
    have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hs)
    have hrel := neg_deriv_riemannZeta_div_sub_eq hs
    have hmul : -deriv riemannZeta s - riemannZeta s * (s / (s - 1)) =
        riemannZeta s * (s * mellinPsiSubX s) := by
      calc -deriv riemannZeta s - riemannZeta s * (s / (s - 1))
          = riemannZeta s * (-deriv riemannZeta s / riemannZeta s - s / (s - 1)) := by
            field_simp [hz]
        _ = riemannZeta s * (s * mellinPsiSubX s) := by rw [hrel]
    dsimp only [H]
    linear_combination hmul
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_rightHalfPlanePunctured h2 hev

/-- Non-vanishing of `ζ(s)` on `Re(s) > 1/2` (`s ≠ 1`) assuming `PsiBound`. -/
theorem riemannZeta_ne_zero_of_half_lt_re (hψ : PsiBound)
    {s₀ : ℂ} (hre : (1 / 2 : ℝ) < s₀.re) (hne1 : s₀ ≠ 1) :
    riemannZeta s₀ ≠ 0 := by
  intro hz0
  have hs₀ : s₀ ∈ rightHalfPlanePunctured := ⟨hre, hne1⟩
  have hana : AnalyticAt ℂ riemannZeta s₀ := analyticOnNhd_riemannZeta_punctured s₀ hs₀
  have hnot_ev0 : ¬ (riemannZeta =ᶠ[𝓝 s₀] (0 : ℂ → ℂ)) := by
    intro hev0
    have h2 : (2 : ℂ) ∈ rightHalfPlanePunctured := ⟨by norm_num, by
      intro h; have := congrArg Complex.re h; norm_num at this⟩
    have hzero2 : riemannZeta 2 = 0 :=
      analyticOnNhd_riemannZeta_punctured.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_rightHalfPlanePunctured hs₀ hev0 h2
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re) hzero2
  obtain ⟨m, g, hg_ana, hg_ne, hm⟩ := hana.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot_ev0
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hval := hm.self_of_nhds
    simp only [hm0, pow_zero, one_smul] at hval
    rw [hval] at hz0
    exact hg_ne hz0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have h_eq_nhds : (fun s => -deriv riemannZeta s) =ᶠ[𝓝 s₀] (fun s => riemannZeta s * H s) := by
    filter_upwards [isOpen_rightHalfPlanePunctured.mem_nhds hs₀] with s hs
    exact neg_deriv_riemannZeta_eq_mul_H hψ hs
  have h_deriv_fact : deriv riemannZeta =ᶠ[𝓝 s₀]
      (fun s => ((k + 1 : ℕ) : ℂ) * (s - s₀) ^ k * g s + (s - s₀) ^ (k + 1) * deriv g s) := by
    have h_ev_mul : riemannZeta =ᶠ[𝓝 s₀] (fun s => (s - s₀) ^ (k + 1) * g s) := by
      filter_upwards [hm] with s hs
      simpa [smul_eq_mul, Nat.succ_eq_add_one] using hs
    have hderiv_hm : deriv riemannZeta =ᶠ[𝓝 s₀] deriv (fun s => (s - s₀) ^ (k + 1) * g s) :=
      EventuallyEq.deriv h_ev_mul
    refine hderiv_hm.trans ?_
    filter_upwards [hg_ana.eventually_analyticAt] with s hgs
    have hd_pow : HasDerivAt (fun z : ℂ => (z - s₀) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (s - s₀) ^ k) s := by
      simpa using ((hasDerivAt_id s).sub_const s₀).fun_pow (k + 1)
    have hd_prod := hd_pow.fun_mul hgs.differentiableAt.hasDerivAt
    simpa [mul_assoc] using hd_prod.deriv
  have h_cancel : ∀ᶠ s in 𝓝[≠] s₀,
      -(((k + 1 : ℕ) : ℂ) * g s + (s - s₀) * deriv g s) = (s - s₀) * g s * H s := by
    have h_ev1 : ∀ᶠ s in 𝓝[≠] s₀, -deriv riemannZeta s = riemannZeta s * H s :=
      h_eq_nhds.filter_mono nhdsWithin_le_nhds
    have h_ev2 : ∀ᶠ s in 𝓝[≠] s₀, riemannZeta s = (s - s₀) ^ (k + 1) * g s := by
      simpa [smul_eq_mul] using (hm.filter_mono nhdsWithin_le_nhds)
    have h_ev3 : ∀ᶠ s in 𝓝[≠] s₀,
        deriv riemannZeta s =
          ((k + 1 : ℕ) : ℂ) * (s - s₀) ^ k * g s + (s - s₀) ^ (k + 1) * deriv g s :=
      h_deriv_fact.filter_mono nhdsWithin_le_nhds
    filter_upwards [h_ev1, h_ev2, h_ev3, self_mem_nhdsWithin] with s h1 h2 h3 hs_ne
    have hsub_ne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs_ne
    have hpow_ne : (s - s₀) ^ k ≠ 0 := pow_ne_zero k hsub_ne
    rw [h2, h3] at h1
    have hpoly : (s - s₀) ^ k * (-(((k + 1 : ℕ) : ℂ) * g s + (s - s₀) * deriv g s)) =
        (s - s₀) ^ k * ((s - s₀) * g s * H s) := by
      calc (s - s₀) ^ k * (-(((k + 1 : ℕ) : ℂ) * g s + (s - s₀) * deriv g s))
          = -(((k + 1 : ℕ) : ℂ) * (s - s₀) ^ k * g s + (s - s₀) ^ (k + 1) * deriv g s) := by ring
        _ = (s - s₀) ^ (k + 1) * g s * H s := h1
        _ = (s - s₀) ^ k * ((s - s₀) * g s * H s) := by ring
    exact mul_left_cancel₀ hpow_ne hpoly
  have hLHS_lim : Tendsto (fun s => -(((k + 1 : ℕ) : ℂ) * g s + (s - s₀) * deriv g s))
      (𝓝[≠] s₀) (𝓝 (-(((k + 1 : ℕ) : ℂ) * g s₀))) := by
    have ht : Tendsto (fun s => -(((k + 1 : ℕ) : ℂ) * g s + (s - s₀) * deriv g s))
        (𝓝 s₀) (𝓝 (-(((k + 1 : ℕ) : ℂ) * g s₀ + (s₀ - s₀) * deriv g s₀))) := by
      refine ContinuousAt.tendsto ?_
      exact (((continuousAt_const.mul hg_ana.continuousAt).add
        ((continuousAt_id.sub continuousAt_const).mul hg_ana.deriv.continuousAt))).neg
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hRHS_lim : Tendsto (fun s => (s - s₀) * g s * H s) (𝓝[≠] s₀) (𝓝 0) := by
    have hH_cont : ContinuousAt H s₀ :=
      ((differentiableOn_H hψ) s₀ hs₀).differentiableAt
        (isOpen_rightHalfPlanePunctured.mem_nhds hs₀) |>.continuousAt
    have ht : Tendsto (fun s => (s - s₀) * g s * H s)
        (𝓝 s₀) (𝓝 ((s₀ - s₀) * g s₀ * H s₀)) :=
      (((continuousAt_id.sub continuousAt_const).mul hg_ana.continuousAt).mul hH_cont).tendsto
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hfinal := tendsto_nhds_unique (hLHS_lim.congr' h_cancel) hRHS_lim
  have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hmul0 : ((k + 1 : ℕ) : ℂ) * g s₀ = 0 := by linear_combination -hfinal
  rcases mul_eq_zero.mp hmul0 with hk0 | hg0
  · exact hk_ne hk0
  · exact hg_ne hg0

/-- Deduced Riemann Hypothesis from the Chebyshev `ψ` remainder bound `PsiBound`. -/
theorem riemannHypothesis_of_psiBound (hψ : PsiBound) : RiemannHypothesis := by
  intro s hs_zero hnot_triv hne1
  rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
  · by_cases hs0 : s = 0
    · rw [hs0, riemannZeta_zero] at hs_zero
      norm_num at hs_zero
    · let w : ℂ := 1 - s
      have hw_re : (1 / 2 : ℝ) < w.re := by simp [w]; linarith
      have hw_ne1 : w ≠ 1 := by intro h; apply hs0; linear_combination -h
      have hw_nat : ∀ n : ℕ, w ≠ -(n : ℂ) := by
        intro n h
        have hre := congrArg Complex.re h
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hs_eq : s = 1 - w := by simp [w]
      rw [hs_eq, riemannZeta_one_sub hw_nat hw_ne1] at hs_zero
      have h2π : 2 * (Real.pi : ℂ) ≠ 0 := by
        exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hcpow_ne : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h2π)
      have hgamma_ne : Complex.Gamma w ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by linarith)
      have hzeta_ne : riemannZeta w ≠ 0 :=
        riemannZeta_ne_zero_of_half_lt_re hψ hw_re hw_ne1
      have hcos0 : Complex.cos ((Real.pi : ℂ) * w / 2) = 0 := by
        by_contra hcos_ne
        have hmul_ne : 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
            Complex.cos ((Real.pi : ℂ) * w / 2) * riemannZeta w ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hcpow_ne) hgamma_ne)
            hcos_ne) hzeta_ne
        exact hmul_ne hs_zero
      rw [Complex.cos_eq_zero_iff] at hcos0
      rcases hcos0 with ⟨k, hk⟩
      have hπ_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hw_eq : w = 2 * (k : ℂ) + 1 := by
        have h1 : (Real.pi : ℂ) * w = (2 * (k : ℂ) + 1) * (Real.pi : ℂ) := by
          linear_combination 2 * hk
        exact mul_left_cancel₀ hπ_ne (by linear_combination h1)
      have hk_re : (1 / 2 : ℝ) < 2 * (k : ℝ) + 1 := by
        have hre := congrArg Complex.re hw_eq
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.intCast_re, Complex.intCast_im, Complex.one_re, mul_zero, sub_zero] at hre
        linarith
      have hk_pos : 0 < k := by
        by_contra hle
        have hle' : k ≤ 0 := not_lt.1 hle
        have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast hle'
        rcases eq_or_lt_of_le hle' with rfl | hk_neg
        · apply hw_ne1
          simpa using hw_eq
        · have hk_le1 : k ≤ -1 := by omega
          have hk_le1r : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le1
          linarith
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 :=
        ⟨(k - 1).toNat, by omega⟩
      exact False.elim (hnot_triv ⟨n, by rw [hs_eq, hw_eq, hn]; push_cast; ring⟩)
  · exact heq
  · exact False.elim (riemannZeta_ne_zero_of_half_lt_re hψ hgt hne1 hs_zero)

/-- Deduced Riemann Hypothesis from Helge von Koch's inequality `KochBound`. -/
theorem riemannHypothesis_of_kochBound (h : KochBound) : RiemannHypothesis :=
  riemannHypothesis_of_psiBound (psiBound_iff_kochBound.mpr h)

end VonKoch
