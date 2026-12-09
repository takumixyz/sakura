module

public import VonKoch.ContourBounds
public import VonKoch.RectResidue
public import VonKoch.SmoothedPerron
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open Real Complex MeasureTheory intervalIntegral Finset Filter
open scoped Topology

namespace VonKoch

/-!
### Smoothed Perron contour shift, residue theorem, and explicit formula for `ψ₁(y)`
-/

/-- The smoothed Perron integrand `(-ζ'(s) / ζ(s)) * y^(s + 1) / (s * (s + 1))`. -/
noncomputable def perronIntegrand (y : ℝ) (s : ℂ) : ℂ :=
  (-deriv riemannZeta s / riemannZeta s) * perronKernel y s

private lemma norm_inv_two_pi : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
  rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_inv_two_pi_I : ‖(1 / (2 * Real.pi * Complex.I))‖ = 1 / (2 * Real.pi) := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Explicit bound `‖-ζ'(0) / ζ(0)‖ ≤ 9 / 4` proved directly by differentiating the
    2-step Euler–Maclaurin formula for `(z - 1) * ζ(z)` at `z = 0`. -/
theorem norm_neg_logDeriv_zeta_zero_le :
    ‖-deriv riemannZeta 0 / riemannZeta 0‖ ≤ 9 / 4 := by
  have hev_left : zetaMulSubOne =ᶠ[𝓝 (0 : ℂ)] (fun w : ℂ => (w - 1) * riemannZeta w) := by
    filter_upwards [isOpen_ne.mem_nhds (zero_ne_one : (0 : ℂ) ≠ 1)] with w hw
    exact zetaMulSubOne_of_ne_one hw
  have hev_right : zetaMulSubOne =ᶠ[𝓝 (0 : ℂ)] emZetaMulSubOne := by
    have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (-1 : ℝ) < (0 : ℂ).re)] with w hw
    exact eulerMaclaurin_zetaMulSubOne hw
  have hd_left : HasDerivAt zetaMulSubOne (-1 / 2 - deriv riemannZeta 0) 0 := by
    have hd1 : HasDerivAt (fun w : ℂ => w - 1) 1 0 := (hasDerivAt_id 0).sub_const 1
    have hd2 : HasDerivAt riemannZeta (deriv riemannZeta 0) 0 :=
      (differentiableAt_riemannZeta zero_ne_one).hasDerivAt
    have hmul := hd1.fun_mul hd2
    refine (hmul.congr_of_eventuallyEq hev_left).congr_deriv ?_
    rw [riemannZeta_zero]
    ring
  have hd_right : HasDerivAt zetaMulSubOne (1 / 2 + emIntegral 0) 0 := by
    have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h_em_diff : DifferentiableAt ℂ emIntegral 0 :=
      differentiableOn_emIntegral.differentiableAt (hopen.mem_nhds (by simp : (-1 : ℝ) < (0 : ℂ).re))
    have h_poly : HasDerivAt (fun w : ℂ => (w - 1) * w * (w + 1)) (-1) 0 := by
      have h1 : HasDerivAt (fun w : ℂ => w - 1) 1 0 := (hasDerivAt_id 0).sub_const 1
      have h2 : HasDerivAt (fun w : ℂ => w) 1 0 := hasDerivAt_id 0
      have h3 : HasDerivAt (fun w : ℂ => w + 1) 1 0 := (hasDerivAt_id 0).add_const 1
      refine ((h1.fun_mul h2).fun_mul h3).congr_deriv ?_
      ring
    have h_prod : HasDerivAt (fun w : ℂ => (w - 1) * w * (w + 1) * emIntegral w) (-emIntegral 0) 0 := by
      refine (h_poly.fun_mul h_em_diff.hasDerivAt).congr_deriv ?_
      ring
    have h_head : HasDerivAt (fun w : ℂ => 1 + (1 / 2 : ℂ) * (w - 1)) (1 / 2 : ℂ) 0 := by
      have h1 : HasDerivAt (fun w : ℂ => w - 1) 1 0 := (hasDerivAt_id 0).sub_const 1
      refine ((h1.const_mul (1 / 2 : ℂ)).const_add 1).congr_deriv ?_
      ring
    have h_em : HasDerivAt emZetaMulSubOne (1 / 2 + emIntegral 0) 0 := by
      unfold emZetaMulSubOne
      refine (h_head.sub h_prod).congr_deriv ?_
      ring
    exact h_em.congr_of_eventuallyEq hev_right
  have hderiv_eq : -1 / 2 - deriv riemannZeta 0 = 1 / 2 + emIntegral 0 :=
    hd_left.unique hd_right
  have hneg_deriv : -deriv riemannZeta 0 = 1 + emIntegral 0 := by
    linear_combination hderiv_eq
  have hratio : -deriv riemannZeta 0 / riemannZeta 0 = -(2 : ℂ) * (1 + emIntegral 0) := by
    rw [hneg_deriv, riemannZeta_zero]
    ring
  have hem0 : ‖emIntegral 0‖ ≤ 1 / 8 :=
    (norm_emIntegral_le_of_re_ge (by norm_num : (0 : ℝ) < 1) (by simp)).trans_eq (by norm_num)
  rw [hratio, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  calc 2 * ‖1 + emIntegral 0‖
      ≤ 2 * (‖(1 : ℂ)‖ + ‖emIntegral 0‖) := by gcongr; exact norm_add_le _ _
    _ ≤ 2 * (1 + 1 / 8) := by rw [norm_one]; linarith
    _ = 9 / 4 := by norm_num

private lemma differentiable_perronKernel {y : ℝ} (hy : 0 < y) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    DifferentiableAt ℂ (perronKernel y) s := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hnum : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ (z + 1)) s :=
    (differentiableAt_id.add_const 1).const_cpow (Or.inl hyc)
  have hden : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add_const 1)
  exact hnum.div hden (mul_ne_zero hs0 hs1)

private lemma perronIntegrand_res_one {y : ℝ} (hy : 0 < y) :
    ∃ L : ℂ, Tendsto (fun s => perronIntegrand y s - ((y : ℂ) ^ 2 / 2) / (s - 1))
      (𝓝[≠] (1 : ℂ)) (𝓝 L) := by
  let f₁ : ℂ → ℂ := fun z =>
    (1 - (z - 1) * (deriv zetaMulSubOne z / zetaMulSubOne z)) * perronKernel y z
  have h_ana_zeta : AnalyticAt ℂ zetaMulSubOne (1 : ℂ) :=
    analyticOnNhd_zetaMulSubOne (1 : ℂ) (Set.mem_univ _)
  have h_ana_deriv : AnalyticAt ℂ (deriv zetaMulSubOne) (1 : ℂ) := h_ana_zeta.deriv
  have hz1 : zetaMulSubOne (1 : ℂ) = 1 := by simp [zetaMulSubOne]
  have hz1_ne : zetaMulSubOne (1 : ℂ) ≠ 0 := by rw [hz1]; exact one_ne_zero
  have hf₁_diff : DifferentiableAt ℂ f₁ (1 : ℂ) := by
    have hq : DifferentiableAt ℂ (fun z => deriv zetaMulSubOne z / zetaMulSubOne z) (1 : ℂ) :=
      h_ana_deriv.differentiableAt.div h_ana_zeta.differentiableAt hz1_ne
    have hpre : DifferentiableAt ℂ (fun z => 1 - (z - 1) * (deriv zetaMulSubOne z / zetaMulSubOne z)) (1 : ℂ) :=
      (differentiableAt_const 1).sub ((differentiableAt_id.sub_const 1).mul hq)
    exact hpre.mul (differentiable_perronKernel hy one_ne_zero (by norm_num))
  have hf₁_val : f₁ (1 : ℂ) = (y : ℂ) ^ 2 / 2 := by
    simp only [f₁, sub_self, zero_mul, sub_zero, one_mul, perronKernel]
    norm_num
  have h_ev_ne : ∀ᶠ s in 𝓝[≠] (1 : ℂ), zetaMulSubOne s ≠ 0 :=
    ((h_ana_zeta.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hz1_ne).filter_mono
      nhdsWithin_le_nhds
  have h_ev_eq : ∀ᶠ s in 𝓝[≠] (1 : ℂ), perronIntegrand y s = f₁ s / (s - 1) := by
    filter_upwards [self_mem_nhdsWithin, h_ev_ne] with s hs1 hzs
    have hs1_ne : s ≠ 1 := hs1
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1_ne
    have hzeta_mul : zetaMulSubOne s = (s - 1) * riemannZeta s := by
      simp [zetaMulSubOne, hs1_ne]
    have hzeta_ne : riemannZeta s ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hzeta_mul
      exact hzs hzeta_mul
    have h_ev_nhd : zetaMulSubOne =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
      have hopen : IsOpen ({(1 : ℂ)}ᶜ) := isOpen_compl_singleton
      filter_upwards [hopen.mem_nhds hs1_ne] with w hw
      have hw_ne : w ≠ 1 := hw
      simp [zetaMulSubOne, hw_ne]
    have hderiv_eq : deriv zetaMulSubOne s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
      rw [h_ev_nhd.deriv_eq]
      have hd1 : HasDerivAt (fun w : ℂ => w - 1) 1 s := (hasDerivAt_id s).sub_const 1
      have hd2 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
        (differentiableAt_riemannZeta hs1_ne).hasDerivAt
      have hmul := hd1.mul hd2
      rw [show (fun w : ℂ => (w - 1) * riemannZeta w) = (fun w => w - 1) * riemannZeta from rfl]
      simpa [one_mul] using hmul.deriv
    have hlog : -deriv riemannZeta s / riemannZeta s =
        (1 - (s - 1) * (deriv zetaMulSubOne s / zetaMulSubOne s)) / (s - 1) := by
      rw [hderiv_eq, hzeta_mul]
      field_simp [hne, hzeta_ne]
      ring
    simp only [perronIntegrand, f₁, hlog]
    ring
  have ht := tendsto_sub_div_of_hasDerivAt hf₁_diff.hasDerivAt h_ev_eq
  rw [hf₁_val] at ht
  exact ⟨_, ht⟩

private lemma perronIntegrand_res_zero {y : ℝ} (hy : 0 < y) :
    ∃ L : ℂ, Tendsto (fun s => perronIntegrand y s - ((-deriv riemannZeta 0 / riemannZeta 0) * (y : ℂ)) / (s - 0))
      (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
  let f₀ : ℂ → ℂ := fun z => (-deriv riemannZeta z / riemannZeta z) * ((y : ℂ) ^ (z + 1) / (z + 1))
  have h0_ne1 : (0 : ℂ) ≠ 1 := zero_ne_one
  have hz0_ne : riemannZeta (0 : ℂ) ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have h_ana_zeta : AnalyticAt ℂ riemannZeta (0 : ℂ) := analyticOn_riemannZeta 0 (by simp [h0_ne1])
  have h_ana_deriv : AnalyticAt ℂ (deriv riemannZeta) (0 : ℂ) := h_ana_zeta.deriv
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hf₀_diff : DifferentiableAt ℂ f₀ (0 : ℂ) := by
    have hlog : DifferentiableAt ℂ (fun z => -deriv riemannZeta z / riemannZeta z) (0 : ℂ) :=
      h_ana_deriv.differentiableAt.neg.div h_ana_zeta.differentiableAt hz0_ne
    have hker0 : DifferentiableAt ℂ (fun z => (y : ℂ) ^ (z + 1) / (z + 1)) (0 : ℂ) :=
      ((differentiableAt_id.add_const 1).const_cpow (Or.inl hyc)).div
        (differentiableAt_id.add_const 1) (by norm_num)
    exact hlog.mul hker0
  have hf₀_val : f₀ (0 : ℂ) = (-deriv riemannZeta 0 / riemannZeta 0) * (y : ℂ) := by
    simp [f₀]
  have h_ev_eq : ∀ᶠ s in 𝓝[≠] (0 : ℂ), perronIntegrand y s = f₀ s / (s - 0) := by
    have h_ne_neg1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ (-1 : ℂ) :=
      (((continuousAt_id : ContinuousAt id (0 : ℂ)).ne_iff_eventually_ne continuousAt_const).mp
        (by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h_ne_neg1] with s hs0 hs_neg1
    have hs0' : s ≠ 0 := hs0
    have hs_add1 : s + 1 ≠ 0 := fun h => hs_neg1 (eq_neg_of_add_eq_zero_left h)
    simp only [perronIntegrand, perronKernel, f₀, sub_zero]
    field_simp [hs0', hs_add1]
  have ht := tendsto_sub_div_of_hasDerivAt hf₀_diff.hasDerivAt h_ev_eq
  rw [hf₀_val] at ht
  exact ⟨_, ht⟩

private lemma perronIntegrand_res_nontrivial_zero {y : ℝ} (hy : 0 < y) {T : ℝ}
    {ρ : ℂ} (hρ : ρ ∈ zetaNontrivialZerosUpTo T) :
    ∃ L : ℂ, Tendsto
      (fun s => perronIntegrand y s -
        (-(zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) / (s - ρ))
      (𝓝[≠] ρ) (𝓝 L) := by
  rcases zetaNontrivialZerosUpTo_spec hρ with ⟨_, _, hne1, hre_pos, _, _, _⟩
  have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hre_pos; simp at hre_pos
  have hρ1 : ρ + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have h_ana_zeta : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simp [hne1])
  have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    rw [← analyticOrderAt_zetaMulSubOne_eq_riemannZeta hne1]
    exact analyticOrderAt_zetaMulSubOne_ne_top ρ
  obtain ⟨g, hg_ana, hg_ne, hfg⟩ := h_ana_zeta.analyticOrderAt_ne_top.mp hne_top
  let m : ℕ := zetaZeroMult ρ
  have hm_pos : 1 ≤ m := zetaZeroMult_pos_of_mem hρ
  let f_ρ : ℂ → ℂ := fun z => (-(m : ℂ) - (z - ρ) * (deriv g z / g z)) * perronKernel y z
  have hf_diff : DifferentiableAt ℂ f_ρ ρ := by
    have hq : DifferentiableAt ℂ (fun z => deriv g z / g z) ρ :=
      hg_ana.deriv.differentiableAt.div hg_ana.differentiableAt hg_ne
    have hpre : DifferentiableAt ℂ (fun z => -(m : ℂ) - (z - ρ) * (deriv g z / g z)) ρ :=
      (differentiableAt_const _).sub ((differentiableAt_id.sub_const ρ).mul hq)
    exact hpre.mul (differentiable_perronKernel hy hρ0 hρ1)
  have hf_val : f_ρ ρ = -(zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)) := by
    simp only [f_ρ, sub_self, zero_mul, sub_zero, perronKernel, m]
    ring
  have h_ev_g_ne : ∀ᶠ s in 𝓝[≠] ρ, g s ≠ 0 :=
    ((hg_ana.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hg_ne).filter_mono
      nhdsWithin_le_nhds
  have h_ev_g_diff : ∀ᶠ s in 𝓝[≠] ρ, DifferentiableAt ℂ g s :=
    (Complex.analyticAt_iff_eventually_differentiableAt.1 hg_ana).filter_mono nhdsWithin_le_nhds
  have h_ev_fg : ∀ᶠ s in 𝓝[≠] ρ, riemannZeta =ᶠ[𝓝 s] fun w => (w - ρ) ^ m * g w := by
    have hfg' : ∀ᶠ s in 𝓝 ρ, riemannZeta s = (s - ρ) ^ m * g s := by
      filter_upwards [hfg] with s hs
      simpa [smul_eq_mul, m, zetaZeroMult] using hs
    exact (eventually_eventually_nhds.2 hfg').filter_mono nhdsWithin_le_nhds
  have h_ev_eq : ∀ᶠ s in 𝓝[≠] ρ, perronIntegrand y s = f_ρ s / (s - ρ) := by
    filter_upwards [self_mem_nhdsWithin, h_ev_g_ne, h_ev_g_diff, h_ev_fg] with s hsρ hgs hgd h_loc
    have hne : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
    have hzs : riemannZeta s = (s - ρ) ^ m * g s := h_loc.self_of_nhds
    have hzs_ne : riemannZeta s ≠ 0 := by
      rw [hzs]
      exact mul_ne_zero (pow_ne_zero m hne) hgs
    have hderiv_eq : deriv riemannZeta s =
        (m : ℂ) * (s - ρ) ^ (m - 1) * g s + (s - ρ) ^ m * deriv g s := by
      rw [h_loc.deriv_eq]
      have hd1 : HasDerivAt (fun w : ℂ => (w - ρ) ^ m) ((m : ℂ) * (s - ρ) ^ (m - 1)) s := by
        change HasDerivAt ((fun w : ℂ => w - ρ) ^ m) _ s
        simpa using (((hasDerivAt_id s).sub_const ρ).pow m)
      have hd2 : HasDerivAt g (deriv g s) s := hgd.hasDerivAt
      exact (hd1.mul hd2).deriv
    have hpow_split : (s - ρ) ^ m = (s - ρ) * (s - ρ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
    have hlog : -deriv riemannZeta s / riemannZeta s =
        (-(m : ℂ) - (s - ρ) * (deriv g s / g s)) / (s - ρ) := by
      rw [hderiv_eq, hzs, hpow_split]
      have hpow1_ne : (s - ρ) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hne
      field_simp [hne, hgs, hpow1_ne]
      ring
    simp only [perronIntegrand, f_ρ, hlog]
    ring
  have ht := tendsto_sub_div_of_hasDerivAt hf_diff.hasDerivAt h_ev_eq
  rw [hf_val] at ht
  exact ⟨_, ht⟩

private lemma exists_good_height_extension {k : ℕ} {T : ℝ}
    (hT : T ∈ Set.Icc (k : ℝ) (k + 1)) :
    ∃ T' : ℝ, T < T' ∧ T' ≤ (k : ℝ) + 2 ∧
      ∀ ρ ∈ zetaNontrivialZerosUpTo ((k : ℝ) + 2), |ρ.im| < T' → |ρ.im| ≤ T := by
  let S_above := (zetaNontrivialZerosUpTo ((k : ℝ) + 2)).filter (fun ρ => T < |ρ.im|)
  by_cases h_ne : S_above.Nonempty
  · obtain ⟨ρ₀, hρ₀, hmin⟩ := S_above.exists_min_image (fun ρ => |ρ.im|) h_ne
    have hT_lt : T < |ρ₀.im| := (Finset.mem_filter.1 hρ₀).2
    let T' := min ((k : ℝ) + 2) ((T + |ρ₀.im|) / 2)
    refine ⟨T', lt_min (by linarith [hT.2]) (by linarith), min_le_left _ _, fun ρ hρ hlt => ?_⟩
    by_contra hnot
    have hgt : T < |ρ.im| := lt_of_not_ge hnot
    have hmem : ρ ∈ S_above := Finset.mem_filter.2 ⟨hρ, hgt⟩
    have hle_min : |ρ₀.im| ≤ |ρ.im| := hmin ρ hmem
    have hle_T' : T' ≤ (T + |ρ₀.im|) / 2 := min_le_right _ _
    linarith
  · refine ⟨(k : ℝ) + 2, by linarith [hT.2], le_rfl, fun ρ hρ _ => ?_⟩
    by_contra hnot
    have hgt : T < |ρ.im| := lt_of_not_ge hnot
    exact h_ne ⟨ρ, Finset.mem_filter.2 ⟨hρ, hgt⟩⟩

private lemma rectIntegral_perronIntegrand {y : ℝ} (hy : 2 ≤ y) {k : ℕ} (hk : 2 ≤ k) {T : ℝ}
    (hT : T ∈ Set.Icc (k : ℝ) (k + 1))
    (h_avoid : ∀ ρ ∈ zetaNontrivialZerosUpTo ((k : ℝ) + 2), |ρ.im| ≠ T) :
    (1 / (2 * Real.pi * Complex.I)) * rectIntegral (perronIntegrand y) (-(1 / 4 : ℝ)) 2 (-T) T =
      (y : ℂ) ^ 2 / 2 + (-deriv riemannZeta 0 / riemannZeta 0) * (y : ℂ) -
        ∑ ρ ∈ zetaNontrivialZerosUpTo T,
          (zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)) := by
  have hy_pos : 0 < y := by linarith
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hT_ge2 : 2 ≤ T := le_trans hk_ge2 hT.1
  have hT_pos : 0 < T := by linarith
  obtain ⟨T', hT_lt, hT'_le, h_clear⟩ := exists_good_height_extension hT
  let U : Set ℂ := Set.Ioo (-(1 / 2 : ℝ)) 3 ×ℂ Set.Ioo (-T') T'
  let P : Finset ℂ := insert (1 : ℂ) (insert (0 : ℂ) (zetaNontrivialZerosUpTo T))
  let res : ℂ → ℂ := fun p =>
    if p = 1 then (y : ℂ) ^ 2 / 2
    else if p = 0 then (-deriv riemannZeta 0 / riemannZeta 0) * (y : ℂ)
    else -(zetaZeroMult p : ℂ) * (y : ℂ) ^ (p + 1) / (p * (p + 1))
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hrect_sub : Set.Icc (-(1 / 4 : ℝ)) 2 ×ℂ Set.Icc (-T) T ⊆ U := by
    intro s hs
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  have hP_sub : ∀ p ∈ P, p ∈ Set.Ioo (-(1 / 4 : ℝ)) 2 ×ℂ Set.Ioo (-T) T := by
    intro p hp
    simp only [P, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp_z
    · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    · rcases zetaNontrivialZerosUpTo_spec hp_z with ⟨_, _, _, hre0, hre1, _, him⟩
      have hp_mem_k2 : p ∈ zetaNontrivialZerosUpTo ((k : ℝ) + 2) := by
        rw [zetaNontrivialZerosUpTo_eq_filter (by linarith [hT.2] : T ≤ (k : ℝ) + 2)] at hp_z
        exact (Finset.mem_filter.1 hp_z).1
      have him_ne : |p.im| ≠ T := h_avoid p hp_mem_k2
      have him_lt : |p.im| < T := lt_of_le_of_ne him him_ne
      exact ⟨⟨by linarith, by linarith⟩, abs_lt.1 him_lt⟩
  have hG_diff : DifferentiableOn ℂ (perronIntegrand y) (U \ (P : Set ℂ)) := by
    intro s hs
    rcases hs with ⟨hsU, hsP⟩
    have hs1 : s ≠ 1 := fun h => hsP (by simp [P, h])
    have hs0 : s ≠ 0 := fun h => hsP (by simp [P, h])
    have hs_re : -(1 / 2 : ℝ) < s.re := hsU.1.1
    have hs_add1 : s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    have hzeta_ne : riemannZeta s ≠ 0 := by
      intro hz0
      have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩
        have hre := congrArg Complex.re hn
        simp at hre
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have him_lt_T' : |s.im| < T' := abs_lt.2 hsU.2
      have hs_k2 : s ∈ zetaNontrivialZerosUpTo ((k : ℝ) + 2) :=
        mem_zetaNontrivialZerosUpTo_iff.2 ⟨hz0, hnt, le_trans him_lt_T'.le hT'_le⟩
      have him_le_T : |s.im| ≤ T := h_clear s hs_k2 him_lt_T'
      have hs_T : s ∈ zetaNontrivialZerosUpTo T :=
        mem_zetaNontrivialZerosUpTo_iff.2 ⟨hz0, hnt, him_le_T⟩
      exact hsP (by simp [P, hs_T])
    have h_ana : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simp [hs1])
    have hlog_diff : DifferentiableAt ℂ (fun z => -deriv riemannZeta z / riemannZeta z) s :=
      h_ana.deriv.differentiableAt.neg.div h_ana.differentiableAt hzeta_ne
    exact (hlog_diff.mul (differentiable_perronKernel hy_pos hs0 hs_add1)).differentiableWithinAt
  have hres : ∀ p ∈ P, ∃ L : ℂ, Tendsto (fun s => perronIntegrand y s - res p / (s - p)) (𝓝[≠] p) (𝓝 L) := by
    intro p hp
    simp only [P, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp_z
    · simpa [res] using perronIntegrand_res_one hy_pos
    · simpa [res] using perronIntegrand_res_zero hy_pos
    · rcases zetaNontrivialZerosUpTo_spec hp_z with ⟨_, _, hne1, hre_pos, _, _, _⟩
      have hp0 : p ≠ 0 := fun h => by rw [h] at hre_pos; simp at hre_pos
      simpa [res, hne1, hp0] using perronIntegrand_res_nontrivial_zero hy_pos hp_z
  have hrect := rectIntegral_eq_two_pi_I_mul_sum_res (by norm_num : -(1 / 4 : ℝ) < 2)
    (by linarith : -T < T) hU_open hrect_sub P hP_sub (perronIntegrand y) res hG_diff hres
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hrect, ← mul_assoc, one_div_mul_cancel h2piI, one_mul]
  have h0_not_mem : (0 : ℂ) ∉ zetaNontrivialZerosUpTo T := by
    intro h0
    have hre := (zetaNontrivialZerosUpTo_spec h0).2.2.2.1
    simp at hre
  have h1_not_mem : (1 : ℂ) ∉ insert (0 : ℂ) (zetaNontrivialZerosUpTo T) := by
    simp only [Finset.mem_insert, one_ne_zero, false_or]
    intro h1
    exact (zetaNontrivialZerosUpTo_spec h1).2.2.1 rfl
  have hsum_P : ∑ p ∈ P, res p =
      (y : ℂ) ^ 2 / 2 + (-deriv riemannZeta 0 / riemannZeta 0) * (y : ℂ) -
        ∑ ρ ∈ zetaNontrivialZerosUpTo T,
          (zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)) := by
    dsimp [P]
    rw [Finset.sum_insert h1_not_mem, Finset.sum_insert h0_not_mem]
    have hres1 : res 1 = (y : ℂ) ^ 2 / 2 := by simp [res]
    have hres0 : res 0 = (-deriv riemannZeta 0 / riemannZeta 0) * (y : ℂ) := by simp [res]
    have hres_z : ∑ ρ ∈ zetaNontrivialZerosUpTo T, res ρ =
        -∑ ρ ∈ zetaNontrivialZerosUpTo T,
          (zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun ρ hρ => ?_)
      rcases zetaNontrivialZerosUpTo_spec hρ with ⟨_, _, hne1, hre_pos, _, _, _⟩
      have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hre_pos; simp at hre_pos
      simp [res, hne1, hρ0]
      ring
    rw [hres1, hres0, hres_z]
    ring
  exact hsum_P

/-- Explicit uniform bound `‖-ζ'(2 + i t) / ζ(2 + i t)‖ ≤ 4` along the line `Re(s) = 2`,
    proved via `Λ(n) ≤ log n ≤ 2 √n` and the telescoping bound `2/(m+1)^(3/2) ≤ 4/√m - 4/√(m+1)`. -/
theorem norm_logDeriv_two_le_four (t : ℝ) :
    ‖-deriv riemannZeta (2 + Complex.I * t) / riemannZeta (2 + Complex.I * t)‖ ≤ 4 := by
  have hsum : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp : (1 : ℝ) < (2 : ℂ).re)).norm
  have hre2 : (1 : ℝ) < ((2 : ℂ) + Complex.I * t).re := by simp
  have heq := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre2
  have hs_t : Summable (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 + Complex.I * t)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre2
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 + Complex.I * t) n‖ ≤
        ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp
  have htsum_le_four :
      ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ ≤ 4 := by
    have hpart : ∀ N : ℕ,
        ∑ n ∈ Finset.range N,
          ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ ≤ 4 := by
      intro N
      have hterm_tele : ∀ n : ℕ,
          ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ ≤
            if n ≤ 1 then 0 else 4 / Real.sqrt ((n : ℝ) - 1) - 4 / Real.sqrt (n : ℝ) := by
        intro n
        by_cases hn1 : n ≤ 1
        · interval_cases n
          · simp
          · simp [LSeries.term_of_ne_zero, ArithmeticFunction.vonMangoldt_apply_one]
        · simp only [hn1, ↓reduceIte]
          have hn2 : 2 ≤ n := by omega
          have hn0 : n ≠ 0 := by omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            linarith
          let a : ℝ := Real.sqrt ((n : ℝ) - 1)
          let b : ℝ := Real.sqrt (n : ℝ)
          have ha_pos : 0 < a := Real.sqrt_pos.mpr hm_pos
          have hb_pos : 0 < b := Real.sqrt_pos.mpr hn_pos
          have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
          have ha2 : a ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hm_pos.le
          have hb2 : b ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          have hba1 : (b - a) * (b + a) = 1 := by
            have : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
            rw [this, ha2, hb2]
            ring
          have hlog_le : Real.log (n : ℝ) ≤ 2 * b := by
            have h1 := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
            rw [← Real.sqrt_eq_rpow] at h1
            linarith
          have hvm_le : ArithmeticFunction.vonMangoldt n ≤ 2 * b :=
            le_trans ArithmeticFunction.vonMangoldt_le_log hlog_le
          have hterm_eq :
              ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ =
                ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ 2) := by
            rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
            simp
          have hstep1 : ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ 2) ≤ 2 / (b ^ 3) := by
            have hn2_eq : (n : ℝ) ^ 2 = b * b ^ 3 := by
              rw [show b * b ^ 3 = (b ^ 2) ^ 2 by ring, hb2]
            calc ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ 2)
                ≤ (2 * b) / ((n : ℝ) ^ 2) := div_le_div_of_nonneg_right hvm_le (by positivity)
              _ = (2 * b) / (b * b ^ 3) := by rw [hn2_eq]
              _ = 2 / b ^ 3 := by field_simp [hb_pos.ne']
          have hstep2 : 2 / b ^ 3 ≤ 4 / a - 4 / b := by
            have hba_pos : 0 < b + a := by linarith
            have hab2 : a * b ≤ b ^ 2 := by
              rw [sq]; exact mul_le_mul_of_nonneg_right hab hb_pos.le
            have ha2_le : a ^ 2 ≤ b ^ 2 := by linarith [ha2, hb2]
            have hmul_ineq : 2 * a * (b + a) ≤ 4 * b ^ 2 * (b - a) * (b + a) := by
              have hrhs : 4 * b ^ 2 * (b - a) * (b + a) = 4 * b ^ 2 := by
                rw [mul_assoc (4 * b ^ 2), hba1, mul_one]
              linarith [hrhs, show 2 * a * (b + a) = 2 * (a * b) + 2 * a ^ 2 by ring]
            have hcross : 2 * a ≤ 4 * b ^ 2 * (b - a) :=
              le_of_mul_le_mul_right hmul_ineq hba_pos
            have hdiff_eq : 4 / a - 4 / b = 4 * (b - a) / (a * b) := by
              field_simp [ha_pos.ne', hb_pos.ne']
            rw [hdiff_eq, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [show 2 * (a * b) = (2 * a) * b by ring,
              show 4 * (b - a) * b ^ 3 = (4 * b ^ 2 * (b - a)) * b by ring,
              mul_le_mul_of_nonneg_right hcross hb_pos.le]
          rw [hterm_eq]
          exact le_trans hstep1 hstep2
      rcases le_or_gt N 2 with hN2 | hN2
      · have hzero : ∀ n ∈ Finset.range N,
            ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ = 0 := by
          intro n hn
          have hn1 : n ≤ 1 := by
            have := Finset.mem_range.1 hn
            omega
          interval_cases n
          · simp
          · simp [LSeries.term_of_ne_zero, ArithmeticFunction.vonMangoldt_apply_one]
        rw [Finset.sum_eq_zero hzero]
        norm_num
      · let M : ℕ := N - 2
        have hN_eq : N = M + 2 := by omega
        calc ∑ n ∈ Finset.range N,
              ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖
            ≤ ∑ n ∈ Finset.range N,
                (if n ≤ 1 then (0 : ℝ) else 4 / Real.sqrt ((n : ℝ) - 1) - 4 / Real.sqrt (n : ℝ)) :=
              Finset.sum_le_sum (fun n _ => hterm_tele n)
          _ = ∑ k ∈ Finset.range M,
                (4 / Real.sqrt ((k : ℝ) + 1) - 4 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) := by
              rw [hN_eq, show M + 2 = 2 + M by omega, Finset.sum_range_add]
              have h01 : ∑ i ∈ Finset.range 2,
                  (if i ≤ 1 then (0 : ℝ) else 4 / Real.sqrt ((i : ℝ) - 1) - 4 / Real.sqrt (i : ℝ)) = 0 := by
                simp [Finset.sum_range_succ]
              rw [h01, zero_add]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              have hnot : ¬ (2 + k ≤ 1) := by omega
              simp only [hnot, ↓reduceIte]
              have hA : ((2 + k : ℕ) : ℝ) - 1 = (k : ℝ) + 1 := by push_cast; ring
              have hB : ((2 + k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
              rw [hA, hB]
          _ = 4 / Real.sqrt ((0 : ℝ) + 1) - 4 / Real.sqrt ((M : ℝ) + 1) := by
              simpa using Finset.sum_range_sub' (fun k : ℕ => 4 / Real.sqrt ((k : ℝ) + 1)) M
          _ ≤ 4 := by
              have hsqrt1 : Real.sqrt ((0 : ℝ) + 1) = 1 := by simp
              have hnn : 0 ≤ 4 / Real.sqrt ((M : ℝ) + 1) := by positivity
              rw [hsqrt1, div_one]
              linarith
    exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart)
  rw [← heq, LSeries]
  calc ‖∑' n : ℕ, LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 + Complex.I * t) n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 + Complex.I * t) n‖ :=
        norm_tsum_le_tsum_norm hs_t.norm
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ :=
        Summable.tsum_le_tsum hterm_le hs_t.norm hsum
    _ ≤ 4 := htsum_le_four

private lemma continuous_perronIntegrand_vert {y : ℝ} (hy : 0 < y) {σ : ℝ}
    (hσ1 : σ ≠ 1) (hσ0 : σ ≠ 0) (hσ_add1 : σ + 1 ≠ 0)
    (hzeta : ∀ t : ℝ, riemannZeta ((σ : ℂ) + Complex.I * t) ≠ 0) :
    Continuous (fun t : ℝ => perronIntegrand y ((σ : ℂ) + Complex.I * t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let s : ℂ := (σ : ℂ) + Complex.I * t
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h
    simp [s] at this
    exact hσ1 this
  have hs0 : s ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [s] at this
    exact hσ0 this
  have hs_add1 : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [s] at this
    exact hσ_add1 this
  have h_ana : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simp [hs1])
  have h_diff : DifferentiableAt ℂ (perronIntegrand y) s := by
    have hlog : DifferentiableAt ℂ (fun z => -deriv riemannZeta z / riemannZeta z) s :=
      h_ana.deriv.differentiableAt.neg.div h_ana.differentiableAt (hzeta t)
    exact hlog.mul (differentiable_perronKernel hy hs0 hs_add1)
  have h_line : Continuous (fun u : ℝ => (σ : ℂ) + Complex.I * u) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  exact h_diff.continuousAt.comp_of_eq h_line.continuousAt rfl

private lemma norm_perronKernel_le {y : ℝ} (hy : 0 < y) (σ t : ℝ) :
    ‖perronKernel y ((σ : ℂ) + Complex.I * t)‖ ≤
      y ^ (σ + 1) / (‖(σ : ℂ) + Complex.I * t‖ * ‖((σ + 1 : ℝ) : ℂ) + Complex.I * t‖) := by
  unfold perronKernel
  have hnum : ‖(y : ℂ) ^ ((σ : ℂ) + Complex.I * t + 1)‖ = y ^ (σ + 1) := by
    simpa [Real.norm_eq_abs, abs_of_pos hy] using
      Complex.norm_cpow_eq_rpow_re_of_pos hy ((σ : ℂ) + Complex.I * t + 1)
  have hadd1 : (σ : ℂ) + Complex.I * t + 1 = ((σ + 1 : ℝ) : ℂ) + Complex.I * t := by
    push_cast; ring
  rw [norm_div, norm_mul, hnum, hadd1]

private lemma norm_ofReal_add_I_mul_ge_im (σ t : ℝ) : |t| ≤ ‖(σ : ℂ) + Complex.I * t‖ := by
  have h := Complex.abs_im_le_norm ((σ : ℂ) + Complex.I * t)
  simpa using h

private lemma norm_ofReal_add_I_mul_sq (σ t : ℝ) :
    σ ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + Complex.I * t‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  linarith

private lemma integral_Ioi_inv_sq {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Ioi T, (t ^ 2)⁻¹ = T⁻¹ := by
  have heq : Set.EqOn (fun t : ℝ => (t ^ 2)⁻¹) (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi T) := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hT ht
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
  have hpow : T ^ (-2 + 1 : ℝ) = T⁻¹ := by
    rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hpow]
  ring

private lemma integrableOn_inv_sq_of_abs_ge {T : ℝ} (hT : 0 < T) {A : Set ℝ}
    (hAm : MeasurableSet A) (hA : ∀ t ∈ A, T ≤ |t|) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) A := by
  have hdom : IntegrableOn (fun t : ℝ => 2 * (T ^ 2 + t ^ 2)⁻¹) A :=
    ((integrable_inv_sq_add hT).const_mul 2).integrableOn
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (t ^ 2)⁻¹) (volume.restrict A) :=
    (measurable_id.pow_const 2).inv.aestronglyMeasurable
  refine hdom.mono' hmeas (MeasureTheory.ae_restrict_of_forall_mem hAm (fun t ht => ?_))
  have ht_abs : T ≤ |t| := hA t ht
  have hT2 : T ^ 2 ≤ t ^ 2 := by
    calc T ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hT.le ht_abs 2
      _ = t ^ 2 := sq_abs t
  have ht_pos : 0 < t ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hT) hT2
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, sq, mul_zero] at ht_pos
    exact lt_irrefl 0 ht_pos
  have hle : (t ^ 2)⁻¹ ≤ 2 * (T ^ 2 + t ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (t ^ 2)⁻¹ * (T ^ 2 + t ^ 2)
        ≤ (t ^ 2)⁻¹ * (t ^ 2 + t ^ 2) := by gcongr
      _ = 2 := by field_simp [ht0]; ring
  rw [Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg t))]
  exact hle

private lemma integral_Iic_inv_sq {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Iic (-T), (t ^ 2)⁻¹ = T⁻¹ := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic (-T) = Set.Ici T := by
    ext t; simp
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (fun t : ℝ => (t ^ 2)⁻¹) (Set.Iic (-T))
  rw [hpre] at hmp
  rw [← hmp, MeasureTheory.integral_Ici_eq_integral_Ioi]
  simpa [neg_sq] using integral_Ioi_inv_sq hT

private lemma integrable_perronIntegrand_two {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => perronIntegrand y (2 + Complex.I * t)) := by
  have hcont := continuous_perronIntegrand_vert hy (σ := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t => riemannZeta_ne_zero_of_one_le_re (by simp))
  have hdom : Integrable (fun t : ℝ => (4 * y ^ 3) * (4 + t ^ 2)⁻¹) := by
    have h := (integrable_inv_sq_add (by norm_num : (0 : ℝ) < 2)).const_mul (4 * y ^ 3)
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => ?_))
  have h1 := norm_logDeriv_two_le_four t
  have h2 := norm_perronKernel_le hy 2 t
  have h_norm1 : 4 + t ^ 2 ≤ ‖(2 : ℂ) + Complex.I * t‖ ^ 2 := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using norm_ofReal_add_I_mul_sq 2 t
  have h_norm2 : 4 + t ^ 2 ≤ ‖(3 : ℂ) + Complex.I * t‖ ^ 2 := by
    have h := norm_ofReal_add_I_mul_sq 3 t
    have h9 : (4 : ℝ) + t ^ 2 ≤ 3 ^ 2 + t ^ 2 := by linarith
    simpa using le_trans h9 h
  have h_prod : 4 + t ^ 2 ≤ ‖(2 : ℂ) + Complex.I * t‖ * ‖(3 : ℂ) + Complex.I * t‖ := by
    have hsq : (4 + t ^ 2) ^ 2 ≤ (‖(2 : ℂ) + Complex.I * t‖ * ‖(3 : ℂ) + Complex.I * t‖) ^ 2 := by
      calc (4 + t ^ 2) ^ 2 = (4 + t ^ 2) * (4 + t ^ 2) := sq _
        _ ≤ ‖(2 : ℂ) + Complex.I * t‖ ^ 2 * ‖(3 : ℂ) + Complex.I * t‖ ^ 2 :=
          mul_le_mul h_norm1 h_norm2 (by positivity) (by positivity)
        _ = (‖(2 : ℂ) + Complex.I * t‖ * ‖(3 : ℂ) + Complex.I * t‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hker : ‖perronKernel y ((2 : ℂ) + Complex.I * t)‖ ≤ y ^ 3 * (4 + t ^ 2)⁻¹ := by
    have h3 : (2 : ℝ) + 1 = 3 := by norm_num
    rw [h3] at h2
    calc ‖perronKernel y ((2 : ℂ) + Complex.I * t)‖
        ≤ y ^ (3 : ℝ) / (‖(2 : ℂ) + Complex.I * t‖ * ‖(3 : ℂ) + Complex.I * t‖) := by
          simpa [show ((2 + 1 : ℝ) : ℂ) = (3 : ℂ) by norm_num] using h2
      _ ≤ y ^ (3 : ℝ) / (4 + t ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) h_prod
      _ = y ^ 3 * (4 + t ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, show y ^ (3 : ℝ) = y ^ 3 by norm_cast]
  calc ‖perronIntegrand y ((2 : ℂ) + Complex.I * t)‖
      = ‖-deriv riemannZeta (2 + Complex.I * t) / riemannZeta (2 + Complex.I * t)‖ *
          ‖perronKernel y ((2 : ℂ) + Complex.I * t)‖ := norm_mul _ _
    _ ≤ 4 * (y ^ 3 * (4 + t ^ 2)⁻¹) := mul_le_mul h1 hker (norm_nonneg _) (by positivity)
    _ = (4 * y ^ 3) * (4 + t ^ 2)⁻¹ := by ring

private lemma neg_quarter_integral_bound {T : ℝ} (hT : 2 ≤ T) :
    ∫ t in (-T)..T, Real.log (|t| + 10) / (1 / 16 + t ^ 2) ≤
      32 * Real.log 11 + 8 * Real.sqrt 11 := by
  have hcont : ContinuousOn (fun t : ℝ => Real.log (|t| + 10) / (1 / 16 + t ^ 2)) (Set.uIcc (-T) T) := by
    refine ContinuousOn.div ?_ (continuousOn_const.add (continuousOn_id.pow 2)) (fun t _ => by positivity)
    refine Real.continuousOn_log.comp (continuous_abs.continuousOn.add continuousOn_const) (fun t _ => ?_)
    exact ne_of_gt (by linarith [abs_nonneg t])
  have hint : IntervalIntegrable (fun t : ℝ => Real.log (|t| + 10) / (1 / 16 + t ^ 2)) volume (-T) T :=
    hcont.intervalIntegrable
  have h1 : IntervalIntegrable (fun t : ℝ => Real.log (|t| + 10) / (1 / 16 + t ^ 2)) volume (-T) (-1) :=
    hint.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩))
      (Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)))
  have h2 : IntervalIntegrable (fun t : ℝ => Real.log (|t| + 10) / (1 / 16 + t ^ 2)) volume (-1) 1 :=
    hint.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩))
      (Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)))
  have h3 : IntervalIntegrable (fun t : ℝ => Real.log (|t| + 10) / (1 / 16 + t ^ 2)) volume 1 T :=
    hint.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩))
      (Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)))
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
  rw [← hsplit2, ← hsplit1]
  have hmid : ∫ t in (-1 : ℝ)..1, Real.log (|t| + 10) / (1 / 16 + t ^ 2) ≤ 32 * Real.log 11 := by
    have hbd : ∀ t ∈ Set.uIoc (-1 : ℝ) 1, ‖Real.log (|t| + 10) / (1 / 16 + t ^ 2)‖ ≤ 16 * Real.log 11 := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num)] at ht
      have habs : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2⟩
      have hlog_nonneg : 0 ≤ Real.log (|t| + 10) := Real.log_nonneg (by linarith [abs_nonneg t])
      have hden_ge : (1 / 16 : ℝ) ≤ 1 / 16 + t ^ 2 := by linarith [sq_nonneg t]
      rw [Real.norm_of_nonneg (div_nonneg hlog_nonneg (by positivity))]
      calc Real.log (|t| + 10) / (1 / 16 + t ^ 2)
          ≤ Real.log 11 / (1 / 16) := by
            gcongr
            linarith
        _ = 16 * Real.log 11 := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hle : ∫ t in (-1 : ℝ)..1, Real.log (|t| + 10) / (1 / 16 + t ^ 2) ≤
        ‖∫ t in (-1 : ℝ)..1, Real.log (|t| + 10) / (1 / 16 + t ^ 2)‖ := le_abs_self _
    linarith [hnorm, show |(1 : ℝ) - (-1)| = 2 by norm_num]
  have hright : ∫ t in (1 : ℝ)..T, Real.log (|t| + 10) / (1 / 16 + t ^ 2) ≤ 4 * Real.sqrt 11 := by
    have h_rhs_int : IntervalIntegrable (fun t : ℝ => 2 * Real.sqrt 11 * t ^ (-3 / 2 : ℝ)) volume 1 T := by
      have hcont_r : ContinuousOn (fun t : ℝ => 2 * Real.sqrt 11 * t ^ (-3 / 2 : ℝ)) (Set.uIcc 1 T) := by
        rw [Set.uIcc_of_le (by linarith)]
        refine ContinuousOn.const_mul ?_ (2 * Real.sqrt 11)
        exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (by linarith [ht.1]))
      exact hcont_r.intervalIntegrable
    have h_mono : ∫ t in (1 : ℝ)..T, Real.log (|t| + 10) / (1 / 16 + t ^ 2) ≤
        ∫ t in (1 : ℝ)..T, 2 * Real.sqrt 11 * t ^ (-3 / 2 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by linarith) h3 h_rhs_int (fun t ht => ?_)
      have ht1 : 1 ≤ t := ht.1
      have ht_pos : 0 < t := by linarith
      have hlog_le : Real.log (|t| + 10) ≤ 2 * Real.sqrt 11 * Real.sqrt t := by
        rw [abs_of_pos ht_pos]
        have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ t + 10) (by norm_num : (0 : ℝ) < 1 / 2)
        rw [← Real.sqrt_eq_rpow] at h1
        have ht10 : t + 10 ≤ 11 * t := by linarith
        calc Real.log (t + 10) ≤ 2 * Real.sqrt (t + 10) := by linarith
          _ ≤ 2 * Real.sqrt (11 * t) := by gcongr
          _ = 2 * Real.sqrt 11 * Real.sqrt t := by rw [Real.sqrt_mul (by norm_num)]; ring
      have hden : t ^ 2 ≤ 1 / 16 + t ^ 2 := by linarith
      have hpow_eq : Real.sqrt t / t ^ 2 = t ^ (-3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show t ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub ht_pos]
        norm_num
      calc Real.log (|t| + 10) / (1 / 16 + t ^ 2)
          ≤ (2 * Real.sqrt 11 * Real.sqrt t) / t ^ 2 :=
            div_le_div₀ (by positivity) hlog_le (by positivity) hden
        _ = 2 * Real.sqrt 11 * (Real.sqrt t / t ^ 2) := by ring
        _ = 2 * Real.sqrt 11 * t ^ (-3 / 2 : ℝ) := by rw [hpow_eq]
    have h_val : ∫ t in (1 : ℝ)..T, 2 * Real.sqrt 11 * t ^ (-3 / 2 : ℝ) ≤ 4 * Real.sqrt 11 := by
      rw [intervalIntegral.integral_const_mul]
      let F : ℝ → ℝ := fun t => -2 * t ^ (-1 / 2 : ℝ)
      have hF : ∀ t ∈ Set.uIcc (1 : ℝ) T, HasDerivAt F (t ^ (-3 / 2 : ℝ)) t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hd := (Real.hasDerivAt_rpow_const (Or.inl ht0 : t ≠ 0 ∨ (-1 / 2 : ℝ) ≥ 1)).const_mul (-2 : ℝ)
        refine hd.congr_deriv ?_
        norm_num
        ring
      have hcont_p : ContinuousOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Set.uIcc 1 T) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (by linarith [ht.1]))
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont_p.intervalIntegrable
      have hT_nonneg : 0 ≤ T ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
      have h1_val : (1 : ℝ) ^ (-1 / 2 : ℝ) = 1 := Real.one_rpow _
      have hint_le2 : ∫ t in (1 : ℝ)..T, t ^ (-3 / 2 : ℝ) ≤ 2 := by
        simp only [F, h1_val] at hFTC
        linarith
      calc 2 * Real.sqrt 11 * ∫ t in (1 : ℝ)..T, t ^ (-3 / 2 : ℝ)
          ≤ 2 * Real.sqrt 11 * 2 := by gcongr
        _ = 4 * Real.sqrt 11 := by ring
    linarith
  have hleft : ∫ t in (-T)..(-1 : ℝ), Real.log (|t| + 10) / (1 / 16 + t ^ 2) =
      ∫ t in (1 : ℝ)..T, Real.log (|t| + 10) / (1 / 16 + t ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -T) (b := -1)
      (fun t : ℝ => Real.log (|t| + 10) / (1 / 16 + t ^ 2))
    simp only [neg_neg, abs_neg, neg_sq] at hcomp
    rw [← hcomp, intervalIntegral.integral_symm]
  linarith

/-- Refined tail bound for the `Re(s) = 2` smoothed Perron vertical integral beyond `|t| ≤ T`. -/
private lemma psi1_explicit_tail_bound {y T : ℝ} (hy : 2 ≤ y) (hT_pos : 0 < T) :
    ‖(1 / (2 * Real.pi : ℂ)) *
        ((∫ t : ℝ, perronIntegrand y (2 + Complex.I * t)) -
          ∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t))‖ ≤ (4 / Real.pi) * (y ^ 3 / T) := by
  have hy_pos : 0 < y := by linarith
  have h_int2 := integrable_perronIntegrand_two hy_pos
  let S := Set.Ioc (-T) T
  have h_meas : MeasurableSet S := measurableSet_Ioc
  have h_sub_eq : (∫ t : ℝ, perronIntegrand y (2 + Complex.I * t)) -
      ∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t) =
      ∫ t in Sᶜ, perronIntegrand y (2 + Complex.I * t) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_add_compl h_meas h_int2]; ring
  have h_compl_eq : Sᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
    ext t; simp only [S, Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro h; by_cases hle : t ≤ -T; exact Or.inl hle; exact Or.inr (lt_of_not_ge (fun hT => h ⟨lt_of_not_ge hle, hT⟩))
    · rintro (hle | hgt) ⟨h1, h2⟩ <;> linarith
  have h_disj : Disjoint (Set.Iic (-T)) (Set.Ioi T) := Set.disjoint_left.mpr (fun _ h1 h2 => by linarith [show _ ≤ -T from h1, show T < _ from h2])
  have h_dom_Iic : IntegrableOn (fun t : ℝ => (4 * y ^ 3) * (t ^ 2)⁻¹) (Set.Iic (-T)) :=
    (integrableOn_inv_sq_of_abs_ge hT_pos measurableSet_Iic (fun t ht => by rw [abs_of_neg (by linarith [show t ≤ -T from ht])]; linarith [show t ≤ -T from ht])).const_mul _
  have h_dom_Ioi : IntegrableOn (fun t : ℝ => (4 * y ^ 3) * (t ^ 2)⁻¹) (Set.Ioi T) :=
    (integrableOn_inv_sq_of_abs_ge hT_pos measurableSet_Ioi (fun t ht => by rw [abs_of_pos (by linarith [show T < t from ht])]; linarith [show T < t from ht])).const_mul _
  have h_norm_le : ∀ t ∈ Sᶜ, ‖perronIntegrand y (2 + Complex.I * t)‖ ≤ (4 * y ^ 3) * (t ^ 2)⁻¹ := by
    intro t ht; rw [h_compl_eq] at ht
    have ht_abs : T ≤ |t| := by
      rcases ht with h1 | h2
      · rw [abs_of_neg (by linarith [show t ≤ -T from h1])]; linarith [show t ≤ -T from h1]
      · rw [abs_of_pos (by linarith [show T < t from h2])]; linarith [show T < t from h2]
    have ht0 : t ≠ 0 := fun h => by rw [h, abs_zero] at ht_abs; linarith
    have h_prod : t ^ 2 ≤ ‖(2 : ℂ) + Complex.I * t‖ * ‖(3 : ℂ) + Complex.I * t‖ := calc
      t ^ 2 = |t| * |t| := (sq_abs t).symm.trans (sq |t|)
      _ ≤ ‖(2 : ℂ) + Complex.I * t‖ * ‖(3 : ℂ) + Complex.I * t‖ :=
          mul_le_mul (norm_ofReal_add_I_mul_ge_im 2 t) (norm_ofReal_add_I_mul_ge_im 3 t) (abs_nonneg t) (norm_nonneg _)
    have hker : ‖perronKernel y ((2 : ℂ) + Complex.I * t)‖ ≤ y ^ 3 * (t ^ 2)⁻¹ := calc
      ‖perronKernel y ((2 : ℂ) + Complex.I * t)‖
          ≤ y ^ (3 : ℝ) / (‖(2 : ℂ) + Complex.I * t‖ * ‖(3 : ℂ) + Complex.I * t‖) := by
            simpa [show ((2 + 1 : ℝ) : ℂ) = (3 : ℂ) by norm_num, show (2 : ℝ) + 1 = 3 by norm_num] using
              norm_perronKernel_le hy_pos 2 t
      _ ≤ y ^ (3 : ℝ) / t ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_ne_zero ht0) h_prod
      _ = y ^ 3 * (t ^ 2)⁻¹ := by rw [div_eq_mul_inv, show y ^ (3 : ℝ) = y ^ 3 by norm_cast]
    calc ‖perronIntegrand y ((2 : ℂ) + Complex.I * t)‖
        = ‖-deriv riemannZeta (2 + Complex.I * t) / riemannZeta (2 + Complex.I * t)‖ *
            ‖perronKernel y ((2 : ℂ) + Complex.I * t)‖ := norm_mul _ _
      _ ≤ 4 * (y ^ 3 * (t ^ 2)⁻¹) := mul_le_mul (norm_logDeriv_two_le_four t) hker (norm_nonneg _) (by norm_num)
      _ = (4 * y ^ 3) * (t ^ 2)⁻¹ := by ring
  have h_int_norm_le : ‖∫ t in Sᶜ, perronIntegrand y (2 + Complex.I * t)‖ ≤ (4 * y ^ 3) * (2 / T) := by
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    have h_mono := MeasureTheory.setIntegral_mono_on h_int2.norm.integrableOn
      (by rw [h_compl_eq]; exact h_dom_Iic.union h_dom_Ioi) h_meas.compl h_norm_le
    rw [h_compl_eq, MeasureTheory.setIntegral_union h_disj measurableSet_Ioi h_dom_Iic h_dom_Ioi,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Iic_inv_sq hT_pos, integral_Ioi_inv_sq hT_pos] at h_mono
    rw [← h_compl_eq] at h_mono
    linarith [show 4 * y ^ 3 * T⁻¹ + 4 * y ^ 3 * T⁻¹ = (4 * y ^ 3) * (2 / T) by ring]
  rw [h_sub_eq, norm_mul, norm_inv_two_pi]
  calc (1 / (2 * Real.pi)) * ‖∫ t in Sᶜ, perronIntegrand y (2 + Complex.I * t)‖
      ≤ (1 / (2 * Real.pi)) * ((4 * y ^ 3) * (2 / T)) := by gcongr
    _ = (4 / Real.pi) * (y ^ 3 / T) := by field_simp [Real.pi_ne_zero]

/-- Refined horizontal segment bound on `[-1/4, 2] ± i T` preserving the `y^3 / T` factor. -/
private lemma psi1_explicit_horiz_bound {k : ℕ} (hk : 2 ≤ k) {T y : ℝ}
    (hT_mem : T ∈ Set.Icc (k : ℝ) (k + 1)) (hy : 2 ≤ y)
    (h_horiz : ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) 2,
      riemannZeta ((σ : ℂ) + Complex.I * T) ≠ 0 ∧ riemannZeta ((σ : ℂ) - Complex.I * T) ≠ 0 ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + Complex.I * T)‖ ≤ 215000 * (Real.log ((k : ℝ) + 10)) ^ 2 ∧
      ‖logDeriv riemannZeta ((σ : ℂ) - Complex.I * T)‖ ≤ 215000 * (Real.log ((k : ℝ) + 10)) ^ 2) :
    ‖(1 / (2 * Real.pi * Complex.I)) *
        ∫ σ in (-(1 / 4 : ℝ))..2, (perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
          perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ)))‖ ≤
      ((9 / (4 * Real.pi)) * 215000 * (16 * Real.sqrt 6)) * (y ^ 3 / T) := by
  have hy_pos : 0 < y := by linarith
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hT_pos : 0 < T := by linarith [hT_mem.1]
  let C_horiz_log : ℝ := 16 * Real.sqrt 6
  have h_log_bound : (Real.log ((k : ℝ) + 10)) ^ 2 ≤ C_horiz_log * T := by
    have hk10_pos : (0 : ℝ) < (k : ℝ) + 10 := by linarith
    have hk10_le : (k : ℝ) + 10 ≤ 6 * T := by linarith [hT_mem.1, hk_ge2]
    have h_log_le : Real.log ((k : ℝ) + 10) ≤ 4 * (6 * T) ^ (1 / 4 : ℝ) := calc
      Real.log ((k : ℝ) + 10) ≤ ((k : ℝ) + 10) ^ (1 / 4 : ℝ) / (1 / 4) :=
        Real.log_le_rpow_div hk10_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
      _ = 4 * ((k : ℝ) + 10) ^ (1 / 4 : ℝ) := by ring
      _ ≤ 4 * (6 * T) ^ (1 / 4 : ℝ) := by gcongr
    have h_sq_rpow : ((6 * T) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (6 * T) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
    have hsqrt_le_T : Real.sqrt T ≤ T := Real.sqrt_le_iff.mpr ⟨hT_pos.le, by
      calc T = 1 * T := (one_mul T).symm
        _ ≤ T * T := mul_le_mul_of_nonneg_right (by linarith [hT_mem.1]) hT_pos.le
        _ = T ^ 2 := (sq T).symm⟩
    calc (Real.log ((k : ℝ) + 10)) ^ 2
        ≤ (4 * (6 * T) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h_log_le 2
      _ = 16 * Real.sqrt (6 * T) := by rw [mul_pow, h_sq_rpow]; norm_num
      _ = 16 * Real.sqrt 6 * Real.sqrt T := by rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ C_horiz_log * T := by dsimp [C_horiz_log]; gcongr
  have h_pt_bound : ∀ σ ∈ Set.uIoc (-(1 / 4 : ℝ)) 2,
      ‖perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
        perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ))‖ ≤ 2 * 215000 * C_horiz_log * (y ^ 3 / T) := by
    intro σ hσ; rw [Set.uIoc_of_le (by norm_num)] at hσ
    have hσ_mem : σ ∈ Set.Icc (-(1 / 4 : ℝ)) 2 := ⟨hσ.1.le, hσ.2⟩
    have h_single : ∀ (s_im : ℝ), |s_im| = T →
        ‖logDeriv riemannZeta ((σ : ℂ) + Complex.I * s_im)‖ ≤ 215000 * (Real.log ((k : ℝ) + 10)) ^ 2 →
        ‖perronIntegrand y ((σ : ℂ) + Complex.I * s_im)‖ ≤ 215000 * C_horiz_log * (y ^ 3 / T) := by
      intro s_im hs_im hld
      have hy_rpow : y ^ (σ + 1) ≤ y ^ 3 := by
        rw [show y ^ 3 = y ^ (3 : ℝ) by norm_cast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ_mem.2])
      have h_prod : T ^ 2 ≤ ‖(σ : ℂ) + Complex.I * s_im‖ * ‖((σ + 1 : ℝ) : ℂ) + Complex.I * s_im‖ := calc
        T ^ 2 = T * T := sq T
        _ ≤ _ := mul_le_mul (by simpa [hs_im] using norm_ofReal_add_I_mul_ge_im σ s_im)
            (by simpa [hs_im] using norm_ofReal_add_I_mul_ge_im (σ + 1) s_im) hT_pos.le (norm_nonneg _)
      have hker' : ‖perronKernel y ((σ : ℂ) + Complex.I * s_im)‖ ≤ y ^ 3 / T ^ 2 :=
        le_trans (norm_perronKernel_le hy_pos σ s_im) (div_le_div₀ (by positivity) hy_rpow (by positivity) h_prod)
      have hlog_eq : ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * s_im) /
          riemannZeta ((σ : ℂ) + Complex.I * s_im)‖ = ‖logDeriv riemannZeta ((σ : ℂ) + Complex.I * s_im)‖ := by
        rw [logDeriv_apply, neg_div, norm_neg]
      calc ‖perronIntegrand y ((σ : ℂ) + Complex.I * s_im)‖
          = ‖logDeriv riemannZeta ((σ : ℂ) + Complex.I * s_im)‖ *
              ‖perronKernel y ((σ : ℂ) + Complex.I * s_im)‖ := by rw [perronIntegrand, norm_mul, hlog_eq]
        _ ≤ (215000 * (Real.log ((k : ℝ) + 10)) ^ 2) * (y ^ 3 / T ^ 2) := mul_le_mul hld hker' (norm_nonneg _) (by positivity)
        _ ≤ (215000 * (C_horiz_log * T)) * (y ^ 3 / T ^ 2) := by gcongr
        _ = 215000 * C_horiz_log * (y ^ 3 / T) := by field_simp [hT_pos.ne']
    have h_plus := h_single T (abs_of_pos hT_pos) (h_horiz σ hσ_mem).2.2.1
    have h_minus := h_single (-T) (by rw [abs_neg, abs_of_pos hT_pos]) (by
      rw [show (σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ) = (σ : ℂ) - Complex.I * T by push_cast; ring]
      exact (h_horiz σ hσ_mem).2.2.2)
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ 2 * 215000 * C_horiz_log * (y ^ 3 / T) := by linarith [h_plus, h_minus]
  rw [norm_mul, norm_inv_two_pi_I]
  calc (1 / (2 * Real.pi)) * ‖∫ σ in (-(1 / 4 : ℝ))..2, _‖
      ≤ (1 / (2 * Real.pi)) * ((2 * 215000 * C_horiz_log * (y ^ 3 / T)) * |(2 : ℝ) - -(1 / 4 : ℝ)|) := by
        gcongr; exact intervalIntegral.norm_integral_le_of_norm_le_const h_pt_bound
    _ = ((9 / (4 * Real.pi)) * 215000 * C_horiz_log) * (y ^ 3 / T) := by
        rw [show |(2 : ℝ) - -(1 / 4 : ℝ)| = 9 / 4 by norm_num]; ring

/-- Refined left vertical integral bound on `Re(s) = -1/4` preserving the `y^(3/4)` factor. -/
private lemma psi1_explicit_left_bound {y T : ℝ} (hy : 2 ≤ y) (hT_ge2 : 2 ≤ T) :
    ‖(1 / (2 * Real.pi : ℂ)) * ∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖ ≤
      (104000 * (32 * Real.log 11 + 8 * Real.sqrt 11) / (2 * Real.pi)) * y ^ (3 / 4 : ℝ) := by
  have hy_pos : 0 < y := by linarith
  have h_negq := logDeriv_zeta_bound_neg_quarter_explicit
  have h_cont_nq : Continuous (fun t : ℝ => perronIntegrand y ((-(1 / 4 : ℝ) : ℂ) + Complex.I * t)) := by
    simpa using continuous_perronIntegrand_vert hy_pos (σ := -(1 / 4 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) (fun t => by simpa using (h_negq t).1)
  have h_int_rhs : IntervalIntegrable
      (fun t : ℝ => (104000 * y ^ (3 / 4 : ℝ)) * (Real.log (|t| + 10) / (1 / 16 + t ^ 2))) volume (-T) T :=
    (Continuous.const_mul (Continuous.div
      (Real.continuousOn_log.comp_continuous (continuous_abs.add continuous_const)
        (fun t => ne_of_gt (by dsimp; linarith [abs_nonneg t])))
      (continuous_const.add (continuous_id.pow 2))
      (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg t)))) _).continuousOn.intervalIntegrable
  have h_pt_nq : ∀ t : ℝ, ‖perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖ ≤
      (104000 * y ^ (3 / 4 : ℝ)) * (Real.log (|t| + 10) / (1 / 16 + t ^ 2)) := by
    intro t
    have h_n1_raw := norm_ofReal_add_I_mul_sq (-(1 / 4 : ℝ)) t
    rw [Complex.ofReal_neg] at h_n1_raw
    have h_n1 : 1 / 16 + t ^ 2 ≤ ‖-(1 / 4 : ℝ) + Complex.I * t‖ ^ 2 := by linarith [h_n1_raw]
    have h_n2_raw := norm_ofReal_add_I_mul_sq (3 / 4 : ℝ) t
    have h_n2 : 1 / 16 + t ^ 2 ≤ ‖((3 / 4 : ℝ) : ℂ) + Complex.I * t‖ ^ 2 := by linarith [h_n2_raw]
    have h_prod : 1 / 16 + t ^ 2 ≤
        ‖-(1 / 4 : ℝ) + Complex.I * t‖ * ‖((3 / 4 : ℝ) : ℂ) + Complex.I * t‖ :=
      le_of_sq_le_sq (by calc (1 / 16 + t ^ 2) ^ 2 = (1 / 16 + t ^ 2) * (1 / 16 + t ^ 2) := sq _
        _ ≤ _ := mul_le_mul h_n1 h_n2 (by positivity) (by positivity)
        _ = _ := by ring) (by positivity)
    have hker' : ‖perronKernel y (-(1 / 4 : ℝ) + Complex.I * t)‖ ≤ y ^ (3 / 4 : ℝ) / (1 / 16 + t ^ 2) := by
      have hker0 := norm_perronKernel_le hy_pos (-(1 / 4 : ℝ)) t
      rw [Complex.ofReal_neg, show (-(1 / 4 : ℝ) + 1 : ℝ) = 3 / 4 by norm_num] at hker0
      exact le_trans hker0 (div_le_div_of_nonneg_left (by positivity) (by positivity) h_prod)
    have hlog_eq : ‖-deriv riemannZeta (-(1 / 4 : ℝ) + Complex.I * t) / riemannZeta (-(1 / 4 : ℝ) + Complex.I * t)‖ =
        ‖logDeriv riemannZeta (-(1 / 4 : ℝ) + Complex.I * t)‖ := by rw [logDeriv_apply, neg_div, norm_neg]
    calc ‖perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖
        = ‖logDeriv riemannZeta (-(1 / 4 : ℝ) + Complex.I * t)‖ * ‖perronKernel y (-(1 / 4 : ℝ) + Complex.I * t)‖ := by
          rw [perronIntegrand, norm_mul, hlog_eq]
      _ ≤ (104000 * Real.log (|t| + 10)) * (y ^ (3 / 4 : ℝ) / (1 / 16 + t ^ 2)) :=
          mul_le_mul (h_negq t).2 hker' (norm_nonneg _)
            (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg t])))
      _ = (104000 * y ^ (3 / 4 : ℝ)) * (Real.log (|t| + 10) / (1 / 16 + t ^ 2)) := by ring
  have h_mono := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
    h_cont_nq.norm.continuousOn.intervalIntegrable h_int_rhs (fun t _ => h_pt_nq t)
  rw [intervalIntegral.integral_const_mul] at h_mono
  rw [norm_mul, norm_inv_two_pi]
  calc (1 / (2 * Real.pi)) * ‖∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖
      ≤ (1 / (2 * Real.pi)) * ((104000 * y ^ (3 / 4 : ℝ)) * (32 * Real.log 11 + 8 * Real.sqrt 11)) := by
        gcongr
        exact le_trans (intervalIntegral.norm_integral_le_integral_norm (by linarith : -T ≤ T))
          (le_trans h_mono (by gcongr; exact neg_quarter_integral_bound hT_ge2))
    _ = (104000 * (32 * Real.log 11 + 8 * Real.sqrt 11) / (2 * Real.pi)) * y ^ (3 / 4 : ℝ) := by ring

/-- Explicit refined smoothed Perron explicit formula for `ψ₁(y)`, separating the
    `6500000 * (y^3 / T)` truncation/horizontal remainder from the `1850000 * y^(3/4)`
    left-vertical remainder for all `2 ≤ y` and `2 ≤ k`. -/
theorem psi1_explicit_formula_refined {k : ℕ} (hk : 2 ≤ k) :
    ∃ T ∈ Set.Icc (k : ℝ) (k + 1),
      (∀ ρ ∈ zetaNontrivialZerosUpTo ((k : ℝ) + 2), |ρ.im| ≠ T) ∧
      ∀ y : ℝ, 2 ≤ y →
        ‖(psi1 y : ℂ) - ((y : ℂ) ^ 2 / 2 + (-deriv riemannZeta 0 / riemannZeta 0) * (y : ℂ) -
          ∑ ρ ∈ zetaNontrivialZerosUpTo T,
            (zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤
          6500000 * (y ^ 3 / T) + 1850000 * y ^ (3 / 4 : ℝ) := by
  obtain ⟨T, hT_mem, h_avoid, h_horiz⟩ := exists_good_height_explicit hk
  refine ⟨T, hT_mem, h_avoid, fun y hy2 => ?_⟩
  have hy_pos : 0 < y := by linarith
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hT_ge2 : 2 ≤ T := le_trans hk_ge2 hT_mem.1
  have hT_pos : 0 < T := by linarith
  rw [← rectIntegral_perronIntegrand hy2 hk hT_mem h_avoid]
  have h_psi1' : (psi1 y : ℂ) = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, perronIntegrand y (2 + Complex.I * t) := by
    rw [psi1_eq_smoothed_perron (by linarith : 1 ≤ y)]
    congr 2; ext t; unfold perronIntegrand perronKernel; rw [show (2 : ℂ) + Complex.I * t + 1 = 3 + Complex.I * t by ring]
  have h_cont2 : Continuous (fun t : ℝ => perronIntegrand y ((2 : ℂ) + Complex.I * t)) :=
    continuous_perronIntegrand_vert hy_pos (σ := 2) (by norm_num) (by norm_num) (by norm_num)
      (fun t => riemannZeta_ne_zero_of_one_le_re (by simp))
  have h_cont_nq : Continuous (fun t : ℝ => perronIntegrand y ((-(1 / 4 : ℝ) : ℂ) + Complex.I * t)) := by
    simpa using continuous_perronIntegrand_vert hy_pos (σ := -(1 / 4 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) (fun t => by simpa using (logDeriv_zeta_bound_neg_quarter_explicit t).1)
  have h_rect_split : (1 / (2 * Real.pi * Complex.I)) *
        rectIntegral (perronIntegrand y) (-(1 / 4 : ℝ)) 2 (-T) T =
      (1 / (2 * Real.pi * Complex.I)) *
        (∫ σ in (-(1 / 4 : ℝ))..2, (perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
          perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ)))) +
      (1 / (2 * Real.pi : ℂ)) * (∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t)) -
      (1 / (2 * Real.pi : ℂ)) * (∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)) := by
    unfold rectIntegral
    have h_int_sub :
        (∫ t in (-T)..T, perronIntegrand y (((2 : ℝ) : ℂ) + Complex.I * t) -
          perronIntegrand y (((-(1 / 4 : ℝ) : ℝ) : ℂ) + Complex.I * t)) =
        (∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t)) -
        (∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)) := by
      simpa using intervalIntegral.integral_sub (μ := volume)
        (h_cont2.intervalIntegrable (-T) T) (h_cont_nq.intervalIntegrable (-T) T)
    have h2piI : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have h_simp1 : ∀ z : ℂ, (1 / (2 * Real.pi * Complex.I)) * (Complex.I * z) =
        (1 / (2 * Real.pi : ℂ)) * z := fun z => by field_simp [h2piI, Complex.I_ne_zero]
    rw [mul_add, h_simp1, h_int_sub, mul_sub]; ring
  have h_diff_id : (psi1 y : ℂ) -
        (1 / (2 * Real.pi * Complex.I)) * rectIntegral (perronIntegrand y) (-(1 / 4 : ℝ)) 2 (-T) T =
      (1 / (2 * Real.pi : ℂ)) *
        ((∫ t : ℝ, perronIntegrand y (2 + Complex.I * t)) -
          ∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t)) -
      (1 / (2 * Real.pi * Complex.I)) *
        (∫ σ in (-(1 / 4 : ℝ))..2, (perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
          perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ)))) +
      (1 / (2 * Real.pi : ℂ)) *
        (∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)) := by
    rw [h_psi1', h_rect_split]; ring
  have h_tail_bound := psi1_explicit_tail_bound hy2 hT_pos
  have h_horiz_bound := psi1_explicit_horiz_bound hk hT_mem hy2 h_horiz
  have h_left_bound := psi1_explicit_left_bound hy2 hT_ge2
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt6 : Real.sqrt 6 < 2.45 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt11 : Real.sqrt 11 < 3.32 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlog11 : Real.log 11 < 2.457 := by
    have hsplit : Real.log (11 : ℝ) = 3 * Real.log 2 + Real.log (11 / 8 : ℝ) := by
      have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        norm_num
      rw [← h8, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hlog2_lt : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
    have h118 : Real.log (11 / 8 : ℝ) ≤ 3 / 8 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 8)
      linarith
    linarith
  have hC_th : 4 / Real.pi + (9 / (4 * Real.pi)) * 215000 * (16 * Real.sqrt 6) ≤ 6500000 := by
    have h1 : 4 / Real.pi ≤ 4 / (3 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_gt.le
    have h2 : 9 / (4 * Real.pi) ≤ 9 / (4 * (3 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : (9 / (4 * Real.pi)) * 215000 * (16 * Real.sqrt 6) ≤
        (9 / (4 * (3 : ℝ))) * 215000 * (16 * 2.45) := by
      have hA : (9 / (4 * Real.pi)) * 215000 ≤ (9 / (4 * (3 : ℝ))) * 215000 := by gcongr
      exact mul_le_mul hA (by linarith) (by positivity) (by positivity)
    linarith
  have hC_left : 104000 * (32 * Real.log 11 + 8 * Real.sqrt 11) / (2 * Real.pi) ≤ 1850000 := by
    have hnum : 104000 * (32 * Real.log 11 + 8 * Real.sqrt 11) ≤
        104000 * (32 * 2.457 + 8 * 3.32) := by linarith
    calc 104000 * (32 * Real.log 11 + 8 * Real.sqrt 11) / (2 * Real.pi)
        ≤ (104000 * (32 * 2.457 + 8 * 3.32)) / (2 * (3 : ℝ)) :=
          div_le_div₀ (by norm_num) hnum (by norm_num) (by linarith)
      _ ≤ 1850000 := by norm_num
  rw [h_diff_id]
  calc ‖(1 / (2 * Real.pi : ℂ)) *
            ((∫ t : ℝ, perronIntegrand y (2 + Complex.I * t)) -
              ∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t)) -
          (1 / (2 * Real.pi * Complex.I)) *
            (∫ σ in (-(1 / 4 : ℝ))..2, (perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
              perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ)))) +
          (1 / (2 * Real.pi : ℂ)) *
            (∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t))‖
      ≤ ‖(1 / (2 * Real.pi : ℂ)) *
            ((∫ t : ℝ, perronIntegrand y (2 + Complex.I * t)) -
              ∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t)) -
          (1 / (2 * Real.pi * Complex.I)) *
            (∫ σ in (-(1 / 4 : ℝ))..2, (perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
              perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ))))‖ +
          ‖(1 / (2 * Real.pi : ℂ)) *
            (∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t))‖ := norm_add_le _ _
    _ ≤ (‖(1 / (2 * Real.pi : ℂ)) *
            ((∫ t : ℝ, perronIntegrand y (2 + Complex.I * t)) -
              ∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t))‖ +
          ‖(1 / (2 * Real.pi * Complex.I)) *
            (∫ σ in (-(1 / 4 : ℝ))..2, (perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
              perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ))))‖) +
          ‖(1 / (2 * Real.pi : ℂ)) *
            (∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t))‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ ((4 / Real.pi) * (y ^ 3 / T) +
            ((9 / (4 * Real.pi)) * 215000 * (16 * Real.sqrt 6)) * (y ^ 3 / T)) +
          (104000 * (32 * Real.log 11 + 8 * Real.sqrt 11) / (2 * Real.pi)) * y ^ (3 / 4 : ℝ) := by
          gcongr
    _ = (4 / Real.pi + (9 / (4 * Real.pi)) * 215000 * (16 * Real.sqrt 6)) * (y ^ 3 / T) +
          (104000 * (32 * Real.log 11 + 8 * Real.sqrt 11) / (2 * Real.pi)) * y ^ (3 / 4 : ℝ) := by
          ring
    _ ≤ 6500000 * (y ^ 3 / T) + 1850000 * y ^ (3 / 4 : ℝ) := by
          gcongr

/-- Unconditional smoothed Perron explicit formula for `ψ₁(y)` (`2 ≤ y`, `y^2 ≤ k ≤ T`). -/
theorem psi1_explicit_formula :
    ∃ C_err > 0, ∀ (k : ℕ), 2 ≤ k → ∃ T ∈ Set.Icc (k : ℝ) (k + 1),
      (∀ ρ ∈ zetaNontrivialZerosUpTo ((k : ℝ) + 2), |ρ.im| ≠ T) ∧
      ∀ y : ℝ, 2 ≤ y → y ^ 2 ≤ k →
        ‖(psi1 y : ℂ) - ((y : ℂ) ^ 2 / 2 + (-deriv riemannZeta 0 / riemannZeta 0) * (y : ℂ) -
          ∑ ρ ∈ zetaNontrivialZerosUpTo T,
            (zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤ C_err * y := by
  refine ⟨8350000, by norm_num, fun k hk => ?_⟩
  obtain ⟨T, hT_mem, h_avoid, h_ref⟩ := psi1_explicit_formula_refined hk
  refine ⟨T, hT_mem, h_avoid, fun y hy2 hy2_le_k => ?_⟩
  have hT_pos : 0 < T := by
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [hT_mem.1]
  have hy2_le_T : y ^ 2 ≤ T := le_trans hy2_le_k hT_mem.1
  have hy3_div_T : y ^ 3 / T ≤ y := calc
    y ^ 3 / T = (y ^ 2 / T) * y := by ring
    _ ≤ 1 * y := by gcongr; exact (div_le_one hT_pos).2 hy2_le_T
    _ = y := one_mul y
  have hy34 : y ^ (3 / 4 : ℝ) ≤ y :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one y)
  have hbase := h_ref y hy2
  linarith

end VonKoch
