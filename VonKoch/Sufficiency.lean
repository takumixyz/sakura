module

public import VonKoch.AbelSummation
public import VonKoch.StieltjesZeroSum
public import VonKoch.ExplicitFormula

@[expose] public section

open Real Complex MeasureTheory intervalIntegral Finset Filter
open scoped Topology

namespace VonKoch

/-!
### Unconditional Von Koch Sufficiency (`RiemannHypothesis → explicit bounds for ψ, θ, π - Li`)
-/

private lemma two_le_sqrt_of_four_le {x : ℝ} (hx : 4 ≤ x) : 2 ≤ Real.sqrt x := by
  calc (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

private lemma sqrt_two_lt : Real.sqrt 2 < 1.415 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma two_rpow_three_quarters_le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 17 / 10 := by
  have hpow : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ (17 / 10 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  by_contra hlt
  have hgt : (17 / 10 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := not_le.1 hlt
  have hpow_lt : (17 / 10 : ℝ) ^ (4 : ℕ) < ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  linarith

private lemma cpow_add_one_diff_eq_integral {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₁₂ : y₁ ≤ y₂) (ρ : ℂ) :
    (y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1) =
      (ρ + 1) * ∫ u in y₁..y₂, (u : ℂ) ^ ρ := by
  let F : ℝ → ℂ := fun u => (u : ℂ) ^ (ρ + 1)
  have hF : ∀ u ∈ Set.uIcc y₁ y₂, HasDerivAt F ((ρ + 1) * (u : ℂ) ^ ρ) u := by
    intro u hu
    rw [Set.uIcc_of_le hy₁₂] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hy₁ hu.1
    have hmem : (u : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hu_pos
    have hg : HasDerivAt (fun z : ℂ => z ^ (ρ + 1)) ((ρ + 1) * (u : ℂ) ^ ρ) (u : ℂ) := by
      simpa [add_sub_cancel_right] using (Complex.hasStrictDerivAt_cpow_const (c := ρ + 1) hmem).hasDerivAt
    have hgR := hg.hasFDerivAt.restrictScalars ℝ
    have hcomp := hgR.comp_hasDerivAt u Complex.ofRealCLM.hasDerivAt
    refine hcomp.congr_deriv ?_
    simp
  have hcont : ContinuousOn (fun u : ℝ => (ρ + 1) * (u : ℂ) ^ ρ) (Set.uIcc y₁ y₂) := by
    rw [Set.uIcc_of_le hy₁₂]
    refine ContinuousOn.const_mul (fun u hu => ?_) (ρ + 1)
    have hu_pos : 0 < u := lt_of_lt_of_le hy₁ hu.1
    exact (Complex.continuousAt_ofReal_cpow_const u ρ (Or.inr hu_pos.ne')).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hFTC
  exact hFTC.symm

/-- Explicit difference bound over low zeros `|Im(ρ)| ≤ √x` under RH using `log(√x) = (log x)/2`. -/
private lemma zero_sum_low_diff_bound_explicit (hRH : RiemannHypothesis) {x y₁ y₂ : ℝ}
    (hx : 4 ≤ x) (hy₁ : 2 ≤ y₁) (hy₁₂ : y₁ ≤ y₂) (hy₂x : y₂ ≤ 2 * x) (hdiff : y₂ - y₁ = Real.sqrt x) :
    ‖∑ ρ ∈ zetaNontrivialZerosUpTo (Real.sqrt x),
        (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) /
          ((Real.sqrt x : ℂ) * ρ * (ρ + 1))‖ ≤
      450 * Real.sqrt x * (Real.log x) ^ 2 := by
  let S : ℝ := Real.sqrt x
  have hx_pos : 0 < x := by linarith
  have hS_ge2 : 2 ≤ S := two_le_sqrt_of_four_le hx
  have hS_pos : 0 < S := by linarith
  have h_term : ∀ ρ ∈ zetaNontrivialZerosUpTo S,
      ‖(zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) /
        ((S : ℂ) * ρ * (ρ + 1))‖ ≤ Real.sqrt 2 * S * ((zetaZeroMult ρ : ℝ) / |ρ.im|) := by
    intro ρ hρ
    rcases zetaNontrivialZerosUpTo_spec hρ with ⟨hζ, hnt, hne1, hre_pos, _, him0, _⟩
    have hre : ρ.re = 1 / 2 := hRH ρ hζ hnt hne1
    have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hre_pos; simp at hre_pos
    have hρ1 : ρ + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hS_c : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
    have h_eq : (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) /
          ((S : ℂ) * ρ * (ρ + 1)) =
        ((zetaZeroMult ρ : ℂ) / ((S : ℂ) * ρ)) * ∫ u in y₁..y₂, (u : ℂ) ^ ρ := by
      rw [cpow_add_one_diff_eq_integral (by linarith : 0 < y₁) hy₁₂ ρ]; field_simp [hS_c, hρ0, hρ1]
    have h_int_bd : ‖∫ u in y₁..y₂, (u : ℂ) ^ ρ‖ ≤ Real.sqrt (2 * x) * S := by
      have h_pt : ∀ u ∈ Set.uIoc y₁ y₂, ‖(u : ℂ) ^ ρ‖ ≤ Real.sqrt (2 * x) := by
        intro u hu; rw [Set.uIoc_of_le hy₁₂] at hu
        have hu_pos : 0 < u := by linarith [hu.1]
        have hnorm : ‖(u : ℂ) ^ ρ‖ = Real.sqrt u := by
          simpa [Real.norm_eq_abs, abs_of_pos hu_pos, hre, Real.sqrt_eq_rpow] using
            Complex.norm_cpow_eq_rpow_re_of_pos hu_pos ρ
        rw [hnorm]; exact Real.sqrt_le_sqrt (le_trans hu.2 hy₂x)
      have h_n := intervalIntegral.norm_integral_le_of_norm_le_const h_pt
      rwa [abs_of_nonneg (sub_nonneg.2 hy₁₂), hdiff] at h_n
    have him_pos : 0 < |ρ.im| := abs_pos.mpr him0
    have h_im_le : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    rw [h_eq, norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
    calc ((zetaZeroMult ρ : ℝ) / (S * ‖ρ‖)) * ‖∫ u in y₁..y₂, (u : ℂ) ^ ρ‖
        ≤ ((zetaZeroMult ρ : ℝ) / (S * |ρ.im|)) * (Real.sqrt (2 * x) * S) := by gcongr
      _ = Real.sqrt (2 * x) * ((zetaZeroMult ρ : ℝ) / |ρ.im|) := by field_simp [hS_pos.ne', him_pos.ne']
      _ = Real.sqrt 2 * S * ((zetaZeroMult ρ : ℝ) / |ρ.im|) := by rw [Real.sqrt_mul (by norm_num)]
  have hlogS : Real.log S = Real.log x / 2 := by
    dsimp [S]; rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]; ring
  have hcoef : Real.sqrt 2 * 1270 / 4 ≤ 450 := by linarith [sqrt_two_lt]
  calc ‖∑ ρ ∈ zetaNontrivialZerosUpTo S, _‖
      ≤ ∑ ρ ∈ zetaNontrivialZerosUpTo S, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ zetaNontrivialZerosUpTo S, Real.sqrt 2 * S * ((zetaZeroMult ρ : ℝ) / |ρ.im|) :=
        Finset.sum_le_sum h_term
    _ = Real.sqrt 2 * S * ∑ ρ ∈ zetaNontrivialZerosUpTo S, (zetaZeroMult ρ : ℝ) / |ρ.im| := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt 2 * S * (1270 * (Real.log S) ^ 2) := by gcongr; exact sum_abs_inv_gamma_bound_explicit hS_ge2
    _ = (Real.sqrt 2 * 1270 / 4) * S * (Real.log x) ^ 2 := by rw [hlogS]; ring
    _ ≤ 450 * S * (Real.log x) ^ 2 := by gcongr

/-- Explicit tail zero-sum bound at a single point `y ∈ [2, 2x]` over `√x < |Im(ρ)| ≤ T` under RH. -/
private lemma zero_sum_high_single_bound_explicit (hRH : RiemannHypothesis) {x T y : ℝ}
    (hx : (2 : ℝ) ^ (28 : ℕ) ≤ x) (hxT : Real.sqrt x ^ 2 ≤ T)
    (hy2 : 2 ≤ y) (hy2x : y ≤ 2 * x) :
    ‖∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => Real.sqrt x < |ρ.im|),
        (zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / ((Real.sqrt x : ℂ) * ρ * (ρ + 1))‖ ≤
      200 * Real.sqrt x * (Real.log x) ^ 2 := by
  let S : ℝ := Real.sqrt x
  have hx4 : 4 ≤ x := le_trans (by norm_num) hx
  have hx_pos : 0 < x := by linarith
  have hS_ge2 : 2 ≤ S := two_le_sqrt_of_four_le hx4
  have hS_pos : 0 < S := by linarith
  have hy_pos : 0 < y := by linarith
  have h_term : ∀ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|),
      ‖(zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / ((S : ℂ) * ρ * (ρ + 1))‖ ≤
        (2 * Real.sqrt 2 * x) * ((zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2) := by
    intro ρ hρ
    have hmem := (Finset.mem_filter.1 hρ).1
    have him_gt : S < |ρ.im| := (Finset.mem_filter.1 hρ).2
    rcases zetaNontrivialZerosUpTo_spec hmem with ⟨hζ, hnt, hne1, _, _, _, _⟩
    have hre : ρ.re = 1 / 2 := hRH ρ hζ hnt hne1
    have hnum : ‖(y : ℂ) ^ (ρ + 1)‖ = y * Real.sqrt y := by
      have h1 : ‖(y : ℂ) ^ (ρ + 1)‖ = y ^ (3 / 2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos (ρ + 1)]
        simp only [Complex.add_re, Complex.one_re, hre]; norm_num
      rw [h1, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have hnum_le : y * Real.sqrt y / S ≤ 2 * Real.sqrt 2 * x := by
      have hsqrt_le : Real.sqrt y ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hy2x
      rw [Real.sqrt_mul (by norm_num)] at hsqrt_le
      calc y * Real.sqrt y / S ≤ (2 * x) * (Real.sqrt 2 * S) / S := by gcongr
        _ = 2 * Real.sqrt 2 * x := by field_simp [hS_pos.ne']
    have h_prod : (ρ.im) ^ 2 ≤ ‖ρ‖ * ‖ρ + 1‖ := calc
      (ρ.im) ^ 2 = |ρ.im| * |ρ.im| := (sq_abs ρ.im).symm.trans (sq _)
      _ ≤ ‖ρ‖ * ‖ρ + 1‖ := mul_le_mul (Complex.abs_im_le_norm ρ)
          (by simpa using Complex.abs_im_le_norm (ρ + 1)) (abs_nonneg _) (norm_nonneg _)
    have him_pos : 0 < |ρ.im| := by linarith
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hS_pos.le, hnum]
    calc (zetaZeroMult ρ : ℝ) * (y * Real.sqrt y) / (S * ‖ρ‖ * ‖ρ + 1‖)
        = (y * Real.sqrt y / S) * ((zetaZeroMult ρ : ℝ) / (‖ρ‖ * ‖ρ + 1‖)) := by ring
      _ ≤ (2 * Real.sqrt 2 * x) * ((zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2) := by gcongr
  have hlogS : Real.log S = Real.log x / 2 := by dsimp [S]; rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]; ring
  have hlogx_ge : (19.404 : ℝ) ≤ Real.log x := by
    have h28 : Real.log ((2 : ℝ) ^ (28 : ℕ)) ≤ Real.log x :=
      Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at h28
    push_cast at h28
    linarith [Real.log_two_gt_d9]
  have hcoef : Real.sqrt 2 * 2740 ≤ 200 * Real.log x := by
    have h1 : Real.sqrt 2 * 2740 ≤ 1.415 * 2740 := by linarith [sqrt_two_lt]
    linarith
  have hx_eq : x = S * S := (Real.mul_self_sqrt hx_pos.le).symm
  calc ‖∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|), _‖
      ≤ ∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|), ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|),
          (2 * Real.sqrt 2 * x) * ((zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2) := Finset.sum_le_sum h_term
    _ = (2 * Real.sqrt 2 * x) * ∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|),
          (zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * Real.sqrt 2 * x) * (2740 * Real.log S / S) := by gcongr; exact sum_inv_gamma_sq_gt_bound_explicit hS_ge2 hxT
    _ = (Real.sqrt 2 * 2740) * S * Real.log x := by rw [hlogS, hx_eq]; field_simp [hS_pos.ne']
    _ ≤ (200 * Real.log x) * S * Real.log x := by gcongr
    _ = 200 * S * (Real.log x) ^ 2 := by ring

private lemma zero_sum_diff_bound_explicit (hRH : RiemannHypothesis) {x T y₁ y₂ : ℝ}
    (hx : (2 : ℝ) ^ (28 : ℕ) ≤ x) (hxT : Real.sqrt x ^ 2 ≤ T)
    (hy₁ : 2 ≤ y₁) (hy₁₂ : y₁ ≤ y₂) (hy₂x : y₂ ≤ 2 * x) (hdiff : y₂ - y₁ = Real.sqrt x) :
    ‖∑ ρ ∈ zetaNontrivialZerosUpTo T,
        (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) /
          ((Real.sqrt x : ℂ) * ρ * (ρ + 1))‖ ≤
      850 * Real.sqrt x * (Real.log x) ^ 2 := by
  let S : ℝ := Real.sqrt x
  have hx4 : 4 ≤ x := le_trans (by norm_num) hx
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have hS_ge2 : 2 ≤ S := two_le_sqrt_of_four_le hx4
  have hS_le_T : S ≤ T := le_trans (by
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * S := mul_le_mul_of_nonneg_left (by linarith) hS_pos.le
      _ = S ^ 2 := (sq S).symm) hxT
  let lowZeros := zetaNontrivialZerosUpTo S
  let highZeros := (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|)
  have hsplit : zetaNontrivialZerosUpTo T = lowZeros ∪ highZeros := by
    ext ρ; simp only [lowZeros, highZeros, Finset.mem_union, Finset.mem_filter, zetaNontrivialZerosUpTo_eq_filter hS_le_T]
    constructor
    · intro hmem; rcases le_or_gt |ρ.im| S with hle | hgt; exact Or.inl ⟨hmem, hle⟩; exact Or.inr ⟨hmem, hgt⟩
    · rintro (⟨hmem, _⟩ | ⟨hmem, _⟩) <;> exact hmem
  have hdisj : Disjoint lowZeros highZeros := Finset.disjoint_left.mpr (fun ρ h1 h2 => by
    have hle := (mem_zetaNontrivialZerosUpTo_iff.1 h1).2.2
    have hgt := (Finset.mem_filter.1 h2).2
    linarith)
  have hlow_bound := zero_sum_low_diff_bound_explicit hRH hx4 hy₁ hy₁₂ hy₂x hdiff
  have hhigh_bound : ‖∑ ρ ∈ highZeros,
      (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / ((S : ℂ) * ρ * (ρ + 1))‖ ≤
      400 * S * (Real.log x) ^ 2 := by
    have h_eq : ∑ ρ ∈ highZeros, (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / ((S : ℂ) * ρ * (ρ + 1)) =
        (∑ ρ ∈ highZeros, (zetaZeroMult ρ : ℂ) * (y₂ : ℂ) ^ (ρ + 1) / ((S : ℂ) * ρ * (ρ + 1))) -
        (∑ ρ ∈ highZeros, (zetaZeroMult ρ : ℂ) * (y₁ : ℂ) ^ (ρ + 1) / ((S : ℂ) * ρ * (ρ + 1))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun ρ _ => by ring)
    rw [h_eq]
    have hb2 := zero_sum_high_single_bound_explicit hRH hx hxT (le_trans hy₁ hy₁₂) hy₂x
    have hb1 := zero_sum_high_single_bound_explicit hRH hx hxT hy₁ (le_trans hy₁₂ hy₂x)
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ 200 * S * (Real.log x) ^ 2 + 200 * S * (Real.log x) ^ 2 := add_le_add hb2 hb1
      _ = 400 * S * (Real.log x) ^ 2 := by ring
  rw [hsplit, Finset.sum_union hdisj]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ 450 * S * (Real.log x) ^ 2 + 400 * S * (Real.log x) ^ 2 := add_le_add hlow_bound hhigh_bound
    _ = 850 * S * (Real.log x) ^ 2 := by ring

/-- Explicit difference-quotient error bound for `ψ₁` on `[y₁, y₂]` with `y₂ - y₁ = √x`
    for `x ≥ 2^28`, yielding total coefficient `981` (leaving margin below `1000`). -/
private lemma psi1_diff_quotient_bound_explicit (hRH : RiemannHypothesis) {x T y₁ y₂ : ℝ}
    (hx : (2 : ℝ) ^ (28 : ℕ) ≤ x) (hT_big : 6500000 * (x + Real.sqrt x) ^ 3 ≤ T)
    (h_ref : ∀ y : ℝ, 2 ≤ y →
      ‖(psi1 y : ℂ) - ((y : ℂ) ^ 2 / 2 + (-deriv riemannZeta 0 / riemannZeta 0) * (y : ℂ) -
        ∑ ρ ∈ zetaNontrivialZerosUpTo T,
          (zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤
        6500000 * (y ^ 3 / T) + 1850000 * y ^ (3 / 4 : ℝ))
    (hy₁ : 2 ≤ y₁) (hy₁₂ : y₁ ≤ y₂) (hy₂x : y₂ ≤ x + Real.sqrt x) (hdiff : y₂ - y₁ = Real.sqrt x) :
    |(psi1 y₂ - psi1 y₁) / Real.sqrt x - ((y₂ ^ 2 - y₁ ^ 2) / (2 * Real.sqrt x))| ≤
      981 * Real.sqrt x * (Real.log x) ^ 2 := by
  let h : ℝ := Real.sqrt x
  let c₀ : ℂ := -deriv riemannZeta 0 / riemannZeta 0
  let M_fun (y : ℝ) : ℂ := (y : ℂ) ^ 2 / 2 + c₀ * (y : ℂ) -
    ∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))
  have hx4 : 4 ≤ x := le_trans (by norm_num) hx
  have hx_pos : 0 < x := by linarith
  have hh_ge2 : 2 ≤ h := two_le_sqrt_of_four_le hx4
  have hh_pos : 0 < h := by linarith
  have h_hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
  have hh_le_x : h ≤ x := by
    calc h = h * 1 := (mul_one h).symm
      _ ≤ h * h := mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
      _ = x := Real.mul_self_sqrt hx_pos.le
  have hy₂_2x : y₂ ≤ 2 * x := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_big
  have hT_ge_sq : h ^ 2 ≤ T := by
    have h1 : h ^ 2 = x := Real.sq_sqrt hx_pos.le
    have hx_le_cube : x ≤ (x + h) ^ 3 := by
      have hx1 : (1 : ℝ) ≤ x + h := by linarith
      calc x ≤ x + h := by linarith
        _ = (x + h) ^ 1 := (pow_one _).symm
        _ ≤ (x + h) ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
    linarith [show (x + h) ^ 3 ≤ 6500000 * (x + h) ^ 3 by linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ x + h) 3]]
  have h_id_c : (((psi1 y₂ - psi1 y₁) / h : ℝ) : ℂ) - (((y₂ ^ 2 - y₁ ^ 2) / (2 * h) : ℝ) : ℂ) =
      (((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)) / (h : ℂ) + c₀ -
        ∑ ρ ∈ zetaNontrivialZerosUpTo T,
          (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / ((h : ℂ) * ρ * (ρ + 1)) := by
    have h_c₀_diff : c₀ * (y₂ : ℂ) - c₀ * (y₁ : ℂ) = c₀ * (h : ℂ) := by
      have : (y₂ : ℂ) - (y₁ : ℂ) = (h : ℂ) := by exact_mod_cast hdiff
      calc c₀ * (y₂ : ℂ) - c₀ * (y₁ : ℂ) = c₀ * ((y₂ : ℂ) - (y₁ : ℂ)) := by ring
        _ = c₀ * (h : ℂ) := by rw [this]
    have h_sum_diff :
        (∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℂ) * (y₂ : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) -
        (∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℂ) * (y₁ : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) =
        ∑ ρ ∈ zetaNontrivialZerosUpTo T,
          (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun ρ _ => by ring)
    have h_sum_div :
        (∑ ρ ∈ zetaNontrivialZerosUpTo T,
          (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1))) / (h : ℂ) =
        ∑ ρ ∈ zetaNontrivialZerosUpTo T,
          (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / ((h : ℂ) * ρ * (ρ + 1)) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun ρ _ => by rw [div_div]; congr 1; ring)
    push_cast
    calc (((psi1 y₂ : ℂ) - (psi1 y₁ : ℂ)) / (h : ℂ)) - (((y₂ : ℂ) ^ 2 - (y₁ : ℂ) ^ 2) / (2 * (h : ℂ)))
        = ((psi1 y₂ : ℂ) - (y₂ : ℂ) ^ 2 / 2 - ((psi1 y₁ : ℂ) - (y₁ : ℂ) ^ 2 / 2)) / (h : ℂ) := by
          field_simp [h_hc]; ring
      _ = (((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁) +
            (c₀ * (y₂ : ℂ) - c₀ * (y₁ : ℂ)) -
            ((∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℂ) * (y₂ : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) -
              (∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℂ) * (y₁ : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))))) / (h : ℂ) := by
          dsimp [M_fun]; ring
      _ = _ := by rw [h_c₀_diff, h_sum_diff, sub_div, add_div, h_sum_div]; congr 2; field_simp [h_hc]
  have h_pt_rem : ∀ y : ℝ, 2 ≤ y → y ≤ x + h →
      ‖(psi1 y : ℂ) - M_fun y‖ ≤ 1 + 3145000 * x ^ (3 / 4 : ℝ) := by
    intro y hy2 hyxh
    have h1 := h_ref y hy2
    have htail : 6500000 * (y ^ 3 / T) ≤ 1 := by
      have hy3 : y ^ 3 ≤ (x + h) ^ 3 := pow_le_pow_left₀ (by linarith) hyxh 3
      calc 6500000 * (y ^ 3 / T) = (6500000 * y ^ 3) / T := by ring
        _ ≤ (6500000 * (x + h) ^ 3) / T := by gcongr
        _ ≤ 1 := (div_le_one hT_pos).2 hT_big
    have hy2x' : y ≤ 2 * x := by linarith
    have hleft : y ^ (3 / 4 : ℝ) ≤ (17 / 10 : ℝ) * x ^ (3 / 4 : ℝ) := by
      calc y ^ (3 / 4 : ℝ) ≤ (2 * x) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by linarith) hy2x' (by norm_num)
        _ = (2 : ℝ) ^ (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) :=
            Real.mul_rpow (by norm_num) hx_pos.le
        _ ≤ (17 / 10 : ℝ) * x ^ (3 / 4 : ℝ) := by gcongr; exact two_rpow_three_quarters_le
    linarith [h1, htail, show 1850000 * y ^ (3 / 4 : ℝ) ≤ 3145000 * x ^ (3 / 4 : ℝ) by linarith]
  have hb1 := h_pt_rem y₁ hy₁ (le_trans hy₁₂ hy₂x)
  have hb2 := h_pt_rem y₂ (le_trans hy₁ hy₁₂) hy₂x
  have hx14_ge : (128 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    have h128 : (128 : ℝ) ^ (4 : ℕ) ≤ x := by
      have : (128 : ℝ) ^ (4 : ℕ) = (2 : ℝ) ^ (28 : ℕ) := by norm_num
      linarith
    have h1 := Real.rpow_le_rpow (by positivity) h128 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 128)] at h1
    norm_num at h1
    exact h1
  have h_rpow_split : x ^ (3 / 4 : ℝ) / h = x ^ (1 / 4 : ℝ) := by
    dsimp [h]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos]
    norm_num
  have h_x14_mul : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = h := by
    dsimp [h]
    rw [← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]
    norm_num
  have h_x14_le : x ^ (1 / 4 : ℝ) ≤ h / 128 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
    calc x ^ (1 / 4 : ℝ) * 128 ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hx14_ge (by positivity)
      _ = h := h_x14_mul
  have h_err_div : ‖(((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)) / (h : ℂ)‖ ≤
      1 + (6290000 / 128 : ℝ) * h := by
    calc ‖(((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)) / (h : ℂ)‖
        = ‖((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)‖ / h := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
      _ ≤ (‖(psi1 y₂ : ℂ) - M_fun y₂‖ + ‖(psi1 y₁ : ℂ) - M_fun y₁‖) / h := by gcongr; exact norm_sub_le _ _
      _ ≤ (2 + 6290000 * x ^ (3 / 4 : ℝ)) / h := div_le_div_of_nonneg_right (by linarith [hb1, hb2]) hh_pos.le
      _ = 2 / h + 6290000 * (x ^ (3 / 4 : ℝ) / h) := by ring
      _ = 2 / h + 6290000 * x ^ (1 / 4 : ℝ) := by rw [h_rpow_split]
      _ ≤ 1 + 6290000 * (h / 128) := by
          have h2h : 2 / h ≤ 1 := (div_le_one hh_pos).2 hh_ge2
          linarith
      _ = 1 + (6290000 / 128 : ℝ) * h := by ring
  have hc₀_le : ‖c₀‖ ≤ 9 / 4 := norm_neg_logDeriv_zeta_zero_le
  have hlogx_ge : (19.404 : ℝ) ≤ Real.log x := by
    have h28 : Real.log ((2 : ℝ) ^ (28 : ℕ)) ≤ Real.log x :=
      Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at h28
    push_cast at h28
    linarith [Real.log_two_gt_d9]
  have hlogx_sq : (376.5 : ℝ) ≤ (Real.log x) ^ 2 := by
    have h1 : (19.404 : ℝ) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hlogx_ge 2
    linarith [show (376.5 : ℝ) ≤ (19.404 : ℝ) ^ 2 by norm_num]
  have h_const_bd : (1 + (6290000 / 128 : ℝ) * h) + ‖c₀‖ ≤ 131 * h * (Real.log x) ^ 2 := by
    have h1h : (13 / 4 : ℝ) ≤ (13 / 4 : ℝ) * h := by linarith
    have hsum_h : (1 + (6290000 / 128 : ℝ) * h) + ‖c₀‖ ≤ 49150 * h := by linarith
    calc (1 + (6290000 / 128 : ℝ) * h) + ‖c₀‖
        ≤ 49150 * h := hsum_h
      _ ≤ 131 * h * 376.5 := by linarith
      _ ≤ 131 * h * (Real.log x) ^ 2 := by gcongr
  have h_z_bd := zero_sum_diff_bound_explicit hRH hx hT_ge_sq hy₁ hy₁₂ hy₂_2x hdiff
  rw [show |(psi1 y₂ - psi1 y₁) / h - ((y₂ ^ 2 - y₁ ^ 2) / (2 * h))| =
      ‖(((psi1 y₂ - psi1 y₁) / h : ℝ) : ℂ) - (((y₂ ^ 2 - y₁ ^ 2) / (2 * h) : ℝ) : ℂ)‖ by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs], h_id_c]
  calc ‖(((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)) / (h : ℂ) + c₀ -
          ∑ ρ ∈ zetaNontrivialZerosUpTo T,
            (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / ((h : ℂ) * ρ * (ρ + 1))‖
      ≤ ‖(((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)) / (h : ℂ) + c₀‖ +
          ‖∑ ρ ∈ zetaNontrivialZerosUpTo T,
            (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / ((h : ℂ) * ρ * (ρ + 1))‖ :=
          norm_sub_le _ _
    _ ≤ (‖(((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)) / (h : ℂ)‖ + ‖c₀‖) +
          ‖∑ ρ ∈ zetaNontrivialZerosUpTo T,
            (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / ((h : ℂ) * ρ * (ρ + 1))‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ ((1 + (6290000 / 128 : ℝ) * h) + ‖c₀‖) + 850 * h * (Real.log x) ^ 2 := by
          gcongr
    _ ≤ 131 * h * (Real.log x) ^ 2 + 850 * h * (Real.log x) ^ 2 := by
          linarith [h_const_bd]
    _ = 981 * h * (Real.log x) ^ 2 := by ring

/-- Dyadic interval helper: on `[a, b]` with `2 ≤ a ≤ x ≤ b`, if `5.4 * √b ≤ 1000 * (log a)^2`,
    then `|ψ(x) - x| ≤ 1000 * √x * (log x)^2`. -/
private lemma psi_sub_id_le_on_Icc {a b x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hcheck : (5.4 : ℝ) * Real.sqrt b ≤ 1000 * (Real.log a) ^ 2) :
    |Chebyshev.psi x - x| ≤ 1000 * Real.sqrt x * (Real.log x) ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hlog4_lt : Real.log 4 < 1.388 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hpsi_le : Chebyshev.psi x ≤ 5.4 * x := by
    have h1 := Chebyshev.psi_le_const_mul_self hx0
    have h2 : Real.log 4 + 4 ≤ 5.4 := by linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hx0)
  have hdiff : |Chebyshev.psi x - x| ≤ 5.4 * x := by
    rw [abs_le]
    have hnn := Chebyshev.psi_nonneg x
    exact ⟨by linarith, by linarith⟩
  have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have hlog_sq : (Real.log a) ^ 2 ≤ (Real.log x) ^ 2 :=
    pow_le_pow_left₀ hloga_pos.le (Real.log_le_log (by linarith) hax) 2
  have hsqrt_le : Real.sqrt x ≤ Real.sqrt b := Real.sqrt_le_sqrt hxb
  calc |Chebyshev.psi x - x|
      ≤ 5.4 * x := hdiff
    _ = 5.4 * Real.sqrt x * Real.sqrt x := by rw [mul_assoc, Real.mul_self_sqrt hx0]
    _ ≤ 5.4 * Real.sqrt b * Real.sqrt x := by
        have h1 : 5.4 * Real.sqrt x ≤ 5.4 * Real.sqrt b := by gcongr
        linarith [mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg x)]
    _ ≤ (1000 * (Real.log a) ^ 2) * Real.sqrt x := mul_le_mul_of_nonneg_right hcheck (Real.sqrt_nonneg x)
    _ ≤ (1000 * (Real.log x) ^ 2) * Real.sqrt x := by gcongr
    _ = 1000 * Real.sqrt x * (Real.log x) ^ 2 := by ring

/-- Explicit small-range bound on `2 ≤ x < 2^28` using 4 dyadic subintervals. -/
private lemma psiBound_small_x_explicit {x : ℝ} (hx : 2 ≤ x) (hx_lt : x < (2 : ℝ) ^ (28 : ℕ)) :
    |Chebyshev.psi x - x| ≤ 1000 * Real.sqrt x * (Real.log x) ^ 2 := by
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  by_cases h1 : x ≤ (2 : ℝ) ^ (8 : ℕ)
  · refine psi_sub_id_le_on_Icc (a := 2) (b := (2 : ℝ) ^ (8 : ℕ)) le_rfl hx h1 ?_
    have hsq : Real.sqrt ((2 : ℝ) ^ (8 : ℕ)) = 16 := by
      rw [show (2 : ℝ) ^ (8 : ℕ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hl : (0.693 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hlog2_gt.le 2
    rw [hsq]; linarith
  · by_cases h2 : x ≤ (2 : ℝ) ^ (16 : ℕ)
    · refine psi_sub_id_le_on_Icc (a := (2 : ℝ) ^ (8 : ℕ)) (b := (2 : ℝ) ^ (16 : ℕ))
        (by norm_num) (le_of_not_ge h1) h2 ?_
      have hsq : Real.sqrt ((2 : ℝ) ^ (16 : ℕ)) = 256 := by
        rw [show (2 : ℝ) ^ (16 : ℕ) = 256 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hl1 : (5.544 : ℝ) ≤ Real.log ((2 : ℝ) ^ (8 : ℕ)) := by
        rw [Real.log_pow]; push_cast; linarith
      have hl : (5.544 : ℝ) ^ 2 ≤ (Real.log ((2 : ℝ) ^ (8 : ℕ))) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hl1 2
      rw [hsq]; linarith
    · by_cases h3 : x ≤ (2 : ℝ) ^ (24 : ℕ)
      · refine psi_sub_id_le_on_Icc (a := (2 : ℝ) ^ (16 : ℕ)) (b := (2 : ℝ) ^ (24 : ℕ))
          (by norm_num) (le_of_not_ge h2) h3 ?_
        have hsq : Real.sqrt ((2 : ℝ) ^ (24 : ℕ)) = 4096 := by
          rw [show (2 : ℝ) ^ (24 : ℕ) = 4096 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hl1 : (11.088 : ℝ) ≤ Real.log ((2 : ℝ) ^ (16 : ℕ)) := by
          rw [Real.log_pow]; push_cast; linarith
        have hl : (11.088 : ℝ) ^ 2 ≤ (Real.log ((2 : ℝ) ^ (16 : ℕ))) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hl1 2
        rw [hsq]; linarith
      · refine psi_sub_id_le_on_Icc (a := (2 : ℝ) ^ (24 : ℕ)) (b := (2 : ℝ) ^ (28 : ℕ))
          (by norm_num) (le_of_not_ge h3) hx_lt.le ?_
        have hsq : Real.sqrt ((2 : ℝ) ^ (28 : ℕ)) = 16384 := by
          rw [show (2 : ℝ) ^ (28 : ℕ) = 16384 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hl1 : (16.632 : ℝ) ≤ Real.log ((2 : ℝ) ^ (24 : ℕ)) := by
          rw [Real.log_pow]; push_cast; linarith
        have hl : (16.632 : ℝ) ^ 2 ≤ (Real.log ((2 : ℝ) ^ (24 : ℕ))) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hl1 2
        rw [hsq]; linarith

/-- Explicit von Koch sufficiency for Chebyshev's `ψ` (sorry-free, standard axioms only):
    If the Riemann Hypothesis holds, then `|ψ(x) - x| ≤ 1000 * √x * (log x)^2` for all `x ≥ 2`. -/
theorem psi_sub_id_le_explicit (hRH : RiemannHypothesis) :
    ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ 1000 * Real.sqrt x * (Real.log x) ^ 2 := by
  intro x hx
  by_cases hx_big : (2 : ℝ) ^ (28 : ℕ) ≤ x
  · let h : ℝ := Real.sqrt x
    have hx4 : 4 ≤ x := le_trans (by norm_num) hx_big
    have hx_pos : 0 < x := by linarith
    have hh2 : 2 ≤ h := two_le_sqrt_of_four_le hx4
    have hh_pos : 0 < h := by linarith
    have hh_le_half : h ≤ x / 2 := by
      calc h = (h * 2) / 2 := by ring
        _ ≤ (h * h) / 2 := by gcongr
        _ = x / 2 := by rw [Real.mul_self_sqrt hx_pos.le]
    let k : ℕ := max 2 (Nat.ceil (6500000 * (x + h) ^ (3 : ℕ)))
    have hk2 : 2 ≤ k := le_max_left _ _
    have hk_ceil : (Nat.ceil (6500000 * (x + h) ^ (3 : ℕ)) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (6500000 * (x + h) ^ (3 : ℕ)))
    obtain ⟨T, hT_mem, _, h_ref⟩ := psi1_explicit_formula_refined hk2
    have hT_big : 6500000 * (x + h) ^ 3 ≤ T :=
      le_trans (le_trans (Nat.le_ceil _) hk_ceil) hT_mem.1
    have h_fwd := psi1_diff_quotient_bound_explicit (y₁ := x) (y₂ := x + h) hRH hx_big hT_big h_ref
      (by linarith) (by linarith) le_rfl (by ring)
    have h_bwd := psi1_diff_quotient_bound_explicit (y₁ := x - h) (y₂ := x) hRH hx_big hT_big h_ref
      (by linarith) (by linarith) (by linarith) (by ring)
    have h_fwd_main : ((x + h) ^ 2 - x ^ 2) / (2 * h) = x + h / 2 := by field_simp [hh_pos.ne']; ring
    have h_bwd_main : (x ^ 2 - (x - h) ^ 2) / (2 * h) = x - h / 2 := by field_simp [hh_pos.ne']; ring
    rw [h_fwd_main] at h_fwd; rw [h_bwd_main] at h_bwd
    have hsand := psi1_monotonicity_sandwich (x := x) hh_pos
    have h1_le_log4 : 1 ≤ Real.log 4 := by rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
    have h_1_le_sq : 1 ≤ (Real.log x) ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_trans h1_le_log4 (Real.log_le_log (by norm_num) hx4)) 2
    have hh_half_bd : h / 2 ≤ (1 / 2 : ℝ) * h * (Real.log x) ^ 2 := by
      calc h / 2 = (1 / 2 : ℝ) * h * 1 := by ring
        _ ≤ (1 / 2 : ℝ) * h * (Real.log x) ^ 2 := by gcongr
    have h_upper : Chebyshev.psi x - x ≤ 1000 * h * (Real.log x) ^ 2 := by
      have h1 := le_trans (le_abs_self _) h_fwd
      have hnn : 0 ≤ h * (Real.log x) ^ 2 := by positivity
      linarith [hsand.2]
    have h_lower : x - Chebyshev.psi x ≤ 1000 * h * (Real.log x) ^ 2 := by
      have h1 := le_trans (neg_le_abs _) h_bwd
      have hnn : 0 ≤ h * (Real.log x) ^ 2 := by positivity
      linarith [hsand.1]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact psiBound_small_x_explicit hx (not_le.1 hx_big)

/-- Explicit von Koch sufficiency for Chebyshev's `θ` (sorry-free, standard axioms only):
    If the Riemann Hypothesis holds, then `|θ(x) - x| ≤ 1003 * √x * (log x)^2` for all `x ≥ 2`. -/
theorem theta_sub_id_le_explicit (hRH : RiemannHypothesis) :
    ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ 1003 * Real.sqrt x * (Real.log x) ^ 2 := by
  intro x hx
  have h1 := theta_sub_id_le_of_psi_le (psi_sub_id_le_explicit hRH) hx
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcoef : (1000 : ℝ) + 2 / Real.log 2 ≤ 1003 := by
    have hdiv : 2 / Real.log 2 ≤ 2 / (0.693 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog2_gt.le
    linarith
  have hfac_nn : 0 ≤ Real.sqrt x * (Real.log x) ^ 2 := by positivity
  calc |Chebyshev.theta x - x|
      ≤ (1000 + 2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := h1
    _ = (1000 + 2 / Real.log 2) * (Real.sqrt x * (Real.log x) ^ 2) := by ring
    _ ≤ 1003 * (Real.sqrt x * (Real.log x) ^ 2) := mul_le_mul_of_nonneg_right hcoef hfac_nn
    _ = 1003 * Real.sqrt x * (Real.log x) ^ 2 := by ring

/-- Explicit von Koch sufficiency for `π(x) - Li(x)` (sorry-free, standard axioms only):
    If the Riemann Hypothesis holds, then `|π(x) - Li(x)| ≤ 4000 * √x * log x` for all `x ≥ 2`. -/
theorem piReal_sub_Li_le_explicit (hRH : RiemannHypothesis) :
    ∀ x : ℝ, 2 ≤ x → |piReal x - Li x| ≤ 4000 * Real.sqrt x * Real.log x := by
  intro x hx
  have h1 := piReal_sub_Li_le_of_theta_le (by norm_num : (0 : ℝ) ≤ 1003) (theta_sub_id_le_explicit hRH) hx
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcoef : (1003 : ℝ) + 2 * 1003 / Real.log 2 + Real.sqrt 2 / (Real.log 2) ^ 2 ≤ 4000 := by
    have hdiv1 : 2 * (1003 : ℝ) / Real.log 2 ≤ 2 * 1003 / (0.693 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog2_gt.le
    have hsq : (0.693 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hlog2_gt.le 2
    have hdiv2 : Real.sqrt 2 / (Real.log 2) ^ 2 ≤ (1.415 : ℝ) / (0.693 : ℝ) ^ 2 :=
      div_le_div₀ (by norm_num) sqrt_two_lt.le (by norm_num) hsq
    linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hfac_nn : 0 ≤ Real.sqrt x * Real.log x := mul_nonneg (Real.sqrt_nonneg x) hlogx_nn
  calc |piReal x - Li x|
      ≤ (1003 + 2 * 1003 / Real.log 2 + Real.sqrt 2 / (Real.log 2) ^ 2) * Real.sqrt x * Real.log x := h1
    _ = (1003 + 2 * 1003 / Real.log 2 + Real.sqrt 2 / (Real.log 2) ^ 2) * (Real.sqrt x * Real.log x) := by ring
    _ ≤ 4000 * (Real.sqrt x * Real.log x) := mul_le_mul_of_nonneg_right hcoef hfac_nn
    _ = 4000 * Real.sqrt x * Real.log x := by ring

/-- Von Koch's sufficiency theorem for Chebyshev's `ψ` (sorry-free, standard axioms only):
    If the Riemann Hypothesis holds, then `|ψ(x) - x| ≤ M * √x * (log x)^2` for all `x ≥ 2`. -/
theorem psiBound_of_riemannHypothesis (hRH : RiemannHypothesis) : PsiBound :=
  ⟨1000, by norm_num, psi_sub_id_le_explicit hRH⟩

/-- Von Koch's sufficiency theorem for `π(x) - Li(x)` (sorry-free, standard axioms only):
    If the Riemann Hypothesis holds, then `|π(x) - Li(x)| ≤ C * √x * log x` for all `x ≥ 2`. -/
theorem kochBound_of_riemannHypothesis (hRH : RiemannHypothesis) : KochBound :=
  ⟨4000, by norm_num, piReal_sub_Li_le_explicit hRH⟩

end VonKoch
