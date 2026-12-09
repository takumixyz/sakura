module

public import VonKoch.Defs
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Real MeasureTheory intervalIntegral Finset
open scoped Topology

namespace VonKoch

/-- General Abel partial summation for step functions `A(t) = ∑ n ∈ Icc 2 ⌊t⌋₊, a n`,
    rebased on Mathlib's `sum_mul_eq_sub_integral_mul₁`. -/
theorem abel_summation_Icc (a : ℕ → ℝ) {x : ℝ} (hx : 2 ≤ x) (f f' : ℝ → ℝ)
    (hf : ∀ t ∈ Set.uIcc 2 x, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.uIcc 2 x)) :
    ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * f (n : ℝ) =
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n) * f x -
        ∫ t in (2 : ℝ)..x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * f' t := by
  let c : ℕ → ℝ := fun n => if 2 ≤ n then a n else 0
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  have huIcc : Set.uIcc (2 : ℝ) x = Set.Icc (2 : ℝ) x := Set.uIcc_of_le hx
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ f t :=
    fun t ht => (hf t (huIcc ▸ ht)).differentiableAt
  have hderiv_eq : Set.EqOn (deriv f) f' (Set.uIcc (2 : ℝ) x) :=
    fun t ht => (hf t ht).deriv
  have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) x) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp
      (hf'.congr hderiv_eq).intervalIntegrable
  have h := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x hf_diff hf_int
  have hsum_tail : ∀ (g : ℕ → ℝ) (N : ℕ),
      (∑ k ∈ Finset.Icc 0 N, if 2 ≤ k then g k else 0) = ∑ k ∈ Finset.Icc 2 N, g k := by
    intro g N
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hc_sum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = ∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n :=
    fun t => hsum_tail a ⌊t⌋₊
  have hLHS : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f (k : ℝ) * c k =
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * f (n : ℝ) := by
    calc ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f (k : ℝ) * c k
        = ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, if 2 ≤ k then a k * f (k : ℝ) else 0 := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          dsimp only [c]
          split_ifs <;> ring
      _ = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * f (n : ℝ) :=
          hsum_tail (fun n => a n * f (n : ℝ)) ⌊x⌋₊
  have hInt : ∫ t in Set.Ioc (2 : ℝ) x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      ∫ t in (2 : ℝ)..x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * f' t := by
    rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [hderiv_eq ht, hc_sum t, mul_comm]
  rw [hLHS, hc_sum x, hInt] at h
  rw [h, mul_comm (f x)]

/-- Monotonicity of the real-valued prime counting function `π(x)`. -/
lemma monotone_piReal : Monotone piReal := by
  intro a b hab
  unfold piReal
  exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono hab)

private lemma continuousOn_mul_log_sq_inv {x : ℝ} (hx : 2 ≤ x) :
    ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (Set.uIcc 2 x) := by
  rw [Set.uIcc_of_le hx]
  refine ContinuousOn.inv₀ ?_ ?_
  · exact continuousOn_id.mul ((Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).pow 2)
  · intro t ht
    exact mul_ne_zero (ne_of_gt (by linarith [ht.1]))
      (pow_ne_zero 2 (ne_of_gt (Real.log_pos (by linarith [ht.1]))))

private lemma continuousOn_inv_id {x : ℝ} (hx : 2 ≤ x) :
    ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 2 x) := by
  rw [Set.uIcc_of_le hx]
  exact continuousOn_inv₀.mono (fun t ht => ne_of_gt (by linarith [ht.1]))

/-- Interval integrability of `t ↦ θ(t) / (t * (log t)^2)` on `[2, x]` for `2 ≤ x`. -/
lemma intervalIntegrable_theta_div {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => Chebyshev.theta t / (t * (Real.log t) ^ 2)) volume 2 x := by
  have hmono : IntervalIntegrable Chebyshev.theta volume 2 x :=
    Chebyshev.theta_mono.intervalIntegrable
  simpa [div_eq_mul_inv] using hmono.mul_continuousOn (continuousOn_mul_log_sq_inv hx)

/-- Interval integrability of `t ↦ π(t) / t` on `[2, x]` for `2 ≤ x`. -/
lemma intervalIntegrable_piReal_div {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => piReal t / t) volume 2 x := by
  have hmono : IntervalIntegrable piReal volume 2 x := monotone_piReal.intervalIntegrable
  simpa [div_eq_mul_inv] using hmono.mul_continuousOn (continuousOn_inv_id hx)

/-- Expresses `π(x)` in terms of `θ(x)` and `∫ t in 2..x, θ(t) / (t * (log t)^2)`,
    rebased on Mathlib's `Chebyshev.primeCounting_eq_theta_div_log_add_integral`. -/
lemma piReal_eq_theta_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    piReal x = Chebyshev.theta x / Real.log x +
      ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (Real.log t) ^ 2) := by
  unfold piReal
  exact Chebyshev.primeCounting_eq_theta_div_log_add_integral hx

/-- Expresses `θ(x)` in terms of `π(x)` and `∫ t in 2..x, π(t) / t`,
    rebased on Mathlib's `Chebyshev.theta_eq_primeCounting_mul_log_sub_integral`. -/
lemma theta_eq_piReal_mul_log_sub_integral {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.theta x = piReal x * Real.log x - ∫ t in (2 : ℝ)..x, piReal t / t := by
  simp only [piReal]
  exact Chebyshev.theta_eq_primeCounting_mul_log_sub_integral hx

private lemma continuousOn_inv_log_sq {x : ℝ} (hx : 2 ≤ x) :
    ContinuousOn (fun t : ℝ => ((Real.log t) ^ 2)⁻¹) (Set.uIcc 2 x) := by
  rw [Set.uIcc_of_le hx]
  refine ContinuousOn.inv₀ ((Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).pow 2) ?_
  intro t ht
  exact pow_ne_zero 2 (ne_of_gt (Real.log_pos (by linarith [ht.1])))

/-- Integration by parts identity for `Li(x)` on `[2, x]`. -/
lemma Li_eq_div_log_sub_add_integral {x : ℝ} (hx : 2 ≤ x) :
    Li x = x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹ := by
  let F : ℝ → ℝ := fun t => t / Real.log t
  let F' : ℝ → ℝ := fun t => (Real.log t)⁻¹ - ((Real.log t) ^ 2)⁻¹
  have hF : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt F (F' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
    have hd := (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) hlog0
    refine hd.congr_deriv ?_
    dsimp only [F', id_eq]
    field_simp [ht0, hlog0]
  have h1 : IntervalIntegrable (fun t => (Real.log t)⁻¹) volume 2 x :=
    (continuousOn_inv_log (by norm_num : (1 : ℝ) < 2) hx).intervalIntegrable
  have h2 : IntervalIntegrable (fun t => ((Real.log t) ^ 2)⁻¹) volume 2 x :=
    (continuousOn_inv_log_sq hx).intervalIntegrable
  have hF' : ContinuousOn F' (Set.uIcc (2 : ℝ) x) :=
    (continuousOn_inv_log (by norm_num : (1 : ℝ) < 2) hx).sub (continuousOn_inv_log_sq hx)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hF'.intervalIntegrable
  have hsub := intervalIntegral.integral_sub h1 h2
  have heq : ∫ t in (2 : ℝ)..x, F' t = Li x - ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹ := hsub
  simp only [F] at hFTC
  linarith [hFTC, heq]

/-- Expresses `x - 2` via `Li(x) * log x - ∫ t in 2..x, Li(t) / t`. -/
lemma sub_two_eq_Li_mul_log_sub_integral {x : ℝ} (hx : 2 ≤ x) :
    x - 2 = Li x * Real.log x - ∫ t in (2 : ℝ)..x, Li t / t := by
  let G : ℝ → ℝ := fun t => Li t * Real.log t - t
  have hG : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt G (Li t / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
    have h1 := ((hasDerivAt_Li ht1).mul (Real.hasDerivAt_log ht0)).sub (hasDerivAt_id t)
    refine h1.congr_deriv ?_
    rw [inv_mul_cancel₀ hlog0]
    ring
  have hLi_cont : ContinuousOn Li (Set.uIcc (2 : ℝ) x) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact (hasDerivAt_Li (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hG'_cont : ContinuousOn (fun t => Li t / t) (Set.uIcc (2 : ℝ) x) := by
    refine hLi_cont.div continuousOn_id ?_
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact ne_of_gt (by linarith [ht.1])
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hG'_cont.intervalIntegrable
  simp only [G, Li_two, zero_mul, zero_sub] at hFTC
  linarith [hFTC]

/-- Exact Abel-summation identity for `π(x) - Li(x)` in terms of `θ(t) - t`. -/
lemma piReal_sub_Li_eq {x : ℝ} (hx : 2 ≤ x) :
    piReal x - Li x =
      (Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
        ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2) := by
  have h1 := piReal_eq_theta_div_log_add_integral hx
  have h2 := Li_eq_div_log_sub_add_integral hx
  have hInt1 : IntervalIntegrable (fun t => Chebyshev.theta t / (t * (Real.log t) ^ 2)) volume 2 x :=
    intervalIntegrable_theta_div hx
  have hInt2 : IntervalIntegrable (fun t => t / (t * (Real.log t) ^ 2)) volume 2 x := by
    simpa [Pi.mul_def, div_eq_mul_inv] using
      (continuousOn_id.mul (continuousOn_mul_log_sq_inv hx)).intervalIntegrable
  have hInt2' : ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹ =
      ∫ t in (2 : ℝ)..x, t / (t * (Real.log t) ^ 2) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  have hsub := intervalIntegral.integral_sub hInt1 hInt2
  have hcongr : ∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * (Real.log t) ^ 2) - t / (t * (Real.log t) ^ 2)) =
      ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    ring
  rw [hInt2'] at h2
  rw [h1, h2]
  have hmain : Chebyshev.theta x / Real.log x - x / Real.log x = (Chebyshev.theta x - x) / Real.log x := by ring
  linarith [hsub, hcongr, hmain]

/-- Exact Abel-summation identity for `θ(x) - x` in terms of `π(t) - Li(t)`. -/
lemma theta_sub_id_eq {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.theta x - x =
      -2 + (piReal x - Li x) * Real.log x - ∫ t in (2 : ℝ)..x, (piReal t - Li t) / t := by
  have h1 := theta_eq_piReal_mul_log_sub_integral hx
  have h2 := sub_two_eq_Li_mul_log_sub_integral hx
  have hInt1 : IntervalIntegrable (fun t => piReal t / t) volume 2 x :=
    intervalIntegrable_piReal_div hx
  have hInt2 : IntervalIntegrable (fun t => Li t / t) volume 2 x := by
    have hLi_cont : ContinuousOn Li (Set.uIcc (2 : ℝ) x) := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact (hasDerivAt_Li (by linarith [ht.1])).continuousAt.continuousWithinAt
    refine (hLi_cont.div continuousOn_id ?_).intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    dsimp
    exact ne_of_gt (by linarith [ht.1])
  have hsub := intervalIntegral.integral_sub hInt1 hInt2
  have hcongr : ∫ t in (2 : ℝ)..x, (piReal t / t - Li t / t) =
      ∫ t in (2 : ℝ)..x, (piReal t - Li t) / t := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    ring
  linarith [h1, h2, hsub, hcongr]

private lemma two_sqrt_mul_log_le {x : ℝ} (hx : 2 ≤ x) :
    2 * Real.sqrt x * Real.log x ≤ (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hle : 2 ≤ (2 / Real.log 2) * Real.log x := by
    calc (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (2 / Real.log 2) * Real.log x := mul_le_mul_of_nonneg_left hlogx (by positivity)
  calc 2 * Real.sqrt x * Real.log x
      = 2 * (Real.sqrt x * Real.log x) := by ring
    _ ≤ ((2 / Real.log 2) * Real.log x) * (Real.sqrt x * Real.log x) :=
        mul_le_mul_of_nonneg_right hle (mul_nonneg hsqrt_nonneg (le_trans (le_of_lt hlog2) hlogx))
    _ = (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by ring

/-- Quantitative transfer from an explicit bound on `|ψ(x) - x|` to `|θ(x) - x|`. -/
theorem theta_sub_id_le_of_psi_le {M : ℝ}
    (hbound : ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ M * Real.sqrt x * (Real.log x) ^ 2)
    {x : ℝ} (hx : 2 ≤ x) :
    |Chebyshev.theta x - x| ≤ (M + 2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)
  calc |Chebyshev.theta x - x|
      = |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)| := by congr 1; ring
    _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
    _ ≤ M * Real.sqrt x * (Real.log x) ^ 2 + 2 * Real.sqrt x * Real.log x :=
        add_le_add (hbound x hx) hdiff
    _ ≤ M * Real.sqrt x * (Real.log x) ^ 2 + (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 :=
        add_le_add le_rfl (two_sqrt_mul_log_le hx)
    _ = (M + 2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by ring

/-- Derives `ThetaBound` from `PsiBound` using Chebyshev's elementary `|ψ - θ|` bound. -/
theorem thetaBound_of_psiBound (hψ : PsiBound) : ThetaBound := by
  rcases hψ with ⟨M, hM, hbound⟩
  exact ⟨M + 2 / Real.log 2, by positivity, fun _ hx => theta_sub_id_le_of_psi_le hbound hx⟩

/-- Derives `PsiBound` from `ThetaBound` using Chebyshev's elementary `|ψ - θ|` bound. -/
theorem psiBound_of_thetaBound (hθ : ThetaBound) : PsiBound := by
  rcases hθ with ⟨K, hK, hbound⟩
  refine ⟨K + 2 / Real.log 2, by positivity, fun x hx => ?_⟩
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)
  calc |Chebyshev.psi x - x|
      = |(Chebyshev.theta x - x) + (Chebyshev.psi x - Chebyshev.theta x)| := by congr 1; ring
    _ ≤ |Chebyshev.theta x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_add_le _ _
    _ ≤ K * Real.sqrt x * (Real.log x) ^ 2 + 2 * Real.sqrt x * Real.log x :=
        add_le_add (hbound x hx) hdiff
    _ ≤ K * Real.sqrt x * (Real.log x) ^ 2 + (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 :=
        add_le_add le_rfl (two_sqrt_mul_log_le hx)
    _ = (K + 2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by ring

private lemma integral_rpow_neg_half {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, t ^ (-(1 / 2 : ℝ)) = 2 * (Real.sqrt x - Real.sqrt 2) := by
  let F : ℝ → ℝ := fun t => 2 * Real.sqrt t
  have hF : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt F (t ^ (-(1 / 2 : ℝ))) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have htpos : 0 < t := by linarith [ht.1]
    have hd := (Real.hasDerivAt_sqrt ht0).const_mul (2 : ℝ)
    convert hd using 1
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (le_of_lt htpos)]
    have hpow : t ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos htpos _)
    field_simp
  have hF' : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.uIcc (2 : ℝ) x) := by
    rw [Set.uIcc_of_le hx]
    exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt (by linarith [ht.1])))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hF'.intervalIntegrable
  simpa [F, mul_sub] using hFTC

/-- Quantitative transfer from an explicit bound on `|θ(x) - x|` to `|π(x) - Li(x)|`
    via Abel summation (`piReal_sub_Li_eq`). -/
theorem piReal_sub_Li_le_of_theta_le {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2)
    {x : ℝ} (hx : 2 ≤ x) :
    |piReal x - Li x| ≤
      (K + 2 * K / Real.log 2 + Real.sqrt 2 / (Real.log 2) ^ 2) * Real.sqrt x * Real.log x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx
  have hsqrt_le : Real.sqrt 2 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  rw [piReal_sub_Li_eq hx]
  have hterm1 : |(Chebyshev.theta x - x) / Real.log x| ≤ K * Real.sqrt x * Real.log x := by
    rw [abs_div, abs_of_pos hlogx_pos, div_le_iff₀ hlogx_pos]
    calc |Chebyshev.theta x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2 := hbound x hx
      _ = K * Real.sqrt x * Real.log x * Real.log x := by ring
  have hInt_norm : IntervalIntegrable (fun t => |(Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)|) volume 2 x := by
    have hInt_num : IntervalIntegrable (fun t => Chebyshev.theta t - t) volume 2 x :=
      Chebyshev.theta_mono.intervalIntegrable.sub continuousOn_id.intervalIntegrable
    have hInt_all : IntervalIntegrable (fun t => (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)) volume 2 x := by
      simpa [div_eq_mul_inv] using hInt_num.mul_continuousOn (continuousOn_mul_log_sq_inv hx)
    exact hInt_all.abs
  have hInt_rhs : IntervalIntegrable (fun t : ℝ => K * t ^ (-(1 / 2 : ℝ))) volume 2 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx]
    exact ContinuousOn.const_mul (ContinuousOn.rpow_const continuousOn_id
      (fun t ht => Or.inl (ne_of_gt (by dsimp; linarith [ht.1])))) K
  have hterm2 : |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| ≤
      2 * K * Real.sqrt x := by
    calc |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)|
        ≤ ∫ t in (2 : ℝ)..x, |(Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ t in (2 : ℝ)..x, K * t ^ (-(1 / 2 : ℝ)) := by
          refine intervalIntegral.integral_mono_on hx hInt_norm hInt_rhs (fun t ht => ?_)
          have ht2 : 2 ≤ t := ht.1
          have ht_pos : 0 < t := by linarith
          have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
          rw [abs_div, abs_of_pos (mul_pos ht_pos (pow_pos hlogt_pos 2))]
          rw [div_le_iff₀ (mul_pos ht_pos (pow_pos hlogt_pos 2))]
          calc |Chebyshev.theta t - t|
              ≤ K * Real.sqrt t * (Real.log t) ^ 2 := hbound t ht2
            _ = K * t ^ (1 / 2 : ℝ) * (Real.log t) ^ 2 := by rw [Real.sqrt_eq_rpow]
            _ = K * t ^ (-(1 / 2 : ℝ)) * (t * (Real.log t) ^ 2) := by
                have : t ^ (-(1 / 2 : ℝ)) * t = t ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_add_one (ne_of_gt ht_pos)]
                  norm_num
                calc K * t ^ (1 / 2 : ℝ) * (Real.log t) ^ 2
                    = K * (t ^ (-(1 / 2 : ℝ)) * t) * (Real.log t) ^ 2 := by rw [this]
                  _ = K * t ^ (-(1 / 2 : ℝ)) * (t * (Real.log t) ^ 2) := by ring
      _ = K * (2 * (Real.sqrt x - Real.sqrt 2)) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow_neg_half hx]
      _ ≤ 2 * K * Real.sqrt x := by
          have hsqrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
          have hsub : Real.sqrt x - Real.sqrt 2 ≤ Real.sqrt x := by linarith
          calc K * (2 * (Real.sqrt x - Real.sqrt 2))
              ≤ K * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left (by linarith) hK
            _ = 2 * K * Real.sqrt x := by ring
  have hterm2' : 2 * K * Real.sqrt x ≤ (2 * K / Real.log 2) * Real.sqrt x * Real.log x := by
    have h1 : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).2 hlogx
    calc 2 * K * Real.sqrt x
        = 2 * K * Real.sqrt x * 1 := by ring
      _ ≤ 2 * K * Real.sqrt x * (Real.log x / Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * K / Real.log 2) * Real.sqrt x * Real.log x := by ring
  have hconst : |2 / Real.log 2| ≤ (Real.sqrt 2 / (Real.log 2) ^ 2) * Real.sqrt x * Real.log x := by
    rw [abs_of_pos (by positivity)]
    have hprod : Real.sqrt 2 * Real.log 2 ≤ Real.sqrt x * Real.log x :=
      mul_le_mul hsqrt_le hlogx (le_of_lt hlog2) (Real.sqrt_nonneg x)
    calc 2 / Real.log 2
        = (Real.sqrt 2 / (Real.log 2) ^ 2) * (Real.sqrt 2 * Real.log 2) := by
          field_simp
          rw [Real.sq_sqrt (by norm_num)]
      _ ≤ (Real.sqrt 2 / (Real.log 2) ^ 2) * (Real.sqrt x * Real.log x) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (Real.sqrt 2 / (Real.log 2) ^ 2) * Real.sqrt x * Real.log x := by ring
  calc |(Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
          ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)|
      ≤ |(Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2| +
          |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| := abs_add_le _ _
    _ ≤ (|(Chebyshev.theta x - x) / Real.log x| + |2 / Real.log 2|) +
          |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| := by
          gcongr
          exact abs_add_le _ _
    _ ≤ K * Real.sqrt x * Real.log x + (Real.sqrt 2 / (Real.log 2) ^ 2) * Real.sqrt x * Real.log x +
          (2 * K / Real.log 2) * Real.sqrt x * Real.log x :=
          add_le_add (add_le_add hterm1 hconst) (le_trans hterm2 hterm2')
    _ = (K + 2 * K / Real.log 2 + Real.sqrt 2 / (Real.log 2) ^ 2) * Real.sqrt x * Real.log x := by ring

/-- Derives `KochBound` from `ThetaBound` via Abel summation (`piReal_sub_Li_eq`). -/
theorem kochBound_of_thetaBound (hθ : ThetaBound) : KochBound := by
  rcases hθ with ⟨K, hK, hbound⟩
  exact ⟨K + 2 * K / Real.log 2 + Real.sqrt 2 / (Real.log 2) ^ 2, by positivity,
    fun _ hx => piReal_sub_Li_le_of_theta_le hK.le hbound hx⟩

/-- Derives `ThetaBound` from `KochBound` via Abel summation (`theta_sub_id_eq`). -/
theorem thetaBound_of_kochBound (hK : KochBound) : ThetaBound := by
  rcases hK with ⟨C, hC, hbound⟩
  refine ⟨C + 2 * C / Real.log 2 + Real.sqrt 2 / (Real.log 2) ^ 2, by positivity, fun x hx => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx
  have hsqrt_le : Real.sqrt 2 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  rw [theta_sub_id_eq hx]
  have hterm1 : |(piReal x - Li x) * Real.log x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
    rw [abs_mul, abs_of_pos hlogx_pos]
    calc |piReal x - Li x| * Real.log x
        ≤ (C * Real.sqrt x * Real.log x) * Real.log x :=
          mul_le_mul_of_nonneg_right (hbound x hx) (le_of_lt hlogx_pos)
      _ = C * Real.sqrt x * (Real.log x) ^ 2 := by ring
  have hInt_norm : IntervalIntegrable (fun t => |(piReal t - Li t) / t|) volume 2 x := by
    have hLi_cont : ContinuousOn Li (Set.uIcc (2 : ℝ) x) := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact (hasDerivAt_Li (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hInt_all : IntervalIntegrable (fun t => (piReal t - Li t) / t) volume 2 x := by
      have h1 := intervalIntegrable_piReal_div hx
      have h2 : IntervalIntegrable (fun t => Li t / t) volume 2 x := by
        refine (hLi_cont.div continuousOn_id ?_).intervalIntegrable
        intro t ht; rw [Set.uIcc_of_le hx] at ht; dsimp; exact ne_of_gt (by linarith [ht.1])
      have hsub := h1.sub h2
      refine hsub.congr (fun t _ => ?_)
      simp [sub_div]
    exact hInt_all.abs
  have hInt_rhs : IntervalIntegrable (fun t : ℝ => (C * Real.log x) * t ^ (-(1 / 2 : ℝ))) volume 2 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx]
    exact ContinuousOn.const_mul (ContinuousOn.rpow_const continuousOn_id
      (fun t ht => Or.inl (ne_of_gt (by dsimp; linarith [ht.1])))) (C * Real.log x)
  have hterm2 : |∫ t in (2 : ℝ)..x, (piReal t - Li t) / t| ≤ 2 * C * Real.sqrt x * Real.log x := by
    calc |∫ t in (2 : ℝ)..x, (piReal t - Li t) / t|
        ≤ ∫ t in (2 : ℝ)..x, |(piReal t - Li t) / t| :=
          intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ t in (2 : ℝ)..x, (C * Real.log x) * t ^ (-(1 / 2 : ℝ)) := by
          refine intervalIntegral.integral_mono_on hx hInt_norm hInt_rhs (fun t ht => ?_)
          have ht2 : 2 ≤ t := ht.1
          have htx : t ≤ x := ht.2
          have ht_pos : 0 < t := by linarith
          have hlogt_le : Real.log t ≤ Real.log x := Real.log_le_log ht_pos htx
          rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
          calc |piReal t - Li t|
              ≤ C * Real.sqrt t * Real.log t := hbound t ht2
            _ ≤ C * Real.sqrt t * Real.log x :=
                mul_le_mul_of_nonneg_left hlogt_le (mul_nonneg (le_of_lt hC) (Real.sqrt_nonneg t))
            _ = (C * Real.log x) * t ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]; ring
            _ = (C * Real.log x) * t ^ (-(1 / 2 : ℝ)) * t := by
                have : t ^ (-(1 / 2 : ℝ)) * t = t ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_add_one (ne_of_gt ht_pos)]
                  norm_num
                calc (C * Real.log x) * t ^ (1 / 2 : ℝ)
                    = (C * Real.log x) * (t ^ (-(1 / 2 : ℝ)) * t) := by rw [this]
                  _ = (C * Real.log x) * t ^ (-(1 / 2 : ℝ)) * t := by ring
      _ = (C * Real.log x) * (2 * (Real.sqrt x - Real.sqrt 2)) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow_neg_half hx]
      _ ≤ 2 * C * Real.sqrt x * Real.log x := by
          have h1 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
          have h2 : 0 ≤ C * Real.log x := mul_nonneg (le_of_lt hC) (le_of_lt hlogx_pos)
          have h3 : Real.sqrt x - Real.sqrt 2 ≤ Real.sqrt x := by linarith
          calc (C * Real.log x) * (2 * (Real.sqrt x - Real.sqrt 2))
              ≤ (C * Real.log x) * (2 * Real.sqrt x) :=
                mul_le_mul_of_nonneg_left (by linarith) h2
            _ = 2 * C * Real.sqrt x * Real.log x := by ring
  have hterm2' : 2 * C * Real.sqrt x * Real.log x ≤ (2 * C / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).2 hlogx
    calc 2 * C * Real.sqrt x * Real.log x
        = 2 * C * Real.sqrt x * Real.log x * 1 := by ring
      _ ≤ 2 * C * Real.sqrt x * Real.log x * (Real.log x / Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * C / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by ring
  have hconst : |(-2 : ℝ)| ≤ (Real.sqrt 2 / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log x) ^ 2 := by
    norm_num
    have hprod : Real.sqrt 2 * (Real.log 2) ^ 2 ≤ Real.sqrt x * (Real.log x) ^ 2 :=
      mul_le_mul hsqrt_le (pow_le_pow_left₀ (le_of_lt hlog2) hlogx 2) (by positivity) (Real.sqrt_nonneg x)
    calc (2 : ℝ)
        = (Real.sqrt 2 / (Real.log 2) ^ 2) * (Real.sqrt 2 * (Real.log 2) ^ 2) := by
          field_simp
          rw [Real.sq_sqrt (by norm_num)]
      _ ≤ (Real.sqrt 2 / (Real.log 2) ^ 2) * (Real.sqrt x * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (Real.sqrt 2 / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log x) ^ 2 := by ring
  calc |-2 + (piReal x - Li x) * Real.log x - ∫ t in (2 : ℝ)..x, (piReal t - Li t) / t|
      ≤ |-2 + (piReal x - Li x) * Real.log x| + |∫ t in (2 : ℝ)..x, (piReal t - Li t) / t| :=
        abs_sub _ _
    _ ≤ (|(-2 : ℝ)| + |(piReal x - Li x) * Real.log x|) + |∫ t in (2 : ℝ)..x, (piReal t - Li t) / t| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ (Real.sqrt 2 / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log x) ^ 2 +
          C * Real.sqrt x * (Real.log x) ^ 2 + (2 * C / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 :=
        add_le_add (add_le_add hconst hterm1) (le_trans hterm2 hterm2')
    _ = (C + 2 * C / Real.log 2 + Real.sqrt 2 / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log x) ^ 2 := by ring

/-- Bidirectional equivalence between `PsiBound` and `ThetaBound`. -/
theorem psiBound_iff_thetaBound : PsiBound ↔ ThetaBound :=
  ⟨thetaBound_of_psiBound, psiBound_of_thetaBound⟩

/-- Bidirectional equivalence between `ThetaBound` and `KochBound`. -/
theorem thetaBound_iff_kochBound : ThetaBound ↔ KochBound :=
  ⟨kochBound_of_thetaBound, thetaBound_of_kochBound⟩

/-- Bidirectional equivalence between `PsiBound` and `KochBound`. -/
theorem psiBound_iff_kochBound : PsiBound ↔ KochBound :=
  psiBound_iff_thetaBound.trans thetaBound_iff_kochBound

end VonKoch
