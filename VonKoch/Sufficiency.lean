module

public import VonKoch.AbelSummation
public import VonKoch.EulerMaclaurinZeta
public import VonKoch.RectResidue
public import VonKoch.SmoothedPerron
public import VonKoch.ZeroCountAndLogDeriv

@[expose] public section

open Real Complex MeasureTheory intervalIntegral Finset Filter
open scoped Topology

namespace VonKoch

/-!
### Section 1: Unconditional Stieltjes summation over nontrivial zeros of `ζ(s)`
-/

/-- Positive-imaginary-part nontrivial zeros up to height `T`. -/
noncomputable def posZeros (T : ℝ) : Finset ℂ :=
  (zetaNontrivialZerosUpTo T).filter (fun ρ => 0 < ρ.im)

/-- Positive-imaginary-part nontrivial zeros with `2 < Im(ρ) ≤ T`. -/
noncomputable def posZerosGtTwo (T : ℝ) : Finset ℂ :=
  (posZeros T).filter (fun ρ => 2 < ρ.im)

/-- Zero-counting step function `N_{>2}(t)` over `posZerosGtTwo T`. -/
noncomputable def zeroCountGtTwo (T t : ℝ) : ℝ :=
  ∑ ρ ∈ posZerosGtTwo T, if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0

lemma zeroCountGtTwo_le_sum {T t : ℝ} (_ht2 : 2 ≤ t) (htT : t ≤ T) :
    zeroCountGtTwo T t ≤ ∑ ρ ∈ posZeros t, (zetaZeroMult ρ : ℝ) := by
  rw [zeroCountGtTwo, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
  intro ρ hρ
  simp only [posZerosGtTwo, posZeros, Finset.mem_filter] at hρ ⊢
  rcases hρ with ⟨⟨⟨hmem, hpos⟩, _⟩, hle⟩
  rw [zetaNontrivialZerosUpTo_eq_filter htT, Finset.mem_filter]
  exact ⟨⟨hmem, by rwa [abs_of_pos hpos]⟩, hpos⟩

private lemma intervalIntegrable_ite_inv_sq {γ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => if γ ≤ t then (t ^ 2)⁻¹ else 0) volume a b := by
  have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.inv₀ (continuousOn_id.pow 2) (fun t ht => ?_)
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha ht.1))
  have hint_full : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume a b :=
    hcont.intervalIntegrable
  have hmeas : AEStronglyMeasurable (fun t : ℝ => if γ ≤ t then (t ^ 2)⁻¹ else 0)
      (volume.restrict (Set.uIoc a b)) := by
    refine Measurable.aestronglyMeasurable ?_
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((measurable_id.pow_const 2).inv) measurable_const
  refine hint_full.mono_fun hmeas ?_
  filter_upwards with t
  split_ifs with h
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

private lemma single_zero_stieltjes {γ T : ℝ} (hγ2 : 2 < γ) (hγT : γ ≤ T) :
    ∫ t in (2 : ℝ)..T, (if γ ≤ t then (t ^ 2)⁻¹ else 0) = γ⁻¹ - T⁻¹ := by
  have h2γ : (2 : ℝ) ≤ γ := le_of_lt hγ2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_ite_inv_sq (γ := γ) (by norm_num) h2γ)
    (intervalIntegrable_ite_inv_sq (γ := γ) (by linarith) hγT)
  rw [← hsplit]
  have h1 : ∫ t in (2 : ℝ)..γ, (if γ ≤ t then (t ^ 2)⁻¹ else 0) = 0 := by
    have hcongr : ∫ t in (2 : ℝ)..γ, (if γ ≤ t then (t ^ 2)⁻¹ else 0) = ∫ _ in (2 : ℝ)..γ, (0 : ℝ) := by
      rw [intervalIntegral.integral_of_le h2γ, intervalIntegral.integral_of_le h2γ,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      simp [not_le.mpr ht.2]
    rw [hcongr, intervalIntegral.integral_zero]
  have h2 : ∫ t in γ..T, (if γ ≤ t then (t ^ 2)⁻¹ else 0) = γ⁻¹ - T⁻¹ := by
    have hcongr : ∫ t in γ..T, (if γ ≤ t then (t ^ 2)⁻¹ else 0) = ∫ t in γ..T, (t ^ 2)⁻¹ := by
      rw [intervalIntegral.integral_of_le hγT, intervalIntegral.integral_of_le hγT,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      simp [le_of_lt ht.1]
    rw [hcongr]
    let F : ℝ → ℝ := fun t => -t⁻¹
    have hF : ∀ t ∈ Set.uIcc γ T, HasDerivAt F ((t ^ 2)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hγT] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hd := (hasDerivAt_inv ht0).neg
      refine hd.congr_deriv ?_
      ring
    have hF' : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc γ T) := by
      rw [Set.uIcc_of_le hγT]
      refine ContinuousOn.inv₀ (continuousOn_id.pow 2) (fun t ht => ?_)
      exact pow_ne_zero 2 (ne_of_gt (by linarith [ht.1]))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hF'.intervalIntegrable
    simp only [F] at hFTC
    linarith [hFTC]
  rw [h1, h2, zero_add]

private lemma intervalIntegral_finset_sum_local {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume a b := by
      refine (IntervalIntegrable.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))).congr
        (fun t _ => ?_)
      simp [Finset.sum_apply]
    have hcongr : ∫ t in a..b, ∑ j ∈ insert i s, f j t =
        ∫ t in a..b, (f i t + ∑ j ∈ s, f j t) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      rw [Finset.sum_insert his]
    rw [hcongr, intervalIntegral.integral_add h1 h2, Finset.sum_insert his,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma sum_inv_gamma_gt_two_eq_stieltjes {T : ℝ} (hT : 2 ≤ T) :
    ∑ ρ ∈ posZerosGtTwo T, (zetaZeroMult ρ : ℝ) / ρ.im =
      zeroCountGtTwo T T / T + ∫ t in (2 : ℝ)..T, zeroCountGtTwo T t / t ^ 2 := by
  have hInt_each : ∀ ρ ∈ posZerosGtTwo T,
      IntervalIntegrable (fun t : ℝ => (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) / t ^ 2) volume 2 T := by
    intro ρ _
    have hbase := intervalIntegrable_ite_inv_sq (γ := ρ.im) (by norm_num) hT
    have hcm := hbase.const_mul (zetaZeroMult ρ : ℝ)
    refine hcm.congr (fun t _ => ?_)
    split_ifs <;> ring
  have hsum_int : ∫ t in (2 : ℝ)..T, zeroCountGtTwo T t / t ^ 2 =
      ∑ ρ ∈ posZerosGtTwo T,
        ∫ t in (2 : ℝ)..T, (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) / t ^ 2 := by
    have hcongr : ∫ t in (2 : ℝ)..T, zeroCountGtTwo T t / t ^ 2 =
        ∫ t in (2 : ℝ)..T, ∑ ρ ∈ posZerosGtTwo T,
          (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) / t ^ 2 := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp only [zeroCountGtTwo, Finset.sum_div]
    rw [hcongr]
    exact intervalIntegral_finset_sum_local (posZerosGtTwo T) _ 2 T hInt_each
  rw [hsum_int]
  have h_each_eq : ∀ ρ ∈ posZerosGtTwo T,
      ∫ t in (2 : ℝ)..T, (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) / t ^ 2 =
        (zetaZeroMult ρ : ℝ) / ρ.im - (zetaZeroMult ρ : ℝ) / T := by
    intro ρ hρ
    simp only [posZerosGtTwo, posZeros, Finset.mem_filter] at hρ
    rcases hρ with ⟨⟨hmem, hpos⟩, hgt2⟩
    have hleT : ρ.im ≤ T := by
      have h1 := (zetaNontrivialZerosUpTo_spec hmem).2.2.2.2.2.2
      rwa [abs_of_pos hpos] at h1
    have hcongr : ∫ t in (2 : ℝ)..T, (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) / t ^ 2 =
        (zetaZeroMult ρ : ℝ) * ∫ t in (2 : ℝ)..T, (if ρ.im ≤ t then (t ^ 2)⁻¹ else 0) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      split_ifs <;> ring
    rw [hcongr, single_zero_stieltjes hgt2 hleT]
    ring
  rw [Finset.sum_congr rfl h_each_eq, Finset.sum_sub_distrib]
  have hcount : zeroCountGtTwo T T / T = ∑ ρ ∈ posZerosGtTwo T, (zetaZeroMult ρ : ℝ) / T := by
    rw [zeroCountGtTwo, Finset.sum_div]
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    simp only [posZerosGtTwo, posZeros, Finset.mem_filter] at hρ
    have hleT : ρ.im ≤ T := by
      have h1 := (zetaNontrivialZerosUpTo_spec hρ.1.1).2.2.2.2.2.2
      rwa [abs_of_pos hρ.1.2] at h1
    simp [hleT]
  rw [hcount]
  ring

private lemma integral_log_div_id {T : ℝ} (hT : 2 ≤ T) :
    ∫ t in (2 : ℝ)..T, Real.log t / t = ((Real.log T) ^ 2 - (Real.log 2) ^ 2) / 2 := by
  let G : ℝ → ℝ := fun t => (Real.log t) ^ 2 / 2
  have hG : ∀ t ∈ Set.uIcc (2 : ℝ) T, HasDerivAt G (Real.log t / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hd := ((Real.hasDerivAt_log ht0).pow 2).div_const 2
    refine hd.congr_deriv ?_
    ring
  have hG' : ContinuousOn (fun t : ℝ => Real.log t / t) (Set.uIcc (2 : ℝ) T) := by
    rw [Set.uIcc_of_le hT]
    refine (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).div
      continuousOn_id (fun t ht => by dsimp; exact ne_of_gt (by linarith [ht.1]))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hG'.intervalIntegrable
  simpa [G, sub_div] using hFTC

/-- Unconditional Stieltjes bound for `∑_{0 < Im(ρ) ≤ T} m(ρ) / Im(ρ) = O((log T)^2)`. -/
lemma sum_inv_gamma_bound :
    ∃ B > 0, ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ posZeros T, (zetaZeroMult ρ : ℝ) / ρ.im ≤ B * (Real.log T) ^ 2 := by
  rcases zero_count_bound_unconditional with ⟨A, hA, hcount⟩
  let C₀ : ℝ := ∑ ρ ∈ posZeros 2, (zetaZeroMult ρ : ℝ) / ρ.im
  have hC₀_nonneg : 0 ≤ C₀ := by
    refine Finset.sum_nonneg (fun ρ hρ => ?_)
    have hpos : 0 < ρ.im := (Finset.mem_filter.1 hρ).2
    positivity
  refine ⟨C₀ / (Real.log 2) ^ 2 + A / Real.log 2 + A / 2, by positivity, fun T hT => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hT_pos : 0 < T := by linarith
  let posZerosLeTwo : Finset ℂ := (posZeros T).filter (fun ρ => ρ.im ≤ 2)
  have hsplit_pos : posZeros T = posZerosLeTwo ∪ posZerosGtTwo T := by
    ext ρ
    simp only [posZerosLeTwo, posZerosGtTwo, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hmem
      rcases le_or_gt ρ.im 2 with hle | hgt
      · exact Or.inl ⟨hmem, hle⟩
      · exact Or.inr ⟨hmem, hgt⟩
    · rintro (⟨hmem, _⟩ | ⟨hmem, _⟩) <;> exact hmem
  have hdisj_pos : Disjoint posZerosLeTwo (posZerosGtTwo T) := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have hle := (Finset.mem_filter.1 h1).2
    have hgt := (Finset.mem_filter.1 h2).2
    linarith
  have hle_eq : posZerosLeTwo = posZeros 2 := by
    ext ρ
    simp only [posZerosLeTwo, posZeros, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hmem, hpos⟩, hle⟩
      rw [zetaNontrivialZerosUpTo_eq_filter hT, Finset.mem_filter]
      exact ⟨⟨hmem, by rwa [abs_of_pos hpos]⟩, hpos⟩
    · rintro ⟨hmem2, hpos⟩
      rw [zetaNontrivialZerosUpTo_eq_filter hT, Finset.mem_filter] at hmem2
      have habs := hmem2.2
      rw [abs_of_pos hpos] at habs
      exact ⟨⟨hmem2.1, hpos⟩, habs⟩
  have hlow_bound : ∑ ρ ∈ posZerosLeTwo, (zetaZeroMult ρ : ℝ) / ρ.im ≤
      (C₀ / (Real.log 2) ^ 2) * (Real.log T) ^ 2 := by
    rw [hle_eq]
    have hsq : (Real.log 2) ^ 2 ≤ (Real.log T) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlog2) hlogT 2
    calc C₀ = (C₀ / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by field_simp [ne_of_gt hlog2]
      _ ≤ (C₀ / (Real.log 2) ^ 2) * (Real.log T) ^ 2 := by gcongr
  have hterm1 : zeroCountGtTwo T T / T ≤ (A / Real.log 2) * (Real.log T) ^ 2 := by
    have hle_sum : zeroCountGtTwo T T ≤ ∑ ρ ∈ posZeros T, (zetaZeroMult ρ : ℝ) :=
      zeroCountGtTwo_le_sum hT le_rfl
    have hle_AT : zeroCountGtTwo T T ≤ A * T * Real.log T :=
      le_trans hle_sum (hcount T hT)
    have hlogT_nonneg : 0 ≤ Real.log T := le_trans hlog2.le hlogT
    calc zeroCountGtTwo T T / T
        ≤ (A * T * Real.log T) / T := div_le_div_of_nonneg_right hle_AT (le_of_lt hT_pos)
      _ = A * Real.log T := by field_simp [ne_of_gt hT_pos]
      _ = (A / Real.log 2) * (Real.log 2 * Real.log T) := by field_simp [ne_of_gt hlog2]
      _ ≤ (A / Real.log 2) * (Real.log T * Real.log T) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlogT hlogT_nonneg) (by positivity)
      _ = (A / Real.log 2) * (Real.log T) ^ 2 := by ring
  have hInt_lhs : IntervalIntegrable (fun t : ℝ => zeroCountGtTwo T t / t ^ 2) volume 2 T := by
    have h_each : ∀ ρ ∈ posZerosGtTwo T,
        IntervalIntegrable (fun t : ℝ => (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) / t ^ 2)
          volume 2 T := by
      intro ρ _
      have hbase := intervalIntegrable_ite_inv_sq (γ := ρ.im) (by norm_num) hT
      exact (hbase.const_mul (zetaZeroMult ρ : ℝ)).congr (fun t _ => by split_ifs <;> ring)
    have hsum := IntervalIntegrable.sum (posZerosGtTwo T) h_each
    refine hsum.congr (fun t _ => ?_)
    simp only [Finset.sum_apply, zeroCountGtTwo, Finset.sum_div]
  have hInt_rhs : IntervalIntegrable (fun t : ℝ => A * (Real.log t / t)) volume 2 T := by
    have hcont : ContinuousOn (fun t : ℝ => A * (Real.log t / t)) (Set.uIcc 2 T) := by
      rw [Set.uIcc_of_le hT]
      refine ContinuousOn.const_mul ?_ A
      exact (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).div
        continuousOn_id (fun t ht => ne_of_gt (by linarith [ht.1]))
    exact hcont.intervalIntegrable
  have hterm2 : ∫ t in (2 : ℝ)..T, zeroCountGtTwo T t / t ^ 2 ≤ (A / 2) * (Real.log T) ^ 2 := by
    calc ∫ t in (2 : ℝ)..T, zeroCountGtTwo T t / t ^ 2
        ≤ ∫ t in (2 : ℝ)..T, A * (Real.log t / t) := by
          refine intervalIntegral.integral_mono_on hT hInt_lhs hInt_rhs (fun t ht => ?_)
          have ht2 : 2 ≤ t := ht.1
          have htT : t ≤ T := ht.2
          have ht_pos : 0 < t := by linarith
          rw [div_le_iff₀ (pow_pos ht_pos 2)]
          calc zeroCountGtTwo T t
              ≤ ∑ ρ ∈ posZeros t, (zetaZeroMult ρ : ℝ) := zeroCountGtTwo_le_sum ht2 htT
            _ ≤ A * t * Real.log t := hcount t ht2
            _ = A * (Real.log t / t) * t ^ 2 := by field_simp [ne_of_gt ht_pos]
      _ = A * (((Real.log T) ^ 2 - (Real.log 2) ^ 2) / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_log_div_id hT]
      _ ≤ (A / 2) * (Real.log T) ^ 2 := by
          have hsq : 0 ≤ (Real.log 2) ^ 2 := sq_nonneg _
          have hsub : (Real.log T) ^ 2 - (Real.log 2) ^ 2 ≤ (Real.log T) ^ 2 := by linarith
          calc A * (((Real.log T) ^ 2 - (Real.log 2) ^ 2) / 2)
              ≤ A * ((Real.log T) ^ 2 / 2) := by gcongr
            _ = (A / 2) * (Real.log T) ^ 2 := by ring
  have hhigh_bound : ∑ ρ ∈ posZerosGtTwo T, (zetaZeroMult ρ : ℝ) / ρ.im ≤
      (A / Real.log 2 + A / 2) * (Real.log T) ^ 2 := by
    rw [sum_inv_gamma_gt_two_eq_stieltjes hT]
    calc zeroCountGtTwo T T / T + ∫ t in (2 : ℝ)..T, zeroCountGtTwo T t / t ^ 2
        ≤ (A / Real.log 2) * (Real.log T) ^ 2 + (A / 2) * (Real.log T) ^ 2 :=
          add_le_add hterm1 hterm2
      _ = (A / Real.log 2 + A / 2) * (Real.log T) ^ 2 := by ring
  rw [hsplit_pos, Finset.sum_union hdisj_pos]
  calc (∑ ρ ∈ posZerosLeTwo, (zetaZeroMult ρ : ℝ) / ρ.im) +
        (∑ ρ ∈ posZerosGtTwo T, (zetaZeroMult ρ : ℝ) / ρ.im)
      ≤ (C₀ / (Real.log 2) ^ 2) * (Real.log T) ^ 2 +
          (A / Real.log 2 + A / 2) * (Real.log T) ^ 2 :=
        add_le_add hlow_bound hhigh_bound
    _ = (C₀ / (Real.log 2) ^ 2 + A / Real.log 2 + A / 2) * (Real.log T) ^ 2 := by ring

/-- Unconditional bound on `∑_{|Im(ρ)| ≤ T} m(ρ) / |Im(ρ)|`. -/
lemma sum_abs_inv_gamma_bound :
    ∃ B > 0, ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℝ) / |ρ.im| ≤ B * (Real.log T) ^ 2 := by
  rcases sum_inv_gamma_bound with ⟨B, hB, hB_bound⟩
  refine ⟨2 * B, by positivity, fun T hT => ?_⟩
  let negZeros : Finset ℂ := (zetaNontrivialZerosUpTo T).filter (fun ρ => ρ.im < 0)
  have hsplit : zetaNontrivialZerosUpTo T = posZeros T ∪ negZeros := by
    ext ρ
    simp only [posZeros, negZeros, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hmem
      have hne0 : ρ.im ≠ 0 := (zetaNontrivialZerosUpTo_spec hmem).2.2.2.2.2.1
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Or.inr ⟨hmem, hlt⟩
      · exact Or.inl ⟨hmem, hgt⟩
    · rintro (⟨hmem, _⟩ | ⟨hmem, _⟩) <;> exact hmem
  have hdisj : Disjoint (posZeros T) negZeros := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have hp := (Finset.mem_filter.1 h1).2
    have hn := (Finset.mem_filter.1 h2).2
    linarith
  have hpos_eq : ∑ ρ ∈ posZeros T, (zetaZeroMult ρ : ℝ) / |ρ.im| =
      ∑ ρ ∈ posZeros T, (zetaZeroMult ρ : ℝ) / ρ.im := by
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    have hp : 0 < ρ.im := (Finset.mem_filter.1 hρ).2
    rw [abs_of_pos hp]
  have hneg_eq : ∑ ρ ∈ negZeros, (zetaZeroMult ρ : ℝ) / |ρ.im| =
      ∑ ρ ∈ posZeros T, (zetaZeroMult ρ : ℝ) / ρ.im := by
    refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      have hmem := (Finset.mem_filter.1 hρ).1
      have him := (Finset.mem_filter.1 hρ).2
      simp only [posZeros, Finset.mem_filter]
      exact ⟨(zetaNontrivialZerosUpTo_conj hmem).1, by simpa using him⟩
    · intro ρ₁ _ ρ₂ _ h
      exact (starRingEnd ℂ).injective h
    · intro ρ hρ
      have hmem := (Finset.mem_filter.1 hρ).1
      have him := (Finset.mem_filter.1 hρ).2
      refine ⟨starRingEnd ℂ ρ, ?_, by simp⟩
      simp only [negZeros, Finset.mem_filter]
      exact ⟨(zetaNontrivialZerosUpTo_conj hmem).1, by simpa using him⟩
    · intro ρ hρ
      have hmem := (Finset.mem_filter.1 hρ).1
      have hconj_m := (zetaNontrivialZerosUpTo_conj hmem).2
      have him_neg : ρ.im < 0 := (Finset.mem_filter.1 hρ).2
      have hconj_im : (starRingEnd ℂ ρ).im = -ρ.im := by simp
      rw [hconj_m, hconj_im, abs_of_neg him_neg]
  rw [hsplit, Finset.sum_union hdisj, hpos_eq, hneg_eq]
  have h1 := hB_bound T hT
  linarith

/-- Positive-imaginary-part nontrivial zeros with `S < Im(ρ) ≤ T`. -/
noncomputable def posZerosGt (S T : ℝ) : Finset ℂ :=
  (posZeros T).filter (fun ρ => S < ρ.im)

/-- Zero-counting step function `N_{>S}(t)` over `posZerosGt S T`. -/
noncomputable def zeroCountGt (S T t : ℝ) : ℝ :=
  ∑ ρ ∈ posZerosGt S T, if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0

private lemma zeroCountGt_le_sum {S T t : ℝ} (_hSt : S ≤ t) (htT : t ≤ T) :
    zeroCountGt S T t ≤ ∑ ρ ∈ posZeros t, (zetaZeroMult ρ : ℝ) := by
  rw [zeroCountGt, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
  intro ρ hρ
  simp only [posZerosGt, posZeros, Finset.mem_filter] at hρ ⊢
  rcases hρ with ⟨⟨⟨hmem, hpos⟩, _⟩, hle⟩
  rw [zetaNontrivialZerosUpTo_eq_filter htT, Finset.mem_filter]
  exact ⟨⟨hmem, by rwa [abs_of_pos hpos]⟩, hpos⟩

private lemma intervalIntegrable_ite_two_div_cube {γ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => if γ ≤ t then 2 * (t ^ 3)⁻¹ else 0) volume a b := by
  have hcont : ContinuousOn (fun t : ℝ => 2 * (t ^ 3)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.const_mul (ContinuousOn.inv₀ (continuousOn_id.pow 3) (fun t ht => ?_)) 2
    exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ha ht.1))
  have hint_full : IntervalIntegrable (fun t : ℝ => 2 * (t ^ 3)⁻¹) volume a b :=
    hcont.intervalIntegrable
  have hmeas : AEStronglyMeasurable (fun t : ℝ => if γ ≤ t then 2 * (t ^ 3)⁻¹ else 0)
      (volume.restrict (Set.uIoc a b)) := by
    refine Measurable.aestronglyMeasurable ?_
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_const.mul ((measurable_id.pow_const 3).inv)) measurable_const
  refine hint_full.mono_fun hmeas ?_
  filter_upwards with t
  split_ifs with h
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

private lemma single_zero_stieltjes_sq {S γ T : ℝ} (hS : 0 < S) (hSγ : S < γ) (hγT : γ ≤ T) :
    ∫ t in S..T, (if γ ≤ t then 2 * (t ^ 3)⁻¹ else 0) = (γ ^ 2)⁻¹ - (T ^ 2)⁻¹ := by
  have hSγ_le : S ≤ γ := le_of_lt hSγ
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_ite_two_div_cube (γ := γ) hS hSγ_le)
    (intervalIntegrable_ite_two_div_cube (γ := γ) (by linarith) hγT)
  rw [← hsplit]
  have h1 : ∫ t in S..γ, (if γ ≤ t then 2 * (t ^ 3)⁻¹ else 0) = 0 := by
    have hcongr : ∫ t in S..γ, (if γ ≤ t then 2 * (t ^ 3)⁻¹ else 0) = ∫ _ in S..γ, (0 : ℝ) := by
      rw [intervalIntegral.integral_of_le hSγ_le, intervalIntegral.integral_of_le hSγ_le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      simp [not_le.mpr ht.2]
    rw [hcongr, intervalIntegral.integral_zero]
  have h2 : ∫ t in γ..T, (if γ ≤ t then 2 * (t ^ 3)⁻¹ else 0) = (γ ^ 2)⁻¹ - (T ^ 2)⁻¹ := by
    have hcongr : ∫ t in γ..T, (if γ ≤ t then 2 * (t ^ 3)⁻¹ else 0) = ∫ t in γ..T, 2 * (t ^ 3)⁻¹ := by
      rw [intervalIntegral.integral_of_le hγT, intervalIntegral.integral_of_le hγT,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      simp [le_of_lt ht.1]
    rw [hcongr]
    let F : ℝ → ℝ := fun t => -(t ^ 2)⁻¹
    have hF : ∀ t ∈ Set.uIcc γ T, HasDerivAt F (2 * (t ^ 3)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hγT] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hpow : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have hinv := (hpow.inv (pow_ne_zero 2 ht0)).neg
      refine hinv.congr_deriv ?_
      field_simp [ht0]
    have hF' : ContinuousOn (fun t : ℝ => 2 * (t ^ 3)⁻¹) (Set.uIcc γ T) := by
      rw [Set.uIcc_of_le hγT]
      refine ContinuousOn.const_mul (ContinuousOn.inv₀ (continuousOn_id.pow 3) (fun t ht => ?_)) 2
      exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le (lt_trans hS hSγ) ht.1))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hF'.intervalIntegrable
    simp only [F] at hFTC
    linarith [hFTC]
  rw [h1, h2, zero_add]

private lemma sum_inv_gamma_sq_gt_eq_stieltjes {S T : ℝ} (hS : 0 < S) (hST : S ≤ T) :
    ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / ρ.im ^ 2 =
      zeroCountGt S T T / T ^ 2 + ∫ t in S..T, zeroCountGt S T t * (2 * (t ^ 3)⁻¹) := by
  have hInt_each : ∀ ρ ∈ posZerosGt S T,
      IntervalIntegrable (fun t : ℝ => (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) * (2 * (t ^ 3)⁻¹))
        volume S T := by
    intro ρ _
    have hbase := intervalIntegrable_ite_two_div_cube (γ := ρ.im) hS hST
    have hcm := hbase.const_mul (zetaZeroMult ρ : ℝ)
    refine hcm.congr (fun t _ => ?_)
    split_ifs <;> ring
  have hsum_int : ∫ t in S..T, zeroCountGt S T t * (2 * (t ^ 3)⁻¹) =
      ∑ ρ ∈ posZerosGt S T,
        ∫ t in S..T, (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) * (2 * (t ^ 3)⁻¹) := by
    have hcongr : ∫ t in S..T, zeroCountGt S T t * (2 * (t ^ 3)⁻¹) =
        ∫ t in S..T, ∑ ρ ∈ posZerosGt S T,
          (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) * (2 * (t ^ 3)⁻¹) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp only [zeroCountGt, Finset.sum_mul]
    rw [hcongr]
    exact intervalIntegral_finset_sum_local (posZerosGt S T) _ S T hInt_each
  rw [hsum_int]
  have h_each_eq : ∀ ρ ∈ posZerosGt S T,
      ∫ t in S..T, (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) * (2 * (t ^ 3)⁻¹) =
        (zetaZeroMult ρ : ℝ) / ρ.im ^ 2 - (zetaZeroMult ρ : ℝ) / T ^ 2 := by
    intro ρ hρ
    simp only [posZerosGt, posZeros, Finset.mem_filter] at hρ
    rcases hρ with ⟨⟨hmem, hpos⟩, hgtS⟩
    have hleT : ρ.im ≤ T := by
      have h1 := (zetaNontrivialZerosUpTo_spec hmem).2.2.2.2.2.2
      rwa [abs_of_pos hpos] at h1
    have hcongr : ∫ t in S..T, (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) * (2 * (t ^ 3)⁻¹) =
        (zetaZeroMult ρ : ℝ) * ∫ t in S..T, (if ρ.im ≤ t then 2 * (t ^ 3)⁻¹ else 0) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      split_ifs <;> ring
    rw [hcongr, single_zero_stieltjes_sq hS hgtS hleT]
    ring
  rw [Finset.sum_congr rfl h_each_eq, Finset.sum_sub_distrib]
  have hcount : zeroCountGt S T T / T ^ 2 = ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / T ^ 2 := by
    rw [zeroCountGt, Finset.sum_div]
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    simp only [posZerosGt, posZeros, Finset.mem_filter] at hρ
    have hleT : ρ.im ≤ T := by
      have h1 := (zetaNontrivialZerosUpTo_spec hρ.1.1).2.2.2.2.2.2
      rwa [abs_of_pos hρ.1.2] at h1
    simp [hleT]
  rw [hcount]
  ring

private lemma integral_log_div_sq {S T : ℝ} (hS : 0 < S) (hST : S ≤ T) :
    ∫ t in S..T, Real.log t / t ^ 2 = (Real.log S + 1) / S - (Real.log T + 1) / T := by
  let G : ℝ → ℝ := fun t => -(Real.log t + 1) / t
  have hG : ∀ t ∈ Set.uIcc S T, HasDerivAt G (Real.log t / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hST] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hnum : HasDerivAt (fun u : ℝ => -(Real.log u + 1)) (-t⁻¹) t :=
      ((Real.hasDerivAt_log ht0).add_const 1).neg
    have hdiv := hnum.div (hasDerivAt_id t) ht0
    refine hdiv.congr_deriv ?_
    dsimp only [id]
    field_simp [ht0]
    ring
  have hG' : ContinuousOn (fun t : ℝ => Real.log t / t ^ 2) (Set.uIcc S T) := by
    rw [Set.uIcc_of_le hST]
    refine (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).div
      (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (ne_of_gt (by linarith [ht.1])))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hG'.intervalIntegrable
  simp only [G] at hFTC
  rw [hFTC]
  ring

/-- Unconditional Stieltjes tail bound for `∑_{S < |Im(ρ)| ≤ T} m(ρ) / Im(ρ)^2 = O(log S / S)`. -/
lemma sum_inv_gamma_sq_gt_bound :
    ∃ D > 0, ∀ S T : ℝ, 2 ≤ S → S ^ 2 ≤ T →
      ∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|),
          (zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2 ≤ D * Real.log S / S := by
  rcases zero_count_bound_unconditional with ⟨A, hA, hcount⟩
  let D₁ : ℝ := 2 * A / Real.log 2 + 2 * A * (1 + 1 / Real.log 2)
  refine ⟨2 * D₁, by positivity, fun S T hS hS2T => ?_⟩
  have hS_pos : 0 < S := by linarith
  have hS_le_S2 : S ≤ S ^ 2 := by
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * S := mul_le_mul_of_nonneg_left (by linarith) hS_pos.le
      _ = S ^ 2 := (sq S).symm
  have hST : S ≤ T := le_trans hS_le_S2 hS2T
  have hT2 : 2 ≤ T := le_trans hS hST
  have hT_pos : 0 < T := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogS : Real.log 2 ≤ Real.log S := Real.log_le_log (by norm_num) hS
  have hlogS_pos : 0 < Real.log S := lt_of_lt_of_le hlog2 hlogS
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT2
  have hlogT_nonneg : 0 ≤ Real.log T := le_trans hlog2.le hlogT
  have hS_le_sqrtT : S ≤ Real.sqrt T := by
    calc S = Real.sqrt (S ^ 2) := (Real.sqrt_sq hS_pos.le).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt hS2T
  have hpos_bound : ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / ρ.im ^ 2 ≤ D₁ * Real.log S / S := by
    have hterm1 : zeroCountGt S T T / T ^ 2 ≤ (2 * A / Real.log 2) * Real.log S / S := by
      have hle_sum : zeroCountGt S T T ≤ ∑ ρ ∈ posZeros T, (zetaZeroMult ρ : ℝ) :=
        zeroCountGt_le_sum hST le_rfl
      have hle_AT : zeroCountGt S T T ≤ A * T * Real.log T :=
        le_trans hle_sum (hcount T hT2)
      have hlogT_rpow : Real.log T ≤ 2 * Real.sqrt T := by
        have h1 := Real.log_le_rpow_div hT_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
        rw [← Real.sqrt_eq_rpow] at h1
        linarith
      have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
      have hT_sq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
      have hdiv_bound : A * Real.log T / T ≤ 2 * A / S := by
        calc A * Real.log T / T
            ≤ A * (2 * Real.sqrt T) / T := by gcongr
          _ = A * (2 * Real.sqrt T) / (Real.sqrt T * Real.sqrt T) := by rw [hT_sq]
          _ = 2 * A / Real.sqrt T := by field_simp [hsqrt_pos.ne']
          _ ≤ 2 * A / S := div_le_div_of_nonneg_left (by positivity) hS_pos hS_le_sqrtT
      have h1_le : 1 ≤ Real.log S / Real.log 2 := (one_le_div hlog2).2 hlogS
      calc zeroCountGt S T T / T ^ 2
          ≤ (A * T * Real.log T) / T ^ 2 := div_le_div_of_nonneg_right hle_AT (by positivity)
        _ = A * Real.log T / T := by field_simp [hT_pos.ne']
        _ ≤ 2 * A / S := hdiv_bound
        _ = (2 * A / S) * 1 := (mul_one _).symm
        _ ≤ (2 * A / S) * (Real.log S / Real.log 2) := mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (2 * A / Real.log 2) * Real.log S / S := by ring
    have hInt_lhs : IntervalIntegrable (fun t : ℝ => zeroCountGt S T t * (2 * (t ^ 3)⁻¹)) volume S T := by
      have h_each : ∀ ρ ∈ posZerosGt S T,
          IntervalIntegrable (fun t : ℝ => (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) * (2 * (t ^ 3)⁻¹))
            volume S T := by
        intro ρ _
        have hbase := intervalIntegrable_ite_two_div_cube (γ := ρ.im) hS_pos hST
        exact (hbase.const_mul (zetaZeroMult ρ : ℝ)).congr (fun t _ => by split_ifs <;> ring)
      have hsum := IntervalIntegrable.sum (posZerosGt S T) h_each
      refine hsum.congr (fun t _ => ?_)
      simp only [Finset.sum_apply, zeroCountGt, Finset.sum_mul]
    have hInt_rhs : IntervalIntegrable (fun t : ℝ => (2 * A) * (Real.log t / t ^ 2)) volume S T := by
      have hcont : ContinuousOn (fun t : ℝ => (2 * A) * (Real.log t / t ^ 2)) (Set.uIcc S T) := by
        rw [Set.uIcc_of_le hST]
        refine ContinuousOn.const_mul ?_ (2 * A)
        exact (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).div
          (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (ne_of_gt (by linarith [ht.1])))
      exact hcont.intervalIntegrable
    have hterm2 : ∫ t in S..T, zeroCountGt S T t * (2 * (t ^ 3)⁻¹) ≤
        (2 * A * (1 + 1 / Real.log 2)) * Real.log S / S := by
      have h_mono : ∫ t in S..T, zeroCountGt S T t * (2 * (t ^ 3)⁻¹) ≤
          ∫ t in S..T, (2 * A) * (Real.log t / t ^ 2) := by
        refine intervalIntegral.integral_mono_on hST hInt_lhs hInt_rhs (fun t ht => ?_)
        have htS : S ≤ t := ht.1
        have htT : t ≤ T := ht.2
        have ht2 : 2 ≤ t := le_trans hS htS
        have ht_pos : 0 < t := by linarith
        have hc : zeroCountGt S T t ≤ A * t * Real.log t :=
          le_trans (zeroCountGt_le_sum htS htT) (hcount t ht2)
        calc zeroCountGt S T t * (2 * (t ^ 3)⁻¹)
            ≤ (A * t * Real.log t) * (2 * (t ^ 3)⁻¹) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = (2 * A) * (Real.log t / t ^ 2) := by field_simp [ht_pos.ne']
      have h_int_eq : ∫ t in S..T, (2 * A) * (Real.log t / t ^ 2) =
          (2 * A) * ((Real.log S + 1) / S - (Real.log T + 1) / T) := by
        rw [intervalIntegral.integral_const_mul, integral_log_div_sq hS_pos hST]
      have h_tail_nonneg : 0 ≤ (Real.log T + 1) / T := by positivity
      have h_one_le : 1 ≤ Real.log S / Real.log 2 := (one_le_div hlog2).2 hlogS
      calc ∫ t in S..T, zeroCountGt S T t * (2 * (t ^ 3)⁻¹)
          ≤ (2 * A) * ((Real.log S + 1) / S - (Real.log T + 1) / T) := by
            linarith [h_mono, h_int_eq]
        _ ≤ (2 * A) * ((Real.log S + 1) / S) := by gcongr; linarith
        _ ≤ (2 * A) * ((Real.log S + Real.log S / Real.log 2) / S) := by gcongr
        _ = (2 * A * (1 + 1 / Real.log 2)) * Real.log S / S := by ring
    rw [sum_inv_gamma_sq_gt_eq_stieltjes hS_pos hST]
    calc zeroCountGt S T T / T ^ 2 + ∫ t in S..T, zeroCountGt S T t * (2 * (t ^ 3)⁻¹)
        ≤ (2 * A / Real.log 2) * Real.log S / S +
            (2 * A * (1 + 1 / Real.log 2)) * Real.log S / S := add_le_add hterm1 hterm2
      _ = D₁ * Real.log S / S := by dsimp [D₁]; ring
  let posFilter := (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im| ∧ 0 < ρ.im)
  let negFilter := (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im| ∧ ρ.im < 0)
  have hsplit : (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|) = posFilter ∪ negFilter := by
    ext ρ
    simp only [posFilter, negFilter, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hmem, habs⟩
      have hne0 : ρ.im ≠ 0 := (zetaNontrivialZerosUpTo_spec hmem).2.2.2.2.2.1
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Or.inr ⟨hmem, habs, hlt⟩
      · exact Or.inl ⟨hmem, habs, hgt⟩
    · rintro (⟨hmem, habs, _⟩ | ⟨hmem, habs, _⟩) <;> exact ⟨hmem, habs⟩
  have hdisj : Disjoint posFilter negFilter := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have hp := (Finset.mem_filter.1 h1).2.2
    have hn := (Finset.mem_filter.1 h2).2.2
    linarith
  have hpos_eq : posFilter = posZerosGt S T := by
    ext ρ
    simp only [posFilter, posZerosGt, posZeros, Finset.mem_filter]
    constructor
    · rintro ⟨hmem, habs, hpos⟩
      rw [abs_of_pos hpos] at habs
      exact ⟨⟨hmem, hpos⟩, habs⟩
    · rintro ⟨⟨hmem, hpos⟩, hgt⟩
      exact ⟨hmem, by rwa [abs_of_pos hpos], hpos⟩
  have hneg_eq : ∑ ρ ∈ negFilter, (zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2 =
      ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2 := by
    refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      rcases Finset.mem_filter.1 hρ with ⟨hmem, habs, him⟩
      simp only [posZerosGt, posZeros, Finset.mem_filter]
      have him_pos : 0 < (starRingEnd ℂ ρ).im := by simpa using him
      have habs' : S < (starRingEnd ℂ ρ).im := by
        simpa [abs_of_neg him] using habs
      exact ⟨⟨(zetaNontrivialZerosUpTo_conj hmem).1, him_pos⟩, habs'⟩
    · intro ρ₁ _ ρ₂ _ h
      exact (starRingEnd ℂ).injective h
    · intro ρ hρ
      simp only [posZerosGt, posZeros, Finset.mem_filter] at hρ
      rcases hρ with ⟨⟨hmem, hpos⟩, hgt⟩
      refine ⟨starRingEnd ℂ ρ, ?_, by simp⟩
      simp only [negFilter, Finset.mem_filter]
      exact ⟨(zetaNontrivialZerosUpTo_conj hmem).1, by simpa [abs_of_pos hpos], by simpa using hpos⟩
    · intro ρ hρ
      have hmem := (Finset.mem_filter.1 hρ).1
      have hconj_m := (zetaNontrivialZerosUpTo_conj hmem).2
      have hconj_im : (starRingEnd ℂ ρ).im = -ρ.im := by simp
      rw [hconj_m, hconj_im, neg_sq]
  rw [hsplit, Finset.sum_union hdisj, hpos_eq, hneg_eq]
  calc (∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / ρ.im ^ 2) +
        (∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / ρ.im ^ 2)
      = 2 * ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / ρ.im ^ 2 := (two_mul _).symm
    _ ≤ 2 * (D₁ * Real.log S / S) := by gcongr
    _ = (2 * D₁) * Real.log S / S := by ring

/-!
### Section 2: Smoothed Perron contour shift & residue theorem
-/

/-- The smoothed Perron integrand `(-ζ'(s) / ζ(s)) * y^(s + 1) / (s * (s + 1))`. -/
noncomputable def perronIntegrand (y : ℝ) (s : ℂ) : ℂ :=
  (-deriv riemannZeta s / riemannZeta s) * perronKernel y s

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
    (hT : T ∈ Set.Icc (k : ℝ) (k + 1))
    (_h_avoid : ∀ ρ ∈ zetaNontrivialZerosUpTo ((k : ℝ) + 2), |ρ.im| ≠ T) :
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
  obtain ⟨T', hT_lt, hT'_le, h_clear⟩ := exists_good_height_extension hT h_avoid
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

private lemma norm_logDeriv_two_le :
    ∃ C₂ > 0, ∀ t : ℝ, ‖-deriv riemannZeta (2 + Complex.I * t) / riemannZeta (2 + Complex.I * t)‖ ≤ C₂ := by
  have hsum : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp : (1 : ℝ) < (2 : ℂ).re)).norm
  let C₂ : ℝ := (∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) + 1
  refine ⟨C₂, by positivity, fun t => ?_⟩
  have hre2 : (1 : ℝ) < ((2 : ℂ) + Complex.I * t).re := by simp
  have heq := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre2
  have hs_t : Summable (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 + Complex.I * t)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre2
  rw [← heq, LSeries]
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
  calc ‖∑' n : ℕ, LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 + Complex.I * t) n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 + Complex.I * t) n‖ :=
        norm_tsum_le_tsum_norm hs_t.norm
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ :=
        Summable.tsum_le_tsum hterm_le hs_t.norm hsum
    _ ≤ C₂ := by dsimp [C₂]; linarith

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

private lemma integrable_inv_sq_add_local {m : ℝ} (hm : 0 < m) :
    Integrable (fun t : ℝ => (m ^ 2 + t ^ 2)⁻¹) := by
  have heq : (fun t : ℝ => (m ^ 2 + t ^ 2)⁻¹) =
      (fun t : ℝ => (m ^ 2)⁻¹ * (1 + (m⁻¹ * t) ^ 2)⁻¹) := by
    ext t
    field_simp [hm.ne']
  rw [heq]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hm.ne')).const_mul (m ^ 2)⁻¹

private lemma integrableOn_inv_sq_of_abs_ge {T : ℝ} (hT : 0 < T) {A : Set ℝ}
    (hAm : MeasurableSet A) (hA : ∀ t ∈ A, T ≤ |t|) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) A := by
  have hdom : IntegrableOn (fun t : ℝ => 2 * (T ^ 2 + t ^ 2)⁻¹) A :=
    ((integrable_inv_sq_add_local hT).const_mul 2).integrableOn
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
  have h_eq : ∫ t in Set.Iic (-T), (t ^ 2)⁻¹ = ∫ t in Set.Iio (-T), (t ^ 2)⁻¹ :=
    MeasureTheory.integral_Iic_eq_integral_Iio
  rw [h_eq]
  let f : ℝ → ℝ := (Set.Iio (-T)).indicator (fun t => (t ^ 2)⁻¹)
  have h_comp : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Iio (-T)) := by
    refine integrableOn_inv_sq_of_abs_ge hT measurableSet_Iio (fun t ht => ?_)
    have ht_lt : t < -T := ht
    rw [abs_of_neg (by linarith)]
    linarith
  have h_int_f : Integrable f volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Iio).2 h_comp
  have h_ind_eq : ∫ t in Set.Iio (-T), (t ^ 2)⁻¹ = ∫ t : ℝ, f t :=
    (MeasureTheory.integral_indicator measurableSet_Iio).symm
  rw [h_ind_eq]
  have h_tend1 : Tendsto (fun R : ℝ => ∫ t in (-R)..R, f t) atTop (𝓝 (∫ t : ℝ, f t)) :=
    intervalIntegral_tendsto_integral h_int_f tendsto_neg_atTop_atBot tendsto_id
  have h_tend2 : Tendsto (fun R : ℝ => ∫ t in (-R)..R, f t) atTop (𝓝 T⁻¹) := by
    have h_ev : (fun R : ℝ => ∫ t in (-R)..R, f t) =ᶠ[atTop] (fun R : ℝ => T⁻¹ - R⁻¹) := by
      filter_upwards [Filter.eventually_gt_atTop T] with R hR
      have h_int_left : IntervalIntegrable f volume (-R) (-T) := h_int_f.intervalIntegrable
      have h_int_right : IntervalIntegrable f volume (-T) R := h_int_f.intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h_int_left h_int_right
      rw [← hsplit]
      have h_right_zero : ∫ t in (-T)..R, f t = 0 := by
        have hcongr : ∫ t in (-T)..R, f t = ∫ _ in (-T)..R, (0 : ℝ) := by
          rw [intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_of_le (by linarith),
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
          have : t ∉ Set.Iio (-T) := not_lt.mpr (le_of_lt ht.1)
          simp [f, Set.indicator_of_notMem this]
        rw [hcongr, intervalIntegral.integral_zero]
      have h_left_val : ∫ t in (-R)..(-T), f t = T⁻¹ - R⁻¹ := by
        have hcongr : ∫ t in (-R)..(-T), f t = ∫ t in (-R)..(-T), (t ^ 2)⁻¹ := by
          rw [intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_of_le (by linarith),
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
          simp [f, Set.indicator_of_mem (show t ∈ Set.Iio (-T) from ht.2)]
        rw [hcongr]
        let F : ℝ → ℝ := fun t => -t⁻¹
        have hF : ∀ t ∈ Set.uIcc (-R) (-T), HasDerivAt F ((t ^ 2)⁻¹) t := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          have ht0 : t ≠ 0 := by linarith [ht.2]
          exact ((hasDerivAt_inv ht0).neg).congr_deriv (by ring)
        have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc (-R) (-T)) := by
          rw [Set.uIcc_of_le (by linarith)]
          exact ContinuousOn.inv₀ (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (by linarith [ht.2]))
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable
        simp only [F] at hFTC
        rw [hFTC]
        ring
      rw [h_left_val, h_right_zero, add_zero]
    refine Tendsto.congr' h_ev.symm ?_
    simpa using (tendsto_const_nhds (x := T⁻¹)).sub tendsto_inv_atTop_zero
  exact tendsto_nhds_unique h_tend1 h_tend2

private lemma integrable_perronIntegrand_two {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => perronIntegrand y (2 + Complex.I * t)) := by
  rcases norm_logDeriv_two_le with ⟨C₂, _, hC₂⟩
  have hcont := continuous_perronIntegrand_vert hy (σ := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t => riemannZeta_ne_zero_of_one_le_re (by simp))
  have hdom : Integrable (fun t : ℝ => (C₂ * y ^ 3) * (4 + t ^ 2)⁻¹) := by
    have h := (integrable_inv_sq_add_local (by norm_num : (0 : ℝ) < 2)).const_mul (C₂ * y ^ 3)
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => ?_))
  have h1 := hC₂ t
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
    _ ≤ C₂ * (y ^ 3 * (4 + t ^ 2)⁻¹) := mul_le_mul h1 hker (norm_nonneg _) (by positivity)
    _ = (C₂ * y ^ 3) * (4 + t ^ 2)⁻¹ := by ring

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

/-- Unconditional (under RH) smoothed Perron explicit formula for `ψ₁(y)` (`2 ≤ y`, `y^2 ≤ k ≤ T`). -/
lemma psi1_explicit_formula_of_RH (hRH : RiemannHypothesis) :
    ∃ C_err > 0, ∀ (k : ℕ), 2 ≤ k → ∃ T ∈ Set.Icc (k : ℝ) (k + 1),
      (∀ ρ ∈ zetaNontrivialZerosUpTo ((k : ℝ) + 2), |ρ.im| ≠ T) ∧
      ∀ y : ℝ, 2 ≤ y → y ^ 2 ≤ k →
        ‖(psi1 y : ℂ) - ((y : ℂ) ^ 2 / 2 + (-deriv riemannZeta 0 / riemannZeta 0) * (y : ℂ) -
          ∑ ρ ∈ zetaNontrivialZerosUpTo T,
            (zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤ C_err * y := by
  obtain ⟨C₅, hC₅_pos, h_good⟩ := exists_good_height
  obtain ⟨C₂, hC₂_pos, h_vert2⟩ := norm_logDeriv_two_le
  obtain ⟨C₆, hC₆_pos, h_negq⟩ := logDeriv_zeta_bound_neg_quarter hRH
  let C_horiz_log : ℝ := 16 * Real.sqrt 6
  let C_left_int : ℝ := 32 * Real.log 11 + 8 * Real.sqrt 11
  let C_err : ℝ := C₂ / Real.pi + (9 / (4 * Real.pi)) * C₅ * C_horiz_log + C₆ * C_left_int / (2 * Real.pi)
  refine ⟨C_err, by positivity, fun k hk => ?_⟩
  obtain ⟨T, hT_mem, h_avoid, h_horiz⟩ := h_good k hk
  refine ⟨T, hT_mem, h_avoid, fun y hy2 hy2_le_k => ?_⟩
  have hy_pos : 0 < y := by linarith
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hT_ge2 : 2 ≤ T := le_trans hk_ge2 hT_mem.1
  have hT_pos : 0 < T := by linarith
  have hy2_le_T : y ^ 2 ≤ T := le_trans hy2_le_k hT_mem.1
  have hy3_div_T : y ^ 3 / T ≤ y := by
    calc y ^ 3 / T = (y ^ 2 / T) * y := by ring
      _ ≤ 1 * y := by
          gcongr
          exact (div_le_one hT_pos).2 hy2_le_T
      _ = y := one_mul y
  rw [← rectIntegral_perronIntegrand hy2 hk hT_mem h_avoid]
  have h_psi1 := psi1_eq_smoothed_perron (by linarith : 1 ≤ y)
  have h_psi1' : (psi1 y : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, perronIntegrand y (2 + Complex.I * t) := by
    rw [h_psi1]
    congr 2
    ext t
    unfold perronIntegrand perronKernel
    have h_exp : (2 : ℂ) + Complex.I * t + 1 = 3 + Complex.I * t := by ring
    rw [h_exp]
  have h_int2 : Integrable (fun t : ℝ => perronIntegrand y (2 + Complex.I * t)) :=
    integrable_perronIntegrand_two hy_pos
  have h_cont2 : Continuous (fun t : ℝ => perronIntegrand y ((2 : ℂ) + Complex.I * t)) :=
    continuous_perronIntegrand_vert hy_pos (σ := 2) (by norm_num) (by norm_num) (by norm_num)
      (fun t => riemannZeta_ne_zero_of_one_le_re (by simp))
  have h_cont_nq : Continuous (fun t : ℝ => perronIntegrand y ((-(1 / 4 : ℝ) : ℂ) + Complex.I * t)) := by
    simpa using continuous_perronIntegrand_vert hy_pos (σ := -(1 / 4 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) (fun t => by simpa using (h_negq t).1)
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
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h_simp1 : ∀ z : ℂ, (1 / (2 * Real.pi * Complex.I)) * (Complex.I * z) =
        (1 / (2 * Real.pi : ℂ)) * z := fun z => by field_simp [h2piI, hI]
    rw [mul_add, h_simp1, h_int_sub, mul_sub]
    ring
  have h_diff_id : (psi1 y : ℂ) -
        (1 / (2 * Real.pi * Complex.I)) *
          rectIntegral (perronIntegrand y) (-(1 / 4 : ℝ)) 2 (-T) T =
      (1 / (2 * Real.pi : ℂ)) *
        ((∫ t : ℝ, perronIntegrand y (2 + Complex.I * t)) -
          ∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t)) -
      (1 / (2 * Real.pi * Complex.I)) *
        (∫ σ in (-(1 / 4 : ℝ))..2, (perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
          perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ)))) +
      (1 / (2 * Real.pi : ℂ)) *
        (∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)) := by
    rw [h_psi1', h_rect_split]
    ring
  have h_tail_bound : ‖(1 / (2 * Real.pi : ℂ)) *
      ((∫ t : ℝ, perronIntegrand y (2 + Complex.I * t)) -
        ∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t))‖ ≤ (C₂ / Real.pi) * y := by
    let S := Set.Ioc (-T) T
    have h_meas : MeasurableSet S := measurableSet_Ioc
    have h_add := MeasureTheory.integral_add_compl h_meas h_int2
    have h_iv : ∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t) =
        ∫ t in S, perronIntegrand y (2 + Complex.I * t) :=
      intervalIntegral.integral_of_le (by linarith)
    have h_sub_eq : (∫ t : ℝ, perronIntegrand y (2 + Complex.I * t)) -
        ∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t) =
        ∫ t in Sᶜ, perronIntegrand y (2 + Complex.I * t) := by
      rw [h_iv, ← h_add]; ring
    have h_compl_eq : Sᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
      ext t
      simp only [S, Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
      constructor
      · intro h
        by_cases hle : t ≤ -T
        · exact Or.inl hle
        · exact Or.inr (lt_of_not_ge (fun hleT => h ⟨lt_of_not_ge hle, hleT⟩))
      · rintro (hle | hgt) ⟨h1, h2⟩ <;> linarith
    have h_disj : Disjoint (Set.Iic (-T)) (Set.Ioi T) := by
      rw [Set.disjoint_left]
      intro t h1 h2
      have : t ≤ -T := h1
      have : T < t := h2
      linarith
    have h_norm_int : ‖∫ t in Sᶜ, perronIntegrand y (2 + Complex.I * t)‖ ≤
        ∫ t in Sᶜ, ‖perronIntegrand y (2 + Complex.I * t)‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have h_dom_Iic : IntegrableOn (fun t : ℝ => (C₂ * y ^ 3) * (t ^ 2)⁻¹) (Set.Iic (-T)) := by
      have h_eq : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Iic (-T)) := by
        refine integrableOn_inv_sq_of_abs_ge hT_pos measurableSet_Iic (fun t ht => ?_)
        have ht_le : t ≤ -T := ht
        rw [abs_of_neg (by linarith)]
        linarith
      exact h_eq.const_mul (C₂ * y ^ 3)
    have h_dom_Ioi : IntegrableOn (fun t : ℝ => (C₂ * y ^ 3) * (t ^ 2)⁻¹) (Set.Ioi T) := by
      have h_eq : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi T) := by
        refine integrableOn_inv_sq_of_abs_ge hT_pos measurableSet_Ioi (fun t ht => ?_)
        have ht_gt : T < t := ht
        rw [abs_of_pos (by linarith)]
        linarith
      exact h_eq.const_mul (C₂ * y ^ 3)
    have h_norm_le : ∀ t ∈ Sᶜ, ‖perronIntegrand y (2 + Complex.I * t)‖ ≤ (C₂ * y ^ 3) * (t ^ 2)⁻¹ := by
      intro t ht
      rw [h_compl_eq] at ht
      have ht_abs : T ≤ |t| := by
        rcases ht with h1 | h2
        · have : t ≤ -T := h1; rw [abs_of_neg (by linarith)]; linarith
        · have : T < t := h2; rw [abs_of_pos (by linarith)]; linarith
      have ht0 : t ≠ 0 := fun h => by rw [h, abs_zero] at ht_abs; linarith
      have h1 := h_vert2 t
      have h2 := norm_perronKernel_le hy_pos 2 t
      have h_im2 : |t| ≤ ‖(2 : ℂ) + Complex.I * t‖ := norm_ofReal_add_I_mul_ge_im 2 t
      have h_im3 : |t| ≤ ‖(3 : ℂ) + Complex.I * t‖ := norm_ofReal_add_I_mul_ge_im 3 t
      have h_prod : t ^ 2 ≤ ‖(2 : ℂ) + Complex.I * t‖ * ‖(3 : ℂ) + Complex.I * t‖ := by
        calc t ^ 2 = |t| * |t| := (sq_abs t).symm.trans (sq |t|)
          _ ≤ ‖(2 : ℂ) + Complex.I * t‖ * ‖(3 : ℂ) + Complex.I * t‖ :=
            mul_le_mul h_im2 h_im3 (abs_nonneg t) (norm_nonneg _)
      have hker : ‖perronKernel y ((2 : ℂ) + Complex.I * t)‖ ≤ y ^ 3 * (t ^ 2)⁻¹ := by
        calc ‖perronKernel y ((2 : ℂ) + Complex.I * t)‖
            ≤ y ^ (3 : ℝ) / (‖(2 : ℂ) + Complex.I * t‖ * ‖(3 : ℂ) + Complex.I * t‖) := by
              simpa [show ((2 + 1 : ℝ) : ℂ) = (3 : ℂ) by norm_num,
                show (2 : ℝ) + 1 = 3 by norm_num] using h2
          _ ≤ y ^ (3 : ℝ) / t ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_ne_zero ht0) h_prod
          _ = y ^ 3 * (t ^ 2)⁻¹ := by rw [div_eq_mul_inv, show y ^ (3 : ℝ) = y ^ 3 by norm_cast]
      calc ‖perronIntegrand y ((2 : ℂ) + Complex.I * t)‖
          = ‖-deriv riemannZeta (2 + Complex.I * t) / riemannZeta (2 + Complex.I * t)‖ *
              ‖perronKernel y ((2 : ℂ) + Complex.I * t)‖ := norm_mul _ _
        _ ≤ C₂ * (y ^ 3 * (t ^ 2)⁻¹) := mul_le_mul h1 hker (norm_nonneg _) (by positivity)
        _ = (C₂ * y ^ 3) * (t ^ 2)⁻¹ := by ring
    have h_int_norm_le : ∫ t in Sᶜ, ‖perronIntegrand y (2 + Complex.I * t)‖ ≤
        (C₂ * y ^ 3) * (2 / T) := by
      have h_int_sc : IntegrableOn (fun t : ℝ => (C₂ * y ^ 3) * (t ^ 2)⁻¹) Sᶜ := by
        rw [h_compl_eq]
        exact h_dom_Iic.union h_dom_Ioi
      have h_mono := MeasureTheory.setIntegral_mono_on h_int2.norm.integrableOn h_int_sc
        (h_meas.compl) h_norm_le
      rw [h_compl_eq, MeasureTheory.setIntegral_union h_disj measurableSet_Ioi h_dom_Iic h_dom_Ioi,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_Iic_inv_sq hT_pos, integral_Ioi_inv_sq hT_pos] at h_mono
      calc ∫ t in Sᶜ, ‖perronIntegrand y (2 + Complex.I * t)‖
          ≤ C₂ * y ^ 3 * T⁻¹ + C₂ * y ^ 3 * T⁻¹ := by rw [h_compl_eq]; exact h_mono
        _ = (C₂ * y ^ 3) * (2 / T) := by ring
    have h_c_norm : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h_sub_eq, norm_mul, h_c_norm]
    calc (1 / (2 * Real.pi)) * ‖∫ t in Sᶜ, perronIntegrand y (2 + Complex.I * t)‖
        ≤ (1 / (2 * Real.pi)) * ((C₂ * y ^ 3) * (2 / T)) := by
          gcongr
          exact le_trans h_norm_int h_int_norm_le
      _ = (C₂ / Real.pi) * (y ^ 3 / T) := by field_simp [Real.pi_ne_zero]
      _ ≤ (C₂ / Real.pi) * y := by gcongr
  have h_horiz_bound : ‖(1 / (2 * Real.pi * Complex.I)) *
      ∫ σ in (-(1 / 4 : ℝ))..2, (perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
        perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ)))‖ ≤
      ((9 / (4 * Real.pi)) * C₅ * C_horiz_log) * y := by
    have h_log_bound : (Real.log ((k : ℝ) + 10)) ^ 2 ≤ C_horiz_log * T := by
      have hk10_pos : (0 : ℝ) < (k : ℝ) + 10 := by linarith
      have h_rpow := Real.log_le_rpow_div hk10_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
      have hk10_le : (k : ℝ) + 10 ≤ 6 * T := by linarith [hT_mem.1, hk_ge2]
      have h_log_le : Real.log ((k : ℝ) + 10) ≤ 4 * (6 * T) ^ (1 / 4 : ℝ) := by
        calc Real.log ((k : ℝ) + 10)
            ≤ ((k : ℝ) + 10) ^ (1 / 4 : ℝ) / (1 / 4) := h_rpow
          _ = 4 * ((k : ℝ) + 10) ^ (1 / 4 : ℝ) := by ring
          _ ≤ 4 * (6 * T) ^ (1 / 4 : ℝ) := by gcongr
      have h_sq_rpow : ((6 * T) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (6 * T) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
        norm_num
      have hlog_nonneg : 0 ≤ Real.log ((k : ℝ) + 10) := Real.log_nonneg (by linarith)
      have hsqrt_le_T : Real.sqrt T ≤ T := by
        rw [Real.sqrt_le_iff]
        refine ⟨hT_pos.le, ?_⟩
        calc T = 1 * T := (one_mul T).symm
          _ ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) hT_pos.le
          _ = T ^ 2 := (sq T).symm
      calc (Real.log ((k : ℝ) + 10)) ^ 2
          ≤ (4 * (6 * T) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nonneg h_log_le 2
        _ = 16 * Real.sqrt (6 * T) := by rw [mul_pow, h_sq_rpow]; norm_num
        _ = 16 * Real.sqrt 6 * Real.sqrt T := by rw [Real.sqrt_mul (by norm_num)]; ring
        _ ≤ C_horiz_log * T := by dsimp [C_horiz_log]; gcongr
    have h_pt_bound : ∀ σ ∈ Set.uIoc (-(1 / 4 : ℝ)) 2,
        ‖perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
          perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ))‖ ≤
          2 * C₅ * C_horiz_log * y := by
      intro σ hσ
      rw [Set.uIoc_of_le (by norm_num)] at hσ
      have hσ_mem : σ ∈ Set.Icc (-(1 / 4 : ℝ)) 2 := ⟨hσ.1.le, hσ.2⟩
      have h_single : ∀ (s_im : ℝ), |s_im| = T →
          ‖logDeriv riemannZeta ((σ : ℂ) + Complex.I * s_im)‖ ≤ C₅ * (Real.log ((k : ℝ) + 10)) ^ 2 →
          ‖perronIntegrand y ((σ : ℂ) + Complex.I * s_im)‖ ≤ C₅ * C_horiz_log * y := by
        intro s_im hs_im hld
        have hker_le := norm_perronKernel_le hy_pos σ s_im
        have hy_rpow : y ^ (σ + 1) ≤ y ^ 3 := by
          have hy3 : y ^ (3 : ℝ) = y ^ 3 := by norm_cast
          rw [← hy3]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ_mem.2])
        have h_im1 : T ≤ ‖(σ : ℂ) + Complex.I * s_im‖ := by
          simpa [hs_im] using norm_ofReal_add_I_mul_ge_im σ s_im
        have h_im2 : T ≤ ‖((σ + 1 : ℝ) : ℂ) + Complex.I * s_im‖ := by
          simpa [hs_im] using norm_ofReal_add_I_mul_ge_im (σ + 1) s_im
        have h_prod : T ^ 2 ≤ ‖(σ : ℂ) + Complex.I * s_im‖ * ‖((σ + 1 : ℝ) : ℂ) + Complex.I * s_im‖ := by
          calc T ^ 2 = T * T := sq T
            _ ≤ _ := mul_le_mul h_im1 h_im2 hT_pos.le (norm_nonneg _)
        have hker' : ‖perronKernel y ((σ : ℂ) + Complex.I * s_im)‖ ≤ y ^ 3 / T ^ 2 :=
          le_trans hker_le (div_le_div₀ (by positivity) hy_rpow (by positivity) h_prod)
        have hlog_eq : ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * s_im) /
            riemannZeta ((σ : ℂ) + Complex.I * s_im)‖ =
            ‖logDeriv riemannZeta ((σ : ℂ) + Complex.I * s_im)‖ := by
          rw [logDeriv_apply, neg_div, norm_neg]
        calc ‖perronIntegrand y ((σ : ℂ) + Complex.I * s_im)‖
            = ‖logDeriv riemannZeta ((σ : ℂ) + Complex.I * s_im)‖ *
                ‖perronKernel y ((σ : ℂ) + Complex.I * s_im)‖ := by
              rw [perronIntegrand, norm_mul, hlog_eq]
          _ ≤ (C₅ * (Real.log ((k : ℝ) + 10)) ^ 2) * (y ^ 3 / T ^ 2) :=
              mul_le_mul hld hker' (norm_nonneg _) (by positivity)
          _ ≤ (C₅ * (C_horiz_log * T)) * (y ^ 3 / T ^ 2) := by gcongr
          _ = C₅ * C_horiz_log * (y ^ 3 / T) := by field_simp [hT_pos.ne']
          _ ≤ C₅ * C_horiz_log * y := by gcongr
      have h_plus : ‖perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ))‖ ≤ C₅ * C_horiz_log * y :=
        h_single T (abs_of_pos hT_pos) (h_horiz σ hσ_mem).2.2.1
      have h_minus : ‖perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ))‖ ≤ C₅ * C_horiz_log * y := by
        have heq : (σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ) = (σ : ℂ) - Complex.I * T := by push_cast; ring
        refine h_single (-T) (by rw [abs_neg, abs_of_pos hT_pos]) ?_
        rw [heq]
        exact (h_horiz σ hσ_mem).2.2.2
      calc ‖perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
            perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ))‖
          ≤ ‖perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ))‖ +
              ‖perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ))‖ := norm_sub_le _ _
        _ ≤ C₅ * C_horiz_log * y + C₅ * C_horiz_log * y := add_le_add h_minus h_plus
        _ = 2 * C₅ * C_horiz_log * y := by ring
    have h_int_norm := intervalIntegral.norm_integral_le_of_norm_le_const h_pt_bound
    have h_c_norm : ‖(1 / (2 * Real.pi * Complex.I))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one,
        show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, h_c_norm]
    calc (1 / (2 * Real.pi)) * ‖∫ σ in (-(1 / 4 : ℝ))..2, _‖
        ≤ (1 / (2 * Real.pi)) * ((2 * C₅ * C_horiz_log * y) * |(2 : ℝ) - -(1 / 4 : ℝ)|) := by
          gcongr
      _ = ((9 / (4 * Real.pi)) * C₅ * C_horiz_log) * y := by
          rw [show |(2 : ℝ) - -(1 / 4 : ℝ)| = 9 / 4 by norm_num]
          ring
  have h_left_bound : ‖(1 / (2 * Real.pi : ℂ)) *
      ∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖ ≤
      (C₆ * C_left_int / (2 * Real.pi)) * y := by
    have hy34 : y ^ (3 / 4 : ℝ) ≤ y := by
      calc y ^ (3 / 4 : ℝ) ≤ y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = y := Real.rpow_one y
    have h_int_lhs : IntervalIntegrable (fun t : ℝ => ‖perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖)
        volume (-T) T := h_cont_nq.norm.continuousOn.intervalIntegrable
    have h_int_rhs : IntervalIntegrable
        (fun t : ℝ => (C₆ * y ^ (3 / 4 : ℝ)) * (Real.log (|t| + 10) / (1 / 16 + t ^ 2)))
        volume (-T) T := by
      have hcont_r : Continuous (fun t : ℝ => (C₆ * y ^ (3 / 4 : ℝ)) * (Real.log (|t| + 10) / (1 / 16 + t ^ 2))) := by
        refine Continuous.const_mul (Continuous.div ?_ (continuous_const.add (continuous_id.pow 2))
          (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg t)))) _
        exact Real.continuousOn_log.comp_continuous (continuous_abs.add continuous_const)
          (fun t => ne_of_gt (by linarith [abs_nonneg t]))
      exact hcont_r.continuousOn.intervalIntegrable
    have h_pt_nq : ∀ t : ℝ,
        ‖perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖ ≤
          (C₆ * y ^ (3 / 4 : ℝ)) * (Real.log (|t| + 10) / (1 / 16 + t ^ 2)) := by
      intro t
      have hld := (h_negq t).2
      have hker := norm_perronKernel_le hy_pos (-(1 / 4 : ℝ)) t
      have h_n1 : 1 / 16 + t ^ 2 ≤ ‖(-(1 / 4 : ℝ) : ℂ) + Complex.I * t‖ ^ 2 := by
        calc (1 / 16 : ℝ) + t ^ 2 = (-(1 / 4 : ℝ)) ^ 2 + t ^ 2 := by norm_num
          _ ≤ ‖(-(1 / 4 : ℝ) : ℂ) + Complex.I * t‖ ^ 2 := by
            simpa using norm_ofReal_add_I_mul_sq (-(1 / 4 : ℝ)) t
      have h_n2 : 1 / 16 + t ^ 2 ≤ ‖((-(1 / 4 : ℝ) + 1 : ℝ) : ℂ) + Complex.I * t‖ ^ 2 := by
        have h := norm_ofReal_add_I_mul_sq (-(1 / 4 : ℝ) + 1) t
        have hle : (1 / 16 : ℝ) + t ^ 2 ≤ (-(1 / 4 : ℝ) + 1) ^ 2 + t ^ 2 := by norm_num
        exact le_trans hle h
      have h_prod : 1 / 16 + t ^ 2 ≤
          ‖(-(1 / 4 : ℝ) : ℂ) + Complex.I * t‖ * ‖((-(1 / 4 : ℝ) + 1 : ℝ) : ℂ) + Complex.I * t‖ := by
        have hsq : (1 / 16 + t ^ 2) ^ 2 ≤
            (‖(-(1 / 4 : ℝ) : ℂ) + Complex.I * t‖ * ‖((-(1 / 4 : ℝ) + 1 : ℝ) : ℂ) + Complex.I * t‖) ^ 2 := by
          calc (1 / 16 + t ^ 2) ^ 2 = (1 / 16 + t ^ 2) * (1 / 16 + t ^ 2) := sq _
            _ ≤ _ := mul_le_mul h_n1 h_n2 (by positivity) (by positivity)
            _ = _ := by ring
        exact le_of_sq_le_sq hsq (by positivity)
      have hker' : ‖perronKernel y (-(1 / 4 : ℝ) + Complex.I * t)‖ ≤
          y ^ (3 / 4 : ℝ) / (1 / 16 + t ^ 2) := by
        calc ‖perronKernel y (-(1 / 4 : ℝ) + Complex.I * t)‖
            ≤ y ^ (-(1 / 4 : ℝ) + 1) / _ := by simpa using hker
          _ = y ^ (3 / 4 : ℝ) / _ := by norm_num
          _ ≤ y ^ (3 / 4 : ℝ) / (1 / 16 + t ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_prod
      have hlog_eq : ‖-deriv riemannZeta (-(1 / 4 : ℝ) + Complex.I * t) /
          riemannZeta (-(1 / 4 : ℝ) + Complex.I * t)‖ =
          ‖logDeriv riemannZeta (-(1 / 4 : ℝ) + Complex.I * t)‖ := by
        rw [logDeriv_apply, neg_div, norm_neg]
      have hlog_nn : 0 ≤ Real.log (|t| + 10) := Real.log_nonneg (by linarith [abs_nonneg t])
      calc ‖perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖
          = ‖logDeriv riemannZeta (-(1 / 4 : ℝ) + Complex.I * t)‖ *
              ‖perronKernel y (-(1 / 4 : ℝ) + Complex.I * t)‖ := by
            rw [perronIntegrand, norm_mul, hlog_eq]
        _ ≤ (C₆ * Real.log (|t| + 10)) * (y ^ (3 / 4 : ℝ) / (1 / 16 + t ^ 2)) :=
            mul_le_mul hld hker' (norm_nonneg _) (mul_nonneg hC₆_pos.le hlog_nn)
        _ = (C₆ * y ^ (3 / 4 : ℝ)) * (Real.log (|t| + 10) / (1 / 16 + t ^ 2)) := by ring
    have h_norm_int : ‖∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖ ≤
        ∫ t in (-T)..T, ‖perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith : -T ≤ T)
    have h_mono := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) h_int_lhs h_int_rhs
      (fun t _ => h_pt_nq t)
    rw [intervalIntegral.integral_const_mul] at h_mono
    have h_bd := neg_quarter_integral_bound hT_ge2
    have h_c_norm : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, h_c_norm]
    calc (1 / (2 * Real.pi)) * ‖∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖
        ≤ (1 / (2 * Real.pi)) * ((C₆ * y ^ (3 / 4 : ℝ)) * C_left_int) := by
          gcongr
          calc ‖∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖
              ≤ ∫ t in (-T)..T, ‖perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t)‖ := h_norm_int
            _ ≤ (C₆ * y ^ (3 / 4 : ℝ)) * ∫ t in (-T)..T, Real.log (|t| + 10) / (1 / 16 + t ^ 2) := h_mono
            _ ≤ (C₆ * y ^ (3 / 4 : ℝ)) * C_left_int := by gcongr
      _ ≤ (1 / (2 * Real.pi)) * ((C₆ * y) * C_left_int) := by gcongr
      _ = (C₆ * C_left_int / (2 * Real.pi)) * y := by ring
  rw [h_diff_id]
  have htri1 := norm_add_le
    ((1 / (2 * Real.pi : ℂ)) *
        ((∫ t : ℝ, perronIntegrand y (2 + Complex.I * t)) -
          ∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t)) -
      (1 / (2 * Real.pi * Complex.I)) *
        ∫ σ in (-(1 / 4 : ℝ))..2, (perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
          perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ))))
    ((1 / (2 * Real.pi : ℂ)) *
        ∫ t in (-T)..T, perronIntegrand y (-(1 / 4 : ℝ) + Complex.I * t))
  have htri2 := norm_sub_le
    ((1 / (2 * Real.pi : ℂ)) *
        ((∫ t : ℝ, perronIntegrand y (2 + Complex.I * t)) -
          ∫ t in (-T)..T, perronIntegrand y (2 + Complex.I * t)))
    ((1 / (2 * Real.pi * Complex.I)) *
        ∫ σ in (-(1 / 4 : ℝ))..2, (perronIntegrand y ((σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) -
          perronIntegrand y ((σ : ℂ) + Complex.I * (T : ℂ))))
  dsimp [C_err]
  linarith

/-!
### Section 3: Unconditional Von Koch Sufficiency (`RiemannHypothesis → PsiBound → KochBound`)
-/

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

private lemma zero_sum_diff_bound_of_RH (hRH : RiemannHypothesis) :
    ∃ B_z > 0, ∀ x T y₁ y₂ : ℝ, 4 ≤ x → Real.sqrt x ^ 2 ≤ T →
      2 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 2 * x → y₂ - y₁ = Real.sqrt x →
      ‖(∑ ρ ∈ zetaNontrivialZerosUpTo T,
          (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) /
            ((Real.sqrt x : ℂ) * ρ * (ρ + 1)))‖ ≤
        B_z * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨B, hB_pos, hB_bound⟩ := sum_abs_inv_gamma_bound
  obtain ⟨D, hD_pos, hD_bound⟩ := sum_inv_gamma_sq_gt_bound
  let B_z : ℝ := Real.sqrt 2 * B + 2 * Real.sqrt 2 * D / Real.log 4
  refine ⟨B_z, by positivity, fun x T y₁ y₂ hx hxT hy₁ hy₁₂ hy₂x hdiff => ?_⟩
  let S : ℝ := Real.sqrt x
  have hx_pos : 0 < x := by linarith
  have hS_ge2 : 2 ≤ S := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hS_pos : 0 < S := by linarith
  have hS_le_T : S ≤ T := by
    have hS_le_S2 : S ≤ S ^ 2 := by
      calc S = S * 1 := (mul_one S).symm
        _ ≤ S * S := mul_le_mul_of_nonneg_left (by linarith) hS_pos.le
        _ = S ^ 2 := (sq S).symm
    exact le_trans hS_le_S2 hxT
  let lowZeros := zetaNontrivialZerosUpTo S
  let highZeros := (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|)
  have hsplit : zetaNontrivialZerosUpTo T = lowZeros ∪ highZeros := by
    ext ρ
    simp only [lowZeros, highZeros, Finset.mem_union, Finset.mem_filter,
      zetaNontrivialZerosUpTo_eq_filter hS_le_T]
    constructor
    · intro hmem
      rcases le_or_gt |ρ.im| S with hle | hgt
      · exact Or.inl ⟨hmem, hle⟩
      · exact Or.inr ⟨hmem, hgt⟩
    · rintro (⟨hmem, _⟩ | ⟨hmem, _⟩) <;> exact hmem
  have hdisj : Disjoint lowZeros highZeros := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have hle := (mem_zetaNontrivialZerosUpTo_iff.1 h1).2.2
    have hgt := (Finset.mem_filter.1 h2).2
    linarith
  have hlow_bound : ‖∑ ρ ∈ lowZeros,
      (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) /
        ((S : ℂ) * ρ * (ρ + 1))‖ ≤
      (Real.sqrt 2 * B) * S * (Real.log x) ^ 2 := by
    have h_term : ∀ ρ ∈ lowZeros,
        ‖(zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) /
          ((S : ℂ) * ρ * (ρ + 1))‖ ≤
          Real.sqrt 2 * S * ((zetaZeroMult ρ : ℝ) / |ρ.im|) := by
      intro ρ hρ
      rcases zetaNontrivialZerosUpTo_spec hρ with ⟨hζ, hnt, hne1, hre_pos, _, him0, _⟩
      have hre : ρ.re = 1 / 2 := hRH ρ hζ hnt hne1
      have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hre_pos; simp at hre_pos
      have hρ1 : ρ + 1 ≠ 0 := fun h => by
        have := congrArg Complex.re h
        simp at this
        linarith
      have hS_c : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
      have h_ftc := cpow_add_one_diff_eq_integral (by linarith : 0 < y₁) hy₁₂ ρ
      have h_eq : (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) /
            ((S : ℂ) * ρ * (ρ + 1)) =
          ((zetaZeroMult ρ : ℂ) / ((S : ℂ) * ρ)) * ∫ u in y₁..y₂, (u : ℂ) ^ ρ := by
        rw [h_ftc]
        field_simp [hS_c, hρ0, hρ1]
      have h_int_bd : ‖∫ u in y₁..y₂, (u : ℂ) ^ ρ‖ ≤ Real.sqrt (2 * x) * S := by
        have h_pt : ∀ u ∈ Set.uIoc y₁ y₂, ‖(u : ℂ) ^ ρ‖ ≤ Real.sqrt (2 * x) := by
          intro u hu
          rw [Set.uIoc_of_le hy₁₂] at hu
          have hu_pos : 0 < u := by linarith [hu.1]
          have hnorm : ‖(u : ℂ) ^ ρ‖ = Real.sqrt u := by
            simpa [Real.norm_eq_abs, abs_of_pos hu_pos, hre, Real.sqrt_eq_rpow] using
              Complex.norm_cpow_eq_rpow_re_of_pos hu_pos ρ
          rw [hnorm]
          exact Real.sqrt_le_sqrt (le_trans hu.2 hy₂x)
        have h_n := intervalIntegral.norm_integral_le_of_norm_le_const h_pt
        rw [abs_of_nonneg (sub_nonneg.2 hy₁₂), hdiff] at h_n
        exact h_n
      have h_im_le : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
      have him_pos : 0 < |ρ.im| := abs_pos.mpr him0
      rw [h_eq, norm_mul, norm_div, norm_mul, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
      calc ((zetaZeroMult ρ : ℝ) / (S * ‖ρ‖)) * ‖∫ u in y₁..y₂, (u : ℂ) ^ ρ‖
          ≤ ((zetaZeroMult ρ : ℝ) / (S * |ρ.im|)) * (Real.sqrt (2 * x) * S) := by
            gcongr
        _ = Real.sqrt (2 * x) * ((zetaZeroMult ρ : ℝ) / |ρ.im|) := by
            field_simp [hS_pos.ne', him_pos.ne']
        _ = Real.sqrt 2 * S * ((zetaZeroMult ρ : ℝ) / |ρ.im|) := by
            rw [Real.sqrt_mul (by norm_num)]
    have hlogS : Real.log S ≤ Real.log x :=
      Real.log_le_log hS_pos (by
        calc S = Real.sqrt x := rfl
          _ ≤ x := Real.sqrt_le_iff.2 ⟨hx_pos.le, by
              calc x = 1 * x := (one_mul x).symm
                _ ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
                _ = x ^ 2 := (sq x).symm⟩)
    have hlogS_nonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
    calc ‖∑ ρ ∈ lowZeros, _‖
        ≤ ∑ ρ ∈ lowZeros, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ lowZeros, Real.sqrt 2 * S * ((zetaZeroMult ρ : ℝ) / |ρ.im|) :=
          Finset.sum_le_sum h_term
      _ = Real.sqrt 2 * S * ∑ ρ ∈ lowZeros, (zetaZeroMult ρ : ℝ) / |ρ.im| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt 2 * S * (B * (Real.log S) ^ 2) := by
          gcongr
          exact hB_bound S hS_ge2
      _ ≤ Real.sqrt 2 * S * (B * (Real.log x) ^ 2) := by
          gcongr
      _ = (Real.sqrt 2 * B) * S * (Real.log x) ^ 2 := by ring
  have hhigh_single : ∀ y : ℝ, 2 ≤ y → y ≤ 2 * x →
      ‖∑ ρ ∈ highZeros, (zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / ((S : ℂ) * ρ * (ρ + 1))‖ ≤
        (Real.sqrt 2 * D / Real.log 4) * S * (Real.log x) ^ 2 := by
    intro y hy2 hy2x
    have hy_pos : 0 < y := by linarith
    have h_term : ∀ ρ ∈ highZeros,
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
          simp only [Complex.add_re, Complex.one_re, hre]
          norm_num
        rw [h1, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy_pos,
          Real.rpow_one, Real.sqrt_eq_rpow]
      have hnum_le : y * Real.sqrt y / S ≤ 2 * Real.sqrt 2 * x := by
        have hsqrt_le : Real.sqrt y ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hy2x
        rw [Real.sqrt_mul (by norm_num)] at hsqrt_le
        calc y * Real.sqrt y / S
            ≤ (2 * x) * (Real.sqrt 2 * S) / S := by gcongr
          _ = 2 * Real.sqrt 2 * x := by field_simp [hS_pos.ne']
      have h_im1 : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
      have h_im2 : |ρ.im| ≤ ‖ρ + 1‖ := by
        have h := Complex.abs_im_le_norm (ρ + 1)
        simpa using h
      have h_prod : (ρ.im) ^ 2 ≤ ‖ρ‖ * ‖ρ + 1‖ := by
        calc (ρ.im) ^ 2 = |ρ.im| * |ρ.im| := (sq_abs ρ.im).symm.trans (sq _)
          _ ≤ ‖ρ‖ * ‖ρ + 1‖ := mul_le_mul h_im1 h_im2 (abs_nonneg _) (norm_nonneg _)
      have him_pos : 0 < |ρ.im| := by linarith
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hS_pos.le, hnum]
      calc (zetaZeroMult ρ : ℝ) * (y * Real.sqrt y) / (S * ‖ρ‖ * ‖ρ + 1‖)
          = (y * Real.sqrt y / S) * ((zetaZeroMult ρ : ℝ) / (‖ρ‖ * ‖ρ + 1‖)) := by ring
        _ ≤ (2 * Real.sqrt 2 * x) * ((zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2) := by
            gcongr
    have hlogS_le : Real.log S = Real.log x / 2 := by
      dsimp [S]
      rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]
      ring
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlogx : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hx_eq : x = S * S := (Real.mul_self_sqrt hx_pos.le).symm
    calc ‖∑ ρ ∈ highZeros, _‖
        ≤ ∑ ρ ∈ highZeros, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ highZeros, (2 * Real.sqrt 2 * x) * ((zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2) :=
          Finset.sum_le_sum h_term
      _ = (2 * Real.sqrt 2 * x) * ∑ ρ ∈ highZeros, (zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * Real.sqrt 2 * x) * (D * Real.log S / S) := by
          gcongr
          exact hD_bound S T hS_ge2 hxT
      _ = Real.sqrt 2 * D * S * Real.log x := by
          rw [hlogS_le, hx_eq]
          field_simp [hS_pos.ne']
      _ ≤ Real.sqrt 2 * D * S * (Real.log x * (Real.log x / Real.log 4)) := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) ((one_le_div hlog4).2 hlogx)
      _ = (Real.sqrt 2 * D / Real.log 4) * S * (Real.log x) ^ 2 := by ring
  have hhigh_bound : ‖∑ ρ ∈ highZeros,
      (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) /
        ((S : ℂ) * ρ * (ρ + 1))‖ ≤
      (2 * Real.sqrt 2 * D / Real.log 4) * S * (Real.log x) ^ 2 := by
    have h_eq : ∑ ρ ∈ highZeros,
        (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) /
          ((S : ℂ) * ρ * (ρ + 1)) =
        (∑ ρ ∈ highZeros, (zetaZeroMult ρ : ℂ) * (y₂ : ℂ) ^ (ρ + 1) / ((S : ℂ) * ρ * (ρ + 1))) -
        (∑ ρ ∈ highZeros, (zetaZeroMult ρ : ℂ) * (y₁ : ℂ) ^ (ρ + 1) / ((S : ℂ) * ρ * (ρ + 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun ρ _ => by ring)
    rw [h_eq]
    have hb2 := hhigh_single y₂ (le_trans hy₁ hy₁₂) hy₂x
    have hb1 := hhigh_single y₁ hy₁ (le_trans hy₁₂ hy₂x)
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ (Real.sqrt 2 * D / Real.log 4) * S * (Real.log x) ^ 2 +
            (Real.sqrt 2 * D / Real.log 4) * S * (Real.log x) ^ 2 := add_le_add hb2 hb1
      _ = (2 * Real.sqrt 2 * D / Real.log 4) * S * (Real.log x) ^ 2 := by ring
  rw [hsplit, Finset.sum_union hdisj]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (Real.sqrt 2 * B) * S * (Real.log x) ^ 2 +
          (2 * Real.sqrt 2 * D / Real.log 4) * S * (Real.log x) ^ 2 :=
        add_le_add hlow_bound hhigh_bound
    _ = B_z * S * (Real.log x) ^ 2 := by dsimp [B_z]; ring

/-- **Von Koch's Sufficiency Theorem (100% Unconditional)**:
    If the Riemann Hypothesis holds, then `|ψ(x) - x| ≤ M * √x * (log x)^2` for all `x ≥ 2`. -/
theorem psiBound_of_riemannHypothesis (hRH : RiemannHypothesis) : PsiBound := by
  obtain ⟨C_err, hC_err_pos, hexpl⟩ := psi1_explicit_formula_of_RH hRH
  obtain ⟨B_z, hB_z_pos, hzdiff⟩ := zero_sum_diff_bound_of_RH hRH
  let c₀ : ℂ := -deriv riemannZeta 0 / riemannZeta 0
  let M_big : ℝ := 1 / 2 + B_z + (‖c₀‖ + 4 * C_err) / (Real.log 4) ^ 2
  let M_small : ℝ := ((Real.log 4 + 4) * 4 + 4) / (Real.sqrt 2 * (Real.log 2) ^ 2)
  refine ⟨max M_big M_small, by positivity, fun x hx => ?_⟩
  by_cases hx4 : 4 ≤ x
  · let h : ℝ := Real.sqrt x
    have hx_pos : 0 < x := by linarith
    have hh2 : 2 ≤ h := by
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx4
    have hh_pos : 0 < h := by linarith
    have hh_le_half : h ≤ x / 2 := by
      have hh_sq : h * h = x := Real.mul_self_sqrt hx_pos.le
      calc h = (h * 2) / 2 := by ring
        _ ≤ (h * h) / 2 := by gcongr
        _ = x / 2 := by rw [hh_sq]
    have hxm_ge2 : 2 ≤ x - h := by linarith
    have hxp_le2x : x + h ≤ 2 * x := by linarith
    have hx_le2x : x ≤ 2 * x := by linarith
    let k : ℕ := max 2 (Nat.ceil ((x + h) ^ 2))
    have hk2 : 2 ≤ k := le_max_left _ _
    have hxp_sq_le_k : (x + h) ^ 2 ≤ (k : ℝ) := by
      have hk_ceil : Nat.ceil ((x + h) ^ 2) ≤ k := le_max_right 2 (Nat.ceil ((x + h) ^ 2))
      exact le_trans (Nat.le_ceil ((x + h) ^ 2)) (by exact_mod_cast hk_ceil)
    have hx_sq_le_k : x ^ 2 ≤ (k : ℝ) := by
      have : x ^ 2 ≤ (x + h) ^ 2 := by gcongr; linarith
      exact le_trans this hxp_sq_le_k
    have hxm_sq_le_k : (x - h) ^ 2 ≤ (k : ℝ) := by
      have : (x - h) ^ 2 ≤ (x + h) ^ 2 := by gcongr; linarith
      exact le_trans this hxp_sq_le_k
    obtain ⟨T, hT_mem, _, h_y_bound⟩ := hexpl k hk2
    have hT_ge_sq : h ^ 2 ≤ T := by
      have : h ^ 2 ≤ (x + h) ^ 2 := by gcongr; linarith
      exact le_trans (le_trans this hxp_sq_le_k) hT_mem.1
    have h_diff_bound : ∀ y₁ y₂ : ℝ, 2 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 2 * x → y₂ - y₁ = h →
        y₁ ^ 2 ≤ (k : ℝ) → y₂ ^ 2 ≤ (k : ℝ) →
        |(psi1 y₂ - psi1 y₁) / h - ((y₂ ^ 2 - y₁ ^ 2) / (2 * h))| ≤
          (B_z + (‖c₀‖ + 4 * C_err) / (Real.log 4) ^ 2) * h * (Real.log x) ^ 2 := by
      intro y₁ y₂ hy₁ hy₁₂ hy₂x hy_diff hy₁k hy₂k
      let M_fun (y : ℝ) : ℂ :=
        (y : ℂ) ^ 2 / 2 + c₀ * (y : ℂ) -
          ∑ ρ ∈ zetaNontrivialZerosUpTo T,
            (zetaZeroMult ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))
      have hb1 := h_y_bound y₁ hy₁ hy₁k
      have hb2 := h_y_bound y₂ (le_trans hy₁ hy₁₂) hy₂k
      have h_id_c : (((psi1 y₂ - psi1 y₁) / h : ℝ) : ℂ) - (((y₂ ^ 2 - y₁ ^ 2) / (2 * h) : ℝ) : ℂ) =
          (((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)) / (h : ℂ) + c₀ -
            ∑ ρ ∈ zetaNontrivialZerosUpTo T,
              (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) /
                ((h : ℂ) * ρ * (ρ + 1)) := by
        have h_c₀_diff : c₀ * (y₂ : ℂ) - c₀ * (y₁ : ℂ) = c₀ * (h : ℂ) := by
          have : (y₂ : ℂ) - (y₁ : ℂ) = (h : ℂ) := by exact_mod_cast hy_diff
          calc c₀ * (y₂ : ℂ) - c₀ * (y₁ : ℂ) = c₀ * ((y₂ : ℂ) - (y₁ : ℂ)) := by ring
            _ = c₀ * (h : ℂ) := by rw [this]
        have h_sum_diff :
            (∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℂ) * (y₂ : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) -
            (∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℂ) * (y₁ : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) =
            ∑ ρ ∈ zetaNontrivialZerosUpTo T,
              (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun ρ _ => by ring)
        have h_sum_div :
            (∑ ρ ∈ zetaNontrivialZerosUpTo T,
              (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1))) / (h : ℂ) =
            ∑ ρ ∈ zetaNontrivialZerosUpTo T,
              (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / ((h : ℂ) * ρ * (ρ + 1)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun ρ _ => ?_)
          rw [div_div]
          congr 1
          ring
        have h_hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
        push_cast
        calc (((psi1 y₂ : ℂ) - (psi1 y₁ : ℂ)) / (h : ℂ)) - (((y₂ : ℂ) ^ 2 - (y₁ : ℂ) ^ 2) / (2 * (h : ℂ)))
            = ((psi1 y₂ : ℂ) - (y₂ : ℂ) ^ 2 / 2 - ((psi1 y₁ : ℂ) - (y₁ : ℂ) ^ 2 / 2)) / (h : ℂ) := by
              field_simp [h_hc]; ring
          _ = (((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁) +
                (c₀ * (y₂ : ℂ) - c₀ * (y₁ : ℂ)) -
                ((∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℂ) * (y₂ : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) -
                  (∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℂ) * (y₁ : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))))) / (h : ℂ) := by
              dsimp [M_fun]; ring
          _ = (((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)) / (h : ℂ) + c₀ -
                ∑ ρ ∈ zetaNontrivialZerosUpTo T,
                  (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) /
                    ((h : ℂ) * ρ * (ρ + 1)) := by
              rw [h_c₀_diff, h_sum_diff, sub_div, add_div, h_sum_div]
              congr 2
              field_simp [h_hc]
      have h_norm_eq : |(psi1 y₂ - psi1 y₁) / h - ((y₂ ^ 2 - y₁ ^ 2) / (2 * h))| =
          ‖(((psi1 y₂ - psi1 y₁) / h : ℝ) : ℂ) - (((y₂ ^ 2 - y₁ ^ 2) / (2 * h) : ℝ) : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h_err_div : ‖(((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)) / (h : ℂ)‖ ≤ 4 * C_err * h := by
        have h_y12_sum : y₂ + y₁ ≤ 4 * x := by linarith
        have hx_eq : x = h * h := (Real.mul_self_sqrt hx_pos.le).symm
        calc ‖(((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)) / (h : ℂ)‖
            = ‖((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)‖ / h := by
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
          _ ≤ (‖(psi1 y₂ : ℂ) - M_fun y₂‖ + ‖(psi1 y₁ : ℂ) - M_fun y₁‖) / h := by
              gcongr; exact norm_sub_le _ _
          _ ≤ (C_err * y₂ + C_err * y₁) / h := by gcongr
          _ = C_err * (y₂ + y₁) / h := by ring
          _ ≤ C_err * (4 * x) / h := by gcongr
          _ = 4 * C_err * h := by rw [hx_eq]; field_simp [hh_pos.ne']
      have h_z_bd := hzdiff x T y₁ y₂ hx4 hT_ge_sq hy₁ hy₁₂ hy₂x hy_diff
      have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have hlogx : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx4
      have h_1_le_sq : 1 ≤ (Real.log x) ^ 2 / (Real.log 4) ^ 2 := by
        rw [one_le_div (pow_pos hlog4 2)]
        exact pow_le_pow_left₀ hlog4.le hlogx 2
      have h_const_bd : ‖c₀‖ + 4 * C_err * h ≤
          ((‖c₀‖ + 4 * C_err) / (Real.log 4) ^ 2) * h * (Real.log x) ^ 2 := by
        have hc0_le : ‖c₀‖ ≤ ‖c₀‖ * h := by
          calc ‖c₀‖ = ‖c₀‖ * 1 := (mul_one _).symm
            _ ≤ ‖c₀‖ * h := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        calc ‖c₀‖ + 4 * C_err * h
            ≤ (‖c₀‖ + 4 * C_err) * h := by linarith
          _ = (‖c₀‖ + 4 * C_err) * h * 1 := (mul_one _).symm
          _ ≤ (‖c₀‖ + 4 * C_err) * h * ((Real.log x) ^ 2 / (Real.log 4) ^ 2) := by
              gcongr
          _ = ((‖c₀‖ + 4 * C_err) / (Real.log 4) ^ 2) * h * (Real.log x) ^ 2 := by ring
      rw [h_norm_eq, h_id_c]
      have htri1 := norm_sub_le
        ((((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)) / (h : ℂ) + c₀)
        (∑ ρ ∈ zetaNontrivialZerosUpTo T,
          (zetaZeroMult ρ : ℂ) * ((y₂ : ℂ) ^ (ρ + 1) - (y₁ : ℂ) ^ (ρ + 1)) / ((h : ℂ) * ρ * (ρ + 1)))
      have htri2 := norm_add_le
        ((((psi1 y₂ : ℂ) - M_fun y₂) - ((psi1 y₁ : ℂ) - M_fun y₁)) / (h : ℂ)) c₀
      linarith [h_err_div, h_z_bd, h_const_bd]
    have h_fwd := h_diff_bound x (x + h) (by linarith) (by linarith) hxp_le2x (by ring) hx_sq_le_k hxp_sq_le_k
    have h_bwd := h_diff_bound (x - h) x hxm_ge2 (by linarith) hx_le2x (by ring) hxm_sq_le_k hx_sq_le_k
    have h_fwd_main : ((x + h) ^ 2 - x ^ 2) / (2 * h) = x + h / 2 := by
      field_simp [hh_pos.ne']; ring
    have h_bwd_main : (x ^ 2 - (x - h) ^ 2) / (2 * h) = x - h / 2 := by
      field_simp [hh_pos.ne']; ring
    rw [h_fwd_main] at h_fwd
    rw [h_bwd_main] at h_bwd
    have hsand := psi1_monotonicity_sandwich hh_pos (by linarith : h < x)
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlogx : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx4
    have h1_le_log4 : 1 ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have h_1_le_sq : 1 ≤ (Real.log x) ^ 2 := by
      have h1_le_logx : 1 ≤ Real.log x := le_trans h1_le_log4 hlogx
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ (Real.log x) ^ 2 := pow_le_pow_left₀ (by norm_num) h1_le_logx 2
    have hh_half_bd : h / 2 ≤ (1 / 2 : ℝ) * h * (Real.log x) ^ 2 := by
      calc h / 2 = (1 / 2 : ℝ) * h * 1 := by ring
        _ ≤ (1 / 2 : ℝ) * h * (Real.log x) ^ 2 := by gcongr
    have h_upper : Chebyshev.psi x - x ≤ M_big * h * (Real.log x) ^ 2 := by
      have h1 : (psi1 (x + h) - psi1 x) / h - (x + h / 2) ≤
          (B_z + (‖c₀‖ + 4 * C_err) / (Real.log 4) ^ 2) * h * (Real.log x) ^ 2 :=
        le_trans (le_abs_self _) h_fwd
      dsimp [M_big]
      linarith [hsand.2]
    have h_lower : x - Chebyshev.psi x ≤ M_big * h * (Real.log x) ^ 2 := by
      have h1 : (x - h / 2) - (psi1 x - psi1 (x - h)) / h ≤
          (B_z + (‖c₀‖ + 4 * C_err) / (Real.log 4) ^ 2) * h * (Real.log x) ^ 2 := by
        have h_neg : (x - h / 2) - (psi1 x - psi1 (x - h)) / h =
            -((psi1 x - psi1 (x - h)) / h - (x - h / 2)) := by ring
        rw [h_neg]
        exact le_trans (neg_le_abs _) h_bwd
      dsimp [M_big]
      linarith [hsand.1]
    have h_abs : |Chebyshev.psi x - x| ≤ M_big * Real.sqrt x * (Real.log x) ^ 2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    calc |Chebyshev.psi x - x|
        ≤ M_big * Real.sqrt x * (Real.log x) ^ 2 := h_abs
      _ ≤ max M_big M_small * Real.sqrt x * (Real.log x) ^ 2 := by
          gcongr; exact le_max_left _ _
  · have hx_lt4 : x < 4 := not_le.1 hx4
    have hpsi_le : Chebyshev.psi x ≤ (Real.log 4 + 4) * 4 := by
      calc Chebyshev.psi x ≤ (Real.log 4 + 4) * x := Chebyshev.psi_le_const_mul_self (by linarith)
        _ ≤ (Real.log 4 + 4) * 4 := by gcongr
    have hdiff_le : |Chebyshev.psi x - x| ≤ (Real.log 4 + 4) * 4 + 4 := by
      calc |Chebyshev.psi x - x| ≤ |Chebyshev.psi x| + |x| := abs_sub _ _
        _ = Chebyshev.psi x + x := by
            rw [abs_of_nonneg (Chebyshev.psi_nonneg x), abs_of_nonneg (by linarith)]
        _ ≤ (Real.log 4 + 4) * 4 + 4 := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hden_pos : 0 < Real.sqrt 2 * (Real.log 2) ^ 2 := by positivity
    have hprod : Real.sqrt 2 * (Real.log 2) ^ 2 ≤ Real.sqrt x * (Real.log x) ^ 2 :=
      mul_le_mul (Real.sqrt_le_sqrt hx)
        (pow_le_pow_left₀ (le_of_lt hlog2) (Real.log_le_log (by norm_num) hx) 2)
        (by positivity) (Real.sqrt_nonneg x)
    calc |Chebyshev.psi x - x|
        ≤ (Real.log 4 + 4) * 4 + 4 := hdiff_le
      _ = M_small * (Real.sqrt 2 * (Real.log 2) ^ 2) := by
          dsimp [M_small]; field_simp [ne_of_gt hden_pos]
      _ ≤ M_small * (Real.sqrt x * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = M_small * Real.sqrt x * (Real.log x) ^ 2 := by ring
      _ ≤ max M_big M_small * Real.sqrt x * (Real.log x) ^ 2 := by
          gcongr; exact le_max_right _ _

/-- **Von Koch's Sufficiency Theorem (100% Unconditional)**:
    If the Riemann Hypothesis holds, then `|π(x) - Li(x)| ≤ C * √x * log x` for all `x ≥ 2`. -/
theorem kochBound_of_riemannHypothesis (hRH : RiemannHypothesis) : KochBound :=
  psiBound_iff_kochBound.mp (psiBound_of_riemannHypothesis hRH)

end VonKoch

