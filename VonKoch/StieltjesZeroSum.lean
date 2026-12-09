module

public import VonKoch.ZeroCount

@[expose] public section

open Real Complex MeasureTheory intervalIntegral Finset Filter
open scoped Topology

namespace VonKoch

/-!
### Unconditional Stieltjes summation over nontrivial zeros of `ζ(s)`
-/

/-- Positive-imaginary-part nontrivial zeros up to height `T`. -/
noncomputable def posZeros (T : ℝ) : Finset ℂ :=
  (zetaNontrivialZerosUpTo T).filter (fun ρ => 0 < ρ.im)

/-- Positive-imaginary-part nontrivial zeros with `S < Im(ρ) ≤ T`. -/
noncomputable def posZerosGt (S T : ℝ) : Finset ℂ :=
  (posZeros T).filter (fun ρ => S < ρ.im)

/-- Zero-counting step function `N_{>S}(t)` over `posZerosGt S T`. -/
noncomputable def zeroCountGt (S T t : ℝ) : ℝ :=
  ∑ ρ ∈ posZerosGt S T, if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0

private lemma zeroCountGt_le_sum {S T t : ℝ} (htT : t ≤ T) :
    zeroCountGt S T t ≤ ∑ ρ ∈ posZeros t, (zetaZeroMult ρ : ℝ) := by
  rw [zeroCountGt, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
  intro ρ hρ
  simp only [posZerosGt, posZeros, Finset.mem_filter] at hρ ⊢
  rcases hρ with ⟨⟨⟨hmem, hpos⟩, _⟩, hle⟩
  rw [zetaNontrivialZerosUpTo_eq_filter htT, Finset.mem_filter]
  exact ⟨⟨hmem, by rwa [abs_of_pos hpos]⟩, hpos⟩

private lemma intervalIntegrable_ite_mul (γ : ℝ) {S T : ℝ} (hST : S ≤ T) {k : ℝ → ℝ}
    (hk : ContinuousOn k (Set.Icc S T)) :
    IntervalIntegrable (fun t : ℝ => (if γ ≤ t then (1 : ℝ) else 0) * k t) volume S T := by
  have hk_uIcc : ContinuousOn k (Set.uIcc S T) := by rwa [Set.uIcc_of_le hST]
  have hint_full : IntervalIntegrable k volume S T := hk_uIcc.intervalIntegrable
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (if γ ≤ t then (1 : ℝ) else 0) * k t)
      (volume.restrict (Set.uIoc S T)) := by
    have hk_uIoc : AEStronglyMeasurable k (volume.restrict (Set.uIoc S T)) :=
      (hk.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono (by rw [Set.uIoc_of_le hST]; exact Set.Ioc_subset_Icc_self) le_rfl)
    exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const).aestronglyMeasurable.mul hk_uIoc
  refine hint_full.mono_fun hmeas ?_
  filter_upwards with t
  split_ifs <;> simp

private lemma single_zero_stieltjes_gen {S γ T : ℝ} (hSγ : S < γ) (hγT : γ ≤ T)
    {k F : ℝ → ℝ} (hk : ContinuousOn k (Set.Icc S T))
    (hF : ∀ t ∈ Set.Icc S T, HasDerivAt F (k t) t) :
    ∫ t in S..T, (if γ ≤ t then (1 : ℝ) else 0) * k t = F T - F γ := by
  have hSγ_le : S ≤ γ := le_of_lt hSγ
  have hST : S ≤ T := le_trans hSγ_le hγT
  have hk1 : ContinuousOn k (Set.Icc S γ) := hk.mono (Set.Icc_subset_Icc_right hγT)
  have hk2 : ContinuousOn k (Set.Icc γ T) := hk.mono (Set.Icc_subset_Icc_left hSγ_le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_ite_mul γ hSγ_le hk1) (intervalIntegrable_ite_mul γ hγT hk2)
  rw [← hsplit]
  have h1 : ∫ t in S..γ, (if γ ≤ t then (1 : ℝ) else 0) * k t = 0 := by
    have hcongr : ∫ t in S..γ, (if γ ≤ t then (1 : ℝ) else 0) * k t = ∫ _ in S..γ, (0 : ℝ) := by
      rw [intervalIntegral.integral_of_le hSγ_le, intervalIntegral.integral_of_le hSγ_le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      simp [not_le.mpr ht.2]
    rw [hcongr, intervalIntegral.integral_zero]
  have h2 : ∫ t in γ..T, (if γ ≤ t then (1 : ℝ) else 0) * k t = F T - F γ := by
    have hcongr : ∫ t in γ..T, (if γ ≤ t then (1 : ℝ) else 0) * k t = ∫ t in γ..T, k t := by
      rw [intervalIntegral.integral_of_le hγT, intervalIntegral.integral_of_le hγT,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      simp [le_of_lt ht.1]
    rw [hcongr]
    have hF' : ∀ t ∈ Set.uIcc γ T, HasDerivAt F (k t) t := by
      intro t ht; rw [Set.uIcc_of_le hγT] at ht; exact hF t ⟨le_trans hSγ_le ht.1, ht.2⟩
    have hk' : ContinuousOn k (Set.uIcc γ T) := by rwa [Set.uIcc_of_le hγT]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF' hk'.intervalIntegrable
  rw [h1, h2, zero_add]

/-- General Stieltjes partial summation identity over a finite set of zeros `s` with `S < Im(ρ) ≤ T`. -/
private lemma stieltjes_sum_sub {S T : ℝ} (hST : S ≤ T) (s : Finset ℂ)
    (hs_gt : ∀ ρ ∈ s, S < ρ.im) (hs_le : ∀ ρ ∈ s, ρ.im ≤ T)
    {k F : ℝ → ℝ} (hk : ContinuousOn k (Set.Icc S T))
    (hF : ∀ t ∈ Set.Icc S T, HasDerivAt F (k t) t) :
    ∑ ρ ∈ s, (zetaZeroMult ρ : ℝ) * (F T - F ρ.im) =
      ∫ t in S..T, (∑ ρ ∈ s, if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) * k t := by
  have hInt_each : ∀ ρ ∈ s,
      IntervalIntegrable (fun t : ℝ => (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) * k t) volume S T := by
    intro ρ _
    have hbase := intervalIntegrable_ite_mul ρ.im hST hk
    exact (hbase.const_mul (zetaZeroMult ρ : ℝ)).congr (fun t _ => by split_ifs <;> ring)
  have hsum_int : ∫ t in S..T, (∑ ρ ∈ s, if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) * k t =
      ∑ ρ ∈ s, ∫ t in S..T, (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) * k t := by
    simp_rw [Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum hInt_each
  rw [hsum_int]
  refine Finset.sum_congr rfl (fun ρ hρ => ?_)
  have hcongr : ∫ t in S..T, (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) * k t =
      (zetaZeroMult ρ : ℝ) * ∫ t in S..T, (if ρ.im ≤ t then (1 : ℝ) else 0) * k t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_); split_ifs <;> ring
  rw [hcongr, single_zero_stieltjes_gen (hs_gt ρ hρ) (hs_le ρ hρ) hk hF]

/-- Shared `IntervalIntegrable` helper for `zeroCountGt S T t * k t` when `k` is continuous on `[S, T]`. -/
private lemma intervalIntegrable_zeroCountGt_mul {S T : ℝ} (hST : S ≤ T) {k : ℝ → ℝ}
    (hk : ContinuousOn k (Set.Icc S T)) :
    IntervalIntegrable (fun t : ℝ => zeroCountGt S T t * k t) volume S T := by
  have h_each : ∀ ρ ∈ posZerosGt S T,
      IntervalIntegrable (fun t : ℝ => (if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) * k t)
        volume S T := by
    intro ρ _
    exact ((intervalIntegrable_ite_mul ρ.im hST hk).const_mul (zetaZeroMult ρ : ℝ)).congr
      (fun t _ => by split_ifs <;> ring)
  exact (IntervalIntegrable.sum (posZerosGt S T) h_each).congr (fun t _ => by
    simp only [Finset.sum_apply, zeroCountGt, Finset.sum_mul])

/-- Shared Stieltjes partial summation identity for `∑_{S < Im(ρ) ≤ T} m(ρ) / Im(ρ)^p` (`p ≥ 1`). -/
private lemma sum_inv_gamma_pow_gt_eq_stieltjes {S T : ℝ} (hS : 0 < S) (hST : S ≤ T)
    (p : ℕ) (hp : 1 ≤ p) :
    ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / ρ.im ^ p =
      zeroCountGt S T T / T ^ p +
        ∫ t in S..T, zeroCountGt S T t * ((p : ℝ) * (t ^ (p + 1))⁻¹) := by
  have hk : ContinuousOn (fun t : ℝ => (p : ℝ) * (t ^ (p + 1))⁻¹) (Set.Icc S T) := by
    refine ContinuousOn.const_mul (ContinuousOn.inv₀ (continuousOn_id.pow (p + 1)) ?_) (p : ℝ)
    intro t ht
    exact pow_ne_zero (p + 1) (ne_of_gt (lt_of_lt_of_le hS ht.1))
  have hF : ∀ t ∈ Set.Icc S T, HasDerivAt (fun u : ℝ => -(u ^ p)⁻¹)
      ((p : ℝ) * (t ^ (p + 1))⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hS ht.1)
    refine (((hasDerivAt_pow p t).inv (pow_ne_zero p ht0)).neg).congr_deriv ?_
    have hp_eq : t ^ p = t ^ (p - 1) * t := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
    have hp1_eq : t ^ (p + 1) = t ^ (p - 1) * t ^ 2 := by
      conv_lhs => rw [show p + 1 = p - 1 + 2 by omega, pow_add]
    rw [hp_eq, hp1_eq]
    have hp_ne : t ^ (p - 1) ≠ 0 := pow_ne_zero (p - 1) ht0
    field_simp [ht0, hp_ne]
  have hst := stieltjes_sum_sub hST (posZerosGt S T)
    (fun ρ hρ => (Finset.mem_filter.1 hρ).2)
    (fun ρ hρ => by
      have h1 := (zetaNontrivialZerosUpTo_spec (Finset.mem_filter.1 (Finset.mem_filter.1 hρ).1).1).2.2.2.2.2.2
      rwa [abs_of_pos (Finset.mem_filter.1 (Finset.mem_filter.1 hρ).1).2] at h1) hk hF
  have hcount : zeroCountGt S T T / T ^ p = ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / T ^ p := by
    rw [zeroCountGt, Finset.sum_div]
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    have hleT : ρ.im ≤ T := by
      have h1 := (zetaNontrivialZerosUpTo_spec (Finset.mem_filter.1 (Finset.mem_filter.1 hρ).1).1).2.2.2.2.2.2
      rwa [abs_of_pos (Finset.mem_filter.1 (Finset.mem_filter.1 hρ).1).2] at h1
    simp [hleT]
  rw [hcount]
  unfold zeroCountGt
  rw [← hst]
  calc ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / ρ.im ^ p
      = ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / T ^ p +
          ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) * (-(T ^ p)⁻¹ - -(ρ.im ^ p)⁻¹) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun ρ _ => ?_); ring

/-- Shared monotonicity bound for Stieltjes integrals of `zeroCountGt S T t * k t` against an upper bound `rhs`. -/
private lemma zeroCountGt_stieltjes_integral_le {A S T : ℝ} (hS : 2 ≤ S) (hST : S ≤ T)
    (hcount : ∀ t : ℝ, 2 ≤ t → ∑ ρ ∈ posZeros t, (zetaZeroMult ρ : ℝ) ≤ A * t * Real.log t)
    {k rhs : ℝ → ℝ} (hk_cont : ContinuousOn k (Set.Icc S T))
    (hk_nonneg : ∀ t ∈ Set.Icc S T, 0 ≤ k t)
    (hrhs_int : IntervalIntegrable rhs volume S T)
    (hrhs_ge : ∀ t ∈ Set.Icc S T, A * t * Real.log t * k t ≤ rhs t) :
    ∫ t in S..T, zeroCountGt S T t * k t ≤ ∫ t in S..T, rhs t := by
  refine intervalIntegral.integral_mono_on hST (intervalIntegrable_zeroCountGt_mul hST hk_cont)
    hrhs_int (fun t ht => ?_)
  have hc : zeroCountGt S T t ≤ A * t * Real.log t :=
    le_trans (zeroCountGt_le_sum ht.2) (hcount t (le_trans hS ht.1))
  exact le_trans (mul_le_mul_of_nonneg_right hc (hk_nonneg t ht)) (hrhs_ge t ht)

/-- Conjugate symmetry reduction for even-in-`Im(ρ)` sums over nontrivial zeros up to height `T`. -/
private lemma sum_zetaZeroMult_even_filter {T : ℝ} (P : ℝ → Prop) [DecidablePred P]
    (f : ℝ → ℝ) (hf_even : ∀ x : ℝ, f (-x) = f x) :
    ∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => P |ρ.im|), (zetaZeroMult ρ : ℝ) * f ρ.im =
      2 * ∑ ρ ∈ (posZeros T).filter (fun ρ => P ρ.im), (zetaZeroMult ρ : ℝ) * f ρ.im := by
  let posFilter := (zetaNontrivialZerosUpTo T).filter (fun ρ => P |ρ.im| ∧ 0 < ρ.im)
  let negFilter := (zetaNontrivialZerosUpTo T).filter (fun ρ => P |ρ.im| ∧ ρ.im < 0)
  have hsplit : (zetaNontrivialZerosUpTo T).filter (fun ρ => P |ρ.im|) = posFilter ∪ negFilter := by
    ext ρ
    simp only [posFilter, negFilter, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hmem, hP⟩
      have hne0 : ρ.im ≠ 0 := (zetaNontrivialZerosUpTo_spec hmem).2.2.2.2.2.1
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Or.inr ⟨hmem, hP, hlt⟩
      · exact Or.inl ⟨hmem, hP, hgt⟩
    · rintro (⟨hmem, hP, _⟩ | ⟨hmem, hP, _⟩) <;> exact ⟨hmem, hP⟩
  have hdisj : Disjoint posFilter negFilter := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have hp := (Finset.mem_filter.1 h1).2.2
    have hn := (Finset.mem_filter.1 h2).2.2
    linarith
  have hpos_eq : posFilter = (posZeros T).filter (fun ρ => P ρ.im) := by
    ext ρ
    simp only [posFilter, posZeros, Finset.mem_filter]
    constructor
    · rintro ⟨hmem, hP, hpos⟩
      rw [abs_of_pos hpos] at hP
      exact ⟨⟨hmem, hpos⟩, hP⟩
    · rintro ⟨⟨hmem, hpos⟩, hP⟩
      exact ⟨hmem, by rw [abs_of_pos hpos]; exact hP, hpos⟩
  have hneg_eq : ∑ ρ ∈ negFilter, (zetaZeroMult ρ : ℝ) * f ρ.im =
      ∑ ρ ∈ (posZeros T).filter (fun ρ => P ρ.im), (zetaZeroMult ρ : ℝ) * f ρ.im := by
    refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      rcases Finset.mem_filter.1 hρ with ⟨hmem, hP, him⟩
      simp only [posZeros, Finset.mem_filter]
      have him_pos : 0 < (starRingEnd ℂ ρ).im := by simpa using him
      have hP' : P (starRingEnd ℂ ρ).im := by
        simpa [abs_of_neg him] using hP
      exact ⟨⟨(zetaNontrivialZerosUpTo_conj hmem).1, him_pos⟩, hP'⟩
    · intro ρ₁ _ ρ₂ _ h
      exact (starRingEnd ℂ).injective h
    · intro ρ hρ
      simp only [posZeros, Finset.mem_filter] at hρ
      rcases hρ with ⟨⟨hmem, hpos⟩, hP⟩
      refine ⟨starRingEnd ℂ ρ, ?_, by simp⟩
      simp only [negFilter, Finset.mem_filter]
      exact ⟨(zetaNontrivialZerosUpTo_conj hmem).1, by simpa [abs_of_pos hpos], by simpa using hpos⟩
    · intro ρ hρ
      have hmem := (Finset.mem_filter.1 hρ).1
      have hconj_m := (zetaNontrivialZerosUpTo_conj hmem).2
      have hconj_im : (starRingEnd ℂ ρ).im = -ρ.im := by simp
      rw [hconj_m, hconj_im, hf_even]
  rw [hsplit, Finset.sum_union hdisj, hpos_eq, hneg_eq, two_mul]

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

/-- Explicit bound on the low-ordinate sum `∑_{0 < Im(ρ) ≤ 2} m(ρ) / Im(ρ) ≤ 140`,
    proved via the zero-free box `|Im(ρ)| > 7/4`. -/
private lemma sum_inv_gamma_le_two_bound :
    ∑ ρ ∈ posZeros 2, (zetaZeroMult ρ : ℝ) / ρ.im ≤ 140 := by
  have hterm : ∀ ρ ∈ posZeros 2, (zetaZeroMult ρ : ℝ) / ρ.im ≤ (4 / 7 : ℝ) * (zetaZeroMult ρ : ℝ) := by
    intro ρ hρ
    rcases Finset.mem_filter.1 hρ with ⟨hmem, hpos⟩
    rcases zetaNontrivialZerosUpTo_spec hmem with ⟨hζ, _, _, hre0, hre1, _, _⟩
    have him_gt : (7 / 4 : ℝ) < ρ.im := by
      by_contra hle
      have him_abs : |ρ.im| ≤ 7 / 4 := by
        rw [abs_of_pos hpos]
        exact not_lt.1 hle
      exact riemannZeta_ne_zero_of_im_le_seven_fourths hre0 hre1 him_abs hζ
    have hinv : ρ.im⁻¹ ≤ 4 / 7 := by
      calc ρ.im⁻¹ ≤ (7 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) him_gt.le
        _ = 4 / 7 := by norm_num
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _)
  have hcount := zero_count_bound_explicit (by norm_num : (2 : ℝ) ≤ 2)
  have hlog2_lt : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
  calc ∑ ρ ∈ posZeros 2, (zetaZeroMult ρ : ℝ) / ρ.im
      ≤ ∑ ρ ∈ posZeros 2, (4 / 7 : ℝ) * (zetaZeroMult ρ : ℝ) := Finset.sum_le_sum hterm
    _ = (4 / 7 : ℝ) * ∑ ρ ∈ posZeros 2, (zetaZeroMult ρ : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 / 7 : ℝ) * (176 * 2 * Real.log 2) := by
        gcongr
        simpa [posZeros] using hcount
    _ ≤ (4 / 7 : ℝ) * (176 * 2 * 0.694) := by gcongr
    _ ≤ 140 := by norm_num

/-- Explicit unconditional Stieltjes bound `∑_{0 < Im(ρ) ≤ T} m(ρ) / Im(ρ) ≤ 635 * (log T)^2`. -/
theorem sum_inv_gamma_bound_explicit {T : ℝ} (hT : 2 ≤ T) :
    ∑ ρ ∈ posZeros T, (zetaZeroMult ρ : ℝ) / ρ.im ≤ 635 * (Real.log T) ^ 2 := by
  let A : ℝ := 176
  have hcount : ∀ t : ℝ, 2 ≤ t → ∑ ρ ∈ posZeros t, (zetaZeroMult ρ : ℝ) ≤ A * t * Real.log t :=
    fun _ ht => by simpa [posZeros, A] using zero_count_bound_explicit ht
  let C₀ : ℝ := ∑ ρ ∈ posZeros 2, (zetaZeroMult ρ : ℝ) / ρ.im
  have hC₀_le : C₀ ≤ 140 := sum_inv_gamma_le_two_bound
  have hC₀_nonneg : 0 ≤ C₀ := by
    refine Finset.sum_nonneg (fun ρ hρ => ?_)
    have hpos : 0 < ρ.im := (Finset.mem_filter.1 hρ).2
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hT_pos : 0 < T := by linarith
  let posZerosLeTwo : Finset ℂ := (posZeros T).filter (fun ρ => ρ.im ≤ 2)
  have hsplit_pos : posZeros T = posZerosLeTwo ∪ posZerosGt 2 T := by
    ext ρ
    simp only [posZerosLeTwo, posZerosGt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hmem
      rcases le_or_gt ρ.im 2 with hle | hgt
      · exact Or.inl ⟨hmem, hle⟩
      · exact Or.inr ⟨hmem, hgt⟩
    · rintro (⟨hmem, _⟩ | ⟨hmem, _⟩) <;> exact hmem
  have hdisj_pos : Disjoint posZerosLeTwo (posZerosGt 2 T) := by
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
  have hterm1 : zeroCountGt 2 T T / T ≤ (A / Real.log 2) * (Real.log T) ^ 2 := by
    have hle_sum : zeroCountGt 2 T T ≤ ∑ ρ ∈ posZeros T, (zetaZeroMult ρ : ℝ) :=
      zeroCountGt_le_sum le_rfl
    have hle_AT : zeroCountGt 2 T T ≤ A * T * Real.log T :=
      le_trans hle_sum (hcount T hT)
    have hlogT_nonneg : 0 ≤ Real.log T := le_trans hlog2.le hlogT
    calc zeroCountGt 2 T T / T
        ≤ (A * T * Real.log T) / T := div_le_div_of_nonneg_right hle_AT (le_of_lt hT_pos)
      _ = A * Real.log T := by field_simp [ne_of_gt hT_pos]
      _ = (A / Real.log 2) * (Real.log 2 * Real.log T) := by field_simp [ne_of_gt hlog2]
      _ ≤ (A / Real.log 2) * (Real.log T * Real.log T) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlogT hlogT_nonneg) (by positivity)
      _ = (A / Real.log 2) * (Real.log T) ^ 2 := by ring
  have hInt_rhs : IntervalIntegrable (fun t : ℝ => A * (Real.log t / t)) volume 2 T := by
    have hcont : ContinuousOn (fun t : ℝ => A * (Real.log t / t)) (Set.uIcc 2 T) := by
      rw [Set.uIcc_of_le hT]
      refine ContinuousOn.const_mul ?_ A
      exact (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).div
        continuousOn_id (fun t ht => ne_of_gt (by linarith [ht.1]))
    exact hcont.intervalIntegrable
  have hterm2 : ∫ t in (2 : ℝ)..T, zeroCountGt 2 T t * (t ^ 2)⁻¹ ≤ (A / 2) * (Real.log T) ^ 2 := by
    have hk : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc 2 T) :=
      ContinuousOn.inv₀ (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (by linarith [ht.1]))
    have h_mono : ∫ t in (2 : ℝ)..T, zeroCountGt 2 T t * (t ^ 2)⁻¹ ≤
        ∫ t in (2 : ℝ)..T, A * (Real.log t / t) :=
      zeroCountGt_stieltjes_integral_le le_rfl hT hcount hk
        (fun t _ => inv_nonneg.2 (sq_nonneg t)) hInt_rhs (fun t ht => by
          have ht_pos : 0 < t := by linarith [ht.1]
          rw [show A * (Real.log t / t) = A * t * Real.log t * (t ^ 2)⁻¹ by
            field_simp [ht_pos.ne']])
    calc ∫ t in (2 : ℝ)..T, zeroCountGt 2 T t * (t ^ 2)⁻¹
        ≤ ∫ t in (2 : ℝ)..T, A * (Real.log t / t) := h_mono
      _ = A * (((Real.log T) ^ 2 - (Real.log 2) ^ 2) / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_log_div_id hT]
      _ ≤ (A / 2) * (Real.log T) ^ 2 := by
          have hsq : 0 ≤ (Real.log 2) ^ 2 := sq_nonneg _
          have hsub : (Real.log T) ^ 2 - (Real.log 2) ^ 2 ≤ (Real.log T) ^ 2 := by linarith
          calc A * (((Real.log T) ^ 2 - (Real.log 2) ^ 2) / 2)
              ≤ A * ((Real.log T) ^ 2 / 2) := by gcongr
            _ = (A / 2) * (Real.log T) ^ 2 := by ring
  have hst := sum_inv_gamma_pow_gt_eq_stieltjes (by norm_num : (0 : ℝ) < 2) hT 1 le_rfl
  simp only [pow_one, Nat.cast_one, one_mul] at hst
  have hhigh_bound : ∑ ρ ∈ posZerosGt 2 T, (zetaZeroMult ρ : ℝ) / ρ.im ≤
      (A / Real.log 2 + A / 2) * (Real.log T) ^ 2 := by
    rw [hst]
    calc zeroCountGt 2 T T / T + ∫ t in (2 : ℝ)..T, zeroCountGt 2 T t * (t ^ 2)⁻¹
        ≤ (A / Real.log 2) * (Real.log T) ^ 2 + (A / 2) * (Real.log T) ^ 2 :=
          add_le_add hterm1 hterm2
      _ = (A / Real.log 2 + A / 2) * (Real.log T) ^ 2 := by ring
  have hcoef : C₀ / (Real.log 2) ^ 2 + A / Real.log 2 + A / 2 ≤ 635 := by
    have h1 : C₀ / (Real.log 2) ^ 2 ≤ 140 / (0.693 : ℝ) ^ 2 := by
      have hsq : (0.693 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hlog2_gt.le 2
      exact div_le_div₀ (by norm_num) hC₀_le (by norm_num) hsq
    have h2 : A / Real.log 2 ≤ 176 / (0.693 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog2_gt.le
    dsimp [A] at h2 ⊢
    linarith
  rw [hsplit_pos, Finset.sum_union hdisj_pos]
  calc (∑ ρ ∈ posZerosLeTwo, (zetaZeroMult ρ : ℝ) / ρ.im) +
        (∑ ρ ∈ posZerosGt 2 T, (zetaZeroMult ρ : ℝ) / ρ.im)
      ≤ (C₀ / (Real.log 2) ^ 2) * (Real.log T) ^ 2 +
          (A / Real.log 2 + A / 2) * (Real.log T) ^ 2 :=
        add_le_add hlow_bound hhigh_bound
    _ = (C₀ / (Real.log 2) ^ 2 + A / Real.log 2 + A / 2) * (Real.log T) ^ 2 := by ring
    _ ≤ 635 * (Real.log T) ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

/-- Unconditional Stieltjes bound for `∑_{0 < Im(ρ) ≤ T} m(ρ) / Im(ρ) = O((log T)^2)`. -/
lemma sum_inv_gamma_bound :
    ∃ B > 0, ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ posZeros T, (zetaZeroMult ρ : ℝ) / ρ.im ≤ B * (Real.log T) ^ 2 :=
  ⟨635, by norm_num, fun _ hT => sum_inv_gamma_bound_explicit hT⟩

/-- Explicit unconditional bound `∑_{|Im(ρ)| ≤ T} m(ρ) / |Im(ρ)| ≤ 1270 * (log T)^2`. -/
theorem sum_abs_inv_gamma_bound_explicit {T : ℝ} (hT : 2 ≤ T) :
    ∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℝ) / |ρ.im| ≤ 1270 * (Real.log T) ^ 2 := by
  have heven := sum_zetaZeroMult_even_filter (T := T) (fun _ => True) (fun x => |x|⁻¹)
    (fun x => by simp)
  have hlhs : ∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℝ) / |ρ.im| =
      ∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun _ => True),
        (zetaZeroMult ρ : ℝ) * |ρ.im|⁻¹ :=
    Finset.sum_congr (by ext; simp) (fun _ _ => div_eq_mul_inv _ _)
  have hrhs : ∑ ρ ∈ (posZeros T).filter (fun _ => True), (zetaZeroMult ρ : ℝ) * |ρ.im|⁻¹ =
      ∑ ρ ∈ posZeros T, (zetaZeroMult ρ : ℝ) / ρ.im := by
    refine Finset.sum_congr (by ext; simp) (fun ρ hρ => ?_)
    have hpos : 0 < ρ.im := (Finset.mem_filter.1 hρ).2
    rw [abs_of_pos hpos, div_eq_mul_inv]
  rw [hlhs, heven, hrhs]
  have h1 := sum_inv_gamma_bound_explicit hT
  linarith

/-- Unconditional bound on `∑_{|Im(ρ)| ≤ T} m(ρ) / |Im(ρ)|`. -/
lemma sum_abs_inv_gamma_bound :
    ∃ B > 0, ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ zetaNontrivialZerosUpTo T, (zetaZeroMult ρ : ℝ) / |ρ.im| ≤ B * (Real.log T) ^ 2 :=
  ⟨1270, by norm_num, fun _ hT => sum_abs_inv_gamma_bound_explicit hT⟩

private lemma sum_inv_gamma_sq_gt_eq_stieltjes {S T : ℝ} (hS : 0 < S) (hST : S ≤ T) :
    ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / ρ.im ^ 2 =
      zeroCountGt S T T / T ^ 2 + ∫ t in S..T, zeroCountGt S T t * (2 * (t ^ 3)⁻¹) := by
  simpa using sum_inv_gamma_pow_gt_eq_stieltjes hS hST 2 (by norm_num)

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

/-- Explicit unconditional Stieltjes tail bound `∑_{S < |Im(ρ)| ≤ T} m(ρ) / Im(ρ)^2 ≤ 2740 * log S / S`. -/
theorem sum_inv_gamma_sq_gt_bound_explicit {S T : ℝ} (hS : 2 ≤ S) (hS2T : S ^ 2 ≤ T) :
    ∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|),
        (zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2 ≤ 2740 * Real.log S / S := by
  let A : ℝ := 176
  have hcount : ∀ t : ℝ, 2 ≤ t → ∑ ρ ∈ posZeros t, (zetaZeroMult ρ : ℝ) ≤ A * t * Real.log t :=
    fun _ ht => by simpa [posZeros, A] using zero_count_bound_explicit ht
  let D₁ : ℝ := 2 * A / Real.log 2 + 2 * A * (1 + 1 / Real.log 2)
  have hS_pos : 0 < S := by linarith
  have hS_le_S2 : S ≤ S ^ 2 := by
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * S := mul_le_mul_of_nonneg_left (by linarith) hS_pos.le
      _ = S ^ 2 := (sq S).symm
  have hST : S ≤ T := le_trans hS_le_S2 hS2T
  have hT2 : 2 ≤ T := le_trans hS hST
  have hT_pos : 0 < T := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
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
        zeroCountGt_le_sum le_rfl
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
    have hInt_rhs : IntervalIntegrable (fun t : ℝ => (2 * A) * (Real.log t / t ^ 2)) volume S T := by
      have hcont : ContinuousOn (fun t : ℝ => (2 * A) * (Real.log t / t ^ 2)) (Set.uIcc S T) := by
        rw [Set.uIcc_of_le hST]
        refine ContinuousOn.const_mul ?_ (2 * A)
        exact (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).div
          (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (ne_of_gt (by linarith [ht.1])))
      exact hcont.intervalIntegrable
    have hterm2 : ∫ t in S..T, zeroCountGt S T t * (2 * (t ^ 3)⁻¹) ≤
        (2 * A * (1 + 1 / Real.log 2)) * Real.log S / S := by
      have hk : ContinuousOn (fun t : ℝ => 2 * (t ^ 3)⁻¹) (Set.Icc S T) := by
        refine ContinuousOn.const_mul (ContinuousOn.inv₀ (continuousOn_id.pow 3) ?_) 2
        intro t ht
        exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le hS_pos ht.1))
      have h_mono : ∫ t in S..T, zeroCountGt S T t * (2 * (t ^ 3)⁻¹) ≤
          ∫ t in S..T, (2 * A) * (Real.log t / t ^ 2) :=
        zeroCountGt_stieltjes_integral_le hS hST hcount hk
          (fun t ht => by have := lt_of_lt_of_le hS_pos ht.1; positivity) hInt_rhs (fun t ht => by
            have ht_pos : 0 < t := lt_of_lt_of_le hS_pos ht.1
            rw [show (2 * A) * (Real.log t / t ^ 2) = A * t * Real.log t * (2 * (t ^ 3)⁻¹) by
              field_simp [ht_pos.ne']])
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
  have heven := sum_zetaZeroMult_even_filter (T := T) (fun x => S < x) (fun x => (x ^ 2)⁻¹)
    (fun x => by simp)
  have hlhs : ∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|),
        (zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2 =
      ∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|),
        (zetaZeroMult ρ : ℝ) * (ρ.im ^ 2)⁻¹ :=
    Finset.sum_congr (by ext; simp) (fun _ _ => div_eq_mul_inv _ _)
  have hrhs : ∑ ρ ∈ (posZeros T).filter (fun ρ => S < ρ.im),
        (zetaZeroMult ρ : ℝ) * (ρ.im ^ 2)⁻¹ =
      ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / ρ.im ^ 2 :=
    Finset.sum_congr (by ext; simp [posZerosGt]) (fun _ _ => (div_eq_mul_inv _ _).symm)
  have hD₁_le : 2 * D₁ ≤ 2740 := by
    have hinv : 1 / Real.log 2 ≤ 1 / (0.693 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog2_gt.le
    have h1 : (352 : ℝ) / Real.log 2 ≤ 352 / (0.693 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog2_gt.le
    dsimp [D₁, A]
    linarith
  rw [hlhs, heven, hrhs]
  calc 2 * ∑ ρ ∈ posZerosGt S T, (zetaZeroMult ρ : ℝ) / ρ.im ^ 2
      ≤ 2 * (D₁ * Real.log S / S) := by gcongr
    _ = (2 * D₁) * Real.log S / S := by ring
    _ ≤ 2740 * Real.log S / S := by gcongr

/-- Unconditional Stieltjes tail bound for `∑_{S < |Im(ρ)| ≤ T} m(ρ) / Im(ρ)^2 = O(log S / S)`. -/
lemma sum_inv_gamma_sq_gt_bound :
    ∃ D > 0, ∀ S T : ℝ, 2 ≤ S → S ^ 2 ≤ T →
      ∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => S < |ρ.im|),
          (zetaZeroMult ρ : ℝ) / (ρ.im) ^ 2 ≤ D * Real.log S / S :=
  ⟨2740, by norm_num, fun _ _ hS hS2T => sum_inv_gamma_sq_gt_bound_explicit hS hS2T⟩

end VonKoch
