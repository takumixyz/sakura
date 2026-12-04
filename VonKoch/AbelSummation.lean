module

public import VonKoch.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Real MeasureTheory intervalIntegral Finset
open scoped Topology

namespace VonKoch

private lemma floor_eq_of_mem_Ioo {k : ℕ} {a b t : ℝ}
    (hka : (k : ℝ) ≤ a) (hbk : b ≤ (k : ℝ) + 1) (ht : t ∈ Set.Ioo a b) :
    ⌊t⌋₊ = k := by
  rw [Nat.floor_eq_iff (by linarith [hka, ht.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
  exact ⟨le_of_lt (lt_of_le_of_lt hka ht.1), lt_of_lt_of_le ht.2 hbk⟩

private lemma integral_step_eq_of_le {A f f' : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (hab : a ≤ b) (hka : (k : ℝ) ≤ a) (hbk : b ≤ (k : ℝ) + 1)
    (hA : ∀ t, A t = A (⌊t⌋₊ : ℝ))
    (hf : ∀ t ∈ Set.uIcc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.uIcc a b)) :
    ∫ t in a..b, A t * f' t = A (k : ℝ) * (f b - f a) := by
  have hint_f' : IntervalIntegrable f' volume a b := hf'.intervalIntegrable
  have hcongr : ∫ t in a..b, A t * f' t = ∫ t in a..b, A (k : ℝ) * f' t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    rw [hA t, floor_eq_of_mem_Ioo hka hbk ht]
  rw [hcongr, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hint_f']

private lemma abel_telescope (a : ℕ → ℝ) (f : ℝ → ℝ) :
    ∀ N : ℕ, 2 ≤ N →
      (∑ k ∈ Finset.Ico 2 N, (∑ n ∈ Finset.Icc 2 k, a n) * (f ((k + 1 : ℕ) : ℝ) - f (k : ℝ))) =
      (∑ n ∈ Finset.Icc 2 N, a n) * f (N : ℝ) - ∑ n ∈ Finset.Icc 2 N, a n * f (n : ℝ) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Finset.Icc_self]
  | succ N hN ih =>
    have hIco : Finset.Ico 2 (N + 1) = insert N (Finset.Ico 2 N) := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    have hIcc : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot_mem_Ico : N ∉ Finset.Ico 2 N := by simp
    have hnot_mem_Icc : N + 1 ∉ Finset.Icc 2 N := by simp
    rw [hIco, Finset.sum_insert hnot_mem_Ico, hIcc, Finset.sum_insert hnot_mem_Icc,
      Finset.sum_insert hnot_mem_Icc, ih]
    ring

private lemma intervalIntegrable_Ico_of_unit {g : ℝ → ℝ} (N : ℕ) (hN : 2 ≤ N)
    (hstep : ∀ k, 2 ≤ k → k + 1 ≤ N → IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    IntervalIntegrable g volume (2 : ℝ) (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have h1 := ih (fun k hk1 hk2 => hstep k hk1 (Nat.le_succ_of_le hk2))
    have h2 := hstep N hN (le_refl _)
    exact h1.trans h2

/-- General Abel partial summation for step functions `A(t) = ∑ n ∈ Icc 2 ⌊t⌋₊, a n`. -/
theorem abel_summation_Icc (a : ℕ → ℝ) {x : ℝ} (hx : 2 ≤ x) (f f' : ℝ → ℝ)
    (hf : ∀ t ∈ Set.uIcc 2 x, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.uIcc 2 x)) :
    ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * f (n : ℝ) =
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n) * f x -
        ∫ t in (2 : ℝ)..x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * f' t := by
  set A : ℝ → ℝ := fun t => ∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n
  have hA_step : ∀ t, A t = A (⌊t⌋₊ : ℝ) := by
    intro t
    simp [A]
  set N : ℕ := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by norm_num [hx])
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN1 : x ≤ (N : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one x)
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hInt_all : IntervalIntegrable (fun t => A t * f' t) volume 2 x := by
    have hsplit : ∀ {a b : ℝ} {k : ℕ}, a ≤ b → (k : ℝ) ≤ a → b ≤ (k : ℝ) + 1 →
        (Set.uIcc a b ⊆ Set.uIcc 2 x) →
        IntervalIntegrable (fun t => A t * f' t) volume a b := by
      intro a b k hab hka hbk hsub
      have hconst : IntervalIntegrable (fun t => A (k : ℝ) * f' t) volume a b :=
        ((hf'.mono hsub).const_mul (A (k : ℝ))).intervalIntegrable
      refine hconst.congr_ae ?_
      rw [Set.uIoc_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht => ?_)
      dsimp only
      rw [hA_step t, floor_eq_of_mem_Ioo hka hbk ht]
    have hInt_tail : IntervalIntegrable (fun t => A t * f' t) volume (N : ℝ) x :=
      hsplit hNx le_rfl hxN1 (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨h2N, hNx⟩))
        Set.right_mem_uIcc)
    have hInt_head : IntervalIntegrable (fun t => A t * f' t) volume (2 : ℝ) (N : ℝ) := by
      refine intervalIntegrable_Ico_of_unit N hN2 (fun k hk2 hkN => ?_)
      have hsub : Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.uIcc 2 x := by
        apply Set.uIcc_subset_uIcc
        · exact Set.mem_uIcc.2 (Or.inl ⟨by exact_mod_cast hk2, le_trans (by exact_mod_cast (by omega : k ≤ N)) hNx⟩)
        · exact Set.mem_uIcc.2 (Or.inl ⟨by exact_mod_cast (by omega : 2 ≤ k + 1), le_trans (by exact_mod_cast hkN) hNx⟩)
      exact hsplit (by exact_mod_cast Nat.le_succ k) le_rfl (by push_cast; linarith) hsub
    exact hInt_head.trans hInt_tail
  have hInt_2N : IntervalIntegrable (fun t => A t * f' t) volume (2 : ℝ) (N : ℝ) :=
    hInt_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨h2N, hNx⟩)))
  have hInt_Nx : IntervalIntegrable (fun t => A t * f' t) volume (N : ℝ) x :=
    hInt_all.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨h2N, hNx⟩)) Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt_2N hInt_Nx]
  have h2N_sum : ∫ t in (2 : ℝ)..(N : ℝ), A t * f' t =
      ∑ k ∈ Finset.Ico 2 N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), A t * f' t := by
    have h2_cast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [← h2_cast]
    symm
    refine intervalIntegral.sum_integral_adjacent_intervals_Ico hN2 (fun k hk => ?_)
    have hk2 : 2 ≤ k := hk.1
    have hkN : k + 1 ≤ N := hk.2
    exact hInt_2N.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.2 (Or.inl ⟨by exact_mod_cast hk2, by exact_mod_cast Nat.le_of_lt hk.2⟩))
      (Set.mem_uIcc.2 (Or.inl ⟨by exact_mod_cast (by omega : 2 ≤ k + 1), by exact_mod_cast hkN⟩)))
  rw [h2N_sum]
  have h_each : ∀ k ∈ Finset.Ico 2 N,
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), A t * f' t =
        A (k : ℝ) * (f ((k + 1 : ℕ) : ℝ) - f (k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Ico.1 hk).1
    have hkN : k + 1 ≤ N := (Finset.mem_Ico.1 hk).2
    have hsub : Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.uIcc 2 x := by
      apply Set.uIcc_subset_uIcc
      · exact Set.mem_uIcc.2 (Or.inl ⟨by exact_mod_cast hk2, le_trans (by exact_mod_cast Nat.le_of_lt (Finset.mem_Ico.1 hk).2) hNx⟩)
      · exact Set.mem_uIcc.2 (Or.inl ⟨by exact_mod_cast (by omega : 2 ≤ k + 1), le_trans (by exact_mod_cast hkN) hNx⟩)
    exact integral_step_eq_of_le (by exact_mod_cast Nat.le_succ k) le_rfl (by push_cast; linarith) hA_step
      (fun t ht => hf t (hsub ht)) (hf'.mono hsub)
  rw [Finset.sum_congr rfl h_each]
  have h_tail : ∫ t in (N : ℝ)..x, A t * f' t = A (N : ℝ) * (f x - f (N : ℝ)) := by
    have hsub : Set.uIcc (N : ℝ) x ⊆ Set.uIcc 2 x :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨h2N, hNx⟩)) Set.right_mem_uIcc
    exact integral_step_eq_of_le hNx le_rfl hxN1 hA_step (fun t ht => hf t (hsub ht)) (hf'.mono hsub)
  rw [h_tail]
  have htel := abel_telescope a f N hN2
  have hAN : ∀ k : ℕ, A (k : ℝ) = ∑ n ∈ Finset.Icc 2 k, a n := fun k => by simp [A]
  have hAx : A x = ∑ n ∈ Finset.Icc 2 N, a n := by simp [A, N]
  have h_each_eq : ∑ k ∈ Finset.Ico 2 N, A (k : ℝ) * (f ((k + 1 : ℕ) : ℝ) - f (k : ℝ)) =
      ∑ k ∈ Finset.Ico 2 N, (∑ n ∈ Finset.Icc 2 k, a n) * (f ((k + 1 : ℕ) : ℝ) - f (k : ℝ)) :=
    Finset.sum_congr rfl (fun k _ => by rw [hAN k])
  rw [h_each_eq, hAN N, htel]
  change ∑ n ∈ Finset.Icc 2 N, a n * f (n : ℝ) =
    (∑ n ∈ Finset.Icc 2 N, a n) * f x -
      ((∑ n ∈ Finset.Icc 2 N, a n) * f (N : ℝ) - ∑ n ∈ Finset.Icc 2 N, a n * f (n : ℝ) +
        (∑ n ∈ Finset.Icc 2 N, a n) * (f x - f (N : ℝ)))
  ring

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

lemma intervalIntegrable_theta_div {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => Chebyshev.theta t / (t * (Real.log t) ^ 2)) volume 2 x := by
  have hmono : IntervalIntegrable Chebyshev.theta volume 2 x :=
    Chebyshev.theta_mono.intervalIntegrable
  simpa [div_eq_mul_inv] using hmono.mul_continuousOn (continuousOn_mul_log_sq_inv hx)

lemma intervalIntegrable_piReal_div {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => piReal t / t) volume 2 x := by
  have hmono : IntervalIntegrable piReal volume 2 x := monotone_piReal.intervalIntegrable
  simpa [div_eq_mul_inv] using hmono.mul_continuousOn (continuousOn_inv_id hx)

lemma piReal_eq_theta_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    piReal x = Chebyshev.theta x / Real.log x +
      ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (Real.log t) ^ 2) := by
  let a : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) else 0
  have hA : ∀ t, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) = Chebyshev.theta t := by
    intro t
    by_cases ht : 0 ≤ t
    · exact (theta_eq_sum_Icc_prime t).symm
    · have hlt : t < 2 := by linarith
      rw [Chebyshev.theta_eq_zero_of_lt_two hlt]
      have hfl : ⌊t⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt (not_le.1 ht))
      simp [hfl]
  let f : ℝ → ℝ := fun t => (Real.log t)⁻¹
  let f' : ℝ → ℝ := fun t => -(t * (Real.log t) ^ 2)⁻¹
  have hmem : ∀ t ∈ Set.uIcc (2 : ℝ) x, 2 ≤ t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact ht.1
  have hf : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt f (f' t) t := by
    intro t ht
    have ht2 := hmem t ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have h2 : HasDerivAt f (-t⁻¹ / (Real.log t) ^ 2) t := h1.inv hlog0
    convert h2 using 1
    simp only [f']
    field_simp
  have hf' : ContinuousOn f' (Set.uIcc (2 : ℝ) x) :=
    (continuousOn_mul_log_sq_inv hx).neg
  have habel := abel_summation_Icc a hx f f' hf hf'
  have hLHS : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * f (n : ℝ) = piReal x := by
    rw [piReal_eq_sum_Icc x]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn2 : 2 ≤ n := (Finset.mem_Icc.1 hn).1
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    simp only [a, f]
    split_ifs <;> simp [hlog_ne]
  rw [hLHS, hA x] at habel
  have hint_eq : ∫ t in (2 : ℝ)..x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * f' t =
      -∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (Real.log t) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [hA t]
    simp only [f', mul_neg, div_eq_mul_inv]
  rw [hint_eq] at habel
  simpa [f, div_eq_mul_inv] using habel

lemma theta_eq_piReal_mul_log_sub_integral {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.theta x = piReal x * Real.log x - ∫ t in (2 : ℝ)..x, piReal t / t := by
  let a : ℕ → ℝ := fun n => if n.Prime then (1 : ℝ) else 0
  have hA : ∀ t, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) = piReal t := fun t => (piReal_eq_sum_Icc t).symm
  have hmem : ∀ t ∈ Set.uIcc (2 : ℝ) x, 2 ≤ t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact ht.1
  have hf : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt Real.log t⁻¹ t :=
    fun t ht => Real.hasDerivAt_log (by linarith [hmem t ht])
  have hf' : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc (2 : ℝ) x) := continuousOn_inv_id hx
  have habel := abel_summation_Icc a hx Real.log (fun t => t⁻¹) hf hf'
  have hLHS : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * Real.log (n : ℝ) = Chebyshev.theta x := by
    rw [theta_eq_sum_Icc_prime x]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp [a]
  rw [hLHS, hA x] at habel
  have hint_eq : ∫ t in (2 : ℝ)..x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * t⁻¹ =
      ∫ t in (2 : ℝ)..x, piReal t / t := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [hA t, div_eq_mul_inv]
  rw [hint_eq] at habel
  exact habel

private lemma continuousOn_inv_log_sq {x : ℝ} (hx : 2 ≤ x) :
    ContinuousOn (fun t : ℝ => ((Real.log t) ^ 2)⁻¹) (Set.uIcc 2 x) := by
  rw [Set.uIcc_of_le hx]
  refine ContinuousOn.inv₀ ((Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).pow 2) ?_
  intro t ht
  exact pow_ne_zero 2 (ne_of_gt (Real.log_pos (by linarith [ht.1])))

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

theorem thetaBound_of_psiBound (hψ : PsiBound) : ThetaBound := by
  rcases hψ with ⟨M, hM, hbound⟩
  refine ⟨M + 2 / Real.log 2, by positivity, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
  have h1 : 2 * Real.sqrt x * Real.log x ≤ (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by
    have hle : 2 ≤ (2 / Real.log 2) * Real.log x := by
      calc (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (2 / Real.log 2) * Real.log x := mul_le_mul_of_nonneg_left hlogx (by positivity)
    calc 2 * Real.sqrt x * Real.log x
        = 2 * (Real.sqrt x * Real.log x) := by ring
      _ ≤ ((2 / Real.log 2) * Real.log x) * (Real.sqrt x * Real.log x) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg hsqrt_nonneg (le_trans (le_of_lt hlog2) hlogx))
      _ = (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by ring
  calc |Chebyshev.theta x - x|
      = |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)| := by congr 1; ring
    _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
    _ ≤ M * Real.sqrt x * (Real.log x) ^ 2 + 2 * Real.sqrt x * Real.log x :=
        add_le_add (hbound x hx) hdiff
    _ ≤ M * Real.sqrt x * (Real.log x) ^ 2 + (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by
        gcongr
    _ = (M + 2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by ring

theorem psiBound_of_thetaBound (hθ : ThetaBound) : PsiBound := by
  rcases hθ with ⟨K, hK, hbound⟩
  refine ⟨K + 2 / Real.log 2, by positivity, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
  have h1 : 2 * Real.sqrt x * Real.log x ≤ (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by
    have hle : 2 ≤ (2 / Real.log 2) * Real.log x := by
      calc (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (2 / Real.log 2) * Real.log x := mul_le_mul_of_nonneg_left hlogx (by positivity)
    calc 2 * Real.sqrt x * Real.log x
        = 2 * (Real.sqrt x * Real.log x) := by ring
      _ ≤ ((2 / Real.log 2) * Real.log x) * (Real.sqrt x * Real.log x) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg hsqrt_nonneg (le_trans (le_of_lt hlog2) hlogx))
      _ = (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by ring
  calc |Chebyshev.psi x - x|
      = |(Chebyshev.theta x - x) + (Chebyshev.psi x - Chebyshev.theta x)| := by congr 1; ring
    _ ≤ |Chebyshev.theta x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_add_le _ _
    _ ≤ K * Real.sqrt x * (Real.log x) ^ 2 + 2 * Real.sqrt x * Real.log x :=
        add_le_add (hbound x hx) hdiff
    _ ≤ K * Real.sqrt x * (Real.log x) ^ 2 + (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by
        gcongr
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

theorem kochBound_of_thetaBound (hθ : ThetaBound) : KochBound := by
  rcases hθ with ⟨K, hK, hbound⟩
  refine ⟨K + 2 * K / Real.log 2 + Real.sqrt 2 / (Real.log 2) ^ 2, by positivity, fun x hx => ?_⟩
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
              ≤ K * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hK)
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

theorem psiBound_iff_thetaBound : PsiBound ↔ ThetaBound :=
  ⟨thetaBound_of_psiBound, psiBound_of_thetaBound⟩

theorem thetaBound_iff_kochBound : ThetaBound ↔ KochBound :=
  ⟨kochBound_of_thetaBound, thetaBound_of_kochBound⟩

theorem psiBound_iff_kochBound : PsiBound ↔ KochBound :=
  psiBound_iff_thetaBound.trans thetaBound_iff_kochBound

end VonKoch
