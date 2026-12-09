module

public import VonKoch.LocalLogDeriv

@[expose] public section

open Real Complex MeasureTheory Metric Finset Filter MeromorphicOn
open scoped Topology Classical Pointwise

namespace VonKoch

/-!
### Section 1: Pigeonhole good heights avoiding nontrivial zeros
-/

/-- Pigeonhole helper: finds `T ∈ [k, k + 1]` and `M : ℕ` with `M ≤ B * log (k + 10)`
    such that every nontrivial zero has signed vertical distance `≥ 1 / (2 * (M + 1))`
    from both `+T` and `-T`. -/
private lemma exists_good_height_pigeonhole {B : ℝ}
    (hB : ∀ t : ℝ, (∑ ρ ∈ (zetaNontrivialZerosUpTo (|t| + 1)).filter
      (fun ρ => t - 1 ≤ ρ.im ∧ ρ.im ≤ t + 1), (zetaZeroMult ρ : ℝ)) ≤ B * Real.log (|t| + 10))
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ (T : ℝ) (M : ℕ), T ∈ Set.Icc (k : ℝ) (k + 1) ∧
      (M : ℝ) ≤ B * Real.log ((k : ℝ) + 10) ∧
      ∀ ρ : ℂ, riemannZeta ρ = 0 → (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) →
        1 / (2 * ((M : ℝ) + 1)) ≤ |T - ρ.im| ∧
        1 / (2 * ((M : ℝ) + 1)) ≤ |(-T) - ρ.im| := by
  let Z_pos : Finset ℂ :=
    (zetaNontrivialZerosUpTo ((k : ℝ) + 1)).filter (fun ρ => (k : ℝ) ≤ ρ.im ∧ ρ.im ≤ (k : ℝ) + 1)
  let S_im : Finset ℝ := Z_pos.image Complex.im
  let M : ℕ := S_im.card
  have hM_bound : (M : ℝ) ≤ B * Real.log ((k : ℝ) + 10) := by
    have hcard_le : (M : ℝ) ≤ ∑ ρ ∈ Z_pos, (zetaZeroMult ρ : ℝ) := by
      have h1 : (M : ℝ) ≤ (Z_pos.card : ℝ) := by exact_mod_cast Finset.card_image_le
      have h2 : (Z_pos.card : ℝ) ≤ ∑ ρ ∈ Z_pos, (zetaZeroMult ρ : ℝ) := by
        have hcard_eq : (Z_pos.card : ℝ) = ∑ _ρ ∈ Z_pos, (1 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [hcard_eq]
        refine Finset.sum_le_sum (fun ρ hρ => ?_)
        have hmem := (Finset.mem_filter.1 hρ).1
        exact_mod_cast zetaZeroMult_pos_of_mem hmem
      exact le_trans h1 h2
    have hsub : Z_pos ⊆ (zetaNontrivialZerosUpTo ((k : ℝ) + 1)).filter
        (fun ρ => (k : ℝ) - 1 ≤ ρ.im ∧ ρ.im ≤ (k : ℝ) + 1) := by
      intro ρ hρ
      simp only [Z_pos, Finset.mem_filter] at hρ ⊢
      rcases hρ with ⟨hmem, h1, h2⟩
      exact ⟨hmem, by linarith, h2⟩
    have hsum_le :
        (∑ ρ ∈ Z_pos, (zetaZeroMult ρ : ℝ)) ≤
          ∑ ρ ∈ (zetaNontrivialZerosUpTo ((k : ℝ) + 1)).filter
            (fun ρ => (k : ℝ) - 1 ≤ ρ.im ∧ ρ.im ≤ (k : ℝ) + 1), (zetaZeroMult ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    have hloc := hB (k : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg k)] at hloc
    exact le_trans (le_trans hcard_le hsum_le) hloc
  have hpigeon : ∃ j ∈ Finset.range (M + 1),
      ∀ x ∈ S_im, ¬ ((k : ℝ) + (j : ℝ) / ((M : ℝ) + 1) < x ∧
        x < (k : ℝ) + ((j : ℝ) + 1) / ((M : ℝ) + 1)) := by
    by_contra hnone
    push Not at hnone
    let g : ℕ → ℝ := fun j => if hj : j ∈ Finset.range (M + 1) then (hnone j hj).choose else 0
    have hg_mem : ∀ j ∈ Finset.range (M + 1), g j ∈ S_im := by
      intro j hj
      have hdg : g j = (hnone j hj).choose := dite_eq_left hj
      rw [hdg]; exact (hnone j hj).choose_spec.1
    have hg_lo : ∀ j ∈ Finset.range (M + 1), (k : ℝ) + (j : ℝ) / ((M : ℝ) + 1) < g j := by
      intro j hj
      have hdg : g j = (hnone j hj).choose := dite_eq_left hj
      rw [hdg]; exact (hnone j hj).choose_spec.2.1
    have hg_hi : ∀ j ∈ Finset.range (M + 1), g j < (k : ℝ) + ((j : ℝ) + 1) / ((M : ℝ) + 1) := by
      intro j hj
      have hdg : g j = (hnone j hj).choose := dite_eq_left hj
      rw [hdg]; exact (hnone j hj).choose_spec.2.2
    have hinj : Set.InjOn g (Finset.range (M + 1) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exfalso
        have h12 : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
        have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hdiv : ((j₁ : ℝ) + 1) / ((M : ℝ) + 1) ≤ (j₂ : ℝ) / ((M : ℝ) + 1) := by gcongr
        have h_1 := hg_hi j₁ hj₁
        have h_2 := hg_lo j₂ hj₂
        linarith
      · rfl
      · exfalso
        have h21 : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
        have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hdiv : ((j₂ : ℝ) + 1) / ((M : ℝ) + 1) ≤ (j₁ : ℝ) / ((M : ℝ) + 1) := by gcongr
        have h_1 := hg_lo j₁ hj₁
        have h_2 := hg_hi j₂ hj₂
        linarith
    have hcard := Finset.card_le_card_of_injOn g hg_mem hinj
    rw [Finset.card_range] at hcard
    omega
  rcases hpigeon with ⟨j, hj_mem, hj_avoid⟩
  have hj_lt : j < M + 1 := Finset.mem_range.1 hj_mem
  let T : ℝ := (k : ℝ) + ((j : ℝ) + 1 / 2) / ((M : ℝ) + 1)
  let δ : ℝ := 1 / (2 * ((M : ℝ) + 1))
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_eq : δ = (1 / 2 : ℝ) / ((M : ℝ) + 1) := by dsimp [δ]; field_simp
  have hT_lo : (k : ℝ) + δ ≤ T := by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    dsimp [T]; rw [hδ_eq]
    have hdiv : (1 / 2 : ℝ) / ((M : ℝ) + 1) ≤ ((j : ℝ) + 1 / 2) / ((M : ℝ) + 1) := by gcongr; linarith
    linarith
  have hT_hi : T ≤ (k : ℝ) + 1 - δ := by
    have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.1 hj_lt)
    have h1 : ((j : ℝ) + 1 / 2) / ((M : ℝ) + 1) ≤ ((M : ℝ) + 1 / 2) / ((M : ℝ) + 1) := by gcongr
    have h2 : ((M : ℝ) + 1 / 2) / ((M : ℝ) + 1) = 1 - δ := by
      dsimp [δ]; field_simp; ring
    dsimp [T]; linarith
  have hT_mem : T ∈ Set.Icc (k : ℝ) (k + 1) := ⟨by linarith, by linarith⟩
  have h_dist : ∀ ρ : ℂ, riemannZeta ρ = 0 → (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) →
      δ ≤ |T - (|ρ.im|)| := by
    intro ρ hζ hnt
    have hmem_S_of_Icc : (k : ℝ) ≤ |ρ.im| → |ρ.im| ≤ (k : ℝ) + 1 → |ρ.im| ∈ S_im := by
      intro hlo hhi
      rcases le_or_gt 0 ρ.im with him_nn | him_neg
      · refine Finset.mem_image.2 ⟨ρ, Finset.mem_filter.2 ⟨?_, ?_, ?_⟩, ?_⟩
        · exact mem_zetaNontrivialZerosUpTo_iff.2 ⟨hζ, hnt, hhi⟩
        · linarith [abs_of_nonneg him_nn]
        · linarith [abs_of_nonneg him_nn]
        · exact (abs_of_nonneg him_nn).symm
      · refine Finset.mem_image.2 ⟨starRingEnd ℂ ρ, Finset.mem_filter.2 ⟨?_, ?_, ?_⟩, ?_⟩
        · refine mem_zetaNontrivialZerosUpTo_iff.2 ⟨?_, ?_, ?_⟩
          · rw [riemannZeta_conj, hζ, map_zero]
          · rintro ⟨n, hn⟩
            have hre := riemannZeta_re_pos_and_lt_one_of_nontrivial_zero hζ hnt
            have hre_c := congrArg Complex.re hn
            simp at hre_c
            have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
          · simp only [Complex.conj_im, abs_neg]; exact hhi
        · simp only [Complex.conj_im]; linarith [abs_of_neg him_neg]
        · simp only [Complex.conj_im]; linarith [abs_of_neg him_neg]
        · simp only [Complex.conj_im]; exact (abs_of_neg him_neg).symm
    by_cases h_in : (k : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ (k : ℝ) + 1
    · have hnot := hj_avoid |ρ.im| (hmem_S_of_Icc h_in.1 h_in.2)
      rcases le_or_gt |ρ.im| ((k : ℝ) + (j : ℝ) / ((M : ℝ) + 1)) with hle | hgt
      · have : δ ≤ T - |ρ.im| := by dsimp [T]; rw [hδ_eq, add_div]; linarith
        exact le_trans this (le_abs_self _)
      · have hge : (k : ℝ) + ((j : ℝ) + 1) / ((M : ℝ) + 1) ≤ |ρ.im| := by
          by_contra hlt; push Not at hlt; exact hnot ⟨hgt, hlt⟩
        have h2d : (1 / 2 : ℝ) / ((M : ℝ) + 1) + (1 / 2 : ℝ) / ((M : ℝ) + 1) = 1 / ((M : ℝ) + 1) := by
          ring
        have : δ ≤ |ρ.im| - T := by dsimp [T]; rw [hδ_eq, add_div]; rw [add_div] at hge; linarith [h2d]
        exact le_trans this (by rw [abs_sub_comm]; exact le_abs_self _)
    · rcases not_and_or.1 h_in with hlt_k | hgt_k1
      · have : δ ≤ T - |ρ.im| := by linarith [not_le.1 hlt_k]
        exact le_trans this (le_abs_self _)
      · have : δ ≤ |ρ.im| - T := by linarith [not_le.1 hgt_k1]
        exact le_trans this (by rw [abs_sub_comm]; exact le_abs_self _)
  refine ⟨T, M, hT_mem, hM_bound, fun ρ hζ hnt => ?_⟩
  have h0 := h_dist ρ hζ hnt
  rcases le_or_gt 0 ρ.im with him_nn | him_neg
  · rw [abs_of_nonneg him_nn] at h0
    refine ⟨h0, ?_⟩
    have hle : |T - ρ.im| ≤ T + ρ.im := by rw [abs_le]; constructor <;> linarith
    have heq : |(-T) - ρ.im| = T + ρ.im := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [show (-T) - ρ.im = -(T + ρ.im) by ring, abs_neg, abs_of_nonneg (by linarith [hT_mem.1])]
    linarith
  · rw [abs_of_neg him_neg] at h0
    refine ⟨?_, ?_⟩
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have heq : |T - ρ.im| = T + (-ρ.im) := by
        rw [abs_of_nonneg (by linarith [hT_mem.1])]; ring
      have hle : |T - (-ρ.im)| ≤ T + (-ρ.im) := by rw [abs_le]; constructor <;> linarith
      linarith
    · have heq : |(-T) - ρ.im| = |T - (-ρ.im)| := by
        rw [show (-T) - ρ.im = -(T - (-ρ.im)) by ring, abs_neg]
      linarith

/-- Helper for Goal 4: bound `riemannZeta s ≠ 0` and `‖logDeriv riemannZeta s‖ ≤ C₅ * log(k+10)^2`
    along `s = σ + I * t_signed` when `|t_signed| = T ∈ [k, k+1]` and `σ ∈ [-1/4, 2]`. -/
private lemma good_height_vertical_bound {C₄ B₀ B : ℝ}
    (hC₄_pos : 0 < C₄) (hB₀_pos : 0 < B₀)
    (hB₀ : ∀ t : ℝ, ∑ᶠ v, (MeromorphicOn.divisor zetaMulSubOne
      (Metric.closedBall (2 + Complex.I * t) (11 / 4 : ℝ)) v : ℝ) ≤ B₀ * Real.log (|t| + 10))
    (hC₄ : ∀ t : ℝ, ∀ s ∈ Metric.closedBall (2 + Complex.I * t) (9 / 4 : ℝ),
      riemannZeta s ≠ 0 → s ≠ 1 →
      ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)‖ ≤ C₄ * Real.log (|t| + 10))
    {k M : ℕ} (hk : 2 ≤ k) {T t_signed σ : ℝ}
    (hT_mem : T ∈ Set.Icc (k : ℝ) (k + 1)) (ht_abs : |t_signed| = T)
    (hσ : σ ∈ Set.Icc (-(1 / 4 : ℝ)) 2)
    (hM_bound : (M : ℝ) ≤ B * Real.log ((k : ℝ) + 10))
    (hdist : ∀ ρ : ℂ, riemannZeta ρ = 0 → (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) →
      1 / (2 * ((M : ℝ) + 1)) ≤ |t_signed - ρ.im|) :
    riemannZeta ((σ : ℂ) + Complex.I * t_signed) ≠ 0 ∧
    ‖logDeriv riemannZeta ((σ : ℂ) + Complex.I * t_signed)‖ ≤
      (2 * C₄ + 4 * B₀ * (B + 1) + 1) * (Real.log ((k : ℝ) + 10)) ^ 2 := by
  let s : ℂ := (σ : ℂ) + Complex.I * t_signed
  let δ : ℝ := 1 / (2 * ((M : ℝ) + 1))
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hT_ge2 : 2 ≤ T := by linarith [hT_mem.1]
  have hs_ne0 : riemannZeta s ≠ 0 := by
    intro hz0
    have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp [s] at hre
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith [hσ.1]
    have hd := hdist s hz0 hnt
    have him : s.im = t_signed := by simp [s]
    rw [him, sub_self, abs_zero] at hd
    linarith
  refine ⟨hs_ne0, ?_⟩
  have hs_ne1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp [s] at him
    rw [him, abs_zero] at ht_abs
    linarith
  have hs_ball : s ∈ Metric.closedBall (2 + Complex.I * t_signed) (9 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : s - (2 + Complex.I * t_signed) = ((σ - 2 : ℝ) : ℂ) := by
      dsimp [s]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hlogk_ge1 : 1 ≤ Real.log ((k : ℝ) + 10) := by
    have h10 : Real.exp 1 ≤ (k : ℝ) + 10 := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((k : ℝ) + 10) := Real.log_le_log (Real.exp_pos 1) h10
  have hlogT_le : Real.log (|t_signed| + 10) ≤ 2 * Real.log ((k : ℝ) + 10) := by
    rw [ht_abs]
    have hT10 : T + 10 ≤ ((k : ℝ) + 10) ^ 2 := by
      have h1 : T + 10 ≤ (k : ℝ) + 11 := by linarith [hT_mem.2]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsq : 0 ≤ (k : ℝ) ^ 2 + 19 * (k : ℝ) + 89 := by positivity
      linarith [show ((k : ℝ) + 10) ^ 2 - ((k : ℝ) + 11) =
        (k : ℝ) ^ 2 + 19 * (k : ℝ) + 89 by ring]
    calc Real.log (T + 10) ≤ Real.log (((k : ℝ) + 10) ^ 2) := Real.log_le_log (by linarith) hT10
      _ = 2 * Real.log ((k : ℝ) + 10) := by rw [Real.log_pow]; norm_num
  have hinv_le : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have hge1 : 1 ≤ ‖s - 1‖ := by
      have him : |(s - 1).im| = T := by
        have him0 : s.im = t_signed := by simp [s]
        rw [Complex.sub_im, Complex.one_im, sub_zero, him0, ht_abs]
      calc (1 : ℝ) ≤ T := by linarith
        _ = |(s - 1).im| := him.symm
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
    exact inv_le_one_of_one_le₀ hge1
  have hM_mul : 2 * ((M : ℝ) + 1) ≤ 2 * (B + 1) * Real.log ((k : ℝ) + 10) := by
    calc 2 * ((M : ℝ) + 1) ≤ 2 * (B * Real.log ((k : ℝ) + 10) + 1) := by gcongr
      _ ≤ 2 * (B * Real.log ((k : ℝ) + 10) + Real.log ((k : ℝ) + 10)) := by gcongr
      _ = 2 * (B + 1) * Real.log ((k : ℝ) + 10) := by ring
  have hsum_ball_bound :
      (∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
        (zetaZeroMult ρ : ℝ)) ≤ 2 * B₀ * Real.log ((k : ℝ) + 10) := by
    let S := riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ)
    have hS : ∀ ρ ∈ S, ρ ∈ Metric.closedBall (2 + Complex.I * t_signed) (11 / 4 : ℝ) ∧
        riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) := by
      intro ρ hρ
      rcases mem_riemannZetaZerosInBall_iff.1 hρ with ⟨hζ, hnt, hball⟩
      exact ⟨Metric.ball_subset_closedBall hball, hζ, hnt⟩
    have h1 := sum_zetaZeroMult_le_divisor_closedBall S hS
    dsimp [S] at h1
    have h2 := hB₀ t_signed
    have h3 : B₀ * Real.log (|t_signed| + 10) ≤ 2 * B₀ * Real.log ((k : ℝ) + 10) := by
      have hmul := mul_le_mul_of_nonneg_left hlogT_le hB₀_pos.le
      linarith
    linarith
  have hsum_norm :
      ‖∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)‖ ≤
        4 * B₀ * (B + 1) * (Real.log ((k : ℝ) + 10)) ^ 2 := by
    calc ‖∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
            (zetaZeroMult ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
            ‖(zetaZeroMult ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
            (zetaZeroMult ρ : ℝ) * (2 * ((M : ℝ) + 1)) := by
          refine Finset.sum_le_sum (fun ρ hρ => ?_)
          rcases mem_riemannZetaZerosInBall_iff.1 hρ with ⟨hζ, hnt, _⟩
          have hds := hdist ρ hζ hnt
          have hs_im : s.im = t_signed := by simp [s]
          have hnorm_ge : δ ≤ ‖s - ρ‖ := by
            have := Complex.abs_im_le_norm (s - ρ)
            rw [Complex.sub_im, hs_im] at this
            exact le_trans hds this
          have hinv : ‖s - ρ‖⁻¹ ≤ 2 * ((M : ℝ) + 1) := by
            have hinv1 := inv_anti₀ hδ_pos hnorm_ge
            have hδ_inv : δ⁻¹ = 2 * ((M : ℝ) + 1) := by dsimp [δ]; field_simp
            linarith
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
      _ = (∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
            (zetaZeroMult ρ : ℝ)) * (2 * ((M : ℝ) + 1)) := by
          rw [Finset.sum_mul]
      _ ≤ (2 * B₀ * Real.log ((k : ℝ) + 10)) * (2 * (B + 1) * Real.log ((k : ℝ) + 10)) := by
          exact mul_le_mul hsum_ball_bound hM_mul (by positivity) (by positivity)
      _ = 4 * B₀ * (B + 1) * (Real.log ((k : ℝ) + 10)) ^ 2 := by ring
  have hloc := hC₄ t_signed s hs_ball hs_ne0 hs_ne1
  have hnorm_id := norm_logDeriv_triangle s (2 + Complex.I * t_signed)
  have h1_le_sq : 1 ≤ (Real.log ((k : ℝ) + 10)) ^ 2 := by
    simpa using one_le_pow₀ hlogk_ge1 (n := 2)
  have hlog_le_sq : Real.log ((k : ℝ) + 10) ≤ (Real.log ((k : ℝ) + 10)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlogk_ge1 (by linarith : 0 ≤ Real.log ((k : ℝ) + 10))
    simpa [sq] using hmul
  have hloc' : ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
        (zetaZeroMult ρ : ℂ) / (s - ρ)‖ ≤
      2 * C₄ * (Real.log ((k : ℝ) + 10)) ^ 2 := by
    have h1 : C₄ * Real.log (|t_signed| + 10) ≤ 2 * C₄ * Real.log ((k : ℝ) + 10) := by
      have := mul_le_mul_of_nonneg_left hlogT_le hC₄_pos.le
      linarith
    have h2 : 2 * C₄ * Real.log ((k : ℝ) + 10) ≤ 2 * C₄ * (Real.log ((k : ℝ) + 10)) ^ 2 :=
      mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
    linarith
  rw [add_mul, add_mul]
  linarith

/-- Explicit good-height theorem: for every `k ≥ 2`, there is `T ∈ [k, k + 1]` avoiding all
    nontrivial zero ordinates with `‖logDeriv ζ(σ ± i T)‖ ≤ 215000 * (log (k + 10))^2`
    uniformly for `σ ∈ [-1/4, 2]`. -/
theorem exists_good_height_explicit {k : ℕ} (hk : 2 ≤ k) :
    ∃ T ∈ Set.Icc (k : ℝ) (k + 1),
      (∀ ρ ∈ zetaNontrivialZerosUpTo ((k : ℝ) + 2), |ρ.im| ≠ T) ∧
      ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) 2,
        riemannZeta ((σ : ℂ) + Complex.I * T) ≠ 0 ∧
        riemannZeta ((σ : ℂ) - Complex.I * T) ≠ 0 ∧
        ‖logDeriv riemannZeta ((σ : ℂ) + Complex.I * T)‖ ≤ 215000 * (Real.log ((k : ℝ) + 10)) ^ 2 ∧
        ‖logDeriv riemannZeta ((σ : ℂ) - Complex.I * T)‖ ≤ 215000 * (Real.log ((k : ℝ) + 10)) ^ 2 := by
  obtain ⟨T, M, hT_mem, hM_bound, hdist⟩ :=
    exists_good_height_pigeonhole local_zero_count_bound_explicit hk
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hT_nonneg : 0 ≤ T := by linarith [hT_mem.1]
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  refine ⟨T, hT_mem, ?_, fun σ hσ => ?_⟩
  · intro ρ hρ hEq
    rcases zetaNontrivialZerosUpTo_spec hρ with ⟨hζ, hnt, _⟩
    have h1 := (hdist ρ hζ hnt).1
    have h2 := (hdist ρ hζ hnt).2
    rcases le_or_gt 0 ρ.im with h | h
    · rw [abs_of_nonneg h] at hEq; rw [hEq, sub_self, abs_zero] at h1
      linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < 2 * ((M : ℝ) + 1))]
    · rw [abs_of_neg h] at hEq
      have heq' : (-T) - ρ.im = 0 := by linarith
      rw [heq', abs_zero] at h2
      linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < 2 * ((M : ℝ) + 1))]
  · have hbP := good_height_vertical_bound (C₄ := 103000) (B₀ := 92) (B := 22)
      (by norm_num) (by norm_num) local_zero_count_closedBall_bound_explicit
      (fun u _ hs hζ hs1 => logDeriv_riemannZeta_local_approx_explicit u hs hζ hs1)
      hk hT_mem (abs_of_nonneg hT_nonneg) hσ hM_bound (fun ρ hζ hnt => (hdist ρ hζ hnt).1)
    have hbM := good_height_vertical_bound (C₄ := 103000) (B₀ := 92) (B := 22)
      (by norm_num) (by norm_num) local_zero_count_closedBall_bound_explicit
      (fun u _ hs hζ hs1 => logDeriv_riemannZeta_local_approx_explicit u hs hζ hs1)
      hk hT_mem (by rw [abs_neg, abs_of_nonneg hT_nonneg]) hσ hM_bound
      (fun ρ hζ hnt => (hdist ρ hζ hnt).2)
    have h_sub_eq : (σ : ℂ) - Complex.I * T = (σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ) := by
      push_cast; ring
    rw [← h_sub_eq] at hbM
    have hsq_nn : 0 ≤ (Real.log ((k : ℝ) + 10)) ^ 2 := sq_nonneg _
    have hcoef : (2 * (103000 : ℝ) + 4 * 92 * (22 + 1) + 1) ≤ 215000 := by norm_num
    exact ⟨hbP.1, hbM.1,
      le_trans hbP.2 (mul_le_mul_of_nonneg_right hcoef hsq_nn),
      le_trans hbM.2 (mul_le_mul_of_nonneg_right hcoef hsq_nn)⟩

/-- **Goal 4**: For every `k ≥ 2`, there is a height `T ∈ [k, k + 1]` staying at distance
    `≥ 1 / (2 * (M + 1))` from all nontrivial zero ordinates, yielding a `(log (k + 10))^2`
    bound on `logDeriv ζ(σ ± i T)` uniformly for `σ ∈ [-1/4, 2]`. -/
theorem exists_good_height :
    ∃ C₅ > 0, ∀ k : ℕ, 2 ≤ k →
      ∃ T ∈ Set.Icc (k : ℝ) (k + 1),
        (∀ ρ ∈ zetaNontrivialZerosUpTo ((k : ℝ) + 2), |ρ.im| ≠ T) ∧
        ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) 2,
          riemannZeta ((σ : ℂ) + Complex.I * T) ≠ 0 ∧
          riemannZeta ((σ : ℂ) - Complex.I * T) ≠ 0 ∧
          ‖logDeriv riemannZeta ((σ : ℂ) + Complex.I * T)‖ ≤ C₅ * (Real.log ((k : ℝ) + 10)) ^ 2 ∧
          ‖logDeriv riemannZeta ((σ : ℂ) - Complex.I * T)‖ ≤ C₅ * (Real.log ((k : ℝ) + 10)) ^ 2 :=
  ⟨215000, by norm_num, fun _ hk => exists_good_height_explicit hk⟩

/-!
### Section 2: Unconditional left vertical line bound on `Re(s) = -1/4`
-/

/-- Unconditional non-vanishing of `ζ(s)` on the vertical line `Re(s) = -1/4`. -/
theorem riemannZeta_ne_zero_neg_quarter (t : ℝ) :
    riemannZeta (-(1 / 4 : ℝ) + Complex.I * t) ≠ 0 := by
  intro hz0
  let s : ℂ := -(1 / 4 : ℝ) + Complex.I * t
  have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp [s] at hre
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hre := riemannZeta_re_pos_and_lt_one_of_nontrivial_zero hz0 hnt
  simp at hre
  linarith

/-- Explicit unconditional left vertical line bound on `Re(s) = -1/4` with constant `104000`. -/
theorem logDeriv_zeta_bound_neg_quarter_explicit (t : ℝ) :
    riemannZeta (-(1 / 4 : ℝ) + Complex.I * t) ≠ 0 ∧
    ‖logDeriv riemannZeta (-(1 / 4 : ℝ) + Complex.I * t)‖ ≤ 104000 * Real.log (|t| + 10) := by
  let s : ℂ := -(1 / 4 : ℝ) + Complex.I * t
  have hs_ne0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_neg_quarter t
  have hs_ne1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
  have hs_ball : s ∈ Metric.closedBall (2 + Complex.I * t) (9 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : s - (2 + Complex.I * t) = -((9 / 4 : ℝ) : ℂ) := by dsimp [s]; push_cast; ring
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hinv_le : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have hre : 1 ≤ ‖s - 1‖ := by
      have hs1_re : (s - 1).re = -(5 / 4 : ℝ) := by simp [s]; norm_num
      have h1 := Complex.abs_re_le_norm (s - 1)
      rw [hs1_re] at h1; norm_num at h1; linarith
    exact inv_le_one_of_one_le₀ hre
  have hlog10_ge1 : 1 ≤ Real.log (|t| + 10) := by
    have h10 : Real.exp 1 ≤ |t| + 10 := by linarith [Real.exp_one_lt_d9, abs_nonneg t]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (|t| + 10) := Real.log_le_log (Real.exp_pos 1) h10
  have hsum_bound :
      ‖∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)‖ ≤
        4 * 92 * Real.log (|t| + 10) := by
    calc ‖∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
            (zetaZeroMult ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
            ‖(zetaZeroMult ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
            4 * (zetaZeroMult ρ : ℝ) := by
          refine Finset.sum_le_sum (fun ρ hρ => ?_)
          rcases mem_riemannZetaZerosInBall_iff.1 hρ with ⟨hζ, hnt, _⟩
          have hre_01 := riemannZeta_re_pos_and_lt_one_of_nontrivial_zero hζ hnt
          have hnorm_ge : (1 / 4 : ℝ) ≤ ‖s - ρ‖ := by
            have h1 := Complex.abs_re_le_norm (s - ρ)
            have hs_re : s.re = -(1 / 4 : ℝ) := by simp [s]
            rw [Complex.sub_re, hs_re, abs_of_neg (by linarith [hre_01.1])] at h1
            linarith [hre_01.1]
          have hinv : ‖s - ρ‖⁻¹ ≤ 4 :=
            (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hnorm_ge).trans_eq (by norm_num)
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _)
      _ = 4 * ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
            (zetaZeroMult ρ : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 4 * (92 * Real.log (|t| + 10)) := by
          have hS : ∀ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
              ρ ∈ Metric.closedBall (2 + Complex.I * t) (11 / 4 : ℝ) ∧
              riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) := by
            intro ρ hρ
            rcases mem_riemannZetaZerosInBall_iff.1 hρ with ⟨hζ, hnt, hball⟩
            exact ⟨Metric.ball_subset_closedBall hball, hζ, hnt⟩
          exact mul_le_mul_of_nonneg_left
            (le_trans (sum_zetaZeroMult_le_divisor_closedBall _ hS)
              (local_zero_count_closedBall_bound_explicit t)) (by norm_num)
      _ = 4 * 92 * Real.log (|t| + 10) := by ring
  have hloc := logDeriv_riemannZeta_local_approx_explicit t hs_ball hs_ne0 hs_ne1
  have hnorm_id := norm_logDeriv_triangle s (2 + Complex.I * t)
  refine ⟨hs_ne0, ?_⟩
  have h1_le_log : ‖(s - 1)⁻¹‖ ≤ Real.log (|t| + 10) := le_trans hinv_le hlog10_ge1
  linarith

/-- **Goal 5 (Unconditional)**: Because every nontrivial zero satisfies `0 < Re(ρ) < 1`,
    we have `|s - ρ| ≥ 1/4` unconditionally on `Re(s) = -1/4`, giving
    `‖logDeriv ζ(-1/4 + i t)‖ ≤ C₆ * log(|t| + 10)` without assuming `RiemannHypothesis`. -/
theorem logDeriv_zeta_bound_neg_quarter :
    ∃ C₆ > 0, ∀ t : ℝ,
      riemannZeta (-(1 / 4 : ℝ) + Complex.I * t) ≠ 0 ∧
      ‖logDeriv riemannZeta (-(1 / 4 : ℝ) + Complex.I * t)‖ ≤ C₆ * Real.log (|t| + 10) :=
  ⟨104000, by norm_num, logDeriv_zeta_bound_neg_quarter_explicit⟩

end VonKoch
