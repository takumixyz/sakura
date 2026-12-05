module

public import VonKoch.RectResidue
public import VonKoch.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Real Complex MeasureTheory intervalIntegral Finset Filter
open scoped Topology ArithmeticFunction.vonMangoldt

namespace VonKoch

/-- Integrated Chebyshev `ψ` function: `ψ₁(x) = ∫ t in 0..x, ψ(t)`. -/
noncomputable def psi1 (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Chebyshev.psi t

/-- For `1 ≤ x`, `ψ₁(x) = ∑_{1 ≤ n ≤ ⌊x⌋} Λ(n) * (x - n)`. -/
theorem psi1_eq_sum {x : ℝ} (hx : 1 ≤ x) :
    psi1 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - n) := by
  have hx0 : (0 : ℝ) ≤ x := le_trans zero_le_one hx
  have hpsi_eq : ∀ t ∈ Set.Icc (0 : ℝ) x,
      Chebyshev.psi t = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0 := by
    intro t ht
    rw [Chebyshev.psi_eq_sum_Icc]
    have hIcc0 : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hIcc0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, _⟩, hnt⟩
      exact ⟨hn1, Nat.le_floor hnt⟩
    · rintro ⟨hn1, hnt⟩
      have hnt' : (n : ℝ) ≤ t := (Nat.le_floor_iff ht.1).mp hnt
      exact ⟨⟨hn1, Nat.le_floor (le_trans hnt' ht.2)⟩, hnt'⟩
  have hint_step : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      IntervalIntegrable (fun t : ℝ => if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0)
        volume 0 x := by
    intro n _
    refine Monotone.intervalIntegrable ?_
    intro a b hab
    by_cases ha : (n : ℝ) ≤ a
    · simp [ha, le_trans ha hab]
    · by_cases hb : (n : ℝ) ≤ b
      · simp [ha, hb, ArithmeticFunction.vonMangoldt_nonneg]
      · simp [ha, hb]
  have hcongr : ∫ t in (0 : ℝ)..x, Chebyshev.psi t =
      ∫ t in (0 : ℝ)..x, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) := by
    rw [intervalIntegral.integral_of_le hx0, intervalIntegral.integral_of_le hx0]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    exact hpsi_eq t ⟨le_of_lt ht.1, ht.2⟩
  have hsum_int : ∀ s : Finset ℕ,
      (∀ n ∈ s, IntervalIntegrable
        (fun t : ℝ => if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) volume 0 x) →
      (∫ t in (0 : ℝ)..x, ∑ n ∈ s,
          if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) =
        ∑ n ∈ s, ∫ t in (0 : ℝ)..x,
          if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0 := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hns ih =>
      have hn := hs n (Finset.mem_insert_self n s)
      have hs' : ∀ m ∈ s, IntervalIntegrable
          (fun t : ℝ => if (m : ℝ) ≤ t then ArithmeticFunction.vonMangoldt m else 0) volume 0 x :=
        fun m hm => hs m (Finset.mem_insert_of_mem hm)
      have hEq : (fun t : ℝ => ∑ m ∈ s,
          if (m : ℝ) ≤ t then ArithmeticFunction.vonMangoldt m else 0) =
          ∑ m ∈ s, (fun t : ℝ => if (m : ℝ) ≤ t then ArithmeticFunction.vonMangoldt m else 0) := by
        ext t
        simp only [Finset.sum_apply]
      have hsum_s : IntervalIntegrable
          (fun t : ℝ => ∑ m ∈ s, if (m : ℝ) ≤ t then ArithmeticFunction.vonMangoldt m else 0) volume 0 x := by
        rw [hEq]; exact IntervalIntegrable.sum s hs'
      have hcongr' : (fun t : ℝ => ∑ m ∈ insert n s,
            if (m : ℝ) ≤ t then ArithmeticFunction.vonMangoldt m else 0) =
          (fun t : ℝ => (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) +
            ∑ m ∈ s, if (m : ℝ) ≤ t then ArithmeticFunction.vonMangoldt m else 0) :=
        funext fun t => Finset.sum_insert hns
      rw [hcongr', intervalIntegral.integral_add hn hsum_s, Finset.sum_insert hns, ih hs']
  unfold psi1
  rw [hcongr, hsum_int (Finset.Icc 1 ⌊x⌋₊) hint_step]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnx_nat : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.1 hn).2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hnx_nat
  have hint0n : IntervalIntegrable
      (fun t : ℝ => if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) volume 0 (n : ℝ) :=
    (hint_step n hn).mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
      (by rw [Set.uIcc_of_le hx0]; exact ⟨hn0, hnx⟩))
  have hintnx : IntervalIntegrable
      (fun t : ℝ => if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) volume (n : ℝ) x :=
    (hint_step n hn).mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le hx0]; exact ⟨hn0, hnx⟩) (Set.right_mem_uIcc))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0n hintnx]
  have hleft : (∫ t in (0 : ℝ)..(n : ℝ),
      if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hn0, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have h0 : ∫ t in Set.Ioo (0 : ℝ) (n : ℝ),
        (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) =
        ∫ _ in Set.Ioo (0 : ℝ) (n : ℝ), (0 : ℝ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      simp [not_le.mpr ht.2]
    rw [h0]
    simp
  have hright : (∫ t in (n : ℝ)..x,
      if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) =
      ArithmeticFunction.vonMangoldt n * (x - n) := by
    rw [intervalIntegral.integral_of_le hnx]
    have h1 : ∫ t in Set.Ioc (n : ℝ) x,
        (if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n else 0) =
        ∫ _ in Set.Ioc (n : ℝ) x, ArithmeticFunction.vonMangoldt n := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      simp [le_of_lt ht.1]
    rw [h1, ← intervalIntegral.integral_of_le hnx, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hleft, zero_add, hright]

/-- Forward monotonicity bound: `ψ(x) ≤ (ψ₁(x + h) - ψ₁(x)) / h` for `h > 0`. -/
theorem psi_le_psi1_forward_diff {x h : ℝ} (hh : 0 < h) :
    Chebyshev.psi x ≤ (psi1 (x + h) - psi1 x) / h := by
  have hint1 : IntervalIntegrable Chebyshev.psi volume 0 x :=
    Chebyshev.psi_mono.intervalIntegrable
  have hint2 : IntervalIntegrable Chebyshev.psi volume x (x + h) :=
    Chebyshev.psi_mono.intervalIntegrable
  have hdiff : psi1 (x + h) - psi1 x = ∫ t in x..(x + h), Chebyshev.psi t := by
    unfold psi1
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    ring
  rw [hdiff, le_div_iff₀ hh]
  have hle : x ≤ x + h := le_of_lt (lt_add_of_pos_right x hh)
  have hconst : Chebyshev.psi x * h = ∫ _ in x..(x + h), Chebyshev.psi x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst]
  refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hint2 (fun t ht => ?_)
  exact Chebyshev.psi_mono ht.1

/-- Backward monotonicity bound: `(ψ₁(x) - ψ₁(x - h)) / h ≤ ψ(x)` for `h > 0`. -/
theorem psi1_backward_diff_le_psi {x h : ℝ} (hh : 0 < h) :
    (psi1 x - psi1 (x - h)) / h ≤ Chebyshev.psi x := by
  have hint1 : IntervalIntegrable Chebyshev.psi volume 0 (x - h) :=
    Chebyshev.psi_mono.intervalIntegrable
  have hint2 : IntervalIntegrable Chebyshev.psi volume (x - h) x :=
    Chebyshev.psi_mono.intervalIntegrable
  have hdiff : psi1 x - psi1 (x - h) = ∫ t in (x - h)..x, Chebyshev.psi t := by
    unfold psi1
    have h_add := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    linarith
  rw [hdiff, div_le_iff₀ hh]
  have hle : x - h ≤ x := sub_le_self x hh.le
  have hconst : Chebyshev.psi x * h = ∫ _ in (x - h)..x, Chebyshev.psi x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst]
  refine intervalIntegral.integral_mono_on hle hint2 intervalIntegrable_const (fun t ht => ?_)
  exact Chebyshev.psi_mono ht.2

/-- Monotonicity sandwich for `ψ(x)` via `ψ₁` differences (`0 < h`). -/
theorem psi1_monotonicity_sandwich {x h : ℝ} (hh : 0 < h) :
    (psi1 x - psi1 (x - h)) / h ≤ Chebyshev.psi x ∧
      Chebyshev.psi x ≤ (psi1 (x + h) - psi1 x) / h :=
  ⟨psi1_backward_diff_le_psi hh, psi_le_psi1_forward_diff hh⟩

/-- Smoothed Perron kernel `y ^ (s + 1) / (s * (s + 1))`. -/
noncomputable def perronKernel (y : ℝ) (s : ℂ) : ℂ :=
  (y : ℂ) ^ (s + 1) / (s * (s + 1))

private lemma norm_sq_add_mul_I (a t : ℝ) :
    ‖(a : ℂ) + Complex.I * t‖ ^ 2 = a ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma norm_mul_add_one_ge_sq {a m t : ℝ} (hm : 0 ≤ m)
    (hma : m ≤ |a|) (hma1 : m ≤ |a + 1|) :
    m ^ 2 + t ^ 2 ≤ ‖((a : ℂ) + Complex.I * t) * (((a : ℂ) + Complex.I * t) + 1)‖ := by
  have ha_sq : m ^ 2 ≤ a ^ 2 := by
    calc m ^ 2 ≤ |a| ^ 2 := pow_le_pow_left₀ hm hma 2
      _ = a ^ 2 := sq_abs a
  have ha1_sq : m ^ 2 ≤ (a + 1) ^ 2 := by
    calc m ^ 2 ≤ |a + 1| ^ 2 := pow_le_pow_left₀ hm hma1 2
      _ = (a + 1) ^ 2 := sq_abs (a + 1)
  have h1 : m ^ 2 + t ^ 2 ≤ ‖(a : ℂ) + Complex.I * t‖ ^ 2 := by
    rw [norm_sq_add_mul_I]
    linarith
  have h2 : m ^ 2 + t ^ 2 ≤ ‖((a : ℂ) + Complex.I * t) + 1‖ ^ 2 := by
    have hre : ((a : ℂ) + Complex.I * t) + 1 = ((a + 1 : ℝ) : ℂ) + Complex.I * t := by
      push_cast; ring
    rw [hre, norm_sq_add_mul_I]
    linarith
  have hnonneg : 0 ≤ m ^ 2 + t ^ 2 := add_nonneg (sq_nonneg m) (sq_nonneg t)
  have hsq : (m ^ 2 + t ^ 2) ^ 2 ≤ ‖((a : ℂ) + Complex.I * t) * (((a : ℂ) + Complex.I * t) + 1)‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    calc (m ^ 2 + t ^ 2) ^ 2 = (m ^ 2 + t ^ 2) * (m ^ 2 + t ^ 2) := sq _
      _ ≤ ‖(a : ℂ) + Complex.I * t‖ ^ 2 * ‖((a : ℂ) + Complex.I * t) + 1‖ ^ 2 :=
          mul_le_mul h1 h2 hnonneg (sq_nonneg _)
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hnonneg, abs_of_nonneg (norm_nonneg _)] at habs

lemma integrable_inv_sq_add {m : ℝ} (hm : 0 < m) :
    Integrable (fun t : ℝ => (m ^ 2 + t ^ 2)⁻¹) := by
  have heq : (fun t : ℝ => (m ^ 2 + t ^ 2)⁻¹) =
      (fun t : ℝ => (m ^ 2)⁻¹ * (1 + (m⁻¹ * t) ^ 2)⁻¹) := by
    ext t
    field_simp [hm.ne']
  rw [heq]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hm.ne')).const_mul (m ^ 2)⁻¹

private lemma integral_inv_sq_add {m : ℝ} (hm : 0 < m) :
    ∫ t : ℝ, (m ^ 2 + t ^ 2)⁻¹ = Real.pi / m := by
  have heq : (fun t : ℝ => (m ^ 2 + t ^ 2)⁻¹) =
      (fun t : ℝ => (m ^ 2)⁻¹ * (1 + (m⁻¹ * t) ^ 2)⁻¹) := by
    ext t
    field_simp [hm.ne']
  rw [heq, MeasureTheory.integral_const_mul, integral_univ_inv_one_add_mul_sq m⁻¹,
    abs_of_pos (inv_pos.mpr hm)]
  field_simp [hm.ne']

private lemma perronKernel_norm_le {y a m t : ℝ} (hy : 0 < y) (hm : 0 < m)
    (hma : m ≤ |a|) (hma1 : m ≤ |a + 1|) :
    ‖perronKernel y ((a : ℂ) + Complex.I * t)‖ ≤ y ^ (a + 1) * (m ^ 2 + t ^ 2)⁻¹ := by
  have hden_ge : m ^ 2 + t ^ 2 ≤ ‖((a : ℂ) + Complex.I * t) * (((a : ℂ) + Complex.I * t) + 1)‖ :=
    norm_mul_add_one_ge_sq hm.le hma hma1
  have hmt_pos : 0 < m ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hm.ne') (sq_nonneg t)
  have hnum : ‖(y : ℂ) ^ ((a : ℂ) + Complex.I * t + 1)‖ = y ^ (a + 1) := by
    rw [norm_ofReal_cpow hy]
    congr 1
    simp
  unfold perronKernel
  rw [norm_div, hnum, div_eq_mul_inv]
  gcongr

private lemma continuous_perronKernel_vert {y a : ℝ} (hy : 0 < y) (ha0 : a ≠ 0) (ha1 : a ≠ -1) :
    Continuous (fun t : ℝ => perronKernel y ((a : ℂ) + Complex.I * t)) := by
  unfold perronKernel
  have hnum : Continuous (fun t : ℝ => (y : ℂ) ^ ((a : ℂ) + Complex.I * t + 1)) := by
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have heq : (fun t : ℝ => (y : ℂ) ^ ((a : ℂ) + Complex.I * t + 1)) =
        (fun t : ℝ => Complex.exp (Complex.log (y : ℂ) * ((a : ℂ) + Complex.I * t + 1))) := by
      ext t; rw [Complex.cpow_def_of_ne_zero hy0]
    rw [heq]
    fun_prop
  refine hnum.div (by fun_prop) (fun t => ?_)
  refine mul_ne_zero ?_ ?_
  · intro h
    have := congrArg Complex.re h
    simp at this
    exact ha0 this
  · intro h
    have := congrArg Complex.re h
    simp at this
    exact ha1 (by linarith)

private lemma integrable_perronKernel_vert {y a : ℝ} (hy : 0 < y) (ha0 : a ≠ 0) (ha1 : a ≠ -1) :
    Integrable (fun t : ℝ => perronKernel y ((a : ℂ) + Complex.I * t)) := by
  set m : ℝ := min |a| |a + 1|
  have hm : 0 < m := lt_min (abs_pos.mpr ha0) (abs_pos.mpr (by intro h; exact ha1 (by linarith)))
  refine ((integrable_inv_sq_add hm).const_mul (y ^ (a + 1))).mono'
    (continuous_perronKernel_vert hy ha0 ha1).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun t => ?_)
  exact perronKernel_norm_le hy hm (min_le_left _ _) (min_le_right _ _)

private lemma norm_integral_perronKernel_vert_le {y a m : ℝ} (hy : 0 < y) (hm : 0 < m)
    (hma : m ≤ |a|) (hma1 : m ≤ |a + 1|)
    (hint : Integrable (fun t : ℝ => perronKernel y ((a : ℂ) + Complex.I * t))) :
    ‖∫ t : ℝ, perronKernel y ((a : ℂ) + Complex.I * t)‖ ≤ y ^ (a + 1) * (Real.pi / m) := by
  calc ‖∫ t : ℝ, perronKernel y ((a : ℂ) + Complex.I * t)‖
      ≤ ∫ t : ℝ, ‖perronKernel y ((a : ℂ) + Complex.I * t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, y ^ (a + 1) * (m ^ 2 + t ^ 2)⁻¹ := by
        refine MeasureTheory.integral_mono hint.norm ((integrable_inv_sq_add hm).const_mul _) ?_
        intro t
        exact perronKernel_norm_le hy hm hma hma1
    _ = y ^ (a + 1) * (Real.pi / m) := by
        rw [MeasureTheory.integral_const_mul, integral_inv_sq_add hm]

private lemma differentiable_cpow_ofReal_add_one {y : ℝ} (hy : 0 < y) :
    Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ (s + 1)) := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have heq : (fun s : ℂ => (y : ℂ) ^ (s + 1)) =
      (fun s : ℂ => Complex.exp (Complex.log (y : ℂ) * (s + 1))) := by
    ext s; exact Complex.cpow_def_of_ne_zero hy0 (s + 1)
  rw [heq]
  exact ((differentiable_id.add_const 1).const_mul (Complex.log (y : ℂ))).cexp

private lemma perronKernel_horiz_tendsto_zero {y a b : ℝ} (hy : 0 < y) (hab : a ≤ b) :
    Tendsto
      (fun T : ℝ =>
        ∫ x in a..b, perronKernel y ((x : ℂ) + Complex.I * (-T)) -
          perronKernel y ((x : ℂ) + Complex.I * T))
      atTop (𝓝 0) := by
  let C : ℝ := max (y ^ (a + 1)) (y ^ (b + 1))
  have hC : ∀ x ∈ Set.Icc a b, y ^ (x + 1) ≤ C := by
    intro x hx
    rcases le_or_gt y 1 with hy1 | hy1
    · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith [hx.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith [hx.2])).trans (le_max_right _ _)
  have hbound : ∀ T : ℝ, 1 ≤ T →
      ‖∫ x in a..b, perronKernel y ((x : ℂ) + Complex.I * (-T)) -
        perronKernel y ((x : ℂ) + Complex.I * T)‖ ≤ (2 * C / T ^ 2) * |b - a| := by
    intro T hT
    have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
    rw [Set.uIoc_of_le hab] at hx
    have hx_Icc : x ∈ Set.Icc a b := ⟨le_of_lt hx.1, hx.2⟩
    have h_side : ∀ sgn : ℝ, |sgn| = T →
        ‖perronKernel y ((x : ℂ) + Complex.I * sgn)‖ ≤ C / T ^ 2 := by
      intro sgn hsgn
      let z : ℂ := (x : ℂ) + Complex.I * sgn
      have hz_im : T ≤ ‖z‖ := by
        calc T = |sgn| := hsgn.symm
          _ = |z.im| := by simp [z]
          _ ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hz1_im : T ≤ ‖z + 1‖ := by
        calc T = |sgn| := hsgn.symm
          _ = |(z + 1).im| := by simp [z]
          _ ≤ ‖z + 1‖ := Complex.abs_im_le_norm (z + 1)
      have hden : T ^ 2 ≤ ‖z * (z + 1)‖ := by
        rw [norm_mul, sq]
        exact mul_le_mul hz_im hz1_im hT0.le (norm_nonneg _)
      have hnum : ‖(y : ℂ) ^ (z + 1)‖ ≤ C := by
        rw [norm_ofReal_cpow hy]
        simpa [z] using hC x hx_Icc
      unfold perronKernel
      rw [norm_div]
      exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hT0) hden
    calc ‖perronKernel y ((x : ℂ) + Complex.I * (-T)) - perronKernel y ((x : ℂ) + Complex.I * T)‖
        ≤ ‖perronKernel y ((x : ℂ) + Complex.I * (-T))‖ +
            ‖perronKernel y ((x : ℂ) + Complex.I * T)‖ := norm_sub_le _ _
      _ ≤ C / T ^ 2 + C / T ^ 2 := by
          refine add_le_add ?_ (h_side T (abs_of_pos hT0))
          simpa only [Complex.ofReal_neg] using h_side (-T) (by simp [abs_of_pos hT0])
      _ = 2 * C / T ^ 2 := by ring
  have hlim0 : Tendsto (fun T : ℝ => (2 * C / T ^ 2) * |b - a|) atTop (𝓝 0) := by
    have hpow : Tendsto (fun T : ℝ => T ^ (-2 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hpow' : Tendsto (fun T : ℝ => (2 * C * |b - a|) * (T ^ (-2 : ℝ))) atTop (𝓝 0) := by
      simpa using hpow.const_mul (2 * C * |b - a|)
    refine hpow'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
    ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim0
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
  exact hbound T hT

private lemma rectIntegral_perronKernel_split {y a b T : ℝ} (hy : 0 < y)
    (ha0 : a ≠ 0) (ha1 : a ≠ -1) (hb0 : b ≠ 0) (hb1 : b ≠ -1) :
    rectIntegral (perronKernel y) a b (-T) T =
      (∫ x in a..b, perronKernel y ((x : ℂ) + Complex.I * (-T)) -
          perronKernel y ((x : ℂ) + Complex.I * T)) +
        Complex.I * ((∫ t in (-T)..T, perronKernel y ((b : ℂ) + Complex.I * t)) -
          (∫ t in (-T)..T, perronKernel y ((a : ℂ) + Complex.I * t))) := by
  unfold rectIntegral
  have hint_b : IntervalIntegrable (fun t : ℝ => perronKernel y ((b : ℂ) + Complex.I * t))
      volume (-T) T :=
    (continuous_perronKernel_vert hy hb0 hb1).intervalIntegrable (-T) T
  have hint_a : IntervalIntegrable (fun t : ℝ => perronKernel y ((a : ℂ) + Complex.I * t))
      volume (-T) T :=
    (continuous_perronKernel_vert hy ha0 ha1).intervalIntegrable (-T) T
  rw [intervalIntegral.integral_sub hint_b hint_a]
  simp only [Complex.ofReal_neg]

private lemma smoothed_perron_kernel_integral_ge_one {y : ℝ} (hy1 : 1 ≤ y) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t) = (y - 1 : ℂ) := by
  have hy : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hint2 : Integrable (fun t : ℝ => perronKernel y ((2 : ℂ) + Complex.I * t)) :=
    integrable_perronKernel_vert hy (by norm_num) (by norm_num)
  have hR_eq : ∀ R : ℝ, 2 ≤ R →
      Complex.I * ((∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t)) -
          (∫ t : ℝ, perronKernel y (((-R : ℝ) : ℂ) + Complex.I * t))) =
        2 * Real.pi * Complex.I * ((y : ℂ) - 1) := by
    intro R hR2
    have hRa0 : (-R : ℝ) ≠ 0 := by linarith
    have hRa1 : (-R : ℝ) ≠ -1 := by linarith
    have hintR : Integrable (fun t : ℝ => perronKernel y (((-R : ℝ) : ℂ) + Complex.I * t)) :=
      integrable_perronKernel_vert hy hRa0 hRa1
    have hrect_val : ∀ T : ℝ, 0 < T →
        rectIntegral (perronKernel y) (-R) 2 (-T) T = 2 * Real.pi * Complex.I * ((y : ℂ) - 1) := by
      intro T hT
      let P : Finset ℂ := {0, -1}
      let res : ℂ → ℂ := fun s => if s = 0 then (y : ℂ) else -1
      have hP : ∀ p ∈ P, p ∈ Set.Ioo (-R) 2 ×ℂ Set.Ioo (-T) T := by
        intro p hp
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ⟨⟨by simp; linarith, by simp⟩, ⟨by simp; linarith, by simp [hT]⟩⟩
        · exact ⟨⟨by simp; linarith, by simp; norm_num⟩, ⟨by simp; linarith, by simp [hT]⟩⟩
      have hG : DifferentiableOn ℂ (perronKernel y) (Set.univ \ (P : Set ℂ)) := by
        intro s hs
        have hs0 : s ≠ 0 := fun h => hs.2 (by simp [P, h])
        have hs1 : s ≠ -1 := fun h => hs.2 (by simp [P, h])
        have hden : s * (s + 1) ≠ 0 := mul_ne_zero hs0 (fun h => hs1 (eq_neg_of_add_eq_zero_left h))
        exact ((differentiable_cpow_ofReal_add_one hy s).div
          (differentiableAt_id.mul (differentiableAt_id.add_const 1)) hden).differentiableWithinAt
      have hres : ∀ p ∈ P, ∃ L : ℂ,
          Tendsto (fun s => perronKernel y s - res p / (s - p)) (𝓝[≠] p) (𝓝 L) := by
        intro p hp
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · let f₀ : ℂ → ℂ := fun s => (y : ℂ) ^ (s + 1) / (s + 1)
          have hf₀_diff : DifferentiableAt ℂ f₀ 0 :=
            (differentiable_cpow_ofReal_add_one hy 0).div
              (differentiableAt_id.add_const 1) (by norm_num)
          have hf₀_val : f₀ 0 = res 0 := by
            simp [f₀, res]
          refine ⟨deriv f₀ 0, ?_⟩
          rw [← hf₀_val]
          refine tendsto_sub_div_of_hasDerivAt hf₀_diff.hasDerivAt ?_
          have hmem : ({(-1 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝[≠] (0 : ℂ) :=
            mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds (by norm_num))
          filter_upwards [hmem, self_mem_nhdsWithin] with s hs1 hs0
          have hs1' : s + 1 ≠ 0 := fun h => hs1 (eq_neg_of_add_eq_zero_left h)
          have hs0' : s ≠ 0 := hs0
          unfold perronKernel f₀
          rw [sub_zero]
          field_simp [hs0', hs1']
        · let f₁ : ℂ → ℂ := fun s => (y : ℂ) ^ (s + 1) / s
          have hf₁_diff : DifferentiableAt ℂ f₁ (-1) :=
            (differentiable_cpow_ofReal_add_one hy (-1)).div differentiableAt_id (by norm_num)
          have hf₁_val : f₁ (-1) = res (-1) := by
            simp [f₁, res]
          refine ⟨deriv f₁ (-1), ?_⟩
          rw [← hf₁_val]
          refine tendsto_sub_div_of_hasDerivAt hf₁_diff.hasDerivAt ?_
          have hmem : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝[≠] (-1 : ℂ) :=
            mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds (by norm_num))
          filter_upwards [hmem, self_mem_nhdsWithin] with s hs0 hs1
          have hs0' : s ≠ 0 := hs0
          have hs1' : s + 1 ≠ 0 := fun h => hs1 (eq_neg_of_add_eq_zero_left h)
          unfold perronKernel f₁
          rw [sub_neg_eq_add]
          field_simp [hs0', hs1']
      have hres_sum : ∑ p ∈ P, res p = (y : ℂ) - 1 := by
        have h01 : (0 : ℂ) ∉ ({-1} : Finset ℂ) := by norm_num
        simp [P, Finset.sum_insert h01, res]
        ring
      have hmain := rectIntegral_eq_two_pi_I_mul_sum_res (by linarith : -R < 2) (by linarith : -T < T)
        isOpen_univ (Set.subset_univ _) P hP (perronKernel y) res hG hres
      rwa [hres_sum] at hmain
    have htend_2 : Tendsto (fun T : ℝ => ∫ t in (-T)..T, perronKernel y ((2 : ℂ) + Complex.I * t))
        atTop (𝓝 (∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t))) :=
      intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
    have htend_R : Tendsto (fun T : ℝ => ∫ t in (-T)..T, perronKernel y (((-R : ℝ) : ℂ) + Complex.I * t))
        atTop (𝓝 (∫ t : ℝ, perronKernel y (((-R : ℝ) : ℂ) + Complex.I * t))) :=
      intervalIntegral_tendsto_integral hintR tendsto_neg_atTop_atBot tendsto_id
    have htend_rect : Tendsto (fun T : ℝ => rectIntegral (perronKernel y) (-R) 2 (-T) T)
        atTop (𝓝 (Complex.I * ((∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t)) -
          (∫ t : ℝ, perronKernel y (((-R : ℝ) : ℂ) + Complex.I * t))))) := by
      have hcomb := (perronKernel_horiz_tendsto_zero hy (by linarith : -R ≤ 2)).add
        ((htend_2.sub htend_R).const_mul Complex.I)
      rw [zero_add] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T _hT
      exact (rectIntegral_perronKernel_split hy hRa0 hRa1 (by norm_num) (by norm_num)).symm
    have hconst : Tendsto (fun T : ℝ => rectIntegral (perronKernel y) (-R) 2 (-T) T)
        atTop (𝓝 (2 * Real.pi * Complex.I * ((y : ℂ) - 1))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      exact (hrect_val T hT).symm
    exact tendsto_nhds_unique htend_rect hconst
  have hR_tendsto_zero : Tendsto
      (fun R : ℝ => ∫ t : ℝ, perronKernel y (((-R : ℝ) : ℂ) + Complex.I * t))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsub1 : Tendsto (fun R : ℝ => R - 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b + 1, fun R hR => by linarith⟩)
    have hlim0 : Tendsto (fun R : ℝ => Real.pi * (R - 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hsub1).const_mul Real.pi
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim0
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR
    have hm : 0 < R - 1 := by linarith
    have hma : R - 1 ≤ |-R| := by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
    have hma1 : R - 1 ≤ |-R + 1| := by
      rw [show -R + 1 = -(R - 1) by ring, abs_neg, abs_of_pos hm]
    have hintR := integrable_perronKernel_vert (a := -R) hy (by linarith) (by linarith)
    have hbound := norm_integral_perronKernel_vert_le hy hm hma hma1 hintR
    have hy_le : y ^ (-R + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
    calc ‖∫ t : ℝ, perronKernel y (((-R : ℝ) : ℂ) + Complex.I * t)‖
        ≤ y ^ (-R + 1) * (Real.pi / (R - 1)) := hbound
      _ ≤ 1 * (Real.pi / (R - 1)) := by
          gcongr
      _ = Real.pi * (R - 1)⁻¹ := by ring
  have hconst_R : Tendsto
      (fun R : ℝ => Complex.I * ((∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t)) -
        (∫ t : ℝ, perronKernel y (((-R : ℝ) : ℂ) + Complex.I * t))))
      atTop (𝓝 (Complex.I * (∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t)))) := by
    simpa using ((tendsto_const_nhds.sub hR_tendsto_zero).const_mul Complex.I)
  have hconst_R2 : Tendsto
      (fun R : ℝ => Complex.I * ((∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t)) -
        (∫ t : ℝ, perronKernel y (((-R : ℝ) : ℂ) + Complex.I * t))))
      atTop (𝓝 (2 * Real.pi * Complex.I * ((y : ℂ) - 1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR
    exact (hR_eq R hR).symm
  have heq := tendsto_nhds_unique hconst_R hconst_R2
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hmul : ∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t) =
      2 * Real.pi * ((y : ℂ) - 1) := by
    apply mul_left_cancel₀ hI
    calc Complex.I * ∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t)
        = 2 * Real.pi * Complex.I * ((y : ℂ) - 1) := heq
      _ = Complex.I * (2 * Real.pi * ((y : ℂ) - 1)) := by ring
  rw [hmul]
  field_simp [hpi]

private lemma smoothed_perron_kernel_integral_lt_one {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t) = 0 := by
  have hint2 : Integrable (fun t : ℝ => perronKernel y ((2 : ℂ) + Complex.I * t)) :=
    integrable_perronKernel_vert hy (by norm_num) (by norm_num)
  have hR_eq : ∀ R : ℝ, 2 < R →
      ∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t) =
        ∫ t : ℝ, perronKernel y ((R : ℂ) + Complex.I * t) := by
    intro R hR2
    have hintR : Integrable (fun t : ℝ => perronKernel y ((R : ℂ) + Complex.I * t)) :=
      integrable_perronKernel_vert hy (by linarith) (by linarith)
    have hrect_zero : ∀ T : ℝ, 0 < T → rectIntegral (perronKernel y) 2 R (-T) T = 0 := by
      intro T hT
      refine rectIntegral_eq_zero_of_differentiableOn hR2.le (by linarith) (fun s hs => ?_)
      have hs_re : 2 ≤ s.re := hs.1.1
      have hs0 : s ≠ 0 := fun h => by rw [h] at hs_re; simp at hs_re; linarith
      have hs1 : s ≠ -1 := fun h => by rw [h] at hs_re; simp at hs_re; linarith
      have hden : s * (s + 1) ≠ 0 := mul_ne_zero hs0 (fun h => hs1 (eq_neg_of_add_eq_zero_left h))
      exact ((differentiable_cpow_ofReal_add_one hy s).div
        (differentiableAt_id.mul (differentiableAt_id.add_const 1)) hden).differentiableWithinAt
    have htend_2 : Tendsto (fun T : ℝ => ∫ t in (-T)..T, perronKernel y ((2 : ℂ) + Complex.I * t))
        atTop (𝓝 (∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t))) :=
      intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
    have htend_R : Tendsto (fun T : ℝ => ∫ t in (-T)..T, perronKernel y ((R : ℂ) + Complex.I * t))
        atTop (𝓝 (∫ t : ℝ, perronKernel y ((R : ℂ) + Complex.I * t))) :=
      intervalIntegral_tendsto_integral hintR tendsto_neg_atTop_atBot tendsto_id
    have htend_rect : Tendsto (fun T : ℝ => rectIntegral (perronKernel y) 2 R (-T) T)
        atTop (𝓝 (Complex.I * ((∫ t : ℝ, perronKernel y ((R : ℂ) + Complex.I * t)) -
          (∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t))))) := by
      have hcomb := (perronKernel_horiz_tendsto_zero hy hR2.le).add
        ((htend_R.sub htend_2).const_mul Complex.I)
      rw [zero_add] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T _hT
      exact (rectIntegral_perronKernel_split hy (by norm_num) (by norm_num)
        (by linarith) (by linarith)).symm
    have hconst : Tendsto (fun T : ℝ => rectIntegral (perronKernel y) 2 R (-T) T) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      exact (hrect_zero T hT).symm
    have hdiff0 := tendsto_nhds_unique htend_rect hconst
    have hsub0 : (∫ t : ℝ, perronKernel y ((R : ℂ) + Complex.I * t)) -
        (∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t)) = 0 :=
      (mul_eq_zero.mp hdiff0).resolve_left Complex.I_ne_zero
    exact (sub_eq_zero.mp hsub0).symm
  have hR_tendsto_zero : Tendsto
      (fun R : ℝ => ∫ t : ℝ, perronKernel y ((R : ℂ) + Complex.I * t))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim0 : Tendsto (fun R : ℝ => Real.pi * R⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul Real.pi
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim0
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR2
    have hm : 0 < R := by linarith
    have hma : R ≤ |R| := le_abs_self R
    have hma1 : R ≤ |R + 1| := by rw [abs_of_pos (by linarith)]; linarith
    have hintR := integrable_perronKernel_vert (a := R) hy (by linarith) (by linarith)
    have hbound := norm_integral_perronKernel_vert_le hy hm hma hma1 hintR
    have hy_rpow : y ^ (R + 1) ≤ 1 := Real.rpow_le_one hy.le hy1 (by linarith)
    calc ‖∫ t : ℝ, perronKernel y ((R : ℂ) + Complex.I * t)‖
        ≤ y ^ (R + 1) * (Real.pi / R) := hbound
      _ ≤ 1 * (Real.pi / R) := by gcongr
      _ = Real.pi * R⁻¹ := by ring
  have hconst_R : Tendsto
      (fun R : ℝ => ∫ t : ℝ, perronKernel y ((R : ℂ) + Complex.I * t))
      atTop (𝓝 (∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with R hR2
    exact hR_eq R hR2
  have hzero : ∫ t : ℝ, perronKernel y ((2 : ℂ) + Complex.I * t) = 0 :=
    tendsto_nhds_unique hconst_R hR_tendsto_zero
  rw [hzero, mul_zero]

/-- **Smoothed Perron kernel identity** (`0 < y`):
`(1 / (2π)) * ∫ t : ℝ, y^(3 + it) / ((2 + it)(3 + it)) = if 1 ≤ y then y - 1 else 0`. -/
theorem smoothed_perron_kernel_integral {y : ℝ} (hy : 0 < y) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, (y : ℂ) ^ ((3 : ℂ) + Complex.I * t) /
          (((2 : ℂ) + Complex.I * t) * ((3 : ℂ) + Complex.I * t)) =
      if 1 ≤ y then (y - 1 : ℂ) else 0 := by
  have hcongr : (fun t : ℝ => (y : ℂ) ^ ((3 : ℂ) + Complex.I * t) /
        (((2 : ℂ) + Complex.I * t) * ((3 : ℂ) + Complex.I * t))) =
      (fun t : ℝ => perronKernel y ((2 : ℂ) + Complex.I * t)) := by
    ext t
    unfold perronKernel
    congr 2 <;> ring
  rw [hcongr]
  by_cases hy1 : 1 ≤ y
  · simp only [hy1, ↓reduceIte]
    exact smoothed_perron_kernel_integral_ge_one hy1
  · simp only [hy1, ↓reduceIte]
    exact smoothed_perron_kernel_integral_lt_one hy (le_of_not_ge hy1)

private lemma cpow_div_nat_mul_self {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    (n : ℂ) ^ (-s) * (x : ℂ) ^ (s + 1) =
      (n : ℂ) * ((x / n : ℝ) : ℂ) ^ (s + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hxn0 : ((x / n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hx hn_pos).ne'
  have hcpow : ((x / n : ℝ) : ℂ) ^ (s + 1) = (x : ℂ) ^ (s + 1) * (n : ℂ) ^ (-(s + 1)) := by
    rw [Complex.cpow_def_of_ne_zero hxn0, Complex.cpow_def_of_ne_zero hx0,
      Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_log (div_pos hx hn_pos).le, Real.log_div hx.ne' hn_pos.ne',
      Complex.ofReal_sub, Complex.ofReal_log hx.le, Complex.ofReal_log hn_pos.le,
      Complex.ofReal_natCast]
    ring
  rw [hcpow]
  have hmul : (n : ℂ) * (n : ℂ) ^ (-(s + 1)) = (n : ℂ) ^ (-s) := by
    conv_lhs => lhs; rw [← Complex.cpow_one (n : ℂ)]
    rw [← Complex.cpow_add _ _ hn0]
    congr 1
    ring
  calc (n : ℂ) ^ (-s) * (x : ℂ) ^ (s + 1)
      = ((n : ℂ) * (n : ℂ) ^ (-(s + 1))) * (x : ℂ) ^ (s + 1) := by rw [hmul]
    _ = (n : ℂ) * ((x : ℂ) ^ (s + 1) * (n : ℂ) ^ (-(s + 1))) := by ring

/-- **Smoothed Perron formula for `ψ₁(x)`** (`x ≥ 1`):
`ψ₁(x) = (1 / (2π)) * ∫ t : ℝ, (-ζ'(2 + it) / ζ(2 + it)) * x^(3 + it) / ((2 + it)(3 + it))`. -/
theorem psi1_eq_smoothed_perron {x : ℝ} (hx : 1 ≤ x) :
    (psi1 x : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, (-deriv riemannZeta (2 + Complex.I * t) / riemannZeta (2 + Complex.I * t)) *
          ((x : ℂ) ^ ((3 : ℂ) + Complex.I * t) /
            (((2 : ℂ) + Complex.I * t) * ((3 : ℂ) + Complex.I * t))) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hre2 : ∀ t : ℝ, (1 : ℝ) < ((2 : ℂ) + Complex.I * t).re := by
    intro t; simp
  have hcongr_integrand :
      (fun t : ℝ => (-deriv riemannZeta (2 + Complex.I * t) / riemannZeta (2 + Complex.I * t)) *
        ((x : ℂ) ^ ((3 : ℂ) + Complex.I * t) /
          (((2 : ℂ) + Complex.I * t) * ((3 : ℂ) + Complex.I * t)))) =
      (fun t : ℝ => ∑' n : ℕ,
        LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 + Complex.I * t) n *
          perronKernel x (2 + Complex.I * t)) := by
    ext t
    rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (hre2 t)]
    have hsum : Summable (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
        (2 + Complex.I * t)) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (hre2 t)
    have hker : (x : ℂ) ^ ((3 : ℂ) + Complex.I * t) /
          (((2 : ℂ) + Complex.I * t) * ((3 : ℂ) + Complex.I * t)) =
        perronKernel x (2 + Complex.I * t) := by
      unfold perronKernel
      congr 2 <;> ring
    rw [hker, LSeries, ← hsum.tsum_mul_right]
  let F : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 + Complex.I * t) n *
      perronKernel x (2 + Complex.I * t)
  have hF_eq : ∀ n : ℕ, (n ≠ 0) → ∀ t : ℝ,
      F n t = ((ArithmeticFunction.vonMangoldt n * n : ℝ) : ℂ) *
        perronKernel (x / n) (2 + Complex.I * t) := by
    intro n hn t
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hterm : LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 + Complex.I * t) n =
        (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((2 : ℂ) + Complex.I * t)) := by
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_neg]
    dsimp [F]
    rw [hterm]
    unfold perronKernel
    rw [mul_assoc, mul_div_assoc', cpow_div_nat_mul_self hx_pos hn (2 + Complex.I * t)]
    push_cast
    ring
  have hF_int : ∀ n : ℕ, Integrable (F n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [F]
    · have hcongr : F n = fun t : ℝ => ((ArithmeticFunction.vonMangoldt n * n : ℝ) : ℂ) *
          perronKernel (x / n) (2 + Complex.I * t) := funext (hF_eq n hn)
      rw [hcongr]
      have hxn_pos : 0 < x / n := div_pos hx_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      exact (integrable_perronKernel_vert hxn_pos (by norm_num) (by norm_num)).const_mul _
  have hF_norm_le : ∀ n : ℕ, ∀ t : ℝ,
      ‖F n t‖ ≤ (‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ *
        x ^ (3 : ℝ)) * (2 ^ 2 + t ^ 2)⁻¹ := by
    intro n t
    by_cases hn : n = 0
    · subst hn
      simp [F]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hterm_norm : ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
            (2 + Complex.I * t) n‖ =
          ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ := by
        rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
          ← Complex.ofReal_natCast, norm_ofReal_cpow hn_pos, norm_ofReal_cpow hn_pos]
        simp
      have hker_norm : ‖perronKernel x ((2 : ℂ) + Complex.I * t)‖ ≤
          x ^ (3 : ℝ) * (2 ^ 2 + t ^ 2)⁻¹ := by
        simpa [show (2 : ℝ) + 1 = 3 by norm_num] using
          perronKernel_norm_le hx_pos (by norm_num : (0 : ℝ) < 2)
            (by norm_num : (2 : ℝ) ≤ |(2 : ℝ)|) (by norm_num : (2 : ℝ) ≤ |(2 : ℝ) + 1|)
      dsimp [F]
      rw [norm_mul, hterm_norm]
      calc ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ *
              ‖perronKernel x ((2 : ℂ) + Complex.I * t)‖
          ≤ ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ *
              (x ^ (3 : ℝ) * (2 ^ 2 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hker_norm (norm_nonneg _)
        _ = (‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ *
              x ^ (3 : ℝ)) * (2 ^ 2 + t ^ 2)⁻¹ := by ring
  have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    have hL2 : Summable (fun n : ℕ =>
        ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp : (1 : ℝ) < (2 : ℂ).re)).norm
    have hdom_sum : Summable (fun n : ℕ =>
        (‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ *
          x ^ (3 : ℝ)) * (Real.pi / 2)) :=
      (hL2.mul_right (x ^ (3 : ℝ))).mul_right (Real.pi / 2)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => ?_) hdom_sum
    calc ∫ t : ℝ, ‖F n t‖
        ≤ ∫ t : ℝ, (‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ *
            x ^ (3 : ℝ)) * (2 ^ 2 + t ^ 2)⁻¹ := by
          refine MeasureTheory.integral_mono (hF_int n).norm
            ((integrable_inv_sq_add (by norm_num : (0 : ℝ) < 2)).const_mul _) (hF_norm_le n)
      _ = (‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ *
            x ^ (3 : ℝ)) * (Real.pi / 2) := by
          rw [MeasureTheory.integral_const_mul, integral_inv_sq_add (by norm_num : (0 : ℝ) < 2)]
  have htsum_eq := (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  rw [hcongr_integrand]
  change (psi1 x : ℂ) = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, ∑' n : ℕ, F n t
  rw [htsum_eq, ← tsum_mul_left]
  have hterm_val : ∀ n : ℕ,
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F n t =
        if n ∈ Finset.Icc 1 ⌊x⌋₊ then ((ArithmeticFunction.vonMangoldt n * (x - n) : ℝ) : ℂ) else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [F]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hxn_pos : 0 < x / n := div_pos hx_pos hn_pos
      have hcongr : F n = fun t : ℝ => ((ArithmeticFunction.vonMangoldt n * n : ℝ) : ℂ) *
          perronKernel (x / n) (2 + Complex.I * t) := funext (hF_eq n hn)
      rw [hcongr, MeasureTheory.integral_const_mul]
      have hker_int : (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, perronKernel (x / n) (2 + Complex.I * t) =
          if 1 ≤ x / n then ((x / n - 1 : ℝ) : ℂ) else 0 := by
        have hs := smoothed_perron_kernel_integral hxn_pos
        have hcongr_k : (fun t : ℝ => ((x / n : ℝ) : ℂ) ^ ((3 : ℂ) + Complex.I * t) /
              (((2 : ℂ) + Complex.I * t) * ((3 : ℂ) + Complex.I * t))) =
            (fun t : ℝ => perronKernel (x / n) (2 + Complex.I * t)) := by
          ext t; unfold perronKernel; congr 2 <;> ring
        rw [hcongr_k] at hs
        simpa using hs
      calc (1 / (2 * Real.pi : ℂ)) *
              (((ArithmeticFunction.vonMangoldt n * n : ℝ) : ℂ) *
                ∫ t : ℝ, perronKernel (x / n) (2 + Complex.I * t))
          = ((ArithmeticFunction.vonMangoldt n * n : ℝ) : ℂ) *
              ((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, perronKernel (x / n) (2 + Complex.I * t)) := by ring
        _ = ((ArithmeticFunction.vonMangoldt n * n : ℝ) : ℂ) *
              (if 1 ≤ x / n then ((x / n - 1 : ℝ) : ℂ) else 0) := by rw [hker_int]
        _ = if n ∈ Finset.Icc 1 ⌊x⌋₊ then
              ((ArithmeticFunction.vonMangoldt n * (x - n) : ℝ) : ℂ) else 0 := by
            have hmem : n ∈ Finset.Icc 1 ⌊x⌋₊ ↔ 1 ≤ x / n := by
              have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
              rw [Finset.mem_Icc, one_le_div hn_pos, Nat.le_floor_iff hx_pos.le]
              simp [hn1]
            by_cases h1 : 1 ≤ x / n
            · have h2 : n ∈ Finset.Icc 1 ⌊x⌋₊ := hmem.mpr h1
              simp only [h1, h2, ↓reduceIte]
              push_cast
              have hn0_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
              field_simp [hn0_c]
            · have h2 : n ∉ Finset.Icc 1 ⌊x⌋₊ := fun h => h1 (hmem.mp h)
              simp only [h1, h2, ↓reduceIte, mul_zero]
  simp_rw [hterm_val]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn => by simp [hn])]
  have hsum_congr : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (if n ∈ Finset.Icc 1 ⌊x⌋₊ then ((ArithmeticFunction.vonMangoldt n * (x - n) : ℝ) : ℂ) else 0) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n * (x - n) : ℝ) : ℂ) :=
    Finset.sum_congr rfl (fun n hn => by simp [hn])
  rw [hsum_congr, psi1_eq_sum hx]
  push_cast
  rfl

end VonKoch

