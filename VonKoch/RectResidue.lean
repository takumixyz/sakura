module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open Real Complex MeasureTheory intervalIntegral Finset Filter
open scoped Topology Interval

namespace VonKoch

/-- Counterclockwise contour integral of `f` around the boundary of the rectangle `[a, b] × [c, d]`,
matching Mathlib's `CauchyIntegral` orientation. -/
noncomputable def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f (x + Complex.I * c) - f (x + Complex.I * d)) +
    Complex.I * ∫ y in c..d, f (b + Complex.I * y) - f (a + Complex.I * y)

lemma rectIntegral_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (hc : ∀ x ∈ Set.uIcc a b, f (x + Complex.I * c) = g (x + Complex.I * c))
    (hd : ∀ x ∈ Set.uIcc a b, f (x + Complex.I * d) = g (x + Complex.I * d))
    (hb : ∀ y ∈ Set.uIcc c d, f (b + Complex.I * y) = g (b + Complex.I * y))
    (ha : ∀ y ∈ Set.uIcc c d, f (a + Complex.I * y) = g (a + Complex.I * y)) :
    rectIntegral f a b c d = rectIntegral g a b c d := by
  unfold rectIntegral
  congr 1
  · refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [hc x hx, hd x hx]
  · congr 1
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [hb y hy, ha y hy]

lemma rectIntegral_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hfc : IntervalIntegrable (fun x : ℝ => f (x + Complex.I * c)) volume a b)
    (hfd : IntervalIntegrable (fun x : ℝ => f (x + Complex.I * d)) volume a b)
    (hfb : IntervalIntegrable (fun y : ℝ => f (b + Complex.I * y)) volume c d)
    (hfa : IntervalIntegrable (fun y : ℝ => f (a + Complex.I * y)) volume c d)
    (hgc : IntervalIntegrable (fun x : ℝ => g (x + Complex.I * c)) volume a b)
    (hgd : IntervalIntegrable (fun x : ℝ => g (x + Complex.I * d)) volume a b)
    (hgb : IntervalIntegrable (fun y : ℝ => g (b + Complex.I * y)) volume c d)
    (hga : IntervalIntegrable (fun y : ℝ => g (a + Complex.I * y)) volume c d) :
    rectIntegral (fun s => f s + g s) a b c d = rectIntegral f a b c d + rectIntegral g a b c d := by
  unfold rectIntegral
  have hh : (∫ x in a..b, (f (x + Complex.I * c) + g (x + Complex.I * c)) -
      (f (x + Complex.I * d) + g (x + Complex.I * d))) =
      (∫ x in a..b, f (x + Complex.I * c) - f (x + Complex.I * d)) +
      (∫ x in a..b, g (x + Complex.I * c) - g (x + Complex.I * d)) := by
    have hcongr : (fun x : ℝ => (f (x + Complex.I * c) + g (x + Complex.I * c)) -
        (f (x + Complex.I * d) + g (x + Complex.I * d))) =
        (fun x : ℝ => (f (x + Complex.I * c) - f (x + Complex.I * d)) +
          (g (x + Complex.I * c) - g (x + Complex.I * d))) := by
      ext x; ring
    rw [hcongr]
    exact intervalIntegral.integral_add (hfc.sub hfd) (hgc.sub hgd)
  have hv : (∫ y in c..d, (f (b + Complex.I * y) + g (b + Complex.I * y)) -
      (f (a + Complex.I * y) + g (a + Complex.I * y))) =
      (∫ y in c..d, f (b + Complex.I * y) - f (a + Complex.I * y)) +
      (∫ y in c..d, g (b + Complex.I * y) - g (a + Complex.I * y)) := by
    have hcongr : (fun y : ℝ => (f (b + Complex.I * y) + g (b + Complex.I * y)) -
        (f (a + Complex.I * y) + g (a + Complex.I * y))) =
        (fun y : ℝ => (f (b + Complex.I * y) - f (a + Complex.I * y)) +
          (g (b + Complex.I * y) - g (a + Complex.I * y))) := by
      ext y; ring
    rw [hcongr]
    exact intervalIntegral.integral_add (hfb.sub hfa) (hgb.sub hga)
  rw [hh, hv]
  ring

lemma rectIntegral_const_mul (w : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectIntegral (fun s => w * f s) a b c d = w * rectIntegral f a b c d := by
  unfold rectIntegral
  have h1 : (∫ x in a..b, w * f (x + Complex.I * c) - w * f (x + Complex.I * d)) =
      w * ∫ x in a..b, f (x + Complex.I * c) - f (x + Complex.I * d) := by
    have hcongr : (fun x : ℝ => w * f (x + Complex.I * c) - w * f (x + Complex.I * d)) =
        (fun x : ℝ => w * (f (x + Complex.I * c) - f (x + Complex.I * d))) := by
      ext x; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  have h2 : (∫ y in c..d, w * f (b + Complex.I * y) - w * f (a + Complex.I * y)) =
      w * ∫ y in c..d, f (b + Complex.I * y) - f (a + Complex.I * y) := by
    have hcongr : (fun y : ℝ => w * f (b + Complex.I * y) - w * f (a + Complex.I * y)) =
        (fun y : ℝ => w * (f (b + Complex.I * y) - f (a + Complex.I * y))) := by
      ext y; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [h1, h2]
  ring

private lemma intervalIntegrable_fun_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert i s his ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hcongr : (fun x : ℝ => ∑ j ∈ insert i s, f j x) = (fun x : ℝ => f i x + ∑ j ∈ s, f j x) := by
      ext x; exact Finset.sum_insert his
    rw [hcongr]
    exact h1.add h2

lemma rectIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {a b c d : ℝ}
    (hc : ∀ i ∈ s, IntervalIntegrable (fun x : ℝ => f i (x + Complex.I * c)) volume a b)
    (hd : ∀ i ∈ s, IntervalIntegrable (fun x : ℝ => f i (x + Complex.I * d)) volume a b)
    (hb : ∀ i ∈ s, IntervalIntegrable (fun y : ℝ => f i (b + Complex.I * y)) volume c d)
    (ha : ∀ i ∈ s, IntervalIntegrable (fun y : ℝ => f i (a + Complex.I * y)) volume c d) :
    rectIntegral (fun z => ∑ i ∈ s, f i z) a b c d = ∑ i ∈ s, rectIntegral (f i) a b c d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [rectIntegral]
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    have hc_i := hc i (Finset.mem_insert_self i s)
    have hd_i := hd i (Finset.mem_insert_self i s)
    have hb_i := hb i (Finset.mem_insert_self i s)
    have ha_i := ha i (Finset.mem_insert_self i s)
    have hc_s : ∀ j ∈ s, IntervalIntegrable (fun x : ℝ => f j (x + Complex.I * c)) volume a b :=
      fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hd_s : ∀ j ∈ s, IntervalIntegrable (fun x : ℝ => f j (x + Complex.I * d)) volume a b :=
      fun j hj => hd j (Finset.mem_insert_of_mem hj)
    have hb_s : ∀ j ∈ s, IntervalIntegrable (fun y : ℝ => f j (b + Complex.I * y)) volume c d :=
      fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have ha_s : ∀ j ∈ s, IntervalIntegrable (fun y : ℝ => f j (a + Complex.I * y)) volume c d :=
      fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hsum_c := intervalIntegrable_fun_sum s (fun j x => f j (x + Complex.I * c)) hc_s
    have hsum_d := intervalIntegrable_fun_sum s (fun j x => f j (x + Complex.I * d)) hd_s
    have hsum_b := intervalIntegrable_fun_sum s (fun j y => f j (b + Complex.I * y)) hb_s
    have hsum_a := intervalIntegrable_fun_sum s (fun j y => f j (a + Complex.I * y)) ha_s
    have hcongr : (fun z : ℂ => ∑ j ∈ insert i s, f j z) =
        (fun z : ℂ => f i z + ∑ j ∈ s, f j z) := by
      ext z; exact Finset.sum_insert his
    rw [hcongr, rectIntegral_add hc_i hd_i hb_i ha_i hsum_c hsum_d hsum_b hsum_a,
      ih hc_s hd_s hb_s ha_s]

private lemma rect_boundary_mem_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∀ x ∈ Set.uIcc a b, (x : ℂ) + Complex.I * c ∈ Set.Icc a b ×ℂ Set.Icc c d) ∧
    (∀ x ∈ Set.uIcc a b, (x : ℂ) + Complex.I * d ∈ Set.Icc a b ×ℂ Set.Icc c d) ∧
    (∀ y ∈ Set.uIcc c d, (b : ℂ) + Complex.I * y ∈ Set.Icc a b ×ℂ Set.Icc c d) ∧
    (∀ y ∈ Set.uIcc c d, (a : ℂ) + Complex.I * y ∈ Set.Icc a b ×ℂ Set.Icc c d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith [hx.1, hx.2]
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith [hx.1, hx.2]
  · intro y hy
    rw [Set.uIcc_of_le hcd] at hy
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith [hy.1, hy.2]
  · intro y hy
    rw [Set.uIcc_of_le hcd] at hy
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith [hy.1, hy.2]

private lemma rect_boundary_not_mem_Ioo {a b c d : ℝ} {p : ℂ}
    (hp : p ∈ Set.Ioo a b ×ℂ Set.Ioo c d) :
    (∀ x : ℝ, (x : ℂ) + Complex.I * c ≠ p) ∧
    (∀ x : ℝ, (x : ℂ) + Complex.I * d ≠ p) ∧
    (∀ y : ℝ, (b : ℂ) + Complex.I * y ≠ p) ∧
    (∀ y : ℝ, (a : ℂ) + Complex.I * y ≠ p) := by
  have hp_re : a < p.re ∧ p.re < b := hp.1
  have hp_im : c < p.im ∧ p.im < d := hp.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x h
    have := congrArg Complex.im h
    simp at this
    linarith
  · intro x h
    have := congrArg Complex.im h
    simp at this
    linarith
  · intro y h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro y h
    have := congrArg Complex.re h
    simp at this
    linarith

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : DifferentiableOn ℂ f (Set.Icc a b ×ℂ Set.Icc c d)) :
    rectIntegral f a b c d = 0 := by
  let z : ℂ := (a : ℂ) + c * Complex.I
  let w : ℂ := (b : ℂ) + d * Complex.I
  have hzw_re : [[z.re, w.re]] = Set.Icc a b := by
    simp only [z, w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    exact Set.uIcc_of_le hab
  have hzw_im : [[z.im, w.im]] = Set.Icc c d := by
    simp only [z, w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add, mul_one]
    exact Set.uIcc_of_le hcd
  have hbox : [[z.re, w.re]] ×ℂ [[z.im, w.im]] = Set.Icc a b ×ℂ Set.Icc c d := by
    ext s
    simp only [Complex.mem_reProdIm, hzw_re, hzw_im]
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w (hbox ▸ hf)
  have hzre : z.re = a := by simp [z]
  have hzim : z.im = c := by simp [z]
  have hwre : w.re = b := by simp [w]
  have hwim : w.im = d := by simp [w]
  rw [hzre, hzim, hwre, hwim] at hzero
  have hc_cont := hf.continuousOn
  have hmem := rect_boundary_mem_Icc hab hcd
  have hint_c : IntervalIntegrable (fun x : ℝ => f (x + c * Complex.I)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hc_cont.comp (by fun_prop) (fun x hx => ?_)
    simpa [mul_comm] using hmem.1 x hx
  have hint_d : IntervalIntegrable (fun x : ℝ => f (x + d * Complex.I)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hc_cont.comp (by fun_prop) (fun x hx => ?_)
    simpa [mul_comm] using hmem.2.1 x hx
  have hint_b : IntervalIntegrable (fun y : ℝ => f (b + y * Complex.I)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hc_cont.comp (by fun_prop) (fun y hy => ?_)
    simpa [mul_comm] using hmem.2.2.1 y hy
  have hint_a : IntervalIntegrable (fun y : ℝ => f (a + y * Complex.I)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hc_cont.comp (by fun_prop) (fun y hy => ?_)
    simpa [mul_comm] using hmem.2.2.2 y hy
  unfold rectIntegral
  have h1 : (∫ x in a..b, f (x + Complex.I * c) - f (x + Complex.I * d)) =
      (∫ x in a..b, f (x + c * Complex.I)) - ∫ x in a..b, f (x + d * Complex.I) := by
    simp_rw [mul_comm Complex.I (c : ℂ), mul_comm Complex.I (d : ℂ)]
    exact intervalIntegral.integral_sub hint_c hint_d
  have h2 : Complex.I * (∫ y in c..d, f (b + Complex.I * y) - f (a + Complex.I * y)) =
      Complex.I • (∫ y in c..d, f (b + y * Complex.I)) -
        Complex.I • ∫ y in c..d, f (a + y * Complex.I) := by
    have hcongr : (fun y : ℝ => f (b + Complex.I * y) - f (a + Complex.I * y)) =
        (fun y : ℝ => f (b + y * Complex.I) - f (a + y * Complex.I)) := by
      ext y; simp [mul_comm Complex.I (y : ℂ)]
    rw [hcongr, intervalIntegral.integral_sub hint_b hint_a, smul_eq_mul, smul_eq_mul, mul_sub]
  rw [h1, h2]
  simpa [add_sub_assoc] using hzero

private lemma hasDerivAt_horiz_inv_sub (p : ℂ) {y₀ : ℝ} (hy₀ : y₀ ≠ p.im) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        (((1 / 2 : ℝ) * Real.log ((t - p.re) ^ 2 + (y₀ - p.im) ^ 2) : ℝ) : ℂ) -
          Complex.I * (Real.arctan ((t - p.re) / (y₀ - p.im)) : ℂ))
      (((x : ℂ) + Complex.I * y₀ - p)⁻¹) x := by
  set v : ℝ := y₀ - p.im
  have hv : v ≠ 0 := sub_ne_zero.mpr hy₀
  set u : ℝ := x - p.re
  have huv_pos : 0 < u ^ 2 + v ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_iff.mpr hv)
  have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := ne_of_gt huv_pos
  have hd_u : HasDerivAt (fun t : ℝ => t - p.re) 1 x := (hasDerivAt_id x).sub_const p.re
  have hd_sq : HasDerivAt (fun t : ℝ => (t - p.re) ^ 2 + v ^ 2) (2 * u) x := by
    have h1 := hd_u.pow 2
    simpa [u, pow_one, mul_one] using h1.add_const (v ^ 2)
  have hd_log : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log ((t - p.re) ^ 2 + v ^ 2))
      (u / (u ^ 2 + v ^ 2)) x := by
    have h1 := (hd_sq.log huv_ne).const_mul (1 / 2 : ℝ)
    refine h1.congr_deriv ?_
    change (1 / 2 : ℝ) * (2 * u / (u ^ 2 + v ^ 2)) = u / (u ^ 2 + v ^ 2)
    field_simp [huv_ne]
  have hd_div : HasDerivAt (fun t : ℝ => (t - p.re) / v) (1 / v) x := hd_u.div_const v
  have hd_atan : HasDerivAt (fun t : ℝ => Real.arctan ((t - p.re) / v))
      (v / (u ^ 2 + v ^ 2)) x := by
    have h1 := (Real.hasDerivAt_arctan (u / v)).comp x hd_div
    refine h1.congr_deriv ?_
    field_simp [hv, huv_ne]
    ring
  have hd_log_c : HasDerivAt
      (fun t : ℝ => (((1 / 2 : ℝ) * Real.log ((t - p.re) ^ 2 + v ^ 2) : ℝ) : ℂ))
      ((u / (u ^ 2 + v ^ 2) : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd_log
  have hd_atan_c : HasDerivAt
      (fun t : ℝ => Complex.I * (Real.arctan ((t - p.re) / v) : ℂ))
      (Complex.I * ((v / (u ^ 2 + v ^ 2) : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd_atan).const_mul Complex.I
  refine (hd_log_c.sub hd_atan_c).congr_deriv ?_
  have hz : (x : ℂ) + Complex.I * y₀ - p = (u : ℂ) + Complex.I * (v : ℂ) := by
    apply Complex.ext <;> simp [u, v]
  rw [hz, eq_comm]
  apply inv_eq_of_mul_eq_one_left
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re]
    field_simp [huv_ne]
    ring
  · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_im]
    field_simp [huv_ne]
    ring

private lemma hasDerivAt_vert_inv_sub (p : ℂ) {x₀ : ℝ} (hx₀ : x₀ ≠ p.re) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        (((1 / 2 : ℝ) * Real.log ((x₀ - p.re) ^ 2 + (t - p.im) ^ 2) : ℝ) : ℂ) +
          Complex.I * (Real.arctan ((t - p.im) / (x₀ - p.re)) : ℂ))
      (Complex.I * ((x₀ : ℂ) + Complex.I * y - p)⁻¹) y := by
  set u : ℝ := x₀ - p.re
  have hu : u ≠ 0 := sub_ne_zero.mpr hx₀
  set v : ℝ := y - p.im
  have huv_pos : 0 < u ^ 2 + v ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hu) (sq_nonneg v)
  have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := ne_of_gt huv_pos
  have hd_v : HasDerivAt (fun t : ℝ => t - p.im) 1 y := (hasDerivAt_id y).sub_const p.im
  have hd_sq : HasDerivAt (fun t : ℝ => u ^ 2 + (t - p.im) ^ 2) (2 * v) y := by
    have h1 := hd_v.pow 2
    simpa [v, pow_one, mul_one] using h1.const_add (u ^ 2)
  have hd_log : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (u ^ 2 + (t - p.im) ^ 2))
      (v / (u ^ 2 + v ^ 2)) y := by
    have h1 := (hd_sq.log huv_ne).const_mul (1 / 2 : ℝ)
    refine h1.congr_deriv ?_
    change (1 / 2 : ℝ) * (2 * v / (u ^ 2 + v ^ 2)) = v / (u ^ 2 + v ^ 2)
    field_simp [huv_ne]
  have hd_div : HasDerivAt (fun t : ℝ => (t - p.im) / u) (1 / u) y := hd_v.div_const u
  have hd_atan : HasDerivAt (fun t : ℝ => Real.arctan ((t - p.im) / u))
      (u / (u ^ 2 + v ^ 2)) y := by
    have h1 := (Real.hasDerivAt_arctan (v / u)).comp y hd_div
    refine h1.congr_deriv ?_
    field_simp [hu, huv_ne]
  have hd_log_c : HasDerivAt
      (fun t : ℝ => (((1 / 2 : ℝ) * Real.log (u ^ 2 + (t - p.im) ^ 2) : ℝ) : ℂ))
      ((v / (u ^ 2 + v ^ 2) : ℝ) : ℂ) y :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd_log
  have hd_atan_c : HasDerivAt
      (fun t : ℝ => Complex.I * (Real.arctan ((t - p.im) / u) : ℂ))
      (Complex.I * ((u / (u ^ 2 + v ^ 2) : ℝ) : ℂ)) y :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd_atan).const_mul Complex.I
  refine (hd_log_c.add hd_atan_c).congr_deriv ?_
  have hz : (x₀ : ℂ) + Complex.I * y - p = (u : ℂ) + Complex.I * (v : ℂ) := by
    apply Complex.ext <;> simp [u, v]
  rw [hz]
  have hden : (u : ℂ) + Complex.I * (v : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hu] at this
  rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hden]
  symm
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [huv_ne]
    ring
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [huv_ne]
    ring

lemma rectIntegral_inv_sub {a b c d : ℝ} {p : ℂ}
    (hp : p ∈ Set.Ioo a b ×ℂ Set.Ioo c d) :
    rectIntegral (fun s => (s - p)⁻¹) a b c d = 2 * Real.pi * Complex.I := by
  have ha : a < p.re := hp.1.1
  have hb : p.re < b := hp.1.2
  have hc : c < p.im := hp.2.1
  have hd : p.im < d := hp.2.2
  have hne_c : c ≠ p.im := ne_of_lt hc
  have hne_d : d ≠ p.im := ne_of_gt hd
  have hne_a : a ≠ p.re := ne_of_lt ha
  have hne_b : b ≠ p.re := ne_of_gt hb
  have hcont_h : ∀ y₀ : ℝ, y₀ ≠ p.im →
      Continuous (fun x : ℝ => ((x : ℂ) + Complex.I * y₀ - p)⁻¹) := fun y₀ hy₀ => by
    refine Continuous.inv₀ (by fun_prop) ?_
    intro x h
    have := congrArg Complex.im h
    simp at this
    exact hy₀ (sub_eq_zero.mp this)
  have hcont_v : ∀ x₀ : ℝ, x₀ ≠ p.re →
      Continuous (fun y : ℝ => ((x₀ : ℂ) + Complex.I * y - p)⁻¹) := fun x₀ hx₀ => by
    refine Continuous.inv₀ (by fun_prop) ?_
    intro y h
    have := congrArg Complex.re h
    simp at this
    exact hx₀ (sub_eq_zero.mp this)
  have hint_c : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + Complex.I * c - p)⁻¹) volume a b :=
    (hcont_h c hne_c).intervalIntegrable a b
  have hint_d : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + Complex.I * d - p)⁻¹) volume a b :=
    (hcont_h d hne_d).intervalIntegrable a b
  have hint_b : IntervalIntegrable (fun y : ℝ => ((b : ℂ) + Complex.I * y - p)⁻¹) volume c d :=
    (hcont_v b hne_b).intervalIntegrable c d
  have hint_a : IntervalIntegrable (fun y : ℝ => ((a : ℂ) + Complex.I * y - p)⁻¹) volume c d :=
    (hcont_v a hne_a).intervalIntegrable c d
  have hc_val := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_horiz_inv_sub p hne_c x) hint_c
  have hd_val := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_horiz_inv_sub p hne_d x) hint_d
  have hb_val := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hasDerivAt_vert_inv_sub p hne_b y) (hint_b.const_mul Complex.I)
  have ha_val := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hasDerivAt_vert_inv_sub p hne_a y) (hint_a.const_mul Complex.I)
  unfold rectIntegral
  rw [intervalIntegral.integral_sub hint_c hint_d, intervalIntegral.integral_sub hint_b hint_a,
    mul_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    hc_val, hd_val, hb_val, ha_val]
  set α₁ : ℝ := b - p.re
  set α₀ : ℝ := p.re - a
  set β₁ : ℝ := d - p.im
  set β₀ : ℝ := p.im - c
  have hα₁ : 0 < α₁ := sub_pos.mpr hb
  have hα₀ : 0 < α₀ := sub_pos.mpr ha
  have hβ₁ : 0 < β₁ := sub_pos.mpr hd
  have hβ₀ : 0 < β₀ := sub_pos.mpr hc
  have h1 : Real.arctan ((b - p.re) / (c - p.im)) = -Real.arctan (α₁ / β₀) := by
    rw [show b - p.re = α₁ from rfl, show c - p.im = -β₀ by dsimp [β₀]; ring,
      div_neg, Real.arctan_neg]
  have h2 : Real.arctan ((a - p.re) / (c - p.im)) = Real.arctan (α₀ / β₀) := by
    rw [show a - p.re = -α₀ by dsimp [α₀]; ring, show c - p.im = -β₀ by dsimp [β₀]; ring,
      neg_div_neg_eq]
  have h3 : Real.arctan ((b - p.re) / (d - p.im)) = Real.arctan (α₁ / β₁) := rfl
  have h4 : Real.arctan ((a - p.re) / (d - p.im)) = -Real.arctan (α₀ / β₁) := by
    rw [show a - p.re = -α₀ by dsimp [α₀]; ring, show d - p.im = β₁ from rfl,
      neg_div, Real.arctan_neg]
  have h5 : Real.arctan ((d - p.im) / (b - p.re)) = Real.arctan (β₁ / α₁) := rfl
  have h6 : Real.arctan ((c - p.im) / (b - p.re)) = -Real.arctan (β₀ / α₁) := by
    rw [show c - p.im = -β₀ by dsimp [β₀]; ring, show b - p.re = α₁ from rfl,
      neg_div, Real.arctan_neg]
  have h7 : Real.arctan ((d - p.im) / (a - p.re)) = -Real.arctan (β₁ / α₀) := by
    rw [show d - p.im = β₁ from rfl, show a - p.re = -α₀ by dsimp [α₀]; ring,
      div_neg, Real.arctan_neg]
  have h8 : Real.arctan ((c - p.im) / (a - p.re)) = Real.arctan (β₀ / α₀) := by
    rw [show c - p.im = -β₀ by dsimp [β₀]; ring, show a - p.re = -α₀ by dsimp [α₀]; ring,
      neg_div_neg_eq]
  have hp1 : Real.arctan (α₁ / β₀) + Real.arctan (β₀ / α₁) = Real.pi / 2 := by
    rw [show β₀ / α₁ = (α₁ / β₀)⁻¹ by rw [inv_div],
      Real.arctan_inv_of_pos (div_pos hα₁ hβ₀)]
    ring
  have hp2 : Real.arctan (α₀ / β₀) + Real.arctan (β₀ / α₀) = Real.pi / 2 := by
    rw [show β₀ / α₀ = (α₀ / β₀)⁻¹ by rw [inv_div],
      Real.arctan_inv_of_pos (div_pos hα₀ hβ₀)]
    ring
  have hp3 : Real.arctan (α₁ / β₁) + Real.arctan (β₁ / α₁) = Real.pi / 2 := by
    rw [show β₁ / α₁ = (α₁ / β₁)⁻¹ by rw [inv_div],
      Real.arctan_inv_of_pos (div_pos hα₁ hβ₁)]
    ring
  have hp4 : Real.arctan (α₀ / β₁) + Real.arctan (β₁ / α₀) = Real.pi / 2 := by
    rw [show β₁ / α₀ = (α₀ / β₁)⁻¹ by rw [inv_div],
      Real.arctan_inv_of_pos (div_pos hα₀ hβ₁)]
    ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  have hsum : Complex.I * ((Real.arctan (α₁ / β₀) + Real.arctan (β₀ / α₁) : ℝ) : ℂ) +
      Complex.I * ((Real.arctan (α₀ / β₀) + Real.arctan (β₀ / α₀) : ℝ) : ℂ) +
      Complex.I * ((Real.arctan (α₁ / β₁) + Real.arctan (β₁ / α₁) : ℝ) : ℂ) +
      Complex.I * ((Real.arctan (α₀ / β₁) + Real.arctan (β₁ / α₀) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I := by
    rw [hp1, hp2, hp3, hp4]
    push_cast
    ring
  rw [← hsum]
  push_cast
  ring

theorem one_div_two_pi_I_mul_rectIntegral_inv_sub {a b c d : ℝ} {p : ℂ}
    (hp : p ∈ Set.Ioo a b ×ℂ Set.Ioo c d) :
    (1 / (2 * Real.pi * Complex.I)) * rectIntegral (fun s => (s - p)⁻¹) a b c d = 1 := by
  rw [rectIntegral_inv_sub hp]
  have hne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [hne]

/-- Helper for verifying the simple-pole limit condition when `G s = f s / (s - p)` away from `p`. -/
lemma tendsto_sub_div_of_hasDerivAt {f G : ℂ → ℂ} {p f' : ℂ}
    (hf : HasDerivAt f f' p)
    (hG : ∀ᶠ s in 𝓝[≠] p, G s = f s / (s - p)) :
    Tendsto (fun s => G s - f p / (s - p)) (𝓝[≠] p) (𝓝 f') := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf
  refine hslope.congr' ?_
  filter_upwards [hG, self_mem_nhdsWithin] with s hs hsp
  have hne : s - p ≠ 0 := sub_ne_zero.mpr hsp
  rw [hs, slope_def_field]
  ring

/-- **Simple-Pole Rectangle Residue Theorem**.
If `G` is complex differentiable on `U \ P` for an open set `U ⊇ [a, b] × [c, d]` and a finite set
`P ⊆ (a, b) × (c, d)` of simple poles with residues `res p`, then
`rectIntegral G a b c d = (2 * π * I) * ∑ p ∈ P, res p`. -/
theorem rectIntegral_eq_two_pi_I_mul_sum_res
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {U : Set ℂ} (hU : IsOpen U) (hrect : Set.Icc a b ×ℂ Set.Icc c d ⊆ U)
    (P : Finset ℂ) (hP : ∀ p ∈ P, p ∈ Set.Ioo a b ×ℂ Set.Ioo c d)
    (G res : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G (U \ (P : Set ℂ)))
    (hres : ∀ p ∈ P, ∃ L : ℂ, Tendsto (fun s => G s - res p / (s - p)) (𝓝[≠] p) (𝓝 L)) :
    rectIntegral G a b c d = (2 * Real.pi * Complex.I) * ∑ p ∈ P, res p := by
  let H : ℂ → ℂ := fun s => G s - ∑ p ∈ P, res p / (s - p)
  let H_ext : ℂ → ℂ := fun s => if s ∈ P then limUnder (𝓝[≠] s) H else H s
  have hH_diff_away : ∀ s ∈ U, s ∉ P → DifferentiableAt ℂ H s := by
    intro s hsU hsP
    have hU_minus : IsOpen (U \ (P : Set ℂ)) := hU.sdiff P.finite_toSet.isClosed
    have hGs : DifferentiableAt ℂ G s := hG.differentiableAt (hU_minus.mem_nhds ⟨hsU, hsP⟩)
    have hsum : DifferentiableAt ℂ (fun z => ∑ p ∈ P, res p / (z - p)) s := by
      refine DifferentiableAt.fun_sum (fun p hp => ?_)
      have hsp : s - p ≠ 0 := sub_ne_zero.mpr (fun h => hsP (h ▸ hp))
      exact (differentiableAt_const (res p)).div (differentiableAt_id.sub_const p) hsp
    exact hGs.sub hsum
  have hH_ext_diff : ∀ s ∈ U, DifferentiableAt ℂ H_ext s := by
    intro s hsU
    by_cases hsP : s ∈ P
    · obtain ⟨L, hL⟩ := hres s hsP
      have h_other_cont : ContinuousAt (fun z => ∑ q ∈ P.erase s, res q / (z - q)) s := by
        have hsum_cont : ∀ (S : Finset ℂ),
            (∀ q ∈ S, ContinuousAt (fun z => res q / (z - q)) s) →
            ContinuousAt (fun z => ∑ q ∈ S, res q / (z - q)) s := by
          intro S hS
          induction S using Finset.induction_on with
          | empty => simpa using continuousAt_const
          | insert q S hq ih =>
            have hq_cont := hS q (Finset.mem_insert_self q S)
            have hS_cont := ih (fun r hr => hS r (Finset.mem_insert_of_mem hr))
            have hcongr : (fun z => ∑ r ∈ insert q S, res r / (z - r)) =
                (fun z => res q / (z - q) + ∑ r ∈ S, res r / (z - r)) := by
              ext z; exact Finset.sum_insert hq
            rw [hcongr]
            exact hq_cont.add hS_cont
        refine hsum_cont (P.erase s) (fun q hq => ?_)
        have hsq : s - q ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm
        exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) hsq
      have h_other : Tendsto (fun z => ∑ q ∈ P.erase s, res q / (z - q))
          (𝓝[≠] s) (𝓝 (∑ q ∈ P.erase s, res q / (s - q))) :=
        h_other_cont.tendsto.mono_left nhdsWithin_le_nhds
      let L_H : ℂ := L - ∑ q ∈ P.erase s, res q / (s - q)
      have hH_tendsto : Tendsto H (𝓝[≠] s) (𝓝 L_H) := by
        have hcongr : H = (fun z => (G z - res s / (z - s)) - ∑ q ∈ P.erase s, res q / (z - q)) := by
          ext z
          dsimp [H]
          rw [← Finset.add_sum_erase P (fun q => res q / (z - q)) hsP]
          ring
        rw [hcongr]
        exact hL.sub h_other
      have h_near : ∀ᶠ z in 𝓝[≠] s, ‖H z - L_H‖ < 1 :=
        (Metric.tendsto_nhds.mp hH_tendsto 1 one_pos).mono fun z hz => by simpa [dist_eq_norm] using hz
      rw [eventually_nhdsWithin_iff] at h_near
      have hV_open : IsOpen (U \ ((P.erase s : Finset ℂ) : Set ℂ)) :=
        hU.sdiff (P.erase s).finite_toSet.isClosed
      have hsV : s ∈ U \ ((P.erase s : Finset ℂ) : Set ℂ) := ⟨hsU, Finset.notMem_erase s P⟩
      have h_int_nhds : (U \ ((P.erase s : Finset ℂ) : Set ℂ)) ∩ {z | z ≠ s → ‖H z - L_H‖ < 1} ∈ 𝓝 s :=
        Filter.inter_mem (hV_open.mem_nhds hsV) h_near
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp h_int_nhds
      have hH_diff_ball : DifferentiableOn ℂ H (Metric.ball s r \ {s}) := by
        intro z hz
        have hz_mem := hr_sub hz.1
        have hzU : z ∈ U := hz_mem.1.1
        have hz_not_erase : z ∉ P.erase s := hz_mem.1.2
        have hz_ne : z ≠ s := hz.2
        have hzP : z ∉ P := fun h => hz_not_erase (Finset.mem_erase.mpr ⟨hz_ne, h⟩)
        exact (hH_diff_away z hzU hzP).differentiableWithinAt
      have hH_bdd : BddAbove (norm ∘ H '' (Metric.ball s r \ {s})) := by
        refine ⟨‖L_H‖ + 1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hz_lt : ‖H z - L_H‖ < 1 := (hr_sub hz.1).2 hz.2
        calc ‖H z‖ = ‖(H z - L_H) + L_H‖ := by rw [sub_add_cancel]
          _ ≤ ‖H z - L_H‖ + ‖L_H‖ := norm_add_le _ _
          _ ≤ 1 + ‖L_H‖ := by linarith
          _ = ‖L_H‖ + 1 := by ring
      have h_upd_diff : DifferentiableOn ℂ (Function.update H s (limUnder (𝓝[≠] s) H)) (Metric.ball s r) :=
        Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds s hr_pos)
          hH_diff_ball hH_bdd
      have h_eq_ball : Set.EqOn H_ext (Function.update H s (limUnder (𝓝[≠] s) H)) (Metric.ball s r) := by
        intro z hz
        by_cases hzs : z = s
        · subst hzs
          simp [H_ext, hsP]
        · have hz_not_erase : z ∉ P.erase s := (hr_sub hz).1.2
          have hzP : z ∉ P := fun h => hz_not_erase (Finset.mem_erase.mpr ⟨hzs, h⟩)
          simp [H_ext, hzP, hzs]
      have h_ext_ball : DifferentiableOn ℂ H_ext (Metric.ball s r) := h_upd_diff.congr h_eq_ball
      exact h_ext_ball.differentiableAt (Metric.ball_mem_nhds s hr_pos)
    · have hU_minus : IsOpen (U \ (P : Set ℂ)) := hU.sdiff P.finite_toSet.isClosed
      have h_ev : H_ext =ᶠ[𝓝 s] H := by
        filter_upwards [hU_minus.mem_nhds ⟨hsU, hsP⟩] with z hz
        have hzP : z ∉ P := hz.2
        simp [H_ext, hzP]
      exact (hH_diff_away s hsU hsP).congr_of_eventuallyEq h_ev
  have hH_ext_rect : rectIntegral H_ext a b c d = 0 :=
    rectIntegral_eq_zero_of_differentiableOn hab.le hcd.le
      (fun s hs => (hH_ext_diff s (hrect hs)).differentiableWithinAt)
  have h_not_in_P :
      (∀ x : ℝ, (x : ℂ) + Complex.I * c ∉ P) ∧
      (∀ x : ℝ, (x : ℂ) + Complex.I * d ∉ P) ∧
      (∀ y : ℝ, (b : ℂ) + Complex.I * y ∉ P) ∧
      (∀ y : ℝ, (a : ℂ) + Complex.I * y ∉ P) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx; exact (rect_boundary_not_mem_Ioo (hP _ hx)).1 x rfl
    · intro x hx; exact (rect_boundary_not_mem_Ioo (hP _ hx)).2.1 x rfl
    · intro y hy; exact (rect_boundary_not_mem_Ioo (hP _ hy)).2.2.1 y rfl
    · intro y hy; exact (rect_boundary_not_mem_Ioo (hP _ hy)).2.2.2 y rfl
  have hH_rect_zero : rectIntegral H a b c d = 0 := by
    rw [← hH_ext_rect]
    refine rectIntegral_congr ?_ ?_ ?_ ?_
    · intro x _; simp [H_ext, h_not_in_P.1 x]
    · intro x _; simp [H_ext, h_not_in_P.2.1 x]
    · intro y _; simp [H_ext, h_not_in_P.2.2.1 y]
    · intro y _; simp [H_ext, h_not_in_P.2.2.2 y]
  have hint_pole_c : ∀ p ∈ P, IntervalIntegrable (fun x : ℝ => res p / ((x : ℂ) + Complex.I * c - p)) volume a b := by
    intro p hp
    refine Continuous.intervalIntegrable ?_ a b
    exact continuous_const.div (by fun_prop)
      (fun x => sub_ne_zero.mpr ((rect_boundary_not_mem_Ioo (hP p hp)).1 x))
  have hint_pole_d : ∀ p ∈ P, IntervalIntegrable (fun x : ℝ => res p / ((x : ℂ) + Complex.I * d - p)) volume a b := by
    intro p hp
    refine Continuous.intervalIntegrable ?_ a b
    exact continuous_const.div (by fun_prop)
      (fun x => sub_ne_zero.mpr ((rect_boundary_not_mem_Ioo (hP p hp)).2.1 x))
  have hint_pole_b : ∀ p ∈ P, IntervalIntegrable (fun y : ℝ => res p / ((b : ℂ) + Complex.I * y - p)) volume c d := by
    intro p hp
    refine Continuous.intervalIntegrable ?_ c d
    exact continuous_const.div (by fun_prop)
      (fun y => sub_ne_zero.mpr ((rect_boundary_not_mem_Ioo (hP p hp)).2.2.1 y))
  have hint_pole_a : ∀ p ∈ P, IntervalIntegrable (fun y : ℝ => res p / ((a : ℂ) + Complex.I * y - p)) volume c d := by
    intro p hp
    refine Continuous.intervalIntegrable ?_ c d
    exact continuous_const.div (by fun_prop)
      (fun y => sub_ne_zero.mpr ((rect_boundary_not_mem_Ioo (hP p hp)).2.2.2 y))
  have hH_cont : ContinuousOn H (Set.Icc a b ×ℂ Set.Icc c d \ (P : Set ℂ)) := by
    intro s hs
    exact (hH_diff_away s (hrect hs.1) hs.2).continuousAt.continuousWithinAt
  have hmem := rect_boundary_mem_Icc hab.le hcd.le
  have hint_H_c : IntervalIntegrable (fun x : ℝ => H (x + Complex.I * c)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hH_cont.comp (by fun_prop) (fun x hx => ⟨hmem.1 x hx, h_not_in_P.1 x⟩)
  have hint_H_d : IntervalIntegrable (fun x : ℝ => H (x + Complex.I * d)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hH_cont.comp (by fun_prop) (fun x hx => ⟨hmem.2.1 x hx, h_not_in_P.2.1 x⟩)
  have hint_H_b : IntervalIntegrable (fun y : ℝ => H (b + Complex.I * y)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hH_cont.comp (by fun_prop) (fun y hy => ⟨hmem.2.2.1 y hy, h_not_in_P.2.2.1 y⟩)
  have hint_H_a : IntervalIntegrable (fun y : ℝ => H (a + Complex.I * y)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hH_cont.comp (by fun_prop) (fun y hy => ⟨hmem.2.2.2 y hy, h_not_in_P.2.2.2 y⟩)
  have hG_eq : G = (fun s => H s + ∑ p ∈ P, res p / (s - p)) := by
    ext s; dsimp [H]; ring
  rw [hG_eq, rectIntegral_add hint_H_c hint_H_d hint_H_b hint_H_a
      (intervalIntegrable_fun_sum P _ hint_pole_c)
      (intervalIntegrable_fun_sum P _ hint_pole_d)
      (intervalIntegrable_fun_sum P _ hint_pole_b)
      (intervalIntegrable_fun_sum P _ hint_pole_a),
    hH_rect_zero, zero_add,
    rectIntegral_finset_sum P (fun p s => res p / (s - p)) hint_pole_c hint_pole_d hint_pole_b hint_pole_a]
  have h_each : ∑ p ∈ P, rectIntegral (fun s => res p / (s - p)) a b c d =
      ∑ p ∈ P, res p * (2 * Real.pi * Complex.I) := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hdiv : (fun s : ℂ => res p / (s - p)) = (fun s : ℂ => res p * (s - p)⁻¹) := by
      ext s; rw [div_eq_mul_inv]
    rw [hdiv, rectIntegral_const_mul, rectIntegral_inv_sub (hP p hp)]
  rw [h_each, ← Finset.sum_mul, mul_comm]

end VonKoch

