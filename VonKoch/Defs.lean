module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

open Real MeasureTheory intervalIntegral Finset
open scoped Topology

namespace VonKoch

/-- Real-valued prime counting function `π(x)` for `x : ℝ`. -/
noncomputable def piReal (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- Logarithmic integral `Li(x) = ∫ t in 2..x, (log t)⁻¹`. -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

/-- Helge von Koch's inequality: `∃ C > 0, ∀ x ≥ 2, |π(x) - Li(x)| ≤ C * √x * log x`. -/
def KochBound : Prop :=
  ∃ C > 0, ∀ x : ℝ, 2 ≤ x → |piReal x - Li x| ≤ C * Real.sqrt x * Real.log x

/-- Chebyshev θ error bound: `∃ K > 0, ∀ x ≥ 2, |θ(x) - x| ≤ K * √x * (log x)^2`. -/
def ThetaBound : Prop :=
  ∃ K > 0, ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2

/-- Chebyshev ψ error bound: `∃ M > 0, ∀ x ≥ 2, |ψ(x) - x| ≤ M * √x * (log x)^2`. -/
def PsiBound : Prop :=
  ∃ M > 0, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ M * Real.sqrt x * (Real.log x) ^ 2

/-- Expresses `π(x)` as a finite sum of prime indicators over `Icc 2 ⌊x⌋₊`. -/
lemma piReal_eq_sum_Icc (x : ℝ) :
    piReal x = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, if n.Prime then (1 : ℝ) else 0 := by
  rw [piReal, ← Nat.primesLE_card_eq_primeCounting, Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => by simp)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  exact ⟨fun ⟨hn, hp⟩ => ⟨⟨hp.two_le, hn⟩, hp⟩, fun ⟨⟨_, hn⟩, hp⟩ => ⟨hn, hp⟩⟩

/-- Expresses `θ(x)` as a finite sum of `log n` over primes in `Icc 2 ⌊x⌋₊`. -/
lemma theta_eq_sum_Icc_prime (x : ℝ) :
    Chebyshev.theta x = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, if n.Prime then Real.log (n : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => by simp)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  exact ⟨fun ⟨hn, hp⟩ => ⟨⟨hp.two_le, hn⟩, hp⟩, fun ⟨⟨_, hn⟩, hp⟩ => ⟨hn, hp⟩⟩

/-- Base value `Li(2) = 0`. -/
@[simp]
lemma Li_two : Li 2 = 0 := by
  simp [Li]

/-- Base value `π(2) = 1`. -/
@[simp]
lemma piReal_two : piReal 2 = 1 := by
  rw [piReal_eq_sum_Icc]
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hfl, Finset.Icc_self, Finset.sum_singleton]
  simp [Nat.prime_two]

/-- Evaluates Koch's inequality at `x = 2` to obtain `1 ≤ C * √2 * log 2`. -/
lemma kochBound_const_lower_bound {C : ℝ}
    (hC : ∀ x : ℝ, 2 ≤ x → |piReal x - Li x| ≤ C * Real.sqrt x * Real.log x) :
    1 ≤ C * Real.sqrt 2 * Real.log 2 := by
  simpa [piReal_two, Li_two] using hC 2 le_rfl

/-- Continuity of `t ↦ (log t)⁻¹` on `Set.uIcc a b` when `1 < a ≤ b`. -/
lemma continuousOn_inv_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  refine ContinuousOn.inv₀ (Real.continuousOn_log.mono ?_) ?_
  · intro t ht
    exact ne_of_gt (lt_trans zero_lt_one (lt_of_lt_of_le ha ht.1))
  · intro t ht
    exact ne_of_gt (Real.log_pos (lt_of_lt_of_le ha ht.1))

/-- Derivative `Li'(t) = (log t)⁻¹` for `1 < t`. -/
lemma hasDerivAt_Li {t : ℝ} (ht : 1 < t) :
    HasDerivAt Li (Real.log t)⁻¹ t := by
  have hcont : ContinuousOn (fun u : ℝ => (Real.log u)⁻¹) (Set.uIcc 2 t) := by
    refine ContinuousOn.inv₀ (Real.continuousOn_log.mono ?_) ?_
    · intro u hu
      have h1 : (1 : ℝ) < u := by
        rcases Set.mem_uIcc.mp hu with h | h
        · exact lt_of_lt_of_le (by norm_num) h.1
        · exact lt_of_lt_of_le ht h.1
      exact ne_of_gt (lt_trans zero_lt_one h1)
    · intro u hu
      have h1 : (1 : ℝ) < u := by
        rcases Set.mem_uIcc.mp hu with h | h
        · exact lt_of_lt_of_le (by norm_num) h.1
        · exact lt_of_lt_of_le ht h.1
      exact ne_of_gt (Real.log_pos h1)
  have hint : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 t :=
    hcont.intervalIntegrable
  have hcont_Ioi : ContinuousOn (fun u : ℝ => (Real.log u)⁻¹) (Set.Ioi 1) := by
    refine ContinuousOn.inv₀ (Real.continuousOn_log.mono ?_) ?_
    · intro u hu
      exact ne_of_gt (lt_trans zero_lt_one hu)
    · intro u hu
      exact ne_of_gt (Real.log_pos hu)
  have hmeas : StronglyMeasurableAtFilter (fun u : ℝ => (Real.log u)⁻¹) (𝓝 t) volume :=
    hcont_Ioi.stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hcont_at : ContinuousAt (fun u : ℝ => (Real.log u)⁻¹) t :=
    (Real.continuousAt_log (ne_of_gt (lt_trans zero_lt_one ht))).inv₀
      (ne_of_gt (Real.log_pos ht))
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at

/-- Derivative of `t ↦ (t : ℂ) ^ w` along the positive real axis. -/
lemma hasDerivAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have hmem : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have hg : HasFDerivAt (fun z : ℂ => z ^ w)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (w * (x : ℂ) ^ (w - 1))) (x : ℂ) :=
    (Complex.hasStrictDerivAt_cpow_const hmem).hasDerivAt.hasFDerivAt
  have hgR : HasFDerivAt (fun z : ℂ => z ^ w)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (w * (x : ℂ) ^ (w - 1))).restrictScalars ℝ)
      (x : ℂ) :=
    hg.restrictScalars ℝ
  have hcomp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ w)
      ((ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (w * (x : ℂ) ^ (w - 1)))) ((1 : ℝ) : ℂ))
      x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      hgR.comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
  refine hcomp.congr_deriv ?_
  simp

/-- Norm identity `‖(x : ℂ) ^ w‖ = x ^ w.re` for positive real `x`. -/
lemma norm_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖(x : ℂ) ^ w‖ = x ^ w.re := by
  simpa [Real.norm_eq_abs, abs_of_pos hx] using Complex.norm_cpow_eq_rpow_re_of_pos hx w

/-- Measurability of `x ↦ (x : ℂ) ^ w` on `(1, ∞)`. -/
lemma aestronglyMeasurable_ofReal_cpow (w : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ w) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro x hx
  exact (hasDerivAt_ofReal_cpow (lt_trans zero_lt_one hx) w).continuousAt.continuousWithinAt

end VonKoch
