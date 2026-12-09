module

public import VonKoch.EulerMaclaurinZeta
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

open Real Complex MeasureTheory Metric Finset Filter MeromorphicOn
open scoped Topology Classical Pointwise

namespace VonKoch

/-!
### Section 1: Unconditional real-axis and box non-vanishing and canonical nontrivial zeros
-/

/-- Unconditional zero-free box in the critical strip: `ζ(z) ≠ 0` whenever
    `0 < Re(z) < 1` and `|Im(z)| ≤ 7/4`, proved directly from the 2-step Euler–Maclaurin formula. -/
theorem riemannZeta_ne_zero_of_im_le_seven_fourths {z : ℂ}
    (hre0 : 0 < z.re) (hre1 : z.re < 1) (him : |z.im| ≤ 7 / 4) :
    riemannZeta z ≠ 0 := by
  have hz_re : -1 < z.re := by linarith
  have hz_ne1 : z ≠ 1 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hzp1_ne : z + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hem := eulerMaclaurin_zetaMulSubOne hz_re
  have hfact : zetaMulSubOne z = (z + 1) * ((1 / 2 : ℂ) - (z - 1) * z * emIntegral z) := by
    rw [hem]
    change 1 + (1 / 2 : ℂ) * (z - 1) - (z - 1) * z * (z + 1) * emIntegral z = _
    ring
  have hnorm_em : ‖emIntegral z‖ ≤ (1 / 8 : ℝ) :=
    (norm_emIntegral_le_of_re_ge (by norm_num : (0 : ℝ) < 1) (by linarith)).trans_eq (by norm_num)
  have hsq_zm1 : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    ring
  have hsq_z : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have him_sq : z.im ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by
    have h1 : |z.im| ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) him 2
    rwa [sq_abs] at h1
  have hre_prod : 0 ≤ z.re * (1 - z.re) := mul_nonneg hre0.le (by linarith)
  have hsum_sq : ‖z - 1‖ ^ 2 + ‖z‖ ^ 2 ≤ 57 / 8 := by
    have hid : (z.re - 1) ^ 2 + z.im ^ 2 + (z.re ^ 2 + z.im ^ 2) =
        1 - 2 * (z.re * (1 - z.re)) + 2 * z.im ^ 2 := by ring
    rw [hsq_zm1, hsq_z, hid]
    linarith
  have hnorm_prod : ‖(z - 1) * z‖ ≤ 57 / 16 := by
    rw [norm_mul]
    have ham : 2 * (‖z - 1‖ * ‖z‖) ≤ ‖z - 1‖ ^ 2 + ‖z‖ ^ 2 := by
      have hsq : 0 ≤ (‖z - 1‖ - ‖z‖) ^ 2 := sq_nonneg _
      linarith
    linarith
  have htail : ‖(z - 1) * z * emIntegral z‖ < 1 / 2 := by
    rw [norm_mul]
    calc ‖(z - 1) * z‖ * ‖emIntegral z‖
        ≤ (57 / 16 : ℝ) * (1 / 8 : ℝ) := mul_le_mul hnorm_prod hnorm_em (norm_nonneg _) (by norm_num)
      _ < 1 / 2 := by norm_num
  have hinner_ne : (1 / 2 : ℂ) - (z - 1) * z * emIntegral z ≠ 0 := by
    intro h0
    have heq : (1 / 2 : ℂ) = (z - 1) * z * emIntegral z := sub_eq_zero.mp h0
    have hnorm_eq := congrArg norm heq
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf] at hnorm_eq
    linarith
  have hne0 : zetaMulSubOne z ≠ 0 := by
    rw [hfact]
    exact mul_ne_zero hzp1_ne hinner_ne
  intro hz0
  apply hne0
  simp [zetaMulSubOne, hz_ne1, hz0]

/-- Unconditional non-vanishing of `ζ(x)` on the real interval `(0, 1)`, proved from the
    Euler–Maclaurin formula for `(s - 1) ζ(s)`. -/
theorem riemannZeta_ne_zero_of_real_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    riemannZeta (x : ℂ) ≠ 0 :=
  riemannZeta_ne_zero_of_im_le_seven_fourths (by simpa using hx0) (by simpa using hx1) (by simp; norm_num)

/-- Unconditional non-vanishing of `ζ(x)` on the entire real axis outside trivial zeros `-2(n+1)`. -/
theorem riemannZeta_ne_zero_of_real {x : ℝ}
    (hnot_triv : ¬ ∃ n : ℕ, (x : ℂ) = -2 * ((n : ℂ) + 1)) :
    riemannZeta (x : ℂ) ≠ 0 := by
  rcases le_or_gt x 0 with hx_le0 | hx_pos
  · intro hz0
    rw [riemannZeta_eq_zero_iff_of_re_nonpos (by simpa using hx_le0)] at hz0
    exact hnot_triv hz0
  · rcases lt_trichotomy x 1 with hx_lt1 | rfl | hx_gt1
    · exact riemannZeta_ne_zero_of_real_pos_lt_one hx_pos hx_lt1
    · simpa using riemannZeta_one_ne_zero
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa using le_of_lt hx_gt1)

/-- Every nontrivial zero `ρ` of `ζ(s)` lies in the open critical strip `0 < Re(ρ) < 1`. -/
lemma riemannZeta_re_pos_and_lt_one_of_nontrivial_zero {ρ : ℂ}
    (hζ : riemannZeta ρ = 0) (hnt : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) :
    0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · by_contra hle
    have hle' : ρ.re ≤ 0 := not_lt.1 hle
    exact hnt ((riemannZeta_eq_zero_iff_of_re_nonpos hle').1 hζ)
  · by_contra hge
    have hge' : 1 ≤ ρ.re := not_lt.1 hge
    exact riemannZeta_ne_zero_of_one_le_re hge' hζ

/-- Set of nontrivial zeros of `ζ(s)` with `|Im(s)| ≤ T`. -/
def nontrivialZerosSet (T : ℝ) : Set ℂ :=
  {ρ : ℂ | riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) ∧ |ρ.im| ≤ T}

/-- The set of nontrivial zeros of `ζ(s)` with `|Im(ρ)| ≤ T` is finite. -/
lemma nontrivialZerosSet_finite (T : ℝ) : (nontrivialZerosSet T).Finite := by
  let S : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-|T|) |T|
  have hS_compact : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hfin : (S ∩ riemannZetaZeros).Finite := hS_compact.inter_riemannZetaZeros_finite
  refine hfin.subset (fun ρ hρ => ?_)
  rcases hρ with ⟨hζ, hnt, him⟩
  have hre := riemannZeta_re_pos_and_lt_one_of_nontrivial_zero hζ hnt
  have him_abs : |ρ.im| ≤ |T| := le_trans him (le_abs_self T)
  have him_mem : ρ.im ∈ Set.Icc (-|T|) |T| := abs_le.1 him_abs
  exact ⟨⟨⟨le_of_lt hre.1, le_of_lt hre.2⟩, him_mem⟩, hζ⟩

/-- Canonical `Finset` of all nontrivial zeros of `ζ(s)` up to height `T`. -/
noncomputable def zetaNontrivialZerosUpTo (T : ℝ) : Finset ℂ :=
  (nontrivialZerosSet_finite T).toFinset

/-- Canonical analytic multiplicity of `ζ(s)` at `ρ`. -/
noncomputable def zetaZeroMult (ρ : ℂ) : ℕ :=
  analyticOrderNatAt riemannZeta ρ

/-- Membership characterization for `zetaNontrivialZerosUpTo T`. -/
lemma mem_zetaNontrivialZerosUpTo_iff {T : ℝ} {ρ : ℂ} :
    ρ ∈ zetaNontrivialZerosUpTo T ↔
      riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) ∧ |ρ.im| ≤ T := by
  simp [zetaNontrivialZerosUpTo, nontrivialZerosSet]

/-- Basic strip, non-real, and height bounds for any `ρ ∈ zetaNontrivialZerosUpTo T`. -/
lemma zetaNontrivialZerosUpTo_spec {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaNontrivialZerosUpTo T) :
    riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) ∧ ρ ≠ 1 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ 0 ∧ |ρ.im| ≤ T := by
  rcases (mem_zetaNontrivialZerosUpTo_iff.1 hρ) with ⟨hζ, hnt, him⟩
  have hre := riemannZeta_re_pos_and_lt_one_of_nontrivial_zero hζ hnt
  have hne1 : ρ ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [hre.2]
  have him0 : ρ.im ≠ 0 := by
    intro him_eq
    have hreal : ρ = (ρ.re : ℂ) := Complex.ext rfl him_eq
    have hnt_re : ¬ ∃ n : ℕ, ((ρ.re : ℂ)) = -2 * ((n : ℂ) + 1) := by
      rwa [← hreal]
    rw [hreal] at hζ
    exact riemannZeta_ne_zero_of_real hnt_re hζ
  exact ⟨hζ, hnt, hne1, hre.1, hre.2, him0, him⟩

/-- Filtering `zetaNontrivialZerosUpTo T₂` to `|Im(ρ)| ≤ T₁` recovers `zetaNontrivialZerosUpTo T₁` for `T₁ ≤ T₂`. -/
lemma zetaNontrivialZerosUpTo_eq_filter {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zetaNontrivialZerosUpTo T₁ = (zetaNontrivialZerosUpTo T₂).filter (fun ρ => |ρ.im| ≤ T₁) := by
  ext ρ
  simp only [Finset.mem_filter, mem_zetaNontrivialZerosUpTo_iff]
  constructor
  · rintro ⟨hζ, hnt, h1⟩
    exact ⟨⟨hζ, hnt, le_trans h1 hT⟩, h1⟩
  · rintro ⟨⟨hζ, hnt, _⟩, h1⟩
    exact ⟨hζ, hnt, h1⟩

private lemma differentiableAt_conj_conj_analyticAt {g : ℂ → ℂ} {ρ : ℂ}
    (hg : AnalyticAt ℂ g ρ) :
    AnalyticAt ℂ (fun w : ℂ => starRingEnd ℂ (g (starRingEnd ℂ w))) (starRingEnd ℂ ρ) := by
  obtain ⟨r, hr, hdiff⟩ := Metric.eventually_nhds_iff_ball.1 hg.eventually_analyticAt
  have hball_diff : DifferentiableOn ℂ (fun w : ℂ => starRingEnd ℂ (g (starRingEnd ℂ w)))
      (Metric.ball (starRingEnd ℂ ρ) r) := by
    intro w hw
    have hw' : starRingEnd ℂ w ∈ Metric.ball ρ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have hnorm : ‖starRingEnd ℂ w - ρ‖ = ‖w - starRingEnd ℂ ρ‖ := by
        simpa [map_sub] using Complex.norm_conj (w - starRingEnd ℂ ρ)
      linarith
    have hgw : DifferentiableAt ℂ g (starRingEnd ℂ w) := (hdiff _ hw').differentiableAt
    exact (differentiableAt_conj_conj_iff.mpr hgw).differentiableWithinAt
  exact (hball_diff.analyticOnNhd Metric.isOpen_ball) (starRingEnd ℂ ρ) (Metric.mem_ball_self hr)

/-- Multiplicity of `ζ(s)` is invariant under complex conjugation. -/
lemma zetaZeroMult_conj (ρ : ℂ) : zetaZeroMult (starRingEnd ℂ ρ) = zetaZeroMult ρ := by
  by_cases hρ1 : ρ = 1
  · subst hρ1; simp [zetaZeroMult]
  · have hρ1_mem : ρ ∈ ({1}ᶜ : Set ℂ) := by simp [hρ1]
    have hcρ1 : starRingEnd ℂ ρ ≠ 1 := by
      intro h
      apply hρ1
      simpa using congrArg (starRingEnd ℂ) h
    have hcρ1_mem : starRingEnd ℂ ρ ∈ ({1}ᶜ : Set ℂ) := by simp [hcρ1]
    have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
    have hana : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1_mem
    have hana_c : AnalyticAt ℂ riemannZeta (starRingEnd ℂ ρ) := analyticOn_riemannZeta _ hcρ1_mem
    have h2_mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have h2_ne_top : analyticOrderAt riemannZeta (2 : ℂ) ≠ ⊤ := by
      rw [(analyticOn_riemannZeta 2 h2_mem).analyticOrderAt_eq_zero.2
        (riemannZeta_ne_zero_of_one_le_re (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re))]
      exact ENat.natCast_ne_top 0
    have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ :=
      analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected hconn h2_mem hρ1_mem h2_ne_top
    have hne_top_c : analyticOrderAt riemannZeta (starRingEnd ℂ ρ) ≠ ⊤ :=
      analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected hconn h2_mem hcρ1_mem h2_ne_top
    obtain ⟨g, hg_ana, hg_ne, hfg⟩ := hana.analyticOrderAt_ne_top.mp hne_top
    let g' : ℂ → ℂ := fun w => starRingEnd ℂ (g (starRingEnd ℂ w))
    have hg'_ana : AnalyticAt ℂ g' (starRingEnd ℂ ρ) := differentiableAt_conj_conj_analyticAt hg_ana
    have hg'_ne : g' (starRingEnd ℂ ρ) ≠ 0 := by
      simp [g', hg_ne]
    have hfg' : ∀ᶠ w in 𝓝 (starRingEnd ℂ ρ),
        riemannZeta w = (w - starRingEnd ℂ ρ) ^ zetaZeroMult ρ • g' w := by
      have hconj_cont : ContinuousAt (starRingEnd ℂ) (starRingEnd ℂ ρ) :=
        Complex.continuous_conj.continuousAt
      have hmap : Tendsto (starRingEnd ℂ) (𝓝 (starRingEnd ℂ ρ)) (𝓝 ρ) := by
        simpa using hconj_cont.tendsto
      filter_upwards [hmap.eventually hfg] with w hw
      have h1 : riemannZeta w = starRingEnd ℂ (riemannZeta (starRingEnd ℂ w)) := by simp
      rw [h1, hw]
      simp [zetaZeroMult, g']
    exact (hana_c.analyticOrderNatAt_eq_iff hne_top_c).2 ⟨g', hg'_ana, hg'_ne, hfg'⟩

/-- Conjugate symmetry of the nontrivial zero set and multiplicities of `ζ(s)`. -/
lemma zetaNontrivialZerosUpTo_conj {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaNontrivialZerosUpTo T) :
    starRingEnd ℂ ρ ∈ zetaNontrivialZerosUpTo T ∧ zetaZeroMult (starRingEnd ℂ ρ) = zetaZeroMult ρ := by
  rcases zetaNontrivialZerosUpTo_spec hρ with ⟨hζ, hnt, _, hre_pos, _, _, him⟩
  refine ⟨mem_zetaNontrivialZerosUpTo_iff.2 ⟨?_, ?_, ?_⟩, zetaZeroMult_conj ρ⟩
  · rw [riemannZeta_conj, hζ, map_zero]
  · rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp at hre
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · simp [him]

/-- Every nontrivial zero `ρ ∈ zetaNontrivialZerosUpTo T` has strictly positive multiplicity. -/
lemma zetaZeroMult_pos_of_mem {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaNontrivialZerosUpTo T) :
    0 < zetaZeroMult ρ := by
  rcases zetaNontrivialZerosUpTo_spec hρ with ⟨hζ, _, hne1, _, _, _, _⟩
  have hana : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simp [hne1])
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := hana.analyticOrderAt_ne_zero.2 hζ
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  have h2_mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h2_ne_top : analyticOrderAt riemannZeta (2 : ℂ) ≠ ⊤ := by
    rw [(analyticOn_riemannZeta 2 h2_mem).analyticOrderAt_eq_zero.2
      (riemannZeta_ne_zero_of_one_le_re (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re))]
    exact ENat.natCast_ne_top 0
  have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ :=
    analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected hconn h2_mem (by simp [hne1]) h2_ne_top
  have hnat_ne0 : zetaZeroMult ρ ≠ 0 := by
    intro h0
    apply hne0
    rw [← Nat.cast_analyticOrderNatAt hne_top]
    exact congrArg Nat.cast h0
  exact Nat.pos_of_ne_zero hnat_ne0

/-- Canonical `Finset` of nontrivial zeros of `ζ(s)` inside `Metric.ball c R`. -/
noncomputable def riemannZetaZerosInBall (c : ℂ) (R : ℝ) : Finset ℂ :=
  (zetaNontrivialZerosUpTo (|c.im| + |R|)).filter (fun ρ => ρ ∈ Metric.ball c R)

/-- Membership characterization for `riemannZetaZerosInBall c R`. -/
lemma mem_riemannZetaZerosInBall_iff {c : ℂ} {R : ℝ} {ρ : ℂ} :
    ρ ∈ riemannZetaZerosInBall c R ↔
      riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) ∧ ρ ∈ Metric.ball c R := by
  simp only [riemannZetaZerosInBall, Finset.mem_filter, mem_zetaNontrivialZerosUpTo_iff]
  constructor
  · rintro ⟨⟨hζ, hnt, _⟩, hball⟩
    exact ⟨hζ, hnt, hball⟩
  · rintro ⟨hζ, hnt, hball⟩
    refine ⟨⟨hζ, hnt, ?_⟩, hball⟩
    have him : |ρ.im - c.im| ≤ ‖ρ - c‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (ρ - c)
    have hball' : ‖ρ - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hball
    have htri : |ρ.im| ≤ |ρ.im - c.im| + |c.im| := by
      simpa [sub_add_cancel] using abs_add_le (ρ.im - c.im) c.im
    linarith [le_abs_self R]

/-- `zetaMulSubOne z = 0` holds if and only if `z ≠ 1` and `riemannZeta z = 0`. -/
lemma zetaMulSubOne_eq_zero_iff {z : ℂ} :
    zetaMulSubOne z = 0 ↔ z ≠ 1 ∧ riemannZeta z = 0 := by
  by_cases hz : z = 1
  · subst hz
    simp [zetaMulSubOne]
  · simp [zetaMulSubOne, hz, sub_ne_zero.mpr hz]

/-- `zetaMulSubOne` does not vanish identically near any `z : ℂ`, so its analytic order is finite. -/
lemma analyticOrderAt_zetaMulSubOne_ne_top (z : ℂ) :
    analyticOrderAt zetaMulSubOne z ≠ ⊤ := by
  have h2_ne_top : analyticOrderAt zetaMulSubOne (2 : ℂ) ≠ ⊤ := by
    rw [(analyticOnNhd_zetaMulSubOne (2 : ℂ) (Set.mem_univ _)).analyticOrderAt_eq_zero.2
      (by simpa using zetaMulSubOne_two_add_I_mul_ne_zero 0)]
    exact ENat.natCast_ne_top 0
  exact analyticOnNhd_zetaMulSubOne.analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _) h2_ne_top

/-- For `z ≠ 1`, the analytic order of `zetaMulSubOne` at `z` agrees with that of `riemannZeta`. -/
lemma analyticOrderAt_zetaMulSubOne_eq_riemannZeta {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt zetaMulSubOne z = analyticOrderAt riemannZeta z := by
  have hev : zetaMulSubOne =ᶠ[𝓝 z] ((fun w : ℂ => w - 1) * riemannZeta) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [zetaMulSubOne, hw]
  have hsub_ana : AnalyticAt ℂ (fun w : ℂ => w - 1) z :=
    (analyticAt_id (𝕜 := ℂ) (z := z)).sub analyticAt_const
  have h1 : analyticOrderAt (fun w : ℂ => w - 1) z = 0 :=
    hsub_ana.analyticOrderAt_eq_zero.2 (sub_ne_zero.mpr hz)
  have hana_z : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simp [hz])
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hsub_ana hana_z, h1, zero_add]

/-- For `z ≠ 1`, the integer analytic order of `zetaMulSubOne` at `z` equals `zetaZeroMult z`. -/
lemma analyticOrderNatAt_zetaMulSubOne_eq_zetaZeroMult {z : ℂ} (hz : z ≠ 1) :
    analyticOrderNatAt zetaMulSubOne z = zetaZeroMult z := by
  simp [zetaZeroMult, analyticOrderNatAt, analyticOrderAt_zetaMulSubOne_eq_riemannZeta hz]

/-- Real-cast meromorphic divisor on a compact set has finite support. -/
lemma divisor_real_hasFiniteSupport {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) :
    (fun u => (MeromorphicOn.divisor f K u : ℝ)).HasFiniteSupport :=
  ((MeromorphicOn.divisor f K).finiteSupport hK).subset (fun _ hu h0 => hu (by simp [h0]))

/-!
### Section 2: Extended Euler–Maclaurin bound and explicit unconditional zero-count bounds
-/

/-- Polynomial-in-`|Im(z)|` upper bound on `‖zetaMulSubOne z‖` for `-7/8 ≤ Re(z) ≤ 5`. -/
theorem norm_zetaMulSubOne_le_im_add_six_cube {z : ℂ}
    (hz1 : -(7 / 8 : ℝ) ≤ z.re) (hz2 : z.re ≤ 5) :
    ‖zetaMulSubOne z‖ ≤ (|z.im| + 6) ^ 3 := by
  have hz' : -1 < z.re := by linarith
  have hnorm_shift : ∀ (a B : ℝ), |z.re + a| ≤ B → ‖z + (a : ℂ)‖ ≤ |z.im| + B := by
    intro a B hB
    have h := Complex.norm_le_abs_re_add_abs_im (z + (a : ℂ))
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero] at h
    linarith
  have hn_zm1 : ‖z - 1‖ ≤ |z.im| + 4 := by
    have h := hnorm_shift (-1) 4 (abs_le.2 ⟨by linarith, by linarith⟩)
    rwa [Complex.ofReal_neg, Complex.ofReal_one, ← sub_eq_add_neg] at h
  have hn_z : ‖z‖ ≤ |z.im| + 5 := by
    have h := hnorm_shift 0 5 (abs_le.2 ⟨by linarith, by linarith⟩)
    rwa [Complex.ofReal_zero, add_zero] at h
  have hn_zp1 : ‖z + 1‖ ≤ |z.im| + 6 := by
    have h := hnorm_shift 1 6 (abs_le.2 ⟨by linarith, by linarith⟩)
    rwa [Complex.ofReal_one] at h
  have hem : ‖emIntegral z‖ ≤ 1 :=
    (norm_emIntegral_le_of_re_ge (by norm_num : (0 : ℝ) < 1 / 8) (by linarith)).trans_eq (by norm_num)
  have hbase : ‖zetaMulSubOne z‖ ≤ 1 + (1 / 2 : ℝ) * ‖z - 1‖ + ‖z - 1‖ * ‖z‖ * ‖z + 1‖ := by
    rw [eulerMaclaurin_zetaMulSubOne hz']
    change ‖1 + (1 / 2 : ℂ) * (z - 1) - (z - 1) * z * (z + 1) * emIntegral z‖ ≤ _
    have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have hhead : ‖(1 : ℂ) + (1 / 2 : ℂ) * (z - 1)‖ ≤ 1 + (1 / 2 : ℝ) * ‖z - 1‖ := by
      simpa [norm_mul, h12] using norm_add_le (1 : ℂ) ((1 / 2 : ℂ) * (z - 1))
    have htail : ‖(z - 1) * z * (z + 1) * emIntegral z‖ ≤ ‖z - 1‖ * ‖z‖ * ‖z + 1‖ := by
      rw [norm_mul, norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left hem (by positivity)).trans_eq (mul_one _)
    exact (norm_sub_le _ _).trans (add_le_add hhead htail)
  have hpoly : 1 + (1 / 2 : ℝ) * (|z.im| + 4) + (|z.im| + 4) * (|z.im| + 5) * (|z.im| + 6) ≤
      (|z.im| + 6) ^ 3 := by
    have hdiff : (|z.im| + 6) ^ 3 -
        (1 + (1 / 2 : ℝ) * (|z.im| + 4) + (|z.im| + 4) * (|z.im| + 5) * (|z.im| + 6)) =
        3 * |z.im| ^ 2 + (67 / 2 : ℝ) * |z.im| + 93 := by ring
    linarith [sq_nonneg |z.im|, abs_nonneg z.im]
  calc ‖zetaMulSubOne z‖
      ≤ 1 + (1 / 2 : ℝ) * ‖z - 1‖ + ‖z - 1‖ * ‖z‖ * ‖z + 1‖ := hbase
    _ ≤ 1 + (1 / 2 : ℝ) * (|z.im| + 4) + (|z.im| + 4) * (|z.im| + 5) * (|z.im| + 6) := by gcongr
    _ ≤ (|z.im| + 6) ^ 3 := hpoly

/-- Helper: for `c = 2 + I * t`, `r < R ≤ 23/8`, the divisor sum of `zetaMulSubOne` on
    `closedBall c r` is bounded by `(4 / Real.log (R / r)) * Real.log (|t| + 10)`. -/
private lemma sum_divisor_zetaMulSubOne_closedBall_le {r R : ℝ}
    (hr_pos : 0 < r) (hrR : r < R) (hR_le : R ≤ 23 / 8) (t : ℝ) :
    ∑ᶠ u, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall (2 + Complex.I * t) r) u : ℝ) ≤
      (4 / Real.log (R / r)) * Real.log (|t| + 10) := by
  let c : ℂ := 2 + Complex.I * t
  let M : ℝ := (|t| + 10) ^ 3
  have hr_abs : 0 < |r| := by simpa [abs_of_pos hr_pos]
  have hrR_abs : |r| < |R| := by
    rwa [abs_of_pos hr_pos, abs_of_pos (lt_trans hr_pos hrR)]
  have hM1 : 1 ≤ M := by
    have h10 : (1 : ℝ) ≤ |t| + 10 := by linarith [abs_nonneg t]
    exact one_le_pow₀ h10
  have hfc : zetaMulSubOne c ≠ 0 := zetaMulSubOne_two_add_I_mul_ne_zero t
  have hana : AnalyticOnNhd ℂ zetaMulSubOne (Metric.closedBall c |R|) :=
    analyticOnNhd_zetaMulSubOne.mono (Set.subset_univ _)
  have hf_bound : ∀ z ∈ Metric.sphere c |R|, ‖zetaMulSubOne z‖ ≤ M := by
    intro z hz
    have hR_pos : 0 < R := lt_trans hr_pos hrR
    rw [abs_of_pos hR_pos, Metric.mem_sphere, dist_eq_norm] at hz
    have hre_sub : |z.re - c.re| ≤ ‖z - c‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - c)
    have him_sub : |z.im - c.im| ≤ ‖z - c‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - c)
    have hc_re : c.re = 2 := by simp [c]
    have hc_im : c.im = t := by simp [c]
    have hz_re1 : -(7 / 8 : ℝ) ≤ z.re := by
      have := (abs_le.1 (le_trans hre_sub hz.le)).1
      linarith
    have hz_re2 : z.re ≤ 5 := by
      have := (abs_le.1 (le_trans hre_sub hz.le)).2
      linarith
    have hz_im : |z.im| + 6 ≤ |t| + 10 := by
      have htri : |z.im| ≤ |z.im - c.im| + |c.im| := by
        simpa [sub_add_cancel] using abs_add_le (z.im - c.im) c.im
      have him_le : |z.im - c.im| ≤ R := le_trans him_sub hz.le
      rw [hc_im] at htri him_le
      linarith [hR_le]
    have hbd := norm_zetaMulSubOne_le_im_add_six_cube hz_re1 hz_re2
    have hpow : (|z.im| + 6) ^ 3 ≤ (|t| + 10) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hz_im 3
    exact le_trans hbd hpow
  have hjensen := AnalyticOnNhd.sum_divisor_le hr_abs hrR_abs hM1 hana hfc hf_bound
  have hjensen_r :
      ∑ᶠ u, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c r) u : ℝ) ≤
        Real.log (M / ‖zetaMulSubOne c‖) / Real.log (R / r) := by
    have hcoe :
        (∑ᶠ u, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c |r|) u : ℝ)) =
          ((∑ᶠ u, MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c |r|) u : ℤ) : ℝ) :=
      (map_finsum (Int.castRingHom ℝ)
        ((MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c |r|)).finiteSupport
          (isCompact_closedBall c |r|))).symm
    rw [abs_of_pos hr_pos] at hjensen hcoe
    linarith
  have hlog_bound : Real.log (M / ‖zetaMulSubOne c‖) ≤ 4 * Real.log (|t| + 10) := by
    have hc_ge : (1 / 4 : ℝ) ≤ ‖zetaMulSubOne c‖ := norm_zetaMulSubOne_two_add_I_mul_ge t
    have hfc_pos : 0 < ‖zetaMulSubOne c‖ := lt_of_lt_of_le (by norm_num) hc_ge
    have hdiv_le : M / ‖zetaMulSubOne c‖ ≤ (|t| + 10) ^ 4 := by
      rw [div_eq_mul_inv]
      have hinv : ‖zetaMulSubOne c‖⁻¹ ≤ 4 := by
        calc ‖zetaMulSubOne c‖⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hc_ge
          _ = 4 := by norm_num
      have ht10 : (4 : ℝ) ≤ |t| + 10 := by linarith [abs_nonneg t]
      calc M * ‖zetaMulSubOne c‖⁻¹ ≤ M * 4 := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ M * (|t| + 10) := mul_le_mul_of_nonneg_left ht10 (by positivity)
        _ = (|t| + 10) ^ 4 := by dsimp [M]; ring
    have hdiv_pos : 0 < M / ‖zetaMulSubOne c‖ := div_pos (by positivity) hfc_pos
    calc Real.log (M / ‖zetaMulSubOne c‖)
        ≤ Real.log ((|t| + 10) ^ 4) := Real.log_le_log hdiv_pos hdiv_le
      _ = 4 * Real.log (|t| + 10) := by rw [Real.log_pow]; norm_num
  have hlog_Rr_pos : 0 < Real.log (R / r) :=
    Real.log_pos ((one_lt_div hr_pos).2 hrR)
  calc ∑ᶠ u, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c r) u : ℝ)
      ≤ Real.log (M / ‖zetaMulSubOne c‖) / Real.log (R / r) := hjensen_r
    _ ≤ (4 * Real.log (|t| + 10)) / Real.log (R / r) := by gcongr
    _ = (4 / Real.log (R / r)) * Real.log (|t| + 10) := by ring

/-- Relate a finite sum of `zetaZeroMult ρ` over nontrivial zeros in `closedBall c r`
    to the divisor sum of `zetaMulSubOne` on `closedBall c r`. -/
lemma sum_zetaZeroMult_le_divisor_closedBall {c : ℂ} {r : ℝ}
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ ∈ Metric.closedBall c r ∧ riemannZeta ρ = 0 ∧
      (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1))) :
    (∑ ρ ∈ S, (zetaZeroMult ρ : ℝ)) ≤
      ∑ᶠ u, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c r) u : ℝ) := by
  have hfin := divisor_real_hasFiniteSupport (f := zetaMulSubOne) (isCompact_closedBall c r)
  have hana : AnalyticOnNhd ℂ zetaMulSubOne (Metric.closedBall c r) :=
    analyticOnNhd_zetaMulSubOne.mono (Set.subset_univ _)
  have hsum_eq :
      ∑ᶠ u, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c r) u : ℝ) =
        ∑ u ∈ hfin.toFinset ∪ S, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c r) u : ℝ) := by
    refine finsum_eq_sum_of_support_subset _ (fun u hu => ?_)
    simp [hfin.mem_toFinset.2 hu]
  rw [hsum_eq]
  have hle1 :
      (∑ ρ ∈ S, (zetaZeroMult ρ : ℝ)) ≤
        ∑ ρ ∈ S, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c r) ρ : ℝ) := by
    refine Finset.sum_le_sum (fun ρ hρ => ?_)
    rcases hS ρ hρ with ⟨hmem, hζ, hnt⟩
    have hre := riemannZeta_re_pos_and_lt_one_of_nontrivial_zero hζ hnt
    have hne1 : ρ ≠ 1 := by
      intro h; rw [h] at hre; norm_num at hre
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hana hmem]
    have heq_ord : analyticOrderAt zetaMulSubOne ρ = analyticOrderAt riemannZeta ρ :=
      analyticOrderAt_zetaMulSubOne_eq_riemannZeta hne1
    have hne_top_zeta : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
      rw [← heq_ord]
      exact analyticOrderAt_zetaMulSubOne_ne_top ρ
    have hcast : ((analyticOrderAt zetaMulSubOne ρ).map (↑)).untop₀ =
        (zetaZeroMult ρ : ℤ) := by
      rw [heq_ord, ← Nat.cast_analyticOrderNatAt hne_top_zeta]
      simp [zetaZeroMult]
    rw [hcast]
    exact le_rfl
  refine le_trans hle1 ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right ?_
  intro u _ _
  exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hana u

private lemma one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith

/-- Explicit unconditional local zero count in unit imaginary-part strips `[t - 1, t + 1]`
    with constant `22`. -/
theorem local_zero_count_bound_explicit (t : ℝ) :
    (∑ ρ ∈ (zetaNontrivialZerosUpTo (|t| + 1)).filter (fun ρ => t - 1 ≤ ρ.im ∧ ρ.im ≤ t + 1),
      (zetaZeroMult ρ : ℝ)) ≤ 22 * Real.log (|t| + 10) := by
  let S := (zetaNontrivialZerosUpTo (|t| + 1)).filter (fun ρ => t - 1 ≤ ρ.im ∧ ρ.im ≤ t + 1)
  have hS : ∀ ρ ∈ S, ρ ∈ Metric.closedBall (2 + Complex.I * t) (9 / 4 : ℝ) ∧
      riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) := by
    intro ρ hρ
    simp only [S, Finset.mem_filter] at hρ
    rcases hρ with ⟨hmem, ht1, ht2⟩
    rcases zetaNontrivialZerosUpTo_spec hmem with ⟨hζ, hnt, _, hre0, hre1, _, _⟩
    refine ⟨?_, hζ, hnt⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
    have hsq : ‖ρ - (2 + Complex.I * t)‖ ^ 2 = (ρ.re - 2) ^ 2 + (ρ.im - t) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero, add_zero,
        Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im,
        one_mul, zero_add]
      ring
    rw [hsq]
    have hre_sq : (ρ.re - 2) ^ 2 ≤ 4 := by
      have h1 : |ρ.re - 2| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : |ρ.re - 2| ^ 2 ≤ 2 ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (ρ.re - 2)]) h1
      rw [sq_abs] at h2
      linarith
    have him_sq : (ρ.im - t) ^ 2 ≤ 1 := by
      have h1 : |ρ.im - t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : |ρ.im - t| ^ 2 ≤ 1 ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (ρ.im - t)]) h1
      rw [sq_abs] at h2
      linarith
    linarith
  have h1 := sum_zetaZeroMult_le_divisor_closedBall S hS
  have h2 := sum_divisor_zetaMulSubOne_closedBall_le (r := 9 / 4) (R := 11 / 4)
    (by norm_num) (by norm_num) (by norm_num) t
  have hlog_ge : (2 / 11 : ℝ) ≤ Real.log ((11 / 4 : ℝ) / (9 / 4 : ℝ)) := by
    have h := one_sub_inv_le_log (by norm_num : (0 : ℝ) < (11 / 4 : ℝ) / (9 / 4 : ℝ))
    norm_num at h ⊢
    linarith
  have hcoef : 4 / Real.log ((11 / 4 : ℝ) / (9 / 4 : ℝ)) ≤ 22 := by
    calc 4 / Real.log ((11 / 4 : ℝ) / (9 / 4 : ℝ))
        ≤ 4 / (2 / 11 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog_ge
      _ = 22 := by norm_num
  have hlog10_nn : 0 ≤ Real.log (|t| + 10) := Real.log_nonneg (by linarith [abs_nonneg t])
  exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_right hcoef hlog10_nn)

/-- **Goal 1**: Unconditional local zero count in unit imaginary-part strips `[t - 1, t + 1]`. -/
theorem local_zero_count_bound :
    ∃ B > 0, ∀ t : ℝ,
      (∑ ρ ∈ (zetaNontrivialZerosUpTo (|t| + 1)).filter (fun ρ => t - 1 ≤ ρ.im ∧ ρ.im ≤ t + 1),
        (zetaZeroMult ρ : ℝ)) ≤ B * Real.log (|t| + 10) :=
  ⟨22, by norm_num, local_zero_count_bound_explicit⟩

/-- Explicit local zero count inside `closedBall (2 + I * t) (11 / 4)` with constant `92`. -/
theorem local_zero_count_closedBall_bound_explicit (t : ℝ) :
    ∑ᶠ u, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall (2 + Complex.I * t) (11 / 4 : ℝ)) u : ℝ) ≤
      92 * Real.log (|t| + 10) := by
  have h2 := sum_divisor_zetaMulSubOne_closedBall_le (r := 11 / 4) (R := 23 / 8)
    (by norm_num) (by norm_num) (by norm_num) t
  have hlog_ge : (1 / 23 : ℝ) ≤ Real.log ((23 / 8 : ℝ) / (11 / 4 : ℝ)) := by
    have h := one_sub_inv_le_log (by norm_num : (0 : ℝ) < (23 / 8 : ℝ) / (11 / 4 : ℝ))
    norm_num at h ⊢
    linarith
  have hcoef : 4 / Real.log ((23 / 8 : ℝ) / (11 / 4 : ℝ)) ≤ 92 := by
    calc 4 / Real.log ((23 / 8 : ℝ) / (11 / 4 : ℝ))
        ≤ 4 / (1 / 23 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog_ge
      _ = 92 := by norm_num
  have hlog10_nn : 0 ≤ Real.log (|t| + 10) := Real.log_nonneg (by linarith [abs_nonneg t])
  exact le_trans h2 (mul_le_mul_of_nonneg_right hcoef hlog10_nn)

/-- Local zero count inside `closedBall (2 + I * t) (11 / 4)` using outer radius `23 / 8`. -/
theorem local_zero_count_closedBall_bound :
    ∃ B₀ > 0, ∀ t : ℝ,
      ∑ᶠ u, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall (2 + Complex.I * t) (11 / 4 : ℝ)) u : ℝ) ≤
        B₀ * Real.log (|t| + 10) :=
  ⟨92, by norm_num, local_zero_count_closedBall_bound_explicit⟩

private lemma sum_biUnion_le_of_nonneg {α β : Type*} (s : Finset α) (f : α → Finset β)
    (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    (∑ b ∈ s.biUnion f, g b) ≤ ∑ a ∈ s, ∑ b ∈ f a, g b := by
  classical
  calc ∑ b ∈ s.biUnion f, g b
      ≤ ∑ b ∈ s.biUnion f, ∑ a ∈ s, (if b ∈ f a then g b else 0) := by
        refine Finset.sum_le_sum (fun b hb => ?_)
        rcases Finset.mem_biUnion.1 hb with ⟨a, ha, hba⟩
        calc g b = if b ∈ f a then g b else 0 := by simp [hba]
          _ ≤ ∑ a' ∈ s, (if b ∈ f a' then g b else 0) := by
              refine Finset.single_le_sum (f := fun a' => if b ∈ f a' then g b else 0) ?_ ha
              intro a' _
              by_cases hba' : b ∈ f a'
              · simp [hba', hg b]
              · simp [hba']
    _ = ∑ a ∈ s, ∑ b ∈ s.biUnion f, (if b ∈ f a then g b else 0) := Finset.sum_comm
    _ = ∑ a ∈ s, ∑ b ∈ f a, g b := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem f ha)]

/-- Explicit unconditional global Riemann–von Mangoldt upper bound `N(T) ≤ 176 * T * log T`. -/
theorem zero_count_bound_explicit {T : ℝ} (hT : 2 ≤ T) :
    (∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => 0 < ρ.im),
      (zetaZeroMult ρ : ℝ)) ≤ 176 * T * Real.log T := by
  have hT_pos : 0 < T := by linarith
  let N : ℕ := ⌈T⌉₊
  let S : Finset ℂ := (zetaNontrivialZerosUpTo T).filter (fun ρ => 0 < ρ.im)
  let cover : Finset ℂ :=
    (Finset.range (N + 1)).biUnion (fun k =>
      (zetaNontrivialZerosUpTo (|(k : ℝ)| + 1)).filter
        (fun ρ => (k : ℝ) - 1 ≤ ρ.im ∧ ρ.im ≤ (k : ℝ) + 1))
  have hsub : S ⊆ cover := by
    intro ρ hρ
    simp only [S, Finset.mem_filter] at hρ
    rcases hρ with ⟨hmem, him_pos⟩
    rcases zetaNontrivialZerosUpTo_spec hmem with ⟨hζ, hnt, _, _, _, _, him_le⟩
    have him_nonneg : 0 ≤ ρ.im := le_of_lt him_pos
    have him_le_T : ρ.im ≤ T := le_trans (le_abs_self ρ.im) him_le
    have hT_le_N : T ≤ (N : ℝ) := Nat.le_ceil T
    have him_le_N : ρ.im ≤ (N : ℝ) := le_trans him_le_T hT_le_N
    let k : ℕ := ⌊ρ.im⌋₊
    have hk_le : k ≤ N := Nat.floor_le_of_le (by exact_mod_cast him_le_N)
    have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk_le)
    have hk_lo : (k : ℝ) ≤ ρ.im := Nat.floor_le him_nonneg
    have hk_hi : ρ.im < (k : ℝ) + 1 := Nat.lt_floor_add_one ρ.im
    refine Finset.mem_biUnion.2 ⟨k, hk_mem, Finset.mem_filter.2 ⟨?_, by linarith, by linarith⟩⟩
    refine mem_zetaNontrivialZerosUpTo_iff.2 ⟨hζ, hnt, ?_⟩
    rw [abs_of_nonneg him_nonneg, abs_of_nonneg (Nat.cast_nonneg k)]
    exact hk_hi.le
  have hsum_sub :
      (∑ ρ ∈ S, (zetaZeroMult ρ : ℝ)) ≤ ∑ ρ ∈ cover, (zetaZeroMult ρ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
  have hsum_biUnion :
      (∑ ρ ∈ cover, (zetaZeroMult ρ : ℝ)) ≤
        ∑ k ∈ Finset.range (N + 1),
          ∑ ρ ∈ (zetaNontrivialZerosUpTo (|(k : ℝ)| + 1)).filter
            (fun ρ => (k : ℝ) - 1 ≤ ρ.im ∧ ρ.im ≤ (k : ℝ) + 1),
            (zetaZeroMult ρ : ℝ) :=
    sum_biUnion_le_of_nonneg _ _ _ (fun _ => Nat.cast_nonneg _)
  have hsum_local :
      (∑ k ∈ Finset.range (N + 1),
        ∑ ρ ∈ (zetaNontrivialZerosUpTo (|(k : ℝ)| + 1)).filter
          (fun ρ => (k : ℝ) - 1 ≤ ρ.im ∧ ρ.im ≤ (k : ℝ) + 1),
          (zetaZeroMult ρ : ℝ)) ≤
        ∑ _k ∈ Finset.range (N + 1), 22 * Real.log ((N : ℝ) + 10) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.1 hk))
    have hkt : |(k : ℝ)| + 10 ≤ (N : ℝ) + 10 := by
      rw [abs_of_nonneg (Nat.cast_nonneg k)]
      linarith
    have hlog_le : Real.log (|(k : ℝ)| + 10) ≤ Real.log ((N : ℝ) + 10) :=
      Real.log_le_log (by positivity) hkt
    calc (∑ ρ ∈ (zetaNontrivialZerosUpTo (|(k : ℝ)| + 1)).filter
            (fun ρ => (k : ℝ) - 1 ≤ ρ.im ∧ ρ.im ≤ (k : ℝ) + 1), (zetaZeroMult ρ : ℝ))
        ≤ 22 * Real.log (|(k : ℝ)| + 10) := local_zero_count_bound_explicit (k : ℝ)
      _ ≤ 22 * Real.log ((N : ℝ) + 10) := by gcongr
  have hN_lt : (N : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN1_le : (N : ℝ) + 1 ≤ 2 * T := by linarith
  have hN10_le : (N : ℝ) + 10 ≤ 8 * T := by linarith
  have hlog_T : Real.log ((N : ℝ) + 10) ≤ 4 * Real.log T := by
    have hN10_pos : (0 : ℝ) < (N : ℝ) + 10 := by linarith
    have h8T : Real.log ((N : ℝ) + 10) ≤ Real.log (8 * T) :=
      Real.log_le_log hN10_pos hN10_le
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have hlog2_le : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    rw [Real.log_mul (by norm_num) hT_pos.ne', hlog8] at h8T
    linarith
  have hlogN_nn : 0 ≤ Real.log ((N : ℝ) + 10) :=
    Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ) + 10)
  have hconst_sum :
      (∑ _k ∈ Finset.range (N + 1), (22 : ℝ) * Real.log ((N : ℝ) + 10)) =
        ((N : ℝ) + 1) * (22 * Real.log ((N : ℝ) + 10)) := by
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (∑ ρ ∈ S, (zetaZeroMult ρ : ℝ))
      ≤ ∑ ρ ∈ cover, (zetaZeroMult ρ : ℝ) := hsum_sub
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          ∑ ρ ∈ (zetaNontrivialZerosUpTo (|(k : ℝ)| + 1)).filter
            (fun ρ => (k : ℝ) - 1 ≤ ρ.im ∧ ρ.im ≤ (k : ℝ) + 1),
            (zetaZeroMult ρ : ℝ) := hsum_biUnion
    _ ≤ ∑ _k ∈ Finset.range (N + 1), (22 : ℝ) * Real.log ((N : ℝ) + 10) := hsum_local
    _ = ((N : ℝ) + 1) * (22 * Real.log ((N : ℝ) + 10)) := hconst_sum
    _ ≤ (2 * T) * (22 * (4 * Real.log T)) := by
        exact mul_le_mul hN1_le (mul_le_mul_of_nonneg_left hlog_T (by norm_num))
          (mul_nonneg (by norm_num) hlogN_nn) (by positivity)
    _ = 176 * T * Real.log T := by ring

/-- **Goal 2**: Unconditional global Riemann–von Mangoldt upper bound `N(T) ≤ A * T * log T`. -/
theorem zero_count_bound_unconditional :
    ∃ A > 0, ∀ T : ℝ, 2 ≤ T →
      (∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => 0 < ρ.im),
        (zetaZeroMult ρ : ℝ)) ≤ A * T * Real.log T :=
  ⟨176, by norm_num, fun _ hT => zero_count_bound_explicit hT⟩

end VonKoch
