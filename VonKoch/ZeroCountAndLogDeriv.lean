module

public import VonKoch.EulerMaclaurinZeta
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.CanonicalDecomposition
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

open Real Complex MeasureTheory Metric Finset Filter MeromorphicOn
open scoped Topology Classical Pointwise

namespace VonKoch

/-!
### Section 1: Unconditional real-axis non-vanishing and canonical nontrivial zeros
-/

/-- Unconditional non-vanishing of `ζ(x)` on the real interval `(0, 1)`, proved from the
    Euler–Maclaurin formula for `(s - 1) ζ(s)`. -/
theorem riemannZeta_ne_zero_of_real_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    riemannZeta (x : ℂ) ≠ 0 := by
  have hx_re : -1 < (x : ℂ).re := by simpa using lt_trans (by norm_num : (-1 : ℝ) < 0) hx0
  have hx_ge : -(3 / 4 : ℝ) ≤ (x : ℂ).re := by
    simpa using le_trans (by norm_num : -(3 / 4 : ℝ) ≤ 0) hx0.le
  have hx_ne1 : (x : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hem := eulerMaclaurin_zetaMulSubOne hx_re
  have hnorm_em : ‖emIntegral (x : ℂ)‖ ≤ (1 / 2 : ℝ) := norm_emIntegral_le hx_ge
  have hmain_norm : ‖1 + (1 / 2 : ℂ) * ((x : ℂ) - 1)‖ = (x + 1) / 2 := by
    have hEq : (1 : ℂ) + (1 / 2 : ℂ) * ((x : ℂ) - 1) = (((x + 1) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hEq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have htail_norm :
      ‖((x : ℂ) - 1) * (x : ℂ) * ((x : ℂ) + 1) * emIntegral (x : ℂ)‖ < (x + 1) / 2 := by
    have h1 : ‖((x : ℂ) - 1) * (x : ℂ) * ((x : ℂ) + 1)‖ = (1 - x) * x * (x + 1) := by
      rw [norm_mul, norm_mul]
      have ha : ‖(x : ℂ) - 1‖ = 1 - x := by
        rw [show (x : ℂ) - 1 = -((1 - x : ℝ) : ℂ) by push_cast; ring, norm_neg,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hb : ‖(x : ℂ)‖ = x := by
        rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
      have hc : ‖(x : ℂ) + 1‖ = x + 1 := by
        rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [ha, hb, hc]
    have hprod : (1 - x) * x < 1 := by
      have h1x : 1 - x < 1 := by linarith
      calc (1 - x) * x < 1 * x := mul_lt_mul_of_pos_right h1x hx0
        _ = x := one_mul x
        _ < 1 := hx1
    have hmul_half : (1 - x) * x * (x + 1) * (1 / 2 : ℝ) < (x + 1) / 2 := by
      have hx1pos : 0 < x + 1 := by linarith
      have hlt : (1 - x) * x * (x + 1) < 1 * (x + 1) := mul_lt_mul_of_pos_right hprod hx1pos
      linarith
    calc ‖((x : ℂ) - 1) * (x : ℂ) * ((x : ℂ) + 1) * emIntegral (x : ℂ)‖
        = ‖((x : ℂ) - 1) * (x : ℂ) * ((x : ℂ) + 1)‖ * ‖emIntegral (x : ℂ)‖ := norm_mul _ _
      _ ≤ ((1 - x) * x * (x + 1)) * (1 / 2 : ℝ) := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left hnorm_em (by positivity)
      _ < (x + 1) / 2 := hmul_half
  have hne0 : zetaMulSubOne (x : ℂ) ≠ 0 := by
    intro h0
    rw [hem] at h0
    have heq : (1 : ℂ) + (1 / 2 : ℂ) * ((x : ℂ) - 1) =
        ((x : ℂ) - 1) * (x : ℂ) * ((x : ℂ) + 1) * emIntegral (x : ℂ) :=
      sub_eq_zero.mp h0
    have hnorm_eq := congrArg norm heq
    rw [hmain_norm] at hnorm_eq
    linarith
  intro hz0
  apply hne0
  simp [zetaMulSubOne, hx_ne1, hz0]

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

lemma mem_zetaNontrivialZerosUpTo_iff {T : ℝ} {ρ : ℂ} :
    ρ ∈ zetaNontrivialZerosUpTo T ↔
      riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) ∧ |ρ.im| ≤ T := by
  simp [zetaNontrivialZerosUpTo, nontrivialZerosSet]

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

lemma zetaMulSubOne_eq_zero_iff {z : ℂ} :
    zetaMulSubOne z = 0 ↔ z ≠ 1 ∧ riemannZeta z = 0 := by
  by_cases hz : z = 1
  · subst hz
    simp [zetaMulSubOne]
  · simp [zetaMulSubOne, hz, sub_ne_zero.mpr hz]

lemma analyticOrderAt_zetaMulSubOne_ne_top (z : ℂ) :
    analyticOrderAt zetaMulSubOne z ≠ ⊤ := by
  have h2_ne_top : analyticOrderAt zetaMulSubOne (2 : ℂ) ≠ ⊤ := by
    rw [(analyticOnNhd_zetaMulSubOne (2 : ℂ) (Set.mem_univ _)).analyticOrderAt_eq_zero.2
      (by simpa using zetaMulSubOne_two_add_I_mul_ne_zero 0)]
    exact ENat.natCast_ne_top 0
  exact analyticOnNhd_zetaMulSubOne.analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _) h2_ne_top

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

lemma analyticOrderNatAt_zetaMulSubOne_eq_zetaZeroMult {z : ℂ} (hz : z ≠ 1) :
    analyticOrderNatAt zetaMulSubOne z = zetaZeroMult z := by
  simp [zetaZeroMult, analyticOrderNatAt, analyticOrderAt_zetaMulSubOne_eq_riemannZeta hz]

/-!
### Section 2: Extended Euler–Maclaurin bound and unconditional zero-count bounds
-/

/-- Extension of `norm_emIntegral_le` down to `Re(z) ≥ -7/8`. -/
theorem norm_emIntegral_le_one_of_re_ge_neg_seven_eighths {z : ℂ}
    (hz : -(7 / 8 : ℝ) ≤ z.re) : ‖emIntegral z‖ ≤ 1 := by
  have hz' : -1 < z.re := by linarith
  have hle1 : ‖emIntegral z‖ ≤ ∫ u in Set.Ioi (1 : ℝ), ‖(P2 u : ℂ) * (u : ℂ) ^ (-(z + 2))‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hint_dom : IntegrableOn (fun u : ℝ => (1 / 8 : ℝ) * u ^ (-(z.re + 2))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(z.re + 2) < -1) zero_lt_one).const_mul (1 / 8)
  have hle2 : ∫ u in Set.Ioi (1 : ℝ), ‖(P2 u : ℂ) * (u : ℂ) ^ (-(z + 2))‖ ≤
      ∫ u in Set.Ioi (1 : ℝ), (1 / 8 : ℝ) * u ^ (-(z.re + 2)) := by
    refine MeasureTheory.setIntegral_mono_on (integrableOn_P2_mul_cpow hz').norm hint_dom
      measurableSet_Ioi (fun u hu => ?_)
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
      show (-(z + 2)).re = -(z.re + 2) by simp]
    exact mul_le_mul_of_nonneg_right (abs_P2_le u) (Real.rpow_nonneg hu_pos.le _)
  have heval : ∫ u in Set.Ioi (1 : ℝ), (1 / 8 : ℝ) * u ^ (-(z.re + 2)) =
      (1 / 8 : ℝ) * (z.re + 1)⁻¹ := by
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith : -(z.re + 2) < -1) zero_lt_one, Real.one_rpow]
    have hnz : z.re + 1 ≠ 0 := by linarith
    have hnz2 : -(z.re + 2) + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hinv_le : (z.re + 1)⁻¹ ≤ 8 := by
    have hpos : (0 : ℝ) < 1 / 8 := by norm_num
    have hge : (1 / 8 : ℝ) ≤ z.re + 1 := by linarith
    calc (z.re + 1)⁻¹ ≤ (1 / 8 : ℝ)⁻¹ := inv_anti₀ hpos hge
      _ = 8 := by norm_num
  calc ‖emIntegral z‖
      ≤ ∫ u in Set.Ioi (1 : ℝ), (1 / 8 : ℝ) * u ^ (-(z.re + 2)) := le_trans hle1 hle2
    _ = (1 / 8 : ℝ) * (z.re + 1)⁻¹ := heval
    _ ≤ (1 / 8 : ℝ) * 8 := by gcongr
    _ = 1 := by norm_num

/-- Polynomial-in-`|Im(z)|` upper bound on `‖zetaMulSubOne z‖` for `-7/8 ≤ Re(z) ≤ 5`. -/
theorem norm_zetaMulSubOne_le_im_add_six_cube {z : ℂ}
    (hz1 : -(7 / 8 : ℝ) ≤ z.re) (hz2 : z.re ≤ 5) :
    ‖zetaMulSubOne z‖ ≤ (|z.im| + 6) ^ 3 := by
  have hz' : -1 < z.re := by linarith
  have htri1 : ‖1 + (1 / 2 : ℂ) * (z - 1) - (z - 1) * z * (z + 1) * emIntegral z‖ ≤
      ‖1 + (1 / 2 : ℂ) * (z - 1)‖ + ‖(z - 1) * z * (z + 1) * emIntegral z‖ :=
    norm_sub_le _ _
  have htri2 : ‖1 + (1 / 2 : ℂ) * (z - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖(1 / 2 : ℂ) * (z - 1)‖ :=
    norm_add_le _ _
  have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have htail : ‖(z - 1) * z * (z + 1) * emIntegral z‖ ≤ ‖z - 1‖ * ‖z‖ * ‖z + 1‖ := by
    calc ‖(z - 1) * z * (z + 1) * emIntegral z‖
        = ‖z - 1‖ * ‖z‖ * ‖z + 1‖ * ‖emIntegral z‖ := by simp only [norm_mul]
      _ ≤ ‖z - 1‖ * ‖z‖ * ‖z + 1‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_emIntegral_le_one_of_re_ge_neg_seven_eighths hz1)
            (by positivity)
      _ = ‖z - 1‖ * ‖z‖ * ‖z + 1‖ := mul_one _
  have hbase : ‖zetaMulSubOne z‖ ≤ 1 + (1 / 2 : ℝ) * ‖z - 1‖ + ‖z - 1‖ * ‖z‖ * ‖z + 1‖ := by
    rw [eulerMaclaurin_zetaMulSubOne hz']
    change ‖1 + (1 / 2 : ℂ) * (z - 1) - (z - 1) * z * (z + 1) * emIntegral z‖ ≤ _
    have hadd : ‖(1 : ℂ) + (1 / 2 : ℂ) * (z - 1)‖ ≤ 1 + (1 / 2 : ℝ) * ‖z - 1‖ := by
      simpa [norm_mul, h12] using htri2
    linarith
  have hz_re_abs : |z.re| ≤ 5 := abs_le.2 ⟨by linarith, hz2⟩
  have hzm1_re_abs : |z.re - 1| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have hzp1_re_abs : |z.re + 1| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
  have hn_zm1 : ‖z - 1‖ ≤ |z.im| + 4 := by
    have htri := norm_le_abs_re_add_abs_im (z - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at htri
    linarith
  have hn_z : ‖z‖ ≤ |z.im| + 5 := by
    have htri := norm_le_abs_re_add_abs_im z
    linarith
  have hn_zp1 : ‖z + 1‖ ≤ |z.im| + 6 := by
    have htri := norm_le_abs_re_add_abs_im (z + 1)
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at htri
    linarith
  have hprod : ‖z - 1‖ * ‖z‖ * ‖z + 1‖ ≤ (|z.im| + 4) * (|z.im| + 5) * (|z.im| + 6) := by
    have h1 : ‖z - 1‖ * ‖z‖ ≤ (|z.im| + 4) * (|z.im| + 5) :=
      mul_le_mul hn_zm1 hn_z (norm_nonneg _) (by positivity)
    exact mul_le_mul h1 hn_zp1 (norm_nonneg _) (by positivity)
  have hpoly : 1 + (1 / 2 : ℝ) * (|z.im| + 4) + (|z.im| + 4) * (|z.im| + 5) * (|z.im| + 6) ≤
      (|z.im| + 6) ^ 3 := by
    have hdiff : (|z.im| + 6) ^ 3 -
        (1 + (1 / 2 : ℝ) * (|z.im| + 4) + (|z.im| + 4) * (|z.im| + 5) * (|z.im| + 6)) =
        3 * |z.im| ^ 2 + (67 / 2 : ℝ) * |z.im| + 93 := by ring
    linarith [sq_nonneg |z.im|, abs_nonneg z.im]
  calc ‖zetaMulSubOne z‖
      ≤ 1 + (1 / 2 : ℝ) * ‖z - 1‖ + ‖z - 1‖ * ‖z‖ * ‖z + 1‖ := hbase
    _ ≤ 1 + (1 / 2 : ℝ) * (|z.im| + 4) + (|z.im| + 4) * (|z.im| + 5) * (|z.im| + 6) := by
        linarith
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

/-- Helper: relate a finite sum of `zetaZeroMult ρ` over nontrivial zeros in `closedBall c r`
    to the divisor sum of `zetaMulSubOne` on `closedBall c r`. -/
private lemma sum_zetaZeroMult_le_divisor_closedBall {c : ℂ} {r : ℝ}
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ ∈ Metric.closedBall c r ∧ riemannZeta ρ = 0 ∧
      (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1))) :
    (∑ ρ ∈ S, (zetaZeroMult ρ : ℝ)) ≤
      ∑ᶠ u, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c r) u : ℝ) := by
  have hfin : (fun u => (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c r) u : ℝ)).HasFiniteSupport := by
    refine ((MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c r)).finiteSupport
      (isCompact_closedBall c r)).subset (fun u hu => ?_)
    intro h0
    apply hu
    simp [h0]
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

/-- **Goal 1**: Unconditional local zero count in unit imaginary-part strips `[t - 1, t + 1]`. -/
theorem local_zero_count_bound :
    ∃ B > 0, ∀ t : ℝ,
      (∑ ρ ∈ (zetaNontrivialZerosUpTo (|t| + 1)).filter (fun ρ => t - 1 ≤ ρ.im ∧ ρ.im ≤ t + 1),
        (zetaZeroMult ρ : ℝ)) ≤ B * Real.log (|t| + 10) := by
  refine ⟨4 / Real.log ((11 / 4 : ℝ) / (9 / 4 : ℝ)), ?_, fun t => ?_⟩
  · have hpos : 0 < Real.log ((11 / 4 : ℝ) / (9 / 4 : ℝ)) :=
      Real.log_pos (by norm_num)
    positivity
  · let S := (zetaNontrivialZerosUpTo (|t| + 1)).filter (fun ρ => t - 1 ≤ ρ.im ∧ ρ.im ≤ t + 1)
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
    exact le_trans h1 h2

/-- Local zero count inside `closedBall (2 + I * t) (11 / 4)` using outer radius `23 / 8`. -/
theorem local_zero_count_closedBall_bound :
    ∃ B₀ > 0, ∀ t : ℝ,
      ∑ᶠ u, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall (2 + Complex.I * t) (11 / 4 : ℝ)) u : ℝ) ≤
        B₀ * Real.log (|t| + 10) := by
  refine ⟨4 / Real.log ((23 / 8 : ℝ) / (11 / 4 : ℝ)), ?_, fun t => ?_⟩
  · have hpos : 0 < Real.log ((23 / 8 : ℝ) / (11 / 4 : ℝ)) :=
      Real.log_pos (by norm_num)
    positivity
  · exact sum_divisor_zetaMulSubOne_closedBall_le (r := 11 / 4) (R := 23 / 8)
      (by norm_num) (by norm_num) (by norm_num) t

private lemma sum_biUnion_le_of_nonneg {α β : Type*} (s : Finset α) (f : α → Finset β)
    (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    (∑ b ∈ s.biUnion f, g b) ≤ ∑ a ∈ s, ∑ b ∈ f a, g b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := g)
    have hinter : 0 ≤ ∑ b ∈ f a ∩ s.biUnion f, g b := Finset.sum_nonneg (fun b _ => hg b)
    linarith

/-- **Goal 2**: Unconditional global Riemann–von Mangoldt upper bound `N(T) ≤ A * T * log T`. -/
theorem zero_count_bound_unconditional :
    ∃ A > 0, ∀ T : ℝ, 2 ≤ T →
      (∑ ρ ∈ (zetaNontrivialZerosUpTo T).filter (fun ρ => 0 < ρ.im),
        (zetaZeroMult ρ : ℝ)) ≤ A * T * Real.log T := by
  obtain ⟨B, hB_pos, hB⟩ := local_zero_count_bound
  refine ⟨8 * B, by positivity, fun T hT => ?_⟩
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
        ∑ _k ∈ Finset.range (N + 1), B * Real.log ((N : ℝ) + 10) := by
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
        ≤ B * Real.log (|(k : ℝ)| + 10) := hB (k : ℝ)
      _ ≤ B * Real.log ((N : ℝ) + 10) := by gcongr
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
      (∑ _k ∈ Finset.range (N + 1), B * Real.log ((N : ℝ) + 10)) =
        ((N : ℝ) + 1) * (B * Real.log ((N : ℝ) + 10)) := by
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (∑ ρ ∈ S, (zetaZeroMult ρ : ℝ))
      ≤ ∑ ρ ∈ cover, (zetaZeroMult ρ : ℝ) := hsum_sub
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          ∑ ρ ∈ (zetaNontrivialZerosUpTo (|(k : ℝ)| + 1)).filter
            (fun ρ => (k : ℝ) - 1 ≤ ρ.im ∧ ρ.im ≤ (k : ℝ) + 1),
            (zetaZeroMult ρ : ℝ) := hsum_biUnion
    _ ≤ ∑ _k ∈ Finset.range (N + 1), B * Real.log ((N : ℝ) + 10) := hsum_local
    _ = ((N : ℝ) + 1) * (B * Real.log ((N : ℝ) + 10)) := hconst_sum
    _ ≤ (2 * T) * (B * (4 * Real.log T)) := by
        exact mul_le_mul hN1_le (mul_le_mul_of_nonneg_left hlog_T hB_pos.le)
          (mul_nonneg hB_pos.le hlogN_nn) (by positivity)
    _ = 8 * B * T * Real.log T := by ring

/-!
### Section 3: Local Blaschke / canonical decomposition representation for `logDeriv ζ`
-/

private lemma logDeriv_zetaMulSubOne_eq {s : ℂ} (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    logDeriv zetaMulSubOne s = logDeriv riemannZeta s + (s - 1)⁻¹ := by
  have hev : zetaMulSubOne =ᶠ[𝓝 s] (fun w : ℂ => (w - 1) * riemannZeta w) := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
    simp [zetaMulSubOne, hw]
  have h1 : logDeriv zetaMulSubOne s = logDeriv (fun w : ℂ => (w - 1) * riemannZeta w) s :=
    (logDeriv_congr_nhds hev).eq_of_nhds
  rw [h1]
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hd_sub : DifferentiableAt ℂ (fun w : ℂ => w - 1) s :=
    differentiableAt_id.sub (differentiableAt_const 1)
  have hd_zeta : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hmul := logDeriv_fun_mul (x := s) hsub_ne hζ hd_sub hd_zeta
  have hld_sub : logDeriv (fun w : ℂ => w - 1) s = (s - 1)⁻¹ := by
    rw [logDeriv_apply]
    have hd : deriv (fun w : ℂ => w - 1) s = 1 := by
      simp
    rw [hd, one_div]
  rw [hmul, hld_sub, add_comm]

private lemma logDeriv_canonicalFactor_eq {R : ℝ} (hR : 0 < R) {u z : ℂ}
    (hu : u ∈ Metric.ball 0 R) (hz : z ∈ Metric.closedBall 0 R) (hzu : z ≠ u) :
    logDeriv (Complex.canonicalFactor R u) z =
      -(starRingEnd ℂ u) / ((R : ℂ) ^ 2 - starRingEnd ℂ u * z) - (z - u)⁻¹ := by
  have hnum_ne : (R : ℂ) ^ 2 - starRingEnd ℂ u * z ≠ 0 := by
    simp only [Metric.mem_ball, dist_zero_right, Metric.mem_closedBall] at hu hz
    intro h0
    have heq : (R : ℂ) ^ 2 = starRingEnd ℂ u * z := sub_eq_zero.mp h0
    have hnorm := congrArg norm heq
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hnorm
    have hlt : ‖u‖ * ‖z‖ < R * R := by
      calc ‖u‖ * ‖z‖ ≤ ‖u‖ * R := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
        _ < R * R := mul_lt_mul_of_pos_right hu hR
    rw [sq] at hnorm
    linarith
  have hden_ne : (R : ℂ) * (z - u) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (sub_ne_zero.mpr hzu)
  have hdiv : Complex.canonicalFactor R u =
      (fun w => (R : ℂ) ^ 2 - starRingEnd ℂ u * w) / (fun w => (R : ℂ) * (w - u)) := rfl
  rw [hdiv, logDeriv_div z hnum_ne hden_ne (by fun_prop) (by fun_prop)]
  rw [logDeriv_const_mul z (R : ℂ) (Complex.ofReal_ne_zero.mpr hR.ne')]
  have hd_num : deriv (fun w : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ u * w) z = -starRingEnd ℂ u := by
    have h : HasDerivAt (fun w : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ u * w) (-starRingEnd ℂ u) z := by
      have := ((hasDerivAt_id z).const_mul (starRingEnd ℂ u)).const_sub ((R : ℂ) ^ 2)
      simpa using this
    exact h.deriv
  have hd_den : deriv (fun w : ℂ => w - u) z = 1 := by
    simp
  simp only [logDeriv_apply, hd_num, hd_den, one_div]

/-- Helper: divisor translation for `f w = g (c + w)`. -/
private lemma divisor_fun_add_const {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (u : ℂ) :
    MeromorphicOn.divisor (fun w => g (c + w)) (Metric.closedBall 0 r) u =
      MeromorphicOn.divisor g (Metric.closedBall c r) (c + u) := by
  have h3 := MeromorphicOn.divisor_fun_comp_add_const_eq_divisor
    (U := Metric.closedBall (0 : ℂ) r) (c := c) (x := c + u) (f := g)
  have hset : Metric.closedBall (0 : ℂ) r + ({c} : Set ℂ) = Metric.closedBall c r := by
    ext y
    simp only [Set.mem_add, Set.mem_singleton_iff, Metric.mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨w, hw, z, rfl, rfl⟩
      simpa [add_sub_cancel_right] using hw
    · intro hy
      exact ⟨y - c, by simpa using hy, c, rfl, by ring⟩
  rw [hset] at h3
  have hsub : c + u - c = u := by ring
  rw [hsub] at h3
  simpa only [add_comm c] using h3

/-- Helper: divisor translation on `ball 0 r`. -/
private lemma divisor_ball_fun_add_const {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (u : ℂ) :
    MeromorphicOn.divisor (fun w => g (c + w)) (Metric.ball 0 r) u =
      MeromorphicOn.divisor g (Metric.ball c r) (c + u) := by
  have h3 := MeromorphicOn.divisor_fun_comp_add_const_eq_divisor
    (U := Metric.ball (0 : ℂ) r) (c := c) (x := c + u) (f := g)
  have hset : Metric.ball (0 : ℂ) r + ({c} : Set ℂ) = Metric.ball c r := by
    ext y
    simp only [Set.mem_add, Set.mem_singleton_iff, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨w, hw, z, rfl, rfl⟩
      simpa [add_sub_cancel_right] using hw
    · intro hy
      exact ⟨y - c, by simpa using hy, c, rfl, by ring⟩
  rw [hset] at h3
  have hsub : c + u - c = u := by ring
  rw [hsub] at h3
  simpa only [add_comm c] using h3

/-- Analyticity of shifted `zetaMulSubOne` on `ℂ`. -/
private lemma analyticOnNhd_zetaMulSubOne_shift (c : ℂ) :
    AnalyticOnNhd ℂ (fun w => zetaMulSubOne (c + w)) Set.univ := by
  intro w _
  exact (analyticOnNhd_zetaMulSubOne (c + w) (Set.mem_univ _)).comp
    (analyticAt_const.add (analyticAt_id (𝕜 := ℂ) (z := w)))

/-- Helper: divisor sum bounds on open `ball 0 (11/4)` and `sphere 0 (11/4)` from the closed-ball bound. -/
private lemma ecanonical_divisor_bounds (B₀ : ℝ)
    (hB₀ : ∀ t : ℝ, ∑ᶠ v, (MeromorphicOn.divisor zetaMulSubOne
      (Metric.closedBall (2 + Complex.I * t) (11 / 4 : ℝ)) v : ℝ) ≤ B₀ * Real.log (|t| + 10))
    (t : ℝ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) h (11 / 4 : ℝ)) :
    (∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10)) ∧
    (∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10)) := by
  let c : ℂ := 2 + Complex.I * t
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  have hf_ana_univ : AnalyticOnNhd ℂ f Set.univ := analyticOnNhd_zetaMulSubOne_shift c
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
    hf_ana_univ.mono (Set.subset_univ _)
  have hfin_cb : (fun u => (MeromorphicOn.divisor f (Metric.closedBall 0 (11 / 4 : ℝ)) u : ℝ)).HasFiniteSupport := by
    refine ((MeromorphicOn.divisor f (Metric.closedBall 0 (11 / 4 : ℝ))).finiteSupport
      (isCompact_closedBall 0 (11 / 4 : ℝ))).subset (fun u hu => ?_)
    intro h0; apply hu; simp [h0]
  have hdiv_f_closedBall :
      ∑ᶠ u, (MeromorphicOn.divisor f (Metric.closedBall 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10) := by
    have hbi :
        ∑ᶠ u, (MeromorphicOn.divisor f (Metric.closedBall 0 (11 / 4 : ℝ)) u : ℝ) =
          ∑ᶠ v, (MeromorphicOn.divisor zetaMulSubOne (Metric.closedBall c (11 / 4 : ℝ)) v : ℝ) := by
      refine finsum_eq_of_bijective (c + ·) (Equiv.addLeft c).bijective (fun u => ?_)
      dsimp [f]
      rw [divisor_fun_add_const]
    rw [hbi]
    exact hB₀ t
  constructor
  · have hfin_b : (fun u => (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ)).HasFiniteSupport := by
      refine D.meromorphicOn.divisor_ball_support_finite.subset (fun u hu => ?_)
      intro h0; apply hu; dsimp [f, c]; simp [h0]
    refine le_trans (finsum_le_finsum hfin_b hfin_cb (fun u => ?_)) hdiv_f_closedBall
    by_cases hub : u ∈ Metric.ball 0 (11 / 4 : ℝ)
    · have hucb : u ∈ Metric.closedBall 0 (11 / 4 : ℝ) := Metric.ball_subset_closedBall hub
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf_ana.mono Metric.ball_subset_closedBall) hub,
        MeromorphicOn.AnalyticOnNhd.divisor_apply hf_ana hucb]
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem, hub]
      exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_ana u
  · have hfin_s : (fun u => (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ)).HasFiniteSupport := by
      refine ((MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).finiteSupport
        (isCompact_sphere 0 (11 / 4 : ℝ))).subset (fun u hu => ?_)
      intro h0; apply hu; simp [h0]
    refine le_trans (finsum_le_finsum hfin_s hfin_cb (fun u => ?_)) hdiv_f_closedBall
    by_cases hus : u ∈ Metric.sphere 0 (11 / 4 : ℝ)
    · have hucb : u ∈ Metric.closedBall 0 (11 / 4 : ℝ) := Metric.sphere_subset_closedBall hus
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf_ana.mono Metric.sphere_subset_closedBall) hus,
        MeromorphicOn.AnalyticOnNhd.divisor_apply hf_ana hucb]
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hus]
      exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_ana u

/-- Step A: Upper bound on `Real.log ‖h w‖` on `ball 0 (5 / 2)` via Poisson kernel integral. -/
private lemma ecanonical_h_log_upper (B₀ : ℝ) (t : ℝ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) h (11 / 4 : ℝ))
    (hdiv_sphere_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (5 / 2 : ℝ)) :
    Real.log ‖h w‖ ≤ (3 + Real.log 4 * B₀) * Real.log (|t| + 10) := by
  let c : ℂ := 2 + Complex.I * t
  let f : ℂ → ℂ := fun z => zetaMulSubOne (c + z)
  have hR_pos : (0 : ℝ) < (11 / 4 : ℝ) := by norm_num
  have ht10_ge : (10 : ℝ) ≤ |t| + 10 := by linarith [abs_nonneg t]
  have hlog10_pos : 0 < Real.log (|t| + 10) := Real.log_pos (by linarith)
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
    (analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)
  have hwR : w ∈ Metric.ball (0 : ℂ) (11 / 4 : ℝ) := Metric.ball_subset_ball (by norm_num) hw
  have hPJ := Complex.ECanonicalDecomp.circleAverage_poissonKernel_smul_log_norm D hwR
  have hPJ_le : Real.circleAverage (poissonKernel 0 w • (Real.log ‖f ·‖)) 0 (11 / 4 : ℝ) ≤
      3 * Real.log (|t| + 10) := by
    let M : ℝ := (|t| + 10) ^ 3
    have hM_log : Real.log M = 3 * Real.log (|t| + 10) := by
      dsimp [M]; rw [Real.log_pow]; norm_num
    have hpk_cont : ContinuousOn (poissonKernel 0 w) (Metric.sphere (0 : ℂ) |(11 / 4 : ℝ)|) := by
      rw [abs_of_pos hR_pos]
      intro z hz
      have hzw : (z - 0) - (w - 0) ≠ 0 := by
        rw [Metric.mem_sphere, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right] at hwR
        intro h0
        have : z = w := by linear_combination h0
        subst this; linarith
      change ContinuousWithinAt (fun x => poissonKernel 0 w x) (Metric.sphere 0 (11 / 4 : ℝ)) z
      simp_rw [poissonKernel_def]
      refine ContinuousAt.continuousWithinAt ?_
      fun_prop (disch := simpa using hzw)
    have hci_f : CircleIntegrable (fun z => Real.log ‖f z‖) 0 (11 / 4 : ℝ) := by
      have hm : MeromorphicOn f (Metric.sphere (0 : ℂ) |(11 / 4 : ℝ)|) := by
        rw [abs_of_pos hR_pos]
        exact (hf_ana.mono Metric.sphere_subset_closedBall).meromorphicOn
      exact hm.circleIntegrable_log_norm
    have hci1 : CircleIntegrable (poissonKernel 0 w • (fun z => Real.log ‖f z‖)) 0 (11 / 4 : ℝ) :=
      hci_f.continuousOn_smul hpk_cont
    have hci_const : CircleIntegrable (fun _ : ℂ => Real.log M) 0 (11 / 4 : ℝ) :=
      intervalIntegrable_const
    have hci2 : CircleIntegrable (poissonKernel 0 w • (fun _ : ℂ => Real.log M)) 0 (11 / 4 : ℝ) :=
      hci_const.continuousOn_smul hpk_cont
    have hmono := Real.circleAverage_mono hci1 hci2 (fun z hz => ?_)
    · have hharm : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => Real.log M)
          (Metric.closedBall 0 (11 / 4 : ℝ)) :=
        fun _ _ => InnerProductSpace.harmonicAt_const (Real.log M)
      rw [InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hharm hwR] at hmono
      linarith [hM_log]
    · rw [abs_of_pos hR_pos, Metric.mem_sphere, dist_zero_right] at hz
      have hw_norm : ‖w‖ < (11 / 4 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hwR
      have hpk_nn : 0 ≤ poissonKernel 0 w z := by
        rw [poissonKernel_def, sub_zero, sub_zero]
        have hsq : ‖w‖ ^ 2 ≤ (11 / 4 : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg w]) hw_norm.le
        have hnum : 0 ≤ ‖z‖ ^ 2 - ‖w‖ ^ 2 := by rw [hz]; linarith
        exact div_nonneg hnum (sq_nonneg _)
      have hfz_le : ‖f z‖ ≤ M := by
        have hre_sub : |(c + z).re - c.re| ≤ ‖z‖ := by
          simpa [Complex.add_re] using Complex.abs_re_le_norm z
        have hc_re : c.re = 2 := by simp [c]
        have hc_im : c.im = t := by simp [c]
        have hre_bnd := abs_le.1 (le_trans hre_sub hz.le)
        have hz_re1 : -(3 / 4 : ℝ) ≤ (c + z).re := by linarith [hre_bnd.1]
        have hz_re2 : (c + z).re ≤ 5 := by linarith [hre_bnd.2]
        have hz_im : |(c + z).im| + 5 ≤ |t| + 10 := by
          have htri : |(c + z).im| ≤ |z.im| + |c.im| := by
            simpa [Complex.add_im] using (abs_add_le c.im z.im).trans_eq (add_comm _ _)
          have him_z : |z.im| ≤ (11 / 4 : ℝ) := le_trans (Complex.abs_im_le_norm z) hz.le
          rw [hc_im] at htri
          linarith
        have hbd := norm_zetaMulSubOne_le_im_add_five_cube hz_re1 hz_re2
        exact le_trans hbd (pow_le_pow_left₀ (by positivity) hz_im 3)
      have hlog_fz : Real.log ‖f z‖ ≤ Real.log M := by
        by_cases hfz0 : ‖f z‖ = 0
        · rw [hfz0, Real.log_zero, hM_log]; positivity
        · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfz0)) hfz_le
      simp only [Pi.smul_apply', smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hlog_fz hpk_nn
  have hsph_lb : -(Real.log 4 * B₀ * Real.log (|t| + 10)) ≤
      ∑ᶠ u, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) * Real.log ‖w - u‖ := by
    have hfin_s : (fun u => (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ)).HasFiniteSupport := by
      refine ((MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).finiteSupport
        (isCompact_sphere 0 (11 / 4 : ℝ))).subset (fun u hu => ?_)
      intro h0; apply hu; simp [h0]
    have hfin_sm : (fun u => (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) *
        Real.log ‖w - u‖).HasFiniteSupport :=
      hfin_s.subset (fun u hu => by intro h0; apply hu; simp [h0])
    have hfin_mul : (fun u => -(Real.log 4 *
        (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ))).HasFiniteSupport :=
      hfin_s.subset (fun u hu => by intro h0; apply hu; simp [h0])
    have hterm : ∀ u, -(Real.log 4 * (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ)) ≤
        (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) * Real.log ‖w - u‖ := by
      intro u
      by_cases hus : u ∈ Metric.sphere (0 : ℂ) (11 / 4 : ℝ)
      · have hu_norm : ‖u‖ = (11 / 4 : ℝ) := by simpa [Metric.mem_sphere, dist_zero_right] using hus
        have hw_norm : ‖w‖ < (5 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hwu : (1 / 4 : ℝ) ≤ ‖w - u‖ := by
          have htri := norm_sub_norm_le u w
          rw [norm_sub_rev w u]
          linarith
        have hlog_wu : -Real.log 4 ≤ Real.log ‖w - u‖ := by
          rw [show -Real.log 4 = Real.log (1 / 4 : ℝ) by rw [one_div, Real.log_inv]]
          exact Real.log_le_log (by norm_num) hwu
        have hdn : (0 : ℝ) ≤ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) := by
          exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg
            ((analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)) u
        calc -(Real.log 4 * (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ))
            = (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) * (-Real.log 4) := by ring
          _ ≤ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) * Real.log ‖w - u‖ :=
              mul_le_mul_of_nonneg_left hlog_wu hdn
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hus]
        simp
    have hsum_le := finsum_le_finsum hfin_mul hfin_sm hterm
    have hmul_sum :
        ∑ᶠ u, -(Real.log 4 * (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ)) =
          -Real.log 4 * ∑ᶠ u, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) := by
      have hfin_s_set : (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).support.Finite :=
        (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).finiteSupport (isCompact_sphere 0 (11 / 4 : ℝ))
      lift (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).support to Finset ℂ
        using hfin_s_set with ts hts
      have h1 : ∑ᶠ u, -(Real.log 4 * (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ)) =
          ∑ u ∈ ts, -(Real.log 4 * (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ)) := by
        refine finsum_eq_sum_of_support_subset _ (fun u hu => ?_)
        rw [hts]; intro h0; apply hu; simp [h0]
      have h2 : ∑ᶠ u, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) =
          ∑ u ∈ ts, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) := by
        refine finsum_eq_sum_of_support_subset _ (fun u hu => ?_)
        rw [hts]; intro h0; apply hu; simp [h0]
      rw [h1, h2, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [hmul_sum] at hsum_le
    have hl4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hmul_le := mul_le_mul_of_nonneg_left hdiv_sphere_le hl4_pos
    linarith
  linarith

/-- Step B: Absolute bound on `Real.log ‖h 0‖`. -/
private lemma ecanonical_h_log_zero_abs (B₀ : ℝ) (hB₀_pos : 0 < B₀) (t : ℝ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) h (11 / 4 : ℝ))
    (hf0_ord : meromorphicOrderAt (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) 0 = 0)
    (hdiv_ball_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10))
    (hdiv_sphere_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10)) :
    |Real.log ‖h 0‖| ≤ (2 * Real.log (11 / 4) * B₀ + 3) * Real.log (|t| + 10) := by
  let c : ℂ := 2 + Complex.I * t
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  have hR_pos : (0 : ℝ) < (11 / 4 : ℝ) := by norm_num
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
    (analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)
  have hf0_ne : f 0 ≠ 0 := by simpa [f, c] using zetaMulSubOne_two_add_I_mul_ne_zero t
  have hdiv_nonneg : ∀ U u, (0 : ℝ) ≤ (MeromorphicOn.divisor f U u : ℝ) := by
    intro U u
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      ((analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)) u
  have h0_eq := D.log_norm_eq (by simp [hR_pos.le]) hf0_ord hR_pos
  have hfin_b : (fun i => (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ)).HasFiniteSupport := by
    refine D.meromorphicOn.divisor_ball_support_finite.subset (fun u hu => ?_)
    intro h0; apply hu; dsimp [f, c]; simp [h0]
  have hfin_s : (fun i => (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ)).HasFiniteSupport := by
    refine ((MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).finiteSupport
      (isCompact_sphere 0 (11 / 4 : ℝ))).subset (fun u hu => ?_)
    intro h0; apply hu; simp [h0]
  have hterm_b : |∑ᶠ i, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
        Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖| ≤
      Real.log (11 / 4) * B₀ * Real.log (|t| + 10) := by
    have hfin_bm : (fun i => (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
        Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖).HasFiniteSupport :=
      hfin_b.subset (fun i hi => by intro h0; apply hi; simp [h0])
    rw [abs_le]
    have hnonneg : ∀ i, 0 ≤ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
        Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ := by
      intro i
      by_cases hib : i ∈ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support
      · have hi_mem : i ∈ Metric.ball 0 (11 / 4 : ℝ) :=
          (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain hib
        have hi_ne0 : f i = 0 := by
          by_contra hne
          have h0 := (hf_ana i (Metric.ball_subset_closedBall hi_mem)).analyticOrderAt_eq_zero.2 hne
          have hdiv0 : MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i = 0 := by
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf_ana.mono Metric.ball_subset_closedBall) hi_mem, h0]
            simp
          rw [Function.mem_support, hdiv0] at hib
          exact hib rfl
        have hre_lt1 : (c + i).re < 1 := by
          by_contra hge
          have hge' : 1 ≤ (c + i).re := not_lt.1 hge
          have hζ0 : riemannZeta (c + i) = 0 := (zetaMulSubOne_eq_zero_iff.1 hi_ne0).2
          exact riemannZeta_ne_zero_of_one_le_re hge' hζ0
        have hi_re : i.re < -1 := by
          have : c.re = 2 := by simp [c]
          simp only [Complex.add_re] at hre_lt1
          linarith
        have hi_gt1 : 1 < ‖i‖ := by
          have : 1 < |i.re| := by rw [abs_of_neg (by linarith)]; linarith
          exact lt_of_lt_of_le this (Complex.abs_re_le_norm i)
        have hi_ltR : ‖i‖ < (11 / 4 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hi_mem
        have hcf_norm : ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ = (11 / 4 : ℝ) / ‖i‖ := by
          rw [Complex.canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div,
            norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hR_pos.le, norm_neg]
          have hi_pos : 0 < ‖i‖ := by linarith
          field_simp
        have hge1 : 1 ≤ ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ := by
          rw [hcf_norm, one_le_div (by linarith)]
          exact hi_ltR.le
        exact mul_nonneg (hdiv_nonneg _ i) (Real.log_nonneg hge1)
      · have h0 : (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) = 0 := by
          simp [Function.notMem_support.1 hib]
        simp [h0]
    have hle_top : ∀ i, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
        Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ ≤
        Real.log (11 / 4) * (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) := by
      intro i
      by_cases hib : i ∈ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support
      · have hi_mem : i ∈ Metric.ball 0 (11 / 4 : ℝ) :=
          (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain hib
        have hi_ne0 : f i = 0 := by
          by_contra hne
          have h0 := (hf_ana i (Metric.ball_subset_closedBall hi_mem)).analyticOrderAt_eq_zero.2 hne
          have hdiv0 : MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i = 0 := by
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf_ana.mono Metric.ball_subset_closedBall) hi_mem, h0]
            simp
          rw [Function.mem_support, hdiv0] at hib
          exact hib rfl
        have hre_lt1 : (c + i).re < 1 := by
          by_contra hge
          have hge' : 1 ≤ (c + i).re := not_lt.1 hge
          exact riemannZeta_ne_zero_of_one_le_re hge' (zetaMulSubOne_eq_zero_iff.1 hi_ne0).2
        have hi_re : i.re < -1 := by
          have : c.re = 2 := by simp [c]
          simp only [Complex.add_re] at hre_lt1
          linarith
        have hi_gt1 : 1 < ‖i‖ := by
          have : 1 < |i.re| := by rw [abs_of_neg (by linarith)]; linarith
          exact lt_of_lt_of_le this (Complex.abs_re_le_norm i)
        have hcf_norm : ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ = (11 / 4 : ℝ) / ‖i‖ := by
          rw [Complex.canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div,
            norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hR_pos.le, norm_neg]
          have hi_pos : 0 < ‖i‖ := by linarith
          field_simp
        have hcf_le : ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ ≤ 11 / 4 := by
          rw [hcf_norm]
          exact div_le_self hR_pos.le hi_gt1.le
        have hcf_pos : 0 < ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ := by
          rw [hcf_norm]
          exact div_pos hR_pos (by linarith)
        have hlog_le := Real.log_le_log hcf_pos hcf_le
        exact (mul_le_mul_of_nonneg_left hlog_le (hdiv_nonneg _ i)).trans_eq (mul_comm _ _)
      · have h0 : (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) = 0 := by
          simp [Function.notMem_support.1 hib]
        simp [h0]
    constructor
    · have h0_le : 0 ≤ ∑ᶠ i, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
          Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖ :=
        finsum_nonneg hnonneg
      have hpos_prod : 0 ≤ Real.log (11 / 4) * B₀ * Real.log (|t| + 10) := by
        have ht10 : 1 ≤ |t| + 10 := by linarith [abs_nonneg t]
        have hl10 : 0 ≤ Real.log (|t| + 10) := Real.log_nonneg ht10
        have hl11 : 0 ≤ Real.log (11 / 4) := Real.log_nonneg (by norm_num)
        positivity
      linarith
    · have hfin_mul : (fun i => Real.log (11 / 4) *
          (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ)).HasFiniteSupport :=
        hfin_b.subset (fun i hi => by intro h0; apply hi; simp [h0])
      have hs := finsum_le_finsum hfin_bm hfin_mul hle_top
      have hmul_b :
          ∑ᶠ i, Real.log (11 / 4) * (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) =
            Real.log (11 / 4) * ∑ᶠ i, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) := by
        lift (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support to Finset ℂ
          using D.meromorphicOn.divisor_ball_support_finite with tb htb
        have h1 : ∑ᶠ i, Real.log (11 / 4) * (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) =
            ∑ i ∈ tb, Real.log (11 / 4) * (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) := by
          refine finsum_eq_sum_of_support_subset _ (fun i hi => ?_)
          rw [htb]; intro h0; apply hi; simp [h0]
        have h2 : ∑ᶠ i, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) =
            ∑ i ∈ tb, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) := by
          refine finsum_eq_sum_of_support_subset _ (fun i hi => ?_)
          rw [htb]; intro h0; apply hi; simp [h0]
        rw [h1, h2, ← Finset.mul_sum]
      rw [hmul_b] at hs
      have hl11_nn : 0 ≤ Real.log (11 / 4) := Real.log_nonneg (by norm_num)
      have hmul_le := mul_le_mul_of_nonneg_left hdiv_ball_le hl11_nn
      linarith
  have hterm_s : |∑ᶠ i, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) *
        Real.log ‖(0 : ℂ) - i‖| ≤
      Real.log (11 / 4) * B₀ * Real.log (|t| + 10) := by
    have heq_s :
        ∑ᶠ i, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) * Real.log ‖(0 : ℂ) - i‖ =
          Real.log (11 / 4) * ∑ᶠ i, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) := by
      lift (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).support to Finset ℂ
        using divisor_sphere_support_finite with ts hts
      have h1 : ∑ᶠ i, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) *
            Real.log ‖(0 : ℂ) - i‖ =
          ∑ i ∈ ts, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) *
            Real.log ‖(0 : ℂ) - i‖ := by
        refine finsum_eq_sum_of_support_subset _ (fun i hi => ?_)
        rw [hts]; intro h0; apply hi; simp [h0]
      have h2 : ∑ᶠ i, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) =
          ∑ i ∈ ts, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) := by
        refine finsum_eq_sum_of_support_subset _ (fun i hi => ?_)
        rw [hts]; intro h0; apply hi; simp [h0]
      rw [h1, h2, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have his : i ∈ Metric.sphere (0 : ℂ) (11 / 4 : ℝ) :=
        (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).supportWithinDomain
          (by rw [← hts]; exact hi)
      have hi_norm : ‖(0 : ℂ) - i‖ = 11 / 4 := by
        rw [zero_sub, norm_neg]
        simpa [Metric.mem_sphere, dist_zero_right] using his
      rw [hi_norm, mul_comm]
    rw [heq_s, abs_mul, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11 / 4)),
      abs_of_nonneg (finsum_nonneg (fun i => hdiv_nonneg _ i))]
    have hl11_nn : 0 ≤ Real.log (11 / 4) := Real.log_nonneg (by norm_num)
    have hmul_le := mul_le_mul_of_nonneg_left hdiv_sphere_le hl11_nn
    linarith
  have hterm_f0 : |Real.log ‖f 0‖| ≤ 3 * Real.log (|t| + 10) := by
    have hlo : (1 / 4 : ℝ) ≤ ‖f 0‖ := by simpa [f, c] using norm_zetaMulSubOne_two_add_I_mul_ge t
    have hhi : ‖f 0‖ ≤ (|t| + 10) ^ 3 := by
      have h5 := norm_zetaMulSubOne_le_im_add_five_cube (z := c)
        (by norm_num [c]) (by norm_num [c])
      have him5 : |c.im| + 5 ≤ |t| + 10 := by simp [c]; linarith
      change ‖zetaMulSubOne (c + 0)‖ ≤ (|t| + 10) ^ 3
      rw [add_zero]
      exact le_trans h5 (pow_le_pow_left₀ (by positivity) him5 3)
    have hf0_pos : 0 < ‖f 0‖ := lt_of_lt_of_le (by norm_num) hlo
    rw [abs_le]
    constructor
    · have hlog_lo : -Real.log 4 ≤ Real.log ‖f 0‖ := by
        rw [show -Real.log 4 = Real.log (1 / 4 : ℝ) by rw [one_div, Real.log_inv]]
        exact Real.log_le_log (by norm_num) hlo
      have h4_le : (4 : ℝ) ≤ (|t| + 10) ^ 3 := by
        have h1 : (4 : ℝ) ≤ |t| + 10 := by linarith [abs_nonneg t]
        have ht1 : (1 : ℝ) ≤ |t| + 10 := by linarith [abs_nonneg t]
        have h13 : (|t| + 10 : ℝ) ^ 1 ≤ (|t| + 10) ^ 3 := pow_le_pow_right₀ ht1 (by norm_num)
        linarith [pow_one (|t| + 10)]
      have hlog4 : Real.log 4 ≤ 3 * Real.log (|t| + 10) := by
        calc Real.log 4 ≤ Real.log ((|t| + 10) ^ 3) := Real.log_le_log (by norm_num) h4_le
          _ = 3 * Real.log (|t| + 10) := by rw [Real.log_pow]; norm_num
      linarith
    · have hlog_hi : Real.log ‖f 0‖ ≤ Real.log ((|t| + 10) ^ 3) :=
        Real.log_le_log hf0_pos hhi
      rw [Real.log_pow] at hlog_hi
      norm_num at hlog_hi
      exact hlog_hi
  have htrail : meromorphicTrailingCoeffAt f 0 = f 0 :=
    (hf_ana 0 (by simp [hR_pos.le])).meromorphicTrailingCoeffAt_of_ne_zero hf0_ne
  rw [h0_eq, htrail]
  set A := ∑ᶠ i, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) i : ℝ) *
      Real.log ‖Complex.canonicalFactor (11 / 4 : ℝ) i 0‖
  set B_t := ∑ᶠ i, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) i : ℝ) *
      Real.log ‖(0 : ℂ) - i‖
  set C_t := Real.log ‖f 0‖
  have htri1 : |A - B_t + C_t| ≤ |A| + |B_t| + |C_t| := by
    calc |A - B_t + C_t|
        ≤ |A - B_t| + |C_t| := abs_add_le _ _
      _ ≤ (|A| + |B_t|) + |C_t| := by gcongr; exact abs_sub _ _
      _ = |A| + |B_t| + |C_t| := by ring
  have hsum_terms : |A| + |B_t| + |C_t| ≤
      (2 * Real.log (11 / 4) * B₀ + 3) * Real.log (|t| + 10) := by
    linarith [hterm_b, hterm_s, hterm_f0]
  exact le_trans htri1 hsum_terms

/-- Step C: Bound `‖logDeriv h z‖` on `closedBall 0 (9/4)` via Borel-Carathéodory + Cauchy. -/
private lemma ecanonical_logDeriv_h_bound (B₀ : ℝ) (hB₀_pos : 0 < B₀) (t : ℝ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) h (11 / 4 : ℝ))
    (h_log_h_ub : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2 : ℝ),
      Real.log ‖h w‖ ≤ (3 + Real.log 4 * B₀) * Real.log (|t| + 10))
    (h_log_h0_abs : |Real.log ‖h 0‖| ≤ (2 * Real.log (11 / 4) * B₀ + 3) * Real.log (|t| + 10))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) (9 / 4 : ℝ)) :
    ‖logDeriv h z‖ ≤
      304 * ((3 + Real.log 4 * B₀) + (2 * Real.log (11 / 4) * B₀ + 3)) * Real.log (|t| + 10) := by
  have hR_pos : (0 : ℝ) < (11 / 4 : ℝ) := by norm_num
  have hr₁_pos : (0 : ℝ) < (5 / 2 : ℝ) := by norm_num
  have ht10_ge : (10 : ℝ) ≤ |t| + 10 := by linarith [abs_nonneg t]
  have hlog10_pos : 0 < Real.log (|t| + 10) := Real.log_pos (by linarith)
  have hlogh_diff : DifferentiableOn ℂ (logDeriv h) (Metric.ball 0 (11 / 4 : ℝ)) := by
    intro w hw
    have hana_w : AnalyticAt ℂ h w := D.analyticOnNhd w (Metric.ball_subset_closedBall hw)
    have hne_w : h w ≠ 0 := D.ne_zero w (Metric.ball_subset_closedBall hw)
    exact ((hana_w.deriv.differentiableAt).div hana_w.differentiableAt hne_w).differentiableWithinAt
  obtain ⟨L, hL⟩ := hlogh_diff.isExactOn_ball
  let L₁ : ℂ → ℂ := fun w => L w - L 0
  have hL₁_0 : L₁ 0 = 0 := by simp [L₁]
  have hL₁_deriv : ∀ w ∈ Metric.ball (0 : ℂ) (11 / 4 : ℝ), HasDerivAt L₁ (logDeriv h w) w := by
    intro w hw
    simpa [L₁] using (hL w hw).sub_const (L 0)
  have h_const_prod : ∀ w ∈ Metric.ball (0 : ℂ) (11 / 4 : ℝ),
      h w * Complex.exp (-L₁ w) = h 0 := by
    let g : ℂ → ℂ := fun w => h w * Complex.exp (-L₁ w)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (11 / 4 : ℝ)) := by
      intro w hw
      have hdw := (D.analyticOnNhd w (Metric.ball_subset_closedBall hw)).differentiableAt
      have hdl := (hL₁_deriv w hw).differentiableAt
      exact (hdw.mul (hdl.neg.cexp)).differentiableWithinAt
    have hg_deriv0 : Set.EqOn (deriv g) 0 (Metric.ball 0 (11 / 4 : ℝ)) := by
      intro w hw
      have hdh := (D.analyticOnNhd w (Metric.ball_subset_closedBall hw)).differentiableAt.hasDerivAt
      have hdg' : HasDerivAt (fun x => h x * Complex.exp (-L₁ x))
          (deriv h w * Complex.exp (-L₁ w) +
            h w * (Complex.exp (-L₁ w) * -(logDeriv h w))) w := by
        simpa only [Pi.neg_apply] using hdh.fun_mul (hL₁_deriv w hw).neg.cexp
      change deriv (fun x => h x * Complex.exp (-L₁ x)) w = 0
      rw [hdg'.deriv]
      have hne_w : h w ≠ 0 := D.ne_zero w (Metric.ball_subset_closedBall hw)
      simp only [logDeriv_apply]
      field_simp [hne_w]
      ring
    obtain ⟨a, ha⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball 0 (11 / 4 : ℝ)).isPreconnected hg_diff hg_deriv0
    intro w hw
    have hw_a := ha w hw
    have h0_a := ha (0 : ℂ) (@Metric.mem_ball_self ℂ _ 0 (11 / 4 : ℝ) hR_pos)
    have hg0 : g 0 = h 0 := by simp [g, hL₁_0]
    change g w = h 0
    rw [hw_a, ← h0_a, hg0]
  have hL₁_re_eq : ∀ w ∈ Metric.ball (0 : ℂ) (11 / 4 : ℝ),
      (L₁ w).re = Real.log ‖h w‖ - Real.log ‖h 0‖ := by
    intro w hw
    have heq := congrArg norm (h_const_prod w hw)
    rw [norm_mul, Complex.norm_exp, Complex.neg_re] at heq
    have hhw_pos : 0 < ‖h w‖ := norm_pos_iff.mpr (D.ne_zero w (Metric.ball_subset_closedBall hw))
    have hlog := congrArg Real.log heq
    rw [Real.log_mul hhw_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith
  let C_L : ℝ := (3 + Real.log 4 * B₀) + (2 * Real.log (11 / 4) * B₀ + 3)
  let M_L : ℝ := C_L * Real.log (|t| + 10)
  have hM_L_pos : 0 < M_L := by
    have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hl11 : 0 < Real.log (11 / 4) := Real.log_pos (by norm_num)
    dsimp [M_L, C_L]
    positivity
  have hL₁_re_le : Set.MapsTo L₁ (Metric.ball 0 (5 / 2 : ℝ)) {w : ℂ | w.re ≤ M_L} := by
    intro w hw
    have hwR : w ∈ Metric.ball 0 (11 / 4 : ℝ) := Metric.ball_subset_ball (by norm_num) hw
    rw [Set.mem_ofPred_eq, hL₁_re_eq w hwR]
    have h1 := h_log_h_ub w hw
    have h2 := (abs_le.1 h_log_h0_abs).1
    have hsub : Real.log ‖h w‖ - Real.log ‖h 0‖ ≤ C_L * Real.log (|t| + 10) := by
      dsimp [C_L]; linarith
    simpa [M_L] using hsub
  have hL₁_diff_r₁ : DifferentiableOn ℂ L₁ (Metric.ball 0 (5 / 2 : ℝ)) := by
    intro w hw
    exact (hL₁_deriv w (Metric.ball_subset_ball (by norm_num) hw)).differentiableAt.differentiableWithinAt
  have hL₁_norm_bound : ∀ w ∈ Metric.closedBall (0 : ℂ) (19 / 8 : ℝ), ‖L₁ w‖ ≤ 38 * M_L := by
    intro w hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) (5 / 2 : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hbc := Complex.borelCaratheodory_zero hM_L_pos hL₁_diff_r₁ hL₁_re_le hr₁_pos hw_ball hL₁_0
    have hw_le : ‖w‖ ≤ 19 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hden_ge : (1 / 8 : ℝ) ≤ (5 / 2 : ℝ) - ‖w‖ := by linarith
    calc ‖L₁ w‖ ≤ 2 * M_L * ‖w‖ / ((5 / 2 : ℝ) - ‖w‖) := hbc
      _ ≤ 2 * M_L * (19 / 8) / (1 / 8) := by gcongr
      _ = 38 * M_L := by ring
  have hz_norm : ‖z‖ ≤ 9 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hsub_ball : Metric.closedBall z (1 / 8 : ℝ) ⊆ Metric.ball 0 (5 / 2 : ℝ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right]
    have htri := norm_le_norm_sub_add w z
    linarith
  have hd_ball : DiffContOnCl ℂ L₁ (Metric.ball z (1 / 8 : ℝ)) := by
    have hdiff_cb : DifferentiableOn ℂ L₁ (Metric.closedBall z (1 / 8 : ℝ)) :=
      hL₁_diff_r₁.mono hsub_ball
    refine ⟨hdiff_cb.mono Metric.ball_subset_closedBall, ?_⟩
    exact hdiff_cb.continuousOn.mono (by rw [closure_ball z (by norm_num)])
  have h_sph : ∀ w ∈ Metric.sphere z (1 / 8 : ℝ), ‖L₁ w‖ ≤ 38 * M_L := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    apply hL₁_norm_bound
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_le_norm_sub_add w z
    linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 8) hd_ball h_sph
  have hzR : z ∈ Metric.ball 0 (11 / 4 : ℝ) :=
    Metric.ball_subset_ball (by norm_num) (hsub_ball (Metric.mem_closedBall_self (by norm_num)))
  rw [(hL₁_deriv z hzR).deriv] at hcauchy
  calc ‖logDeriv h z‖ ≤ (38 * M_L) / (1 / 8) := hcauchy
    _ = 304 * C_L * Real.log (|t| + 10) := by dsimp [M_L]; ring

/-- Step D: Assemble local Blaschke-canonical decomposition approximation at `s ∈ closedBall c (9/4)`. -/
private lemma ecanonical_logDeriv_approx_step (B₀ : ℝ) (t : ℝ) {h : ℂ → ℂ}
    (D : Complex.ECanonicalDecomp (fun w => zetaMulSubOne ((2 + Complex.I * t) + w)) h (11 / 4 : ℝ))
    (hdiv_ball_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10))
    (hdiv_sphere_le :
      ∑ᶠ u, (MeromorphicOn.divisor (fun w => zetaMulSubOne ((2 + Complex.I * t) + w))
        (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) ≤ B₀ * Real.log (|t| + 10))
    {C_logh : ℝ}
    (h_logDeriv_h_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) (9 / 4 : ℝ),
      ‖logDeriv h z‖ ≤ C_logh * Real.log (|t| + 10))
    {s : ℂ} (hs : s ∈ Metric.closedBall (2 + Complex.I * t) (9 / 4 : ℝ))
    (hζ_ne : riemannZeta s ≠ 0) (hs1 : s ≠ 1) :
    ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)‖ ≤
      (4 * B₀ + C_logh) * Real.log (|t| + 10) := by
  let c : ℂ := 2 + Complex.I * t
  let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
  have hR_pos : (0 : ℝ) < (11 / 4 : ℝ) := by norm_num
  have hf_ana_univ : AnalyticOnNhd ℂ f Set.univ := analyticOnNhd_zetaMulSubOne_shift c
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
    hf_ana_univ.mono (Set.subset_univ _)
  have hdiv_nonneg : ∀ U u, (0 : ℝ) ≤ (MeromorphicOn.divisor f U u : ℝ) := by
    intro U u
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf_ana_univ.mono (Set.subset_univ _)) u
  let z : ℂ := s - c
  have hz_cb0 : z ∈ Metric.closedBall (0 : ℂ) (9 / 4 : ℝ) := by
    simpa [z, Metric.mem_closedBall, dist_eq_norm] using hs
  have hz_ballR : z ∈ Metric.ball (0 : ℂ) (11 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz_cb0
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hcz : c + z = s := by simp [z]
  have hfz_ne : f z ≠ 0 := by
    dsimp [f]; rw [hcz, zetaMulSubOne_eq_zero_iff]
    exact fun h => hζ_ne h.2
  have hld_f : logDeriv f z = logDeriv riemannZeta s + (s - 1)⁻¹ := by
    have hcomp : logDeriv f z = logDeriv zetaMulSubOne s := by
      have h1 : f = zetaMulSubOne ∘ (fun w => c + w) := rfl
      have hcomp_eq := logDeriv_comp (f := zetaMulSubOne) (g := fun w => c + w) (x := z)
        (analyticOnNhd_zetaMulSubOne _ (Set.mem_univ _)).differentiableAt
        ((differentiableAt_const _).add differentiableAt_id)
      have hd : deriv (fun w : ℂ => c + w) z = 1 := by simp
      rw [h1, hcomp_eq, hd, mul_one, hcz]
    rw [hcomp, logDeriv_zetaMulSubOne_eq hs1 hζ_ne]
  lift (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support to Finset ℂ
    using D.meromorphicOn.divisor_ball_support_finite with t_b ht_b
  lift (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).support to Finset ℂ
    using divisor_sphere_support_finite with t_s ht_s
  let P : ℂ → ℂ := fun w =>
    ((∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
        (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) *
      (∏ u ∈ t_s, (w - u) ^ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u))) * h w
  have hz_not_tb : z ∉ t_b := by
    intro hmem
    have hsup : z ∈ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support := by
      rw [← ht_b]; exact Finset.mem_coe.mpr hmem
    have h0 : analyticOrderAt f z = 0 :=
      (hf_ana z (Metric.ball_subset_closedBall hz_ballR)).analyticOrderAt_eq_zero.2 hfz_ne
    have hdiv0 : MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) z = 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf_ana.mono Metric.ball_subset_closedBall) hz_ballR, h0]
      simp
    rw [Function.mem_support, hdiv0] at hsup
    exact hsup rfl
  have hz_not_ts : z ∉ t_s := by
    intro hmem
    have hsup : z ∈ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).support := by
      rw [← ht_s]; exact Finset.mem_coe.mpr hmem
    have hzu := (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).supportWithinDomain hsup
    rw [Metric.mem_sphere, dist_zero_right] at hzu
    rw [Metric.mem_closedBall, dist_zero_right] at hz_cb0
    linarith
  have hev_fP : f =ᶠ[𝓝 z] P := by
    have hcod : f =ᶠ[codiscreteWithin (Metric.closedBall 0 (11 / 4 : ℝ))] P := by
      filter_upwards [D.eventuallyEq] with w hw
      have hw_f : f w = ((∏ᶠ u, (Complex.canonicalFactor (11 / 4 : ℝ) u) ^
          (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) *
          Function.factorizedRational (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)))) w • h w :=
        hw
      dsimp [P]
      rw [hw_f]
      simp only [smul_eq_mul, Pi.mul_apply]
      congr 1
      rw [Function.factorizedRational]
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := t_b),
        finprod_eq_prod_of_mulSupport_subset _ (s := t_s)]
      · rw [Finset.prod_apply, Finset.prod_apply]; rfl
      · intro u hu
        rw [ht_s, Function.mem_support]
        intro h0
        simp [Function.mem_mulSupport, h0] at hu
      · intro u hu
        rw [ht_b, Function.mem_support]
        intro h0
        simp [Function.mem_mulSupport, h0] at hu
    have hnhdsNE : f =ᶠ[𝓝[≠] z] P := by
      have hball_mem : Metric.ball (0 : ℂ) (11 / 4 : ℝ) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz_ballR
      have hcod_ne := mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hcod z
        (Metric.ball_subset_closedBall hz_ballR)
      filter_upwards [hcod_ne, nhdsWithin_le_nhds hball_mem] with w hw1 hw2
      exact hw1.resolve_right (not_not_intro (Metric.ball_subset_closedBall hw2))
    have hf_cont : ContinuousAt f z := (hf_ana z (Metric.ball_subset_closedBall hz_ballR)).continuousAt
    have hP_cont : ContinuousAt P z := by
      have hprod_cont : ∀ (s : Finset ℂ) (g : ℂ → ℂ → ℂ),
          (∀ u ∈ s, ContinuousAt (g u) z) → ContinuousAt (fun w => ∏ u ∈ s, g u w) z := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simp [continuousAt_const]
        | @insert u s hu ih =>
          simp_rw [Finset.prod_insert hu]
          exact (hg u (Finset.mem_insert_self u s)).mul
            (ih (fun v hv => hg v (Finset.mem_insert_of_mem hv)))
      have h1 : ContinuousAt (fun w => ∏ u ∈ t_b,
          (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
            (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) z := by
        refine hprod_cont t_b _ (fun u hu => ?_)
        have hzu : z ≠ u := fun h => hz_not_tb (by subst h; exact hu)
        have hu_b : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
          (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain
            (by rw [← ht_b]; exact hu)
        have hcf_ana := Complex.analyticOnNhd_canonicalFactor (11 / 4 : ℝ) u z hzu
        have hcf_ne := Complex.canonicalFactor_ne_zero hu_b (Metric.ball_subset_closedBall hz_ballR) hzu
        exact hcf_ana.continuousAt.zpow₀ _ (Or.inl hcf_ne)
      have h2 : ContinuousAt (fun w => ∏ u ∈ t_s,
          (w - u) ^ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u)) z := by
        refine hprod_cont t_s _ (fun u hu => ?_)
        have hzu : z - u ≠ 0 := sub_ne_zero.mpr (fun h => hz_not_ts (by subst h; exact hu))
        exact (continuousAt_id.sub continuousAt_const).zpow₀ _ (Or.inl hzu)
      have h3 : ContinuousAt h z := (D.analyticOnNhd z (Metric.ball_subset_closedBall hz_ballR)).continuousAt
      exact (h1.mul h2).mul h3
    have hfz_eq_Pz : f z = P z := by
      have ht1 : Tendsto f (𝓝[≠] z) (𝓝 (f z)) := hf_cont.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto f (𝓝[≠] z) (𝓝 (P z)) :=
        (hP_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hnhdsNE.symm
      exact tendsto_nhds_unique ht1 ht2
    filter_upwards [eventually_nhdsWithin_iff.1 hnhdsNE] with w hw
    by_cases hwz : w = z
    · subst hwz; exact hfz_eq_Pz
    · exact hw hwz
  have hld_fP : logDeriv f z = logDeriv P z := (logDeriv_congr_nhds hev_fP).eq_of_nhds
  have hP_parts : logDeriv P z =
      (∑ u ∈ t_b, (-(MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ)) *
          logDeriv (Complex.canonicalFactor (11 / 4 : ℝ) u) z) +
        (∑ u ∈ t_s, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) * (z - u)⁻¹) +
        logDeriv h z := by
    have hprod_diff : ∀ (s : Finset ℂ) (g : ℂ → ℂ → ℂ),
        (∀ u ∈ s, DifferentiableAt ℂ (g u) z) → DifferentiableAt ℂ (fun w => ∏ u ∈ s, g u w) z := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp [differentiableAt_const]
      | @insert u s hu ih =>
        simp_rw [Finset.prod_insert hu]
        exact (hg u (Finset.mem_insert_self u s)).mul
          (ih (fun v hv => hg v (Finset.mem_insert_of_mem hv)))
    have h1_ne : (∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u z) ^
        (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 (fun u hu => zpow_ne_zero _ ?_)
      have hzu : z ≠ u := fun h => hz_not_tb (by subst h; exact hu)
      have hu_b : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
        (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain
          (by rw [← ht_b]; exact hu)
      exact Complex.canonicalFactor_ne_zero hu_b (Metric.ball_subset_closedBall hz_ballR) hzu
    have h2_ne : (∏ u ∈ t_s, (z - u) ^
        (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 (fun u hu => zpow_ne_zero _ ?_)
      exact sub_ne_zero.mpr (fun h => hz_not_ts (by subst h; exact hu))
    have hh_ne : h z ≠ 0 := D.ne_zero z (Metric.ball_subset_closedBall hz_ballR)
    have hd1 : DifferentiableAt ℂ (fun w => ∏ u ∈ t_b,
        (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
          (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) z := by
      refine hprod_diff t_b _ (fun u hu => ?_)
      have hzu : z ≠ u := fun h => hz_not_tb (by subst h; exact hu)
      have hu_b : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
        (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain
          (by rw [← ht_b]; exact hu)
      have hcf_d := (Complex.analyticOnNhd_canonicalFactor (11 / 4 : ℝ) u z hzu).differentiableAt
      have hcf_ne := Complex.canonicalFactor_ne_zero hu_b (Metric.ball_subset_closedBall hz_ballR) hzu
      exact hcf_d.zpow (Or.inl hcf_ne)
    have hd2 : DifferentiableAt ℂ (fun w => ∏ u ∈ t_s,
        (w - u) ^ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u)) z := by
      refine hprod_diff t_s _ (fun u hu => ?_)
      have hzu : z - u ≠ 0 := sub_ne_zero.mpr (fun h => hz_not_ts (by subst h; exact hu))
      exact (differentiableAt_id.sub (differentiableAt_const u)).zpow (Or.inl hzu)
    have hd3 : DifferentiableAt ℂ h z :=
      (D.analyticOnNhd z (Metric.ball_subset_closedBall hz_ballR)).differentiableAt
    have hmul1 : logDeriv P z =
        logDeriv (fun w => (∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
            (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) *
          (∏ u ∈ t_s, (w - u) ^ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u))) z +
          logDeriv h z :=
      logDeriv_fun_mul z (mul_ne_zero h1_ne h2_ne) hh_ne (hd1.mul hd2) hd3
    have hmul2 : logDeriv (fun w => (∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
            (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) *
          (∏ u ∈ t_s, (w - u) ^ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u))) z =
        logDeriv (fun w => ∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
            (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) z +
        logDeriv (fun w => ∏ u ∈ t_s, (w - u) ^
            (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u)) z :=
      logDeriv_fun_mul z h1_ne h2_ne hd1 hd2
    have hprod1 : logDeriv (fun w => ∏ u ∈ t_b, (Complex.canonicalFactor (11 / 4 : ℝ) u w) ^
            (-MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u)) z =
        ∑ u ∈ t_b, (-(MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ)) *
          logDeriv (Complex.canonicalFactor (11 / 4 : ℝ) u) z := by
      rw [logDeriv_fun_prod
        (hf := fun u hu => zpow_ne_zero _ (by
          have hzu : z ≠ u := fun h => hz_not_tb (by subst h; exact hu)
          have hu_b : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
            (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain
              (by rw [← ht_b]; exact hu)
          exact Complex.canonicalFactor_ne_zero hu_b (Metric.ball_subset_closedBall hz_ballR) hzu))
        (hd := fun u hu => by
          have hzu : z ≠ u := fun h => hz_not_tb (by subst h; exact hu)
          have hu_b : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
            (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain
              (by rw [← ht_b]; exact hu)
          have hcf_d := (Complex.analyticOnNhd_canonicalFactor (11 / 4 : ℝ) u z hzu).differentiableAt
          have hcf_ne := Complex.canonicalFactor_ne_zero hu_b (Metric.ball_subset_closedBall hz_ballR) hzu
          exact hcf_d.zpow (Or.inl hcf_ne))]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hzu : z ≠ u := fun h => hz_not_tb (by subst h; exact hu)
      rw [logDeriv_fun_zpow (Complex.analyticOnNhd_canonicalFactor (11 / 4 : ℝ) u z hzu).differentiableAt]
      push_cast; rfl
    have hprod2 : logDeriv (fun w => ∏ u ∈ t_s, (w - u) ^
            (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u)) z =
        ∑ u ∈ t_s, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) * (z - u)⁻¹ := by
      rw [logDeriv_fun_prod
        (hf := fun u hu => zpow_ne_zero _
          (sub_ne_zero.mpr (fun h => hz_not_ts (by subst h; exact hu))))
        (hd := fun u hu => (differentiableAt_id.sub (differentiableAt_const u)).zpow
          (Or.inl (sub_ne_zero.mpr (fun h => hz_not_ts (by subst h; exact hu)))))]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hd_sub : DifferentiableAt ℂ (fun w : ℂ => w - u) z :=
        differentiableAt_id.sub (differentiableAt_const u)
      rw [logDeriv_fun_zpow hd_sub]
      have hld_sub : logDeriv (fun w : ℂ => w - u) z = (z - u)⁻¹ := by
        rw [logDeriv_apply]
        have hd : deriv (fun w : ℂ => w - u) z = 1 := by simp
        rw [hd, one_div]
      rw [hld_sub]
    rw [hmul1, hmul2, hprod1, hprod2]
  have hsum_zeros_eq :
      (∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) / (z - u)) =
        ∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ) := by
    let g_sum : ℂ → ℂ := fun u =>
      (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) / (z - u)
    have hbij :
        (∑ u ∈ t_b, g_sum u) =
          ∑ ρ ∈ t_b.image (c + ·), (zetaZeroMult ρ : ℂ) / (s - ρ) := by
      rw [Finset.sum_image (f := fun ρ => (zetaZeroMult ρ : ℂ) / (s - ρ))
        (fun _ _ _ _ h => add_left_cancel h)]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hu_mem : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
        (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain
          (by rw [← ht_b]; exact hu)
      have hcu_mem : c + u ∈ Metric.ball c (11 / 4 : ℝ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu_mem
      have hcu_zero : f u = 0 := by
        by_contra hne
        have h0 := (hf_ana u (Metric.ball_subset_closedBall hu_mem)).analyticOrderAt_eq_zero.2 hne
        have hsup : u ∈ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support := by
          rw [← ht_b]; exact hu
        rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply
          (hf_ana.mono Metric.ball_subset_closedBall) hu_mem, h0] at hsup
        exact hsup (by simp)
      have hcu_ne1 : c + u ≠ 1 := (zetaMulSubOne_eq_zero_iff.1 hcu_zero).1
      have hdiv_eq : MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u =
          (zetaZeroMult (c + u) : ℤ) := by
        dsimp [f]
        rw [divisor_ball_fun_add_const]
        have hana_c : AnalyticOnNhd ℂ zetaMulSubOne (Metric.ball c (11 / 4 : ℝ)) :=
          analyticOnNhd_zetaMulSubOne.mono (Set.subset_univ _)
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hana_c hcu_mem]
        have heq_ord := analyticOrderAt_zetaMulSubOne_eq_riemannZeta hcu_ne1
        have hne_top_zeta : analyticOrderAt riemannZeta (c + u) ≠ ⊤ := by
          rw [← heq_ord]; exact analyticOrderAt_zetaMulSubOne_ne_top (c + u)
        rw [heq_ord, ← Nat.cast_analyticOrderNatAt hne_top_zeta]
        rfl
      have hsub_eq : s - (c + u) = z - u := by dsimp [z]; ring
      dsimp [g_sum]
      rw [hdiv_eq, hsub_eq]
      push_cast; rfl
    rw [hbij]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ρ
    simp only [Finset.mem_image, mem_riemannZetaZerosInBall_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu_mem : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
        (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain
          (by rw [← ht_b]; exact hu)
      have hcu_mem : c + u ∈ Metric.ball c (11 / 4 : ℝ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu_mem
      have hcu_zero : f u = 0 := by
        by_contra hne
        have h0 := (hf_ana u (Metric.ball_subset_closedBall hu_mem)).analyticOrderAt_eq_zero.2 hne
        have hsup : u ∈ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support := by
          rw [← ht_b]; exact hu
        rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply
          (hf_ana.mono Metric.ball_subset_closedBall) hu_mem, h0] at hsup
        exact hsup (by simp)
      have hζ0 : riemannZeta (c + u) = 0 := (zetaMulSubOne_eq_zero_iff.1 hcu_zero).2
      have hnt : ¬ ∃ n : ℕ, c + u = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩
        have hre_cu : -(3 / 4 : ℝ) < (c + u).re := by
          have hre_sub : |(c + u).re - c.re| ≤ ‖u‖ := by
            simpa [Complex.add_re] using Complex.abs_re_le_norm u
          have hu_lt : ‖u‖ < (11 / 4 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hu_mem
          have hc_re : c.re = 2 := by simp [c]
          have hlo := (abs_lt.1 (lt_of_le_of_lt hre_sub hu_lt)).1
          rw [Complex.add_re] at hlo ⊢
          linarith
        rw [hn] at hre_cu
        simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.neg_im,
          Complex.im_ofNat, Complex.add_re, Complex.natCast_re, Complex.one_re] at hre_cu
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      exact ⟨hζ0, hnt, hcu_mem⟩
    · rintro ⟨hζ0, hnt, hρ_ball⟩
      refine ⟨ρ - c, ?_, by ring⟩
      have huc_mem : ρ - c ∈ Metric.ball 0 (11 / 4 : ℝ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hρ_ball
      have hne1 : ρ ≠ 1 := by
        have hre := riemannZeta_re_pos_and_lt_one_of_nontrivial_zero hζ0 hnt
        intro h; rw [h] at hre; norm_num at hre
      have hpos : 0 < zetaZeroMult ρ := by
        have hana : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simp [hne1])
        have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := hana.analyticOrderAt_ne_zero.2 hζ0
        have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
          rw [← analyticOrderAt_zetaMulSubOne_eq_riemannZeta hne1]
          exact analyticOrderAt_zetaMulSubOne_ne_top ρ
        have hnat_ne0 : zetaZeroMult ρ ≠ 0 := by
          intro h0; apply hne0
          rw [← Nat.cast_analyticOrderNatAt hne_top]; exact congrArg Nat.cast h0
        exact Nat.pos_of_ne_zero hnat_ne0
      have hsup : ρ - c ∈ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).support := by
        rw [Function.mem_support]
        have hdiv_eq : MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) (ρ - c) =
            (zetaZeroMult ρ : ℤ) := by
          dsimp [f]
          rw [divisor_ball_fun_add_const, show c + (ρ - c) = ρ by ring]
          have hana_c : AnalyticOnNhd ℂ zetaMulSubOne (Metric.ball c (11 / 4 : ℝ)) :=
            analyticOnNhd_zetaMulSubOne.mono (Set.subset_univ _)
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hana_c hρ_ball]
          have heq_ord := analyticOrderAt_zetaMulSubOne_eq_riemannZeta hne1
          have hne_top_zeta : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
            rw [← heq_ord]; exact analyticOrderAt_zetaMulSubOne_ne_top ρ
          rw [heq_ord, ← Nat.cast_analyticOrderNatAt hne_top_zeta]
          rfl
        rw [hdiv_eq]
        exact_mod_cast hpos.ne'
      rw [← Finset.mem_coe, ht_b]
      exact hsup
  have herr_eq :
      logDeriv riemannZeta s + (s - 1)⁻¹ -
          ∑ ρ ∈ riemannZetaZerosInBall c (11 / 4 : ℝ), (zetaZeroMult ρ : ℂ) / (s - ρ) =
        (∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) *
            (starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z))) +
          (∑ u ∈ t_s, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) * (z - u)⁻¹) +
          logDeriv h z := by
    rw [← hld_f, hld_fP, hP_parts, ← hsum_zeros_eq]
    have htb_expand :
        (∑ u ∈ t_b, (-(MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ)) *
            logDeriv (Complex.canonicalFactor (11 / 4 : ℝ) u) z) =
          (∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) / (z - u)) +
            (∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) *
              (starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hzu : z ≠ u := fun h => hz_not_tb (by subst h; exact hu)
      have hu_b : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
        (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain
          (by rw [← ht_b]; exact hu)
      rw [logDeriv_canonicalFactor_eq hR_pos hu_b (Metric.ball_subset_closedBall hz_ballR) hzu]
      ring
    rw [htb_expand]
    ring
  rw [herr_eq]
  have hb_norm :
      ‖∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) *
          (starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z))‖ ≤
        2 * B₀ * Real.log (|t| + 10) := by
    calc ‖∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) *
            (starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z))‖
        ≤ ∑ u ∈ t_b, ‖(MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) *
            (starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z))‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ t_b, 2 * (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hu_b : u ∈ Metric.ball 0 (11 / 4 : ℝ) :=
            (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ))).supportWithinDomain
              (by rw [← ht_b]; exact hu)
          have hu_lt : ‖u‖ < (11 / 4 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hu_b
          have hz_le : ‖z‖ ≤ (9 / 4 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_cb0
          have hden_ge : 11 / 8 ≤ ‖((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z‖ := by
            have htri := norm_sub_norm_le (((11 / 4 : ℝ) : ℂ) ^ 2) (starRingEnd ℂ u * z)
            have hR2 : ‖((11 / 4 : ℝ) : ℂ) ^ 2‖ = (11 / 4 : ℝ) ^ 2 := by
              rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
            have hprod : ‖starRingEnd ℂ u * z‖ ≤ (11 / 4 : ℝ) * (9 / 4 : ℝ) := by
              rw [norm_mul, Complex.norm_conj]
              exact mul_le_mul hu_lt.le hz_le (norm_nonneg _) hR_pos.le
            linarith
          have hfrac_le : ‖starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z)‖ ≤ 2 := by
            rw [norm_div, Complex.norm_conj]
            calc ‖u‖ / ‖((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z‖
                ≤ (11 / 4 : ℝ) / ‖((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z‖ := by gcongr
              _ ≤ (11 / 4 : ℝ) / (11 / 8) := by gcongr
              _ = 2 := by norm_num
          have hd_nn : 0 ≤ (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) := hdiv_nonneg _ u
          rw [norm_mul, show ‖(MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ)‖ =
              |(MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ)| by simp,
            abs_of_nonneg hd_nn]
          have hmul_le := mul_le_mul_of_nonneg_left hfrac_le hd_nn
          linarith
      _ = 2 * ∑ᶠ u, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          refine (finsum_eq_sum_of_support_subset _ (fun u hu => ?_)).symm
          rw [ht_b]
          intro h0; apply hu; simp [h0]
      _ ≤ 2 * (B₀ * Real.log (|t| + 10)) := by gcongr
      _ = 2 * B₀ * Real.log (|t| + 10) := by ring
  have hs_norm :
      ‖∑ u ∈ t_s, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) * (z - u)⁻¹‖ ≤
        2 * B₀ * Real.log (|t| + 10) := by
    calc ‖∑ u ∈ t_s, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) * (z - u)⁻¹‖
        ≤ ∑ u ∈ t_s, ‖(MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) * (z - u)⁻¹‖ :=
          norm_sum_le _ _
      _ ≤ ∑ u ∈ t_s, 2 * (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hu_s : u ∈ Metric.sphere 0 (11 / 4 : ℝ) :=
            (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ))).supportWithinDomain
              (by rw [← ht_s]; exact hu)
          have hu_eq : ‖u‖ = (11 / 4 : ℝ) := by simpa [Metric.mem_sphere, dist_zero_right] using hu_s
          have hz_le : ‖z‖ ≤ (9 / 4 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_cb0
          have hzu_ge : (1 / 2 : ℝ) ≤ ‖z - u‖ := by
            have htri := norm_sub_norm_le u z
            rw [norm_sub_rev z u]
            linarith
          have hinv_le : ‖(z - u)⁻¹‖ ≤ 2 := by
            rw [norm_inv]
            calc ‖z - u‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hzu_ge
              _ = 2 := by norm_num
          have hd_nn : 0 ≤ (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) := hdiv_nonneg _ u
          rw [norm_mul, show ‖(MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ)‖ =
              |(MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ)| by simp,
            abs_of_nonneg hd_nn]
          have hmul_le := mul_le_mul_of_nonneg_left hinv_le hd_nn
          linarith
      _ = 2 * ∑ᶠ u, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          refine (finsum_eq_sum_of_support_subset _ (fun u hu => ?_)).symm
          rw [ht_s]
          intro h0; apply hu; simp [h0]
      _ ≤ 2 * (B₀ * Real.log (|t| + 10)) := by gcongr
      _ = 2 * B₀ * Real.log (|t| + 10) := by ring
  have hh_norm : ‖logDeriv h z‖ ≤ C_logh * Real.log (|t| + 10) :=
    h_logDeriv_h_bound z hz_cb0
  have htri := norm_add_le
    ((∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) *
        (starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z))) +
      (∑ u ∈ t_s, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) * (z - u)⁻¹))
    (logDeriv h z)
  have htri2 := norm_add_le
    (∑ u ∈ t_b, (MeromorphicOn.divisor f (Metric.ball 0 (11 / 4 : ℝ)) u : ℂ) *
        (starRingEnd ℂ u / (((11 / 4 : ℝ) : ℂ) ^ 2 - starRingEnd ℂ u * z)))
    (∑ u ∈ t_s, (MeromorphicOn.divisor f (Metric.sphere 0 (11 / 4 : ℝ)) u : ℂ) * (z - u)⁻¹)
  rw [add_mul]
  linarith

/-- **Goal 3**: Local Blaschke / canonical decomposition representation for `logDeriv riemannZeta`
    on `closedBall (2 + I * t) (9 / 4)`. -/
theorem logDeriv_riemannZeta_local_approx :
    ∃ C₄ > 0, ∀ t : ℝ, ∀ s ∈ Metric.closedBall (2 + Complex.I * t) (9 / 4 : ℝ),
      riemannZeta s ≠ 0 → s ≠ 1 →
      ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)‖ ≤ C₄ * Real.log (|t| + 10) := by
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := local_zero_count_closedBall_bound
  let C_h : ℝ := 3 + Real.log 4 * B₀
  let C₀ : ℝ := 2 * Real.log (11 / 4) * B₀ + 3
  let C_L : ℝ := C_h + C₀
  let C_logh : ℝ := 304 * C_L
  let C₄ : ℝ := 4 * B₀ + C_logh
  refine ⟨C₄, ?_, fun t s hs hζ_ne hs1 => ?_⟩
  · have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hl11 : 0 < Real.log (11 / 4) := Real.log_pos (by norm_num)
    positivity
  · let c : ℂ := 2 + Complex.I * t
    let f : ℂ → ℂ := fun w => zetaMulSubOne (c + w)
    have hR_pos : (0 : ℝ) < (11 / 4 : ℝ) := by norm_num
    have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall 0 (11 / 4 : ℝ)) :=
      (analyticOnNhd_zetaMulSubOne_shift c).mono (Set.subset_univ _)
    have hf_mero : MeromorphicOn f (Metric.closedBall 0 (11 / 4 : ℝ)) := hf_ana.meromorphicOn
    have hf0_ne : f 0 ≠ 0 := by simpa [f, c] using zetaMulSubOne_two_add_I_mul_ne_zero t
    have hf0_ord : meromorphicOrderAt f 0 = 0 := by
      have h0mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (11 / 4 : ℝ) := by simp [hR_pos.le]
      rw [(hf_ana 0 h0mem).meromorphicOrderAt_eq,
        (hf_ana 0 h0mem).analyticOrderAt_eq_zero.2 hf0_ne]
      rfl
    have hf_ord : ∀ u : Metric.closedBall (0 : ℂ) (11 / 4 : ℝ), meromorphicOrderAt f u ≠ ⊤ := by
      rw [← hf_mero.exists_meromorphicOrderAt_ne_top_iff_forall (isConnected_closedBall hR_pos.le)]
      exact ⟨⟨0, by simp [hR_pos.le]⟩, by simp [hf0_ord]⟩
    obtain ⟨h, D⟩ := hf_mero.exists_ecanonicalDecomp hf_ord
    obtain ⟨hdiv_ball_le, hdiv_sphere_le⟩ := ecanonical_divisor_bounds B₀ hB₀ t D
    have h_log_h_ub : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2 : ℝ),
        Real.log ‖h w‖ ≤ C_h * Real.log (|t| + 10) :=
      fun w hw => ecanonical_h_log_upper B₀ t D hdiv_sphere_le hw
    have h_log_h0_abs : |Real.log ‖h 0‖| ≤ C₀ * Real.log (|t| + 10) :=
      ecanonical_h_log_zero_abs B₀ hB₀_pos t D hf0_ord hdiv_ball_le hdiv_sphere_le
    have h_logDeriv_h_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) (9 / 4 : ℝ),
        ‖logDeriv h z‖ ≤ C_logh * Real.log (|t| + 10) :=
      fun z hz => ecanonical_logDeriv_h_bound B₀ hB₀_pos t D h_log_h_ub h_log_h0_abs hz
    exact ecanonical_logDeriv_approx_step B₀ t D hdiv_ball_le hdiv_sphere_le h_logDeriv_h_bound
      hs hζ_ne hs1

/-!
### Section 4: Pigeonhole good heights avoiding nontrivial zeros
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
    rcases lt_trichotomy |ρ.im| (k : ℝ) with hlt_k | heq_k | hgt_k
    · have : δ ≤ T - |ρ.im| := by linarith
      exact le_trans this (le_abs_self _)
    · have hnot := hj_avoid |ρ.im| (hmem_S_of_Icc (by linarith) (by linarith))
      rcases le_or_gt |ρ.im| ((k : ℝ) + (j : ℝ) / ((M : ℝ) + 1)) with hle | hgt
      · have : δ ≤ T - |ρ.im| := by dsimp [T]; rw [hδ_eq, add_div]; linarith
        exact le_trans this (le_abs_self _)
      · have hge : (k : ℝ) + ((j : ℝ) + 1) / ((M : ℝ) + 1) ≤ |ρ.im| := by
          by_contra hlt; push Not at hlt; exact hnot ⟨hgt, hlt⟩
        have h2d : (1 / 2 : ℝ) / ((M : ℝ) + 1) + (1 / 2 : ℝ) / ((M : ℝ) + 1) = 1 / ((M : ℝ) + 1) := by
          ring
        have : δ ≤ |ρ.im| - T := by dsimp [T]; rw [hδ_eq, add_div]; rw [add_div] at hge; linarith [h2d]
        exact le_trans this (by rw [abs_sub_comm]; exact le_abs_self _)
    · rcases le_or_gt |ρ.im| ((k : ℝ) + 1) with hle_k1 | hgt_k1
      · have hnot := hj_avoid |ρ.im| (hmem_S_of_Icc hgt_k.le hle_k1)
        rcases le_or_gt |ρ.im| ((k : ℝ) + (j : ℝ) / ((M : ℝ) + 1)) with hle | hgt
        · have : δ ≤ T - |ρ.im| := by dsimp [T]; rw [hδ_eq, add_div]; linarith
          exact le_trans this (le_abs_self _)
        · have hge : (k : ℝ) + ((j : ℝ) + 1) / ((M : ℝ) + 1) ≤ |ρ.im| := by
            by_contra hlt; push Not at hlt; exact hnot ⟨hgt, hlt⟩
          have h2d : (1 / 2 : ℝ) / ((M : ℝ) + 1) + (1 / 2 : ℝ) / ((M : ℝ) + 1) = 1 / ((M : ℝ) + 1) := by
            ring
          have : δ ≤ |ρ.im| - T := by dsimp [T]; rw [hδ_eq, add_div]; rw [add_div] at hge; linarith [h2d]
          exact le_trans this (by rw [abs_sub_comm]; exact le_abs_self _)
      · have : δ ≤ |ρ.im| - T := by linarith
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
  have hid : logDeriv riemannZeta s =
      (logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)) +
      (∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
        (zetaZeroMult ρ : ℂ) / (s - ρ)) - (s - 1)⁻¹ := by ring
  have hnorm_id : ‖logDeriv riemannZeta s‖ ≤
      ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)‖ +
      ‖∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
        (zetaZeroMult ρ : ℂ) / (s - ρ)‖ +
      ‖(s - 1)⁻¹‖ := by
    conv_lhs => rw [hid]
    have ha := norm_sub_le
      ((logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)) +
      (∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
        (zetaZeroMult ρ : ℂ) / (s - ρ)))
      ((s - 1)⁻¹)
    have hb := norm_add_le
      (logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ))
      (∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t_signed) (11 / 4 : ℝ),
        (zetaZeroMult ρ : ℂ) / (s - ρ))
    linarith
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
          ‖logDeriv riemannZeta ((σ : ℂ) - Complex.I * T)‖ ≤ C₅ * (Real.log ((k : ℝ) + 10)) ^ 2 := by
  obtain ⟨B, hB_pos, hB⟩ := local_zero_count_bound
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := local_zero_count_closedBall_bound
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := logDeriv_riemannZeta_local_approx
  let C₅ : ℝ := 2 * C₄ + 4 * B₀ * (B + 1) + 1
  refine ⟨C₅, by positivity, fun k hk => ?_⟩
  obtain ⟨T, M, hT_mem, hM_bound, hdist⟩ := exists_good_height_pigeonhole hB hk
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hT_nonneg : 0 ≤ T := by linarith [hT_mem.1]
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  refine ⟨T, hT_mem, ?_, fun σ hσ => ?_⟩
  · intro ρ hρ hEq
    rcases zetaNontrivialZerosUpTo_spec hρ with ⟨hζ, hnt, _⟩
    have h1 := (hdist ρ hζ hnt).1
    have h2 := (hdist ρ hζ hnt).2
    rcases le_or_gt 0 ρ.im with h | h
    · rw [abs_of_nonneg h] at hEq; rw [hEq, sub_self, abs_zero] at h1; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < 2 * ((M : ℝ) + 1))]
    · rw [abs_of_neg h] at hEq
      have heq' : (-T) - ρ.im = 0 := by linarith
      rw [heq', abs_zero] at h2
      linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < 2 * ((M : ℝ) + 1))]
  · have hbP := good_height_vertical_bound hC₄_pos hB₀_pos hB₀ hC₄ hk hT_mem (abs_of_nonneg hT_nonneg)
      hσ hM_bound (fun ρ hζ hnt => (hdist ρ hζ hnt).1)
    have hbM := good_height_vertical_bound hC₄_pos hB₀_pos hB₀ hC₄ hk hT_mem
      (by rw [abs_neg, abs_of_nonneg hT_nonneg]) hσ hM_bound (fun ρ hζ hnt => (hdist ρ hζ hnt).2)
    have h_sub_eq : (σ : ℂ) - Complex.I * T = (σ : ℂ) + Complex.I * ((-T : ℝ) : ℂ) := by
      push_cast; ring
    rw [← h_sub_eq] at hbM
    exact ⟨hbP.1, hbM.1, hbP.2, hbM.2⟩

/-!
### Section 5: Left vertical line bound on `Re(s) = -1/4` under RH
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

/-- **Goal 5**: Under `RiemannHypothesis`, every nontrivial zero has `Re(ρ) = 1/2`, so
    `|s - ρ| ≥ 3/4` on `Re(s) = -1/4`, giving `‖logDeriv ζ(-1/4 + i t)‖ ≤ C₆ * log(|t| + 10)`. -/
theorem logDeriv_zeta_bound_neg_quarter :
    RiemannHypothesis →
    ∃ C₆ > 0, ∀ t : ℝ,
      riemannZeta (-(1 / 4 : ℝ) + Complex.I * t) ≠ 0 ∧
      ‖logDeriv riemannZeta (-(1 / 4 : ℝ) + Complex.I * t)‖ ≤ C₆ * Real.log (|t| + 10) := by
  intro hRH
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := local_zero_count_closedBall_bound
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := logDeriv_riemannZeta_local_approx
  let C₆ : ℝ := C₄ + (4 / 3 : ℝ) * B₀ + 1
  refine ⟨C₆, by positivity, fun t => ?_⟩
  let s : ℂ := -(1 / 4 : ℝ) + Complex.I * t
  have hs_ne0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_neg_quarter t
  have hs_ne1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
  have hs_ball : s ∈ Metric.closedBall (2 + Complex.I * t) (9 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : s - (2 + Complex.I * t) = -((9 / 4 : ℝ) : ℂ) := by
      dsimp [s]; push_cast; ring
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hinv_le : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have hre : 1 ≤ ‖s - 1‖ := by
      have hs1_re : (s - 1).re = -(5 / 4 : ℝ) := by simp [s]; norm_num
      have h1 := Complex.abs_re_le_norm (s - 1)
      rw [hs1_re] at h1
      norm_num at h1
      linarith
    exact inv_le_one_of_one_le₀ hre
  have hlog10_ge1 : 1 ≤ Real.log (|t| + 10) := by
    have h10 : Real.exp 1 ≤ |t| + 10 := by
      have := Real.exp_one_lt_d9
      linarith [abs_nonneg t]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (|t| + 10) := Real.log_le_log (Real.exp_pos 1) h10
  have hsum_bound :
      ‖∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)‖ ≤
        (4 / 3 : ℝ) * B₀ * Real.log (|t| + 10) := by
    calc ‖∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
            (zetaZeroMult ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
            ‖(zetaZeroMult ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
            (4 / 3 : ℝ) * (zetaZeroMult ρ : ℝ) := by
          refine Finset.sum_le_sum (fun ρ hρ => ?_)
          rcases mem_riemannZetaZerosInBall_iff.1 hρ with ⟨hζ, hnt, _⟩
          have hre_01 := riemannZeta_re_pos_and_lt_one_of_nontrivial_zero hζ hnt
          have hne1 : ρ ≠ 1 := by
            intro h; rw [h] at hre_01; norm_num at hre_01
          have hrho_re : ρ.re = 1 / 2 := hRH ρ hζ hnt hne1
          have hnorm_ge : (3 / 4 : ℝ) ≤ ‖s - ρ‖ := by
            have h1 := Complex.abs_re_le_norm (s - ρ)
            have hs_re : s.re = -(1 / 4 : ℝ) := by simp [s]
            rw [Complex.sub_re, hs_re, hrho_re] at h1
            norm_num at h1
            linarith
          have hinv : ‖s - ρ‖⁻¹ ≤ 4 / 3 := by
            calc ‖s - ρ‖⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hnorm_ge
              _ = 4 / 3 := by norm_num
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _)
      _ = (4 / 3 : ℝ) * ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
            (zetaZeroMult ρ : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (4 / 3 : ℝ) * (B₀ * Real.log (|t| + 10)) := by
          have hS : ∀ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
              ρ ∈ Metric.closedBall (2 + Complex.I * t) (11 / 4 : ℝ) ∧
              riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) := by
            intro ρ hρ
            rcases mem_riemannZetaZerosInBall_iff.1 hρ with ⟨hζ, hnt, hball⟩
            exact ⟨Metric.ball_subset_closedBall hball, hζ, hnt⟩
          exact mul_le_mul_of_nonneg_left
            (le_trans (sum_zetaZeroMult_le_divisor_closedBall _ hS) (hB₀ t)) (by norm_num)
      _ = (4 / 3 : ℝ) * B₀ * Real.log (|t| + 10) := by ring
  have hloc := hC₄ t s hs_ball hs_ne0 hs_ne1
  have hid : logDeriv riemannZeta s =
      (logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)) +
      (∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
        (zetaZeroMult ρ : ℂ) / (s - ρ)) - (s - 1)⁻¹ := by ring
  have hnorm_id : ‖logDeriv riemannZeta s‖ ≤
      ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)‖ +
      ‖∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
        (zetaZeroMult ρ : ℂ) / (s - ρ)‖ +
      ‖(s - 1)⁻¹‖ := by
    conv_lhs => rw [hid]
    have ha := norm_sub_le
      ((logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ)) +
      (∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
        (zetaZeroMult ρ : ℂ) / (s - ρ)))
      ((s - 1)⁻¹)
    have hb := norm_add_le
      (logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
          (zetaZeroMult ρ : ℂ) / (s - ρ))
      (∑ ρ ∈ riemannZetaZerosInBall (2 + Complex.I * t) (11 / 4 : ℝ),
        (zetaZeroMult ρ : ℂ) / (s - ρ))
    linarith
  refine ⟨hs_ne0, ?_⟩
  have h1_le_log : ‖(s - 1)⁻¹‖ ≤ Real.log (|t| + 10) := le_trans hinv_le hlog10_ge1
  dsimp [C₆]
  rw [add_mul, add_mul, one_mul]
  linarith

end VonKoch
