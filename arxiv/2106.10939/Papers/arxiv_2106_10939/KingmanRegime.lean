module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Huillet, Martin Möhle, "Asymptotic
   genealogies for a class of generalized Wright-Fisher models", arXiv:2106.10939,
   https://arxiv.org/abs/2106.10939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.Coalescent.DomainOfAttraction
public import Papers.arxiv_2106_10939.WeightMoments

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Kingman Coalescent Regime: Finite Second Moment (Theorem 1(i))

This module formalizes Theorem 1(i) (`\label{main}`(i)) of Thierry Huillet and Martin Möhle,
*Asymptotic genealogies for a class of generalized Wright–Fisher models* (`arXiv:2106.10939v2`),
covering the finite-second-moment Kingman regime $\mathbb{E}[X^2] < \infty$ and in particular
$\alpha > 2$.

## Main declarations

All declarations below belong to namespace `Papers.arxiv_2106_10939`:

* `IsIIDPosSeq.tendsto_mul_modelCoalescenceProb_of_integrable_sq`,
  `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_integrable_sq`,
  `IsIIDPosSeq.tendsto_modelPhi_three_div_coalescenceProb_of_integrable_sq`,
  `IsIIDPosSeq.tendsto_modelCoalescenceProb_zero_of_integrable_sq`,
  `IsIIDPosSeq.inContinuousDomainOfAttraction_kingman_of_integrable_sq`,
  `IsIIDPosSeq.theorem1_part_i_of_integrable_sq`,
  `IsIIDPosSeq.theorem1_part_i_of_hasRegularTail`.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 2 (`\label{results}`,
  lines 418–426, 460–461) and Section 4 (`\label{proofs}`, lines 744–819).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal NNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-! ### 1. Strong-Law and Weight-Power Helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- Almost-sure positivity under the marginal law `lawX μ X`. -/
lemma lawX_pos_ae (hX : IsIIDPosSeq μ X) : ∀ᵐ x ∂(lawX μ X), 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Iic 0 by ext x; simp]; exact hX.lawX_Iic_zero

private lemma lawX_nonneg_ae (hX : IsIIDPosSeq μ X) : ∀ᵐ x ∂(lawX μ X), 0 ≤ x :=
  (lawX_pos_ae hX).mono fun _ h ↦ h.le

/-- Equivalence of $L^2$ integrability for `X 0` under `μ` and `x^2` under `lawX μ X`. -/
lemma integrable_sq_lawX_iff (hX : IsIIDPosSeq μ X) :
    Integrable (fun ω ↦ (X 0 ω) ^ 2) μ ↔ Integrable (fun x : ℝ ↦ x ^ 2) (lawX μ X) := by
  rw [lawX_def]; exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
    (hX.measurable 0).aemeasurable).symm

/-- Pushforward expectation identity along `X 0`. -/
lemma integral_comp_X_zero (hX : IsIIDPosSeq μ X) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (X 0 ω) ∂μ = ∫ x, g x ∂(lawX μ X) := by
  rw [lawX_def, integral_map (hX.measurable 0).aemeasurable hg.aestronglyMeasurable]

omit [MeasurableSpace Ω] in
private lemma partialSum_split (X : ℕ → Ω → ℝ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    partialSum X N ω = X 0 ω + ∑ i ∈ Finset.Ico 1 N, X i ω := by
  have h1 := partialSum_add X 1 (N - 1) ω; rwa [Nat.add_sub_cancel' hN, partialSum_one] at h1

private lemma eventually_lt_of_ofReal_le_liminf {L b : ℝ} {u : ℕ → ℝ} (hL : 0 < L)
    (hb : b < L) (hb0 : 0 < b)
    (hlim : ENNReal.ofReal L ≤ liminf (fun N ↦ ENNReal.ofReal (u N)) atTop) :
    ∀ᶠ N : ℕ in atTop, b < u N :=
  (eventually_lt_of_lt_liminf
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hL).mpr hb) hlim)).mono
    fun _ hN ↦ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb0.le).mp hN

private lemma modelPhi_three_nonneg [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {N : ℕ} (hN : 1 ≤ N) : 0 ≤ modelPhi μ X N 1 ![3] :=
  (isCoalescentProbFamily_modelPhi hX hN).nonneg 1 ![3] (fun i ↦ by fin_cases i; norm_num)

/-- Integrability of the $k$-th power of a normalized simplex weight. -/
lemma integrable_simplicialWeight_pow [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    Integrable (fun ω ↦ (simplicialWeight X N ⟨0, hN⟩ ω) ^ k) μ := by
  simpa only [Fin.prod_univ_one, Matrix.cons_val_zero] using
    (isExchangeableSimplexWeights_simplicialWeight hX hN).integrable_prod_pow
      (j := 1) (fun _ ↦ ⟨0, hN⟩) ![k]

/-- Upper bound for the restricted integral of a power of a simplex weight. -/
lemma setIntegral_simplicialWeight_pow_le [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (A : Set Ω) :
    ∫ ω in A, (simplicialWeight X N ⟨0, hN⟩ ω) ^ k ∂μ ≤ μ.real A := by
  have h1 := setIntegral_mono_ae_restrict (s := A)
    (integrable_simplicialWeight_pow hX hN k).integrableOn
    (integrableOn_const (hs := measure_ne_top _ _)) (ae_restrict_of_ae
      ((isExchangeableSimplexWeights_simplicialWeight hX hN).bounds_ae.mono
        fun _ hω ↦ pow_le_one₀ (hω.1 _).1 (hω.1 _).2))
  rwa [setIntegral_const, smul_eq_mul, mul_one] at h1

private lemma ratio_div_add_sq_le {N : ℕ} (hN : 1 ≤ N) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    (x / (x / (N : ℝ) + s / (N : ℝ))) ^ 2 ≤ (N : ℝ) ^ 2 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · have h1 := div_le_div_of_nonneg_left hxpos.le (div_pos hxpos (Nat.cast_pos.mpr hN))
      (le_add_of_nonneg_right (div_nonneg hs (Nat.cast_nonneg N)))
    rw [div_div_cancel₀ hxpos.ne'] at h1
    exact sq_le_sq' ((neg_nonpos.mpr (Nat.cast_nonneg N)).trans (by positivity)) h1

private lemma tendsto_partialSum_sub_one_div_ae (hX : IsIIDPosSeq μ X)
    (hint : Integrable (X 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ partialSum X (N - 1) ω / (N : ℝ)) atTop (𝓝 (meanX μ X)) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / (N : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hratio : Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
    h1.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ by
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; rw [Nat.cast_sub hN, Nat.cast_one]; field_simp [hN0])
  filter_upwards [ProbabilityTheory.strong_law_ae X hint (fun _ _ hij ↦ hX.iIndep.indepFun hij)
    hX.ident] with ω hω
  have hmul := (hω.comp (tendsto_sub_atTop_nat 1)).mul hratio; rw [← meanX_def, mul_one] at hmul
  refine hmul.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun N hN ↦ ?_)
  dsimp only [Function.comp_apply]; rw [partialSum_apply, smul_eq_mul, inv_mul_eq_div,
    div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (by omega : N - 1 ≠ 0))]

private lemma mul_modelCoalescenceProb_eq_integral_lawX [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) * modelCoalescenceProb μ X N =
      ∫ x, (∫ ω, (x / (x / (N : ℝ) + partialSum X (N - 1) ω / (N : ℝ))) ^ 2 ∂μ) ∂(lawX μ X) := by
  have hN1 : 1 ≤ N := by omega
  let R : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.Ico 1 N, X i ω; let S := partialSum X (N - 1)
  have hR_m : Measurable R := Finset.measurable_sum _ fun i _ ↦ hX.measurable i
  have hS_m : Measurable S := hX.measurable_partialSum (N - 1)
  let K : ℝ × ℝ → ℝ := fun p ↦ (p.1 / (p.1 / (N : ℝ) + p.2 / (N : ℝ))) ^ 2
  have hK_m : Measurable K := (measurable_fst.div
    ((measurable_fst.div_const (N : ℝ)).add (measurable_snd.div_const (N : ℝ)))).pow_const 2
  have hS_ae : ∀ᵐ y ∂(μ.map S), 0 ≤ y := by
    rw [ae_iff, show {y : ℝ | ¬ 0 ≤ y} = Iio 0 by ext; simp, Measure.map_apply hS_m
      measurableSet_Iio, show S ⁻¹' Iio 0 = {ω | ¬ 0 ≤ S ω} by ext; simp]
    exact ae_iff.mp (hX.partialSum_nonneg_ae (N - 1))
  have hprob_law := hX.isProbabilityMeasure_lawX
  have hprob_S : IsProbabilityMeasure (μ.map S) :=
    ⟨by rw [Measure.map_apply hS_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hK_int : Integrable K ((lawX μ X).prod (μ.map S)) := Integrable.of_bound
    hK_m.aestronglyMeasurable ((N : ℝ) ^ 2) (by
      have hm : MeasurableSet ({x : ℝ | 0 ≤ x} ×ˢ {y : ℝ | 0 ≤ y}) :=
        (measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_le measurable_const measurable_snd)
      filter_upwards [(Measure.ae_prod_iff_ae_ae hm).mpr ((lawX_nonneg_ae hX).mono fun _ hx ↦
        hS_ae.mono fun _ hy ↦ ⟨hx, hy⟩)] with ⟨x, y⟩ ⟨hx, hy⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ratio_div_add_sq_le hN1 hx hy)
  have hmap_prod : μ.map (fun ω ↦ (X 0 ω, R ω)) = (lawX μ X).prod (μ.map S) := by
    have hid := hX.identDistrib_sum_Ico 1 (N - 1); rw [Nat.add_sub_cancel' hN1] at hid
    have hind : IndepFun (X 0) R μ := by
      simpa only [R, Nat.add_sub_cancel' hN1] using hX.indepFun_zero_sum_Ico (N - 1)
    rw [lawX_def, ← hid.map_eq]; exact (indepFun_iff_map_prod_eq_prod_map_map
      (hX.measurable 0).aemeasurable hR_m.aemeasurable).mp hind
  have heq : (fun ω ↦ (N : ℝ) ^ 2 * (simplicialWeight X N ⟨0, hN1⟩ ω) ^ 2) =
      fun ω ↦ K (X 0 ω, R ω) := funext fun ω ↦ by
    dsimp only [K]; rw [simplicialWeight_apply, partialSum_split X hN1 ω, ← add_div,
      div_div_eq_mul_div, mul_comm (X 0 ω) (N : ℝ), mul_div_assoc, mul_pow]
  rw [modelCoalescenceProb_eq_mul_integral_sq μ X hN1, show (N : ℝ) * ((N : ℝ) *
      ∫ ω, (simplicialWeight X N ⟨0, hN1⟩ ω) ^ 2 ∂μ) = (N : ℝ) ^ 2 *
      ∫ ω, (simplicialWeight X N ⟨0, hN1⟩ ω) ^ 2 ∂μ by ring, ← integral_const_mul,
    congrArg (integral μ) heq,
    ← integral_map ((hX.measurable 0).prodMk hR_m).aemeasurable hK_m.aestronglyMeasurable,
    hmap_prod, integral_prod K hK_int]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ integral_map (f := fun y : ℝ ↦ K (x, y))
    hS_m.aemeasurable ((measurable_const.div ((measurable_const.div_const _).add
      (measurable_id.div_const _))).pow_const 2).aestronglyMeasurable)

/-- Kingman domain of attraction from $c_N \to 0$ and $\Phi_1^{(N)}(3) / c_N \to 0$. -/
lemma inContinuousDomainOfAttraction_kingman_of_ratio [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X)
    (hc_zero : Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0))
    (h3_zero : Tendsto (fun N : ℕ ↦ modelPhi μ X N 1 ![3] / modelCoalescenceProb μ X N)
      atTop (𝓝 0)) :
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
      (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw := by
  simpa only [show (fun N ↦ mixedMultinomialPhi μ (simplicialWeight X (N + 1))) =
      fun N ↦ modelPhi μ X (N + 1) from by ext N j k; exact (modelPhi_def μ X (N + 1) j k).symm]
    using inContinuousDomainOfAttraction_kingmanCoalescentLaw_of_mixedMultinomial
      (fun _ ↦ μ) (Eventually.of_forall fun _ ↦ Nat.le_add_left 1 _)
      (fun N ↦ simplicialWeight X (N + 1))
      (fun N ↦ isExchangeableSimplexWeights_simplicialWeight hX (Nat.le_add_left 1 N))
      (Eventually.of_forall fun N ↦ modelCoalescenceProb_pos hX (Nat.le_add_left 1 N))
      (hc_zero.comp (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.congr fun N ↦ by
        rw [← modelCoalescenceProb_def,
          div_self (modelCoalescenceProb_pos hX (Nat.le_add_left 1 N)).ne'])
      ((h3_zero.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by
        simp only [Function.comp_apply, modelPhi_def])

end Helpers

/-! ### 2. Theorem 1(i): Finite Second Moment (`\label{main}` (i)) -/

section Theorem1PartI

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Theorem 1(i) (scaled coalescence probability limit)**: when $\mathbb{E}[X^2] < \infty$,
$N c_N \to \rho / \mu^2$ as $N \to \infty$, where $\mu = \mathbb{E}[X]$ and
$\rho = \mathbb{E}[X^2]$. -/
theorem IsIIDPosSeq.tendsto_mul_modelCoalescenceProb_of_integrable_sq [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) (hsq : Integrable (fun ω ↦ (X 0 ω) ^ 2) μ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * modelCoalescenceProb μ X N) atTop
      (𝓝 (secondMomentX μ X / meanX μ X ^ 2)) := by
  have hint1 := hX.integrable_of_integrable_sq hsq
  have hμ_pos := hX.meanX_pos hint1; have hρ_pos := hX.secondMomentX_pos hsq
  let μ_X : ℝ := meanX μ X; let ρ : ℝ := secondMomentX μ X
  let f : ℕ → ℝ → ℝ := fun N x ↦
    ∫ ω, (x / (x / (N : ℝ) + partialSum X (N - 1) ω / (N : ℝ))) ^ 2 ∂μ
  have hm_f_inner : ∀ (N : ℕ) (x : ℝ), Measurable (fun ω ↦
      (x / (x / (N : ℝ) + partialSum X (N - 1) ω / (N : ℝ))) ^ 2) := fun N _ ↦
    (measurable_const.div ((measurable_const.div_const _).add
      ((hX.measurable_partialSum (N - 1)).div_const _))).pow_const 2
  have hm_prod : ∀ N : ℕ, Measurable (f N) := fun N ↦ ((measurable_fst.div
    ((measurable_fst.div_const (N : ℝ)).add (((hX.measurable_partialSum (N - 1)).comp
      measurable_snd).div_const (N : ℝ)))).pow_const 2).stronglyMeasurable.integral_prod_right
    |>.measurable
  have hint_inner : ∀ {N : ℕ}, 1 ≤ N → ∀ {x : ℝ}, 0 ≤ x → Integrable (fun ω ↦
      (x / (x / (N : ℝ) + partialSum X (N - 1) ω / (N : ℝ))) ^ 2) μ := fun {N} hN {x} hx ↦
    Integrable.of_bound (hm_f_inner _ _).aestronglyMeasurable ((_ : ℝ) ^ 2)
      ((hX.partialSum_nonneg_ae _).mono fun _ hS ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ratio_div_add_sq_le hN hx hS)
  have hf_low : ∀ b < ρ / μ_X ^ 2,
      ∀ᶠ N : ℕ in atTop, b < (N : ℝ) * modelCoalescenceProb μ X N := by
    intro b hb; rcases le_or_gt b 0 with hb0 | hb0
    · exact (eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦
        hb0.trans_lt (mul_pos (Nat.cast_pos.mpr hN) (modelCoalescenceProb_pos hX hN))
    have h_fatou_pt : ∀ x > (0 : ℝ),
        ENNReal.ofReal ((x / μ_X) ^ 2) ≤ liminf (fun N ↦ ENNReal.ofReal (f N x)) atTop := by
      intro x hx; let r : ℝ := (x / μ_X) ^ 2 + 1
      let Y : ℕ → Ω → ℝ := fun N ω ↦
        min ((x / (x / (N : ℝ) + partialSum X (N - 1) ω / (N : ℝ))) ^ 2) r
      have hY_bdd : ∀ N ω, ‖Y N ω‖ ≤ r := fun N ω ↦ by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (by positivity))]; exact min_le_right _ _
      have hY_lim : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ Y N ω) atTop (𝓝 ((x / μ_X) ^ 2)) :=
        (tendsto_partialSum_sub_one_div_ae hX hint1).mono fun ω hω ↦ by
          have hden := ((tendsto_const_nhds (x := x)).div_atTop tendsto_natCast_atTop_atTop).add hω
          rw [zero_add] at hden
          have hmin := (((tendsto_const_nhds (x := x)).div hden hμ_pos.ne').pow 2).min
            (tendsto_const_nhds (x := r))
          dsimp only [r, μ_X] at hmin ⊢
          rwa [min_eq_left (le_add_of_nonneg_right zero_le_one)] at hmin
      have hY_int : Tendsto (fun N : ℕ ↦ ∫ ω, Y N ω ∂μ) atTop (𝓝 ((x / μ_X) ^ 2)) := by
        rw [← show ∫ _, (x / μ_X) ^ 2 ∂μ = (x / μ_X) ^ 2 by simp]
        exact tendsto_integral_of_dominated_convergence (fun _ ↦ r)
          (fun N ↦ ((hm_f_inner N x).min measurable_const).aestronglyMeasurable)
          (integrable_const r) (fun N ↦ Eventually.of_forall (hY_bdd N)) hY_lim
      rw [← (ENNReal.tendsto_ofReal hY_int).liminf_eq]
      exact liminf_le_liminf ((eventually_ge_atTop (2 : ℕ)).mono fun N hN ↦
        ENNReal.ofReal_le_ofReal (integral_mono (Integrable.of_bound
          ((hm_f_inner N x).min measurable_const).aestronglyMeasurable r
          (Eventually.of_forall (hY_bdd N))) (hint_inner (by omega) hx.le)
          (fun _ ↦ min_le_left _ _)))
    have hlaw_int : ∫⁻ x, ENNReal.ofReal ((x / μ_X) ^ 2) ∂(lawX μ X) =
        ENNReal.ofReal (ρ / μ_X ^ 2) := by
      have hint_law : Integrable (fun x : ℝ ↦ (x / μ_X) ^ 2) (lawX μ X) := by
        simpa only [div_pow] using ((integrable_sq_lawX_iff hX).mp hsq).div_const (μ_X ^ 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_law (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ← integral_comp_X_zero hX (g := fun x : ℝ ↦ (x / μ_X) ^ 2)
          ((measurable_id.div_const μ_X).pow_const 2)]
      simp only [div_pow, integral_div, ← secondMomentX_def]; rfl
    have h_rhs_eq : (fun N : ℕ ↦ ∫⁻ x, ENNReal.ofReal (f N x) ∂(lawX μ X)) =ᶠ[atTop]
        (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) * modelCoalescenceProb μ X N)) := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
      have hprob_law := hX.isProbabilityMeasure_lawX
      have hint_f : Integrable (f N) (lawX μ X) := Integrable.of_bound
        (hm_prod N).aestronglyMeasurable ((N : ℝ) ^ 2) ((lawX_nonneg_ae hX).mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          simpa using integral_mono_ae (hint_inner (by omega) hx) (integrable_const ((N : ℝ) ^ 2))
            ((hX.partialSum_nonneg_ae _).mono fun _ hS ↦ ratio_div_add_sq_le (by omega) hx hS))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_f
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _),
        mul_modelCoalescenceProb_eq_integral_lawX hX hN]
    exact eventually_lt_of_ofReal_le_liminf (by positivity) hb hb0
      (((hlaw_int ▸ lintegral_mono_ae ((lawX_pos_ae hX).mono h_fatou_pt)).trans
        (lintegral_liminf_le fun N ↦ (hm_prod N).ennreal_ofReal)).trans_eq (liminf_congr h_rhs_eq))
  have hf_high : ∀ c > ρ / μ_X ^ 2,
      ∀ᶠ N : ℕ in atTop, (N : ℝ) * modelCoalescenceProb μ X N < c := by
    intro c hc
    have hcont : ContinuousAt (fun a : ℝ ↦ ρ / a ^ 2) μ_X :=
      continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos hμ_pos).ne'
    obtain ⟨a, hρa_lt, ha_lt⟩ := ((hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds hc) |>.and (Ioo_mem_nhdsLT hμ_pos)).exists
    obtain ⟨q, hq0, hq1, hdec⟩ := hX.exists_prob_partialSum_le_pow_of_lt_mean hint1 ha_lt.1 ha_lt.2
    have hq_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * q ^ N + ρ / a ^ 2) atTop (𝓝 (ρ / a ^ 2)) := by
      simpa only [zero_add] using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0.le hq1).add
        (tendsto_const_nhds (x := ρ / a ^ 2))
    filter_upwards [eventually_ge_atTop (1 : ℕ), hq_lim.eventually (Iio_mem_nhds hρa_lt)]
      with N hN hlt
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let A : Set Ω := {ω | partialSum X N ω ≤ a * (N : ℝ)}
    have hA_meas : MeasurableSet A := measurableSet_le (hX.measurable_partialSum N) measurable_const
    have hint_W2 := integrable_simplicialWeight_pow hX hN 2
    have hpart1 : (N : ℝ) ^ 2 * (∫ ω in A, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 2 ∂μ) ≤
        (N : ℝ) ^ 2 * q ^ N := mul_le_mul_of_nonneg_left
      ((setIntegral_simplicialWeight_pow_le hX hN 2 A).trans (hdec N)) (sq_nonneg _)
    have hpart2 : (N : ℝ) ^ 2 * (∫ ω in Aᶜ, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 2 ∂μ) ≤
        ρ / a ^ 2 := by
      have h1 := setIntegral_mono_ae_restrict hint_W2.integrableOn
        (hsq.div_const (a ^ 2 * (N : ℝ) ^ 2)).integrableOn
        ((ae_restrict_mem hA_meas.compl).mono fun ω (hω : ¬ partialSum X N ω ≤ a * N) ↦ by
          have hsq_le : a ^ 2 * (N : ℝ) ^ 2 ≤ (partialSum X N ω) ^ 2 := by
            rw [← mul_pow]; nlinarith [mul_pos ha_lt.1 hNpos, not_le.mp hω]
          dsimp only; rw [simplicialWeight_apply, div_pow]; have := ha_lt.1
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq_le)
      have h2 : ∫ ω in Aᶜ, (X 0 ω) ^ 2 / (a ^ 2 * (N : ℝ) ^ 2) ∂μ ≤ ρ / (a ^ 2 * (N : ℝ) ^ 2) := by
        dsimp only [ρ]; rw [integral_div, secondMomentX_def]
        exact div_le_div_of_nonneg_right
          (setIntegral_le_integral hsq (Eventually.of_forall fun _ ↦ sq_nonneg _)) (by positivity)
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg (N : ℝ))).trans_eq
        (by field_simp [ha_lt.1.ne', hNpos.ne'])
    rw [modelCoalescenceProb_eq_mul_integral_sq μ X hN,
      show (N : ℝ) * ((N : ℝ) * ∫ ω, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 2 ∂μ) =
        (N : ℝ) ^ 2 * (∫ ω in A, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 2 ∂μ) +
        (N : ℝ) ^ 2 * (∫ ω in Aᶜ, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 2 ∂μ) by
        rw [← mul_add, integral_add_compl hA_meas hint_W2]; ring]; linarith
  exact tendsto_order.mpr ⟨hf_low, hf_high⟩

/-- **Theorem 1(i) (asymptotic equivalence for $c_N$)**: when $\mathbb{E}[X^2] < \infty$,
$c_N \sim \rho / (\mu^2 N)$ as $N \to \infty$. -/
theorem IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_integrable_sq [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) (hsq : Integrable (fun ω ↦ (X 0 ω) ^ 2) μ) :
    (fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
      (fun N : ℕ ↦ secondMomentX μ X / (meanX μ X ^ 2 * (N : ℝ))) := by
  have hμ_pos := hX.meanX_pos (hX.integrable_of_integrable_sq hsq)
  have hρ_pos := hX.secondMomentX_pos hsq
  have hlim := (hX.tendsto_mul_modelCoalescenceProb_of_integrable_sq hsq).div_const
    (secondMomentX μ X / meanX μ X ^ 2)
  rw [div_self (div_pos hρ_pos (sq_pos_of_pos hμ_pos)).ne'] at hlim
  refine isEquivalent_of_tendsto_one
    (hlim.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ ?_))
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]; field_simp [hN0, hμ_pos.ne', hρ_pos.ne']

/-- **Theorem 1(i) (Kingman triple-merger ratio)**: when $\mathbb{E}[X^2] < \infty$,
$\Phi_1^{(N)}(3) / c_N \to 0$ as $N \to \infty$. -/
theorem IsIIDPosSeq.tendsto_modelPhi_three_div_coalescenceProb_of_integrable_sq
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) (hsq : Integrable (fun ω ↦ (X 0 ω) ^ 2) μ) :
    Tendsto (fun N : ℕ ↦ modelPhi μ X N 1 ![3] / modelCoalescenceProb μ X N) atTop (𝓝 0) := by
  have hint1 := hX.integrable_of_integrable_sq hsq; have hμ_pos := hX.meanX_pos hint1
  let a : ℝ := meanX μ X / 2; have ha_pos : 0 < a := half_pos hμ_pos
  obtain ⟨q, hq0, hq1, hdec⟩ :=
    hX.exists_prob_partialSum_le_pow_of_lt_mean hint1 ha_pos (half_lt_self hμ_pos)
  have h_tail_sq : Tendsto (fun L : ℝ ↦ ∫ ω in {ω | L < X 0 ω}, (X 0 ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    refine (tendsto_integral_filter_of_dominated_convergence (fun ω ↦ (X 0 ω) ^ 2)
      (Eventually.of_forall fun L ↦ ((hX.measurable 0).pow_const 2 |>.indicator
        (measurableSet_lt measurable_const (hX.measurable 0))).aestronglyMeasurable)
      (Eventually.of_forall fun L ↦ Eventually.of_forall fun ω ↦ by
        by_cases hm : L < X 0 ω <;> simp [hm, Real.norm_of_nonneg (sq_nonneg _), sq_nonneg _]) hsq
      (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop (X 0 ω)).mono
        fun L hL ↦ by dsimp only; rw [Set.indicator_of_notMem (not_lt.mpr hL)]))).congr
      fun L ↦ integral_indicator (measurableSet_lt measurable_const (hX.measurable 0))
  have h_n2_tail : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * μ.real {ω | a * (N : ℝ) < X 0 ω})
      atTop (𝓝 0) := by
    have htail_N := (h_tail_sq.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha_pos)).div_const
      (a ^ 2); rw [zero_div] at htail_N
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg)
      ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ ?_) htail_N
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hset : (a * (N : ℝ)) ^ 2 * μ.real {ω | a * (N : ℝ) < X 0 ω} ≤
        ∫ ω in {ω | a * (N : ℝ) < X 0 ω}, (X 0 ω) ^ 2 ∂μ := by
      simpa only [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on
        (integrableOn_const (hs := measure_ne_top _ _)) hsq.integrableOn
        (measurableSet_lt measurable_const (hX.measurable 0)) fun _ (hω : a * N < X 0 _) ↦ by
          nlinarith [mul_pos ha_pos hNpos]
    rw [mul_pow, mul_assoc, mul_comm (a ^ 2)] at hset
    exact (le_div_iff₀ (pow_pos ha_pos 2)).mpr hset
  have hint_trunc3 : ∀ {M : ℝ}, 0 ≤ M →
      IntegrableOn (fun ω ↦ (X 0 ω) ^ 3) {ω | X 0 ω ≤ M} μ := fun {M} _ ↦
    Integrable.of_bound ((hX.measurable 0).pow_const 3).aestronglyMeasurable (M ^ 3)
      ((ae_restrict_mem (measurableSet_le (hX.measurable 0) measurable_const)).mp
        ((ae_restrict_of_ae (hX.nonneg_ae_all 0)).mono fun _ hX0 (hmem : X 0 _ ≤ M) ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg hX0 3)]; exact pow_le_pow_left₀ hX0 hmem 3))
  have h_trunc3 : Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∫ ω in {ω | X 0 ω ≤ a * (N : ℝ)}, (X 0 ω) ^ 3 ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
      (h_tail_sq.eventually (Iio_mem_nhds (div_pos hε (by linarith : 0 < 2 * a))))
    let L : ℝ := max 1 L₀; have hL_pos : 0 < L := zero_lt_one.trans_le (le_max_left 1 L₀)
    have h_tail_L : ∫ ω in {ω | L < X 0 ω}, (X 0 ω) ^ 2 ∂μ < ε / (2 * a) :=
      (setIntegral_mono_set hsq.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ (hω : L < X 0 _) ↦ (le_max_right 1 L₀).trans_lt hω)).trans_lt
        (hL₀ L₀ le_rfl)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * L * (secondMomentX μ X + 1) / ε)
    refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    let C_L : Set Ω := {ω | L < X 0 ω}
    have hC_L : MeasurableSet C_L := measurableSet_lt measurable_const (hX.measurable 0)
    have hg_int := (hsq.const_mul L).add ((hsq.indicator hC_L).const_mul (a * (N : ℝ)))
    have hle_int : ∫ ω in {ω | X 0 ω ≤ a * (N : ℝ)}, (X 0 ω) ^ 3 ∂μ ≤
        L * secondMomentX μ X + a * (N : ℝ) * ∫ ω in C_L, (X 0 ω) ^ 2 ∂μ := by
      calc ∫ ω in {ω | X 0 ω ≤ a * (N : ℝ)}, (X 0 ω) ^ 3 ∂μ
          ≤ ∫ ω in {ω | X 0 ω ≤ a * (N : ℝ)},
              L * (X 0 ω) ^ 2 + a * (N : ℝ) * C_L.indicator (fun ω ↦ (X 0 ω) ^ 2) ω ∂μ :=
            setIntegral_mono_ae_restrict (hint_trunc3 (by positivity)) hg_int.integrableOn
              ((ae_restrict_mem (measurableSet_le (hX.measurable 0) measurable_const)).mp
                ((ae_restrict_of_ae (hX.nonneg_ae_all 0)).mono fun ω _ (h1 : X 0 ω ≤ a * N) ↦ by
                  dsimp only; rw [pow_succ']
                  by_cases h2 : X 0 ω ≤ L
                  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
                      (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _))
                  · rw [Set.indicator_of_mem (lt_of_not_ge h2)]
                    exact le_add_of_nonneg_of_le (mul_nonneg hL_pos.le (sq_nonneg _))
                      (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))))
        _ ≤ ∫ ω, L * (X 0 ω) ^ 2 + a * (N : ℝ) * C_L.indicator (fun ω ↦ (X 0 ω) ^ 2) ω ∂μ :=
            setIntegral_le_integral hg_int (Eventually.of_forall fun _ ↦ add_nonneg
              (mul_nonneg hL_pos.le (sq_nonneg _))
              (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)))
        _ = L * secondMomentX μ X + a * (N : ℝ) * ∫ ω in C_L, (X 0 ω) ^ 2 ∂μ := by
            rw [integral_add (hsq.const_mul L) ((hsq.indicator hC_L).const_mul _),
              integral_const_mul, integral_const_mul, ← secondMomentX_def, integral_indicator hC_L]
    have hnn : 0 ≤ (N : ℝ)⁻¹ * ∫ ω in {ω | X 0 ω ≤ a * (N : ℝ)}, (X 0 ω) ^ 3 ∂μ :=
      mul_nonneg (inv_nonneg.mpr hNpos.le) (setIntegral_nonneg_of_ae_restrict
        (ae_restrict_of_ae ((hX.nonneg_ae_all 0).mono fun _ h ↦ pow_nonneg h 3)))
    have hN_ge : 2 * L * (secondMomentX μ X + 1) / ε ≤ (N : ℝ) :=
      hN₀.trans (by exact_mod_cast (le_max_right 1 N₀).trans hN)
    have ht1 : (N : ℝ)⁻¹ * (L * secondMomentX μ X) < ε / 2 := by
      rw [inv_mul_eq_div, div_lt_iff₀ hNpos]; nlinarith [hL_pos, (div_le_iff₀ hε).mp hN_ge]
    have ht2 : (N : ℝ)⁻¹ * (a * (N : ℝ) * ∫ ω in C_L, (X 0 ω) ^ 2 ∂μ) < ε / 2 := by
      rw [show (N : ℝ)⁻¹ * (a * (N : ℝ) * ∫ ω in C_L, (X 0 ω) ^ 2 ∂μ) =
          a * ∫ ω in C_L, (X 0 ω) ^ 2 ∂μ by field_simp [hNpos.ne']]
      exact (mul_lt_mul_of_pos_left h_tail_L ha_pos).trans_eq (by field_simp [ha_pos.ne'])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hm := mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hNpos.le)
    rw [mul_add] at hm; linarith
  have hN2W3 : Tendsto (fun N : ℕ ↦ (N : ℝ) * modelPhi μ X N 1 ![3]) atTop (𝓝 0) := by
    have h_upper : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * q ^ N +
        (a ^ 3)⁻¹ * ((N : ℝ)⁻¹ * ∫ ω in {ω | X 0 ω ≤ a * (N : ℝ)}, (X 0 ω) ^ 3 ∂μ) +
        (N : ℝ) ^ 2 * μ.real {ω | a * (N : ℝ) < X 0 ω}) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using ((tendsto_pow_const_mul_const_pow_of_lt_one 2
        hq0.le hq1).add (h_trunc3.const_mul (a ^ 3)⁻¹)).add h_n2_tail
    refine squeeze_zero' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦
        mul_nonneg (Nat.cast_nonneg N) (modelPhi_three_nonneg hX hN))
      ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ ?_) h_upper
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hint_W3 := integrable_simplicialWeight_pow hX hN 3
    let A : Set Ω := {ω | partialSum X N ω ≤ a * (N : ℝ)}
    let B : Set Ω := {ω | X 0 ω ≤ a * (N : ℝ)}
    have hA : MeasurableSet A := measurableSet_le (hX.measurable_partialSum N) measurable_const
    have hB : MeasurableSet B := measurableSet_le (hX.measurable 0) measurable_const
    have hcomp : Aᶜ = (Aᶜ ∩ B) ∪ (Aᶜ ∩ Bᶜ) := by ext ω; simp
    have hdisj : Disjoint (Aᶜ ∩ B) (Aᶜ ∩ Bᶜ) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hIA : ∫ ω in A, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 3 ∂μ ≤ q ^ N :=
      (setIntegral_simplicialWeight_pow_le hX hN 3 A).trans (hdec N)
    have hIB : ∫ ω in Aᶜ ∩ B, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 3 ∂μ ≤
        (∫ ω in B, (X 0 ω) ^ 3 ∂μ) / (a * (N : ℝ)) ^ 3 := by
      refine (setIntegral_mono_ae_restrict hint_W3.integrableOn
        (((hint_trunc3 (by positivity)).mono_set inter_subset_right).div_const
          ((a * (N : ℝ)) ^ 3))
        ((ae_restrict_mem (hA.compl.inter hB)).mp ((ae_restrict_of_ae (hX.nonneg_ae_all 0)).mono
          fun ω hX0 hmem ↦ by
            dsimp only; rw [simplicialWeight_apply, div_pow]
            exact div_le_div_of_nonneg_left (pow_nonneg hX0 3) (by positivity)
              (pow_le_pow_left₀ (by positivity) (not_le.mp hmem.1).le 3)))).trans ?_
      rw [integral_div]
      exact div_le_div_of_nonneg_right (setIntegral_mono_set (hint_trunc3 (by positivity))
        ((ae_restrict_mem hB).mp ((ae_restrict_of_ae (hX.nonneg_ae_all 0)).mono
          fun _ h _ ↦ pow_nonneg h 3)) (Eventually.of_forall inter_subset_right)) (by positivity)
    have hIC : ∫ ω in Aᶜ ∩ Bᶜ, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 3 ∂μ ≤
        μ.real {ω | a * (N : ℝ) < X 0 ω} :=
      (setIntegral_simplicialWeight_pow_le hX hN 3 (Aᶜ ∩ Bᶜ)).trans (by
        rw [show {ω | a * (N : ℝ) < X 0 ω} = Bᶜ by ext; simp [B]]
        exact measureReal_mono inter_subset_right)
    have hAc : ∫ ω in Aᶜ, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 3 ∂μ =
        ∫ ω in Aᶜ ∩ B, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 3 ∂μ +
        ∫ ω in Aᶜ ∩ Bᶜ, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 3 ∂μ := by
      conv_lhs => rw [hcomp]
      rw [setIntegral_union hdisj (hA.compl.inter hB.compl) hint_W3.integrableOn
        hint_W3.integrableOn]
    have hsplit : ∫ ω, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 3 ∂μ =
        ∫ ω in A, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 3 ∂μ +
        ∫ ω in Aᶜ ∩ B, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 3 ∂μ +
        ∫ ω in Aᶜ ∩ Bᶜ, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 3 ∂μ := by
      linarith [integral_add_compl hA hint_W3, hAc]
    have hphi3 : (N : ℝ) * modelPhi μ X N 1 ![3] =
        (N : ℝ) ^ 2 * ∫ ω, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 3 ∂μ := by
      rw [modelPhi_of_le μ X hN ![3], Nat.descFactorial_one, sq, mul_assoc]
      congr 2; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)
    have h2 := mul_le_mul_of_nonneg_left
      (hsplit ▸ add_le_add (add_le_add hIA hIB) hIC) (sq_nonneg (N : ℝ))
    rw [← hphi3] at h2; refine h2.trans_eq ?_; dsimp only [B]; rw [mul_pow]
    field_simp [ha_pos.ne', hNpos.ne']
  refine squeeze_zero' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦
      div_nonneg (modelPhi_three_nonneg hX hN) (modelCoalescenceProb_pos hX hN).le)
    ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ ?_) hN2W3
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact (div_le_div_of_nonneg_left (modelPhi_three_nonneg hX hN) (one_div_pos.mpr hNpos)
    (one_div_le_modelCoalescenceProb hX hN)).trans_eq (by field_simp [hNpos.ne'])

/-- **Theorem 1(i) ($c_N \to 0$)**: when $\mathbb{E}[X^2] < \infty$, $c_N \to 0$. -/
theorem IsIIDPosSeq.tendsto_modelCoalescenceProb_zero_of_integrable_sq [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) (hsq : Integrable (fun ω ↦ (X 0 ω) ^ 2) μ) :
    Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) :=
  ((hX.tendsto_mul_modelCoalescenceProb_of_integrable_sq hsq).div_atTop
    tendsto_natCast_atTop_atTop).congr' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)))

/-- **Theorem 1(i) (Kingman domain of attraction)**: when $\mathbb{E}[X^2] < \infty$, the model
lies in the domain of attraction of Kingman's coalescent along time scales $c_{N + 1}$. -/
theorem IsIIDPosSeq.inContinuousDomainOfAttraction_kingman_of_integrable_sq
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) (hsq : Integrable (fun ω ↦ (X 0 ω) ^ 2) μ) :
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
      (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw :=
  inContinuousDomainOfAttraction_kingman_of_ratio hX
    (hX.tendsto_modelCoalescenceProb_zero_of_integrable_sq hsq)
    (hX.tendsto_modelPhi_three_div_coalescenceProb_of_integrable_sq hsq)

/-- **Theorem 1(i) (full statement under $\mathbb{E}[X^2] < \infty$)**: Kingman attraction,
$c_N \sim \rho / (\mu^2 N)$, and $c_N \to 0$. -/
theorem IsIIDPosSeq.theorem1_part_i_of_integrable_sq [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) (hsq : Integrable (fun ω ↦ (X 0 ω) ^ 2) μ) :
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
        (fun N : ℕ ↦ secondMomentX μ X / (meanX μ X ^ 2 * (N : ℝ)))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) :=
  ⟨hX.inContinuousDomainOfAttraction_kingman_of_integrable_sq hsq,
    hX.isEquivalent_modelCoalescenceProb_of_integrable_sq hsq,
    hX.tendsto_modelCoalescenceProb_zero_of_integrable_sq hsq⟩

/-- **Theorem 1(i) (regular-tail corollary for $\alpha > 2$)**: if
$\mathbb{P}(X_0 > x) \sim x^{-\alpha} \ell(x)$ with $\alpha > 2$, then Kingman attraction,
$c_N \sim \rho / (\mu^2 N)$, and $c_N \to 0$ hold. -/
theorem IsIIDPosSeq.theorem1_part_i_of_hasRegularTail [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {α : ℝ} {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ) (hα : 2 < α) :
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
        (fun N : ℕ ↦ secondMomentX μ X / (meanX μ X ^ 2 * (N : ℝ)))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) :=
  hX.theorem1_part_i_of_integrable_sq (integrable_sq_of_hasRegularTail_gt_two hX ht hα).1

end Theorem1PartI


end Papers.arxiv_2106_10939
