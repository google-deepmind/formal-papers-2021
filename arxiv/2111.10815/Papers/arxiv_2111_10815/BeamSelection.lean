module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Baccelli, B. Liu, L. Decreusefond, R.
   Song, "A User Centric Blockage Model for Wireless Networks", arXiv:2111.10815 (v2),
   https://arxiv.org/abs/2111.10815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10815.Beamforming
public import Mathlib.Probability.Distributions.Uniform

import Papers.arxiv_2111_10815.Interference

/-!
# Best Beam Selection, Random Beam Baseline, and Beam Switching

Formalizes Sections V.D–V.E and Section VI of Baccelli–Liu–Decreusefond–Song (`arXiv:2111.10815v2`):
inclusion–exclusion coverage probability under Max-SIR best beam selection (Eq. (25),
`\label{bestb}`), random beam selection baseline and dominance, conditional beam-switching coverage
(Eq. (26)) and outage-conditioned switching, binary-tree LCA correlation decay, and the 16-beam
benchmark example.

## Main declarations

- `Papers.arxiv_2111_10815.bestBeamCoverage`,
  `Papers.arxiv_2111_10815.bestBeamCoverage_eq_sum_powersetCard`,
  `Papers.arxiv_2111_10815.bestBeamCoverage_eq_prob`,
  `Papers.arxiv_2111_10815.bestBeamCoverage_eq_prob_max`: Max-SIR best beam selection coverage
  probability formula and probabilistic derivation (Eq. (25)).
- `Papers.arxiv_2111_10815.randomBeamCoverage`,
  `Papers.arxiv_2111_10815.randomBeamCoverage_eq_prob`,
  `Papers.arxiv_2111_10815.randomBeamCoverage_le_bestBeamCoverage`: random beam selection coverage
  and dominance of best beam selection (Section V.E).
- `Papers.arxiv_2111_10815.beamSwitchCondCoverage`,
  `Papers.arxiv_2111_10815.beamSwitchCondCoverage_eq_cond_prob`,
  `Papers.arxiv_2111_10815.beamSwitchOutage_eq_cond_prob`,
  `Papers.arxiv_2111_10815.beamLcaDepth`,
  `Papers.arxiv_2111_10815.beamSwitchCondCoverage_opposite_half`,
  `Papers.arxiv_2111_10815.randomBeamCoverage_le_beamSwitchCondCoverage`,
  `Papers.arxiv_2111_10815.beamSwitchCondCoverage_antitone_lcaDepth`,
  `Papers.arxiv_2111_10815.beamSwitchCondCoverage_antitone`,
  `Papers.arxiv_2111_10815.beamforming_sixteen_beam_example`: conditional beam-switching coverage
  (Eq. (26)), binary-tree LCA correlation decay, and 16-beam correlation hierarchy (Section VI).

## Source correspondence

- `cas_model_final_V6.tex`:
  - Section V.D, `\label{bestb}`, Eq. (25) (lines 843–861): `bestBeamCoverage`,
    `bestBeamCoverage_eq_sum_powersetCard`, `bestBeamCoverage_eq_prob`,
    `bestBeamCoverage_eq_prob_max`.
  - Section V.E (lines 873–881): `randomBeamCoverage`, `randomBeamCoverage_eq_prob`,
    `randomBeamCoverage_le_bestBeamCoverage_of_prob`, `randomBeamCoverage_le_bestBeamCoverage`.
  - Section VI, Eq. (26) (lines 921–970): `beamSwitchCondCoverage`,
    `beamSwitchCondCoverage_self`, `beamSwitchCondCoverage_eq_add_single`,
    `beamSwitchCondCoverage_eq_cond_prob`, `beamSwitchOutage_eq_cond_prob`, `beamLcaDepth`,
    `beamSwitchCondCoverage_opposite_half`, `randomBeamCoverage_le_beamSwitchCondCoverage`,
    `beamSwitchCondCoverage_antitone_lcaDepth`, `beamSwitchCondCoverage_antitone`,
    `beamforming_sixteen_beam_example`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_10815

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

private lemma expMeasure_real_Iio_one {y : ℝ} (hy : 0 ≤ y) :
    (expMeasure 1).real (Iio y) = 1 - Real.exp (-y) := by
  have := isProbabilityMeasure_expMeasure one_pos
  rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici, measureReal_Ici_expMeasure_one hy]

/-! ### Best Beam Selection and Random Beam Selection Coverage -/

/-- Downlink `θ`-coverage probability under Max-SIR best beam selection (`\label{bestb}`, Eq. (25)).
-/
def bestBeamCoverage {k : ℕ} (L₁ : (Fin (2 ^ k) → ℝ) → ℝ) (theta G : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 ^ k)))).filter Finset.Nonempty,
    (-1 : ℝ) ^ (S.card + 1) * L₁ (fun l ↦ if l ∈ S then theta / G else 0)

theorem bestBeamCoverage_def {k : ℕ} (L₁ : (Fin (2 ^ k) → ℝ) → ℝ) (theta G : ℝ) :
    bestBeamCoverage L₁ theta G =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 ^ k)))).filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card + 1) * L₁ (fun l ↦ if l ∈ S then theta / G else 0) := by
  rfl

/-- Cardinality-grouped inclusion–exclusion sum matching Eq. (25) literally. -/
theorem bestBeamCoverage_eq_sum_powersetCard {k : ℕ} (L₁ : (Fin (2 ^ k) → ℝ) → ℝ)
    (theta G : ℝ) :
    bestBeamCoverage L₁ theta G =
      - ∑ j ∈ Finset.Icc 1 (2 ^ k), (-1 : ℝ) ^ j *
          ∑ S ∈ Finset.powersetCard j Finset.univ, L₁ (fun l ↦ if l ∈ S then theta / G else 0) := by
  classical
  have hpart : (Finset.univ : Finset (Finset (Fin (2 ^ k)))).filter Finset.Nonempty =
      (Finset.Icc 1 (2 ^ k)).biUnion (fun j ↦ Finset.powersetCard j Finset.univ) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ, Finset.nonempty_iff_ne_empty]
    exact ⟨fun hS ↦ ⟨S.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS),
      by simpa using Finset.card_le_univ S⟩, rfl⟩,
      fun ⟨j, ⟨hj1, _⟩, hj2⟩ ↦ (Finset.card_pos.mp (hj2 ▸ hj1)).ne_empty⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (2 ^ k) : Set ℕ)
      (fun j ↦ Finset.powersetCard j (Finset.univ : Finset (Fin (2 ^ k)))) := fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_left.mpr fun S h1 h2 ↦ hne (by
      rw [Finset.mem_powersetCard] at h1 h2; exact h1.2.symm.trans h2.2)
  rw [bestBeamCoverage_def, hpart, Finset.sum_biUnion hdisj, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powersetCard] at hS
  rw [hS.2, pow_succ']; ring

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, f i ≤ 1) : ∏ i ∈ S, f i ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma prob_forall_mem_expMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {I₁ : Ω → Fin (2 ^ k) → ℝ}
    (hI_meas : ∀ l, Measurable (fun ω ↦ I₁ ω l)) (hI_nonneg : ∀ l, 0 ≤ᵐ[μ] fun ω ↦ I₁ ω l)
    {h : Ω → Fin (2 ^ k) → ℝ} (hh_indep : iIndepFun (fun l ω ↦ h ω l) μ)
    (hh_law : ∀ l, HasLaw (fun ω ↦ h ω l) (expMeasure 1) μ) (hIndep : IndepFun h I₁ μ)
    (S : Finset (Fin (2 ^ k))) (A : ℝ → Set ℝ) (φ : ℝ → ℝ)
    (hAm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ A p.2})
    (hA_val : ∀ y, 0 ≤ y → (expMeasure 1) (A y) = ENNReal.ofReal (φ y))
    (hφ0 : ∀ y, 0 ≤ y → 0 ≤ φ y) (hφ1 : ∀ y, 0 ≤ y → φ y ≤ 1) (hφm : Measurable φ) :
    μ.real {ω | ∀ l ∈ S, h ω l ∈ A (I₁ ω l)} = ∫ ω, ∏ l ∈ S, φ (I₁ ω l) ∂μ := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  have hI_m : Measurable I₁ := measurable_pi_iff.mpr hI_meas
  have hI_ae : AEMeasurable I₁ μ := hI_m.aemeasurable
  have hh_ae : AEMeasurable h μ := AEMeasurable.of_eval fun l ↦ (hh_law l).aemeasurable
  have hmap_h : μ.map h = Measure.pi (fun _ : Fin (2 ^ k) ↦ expMeasure 1) := by
    rw [hh_indep.map_fun_eq_pi_map (fun l ↦ (hh_law l).aemeasurable)]
    congr 1; funext l; exact (hh_law l).map_eq
  let E : Set ((Fin (2 ^ k) → ℝ) × (Fin (2 ^ k) → ℝ)) := {p | ∀ l ∈ S, p.1 l ∈ A (p.2 l)}
  have hEm : MeasurableSet E := by
    rw [show E = ⋂ l ∈ (S : Set (Fin (2 ^ k))),
        (fun p : (Fin (2 ^ k) → ℝ) × (Fin (2 ^ k) → ℝ) ↦ (p.1 l, p.2 l)) ⁻¹'
          {q : ℝ × ℝ | q.1 ∈ A q.2} by ext p; simp [E]]
    refine MeasurableSet.biInter S.countable_toSet fun l _ ↦ hAm.preimage ?_
    exact (measurable_pi_apply l (X := fun _ : Fin (2 ^ k) ↦ ℝ) |>.comp measurable_fst).prodMk
      (measurable_pi_apply l (X := fun _ : Fin (2 ^ k) ↦ ℝ) |>.comp measurable_snd)
  have hnn_map : ∀ᵐ x ∂μ.map I₁, ∀ l, 0 ≤ x l := ae_all_iff.mpr fun l ↦
    (ae_map_iff hI_ae (measurableSet_Ici.preimage (measurable_pi_apply l))).mpr (hI_nonneg l)
  have h_enn : μ {ω | ∀ l ∈ S, h ω l ∈ A (I₁ ω l)} =
      ∫⁻ x, ∏ l ∈ S, ENNReal.ofReal (φ (x l)) ∂(μ.map I₁) := by
    rw [show {ω | ∀ l ∈ S, h ω l ∈ A (I₁ ω l)} = (fun ω ↦ (h ω, I₁ ω)) ⁻¹' E from rfl,
      ← Measure.map_apply_of_aemeasurable (hh_ae.prodMk hI_ae) hEm,
      hIndep.map_prod_eq_prod_map_map hh_ae hI_ae, hmap_h, Measure.prod_apply_symm hEm]
    refine lintegral_congr_ae ?_; filter_upwards [hnn_map] with x hx
    change (Measure.pi fun _ : Fin (2 ^ k) ↦ expMeasure 1) ((S : Set (Fin (2 ^ k))).pi
      fun l ↦ A (x l)) = _
    rw [Measure.pi_pi_finset]
    exact Finset.prod_congr rfl fun l _ ↦ hA_val (x l) (hx l)
  have hint_prod : Integrable (fun ω ↦ ∏ l ∈ S, φ (I₁ ω l)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (Finset.measurable_prod _ fun l _ ↦
      hφm.comp (hI_meas l)).aestronglyMeasurable ?_
    filter_upwards [ae_all_iff.mpr hI_nonneg] with ω hω
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun l _ ↦ hφ0 _ (hω l))]
    exact finset_prod_le_one_of_nonneg S (fun l ↦ φ (I₁ ω l))
      (fun l _ ↦ hφ0 _ (hω l)) (fun l _ ↦ hφ1 _ (hω l))
  have hnn_int : 0 ≤ᵐ[μ] fun ω ↦ ∏ l ∈ S, φ (I₁ ω l) := by
    filter_upwards [ae_all_iff.mpr hI_nonneg] with ω hω
    exact Finset.prod_nonneg fun l _ ↦ hφ0 _ (hω l)
  have hm_prod : Measurable (fun a : Fin (2 ^ k) → ℝ ↦ ENNReal.ofReal (∏ i ∈ S, φ (a i))) :=
    Measurable.ennreal_ofReal (Finset.measurable_prod S fun l _ ↦ hφm.comp (measurable_pi_apply l))
  rw [measureReal_def, h_enn, lintegral_congr_ae (hnn_map.mono fun x hx ↦
      (ENNReal.ofReal_prod_of_nonneg fun l _ ↦ hφ0 (x l) (hx l)).symm),
    lintegral_map hm_prod hI_m,
    ← ofReal_integral_eq_lintegral_ofReal hint_prod hnn_int,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_int)]

private lemma prob_forall_exp_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {I₁ : Ω → Fin (2 ^ k) → ℝ}
    (hI_meas : ∀ l, Measurable (fun ω ↦ I₁ ω l)) (hI_nonneg : ∀ l, 0 ≤ᵐ[μ] fun ω ↦ I₁ ω l)
    {h : Ω → Fin (2 ^ k) → ℝ} (hh_indep : iIndepFun (fun l ω ↦ h ω l) μ)
    (hh_law : ∀ l, HasLaw (fun ω ↦ h ω l) (expMeasure 1) μ) (hIndep : IndepFun h I₁ μ)
    (S : Finset (Fin (2 ^ k))) {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    μ.real {ω | ∀ l ∈ S, theta * I₁ ω l ≤ G * h ω l} =
      ∫ ω, Real.exp (- ∑ l ∈ S, (theta / G) * I₁ ω l) ∂μ := by
  have hc : 0 ≤ theta / G := div_nonneg htheta hG.le
  have hset : {ω | ∀ l ∈ S, theta * I₁ ω l ≤ G * h ω l} =
      {ω | ∀ l ∈ S, h ω l ∈ Ici ((theta / G) * I₁ ω l)} := by
    ext ω; simp only [mem_ofPred_eq, mem_Ici]; refine forall₂_congr fun l _ ↦ ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hG, mul_comm G]
  rw [hset, prob_forall_mem_expMeasure hI_meas hI_nonneg hh_indep hh_law hIndep S
    (fun y ↦ Ici ((theta / G) * y)) (fun y ↦ Real.exp (-(theta / G) * y))
    (measurableSet_le (measurable_const.mul measurable_snd) measurable_fst)
    (fun y hy ↦ by
      have := isProbabilityMeasure_expMeasure zero_lt_one
      simp only [neg_mul]
      rw [← measureReal_Ici_expMeasure_one (mul_nonneg hc hy), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)])
    (fun _ _ ↦ (Real.exp_pos _).le)
    (fun y hy ↦ Real.exp_le_one_iff.mpr (by nlinarith)) (by fun_prop)]
  simp only [← Real.exp_sum, Finset.sum_neg_distrib, neg_mul]

private lemma prob_forall_exp_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {I₁ : Ω → Fin (2 ^ k) → ℝ}
    (hI_meas : ∀ l, Measurable (fun ω ↦ I₁ ω l)) (hI_nonneg : ∀ l, 0 ≤ᵐ[μ] fun ω ↦ I₁ ω l)
    {h : Ω → Fin (2 ^ k) → ℝ} (hh_indep : iIndepFun (fun l ω ↦ h ω l) μ)
    (hh_law : ∀ l, HasLaw (fun ω ↦ h ω l) (expMeasure 1) μ) (hIndep : IndepFun h I₁ μ)
    (S : Finset (Fin (2 ^ k))) {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    μ.real {ω | ∀ l ∈ S, theta * I₁ ω l < G * h ω l} =
      ∫ ω, Real.exp (- ∑ l ∈ S, (theta / G) * I₁ ω l) ∂μ := by
  have hc : 0 ≤ theta / G := div_nonneg htheta hG.le
  have hset : {ω | ∀ l ∈ S, theta * I₁ ω l < G * h ω l} =
      {ω | ∀ l ∈ S, h ω l ∈ Ioi ((theta / G) * I₁ ω l)} := by
    ext ω; simp only [mem_ofPred_eq, mem_Ioi]; refine forall₂_congr fun l _ ↦ ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hG, mul_comm G]
  rw [hset, prob_forall_mem_expMeasure hI_meas hI_nonneg hh_indep hh_law hIndep S
    (fun y ↦ Ioi ((theta / G) * y)) (fun y ↦ Real.exp (-(theta / G) * y))
    (measurableSet_lt (measurable_const.mul measurable_snd) measurable_fst)
    (fun y hy ↦ by
      have := isProbabilityMeasure_expMeasure zero_lt_one
      simp only [neg_mul]
      rw [← measureReal_Ioi_expMeasure_one (mul_nonneg hc hy), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)])
    (fun _ _ ↦ (Real.exp_pos _).le)
    (fun y hy ↦ Real.exp_le_one_iff.mpr (by nlinarith)) (by fun_prop)]
  simp only [← Real.exp_sum, Finset.sum_neg_distrib, neg_mul]

/-- Best-beam coverage probability formula (Eq. (25), `\label{bestb}`). -/
theorem bestBeamCoverage_eq_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {I₁ : Ω → Fin (2 ^ k) → ℝ}
    (hI_meas : ∀ l, Measurable (fun ω ↦ I₁ ω l)) (hI_nonneg : ∀ l, 0 ≤ᵐ[μ] fun ω ↦ I₁ ω l)
    {h : Ω → Fin (2 ^ k) → ℝ} (hh_indep : iIndepFun (fun l ω ↦ h ω l) μ)
    (hh_law : ∀ l, HasLaw (fun ω ↦ h ω l) (expMeasure 1) μ) (hIndep : IndepFun h I₁ μ)
    {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    1 - μ.real {ω | ∀ l : Fin (2 ^ k), G * h ω l < theta * I₁ ω l} =
      1 - ∫ ω, ∏ l : Fin (2 ^ k), (1 - Real.exp (-(theta / G) * I₁ ω l)) ∂μ ∧
    1 - ∫ ω, ∏ l : Fin (2 ^ k), (1 - Real.exp (-(theta / G) * I₁ ω l)) ∂μ =
      bestBeamCoverage (fun s ↦ ∫ ω, Real.exp (- ∑ l : Fin (2 ^ k), s l * I₁ ω l) ∂μ) theta G := by
  have hc : 0 ≤ theta / G := div_nonneg htheta hG.le
  have h1 : μ.real {ω | ∀ l : Fin (2 ^ k), G * h ω l < theta * I₁ ω l} =
      ∫ ω, ∏ l : Fin (2 ^ k), (1 - Real.exp (-(theta / G) * I₁ ω l)) ∂μ := by
    rw [show {ω | ∀ l : Fin (2 ^ k), G * h ω l < theta * I₁ ω l} =
      {ω | ∀ l ∈ (Finset.univ : Finset (Fin (2 ^ k))), h ω l ∈ Iio ((theta / G) * I₁ ω l)} by
      ext ω; simp only [Finset.mem_univ, forall_true_left, mem_Iio]
      exact forall_congr' fun l ↦ by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hG, mul_comm G]]
    refine prob_forall_mem_expMeasure hI_meas hI_nonneg hh_indep hh_law hIndep Finset.univ
      (fun y ↦ Iio ((theta / G) * y)) (fun y ↦ 1 - Real.exp (-(theta / G) * y))
      (measurableSet_lt measurable_fst (measurable_const.mul measurable_snd))
      (fun y hy ↦ by
        have := isProbabilityMeasure_expMeasure zero_lt_one
        simp only [neg_mul]
        rw [← expMeasure_real_Iio_one (mul_nonneg hc hy), measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)])
      (fun y hy ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
      (fun y _ ↦ sub_le_self _ (Real.exp_pos _).le) (by fun_prop)
  refine ⟨by rw [h1], ?_⟩
  have h_exp : ∀ ω, 1 - ∏ l : Fin (2 ^ k), (1 - Real.exp (-(theta / G) * I₁ ω l)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 ^ k)))).filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card + 1) *
          Real.exp (- ∑ l : Fin (2 ^ k), (if l ∈ S then theta / G else 0) * I₁ ω l) := by
    intro ω; rw [Finset.prod_sub]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 ^ k))).powerset
      (fun S ↦ (-1 : ℝ) ^ S.card * ∏ l ∈ S, Real.exp (-(theta / G) * I₁ ω l))
      (Finset.mem_powerset.mpr (Finset.empty_subset _))
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty, mul_one] at hsplit
    have hfilt : (Finset.univ : Finset (Fin (2 ^ k))).powerset.erase ∅ =
        (Finset.univ : Finset (Finset (Fin (2 ^ k)))).filter Finset.Nonempty := by
      ext S; simp [Finset.nonempty_iff_ne_empty]
    simp only [Finset.prod_const_one, mul_one]
    rw [← hsplit, sub_add_cancel_left, hfilt, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [← Real.exp_sum, ite_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_neg_distrib, neg_mul,
      neg_mul_eq_mul_neg, pow_succ']; ring
  have hint_prod :
      Integrable (fun ω ↦ ∏ l : Fin (2 ^ k), (1 - Real.exp (-(theta / G) * I₁ ω l))) μ := by
    refine (integrable_const (1 : ℝ)).mono' (Finset.measurable_prod _ fun _ _ ↦
      by fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_all_iff.mpr hI_nonneg] with ω hω
    have hb : ∀ l, 0 ≤ 1 - Real.exp (-(theta / G) * I₁ ω l) ∧
        1 - Real.exp (-(theta / G) * I₁ ω l) ≤ 1 := fun l ↦ by
      have h0l : (0 : ℝ) ≤ I₁ ω l := hω l
      exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)),
        sub_le_self _ (Real.exp_pos _).le⟩
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun l _ ↦ (hb l).1)]
    exact finset_prod_le_one_of_nonneg Finset.univ
      (fun l ↦ 1 - Real.exp (-(theta / G) * I₁ ω l))
      (fun l _ ↦ (hb l).1) (fun l _ ↦ (hb l).2)
  have hint_S : ∀ S : Finset (Fin (2 ^ k)), Integrable (fun ω ↦ (-1 : ℝ) ^ (S.card + 1) *
      Real.exp (- ∑ l : Fin (2 ^ k), (if l ∈ S then theta / G else 0) * I₁ ω l)) μ := fun S ↦
    ((integrable_const (1 : ℝ)).mono' (by fun_prop) (by
      filter_upwards [ae_all_iff.mpr hI_nonneg] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (Finset.sum_nonneg fun l _ ↦ by
        have h0l : (0 : ℝ) ≤ I₁ ω l := hω l
        split_ifs <;> [exact mul_nonneg hc h0l; exact (zero_mul _).ge]))).const_mul _
  rw [show (1 : ℝ) - ∫ ω, ∏ l, (1 - Real.exp (-(theta / G) * I₁ ω l)) ∂μ =
      ∫ ω, (1 - ∏ l, (1 - Real.exp (-(theta / G) * I₁ ω l))) ∂μ from
    by rw [integral_sub (integrable_const 1) hint_prod, integral_const, probReal_univ,
      smul_eq_mul, one_mul]]
  simp_rw [h_exp]; rw [integral_finsetSum _ fun S _ ↦ hint_S S]
  exact Finset.sum_congr rfl fun S _ ↦ integral_const_mul _ _

/-- SIR-maximum formulation of Eq. (25) when interferences are a.s. positive. -/
theorem bestBeamCoverage_eq_prob_max {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {I₁ : Ω → Fin (2 ^ k) → ℝ}
    (hI_meas : ∀ l, Measurable (fun ω ↦ I₁ ω l)) (hI_pos : ∀ l, ∀ᵐ ω ∂μ, 0 < I₁ ω l)
    {h : Ω → Fin (2 ^ k) → ℝ} (hh_indep : iIndepFun (fun l ω ↦ h ω l) μ)
    (hh_law : ∀ l, HasLaw (fun ω ↦ h ω l) (expMeasure 1) μ) (hIndep : IndepFun h I₁ μ)
    {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    1 - μ.real {ω | (Finset.univ.image fun l ↦ G * h ω l / I₁ ω l).max'
        (Finset.univ_nonempty.image _) < theta} =
      bestBeamCoverage (fun s ↦ ∫ ω, Real.exp (- ∑ l : Fin (2 ^ k), s l * I₁ ω l) ∂μ) theta G := by
  have hI_nn : ∀ l, 0 ≤ᵐ[μ] fun ω ↦ I₁ ω l := fun l ↦ (hI_pos l).mono fun _ h ↦ h.le
  have hae : {ω | (Finset.univ.image fun l ↦ G * h ω l / I₁ ω l).max'
      (Finset.univ_nonempty.image _) < theta} =ᵐ[μ]
      {ω | ∀ l : Fin (2 ^ k), G * h ω l < theta * I₁ ω l} := by
    filter_upwards [ae_all_iff.mpr hI_pos] with ω hω
    simp only [Finset.max'_lt_iff, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    exact forall_congr' fun l ↦ div_lt_iff₀ (hω l)
  rw [measureReal_congr hae]
  have hb := bestBeamCoverage_eq_prob hI_meas hI_nn hh_indep hh_law hIndep htheta hG
  exact hb.1.trans hb.2

/-- Random beam selection coverage probability `ℒ_1(θ / G, 0, ..., 0)` (Section V.E). -/
def randomBeamCoverage {k : ℕ} (_hk : 1 ≤ k) (L₁ : (Fin (2 ^ k) → ℝ) → ℝ) (theta G : ℝ) : ℝ :=
  L₁ (Pi.single ⟨0, Nat.two_pow_pos k⟩ (theta / G))

theorem randomBeamCoverage_def {k : ℕ} (hk : 1 ≤ k) (L₁ : (Fin (2 ^ k) → ℝ) → ℝ)
    (theta G : ℝ) :
    randomBeamCoverage hk L₁ theta G = L₁ (Pi.single ⟨0, Nat.two_pow_pos k⟩ (theta / G)) := by
  rfl

/-- Random beam coverage equals `randomBeamCoverage` under uniform `U` independent of `(h, I₁)`. -/
theorem randomBeamCoverage_eq_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k) {I₁ : Ω → Fin (2 ^ k) → ℝ}
    (hI_meas : ∀ l, Measurable (fun ω ↦ I₁ ω l)) (hI_nonneg : ∀ l, 0 ≤ᵐ[μ] fun ω ↦ I₁ ω l)
    {h : Ω → Fin (2 ^ k) → ℝ} (hh_indep : iIndepFun (fun l ω ↦ h ω l) μ)
    (hh_law : ∀ l, HasLaw (fun ω ↦ h ω l) (expMeasure 1) μ) (hIndep : IndepFun h I₁ μ)
    {U : Ω → Fin (2 ^ k)} (hU_law : HasLaw U (Measure.uniformOfFinset Finset.univ) μ)
    (hU_indep : IndepFun U (fun ω ↦ (h ω, I₁ ω)) μ) {theta G : ℝ} (htheta : 0 ≤ theta)
    (hG : 0 < G) (hSym : ∀ l : Fin (2 ^ k),
      ∫ ω, Real.exp (-(theta / G) * I₁ ω l) ∂μ =
        ∫ ω, Real.exp (-(theta / G) * I₁ ω ⟨0, Nat.two_pow_pos k⟩) ∂μ) :
    μ.real {ω | theta * I₁ ω (U ω) ≤ G * h ω (U ω)} =
      randomBeamCoverage hk (fun s ↦ ∫ ω, Real.exp (- ∑ l : Fin (2 ^ k), s l * I₁ ω l) ∂μ)
        theta G := by
  let E (l : Fin (2 ^ k)) : Set Ω := {ω | U ω = l} ∩ {ω | theta * I₁ ω l ≤ G * h ω l}
  have hunion : {ω | theta * I₁ ω (U ω) ≤ G * h ω (U ω)} = ⋃ l : Fin (2 ^ k), E l := by
    ext ω; simp only [E, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_eq_left']
  have hdisj : Pairwise (fun l₁ l₂ ↦ AEDisjoint μ (E l₁) (E l₂)) := fun l₁ l₂ hne ↦
    (Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      dsimp only [E] at h1 h2; exact hne (h1.1.symm.trans h2.1)).aedisjoint
  have hnull : ∀ l : Fin (2 ^ k), NullMeasurableSet (E l) μ := fun l ↦
    AEMeasurable.nullMeasurableSet_preimage
      (hU_law.aemeasurable.prodMk (((hh_law l).aemeasurable).prodMk (hI_meas l).aemeasurable))
      ((measurable_fst (measurableSet_singleton l)).inter (measurableSet_le
        (measurable_const.mul (measurable_snd.comp measurable_snd))
        (measurable_const.mul (measurable_fst.comp measurable_snd))))
  have hI_ae : AEMeasurable I₁ μ := AEMeasurable.of_eval fun l ↦ (hI_meas l).aemeasurable
  have hh_ae : AEMeasurable h μ := AEMeasurable.of_eval fun l ↦ (hh_law l).aemeasurable
  have hterm : ∀ l : Fin (2 ^ k),
      μ.real (E l) =
        (2 ^ k : ℝ)⁻¹ * ∫ ω, Real.exp (-(theta / G) * I₁ ω ⟨0, Nat.two_pow_pos k⟩) ∂μ :=
    fun l ↦ by
      let B : Set ((Fin (2 ^ k) → ℝ) × (Fin (2 ^ k) → ℝ)) := {p | theta * p.2 l ≤ G * p.1 l}
      have hBm : MeasurableSet B := measurableSet_le
        (measurable_const.mul ((measurable_pi_apply l).comp measurable_snd))
        (measurable_const.mul ((measurable_pi_apply l).comp measurable_fst))
      have hprod : μ (E l) = (Measure.uniformOfFinset Finset.univ) {l} *
          μ {ω | theta * I₁ ω l ≤ G * h ω l} := by
        rw [show E l = (fun ω ↦ (U ω, (h ω, I₁ ω))) ⁻¹' ({l} ×ˢ B) from rfl,
          ← Measure.map_apply_of_aemeasurable (hU_law.aemeasurable.prodMk (hh_ae.prodMk hI_ae))
            ((measurableSet_singleton l).prod hBm),
          hU_indep.map_prod_eq_prod_map_map hU_law.aemeasurable (hh_ae.prodMk hI_ae),
          Measure.prod_prod, hU_law.map_eq,
          Measure.map_apply_of_aemeasurable (hh_ae.prodMk hI_ae) hBm]; rfl
      have hl_prob := prob_forall_exp_ge hI_meas hI_nonneg hh_indep hh_law hIndep {l} htheta hG
      simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton, ← neg_mul] at hl_prob
      rw [measureReal_def, hprod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        show (Measure.uniformOfFinset Finset.univ).real {l} = (2 ^ k : ℝ)⁻¹ by
          simp [measureReal_def, Measure.uniformOfFinset_apply_singleton],
        hl_prob, hSym l]
  rw [hunion, measureReal_def, measure_iUnion₀ hdisj hnull, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)]
  simp_rw [← measureReal_def, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_inv_cancel₀ (by positivity), one_mul, randomBeamCoverage_def]
  congr 1; ext ω; congr 1; simp [Pi.single_apply]

/-- Best-beam coverage dominates random-beam coverage on any Rayleigh interference probability
space. -/
theorem randomBeamCoverage_le_bestBeamCoverage_of_prob {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k) {I₁ : Ω → Fin (2 ^ k) → ℝ}
    (hI_meas : ∀ l, Measurable (fun ω ↦ I₁ ω l)) (hI_nonneg : ∀ l, 0 ≤ᵐ[μ] fun ω ↦ I₁ ω l)
    {h : Ω → Fin (2 ^ k) → ℝ} (hh_indep : iIndepFun (fun l ω ↦ h ω l) μ)
    (hh_law : ∀ l, HasLaw (fun ω ↦ h ω l) (expMeasure 1) μ) (hIndep : IndepFun h I₁ μ)
    {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    randomBeamCoverage hk (fun s ↦ ∫ ω, Real.exp (- ∑ l : Fin (2 ^ k), s l * I₁ ω l) ∂μ)
        theta G ≤
      bestBeamCoverage (fun s ↦ ∫ ω, Real.exp (- ∑ l : Fin (2 ^ k), s l * I₁ ω l) ∂μ)
        theta G := by
  let l₀ : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
  have hr := prob_forall_exp_ge hI_meas hI_nonneg hh_indep hh_law hIndep {l₀} htheta hG
  simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton] at hr
  have hrb : randomBeamCoverage hk
      (fun s ↦ ∫ ω, Real.exp (- ∑ l : Fin (2 ^ k), s l * I₁ ω l) ∂μ) theta G =
      μ.real {ω | theta * I₁ ω l₀ ≤ G * h ω l₀} := by
    rw [randomBeamCoverage_def, hr]; congr 1; ext ω; simp [l₀, Pi.single_apply]
  have hnull : NullMeasurableSet {ω | ∀ l : Fin (2 ^ k), G * h ω l < theta * I₁ ω l} μ := by
    rw [Set.ofPred_forall]
    exact NullMeasurableSet.iInter fun l ↦ AEMeasurable.nullMeasurableSet_preimage
      ((hh_law l).aemeasurable.prodMk (hI_meas l).aemeasurable)
      (measurableSet_lt (measurable_const.mul measurable_fst) (measurable_const.mul measurable_snd))
  have hb := bestBeamCoverage_eq_prob hI_meas hI_nonneg hh_indep hh_law hIndep htheta hG
  rw [hrb, ← hb.2, ← hb.1, ← probReal_compl_eq_one_sub₀ hnull]
  exact measureReal_mono fun ω hω hlt ↦ not_lt_of_ge hω (hlt l₀)

/-- Best-beam coverage dominates random-beam coverage for the cascade joint Laplace transform. -/
theorem randomBeamCoverage_le_bestBeamCoverage {p K lam V : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, 0 ≤ x) {hBase : ℝ → ℝ}
    (hhBase : ∀ s, 0 ≤ s → ∫ x, Real.exp (-s * x) ∂ν = hBase s)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hlam : 0 ≤ lam) (hV : 0 ≤ V)
    {k : ℕ} (hk : 1 ≤ k) {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    randomBeamCoverage hk (jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1))
        theta G ≤
      bestBeamCoverage (jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1))
        theta G := by
  let Ω₀ := (Fin (2 ^ k) → ℝ) × CascadeSample k
  let μ₀ : Measure Ω₀ :=
    (Measure.pi fun _ : Fin (2 ^ k) ↦ expMeasure 1).prod (cascadeProbMeasure p lam V ν k)
  have := isProbabilityMeasure_expMeasure zero_lt_one
  let I₁ : Ω₀ → Fin (2 ^ k) → ℝ := fun ω l ↦ sectorInterference K k 1 ω.2 l
  let h : Ω₀ → Fin (2 ^ k) → ℝ := fun ω l ↦ ω.1 l
  have hh_law : ∀ l, HasLaw (fun ω : Ω₀ ↦ h ω l) (expMeasure 1) μ₀ := fun l ↦
    (measurePreserving_eval (fun _ : Fin (2 ^ k) ↦ expMeasure 1) l).hasLaw.comp
      measurePreserving_fst.hasLaw
  have hh_indep : iIndepFun (fun l ω ↦ h ω l) μ₀ := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun l ↦ (hh_law l).aemeasurable).mpr ?_
    simp_rw [(hh_law _).map_eq]
    exact measurePreserving_fst.map_eq
  have hI_meas : ∀ l, Measurable (fun ω : Ω₀ ↦ I₁ ω l) := fun l ↦
    (sectorInterference_measurable K k 1 l).comp measurable_snd
  have hI_nn : ∀ l, 0 ≤ᵐ[μ₀] fun ω : Ω₀ ↦ I₁ ω l := fun l ↦
    (measurePreserving_snd (μ := Measure.pi fun _ : Fin (2 ^ k) ↦ expMeasure 1)
      (ν := cascadeProbMeasure p lam V ν k)).quasiMeasurePreserving.ae
        (sectorInterference_nonneg hν hK k 1 l)
  have hIndep : IndepFun h I₁ μ₀ :=
    indepFun_prod measurable_id (Measurable.of_eval fun l ↦ sectorInterference_measurable K k 1 l)
  have hL : ∀ s : Fin (2 ^ k) → ℝ, (∀ l, 0 ≤ s l) →
      ∫ ω : Ω₀, Real.exp (- ∑ l : Fin (2 ^ k), s l * I₁ ω l) ∂μ₀ =
        jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1) s := fun s hs ↦ by
    change ∫ ω : Ω₀,
      Real.exp (- ∑ l : Fin (2 ^ k), s l * sectorInterference K k 1 ω.2 l) ∂μ₀ = _
    have hm_exp : Measurable (fun ω' : CascadeSample k ↦
        Real.exp (- ∑ l : Fin (2 ^ k), s l * sectorInterference K k 1 ω' l)) :=
      Measurable.exp (Measurable.neg (Finset.measurable_sum _ fun l _ ↦
        measurable_const.mul (sectorInterference_measurable K k 1 l)))
    rw [← integral_map (f := fun ω' : CascadeSample k ↦
        Real.exp (- ∑ l : Fin (2 ^ k), s l * sectorInterference K k 1 ω' l))
      measurable_snd.aemeasurable hm_exp.aestronglyMeasurable, measurePreserving_snd.map_eq]
    simpa [show k - (k - 1) = 1 by omega] using
      jointSectorLaplace_eq_integral_sectorInterference hν hhBase hp0 hp1 hK hlam hV
        (n := k - 1) (by omega) hs
  have hr_eq : randomBeamCoverage hk (fun s ↦ ∫ ω : Ω₀, Real.exp (- ∑ l, s l * I₁ ω l) ∂μ₀)
      theta G =
      randomBeamCoverage hk (jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1))
        theta G :=
    hL _ fun l ↦ by
      simp only [Pi.single_apply]; split_ifs <;> [exact div_nonneg htheta hG.le; exact le_rfl]
  have hb_eq : bestBeamCoverage (fun s ↦ ∫ ω : Ω₀, Real.exp (- ∑ l, s l * I₁ ω l) ∂μ₀) theta G =
      bestBeamCoverage (jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1)) theta G :=
    Finset.sum_congr rfl fun S _ ↦ by
      congr 1; exact hL _ fun l ↦ by split_ifs <;> [exact div_nonneg htheta hG.le; exact le_rfl]
  rw [← hr_eq, ← hb_eq]
  exact randomBeamCoverage_le_bestBeamCoverage_of_prob
    hk hI_meas hI_nn hh_indep hh_law hIndep htheta hG

/-! ### Beam Switching and Binary-Tree LCA Correlation Decay -/

/-- Conditional coverage probability `P_cov(θ, l | θ, 0)` after switching from beam `0` to `l`
(Section VI, Eq. (26)). -/
def beamSwitchCondCoverage {k : ℕ} (_hk : 1 ≤ k) (L₁ : (Fin (2 ^ k) → ℝ) → ℝ)
    (l : Fin (2 ^ k)) (theta G : ℝ) : ℝ :=
  L₁ (fun i ↦ if i = ⟨0, Nat.two_pow_pos k⟩ ∨ i = l then theta / G else 0) /
    L₁ (Pi.single ⟨0, Nat.two_pow_pos k⟩ (theta / G))

theorem beamSwitchCondCoverage_def {k : ℕ} (hk : 1 ≤ k) (L₁ : (Fin (2 ^ k) → ℝ) → ℝ)
    (l : Fin (2 ^ k)) (theta G : ℝ) :
    beamSwitchCondCoverage hk L₁ l theta G =
      L₁ (fun i ↦ if i = ⟨0, Nat.two_pow_pos k⟩ ∨ i = l then theta / G else 0) /
        L₁ (Pi.single ⟨0, Nat.two_pow_pos k⟩ (theta / G)) := by
  rfl

theorem beamSwitchCondCoverage_self {k : ℕ} (hk : 1 ≤ k) {L₁ : (Fin (2 ^ k) → ℝ) → ℝ}
    {theta G : ℝ} (hpos : L₁ (Pi.single ⟨0, Nat.two_pow_pos k⟩ (theta / G)) ≠ 0) :
    beamSwitchCondCoverage hk L₁ ⟨0, Nat.two_pow_pos k⟩ theta G = 1 := by
  have heq : (fun i : Fin (2 ^ k) ↦
      if i = ⟨0, Nat.two_pow_pos k⟩ ∨ i = ⟨0, Nat.two_pow_pos k⟩ then theta / G else 0) =
      Pi.single ⟨0, Nat.two_pow_pos k⟩ (theta / G) := by
    ext i; simp [Pi.single_apply]
  rw [beamSwitchCondCoverage_def, heq, div_self hpos]

theorem beamSwitchCondCoverage_eq_add_single {k : ℕ} (hk : 1 ≤ k) (L₁ : (Fin (2 ^ k) → ℝ) → ℝ)
    {l : Fin (2 ^ k)} (hl : l ≠ ⟨0, Nat.two_pow_pos k⟩) (theta G : ℝ) :
    beamSwitchCondCoverage hk L₁ l theta G =
      L₁ (Pi.single ⟨0, Nat.two_pow_pos k⟩ (theta / G) + Pi.single l (theta / G)) /
        L₁ (Pi.single ⟨0, Nat.two_pow_pos k⟩ (theta / G)) := by
  have heq : (fun i : Fin (2 ^ k) ↦ if i = ⟨0, Nat.two_pow_pos k⟩ ∨ i = l then theta / G else 0) =
      Pi.single ⟨0, Nat.two_pow_pos k⟩ (theta / G) + Pi.single l (theta / G) := by
    ext i; simp only [Pi.add_apply, Pi.single_apply]; split_ifs with h1 h2 h3 <;> simp_all
  rw [beamSwitchCondCoverage_def, heq]

/-- Exact conditional coverage identity for beam switching (Eq. (26)). -/
theorem beamSwitchCondCoverage_eq_cond_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k) {I₁ : Ω → Fin (2 ^ k) → ℝ}
    (hI_meas : ∀ l, Measurable (fun ω ↦ I₁ ω l)) (hI_nonneg : ∀ l, 0 ≤ᵐ[μ] fun ω ↦ I₁ ω l)
    {h : Ω → Fin (2 ^ k) → ℝ} (hh_indep : iIndepFun (fun l ω ↦ h ω l) μ)
    (hh_law : ∀ l, HasLaw (fun ω ↦ h ω l) (expMeasure 1) μ) (hIndep : IndepFun h I₁ μ)
    (l : Fin (2 ^ k)) {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    μ.real ({ω | theta * I₁ ω ⟨0, Nat.two_pow_pos k⟩ < G * h ω ⟨0, Nat.two_pow_pos k⟩} ∩
        {ω | theta * I₁ ω l < G * h ω l}) /
      μ.real {ω | theta * I₁ ω ⟨0, Nat.two_pow_pos k⟩ < G * h ω ⟨0, Nat.two_pow_pos k⟩} =
      beamSwitchCondCoverage hk
        (fun s ↦ ∫ ω, Real.exp (- ∑ i : Fin (2 ^ k), s i * I₁ ω i) ∂μ) l theta G := by
  let l₀ : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
  have hnum := prob_forall_exp_gt hI_meas hI_nonneg hh_indep hh_law hIndep {l₀, l} htheta hG
  have hden := prob_forall_exp_gt hI_meas hI_nonneg hh_indep hh_law hIndep {l₀} htheta hG
  rw [show {ω | ∀ i ∈ ({l₀, l} : Finset (Fin (2 ^ k))), theta * I₁ ω i < G * h ω i} =
      {ω | theta * I₁ ω l₀ < G * h ω l₀} ∩ {ω | theta * I₁ ω l < G * h ω l} by
    ext ω; simp [Finset.mem_insert, Finset.mem_singleton]] at hnum
  rw [show {ω | ∀ i ∈ ({l₀} : Finset (Fin (2 ^ k))), theta * I₁ ω i < G * h ω i} =
      {ω | theta * I₁ ω l₀ < G * h ω l₀} by ext ω; simp] at hden
  rw [hnum, hden, beamSwitchCondCoverage_def]; congr 1
  · congr 1; ext ω; congr 2
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    congr 1; ext i
    simp only [l₀, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and]
  · simp [l₀, Pi.single_apply]

/-- Complementary conditional coverage given source-beam outage (Section VI). -/
theorem beamSwitchOutage_eq_cond_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k) {I₁ : Ω → Fin (2 ^ k) → ℝ}
    (hI_meas : ∀ l, Measurable (fun ω ↦ I₁ ω l)) (hI_nonneg : ∀ l, 0 ≤ᵐ[μ] fun ω ↦ I₁ ω l)
    {h : Ω → Fin (2 ^ k) → ℝ} (hh_indep : iIndepFun (fun l ω ↦ h ω l) μ)
    (hh_law : ∀ l, HasLaw (fun ω ↦ h ω l) (expMeasure 1) μ) (hIndep : IndepFun h I₁ μ)
    (l : Fin (2 ^ k)) {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G)
    (hSym : ∫ ω, Real.exp (-(theta / G) * I₁ ω l) ∂μ =
      ∫ ω, Real.exp (-(theta / G) * I₁ ω ⟨0, Nat.two_pow_pos k⟩) ∂μ) :
    let L₁ : (Fin (2 ^ k) → ℝ) → ℝ := fun s ↦ ∫ ω, Real.exp (- ∑ i, s i * I₁ ω i) ∂μ
    μ.real ({ω | theta * I₁ ω l < G * h ω l} ∩
        ({ω | theta * I₁ ω ⟨0, Nat.two_pow_pos k⟩ < G * h ω ⟨0, Nat.two_pow_pos k⟩})ᶜ) /
      μ.real ({ω | theta * I₁ ω ⟨0, Nat.two_pow_pos k⟩ < G * h ω ⟨0, Nat.two_pow_pos k⟩})ᶜ =
      randomBeamCoverage hk L₁ theta G * (1 - beamSwitchCondCoverage hk L₁ l theta G) /
        (1 - randomBeamCoverage hk L₁ theta G) := by
  intro L₁
  let l₀ : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
  let A : Set Ω := {ω | theta * I₁ ω l₀ < G * h ω l₀}
  let B : Set Ω := {ω | theta * I₁ ω l < G * h ω l}
  have hAm : NullMeasurableSet A μ := AEMeasurable.nullMeasurableSet_preimage
    ((hh_law l₀).aemeasurable.prodMk (hI_meas l₀).aemeasurable)
    (measurableSet_lt (measurable_const.mul measurable_snd) (measurable_const.mul measurable_fst))
  have hB_split : μ.real (B ∩ A) + μ.real (B ∩ Aᶜ) = μ.real B := by
    simpa [Set.sdiff_eq] using measureReal_inter_add_sdiff₀ hAm (measure_ne_top μ B)
  have hA_val : μ.real A = randomBeamCoverage hk L₁ theta G := by
    have hp := prob_forall_exp_gt hI_meas hI_nonneg hh_indep hh_law hIndep {l₀} htheta hG
    simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton] at hp
    rw [show A = {ω | theta * I₁ ω l₀ < G * h ω l₀} from rfl, hp, randomBeamCoverage_def]
    simp [L₁, Pi.single_apply]; rfl
  have hB_val : μ.real B = randomBeamCoverage hk L₁ theta G := by
    have hp := prob_forall_exp_gt hI_meas hI_nonneg hh_indep hh_law hIndep {l} htheta hG
    simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton] at hp
    simp_rw [neg_mul] at hp hSym
    rw [show B = {ω | theta * I₁ ω l < G * h ω l} from rfl, hp, hSym, randomBeamCoverage_def]
    simp [L₁, Pi.single_apply]
  have hcond := beamSwitchCondCoverage_eq_cond_prob hk hI_meas hI_nonneg hh_indep hh_law hIndep
    l htheta hG
  change μ.real (B ∩ Aᶜ) / μ.real Aᶜ = _; rw [probReal_compl_eq_one_sub₀ hAm, hA_val]
  by_cases h0 : randomBeamCoverage hk L₁ theta G = 0
  · have hBA0 : μ.real (B ∩ A) = 0 := le_antisymm
      ((measureReal_mono Set.inter_subset_right).trans (by rw [hA_val, h0])) measureReal_nonneg
    have hBc0 : μ.real (B ∩ Aᶜ) = 0 := by linarith [hB_split, hB_val, hBA0]
    simp [h0, hBc0]
  · have hA0 : μ.real A ≠ 0 := by rwa [hA_val]
    have hBA : μ.real (B ∩ A) = beamSwitchCondCoverage hk L₁ l theta G * μ.real A := by
      rw [← hcond, Set.inter_comm A B, div_mul_cancel₀ _ hA0]
    have hdiff : μ.real (B ∩ Aᶜ) =
        randomBeamCoverage hk L₁ theta G * (1 - beamSwitchCondCoverage hk L₁ l theta G) := by
      have : μ.real (B ∩ Aᶜ) = μ.real B - μ.real (B ∩ A) := by linarith [hB_split]
      rw [this, hB_val, hBA, hA_val]; ring
    rw [hdiff]

/-- Binary-tree LCA depth (`0` for beam `0`, else `Nat.log 2 l.1 + 1 ≤ k`). -/
def beamLcaDepth {k : ℕ} (l : Fin (2 ^ k)) : ℕ :=
  if l.1 = 0 then 0 else Nat.log 2 l.1 + 1

theorem beamLcaDepth_le {k : ℕ} (l : Fin (2 ^ k)) : beamLcaDepth l ≤ k := by
  dsimp [beamLcaDepth]; split_ifs with h
  · exact Nat.zero_le k
  · exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
      (lt_of_le_of_lt (Nat.pow_log_le_self 2 h) l.2)

theorem beamLcaDepth_monotone {k : ℕ} : Monotone (beamLcaDepth (k := k)) := by
  intro l₁ l₂ h; dsimp [beamLcaDepth]
  by_cases h1 : l₁.1 = 0
  · simp [h1]
  · by_cases h2 : l₂.1 = 0
    · omega
    · simp [h1, h2, Nat.add_le_add_right (Nat.log_mono_right h) 1]

theorem beamLcaDepth_eq_k_iff {k : ℕ} (hk : 1 ≤ k) (l : Fin (2 ^ k)) :
    beamLcaDepth l = k ↔ 2 ^ (k - 1) ≤ l.1 := by
  dsimp [beamLcaDepth]; split_ifs with h
  · constructor <;> intro h1
    · omega
    · exfalso; have := Nat.two_pow_pos (k - 1); omega
  · constructor <;> intro h1
    · have : Nat.log 2 l.1 = k - 1 := by omega
      rw [← this]; exact Nat.pow_log_le_self 2 h
    · have hlog1 : k - 1 ≤ Nat.log 2 l.1 := by
        simpa [Nat.log_pow (by norm_num : 1 < 2)] using Nat.log_mono_right (b := 2) h1
      have hlog2 : Nat.log 2 l.1 < k := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
        (lt_of_le_of_lt (Nat.pow_log_le_self 2 h) l.2)
      omega

/-- Opposite-half target beams (`2^(k-1) ≤ l.1`) have independent blockages, so conditional
coverage equals unconditional `randomBeamCoverage` (Section VI.A). -/
theorem beamSwitchCondCoverage_opposite_half {p K lam V : ℝ} {hBase : ℝ → ℝ}
    (h0 : hBase 0 = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K)
    (hBase_pos : ∀ x, 0 ≤ x → 0 < hBase x) {k : ℕ} (hk : 1 ≤ k) {l : Fin (2 ^ k)}
    (hl : 2 ^ (k - 1) ≤ l.1) {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    let L₁ := jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1)
    beamSwitchCondCoverage hk L₁ l theta G = randomBeamCoverage hk L₁ theta G := by
  intro L₁; let x := theta / G; have hx : 0 ≤ x := div_nonneg htheta hG.le
  have hden_pos : 0 < singleBeamGroupLaplace p K lam V hBase (k - 1) x :=
    singleBeamGroupLaplace_pos (lam := lam) (V := V) hp0 hp1 hK hBase_pos (k - 1) hx
  have hk' : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hk]
  have hl_lt := l.2
  let l' : Fin (2 ^ (k - 1)) := ⟨l.1 - 2 ^ (k - 1), by omega⟩
  have hnum : L₁ (fun i ↦ if i = ⟨0, Nat.two_pow_pos k⟩ ∨ i = l then x else 0) =
      singleBeamGroupLaplace p K lam V hBase (k - 1) x *
        singleBeamGroupLaplace p K lam V hBase (k - 1) x := by
    change jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1)
      (fun i ↦ if i = ⟨0, Nat.two_pow_pos k⟩ ∨ i = l then x else 0) = _
    rw [jointSectorLaplace_stage_one p K lam V hBase hk]
    have hL : (fun i : Fin (2 ^ (k - 1)) ↦
        if (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1))⟩ :
            Fin (2 ^ k)) = ⟨0, Nat.two_pow_pos k⟩ ∨
          (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1))⟩ :
            Fin (2 ^ k)) = l then x else 0) = Pi.single ⟨0, Nat.two_pow_pos (k - 1)⟩ x := by
      ext i; have hi := i.2; simp only [Pi.single_apply, Fin.ext_iff]
      split_ifs with h1 h2
      · rfl
      · rcases h1 with h1 | h1 <;> omega
      · omega
      · rfl
    have hR : (fun i : Fin (2 ^ (k - 1)) ↦
        if (⟨2 ^ (k - 1) + i.1, by have := i.2; omega⟩ : Fin (2 ^ k)) = ⟨0, Nat.two_pow_pos k⟩ ∨
          (⟨2 ^ (k - 1) + i.1, by have := i.2; omega⟩ : Fin (2 ^ k)) = l then x else 0) =
        Pi.single l' x := by
      ext i; have hi := i.2; simp only [Pi.single_apply, Fin.ext_iff, l']
      split_ifs with h1 h2
      · rfl
      · rcases h1 with h1 | h1 <;> omega
      · omega
      · rfl
    rw [hL, hR, sectorGroupLaplace_single h0, sectorGroupLaplace_single h0]
  rw [beamSwitchCondCoverage_def, randomBeamCoverage_def, hnum,
    show L₁ (Pi.single ⟨0, Nat.two_pow_pos k⟩ x) =
      singleBeamGroupLaplace p K lam V hBase (k - 1) x from
        jointSectorLaplace_single h0 (Nat.sub_le k 1) _ _,
    mul_div_cancel_right₀ _ hden_pos.ne']

private def pairGroupLaplace (p K lam V : ℝ) (hBase : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, x => hBase x
  | m + 1, d, x =>
    if m + 1 ≤ d then
      (p * (singleBeamGroupLaplace p K lam V hBase m (K * x)) ^ 2 +
        (1 - p) * (singleBeamGroupLaplace p K lam V hBase m x) ^ 2) *
        (boxLaplace lam (V / (2 : ℝ) ^ (m + 1)) x) ^ 2
    else
      (p * pairGroupLaplace p K lam V hBase m d (K * x) +
        (1 - p) * pairGroupLaplace p K lam V hBase m d x) *
        (boxLaplace lam (V / (2 : ℝ) ^ (m + 1)) x) ^ 2

private lemma sectorGroupLaplace_pair {p K lam V : ℝ} {hBase : ℝ → ℝ} (h0 : hBase 0 = 1)
    (n : ℕ) {j : Fin (2 ^ n)} (hj : j.1 ≠ 0) (x : ℝ) :
    sectorGroupLaplace p K lam V hBase n (fun i ↦ if i.1 = 0 ∨ i.1 = j.1 then x else 0) =
      pairGroupLaplace p K lam V hBase n (beamLcaDepth j) x := by
  induction n generalizing x with
  | zero => exfalso; have := j.2; omega
  | succ m ih =>
    rw [sectorGroupLaplace_succ, pairGroupLaplace]
    let j0 : Fin (2 ^ (m + 1)) := ⟨0, Nat.two_pow_pos (m + 1)⟩
    have hjne : j0 ≠ j := fun h ↦ hj (congrArg Fin.val h).symm
    have hprod : (∏ i : Fin (2 ^ (m + 1)), boxLaplace lam (V / (2 : ℝ) ^ (m + 1))
        (if i.1 = 0 ∨ i.1 = j.1 then x else 0)) =
        (boxLaplace lam (V / (2 : ℝ) ^ (m + 1)) x) ^ 2 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ j⟩)]
      have hrest : ∏ i ∈ (Finset.univ.erase j0).erase j,
          boxLaplace lam (V / (2 : ℝ) ^ (m + 1)) (if i.1 = 0 ∨ i.1 = j.1 then x else 0) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
          rw [ite_eq_right (fun h ↦ h.elim (fun h0' ↦ hi.2 (Fin.ext h0'))
            (fun hj' ↦ hi.1 (Fin.ext hj'))), boxLaplace_zero]
      rw [hrest, mul_one]; simp [j0, sq]
    rw [hprod]
    by_cases hm : m + 1 ≤ beamLcaDepth j
    · rw [ite_eq_left hm]
      have hge : 2 ^ m ≤ j.1 := (beamLcaDepth_eq_k_iff (by omega) j).mp
        (le_antisymm (beamLcaDepth_le j) hm)
      have hL : leftHalf (fun i : Fin (2 ^ (m + 1)) ↦ if i.1 = 0 ∨ i.1 = j.1 then x else 0) =
          Pi.single ⟨0, Nat.two_pow_pos m⟩ x := by
        ext i; have hi := i.2; simp only [leftHalf_apply, Pi.single_apply, Fin.ext_iff]
        split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      have hj_lt := j.2
      let j' : Fin (2 ^ m) := ⟨j.1 - 2 ^ m, by omega⟩
      have hR : rightHalf (fun i : Fin (2 ^ (m + 1)) ↦ if i.1 = 0 ∨ i.1 = j.1 then x else 0) =
          Pi.single j' x := by
        ext i; simp only [rightHalf_apply, Pi.single_apply, Fin.ext_iff, j']
        split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]
      have hKL : K • Pi.single (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) x =
          Pi.single ⟨0, Nat.two_pow_pos m⟩ (K * x) := by ext i; simp [Pi.single_apply, smul_eq_mul]
      have hKR : K • Pi.single j' x = Pi.single j' (K * x) := by
        ext i; simp [Pi.single_apply, smul_eq_mul]
      rw [hL, hR, hKL, hKR, sectorGroupLaplace_single h0, sectorGroupLaplace_single h0,
        sectorGroupLaplace_single h0, sectorGroupLaplace_single h0]; ring
    · rw [ite_eq_right hm]
      have hlt : j.1 < 2 ^ m := by
        by_contra h; exact hm ((beamLcaDepth_eq_k_iff (by omega) j).mpr (Nat.le_of_not_lt h)).ge
      let j' : Fin (2 ^ m) := ⟨j.1, hlt⟩
      have hL : leftHalf (fun i : Fin (2 ^ (m + 1)) ↦ if i.1 = 0 ∨ i.1 = j.1 then x else 0) =
          fun i : Fin (2 ^ m) ↦ if i.1 = 0 ∨ i.1 = j'.1 then x else 0 := by
        ext i; simp [leftHalf_apply, j']
      have hR : rightHalf (fun i : Fin (2 ^ (m + 1)) ↦
          if i.1 = 0 ∨ i.1 = j.1 then x else 0) = 0 := by
        ext i; simp only [rightHalf_apply, Pi.zero_apply]; rw [ite_eq_right (fun h ↦ by omega)]
      have hKL : K • (fun i : Fin (2 ^ m) ↦ if i.1 = 0 ∨ i.1 = j'.1 then x else 0) =
          fun i : Fin (2 ^ m) ↦ if i.1 = 0 ∨ i.1 = j'.1 then K * x else 0 := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
      have hdep : beamLcaDepth j' = beamLcaDepth j := by simp [beamLcaDepth, j']
      rw [hL, hR, smul_zero, hKL, sectorGroupLaplace_zero_vec h0, ih hj (K * x), ih hj x, hdep]
      ring

private lemma sq_single_le_pairGroupLaplace {p K lam V : ℝ} {hBase : ℝ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (singleBeamGroupLaplace p K lam V hBase m x) ^ 2 ≤
      pairGroupLaplace p K lam V hBase m m x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [singleBeamGroupLaplace_succ, pairGroupLaplace, ite_eq_left le_rfl]
  have hdiff : (p * (singleBeamGroupLaplace p K lam V hBase m (K * x)) ^ 2 +
      (1 - p) * (singleBeamGroupLaplace p K lam V hBase m x) ^ 2) *
      (boxLaplace lam (V / (2 : ℝ) ^ (m + 1)) x) ^ 2 -
      ((p * singleBeamGroupLaplace p K lam V hBase m (K * x) +
        (1 - p) * singleBeamGroupLaplace p K lam V hBase m x) *
        boxLaplace lam (V / (2 : ℝ) ^ (m + 1)) x) ^ 2 =
      p * (1 - p) * (singleBeamGroupLaplace p K lam V hBase m (K * x) -
        singleBeamGroupLaplace p K lam V hBase m x) ^ 2 *
        (boxLaplace lam (V / (2 : ℝ) ^ (m + 1)) x) ^ 2 := by ring
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [← sub_nonneg, hdiff]; positivity

private lemma pairGroupLaplace_step_le {p K lam V : ℝ} {hBase : ℝ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (n : ℕ) {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    {x : ℝ} (hx : 0 ≤ x) :
    pairGroupLaplace p K lam V hBase n (d + 1) x ≤
      pairGroupLaplace p K lam V hBase n d x := by
  induction n generalizing d x with
  | zero => omega
  | succ m ih =>
    rw [pairGroupLaplace, pairGroupLaplace]
    have hA : 0 ≤ (boxLaplace lam (V / (2 : ℝ) ^ (m + 1)) x) ^ 2 := sq_nonneg _
    have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hdn) with rfl | hdm
    · rw [ite_eq_left le_rfl, ite_eq_right (by omega)]
      refine mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (sq_single_le_pairGroupLaplace hp0 hp1 hd1 (K * x)) hp0)
        (mul_le_mul_of_nonneg_left (sq_single_le_pairGroupLaplace hp0 hp1 hd1 x) hq)) hA
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      refine mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (ih hd1 hdm (mul_nonneg hK hx)) hp0)
        (mul_le_mul_of_nonneg_left (ih hd1 hdm hx) hq)) hA

private lemma pairGroupLaplace_antitone {p K lam V : ℝ} {hBase : ℝ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) {n d₁ d₂ : ℕ} (hd1 : 1 ≤ d₁)
    (hd12 : d₁ ≤ d₂) (hd2n : d₂ ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    pairGroupLaplace p K lam V hBase n d₂ x ≤
      pairGroupLaplace p K lam V hBase n d₁ x := by
  induction d₂, hd12 using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    exact (pairGroupLaplace_step_le hp0 hp1 hK n (hd1.trans hm) hd2n hx).trans
      (ih (Nat.le_of_succ_le hd2n))

private lemma pairGroupLaplace_nonneg {p K lam V : ℝ} {hBase : ℝ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hBase_nn : ∀ y, 0 ≤ y → 0 ≤ hBase y)
    (n d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ pairGroupLaplace p K lam V hBase n d x := by
  induction n generalizing x with
  | zero => exact hBase_nn x hx
  | succ m ih =>
    rw [pairGroupLaplace]; have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    split_ifs
    · have : 0 ≤ p * (singleBeamGroupLaplace p K lam V hBase m (K * x)) ^ 2 +
          (1 - p) * (singleBeamGroupLaplace p K lam V hBase m x) ^ 2 := by positivity
      exact mul_nonneg this (sq_nonneg _)
    · exact mul_nonneg (add_nonneg (mul_nonneg hp0 (ih (mul_nonneg hK hx)))
        (mul_nonneg hq (ih hx))) (sq_nonneg _)

private lemma pairGroupLaplace_le_single {p K lam V : ℝ} {hBase : ℝ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hlam : 0 ≤ lam) (hV : 0 ≤ V)
    (hBase_nn : ∀ y, 0 ≤ y → 0 ≤ hBase y) (hBase_le : ∀ y, 0 ≤ y → hBase y ≤ 1)
    (n : ℕ) {d : ℕ} (hd : d ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    pairGroupLaplace p K lam V hBase n d x ≤ singleBeamGroupLaplace p K lam V hBase n x := by
  induction n generalizing x with
  | zero => simp [pairGroupLaplace]
  | succ m ih =>
    rw [pairGroupLaplace, singleBeamGroupLaplace_succ]; have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hbox0 : 0 ≤ boxLaplace lam (V / (2 : ℝ) ^ (m + 1)) x := (boxLaplace_pos _ _ _).le
    have hbox1 : boxLaplace lam (V / (2 : ℝ) ^ (m + 1)) x ≤ 1 :=
      boxLaplace_le_one hlam (div_nonneg hV (pow_nonneg (by norm_num) _)) hx
    have hbox_sq : (boxLaplace lam (V / (2 : ℝ) ^ (m + 1)) x) ^ 2 ≤
        boxLaplace lam (V / (2 : ℝ) ^ (m + 1)) x := by nlinarith
    have ⟨gK0, gK1⟩ := singleBeamGroupLaplace_bounds hp0 hp1 hK hlam hV hBase_nn hBase_le m
      (mul_nonneg hK hx)
    have ⟨gx0, gx1⟩ := singleBeamGroupLaplace_bounds hp0 hp1 hK hlam hV hBase_nn hBase_le m hx
    have hK_sq : (singleBeamGroupLaplace p K lam V hBase m (K * x)) ^ 2 ≤
        singleBeamGroupLaplace p K lam V hBase m (K * x) := by nlinarith
    have hx_sq : (singleBeamGroupLaplace p K lam V hBase m x) ^ 2 ≤
        singleBeamGroupLaplace p K lam V hBase m x := by nlinarith
    split_ifs with hm
    · exact mul_le_mul (by nlinarith) hbox_sq (sq_nonneg _) (by positivity)
    · have hpair0 : 0 ≤ p * pairGroupLaplace p K lam V hBase m d (K * x) +
          (1 - p) * pairGroupLaplace p K lam V hBase m d x :=
        add_nonneg
          (mul_nonneg hp0 (pairGroupLaplace_nonneg hp0 hp1 hK hBase_nn m d (mul_nonneg hK hx)))
          (mul_nonneg hq (pairGroupLaplace_nonneg hp0 hp1 hK hBase_nn m d hx))
      exact mul_le_mul
        (add_le_add (mul_le_mul_of_nonneg_left (ih (by omega) (mul_nonneg hK hx)) hp0)
          (mul_le_mul_of_nonneg_left (ih (by omega) hx) hq)) hbox_sq
        (sq_nonneg _) (by positivity)

private lemma beamSwitch_same_half_num {p K lam V : ℝ} {hBase : ℝ → ℝ} (h0 : hBase 0 = 1)
    {k : ℕ} (hk : 1 ≤ k) {l : Fin (2 ^ k)} (hl0 : l.1 ≠ 0) (hlk : l.1 < 2 ^ (k - 1)) (x : ℝ) :
    jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1)
        (fun i ↦ if i = ⟨0, Nat.two_pow_pos k⟩ ∨ i = l then x else 0) =
      pairGroupLaplace p K lam V hBase (k - 1) (beamLcaDepth l) x := by
  rw [jointSectorLaplace_stage_one p K lam V hBase hk]; let l' : Fin (2 ^ (k - 1)) := ⟨l.1, hlk⟩
  have hk' : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hk]
  have hL : (fun i : Fin (2 ^ (k - 1)) ↦
      if (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1))⟩ :
          Fin (2 ^ k)) = ⟨0, Nat.two_pow_pos k⟩ ∨
        (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1))⟩ :
          Fin (2 ^ k)) = l then x else 0) =
      fun i : Fin (2 ^ (k - 1)) ↦ if i.1 = 0 ∨ i.1 = l'.1 then x else 0 := by
    ext i; simp only [Fin.ext_iff, l']
  have hR : (fun i : Fin (2 ^ (k - 1)) ↦
      if (⟨2 ^ (k - 1) + i.1, by have := i.2; omega⟩ : Fin (2 ^ k)) = ⟨0, Nat.two_pow_pos k⟩ ∨
        (⟨2 ^ (k - 1) + i.1, by have := i.2; omega⟩ : Fin (2 ^ k)) = l then x else 0) = 0 := by
    ext i; simp only [Fin.ext_iff, Pi.zero_apply]; rw [ite_eq_right (fun h ↦ by omega)]
  rw [hL, hR, sectorGroupLaplace_zero_vec h0, mul_one]
  exact sectorGroupLaplace_pair h0 (k - 1) (show l'.1 ≠ 0 from hl0) x

/-- Conditional beam-switching coverage always dominates `randomBeamCoverage` (Section VI). -/
theorem randomBeamCoverage_le_beamSwitchCondCoverage {p K lam V : ℝ} {hBase : ℝ → ℝ}
    (h0 : hBase 0 = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hlam : 0 ≤ lam) (hV : 0 ≤ V)
    (hBase_pos : ∀ x, 0 ≤ x → 0 < hBase x) (hBase_le : ∀ x, 0 ≤ x → hBase x ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (l : Fin (2 ^ k)) {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    let L₁ := jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1)
    randomBeamCoverage hk L₁ theta G ≤ beamSwitchCondCoverage hk L₁ l theta G := by
  intro L₁; let x := theta / G; have hx : 0 ≤ x := div_nonneg htheta hG.le
  have hden_eq : L₁ (Pi.single ⟨0, Nat.two_pow_pos k⟩ x) =
      singleBeamGroupLaplace p K lam V hBase (k - 1) x :=
    jointSectorLaplace_single h0 (Nat.sub_le k 1) _ _
  have hden_pos : 0 < singleBeamGroupLaplace p K lam V hBase (k - 1) x :=
    singleBeamGroupLaplace_pos (lam := lam) (V := V) hp0 hp1 hK hBase_pos (k - 1) hx
  by_cases hl0 : l.1 = 0
  · have hl_eq : l = ⟨0, Nat.two_pow_pos k⟩ := Fin.ext hl0
    rw [hl_eq, beamSwitchCondCoverage_self hk (hden_eq ▸ hden_pos.ne'),
      randomBeamCoverage_def, hden_eq]
    exact (singleBeamGroupLaplace_bounds hp0 hp1 hK hlam hV (fun y hy ↦ (hBase_pos y hy).le)
      hBase_le (k - 1) hx).2
  · by_cases hlk : 2 ^ (k - 1) ≤ l.1
    · rw [beamSwitchCondCoverage_opposite_half h0 hp0 hp1 hK hBase_pos hk hlk htheta hG]
    · have hlt : l.1 < 2 ^ (k - 1) := Nat.lt_of_not_le hlk
      have hk2 : 1 ≤ k - 1 := by
        by_contra h; have : k - 1 = 0 := by omega
        rw [this, pow_zero] at hlt; omega
      have hd1 : 1 ≤ beamLcaDepth l := by dsimp [beamLcaDepth]; rw [ite_eq_right hl0]; omega
      have hdk : beamLcaDepth l ≤ k - 1 := beamLcaDepth_le (⟨l.1, hlt⟩ : Fin (2 ^ (k - 1)))
      rw [randomBeamCoverage_def, beamSwitchCondCoverage_def]; dsimp only [L₁] at hden_eq ⊢
      rw [beamSwitch_same_half_num h0 hk hl0 hlt x, hden_eq, le_div_iff₀ hden_pos, ← sq]
      exact (sq_single_le_pairGroupLaplace hp0 hp1 hk2 x).trans
        (pairGroupLaplace_antitone hp0 hp1 hK hd1 hdk le_rfl hx)

/-- Conditional beam-switching coverage is antitone in binary-tree LCA depth from beam `0`
(Section VI.A–VI.B). -/
theorem beamSwitchCondCoverage_antitone_lcaDepth {p K lam V : ℝ} {hBase : ℝ → ℝ}
    (h0 : hBase 0 = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hlam : 0 ≤ lam) (hV : 0 ≤ V)
    (hBase_pos : ∀ x, 0 ≤ x → 0 < hBase x) (hBase_le : ∀ x, 0 ≤ x → hBase x ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) {l₁ l₂ : Fin (2 ^ k)} (hl : beamLcaDepth l₁ ≤ beamLcaDepth l₂)
    {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    let L₁ := jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1)
    beamSwitchCondCoverage hk L₁ l₂ theta G ≤ beamSwitchCondCoverage hk L₁ l₁ theta G := by
  intro L₁; let x := theta / G; have hx : 0 ≤ x := div_nonneg htheta hG.le
  have hden_eq : L₁ (Pi.single ⟨0, Nat.two_pow_pos k⟩ x) =
      singleBeamGroupLaplace p K lam V hBase (k - 1) x :=
    jointSectorLaplace_single h0 (Nat.sub_le k 1) _ _
  have hden_pos : 0 < singleBeamGroupLaplace p K lam V hBase (k - 1) x :=
    singleBeamGroupLaplace_pos (lam := lam) (V := V) hp0 hp1 hK hBase_pos (k - 1) hx
  by_cases hl1 : l₁.1 = 0
  · have hl1_eq : l₁ = ⟨0, Nat.two_pow_pos k⟩ := Fin.ext hl1
    rw [hl1_eq, beamSwitchCondCoverage_self hk (hden_eq ▸ hden_pos.ne')]
    by_cases hl2 : l₂.1 = 0
    · have hl2_eq : l₂ = ⟨0, Nat.two_pow_pos k⟩ := Fin.ext hl2
      rw [hl2_eq, beamSwitchCondCoverage_self hk (hden_eq ▸ hden_pos.ne')]
    · by_cases hl2k : 2 ^ (k - 1) ≤ l₂.1
      · rw [beamSwitchCondCoverage_opposite_half h0 hp0 hp1 hK hBase_pos hk hl2k htheta hG,
          randomBeamCoverage_def]; dsimp only [L₁] at hden_eq ⊢; rw [hden_eq]
        exact (singleBeamGroupLaplace_bounds hp0 hp1 hK hlam hV (fun y hy ↦ (hBase_pos y hy).le)
          hBase_le (k - 1) hx).2
      · have hlt2 : l₂.1 < 2 ^ (k - 1) := Nat.lt_of_not_le hl2k
        rw [beamSwitchCondCoverage_def]; dsimp only [L₁] at hden_eq ⊢
        rw [beamSwitch_same_half_num h0 hk hl2 hlt2 x, hden_eq, div_le_one hden_pos]
        exact pairGroupLaplace_le_single hp0 hp1 hK hlam hV (fun y hy ↦ (hBase_pos y hy).le)
          hBase_le (k - 1) (beamLcaDepth_le (⟨l₂.1, hlt2⟩ : Fin (2 ^ (k - 1)))) hx
  · by_cases hl2k : 2 ^ (k - 1) ≤ l₂.1
    · rw [beamSwitchCondCoverage_opposite_half h0 hp0 hp1 hK hBase_pos hk hl2k htheta hG]
      exact randomBeamCoverage_le_beamSwitchCondCoverage h0 hp0 hp1 hK hlam hV hBase_pos hBase_le
        hk l₁ htheta hG
    · have hl2 : l₂.1 ≠ 0 := fun h ↦ hl1 (by
        have h0' : beamLcaDepth l₁ = 0 := Nat.le_zero.mp (hl.trans (by simp [beamLcaDepth, h]))
        dsimp [beamLcaDepth] at h0'; split_ifs at h0')
      have hlt2 : l₂.1 < 2 ^ (k - 1) := Nat.lt_of_not_le hl2k
      have hlt1 : l₁.1 < 2 ^ (k - 1) := by
        by_contra h
        have hdk1 : beamLcaDepth l₁ = k := (beamLcaDepth_eq_k_iff hk l₁).mpr (Nat.le_of_not_lt h)
        have hdk2 : beamLcaDepth l₂ = k := le_antisymm (beamLcaDepth_le l₂) (by omega)
        exact hl2k ((beamLcaDepth_eq_k_iff hk l₂).mp hdk2)
      have hd1 : 1 ≤ beamLcaDepth l₁ := by dsimp [beamLcaDepth]; rw [ite_eq_right hl1]; omega
      rw [beamSwitchCondCoverage_def, beamSwitchCondCoverage_def]; dsimp only [L₁] at hden_eq ⊢
      rw [beamSwitch_same_half_num h0 hk hl1 hlt1 x, beamSwitch_same_half_num h0 hk hl2 hlt2 x,
        hden_eq]
      exact div_le_div_of_nonneg_right
        (pairGroupLaplace_antitone hp0 hp1 hK hd1 hl
          (beamLcaDepth_le (⟨l₂.1, hlt2⟩ : Fin (2 ^ (k - 1)))) hx) hden_pos.le

theorem beamSwitchCondCoverage_antitone {p K lam V : ℝ} {hBase : ℝ → ℝ}
    (h0 : hBase 0 = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hlam : 0 ≤ lam) (hV : 0 ≤ V)
    (hBase_pos : ∀ x, 0 ≤ x → 0 < hBase x) (hBase_le : ∀ x, 0 ≤ x → hBase x ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    Antitone (fun l : Fin (2 ^ k) ↦ beamSwitchCondCoverage hk
      (jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1)) l theta G) :=
  fun _ _ h ↦ beamSwitchCondCoverage_antitone_lcaDepth h0 hp0 hp1 hK hlam hV hBase_pos hBase_le
    hk (beamLcaDepth_monotone h) htheta hG

private lemma cascadeIter_bounds {p K lam V : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (hV : 0 ≤ V) :
    (∀ m, cascadeIter p K lam V m 0 = 1) ∧
    (∀ m {s}, 0 ≤ s → 0 < cascadeIter p K lam V m s ∧ cascadeIter p K lam V m s ≤ 1) := by
  refine ⟨fun m ↦ ?_, fun m {s} hs ↦ ?_⟩
  · induction m with
    | zero => simp
    | succ m ih => simp [cascadeStepOp_def, ih]
  · induction m generalizing s with
    | zero =>
      rw [cascadeIter_zero]
      exact ⟨boxLaplace_pos _ _ _, boxLaplace_le_one hlam hV hs⟩
    | succ m ih =>
      rw [cascadeIter_succ, cascadeStepOp_def]
      obtain ⟨ha0, ha1⟩ := ih (mul_nonneg hK hs); obtain ⟨hb0, hb1⟩ := ih hs
      have hbox0 : 0 < boxLaplace lam V s := boxLaplace_pos _ _ _
      have hbox1 : boxLaplace lam V s ≤ 1 := boxLaplace_le_one hlam hV hs
      have hmix_pos : 0 < p * (cascadeIter p K lam V m (K * s)) ^ 2 +
          (1 - p) * (cascadeIter p K lam V m s) ^ 2 := by
        rcases eq_or_lt_of_le hp0 with rfl | hpp
        · simp [sq_pos_iff.mpr hb0.ne']
        · exact add_pos_of_pos_of_nonneg (mul_pos hpp (sq_pos_iff.mpr ha0.ne'))
            (mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg _))
      have ha_sq : (cascadeIter p K lam V m (K * s)) ^ 2 ≤ 1 := by nlinarith
      have hb_sq : (cascadeIter p K lam V m s) ^ 2 ≤ 1 := by nlinarith
      have hmix_le : p * (cascadeIter p K lam V m (K * s)) ^ 2 +
          (1 - p) * (cascadeIter p K lam V m s) ^ 2 ≤ 1 := by nlinarith
      exact ⟨mul_pos hmix_pos hbox0,
        (mul_le_mul_of_nonneg_right hmix_le hbox0.le).trans (by simpa using hbox1)⟩

/-- Concrete 16-beam example (`k = 4, N = 5, p = 1/2, K = 1/10, λ = 1, V = boxArea 1`) from
Section VI.A exhibiting the 5 blockage-correlation levels across beams 1, 2, 4, 8, and 9–16. -/
theorem beamforming_sixteen_beam_example {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    let hBase := finiteCascadeLaplace (1 / 2) (1 / 10) 1 (boxArea 1) 5 4
    let L₁ := jointSectorLaplace (1 / 2) (1 / 10) 1 (boxArea 1) hBase 4 (4 - 1) (Nat.sub_le 4 1)
    let hk : 1 ≤ 4 := by decide
    randomBeamCoverage hk L₁ theta G ≤ beamSwitchCondCoverage hk L₁ ⟨8, by decide⟩ theta G ∧
    beamSwitchCondCoverage hk L₁ ⟨8, by decide⟩ theta G =
      beamSwitchCondCoverage hk L₁ ⟨15, by decide⟩ theta G ∧
    beamSwitchCondCoverage hk L₁ ⟨8, by decide⟩ theta G ≤
      beamSwitchCondCoverage hk L₁ ⟨4, by decide⟩ theta G ∧
    beamSwitchCondCoverage hk L₁ ⟨4, by decide⟩ theta G ≤
      beamSwitchCondCoverage hk L₁ ⟨2, by decide⟩ theta G ∧
    beamSwitchCondCoverage hk L₁ ⟨2, by decide⟩ theta G ≤
      beamSwitchCondCoverage hk L₁ ⟨1, by decide⟩ theta G ∧
    beamSwitchCondCoverage hk L₁ ⟨1, by decide⟩ theta G ≤
      beamSwitchCondCoverage hk L₁ ⟨0, by decide⟩ theta G ∧
    randomBeamCoverage hk L₁ theta G ≤ bestBeamCoverage L₁ theta G := by
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hK : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hlam : (0 : ℝ) ≤ 1 := by norm_num
  have hV : 0 ≤ boxArea 1 := boxArea_nonneg 1
  have hb := cascadeIter_bounds (p := 1 / 2) (K := 1 / 10) (lam := 1) (V := boxArea 1)
    hp0 hp1 hK hlam hV
  have h0 : finiteCascadeLaplace (1 / 2) (1 / 10) 1 (boxArea 1) 5 4 0 = 1 := by
    rw [finiteCascadeLaplace_def]; exact hb.1 (5 - 4)
  have hpos : ∀ s, 0 ≤ s → 0 < finiteCascadeLaplace (1 / 2) (1 / 10) 1 (boxArea 1) 5 4 s :=
    fun s hs ↦ by rw [finiteCascadeLaplace_def]; exact (hb.2 (5 - 4) hs).1
  have hle : ∀ s, 0 ≤ s → finiteCascadeLaplace (1 / 2) (1 / 10) 1 (boxArea 1) 5 4 s ≤ 1 :=
    fun s hs ↦ by rw [finiteCascadeLaplace_def]; exact (hb.2 (5 - 4) hs).2
  have hant := beamSwitchCondCoverage_antitone h0 hp0 hp1 hK hlam hV hpos hle
    (by decide : 1 ≤ 4) htheta hG
  let b0 : Fin (2 ^ 4) := ⟨0, by decide⟩; let b1 : Fin (2 ^ 4) := ⟨1, by decide⟩
  let b2 : Fin (2 ^ 4) := ⟨2, by decide⟩; let b4 : Fin (2 ^ 4) := ⟨4, by decide⟩
  let r₀ : ℝ≥0 := ⟨1 * boxArea 1, mul_nonneg hlam hV⟩
  let ν₁ := (cascadeProductMeasure ⟨1 / 2, hp0, hp1⟩ r₀).map
    (finiteStageInterference (1 / 10) 5 4 0 (by decide))
  have hν₁_nn : ∀ᵐ x ∂ν₁, 0 ≤ x :=
    (ae_map_iff (measurable_finiteStageInterference (1 / 10) 5 4 0 (by decide)).aemeasurable
      measurableSet_Ici).mpr
      (ae_nonneg_finiteStageInterference hp0 hp1 hK r₀ 5 4 0 (by decide))
  have hν₁_lap : ∀ s, 0 ≤ s → ∫ x, Real.exp (-s * x) ∂ν₁ =
      finiteCascadeLaplace (1 / 2) (1 / 10) 1 (boxArea 1) 5 4 s := fun s hs ↦ by
    rw [integral_map (measurable_finiteStageInterference (1 / 10) 5 4 0 (by decide)).aemeasurable
      (by fun_prop)]
    exact integral_exp_neg_finiteStageInterference hp0 hp1 hK hs rfl (by decide : 1 ≤ 4) (by decide)
  refine ⟨?_, ?_, hant (by decide : b4 ≤ ⟨8, by decide⟩), hant (by decide : b2 ≤ b4),
    hant (by decide : b1 ≤ b2), hant (by decide : b0 ≤ b1), ?_⟩
  · exact (beamSwitchCondCoverage_opposite_half (lam := 1) (V := boxArea 1) h0 hp0 hp1 hK hpos
      (by decide : 1 ≤ 4) (by decide : 2 ^ (4 - 1) ≤ (⟨8, by decide⟩ : Fin (2 ^ 4)).1)
      htheta hG).symm.le
  · rw [beamSwitchCondCoverage_opposite_half (lam := 1) (V := boxArea 1) h0 hp0 hp1 hK hpos
        (by decide : 1 ≤ 4) (by decide : 2 ^ (4 - 1) ≤ (⟨8, by decide⟩ : Fin (2 ^ 4)).1)
        htheta hG,
      beamSwitchCondCoverage_opposite_half (lam := 1) (V := boxArea 1) h0 hp0 hp1 hK hpos
        (by decide : 1 ≤ 4) (by decide : 2 ^ (4 - 1) ≤ (⟨15, by decide⟩ : Fin (2 ^ 4)).1)
        htheta hG]
  · exact randomBeamCoverage_le_bestBeamCoverage hν₁_nn hν₁_lap hp0 hp1 hK hlam hV
      (by decide : 1 ≤ 4) htheta hG

end Papers.arxiv_2111_10815
