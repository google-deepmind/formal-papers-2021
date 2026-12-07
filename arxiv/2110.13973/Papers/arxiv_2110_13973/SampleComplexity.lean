module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilip Arumugam, Benjamin Van Roy, "The
   Value of Information When Deciding What to Learn", arXiv:2110.13973 (v1),
   https://arxiv.org/abs/2110.13973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13973.Defs
public import Papers.arxiv_2110_13973.BanditModel
public import PaperLib.InformationTheory.Entropy.UniformContinuity

/-!
# Uniform Continuity and Finite-Sample Complexity of the Plug-In Rate-Distortion Function

Formalization of Appendix B `Fact 4` ($\ell_1$ uniform continuity of discrete Shannon entropy),
properties of the global and posterior-supported minimum positive distortion gaps $\widetilde{D}$
and $D(\mathbb{P}_{\mathcal{E}})$ (with a 3-environment, 2-action bandit separation witness),
Section 3.1 & Appendix C `Lemma 3` (uniform continuity of the discrete rate-distortion function),
Section 3.1 & Appendix C `Corollary 1` (finite-sample complexity of the plug-in rate-distortion
estimator), and multi-armed bandit specializations for `arXiv:2110.13973v1` (*The Value of
Information When Deciding What to Learn*, Dilip Arumugam and Benjamin Van Roy), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_13973.fact_unicont_entropy`,
  `Papers.arxiv_2110_13973.fact_unicont_entropy_measure`.
- `Papers.arxiv_2110_13973.posteriorPosDistortionPairs_subset_posDistortionPairs`,
  `Papers.arxiv_2110_13973.globalMinPosDistortion_pos_of_nonempty`,
  `Papers.arxiv_2110_13973.globalMinPosDistortion_pos`,
  `Papers.arxiv_2110_13973.posteriorMinPosDistortion_le_one`,
  `Papers.arxiv_2110_13973.posteriorMinPosDistortion_eq_ciInf`,
  `Papers.arxiv_2110_13973.posteriorMinPosDistortion_eq_min'`,
  `Papers.arxiv_2110_13973.exists_bandit_globalMinPosDistortion_lt_posteriorMinPosDistortion`.
- `Papers.arxiv_2110_13973.abs_rateDistortion_sub_le_three_mul`,
  `Papers.arxiv_2110_13973.lemma_unicon_rdf`, `Papers.arxiv_2110_13973.lemma_unicon_rdf_plugin`,
  `Papers.arxiv_2110_13973.lemma_unicon_rdf_bandit`.
- `Papers.arxiv_2110_13973.rdSampleModulusInv`,
  `Papers.arxiv_2110_13973.rdSampleModulusInv_def`,
  `Papers.arxiv_2110_13973.rdSampleModulusInv_pos_and_lt`,
  `Papers.arxiv_2110_13973.nat_pos_of_rdSampleBound`,
  `Papers.arxiv_2110_13973.corollary_sample_complexity_rdf`,
  `Papers.arxiv_2110_13973.corollary_sample_complexity_rdf_bandit`.

## Source correspondence

In `neurips_arxiv.tex` (`arXiv:2110.13973v1`):
- Appendix B (`Fact 4`, lines 450–453): `fact_unicont_entropy`,
  `fact_unicont_entropy_measure`.
- Section 3.1 (lines 256–265):
  `posteriorPosDistortionPairs_subset_posDistortionPairs`, `globalMinPosDistortion_pos`,
  `posteriorMinPosDistortion_le_one`, `posteriorMinPosDistortion_eq_ciInf`,
  `posteriorMinPosDistortion_eq_min'`,
  `exists_bandit_globalMinPosDistortion_lt_posteriorMinPosDistortion`.
- Section 3.1 & Appendix C (`Lemma 3`, lines 267–270, 530–536):
  `abs_rateDistortion_sub_le_three_mul`, `lemma_unicon_rdf`, `lemma_unicon_rdf_plugin`,
  `lemma_unicon_rdf_bandit`.
- Section 3.1 & Appendix C (`Corollary 1`, lines 272–274, 538–544): `rdSampleModulusInv`,
  `rdSampleModulusInv_pos_and_lt`, `nat_pos_of_rdSampleBound`, `corollary_sample_complexity_rdf`,
  `corollary_sample_complexity_rdf_bandit`.

## Formalization Notes

`lemma_unicon_rdf` and `corollary_sample_complexity_rdf` make explicit $0 \le d \le 1$ (Footnote 2),
normal distortion ($\forall e, \exists x, d(e, x) = 0$), and nonemptiness of
`posteriorPosDistortionPairs p d` so $D(\mathbb{P}_{\mathcal{E}}) > 0$ is well-defined; see
`README.md#formalization-notes`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2110_13973

/-! ### 1. Appendix B `Fact 4`: $\ell_1$ uniform continuity of discrete Shannon entropy -/

/-- $\ell_1$ uniform continuity of discrete Shannon entropy: for probability mass functions `P` and
`Q` on a finite alphabet `X` with `pmfL1Dist P Q ≤ 1 / 2`,
`|pmfShannonEntropyReal P - pmfShannonEntropyReal Q| ≤
  pmfL1Dist P Q * Real.log ((Fintype.card X : ℝ) / pmfL1Dist P Q)`. -/
theorem fact_unicont_entropy {X : Type*} [Fintype X] (P Q : PMF X)
    (h : pmfL1Dist P Q ≤ 1 / 2) :
    |pmfShannonEntropyReal P - pmfShannonEntropyReal Q| ≤
      pmfL1Dist P Q * Real.log ((Fintype.card X : ℝ) / pmfL1Dist P Q) :=
  abs_pmfShannonEntropyReal_sub_le_mul_log P Q h

/-- Measure-level variant of `fact_unicont_entropy` for `shannonEntropyReal` on probability
measures over a finite measurable singleton space `X`. -/
theorem fact_unicont_entropy_measure {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∑ x : X, |μ.real {x} - ν.real {x}| ≤ 1 / 2) :
    |shannonEntropyReal μ - shannonEntropyReal ν| ≤
      (∑ x : X, |μ.real {x} - ν.real {x}|) *
        Real.log ((Fintype.card X : ℝ) / ∑ x : X, |μ.real {x} - ν.real {x}|) :=
  abs_shannonEntropyReal_sub_le μ ν h

/-! ### 2. Properties of $\widetilde{D}$ and $D(\mathbb{P}_{\mathcal{E}})$ -/

/-- Every posterior-supported positive-distortion pair lies in `posDistortionPairs d`. -/
theorem posteriorPosDistortionPairs_subset_posDistortionPairs {Θ Ξ : Type*}
    (p : PMF Θ) (d : Θ → Ξ → ℝ) :
    posteriorPosDistortionPairs p d ⊆ posDistortionPairs d := fun _ hz ↦
  mem_posDistortionPairs_iff.mpr (mem_posteriorPosDistortionPairs_iff.mp hz).2

/-- Over finite alphabets, `globalMinPosDistortion d > 0` when `posDistortionPairs d` is nonempty.
-/
theorem globalMinPosDistortion_pos_of_nonempty {Θ Ξ : Type*} [Finite Θ] [Finite Ξ]
    {d : Θ → Ξ → ℝ} (hne : (posDistortionPairs d).Nonempty) :
    0 < globalMinPosDistortion d := by
  let hfin : ((fun z : Θ × Ξ ↦ d z.1 z.2) '' posDistortionPairs d).Finite := Set.toFinite _
  have hfin_ne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr (hne.image _)
  rcases hfin.mem_toFinset.mp (Finset.min'_mem hfin.toFinset hfin_ne) with ⟨z, hz, hm_eq⟩
  have hm_pos : 0 < hfin.toFinset.min' hfin_ne := by
    rw [← hm_eq]; exact mem_posDistortionPairs_iff.mp hz
  rw [globalMinPosDistortion_def]
  exact hm_pos.trans_le (le_csInf (hne.image _) fun x hx ↦
    Finset.min'_le hfin.toFinset x (hfin.mem_toFinset.mpr hx))

/-- Over finite alphabets, `globalMinPosDistortion d > 0` whenever
`posteriorPosDistortionPairs p d` is nonempty. -/
theorem globalMinPosDistortion_pos {Θ Ξ : Type*} [Finite Θ] [Finite Ξ]
    {p : PMF Θ} {d : Θ → Ξ → ℝ} (hne : (posteriorPosDistortionPairs p d).Nonempty) :
    0 < globalMinPosDistortion d :=
  globalMinPosDistortion_pos_of_nonempty
    (hne.mono (posteriorPosDistortionPairs_subset_posDistortionPairs p d))

/-- When `d ≤ 1` pointwise and `posteriorPosDistortionPairs p d` is nonempty,
`posteriorMinPosDistortion p d ≤ 1`. -/
theorem posteriorMinPosDistortion_le_one {Θ Ξ : Type*} {p : PMF Θ} {d : Θ → Ξ → ℝ}
    (hne : (posteriorPosDistortionPairs p d).Nonempty) (hd1 : ∀ e x, d e x ≤ 1) :
    posteriorMinPosDistortion p d ≤ 1 := by
  obtain ⟨⟨e, x⟩, hex⟩ := hne
  have hex' := mem_posteriorPosDistortionPairs_iff.mp hex
  exact (posteriorMinPosDistortion_le_of_pos hex'.1 hex'.2).trans (hd1 e x)

/-- Nested-infimum characterization of `posteriorMinPosDistortion` when every supported
environment admits at least one positive-distortion target action. -/
theorem posteriorMinPosDistortion_eq_ciInf {Θ Ξ : Type*}
    {p : PMF Θ} {d : Θ → Ξ → ℝ} (hrow : ∀ e, p e ≠ 0 → ∃ x, 0 < d e x) :
    posteriorMinPosDistortion p d =
      ⨅ e : {e : Θ // p e ≠ 0}, ⨅ x : {x : Ξ // 0 < d e.1 x}, d e.1 x.1 := by
  obtain ⟨e₀, he₀⟩ := p.support_nonempty
  have he₀_ne : p e₀ ≠ 0 := (p.mem_support_iff e₀).mp he₀
  obtain ⟨x₀, hx₀⟩ := hrow e₀ he₀_ne
  have hne : (posteriorPosDistortionPairs p d).Nonempty :=
    ⟨(e₀, x₀), mem_posteriorPosDistortionPairs_iff.mpr ⟨he₀_ne, hx₀⟩⟩
  have _ : Nonempty {e : Θ // p e ≠ 0} := ⟨⟨e₀, he₀_ne⟩⟩
  have hrow_ne : ∀ e : {e : Θ // p e ≠ 0}, Nonempty {x : Ξ // 0 < d e.1 x} :=
    fun e ↦ let ⟨x, hx⟩ := hrow e.1 e.2; ⟨⟨x, hx⟩⟩
  have hbdd_outer : BddBelow (range fun e : {e : Θ // p e ≠ 0} ↦
      ⨅ x : {x : Ξ // 0 < d e.1 x}, d e.1 x.1) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; have _ := hrow_ne e; exact le_ciInf fun x ↦ x.2.le⟩
  refine le_antisymm (le_ciInf fun e ↦ ?_) ?_
  · have _ := hrow_ne e; exact le_ciInf fun x ↦ posteriorMinPosDistortion_le_of_pos e.2 x.2
  · rw [posteriorMinPosDistortion_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨⟨e, x⟩, hmem, rfl⟩
    have hmem' := mem_posteriorPosDistortionPairs_iff.mp hmem
    have _ := hrow_ne ⟨e, hmem'.1⟩
    have hbdd_inner : BddBelow (range fun x' : {x' : Ξ // 0 < d e x'} ↦ d e x'.1) :=
      ⟨0, by rintro _ ⟨x', rfl⟩; exact x'.2.le⟩
    exact (ciInf_le hbdd_outer ⟨e, hmem'.1⟩).trans (ciInf_le hbdd_inner ⟨x, hmem'.2⟩)

/-- Finite nested-minimum characterization
$D(\mathbb{P}_{\mathcal{E}}) = \min_{e : p(e) > 0} \min_{x : d(e, x) > 0} d(e, x)$. -/
theorem posteriorMinPosDistortion_eq_min' {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ]
    {p : PMF Θ} {d : Θ → Ξ → ℝ} (hrow : ∀ e, p e ≠ 0 → ∃ x, 0 < d e x) :
    let supp : Finset Θ := @Finset.filter Θ (fun e ↦ 0 < (p e).toReal)
      (Classical.decPred _) Finset.univ
    let posAct : Θ → Finset Ξ := fun e ↦
      @Finset.filter Ξ (fun x ↦ 0 < d e x) (Classical.decPred _) Finset.univ
    ∃ (hsupp : supp.Nonempty) (hact : ∀ e ∈ supp, (posAct e).Nonempty),
      posteriorMinPosDistortion p d =
        supp.attach.inf' hsupp.attach fun e ↦ (posAct e.1).inf' (hact e.1 e.2) (d e.1) := by
  classical
  let supp : Finset Θ := Finset.univ.filter fun e ↦ 0 < (p e).toReal
  let posAct : Θ → Finset Ξ := fun e ↦ Finset.univ.filter fun x ↦ 0 < d e x
  have hp_of_mem : ∀ {e}, e ∈ supp → p e ≠ 0 := fun he h0 ↦ by
    have hpos := (Finset.mem_filter.mp he).2; simp [h0] at hpos
  have hsupp : supp.Nonempty := by
    obtain ⟨e₀, he₀⟩ := p.support_nonempty
    exact ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ENNReal.toReal_pos ((p.mem_support_iff e₀).mp he₀) (p.apply_ne_top e₀)⟩⟩
  have hact : ∀ e ∈ supp, (posAct e).Nonempty := fun e he ↦
    let ⟨x, hx⟩ := hrow e (hp_of_mem he); ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  refine ⟨hsupp, hact, le_antisymm
    (Finset.le_inf' _ _ fun e _ ↦ Finset.le_inf' _ _ fun x hx ↦
      posteriorMinPosDistortion_le_of_pos (hp_of_mem e.2) (Finset.mem_filter.mp hx).2) ?_⟩
  obtain ⟨e₀, he₀⟩ := hsupp; obtain ⟨x₀, hx₀⟩ := hrow e₀ (hp_of_mem he₀)
  rw [posteriorMinPosDistortion_def]
  refine le_csInf (Set.Nonempty.image _
    ⟨(e₀, x₀), mem_posteriorPosDistortionPairs_iff.mpr ⟨hp_of_mem he₀, hx₀⟩⟩) ?_
  rintro _ ⟨⟨e, x⟩, hmem, rfl⟩
  have hmem' := mem_posteriorPosDistortionPairs_iff.mp hmem
  have he : e ∈ supp := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ENNReal.toReal_pos hmem'.1 (p.apply_ne_top e)⟩
  exact (Finset.inf'_le _ (Finset.mem_attach supp ⟨e, he⟩)).trans
    (Finset.inf'_le (d e) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem'.2⟩))

private def bernoulliRealBool (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one])

/-- **Strict separation between $\widetilde{D}$ and $D(\mathbb{P}_{\mathcal{E}})$**:
a concrete 3-environment, 2-action `[0, 1]`-reward bandit model and posterior `p : PMF (Fin 3)`
satisfying `globalMinPosDistortion M.targetActionDistortion <
  posteriorMinPosDistortion p M.targetActionDistortion`. -/
theorem exists_bandit_globalMinPosDistortion_lt_posteriorMinPosDistortion :
    ∃ (M : BanditRewardModel (Fin 3) (Fin 2) Bool) (p : PMF (Fin 3)),
      (∀ a o, M.obsReward a o ∈ Icc (0 : ℝ) 1) ∧
      (posteriorPosDistortionPairs p M.targetActionDistortion).Nonempty ∧
      globalMinPosDistortion M.targetActionDistortion <
        posteriorMinPosDistortion p M.targetActionDistortion := by
  let w : Fin 3 → Fin 2 → ℝ
    | 0, 0 => 1 | 0, 1 => 9 / 10 | 1, 0 => 1 | 1, 1 => 1 / 2 | 2, 0 => 1 / 4 | 2, 1 => 1
  have hw0 : ∀ e a, 0 ≤ w e a := fun e a ↦ by fin_cases e <;> fin_cases a <;> norm_num [w]
  have hw1 : ∀ e a, w e a ≤ 1 := fun e a ↦ by fin_cases e <;> fin_cases a <;> norm_num [w]
  let M : BanditRewardModel (Fin 3) (Fin 2) Bool :=
    ⟨fun e a ↦ bernoulliRealBool (w e a) (hw0 e a) (hw1 e a), fun _ o ↦ if o then 1 else 0⟩
  let p : PMF (Fin 3) := PMF.ofFintype
    (fun e : Fin 3 ↦ if e = 0 then (0 : ℝ≥0∞) else (2 : ℝ≥0∞)⁻¹)
    (by rw [Fin.sum_univ_three]; simp [ENNReal.inv_two_add_inv_two])
  have hmean : ∀ e a, M.meanReward e a = w e a := fun e a ↦ by
    rw [BanditRewardModel.meanReward_def, Fintype.sum_bool]
    simp [M, bernoulliRealBool, ENNReal.toReal_ofReal (hw0 e a)]
  have hopt : ∀ e, M.optimalMeanReward e = 1 := fun e ↦ by
    rw [BanditRewardModel.optimalMeanReward_def]
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ (hmean e a).trans_le (hw1 e a)) ?_
    fin_cases e
    · have h0 := Finset.le_sup' (M.meanReward 0) (Finset.mem_univ (0 : Fin 2))
      rwa [hmean 0 0] at h0
    · have h0 := Finset.le_sup' (M.meanReward 1) (Finset.mem_univ (0 : Fin 2))
      rwa [hmean 1 0] at h0
    · have h0 := Finset.le_sup' (M.meanReward 2) (Finset.mem_univ (1 : Fin 2))
      rwa [hmean 2 1] at h0
  have hdist : ∀ e a, M.targetActionDistortion e a = (1 - w e a) ^ 2 := fun e a ↦ by
    rw [BanditRewardModel.targetActionDistortion_def, hopt e, hmean e a]
  have hp0 : p 0 = 0 := by simp [p]
  have hne : (posteriorPosDistortionPairs p M.targetActionDistortion).Nonempty :=
    ⟨(1, 1), mem_posteriorPosDistortionPairs_iff.mpr ⟨by simp [p], by rw [hdist]; norm_num [w]⟩⟩
  have hglob : globalMinPosDistortion M.targetActionDistortion ≤ 1 / 100 := by
    rw [globalMinPosDistortion_def, show (1 / 100 : ℝ) = M.targetActionDistortion 0 1 by
      rw [hdist]; norm_num [w]]
    refine csInf_le ⟨0, ?_⟩ ⟨(0, 1), mem_posDistortionPairs_iff.mpr (by rw [hdist]; norm_num [w]),
      rfl⟩
    rintro _ ⟨z, hz, rfl⟩; exact (mem_posDistortionPairs_iff.mp hz).le
  have hpost : 1 / 4 ≤ posteriorMinPosDistortion p M.targetActionDistortion := by
    rw [posteriorMinPosDistortion_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨⟨e, a⟩, hmem, rfl⟩
    rcases mem_posteriorPosDistortionPairs_iff.mp hmem with ⟨hpe, hpos⟩
    change 1 / 4 ≤ M.targetActionDistortion e a; rw [hdist] at hpos ⊢
    fin_cases e
    · exact False.elim (hpe hp0)
    · fin_cases a <;> [norm_num [w] at hpos; norm_num [w]]
    · fin_cases a <;> [norm_num [w]; norm_num [w] at hpos]
  exact ⟨M, p, fun _ o ↦ by cases o <;> simp [M], hne, by linarith⟩

/-! ### 3. Section 3.1 & Appendix C `Lemma 3`: Uniform continuity of `rateDistortion` -/

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (q : PMF α) :
    ∑ a : α, (q a).toReal = 1 := by
  have htsum := q.tsum_coe; rw [tsum_fintype] at htsum
  rw [← ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a), htsum, ENNReal.toReal_one]

private lemma channelMutualInfoNat_eq_entropy_add_sub {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ]
    (p : PMF Θ) (W : DiscreteChannel Θ Ξ) :
    channelMutualInfoNat p W = pmfShannonEntropyReal p +
      pmfShannonEntropyReal (channelOutputPMF p W) -
      pmfShannonEntropyReal (channelJointPMF p W) := by
  linarith [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal p W,
    pmfShannonEntropyReal_channelJointPMF p W]

private def coupledWeight {Θ Ξ : Type*} [DecidableEq Ξ] (p pHat : PMF Θ)
    (W : DiscreteChannel Θ Ξ) (xStar : Θ → Ξ) (e : Θ) (x : Ξ) : ℝ :=
  min (p e).toReal (pHat e).toReal * (W e x).toReal +
    max ((pHat e).toReal - (p e).toReal) 0 * (if x = xStar e then 1 else 0)

private lemma coupledWeight_nonneg {Θ Ξ : Type*} [DecidableEq Ξ] (p pHat : PMF Θ)
    (W : DiscreteChannel Θ Ξ) (xStar : Θ → Ξ) (e : Θ) (x : Ξ) :
    0 ≤ coupledWeight p pHat W xStar e x :=
  add_nonneg (mul_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg) (mul_nonneg (le_max_right _ _) (by split_ifs <;> norm_num))

private lemma sum_coupledWeight {Θ Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ] (p pHat : PMF Θ)
    (W : DiscreteChannel Θ Ξ) (xStar : Θ → Ξ) (e : Θ) :
    ∑ x : Ξ, coupledWeight p pHat W xStar e x = (pHat e).toReal := by
  simp only [coupledWeight, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_pmf_toReal_eq_one (W e), mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases le_total (p e).toReal (pHat e).toReal with hle | hle
  · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]; ring
  · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle)]; ring

private def coupledChannel {Θ Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ] (p pHat : PMF Θ)
    (W : DiscreteChannel Θ Ξ) (xStar : Θ → Ξ) : DiscreteChannel Θ Ξ := fun e ↦
  if h : (pHat e).toReal = 0 then PMF.pure (xStar e)
  else PMF.ofFintype
    (fun x ↦ ENNReal.ofReal (coupledWeight p pHat W xStar e x / (pHat e).toReal)) (by
      have hp_pos : 0 < (pHat e).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
        div_nonneg (coupledWeight_nonneg p pHat W xStar e x) hp_pos.le,
        ← Finset.sum_div, sum_coupledWeight p pHat W xStar e, div_self h, ENNReal.ofReal_one])

private lemma toReal_channelJointPMF_coupledChannel {Θ Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]
    (p pHat : PMF Θ) (W : DiscreteChannel Θ Ξ) (xStar : Θ → Ξ) (e : Θ) (x : Ξ) :
    (channelJointPMF pHat (coupledChannel p pHat W xStar) (e, x)).toReal =
      coupledWeight p pHat W xStar e x := by
  rw [channelJointPMF_apply, ENNReal.toReal_mul]; dsimp only [coupledChannel]
  split_ifs with h
  · rw [h, zero_mul]; simp [coupledWeight, h, ENNReal.toReal_nonneg]
  · have hp_pos : 0 < (pHat e).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
    rw [PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (div_nonneg (coupledWeight_nonneg p pHat W xStar e x) hp_pos.le),
      mul_div_cancel₀ _ h]

private lemma coupledChannel_mem_rdFeasibleChannels {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ]
    [DecidableEq Ξ] {p pHat : PMF Θ} {d : Θ → Ξ → ℝ} {D : ℝ} {W : DiscreteChannel Θ Ξ}
    (hW : W ∈ rdFeasibleChannels p d D) (hd0 : ∀ e x, 0 ≤ d e x)
    {xStar : Θ → Ξ} (hxStar : ∀ e, d e (xStar e) = 0) :
    coupledChannel p pHat W xStar ∈ rdFeasibleChannels pHat d D := by
  rw [mem_rdFeasibleChannels_iff] at hW ⊢
  rw [expectedDistortion_eq_sum_channelJointPMF, Fintype.sum_prod_type]
  calc
    ∑ e : Θ, ∑ x : Ξ, (channelJointPMF pHat (coupledChannel p pHat W xStar) (e, x)).toReal * d e x
      = ∑ e : Θ, ∑ x : Ξ, min (p e).toReal (pHat e).toReal * (W e x).toReal * d e x :=
          Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun x _ ↦ by
            rw [toReal_channelJointPMF_coupledChannel]; dsimp only [coupledWeight]
            have h0 : (if x = xStar e then (1 : ℝ) else 0) * d e x = 0 := by
              split_ifs with h <;> simp [h, hxStar]
            rw [add_mul, mul_assoc (max ((pHat e).toReal - (p e).toReal) 0), h0, mul_zero,
              add_zero, mul_assoc]
    _ ≤ ∑ e : Θ, ∑ x : Ξ, (p e).toReal * (W e x).toReal * d e x :=
          Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_left _ _) ENNReal.toReal_nonneg) (hd0 e x)
    _ ≤ D := (expectedDistortion_def p W d).symm ▸ hW

private lemma pmfL1Dist_channelJointPMF_coupledChannel {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ]
    [DecidableEq Ξ] (p pHat : PMF Θ) (W : DiscreteChannel Θ Ξ) (xStar : Θ → Ξ) :
    pmfL1Dist (channelJointPMF p W) (channelJointPMF pHat (coupledChannel p pHat W xStar)) =
      pmfL1Dist p pHat := by
  rw [pmfL1Dist_def, Fintype.sum_prod_type, pmfL1Dist_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases le_or_gt (p e).toReal (pHat e).toReal with hle | hgt
  · have hterm : ∀ x : Ξ, |(channelJointPMF p W (e, x)).toReal -
        (channelJointPMF pHat (coupledChannel p pHat W xStar) (e, x)).toReal| =
        ((pHat e).toReal - (p e).toReal) * (if x = xStar e then 1 else 0) := fun x ↦ by
      rw [channelJointPMF_apply, ENNReal.toReal_mul, toReal_channelJointPMF_coupledChannel]
      dsimp only [coupledWeight]
      rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle), abs_sub_comm, add_sub_cancel_left]
      exact abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hle) (by split_ifs <;> norm_num))
    simp_rw [hterm]
    simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  · have hge : (pHat e).toReal ≤ (p e).toReal := hgt.le
    have hterm : ∀ x : Ξ, |(channelJointPMF p W (e, x)).toReal -
        (channelJointPMF pHat (coupledChannel p pHat W xStar) (e, x)).toReal| =
        ((p e).toReal - (pHat e).toReal) * (W e x).toReal := fun x ↦ by
      rw [channelJointPMF_apply, ENNReal.toReal_mul, toReal_channelJointPMF_coupledChannel]
      dsimp only [coupledWeight]
      rw [min_eq_right hge, max_eq_right (sub_nonpos.mpr hge), zero_mul, add_zero, ← sub_mul]
      exact abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hge) ENNReal.toReal_nonneg)
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_pmf_toReal_eq_one (W e), mul_one,
      abs_of_nonneg (sub_nonneg.mpr hge)]

private lemma rateDistortion_le_add_three_mul_entropyModulus {Θ Ξ : Type*}
    [Fintype Θ] [Fintype Ξ] [Nonempty Ξ] (p pHat : PMF Θ)
    {d : Θ → Ξ → ℝ} (hd0 : ∀ e x, 0 ≤ d e x) (hzero : ∀ e, ∃ x, d e x = 0)
    (hL1 : pmfL1Dist p pHat ≤ 1 / 4) {D : ℝ} (hD : 0 ≤ D) :
    rateDistortion pHat d D ≤ rateDistortion p d D +
      3 * entropyModulus (Fintype.card Θ * Fintype.card Ξ) (pmfL1Dist p pHat) := by
  classical
  have _ : Nonempty Θ := p.support_nonempty.nonempty
  let xStar : Θ → Ξ := fun e ↦ Classical.choose (hzero e)
  have hxStar : ∀ e, d e (xStar e) = 0 := fun e ↦ Classical.choose_spec (hzero e)
  have hfeas : (rdFeasibleChannels p d D).Nonempty := by
    refine ⟨fun e ↦ PMF.pure (xStar e), ?_⟩
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_def]
    have hsum0 : ∑ e : Θ, ∑ x : Ξ, (p e).toReal * (PMF.pure (xStar e) x).toReal * d e x = 0 :=
      Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun x _ ↦ by
        by_cases hx : x = xStar e <;> simp [PMF.pure_apply, hx, hxStar]
    linarith
  let Δ : ℝ := pmfL1Dist p pHat
  let M : ℝ := (Fintype.card Θ * Fintype.card Ξ : ℝ)
  have hcsInf : rateDistortion pHat d D - 3 * entropyModulus M Δ ≤ rateDistortion p d D := by
    rw [rateDistortion_def p]
    refine le_csInf (hfeas.image _) ?_
    rintro _ ⟨W, hW, rfl⟩
    let W' := coupledChannel p pHat W xStar
    have hW' : W' ∈ rdFeasibleChannels pHat d D :=
      coupledChannel_mem_rdFeasibleChannels hW hd0 hxStar
    have hjoint_eq : pmfL1Dist (channelJointPMF p W) (channelJointPMF pHat W') = Δ :=
      pmfL1Dist_channelJointPMF_coupledChannel p pHat W xStar
    have hout_le : pmfL1Dist (channelOutputPMF p W) (channelOutputPMF pHat W') ≤ Δ := by
      rw [← map_snd_channelJointPMF p W, ← map_snd_channelJointPMF pHat W', ← hjoint_eq]
      exact pmfL1Dist_map_le _ _ Prod.snd
    have hcardS_pos : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
    have hcardX_pos : (0 : ℝ) < Fintype.card Ξ := Nat.cast_pos.mpr Fintype.card_pos
    have hcardX_ge1 : (1 : ℝ) ≤ Fintype.card Ξ := Nat.one_le_cast.mpr Fintype.card_pos
    have hcardS_ge1 : (1 : ℝ) ≤ Fintype.card Θ := Nat.one_le_cast.mpr Fintype.card_pos
    have hΔ_nn : 0 ≤ Δ := pmfL1Dist_nonneg p pHat
    have hE1 : |pmfShannonEntropyReal pHat - pmfShannonEntropyReal p| ≤ entropyModulus M Δ := by
      rw [abs_sub_comm]
      exact (abs_pmfShannonEntropyReal_sub_le p pHat (hL1.trans (by norm_num))).trans
        (entropyModulus_mono_left hcardS_pos (by dsimp [M]; nlinarith) hΔ_nn)
    have hE2 : |pmfShannonEntropyReal (channelOutputPMF pHat W') -
        pmfShannonEntropyReal (channelOutputPMF p W)| ≤ entropyModulus M Δ := by
      rw [abs_sub_comm]
      exact (abs_pmfShannonEntropyReal_sub_le_of_le_quarter
          (channelOutputPMF p W) (channelOutputPMF pHat W') hout_le hL1).trans
        (entropyModulus_mono_left hcardX_pos (by dsimp [M]; nlinarith) hΔ_nn)
    have hE3 : |pmfShannonEntropyReal (channelJointPMF p W) -
        pmfShannonEntropyReal (channelJointPMF pHat W')| ≤ entropyModulus M Δ := by
      have h3 := abs_pmfShannonEntropyReal_sub_le (channelJointPMF p W) (channelJointPMF pHat W')
        (hjoint_eq.trans_le (hL1.trans (by norm_num)))
      have hcard_prod : (Fintype.card (Θ × Ξ) : ℝ) = M := by simp [M, Fintype.card_prod]
      rwa [hjoint_eq, hcard_prod] at h3
    have hmi_diff : channelMutualInfoNat pHat W' - channelMutualInfoNat p W ≤
        3 * entropyModulus M Δ := by
      rw [channelMutualInfoNat_eq_entropy_add_sub, channelMutualInfoNat_eq_entropy_add_sub]
      linarith [(le_abs_self _).trans hE1, (le_abs_self _).trans hE2, (le_abs_self _).trans hE3]
    linarith [rateDistortion_le_of_mem_rdFeasibleChannels hW']
  exact sub_le_iff_le_add.mp hcsInf

/-- **Sharper uniform continuity of `rateDistortion` (coupling constant `3`)**: assuming only
`0 ≤ d e x`, `∀ e, ∃ x, d e x = 0`, and `pmfL1Dist p pHat ≤ 1 / 4`, for every `D ≥ 0`:
`|rateDistortion p d D - rateDistortion pHat d D| ≤
  3 * pmfL1Dist p pHat * Real.log ((Fintype.card Θ * Fintype.card Ξ : ℝ) /
    pmfL1Dist p pHat)`. -/
theorem abs_rateDistortion_sub_le_three_mul {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ]
    [Nonempty Ξ] {p pHat : PMF Θ} {d : Θ → Ξ → ℝ}
    (hd0 : ∀ e x, 0 ≤ d e x) (hzero : ∀ e, ∃ x, d e x = 0)
    (hL1 : pmfL1Dist p pHat ≤ 1 / 4) {D : ℝ} (hD : 0 ≤ D) :
    |rateDistortion p d D - rateDistortion pHat d D| ≤
      3 * pmfL1Dist p pHat *
        Real.log ((Fintype.card Θ * Fintype.card Ξ : ℝ) / pmfL1Dist p pHat) := by
  have h1 := rateDistortion_le_add_three_mul_entropyModulus p pHat hd0 hzero hL1 hD
  have h2 := rateDistortion_le_add_three_mul_entropyModulus pHat p hd0 hzero
    (by rwa [pmfL1Dist_comm]) hD
  rw [pmfL1Dist_comm] at h2
  have habs : |rateDistortion p d D - rateDistortion pHat d D| ≤
      3 * entropyModulus (Fintype.card Θ * Fintype.card Ξ) (pmfL1Dist p pHat) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rwa [entropyModulus_def, ← mul_assoc] at habs

/-- Uniform continuity of discrete `rateDistortion` under bounded normal distortion
(`0 ≤ d e x ≤ 1`, `∀ e, ∃ x, d e x = 0`) and nonempty `posteriorPosDistortionPairs p d`: if
`pmfL1Dist p pHat ≤ posteriorMinPosDistortion p d / 4`, then for every `D ≥ 0`:
`|rateDistortion p d D - rateDistortion pHat d D| ≤
  (7 / posteriorMinPosDistortion p d) * pmfL1Dist p pHat *
    Real.log ((Fintype.card Θ * Fintype.card Ξ : ℝ) / pmfL1Dist p pHat)`. -/
theorem lemma_unicon_rdf {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ]
    {p pHat : PMF Θ} {d : Θ → Ξ → ℝ}
    (hd0 : ∀ e x, 0 ≤ d e x) (hd1 : ∀ e x, d e x ≤ 1) (hzero : ∀ e, ∃ x, d e x = 0)
    (hpos : (posteriorPosDistortionPairs p d).Nonempty)
    (hL1 : pmfL1Dist p pHat ≤ posteriorMinPosDistortion p d / 4)
    {D : ℝ} (hD : 0 ≤ D) :
    |rateDistortion p d D - rateDistortion pHat d D| ≤
      (7 / posteriorMinPosDistortion p d) * pmfL1Dist p pHat *
        Real.log ((Fintype.card Θ * Fintype.card Ξ : ℝ) / pmfL1Dist p pHat) := by
  have _ : Nonempty Θ := p.support_nonempty.nonempty
  have _ : Nonempty Ξ := ⟨hpos.some.2⟩
  have hDp_pos : 0 < posteriorMinPosDistortion p d := posteriorMinPosDistortion_pos hpos
  have hDp_le : posteriorMinPosDistortion p d ≤ 1 := posteriorMinPosDistortion_le_one hpos hd1
  have hL1_quarter : pmfL1Dist p pHat ≤ 1 / 4 := hL1.trans (by linarith)
  have hthree := abs_rateDistortion_sub_le_three_mul hd0 hzero hL1_quarter hD
  have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card Θ * Fintype.card Ξ : ℝ) := by
    nlinarith [show (1 : ℝ) ≤ Fintype.card Θ from Nat.one_le_cast.mpr Fintype.card_pos,
      show (1 : ℝ) ≤ Fintype.card Ξ from Nat.one_le_cast.mpr Fintype.card_pos]
  have hmod_nn : 0 ≤ entropyModulus (Fintype.card Θ * Fintype.card Ξ) (pmfL1Dist p pHat) :=
    entropyModulus_nonneg (pmfL1Dist_nonneg p pHat) (hL1_quarter.trans (by linarith))
  have hcoeff : (3 : ℝ) ≤ 7 / posteriorMinPosDistortion p d := by
    rw [le_div_iff₀ hDp_pos]; nlinarith
  rw [entropyModulus_def] at hmod_nn
  rw [mul_assoc (3 : ℝ)] at hthree
  rw [mul_assoc (7 / posteriorMinPosDistortion p d)]
  exact hthree.trans (mul_le_mul_of_nonneg_right hcoeff hmod_nn)

/-- Plug-in specialization of `lemma_unicon_rdf` relating `rateDistortion p d D` and
`pluginRateDistortion hz samples d D ω` via `empiricalL1Dist`. -/
theorem lemma_unicon_rdf_plugin {Ω Θ Ξ : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype Ξ]
    {p : PMF Θ} {d : Θ → Ξ → ℝ} (hd0 : ∀ e x, 0 ≤ d e x) (hd1 : ∀ e x, d e x ≤ 1)
    (hzero : ∀ e, ∃ x, d e x = 0) (hpos : (posteriorPosDistortionPairs p d).Nonempty)
    {z : ℕ} (hz : 0 < z) (samples : Fin z → Ω → Θ) (ω : Ω)
    (hL1 : empiricalL1Dist samples (fun e ↦ (p e).toReal) ω ≤ posteriorMinPosDistortion p d / 4)
    {D : ℝ} (hD : 0 ≤ D) :
    |rateDistortion p d D - pluginRateDistortion hz samples d D ω| ≤
      (7 / posteriorMinPosDistortion p d) *
        empiricalL1Dist samples (fun e ↦ (p e).toReal) ω *
        Real.log ((Fintype.card Θ * Fintype.card Ξ : ℝ) /
          empiricalL1Dist samples (fun e ↦ (p e).toReal) ω) := by
  rw [pluginRateDistortion_def, ← pmfL1Dist_empiricalPosteriorPMF p hz samples ω]
  refine lemma_unicon_rdf hd0 hd1 hzero hpos ?_ hD
  rwa [pmfL1Dist_empiricalPosteriorPMF p hz samples ω]

/-- When all bandit rewards lie in `[0, 1]`, every arm's mean reward lies in `[0, 1]`. -/
theorem BanditRewardModel.meanReward_mem_Icc {Θ A O : Type*} [Fintype O]
    (M : BanditRewardModel Θ A O) (hrew : ∀ a o, M.obsReward a o ∈ Icc (0 : ℝ) 1)
    (e : Θ) (a : A) :
    M.meanReward e a ∈ Icc (0 : ℝ) 1 := by
  rw [BanditRewardModel.meanReward_def, mem_Icc]
  refine ⟨Finset.sum_nonneg fun o _ ↦ mul_nonneg ENNReal.toReal_nonneg (hrew a o).1, ?_⟩
  exact (Finset.sum_le_sum fun o _ ↦
    mul_le_mul_of_nonneg_left (hrew a o).2 ENNReal.toReal_nonneg).trans_eq
      (by simp [sum_pmf_toReal_eq_one (M.obsDist e a)])

/-- When all bandit rewards lie in `[0, 1]`, the optimal mean reward lies in `[0, 1]`. -/
theorem BanditRewardModel.optimalMeanReward_mem_Icc {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O)
    (hrew : ∀ a o, M.obsReward a o ∈ Icc (0 : ℝ) 1) (e : Θ) :
    M.optimalMeanReward e ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, ha⟩ := M.exists_meanReward_eq_optimalMeanReward e
  exact ha ▸ M.meanReward_mem_Icc hrew e a

/-- When all bandit rewards lie in `[0, 1]`, `M.targetActionDistortion e a ≤ 1`. -/
theorem BanditRewardModel.targetActionDistortion_le_one {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O)
    (hrew : ∀ a o, M.obsReward a o ∈ Icc (0 : ℝ) 1) (e : Θ) (a : A) :
    M.targetActionDistortion e a ≤ 1 := by
  rw [BanditRewardModel.targetActionDistortion_def]
  have hm := M.meanReward_mem_Icc hrew e a
  have hopt := M.optimalMeanReward_mem_Icc hrew e
  nlinarith [hm.1, hm.2, hopt.1, hopt.2, M.meanReward_le_optimalMeanReward e a]

/-- In every environment, at least one arm has zero `targetActionDistortion`. -/
theorem BanditRewardModel.exists_targetActionDistortion_eq_zero {Θ A O : Type*} [Fintype A]
    [Nonempty A] [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) :
    ∃ a : A, M.targetActionDistortion e a = 0 := by
  obtain ⟨a, ha⟩ := M.exists_meanReward_eq_optimalMeanReward e
  exact ⟨a, (M.targetActionDistortion_eq_zero_iff e a).mpr ha⟩

/-- Multi-armed bandit specialization of `lemma_unicon_rdf` for `M.targetActionDistortion` under
rewards bounded in `[0, 1]`. -/
theorem lemma_unicon_rdf_bandit {Θ A O : Type*} [Fintype Θ] [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O)
    (hrew : ∀ a o, M.obsReward a o ∈ Icc (0 : ℝ) 1) {p pHat : PMF Θ}
    (hpos : (posteriorPosDistortionPairs p M.targetActionDistortion).Nonempty)
    (hL1 : pmfL1Dist p pHat ≤ posteriorMinPosDistortion p M.targetActionDistortion / 4)
    {D : ℝ} (hD : 0 ≤ D) :
    |rateDistortion p M.targetActionDistortion D -
        rateDistortion pHat M.targetActionDistortion D| ≤
      (7 / posteriorMinPosDistortion p M.targetActionDistortion) * pmfL1Dist p pHat *
        Real.log ((Fintype.card Θ * Fintype.card A : ℝ) / pmfL1Dist p pHat) :=
  lemma_unicon_rdf M.targetActionDistortion_nonneg (M.targetActionDistortion_le_one hrew)
    M.exists_targetActionDistortion_eq_zero hpos hL1 hD

/-! ### 4. Section 3.1 & Appendix C `Corollary 1`: Finite-sample complexity of plug-in RDF -/

/-- Inverse continuity modulus $\phi^{-1}(y)$ for product alphabet size `cardSigma * cardXi`. -/
def rdSampleModulusInv (cardSigma cardXi : ℕ) (y : ℝ) : ℝ :=
  entropyModulusInv (cardSigma * cardXi : ℝ) y

/-- Definitional unfolding of `rdSampleModulusInv`. -/
lemma rdSampleModulusInv_def (cardSigma cardXi : ℕ) (y : ℝ) :
    rdSampleModulusInv cardSigma cardXi y = entropyModulusInv (cardSigma * cardXi : ℝ) y := by rfl

/-- Any nonempty open interval `(0, Real.log (Fintype.card Θ))` forces `2 ≤ Fintype.card Θ`. -/
theorem card_sigma_ge_two_of_mem_Ioo_log {Θ : Type*} [Fintype Θ] {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (Real.log (Fintype.card Θ))) :
    2 ≤ Fintype.card Θ := by
  by_contra hlt
  have hle : Fintype.card Θ ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  interval_cases Fintype.card Θ <;> simp at hε

/-- Domain bounds `0 < ε * D_P / 7 < ϕ_{|Σ||Ξ|}(D_P / 4) ≤ ϕ_{|Σ||Ξ|}(1 / 2)` when
`2 ≤ Fintype.card Θ`, `0 < D_P ≤ 1`, and `ε ∈ (0, log |Θ|)`. -/
theorem mul_div_seven_lt_entropyModulus {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ]
    [Nonempty Ξ] {D_P ε : ℝ} (hcard : 2 ≤ Fintype.card Θ) (hDp0 : 0 < D_P)
    (hDp1 : D_P ≤ 1) (hε : ε ∈ Ioo (0 : ℝ) (Real.log (Fintype.card Θ))) :
    0 < ε * D_P / 7 ∧
      ε * D_P / 7 < entropyModulus (Fintype.card Θ * Fintype.card Ξ) (D_P / 4) ∧
      entropyModulus (Fintype.card Θ * Fintype.card Ξ) (D_P / 4) ≤
        entropyModulus (Fintype.card Θ * Fintype.card Ξ) (1 / 2) := by
  have hcardS_pos : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr (by omega)
  have hcardX_ge1 : (1 : ℝ) ≤ Fintype.card Ξ := Nat.one_le_cast.mpr Fintype.card_pos
  have hM_ge2 : (2 : ℝ) ≤ (Fintype.card Θ * Fintype.card Ξ : ℝ) := by
    nlinarith [show (2 : ℝ) ≤ Fintype.card Θ by exact_mod_cast hcard]
  have hlt1 : ε * D_P / 7 < entropyModulus (Fintype.card Θ * Fintype.card Ξ) (D_P / 4) := by
    rw [entropyModulus_def]
    have harg : (Fintype.card Θ : ℝ) < (Fintype.card Θ * Fintype.card Ξ : ℝ) / (D_P / 4) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [mul_lt_mul_of_pos_left (by linarith : D_P / 4 < 1) hcardS_pos,
        show (Fintype.card Θ : ℝ) * 1 ≤ (Fintype.card Θ * Fintype.card Ξ : ℝ) by nlinarith]
    exact (show ε * D_P / 7 < (D_P / 4) * ε by linarith [mul_pos hε.1 hDp0]).trans
      (mul_lt_mul_of_pos_left (hε.2.trans (Real.log_lt_log hcardS_pos harg)) (by positivity))
  exact ⟨by have := hε.1; positivity, hlt1,
    (strictMonoOn_entropyModulus_Icc_half hM_ge2).monotoneOn
      ⟨by positivity, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)⟩

/-- Positivity and small-radius property `0 < rdSampleModulusInv ... (ε * D_P / 7) < D_P / 4`
when `2 ≤ Fintype.card Θ`, `0 < D_P ≤ 1`, and `ε ∈ (0, log |Θ|)`. -/
theorem rdSampleModulusInv_pos_and_lt {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ] [Nonempty Ξ]
    {D_P ε : ℝ} (hcard : 2 ≤ Fintype.card Θ) (hDp0 : 0 < D_P) (hDp1 : D_P ≤ 1)
    (hε : ε ∈ Ioo (0 : ℝ) (Real.log (Fintype.card Θ))) :
    0 < rdSampleModulusInv (Fintype.card Θ) (Fintype.card Ξ) (ε * D_P / 7) ∧
      rdSampleModulusInv (Fintype.card Θ) (Fintype.card Ξ) (ε * D_P / 7) < D_P / 4 := by
  have hM_ge2 : (2 : ℝ) ≤ (Fintype.card Θ * Fintype.card Ξ : ℝ) := by
    nlinarith [show (2 : ℝ) ≤ Fintype.card Θ by exact_mod_cast hcard,
      show (1 : ℝ) ≤ Fintype.card Ξ from Nat.one_le_cast.mpr Fintype.card_pos]
  obtain ⟨hy0, hy_lt, hy_le⟩ := mul_div_seven_lt_entropyModulus (Ξ := Ξ) hcard hDp0 hDp1 hε
  have hy_bound := hy_lt.le.trans hy_le
  rw [rdSampleModulusInv_def]
  refine ⟨entropyModulusInv_pos hM_ge2 hy0 hy_bound, ?_⟩
  refine (strictMonoOn_entropyModulus_Icc_half hM_ge2).lt_iff_lt
    (entropyModulusInv_mem_Icc hM_ge2 hy0.le hy_bound) ⟨by positivity, by linarith⟩ |>.mp ?_
  rwa [entropyModulus_entropyModulusInv hM_ge2 hy0.le hy_bound]

/-- The finite-sample complexity lower bound on `z` automatically implies `0 < z`. -/
theorem nat_pos_of_rdSampleBound {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ]
    {p : PMF Θ} {d : Θ → Ξ → ℝ} {δ ε : ℝ} {z : ℕ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hε : ε ∈ Ioo (0 : ℝ) (Real.log (Fintype.card Θ)))
    (hpos : (posteriorPosDistortionPairs p d).Nonempty) (hd1 : ∀ e x, d e x ≤ 1)
    (hz_ge : (z : ℝ) ≥
      (2 / rdSampleModulusInv (Fintype.card Θ) (Fintype.card Ξ)
        (ε * posteriorMinPosDistortion p d / 7) ^ 2) *
        (Real.log (1 / δ) + (Fintype.card Θ : ℝ) * Real.log 2)) :
    0 < z := by
  have _ : Nonempty Ξ := ⟨hpos.some.2⟩
  have hcard := card_sigma_ge_two_of_mem_Ioo_log hε
  have ht0 := (rdSampleModulusInv_pos_and_lt (Ξ := Ξ) hcard (posteriorMinPosDistortion_pos hpos)
    (posteriorMinPosDistortion_le_one hpos hd1) hε).1
  have hrhs_pos : 0 < (2 / rdSampleModulusInv (Fintype.card Θ) (Fintype.card Ξ)
      (ε * posteriorMinPosDistortion p d / 7) ^ 2) *
      (Real.log (1 / δ) + (Fintype.card Θ : ℝ) * Real.log 2) :=
    mul_pos (by positivity) (add_pos (Real.log_pos ((one_lt_div hδ.1).mpr hδ.2))
      (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by norm_num))))
  exact Nat.cast_pos.mp (hrhs_pos.trans_le hz_ge)

/-- Finite-sample complexity of the plug-in rate-distortion estimator under i.i.d. environment
samples from `p`: if `z ≥ (2 / ϕ⁻¹(ε D(ℙ_E) / 7)^2) * (log(1 / δ) + |Σ| log 2)`, then for every
`D ≥ 0`, `μ.real {ω | ε ≤ |rateDistortion p d D - pluginRateDistortion ... samples d D ω|} ≤ δ`.
-/
theorem corollary_sample_complexity_rdf {Ω Θ Ξ : Type*} [MeasurableSpace Ω]
    [Fintype Θ] [DecidableEq Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    [Fintype Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : PMF Θ}
    {d : Θ → Ξ → ℝ} (hd0 : ∀ e x, 0 ≤ d e x) (hd1 : ∀ e x, d e x ≤ 1)
    (hzero : ∀ e, ∃ x, d e x = 0) (hpos : (posteriorPosDistortionPairs p d).Nonempty)
    {δ ε : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hε : ε ∈ Ioo (0 : ℝ) (Real.log (Fintype.card Θ)))
    {D : ℝ} (hD : 0 ≤ D) {z : ℕ}
    (hz_ge : (z : ℝ) ≥
      (2 / rdSampleModulusInv (Fintype.card Θ) (Fintype.card Ξ)
        (ε * posteriorMinPosDistortion p d / 7) ^ 2) *
        (Real.log (1 / δ) + (Fintype.card Θ : ℝ) * Real.log 2))
    (samples : Fin z → Ω → Θ) (hsamples : ∀ k, AEMeasurable (samples k) μ)
    (hindep : iIndepFun samples μ)
    (hlaw : ∀ k e, μ.real {ω | samples k ω = e} = (p e).toReal) :
    μ.real {ω | ε ≤ |rateDistortion p d D -
      pluginRateDistortion (nat_pos_of_rdSampleBound hδ hε hpos hd1 hz_ge) samples d D ω|} ≤
      δ := by
  have _ : Nonempty Ξ := ⟨hpos.some.2⟩
  have hz : 0 < z := nat_pos_of_rdSampleBound hδ hε hpos hd1 hz_ge
  have hcard := card_sigma_ge_two_of_mem_Ioo_log hε
  have hDp0 := posteriorMinPosDistortion_pos hpos
  have hDp1 := posteriorMinPosDistortion_le_one hpos hd1
  let D_P : ℝ := posteriorMinPosDistortion p d
  let t₀ : ℝ := rdSampleModulusInv (Fintype.card Θ) (Fintype.card Ξ) (ε * D_P / 7)
  obtain ⟨ht₀_pos, ht₀_lt⟩ := rdSampleModulusInv_pos_and_lt (Ξ := Ξ) hcard hDp0 hDp1 hε
  have hM_ge2 : (2 : ℝ) ≤ (Fintype.card Θ * Fintype.card Ξ : ℝ) := by
    nlinarith [show (2 : ℝ) ≤ Fintype.card Θ by exact_mod_cast hcard,
      show (1 : ℝ) ≤ Fintype.card Ξ from Nat.one_le_cast.mpr Fintype.card_pos]
  have ht₀_half : t₀ ≤ 1 / 2 := ht₀_lt.le.trans (by linarith)
  obtain ⟨hy0, hy_lt, hy_le⟩ := mul_div_seven_lt_entropyModulus (Ξ := Ξ) hcard hDp0 hDp1 hε
  have hy_bound := hy_lt.le.trans hy_le
  have hphi_t₀ : entropyModulus (Fintype.card Θ * Fintype.card Ξ) t₀ = ε * D_P / 7 := by
    dsimp only [t₀]; rw [rdSampleModulusInv_def]
    exact entropyModulus_entropyModulusInv hM_ge2 hy0.le hy_bound
  have hDp_ne : D_P ≠ 0 := hDp0.ne'
  have hsub : {ω | ε ≤ |rateDistortion p d D - pluginRateDistortion hz samples d D ω|} ⊆
      {ω | t₀ ≤ empiricalL1Dist samples (fun e ↦ (p e).toReal) ω} := fun ω hω ↦ by
    change ε ≤ |rateDistortion p d D - pluginRateDistortion hz samples d D ω| at hω
    change t₀ ≤ empiricalL1Dist samples (fun e ↦ (p e).toReal) ω
    by_contra hlt_emp
    have hlt_t₀ := lt_of_not_ge hlt_emp
    have hbound := lemma_unicon_rdf_plugin hd0 hd1 hzero hpos hz samples ω
      (hlt_t₀.trans ht₀_lt).le hD
    have hmod_lt : entropyModulus (Fintype.card Θ * Fintype.card Ξ)
        (empiricalL1Dist samples (fun e ↦ (p e).toReal) ω) <
        entropyModulus (Fintype.card Θ * Fintype.card Ξ) t₀ :=
      (strictMonoOn_entropyModulus_Icc_half hM_ge2)
        ⟨empiricalL1Dist_nonneg _ _ _, hlt_t₀.le.trans ht₀_half⟩ ⟨ht₀_pos.le, ht₀_half⟩ hlt_t₀
    rw [hphi_t₀, entropyModulus_def] at hmod_lt
    have hmul_lt := mul_lt_mul_of_pos_left hmod_lt (by positivity : 0 < 7 / D_P)
    have hrhs_eq : (7 / D_P) * (ε * D_P / 7) = ε := by field_simp [hDp_ne]
    rw [mul_assoc (7 / D_P)] at hbound; linarith
  have hexp_le : -(z : ℝ) * t₀ ^ 2 / 2 + (Fintype.card Θ : ℝ) * Real.log 2 ≤ Real.log δ := by
    have ht₀_ne : t₀ ≠ 0 := ht₀_pos.ne'
    have hmul := mul_le_mul_of_nonneg_left hz_ge (by positivity : (0 : ℝ) ≤ t₀ ^ 2 / 2)
    have hcalc : (t₀ ^ 2 / 2) *
        ((2 / t₀ ^ 2) * (Real.log (1 / δ) + (Fintype.card Θ : ℝ) * Real.log 2)) =
        Real.log (1 / δ) + (Fintype.card Θ : ℝ) * Real.log 2 := by field_simp [ht₀_ne]
    rw [hcalc, one_div, Real.log_inv] at hmul; linarith
  exact (measureReal_mono hsub).trans <|
    (weissman_l1_tail_le hz hsamples hindep hlaw ht₀_pos.le).trans <|
      (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log hδ.1)

/-- Multi-armed bandit specialization of `corollary_sample_complexity_rdf` for
`M.targetActionDistortion` under rewards bounded in `[0, 1]`. -/
theorem corollary_sample_complexity_rdf_bandit {Ω Θ A O : Type*} [MeasurableSpace Ω]
    [Fintype Θ] [DecidableEq Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    [Fintype A] [Nonempty A] [Fintype O] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : BanditRewardModel Θ A O) (hrew : ∀ a o, M.obsReward a o ∈ Icc (0 : ℝ) 1)
    {p : PMF Θ} (hpos : (posteriorPosDistortionPairs p M.targetActionDistortion).Nonempty)
    {δ ε : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hε : ε ∈ Ioo (0 : ℝ) (Real.log (Fintype.card Θ)))
    {D : ℝ} (hD : 0 ≤ D) {z : ℕ}
    (hz_ge : (z : ℝ) ≥
      (2 / rdSampleModulusInv (Fintype.card Θ) (Fintype.card A)
        (ε * posteriorMinPosDistortion p M.targetActionDistortion / 7) ^ 2) *
        (Real.log (1 / δ) + (Fintype.card Θ : ℝ) * Real.log 2))
    (samples : Fin z → Ω → Θ) (hsamples : ∀ k, AEMeasurable (samples k) μ)
    (hindep : iIndepFun samples μ)
    (hlaw : ∀ k e, μ.real {ω | samples k ω = e} = (p e).toReal) :
    μ.real {ω | ε ≤ |rateDistortion p M.targetActionDistortion D -
      pluginRateDistortion (nat_pos_of_rdSampleBound hδ hε hpos
        (M.targetActionDistortion_le_one hrew) hz_ge)
        samples M.targetActionDistortion D ω|} ≤ δ :=
  corollary_sample_complexity_rdf M.targetActionDistortion_nonneg
    (M.targetActionDistortion_le_one hrew) M.exists_targetActionDistortion_eq_zero hpos hδ hε
    hD hz_ge samples hsamples hindep hlaw

end Papers.arxiv_2110_13973

end
end
