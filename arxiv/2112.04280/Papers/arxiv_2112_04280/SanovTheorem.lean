module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rangel Baldasso, Roberto I. Oliveira, Alan
   Pereira, Guilherme Reis, "A proof of Sanov's Theorem via discretizations", arXiv:2112.04280v2,
   https://arxiv.org/abs/2112.04280v1, DOI: https://doi.org/10.1007/s10959-022-01174-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04280.Discretization
public import Papers.arxiv_2112_04280.Preliminaries

import PaperLib.Probability.LargeDeviations.SanovPolish
import PaperLib.Probability.LargeDeviations.SubsequenceCompactness
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2112_04280.MartingaleConvergence
import Papers.arxiv_2112_04280.SupInfApprox
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Proof of Sanov's Theorem via Discretizations (`arXiv:2112.04280`)

Lean 4 formalization of Section 4 (`\label{prop:boundLkLnk}`, `\eqref{eq:defI}`,
`\label{prop:HgeqI}`, repaired `\eqref{eq:bound_I}`, `\label{prop:HleqI}`) and Theorem 1.1
(`\label{theoem:sanov}`) of Rangel Baldasso, Roberto I. Oliveira, Alan Pereira, and Guilherme Reis,
*A proof of Sanov's Theorem via discretizations* (`Sanov.tex`,
`arXiv:2112.04280`):

1. **Exponential equivalence (`\label{prop:boundLkLnk}`, lines 257–284)**: deterministic pointwise
   bounded-Lipschitz comparison `boundedLipDist_empiricalMeasure_discEmpirical_le` between
   `empiricalMeasure` ($L_n$) and `D.discEmpirical m` ($L_n^m$), and the superexponential tail
   bound `measure_boundedLipDist_empiricalMeasure_discEmpirical_gt_le` via Chernoff MGF at tilt
   $\theta = (m + 1)^2 + 1$ on `Measure.pi`.
2. **Subsequential rate identification (lines 288–381)**: weak-ball `liminf`/`limsup`
   identification (`tendsto_liminf_limsup_boundedLipBall_hasLDP`, `\eqref{eq:defI}`), the upper
   bound `subseqRate_le_sanovRate` (`\label{prop:HgeqI}`), the repaired ball-infimum estimate
   `eq_bound_I_of_eight_le` (`\eqref{eq:bound_I}` for `8 ≤ m`), and the lower bound
   `sanovRate_le_subseqRate` (`\label{prop:HleqI}`).
3. **Sanov's theorem on Polish Borel spaces (`\label{theoem:sanov}`, lines 68–70 and 286–294)**:
   assembling exponential tightness (`isExponentiallyTight_empiricalMeasure_polish`),
   subsequence compactness (`hasLDP_of_forall_subseq_hasLDP`,
   `isGoodRateFunction_of_forall_subseq_hasLDP`), and uniqueness of subsequential rate functions to
   prove `sanov_theorem_hasLDP`, `sanov_theorem_satisfiesLDP`, and `sanov_theorem_relEntropyVar`.
4. **Gaussian non-vacuity witness**: `sanov_theorem_gaussianReal_witness` instantiates Sanov's
   theorem on `(ℕ → ℝ, Measure.infinitePi fun _ ↦ gaussianReal 0 1)` with concrete evaluations
   `sanovRate μ₀ μ₁ = ENNReal.ofReal (1 / 2)` and `sanovRate μ₀ δ₀ = ⊤`.

## Main declarations

- `Papers.arxiv_2112_04280.boundedLipDist_empiricalMeasure_discEmpirical_le`
- `Papers.arxiv_2112_04280.measure_boundedLipDist_empiricalMeasure_discEmpirical_gt_le`
- `Papers.arxiv_2112_04280.tendsto_liminf_limsup_boundedLipBall_hasLDP`
- `Papers.arxiv_2112_04280.subseqRate_le_sanovRate`
- `Papers.arxiv_2112_04280.eq_bound_I_of_eight_le`
- `Papers.arxiv_2112_04280.sanovRate_le_subseqRate`
- `Papers.arxiv_2112_04280.sanov_theorem_hasLDP`
- `Papers.arxiv_2112_04280.sanov_theorem_satisfiesLDP`
- `Papers.arxiv_2112_04280.sanov_theorem_relEntropyVar`
- `Papers.arxiv_2112_04280.sanov_theorem_gaussianReal_witness`

## Source correspondence

- `Sanov.tex`:
  - Lemma 4.4 (lines 257–284):
    `Papers.arxiv_2112_04280.boundedLipDist_empiricalMeasure_discEmpirical_le`,
    `Papers.arxiv_2112_04280.measure_boundedLipDist_empiricalMeasure_discEmpirical_gt_le`.
  - Eq. (4.8) (lines 288–291):
    `Papers.arxiv_2112_04280.tendsto_liminf_limsup_boundedLipBall_hasLDP`.
  - Proposition 4.5 (lines 296–346):
    `Papers.arxiv_2112_04280.subseqRate_le_sanovRate`.
  - Repaired Eq. (4.16) (lines 363–366):
    `Papers.arxiv_2112_04280.eq_bound_I_of_eight_le`.
  - Proposition 4.6 (lines 349–381):
    `Papers.arxiv_2112_04280.sanovRate_le_subseqRate`.
  - Theorem 1.1 (lines 68–70 and 286–294):
    `Papers.arxiv_2112_04280.sanov_theorem_hasLDP`,
    `Papers.arxiv_2112_04280.sanov_theorem_satisfiesLDP`,
    `Papers.arxiv_2112_04280.sanov_theorem_relEntropyVar`.

## Formalization Notes

- `Sanov.tex` line 364 (Eq. (4.16)) holds only for paper scale `m ≥ 9` (`8 ≤ m` in
  0-based indexing, whereas paper scale `m = 2` fails as shown in `Errata.lean`), and line 376
  relies on the repaired asymptotic form of Lemma 4.3
  (`tendsto_iInf_boundedLipClosedBall_sanovRate_discMeasure`).
- `Sanov.tex` uses 1-based indexing `m, n ∈ ℕ \ {0}`; this formalization uses Lean's 0-based `ℕ`
  with sample count `n + 1` and discretization scale `1 / (m + 1 : ℝ)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2112_04280

open Filter Function InformationTheory MeasureTheory Metric ProbabilityTheory Set Topology
  TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Shared Probability and Continuity Helpers -/

section Helpers

private lemma isProbabilityMeasure_of_hasLaw {M Ω : Type*} [MeasurableSpace M] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : ProbabilityMeasure M} {X : Ω → M} (hX : HasLaw X (μ : Measure M) P) :
    IsProbabilityMeasure P :=
  ⟨by
    rw [← Set.preimage_univ (f := X),
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ,
      hX.map_eq, measure_univ]⟩

private lemma aemeasurable_empiricalMeasure {M Ω : Type*} [MeasurableSpace M] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : ProbabilityMeasure M} {X : ℕ → Ω → M}
    (hX : ∀ k, HasLaw (X k) (μ : Measure M) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) P := by
  let X' : ℕ → Ω → M := fun k ↦ (hX k).aemeasurable.mk (X k)
  have hX'_meas : Measurable fun ω ↦ empiricalMeasure (fun k ↦ X' k ω) n :=
    measurable_empiricalMeasure_of_measurable (fun k ↦ (hX k).aemeasurable.measurable_mk) n
  have h_ae : (fun ω ↦ empiricalMeasure (fun k ↦ X' k ω) n) =ᵐ[P]
      fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n := by
    have hall : ∀ᵐ ω ∂P, ∀ k, X' k ω = X k ω :=
      ae_all_iff.mpr fun k ↦ (hX k).aemeasurable.ae_eq_mk.symm
    filter_upwards [hall] with ω hω
    exact ProbabilityMeasure.toMeasure_injective (by simp [hω])
  exact hX'_meas.aemeasurable.congr h_ae

private lemma aemeasurable_discEmpirical {M Ω : Type*} [MetricSpace M] [MeasurableSpace M]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ)
    {X : ℕ → Ω → M} (hX : ∀ k, HasLaw (X k) (μ : Measure M) P) (m n : ℕ) :
    AEMeasurable (fun ω ↦ D.discEmpirical m X n ω) P := by
  have hX_proj : ∀ k,
      HasLaw (fun ω ↦ D.proj m (X k ω)) (D.discMeasure m μ : Measure M) P := fun k ↦
    { aemeasurable := (D.measurable_proj m).comp_aemeasurable (hX k).aemeasurable
      map_eq := by
        rw [show (fun ω ↦ D.proj m (X k ω)) = D.proj m ∘ X k from rfl,
          ← AEMeasurable.map_map_of_aemeasurable (D.measurable_proj m).aemeasurable
            (hX k).aemeasurable,
          (hX k).map_eq, D.toMeasure_discMeasure] }
  simpa only [D.discEmpirical_def] using aemeasurable_empiricalMeasure hX_proj n

private lemma map_empiricalMeasure_eq_map_pi {M Ω : Type*} [MeasurableSpace M]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → M} {μ : ProbabilityMeasure M}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure M) P) (n : ℕ) :
    P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) =
      (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure M)).map empiricalMeasureOfFintype := by
  have h_eq : (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) =
      empiricalMeasureOfFintype ∘ fun ω (i : Fin (n + 1)) ↦ X i ω := funext fun ω ↦
    ProbabilityMeasure.toMeasure_injective <| by
      rw [empiricalMeasure_toMeasure, Function.comp_apply, empiricalMeasureOfFintype_toMeasure,
        Fintype.card_fin]
      exact (Fin.sum_univ_eq_sum_range
        (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X i ω)) (n + 1)).symm
  have hpi := (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hX i
  rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable
    measurable_empiricalMeasureOfFintype.aemeasurable hpi.aemeasurable, hpi.map_eq]

private lemma tendsto_subseq_inv_speed {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun k : ℕ ↦ ((φ k + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  have h_inv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine (h_inv.comp hφ.tendsto_atTop).congr fun k ↦ ?_
  simp only [Function.comp_apply, one_div, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one]

private lemma speed_mul_ofReal_exp_neg_le (m n : ℕ) :
    (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (Real.exp (-((m + 1 : ℝ) * (n + 1 : ℝ))))) ≤
      -(((m + 1 : ℕ) : ℝ≥0∞) : EReal) := by
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [show ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) = ((n + 1 : ℝ))⁻¹ by push_cast; rfl,
    ← EReal.coe_mul,
    show -(((m + 1 : ℕ) : ℝ≥0∞) : EReal) = (((-(m + 1 : ℝ) : ℝ) : EReal)) by
      rw [← EReal.coe_ennreal_toReal (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast,
        Nat.cast_add, Nat.cast_one, ← EReal.coe_neg],
    EReal.coe_le_coe_iff]
  exact le_of_eq (by field_simp)

private lemma three_div_le_inv_sqrt_of_eight_le {m : ℕ} (hm : 8 ≤ m) :
    3 / (m + 1 : ℝ) ≤ 1 / Real.sqrt (m + 1 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hs_pos : 0 < Real.sqrt (m + 1 : ℝ) := Real.sqrt_pos.mpr hm_pos
  rw [div_le_div_iff₀ hm_pos hs_pos, one_mul]
  have h9 : (9 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : 9 ≤ m + 1)
  have hsq : (3 * Real.sqrt (m + 1 : ℝ)) ^ 2 ≤ (m + 1 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hm_pos.le]
    nlinarith
  exact le_of_pow_le_pow_left₀ (by positivity) hm_pos.le hsq

private lemma tendsto_neg_coe_ennreal_nat_succ_atTop_bot :
    Tendsto (fun m : ℕ ↦ -(((m + 1 : ℕ) : ℝ≥0∞) : EReal)) atTop (𝓝 (⊥ : EReal)) := by
  have h1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) : EReal)) atTop (𝓝 (⊤ : EReal)) :=
    EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : (fun m : ℕ ↦ -(((m + 1 : ℕ) : ℝ≥0∞) : EReal)) =
      fun m : ℕ ↦ -((m + 1 : ℝ) : EReal) := funext fun m ↦ by
    rw [← EReal.coe_ennreal_toReal (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast,
      Nat.cast_add, Nat.cast_one]
  rw [h2, ← EReal.neg_top]
  exact continuous_neg.continuousAt.tendsto.comp h1

private lemma isGoodRateFunction_sanovRate_discMeasure {M : Type*} [MetricSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ)
    (m : ℕ) :
    IsGoodRateFunction (sanovRate (D.discMeasure m μ)) := by
  let μFin : ProbabilityMeasure (Fin (D.ellSucc m + 1)) := μ.map (D.cellIndex m)
  have hgood : IsGoodRateFunction (sanovRate μFin) := isGoodRateFunction_sanovRate μFin
  let f : ProbabilityMeasure (Fin (D.ellSucc m + 1)) → ProbabilityMeasure M :=
    fun σ ↦ σ.map (D.tag m)
  have htag_emb : MeasurableEmbedding (D.tag m) :=
    ⟨D.tag_injective m, measurable_of_countable (D.tag m),
      fun {s} _ ↦ (Set.toFinite (D.tag m '' s)).measurableSet⟩
  have hf_inj : Function.Injective f := fun σ₁ σ₂ h ↦ ProbabilityMeasure.toMeasure_injective <| by
    ext s hs
    have h' := congrArg (fun ρ : ProbabilityMeasure M ↦ (ρ : Measure M) (D.tag m '' s)) h
    simpa only [f, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply htag_emb.measurable (htag_emb.measurableSet_image' hs),
      htag_emb.injective.preimage_image s] using h'
  have hEq : sanovRate (D.discMeasure m μ) = Function.extend f (sanovRate μFin) (fun _ ↦ ⊤) := by
    ext ν
    by_cases hν : ν ∈ Set.range f
    · obtain ⟨σ, rfl⟩ := hν
      rw [hf_inj.extend_apply, ← D.discMeasure_map_cellIndex_map_tag m μ]
      rw [sanovRate_def, sanovRate_def, ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map, klDiv_map_eq_klDiv_trim_comap _ _ htag_emb.measurable]
      have hcomap : (inferInstance : MeasurableSpace M).comap (D.tag m) =
          (inferInstance : MeasurableSpace (Fin (D.ellSucc m + 1))) := by
        refine le_antisymm htag_emb.measurable.comap_le fun s hs ↦
          ⟨D.tag m '' s, htag_emb.measurableSet_image' hs, htag_emb.injective.preimage_image s⟩
      have heq : ∀ {m₁ m₂ : MeasurableSpace (Fin (D.ellSucc m + 1))} (h : m₁ = m₂)
          (hm₁ : m₁ ≤ (inferInstance : MeasurableSpace (Fin (D.ellSucc m + 1))))
          (hm₂ : m₂ ≤ (inferInstance : MeasurableSpace (Fin (D.ellSucc m + 1))))
          (a b : Measure (Fin (D.ellSucc m + 1))),
          klDiv (a.trim hm₁) (b.trim hm₁) = klDiv (a.trim hm₂) (b.trim hm₂) :=
        fun h _ _ _ _ ↦ by subst h; rfl
      rw [heq hcomap htag_emb.measurable.comap_le le_rfl _ _, trim_eq_self, trim_eq_self]
    · rw [Function.extend_apply' _ _ _ (fun ⟨σ, hσ⟩ ↦ hν ⟨σ, hσ⟩)]
      refine sanovRate_of_not_ac fun hac ↦ hν ?_
      have hcompl0 : (ν : Measure M) (Set.range (D.tag m))ᶜ = 0 :=
        hac (D.discMeasure_range_tag_compl m μ)
      have hpre : (ν : Measure M).comap (D.tag m) Set.univ = 1 := by
        rw [Measure.comap_apply (D.tag m) htag_emb.injective
            (fun _ ht ↦ htag_emb.measurableSet_image' ht) (ν : Measure M) MeasurableSet.univ,
          Set.image_univ, ← prob_compl_eq_zero_iff htag_emb.measurableSet_range]
        exact hcompl0
      let σ : ProbabilityMeasure (Fin (D.ellSucc m + 1)) :=
        ⟨(ν : Measure M).comap (D.tag m), ⟨hpre⟩⟩
      refine ⟨σ, ProbabilityMeasure.toMeasure_injective ?_⟩
      ext s hs
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply htag_emb.measurable hs,
        show (σ : Measure (Fin (D.ellSucc m + 1))) (D.tag m ⁻¹' s) =
          ((ν : Measure M).comap (D.tag m)) (D.tag m ⁻¹' s) from rfl,
        Measure.comap_apply (D.tag m) htag_emb.injective
          (fun _ ht ↦ htag_emb.measurableSet_image' ht) (ν : Measure M) (htag_emb.measurable hs),
        Set.image_preimage_eq_inter_range]
      refine le_antisymm (measure_mono Set.inter_subset_left) ?_
      calc (ν : Measure M) s
          ≤ (ν : Measure M) (s ∩ Set.range (D.tag m) ∪ (Set.range (D.tag m))ᶜ) :=
            measure_mono fun x hx ↦ by
              by_cases hx' : x ∈ Set.range (D.tag m) <;> simp [hx, hx']
        _ ≤ (ν : Measure M) (s ∩ Set.range (D.tag m)) +
            (ν : Measure M) (Set.range (D.tag m))ᶜ := measure_union_le _ _
        _ = (ν : Measure M) (s ∩ Set.range (D.tag m)) := by rw [hcompl0, add_zero]
  rw [hEq]
  exact isGoodRateFunction_extend_of_injective hgood
    (ProbabilityMeasure.continuous_map continuous_of_discreteTopology) hf_inj

private lemma tendsto_iInf_boundedLipClosedBall_add_of_isGoodRateFunction {M : Type*}
    [PseudoMetricSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    {J : ProbabilityMeasure M → ℝ≥0∞} (hJ : IsGoodRateFunction J)
    (υ : ProbabilityMeasure M) (r : ℝ) :
    Tendsto (fun ε : ℝ ↦ ⨅ σ ∈ boundedLipClosedBall υ (r + ε), J σ) (𝓝[>] 0)
      (𝓝 (⨅ σ ∈ boundedLipClosedBall υ r, J σ)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨a', haa', ha'_lt⟩ := exists_between ha
    lift a' to ℝ≥0 using ha'_lt.ne_top
    let K : Set (ProbabilityMeasure M) := {σ : ProbabilityMeasure M | J σ ≤ (a' : ℝ≥0∞)}
    have hK_comp : IsCompact K := hJ.isCompact_sublevel a' ENNReal.coe_ne_top
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · filter_upwards [self_mem_nhdsWithin] with ε _
      refine lt_of_lt_of_le haa' (le_iInf fun σ ↦ le_iInf fun _ ↦ ?_)
      by_contra hlt
      have hmem : σ ∈ K := (not_le.mp hlt).le
      rw [hKe] at hmem
      exact hmem
    · have hcont : ContinuousOn
          (fun σ : ProbabilityMeasure M ↦ boundedLipDist (σ : Measure M) (υ : Measure M)) K :=
        (continuous_boundedLipDist_left υ).continuousOn
      obtain ⟨σ₀, hσ₀_mem, hσ₀_min⟩ := hK_comp.exists_isMinOn hKne hcont
      have hr_lt : r < boundedLipDist (σ₀ : Measure M) (υ : Measure M) := by
        by_contra hle
        have hball : σ₀ ∈ boundedLipClosedBall υ r :=
          mem_boundedLipClosedBall_iff.mpr (not_lt.mp hle)
        exact not_le_of_gt ha'_lt ((iInf₂_le σ₀ hball).trans hσ₀_mem)
      let ε₀ : ℝ := boundedLipDist (σ₀ : Measure M) (υ : Measure M) - r
      have hε₀ : 0 < ε₀ := sub_pos.mpr hr_lt
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      refine lt_of_lt_of_le haa' (le_iInf fun σ ↦ le_iInf fun hσ ↦ ?_)
      by_contra hlt
      have hσ_mem : σ ∈ K := (not_le.mp hlt).le
      have h1 : boundedLipDist (σ₀ : Measure M) (υ : Measure M) ≤
          boundedLipDist (σ : Measure M) (υ : Measure M) := hσ₀_min hσ_mem
      have h2 : boundedLipDist (σ : Measure M) (υ : Measure M) ≤ r + ε :=
        mem_boundedLipClosedBall_iff.mp hσ
      linarith [hε.2]
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine lt_of_le_of_lt ?_ hb
    exact iInf₂_mono' fun σ hσ ↦ ⟨σ, boundedLipClosedBall_subset_boundedLipClosedBall
      (by linarith [Set.mem_Ioi.mp hε] : r ≤ r + ε) hσ, le_rfl⟩

end Helpers

/-! ### 2. Exponential Equivalence (`\label{prop:boundLkLnk}`) -/

section ExponentialEquivalence

/-- **Pointwise bounded-Lipschitz discretization bound:** for any tagged partition sequence `D` and
observations `X`, the bounded-Lipschitz distance between the empirical measure
`empiricalMeasure (fun k ↦ X k ω) n` and its discretized empirical measure `D.discEmpirical m X n ω`
is bounded by
`1 / (m + 1) + (2 / (n + 1)) * ∑ i : Fin (n + 1), (D.compactSet m)ᶜ.indicator 1 (X i.1 ω)`. -/
theorem boundedLipDist_empiricalMeasure_discEmpirical_le {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) {Ω : Type*} (X : ℕ → Ω → M) (m n : ℕ) (ω : Ω) :
    boundedLipDist (empiricalMeasure (fun k ↦ X k ω) n : Measure M)
        (D.discEmpirical m X n ω : Measure M) ≤
      1 / (m + 1 : ℝ) +
        2 / (n + 1 : ℝ) *
          ∑ i : Fin (n + 1), (D.compactSet m)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (X i.1 ω) := by
  refine boundedLipDist_le_of_forall fun f hf ↦ ?_
  have hf_cont : Continuous f := Metric.continuous_of_mem_lipschitzSet hf.2
  have hf_bdd : ∀ x, |f x| ≤ 1 := (Metric.mem_lipschitzUnitSet_iff.mp hf).1
  have hf_lip : ∀ x y, |f x - f y| ≤ dist x y := (Metric.mem_lipschitzUnitSet_iff.mp hf).2
  rw [D.discEmpirical_def, integral_empiricalMeasure hf_cont.stronglyMeasurable,
    integral_empiricalMeasure hf_cont.stronglyMeasurable]
  simp only [Nat.cast_add, Nat.cast_one, smul_eq_mul,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ f (X i ω)) (n + 1),
    ← Fin.sum_univ_eq_sum_range (fun i ↦ f (D.proj m (X i ω))) (n + 1),
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))]
  have hterm : ∀ i : Fin (n + 1),
      |f (X i.1 ω) - f (D.proj m (X i.1 ω))| ≤
        1 / (m + 1 : ℝ) + 2 * (D.compactSet m)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (X i.1 ω) := by
    intro i
    by_cases hx : X i.1 ω ∈ D.compactSet m
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), mul_zero, add_zero]
      exact (hf_lip _ _).trans (D.dist_proj_lt_of_mem_compactSet m hx).le
    · rw [Set.indicator_of_mem hx, mul_one]
      have h2 : |f (X i.1 ω) - f (D.proj m (X i.1 ω))| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hf_bdd (X i.1 ω), hf_bdd (D.proj m (X i.1 ω))])
      exact h2.trans (by linarith [show (0 : ℝ) ≤ 1 / (m + 1 : ℝ) by positivity])
  have hsum : |∑ i : Fin (n + 1), (f (X i.1 ω) - f (D.proj m (X i.1 ω)))| ≤
      ∑ i : Fin (n + 1),
        (1 / (m + 1 : ℝ) + 2 * (D.compactSet m)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (X i.1 ω)) :=
    (Finset.abs_sum_le_sum_abs (fun i : Fin (n + 1) ↦ f (X i.1 ω) - f (D.proj m (X i.1 ω)))
      Finset.univ).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
  have hmul := mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))
  refine hmul.trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    mul_add, Nat.cast_add, Nat.cast_one, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : ((n : ℝ) + 1) ≠ 0), one_mul]
  ring

/-- **Exponential equivalence of empirical and discretized empirical measures:** for i.i.d.
observations `X : ℕ → Ω → M` with common law `μ` on a Polish Borel metric space `M`,
`P {ω | 3 / (m + 1) < boundedLipDist (L_n ω) (L_n^m ω)} ≤ exp (-(m + 1) * (n + 1))`
for all `m, n : ℕ`, proved via a Chernoff MGF bound on `Measure.pi` at tilt `(m + 1) ^ 2 + 1`. -/
theorem measure_boundedLipDist_empiricalMeasure_discEmpirical_gt_le {M : Type*} [MetricSpace M]
    [PolishSpace M] [MeasurableSpace M] [BorelSpace M] {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → M} (hind : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (μ : Measure M) P) (m n : ℕ) :
    P {ω : Ω | 3 / (m + 1 : ℝ) <
        boundedLipDist (empiricalMeasure (fun k ↦ X k ω) n : Measure M)
          (D.discEmpirical m X n ω : Measure M)} ≤
      ENNReal.ofReal (Real.exp (-((m + 1 : ℝ) * (n + 1 : ℝ)))) := by
  classical
  let s : Set M := (D.compactSet m)ᶜ
  have hs : MeasurableSet s := (D.isCompact_compactSet m).isClosed.isOpen_compl.measurableSet
  let Y : Ω → (Fin (n + 1) → M) := fun ω i ↦ X i.1 ω
  have hpi : HasLaw Y (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure M)) P :=
    (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hX i
  let A : Set (Fin (n + 1) → M) :=
    {x : Fin (n + 1) → M |
      (n + 1 : ℝ) / (m + 1 : ℝ) < ∑ i : Fin (n + 1), s.indicator (fun _ ↦ (1 : ℝ)) (x i)}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_const.indicator hs).comp (measurable_pi_apply i))
  have hsub_ω :
      {ω : Ω | 3 / (m + 1 : ℝ) <
          boundedLipDist (empiricalMeasure (fun k ↦ X k ω) n : Measure M)
            (D.discEmpirical m X n ω : Measure M)} ⊆ Y ⁻¹' A := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A] at hω ⊢
    have hpt := hω.trans_le (boundedLipDist_empiricalMeasure_discEmpirical_le D X m n ω)
    change 3 / (m + 1 : ℝ) <
      1 / (m + 1 : ℝ) +
        2 / (n + 1 : ℝ) * ∑ i : Fin (n + 1), s.indicator (fun _ ↦ (1 : ℝ)) (X i.1 ω) at hpt
    have h2 : 2 / (m + 1 : ℝ) <
        2 / (n + 1 : ℝ) * ∑ i : Fin (n + 1), s.indicator (fun _ ↦ (1 : ℝ)) (X i.1 ω) := by
      have hsub_eq : 3 / (m + 1 : ℝ) - 1 / (m + 1 : ℝ) = 2 / (m + 1 : ℝ) := by ring
      linarith
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hmul := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < (n + 1 : ℝ) / 2)
    refine hmul.trans_eq' ?_ |>.trans_eq ?_
    · field_simp
    · field_simp
      rfl
  have hmeas_le : P {ω : Ω | 3 / (m + 1 : ℝ) <
      boundedLipDist (empiricalMeasure (fun k ↦ X k ω) n : Measure M)
        (D.discEmpirical m X n ω : Measure M)} ≤
      (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure M)) A := by
    calc P {ω : Ω | 3 / (m + 1 : ℝ) <
          boundedLipDist (empiricalMeasure (fun k ↦ X k ω) n : Measure M)
            (D.discEmpirical m X n ω : Measure M)}
        ≤ P (Y ⁻¹' A) := measure_mono hsub_ω
      _ = (P.map Y) A := (Measure.map_apply_of_aemeasurable hpi.aemeasurable hA_meas).symm
      _ = (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure M)) A := by rw [hpi.map_eq]
  let mμ : Measure (Fin (n + 1) → M) := Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure M)
  let θ : ℝ := (m + 1 : ℝ) ^ 2 + 1
  have hθ_nonneg : 0 ≤ θ := by positivity
  let g : M → ℝ≥0∞ := fun y ↦ if y ∈ s then ENNReal.ofReal (Real.exp θ) else 1
  have hgm : Measurable g := measurable_const.ite hs measurable_const
  have hg_int : ∫⁻ y, g y ∂(μ : Measure M) ≤ ENNReal.ofReal (Real.exp (1 / (m + 1 : ℝ))) := by
    have h1 : ∫⁻ y, g y ∂(μ : Measure M) ≤
        ∫⁻ y, (1 + s.indicator (fun _ ↦ ENNReal.ofReal (Real.exp θ)) y) ∂(μ : Measure M) :=
      lintegral_mono fun y ↦ by by_cases hy : y ∈ s <;> simp [g, hy]
    have h2 : ∫⁻ y, (1 + s.indicator (fun _ ↦ ENNReal.ofReal (Real.exp θ)) y) ∂(μ : Measure M) =
        1 + ENNReal.ofReal (Real.exp θ) * (μ : Measure M) s := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul, measure_univ,
        lintegral_indicator hs, setLIntegral_const]
    have hμs : (μ : Measure M) s ≤ ENNReal.ofReal (Real.exp (-θ) / (m + 1 : ℝ)) := by
      simpa only [s, θ] using D.measure_compl_compactSet_le m
    have h3 : 1 + ENNReal.ofReal (Real.exp θ) * (μ : Measure M) s ≤
        ENNReal.ofReal (Real.exp (1 / (m + 1 : ℝ))) := by
      calc 1 + ENNReal.ofReal (Real.exp θ) * (μ : Measure M) s
          ≤ 1 + ENNReal.ofReal (Real.exp θ) * ENNReal.ofReal (Real.exp (-θ) / (m + 1 : ℝ)) := by
            gcongr
        _ = ENNReal.ofReal (1 + 1 / (m + 1 : ℝ)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (by positivity)]
            congr 2
            rw [mul_div_assoc', ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_div]
        _ ≤ ENNReal.ofReal (Real.exp (1 / (m + 1 : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            linarith [Real.add_one_le_exp (1 / (m + 1 : ℝ))]
    exact h1.trans (h2.le.trans h3)
  have hG_int : ∫⁻ x, (∏ i : Fin (n + 1), g (x i)) ∂mμ ≤
      ENNReal.ofReal (Real.exp ((n + 1 : ℝ) / (m + 1 : ℝ))) := by
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin (n + 1) ↦ (μ : Measure M)) fun _ ↦ hgm]
    refine (Finset.prod_le_prod fun _ _ ↦ hg_int).trans_eq ?_
    rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ * ((n + 1 : ℝ) / (m + 1 : ℝ))))
  have hsub_A : A ⊆ {x : Fin (n + 1) → M | c ≤ ∏ i : Fin (n + 1), g (x i)} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, A] at hx ⊢
    set cnt : ℕ := (Finset.univ.filter fun i : Fin (n + 1) ↦ x i ∈ s).card
    have hsum_cnt : ∑ i : Fin (n + 1), s.indicator (fun _ ↦ (1 : ℝ)) (x i) = (cnt : ℝ) := by
      dsimp only [cnt]
      rw [Finset.card_filter]
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : x i ∈ s <;> simp [hi]
    have hcnt_gt : (n + 1 : ℝ) / (m + 1 : ℝ) < (cnt : ℝ) := hsum_cnt ▸ hx
    have hprod_eq : (∏ i : Fin (n + 1), g (x i)) = ENNReal.ofReal (Real.exp (θ * (cnt : ℝ))) := by
      have hprod_g : (∏ i : Fin (n + 1), g (x i)) =
          ∏ i : Fin (n + 1), ENNReal.ofReal (Real.exp (if x i ∈ s then θ else 0)) :=
        Finset.prod_congr rfl fun i _ ↦ by by_cases hi : x i ∈ s <;> simp [g, hi]
      rw [hprod_g, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
      congr 2
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
        mul_comm]
    rw [hprod_eq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hcnt_gt.le hθ_nonneg))
  have hmarkov : c * mμ A ≤ ENNReal.ofReal (Real.exp ((n + 1 : ℝ) / (m + 1 : ℝ))) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub_A) bot_le).trans <|
      (mul_meas_ge_le_lintegral₀ (Finset.measurable_prod _ fun i _ ↦
        hgm.comp (measurable_pi_apply i)).aemeasurable c).trans hG_int
  let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(θ * ((n + 1 : ℝ) / (m + 1 : ℝ)))))
  have hdc : d * c = 1 := by
    dsimp only [d, c]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  refine hmeas_le.trans ?_
  calc mμ A
      = d * (c * mμ A) := by rw [← mul_assoc, hdc, one_mul]
    _ ≤ d * ENNReal.ofReal (Real.exp ((n + 1 : ℝ) / (m + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hmarkov bot_le
    _ = ENNReal.ofReal (Real.exp (-((m + 1 : ℝ) * (n + 1 : ℝ)))) := by
        dsimp only [d]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
        dsimp only [θ]
        field_simp
        ring

end ExponentialEquivalence

/-! ### 3. Subsequential Rate Bounds (`\eqref{eq:defI}`, `\label{prop:HgeqI}`, `\label{prop:HleqI}`)
-/

section SubsequentialRateBounds

/-- **Small-ball rate recovery:** for any `HasLDP` family `P` on `ProbabilityMeasure M` with rate
function `I` over a Polish Borel space `M`, both the `liminf` and `limsup` of the scaled
log-probabilities of open bounded-Lipschitz balls `boundedLipBall υ ε` converge to `-(I υ : EReal)`
as `ε → 0⁺`. -/
theorem tendsto_liminf_limsup_boundedLipBall_hasLDP {ι M : Type*} [PseudoMetricSpace M]
    [PolishSpace M] [MeasurableSpace M] [BorelSpace M] {l : Filter ι} [l.NeBot]
    {s : ι → ℝ≥0} {P : ι → Measure (ProbabilityMeasure M)}
    {I : ProbabilityMeasure M → ℝ≥0∞} (hLDP : HasLDP l s P I) (υ : ProbabilityMeasure M) :
    Tendsto (fun ε : ℝ ↦
        liminf (fun i ↦ ((s i : ℝ) : EReal) * ENNReal.log (P i (boundedLipBall υ ε))) l)
      (𝓝[>] 0) (𝓝 (-(I υ : EReal))) ∧
      Tendsto (fun ε : ℝ ↦
          limsup (fun i ↦ ((s i : ℝ) : EReal) * ENNReal.log (P i (boundedLipBall υ ε))) l)
        (𝓝[>] 0) (𝓝 (-(I υ : EReal))) := by
  have hup_tend : Tendsto (fun ε : ℝ ↦
      -((⨅ σ ∈ boundedLipClosedBall υ ε, I σ : ℝ≥0∞) : EReal))
      (𝓝[>] 0) (𝓝 (-(I υ : EReal))) := by
    have hsInf := tendsto_sInf_boundedLipClosedBall_of_lowerSemicontinuous
      hLDP.lowerSemicontinuous υ
    simp_rw [sInf_image] at hsInf
    exact continuous_neg.continuousAt.tendsto.comp (EReal.tendsto_coe_ennreal.mpr hsInf)
  have h_le_liminf : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      -(I υ : EReal) ≤
        liminf (fun i ↦ ((s i : ℝ) : EReal) * ENNReal.log (P i (boundedLipBall υ ε))) l := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hinf_le : (⨅ σ ∈ boundedLipBall υ ε, I σ) ≤ I υ :=
      biInf_le I (mem_boundedLipBall_self hε)
    have h1 : -(I υ : EReal) ≤ -((⨅ σ ∈ boundedLipBall υ ε, I σ : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_le)
    exact h1.trans (hLDP.lower_bound (boundedLipBall υ ε) (isOpen_boundedLipBall υ ε))
  have h_liminf_le_limsup : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      liminf (fun i ↦ ((s i : ℝ) : EReal) * ENNReal.log (P i (boundedLipBall υ ε))) l ≤
        limsup (fun i ↦ ((s i : ℝ) : EReal) * ENNReal.log (P i (boundedLipBall υ ε))) l :=
    Eventually.of_forall fun _ ↦ liminf_le_limsup
  have h_limsup_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      limsup (fun i ↦ ((s i : ℝ) : EReal) * ENNReal.log (P i (boundedLipBall υ ε))) l ≤
        -((⨅ σ ∈ boundedLipClosedBall υ ε, I σ : ℝ≥0∞) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hmono : limsup (fun i ↦ ((s i : ℝ) : EReal) *
          ENNReal.log (P i (boundedLipBall υ ε))) l ≤
        limsup (fun i ↦ ((s i : ℝ) : EReal) *
          ENNReal.log (P i (boundedLipClosedBall υ ε))) l :=
      limsup_le_limsup (Eventually.of_forall fun i ↦
        mul_le_mul_of_nonneg_left
          (ENNReal.log_monotone (measure_mono (boundedLipBall_subset_boundedLipClosedBall υ ε)))
          (EReal.coe_nonneg.mpr (s i).coe_nonneg))
    exact hmono.trans
      (hLDP.upper_bound (boundedLipClosedBall υ ε) (isClosed_boundedLipClosedBall υ ε))
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend h_le_liminf ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend ?_ h_limsup_le⟩
  · filter_upwards [h_liminf_le_limsup, h_limsup_le] with ε h1 h2
    exact h1.trans h2
  · filter_upwards [h_le_liminf, h_liminf_le_limsup] with ε h1 h2
    exact h1.trans h2

/-- **Subsequential rate upper bound:** if a strictly monotone subsequence of empirical measures
satisfies `HasLDP` with rate function `I`, then `I υ ≤ sanovRate μ υ` for all
`υ : ProbabilityMeasure M`. -/
theorem subseqRate_le_sanovRate {M : Type*} [MetricSpace M] [PolishSpace M] [MeasurableSpace M]
    [BorelSpace M] {μ : ProbabilityMeasure M} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → M} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure M) P)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {I : ProbabilityMeasure M → ℝ≥0∞}
    (hLDP : HasLDP atTop (fun k ↦ ((φ k + 1 : ℝ≥0))⁻¹)
      (fun k ↦ P.map (fun ω ↦ empiricalMeasure (fun j ↦ X j ω) (φ k))) I) :
    ∀ υ : ProbabilityMeasure M, I υ ≤ sanovRate μ υ := by
  intro υ
  by_cases hfin : sanovRate μ υ = ⊤
  · rw [hfin]
    exact le_top
  obtain ⟨D⟩ := exists_taggedPartitionSeq μ
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw (hX 0)
  have hsup_fin : (⨆ m : ℕ, sanovRate (D.discMeasure m μ) (D.discMeasure m υ)) ≠ ⊤ := by
    rwa [iSup_sanovRate_discMeasure_eq D υ]
  obtain ⟨c, hc_nonneg, hc_bound⟩ := exists_boundedLipDist_discMeasure_le_div D υ hsup_fin
  let s : ℕ → ℝ≥0 := fun k ↦ ((φ k + 1 : ℝ≥0))⁻¹
  have hs_tend : Tendsto s atTop (𝓝 0) := tendsto_subseq_inv_speed hφ
  have h_m : ∀ m : ℕ,
      -(sanovRate μ υ : EReal) ≤
        max
          (-((⨅ σ ∈ boundedLipClosedBall υ ((4 + c) / (m + 1 : ℝ)), I σ : ℝ≥0∞) : EReal))
          (-(((m + 1 : ℕ) : ℝ≥0∞) : EReal)) := by
    intro m
    let ε : ℝ := 1 / (m + 1 : ℝ)
    have hε : 0 < ε := by positivity
    let υm : ProbabilityMeasure M := D.discMeasure m υ
    have hLDP_disc : HasLDP atTop s
        (fun k ↦ P.map (fun ω ↦ D.discEmpirical m X (φ k) ω)) (sanovRate (D.discMeasure m μ)) :=
      (hasLDP_discEmpirical D hind hX m).comp_strictMono hφ
    have hlow_disc : -(sanovRate μ υ : EReal) ≤
        liminf (fun k ↦ ((s k : ℝ) : EReal) *
          ENNReal.log ((P.map (fun ω ↦ D.discEmpirical m X (φ k) ω))
            (boundedLipBall υm ε))) atTop := by
      have h1 : sanovRate (D.discMeasure m μ) υm ≤ sanovRate μ υ :=
        sanovRate_discMeasure_le D υ m
      have h2 : (⨅ σ ∈ boundedLipBall υm ε, sanovRate (D.discMeasure m μ) σ) ≤
          sanovRate (D.discMeasure m μ) υm :=
        biInf_le (sanovRate (D.discMeasure m μ)) (mem_boundedLipBall_self hε)
      have h3 : -(sanovRate μ υ : EReal) ≤
          -((⨅ σ ∈ boundedLipBall υm ε, sanovRate (D.discMeasure m μ) σ : ℝ≥0∞) : EReal) :=
        EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (h2.trans h1))
      exact h3.trans (hLDP_disc.lower_bound (boundedLipBall υm ε) (isOpen_boundedLipBall υm ε))
    have h_event_le : ∀ k : ℕ,
        (P.map (fun ω ↦ D.discEmpirical m X (φ k) ω)) (boundedLipBall υm ε) ≤
          (P.map (fun ω ↦ empiricalMeasure (fun j ↦ X j ω) (φ k)))
            (boundedLipClosedBall υ ((4 + c) / (m + 1 : ℝ))) +
            P {ω : Ω | 3 / (m + 1 : ℝ) <
              boundedLipDist (empiricalMeasure (fun j ↦ X j ω) (φ k) : Measure M)
                (D.discEmpirical m X (φ k) ω : Measure M)} := by
      intro k
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_discEmpirical D hX m (φ k))
            (isOpen_boundedLipBall υm ε).measurableSet,
        Measure.map_apply_of_aemeasurable (aemeasurable_empiricalMeasure hX (φ k))
            (isClosed_boundedLipClosedBall υ ((4 + c) / (m + 1 : ℝ))).measurableSet]
      refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
      by_cases hgt : 3 / (m + 1 : ℝ) <
          boundedLipDist (empiricalMeasure (fun j ↦ X j ω) (φ k) : Measure M)
            (D.discEmpirical m X (φ k) ω : Measure M)
      · exact Or.inr hgt
      · refine Or.inl ?_
        simp only [Set.mem_preimage, mem_boundedLipClosedBall_iff]
        have hle_disc : boundedLipDist (empiricalMeasure (fun j ↦ X j ω) (φ k) : Measure M)
            (D.discEmpirical m X (φ k) ω : Measure M) ≤ 3 / (m + 1 : ℝ) := not_lt.mp hgt
        have hball : boundedLipDist (D.discEmpirical m X (φ k) ω : Measure M) (υm : Measure M) <
            ε := by
          simpa only [Set.mem_preimage, mem_boundedLipBall_iff] using hω
        have htri1 := boundedLipDist_triangle
          (empiricalMeasure (fun j ↦ X j ω) (φ k) : Measure M)
          (D.discEmpirical m X (φ k) ω : Measure M) (υm : Measure M)
        have htri2 := boundedLipDist_triangle
          (empiricalMeasure (fun j ↦ X j ω) (φ k) : Measure M) (υm : Measure M) (υ : Measure M)
        have hυm := hc_bound m
        have hadd : 3 / (m + 1 : ℝ) + ε + c / (m + 1 : ℝ) = (4 + c) / (m + 1 : ℝ) := by
          dsimp only [ε]
          ring
        linarith
    have hup_emp :
        limsup (fun k ↦ ((s k : ℝ) : EReal) *
            ENNReal.log ((P.map (fun ω ↦ empiricalMeasure (fun j ↦ X j ω) (φ k)))
              (boundedLipClosedBall υ ((4 + c) / (m + 1 : ℝ))))) atTop ≤
          -((⨅ σ ∈ boundedLipClosedBall υ ((4 + c) / (m + 1 : ℝ)), I σ : ℝ≥0∞) : EReal) :=
      hLDP.upper_bound _ (isClosed_boundedLipClosedBall υ ((4 + c) / (m + 1 : ℝ)))
    have hup_tail :
        limsup (fun k ↦ ((s k : ℝ) : EReal) *
            ENNReal.log (P {ω : Ω | 3 / (m + 1 : ℝ) <
              boundedLipDist (empiricalMeasure (fun j ↦ X j ω) (φ k) : Measure M)
                (D.discEmpirical m X (φ k) ω : Measure M)})) atTop ≤
          -(((m + 1 : ℕ) : ℝ≥0∞) : EReal) := by
      refine (limsup_le_limsup (Eventually.of_forall fun k ↦ ?_)).trans_eq (limsup_const _)
      refine (mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone
          (measure_boundedLipDist_empiricalMeasure_discEmpirical_gt_le D hind hX m (φ k)))
        (EReal.coe_nonneg.mpr (s k).coe_nonneg)).trans ?_
      exact speed_mul_ofReal_exp_neg_le m (φ k)
    have hlim_rhs :
        limsup (fun k ↦ ((s k : ℝ) : EReal) *
          ENNReal.log ((P.map (fun ω ↦ D.discEmpirical m X (φ k) ω))
            (boundedLipBall υm ε))) atTop ≤
        max
          (-((⨅ σ ∈ boundedLipClosedBall υ ((4 + c) / (m + 1 : ℝ)), I σ : ℝ≥0∞) : EReal))
          (-(((m + 1 : ℕ) : ℝ≥0∞) : EReal)) := by
      refine (limsup_le_limsup (Eventually.of_forall fun k ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (h_event_le k))
          (EReal.coe_nonneg.mpr (s k).coe_nonneg))).trans ?_
      rw [limsup_mul_log_add hs_tend]
      exact max_le_max hup_emp hup_tail
    exact hlow_disc.trans (le_trans liminf_le_limsup hlim_rhs)
  have hr_tend : Tendsto (fun m : ℕ ↦ (4 + c) / (m + 1 : ℝ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m ↦ div_pos (by linarith) (by positivity)⟩
    have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_one_div, mul_zero] using h0.const_mul (4 + c)
  have hI_tend : Tendsto (fun m : ℕ ↦
      -((⨅ σ ∈ boundedLipClosedBall υ ((4 + c) / (m + 1 : ℝ)), I σ : ℝ≥0∞) : EReal))
      atTop (𝓝 (-(I υ : EReal))) := by
    have h1 := (tendsto_sInf_boundedLipClosedBall_of_lowerSemicontinuous
      hLDP.lowerSemicontinuous υ).comp hr_tend
    simp_rw [Function.comp_def, sInf_image] at h1
    exact continuous_neg.continuousAt.tendsto.comp (EReal.tendsto_coe_ennreal.mpr h1)
  have hmax_tend : Tendsto (fun m : ℕ ↦
      max
        (-((⨅ σ ∈ boundedLipClosedBall υ ((4 + c) / (m + 1 : ℝ)), I σ : ℝ≥0∞) : EReal))
        (-(((m + 1 : ℕ) : ℝ≥0∞) : EReal)))
      atTop (𝓝 (-(I υ : EReal))) := by
    simpa only [max_bot_right] using hI_tend.max tendsto_neg_coe_ennreal_nat_succ_atTop_bot
  have hneg : -(sanovRate μ υ : EReal) ≤ -(I υ : EReal) :=
    ge_of_tendsto hmax_tend (Eventually.of_forall h_m)
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (EReal.neg_le_neg_iff.mp hneg)

/-- **Closed-ball lower bound for `8 ≤ m`:** if a strictly monotone subsequence of empirical
measures satisfies `HasLDP` with rate function `I`, then for every `υ : ProbabilityMeasure M` and
every `m ≥ 8`,
`-(I υ : EReal) ≤ max (-(⨅ σ ∈ boundedLipClosedBall υ (1 / √(m + 1)), ...)) (-(m + 1))`. -/
theorem eq_bound_I_of_eight_le {M : Type*} [MetricSpace M] [PolishSpace M] [MeasurableSpace M]
    [BorelSpace M] {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → M} (hind : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (μ : Measure M) P) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {I : ProbabilityMeasure M → ℝ≥0∞}
    (hLDP : HasLDP atTop (fun k ↦ ((φ k + 1 : ℝ≥0))⁻¹)
      (fun k ↦ P.map (fun ω ↦ empiricalMeasure (fun j ↦ X j ω) (φ k))) I)
    (υ : ProbabilityMeasure M) {m : ℕ} (hm : 8 ≤ m) :
    -((I υ : ℝ≥0∞) : EReal) ≤
      max
        (-((⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
          sanovRate (D.discMeasure m μ) σ : ℝ≥0∞) : EReal))
        (-(((m + 1 : ℕ) : ℝ≥0∞) : EReal)) := by
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw (hX 0)
  let s : ℕ → ℝ≥0 := fun k ↦ ((φ k + 1 : ℝ≥0))⁻¹
  have hs_tend : Tendsto s atTop (𝓝 0) := tendsto_subseq_inv_speed hφ
  have hLDP_disc : HasLDP atTop s
      (fun k ↦ P.map (fun ω ↦ D.discEmpirical m X (φ k) ω)) (sanovRate (D.discMeasure m μ)) :=
    (hasLDP_discEmpirical D hind hX m).comp_strictMono hφ
  have h_eps : ∀ ε : ℝ, 0 < ε →
      -((I υ : ℝ≥0∞) : EReal) ≤
        max
          (-((⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ) + ε),
            sanovRate (D.discMeasure m μ) σ : ℝ≥0∞) : EReal))
          (-(((m + 1 : ℕ) : ℝ≥0∞) : EReal)) := by
    intro ε hε
    have hlow : -((I υ : ℝ≥0∞) : EReal) ≤
        liminf (fun k ↦ ((s k : ℝ) : EReal) *
          ENNReal.log ((P.map (fun ω ↦ empiricalMeasure (fun j ↦ X j ω) (φ k)))
            (boundedLipBall υ ε))) atTop := by
      have h1 : (⨅ σ ∈ boundedLipBall υ ε, I σ) ≤ I υ :=
        biInf_le I (mem_boundedLipBall_self hε)
      have h2 : -((I υ : ℝ≥0∞) : EReal) ≤ -((⨅ σ ∈ boundedLipBall υ ε, I σ : ℝ≥0∞) : EReal) :=
        EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h1)
      exact h2.trans (hLDP.lower_bound (boundedLipBall υ ε) (isOpen_boundedLipBall υ ε))
    have h_event_le : ∀ k : ℕ,
        (P.map (fun ω ↦ empiricalMeasure (fun j ↦ X j ω) (φ k))) (boundedLipBall υ ε) ≤
          (P.map (fun ω ↦ D.discEmpirical m X (φ k) ω))
            (boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ) + ε)) +
            P {ω : Ω | 3 / (m + 1 : ℝ) <
              boundedLipDist (empiricalMeasure (fun j ↦ X j ω) (φ k) : Measure M)
                (D.discEmpirical m X (φ k) ω : Measure M)} := by
      intro k
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_empiricalMeasure hX (φ k))
            (isOpen_boundedLipBall υ ε).measurableSet,
        Measure.map_apply_of_aemeasurable (aemeasurable_discEmpirical D hX m (φ k))
            (isClosed_boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ) + ε)).measurableSet]
      refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
      by_cases hgt : 3 / (m + 1 : ℝ) <
          boundedLipDist (empiricalMeasure (fun j ↦ X j ω) (φ k) : Measure M)
            (D.discEmpirical m X (φ k) ω : Measure M)
      · exact Or.inr hgt
      · refine Or.inl ?_
        simp only [Set.mem_preimage, mem_boundedLipClosedBall_iff]
        have hle_disc : boundedLipDist (D.discEmpirical m X (φ k) ω : Measure M)
            (empiricalMeasure (fun j ↦ X j ω) (φ k) : Measure M) ≤
            1 / Real.sqrt (m + 1 : ℝ) := by
          rw [boundedLipDist_comm]
          exact (not_lt.mp hgt).trans (three_div_le_inv_sqrt_of_eight_le hm)
        have hball : boundedLipDist (empiricalMeasure (fun j ↦ X j ω) (φ k) : Measure M)
            (υ : Measure M) < ε := by
          simpa only [Set.mem_preimage, mem_boundedLipBall_iff] using hω
        have htri := boundedLipDist_triangle
          (D.discEmpirical m X (φ k) ω : Measure M)
          (empiricalMeasure (fun j ↦ X j ω) (φ k) : Measure M) (υ : Measure M)
        linarith
    have hup_disc :
        limsup (fun k ↦ ((s k : ℝ) : EReal) *
            ENNReal.log ((P.map (fun ω ↦ D.discEmpirical m X (φ k) ω))
              (boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ) + ε)))) atTop ≤
          -((⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ) + ε),
            sanovRate (D.discMeasure m μ) σ : ℝ≥0∞) : EReal) :=
      hLDP_disc.upper_bound _
        (isClosed_boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ) + ε))
    have hup_tail :
        limsup (fun k ↦ ((s k : ℝ) : EReal) *
            ENNReal.log (P {ω : Ω | 3 / (m + 1 : ℝ) <
              boundedLipDist (empiricalMeasure (fun j ↦ X j ω) (φ k) : Measure M)
                (D.discEmpirical m X (φ k) ω : Measure M)})) atTop ≤
          -(((m + 1 : ℕ) : ℝ≥0∞) : EReal) := by
      refine (limsup_le_limsup (Eventually.of_forall fun k ↦ ?_)).trans_eq (limsup_const _)
      refine (mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone
          (measure_boundedLipDist_empiricalMeasure_discEmpirical_gt_le D hind hX m (φ k)))
        (EReal.coe_nonneg.mpr (s k).coe_nonneg)).trans ?_
      exact speed_mul_ofReal_exp_neg_le m (φ k)
    refine hlow.trans (le_trans liminf_le_limsup ?_)
    refine (limsup_le_limsup (Eventually.of_forall fun k ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (h_event_le k))
        (EReal.coe_nonneg.mpr (s k).coe_nonneg))).trans ?_
    rw [limsup_mul_log_add hs_tend]
    exact max_le_max hup_disc hup_tail
  have h_ball_tend := tendsto_iInf_boundedLipClosedBall_add_of_isGoodRateFunction
    (isGoodRateFunction_sanovRate_discMeasure D m) υ (1 / Real.sqrt (m + 1 : ℝ))
  have h_rhs_tend :
      Tendsto (fun ε : ℝ ↦
          max
            (-((⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ) + ε),
              sanovRate (D.discMeasure m μ) σ : ℝ≥0∞) : EReal))
            (-(((m + 1 : ℕ) : ℝ≥0∞) : EReal)))
        (𝓝[>] 0)
        (𝓝 (max
          (-((⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
            sanovRate (D.discMeasure m μ) σ : ℝ≥0∞) : EReal))
          (-(((m + 1 : ℕ) : ℝ≥0∞) : EReal)))) :=
    (continuous_neg.continuousAt.tendsto.comp
      (EReal.tendsto_coe_ennreal.mpr h_ball_tend)).max tendsto_const_nhds
  exact ge_of_tendsto h_rhs_tend (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ h_eps ε hε)

/-- **Subsequential rate lower bound:** if a strictly monotone subsequence of empirical measures
satisfies `HasLDP` with rate function `I`, then `sanovRate μ υ ≤ I υ` for all
`υ : ProbabilityMeasure M`. -/
theorem sanovRate_le_subseqRate {M : Type*} [MetricSpace M] [PolishSpace M] [MeasurableSpace M]
    [BorelSpace M] {μ : ProbabilityMeasure M} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → M} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure M) P)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {I : ProbabilityMeasure M → ℝ≥0∞}
    (hLDP : HasLDP atTop (fun k ↦ ((φ k + 1 : ℝ≥0))⁻¹)
      (fun k ↦ P.map (fun ω ↦ empiricalMeasure (fun j ↦ X j ω) (φ k))) I) :
    ∀ υ : ProbabilityMeasure M, sanovRate μ υ ≤ I υ := by
  intro υ
  obtain ⟨D⟩ := exists_taggedPartitionSeq μ
  have h_supinf := tendsto_iInf_boundedLipClosedBall_sanovRate_discMeasure D υ
  have h_neg : Tendsto (fun m : ℕ ↦
      -((⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
        sanovRate (D.discMeasure m μ) σ : ℝ≥0∞) : EReal))
      atTop (𝓝 (-(sanovRate μ υ : EReal))) :=
    continuous_neg.continuousAt.tendsto.comp (EReal.tendsto_coe_ennreal.mpr h_supinf)
  have h_max : Tendsto (fun m : ℕ ↦
      max
        (-((⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
          sanovRate (D.discMeasure m μ) σ : ℝ≥0∞) : EReal))
        (-(((m + 1 : ℕ) : ℝ≥0∞) : EReal)))
      atTop (𝓝 (-(sanovRate μ υ : EReal))) := by
    simpa only [max_bot_right] using h_neg.max tendsto_neg_coe_ennreal_nat_succ_atTop_bot
  have hle_neg : -((I υ : ℝ≥0∞) : EReal) ≤ -(sanovRate μ υ : EReal) :=
    ge_of_tendsto h_max
      ((eventually_ge_atTop 8).mono fun m hm ↦ eq_bound_I_of_eight_le D hind hX hφ hLDP υ hm)
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (EReal.neg_le_neg_iff.mp hle_neg)

end SubsequentialRateBounds

/-! ### 4. Sanov's Theorem (`\label{theoem:sanov}`) and Gaussian Witness -/

section SanovTheorem

/-- **Sanov's theorem on Polish Borel spaces (`HasLDP` and goodness):** for any i.i.d. sequence
`X : ℕ → Ω → M` with common law `μ` on a Polish Borel metric space `M`, the empirical measures
`empiricalMeasure (fun k ↦ X k ω) n` satisfy a full large deviation principle on
`ProbabilityMeasure M` at speed `((n + 1 : ℝ≥0))⁻¹` with good rate function `sanovRate μ`. -/
theorem sanov_theorem_hasLDP {M : Type*} [MetricSpace M] [PolishSpace M] [MeasurableSpace M]
    [BorelSpace M] {μ : ProbabilityMeasure M} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → M} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure M) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)) (sanovRate μ) ∧
      IsGoodRateFunction (sanovRate μ) := by
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw (hX 0)
  let ν : ℕ → Measure (ProbabilityMeasure M) :=
    fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)
  have hν_eq : ν = fun n ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure M)).map empiricalMeasureOfFintype :=
    funext fun n ↦ map_empiricalMeasure_eq_map_pi hind hX n
  have hε : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine h0.congr fun n ↦ ?_
    simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ((n + 1 : ℝ≥0))⁻¹ :=
    Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity)
  have hμ_prob : ∀ n, ν n Set.univ ≤ 1 := fun n ↦ by
    rw [hν_eq]
    exact prob_le_one
  have ht : IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) ν := by
    rw [hν_eq]
    exact isExponentiallyTight_empiricalMeasure_polish μ
  have huniq : ∀ (φ : ℕ → ℕ) (I : ProbabilityMeasure M → ℝ≥0∞),
      StrictMono φ →
        HasLDP atTop (fun k ↦ ((φ k + 1 : ℝ≥0))⁻¹) (fun k ↦ ν (φ k)) I →
        I = sanovRate μ := fun φ I hφ hsub ↦ by
    ext υ
    exact le_antisymm
      (subseqRate_le_sanovRate hind hX hφ hsub υ)
      (sanovRate_le_subseqRate hind hX hφ hsub υ)
  exact ⟨hasLDP_of_forall_subseq_hasLDP hε hε_pos hμ_prob ht huniq,
    isGoodRateFunction_of_forall_subseq_hasLDP hε hε_pos hμ_prob ht
      fun φ I hφ _ hsub ↦ huniq φ I hφ hsub⟩

/-- **Sanov's theorem (`SatisfiesLDP` form):** for i.i.d. observations `X : ℕ → Ω → M` with law `μ`
on a Polish Borel metric space `M`, the empirical measures satisfy `SatisfiesLDP` with good rate
function `sanovRate μ`. -/
theorem sanov_theorem_satisfiesLDP {M : Type*} [MetricSpace M] [PolishSpace M] [MeasurableSpace M]
    [BorelSpace M] {μ : ProbabilityMeasure M} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → M} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure M) P) :
    SatisfiesLDP (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)) (sanovRate μ) ∧
      IsGoodRateFunction (sanovRate μ) := by
  obtain ⟨hldp, hgood⟩ := sanov_theorem_hasLDP hind hX
  exact ⟨(hasLDP_iff_satisfiesLDP_of_lowerSemicontinuous hgood.lowerSemicontinuous).mp hldp, hgood⟩

/-- **Sanov's theorem (variational relative-entropy form):** for i.i.d. observations
`X : ℕ → Ω → M` with law `μ` on a Polish Borel metric space `M`, the empirical measures satisfy
both `SatisfiesLDP` and `HasLDP` with good rate function `fun υ ↦ relEntropyVar υ μ`. -/
theorem sanov_theorem_relEntropyVar {M : Type*} [MetricSpace M] [PolishSpace M] [MeasurableSpace M]
    [BorelSpace M] {μ : ProbabilityMeasure M} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → M} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure M) P) :
    SatisfiesLDP (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n))
        (fun υ ↦ relEntropyVar υ μ) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n))
        (fun υ ↦ relEntropyVar υ μ) ∧
      IsGoodRateFunction (fun υ ↦ relEntropyVar υ μ) := by
  have hrate : (fun υ : ProbabilityMeasure M ↦ relEntropyVar υ μ) = sanovRate μ :=
    funext fun υ ↦ relEntropyVar_eq_sanovRate υ μ
  rw [hrate]
  obtain ⟨hldp, hgood⟩ := sanov_theorem_hasLDP hind hX
  exact ⟨(hasLDP_iff_satisfiesLDP_of_lowerSemicontinuous hgood.lowerSemicontinuous).mp hldp,
    hldp, hgood⟩

/-- **Non-vacuity witness on `(ℝ, gaussianReal 0 1)`:** instantiates `sanov_theorem_hasLDP` and
`sanov_theorem_satisfiesLDP` for i.i.d. standard normal coordinate projections on
`(ℕ → ℝ, Measure.infinitePi fun _ ↦ gaussianReal 0 1)`, together with explicit finite and
singular rate evaluations `sanovRate μ₀ μ₁ = ENNReal.ofReal (1 / 2)` and `sanovRate μ₀ δ₀ = ⊤`. -/
theorem sanov_theorem_gaussianReal_witness :
    let μ₀ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
    let μ₁ : ProbabilityMeasure ℝ := (gaussianReal 1 1).toProbabilityMeasure
    let δ₀ : ProbabilityMeasure ℝ := (Measure.dirac (0 : ℝ)).toProbabilityMeasure
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)) (sanovRate μ₀) ∧
      SatisfiesLDP (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n))
        (sanovRate μ₀) ∧
      IsGoodRateFunction (sanovRate μ₀) ∧
      sanovRate μ₀ μ₁ = ENNReal.ofReal (1 / 2) ∧
      sanovRate μ₀ δ₀ = ⊤ := by
  intro μ₀ μ₁ δ₀ P X
  have hind : iIndepFun X P := iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hX : ∀ k, HasLaw (X k) (μ₀ : Measure ℝ) P := fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k).hasLaw
  obtain ⟨hldp, hgood⟩ := sanov_theorem_hasLDP hind hX
  obtain ⟨hsat, _⟩ := sanov_theorem_satisfiesLDP hind hX
  obtain ⟨_, _, hrel_eq, _, _, hrel_val, _⟩ := relEntropyVar_gaussianReal_one_zero
  have hμ₁ : sanovRate μ₀ μ₁ = ENNReal.ofReal (1 / 2) := hrel_eq.symm.trans hrel_val
  have hδ₀ : sanovRate μ₀ δ₀ = ⊤ := by
    rw [← relEntropyVar_eq_sanovRate]
    exact relEntropyVar_dirac_gaussianReal_eq_top
  exact ⟨hldp, hsat, hgood, hμ₁, hδ₀⟩

end SanovTheorem

end Papers.arxiv_2112_04280
