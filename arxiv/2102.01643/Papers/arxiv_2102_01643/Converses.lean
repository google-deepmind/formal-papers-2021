module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiang Zhang, Kai Wan, Hua Sun, Mingyue Ji, and Giuseppe Caire, "A New Design of Cache-aided
Multiuser Private Information Retrieval with Uncoded Prefetching", arXiv:2102.01643 (v2),
https://arxiv.org/abs/2102.01643. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2102_01643.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# First-Principles Information-Theoretic Converses for Cache-Aided MuPIR

First-principles information-theoretic converse bounds for `K = 2` cache-aided multiuser private
information retrieval (`arXiv:2102.01643v2`), proved entirely under standard Lean axioms without
any external axioms or megatheorems:

- Single-user cache-aided PIR converse (`singleUser_converse_bound`, `(1 - M / 2) * (1 + 1 / N) ≤
  R`) holding for arbitrary (coded or uncoded) prefetching.
- Small-memory uncoded-prefetching converse for `Ku ∈ {2, 3}`
  (`uncoded_small_memory_converse_bound`, `2 - (3 / 2) * M ≤ R`).

## Main declarations

- `Papers.arxiv_2102_01643.IsGeneralExactAchievableFor`,
  `Papers.arxiv_2102_01643.IsGeneralAchievableFor`,
  `Papers.arxiv_2102_01643.isGeneralAchievableFor_of_scheme`: achievability without uncoded
  prefetching.
- `Papers.arxiv_2102_01643.baseMeasure`,
  `Papers.arxiv_2102_01643.fixedDemandDownloadBits`: product probability space on messages and
  query randomness, and fixed-demand download entropy.
- `Papers.arxiv_2102_01643.singleUser_converse_bound`,
  `Papers.arxiv_2102_01643.singleUser_converse_of_isAchievableFor`,
  `Papers.arxiv_2102_01643.singleUser_converse_of_isGeneralAchievableFor`: single-user
  cache-aided PIR converse `(1 - M / 2) * (1 + 1 / N) ≤ R` (arbitrary coded or uncoded prefetching).
- `Papers.arxiv_2102_01643.uncoded_small_memory_caching_converse`,
  `Papers.arxiv_2102_01643.uncoded_small_memory_converse_bound`,
  `Papers.arxiv_2102_01643.uncoded_small_memory_converse_of_isAchievableFor`: small-memory
  uncoded-prefetching converse `2 - (3 / 2) * M ≤ R` for `Ku ∈ {2, 3}`.

## Source correspondence

Corresponds to `Uncoded_MuPIR_ISIT_arXIV_v1.tex` (`arXiv:2102.01643v2`), Section III
(``, ``,
``).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2102_01643

/-! ### 1. General-Prefetching Achievability Predicates -/

/-- Exact finite-blocklength achievability of `(M, R)` allowing arbitrary prefetching. -/
def IsGeneralExactAchievableFor (K Ku N : ℕ) (demandPMF : PMF (Fin Ku → Fin K))
    (M R : ℝ) : Prop :=
  ∃ S : PrivateRetrievalScheme K Ku N, 0 < S.msgLen ∧ S.HasMemoryAtMost M ∧
    S.IsDecodable demandPMF ∧ S.IsPrivate demandPMF ∧ S.load demandPMF ≤ R

lemma isGeneralExactAchievableFor_def (K Ku N : ℕ) (demandPMF : PMF (Fin Ku → Fin K))
    (M R : ℝ) : IsGeneralExactAchievableFor K Ku N demandPMF M R ↔
      ∃ S : PrivateRetrievalScheme K Ku N, 0 < S.msgLen ∧ S.HasMemoryAtMost M ∧
        S.IsDecodable demandPMF ∧ S.IsPrivate demandPMF ∧ S.load demandPMF ≤ R := Iff.rfl

/-- Closure achievability of `(M, R)` for `demandPMF` allowing arbitrary prefetching. -/
def IsGeneralAchievableFor (K Ku N : ℕ) (demandPMF : PMF (Fin Ku → Fin K)) (M R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M' R' : ℝ, M' ≤ M ∧ R' ≤ R + ε ∧
    IsGeneralExactAchievableFor K Ku N demandPMF M' R'

lemma isGeneralAchievableFor_def (K Ku N : ℕ) (demandPMF : PMF (Fin Ku → Fin K)) (M R : ℝ) :
    IsGeneralAchievableFor K Ku N demandPMF M R ↔ ∀ ε : ℝ, 0 < ε →
      ∃ M' R' : ℝ, M' ≤ M ∧ R' ≤ R + ε ∧ IsGeneralExactAchievableFor K Ku N demandPMF M' R' :=
  Iff.rfl

/-- Every decodable and private scheme `S` with positive message length and cache budget `M`
witnesses `IsGeneralAchievableFor` at its download load `S.load demandPMF`. -/
theorem isGeneralAchievableFor_of_scheme {K Ku N : ℕ}
    {demandPMF : PMF (Fin Ku → Fin K)} {M : ℝ} (S : PrivateRetrievalScheme K Ku N)
    (hL : 0 < S.msgLen) (hmem : S.HasMemoryAtMost M) (hdec : S.IsDecodable demandPMF)
    (hpriv : S.IsPrivate demandPMF) :
    IsGeneralAchievableFor K Ku N demandPMF M (S.load demandPMF) :=
  fun _ hε ↦ ⟨M, S.load demandPMF, le_rfl, by linarith, S, hL, hmem, hdec, hpriv, le_rfl⟩

/-- Exact uncoded achievability implies exact general-prefetching achievability. -/
theorem IsExactAchievableFor.isGeneralExactAchievableFor {K Ku N : ℕ}
    {demandPMF : PMF (Fin Ku → Fin K)} {M R : ℝ}
    (h : IsExactAchievableFor K Ku N demandPMF M R) :
    IsGeneralExactAchievableFor K Ku N demandPMF M R := by
  rw [isExactAchievableFor_def] at h; rw [isGeneralExactAchievableFor_def]
  obtain ⟨S, hL, _, hM, hdec, hpriv, hload⟩ := h; exact ⟨S, hL, hM, hdec, hpriv, hload⟩

/-- Closure uncoded achievability implies closure general-prefetching achievability. -/
theorem IsAchievableFor.isGeneralAchievableFor {K Ku N : ℕ}
    {demandPMF : PMF (Fin Ku → Fin K)} {M R : ℝ}
    (h : IsAchievableFor K Ku N demandPMF M R) :
    IsGeneralAchievableFor K Ku N demandPMF M R := by
  rw [isAchievableFor_def] at h; rw [isGeneralAchievableFor_def]; intro ε hε
  obtain ⟨M', R', hM', hR', hex⟩ := h ε hε
  exact ⟨M', R', hM', hR', hex.isGeneralExactAchievableFor⟩

/-! ### 2. Entropy, Conditional Independence, and Uniform-Projection Helpers -/

section EntropyHelpers

private def hRV {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    (U : Ω → α) (P : Measure Ω) : ℝ := InformationTheory.shannonEntropyRVReal U P

private def hcRV {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] (U : Ω → α) (V : Ω → β) (P : Measure Ω) : ℝ :=
  InformationTheory.condEntropyRVReal U V P

private lemma aem_disc {Ω α : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace α] {f : Ω → α} {μ : Measure Ω} : AEMeasurable f μ :=
  Measurable.of_discrete.aemeasurable

private lemma ennreal_mul_left_cancel {a b c : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ∞)
    (h : a * b = a * c) : b = c := by
  rw [← one_mul b, ← ENNReal.inv_mul_cancel ha0 hatop, mul_assoc, h, ← mul_assoc,
    ENNReal.inv_mul_cancel ha0 hatop, one_mul]

private lemma measure_eq_of_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  classical
  have := Fintype.ofFinite α; ext s _
  rw [show s = ((Finset.univ.filter (· ∈ s) : Finset α) : Set α) by ext x; simp,
    ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma pmf_toMeasure_map_equiv {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (e : α ≃ β) : (p.toMeasure).map e = (p.map e).toMeasure := by
  classical
  refine measure_eq_of_singleton_eq fun y ↦ ?_
  rw [Measure.map_apply_of_aemeasurable aem_disc (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), PMF.map_apply,
    tsum_eq_single (e.symm y)]
  · have hpre : (e : α → β) ⁻¹' {y} = {e.symm y} := by ext x; simp [Equiv.eq_symm_apply]
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; simp
  · intro x hx; have hne : e x ≠ y := fun h ↦ hx (e.eq_symm_apply.mpr h); simp [hne.symm]

private lemma prod_snd_indepFun_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Prod.snd : α × β → β) ⟂ᵢ[μ.prod ν] Prod.fst := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  have hinter : (Prod.snd ⁻¹' s) ∩ (Prod.fst ⁻¹' t) = t ×ˢ s := by ext ⟨a, b⟩; simp [and_comm]
  rw [hinter, ← Measure.map_apply measurable_snd hs, ← Measure.map_apply measurable_fst ht]
  change (μ.prod ν) (t ×ˢ s) = (μ.prod ν).snd s * (μ.prod ν).fst t
  rw [Measure.prod_prod, Measure.snd_prod, Measure.fst_prod, mul_comm]

private lemma shannonEntropyRVReal_eq_of_mutual_factor {Ω α β : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω}
    [IsProbabilityMeasure P] {U₁ : Ω → α} {U₂ : Ω → β}
    (h12 : ∃ h₁ : β → α, Measurable h₁ ∧ U₁ = h₁ ∘ U₂)
    (h21 : ∃ h₂ : α → β, Measurable h₂ ∧ U₂ = h₂ ∘ U₁) : hRV U₁ P = hRV U₂ P := by
  obtain ⟨h₁, hm₁, heq₁⟩ := h12; obtain ⟨h₂, hm₂, heq₂⟩ := h21
  exact le_antisymm
    (by rw [hRV, hRV, heq₁]; exact InformationTheory.shannonEntropyRVReal_comp_le aem_disc hm₁)
    (by rw [hRV, hRV, heq₂]; exact InformationTheory.shannonEntropyRVReal_comp_le aem_disc hm₂)

private lemma condEntropyRVReal_le_of_factor {Ω α β γ : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P]
    (U : Ω → α) (V₁ : Ω → β) (V₂ : Ω → γ) (h : β → γ) (heq : V₂ = h ∘ V₁) :
    hcRV U V₁ P ≤ hcRV U V₂ P := by
  rw [hcRV, hcRV, heq]
  exact InformationTheory.condEntropyRVReal_le_comp_right aem_disc aem_disc Measurable.of_discrete

private lemma condEntropyRVReal_eq_of_mutual_factor {Ω α β γ : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P] (U : Ω → α)
    {V₁ : Ω → β} {V₂ : Ω → γ} (h12 : ∃ h₁ : γ → β, Measurable h₁ ∧ V₁ = h₁ ∘ V₂)
    (h21 : ∃ h₂ : β → γ, Measurable h₂ ∧ V₂ = h₂ ∘ V₁) : hcRV U V₁ P = hcRV U V₂ P := by
  obtain ⟨h₁, _, heq₁⟩ := h12; obtain ⟨h₂, _, heq₂⟩ := h21
  exact le_antisymm (condEntropyRVReal_le_of_factor U V₁ V₂ h₂ heq₂)
    (condEntropyRVReal_le_of_factor U V₂ V₁ h₁ heq₁)

private lemma condEntropyRVReal_comp_left_le {Ω α β γ : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P]
    (U : Ω → α) (C : Ω → γ) (g : α → β) : hcRV (g ∘ U) C P ≤ hcRV U C P := by
  dsimp only [hcRV]
  have h1 := InformationTheory.condEntropyRVReal_prod_left (U := g ∘ U) (V := U) (W := C)
    (P := P) aem_disc aem_disc aem_disc
  have h2 := InformationTheory.condEntropyRVReal_prod_left (U := U) (V := g ∘ U) (W := C)
    (P := P) aem_disc aem_disc aem_disc
  have hswap : InformationTheory.condEntropyRVReal (fun ω ↦ (U ω, (g ∘ U) ω)) C P =
      InformationTheory.condEntropyRVReal (fun ω ↦ ((g ∘ U) ω, U ω)) C P := by
    let e : β × α ≃ᵐ α × β := MeasurableEquiv.prodComm
    have heq : (fun ω ↦ (U ω, (g ∘ U) ω)) = e ∘ fun ω ↦ ((g ∘ U) ω, U ω) := rfl
    rw [heq]; exact InformationTheory.condEntropyRVReal_comp_equiv_left e aem_disc aem_disc
  have hcomp : (g ∘ U) = (g ∘ Prod.fst) ∘ fun ω ↦ (U ω, C ω) := rfl
  have hdet : InformationTheory.condEntropyRVReal (g ∘ U) (fun ω ↦ (U ω, C ω)) P = 0 := by
    rw [hcomp]; exact InformationTheory.condEntropyRVReal_comp_self Measurable.of_discrete aem_disc
  linarith [InformationTheory.condEntropyRVReal_nonneg U (fun ω ↦ ((g ∘ U) ω, C ω)) P]

private lemma condEntropyRVReal_eq_add_of_zero {Ω α β γ : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P]
    (U : Ω → α) (V : Ω → β) (C : Ω → γ) (hzero : hcRV U (fun ω ↦ (V ω, C ω)) P = 0) :
    hcRV V C P = hcRV U C P + hcRV V (fun ω ↦ (U ω, C ω)) P := by
  dsimp only [hcRV] at *
  have h1 := InformationTheory.condEntropyRVReal_prod_left (U := U) (V := V) (W := C)
    (P := P) aem_disc aem_disc aem_disc
  have h2 := InformationTheory.condEntropyRVReal_prod_left (U := V) (V := U) (W := C)
    (P := P) aem_disc aem_disc aem_disc
  have hswap : InformationTheory.condEntropyRVReal (fun ω ↦ (V ω, U ω)) C P =
      InformationTheory.condEntropyRVReal (fun ω ↦ (U ω, V ω)) C P := by
    let e : α × β ≃ᵐ β × α := MeasurableEquiv.prodComm
    have heq : (fun ω ↦ (V ω, U ω)) = e ∘ fun ω ↦ (U ω, V ω) := rfl
    rw [heq]; exact InformationTheory.condEntropyRVReal_comp_equiv_left e aem_disc aem_disc
  linarith

private lemma condEntropyRVReal_pi_fin_le_one {Ω γ : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {α : Fin N → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    (A : ∀ k : Fin N, Ω → α k) (C : Ω → γ) :
    hcRV (fun ω (k : Fin N) ↦ A k ω) C P ≤ ∑ k : Fin N, hcRV (A k) C P := by
  dsimp only [hcRV]; induction N with
  | zero =>
    let d : ∀ k : Fin 0, α k := fun k ↦ Fin.elim0 k
    rw [show (fun ω (_ : Fin 0) ↦ A _ ω) = fun _ ↦ d from funext fun _ ↦ funext fun k ↦ Fin.elim0 k,
      Finset.univ_eq_empty, Finset.sum_empty]
    exact (InformationTheory.condEntropyRVReal_const_left d aem_disc).le
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : (fun ω ↦ (A (Fin.last m) ω, fun j : Fin m ↦ A j.castSucc ω)) =
        e ∘ fun ω (k : Fin (m + 1)) ↦ A k ω := by funext ω; ext1 <;> [rfl; (funext j; rfl)]
    have heq1 : InformationTheory.condEntropyRVReal (fun ω (k : Fin (m + 1)) ↦ A k ω) C P =
        InformationTheory.condEntropyRVReal
          (fun ω ↦ (A (Fin.last m) ω, fun j : Fin m ↦ A j.castSucc ω)) C P := by
      rw [hcomp]
      exact (InformationTheory.condEntropyRVReal_comp_equiv_left e aem_disc aem_disc).symm
    rw [heq1, InformationTheory.condEntropyRVReal_prod_left aem_disc aem_disc aem_disc,
      Fin.sum_univ_castSucc]
    exact add_le_add (ih fun j ↦ A j.castSucc) (InformationTheory.condEntropyRVReal_prod_right_le
      (U := A (Fin.last m)) (V := fun ω (j : Fin m) ↦ A j.castSucc ω) (W := C) (P := P)
      aem_disc aem_disc aem_disc)

private lemma condEntropyRVReal_drop_indep {Ω α β γ : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P]
    (U : Ω → α) (V : Ω → β) (C : Ω → γ) (hind : V ⟂ᵢ[P] (fun ω ↦ (U ω, C ω))) :
    hcRV U (fun ω ↦ (V ω, C ω)) P = hcRV U C P := by
  dsimp only [hcRV]
  have hmi := (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun aem_disc aem_disc).mpr hind
  have hsub : InformationTheory.mutualInfoRV V C P = 0 := by
    have hle := InformationTheory.mutualInfoRV_comp_le (X := V) (Y := fun ω ↦ (U ω, C ω))
      (hf := measurable_id) (hg := Measurable.of_discrete (f := Prod.snd)) (P := P)
      aem_disc aem_disc
    rw [hmi] at hle; exact le_bot_iff.mp hle
  have heq1 := InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint
    (U := V) (V := fun ω ↦ (U ω, C ω)) (P := P) aem_disc aem_disc
  have heq2 := InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint
    (U := V) (V := C) (P := P) aem_disc aem_disc
  have hchain1 := InformationTheory.shannonEntropyRVReal_prod_eq_right
    (U := U) (V := fun ω ↦ (V ω, C ω)) (P := P) aem_disc aem_disc
  have hchain2 := InformationTheory.shannonEntropyRVReal_prod_eq_right
    (U := U) (V := C) (P := P) aem_disc aem_disc
  have hassoc : InformationTheory.shannonEntropyRVReal (fun ω ↦ (V ω, (U ω, C ω))) P =
      InformationTheory.shannonEntropyRVReal (fun ω ↦ (U ω, (V ω, C ω))) P := by
    let e : β × (α × γ) ≃ᵐ α × (β × γ) :=
      ⟨⟨fun x ↦ (x.2.1, (x.1, x.2.2)), fun y ↦ (y.2.1, (y.1, y.2.2)),
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Measurable.of_discrete, Measurable.of_discrete⟩
    exact (InformationTheory.shannonEntropyRVReal_comp_equiv e aem_disc).symm
  rw [hmi, ENNReal.toReal_zero] at heq1; rw [hsub, ENNReal.toReal_zero] at heq2; linarith

private lemma condEntropyRVReal_drop_prod_cond_indep {Ω₁ Ω₂ α β γ₁ γ₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [DiscreteMeasurableSpace Ω₁] [Finite Ω₂] [MeasurableSpace Ω₂]
    [DiscreteMeasurableSpace Ω₂] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype γ₁] [MeasurableSpace γ₁]
    [MeasurableSingletonClass γ₁] [Fintype γ₂] [MeasurableSpace γ₂] [MeasurableSingletonClass γ₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (fU : Ω₁ × γ₁ → α) (fV : Ω₂ → β) (fQ : Ω₂ → γ₁) (fC : Ω₁ → γ₂) :
    hcRV (fun ω : Ω₁ × Ω₂ ↦ fU (ω.1, fQ ω.2))
      (fun ω : Ω₁ × Ω₂ ↦ (fV ω.2, (fQ ω.2, fC ω.1))) (μ₁.prod μ₂) =
    hcRV (fun ω : Ω₁ × Ω₂ ↦ fU (ω.1, fQ ω.2))
      (fun ω : Ω₁ × Ω₂ ↦ (fQ ω.2, fC ω.1)) (μ₁.prod μ₂) := by
  dsimp only [hcRV]; have := Fintype.ofFinite Ω₁; have := Fintype.ofFinite Ω₂
  let P := μ₁.prod μ₂; let U : Ω₁ × Ω₂ → α := fun ω ↦ fU (ω.1, fQ ω.2)
  let V : Ω₁ × Ω₂ → β := fun ω ↦ fV ω.2; let C : Ω₁ × Ω₂ → γ₁ × γ₂ := fun ω ↦ (fQ ω.2, fC ω.1)
  have hcmi : InformationTheory.condMutualInfoRVReal U V C P = 0 := by
    rw [InformationTheory.condMutualInfoRVReal_eq_zero_iff aem_disc aem_disc aem_disc]
    intro u v ⟨q, z⟩
    let SU : Set Ω₁ := {x | fU (x, q) = u ∧ fC x = z}; let SC1 : Set Ω₁ := {x | fC x = z}
    let SV : Set Ω₂ := {y | fV y = v ∧ fQ y = q}; let SC2 : Set Ω₂ := {y | fQ y = q}
    have h1 : U ⁻¹' {u} ∩ (V ⁻¹' {v} ∩ C ⁻¹' {(q, z)}) = SU ×ˢ SV := by
      ext ⟨x, y⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Prod.mk.injEq, Set.mem_prod, Set.mem_ofPred_eq, U, V, C, SU, SV]
      exact ⟨fun ⟨hu, hv, hq, hz⟩ ↦ ⟨⟨hq ▸ hu, hz⟩, ⟨hv, hq⟩⟩,
        fun ⟨⟨hu, hz⟩, ⟨hv, hq⟩⟩ ↦ ⟨hq.symm ▸ hu, hv, hq, hz⟩⟩
    have h2 : C ⁻¹' {(q, z)} = SC1 ×ˢ SC2 := by ext ⟨x, y⟩; simp [C, SC1, SC2, and_comm]
    have h3 : U ⁻¹' {u} ∩ C ⁻¹' {(q, z)} = SU ×ˢ SC2 := by
      ext ⟨x, y⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Prod.mk.injEq, Set.mem_prod, Set.mem_ofPred_eq, U, C, SU, SC2]
      exact ⟨fun ⟨hu, hq, hz⟩ ↦ ⟨⟨hq ▸ hu, hz⟩, hq⟩, fun ⟨⟨hu, hz⟩, hq⟩ ↦ ⟨hq.symm ▸ hu, hq, hz⟩⟩
    have h4 : V ⁻¹' {v} ∩ C ⁻¹' {(q, z)} = SC1 ×ˢ SV := by
      ext ⟨x, y⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Prod.mk.injEq, Set.mem_prod, Set.mem_ofPred_eq, V, C, SC1, SV]; tauto
    have hprod_real : ∀ (A : Set Ω₁) (B : Set Ω₂), P.real (A ×ˢ B) = μ₁.real A * μ₂.real B :=
      fun A B ↦ by rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
    rw [h1, h3, h4, h2, hprod_real, hprod_real, hprod_real, hprod_real]; ring
  linarith [InformationTheory.condMutualInfoRVReal_eq_cond_sub
    (U := U) (V := V) (W := C) (P := P) aem_disc aem_disc aem_disc, hcmi]

end EntropyHelpers

/-! ### 3. Base Product Space `(W, R_query)` and Privacy/Decodability Reductions -/

section FixedDemandReductions

variable {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N)

/-- Uniform product measure `(unifW × queryPMF)` on `(W_{1:K}, R_query)`. -/
def baseMeasure : Measure ((Fin K → Fin S.msgLen → ZMod 2) × S.QueryRand) :=
  (PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2)).toMeasure.prod S.queryPMF.toMeasure

lemma baseMeasure_def : baseMeasure S =
    (PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2)).toMeasure.prod S.queryPMF.toMeasure :=
  (rfl)

/-- `baseMeasure S` is a probability measure on `(W_{1:K}, R_query)`. -/
instance instIsProbabilityMeasureBaseMeasure : IsProbabilityMeasure (baseMeasure S) := by
  rw [baseMeasure_def]; infer_instance

private lemma singleton_baseMeasure_eq (w : Fin K → Fin S.msgLen → ZMod 2) (r : S.QueryRand) :
    baseMeasure S {(w, r)} =
      PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w * S.queryPMF r := by
  rw [baseMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private lemma singleton_jointMeasure_eq {demandPMF : PMF (Fin Ku → Fin K)}
    (w : Fin K → Fin S.msgLen → ZMod 2) (θ : Fin Ku → Fin K) (r : S.QueryRand) :
    S.jointMeasure demandPMF {(w, θ, r)} =
      PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w * (demandPMF θ * S.queryPMF r) := by
  rw [PrivateRetrievalScheme.jointMeasure_def, ← Set.singleton_prod_singleton,
    ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Total download bits (in base-2 bits) when the demand vector is fixed to `θ`. -/
def fixedDemandDownloadBits (θ : Fin Ku → Fin K) : ℝ :=
  (∑ n : Fin N, InformationTheory.shannonEntropyRVReal
    (fun ω ↦ S.answerFn n (S.queryFn θ ω.2 n) ω.1) (baseMeasure S)) / Real.log 2

lemma fixedDemandDownloadBits_def (θ : Fin Ku → Fin K) :
    fixedDemandDownloadBits S θ = (∑ n : Fin N, InformationTheory.shannonEntropyRVReal
      (fun ω ↦ S.answerFn n (S.queryFn θ ω.2 n) ω.1) (baseMeasure S)) / Real.log 2 := (rfl)

private lemma base_condEntropy_desired_eq_zero {demandPMF : PMF (Fin Ku → Fin K)}
    (hdec : S.IsDecodable demandPMF) {θ : Fin Ku → Fin K} (hθ : demandPMF θ ≠ 0) (u : Fin Ku) :
    hcRV (fun ω ↦ ω.1 (θ u))
      (fun ω ↦ (S.queryFn θ ω.2, fun n ↦ S.answerFn n (S.queryFn θ ω.2 n) ω.1, S.cacheFn u ω.1))
      (baseMeasure S) = 0 := by
  classical
  dsimp only [hcRV]; rw [PrivateRetrievalScheme.isDecodable_def] at hdec; have hdec_u := hdec u
  rw [InformationTheory.condEntropyRVReal_eq_zero_iff aem_disc aem_disc] at hdec_u ⊢; intro y hy
  let P := S.jointMeasure demandPMF; let U := S.desiredMsgRV u
  let V : S.SampleSpace → _ :=
    fun ω ↦ (S.demandRV ω, S.queryAllRV ω, S.answerAllRV ω, S.cacheRV u ω)
  let U₀ : (Fin K → Fin S.msgLen → ZMod 2) × S.QueryRand → _ := fun ω ↦ ω.1 (θ u)
  let V₀ : (Fin K → Fin S.msgLen → ZMod 2) × S.QueryRand → _ :=
    fun ω ↦ (S.queryFn θ ω.2, fun n ↦ S.answerFn n (S.queryFn θ ω.2 n) ω.1, S.cacheFn u ω.1)
  have hVy_ne : P.map V {(θ, y)} ≠ 0 := by
    rw [Measure.map_apply_of_aemeasurable aem_disc (measurableSet_singleton _)] at hy
    rw [Measure.map_apply_of_aemeasurable aem_disc (measurableSet_singleton _)]
    intro h0; apply hy
    rw [show V₀ ⁻¹' {y} = ((Finset.univ.filter (fun ω ↦ V₀ ω = y) : Finset _) : Set _) by
        ext ω; simp, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun ⟨w, r⟩ hmem ↦ ?_
    have hVwr : V₀ (w, r) = y := (Finset.mem_filter.mp hmem).2
    have hmemP : (w, θ, r) ∈ V ⁻¹' {(θ, y)} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, V, V₀,
        PrivateRetrievalScheme.demandRV_apply, PrivateRetrievalScheme.queryAllRV_apply,
        PrivateRetrievalScheme.answerAllRV_def, PrivateRetrievalScheme.cacheRV_apply] at hVwr ⊢
      exact Prod.ext rfl hVwr
    have hP0 : P {(w, θ, r)} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hmemP) h0
    rw [singleton_jointMeasure_eq] at hP0
    have hunif_ne : PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w ≠ 0 := by
      rw [PMF.uniformFintype_apply]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hqr_zero : S.queryPMF r = 0 := (mul_eq_zero.mp
      ((mul_eq_zero.mp hP0).resolve_left hunif_ne)).resolve_left hθ
    rw [singleton_baseMeasure_eq, hqr_zero, mul_zero]
  obtain ⟨x, hx⟩ := hdec_u (θ, y) hVy_ne; refine ⟨x, ?_⟩
  have hdet : ∀ ω, baseMeasure S {ω} ≠ 0 → V₀ ω = y → U₀ ω = x := by
    intro ⟨w, r⟩ hwr hVwr; rw [singleton_baseMeasure_eq] at hwr
    have hP_pos : P {(w, θ, r)} ≠ 0 := by
      rw [singleton_jointMeasure_eq]
      refine mul_ne_zero ?_ (mul_ne_zero hθ (right_ne_zero_of_mul hwr))
      rw [PMF.uniformFintype_apply]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hV_eq : V (w, θ, r) = (θ, y) := by
      simp only [V, V₀, PrivateRetrievalScheme.demandRV_apply,
        PrivateRetrievalScheme.queryAllRV_apply, PrivateRetrievalScheme.answerAllRV_def,
        PrivateRetrievalScheme.cacheRV_apply] at hVwr ⊢
      exact Prod.ext rfl hVwr
    by_contra hne
    have hdisj : Disjoint {(w, θ, r)} (U ⁻¹' {x} ∩ V ⁻¹' {(θ, y)}) := by
      rw [Set.disjoint_singleton_left]; rintro ⟨hUx, _⟩
      have hUx' : U (w, θ, r) = x := hUx
      simp only [U, PrivateRetrievalScheme.desiredMsgRV_apply] at hUx'; exact hne hUx'
    have hsub : {(w, θ, r)} ∪ (U ⁻¹' {x} ∩ V ⁻¹' {(θ, y)}) ⊆ V ⁻¹' {(θ, y)} := by
      rintro z (rfl | hz); exacts [hV_eq, hz.2]
    have hmono := measure_mono (μ := P) hsub
    rw [measure_union hdisj MeasurableSet.of_discrete] at hmono
    have hx' : P (U ⁻¹' {x} ∩ V ⁻¹' {(θ, y)}) = P (V ⁻¹' {(θ, y)}) := by
      have h1 := Measure.map_apply_of_aemeasurable (μ := P) (f := fun ω ↦ (U ω, V ω))
        aem_disc (measurableSet_singleton (x, (θ, y)))
      have h2 := Measure.map_apply_of_aemeasurable (μ := P) (f := V)
        aem_disc (measurableSet_singleton (θ, y))
      rw [show U ⁻¹' {x} ∩ V ⁻¹' {(θ, y)} = (fun ω ↦ (U ω, V ω)) ⁻¹' {(x, (θ, y))} by
          ext ω; simp [Prod.ext_iff], ← h1, ← h2]; exact hx
    rw [hx'] at hmono; conv_rhs at hmono => rw [← zero_add (P (V ⁻¹' {(θ, y)}))]
    exact hP_pos (le_bot_iff.mp ((ENNReal.add_le_add_iff_right (measure_ne_top P _)).mp hmono))
  rw [Measure.map_apply_of_aemeasurable aem_disc (measurableSet_singleton (x, y)),
    Measure.map_apply_of_aemeasurable aem_disc (measurableSet_singleton y),
    show (fun ω ↦ (U₀ ω, V₀ ω)) ⁻¹' {(x, y)} =
      ((Finset.univ.filter (fun ω ↦ U₀ ω = x ∧ V₀ ω = y) : Finset _) : Set _) by
      ext ω; simp [Prod.ext_iff],
    show V₀ ⁻¹' {y} = ((Finset.univ.filter (fun ω ↦ V₀ ω = y) : Finset _) : Set _) by ext ω; simp,
    ← sum_measure_singleton, ← sum_measure_singleton, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hVω : V₀ ω = y
  · by_cases hm : baseMeasure S {ω} = 0 <;> [simp [hm]; simp [hVω, hdet ω hm hVω]]
  · simp [hVω]

private lemma base_obs_map_eq_joint_of_isPrivate {demandPMF : PMF (Fin Ku → Fin K)}
    (hpriv : S.IsPrivate demandPMF) {θ : Fin Ku → Fin K} (hθ : demandPMF θ ≠ 0) (n : Fin N) :
    (baseMeasure S).map (fun ω ↦
        (S.queryFn θ ω.2 n, S.answerFn n (S.queryFn θ ω.2 n) ω.1, ω.1, fun u ↦ S.cacheFn u ω.1)) =
      (S.jointMeasure demandPMF).map
        (fun ω ↦ (S.queryRV n ω, S.answerRV n ω, S.allMsgRV ω, S.allCacheRV ω)) := by
  classical
  rw [PrivateRetrievalScheme.isPrivate_def] at hpriv; let P := S.jointMeasure demandPMF
  let Obs : S.SampleSpace → _ :=
    fun ω ↦ (S.queryRV n ω, S.answerRV n ω, S.allMsgRV ω, S.allCacheRV ω)
  let Obs₀ : (Fin K → Fin S.msgLen → ZMod 2) × S.QueryRand → _ :=
    fun ω ↦ (S.queryFn θ ω.2 n, S.answerFn n (S.queryFn θ ω.2 n) ω.1, ω.1, fun u ↦ S.cacheFn u ω.1)
  have hind := (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun aem_disc aem_disc).mp (hpriv n)
  refine measure_eq_of_singleton_eq fun y ↦ ?_
  have hmul := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
    {θ} {y} (measurableSet_singleton θ) (measurableSet_singleton y)
  have hd_eq : P (S.demandRV ⁻¹' {θ}) = demandPMF θ := by
    rw [show S.demandRV ⁻¹' {θ} =
        ((Finset.univ.filter (fun ω : S.SampleSpace ↦ ω.2.1 = θ) : Finset _) : Set _) by
          ext ⟨w, θ', r⟩; simp, ← sum_measure_singleton, Finset.sum_filter]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (w : Fin K → Fin S.msgLen → ZMod 2) (θ' : Fin Ku → Fin K),
        (∑ r : S.QueryRand, if θ' = θ then P {(w, θ', r)} else 0) =
          if θ' = θ then PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w * demandPMF θ
          else 0 := fun w θ' ↦ by
      by_cases hθ' : θ' = θ
      · subst hθ'; split_ifs
        · dsimp only [P]; simp_rw [singleton_jointMeasure_eq, ← mul_assoc, ← Finset.mul_sum]
          rw [(tsum_fintype fun r ↦ S.queryPMF r).symm.trans S.queryPMF.tsum_coe, mul_one]
        · simp
      · simp [hθ']
    simp_rw [hinner]
    have hθ_sum : ∀ w : Fin K → Fin S.msgLen → ZMod 2,
        (∑ θ' : Fin Ku → Fin K,
          if θ' = θ then PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w * demandPMF θ
          else 0) =
        PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w * demandPMF θ := fun w ↦ by
      rw [Finset.sum_ite_eq' Finset.univ θ]; simp
    simp_rw [hθ_sum, ← Finset.sum_mul]
    rw [(tsum_fintype _).symm.trans (PMF.uniformFintype _).tsum_coe, one_mul]
  have hinter_eq : P (S.demandRV ⁻¹' {θ} ∩ Obs ⁻¹' {y}) =
      demandPMF θ * (baseMeasure S).map Obs₀ {y} := by
    rw [Measure.map_apply_of_aemeasurable aem_disc (measurableSet_singleton y),
      show S.demandRV ⁻¹' {θ} ∩ Obs ⁻¹' {y} =
        ((Finset.univ.filter (fun ω : S.SampleSpace ↦ ω.2.1 = θ ∧ Obs ω = y) : Finset _) : Set _) by
          ext ⟨w, θ', r⟩; simp,
      show Obs₀ ⁻¹' {y} = ((Finset.univ.filter (fun ω ↦ Obs₀ ω = y) : Finset _) : Set _) by
        ext ⟨w, r⟩; simp,
      ← sum_measure_singleton, ← sum_measure_singleton, Finset.sum_filter, Finset.sum_filter,
      Finset.mul_sum]
    simp_rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    refine (Finset.sum_eq_single θ (fun θ' _ hne ↦ by simp [hne])
      (fun hmem ↦ absurd (Finset.mem_univ θ) hmem)).trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    have hObs_eq : (Obs (w, θ, r) = y) ↔ (Obs₀ (w, r) = y) := by
      simp [Obs, Obs₀, PrivateRetrievalScheme.queryRV_apply,
        PrivateRetrievalScheme.answerRV_apply, PrivateRetrievalScheme.allMsgRV_apply,
        PrivateRetrievalScheme.allCacheRV_def]
    by_cases h0 : Obs₀ (w, r) = y
    · have h1 : Obs (w, θ, r) = y := hObs_eq.mpr h0; dsimp only [P]
      split_ifs with h1'
      · rw [singleton_jointMeasure_eq, singleton_baseMeasure_eq]; ring
      · exact absurd ⟨rfl, h1⟩ h1'
    · have h1 : ¬ Obs (w, θ, r) = y := fun h ↦ h0 (hObs_eq.mp h); simp [h0, h1]
  rw [Measure.map_apply_of_aemeasurable aem_disc (measurableSet_singleton y)] at hinter_eq ⊢
  rw [Measure.map_apply_of_aemeasurable aem_disc (measurableSet_singleton y)]
  exact ennreal_mul_left_cancel hθ (demandPMF.apply_ne_top θ)
    (by rw [← hinter_eq, ← hd_eq]; exact hmul)

private lemma base_answer_entropy_eq_of_isPrivate {demandPMF : PMF (Fin Ku → Fin K)}
    (hpriv : S.IsPrivate demandPMF) {θ : Fin Ku → Fin K} (hθ : demandPMF θ ≠ 0) (n : Fin N) :
    hRV (fun ω ↦ S.answerFn n (S.queryFn θ ω.2 n) ω.1) (baseMeasure S) =
      hRV (S.answerRV n) (S.jointMeasure demandPMF) := by
  dsimp only [hRV]
  let projA : (S.Query n × S.Answer n × (Fin K → Fin S.msgLen → ZMod 2) ×
      (∀ u : Fin Ku, S.Cache u)) → S.Answer n := fun x ↦ x.2.1
  have h2 : S.answerRV n = projA ∘ fun ω : S.SampleSpace ↦
      (S.queryRV n ω, S.answerRV n ω, S.allMsgRV ω, S.allCacheRV ω) := by
    ext ω; simp [projA, PrivateRetrievalScheme.answerRV_apply]
  rw [show (fun ω : (Fin K → Fin S.msgLen → ZMod 2) × S.QueryRand ↦
        S.answerFn n (S.queryFn θ ω.2 n) ω.1) = projA ∘ fun ω ↦
        (S.queryFn θ ω.2 n, S.answerFn n (S.queryFn θ ω.2 n) ω.1, ω.1,
          fun u ↦ S.cacheFn u ω.1) from rfl,
    h2, InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyRVReal_def,
    ← AEMeasurable.map_map_of_aemeasurable aem_disc aem_disc,
    ← AEMeasurable.map_map_of_aemeasurable aem_disc aem_disc,
    base_obs_map_eq_joint_of_isPrivate S hpriv hθ n]

private lemma fixedDemandDownloadBits_eq_downloadBits_of_isPrivate
    {demandPMF : PMF (Fin Ku → Fin K)} (hpriv : S.IsPrivate demandPMF)
    {θ : Fin Ku → Fin K} (hθ : demandPMF θ ≠ 0) :
    fixedDemandDownloadBits S θ = S.downloadBits demandPMF := by
  rw [fixedDemandDownloadBits_def, PrivateRetrievalScheme.downloadBits_def]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ base_answer_entropy_eq_of_isPrivate S hpriv hθ n

private lemma base_condEntropy_answer_eq_of_isPrivate {demandPMF : PMF (Fin Ku → Fin K)}
    (hpriv : S.IsPrivate demandPMF) {θ₀ θ₁ : Fin Ku → Fin K}
    (hθ₀ : demandPMF θ₀ ≠ 0) (hθ₁ : demandPMF θ₁ ≠ 0) (n : Fin N) (u₀ : Fin Ku) (k : Fin K) :
    hcRV (fun ω ↦ S.answerFn n (S.queryFn θ₀ ω.2 n) ω.1)
      (fun ω ↦ (S.queryFn θ₀ ω.2 n, S.cacheFn u₀ ω.1, ω.1 k)) (baseMeasure S) =
    hcRV (fun ω ↦ S.answerFn n (S.queryFn θ₁ ω.2 n) ω.1)
      (fun ω ↦ (S.queryFn θ₁ ω.2 n, S.cacheFn u₀ ω.1, ω.1 k)) (baseMeasure S) := by
  dsimp only [hcRV]
  let proj : (S.Query n × S.Answer n × (Fin K → Fin S.msgLen → ZMod 2) ×
      (∀ u : Fin Ku, S.Cache u)) → _ := fun x ↦ (x.2.1, (x.1, x.2.2.2 u₀, x.2.2.1 k))
  have heq : ∀ θ : Fin Ku → Fin K,
      ((baseMeasure S).map fun ω ↦
        (S.answerFn n (S.queryFn θ ω.2 n) ω.1, (S.queryFn θ ω.2 n, S.cacheFn u₀ ω.1, ω.1 k))) =
      ((baseMeasure S).map fun ω ↦
        (S.queryFn θ ω.2 n, S.answerFn n (S.queryFn θ ω.2 n) ω.1, ω.1,
          fun u ↦ S.cacheFn u ω.1)).map proj := fun θ ↦ by
    rw [AEMeasurable.map_map_of_aemeasurable aem_disc aem_disc]; rfl
  rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyRVReal_def,
    heq θ₀, heq θ₁, base_obs_map_eq_joint_of_isPrivate S hpriv hθ₀ n,
    base_obs_map_eq_joint_of_isPrivate S hpriv hθ₁ n]

private lemma base_cache_entropy_le {M : ℝ} (hM : S.HasMemoryAtMost M) (u₀ : Fin Ku) :
    hRV (fun ω ↦ S.cacheFn u₀ ω.1) (baseMeasure S) / Real.log 2 ≤ M * S.msgLen := by
  dsimp only [hRV]; rw [PrivateRetrievalScheme.hasMemoryAtMost_def] at hM
  have hne : Nonempty (S.Cache u₀) := ⟨S.cacheFn u₀ 0⟩
  have hpos : (0 : ℝ) < Fintype.card (S.Cache u₀) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  exact (InformationTheory.shannonEntropyReal_le_log_card _).trans
    ((Real.log_le_log hpos (hM u₀)).trans_eq
      (Real.log_rpow (by norm_num : (0 : ℝ) < 2) (M * S.msgLen)))

end FixedDemandReductions

/-! ### 4. Single-User Cache-Aided PIR Converse for `K = 2` (Tandon 2017 Bound) -/

section SingleUserConverse

private lemma singleUser_branch_bound {Ku N : ℕ}
    (S : PrivateRetrievalScheme 2 Ku N) {demandPMF : PMF (Fin Ku → Fin 2)}
    (hsupp : ∀ θ, demandPMF θ ≠ 0) (hdec : S.IsDecodable demandPMF)
    (hpriv : S.IsPrivate demandPMF) (u₀ : Fin Ku) (k k' : Fin 2) (hne : k ≠ k') :
    (N : ℝ) * (S.downloadBits demandPMF * Real.log 2) ≥
      ((N : ℝ) - 1) * hcRV (fun ω ↦ ω.1 k) (fun ω ↦ S.cacheFn u₀ ω.1) (baseMeasure S) +
      hcRV (fun ω ↦ (ω.1 k', ω.1 k)) (fun ω ↦ S.cacheFn u₀ ω.1) (baseMeasure S) := by
  let Ω₀ := (Fin 2 → Fin S.msgLen → ZMod 2) × S.QueryRand; let P₀ := baseMeasure S
  let θk : Fin Ku → Fin 2 := fun _ ↦ k; let θk' : Fin Ku → Fin 2 := fun _ ↦ k'
  let Ak : Ω₀ → ∀ m, S.Answer m := fun ω m ↦ S.answerFn m (S.queryFn θk ω.2 m) ω.1
  let Ak' : Ω₀ → ∀ m, S.Answer m := fun ω m ↦ S.answerFn m (S.queryFn θk' ω.2 m) ω.1
  let Qk : Ω₀ → ∀ m, S.Query m := fun ω ↦ S.queryFn θk ω.2
  let Qk' : Ω₀ → ∀ m, S.Query m := fun ω ↦ S.queryFn θk' ω.2
  let Z0 : Ω₀ → S.Cache u₀ := fun ω ↦ S.cacheFn u₀ ω.1
  let Wk : Ω₀ → (Fin S.msgLen → ZMod 2) := fun ω ↦ ω.1 k
  let Wk' : Ω₀ → (Fin S.msgLen → ZMod 2) := fun ω ↦ ω.1 k'
  have hdec_k : hcRV Wk (fun ω ↦ (Ak ω, (Qk ω, Z0 ω))) P₀ = 0 := by
    have h0 := base_condEntropy_desired_eq_zero S hdec (hsupp θk) u₀
    rw [condEntropyRVReal_eq_of_mutual_factor Wk
      (V₁ := fun ω ↦ (Ak ω, (Qk ω, Z0 ω))) (V₂ := fun ω ↦ (Qk ω, Ak ω, Z0 ω))
      ⟨fun x ↦ (x.2.1, (x.1, x.2.2)), Measurable.of_discrete, rfl⟩
      ⟨fun x ↦ (x.2.1, x.1, x.2.2), Measurable.of_discrete, rfl⟩]; exact h0
  have hdec_k' := base_condEntropy_desired_eq_zero S hdec (hsupp θk') u₀
  have hdec_k'_with_Wk : hcRV Wk' (fun ω ↦ (Ak' ω, (Wk ω, (Qk' ω, Z0 ω)))) P₀ = 0 := by
    refine le_antisymm ?_ (InformationTheory.condEntropyRVReal_nonneg _ _ _)
    rw [← hdec_k']; exact condEntropyRVReal_le_of_factor _ _ _ (fun x ↦ (x.2.2.1, x.1, x.2.2.2)) rfl
  have hchain_k' := condEntropyRVReal_eq_add_of_zero Wk' Ak'
    (fun ω ↦ (Wk ω, (Qk' ω, Z0 ω))) hdec_k'_with_Wk
  have hW_both_det : ∀ w : Fin 2 → Fin S.msgLen → ZMod 2,
      w = fun j : Fin 2 ↦ if j = k' then w k' else w k := fun w ↦ by
    funext j; fin_cases j <;> fin_cases k <;> fin_cases k' <;> simp at hne ⊢
  have hA_det_k' : hcRV Ak' (fun ω ↦ (Wk' ω, (Wk ω, (Qk' ω, Z0 ω)))) P₀ = 0 := by
    let g : ((Fin S.msgLen → ZMod 2) × (Fin S.msgLen → ZMod 2) ×
        (∀ n, S.Query n) × S.Cache u₀) → (∀ n, S.Answer n) :=
      fun x n ↦ S.answerFn n (x.2.2.1 n) (fun j ↦ if j = k' then x.1 else x.2.1)
    have hcomp : Ak' = g ∘ fun ω ↦ (Wk' ω, (Wk ω, (Qk' ω, Z0 ω))) := by
      funext ω n; dsimp [Ak', g, Wk', Wk, Qk', Z0]; congr 1; exact hW_both_det ω.1
    rw [hcomp]; exact InformationTheory.condEntropyRVReal_comp_self Measurable.of_discrete aem_disc
  have hind_Q_W : ∀ θ : Fin Ku → Fin 2,
      (fun ω : Ω₀ ↦ S.queryFn θ ω.2) ⟂ᵢ[P₀] (fun ω ↦ (Wk' ω, (Wk ω, Z0 ω))) := fun θ ↦ by
    dsimp only [P₀]; rw [baseMeasure_def]
    exact (prod_snd_indepFun_fst _ _).comp (Measurable.of_discrete (f := S.queryFn θ))
      (Measurable.of_discrete (f := fun w : Fin 2 → Fin S.msgLen → ZMod 2 ↦
        (w k', (w k, S.cacheFn u₀ w))))
  have hdrop_Q_from_Wk' :
      hcRV Wk' (fun ω ↦ (Wk ω, (Qk' ω, Z0 ω))) P₀ = hcRV Wk' (fun ω ↦ (Wk ω, Z0 ω)) P₀ := by
    rw [condEntropyRVReal_eq_of_mutual_factor Wk'
      (V₁ := fun ω ↦ (Wk ω, (Qk' ω, Z0 ω))) (V₂ := fun ω ↦ (Qk' ω, (Wk ω, Z0 ω)))
      ⟨fun x ↦ (x.2.1, (x.1, x.2.2)), Measurable.of_discrete, rfl⟩
      ⟨fun x ↦ (x.2.1, (x.1, x.2.2)), Measurable.of_discrete, rfl⟩]
    exact condEntropyRVReal_drop_indep _ _ _ (hind_Q_W θk')
  have hA_all_k'_subadd := condEntropyRVReal_pi_fin_le_one
    (P := P₀) (fun (n : Fin N) (ω : Ω₀) ↦ Ak' ω n) (fun ω ↦ (Wk ω, (Qk' ω, Z0 ω)))
  have hdrop_Qn : ∀ n : Fin N,
      hcRV (fun ω ↦ Ak' ω n) (fun ω ↦ (Wk ω, (Qk' ω, Z0 ω))) P₀ ≤
      hcRV (fun ω ↦ Ak' ω n) (fun ω ↦ (Qk' ω n, Z0 ω, Wk ω)) P₀ := fun n ↦
    condEntropyRVReal_le_of_factor _ _ _ (fun x ↦ (x.2.1 n, x.2.2, x.1)) rfl
  have hpriv_n : ∀ n : Fin N,
      hcRV (fun ω ↦ Ak' ω n) (fun ω ↦ (Qk' ω n, Z0 ω, Wk ω)) P₀ =
      hcRV (fun ω ↦ Ak ω n) (fun ω ↦ (Qk ω n, Z0 ω, Wk ω)) P₀ :=
    fun n ↦ base_condEntropy_answer_eq_of_isPrivate S hpriv (hsupp θk') (hsupp θk) n u₀ k
  have hsingle_n : ∀ n : Fin N, S.downloadBits demandPMF * Real.log 2 ≥
      hcRV Wk Z0 P₀ + hcRV (fun ω ↦ Ak ω n) (fun ω ↦ (Qk ω n, Z0 ω, Wk ω)) P₀ := fun n ↦ by
    have hD_eq : S.downloadBits demandPMF * Real.log 2 = ∑ m : Fin N, hRV (fun ω ↦ Ak ω m) P₀ := by
      rw [← fixedDemandDownloadBits_eq_downloadBits_of_isPrivate S hpriv (hsupp θk),
        fixedDemandDownloadBits_def, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']; rfl
    have hsum_ge : hRV Ak P₀ ≤ ∑ m : Fin N, hRV (fun ω ↦ Ak ω m) P₀ := by
      dsimp only [hRV]; rw [InformationTheory.shannonEntropyRVReal_pi_fin (fun _ ↦ aem_disc)]
      exact Finset.sum_le_sum fun _ _ ↦
        InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal aem_disc aem_disc
    have hcond_le := InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal
      (P := P₀) (U := Ak) (V := fun ω ↦ (Qk ω, Z0 ω)) aem_disc aem_disc
    have hchain_k := condEntropyRVReal_eq_add_of_zero Wk Ak (fun ω ↦ (Qk ω, Z0 ω)) hdec_k
    have hdrop_Q_Wk : hcRV Wk (fun ω ↦ (Qk ω, Z0 ω)) P₀ = hcRV Wk Z0 P₀ :=
      condEntropyRVReal_drop_indep _ _ _
        ((hind_Q_W θk).comp measurable_id (Measurable.of_discrete (f := fun x : _ × _ × _ ↦ x.2)))
    have hproj_n : hcRV (fun ω ↦ Ak ω n) (fun ω ↦ (Wk ω, (Qk ω, Z0 ω))) P₀ ≤
        hcRV Ak (fun ω ↦ (Wk ω, (Qk ω, Z0 ω))) P₀ :=
      condEntropyRVReal_comp_left_le (P := P₀) Ak (fun ω ↦ (Wk ω, (Qk ω, Z0 ω))) (fun a ↦ a n)
    have hcond_An_eq :
        hcRV (fun ω ↦ Ak ω n) (fun ω ↦ (Wk ω, (Qk ω, Z0 ω))) P₀ =
        hcRV (fun ω ↦ Ak ω n) (fun ω ↦ (Qk ω n, Z0 ω, Wk ω)) P₀ := by
      rw [condEntropyRVReal_eq_of_mutual_factor (fun ω ↦ Ak ω n)
          (V₁ := fun ω ↦ (Wk ω, (Qk ω, Z0 ω))) (V₂ := fun ω ↦ (Qk ω, (Qk ω n, (Z0 ω, Wk ω))))
          ⟨fun x ↦ (x.2.2.2, (x.1, x.2.2.1)), Measurable.of_discrete, rfl⟩
          ⟨fun x ↦ (x.2.1, (x.2.1 n, (x.2.2, x.1))), Measurable.of_discrete, rfl⟩]
      dsimp only [P₀]; rw [baseMeasure_def]
      exact condEntropyRVReal_drop_prod_cond_indep
        (PMF.uniformFintype (Fin 2 → Fin S.msgLen → ZMod 2)).toMeasure S.queryPMF.toMeasure
        (fun p ↦ S.answerFn n p.2 p.1) (fun r ↦ S.queryFn θk r) (fun r ↦ S.queryFn θk r n)
        (fun w ↦ (S.cacheFn u₀ w, w k))
    dsimp only [hRV, hcRV] at *; linarith
  have hsum_single := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun n _ ↦ hsingle_n n
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib] at hsum_single
  have hsum_A_k' : hcRV Wk' (fun ω ↦ (Wk ω, Z0 ω)) P₀ ≤
      ∑ n : Fin N, hcRV (fun ω ↦ Ak ω n) (fun ω ↦ (Qk ω n, Z0 ω, Wk ω)) P₀ := by
    have hsum_step := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun n _ ↦ hdrop_Qn n
    simp_rw [hpriv_n] at hsum_step
    have h1 : hcRV Wk' (fun ω ↦ (Wk ω, Z0 ω)) P₀ ≤
        ∑ n : Fin N, hcRV (fun ω ↦ Ak' ω n) (fun ω ↦ (Wk ω, (Qk' ω, Z0 ω))) P₀ := by
      dsimp only [hcRV] at hchain_k' hA_det_k' hdrop_Q_from_Wk' hA_all_k'_subadd ⊢; linarith
    exact h1.trans hsum_step
  have hjoint_W := InformationTheory.condEntropyRVReal_prod_left (P := P₀)
    (U := Wk') (V := Wk) (W := Z0) aem_disc aem_disc aem_disc
  dsimp only [hcRV] at hsum_single hsum_A_k' ⊢; linarith

private def coordProj {K L : ℕ} (T : Finset (Fin K × Fin L))
    (w : Fin K → Fin L → ZMod 2) : T → ZMod 2 := fun x ↦ w x.1.1 x.1.2

private lemma base_coordProj_entropy_eq_card {K Ku N : ℕ}
    (S : PrivateRetrievalScheme K Ku N) (T : Finset (Fin K × Fin S.msgLen)) :
    hRV (fun ω ↦ coordProj T ω.1) (baseMeasure S) / Real.log 2 = T.card := by
  dsimp only [hRV]
  have hmap : (baseMeasure S).map (coordProj T ∘ Prod.fst) =
      (PMF.uniformFintype (T → ZMod 2)).toMeasure := by
    classical
    let eAll : (Fin K → Fin S.msgLen → ZMod 2) ≃
        (T → ZMod 2) × ({p : Fin K × Fin S.msgLen // p ∉ T} → ZMod 2) :=
      (Equiv.curry _ _ _).symm.trans ((Equiv.piCongrLeft (fun _ ↦ ZMod 2)
        (Equiv.sumCompl (· ∈ T))).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _))
    rw [← AEMeasurable.map_map_of_aemeasurable aem_disc aem_disc, baseMeasure_def]
    change Measure.map (coordProj T) (((PMF.uniformFintype _).toMeasure.prod _).fst) = _
    rw [Measure.fst_prod]; refine measure_eq_of_singleton_eq fun y ↦ ?_
    rw [Measure.map_apply_of_aemeasurable aem_disc (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      show coordProj T ⁻¹' {y} =
        ((Finset.univ.filter fun w ↦ coordProj T w = y : Finset _) : Set _) by ext w; simp,
      ← sum_measure_singleton, Finset.sum_filter]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply]
    have hce : ∀ w, coordProj T w = (eAll w).1 := fun w ↦ by
      ext ⟨⟨k, j⟩, hx⟩; simp [eAll, coordProj, Equiv.sumCompl_apply_inl]
    have hfib := eAll.sum_comp
      (fun p : (T → ZMod 2) × ({p : Fin K × Fin S.msgLen // p ∉ T} → ZMod 2) ↦
        if p.1 = y then (Fintype.card (Fin K → Fin S.msgLen → ZMod 2) : ℝ≥0∞)⁻¹ else 0)
    simp_rw [hce]; rw [hfib, Fintype.sum_prod_type]
    have hinner : ∀ a : T → ZMod 2,
        (∑ _ : {p : Fin K × Fin S.msgLen // p ∉ T} → ZMod 2,
          if a = y then (Fintype.card (Fin K → Fin S.msgLen → ZMod 2) : ℝ≥0∞)⁻¹ else 0) =
        if a = y then (Fintype.card ({p : Fin K × Fin S.msgLen // p ∉ T} → ZMod 2) : ℝ≥0∞) *
          (Fintype.card (Fin K → Fin S.msgLen → ZMod 2) : ℝ≥0∞)⁻¹ else 0 :=
      fun a ↦ by by_cases hya : a = y <;> simp [hya, nsmul_eq_mul]
    simp_rw [hinner]; rw [Finset.sum_ite_eq' Finset.univ y]; simp only [Finset.mem_univ, ↓reduceIte]
    have hcard_prod : Fintype.card (Fin K → Fin S.msgLen → ZMod 2) =
        Fintype.card (T → ZMod 2) * Fintype.card ({p : Fin K × Fin S.msgLen // p ∉ T} → ZMod 2) :=
      (Fintype.card_congr eAll).trans (Fintype.card_prod _ _)
    rw [hcard_prod, Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm ((Fintype.card (T → ZMod 2) : ℝ≥0∞)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
  let eT : (T → ZMod 2) ≃ (Fin T.card → ZMod 2) :=
    Equiv.piCongrLeft (fun _ ↦ ZMod 2) ((Fintype.equivFin T).trans (finCongr (Fintype.card_coe T)))
  let me : (T → ZMod 2) ≃ᵐ (Fin T.card → ZMod 2) :=
    ⟨eT, Measurable.of_discrete, Measurable.of_discrete⟩
  change InformationTheory.shannonEntropyRVReal (coordProj T ∘ Prod.fst) (baseMeasure S) / _ = _
  rw [← InformationTheory.shannonEntropyRVReal_comp_equiv me aem_disc]
  have hmap2 : (baseMeasure S).map (me ∘ (coordProj T ∘ Prod.fst)) =
      (PMF.uniformFintype (Fin T.card → ZMod 2)).toMeasure := by
    rw [← AEMeasurable.map_map_of_aemeasurable aem_disc aem_disc, hmap]
    change ((PMF.uniformFintype (T → ZMod 2)).toMeasure).map eT = _
    rw [pmf_toMeasure_map_equiv]; congr 1; refine PMF.ext fun y ↦ ?_
    rw [PMF.map_apply, tsum_eq_single (eT.symm y)]
    · simp [PMF.uniformFintype_apply, Fintype.card_congr eT]
    · intro x hx; have hne_y : eT x ≠ y := fun h ↦ hx (eT.eq_symm_apply.mpr h); simp [hne_y.symm]
  exact shannonEntropyRVReal_div_log_two_eq_of_uniform (me ∘ (coordProj T ∘ Prod.fst))
    (baseMeasure S) hmap2

/-- **Single-user cache-aided PIR converse for `K = 2` (Tandon 2017 bound)**: for any
`(2, Ku, N)` MuPIR scheme (with arbitrary finite cache alphabets, coded or uncoded) satisfying
decodability and database-wise privacy for a full-support demand distribution,
`R ≥ (1 - M / 2) * (1 + 1 / N)`. -/
theorem singleUser_converse_bound {Ku N : ℕ} (hKu : 1 ≤ Ku) (hN : 1 ≤ N)
    (S : PrivateRetrievalScheme 2 Ku N) (hL : 0 < S.msgLen)
    {M : ℝ} (hM : S.HasMemoryAtMost M) {demandPMF : PMF (Fin Ku → Fin 2)}
    (hsupp : ∀ θ, demandPMF θ ≠ 0) (hdec : S.IsDecodable demandPMF)
    (hpriv : S.IsPrivate demandPMF) :
    (1 - M / 2) * (1 + 1 / (N : ℝ)) ≤ S.load demandPMF := by
  let Ω₀ := (Fin 2 → Fin S.msgLen → ZMod 2) × S.QueryRand
  let P₀ := baseMeasure S; let u₀ : Fin Ku := ⟨0, hKu⟩
  let Z0 : Ω₀ → S.Cache u₀ := fun ω ↦ S.cacheFn u₀ ω.1
  let W0 : Ω₀ → (Fin S.msgLen → ZMod 2) := fun ω ↦ ω.1 0
  let W1 : Ω₀ → (Fin S.msgLen → ZMod 2) := fun ω ↦ ω.1 1
  have hb0 := singleUser_branch_bound S hsupp hdec hpriv u₀ 0 1 (by decide)
  have hb1 := singleUser_branch_bound S hsupp hdec hpriv u₀ 1 0 (by decide)
  have hsubadd_W : hcRV (fun ω ↦ (W0 ω, W1 ω)) Z0 P₀ ≤ hcRV W0 Z0 P₀ + hcRV W1 Z0 P₀ := by
    have hchain := InformationTheory.condEntropyRVReal_prod_left (P := P₀)
      (U := W0) (V := W1) (W := Z0) aem_disc aem_disc aem_disc
    have hred := InformationTheory.condEntropyRVReal_prod_right_le (P := P₀)
      (U := W0) (V := W1) (W := Z0) aem_disc aem_disc aem_disc
    dsimp only [hcRV]; linarith
  have hswap_W : hcRV (fun ω ↦ (W1 ω, W0 ω)) Z0 P₀ = hcRV (fun ω ↦ (W0 ω, W1 ω)) Z0 P₀ := by
    let e : (Fin S.msgLen → ZMod 2) × (Fin S.msgLen → ZMod 2) ≃ᵐ
        (Fin S.msgLen → ZMod 2) × (Fin S.msgLen → ZMod 2) := MeasurableEquiv.prodComm
    have heq : (fun ω ↦ (W1 ω, W0 ω)) = e ∘ fun ω ↦ (W0 ω, W1 ω) := rfl
    rw [heq]; exact InformationTheory.condEntropyRVReal_comp_equiv_left e aem_disc aem_disc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW_unif_bits : hRV (fun ω ↦ (W0 ω, W1 ω)) P₀ / Real.log 2 = 2 * S.msgLen := by
    have heq : hRV (fun ω ↦ (W0 ω, W1 ω)) P₀ =
        hRV (fun ω : Ω₀ ↦ coordProj Finset.univ ω.1) P₀ :=
      shannonEntropyRVReal_eq_of_mutual_factor
        ⟨fun f ↦ (fun j ↦ f ⟨(0, j), Finset.mem_univ _⟩, fun j ↦ f ⟨(1, j), Finset.mem_univ _⟩),
          Measurable.of_discrete, rfl⟩
        ⟨fun p x ↦ if x.1.1 = 0 then p.1 x.1.2 else p.2 x.1.2, Measurable.of_discrete,
          funext fun ω ↦ funext fun ⟨⟨i, _⟩, _⟩ ↦ by
            fin_cases i <;> simp [coordProj, W0, W1]⟩
    rw [heq, base_coordProj_entropy_eq_card]; simp [Nat.cast_mul]
  have hW_given_Z : hcRV (fun ω ↦ (W0 ω, W1 ω)) Z0 P₀ ≥ (2 - M) * S.msgLen * Real.log 2 := by
    have hchain := InformationTheory.shannonEntropyRVReal_prod_eq_right
      (P := P₀) (U := fun ω ↦ (W0 ω, W1 ω)) (V := Z0) aem_disc aem_disc
    have hcomp_fst : (fun ω ↦ (W0 ω, W1 ω)) = Prod.fst ∘ fun ω ↦ ((W0 ω, W1 ω), Z0 ω) := rfl
    have hW_le_joint :
        InformationTheory.shannonEntropyRVReal (fun ω ↦ (W0 ω, W1 ω)) P₀ ≤
          InformationTheory.shannonEntropyRVReal (fun ω ↦ ((W0 ω, W1 ω), Z0 ω)) P₀ := by
      rw [hcomp_fst]; exact InformationTheory.shannonEntropyRVReal_comp_le aem_disc measurable_fst
    have hZ_le := base_cache_entropy_le S hM u₀
    rw [div_le_iff₀ hlog2] at hZ_le; rw [div_eq_iff hlog2.ne'] at hW_unif_bits
    dsimp only [hRV, hcRV] at *
    linarith [show (2 - M) * (S.msgLen : ℝ) * Real.log 2 =
      2 * (S.msgLen : ℝ) * Real.log 2 - M * (S.msgLen : ℝ) * Real.log 2 by ring]
  have hcombined : 2 * (N : ℝ) * (S.downloadBits demandPMF * Real.log 2) ≥
      ((N : ℝ) + 1) * (2 - M) * S.msgLen * Real.log 2 := by
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hlin : 2 * (N : ℝ) * (S.downloadBits demandPMF * Real.log 2) ≥
        ((N : ℝ) - 1) * (hcRV W0 Z0 P₀ + hcRV W1 Z0 P₀) +
        2 * hcRV (fun ω ↦ (W0 ω, W1 ω)) Z0 P₀ := by linarith [hb0, hb1, hswap_W]
    nlinarith [hsubadd_W, hW_given_Z, hlin, hN_nonneg]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL_pos : (0 : ℝ) < (S.msgLen : ℝ) := by exact_mod_cast hL
  rw [PrivateRetrievalScheme.load_def, le_div_iff₀ hL_pos]
  have hdiv_log : 2 * (N : ℝ) * S.downloadBits demandPMF ≥ ((N : ℝ) + 1) * (2 - M) * S.msgLen :=
    (mul_le_mul_iff_of_pos_right hlog2).mp (by linarith)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  calc
    (1 - M / 2) * (1 + 1 / (N : ℝ)) * (S.msgLen : ℝ)
      = (((N : ℝ) + 1) * (2 - M) * (S.msgLen : ℝ)) / (2 * (N : ℝ)) := by field_simp
    _ ≤ (2 * (N : ℝ) * S.downloadBits demandPMF) / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right hdiv_log (by positivity)
    _ = S.downloadBits demandPMF := by field_simp

/-- Closure version of `singleUser_converse_bound` for general (coded or uncoded) prefetching. -/
theorem singleUser_converse_of_isGeneralAchievableFor {Ku N : ℕ} (hKu : 1 ≤ Ku) (hN : 1 ≤ N)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0) {M R : ℝ}
    (hach : IsGeneralAchievableFor 2 Ku N demandPMF M R) :
    (1 - M / 2) * (1 + 1 / (N : ℝ)) ≤ R := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [isGeneralAchievableFor_def] at hach
  obtain ⟨M', R', hM', hR', S, hL, hmem, hdec, hpriv, hload⟩ := hach ε hε
  have hconv := singleUser_converse_bound hKu hN S hL hmem hsupp hdec hpriv
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmono : (1 - M / 2) * (1 + 1 / (N : ℝ)) ≤ (1 - M' / 2) * (1 + 1 / (N : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Closure version of `singleUser_converse_bound` under `IsAchievableFor`. -/
theorem singleUser_converse_of_isAchievableFor {Ku N : ℕ} (hKu : 1 ≤ Ku) (hN : 1 ≤ N)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0) {M R : ℝ}
    (hach : IsAchievableFor 2 Ku N demandPMF M R) :
    (1 - M / 2) * (1 + 1 / (N : ℝ)) ≤ R :=
  singleUser_converse_of_isGeneralAchievableFor hKu hN hsupp hach.isGeneralAchievableFor

end SingleUserConverse

/-! ### 5. Uncoded-Prefetching Small-Memory Converse for `K = 2, Ku ∈ {2, 3}` (YMA 2018 Bound) -/

section UncodedSmallMemoryConverse

private def msgSlice (K L : ℕ) (k : Fin K) : Finset (Fin K × Fin L) :=
  ({k} : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin L))

private lemma card_msgSlice (K L : ℕ) (k : Fin K) : (msgSlice K L k).card = L := by simp [msgSlice]

private lemma card_msgSlice_sdiff {K L : ℕ} (k : Fin K) (T : Finset (Fin K × Fin L)) :
    (msgSlice K L k \ T).card = L - (T ∩ msgSlice K L k).card := by
  rw [Finset.card_sdiff, card_msgSlice]

private lemma base_entropy_eq_coordProj_of_factor {K Ku N : ℕ}
    (S : PrivateRetrievalScheme K Ku N) {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (X : (Fin K → Fin S.msgLen → ZMod 2) × S.QueryRand → α)
    (T : Finset (Fin K × Fin S.msgLen))
    (toProj : α → (T → ZMod 2)) (fromProj : (T → ZMod 2) → α)
    (h1 : ∀ ω, toProj (X ω) = coordProj T ω.1)
    (h2 : ∀ ω, fromProj (coordProj T ω.1) = X ω) :
    hRV X (baseMeasure S) = hRV (fun ω ↦ coordProj T ω.1) (baseMeasure S) :=
  shannonEntropyRVReal_eq_of_mutual_factor
    ⟨fromProj, Measurable.of_discrete, funext fun ω ↦ (h2 ω).symm⟩
    ⟨toProj, Measurable.of_discrete, funext fun ω ↦ (h1 ω).symm⟩

private lemma base_condEntropy_sub_eq_card_diff {K Ku N : ℕ}
    (S : PrivateRetrievalScheme K Ku N) {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (X : (Fin K → Fin S.msgLen → ZMod 2) × S.QueryRand → α)
    (Y : (Fin K → Fin S.msgLen → ZMod 2) × S.QueryRand → β)
    (T_base T_full : Finset (Fin K × Fin S.msgLen))
    (hY : hRV Y (baseMeasure S) = hRV (fun ω ↦ coordProj T_base ω.1) (baseMeasure S))
    (hXY : hRV (fun ω ↦ (X ω, Y ω)) (baseMeasure S) =
      hRV (fun ω ↦ coordProj T_full ω.1) (baseMeasure S)) :
    hcRV X Y (baseMeasure S) = ((T_full.card : ℝ) - (T_base.card : ℝ)) * Real.log 2 := by
  have hlog2 : (Real.log 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hchain := InformationTheory.shannonEntropyRVReal_prod_eq_right
    (P := baseMeasure S) (U := X) (V := Y) aem_disc aem_disc
  have h1 := base_coordProj_entropy_eq_card S T_base
  have h2 := base_coordProj_entropy_eq_card S T_full
  rw [div_eq_iff hlog2] at h1 h2; dsimp only [hRV, hcRV] at *; linarith

private lemma base_add_msgSlice_entropy_eq {K Ku N : ℕ}
    (S : PrivateRetrievalScheme K Ku N) {β : Type*}
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (k : Fin K) (Y : (Fin K → Fin S.msgLen → ZMod 2) × S.QueryRand → β)
    (T : Finset (Fin K × Fin S.msgLen))
    (toY : β → (T → ZMod 2)) (fromY : (T → ZMod 2) → β)
    (h1 : ∀ ω, toY (Y ω) = coordProj T ω.1) (h2 : ∀ ω, fromY (coordProj T ω.1) = Y ω) :
    hRV (fun ω ↦ (ω.1 k, Y ω)) (baseMeasure S) =
      hRV (fun ω ↦ coordProj (msgSlice K S.msgLen k ∪ T) ω.1) (baseMeasure S) := by
  let U := msgSlice K S.msgLen k ∪ T
  refine base_entropy_eq_coordProj_of_factor S (fun ω ↦ (ω.1 k, Y ω)) U
    (fun p x ↦ if hx : x.1 ∈ msgSlice K S.msgLen k then p.1 x.1.2
      else toY p.2 ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩)
    (fun f ↦ (fun j ↦ f ⟨(k, j), Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨by simp, by simp⟩)⟩,
      fromY fun x ↦ f ⟨x.1, Finset.mem_union_right _ x.2⟩))
    (fun ω ↦ funext fun x ↦ by
      dsimp; split_ifs with hx
      · simp only [msgSlice, Finset.mem_product, Finset.mem_singleton] at hx; simp [coordProj, hx.1]
      · exact congrFun (h1 ω) _)
    (fun ω ↦ Prod.ext rfl (h2 ω))

private lemma base_msgSlice_condEntropy_eq {K Ku N : ℕ}
    (S : PrivateRetrievalScheme K Ku N) {β : Type*}
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (k : Fin K) (Y : (Fin K → Fin S.msgLen → ZMod 2) × S.QueryRand → β)
    (T : Finset (Fin K × Fin S.msgLen))
    (toY : β → (T → ZMod 2)) (fromY : (T → ZMod 2) → β)
    (h1 : ∀ ω, toY (Y ω) = coordProj T ω.1) (h2 : ∀ ω, fromY (coordProj T ω.1) = Y ω) :
    hcRV (fun ω ↦ ω.1 k) Y (baseMeasure S) =
      ((S.msgLen : ℝ) - ((T ∩ msgSlice K S.msgLen k).card : ℝ)) * Real.log 2 := by
  have hY := base_entropy_eq_coordProj_of_factor S Y T toY fromY h1 h2
  have hXY := base_add_msgSlice_entropy_eq S k Y T toY fromY h1 h2
  rw [base_condEntropy_sub_eq_card_diff S (fun ω ↦ ω.1 k) Y T _ hY hXY]; congr 1
  have hdiff : ((msgSlice K S.msgLen k ∪ T).card : ℝ) - (T.card : ℝ) =
      (((msgSlice K S.msgLen k ∪ T) \ T).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset Finset.subset_union_right,
      Nat.cast_sub (Finset.card_le_card Finset.subset_union_right)]
  have hsdiff : (msgSlice K S.msgLen k ∪ T) \ T = msgSlice K S.msgLen k \ T := by ext x; simp
  have hle_L : (T ∩ msgSlice K S.msgLen k).card ≤ S.msgLen :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_msgSlice K S.msgLen k)
  rw [hdiff, hsdiff, card_msgSlice_sdiff, Nat.cast_sub hle_L]

private lemma uncoded_pair_demand_bound {Ku N : ℕ}
    (S : PrivateRetrievalScheme 2 Ku N) {demandPMF : PMF (Fin Ku → Fin 2)}
    (hdec : S.IsDecodable demandPMF) (coords : Fin Ku → Finset (Fin 2 × Fin S.msgLen))
    (eCache : ∀ u : Fin Ku, S.Cache u ≃ (coords u → ZMod 2))
    (hCache : ∀ u w (x : coords u), eCache u (S.cacheFn u w) x = w x.1.1 x.1.2)
    {u v : Fin Ku} {θ : Fin Ku → Fin 2} (hθ : demandPMF θ ≠ 0)
    (k₀ k₁ : Fin 2) (hne : k₀ ≠ k₁) (hu : θ u = k₀) (hv : θ v = k₁) :
    fixedDemandDownloadBits S θ ≥
      2 * (S.msgLen : ℝ) - ((coords u ∩ msgSlice 2 S.msgLen k₀).card : ℝ) -
        (((coords u ∪ coords v) ∩ msgSlice 2 S.msgLen k₁).card : ℝ) := by
  let Ω₀ := (Fin 2 → Fin S.msgLen → ZMod 2) × S.QueryRand; let P₀ := baseMeasure S
  let A : Ω₀ → ∀ n, S.Answer n := fun ω n ↦ S.answerFn n (S.queryFn θ ω.2 n) ω.1
  let Q : Ω₀ → ∀ n, S.Query n := fun ω ↦ S.queryFn θ ω.2
  let Zu : Ω₀ → S.Cache u := fun ω ↦ S.cacheFn u ω.1
  let Zv : Ω₀ → S.Cache v := fun ω ↦ S.cacheFn v ω.1
  let W0 : Ω₀ → (Fin S.msgLen → ZMod 2) := fun ω ↦ ω.1 k₀
  let W1 : Ω₀ → (Fin S.msgLen → ZMod 2) := fun ω ↦ ω.1 k₁
  have hdec_u : hcRV W0 (fun ω ↦ (A ω, (Q ω, Zu ω))) P₀ = 0 := by
    have h0 := base_condEntropy_desired_eq_zero S hdec hθ u
    have hW0 : (fun ω : Ω₀ ↦ ω.1 (θ u)) = W0 := by funext ω; simp [W0, hu]
    rw [hW0] at h0
    rw [condEntropyRVReal_eq_of_mutual_factor W0
      (V₁ := fun ω ↦ (A ω, (Q ω, Zu ω))) (V₂ := fun ω ↦ (Q ω, A ω, Zu ω))
      ⟨fun x ↦ (x.2.1, (x.1, x.2.2)), Measurable.of_discrete, rfl⟩
      ⟨fun x ↦ (x.2.1, x.1, x.2.2), Measurable.of_discrete, rfl⟩]; exact h0
  have hdec_v : hcRV W1 (fun ω ↦ (A ω, (Zv ω, (W0 ω, (Q ω, Zu ω))))) P₀ = 0 := by
    refine le_antisymm ?_ (InformationTheory.condEntropyRVReal_nonneg _ _ _)
    have h0 := base_condEntropy_desired_eq_zero S hdec hθ v
    have hW1 : (fun ω : Ω₀ ↦ ω.1 (θ v)) = W1 := by funext ω; simp [W1, hv]
    rw [hW1] at h0; rw [← h0]
    exact condEntropyRVReal_le_of_factor _ _ _ (fun x ↦ (x.2.2.2.1, x.1, x.2.1)) rfl
  have hind_Q_all : Q ⟂ᵢ[P₀] (fun ω ↦ (W1 ω, (Zv ω, (W0 ω, Zu ω)))) := by
    dsimp only [P₀]; rw [baseMeasure_def]
    exact (prod_snd_indepFun_fst _ _).comp (Measurable.of_discrete (f := S.queryFn θ))
      (Measurable.of_discrete (f := fun w : Fin 2 → Fin S.msgLen → ZMod 2 ↦
        (w k₁, (S.cacheFn v w, (w k₀, S.cacheFn u w)))))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD_ge_A : hRV A P₀ ≤ fixedDemandDownloadBits S θ * Real.log 2 := by
    dsimp only [hRV]; rw [fixedDemandDownloadBits_def, div_mul_cancel₀ _ hlog2.ne',
      InformationTheory.shannonEntropyRVReal_pi_fin (fun _ ↦ aem_disc)]
    exact Finset.sum_le_sum fun _ _ ↦
      InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal aem_disc aem_disc
  have hA_ge_cond := InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal
    (P := P₀) (U := A) (V := fun ω ↦ (Q ω, Zu ω)) aem_disc aem_disc
  have hstep1 := condEntropyRVReal_eq_add_of_zero W0 A (fun ω ↦ (Q ω, Zu ω)) hdec_u
  have hstep1_ind : hcRV W0 (fun ω ↦ (Q ω, Zu ω)) P₀ = hcRV W0 Zu P₀ :=
    condEntropyRVReal_drop_indep _ _ _
      (hind_Q_all.comp measurable_id
        (Measurable.of_discrete (f := fun x : _ × _ × _ × _ ↦ (x.2.2.1, x.2.2.2))))
  have hstep2 := InformationTheory.condEntropyRVReal_prod_right_le
    (P := P₀) (U := A) (V := Zv) (W := fun ω ↦ (W0 ω, (Q ω, Zu ω))) aem_disc aem_disc aem_disc
  have hstep3 := condEntropyRVReal_eq_add_of_zero W1 A
    (fun ω ↦ (Zv ω, (W0 ω, (Q ω, Zu ω)))) hdec_v
  have hstep3_nn : 0 ≤ hcRV A (fun ω ↦ (W1 ω, (Zv ω, (W0 ω, (Q ω, Zu ω))))) P₀ :=
    InformationTheory.condEntropyRVReal_nonneg _ _ _
  have hstep3_ind : hcRV W1 (fun ω ↦ (Zv ω, (W0 ω, (Q ω, Zu ω)))) P₀ =
      hcRV W1 (fun ω ↦ (Zv ω, (W0 ω, Zu ω))) P₀ := by
    rw [condEntropyRVReal_eq_of_mutual_factor W1
      (V₁ := fun ω ↦ (Zv ω, (W0 ω, (Q ω, Zu ω)))) (V₂ := fun ω ↦ (Q ω, (Zv ω, (W0 ω, Zu ω))))
      ⟨fun x ↦ (x.2.1, (x.2.2.1, (x.1, x.2.2.2))), Measurable.of_discrete, rfl⟩
      ⟨fun x ↦ (x.2.2.1, (x.1, (x.2.1, x.2.2.2))), Measurable.of_discrete, rfl⟩]
    exact condEntropyRVReal_drop_indep _ _ _ hind_Q_all
  have hcache_rec : ∀ (w : Fin 2 → Fin S.msgLen → ZMod 2) (u' : Fin Ku),
      (eCache u').symm (coordProj (coords u') w) = S.cacheFn u' w := fun w u' ↦
    (eCache u').injective ((eCache u').apply_symm_apply _ |>.trans
      (funext fun x ↦ (hCache u' w x).symm))
  have hHW0_val : hcRV W0 Zu P₀ =
      ((S.msgLen : ℝ) - ((coords u ∩ msgSlice 2 S.msgLen k₀).card : ℝ)) * Real.log 2 :=
    base_msgSlice_condEntropy_eq S k₀ Zu (coords u) (eCache u) (eCache u).symm
      (fun ω ↦ funext fun x ↦ hCache u ω.1 x) (fun ω ↦ hcache_rec ω.1 u)
  have hHW1_val : hcRV W1 (fun ω ↦ (Zv ω, (W0 ω, Zu ω))) P₀ =
      ((S.msgLen : ℝ) - (((coords u ∪ coords v) ∩ msgSlice 2 S.msgLen k₁).card : ℝ)) *
        Real.log 2 := by
    let T_base := msgSlice 2 S.msgLen k₀ ∪ (coords u ∪ coords v)
    have hval := base_msgSlice_condEntropy_eq S k₁ (fun ω ↦ (Zv ω, (W0 ω, Zu ω))) T_base
      (fun p x ↦ if hx0 : x.1 ∈ msgSlice 2 S.msgLen k₀ then p.2.1 x.1.2
        else if hxu : x.1 ∈ coords u then eCache u p.2.2 ⟨x.1, hxu⟩
        else eCache v p.1 ⟨x.1,
          (Finset.mem_union.mp ((Finset.mem_union.mp x.2).resolve_left hx0)).resolve_left hxu⟩)
      (fun f ↦ ((eCache v).symm fun x ↦ f ⟨x.1, Finset.mem_union_right _
          (Finset.mem_union_right _ x.2)⟩,
        (fun j ↦ f ⟨(k₀, j), Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨by simp, by simp⟩)⟩,
          (eCache u).symm fun x ↦ f ⟨x.1, Finset.mem_union_right _
            (Finset.mem_union_left _ x.2)⟩)))
      (fun ω ↦ funext fun x ↦ by
        dsimp; split_ifs with hx0 hxu
        · simp only [msgSlice, Finset.mem_product, Finset.mem_singleton] at hx0
          simp [coordProj, W0, hx0.1]
        · exact hCache u ω.1 _
        · exact hCache v ω.1 _)
      (fun ω ↦ Prod.ext (hcache_rec ω.1 v) (Prod.ext rfl (hcache_rec ω.1 u)))
    have hdisj : Disjoint (msgSlice 2 S.msgLen k₀) (msgSlice 2 S.msgLen k₁) := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      simp only [msgSlice, Finset.mem_product, Finset.mem_singleton] at hx0 hx1
      exact hne (hx0.1.symm.trans hx1.1)
    have hinter_set : T_base ∩ msgSlice 2 S.msgLen k₁ =
        (coords u ∪ coords v) ∩ msgSlice 2 S.msgLen k₁ := by
      ext x; simp only [T_base, Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hx1⟩ ↦ hx.elim (fun hx0 ↦ absurd hx1 (Finset.disjoint_left.mp hdisj hx0))
        (fun hxuv ↦ ⟨hxuv, hx1⟩), fun ⟨hxuv, hx1⟩ ↦ ⟨Or.inr hxuv, hx1⟩⟩
    rwa [hinter_set] at hval
  have hsum_log :
      (2 * (S.msgLen : ℝ) - ((coords u ∩ msgSlice 2 S.msgLen k₀).card : ℝ) -
        (((coords u ∪ coords v) ∩ msgSlice 2 S.msgLen k₁).card : ℝ)) * Real.log 2 ≤
      fixedDemandDownloadBits S θ * Real.log 2 := by
    have hrhs :
        (2 * (S.msgLen : ℝ) - ((coords u ∩ msgSlice 2 S.msgLen k₀).card : ℝ) -
          (((coords u ∪ coords v) ∩ msgSlice 2 S.msgLen k₁).card : ℝ)) * Real.log 2 =
        ((S.msgLen : ℝ) - ((coords u ∩ msgSlice 2 S.msgLen k₀).card : ℝ)) * Real.log 2 +
        ((S.msgLen : ℝ) - (((coords u ∪ coords v) ∩ msgSlice 2 S.msgLen k₁).card : ℝ)) *
          Real.log 2 := by ring
    dsimp only [hRV, hcRV] at *; linarith
  exact (mul_le_mul_iff_of_pos_right hlog2).mp hsum_log

/-- **Fixed-demand uncoded-prefetching small-memory converse for `K = 2, Ku ∈ {2, 3}` (YMA 2018
caching bound, no privacy assumed)**: for any decodable uncoded-prefetching scheme with cache
capacity `M`, there exists a demand vector `θ` with `fixedDemandDownloadBits S θ / S.msgLen ≥
2 - (3 / 2) * M`. -/
theorem uncoded_small_memory_caching_converse {Ku N : ℕ} (hKu : Ku = 2 ∨ Ku = 3)
    (S : PrivateRetrievalScheme 2 Ku N) (hL : 0 < S.msgLen)
    (hunc : S.IsUncodedPrefetching) {M : ℝ} (hM : S.HasMemoryAtMost M)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0)
    (hdec : S.IsDecodable demandPMF) :
    ∃ θ : Fin Ku → Fin 2, 2 - (3 / 2 : ℝ) * M ≤ fixedDemandDownloadBits S θ / S.msgLen := by
  classical
  rw [PrivateRetrievalScheme.isUncodedPrefetching_def] at hunc
  rw [PrivateRetrievalScheme.hasMemoryAtMost_def] at hM
  choose coords eCache hCache using hunc
  have hcard_le_ML : ∀ u : Fin Ku, ((coords u).card : ℝ) ≤ M * (S.msgLen : ℝ) := fun u ↦ by
    have hcard_eq : (Fintype.card (S.Cache u) : ℝ) = (2 : ℝ) ^ ((coords u).card : ℝ) := by
      rw [Fintype.card_congr (eCache u), Fintype.card_fun, Fintype.card_coe, ZMod.card,
        Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have hlog := Real.log_le_log (by positivity) (hcard_eq ▸ hM u)
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    exact (mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num))).mp hlog
  let u : Fin Ku := ⟨0, by omega⟩; let v : Fin Ku := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  let θ₀₁ : Fin Ku → Fin 2 := fun i ↦ if i = u then 0 else 1
  let θ₁₀ : Fin Ku → Fin 2 := fun i ↦ if i = u then 1 else 0
  have hb1 := uncoded_pair_demand_bound S hdec coords eCache hCache (u := u) (v := v) (θ := θ₀₁)
    (hsupp θ₀₁) 0 1 (by decide) (by simp [θ₀₁]) (by simp [θ₀₁, huv.symm])
  have hb2 := uncoded_pair_demand_bound S hdec coords eCache hCache (u := u) (v := v) (θ := θ₁₀)
    (hsupp θ₁₀) 1 0 (by decide) (by simp [θ₁₀]) (by simp [θ₁₀, huv.symm])
  have hb3 := uncoded_pair_demand_bound S hdec coords eCache hCache (u := v) (v := u) (θ := θ₁₀)
    (hsupp θ₁₀) 0 1 (by decide) (by simp [θ₁₀, huv.symm]) (by simp [θ₁₀])
  have hb4 := uncoded_pair_demand_bound S hdec coords eCache hCache (u := v) (v := u) (θ := θ₀₁)
    (hsupp θ₀₁) 1 0 (by decide) (by simp [θ₀₁, huv.symm]) (by simp [θ₀₁])
  have hsplit_card : ∀ w : Fin Ku,
      ((coords w ∩ msgSlice 2 S.msgLen 0).card : ℝ) +
        ((coords w ∩ msgSlice 2 S.msgLen 1).card : ℝ) = ((coords w).card : ℝ) := fun w ↦ by
    have hdisj :
        Disjoint (coords w ∩ msgSlice 2 S.msgLen 0) (coords w ∩ msgSlice 2 S.msgLen 1) := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      simp only [Finset.mem_inter, msgSlice, Finset.mem_product, Finset.mem_singleton] at hx0 hx1
      exact absurd (hx0.2.1.symm.trans hx1.2.1) (by decide)
    have hunion : (coords w ∩ msgSlice 2 S.msgLen 0) ∪ (coords w ∩ msgSlice 2 S.msgLen 1) =
        coords w := by
      ext ⟨k, j⟩; simp only [Finset.mem_union, Finset.mem_inter, msgSlice, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_univ, and_true]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
      fin_cases k
      · exact Or.inl ⟨hx, rfl⟩
      · exact Or.inr ⟨hx, rfl⟩
    have hnat := Finset.card_union_of_disjoint hdisj; rw [hunion] at hnat; exact_mod_cast hnat.symm
  have hunion_le : ∀ (a b : Fin Ku) (k : Fin 2),
      (((coords a ∪ coords b) ∩ msgSlice 2 S.msgLen k).card : ℝ) ≤
        ((coords a ∩ msgSlice 2 S.msgLen k).card : ℝ) +
        ((coords b ∩ msgSlice 2 S.msgLen k).card : ℝ) := fun a b k ↦ by
    have hnat : ((coords a ∪ coords b) ∩ msgSlice 2 S.msgLen k).card ≤
        (coords a ∩ msgSlice 2 S.msgLen k).card + (coords b ∩ msgSlice 2 S.msgLen k).card := by
      rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le _ _
    exact_mod_cast hnat
  have hu1 := hunion_le u v 1; have hu0 := hunion_le u v 0
  have hv1 := hunion_le v u 1; have hv0 := hunion_le v u 0
  have hsu := hsplit_card u; have hsv := hsplit_card v
  have hcu := hcard_le_ML u; have hcv := hcard_le_ML v
  have hL_pos : (0 : ℝ) < (S.msgLen : ℝ) := by exact_mod_cast hL
  rcases le_total (fixedDemandDownloadBits S θ₀₁) (fixedDemandDownloadBits S θ₁₀) with hle | hle
  · refine ⟨θ₁₀, ?_⟩; rw [le_div_iff₀ hL_pos]; linarith
  · refine ⟨θ₀₁, ?_⟩; rw [le_div_iff₀ hL_pos]; linarith

/-- **Uncoded-prefetching small-memory converse for `K = 2, Ku ∈ {2, 3}`**: for any
uncoded-prefetching MuPIR scheme satisfying decodability and database-wise privacy on a
full-support demand distribution, `S.load demandPMF ≥ 2 - (3 / 2) * M`. -/
theorem uncoded_small_memory_converse_bound {Ku N : ℕ} (hKu : Ku = 2 ∨ Ku = 3)
    (S : PrivateRetrievalScheme 2 Ku N) (hL : 0 < S.msgLen)
    (hunc : S.IsUncodedPrefetching) {M : ℝ} (hM : S.HasMemoryAtMost M)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0)
    (hdec : S.IsDecodable demandPMF) (hpriv : S.IsPrivate demandPMF) :
    2 - (3 / 2 : ℝ) * M ≤ S.load demandPMF := by
  obtain ⟨θ, hθ_bound⟩ := uncoded_small_memory_caching_converse hKu S hL hunc hM hsupp hdec
  rw [PrivateRetrievalScheme.load_def,
    ← fixedDemandDownloadBits_eq_downloadBits_of_isPrivate S hpriv (hsupp θ)]
  exact hθ_bound

/-- Closure version of `uncoded_small_memory_converse_bound` under `IsAchievableFor`. -/
theorem uncoded_small_memory_converse_of_isAchievableFor {Ku N : ℕ} (hKu : Ku = 2 ∨ Ku = 3)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0) {M R : ℝ}
    (hach : IsAchievableFor 2 Ku N demandPMF M R) :
    2 - (3 / 2 : ℝ) * M ≤ R := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [isAchievableFor_def] at hach; obtain ⟨M', R', hM', hR', hex⟩ := hach ε hε
  rw [isExactAchievableFor_def] at hex
  obtain ⟨S, hL, hunc, hmem, hdec, hpriv, hload⟩ := hex
  have hconv := uncoded_small_memory_converse_bound hKu S hL hunc hmem hsupp hdec hpriv
  linarith

end UncodedSmallMemoryConverse

end Papers.arxiv_2102_01643
