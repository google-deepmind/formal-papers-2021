module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Krzysztof W. Leśniewski,
   Krzysztof E. Rutkowski, "Abadie condition for infinite programming problems under Relaxed
   Constant Rank Constraint Qualification Plus", arXiv:2112.07460v5,
   https://arxiv.org/abs/2112.07460. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07460.SubsetCoeffSpace
public import TauCeti.Analysis.Normed.Module.Bases.Reflexive
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Nth

/-!
# Unified Subset Schauder Bases (`arXiv:2112.07460v5`, §3)

This module develops the unified `J₂`-indexed subset basis API (`J₂ : Set ℕ` empty, finite, or
infinite) underlying the Constant Rank Condition (`CRC`) and Constant Rank Condition Plus (`CRC+`)
in Bednarczuk–Leśniewski–Rutkowski (`arXiv:2112.07460v5`, Section 3):

1. **Unified subset basis (`IsSubsetBasis`)**:
   unique conditional-series expansion `∑_{n ∈ J₂} a_n w_n = z` on a subspace `W ≤ Z`, continuous
   biorthogonal functionals `IsSubsetBasis.coord`, and bridges to `W = ⊥` (`J₂ = ∅`),
   `Module.Basis J₂ ℝ W` (`J₂.Finite`), and `SchauderBasis ℝ W` (`J₂.Infinite`).
2. **Shrinking, boundedly-complete, and Besselian qualifiers**:
   `IsSubsetShrinking`, `IsSubsetBoundedlyComplete`, `IsSubsetBesselian`, uniform James's
   reflexivity theorem (`IsSubsetBasis.reflexive_iff`), and continuous `ℓ^2(J₂, ℝ)` analysis /
   dual-synthesis operators (`analysisCLM`, `dualSynthesisCLM`).

## Main declarations

- `Papers.«arxiv-2112.07460».closedFamilySpan`, `Papers.«arxiv-2112.07460».IsSubsetBasis`,
  `Papers.«arxiv-2112.07460».IsSubsetBasis.coord`,
  `Papers.«arxiv-2112.07460».IsSubsetBasis.reflexive_iff`.
- `Papers.«arxiv-2112.07460».IsSubsetShrinking`,
  `Papers.«arxiv-2112.07460».IsSubsetBoundedlyComplete`,
  `Papers.«arxiv-2112.07460».IsSubsetBesselian`,
  `Papers.«arxiv-2112.07460».IsSubsetBesselian.analysisCLM`,
  `Papers.«arxiv-2112.07460».IsSubsetBesselian.dualSynthesisCLM`.

## Source correspondence

Anchored to `atricle_arxiv.tex` (`arXiv:2112.07460v5`):
- `\label{definition:crc}` & `\label{definition:crcplus}` (L943–1088): `IsSubsetBasis`,
  `IsSubsetShrinking`, `IsSubsetBoundedlyComplete`, `IsSubsetBesselian`.
- Remark 3.6(3–5) (L1086–1088): `IsSubsetBasis.isSubsetShrinking_of_finite`,
  `IsSubsetBasis.isSubsetBoundedlyComplete_of_finite`, `IsSubsetBasis.isSubsetBesselian_of_finite`.

-/

@[expose] public section

namespace Papers.arxiv_2112_07460

noncomputable section

open Filter Function Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal NormedSpace.SeriesCoeffSpace Topology lp

/-! ### 1. Closed Family Span and Unified Subset Basis (`IsSubsetBasis`) -/

section SubsetBasis

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Closed linear span `spanc{w_i | i ∈ J}` of an indexed subset `J ⊆ ℕ` in `Z`. -/
def closedFamilySpan (w : ℕ → Z) (J : Set ℕ) : Submodule ℝ Z :=
  (Submodule.span ℝ (w '' J)).topologicalClosure

theorem isClosed_closedFamilySpan (w : ℕ → Z) (J : Set ℕ) :
    IsClosed (closedFamilySpan w J : Set Z) :=
  Submodule.isClosed_topologicalClosure _

theorem mem_closedFamilySpan_of_mem (w : ℕ → Z) {J : Set ℕ} {i : ℕ} (hi : i ∈ J) :
    w i ∈ closedFamilySpan w J :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem closedFamilySpan_mono (w : ℕ → Z) {J₁ J₂ : Set ℕ} (hJ : J₂ ⊆ J₁) :
    closedFamilySpan w J₂ ≤ closedFamilySpan w J₁ :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (image_mono hJ))

@[simp]
theorem closedFamilySpan_empty (w : ℕ → Z) : closedFamilySpan w ∅ = ⊥ := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_ ?_) bot_le <;> simp

/-- Two continuous linear functionals on `closedFamilySpan w J` agreeing on `w i` (`i ∈ J`) are
equal. -/
theorem ext_on_closedFamilySpan {w : ℕ → Z} {J : Set ℕ}
    {φ₁ φ₂ : StrongDual ℝ (closedFamilySpan w J)}
    (h : ∀ i : J, φ₁ ⟨w i.1, mem_closedFamilySpan_of_mem w i.2⟩ =
      φ₂ ⟨w i.1, mem_closedFamilySpan_of_mem w i.2⟩) :
    φ₁ = φ₂ := by
  ext z
  let S₀ : Submodule ℝ Z := Submodule.span ℝ (w '' J)
  let Ssub : Set (closedFamilySpan w J) := {u | (u : Z) ∈ S₀}
  have hsub : Ssub ⊆ {u | φ₁ u = φ₂ u} := by
    intro u hu
    let K : Submodule ℝ (closedFamilySpan w J) := LinearMap.ker (φ₁ - φ₂).toLinearMap
    have hK : S₀ ≤ Submodule.map (closedFamilySpan w J).subtype K := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨⟨w i, mem_closedFamilySpan_of_mem w hi⟩, ?_, rfl⟩
      simp [K, h ⟨i, hi⟩]
    obtain ⟨v, hv, hvu⟩ := hK hu
    have huv : v = u := Subtype.ext hvu
    simpa [K, sub_eq_zero, huv] using hv
  have himg : (Subtype.val : closedFamilySpan w J → Z) '' Ssub = (S₀ : Set Z) := by
    ext x; simp only [Ssub, mem_image, SetLike.mem_coe]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu,
      fun hx ↦ ⟨⟨x, Submodule.le_topologicalClosure S₀ hx⟩, hx, rfl⟩⟩
  have hz_cl : z ∈ closure Ssub := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    change (z : Z) ∈ closure ((Subtype.val : closedFamilySpan w J → Z) '' Ssub)
    rw [himg]
    exact z.2
  exact closure_minimal hsub (isClosed_eq φ₁.continuous φ₂.continuous) hz_cl

/-- **Unified Subset Schauder Basis**: `(w_i)_{i ∈ J₂}` forms a basis of `W ≤ Z` (`J₂ : Set ℕ`
empty, finite, or infinite) if `w_i ∈ W` for `i ∈ J₂` and every `z ∈ W` admits a unique scalar
family `a : J₂ → ℝ` such that `∑_{n ∈ J₂} a_n w_n = z` conditionally in `Z`. -/
def IsSubsetBasis (w : ℕ → Z) (J₂ : Set ℕ) (W : Submodule ℝ Z) : Prop :=
  (∀ i ∈ J₂, w i ∈ W) ∧
  ∀ z : W, ∃! a : J₂ → ℝ,
    HasSum (fun n : ℕ ↦ zeroExtend J₂ a n • w n) (z : Z) (SummationFilter.conditional ℕ)

namespace IsSubsetBasis

variable {w : ℕ → Z} {J₂ : Set ℕ} {W : Submodule ℝ Z}

theorem mem_submodule (hB : IsSubsetBasis w J₂ W) {i : ℕ} (hi : i ∈ J₂) : w i ∈ W :=
  hB.1 i hi

theorem ne_zero (hB : IsSubsetBasis w J₂ W) {i : ℕ} (hi : i ∈ J₂) : w i ≠ 0 := by
  intro hw0
  obtain ⟨_, _, huniq⟩ := hB.2 0
  have h0 : HasSum (fun n ↦ zeroExtend J₂ (0 : J₂ → ℝ) n • w n) (0 : Z)
      (SummationFilter.conditional ℕ) := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    simp [Function.comp_def]
  let δ : J₂ → ℝ := by classical exact Pi.single ⟨i, hi⟩ 1
  have hδ : HasSum (fun n ↦ zeroExtend J₂ δ n • w n) (0 : Z)
      (SummationFilter.conditional ℕ) := by
    have heq : (fun n ↦ zeroExtend J₂ δ n • w n) = 0 := by
      ext n; classical
      by_cases hn : n = i
      · subst hn; simp [hw0]
      · by_cases hnJ : n ∈ J₂
        · have hne : (⟨n, hnJ⟩ : J₂) ≠ ⟨i, hi⟩ := fun h ↦ hn (congrArg Subtype.val h)
          simp [δ, hnJ, Pi.single_eq_of_ne hne]
        · simp [hnJ]
    rw [heq, HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    simp [Function.comp_def]
  have heq := congrFun (huniq δ hδ |>.trans (huniq 0 h0).symm) ⟨i, hi⟩
  classical
  simp [δ] at heq

/-- If `W` is closed in `Z` and `(w_i)_{i ∈ J₂}` is a subset basis of `W`, then
`W = closedFamilySpan w J₂`. -/
theorem eq_closedFamilySpan (hB : IsSubsetBasis w J₂ W) (hW : IsClosed (W : Set Z)) :
    W = closedFamilySpan w J₂ := by
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨a, ha, -⟩ := hB.2 ⟨z, hz⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at ha
    refine mem_closure_of_tendsto ha (Eventually.of_forall fun N ↦ Submodule.sum_mem _ fun n _ ↦ ?_)
    by_cases hn : n ∈ J₂
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
    · simp [hn]
  · refine Submodule.topologicalClosure_minimal _ ?_ hW
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hB.mem_submodule hi

theorem ext_strongDual (hB : IsSubsetBasis w J₂ W) (_hW : IsClosed (W : Set Z))
    {φ₁ φ₂ : StrongDual ℝ W}
    (h : ∀ i : J₂, φ₁ ⟨w i.1, hB.mem_submodule i.2⟩ = φ₂ ⟨w i.1, hB.mem_submodule i.2⟩) :
    φ₁ = φ₂ := by
  classical
  ext z
  obtain ⟨a, ha, -⟩ := hB.2 z
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at ha
  simp only [Function.comp_def] at ha
  let termW : ℕ → W := fun n ↦
    if hn : n ∈ J₂ then a ⟨n, hn⟩ • (⟨w n, hB.mem_submodule hn⟩ : W) else 0
  have hterm : ∀ n : ℕ, (termW n : Z) = zeroExtend J₂ a n • w n := fun n ↦ by
    dsimp [termW]; split_ifs with hn <;> simp [hn]
  have htW : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, termW n) atTop (𝓝 z) := by
    rw [tendsto_subtype_rng]
    exact ha.congr fun N ↦ by simp [hterm]
  have h1 := (φ₁.continuous.tendsto z).comp htW
  have h2 := (φ₂.continuous.tendsto z).comp htW
  have heq : (⇑φ₁ ∘ fun N : ℕ ↦ ∑ n ∈ Finset.range N, termW n) =
      (⇑φ₂ ∘ fun N : ℕ ↦ ∑ n ∈ Finset.range N, termW n) := by
    ext N; simp only [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n ∈ J₂
    · have ht : termW n = a ⟨n, hn⟩ • (⟨w n, hB.mem_submodule hn⟩ : W) := by
        simp only [termW, hn, ↓reduceDIte]
      rw [ht, map_smul, map_smul, h ⟨n, hn⟩]
    · have ht : termW n = 0 := by simp only [termW, hn, ↓reduceDIte]
      rw [ht, map_zero, map_zero]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Modified everywhere-nonzero sequence in `W` coinciding with `w` on `J₂`. -/
def modSeq (hB : IsSubsetBasis w J₂ W) (i₀ : J₂) (n : ℕ) : W := by
  classical
  exact if hn : n ∈ J₂ then ⟨w n, hB.mem_submodule hn⟩ else ⟨w i₀.1, hB.mem_submodule i₀.2⟩

lemma modSeq_ne_zero (hB : IsSubsetBasis w J₂ W) (i₀ : J₂) (n : ℕ) :
    hB.modSeq i₀ n ≠ 0 := by
  classical
  dsimp [modSeq]; split_ifs with hn
  · exact fun h ↦ hB.ne_zero hn (congrArg Subtype.val h)
  · exact fun h ↦ hB.ne_zero i₀.2 (congrArg Subtype.val h)

lemma zeroExtend_smul_modSeq_coe (hB : IsSubsetBasis w J₂ W) (i₀ : J₂) (a : J₂ → ℝ) (n : ℕ) :
    ((zeroExtend J₂ a n • hB.modSeq i₀ n : W) : Z) = zeroExtend J₂ a n • w n := by
  classical
  by_cases hn : n ∈ J₂ <;> simp [modSeq, hn]

lemma hasSum_modSeq_iff (hB : IsSubsetBasis w J₂ W) (i₀ : J₂) (a : J₂ → ℝ) (z : W) :
    HasSum (fun n ↦ zeroExtend J₂ a n • hB.modSeq i₀ n) z (SummationFilter.conditional ℕ) ↔
      HasSum (fun n ↦ zeroExtend J₂ a n • w n) (z : Z) (SummationFilter.conditional ℕ) := by
  simp only [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff,
    Function.comp_def]
  rw [tendsto_subtype_rng]
  refine tendsto_congr fun N ↦ ?_
  rw [Submodule.coe_sum]
  exact Finset.sum_congr rfl fun n _ ↦ hB.zeroExtend_smul_modSeq_coe i₀ a n

section Complete

variable [CompleteSpace Z]

/-- Topological isomorphism between `SubsetSeriesCoeffSpace (hB.modSeq i₀) J₂` and `W`. -/
def equivSubsetCoeff (hB : IsSubsetBasis w J₂ W) (hW : IsClosed (W : Set Z)) (i₀ : J₂) :
    have : CompleteSpace W := hW.completeSpace_coe
    have : Fact (∀ n, hB.modSeq i₀ n ≠ 0) := ⟨hB.modSeq_ne_zero i₀⟩
    SubsetSeriesCoeffSpace (hB.modSeq i₀) J₂ ≃L[ℝ] W := by
  let _ : CompleteSpace W := hW.completeSpace_coe
  let _ : Fact (∀ n, hB.modSeq i₀ n ≠ 0) := ⟨hB.modSeq_ne_zero i₀⟩
  refine ContinuousLinearEquiv.ofBijective
    (SubsetSeriesCoeffSpace.sumCLM (v := hB.modSeq i₀) (J := J₂))
    (LinearMap.ker_eq_bot.mpr fun c₁ c₂ h ↦ ?_)
    (LinearMap.range_eq_top.mpr fun z ↦ ?_)
  · obtain ⟨_, _, huniq⟩ := hB.2 (SubsetSeriesCoeffSpace.sumCLM c₁)
    have h1 := (hB.hasSum_modSeq_iff i₀ c₁ _).mp (SubsetSeriesCoeffSpace.hasSum_sumCLM c₁)
    have h2 := h ▸ (hB.hasSum_modSeq_iff i₀ c₂ _).mp (SubsetSeriesCoeffSpace.hasSum_sumCLM c₂)
    ext j; exact congrFun (huniq c₁ h1 |>.trans (huniq c₂ h2).symm) j
  · obtain ⟨a, ha, -⟩ := hB.2 z
    have haW := (hB.hasSum_modSeq_iff i₀ a z).mpr ha
    let c : SubsetSeriesCoeffSpace (hB.modSeq i₀) J₂ := ⟨a, ⟨z, haW⟩⟩
    exact ⟨c, (SubsetSeriesCoeffSpace.hasSum_sumCLM c).unique haW⟩

/-- Continuous linear biorthogonal coordinate functionals `coord : J₂ → StrongDual ℝ W` of a
subset basis `hB` on a closed subspace `W` of a Banach space `Z`. -/
def coord (hB : IsSubsetBasis w J₂ W) (hW : IsClosed (W : Set Z)) (i : J₂) : StrongDual ℝ W := by
  let _ : CompleteSpace W := hW.completeSpace_coe
  let _ : Fact (∀ n, hB.modSeq i n ≠ 0) := ⟨hB.modSeq_ne_zero i⟩
  exact (SubsetSeriesCoeffSpace.evalCLM (hB.modSeq i) J₂ i).comp
    (hB.equivSubsetCoeff hW i).symm.toContinuousLinearMap

/-- Unique-expansion characterization of `hB.coord hW i z`. -/
theorem coord_eq_of_hasSum (hB : IsSubsetBasis w J₂ W) (hW : IsClosed (W : Set Z))
    {a : J₂ → ℝ} {z : W}
    (ha : HasSum (fun n ↦ zeroExtend J₂ a n • w n) (z : Z) (SummationFilter.conditional ℕ))
    (i : J₂) :
    hB.coord hW i z = a i := by
  let _ : CompleteSpace W := hW.completeSpace_coe
  let _ : Fact (∀ n, hB.modSeq i n ≠ 0) := ⟨hB.modSeq_ne_zero i⟩
  let e := hB.equivSubsetCoeff hW i
  have h1 : HasSum (fun n ↦ zeroExtend J₂ (e.symm z) n • w n) (z : Z)
      (SummationFilter.conditional ℕ) := by
    have hWsum := SubsetSeriesCoeffSpace.hasSum_sumCLM (e.symm z)
    have heq : SubsetSeriesCoeffSpace.sumCLM (e.symm z) = z := e.apply_symm_apply z
    rw [heq] at hWsum
    exact (hB.hasSum_modSeq_iff i (e.symm z) z).mp hWsum
  obtain ⟨_, _, huniq⟩ := hB.2 z
  exact congrFun (huniq (e.symm z) h1 |>.trans (huniq a ha).symm) i

/-- Conditional basis expansion `z = ∑_{n ∈ J₂} coord_n(z) w_n` for every `z ∈ W`. -/
theorem expansion (hB : IsSubsetBasis w J₂ W) (hW : IsClosed (W : Set Z)) (z : W) :
    HasSum (fun n ↦ zeroExtend J₂ (fun i : J₂ ↦ hB.coord hW i z) n • w n) (z : Z)
      (SummationFilter.conditional ℕ) := by
  obtain ⟨a, ha, -⟩ := hB.2 z
  have hcoord : (fun i : J₂ ↦ hB.coord hW i z) = a :=
    funext fun i ↦ hB.coord_eq_of_hasSum hW ha i
  rwa [hcoord]

/-- Biorthogonality `coord_i(w_i) = 1` (`\label{delta_1}`). -/
@[simp]
theorem coord_apply_basis_self (hB : IsSubsetBasis w J₂ W) (hW : IsClosed (W : Set Z)) (i : J₂) :
    hB.coord hW i ⟨w i.1, hB.mem_submodule i.2⟩ = 1 := by
  classical
  let δ : J₂ → ℝ := fun k ↦ if k = i then 1 else 0
  have hsum : HasSum (fun n ↦ zeroExtend J₂ δ n • w n) (w i.1)
      (SummationFilter.conditional ℕ) := by
    have heq : (fun n ↦ zeroExtend J₂ δ n • w n) = Pi.single i.1 (w i.1) := by
      ext n
      by_cases hn : n = i.1
      · subst hn; simp [δ, i.2]
      · by_cases hnJ : n ∈ J₂
        · have hne : (⟨n, hnJ⟩ : J₂) ≠ i := fun h ↦ hn (congrArg Subtype.val h)
          simp [δ, hnJ, hne, Pi.single_eq_of_ne hn]
        · simp [hnJ, Pi.single_eq_of_ne hn]
    rw [heq]
    exact (hasSum_pi_single i.1 (w i.1)).mono_left SummationFilter.le_atTop
  simpa [δ] using hB.coord_eq_of_hasSum hW (z := ⟨w i.1, hB.mem_submodule i.2⟩) hsum i

/-- Biorthogonality `coord_i(w_j) = 0` for `i ≠ j` (`\label{delta_1}`). -/
theorem coord_apply_basis_of_ne (hB : IsSubsetBasis w J₂ W) (hW : IsClosed (W : Set Z))
    {i j : J₂} (hij : i ≠ j) :
    hB.coord hW i ⟨w j.1, hB.mem_submodule j.2⟩ = 0 := by
  classical
  let δ : J₂ → ℝ := fun k ↦ if k = j then 1 else 0
  have hsum : HasSum (fun n ↦ zeroExtend J₂ δ n • w n) (w j.1)
      (SummationFilter.conditional ℕ) := by
    have heq : (fun n ↦ zeroExtend J₂ δ n • w n) = Pi.single j.1 (w j.1) := by
      ext n
      by_cases hn : n = j.1
      · subst hn; simp [δ, j.2]
      · by_cases hnJ : n ∈ J₂
        · have hne : (⟨n, hnJ⟩ : J₂) ≠ j := fun h ↦ hn (congrArg Subtype.val h)
          simp [δ, hnJ, hne, Pi.single_eq_of_ne hn]
        · simp [hnJ, Pi.single_eq_of_ne hn]
    rw [heq]
    exact (hasSum_pi_single j.1 (w j.1)).mono_left SummationFilter.le_atTop
  simpa [δ, hij] using hB.coord_eq_of_hasSum hW (z := ⟨w j.1, hB.mem_submodule j.2⟩) hsum i

end Complete

end IsSubsetBasis

/-! ### 2. Empty, Finite, and Infinite `IsSubsetBasis` Bridges -/

@[simp]
theorem isSubsetBasis_empty_iff {w : ℕ → Z} {W : Submodule ℝ Z} :
    IsSubsetBasis w ∅ W ↔ W = ⊥ := by
  constructor
  · intro hB
    rw [Submodule.eq_bot_iff]; intro z hz
    obtain ⟨a, ha, -⟩ := hB.2 ⟨z, hz⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at ha
    simp only [Function.comp_def, zeroExtend_of_notMem _ (notMem_empty _), zero_smul,
      Finset.sum_const_zero] at ha
    exact tendsto_nhds_unique ha tendsto_const_nhds
  · rintro rfl
    refine ⟨fun _ h ↦ False.elim h, fun z ↦ ?_⟩
    have hz : (z : Z) = 0 := (Submodule.mem_bot ℝ).mp z.2
    refine ⟨0, ?_, fun a _ ↦ Subsingleton.elim a 0⟩
    change HasSum (fun n ↦ zeroExtend ∅ (0 : (∅ : Set ℕ) → ℝ) n • w n) (z : Z)
      (SummationFilter.conditional ℕ)
    rw [hz, HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    simp [Function.comp_def]

lemma hasSum_zeroExtend_of_finite {w : ℕ → Z} {J₂ : Set ℕ} [Fintype J₂]
    (a : J₂ → ℝ) (z : Z) :
    HasSum (fun n ↦ zeroExtend J₂ a n • w n) z (SummationFilter.conditional ℕ) ↔
      ∑ i : J₂, a i • w i.1 = z := by
  classical
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simp only [Function.comp_def]
  let S : Finset ℕ := (Finset.univ : Finset J₂).map ⟨Subtype.val, Subtype.val_injective⟩
  let N₀ : ℕ := S.sup id + 1
  have hconst : ∀ N ≥ N₀,
      ∑ n ∈ Finset.range N, zeroExtend J₂ a n • w n = ∑ i : J₂, a i • w i.1 := fun N hN ↦ by
    have hsub : S ⊆ Finset.range N := fun n hn ↦ by
      rw [Finset.mem_range]
      have hle : n ≤ S.sup id := Finset.le_sup (f := id) hn
      omega
    rw [← Finset.sum_subset hsub (fun n _ hnot ↦ by
      have hnJ : n ∉ J₂ := fun h ↦ hnot (Finset.mem_map.mpr ⟨⟨n, h⟩, Finset.mem_univ _, rfl⟩)
      simp [hnJ])]
    symm
    exact Finset.sum_bij (fun i _ ↦ i.1)
      (fun i _ ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun n hn ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn
        exact ⟨i, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp [i.2])
  rw [tendsto_congr' (eventually_atTop.mpr ⟨N₀, hconst⟩)]
  exact ⟨fun h ↦ tendsto_nhds_unique tendsto_const_nhds h, fun h ↦ h ▸ tendsto_const_nhds⟩

/-- When `J₂` is finite, `IsSubsetBasis w J₂ W` yields a finite `Module.Basis J₂ ℝ W`. -/
def IsSubsetBasis.toModuleBasis {w : ℕ → Z} {J₂ : Set ℕ} {W : Submodule ℝ Z}
    (hB : IsSubsetBasis w J₂ W) (hJ₂ : J₂.Finite) : Module.Basis J₂ ℝ W := by
  let _ : Fintype J₂ := hJ₂.fintype
  let v : J₂ → W := fun i ↦ ⟨w i.1, hB.mem_submodule i.2⟩
  refine Module.Basis.mk (v := v) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro g hg
    obtain ⟨_, _, huniq⟩ := hB.2 0
    have hgZ : ∑ i : J₂, g i • w i.1 = 0 := by
      simpa [v] using congrArg Subtype.val hg
    have h1 := (hasSum_zeroExtend_of_finite (w := w) g 0).mpr hgZ
    have h2 := (hasSum_zeroExtend_of_finite (w := w) (0 : J₂ → ℝ) 0).mpr (by simp)
    exact fun i ↦ congrFun (huniq g h1 |>.trans (huniq 0 h2).symm) i
  · intro z _
    obtain ⟨a, ha, -⟩ := hB.2 z
    have haZ := (hasSum_zeroExtend_of_finite (w := w) a (z : Z)).mp ha
    have hz_eq : z = ∑ i : J₂, a i • v i := Subtype.ext (by simpa [v] using haZ.symm)
    rw [hz_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Conversely, a finite `Module.Basis J₂ ℝ W` with `B i = ⟨w i.1, _⟩` gives `IsSubsetBasis`. -/
theorem isSubsetBasis_of_moduleBasis {w : ℕ → Z} {J₂ : Set ℕ} (hJ₂ : J₂.Finite)
    {W : Submodule ℝ Z} (hmem : ∀ i ∈ J₂, w i ∈ W) (B : Module.Basis J₂ ℝ W)
    (hB : ∀ i : J₂, B i = ⟨w i.1, hmem i.1 i.2⟩) :
    IsSubsetBasis w J₂ W := by
  let _ : Fintype J₂ := hJ₂.fintype
  refine ⟨hmem, fun z ↦ ⟨fun i ↦ B.repr z i, ?_, fun a ha ↦ ?_⟩⟩
  · dsimp only
    rw [hasSum_zeroExtend_of_finite]
    simpa [hB] using congrArg Subtype.val (B.sum_repr z)
  · dsimp only at ha
    have haZ := (hasSum_zeroExtend_of_finite a (z : Z)).mp ha
    have haW : ∑ i : J₂, a i • B i = z := Subtype.ext (by simpa [hB] using haZ)
    ext i
    classical
    rw [← haW, map_sum]
    simp [map_smul, B.repr_self, Finsupp.single_apply]

theorem IsSubsetBasis.finiteDimensional_of_finite {w : ℕ → Z} {J₂ : Set ℕ} {W : Submodule ℝ Z}
    (hB : IsSubsetBasis w J₂ W) (hJ₂ : J₂.Finite) :
    FiniteDimensional ℝ W := by
  let _ : Fintype J₂ := hJ₂.fintype
  exact Module.Finite.of_basis (hB.toModuleBasis hJ₂)

/-- When `J₂` is infinite and enumerated by `u : ℕ → ℕ` (`StrictMono u`, `range u = J₂`),
`IsSubsetBasis` yields a `SchauderBasis ℝ W`. -/
def IsSubsetBasis.toSchauderBasis [CompleteSpace Z] {w : ℕ → Z} {J₂ : Set ℕ} {W : Submodule ℝ Z}
    (hB : IsSubsetBasis w J₂ W) (hW : IsClosed (W : Set Z)) {u : ℕ → ℕ} (hu : StrictMono u)
    (hJ : range u = J₂) : SchauderBasis ℝ W where
  basis k := ⟨w (u k), hB.mem_submodule (hJ ▸ mem_range_self k)⟩
  coord k := hB.coord hW ⟨u k, hJ ▸ mem_range_self k⟩
  ortho i j := by
    by_cases hij : i = j
    · subst hij; simp [hB.coord_apply_basis_self]
    · have hne : (⟨u i, hJ ▸ mem_range_self i⟩ : J₂) ≠ ⟨u j, hJ ▸ mem_range_self j⟩ :=
        fun h ↦ hij (hu.injective (congrArg Subtype.val h))
      rw [hB.coord_apply_basis_of_ne hW hne]
      simp [hij]
  expansion z := by
    have hexp := hB.expansion hW z
    have hcomp := (SubsetSeriesCoeffSpace.hasSum_zeroExtend_iff_comp (v := w) hu hJ
      (fun i : J₂ ↦ hB.coord hW i z) (z : Z)).mp hexp
    simp only [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff,
      Function.comp_def] at hcomp ⊢
    rw [tendsto_subtype_rng]
    exact hcomp.congr fun M ↦ by simp

/-- Conversely, a `SchauderBasis ℝ W` along `u` (`StrictMono u`, `range u = J₂`) yields
`IsSubsetBasis w J₂ W`. -/
theorem isSubsetBasis_of_schauderBasis {w : ℕ → Z} {J₂ : Set ℕ} {W : Submodule ℝ Z}
    (hmem : ∀ i ∈ J₂, w i ∈ W) {u : ℕ → ℕ} (hu : StrictMono u) (hJ : range u = J₂)
    (b : SchauderBasis ℝ W) (hb : ∀ k : ℕ, (b k : Z) = w (u k)) :
    IsSubsetBasis w J₂ W := by
  refine ⟨hmem, fun z ↦ ?_⟩
  let a₀ : J₂ → ℝ := fun j ↦ b.coord (hJ ▸ j.2 : j.1 ∈ range u).choose z
  have ha₀ : ∀ k : ℕ, a₀ ⟨u k, hJ ▸ mem_range_self k⟩ = b.coord k z := fun k ↦
    congrArg (fun m ↦ b.coord m z)
      (hu.injective (hJ ▸ (hJ ▸ mem_range_self k : u k ∈ J₂) : u k ∈ range u).choose_spec)
  refine ⟨a₀, ?_, fun a ha ↦ ?_⟩
  · refine (SubsetSeriesCoeffSpace.hasSum_zeroExtend_iff_comp (v := w) hu hJ a₀ (z : Z)).mpr ?_
    have hexp := b.expansion z
    simp only [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff,
      Function.comp_def] at hexp ⊢
    exact (tendsto_subtype_rng.mp hexp).congr fun M ↦ by simp [ha₀, hb]
  · have hcomp := (SubsetSeriesCoeffSpace.hasSum_zeroExtend_iff_comp (v := w) hu hJ a (z : Z)).mp ha
    have hWsum : HasSum (fun k ↦ a ⟨u k, hJ ▸ mem_range_self k⟩ • b k) z
        (SummationFilter.conditional ℕ) := by
      simp only [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff,
        Function.comp_def] at hcomp ⊢
      exact tendsto_subtype_rng.mpr (hcomp.congr fun M ↦ by simp [hb])
    ext j
    let hj : j.1 ∈ range u := hJ ▸ j.2
    let k := hj.choose
    have hjk : (⟨u k, hJ ▸ mem_range_self k⟩ : J₂) = j := Subtype.ext hj.choose_spec
    rw [← hjk, ha₀ k]
    exact (b.coord_eq_of_hasSum hWsum k).symm

/-! ### 3. Shrinking, Boundedly-Complete, and Besselian Qualifiers -/

section SubsetQualifiers

variable [CompleteSpace Z] {w : ℕ → Z} {J₂ : Set ℕ} {W : Submodule ℝ Z}

/-- Shrinking subset basis: `(coord_i)_{i ∈ J₂}` has dense linear span in `StrongDual ℝ W`. -/
def IsSubsetShrinking (hB : IsSubsetBasis w J₂ W) (hW : IsClosed (W : Set Z)) : Prop :=
  (Submodule.span ℝ (range (hB.coord hW))).topologicalClosure = ⊤

/-- Boundedly-complete subset basis: every bounded-partial-sum scalar sequence `a : J₂ → ℝ`
corresponds to an element `z ∈ W` with `coord_i(z) = a_i`. -/
def IsSubsetBoundedlyComplete (hB : IsSubsetBasis w J₂ W) (hW : IsClosed (W : Set Z)) : Prop :=
  ∀ a : J₂ → ℝ,
    BddAbove (range fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, zeroExtend J₂ a n • w n‖) →
    ∃ z : W, ∀ i : J₂, hB.coord hW i z = a i

/-- Besselian subset basis: `∑_{i ∈ J₂} coord_i(z)^2 < ∞` for all `z ∈ W`. -/
def IsSubsetBesselian (hB : IsSubsetBasis w J₂ W) (hW : IsClosed (W : Set Z)) : Prop :=
  ∀ z : W, Summable fun i : J₂ ↦ (hB.coord hW i z) ^ 2

theorem IsSubsetBasis.isSubsetShrinking_of_finite (hB : IsSubsetBasis w J₂ W)
    (hW : IsClosed (W : Set Z)) (hJ₂ : J₂.Finite) :
    IsSubsetShrinking hB hW := by
  classical
  let _ : Fintype J₂ := hJ₂.fintype
  rw [IsSubsetShrinking, eq_top_iff]
  intro φ _
  refine Submodule.le_topologicalClosure _ ?_
  have hφ : φ = ∑ i : J₂, φ ⟨w i.1, hB.mem_submodule i.2⟩ • hB.coord hW i :=
    hB.ext_strongDual hW fun j ↦ by
      have hev := map_sum (ContinuousLinearMap.apply ℝ ℝ (⟨w j.1, hB.mem_submodule j.2⟩ : W))
        (fun i : J₂ ↦ φ ⟨w i.1, hB.mem_submodule i.2⟩ • hB.coord hW i) Finset.univ
      change φ ⟨w j.1, hB.mem_submodule j.2⟩ =
        (ContinuousLinearMap.apply ℝ ℝ (⟨w j.1, hB.mem_submodule j.2⟩ : W))
          (∑ i : J₂, φ ⟨w i.1, hB.mem_submodule i.2⟩ • hB.coord hW i)
      rw [hev, Finset.sum_eq_single j]
      · simp [hB.coord_apply_basis_self]
      · intro i _ hij; simp [hB.coord_apply_basis_of_ne hW hij]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hφ]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem IsSubsetBasis.isSubsetBoundedlyComplete_of_finite (hB : IsSubsetBasis w J₂ W)
    (hW : IsClosed (W : Set Z)) (hJ₂ : J₂.Finite) :
    IsSubsetBoundedlyComplete hB hW := by
  classical
  let _ : Fintype J₂ := hJ₂.fintype
  intro a _
  refine ⟨∑ j : J₂, a j • (⟨w j.1, hB.mem_submodule j.2⟩ : W), fun i ↦ ?_⟩
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, hB.coord_apply_basis_self, smul_eq_mul, mul_one]
  · intro j _ hji
    rw [map_smul, hB.coord_apply_basis_of_ne hW (Ne.symm hji), smul_eq_mul, mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

theorem IsSubsetBasis.isSubsetBesselian_of_finite (hB : IsSubsetBasis w J₂ W)
    (hW : IsClosed (W : Set Z)) (hJ₂ : J₂.Finite) :
    IsSubsetBesselian hB hW := fun z ↦ by
  let _ : Fintype J₂ := hJ₂.fintype
  exact (hasSum_fintype fun i : J₂ ↦ (hB.coord hW i z) ^ 2).summable

/-- **Uniform James's Theorem for Subset Bases** (`\label{assumption:Aplus}`, L1077):
for any subset basis `(w_i)_{i ∈ J₂}` of a closed subspace `W` of a Banach space `Z`, `W` is
reflexive if and only if `(w_i)_{i ∈ J₂}` is shrinking and boundedly-complete. -/
theorem IsSubsetBasis.reflexive_iff (hB : IsSubsetBasis w J₂ W) (hW : IsClosed (W : Set Z)) :
    have : CompleteSpace W := hW.completeSpace_coe
    Surjective (NormedSpace.inclusionInDoubleDual ℝ W) ↔
      IsSubsetShrinking hB hW ∧ IsSubsetBoundedlyComplete hB hW := by
  let _ : CompleteSpace W := hW.completeSpace_coe
  by_cases hJ₂ : J₂.Finite
  · have _ : FiniteDimensional ℝ W := hB.finiteDimensional_of_finite hJ₂
    exact ⟨fun _ ↦ ⟨hB.isSubsetShrinking_of_finite hW hJ₂,
      hB.isSubsetBoundedlyComplete_of_finite hW hJ₂⟩,
      fun _ ↦ TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional⟩
  · have hinf : J₂.Infinite := hJ₂
    classical
    let u : ℕ → ℕ := Nat.nth (· ∈ J₂)
    have hu : StrictMono u := Nat.nth_strictMono hinf
    have hrange : range u = J₂ := Nat.range_nth_of_infinite hinf
    let b := hB.toSchauderBasis hW hu hrange
    rw [b.surjective_inclusionInDoubleDual_iff]
    have hshrink : b.IsShrinking ↔ IsSubsetShrinking hB hW := by
      rw [b.isShrinking_iff, IsSubsetShrinking]
      have hr : range b.coord = range (hB.coord hW) := by
        ext φ; simp only [mem_range]; constructor
        · rintro ⟨k, rfl⟩; exact ⟨⟨u k, hrange ▸ mem_range_self k⟩, rfl⟩
        · rintro ⟨j, rfl⟩
          have hj : j.1 ∈ range u := hrange.symm ▸ j.2
          obtain ⟨k, hk⟩ := hj
          exact ⟨k, congrArg (hB.coord hW) (Subtype.ext hk)⟩
      rw [hr]
    have hbc : b.IsBoundedlyComplete ↔ IsSubsetBoundedlyComplete hB hW := by
      rw [b.isBoundedlyComplete_iff, IsSubsetBoundedlyComplete]
      constructor
      · intro hbc_b a hbdd
        have hbdd' : BddAbove (range fun M : ℕ ↦
            ‖∑ k ∈ Finset.range M, a ⟨u k, hrange ▸ mem_range_self k⟩ • b k‖) := by
          obtain ⟨C, hC⟩ := hbdd
          refine ⟨C, ?_⟩
          rintro _ ⟨M, rfl⟩
          dsimp only
          have hsum := SubsetSeriesCoeffSpace.sum_range_zeroExtend_eq_comp (v := w) hu hrange a
            (u M)
          rw [SubsetSeriesCoeffSpace.filter_card_apply_strictMono hu M] at hsum
          have hnorm : ‖∑ k ∈ Finset.range M, a ⟨u k, hrange ▸ mem_range_self k⟩ • b k‖ =
              ‖∑ k ∈ Finset.range M, a ⟨u k, hrange ▸ mem_range_self k⟩ • w (u k)‖ := by
            change ‖((∑ k ∈ Finset.range M, a ⟨u k, hrange ▸ mem_range_self k⟩ • b k : W) : Z)‖ = _
            rw [Submodule.coe_sum]; rfl
          rw [hnorm, ← hsum]
          exact hC ⟨u M, rfl⟩
        obtain ⟨z, hz⟩ := hbc_b _ hbdd'
        refine ⟨z, fun j ↦ ?_⟩
        have hj : j.1 ∈ range u := hrange.symm ▸ j.2
        obtain ⟨k, hk⟩ := hj
        have hjk : (⟨u k, hrange ▸ mem_range_self k⟩ : J₂) = j := Subtype.ext hk
        rw [← hjk]; exact hz k
      · intro hbc_s a' hbdd'
        let a : J₂ → ℝ := fun j ↦ a' (hrange.symm ▸ j.2 : j.1 ∈ range u).choose
        have ha : ∀ k : ℕ, a ⟨u k, hrange ▸ mem_range_self k⟩ = a' k := fun k ↦
          congrArg a' (hu.injective
            (hrange.symm ▸ (hrange ▸ mem_range_self k : u k ∈ J₂) : u k ∈ range u).choose_spec)
        have hbdd : BddAbove (range fun N : ℕ ↦
            ‖∑ n ∈ Finset.range N, zeroExtend J₂ a n • w n‖) := by
          obtain ⟨C, hC⟩ := hbdd'
          refine ⟨C, ?_⟩
          rintro _ ⟨N, rfl⟩
          dsimp only
          have hsum := SubsetSeriesCoeffSpace.sum_range_zeroExtend_eq_comp (v := w) hu hrange a N
          rw [hsum]
          let M := ((Finset.range N).filter fun k ↦ u k < N).card
          have hnorm : ‖∑ k ∈ Finset.range M, a ⟨u k, hrange ▸ mem_range_self k⟩ • w (u k)‖ =
              ‖∑ k ∈ Finset.range M, a' k • b k‖ := by
            change _ = ‖((∑ k ∈ Finset.range M, a' k • b k : W) : Z)‖
            rw [Submodule.coe_sum]
            refine congrArg norm (Finset.sum_congr rfl fun k _ ↦ ?_)
            rw [ha k]; rfl
          rw [hnorm]
          exact hC ⟨M, rfl⟩
        obtain ⟨z, hz⟩ := hbc_s a hbdd
        exact ⟨z, fun k ↦ (hz ⟨u k, hrange ▸ mem_range_self k⟩).trans (ha k)⟩
    rw [hshrink, hbc]

namespace IsSubsetBesselian

lemma memℓp_coord {hB : IsSubsetBasis w J₂ W} {hW : IsClosed (W : Set Z)}
    (hBess : IsSubsetBesselian hB hW) (z : W) :
    Memℓp (fun i : J₂ ↦ hB.coord hW i z) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact hBess z

/-- Continuous linear analysis operator `W →L[ℝ] lp (fun _ : J₂ ↦ ℝ) 2` sending
`z ↦ (coord_i(z))_{i ∈ J₂}`. -/
def analysisCLM {hB : IsSubsetBasis w J₂ W} {hW : IsClosed (W : Set Z)}
    (hBess : IsSubsetBesselian hB hW) : W →L[ℝ] lp (fun _ : J₂ ↦ ℝ) 2 := by
  let _ : CompleteSpace W := hW.completeSpace_coe
  let Tlin : W →ₗ[ℝ] lp (fun _ : J₂ ↦ ℝ) 2 :=
    { toFun := fun z ↦ ⟨fun i : J₂ ↦ hB.coord hW i z, hBess.memℓp_coord z⟩
      map_add' := fun _ _ ↦ by ext i; exact map_add (hB.coord hW i) _ _
      map_smul' := fun _ _ ↦ by ext i; exact map_smul (hB.coord hW i) _ _ }
  refine { toLinearMap := Tlin, cont := Tlin.continuous_of_seq_closed_graph fun u z y huz huy ↦ ?_ }
  ext i
  have h1 := ((hB.coord hW i).continuous.tendsto z).comp huz
  have hcont_eval : Continuous (fun v : lp (fun _ : J₂ ↦ ℝ) 2 ↦ v i) :=
    continuous_iff_continuousAt.mpr fun v ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun v' hv' ↦ by
        rw [dist_eq_norm] at hv'
        exact (lp.norm_apply_le_norm (by norm_num) (v' - v) i).trans_lt hv'⟩
  exact tendsto_nhds_unique ((hcont_eval.tendsto y).comp huy) h1

@[simp]
theorem analysisCLM_apply {hB : IsSubsetBasis w J₂ W} {hW : IsClosed (W : Set Z)}
    (hBess : IsSubsetBesselian hB hW) (z : W) (i : J₂) :
    hBess.analysisCLM z i = hB.coord hW i z := rfl

/-- Continuous linear Hilbertian synthesis operator `lp (fun _ : J₂ ↦ ℝ) 2 →L[ℝ] StrongDual ℝ W`
sending `α ↦ (z ↦ ⟪α, analysisCLM z⟫_ℝ = ∑_{i ∈ J₂} α_i coord_i(z))`. -/
def dualSynthesisCLM {hB : IsSubsetBasis w J₂ W} {hW : IsClosed (W : Set Z)}
    (hBess : IsSubsetBesselian hB hW) :
    lp (fun _ : J₂ ↦ ℝ) 2 →L[ℝ] StrongDual ℝ W :=
  (ContinuousLinearMap.precomp ℝ hBess.analysisCLM).comp
    (InnerProductSpace.toDual ℝ (lp (fun _ : J₂ ↦ ℝ) 2)).toLinearIsometry.toContinuousLinearMap

theorem dualSynthesisCLM_apply {hB : IsSubsetBasis w J₂ W} {hW : IsClosed (W : Set Z)}
    (hBess : IsSubsetBesselian hB hW) (α : lp (fun _ : J₂ ↦ ℝ) 2) (z : W) :
    hBess.dualSynthesisCLM α z = ⟪α, hBess.analysisCLM z⟫_ℝ := by
  simp [dualSynthesisCLM]

@[simp]
theorem dualSynthesisCLM_apply_basis {hB : IsSubsetBasis w J₂ W} {hW : IsClosed (W : Set Z)}
    (hBess : IsSubsetBesselian hB hW) (α : lp (fun _ : J₂ ↦ ℝ) 2) (j : J₂) :
    hBess.dualSynthesisCLM α ⟨w j.1, hB.mem_submodule j.2⟩ = α j := by
  classical
  have hsingle : hBess.analysisCLM ⟨w j.1, hB.mem_submodule j.2⟩ =
      lp.single (E := fun _ : J₂ ↦ ℝ) 2 j 1 := by
    ext i
    by_cases hij : i = j
    · subst hij; simp [hB.coord_apply_basis_self, lp.single_apply]
    · rw [analysisCLM_apply, hB.coord_apply_basis_of_ne hW hij, lp.single_apply,
        Pi.single_eq_of_ne hij]
  rw [dualSynthesisCLM_apply, hsingle, lp.inner_single_right]; simp

theorem injective_dualSynthesisCLM {hB : IsSubsetBasis w J₂ W} {hW : IsClosed (W : Set Z)}
    (hBess : IsSubsetBesselian hB hW) :
    Injective hBess.dualSynthesisCLM := fun α₁ α₂ h ↦ by
  ext j
  rw [← hBess.dualSynthesisCLM_apply_basis α₁ j, ← hBess.dualSynthesisCLM_apply_basis α₂ j, h]

@[simp]
theorem dualSynthesisCLM_single {hB : IsSubsetBasis w J₂ W} {hW : IsClosed (W : Set Z)}
    (hBess : IsSubsetBesselian hB hW) (i : J₂) :
    hBess.dualSynthesisCLM (lp.single (E := fun _ : J₂ ↦ ℝ) 2 i 1) = hB.coord hW i :=
  hB.ext_strongDual hW fun j ↦ by
    classical
    rw [dualSynthesisCLM_apply_basis, lp.single_apply]
    by_cases hij : j = i
    · subst hij; simp [hB.coord_apply_basis_self]
    · rw [Pi.single_eq_of_ne hij, hB.coord_apply_basis_of_ne hW (Ne.symm hij)]

end IsSubsetBesselian

end SubsetQualifiers

end SubsetBasis

end

end Papers.arxiv_2112_07460
