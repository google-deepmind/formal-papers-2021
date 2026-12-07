module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi, "ISOMETRIES AND HERMITIAN
   OPERATORS ON SPACES OF VECTOR-VALUED LIPSCHITZ MAPS", arXiv:2106.11546,
   https://arxiv.org/abs/2106.11546, DOI: https://doi.org/10.1017/s1474748023000415. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11546.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Normed.Module.DualitySet

/-!
# Myers T-Set Extension of Isometries on Vector-Valued Lipschitz Spaces

This module formalizes Section 3 of Shiho Oi, *"Isometries and hermitian operators on spaces of
vector-valued Lipschitz maps"* (`arXiv:2106.11546v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Starting from the general Myers T-set theory in `PaperLib.Analysis.Normed.MyersTSet`, we
establish the cone and Mazur–Ulam invariance properties for Myers T-sets, verify the T-set
property on slices `tSetSlice x U T` in `LipschitzSum X E`, prove that every Myers T-set of
`LipschitzSum X E` for a nonempty compact metric space `X` has the form `tSetSlice x U T`, and
deduce that any surjective `ℂ`-linear isometry `U : LipschitzSum X₁ E₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ E₂`
that acts as a weighted composition operator on elementary tensors `f ⊗ e` extends as
`U F y = ψ (F (φ y))` to all `F : LipschitzSum X₁ E₁`.

## Main declarations

* `Papers.arxiv_2106_11546.isTSetProperty_iff_fin`, `Papers.arxiv_2106_11546.isTSet_iff`,
  `Papers.arxiv_2106_11546.isTSet_iff_fin`: bridges to `Set.IsMyersTSetProperty` and
  `Set.IsMyersTSet`.
* `Papers.arxiv_2106_11546.lemma_mreal`: nonnegative real scalar closure of Myers T-sets.
* `Papers.arxiv_2106_11546.lemma_isop`, `Papers.arxiv_2106_11546.lemma_isop_complex`:
  preservation of Myers T-sets under origin-fixing surjective isometries and complex linear
  isometries.
* `Papers.arxiv_2106_11546.lemma_3_4m`, `Papers.arxiv_2106_11546.lemma_3_4m_fin`: norm
  additivity on `tSetSlice x U T`.
* `Papers.arxiv_2106_11546.prop_3_1`: characterization of Myers T-sets in `LipschitzSum X E` as
  slices `tSetSlice x U T`.
* `Papers.arxiv_2106_11546.lemma_zerotozero`: zero-preservation lemma `U F (φ.symm x₀) = 0` for
  normalized `F` vanishing at `x₀`.
* `Papers.arxiv_2106_11546.prop_3_6`, `Papers.arxiv_2106_11546.prop_3_6_of_surjective`:
  extension of weighted composition representation from elementary tensors to all of
  `LipschitzSum X₁ E₁`.

## Source correspondence

* `main.tex` (`arXiv:2106.11546v2`, Section 3, L686–858):
  - Definition (L688–690): `isTSetProperty_iff_fin`, `isTSet_iff`, `isTSet_iff_fin`.
  - Lemma (``, L692–694): `lemma_mreal`.
  - Lemma (``, L699–701): `lemma_isop`, `lemma_isop_complex`.
  - Lemma (``, L711–713): `lemma_3_4m`, `lemma_3_4m_fin`.
  - Proposition (``, L735–737): `prop_3_1`.
  - Lemma (``, L768–770): `lemma_zerotozero`.
  - Proposition (``, L755–765): `prop_3_6`, `prop_3_6_of_surjective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_11546

open Filter Function Set PaperLib
open scoped Topology

section MyersTSetBridge

/-- Finite-indexed norm-additivity characterization of `Set.IsMyersTSetProperty`. -/
theorem isTSetProperty_iff_fin {A : Type*} [SeminormedAddCommGroup A] (U : Set A) :
    Set.IsMyersTSetProperty U ↔
      ∀ (n : ℕ) (a : Fin n → A), (∀ i, a i ∈ U) → ‖∑ i, a i‖ = ∑ i, ‖a i‖ :=
  Set.isMyersTSetProperty_iff_fin

/-- Maximal norm-additive set characterization of Myers T-sets. -/
theorem isTSet_iff {A : Type*} [SeminormedAddCommGroup A] (U : Set A) :
    Set.IsMyersTSet U ↔ Maximal Set.IsMyersTSetProperty U :=
  Set.isMyersTSet_iff

/-- Finite-indexed maximal characterization of Myers T-sets matching the norm-sum condition on
arbitrary finite collections. -/
theorem isTSet_iff_fin {A : Type*} [SeminormedAddCommGroup A] (U : Set A) :
    Set.IsMyersTSet U ↔
      Maximal (fun V : Set A ↦
        ∀ (n : ℕ) (a : Fin n → A), (∀ i, a i ∈ V) → ‖∑ i, a i‖ = ∑ i, ‖a i‖) U := by
  rw [Set.isMyersTSet_iff]
  simp only [Maximal, Set.isMyersTSetProperty_iff_fin]

/-- Every Myers T-set in a real (in particular, complex) normed space is closed under nonnegative
real scalar multiplication. -/
theorem lemma_mreal {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    {U : Set A} (hU : Set.IsMyersTSet U) {r : ℝ} (hr : 0 ≤ r) {a : A} (ha : a ∈ U) :
    r • a ∈ U :=
  hU.smul_nonneg_mem hr ha

/-- Origin-fixing surjective isometries between normed spaces preserve Myers T-sets. -/
theorem lemma_isop {N₁ N₂ : Type*} [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
    [NormedAddCommGroup N₂] [NormedSpace ℝ N₂]
    (U : N₁ ≃ᵢ N₂) (hU0 : U 0 = 0) {S : Set N₁} (hS : Set.IsMyersTSet S) :
    Set.IsMyersTSet (U '' S) :=
  hS.image_isometryEquiv U hU0

/-- Surjective `ℂ`-linear isometries between complex normed spaces map Myers T-sets to Myers
T-sets. -/
theorem lemma_isop_complex {N₁ N₂ : Type*} [NormedAddCommGroup N₁] [NormedSpace ℂ N₁]
    [NormedAddCommGroup N₂] [NormedSpace ℂ N₂]
    (U : N₁ ≃ₗᵢ[ℂ] N₂) {S : Set N₁} (hS : Set.IsMyersTSet S) :
    Set.IsMyersTSet (U '' S) :=
  hS.image_isometryEquiv U.toIsometryEquiv (map_zero U)

end MyersTSetBridge

section SliceAndCharacterization

private lemma lipschitzSum_sum_apply {ι X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] (s : Finset ι) (F : ι → LipschitzSum X E) (x : X) :
    (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma toLipschitzMap_add {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    (F G : LipschitzSum X E) :
    (F + G).toLipschitzMap = F.toLipschitzMap + G.toLipschitzMap := by
  ext x
  simp

private lemma toLipschitzMap_sum {ι X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] (s : Finset ι) (F : ι → LipschitzSum X E) :
    (∑ i ∈ s, F i).toLipschitzMap = ∑ i ∈ s, (F i).toLipschitzMap := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, toLipschitzMap_add, ih]

private lemma supNorm_sum_le {ι X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    (s : Finset ι) (F : ι → LipschitzSum X E) :
    (∑ i ∈ s, F i).supNorm ≤ ∑ i ∈ s, (F i).supNorm := by
  refine ((∑ i ∈ s, F i).supNorm_le_iff
    (Finset.sum_nonneg fun i _ ↦ (F i).supNorm_nonneg)).mpr fun x ↦ ?_
  rw [lipschitzSum_sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (F i).norm_apply_le_supNorm x)

private lemma lipConst_sum_le {ι X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    (s : Finset ι) (F : ι → LipschitzSum X E) :
    (∑ i ∈ s, F i).lipConst ≤ ∑ i ∈ s, (F i).lipConst := by
  simpa only [← LipschitzSum.norm_toLipschitzMap_eq_lipConst, toLipschitzMap_sum] using
    norm_sum_le s (fun i ↦ (F i).toLipschitzMap)

private lemma supNorm_and_lipConst_sum_eq_of_norm_eq {ι X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] (s : Finset ι) (F : ι → LipschitzSum X E)
    (hnorm : ‖∑ i ∈ s, F i‖ = ∑ i ∈ s, ‖F i‖) :
    (∑ i ∈ s, F i).supNorm = ∑ i ∈ s, (F i).supNorm ∧
      (∑ i ∈ s, F i).lipConst = ∑ i ∈ s, (F i).lipConst := by
  have hsup := supNorm_sum_le s F
  have hlip := lipConst_sum_le s F
  have hsum : ‖∑ i ∈ s, F i‖ = (∑ i ∈ s, F i).supNorm + (∑ i ∈ s, F i).lipConst :=
    LipschitzSum.norm_eq_supNorm_add_lipConst _
  have hrhs : ∑ i ∈ s, ‖F i‖ =
      (∑ i ∈ s, (F i).supNorm) + ∑ i ∈ s, (F i).lipConst := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact LipschitzSum.norm_eq_supNorm_add_lipConst (F i)
  rw [hsum, hrhs] at hnorm
  exact ⟨by linarith, by linarith⟩

/-- A slice `tSetSlice x U T` built from Myers T-sets `U ⊆ E` and `T ⊆ LipschitzMap X E`
satisfies `Set.IsMyersTSetProperty` in `LipschitzSum X E`. -/
theorem lemma_3_4m {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    (x : X) {U : Set E} (hU : Set.IsMyersTSet U) {T : Set (LipschitzMap X E)}
    (hT : Set.IsMyersTSet T) :
    Set.IsMyersTSetProperty (tSetSlice x U T) := by
  rw [Set.isMyersTSetProperty_iff_fin]
  intro n F hF
  have hF' : ∀ i, F i x ∈ U ∧ ‖F i x‖ = (F i).supNorm ∧ (F i).toLipschitzMap ∈ T := fun i ↦
    mem_tSetSlice_iff.mp (hF i)
  have hU_eq : ‖∑ i, F i x‖ = ∑ i, ‖F i x‖ :=
    (Set.isMyersTSetProperty_iff_fin.mp hU.property) n (fun i ↦ F i x) fun i ↦ (hF' i).1
  have hT_eq : ‖∑ i, (F i).toLipschitzMap‖ = ∑ i, ‖(F i).toLipschitzMap‖ :=
    (Set.isMyersTSetProperty_iff_fin.mp hT.property) n (fun i ↦ (F i).toLipschitzMap)
      fun i ↦ (hF' i).2.2
  have hsup_eq : (∑ i, F i).supNorm = ∑ i, (F i).supNorm := by
    refine le_antisymm (supNorm_sum_le Finset.univ F) ?_
    have hpt : ∑ i, (F i).supNorm = ‖(∑ i, F i) x‖ := by
      rw [lipschitzSum_sum_apply, hU_eq]
      exact Finset.sum_congr rfl fun i _ ↦ (hF' i).2.1.symm
    exact hpt.symm ▸ (∑ i, F i).norm_apply_le_supNorm x
  have hlip_eq : (∑ i, F i).lipConst = ∑ i, (F i).lipConst := by
    simpa only [← LipschitzSum.norm_toLipschitzMap_eq_lipConst, toLipschitzMap_sum] using hT_eq
  rw [LipschitzSum.norm_eq_supNorm_add_lipConst, hsup_eq, hlip_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (LipschitzSum.norm_eq_supNorm_add_lipConst (F i)).symm

/-- Finite-indexed norm-additivity on `tSetSlice x U T`. -/
theorem lemma_3_4m_fin {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    (x : X) {U : Set E} (hU : Set.IsMyersTSet U) {T : Set (LipschitzMap X E)}
    (hT : Set.IsMyersTSet T) (n : ℕ) (F : Fin n → LipschitzSum X E)
    (hF : ∀ i, F i ∈ tSetSlice x U T) :
    ‖∑ i, F i‖ = ∑ i, ‖F i‖ :=
  (Set.isMyersTSetProperty_iff_fin.mp (lemma_3_4m x hU hT)) n F hF

private lemma norm_sum_finset_of_isMyersTSet {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {S : Set (LipschitzSum X E)} (hS : Set.IsMyersTSet S)
    {ι : Type*} (s : Finset ι) (F : ι → LipschitzSum X E) (hF : ∀ i ∈ s, F i ∈ S) :
    ‖∑ i ∈ s, F i‖ = ∑ i ∈ s, ‖F i‖ := by
  classical
  let e : Fin s.card ≃ ↥s := (Finset.equivFin s).symm
  have hfin := (Set.isMyersTSetProperty_iff_fin.mp hS.property) s.card
    (fun k ↦ F (e k).1) (fun k ↦ hF (e k).1 (e k).2)
  have hsumL : (∑ k : Fin s.card, F (e k).1) = ∑ i ∈ s, F i := by
    rw [← Finset.sum_coe_sort s F]
    exact Fintype.sum_equiv e _ (fun i ↦ F i.1) fun _ ↦ rfl
  have hsumR : (∑ k : Fin s.card, ‖F (e k).1‖) = ∑ i ∈ s, ‖F i‖ := by
    rw [← Finset.sum_coe_sort s (fun i ↦ ‖F i‖)]
    exact Fintype.sum_equiv e _ (fun i ↦ ‖F i.1‖) fun _ ↦ rfl
  rwa [hsumL, hsumR] at hfin

/-- Every Myers T-set in `LipschitzSum X E` for a nonempty compact metric space `X` is a slice
`tSetSlice x U T` for some point `x : X`, Myers T-set `U` of `E`, and Myers T-set `T` of
`LipschitzMap X E`. -/
theorem prop_3_1 {X E : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [NormedAddCommGroup E] {S : Set (LipschitzSum X E)}
    (hS : Set.IsMyersTSet S) :
    ∃ (x : X) (U : Set E) (T : Set (LipschitzMap X E)),
      Set.IsMyersTSet U ∧ Set.IsMyersTSet T ∧ S = tSetSlice x U T := by
  let P : LipschitzSum X E → Set X := fun F ↦ {x | ‖F x‖ = F.supNorm}
  have hP_closed : ∀ F : LipschitzSum X E, IsClosed (P F) := fun F ↦
    isClosed_singleton.preimage F.continuous.norm
  have hP_fin : ∀ u : Finset ↥S, (⋂ F ∈ u, P F.1).Nonempty := by
    intro u
    let G : LipschitzSum X E := ∑ F ∈ u, F.1
    have hG_norm : ‖G‖ = ∑ F ∈ u, ‖F.1‖ :=
      norm_sum_finset_of_isMyersTSet hS u (fun F ↦ F.1) (fun F _ ↦ F.2)
    have hG_sup : G.supNorm = ∑ F ∈ u, F.1.supNorm :=
      (supNorm_and_lipConst_sum_eq_of_norm_eq u (fun F ↦ F.1) hG_norm).1
    obtain ⟨x, -, hx⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty G.continuous.norm.continuousOn
    have hGx : ‖G x‖ = G.supNorm :=
      le_antisymm (G.norm_apply_le_supNorm x)
        ((G.supNorm_le_iff (norm_nonneg _)).mpr fun y ↦ hx (mem_univ y))
    have hsum_le : ∑ F ∈ u, F.1.supNorm ≤ ∑ F ∈ u, ‖F.1 x‖ := by
      rw [← hG_sup, ← hGx]
      dsimp only [G]
      rw [lipschitzSum_sum_apply]
      exact norm_sum_le u (fun F ↦ F.1 x)
    have h_eq : ∀ F ∈ u, ‖F.1 x‖ = F.1.supNorm :=
      (Finset.sum_eq_sum_iff_of_le (fun F _ ↦ F.1.norm_apply_le_supNorm x)).mp
        (le_antisymm (Finset.sum_le_sum fun F _ ↦ F.1.norm_apply_le_supNorm x) hsum_le)
    refine ⟨x, mem_iInter₂.mpr fun F hFu ↦ h_eq F hFu⟩
  have hP_inter : (⋂ F : ↥S, P F.1).Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    have hdisj : Disjoint (Set.univ : Set X) (⋂ F : ↥S, P F.1) := by
      rw [h_empty]
      exact disjoint_empty _
    obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subfamily_closed (fun F : ↥S ↦ P F.1)
      (fun F ↦ hP_closed F.1) hdisj
    obtain ⟨x, hx⟩ := hP_fin u
    exact (Set.disjoint_left.mp hu (mem_univ x)) hx
  obtain ⟨x, hx⟩ := hP_inter
  have hx_mem : ∀ F ∈ S, ‖F x‖ = F.supNorm := fun F hF ↦ mem_iInter.mp hx ⟨F, hF⟩
  let Rx : Set E := (fun F : LipschitzSum X E ↦ F x) '' S
  have hRx_prop : Set.IsMyersTSetProperty Rx := by
    rw [Set.isMyersTSetProperty_iff_fin]
    intro n a ha
    choose F hF using fun i ↦ (mem_image _ _ _).mp (ha i)
    let G : LipschitzSum X E := ∑ i, F i
    have hG_mem : G ∈ S := hS.sum_mem Finset.univ F (fun i _ ↦ (hF i).1)
    have hG_norm : ‖G‖ = ∑ i, ‖F i‖ :=
      (Set.isMyersTSetProperty_iff_fin.mp hS.property) n F (fun i ↦ (hF i).1)
    have hG_sup : G.supNorm = ∑ i, (F i).supNorm :=
      (supNorm_and_lipConst_sum_eq_of_norm_eq Finset.univ F hG_norm).1
    have hGx : ‖G x‖ = G.supNorm := hx_mem G hG_mem
    have ha_sum : (∑ i, a i) = G x := by
      dsimp only [G]
      rw [lipschitzSum_sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ (hF i).2.symm
    rw [ha_sum, hGx, hG_sup]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← (hF i).2, hx_mem (F i) (hF i).1]
  obtain ⟨U, hU, hRxU⟩ := Set.exists_subset_isMyersTSet hRx_prop
  let TLip : Set (LipschitzMap X E) := LipschitzSum.toLipschitzMap '' S
  have hTLip_prop : Set.IsMyersTSetProperty TLip := by
    rw [Set.isMyersTSetProperty_iff_fin]
    intro n g hg
    choose F hF using fun i ↦ (mem_image _ _ _).mp (hg i)
    have hG_norm : ‖∑ i, F i‖ = ∑ i, ‖F i‖ :=
      (Set.isMyersTSetProperty_iff_fin.mp hS.property) n F (fun i ↦ (hF i).1)
    have hG_lip : (∑ i, F i).lipConst = ∑ i, (F i).lipConst :=
      (supNorm_and_lipConst_sum_eq_of_norm_eq Finset.univ F hG_norm).2
    have hg_sum : (∑ i, g i) = (∑ i, F i).toLipschitzMap := by
      rw [toLipschitzMap_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hF i).2.symm
    rw [hg_sum, LipschitzSum.norm_toLipschitzMap_eq_lipConst, hG_lip]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← (hF i).2, LipschitzSum.norm_toLipschitzMap_eq_lipConst]
  obtain ⟨T, hT, hTLipT⟩ := Set.exists_subset_isMyersTSet hTLip_prop
  refine ⟨x, U, T, hU, hT, hS.eq_of_subset (lemma_3_4m x hU hT) fun F hF ↦ ?_⟩
  exact mem_tSetSlice_iff.mpr ⟨hRxU ⟨F, hF, rfl⟩, hx_mem F hF, hTLipT ⟨F, hF, rfl⟩⟩

end SliceAndCharacterization

section ZeroToZeroAndExtension

private lemma norm_list_sum_le {A : Type*} [SeminormedAddCommGroup A] (l : List A) :
    ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simpa only [List.sum_cons, List.map_cons] using (norm_add_le a as.sum).trans (by gcongr)

private lemma isMyersTSet_mem_of_norm_eq_zero {A : Type*} [SeminormedAddCommGroup A]
    {T : Set A} (hT : Set.IsMyersTSet T) {f : A} (hf : ‖f‖ = 0) : f ∈ T := by
  classical
  let rmf : List A → List A := List.filter (fun x ↦ !decide (x = f))
  have hrmf_mem : ∀ l : List A, (∀ a ∈ l, a ∈ insert f T) → ∀ a ∈ rmf l, a ∈ T := by
    intro l hl a ha
    obtain ⟨hal, hne⟩ := List.mem_filter.mp ha
    exact (mem_insert_iff.mp (hl a hal)).resolve_left (by simpa using hne)
  have hrmf_norm_map : ∀ l : List A, (l.map norm).sum = ((rmf l).map norm).sum := by
    intro l
    induction l with
    | nil => simp [rmf]
    | cons a as ih =>
      by_cases h : a = f
      · have hdec : (!decide (a = f)) = false := by simp [h]
        simp only [rmf, List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte]
        rw [List.map_cons, List.sum_cons, h, hf, zero_add]
        exact ih
      · have hdec : (!decide (a = f)) = true := by simp [h]
        simp only [rmf, List.filter_cons, hdec, ↓reduceIte]
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
  have hrmf_diff : ∀ l : List A, ‖l.sum - (rmf l).sum‖ = 0 := by
    intro l
    induction l with
    | nil => simp [rmf]
    | cons a as ih =>
      by_cases h : a = f
      · have hdec : (!decide (a = f)) = false := by simp [h]
        simp only [rmf, List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte]
        have hsub : (a :: as).sum - (rmf as).sum = a + (as.sum - (rmf as).sum) := by
          rw [List.sum_cons]; abel
        refine le_antisymm ?_ (norm_nonneg _)
        rw [hsub]
        exact (norm_add_le _ _).trans (by rw [h, hf, ih, add_zero])
      · have hdec : (!decide (a = f)) = true := by simp [h]
        simp only [rmf, List.filter_cons, hdec, ↓reduceIte]
        have hsub : (a :: as).sum - (a :: rmf as).sum = as.sum - (rmf as).sum := by
          rw [List.sum_cons, List.sum_cons]; abel
        rw [hsub]
        exact ih
  have hV : Set.IsMyersTSetProperty (insert f T) := by
    rw [Set.isMyersTSetProperty_iff]
    intro l hl
    refine le_antisymm (norm_list_sum_le l) ?_
    have hT_eq : ‖(rmf l).sum‖ = ((rmf l).map norm).sum :=
      (Set.isMyersTSetProperty_iff.mp hT.property) (rmf l) (hrmf_mem l hl)
    have htri : ‖(rmf l).sum‖ ≤ ‖l.sum‖ := by
      have hsub : (rmf l).sum = l.sum - (l.sum - (rmf l).sum) := by abel
      rw [hsub]
      exact (norm_sub_le _ _).trans (by rw [hrmf_diff l, add_zero])
    rw [hrmf_norm_map l, ← hT_eq]
    exact htri
  rw [hT.eq_of_subset hV (subset_insert f T)]
  exact mem_insert f T

private lemma lipConst_pos_of_supNorm_eq_one_of_apply_eq_zero {X E : Type*}
    [MetricSpace X] [CompactSpace X] [NormedAddCommGroup E]
    {x₀ : X} {F : LipschitzSum X E} (hsup : F.supNorm = 1) (hx₀ : F x₀ = 0) :
    0 < F.lipConst := by
  have _ : Nonempty X := ⟨x₀⟩
  obtain ⟨x₁, -, hx₁⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty F.continuous.norm.continuousOn
  have hFx₁ : ‖F x₁‖ = F.supNorm :=
    le_antisymm (F.norm_apply_le_supNorm x₁)
      ((F.supNorm_le_iff (norm_nonneg _)).mpr fun y ↦ hx₁ (mem_univ y))
  rw [hsup] at hFx₁
  have hne : x₁ ≠ x₀ := fun h ↦ by
    rw [h, hx₀, norm_zero] at hFx₁
    exact zero_ne_one hFx₁
  have hd : 0 < dist x₁ x₀ := dist_pos.mpr hne
  have hle : 1 ≤ F.lipConst * dist x₁ x₀ := by
    have hdiff : ‖F x₁ - F x₀‖ = 1 := by rw [hx₀, sub_zero, hFx₁]
    exact hdiff ▸ F.norm_sub_apply_le_lipConst_mul_dist x₁ x₀
  by_contra hle0
  push Not at hle0
  have h0 : F.lipConst = 0 := le_antisymm hle0 F.lipConst_nonneg
  rw [h0, zero_mul] at hle
  linarith

private noncomputable def tentFun {X : Type*} [MetricSpace X] [CompactSpace X]
    (M L : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L) (x₀ : X) : LipschitzSum X ℂ :=
  LipschitzSum.ofIsLipschitz
    (fun x ↦ ((M * max (1 - L * dist x x₀) 0 : ℝ) : ℂ))
    (Metric.isLipschitz_iff_exists_real.mpr ⟨M * L, mul_nonneg hM hL, fun x y ↦ by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub,
        abs_mul, abs_of_nonneg hM]
      refine (mul_le_mul_of_nonneg_left ?_ hM).trans_eq (mul_assoc _ _ _).symm
      have hmax : |max (1 - L * dist x x₀) 0 - max (1 - L * dist y x₀) 0| ≤
          |(1 - L * dist x x₀) - (1 - L * dist y x₀)| :=
        abs_max_sub_max_le_abs _ _ _
      have hlin : (1 - L * dist x x₀) - (1 - L * dist y x₀) = L * (dist y x₀ - dist x x₀) := by
        ring
      rw [hlin, abs_mul, abs_of_nonneg hL] at hmax
      exact hmax.trans (mul_le_mul_of_nonneg_left
        (by simpa [dist_comm] using abs_dist_sub_le y x x₀) hL)⟩)

@[simp]
private lemma tentFun_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    (M L : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L) (x₀ x : X) :
    tentFun M L hM hL x₀ x = ((M * max (1 - L * dist x x₀) 0 : ℝ) : ℂ) :=
  LipschitzSum.ofIsLipschitz_apply _ _ x

private lemma exists_unit_rotation_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : E} (hv : v ≠ 0) {M : ℝ} (hM : 0 < M) :
    ∃ (θ : ℝ), 0 < θ ∧ θ < Real.pi ∧
      let a : E := (‖v‖ : ℂ)⁻¹ • v
      let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      ‖a‖ = 1 ∧ v = (‖v‖ : ℂ) • a ∧ ‖ζ‖ = 1 ∧ ζ.im ≠ 0 ∧ M < ‖v + (M : ℂ) • (ζ • a)‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let a : E := (‖v‖ : ℂ)⁻¹ • v
  have ha_norm : ‖a‖ = 1 := by
    dsimp [a]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      inv_mul_cancel₀ hv_pos.ne']
  have hv_eq : v = (‖v‖ : ℂ) • a := by
    rw [show a = (‖v‖ : ℂ)⁻¹ • v from rfl, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne'), one_smul]
  have ha_val : ‖v + (M : ℂ) • a‖ = ‖v‖ + M := by
    have hsum : v + (M : ℂ) • a = ((‖v‖ + M : ℝ) : ℂ) • a := by
      conv_lhs => lhs; rw [hv_eq]
      rw [← add_smul, ← Complex.ofReal_add]
    rw [hsum, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ha_norm, mul_one]
  have hcont : Continuous (fun e : E ↦ ‖v + (M : ℂ) • e‖) :=
    (continuous_const.add (continuous_const.smul continuous_id)).norm
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (‖v‖ / 2) (half_pos hv_pos)
  have hexp_cont : ContinuousAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) 0 :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hexp_cont δ hδ_pos
  let θ : ℝ := min (Real.pi / 2) (η / 2)
  have hθ_pos : 0 < θ := lt_min (half_pos Real.pi_pos) (half_pos hη_pos)
  have hθ_lt_pi : θ < Real.pi := (min_le_left _ _).trans_lt (half_lt_self Real.pi_pos)
  have hθ_lt_η : dist θ 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hη_pos)
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, mul_comm Complex.I]
  have hζ_im : ζ.im ≠ 0 := by
    have hmul : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
    rw [show ζ = Complex.exp ((θ : ℂ) * Complex.I) by dsimp [ζ]; rw [hmul], Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add]
    exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
  have hζ_dist : dist (ζ • a) a < δ := by
    rw [dist_eq_norm, show ζ • a - a = (ζ - 1) • a by rw [sub_smul, one_smul], norm_smul,
      ha_norm, mul_one, ← dist_eq_norm]
    simpa [ζ] using hη hθ_lt_η
  have hrot_gt : M < ‖v + (M : ℂ) • (ζ • a)‖ := by
    have h1 := hδ hζ_dist
    rw [Real.dist_eq, abs_sub_lt_iff] at h1
    linarith only [ha_val, h1.2, hv_pos]
  exact ⟨θ, hθ_pos, hθ_lt_pi, ha_norm, hv_eq, hζ_norm, hζ_im, hrot_gt⟩

private lemma duality_imaginary_absurd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v a c₀ : E} {M β : ℝ} {ζ : ℂ}
    (ha_norm : ‖a‖ = 1) (hv_eq : v = (‖v‖ : ℂ) • a) (hv_pos : 0 < ‖v‖)
    (hζ_norm : ‖ζ‖ = 1) (hζ_im : ζ.im ≠ 0) (hζ_ne : ζ ≠ 0)
    (hc₀_eq : c₀ = v + ((M * β : ℝ) : ℂ) • (ζ • a))
    (hc₀_add_norm : ‖c₀ + ζ • a‖ = ‖c₀‖ + 1) : False := by
  have hrot_norm : ‖ζ⁻¹ • c₀ + a‖ = ‖c₀‖ + 1 := by
    have h1 : ζ⁻¹ • c₀ + a = ζ⁻¹ • (c₀ + ζ • a) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hζ_ne, one_smul]
    rw [h1, norm_smul, norm_inv, hζ_norm, inv_one, one_mul, hc₀_add_norm]
  obtain ⟨τ, hτ_norm, hτ_eval⟩ := exists_dual_vector'' ℂ (ζ⁻¹ • c₀ + a)
  have hτ_val : τ (ζ⁻¹ • c₀) + τ a = ((‖c₀‖ + 1 : ℝ) : ℂ) := by
    rw [← map_add, hτ_eval, hrot_norm]
    push_cast
    rfl
  have hτ_c_le : (τ (ζ⁻¹ • c₀)).re ≤ ‖c₀‖ := by
    calc (τ (ζ⁻¹ • c₀)).re ≤ ‖τ (ζ⁻¹ • c₀)‖ := Complex.re_le_norm _
      _ ≤ ‖τ‖ * ‖ζ⁻¹ • c₀‖ := τ.le_opNorm _
      _ ≤ 1 * ‖ζ⁻¹ • c₀‖ := mul_le_mul_of_nonneg_right hτ_norm (norm_nonneg _)
      _ = ‖c₀‖ := by rw [one_mul, norm_smul, norm_inv, hζ_norm, inv_one, one_mul]
  have hτ_a_le : (τ a).re ≤ 1 := by
    calc (τ a).re ≤ ‖τ a‖ := Complex.re_le_norm _
      _ ≤ ‖τ‖ * ‖a‖ := τ.le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul hτ_norm ha_norm.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hτ_re_eq : (τ (ζ⁻¹ • c₀)).re + (τ a).re = ‖c₀‖ + 1 := by
    simpa using congrArg Complex.re hτ_val
  have hτ_a_re : (τ a).re = 1 := by linarith only [hτ_c_le, hτ_a_le, hτ_re_eq]
  have hτ_c_re : (τ (ζ⁻¹ • c₀)).re = ‖c₀‖ := by linarith only [hτ_a_re, hτ_re_eq]
  have hτ_a_im : (τ a).im = 0 := by
    have hnorm_sq : ‖τ a‖ ^ 2 ≤ 1 ^ 2 := by
      have hle : ‖τ a‖ ≤ 1 := (τ.le_opNorm a).trans (by rw [ha_norm, mul_one]; exact hτ_norm)
      exact sq_le_sq' (by linarith only [norm_nonneg (τ a)]) hle
    have hsq : (τ a).re ^ 2 + (τ a).im ^ 2 = ‖τ a‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    rw [hτ_a_re, one_pow] at hsq
    nlinarith [sq_nonneg (τ a).im]
  have hτ_a : τ a = 1 := Complex.ext hτ_a_re hτ_a_im
  have hτ_c_im : (τ (ζ⁻¹ • c₀)).im = 0 := by
    have hle : ‖τ (ζ⁻¹ • c₀)‖ ≤ ‖c₀‖ := by
      calc ‖τ (ζ⁻¹ • c₀)‖ ≤ ‖τ‖ * ‖ζ⁻¹ • c₀‖ := τ.le_opNorm _
        _ ≤ 1 * ‖ζ⁻¹ • c₀‖ := mul_le_mul_of_nonneg_right hτ_norm (norm_nonneg _)
        _ = ‖c₀‖ := by rw [one_mul, norm_smul, norm_inv, hζ_norm, inv_one, one_mul]
    have hnorm_sq : ‖τ (ζ⁻¹ • c₀)‖ ^ 2 ≤ ‖c₀‖ ^ 2 :=
      sq_le_sq' (by linarith only [norm_nonneg (τ (ζ⁻¹ • c₀)), norm_nonneg c₀]) hle
    have hsq : (τ (ζ⁻¹ • c₀)).re ^ 2 + (τ (ζ⁻¹ • c₀)).im ^ 2 = ‖τ (ζ⁻¹ • c₀)‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    rw [hτ_c_re] at hsq
    nlinarith [sq_nonneg (τ (ζ⁻¹ • c₀)).im]
  have hτ_c : τ (ζ⁻¹ • c₀) = (‖c₀‖ : ℂ) := Complex.ext hτ_c_re hτ_c_im
  have hτ_c₀_lhs : τ c₀ = ζ * (‖c₀‖ : ℂ) := by
    calc τ c₀ = τ (ζ • (ζ⁻¹ • c₀)) := by rw [smul_smul, mul_inv_cancel₀ hζ_ne, one_smul]
      _ = ζ * τ (ζ⁻¹ • c₀) := by rw [map_smul, smul_eq_mul]
      _ = ζ * (‖c₀‖ : ℂ) := by rw [hτ_c]
  have hτ_c₀_rhs : τ c₀ = (‖v‖ : ℂ) + ((M * β : ℝ) : ℂ) * ζ := by
    conv_lhs => rw [hc₀_eq, map_add, hv_eq]
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hτ_a]
    ring
  have hcomplex_eq : (‖v‖ : ℂ) = ζ * ((‖c₀‖ - M * β : ℝ) : ℂ) := by
    have h1 : (‖v‖ : ℂ) + ((M * β : ℝ) : ℂ) * ζ = ζ * (‖c₀‖ : ℂ) :=
      hτ_c₀_rhs.symm.trans hτ_c₀_lhs
    rw [Complex.ofReal_sub]
    linear_combination h1
  have him_eq : (0 : ℝ) = ζ.im * (‖c₀‖ - M * β) := by
    have h := congrArg Complex.im hcomplex_eq
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using h
  have hdiff_zero : ‖c₀‖ - M * β = 0 :=
    (mul_eq_zero.mp him_eq.symm).resolve_left hζ_im
  rw [hdiff_zero, Complex.ofReal_zero, mul_zero] at hcomplex_eq
  exact hv_pos.ne' (Complex.ofReal_eq_zero.mp hcomplex_eq)

/-- Zero-preservation lemma: if `U` acts as a weighted composition on elementary tensors and `F`
satisfies `F.supNorm = 1` and `F x₀ = 0`, then `U F (φ.symm x₀) = 0`. -/
theorem lemma_zerotozero {X₁ X₂ E₁ E₂ : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [MetricSpace X₂] [CompactSpace X₂]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (U : LipschitzSum X₁ E₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ E₂) (ψ : E₁ ≃ₗᵢ[ℂ] E₂) (φ : X₂ ≃ᵢ X₁)
    (hU : ∀ (f : LipschitzSum X₁ ℂ) (e : E₁) (y : X₂),
      U (LipschitzSum.tensor f e) y = ψ (f (φ y) • e))
    {x₀ : X₁} {F : LipschitzSum X₁ E₁} (hFsup : F.supNorm = 1) (hFx₀ : F x₀ = 0) :
    U F (φ.symm x₀) = 0 := by
  have _ : Nonempty X₁ := ⟨x₀⟩
  let y₀ : X₂ := φ.symm x₀
  have _ : Nonempty X₂ := ⟨y₀⟩
  have hφy₀ : φ y₀ = x₀ := φ.apply_symm_apply x₀
  have hFlip : 0 < F.lipConst := lipConst_pos_of_supNorm_eq_one_of_apply_eq_zero hFsup hFx₀
  by_contra hne0
  change U F y₀ ≠ 0 at hne0
  have hUFy₀_pos : 0 < ‖U F y₀‖ := norm_pos_iff.mpr hne0
  let M : ℝ := (U F).supNorm + 1
  have hM_gt_one : 1 < M := by
    have hsup_pos : 0 < (U F).supNorm :=
      lt_of_lt_of_le hUFy₀_pos ((U F).norm_apply_le_supNorm y₀)
    dsimp [M]
    linarith only [hsup_pos]
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt_one
  obtain ⟨θ, -, -, ha_norm, hUFy₀_eq, hζ_norm, hζ_im, hrot_gt⟩ :=
    exists_unit_rotation_near hne0 hM_pos
  let a : E₂ := (‖U F y₀‖ : ℂ)⁻¹ • U F y₀
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  let eθ : E₁ := ψ.symm (ζ • a)
  have hψeθ : ψ eθ = ζ • a := ψ.apply_symm_apply (ζ • a)
  have heθ_norm : ‖eθ‖ = 1 := by
    rw [← ψ.norm_map eθ, hψeθ, norm_smul, hζ_norm, ha_norm, mul_one]
  have hψeθ_norm : ‖ψ eθ‖ = 1 := by rw [ψ.norm_map, heθ_norm]
  let g : ℕ → LipschitzSum X₁ ℂ := fun n ↦
    tentFun M ((n + 1 : ℝ) * F.lipConst) hM_pos.le
      (mul_nonneg (by positivity) hFlip.le) x₀
  let H : ℕ → LipschitzSum X₁ E₁ := fun n ↦ F + LipschitzSum.tensor (g n) eθ
  have hH_self : ∀ n : ℕ, H n x₀ = (M : ℂ) • eθ := fun n ↦ by simp [H, g, hFx₀]
  have hH_norm_self : ∀ n : ℕ, ‖H n x₀‖ = M := fun n ↦ by
    rw [hH_self n, norm_smul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, heθ_norm, mul_one]
  have hH_lt_of_ne : ∀ (n : ℕ) {x : X₁}, x ≠ x₀ → ‖H n x‖ < M := fun n x hx ↦ by
    have hdx : 0 < dist x x₀ := dist_pos.mpr hx
    by_cases hlin : 0 ≤ 1 - (n + 1 : ℝ) * F.lipConst * dist x x₀
    · have hgx : g n x = ((M * (1 - (n + 1 : ℝ) * F.lipConst * dist x x₀) : ℝ) : ℂ) := by
        simp [g, max_eq_left hlin]
      have hFx_le : ‖F x‖ ≤ F.lipConst * dist x x₀ := by
        simpa [hFx₀] using F.norm_sub_apply_le_lipConst_mul_dist x x₀
      have hg_norm : ‖g n x • eθ‖ = M * (1 - (n + 1 : ℝ) * F.lipConst * dist x x₀) := by
        rw [hgx, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hM_pos.le hlin), heθ_norm, mul_one]
      have hneg_term : (1 - (n + 1 : ℝ) * M) * F.lipConst * dist x x₀ < 0 := by
        have h1nM : 1 < (n + 1 : ℝ) * M := by nlinarith [show (1 : ℝ) ≤ n + 1 by linarith]
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h1nM) hFlip) hdx
      simp only [H, LipschitzSum.add_apply, LipschitzSum.tensor_apply]
      have htri : ‖F x + g n x • eθ‖ ≤ ‖F x‖ + ‖g n x • eθ‖ := norm_add_le _ _
      linarith only [htri, hFx_le, hg_norm, hneg_term]
    · push Not at hlin
      have hgx : g n x = 0 := by simp [g, max_eq_right hlin.le]
      have hFx_le : ‖F x‖ ≤ 1 := hFsup ▸ F.norm_apply_le_supNorm x
      simp only [H, LipschitzSum.add_apply, LipschitzSum.tensor_apply, hgx, zero_smul, add_zero]
      linarith only [hFx_le, hM_gt_one]
  have hH_sup : ∀ n : ℕ, (H n).supNorm = M := fun n ↦
    le_antisymm
      (((H n).supNorm_le_iff hM_pos.le).mpr fun x ↦ by
        rcases eq_or_ne x x₀ with rfl | hx
        · exact (hH_norm_self n).le
        · exact (hH_lt_of_ne n hx).le)
      ((hH_norm_self n) ▸ (H n).norm_apply_le_supNorm x₀)
  have hH_peak : ∀ (n : ℕ) (x : X₁), ‖H n x‖ = (H n).supNorm → x = x₀ := fun n x hx ↦ by
    by_contra hne
    have hlt := hH_lt_of_ne n hne
    rw [hH_sup n] at hx
    linarith only [hlt, hx]
  have hS_ex : ∀ n : ℕ, ∃ (U_n : Set E₁) (T_n : Set (LipschitzMap X₁ E₁)),
      Set.IsMyersTSet U_n ∧ Set.IsMyersTSet T_n ∧
      Set.IsMyersTSet (tSetSlice x₀ U_n T_n) ∧ H n ∈ tSetSlice x₀ U_n T_n := fun n ↦ by
    obtain ⟨S_n, hS_n, hHnS⟩ := Set.exists_mem_isMyersTSet (H n)
    obtain ⟨x_n, U_n, T_n, hUn, hTn, hSn_eq⟩ := prop_3_1 hS_n
    rw [hSn_eq] at hS_n hHnS
    have hxn : x_n = x₀ := hH_peak n x_n (mem_tSetSlice_iff.mp hHnS).2.1
    subst hxn
    exact ⟨U_n, T_n, hUn, hTn, hS_n, hHnS⟩
  choose U_n T_n hUn hTn hSn_tset hHnS using hS_ex
  have heθ_in_Un : ∀ n : ℕ, eθ ∈ U_n n := fun n ↦ by
    have hmem : (M : ℝ) • eθ ∈ U_n n := by
      simpa [hH_self n, Complex.real_smul] using (mem_tSetSlice_iff.mp (hHnS n)).1
    have hsmul := lemma_mreal (hUn n) (inv_nonneg.mpr hM_pos.le) hmem
    rwa [smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul] at hsmul
  have hconst_in_Sn : ∀ n : ℕ, LipschitzSum.const eθ ∈ tSetSlice x₀ (U_n n) (T_n n) := fun n ↦
    mem_tSetSlice_iff.mpr
      ⟨by simpa using heθ_in_Un n, by simp, isMyersTSet_mem_of_norm_eq_zero (hTn n) (by simp)⟩
  have hU_push : ∀ n : ℕ, ∃ (y_n : X₂) (V_n : Set E₂),
      Set.IsMyersTSet V_n ∧
      ψ eθ ∈ V_n ∧
      U (H n) y_n ∈ V_n ∧
      ‖U (H n) y_n‖ = (U (H n)).supNorm := fun n ↦ by
    have himg : Set.IsMyersTSet (U '' tSetSlice x₀ (U_n n) (T_n n)) :=
      lemma_isop_complex U (hSn_tset n)
    obtain ⟨y_n, V_n, T'_n, hVn, -, himg_eq⟩ := prop_3_1 himg
    have hUconst : U (LipschitzSum.const eθ) = LipschitzSum.const (ψ eθ) := by
      ext y
      rw [← tensor_one eθ, hU 1 eθ y]
      simp
    have hconst_mem : LipschitzSum.const (ψ eθ) ∈ tSetSlice y_n V_n T'_n := by
      rw [← himg_eq, ← hUconst]
      exact ⟨LipschitzSum.const eθ, hconst_in_Sn n, rfl⟩
    have hUH_mem : U (H n) ∈ tSetSlice y_n V_n T'_n := by
      rw [← himg_eq]
      exact ⟨H n, hHnS n, rfl⟩
    exact ⟨y_n, V_n, hVn, by simpa using (mem_tSetSlice_iff.mp hconst_mem).1,
      (mem_tSetSlice_iff.mp hUH_mem).1, (mem_tSetSlice_iff.mp hUH_mem).2.1⟩
  choose y_n V_n hVn hψeθ_Vn hUH_Vn hUH_sup using hU_push
  have hUH_apply : ∀ (n : ℕ) (y : X₂),
      U (H n) y = U F y + g n (φ y) • ψ eθ := fun n y ↦ by
    simp only [H, map_add, LipschitzSum.add_apply, hU (g n) eθ y, map_smul]
  have hr_nonneg : ∀ n : ℕ, 0 ≤ 1 - (n + 1 : ℝ) * F.lipConst * dist (φ (y_n n)) x₀ := by
    intro n
    by_contra hneg
    push Not at hneg
    have hgn0 : g n (φ (y_n n)) = 0 := by simp [g, max_eq_right hneg.le]
    have hle : (U (H n)).supNorm < M := by
      rw [← hUH_sup n, hUH_apply n (y_n n), hgn0, zero_smul, add_zero]
      exact ((U F).norm_apply_le_supNorm (y_n n)).trans_lt (by dsimp [M]; linarith only)
    have hge : M < (U (H n)).supNorm := by
      have h0 : U (H n) y₀ = U F y₀ + (M : ℂ) • ψ eθ := by
        rw [hUH_apply n y₀, hφy₀]
        simp [g]
      calc M < ‖U F y₀ + (M : ℂ) • ψ eθ‖ := by simpa [hψeθ] using hrot_gt
        _ = ‖U (H n) y₀‖ := by rw [h0]
        _ ≤ (U (H n)).supNorm := (U (H n)).norm_apply_le_supNorm y₀
    linarith only [hle, hge]
  have hy_tendsto : Tendsto y_n atTop (𝓝 y₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hbound : ∀ n : ℕ, dist (y_n n) y₀ ≤ ((n + 1 : ℝ) * F.lipConst)⁻¹ := fun n ↦ by
      have h1 : (n + 1 : ℝ) * F.lipConst * dist (φ (y_n n)) x₀ ≤ 1 := by
        linarith only [hr_nonneg n]
      have hpos : 0 < (n + 1 : ℝ) * F.lipConst := mul_pos (by positivity) hFlip
      have hd_eq : dist (y_n n) y₀ = dist (φ (y_n n)) x₀ := by
        rw [← hφy₀, φ.dist_eq (y_n n) y₀]
      calc dist (y_n n) y₀ = dist (φ (y_n n)) x₀ := hd_eq
        _ = ((n + 1 : ℝ) * F.lipConst)⁻¹ * ((n + 1 : ℝ) * F.lipConst * dist (φ (y_n n)) x₀) := by
            field_simp [hpos.ne']
        _ ≤ ((n + 1 : ℝ) * F.lipConst)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
        _ = ((n + 1 : ℝ) * F.lipConst)⁻¹ := mul_one _
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) * F.lipConst)⁻¹) atTop (𝓝 0) := by
      have hnat : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * F.lipConst) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hFlip
      exact tendsto_inv_atTop_zero.comp hnat
    exact squeeze_zero (fun _ ↦ dist_nonneg) hbound hinv
  let r : ℕ → ℝ := fun n ↦ 1 - (n + 1 : ℝ) * F.lipConst * dist (φ (y_n n)) x₀
  have hr_mem : ∀ n : ℕ, r n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨hr_nonneg n, sub_le_self 1 (by positivity)⟩
  obtain ⟨β, hβ, k, hk_mono, hk_tendsto⟩ := isCompact_Icc.tendsto_subseq hr_mem
  let c_n : ℕ → E₂ := fun m ↦ U (H (k m)) (y_n (k m))
  let c₀ : E₂ := U F y₀ + ((M * β : ℝ) : ℂ) • ψ eθ
  have hc_eq : ∀ m : ℕ, c_n m = U F (y_n (k m)) + ((M * r (k m) : ℝ) : ℂ) • ψ eθ := by
    intro m
    have hg_val : g (k m) (φ (y_n (k m))) = ((M * r (k m) : ℝ) : ℂ) := by
      simp only [g, r, tentFun_apply, max_eq_left (hr_nonneg (k m))]
    dsimp only [c_n]
    rw [hUH_apply, hg_val]
  have hc_tendsto : Tendsto c_n atTop (𝓝 c₀) := by
    have hUF_tendsto : Tendsto (fun m ↦ U F (y_n (k m))) atTop (𝓝 (U F y₀)) :=
      (U F).continuous.continuousAt.tendsto.comp (hy_tendsto.comp hk_mono.tendsto_atTop)
    have hr_complex : Tendsto (fun m ↦ ((M * r (k m) : ℝ) : ℂ)) atTop (𝓝 ((M * β : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hk_tendsto)
    exact (hUF_tendsto.add (hr_complex.smul tendsto_const_nhds)).congr fun m ↦ (hc_eq m).symm
  have hc_add_norm : ∀ m : ℕ, ‖c_n m + ψ eθ‖ = ‖c_n m‖ + ‖ψ eθ‖ := fun m ↦ by
    have hlist :=
      (Set.isMyersTSetProperty_iff.mp (hVn (k m)).property) [c_n m, ψ eθ] fun z hz ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hUH_Vn (k m)
      · exact hψeθ_Vn (k m)
    simpa [List.sum_cons, List.map_cons, add_assoc] using hlist
  have hc₀_add_norm : ‖c₀ + ψ eθ‖ = ‖c₀‖ + ‖ψ eθ‖ :=
    tendsto_nhds_unique ((hc_tendsto.add tendsto_const_nhds).norm)
      (Filter.Tendsto.congr (fun m ↦ (hc_add_norm m).symm)
        (hc_tendsto.norm.add tendsto_const_nhds))
  exact duality_imaginary_absurd (v := U F y₀) (a := a) (c₀ := c₀) (M := M) (β := β) (ζ := ζ)
    ha_norm hUFy₀_eq hUFy₀_pos hζ_norm hζ_im (Complex.exp_ne_zero _)
    (by dsimp only [c₀]; rw [hψeθ]) (by rw [← hψeθ, ← hψeθ_norm]; exact hc₀_add_norm)

/-- Every surjective `ℂ`-linear isometry `U : LipschitzSum X₁ E₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ E₂`
acting as `U (f ⊗ e) y = ψ (f (φ y) • e)` on elementary tensors satisfies
`U F y = ψ (F (φ y))` for all `F : LipschitzSum X₁ E₁` and `y : X₂`. -/
theorem prop_3_6 {X₁ X₂ E₁ E₂ : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [MetricSpace X₂] [CompactSpace X₂]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (U : LipschitzSum X₁ E₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ E₂) (ψ : E₁ ≃ₗᵢ[ℂ] E₂) (φ : X₂ ≃ᵢ X₁)
    (hU : ∀ (f : LipschitzSum X₁ ℂ) (e : E₁) (y : X₂),
      U (LipschitzSum.tensor f e) y = ψ (f (φ y) • e))
    (F : LipschitzSum X₁ E₁) (y : X₂) :
    U F y = ψ (F (φ y)) := by
  let x : X₁ := φ y
  have hx_symm : φ.symm x = y := φ.symm_apply_apply y
  have hconst_eval : U (LipschitzSum.const (F x)) y = ψ (F x) := by
    rw [← tensor_one (F x), hU 1 (F x) y]
    simp [x]
  let G : LipschitzSum X₁ E₁ := F - LipschitzSum.const (F x)
  have hGx : G x = 0 := by simp [G]
  have hF_split : F = G + LipschitzSum.const (F x) := by
    dsimp [G]
    abel
  by_cases hG0 : G.supNorm = 0
  · have hG_zero : G = 0 := by
      ext z
      exact norm_eq_zero.mp (le_antisymm (hG0 ▸ G.norm_apply_le_supNorm z) (norm_nonneg _))
    calc U F y = U (G + LipschitzSum.const (F x)) y := congrArg (fun K ↦ U K y) hF_split
      _ = U (LipschitzSum.const (F x)) y := by rw [hG_zero, zero_add]
      _ = ψ (F (φ y)) := hconst_eval
  · have hG_pos : 0 < G.supNorm := lt_of_le_of_ne G.supNorm_nonneg (Ne.symm hG0)
    have hH_sup : ((G.supNorm : ℂ)⁻¹ • G).supNorm = 1 := by
      rw [LipschitzSum.supNorm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hG_pos.le, inv_mul_cancel₀ hG_pos.ne']
    have hHx : ((G.supNorm : ℂ)⁻¹ • G) x = 0 := by simp [hGx]
    have hUHy : U ((G.supNorm : ℂ)⁻¹ • G) y = 0 := by
      rw [← hx_symm]
      exact lemma_zerotozero U ψ φ hU hH_sup hHx
    have hUGy : U G y = 0 := by
      have hG_smul : G = (G.supNorm : ℂ) • ((G.supNorm : ℂ)⁻¹ • G) := by
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hG_pos.ne'), one_smul]
      calc U G y = U ((G.supNorm : ℂ) • ((G.supNorm : ℂ)⁻¹ • G)) y :=
            congrArg (fun K ↦ U K y) hG_smul
        _ = (G.supNorm : ℂ) • U ((G.supNorm : ℂ)⁻¹ • G) y := by
            rw [map_smul, LipschitzSum.smul_apply]
        _ = 0 := by rw [hUHy, smul_zero]
    calc U F y = U (G + LipschitzSum.const (F x)) y := congrArg (fun K ↦ U K y) hF_split
      _ = U G y + U (LipschitzSum.const (F x)) y := by rw [map_add, LipschitzSum.add_apply]
      _ = ψ (F (φ y)) := by rw [hUGy, zero_add, hconst_eval]

/-- Surjective-morphism version of `prop_3_6` for `LinearIsometry` / `Isometry` maps with
explicit surjectivity hypotheses. -/
theorem prop_3_6_of_surjective {X₁ X₂ E₁ E₂ : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [MetricSpace X₂] [CompactSpace X₂]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (U : LipschitzSum X₁ E₁ →ₗᵢ[ℂ] LipschitzSum X₂ E₂) (hUs : Function.Surjective U)
    (ψ : E₁ →ₗᵢ[ℂ] E₂) (hψs : Function.Surjective ψ)
    (φ : X₂ → X₁) (hφiso : Isometry φ) (hφs : Function.Surjective φ)
    (hU : ∀ (f : LipschitzSum X₁ ℂ) (e : E₁) (y : X₂),
      U (LipschitzSum.tensor f e) y = ψ (f (φ y) • e))
    (F : LipschitzSum X₁ E₁) (y : X₂) :
    U F y = ψ (F (φ y)) := by
  let Ue : LipschitzSum X₁ E₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ E₂ :=
    LinearIsometryEquiv.ofSurjective U hUs
  let ψe : E₁ ≃ₗᵢ[ℂ] E₂ := LinearIsometryEquiv.ofSurjective ψ hψs
  let φe : X₂ ≃ᵢ X₁ :=
    { toEquiv := Equiv.ofBijective φ ⟨hφiso.injective, hφs⟩
      isometry_toFun := hφiso }
  exact prop_3_6 Ue ψe φe hU F y

end ZeroToZeroAndExtension

end Papers.arxiv_2106_11546
