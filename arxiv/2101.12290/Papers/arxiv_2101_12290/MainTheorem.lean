module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamar Chidiac, Winfried Hochstättler,
   "Independent Hyperplanes in Oriented Paving Matroids", arXiv:2101.12290v1,
   https://arxiv.org/abs/2101.12290. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.FolkmanLawrence
public import PaperLib.Combinatorics.Matroid.Simplification
public import Mathlib.Algebra.BigOperators.Finprod
public import Papers.arxiv_2101_12290.Defs

import Mathlib.Data.Nat.Choose.Basic


/-!
# Topological Representation, Contraction, and Main Bounds (`arXiv:2101.12290v1` §1, §3)

This module formalizes Section 1 Theorem 1 (Topological Representation Theorem in rank `3`),
Section 1 Theorem 2, and the complete Section 3 inductive proof of Lamar Chidiac and Winfried
Hochstättler's *Independent Hyperplanes in Oriented Paving Matroids* (`arXiv:2101.12290v1`),
together with the Kelly–Moser `n ≥ 4 + r` analogue and unconditional existence of independent
hyperplanes.

## Axioms

All results in this module are proved purely under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Both the rank-`3` Folkman–Lawrence topological representation
theorem (`LineArrangement.folkman_lawrence_rank_three_representation`) and the Csima–Sawyer
pseudoline lower bound (`PaperLib.LineArrangement.csima_sawyer_crossing_pseudoline_bound`) are
proved in `PaperLib` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_12290.ReorientationEquivalent`: reorientation equivalence of chirotopes,
  with `refl`, `symm`, `trans`, and `toMatroid_eq`.
- `Papers.arxiv_2101_12290.topological_representation_chirotope_rank_three`,
  `Papers.arxiv_2101_12290.topological_representation_reorientationClass_rank_three`,
  `Papers.arxiv_2101_12290.topological_representation_rank_three`,
  `Papers.arxiv_2101_12290.topological_representation_simplification_rank_three`:
  Section 1 Theorem 1 for simple rank-`3` chirotopes, reorientation classes, and
  orientable matroids (plus the unconditional representation of `M.simplification` for arbitrary
  rank-`3` orientable matroids).
- `Papers.arxiv_2101_12290.not_exists_pseudolineArrangement_rep_parallelPair`:
  witness showing that Theorem 1 requires simplicity when demanding a bijection
  between ground elements and pseudolines.
- `Papers.arxiv_2101_12290.isIndepHyperplane_insert_of_contractElem`,
  `Papers.arxiv_2101_12290.isIndepHyperplane_contractElem_sdiff`,
  `Papers.arxiv_2101_12290.indepHyperplaneContractEquiv`,
  `Papers.arxiv_2101_12290.mul_ncard_indepHyperplane_eq_sum_contract`:
  Section 3 contraction-extension bijection and double-counting identity.
- `Papers.arxiv_2101_12290.indepHyperplaneBound`,
  `Papers.arxiv_2101_12290.oriented_paving_indep_hyperplane_nat_bound`,
  `Papers.arxiv_2101_12290.oriented_paving_indep_hyperplane_bound`,
  `Papers.arxiv_2101_12290.oriented_paving_kelly_moser_nat_bound`,
  `Papers.arxiv_2101_12290.exists_indepHyperplane_of_oriented_paving`:
  Theorem 2 (`12 / (13 * (r - 1)) * choose n (r - 2)` for `n ≥ 5 + r`), its
  Kelly–Moser `n ≥ 4 + r` counterpart (`6 / (7 * (r - 1)) * choose n (r - 2)`), and general
  existence for all orientable paving matroids of rank at least `3`.

## Source correspondence

In `Independent_hyperplanes_in_oriented_paving_matroids.tex`:

- Section 1 Theorem 1: `ReorientationEquivalent`,
  `topological_representation_chirotope_rank_three`,
  `topological_representation_reorientationClass_rank_three`,
  `topological_representation_rank_three`,
  `topological_representation_simplification_rank_three`, and
  `not_exists_pseudolineArrangement_rep_parallelPair`.
- Section 1 Theorem 2: `indepHyperplaneBound`,
  `oriented_paving_indep_hyperplane_nat_bound`, `oriented_paving_indep_hyperplane_bound`.
- Section 3: `isIndepHyperplane_insert_of_contractElem`,
  `isIndepHyperplane_contractElem_sdiff`, `indepHyperplaneContractEquiv`,
  `mul_ncard_indepHyperplane_eq_sum_contract`, `oriented_paving_kelly_moser_nat_bound`, and
  `exists_indepHyperplane_of_oriented_paving`.

## Formalization notes

In Section 1 Theorem 1 and the immediately following paragraph
(`arXiv:2101.12290v1`, lines 170–176), the paper states that any reorientation class of a rank-`3`
oriented matroid has a representation as a pseudoline arrangement in which the pseudolines
correspond to the elements of the oriented matroid and intersection points correspond to
hyperplanes. When the matroid is not simple (for example, contains parallel elements or loops),
distinct parallel elements map to the same pseudoline (and loops are deleted), so an
element-to-pseudoline bijection fails; `not_exists_pseudolineArrangement_rep_parallelPair` exhibits
the `4`-element rank-`3` chirotope `LineArrangement.parallelPairRankThreeChirotope` with parallel
pair `{0, 3}` for which no such bijective pseudoline arrangement exists. Adding `M.Simple` (or
passing to `M.simplification`, as in `topological_representation_simplification_rank_three`)
resolves the statement; in Theorem 2, `M.IsPaving` and `3 ≤ M.rank` imply
`M.Simple` automatically. Moreover, our formalization of Theorem 1 via
`LineArrangement.folkman_lawrence_rank_three_representation` establishes the incidence-preserving
and independent-hyperplane-to-simple-point correspondence stated in lines 170–175 and used in
Section 3 (lines 245–247), rather than a full oriented covector-lattice / cell-complex equivalence.
-/

public section

open Set Matroid
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2101_12290

/-! ### 1. Reorientation Equivalence and Topological Representation Theorem (Theorem 1) -/

section TopologicalRepresentation

/-- Two rank-`r` chirotopes `χ₁, χ₂` on `E` lie in the same *reorientation class* if `χ₂` is
obtained from `χ₁` by reorienting some subset `S : Set E`. -/
def ReorientationEquivalent {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    (χ₁ χ₂ : OrientedMatroid.Chirotope E r) : Prop :=
  ∃ S : Set E, χ₂ = χ₁.reorient S

/-- Definitional unfolding of `ReorientationEquivalent`. -/
theorem reorientationEquivalent_def {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    (χ₁ χ₂ : OrientedMatroid.Chirotope E r) :
    ReorientationEquivalent χ₁ χ₂ = (∃ S : Set E, χ₂ = χ₁.reorient S) := by rfl

/-- Characterization of `ReorientationEquivalent`. -/
@[simp, grind =]
theorem reorientationEquivalent_iff {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    (χ₁ χ₂ : OrientedMatroid.Chirotope E r) :
    ReorientationEquivalent χ₁ χ₂ ↔ ∃ S : Set E, χ₂ = χ₁.reorient S := by rfl

/-- Reorientation equivalence is reflexive (`S = ∅`). -/
theorem ReorientationEquivalent.refl {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    (χ : OrientedMatroid.Chirotope E r) : ReorientationEquivalent χ χ := by
  refine ⟨∅, ?_⟩
  ext x
  simp [OrientedMatroid.Chirotope.reorient_apply]

/-- Reorientation equivalence is symmetric (reorienting `S` twice restores `χ₁`). -/
theorem ReorientationEquivalent.symm {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    {χ₁ χ₂ : OrientedMatroid.Chirotope E r} (h : ReorientationEquivalent χ₁ χ₂) :
    ReorientationEquivalent χ₂ χ₁ := by
  classical
  obtain ⟨S, rfl⟩ := h
  refine ⟨S, ?_⟩
  ext x
  rw [OrientedMatroid.Chirotope.reorient_apply, OrientedMatroid.Chirotope.reorient_apply,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  have hprod : (∏ i : Fin r, (if x i ∈ S then (-1 : SignType) else 1) *
      (if x i ∈ S then (-1 : SignType) else 1)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : x i ∈ S <;> simp [hi]
  rw [hprod, one_mul]

/-- Reorientation equivalence is transitive (via symmetric difference `symmDiff S₁ S₂`). -/
theorem ReorientationEquivalent.trans {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    {χ₁ χ₂ χ₃ : OrientedMatroid.Chirotope E r}
    (h₁₂ : ReorientationEquivalent χ₁ χ₂) (h₂₃ : ReorientationEquivalent χ₂ χ₃) :
    ReorientationEquivalent χ₁ χ₃ := by
  classical
  obtain ⟨S₁, rfl⟩ := h₁₂
  obtain ⟨S₂, rfl⟩ := h₂₃
  refine ⟨symmDiff S₁ S₂, ?_⟩
  ext x
  rw [OrientedMatroid.Chirotope.reorient_apply, OrientedMatroid.Chirotope.reorient_apply,
    OrientedMatroid.Chirotope.reorient_apply, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h1 : x i ∈ S₁ <;> by_cases h2 : x i ∈ S₂ <;> simp [symmDiff, h1, h2]

/-- Reorientation-equivalent chirotopes share the same underlying matroid. -/
theorem ReorientationEquivalent.toMatroid_eq {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    {χ₁ χ₂ : OrientedMatroid.Chirotope E r} (h : ReorientationEquivalent χ₁ χ₂) :
    χ₁.toMatroid = χ₂.toMatroid := by
  obtain ⟨S, rfl⟩ := h
  exact (OrientedMatroid.Chirotope.reorient_toMatroid χ₁ S).symm

/-- **Theorem 1 (chirotope form)**: Every simple rank-`3` oriented matroid
`χ : OrientedMatroid.Chirotope E 3` admits a representation by a pseudoline arrangement `𝒜` in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ with incidence-preserving bijections between elements
and pseudolines and between hyperplanes and intersection vertices, matching independent
hyperplanes to simple points (formalizing the incidence and simple-point correspondence of lines
170–175 used in Section 3, rather than full oriented covector-lattice / cell-complex
equivalence). -/
theorem topological_representation_chirotope_rank_three
    {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (hsimple : χ.toMatroid.Simple) :
    ∃ 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))),
      IsPseudolineArrangement 𝒜 ∧
      ∃ (eL : E ≃ ↥𝒜)
        (eV : ↥{H : Set E | χ.toMatroid.IsHyperplane H} ≃ ↥(LineArrangement.vertices 𝒜)),
        (∀ (x : E) (H : ↥{H : Set E | χ.toMatroid.IsHyperplane H}),
          x ∈ H.1 ↔ (eV H).1 ∈ (eL x).1) ∧
        {H : Set E | IsIndepHyperplane χ.toMatroid H}.ncard =
          {p | IsSimplePoint 𝒜 p}.ncard := by
  obtain ⟨𝒜, hfin, hcross, hnotp, eL, eV, hinc⟩ :=
    LineArrangement.folkman_lawrence_rank_three_representation χ hsimple
  refine ⟨𝒜, isPseudolineArrangement_iff_not_isPencil.mpr ⟨hfin, hcross, hnotp⟩, eL, eV, hinc, ?_⟩
  let eL' : ↥χ.toMatroid.E ≃ ↥𝒜 := (Equiv.Set.univ E).trans eL
  have hinc' : ∀ (x : χ.toMatroid.E) (H : ↥{H : Set E | χ.toMatroid.IsHyperplane H}),
      x.1 ∈ H.1 ↔ (eV H).1 ∈ (eL' x).1 := fun x H ↦ hinc x.1 H
  have hcnt := LineArrangement.ncard_indepHyperplane_eq_pointCount_of_rep
    (OrientedMatroid.Chirotope.toMatroid_rank χ) eL' eV hinc'
  have hind_eq : {H : Set E | IsIndepHyperplane χ.toMatroid H} =
      {H : Set E | χ.toMatroid.IsHyperplane H ∧ χ.toMatroid.Indep H} := by
    ext H
    simp [isIndepHyperplane_iff]
  rw [hind_eq, hcnt, ← ncard_isSimplePoint_eq_pointCountOfMultiplicity]

/-- **Theorem 1 (reorientation-class form)**: One pseudoline arrangement `𝒜`
simultaneously gives the incidence and simple-point representation for every chirotope `χ'` in the
reorientation class of a simple rank-`3` chirotope `χ` (matching lines 170–175 and 245–247 of the
paper rather than full oriented covector-lattice / cell-complex equivalence). -/
theorem topological_representation_reorientationClass_rank_three
    {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (hsimple : χ.toMatroid.Simple) :
    ∃ 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))),
      IsPseudolineArrangement 𝒜 ∧
      ∃ (eL : E ≃ ↥𝒜)
        (eV : ↥{H : Set E | χ.toMatroid.IsHyperplane H} ≃ ↥(LineArrangement.vertices 𝒜)),
        (∀ (x : E) (H : ↥{H : Set E | χ.toMatroid.IsHyperplane H}),
          x ∈ H.1 ↔ (eV H).1 ∈ (eL x).1) ∧
        {H : Set E | IsIndepHyperplane χ.toMatroid H}.ncard =
          {p | IsSimplePoint 𝒜 p}.ncard ∧
        ∀ χ' : OrientedMatroid.Chirotope E 3, ReorientationEquivalent χ χ' →
          χ'.toMatroid = χ.toMatroid := by
  obtain ⟨𝒜, hA, eL, eV, hinc, hcnt⟩ :=
    topological_representation_chirotope_rank_three χ hsimple
  exact ⟨𝒜, hA, eL, eV, hinc, hcnt, fun χ' hre ↦ hre.toMatroid_eq.symm⟩

/-- **Theorem 1 (orientable-matroid form)**: Every simple orientable matroid `M`
of rank `3` admits a pseudoline arrangement representation preserving element/hyperplane
incidences and matching independent hyperplanes to simple points. -/
theorem topological_representation_rank_three {α : Type*} {M : Matroid α}
    (hO : M.IsOrientable) (hsimple : M.Simple) (hr : M.rank = 3) :
    ∃ 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))),
      IsPseudolineArrangement 𝒜 ∧
      M.E.ncard = 𝒜.ncard ∧
      {H : Set α | IsIndepHyperplane M H}.ncard = {p | IsSimplePoint 𝒜 p}.ncard ∧
      ∃ (eL : ↥M.E ≃ ↥𝒜)
        (eV : ↥{H : Set α | M.IsHyperplane H} ≃ ↥(LineArrangement.vertices 𝒜)),
        ∀ (x : M.E) (H : ↥{H : Set α | M.IsHyperplane H}),
          x.1 ∈ H.1 ↔ (eV H).1 ∈ (eL x).1 := by
  obtain ⟨𝒜, hfin, hcross, hnotp, hcardE, hcardH, eL, eV, hinc⟩ :=
    LineArrangement.isOrientable_simple_rank_three_exists_crossingArrangement hO hsimple hr
  have hind_eq : {H : Set α | IsIndepHyperplane M H} =
      {H : Set α | M.IsHyperplane H ∧ M.Indep H} := by
    ext H
    simp [isIndepHyperplane_iff]
  refine ⟨𝒜, isPseudolineArrangement_iff_not_isPencil.mpr ⟨hfin, hcross, hnotp⟩,
    hcardE, ?_, eL, eV, hinc⟩
  rw [hind_eq, hcardH, ncard_isSimplePoint_eq_pointCountOfMultiplicity]

/-- **Unconditional representation of the simplification**: For *every* orientable matroid `M` of
rank `3` (without assuming `M.Simple`), its simplification `M.simplification` is orientable,
simple, and of rank `3`, and hence admits a pseudoline arrangement representation. -/
theorem topological_representation_simplification_rank_three {α : Type*} {M : Matroid α}
    (hO : M.IsOrientable) (hr : M.rank = 3) :
    M.simplification.IsOrientable ∧
    M.simplification.Simple ∧
    M.simplification.rank = 3 ∧
    ∃ 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))),
      IsPseudolineArrangement 𝒜 ∧
      M.simplification.E.ncard = 𝒜.ncard ∧
      {H : Set α | IsIndepHyperplane M.simplification H}.ncard =
        {p | IsSimplePoint 𝒜 p}.ncard ∧
      ∃ (eL : ↥M.simplification.E ≃ ↥𝒜)
        (eV : ↥{H : Set α | M.simplification.IsHyperplane H} ≃
          ↥(LineArrangement.vertices 𝒜)),
        ∀ (x : M.simplification.E) (H : ↥{H : Set α | M.simplification.IsHyperplane H}),
          x.1 ∈ H.1 ↔ (eV H).1 ∈ (eL x).1 := by
  have hOs : M.simplification.IsOrientable := by
    rw [M.simplification_def]
    exact hO.restrict M.simplificationGround_subset
  have hSs : M.simplification.Simple := M.simplification_simple
  have hrs : M.simplification.rank = 3 := M.simplification_rank_eq.trans hr
  exact ⟨hOs, hSs, hrs, topological_representation_rank_three hOs hSs hrs⟩

/-- **Simplicity counterexample (Theorem 1)**: Without `Simple`, no topological space `X`
supports a pseudoline arrangement representing `LineArrangement.parallelPairRankThreeChirotope`
(which has `4` elements in rank `3` with parallel pair `{0, 3}`) via element-to-pseudoline and
hyperplane-to-vertex incidence bijections. -/
theorem not_exists_pseudolineArrangement_rep_parallelPair {X : Type*} [TopologicalSpace X] :
    ¬ LineArrangement.parallelPairRankThreeChirotope.toMatroid.Simple ∧
    ¬ ∃ (𝒜 : Set (Set X)),
      IsPseudolineArrangement 𝒜 ∧
      ∃ (eL : Fin 4 ≃ ↥𝒜)
        (eV : ↥{H : Set (Fin 4) |
          LineArrangement.parallelPairRankThreeChirotope.toMatroid.IsHyperplane H} ≃
          ↥(LineArrangement.vertices 𝒜)),
        ∀ (x : Fin 4)
          (H : ↥{H : Set (Fin 4) |
            LineArrangement.parallelPairRankThreeChirotope.toMatroid.IsHyperplane H}),
          x ∈ H.1 ↔ (eV H).1 ∈ (eL x).1 := by
  refine ⟨LineArrangement.not_simple_parallelPairRankThreeChirotope, ?_⟩
  rintro ⟨𝒜, hA, eL, eV, hinc⟩
  obtain ⟨hfin, hcross, hnotp⟩ := isPseudolineArrangement_iff_not_isPencil.mp hA
  exact LineArrangement.not_exists_crossingArrangement_rep_parallelPairRankThree
    ⟨𝒜, hfin, hcross, hnotp, eL, eV, hinc⟩

end TopologicalRepresentation

/-! ### 2. Contraction-Extension Bijection and Double-Counting (Section 3) -/

section ContractionDoubleCounting

/-- **Section 3 Extension Lemma**: If `M` is finite and simple, `e ∈ M.E`, and `H` is an
independent hyperplane of `M ／ {e}`, then `insert e H` is an independent hyperplane of `M` and
`e ∉ H`. -/
theorem isIndepHyperplane_insert_of_contractElem {α : Type*} {M : Matroid α}
    [M.Finite] [M.Simple] {e : α} (he : e ∈ M.E) {H : Set α}
    (hH : IsIndepHyperplane (M ／ {e}) H) :
    IsIndepHyperplane M (insert e H) ∧ e ∉ H := by
  rw [isIndepHyperplane_iff] at hH
  rcases hH with ⟨hH_hyp, hH_ind⟩
  have he_nl : M.IsNonloop e := M.isNonloop_of_loopless he
  have hH_sub_c : H ⊆ (M ／ {e}).E := hH_hyp.subset_ground
  rw [M.contract_ground] at hH_sub_c
  have hHE : H ⊆ M.E := hH_sub_c.trans sdiff_subset
  have heH : e ∉ H := fun h ↦ (hH_sub_c h).2 rfl
  have hins_ind : M.Indep (insert e H) := (he_nl.contractElem_indep_iff.mp hH_ind).2
  have hins_flat : M.IsFlat (insert e H) := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_)
      (M.subset_closure _ (insert_subset he hHE))
    by_cases hxe : x = e
    · exact hxe ▸ mem_insert e H
    · have hx_cl : x ∈ (M ／ {e}).closure H := by
        rw [Matroid.contract_closure_eq]
        refine ⟨?_, hxe⟩
        rwa [Set.union_singleton]
      rw [hH_hyp.isFlat.closure] at hx_cl
      exact mem_insert_of_mem e hx_cl
  have hHfin : H.Finite := M.set_finite H hHE
  have _ : (M ／ {e}).Finite := ⟨M.ground_finite.subset sdiff_subset⟩
  have hrk_c : (M ／ {e}).rk H + 1 = (M ／ {e}).rank :=
    (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH_hyp).2
  have hrk_e : (M ／ {e}).rank + 1 = M.rank := he_nl.contractElem_rank_add_one_eq
  have hrk_ins : M.rk (insert e H) + 1 = M.rank := by
    rw [hins_ind.rk_eq_ncard, ncard_insert_of_notMem heH hHfin, ← hH_ind.rk_eq_ncard]
    omega
  refine ⟨?_, heH⟩
  rw [isIndepHyperplane_iff]
  exact ⟨Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hins_flat, hrk_ins⟩, hins_ind⟩

/-- **Converse Contraction Lemma**: If `M` is finite and simple, `K` is an independent hyperplane
of `M`, and `e ∈ K`, then `K \ {e}` is an independent hyperplane of `M ／ {e}`. -/
theorem isIndepHyperplane_contractElem_sdiff {α : Type*} {M : Matroid α}
    [M.Finite] [M.Simple] {e : α} (he : e ∈ M.E) {K : Set α}
    (hK : IsIndepHyperplane M K) (heK : e ∈ K) :
    IsIndepHyperplane (M ／ {e}) (K \ {e}) := by
  rw [isIndepHyperplane_iff] at hK
  rcases hK with ⟨hK_hyp, hK_ind⟩
  have he_nl : M.IsNonloop e := M.isNonloop_of_loopless he
  have hKfin : K.Finite := M.set_finite K hK_hyp.subset_ground
  have hins_eq : insert e (K \ {e}) = K := insert_sdiff_self_of_mem heK
  have hsdiff_ind : (M ／ {e}).Indep (K \ {e}) := by
    rw [he_nl.contractElem_indep_iff, hins_eq]
    exact ⟨fun h ↦ h.2 rfl, hK_ind⟩
  have hsdiff_flat : (M ／ {e}).IsFlat (K \ {e}) := by
    rw [Matroid.isFlat_iff_closure_eq, Matroid.contract_closure_eq, Set.union_singleton,
      hins_eq, hK_hyp.isFlat.closure]
  have _ : (M ／ {e}).Finite := ⟨M.ground_finite.subset sdiff_subset⟩
  have hrk_K : K.ncard + 1 = M.rank := by
    rw [← hK_ind.rk_eq_ncard]
    exact (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hK_hyp).2
  have hrk_e : (M ／ {e}).rank + 1 = M.rank := he_nl.contractElem_rank_add_one_eq
  have hKpos : 1 ≤ K.ncard := (Set.ncard_pos hKfin).mpr ⟨e, heK⟩
  have hrk_sdiff : (M ／ {e}).rk (K \ {e}) + 1 = (M ／ {e}).rank := by
    rw [hsdiff_ind.rk_eq_ncard, ncard_sdiff_singleton_of_mem heK]
    omega
  rw [isIndepHyperplane_iff]
  exact ⟨Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hsdiff_flat, hrk_sdiff⟩, hsdiff_ind⟩

/-- Canonical bijection between independent hyperplanes of `M ／ {e}` and independent hyperplanes
of `M` containing `e`, sending `H ↦ insert e H` with inverse `K ↦ K \ {e}`. -/
def indepHyperplaneContractEquiv {α : Type*} {M : Matroid α}
    [M.Finite] [M.Simple] {e : α} (he : e ∈ M.E) :
    {H : Set α | IsIndepHyperplane (M ／ {e}) H} ≃
      {K : Set α | IsIndepHyperplane M K ∧ e ∈ K} where
  toFun H :=
    let h := isIndepHyperplane_insert_of_contractElem he H.2
    ⟨insert e H.1, h.1, mem_insert e H.1⟩
  invFun K := ⟨K.1 \ {e}, isIndepHyperplane_contractElem_sdiff he K.2.1 K.2.2⟩
  left_inv H := Subtype.ext (by
    have heH := (isIndepHyperplane_insert_of_contractElem he H.2).2
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hxH, hne⟩
      · exact absurd rfl hne
      · exact hxH
    · intro hxH
      exact ⟨Or.inr hxH, fun hxe ↦ heH (hxe ▸ hxH)⟩)
  right_inv K := Subtype.ext (insert_sdiff_self_of_mem K.2.2)

/-- Forward evaluation of `indepHyperplaneContractEquiv`. -/
@[simp]
theorem indepHyperplaneContractEquiv_apply {α : Type*} {M : Matroid α}
    [M.Finite] [M.Simple] {e : α} (he : e ∈ M.E)
    (H : ↥{H : Set α | IsIndepHyperplane (M ／ {e}) H}) :
    (indepHyperplaneContractEquiv he H).1 = insert e H.1 := by rfl

/-- Inverse evaluation of `indepHyperplaneContractEquiv`. -/
@[simp]
theorem indepHyperplaneContractEquiv_symm_apply {α : Type*} {M : Matroid α}
    [M.Finite] [M.Simple] {e : α} (he : e ∈ M.E)
    (K : ↥{K : Set α | IsIndepHyperplane M K ∧ e ∈ K}) :
    ((indepHyperplaneContractEquiv he).symm K).1 = K.1 \ {e} := by rfl

/-- **Section 3 Double-Counting Identity**: Each independent hyperplane `K` of `M` contains
`M.rank - 1` elements of `M.E`, and extending independent hyperplanes from `M ／ {e}` counts
each independent hyperplane of `M` exactly `M.rank - 1` times. -/
theorem mul_ncard_indepHyperplane_eq_sum_contract {α : Type*} {M : Matroid α}
    [M.Finite] [M.Simple] :
    (M.rank - 1) * {K : Set α | IsIndepHyperplane M K}.ncard =
      ∑ᶠ e ∈ M.E, {H : Set α | IsIndepHyperplane (M ／ {e}) H}.ncard := by
  classical
  let 𝒮 : Set (Set α) := {K : Set α | IsIndepHyperplane M K}
  have hE : M.E.Finite := M.ground_finite
  have h𝒮 : 𝒮.Finite := hE.powerset.subset fun K hK ↦ hK.isHyperplane.subset_ground
  have hcardK : ∀ K ∈ h𝒮.toFinset,
      (∑ e ∈ hE.toFinset, if e ∈ K then (1 : ℕ) else 0) = M.rank - 1 := by
    intro K hKm
    have hK : IsIndepHyperplane M K := (h𝒮.mem_toFinset).mp hKm
    have hKE : K ⊆ M.E := hK.isHyperplane.subset_ground
    have hKfin : K.Finite := M.set_finite K hKE
    have hfilt : hE.toFinset.filter (· ∈ K) = hKfin.toFinset := by
      ext e
      simp only [Finset.mem_filter, hE.mem_toFinset, hKfin.mem_toFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hKE h, h⟩⟩
    rw [Finset.sum_boole, Nat.cast_id, hfilt, ← ncard_eq_toFinset_card K hKfin,
      (isIndepHyperplane_iff_ncard_eq_rank_sub_one hK.isHyperplane).mp hK]
  have hcardE : ∀ e ∈ hE.toFinset,
      (∑ K ∈ h𝒮.toFinset, if e ∈ K then (1 : ℕ) else 0) =
        {H : Set α | IsIndepHyperplane (M ／ {e}) H}.ncard := by
    intro e hem
    have he : e ∈ M.E := (hE.mem_toFinset).mp hem
    have hfilt_eq : (↑(h𝒮.toFinset.filter fun K ↦ e ∈ K) : Set (Set α)) =
        {K : Set α | IsIndepHyperplane M K ∧ e ∈ K} := by
      ext K
      simp only [Finset.mem_coe, Finset.mem_filter, h𝒮.mem_toFinset, mem_ofPred_eq, 𝒮]
    rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset, hfilt_eq,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (indepHyperplaneContractEquiv he)).symm
  calc
    (M.rank - 1) * 𝒮.ncard
      = h𝒮.toFinset.card * (M.rank - 1) := by
          rw [ncard_eq_toFinset_card 𝒮 h𝒮, mul_comm]
    _ = ∑ _ ∈ h𝒮.toFinset, (M.rank - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ K ∈ h𝒮.toFinset, ∑ e ∈ hE.toFinset, if e ∈ K then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun K hK ↦ (hcardK K hK).symm
    _ = ∑ e ∈ hE.toFinset, ∑ K ∈ h𝒮.toFinset, if e ∈ K then (1 : ℕ) else 0 :=
          Finset.sum_comm
    _ = ∑ e ∈ hE.toFinset, {H : Set α | IsIndepHyperplane (M ／ {e}) H}.ncard := by
          refine Finset.sum_congr rfl fun e he ↦ hcardE e he
    _ = ∑ᶠ e ∈ M.E, {H : Set α | IsIndepHyperplane (M ／ {e}) H}.ncard :=
          (finsum_mem_eq_finite_toFinset_sum _ hE).symm

end ContractionDoubleCounting

/-! ### 3. Main Lower Bounds (Theorem 2) and Kelly–Moser Analogue -/

section MainTheoremBounds

/-- The lower-bound function $f(n, r) = \frac{12}{13(r - 1)} \binom{n}{r - 2}$ from Theorem 2. -/
noncomputable def indepHyperplaneBound (n r : ℕ) : ℝ :=
  (12 : ℝ) / (13 * ((r : ℝ) - 1)) * (Nat.choose n (r - 2) : ℝ)

/-- Unfolded definition of `indepHyperplaneBound`. -/
theorem indepHyperplaneBound_def :
    indepHyperplaneBound = fun n r : ℕ ↦
      (12 : ℝ) / (13 * ((r : ℝ) - 1)) * (Nat.choose n (r - 2) : ℝ) := by rfl

/-- Evaluation formula for `indepHyperplaneBound`. -/
@[simp]
theorem indepHyperplaneBound_apply (n r : ℕ) :
    indepHyperplaneBound n r =
      (12 : ℝ) / (13 * ((r : ℝ) - 1)) * (Nat.choose n (r - 2) : ℝ) := by rfl

private lemma mul_choose_sub_two_eq {n r : ℕ} (hr : 3 ≤ r) :
    n * Nat.choose (n - 1) (r - 3) = (r - 2) * Nat.choose n (r - 2) := by
  have hr2 : r - 2 = (r - 3) + 1 := by omega
  cases n with
  | zero =>
    rw [hr2, Nat.choose_zero_succ, mul_zero, zero_mul]
  | succ m =>
    rw [Nat.add_one_sub_one, hr2, Nat.add_one_mul_choose_eq, mul_comm]

private lemma oriented_paving_general_nat_bound {α : Type*} (c b m : ℕ)
    (hbase : ∀ (N : Matroid α), N.IsOrientable → N.Simple → N.rank = 3 →
      m + 3 ≤ N.E.ncard → c * N.E.ncard ≤ b * {H : Set α | IsIndepHyperplane N H}.ncard) :
    ∀ (k : ℕ) (M : Matroid α),
      M.IsOrientable → M.IsPaving → M.rank = k + 3 → m + M.rank ≤ M.E.ncard →
      (2 * c) * Nat.choose M.E.ncard (M.rank - 2) ≤
        b * (M.rank - 1) * {H : Set α | IsIndepHyperplane M H}.ncard := by
  intro k
  induction k with
  | zero =>
    intro M hO hP hr hm
    have _ : M.Finite := hO.finite
    have hsimple : M.Simple := hP.simple_of_three_le_rank (by omega)
    have hr3 : M.rank = 3 := by omega
    have hm3 : m + 3 ≤ M.E.ncard := by omega
    have hstep := hbase M hO hsimple hr3 hm3
    rw [hr3]
    simp only [Nat.reduceSub, Nat.choose_one_right]
    calc
      2 * c * M.E.ncard = 2 * (c * M.E.ncard) := by ring
      _ ≤ 2 * (b * {H : Set α | IsIndepHyperplane M H}.ncard) := Nat.mul_le_mul_left 2 hstep
      _ = b * 2 * {H : Set α | IsIndepHyperplane M H}.ncard := by ring
  | succ k ih =>
    intro M hO hP hr hm
    have _ : M.Finite := hO.finite
    have hE : M.E.Finite := M.ground_finite
    have hsimple : M.Simple := hP.simple_of_three_le_rank (by omega)
    have hsub : ∀ e ∈ M.E,
        (2 * c) * Nat.choose (M.E.ncard - 1) (k + 1) ≤
          b * (k + 2) * {H : Set α | IsIndepHyperplane (M ／ {e}) H}.ncard := by
      intro e he
      have he_nl : M.IsNonloop e := M.isNonloop_of_loopless he
      have hO_c : (M ／ {e}).IsOrientable := hO.contractElem e
      have hP_c : (M ／ {e}).IsPaving := hP.contract {e}
      have hr_c_add : (M ／ {e}).rank + 1 = M.rank := he_nl.contractElem_rank_add_one_eq
      have hr_c : (M ／ {e}).rank = k + 3 := by omega
      have hcard_c : (M ／ {e}).E.ncard = M.E.ncard - 1 := by
        rw [M.contract_ground, ncard_sdiff_singleton_of_mem he]
      have hm_c : m + (M ／ {e}).rank ≤ (M ／ {e}).E.ncard := by omega
      have hih := ih (M ／ {e}) hO_c hP_c hr_c hm_c
      rw [hcard_c, hr_c] at hih
      simpa only [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega] using hih
    have hsum_le :
        (∑ _ ∈ hE.toFinset, (2 * c) * Nat.choose (M.E.ncard - 1) (k + 1)) ≤
          ∑ e ∈ hE.toFinset, b * (k + 2) * {H : Set α | IsIndepHyperplane (M ／ {e}) H}.ncard :=
      Finset.sum_le_sum fun e hem ↦ hsub e ((hE.mem_toFinset).mp hem)
    have hlhs :
        (∑ _ ∈ hE.toFinset, (2 * c) * Nat.choose (M.E.ncard - 1) (k + 1)) =
          (k + 2) * ((2 * c) * Nat.choose M.E.ncard (M.rank - 2)) := by
      rw [Finset.sum_const, smul_eq_mul, ← ncard_eq_toFinset_card M.E hE]
      have hbinom := mul_choose_sub_two_eq (n := M.E.ncard) (r := M.rank) (by omega)
      have hr2 : M.rank - 2 = k + 2 := by omega
      have hr3 : M.rank - 3 = k + 1 := by omega
      calc
        M.E.ncard * ((2 * c) * Nat.choose (M.E.ncard - 1) (k + 1))
          = (2 * c) * (M.E.ncard * Nat.choose (M.E.ncard - 1) (M.rank - 3)) := by
              rw [hr3]; ring
        _ = (2 * c) * ((M.rank - 2) * Nat.choose M.E.ncard (M.rank - 2)) := by rw [hbinom]
        _ = (M.rank - 2) * ((2 * c) * Nat.choose M.E.ncard (M.rank - 2)) := by ring
        _ = (k + 2) * ((2 * c) * Nat.choose M.E.ncard (M.rank - 2)) :=
              congrArg (· * _) hr2
    have hrhs :
        (∑ e ∈ hE.toFinset, b * (k + 2) * {H : Set α | IsIndepHyperplane (M ／ {e}) H}.ncard) =
          (k + 2) * (b * (M.rank - 1) * {H : Set α | IsIndepHyperplane M H}.ncard) := by
      rw [← Finset.mul_sum, ← finsum_mem_eq_finite_toFinset_sum _ hE,
        ← mul_ncard_indepHyperplane_eq_sum_contract]
      ring
    rw [hlhs, hrhs] at hsum_le
    exact Nat.le_of_mul_le_mul_left hsum_le (by omega)

/-- **Theorem 2 (cleared-denominator `ℕ` form)**: Any orientable paving matroid `M`
of rank `r ≥ 3` on `n ≥ 5 + r` elements satisfies
`12 * Nat.choose n (r - 2) ≤ 13 * (r - 1) * #{H | IsIndepHyperplane M H}`. -/
theorem oriented_paving_indep_hyperplane_nat_bound {α : Type*} {M : Matroid α}
    (hO : M.IsOrientable) (hP : M.IsPaving) (hr : 3 ≤ M.rank)
    (hn : 5 + M.rank ≤ M.E.ncard) :
    12 * Nat.choose M.E.ncard (M.rank - 2) ≤
      13 * (M.rank - 1) * {H : Set α | IsIndepHyperplane M H}.ncard := by
  have hbase : ∀ (N : Matroid α), N.IsOrientable → N.Simple → N.rank = 3 →
      8 ≤ N.E.ncard → 6 * N.E.ncard ≤ 13 * {H : Set α | IsIndepHyperplane N H}.ncard := by
    intro N hON hSN hr3 h8
    have hcs :=
      LineArrangement.rank_three_orientable_simple_six_mul_ncard_le_thirteen_mul_indep_hyperplane
        hON hSN hr3 h8
    have hind_eq : {H : Set α | IsIndepHyperplane N H} =
        {H : Set α | N.IsHyperplane H ∧ N.Indep H} := by
      ext H
      simp [isIndepHyperplane_iff]
    rwa [hind_eq]
  have hgen := oriented_paving_general_nat_bound 6 13 5 hbase (M.rank - 3) M hO hP
    (by omega) hn
  simpa using hgen

/-- **Theorem 2 (exact `ℝ` form)**: Any orientable paving matroid `M` of rank
`r ≥ 3` on `n ≥ 5 + r` elements has at least `indepHyperplaneBound n r = 12 / (13 * (r - 1)) *
Nat.choose n (r - 2)` independent hyperplanes. -/
theorem oriented_paving_indep_hyperplane_bound {α : Type*} {M : Matroid α}
    (hO : M.IsOrientable) (hP : M.IsPaving) (hr : 3 ≤ M.rank)
    (hn : 5 + M.rank ≤ M.E.ncard) :
    indepHyperplaneBound M.E.ncard M.rank ≤
      ({H : Set α | IsIndepHyperplane M H}.ncard : ℝ) := by
  have hnat := oriented_paving_indep_hyperplane_nat_bound hO hP hr hn
  have hreal : (12 : ℝ) * (Nat.choose M.E.ncard (M.rank - 2) : ℝ) ≤
      (13 * ((M.rank : ℝ) - 1)) * ({H : Set α | IsIndepHyperplane M H}.ncard : ℝ) := by
    have hr1 : ((M.rank - 1 : ℕ) : ℝ) = (M.rank : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    calc
      (12 : ℝ) * (Nat.choose M.E.ncard (M.rank - 2) : ℝ)
        = ((12 * Nat.choose M.E.ncard (M.rank - 2) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((13 * (M.rank - 1) * {H : Set α | IsIndepHyperplane M H}.ncard : ℕ) : ℝ) := by
          exact_mod_cast hnat
      _ = (13 * ((M.rank : ℝ) - 1)) * ({H : Set α | IsIndepHyperplane M H}.ncard : ℝ) := by
          push_cast [hr1]; ring
  have hr_cast : (3 : ℝ) ≤ (M.rank : ℝ) := by exact_mod_cast hr
  have hpos : (0 : ℝ) < 13 * ((M.rank : ℝ) - 1) := by linarith
  rw [indepHyperplaneBound_apply, div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

/-- **Kelly–Moser `n ≥ 4 + r` Analogue**: Any orientable paving matroid `M` of rank `r ≥ 3` on
`n ≥ 4 + r` elements satisfies
`6 * Nat.choose n (r - 2) ≤ 7 * (r - 1) * #{H | IsIndepHyperplane M H}`. -/
theorem oriented_paving_kelly_moser_nat_bound {α : Type*} {M : Matroid α}
    (hO : M.IsOrientable) (hP : M.IsPaving) (hr : 3 ≤ M.rank)
    (hn : 4 + M.rank ≤ M.E.ncard) :
    6 * Nat.choose M.E.ncard (M.rank - 2) ≤
      7 * (M.rank - 1) * {H : Set α | IsIndepHyperplane M H}.ncard := by
  have hbase : ∀ (N : Matroid α), N.IsOrientable → N.Simple → N.rank = 3 →
      7 ≤ N.E.ncard → 3 * N.E.ncard ≤ 7 * {H : Set α | IsIndepHyperplane N H}.ncard := by
    intro N hON hSN hr3 h7
    have hkm :=
      LineArrangement.rank_three_orientable_simple_three_mul_ncard_le_seven_mul_indep_hyperplane
        hON hSN hr3 h7
    have hind_eq : {H : Set α | IsIndepHyperplane N H} =
        {H : Set α | N.IsHyperplane H ∧ N.Indep H} := by
      ext H
      simp [isIndepHyperplane_iff]
    rwa [hind_eq]
  have hgen := oriented_paving_general_nat_bound 3 7 4 hbase (M.rank - 3) M hO hP
    (by omega) hn
  simpa using hgen

private lemma exists_indepHyperplane_of_oriented_paving_aux {α : Type*} :
    ∀ (k : ℕ) (M : Matroid α),
      M.IsOrientable → M.IsPaving → M.rank = k + 3 →
      ∃ H : Set α, IsIndepHyperplane M H
  | 0, M, hO, hP, hr => by
    have _ : M.Finite := hO.finite
    have hsimple : M.Simple := hP.simple_of_three_le_rank (by omega)
    obtain ⟨H, hH_hyp, hH_ind⟩ :=
      LineArrangement.rank_three_orientable_simple_exists_indep_hyperplane hO hsimple hr
    exact ⟨H, (isIndepHyperplane_iff).mpr ⟨hH_hyp, hH_ind⟩⟩
  | k + 1, M, hO, hP, hr => by
    have _ : M.Finite := hO.finite
    have hsimple : M.Simple := hP.simple_of_three_le_rank (by omega)
    have hr_le : M.rank ≤ M.E.ncard := by
      have hle : M.eRank ≤ M.E.encard := M.eRank_le_encard_ground
      rw [← M.cast_rank_eq, ← M.ground_finite.cast_ncard_eq] at hle
      exact_mod_cast hle
    have hne : M.E.Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e, he⟩ := hne
    have he_nl : M.IsNonloop e := M.isNonloop_of_loopless he
    have hr_c : (M ／ {e}).rank = k + 3 := by
      have := he_nl.contractElem_rank_add_one_eq
      omega
    obtain ⟨H, hH⟩ := exists_indepHyperplane_of_oriented_paving_aux k (M ／ {e})
      (hO.contractElem e) (hP.contract {e}) hr_c
    exact ⟨insert e H, (isIndepHyperplane_insert_of_contractElem he hH).1⟩

/-- **Existence of an Independent Hyperplane**: Every orientable paving matroid `M` of rank
`3 ≤ M.rank` possesses at least one independent hyperplane. -/
theorem exists_indepHyperplane_of_oriented_paving {α : Type*} {M : Matroid α}
    (hO : M.IsOrientable) (hP : M.IsPaving) (hr : 3 ≤ M.rank) :
    ∃ H : Set α, IsIndepHyperplane M H :=
  exists_indepHyperplane_of_oriented_paving_aux (M.rank - 3) M hO hP (by omega)

end MainTheoremBounds

end Papers.arxiv_2101_12290

end
