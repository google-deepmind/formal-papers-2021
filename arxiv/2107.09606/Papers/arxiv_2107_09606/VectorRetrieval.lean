module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Akrami, P. G. Casazza, M. A. Hasankhani
   Fard, A. Rahimi, "A note on phase (norm) retrievable Real Hilbert space (fusion) frames",
   arXiv:2107.09606, https://arxiv.org/abs/2107.09606. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09606.Defs

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Vector Phase and Norm Retrieval in Real Hilbert Spaces

Formalization of the vector phase and norm retrieval characterizations, cardinality and spark
bounds, orthogonality rigidity, subspace-projection preservation, and counterexamples from
Sections 1 and 2 of `main.tex` (`arXiv:2107.09606v2`), under
standard Lean axioms.

## Main declarations

- Complement property characterization
  (``,
  ``):
  `doesPhaseRetrieval_iff_hasComplementProperty`,
  `doesPhaseRetrieval_iff_hasComplementProperty_fin`.
- Finite-dimensional cardinality and full-spark characterizations
  (``):
  `two_mul_finrank_sub_one_le_card_of_doesPhaseRetrieval`, `doesPhaseRetrieval_of_isFullSparkVec`,
  `doesPhaseRetrieval_iff_isFullSparkVec_of_card_eq`.
- Orthogonality of norm-retrieving bases and subframes (`` & lines 191–198):
  `pairwise_inner_eq_zero_of_doesNormRetrieval`,
  `hilbertBasis_doesNormRetrieval`, `hilbertBasis_not_doesPhaseRetrieval`,
  `not_doesPhaseRetrieval_of_linearIndependent`,
  `not_forall_subset_doesNormRetrieval_of_nontrivial`,
  `pairwise_inner_eq_zero_of_forall_card_eq_finrank_doesNormRetrieval`,
  `orthogonal_decomp_of_forall_spanning_subset_doesNormRetrieval`,
  `collinearSpanningFrame`, `isHilbertFrame_collinearSpanningFrame`,
  `forall_spanning_subset_doesNormRetrieval_collinearSpanningFrame`,
  `inner_collinearSpanningFrame_zero_two_ne_zero`,
  `DoesPhaseRetrieval.orthogonalProjectionOnto`, `DoesNormRetrieval.orthogonalProjectionOnto`,
  `isHilbertFrame_orthogonalProjectionOnto`.
- Non-frame phase-retrievable family `{e_i + e_j}_{i < j}` in `ℓ²(ℕ, ℝ)`:
  `pairSumFamily`, `doesPhaseRetrieval_pairSumFamily`, `not_isBesselFamily_pairSumFamily`.
- Orthogonal-complement characterization of norm retrieval
  (``):
  `doesNormRetrieval_iff_orthogonal`, `doesNormRetrieval_iff_orthogonal_topologicalClosure`.

## Source correspondence

From `main.tex` (`arXiv:2107.09606v2`):
- Theorem 1.6 (``):
  `doesPhaseRetrieval_iff_hasComplementProperty`.
- Theorem 1.7 (``):
  `doesPhaseRetrieval_iff_hasComplementProperty_fin`.
- Corollary 1.9
  (``):
  `two_mul_finrank_sub_one_le_card_of_doesPhaseRetrieval`, `doesPhaseRetrieval_of_isFullSparkVec`,
  `doesPhaseRetrieval_iff_isFullSparkVec_of_card_eq`.
- Theorem 1.10 (``) & Section 1 observations (lines 191–198):
  `pairwise_inner_eq_zero_of_doesNormRetrieval`, `hilbertBasis_doesNormRetrieval`,
  `hilbertBasis_not_doesPhaseRetrieval`, `not_doesPhaseRetrieval_of_linearIndependent`,
  `not_forall_subset_doesNormRetrieval_of_nontrivial`,
  `pairwise_inner_eq_zero_of_forall_card_eq_finrank_doesNormRetrieval`,
  `orthogonal_decomp_of_forall_spanning_subset_doesNormRetrieval`,
  `collinearSpanningFrame`, `DoesPhaseRetrieval.orthogonalProjectionOnto`,
  `DoesNormRetrieval.orthogonalProjectionOnto`, `isHilbertFrame_orthogonalProjectionOnto`.
- Section 2 non-frame example (lines 245–247):
  `pairSumFamily`, `pairSumFamily_def`, `doesPhaseRetrieval_pairSumFamily`,
  `not_isBesselFamily_pairSumFamily`.
- Theorem 2.9 (``):
  `doesNormRetrieval_iff_orthogonal`, `doesNormRetrieval_iff_orthogonal_topologicalClosure`.

## Formalization Notes

- **Section 1 subset remark (lines 194–196)**: Subsets of cardinality `< finrank ℝ H` cannot span a
  nontrivial space (`not_forall_subset_doesNormRetrieval_of_nontrivial`), and collinear duplicates
  in `"an orthogonal set plus possibly more vectors"` satisfy spanning-subframe norm retrieval
  without being orthogonal to their parallel basis vector (`collinearSpanningFrame`). Both the
  basis-sized subset theorem (`pairwise_inner_eq_zero_of_forall_card_eq_finrank_doesNormRetrieval`)
  and the spanning-subframe decomposition
  (`orthogonal_decomp_of_forall_spanning_subset_doesNormRetrieval`) are proved.
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2107_09606

/-! ### Complement property characterization -/

section ComplementProperty

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma orthogonal_topologicalClosure_eq (S : Submodule ℝ H) :
    S.topologicalClosureᗮ = Sᗮ := by
  refine le_antisymm (Submodule.orthogonal_le S.le_topologicalClosure) ?_
  have hle : S.topologicalClosure ≤ Sᗮᗮ :=
    Submodule.topologicalClosure_minimal S (Submodule.le_orthogonal_orthogonal S)
      (Submodule.isClosed_orthogonal Sᗮ)
  exact (Submodule.le_orthogonal_orthogonal Sᗮ).trans (Submodule.orthogonal_le hle)

private lemma topologicalClosure_ne_top_iff_exists_orthogonal_ne_zero (S : Submodule ℝ H) :
    S.topologicalClosure ≠ ⊤ ↔ ∃ u ∈ Sᗮ, u ≠ 0 := by
  have hcl : IsClosed (S.topologicalClosure : Set H) := S.isClosed_topologicalClosure
  have : CompleteSpace S.topologicalClosure := hcl.completeSpace_coe
  rw [ne_eq, ← Submodule.orthogonal_eq_bot_iff, orthogonal_topologicalClosure_eq,
    Submodule.eq_bot_iff]
  push Not
  rfl

/-- A family of vectors `f : ι → H` in a real Hilbert space does phase retrieval if and only if
for every `I : Set ι`, either `span (f '' I)` or `span (f '' Iᶜ)` is dense in `H`. -/
theorem doesPhaseRetrieval_iff_hasComplementProperty (f : ι → H) :
    DoesPhaseRetrieval f ↔ HasComplementProperty f := by
  rw [doesPhaseRetrieval_iff, hasComplementProperty_iff]
  refine ⟨fun hf I ↦ ?_, fun hcp x y hxy ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨u, hu, hu0⟩ := (topologicalClosure_ne_top_iff_exists_orthogonal_ne_zero _).mp hnot.1
    obtain ⟨v, hv, hv0⟩ := (topologicalClosure_ne_top_iff_exists_orthogonal_ne_zero _).mp hnot.2
    have hxy_eq : ∀ i : ι, |⟪u + v, f i⟫_ℝ| = |⟪u - v, f i⟫_ℝ| := fun i ↦ by
      by_cases hi : i ∈ I
      · have huf : ⟪u, f i⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal' _ _).mp hu _ (Submodule.subset_span ⟨i, hi, rfl⟩)
        rw [inner_add_left, inner_sub_left, huf, zero_add, zero_sub, abs_neg]
      · have hvf : ⟪v, f i⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal' _ _).mp hv _ (Submodule.subset_span ⟨i, hi, rfl⟩)
        rw [inner_add_left, inner_sub_left, hvf, add_zero, sub_zero]
    rcases hf (u + v) (u - v) hxy_eq with heq | heq
    · have hv_eq : v = -v := add_left_cancel (heq.trans (sub_eq_add_neg u v))
      have hv2 : (2 : ℝ) • v = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hv_eq
      exact hv0 ((smul_eq_zero.mp hv2).resolve_left two_ne_zero)
    · have hu_eq : u = -u := by
        have h1 : u + v = -u + v := by
          calc u + v = -(u - v) := heq
            _ = v - u := neg_sub u v
            _ = -u + v := (sub_eq_add_neg v u).trans (add_comm v (-u))
        exact add_right_cancel h1
      have hu2 : (2 : ℝ) • u = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hu_eq
      exact hu0 ((smul_eq_zero.mp hu2).resolve_left two_ne_zero)
  · set I : Set ι := {i | ⟪x, f i⟫_ℝ = ⟪y, f i⟫_ℝ}
    have hI_orth : x - y ∈ (Submodule.span ℝ (f '' I)).topologicalClosureᗮ := by
      rw [orthogonal_topologicalClosure_eq, Submodule.mem_orthogonal']
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨i, hi, rfl⟩
        rw [inner_sub_left, sub_eq_zero]
        exact hi
      | zero => simp
      | add u w _ _ hu hw => rw [inner_add_right, hu, hw, add_zero]
      | smul a u _ hu => rw [inner_smul_right, hu, mul_zero]
    have hIc_orth : x + y ∈ (Submodule.span ℝ (f '' Iᶜ)).topologicalClosureᗮ := by
      rw [orthogonal_topologicalClosure_eq, Submodule.mem_orthogonal']
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨i, hi, rfl⟩
        have hneg : ⟪x, f i⟫_ℝ = -⟪y, f i⟫_ℝ :=
          (abs_eq_abs.mp (hxy i)).resolve_left hi
        rw [inner_add_left, hneg, neg_add_cancel]
      | zero => simp
      | add u w _ _ hu hw => rw [inner_add_right, hu, hw, add_zero]
      | smul a u _ hu => rw [inner_smul_right, hu, mul_zero]
    rcases hcp I with h1 | h2
    · rw [h1, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hI_orth
      exact Or.inl hI_orth
    · rw [h2, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot, add_eq_zero_iff_eq_neg]
        at hIc_orth
      exact Or.inr hIc_orth

end ComplementProperty

/-- Finite-dimensional specialization of `doesPhaseRetrieval_iff_hasComplementProperty` using
algebraic `Submodule.span`. -/
theorem doesPhaseRetrieval_iff_hasComplementProperty_fin
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (f : ι → H) :
    DoesPhaseRetrieval f ↔
      ∀ I : Set ι, Submodule.span ℝ (f '' I) = ⊤ ∨ Submodule.span ℝ (f '' Iᶜ) = ⊤ :=
  (doesPhaseRetrieval_iff_hasComplementProperty f).trans hasComplementProperty_iff_span

/-! ### Cardinality and full-spark bounds in finite dimensions -/

section FiniteSparkBounds

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- If `f : ι → H` does phase retrieval in a real inner product space of dimension `n ≥ 1`, then
`2 * n - 1 ≤ Fintype.card ι`. -/
theorem two_mul_finrank_sub_one_le_card_of_doesPhaseRetrieval
    (hn : 1 ≤ Module.finrank ℝ H) {f : ι → H} (hf : DoesPhaseRetrieval f) :
    2 * Module.finrank ℝ H - 1 ≤ Fintype.card ι := by
  classical
  by_contra hlt
  push Not at hlt
  set n := Module.finrank ℝ H
  have hle_two : Fintype.card ι ≤ 2 * (n - 1) := by omega
  have hk_le : min (Fintype.card ι) (n - 1) ≤ (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    exact min_le_left _ _
  obtain ⟨s, _, hs_card⟩ := Finset.exists_subset_card_eq hk_le
  have hsc_card : sᶜ.card ≤ n - 1 := by
    have hsum : s.card + sᶜ.card = Fintype.card ι := Finset.card_add_card_compl s
    omega
  let S₁ : Set ι := ↑s
  have hspan1 : Submodule.span ℝ (f '' S₁) ≠ ⊤ := by
    intro htop
    have hfr := congrArg (fun K : Submodule ℝ H ↦ Module.finrank ℝ K) htop
    rw [finrank_top] at hfr
    have hle : Module.finrank ℝ (Submodule.span ℝ (f '' S₁)) ≤ s.card := by
      have hrange : f '' S₁ = Set.range (fun i : s ↦ f i.1) := by ext x; simp [S₁]
      rw [hrange]
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    omega
  have hspan2 : Submodule.span ℝ (f '' S₁ᶜ) ≠ ⊤ := by
    intro htop
    have hfr := congrArg (fun K : Submodule ℝ H ↦ Module.finrank ℝ K) htop
    rw [finrank_top] at hfr
    have hle : Module.finrank ℝ (Submodule.span ℝ (f '' S₁ᶜ)) ≤ sᶜ.card := by
      have hrange : f '' S₁ᶜ = Set.range (fun i : (sᶜ : Finset ι) ↦ f i.1) := by ext x; simp [S₁]
      rw [hrange]
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    omega
  have hfin : FiniteDimensional ℝ H := Module.finite_of_finrank_pos (by omega)
  rcases (doesPhaseRetrieval_iff_hasComplementProperty_fin f).mp hf S₁ with h1 | h2
  · exact hspan1 h1
  · exact hspan2 h2

/-- If `f : ι → H` is full spark and `2 * finrank ℝ H - 1 ≤ Fintype.card ι`, then `f` does phase
retrieval. -/
theorem doesPhaseRetrieval_of_isFullSparkVec [FiniteDimensional ℝ H] {f : ι → H}
    (hfs : IsFullSparkVec f) (hcard : 2 * Module.finrank ℝ H - 1 ≤ Fintype.card ι) :
    DoesPhaseRetrieval f := by
  classical
  refine (doesPhaseRetrieval_iff_hasComplementProperty_fin f).mpr fun I ↦ ?_
  set n := Module.finrank ℝ H
  let s : Finset ι := I.toFinset
  have hsum : s.card + sᶜ.card = Fintype.card ι := Finset.card_add_card_compl s
  have hcases : n ≤ s.card ∨ n ≤ sᶜ.card := by omega
  rcases hcases with hs | hsc
  · obtain ⟨t, hts, ht_card⟩ := Finset.exists_subset_card_eq hs
    have htop := (isFullSparkVec_iff_span.mp hfs).2 t ht_card
    refine Or.inl (top_unique (htop.symm.le.trans (Submodule.span_mono ?_)))
    refine Set.image_mono fun x hx ↦ ?_
    exact Set.mem_toFinset.mp (hts hx)
  · obtain ⟨t, htsc, ht_card⟩ := Finset.exists_subset_card_eq hsc
    have htop := (isFullSparkVec_iff_span.mp hfs).2 t ht_card
    refine Or.inr (top_unique (htop.symm.le.trans (Submodule.span_mono ?_)))
    refine Set.image_mono fun x hx ↦ ?_
    have hmem : x ∈ sᶜ := htsc hx
    rw [Finset.mem_compl, Set.mem_toFinset] at hmem
    exact hmem

/-- When `Fintype.card ι = 2 * finrank ℝ H - 1` (`finrank ℝ H ≥ 1`), `f` does phase retrieval if
and only if `f` is full spark. -/
theorem doesPhaseRetrieval_iff_isFullSparkVec_of_card_eq [FiniteDimensional ℝ H]
    (hn : 1 ≤ Module.finrank ℝ H) {f : ι → H}
    (hcard : Fintype.card ι = 2 * Module.finrank ℝ H - 1) :
    DoesPhaseRetrieval f ↔ IsFullSparkVec f := by
  refine ⟨fun hf ↦ isFullSparkVec_iff.mpr ⟨by omega, fun s hs ↦ ?_⟩,
    fun hfs ↦ doesPhaseRetrieval_of_isFullSparkVec hfs (by omega)⟩
  classical
  set n := Module.finrank ℝ H
  let S₁ : Set ι := ↑s
  have hrange : Set.range (fun i : s ↦ f i.1) = f '' S₁ := by ext x; simp [S₁]
  have hscard : Fintype.card s = n := by rw [Fintype.card_coe, hs]
  have hsc_card : sᶜ.card = n - 1 := by
    have hsum : s.card + sᶜ.card = Fintype.card ι := Finset.card_add_card_compl s
    omega
  have hsc_not_top : Submodule.span ℝ (f '' S₁ᶜ) ≠ ⊤ := by
    intro htop
    have hfr := congrArg (fun K : Submodule ℝ H ↦ Module.finrank ℝ K) htop
    rw [finrank_top] at hfr
    have hle : Module.finrank ℝ (Submodule.span ℝ (f '' S₁ᶜ)) ≤ sᶜ.card := by
      have hset : f '' S₁ᶜ = Set.range (fun i : (sᶜ : Finset ι) ↦ f i.1) := by ext x; simp [S₁]
      rw [hset]
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    omega
  have htop := ((doesPhaseRetrieval_iff_hasComplementProperty_fin f).mp hf S₁).resolve_right
    hsc_not_top
  rw [← hrange] at htop
  exact linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge hscard

end FiniteSparkBounds

/-! ### Orthogonal-complement characterization of norm retrieval -/

section NormRetrievalPerp

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A family of vectors `f : ι → H` in a real inner product space does norm retrieval if and only
if for every subset `I : Set ι`, `(span (f '' I))ᗮ` is orthogonal to `(span (f '' Iᶜ))ᗮ`. -/
theorem doesNormRetrieval_iff_orthogonal (f : ι → H) :
    DoesNormRetrieval f ↔
      ∀ I : Set ι, ∀ x ∈ (Submodule.span ℝ (f '' I))ᗮ,
        ∀ y ∈ (Submodule.span ℝ (f '' Iᶜ))ᗮ, ⟪x, y⟫_ℝ = 0 := by
  rw [doesNormRetrieval_iff]
  refine ⟨fun hf I x hx y hy ↦ ?_, fun horth u v huv ↦ ?_⟩
  · have hxy_eq : ∀ i : ι, |⟪x + y, f i⟫_ℝ| = |⟪x - y, f i⟫_ℝ| := fun i ↦ by
      by_cases hi : i ∈ I
      · have hxf : ⟪x, f i⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal' _ _).mp hx _ (Submodule.subset_span ⟨i, hi, rfl⟩)
        rw [inner_add_left, inner_sub_left, hxf, zero_add, zero_sub, abs_neg]
      · have hyf : ⟪y, f i⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal' _ _).mp hy _ (Submodule.subset_span ⟨i, hi, rfl⟩)
        rw [inner_add_left, inner_sub_left, hyf, add_zero, sub_zero]
    have hnorm := hf (x + y) (x - y) hxy_eq
    have hsq : ‖x + y‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [hnorm]
    rw [norm_add_sq_real, norm_sub_sq_real] at hsq
    linarith
  · set I : Set ι := {i | ⟪u, f i⟫_ℝ = ⟪v, f i⟫_ℝ}
    have huminusv : u - v ∈ (Submodule.span ℝ (f '' I))ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨i, hi, rfl⟩
        rw [inner_sub_left, sub_eq_zero]
        exact hi
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
    have huplusv : u + v ∈ (Submodule.span ℝ (f '' Iᶜ))ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨i, hi, rfl⟩
        have hneg : ⟪u, f i⟫_ℝ = -⟪v, f i⟫_ℝ :=
          (abs_eq_abs.mp (huv i)).resolve_left hi
        rw [inner_add_left, hneg, neg_add_cancel]
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
    have hinner : ⟪u - v, u + v⟫_ℝ = 0 := horth I (u - v) huminusv (u + v) huplusv
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm v u,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
    have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp hsq

/-- Topological-closure form of `doesNormRetrieval_iff_orthogonal`: `f` does norm retrieval if and
only if `(topologicalClosure (span (f '' I)))ᗮ` is orthogonal to
`(topologicalClosure (span (f '' Iᶜ)))ᗮ` for every `I : Set ι`. -/
theorem doesNormRetrieval_iff_orthogonal_topologicalClosure (f : ι → H) :
    DoesNormRetrieval f ↔
      ∀ I : Set ι, ∀ x ∈ (Submodule.span ℝ (f '' I)).topologicalClosureᗮ,
        ∀ y ∈ (Submodule.span ℝ (f '' Iᶜ)).topologicalClosureᗮ, ⟪x, y⟫_ℝ = 0 := by
  simp only [orthogonal_topologicalClosure_eq]
  exact doesNormRetrieval_iff_orthogonal f

end NormRetrievalPerp

/-! ### Orthogonality of norm-retrieving bases, subframes, and subspace projections -/

section OrthogonalityRigidity

/-- If `n` vectors `f : ι → H` in an `n`-dimensional real inner product space do norm retrieval,
then they are pairwise orthogonal. -/
theorem pairwise_inner_eq_zero_of_doesNormRetrieval
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [FiniteDimensional ℝ H]
    (hcard : Fintype.card ι = Module.finrank ℝ H) {f : ι → H}
    (hf : DoesNormRetrieval f) :
    Pairwise fun i j ↦ ⟪f i, f j⟫_ℝ = 0 := by
  classical
  have hspan_top : Submodule.span ℝ (Set.range f) = ⊤ := by
    by_contra hne
    have hcl : IsClosed (Submodule.span ℝ (Set.range f) : Set H) :=
      Submodule.isClosed_of_finiteDimensional _
    have : CompleteSpace (Submodule.span ℝ (Set.range f)) := hcl.completeSpace_coe
    have horth_ne : (Submodule.span ℝ (Set.range f))ᗮ ≠ ⊥ := by
      rwa [ne_eq, Submodule.orthogonal_eq_bot_iff]
    rw [ne_eq, Submodule.eq_bot_iff] at horth_ne
    push Not at horth_ne
    obtain ⟨x, hx, hx0⟩ := horth_ne
    have hxeq0 : ∀ i, |⟪x, f i⟫_ℝ| = |⟪(0 : H), f i⟫_ℝ| := fun i ↦ by
      have h0 : ⟪x, f i⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hx _ (Submodule.subset_span ⟨i, rfl⟩)
      simp [h0]
    have hnx : ‖x‖ = ‖(0 : H)‖ := doesNormRetrieval_iff.mp hf x 0 hxeq0
    rw [norm_zero, norm_eq_zero] at hnx
    exact hx0 hnx
  have hli : LinearIndependent ℝ f :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan_top.ge hcard
  intro i j hij
  let S : Submodule ℝ H := Submodule.span ℝ (f '' ({i}ᶜ : Set ι))
  have hfi_not_mem : f i ∉ S := by
    intro hmem
    have hmem' : f i ∈ Submodule.span ℝ (f '' (Set.univ \ {i})) := by
      rwa [← Set.compl_eq_univ_sdiff]
    exact (linearIndependent_iff_notMem_span.mp hli i) hmem'
  have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_of_finiteDimensional S
  have : CompleteSpace S := hS_closed.completeSpace_coe
  let x₀ : H := f i - S.starProjection (f i)
  have hx₀_orth : x₀ ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal (f i)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have heq : f i = S.starProjection (f i) := sub_eq_zero.mp h0
    rw [heq] at hfi_not_mem
    exact hfi_not_mem (Submodule.starProjection_apply_mem S (f i))
  let x : H := ‖x₀‖⁻¹ • x₀
  have hx_norm : ‖x‖ = 1 := norm_smul_inv_norm hx₀_ne
  have hx_orth : x ∈ Sᗮ := Sᗮ.smul_mem _ hx₀_orth
  have hfi_norm_ne : ‖f i‖ ≠ 0 := norm_ne_zero_iff.mpr (hli.ne_zero i)
  let y' : H := x - (⟪x, f i⟫_ℝ / ‖f i‖ ^ 2) • f i
  have hy'_orth : y' ∈ (Submodule.span ℝ (f '' ({i}ᶜᶜ : Set ι)))ᗮ := by
    rw [compl_compl, Submodule.mem_orthogonal']
    intro z hz
    rw [Set.image_singleton, Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    change ⟪x - (⟪x, f i⟫_ℝ / ‖f i‖ ^ 2) • f i, c • f i⟫_ℝ = 0
    simp only [inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    have hsq : ‖f i‖ ^ 2 ≠ 0 := pow_ne_zero 2 hfi_norm_ne
    have hcancel : ⟪x, f i⟫_ℝ - ⟪x, f i⟫_ℝ / ‖f i‖ ^ 2 * ‖f i‖ ^ 2 = 0 := by
      field_simp [hsq]; ring
    rw [hcancel, mul_zero]
  have hxy'_orth : ⟪x, y'⟫_ℝ = 0 :=
    (doesNormRetrieval_iff_orthogonal f).mp hf {i}ᶜ x hx_orth y' hy'_orth
  change ⟪x, x - (⟪x, f i⟫_ℝ / ‖f i‖ ^ 2) • f i⟫_ℝ = 0 at hxy'_orth
  simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx_norm,
    one_pow] at hxy'_orth
  have hcs_eq : ‖⟪x, f i⟫_ℝ‖ = ‖x‖ * ‖f i‖ := by
    have hsq : ⟪x, f i⟫_ℝ ^ 2 = ‖f i‖ ^ 2 := by
      have hsq0 : ‖f i‖ ^ 2 ≠ 0 := pow_ne_zero 2 hfi_norm_ne
      field_simp [hsq0] at hxy'_orth
      linarith
    rw [hx_norm, one_mul, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hsq)
  have hx_ne : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx_norm; exact zero_ne_one hx_norm
  have hfi_ne : f i ≠ 0 := hli.ne_zero i
  obtain ⟨c, _, hcf⟩ := (norm_inner_eq_norm_iff hx_ne hfi_ne).mp hcs_eq
  have hfi_orth : f i ∈ Sᗮ := hcf ▸ Sᗮ.smul_mem c hx_orth
  exact (Submodule.mem_orthogonal' S (f i)).mp hfi_orth (f j)
    (Submodule.subset_span ⟨j, hij.symm, rfl⟩)

/-- Every `HilbertBasis` does norm retrieval via Parseval's identity. -/
theorem hilbertBasis_doesNormRetrieval
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) : DoesNormRetrieval b := by
  rw [doesNormRetrieval_iff]
  intro x y hxy
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; norm_num
  have hx : ‖x‖ ^ 2 = ∑' i, |⟪x, b i⟫_ℝ| ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum h2pos (b.repr x)
    rw [b.repr.norm_map, h2] at h1
    simpa only [Real.rpow_two, b.repr_apply_apply, Real.norm_eq_abs, real_inner_comm] using h1
  have hy : ‖y‖ ^ 2 = ∑' i, |⟪y, b i⟫_ℝ| ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum h2pos (b.repr y)
    rw [b.repr.norm_map, h2] at h1
    simpa only [Real.rpow_two, b.repr_apply_apply, Real.norm_eq_abs, real_inner_comm] using h1
  have heq : (∑' i, |⟪x, b i⟫_ℝ| ^ 2) = ∑' i, |⟪y, b i⟫_ℝ| ^ 2 :=
    tsum_congr fun i ↦ by rw [hxy i]
  have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := hx.trans (heq.trans hy.symm)
  exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp hsq

/-- Any `HilbertBasis` with at least two distinct indices fails phase retrieval. -/
theorem hilbertBasis_not_doesPhaseRetrieval
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {i j : ι} (hij : i ≠ j) :
    ¬ DoesPhaseRetrieval b := by
  rw [doesPhaseRetrieval_iff]
  intro hpr
  have hxy : ∀ k : ι, |⟪b i + b j, b k⟫_ℝ| = |⟪b i - b j, b k⟫_ℝ| := fun k ↦ by
    rw [inner_add_left, inner_sub_left]
    by_cases hjk : j = k
    · subst hjk
      rw [b.orthonormal.inner_eq_zero hij, zero_add, zero_sub, abs_neg]
    · rw [b.orthonormal.inner_eq_zero hjk, add_zero, sub_zero]
  rcases hpr (b i + b j) (b i - b j) hxy with heq | heq
  · have hbj : (2 : ℝ) • b j = 0 := by
      have h1 : b j = -b j := add_left_cancel (heq.trans (sub_eq_add_neg (b i) (b j)))
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h1
    have hbj0 : b j = 0 := (smul_eq_zero.mp hbj).resolve_left two_ne_zero
    have hnorm := b.orthonormal.norm_eq_one j
    rw [hbj0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · have hbi : (2 : ℝ) • b i = 0 := by
      have h1 : b i + b j = -b i + b j := by
        calc b i + b j = -(b i - b j) := heq
          _ = b j - b i := neg_sub _ _
          _ = -b i + b j := (sub_eq_add_neg _ _).trans (add_comm _ _)
      have h2 : b i = -b i := add_right_cancel h1
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h2
    have hbi0 : b i = 0 := (smul_eq_zero.mp hbi).resolve_left two_ne_zero
    have hnorm := b.orthonormal.norm_eq_one i
    rw [hbi0, norm_zero] at hnorm
    exact zero_ne_one hnorm

/-- Any linearly independent family in a finite-dimensional real inner product space with at least
two distinct indices fails the complement property and therefore fails phase retrieval. -/
theorem not_doesPhaseRetrieval_of_linearIndependent
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : ι → H} (hli : LinearIndependent ℝ f) {i j : ι} (hij : i ≠ j) :
    ¬ DoesPhaseRetrieval f := by
  rw [doesPhaseRetrieval_iff_hasComplementProperty_fin]
  intro hcp
  have hnot_mem : ∀ (S : Set ι) (k : ι), k ∉ S → f k ∉ Submodule.span ℝ (f '' S) := by
    intro S k hk hmem
    refine linearIndependent_iff_notMem_span.mp hli k ?_
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ⟨Set.mem_univ a, fun hka : a = k ↦ hk (hka ▸ ha)⟩, rfl⟩
  rcases hcp {i} with h1 | h2
  · exact hnot_mem {i} j (by simpa using hij.symm) (h1 ▸ Submodule.mem_top)
  · exact hnot_mem {i}ᶜ i (by simp) (h2 ▸ Submodule.mem_top)

/-- On any nontrivial real inner product space, no family `f : ι → H` can have every finite subset
`s : Finset ι` (including `s = ∅`) do norm retrieval. -/
theorem not_forall_subset_doesNormRetrieval_of_nontrivial
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] (f : ι → H) :
    ¬ ∀ s : Finset ι, DoesNormRetrieval (fun i : s ↦ f i.1) := by
  intro hsub
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hnorm : ‖x‖ = ‖(0 : H)‖ :=
    (doesNormRetrieval_iff.mp (hsub ∅)) x 0 fun i ↦ (Finset.notMem_empty i.1 i.2).elim
  rw [norm_zero, norm_eq_zero] at hnorm
  exact hx hnorm

/-- If every `finrank ℝ H`-element subfamily of `f : ι → H` (with `2 ≤ finrank ℝ H ≤ card ι`) does
norm retrieval, then `f` is pairwise orthogonal. -/
theorem pairwise_inner_eq_zero_of_forall_card_eq_finrank_doesNormRetrieval
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [FiniteDimensional ℝ H]
    (hn : 2 ≤ Module.finrank ℝ H) (hcard : Module.finrank ℝ H ≤ Fintype.card ι) {f : ι → H}
    (hsub : ∀ s : Finset ι, s.card = Module.finrank ℝ H →
      DoesNormRetrieval (fun i : s ↦ f i.1)) :
    Pairwise fun i j ↦ ⟪f i, f j⟫_ℝ = 0 := by
  classical
  intro i j hij
  have hpair_card : ({i, j} : Finset ι).card ≤ Module.finrank ℝ H := by
    rw [Finset.card_pair hij]
    exact hn
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_superset_card_eq hpair_card (by simpa using hcard)
  have hi : i ∈ s := hs_sub (by simp)
  have hj : j ∈ s := hs_sub (by simp)
  have hscard : Fintype.card s = Module.finrank ℝ H := by rw [Fintype.card_coe, hs_card]
  have horth := pairwise_inner_eq_zero_of_doesNormRetrieval hscard (hsub s hs_card)
  exact horth (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun h ↦ hij (congrArg Subtype.val h))

private lemma exists_spanning_linearIndependent_superset
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Finite ι] {f : ι → H}
    (hspan : Submodule.span ℝ (Set.range f) = ⊤)
    (s₀ : Finset ι) (hli₀ : LinearIndependent ℝ (fun k : s₀ ↦ f k.1)) :
    ∃ B : Finset ι, s₀ ⊆ B ∧ LinearIndependent ℝ (fun k : B ↦ f k.1) ∧
      B.card = Module.finrank ℝ H ∧ Submodule.span ℝ (f '' (B : Set ι)) = ⊤ := by
  classical
  cases nonempty_fintype ι
  let P : Finset ι → Prop := fun s ↦ s₀ ⊆ s ∧ LinearIndependent ℝ (fun k : s ↦ f k.1)
  let F : Finset (Finset ι) := Finset.univ.filter P
  have hs₀F : s₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, Subset.rfl, hli₀⟩
  obtain ⟨B, hBF, hBmax⟩ := Finset.exists_max_image F Finset.card ⟨s₀, hs₀F⟩
  obtain ⟨hs₀B, hliB⟩ := (Finset.mem_filter.mp hBF).2
  have hspanB : Submodule.span ℝ (f '' (B : Set ι)) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    by_cases hmB : m ∈ B
    · exact Submodule.subset_span ⟨m, hmB, rfl⟩
    · by_contra hnot_span
      let B' : Finset ι := insert m B
      have hliB' : LinearIndependent ℝ (fun k : B' ↦ f k.1) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum_eq : ∑ k : B', g k • f k.1 =
            g ⟨m, Finset.mem_insert_self m B⟩ • f m +
              ∑ k : B, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • f k.1 := by
          have h1 := Finset.sum_insert (f := fun x : ι ↦
            if hx : x ∈ B' then g ⟨x, hx⟩ • f x else 0) hmB
          have hlhs : (∑ k : B', g k • f k.1) =
              ∑ x ∈ B', if hx : x ∈ B' then g ⟨x, hx⟩ • f x else 0 := by
            rw [← Finset.sum_attach B']
            exact Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left k.2]
          have hrhs : (∑ x ∈ B, if hx : x ∈ B' then g ⟨x, hx⟩ • f x else 0) =
              ∑ k : B, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • f k.1 := by
            rw [← Finset.sum_attach B]
            exact Finset.sum_congr rfl fun k _ ↦
              dite_eq_left (Finset.mem_insert_of_mem k.2)
          have hm_if : (if hx : m ∈ B' then g ⟨m, hx⟩ • f m else 0) =
              g ⟨m, Finset.mem_insert_self m B⟩ • f m :=
            dite_eq_left (Finset.mem_insert_self m B)
          exact hlhs.trans (h1.trans (congrArg₂ (· + ·) hm_if hrhs))
        rw [hsum_eq] at hg
        have hgm : g ⟨m, Finset.mem_insert_self m B⟩ = 0 := by
          by_contra hgm0
          have hfm : f m = (-(g ⟨m, Finset.mem_insert_self m B⟩)⁻¹) •
              ∑ k : B, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • f k.1 := by
            apply smul_right_injective H hgm0
            dsimp only
            rw [neg_smul, smul_neg, smul_inv_smul₀ hgm0, eq_neg_iff_add_eq_zero]
            exact hg
          have hsum_mem : (∑ k : B, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • f k.1) ∈
              Submodule.span ℝ (f '' (B : Set ι)) :=
            Submodule.sum_mem _ fun k _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.1, k.2, rfl⟩)
          exact hnot_span (hfm ▸ Submodule.smul_mem _ _ hsum_mem)
        rw [hgm, zero_smul, zero_add] at hg
        have hgB := Fintype.linearIndependent_iff.mp hliB
          (fun k : B ↦ g ⟨k.1, Finset.mem_insert_of_mem k.2⟩) hg
        rintro ⟨x, hx⟩
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact hgm
        · exact hgB ⟨x, hxB⟩
      have hB'F : B' ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hs₀B.trans (Finset.subset_insert m B), hliB'⟩
      have hle := hBmax B' hB'F
      rw [Finset.card_insert_of_notMem hmB] at hle
      omega
  have hrangeB : Set.range (fun k : B ↦ f k.1) = f '' (B : Set ι) := by ext x; simp
  have hcardB : B.card = Module.finrank ℝ H := by
    have h := finrank_span_eq_card hliB
    rw [hrangeB, hspanB, finrank_top, Fintype.card_coe] at h
    exact h.symm
  exact ⟨B, hs₀B, hliB, hcardB, hspanB⟩

/-- If every spanning subfamily of a finite spanning family `f : ι → H` in a finite-dimensional
real inner product space (`1 ≤ finrank ℝ H`) does norm retrieval, then every linearly independent
pair in `f` is orthogonal and `f` consists of an orthogonal basis `B` together with scalar
multiples of vectors in `B`. -/
theorem orthogonal_decomp_of_forall_spanning_subset_doesNormRetrieval
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Finite ι] [FiniteDimensional ℝ H]
    (hn : 1 ≤ Module.finrank ℝ H) {f : ι → H}
    (hspan : Submodule.span ℝ (Set.range f) = ⊤)
    (hsub : ∀ s : Finset ι, Submodule.span ℝ (f '' (s : Set ι)) = ⊤ →
      DoesNormRetrieval (fun i : s ↦ f i.1)) :
    (∀ i j : ι, LinearIndependent ℝ ![f i, f j] → ⟪f i, f j⟫_ℝ = 0) ∧
      ∃ B : Finset ι, B.card = Module.finrank ℝ H ∧
        Submodule.span ℝ (f '' (B : Set ι)) = ⊤ ∧
        (Pairwise fun i j : B ↦ ⟪f i.1, f j.1⟫_ℝ = 0) ∧
        ∀ k : ι, ∃ b ∈ B, ∃ c : ℝ, f k = c • f b := by
  classical
  have hpair_orth : ∀ i j : ι, LinearIndependent ℝ ![f i, f j] → ⟪f i, f j⟫_ℝ = 0 := by
    intro i j hli2
    have hij : i ≠ j := by
      rintro rfl
      have h := Fintype.linearIndependent_iff.mp hli2 ![1, -1] (by simp [Fin.sum_univ_two]) 0
      norm_num at h
    let s₀ : Finset ι := {i, j}
    let eqv : s₀ ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = i then 0 else 1
        invFun := fun k ↦ if k = 0 then ⟨i, by simp [s₀]⟩ else ⟨j, by simp [s₀]⟩
        left_inv := fun x ↦ by
          rcases Finset.mem_insert.mp x.2 with hxi | hxj
          · ext; simp [hxi]
          · rw [Finset.mem_singleton] at hxj
            ext; simp [hxj, hij.symm]
        right_inv := fun k ↦ by fin_cases k <;> simp [hij.symm] }
    have hli_s₀ : LinearIndependent ℝ (fun k : s₀ ↦ f k.1) := by
      have hfun : (fun k : s₀ ↦ f k.1) = ![f i, f j] ∘ eqv := by
        ext x
        rcases Finset.mem_insert.mp x.2 with hxi | hxj
        · simp [eqv, hxi]
        · rw [Finset.mem_singleton] at hxj
          simp [eqv, hxj, hij.symm]
      rw [hfun]
      exact hli2.comp eqv eqv.injective
    obtain ⟨B, hs₀B, _, hcardB, hspanB⟩ :=
      exists_spanning_linearIndependent_superset hspan s₀ hli_s₀
    have hcard_coe : Fintype.card B = Module.finrank ℝ H := by rw [Fintype.card_coe, hcardB]
    have horthB := pairwise_inner_eq_zero_of_doesNormRetrieval hcard_coe (hsub B hspanB)
    have hiB : i ∈ B := hs₀B (by simp [s₀])
    have hjB : j ∈ B := hs₀B (by simp [s₀])
    exact horthB (i := ⟨i, hiB⟩) (j := ⟨j, hjB⟩) (fun h ↦ hij (congrArg Subtype.val h))
  have hli_empty : LinearIndependent ℝ (fun k : (∅ : Finset ι) ↦ f k.1) :=
    Fintype.linearIndependent_iff.mpr fun _ _ k ↦ (Finset.notMem_empty k.1 k.2).elim
  obtain ⟨B, _, hliB, hcardB, hspanB⟩ :=
    exists_spanning_linearIndependent_superset hspan ∅ hli_empty
  have hcard_coe : Fintype.card B = Module.finrank ℝ H := by rw [Fintype.card_coe, hcardB]
  have horthB := pairwise_inner_eq_zero_of_doesNormRetrieval hcard_coe (hsub B hspanB)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hpair_orth, B, hcardB, hspanB, horthB, fun k ↦ ?_⟩
  by_cases hfk0 : f k = 0
  · obtain ⟨b₀, hb₀⟩ := hBne
    exact ⟨b₀, hb₀, 0, by simp [hfk0]⟩
  · by_contra hno
    push Not at hno
    have horth_all : ∀ b ∈ B, ⟪f k, f b⟫_ℝ = 0 := by
      intro b hb
      apply hpair_orth k b
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg0 : g 0 = 0 := by
        by_contra hg0_ne
        have hcol : f k = (-(g 0)⁻¹ * g 1) • f b := by
          apply smul_right_injective H hg0_ne
          dsimp only
          have hsc : g 0 * (-(g 0)⁻¹ * g 1) = -g 1 := by
            calc g 0 * (-(g 0)⁻¹ * g 1) = -(g 0 * (g 0)⁻¹) * g 1 := by ring
              _ = -1 * g 1 := by rw [mul_inv_cancel₀ hg0_ne]
              _ = -g 1 := by ring
          rw [smul_smul, hsc, neg_smul, eq_neg_iff_add_eq_zero]
          exact hg
        exact hno b hb (-(g 0)⁻¹ * g 1) hcol
      rw [hg0, zero_smul, zero_add] at hg
      have hfb_ne : f b ≠ 0 := hliB.ne_zero ⟨b, hb⟩
      have hg1 : g 1 = 0 := (smul_eq_zero.mp hg).resolve_right hfb_ne
      intro m; fin_cases m <;> assumption
    have hfk_orth : f k ∈ (Submodule.span ℝ (f '' (B : Set ι)))ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨b, hb, rfl⟩
        exact horth_all b hb
      | zero => simp
      | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
      | smul a u _ hu => rw [inner_smul_right, hu, mul_zero]
    rw [hspanB, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hfk_orth
    exact hfk0 hfk_orth

/-- Three-vector frame `![e₀, e₁, 2 • e₀]` in `EuclideanSpace ℝ (Fin 2)` whose spanning subsets
all do norm retrieval while `0 ≠ 2` are collinear rather than orthogonal. -/
noncomputable def collinearSpanningFrame : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1,
    (2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0]

/-- Definitional equation for `collinearSpanningFrame`. -/
theorem collinearSpanningFrame_def :
    collinearSpanningFrame =
      ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1,
        (2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0] := by rfl

/-- `collinearSpanningFrame` is a `(1, 5)`-Hilbert frame in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isHilbertFrame_collinearSpanningFrame :
    InnerProductSpace.IsHilbertFrame ℝ collinearSpanningFrame 1 5 := by
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨one_pos, by norm_num, fun x ↦ ?_⟩
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb (k : Fin 2) : ⟪b k, x⟫_ℝ = x k := by
    rw [real_inner_comm]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  have hsum : ∑ i : Fin 3, ‖⟪collinearSpanningFrame i, x⟫_ℝ‖ ^ 2 =
      5 * (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [Fin.sum_univ_three]
    change ‖⟪b 0, x⟫_ℝ‖ ^ 2 + ‖⟪b 1, x⟫_ℝ‖ ^ 2 + ‖⟪(2 : ℝ) • b 0, x⟫_ℝ‖ ^ 2 = _
    rw [inner_smul_left, RCLike.conj_to_real, hb 0, hb 1]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  refine ⟨(hasSum_fintype _).summable, ?_, ?_⟩
  · rw [tsum_fintype, hsum, hnorm]
    linarith [sq_nonneg (x 0)]
  · rw [tsum_fintype, hsum, hnorm]
    linarith [sq_nonneg (x 1)]

/-- Every spanning subset of `collinearSpanningFrame` does norm retrieval in `ℝ²`. -/
theorem forall_spanning_subset_doesNormRetrieval_collinearSpanningFrame :
    ∀ s : Finset (Fin 3),
      Submodule.span ℝ (collinearSpanningFrame '' (s : Set (Fin 3))) = ⊤ →
      DoesNormRetrieval (fun i : s ↦ collinearSpanningFrame i.1) := by
  intro s hspan
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb (w : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) : ⟪w, b k⟫_ℝ = w k := by
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  have h1_mem : (1 : Fin 3) ∈ s := by
    by_contra h1_not
    have he1_mem : b 1 ∈
        Submodule.span ℝ (collinearSpanningFrame '' (s : Set (Fin 3))) :=
      hspan ▸ Submodule.mem_top
    have hcoord1_zero : ∀ z ∈ Submodule.span ℝ (collinearSpanningFrame '' (s : Set (Fin 3))),
        z 1 = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨i, hi, rfl⟩
        fin_cases i
        · simp [collinearSpanningFrame]
        · exact (h1_not hi).elim
        · simp [collinearSpanningFrame]
      | zero => simp
      | add u v _ _ hu hv => simp [hu, hv]
      | smul a u _ hu => simp [hu]
    have h := hcoord1_zero _ he1_mem
    simp [b] at h
  have h02_mem : (0 : Fin 3) ∈ s ∨ (2 : Fin 3) ∈ s := by
    by_contra hnone
    push Not at hnone
    have he0_mem : b 0 ∈
        Submodule.span ℝ (collinearSpanningFrame '' (s : Set (Fin 3))) :=
      hspan ▸ Submodule.mem_top
    have hcoord0_zero : ∀ z ∈ Submodule.span ℝ (collinearSpanningFrame '' (s : Set (Fin 3))),
        z 0 = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨i, hi, rfl⟩
        fin_cases i
        · exact (hnone.1 hi).elim
        · simp [collinearSpanningFrame]
        · exact (hnone.2 hi).elim
      | zero => simp
      | add u v _ _ hu hv => simp [hu, hv]
      | smul a u _ hu => simp [hu]
    have h := hcoord0_zero _ he0_mem
    simp [b] at h
  rw [doesNormRetrieval_iff]
  intro x y hxy
  have hx1 : |x 1| = |y 1| := by
    have h := hxy ⟨1, h1_mem⟩
    change |⟪x, b 1⟫_ℝ| = |⟪y, b 1⟫_ℝ| at h
    rwa [hb x 1, hb y 1] at h
  have hx0 : |x 0| = |y 0| := by
    rcases h02_mem with h0 | h2
    · have h := hxy ⟨0, h0⟩
      change |⟪x, b 0⟫_ℝ| = |⟪y, b 0⟫_ℝ| at h
      rwa [hb x 0, hb y 0] at h
    · have h := hxy ⟨2, h2⟩
      change |⟪x, (2 : ℝ) • b 0⟫_ℝ| = |⟪y, (2 : ℝ) • b 0⟫_ℝ| at h
      rw [inner_smul_right, inner_smul_right, hb x 0, hb y 0, abs_mul, abs_mul] at h
      norm_num at h
      exact h
  apply (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, hx0, hx1]

/-- Distinct indices `0` and `2` of `collinearSpanningFrame` are non-orthogonal
(`⟪f 0, f 2⟫ = 2`). -/
theorem inner_collinearSpanningFrame_zero_two_ne_zero :
    (0 : Fin 3) ≠ 2 ∧ ⟪collinearSpanningFrame 0, collinearSpanningFrame 2⟫_ℝ ≠ 0 := by
  refine ⟨by decide, ?_⟩
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  change ⟪b 0, (2 : ℝ) • b 0⟫_ℝ ≠ 0
  rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one 0]
  norm_num

/-- Orthogonal projection of a phase-retrievable family `f : ι → H` onto a closed subspace `W`
does phase retrieval in `W`. -/
theorem DoesPhaseRetrieval.orthogonalProjectionOnto
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Submodule ℝ H) [W.HasOrthogonalProjection] {f : ι → H}
    (hf : DoesPhaseRetrieval f) :
    DoesPhaseRetrieval (fun i ↦ W.orthogonalProjectionOnto (f i)) := by
  rw [doesPhaseRetrieval_iff] at hf ⊢
  intro x y hxy
  rcases hf (x : H) (y : H) fun i ↦ by
      simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using hxy i with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- Orthogonal projection of a norm-retrievable family `f : ι → H` onto a closed subspace `W`
does norm retrieval in `W`. -/
theorem DoesNormRetrieval.orthogonalProjectionOnto
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Submodule ℝ H) [W.HasOrthogonalProjection] {f : ι → H}
    (hf : DoesNormRetrieval f) :
    DoesNormRetrieval (fun i ↦ W.orthogonalProjectionOnto (f i)) := by
  rw [doesNormRetrieval_iff] at hf ⊢
  intro x y hxy
  exact hf (x : H) (y : H) fun i ↦ by
    simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using hxy i

/-- Orthogonal projection of an `(A, B)`-Hilbert frame `f : ι → H` onto a closed subspace `W`
is an `(A, B)`-Hilbert frame in `W`. -/
theorem isHilbertFrame_orthogonalProjectionOnto
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Submodule ℝ H) [W.HasOrthogonalProjection] {f : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℝ f A B) :
    InnerProductSpace.IsHilbertFrame ℝ (fun i ↦ W.orthogonalProjectionOnto (f i)) A B := by
  obtain ⟨hA, hAB, hxf⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA, hAB, fun x ↦ ?_⟩
  have hnorm_coe : ‖(x : H)‖ = ‖x‖ := rfl
  simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hnorm_coe]
    using hxf (x : H)

/-! ### Non-frame phase-retrievable example in `ℓ²(ℕ, ℝ)` -/

/-- The family `{e_i + e_j}_{i < j}` in `ℓ²(ℕ, ℝ)`. -/
noncomputable def pairSumFamily (p : {p : ℕ × ℕ // p.1 < p.2}) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 p.1.1 (1 : ℝ) + lp.single 2 p.1.2 (1 : ℝ)

/-- Definitional equation for `pairSumFamily`. -/
theorem pairSumFamily_def (p : {p : ℕ × ℕ // p.1 < p.2}) :
    pairSumFamily p = lp.single 2 p.1.1 (1 : ℝ) + lp.single 2 p.1.2 (1 : ℝ) := by rfl

private lemma exists_monochromatic_triangle_finSix (c : ℕ → ℕ → Prop) :
    ∃ p q r : ℕ, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
      ((c p q ∧ c q r ∧ c p r) ∨ (¬ c p q ∧ ¬ c q r ∧ ¬ c p r)) := by
  classical
  let s : Finset ℕ := {1, 2, 3, 4, 5}
  have hsum : (s.filter (fun m ↦ c 0 m)).card + (s.filter (fun m ↦ ¬ c 0 m)).card = 5 := by
    have h := Finset.card_filter_add_card_filter_not (fun m ↦ c 0 m) (s := s)
    have hsc : s.card = 5 := by decide
    omega
  have hcases : 3 ≤ (s.filter (fun m ↦ c 0 m)).card ∨
      3 ≤ (s.filter (fun m ↦ ¬ c 0 m)).card := by omega
  rcases hcases with h1 | h2
  · obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < (s.filter (fun m ↦ c 0 m)).card)
    have ha0 : a ≠ 0 ∧ c 0 a := by
      have hm := Finset.mem_filter.mp ha
      have hs : a ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := hm.1
      refine ⟨?_, hm.2⟩
      fin_cases hs <;> decide
    have hb0 : b ≠ 0 ∧ c 0 b := by
      have hm := Finset.mem_filter.mp hb
      have hs : b ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := hm.1
      refine ⟨?_, hm.2⟩
      fin_cases hs <;> decide
    have hd0 : d ≠ 0 ∧ c 0 d := by
      have hm := Finset.mem_filter.mp hd
      have hs : d ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := hm.1
      refine ⟨?_, hm.2⟩
      fin_cases hs <;> decide
    by_cases hcab : c a b
    · exact ⟨0, a, b, ha0.1.symm, hab, hb0.1.symm, Or.inl ⟨ha0.2, hcab, hb0.2⟩⟩
    by_cases hcbd : c b d
    · exact ⟨0, b, d, hb0.1.symm, hbd, hd0.1.symm, Or.inl ⟨hb0.2, hcbd, hd0.2⟩⟩
    by_cases hcad : c a d
    · exact ⟨0, a, d, ha0.1.symm, had, hd0.1.symm, Or.inl ⟨ha0.2, hcad, hd0.2⟩⟩
    exact ⟨a, b, d, hab, hbd, had, Or.inr ⟨hcab, hcbd, hcad⟩⟩
  · obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < (s.filter (fun m ↦ ¬ c 0 m)).card)
    have ha0 : a ≠ 0 ∧ ¬ c 0 a := by
      have hm := Finset.mem_filter.mp ha
      have hs : a ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := hm.1
      refine ⟨?_, hm.2⟩
      fin_cases hs <;> decide
    have hb0 : b ≠ 0 ∧ ¬ c 0 b := by
      have hm := Finset.mem_filter.mp hb
      have hs : b ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := hm.1
      refine ⟨?_, hm.2⟩
      fin_cases hs <;> decide
    have hd0 : d ≠ 0 ∧ ¬ c 0 d := by
      have hm := Finset.mem_filter.mp hd
      have hs : d ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := hm.1
      refine ⟨?_, hm.2⟩
      fin_cases hs <;> decide
    by_cases hcab : c a b
    · by_cases hcbd : c b d
      · by_cases hcad : c a d
        · exact ⟨a, b, d, hab, hbd, had, Or.inl ⟨hcab, hcbd, hcad⟩⟩
        · exact ⟨0, a, d, ha0.1.symm, had, hd0.1.symm, Or.inr ⟨ha0.2, hcad, hd0.2⟩⟩
      · exact ⟨0, b, d, hb0.1.symm, hbd, hd0.1.symm, Or.inr ⟨hb0.2, hcbd, hd0.2⟩⟩
    · exact ⟨0, a, b, ha0.1.symm, hab, hb0.1.symm, Or.inr ⟨ha0.2, hcab, hb0.2⟩⟩

private lemma lp_real_tendsto_zero (w : lp (fun _ : ℕ ↦ ℝ) 2) :
    Filter.Tendsto (fun n ↦ w n ^ 2) Filter.atTop (nhds 0) := by
  have hmem := lp.memℓp w
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; norm_num
  have hsum : Summable (fun n : ℕ ↦ w n ^ 2) := by
    simpa [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hmem.summable h2pos
  exact hsum.tendsto_atTop_zero

/-- `{e_i + e_j}_{i < j}` does phase retrieval in `ℓ²(ℕ, ℝ)`. -/
theorem doesPhaseRetrieval_pairSumFamily : DoesPhaseRetrieval pairSumFamily := by
  refine (doesPhaseRetrieval_iff_hasComplementProperty pairSumFamily).mpr
    (hasComplementProperty_iff.mpr fun I ↦ ?_)
  by_contra hnot
  push Not at hnot
  obtain ⟨u, hu, hu0⟩ := (topologicalClosure_ne_top_iff_exists_orthogonal_ne_zero _).mp hnot.1
  obtain ⟨v, hv, hv0⟩ := (topologicalClosure_ne_top_iff_exists_orthogonal_ne_zero _).mp hnot.2
  let edgeInI : ℕ → ℕ → Prop := fun a b ↦
    if h : a < b then ⟨(a, b), h⟩ ∈ I else if h' : b < a then ⟨(b, a), h'⟩ ∈ I else False
  have hu_edge : ∀ a b : ℕ, a ≠ b → edgeInI a b → u a + u b = 0 := by
    intro a b hab hedge
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hmem : ⟨(a, b), hlt⟩ ∈ I := by simpa [edgeInI, hlt] using hedge
      have h0 : ⟪u, pairSumFamily ⟨(a, b), hlt⟩⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hu _ (Submodule.subset_span ⟨_, hmem, rfl⟩)
      simpa [pairSumFamily, inner_add_right, lp.inner_single_right] using h0
    · exact (hab rfl).elim
    · have hnotlt : ¬ a < b := Nat.not_lt.mpr hgt.le
      have hmem : ⟨(b, a), hgt⟩ ∈ I := by simpa [edgeInI, hnotlt, hgt] using hedge
      have h0 : ⟪u, pairSumFamily ⟨(b, a), hgt⟩⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hu _ (Submodule.subset_span ⟨_, hmem, rfl⟩)
      have hba : u b + u a = 0 := by
        simpa [pairSumFamily, inner_add_right, lp.inner_single_right] using h0
      linarith
  have hv_edge : ∀ a b : ℕ, a ≠ b → ¬ edgeInI a b → v a + v b = 0 := by
    intro a b hab hedge
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hmem : ⟨(a, b), hlt⟩ ∈ Iᶜ := by simpa [edgeInI, hlt] using hedge
      have h0 : ⟪v, pairSumFamily ⟨(a, b), hlt⟩⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hv _ (Submodule.subset_span ⟨_, hmem, rfl⟩)
      simpa [pairSumFamily, inner_add_right, lp.inner_single_right] using h0
    · exact (hab rfl).elim
    · have hnotlt : ¬ a < b := Nat.not_lt.mpr hgt.le
      have hmem : ⟨(b, a), hgt⟩ ∈ Iᶜ := by simpa [edgeInI, hnotlt, hgt] using hedge
      have h0 : ⟪v, pairSumFamily ⟨(b, a), hgt⟩⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hv _ (Submodule.subset_span ⟨_, hmem, rfl⟩)
      have hba : v b + v a = 0 := by
        simpa [pairSumFamily, inner_add_right, lp.inner_single_right] using h0
      linarith
  have hprod_zero : ∀ n : ℕ, u n = 0 ∨ v n = 0 := by
    obtain ⟨p, q, r, hpq, hqr, hpr, hmono⟩ := exists_monochromatic_triangle_finSix edgeInI
    rcases hmono with ⟨hpqI, hqrI, hprI⟩ | ⟨hpqI, hqrI, hprI⟩
    · have h1 := hu_edge p q hpq hpqI
      have h2 := hu_edge q r hqr hqrI
      have h3 := hu_edge p r hpr hprI
      have hup : u p = 0 := by linarith
      have huq : u q = 0 := by linarith
      have hur : u r = 0 := by linarith
      have hor : ∀ n : ℕ, u n = 0 ∨ v n = -v p := fun n ↦ by
        by_cases hnp : n = p
        · exact Or.inl (hnp ▸ hup)
        by_cases hnq : n = q
        · exact Or.inl (hnq ▸ huq)
        by_cases hnr : n = r
        · exact Or.inl (hnr ▸ hur)
        by_cases he : edgeInI p n
        · left; have := hu_edge p n (Ne.symm hnp) he; linarith
        · right; have := hv_edge p n (Ne.symm hnp) he; linarith
      have hvp : v p = 0 := by
        by_contra hvp0
        obtain ⟨n₁, hn₁⟩ : ∃ n₁, u n₁ ≠ 0 := by
          by_contra hall; push Not at hall; exact hu0 (lp.ext (funext fun n ↦ hall n))
        have hvn₁ : v n₁ = -v p := (hor n₁).resolve_left hn₁
        have htend_u := (lp_real_tendsto_zero u).eventually
          (gt_mem_nhds (sq_pos_of_ne_zero hn₁))
        have htend_v := (lp_real_tendsto_zero v).eventually
          (gt_mem_nhds (sq_pos_of_ne_zero hvp0))
        obtain ⟨m, ⟨hmu, hmv⟩, hmn₁⟩ :=
          ((htend_u.and htend_v).and (Filter.eventually_gt_atTop n₁)).exists
        have hum0 : u m = 0 := by
          rcases hor m with h0 | hvp_m
          · exact h0
          · exfalso; rw [hvp_m, neg_sq] at hmv; exact lt_irrefl _ hmv
        have h_not_e : ¬ edgeInI n₁ m := fun he ↦ by
          have := hu_edge n₁ m hmn₁.ne he
          rw [hum0, add_zero] at this
          exact hn₁ this
        have hvm := hv_edge n₁ m hmn₁.ne h_not_e
        have hvm_eq : v m = v p := by linarith
        rw [hvm_eq] at hmv
        exact lt_irrefl _ hmv
      intro n
      rcases hor n with h0 | hvp_n
      · exact Or.inl h0
      · exact Or.inr (by rw [hvp_n, hvp, neg_zero])
    · have h1 := hv_edge p q hpq hpqI
      have h2 := hv_edge q r hqr hqrI
      have h3 := hv_edge p r hpr hprI
      have hvp : v p = 0 := by linarith
      have hvq : v q = 0 := by linarith
      have hvr : v r = 0 := by linarith
      have hor : ∀ n : ℕ, v n = 0 ∨ u n = -u p := fun n ↦ by
        by_cases hnp : n = p
        · exact Or.inl (hnp ▸ hvp)
        by_cases hnq : n = q
        · exact Or.inl (hnq ▸ hvq)
        by_cases hnr : n = r
        · exact Or.inl (hnr ▸ hvr)
        by_cases he : edgeInI p n
        · right; have := hu_edge p n (Ne.symm hnp) he; linarith
        · left; have := hv_edge p n (Ne.symm hnp) he; linarith
      have hup : u p = 0 := by
        by_contra hup0
        obtain ⟨n₁, hn₁⟩ : ∃ n₁, v n₁ ≠ 0 := by
          by_contra hall; push Not at hall; exact hv0 (lp.ext (funext fun n ↦ hall n))
        have hun₁ : u n₁ = -u p := (hor n₁).resolve_left hn₁
        have htend_v := (lp_real_tendsto_zero v).eventually
          (gt_mem_nhds (sq_pos_of_ne_zero hn₁))
        have htend_u := (lp_real_tendsto_zero u).eventually
          (gt_mem_nhds (sq_pos_of_ne_zero hup0))
        obtain ⟨m, ⟨hmv, hmu⟩, hmn₁⟩ :=
          ((htend_v.and htend_u).and (Filter.eventually_gt_atTop n₁)).exists
        have hvm0 : v m = 0 := by
          rcases hor m with h0 | hup_m
          · exact h0
          · exfalso; rw [hup_m, neg_sq] at hmu; exact lt_irrefl _ hmu
        have he : edgeInI n₁ m := by
          by_contra h_not_e
          have := hv_edge n₁ m hmn₁.ne h_not_e
          rw [hvm0, add_zero] at this
          exact hn₁ this
        have hum := hu_edge n₁ m hmn₁.ne he
        have hum_eq : u m = u p := by linarith
        rw [hum_eq] at hmu
        exact lt_irrefl _ hmu
      intro n
      rcases hor n with h0 | hup_n
      · exact Or.inr h0
      · exact Or.inl (by rw [hup_n, hup, neg_zero])
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, u n₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu0 (lp.ext (funext fun n ↦ hall n))
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, v n₂ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv0 (lp.ext (funext fun n ↦ hall n))
  have hvn₁ : v n₁ = 0 := (hprod_zero n₁).resolve_left hn₁
  have hun₂ : u n₂ = 0 := (hprod_zero n₂).resolve_right hn₂
  have hn₁₂ : n₁ ≠ n₂ := fun h ↦ hn₁ (h ▸ hun₂)
  by_cases he : edgeInI n₁ n₂
  · have := hu_edge n₁ n₂ hn₁₂ he
    rw [hun₂, add_zero] at this
    exact hn₁ this
  · have := hv_edge n₁ n₂ hn₁₂ he
    rw [hvn₁, zero_add] at this
    exact hn₂ this

/-- `{e_i + e_j}_{i < j}` fails the Bessel upper bound for every `B : ℝ` and hence is not a frame
for `ℓ²(ℕ, ℝ)`. -/
theorem not_isBesselFamily_pairSumFamily (B : ℝ) :
    ¬ InnerProductSpace.IsBesselFamily ℝ pairSumFamily B := by
  intro hbes
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hx_norm : ‖x‖ = 1 := by
    have h2 : (0 : ℝ≥0∞) < 2 := by norm_num
    rw [lp.norm_single h2]
    norm_num
  obtain ⟨_, hxf⟩ := InnerProductSpace.isBesselFamily_iff.mp hbes
  obtain ⟨hsum, hle⟩ := hxf x
  rw [hx_norm, one_pow, mul_one] at hle
  obtain ⟨N, hN⟩ := exists_nat_gt B
  let emb : Fin N ↪ {p : ℕ × ℕ // p.1 < p.2} :=
    ⟨fun k ↦ ⟨(0, k.1 + 1), Nat.zero_lt_succ k.1⟩, fun a b h ↦ by
      have h1 : a.1 + 1 = b.1 + 1 := congrArg (fun p : {p : ℕ × ℕ // p.1 < p.2} ↦ p.1.2) h
      exact Fin.ext (by omega)⟩
  let s : Finset {p : ℕ × ℕ // p.1 < p.2} := Finset.univ.map emb
  have hsum_s : ∑ p ∈ s, ‖⟪pairSumFamily p, x⟫_ℝ‖ ^ 2 ≤ ∑' p, ‖⟪pairSumFamily p, x⟫_ℝ‖ ^ 2 :=
    hsum.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
  have hval : ∑ p ∈ s, ‖⟪pairSumFamily p, x⟫_ℝ‖ ^ 2 = (N : ℝ) := by
    rw [Finset.sum_map]
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        ‖⟪pairSumFamily (emb k), x⟫_ℝ‖ ^ 2 = 1 := fun k _ ↦ by
      have he1 : (emb k).1.1 = 0 := rfl
      have he2 : (emb k).1.2 = k.1 + 1 := rfl
      rw [pairSumFamily_def, inner_add_left, he1, he2]
      simp [x, lp.inner_single_right]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  linarith

end OrthogonalityRigidity

end Papers.arxiv_2107_09606
