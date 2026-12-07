module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Selectors of discrete
   coarse spaces", arXiv:2101.07199, https://arxiv.org/abs/2101.07199. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_07199.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.UniformSpace.Closeds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# General Coarse Spaces, the Lattice Counterexample, and Uniform Selectors

This module formalizes Theorem 5, Remark 6, and Section 3 Comment 1 of Igor Protasov,
*Selectors of discrete coarse spaces* (`arXiv:2101.07199`), using standard Lean axioms:

1. **Theorem 5** (`theorem5_isSelector_ofBornology_of_isSelector`,
   `theorem5_hasSelector_ofBornology_of_hasSelector`): every 2-selector of a connected coarse space
   `(X, ℰ)` is also a 2-selector of its associated discrete coarse space `X_ℬ`
   (`CoarseSpace.ofBornology X` for `ℬ = CoarseSpace.toBornology X`).
2. **Remark 6** (`dist_intProd_eq_max`, `remark6_intProd_not_hasSelector_pairFamily`): the converse
   of Theorem 5 fails; on `ℤ × ℤ` equipped with the `L^∞` metric
   `d((x₁, x₂), (y₁, y₂)) = max |x₁ - y₁| |x₂ - y₂|`, the metric coarse space
   `CoarseSpace.ofPseudoMetricSpace (ℤ × ℤ)` does not admit a 2-selector.
3. **Section 3, Comment 1** (`uniformPairFamily`, `IsUniformSelector`, `HasUniformSelector`,
   `inscribedPolygonCenter`, `inscribedPolygonVertex`, `InscribedPolygons`,
   `countable_inscribedPolygons`, `discreteTopology_inscribedPolygons`,
   `comment1_inscribedPolygons_not_hasUniformPairSelector`): uniform selectors on
   `TopologicalSpace.Closeds X` endowed with the Hausdorff–Bourbaki uniformity, together with the
   countable discrete Euclidean subspace of vertices of regular `(n + 3)`-gons inscribed in
   pairwise disjoint unit circles in `ℝ²`, which admits no uniform 2-selector.

## Source correspondence

- `main.tex` (arXiv:2101.07199v3):
  - Section 2, Theorem 5 (lines 392–418): 2-selectors descend from `(X, ℰ)` to `X_ℬ`.
  - Section 2, Remark 6 (lines 422–444): `(ℤ × ℤ, d_∞)` has no coarse 2-selector.
  - Section 3, Comment 1 (lines 457–473): countable discrete union of inscribed regular polygons in
    `ℝ²` admits no uniform 2-selector.

## Formalization Notes

None for the results in this module.
-/

public section

open CoarseSpace Set
open scoped Uniformity

namespace Papers.arxiv_2101_07199

/-! ### 1. Theorem 5: Descent of 2-selectors to the discrete coarse space `X_ℬ` -/

section Theorem5

private theorem pair_diff_subsingleton {X : Type*} {A B : Set X}
    (hpair : ∃ x y : X, x ≠ y ∧ A = {x, y}) (hinter : (A ∩ B).Nonempty)
    {u v : X} (hu : u ∈ A \ B) (hv : v ∈ A \ B) : u = v := by
  obtain ⟨x, y, _, rfl⟩ := hpair
  obtain ⟨b, hbA, hbB⟩ := hinter
  rcases hbA with rfl | hby
  · have hux : u ≠ b := fun h ↦ hu.2 (h ▸ hbB)
    have hvx : v ≠ b := fun h ↦ hv.2 (h ▸ hbB)
    exact (by simpa [hux] using hu.1 : u = y).trans (by simpa [hvx] using hv.1 : v = y).symm
  · rw [mem_singleton_iff] at hby; subst hby
    have huy : u ≠ b := fun h ↦ hu.2 (h ▸ hbB)
    have hvy : v ≠ b := fun h ↦ hv.2 (h ▸ hbB)
    exact (by simpa [huy] using hu.1 : u = x).trans (by simpa [hvy] using hv.1 : v = x).symm

/-- Theorem 5 (`main.tex:392-418`): if `f` is a 2-selector of a connected coarse space `(X, ℰ)`
with bornology `ℬ` of bounded subsets, then `f` is a 2-selector of the discrete coarse space
`X_ℬ` (`CoarseSpace.ofBornology X`). -/
theorem theorem5_isSelector_ofBornology_of_isSelector
    {X : Type*} [CoarseSpace X] [CoarseSpace.IsConnected X]
    {f : CoarseSpace.pairFamily X → X}
    (hf : CoarseSpace.IsSelector (CoarseSpace.pairFamily X) f) :
    @CoarseSpace.IsSelector X (@CoarseSpace.ofBornology X (CoarseSpace.toBornology X))
      (CoarseSpace.pairFamily X) f := by
  rw [@CoarseSpace.isSelector_iff_forall_controlled X
    (@CoarseSpace.ofBornology X (CoarseSpace.toBornology X)) (CoarseSpace.pairFamily X) f]
  refine ⟨fun E hE ↦ ?_, hf.mem⟩
  obtain ⟨B, hB_born, hEB⟩ :=
    (@isControlled_ofBornology_iff_discreteEntourage X (CoarseSpace.toBornology X) E).mp hE
  have hB : CoarseSpace.IsBounded B := CoarseSpace.isBounded_toBornology_iff.mp hB_born
  let U : SetRel (CoarseSpace.pairFamily X) (CoarseSpace.pairFamily X) :=
    Prod.map (Subtype.val : CoarseSpace.pairFamily X → Hyperballean X) Subtype.val ⁻¹'
      expRel (discreteEntourage B)
  have hF₀ : CoarseSpace.IsControlled (Prod.map f f '' U) :=
    (CoarseSpace.isSelector_iff_forall_controlled.mp hf).1
      (isControlled_discreteEntourage_of_isBounded hB)
  let F : SetRel X X := SetRel.id ∪ (Prod.map f f '' U) ∪ SetRel.inv (Prod.map f f '' U)
  have hF : CoarseSpace.IsControlled F := hF₀.symm_refl_superset
  have hF_symm : F.IsSymm := CoarseSpace.isSymm_id_union_inv (Prod.map f f '' U)
  let C : Set X := B ∪ F.image B
  rw [@isControlled_ofBornology_iff_discreteEntourage X (CoarseSpace.toBornology X)]
  refine ⟨C, CoarseSpace.isBounded_toBornology_iff.mpr (hB.union (hB.image_isControlled hF)), ?_⟩
  rintro _ ⟨⟨A, A'⟩, hAA', rfl⟩
  have hAA'_B : (A.1, A'.1) ∈ expRel (discreteEntourage B) := expRel_mono hEB hAA'
  have hf_rel : (f A, f A') ∈ F := Or.inl (Or.inr ⟨(A, A'), hAA'_B, rfl⟩)
  obtain ⟨hdiff, hiff⟩ := mem_expRel_discreteEntourage_iff.mp hAA'_B
  rw [mem_discreteEntourage_iff]
  by_cases hA_inter : ((A.1 : Set X) ∩ B).Nonempty
  · by_cases hC_both : f A ∈ C ∧ f A' ∈ C
    · exact Or.inr hC_both
    · have hfA_notB : f A ∉ B := fun h1 ↦ hC_both ⟨Or.inl h1, Or.inr ⟨f A, h1, hf_rel⟩⟩
      have hfA'_notB : f A' ∉ B := fun h2 ↦
        hC_both ⟨Or.inr ⟨f A', h2, hF_symm.symm _ _ hf_rel⟩, Or.inl h2⟩
      exact Or.inl (pair_diff_subsingleton (mem_pairFamily_iff_exists_ne.mp A.2) hA_inter
        ⟨hf.mem A, hfA_notB⟩ (hdiff.symm ▸ ⟨hf.mem A', hfA'_notB⟩))
  · have hA'_inter : ¬ ((A'.1 : Set X) ∩ B).Nonempty := fun h ↦ hA_inter (hiff.mpr h)
    have hA_eq : (A.1 : Set X) \ B = (A.1 : Set X) :=
      sdiff_eq_left.mpr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hA_inter))
    have hA'_eq : (A'.1 : Set X) \ B = (A'.1 : Set X) :=
      sdiff_eq_left.mpr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hA'_inter))
    exact Or.inl (congrArg f (Subtype.ext (Hyperballean.coe_injective (by
      rw [← hA_eq, ← hA'_eq, hdiff]))))

/-- Existence form of Theorem 5 (`main.tex:392-418`): if a connected coarse space `(X, ℰ)` admits
a 2-selector, then so does its associated discrete coarse space `X_ℬ`. -/
theorem theorem5_hasSelector_ofBornology_of_hasSelector
    {X : Type*} [CoarseSpace X] [CoarseSpace.IsConnected X]
    (h : CoarseSpace.HasSelector (CoarseSpace.pairFamily X)) :
    @CoarseSpace.HasSelector X (@CoarseSpace.ofBornology X (CoarseSpace.toBornology X))
      (CoarseSpace.pairFamily X) :=
  let ⟨f, hf⟩ := h
  ⟨f, theorem5_isSelector_ofBornology_of_isSelector hf⟩

end Theorem5

/-! ### 2. Discrete intermediate-value helper and Remark 6 on `(ℤ × ℤ, d_∞)` -/

private theorem exists_switch_of_path {P : ℕ → Prop} {m : ℕ}
    (h0 : P 0) (hm : ¬ P m) : ∃ k < m, P k ∧ ¬ P (k + 1) := by
  induction m with
  | zero => exact (hm h0).elim
  | succ n ih =>
    by_cases hn : P n
    · exact ⟨n, Nat.lt_succ_self n, hn, hm⟩
    · obtain ⟨k, hk, hPk, hPk1⟩ := ih hn
      exact ⟨k, Nat.lt_succ_of_lt hk, hPk, hPk1⟩

section Remark6

/-- On `ℤ × ℤ`, Mathlib's product metric is the `L^∞` metric
`d((x₁, x₂), (y₁, y₂)) = max |x₁ - y₁| |x₂ - y₂|` (`main.tex:430-432`). -/
theorem dist_intProd_eq_max (x y : ℤ × ℤ) :
    dist x y = max |(x.1 : ℝ) - y.1| |(x.2 : ℝ) - y.2| := by
  rw [Prod.dist_eq, Int.dist_eq, Int.dist_eq]

private def intSpherePath (M k : ℕ) : ℤ × ℤ :=
  if k ≤ M then ((M : ℤ), (k : ℤ))
  else if k ≤ 3 * M then (2 * (M : ℤ) - (k : ℤ), (M : ℤ))
  else (-(M : ℤ), 4 * (M : ℤ) - (k : ℤ))

private theorem intSpherePath_end {M : ℕ} (hM : 1 ≤ M) :
    intSpherePath M (4 * M) = -(intSpherePath M 0) := by
  have h1 : ¬ 4 * M ≤ M := by omega
  have h2 : ¬ 4 * M ≤ 3 * M := by omega
  simp [intSpherePath, h1, h2]

private theorem dist_intSpherePath_zero {M k : ℕ} (hk : k ≤ 4 * M) :
    dist (intSpherePath M k) 0 = (M : ℝ) := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [dist_intProd_eq_max]
  unfold intSpherePath
  split_ifs with h1 h2
  · simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, sub_zero, Int.cast_natCast,
      abs_of_nonneg hM0, abs_of_nonneg hk0]
    exact max_eq_left (by exact_mod_cast h1)
  · have hle1 : (k : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast h2
    have hle2 : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show M ≤ k by omega)
    simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, sub_zero, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg hM0]
    exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have hle1 : (k : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hk
    have hle2 : 3 * (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 * M ≤ k by omega)
    simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, sub_zero, Int.cast_neg, Int.cast_sub,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, abs_neg, abs_of_nonneg hM0]
    exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem dist_intSpherePath_succ {M k : ℕ} (hk : k < 4 * M) :
    dist (intSpherePath M k) (intSpherePath M (k + 1)) ≤ 1 := by
  rw [dist_intProd_eq_max, max_le_iff]
  unfold intSpherePath
  split_ifs with h1 h2 h3 h4 h5
  · norm_num
  · have hkm : k = M := by omega
    subst hkm; constructor <;> (push_cast; ring_nf; norm_num)
  · omega
  · omega
  · constructor <;> (push_cast; ring_nf; norm_num)
  · have hk3 : k = 3 * M := by omega
    subst hk3; constructor <;> (push_cast; ring_nf; norm_num)
  · omega
  · omega
  · constructor <;> (push_cast; ring_nf; norm_num)

private theorem dist_intProd_neg_neg (x y : ℤ × ℤ) : dist (-x) (-y) = dist x y := by
  rw [dist_intProd_eq_max, dist_intProd_eq_max]
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  congr 1 <;> rw [← abs_neg] <;> ring_nf

private theorem dist_intProd_self_neg (x : ℤ × ℤ) : dist x (-x) = 2 * dist x 0 := by
  rw [dist_intProd_eq_max, dist_intProd_eq_max]
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero, Int.cast_neg, Int.cast_zero,
    sub_neg_eq_add, sub_zero]
  have htwo : ∀ r : ℝ, |r + r| = 2 * |r| := fun r ↦ by
    rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [htwo, htwo, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]

/-- Remark 6 (`main.tex:422-444`): the metric coarse space `CoarseSpace.ofPseudoMetricSpace (ℤ × ℤ)`
(for the `L^∞` metric on `ℤ²`) admits no 2-selector, showing that the converse of Theorem 5 fails
in general. -/
theorem remark6_intProd_not_hasSelector_pairFamily :
    ¬ @CoarseSpace.HasSelector (ℤ × ℤ)
      (CoarseSpace.ofPseudoMetricSpace (ℤ × ℤ))
      (CoarseSpace.pairFamily (ℤ × ℤ)) := by
  let _ : CoarseSpace (ℤ × ℤ) := CoarseSpace.ofPseudoMetricSpace (ℤ × ℤ)
  rintro ⟨f, hf⟩
  let E₁ : SetRel (ℤ × ℤ) (ℤ × ℤ) := {p | dist p.1 p.2 ≤ 1}
  have hE₁ : CoarseSpace.IsControlled E₁ :=
    CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun _ hp ↦ hp⟩
  obtain ⟨R, _, hR⟩ := CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp
    ((CoarseSpace.isSelector_iff_forall_controlled.mp hf).1 hE₁)
  obtain ⟨N, hRN⟩ := exists_nat_ge R
  let M : ℕ := max N 2
  have hM2 : 2 ≤ M := le_max_right N 2
  have hMN : N ≤ M := le_max_left N 2
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hp0_ne : intSpherePath M 0 ≠ -(intSpherePath M 0) := fun heq ↦ by
    have hdist := dist_intProd_self_neg (intSpherePath M 0)
    rw [← heq, dist_self, dist_intSpherePath_zero (Nat.zero_le _)] at hdist; linarith
  let q : ℕ → ℤ × ℤ :=
    if f (mkPair hp0_ne) = intSpherePath M 0 then intSpherePath M
    else fun k ↦ -(intSpherePath M k)
  have hq_dist0 : ∀ k ≤ 4 * M, dist (q k) 0 = (M : ℝ) := fun k hk ↦ by
    dsimp only [q]; split_ifs
    · exact dist_intSpherePath_zero hk
    · dsimp only; rw [show (0 : ℤ × ℤ) = -0 from neg_zero.symm, dist_intProd_neg_neg]
      exact dist_intSpherePath_zero hk
  have hq_ne : ∀ k ≤ 4 * M, q k ≠ -(q k) := fun k hk heq ↦ by
    have hdist := dist_intProd_self_neg (q k)
    rw [← heq, dist_self, hq_dist0 k hk] at hdist; linarith
  have hq_end : q (4 * M) = -(q 0) := by
    dsimp only [q]; split_ifs
    · exact intSpherePath_end (by omega)
    · dsimp only; rw [intSpherePath_end (by omega)]
  have hq_step : ∀ k < 4 * M, dist (q k) (q (k + 1)) ≤ 1 := fun k hk ↦ by
    dsimp only [q]; split_ifs
    · exact dist_intSpherePath_succ hk
    · dsimp only; rw [dist_intProd_neg_neg]; exact dist_intSpherePath_succ hk
  have hq0_sel : f (mkPair (hq_ne 0 (Nat.zero_le _))) = q 0 := by
    by_cases hsel : f (mkPair hp0_ne) = intSpherePath M 0
    · have hpair : mkPair (hq_ne 0 (Nat.zero_le _)) = mkPair hp0_ne := by
        apply Subtype.ext; apply Hyperballean.coe_injective
        simp only [coe_mkPair, q, hsel, ↓reduceIte]
      rw [hpair, hsel]; simp only [q, hsel, ↓reduceIte]
    · have hneg := (IsSelector.mkPair_mem hf hp0_ne).resolve_left hsel
      have hpair : mkPair (hq_ne 0 (Nat.zero_le _)) = mkPair hp0_ne := by
        apply Subtype.ext; apply Hyperballean.coe_injective
        simp only [coe_mkPair, q, hsel, ↓reduceIte, neg_neg]; exact pair_comm _ _
      rw [hpair, hneg]; simp only [q, hsel, ↓reduceIte]
  let P : ℕ → Prop := fun k ↦ ∃ h : q k ≠ -(q k), f (mkPair h) = q k
  have hPend : ¬ P (4 * M) := by
    rintro ⟨h4M, hf4M⟩
    have hpair : mkPair h4M = mkPair (hq_ne 0 (Nat.zero_le _)) := by
      apply Subtype.ext; apply Hyperballean.coe_injective
      simp only [coe_mkPair, hq_end, neg_neg]; exact pair_comm _ _
    rw [hpair, hq0_sel, hq_end] at hf4M
    exact hq_ne 0 (Nat.zero_le _) hf4M
  obtain ⟨k, hk, ⟨hk_ne, hfk⟩, hPk1⟩ :=
    exists_switch_of_path (⟨hq_ne 0 (Nat.zero_le _), hq0_sel⟩ : P 0) hPend
  have hk1_ne : q (k + 1) ≠ -(q (k + 1)) := hq_ne (k + 1) (by omega)
  have hfk1 : f (mkPair hk1_ne) = -(q (k + 1)) :=
    (IsSelector.mkPair_mem hf hk1_ne).resolve_left fun h ↦ hPk1 ⟨hk1_ne, h⟩
  have hstep : dist (q k) (q (k + 1)) ≤ 1 := hq_step k hk
  have hexp : ((mkPair hk_ne).1, (mkPair hk1_ne).1) ∈ expRel E₁ := by
    rw [mem_expRel_iff]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rcases mem_insert_iff.mp hx with rfl | hmem
      · exact ⟨q (k + 1), mem_insert _ _, by simpa [E₁, dist_comm] using hstep⟩
      · rw [mem_singleton_iff.mp hmem]
        exact ⟨-(q (k + 1)), mem_insert_of_mem _ rfl, by
          simpa [E₁, dist_comm, dist_intProd_neg_neg] using hstep⟩
    · rcases mem_insert_iff.mp hy with rfl | hmem
      · exact ⟨q k, mem_insert _ _, hstep⟩
      · rw [mem_singleton_iff.mp hmem]
        exact ⟨-(q k), mem_insert_of_mem _ rfl, by
          simpa [E₁, dist_intProd_neg_neg] using hstep⟩
  have hdist_f : dist (q k) (-(q (k + 1))) ≤ R := by
    rw [← hfk, ← hfk1]; exact hR _ ⟨(mkPair hk_ne, mkPair hk1_ne), hexp, rfl⟩
  have htri := dist_triangle (q k) (-(q (k + 1))) (-(q k))
  rw [dist_intProd_self_neg, hq_dist0 k (by omega), dist_intProd_neg_neg,
    dist_comm (q (k + 1)) (q k)] at htri
  have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMN
  have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  linarith

end Remark6

/-! ### 3. Section 3, Comment 1: Uniform 2-selectors and inscribed regular polygons -/

section UniformSelectors

/-- The family `[X]^2` of two-element closed subsets of a topological space `X`, viewed inside
`TopologicalSpace.Closeds X` (`main.tex:457-464`). -/
def uniformPairFamily (X : Type*) [TopologicalSpace X] : Set (TopologicalSpace.Closeds X) :=
  {F | (F : Set X).encard = 2}

/-- Definitional unfolding of `uniformPairFamily`. -/
theorem uniformPairFamily_def (X : Type*) [TopologicalSpace X] :
    uniformPairFamily X = {F : TopologicalSpace.Closeds X | (F : Set X).encard = 2} := by
  rfl

@[simp]
theorem mem_uniformPairFamily_iff {X : Type*} [TopologicalSpace X]
    {F : TopologicalSpace.Closeds X} :
    F ∈ uniformPairFamily X ↔ (F : Set X).encard = 2 :=
  Iff.rfl

/-- A map `f : ℱ → X` on a family `ℱ ⊆ TopologicalSpace.Closeds X` (equipped with the subspace
uniformity of the Hausdorff–Bourbaki uniformity) is a **uniform `ℱ`-selector** if `f` is uniformly
continuous and `f A ∈ A` for every `A : ℱ` (`main.tex:457-464`). -/
def IsUniformSelector {X : Type*} [UniformSpace X]
    (ℱ : Set (TopologicalSpace.Closeds X)) (f : ℱ → X) : Prop :=
  UniformContinuous f ∧ ∀ A : ℱ, f A ∈ (A.1 : Set X)

/-- Definitional unfolding of `IsUniformSelector`. -/
theorem isUniformSelector_def {X : Type*} [UniformSpace X]
    (ℱ : Set (TopologicalSpace.Closeds X)) (f : ℱ → X) :
    IsUniformSelector ℱ f ↔ UniformContinuous f ∧ ∀ A : ℱ, f A ∈ (A.1 : Set X) :=
  Iff.rfl

theorem isUniformSelector_iff {X : Type*} [UniformSpace X]
    {ℱ : Set (TopologicalSpace.Closeds X)} {f : ℱ → X} :
    IsUniformSelector ℱ f ↔ UniformContinuous f ∧ ∀ A : ℱ, f A ∈ (A.1 : Set X) :=
  Iff.rfl

/-- Existence of a uniform `ℱ`-selector (`main.tex:457-464`). -/
def HasUniformSelector {X : Type*} [UniformSpace X]
    (ℱ : Set (TopologicalSpace.Closeds X)) : Prop :=
  ∃ f : ℱ → X, IsUniformSelector ℱ f

/-- Definitional unfolding of `HasUniformSelector`. -/
theorem hasUniformSelector_def {X : Type*} [UniformSpace X]
    (ℱ : Set (TopologicalSpace.Closeds X)) :
    HasUniformSelector ℱ ↔ ∃ f : ℱ → X, IsUniformSelector ℱ f :=
  Iff.rfl

theorem hasUniformSelector_iff {X : Type*} [UniformSpace X]
    {ℱ : Set (TopologicalSpace.Closeds X)} :
    HasUniformSelector ℱ ↔ ∃ f : ℱ → X, IsUniformSelector ℱ f :=
  Iff.rfl

private def mkClosedPair {X : Type*} [TopologicalSpace X] [T1Space X]
    {x y : X} (hne : x ≠ y) : uniformPairFamily X :=
  ⟨⟨{x, y}, (Set.toFinite ({x, y} : Set X)).isClosed⟩,
    Set.encard_eq_two.mpr ⟨x, y, hne, rfl⟩⟩

private theorem coe_mkClosedPair {X : Type*} [TopologicalSpace X] [T1Space X]
    {x y : X} (hne : x ≠ y) :
    ((mkClosedPair hne).1 : Set X) = {x, y} :=
  rfl

end UniformSelectors

section InscribedPolygonCounterexample

/-- Center `(4n, 0)` of the `n`-th unit circle `C_n` in the Euclidean plane `ℝ²`
(`main.tex:472`). Distinct unit circles are separated by distance at least `2`. -/
def inscribedPolygonCenter (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![4 * (n : ℝ), 0]

/-- Definitional unfolding of `inscribedPolygonCenter`. -/
theorem inscribedPolygonCenter_def (n : ℕ) :
    inscribedPolygonCenter n = WithLp.toLp 2 ![4 * (n : ℝ), 0] := by
  rfl

@[simp]
theorem inscribedPolygonCenter_zero (n : ℕ) :
    inscribedPolygonCenter n 0 = 4 * (n : ℝ) := by
  rfl

@[simp]
theorem inscribedPolygonCenter_one (n : ℕ) :
    inscribedPolygonCenter n 1 = 0 := by
  rfl

/-- The `k`-th vertex of the regular `(n + 3)`-gon inscribed in the unit circle `C_n` centered at
`inscribedPolygonCenter n` (`main.tex:472`). -/
noncomputable def inscribedPolygonVertex (n k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![4 * (n : ℝ) + Real.cos (2 * Real.pi * (k : ℝ) / ((n : ℝ) + 3)),
      Real.sin (2 * Real.pi * (k : ℝ) / ((n : ℝ) + 3))]

/-- Definitional unfolding of `inscribedPolygonVertex`. -/
theorem inscribedPolygonVertex_def (n k : ℕ) :
    inscribedPolygonVertex n k =
      WithLp.toLp 2
        ![4 * (n : ℝ) + Real.cos (2 * Real.pi * (k : ℝ) / ((n : ℝ) + 3)),
          Real.sin (2 * Real.pi * (k : ℝ) / ((n : ℝ) + 3))] := by
  rfl

@[simp]
theorem inscribedPolygonVertex_zero (n k : ℕ) :
    inscribedPolygonVertex n k 0 =
      4 * (n : ℝ) + Real.cos (2 * Real.pi * (k : ℝ) / ((n : ℝ) + 3)) := by
  rfl

@[simp]
theorem inscribedPolygonVertex_one (n k : ℕ) :
    inscribedPolygonVertex n k 1 =
      Real.sin (2 * Real.pi * (k : ℝ) / ((n : ℝ) + 3)) := by
  rfl

/-- The vertex set `X ⊆ ℝ²` of the family of regular `(n + 3)`-gons inscribed in the pairwise
disjoint unit circles `C_n` (`main.tex:472`). -/
noncomputable def InscribedPolygons : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ n : ℕ, Set.range fun k : Fin (n + 3) ↦ inscribedPolygonVertex n k

/-- Definitional unfolding of `InscribedPolygons`. -/
theorem inscribedPolygons_def :
    InscribedPolygons =
      ⋃ n : ℕ, Set.range fun k : Fin (n + 3) ↦ inscribedPolygonVertex n k := by
  rfl

private theorem inscribedPolygonVertex_mod (n k : ℕ) :
    inscribedPolygonVertex n k = inscribedPolygonVertex n (k % (n + 3)) := by
  have hdiv : (k : ℝ) =
      ((k % (n + 3) : ℕ) : ℝ) + ((k / (n + 3) : ℕ) : ℝ) * ((n : ℝ) + 3) := by
    have hnat : k = k % (n + 3) + (k / (n + 3)) * (n + 3) := by
      have := Nat.div_add_mod k (n + 3); linarith
    exact_mod_cast hnat
  have hpos : (n : ℝ) + 3 ≠ 0 := by positivity
  have hang : 2 * Real.pi * (k : ℝ) / ((n : ℝ) + 3) =
      2 * Real.pi * ((k % (n + 3) : ℕ) : ℝ) / ((n : ℝ) + 3) +
        ((k / (n + 3) : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv]; field_simp [hpos]
  ext i
  fin_cases i
  · change inscribedPolygonVertex n k 0 = inscribedPolygonVertex n (k % (n + 3)) 0
    rw [inscribedPolygonVertex_zero, inscribedPolygonVertex_zero, hang,
      Real.cos_periodic.nat_mul (k / (n + 3))]
  · change inscribedPolygonVertex n k 1 = inscribedPolygonVertex n (k % (n + 3)) 1
    rw [inscribedPolygonVertex_one, inscribedPolygonVertex_one, hang,
      Real.sin_periodic.nat_mul (k / (n + 3))]

private theorem inscribedPolygonVertex_mem_inscribedPolygons (n k : ℕ) :
    inscribedPolygonVertex n k ∈ InscribedPolygons := by
  rw [inscribedPolygons_def, mem_iUnion]
  exact ⟨n, ⟨k % (n + 3), Nat.mod_lt k (Nat.succ_pos _)⟩,
    (inscribedPolygonVertex_mod n k).symm⟩

private theorem dist_inscribedPolygonVertex_center (n k : ℕ) :
    dist (inscribedPolygonVertex n k) (inscribedPolygonCenter n) = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [inscribedPolygonVertex_zero, inscribedPolygonVertex_one,
    inscribedPolygonCenter_zero, inscribedPolygonCenter_one, Real.dist_eq,
    add_sub_cancel_left, sub_zero, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

private theorem dist_inscribedPolygonVertex_ge_two_of_ne {n₁ n₂ k₁ k₂ : ℕ} (hne : n₁ ≠ n₂) :
    2 ≤ dist (inscribedPolygonVertex n₁ k₁) (inscribedPolygonVertex n₂ k₂) := by
  have hc : 4 ≤ dist (inscribedPolygonCenter n₁) (inscribedPolygonCenter n₂) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [inscribedPolygonCenter_zero, inscribedPolygonCenter_one, Real.dist_eq,
      sub_self, abs_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (abs_nonneg _)]
    have h1 : (1 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    rw [show |4 * (n₁ : ℝ) - 4 * (n₂ : ℝ)| = 4 * |(n₁ : ℝ) - (n₂ : ℝ)| by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]]
    linarith
  have h1 := dist_inscribedPolygonVertex_center n₁ k₁
  have h2 := dist_inscribedPolygonVertex_center n₂ k₂
  have htri₁ := dist_triangle (inscribedPolygonCenter n₁) (inscribedPolygonVertex n₁ k₁)
    (inscribedPolygonCenter n₂)
  have htri₂ := dist_triangle (inscribedPolygonVertex n₁ k₁) (inscribedPolygonVertex n₂ k₂)
    (inscribedPolygonCenter n₂)
  rw [dist_comm (inscribedPolygonCenter n₁) (inscribedPolygonVertex n₁ k₁)] at htri₁
  linarith

/-- The vertex set `InscribedPolygons` is countable (`main.tex:469, 472`). -/
theorem countable_inscribedPolygons : InscribedPolygons.Countable := by
  rw [inscribedPolygons_def]
  exact Set.countable_iUnion fun n ↦ (Set.finite_range _).countable

/-- The subspace `InscribedPolygons` of `ℝ²` has the discrete topology (`main.tex:469, 472`). -/
theorem discreteTopology_inscribedPolygons : DiscreteTopology InscribedPolygons := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro ⟨x, hx⟩
  rw [inscribedPolygons_def, mem_iUnion] at hx
  obtain ⟨n, k, rfl⟩ := hx
  let M : Set (EuclideanSpace ℝ (Fin 2)) :=
    Set.range fun j : Fin (n + 3) ↦ inscribedPolygonVertex n j
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (inscribedPolygonVertex n k) 2 \ (M \ {inscribedPolygonVertex n k})
  rw [isOpen_induced_iff]
  refine ⟨U, Metric.isOpen_ball.sdiff ((Set.finite_range _).subset sdiff_subset).isClosed, ?_⟩
  ext ⟨y, hy⟩
  simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
  refine ⟨fun hyU ↦ ?_, ?_⟩
  · have hy_ball : dist y (inscribedPolygonVertex n k) < 2 := Metric.mem_ball.mp hyU.1
    rw [inscribedPolygons_def, mem_iUnion] at hy
    obtain ⟨n', j', rfl⟩ := hy
    have hn : n' = n := by
      by_contra hne
      linarith [dist_inscribedPolygonVertex_ge_two_of_ne (k₁ := j') (k₂ := k) hne]
    subst hn
    by_contra hne
    exact hyU.2 ⟨⟨j', rfl⟩, hne⟩
  · rintro rfl
    exact ⟨Metric.mem_ball_self (by norm_num), fun h ↦ h.2 rfl⟩

private theorem dist_inscribedPolygonVertex_succ_le (n k : ℕ) :
    dist (inscribedPolygonVertex n k) (inscribedPolygonVertex n (k + 1)) ≤
      4 * Real.pi / ((n : ℝ) + 3) := by
  let θ₁ : ℝ := 2 * Real.pi * (k : ℝ) / ((n : ℝ) + 3)
  let θ₂ : ℝ := 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / ((n : ℝ) + 3)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [inscribedPolygonVertex_zero, inscribedPolygonVertex_one, Real.dist_eq,
    add_sub_add_left_eq_sub, sq_abs]
  change √((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) ≤ _
  have hsqrt : √((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) ≤
      |Real.cos θ₁ - Real.cos θ₂| + |Real.sin θ₁ - Real.sin θ₂| := by
    rw [← Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_abs (Real.cos θ₁ - Real.cos θ₂), sq_abs (Real.sin θ₁ - Real.sin θ₂),
      abs_nonneg (Real.cos θ₁ - Real.cos θ₂), abs_nonneg (Real.sin θ₁ - Real.sin θ₂)]
  have hcos := Real.abs_cos_sub_cos_le θ₁ θ₂
  have hsin := Real.abs_sin_sub_sin_le θ₁ θ₂
  have hdiff : θ₁ - θ₂ = -(2 * Real.pi / ((n : ℝ) + 3)) := by
    simp only [θ₁, θ₂, Nat.cast_add, Nat.cast_one]; ring
  have habs : |θ₁ - θ₂| = 2 * Real.pi / ((n : ℝ) + 3) := by
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  have h4 : 2 * (2 * Real.pi / ((n : ℝ) + 3)) = 4 * Real.pi / ((n : ℝ) + 3) := by ring
  linarith

private theorem dist_inscribedPolygonVertex_antipode {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    dist (inscribedPolygonVertex (2 * m - 3) k)
      (inscribedPolygonVertex (2 * m - 3) (k + m)) = 2 := by
  have hcast : ((2 * m - 3 : ℕ) : ℝ) + 3 = 2 * (m : ℝ) := by
    have : 2 * m - 3 + 3 = 2 * m := by omega
    have hR : ((2 * m - 3 + 3 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hR; exact hR
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / (((2 * m - 3 : ℕ) : ℝ) + 3)
  have hang : 2 * Real.pi * ((k + m : ℕ) : ℝ) / (((2 * m - 3 : ℕ) : ℝ) + 3) = θ + Real.pi := by
    simp only [θ, hcast, Nat.cast_add]; field_simp [hm_ne]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [inscribedPolygonVertex_zero, inscribedPolygonVertex_one, Real.dist_eq,
    add_sub_add_left_eq_sub, hang, Real.cos_add_pi, Real.sin_add_pi, sub_neg_eq_add, sq_abs]
  have hsum : (Real.cos θ + Real.cos θ) ^ 2 + (Real.sin θ + Real.sin θ) ^ 2 = 2 ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [hsum, Real.sqrt_sq (by norm_num)]

private theorem inscribedPolygonVertex_add_period {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    inscribedPolygonVertex (2 * m - 3) (k + 2 * m) = inscribedPolygonVertex (2 * m - 3) k := by
  have hper : 2 * m - 3 + 3 = 2 * m := by omega
  rw [inscribedPolygonVertex_mod, inscribedPolygonVertex_mod (2 * m - 3) k, hper, Nat.add_mod_right]

/-- Section 3, Comment 1 (`main.tex:457-473`): the countable discrete Euclidean metric space
`InscribedPolygons` does not admit a uniform 2-selector on its two-element closed subsets equipped
with the Hausdorff–Bourbaki uniformity. -/
theorem comment1_inscribedPolygons_not_hasUniformPairSelector :
    ¬ HasUniformSelector (uniformPairFamily InscribedPolygons) := by
  rintro ⟨f, hf_unif, hf_mem⟩
  have hbasis : (𝓤 (uniformPairFamily InscribedPolygons)).HasBasis (fun δ : ℝ ↦ 0 < δ)
      (fun δ ↦
        Prod.map (fun A : uniformPairFamily InscribedPolygons ↦ (A.1 : Set InscribedPolygons))
          (fun A : uniformPairFamily InscribedPolygons ↦ (A.1 : Set InscribedPolygons)) ⁻¹'
          hausdorffEntourage {p : InscribedPolygons × InscribedPolygons | dist p.1 p.2 < δ}) := by
    rw [uniformity_subtype]
    exact Metric.uniformity_basis_dist.uniformity_closeds.comap (Prod.map Subtype.val Subtype.val)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hbasis.mem_iff.mp (hf_unif (Metric.dist_mem_uniformity zero_lt_one))
  let η : ℝ := min δ 1
  have hη_pos : 0 < η := lt_min hδ_pos zero_lt_one
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * Real.pi / η)
  let m : ℕ := max m₀ 2
  have hm2 : 2 ≤ m := le_max_right m₀ 2
  have hstep_lt_η : 2 * Real.pi / (m : ℝ) < η := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm_gt : 2 * Real.pi / η < (m : ℝ) :=
      lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_left m₀ 2)
    rw [div_lt_iff₀ hm_pos]; rw [div_lt_iff₀ hη_pos] at hm_gt; linarith
  let v : ℕ → InscribedPolygons := fun k ↦
    ⟨inscribedPolygonVertex (2 * m - 3) k, inscribedPolygonVertex_mem_inscribedPolygons _ k⟩
  have hv_per : ∀ k, v (k + 2 * m) = v k := fun k ↦
    Subtype.ext (inscribedPolygonVertex_add_period hm2 k)
  have hv_anti : ∀ k, dist (v k) (v (k + m)) = 2 := fun k ↦
    dist_inscribedPolygonVertex_antipode hm2 k
  have hv_ne : ∀ k, v k ≠ v (k + m) := fun k heq ↦ by
    have h := hv_anti k; rw [heq, dist_self] at h; norm_num at h
  have hv_step : ∀ k, dist (v k) (v (k + 1)) < η := fun k ↦ by
    have hcast : ((2 * m - 3 : ℕ) : ℝ) + 3 = 2 * (m : ℝ) := by
      have : 2 * m - 3 + 3 = 2 * m := by omega
      have hR : ((2 * m - 3 + 3 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; exact hR
    have hdiv : 4 * Real.pi / (((2 * m - 3 : ℕ) : ℝ) + 3) = 2 * Real.pi / (m : ℝ) := by
      rw [hcast]; ring
    exact lt_of_le_of_lt (hdiv ▸ dist_inscribedPolygonVertex_succ_le (2 * m - 3) k) hstep_lt_η
  let offset : ℕ := if f (mkClosedPair (hv_ne 0)) = v 0 then 0 else m
  let u : ℕ → InscribedPolygons := fun k ↦ v (offset + k)
  have hu_ne : ∀ k, u k ≠ u (k + m) := fun k ↦ by
    simpa only [u, Nat.add_assoc] using hv_ne (offset + k)
  have hu_anti : ∀ k, dist (u k) (u (k + m)) = 2 := fun k ↦ by
    simpa only [u, Nat.add_assoc] using hv_anti (offset + k)
  have hu_step : ∀ k, dist (u k) (u (k + 1)) < η := fun k ↦ by
    simpa only [u, Nat.add_assoc] using hv_step (offset + k)
  have hu_2m : u (2 * m) = u 0 := by dsimp only [u]; rw [Nat.add_zero]; exact hv_per offset
  have hu0_sel : f (mkClosedPair (hu_ne 0)) = u 0 := by
    have hmem0 : f (mkClosedPair (hv_ne 0)) = v 0 ∨ f (mkClosedPair (hv_ne 0)) = v m := by
      simpa [coe_mkClosedPair] using hf_mem (mkClosedPair (hv_ne 0))
    by_cases h0 : f (mkClosedPair (hv_ne 0)) = v 0
    · have hoff : offset = 0 := ite_eq_left_iff.mpr fun h ↦ (h h0).elim
      have hpair : mkClosedPair (hu_ne 0) = mkClosedPair (hv_ne 0) := by
        apply Subtype.ext; apply SetLike.coe_injective
        simp only [coe_mkClosedPair, u, hoff, Nat.zero_add]
      rw [hpair, h0]; simp only [u, hoff, Nat.add_zero]
    · have hoff : offset = m := ite_eq_right_iff.mpr fun h ↦ (h0 h).elim
      have hpair : mkClosedPair (hu_ne 0) = mkClosedPair (hv_ne 0) := by
        apply Subtype.ext; apply SetLike.coe_injective
        simp only [coe_mkClosedPair, u, hoff, Nat.add_zero, Nat.zero_add]
        rw [show v (m + m) = v 0 by rw [show m + m = 0 + 2 * m by omega, hv_per 0], pair_comm]
      rw [hpair, hmem0.resolve_left h0]; simp only [u, hoff, Nat.add_zero]
  let P : ℕ → Prop := fun k ↦ f (mkClosedPair (hu_ne k)) = u k
  have hPm : ¬ P m := fun hfm ↦ by
    dsimp only [P] at hfm
    have hpair : mkClosedPair (hu_ne m) = mkClosedPair (hu_ne 0) := by
      apply Subtype.ext; apply SetLike.coe_injective
      simp only [coe_mkClosedPair, Nat.zero_add]
      rw [show m + m = 2 * m by omega, hu_2m, pair_comm]
    rw [hpair, hu0_sel] at hfm
    exact hu_ne 0 (by simpa [Nat.zero_add] using hfm)
  obtain ⟨k, _, hPk, hPk1⟩ := exists_switch_of_path (hu0_sel : P 0) hPm
  have hfk1 : f (mkClosedPair (hu_ne (k + 1))) = u (k + 1 + m) :=
    (by simpa [coe_mkClosedPair] using hf_mem (mkClosedPair (hu_ne (k + 1))) :
      f (mkClosedPair (hu_ne (k + 1))) = u (k + 1) ∨
        f (mkClosedPair (hu_ne (k + 1))) = u (k + 1 + m)).resolve_left hPk1
  have hhaus :
      (mkClosedPair (hu_ne k), mkClosedPair (hu_ne (k + 1))) ∈
        Prod.map (fun A : uniformPairFamily InscribedPolygons ↦ (A.1 : Set InscribedPolygons))
          (fun A : uniformPairFamily InscribedPolygons ↦ (A.1 : Set InscribedPolygons)) ⁻¹'
          hausdorffEntourage {p : InscribedPolygons × InscribedPolygons | dist p.1 p.2 < δ} := by
    have h1 : ({u k}, {u (k + 1)}) ∈
        hausdorffEntourage {p : InscribedPolygons × InscribedPolygons | dist p.1 p.2 < δ} :=
      (singleton_mem_hausdorffEntourage _ _ _).mpr (lt_of_lt_of_le (hu_step k) (min_le_left δ 1))
    have h2 : ({u (k + m)}, {u (k + 1 + m)}) ∈
        hausdorffEntourage {p : InscribedPolygons × InscribedPolygons | dist p.1 p.2 < δ} :=
      (singleton_mem_hausdorffEntourage _ _ _).mpr (by
        rw [show k + 1 + m = (k + m) + 1 by omega]
        exact lt_of_lt_of_le (hu_step (k + m)) (min_le_left δ 1))
    rw [mem_preimage, Prod.map_apply, coe_mkClosedPair, coe_mkClosedPair,
      Set.insert_eq (u k), Set.insert_eq (u (k + 1))]
    exact union_mem_hausdorffEntourage _ h1 h2
  have hdist_f : dist (u k) (u (k + 1 + m)) < 1 := by
    have h := hδ_sub hhaus
    dsimp only [P] at hPk
    rw [mem_preimage, mem_ofPred_eq] at h
    dsimp only at h
    rw [hPk, hfk1] at h
    exact h
  have hstep_m : dist (u (k + 1 + m)) (u (k + m)) < 1 := by
    rw [dist_comm, show k + 1 + m = (k + m) + 1 by omega]
    exact lt_of_lt_of_le (hu_step (k + m)) (min_le_right δ 1)
  have htri := dist_triangle (u k) (u (k + 1 + m)) (u (k + m))
  rw [hu_anti k] at htri
  linarith

end InscribedPolygonCounterexample

end Papers.arxiv_2101_07199
