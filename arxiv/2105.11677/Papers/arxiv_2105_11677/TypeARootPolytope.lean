module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Yumi Yamada, "The
   distribution of roots of Ehrhart polynomials for the dual of root polytopes of type C",
   arXiv:2105.11677, https://arxiv.org/abs/2105.11677, DOI:
   https://doi.org/10.1007/s00373-023-02679-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.Reflexive
public import PaperLib.Combinatorics.LatticePolytope.IntegralEquiv

/-!
# Type A Root Polytope, Its Dual, Reflexivity, and Ehrhart Polynomial

This module formalizes the root polytope $A_d$ of type A, its polar dual $A_d^*$, the reflexivity
of both $A_d$ ($d \ge 1$) and $A_d^*$ ($d \ge 0$), and the Ehrhart polynomial and boundary
lattice-point identities for $A_d^*$ used in Akihiro Higashitani and Yumi Yamada, *The distribution
of roots of Ehrhart polynomials for the dual of root polytopes of type C* (`arXiv:2105.11677v3`),
all in `namespace Papers.arxiv_2105_11677`.

## Main declarations

- `typeARootVec`, `typeARootVec_def`, `typeARootVec_apply`, `typeARootVec_eq_sum_single`,
  `inner_intToEuclidean_typeARootVec`: contiguous interval root vectors
  $e_i + \cdots + e_j$ in $\mathbb{Z}^d$ and their inner-product pairing.
- `typeARootIntSet`, `typeARootIntSet_def`, `mem_typeARootIntSet_iff`, `typeARootPolytope`,
  `typeARootPolytope_def`, `isLatticePolytope_typeARootPolytope`, `neg_typeARootPolytope`,
  `crossPolytope_subset_typeARootPolytope`, `zero_mem_interior_typeARootPolytope`,
  `affineDim_typeARootPolytope`: the type A root system and polytope $A_d$.
- `typeADualRootPolytope`, `typeADualRootPolytope_def`, `mem_typeADualRootPolytope_iff`,
  `intToEuclidean_mem_smul_typeADualRootPolytope_iff`, `interior_typeADualRootPolytope`,
  `mem_smul_frontier_typeADualRootPolytope_iff`,
  `mem_frontierLatticeSet_typeADualRootPolytope_iff`: the dual polytope $A_d^*$ and its dilated
  lattice-point and boundary characterizations.
- `isLatticePolytope_typeADualRootPolytope`, `isReflexivePolytope_typeARootPolytope`,
  `isReflexivePolytope_typeADualRootPolytope`, `affineDim_typeADualRootPolytope`: lattice-polytope
  property of $A_d^*$ (via unimodular vertex realization from $\{0, 1\}^{d+1}$) and reflexivity of
  $A_d$ ($d \ge 1$) and $A_d^*$ ($d \ge 0$).
- `ehrCount_typeADualRootPolytope`, `ehrCount_typeADualRootPolytope_eq_sum`,
  `isEhrhartPoly_typeADualRootPolytope`, `isEhrhartPoly_typeADualRootPolytope_iff`,
  `ehrhartPoly_typeADualRootPolytope`, `frontierEhrCount_typeADualRootPolytope`,
  `frontierEhrCount_add_two_mul_ehrCount_typeADualRootPolytope`: Ehrhart polynomial
  $(X + 1)^{d + 1} - X^{d + 1} = \sum_{i = 0}^d \binom{d + 1}{i} X^i$ and boundary lattice-point
  identities for $A_d^*$.

## Source correspondence

`main.tex`:
- Section 1 (`lines 111–124`): definition of $A_d$, reflexivity of $A_d$, and Ehrhart polynomial of
  $A_d^*$.
- Section 2.1 (`lines 182–200`): reformulation $|k A_d^* \cap \mathbb{Z}^d| = (k + 1)^{d + 1} -
  k^{d + 1}$, reflexivity of $A_d^*$, and the boundary identity
  $|k \partial A_{d - 1}^* \cap \mathbb{Z}^{d - 1}| + 2 |(k - 1) A_{d - 1}^* \cap
  \mathbb{Z}^{d - 1}| = (k + 1)^d - (k - 1)^d$.
- Section 2.3 (`lines 265–275`): half-space description of $A_d^*$ and boundary characterization of
  $k \partial A_{d - 1}^*$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_11677

open LatticePolytope
open PaperLib.LatticePolytope
open scoped Pointwise Polynomial

/-! ### Private prefix-sum and telescoping helpers -/

private def prefixSum {G : Type*} [AddCommMonoid G] {d : ℕ} (z : Fin d → G)
    (a : Fin (d + 1)) : G :=
  ∑ l : Fin d, if l.val < a.val then z l else 0

private lemma prefixSum_zero {G : Type*} [AddCommMonoid G] {d : ℕ} (z : Fin d → G) :
    prefixSum z 0 = 0 := by
  simp [prefixSum]

private lemma prefixSum_succ {G : Type*} [AddCommMonoid G] {d : ℕ} (z : Fin d → G) (r : Fin d) :
    prefixSum z r.succ = prefixSum z r.castSucc + z r := by
  have hsplit : ∀ l : Fin d,
      (if l.val < r.succ.val then z l else 0) =
        (if l.val < r.castSucc.val then z l else 0) + (if l = r then z l else 0) := by
    intro l
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hl : l = r
    · subst hl; simp
    · have hne : l.val ≠ r.val := fun h ↦ hl (Fin.ext h)
      have hlt : l.val < r.val + 1 ↔ l.val < r.val := by omega
      simp [hl, hlt]
  simp_rw [prefixSum, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

private lemma prefixSum_sub_eq_sum_Icc {G : Type*} [AddCommGroup G] {d : ℕ} (z : Fin d → G)
    {i j : Fin d} (hij : i ≤ j) :
    prefixSum z j.succ - prefixSum z i.castSucc = ∑ l ∈ Finset.Icc i j, z l := by
  have hterm : ∀ l : Fin d,
      (if l.val < j.succ.val then z l else 0) - (if l.val < i.castSucc.val then z l else 0) =
        if i ≤ l ∧ l ≤ j then z l else 0 := by
    intro l
    by_cases hli : i ≤ l <;> by_cases hlj : l ≤ j
    · have h1 : l.val < j.val + 1 := Nat.lt_succ_of_le hlj
      have h2 : ¬ l.val < i.val := Nat.not_lt.mpr hli
      simp [h1, h2, hli, hlj]
    · have h1 : ¬ l.val < j.val + 1 := Nat.not_lt.mpr (Nat.succ_le_of_lt (lt_of_not_ge hlj))
      have h2 : ¬ l.val < i.val := Nat.not_lt.mpr hli
      simp [h1, h2, hlj]
    · have h1 : l.val < j.val + 1 := Nat.lt_succ_of_le hlj
      have h2 : l.val < i.val := lt_of_not_ge hli
      simp [h1, h2, hli]
    · exfalso
      exact hli (le_trans hij (le_of_lt (lt_of_not_ge hlj)))
  rw [prefixSum, prefixSum, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  congr 1
  ext l
  simp [Finset.mem_Icc]

private lemma prefixSum_diff {G : Type*} [AddCommGroup G] {d : ℕ} (f : Fin (d + 1) → G)
    (a : Fin (d + 1)) :
    prefixSum (fun r : Fin d ↦ f r.succ - f r.castSucc) a = f a - f 0 := by
  induction a using Fin.induction with
  | zero => rw [prefixSum_zero, sub_self]
  | succ r ih => rw [prefixSum_succ, ih]; abel

private lemma sum_Icc_sub {G : Type*} [AddCommGroup G] {d : ℕ} (f : Fin (d + 1) → G)
    {i j : Fin d} (hij : i ≤ j) :
    ∑ l ∈ Finset.Icc i j, (f l.succ - f l.castSucc) = f j.succ - f i.castSucc := by
  rw [← prefixSum_sub_eq_sum_Icc (fun r : Fin d ↦ f r.succ - f r.castSucc) hij,
    prefixSum_diff, prefixSum_diff]
  abel

private lemma prefixSum_sub_of_lt {G : Type*} [AddCommGroup G] {d : ℕ} (z : Fin d → G)
    {a b : Fin (d + 1)} (hab : a < b) :
    ∃ i j : Fin d, i ≤ j ∧ i.castSucc = a ∧ j.succ = b ∧
      prefixSum z b - prefixSum z a = ∑ l ∈ Finset.Icc i j, z l := by
  have hlt : a.val < b.val := hab
  have hb : b.val ≤ d := Nat.le_of_lt_succ b.isLt
  let i : Fin d := ⟨a.val, by omega⟩
  let j : Fin d := ⟨b.val - 1, by omega⟩
  have hij : i ≤ j := by simp [i, j, Fin.le_def]; omega
  have hi : i.castSucc = a := Fin.ext rfl
  have hj : j.succ = b := Fin.ext (by simp [j]; omega)
  refine ⟨i, j, hij, hi, hj, ?_⟩
  rw [← hi, ← hj]
  exact prefixSum_sub_eq_sum_Icc z hij

private lemma piLp_finset_sum_apply {α : Type*} {d : ℕ} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on <;> simp_all

/-! ### Contiguous interval root vectors and the type A root polytope -/

section TypeARootPolytope

/-- The contiguous interval root vector $e_i + \cdots + e_j \in \mathbb{Z}^d$ whose $l$-th
coordinate is $1$ for $i \le l \le j$ and $0$ otherwise. -/
def typeARootVec {d : ℕ} (i j : Fin d) : Fin d → ℤ :=
  fun l ↦ if i ≤ l ∧ l ≤ j then 1 else 0

/-- Definitional unfolding of `typeARootVec`. -/
theorem typeARootVec_def {d : ℕ} (i j : Fin d) :
    typeARootVec i j = fun l ↦ if i ≤ l ∧ l ≤ j then 1 else 0 := rfl

/-- Coordinate evaluation of `typeARootVec`. -/
@[simp, grind =] theorem typeARootVec_apply {d : ℕ} (i j l : Fin d) :
    typeARootVec i j l = if i ≤ l ∧ l ≤ j then 1 else 0 := rfl

/-- Decomposition of `typeARootVec i j` as the sum of standard basis vectors
over the closed interval `[i, j]`. -/
theorem typeARootVec_eq_sum_single {d : ℕ} (i j : Fin d) :
    typeARootVec i j = ∑ l ∈ Finset.Icc i j, Pi.single l (1 : ℤ) := by
  ext m
  rw [typeARootVec_apply, Finset.sum_apply]
  have hterm : ∀ l : Fin d, (Pi.single l (1 : ℤ) : Fin d → ℤ) m = if l = m then 1 else 0 :=
    fun l ↦ by simp [Pi.single_apply, eq_comm]
  simp_rw [hterm]
  simp [Finset.sum_ite_eq', Finset.mem_Icc]

/-- Inner product of an embedded contiguous interval root vector with any point
$\alpha \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$. -/
theorem inner_intToEuclidean_typeARootVec {d : ℕ} (i j : Fin d)
    (α : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (AlgebraicGeometry.intToEuclidean d (typeARootVec i j)) α =
      ∑ l ∈ Finset.Icc i j, α l := by
  rw [PiLp.inner_apply]
  have hterm : ∀ l : Fin d,
      inner ℝ ((AlgebraicGeometry.intToEuclidean d (typeARootVec i j)) l) (α l) =
        if i ≤ l ∧ l ≤ j then α l else 0 := fun l ↦ by
    rw [AlgebraicGeometry.intToEuclidean_apply, typeARootVec_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  congr 1
  ext l
  simp [Finset.mem_Icc]

/-- The finite set of all type A roots $\{\pm(e_i + \cdots + e_j) \mid i \le j\}$ in
$\mathbb{Z}^d$. -/
def typeARootIntSet (d : ℕ) : Finset (Fin d → ℤ) :=
  let pairs := (Finset.univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 ≤ p.2
  pairs.image (fun p ↦ typeARootVec p.1 p.2) ∪
    pairs.image (fun p ↦ -typeARootVec p.1 p.2)

/-- Definitional unfolding of `typeARootIntSet`. -/
theorem typeARootIntSet_def (d : ℕ) :
    typeARootIntSet d =
      let pairs := (Finset.univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 ≤ p.2
      pairs.image (fun p ↦ typeARootVec p.1 p.2) ∪
        pairs.image (fun p ↦ -typeARootVec p.1 p.2) := rfl

/-- Membership characterization for `typeARootIntSet`. -/
theorem mem_typeARootIntSet_iff {d : ℕ} {v : Fin d → ℤ} :
    v ∈ typeARootIntSet d ↔
      ∃ i j : Fin d, i ≤ j ∧ (v = typeARootVec i j ∨ v = -typeARootVec i j) := by
  simp only [typeARootIntSet_def, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact ⟨i, j, hij, Or.inl rfl⟩
    · exact ⟨i, j, hij, Or.inr rfl⟩
  · rintro ⟨i, j, hij, rfl | rfl⟩
    · exact Or.inl ⟨i, j, hij, rfl⟩
    · exact Or.inr ⟨i, j, hij, rfl⟩

/-- The type A root polytope $A_d \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$,
defined as the convex hull of `typeARootIntSet d`. -/
noncomputable def typeARootPolytope (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  AlgebraicGeometry.latticePolytope (typeARootIntSet d)

/-- Definitional unfolding of `typeARootPolytope`. -/
theorem typeARootPolytope_def (d : ℕ) :
    typeARootPolytope d = AlgebraicGeometry.latticePolytope (typeARootIntSet d) := rfl

/-- For every $d \in \mathbb{N}$, `typeARootPolytope d` is a lattice polytope. -/
theorem isLatticePolytope_typeARootPolytope (d : ℕ) :
    AlgebraicGeometry.IsLatticePolytope (typeARootPolytope d) := by
  rw [typeARootPolytope_def]
  exact AlgebraicGeometry.isLatticePolytope_latticePolytope _

/-- Central symmetry of the type A root polytope: $-A_d = A_d$. -/
theorem neg_typeARootPolytope (d : ℕ) :
    -typeARootPolytope d = typeARootPolytope d := by
  rw [typeARootPolytope_def, AlgebraicGeometry.latticePolytope_def]
  let negLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := -LinearMap.id
  have hneg_set : ∀ A : Set (EuclideanSpace ℝ (Fin d)), -A = negLin '' A := fun A ↦ by
    ext y
    simp only [Set.mem_neg, Set.mem_image, LinearMap.neg_apply, LinearMap.id_apply, negLin]
    exact ⟨fun hy ↦ ⟨-y, hy, neg_neg y⟩, fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, neg_neg]⟩
  rw [hneg_set, negLin.image_convexHull]
  congr 1
  ext y
  simp only [Set.mem_image, Finset.mem_coe, LinearMap.neg_apply, LinearMap.id_apply, negLin]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨-v, ?_, map_neg (AlgebraicGeometry.intToEuclidean d) v⟩
    rcases mem_typeARootIntSet_iff.mp hv with ⟨i, j, hij, rfl | rfl⟩
    · exact mem_typeARootIntSet_iff.mpr ⟨i, j, hij, Or.inr rfl⟩
    · exact mem_typeARootIntSet_iff.mpr ⟨i, j, hij, Or.inl (neg_neg _)⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨AlgebraicGeometry.intToEuclidean d (-v), ⟨-v, ?_, rfl⟩, ?_⟩
    · rcases mem_typeARootIntSet_iff.mp hv with ⟨i, j, hij, rfl | rfl⟩
      · exact mem_typeARootIntSet_iff.mpr ⟨i, j, hij, Or.inr rfl⟩
      · exact mem_typeARootIntSet_iff.mpr ⟨i, j, hij, Or.inl (neg_neg _)⟩
    · rw [map_neg, neg_neg]

/-- The standard cross-polytope is contained in the type A root polytope: $\diamondsuit_d \subseteq
A_d$ for every $d \in \mathbb{N}$. -/
theorem crossPolytope_subset_typeARootPolytope (d : ℕ) :
    AlgebraicGeometry.crossPolytope d ⊆ typeARootPolytope d := by
  rw [AlgebraicGeometry.crossPolytope_def, AlgebraicGeometry.latticePolytope_def,
    typeARootPolytope_def, AlgebraicGeometry.latticePolytope_def]
  refine convexHull_mono (Set.image_mono ?_)
  intro v hv
  simp only [Finset.mem_coe] at hv ⊢
  have hsingle : ∀ i : Fin d, typeARootVec i i = Pi.single i (1 : ℤ) := fun i ↦ by
    ext l
    rw [typeARootVec_apply]
    by_cases hli : l = i
    · subst hli; simp
    · have hne : ¬ (i ≤ l ∧ l ≤ i) := fun ⟨h1, h2⟩ ↦ hli (le_antisymm h2 h1)
      simp [hne, Pi.single_eq_of_ne hli]
  rcases AlgebraicGeometry.mem_crossPolytopeIntVertices_iff.mp hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact mem_typeARootIntSet_iff.mpr ⟨i, i, le_rfl, Or.inl (hsingle i).symm⟩
  · refine mem_typeARootIntSet_iff.mpr ⟨i, i, le_rfl, Or.inr ?_⟩
    ext l
    by_cases hli : l = i <;> simp [hli, hsingle i]

/-- For $1 \le d$, the origin lies in the interior of `typeARootPolytope d`. -/
theorem zero_mem_interior_typeARootPolytope {d : ℕ} (hd : 1 ≤ d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (typeARootPolytope d) :=
  interior_mono (crossPolytope_subset_typeARootPolytope d)
    (AlgebraicGeometry.isReflexivePolytope_crossPolytope hd).zero_mem_interior

/-- For $1 \le d$, the type A root polytope $A_d$ has affine dimension $d$. -/
theorem affineDim_typeARootPolytope {d : ℕ} (hd : 1 ≤ d) :
    affineDim (WithLp.ofLp '' typeARootPolytope d) = d :=
  affineDim_image_ofLp_of_nonempty_interior ⟨0, zero_mem_interior_typeARootPolytope hd⟩

end TypeARootPolytope

/-! ### Dual polytope of type A and its dilated/boundary lattice characterizations -/

section TypeADualRootPolytope

/-- The dual polytope $A_d^* \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$ of
the type A root polytope, defined as `InnerProductSpace.oneSidedPolar (typeARootPolytope d)`. -/
noncomputable def typeADualRootPolytope (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  InnerProductSpace.oneSidedPolar (typeARootPolytope d)

/-- Definitional unfolding of `typeADualRootPolytope`. -/
theorem typeADualRootPolytope_def (d : ℕ) :
    typeADualRootPolytope d = InnerProductSpace.oneSidedPolar (typeARootPolytope d) := rfl

/-- Half-space description of $A_d^*$: $\alpha \in A_d^*$ if and only if
$|\sum_{l = i}^j \alpha_l| \le 1$ for all $i \le j$. -/
theorem mem_typeADualRootPolytope_iff {d : ℕ} {α : EuclideanSpace ℝ (Fin d)} :
    α ∈ typeADualRootPolytope d ↔
      ∀ i j : Fin d, i ≤ j → |∑ l ∈ Finset.Icc i j, α l| ≤ 1 := by
  rw [typeADualRootPolytope_def, typeARootPolytope_def, AlgebraicGeometry.latticePolytope_def,
    InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.mem_oneSidedPolar]
  constructor
  · intro hα i j hij
    have hpos := hα (AlgebraicGeometry.intToEuclidean d (typeARootVec i j))
      ⟨typeARootVec i j, mem_typeARootIntSet_iff.mpr ⟨i, j, hij, Or.inl rfl⟩, rfl⟩
    have hneg := hα (AlgebraicGeometry.intToEuclidean d (-typeARootVec i j))
      ⟨-typeARootVec i j, mem_typeARootIntSet_iff.mpr ⟨i, j, hij, Or.inr rfl⟩, rfl⟩
    rw [inner_intToEuclidean_typeARootVec] at hpos
    rw [map_neg, inner_neg_left, inner_intToEuclidean_typeARootVec] at hneg
    exact abs_le.mpr ⟨by linarith, hpos⟩
  · rintro hα _ ⟨v, hv, rfl⟩
    rcases mem_typeARootIntSet_iff.mp (Finset.mem_coe.mp hv) with ⟨i, j, hij, rfl | rfl⟩
    · rw [inner_intToEuclidean_typeARootVec]
      exact (abs_le.mp (hα i j hij)).2
    · rw [map_neg, inner_neg_left, inner_intToEuclidean_typeARootVec]
      linarith [(abs_le.mp (hα i j hij)).1]

/-- Integer lattice points in $k A_d^*$ for any $d, k \in \mathbb{N}$:
$z \in k A_d^* \cap \mathbb{Z}^d$ if and only if $|\sum_{l = i}^j z_l| \le k$ for all $i \le j$.
-/
theorem intToEuclidean_mem_smul_typeADualRootPolytope_iff {d k : ℕ} {z : Fin d → ℤ} :
    AlgebraicGeometry.intToEuclidean d z ∈ (k : ℝ) • typeADualRootPolytope d ↔
      ∀ i j : Fin d, i ≤ j → |∑ l ∈ Finset.Icc i j, z l| ≤ (k : ℤ) := by
  by_cases hk : k = 0
  · subst hk
    have h0 : ((0 : ℕ) : ℝ) • typeADualRootPolytope d = {0} := by
      rw [Nat.cast_zero]
      exact Set.zero_smul_set
        ⟨(0 : EuclideanSpace ℝ (Fin d)), InnerProductSpace.zero_mem_oneSidedPolar _⟩
    rw [h0, Set.mem_singleton_iff, AlgebraicGeometry.intToEuclidean_eq_zero_iff]
    constructor
    · rintro rfl i j _
      simp
    · intro hz
      ext l
      have hl := hz l l le_rfl
      simp only [Finset.Icc_self, Finset.sum_singleton] at hl
      rw [Pi.zero_apply]
      exact abs_nonpos_iff.mp hl
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hkpos.ne', mem_typeADualRootPolytope_iff]
    refine forall₃_congr fun i j _ ↦ ?_
    have hsum : ∑ l ∈ Finset.Icc i j, ((k : ℝ)⁻¹ • AlgebraicGeometry.intToEuclidean d z) l =
        (k : ℝ)⁻¹ * ((∑ l ∈ Finset.Icc i j, z l : ℤ) : ℝ) := by
      simp only [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply,
        ← Finset.mul_sum, Int.cast_sum]
    rw [hsum, abs_mul, abs_of_pos (inv_pos.mpr hkpos), inv_mul_le_iff₀ hkpos, mul_one]
    exact_mod_cast Iff.rfl

/-- Characterization of the interior of $A_d^*$: $\alpha \in \mathrm{int}(A_d^*)$ if and only if
$|\sum_{l = i}^j \alpha_l| < 1$ for all $i \le j$. -/
theorem interior_typeADualRootPolytope (d : ℕ) :
    interior (typeADualRootPolytope d) =
      {α : EuclideanSpace ℝ (Fin d) |
        ∀ i j : Fin d, i ≤ j → |∑ l ∈ Finset.Icc i j, α l| < 1} := by
  let pairs := (Finset.univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 ≤ p.2
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {α | ∀ i j : Fin d, i ≤ j → |∑ l ∈ Finset.Icc i j, α l| < 1}
  have hU_eq : U = ⋂ p ∈ pairs,
      {α : EuclideanSpace ℝ (Fin d) | |∑ l ∈ Finset.Icc p.1 p.2, α l| < 1} := by
    ext α
    simp [U, pairs]
  have hU_open : IsOpen U := by
    rw [hU_eq]
    refine isOpen_biInter_finset fun p _ ↦ ?_
    have heq : {α : EuclideanSpace ℝ (Fin d) | |∑ l ∈ Finset.Icc p.1 p.2, α l| < 1} =
        {α : EuclideanSpace ℝ (Fin d) |
          |inner ℝ (AlgebraicGeometry.intToEuclidean d (typeARootVec p.1 p.2)) α| < 1} := by
      ext α
      simp only [Set.mem_ofPred_eq, inner_intToEuclidean_typeARootVec]
    rw [heq]
    exact isOpen_lt (continuous_abs.comp (continuous_const.inner continuous_id)) continuous_const
  have hU_sub : U ⊆ typeADualRootPolytope d := fun α hα ↦
    mem_typeADualRootPolytope_iff.mpr fun i j hij ↦ (hα i j hij).le
  refine Set.Subset.antisymm (fun α hα ↦ ?_) (interior_maximal hU_sub hU_open)
  intro i j hij
  have hle : |∑ l ∈ Finset.Icc i j, α l| ≤ 1 :=
    mem_typeADualRootPolytope_iff.mp (interior_subset hα) i j hij
  by_contra hlt
  have heq : |∑ l ∈ Finset.Icc i j, α l| = 1 := le_antisymm hle (not_lt.mp hlt)
  have hα_ne : α ≠ 0 := by
    intro h0
    subst h0
    simp at heq
  have hnorm : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hα)
  let ε : ℝ := r / (2 * ‖α‖)
  have hε : 0 < ε := div_pos hr (by positivity)
  have hmem : (1 + ε) • α ∈ typeADualRootPolytope d := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε.le]
    have hcalc : ε * ‖α‖ = r / 2 := by dsimp [ε]; field_simp [hnorm.ne']
    exact hcalc ▸ half_lt_self hr
  have hbound := mem_typeADualRootPolytope_iff.mp hmem i j hij
  have hsum : ∑ l ∈ Finset.Icc i j, ((1 + ε) • α) l =
      (1 + ε) * ∑ l ∈ Finset.Icc i j, α l := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hsum, abs_mul, abs_of_pos (by linarith), heq, mul_one] at hbound
  linarith

/-- Characterization of the dilated boundary $k \cdot \partial A_d^*$ for $k \ge 1$. -/
theorem mem_smul_frontier_typeADualRootPolytope_iff {d k : ℕ} (hk : 1 ≤ k)
    {α : EuclideanSpace ℝ (Fin d)} :
    α ∈ (k : ℝ) • frontier (typeADualRootPolytope d) ↔
      (∀ i j : Fin d, i ≤ j → |∑ l ∈ Finset.Icc i j, α l| ≤ (k : ℝ)) ∧
        ∃ i j : Fin d, i ≤ j ∧ |∑ l ∈ Finset.Icc i j, α l| = (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcl : IsClosed (typeADualRootPolytope d) := InnerProductSpace.isClosed_oneSidedPolar _
  rw [hcl.frontier_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hkpos.ne', Set.mem_sdiff,
    mem_typeADualRootPolytope_iff, interior_typeADualRootPolytope]
  have hsum : ∀ i j : Fin d,
      ∑ l ∈ Finset.Icc i j, ((k : ℝ)⁻¹ • α) l = (k : ℝ)⁻¹ * ∑ l ∈ Finset.Icc i j, α l :=
    fun i j ↦ by simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hle_iff : ∀ i j : Fin d,
      |∑ l ∈ Finset.Icc i j, ((k : ℝ)⁻¹ • α) l| ≤ 1 ↔
        |∑ l ∈ Finset.Icc i j, α l| ≤ (k : ℝ) := fun i j ↦ by
    rw [hsum, abs_mul, abs_of_pos (inv_pos.mpr hkpos), inv_mul_le_iff₀ hkpos, mul_one]
  have hlt_iff : ∀ i j : Fin d,
      |∑ l ∈ Finset.Icc i j, ((k : ℝ)⁻¹ • α) l| < 1 ↔
        |∑ l ∈ Finset.Icc i j, α l| < (k : ℝ) := fun i j ↦ by
    rw [hsum, abs_mul, abs_of_pos (inv_pos.mpr hkpos), inv_mul_lt_iff₀ hkpos, mul_one]
  simp_rw [Set.mem_ofPred_eq, hle_iff, hlt_iff]
  push Not
  constructor
  · rintro ⟨hle, i, j, hij, hge⟩
    exact ⟨hle, i, j, hij, le_antisymm (hle i j hij) hge⟩
  · rintro ⟨hle, i, j, hij, heq⟩
    exact ⟨hle, i, j, hij, le_of_eq heq.symm⟩

/-- Integer lattice points on the dilated boundary $k \cdot \partial A_d^*$ for $k \ge 1$. -/
theorem mem_frontierLatticeSet_typeADualRootPolytope_iff {d k : ℕ} (hk : 1 ≤ k)
    {z : Fin d → ℤ} :
    z ∈ frontierLatticeSet (typeADualRootPolytope d) k ↔
      (∀ i j : Fin d, i ≤ j → |∑ l ∈ Finset.Icc i j, z l| ≤ (k : ℤ)) ∧
        ∃ i j : Fin d, i ≤ j ∧ |∑ l ∈ Finset.Icc i j, z l| = (k : ℤ) := by
  rw [mem_frontierLatticeSet_iff, mem_smul_frontier_typeADualRootPolytope_iff hk]
  have hsum : ∀ i j : Fin d,
      ∑ l ∈ Finset.Icc i j, (AlgebraicGeometry.intToEuclidean d z) l =
        ((∑ l ∈ Finset.Icc i j, z l : ℤ) : ℝ) := fun i j ↦ by
    simp [AlgebraicGeometry.intToEuclidean_apply, Int.cast_sum]
  simp_rw [hsum]
  norm_cast

end TypeADualRootPolytope

/-! ### Reflexivity of $A_d$ and $A_d^*$ -/

section Reflexivity

/-- For every $d \in \mathbb{N}$, the dual polytope $A_d^*$ is a lattice polytope, realized as the
convex hull of differences $\varepsilon_{r+1} - \varepsilon_r$ for
$\varepsilon \in \{0, 1\}^{d + 1}$. -/
theorem isLatticePolytope_typeADualRootPolytope (d : ℕ) :
    AlgebraicGeometry.IsLatticePolytope (typeADualRootPolytope d) := by
  classical
  let bitSet : Finset ℤ := {0, 1}
  let S : Finset (Fin (d + 1) → ℤ) := Fintype.piFinset fun _ : Fin (d + 1) ↦ bitSet
  let diffVec : (Fin (d + 1) → ℤ) → (Fin d → ℤ) := fun ε r ↦ ε r.succ - ε r.castSucc
  let V : Finset (Fin d → ℤ) := S.image diffVec
  refine AlgebraicGeometry.isLatticePolytope_iff.mpr ⟨V, Set.Subset.antisymm ?_ ?_⟩
  · intro α hα
    rw [mem_typeADualRootPolytope_iff] at hα
    let s : Fin (d + 1) → ℝ := prefixSum (fun r : Fin d ↦ α r)
    have hs_bound : ∀ a b : Fin (d + 1), |s b - s a| ≤ 1 := by
      intro a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · obtain ⟨i, j, hij, _, _, hsub⟩ := prefixSum_sub_of_lt (fun r : Fin d ↦ α r) hab
        rw [hsub]
        exact hα i j hij
      · simp
      · obtain ⟨i, j, hij, _, _, hsub⟩ := prefixSum_sub_of_lt (fun r : Fin d ↦ α r) hba
        rw [abs_sub_comm, hsub]
        exact hα i j hij
    let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty s
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty s
    let u : Fin (d + 1) → ℝ := fun a ↦ s a - m₀
    have hu_bounds : ∀ a : Fin (d + 1), 0 ≤ u a ∧ u a ≤ 1 := fun a ↦ by
      refine ⟨sub_nonneg.mpr (Finset.inf'_le s (Finset.mem_univ a)), ?_⟩
      dsimp [u, m₀]
      rw [ha₀]
      exact (abs_le.mp (hs_bound a₀ a)).2
    let w : (Fin (d + 1) → ℤ) → ℝ :=
      fun ε ↦ ∏ a : Fin (d + 1), if ε a = 1 then u a else 1 - u a
    have hw_nonneg : ∀ ε ∈ S, 0 ≤ w ε := fun ε _ ↦
      Finset.prod_nonneg fun a _ ↦ by
        split_ifs
        · exact (hu_bounds a).1
        · exact sub_nonneg.mpr (hu_bounds a).2
    have h01 : (0 : ℤ) ≠ 1 := by decide
    have hw_sum : ∑ ε ∈ S, w ε = 1 := by
      let g : Fin (d + 1) → ℤ → ℝ := fun a c ↦ if c = 1 then u a else 1 - u a
      change ∑ ε ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ bitSet),
          ∏ a : Fin (d + 1), g a (ε a) = 1
      rw [Finset.sum_prod_piFinset bitSet g]
      have hfac : ∀ a : Fin (d + 1), (∑ c ∈ bitSet, g a c) = 1 := fun a ↦ by
        simp only [bitSet, g, Finset.sum_pair h01, h01, ↓reduceIte]
        ring
      simp_rw [hfac]
      simp
    have hw_coord : ∀ b : Fin (d + 1), ∑ ε ∈ S, w ε * (ε b : ℝ) = u b := fun b ↦ by
      let g : Fin (d + 1) → ℤ → ℝ :=
        fun a c ↦ (if c = 1 then u a else 1 - u a) * if a = b then (c : ℝ) else 1
      have hterm : ∀ ε : Fin (d + 1) → ℤ, w ε * (ε b : ℝ) = ∏ a : Fin (d + 1), g a (ε a) :=
        fun ε ↦ by
          simp only [w, g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [hterm]
      change ∑ ε ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ bitSet),
          ∏ a : Fin (d + 1), g a (ε a) = u b
      rw [Finset.sum_prod_piFinset bitSet g]
      have hfac : ∀ a : Fin (d + 1), (∑ c ∈ bitSet, g a c) = if a = b then u b else 1 := fun a ↦ by
        simp only [bitSet, g, Finset.sum_pair h01, h01, ↓reduceIte]
        split_ifs with hab
        · subst hab; simp
        · simp
      simp_rw [hfac]
      simp [Finset.prod_ite_eq']
    have hmem :
        ∑ ε ∈ S, w ε • AlgebraicGeometry.intToEuclidean d (diffVec ε) ∈
          AlgebraicGeometry.latticePolytope V :=
      (AlgebraicGeometry.convex_latticePolytope V).sum_mem hw_nonneg hw_sum fun ε hε ↦
        AlgebraicGeometry.intToEuclidean_mem_latticePolytope (Finset.mem_image_of_mem diffVec hε)
    have heq : ∑ ε ∈ S, w ε • AlgebraicGeometry.intToEuclidean d (diffVec ε) = α := by
      ext r
      rw [piLp_finset_sum_apply]
      have hcoord :
          ∑ ε ∈ S, (w ε • AlgebraicGeometry.intToEuclidean d (diffVec ε)) r =
            (∑ ε ∈ S, w ε * (ε r.succ : ℝ)) - ∑ ε ∈ S, w ε * (ε r.castSucc : ℝ) := by
        simp only [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply, diffVec,
          Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      rw [hcoord, hw_coord r.succ, hw_coord r.castSucc]
      dsimp [u, s]
      rw [sub_sub_sub_cancel_right, prefixSum_succ, add_sub_cancel_left]
    rwa [heq] at hmem
  · rw [AlgebraicGeometry.latticePolytope_def]
    refine convexHull_min ?_ (InnerProductSpace.convex_oneSidedPolar _)
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨ε, hε, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    refine mem_typeADualRootPolytope_iff.mpr fun i j hij ↦ ?_
    have hsum : ∑ l ∈ Finset.Icc i j, (AlgebraicGeometry.intToEuclidean d (diffVec ε)) l =
        ((ε j.succ - ε i.castSucc : ℤ) : ℝ) := by
      have hsub := sum_Icc_sub (fun a : Fin (d + 1) ↦ (ε a : ℝ)) hij
      simpa [AlgebraicGeometry.intToEuclidean_apply, diffVec] using hsub
    rw [hsum]
    have hε' : ∀ a : Fin (d + 1), ε a = 0 ∨ ε a = 1 := fun a ↦ by
      have ha := Fintype.mem_piFinset.mp hε a
      simpa [bitSet] using ha
    rcases hε' j.succ with h1 | h1 <;> rcases hε' i.castSucc with h2 | h2 <;>
      simp [h1, h2]

/-- For $1 \le d$, the type A root polytope $A_d$ is a reflexive lattice polytope. -/
theorem isReflexivePolytope_typeARootPolytope {d : ℕ} (hd : 1 ≤ d) :
    AlgebraicGeometry.IsReflexivePolytope (typeARootPolytope d) := by
  rw [isReflexivePolytope_iff_oneSidedPolar, ← typeADualRootPolytope_def]
  exact ⟨isLatticePolytope_typeARootPolytope d, zero_mem_interior_typeARootPolytope hd,
    isLatticePolytope_typeADualRootPolytope d⟩

/-- For every $d \in \mathbb{N}$ (including $d = 0$), the dual type A root polytope $A_d^*$ is a
reflexive lattice polytope. -/
theorem isReflexivePolytope_typeADualRootPolytope (d : ℕ) :
    AlgebraicGeometry.IsReflexivePolytope (typeADualRootPolytope d) := by
  cases d with
  | zero =>
    rw [isReflexivePolytope_iff_oneSidedPolar]
    have huniv : typeADualRootPolytope 0 = Set.univ := by
      ext α
      rw [mem_typeADualRootPolytope_iff]
      simp only [Set.mem_univ, iff_true]
      intro i
      exact i.elim0
    refine ⟨isLatticePolytope_typeADualRootPolytope 0, ?_, ?_⟩
    · rw [huniv, interior_univ]
      exact Set.mem_univ _
    · rw [huniv]
      refine AlgebraicGeometry.isLatticePolytope_iff.mpr ⟨{0}, ?_⟩
      ext y
      simp only [InnerProductSpace.mem_oneSidedPolar, Set.mem_univ, forall_const,
        AlgebraicGeometry.latticePolytope_singleton, Set.mem_singleton_iff, map_zero]
      exact ⟨fun _ ↦ Subsingleton.elim y 0, by rintro rfl _; simp⟩
  | succ m =>
    rw [typeADualRootPolytope_def]
    exact isReflexivePolytope_oneSidedPolar (isReflexivePolytope_typeARootPolytope (Nat.succ_pos m))

/-- For every $d \in \mathbb{N}$, the dual type A root polytope $A_d^*$ has affine dimension $d$. -/
theorem affineDim_typeADualRootPolytope (d : ℕ) :
    affineDim (WithLp.ofLp '' typeADualRootPolytope d) = d :=
  affineDim_image_ofLp_of_nonempty_interior
    ⟨0, (isReflexivePolytope_typeADualRootPolytope d).zero_mem_interior⟩

end Reflexivity

/-! ### Ehrhart polynomial and boundary lattice-point identities for $A_d^*$ -/

section Ehrhart

/-- Ehrhart lattice-point count of the dual type A root polytope $A_d^*$:
$|k A_d^* \cap \mathbb{Z}^d| = (k + 1)^{d + 1} - k^{d + 1}$ for all $d, k \in \mathbb{N}$. -/
theorem ehrCount_typeADualRootPolytope (d k : ℕ) :
    ehrCount (WithLp.ofLp '' typeADualRootPolytope d) k = (k + 1) ^ (d + 1) - k ^ (d + 1) := by
  classical
  rw [ehrCount_image_ofLp_eq]
  let A : Set (Fin d → ℤ) :=
    {z : Fin d → ℤ | AlgebraicGeometry.intToEuclidean d z ∈ (k : ℝ) • typeADualRootPolytope d}
  let Box : Finset (Fin (d + 1) → ℤ) :=
    Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Icc (0 : ℤ) (k : ℤ)
  let PosBox : Finset (Fin (d + 1) → ℤ) :=
    Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Icc (1 : ℤ) (k : ℤ)
  let B : Finset (Fin (d + 1) → ℤ) := Box \ PosBox
  let minS : (Fin d → ℤ) → ℤ := fun z ↦ Finset.univ.inf' Finset.univ_nonempty (prefixSum z)
  let φ : (Fin d → ℤ) → (Fin (d + 1) → ℤ) := fun z a ↦ prefixSum z a - minS z
  let ψ : (Fin (d + 1) → ℤ) → (Fin d → ℤ) := fun t r ↦ t r.succ - t r.castSucc
  have hA_iff : ∀ z : Fin d → ℤ, z ∈ A ↔
      ∀ a : Fin (d + 1), 0 ≤ φ z a ∧ φ z a ≤ (k : ℤ) := fun z ↦ by
    simp only [A, Set.mem_ofPred_eq, intToEuclidean_mem_smul_typeADualRootPolytope_iff]
    constructor
    · intro hz a
      refine ⟨sub_nonneg.mpr (Finset.inf'_le (prefixSum z) (Finset.mem_univ a)), ?_⟩
      obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (prefixSum z)
      change prefixSum z a - minS z ≤ (k : ℤ)
      rw [show minS z = prefixSum z a₀ from ha₀]
      rcases lt_trichotomy a₀ a with hlt | rfl | hgt
      · obtain ⟨i, j, hij, _, _, hsub⟩ := prefixSum_sub_of_lt z hlt
        rw [hsub]
        exact (abs_le.mp (hz i j hij)).2
      · simp
      · obtain ⟨i, j, hij, _, _, hsub⟩ := prefixSum_sub_of_lt z hgt
        rw [← neg_sub (prefixSum z a₀), hsub]
        have h1 := (abs_le.mp (hz i j hij)).1
        omega
    · intro hφ i j hij
      rw [← prefixSum_sub_eq_sum_Icc z hij,
        show prefixSum z j.succ - prefixSum z i.castSucc = φ z j.succ - φ z i.castSucc by
          dsimp [φ]; abel]
      have h1 := hφ j.succ
      have h2 := hφ i.castSucc
      exact abs_le.mpr ⟨by omega, by omega⟩
  have hB_iff : ∀ t : Fin (d + 1) → ℤ, t ∈ B ↔
      (∀ a : Fin (d + 1), 0 ≤ t a ∧ t a ≤ (k : ℤ)) ∧ ∃ a : Fin (d + 1), t a = 0 := fun t ↦ by
    simp only [B, Box, PosBox, Finset.mem_sdiff, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨ht, hnot⟩
      refine ⟨ht, ?_⟩
      by_contra hnone
      push Not at hnone
      exact hnot fun a ↦ ⟨by have := ht a; have := hnone a; omega, (ht a).2⟩
    · rintro ⟨ht, a, ha⟩
      exact ⟨ht, fun hall ↦ by have := (hall a).1; omega⟩
  have hφ_mem : ∀ z : Fin d → ℤ, z ∈ A → φ z ∈ B := fun z hz ↦ by
    rw [hB_iff]
    refine ⟨(hA_iff z).mp hz, ?_⟩
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (prefixSum z)
    exact ⟨a₀, by dsimp [φ, minS]; omega⟩
  have hmin_diff : ∀ t : Fin (d + 1) → ℤ,
      ((∀ a : Fin (d + 1), 0 ≤ t a) ∧ ∃ a₀ : Fin (d + 1), t a₀ = 0) →
        minS (ψ t) = -t 0 := fun t ⟨ht_ge, a₀, ha₀⟩ ↦ by
    refine le_antisymm ?_ ?_
    · have hle : minS (ψ t) ≤ prefixSum (ψ t) a₀ :=
        Finset.inf'_le (prefixSum (ψ t)) (Finset.mem_univ a₀)
      rw [prefixSum_diff t a₀, ha₀, zero_sub] at hle
      exact hle
    · refine Finset.le_inf' Finset.univ_nonempty (prefixSum (ψ t)) fun a _ ↦ ?_
      rw [prefixSum_diff t a]
      linarith [ht_ge a]
  have hψ_mem : ∀ t : Fin (d + 1) → ℤ, t ∈ B → ψ t ∈ A := fun t ht ↦ by
    obtain ⟨ht_bounds, a₀, ha₀⟩ := (hB_iff t).mp ht
    rw [hA_iff]
    have hmin := hmin_diff t ⟨fun a ↦ (ht_bounds a).1, a₀, ha₀⟩
    intro a
    have hφ_eq : φ (ψ t) a = t a := by dsimp [φ]; rw [prefixSum_diff t a, hmin]; abel
    rw [hφ_eq]
    exact ht_bounds a
  have heq : A ≃ B :=
    { toFun := fun z ↦ ⟨φ z.1, hφ_mem z.1 z.2⟩
      invFun := fun t ↦ ⟨ψ t.1, hψ_mem t.1 t.2⟩
      left_inv := fun z ↦ Subtype.ext <| funext fun r ↦ by
        dsimp [ψ, φ]
        rw [sub_sub_sub_cancel_right, prefixSum_succ, add_sub_cancel_left]
      right_inv := fun t ↦ Subtype.ext <| funext fun a ↦ by
        obtain ⟨ht_bounds, a₀, ha₀⟩ := (hB_iff t.1).mp t.2
        have hmin := hmin_diff t.1 ⟨fun b ↦ (ht_bounds b).1, a₀, ha₀⟩
        dsimp [φ]
        rw [prefixSum_diff t.1 a, hmin]
        abel }
  have hsub : PosBox ⊆ Box := fun t ht ↦ by
    simp only [PosBox, Box, Fintype.mem_piFinset, Finset.mem_Icc] at ht ⊢
    intro a
    have hta := ht a
    omega
  have hunion : B ∪ PosBox = Box := Finset.sdiff_union_of_subset hsub
  have hdisj : Disjoint B PosBox := disjoint_sdiff_self_left
  have hcard_sum : B.card + PosBox.card = Box.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hBox_card : Box.card = (k + 1) ^ (d + 1) := by
    simp only [Box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    congr 1
  have hPos_card : PosBox.card = k ^ (d + 1) := by
    simp only [PosBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    congr 1
    omega
  have hA_card : Set.ncard A = B.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  change Set.ncard A = (k + 1) ^ (d + 1) - k ^ (d + 1)
  rw [hA_card]
  omega

/-- Binomial expansion of the Ehrhart count of $A_d^*$:
$|k A_d^* \cap \mathbb{Z}^d| = \sum_{i = 0}^d \binom{d + 1}{i} k^i$. -/
theorem ehrCount_typeADualRootPolytope_eq_sum (d k : ℕ) :
    ehrCount (WithLp.ofLp '' typeADualRootPolytope d) k =
      ∑ i ∈ Finset.range (d + 1), (d + 1).choose i * k ^ i := by
  rw [ehrCount_typeADualRootPolytope, add_pow k 1 (d + 1), Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_id]
  rw [Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_comm _ _

private lemma X_add_one_pow_sub_X_pow_eq_sum (d : ℕ) :
    (Polynomial.X + 1 : ℝ[X]) ^ (d + 1) - Polynomial.X ^ (d + 1) =
      ∑ i ∈ Finset.range (d + 1), Polynomial.C ((d + 1).choose i : ℝ) * Polynomial.X ^ i := by
  rw [add_pow Polynomial.X 1 (d + 1), Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, ← Polynomial.C_eq_natCast]

/-- The polynomial $(X + 1)^{d + 1} - X^{d + 1}$ satisfies `LatticePolytope.IsEhrhartPoly` for the
dual type A root polytope $A_d^*$ for every $d \in \mathbb{N}$. -/
theorem isEhrhartPoly_typeADualRootPolytope (d : ℕ) :
    IsEhrhartPoly (WithLp.ofLp '' typeADualRootPolytope d)
      ((Polynomial.X + 1) ^ (d + 1) - Polynomial.X ^ (d + 1)) := by
  have hdim : affineDim (WithLp.ofLp '' typeADualRootPolytope d) = d :=
    affineDim_image_ofLp_of_nonempty_interior
      ⟨0, (isReflexivePolytope_typeADualRootPolytope d).zero_mem_interior⟩
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [hdim, X_add_one_pow_sub_X_pow_eq_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le i).trans hid)
  · rw [ehrCount_typeADualRootPolytope]
    have hle : k ^ (d + 1) ≤ (k + 1) ^ (d + 1) := Nat.pow_le_pow_left (Nat.le_succ k) (d + 1)
    rw [Nat.cast_sub hle]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

/-- Characterization of the Ehrhart polynomial of the dual type A root polytope $A_d^*$: a
polynomial $p \in \mathbb{R}[X]$ satisfies `LatticePolytope.IsEhrhartPoly` for $A_d^*$ if and only
if $p = (X + 1)^{d + 1} - X^{d + 1}$. -/
theorem isEhrhartPoly_typeADualRootPolytope_iff (d : ℕ) {p : ℝ[X]} :
    IsEhrhartPoly (WithLp.ofLp '' typeADualRootPolytope d) p ↔
      p = (Polynomial.X + 1) ^ (d + 1) - Polynomial.X ^ (d + 1) :=
  ⟨fun hp ↦ hp.unique (isEhrhartPoly_typeADualRootPolytope d),
    fun h ↦ h ▸ isEhrhartPoly_typeADualRootPolytope d⟩

/-- The canonical Ehrhart polynomial `LatticePolytope.ehrhartPoly` of $A_d^*$ equals
$(X + 1)^{d + 1} - X^{d + 1}$ for every $d \in \mathbb{N}$. -/
theorem ehrhartPoly_typeADualRootPolytope (d : ℕ) :
    ehrhartPoly (WithLp.ofLp '' typeADualRootPolytope d) =
      (Polynomial.X + 1) ^ (d + 1) - Polynomial.X ^ (d + 1) := by
  refine (ehrhartPoly_unique
    (isEhrhartPoly_typeADualRootPolytope d).hasEhrhartRationalSeries fun k ↦ ?_).symm
  rw [ehrCount_typeADualRootPolytope]
  have hle : k ^ (d + 1) ≤ (k + 1) ^ (d + 1) := Nat.pow_le_pow_left (Nat.le_succ k) (d + 1)
  rw [Nat.cast_sub hle]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

/-- Boundary lattice-point count of $k \cdot \partial A_d^*$ for $k \ge 1$:
$|k \partial A_d^* \cap \mathbb{Z}^d| =
((k + 1)^{d + 1} - k^{d + 1}) - (k^{d + 1} - (k - 1)^{d + 1})$. -/
theorem frontierEhrCount_typeADualRootPolytope {d k : ℕ} (hk : 1 ≤ k) :
    frontierEhrCount (typeADualRootPolytope d) k =
      ((k + 1) ^ (d + 1) - k ^ (d + 1)) - (k ^ (d + 1) - (k - 1) ^ (d + 1)) := by
  rw [frontierEhrCount_eq_ehrCount_sub (isReflexivePolytope_typeADualRootPolytope d) hk,
    ehrCount_typeADualRootPolytope, ehrCount_typeADualRootPolytope, Nat.sub_add_cancel hk]

/-- Boundary reduction identity for $A_{d - 1}^*$ ($d \ge 1$, $k \ge 1$):
$|k \partial A_{d - 1}^* \cap \mathbb{Z}^{d - 1}| + 2 |(k - 1) A_{d - 1}^* \cap
\mathbb{Z}^{d - 1}| = (k + 1)^d - (k - 1)^d$. -/
theorem frontierEhrCount_add_two_mul_ehrCount_typeADualRootPolytope {d k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) :
    frontierEhrCount (typeADualRootPolytope (d - 1)) k +
        2 * ehrCount (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1) =
      (k + 1) ^ d - (k - 1) ^ d := by
  have hadd := frontierEhrCount_add_ehrCount_pred
    (isReflexivePolytope_typeADualRootPolytope (d - 1)) hk
  have hsum : frontierEhrCount (typeADualRootPolytope (d - 1)) k +
        2 * ehrCount (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1) =
      ehrCount (WithLp.ofLp '' typeADualRootPolytope (d - 1)) k +
        ehrCount (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1) := by
    omega
  rw [hsum, ehrCount_typeADualRootPolytope, ehrCount_typeADualRootPolytope,
    Nat.sub_add_cancel hd, Nat.sub_add_cancel hk]
  have h1 : k ^ d ≤ (k + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ k) d
  have h2 : (k - 1) ^ d ≤ k ^ d := Nat.pow_le_pow_left (Nat.sub_le k 1) d
  omega

end Ehrhart

end Papers.arxiv_2105_11677
