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

/-!
# Type C Root Polytopes, Dual Polytopes, and Reflexivity

This module formalizes the classical root system and root polytope $C_d$ of type $C$, its dual
polytope $C_d^*$, the full and reduced half-space characterizations of $C_d^*$, the reflexivity and
full-dimensionality of both $C_d$ and $C_d^*$ for $d \ge 1$, dilation and boundary lattice-point
characterizations of $k C_d^*$ and $k \partial C_d^*$, and irredundancy discrepancy witnesses in
dimension $2$ and general dimension $d \ge 2$, all in `namespace Papers.arxiv_2105_11677`.

## Main declarations

- `typeCLongRootVec` (+ `_def`, `_apply`, `inner_intToEuclidean_typeCLongRootVec`): the long root
  vectors $2\mathbf{e}_i + \cdots + 2\mathbf{e}_{d-1} + \mathbf{e}_d$ of type $C_d$.
- `typeCRootIntSet` (+ `_def`, `mem_typeCRootIntSet_iff`), `typeCRootPolytope` (+ `_def`,
  `isLatticePolytope_typeCRootPolytope`, `neg_typeCRootPolytope`,
  `crossPolytope_subset_typeCRootPolytope`, `zero_mem_interior_typeCRootPolytope`,
  `affineDim_typeCRootPolytope`): the integral root system of type $C$, its convex hull $C_d$, and
  its affine dimension $d$ ($d \ge 1$).
- `typeCDualRootPolytope` (+ `_def`, `mem_typeCDualRootPolytope_iff`,
  `mem_typeCDualRootPolytope_iff_reduced`): the dual polytope $C_d^*$, its 3-family inequality
  characterization, and its reduced $2d$-inequality facet characterization.
- `isLatticePolytope_typeCDualRootPolytope`, `isReflexivePolytope_typeCRootPolytope`,
  `isReflexivePolytope_typeCDualRootPolytope`, `affineDim_typeCDualRootPolytope`: lattice-polytope,
  reflexivity, and affine-dimension proofs for $C_d$ and $C_d^*$ ($d \ge 1$).
- `intToEuclidean_mem_smul_typeCDualRootPolytope_iff`,
  `intToEuclidean_mem_smul_typeCDualRootPolytope_iff_reduced`,
  `mem_smul_frontier_typeCDualRootPolytope_iff_reduced`,
  `mem_frontierLatticeSet_typeCDualRootPolytope_iff_reduced`,
  `mem_frontierLatticeSet_typeCDualRootPolytope_iff`: dilation and boundary characterizations of
  $k C_d^*$ and $k \partial C_d^*$.
- `typeCDualRootPolytope_two_eq_without_first_coord`,
  `single_zero_notMem_extremePoints_typeCRootPolytope_two`,
  `segment_notMem_extremePoints_typeCRootPolytope`,
  `single_notMem_extremePoints_typeCRootPolytope`: $d = 2$ and general-$d$ ($d \ge 2$) witnesses
  showing that the first two inequality families in $C_d^*$ are redundant and that none of the
  short roots $\mathbf{e}_i$ ($i < d - 1$) or contiguous sum roots
  $\mathbf{e}_i + \cdots + \mathbf{e}_j$ ($i < j < d - 1$) are extreme points of $C_d$.

## Source correspondence

`main.tex` (`arXiv:2105.11677v3`):
- Lines 127–132: `typeCLongRootVec`, `typeCLongRootVec_def`, `typeCLongRootVec_apply`,
  `inner_intToEuclidean_typeCLongRootVec`, `typeCRootIntSet`, `typeCRootIntSet_def`,
  `mem_typeCRootIntSet_iff`, `typeCRootPolytope`, `typeCRootPolytope_def`,
  `isLatticePolytope_typeCRootPolytope`, `neg_typeCRootPolytope`,
  `crossPolytope_subset_typeCRootPolytope`, `zero_mem_interior_typeCRootPolytope`,
  `affineDim_typeCRootPolytope`, `isReflexivePolytope_typeCRootPolytope`.
- Lines 217, 332–355: `typeCDualRootPolytope`, `typeCDualRootPolytope_def`,
  `mem_typeCDualRootPolytope_iff`, `mem_typeCDualRootPolytope_iff_reduced`,
  `isLatticePolytope_typeCDualRootPolytope`, `isReflexivePolytope_typeCDualRootPolytope`,
  `affineDim_typeCDualRootPolytope`.
- `\eqref{eq:2}`–`\eqref{eq:6}`, `\eqref{eq:9}`–`\eqref{eq:10}`:
  `intToEuclidean_mem_smul_typeCDualRootPolytope_iff`,
  `intToEuclidean_mem_smul_typeCDualRootPolytope_iff_reduced`,
  `mem_smul_frontier_typeCDualRootPolytope_iff_reduced`,
  `mem_frontierLatticeSet_typeCDualRootPolytope_iff_reduced`,
  `mem_frontierLatticeSet_typeCDualRootPolytope_iff`.
- Line 338 irredundancy discrepancy: `typeCDualRootPolytope_two_eq_without_first_coord`,
  `single_zero_notMem_extremePoints_typeCRootPolytope_two`,
  `segment_notMem_extremePoints_typeCRootPolytope`,
  `single_notMem_extremePoints_typeCRootPolytope`.

## Formalization Notes

- At `main.tex` line 338 ("Note that those inequalities are
  irredundant"), following line 270's premise that facets of $P^*$ correspond to vertices of $P$,
  the paper asserts irredundancy for the three inequality families $|\alpha_i| \le 1$ ($1 \le i \le
  d$), $|\alpha_i + \cdots + \alpha_j| \le 1$ ($1 \le i < j \le d - 1$), and
  $|2(\alpha_i + \cdots + \alpha_{d-1}) + \alpha_d| \le 1$ ($1 \le i \le d - 1$) defining $C_d^*$.
  In fact, for every $d \ge 2$, the inequalities $|\alpha_i| \le 1$ ($1 \le i \le d - 1$) and
  $|\alpha_i + \cdots + \alpha_j| \le 1$ ($1 \le i < j \le d - 1$) are redundant: the reduced
  system $|\alpha_d| \le 1$ and $|2(\alpha_i + \cdots + \alpha_{d-1}) + \alpha_d| \le 1$
  ($1 \le i \le d - 1$) already determines $C_d^*$ (`mem_typeCDualRootPolytope_iff_reduced`). For
  $d = 2$, the first-coordinate bound $|\alpha_1| \le 1$ (0-indexed `|α 0| ≤ 1`) can be dropped
  without changing $C_2^*$ (`typeCDualRootPolytope_two_eq_without_first_coord`), and the root
  $(1, 0)$ is not an extreme point of $C_2$ because $(1, 0) = \frac{1}{2}(2, 1) +
  \frac{1}{2}(0, -1)$ (`single_zero_notMem_extremePoints_typeCRootPolytope_two`). More generally,
  for every $d \ge 2$, none of the short roots $\mathbf{e}_i$ ($i < d - 1$) or contiguous sum
  roots $\mathbf{e}_i + \cdots + \mathbf{e}_j$ ($i < j < d - 1$) are extreme points of $C_d$, since
  each equals the midpoint $\frac{1}{2} L_i + \frac{1}{2}(-L_{j+1})$ of two long-root vertices in
  $C_d$ (`single_notMem_extremePoints_typeCRootPolytope`,
  `segment_notMem_extremePoints_typeCRootPolytope`).
-/

@[expose] public section

namespace Papers.arxiv_2105_11677

open LatticePolytope
open scoped Pointwise

/-! ### Type C root vectors and root polytope `C_d` -/

section TypeCRootPolytope

/-- The `i`-th long root vector $2\mathbf{e}_i + \cdots + 2\mathbf{e}_{d-1} + \mathbf{e}_d$ of
type $C_d$ in $\mathbb{Z}^d$ (0-indexed: value `1` at `d - 1`, `2` on `[i, d - 1)`, and `0` below
`i`). -/
def typeCLongRootVec {d : ℕ} (i : Fin d) : Fin d → ℤ :=
  fun l ↦ if l.val + 1 = d then 1 else if i ≤ l then 2 else 0

/-- Definitional characterization of `typeCLongRootVec`. -/
theorem typeCLongRootVec_def {d : ℕ} (i : Fin d) :
    typeCLongRootVec i = fun l ↦ if l.val + 1 = d then 1 else if i ≤ l then 2 else 0 := rfl

/-- Coordinate evaluation of `typeCLongRootVec`. -/
@[simp, grind =] theorem typeCLongRootVec_apply {d : ℕ} (i l : Fin d) :
    typeCLongRootVec i l = if l.val + 1 = d then 1 else if i ≤ l then 2 else 0 := rfl

/-- Inner product of the Euclidean embedding of `typeCLongRootVec i` against `α`:
$\langle \iota_d(\mathrm{typeCLongRootVec}(i)), \alpha \rangle =
2 \sum_{l \in [i, d - 1)} \alpha_l + \alpha_{d - 1}$. -/
theorem inner_intToEuclidean_typeCLongRootVec {d : ℕ} (hd : 1 ≤ d) {i : Fin d}
    (hi : i.val + 1 < d) (α : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (AlgebraicGeometry.intToEuclidean d (typeCLongRootVec i)) α =
      2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, α l) + α ⟨d - 1, by omega⟩ := by
  let m : Fin d := ⟨d - 1, by omega⟩
  have hi_lt : i < m := Fin.lt_def.mpr (by dsimp [m]; omega)
  rw [PiLp.inner_apply]
  have hterm : ∀ l : Fin d,
      inner ℝ ((AlgebraicGeometry.intToEuclidean d (typeCLongRootVec i)) l) (α l) =
        (typeCLongRootVec i l : ℝ) * α l := fun l ↦ by
    rw [AlgebraicGeometry.intToEuclidean_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [hterm]
  have huniv : Finset.univ = (Finset.Iio i ∪ Finset.Ico i m) ∪ {m} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ico,
      Finset.mem_singleton, true_iff]
    have hlm : l ≤ m := Fin.le_def.mpr (by have := l.isLt; dsimp [m]; omega)
    rcases lt_or_ge l i with hli | hil
    · exact Or.inl (Or.inl hli)
    · rcases lt_or_eq_of_le hlm with hlt | heq
      · exact Or.inl (Or.inr ⟨hil, hlt⟩)
      · exact Or.inr heq
  have hdisj1 : Disjoint (Finset.Iio i) (Finset.Ico i m) := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    exact absurd (Finset.mem_Iio.mp hl1) (not_lt.mpr (Finset.mem_Ico.mp hl2).1)
  have hdisj2 : Disjoint (Finset.Iio i ∪ Finset.Ico i m) {m} := by
    rw [Finset.disjoint_right]
    intro l hl hmem
    rw [Finset.mem_singleton] at hl
    subst hl
    rcases Finset.mem_union.mp hmem with hm1 | hm2
    · exact (lt_trans (Finset.mem_Iio.mp hm1) hi_lt).ne rfl
    · exact (Finset.mem_Ico.mp hm2).2.ne rfl
  rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hzero : ∑ l ∈ Finset.Iio i, (typeCLongRootVec i l : ℝ) * α l = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlt_m : l < m := lt_trans (Finset.mem_Iio.mp hl) hi_lt
    have hlt_d : l.val + 1 ≠ d := fun heq ↦
      hlt_m.ne (Fin.ext (show l.val = m.val by dsimp [m]; omega))
    have hnot_le : ¬ i ≤ l := not_le.mpr (Finset.mem_Iio.mp hl)
    simp [typeCLongRootVec_apply, hlt_d, hnot_le]
  have htwo : ∑ l ∈ Finset.Ico i m, (typeCLongRootVec i l : ℝ) * α l =
      2 * ∑ l ∈ Finset.Ico i m, α l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt_m : l < m := (Finset.mem_Ico.mp hl).2
    have hlt_d : l.val + 1 ≠ d := fun heq ↦
      hlt_m.ne (Fin.ext (show l.val = m.val by dsimp [m]; omega))
    have hle : i ≤ l := (Finset.mem_Ico.mp hl).1
    simp [typeCLongRootVec_apply, hlt_d, hle]
  have hm : (typeCLongRootVec i m : ℝ) * α m = α m := by
    have hval : m.val + 1 = d := by dsimp [m]; omega
    simp [typeCLongRootVec_apply, hval]
  rw [hzero, zero_add, htwo, hm]

/-- The integral root system of type $C_d$ in $\mathbb{Z}^d$, formed by the union of the three
signed families $\pm \mathbf{e}_i$, $\pm(\mathbf{e}_i + \cdots + \mathbf{e}_j)$
($i < j < d - 1$), and $\pm(2\mathbf{e}_i + \cdots + 2\mathbf{e}_{d-1} + \mathbf{e}_d)$
($i < d - 1$). -/
def typeCRootIntSet (d : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.univ.image (fun i : Fin d ↦ Pi.single i (1 : ℤ)) ∪
    Finset.univ.image (fun i : Fin d ↦ -Pi.single i (1 : ℤ))) ∪
  (((Finset.univ : Finset (Fin d × Fin d)).filter
      (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < d)).image
      (fun p l ↦ if p.1 ≤ l ∧ l ≤ p.2 then (1 : ℤ) else 0) ∪
    ((Finset.univ : Finset (Fin d × Fin d)).filter
      (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < d)).image
      (fun p ↦ -(fun l ↦ if p.1 ≤ l ∧ l ≤ p.2 then (1 : ℤ) else 0))) ∪
  (((Finset.univ : Finset (Fin d)).filter (fun i ↦ i.val + 1 < d)).image typeCLongRootVec ∪
    ((Finset.univ : Finset (Fin d)).filter (fun i ↦ i.val + 1 < d)).image
      (fun i ↦ -typeCLongRootVec i))

/-- Definitional characterization of `typeCRootIntSet`. -/
theorem typeCRootIntSet_def (d : ℕ) :
    typeCRootIntSet d =
      (Finset.univ.image (fun i : Fin d ↦ Pi.single i (1 : ℤ)) ∪
        Finset.univ.image (fun i : Fin d ↦ -Pi.single i (1 : ℤ))) ∪
      (((Finset.univ : Finset (Fin d × Fin d)).filter
          (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < d)).image
          (fun p l ↦ if p.1 ≤ l ∧ l ≤ p.2 then (1 : ℤ) else 0) ∪
        ((Finset.univ : Finset (Fin d × Fin d)).filter
          (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < d)).image
          (fun p ↦ -(fun l ↦ if p.1 ≤ l ∧ l ≤ p.2 then (1 : ℤ) else 0))) ∪
      (((Finset.univ : Finset (Fin d)).filter (fun i ↦ i.val + 1 < d)).image typeCLongRootVec ∪
        ((Finset.univ : Finset (Fin d)).filter (fun i ↦ i.val + 1 < d)).image
          (fun i ↦ -typeCLongRootVec i)) := rfl

/-- Membership characterization for `typeCRootIntSet`. -/
@[grind =] theorem mem_typeCRootIntSet_iff {d : ℕ} {v : Fin d → ℤ} :
    v ∈ typeCRootIntSet d ↔
      (∃ i : Fin d, v = Pi.single i (1 : ℤ) ∨ v = -Pi.single i (1 : ℤ)) ∨
      (∃ i j : Fin d, i < j ∧ j.val + 1 < d ∧
        (v = (fun l ↦ if i ≤ l ∧ l ≤ j then (1 : ℤ) else 0) ∨
         v = -(fun l ↦ if i ≤ l ∧ l ≤ j then (1 : ℤ) else 0))) ∨
      (∃ i : Fin d, i.val + 1 < d ∧
        (v = typeCLongRootVec i ∨ v = -typeCLongRootVec i)) := by
  rw [typeCRootIntSet_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro (((⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, j, ⟨hij, hj⟩, rfl⟩ | ⟨i, j, ⟨hij, hj⟩, rfl⟩)) |
        (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩))
    · exact Or.inl ⟨i, Or.inl rfl⟩
    · exact Or.inl ⟨i, Or.inr rfl⟩
    · exact Or.inr (Or.inl ⟨i, j, hij, hj, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨i, j, hij, hj, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inr rfl⟩)
  · rintro (⟨i, (rfl | rfl)⟩ | ⟨i, j, hij, hj, (rfl | rfl)⟩ | ⟨i, hi, (rfl | rfl)⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨i, j, ⟨hij, hj⟩, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨i, j, ⟨hij, hj⟩, rfl⟩))
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

/-- The type-$C$ root polytope $C_d = \mathrm{conv}(\iota_d(\mathrm{typeCRootIntSet}(d)))$ in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def typeCRootPolytope (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  AlgebraicGeometry.latticePolytope (typeCRootIntSet d)

/-- Definitional characterization of `typeCRootPolytope`. -/
theorem typeCRootPolytope_def (d : ℕ) :
    typeCRootPolytope d = AlgebraicGeometry.latticePolytope (typeCRootIntSet d) := rfl

/-- For every `d : ℕ`, `typeCRootPolytope d` is a lattice polytope. -/
theorem isLatticePolytope_typeCRootPolytope (d : ℕ) :
    AlgebraicGeometry.IsLatticePolytope (typeCRootPolytope d) :=
  AlgebraicGeometry.isLatticePolytope_latticePolytope (typeCRootIntSet d)

/-- Central symmetry of the type-$C$ root polytope: $-C_d = C_d$. -/
theorem neg_typeCRootPolytope (d : ℕ) : -typeCRootPolytope d = typeCRootPolytope d := by
  rw [typeCRootPolytope_def, AlgebraicGeometry.latticePolytope_def]
  let negLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := -LinearMap.id
  have hneg_set : ∀ A : Set (EuclideanSpace ℝ (Fin d)), -A = negLin '' A := fun A ↦ by
    ext y
    simp only [Set.mem_neg, Set.mem_image, LinearMap.neg_apply, LinearMap.id_apply, negLin]
    exact ⟨fun hy ↦ ⟨-y, hy, neg_neg y⟩, fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, neg_neg]⟩
  have hneg_mem : ∀ v : Fin d → ℤ, -v ∈ typeCRootIntSet d ↔ v ∈ typeCRootIntSet d := by
    intro v
    suffices h : ∀ w : Fin d → ℤ, w ∈ typeCRootIntSet d → -w ∈ typeCRootIntSet d by
      exact ⟨fun hw ↦ neg_neg v ▸ h (-v) hw, h v⟩
    intro w hw
    rw [mem_typeCRootIntSet_iff] at hw ⊢
    rcases hw with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, hj, rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩
    · exact Or.inl ⟨i, Or.inr rfl⟩
    · exact Or.inl ⟨i, Or.inl (neg_neg _)⟩
    · exact Or.inr (Or.inl ⟨i, j, hij, hj, Or.inr rfl⟩)
    · exact Or.inr (Or.inl ⟨i, j, hij, hj, Or.inl (neg_neg _)⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inl (neg_neg _)⟩)
  rw [hneg_set, negLin.image_convexHull]
  congr 1
  ext y
  simp only [Set.mem_image, Finset.mem_coe, LinearMap.neg_apply, LinearMap.id_apply, negLin]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨-v, (hneg_mem v).mpr hv, map_neg (AlgebraicGeometry.intToEuclidean d) v⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨AlgebraicGeometry.intToEuclidean d (-v), ⟨-v, (hneg_mem v).mpr hv, rfl⟩,
      by rw [map_neg, neg_neg]⟩

/-- The standard cross-polytope is contained in the type-$C$ root polytope:
`AlgebraicGeometry.crossPolytope d ⊆ typeCRootPolytope d`. -/
theorem crossPolytope_subset_typeCRootPolytope (d : ℕ) :
    AlgebraicGeometry.crossPolytope d ⊆ typeCRootPolytope d := by
  rw [AlgebraicGeometry.crossPolytope_def, typeCRootPolytope_def,
    AlgebraicGeometry.latticePolytope_def, AlgebraicGeometry.latticePolytope_def]
  refine convexHull_mono ?_
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨v, ?_, rfl⟩
  rw [Finset.mem_coe, mem_typeCRootIntSet_iff]
  rcases AlgebraicGeometry.mem_crossPolytopeIntVertices_iff.mp (Finset.mem_coe.mp hv) with
      ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨i, Or.inl rfl⟩
  · refine Or.inl ⟨i, Or.inr ?_⟩
    rw [← Pi.single_neg]

/-- For `1 ≤ d`, the origin `0` lies in the interior of `typeCRootPolytope d`. -/
theorem zero_mem_interior_typeCRootPolytope {d : ℕ} (hd : 1 ≤ d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (typeCRootPolytope d) :=
  interior_mono (crossPolytope_subset_typeCRootPolytope d)
    (AlgebraicGeometry.isReflexivePolytope_crossPolytope hd).zero_mem_interior

/-- For `1 ≤ d`, the type-$C$ root polytope $C_d$ has affine dimension `d`. -/
theorem affineDim_typeCRootPolytope {d : ℕ} (hd : 1 ≤ d) :
    affineDim (WithLp.ofLp '' typeCRootPolytope d) = d :=
  affineDim_image_ofLp_of_nonempty_interior ⟨0, zero_mem_interior_typeCRootPolytope hd⟩

end TypeCRootPolytope

/-! ### Dual polytope `C_d^*` and its inequality characterizations -/

section TypeCDualRootPolytope

private lemma fin_eq_last_of_not_add_one_lt {d : ℕ} (hd : 1 ≤ d) {i : Fin d}
    (hi : ¬ i.val + 1 < d) : i = ⟨d - 1, by omega⟩ :=
  Fin.ext (show i.val = d - 1 by have := i.isLt; omega)

private lemma inner_intToEuclidean_single_one {d : ℕ} (i : Fin d)
    (α : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (AlgebraicGeometry.intToEuclidean d (Pi.single i (1 : ℤ))) α = α i := by
  rw [PiLp.inner_apply]
  have hterm : ∀ l : Fin d,
      inner ℝ ((AlgebraicGeometry.intToEuclidean d (Pi.single i (1 : ℤ))) l) (α l) =
        if l = i then α i else 0 := fun l ↦ by
    rw [AlgebraicGeometry.intToEuclidean_apply, RCLike.inner_apply, conj_trivial]
    split_ifs with hli
    · subst hli; simp
    · simp [Pi.single_eq_of_ne hli]
  simp_rw [hterm]
  simp [Finset.sum_ite_eq']

private lemma inner_intToEuclidean_segment {d : ℕ} (i j : Fin d)
    (α : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (AlgebraicGeometry.intToEuclidean d
        (fun l ↦ if i ≤ l ∧ l ≤ j then (1 : ℤ) else 0)) α =
      ∑ l ∈ Finset.Icc i j, α l := by
  rw [PiLp.inner_apply]
  have hterm : ∀ l : Fin d,
      inner ℝ ((AlgebraicGeometry.intToEuclidean d
          (fun l ↦ if i ≤ l ∧ l ≤ j then (1 : ℤ) else 0)) l) (α l) =
        if i ≤ l ∧ l ≤ j then α l else 0 := fun l ↦ by
    rw [AlgebraicGeometry.intToEuclidean_apply, RCLike.inner_apply, conj_trivial]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter]
  congr 1
  ext l
  simp

private lemma ico_eq_insert_succ {d : ℕ} (hd : 1 ≤ d) {i : Fin d} (hi : i.val + 1 < d) :
    Finset.Ico i ⟨d - 1, by omega⟩ =
      insert i (Finset.Ico ⟨i.val + 1, by omega⟩ ⟨d - 1, by omega⟩) := by
  ext l
  simp only [Finset.mem_Ico, Finset.mem_insert, Fin.ext_iff, Fin.le_def, Fin.lt_def]
  omega

private lemma two_mul_sum_Icc_eq_sub {d : ℕ} (hd : 1 ≤ d) (α : Fin d → ℝ) {i j : Fin d}
    (hij : i ≤ j) (hj : j.val + 1 < d) :
    2 * (∑ l ∈ Finset.Icc i j, α l) =
      (2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, α l) + α ⟨d - 1, by omega⟩) -
        (2 * (∑ l ∈ Finset.Ico ⟨j.val + 1, by omega⟩ ⟨d - 1, by omega⟩, α l) +
          α ⟨d - 1, by omega⟩) := by
  let m : Fin d := ⟨d - 1, by omega⟩
  let j' : Fin d := ⟨j.val + 1, by omega⟩
  have hsplit : Finset.Ico i m = Finset.Icc i j ∪ Finset.Ico j' m := by
    ext l
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Fin.le_def, Fin.lt_def, m, j']
    omega
  have hdisj : Disjoint (Finset.Icc i j) (Finset.Ico j' m) := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_Icc, Fin.le_def] at hl1
    simp only [Finset.mem_Ico, Fin.le_def, j'] at hl2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  ring

/-- The dual polytope $C_d^*$ of the type-$C$ root polytope $C_d$, defined as the upper one-sided
polar `InnerProductSpace.oneSidedPolar (typeCRootPolytope d)`. -/
noncomputable def typeCDualRootPolytope (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  InnerProductSpace.oneSidedPolar (typeCRootPolytope d)

/-- Definitional characterization of `typeCDualRootPolytope`. -/
theorem typeCDualRootPolytope_def (d : ℕ) :
    typeCDualRootPolytope d = InnerProductSpace.oneSidedPolar (typeCRootPolytope d) := rfl

private lemma mem_typeCDualRootPolytope_iff_intSet {d : ℕ}
    {α : EuclideanSpace ℝ (Fin d)} :
    α ∈ typeCDualRootPolytope d ↔
      ∀ v ∈ typeCRootIntSet d, inner ℝ (AlgebraicGeometry.intToEuclidean d v) α ≤ 1 := by
  rw [typeCDualRootPolytope_def, typeCRootPolytope_def, AlgebraicGeometry.latticePolytope_def,
    InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.mem_oneSidedPolar]
  simp only [Set.mem_image, Finset.mem_coe, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Characterization of membership in $C_d^*$ (`typeCDualRootPolytope d`) by the three defining
absolute-value inequality families for `1 ≤ d`. -/
theorem mem_typeCDualRootPolytope_iff {d : ℕ} (hd : 1 ≤ d) {α : EuclideanSpace ℝ (Fin d)} :
    α ∈ typeCDualRootPolytope d ↔
      (∀ i : Fin d, |α i| ≤ 1) ∧
      (∀ i j : Fin d, i < j → j.val + 1 < d → |∑ l ∈ Finset.Icc i j, α l| ≤ 1) ∧
      (∀ i : Fin d, i.val + 1 < d →
        |2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, α l) + α ⟨d - 1, by omega⟩| ≤ 1) := by
  rw [mem_typeCDualRootPolytope_iff_intSet]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i j hij hj ↦ ?_, fun i hi ↦ ?_⟩
    · have hp := h (Pi.single i (1 : ℤ)) (mem_typeCRootIntSet_iff.mpr (Or.inl ⟨i, Or.inl rfl⟩))
      have hm := h (-Pi.single i (1 : ℤ)) (mem_typeCRootIntSet_iff.mpr (Or.inl ⟨i, Or.inr rfl⟩))
      rw [inner_intToEuclidean_single_one] at hp
      rw [map_neg, inner_neg_left, inner_intToEuclidean_single_one] at hm
      exact abs_le.mpr ⟨by linarith, hp⟩
    · let s : Fin d → ℤ := fun l ↦ if i ≤ l ∧ l ≤ j then (1 : ℤ) else 0
      have hp := h s (mem_typeCRootIntSet_iff.mpr (Or.inr (Or.inl ⟨i, j, hij, hj, Or.inl rfl⟩)))
      have hm := h (-s) (mem_typeCRootIntSet_iff.mpr (Or.inr (Or.inl ⟨i, j, hij, hj, Or.inr rfl⟩)))
      rw [inner_intToEuclidean_segment] at hp
      rw [map_neg, inner_neg_left, inner_intToEuclidean_segment] at hm
      exact abs_le.mpr ⟨by linarith, hp⟩
    · have hp :=
        h (typeCLongRootVec i) (mem_typeCRootIntSet_iff.mpr (Or.inr (Or.inr ⟨i, hi, Or.inl rfl⟩)))
      have hm :=
        h (-typeCLongRootVec i) (mem_typeCRootIntSet_iff.mpr (Or.inr (Or.inr ⟨i, hi, Or.inr rfl⟩)))
      rw [inner_intToEuclidean_typeCLongRootVec hd hi] at hp
      rw [map_neg, inner_neg_left, inner_intToEuclidean_typeCLongRootVec hd hi] at hm
      exact abs_le.mpr ⟨by linarith, hp⟩
  · rintro ⟨h1, h2, h3⟩ v hv
    rcases mem_typeCRootIntSet_iff.mp hv with
        ⟨i, rfl | rfl⟩ | ⟨i, j, hij, hj, rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩
    · rw [inner_intToEuclidean_single_one]; exact (abs_le.mp (h1 i)).2
    · rw [map_neg, inner_neg_left, inner_intToEuclidean_single_one]
      linarith [(abs_le.mp (h1 i)).1]
    · rw [inner_intToEuclidean_segment]; exact (abs_le.mp (h2 i j hij hj)).2
    · rw [map_neg, inner_neg_left, inner_intToEuclidean_segment]
      linarith [(abs_le.mp (h2 i j hij hj)).1]
    · rw [inner_intToEuclidean_typeCLongRootVec hd hi]; exact (abs_le.mp (h3 i hi)).2
    · rw [map_neg, inner_neg_left, inner_intToEuclidean_typeCLongRootVec hd hi]
      linarith [(abs_le.mp (h3 i hi)).1]

/-- Reduced facet characterization of $C_d^*$ (`typeCDualRootPolytope d`) for `1 ≤ d`: only
$|\alpha_{d-1}| \le 1$ and the $2(\alpha_i + \cdots + \alpha_{d-2}) + \alpha_{d-1}$ family are
needed. -/
theorem mem_typeCDualRootPolytope_iff_reduced {d : ℕ} (hd : 1 ≤ d)
    {α : EuclideanSpace ℝ (Fin d)} :
    α ∈ typeCDualRootPolytope d ↔
      |α ⟨d - 1, by omega⟩| ≤ 1 ∧
      ∀ i : Fin d, i.val + 1 < d →
        |2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, α l) + α ⟨d - 1, by omega⟩| ≤ 1 := by
  rw [mem_typeCDualRootPolytope_iff hd]
  refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1 _, h3⟩, fun ⟨hm, hlong⟩ ↦ ?_⟩
  have hpair : ∀ (i j : Fin d), i ≤ j → j.val + 1 < d →
      |∑ l ∈ Finset.Icc i j, α l| ≤ 1 := by
    intro i j hij hj
    let m : Fin d := ⟨d - 1, by omega⟩
    let j' : Fin d := ⟨j.val + 1, by omega⟩
    have hi : i.val + 1 < d := by
      have hij' : i.val ≤ j.val := hij
      omega
    have hu_i : |2 * (∑ l ∈ Finset.Ico i m, α l) + α m| ≤ 1 := hlong i hi
    have hu_j' : |2 * (∑ l ∈ Finset.Ico j' m, α l) + α m| ≤ 1 := by
      by_cases hj'lt : j'.val + 1 < d
      · exact hlong j' hj'lt
      · have hj'_val : j'.val = j.val + 1 := rfl
        have hm_val : m.val = d - 1 := rfl
        have hj'eq : j' = m := Fin.ext (by omega)
        rw [hj'eq, Finset.Ico_self, Finset.sum_empty, mul_zero, zero_add]
        exact hm
    have hdiff := two_mul_sum_Icc_eq_sub hd α hij hj
    have h2le : |2 * (∑ l ∈ Finset.Icc i j, α l)| ≤ 2 := by
      rw [hdiff]
      exact (abs_sub _ _).trans (by linarith [hu_i, hu_j'])
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2le
    linarith
  refine ⟨fun i ↦ ?_, fun i j hij hj ↦ hpair i j hij.le hj, hlong⟩
  by_cases hi : i.val + 1 < d
  · simpa using hpair i i le_rfl hi
  · rwa [fin_eq_last_of_not_add_one_lt hd hi]

end TypeCDualRootPolytope

/-! ### Lattice polytope structure and reflexivity of `C_d` and `C_d^*` -/

section Reflexivity

private def cDualVertex {d : ℕ} (σ : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ if h : i.val + 1 < d then (σ i - σ ⟨i.val + 1, by omega⟩) / 2 else σ i

private noncomputable def cDualLinMap {d : ℕ} :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun u := WithLp.toLp 2 fun i ↦
    if h : i.val + 1 < d then (u i - u ⟨i.val + 1, by omega⟩) / 2 else u i
  map_add' u v := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' r u := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private noncomputable def cDualInvLinMap {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun α := WithLp.toLp 2 fun i ↦
    2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, α l) + α ⟨d - 1, by omega⟩
  map_add' α β := by
    ext i
    simp only [PiLp.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' r α := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

private lemma cDualLinMap_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cDualLinMap u i =
      if h : i.val + 1 < d then (u i - u ⟨i.val + 1, by omega⟩) / 2 else u i := rfl

private lemma cDualInvLinMap_apply {d : ℕ} (hd : 1 ≤ d) (α : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    cDualInvLinMap hd α i =
      2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, α l) + α ⟨d - 1, by omega⟩ := rfl

private lemma cDualLinMap_cDualInvLinMap {d : ℕ} (hd : 1 ≤ d)
    (α : EuclideanSpace ℝ (Fin d)) : cDualLinMap (cDualInvLinMap hd α) = α := by
  ext i
  rw [cDualLinMap_apply]
  split_ifs with hi
  · rw [cDualInvLinMap_apply, cDualInvLinMap_apply, ico_eq_insert_succ hd hi]
    have hnotin : i ∉ Finset.Ico ⟨i.val + 1, by omega⟩ ⟨d - 1, by omega⟩ := by
      simp [Fin.le_def]
    rw [Finset.sum_insert hnotin]
    ring
  · rw [fin_eq_last_of_not_add_one_lt hd hi, cDualInvLinMap_apply, Finset.Ico_self,
      Finset.sum_empty, mul_zero, zero_add]

private lemma cDualInvLinMap_cDualLinMap {d : ℕ} (hd : 1 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) : cDualInvLinMap hd (cDualLinMap u) = u := by
  have hdown : ∀ k : ℕ, k ≤ d - 1 →
      cDualInvLinMap hd (cDualLinMap u) ⟨d - 1 - k, by omega⟩ = u ⟨d - 1 - k, by omega⟩ := by
    intro k hk
    induction k with
    | zero =>
      have hnot : ¬ ((⟨d - 1, by omega⟩ : Fin d).val + 1 < d) := by
        change ¬ (d - 1 + 1 < d); omega
      rw [cDualInvLinMap_apply, show (⟨d - 1 - 0, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ from
          Fin.ext rfl, Finset.Ico_self, Finset.sum_empty, mul_zero, zero_add,
        cDualLinMap_apply]
      simp [hnot]
    | succ k ih =>
      let i : Fin d := ⟨d - 1 - (k + 1), by omega⟩
      let i' : Fin d := ⟨d - 1 - k, by omega⟩
      have hi_lt : i.val + 1 < d := by dsimp [i]; omega
      have hisucc : (⟨i.val + 1, by omega⟩ : Fin d) = i' := Fin.ext (by dsimp [i, i']; omega)
      have hnotin : i ∉ Finset.Ico i' ⟨d - 1, by omega⟩ := by
        simp only [Finset.mem_Ico, Fin.le_def, i, i']
        omega
      have hsplit : Finset.Ico i ⟨d - 1, by omega⟩ = insert i (Finset.Ico i' ⟨d - 1, by omega⟩) :=
        (ico_eq_insert_succ hd hi_lt).trans (by rw [hisucc])
      have hi' := ih (by omega)
      rw [cDualInvLinMap_apply] at hi' ⊢
      change 2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, cDualLinMap u l) +
          cDualLinMap u ⟨d - 1, by omega⟩ = u i
      rw [hsplit, Finset.sum_insert hnotin, mul_add, add_assoc, hi']
      rw [cDualLinMap_apply, dite_eq_left_of_eq_true (eq_true hi_lt), hisucc]
      ring
  ext i
  have hi_lt := i.isLt
  have hieq : (⟨d - 1 - (d - 1 - i.val), by omega⟩ : Fin d) = i :=
    Fin.ext (show d - 1 - (d - 1 - i.val) = i.val by omega)
  rw [← hieq]
  exact hdown (d - 1 - i.val) (by omega)

private noncomputable def cDualEquiv {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap := cDualInvLinMap hd
  invFun := cDualLinMap
  left_inv := cDualLinMap_cDualInvLinMap hd
  right_inv := cDualInvLinMap_cDualLinMap hd

private lemma cDualInvLinMap_mem_hypercube_iff {d : ℕ} (hd : 1 ≤ d)
    (α : EuclideanSpace ℝ (Fin d)) :
    cDualInvLinMap hd α ∈ AlgebraicGeometry.hypercubePolytope d ↔
      α ∈ typeCDualRootPolytope d := by
  rw [AlgebraicGeometry.mem_hypercubePolytope_iff, mem_typeCDualRootPolytope_iff_reduced hd]
  constructor
  · intro h
    have hm := h ⟨d - 1, by omega⟩
    rw [cDualInvLinMap_apply, Finset.Ico_self, Finset.sum_empty, mul_zero, zero_add] at hm
    refine ⟨abs_le.mpr hm, fun i hi ↦ ?_⟩
    simpa only [cDualInvLinMap_apply] using abs_le.mpr (h i)
  · rintro ⟨hm, hlong⟩ i
    rw [cDualInvLinMap_apply]
    by_cases hi : i.val + 1 < d
    · exact abs_le.mp (hlong i hi)
    · rw [fin_eq_last_of_not_add_one_lt hd hi, Finset.Ico_self, Finset.sum_empty, mul_zero,
        zero_add]
      exact abs_le.mp hm

private lemma cDualLinMap_intToEuclidean_hypercubeVertex {d : ℕ} {σ : Fin d → ℤ}
    (hσ : σ ∈ AlgebraicGeometry.hypercubeVertices d) :
    cDualLinMap (AlgebraicGeometry.intToEuclidean d σ) =
      AlgebraicGeometry.intToEuclidean d (cDualVertex σ) := by
  ext i
  rw [cDualLinMap_apply, AlgebraicGeometry.intToEuclidean_apply]
  dsimp [cDualVertex]
  split_ifs with hi
  · have h1 := AlgebraicGeometry.mem_hypercubeVertices_iff.mp hσ i
    have h2 := AlgebraicGeometry.mem_hypercubeVertices_iff.mp hσ ⟨i.val + 1, by omega⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    norm_num
  · rfl

/-- For `1 ≤ d`, the dual polytope $C_d^*$ (`typeCDualRootPolytope d`) is a lattice polytope,
realized as the linear image of the `d`-dimensional hypercube under `u ↦ ((u_i - u_{i+1})/2)`
with last coordinate `u_{d-1}`. -/
theorem isLatticePolytope_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d) :
    AlgebraicGeometry.IsLatticePolytope (typeCDualRootPolytope d) := by
  refine AlgebraicGeometry.isLatticePolytope_iff.mpr
    ⟨(AlgebraicGeometry.hypercubeVertices d).image cDualVertex, ?_⟩
  have himg_poly : typeCDualRootPolytope d =
      cDualLinMap '' AlgebraicGeometry.hypercubePolytope d := by
    ext α
    rw [Set.mem_image]
    constructor
    · intro hα
      exact ⟨cDualInvLinMap hd α, (cDualInvLinMap_mem_hypercube_iff hd α).mpr hα,
        cDualLinMap_cDualInvLinMap hd α⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← cDualInvLinMap_mem_hypercube_iff hd (cDualLinMap u), cDualInvLinMap_cDualLinMap hd u]
      exact hu
  have himg_verts :
      cDualLinMap '' (AlgebraicGeometry.intToEuclidean d ''
          (AlgebraicGeometry.hypercubeVertices d : Set (Fin d → ℤ))) =
        AlgebraicGeometry.intToEuclidean d ''
          (((AlgebraicGeometry.hypercubeVertices d).image cDualVertex : Finset (Fin d → ℤ)) :
            Set (Fin d → ℤ)) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨cDualVertex σ, ⟨σ, hσ, rfl⟩, (cDualLinMap_intToEuclidean_hypercubeVertex hσ).symm⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨AlgebraicGeometry.intToEuclidean d σ, ⟨σ, hσ, rfl⟩,
        cDualLinMap_intToEuclidean_hypercubeVertex hσ⟩
  rw [himg_poly, AlgebraicGeometry.hypercubePolytope_def, AlgebraicGeometry.latticePolytope_def,
    AlgebraicGeometry.latticePolytope_def, cDualLinMap.image_convexHull, himg_verts]

/-- For `1 ≤ d`, the type-$C$ root polytope $C_d$ (`typeCRootPolytope d`) is reflexive. -/
theorem isReflexivePolytope_typeCRootPolytope {d : ℕ} (hd : 1 ≤ d) :
    AlgebraicGeometry.IsReflexivePolytope (typeCRootPolytope d) :=
  isReflexivePolytope_iff_oneSidedPolar.mpr
    ⟨isLatticePolytope_typeCRootPolytope d, zero_mem_interior_typeCRootPolytope hd,
      typeCDualRootPolytope_def d ▸ isLatticePolytope_typeCDualRootPolytope hd⟩

/-- For `1 ≤ d`, the dual type-$C$ root polytope $C_d^*$ (`typeCDualRootPolytope d`) is
reflexive. -/
theorem isReflexivePolytope_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d) :
    AlgebraicGeometry.IsReflexivePolytope (typeCDualRootPolytope d) := by
  rw [typeCDualRootPolytope_def]
  exact isReflexivePolytope_oneSidedPolar (isReflexivePolytope_typeCRootPolytope hd)

/-- For `1 ≤ d`, the dual type-$C$ root polytope $C_d^*$ has affine dimension `d`. -/
theorem affineDim_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d) :
    affineDim (WithLp.ofLp '' typeCDualRootPolytope d) = d :=
  affineDim_image_ofLp_of_nonempty_interior
    ⟨0, (isReflexivePolytope_typeCDualRootPolytope hd).zero_mem_interior⟩

end Reflexivity

/-! ### Dilation and boundary characterizations of `C_d^*` -/

section DilationAndBoundary

private lemma int_abs_le_cast_nat {x : ℤ} {k : ℕ} (hk : 1 ≤ k) :
    |(x : ℝ) / (k : ℝ)| ≤ 1 ↔ |x| ≤ (k : ℤ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [abs_div, Nat.abs_cast, div_le_one hk_pos]
  norm_cast

private lemma sum_int_div_eq {ι : Type*} (s : Finset ι) (z : ι → ℤ) (k : ℝ) :
    (∑ l ∈ s, (z l : ℝ) / k) = ((∑ l ∈ s, z l : ℤ) : ℝ) / k := by
  rw [← Finset.sum_div]
  push_cast
  rfl

/-- Characterization of integer lattice points in the `k`-th dilation $k C_d^*$ for all `k : ℕ`
and `1 ≤ d`, via the three defining integer inequality families. -/
theorem intToEuclidean_mem_smul_typeCDualRootPolytope_iff {d k : ℕ} (hd : 1 ≤ d)
    {z : Fin d → ℤ} :
    AlgebraicGeometry.intToEuclidean d z ∈ (k : ℝ) • typeCDualRootPolytope d ↔
      (∀ i : Fin d, |z i| ≤ (k : ℤ)) ∧
      (∀ i j : Fin d, i < j → j.val + 1 < d → |∑ l ∈ Finset.Icc i j, z l| ≤ (k : ℤ)) ∧
      (∀ i : Fin d, i.val + 1 < d →
        |2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l) + z ⟨d - 1, by omega⟩| ≤ (k : ℤ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, Set.mem_smul_set, zero_smul]
    have h0mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ typeCDualRootPolytope d :=
      (isReflexivePolytope_typeCDualRootPolytope hd).zero_mem
    constructor
    · rintro ⟨_, _, h0⟩
      have hz : z = 0 := AlgebraicGeometry.intToEuclidean_eq_zero_iff.mp h0.symm
      subst hz
      simp
    · rintro ⟨h1, _, _⟩
      refine ⟨0, h0mem, ?_⟩
      symm
      rw [AlgebraicGeometry.intToEuclidean_eq_zero_iff]
      ext i
      have hi := abs_nonpos_iff.mp (h1 i)
      simpa using hi
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk_ne, mem_typeCDualRootPolytope_iff hd]
    have hcoord : ∀ l : Fin d, ((k : ℝ)⁻¹ • AlgebraicGeometry.intToEuclidean d z) l =
        (z l : ℝ) / (k : ℝ) := fun l ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply, inv_mul_eq_div]
    simp_rw [hcoord, sum_int_div_eq]
    refine and_congr (forall_congr' fun i ↦ int_abs_le_cast_nat hk) (and_congr ?_ ?_)
    · refine forall₄_congr fun i j _ _ ↦ int_abs_le_cast_nat hk
    · refine forall₂_congr fun i _ ↦ ?_
      have hcomb : 2 * (((∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l : ℤ) : ℝ) / (k : ℝ)) +
          (z ⟨d - 1, by omega⟩ : ℝ) / (k : ℝ) =
          (((2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l) +
            z ⟨d - 1, by omega⟩ : ℤ) : ℝ) / (k : ℝ)) := by
        push_cast; ring
      rw [hcomb]
      exact int_abs_le_cast_nat hk

/-- Reduced characterization of integer lattice points in $k C_d^*$ for all `k : ℕ` and
`1 ≤ d`. -/
theorem intToEuclidean_mem_smul_typeCDualRootPolytope_iff_reduced {d k : ℕ} (hd : 1 ≤ d)
    {z : Fin d → ℤ} :
    AlgebraicGeometry.intToEuclidean d z ∈ (k : ℝ) • typeCDualRootPolytope d ↔
      |z ⟨d - 1, by omega⟩| ≤ (k : ℤ) ∧
      ∀ i : Fin d, i.val + 1 < d →
        |2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l) + z ⟨d - 1, by omega⟩| ≤ (k : ℤ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ typeCDualRootPolytope d :=
      (isReflexivePolytope_typeCDualRootPolytope hd).zero_mem
    simp only [Nat.cast_zero, Set.mem_smul_set, zero_smul]
    constructor
    · rintro ⟨_, _, h0⟩
      have hz : z = 0 := AlgebraicGeometry.intToEuclidean_eq_zero_iff.mp h0.symm
      subst hz
      simp
    · rintro ⟨hm, hlong⟩
      have hmz : z ⟨d - 1, by omega⟩ = 0 := abs_nonpos_iff.mp hm
      have hz0 : z = 0 := by
        have hdown : ∀ n : ℕ, n ≤ d - 1 → z ⟨d - 1 - n, by omega⟩ = 0 := by
          intro n
          induction n using Nat.strong_induction_on with
          | ind n ih =>
            intro hn
            rcases Nat.eq_zero_or_pos n with rfl | hn_pos
            · simpa using hmz
            · let i : Fin d := ⟨d - 1 - n, by omega⟩
              have hi_lt : i.val + 1 < d := by dsimp [i]; omega
              have hli := abs_nonpos_iff.mp (hlong i hi_lt)
              have hsum0 : ∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l = 0 := by omega
              have hsplit : Finset.Ico i ⟨d - 1, by omega⟩ =
                  insert i (Finset.Ico ⟨i.val + 1, by omega⟩ ⟨d - 1, by omega⟩) :=
                ico_eq_insert_succ hd hi_lt
              have hnotin : i ∉ Finset.Ico ⟨i.val + 1, by omega⟩ ⟨d - 1, by omega⟩ := by
                simp [Fin.le_def]
              have hrest :
                  ∑ l ∈ Finset.Ico ⟨i.val + 1, by omega⟩ ⟨d - 1, by omega⟩, z l = 0 := by
                refine Finset.sum_eq_zero fun l hl ↦ ?_
                simp only [Finset.mem_Ico, Fin.le_def, Fin.lt_def, i] at hl
                let m := d - 1 - l.val
                have hl_lt := l.isLt
                have hlm : (⟨d - 1 - m, by omega⟩ : Fin d) = l :=
                  Fin.ext (show d - 1 - m = l.val by dsimp [m]; omega)
                rw [← hlm]
                exact ih m (by dsimp [m]; omega) (by dsimp [m]; omega)
              rw [hsplit, Finset.sum_insert hnotin, hrest, add_zero] at hsum0
              exact hsum0
        ext i
        have hi_lt := i.isLt
        have hieq : (⟨d - 1 - (d - 1 - i.val), by omega⟩ : Fin d) = i :=
          Fin.ext (show d - 1 - (d - 1 - i.val) = i.val by omega)
        rw [← hieq]
        exact hdown (d - 1 - i.val) (by omega)
      subst hz0
      exact ⟨0, hzero, by rw [map_zero]⟩
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk_ne, mem_typeCDualRootPolytope_iff_reduced hd]
    have hcoord : ∀ l : Fin d, ((k : ℝ)⁻¹ • AlgebraicGeometry.intToEuclidean d z) l =
        (z l : ℝ) / (k : ℝ) := fun l ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply, inv_mul_eq_div]
    simp_rw [hcoord, sum_int_div_eq]
    refine and_congr (int_abs_le_cast_nat hk) (forall₂_congr fun i _ ↦ ?_)
    have hcomb : 2 * (((∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l : ℤ) : ℝ) / (k : ℝ)) +
        (z ⟨d - 1, by omega⟩ : ℝ) / (k : ℝ) =
        (((2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l) +
          z ⟨d - 1, by omega⟩ : ℤ) : ℝ) / (k : ℝ)) := by
      push_cast; ring
    rw [hcomb]
    exact int_abs_le_cast_nat hk

private lemma mem_interior_hypercubePolytope_iff {d : ℕ} (hd : 1 ≤ d)
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ interior (AlgebraicGeometry.hypercubePolytope d) ↔ ∀ i : Fin d, |y i| < 1 := by
  constructor
  · intro hy i
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    let e : EuclideanSpace ℝ (Fin d) := AlgebraicGeometry.intToEuclidean d (Pi.single i (1 : ℤ))
    have he_norm : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_intToEuclidean_single_one,
          AlgebraicGeometry.intToEuclidean_apply, Pi.single_eq_same, Int.cast_one]
      nlinarith [norm_nonneg e]
    have hpos_mem : y + (r / 2) • e ∈ AlgebraicGeometry.hypercubePolytope d := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), he_norm, mul_one]
      exact half_lt_self hr
    have hneg_mem : y - (r / 2) • e ∈ AlgebraicGeometry.hypercubePolytope d := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), he_norm, mul_one]
      exact half_lt_self hr
    have hle := (AlgebraicGeometry.mem_hypercubePolytope_iff.mp hpos_mem i).2
    have hge := (AlgebraicGeometry.mem_hypercubePolytope_iff.mp hneg_mem i).1
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      AlgebraicGeometry.intToEuclidean_apply, Pi.single_eq_same, Int.cast_one, mul_one, e]
      at hle hge
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro hy
    let i₀ : Fin d := ⟨0, hd⟩
    let r : ℝ := (Finset.univ : Finset (Fin d)).inf' ⟨i₀, Finset.mem_univ i₀⟩ fun i ↦ 1 - |y i|
    have hr_pos : 0 < r :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ sub_pos.mpr (hy i)
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr_pos, fun z hz ↦ ?_⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    refine AlgebraicGeometry.mem_hypercubePolytope_iff.mpr fun i ↦ ?_
    have hzi : |z i - y i| ≤ ‖z - y‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (z - y) i
    have hri : r ≤ 1 - |y i| := Finset.inf'_le _ (Finset.mem_univ i)
    have habs : |z i| < 1 := by
      calc
        |z i| = |(z i - y i) + y i| := by ring_nf
        _ ≤ |z i - y i| + |y i| := abs_add_le _ _
        _ < r + |y i| := by linarith [hzi.trans_lt hz]
        _ ≤ 1 := by linarith
    exact abs_le.mp habs.le

private lemma mem_interior_typeCDualRootPolytope_iff_reduced {d : ℕ} (hd : 1 ≤ d)
    {β : EuclideanSpace ℝ (Fin d)} :
    β ∈ interior (typeCDualRootPolytope d) ↔
      |β ⟨d - 1, by omega⟩| < 1 ∧
      ∀ i : Fin d, i.val + 1 < d →
        |2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, β l) + β ⟨d - 1, by omega⟩| < 1 := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (cDualEquiv hd).toContinuousLinearEquiv
  have hpre : typeCDualRootPolytope d =
      e.toHomeomorph ⁻¹' AlgebraicGeometry.hypercubePolytope d := by
    ext γ
    change γ ∈ typeCDualRootPolytope d ↔
      cDualInvLinMap hd γ ∈ AlgebraicGeometry.hypercubePolytope d
    exact (cDualInvLinMap_mem_hypercube_iff hd γ).symm
  rw [hpre, ← e.toHomeomorph.preimage_interior, Set.mem_preimage,
    mem_interior_hypercubePolytope_iff hd]
  change (∀ i : Fin d, |cDualInvLinMap hd β i| < 1) ↔ _
  constructor
  · intro h
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simpa [cDualInvLinMap_apply] using h ⟨d - 1, by omega⟩
    · simpa [cDualInvLinMap_apply] using h i
  · rintro ⟨hm, hlong⟩ i
    rw [cDualInvLinMap_apply]
    by_cases hi : i.val + 1 < d
    · exact hlong i hi
    · rwa [fin_eq_last_of_not_add_one_lt hd hi, Finset.Ico_self, Finset.sum_empty, mul_zero,
        zero_add]

/-- Reduced characterization of `α ∈ (k : ℝ) • frontier (typeCDualRootPolytope d)` for `1 ≤ d`
and `1 ≤ k`. -/
theorem mem_smul_frontier_typeCDualRootPolytope_iff_reduced {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {α : EuclideanSpace ℝ (Fin d)} :
    α ∈ (k : ℝ) • frontier (typeCDualRootPolytope d) ↔
      (|α ⟨d - 1, by omega⟩| ≤ (k : ℝ) ∧
        ∀ i : Fin d, i.val + 1 < d →
          |2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, α l) + α ⟨d - 1, by omega⟩| ≤ (k : ℝ)) ∧
      (|α ⟨d - 1, by omega⟩| = (k : ℝ) ∨
        ∃ i : Fin d, i.val + 1 < d ∧
          |2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, α l) + α ⟨d - 1, by omega⟩| = (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk_ne,
    (isReflexivePolytope_typeCDualRootPolytope hd).isClosed.frontier_eq, Set.mem_sdiff,
    mem_typeCDualRootPolytope_iff_reduced hd, mem_interior_typeCDualRootPolytope_iff_reduced hd]
  have hcoord : ∀ l : Fin d, ((k : ℝ)⁻¹ • α) l = α l / (k : ℝ) := fun l ↦ by
    rw [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
  have hsum : ∀ i : Fin d,
      (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, ((k : ℝ)⁻¹ • α) l) =
        (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, α l) / (k : ℝ) := fun i ↦ by
    simp_rw [hcoord, ← Finset.sum_div]
  have hcomb : ∀ i : Fin d,
      2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, ((k : ℝ)⁻¹ • α) l) +
          ((k : ℝ)⁻¹ • α) ⟨d - 1, by omega⟩ =
        (2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, α l) + α ⟨d - 1, by omega⟩) / (k : ℝ) :=
    fun i ↦ by rw [hsum, hcoord]; ring
  have hle_k : ∀ x : ℝ, |x / (k : ℝ)| ≤ 1 ↔ |x| ≤ (k : ℝ) := fun x ↦ by
    rw [abs_div, abs_of_pos hk_pos, div_le_one hk_pos]
  have hlt_k : ∀ x : ℝ, |x / (k : ℝ)| < 1 ↔ |x| < (k : ℝ) := fun x ↦ by
    rw [abs_div, abs_of_pos hk_pos, div_lt_one hk_pos]
  simp_rw [hcomb, hcoord, hle_k, hlt_k]
  constructor
  · rintro ⟨⟨hm_le, hlong_le⟩, hnint⟩
    refine ⟨⟨hm_le, hlong_le⟩, ?_⟩
    by_cases hm_eq : |α ⟨d - 1, by omega⟩| = (k : ℝ)
    · exact Or.inl hm_eq
    · refine Or.inr ?_
      have hm_lt : |α ⟨d - 1, by omega⟩| < (k : ℝ) := lt_of_le_of_ne hm_le hm_eq
      by_contra hnone
      push Not at hnone
      refine hnint ⟨hm_lt, fun i hi ↦ lt_of_le_of_ne (hlong_le i hi) (hnone i hi)⟩
  · rintro ⟨⟨hm_le, hlong_le⟩, hm_eq | ⟨i, hi, hi_eq⟩⟩
    · refine ⟨⟨hm_le, hlong_le⟩, fun hlt ↦ (lt_irrefl (k : ℝ)) ?_⟩
      calc (k : ℝ) = |α ⟨d - 1, by omega⟩| := hm_eq.symm
        _ < (k : ℝ) := hlt.1
    · refine ⟨⟨hm_le, hlong_le⟩, fun hlt ↦ (lt_irrefl (k : ℝ)) ?_⟩
      calc (k : ℝ) = |2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, α l) +
            α ⟨d - 1, by omega⟩| := hi_eq.symm
        _ < (k : ℝ) := hlt.2 i hi

/-- Reduced characterization of integral lattice points on $k \partial C_d^*$ for `1 ≤ d` and
`1 ≤ k`. -/
theorem mem_frontierLatticeSet_typeCDualRootPolytope_iff_reduced {d k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) {z : Fin d → ℤ} :
    z ∈ frontierLatticeSet (typeCDualRootPolytope d) k ↔
      (|z ⟨d - 1, by omega⟩| ≤ (k : ℤ) ∧
        ∀ i : Fin d, i.val + 1 < d →
          |2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l) + z ⟨d - 1, by omega⟩| ≤ (k : ℤ)) ∧
      (|z ⟨d - 1, by omega⟩| = (k : ℤ) ∨
        ∃ i : Fin d, i.val + 1 < d ∧
          |2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l) + z ⟨d - 1, by omega⟩| = (k : ℤ)) := by
  rw [mem_frontierLatticeSet_iff, mem_smul_frontier_typeCDualRootPolytope_iff_reduced hd hk]
  have hcast_sum : ∀ i : Fin d,
      2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, AlgebraicGeometry.intToEuclidean d z l) +
          AlgebraicGeometry.intToEuclidean d z ⟨d - 1, by omega⟩ =
        ((2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l) + z ⟨d - 1, by omega⟩ : ℤ) : ℝ) := by
    intro i
    simp only [AlgebraicGeometry.intToEuclidean_apply]
    push_cast
    rfl
  simp_rw [hcast_sum, AlgebraicGeometry.intToEuclidean_apply, ← Int.cast_abs]
  norm_cast

/-- Characterization of integral lattice points on $k \partial C_d^*$ for `1 ≤ d` and `1 ≤ k`:
the point lies in $k C_d^*$ and attains equality in at least one of the three defining inequality
families. -/
theorem mem_frontierLatticeSet_typeCDualRootPolytope_iff {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {z : Fin d → ℤ} :
    z ∈ frontierLatticeSet (typeCDualRootPolytope d) k ↔
      ((∀ i : Fin d, |z i| ≤ (k : ℤ)) ∧
        (∀ i j : Fin d, i < j → j.val + 1 < d → |∑ l ∈ Finset.Icc i j, z l| ≤ (k : ℤ)) ∧
        (∀ i : Fin d, i.val + 1 < d →
          |2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l) +
            z ⟨d - 1, by omega⟩| ≤ (k : ℤ))) ∧
      ((∃ i : Fin d, |z i| = (k : ℤ)) ∨
        (∃ i j : Fin d, i < j ∧ j.val + 1 < d ∧ |∑ l ∈ Finset.Icc i j, z l| = (k : ℤ)) ∨
        (∃ i : Fin d, i.val + 1 < d ∧
          |2 * (∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l) +
            z ⟨d - 1, by omega⟩| = (k : ℤ))) := by
  rw [mem_frontierLatticeSet_iff,
    intToEuclidean_mem_smul_frontier_iff (isReflexivePolytope_typeCDualRootPolytope hd) hk,
    intToEuclidean_mem_smul_typeCDualRootPolytope_iff hd,
    intToEuclidean_mem_smul_typeCDualRootPolytope_iff hd]
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hk1]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hnot⟩
    refine ⟨⟨h1, h2, h3⟩, ?_⟩
    by_contra heq
    push Not at heq
    rcases heq with ⟨heq1, heq2, heq3⟩
    refine hnot ⟨fun i ↦ ?_, fun i j hij hj ↦ ?_, fun i hi ↦ ?_⟩
    · have := h1 i; have := heq1 i; omega
    · have := h2 i j hij hj; have := heq2 i j hij hj; omega
    · have := h3 i hi; have := heq3 i hi; omega
  · rintro ⟨⟨h1, h2, h3⟩, ⟨i, hi⟩ | ⟨i, j, hij, hj, hij_eq⟩ | ⟨i, hi, hi_eq⟩⟩
    · exact ⟨⟨h1, h2, h3⟩, fun hprev ↦ by have := hprev.1 i; omega⟩
    · exact ⟨⟨h1, h2, h3⟩, fun hprev ↦ by have := hprev.2.1 i j hij hj; omega⟩
    · exact ⟨⟨h1, h2, h3⟩, fun hprev ↦ by have := hprev.2.2 i hi; omega⟩

end DilationAndBoundary

/-! ### Irredundancy discrepancy witnesses -/

section DiscrepancyWitness

/-- In dimension $2$, the first-coordinate inequality $|\alpha_0| \le 1$ is redundant for $C_2^*$:
$C_2^* = \{(\alpha_0, \alpha_1) \mid |\alpha_1| \le 1 \land |2\alpha_0 + \alpha_1| \le 1\}$. -/
theorem typeCDualRootPolytope_two_eq_without_first_coord :
    typeCDualRootPolytope 2 =
      {α : EuclideanSpace ℝ (Fin 2) | |α 1| ≤ 1 ∧ |2 * α 0 + α 1| ≤ 1} := by
  ext α
  rw [mem_typeCDualRootPolytope_iff_reduced (by decide), Set.mem_ofPred_eq]
  have h1 : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
  rw [h1]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h i hi ↦ ?_⟩
  · have h0 := h 0 (by decide)
    have hIco : Finset.Ico (0 : Fin 2) 1 = {0} := by decide
    simpa [hIco] using h0
  · have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    have hIco : Finset.Ico (0 : Fin 2) 1 = {0} := by decide
    simpa [hIco] using h

/-- Witness showing that the short root vector $(1, 0)$ is not an extreme point of $C_2$, as
$(1, 0) = \frac{1}{2}(2, 1) + \frac{1}{2}(0, -1)$ is the midpoint of two distinct elements of
`typeCRootPolytope 2`. -/
theorem single_zero_notMem_extremePoints_typeCRootPolytope_two :
    AlgebraicGeometry.intToEuclidean 2 (Pi.single 0 (1 : ℤ)) ∉
      (typeCRootPolytope 2).extremePoints ℝ := by
  intro hmem
  let x₁ : EuclideanSpace ℝ (Fin 2) := AlgebraicGeometry.intToEuclidean 2 (typeCLongRootVec 0)
  let x₂ : EuclideanSpace ℝ (Fin 2) :=
    AlgebraicGeometry.intToEuclidean 2 (-Pi.single 1 (1 : ℤ))
  have hx₁ : x₁ ∈ typeCRootPolytope 2 := by
    rw [typeCRootPolytope_def]
    exact AlgebraicGeometry.intToEuclidean_mem_latticePolytope
      (mem_typeCRootIntSet_iff.mpr (Or.inr (Or.inr ⟨0, by decide, Or.inl rfl⟩)))
  have hx₂ : x₂ ∈ typeCRootPolytope 2 := by
    rw [typeCRootPolytope_def]
    exact AlgebraicGeometry.intToEuclidean_mem_latticePolytope
      (mem_typeCRootIntSet_iff.mpr (Or.inl ⟨1, Or.inr rfl⟩))
  have hseg : AlgebraicGeometry.intToEuclidean 2 (Pi.single 0 (1 : ℤ)) ∈
      openSegment ℝ x₁ x₂ := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;>
      simp [x₁, x₂, typeCLongRootVec_apply, Pi.single_eq_same, Pi.single_eq_of_ne]
  have hne : x₁ ≠ AlgebraicGeometry.intToEuclidean 2 (Pi.single 0 (1 : ℤ)) := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [x₁, typeCLongRootVec_apply] at h0
  exact hne ((mem_extremePoints_iff_left.mp hmem).2 x₁ hx₁ x₂ hx₂ hseg)

private lemma neg_typeCLongRootVec_mem_typeCRootIntSet {d : ℕ} (k : Fin d) :
    -typeCLongRootVec k ∈ typeCRootIntSet d := by
  by_cases hk : k.val + 1 < d
  · exact mem_typeCRootIntSet_iff.mpr (Or.inr (Or.inr ⟨k, hk, Or.inr rfl⟩))
  · have heq : typeCLongRootVec k = Pi.single k (1 : ℤ) := by
      ext l
      simp only [typeCLongRootVec_apply, Pi.single_apply, Fin.ext_iff]
      have hk_lt := k.isLt
      have hl_lt := l.isLt
      split_ifs <;> omega
    rw [heq]
    exact mem_typeCRootIntSet_iff.mpr (Or.inl ⟨k, Or.inr rfl⟩)

private lemma interval_notMem_extremePoints_typeCRootPolytope {d : ℕ} (hd0 : 0 < d) {i j : Fin d}
    (hij : i ≤ j) (hj : j.val + 1 < d) :
    AlgebraicGeometry.intToEuclidean d (fun l ↦ if i ≤ l ∧ l ≤ j then (1 : ℤ) else 0) ∉
      (typeCRootPolytope d).extremePoints ℝ := by
  intro hmem
  have hij' : i.val ≤ j.val := hij
  have hi : i.val + 1 < d := by omega
  let k : Fin d := ⟨j.val + 1, hj⟩
  let x₁ : EuclideanSpace ℝ (Fin d) := AlgebraicGeometry.intToEuclidean d (typeCLongRootVec i)
  let x₂ : EuclideanSpace ℝ (Fin d) := AlgebraicGeometry.intToEuclidean d (-typeCLongRootVec k)
  have hx₁ : x₁ ∈ typeCRootPolytope d := by
    rw [typeCRootPolytope_def]
    exact AlgebraicGeometry.intToEuclidean_mem_latticePolytope
      (mem_typeCRootIntSet_iff.mpr (Or.inr (Or.inr ⟨i, hi, Or.inl rfl⟩)))
  have hx₂ : x₂ ∈ typeCRootPolytope d := by
    rw [typeCRootPolytope_def]
    exact AlgebraicGeometry.intToEuclidean_mem_latticePolytope
      (neg_typeCLongRootVec_mem_typeCRootIntSet k)
  have hseg :
      AlgebraicGeometry.intToEuclidean d (fun l ↦ if i ≤ l ∧ l ≤ j then (1 : ℤ) else 0) ∈
        openSegment ℝ x₁ x₂ := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext l
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      AlgebraicGeometry.intToEuclidean_apply, Pi.neg_apply, Int.cast_neg,
      typeCLongRootVec_apply, x₁, x₂]
    have hcoord :
        ((if l.val + 1 = d then (1 : ℤ) else if i ≤ l then 2 else 0 : ℤ) : ℝ) +
          -((if l.val + 1 = d then (1 : ℤ) else if k ≤ l then 2 else 0 : ℤ) : ℝ) =
        2 * ((if i ≤ l ∧ l ≤ j then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      norm_cast
      simp only [Fin.le_def, k]
      split_ifs <;> omega
    linarith
  have hne :
      x₁ ≠ AlgebraicGeometry.intToEuclidean d (fun l ↦ if i ≤ l ∧ l ≤ j then (1 : ℤ) else 0) := by
    intro heq
    let m : Fin d := ⟨d - 1, Nat.sub_lt hd0 Nat.zero_lt_one⟩
    have hm := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v m) heq
    simp only [AlgebraicGeometry.intToEuclidean_apply, typeCLongRootVec_apply, Fin.le_def,
      x₁, m] at hm
    have hm_last : d - 1 + 1 = d := by omega
    have hm_nle : ¬ (d - 1 ≤ j.val) := by omega
    simp [hm_last, hm_nle] at hm
  exact hne ((mem_extremePoints_iff_left.mp hmem).2 x₁ hx₁ x₂ hx₂ hseg)

/-- For `3 ≤ d`, none of the contiguous sum roots $\mathbf{e}_i + \cdots + \mathbf{e}_j$
($i < j < d - 1$) are extreme points of $C_d$, since each equals the midpoint
$\frac{1}{2} L_i + \frac{1}{2}(-L_{j+1})$ of two long-root vertices in $C_d$. -/
theorem segment_notMem_extremePoints_typeCRootPolytope {d : ℕ} (hd : 3 ≤ d) {i j : Fin d}
    (hij : i < j) (hj : j.val + 1 < d) :
    AlgebraicGeometry.intToEuclidean d (fun l ↦ if i ≤ l ∧ l ≤ j then (1 : ℤ) else 0) ∉
      (typeCRootPolytope d).extremePoints ℝ :=
  interval_notMem_extremePoints_typeCRootPolytope
    (Nat.lt_of_lt_of_le (by decide : 0 < 3) hd) hij.le hj

/-- For `2 ≤ d`, none of the short roots $\mathbf{e}_i$ ($i < d - 1$) are extreme points of
$C_d$, since each equals the midpoint $\frac{1}{2} L_i + \frac{1}{2}(-L_{i+1})$ of two long-root
vertices in $C_d$ (with $L_{d-1} = \mathbf{e}_{d-1}$). -/
theorem single_notMem_extremePoints_typeCRootPolytope {d : ℕ} (hd : 2 ≤ d) {i : Fin d}
    (hi : i.val + 1 < d) :
    AlgebraicGeometry.intToEuclidean d (Pi.single i (1 : ℤ)) ∉
      (typeCRootPolytope d).extremePoints ℝ := by
  have hsingle : (Pi.single i (1 : ℤ) : Fin d → ℤ) =
      fun l ↦ if i ≤ l ∧ l ≤ i then (1 : ℤ) else 0 := by
    ext l
    simp only [Pi.single_apply, Fin.ext_iff, Fin.le_def]
    split_ifs <;> omega
  rw [hsingle]
  exact interval_notMem_extremePoints_typeCRootPolytope
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) hd) le_rfl hi

end DiscrepancyWitness

end Papers.arxiv_2105_11677
