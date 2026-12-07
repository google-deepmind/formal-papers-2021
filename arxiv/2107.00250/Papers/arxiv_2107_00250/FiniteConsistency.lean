module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Mundici, "De Finetti for
   mathematics undergraduates", arXiv:2107.00250, https://arxiv.org/abs/2107.00250. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2107_00250.BooleanGeometry
public import Papers.arxiv_2107_00250.Defs
public import Papers.arxiv_2107_00250.GordanSeparation

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Geometric State Representation, Fundamental Theorem, and Finite Dutch Book Theorem

This module formalizes Sections 1.4–1.5 and Sections 2.1–2.3 of Daniele Mundici's
*"De Finetti for mathematics undergraduates"* (`arXiv:2107.00250v2`) under standard Lean axioms:

1. **§1.4 (``, ``)**: `standardSimplex n`,
   `stateVec σ`, `sum_stateVec_eq_one`, `stateVec_mem_standardSimplex`,
   `state_cubeVertex_eq_inner`, `eq_stateVec_of_forall_inner`, `state_ext_cubeBasis`,
   `state_ext_atoms`, and `stateOfAtomWeights`.
2. **§1.5 (``, ``)**: `simplexExtensions`
   (including degenerate `⊥ ∈ E` level sets) and De Finetti's Fundamental Theorem of Probability
   (`fundamental_theorem_probability` and `fundamental_theorem_probability_general`).
3. **§§2.1–2.2 (``, ``,
   ``)**: `IsInconsistentAtoms`, `isInconsistent_iff_atoms`, `payoffMatrix`,
   and `dutch_theorem_finite` / `isConsistent_iff_exists_state_finite` via Gordan's theorem.
4. **§2.3 (``)**: `IsFormulaSetConsistent`, `CodesEventSet`, and
   the four-way equivalence `justification_logical_consistency`.

## Main declarations

- `Papers.arxiv_2107_00250.standardSimplex`, `stateVec`, `state_cubeVertex_eq_inner`,
  `existsUnique_stateVec_inner`, `stateCubeEquivSimplex`: geometric state representation.
- `Papers.arxiv_2107_00250.simplexExtensions`, `fundamental_theorem_probability`,
  `fundamental_theorem_probability_general`: De Finetti's Fundamental Theorem of Probability.
- `Papers.arxiv_2107_00250.payoffMatrix`, `dutch_theorem_finite`,
  `isConsistent_iff_exists_state_finite`: finite Dutch Book Theorem via Gordan's theorem.
- `Papers.arxiv_2107_00250.IsFormulaSetConsistent`, `CodesEventSet`,
  `justification_logical_consistency`: logical vs. de Finetti consistency on `F_n`.

## Source correspondence

- `main.tex` (`arXiv:2107.00250v2`):
  - ``, ``: §1.4 simplex state representation.
  - ``, ``: §1.5 Fundamental Theorem of Probability.
  - ``, ``, ``: §§2.1–2.2.
  - ``: §2.3 logical vs. de Finetti consistency.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00250

open scoped BigOperators InnerProductSpace Matrix

/-! ### §1.4 Geometric representation of the states of a finite Boolean algebra
Covers `Corollary 1.11` (``) and ``
(`main.tex` `L1566–1670`). -/

section GeometricStates

private def orderIsoBoundedHom {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) : BoundedLatticeHom A B :=
  { toFun := e, map_sup' := map_sup e, map_inf' := map_inf e,
    map_top' := map_top e, map_bot' := map_bot e }
@[simp] private lemma orderIsoBoundedHom_apply {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) (x : A) : orderIsoBoundedHom e x = e x := by rfl

/-- The standard `(n - 1)`-simplex `conv(e_1, ..., e_n)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def standardSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (Set.range fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))
lemma standardSimplex_def (n : ℕ) : standardSimplex n =
    convexHull ℝ (Set.range fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by rfl
/-- `standardSimplex n` is the convex hull of the standard basis cube atoms `e_1, ..., e_n`. -/
theorem standardSimplex_eq_convexHull_cubeBasis (n : ℕ) :
    standardSimplex n = convexHull ℝ (Set.range fun i : Fin n ↦ (cubeBasis i).val) := by
  simp only [standardSimplex_def, cubeBasis_val]
/-- `standardSimplex n` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_standardSimplex (n : ℕ) : Convex ℝ (standardSimplex n) := convex_convexHull ℝ _
/-- `standardSimplex n` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_standardSimplex (n : ℕ) : IsCompact (standardSimplex n) :=
  Set.Finite.isCompact_convexHull ℝ (Set.finite_range _)
/-- `standardSimplex n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_standardSimplex (n : ℕ) : IsClosed (standardSimplex n) :=
  (isCompact_standardSimplex n).isClosed

/-- Coordinate characterization of `standardSimplex n` (valid for all `n : ℕ`, including `n = 0`
where both sides are `False`): `v ∈ standardSimplex n` iff `∀ i, 0 ≤ v i` and `∑ i, v i = 1`. -/
theorem mem_standardSimplex_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ standardSimplex n ↔ (∀ i : Fin n, 0 ≤ v i) ∧ ∑ i : Fin n, v i = 1 := by
  refine ⟨fun hv ↦ ?_, fun ⟨h0, hsum⟩ ↦ ?_⟩
  · let T : Set (EuclideanSpace ℝ (Fin n)) :=
      {w | (∀ i : Fin n, 0 ≤ w i) ∧ ∑ i : Fin n, w i = 1}
    have hT_conv : Convex ℝ T := by
      rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i)), ?_⟩
      have hlin : (∑ i : Fin n, (a • x + b • y) i) =
          a * (∑ i : Fin n, x i) + b * (∑ i : Fin n, y i) := by
        simp_rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      rw [hlin, hx1, hy1, mul_one, mul_one, hab]
    have hsub : Set.range (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) ⊆ T := by
      rintro _ ⟨i, rfl⟩
      refine ⟨fun j ↦ by rw [PiLp.single_apply]; split_ifs <;> norm_num, ?_⟩
      simp [PiLp.single_apply]
    exact convexHull_min hsub hT_conv hv
  · have hmem : (∑ i ∈ (Finset.univ : Finset (Fin n)),
        v i • EuclideanSpace.single i (1 : ℝ)) ∈ standardSimplex n :=
      (convex_standardSimplex n).sum_mem (fun i _ ↦ h0 i) hsum
        (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)
    have heq : (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
      ext j; rw [WithLp.ofLp_sum, Finset.sum_apply]
      change (∑ i : Fin n, (v i • EuclideanSpace.single i (1 : ℝ) :
        EuclideanSpace ℝ (Fin n)) j) = v j
      simp [PiLp.single_apply]
    rwa [heq] at hmem

/-- The vector `v_σ = (σ(e_1), ..., σ(e_n)) ∈ ℝ^n` associated to a state `σ` on `CubeVertex n`. -/
noncomputable def stateVec {n : ℕ} (σ : State (CubeVertex n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ σ (cubeBasis i))
lemma stateVec_def {n : ℕ} (σ : State (CubeVertex n)) :
    stateVec σ = WithLp.toLp 2 (fun i : Fin n ↦ σ (cubeBasis i)) := by rfl
@[simp, grind =] lemma stateVec_apply {n : ℕ} (σ : State (CubeVertex n)) (i : Fin n) :
    stateVec σ i = σ (cubeBasis i) := by rfl
lemma stateVec_nonneg {n : ℕ} (σ : State (CubeVertex n)) (i : Fin n) : 0 ≤ stateVec σ i :=
  σ.nonneg (cubeBasis i)
private lemma pairwiseDisjoint_cubeBasis {n : ℕ} (s : Finset (Fin n)) :
    (s : Set (Fin n)).PairwiseDisjoint (cubeBasis (n := n)) :=
  fun i _ j _ hij ↦ (isAtom_cubeBasis i).disjoint_of_ne (isAtom_cubeBasis j)
    (cubeBasis_injective.ne hij)

/-- For every state `σ` on `CubeVertex n`, the coordinates of `stateVec σ` sum to `1`. -/
theorem sum_stateVec_eq_one {n : ℕ} (σ : State (CubeVertex n)) :
    ∑ i : Fin n, stateVec σ i = 1 := by
  have htop : (⊤ : CubeVertex n) = Finset.univ.sup cubeBasis :=
    CubeVertex.ext_coord fun j ↦ by
      rw [CubeVertex.top_coord, cubeBasis_le_iff.mp (Finset.le_sup (Finset.mem_univ j))]
  have hadd := σ.map_finset_sup_of_pairwiseDisjoint Finset.univ (pairwiseDisjoint_cubeBasis _)
  rw [← htop, σ.map_top] at hadd; exact hadd.symm
/-- For every state `σ` on `CubeVertex n`, `stateVec σ` belongs to `standardSimplex n`. -/
theorem stateVec_mem_standardSimplex {n : ℕ} (σ : State (CubeVertex n)) :
    stateVec σ ∈ standardSimplex n :=
  mem_standardSimplex_iff.mpr ⟨stateVec_nonneg σ, sum_stateVec_eq_one σ⟩

/-- Every state `σ` on `CubeVertex n` evaluates on `v` as `⟪stateVec σ, v.val⟫_ℝ`. -/
theorem state_cubeVertex_eq_inner {n : ℕ} (σ : State (CubeVertex n)) (v : CubeVertex n) :
    σ v = ⟪stateVec σ, v.val⟫_ℝ := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ v.val i = 1
  have hv_eq : v = S.sup cubeBasis := CubeVertex.ext_coord fun j ↦ by
    have hsup : (S.sup cubeBasis).val j = 1 ↔ j ∈ S := by
      rw [← cubeBasis_le_iff, BooleanAlgebra.isAtom_le_finset_sup_iff (isAtom_cubeBasis j)]
      refine ⟨fun ⟨i, hiS, hji⟩ ↦ ?_, fun hjS ↦ ⟨j, hjS, le_rfl⟩⟩
      have heq := ((isAtom_cubeBasis i).le_iff_eq (isAtom_cubeBasis j).ne_bot).mp hji
      rwa [cubeBasis_injective heq]
    by_cases hj : v.val j = 1
    · rw [hj, hsup.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]
    · rw [(CubeVertex.coord_eq_zero_iff_ne_one v j).mpr hj,
        (CubeVertex.coord_eq_zero_iff_ne_one _ j).mpr (mt hsup.mp (by simp [S, hj]))]
  conv_lhs => rw [hv_eq]
  rw [σ.map_finset_sup_of_pairwiseDisjoint S (pairwiseDisjoint_cubeBasis S), real_inner_eq_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases v.mem_zero_one i with hi0 | hi1 <;> [simp [hi0]; simp [hi1]]

/-- `stateVec σ` is the unique `w ∈ ℝ^n` satisfying `∀ v : CubeVertex n, σ v = ⟪w, v.val⟫_ℝ`. -/
theorem eq_stateVec_of_forall_inner {n : ℕ} (σ : State (CubeVertex n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ v : CubeVertex n, σ v = ⟪w, v.val⟫_ℝ) :
    w = stateVec σ := by
  ext i; have hi := hw (cubeBasis i)
  rw [cubeBasis_val, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at hi
  exact hi.symm
/-- Existence and uniqueness of the representing vector `w ∈ ℝ^n` of `σ` on `CubeVertex n`. -/
theorem existsUnique_stateVec_inner {n : ℕ} (σ : State (CubeVertex n)) :
    ∃! w : EuclideanSpace ℝ (Fin n), ∀ v : CubeVertex n, σ v = ⟪w, v.val⟫_ℝ :=
  ⟨stateVec σ, state_cubeVertex_eq_inner σ, fun _ hw ↦ eq_stateVec_of_forall_inner σ hw⟩
/-- Two states on `CubeVertex n` agreeing on all basis atoms `cubeBasis i` are equal. -/
theorem state_ext_cubeBasis {n : ℕ} {σ₁ σ₂ : State (CubeVertex n)}
    (h : ∀ i : Fin n, σ₁ (cubeBasis i) = σ₂ (cubeBasis i)) : σ₁ = σ₂ := by
  have hvec : stateVec σ₁ = stateVec σ₂ := by ext i; exact h i
  apply DFunLike.ext; intro v; rw [state_cubeVertex_eq_inner, state_cubeVertex_eq_inner, hvec]

/-- Construct a state on `CubeVertex n` from any `u ∈ standardSimplex n` via inner product. -/
noncomputable def stateOfSimplexVec {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (hu : u ∈ standardSimplex n) : State (CubeVertex n) where
  toFun v := ⟪u, v.val⟫_ℝ
  nonneg' v := by
    rw [real_inner_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((mem_standardSimplex_iff.mp hu).1 i) (CubeVertex.coord_nonneg v i)
  le_one' v := by
    rw [real_inner_eq_sum, ← (mem_standardSimplex_iff.mp hu).2]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_right ((mem_standardSimplex_iff.mp hu).1 i) (CubeVertex.coord_le_one v i)
  map_top' := by rw [real_inner_eq_sum]; simpa using (mem_standardSimplex_iff.mp hu).2
  map_sup_of_disjoint' {x y} hxy := by
    have hadd : (x ⊔ y).val = x.val + y.val := by
      ext i
      have hmin : min (x.val i) (y.val i) = 0 := by
        simpa using congrArg (fun v : CubeVertex n ↦ v.val i) hxy.eq_bot
      change max (x.val i) (y.val i) = x.val i + y.val i
      rcases x.mem_zero_one i with hx0 | hx1 <;> rcases y.mem_zero_one i with hy0 | hy1 <;>
        simp_all
    rw [hadd, inner_add_right]
@[simp, grind =] lemma stateOfSimplexVec_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (hu : u ∈ standardSimplex n) (v : CubeVertex n) :
    stateOfSimplexVec u hu v = ⟪u, v.val⟫_ℝ := by rfl
@[grind =] lemma stateOfSimplexVec_cubeBasis {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (hu : u ∈ standardSimplex n) (i : Fin n) :
    stateOfSimplexVec u hu (cubeBasis i) = u i := by
  rw [stateOfSimplexVec_apply, cubeBasis_val, EuclideanSpace.inner_single_right]; simp
@[simp, grind =] lemma stateVec_stateOfSimplexVec {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (hu : u ∈ standardSimplex n) : stateVec (stateOfSimplexVec u hu) = u := by
  ext i; exact stateOfSimplexVec_cubeBasis u hu i
/-- Canonical bijection between `State (CubeVertex n)` and `standardSimplex n`. -/
noncomputable def stateCubeEquivSimplex (n : ℕ) : State (CubeVertex n) ≃ standardSimplex n where
  toFun σ := ⟨stateVec σ, stateVec_mem_standardSimplex σ⟩
  invFun u := stateOfSimplexVec u.1 u.2
  left_inv σ := state_ext_cubeBasis fun i ↦
    stateOfSimplexVec_cubeBasis (stateVec σ) (stateVec_mem_standardSimplex σ) i
  right_inv u := Subtype.ext (stateVec_stateOfSimplexVec u.1 u.2)

/-- Every state on a finite Boolean algebra `A` sums its values over the atoms below `x`. -/
theorem state_eq_sum_atomsBelow {A : Type*} [BooleanAlgebra A] [Finite A] (σ : State A) (x : A) :
    σ x = ∑ a ∈ BooleanAlgebra.atomsBelow x, σ a.1 := by
  conv_lhs => rw [eq_sup_atomsBelow x]
  exact σ.map_finset_sup_of_pairwiseDisjoint _
    (fun a _ b _ hab ↦ BooleanAlgebra.disjoint_coe_atom_iff_ne.mpr hab)
/-- Two states on a finite Boolean algebra `A` that agree on every atom are equal. -/
theorem state_ext_atoms {A : Type*} [BooleanAlgebra A] [Finite A] {σ₁ σ₂ : State A}
    (h : ∀ a : {x : A // IsAtom x}, σ₁ a.1 = σ₂ a.1) : σ₁ = σ₂ := by
  apply DFunLike.ext; intro x; rw [state_eq_sum_atomsBelow, state_eq_sum_atomsBelow]
  exact Finset.sum_congr rfl fun a _ ↦ h a
/-- Construct a `State A` on a finite Boolean algebra `A` from nonnegative atom weights whose sum
over all atoms equals `1`. -/
noncomputable def stateOfAtomWeights {A : Type*} [BooleanAlgebra A] [Finite A]
    (w : {a : A // IsAtom a} → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a ∈ BooleanAlgebra.atomsBelow (⊤ : A), w a = 1) : State A where
  toFun x := ∑ a ∈ BooleanAlgebra.atomsBelow x, w a
  nonneg' _ := Finset.sum_nonneg fun a _ ↦ hw0 a
  le_one' _ := (Finset.sum_le_sum_of_subset_of_nonneg
    (BooleanAlgebra.atomsBelow_le_atomsBelow_iff.mpr le_top) fun a _ _ ↦ hw0 a).trans_eq hw1
  map_top' := hw1
  map_sup_of_disjoint' {x y} hxy := by
    classical
    have hdisj : Disjoint (BooleanAlgebra.atomsBelow x) (BooleanAlgebra.atomsBelow y) :=
      Finset.disjoint_left.mpr fun a hax hay ↦ a.2.ne_bot (le_bot_iff.mp
        (hxy (BooleanAlgebra.mem_atomsBelow.mp hax) (BooleanAlgebra.mem_atomsBelow.mp hay)))
    rw [BooleanAlgebra.atomsBelow_sup, Finset.sum_union hdisj]
@[grind =] lemma stateOfAtomWeights_apply {A : Type*} [BooleanAlgebra A] [Finite A]
    (w : {a : A // IsAtom a} → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a ∈ BooleanAlgebra.atomsBelow (⊤ : A), w a = 1) (x : A) :
    stateOfAtomWeights w hw0 hw1 x = ∑ a ∈ BooleanAlgebra.atomsBelow x, w a := by rfl
@[simp, grind =] theorem stateOfAtomWeights_atom {A : Type*} [BooleanAlgebra A] [Finite A]
    (w : {a : A // IsAtom a} → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a ∈ BooleanAlgebra.atomsBelow (⊤ : A), w a = 1) (a : {x : A // IsAtom x}) :
    stateOfAtomWeights w hw0 hw1 a.1 = w a := by
  have hatom : BooleanAlgebra.atomsBelow a.1 = {a} := by
    ext b; simp only [BooleanAlgebra.mem_atomsBelow, Finset.mem_singleton]
    exact ⟨fun hba ↦ Subtype.ext ((a.2.le_iff_eq b.2.ne_bot).mp hba), fun h ↦ h ▸ le_rfl⟩
  rw [stateOfAtomWeights_apply, hatom, Finset.sum_singleton]

end GeometricStates

/-! ### §1.5 De Finetti's "Fundamental Theorem of Probability"
Covers `Theorem 1.12` (``) and ``
(`main.tex` `L1752–1841`), handling both genuine hyperplanes (`e ≠ ⊥`) and degenerate `0`-normal
level sets (`e = ⊥`). -/

section FundamentalTheorem
variable {A : Type*} [BooleanAlgebra A]

/-- Geometric realization `S_β ⊆ standardSimplex n` of all states of `A` extending `β : E → ℝ` as
the intersection of `standardSimplex n` with `{w | ⟪w, ι(e)⟫_ℝ = β(e)}`. -/
noncomputable def simplexExtensions [Finite A] {n : ℕ} (a : Fin n ≃ {x : A // IsAtom x})
    {E : Set A} (β : E → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  standardSimplex n ∩ ⋂ e : E, {w : EuclideanSpace ℝ (Fin n) | ⟪w, (geomIso a e.1).val⟫_ℝ = β e}
lemma simplexExtensions_def [Finite A] {n : ℕ} (a : Fin n ≃ {x : A // IsAtom x}) {E : Set A}
    (β : E → ℝ) : simplexExtensions a β = standardSimplex n ∩
      ⋂ e : E, {w : EuclideanSpace ℝ (Fin n) | ⟪w, (geomIso a e.1).val⟫_ℝ = β e} := by rfl
@[simp, grind =] lemma mem_simplexExtensions_iff [Finite A] {n : ℕ}
    {a : Fin n ≃ {x : A // IsAtom x}} {E : Set A} {β : E → ℝ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ simplexExtensions a β ↔
      w ∈ standardSimplex n ∧ ∀ e : E, ⟪w, (geomIso a e.1).val⟫_ℝ = β e := by
  simp [simplexExtensions]
/-- The Euclidean image `(geomIso a x).val` vanishes iff `x = ⊥` (so `e.1 ≠ ⊥` yields a nonzero
hyperplane normal, while `e.1 = ⊥` yields `Set.univ` or `∅`). -/
theorem geomIso_val_eq_zero_iff [Finite A] {n : ℕ} (a : Fin n ≃ {x : A // IsAtom x}) (x : A) :
    (geomIso a x).val = 0 ↔ x = ⊥ :=
  ⟨fun h0 ↦ (geomIso a).injective
    (CubeVertex.ext (h0.trans (by rw [map_bot, CubeVertex.bot_val]))),
    fun hx ↦ by rw [hx, map_bot, CubeVertex.bot_val]⟩
/-- Degenerate `⊥`-constraint level set: `Hyperplane (geomIso a ⊥).val c` is `Set.univ` if `c = 0`
and `∅` otherwise. -/
theorem hyperplane_geomIso_bot [Finite A] {n : ℕ} (a : Fin n ≃ {x : A // IsAtom x}) (c : ℝ) :
    Hyperplane (geomIso a (⊥ : A)).val c = if c = 0 then Set.univ else ∅ := by
  rw [(geomIso_val_eq_zero_iff a ⊥).mpr rfl]; ext w; split_ifs with hc <;> simp [hc, eq_comm]
/-- Rewrite `simplexExtensions` as `standardSimplex n` intersected with `Hyperplane`s. -/
theorem simplexExtensions_eq_inter_hyperplane [Finite A] {n : ℕ}
    (a : Fin n ≃ {x : A // IsAtom x}) {E : Set A} (β : E → ℝ) :
    simplexExtensions a β =
      standardSimplex n ∩ ⋂ e : E, Hyperplane (geomIso a e.1).val (β e) := by
  ext w; simp [simplexExtensions, real_inner_comm]
/-- `simplexExtensions a β` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_simplexExtensions [Finite A] {n : ℕ} (a : Fin n ≃ {x : A // IsAtom x})
    {E : Set A} (β : E → ℝ) : IsClosed (simplexExtensions a β) := by
  rw [simplexExtensions_eq_inter_hyperplane]
  exact (isClosed_standardSimplex n).inter
    (isClosed_iInter fun e ↦ isClosed_hyperplane (geomIso a e.1).val (β e))
/-- `simplexExtensions a β` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_simplexExtensions [Finite A] {n : ℕ} (a : Fin n ≃ {x : A // IsAtom x})
    {E : Set A} (β : E → ℝ) : IsCompact (simplexExtensions a β) :=
  (isCompact_standardSimplex n).of_isClosed_subset
    (isClosed_simplexExtensions a β) Set.inter_subset_left
/-- `simplexExtensions a β` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_simplexExtensions [Finite A] {n : ℕ} (a : Fin n ≃ {x : A // IsAtom x})
    {E : Set A} (β : E → ℝ) : Convex ℝ (simplexExtensions a β) := by
  rw [simplexExtensions_eq_inter_hyperplane]
  exact (convex_standardSimplex n).inter
    (convex_iInter fun e ↦ convex_hyperplane (geomIso a e.1).val (β e))
/-- `simplexExtensions a β` is preconnected (connected when nonempty). -/
theorem isPreconnected_simplexExtensions [Finite A] {n : ℕ} (a : Fin n ≃ {x : A // IsAtom x})
    {E : Set A} (β : E → ℝ) : IsPreconnected (simplexExtensions a β) :=
  (convex_simplexExtensions a β).isPreconnected

/-- `stateExtensionValues β h` is the image of `simplexExtensions a β` under the inner product map
`w ↦ ⟪w, (geomIso a h).val⟫_ℝ`. -/
theorem stateExtensionValues_eq_image_simplexExtensions [Finite A] {n : ℕ}
    (a : Fin n ≃ {x : A // IsAtom x}) {E : Set A} (β : E → ℝ) (h : A) :
    stateExtensionValues β h =
      (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, (geomIso a h).val⟫_ℝ) ''
        simplexExtensions a β := by
  ext r; rw [mem_stateExtensionValues_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ, rfl⟩
    let σC : State (CubeVertex n) := σ.comp (orderIsoBoundedHom (geomIso a).symm)
    have heval : ∀ x : A, σ x = ⟪stateVec σC, (geomIso a x).val⟫_ℝ := fun x ↦ by
      have hc : σC (geomIso a x) = σ x := by
        rw [State.comp_apply, orderIsoBoundedHom_apply, OrderIso.symm_apply_apply]
      rw [← hc, state_cubeVertex_eq_inner]
    exact ⟨stateVec σC, mem_simplexExtensions_iff.mpr
      ⟨stateVec_mem_standardSimplex σC, fun e ↦ by rw [← heval e.1, hσ e]⟩, (heval h).symm⟩
  · rintro ⟨w, hw, rfl⟩
    rcases mem_simplexExtensions_iff.mp hw with ⟨hwS, hwβ⟩
    let σ : State A := (stateOfSimplexVec w hwS).comp (orderIsoBoundedHom (geomIso a))
    have hσ_eval : ∀ x : A, σ x = ⟪w, (geomIso a x).val⟫_ℝ := fun x ↦ by
      rw [State.comp_apply, orderIsoBoundedHom_apply, stateOfSimplexVec_apply]
    exact ⟨σ, fun e ↦ (hσ_eval e.1).trans (hwβ e), hσ_eval h⟩

private lemma eq_empty_or_eq_Icc_of_isCompact_isPreconnected {S : Set ℝ}
    (hK : IsCompact S) (hP : IsPreconnected S) (hsub : S ⊆ Set.Icc (0 : ℝ) 1) :
    S = ∅ ∨ ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ S = Set.Icc a b := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  · obtain ⟨a, haS, ha_min⟩ := hK.exists_isLeast hne
    obtain ⟨b, hbS, hb_max⟩ := hK.exists_isGreatest hne
    exact Or.inr ⟨a, b, (hsub haS).1, ha_min hbS, (hsub hbS).2,
      Set.Subset.antisymm (fun x hx ↦ ⟨ha_min hx, hb_max hx⟩) (hP.ordConnected.out haS hbS)⟩
/-- `stateExtensionValues β h` is contained in `[0, 1]`. -/
theorem stateExtensionValues_subset_Icc {E : Set A} (β : E → ℝ) (h : A) :
    stateExtensionValues β h ⊆ Set.Icc (0 : ℝ) 1 := by
  intro r hr; rcases mem_stateExtensionValues_iff.mp hr with ⟨σ, _, rfl⟩; exact σ.mem_Icc h

/-- **De Finetti's Fundamental Theorem of Probability** (finite Boolean algebras, proved via
simplex-hyperplane intersection geometry): for any finite Boolean algebra `A`, finite subset
`E : Finset A`, assignment `β : E → ℝ`, and event `h : A`, `stateExtensionValues β h` is either
empty or a closed interval `[a, b] ⊆ [0, 1]`. -/
theorem fundamental_theorem_probability [Finite A] {E : Finset A} (β : E → ℝ) (h : A) :
    stateExtensionValues β h = ∅ ∨
      ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ stateExtensionValues β h = Set.Icc a b := by
  classical
  let _ : Fintype {x : A // IsAtom x} := Fintype.ofFinite {x : A // IsAtom x}
  let a : Fin (Fintype.card {x : A // IsAtom x}) ≃ {x : A // IsAtom x} :=
    (Fintype.equivFin {x : A // IsAtom x}).symm
  have himg := stateExtensionValues_eq_image_simplexExtensions a β h
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin _) ↦ ⟪w, (geomIso a h).val⟫_ℝ) :=
    continuous_id.inner continuous_const
  exact eq_empty_or_eq_Icc_of_isCompact_isPreconnected
    (himg ▸ (isCompact_simplexExtensions a β).image hcont)
    (himg ▸ (isPreconnected_simplexExtensions a β).image _ hcont.continuousOn)
    (stateExtensionValues_subset_Icc β h)
/-- General version of De Finetti's Fundamental Theorem of Probability for an arbitrary Boolean
algebra `A` and arbitrary subset `E : Set A`. -/
theorem fundamental_theorem_probability_general {E : Set A} (β : E → ℝ) (h : A) :
    stateExtensionValues β h = ∅ ∨
      ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ stateExtensionValues β h = Set.Icc a b := by
  have himg := stateExtensionValues_eq_image β h
  exact eq_empty_or_eq_Icc_of_isCompact_isPreconnected
    (himg ▸ (isCompact_stateExtensions β).image (continuous_apply h))
    (himg ▸ (convex_stateExtensions β).isPreconnected.image _ (continuous_apply h).continuousOn)
    (stateExtensionValues_subset_Icc β h)

end FundamentalTheorem

/-! ### §§2.1–2.2 Consistency, payoff matrix, and finite Dutch Book Theorem
Covers `Definition 2.1` (``), ``, and
`Theorem 2.2` (``) (`main.tex` `L2052–2497`). -/

section FiniteDutchBook
variable {A : Type*} [BooleanAlgebra A]

/-- Equivalence `IsConsistent A β ↔ ¬ IsInconsistent A β` via public consistency lemmas. -/
theorem isConsistent_iff_not_isInconsistent {E : Finset A} (β : E → ℝ) :
    IsConsistent A β ↔ ¬ IsInconsistent A β := by
  rw [isConsistent_iff, isInconsistent_iff]; push Not; rfl
/-- Atom-indexed inconsistency of `β : E → ℝ` on `A` with respect to an atom enumeration
`a : Fin n ≃ {x : A // IsAtom x}`. -/
def IsInconsistentAtoms {n : ℕ} (a : Fin n ≃ {x : A // IsAtom x}) {E : Finset A} (β : E → ℝ) :
    Prop :=
  ∃ s : E → ℝ, ∀ i : Fin n,
    ∑ h : E, s h * (β h - State.boolToReal (atomBoolHom (a i) h.1)) < 0
@[simp, grind =] lemma isInconsistentAtoms_iff {n : ℕ} {a : Fin n ≃ {x : A // IsAtom x}}
    {E : Finset A} {β : E → ℝ} : IsInconsistentAtoms a β ↔ ∃ s : E → ℝ, ∀ i : Fin n,
      ∑ h : E, s h * (β h - State.boolToReal (atomBoolHom (a i) h.1)) < 0 := Iff.rfl
/-- On finite `A`, `IsInconsistent A β` is equivalent to `IsInconsistentAtoms a β`. -/
theorem isInconsistent_iff_atoms [Finite A] {n : ℕ} (a : Fin n ≃ {x : A // IsAtom x})
    {E : Finset A} (β : E → ℝ) : IsInconsistent A β ↔ IsInconsistentAtoms a β := by
  rw [isInconsistent_iff, isInconsistentAtoms_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨s, fun i ↦ hs (atomBoolHom (a i))⟩, fun ⟨s, hs⟩ ↦ ⟨s, fun η ↦ ?_⟩⟩
  let i : Fin n := a.symm ((atomEquivBoolHom A).symm η)
  have hη : atomBoolHom (a i) = η := by rw [← atomEquivBoolHom_apply (A := A) (a i)]; simp [i]
  simpa [hη] using hs i

/-- Bookmaker's `n × m` payoff matrix `M_{i, j} = β(e_j) - η_{a_i}(e_j)` associated to atom
enumeration `a : Fin n ≃ {x : A // IsAtom x}` and event enumeration `e : Fin m ≃ E`. -/
noncomputable def payoffMatrix {n m : ℕ} (a : Fin n ≃ {x : A // IsAtom x}) {E : Finset A}
    (e : Fin m ≃ E) (β : E → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ β (e j) - State.boolToReal (atomBoolHom (a i) (e j).1)
lemma payoffMatrix_def {n m : ℕ} (a : Fin n ≃ {x : A // IsAtom x}) {E : Finset A}
    (e : Fin m ≃ E) (β : E → ℝ) : payoffMatrix a e β =
      Matrix.of (fun i j ↦ β (e j) - State.boolToReal (atomBoolHom (a i) (e j).1)) := by rfl
@[simp, grind =] lemma payoffMatrix_apply {n m : ℕ} (a : Fin n ≃ {x : A // IsAtom x})
    {E : Finset A} (e : Fin m ≃ E) (β : E → ℝ) (i : Fin n) (j : Fin m) :
    payoffMatrix a e β i j = β (e j) - State.boolToReal (atomBoolHom (a i) (e j).1) := by rfl
/-- Geometric coordinate identity `η_{a_i}(x) = (geomMap a x)_i` in `{0, 1}`. -/
theorem boolToReal_atomBoolHom_eq_geomMap_coord {n : ℕ} (a : Fin n ≃ {x : A // IsAtom x})
    (x : A) (i : Fin n) : State.boolToReal (atomBoolHom (a i) x) = (geomMap a x).val i := by
  classical
  rw [geomMap_coord]; by_cases h : (a i).1 ≤ x <;>
    [simp [h, (atomBoolHom_eq_true_iff (a i) x).mpr h];
     simp [h, (atomBoolHom_eq_false_iff (a i) x).mpr h]]
/-- Entries of `payoffMatrix` in terms of cube coordinates `(geomMap a (e j).1).val i`. -/
theorem payoffMatrix_eq_sub_geomMap {n m : ℕ} (a : Fin n ≃ {x : A // IsAtom x}) {E : Finset A}
    (e : Fin m ≃ E) (β : E → ℝ) (i : Fin n) (j : Fin m) :
    payoffMatrix a e β i j = β (e j) - (geomMap a (e j).1).val i := by
  rw [payoffMatrix_apply, boolToReal_atomBoolHom_eq_geomMap_coord]
/-- Coordinate `i` of `payoffMatrix a e β *ᵥ (s ∘ e)` equals the bookmaker's balance in world
`atomBoolHom (a i)`. -/
theorem payoffMatrix_mulVec_comp {n m : ℕ} (a : Fin n ≃ {x : A // IsAtom x}) {E : Finset A}
    (e : Fin m ≃ E) (β s : E → ℝ) (i : Fin n) :
    (payoffMatrix a e β *ᵥ (s ∘ e)) i =
      ∑ h : E, s h * (β h - State.boolToReal (atomBoolHom (a i) h.1)) := by
  rw [Matrix.mulVec, dotProduct]; simp only [payoffMatrix_apply, Function.comp_apply]
  rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Gordan's primal condition for `payoffMatrix a e β` is equivalent to `IsInconsistentAtoms`. -/
theorem gordanPrimal_payoffMatrix_iff {n m : ℕ} (a : Fin n ≃ {x : A // IsAtom x})
    {E : Finset A} (e : Fin m ≃ E) (β : E → ℝ) :
    (∃ q : Fin m → ℝ, ∀ i : Fin n, (payoffMatrix a e β *ᵥ q) i < 0) ↔
      IsInconsistentAtoms a β := by
  rw [isInconsistentAtoms_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q ∘ e.symm, fun i ↦ ?_⟩,
    fun ⟨s, hs⟩ ↦ ⟨s ∘ e, fun i ↦ (payoffMatrix_mulVec_comp a e β s i).trans_lt (hs i)⟩⟩
  have hcomp : (q ∘ e.symm) ∘ e = q := funext fun j ↦ by simp
  have hmul := payoffMatrix_mulVec_comp a e β (q ∘ e.symm) i
  rw [hcomp] at hmul; exact hmul.symm.trans_lt (hq i)

/-- Gordan's dual condition for `payoffMatrix a e β` on finite `A` is equivalent to extendability
of `β` to a `State A`. -/
theorem gordanDual_payoffMatrix_iff [Finite A] {n m : ℕ} (a : Fin n ≃ {x : A // IsAtom x})
    {E : Finset A} (e : Fin m ≃ E) (β : E → ℝ) :
    (∃ u : Fin n → ℝ, u ≠ 0 ∧ (∀ i : Fin n, 0 ≤ u i) ∧ (payoffMatrix a e β)ᵀ *ᵥ u = 0) ↔
      ∃ σ : State A, ∀ h : E, σ h.1 = β h := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu_ne, hu_nonneg, huM⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, u i ≠ 0 := by
      by_contra hall; push Not at hall; exact hu_ne (funext hall)
    have hsum_pos : 0 < ∑ i : Fin n, u i := Finset.sum_pos' (fun i _ ↦ hu_nonneg i)
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hu_nonneg i₀) hi₀.symm⟩
    let u' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ u i / ∑ k : Fin n, u k)
    have hu'_mem : u' ∈ standardSimplex n := by
      refine mem_standardSimplex_iff.mpr ⟨fun i ↦ div_nonneg (hu_nonneg i) hsum_pos.le, ?_⟩
      change (∑ i : Fin n, u i / ∑ k : Fin n, u k) = 1
      rw [← Finset.sum_div, div_self hsum_pos.ne']
    let σ : State A := (stateOfSimplexVec u' hu'_mem).comp (orderIsoBoundedHom (geomIso a))
    refine ⟨σ, fun h ↦ ?_⟩
    let j : Fin m := e.symm h
    have hcol : ((payoffMatrix a e β)ᵀ *ᵥ u) j = 0 := congrFun huM j
    rw [Matrix.mulVec, dotProduct] at hcol
    simp only [Matrix.transpose_apply, payoffMatrix_eq_sub_geomMap, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum] at hcol
    have hinner : ⟪u', (geomIso a (e j).1).val⟫_ℝ = β (e j) := by
      rw [geomIso_apply, real_inner_eq_sum]
      change (∑ i : Fin n, (u i / ∑ k : Fin n, u k) * (geomMap a (e j).1).val i) = β (e j)
      have hnum : (∑ i : Fin n, (u i / ∑ k : Fin n, u k) * (geomMap a (e j).1).val i) =
          (∑ i : Fin n, (geomMap a (e j).1).val i * u i) / ∑ k : Fin n, u k := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hnum, ← sub_eq_zero.mp hcol, mul_div_cancel_right₀ _ hsum_pos.ne']
    have hσ_eval : σ (e j).1 = ⟪u', (geomIso a (e j).1).val⟫_ℝ := by
      rw [State.comp_apply, orderIsoBoundedHom_apply, stateOfSimplexVec_apply]
    rw [← e.apply_symm_apply h, hσ_eval, hinner]
  · rintro ⟨σ, hσ⟩
    let σC : State (CubeVertex n) := σ.comp (orderIsoBoundedHom (geomIso a).symm)
    let v : EuclideanSpace ℝ (Fin n) := stateVec σC
    have hv_sum : ∑ i : Fin n, v i = 1 := sum_stateVec_eq_one σC
    have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
      have : ∑ i : Fin n, v i = 0 := Finset.sum_eq_zero fun i _ ↦ congrFun h0 i
      linarith
    refine ⟨v.ofLp, hv_ne, fun i ↦ stateVec_nonneg σC i, funext fun j ↦ ?_⟩
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, payoffMatrix_eq_sub_geomMap, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_v : (∑ i : Fin n, v.ofLp i) = 1 := hv_sum
    have hinner_v : (∑ i : Fin n, (geomMap a (e j).1).val i * v.ofLp i) = β (e j) := by
      have hcomm : (∑ i : Fin n, (geomMap a (e j).1).val i * v.ofLp i) =
          ⟪v, (geomIso a (e j).1).val⟫_ℝ := by
        rw [geomIso_apply, real_inner_eq_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hc : σC (geomIso a (e j).1) = σ (e j).1 := by
        rw [State.comp_apply, orderIsoBoundedHom_apply, OrderIso.symm_apply_apply]
      rw [hcomm, ← state_cubeVertex_eq_inner σC (geomIso a (e j).1), hc, hσ (e j)]
    rw [hsum_v, mul_one, hinner_v, sub_self]

/-- **De Finetti's consistency (Dutch book) theorem** on finite Boolean algebras: for any finite
Boolean algebra `A`, finite event set `E : Finset A`, and book `β : E → ℝ`, precisely one (`Xor`)
of `IsInconsistent A β` and state extendability `∃ σ : State A, ∀ h : E, σ h.1 = β h` holds. -/
theorem dutch_theorem_finite [Finite A] {E : Finset A} (β : E → ℝ) :
    Xor (IsInconsistent A β) (∃ σ : State A, ∀ h : E, σ h.1 = β h) := by
  classical
  let _ : Fintype {x : A // IsAtom x} := Fintype.ofFinite {x : A // IsAtom x}
  let a : Fin (Fintype.card {x : A // IsAtom x}) ≃ {x : A // IsAtom x} :=
    (Fintype.equivFin {x : A // IsAtom x}).symm
  let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  have hp := (gordanPrimal_payoffMatrix_iff a e β).trans (isInconsistent_iff_atoms a β).symm
  have hd := gordanDual_payoffMatrix_iff a e β
  rcases gordan_theorem (payoffMatrix a e β) with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact Or.inl ⟨hp.mp h1, mt hd.mpr h2⟩
  · exact Or.inr ⟨hd.mp h2, mt hp.mpr h1⟩
/-- Equivalence form of De Finetti's consistency theorem on finite Boolean algebras: `β : E → ℝ`
is consistent in `A` if and only if it extends to a state of `A`. -/
theorem isConsistent_iff_exists_state_finite [Finite A] {E : Finset A} (β : E → ℝ) :
    IsConsistent A β ↔ ∃ σ : State A, ∀ h : E, σ h.1 = β h := by
  rw [isConsistent_iff_not_isInconsistent]
  rcases dutch_theorem_finite β with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact ⟨fun hn ↦ (hn h1).elim, fun hs ↦ (h2 hs).elim⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩

end FiniteDutchBook

/-! ### §2.3 Interlude: Logical consistency and de Finetti's consistency
Covers `Corollary 2.3` (``) (`main.tex` `L2512–2687`), including
Mundici's constant-`(-1)` stake argument for `(ii) ⇒ (i)`. -/

section LogicalConsistency
variable {n : ℕ}

/-- A finite set `S` of Boolean formulas in `n` variables is **logically consistent** if some
truth-valuation `v : Fin n → Bool` evaluates every formula in `S` to `true`. -/
def IsFormulaSetConsistent (S : Finset (FreeBooleanAlgebra.Term (Fin n))) : Prop :=
  ∃ v : Fin n → Bool, ∀ φ ∈ S, φ.eval v = true
@[simp, grind =] lemma isFormulaSetConsistent_iff
    {S : Finset (FreeBooleanAlgebra.Term (Fin n))} :
    IsFormulaSetConsistent S ↔ ∃ v : Fin n → Bool, ∀ φ ∈ S, φ.eval v = true := Iff.rfl
/-- A finite set `S` of Boolean formulas **codes** `E : Finset (FreeBooleanAlgebra (Fin n))` if
its quotient image under `FreeBooleanAlgebra.mk` equals `E`. -/
def CodesEventSet (S : Finset (FreeBooleanAlgebra.Term (Fin n)))
    (E : Finset (FreeBooleanAlgebra (Fin n))) : Prop :=
  @Finset.image _ _ (Classical.decEq _) FreeBooleanAlgebra.mk S = E
lemma codesEventSet_iff_coe_image {S : Finset (FreeBooleanAlgebra.Term (Fin n))}
    {E : Finset (FreeBooleanAlgebra (Fin n))} :
    CodesEventSet S E ↔ FreeBooleanAlgebra.mk '' (S : Set (FreeBooleanAlgebra.Term (Fin n))) =
      (E : Set (FreeBooleanAlgebra (Fin n))) := by
  change @Finset.image _ _ (Classical.decEq _) FreeBooleanAlgebra.mk S = E ↔ _
  rw [← Finset.coe_inj, @Finset.coe_image _ _ (Classical.decEq _)]
private lemma codesEventSet_iff_image [DecidableEq (FreeBooleanAlgebra (Fin n))]
    {S : Finset (FreeBooleanAlgebra.Term (Fin n))} {E : Finset (FreeBooleanAlgebra (Fin n))} :
    CodesEventSet S E ↔ S.image FreeBooleanAlgebra.mk = E := by
  rw [codesEventSet_iff_coe_image, ← Finset.coe_inj, Finset.coe_image]

/-- Every finite subset `E` of `FreeBooleanAlgebra (Fin n)` is coded by a finite formula set. -/
theorem exists_codesEventSet (E : Finset (FreeBooleanAlgebra (Fin n))) :
    ∃ E' : Finset (FreeBooleanAlgebra.Term (Fin n)), CodesEventSet E' E := by
  classical
  choose rep hrep using fun h : E ↦ FreeBooleanAlgebra.mk_surjective h.1
  refine ⟨Finset.univ.image rep, codesEventSet_iff_image.mpr ?_⟩
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨_, ⟨h, rfl⟩, rfl⟩; rw [hrep h]; exact h.2,
    fun hx ↦ ⟨rep ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hrep ⟨x, hx⟩⟩⟩
/-- If `E` is coded by a logically consistent formula set `E'`, then the constant-`1` assignment
on `E` extends to `BoundedLatticeHom (FreeBooleanAlgebra (Fin n)) Bool`. -/
theorem exists_boolHom_of_codesEventSet_consistent {E : Finset (FreeBooleanAlgebra (Fin n))}
    (h : ∃ E' : Finset (FreeBooleanAlgebra.Term (Fin n)),
      CodesEventSet E' E ∧ IsFormulaSetConsistent E') :
    ∃ η : BoundedLatticeHom (FreeBooleanAlgebra (Fin n)) Bool,
      ∀ e : E, State.boolToReal (η e.1) = 1 := by
  classical
  rcases h with ⟨E', hcode, v, hv⟩
  refine ⟨FreeBooleanAlgebra.lift v, fun e ↦ ?_⟩
  have he : e.1 ∈ E'.image FreeBooleanAlgebra.mk := (codesEventSet_iff_image.mp hcode).symm ▸ e.2
  obtain ⟨φ, hφE', hφ_eq⟩ := Finset.mem_image.mp he
  rw [← hφ_eq, FreeBooleanAlgebra.lift_bool_apply, FreeBooleanAlgebra.eval_mk, hv φ hφE',
    State.boolToReal_true]
/-- If the constant-`1` assignment on `E` extends to a `{0, 1}`-valued Boolean homomorphism, then
it is de Finetti consistent. -/
theorem isConsistent_const_one_of_exists_boolHom {E : Finset (FreeBooleanAlgebra (Fin n))}
    (h : ∃ η : BoundedLatticeHom (FreeBooleanAlgebra (Fin n)) Bool,
      ∀ e : E, State.boolToReal (η e.1) = 1) :
    IsConsistent (FreeBooleanAlgebra (Fin n)) (fun _ : E ↦ (1 : ℝ)) := by
  rcases h with ⟨η, hη⟩
  exact (isConsistent_iff_exists_state_finite (fun _ : E ↦ (1 : ℝ))).mpr
    ⟨State.ofBoolHom η, fun e ↦ by simpa using hη e⟩
/-- Constant-`(-1)` stake argument: if the constant-`1` book on `E` is de Finetti consistent, then
`E` is coded by a logically consistent finite set of Boolean formulas. -/
theorem exists_codesEventSet_consistent_of_isConsistent_const_one
    {E : Finset (FreeBooleanAlgebra (Fin n))}
    (hcons : IsConsistent (FreeBooleanAlgebra (Fin n)) (fun _ : E ↦ (1 : ℝ))) :
    ∃ E' : Finset (FreeBooleanAlgebra.Term (Fin n)),
      CodesEventSet E' E ∧ IsFormulaSetConsistent E' := by
  classical
  obtain ⟨E', hcode⟩ := exists_codesEventSet E
  by_contra hnot
  have hnot_cons : ¬ IsFormulaSetConsistent E' := fun hc ↦ hnot ⟨E', hcode, hc⟩
  refine ((isConsistent_iff_not_isInconsistent _).mp hcons)
    (isInconsistent_iff.mpr ⟨fun _ : E ↦ (-1 : ℝ), fun η ↦ ?_⟩)
  let v : Fin n → Bool := fun i ↦ η (FreeBooleanAlgebra.of i)
  have hlift : FreeBooleanAlgebra.lift v = η :=
    FreeBooleanAlgebra.hom_ext fun i ↦ FreeBooleanAlgebra.lift_of v i
  have hex_false : ∃ φ ∈ E', φ.eval v = false := by
    by_contra hall; push Not at hall
    exact hnot_cons ⟨v, fun φ hφ ↦ Bool.eq_true_of_not_eq_false (hall φ hφ)⟩
  obtain ⟨φ₀, hφ₀, hev₀⟩ := hex_false
  have hx₀ : FreeBooleanAlgebra.mk φ₀ ∈ E :=
    codesEventSet_iff_image.mp hcode ▸ Finset.mem_image_of_mem _ hφ₀
  let e₀ : E := ⟨FreeBooleanAlgebra.mk φ₀, hx₀⟩
  have hη_e₀ : η e₀.1 = false := by
    rw [← hlift, FreeBooleanAlgebra.lift_bool_apply, FreeBooleanAlgebra.eval_mk, hev₀]
  refine Finset.sum_neg' (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · rcases State.boolToReal_mem_zero_one (η e.1) with h0 | h1 <;> linarith
  · rw [hη_e₀, State.boolToReal_false]; norm_num

/-- **Logical consistency vs. de Finetti consistency**: for any finite subset `E` of
`FreeBooleanAlgebra (Fin n)` and the constant-`1` book `β = 1` on `E`, the following four
conditions are equivalent:
- `(i)` `E` is coded by a logically consistent finite set `E'` of Boolean formulas;
- `(ii)` `β = 1` is de Finetti consistent in `FreeBooleanAlgebra (Fin n)`;
- `(iii)` `β = 1` extends to `BoundedLatticeHom (FreeBooleanAlgebra (Fin n)) Bool`;
- `(iv)` `β = 1` extends to a state on `FreeBooleanAlgebra (Fin n)`. -/
theorem justification_logical_consistency (E : Finset (FreeBooleanAlgebra (Fin n))) :
    List.TFAE
      [∃ E' : Finset (FreeBooleanAlgebra.Term (Fin n)),
          CodesEventSet E' E ∧ IsFormulaSetConsistent E',
       IsConsistent (FreeBooleanAlgebra (Fin n)) (fun _ : E ↦ (1 : ℝ)),
       ∃ η : BoundedLatticeHom (FreeBooleanAlgebra (Fin n)) Bool,
          ∀ h : E, State.boolToReal (η h.1) = 1,
       ∃ σ : State (FreeBooleanAlgebra (Fin n)), ∀ h : E, σ h.1 = 1] := by
  tfae_have 1 → 3 := exists_boolHom_of_codesEventSet_consistent
  tfae_have 3 → 2 := isConsistent_const_one_of_exists_boolHom
  tfae_have 2 → 1 := exists_codesEventSet_consistent_of_isConsistent_const_one
  tfae_have 2 ↔ 4 := isConsistent_iff_exists_state_finite (fun _ : E ↦ (1 : ℝ))
  tfae_finish
/-- Equivalence between logical consistency of a coding formula set and de Finetti consistency of
the constant-`1` book. -/
theorem codesEventSet_consistent_iff_isConsistent (E : Finset (FreeBooleanAlgebra (Fin n))) :
    (∃ E' : Finset (FreeBooleanAlgebra.Term (Fin n)),
      CodesEventSet E' E ∧ IsFormulaSetConsistent E') ↔
      IsConsistent (FreeBooleanAlgebra (Fin n)) (fun _ : E ↦ (1 : ℝ)) :=
  ⟨fun h ↦ isConsistent_const_one_of_exists_boolHom
    (exists_boolHom_of_codesEventSet_consistent h),
    exists_codesEventSet_consistent_of_isConsistent_const_one⟩
/-- Equivalence between logical consistency of a coding formula set and extendability to a
`{0, 1}`-valued Boolean homomorphism. -/
theorem codesEventSet_consistent_iff_exists_boolHom (E : Finset (FreeBooleanAlgebra (Fin n))) :
    (∃ E' : Finset (FreeBooleanAlgebra.Term (Fin n)),
      CodesEventSet E' E ∧ IsFormulaSetConsistent E') ↔
      ∃ η : BoundedLatticeHom (FreeBooleanAlgebra (Fin n)) Bool,
        ∀ h : E, State.boolToReal (η h.1) = 1 :=
  ⟨exists_boolHom_of_codesEventSet_consistent, fun h ↦
    exists_codesEventSet_consistent_of_isConsistent_const_one
      (isConsistent_const_one_of_exists_boolHom h)⟩
/-- Equivalence between de Finetti consistency of the constant-`1` book and extendability to a
`{0, 1}`-valued Boolean homomorphism. -/
theorem isConsistent_const_one_iff_exists_boolHom (E : Finset (FreeBooleanAlgebra (Fin n))) :
    IsConsistent (FreeBooleanAlgebra (Fin n)) (fun _ : E ↦ (1 : ℝ)) ↔
      ∃ η : BoundedLatticeHom (FreeBooleanAlgebra (Fin n)) Bool,
        ∀ h : E, State.boolToReal (η h.1) = 1 :=
  ⟨fun h ↦ exists_boolHom_of_codesEventSet_consistent
    (exists_codesEventSet_consistent_of_isConsistent_const_one h),
    isConsistent_const_one_of_exists_boolHom⟩
/-- Equivalence between de Finetti consistency of the constant-`1` book and extendability to a
state of `FreeBooleanAlgebra (Fin n)`. -/
theorem isConsistent_const_one_iff_exists_state (E : Finset (FreeBooleanAlgebra (Fin n))) :
    IsConsistent (FreeBooleanAlgebra (Fin n)) (fun _ : E ↦ (1 : ℝ)) ↔
      ∃ σ : State (FreeBooleanAlgebra (Fin n)), ∀ h : E, σ h.1 = 1 :=
  isConsistent_iff_exists_state_finite (fun _ : E ↦ (1 : ℝ))
/-- Equivalence between homomorphism extendability (assigning `true` to every event in `E`) and
state extendability (assigning `1` to every event in `E`). -/
theorem exists_boolHom_eq_true_iff_exists_state_eq_one (E : Finset (FreeBooleanAlgebra (Fin n))) :
    (∃ η : BoundedLatticeHom (FreeBooleanAlgebra (Fin n)) Bool, ∀ h : E, η h.1 = true) ↔
      ∃ σ : State (FreeBooleanAlgebra (Fin n)), ∀ h : E, σ h.1 = 1 := by
  have hbool : (∃ η : BoundedLatticeHom (FreeBooleanAlgebra (Fin n)) Bool,
      ∀ h : E, η h.1 = true) ↔
      ∃ η : BoundedLatticeHom (FreeBooleanAlgebra (Fin n)) Bool,
        ∀ h : E, State.boolToReal (η h.1) = 1 :=
    exists_congr fun η ↦ forall_congr' fun h ↦ by cases η h.1 <;> simp
  exact hbool.trans ((isConsistent_const_one_iff_exists_boolHom E).symm.trans
    (isConsistent_const_one_iff_exists_state E))

end LogicalConsistency

end Papers.arxiv_2107_00250
