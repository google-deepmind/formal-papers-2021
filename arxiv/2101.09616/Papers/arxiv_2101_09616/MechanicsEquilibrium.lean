module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay B. Harish, Vijay Nandurdikar, Shubham
   Deshpande, Stephanie Andress, "Mathematics of stable tensegrity structures",
   arXiv:2101.09616, https://arxiv.org/abs/2101.09616, DOI: https://doi.org/10.46298/jtcam.7337.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RigidMotion

/-!
# Mechanics and Static Equilibrium of $n$-Rod Tensegrity Frameworks

This module formalizes the rod/string geometry, compressive and tensile forces, static equilibrium,
linearized distance-change constraint covectors, and rigid-body gauge functionals for
three-dimensional $n$-rod tensegrity structures (`arXiv:2101.09616v4`) in Lean with standard
axioms.

An $n$-rod tensegrity framework in $\mathbb{R}^3$ consists of $2n$ endpoint positions
$p \colon \mathrm{Fin}(2n) \to \mathbb{R}^3$, where rod $r \in \mathrm{Fin}\,n$ joins the vertex
pair $(2r, 2r + 1)$ and $\sigma$ strings join pairs of endpoints belonging to distinct rods.

## Main declarations

* **Rod indexing and member geometry**:
  - `Papers.arxiv_2101_09616.rodEnd0`, `Papers.arxiv_2101_09616.rodEnd1`,
    `Papers.arxiv_2101_09616.rodOfVertex`, `Papers.arxiv_2101_09616.rodPartner`,
    `Papers.arxiv_2101_09616.IsDistinctRodPair`, `Papers.arxiv_2101_09616.stringNeighbors`:
    rod endpoint maps, vertex-to-rod projection, partner involution $2r \leftrightarrow 2r + 1$,
    distinct-rod string admissibility, and vertex string-neighbor sets.
  - `Papers.arxiv_2101_09616.edgeVec`, `Papers.arxiv_2101_09616.edgeModulus`,
    `Papers.arxiv_2101_09616.unitEdgeVec`: edge vectors $\mathbf{v}_{i,j} = p_j - p_i$, lengths
    $m_{i,j} = \|\mathbf{v}_{i,j}\|$, and unit directions $\hat{\mathbf{v}}_{i,j}$, with
    antisymmetry and unit-norm properties.
* **Compressive/tensile forces and static equilibrium**:
  - `Papers.arxiv_2101_09616.rodForceDensity`, `Papers.arxiv_2101_09616.rodForceVec`,
    `Papers.arxiv_2101_09616.stringForceDensity`, `Papers.arxiv_2101_09616.stringForceVec`,
    `Papers.arxiv_2101_09616.IsInStaticEquilibrium`: member force vectors, force densities, and
    vertex static equilibrium $\mathbf{r}_i = \sum_{j \in \mathcal{S}_i} \mathbf{t}_{i,j}$.
  - `Papers.arxiv_2101_09616.selfStressCovector_eq_zero_iff_vertexBalance`,
    `Papers.arxiv_2101_09616.isInStaticEquilibrium_iff_selfStressCovector_eq_zero`: exact
    equivalence between the covector self-stress identity and vertex force balance.
* **Constraint covectors and rigid-body gauge functionals**:
  - `Papers.arxiv_2101_09616.unitEdgeCovector`, `Papers.arxiv_2101_09616.edgeCovector`,
    `Papers.arxiv_2101_09616.IsAdmissibleDisplacement`: normalized and unnormalized first-order
    distance-change covectors and mixed rod-equality / string-inequality admissibility.
  - `Papers.arxiv_2101_09616.rigidTransMotion`, `Papers.arxiv_2101_09616.rigidRotMotion`,
    `Papers.arxiv_2101_09616.netTransCovector`,
    `Papers.arxiv_2101_09616.inv_two_mul_netTransCovector_eq_centroid_apply`,
    `Papers.arxiv_2101_09616.netRotCovector`, `Papers.arxiv_2101_09616.IsGaugeOrthogonal`,
    `Papers.arxiv_2101_09616.sum_rigidGauge_mul_eq_sum_norm_sq`,
    `Papers.arxiv_2101_09616.linearIndependent_rigidBodyMotions_and_gauge`,
    `Papers.arxiv_2101_09616.finrank_trivialFlexSubmodule_eq_six`: canonical translation and
    linearized axis-rotation modes, net centroid-translation and axis-turn covectors, kernel
    inclusion of `EuclideanGeometry.trivialFlexSubmodule`, and trivial-motion gauge annihilation on
    non-collinear configurations.

## Source correspondence

* Section 4 (`Section4a/section4a.tex`, L1--28, Eqs. (22)--(26)): `rodEnd0`, `rodEnd1`,
  `rodOfVertex`, `rodPartner`, `IsDistinctRodPair`, `stringNeighbors`, `edgeVec`, `edgeModulus`,
  `unitEdgeVec`, `rodForceDensity`, `rodForceVec`, `stringForceDensity`, `stringForceVec`,
  `IsInStaticEquilibrium`, `selfStressCovector_eq_zero_iff_vertexBalance`,
  `isInStaticEquilibrium_iff_selfStressCovector_eq_zero`.
* Subsection 4.1 (`Section4a/section4a.tex`, L29--55, Eqs. (27)--(29)): `unitEdgeCovector`,
  `edgeCovector`, `IsAdmissibleDisplacement`, `rigidTransMotion`, `axisRotVec`, `rigidRotMotion`,
  `netTransCovector`, `inv_two_mul_netTransCovector_eq_centroid_apply`, `netRotCovector`,
  `IsGaugeOrthogonal`, `edgeCovector_eq_zero_of_mem_trivialFlexSubmodule`,
  `trivialFlexSubmodule_eq_span_rigidMotions`, `eq_zero_of_mem_trivialFlexSubmodule_of_gauge`,
  `linearIndependent_rigidBodyMotions_and_gauge`, `finrank_trivialFlexSubmodule_eq_six`.

## Formalization Notes

* **Sign convention between vertex equilibrium and self-stress rod scalars
  (`Section4a/section4a.tex` L16--18, L26, L63, L91, `arXiv:2101.09616v4`)**: In the member force
  definitions, $\mathbf{r}_{2r} = \tilde{c}_r (p_{2r+1} - p_{2r})$ and $\mathbf{t}_{i,j} =
  \tilde{t}_{i,j} (p_j - p_i)$, so vertex equilibrium $\mathbf{r}_i =
  \sum_{j \in \mathcal{S}_i} \mathbf{t}_{i,j}$ means that a compressed rod with $c_r > 0$
  ($\tilde{c}_r > 0$) balances stretched strings with $t_{i,j} > 0$ ($\tilde{t}_{i,j} > 0$). In
  the covector self-stress sum $\sum_r \rho_r [C_{2r,2r+1}] + \sum_{\{i,j\} \in \mathcal{S}}
  a_{i,j} [C_{i,j}] = 0$ where $[C_{i,j}]\delta\mathbf{p} = (p_j - p_i) \cdot
  (\delta\mathbf{p}_j - \delta\mathbf{p}_i)$, evaluating against standard basis perturbations
  yields $(-\rho_r)(p_{2r+1} - p_{2r}) = \sum_{j \in \mathcal{S}_{2r}} a_{2r,j}(p_j - p_{2r})$,
  so $\rho_r = -\tilde{c}_r = -c_r / \|\mathbf{v}_{2r,2r+1}\|$ (negative in compression) rather
  than $+\tilde{c}_r$ as written on L91.
* **Index and block-sign typos in constraint display formulas (`Section4a/section4a.tex` L32,
  L38--50, `arXiv:2101.09616v4`)**: L32 writes 1-based indices
  $(\delta\mathbf{p}_1, \dots, \delta\mathbf{p}_{2n})$ whereas L2 and L39--45 use 0-based indices
  $0, \dots, 2n - 1$; L38 and L50 swap the block signs of $\hat{\mathbf{v}}_{i,j} \cdot
  \delta\mathbf{p}_j + \hat{\mathbf{v}}_{j,i} \cdot \delta\mathbf{p}_i$ (which places
  $\hat{\mathbf{v}}_{j,i} = -\hat{\mathbf{v}}_{i,j}$ at block $3i$ and $+\hat{\mathbf{v}}_{i,j}$
  at block $3j$).
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2101_09616

/-! ### Rod endpoint maps, string pairs, and member vectors -/

/-- First endpoint index $2r \in \mathrm{Fin}(2n)$ of rod $r \in \mathrm{Fin}\,n$. -/
def rodEnd0 {n : ℕ} (r : Fin n) : Fin (2 * n) :=
  ⟨2 * r.1, by omega⟩

/-- Definitional unfolding of `rodEnd0`. -/
theorem rodEnd0_def {n : ℕ} (r : Fin n) :
    rodEnd0 r = ⟨2 * r.1, by omega⟩ := rfl

/-- Underlying natural-number value of `rodEnd0 r`. -/
@[simp, grind =]
theorem val_rodEnd0 {n : ℕ} (r : Fin n) :
    (rodEnd0 r).1 = 2 * r.1 := rfl

/-- Second endpoint index $2r + 1 \in \mathrm{Fin}(2n)$ of rod $r \in \mathrm{Fin}\,n$. -/
def rodEnd1 {n : ℕ} (r : Fin n) : Fin (2 * n) :=
  ⟨2 * r.1 + 1, by omega⟩

/-- Definitional unfolding of `rodEnd1`. -/
theorem rodEnd1_def {n : ℕ} (r : Fin n) :
    rodEnd1 r = ⟨2 * r.1 + 1, by omega⟩ := rfl

/-- Underlying natural-number value of `rodEnd1 r`. -/
@[simp, grind =]
theorem val_rodEnd1 {n : ℕ} (r : Fin n) :
    (rodEnd1 r).1 = 2 * r.1 + 1 := rfl

/-- Rod index $\lfloor i / 2 \rfloor \in \mathrm{Fin}\,n$ containing endpoint
$i \in \mathrm{Fin}(2n)$. -/
def rodOfVertex {n : ℕ} (i : Fin (2 * n)) : Fin n :=
  ⟨i.1 / 2, by omega⟩

/-- Definitional unfolding of `rodOfVertex`. -/
theorem rodOfVertex_def {n : ℕ} (i : Fin (2 * n)) :
    rodOfVertex i = ⟨i.1 / 2, by omega⟩ := rfl

/-- Underlying natural-number value of `rodOfVertex i`. -/
@[simp, grind =]
theorem val_rodOfVertex {n : ℕ} (i : Fin (2 * n)) :
    (rodOfVertex i).1 = i.1 / 2 := rfl

/-- Opposite endpoint on the same rod as $i \in \mathrm{Fin}(2n)$, swapping $2r$ and $2r + 1$. -/
def rodPartner {n : ℕ} (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * (i.1 / 2) + (1 - i.1 % 2), by omega⟩

/-- Definitional unfolding of `rodPartner`. -/
theorem rodPartner_def {n : ℕ} (i : Fin (2 * n)) :
    rodPartner i = ⟨2 * (i.1 / 2) + (1 - i.1 % 2), by omega⟩ := rfl

/-- Underlying natural-number value of `rodPartner i`. -/
@[simp, grind =]
theorem val_rodPartner {n : ℕ} (i : Fin (2 * n)) :
    (rodPartner i).1 = 2 * (i.1 / 2) + (1 - i.1 % 2) := rfl

/-- `rodOfVertex` sends `rodEnd0 r` back to `r`. -/
@[simp, grind =]
theorem rodOfVertex_rodEnd0 {n : ℕ} (r : Fin n) :
    rodOfVertex (rodEnd0 r) = r := by
  ext; simp

/-- `rodOfVertex` sends `rodEnd1 r` back to `r`. -/
@[simp, grind =]
theorem rodOfVertex_rodEnd1 {n : ℕ} (r : Fin n) :
    rodOfVertex (rodEnd1 r) = r := by
  ext; simp; omega

/-- `rodPartner` swaps `rodEnd0 r` to `rodEnd1 r`. -/
@[simp, grind =]
theorem rodPartner_rodEnd0 {n : ℕ} (r : Fin n) :
    rodPartner (rodEnd0 r) = rodEnd1 r := by
  ext; simp

/-- `rodPartner` swaps `rodEnd1 r` to `rodEnd0 r`. -/
@[simp, grind =]
theorem rodPartner_rodEnd1 {n : ℕ} (r : Fin n) :
    rodPartner (rodEnd1 r) = rodEnd0 r := by
  ext; simp; omega

/-- `rodPartner` is an involution on `Fin (2 * n)`. -/
@[simp, grind =]
theorem rodPartner_rodPartner {n : ℕ} (i : Fin (2 * n)) :
    rodPartner (rodPartner i) = i := by
  ext; simp; omega

/-- Every endpoint is distinct from its rod partner. -/
theorem rodPartner_ne_self {n : ℕ} (i : Fin (2 * n)) :
    rodPartner i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [val_rodPartner] at hval
  omega

/-- An endpoint and its rod partner lie on the same rod. -/
@[simp, grind =]
theorem rodOfVertex_rodPartner {n : ℕ} (i : Fin (2 * n)) :
    rodOfVertex (rodPartner i) = rodOfVertex i := by
  ext; simp; omega

/-- Every vertex $i \in \mathrm{Fin}(2n)$ is either the first or the second endpoint of its rod. -/
theorem eq_rodEnd0_or_eq_rodEnd1 {n : ℕ} (i : Fin (2 * n)) :
    i = rodEnd0 (rodOfVertex i) ∨ i = rodEnd1 (rodOfVertex i) := by
  by_cases h : i.1 % 2 = 0
  · left; ext; simp; omega
  · right; ext; simp; omega

/-- Two endpoints lie on the same rod iff they are equal or rod partners. -/
theorem rodOfVertex_eq_iff {n : ℕ} {i j : Fin (2 * n)} :
    rodOfVertex i = rodOfVertex j ↔ i = j ∨ j = rodPartner i := by
  simp only [Fin.ext_iff, val_rodOfVertex, val_rodPartner]
  omega

/-- `rodEnd0` is injective. -/
theorem rodEnd0_injective {n : ℕ} : Function.Injective (rodEnd0 (n := n)) := by
  intro r₁ r₂ h
  have hv := congrArg Fin.val h
  simp only [val_rodEnd0] at hv
  ext; omega

/-- `rodEnd1` is injective. -/
theorem rodEnd1_injective {n : ℕ} : Function.Injective (rodEnd1 (n := n)) := by
  intro r₁ r₂ h
  have hv := congrArg Fin.val h
  simp only [val_rodEnd1] at hv
  ext; omega

/-- First and second rod endpoints are never equal. -/
theorem rodEnd0_ne_rodEnd1 {n : ℕ} (r₁ r₂ : Fin n) :
    rodEnd0 r₁ ≠ rodEnd1 r₂ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [val_rodEnd0, val_rodEnd1] at hv
  omega

/-- Partition of a sum over all $2n$ vertices into sums over `rodEnd0 r` and `rodEnd1 r`. -/
theorem sum_fin_two_mul {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (2 * n) → M) :
    ∑ i : Fin (2 * n), f i = ∑ r : Fin n, (f (rodEnd0 r) + f (rodEnd1 r)) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim rodEnd0 rodEnd1
      invFun := fun i ↦ if i.1 % 2 = 0 then Sum.inl (rodOfVertex i) else Sum.inr (rodOfVertex i)
      left_inv := fun x ↦ by
        rcases x with r | r
        · simp [Sum.elim_inl]
        · have hodd : (rodEnd1 r).1 % 2 ≠ 0 := by simp
          change (if (rodEnd1 r).1 % 2 = 0 then Sum.inl (rodOfVertex (rodEnd1 r))
            else Sum.inr (rodOfVertex (rodEnd1 r))) = Sum.inr r
          split_ifs with h
          · exact (hodd h).elim
          · rw [rodOfVertex_rodEnd1]
      right_inv := fun i ↦ by
        dsimp only
        split_ifs with h
        · simp only [Sum.elim_inl]; ext; simp; omega
        · simp only [Sum.elim_inr]; ext; simp; omega }
  rw [← Equiv.sum_comp e f]
  simp [e, Fintype.sum_sum_type, Finset.sum_add_distrib]

/-- An ordered endpoint pair $e = (i, j)$ is an admissible string pair if $i < j$ and $i, j$
belong to different rods. -/
def IsDistinctRodPair {n : ℕ} (e : Fin (2 * n) × Fin (2 * n)) : Prop :=
  e.1 < e.2 ∧ rodOfVertex e.1 ≠ rodOfVertex e.2

/-- Definitional unfolding of `IsDistinctRodPair`. -/
theorem isDistinctRodPair_def {n : ℕ} (e : Fin (2 * n) × Fin (2 * n)) :
    IsDistinctRodPair e = (e.1 < e.2 ∧ rodOfVertex e.1 ≠ rodOfVertex e.2) := rfl

/-- Equivalence characterization of `IsDistinctRodPair`. -/
@[simp, grind =]
theorem isDistinctRodPair_iff {n : ℕ} {e : Fin (2 * n) × Fin (2 * n)} :
    IsDistinctRodPair e ↔ e.1 < e.2 ∧ rodOfVertex e.1 ≠ rodOfVertex e.2 := Iff.rfl

/-- Every admissible string pair has distinct endpoints. -/
theorem IsDistinctRodPair.ne {n : ℕ} {e : Fin (2 * n) × Fin (2 * n)}
    (he : IsDistinctRodPair e) : e.1 ≠ e.2 :=
  ne_of_lt he.1

/-- An admissible string pair cannot join two endpoints of the same rod. -/
theorem IsDistinctRodPair.ne_rodPartner {n : ℕ} {e : Fin (2 * n) × Fin (2 * n)}
    (he : IsDistinctRodPair e) : e.2 ≠ rodPartner e.1 := by
  intro h
  have hrod := congrArg rodOfVertex h
  rw [rodOfVertex_rodPartner] at hrod
  exact he.2 hrod.symm

/-- Given an indexed family $S \colon \mathrm{Fin}\,\sigma \to \mathrm{Fin}(2n) \times
\mathrm{Fin}(2n)$ of string pairs, `stringNeighbors S i` is the set $\mathcal{S}_i$ of endpoints
$j$ joined to $i$ by some string in $S$. -/
def stringNeighbors {n σ : ℕ} (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (i : Fin (2 * n)) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun j ↦ ∃ k : Fin σ, S k = (i, j) ∨ S k = (j, i)

/-- Definitional unfolding of `stringNeighbors`. -/
theorem stringNeighbors_def {n σ : ℕ} (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (i : Fin (2 * n)) :
    stringNeighbors S i =
      Finset.univ.filter fun j ↦ ∃ k : Fin σ, S k = (i, j) ∨ S k = (j, i) := rfl

/-- Membership characterization of `stringNeighbors S i`. -/
@[simp, grind =]
theorem mem_stringNeighbors_iff {n σ : ℕ} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    {i j : Fin (2 * n)} :
    j ∈ stringNeighbors S i ↔ ∃ k : Fin σ, S k = (i, j) ∨ S k = (j, i) := by
  simp [stringNeighbors]

/-- Directed vector $\mathbf{v}_{i,j} = p_j - p_i \in \mathbb{R}^3$ from endpoint $i$ to
endpoint $j$. -/
def edgeVec {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) : EuclideanSpace ℝ (Fin 3) :=
  p j - p i

/-- Definitional unfolding of `edgeVec`. -/
theorem edgeVec_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    edgeVec p i j = p j - p i := rfl

/-- Coordinate evaluation of `edgeVec p i j`. -/
@[simp, grind =]
theorem edgeVec_apply {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) (c : Fin 3) :
    edgeVec p i j c = p j c - p i c := rfl

/-- Antisymmetry $\mathbf{v}_{j,i} = -\mathbf{v}_{i,j}$ of directed member vectors. -/
theorem edgeVec_swap {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    edgeVec p j i = -edgeVec p i j :=
  (neg_sub (p j) (p i)).symm

/-- Self-edge vector $\mathbf{v}_{i,i} = 0$. -/
@[simp, grind =]
theorem edgeVec_self {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i : Fin (2 * n)) :
    edgeVec p i i = 0 :=
  sub_self (p i)

/-- Euclidean length $m_{i,j} = \|\mathbf{v}_{i,j}\|$ between endpoints $i$ and $j$. -/
noncomputable def edgeModulus {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) : ℝ :=
  ‖edgeVec p i j‖

/-- Definitional unfolding of `edgeModulus`. -/
theorem edgeModulus_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    edgeModulus p i j = ‖edgeVec p i j‖ := rfl

/-- Symmetry $m_{j,i} = m_{i,j}$ of member lengths. -/
theorem edgeModulus_swap {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    edgeModulus p j i = edgeModulus p i j := by
  rw [edgeModulus_def, edgeVec_swap, norm_neg, ← edgeModulus_def]

/-- Member length $m_{i,j}$ is nonnegative. -/
theorem edgeModulus_nonneg {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    0 ≤ edgeModulus p i j :=
  norm_nonneg _

/-- Member length $m_{i,j}$ is strictly positive iff $p_i \ne p_j$. -/
@[simp, grind =]
theorem edgeModulus_pos_iff {n : ℕ} {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    {i j : Fin (2 * n)} :
    0 < edgeModulus p i j ↔ p i ≠ p j := by
  rw [edgeModulus_def, edgeVec_def, norm_pos_iff, sub_ne_zero, ne_comm]

/-- Unit direction vector $\hat{\mathbf{v}}_{i,j} = m_{i,j}^{-1} \mathbf{v}_{i,j}$ from endpoint
$i$ to endpoint $j$ (equal to $0$ when $p_i = p_j$). -/
noncomputable def unitEdgeVec {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) : EuclideanSpace ℝ (Fin 3) :=
  (edgeModulus p i j)⁻¹ • edgeVec p i j

/-- Definitional unfolding of `unitEdgeVec`. -/
theorem unitEdgeVec_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    unitEdgeVec p i j = (edgeModulus p i j)⁻¹ • edgeVec p i j := rfl

/-- Antisymmetry $\hat{\mathbf{v}}_{j,i} = -\hat{\mathbf{v}}_{i,j}$ of unit member vectors. -/
theorem unitEdgeVec_swap {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    unitEdgeVec p j i = -unitEdgeVec p i j := by
  rw [unitEdgeVec_def, edgeModulus_swap, edgeVec_swap, smul_neg, ← unitEdgeVec_def]

/-- Whenever $p_i \ne p_j$, the unit direction $\hat{\mathbf{v}}_{i,j}$ has Euclidean norm $1$. -/
theorem norm_unitEdgeVec {n : ℕ} {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    {i j : Fin (2 * n)} (hne : p i ≠ p j) :
    ‖unitEdgeVec p i j‖ = 1 := by
  have hm : 0 < edgeModulus p i j := edgeModulus_pos_iff.mpr hne
  rw [unitEdgeVec_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm),
    ← edgeModulus_def, inv_mul_cancel₀ hm.ne']

/-! ### Compressive rod forces, tensile string forces, and static equilibrium -/

/-- Force density $\tilde{c}_r = c_r / \|\mathbf{v}_{2r,2r+1}\|$ of rod $r$. -/
noncomputable def rodForceDensity {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (c : Fin n → ℝ) (r : Fin n) : ℝ :=
  c r / edgeModulus p (rodEnd0 r) (rodEnd1 r)

/-- Definitional unfolding of `rodForceDensity`. -/
theorem rodForceDensity_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (c : Fin n → ℝ) (r : Fin n) :
    rodForceDensity p c r = c r / edgeModulus p (rodEnd0 r) (rodEnd1 r) := rfl

/-- Rod compressive force vector $\mathbf{r}_i = c_{r(i)} \hat{\mathbf{v}}_{i, \mathrm{partner}(i)}$
acting on endpoint $i \in \mathrm{Fin}(2n)$. -/
noncomputable def rodForceVec {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (c : Fin n → ℝ) (i : Fin (2 * n)) : EuclideanSpace ℝ (Fin 3) :=
  c (rodOfVertex i) • unitEdgeVec p i (rodPartner i)

/-- Definitional unfolding of `rodForceVec`. -/
theorem rodForceVec_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (c : Fin n → ℝ) (i : Fin (2 * n)) :
    rodForceVec p c i = c (rodOfVertex i) • unitEdgeVec p i (rodPartner i) := rfl

/-- $\mathbf{r}_{2r} = \tilde{c}_r \mathbf{v}_{2r,2r+1}$. -/
theorem rodForceVec_rodEnd0 {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (c : Fin n → ℝ) (r : Fin n) :
    rodForceVec p c (rodEnd0 r) = rodForceDensity p c r • edgeVec p (rodEnd0 r) (rodEnd1 r) := by
  rw [rodForceVec_def, rodOfVertex_rodEnd0, rodPartner_rodEnd0, unitEdgeVec_def, smul_smul,
    rodForceDensity_def, div_eq_mul_inv]

/-- $\mathbf{r}_{2r+1} = -\mathbf{r}_{2r}$ at opposite ends of rod $r$. -/
theorem rodForceVec_rodEnd1 {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (c : Fin n → ℝ) (r : Fin n) :
    rodForceVec p c (rodEnd1 r) = -rodForceVec p c (rodEnd0 r) := by
  rw [rodForceVec_def, rodForceVec_def, rodOfVertex_rodEnd1, rodOfVertex_rodEnd0,
    rodPartner_rodEnd1, rodPartner_rodEnd0, unitEdgeVec_swap, smul_neg]

/-- $\mathbf{r}_{\mathrm{partner}(i)} = -\mathbf{r}_i$ at every vertex $i$. -/
theorem rodForceVec_rodPartner {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (c : Fin n → ℝ) (i : Fin (2 * n)) :
    rodForceVec p c (rodPartner i) = -rodForceVec p c i := by
  rcases eq_rodEnd0_or_eq_rodEnd1 i with h | h <;> rw [h]
  · rw [rodPartner_rodEnd0, rodForceVec_rodEnd1]
  · rw [rodPartner_rodEnd1, rodForceVec_rodEnd1, neg_neg]

/-- String force density $\tilde{t}_{i,j} = t_{i,j} / \|\mathbf{v}_{i,j}\|$. -/
noncomputable def stringForceDensity {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (t : Fin (2 * n) → Fin (2 * n) → ℝ) (i j : Fin (2 * n)) : ℝ :=
  t i j / edgeModulus p i j

/-- Definitional unfolding of `stringForceDensity`. -/
theorem stringForceDensity_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (t : Fin (2 * n) → Fin (2 * n) → ℝ) (i j : Fin (2 * n)) :
    stringForceDensity p t i j = t i j / edgeModulus p i j := rfl

/-- String tensile force vector $\mathbf{t}_{i,j} = t_{i,j} \hat{\mathbf{v}}_{i,j}$ exerted along
string $(i, j)$. -/
noncomputable def stringForceVec {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (t : Fin (2 * n) → Fin (2 * n) → ℝ) (i j : Fin (2 * n)) : EuclideanSpace ℝ (Fin 3) :=
  t i j • unitEdgeVec p i j

/-- Definitional unfolding of `stringForceVec`. -/
theorem stringForceVec_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (t : Fin (2 * n) → Fin (2 * n) → ℝ) (i j : Fin (2 * n)) :
    stringForceVec p t i j = t i j • unitEdgeVec p i j := rfl

/-- Rewriting $\mathbf{t}_{i,j}$ in terms of force density $\tilde{t}_{i,j}$ and
$\mathbf{v}_{i,j}$. -/
theorem stringForceVec_eq_density_smul {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (t : Fin (2 * n) → Fin (2 * n) → ℝ) (i j : Fin (2 * n)) :
    stringForceVec p t i j = stringForceDensity p t i j • edgeVec p i j := by
  rw [stringForceVec_def, unitEdgeVec_def, smul_smul, stringForceDensity_def, div_eq_mul_inv]

/-- When tension magnitudes are symmetric ($t_{j,i} = t_{i,j}$), string force vectors satisfy
$\mathbf{t}_{j,i} = -\mathbf{t}_{i,j}$. -/
theorem stringForceVec_swap {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    {t : Fin (2 * n) → Fin (2 * n) → ℝ} (ht : ∀ i j, t j i = t i j)
    (i j : Fin (2 * n)) :
    stringForceVec p t j i = -stringForceVec p t i j := by
  rw [stringForceVec_def, ht i j, unitEdgeVec_swap, smul_neg, ← stringForceVec_def]

/-- Static equilibrium of an $n$-rod framework $(p, S)$ under compressive rod forces $c$ and
tensile string forces $t$: at every vertex $i$,
$\mathbf{r}_i = \sum_{j \in \mathcal{S}_i} \mathbf{t}_{i,j}$. -/
def IsInStaticEquilibrium {n σ : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (S : Fin σ → Fin (2 * n) × Fin (2 * n)) (c : Fin n → ℝ)
    (t : Fin (2 * n) → Fin (2 * n) → ℝ) : Prop :=
  ∀ i : Fin (2 * n), rodForceVec p c i = ∑ j ∈ stringNeighbors S i, stringForceVec p t i j

/-- Definitional unfolding of `IsInStaticEquilibrium`. -/
theorem isInStaticEquilibrium_def {n σ : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (S : Fin σ → Fin (2 * n) × Fin (2 * n)) (c : Fin n → ℝ)
    (t : Fin (2 * n) → Fin (2 * n) → ℝ) :
    IsInStaticEquilibrium p S c t =
      ∀ i : Fin (2 * n), rodForceVec p c i = ∑ j ∈ stringNeighbors S i, stringForceVec p t i j :=
  rfl

/-- Equivalence characterization of `IsInStaticEquilibrium`. -/
@[simp, grind =]
theorem isInStaticEquilibrium_iff {n σ : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (S : Fin σ → Fin (2 * n) × Fin (2 * n)) (c : Fin n → ℝ)
    (t : Fin (2 * n) → Fin (2 * n) → ℝ) :
    IsInStaticEquilibrium p S c t ↔
      ∀ i : Fin (2 * n), rodForceVec p c i = ∑ j ∈ stringNeighbors S i, stringForceVec p t i j :=
  Iff.rfl

/-! ### Linearized constraint covectors and rigid-body gauge functionals -/

/-- Normalized first-order distance-change covector
$[\hat{C}_{i,j}]\delta\mathbf{p} = \hat{\mathbf{v}}_{i,j} \cdot (\delta\mathbf{p}_j -
\delta\mathbf{p}_i)$. -/
noncomputable def unitEdgeCovector {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) where
  toFun δp := ⟪unitEdgeVec p i j, δp j - δp i⟫_ℝ
  map_add' u v := by
    have hsub : (u + v) j - (u + v) i = (u j - u i) + (v j - v i) := by
      simp only [Pi.add_apply]; abel
    rw [hsub, inner_add_right]
  map_smul' r u := by
    have hsub : (r • u) j - (r • u) i = r • (u j - u i) := by
      simp only [Pi.smul_apply, smul_sub]
    rw [hsub, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]

/-- Definitional unfolding of `unitEdgeCovector`. -/
theorem unitEdgeCovector_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    (unitEdgeCovector p i j : (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) → ℝ) =
      fun δp ↦ ⟪unitEdgeVec p i j, δp j - δp i⟫_ℝ := rfl

/-- Evaluation of `unitEdgeCovector p i j` on a configuration displacement `δp`. -/
@[simp, grind =]
theorem unitEdgeCovector_apply {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) (δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    unitEdgeCovector p i j δp = ⟪unitEdgeVec p i j, δp j - δp i⟫_ℝ := rfl

/-- Symmetry $[\hat{C}_{j,i}] = [\hat{C}_{i,j}]$. -/
theorem unitEdgeCovector_swap {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    unitEdgeCovector p j i = unitEdgeCovector p i j := by
  refine LinearMap.ext fun δp ↦ ?_
  have hsub : δp i - δp j = -(δp j - δp i) := (neg_sub (δp j) (δp i)).symm
  rw [unitEdgeCovector_apply, unitEdgeCovector_apply, unitEdgeVec_swap, hsub, inner_neg_left,
    inner_neg_right, neg_neg]

/-- Unnormalized first-order squared-distance covector
$[C_{i,j}]\delta\mathbf{p} = \mathbf{v}_{i,j} \cdot (\delta\mathbf{p}_j - \delta\mathbf{p}_i)$. -/
noncomputable def edgeCovector {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) where
  toFun δp := ⟪edgeVec p i j, δp j - δp i⟫_ℝ
  map_add' u v := by
    have hsub : (u + v) j - (u + v) i = (u j - u i) + (v j - v i) := by
      simp only [Pi.add_apply]; abel
    rw [hsub, inner_add_right]
  map_smul' r u := by
    have hsub : (r • u) j - (r • u) i = r • (u j - u i) := by
      simp only [Pi.smul_apply, smul_sub]
    rw [hsub, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]

/-- Definitional unfolding of `edgeCovector`. -/
theorem edgeCovector_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    (edgeCovector p i j : (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) → ℝ) =
      fun δp ↦ ⟪edgeVec p i j, δp j - δp i⟫_ℝ := rfl

/-- Evaluation of `edgeCovector p i j` on a configuration displacement `δp`. -/
@[simp, grind =]
theorem edgeCovector_apply {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) (δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    edgeCovector p i j δp = ⟪edgeVec p i j, δp j - δp i⟫_ℝ := rfl

/-- Symmetry $[C_{j,i}] = [C_{i,j}]$ of the unnormalized edge covector. -/
theorem edgeCovector_swap {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (2 * n)) :
    edgeCovector p j i = edgeCovector p i j := by
  refine LinearMap.ext fun δp ↦ ?_
  have hsub : δp i - δp j = -(δp j - δp i) := (neg_sub (δp j) (δp i)).symm
  rw [edgeCovector_apply, edgeCovector_apply, edgeVec_swap, hsub, inner_neg_left,
    inner_neg_right, neg_neg]

/-- Self-edge covector $[C_{i,i}] = 0$. -/
@[simp, grind =]
theorem edgeCovector_self {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i : Fin (2 * n)) :
    edgeCovector p i i = 0 := by
  refine LinearMap.ext fun δp ↦ ?_
  simp

/-- Block-split identity $[C_{i,j}]\delta\mathbf{p} = \mathbf{v}_{i,j} \cdot \delta\mathbf{p}_j +
\mathbf{v}_{j,i} \cdot \delta\mathbf{p}_i$. -/
theorem edgeCovector_eq_inner_add_inner_swap {n : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (i j : Fin (2 * n))
    (δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    edgeCovector p i j δp = ⟪edgeVec p i j, δp j⟫_ℝ + ⟪edgeVec p j i, δp i⟫_ℝ := by
  rw [edgeCovector_apply, inner_sub_right, edgeVec_swap p i j, inner_neg_left, sub_eq_add_neg]

/-- Relation $[\hat{C}_{i,j}] = m_{i,j}^{-1} [C_{i,j}]$. -/
theorem unitEdgeCovector_eq_inv_smul_edgeCovector {n : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (i j : Fin (2 * n)) :
    unitEdgeCovector p i j = (edgeModulus p i j)⁻¹ • edgeCovector p i j := by
  refine LinearMap.ext fun δp ↦ ?_
  simp [unitEdgeVec_def, real_inner_smul_left]

/-- Exact relation $[C_{i,j}] = m_{i,j} [\hat{C}_{i,j}]$ whenever $p_i \ne p_j$. -/
theorem edgeCovector_eq_modulus_smul_unitEdgeCovector {n : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {i j : Fin (2 * n)} (hne : p i ≠ p j) :
    edgeCovector p i j = edgeModulus p i j • unitEdgeCovector p i j := by
  have hm : edgeModulus p i j ≠ 0 := (edgeModulus_pos_iff.mpr hne).ne'
  rw [unitEdgeCovector_eq_inv_smul_edgeCovector, smul_smul, mul_inv_cancel₀ hm, one_smul]

/-- Evaluation of $[C_{i,j}]$ on a single-vertex perturbation `Pi.single k w`. -/
theorem edgeCovector_single {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin (2 * n)) (w : EuclideanSpace ℝ (Fin 3)) (hne : i ≠ j) :
    edgeCovector p i j (Pi.single k w) =
      (if k = j then ⟪edgeVec p i j, w⟫_ℝ else 0) -
        (if k = i then ⟪edgeVec p i j, w⟫_ℝ else 0) := by
  rw [edgeCovector_apply, inner_sub_right, Pi.single_apply, Pi.single_apply]
  by_cases hkj : k = j <;> by_cases hki : k = i
  · exfalso; exact hne (hki.symm.trans hkj)
  · subst hkj; simp [hne, hne.symm]
  · subst hki; simp [hne, hne.symm]
  · simp [hkj, hki, Ne.symm hkj, Ne.symm hki]

/-- A displacement $\delta\mathbf{p}$ is admissible for the linearized rod-equality and
string-inequality constraints of $(p, S)$ iff $[C_{2r,2r+1}]\delta\mathbf{p} = 0$ for every rod
$r$ and $[C_{i,j}]\delta\mathbf{p} \le 0$ for every string $(i, j)$ in $S$. -/
def IsAdmissibleDisplacement {n σ : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ r : Fin n, edgeCovector p (rodEnd0 r) (rodEnd1 r) δp = 0) ∧
    (∀ k : Fin σ, edgeCovector p (S k).1 (S k).2 δp ≤ 0)

/-- Definitional unfolding of `IsAdmissibleDisplacement`. -/
theorem isAdmissibleDisplacement_def {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    IsAdmissibleDisplacement p S δp =
      ((∀ r : Fin n, edgeCovector p (rodEnd0 r) (rodEnd1 r) δp = 0) ∧
        (∀ k : Fin σ, edgeCovector p (S k).1 (S k).2 δp ≤ 0)) := rfl

/-- Equivalence characterization of `IsAdmissibleDisplacement`. -/
@[simp, grind =]
theorem isAdmissibleDisplacement_iff {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    {δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} :
    IsAdmissibleDisplacement p S δp ↔
      (∀ r : Fin n, edgeCovector p (rodEnd0 r) (rodEnd1 r) δp = 0) ∧
        (∀ k : Fin σ, edgeCovector p (S k).1 (S k).2 δp ≤ 0) := Iff.rfl

/-- Bridge theorem linking the covector self-stress identity (with rod scalars $\rho_r$ and
string scalars $a_k$) to vertex-by-vertex force balance:
$\sum_r \rho_r [C_{2r,2r+1}] + \sum_k a_k [C_{S_k}] = 0$ iff at every vertex $i$,
$(-\rho_{\mathrm{rod}(i)}) \mathbf{v}_{i, \mathrm{partner}(i)} =
\sum_{k:\, S_k \ni i} a_k \mathbf{v}_{i, \mathrm{other}(S_k, i)}$. -/
theorem selfStressCovector_eq_zero_iff_vertexBalance {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (hS : ∀ k : Fin σ, (S k).1 ≠ (S k).2)
    (ρ : Fin n → ℝ) (a : Fin σ → ℝ) :
    (∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
        ∑ k : Fin σ, a k • edgeCovector p (S k).1 (S k).2 = 0) ↔
      ∀ i : Fin (2 * n), (-ρ (rodOfVertex i)) • edgeVec p i (rodPartner i) =
        ∑ k : Fin σ,
          (if (S k).1 = i then a k • edgeVec p i (S k).2
           else if (S k).2 = i then a k • edgeVec p i (S k).1 else 0) := by
  have hsingle : ∀ i : Fin (2 * n), ∀ w : EuclideanSpace ℝ (Fin 3),
      (∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
          ∑ k : Fin σ, a k • edgeCovector p (S k).1 (S k).2) (Pi.single i w) =
        ⟪∑ r : Fin n, ρ r • ((if i = rodEnd1 r then edgeVec p (rodEnd0 r) (rodEnd1 r) else 0) -
            (if i = rodEnd0 r then edgeVec p (rodEnd0 r) (rodEnd1 r) else 0)) +
          ∑ k : Fin σ, a k • ((if i = (S k).2 then edgeVec p (S k).1 (S k).2 else 0) -
            (if i = (S k).1 then edgeVec p (S k).1 (S k).2 else 0)), w⟫_ℝ := by
    intro i w
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      inner_add_left, sum_inner, real_inner_smul_left, inner_sub_left]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [edgeCovector_single p (rodEnd0 r) (rodEnd1 r) i w (rodEnd0_ne_rodEnd1 r r)]
      split_ifs with h1 h0
      · exfalso; exact rodEnd0_ne_rodEnd1 r r (h0.symm.trans h1)
      · simp
      · simp
      · simp
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [edgeCovector_single p (S k).1 (S k).2 i w (hS k)]
      split_ifs with h2 h1
      · exfalso; exact hS k (h1.symm.trans h2)
      · simp
      · simp
      · simp
  have hrod : ∀ i : Fin (2 * n),
      (∑ r : Fin n, ρ r • ((if i = rodEnd1 r then edgeVec p (rodEnd0 r) (rodEnd1 r) else 0) -
          (if i = rodEnd0 r then edgeVec p (rodEnd0 r) (rodEnd1 r) else 0))) =
        (-ρ (rodOfVertex i)) • edgeVec p i (rodPartner i) := by
    intro i
    rcases eq_rodEnd0_or_eq_rodEnd1 i with hi | hi
    · have heq : ∀ r : Fin n,
          ρ r • ((if i = rodEnd1 r then edgeVec p (rodEnd0 r) (rodEnd1 r) else 0) -
            (if i = rodEnd0 r then edgeVec p (rodEnd0 r) (rodEnd1 r) else 0)) =
            if r = rodOfVertex i then
              (-ρ (rodOfVertex i)) • edgeVec p i (rodPartner i) else 0 := by
        intro r
        have hne1 : i ≠ rodEnd1 r := by rw [hi]; exact rodEnd0_ne_rodEnd1 _ _
        by_cases hr : r = rodOfVertex i
        · subst hr
          have hp : rodPartner i = rodEnd1 (rodOfVertex i) := by
            conv_lhs => rw [hi]
            rw [rodPartner_rodEnd0]
          have hvec : edgeVec p i (rodPartner i) =
              edgeVec p (rodEnd0 (rodOfVertex i)) (rodEnd1 (rodOfVertex i)) := by
            rw [hp]
            exact congrArg (fun x ↦ edgeVec p x (rodEnd1 (rodOfVertex i))) hi
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne1), ite_eq_left_of_eq_true _ _ (eq_true hi),
            ite_eq_left_of_eq_true _ _ (eq_true rfl), zero_sub, smul_neg, neg_smul, hvec]
        · have hne0 : i ≠ rodEnd0 r := by
            rw [hi]; intro heq0; exact hr (rodEnd0_injective heq0).symm
          simp [hne1, hne0, hr]
      simp_rw [heq]
      simp [Finset.sum_ite_eq']
    · have heq : ∀ r : Fin n,
          ρ r • ((if i = rodEnd1 r then edgeVec p (rodEnd0 r) (rodEnd1 r) else 0) -
            (if i = rodEnd0 r then edgeVec p (rodEnd0 r) (rodEnd1 r) else 0)) =
            if r = rodOfVertex i then
              (-ρ (rodOfVertex i)) • edgeVec p i (rodPartner i) else 0 := by
        intro r
        have hne0 : i ≠ rodEnd0 r := by rw [hi]; exact (rodEnd0_ne_rodEnd1 _ _).symm
        by_cases hr : r = rodOfVertex i
        · subst hr
          have hp : rodPartner i = rodEnd0 (rodOfVertex i) := by
            conv_lhs => rw [hi]
            rw [rodPartner_rodEnd1]
          have hvec : edgeVec p i (rodPartner i) =
              -edgeVec p (rodEnd0 (rodOfVertex i)) (rodEnd1 (rodOfVertex i)) := by
            rw [hp]
            exact (congrArg (fun x ↦ edgeVec p x (rodEnd0 (rodOfVertex i))) hi).trans
              (edgeVec_swap p (rodEnd0 (rodOfVertex i)) (rodEnd1 (rodOfVertex i)))
          rw [ite_eq_left_of_eq_true _ _ (eq_true hi), ite_eq_right_of_eq_false _ _ (eq_false hne0),
            ite_eq_left_of_eq_true _ _ (eq_true rfl), sub_zero, hvec, neg_smul, smul_neg, neg_neg]
        · have hne1 : i ≠ rodEnd1 r := by
            rw [hi]; intro heq1; exact hr (rodEnd1_injective heq1).symm
          simp [hne1, hne0, hr]
      simp_rw [heq]
      simp [Finset.sum_ite_eq']
  have hstr : ∀ i : Fin (2 * n),
      (∑ k : Fin σ, a k • ((if i = (S k).2 then edgeVec p (S k).1 (S k).2 else 0) -
          (if i = (S k).1 then edgeVec p (S k).1 (S k).2 else 0))) =
        -(∑ k : Fin σ,
          (if (S k).1 = i then a k • edgeVec p i (S k).2
           else if (S k).2 = i then a k • edgeVec p i (S k).1 else 0)) := by
    intro i
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : (S k).1 = i
    · have h2 : (S k).2 ≠ i := by rw [← h1]; exact (hS k).symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h2)),
        ite_eq_left_of_eq_true _ _ (eq_true h1.symm),
        ite_eq_left_of_eq_true _ _ (eq_true h1), zero_sub, smul_neg, h1]
    · by_cases h2 : (S k).2 = i
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2.symm),
          ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h1)),
          ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_left_of_eq_true _ _ (eq_true h2), sub_zero, h2, edgeVec_swap, smul_neg]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h2)),
          ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h1)),
          ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2), sub_self, smul_zero, neg_zero]
  constructor
  · intro hsum i
    have hinner : ∀ w : EuclideanSpace ℝ (Fin 3),
        ⟪(-ρ (rodOfVertex i)) • edgeVec p i (rodPartner i) -
          ∑ k : Fin σ,
            (if (S k).1 = i then a k • edgeVec p i (S k).2
             else if (S k).2 = i then a k • edgeVec p i (S k).1 else 0), w⟫_ℝ = 0 := by
      intro w
      have h0 := congrArg (fun φ : Module.Dual ℝ _ ↦ φ (Pi.single i w)) hsum
      rw [LinearMap.zero_apply, hsingle i w, hrod i, hstr i, ← sub_eq_add_neg] at h0
      exact h0
    have hself := hinner ((-ρ (rodOfVertex i)) • edgeVec p i (rodPartner i) -
      ∑ k : Fin σ,
        (if (S k).1 = i then a k • edgeVec p i (S k).2
         else if (S k).2 = i then a k • edgeVec p i (S k).1 else 0))
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself
    exact hself
  · intro hbal
    refine LinearMap.ext fun δp ↦ ?_
    have hdecomp : δp = ∑ i : Fin (2 * n), Pi.single i (δp i) := by
      ext j c
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp, map_sum]
    rw [LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hsingle i (δp i), hrod i, hstr i, ← sub_eq_add_neg, hbal i, sub_self, inner_zero_left]

/-- Exact equivalence between static equilibrium (`rodForceVec p c i = ∑ t_{ij}`) and the
self-stress covector identity when `S` has distinct-rod string pairs,
`ρ r = -rodForceDensity p c r` (the negative rod force density in compression), and `a k` equals
the symmetric string force density `stringForceDensity p t (S k).1 (S k).2`. -/
theorem isInStaticEquilibrium_iff_selfStressCovector_eq_zero {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (hS : ∀ k : Fin σ, IsDistinctRodPair (S k))
    (hSinj : Function.Injective fun k : Fin σ ↦ s((S k).1, (S k).2))
    (c : Fin n → ℝ) (t : Fin (2 * n) → Fin (2 * n) → ℝ)
    (ht : ∀ i j, t j i = t i j) :
    IsInStaticEquilibrium p S c t ↔
      ∑ r : Fin n, (-rodForceDensity p c r) • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
        ∑ k : Fin σ, stringForceDensity p t (S k).1 (S k).2 •
          edgeCovector p (S k).1 (S k).2 = 0 := by
  have hS_ne : ∀ k : Fin σ, (S k).1 ≠ (S k).2 := fun k ↦ (hS k).ne
  rw [selfStressCovector_eq_zero_iff_vertexBalance p S hS_ne]
  have hrod_lhs : ∀ i : Fin (2 * n),
      (-(-rodForceDensity p c (rodOfVertex i))) • edgeVec p i (rodPartner i) =
        rodForceVec p c i := by
    intro i
    rw [neg_neg]
    rcases eq_rodEnd0_or_eq_rodEnd1 i with hi | hi <;> rw [hi]
    · rw [rodOfVertex_rodEnd0, rodPartner_rodEnd0, rodForceVec_rodEnd0]
    · rw [rodOfVertex_rodEnd1, rodPartner_rodEnd1, rodForceVec_rodEnd1, rodForceVec_rodEnd0,
        edgeVec_swap, smul_neg]
  have hstr_rhs : ∀ i : Fin (2 * n),
      (∑ k : Fin σ,
        (if (S k).1 = i then stringForceDensity p t (S k).1 (S k).2 • edgeVec p i (S k).2
         else if (S k).2 = i then stringForceDensity p t (S k).1 (S k).2 • edgeVec p i (S k).1
         else 0)) =
        ∑ j ∈ stringNeighbors S i, stringForceVec p t i j := by
    intro i
    have hinj : ∀ k₁ k₂ : Fin σ,
        ((S k₁).1 = i ∨ (S k₁).2 = i) → ((S k₂).1 = i ∨ (S k₂).2 = i) →
        (if (S k₁).1 = i then (S k₁).2 else (S k₁).1) =
          (if (S k₂).1 = i then (S k₂).2 else (S k₂).1) → k₁ = k₂ := by
      intro k₁ k₂ hk₁ hk₂ heq
      apply hSinj
      rcases hk₁ with h1 | h1 <;> rcases hk₂ with h2 | h2
      · simp only [h1, ↓reduceIte, h2] at heq
        rw [Sym2.eq_iff]
        left
        exact ⟨h1.trans h2.symm, heq⟩
      · have hne2 : (S k₂).1 ≠ i := by rw [← h2]; exact hS_ne k₂
        simp only [h1, ↓reduceIte, hne2] at heq
        rw [Sym2.eq_iff]
        right
        exact ⟨h1.trans h2.symm, heq⟩
      · have hne1 : (S k₁).1 ≠ i := by rw [← h1]; exact hS_ne k₁
        simp only [hne1, ↓reduceIte, h2] at heq
        rw [Sym2.eq_iff]
        right
        exact ⟨heq, h1.trans h2.symm⟩
      · have hne1 : (S k₁).1 ≠ i := by rw [← h1]; exact hS_ne k₁
        have hne2 : (S k₂).1 ≠ i := by rw [← h2]; exact hS_ne k₂
        simp only [hne1, ↓reduceIte, hne2] at heq
        rw [Sym2.eq_iff]
        left
        exact ⟨heq, h1.trans h2.symm⟩
    classical
    let pK := fun k : Fin σ ↦ (S k).1 = i ∨ (S k).2 = i
    let adj : Fin σ → Fin (2 * n) := fun k ↦ if (S k).1 = i then (S k).2 else (S k).1
    have hsum_filter :
        (∑ k : Fin σ,
          (if (S k).1 = i then stringForceDensity p t (S k).1 (S k).2 • edgeVec p i (S k).2
           else if (S k).2 = i then stringForceDensity p t (S k).1 (S k).2 • edgeVec p i (S k).1
           else 0)) =
          ∑ k ∈ Finset.univ.filter pK, stringForceVec p t i (adj k) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : (S k).1 = i
      · simp [adj, h1, stringForceVec_eq_density_smul, stringForceDensity_def]
      · by_cases h2 : (S k).2 = i
        · simp [adj, h1, h2, stringForceVec_eq_density_smul, stringForceDensity_def,
            ht i (S k).1, edgeModulus_swap]
        · simp [h1, h2]
    rw [hsum_filter]
    refine Finset.sum_bij (fun k _ ↦ adj k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      rw [mem_stringNeighbors_iff]
      refine ⟨k, ?_⟩
      rcases hk.2 with h1 | h2
      · left
        simp only [adj, h1, ↓reduceIte]
        exact Prod.ext h1 rfl
      · right
        have hne1 : (S k).1 ≠ i := by rw [← h2]; exact hS_ne k
        simp only [adj, hne1, ↓reduceIte]
        exact Prod.ext rfl h2
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_filter] at hk₁ hk₂
      exact hinj k₁ k₂ hk₁.2 hk₂.2 heq
    · intro j hj
      rw [mem_stringNeighbors_iff] at hj
      obtain ⟨k, hk⟩ := hj
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, ?_⟩
      · rcases hk with h | h <;> simp [pK, h]
      · rcases hk with h | h
        · simp [adj, h]
        · have h1 : (S k).1 = j := congrArg Prod.fst h
          have h2 : (S k).2 = i := congrArg Prod.snd h
          have hne_j : j ≠ i := by rw [← h1, ← h2]; exact hS_ne k
          simp [adj, h1, hne_j]
    · intro k _
      rfl
  simp only [isInStaticEquilibrium_iff, hrod_lhs, hstr_rhs]

/-! ### Rigid-body motions, net gauge covectors, and kernel inclusion -/

/-- Pure translational velocity assignment along coordinate axis $a \in \mathrm{Fin}\,3$. -/
noncomputable def rigidTransMotion (n : ℕ) (a : Fin 3) :
    Fin (2 * n) → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ EuclideanSpace.single a 1

/-- Definitional unfolding of `rigidTransMotion`. -/
theorem rigidTransMotion_def (n : ℕ) (a : Fin 3) :
    rigidTransMotion n a = fun _ ↦ EuclideanSpace.single a (1 : ℝ) := rfl

/-- Evaluation of `rigidTransMotion n a` at vertex `i`. -/
@[simp, grind =]
theorem rigidTransMotion_apply (n : ℕ) (a : Fin 3) (i : Fin (2 * n)) :
    rigidTransMotion n a i = EuclideanSpace.single a (1 : ℝ) := rfl

/-- Pure translation belongs to `EuclideanGeometry.trivialFlexSubmodule p`. -/
theorem rigidTransMotion_mem_trivialFlexSubmodule {n : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    rigidTransMotion n a ∈ EuclideanGeometry.trivialFlexSubmodule p := by
  rw [EuclideanGeometry.mem_trivialFlexSubmodule_iff]
  refine ⟨fun _ ↦ EuclideanSpace.single a 1, fun x y ↦ by simp, rfl⟩

/-- Linearized infinitesimal rotation vector at point $x \in \mathbb{R}^3$ around coordinate axis
$a \in \mathrm{Fin}\,3$: $e_a \times x$. -/
noncomputable def axisRotVec (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[if a = 0 then 0 else if a = 1 then x 2 else -x 1,
     if a = 0 then -x 2 else if a = 1 then 0 else x 0,
     if a = 0 then x 1 else if a = 1 then -x 0 else 0]

/-- Definitional unfolding of `axisRotVec`. -/
theorem axisRotVec_def (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    axisRotVec a x =
      !₂[if a = 0 then 0 else if a = 1 then x 2 else -x 1,
         if a = 0 then -x 2 else if a = 1 then 0 else x 0,
         if a = 0 then x 1 else if a = 1 then -x 0 else 0] := rfl

/-- `axisRotVec a` is an infinitesimal rigid motion on $\mathbb{R}^3$. -/
theorem isInfinitesimalRigidMotion_axisRotVec (a : Fin 3) :
    EuclideanGeometry.IsInfinitesimalRigidMotion (axisRotVec a) := by
  intro x y
  fin_cases a <;>
    simp [axisRotVec_def, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- Linearized axis-rotation velocity assignment on configuration $p$ around axis $a$. -/
noncomputable def rigidRotMotion {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (a : Fin 3) : Fin (2 * n) → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ axisRotVec a (p i)

/-- Definitional unfolding of `rigidRotMotion`. -/
theorem rigidRotMotion_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    rigidRotMotion p a = fun i ↦ axisRotVec a (p i) := rfl

/-- Evaluation of `rigidRotMotion p a` at vertex `i`. -/
@[simp, grind =]
theorem rigidRotMotion_apply {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (a : Fin 3) (i : Fin (2 * n)) :
    rigidRotMotion p a i = axisRotVec a (p i) := rfl

/-- Linearized axis rotation belongs to `EuclideanGeometry.trivialFlexSubmodule p`. -/
theorem rigidRotMotion_mem_trivialFlexSubmodule {n : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    rigidRotMotion p a ∈ EuclideanGeometry.trivialFlexSubmodule p :=
  ⟨axisRotVec a, isInfinitesimalRigidMotion_axisRotVec a, rfl⟩

/-- Net centroid translation covectors $[X], [Y], [Z]$ summing $\delta\mathbf{p}_i$ along
coordinate axis $a \in \mathrm{Fin}\,3$. -/
noncomputable def netTransCovector (n : ℕ) (a : Fin 3) :
    Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) where
  toFun δp := ∑ i : Fin (2 * n), ⟪rigidTransMotion n a i, δp i⟫_ℝ
  map_add' u v := by
    simp [inner_add_right, Finset.sum_add_distrib]
  map_smul' r u := by
    simp [real_inner_smul_right, Finset.mul_sum]

/-- Definitional unfolding of `netTransCovector`. -/
theorem netTransCovector_def (n : ℕ) (a : Fin 3) :
    (netTransCovector n a : (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) → ℝ) =
      fun δp ↦ ∑ i : Fin (2 * n), ⟪rigidTransMotion n a i, δp i⟫_ℝ := rfl

/-- Evaluation of `netTransCovector n a` equals $\sum_i (\delta\mathbf{p}_i)_a$. -/
@[simp, grind =]
theorem netTransCovector_apply (n : ℕ) (a : Fin 3)
    (δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    netTransCovector n a δp = ∑ i : Fin (2 * n), δp i a := by
  change ∑ i : Fin (2 * n), ⟪EuclideanSpace.single a (1 : ℝ), δp i⟫_ℝ =
    ∑ i : Fin (2 * n), δp i a
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  simp [PiLp.single_apply]

/-- For $0 < n$, the scaled net translation covector $(2n)^{-1} [X]\delta\mathbf{p}$ (and
similarly for $Y, Z$) equals the corresponding coordinate of the centroid displacement
$(2n)^{-1} \sum_i \delta\mathbf{p}_i$. -/
theorem inv_two_mul_netTransCovector_eq_centroid_apply {n : ℕ} (hn : 0 < n) (a : Fin 3)
    (δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    (2 * n : ℝ)⁻¹ * netTransCovector n a δp =
      ((2 * n : ℝ)⁻¹ • ∑ i : Fin (2 * n), δp i) a := by
  have hne : (2 * n : ℝ) ≠ 0 := by positivity
  have hsum : netTransCovector n a δp =
      (2 * n : ℝ) * (((2 * n : ℝ)⁻¹ • ∑ i : Fin (2 * n), δp i) a) := by
    rw [netTransCovector_apply, PiLp.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hne, one_mul]
    change ∑ i : Fin (2 * n), δp i a = (∑ i : Fin (2 * n), δp i).ofLp a
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- For $0 < n$, a coordinate net translation covector vanishes on $\delta\mathbf{p}$ iff the
corresponding coordinate of the centroid displacement $(2n)^{-1} \sum_i \delta\mathbf{p}_i$
vanishes. -/
theorem netTransCovector_eq_zero_iff_centroid_apply_eq_zero {n : ℕ} (hn : 0 < n) (a : Fin 3)
    (δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    netTransCovector n a δp = 0 ↔ ((2 * n : ℝ)⁻¹ • ∑ i : Fin (2 * n), δp i) a = 0 := by
  have hne : (2 * n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  rw [← inv_two_mul_netTransCovector_eq_centroid_apply hn a δp, mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hne⟩

/-- Net linearized axis-rotation covectors $[\tilde{X}], [\tilde{Y}], [\tilde{Z}]$ paired with
`rigidRotMotion p a`. -/
noncomputable def netRotCovector {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (a : Fin 3) : Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) where
  toFun δp := ∑ i : Fin (2 * n), ⟪rigidRotMotion p a i, δp i⟫_ℝ
  map_add' u v := by
    simp [inner_add_right, Finset.sum_add_distrib]
  map_smul' r u := by
    simp [real_inner_smul_right, Finset.mul_sum]

/-- Definitional unfolding of `netRotCovector`. -/
theorem netRotCovector_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    (netRotCovector p a : (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) → ℝ) =
      fun δp ↦ ∑ i : Fin (2 * n), ⟪rigidRotMotion p a i, δp i⟫_ℝ := rfl

/-- Evaluation of `netRotCovector p a` on `δp`. -/
@[simp, grind =]
theorem netRotCovector_apply {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (a : Fin 3) (δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    netRotCovector p a δp = ∑ i : Fin (2 * n), ⟪rigidRotMotion p a i, δp i⟫_ℝ := rfl

/-- A displacement $\delta\mathbf{p}$ satisfies the rigid-body gauge conditions when all three
net centroid translations $[X], [Y], [Z]$ and all three net linearized axis turns
$[\tilde{X}], [\tilde{Y}], [\tilde{Z}]$ vanish on $\delta\mathbf{p}$. -/
def IsGaugeOrthogonal {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ a : Fin 3, netTransCovector n a δp = 0) ∧ (∀ a : Fin 3, netRotCovector p a δp = 0)

/-- Definitional unfolding of `IsGaugeOrthogonal`. -/
theorem isGaugeOrthogonal_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    IsGaugeOrthogonal p δp =
      ((∀ a : Fin 3, netTransCovector n a δp = 0) ∧ (∀ a : Fin 3, netRotCovector p a δp = 0)) :=
  rfl

/-- Equivalence characterization of `IsGaugeOrthogonal`. -/
@[simp, grind =]
theorem isGaugeOrthogonal_iff {n : ℕ} {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    {δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} :
    IsGaugeOrthogonal p δp ↔
      (∀ a : Fin 3, netTransCovector n a δp = 0) ∧ (∀ a : Fin 3, netRotCovector p a δp = 0) :=
  Iff.rfl

/-- Every trivial rigid-body displacement $\delta\mathbf{p} \in T_p$ lies in the kernel of every
member constraint covector $[C_{i,j}]$. -/
theorem edgeCovector_eq_zero_of_mem_trivialFlexSubmodule {n : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    {δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hδ : δp ∈ EuclideanGeometry.trivialFlexSubmodule p) (i j : Fin (2 * n)) :
    edgeCovector p i j δp = 0 := by
  rw [EuclideanGeometry.mem_trivialFlexSubmodule_iff] at hδ
  obtain ⟨v, hv, rfl⟩ := hδ
  rw [edgeCovector_apply, real_inner_comm]
  simpa [edgeVec_def] using hv (p j) (p i)

/-- Every trivial rigid-body displacement $\delta\mathbf{p} \in T_p$ lies in the kernel of every
normalized member constraint covector $[\hat{C}_{i,j}]$. -/
theorem unitEdgeCovector_eq_zero_of_mem_trivialFlexSubmodule {n : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    {δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hδ : δp ∈ EuclideanGeometry.trivialFlexSubmodule p) (i j : Fin (2 * n)) :
    unitEdgeCovector p i j δp = 0 := by
  rw [unitEdgeCovector_eq_inv_smul_edgeCovector, LinearMap.smul_apply,
    edgeCovector_eq_zero_of_mem_trivialFlexSubmodule hδ i j, smul_eq_mul, mul_zero]

/-- Skew-symmetric linear maps on $\mathbb{R}^3$ are spanned by the three canonical axis
rotations. -/
private lemma exists_axisRotVec_coords_of_isSkewSymmetric {A :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : EuclideanGeometry.IsSkewSymmetricLinearMap A) :
    ∃ ω : Fin 3 → ℝ, ∀ x : EuclideanSpace ℝ (Fin 3),
      A x = ∑ a : Fin 3, ω a • axisRotVec a x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hskew := fun i j : Fin 3 ↦ hA (b i) (b j)
  have h00 : ⟪A (b 0), b 0⟫_ℝ = 0 := hA.inner_self_eq_zero (b 0)
  have h11 : ⟪A (b 1), b 1⟫_ℝ = 0 := hA.inner_self_eq_zero (b 1)
  have h22 : ⟪A (b 2), b 2⟫_ℝ = 0 := hA.inner_self_eq_zero (b 2)
  have h12 : A (b 1) 2 = -A (b 2) 1 := by
    have h := hskew 1 2
    rw [EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_inner] at h
    linarith
  have h02 : A (b 2) 0 = -A (b 0) 2 := by
    have h := hskew 2 0
    rw [EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_inner] at h
    linarith
  have h01 : A (b 0) 1 = -A (b 1) 0 := by
    have h := hskew 0 1
    rw [EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_inner] at h
    linarith
  have d0 : A (b 0) 0 = 0 := by rwa [EuclideanSpace.inner_basisFun_real] at h00
  have d1 : A (b 1) 1 = 0 := by rwa [EuclideanSpace.inner_basisFun_real] at h11
  have d2 : A (b 2) 2 = 0 := by rwa [EuclideanSpace.inner_basisFun_real] at h22
  refine ⟨![A (b 1) 2, A (b 2) 0, A (b 0) 1], fun x ↦ ?_⟩
  have hx : x = x 0 • b 0 + x 1 • b 1 + x 2 • b 2 := by
    ext i
    fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hAx : A x = x 0 • A (b 0) + x 1 • A (b 1) + x 2 • A (b 2) := by
    conv_lhs => rw [hx]
    simp [map_add, map_smul]
  ext c
  fin_cases c <;>
    simp [hAx, axisRotVec_def, Fin.sum_univ_three, d0, d1, d2, h12, h02, h01] <;> ring

/-- Every trivial rigid-body displacement `δp ∈ EuclideanGeometry.trivialFlexSubmodule p` is a
linear combination of the 6 canonical modes `rigidTransMotion` and `rigidRotMotion`. -/
theorem trivialFlexSubmodule_eq_span_rigidMotions {n : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    EuclideanGeometry.trivialFlexSubmodule p =
      Submodule.span ℝ (Set.range (Sum.elim (rigidTransMotion n) (rigidRotMotion p))) := by
  refine le_antisymm ?_ ?_
  · rintro δp ⟨v, hv, rfl⟩
    obtain ⟨A, hA, b, hAb⟩ :=
      EuclideanGeometry.isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hv
    obtain ⟨ω, hω⟩ := exists_axisRotVec_coords_of_isSkewSymmetric hA
    have hdecomp : EuclideanGeometry.restrictToConfig p v =
        ∑ a : Fin 3, b a • rigidTransMotion n a +
          ∑ a : Fin 3, ω a • rigidRotMotion p a := by
      ext i c
      have hvi := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u c) (hAb (p i))
      have hAi := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u c) (hω (p i))
      have hb : b = ∑ a : Fin 3, b a • EuclideanSpace.single a (1 : ℝ) := by
        ext j; fin_cases j <;> simp [Fin.sum_univ_three]
      have hbc := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u c) hb
      simp only [PiLp.add_apply] at hvi
      change v (p i) c = ((∑ a : Fin 3, b a • rigidTransMotion n a +
        ∑ a : Fin 3, ω a • rigidRotMotion p a) i).ofLp c
      rw [hvi, hAi]
      simp only [Pi.add_apply, PiLp.add_apply, Finset.sum_apply, Pi.smul_apply,
        rigidTransMotion_apply, rigidRotMotion_apply]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rw [hbc, WithLp.ofLp_sum, Finset.sum_apply, add_comm]
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span ⟨Sum.inl a, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inr a, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x | a, rfl⟩
    · exact rigidTransMotion_mem_trivialFlexSubmodule p x
    · exact rigidRotMotion_mem_trivialFlexSubmodule p a

/-- A trivial rigid-body displacement $\delta\mathbf{p} \in T_p$ that satisfies the 6 rigid-body
gauge equations $[X]\delta\mathbf{p} = \dots = [\tilde{Z}]\delta\mathbf{p} = 0$ is necessarily
identically zero. -/
theorem eq_zero_of_mem_trivialFlexSubmodule_of_gauge {n : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    {δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hδ : δp ∈ EuclideanGeometry.trivialFlexSubmodule p)
    (hg : IsGaugeOrthogonal p δp) :
    δp = 0 := by
  have hinner : ∀ u ∈ EuclideanGeometry.trivialFlexSubmodule p,
      ∑ i : Fin (2 * n), ⟪u i, δp i⟫_ℝ = 0 := by
    rw [trivialFlexSubmodule_eq_span_rigidMotions p]
    intro u hu
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hu
    · rintro _ ⟨a | a, rfl⟩
      · exact hg.1 a
      · exact hg.2 a
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
      linarith
    · intro r x _ hx
      simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum]
      rw [hx, mul_zero]
  have hself := hinner δp hδ
  have hnorm_zero : ∀ i : Fin (2 * n), ‖δp i‖ ^ 2 = 0 := by
    have hsum := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖δp i‖) |>.mp (by
      simpa [real_inner_self_eq_norm_sq] using hself)
    exact fun i ↦ hsum i (Finset.mem_univ i)
  ext i c
  have hi := norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm_zero i))
  simp [hi]

/-- Pairing the 6 rigid-body gauge covectors against the corresponding linear combination of the 6
rigid-body motion modes recovers the squared Euclidean norm $\sum_i \|m_i\|^2$. -/
theorem sum_rigidGauge_mul_eq_sum_norm_sq {n : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (c : Fin 3 ⊕ Fin 3 → ℝ) :
    ∑ x : Fin 3 ⊕ Fin 3,
        c x * Sum.elim (netTransCovector n) (netRotCovector p) x
          (∑ y : Fin 3 ⊕ Fin 3, c y • Sum.elim (rigidTransMotion n) (rigidRotMotion p) y) =
      ∑ i : Fin (2 * n),
        ‖(∑ y : Fin 3 ⊕ Fin 3,
          c y • Sum.elim (rigidTransMotion n) (rigidRotMotion p) y) i‖ ^ 2 := by
  let rigidModes : Fin 3 ⊕ Fin 3 → (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim (rigidTransMotion n) (rigidRotMotion p)
  let rigidCovs : Fin 3 ⊕ Fin 3 →
      Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim (netTransCovector n) (netRotCovector p)
  have hpair : ∀ x : Fin 3 ⊕ Fin 3, ∀ δp,
      rigidCovs x δp = ∑ i : Fin (2 * n), ⟪rigidModes x i, δp i⟫_ℝ := by
    rintro (a | a) δp <;> rfl
  let m : Fin (2 * n) → EuclideanSpace ℝ (Fin 3) := ∑ y : Fin 3 ⊕ Fin 3, c y • rigidModes y
  have hrewrite : ∑ x : Fin 3 ⊕ Fin 3, c x * rigidCovs x m =
      ∑ i : Fin (2 * n), ⟪m i, m i⟫_ℝ := by
    simp_rw [hpair, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner]
    simp [m, Finset.sum_apply]
  dsimp only [rigidCovs, rigidModes, m] at hrewrite
  rw [hrewrite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact real_inner_self_eq_norm_sq _

/-- Orthogonal non-vanishing of the 6 rigid-body modes when `Set.range p` is non-collinear:
both the 6 rigid-body modes and the 6 rigid-body gauge covectors are linearly independent, so
$\dim T_p = 6$ and the gauge span has dimension $6$. -/
theorem linearIndependent_rigidBodyMotions_and_gauge {n : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hp : ¬ Collinear ℝ (Set.range p)) :
    LinearIndependent ℝ (Sum.elim (rigidTransMotion n) (rigidRotMotion p)) ∧
      LinearIndependent ℝ (Sum.elim (netTransCovector n) (netRotCovector p)) := by
  let rigidModes : Fin 3 ⊕ Fin 3 → (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim (rigidTransMotion n) (rigidRotMotion p)
  let rigidCovs : Fin 3 ⊕ Fin 3 →
      Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim (netTransCovector n) (netRotCovector p)
  have hmode_li : LinearIndependent ℝ rigidModes := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero : ∀ i : Fin (2 * n),
        (∑ a : Fin 3, c (Sum.inl a) • EuclideanSpace.single a (1 : ℝ)) +
          ∑ a : Fin 3, c (Sum.inr a) • axisRotVec a (p i) = 0 := by
      intro i
      have hi := congrFun hc i
      simpa [rigidModes, Fintype.sum_sum_type, Finset.sum_apply, rigidTransMotion_apply,
        rigidRotMotion_apply] using hi
    have hnoncol := hp
    rw [collinear_iff_finrank_le_one, not_le] at hnoncol
    have hdim2 : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range p)) := by omega
    obtain ⟨_, ⟨i₀, rfl⟩⟩ : (Set.range p).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, vectorSpan_empty, finrank_bot] at hdim2
      omega
    have hvspan : vectorSpan ℝ (Set.range p) = Submodule.span ℝ (Set.range fun j ↦ p j - p i₀) :=
      vectorSpan_range_eq_span_range_vsub_right ℝ p i₀
    have hnot_span1 : ∃ i₁ i₂ : Fin (2 * n),
        p i₁ - p i₀ ≠ 0 ∧ ∀ r : ℝ, p i₂ - p i₀ ≠ r • (p i₁ - p i₀) := by
      by_cases h0 : ∀ i₁ : Fin (2 * n), p i₁ - p i₀ = 0
      · exfalso
        have hbot : vectorSpan ℝ (Set.range p) = ⊥ := by
          rw [hvspan, Submodule.span_eq_bot]
          rintro _ ⟨j, rfl⟩
          exact h0 j
        rw [hbot, finrank_bot] at hdim2
        omega
      · push Not at h0
        obtain ⟨i₁, hi₁⟩ := h0
        by_contra hall
        have hall' : ∀ i₂ : Fin (2 * n), ∃ r : ℝ, p i₂ - p i₀ = r • (p i₁ - p i₀) := by
          intro i₂
          by_contra hnone
          exact hall ⟨i₁, i₂, hi₁, fun r hr ↦ hnone ⟨r, hr⟩⟩
        have hle : vectorSpan ℝ (Set.range p) ≤ Submodule.span ℝ {p i₁ - p i₀} := by
          rw [hvspan, Submodule.span_le]
          rintro _ ⟨i₂, rfl⟩
          obtain ⟨r, hr⟩ := hall' i₂
          change p i₂ - p i₀ ∈ Submodule.span ℝ ({p i₁ - p i₀} : Set (EuclideanSpace ℝ (Fin 3)))
          rw [hr]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hfinle := Submodule.finrank_mono hle
        have h1 : Module.finrank ℝ (Submodule.span ℝ ({p i₁ - p i₀} :
            Set (EuclideanSpace ℝ (Fin 3)))) = 1 := finrank_span_singleton hi₁
        omega
    obtain ⟨i₁, i₂, hi₁_ne, hi₁₂⟩ := hnot_span1
    let bvec : EuclideanSpace ℝ (Fin 3) :=
      ∑ a : Fin 3, c (Sum.inl a) • EuclideanSpace.single a (1 : ℝ)
    let ω0 := c (Sum.inr 0)
    let ω1 := c (Sum.inr 1)
    let ω2 := c (Sum.inr 2)
    have hdiff : ∀ j : Fin (2 * n),
        ω0 • axisRotVec 0 (p j - p i₀) + ω1 • axisRotVec 1 (p j - p i₀) +
          ω2 • axisRotVec 2 (p j - p i₀) = 0 := by
      intro j
      have hj := hzero j
      have h0' := hzero i₀
      have hsub : (∑ a : Fin 3, c (Sum.inr a) • axisRotVec a (p j)) -
          (∑ a : Fin 3, c (Sum.inr a) • axisRotVec a (p i₀)) = 0 := by
        calc (∑ a : Fin 3, c (Sum.inr a) • axisRotVec a (p j)) -
              (∑ a : Fin 3, c (Sum.inr a) • axisRotVec a (p i₀))
            = (bvec + ∑ a : Fin 3, c (Sum.inr a) • axisRotVec a (p j)) -
                (bvec + ∑ a : Fin 3, c (Sum.inr a) • axisRotVec a (p i₀)) := by abel
          _ = 0 - 0 := by rw [hj, h0']
          _ = 0 := sub_zero 0
      ext k
      have hk := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u k) hsub
      fin_cases k <;>
        simp [axisRotVec_def, Fin.sum_univ_three, ω0, ω1, ω2] at hk ⊢ <;> linarith
    have h1x : ω1 * (p i₁ 2 - p i₀ 2) = ω2 * (p i₁ 1 - p i₀ 1) := by
      have hk := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) (hdiff i₁)
      simp [axisRotVec_def] at hk; linarith
    have h1y : ω2 * (p i₁ 0 - p i₀ 0) = ω0 * (p i₁ 2 - p i₀ 2) := by
      have hk := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) (hdiff i₁)
      simp [axisRotVec_def] at hk; linarith
    have h1z : ω0 * (p i₁ 1 - p i₀ 1) = ω1 * (p i₁ 0 - p i₀ 0) := by
      have hk := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) (hdiff i₁)
      simp [axisRotVec_def] at hk; linarith
    have h2x : ω1 * (p i₂ 2 - p i₀ 2) = ω2 * (p i₂ 1 - p i₀ 1) := by
      have hk := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) (hdiff i₂)
      simp [axisRotVec_def] at hk; linarith
    have h2y : ω2 * (p i₂ 0 - p i₀ 0) = ω0 * (p i₂ 2 - p i₀ 2) := by
      have hk := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) (hdiff i₂)
      simp [axisRotVec_def] at hk; linarith
    have h2z : ω0 * (p i₂ 1 - p i₀ 1) = ω1 * (p i₂ 0 - p i₀ 0) := by
      have hk := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) (hdiff i₂)
      simp [axisRotVec_def] at hk; linarith
    have hω0 : ω0 = 0 := by
      by_contra hne0
      have hx1 : p i₁ 0 - p i₀ 0 ≠ 0 := by
        intro hx0
        have hy0 : p i₁ 1 - p i₀ 1 = 0 :=
          mul_left_cancel₀ hne0 (by linear_combination h1z + ω1 * hx0)
        have hz0 : p i₁ 2 - p i₀ 2 = 0 :=
          mul_left_cancel₀ hne0 (by linear_combination -h1y + ω2 * hx0)
        apply hi₁_ne; ext k; fin_cases k <;> assumption
      let r := (p i₂ 0 - p i₀ 0) / (p i₁ 0 - p i₀ 0)
      have hr0 : p i₂ 0 - p i₀ 0 = r * (p i₁ 0 - p i₀ 0) := by
        dsimp only [r]; field_simp [hx1]
      have hr1 : p i₂ 1 - p i₀ 1 = r * (p i₁ 1 - p i₀ 1) := by
        apply mul_left_cancel₀ hne0
        have hmul : ω0 * (r * (p i₁ 1 - p i₀ 1)) = r * (ω0 * (p i₁ 1 - p i₀ 1)) := by ring
        rw [hmul, h1z, ← mul_assoc, mul_comm r ω1, mul_assoc, ← hr0, h2z]
      have hr2 : p i₂ 2 - p i₀ 2 = r * (p i₁ 2 - p i₀ 2) := by
        apply mul_left_cancel₀ hne0
        have hmul : ω0 * (r * (p i₁ 2 - p i₀ 2)) = r * (ω0 * (p i₁ 2 - p i₀ 2)) := by ring
        rw [hmul, ← h1y, ← mul_assoc, mul_comm r ω2, mul_assoc, ← hr0, h2y]
      apply hi₁₂ r; ext k; fin_cases k <;> simp [hr0, hr1, hr2]
    have hω1 : ω1 = 0 := by
      by_contra hne1
      have hy1 : p i₁ 1 - p i₀ 1 ≠ 0 := by
        intro hy0
        have hx0 : p i₁ 0 - p i₀ 0 = 0 :=
          mul_left_cancel₀ hne1 (by linear_combination -h1z + ω0 * hy0)
        have hz0 : p i₁ 2 - p i₀ 2 = 0 :=
          mul_left_cancel₀ hne1 (by linear_combination h1x + ω2 * hy0)
        apply hi₁_ne; ext k; fin_cases k <;> assumption
      let r := (p i₂ 1 - p i₀ 1) / (p i₁ 1 - p i₀ 1)
      have hr1 : p i₂ 1 - p i₀ 1 = r * (p i₁ 1 - p i₀ 1) := by
        dsimp only [r]; field_simp [hy1]
      have hr0 : p i₂ 0 - p i₀ 0 = r * (p i₁ 0 - p i₀ 0) := by
        apply mul_left_cancel₀ hne1
        have hmul : ω1 * (r * (p i₁ 0 - p i₀ 0)) = r * (ω1 * (p i₁ 0 - p i₀ 0)) := by ring
        rw [hmul, ← h1z, ← mul_assoc, mul_comm r ω0, mul_assoc, ← hr1, h2z]
      have hr2 : p i₂ 2 - p i₀ 2 = r * (p i₁ 2 - p i₀ 2) := by
        apply mul_left_cancel₀ hne1
        have hmul : ω1 * (r * (p i₁ 2 - p i₀ 2)) = r * (ω1 * (p i₁ 2 - p i₀ 2)) := by ring
        rw [hmul, h1x, ← mul_assoc, mul_comm r ω2, mul_assoc, ← hr1, h2x]
      apply hi₁₂ r; ext k; fin_cases k <;> simp [hr0, hr1, hr2]
    have hω2 : ω2 = 0 := by
      by_contra hne2
      have hz1 : p i₁ 2 - p i₀ 2 ≠ 0 := by
        intro hz0
        have hx0 : p i₁ 0 - p i₀ 0 = 0 :=
          mul_left_cancel₀ hne2 (by linear_combination h1y + ω0 * hz0)
        have hy0 : p i₁ 1 - p i₀ 1 = 0 :=
          mul_left_cancel₀ hne2 (by linear_combination -h1x + ω1 * hz0)
        apply hi₁_ne; ext k; fin_cases k <;> assumption
      let r := (p i₂ 2 - p i₀ 2) / (p i₁ 2 - p i₀ 2)
      have hr2 : p i₂ 2 - p i₀ 2 = r * (p i₁ 2 - p i₀ 2) := by
        dsimp only [r]; field_simp [hz1]
      have hr0 : p i₂ 0 - p i₀ 0 = r * (p i₁ 0 - p i₀ 0) := by
        apply mul_left_cancel₀ hne2
        have hmul : ω2 * (r * (p i₁ 0 - p i₀ 0)) = r * (ω2 * (p i₁ 0 - p i₀ 0)) := by ring
        rw [hmul, h1y, ← mul_assoc, mul_comm r ω0, mul_assoc, ← hr2, h2y]
      have hr1 : p i₂ 1 - p i₀ 1 = r * (p i₁ 1 - p i₀ 1) := by
        apply mul_left_cancel₀ hne2
        have hmul : ω2 * (r * (p i₁ 1 - p i₀ 1)) = r * (ω2 * (p i₁ 1 - p i₀ 1)) := by ring
        rw [hmul, ← h1x, ← mul_assoc, mul_comm r ω1, mul_assoc, ← hr2, h2x]
      apply hi₁₂ r; ext k; fin_cases k <;> simp [hr0, hr1, hr2]
    have hb_zero : ∀ a : Fin 3, c (Sum.inl a) = 0 := by
      have hi0 := hzero i₀
      have hsum_rot : ∑ a : Fin 3, c (Sum.inr a) • axisRotVec a (p i₀) = 0 := by
        rw [Fin.sum_univ_three]
        change ω0 • axisRotVec 0 (p i₀) + ω1 • axisRotVec 1 (p i₀) +
          ω2 • axisRotVec 2 (p i₀) = 0
        rw [hω0, hω1, hω2]
        simp
      rw [hsum_rot, add_zero] at hi0
      intro a
      have ha := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u a) hi0
      fin_cases a <;> simpa [Fin.sum_univ_three] using ha
    rintro (a | a)
    · exact hb_zero a
    · fin_cases a
      · exact hω0
      · exact hω1
      · exact hω2
  have hcov_li : LinearIndependent ℝ rigidCovs := by
    rw [Fintype.linearIndependent_iff]
    intro d hd x
    have heval : ∀ u ∈ EuclideanGeometry.trivialFlexSubmodule p,
        (∑ y : Fin 3 ⊕ Fin 3, d y • rigidCovs y) u = 0 := by
      intro u _
      rw [hd, LinearMap.zero_apply]
    let m : Fin (2 * n) → EuclideanSpace ℝ (Fin 3) := ∑ y : Fin 3 ⊕ Fin 3, d y • rigidModes y
    have hm_mem : m ∈ EuclideanGeometry.trivialFlexSubmodule p := by
      rw [trivialFlexSubmodule_eq_span_rigidMotions p]
      exact Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
    have h0 := heval m hm_mem
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    dsimp only [rigidCovs, m, rigidModes] at h0
    rw [sum_rigidGauge_mul_eq_sum_norm_sq p d] at h0
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖m i‖).mp h0
    have hm : m = 0 :=
      funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hpt i (Finset.mem_univ i)))
    exact (Fintype.linearIndependent_iff.mp hmode_li) d hm x
  exact ⟨hmode_li, hcov_li⟩

/-- On any non-collinear configuration $p$, the space $T_p$ of trivial rigid-body motions has
dimension $6$ and the 6 rigid-body gauge covectors span a $6$-dimensional subspace. -/
theorem finrank_trivialFlexSubmodule_eq_six {n : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hp : ¬ Collinear ℝ (Set.range p)) :
    Module.finrank ℝ (EuclideanGeometry.trivialFlexSubmodule p) = 6 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range
        (Sum.elim (netTransCovector n) (netRotCovector p)))) = 6 := by
  obtain ⟨hmode_li, hcov_li⟩ := linearIndependent_rigidBodyMotions_and_gauge hp
  have htriv : Module.finrank ℝ (EuclideanGeometry.trivialFlexSubmodule p) = 6 := by
    rw [trivialFlexSubmodule_eq_span_rigidMotions p, finrank_span_eq_card hmode_li]
    simp
  have hcov : Module.finrank ℝ (Submodule.span ℝ (Set.range
      (Sum.elim (netTransCovector n) (netRotCovector p)))) = 6 := by
    rw [finrank_span_eq_card hcov_li]
    simp
  exact ⟨htriv, hcov⟩

end Papers.arxiv_2101_09616
