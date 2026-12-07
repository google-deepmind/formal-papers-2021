module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ed Bueler, "The full approximation storage
   multigrid scheme: A 1D finite element example", arXiv:2101.05408 (v3),
   https://arxiv.org/abs/2101.05408. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05408.FiniteElement

/-!
# Intergrid Prolongation and Restriction Operators (`P`, `R'`, `R_pr`, `R_in`, `R_fw`)

Formalizes Section 5 of Ed Bueler, *The full approximation storage multigrid scheme: A 1D finite
element example* (`arXiv:2101.05408v3`):

1. **Two-scale hat function expansion & nested FE spaces**: for a coarse mesh with `N` interior
   nodes (`m/2 = N + 1` elements) and fine mesh with `2N + 1` interior nodes (`m = 2N + 2`
   elements), every coarse hat basis function decomposes as
   `ψ_q^{2h} = (1/2) ψ_{2q-1}^h + ψ_{2q}^h + (1/2) ψ_{2q+1}^h`, giving `unitP1Submodule N ≤
   unitP1Submodule (2 * N + 1)`.
2. **Prolongation `P : S^{2h} →ₗ[ℝ] S^h`**: natural submodule inclusion, nodal matrix `P`,
   injectivity, linear independence of columns, column sums equal to `2`, and interior/boundary
   row sums (`1` and `1/2`).
3. **Canonical dual restriction `R' : (S^h)' →ₗ[ℝ] (S^{2h})'`**: dual map `(R' ℓ)[v] = ℓ[P v]`
   represented in nodal hat coordinates by `Pᵀ`.
4. **Primal function restrictions `R_pr`, `R_in`, `R_fw : S^h →ₗ[ℝ] S^{2h}`**:
   * `L²`-projection restriction `R_pr` satisfying `⟪R_pr w^h, v⟫ = ⟪w^h, v⟫`, the mass-matrix
     relation `Q^{2h} R_pr = R' Q^h`, and `R_pr ∘ P = id`.
   * Pointwise injection restriction `R_in` picking even fine nodal values `w[2q]`, preserving
     nodal values `(R_in w^h)(x_q) = w^h(x_q)`, satisfying `R_in ∘ P = id`, and annihilating
     nonzero sawtooth functions supported on odd fine nodes.
   * Full-weighting restriction `R_fw` with nodal stencil `(1/4) w[2q-1] + (1/2) w[2q] + (1/4)
     w[2q+1]` and matrix identity `R_fw = (1/2) R' = (1/2) Pᵀ`.

## Main declarations

* `Papers.«arxiv-2101.05408».hatBasisFun_twoScale`,
  `Papers.«arxiv-2101.05408».unitP1HatL2_twoScale`,
  `Papers.«arxiv-2101.05408».unitP1Submodule_le`.
* `Papers.«arxiv-2101.05408».prolongation`,
  `Papers.«arxiv-2101.05408».prolongation_injective`,
  `Papers.«arxiv-2101.05408».prolongationMatrix`,
  `Papers.«arxiv-2101.05408».coordEquiv_symm_prolongation`,
  `Papers.«arxiv-2101.05408».nodalFunction_prolongation_apply`,
  `Papers.«arxiv-2101.05408».sum_prolongationMatrix_col`,
  `Papers.«arxiv-2101.05408».sum_prolongationMatrix_row_interior`,
  `Papers.«arxiv-2101.05408».sum_prolongationMatrix_row_boundary`,
  `Papers.«arxiv-2101.05408».linearIndependent_prolongationMatrix_cols`.
* `Papers.«arxiv-2101.05408».canonicalRestriction`,
  `Papers.«arxiv-2101.05408».canonicalRestriction_apply`,
  `Papers.«arxiv-2101.05408».canonicalRestriction_apply_basis`,
  `Papers.«arxiv-2101.05408».canonicalRestriction_dualMatrix`.
* `Papers.«arxiv-2101.05408».projRestriction`,
  `Papers.«arxiv-2101.05408».inner_projRestriction`,
  `Papers.«arxiv-2101.05408».projRestrictionMatrix`,
  `Papers.«arxiv-2101.05408».poissonP1Mass_mul_projRestrictionMatrix`,
  `Papers.«arxiv-2101.05408».coordEquiv_symm_projRestriction`,
  `Papers.«arxiv-2101.05408».projRestriction_prolongation`.
* `Papers.«arxiv-2101.05408».injRestriction`,
  `Papers.«arxiv-2101.05408».injRestrictionMatrix`,
  `Papers.«arxiv-2101.05408».coordEquiv_symm_injRestriction_apply`,
  `Papers.«arxiv-2101.05408».injRestriction_prolongation`,
  `Papers.«arxiv-2101.05408».interiorNode_coarse_eq_fine`,
  `Papers.«arxiv-2101.05408».nodalFunction_injRestriction_apply`,
  `Papers.«arxiv-2101.05408».exists_ne_zero_injRestriction_eq_zero`.
* `Papers.«arxiv-2101.05408».fullWeightRestriction`,
  `Papers.«arxiv-2101.05408».fullWeightRestrictionMatrix`,
  `Papers.«arxiv-2101.05408».coordEquiv_symm_fullWeightRestriction_apply`,
  `Papers.«arxiv-2101.05408».sum_fullWeightRestrictionMatrix_row`.

## Source correspondence

* `fas.tex` (`arXiv:2101.05408v3`):
  * Section 5 (`\label{sec:restrictionprolongation}`), Eq. `\label{hatrelation}`:
    `hatBasisFun_twoScale`, `unitP1HatL2_twoScale`, `unitP1Submodule_le`.
  * Section 5, Eqs. `\label{rpoperators}`, `\label{pformula}`, `\label{pmatrix}`:
    `prolongation`, `prolongation_injective`, `prolongationMatrix`,
    `coordEquiv_symm_prolongation`, `nodalFunction_prolongation_apply`,
    `sum_prolongationMatrix_col`, `sum_prolongationMatrix_row_interior`,
    `sum_prolongationMatrix_row_boundary`, `linearIndependent_prolongationMatrix_cols`.
  * Section 5, Eqs. `\label{rprimedefinition}`, `\label{rprimeformula}`, `\label{rprimematrix}`:
    `canonicalRestriction`, `canonicalRestriction_apply`, `canonicalRestriction_apply_basis`,
    `canonicalRestriction_dualMatrix`.
  * Section 5, Eqs. `\label{rprdefinition}`, `\label{rprequation}`:
    `projRestriction`, `inner_projRestriction`, `projRestrictionMatrix`,
    `poissonP1Mass_mul_projRestrictionMatrix`, `coordEquiv_symm_projRestriction`,
    `projRestriction_prolongation`.
  * Section 5, Eqs. `\label{rindefinition}`, `\label{rinmatrix}`, `\label{rfwdefinition}`,
    `\label{rfwmatrix}`:
    `injRestriction`, `injRestrictionMatrix`, `coordEquiv_symm_injRestriction_apply`,
    `injRestriction_prolongation`, `interiorNode_coarse_eq_fine`,
    `nodalFunction_injRestriction_apply`, `exists_ne_zero_injRestriction_eq_zero`,
    `fullWeightRestriction`, `fullWeightRestrictionMatrix`,
    `coordEquiv_symm_fullWeightRestriction_apply`, `sum_fullWeightRestrictionMatrix_row`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2101_05408

/-! ### Two-Scale Hat Basis Relation and Nested FE Subspaces -/

private lemma uniformMeshNode_coarse_eq_fine (N r : ℕ) :
    Real.uniformMeshNode 0 1 (N + 1) r = Real.uniformMeshNode 0 1 (2 * N + 2) (2 * r) := by
  rw [Real.uniformMeshNode_def, Real.uniformMeshNode_def, Real.uniformMeshStep_def,
    Real.uniformMeshStep_def]
  push_cast
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN]

private lemma meshStep_coarse_eq_two_mul_fine (N : ℕ) :
    meshStep N = 2 * meshStep (2 * N + 1) := by
  rw [meshStep_def, meshStep_def]
  push_cast
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN]
  ring

private lemma fine_node_sub_prev (N r : ℕ) :
    Real.uniformMeshNode 0 1 (2 * N + 2) (r + 1) - Real.uniformMeshNode 0 1 (2 * N + 2) r =
      meshStep (2 * N + 1) := by
  have h := Real.uniformMeshNode_succ_sub 0 1 (2 * N + 2) r
  rwa [show (2 * N + 2 : ℕ) = (2 * N + 1) + 1 by ring] at h

private lemma hatBasisFun_fine_left (N r : ℕ) {x : ℝ}
    (hx1 : Real.uniformMeshNode 0 1 (2 * N + 2) r ≤ x)
    (hx2 : x ≤ Real.uniformMeshNode 0 1 (2 * N + 2) (r + 1)) :
    Real.hatBasisFun 0 1 (2 * N + 2) (r + 1) x =
      (x - Real.uniformMeshNode 0 1 (2 * N + 2) r) / meshStep (2 * N + 1) := by
  have hh_pos := meshStep_pos (2 * N + 1)
  have hdiff := fine_node_sub_prev N r
  rw [Real.hatBasisFun_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx2),
    show 1 - (Real.uniformMeshNode 0 1 (2 * N + 2) (r + 1) - x) /
      Real.uniformMeshStep 0 1 (2 * N + 2) =
      (x - Real.uniformMeshNode 0 1 (2 * N + 2) r) / meshStep (2 * N + 1) by
      change 1 - (Real.uniformMeshNode 0 1 (2 * N + 2) (r + 1) - x) / meshStep (2 * N + 1) = _
      rw [eq_div_iff hh_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hh_pos.ne']
      linarith,
    max_eq_right (div_nonneg (sub_nonneg.mpr hx1) hh_pos.le)]

private lemma hatBasisFun_fine_right (N r : ℕ) {x : ℝ}
    (hx1 : Real.uniformMeshNode 0 1 (2 * N + 2) r ≤ x)
    (hx2 : x ≤ Real.uniformMeshNode 0 1 (2 * N + 2) (r + 1)) :
    Real.hatBasisFun 0 1 (2 * N + 2) r x =
      (Real.uniformMeshNode 0 1 (2 * N + 2) (r + 1) - x) / meshStep (2 * N + 1) := by
  have hh_pos := meshStep_pos (2 * N + 1)
  have hdiff := fine_node_sub_prev N r
  rw [Real.hatBasisFun_def, abs_of_nonneg (sub_nonneg.mpr hx1),
    show 1 - (x - Real.uniformMeshNode 0 1 (2 * N + 2) r) /
      Real.uniformMeshStep 0 1 (2 * N + 2) =
      (Real.uniformMeshNode 0 1 (2 * N + 2) (r + 1) - x) / meshStep (2 * N + 1) by
      change 1 - (x - Real.uniformMeshNode 0 1 (2 * N + 2) r) / meshStep (2 * N + 1) = _
      rw [eq_div_iff hh_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hh_pos.ne']
      linarith,
    max_eq_right (div_nonneg (sub_nonneg.mpr hx2) hh_pos.le)]

private lemma hatBasisFun_fine_zero_of_le (N r k : ℕ) (hk : 1 ≤ k) (hr : r ≤ k - 1) {x : ℝ}
    (hx : x ≤ Real.uniformMeshNode 0 1 (2 * N + 2) r) :
    Real.hatBasisFun 0 1 (2 * N + 2) k x = 0 :=
  Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (by omega) hk
    (hx.trans (Real.uniformMeshNode_mono zero_le_one (2 * N + 2) hr))

private lemma hatBasisFun_fine_zero_of_ge (N r k : ℕ) (hk : k + 1 ≤ r) {x : ℝ}
    (hx : Real.uniformMeshNode 0 1 (2 * N + 2) r ≤ x) :
    Real.hatBasisFun 0 1 (2 * N + 2) k x = 0 :=
  Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one (by omega) k
    ((Real.uniformMeshNode_mono zero_le_one (2 * N + 2) hk).trans hx)

/-- **Two-scale hat-function relation**: every coarse-mesh hat function `ψ_{q+1}^{2h}` equals
`(1/2) ψ_{2q+1}^h + ψ_{2q+2}^h + (1/2) ψ_{2q+3}^h` identically on `ℝ`. -/
theorem hatBasisFun_twoScale (N q : ℕ) (x : ℝ) :
    Real.hatBasisFun 0 1 (N + 1) (q + 1) x =
      (1 / 2) * Real.hatBasisFun 0 1 (2 * N + 2) (2 * q + 1) x +
        Real.hatBasisFun 0 1 (2 * N + 2) (2 * q + 2) x +
        (1 / 2) * Real.hatBasisFun 0 1 (2 * N + 2) (2 * q + 3) x := by
  let y := Real.uniformMeshNode 0 1 (2 * N + 2)
  have hh_pos := meshStep_pos (2 * N + 1)
  have hh_coarse := meshStep_coarse_eq_two_mul_fine N
  have hd0 : y (2 * q + 1) - y (2 * q) = meshStep (2 * N + 1) := fine_node_sub_prev N (2 * q)
  have hd1 : y (2 * q + 2) - y (2 * q + 1) = meshStep (2 * N + 1) :=
    fine_node_sub_prev N (2 * q + 1)
  have hd2 : y (2 * q + 3) - y (2 * q + 2) = meshStep (2 * N + 1) :=
    fine_node_sub_prev N (2 * q + 2)
  have hd3 : y (2 * q + 4) - y (2 * q + 3) = meshStep (2 * N + 1) :=
    fine_node_sub_prev N (2 * q + 3)
  have hy_coarse0 : Real.uniformMeshNode 0 1 (N + 1) q = y (2 * q) :=
    uniformMeshNode_coarse_eq_fine N q
  have hy_coarse1 : Real.uniformMeshNode 0 1 (N + 1) (q + 1) = y (2 * q + 2) := by
    simpa [Nat.mul_add] using uniformMeshNode_coarse_eq_fine N (q + 1)
  have hy_coarse2 : Real.uniformMeshNode 0 1 (N + 1) (q + 2) = y (2 * q + 4) := by
    simpa [Nat.mul_add] using uniformMeshNode_coarse_eq_fine N (q + 2)
  rcases le_or_gt x (y (2 * q)) with hx0 | hx0
  · have hl : Real.hatBasisFun 0 1 (N + 1) (q + 1) x = 0 :=
      Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (Nat.succ_pos N) (by omega)
        (by simpa [hy_coarse0] using hx0)
    have h1 := hatBasisFun_fine_zero_of_le N (2 * q) (2 * q + 1) (by omega) (by omega) hx0
    have h2 := hatBasisFun_fine_zero_of_le N (2 * q) (2 * q + 2) (by omega) (by omega) hx0
    have h3 := hatBasisFun_fine_zero_of_le N (2 * q) (2 * q + 3) (by omega) (by omega) hx0
    rw [hl, h1, h2, h3]; ring
  rcases le_or_gt x (y (2 * q + 1)) with hx1 | hx1
  · have hl : Real.hatBasisFun 0 1 (N + 1) (q + 1) x = (x - y (2 * q)) / meshStep N := by
      rw [Real.hatBasisFun_def, hy_coarse1, abs_sub_comm,
        abs_of_nonneg (by linarith : 0 ≤ y (2 * q + 2) - x)]
      have heq : 1 - (y (2 * q + 2) - x) / Real.uniformMeshStep 0 1 (N + 1) =
          (x - y (2 * q)) / meshStep N := by
        change 1 - (y (2 * q + 2) - x) / meshStep N = _
        rw [eq_div_iff (meshStep_pos N).ne', sub_mul, one_mul,
          div_mul_cancel₀ _ (meshStep_pos N).ne']
        linarith
      rw [heq, max_eq_right (div_nonneg (by linarith) (meshStep_pos N).le)]
    have h1 := hatBasisFun_fine_left N (2 * q) hx0.le hx1
    have h2 := hatBasisFun_fine_zero_of_le N (2 * q + 1) (2 * q + 2) (by omega) (by omega) hx1
    have h3 := hatBasisFun_fine_zero_of_le N (2 * q + 1) (2 * q + 3) (by omega) (by omega) hx1
    rw [hl, h1, h2, h3, hh_coarse]
    field_simp [hh_pos.ne']
    ring
  rcases le_or_gt x (y (2 * q + 2)) with hx2 | hx2
  · have hl : Real.hatBasisFun 0 1 (N + 1) (q + 1) x = (x - y (2 * q)) / meshStep N := by
      rw [Real.hatBasisFun_def, hy_coarse1, abs_sub_comm,
        abs_of_nonneg (by linarith : 0 ≤ y (2 * q + 2) - x)]
      have heq : 1 - (y (2 * q + 2) - x) / Real.uniformMeshStep 0 1 (N + 1) =
          (x - y (2 * q)) / meshStep N := by
        change 1 - (y (2 * q + 2) - x) / meshStep N = _
        rw [eq_div_iff (meshStep_pos N).ne', sub_mul, one_mul,
          div_mul_cancel₀ _ (meshStep_pos N).ne']
        linarith
      rw [heq, max_eq_right (div_nonneg (by linarith) (meshStep_pos N).le)]
    have h1 := hatBasisFun_fine_right N (2 * q + 1) hx1.le hx2
    have h2 := hatBasisFun_fine_left N (2 * q + 1) hx1.le hx2
    have h3 := hatBasisFun_fine_zero_of_le N (2 * q + 2) (2 * q + 3) (by omega) (by omega) hx2
    rw [hl, h1, h2, h3, hh_coarse]
    field_simp [hh_pos.ne']
    linarith
  rcases le_or_gt x (y (2 * q + 3)) with hx3 | hx3
  · have hl : Real.hatBasisFun 0 1 (N + 1) (q + 1) x = (y (2 * q + 4) - x) / meshStep N := by
      rw [Real.hatBasisFun_def, hy_coarse1, abs_of_nonneg (by linarith : 0 ≤ x - y (2 * q + 2))]
      have heq : 1 - (x - y (2 * q + 2)) / Real.uniformMeshStep 0 1 (N + 1) =
          (y (2 * q + 4) - x) / meshStep N := by
        change 1 - (x - y (2 * q + 2)) / meshStep N = _
        rw [eq_div_iff (meshStep_pos N).ne', sub_mul, one_mul,
          div_mul_cancel₀ _ (meshStep_pos N).ne']
        linarith
      rw [heq, max_eq_right (div_nonneg (by linarith) (meshStep_pos N).le)]
    have h1 := hatBasisFun_fine_zero_of_ge N (2 * q + 2) (2 * q + 1) (by omega) hx2.le
    have h2 := hatBasisFun_fine_right N (2 * q + 2) hx2.le hx3
    have h3 := hatBasisFun_fine_left N (2 * q + 2) hx2.le hx3
    rw [hl, h1, h2, h3, hh_coarse]
    field_simp [hh_pos.ne']
    linarith
  rcases le_or_gt x (y (2 * q + 4)) with hx4 | hx4
  · have hl : Real.hatBasisFun 0 1 (N + 1) (q + 1) x = (y (2 * q + 4) - x) / meshStep N := by
      rw [Real.hatBasisFun_def, hy_coarse1, abs_of_nonneg (by linarith : 0 ≤ x - y (2 * q + 2))]
      have heq : 1 - (x - y (2 * q + 2)) / Real.uniformMeshStep 0 1 (N + 1) =
          (y (2 * q + 4) - x) / meshStep N := by
        change 1 - (x - y (2 * q + 2)) / meshStep N = _
        rw [eq_div_iff (meshStep_pos N).ne', sub_mul, one_mul,
          div_mul_cancel₀ _ (meshStep_pos N).ne']
        linarith
      rw [heq, max_eq_right (div_nonneg (by linarith) (meshStep_pos N).le)]
    have h1 := hatBasisFun_fine_zero_of_ge N (2 * q + 3) (2 * q + 1) (by omega) hx3.le
    have h2 := hatBasisFun_fine_zero_of_ge N (2 * q + 3) (2 * q + 2) (by omega) hx3.le
    have h3 := hatBasisFun_fine_right N (2 * q + 3) hx3.le hx4
    rw [hl, h1, h2, h3, hh_coarse]
    field_simp [hh_pos.ne']
    ring
  · have hl : Real.hatBasisFun 0 1 (N + 1) (q + 1) x = 0 :=
      Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one (Nat.succ_pos N) (q + 1)
        (by simpa [hy_coarse2] using hx4.le)
    have h1 := hatBasisFun_fine_zero_of_ge N (2 * q + 4) (2 * q + 1) (by omega) hx4.le
    have h2 := hatBasisFun_fine_zero_of_ge N (2 * q + 4) (2 * q + 2) (by omega) hx4.le
    have h3 := hatBasisFun_fine_zero_of_ge N (2 * q + 4) (2 * q + 3) (by omega) hx4.le
    rw [hl, h1, h2, h3]; ring

/-- Two-scale hat basis identity in `UnitIntervalL2`:
`ψ_q^{2h} = (1/2) ψ_{2q-1}^h + ψ_{2q}^h + (1/2) ψ_{2q+1}^h` in `0`-based `Fin` indexing. -/
theorem unitP1HatL2_twoScale (N : ℕ) (q : Fin N) :
    unitP1HatL2 N q =
      (1 / 2 : ℝ) • unitP1HatL2 (2 * N + 1) ⟨2 * q.1, by omega⟩ +
        unitP1HatL2 (2 * N + 1) ⟨2 * q.1 + 1, by omega⟩ +
        (1 / 2 : ℝ) • unitP1HatL2 (2 * N + 1) ⟨2 * q.1 + 2, by omega⟩ := by
  let i0 : Fin (2 * N + 1) := ⟨2 * q.1, by omega⟩
  let i1 : Fin (2 * N + 1) := ⟨2 * q.1 + 1, by omega⟩
  let i2 : Fin (2 * N + 1) := ⟨2 * q.1 + 2, by omega⟩
  have hae : Real.hatBasisFun 0 1 (N + 1) (q.1 + 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (((1 / 2 : ℝ) • unitP1HatL2 (2 * N + 1) i0 + unitP1HatL2 (2 * N + 1) i1 +
        (1 / 2 : ℝ) • unitP1HatL2 (2 * N + 1) i2 : UnitIntervalL2) : ℝ → ℝ) := by
    have h0 := (memLp_unitInterval_of_continuousOn
      (Real.continuous_hatBasisFun 0 1 (2 * N + 2) (i0.1 + 1)).continuousOn).coeFn_toLp
    have h1 := (memLp_unitInterval_of_continuousOn
      (Real.continuous_hatBasisFun 0 1 (2 * N + 2) (i1.1 + 1)).continuousOn).coeFn_toLp
    have h2 := (memLp_unitInterval_of_continuousOn
      (Real.continuous_hatBasisFun 0 1 (2 * N + 2) (i2.1 + 1)).continuousOn).coeFn_toLp
    filter_upwards [h0, h1, h2,
      Lp.coeFn_smul (1 / 2 : ℝ) (unitP1HatL2 (2 * N + 1) i0),
      Lp.coeFn_smul (1 / 2 : ℝ) (unitP1HatL2 (2 * N + 1) i2),
      Lp.coeFn_add ((1 / 2 : ℝ) • unitP1HatL2 (2 * N + 1) i0) (unitP1HatL2 (2 * N + 1) i1),
      Lp.coeFn_add ((1 / 2 : ℝ) • unitP1HatL2 (2 * N + 1) i0 + unitP1HatL2 (2 * N + 1) i1)
        ((1 / 2 : ℝ) • unitP1HatL2 (2 * N + 1) i2)] with x hx0 hx1 hx2 hs0 hs2 ha1 ha2
    rw [ha2, Pi.add_apply, ha1, Pi.add_apply, hs0, hs2, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, unitP1HatL2_def, unitP1HatL2_def, unitP1HatL2_def,
      hx0, hx1, hx2, hatBasisFun_twoScale N q.1 x]
  rw [unitP1HatL2_def]
  exact Lp.ext ((memLp_unitInterval_of_continuousOn
    (Real.continuous_hatBasisFun 0 1 (N + 1) (q.1 + 1)).continuousOn).coeFn_toLp.trans hae)

/-- Nested finite element subspace inclusion `S^{2h} ≤ S^h` inside `UnitIntervalL2`. -/
theorem unitP1Submodule_le (N : ℕ) : unitP1Submodule N ≤ unitP1Submodule (2 * N + 1) := by
  rw [unitP1Submodule_def, Submodule.span_le]
  rintro _ ⟨q, rfl⟩
  rw [unitP1HatL2_twoScale]
  exact add_mem
    (add_mem (Submodule.smul_mem _ _ (unitP1HatL2_mem_unitP1Submodule _ _))
      (unitP1HatL2_mem_unitP1Submodule _ _))
    (Submodule.smul_mem _ _ (unitP1HatL2_mem_unitP1Submodule _ _))

/-! ### Prolongation `P : S^{2h} →ₗ[ℝ] S^h` and Canonical Dual Restriction `R'` -/

/-- Prolongation operator `P : unitP1Submodule N →ₗ[ℝ] unitP1Submodule (2 * N + 1)` defined as the
natural inclusion `S^{2h} ↪ S^h` inside `UnitIntervalL2`. -/
def prolongation (N : ℕ) : unitP1Submodule N →ₗ[ℝ] unitP1Submodule (2 * N + 1) :=
  Submodule.inclusion (unitP1Submodule_le N)

/-- `prolongation N` is injective (columns are linearly independent). -/
theorem prolongation_injective (N : ℕ) : Function.Injective (prolongation N) :=
  Submodule.inclusion_injective (unitP1Submodule_le N)

/-- `(2N + 1) × N` nodal prolongation matrix `P` mapping coarse coefficients to fine coefficients
with entries `1/2, 1, 1/2` in each column. -/
def prolongationMatrix (N : ℕ) : Matrix (Fin (2 * N + 1)) (Fin N) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = 2 * q.1 ∨ p.1 = 2 * q.1 + 2 then 1 / 2
    else if p.1 = 2 * q.1 + 1 then 1
    else 0

/-- Entry formula for `prolongationMatrix`. -/
@[simp, grind =]
theorem prolongationMatrix_apply (N : ℕ) (p : Fin (2 * N + 1)) (q : Fin N) :
    prolongationMatrix N p q =
      if p.1 = 2 * q.1 ∨ p.1 = 2 * q.1 + 2 then 1 / 2
      else if p.1 = 2 * q.1 + 1 then 1
      else 0 := rfl

private lemma prolongationMatrix_left (N : ℕ) (q : Fin N) :
    prolongationMatrix N ⟨2 * q.1, by omega⟩ q = 1 / 2 := by
  simp [prolongationMatrix_apply]

private lemma prolongationMatrix_mid (N : ℕ) (q : Fin N) :
    prolongationMatrix N ⟨2 * q.1 + 1, by omega⟩ q = 1 := by
  simp [prolongationMatrix_apply]

private lemma prolongationMatrix_right (N : ℕ) (q : Fin N) :
    prolongationMatrix N ⟨2 * q.1 + 2, by omega⟩ q = 1 / 2 := by
  simp [prolongationMatrix_apply]

private lemma prolongationMatrix_of_ne (N : ℕ) (p : Fin (2 * N + 1)) (q : Fin N)
    (h0 : p.1 ≠ 2 * q.1) (h1 : p.1 ≠ 2 * q.1 + 1) (h2 : p.1 ≠ 2 * q.1 + 2) :
    prolongationMatrix N p q = 0 := by
  simp [prolongationMatrix_apply, h0, h1, h2]

/-- Action of `prolongation N` on coarse hat basis elements. -/
theorem prolongation_basis (N : ℕ) (q : Fin N) :
    prolongation N (unitP1Basis N q) =
      (1 / 2 : ℝ) • unitP1Basis (2 * N + 1) ⟨2 * q.1, by omega⟩ +
        unitP1Basis (2 * N + 1) ⟨2 * q.1 + 1, by omega⟩ +
        (1 / 2 : ℝ) • unitP1Basis (2 * N + 1) ⟨2 * q.1 + 2, by omega⟩ := by
  apply Subtype.ext
  simp only [prolongation, Submodule.coe_inclusion, SetLike.val_smul, Submodule.coe_add,
    coe_unitP1Basis_apply]
  exact unitP1HatL2_twoScale N q

private lemma coordEquiv_symm_unitP1Basis_apply (N : ℕ) (q p : Fin N) :
    (unitP1CoordEquiv N).symm (unitP1Basis N q) p = if q = p then 1 else 0 := by
  have h : (unitP1CoordEquiv N).symm (unitP1Basis N q) = Pi.single q 1 := by
    apply (unitP1CoordEquiv N).injective
    rw [LinearEquiv.apply_symm_apply]
    ext
    rw [coe_unitP1CoordEquiv_apply, coe_unitP1Basis_apply, Finset.sum_eq_single q]
    · simp
    · intro r _ hrq
      simp [Pi.single_eq_of_ne hrq]
    · exact fun hq ↦ absurd (Finset.mem_univ q) hq
  rw [h]
  by_cases hqp : q = p
  · subst hqp; simp
  · simp [hqp]

private lemma coordEquiv_symm_prolongation_basis (N : ℕ) (q : Fin N) (p : Fin (2 * N + 1)) :
    (unitP1CoordEquiv (2 * N + 1)).symm (prolongation N (unitP1Basis N q)) p =
      prolongationMatrix N p q := by
  rw [prolongation_basis, map_add, map_add, map_smul, map_smul, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    coordEquiv_symm_unitP1Basis_apply, coordEquiv_symm_unitP1Basis_apply,
    coordEquiv_symm_unitP1Basis_apply]
  by_cases hp0 : p.1 = 2 * q.1
  · have hp_eq : p = ⟨2 * q.1, by omega⟩ := Fin.ext hp0
    rw [hp_eq, prolongationMatrix_left]
    simp [Fin.ext_iff]
  by_cases hp1 : p.1 = 2 * q.1 + 1
  · have hp_eq : p = ⟨2 * q.1 + 1, by omega⟩ := Fin.ext hp1
    rw [hp_eq, prolongationMatrix_mid]
    simp [Fin.ext_iff]
  by_cases hp2 : p.1 = 2 * q.1 + 2
  · have hp_eq : p = ⟨2 * q.1 + 2, by omega⟩ := Fin.ext hp2
    rw [hp_eq, prolongationMatrix_right]
    simp [Fin.ext_iff]
  rw [prolongationMatrix_of_ne N p q hp0 hp1 hp2]
  simp [Fin.ext_iff, Ne.symm hp0, Ne.symm hp1, Ne.symm hp2]

/-- Coordinate matrix representation of `prolongation N`:
`coordEquiv⁻¹ (P w) = prolongationMatrix N *ᵥ coordEquiv⁻¹ w`. -/
theorem coordEquiv_symm_prolongation (N : ℕ) (w : unitP1Submodule N) :
    (unitP1CoordEquiv (2 * N + 1)).symm (prolongation N w) =
      prolongationMatrix N *ᵥ (unitP1CoordEquiv N).symm w := by
  have hw : w = ∑ q : Fin N, (unitP1CoordEquiv N).symm w q • unitP1Basis N q := by
    apply (unitP1CoordEquiv N).symm.injective
    rw [map_sum]
    ext p
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      coordEquiv_symm_unitP1Basis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  ext p
  conv_lhs => rw [hw]
  rw [map_sum, map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, coordEquiv_symm_prolongation_basis,
    mul_comm]

private lemma sum_prolongationMatrix_mul (N : ℕ) (q : Fin N) (f : Fin (2 * N + 1) → ℝ) :
    ∑ p : Fin (2 * N + 1), prolongationMatrix N p q * f p =
      (1 / 2 : ℝ) * f ⟨2 * q.1, by omega⟩ +
        f ⟨2 * q.1 + 1, by omega⟩ +
        (1 / 2 : ℝ) * f ⟨2 * q.1 + 2, by omega⟩ := by
  let p0 : Fin (2 * N + 1) := ⟨2 * q.1, by omega⟩
  let p1 : Fin (2 * N + 1) := ⟨2 * q.1 + 1, by omega⟩
  let p2 : Fin (2 * N + 1) := ⟨2 * q.1 + 2, by omega⟩
  have h01 : p0 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  have h02 : p0 ≠ p2 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p2] at this; omega
  have h12 : p1 ≠ p2 := fun h ↦ by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({p0, p1, p2} : Finset (Fin (2 * N + 1))))]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
    dsimp only [p0, p1, p2]
    rw [prolongationMatrix_left, prolongationMatrix_mid, prolongationMatrix_right]
    ring
  · intro p _ hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    have hzero := prolongationMatrix_of_ne N p q
      (fun h ↦ hp.1 (Fin.ext h)) (fun h ↦ hp.2.1 (Fin.ext h)) (fun h ↦ hp.2.2 (Fin.ext h))
    rw [hzero, zero_mul]

/-- Pointwise preservation of `prolongation N`: the prolonged fine-mesh nodal function coincides
with the coarse nodal function at every `x : ℝ`. -/
theorem nodalFunction_prolongation_apply (N : ℕ) (w : unitP1Submodule N) (x : ℝ) :
    nodalFunction (2 * N + 1) ((unitP1CoordEquiv (2 * N + 1)).symm (prolongation N w)) x =
      nodalFunction N ((unitP1CoordEquiv N).symm w) x := by
  rw [coordEquiv_symm_prolongation, nodalFunction_def, nodalFunction_def]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hhat : ∑ p : Fin (2 * N + 1),
      prolongationMatrix N p q * Real.hatBasisFun 0 1 (2 * N + 1 + 1) (p.1 + 1) x =
      Real.hatBasisFun 0 1 (N + 1) (q.1 + 1) x :=
    (sum_prolongationMatrix_mul N q
      (fun p ↦ Real.hatBasisFun 0 1 (2 * N + 1 + 1) (p.1 + 1) x)).trans
      (hatBasisFun_twoScale N q.1 x).symm
  rw [← hhat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_assoc, mul_left_comm]

/-- Every column of `prolongationMatrix N` sums to `2`. -/
theorem sum_prolongationMatrix_col (N : ℕ) (q : Fin N) :
    ∑ p : Fin (2 * N + 1), prolongationMatrix N p q = 2 := by
  simpa using (sum_prolongationMatrix_mul N q (fun _ ↦ 1)).trans (by norm_num)

/-- Interior rows (`1 ≤ p < 2N`) of `prolongationMatrix N` have row sum equal to `1`. -/
theorem sum_prolongationMatrix_row_interior (N : ℕ) (p : Fin (2 * N + 1))
    (hp0 : 1 ≤ p.1) (hpN : p.1 < 2 * N) :
    ∑ q : Fin N, prolongationMatrix N p q = 1 := by
  by_cases hodd : p.1 % 2 = 1
  · let q0 : Fin N := ⟨p.1 / 2, by omega⟩
    rw [Finset.sum_eq_single q0]
    · have hp_eq : p = ⟨2 * q0.1 + 1, by omega⟩ := Fin.ext (by dsimp [q0]; omega)
      rw [hp_eq, prolongationMatrix_mid]
    · intro q _ hq
      have hne : q.1 ≠ p.1 / 2 := Fin.val_ne_of_ne hq
      exact prolongationMatrix_of_ne N p q (by omega) (by omega) (by omega)
    · exact fun h ↦ absurd (Finset.mem_univ q0) h
  · let q0 : Fin N := ⟨p.1 / 2 - 1, by omega⟩
    let q1 : Fin N := ⟨p.1 / 2, by omega⟩
    have hq01 : q0 ≠ q1 := fun h ↦ by have := congrArg Fin.val h; dsimp [q0, q1] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ ({q0, q1} : Finset (Fin N)))]
    · rw [Finset.sum_pair hq01]
      have hp_eq0 : p = ⟨2 * q0.1 + 2, by omega⟩ := Fin.ext (by dsimp [q0]; omega)
      have hp_eq1 : p = ⟨2 * q1.1, by omega⟩ := Fin.ext (by dsimp [q1]; omega)
      conv_lhs =>
        arg 1
        rw [hp_eq0, prolongationMatrix_right]
      conv_lhs =>
        arg 2
        rw [hp_eq1, prolongationMatrix_left]
      norm_num
    · intro q _ hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      have hne0 : q.1 ≠ p.1 / 2 - 1 := fun h ↦ hq.1 (Fin.ext h)
      have hne1 : q.1 ≠ p.1 / 2 := fun h ↦ hq.2 (Fin.ext h)
      exact prolongationMatrix_of_ne N p q (by omega) (by omega) (by omega)

/-- Boundary-adjacent rows (`p = 0` or `p = 2N`, when `1 ≤ N`) of `prolongationMatrix N` have row
sum equal to `1 / 2`. -/
theorem sum_prolongationMatrix_row_boundary {N : ℕ} (hN : 1 ≤ N) (p : Fin (2 * N + 1))
    (hp : p.1 = 0 ∨ p.1 = 2 * N) :
    ∑ q : Fin N, prolongationMatrix N p q = 1 / 2 := by
  rcases hp with hp0 | hpN
  · let q0 : Fin N := ⟨0, by omega⟩
    rw [Finset.sum_eq_single q0]
    · have hp_eq : p = ⟨2 * q0.1, by omega⟩ := Fin.ext (by dsimp [q0]; omega)
      rw [hp_eq, prolongationMatrix_left]
    · intro q _ hq
      have hne : q.1 ≠ 0 := Fin.val_ne_of_ne hq
      exact prolongationMatrix_of_ne N p q (by omega) (by omega) (by omega)
    · exact fun h ↦ absurd (Finset.mem_univ q0) h
  · let q0 : Fin N := ⟨N - 1, by omega⟩
    rw [Finset.sum_eq_single q0]
    · have hp_eq : p = ⟨2 * q0.1 + 2, by omega⟩ := Fin.ext (by dsimp [q0]; omega)
      rw [hp_eq, prolongationMatrix_right]
    · intro q _ hq
      have hne : q.1 ≠ N - 1 := Fin.val_ne_of_ne hq
      exact prolongationMatrix_of_ne N p q (by omega) (by omega) (by omega)
    · exact fun h ↦ absurd (Finset.mem_univ q0) h

/-- The `N` columns of `prolongationMatrix N` are linearly independent in `Fin (2 * N + 1) → ℝ`. -/
theorem linearIndependent_prolongationMatrix_cols (N : ℕ) :
    LinearIndependent ℝ
      (fun q : Fin N ↦ fun p : Fin (2 * N + 1) ↦ prolongationMatrix N p q) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  have hp := congrFun hg ⟨2 * q.1 + 1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
  rw [Finset.sum_eq_single q] at hp
  · rwa [prolongationMatrix_mid, mul_one] at hp
  · intro r _ hrq
    have hne : r.1 ≠ q.1 := Fin.val_ne_of_ne hrq
    rw [prolongationMatrix_of_ne N ⟨2 * q.1 + 1, by omega⟩ r
      (show 2 * q.1 + 1 ≠ 2 * r.1 by omega)
      (show 2 * q.1 + 1 ≠ 2 * r.1 + 1 by omega)
      (show 2 * q.1 + 1 ≠ 2 * r.1 + 2 by omega), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ q) h

/-- Canonical dual restriction `R' : Module.Dual ℝ (unitP1Submodule (2 * N + 1)) →ₗ[ℝ]
Module.Dual ℝ (unitP1Submodule N)` defined by `(R' ℓ)[v] = ℓ[P v]`. -/
def canonicalRestriction (N : ℕ) :
    Module.Dual ℝ (unitP1Submodule (2 * N + 1)) →ₗ[ℝ] Module.Dual ℝ (unitP1Submodule N) :=
  (prolongation N).dualMap

/-- Evaluation formula `(R' ℓ)[v] = ℓ[P v]`. -/
@[simp, grind =]
theorem canonicalRestriction_apply (N : ℕ)
    (ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1))) (v : unitP1Submodule N) :
    canonicalRestriction N ell v = ell (prolongation N v) := rfl

/-- Coarse hat-basis evaluation formula for `canonicalRestriction`:
`(R' ℓ)[ψ_q^{2h}] = (1/2) ℓ[ψ_{2q-1}^h] + ℓ[ψ_{2q}^h] + (1/2) ℓ[ψ_{2q+1}^h]`. -/
theorem canonicalRestriction_apply_basis (N : ℕ)
    (ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1))) (q : Fin N) :
    canonicalRestriction N ell (unitP1Basis N q) =
      (1 / 2 : ℝ) * ell (unitP1Basis (2 * N + 1) ⟨2 * q.1, by omega⟩) +
        ell (unitP1Basis (2 * N + 1) ⟨2 * q.1 + 1, by omega⟩) +
        (1 / 2 : ℝ) * ell (unitP1Basis (2 * N + 1) ⟨2 * q.1 + 2, by omega⟩) := by
  rw [canonicalRestriction_apply, prolongation_basis, map_add, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]

/-- Transpose-matrix representation `R' = Pᵀ` in dual nodal hat coordinates. -/
theorem canonicalRestriction_dualMatrix (N : ℕ)
    (ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1))) (q : Fin N) :
    canonicalRestriction N ell (unitP1Basis N q) =
      ((prolongationMatrix N)ᵀ *ᵥ fun p ↦ ell (unitP1Basis (2 * N + 1) p)) q := by
  rw [canonicalRestriction_apply_basis, Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply]
  exact (sum_prolongationMatrix_mul N q fun p ↦ ell (unitP1Basis (2 * N + 1) p)).symm

/-! ### Three Primal Restriction Operators: `R_pr`, `R_in`, and `R_fw` -/

/-- `L²`-projection restriction `R_pr : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N`. -/
def projRestriction (N : ℕ) : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N :=
  (unitP1Proj N).toLinearMap.comp (unitP1Submodule (2 * N + 1)).subtype

/-- Orthogonal `L²` projection property `⟪R_pr w^h, v⟫ = ⟪w^h, P v⟫` for all `v ∈ S^{2h}`. -/
theorem inner_projRestriction (N : ℕ) (w : unitP1Submodule (2 * N + 1)) (v : unitP1Submodule N) :
    ⟪(projRestriction N w : UnitIntervalL2), (v : UnitIntervalL2)⟫ =
      ⟪(w : UnitIntervalL2), (prolongation N v : UnitIntervalL2)⟫ :=
  inner_unitP1Proj_eq N (w : UnitIntervalL2) v

/-- Coordinate matrix `(Q^{2h})⁻¹ R' Q^h` of the `L²`-projection restriction `R_pr`. -/
def projRestrictionMatrix (N : ℕ) : Matrix (Fin N) (Fin (2 * N + 1)) ℝ :=
  (Matrix.poissonP1Mass N)⁻¹ * ((prolongationMatrix N)ᵀ * Matrix.poissonP1Mass (2 * N + 1))

/-- **Mass-matrix equation for `R_pr`**: `Q^{2h} R_pr = R' Q^h`. -/
theorem poissonP1Mass_mul_projRestrictionMatrix (N : ℕ) :
    Matrix.poissonP1Mass N * projRestrictionMatrix N =
      (prolongationMatrix N)ᵀ * Matrix.poissonP1Mass (2 * N + 1) := by
  have hunit : IsUnit (Matrix.poissonP1Mass N).det :=
    isUnit_iff_ne_zero.mpr (Matrix.posDef_poissonP1Mass N).det_pos.ne'
  rw [projRestrictionMatrix, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]

/-- Coordinate matrix representation of `projRestriction N`. -/
theorem coordEquiv_symm_projRestriction (N : ℕ) (w : unitP1Submodule (2 * N + 1)) :
    (unitP1CoordEquiv N).symm (projRestriction N w) =
      projRestrictionMatrix N *ᵥ (unitP1CoordEquiv (2 * N + 1)).symm w := by
  have hunit : IsUnit (Matrix.poissonP1Mass N).det :=
    isUnit_iff_ne_zero.mpr (Matrix.posDef_poissonP1Mass N).det_pos.ne'
  have hmass : Matrix.poissonP1Mass N *ᵥ (unitP1CoordEquiv N).symm (projRestriction N w) =
      ((prolongationMatrix N)ᵀ * Matrix.poissonP1Mass (2 * N + 1)) *ᵥ
        (unitP1CoordEquiv (2 * N + 1)).symm w := by
    ext q
    have hq : (unitP1CoordEquiv N).symm (unitP1Basis N q) = Pi.single q 1 := by
      ext r; rw [coordEquiv_symm_unitP1Basis_apply]
      by_cases hqr : q = r
      · subst hqr; simp
      · simp [hqr]
    have h1 : ⟪(projRestriction N w : UnitIntervalL2), (unitP1Basis N q : UnitIntervalL2)⟫ =
        (Matrix.poissonP1Mass N *ᵥ (unitP1CoordEquiv N).symm (projRestriction N w)) q := by
      change ⟪projRestriction N w, unitP1Basis N q⟫ = _
      rw [inner_unitP1Submodule_eq_mass, hq, Matrix.dotProduct_mulVec, dotProduct_single, mul_one,
        Matrix.mulVec, dotProduct, Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, (Matrix.isSymm_poissonP1Mass N).apply]
    have h2 : ⟪(w : UnitIntervalL2), (prolongation N (unitP1Basis N q) : UnitIntervalL2)⟫ =
        (((prolongationMatrix N)ᵀ * Matrix.poissonP1Mass (2 * N + 1)) *ᵥ
          (unitP1CoordEquiv (2 * N + 1)).symm w) q := by
      change ⟪w, prolongation N (unitP1Basis N q)⟫ = _
      rw [real_inner_comm, inner_unitP1Submodule_eq_mass, coordEquiv_symm_prolongation, hq,
        ← Matrix.mulVec_mulVec]
      set y := Matrix.poissonP1Mass (2 * N + 1) *ᵥ (unitP1CoordEquiv (2 * N + 1)).symm w
      calc (prolongationMatrix N *ᵥ Pi.single q 1) ⬝ᵥ y
          = (Pi.single q 1 ᵥ* (prolongationMatrix N)ᵀ) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
        _ = Pi.single q 1 ⬝ᵥ ((prolongationMatrix N)ᵀ *ᵥ y) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = ((prolongationMatrix N)ᵀ *ᵥ y) q := by rw [single_dotProduct, one_mul]
    rw [← h1, ← h2]
    exact inner_projRestriction N w (unitP1Basis N q)
  calc (unitP1CoordEquiv N).symm (projRestriction N w)
      = ((Matrix.poissonP1Mass N)⁻¹ * Matrix.poissonP1Mass N) *ᵥ
          (unitP1CoordEquiv N).symm (projRestriction N w) := by
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    _ = (Matrix.poissonP1Mass N)⁻¹ *ᵥ
          (Matrix.poissonP1Mass N *ᵥ (unitP1CoordEquiv N).symm (projRestriction N w)) := by
        rw [Matrix.mulVec_mulVec]
    _ = projRestrictionMatrix N *ᵥ (unitP1CoordEquiv (2 * N + 1)).symm w := by
        rw [hmass, projRestrictionMatrix, Matrix.mulVec_mulVec]

/-- Left-inverse projection property `R_pr (P v) = v` for all `v ∈ S^{2h}`. -/
theorem projRestriction_prolongation (N : ℕ) (v : unitP1Submodule N) :
    projRestriction N (prolongation N v) = v := by
  apply Subtype.ext
  simp only [projRestriction, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_subtype, prolongation, Submodule.coe_inclusion, unitP1Proj_def]
  exact Submodule.starProjection_eq_self_iff.mpr v.2

/-- `N × (2N + 1)` matrix of pointwise injection restriction `R_in`. -/
def injRestrictionMatrix (N : ℕ) : Matrix (Fin N) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun q p ↦ if p.1 = 2 * q.1 + 1 then 1 else 0

/-- Entry formula for `injRestrictionMatrix`. -/
@[simp, grind =]
theorem injRestrictionMatrix_apply (N : ℕ) (q : Fin N) (p : Fin (2 * N + 1)) :
    injRestrictionMatrix N q p = if p.1 = 2 * q.1 + 1 then 1 else 0 := rfl

/-- Pointwise injection restriction `R_in : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N`
sampling nodal values at even fine-mesh indices `2q`. -/
def injRestriction (N : ℕ) : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N :=
  (unitP1CoordEquiv N).toLinearMap.comp
    ((Matrix.toLin' (injRestrictionMatrix N)).comp (unitP1CoordEquiv (2 * N + 1)).symm.toLinearMap)

/-- Coordinate formula `(R_in w^h)[q] = w[2q]` (in `0`-based indexing, index `2q + 1`). -/
@[simp, grind =]
theorem coordEquiv_symm_injRestriction_apply (N : ℕ) (w : unitP1Submodule (2 * N + 1)) (q : Fin N) :
    (unitP1CoordEquiv N).symm (injRestriction N w) q =
      (unitP1CoordEquiv (2 * N + 1)).symm w ⟨2 * q.1 + 1, by omega⟩ := by
  simp only [injRestriction, LinearEquiv.coe_coe, LinearMap.comp_apply,
    LinearEquiv.symm_apply_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    injRestrictionMatrix_apply]
  rw [Finset.sum_eq_single ⟨2 * q.1 + 1, by omega⟩]
  · simp
  · intro p _ hp
    have hne : p.1 ≠ 2 * q.1 + 1 := Fin.val_ne_of_ne hp
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Pointwise injection restriction is a left inverse of prolongation: `R_in (P v) = v`. -/
theorem injRestriction_prolongation (N : ℕ) (v : unitP1Submodule N) :
    injRestriction N (prolongation N v) = v := by
  apply (unitP1CoordEquiv N).symm.injective
  ext q
  rw [coordEquiv_symm_injRestriction_apply, coordEquiv_symm_prolongation, Matrix.mulVec,
    dotProduct]
  rw [Finset.sum_eq_single q]
  · rw [prolongationMatrix_mid, one_mul]
  · intro r _ hrq
    have hne : r.1 ≠ q.1 := Fin.val_ne_of_ne hrq
    rw [prolongationMatrix_of_ne N ⟨2 * q.1 + 1, by omega⟩ r
      (show 2 * q.1 + 1 ≠ 2 * r.1 by omega)
      (show 2 * q.1 + 1 ≠ 2 * r.1 + 1 by omega)
      (show 2 * q.1 + 1 ≠ 2 * r.1 + 2 by omega), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- Coarse interior node `x_q^{2h}` coincides with the fine interior node `x_{2q}^h`
(in `0`-based indexing, fine index `2q + 1`). -/
theorem interiorNode_coarse_eq_fine (N : ℕ) (q : Fin N) :
    interiorNode N q = interiorNode (2 * N + 1) ⟨2 * q.1 + 1, by omega⟩ := by
  rw [interiorNode_def, interiorNode_def]
  push_cast
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN]
  ring

/-- Pointwise nodal agreement `(R_in w^h)(x_q) = w^h(x_q)` at every coarse interior node `x_q`. -/
theorem nodalFunction_injRestriction_apply (N : ℕ) (w : unitP1Submodule (2 * N + 1)) (q : Fin N) :
    nodalFunction N ((unitP1CoordEquiv N).symm (injRestriction N w)) (interiorNode N q) =
      nodalFunction (2 * N + 1) ((unitP1CoordEquiv (2 * N + 1)).symm w) (interiorNode N q) := by
  rw [nodalFunction_interiorNode, coordEquiv_symm_injRestriction_apply,
    interiorNode_coarse_eq_fine N q, nodalFunction_interiorNode]

/-- Sawtooth kernel witness for `injRestriction`: the alternating fine-mesh sawtooth function
supported on odd `1`-based fine nodes (`0`-based even indices `2j`) is nonzero in `S^h` yet maps
to `0` under `R_in`. -/
theorem exists_ne_zero_injRestriction_eq_zero (N : ℕ) :
    ∃ w : unitP1Submodule (2 * N + 1), w ≠ 0 ∧ injRestriction N w = 0 := by
  let c : Fin (2 * N + 1) → ℝ := fun p ↦ if p.1 % 2 = 0 then (-1 : ℝ) ^ (p.1 / 2) else 0
  refine ⟨unitP1CoordEquiv (2 * N + 1) c, ?_, ?_⟩
  · intro hw
    have hc : c = 0 := by
      have hsymm := congrArg (unitP1CoordEquiv (2 * N + 1)).symm hw
      simpa using hsymm
    have h0 := congrFun hc ⟨0, by omega⟩
    simp [c] at h0
  · apply (unitP1CoordEquiv N).symm.injective
    ext q
    rw [coordEquiv_symm_injRestriction_apply, LinearEquiv.symm_apply_apply, map_zero,
      Pi.zero_apply]
    simp [c]

/-- `N × (2N + 1)` matrix of full-weighting restriction `R_fw = (1/2) R' = (1/2) Pᵀ`. -/
def fullWeightRestrictionMatrix (N : ℕ) : Matrix (Fin N) (Fin (2 * N + 1)) ℝ :=
  (1 / 2 : ℝ) • (prolongationMatrix N)ᵀ

/-- Definitional matrix identity `R_fw = (1/2) Pᵀ`. -/
theorem fullWeightRestrictionMatrix_def (N : ℕ) :
    fullWeightRestrictionMatrix N = (1 / 2 : ℝ) • (prolongationMatrix N)ᵀ := rfl

/-- Full-weighting restriction `R_fw : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N`. -/
def fullWeightRestriction (N : ℕ) : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N :=
  (unitP1CoordEquiv N).toLinearMap.comp
    ((Matrix.toLin' (fullWeightRestrictionMatrix N)).comp
      (unitP1CoordEquiv (2 * N + 1)).symm.toLinearMap)

/-- Coordinate stencil formula for full-weighting restriction:
`(R_fw w^h)[q] = (1/4) w[2q-1] + (1/2) w[2q] + (1/4) w[2q+1]`. -/
theorem coordEquiv_symm_fullWeightRestriction_apply (N : ℕ)
    (w : unitP1Submodule (2 * N + 1)) (q : Fin N) :
    (unitP1CoordEquiv N).symm (fullWeightRestriction N w) q =
      (1 / 4 : ℝ) * (unitP1CoordEquiv (2 * N + 1)).symm w ⟨2 * q.1, by omega⟩ +
        (1 / 2 : ℝ) * (unitP1CoordEquiv (2 * N + 1)).symm w ⟨2 * q.1 + 1, by omega⟩ +
        (1 / 4 : ℝ) * (unitP1CoordEquiv (2 * N + 1)).symm w ⟨2 * q.1 + 2, by omega⟩ := by
  simp only [fullWeightRestriction, LinearEquiv.coe_coe, LinearMap.comp_apply,
    LinearEquiv.symm_apply_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    fullWeightRestrictionMatrix_def, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, sum_prolongationMatrix_mul]
  ring

/-- Every row of `fullWeightRestrictionMatrix N` sums to `1`: the full-weighting stencil weights
`1/4, 1/2, 1/4` sum to unity. -/
theorem sum_fullWeightRestrictionMatrix_row (N : ℕ) (q : Fin N) :
    ∑ p : Fin (2 * N + 1), fullWeightRestrictionMatrix N q p = 1 := by
  simp only [fullWeightRestrictionMatrix_def, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  rw [← Finset.mul_sum, sum_prolongationMatrix_col]
  norm_num

end Papers.arxiv_2101_05408
