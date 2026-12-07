module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Roald, Carla Schenker, Vince D.
   Calhoun, Tülay Adalı, Rasmus Bro, Jeremy E. Cohen, Evrim Acar, "An AO-ADMM approach to
   constraining PARAFAC2 on all modes", arXiv:2110.01278 (v3), https://arxiv.org/abs/2110.01278,
   DOI: https://doi.org/10.1137/21M1450033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2110_01278.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Geometry, Blueprint Parametrization, and Projection of the PARAFAC2 Constraint

Topological and geometric properties of the constant cross-product PARAFAC2 constraint set `𝒫`,
its column-orthonormal blueprint parametrization, properness of the restricted factorization map,
existence of global Frobenius metric projections, bilevel orbit-distance symmetry and attainment,
and exact rank-one average-sphere projection.

## Main declarations

* `Papers.arxiv_2110_01278.isClosed_parafac2ConstraintSet`,
  `Papers.arxiv_2110_01278.isClosed_stiefelSet`,
  `Papers.arxiv_2110_01278.isCompact_stiefelSet`,
  `Papers.arxiv_2110_01278.nonempty_stiefelSet_iff`,
  `Papers.arxiv_2110_01278.isClosed_kiersParamSet` — closedness, compactness, nonemptiness, and
  Frobenius norm preservation for the Stiefel, parameter, and PARAFAC2 constraint sets.
* `Papers.arxiv_2110_01278.kiersParamMap_mem_parafac2ConstraintSet`,
  `Papers.arxiv_2110_01278.exists_kiersParam_of_mem_parafac2ConstraintSet`,
  `Papers.arxiv_2110_01278.parafac2ConstraintSet_eq_image_kiersParamMap`,
  `Papers.arxiv_2110_01278.isProperMap_kiersParamMap_restrict`,
  `Papers.arxiv_2110_01278.isClosed_image_kiersParamMap` — orthogonal-blueprint factorization
  and properness of the restricted factorization map.
* `Papers.arxiv_2110_01278.exists_parafac2Projection`,
  `Papers.arxiv_2110_01278.isCompact_stiefelOrbit`,
  `Papers.arxiv_2110_01278.orbitDistSq_eq_sInf_stiefelOrbit`,
  `Papers.arxiv_2110_01278.orbitDistSq_attained`,
  `Papers.arxiv_2110_01278.orbitDistSq_symm`,
  `Papers.arxiv_2110_01278.parafac2Projection_eq_iInf_orbitDistSq`,
  `Papers.arxiv_2110_01278.exists_min_sum_orbitDistSq`,
  `Papers.arxiv_2110_01278.exists_min_sum_orbitDistSq_symm`,
  `Papers.arxiv_2110_01278.rankOne_parafac2Projection_lower_bound`,
  `Papers.arxiv_2110_01278.rankOne_parafac2Projection_avgSphere`,
  `Papers.arxiv_2110_01278.exists_rankOne_parafac2Projection_avgSphere` — Frobenius metric
  projection, bilevel orbit-distance attainment, and rank-one average-sphere projection.

## Source correspondence

`arXiv:2110.01278v3` (`main.tex`):
* ``, ``, ``
  (`main.tex` lines 72–104): Stiefel geometry, blueprint factorization, properness, and closedness
  of `parafac2ConstraintSet`.
* ``, Equations (7)–(8), and rank-one average-sphere
  projection (`main.tex` lines 105–115): metric projection existence, `stiefelOrbit`,
  `orbitDistSq_symm`, bilevel reformulation and attainment, and rank-one average-sphere projection.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_01278

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius MatrixOrder

/-! ### 1. Topology of the Stiefel Set, Parameter Space, and PARAFAC2 Constraint Set -/

/-- The constant cross-product PARAFAC2 constraint set `parafac2ConstraintSet J R` is closed in
the product topology of slice-wise real matrices. -/
theorem isClosed_parafac2ConstraintSet {K : ℕ} (J : Fin K → ℕ) (R : ℕ) :
    IsClosed (parafac2ConstraintSet J R) := by
  have hEq : parafac2ConstraintSet J R =
      ⋂ k₁ : Fin K, ⋂ k₂ : Fin K, { B | (B k₁)ᵀ * B k₁ = (B k₂)ᵀ * B k₂ } := by
    ext B; simp [mem_parafac2ConstraintSet_iff]
  rw [hEq]
  refine isClosed_iInter fun k₁ ↦ isClosed_iInter fun k₂ ↦ isClosed_eq ?_ ?_
  · exact ((continuous_apply k₁).matrix_transpose).matrix_mul (continuous_apply k₁)
  · exact ((continuous_apply k₂).matrix_transpose).matrix_mul (continuous_apply k₂)

/-- The set `stiefelSet n R` of column-orthonormal real `n × R` matrices is closed. -/
theorem isClosed_stiefelSet (n R : ℕ) : IsClosed (stiefelSet n R) := by
  have hEq : stiefelSet n R = { P : Matrix (Fin n) (Fin R) ℝ | Pᵀ * P = 1 } := by
    ext P; exact mem_stiefelSet_iff
  rw [hEq]
  exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const

private theorem frobenius_norm_sq_eq_trace_transpose_mul_self {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  let _ := Matrix.frobeniusInnerProductSpace (m := Fin m) (n := Fin n) (E := ℝ) (𝕜 := ℝ)
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Left multiplication by a column-orthonormal matrix `P ∈ stiefelSet n R` preserves the
Frobenius norm. -/
theorem frobenius_norm_mul_of_mem_stiefelSet {n R m : ℕ} {P : Matrix (Fin n) (Fin R) ℝ}
    (hP : P ∈ stiefelSet n R) (M : Matrix (Fin R) (Fin m) ℝ) : ‖P * M‖ = ‖M‖ := by
  have hSq : ‖P * M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Pᵀ P M, mem_stiefelSet_iff.mp hP, Matrix.one_mul]
  rw [← Real.sqrt_sq (norm_nonneg (P * M)), ← Real.sqrt_sq (norm_nonneg M), hSq]

/-- Every column-orthonormal matrix `P ∈ stiefelSet n R` has squared Frobenius norm equal to `R`. -/
theorem frobenius_norm_sq_of_mem_stiefelSet {n R : ℕ} {P : Matrix (Fin n) (Fin R) ℝ}
    (hP : P ∈ stiefelSet n R) : ‖P‖ ^ 2 = (R : ℝ) := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, mem_stiefelSet_iff.mp hP,
    Matrix.trace_one, Fintype.card_fin]

/-- The Stiefel set `stiefelSet n R` is compact in `Matrix (Fin n) (Fin R) ℝ`. -/
theorem isCompact_stiefelSet (n R : ℕ) : IsCompact (stiefelSet n R) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_stiefelSet n R)
    (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt R, fun P hP ↦ ?_⟩)
  rw [← Real.sqrt_sq (norm_nonneg P), frobenius_norm_sq_of_mem_stiefelSet hP]

/-- The Stiefel set `stiefelSet n R` is nonempty if and only if `R ≤ n`. -/
theorem nonempty_stiefelSet_iff {n R : ℕ} : (stiefelSet n R).Nonempty ↔ R ≤ n := by
  refine ⟨fun ⟨P, hP⟩ ↦ (Matrix.isOrthonormalCols_iff.mpr (mem_stiefelSet_iff.mp hP)).le_of_fin,
    fun hRn ↦ ⟨(1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hRn), ?_⟩⟩
  rw [mem_stiefelSet_iff]; ext r₁ r₂; simp [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj]

/-- The orthogonal-blueprint parameter space `kiersParamSet J R` is closed. -/
theorem isClosed_kiersParamSet {K : ℕ} (J : Fin K → ℕ) (R : ℕ) :
    IsClosed (kiersParamSet J R) := by
  have hEq : kiersParamSet J R = ⋂ k : Fin K, { p | p.1 k ∈ stiefelSet (J k) R } := by
    ext p; simp [mem_kiersParamSet_iff, mem_stiefelSet_iff]
  rw [hEq]
  exact isClosed_iInter fun k ↦
    (isClosed_stiefelSet (J k) R).preimage ((continuous_apply k).comp continuous_fst)

/-! ### 2. Orthogonal-Blueprint Factorization and Properness -/

/-- Every parameter pair `p ∈ kiersParamSet J R` maps into `parafac2ConstraintSet J R` under
`kiersParamMap`. -/
theorem kiersParamMap_mem_parafac2ConstraintSet {K : ℕ} {J : Fin K → ℕ} {R : ℕ}
    {p : ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) × Matrix (Fin R) (Fin R) ℝ}
    (hp : p ∈ kiersParamSet J R) : kiersParamMap p ∈ parafac2ConstraintSet J R := by
  rw [mem_parafac2ConstraintSet_iff]
  have hGram : ∀ k : Fin K, (kiersParamMap p k)ᵀ * kiersParamMap p k = p.2ᵀ * p.2 := fun k ↦ by
    rw [kiersParamMap_apply, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (p.1 k)ᵀ, mem_kiersParamSet_iff.mp hp k, Matrix.one_mul]
  intro k₁ k₂; rw [hGram k₁, hGram k₂]

private theorem transpose_mem_stiefelSet_of_mem_stiefelSet {R : ℕ} {P : Matrix (Fin R) (Fin R) ℝ}
    (hP : P ∈ stiefelSet R R) : Pᵀ ∈ stiefelSet R R := by
  rw [mem_stiefelSet_iff, Matrix.transpose_transpose]
  exact mul_eq_one_comm.mp (mem_stiefelSet_iff.mp hP)

/-- When `R ≤ J k` for all slices `k`, every family `B ∈ parafac2ConstraintSet J R` admits a
factorization `B_k = P_k * Δ_B` with column-orthonormal `P_k ∈ stiefelSet (J k) R` and shared
blueprint matrix `Δ_B`. -/
theorem exists_kiersParam_of_mem_parafac2ConstraintSet {K : ℕ} {J : Fin K → ℕ} {R : ℕ}
    (hRJ : ∀ k : Fin K, R ≤ J k) {B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ}
    (hB : B ∈ parafac2ConstraintSet J R) :
    ∃ p ∈ kiersParamSet J R, kiersParamMap p = B := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨(fun k ↦ k.elim0, 0), mem_kiersParamSet_iff.mpr fun k ↦ k.elim0,
      funext fun k ↦ k.elim0⟩
  · let k₀ : Fin K := ⟨0, hK⟩
    let Δ_B : Matrix (Fin R) (Fin R) ℝ := CFC.sqrt ((B k₀)ᵀ * B k₀)
    let D : (k : Fin K) → CompactSVD (J k) R R := fun k ↦
      (Matrix.canonicalThinSVD (B k)).castRank (min_eq_right (hRJ k))
    let P : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ := fun k ↦ (D k).U * (D k).Vᵀ
    have hD : ∀ k : Fin K, (D k).IsCompactSVD (B k) := fun k ↦
      (Matrix.isOrderedThinSVD_canonicalThinSVD (B k)).1.castRank (min_eq_right (hRJ k))
    refine ⟨(P, Δ_B), mem_kiersParamSet_iff.mpr fun k ↦ ?_, funext fun k ↦ ?_⟩
    · obtain ⟨hU, hV, -, -⟩ := (Matrix.CompactSVD.isCompactSVD_iff _ _).mp (hD k)
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (D k).Uᵀ, hU, Matrix.one_mul, mul_eq_one_comm.mp hV]
    · obtain ⟨hU, hV, hs, hBk⟩ := (Matrix.CompactSVD.isCompactSVD_iff _ _).mp (hD k)
      rw [Matrix.CompactSVD.eval_def] at hBk
      let H : Matrix (Fin R) (Fin R) ℝ := (D k).V * diagonal (D k).s * (D k).Vᵀ
      let S_half : Matrix (Fin R) (Fin R) ℝ :=
        diagonal (fun c ↦ Real.sqrt ((D k).s c)) * (D k).Vᵀ
      have hDiagSq : diagonal (fun c ↦ Real.sqrt ((D k).s c)) *
          diagonal (fun c ↦ Real.sqrt ((D k).s c)) = diagonal (D k).s := by
        rw [Matrix.diagonal_mul_diagonal]; ext c₁ c₂
        by_cases hc : c₁ = c₂
        · subst hc; simp [Real.mul_self_sqrt (hs c₁)]
        · simp [Matrix.diagonal_apply_ne _ hc]
      have hHalf : S_halfᴴ * S_half = H := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]; dsimp [S_half, H]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), hDiagSq, Matrix.mul_assoc]
      have hH_psd : H.PosSemidef := hHalf ▸ Matrix.posSemidef_conjTranspose_mul_self S_half
      have hH_sq : H * H = (B k₀)ᵀ * B k₀ := by
        calc
          H * H = (D k).V * diagonal (D k).s * ((D k).Vᵀ * (D k).V) *
                    diagonal (D k).s * (D k).Vᵀ := by simp [H, Matrix.mul_assoc]
          _ = ((D k).U * diagonal (D k).s * (D k).Vᵀ)ᵀ *
                ((D k).U * diagonal (D k).s * (D k).Vᵀ) := by
              rw [hV, ← hU]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (B k₀)ᵀ * B k₀ := by rw [← hBk, mem_parafac2ConstraintSet_iff.mp hB k k₀]
      have hH_eq : Δ_B = H := by dsimp [Δ_B]; rw [← hH_sq, CFC.sqrt_mul_self H hH_psd.nonneg]
      rw [kiersParamMap_apply, hH_eq]; dsimp [P, H]
      rw [Matrix.mul_assoc ((D k).U), ← Matrix.mul_assoc ((D k).Vᵀ),
        ← Matrix.mul_assoc ((D k).Vᵀ), hV, Matrix.one_mul, ← Matrix.mul_assoc, ← hBk]

/-- When `R ≤ J k` for all `k`, `parafac2ConstraintSet J R` is the exact image of
`kiersParamSet J R` under `kiersParamMap`. -/
theorem parafac2ConstraintSet_eq_image_kiersParamMap {K : ℕ} {J : Fin K → ℕ} {R : ℕ}
    (hRJ : ∀ k : Fin K, R ≤ J k) :
    parafac2ConstraintSet J R = kiersParamMap '' kiersParamSet J R := by
  ext B
  exact ⟨fun hB ↦ exists_kiersParam_of_mem_parafac2ConstraintSet hRJ hB,
    fun ⟨_, hp, hEq⟩ ↦ hEq ▸ kiersParamMap_mem_parafac2ConstraintSet hp⟩

private theorem continuous_kiersParamMap {K : ℕ} {J : Fin K → ℕ} {R : ℕ} :
    Continuous (kiersParamMap :
      ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) × Matrix (Fin R) (Fin R) ℝ →
        (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) := by
  have hEq : (kiersParamMap :
      ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) × Matrix (Fin R) (Fin R) ℝ →
        (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) = fun p k ↦ p.1 k * p.2 :=
    funext fun p ↦ kiersParamMap_def p
  rw [hEq]
  exact continuous_pi fun k ↦ ((continuous_apply k).comp continuous_fst).matrix_mul continuous_snd

/-- For `0 < K`, the restriction of `kiersParamMap` to `kiersParamSet J R` is a proper map. -/
theorem isProperMap_kiersParamMap_restrict {K : ℕ} {J : Fin K → ℕ} {R : ℕ} (hK : 0 < K) :
    IsProperMap (fun p : kiersParamSet J R ↦ kiersParamMap p.1) := by
  let f : kiersParamSet J R → (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ :=
    fun p ↦ kiersParamMap p.1
  have hCont : Continuous f := continuous_kiersParamMap.comp continuous_subtype_val
  rw [isProperMap_iff_ultrafilter_of_t2]
  refine ⟨hCont, fun 𝒰 y hy ↦ ?_⟩
  let S := Metric.closedBall y 1
  have hComp : IsCompact (f ⁻¹' S) := by
    refine Topology.IsInducing.subtypeVal.isCompact_iff.mpr ?_
    have hImg : Subtype.val '' (f ⁻¹' S) = kiersParamSet J R ∩ kiersParamMap ⁻¹' S := by
      ext q; exact ⟨fun ⟨⟨_, hq⟩, hqS, hEq⟩ ↦ hEq ▸ ⟨hq, hqS⟩, fun ⟨hq, hqS⟩ ↦ ⟨⟨q, hq⟩, hqS, rfl⟩⟩
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · rw [hImg]
      exact (isClosed_kiersParamSet J R).inter
        (Metric.isClosed_closedBall.preimage continuous_kiersParamMap)
    · let k₀ : Fin K := ⟨0, hK⟩
      rcases (Metric.isBounded_closedBall (x := y) (r := 1)).exists_pos_norm_le with ⟨C, _, hC⟩
      rw [isBounded_iff_forall_norm_le]
      refine ⟨max (Real.sqrt R) C, ?_⟩
      rintro _ ⟨⟨q, hq⟩, hqS, rfl⟩
      simp only [Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg (le_trans (Real.sqrt_nonneg R) (le_max_left _ _))).mpr
        fun k ↦ ?_, ?_⟩
      · have hPk : q.1 k ∈ stiefelSet (J k) R :=
          mem_stiefelSet_iff.mpr (mem_kiersParamSet_iff.mp hq k)
        have hNormP : ‖q.1 k‖ = Real.sqrt R := by
          rw [← Real.sqrt_sq (norm_nonneg (q.1 k)), frobenius_norm_sq_of_mem_stiefelSet hPk]
        exact hNormP.le.trans (le_max_left _ _)
      · have hPk₀ : q.1 k₀ ∈ stiefelSet (J k₀) R :=
          mem_stiefelSet_iff.mpr (mem_kiersParamSet_iff.mp hq k₀)
        have hNormΔ : ‖q.2‖ ≤ C := by
          rw [← frobenius_norm_mul_of_mem_stiefelSet hPk₀ q.2, ← kiersParamMap_apply]
          exact (norm_le_pi_norm (kiersParamMap q) k₀).trans (hC (kiersParamMap q) hqS)
        exact hNormΔ.trans (le_max_right _ _)
  have hMem : f ⁻¹' S ∈ 𝒰 := hy (Metric.closedBall_mem_nhds y zero_lt_one)
  rcases hComp.ultrafilter_le_nhds 𝒰 (Filter.le_principal_iff.mpr hMem) with ⟨x, -, hx⟩
  exact ⟨x, hx⟩

/-- The image `kiersParamMap '' kiersParamSet J R` is closed for every `K`, `J`, and `R`. -/
theorem isClosed_image_kiersParamMap {K : ℕ} (J : Fin K → ℕ) (R : ℕ) :
    IsClosed (kiersParamMap '' kiersParamSet J R) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact (show Set.Subsingleton (kiersParamMap '' kiersParamSet J R) from
      fun _ _ _ _ ↦ funext fun k ↦ k.elim0).isClosed
  · have hImg : kiersParamMap '' kiersParamSet J R =
        Set.range (fun p : kiersParamSet J R ↦ kiersParamMap p.1) := by ext; simp
    rw [hImg]; exact (isProperMap_kiersParamMap_restrict hK).isClosed_range

/-! ### 3. Metric Projection onto `𝒫`, Orbit Symmetry, and Rank-One Spheres -/

/-- Every slice family `Z` admits at least one global Frobenius metric projection onto
`parafac2ConstraintSet J R`. -/
theorem exists_parafac2Projection {K : ℕ} {J : Fin K → ℕ} {R : ℕ}
    (Z : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) :
    ∃ Y ∈ parafac2ConstraintSet J R,
      IsMinOn (fun B ↦ ∑ k : Fin K, ‖Z k - B k‖ ^ 2) (parafac2ConstraintSet J R) Y := by
  let obj : ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) → ℝ :=
    fun B ↦ ∑ k : Fin K, ‖Z k - B k‖ ^ 2
  have hCont : Continuous obj := by fun_prop
  have hZeroMem : (0 : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) ∈ parafac2ConstraintSet J R := by
    rw [mem_parafac2ConstraintSet_iff]; intro _ _; simp
  let C₀ : ℝ := obj 0
  let S : Set ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) :=
    parafac2ConstraintSet J R ∩ { B | obj B ≤ C₀ }
  have hClosedS : IsClosed S :=
    (isClosed_parafac2ConstraintSet J R).inter (isClosed_le hCont continuous_const)
  have hBoundedS : Bornology.IsBounded S := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖Z‖ + Real.sqrt (max C₀ 0), fun B hB ↦
      (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg Z) (Real.sqrt_nonneg _))).mpr fun k ↦ ?_⟩
    have hk_sq : ‖Z k - B k‖ ^ 2 ≤ max C₀ 0 :=
      ((Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖Z j - B j‖) (Finset.mem_univ k)).trans
        hB.2).trans (le_max_left C₀ 0)
    have hk_norm : ‖Z k - B k‖ ≤ Real.sqrt (max C₀ 0) := by
      rw [← Real.sqrt_sq (norm_nonneg (Z k - B k))]; exact Real.sqrt_le_sqrt hk_sq
    have hEqB : B k = Z k - (Z k - B k) := by abel
    rw [hEqB]
    exact (norm_sub_le (Z k) (Z k - B k)).trans (add_le_add (norm_le_pi_norm Z k) hk_norm)
  have hZeroS : (0 : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) ∈ S :=
    ⟨hZeroMem, show obj 0 ≤ C₀ from le_rfl⟩
  rcases (Metric.isCompact_of_isClosed_isBounded hClosedS hBoundedS).exists_isMinOn ⟨0, hZeroS⟩
      hCont.continuousOn with ⟨Y, hYS, hMinS⟩
  refine ⟨Y, hYS.1, fun B hB ↦ ?_⟩
  by_cases hBC : obj B ≤ C₀
  · exact hMinS ⟨hB, hBC⟩
  · exact (hMinS hZeroS).trans (le_of_not_ge hBC)

/-- For every blueprint matrix `Δ_B`, the left Stiefel orbit `stiefelOrbit n R Δ_B` is compact. -/
theorem isCompact_stiefelOrbit (n R : ℕ) (Δ_B : Matrix (Fin R) (Fin R) ℝ) :
    IsCompact (stiefelOrbit n R Δ_B) := by
  rw [stiefelOrbit_def]
  exact (isCompact_stiefelSet n R).image (continuous_id.matrix_mul continuous_const)

/-- The squared distance `orbitDistSq M Δ_B` equals the infimum of `‖M - B‖ ^ 2` over
`B ∈ stiefelOrbit n R Δ_B`. -/
theorem orbitDistSq_eq_sInf_stiefelOrbit {n R : ℕ} (M : Matrix (Fin n) (Fin R) ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) :
    orbitDistSq M Δ_B = sInf ((fun B ↦ ‖M - B‖ ^ 2) '' stiefelOrbit n R Δ_B) := by
  rw [orbitDistSq_def, stiefelOrbit_def, ← Set.image_comp]; rfl

private theorem orbitDistSq_nonneg {n R : ℕ} (M : Matrix (Fin n) (Fin R) ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) : 0 ≤ orbitDistSq M Δ_B := by
  rw [orbitDistSq_def]; exact Real.sInf_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ sq_nonneg _

/-- Whenever `R ≤ n`, the infimum defining `orbitDistSq M Δ_B` is attained by some
column-orthonormal matrix `P ∈ stiefelSet n R`. -/
theorem orbitDistSq_attained {n R : ℕ} (hRn : R ≤ n) (M : Matrix (Fin n) (Fin R) ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) :
    ∃ P ∈ stiefelSet n R, ‖M - P * Δ_B‖ ^ 2 = orbitDistSq M Δ_B := by
  let g : Matrix (Fin n) (Fin R) ℝ → ℝ := fun P ↦ ‖M - P * Δ_B‖ ^ 2
  have hCont : Continuous g :=
    ((continuous_const.sub (continuous_id.matrix_mul continuous_const)).norm).pow 2
  rcases (isCompact_stiefelSet n R).exists_isMinOn (nonempty_stiefelSet_iff.mpr hRn)
      hCont.continuousOn with ⟨P, hP, hMin⟩
  have hLeast : IsLeast (g '' stiefelSet n R) (g P) :=
    ⟨⟨P, hP, rfl⟩, fun _ ⟨Q, hQ, hEq⟩ ↦ hEq ▸ hMin hQ⟩
  exact ⟨P, hP, by rw [orbitDistSq_def]; exact hLeast.csInf_eq.symm⟩

/-- For square `R × R` matrices, the squared Frobenius distance to the left orthogonal orbit is
symmetric: `orbitDistSq B_k Δ_B = orbitDistSq Δ_B B_k`. -/
theorem orbitDistSq_symm {R : ℕ} (B_k Δ_B : Matrix (Fin R) (Fin R) ℝ) :
    orbitDistSq B_k Δ_B = orbitDistSq Δ_B B_k := by
  have hSub : ∀ A C : Matrix (Fin R) (Fin R) ℝ,
      ((fun P : Matrix (Fin R) (Fin R) ℝ ↦ ‖A - P * C‖ ^ 2) '' stiefelSet R R) ⊆
        ((fun Q : Matrix (Fin R) (Fin R) ℝ ↦ ‖C - Q * A‖ ^ 2) '' stiefelSet R R) := by
    rintro A C _ ⟨P, hP, rfl⟩
    have hPt : Pᵀ ∈ stiefelSet R R := transpose_mem_stiefelSet_of_mem_stiefelSet hP
    refine ⟨Pᵀ, hPt, ?_⟩
    dsimp only
    have hId : Pᵀ * (A - P * C) = -(C - Pᵀ * A) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, mem_stiefelSet_iff.mp hP, Matrix.one_mul, neg_sub]
    have hNorm : ‖C - Pᵀ * A‖ = ‖A - P * C‖ := by
      rw [← norm_neg, ← hId, frobenius_norm_mul_of_mem_stiefelSet hPt (A - P * C)]
    rw [hNorm]
  rw [orbitDistSq_def, orbitDistSq_def, Set.Subset.antisymm (hSub B_k Δ_B) (hSub Δ_B B_k)]

/-- When `R ≤ J k` for all `k`, the squared Frobenius projection value onto
`parafac2ConstraintSet J R` equals the bilevel infimum over `Δ_B` of
`∑ k, orbitDistSq (B k) Δ_B`. -/
theorem parafac2Projection_eq_iInf_orbitDistSq {K : ℕ} {J : Fin K → ℕ} {R : ℕ}
    (hRJ : ∀ k : Fin K, R ≤ J k) (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) :
    sInf ((fun Y ↦ ∑ k : Fin K, ‖B k - Y k‖ ^ 2) '' parafac2ConstraintSet J R) =
      ⨅ Δ_B : Matrix (Fin R) (Fin R) ℝ, ∑ k : Fin K, orbitDistSq (B k) Δ_B := by
  let obj : ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) → ℝ :=
    fun Y ↦ ∑ k : Fin K, ‖B k - Y k‖ ^ 2
  rcases exists_parafac2Projection B with ⟨Y₀, hY₀, hMin₀⟩
  have hsInf_eq : sInf (obj '' parafac2ConstraintSet J R) = obj Y₀ :=
    IsLeast.csInf_eq ⟨⟨Y₀, hY₀, rfl⟩, fun _ ⟨Y, hY, hEq⟩ ↦ hEq ▸ hMin₀ hY⟩
  rw [hsInf_eq]
  have hBdd : BddBelow (Set.range fun Δ_B : Matrix (Fin R) (Fin R) ℝ ↦
      ∑ k : Fin K, orbitDistSq (B k) Δ_B) :=
    ⟨0, fun _ ⟨Δ_B, hEq⟩ ↦ hEq ▸ Finset.sum_nonneg fun k _ ↦ orbitDistSq_nonneg (B k) Δ_B⟩
  apply le_antisymm
  · refine le_ciInf fun Δ_B ↦ ?_
    choose P hP hDist using fun k : Fin K ↦ orbitDistSq_attained (hRJ k) (B k) Δ_B
    have hpMem : (P, Δ_B) ∈ kiersParamSet J R :=
      mem_kiersParamSet_iff.mpr fun k ↦ mem_stiefelSet_iff.mp (hP k)
    refine (hMin₀ (kiersParamMap_mem_parafac2ConstraintSet hpMem)).trans_eq ?_
    exact Finset.sum_congr rfl fun k _ ↦ by rw [kiersParamMap_apply, hDist k]
  · rcases exists_kiersParam_of_mem_parafac2ConstraintSet hRJ hY₀ with ⟨⟨P₀, Δ₀⟩, hp₀, rfl⟩
    refine (ciInf_le hBdd Δ₀).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [orbitDistSq_def, kiersParamMap_apply]
    have hPk : P₀ k ∈ stiefelSet (J k) R :=
      mem_stiefelSet_iff.mpr (mem_kiersParamSet_iff.mp hp₀ k)
    exact csInf_le ⟨0, fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ sq_nonneg _⟩ ⟨P₀ k, hPk, rfl⟩

/-- When `R ≤ J k` for all `k`, the outer minimization over `Δ_B` in
`∑ k, orbitDistSq (B k) Δ_B` attains its global minimum and equals the squared projection distance
onto `parafac2ConstraintSet J R`. -/
theorem exists_min_sum_orbitDistSq {K : ℕ} {J : Fin K → ℕ} {R : ℕ}
    (hRJ : ∀ k : Fin K, R ≤ J k) (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) :
    ∃ Δ₀ : Matrix (Fin R) (Fin R) ℝ,
      IsMinOn (fun Δ_B ↦ ∑ k : Fin K, orbitDistSq (B k) Δ_B) Set.univ Δ₀ ∧
      ∑ k : Fin K, orbitDistSq (B k) Δ₀ =
        sInf ((fun Y ↦ ∑ k : Fin K, ‖B k - Y k‖ ^ 2) '' parafac2ConstraintSet J R) := by
  let obj : ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) → ℝ :=
    fun Y ↦ ∑ k : Fin K, ‖B k - Y k‖ ^ 2
  rcases exists_parafac2Projection B with ⟨Y₀, hY₀, hMin₀⟩
  have hsInf_eq : sInf (obj '' parafac2ConstraintSet J R) = obj Y₀ :=
    IsLeast.csInf_eq ⟨⟨Y₀, hY₀, rfl⟩, fun _ ⟨Y, hY, hEq⟩ ↦ hEq ▸ hMin₀ hY⟩
  rcases exists_kiersParam_of_mem_parafac2ConstraintSet hRJ hY₀ with ⟨⟨P₀, Δ₀⟩, hp₀, rfl⟩
  have hLeObj : ∑ k : Fin K, orbitDistSq (B k) Δ₀ ≤ obj (kiersParamMap (P₀, Δ₀)) :=
    Finset.sum_le_sum fun k _ ↦ by
      rw [orbitDistSq_def, kiersParamMap_apply]
      have hPk : P₀ k ∈ stiefelSet (J k) R :=
        mem_stiefelSet_iff.mpr (mem_kiersParamSet_iff.mp hp₀ k)
      exact csInf_le ⟨0, fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ sq_nonneg _⟩ ⟨P₀ k, hPk, rfl⟩
  have hObjLe : ∀ Δ_B : Matrix (Fin R) (Fin R) ℝ,
      obj (kiersParamMap (P₀, Δ₀)) ≤ ∑ k : Fin K, orbitDistSq (B k) Δ_B := fun Δ_B ↦ by
    choose P hP hDist using fun k : Fin K ↦ orbitDistSq_attained (hRJ k) (B k) Δ_B
    have hpMem : (P, Δ_B) ∈ kiersParamSet J R :=
      mem_kiersParamSet_iff.mpr fun k ↦ mem_stiefelSet_iff.mp (hP k)
    refine (hMin₀ (kiersParamMap_mem_parafac2ConstraintSet hpMem)).trans_eq ?_
    exact Finset.sum_congr rfl fun k _ ↦ by rw [kiersParamMap_apply, hDist k]
  refine ⟨Δ₀, isMinOn_univ_iff.mpr fun Δ_B ↦ hLeObj.trans (hObjLe Δ_B), ?_⟩
  rw [hsInf_eq]; exact le_antisymm hLeObj (hObjLe Δ₀)

/-- For square `R × R` slices, projecting onto `parafac2ConstraintSet (fun _ ↦ R) R` equals
minimizing the sum of squared distances from `Δ_B` to the slice orbits `stiefelOrbit R R (B k)`. -/
theorem parafac2Projection_square_eq_iInf_orbitDistSq_symm {K R : ℕ}
    (B : (k : Fin K) → Matrix (Fin R) (Fin R) ℝ) :
    sInf ((fun Y ↦ ∑ k : Fin K, ‖B k - Y k‖ ^ 2) '' parafac2ConstraintSet (fun _ ↦ R) R) =
      ⨅ Δ_B : Matrix (Fin R) (Fin R) ℝ, ∑ k : Fin K, orbitDistSq Δ_B (B k) := by
  rw [parafac2Projection_eq_iInf_orbitDistSq (fun _ ↦ le_rfl) B]
  exact iInf_congr fun Δ_B ↦ Finset.sum_congr rfl fun k _ ↦ orbitDistSq_symm (B k) Δ_B

/-- For square `R × R` slices, there exists a blueprint `Δ₀` attaining the global minimum of
`∑ k, orbitDistSq Δ_B (B k)` equal to the squared projection distance onto
`parafac2ConstraintSet (fun _ ↦ R) R`. -/
theorem exists_min_sum_orbitDistSq_symm {K R : ℕ}
    (B : (k : Fin K) → Matrix (Fin R) (Fin R) ℝ) :
    ∃ Δ₀ : Matrix (Fin R) (Fin R) ℝ,
      IsMinOn (fun Δ_B ↦ ∑ k : Fin K, orbitDistSq Δ_B (B k)) Set.univ Δ₀ ∧
      ∑ k : Fin K, orbitDistSq Δ₀ (B k) =
        sInf ((fun Y ↦ ∑ k : Fin K, ‖B k - Y k‖ ^ 2) '' parafac2ConstraintSet (fun _ ↦ R) R) := by
  rcases exists_min_sum_orbitDistSq (fun _ ↦ le_rfl) B with ⟨Δ₀, hMin, hVal⟩
  have hFun : (fun Δ_B : Matrix (Fin R) (Fin R) ℝ ↦ ∑ k : Fin K, orbitDistSq Δ_B (B k)) =
      fun Δ_B ↦ ∑ k : Fin K, orbitDistSq (B k) Δ_B :=
    funext fun Δ_B ↦ Finset.sum_congr rfl fun k _ ↦ orbitDistSq_symm Δ_B (B k)
  refine ⟨Δ₀, hFun ▸ hMin, ?_⟩
  simpa [orbitDistSq_symm Δ₀] using hVal

/-- In the single-component case `R = 1`, `P ∈ stiefelSet n 1` holds if and only if `‖P‖ = 1`. -/
theorem mem_stiefelSet_rankOne_iff {n : ℕ} {P : Matrix (Fin n) (Fin 1) ℝ} :
    P ∈ stiefelSet n 1 ↔ ‖P‖ = 1 := by
  have hSq : ‖P‖ ^ 2 = (Pᵀ * P) 0 0 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]; simp [Matrix.trace]
  rw [mem_stiefelSet_iff]
  refine ⟨fun hP ↦ ?_, fun hNorm ↦ ?_⟩
  · have h1 : ‖P‖ ^ 2 = 1 := by rw [hSq, hP]; simp
    nlinarith [norm_nonneg P]
  · ext r₁ r₂; fin_cases r₁; fin_cases r₂; simpa [hNorm] using hSq.symm

/-- In the single-component case `R = 1`, a slice family `Y` lies in `parafac2ConstraintSet J 1`
if and only if all slices have equal Frobenius norm. -/
theorem mem_parafac2ConstraintSet_rankOne_iff {K : ℕ} {J : Fin K → ℕ}
    {Y : (k : Fin K) → Matrix (Fin (J k)) (Fin 1) ℝ} :
    Y ∈ parafac2ConstraintSet J 1 ↔ ∀ k₁ k₂ : Fin K, ‖Y k₁‖ = ‖Y k₂‖ := by
  have hEntry : ∀ k : Fin K, ((Y k)ᵀ * Y k) 0 0 = ‖Y k‖ ^ 2 := fun k ↦ by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]; simp [Matrix.trace]
  rw [mem_parafac2ConstraintSet_iff]
  refine ⟨fun hY k₁ k₂ ↦ ?_, fun hNorm k₁ k₂ ↦ ?_⟩
  · have hEqSq : ‖Y k₁‖ ^ 2 = ‖Y k₂‖ ^ 2 := by rw [← hEntry k₁, ← hEntry k₂, hY k₁ k₂]
    nlinarith [norm_nonneg (Y k₁), norm_nonneg (Y k₂)]
  · ext r₁ r₂; fin_cases r₁; fin_cases r₂
    change ((Y k₁)ᵀ * Y k₁) 0 0 = ((Y k₂)ᵀ * Y k₂) 0 0
    rw [hEntry k₁, hEntry k₂, hNorm k₁ k₂]

/-- For `0 < K`, the squared Frobenius distance from any rank-one family `B` to any feasible
family `Y ∈ parafac2ConstraintSet J 1` is bounded below by the sum of squared deviations of
`‖B k‖` from the average slice norm `(K : ℝ)⁻¹ * ∑ k, ‖B k‖`. -/
theorem rankOne_parafac2Projection_lower_bound {K : ℕ} {J : Fin K → ℕ} (hK : 0 < K)
    (B Y : (k : Fin K) → Matrix (Fin (J k)) (Fin 1) ℝ) (hY : Y ∈ parafac2ConstraintSet J 1) :
    let avgRadius := (K : ℝ)⁻¹ * ∑ k : Fin K, ‖B k‖
    ∑ k : Fin K, (‖B k‖ - avgRadius) ^ 2 ≤ ∑ k : Fin K, ‖B k - Y k‖ ^ 2 := by
  intro avgRadius
  let δ : ℝ := ‖Y ⟨0, hK⟩‖
  have hYNorm : ∀ k : Fin K, ‖Y k‖ = δ := fun k ↦
    mem_parafac2ConstraintSet_rankOne_iff.mp hY k ⟨0, hK⟩
  have hPointwise : ∑ k : Fin K, (‖B k‖ - δ) ^ 2 ≤ ∑ k : Fin K, ‖B k - Y k‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ by
      have hTri : |‖B k‖ - δ| ≤ ‖B k - Y k‖ := hYNorm k ▸ abs_norm_sub_norm_le (B k) (Y k)
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hTri)
  have hMeanZero : ∑ k : Fin K, (‖B k‖ - avgRadius) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [avgRadius]; rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hK.ne'), sub_self]
  have hExpand : ∑ k : Fin K, (‖B k‖ - δ) ^ 2 =
      ∑ k : Fin K, (‖B k‖ - avgRadius) ^ 2 + (K : ℝ) * (avgRadius - δ) ^ 2 := by
    have hTerm : ∀ k : Fin K, (‖B k‖ - δ) ^ 2 =
        (‖B k‖ - avgRadius) ^ 2 + 2 * (avgRadius - δ) * (‖B k‖ - avgRadius) +
          (avgRadius - δ) ^ 2 := fun _ ↦ by ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hMeanZero, mul_zero, add_zero]
  linarith [mul_nonneg (Nat.cast_nonneg K) (sq_nonneg (avgRadius - δ))]

/-- Explicit radial rescaling onto the sphere of radius `(K : ℝ)⁻¹ * ∑ k, ‖B k‖` yields an exact
global Frobenius metric projection of `B` onto `parafac2ConstraintSet J 1`. -/
theorem rankOne_parafac2Projection_avgSphere {K : ℕ} {J : Fin K → ℕ} (hK : 0 < K)
    (B u : (k : Fin K) → Matrix (Fin (J k)) (Fin 1) ℝ)
    (hu : ∀ k : Fin K, u k ∈ stiefelSet (J k) 1) :
    let avgRadius := (K : ℝ)⁻¹ * ∑ k : Fin K, ‖B k‖
    let Y_star : (k : Fin K) → Matrix (Fin (J k)) (Fin 1) ℝ := fun k ↦
      if B k = 0 then avgRadius • u k else (avgRadius / ‖B k‖) • B k
    Y_star ∈ parafac2ConstraintSet J 1 ∧
      (∀ k : Fin K, ‖Y_star k‖ = avgRadius) ∧
      ∑ k : Fin K, ‖B k - Y_star k‖ ^ 2 = ∑ k : Fin K, (‖B k‖ - avgRadius) ^ 2 ∧
      IsMinOn (fun Y ↦ ∑ k : Fin K, ‖B k - Y k‖ ^ 2) (parafac2ConstraintSet J 1) Y_star := by
  intro avgRadius Y_star
  have hAvgNonneg : 0 ≤ avgRadius :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun k _ ↦ norm_nonneg (B k))
  have hNormY : ∀ k : Fin K, ‖Y_star k‖ = avgRadius := fun k ↦ by
    dsimp [Y_star]; split_ifs with hBk
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hAvgNonneg,
        mem_stiefelSet_rankOne_iff.mp (hu k), mul_one]
    · have hPos : 0 < ‖B k‖ := norm_pos_iff.mpr hBk
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hAvgNonneg hPos.le),
        div_mul_cancel₀ _ hPos.ne']
  have hMem : Y_star ∈ parafac2ConstraintSet J 1 :=
    mem_parafac2ConstraintSet_rankOne_iff.mpr fun k₁ k₂ ↦ by rw [hNormY k₁, hNormY k₂]
  have hDist : ∑ k : Fin K, ‖B k - Y_star k‖ ^ 2 = ∑ k : Fin K, (‖B k‖ - avgRadius) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp [Y_star]; split_ifs with hBk
      · rw [hBk, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hAvgNonneg,
          mem_stiefelSet_rankOne_iff.mp (hu k), mul_one, norm_zero, zero_sub, neg_sq]
      · have hPos : 0 < ‖B k‖ := norm_pos_iff.mpr hBk
        have hSub : B k - (avgRadius / ‖B k‖) • B k = ((‖B k‖ - avgRadius) / ‖B k‖) • B k := by
          rw [sub_div, div_self hPos.ne', sub_smul, one_smul]
        rw [hSub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hPos,
          div_mul_cancel₀ _ hPos.ne', sq_abs]
  refine ⟨hMem, hNormY, hDist, fun Y hY ↦ ?_⟩
  change ∑ k : Fin K, ‖B k - Y_star k‖ ^ 2 ≤ ∑ k : Fin K, ‖B k - Y k‖ ^ 2
  rw [hDist]; exact rankOne_parafac2Projection_lower_bound hK B Y hY

/-- Whenever `0 < K` and `1 ≤ J k` for all `k`, there exists a rank-one average-sphere projection
`Y_star ∈ parafac2ConstraintSet J 1` of constant slice norm `(K : ℝ)⁻¹ * ∑ k, ‖B k‖` achieving the
global minimum distance to `B`. -/
theorem exists_rankOne_parafac2Projection_avgSphere {K : ℕ} {J : Fin K → ℕ} (hK : 0 < K)
    (hJ : ∀ k : Fin K, 1 ≤ J k) (B : (k : Fin K) → Matrix (Fin (J k)) (Fin 1) ℝ) :
    let avgRadius := (K : ℝ)⁻¹ * ∑ k : Fin K, ‖B k‖
    ∃ Y_star ∈ parafac2ConstraintSet J 1,
      (∀ k : Fin K, ‖Y_star k‖ = avgRadius) ∧
      ∑ k : Fin K, ‖B k - Y_star k‖ ^ 2 = ∑ k : Fin K, (‖B k‖ - avgRadius) ^ 2 ∧
      IsMinOn (fun Y ↦ ∑ k : Fin K, ‖B k - Y k‖ ^ 2) (parafac2ConstraintSet J 1) Y_star := by
  intro avgRadius
  choose u hu using fun k : Fin K ↦ nonempty_stiefelSet_iff.mpr (hJ k)
  rcases rankOne_parafac2Projection_avgSphere hK B u hu with ⟨hMem, hNorm, hDist, hMin⟩
  exact ⟨_, hMem, hNorm, hDist, hMin⟩

end

end Papers.arxiv_2110_01278
