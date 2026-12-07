module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Balaji, R. B. Bapat, Shivani Goel,
   "Generalized Euclidean distance matrices", arXiv:2103.03603,
   https://arxiv.org/abs/2103.03603. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_03603.MoorePenrose

/-!
# Generalized Euclidean Distance Matrices: Circum-GEDMs, Rank Dichotomy, and Pseudoinverse Formula

This module formalizes Section 2.5 (Generalized Circum Euclidean distance matrix) of R. Balaji,
R. B. Bapat, and Shivani Goel, *Generalized Euclidean distance matrices* (`arXiv:2103.03603v2`),
under standard Lean axioms.

## Main declarations

* **Circum-EDMs and circum-GEDMs (Definition 2.16 and Tarazaga–Hayden–Wells characterization)**:
  `IsCircumEDM`, `isCircumEDM_def`, `isCircumEDM_iff_exists_innerProductSpace`,
  `IsCircumEDM.isEDM`, `IsCircumEDM.ne_zero`, `isCircumEDM_iff_exists_eq_mulVec`,
  `isCircumEDM_iff_onesVec_dotProduct_pinv_pos`, `IsCircumGEDM`, `isCircumGEDM_def`,
  `isCircumGEDM_iff_exists_innerProductSpace`, `IsCircumGEDM.isGEDM`, `IsCircumGEDM.ne_zero`,
  `IsCircumGEDM.isCircumEDM_iff_diag_eq_zero`, `isCircumEDM_iff_isEDM_and_isCircumGEDM`.
* **Main Section 2.5 theorems**:
  `IsGEDM.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos` (Theorem 2.17),
  `IsCircumGEDM.rank_eq_rank_add_one` and `rank_gedm_eq_rank_add_one_or_add_two`
  (Corollary 2.18 `\label{nulld}`),
  `IsCircumGEDM.pinv_eq_neg_inv_smul_pinv_add` (Theorem 2.19 `\label{mpinverse}`).
* **Concrete circum-GEDM, singular circum-GEDM, and non-circum-GEDM witnesses**:
  `exampleCircumLaplacian`, `exampleCircumGEDM`, `exampleCircumGEDM_isCircumGEDM`,
  `circumK3Laplacian`, `circumK3GEDM`, `circumK3GEDM_isCircumGEDM`,
  `exampleSingularCircumLaplacian`,
  `exampleSingularCircumGEDM`, `exampleSingularCircumGEDM_isCircumGEDM`,
  `rank_exampleSingularCircumLaplacian_eq_two`, `rank_exampleSingularCircumGEDM_eq_three`,
  `exampleNonCircumLaplacian`, `exampleNonCircumGEDM`, `exampleNonCircumGEDM_isGEDM`,
  `exampleNonCircumGEDM_not_isCircumGEDM`, `rank_exampleNonCircumLaplacian_eq_one`,
  `rank_exampleNonCircumGEDM_eq_three`.

## Source correspondence

* Section 2.5 Circum-EDM definition and Tarazaga–Hayden–Wells characterization:
  `IsCircumEDM`, `isCircumEDM_iff_exists_eq_mulVec`,
  `isCircumEDM_iff_onesVec_dotProduct_pinv_pos`.
* Section 2.5 Definition 2.16:
  `IsCircumGEDM`, `isCircumGEDM_def`, `isCircumGEDM_iff_exists_innerProductSpace`.
* Section 2.5 Theorem 2.17:
  `IsGEDM.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos`.
* Section 2.5 Corollary 2.18 (`\label{nulld}`):
  `IsCircumGEDM.rank_eq_rank_add_one`, `rank_gedm_eq_rank_add_one_or_add_two` (making Section 2's
  standing nonzero assumption `L ≠ 0` explicit in the non-circum-GEDM branch).
* Section 2.5 Theorem 2.19 (`\label{mpinverse}`):
  `IsCircumGEDM.pinv_eq_neg_inv_smul_pinv_add`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Finset InnerProductSpace Matrix

namespace Papers.arxiv_2103_03603

section Section25

/-! ### 1. Inner-product and residual helpers for spherical realizations -/

private lemma vecMulVec_smul_right' {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    Matrix.vecMulVec x (c • y) = c • Matrix.vecMulVec x y := by
  ext i j; simp [Matrix.vecMulVec_apply]; ring

private lemma vecMulVec_smul_left' {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    Matrix.vecMulVec (c • x) y = c • Matrix.vecMulVec x y := by
  ext i j; simp [Matrix.vecMulVec_apply]; ring

private lemma IsGenLaplacian.isSymm_pinv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L.pinv.IsSymm :=
  L.pinv.isHermitian_iff_isSymm.mp (L.isHermitian_iff_isSymm.mpr hL.isSymm).pinv

private lemma IsGenLaplacian.posSemidef_pinv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L.pinv.PosSemidef := by
  have h1 : L.pinv = L.pinvᴴ * L * L.pinv := by
    have hs : L.pinvᴴ = L.pinv := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hL.isSymm_pinv.eq
    rw [hs, Matrix.pinv_mul_self_mul_pinv]
  rw [h1]
  exact hL.posSemidef.conjTranspose_mul_mul_same L.pinv

private lemma dotProduct_pinv_mulVec_nonneg {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ (L.pinv *ᵥ v) := by
  simpa [star_trivial] using hL.posSemidef_pinv.dotProduct_mulVec_nonneg v

private lemma IsGenLaplacian.pinv_mulVec_onesVec {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L.pinv *ᵥ onesVec n = 0 := by
  have hcomm : L * L.pinv = L.pinv * L := by
    have h1 := ((L * L.pinv).isHermitian_iff_isSymm.mp (Matrix.isHermitian_mul_pinv L)).eq
    rw [Matrix.transpose_mul, hL.isSymm.eq, hL.isSymm_pinv.eq] at h1
    exact h1.symm
  calc L.pinv *ᵥ onesVec n
      = (L.pinv * L * L.pinv) *ᵥ onesVec n := by rw [Matrix.pinv_mul_self_mul_pinv]
    _ = (L.pinv * (L * L.pinv)) *ᵥ onesVec n := by rw [Matrix.mul_assoc]
    _ = (L.pinv * (L.pinv * L)) *ᵥ onesVec n := by rw [hcomm]
    _ = ((L.pinv * L.pinv) * L) *ᵥ onesVec n := by rw [← Matrix.mul_assoc]
    _ = (L.pinv * L.pinv) *ᵥ (L *ᵥ onesVec n) := by rw [← Matrix.mulVec_mulVec]
    _ = 0 := by rw [hL.mulVec_onesVec, Matrix.mulVec_zero]

private lemma IsGenLaplacian.vecMul_onesVec_pinv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : onesVec n ᵥ* L.pinv = 0 := by
  rw [← Matrix.mulVec_transpose, hL.isSymm_pinv.eq, hL.pinv_mulVec_onesVec]

private lemma IsGenLaplacian.mul_pinv_mulVec_onesVec {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : (L * L.pinv) *ᵥ onesVec n = 0 := by
  rw [← Matrix.mulVec_mulVec, hL.pinv_mulVec_onesVec, Matrix.mulVec_zero]

private lemma gramMatrix_posSemidef {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (y : Fin n → V) :
    (Matrix.of fun i j ↦ ⟪y i, y j⟫_ℝ).PosSemidef := by
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪y i, y j⟫_ℝ
  have hsymm : G.IsSymm := by ext i j; simp [G, real_inner_comm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun w ↦ ?_⟩
  simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hsq : ∑ i : Fin n, w i * ∑ j : Fin n, ⟪y i, y j⟫_ℝ * w j =
      ‖∑ i : Fin n, w i • y i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [hsq]; exact sq_nonneg _

private lemma gramMatrix_isGenLaplacian {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : Fin n → V) (hsum0 : ∑ i, x i = 0) :
    IsGenLaplacian (Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ) := by
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ
  have hsymm : L.IsSymm := by ext i j; simp [L, real_inner_comm]
  refine (isGenLaplacian_def L).mpr ⟨hsymm, gramMatrix_posSemidef x, ?_⟩
  ext i; simp [L, Matrix.mulVec, dotProduct, ← inner_sum, hsum0]

private lemma gedmDiagResidual_eq_zero_of_spherical {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : Fin n → V) (v : V) (r : ℝ)
    (hxv : ∀ i, ‖x i - v‖ ^ 2 = r) (hsum0 : ∑ i, x i = 0) :
    gedmDiagResidual (Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ) = 0 := by
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ
  let S : Submodule ℝ V := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let v₀ : V := S.starProjection v
  have hv_inner : ∀ i, ⟪x i, v₀⟫_ℝ = ⟪x i, v⟫_ℝ := fun i ↦ by
    have horth : v - v₀ ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hmem : x i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have h0 := Submodule.inner_right_of_mem_orthogonal hmem horth
    rw [inner_sub_right, sub_eq_zero] at h0
    exact h0.symm
  have hv_mem : v₀ ∈ S := Submodule.starProjection_apply_mem S v
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv_mem
  obtain ⟨c, hc⟩ := hv_mem
  have hL_diag : L.diag = (r - ‖v‖ ^ 2) • onesVec n + L *ᵥ (fun j ↦ 2 * c j) := by
    ext i
    have hi : ‖x i‖ ^ 2 - 2 * ⟪x i, v⟫_ℝ + ‖v‖ ^ 2 = r := by
      have h1 := hxv i
      rw [norm_sub_sq_real] at h1
      linarith
    have hinner : ⟪x i, v⟫_ℝ = ∑ j : Fin n, c j * ⟪x i, x j⟫_ℝ := by
      rw [← hv_inner i, ← hc,
        Finsupp.sum_fintype c (fun i a ↦ a • x i) (fun _ ↦ zero_smul _ _), inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right]
    simp only [L, Matrix.diag_apply, Matrix.of_apply, real_inner_self_eq_norm_sq, Pi.add_apply,
      Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct]
    calc ‖x i‖ ^ 2 = (r - ‖v‖ ^ 2) + 2 * ⟪x i, v⟫_ℝ := by linarith
      _ = (r - ‖v‖ ^ 2) + ∑ j : Fin n, ⟪x i, x j⟫_ℝ * (2 * c j) := by
          rw [hinner, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hL : IsGenLaplacian L := gramMatrix_isGenLaplacian x hsum0
  have hPL : centeringProj n * L = L := by
    have h1 : (L * centeringProj n)ᵀ = Lᵀ := by
      rw [centeringProj_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
        allOnesMatrix_eq_vecMulVec_onesVec, Matrix.mul_vecMulVec, hL.mulVec_onesVec,
        Matrix.zero_vecMulVec, smul_zero, sub_zero]
    rwa [Matrix.transpose_mul, transpose_centeringProj, hL.isSymm.eq] at h1
  rw [gedmDiagResidual_def, hL_diag, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, centeringProj_mulVec_onesVec, smul_zero, zero_add,
    show (Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ) = L from rfl,
    hL.mul_pinv_mulVec_onesVec, smul_zero, zero_add, Matrix.mulVec_mulVec, hPL,
    Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self, sub_self]

/-! ### 2. Circum-EDMs and circum-GEDMs -/

/-- A nonzero `n × n` real matrix `E` is a **circum Euclidean distance matrix (circum-EDM)** if
there exist points `p 0, …, p (n - 1)` in a finite-dimensional Euclidean space lying on the
surface of a hypersphere of positive radius `r > 0` (`‖p i - v‖^2 = r` for all `i`) such that
`E i j = ‖p i - p j‖^2`. -/
def IsCircumEDM {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  E ≠ 0 ∧ ∃ (m : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (r : ℝ),
    0 < r ∧ (∀ i, ‖p i - v‖ ^ 2 = r) ∧ E = Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2

/-- Definitional unfolding of `IsCircumEDM`. -/
theorem isCircumEDM_def {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) :
    IsCircumEDM E ↔ E ≠ 0 ∧ ∃ (m : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin m))
      (v : EuclideanSpace ℝ (Fin m)) (r : ℝ),
      0 < r ∧ (∀ i, ‖p i - v‖ ^ 2 = r) ∧ E = Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2 := by rfl

/-- Every circum-EDM is nonzero. -/
theorem IsCircumEDM.ne_zero {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : IsCircumEDM E) :
    E ≠ 0 := hE.1

/-- Every circum-EDM is a Euclidean distance matrix. -/
theorem IsCircumEDM.isEDM {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : IsCircumEDM E) :
    IsEDM E := by
  obtain ⟨_, m, p, _, _, _, _, rfl⟩ := hE
  exact isEDM_iff_exists_innerProductSpace.{0}.mpr
    ⟨EuclideanSpace ℝ (Fin m), inferInstance, inferInstance, p, fun i j ↦ by simp⟩

/-- Universe-polymorphic inner-product-space characterization of `IsCircumEDM`. -/
theorem isCircumEDM_iff_exists_innerProductSpace.{u} {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) :
    IsCircumEDM E ↔ E ≠ 0 ∧ ∃ (V : Type u) (_ : NormedAddCommGroup V)
      (_ : InnerProductSpace ℝ V) (p : Fin n → V) (v : V) (r : ℝ),
      0 < r ∧ (∀ i, ‖p i - v‖ ^ 2 = r) ∧ E = Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2 := by
  constructor
  · rintro ⟨hE0, m, p, v, r, hr, hpv, rfl⟩
    let emb : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (ULift.{u} (Fin m)) := fun z ↦
      WithLp.toLp 2 (fun k : ULift.{u} (Fin m) ↦ z.ofLp k.down)
    have hemb_sub : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin m), ‖emb z₁ - emb z₂‖ ^ 2 = ‖z₁ - z₂‖ ^ 2 :=
      fun z₁ z₂ ↦ by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        exact Equiv.ulift.sum_comp fun k ↦ ‖(z₁ - z₂).ofLp k‖ ^ 2
    exact ⟨hE0, EuclideanSpace ℝ (ULift.{u} (Fin m)), inferInstance, inferInstance,
      fun i ↦ emb (p i), emb v, r, hr, fun i ↦ (hemb_sub (p i) v).trans (hpv i),
      by ext i j; simp [hemb_sub]⟩
  · rintro ⟨hE0, V, hN, hI, p, v, r, hr, hpv, rfl⟩
    let _ := hN; let _ := hI
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪p i - v, p j - v⟫_ℝ
    have hG_herm : G.IsHermitian := by
      ext i j; simp [G, real_inner_comm]
    let q : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
      WithLp.toLp 2 fun k : Fin n ↦ Real.sqrt (hG_herm.eigenvalues k) * hG_herm.eigenvectorBasis k i
    have hG_psd : G.PosSemidef := gramMatrix_posSemidef fun i ↦ p i - v
    have hq_inner : ∀ i j : Fin n, ⟪q i, q j⟫_ℝ = G i j := fun i j ↦ by
      rw [PiLp.inner_apply]
      have heig := hG_herm.spectral_theorem
      have hij := Matrix.ext_iff.mpr heig i j
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, RCLike.star_def, conj_trivial,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.IsHermitian.eigenvectorUnitary_apply] at hij
      have hnn : ∀ k : Fin n, 0 ≤ hG_herm.eigenvalues k := hG_psd.eigenvalues_nonneg
      have hsum_eq : ∑ k : Fin n, ⟪(q i).ofLp k, (q j).ofLp k⟫_ℝ =
          ∑ k : Fin n, (hG_herm.eigenvectorBasis k).ofLp i *
            (RCLike.ofReal ∘ hG_herm.eigenvalues) k *
            (hG_herm.eigenvectorBasis k).ofLp j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [q, RCLike.inner_apply, conj_trivial, Function.comp_apply,
          RCLike.ofReal_real_eq_id, id_eq]
        calc Real.sqrt (hG_herm.eigenvalues k) * (hG_herm.eigenvectorBasis k).ofLp j *
              (Real.sqrt (hG_herm.eigenvalues k) * (hG_herm.eigenvectorBasis k).ofLp i)
            = (Real.sqrt (hG_herm.eigenvalues k) * Real.sqrt (hG_herm.eigenvalues k)) *
                ((hG_herm.eigenvectorBasis k).ofLp i *
                  (hG_herm.eigenvectorBasis k).ofLp j) := by ring
          _ = hG_herm.eigenvalues k *
                ((hG_herm.eigenvectorBasis k).ofLp i *
                  (hG_herm.eigenvectorBasis k).ofLp j) := by
              rw [Real.mul_self_sqrt (hnn k)]
          _ = (hG_herm.eigenvectorBasis k).ofLp i * hG_herm.eigenvalues k *
                (hG_herm.eigenvectorBasis k).ofLp j := by ring
      exact hsum_eq.trans hij.symm
    refine ⟨hE0, n, q, 0, r, hr, fun i ↦ ?_, ?_⟩
    · rw [sub_zero, ← real_inner_self_eq_norm_sq, hq_inner i i]
      simpa [G, real_inner_self_eq_norm_sq] using hpv i
    · ext i j
      simp only [Matrix.of_apply]
      calc ‖p i - p j‖ ^ 2
          = ‖(p i - v) - (p j - v)‖ ^ 2 := by congr 1; abel_nf
        _ = ‖p i - v‖ ^ 2 - 2 * ⟪p i - v, p j - v⟫_ℝ + ‖p j - v‖ ^ 2 := norm_sub_sq_real _ _
        _ = ‖q i‖ ^ 2 - 2 * ⟪q i, q j⟫_ℝ + ‖q j‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq (q i), ← real_inner_self_eq_norm_sq (q j),
              hq_inner, hq_inner, hq_inner]
            simp only [G, Matrix.of_apply, real_inner_self_eq_norm_sq]
        _ = ‖q i - q j‖ ^ 2 := (norm_sub_sq_real (q i) (q j)).symm

/-- A nonzero `n × n` real matrix `D` is a **circum generalized Euclidean distance matrix
(circum-GEDM)** (Definition 2.16) if there exist positive scalars `a, b > 0` and vectors
`x 0, …, x (n - 1)` in a finite-dimensional Euclidean space with `∑ i, x i = 0` lying on the
surface of a hypersphere of positive radius `r > 0` (`‖x i - v‖^2 = r` for all `i`) such that
`D i j = ‖a • x i - b • x j‖^2`. -/
def IsCircumGEDM {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  D ≠ 0 ∧ ∃ (a : ℝ) (b : ℝ) (m : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (r : ℝ),
    0 < a ∧ 0 < b ∧ 0 < r ∧ (∑ i, x i = 0) ∧
    (∀ i, ‖x i - v‖ ^ 2 = r) ∧
    D = Matrix.of fun i j ↦ ‖a • x i - b • x j‖ ^ 2

/-- Definitional unfolding of `IsCircumGEDM`. -/
theorem isCircumGEDM_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    IsCircumGEDM D ↔ D ≠ 0 ∧ ∃ (a : ℝ) (b : ℝ) (m : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin m))
      (v : EuclideanSpace ℝ (Fin m)) (r : ℝ),
      0 < a ∧ 0 < b ∧ 0 < r ∧ (∑ i, x i = 0) ∧
      (∀ i, ‖x i - v‖ ^ 2 = r) ∧
      D = Matrix.of fun i j ↦ ‖a • x i - b • x j‖ ^ 2 := by rfl

/-- Every circum-GEDM is nonzero. -/
theorem IsCircumGEDM.ne_zero {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsCircumGEDM D) :
    D ≠ 0 := hD.1

/-- Every circum-GEDM is a generalized Euclidean distance matrix. -/
theorem IsCircumGEDM.isGEDM {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsCircumGEDM D) :
    IsGEDM D := by
  obtain ⟨_, a, b, m, x, _, _, ha, hb, _, hsum0, _, rfl⟩ := hD
  refine isGEDM_iff_exists_innerProductSpace.{0}.mpr
    ⟨a, ha, b, hb, EuclideanSpace ℝ (Fin m), inferInstance, inferInstance, x, hsum0,
      fun i j ↦ by simp⟩

/-- A circum-GEDM is a circum-EDM if and only if its diagonal vanishes. -/
theorem IsCircumGEDM.isCircumEDM_iff_diag_eq_zero {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsCircumGEDM D) : IsCircumEDM D ↔ D.diag = 0 := by
  refine ⟨fun hC ↦ hC.isEDM.diag_eq_zero, fun hdiag ↦ ?_⟩
  obtain ⟨hD0, a, b, m, x, v, r, ha, hb, hr, hsum0, hxv, rfl⟩ := hD
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q ↦ ⟪x p, x q⟫_ℝ
  have hL : IsGenLaplacian L := gramMatrix_isGenLaplacian x hsum0
  have hab_eq : (Matrix.of fun p q ↦ ‖a • x p - b • x q‖ ^ 2) = gedm a b L := by
    ext p q
    simp only [Matrix.of_apply, gedm_apply, L, ← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_comm (x q) (x p)]
    ring
  have hL0 : L ≠ 0 := fun h0 ↦ hD0 (hab_eq.trans ((gedm_eq_zero_iff ha hb hL).mpr h0))
  have hab : a = b := by
    rw [hab_eq] at hdiag
    exact (gedm_diag_eq_zero_iff hL hL0).mp hdiag
  subst hab
  refine ⟨hD0, m, fun i ↦ a • x i, a • v, a ^ 2 * r, by positivity, fun i ↦ ?_, rfl⟩
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow, hxv i]

/-- A matrix is a circum-EDM if and only if it is both an EDM and a circum-GEDM. -/
theorem isCircumEDM_iff_isEDM_and_isCircumGEDM {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    IsCircumEDM D ↔ IsEDM D ∧ IsCircumGEDM D := by
  constructor
  · intro hC
    refine ⟨hC.isEDM, ?_⟩
    obtain ⟨hD0, m, p, v, r, hr, hpv, rfl⟩ := hC
    have hn : n ≠ 0 := by rintro rfl; apply hD0; ext i; exact i.elim0
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let c : EuclideanSpace ℝ (Fin m) := (n : ℝ)⁻¹ • ∑ i : Fin n, p i
    refine ⟨hD0, 1, 1, m, fun i ↦ p i - c, v - c, r, zero_lt_one, zero_lt_one, hr, ?_, ?_, ?_⟩
    · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, show c = (n : ℝ)⁻¹ • ∑ i : Fin n, p i from rfl,
        smul_smul, mul_inv_cancel₀ hn0, one_smul, sub_self]
    · intro i; rw [sub_sub_sub_cancel_right]; exact hpv i
    · ext i j; simp [sub_sub_sub_cancel_right]
  · rintro ⟨hEDM, hCG⟩
    exact hCG.isCircumEDM_iff_diag_eq_zero.mpr hEDM.diag_eq_zero

/-! ### 3. Main theorems of Section 2.5 -/

/-- **Theorem 2.17**: for any generalized Euclidean distance matrix `D`, `D` is a circum-GEDM if
and only if `1ᵀ D† 1 > 0`. -/
theorem IsGEDM.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D) :
    IsCircumGEDM D ↔ 0 < onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n) := by
  constructor
  · rintro ⟨hD0, a, b, m, x, v, r, ha, hb, _, hsum0, hxv, rfl⟩
    let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ
    have hL : IsGenLaplacian L := gramMatrix_isGenLaplacian x hsum0
    have hD_eq : (Matrix.of fun i j ↦ ‖a • x i - b • x j‖ ^ 2) = gedm a b L := by
      ext i j
      simp only [Matrix.of_apply, gedm_apply, L, ← real_inner_self_eq_norm_sq, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_comm (x j) (x i)]
      ring
    have hL0 : L ≠ 0 := by
      intro h0; apply hD0; rw [hD_eq, (gedm_eq_zero_iff ha hb hL).mpr h0]
    rw [hD_eq]
    exact (zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero
      ha hb hL hL0).mpr (gedmDiagResidual_eq_zero_of_spherical x v r hxv hsum0)
  · intro hpos
    obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := (isGEDM_def D).mp hD
    have hD0 : gedm a b L ≠ 0 := by
      intro h0; rw [h0, Matrix.pinv_zero, Matrix.zero_mulVec, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨hn2, hL0, htr⟩ := two_le_and_trace_pos_of_gedm_ne_zero ha hb hL hD0
    have _ : NeZero n := ⟨by omega⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hw0 : gedmDiagResidual L = 0 :=
      (zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero
        ha hb hL hL0).mp hpos
    obtain ⟨x, hsum0, hx⟩ := (exists_gedm_iff_exists_euclidean (a := a) (b := b)).mp ⟨L, hL, rfl⟩
    have hL_inner : ∀ i j : Fin n, L i j = ⟪x i, x j⟫_ℝ := by
      have hexp : ∀ p q : Fin n,
          a ^ 2 * L p p + b ^ 2 * L q q - 2 * a * b * L p q =
            a ^ 2 * ⟪x p, x p⟫_ℝ + b ^ 2 * ⟪x q, x q⟫_ℝ - 2 * a * b * ⟪x p, x q⟫_ℝ := by
        intro p q
        have h1 := hx p q
        simp only [gedm_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real] at h1
        rw [real_inner_comm (x p) (x q)] at h1
        linarith
      have hLrow : ∀ p : Fin n, ∑ q : Fin n, L p q = 0 := fun p ↦ by
        simpa [Matrix.mulVec, dotProduct, onesVec_apply] using congrFun hL.mulVec_onesVec p
      have hxrow : ∀ p : Fin n, ∑ q : Fin n, ⟪x p, x q⟫_ℝ = 0 := fun p ↦ by
        rw [← inner_sum, hsum0, inner_zero_right]
      have hrow_sum : ∀ p : Fin n,
          (n : ℝ) * a ^ 2 * L p p + b ^ 2 * ∑ q : Fin n, L q q =
            (n : ℝ) * a ^ 2 * ⟪x p, x p⟫_ℝ + b ^ 2 * ∑ q : Fin n, ⟪x q, x q⟫_ℝ := by
        intro p
        have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
          (fun q _ ↦ hexp p q)
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
          hLrow p, hxrow p, mul_zero, sub_zero] at hs
        linarith
      have htr_eq : ∑ q : Fin n, L q q = ∑ q : Fin n, ⟪x q, x q⟫_ℝ := by
        have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
          (fun p _ ↦ hrow_sum p)
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum] at hs
        have hpos_coeff : 0 < (n : ℝ) * (a ^ 2 + b ^ 2) := by positivity
        nlinarith
      have hdiag_eq : ∀ p : Fin n, L p p = ⟪x p, x p⟫_ℝ := by
        intro p
        have hp := hrow_sum p
        rw [htr_eq] at hp
        have hna : 0 < (n : ℝ) * a ^ 2 := by positivity
        nlinarith
      intro i j
      have hij := hexp i j
      rw [hdiag_eq i, hdiag_eq j] at hij
      have hab2 : 0 < 2 * a * b := by positivity
      nlinarith
    let u : Fin n → ℝ := L.pinv *ᵥ L.diag
    let v : EuclideanSpace ℝ (Fin n) := (2 : ℝ)⁻¹ • ∑ j : Fin n, u j • x j
    let r : ℝ := L.trace / (n : ℝ) + ‖v‖ ^ 2
    have hdiag : L.diag = (L.trace / (n : ℝ)) • onesVec n + L *ᵥ u := by
      have h := centeringProj_def n
      have hPdiag : centeringProj n *ᵥ L.diag = L.diag - (L.trace / (n : ℝ)) • onesVec n := by
        rw [h, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, allOnesMatrix_mulVec,
          show onesVec n ⬝ᵥ L.diag = L.trace by rw [onesVec_dotProduct]; rfl, smul_smul,
          inv_mul_eq_div]
      rw [gedmDiagResidual_def, hPdiag] at hw0
      have hsub := sub_eq_zero.mp hw0
      ext i; have hi := congrFun hsub i
      simp only [Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one] at hi
      have hLu_i : (L *ᵥ u) i = ((L * L.pinv) *ᵥ L.diag) i := by rw [Matrix.mulVec_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, hLu_i]
      linarith
    refine ⟨hD0, a, b, n, x, v, r, ha, hb, by positivity, hsum0, fun i ↦ ?_, ?_⟩
    · rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← hL_inner i i]
      have hinner_v : 2 * ⟪x i, v⟫_ℝ = (L *ᵥ u) i := by
        simp only [v, inner_smul_right, inner_sum, Matrix.mulVec, dotProduct, hL_inner,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hdi := congrFun hdiag i
      simp only [Matrix.diag_apply, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul,
        mul_one] at hdi
      dsimp [r]; linarith
    · ext i j
      simp only [Matrix.of_apply, ← real_inner_self_eq_norm_sq]
      exact hx i j

/-- Universe-polymorphic inner-product-space characterization of `IsCircumGEDM`. -/
theorem isCircumGEDM_iff_exists_innerProductSpace.{u} {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    IsCircumGEDM D ↔ D ≠ 0 ∧ ∃ (a : ℝ) (b : ℝ) (V : Type u) (_ : NormedAddCommGroup V)
      (_ : InnerProductSpace ℝ V) (x : Fin n → V) (v : V) (r : ℝ),
      0 < a ∧ 0 < b ∧ 0 < r ∧ (∑ i, x i = 0) ∧
      (∀ i, ‖x i - v‖ ^ 2 = r) ∧
      D = Matrix.of fun i j ↦ @inner ℝ V _ (a • x i - b • x j) (a • x i - b • x j) := by
  constructor
  · rintro ⟨hD0, a, b, m, x, v, r, ha, hb, hr, hsum0, hxv, rfl⟩
    let emb : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (ULift.{u} (Fin m)) := fun z ↦
      WithLp.toLp 2 (fun k : ULift.{u} (Fin m) ↦ z.ofLp k.down)
    have hsum_emb : ∑ i : Fin n, emb (x i) = 0 := by
      ext k; simpa [emb] using congrFun (congrArg WithLp.ofLp hsum0) k.down
    have hemb_sub : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin m), ‖emb z₁ - emb z₂‖ ^ 2 = ‖z₁ - z₂‖ ^ 2 :=
      fun z₁ z₂ ↦ by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        exact Equiv.ulift.sum_comp fun k ↦ ‖(z₁ - z₂).ofLp k‖ ^ 2
    refine ⟨hD0, a, b, EuclideanSpace ℝ (ULift.{u} (Fin m)), inferInstance, inferInstance,
      fun i ↦ emb (x i), emb v, r, ha, hb, hr, hsum_emb,
      fun i ↦ (hemb_sub (x i) v).trans (hxv i), ?_⟩
    ext i j
    simp only [Matrix.of_apply, real_inner_self_eq_norm_sq]
    have hlin : a • emb (x i) - b • emb (x j) = emb (a • x i - b • x j) := by
      ext k; simp [emb]
    rw [hlin, ← sub_zero (emb (a • x i - b • x j)), ← show emb 0 = 0 by ext k; simp [emb],
      hemb_sub, sub_zero]
  · rintro ⟨hD0, a, b, V, hN, hI, x, v, r, ha, hb, hr, hsum0, hxv, rfl⟩
    let _ := hN; let _ := hI
    let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ
    have hL : IsGenLaplacian L := gramMatrix_isGenLaplacian x hsum0
    have hD_eq : (Matrix.of fun i j ↦ ⟪a • x i - b • x j, a • x i - b • x j⟫_ℝ) = gedm a b L := by
      ext i j
      simp only [Matrix.of_apply, gedm_apply, L, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm (x j) (x i)]
      ring
    have hL0 : L ≠ 0 := fun h0 ↦ hD0 (hD_eq.trans ((gedm_eq_zero_iff ha hb hL).mpr h0))
    have hD_isGEDM : IsGEDM (Matrix.of fun i j ↦ ⟪a • x i - b • x j, a • x i - b • x j⟫_ℝ) :=
      (isGEDM_def _).mpr ⟨a, ha, b, hb, L, hL, hD_eq⟩
    rw [hD_isGEDM.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos, hD_eq]
    exact (zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero
      ha hb hL hL0).mpr (gedmDiagResidual_eq_zero_of_spherical x v r hxv hsum0)

/-- **Tarazaga–Hayden–Wells characterization (scalar equation form)**: for any Euclidean distance
matrix `E`, `E` is a circum-EDM if and only if `E ≠ 0` and there exist `s : Fin n → ℝ` and
`β : ℝ` such that `E *ᵥ s = β • 1` and `s ⬝ᵥ 1 = 1`. -/
theorem isCircumEDM_iff_exists_eq_mulVec {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : IsEDM E) :
    IsCircumEDM E ↔
      E ≠ 0 ∧ ∃ (s : Fin n → ℝ) (β : ℝ), E *ᵥ s = β • onesVec n ∧ s ⬝ᵥ onesVec n = 1 := by
  constructor
  · intro hC
    have hC_gedm : IsCircumGEDM E := (isCircumEDM_iff_isEDM_and_isCircumGEDM E).mp hC |>.2
    have hpos := hE.isGEDM.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos.mp hC_gedm
    set α := onesVec n ⬝ᵥ (E.pinv *ᵥ onesVec n)
    refine ⟨hC.ne_zero, α⁻¹ • (E.pinv *ᵥ onesVec n), α⁻¹, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hE.isGEDM.mul_pinv_mulVec_onesVec hC.ne_zero]
    · rw [smul_dotProduct, dotProduct_comm, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  · rintro ⟨hE0, s, β, hEs, hs1⟩
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hEs
      have hmem : s ∈ onesOrthogonal n :=
        hE.isGEDM.ker_mulVecLin_le_onesOrthogonal hE0 (LinearMap.mem_ker.mpr hEs)
      have hdot0 : s ⬝ᵥ onesVec n = 0 := by
        rw [dotProduct_comm, mem_onesOrthogonal_iff.mp hmem]
      linarith
    have hE_pinv_symm : E.pinv.IsSymm :=
      E.pinv.isHermitian_iff_isSymm.mp (E.isHermitian_iff_isSymm.mpr hE.isSymm).pinv
    have hcomm : E.pinv * E = E * E.pinv := by
      have h1 := ((E * E.pinv).isHermitian_iff_isSymm.mp (Matrix.isHermitian_mul_pinv E)).eq
      rwa [Matrix.transpose_mul, hE.isSymm.eq, hE_pinv_symm.eq] at h1
    have hdot_eq : onesVec n ⬝ᵥ (E.pinv *ᵥ onesVec n) = β⁻¹ := by
      have hEf : E *ᵥ (β⁻¹ • s) = onesVec n := by
        rw [Matrix.mulVec_smul, hEs, smul_smul, inv_mul_cancel₀ hβ0, one_smul]
      calc onesVec n ⬝ᵥ (E.pinv *ᵥ onesVec n)
          = onesVec n ⬝ᵥ (E.pinv *ᵥ (E *ᵥ (β⁻¹ • s))) := by rw [hEf]
        _ = onesVec n ⬝ᵥ ((E.pinv * E) *ᵥ (β⁻¹ • s)) := by rw [Matrix.mulVec_mulVec]
        _ = onesVec n ⬝ᵥ ((E * E.pinv) *ᵥ (β⁻¹ • s)) := by rw [hcomm]
        _ = (onesVec n ᵥ* (E * E.pinv)) ⬝ᵥ (β⁻¹ • s) := by rw [Matrix.dotProduct_mulVec]
        _ = onesVec n ⬝ᵥ (β⁻¹ • s) := by rw [hE.isGEDM.vecMul_onesVec_mul_pinv hE0]
        _ = β⁻¹ * (s ⬝ᵥ onesVec n) := by
            rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (onesVec n) s]
        _ = β⁻¹ := by rw [hs1, mul_one]
    have hnonneg : 0 ≤ onesVec n ⬝ᵥ (E.pinv *ᵥ onesVec n) :=
      hE.isGEDM.onesVec_dotProduct_pinv_onesVec_nonneg
    have hpos : 0 < onesVec n ⬝ᵥ (E.pinv *ᵥ onesVec n) :=
      lt_of_le_of_ne hnonneg (ne_comm.mp (by rw [hdot_eq]; exact inv_ne_zero hβ0))
    exact (hE.isGEDM.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos.mpr
      hpos).isCircumEDM_iff_diag_eq_zero.mpr hE.diag_eq_zero

/-- **Tarazaga–Hayden–Wells characterization (pseudoinverse form)**: for any Euclidean distance
matrix `E`, `E` is a circum-EDM if and only if `1ᵀ E† 1 > 0`. -/
theorem isCircumEDM_iff_onesVec_dotProduct_pinv_pos {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsEDM E) :
    IsCircumEDM E ↔ 0 < onesVec n ⬝ᵥ (E.pinv *ᵥ onesVec n) := by
  constructor
  · intro hC
    exact hE.isGEDM.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos.mp
      ((isCircumEDM_iff_isEDM_and_isCircumGEDM E).mp hC).2
  · intro hpos
    exact (hE.isGEDM.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos.mpr
      hpos).isCircumEDM_iff_diag_eq_zero.mpr hE.diag_eq_zero

private lemma rank_mul_pinv_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A * A.pinv).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left A A.pinv) ?_
  calc A.rank = ((A * A.pinv) * A).rank := by rw [Matrix.mul_pinv_mul_self]
    _ ≤ (A * A.pinv).rank := Matrix.rank_mul_le_left (A * A.pinv) A

private lemma rank_eq_trace_of_mul_self {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P * P = P) :
    (P.rank : ℝ) = P.trace := by
  have hproj : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin :=
    ⟨LinearMap.mem_range_self P.mulVecLin,
      by rintro _ ⟨y, rfl⟩; change P *ᵥ (P *ᵥ y) = P *ᵥ y; rw [Matrix.mulVec_mulVec, hP]⟩
  have htr := hproj.trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n))] at htr
  have hmat :
      ((LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))) P.mulVecLin).trace =
        P.trace := by
    simp [Matrix.trace, Matrix.mulVec_single]
  exact htr.symm.trans hmat

private lemma rank_gedm_eq_rank_add_one_of_eq_zero {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) (hL0 : L ≠ 0)
    (hw0 : gedmDiagResidual L = 0) :
    (gedm a b L).rank = L.rank + 1 := by
  have hD0 : gedm a b L ≠ 0 := (gedm_eq_zero_iff ha hb hL).not.mpr hL0
  have hn2 : 2 ≤ n := (two_le_and_trace_pos_of_gedm_ne_zero ha hb hL hD0).1
  have _ : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  set D := gedm a b L
  have hD_idem : (D * D.pinv) * (D * D.pinv) = D * D.pinv := by
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have hL_idem : (L * L.pinv) * (L * L.pinv) = L * L.pinv := by
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have hDrank : (D.rank : ℝ) = (D * D.pinv).trace := by
    rw [← rank_mul_pinv_self D, rank_eq_trace_of_mul_self hD_idem]
  have hLrank : (L.rank : ℝ) = (L * L.pinv).trace := by
    rw [← rank_mul_pinv_self L, rank_eq_trace_of_mul_self hL_idem]
  have hJtr : ((n : ℝ)⁻¹ • allOnesMatrix n).trace = 1 := by
    have htrJ : (allOnesMatrix n).trace = (n : ℝ) := by
      simp [Matrix.trace, allOnesMatrix_apply]
    rw [Matrix.trace_smul, htrJ, smul_eq_mul, inv_mul_cancel₀ hn0]
  have hmul := mul_pinv_gedm_of_gedmDiagResidual_eq_zero ha hb hL hL0 hw0
  have htr : (D * D.pinv).trace = 1 + (L * L.pinv).trace := by
    rw [show D = gedm a b L from rfl, hmul, Matrix.trace_add, hJtr]
  exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)

/-- **Corollary 2.18 (circum-GEDM case)**: if `D = gedm a b L` (`a, b > 0`, `L` a generalized
Laplacian) is a circum-GEDM, then `rank(D) = rank(L) + 1`. -/
theorem IsCircumGEDM.rank_eq_rank_add_one {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hC : IsCircumGEDM (gedm a b L)) :
    (gedm a b L).rank = L.rank + 1 := by
  have hL0 : L ≠ 0 := fun h0 ↦ hC.ne_zero ((gedm_eq_zero_iff ha hb hL).mpr h0)
  have hpos := hC.isGEDM.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos.mp hC
  have hw0 := (zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero
    ha hb hL hL0).mp hpos
  exact rank_gedm_eq_rank_add_one_of_eq_zero ha hb hL hL0 hw0

/-- **Corollary 2.18 (`\label{nulld}`)**: for `a, b > 0` and a nonzero generalized Laplacian `L`,
`rank(gedm a b L) = rank(L) + 1` if `gedm a b L` is a circum-GEDM, and `rank(L) + 2` otherwise. -/
theorem rank_gedm_eq_rank_add_one_or_add_two {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) (hL0 : L ≠ 0) :
    (IsCircumGEDM (gedm a b L) → (gedm a b L).rank = L.rank + 1) ∧
      (¬ IsCircumGEDM (gedm a b L) → (gedm a b L).rank = L.rank + 2) := by
  refine ⟨fun hC ↦ hC.rank_eq_rank_add_one ha hb hL, fun hnC ↦ ?_⟩
  have hD0 : gedm a b L ≠ 0 := (gedm_eq_zero_iff ha hb hL).not.mpr hL0
  have hn2 : 2 ≤ n := (two_le_and_trace_pos_of_gedm_ne_zero ha hb hL hD0).1
  have _ : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hD_gedm : IsGEDM (gedm a b L) := (isGEDM_def _).mpr ⟨a, ha, b, hb, L, hL, rfl⟩
  have hw0 : gedmDiagResidual L ≠ 0 := fun h0 ↦
    hnC (hD_gedm.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos.mpr
      ((zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero
        ha hb hL hL0).mpr h0))
  set D := gedm a b L
  set w₀ := gedmDiagResidual L
  have hβ_pos : 0 < w₀ ⬝ᵥ w₀ := by
    have hnonneg : 0 ≤ w₀ ⬝ᵥ w₀ := dotProduct_self_star_nonneg w₀
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · exfalso; apply hw0; ext i
      have hi : w₀ i * w₀ i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (w₀ j)).mp h0.symm i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    · exact hpos
  have hD_idem : (D * D.pinv) * (D * D.pinv) = D * D.pinv := by
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have hL_idem : (L * L.pinv) * (L * L.pinv) = L * L.pinv := by
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have hDrank : (D.rank : ℝ) = (D * D.pinv).trace := by
    rw [← rank_mul_pinv_self D, rank_eq_trace_of_mul_self hD_idem]
  have hLrank : (L.rank : ℝ) = (L * L.pinv).trace := by
    rw [← rank_mul_pinv_self L, rank_eq_trace_of_mul_self hL_idem]
  have hJtr : ((n : ℝ)⁻¹ • allOnesMatrix n).trace = 1 := by
    have htrJ : (allOnesMatrix n).trace = (n : ℝ) := by
      simp [Matrix.trace, allOnesMatrix_apply]
    rw [Matrix.trace_smul, htrJ, smul_eq_mul, inv_mul_cancel₀ hn0]
  have hWtr : ((w₀ ⬝ᵥ w₀)⁻¹ • Matrix.vecMulVec w₀ w₀).trace = 1 := by
    rw [Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul, inv_mul_cancel₀ hβ_pos.ne']
  have hmul := mul_pinv_gedm_of_gedmDiagResidual_ne_zero ha hb hL hL0 hw0
  dsimp only at hmul
  have htr : (D * D.pinv).trace = 1 + (L * L.pinv).trace + 1 := by
    rw [show D = gedm a b L from rfl, hmul, Matrix.trace_add, Matrix.trace_add, hJtr, hWtr]
  exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)

/-- **Theorem 2.19 (`\label{mpinverse}`)**: if `D = gedm a b L` (`a, b > 0`, `L` a generalized
Laplacian) is a circum-GEDM, then
`D† = -(2ab)⁻¹ L† + (1ᵀ D† 1)⁻¹ (D† 1) (1ᵀ D†)`. -/
theorem IsCircumGEDM.pinv_eq_neg_inv_smul_pinv_add {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hC : IsCircumGEDM (gedm a b L)) :
    let D := gedm a b L
    D.pinv = -((2 * a * b)⁻¹) • L.pinv +
      (onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n))⁻¹ •
        Matrix.vecMulVec (D.pinv *ᵥ onesVec n) (onesVec n ᵥ* D.pinv) := by
  intro D
  have hL0 : L ≠ 0 := fun h0 ↦ hC.ne_zero ((gedm_eq_zero_iff ha hb hL).mpr h0)
  obtain ⟨hn2, _, htr⟩ := two_le_and_trace_pos_of_gedm_ne_zero ha hb hL hC.ne_zero
  have _ : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpos := hC.isGEDM.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos.mp hC
  have hw0 := (zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero
    ha hb hL hL0).mp hpos
  have hp := pinv_gedm_eq_of_gedmDiagResidual_eq_zero ha hb hL hL0 hw0
  set u := L.pinv *ᵥ L.diag
  set α := ((a ^ 2 + b ^ 2) * L.trace / (n : ℝ) + (a * b / 2) * (L.diag ⬝ᵥ u))⁻¹
  set xL := ((n : ℝ)⁻¹ • onesVec n) + (a / (2 * b)) • u
  set xR := ((n : ℝ)⁻¹ • onesVec n) + (b / (2 * a)) • u
  have hα0 : α ≠ 0 := by
    have h1 : 0 < α := inv_pos.mpr
      (add_pos_of_pos_of_nonneg (div_pos (mul_pos (by positivity) htr) (by positivity))
        (mul_nonneg (by positivity) (dotProduct_pinv_mulVec_nonneg hL L.diag)))
    exact h1.ne'
  have h1u : onesVec n ⬝ᵥ u = 0 := by
    rw [Matrix.dotProduct_mulVec, hL.vecMul_onesVec_pinv, zero_dotProduct]
  have hxR1 : xR ⬝ᵥ onesVec n = 1 := by
    have hu1 : u ⬝ᵥ onesVec n = 0 := by rw [dotProduct_comm, h1u]
    rw [show xR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, add_dotProduct,
      smul_dotProduct, smul_dotProduct, onesVec_dotProduct_onesVec, hu1, smul_zero, add_zero,
      smul_eq_mul, inv_mul_cancel₀ hn0]
  have hxL1 : onesVec n ⬝ᵥ xL = 1 := by
    rw [show xL = (n : ℝ)⁻¹ • onesVec n + (a / (2 * b)) • u from rfl, dotProduct_add,
      dotProduct_smul, dotProduct_smul, onesVec_dotProduct_onesVec, h1u, smul_zero, add_zero,
      smul_eq_mul, inv_mul_cancel₀ hn0]
  have hDpinv1 : D.pinv *ᵥ onesVec n = α • xL := by
    rw [show D = gedm a b L from rfl, hp, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, hL.pinv_mulVec_onesVec, smul_zero, zero_add, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, hxR1, one_smul]
  have hvecMul_vmv : ∀ v x y : Fin n → ℝ, v ᵥ* Matrix.vecMulVec x y = (v ⬝ᵥ x) • y := by
    intro v x y; ext j
    simp [Matrix.vecMul, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul, mul_assoc]
  have hvecMul_smul : ∀ (c : ℝ) (v : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      v ᵥ* (c • A) = c • (v ᵥ* A) := fun c v A ↦ by
    ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm]
  have h1Dpinv : onesVec n ᵥ* D.pinv = α • xR := by
    rw [show D = gedm a b L from rfl, hp, Matrix.vecMul_add, hvecMul_smul,
      hvecMul_smul, hL.vecMul_onesVec_pinv, smul_zero, zero_add, hvecMul_vmv, hxL1,
      one_smul]
  have h1D1 : onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n) = α := by
    rw [hDpinv1, dotProduct_smul, hxL1, smul_eq_mul, mul_one]
  rw [h1D1, hDpinv1, h1Dpinv, show D = gedm a b L from rfl, hp, vecMulVec_smul_left',
    vecMulVec_smul_right', smul_smul, smul_smul, inv_mul_cancel₀ hα0, one_mul]

/-! ### 4. Concrete circum-GEDM, singular circum-GEDM, and non-circum-GEDM witnesses -/

/-- `3 × 3` generalized Laplacian `[[3, -1, -2], [-1, 3, -2], [-2, -2, 4]]` from Example 1.4. -/
def exampleCircumLaplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![3, -1, -2], ![-1, 3, -2], ![-2, -2, 4]]

/-- Non-symmetric nonsingular `3 × 3` circum-GEDM `gedm 1 3 exampleCircumLaplacian`. -/
def exampleCircumGEDM : Matrix (Fin 3) (Fin 3) ℝ :=
  gedm 1 3 exampleCircumLaplacian

private lemma isGenLaplacian_exampleCircumLaplacian :
    IsGenLaplacian exampleCircumLaplacian := by
  have hsymm : exampleCircumLaplacian.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [exampleCircumLaplacian]
  refine (isGenLaplacian_def _).mpr ⟨hsymm, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hsymm, fun x ↦ ?_⟩, ?_⟩
  · have hq : star x ⬝ᵥ (exampleCircumLaplacian *ᵥ x) =
        (x 0 - x 1) ^ 2 + 2 * (x 0 - x 2) ^ 2 + 2 * (x 1 - x 2) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        exampleCircumLaplacian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [hq]; positivity
  · ext i
    fin_cases i <;>
      norm_num [exampleCircumLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `exampleCircumGEDM` is a non-symmetric nonsingular circum-GEDM. -/
theorem exampleCircumGEDM_isCircumGEDM : IsCircumGEDM exampleCircumGEDM := by
  have hL := isGenLaplacian_exampleCircumLaplacian
  have hL0 : exampleCircumLaplacian ≠ 0 := by
    intro h0; have h00 : exampleCircumLaplacian 0 0 = 0 := congrFun₂ h0 0 0
    norm_num [exampleCircumLaplacian] at h00
  have hw0 : gedmDiagResidual exampleCircumLaplacian = 0 := by
    let u : Fin 3 → ℝ := ![0, 0, (1 : ℝ) / 6]
    have hLu : exampleCircumLaplacian *ᵥ u = centeringProj 3 *ᵥ exampleCircumLaplacian.diag := by
      ext i
      fin_cases i <;>
        norm_num [exampleCircumLaplacian, centeringProj_def, allOnesMatrix_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three, u]
    have hpinvP : exampleCircumLaplacian.pinv * centeringProj 3 = exampleCircumLaplacian.pinv := by
      rw [centeringProj_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
        allOnesMatrix_eq_vecMulVec_onesVec, Matrix.mul_vecMulVec, hL.pinv_mulVec_onesVec,
        Matrix.zero_vecMulVec, smul_zero, sub_zero]
    have h1 : (exampleCircumLaplacian * exampleCircumLaplacian.pinv) *ᵥ
        exampleCircumLaplacian.diag = exampleCircumLaplacian *ᵥ u := by
      calc (exampleCircumLaplacian * exampleCircumLaplacian.pinv) *ᵥ exampleCircumLaplacian.diag
          = (exampleCircumLaplacian * (exampleCircumLaplacian.pinv * centeringProj 3)) *ᵥ
              exampleCircumLaplacian.diag := by rw [hpinvP]
        _ = (exampleCircumLaplacian * exampleCircumLaplacian.pinv) *ᵥ
              (centeringProj 3 *ᵥ exampleCircumLaplacian.diag) := by
            rw [← Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = (exampleCircumLaplacian * exampleCircumLaplacian.pinv) *ᵥ
              (exampleCircumLaplacian *ᵥ u) := by rw [hLu]
        _ = (exampleCircumLaplacian * exampleCircumLaplacian.pinv * exampleCircumLaplacian) *ᵥ
              u := Matrix.mulVec_mulVec u _ _
        _ = exampleCircumLaplacian *ᵥ u := by rw [Matrix.mul_pinv_mul_self]
    rw [gedmDiagResidual_def, ← hLu, h1, sub_self]
  have hgedm : IsGEDM exampleCircumGEDM :=
    (isGEDM_def _).mpr ⟨1, zero_lt_one, 3, by norm_num, exampleCircumLaplacian, hL, rfl⟩
  rw [exampleCircumGEDM]
  exact hgedm.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos.mpr
    (by
      rw [exampleCircumGEDM]
      exact (zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero
        zero_lt_one (by norm_num) hL hL0).mpr hw0)

/-- `3 × 3` complete-graph Laplacian `3I - J` with constant diagonal `(2, 2, 2)`. -/
def circumK3Laplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, -1, -1], ![-1, 2, -1], ![-1, -1, 2]]

/-- Symmetric non-EDM circum-GEDM `gedm 1 2 circumK3Laplacian` on `Fin 3`. -/
def circumK3GEDM : Matrix (Fin 3) (Fin 3) ℝ :=
  gedm 1 2 circumK3Laplacian

/-- `circumK3GEDM = gedm 1 2 circumK3Laplacian` is a symmetric non-EDM circum-GEDM. -/
theorem circumK3GEDM_isCircumGEDM : IsCircumGEDM circumK3GEDM := by
  have hsymmL : circumK3Laplacian.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [circumK3Laplacian]
  have hLap : IsGenLaplacian circumK3Laplacian := by
    refine (isGenLaplacian_def _).mpr ⟨hsymmL, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hsymmL, fun x ↦ ?_⟩, ?_⟩
    · have hq : star x ⬝ᵥ (circumK3Laplacian *ᵥ x) =
          (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, circumK3Laplacian,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hq]; positivity
    · ext i; fin_cases i <;> norm_num [circumK3Laplacian, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hL0 : circumK3Laplacian ≠ 0 := by
    intro h0; have h00 : circumK3Laplacian 0 0 = 0 := congrFun₂ h0 0 0
    norm_num [circumK3Laplacian] at h00
  have hw0 : gedmDiagResidual circumK3Laplacian = 0 := by
    have hdiag : circumK3Laplacian.diag = (2 : ℝ) • onesVec 3 := by
      ext i; fin_cases i <;> norm_num [circumK3Laplacian, onesVec_apply]
    rw [gedmDiagResidual_def, hdiag, Matrix.mulVec_smul, centeringProj_mulVec_onesVec,
      Matrix.mulVec_smul, hLap.mul_pinv_mulVec_onesVec, smul_zero, sub_self]
  have hL : IsGEDM circumK3GEDM :=
    (isGEDM_def _).mpr ⟨1, zero_lt_one, 2, by norm_num, circumK3Laplacian, hLap, rfl⟩
  rw [circumK3GEDM]
  exact hL.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos.mpr
    (by
      rw [circumK3GEDM]
      exact (zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero
        zero_lt_one (by norm_num) hLap hL0).mpr hw0)

/-- `4 × 4` block-diagonal Laplacian of `K₂ ⊔ K₂` with constant diagonal `(1, 1, 1, 1)` and
rank `2`. -/
def exampleSingularCircumLaplacian : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, -1, 0, 0], ![-1, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, -1, 1]]

/-- `4 × 4` singular non-symmetric circum-GEDM `gedm 1 2 exampleSingularCircumLaplacian` of
rank `3`. -/
def exampleSingularCircumGEDM : Matrix (Fin 4) (Fin 4) ℝ :=
  gedm 1 2 exampleSingularCircumLaplacian

private lemma isGenLaplacian_exampleSingularCircumLaplacian :
    IsGenLaplacian exampleSingularCircumLaplacian := by
  have hsymm : exampleSingularCircumLaplacian.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [exampleSingularCircumLaplacian]
  refine (isGenLaplacian_def _).mpr ⟨hsymm, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hsymm, fun x ↦ ?_⟩, ?_⟩
  · have hq : star x ⬝ᵥ (exampleSingularCircumLaplacian *ᵥ x) =
        (x 0 - x 1) ^ 2 + (x 2 - x 3) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
        exampleSingularCircumLaplacian, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hq]; positivity
  · ext i
    fin_cases i <;>
      norm_num [exampleSingularCircumLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `exampleSingularCircumLaplacian` has rank `2`. -/
theorem rank_exampleSingularCircumLaplacian_eq_two :
    exampleSingularCircumLaplacian.rank = 2 := by
  let v₁ : Fin 4 → ℝ := ![1, 1, 0, 0]
  let v₂ : Fin 4 → ℝ := ![0, 0, 1, 1]
  have hker : LinearMap.ker exampleSingularCircumLaplacian.mulVecLin =
      Submodule.span ℝ ({v₁, v₂} : Set (Fin 4 → ℝ)) := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      isGenLaplacian_exampleSingularCircumLaplacian.mulVec_eq_zero_iff_dotProduct_mulVec_eq_zero,
      Submodule.mem_span_pair]
    have hq : x ⬝ᵥ (exampleSingularCircumLaplacian *ᵥ x) =
        (x 0 - x 1) ^ 2 + (x 2 - x 3) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, exampleSingularCircumLaplacian,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hq]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have hs1 := sq_nonneg (x 0 - x 1)
      have hs2 := sq_nonneg (x 2 - x 3)
      have h01 : x 0 = x 1 := by nlinarith
      have h23 : x 2 = x 3 := by nlinarith
      refine ⟨x 0, x 2, ?_⟩
      ext i; fin_cases i <;> simp [v₁, v₂, h01, h23]
    · rintro ⟨a, b, rfl⟩
      simp [v₁, v₂]
  have hlin : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h2 := congrFun hg 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v₁, v₂] at h0 h2
    have h0' : g 0 * 1 + g 1 * 0 = 0 := h0
    have h2' : g 0 * 0 + g 1 * 1 = 0 := h2
    intro i; fin_cases i <;> dsimp <;> linarith
  have hpair : ({v₁, v₂} : Set (Fin 4 → ℝ)) = Set.range ![v₁, v₂] := by
    ext z; simp; tauto
  have hnul : exampleSingularCircumLaplacian.nullity = 2 := by
    rw [Matrix.nullity_def, hker, hpair, finrank_span_eq_card hlin, Fintype.card_fin]
  have hrn := exampleSingularCircumLaplacian.rank_add_nullity
  rw [Fintype.card_fin, hnul] at hrn
  omega

/-- `exampleSingularCircumGEDM` is a singular circum-GEDM (`rank = 3 < 4`). -/
theorem exampleSingularCircumGEDM_isCircumGEDM :
    IsCircumGEDM exampleSingularCircumGEDM := by
  have hLap := isGenLaplacian_exampleSingularCircumLaplacian
  have hL0 : exampleSingularCircumLaplacian ≠ 0 := by
    intro h0; have h00 : exampleSingularCircumLaplacian 0 0 = 0 := congrFun₂ h0 0 0
    norm_num [exampleSingularCircumLaplacian] at h00
  have hw0 : gedmDiagResidual exampleSingularCircumLaplacian = 0 := by
    have hdiag : exampleSingularCircumLaplacian.diag = onesVec 4 := by
      ext i; fin_cases i <;> norm_num [exampleSingularCircumLaplacian, onesVec_apply]
    rw [gedmDiagResidual_def, hdiag, centeringProj_mulVec_onesVec,
      hLap.mul_pinv_mulVec_onesVec, sub_self]
  have hgedm : IsGEDM exampleSingularCircumGEDM :=
    (isGEDM_def _).mpr ⟨1, zero_lt_one, 2, by norm_num, exampleSingularCircumLaplacian, hLap, rfl⟩
  rw [exampleSingularCircumGEDM]
  exact hgedm.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos.mpr
    (by
      rw [exampleSingularCircumGEDM]
      exact (zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero
        zero_lt_one (by norm_num) hLap hL0).mpr hw0)

/-- `exampleSingularCircumGEDM` has rank `3 = rank(L) + 1`. -/
theorem rank_exampleSingularCircumGEDM_eq_three :
    exampleSingularCircumGEDM.rank = 3 := by
  rw [exampleSingularCircumGEDM,
    exampleSingularCircumGEDM_isCircumGEDM.rank_eq_rank_add_one zero_lt_one (by norm_num)
      isGenLaplacian_exampleSingularCircumLaplacian,
    rank_exampleSingularCircumLaplacian_eq_two]

/-- `3 × 3` Laplacian `[[1, -1, 0], [-1, 1, 0], [0, 0, 0]]` of `K₂ ⊔ K₁`, having rank `1` and
non-constant diagonal `(1, 1, 0)`. -/
def exampleNonCircumLaplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -1, 0], ![-1, 1, 0], ![0, 0, 0]]

/-- `3 × 3` generalized Euclidean distance matrix `gedm 1 2 exampleNonCircumLaplacian`, which is
not a circum-GEDM and has rank `3 = rank(L) + 2`. -/
def exampleNonCircumGEDM : Matrix (Fin 3) (Fin 3) ℝ :=
  gedm 1 2 exampleNonCircumLaplacian

private lemma isGenLaplacian_exampleNonCircumLaplacian :
    IsGenLaplacian exampleNonCircumLaplacian := by
  have hsymm : exampleNonCircumLaplacian.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [exampleNonCircumLaplacian]
  refine (isGenLaplacian_def _).mpr ⟨hsymm, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hsymm, fun x ↦ ?_⟩, ?_⟩
  · have hq : star x ⬝ᵥ (exampleNonCircumLaplacian *ᵥ x) = (x 0 - x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        exampleNonCircumLaplacian, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hq]; positivity
  · ext i
    fin_cases i <;>
      norm_num [exampleNonCircumLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `exampleNonCircumLaplacian` has rank `1`. -/
theorem rank_exampleNonCircumLaplacian_eq_one :
    exampleNonCircumLaplacian.rank = 1 := by
  let v₁ : Fin 3 → ℝ := ![1, 1, 0]
  let v₂ : Fin 3 → ℝ := ![0, 0, 1]
  have hker : LinearMap.ker exampleNonCircumLaplacian.mulVecLin =
      Submodule.span ℝ ({v₁, v₂} : Set (Fin 3 → ℝ)) := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      isGenLaplacian_exampleNonCircumLaplacian.mulVec_eq_zero_iff_dotProduct_mulVec_eq_zero,
      Submodule.mem_span_pair]
    have hq : x ⬝ᵥ (exampleNonCircumLaplacian *ᵥ x) = (x 0 - x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, exampleNonCircumLaplacian,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hq]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h01 : x 0 = x 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
      refine ⟨x 0, x 2, ?_⟩
      ext i; fin_cases i <;> simp [v₁, v₂, h01]
    · rintro ⟨a, b, rfl⟩
      simp [v₁, v₂]
  have hlin : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h2 := congrFun hg 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v₁, v₂] at h0 h2
    have h0' : g 0 * 1 + g 1 * 0 = 0 := h0
    have h2' : g 0 * 0 + g 1 * 1 = 0 := h2
    intro i; fin_cases i <;> dsimp <;> linarith
  have hpair : ({v₁, v₂} : Set (Fin 3 → ℝ)) = Set.range ![v₁, v₂] := by
    ext z; simp; tauto
  have hnul : exampleNonCircumLaplacian.nullity = 2 := by
    rw [Matrix.nullity_def, hker, hpair, finrank_span_eq_card hlin, Fintype.card_fin]
  have hrn := exampleNonCircumLaplacian.rank_add_nullity
  rw [Fintype.card_fin, hnul] at hrn
  omega

/-- `exampleNonCircumGEDM` is a generalized Euclidean distance matrix. -/
theorem exampleNonCircumGEDM_isGEDM : IsGEDM exampleNonCircumGEDM :=
  (isGEDM_def _).mpr ⟨1, zero_lt_one, 2, by norm_num, exampleNonCircumLaplacian,
    isGenLaplacian_exampleNonCircumLaplacian, rfl⟩

/-- `exampleNonCircumGEDM` is not a circum-GEDM. -/
theorem exampleNonCircumGEDM_not_isCircumGEDM : ¬ IsCircumGEDM exampleNonCircumGEDM := by
  intro hC
  have hLap := isGenLaplacian_exampleNonCircumLaplacian
  have hL0 : exampleNonCircumLaplacian ≠ 0 := by
    intro h0; have h00 : exampleNonCircumLaplacian 0 0 = 0 := congrFun₂ h0 0 0
    norm_num [exampleNonCircumLaplacian] at h00
  have hpos := exampleNonCircumGEDM_isGEDM.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos.mp hC
  have hw0 := (zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero
    zero_lt_one (by norm_num) hLap hL0).mp hpos
  have h2 := congrFun hw0 2
  have hrow2 : (exampleNonCircumLaplacian * exampleNonCircumLaplacian.pinv) 2 = 0 := by
    ext j
    rw [Matrix.mul_apply]
    simp [exampleNonCircumLaplacian, Fin.sum_univ_three]
  have hP2 : (centeringProj 3 *ᵥ exampleNonCircumLaplacian.diag) 2 = -(2 : ℝ) / 3 := by
    norm_num [centeringProj_def, allOnesMatrix_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, exampleNonCircumLaplacian]
  have hLLpinv2 : ((exampleNonCircumLaplacian * exampleNonCircumLaplacian.pinv) *ᵥ
      exampleNonCircumLaplacian.diag) 2 = 0 := by
    simp [Matrix.mulVec, dotProduct, hrow2]
  rw [gedmDiagResidual_def, Pi.sub_apply, hP2, hLLpinv2] at h2
  norm_num at h2

/-- `exampleNonCircumGEDM` has rank `3 = rank(L) + 2`. -/
theorem rank_exampleNonCircumGEDM_eq_three :
    exampleNonCircumGEDM.rank = 3 := by
  have hLap := isGenLaplacian_exampleNonCircumLaplacian
  have hL0 : exampleNonCircumLaplacian ≠ 0 := by
    intro h0; have h00 : exampleNonCircumLaplacian 0 0 = 0 := congrFun₂ h0 0 0
    norm_num [exampleNonCircumLaplacian] at h00
  rw [exampleNonCircumGEDM,
    (rank_gedm_eq_rank_add_one_or_add_two zero_lt_one (by norm_num) hLap hL0).2
      exampleNonCircumGEDM_not_isCircumGEDM,
    rank_exampleNonCircumLaplacian_eq_one]

end Section25

end Papers.arxiv_2103_03603
