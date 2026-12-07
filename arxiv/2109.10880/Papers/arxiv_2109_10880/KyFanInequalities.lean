module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10880.AntisymProduct
public import Papers.arxiv_2109_10880.UnitarilyInvariantNorm

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Papers.arxiv_2109_10880.TProdVariational
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Ky Fan `k`-Norm Inequalities for T-Product Tensors

Deterministic §4.1 Ky Fan `k`-norm and T-singular value majorization bounds (`arXiv:2109.10880v2`):
1. `\label{lma:singular values major relation}`: `tSingVec_add_isWeaklyMajorizedBy`,
   `tSingVec_add_weaklySubmajorizedBy`, `tSingVec_sum_isWeaklyMajorizedBy`, `tSingMax_add_le`,
   `stiefel_trace_max_sum_blockSing`, `sum_blockSing_add_le`, `sum_tBlockEigVec_add_le_of_isTPSD`.
2. `\label{lma:Ky Fan Inequalities for the prod of tensosrs}`:
   `tSingVec_foldl_tProd_isLogMajorizedBy`, `tKyFanNorm_rpow_tAbs_prod_le`,
   `tKyFanNorm_rpow_tAbs_prod_le_sum`.
3. `\label{lma:Ky Fan Inequalities for the sum of tensosrs}`: `tKyFanNorm_rpow_tAbs_sum_le`.
4. Polynomial-of-TPSD Ky Fan bound (repairing `a_l^{ls} -> a_l^s` and `k -> min k (p * m)`):
   `tKyFanNorm_tIdentity`, `tCfc_poly_rpow_eq_tRpow`, `tKyFanNorm_poly_tpsd_le`,
   `tKyFanNorm_tCfc_poly_tpsd_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Complex Finset Function Matrix
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

private lemma filter_lt_eq_map {r : ℕ} (k : ℕ) :
    (Finset.univ.filter fun j : Fin r ↦ j.val < k) =
      Finset.univ.map (Fin.castLEEmb (min_le_right k r)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Fin.castLEEmb_apply]
  exact ⟨fun hj ↦ ⟨⟨j.val, lt_min hj j.isLt⟩, Fin.ext rfl⟩,
    fun ⟨i, hi⟩ ↦ hi ▸ (lt_min_iff.mp i.isLt).1⟩

private lemma card_filter_lt_fin (k r : ℕ) :
    (Finset.univ.filter fun j : Fin r ↦ j.val < k).card = min k r := by
  rw [filter_lt_eq_map, Finset.card_map, Finset.card_fin]

private lemma sum_filter_lt_of_le {r k : ℕ} (hk : k ≤ r) (f : Fin r → ℝ) :
    (∑ j : Fin r with j.val < k, f j) = ∑ i : Fin k, f (Fin.castLE hk i) := by
  rw [filter_lt_eq_map, Finset.sum_map]
  exact Fintype.sum_equiv (finCongr (min_eq_left hk)) _ _ fun _ ↦ rfl

/-! ### 1. Singular Value Majorization under Addition -/

section SingularValueAddMajorization
variable {p m : ℕ}

/-- Weak majorization of T-singular values under tensor addition
(`σ(C + D) ≺_w σ(C) + σ(D)`). -/
theorem tSingVec_add_isWeaklyMajorizedBy [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C D : Tensor3D (Fin m) (Fin m) p 𝕜) :
    TauCeti.IsWeaklyMajorizedBy (tSingVec (C + D)) (fun i ↦ tSingVec C i + tSingVec D i) :=
  ⟨tSingVec_antitone (C + D),
    fun _ _ hij ↦ add_le_add (tSingVec_antitone C hij) (tSingVec_antitone D hij),
    tSingVec_nonneg (C + D), fun i ↦ add_nonneg (tSingVec_nonneg C i) (tSingVec_nonneg D i),
    fun k ↦ by
      simpa only [TauCeti.prefixSum_def, tSingVec_eq_singularValues_bcirc, bcirc_add, map_add] using
        (LinearMap.isWeaklyMajorizedBy_singularValues_add
          (bcirc C).toEuclideanLin (bcirc D).toEuclideanLin (p * m)).prefixSum_le k⟩

/-- Weak submajorization of T-singular values under tensor addition. -/
theorem tSingVec_add_weaklySubmajorizedBy [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C D : Tensor3D (Fin m) (Fin m) p 𝕜) :
    TauCeti.WeaklySubmajorizedBy (tSingVec (C + D)) (fun i ↦ tSingVec C i + tSingVec D i) :=
  (tSingVec_add_isWeaklyMajorizedBy C D).weaklySubmajorizedBy

/-- Weak majorization of T-singular values for any finite tensor sum `∑ i ∈ s, C i`. -/
theorem tSingVec_sum_isWeaklyMajorizedBy [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    (s : Finset ι) (C : ι → Tensor3D (Fin m) (Fin m) p 𝕜) :
    TauCeti.IsWeaklyMajorizedBy (tSingVec (∑ i ∈ s, C i))
      (fun j ↦ ∑ i ∈ s, tSingVec (C i) j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tSingVec_zero]
             exact TauCeti.IsWeaklyMajorizedBy.refl (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
  | insert a t hat ih =>
      simp only [Finset.sum_insert hat]
      exact (tSingVec_add_isWeaklyMajorizedBy (C a) (∑ i ∈ t, C i)).trans
        ((TauCeti.IsWeaklyMajorizedBy.refl (tSingVec_antitone (C a))
          (tSingVec_nonneg (C a))).add ih)

/-- Weak submajorization of T-singular values for any finite tensor sum `∑ i ∈ s, C i`. -/
theorem tSingVec_sum_weaklySubmajorizedBy [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    (s : Finset ι) (C : ι → Tensor3D (Fin m) (Fin m) p 𝕜) :
    TauCeti.WeaklySubmajorizedBy (tSingVec (∑ i ∈ s, C i))
      (fun j ↦ ∑ i ∈ s, tSingVec (C i) j) :=
  (tSingVec_sum_isWeaklyMajorizedBy s C).weaklySubmajorizedBy

/-- Operator-norm triangle bound for `tSingMax`. -/
theorem tSingMax_add_le [NeZero p] [NeZero m] {𝕜 : Type*} [RCLike 𝕜]
    (C D : Tensor3D (Fin m) (Fin m) p 𝕜) : tSingMax (C + D) ≤ tSingMax C + tSingMax D := by
  rw [tSingMax_eq_l2OpNorm, tSingMax_eq_l2OpNorm, tSingMax_eq_l2OpNorm, bcirc_add]
  exact norm_add_le _ _

private lemma bcircFreqReal_add (C D : Tensor3D (Fin m) (Fin m) p ℝ) (i : Fin p) :
    bcircFreqReal (C + D) i = bcircFreqReal C i + bcircFreqReal D i := by
  ext a b
  simp [bcircFreqReal_def, Matrix.blockCirculantFreq_apply, mul_add, Finset.sum_add_distrib]

private lemma orthonormal_stiefel_rows {k m : ℕ} {U : Matrix (Fin k) (Fin m) ℂ}
    (hU : U * Uᴴ = 1) :
    Orthonormal ℂ (fun i : Fin k ↦ WithLp.toLp 2 (fun a ↦ star (U i a))) := by
  rw [orthonormal_iff_ite]; intro i j
  have hij := congr_fun (congr_fun hU i) j; rw [PiLp.inner_apply]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, RCLike.inner_apply,
    mul_comm, eq_comm] using hij

private lemma trace_stiefel_bi_eq_sum_inner {k m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (U V : Matrix (Fin k) (Fin m) ℂ) :
    (U * A * Vᴴ).trace = ∑ i : Fin k, ⟪WithLp.toLp 2 (fun a ↦ star (U i a)),
      A.toEuclideanLin (WithLp.toLp 2 (fun a ↦ star (V i a)))⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [PiLp.inner_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct, Complex.star_def, starRingEnd_self_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

private lemma stiefel_trace_max_matrix_sing {A : Matrix (Fin m) (Fin m) ℂ} {k : ℕ} (hk : k ≤ m) :
    (∀ U V : Matrix (Fin k) (Fin m) ℂ, U * Uᴴ = 1 → V * Vᴴ = 1 →
      (U * A * Vᴴ).trace.re ≤ A.toEuclideanLin.kyFanSum k) ∧
    (∃ U V : Matrix (Fin k) (Fin m) ℂ, U * Uᴴ = 1 ∧ V * Vᴴ = 1 ∧
      (U * A * Vᴴ).trace.re = A.toEuclideanLin.kyFanSum k) := by
  constructor
  · intro U V hU hV; rw [trace_stiefel_bi_eq_sum_inner, Complex.re_sum]
    simpa [Fintype.card_fin, RCLike.re_eq_complex_re] using
      A.toEuclideanLin.sum_re_inner_apply_le_kyFanSum _ _
        (orthonormal_stiefel_rows hU) (orthonormal_stiefel_rows hV)
  · have hk' : k ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) := by simpa
    obtain ⟨u, v, hu, hv, huv⟩ := A.toEuclideanLin.exists_orthonormal_sum_inner_eq_kyFanSum hk' hk'
    have mk_stiefel : ∀ w : Fin k → EuclideanSpace ℂ (Fin m), Orthonormal ℂ w →
        ∃ W : Matrix (Fin k) (Fin m) ℂ, W * Wᴴ = 1 ∧
          ∀ i, WithLp.toLp 2 (fun a ↦ star (W i a)) = w i := fun w hw ↦
      ⟨Matrix.of fun i a ↦ star (w i a), by
        ext i j; have h := (orthonormal_iff_ite.mp hw) i j; rw [PiLp.inner_apply] at h
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, RCLike.inner_apply,
          mul_comm] using h, fun i ↦ by ext a; simp⟩
    obtain ⟨U, hU, hcolU⟩ := mk_stiefel u hu; obtain ⟨V, hV, hcolV⟩ := mk_stiefel v hv
    refine ⟨U, V, hU, hV, ?_⟩; rw [trace_stiefel_bi_eq_sum_inner, Complex.re_sum]
    simp_rw [hcolU, hcolV]; simpa [Complex.re_sum] using congrArg Complex.re huv

/-- Bi-orthonormal Stiefel trace variational representation for summed block T-singular values. -/
theorem stiefel_trace_max_sum_blockSing (C : Tensor3D (Fin m) (Fin m) p ℝ) (k : Fin p → ℕ)
    (hk : ∀ i, k i ≤ m) :
    (∀ U V : (i : Fin p) → Matrix (Fin (k i)) (Fin m) ℂ,
      (∀ i, U i * (U i)ᴴ = 1) → (∀ i, V i * (V i)ᴴ = 1) →
      ∑ i : Fin p, (U i * bcircFreqReal C i * (V i)ᴴ).trace.re ≤
        ∑ i : Fin p, ∑ j ∈ Finset.range (k i),
          (bcircFreqReal C i).toEuclideanLin.singularValues j) ∧
    (∃ U V : (i : Fin p) → Matrix (Fin (k i)) (Fin m) ℂ,
      (∀ i, U i * (U i)ᴴ = 1) ∧ (∀ i, V i * (V i)ᴴ = 1) ∧
      ∑ i : Fin p, (U i * bcircFreqReal C i * (V i)ᴴ).trace.re =
        ∑ i : Fin p, ∑ j ∈ Finset.range (k i),
          (bcircFreqReal C i).toEuclideanLin.singularValues j) := by
  constructor
  · intro U V hU hV; refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [LinearMap.kyFanSum_def] using
      (stiefel_trace_max_matrix_sing (A := bcircFreqReal C i) (hk i)).1 (U i) (V i) (hU i) (hV i)
  · choose U hU using fun i : Fin p ↦
      (stiefel_trace_max_matrix_sing (A := bcircFreqReal C i) (hk i)).2
    refine ⟨U, fun i ↦ (hU i).choose, fun i ↦ (hU i).choose_spec.1,
      fun i ↦ (hU i).choose_spec.2.1, Finset.sum_congr rfl fun i _ ↦ ?_⟩
    simpa [LinearMap.kyFanSum_def] using (hU i).choose_spec.2.2

/-- Per-block Ky Fan singular-value sum inequality under tensor addition. -/
theorem sum_blockSing_add_le (C D : Tensor3D (Fin m) (Fin m) p ℝ) (k : Fin p → ℕ) :
    ∑ i : Fin p, ∑ j ∈ Finset.range (k i),
        (bcircFreqReal (C + D) i).toEuclideanLin.singularValues j ≤
      ∑ i : Fin p, ∑ j ∈ Finset.range (k i),
        (bcircFreqReal C i).toEuclideanLin.singularValues j +
      ∑ i : Fin p, ∑ j ∈ Finset.range (k i),
        (bcircFreqReal D i).toEuclideanLin.singularValues j := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [LinearMap.kyFanSum_def, bcircFreqReal_add, map_add] using
    LinearMap.kyFanSum_add_le (bcircFreqReal C i).toEuclideanLin
      (bcircFreqReal D i).toEuclideanLin (k i)

/-- Single-Stiefel-frame proof via `TProdVariational` for TPSD `C, D`: per-block top-`k i`
T-eigenvalue sums satisfy `∑∑ λ_{i,j}(C + D) ≤ ∑∑ λ_{i,j}(C) + ∑∑ λ_{i,j}(D)`. -/
theorem sum_tBlockEigVec_add_le_of_isTPSD {C D : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsTPSD C) (hD : IsTPSD D) (k : Fin p → ℕ) (hk : ∀ i, k i ≤ m) :
    let hCs : IsSymmetric C := isHermitian_iff_isSymmetric.mp ((isTPSD_def C).mp hC).1
    let hDs : IsSymmetric D := isHermitian_iff_isSymmetric.mp ((isTPSD_def D).mp hD).1
    ∑ i : Fin p, ∑ j : Fin (k i), tBlockEigVec (hCs.add hDs) i (Fin.castLE (hk i) j) ≤
      ∑ i : Fin p, ∑ j : Fin (k i), tBlockEigVec hCs i (Fin.castLE (hk i) j) +
      ∑ i : Fin p, ∑ j : Fin (k i), tBlockEigVec hDs i (Fin.castLE (hk i) j) := by
  intro hCs hDs
  obtain ⟨U, hU, hmax⟩ := (stiefel_trace_max_sum_tBlockEigVec (hCs.add hDs) k hk).2
  have hleC := (stiefel_trace_max_sum_tBlockEigVec hCs k hk).1 U hU
  have hleD := (stiefel_trace_max_sum_tBlockEigVec hDs k hk).1 U hU
  have hsplit : ∑ i : Fin p, (U i * bcircFreqReal (C + D) i * (U i)ᴴ).trace.re =
      ∑ i : Fin p, (U i * bcircFreqReal C i * (U i)ᴴ).trace.re +
      ∑ i : Fin p, (U i * bcircFreqReal D i * (U i)ᴴ).trace.re := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [bcircFreqReal_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  linarith

end SingularValueAddMajorization

/-! ### 2. Ky Fan Inequalities for Tensor Products -/

section KyFanProdInequalities
variable {p m : ℕ}

/-- Singular-value power expansion of `tKyFanNorm k (tRpow (tAbs C) s)` for `0 ≤ s`. -/
theorem tKyFanNorm_tRpow_tAbs_eq_sum_rpow [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3D (Fin m) (Fin m) p 𝕜) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    tKyFanNorm k (tRpow (tAbs C) s) = ∑ j : Fin (p * m) with j.val < k, (tSingVec C j) ^ s := by
  rw [tKyFanNorm_eq_sum_tSingVec, tSingVec_tRpow (isTPSD_tAbs C) hs, tSingVec_tAbs]

/-- Every T-singular value of `tIdentity` is `1`. -/
@[simp] theorem tSingVec_tIdentity [NeZero p] {𝕜 : Type*} [RCLike 𝕜] :
    tSingVec (tIdentity (α := Fin m) (p := p) (R := 𝕜)) = fun _ ↦ 1 := by
  ext idx
  have hdiag : (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) = Matrix.diagonal fun _ ↦ (1 : 𝕜) :=
    by ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hd := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin p × Fin m) 𝕜)
    (fun _ ↦ (1 : 𝕜)) finProdFinEquiv.symm (fun _ _ _ ↦ le_rfl) idx
  rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal, ← hdiag, ← bcirc_tIdentity] at hd
  simpa [tSingVec_eq_singularValues_bcirc] using hd

/-- `tKyFanNorm k tIdentity = min k (p * m)`. -/
@[simp] theorem tKyFanNorm_tIdentity [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    tKyFanNorm k (tIdentity (α := Fin m) (p := p) (R := 𝕜)) = (min k (p * m) : ℝ) := by
  rw [tKyFanNorm_eq_sum_tSingVec, tSingVec_tIdentity, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_lt_fin]; push_cast; rfl

/-- Scalar multiple of `tIdentity` has Ky Fan `k`-norm `‖c‖ * min k (p * m)`. -/
theorem tKyFanNorm_smul_tIdentity [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (k : ℕ) :
    tKyFanNorm k (c • (tIdentity (α := Fin m) (p := p) (R := 𝕜))) =
      ‖c‖ * (min k (p * m) : ℝ) := by rw [tKyFanNorm_smul, tKyFanNorm_tIdentity]

private lemma l2_opNorm_list_prod_le {α : Type*} [Fintype α] [DecidableEq α] {𝕜 : Type*} [RCLike 𝕜]
    (xs : List (Matrix α α 𝕜)) : ‖xs.prod‖ ≤ (xs.map norm).prod := by
  induction xs with
  | nil => simpa using Matrix.l2_opNorm_one_le (n := α) (𝕜 := 𝕜)
  | cons a l ih =>
      simp only [List.prod_cons, List.map_cons]
      exact (Matrix.l2_opNorm_mul a l.prod).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg a))

/-- Weak log-majorization for tensor products: `σ(∏ C_i) ≺_{w,log} ∏ σ(C_i)`. -/
theorem tSingVec_foldl_tProd_isLogMajorizedBy [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (C : Fin n → Tensor3D (Fin m) (Fin m) p 𝕜) :
    TauCeti.IsLogMajorizedBy (tSingVec ((List.ofFn C).foldl tProd tIdentity))
      (fun j ↦ ∏ i : Fin n, tSingVec (C i) j) := by
  classical
  let P := (List.ofFn C).foldl tProd tIdentity
  refine TauCeti.isLogMajorizedBy_iff.mpr ⟨tSingVec_antitone P,
    fun _ _ hab ↦ Finset.prod_le_prod₀ (fun i _ ↦ tSingVec_nonneg (C i) _)
      fun i _ ↦ tSingVec_antitone (C i) hab,
    tSingVec_nonneg P, fun j ↦ Finset.prod_nonneg fun i _ ↦ tSingVec_nonneg (C i) j, fun k ↦ ?_⟩
  let k' := min k (p * m); have hk' : k' ≤ p * m := min_le_right k (p * m)
  rw [filter_lt_eq_map, Finset.prod_map, Finset.prod_map]
  have hnorm (T : Tensor3D (Fin m) (Fin m) p 𝕜) :
      ‖tCompound k' T‖ = ∏ j : Fin k', tSingVec T (Fin.castLE hk' j) := by
    simpa [tSingVec_def] using l2_opNorm_tCompound (𝕜 := 𝕜) hk' T
  calc ∏ j : Fin k', tSingVec P (Fin.castLE hk' j) = ‖tCompound k' P‖ := (hnorm P).symm
    _ = ‖((List.ofFn C).map (tCompound k')).prod‖ := by rw [tCompound_foldl_tProd k']
    _ ≤ (((List.ofFn C).map (tCompound k')).map norm).prod := l2_opNorm_list_prod_le _
    _ = ∏ i : Fin n, ‖tCompound k' (C i)‖ := by
          rw [List.map_map, List.map_ofFn, List.prod_ofFn]; rfl
    _ = ∏ i : Fin n, ∏ j : Fin k', tSingVec (C i) (Fin.castLE hk' j) := by simp_rw [hnorm]
    _ = ∏ j : Fin k', ∏ i : Fin n, tSingVec (C i) (Fin.castLE hk' j) := Finset.prod_comm

private lemma filter_pos_prefix_iff {r : ℕ} {x : Fin r → ℝ} (hx : Antitone x) :
    let p₀ := (Finset.univ.filter fun j : Fin r ↦ 0 < x j).card
    ∀ j : Fin r, 0 < x j ↔ j.val < p₀ := by
  intro p₀; let S := Finset.univ.filter fun j : Fin r ↦ 0 < x j
  let A := Finset.univ.filter fun j : Fin r ↦ j.val < p₀
  have hA : A.card = p₀ := by
    simpa [A] using (card_filter_lt_fin p₀ r).trans
      (min_eq_left ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin r)))
  have hsub : S ⊆ A := fun j hjS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
    by_contra hnot
    have hA_sub : A ⊆ S := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      (Finset.mem_filter.mp hjS).2.trans_le
        (hx (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hi).2; omega)))⟩
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, fun heq ↦ by simp [← heq, A, hnot] at hjS⟩)
    rw [hA] at hlt; exact lt_irrefl _ hlt⟩
  intro j; simpa [S, A, p₀] using Finset.ext_iff.mp (Finset.eq_of_subset_of_card_le hsub hA.le) j

private lemma isLogMajorizedBy_sum_rpow_le {r : ℕ} {x y : Fin r → ℝ}
    (hxy : TauCeti.IsLogMajorizedBy x y) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ∑ j : Fin r with j.val < k, (x j) ^ s ≤ ∑ j : Fin r with j.val < k, (y j) ^ s := by
  let m := min k r; have hm_le : m ≤ r := min_le_right k r
  rw [filter_lt_eq_map, Finset.sum_map, Finset.sum_map]
  let xm : Fin m → ℝ := fun j ↦ x (Fin.castLE hm_le j)
  let ym : Fin m → ℝ := fun j ↦ y (Fin.castLE hm_le j)
  let p₀ := (Finset.univ.filter fun j : Fin m ↦ 0 < xm j).card
  have hp₀_le : p₀ ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
  have hxm_anti : Antitone xm := fun _ _ h ↦ hxy.antitone_left (Fin.le_def.mpr h)
  have hpos_iff := filter_pos_prefix_iff hxm_anti
  let idx : Fin p₀ → Fin r := Fin.castLE (hp₀_le.trans hm_le)
  have hx_pos : ∀ i : Fin p₀, 0 < x (idx i) := fun i ↦ (hpos_iff (Fin.castLE hp₀_le i)).mpr i.isLt
  have hy_pos : ∀ i : Fin p₀, 0 < y (idx i) := fun i ↦ by
    by_contra hnot
    have hprod_pos : 0 < ∏ j : Fin r with j.val < p₀, x j := Finset.prod_pos fun j hj ↦
      (hpos_iff ⟨j.val, (Finset.mem_filter.mp hj).2.trans_le hp₀_le⟩).mpr
        (Finset.mem_filter.mp hj).2
    have hprod_zero : (∏ j : Fin r with j.val < p₀, y j) = 0 := Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (idx i), i.isLt⟩)
      (le_antisymm (not_lt.mp hnot) (hxy.nonneg_right _))
    linarith [hxy.prod_le p₀]
  have huv : TauCeti.WeaklySubmajorizedBy
      (fun i : Fin p₀ ↦ Real.log (x (idx i))) (fun i : Fin p₀ ↦ Real.log (y (idx i))) := by
    have hu_anti : Antitone (fun i : Fin p₀ ↦ Real.log (x (idx i))) := fun _ _ hij ↦
      Real.log_le_log (hx_pos _) (hxy.antitone_left (Fin.le_def.mpr hij))
    have hv_anti : Antitone (fun i : Fin p₀ ↦ Real.log (y (idx i))) := fun _ _ hij ↦
      Real.log_le_log (hy_pos _) (hxy.antitone_right (Fin.le_def.mpr hij))
    rw [TauCeti.weaklySubmajorizedBy_def, TauCeti.decSort_eq_self_of_antitone hu_anti,
      TauCeti.decSort_eq_self_of_antitone hv_anti]
    intro t; rw [← TauCeti.prefixSum_min t, ← TauCeti.prefixSum_min t]
    let t' := min t p₀; have ht' : t' ≤ p₀ := min_le_right t p₀
    have hlog_eq (f : Fin r → ℝ) (hf : ∀ i : Fin p₀, 0 < f (idx i)) :
        TauCeti.prefixSum t' (fun i : Fin p₀ ↦ Real.log (f (idx i))) =
          Real.log (∏ j : Fin r with j.val < t', f j) := by
      rw [TauCeti.prefixSum_def, sum_filter_lt_of_le ht',
        ← Real.log_prod fun i _ ↦ (hf (Fin.castLE ht' i)).ne', filter_lt_eq_map, Finset.prod_map]
      congr 1; exact Fintype.prod_equiv
        (finCongr (min_eq_left (ht'.trans (hp₀_le.trans hm_le)))).symm _ _ fun _ ↦ rfl
    rw [hlog_eq x hx_pos, hlog_eq y hy_pos]
    exact Real.log_le_log (Finset.prod_pos fun j hj ↦
      hx_pos ⟨j.val, (Finset.mem_filter.mp hj).2.trans_le ht'⟩) (hxy.prod_le t')
  have hf_conv : ConvexOn ℝ Set.univ (fun z ↦ Real.exp (s * z)) :=
    ⟨convex_univ, fun a _ b _ α β hα hβ hsum ↦ by
      simp only [smul_eq_mul, show s * (α * a + β * b) = α * (s * a) + β * (s * b) by ring]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hα hβ hsum⟩
  have hsum_exp : ∑ i : Fin p₀, (x (idx i)) ^ s ≤ ∑ i : Fin p₀, (y (idx i)) ^ s := by
    simpa only [Function.comp_apply, mul_comm s, ← Real.rpow_def_of_pos (hx_pos _),
      ← Real.rpow_def_of_pos (hy_pos _)] using
      (weaklySubmajorizedBy_comp_convex_monotone huv hf_conv
        (fun _ _ _ _ hab ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hs.le))
        (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)).sum_le
  have hlhs : ∑ j : Fin m, (xm j) ^ s = ∑ i : Fin p₀, (x (idx i)) ^ s := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun j : Fin m ↦ j.val < p₀) (fun j ↦ (xm j) ^ s)
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.val < p₀), (xm j) ^ s = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [le_antisymm (not_lt.mp (mt (hpos_iff j).mp (Finset.mem_filter.mp hj).2))
          (hxy.nonneg_left _), Real.zero_rpow hs.ne']
    rw [hzero, add_zero, sum_filter_lt_of_le hp₀_le] at hsplit; exact hsplit.symm
  have hrhs_le : ∑ i : Fin p₀, (y (idx i)) ^ s ≤ ∑ j : Fin m, (ym j) ^ s := by
    change ∑ i : Fin p₀, (ym (Fin.castLE hp₀_le i)) ^ s ≤ ∑ j : Fin m, (ym j) ^ s
    rw [← sum_filter_lt_of_le hp₀_le (fun j ↦ (ym j) ^ s)]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ Real.rpow_nonneg (hxy.nonneg_right _) s
  change ∑ j : Fin m, (xm j) ^ s ≤ ∑ j : Fin m, (ym j) ^ s
  rw [hlhs]; exact hsum_exp.trans hrhs_le

/-- General `0 < s` form of the first product Ky Fan bound (`tKyFanNorm_rpow_tAbs_prod_le`). -/
theorem tKyFanNorm_rpow_tAbs_prod_le_of_pos [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (C : Fin n → Tensor3D (Fin m) (Fin m) p 𝕜) {s : ℝ} (hs : 0 < s)
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, (q i)⁻¹ = 1) (k : ℕ) :
    tKyFanNorm k (tRpow (tAbs ((List.ofFn C).foldl tProd tIdentity)) s) ≤
      ∏ i : Fin n, (tKyFanNorm k (tRpow (tAbs (C i)) (s * q i))) ^ (q i)⁻¹ := by
  have h1 := isLogMajorizedBy_sum_rpow_le (tSingVec_foldl_tProd_isLogMajorizedBy C) hs k
  rw [← tKyFanNorm_tRpow_tAbs_eq_sum_rpow _ hs.le k] at h1; refine h1.trans ?_
  let b : Fin n → Fin (p * m) → ℝ := fun i j ↦ (tSingVec (C i) j) ^ (s * q i)
  have hb : ∀ i j, 0 ≤ b i j := fun i j ↦ Real.rpow_nonneg (tSingVec_nonneg (C i) j) _
  have hb_anti : ∀ i, Antitone (b i) := fun i _ _ h ↦ Real.rpow_le_rpow
    (tSingVec_nonneg (C i) _) (tSingVec_antitone (C i) h) (mul_nonneg hs.le (hq_pos i).le)
  have hholder := symmetricGauge_holder (isSymmetricGauge_kyFanGaugeSeminorm (p * m) k) hb
    (fun i ↦ inv_pos.mpr (hq_pos i)) hq_sum
  have hprod_eq : (fun j : Fin (p * m) ↦ ∏ i : Fin n, (b i j) ^ (q i)⁻¹) =
      fun j : Fin (p * m) ↦ (∏ i : Fin n, tSingVec (C i) j) ^ s := funext fun j ↦ by
    rw [← Real.finsetProd_rpow Finset.univ (fun i ↦ tSingVec (C i) j)
      (fun i _ ↦ tSingVec_nonneg (C i) j) s]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← Real.rpow_mul (tSingVec_nonneg (C i) j), mul_inv_cancel_right₀ (hq_pos i).ne']
  have hprod_anti : Antitone (fun j : Fin (p * m) ↦ (∏ i : Fin n, tSingVec (C i) j) ^ s) :=
    fun _ _ h ↦ Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ tSingVec_nonneg (C i) _)
      (Finset.prod_le_prod₀ (fun i _ ↦ tSingVec_nonneg (C i) _)
        fun i _ ↦ tSingVec_antitone (C i) h) hs.le
  have hρ_eval {x : Fin (p * m) → ℝ} (hx_anti : Antitone x) (hx_nn : ∀ j, 0 ≤ x j) :
      kyFanGaugeSeminorm (p * m) k x = ∑ j : Fin (p * m) with j.val < k, x j := by
    rw [kyFanGaugeSeminorm_apply,
      show (fun j ↦ |x j|) = x from funext fun j ↦ abs_of_nonneg (hx_nn j),
      TauCeti.decSort_eq_self_of_antitone hx_anti]
  rw [hprod_eq, hρ_eval hprod_anti (fun j ↦
    Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ tSingVec_nonneg (C i) j) s)] at hholder
  refine hholder.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [hρ_eval (hb_anti i) (hb i),
    ← tKyFanNorm_tRpow_tAbs_eq_sum_rpow (C i) (mul_nonneg hs.le (hq_pos i).le) k]

/-- **Ky Fan inequality for product of tensors**: `‖|∏ C_i|^s‖_{(k)} ≤ ∏ (‖|C_i|^{s
q_i}‖_{(k)})^(1 / q_i)` for `s ≥ 1`. -/
theorem tKyFanNorm_rpow_tAbs_prod_le [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (C : Fin n → Tensor3D (Fin m) (Fin m) p 𝕜) {s : ℝ} (hs : 1 ≤ s)
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, (q i)⁻¹ = 1) (k : ℕ) :
    tKyFanNorm k (tRpow (tAbs ((List.ofFn C).foldl tProd tIdentity)) s) ≤
      ∏ i : Fin n, (tKyFanNorm k (tRpow (tAbs (C i)) (s * q i))) ^ (q i)⁻¹ :=
  tKyFanNorm_rpow_tAbs_prod_le_of_pos C (zero_lt_one.trans_le hs) hq_pos hq_sum k

/-- **Ky Fan inequality for product of tensors**, additive form: `‖|∏ C_i|^s‖_{(k)} ≤ ∑
‖|C_i|^{s q_i}‖_{(k)} / q_i`. -/
theorem tKyFanNorm_rpow_tAbs_prod_le_sum [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (C : Fin n → Tensor3D (Fin m) (Fin m) p 𝕜) {s : ℝ} (hs : 1 ≤ s)
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, (q i)⁻¹ = 1) (k : ℕ) :
    tKyFanNorm k (tRpow (tAbs ((List.ofFn C).foldl tProd tIdentity)) s) ≤
      ∑ i : Fin n, tKyFanNorm k (tRpow (tAbs (C i)) (s * q i)) / q i := by
  refine (tKyFanNorm_rpow_tAbs_prod_le C hs hq_pos hq_sum k).trans ?_
  simpa only [inv_mul_eq_div] using Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun i ↦ (q i)⁻¹) (fun i ↦ tKyFanNorm k (tRpow (tAbs (C i)) (s * q i)))
    (fun i _ ↦ inv_nonneg.mpr (hq_pos i).le) hq_sum (fun i _ ↦ tKyFanNorm_nonneg k _)

end KyFanProdInequalities

/-! ### 3. Ky Fan Inequality for Tensor Sums -/

section KyFanSumInequalities
variable {p m : ℕ}

/-- **Ky Fan inequality for sum of tensors**: for `0 < n` and `s ≥ 1`, `‖|∑ C_i|^s‖_{(k)} ≤ n^{s
- 1} ∑ ‖|C_i|^s‖_{(k)}`. -/
theorem tKyFanNorm_rpow_tAbs_sum_le [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 0 < n)
    (C : Fin n → Tensor3D (Fin m) (Fin m) p 𝕜) {s : ℝ} (hs : 1 ≤ s) (k : ℕ) :
    tKyFanNorm k (tRpow (tAbs (∑ i : Fin n, C i)) s) ≤
      (n : ℝ) ^ (s - 1) * ∑ i : Fin n, tKyFanNorm k (tRpow (tAbs (C i)) s) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hprefix := (isWeaklyMajorizedBy_comp_convex_monotone
    (tSingVec_sum_isWeaklyMajorizedBy Finset.univ C) (convexOn_rpow hs)
    (fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy hs0)
    (fun x hx ↦ Real.rpow_nonneg hx s)).prefixSum_le k
  simp only [TauCeti.prefixSum_def, Function.comp_apply] at hprefix
  rw [← tKyFanNorm_tRpow_tAbs_eq_sum_rpow _ hs0 k] at hprefix; refine hprefix.trans ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpt : ∀ j : Fin (p * m), (∑ i : Fin n, tSingVec (C i) j) ^ s ≤
      (n : ℝ) ^ (s - 1) * ∑ i : Fin n, (tSingVec (C i) j) ^ s := fun j ↦ by
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin n ↦ (n : ℝ)⁻¹)
      (fun i ↦ tSingVec (C i) j) (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
      (fun i _ ↦ tSingVec_nonneg (C i) j) hs
    rw [← Finset.mul_sum, ← Finset.mul_sum, Real.mul_rpow (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun i _ ↦ tSingVec_nonneg (C i) j)] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hn_pos.le s)
    rwa [← mul_assoc, ← Real.mul_rpow hn_pos.le (inv_nonneg.mpr hn_pos.le),
      mul_inv_cancel₀ hn_pos.ne', Real.one_rpow, one_mul, ← mul_assoc, ← Real.rpow_neg_one (n : ℝ),
      ← Real.rpow_add hn_pos, ← sub_eq_add_neg] at hmul
  refine (Finset.sum_le_sum fun j _ ↦ hpt j).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [tKyFanNorm_tRpow_tAbs_eq_sum_rpow _ hs0 k]

end KyFanSumInequalities

/-! ### 4. Deterministic Polynomial-of-TPSD Ky Fan Norm Bound -/

section PolynomialTPSDBound
variable {p m : ℕ}

private lemma tPow_eq_tRpow_of_isTPSD [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {Y : Tensor3D (Fin m) (Fin m) p 𝕜} (hY : IsTPSD Y) (l : ℕ) : tPow Y l = tRpow Y (l : ℝ) :=
  bcirc_injective (by rw [bcirc_tPow, bcirc_tRpow hY (l : ℝ),
    CFC.rpow_natCast (bcirc Y) l (isTPSD_iff_bcirc_posSemidef.mp hY).nonneg])

private lemma bcirc_poly_eq_cfc [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Y : Tensor3D (Fin m) (Fin m) p 𝕜} (hY : IsHermitian Y) (a₀ : ℝ) (a : Fin n → ℝ) :
    bcirc ((a₀ : 𝕜) • (tIdentity (α := Fin m) (p := p) (R := 𝕜)) +
        ∑ l : Fin n, (a l : 𝕜) • tPow Y (l.1 + 1)) =
      cfc (fun x : ℝ ↦ a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) (bcirc Y) := by
  have hM := hY.bcirc_isHermitian
  have hsa : IsSelfAdjoint (bcirc Y) := Matrix.isHermitian_iff_isSelfAdjoint.mp hM
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ (bcirc Y)) := fun g ↦
    (hM.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _).continuousOn g
  have hterm : ∀ l : Fin n, (a l : 𝕜) • (bcirc Y) ^ (l.1 + 1) =
      cfc (fun x : ℝ ↦ a l * x ^ (l.1 + 1)) (bcirc Y) := fun l ↦ by
    rw [cfc_const_mul (a l) (fun x : ℝ ↦ x ^ (l.1 + 1)) (bcirc Y) (hcont _),
      cfc_pow_id (R := ℝ) (bcirc Y) (l.1 + 1) hsa]
    ext i j; simp [RCLike.real_smul_eq_coe_mul]
  have hconst : (a₀ : 𝕜) • (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) =
      algebraMap ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) a₀ := by
    ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
  have hsum_bcirc : bcirc (∑ l : Fin n, (a l : 𝕜) • tPow Y (l.1 + 1)) =
      ∑ l : Fin n, (a l : 𝕜) • (bcirc Y) ^ (l.1 + 1) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [bcirc_zero]
    | insert l t hlt ih =>
        rw [Finset.sum_insert hlt, Finset.sum_insert hlt, bcirc_add, bcirc_smul, bcirc_tPow, ih]
  rw [bcirc_add, bcirc_smul, bcirc_tIdentity, hconst, hsum_bcirc]; simp_rw [hterm]
  rw [← cfc_sum_univ _ (bcirc Y) fun l ↦ hcont _,
    show (∑ l : Fin n, fun x : ℝ ↦ a l * x ^ (l.1 + 1)) =
      fun x : ℝ ↦ ∑ l : Fin n, a l * x ^ (l.1 + 1) from by ext; simp,
    ← cfc_const_add a₀ _ (bcirc Y) (hcont _) hsa]

private lemma isTPSD_poly [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Y : Tensor3D (Fin m) (Fin m) p 𝕜} (hY : IsTPSD Y)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {a : Fin n → ℝ} (ha : ∀ l, 0 ≤ a l) :
    IsTPSD ((a₀ : 𝕜) • tIdentity + ∑ l : Fin n, (a l : 𝕜) • tPow Y (l.1 + 1)) := by
  have hM := isTPSD_iff_bcirc_posSemidef.mp hY
  rw [isTPSD_iff_bcirc_posSemidef, bcirc_poly_eq_cfc ((isTPSD_def Y).mp hY).1]
  refine Matrix.posSemidef_cfc_of_nonneg fun x hx ↦ ?_
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx; rcases hx with ⟨i, rfl⟩
  exact add_nonneg ha₀ (Finset.sum_nonneg fun l _ ↦
    mul_nonneg (ha l) (pow_nonneg (hM.eigenvalues_nonneg i) _))

/-- Polynomial-of-TPSD equivalence between `tCfc (fun x ↦ (p x)^s) Y` and
`tRpow (a₀ • I + ∑ l, a_l • Y^{l+1}) s`. -/
theorem tCfc_poly_rpow_eq_tRpow [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Y : Tensor3D (Fin m) (Fin m) p 𝕜} (hY : IsTPSD Y)
    (a₀ : ℝ) (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) (s : ℝ) :
    tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) Y =
      tRpow ((a₀ : 𝕜) • tIdentity + ∑ l : Fin n, (a l : 𝕜) • tPow Y (l.1 + 1)) s := by
  have hP := isTPSD_poly hY ha₀ ha; have hM := ((isTPSD_def Y).mp hY).1.bcirc_isHermitian
  let pFun : ℝ → ℝ := fun x ↦ a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)
  refine bcirc_injective ?_
  rw [bcirc_tCfc _ ((isTPSD_def Y).mp hY).1, bcirc_tRpow hP s,
    CFC.rpow_eq_cfc_real (isTPSD_iff_bcirc_posSemidef.mp hP).nonneg,
    bcirc_poly_eq_cfc ((isTPSD_def Y).mp hY).1 a₀ a]
  exact cfc_comp (fun u : ℝ ↦ u ^ s) pFun (bcirc Y) (Matrix.isHermitian_iff_isSelfAdjoint.mp hM)
    (((hM.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _).image pFun).continuousOn _)
    ((hM.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _).continuousOn _)

/-- Polynomial-of-TPSD Ky Fan norm bound for `s ≥ 1`, `a₀ ≥ 0`, `a l ≥ 0`, and TPSD `Y`:
`‖(a₀ I + ∑ a_l Y^l)^s‖_{(k)} ≤ (n + 1)^{s - 1} (a₀^s min(k, pm) + ∑ a_l^s ‖Y^{l s}‖_{(k)})`. -/
theorem tKyFanNorm_poly_tpsd_le [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Y : Tensor3D (Fin m) (Fin m) p 𝕜} (hY : IsTPSD Y)
    (a₀ : ℝ) (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l)
    {s : ℝ} (hs : 1 ≤ s) (k : ℕ) :
    tKyFanNorm k (tRpow ((a₀ : 𝕜) • tIdentity + ∑ l : Fin n, (a l : 𝕜) • tPow Y (l.1 + 1)) s) ≤
      (n + 1 : ℝ) ^ (s - 1) * (a₀ ^ s * (min k (p * m) : ℝ) +
        ∑ l : Fin n, a l ^ s * tKyFanNorm k (tRpow Y ((l.1 + 1 : ℝ) * s))) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  let C' : Fin (n + 1) → Tensor3D (Fin m) (Fin m) p 𝕜 :=
    Fin.cons ((a₀ : 𝕜) • tIdentity) (fun l : Fin n ↦ (a l : 𝕜) • tPow Y (l.1 + 1))
  have hsumC' : ∑ i : Fin (n + 1), C' i =
      (a₀ : 𝕜) • tIdentity + ∑ l : Fin n, (a l : 𝕜) • tPow Y (l.1 + 1) := Fin.sum_univ_succ _
  have hbound := tKyFanNorm_rpow_tAbs_sum_le (Nat.succ_pos n) C' hs k
  rw [tAbs_of_isTPSD (by rw [hsumC']; exact isTPSD_poly hY ha₀ ha), hsumC'] at hbound
  refine hbound.trans_eq ?_; rw [Nat.cast_succ, Fin.sum_univ_succ]; congr 1; congr 1
  · simp only [C', Fin.cons_zero]; rw [tKyFanNorm_tRpow_tAbs_eq_sum_rpow _ hs0 k]
    simp_rw [tSingVec_smul, Pi.smul_apply, smul_eq_mul, tSingVec_tIdentity, mul_one,
      RCLike.norm_ofReal, abs_of_nonneg ha₀, Finset.sum_const, nsmul_eq_mul, card_filter_lt_fin,
      mul_comm]; push_cast; rfl
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [C', Fin.cons_succ]; rw [tKyFanNorm_tRpow_tAbs_eq_sum_rpow _ hs0 k]
    have hterm : ∀ j : Fin (p * m), (tSingVec ((a l : 𝕜) • tPow Y (l.1 + 1)) j) ^ s =
        a l ^ s * (tSingVec Y j) ^ ((l.1 + 1 : ℝ) * s) := fun j ↦ by
      rw [tSingVec_smul, Pi.smul_apply, smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg (ha l),
        tPow_eq_tRpow_of_isTPSD hY (l.1 + 1), tSingVec_tRpow hY (by positivity),
        Real.mul_rpow (ha l) (Real.rpow_nonneg (tSingVec_nonneg Y j) _),
        ← Real.rpow_mul (tSingVec_nonneg Y j)]; push_cast; rfl
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    rw [tKyFanNorm_eq_sum_tSingVec, tSingVec_tRpow hY (mul_nonneg (by positivity) hs0)]

/-- Functional-calculus (`tCfc`) formulation of `tKyFanNorm_poly_tpsd_le` for TPSD `Y`. -/
theorem tKyFanNorm_tCfc_poly_tpsd_le [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Y : Tensor3D (Fin m) (Fin m) p 𝕜} (hY : IsTPSD Y)
    (a₀ : ℝ) (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l)
    {s : ℝ} (hs : 1 ≤ s) (k : ℕ) :
    tKyFanNorm k (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) Y) ≤
      (n + 1 : ℝ) ^ (s - 1) * (a₀ ^ s * (min k (p * m) : ℝ) +
        ∑ l : Fin n, a l ^ s * tKyFanNorm k (tRpow Y ((l.1 + 1 : ℝ) * s))) := by
  rw [tCfc_poly_rpow_eq_tRpow hY a₀ ha₀ a ha s]; exact tKyFanNorm_poly_tpsd_le hY a₀ ha₀ a ha hs k

end PolynomialTPSDBound

end Papers.arxiv_2109_10880
