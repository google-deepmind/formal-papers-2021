module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v8), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Fractional.ComplexQuadraticTransform
public import Papers.arxiv_2103_15154.SelfInterferenceModel
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Self-Interference Suppression Updates and Optimality

Formalizes the alternating closed-form quadratic updates of Algorithm 2 (Section V-C) for the
penalized self-interference suppression problem `(P_5)`:
1. linearized per-user matrices `siMatB` and `siMatD`, normal-equation matrices `siPhiMatrix` and
   `siPhiPrimeMatrix`, right-hand sides `siPhiRHS` and `siPhiPrimeRHS`, and closed-form updates
   `siPhiUpdate` and `siPhiPrimeUpdate`;
2. strict positive definiteness and invertibility for `0 < ζ`;
3. exact quadratic error identities, unique global optimality (`siPhiUpdate_eq_iff_min`,
   `siPhiPrimeUpdate_eq_iff_min`), strict decrease off optimality, and one-step monotonic descent
   (`si_alternating_update_mono`).

## Main declarations

* `siMatB`, `siMatD`, `siMatB_mulVec_sub`, `siMatD_mulVec_sub`
* `siPhiMatrix`, `siPhiRHS`, `siPhiUpdate`, `siPhiPrimeMatrix`, `siPhiPrimeRHS`,
  `siPhiPrimeUpdate`
* `siPhiMatrix_posDef`, `siPhiMatrix_isUnit`, `siPhiPrimeMatrix_posDef`, `siPhiPrimeMatrix_isUnit`
* `siPenalizedCostQ_eq_neg_hermitianQuadraticObj_phi`,
  `siPenalizedCostQ_eq_neg_hermitianQuadraticObj_phiPrime`
* `siPenalizedCostQ_sub_siPhiUpdate`, `siPhiUpdate_isMin`, `siPhiUpdate_eq_iff_min`,
  `siPhiUpdate_lt_of_ne`
* `siPenalizedCostQ_sub_siPhiPrimeUpdate`, `siPhiPrimeUpdate_isMin`,
  `siPhiPrimeUpdate_eq_iff_min`, `siPhiPrimeUpdate_lt_of_ne`, `si_alternating_update_mono`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section V-C: closed-form Algorithm 2 updates Eqs. (30)-(31).

## Formalization Notes

See `PowerScaling.lean` and `README.md#formalization-notes` for Eq. (32) saturation reachability.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

private lemma re_star_dotProduct_comm {n : Type*} [Fintype n] (u v : n → ℂ) :
    (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.conj_re (star (u i) * v i), ← Complex.star_def, star_mul', star_star, mul_comm]

private lemma vecNormSq_mulVec_sub {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (b x : n → ℂ) :
    vecNormSq (A *ᵥ x - b) =
      (star x ⬝ᵥ ((Aᴴ * A) *ᵥ x)).re - 2 * (star (Aᴴ *ᵥ b) ⬝ᵥ x).re + vecNormSq b := by
  rw [vecNormSq_eq_re_dotProduct, vecNormSq_eq_re_dotProduct, star_sub, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re]
  have h1 : star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec]
  have h2 : (star (A *ᵥ x) ⬝ᵥ b).re = (star (Aᴴ *ᵥ b) ⬝ᵥ x).re := by
    rw [re_star_dotProduct_comm, Matrix.dotProduct_mulVec,
      show star b ᵥ* A = star (Aᴴ *ᵥ b) by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
  have h3 : star b ⬝ᵥ (A *ᵥ x) = star (Aᴴ *ᵥ b) ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec,
      show star b ᵥ* A = star (Aᴴ *ᵥ b) by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
  rw [h1, h2, h3]
  ring

private lemma matrix_sum_mulVec {ι n : Type*} [Fintype n]
    (s : Finset ι) (A : ι → Matrix n n ℂ) (x : n → ℂ) :
    (∑ k ∈ s, A k) *ᵥ x = ∑ k ∈ s, A k *ᵥ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Matrix.add_mulVec, ih, Finset.sum_insert has]

private lemma gram_avg_posSemidef {K N : ℕ} (M : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    ((1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ * M k).PosSemidef := by
  have hsum : (∑ k : Fin K, (M k)ᴴ * M k).PosSemidef := by
    refine Finset.sum_induction (fun k ↦ (M k)ᴴ * M k) Matrix.PosSemidef
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ ?_
    exact Matrix.posSemidef_conjTranspose_mul_self (M k)
  have hsmul :
      ((1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ * M k) =
        (1 / (K : ℝ)) • ∑ k : Fin K, (M k)ᴴ * M k := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul]
  exact hsum.smul (div_nonneg zero_le_one (Nat.cast_nonneg K))

private lemma posDef_re_dotProduct_mulVec_pos {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosDef) {x : n → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ (M *ᵥ x)).re := by
  have hp := hM.dotProduct_mulVec_pos hx
  exact (Complex.pos_iff.mp hp).1

private lemma posDef_re_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosDef) (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re := by
  have hp := hM.posSemidef.dotProduct_mulVec_nonneg x
  exact (Complex.nonneg_iff.mp hp).1

/-- Linearized per-user matrix `B_k = I_N + diag(φ') H_kᴴ` for the `φ`-subproblem. -/
def siMatB (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (φ' : Fin sys.N → ℂ) (k : Fin sys.K) : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
  1 + Matrix.diagonal φ' * (siMatrixHk sys H k)ᴴ

lemma siMatB_def (sys : ActiveRISSystem) :
    siMatB sys = fun H φ' k ↦ 1 + Matrix.diagonal φ' * (siMatrixHk sys H k)ᴴ := by rfl

@[simp] lemma siMatB_apply (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (φ' : Fin sys.N → ℂ) (k : Fin sys.K) :
    siMatB sys H φ' k = 1 + Matrix.diagonal φ' * (siMatrixHk sys H k)ᴴ := by rfl

/-- Linearized per-user matrix `D_k = diag(H_kᴴ φ)` for the `φ'`-subproblem. -/
def siMatD (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (φ : Fin sys.N → ℂ) (k : Fin sys.K) : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
  Matrix.diagonal ((siMatrixHk sys H k)ᴴ *ᵥ φ)

lemma siMatD_def (sys : ActiveRISSystem) :
    siMatD sys = fun H φ k ↦ Matrix.diagonal ((siMatrixHk sys H k)ᴴ *ᵥ φ) := by rfl

@[simp] lemma siMatD_apply (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (φ : Fin sys.N → ℂ) (k : Fin sys.K) :
    siMatD sys H φ k = Matrix.diagonal ((siMatrixHk sys H k)ᴴ *ᵥ φ) := by rfl

/-- Factorization `(φ + diag(φ') H_kᴴ φ) - ψ^{opt} = B_k φ - ψ^{opt}`. -/
lemma siMatB_mulVec_sub (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt φ φ' : Fin sys.N → ℂ) (k : Fin sys.K) :
    siMatB sys H φ' k *ᵥ φ - ψOpt =
      φ + Matrix.diagonal φ' *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) - ψOpt := by
  rw [siMatB_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]

/-- Factorization `(φ + diag(φ') H_kᴴ φ) - ψ^{opt} = D_k φ' - (ψ^{opt} - φ)`. -/
lemma siMatD_mulVec_sub (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt φ φ' : Fin sys.N → ℂ) (k : Fin sys.K) :
    siMatD sys H φ k *ᵥ φ' - (ψOpt - φ) =
      φ + Matrix.diagonal φ' *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) - ψOpt := by
  have hdiag : siMatD sys H φ k *ᵥ φ' = Matrix.diagonal φ' *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) := by
    ext i
    rw [siMatD_apply, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, mul_comm]
  rw [hdiag]
  abel

/-- Normal-equation matrix `(1 / K) ∑_k B_kᴴ B_k + ζ I_N` for the `φ`-update. -/
def siPhiMatrix (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ζ : ℝ) (φ' : Fin sys.N → ℂ) : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
  (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatB sys H φ' k)ᴴ * siMatB sys H φ' k + (ζ : ℂ) • 1

lemma siPhiMatrix_def (sys : ActiveRISSystem) :
    siPhiMatrix sys = fun H (ζ : ℝ) φ' ↦
      (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatB sys H φ' k)ᴴ * siMatB sys H φ' k +
        (ζ : ℂ) • 1 := by rfl

@[simp] lemma siPhiMatrix_apply (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ζ : ℝ) (φ' : Fin sys.N → ℂ) :
    siPhiMatrix sys H ζ φ' =
      (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatB sys H φ' k)ᴴ * siMatB sys H φ' k +
        (ζ : ℂ) • 1 := by rfl

/-- Right-hand side vector `ζ φ' + (1 / K) ∑_k B_kᴴ ψ^{opt}` for the `φ`-update. -/
def siPhiRHS (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ' : Fin sys.N → ℂ) : Fin sys.N → ℂ :=
  (ζ : ℂ) • φ' + (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatB sys H φ' k)ᴴ *ᵥ ψOpt

lemma siPhiRHS_def (sys : ActiveRISSystem) :
    siPhiRHS sys = fun H ψOpt (ζ : ℝ) φ' ↦
      (ζ : ℂ) • φ' + (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatB sys H φ' k)ᴴ *ᵥ ψOpt := by rfl

@[simp] lemma siPhiRHS_apply (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ' : Fin sys.N → ℂ) :
    siPhiRHS sys H ψOpt ζ φ' =
      (ζ : ℂ) • φ' + (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatB sys H φ' k)ᴴ *ᵥ ψOpt := by rfl

/-- Closed-form `φ`-update. -/
def siPhiUpdate (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ' : Fin sys.N → ℂ) : Fin sys.N → ℂ :=
  (siPhiMatrix sys H ζ φ')⁻¹ *ᵥ siPhiRHS sys H ψOpt ζ φ'

lemma siPhiUpdate_def (sys : ActiveRISSystem) :
    siPhiUpdate sys = fun H ψOpt ζ φ' ↦
      (siPhiMatrix sys H ζ φ')⁻¹ *ᵥ siPhiRHS sys H ψOpt ζ φ' := by rfl

@[simp] lemma siPhiUpdate_apply (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ' : Fin sys.N → ℂ) :
    siPhiUpdate sys H ψOpt ζ φ' =
      (siPhiMatrix sys H ζ φ')⁻¹ *ᵥ siPhiRHS sys H ψOpt ζ φ' := by rfl

/-- Normal-equation matrix `(1 / K) ∑_k D_kᴴ D_k + ζ I_N` for the `φ'`-update. -/
def siPhiPrimeMatrix (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ζ : ℝ) (φ : Fin sys.N → ℂ) : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
  (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatD sys H φ k)ᴴ * siMatD sys H φ k + (ζ : ℂ) • 1

lemma siPhiPrimeMatrix_def (sys : ActiveRISSystem) :
    siPhiPrimeMatrix sys = fun H (ζ : ℝ) φ ↦
      (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatD sys H φ k)ᴴ * siMatD sys H φ k +
        (ζ : ℂ) • 1 := by rfl

@[simp] lemma siPhiPrimeMatrix_apply (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ζ : ℝ) (φ : Fin sys.N → ℂ) :
    siPhiPrimeMatrix sys H ζ φ =
      (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatD sys H φ k)ᴴ * siMatD sys H φ k +
        (ζ : ℂ) • 1 := by rfl

/-- Right-hand side vector `ζ φ + (1 / K) ∑_k D_kᴴ (ψ^{opt} - φ)` for the `φ'`-update. -/
def siPhiPrimeRHS (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ : Fin sys.N → ℂ) : Fin sys.N → ℂ :=
  (ζ : ℂ) • φ + (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatD sys H φ k)ᴴ *ᵥ (ψOpt - φ)

lemma siPhiPrimeRHS_def (sys : ActiveRISSystem) :
    siPhiPrimeRHS sys = fun H ψOpt (ζ : ℝ) φ ↦
      (ζ : ℂ) • φ + (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatD sys H φ k)ᴴ *ᵥ (ψOpt - φ) := by
  rfl

@[simp] lemma siPhiPrimeRHS_apply (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    (ζ : ℝ) (φ : Fin sys.N → ℂ) :
    siPhiPrimeRHS sys H ψOpt ζ φ =
      (ζ : ℂ) • φ + (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatD sys H φ k)ᴴ *ᵥ (ψOpt - φ) := by
  rfl

/-- Closed-form `φ'`-update. -/
def siPhiPrimeUpdate (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ : Fin sys.N → ℂ) : Fin sys.N → ℂ :=
  (siPhiPrimeMatrix sys H ζ φ)⁻¹ *ᵥ siPhiPrimeRHS sys H ψOpt ζ φ

lemma siPhiPrimeUpdate_def (sys : ActiveRISSystem) :
    siPhiPrimeUpdate sys = fun H ψOpt ζ φ ↦
      (siPhiPrimeMatrix sys H ζ φ)⁻¹ *ᵥ siPhiPrimeRHS sys H ψOpt ζ φ := by rfl

@[simp] lemma siPhiPrimeUpdate_apply (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    (ζ : ℝ) (φ : Fin sys.N → ℂ) :
    siPhiPrimeUpdate sys H ψOpt ζ φ =
      (siPhiPrimeMatrix sys H ζ φ)⁻¹ *ᵥ siPhiPrimeRHS sys H ψOpt ζ φ := by rfl

/-- Strict positive definiteness of `siPhiMatrix` for `0 < ζ`. -/
theorem siPhiMatrix_posDef (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    {ζ : ℝ} (hζ : 0 < ζ) (φ' : Fin sys.N → ℂ) :
    (siPhiMatrix sys H ζ φ').PosDef := by
  rw [siPhiMatrix_apply]
  exact Optimization.posDef_add_pos_smul_one (gram_avg_posSemidef (siMatB sys H φ')) hζ

/-- Invertibility of `siPhiMatrix` for `0 < ζ`. -/
theorem siPhiMatrix_isUnit (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    {ζ : ℝ} (hζ : 0 < ζ) (φ' : Fin sys.N → ℂ) :
    IsUnit (siPhiMatrix sys H ζ φ') :=
  (siPhiMatrix_posDef sys H hζ φ').isUnit

/-- Strict positive definiteness of `siPhiPrimeMatrix` for `0 < ζ`. -/
theorem siPhiPrimeMatrix_posDef (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    {ζ : ℝ} (hζ : 0 < ζ) (φ : Fin sys.N → ℂ) :
    (siPhiPrimeMatrix sys H ζ φ).PosDef := by
  rw [siPhiPrimeMatrix_apply]
  exact Optimization.posDef_add_pos_smul_one (gram_avg_posSemidef (siMatD sys H φ)) hζ

/-- Invertibility of `siPhiPrimeMatrix` for `0 < ζ`. -/
theorem siPhiPrimeMatrix_isUnit (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    {ζ : ℝ} (hζ : 0 < ζ) (φ : Fin sys.N → ℂ) :
    IsUnit (siPhiPrimeMatrix sys H ζ φ) :=
  (siPhiPrimeMatrix_posDef sys H hζ φ).isUnit

private lemma penalizedCost_avg_expansion {K N : ℕ}
    (M : Fin K → Matrix (Fin N) (Fin N) ℂ) (d : Fin K → Fin N → ℂ)
    (ζ : ℝ) (x y : Fin N → ℂ) :
    (1 / (K : ℝ)) * ∑ k : Fin K, vecNormSq (M k *ᵥ x - d k) + ζ * vecNormSq (y - x) =
      -Optimization.hermitianQuadraticObj
          ((1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ * M k + (ζ : ℂ) • 1)
          ((ζ : ℂ) • y + (1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ *ᵥ d k) x +
        ((1 / (K : ℝ)) * ∑ k : Fin K, vecNormSq (d k) + ζ * vecNormSq y) := by
  have hterm (k : Fin K) :
      vecNormSq (M k *ᵥ x - d k) =
        (star x ⬝ᵥ (((M k)ᴴ * M k) *ᵥ x)).re - 2 * (star ((M k)ᴴ *ᵥ d k) ⬝ᵥ x).re +
          vecNormSq (d k) := vecNormSq_mulVec_sub (M k) (d k) x
  have hpen :
      vecNormSq (y - x) =
        (star x ⬝ᵥ ((1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ x)).re - 2 * (star y ⬝ᵥ x).re +
          vecNormSq y := by
    have hv : vecNormSq (y - x) = vecNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ x - y) := by
      rw [Matrix.one_mulVec, vecNormSq_apply, vecNormSq_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.sub_apply]
      rw [norm_sub_rev]
    rw [hv, vecNormSq_mulVec_sub, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mulVec,
      Matrix.one_mulVec]
  have hquad_re :
      (star x ⬝ᵥ
          (((1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ * M k + (ζ : ℂ) • 1) *ᵥ x)).re =
        (1 / (K : ℝ)) * ∑ k : Fin K, (star x ⬝ᵥ (((M k)ᴴ * M k) *ᵥ x)).re +
          ζ * (star x ⬝ᵥ ((1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ x)).re := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      matrix_sum_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_sum,
      Complex.add_re, smul_eq_mul, smul_eq_mul]
    have hK : (1 / (K : ℂ)) = ((1 / (K : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hK, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
  have hlin_re :
      (star ((ζ : ℂ) • y + (1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ *ᵥ d k) ⬝ᵥ x).re =
        ζ * (star y ⬝ᵥ x).re +
          (1 / (K : ℝ)) * ∑ k : Fin K, (star ((M k)ᴴ *ᵥ d k) ⬝ᵥ x).re := by
    rw [star_add, star_smul, star_smul, star_sum, add_dotProduct, smul_dotProduct,
      smul_dotProduct, sum_dotProduct, Complex.add_re, smul_eq_mul, smul_eq_mul]
    have hK : star (1 / (K : ℂ)) = ((1 / (K : ℝ) : ℝ) : ℂ) := by
      simp [one_div]
    have hζ : star (ζ : ℂ) = (ζ : ℂ) := Complex.conj_ofReal ζ
    rw [hK, hζ, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hpen, Optimization.hermitianQuadraticObj_apply, hquad_re, hlin_re]
  ring

/-- Expression of `φ ↦ q(ζ, φ, φ')` via `Optimization.hermitianQuadraticObj`. -/
theorem siPenalizedCostQ_eq_neg_hermitianQuadraticObj_phi (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    (ζ : ℝ) (φ φ' : Fin sys.N → ℂ) :
    siPenalizedCostQ sys H ψOpt ζ φ φ' =
      -Optimization.hermitianQuadraticObj (siPhiMatrix sys H ζ φ')
          (siPhiRHS sys H ψOpt ζ φ') φ +
        ((1 / (sys.K : ℝ)) * ∑ _k : Fin sys.K, vecNormSq ψOpt + ζ * vecNormSq φ') := by
  rw [siPenalizedCostQ_apply, siBilinCostF_apply, siPhiMatrix_apply, siPhiRHS_apply]
  have hrewrite :
      (1 / (sys.K : ℝ)) * ∑ k : Fin sys.K,
          vecNormSq (φ + Matrix.diagonal φ' *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) - ψOpt) =
        (1 / (sys.K : ℝ)) * ∑ k : Fin sys.K, vecNormSq (siMatB sys H φ' k *ᵥ φ - ψOpt) := by
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [siMatB_mulVec_sub]
  rw [hrewrite, penalizedCost_avg_expansion (siMatB sys H φ') (fun _ ↦ ψOpt) ζ φ φ']

/-- Expression of `φ' ↦ q(ζ, φ, φ')` via `Optimization.hermitianQuadraticObj`. -/
theorem siPenalizedCostQ_eq_neg_hermitianQuadraticObj_phiPrime (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    (ζ : ℝ) (φ φ' : Fin sys.N → ℂ) :
    siPenalizedCostQ sys H ψOpt ζ φ φ' =
      -Optimization.hermitianQuadraticObj (siPhiPrimeMatrix sys H ζ φ)
          (siPhiPrimeRHS sys H ψOpt ζ φ) φ' +
        ((1 / (sys.K : ℝ)) * ∑ _k : Fin sys.K, vecNormSq (ψOpt - φ) + ζ * vecNormSq φ) := by
  rw [siPenalizedCostQ_apply, siBilinCostF_apply, siPhiPrimeMatrix_apply, siPhiPrimeRHS_apply]
  have hrewrite :
      (1 / (sys.K : ℝ)) * ∑ k : Fin sys.K,
          vecNormSq (φ + Matrix.diagonal φ' *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) - ψOpt) =
        (1 / (sys.K : ℝ)) *
          ∑ k : Fin sys.K, vecNormSq (siMatD sys H φ k *ᵥ φ' - (ψOpt - φ)) := by
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [siMatD_mulVec_sub]
  have hpen : vecNormSq (φ' - φ) = vecNormSq (φ - φ') := by
    rw [vecNormSq_apply, vecNormSq_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    rw [norm_sub_rev]
  rw [hrewrite, hpen, penalizedCost_avg_expansion (siMatD sys H φ) (fun _ ↦ ψOpt - φ) ζ φ' φ]

/-- Exact quadratic error identity around the closed-form `φ`-update `siPhiUpdate`. -/
theorem siPenalizedCostQ_sub_siPhiUpdate (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    {ζ : ℝ} (hζ : 0 < ζ) (φ φ' : Fin sys.N → ℂ) :
    siPenalizedCostQ sys H ψOpt ζ φ φ' -
        siPenalizedCostQ sys H ψOpt ζ (siPhiUpdate sys H ψOpt ζ φ') φ' =
      (star (φ - siPhiUpdate sys H ψOpt ζ φ') ⬝ᵥ
        (siPhiMatrix sys H ζ φ' *ᵥ (φ - siPhiUpdate sys H ψOpt ζ φ'))).re := by
  have hpos := siPhiMatrix_posDef sys H hζ φ'
  have hdet : IsUnit (siPhiMatrix sys H ζ φ').det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hstat : siPhiMatrix sys H ζ φ' *ᵥ siPhiUpdate sys H ψOpt ζ φ' =
      siPhiRHS sys H ψOpt ζ φ' := by
    rw [siPhiUpdate_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hquad := Optimization.hermitianQuadraticObj_sub_of_isHermitian hpos.isHermitian hstat φ
  rw [siPenalizedCostQ_eq_neg_hermitianQuadraticObj_phi sys H ψOpt ζ φ φ',
    siPenalizedCostQ_eq_neg_hermitianQuadraticObj_phi sys H ψOpt ζ
      (siPhiUpdate sys H ψOpt ζ φ') φ']
  linarith

/-- Global optimality of `siPhiUpdate` for fixed `φ'` when `0 < ζ`. -/
theorem siPhiUpdate_isMin (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ) (φ φ' : Fin sys.N → ℂ) :
    siPenalizedCostQ sys H ψOpt ζ (siPhiUpdate sys H ψOpt ζ φ') φ' ≤
      siPenalizedCostQ sys H ψOpt ζ φ φ' := by
  have hsub := siPenalizedCostQ_sub_siPhiUpdate sys H ψOpt hζ φ φ'
  have hnonneg := posDef_re_dotProduct_mulVec_nonneg (siPhiMatrix_posDef sys H hζ φ')
    (φ - siPhiUpdate sys H ψOpt ζ φ')
  linarith

/-- Strict uniqueness of `siPhiUpdate` as global minimizer of `φ ↦ q(ζ, φ, φ')` for `0 < ζ`. -/
theorem siPhiUpdate_eq_iff_min (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ) (φ φ' : Fin sys.N → ℂ) :
    siPenalizedCostQ sys H ψOpt ζ φ φ' =
        siPenalizedCostQ sys H ψOpt ζ (siPhiUpdate sys H ψOpt ζ φ') φ' ↔
      φ = siPhiUpdate sys H ψOpt ζ φ' := by
  constructor
  · intro heq
    by_contra hne
    have hdiff : φ - siPhiUpdate sys H ψOpt ζ φ' ≠ 0 := sub_ne_zero.mpr hne
    have hpos := posDef_re_dotProduct_mulVec_pos (siPhiMatrix_posDef sys H hζ φ') hdiff
    have hsub := siPenalizedCostQ_sub_siPhiUpdate sys H ψOpt hζ φ φ'
    linarith
  · rintro rfl
    rfl

/-- Strict inequality `q(ζ, φ*, φ') < q(ζ, φ, φ')` for any `φ ≠ φ*` when `0 < ζ`. -/
theorem siPhiUpdate_lt_of_ne (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ) {φ φ' : Fin sys.N → ℂ}
    (hne : φ ≠ siPhiUpdate sys H ψOpt ζ φ') :
    siPenalizedCostQ sys H ψOpt ζ (siPhiUpdate sys H ψOpt ζ φ') φ' <
      siPenalizedCostQ sys H ψOpt ζ φ φ' := by
  have hpos := posDef_re_dotProduct_mulVec_pos (siPhiMatrix_posDef sys H hζ φ')
    (sub_ne_zero.mpr hne)
  have hsub := siPenalizedCostQ_sub_siPhiUpdate sys H ψOpt hζ φ φ'
  linarith

/-- Exact quadratic error identity around the closed-form `φ'`-update `siPhiPrimeUpdate`. -/
theorem siPenalizedCostQ_sub_siPhiPrimeUpdate (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    {ζ : ℝ} (hζ : 0 < ζ) (φ φ' : Fin sys.N → ℂ) :
    siPenalizedCostQ sys H ψOpt ζ φ φ' -
        siPenalizedCostQ sys H ψOpt ζ φ (siPhiPrimeUpdate sys H ψOpt ζ φ) =
      (star (φ' - siPhiPrimeUpdate sys H ψOpt ζ φ) ⬝ᵥ
        (siPhiPrimeMatrix sys H ζ φ *ᵥ (φ' - siPhiPrimeUpdate sys H ψOpt ζ φ))).re := by
  have hpos := siPhiPrimeMatrix_posDef sys H hζ φ
  have hdet : IsUnit (siPhiPrimeMatrix sys H ζ φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hstat : siPhiPrimeMatrix sys H ζ φ *ᵥ siPhiPrimeUpdate sys H ψOpt ζ φ =
      siPhiPrimeRHS sys H ψOpt ζ φ := by
    rw [siPhiPrimeUpdate_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hquad := Optimization.hermitianQuadraticObj_sub_of_isHermitian hpos.isHermitian hstat φ'
  rw [siPenalizedCostQ_eq_neg_hermitianQuadraticObj_phiPrime sys H ψOpt ζ φ φ',
    siPenalizedCostQ_eq_neg_hermitianQuadraticObj_phiPrime sys H ψOpt ζ φ
      (siPhiPrimeUpdate sys H ψOpt ζ φ)]
  linarith

/-- Global optimality of `siPhiPrimeUpdate` for fixed `φ` when `0 < ζ`. -/
theorem siPhiPrimeUpdate_isMin (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ) (φ φ' : Fin sys.N → ℂ) :
    siPenalizedCostQ sys H ψOpt ζ φ (siPhiPrimeUpdate sys H ψOpt ζ φ) ≤
      siPenalizedCostQ sys H ψOpt ζ φ φ' := by
  have hsub := siPenalizedCostQ_sub_siPhiPrimeUpdate sys H ψOpt hζ φ φ'
  have hnonneg := posDef_re_dotProduct_mulVec_nonneg (siPhiPrimeMatrix_posDef sys H hζ φ)
    (φ' - siPhiPrimeUpdate sys H ψOpt ζ φ)
  linarith

/-- Strict uniqueness of `siPhiPrimeUpdate` as global minimizer of `φ' ↦ q(ζ, φ, φ')` for
`0 < ζ`. -/
theorem siPhiPrimeUpdate_eq_iff_min (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ) (φ φ' : Fin sys.N → ℂ) :
    siPenalizedCostQ sys H ψOpt ζ φ φ' =
        siPenalizedCostQ sys H ψOpt ζ φ (siPhiPrimeUpdate sys H ψOpt ζ φ) ↔
      φ' = siPhiPrimeUpdate sys H ψOpt ζ φ := by
  constructor
  · intro heq
    by_contra hne
    have hdiff : φ' - siPhiPrimeUpdate sys H ψOpt ζ φ ≠ 0 := sub_ne_zero.mpr hne
    have hpos := posDef_re_dotProduct_mulVec_pos (siPhiPrimeMatrix_posDef sys H hζ φ) hdiff
    have hsub := siPenalizedCostQ_sub_siPhiPrimeUpdate sys H ψOpt hζ φ φ'
    linarith
  · rintro rfl
    rfl

/-- Strict inequality `q(ζ, φ, φ'*) < q(ζ, φ, φ')` for any `φ' ≠ φ'*` when `0 < ζ`. -/
theorem siPhiPrimeUpdate_lt_of_ne (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ) {φ φ' : Fin sys.N → ℂ}
    (hne : φ' ≠ siPhiPrimeUpdate sys H ψOpt ζ φ) :
    siPenalizedCostQ sys H ψOpt ζ φ (siPhiPrimeUpdate sys H ψOpt ζ φ) <
      siPenalizedCostQ sys H ψOpt ζ φ φ' := by
  have hpos := posDef_re_dotProduct_mulVec_pos (siPhiPrimeMatrix_posDef sys H hζ φ)
    (sub_ne_zero.mpr hne)
  have hsub := siPenalizedCostQ_sub_siPhiPrimeUpdate sys H ψOpt hζ φ φ'
  linarith

/-- One alternating step of Algorithm 2 (`φ ↦ φ_new`, then `φ' ↦ φ'_new`) monotonically
decreases `q(ζ, φ, φ')` for `0 < ζ`. -/
theorem si_alternating_update_mono (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ) (φ φ' : Fin sys.N → ℂ) :
    let φNew := siPhiUpdate sys H ψOpt ζ φ'
    let φPrimeNew := siPhiPrimeUpdate sys H ψOpt ζ φNew
    siPenalizedCostQ sys H ψOpt ζ φNew φPrimeNew ≤ siPenalizedCostQ sys H ψOpt ζ φ φ' :=
  (siPhiPrimeUpdate_isMin sys H ψOpt hζ (siPhiUpdate sys H ψOpt ζ φ') φ').trans
    (siPhiUpdate_isMin sys H ψOpt hζ φ φ')

end Papers.arxiv_2103_15154
