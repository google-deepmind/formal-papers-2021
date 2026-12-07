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

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2103_15154.FractionalReformulation
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Transmit Beamforming Subproblem `(P_2)`

Formalizes Section IV-B.3 of the active RIS joint beamforming and reflect precoding scheme:
stacked vector transformations (`stackVec`, `unstackVec`), the stacked QCQP `(P_2)` data
(`p2VecB`, `p2MatA`, `p2MatXi`, `p2MaxPower`, `p2SystemMatrix`, `p2OptW`), PSD/PD guarantees,
quadratic-form equivalence with `fpSumRate`, and KKT global optimality of `p2OptW`.

## Main declarations

* `stackVec`, `unstackVec`, `stackVec_unstackVec`, `unstackVec_stackVec`
* `p2VecB`, `p2MatA`, `p2MatXi`, `p2MaxPower`, `p2SystemMatrix`, `p2OptW`
* `p2MatA_posSemidef`, `p2MatXi_posSemidef`, `bsPower_eq_re_dotProduct`,
  `risPower_eq_re_dotProduct_add`, `risPower_le_iff_p2MaxPower`, `fpSumRate_eq_p2Obj_add`
* `p2SystemMatrix_posDef`, `p2SystemMatrix_mulVec_p2OptW`, `p2_kkt_optimal`, `p2OptW_kkt_optimal`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section IV-B.3: stacked QCQP `(P_2)` definitions Eqs. (16a)-(16c),
  problem Eq. (17), and closed-form update Eq. (18).

## Formalization Notes

* **Eq. (16a)**: minor printed index typo writing `b_N^T` for `b_K^T`;
  `p2VecB` stacks `b_k` over `k : Fin sys.K`.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Kronecker

namespace Papers.arxiv_2103_15154

/-- Stacks per-user beamforming vectors `Fin K → Fin M → ℂ` into a single vector on
`Fin K × Fin M`. -/
def stackVec {K M : ℕ} (w : Fin K → Fin M → ℂ) : Fin K × Fin M → ℂ :=
  fun p ↦ w p.1 p.2

lemma stackVec_def {K M : ℕ} :
    stackVec (K := K) (M := M) = fun w p ↦ w p.1 p.2 := by rfl

@[simp] lemma stackVec_apply {K M : ℕ} (w : Fin K → Fin M → ℂ) (p : Fin K × Fin M) :
    stackVec w p = w p.1 p.2 := by rfl

/-- Unstacks a vector on `Fin K × Fin M` into per-user beamforming vectors `Fin K → Fin M → ℂ`. -/
def unstackVec {K M : ℕ} (v : Fin K × Fin M → ℂ) : Fin K → Fin M → ℂ :=
  fun k m ↦ v (k, m)

lemma unstackVec_def {K M : ℕ} :
    unstackVec (K := K) (M := M) = fun v k m ↦ v (k, m) := by rfl

@[simp] lemma unstackVec_apply {K M : ℕ} (v : Fin K × Fin M → ℂ) (k : Fin K) (m : Fin M) :
    unstackVec v k m = v (k, m) := by rfl

@[simp] lemma stackVec_unstackVec {K M : ℕ} (v : Fin K × Fin M → ℂ) :
    stackVec (unstackVec v) = v := by
  funext p
  rfl

@[simp] lemma unstackVec_stackVec {K M : ℕ} (w : Fin K → Fin M → ℂ) :
    unstackVec (stackVec w) = w := by
  funext k m
  rfl

private lemma real_smul_matrix {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    (r : ℂ) • M = r • M := by
  ext i j
  simp [Complex.real_smul]

private lemma dotProduct_stackVec {K M : ℕ} (u v : Fin K → Fin M → ℂ) :
    star (stackVec u) ⬝ᵥ stackVec v = ∑ k, star (u k) ⬝ᵥ v k := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, stackVec_apply]

private lemma one_kronecker_mulVec_stackVec {K M : ℕ} (B : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) :
    ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ B) *ᵥ stackVec w = stackVec (fun k ↦ B *ᵥ w k) := by
  funext p
  rcases p with ⟨k, m⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    stackVec_apply]
  rw [Finset.sum_eq_single k]
  · simp [Matrix.one_apply_eq]
  · intro k' _ hk'
    simp [Matrix.one_apply_ne hk'.symm]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Stacked target vector `b = [b_1^T, ..., b_K^T]^T` with `b_k = √(1 + ρ_k) ϖ_k h̄_k`. -/
def p2VecB (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) : Fin sys.K × Fin sys.M → ℂ :=
  stackVec fun k ↦ ((Real.sqrt (1 + rho k) : ℂ) * varpi k) • equivChannel sys Ψ k

lemma p2VecB_def (sys : ActiveRISSystem) :
    p2VecB sys =
      fun Ψ rho varpi ↦
        stackVec fun k ↦ ((Real.sqrt (1 + rho k) : ℂ) * varpi k) • equivChannel sys Ψ k := by
  rfl

@[simp] lemma p2VecB_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    p2VecB sys Ψ rho varpi =
      stackVec fun k ↦ ((Real.sqrt (1 + rho k) : ℂ) * varpi k) • equivChannel sys Ψ k := by rfl

/-- Block-diagonal Hermitian matrix `A = I_K ⊗ ∑_k |ϖ_k|^2 h̄_k h̄_k^H` of `(P_2)`. -/
def p2MatA (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (varpi : Fin sys.K → ℂ) : Matrix (Fin sys.K × Fin sys.M) (Fin sys.K × Fin sys.M) ℂ :=
  (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) ⊗ₖ
    ∑ k, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) •
      Matrix.vecMulVec (equivChannel sys Ψ k) (star (equivChannel sys Ψ k))

lemma p2MatA_def (sys : ActiveRISSystem) :
    p2MatA sys =
      fun Ψ varpi ↦
        (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) ⊗ₖ
          ∑ k, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (equivChannel sys Ψ k) (star (equivChannel sys Ψ k)) := by rfl

@[simp] lemma p2MatA_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (varpi : Fin sys.K → ℂ) :
    p2MatA sys Ψ varpi =
      (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) ⊗ₖ
        ∑ k, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (equivChannel sys Ψ k) (star (equivChannel sys Ψ k)) := by rfl

/-- Block-diagonal Hermitian RIS power constraint matrix `Ξ = I_K ⊗ (G^H Ψ^H Ψ G)` of
`(P_2)`. -/
def p2MatXi (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) :
    Matrix (Fin sys.K × Fin sys.M) (Fin sys.K × Fin sys.M) ℂ :=
  (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) ⊗ₖ (sys.Gᴴ * Ψᴴ * Ψ * sys.G)

lemma p2MatXi_def (sys : ActiveRISSystem) :
    p2MatXi sys =
      fun Ψ ↦ (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) ⊗ₖ (sys.Gᴴ * Ψᴴ * Ψ * sys.G) := by rfl

@[simp] lemma p2MatXi_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) :
    p2MatXi sys Ψ = (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) ⊗ₖ (sys.Gᴴ * Ψᴴ * Ψ * sys.G) := by
  rfl

/-- Effective RIS signal power budget `P_m^max = P_A^max - ||Ψ||_F^2 σ_v^2`. -/
def p2MaxPower (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) : ℝ :=
  sys.pAMax - frobNormSq Ψ * sys.σvsq

lemma p2MaxPower_def (sys : ActiveRISSystem) :
    p2MaxPower sys = fun Ψ ↦ sys.pAMax - frobNormSq Ψ * sys.σvsq := by rfl

@[simp] lemma p2MaxPower_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) :
    p2MaxPower sys Ψ = sys.pAMax - frobNormSq Ψ * sys.σvsq := by rfl

/-- KKT system matrix `A + λ₁ I_{KM} + λ₂ Ξ` for subproblem `(P_2)`. -/
def p2SystemMatrix (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (varpi : Fin sys.K → ℂ) (lam1 lam2 : ℝ) :
    Matrix (Fin sys.K × Fin sys.M) (Fin sys.K × Fin sys.M) ℂ :=
  p2MatA sys Ψ varpi +
    (lam1 : ℂ) • (1 : Matrix (Fin sys.K × Fin sys.M) (Fin sys.K × Fin sys.M) ℂ) +
    (lam2 : ℂ) • p2MatXi sys Ψ

lemma p2SystemMatrix_def (sys : ActiveRISSystem) :
    p2SystemMatrix sys =
      fun Ψ varpi (lam1 lam2 : ℝ) ↦
        p2MatA sys Ψ varpi +
          (lam1 : ℂ) • (1 : Matrix (Fin sys.K × Fin sys.M) (Fin sys.K × Fin sys.M) ℂ) +
          (lam2 : ℂ) • p2MatXi sys Ψ := by rfl

@[simp] lemma p2SystemMatrix_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (varpi : Fin sys.K → ℂ) (lam1 lam2 : ℝ) :
    p2SystemMatrix sys Ψ varpi lam1 lam2 =
      p2MatA sys Ψ varpi +
        (lam1 : ℂ) • (1 : Matrix (Fin sys.K × Fin sys.M) (Fin sys.K × Fin sys.M) ℂ) +
        (lam2 : ℂ) • p2MatXi sys Ψ := by rfl

/-- Closed-form beamforming update `w^opt = (A + λ₁ I_{KM} + λ₂ Ξ)^{-1} b`, unstacked back into
`Fin sys.K → Fin sys.M → ℂ`. -/
def p2OptW (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) (lam1 lam2 : ℝ) :
    Fin sys.K → Fin sys.M → ℂ :=
  unstackVec ((p2SystemMatrix sys Ψ varpi lam1 lam2)⁻¹ *ᵥ p2VecB sys Ψ rho varpi)

lemma p2OptW_def (sys : ActiveRISSystem) :
    p2OptW sys =
      fun Ψ rho varpi lam1 lam2 ↦
        unstackVec ((p2SystemMatrix sys Ψ varpi lam1 lam2)⁻¹ *ᵥ p2VecB sys Ψ rho varpi) := by
  rfl

@[simp] lemma p2OptW_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) (lam1 lam2 : ℝ) :
    p2OptW sys Ψ rho varpi lam1 lam2 =
      unstackVec ((p2SystemMatrix sys Ψ varpi lam1 lam2)⁻¹ *ᵥ p2VecB sys Ψ rho varpi) := by
  rfl

/-- `p2MatA` is Hermitian positive semidefinite. -/
theorem p2MatA_posSemidef (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (varpi : Fin sys.K → ℂ) : (p2MatA sys Ψ varpi).PosSemidef := by
  rw [p2MatA_apply]
  refine Matrix.PosSemidef.one.kronecker (Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_)
  rw [real_smul_matrix]
  exact (Matrix.posSemidef_vecMulVec_self_star (equivChannel sys Ψ k)).smul (sq_nonneg ‖varpi k‖)

/-- `p2MatXi` is Hermitian positive semidefinite. -/
theorem p2MatXi_posSemidef (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) :
    (p2MatXi sys Ψ).PosSemidef := by
  rw [p2MatXi_apply]
  have hinner : (sys.Gᴴ * Ψᴴ * Ψ * sys.G).PosSemidef := by
    have hEq : sys.Gᴴ * Ψᴴ * Ψ * sys.G = (Ψ * sys.G)ᴴ * (Ψ * sys.G) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self (Ψ * sys.G)
  exact Matrix.PosSemidef.one.kronecker hinner

/-- BS transmit power `bsPower sys w` equals `(star (stackVec w) ⬝ᵥ stackVec w).re`. -/
theorem bsPower_eq_re_dotProduct (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ) :
    bsPower sys w = (star (stackVec w) ⬝ᵥ stackVec w).re := by
  rw [bsPower_apply, dotProduct_stackVec, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact vecNormSq_eq_re_dotProduct (w k)

/-- Active RIS reflect power `risPower sys Ψ w` equals
`(star (stackVec w) ⬝ᵥ (p2MatXi sys Ψ *ᵥ stackVec w)).re + ‖Ψ‖_F^2 σ_v^2`. -/
theorem risPower_eq_re_dotProduct_add (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ) :
    risPower sys Ψ w =
      (star (stackVec w) ⬝ᵥ (p2MatXi sys Ψ *ᵥ stackVec w)).re + frobNormSq Ψ * sys.σvsq := by
  rw [risPower_apply, p2MatXi_apply]
  congr 1
  have hEq : sys.Gᴴ * Ψᴴ * Ψ * sys.G = (Ψ * sys.G)ᴴ * (Ψ * sys.G) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hEq, one_kronecker_mulVec_stackVec, dotProduct_stackVec, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmv : Ψ *ᵥ (sys.G *ᵥ w k) = (Ψ * sys.G) *ᵥ w k := Matrix.mulVec_mulVec _ _ _
  have hmv2 : ((Ψ * sys.G)ᴴ * (Ψ * sys.G)) *ᵥ w k =
      (Ψ * sys.G)ᴴ *ᵥ ((Ψ * sys.G) *ᵥ w k) := (Matrix.mulVec_mulVec _ _ _).symm
  rw [vecNormSq_eq_re_dotProduct, hmv, hmv2, Matrix.dotProduct_mulVec (star (w k)),
    ← Matrix.star_mulVec]

/-- Equivalence between the RIS power constraint `risPower sys Ψ w ≤ P_A^max` and `C_2` of `(P_2)`.
-/
theorem risPower_le_iff_p2MaxPower (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ) :
    risPower sys Ψ w ≤ sys.pAMax ↔
      (star (stackVec w) ⬝ᵥ (p2MatXi sys Ψ *ᵥ stackVec w)).re ≤ p2MaxPower sys Ψ := by
  rw [risPower_eq_re_dotProduct_add, p2MaxPower_apply]
  constructor <;> intro h <;> linarith

private lemma re_dotProduct_vecMulVec_self_star {m : ℕ} (a x : Fin m → ℂ) :
    (star x ⬝ᵥ (Matrix.vecMulVec a (star a) *ᵥ x)).re = ‖star a ⬝ᵥ x‖ ^ 2 := by
  have hmv : Matrix.vecMulVec a (star a) *ᵥ x = (star a ⬝ᵥ x) • a := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hdp : star x ⬝ᵥ ((star a ⬝ᵥ x) • a) = (star a ⬝ᵥ x) * (star x ⬝ᵥ a) := by
    rw [dotProduct_smul, smul_eq_mul]
  have hconj : star x ⬝ᵥ a = star (star a ⬝ᵥ x) := by rw [Matrix.star_dotProduct]
  rw [hmv, hdp, hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- Exact additive equivalence between `fpSumRate` and `hermitianQuadraticObj` for `(P_2)`. -/
theorem fpSumRate_eq_p2Obj_add (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    fpSumRate sys Ψ w rho varpi =
      Optimization.hermitianQuadraticObj (p2MatA sys Ψ varpi) (p2VecB sys Ψ rho varpi)
          (stackVec w) +
        ∑ k, (Real.log (1 + rho k) - rho k -
          ‖varpi k‖ ^ 2 * (vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq)) := by
  have hlin :
      (star (p2VecB sys Ψ rho varpi) ⬝ᵥ stackVec w).re =
        ∑ k, Real.sqrt (1 + rho k) *
          (star (varpi k) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)).re := by
    rw [p2VecB_apply, dotProduct_stackVec, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hstar :
        star (((Real.sqrt (1 + rho k) : ℂ) * varpi k) • equivChannel sys Ψ k) =
          ((Real.sqrt (1 + rho k) : ℂ) * star (varpi k)) • star (equivChannel sys Ψ k) := by
      simp [star_smul]
    rw [hstar, smul_dotProduct, smul_eq_mul, mul_assoc, Complex.re_ofReal_mul]
  have hquad :
      (star (stackVec w) ⬝ᵥ (p2MatA sys Ψ varpi *ᵥ stackVec w)).re =
        ∑ k, ‖varpi k‖ ^ 2 * ∑ j, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 := by
    rw [p2MatA_apply, one_kronecker_mulVec_stackVec, dotProduct_stackVec, Complex.re_sum]
    simp_rw [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, re_dotProduct_vecMulVec_self_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [Optimization.hermitianQuadraticObj_apply, hlin, hquad, fpSumRate_apply]
  have hterm (k : Fin sys.K) :
      Real.log (1 + rho k) - rho k + fpInnerG sys Ψ w k (rho k) (varpi k) =
        2 * (Real.sqrt (1 + rho k) *
          (star (varpi k) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)).re) -
          ‖varpi k‖ ^ 2 * ∑ j, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
          (Real.log (1 + rho k) - rho k -
            ‖varpi k‖ ^ 2 * (vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq)) := by
    rw [fpInnerG_apply]
    ring
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.mul_sum]

/-- For `0 < lam1` and `0 ≤ lam2`, the KKT system matrix `A + λ₁ I_{KM} + λ₂ Ξ` of `(P_2)` is
strictly positive definite. -/
theorem p2SystemMatrix_posDef (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (varpi : Fin sys.K → ℂ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) :
    (p2SystemMatrix sys Ψ varpi lam1 lam2).PosDef := by
  have hxi : ((lam2 : ℂ) • p2MatXi sys Ψ).PosSemidef := by
    rw [real_smul_matrix]
    exact (p2MatXi_posSemidef sys Ψ).smul hlam2
  have hpsd : (p2MatA sys Ψ varpi + (lam2 : ℂ) • p2MatXi sys Ψ).PosSemidef :=
    (p2MatA_posSemidef sys Ψ varpi).add hxi
  rw [p2SystemMatrix_apply, add_right_comm]
  exact Optimization.posDef_add_pos_smul_one hpsd hlam1

/-- Stationarity identity `(A + λ₁ I_{KM} + λ₂ Ξ) w^opt = b` for `0 < lam1` and `0 ≤ lam2`. -/
theorem p2SystemMatrix_mulVec_p2OptW (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) :
    p2SystemMatrix sys Ψ varpi lam1 lam2 *ᵥ stackVec (p2OptW sys Ψ rho varpi lam1 lam2) =
      p2VecB sys Ψ rho varpi := by
  have hpd := p2SystemMatrix_posDef sys Ψ varpi hlam1 hlam2
  have hdet : IsUnit (p2SystemMatrix sys Ψ varpi lam1 lam2).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  rw [p2OptW_apply, stackVec_unstackVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- KKT global optimality for `(P_2)` and `w ↦ fpSumRate sys Ψ w rho varpi` over all feasible
beamformers `w`. -/
theorem p2_kkt_optimal (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) {w₀ : Fin sys.K → Fin sys.M → ℂ}
    (hfeas : IsFeasible sys Ψ w₀) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hstat : p2SystemMatrix sys Ψ varpi lam1 lam2 *ᵥ stackVec w₀ = p2VecB sys Ψ rho varpi)
    (hcs₁ : lam1 * (bsPower sys w₀ - sys.pBsMax) = 0)
    (hcs₂ : lam2 * (risPower sys Ψ w₀ - sys.pAMax) = 0) :
    IsFeasible sys Ψ w₀ ∧
      IsMaxOn (fun w ↦ Optimization.hermitianQuadraticObj (p2MatA sys Ψ varpi)
          (p2VecB sys Ψ rho varpi) (stackVec w))
          {w | IsFeasible sys Ψ w} w₀ ∧
        IsMaxOn (fun w ↦ fpSumRate sys Ψ w rho varpi) {w | IsFeasible sys Ψ w} w₀ := by
  have hcs₁' : lam1 * ((star (stackVec w₀) ⬝ᵥ stackVec w₀).re - sys.pBsMax) = 0 := by
    rwa [← bsPower_eq_re_dotProduct]
  have hcs₂' :
      lam2 * ((star (stackVec w₀) ⬝ᵥ (p2MatXi sys Ψ *ᵥ stackVec w₀)).re -
        p2MaxPower sys Ψ) = 0 := by
    have hsub :
        (star (stackVec w₀) ⬝ᵥ (p2MatXi sys Ψ *ᵥ stackVec w₀)).re - p2MaxPower sys Ψ =
          risPower sys Ψ w₀ - sys.pAMax := by
      rw [risPower_eq_re_dotProduct_add, p2MaxPower_apply]
      ring
    rwa [hsub]
  have hmaxP2 :
      IsMaxOn (fun w ↦ Optimization.hermitianQuadraticObj (p2MatA sys Ψ varpi)
          (p2VecB sys Ψ rho varpi) (stackVec w))
        {w | IsFeasible sys Ψ w} w₀ := by
    intro w hw
    dsimp only
    rcases (isFeasible_iff sys Ψ w).mp hw with ⟨hbs, hris⟩
    rw [bsPower_eq_re_dotProduct] at hbs
    rw [risPower_le_iff_p2MaxPower] at hris
    exact Optimization.hermitianQuadraticObj_le_of_kkt (p2MatA_posSemidef sys Ψ varpi)
      (p2MatXi_posSemidef sys Ψ) hlam1 hlam2 hstat hcs₁' hcs₂' hbs hris
  refine ⟨hfeas, hmaxP2, fun w hw ↦ ?_⟩
  change fpSumRate sys Ψ w rho varpi ≤ fpSumRate sys Ψ w₀ rho varpi
  have hmax_le := hmaxP2 hw
  change Optimization.hermitianQuadraticObj (p2MatA sys Ψ varpi) (p2VecB sys Ψ rho varpi)
      (stackVec w) ≤
    Optimization.hermitianQuadraticObj (p2MatA sys Ψ varpi) (p2VecB sys Ψ rho varpi)
      (stackVec w₀) at hmax_le
  rw [fpSumRate_eq_p2Obj_add, fpSumRate_eq_p2Obj_add]
  linarith

/-- Closed-form `p2OptW` globally optimizes `(P_2)` and `w ↦ fpSumRate sys Ψ w rho varpi` when
`0 < lam1`, `0 ≤ lam2`, `C₂` holds, and complementary slackness holds (`C₁` follows from `0 < lam1`
and `hcs₁`). -/
theorem p2OptW_kkt_optimal (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2)
    (hris : risPower sys Ψ (p2OptW sys Ψ rho varpi lam1 lam2) ≤ sys.pAMax)
    (hcs₁ : lam1 * (bsPower sys (p2OptW sys Ψ rho varpi lam1 lam2) - sys.pBsMax) = 0)
    (hcs₂ : lam2 * (risPower sys Ψ (p2OptW sys Ψ rho varpi lam1 lam2) - sys.pAMax) = 0) :
    IsFeasible sys Ψ (p2OptW sys Ψ rho varpi lam1 lam2) ∧
      IsMaxOn (fun w ↦ Optimization.hermitianQuadraticObj (p2MatA sys Ψ varpi)
          (p2VecB sys Ψ rho varpi) (stackVec w))
          {w | IsFeasible sys Ψ w} (p2OptW sys Ψ rho varpi lam1 lam2) ∧
        IsMaxOn (fun w ↦ fpSumRate sys Ψ w rho varpi) {w | IsFeasible sys Ψ w}
          (p2OptW sys Ψ rho varpi lam1 lam2) := by
  have hbs_eq : bsPower sys (p2OptW sys Ψ rho varpi lam1 lam2) = sys.pBsMax := by
    have hsub : bsPower sys (p2OptW sys Ψ rho varpi lam1 lam2) - sys.pBsMax = 0 :=
      (mul_eq_zero.mp hcs₁).resolve_left hlam1.ne'
    linarith
  have hfeas : IsFeasible sys Ψ (p2OptW sys Ψ rho varpi lam1 lam2) :=
    (isFeasible_iff sys Ψ _).mpr ⟨hbs_eq.le, hris⟩
  exact p2_kkt_optimal sys Ψ rho varpi hfeas hlam1.le hlam2
    (p2SystemMatrix_mulVec_p2OptW sys Ψ rho varpi hlam1 hlam2) hcs₁ hcs₂

end Papers.arxiv_2103_15154
