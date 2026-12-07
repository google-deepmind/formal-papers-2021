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

public import Papers.arxiv_2109_10880.SymmetricGauge
public import Papers.arxiv_2109_10880.TProdSpectral

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.SchattenNorm
import PaperLib.LinearAlgebra.Matrix.BlockCyclicBand
import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# T-Product Tensor Functional Calculus and Determinant Identities

Functional calculus API for third-order T-product tensors over `ℝ` and `ℂ`:

1. **Block-circulant closure**: cyclic block-shift permutation matrix `S` and conjugation
   `StarAlgEquiv`, proving `Matrix.IsBlockCirculant` closure under `NormedSpace.exp`, `cfc f`,
   `CFC.sqrt`, `CFC.abs`, real powers `A ^ q`, and inverses `A⁻¹`.
2. **Tensor functional calculus**: `tPow`, `tExp`, `tCfc`, `tLog`, `tRpow`, `tAbs`, `tCpow`,
   `tCpowReal` with `bcirc_*`, `toComplex_*`, Hermitian/TPSD/TPD/unitary preservation, eigenvalue
   mapping (`tEigVec_tExp`, `tEigVec_tCfc_eq_decSort_comp`, `tEigVec_tCfc_of_monotone`), and
   `tDet_tAbs_prod_tCpow` (`det |∏ C_i^{1 + i t}| = ∏ det C_i`).

## Source correspondence (`arXiv:2109.10880v2`)
* `\label{eq:113}`: `tDet_tAbs_prod_tCpow`.
* `\label{eq:109}`, `\label{eq:111-2}`: `tExp`, `tCfc`, `tLog`, `tRpow`,
  `tAbs`, `tCpow`, `tCpowReal`, `isUnitary_tCpow_mul_I`, `tCpow_ofReal`.
-/

public section
noncomputable section

open Complex Finset Function Matrix
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder

namespace Papers.arxiv_2109_10880

/-! ### 1. Cyclic Block-Shift Automorphism and Block-Circulant Functional Calculus Closure -/

section BlockCirculantClosure
variable {p m : ℕ} {𝕜 : Type*}

private def shiftMat (p m : ℕ) [NeZero p] (𝕜 : Type*) [DecidableEq (Fin p)] [DecidableEq (Fin m)]
    [Zero 𝕜] [One 𝕜] : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜 :=
  Matrix.of fun ia jb ↦ if ia.1 + 1 = jb.1 ∧ ia.2 = jb.2 then 1 else 0

private lemma shiftMat_conjTranspose_mul_self [NeZero p] [DecidableEq (Fin p)]
    [DecidableEq (Fin m)] [CommRing 𝕜] [StarRing 𝕜] :
    (shiftMat p m 𝕜)ᴴ * shiftMat p m 𝕜 = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftMat, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (i - 1)]
  · rw [Finset.sum_eq_single a]
    · by_cases h1 : i = j <;> by_cases h2 : a = b <;> simp [h1, h2]
    · intro c _ hc; by_cases hij : i = j <;> simp [hij, hc]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro r _ hr
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hr' : r + 1 ≠ i := fun h ↦ hr (by rw [← h, add_sub_cancel_right])
    simp [hr']
  · intro hi; exact absurd (Finset.mem_univ _) hi

private lemma shiftMat_mul_conjTranspose_self [NeZero p] [DecidableEq (Fin p)]
    [DecidableEq (Fin m)] [CommRing 𝕜] [StarRing 𝕜] :
    shiftMat p m 𝕜 * (shiftMat p m 𝕜)ᴴ = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftMat, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (i + 1)]
  · rw [Finset.sum_eq_single a]
    · have heq : j + 1 = i + 1 ↔ i = j :=
        ⟨fun h ↦ (add_right_cancel h).symm, fun h ↦ by subst h; rfl⟩
      by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab, heq, eq_comm]
    · intro c _ hc; simp [hc.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro r _ hr
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [hr.symm]
  · intro hi; exact absurd (Finset.mem_univ _) hi

private lemma shiftMat_mul_mul_conjTranspose_apply [NeZero p] [DecidableEq (Fin p)]
    [DecidableEq (Fin m)] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) (i j : Fin p) (a b : Fin m) :
    (shiftMat p m 𝕜 * M * (shiftMat p m 𝕜)ᴴ) (i, a) (j, b) = M (i + 1, a) (j + 1, b) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftMat, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (j + 1)]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single (i + 1)]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hc; simp [hc.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro r _ hr
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp [hr.symm]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    · intro d _ hd; simp [hd.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro s _ hs
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    simp [hs.symm]
  · intro hj; exact absurd (Finset.mem_univ _) hj

private def shiftUnitary [NeZero p] [DecidableEq (Fin p)] [DecidableEq (Fin m)]
    (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] :
    Matrix.unitaryGroup (Fin p × Fin m) 𝕜 :=
  ⟨shiftMat p m 𝕜, shiftMat_conjTranspose_mul_self, shiftMat_mul_conjTranspose_self⟩

private def shiftConjStarAlgAut (p m : ℕ) [NeZero p] (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜 ≃⋆ₐ[𝕜]
      Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜 :=
  Unitary.conjStarAlgAut 𝕜 _ (shiftUnitary 𝕜)

private lemma shiftConjStarAlgAut_apply [NeZero p] [RCLike 𝕜]
    (M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) :
    shiftConjStarAlgAut p m 𝕜 M = shiftMat p m 𝕜 * M * (shiftMat p m 𝕜)ᴴ := rfl

private lemma continuous_shiftConjStarAlgAut [NeZero p] [RCLike 𝕜] :
    Continuous (shiftConjStarAlgAut p m 𝕜) := by
  simp only [funext (shiftConjStarAlgAut_apply (p := p) (m := m) (𝕜 := 𝕜))]
  exact (continuous_const.mul continuous_id).mul continuous_const

private lemma isBlockCirculant_iff_shiftConj_eq [NeZero p] [RCLike 𝕜]
    (M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) :
    Matrix.IsBlockCirculant M ↔ shiftConjStarAlgAut p m 𝕜 M = M := by
  rw [Matrix.isBlockCirculant_iff]
  constructor
  · intro h; ext ⟨i, a⟩ ⟨j, b⟩
    rw [shiftConjStarAlgAut_apply, shiftMat_mul_mul_conjTranspose_apply]; exact h i j 1 a b
  · intro h i j k a b
    have hstep : ∀ i' j', M (i' + 1, a) (j' + 1, b) = M (i', a) (j', b) := fun i' j' ↦ by
      have := congr_fun (congr_fun h (i', a)) (j', b)
      rwa [shiftConjStarAlgAut_apply, shiftMat_mul_mul_conjTranspose_apply] at this
    have hnat : ∀ (n : ℕ) (i' j' : Fin p),
        M (i' + Fin.ofNat p n, a) (j' + Fin.ofNat p n, b) = M (i', a) (j', b) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          intro i' j'
          have hsucc : Fin.ofNat p (n + 1) = Fin.ofNat p n + 1 := by
            ext; simp [Fin.val_add]
          rw [hsucc, ← add_assoc, ← add_assoc, hstep, ih]
    have hof : Fin.ofNat p k.val = k := by ext; simp
    simpa [hof] using hnat k.val i j

private lemma isBlockCirculant_exp [NeZero p] [RCLike 𝕜]
    {M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜} (hM : Matrix.IsBlockCirculant M) :
    Matrix.IsBlockCirculant (NormedSpace.exp M) := by
  rw [isBlockCirculant_iff_shiftConj_eq] at hM ⊢
  have hu : IsUnit (shiftMat p m 𝕜) :=
    Unitary.isUnit_coe (U := shiftUnitary 𝕜)
  have hinv : (shiftMat p m 𝕜)⁻¹ = (shiftMat p m 𝕜)ᴴ := by
    rw [Matrix.inv_eq_left_inv shiftMat_conjTranspose_mul_self]
  rw [shiftConjStarAlgAut_apply, ← hinv, ← Matrix.exp_conj _ _ hu, hinv,
    ← shiftConjStarAlgAut_apply, hM]

private lemma isBlockCirculant_cfc [NeZero p] [RCLike 𝕜] (f : ℝ → ℝ)
    {M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜} (hM : Matrix.IsBlockCirculant M)
    (hHerm : M.IsHermitian) : Matrix.IsBlockCirculant (cfc f M) := by
  rw [isBlockCirculant_iff_shiftConj_eq] at hM ⊢
  have hcomm : M * shiftMat p m 𝕜 = shiftMat p m 𝕜 * M := by
    have h1 := congrArg (· * shiftMat p m 𝕜) hM
    dsimp only [shiftConjStarAlgAut_apply] at h1
    simpa [Matrix.mul_assoc, shiftMat_conjTranspose_mul_self] using h1.symm
  have hcfc := hHerm.cfc_mul_eq_mul_cfc hHerm hcomm f
  calc shiftMat p m 𝕜 * cfc f M * (shiftMat p m 𝕜)ᴴ
      = cfc f M * (shiftMat p m 𝕜 * (shiftMat p m 𝕜)ᴴ) := by rw [← hcfc, Matrix.mul_assoc]
    _ = cfc f M := by rw [shiftMat_mul_conjTranspose_self, Matrix.mul_one]

private lemma cfc_real_sqrt_eq_sqrt [RCLike 𝕜]
    {M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜} (hpsd : M.PosSemidef) :
    CFC.sqrt M = cfc Real.sqrt M := by
  have hnonneg : ∀ x ∈ spectrum ℝ M, 0 ≤ Real.sqrt x := fun x _ ↦ Real.sqrt_nonneg x
  have hsp : ∀ x ∈ spectrum ℝ M, 0 ≤ x := by
    intro x hx
    rw [hpsd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    exact hpsd.eigenvalues_nonneg i
  have hcfc_nonneg : (0 : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) ≤ cfc Real.sqrt M :=
    (Matrix.posSemidef_cfc_of_nonneg hnonneg).nonneg
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ M) :=
    (hpsd.isHermitian.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _).continuousOn _
  have hsq : cfc Real.sqrt M * cfc Real.sqrt M = M := by
    rw [← cfc_mul Real.sqrt Real.sqrt M hcont hcont]
    have hcongr : cfc (fun x ↦ Real.sqrt x * Real.sqrt x) M = cfc id M :=
      cfc_congr fun x hx ↦ Real.mul_self_sqrt (hsp x hx)
    rw [hcongr, cfc_id ℝ M (Matrix.isHermitian_iff_isSelfAdjoint.mp hpsd.isHermitian)]
  exact (CFC.sqrt_eq_iff M (cfc Real.sqrt M) hpsd.nonneg hcfc_nonneg).mpr hsq

private lemma isBlockCirculant_sqrt [NeZero p] [RCLike 𝕜]
    {M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜} (hM : Matrix.IsBlockCirculant M)
    (hpsd : M.PosSemidef) : Matrix.IsBlockCirculant (CFC.sqrt M) := by
  rw [cfc_real_sqrt_eq_sqrt hpsd]
  exact isBlockCirculant_cfc Real.sqrt hM hpsd.isHermitian

private lemma isBlockCirculant_abs [NeZero p] [RCLike 𝕜]
    {M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜} (hM : Matrix.IsBlockCirculant M) :
    Matrix.IsBlockCirculant (CFC.abs M) := by
  have hgram : Matrix.IsBlockCirculant (Mᴴ * M) := hM.conjTranspose.mul hM
  have heq : CFC.abs M = CFC.sqrt (Mᴴ * M) :=
    (CFC.sqrt_eq_iff (Mᴴ * M) (CFC.abs M)
      (Matrix.posSemidef_conjTranspose_mul_self M).nonneg (CFC.abs_nonneg M) |>.mpr
      (Matrix.abs_mul_self M)).symm
  rw [heq]
  exact isBlockCirculant_sqrt hgram (Matrix.posSemidef_conjTranspose_mul_self M)

private lemma isBlockCirculant_rpow [NeZero p] [RCLike 𝕜]
    {M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜} (hM : Matrix.IsBlockCirculant M)
    (hpsd : M.PosSemidef) (q : ℝ) : Matrix.IsBlockCirculant (M ^ q) := by
  rw [CFC.rpow_eq_cfc_real hpsd.nonneg]
  exact isBlockCirculant_cfc _ hM hpsd.isHermitian

private lemma isBlockCirculant_inv [NeZero p] [RCLike 𝕜]
    {M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜} (hM : Matrix.IsBlockCirculant M) :
    Matrix.IsBlockCirculant M⁻¹ := by
  by_cases hu : IsUnit M.det
  · rw [isBlockCirculant_iff_shiftConj_eq] at hM ⊢
    let φ := shiftConjStarAlgAut p m 𝕜
    have hmul : φ M⁻¹ * M = 1 := by
      calc φ M⁻¹ * M = φ M⁻¹ * φ M := by rw [hM]
        _ = φ (M⁻¹ * M) := (map_mul φ M⁻¹ M).symm
        _ = φ 1 := by rw [Matrix.nonsing_inv_mul M hu]
        _ = 1 := map_one φ
    exact (Matrix.inv_eq_left_inv hmul).symm
  · rw [Matrix.nonsing_inv_apply_not_isUnit M hu]
    exact Matrix.isBlockCirculant_zero

end BlockCirculantClosure

private lemma matrix_cfc_exp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : cfc Real.exp A = NormedSpace.exp A := by
  have h1 : (NormedSpace.exp A).IsHermitian := hA.exp
  have hpd := hA.posDef_exp
  have hcomp : cfc Real.exp (cfc Real.log (NormedSpace.exp A)) =
      cfc (Real.exp ∘ Real.log) (NormedSpace.exp A) := by
    refine (cfc_comp (R := ℝ) (p := IsSelfAdjoint) Real.exp Real.log (NormedSpace.exp A)
      (Matrix.isHermitian_iff_isSelfAdjoint.mp h1) ?_ ?_).symm
    · exact Continuous.continuousOn Real.continuous_exp
    · exact (hpd.isHermitian.spectrum_real_eq_range_eigenvalues ▸
        Set.finite_range _).continuousOn _
  rw [hA.cfc_log_exp] at hcomp
  rw [hcomp]
  have hid : cfc (Real.exp ∘ Real.log) (NormedSpace.exp A) =
      cfc (id : ℝ → ℝ) (NormedSpace.exp A) := by
    refine cfc_congr fun x hx ↦ ?_
    rw [hpd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    exact Real.exp_log (hpd.eigenvalues_pos i)
  rw [hid, cfc_id ℝ (NormedSpace.exp A) (Matrix.isHermitian_iff_isSelfAdjoint.mp h1)]

section ExpMapReal
open scoped Matrix.Norms.L2Operator

private lemma matrix_exp_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (NormedSpace.exp A).map Complex.ofReal = NormedSpace.exp (A.map Complex.ofReal) := by
  let instR : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  let instC : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal
      map_one' := by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      map_mul' := fun M N ↦ by ext i j; simp [Matrix.mul_apply]
      map_zero' := by ext i j; simp
      map_add' := fun M N ↦ by ext i j; simp }
  have hφ : Continuous φ :=
    continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_apply_apply i j)
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) φ hφ A
    ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι ℝ)).symm ▸ edist_lt_top _ _)

end ExpMapReal

section TensorFunctionalCalculus
variable {p m : ℕ}

/-- Natural-number T-product tensor power `C^n`. -/
def tPow [NeZero p] {R : Type*} [CommRing R] (C : Tensor3D (Fin m) (Fin m) p R) (n : ℕ) :
    Tensor3D (Fin m) (Fin m) p R :=
  bcircInv ((bcirc C) ^ n)

theorem tPow_def [NeZero p] {R : Type*} [CommRing R] (C : Tensor3D (Fin m) (Fin m) p R) (n : ℕ) :
    tPow C n = bcircInv ((bcirc C) ^ n) := by rw [tPow]

private lemma isBlockCirculant_pow {n : ℕ} {α : Type*} {R : Type*} [Fintype α] [DecidableEq α]
    [Semiring R] {A : Matrix (Fin n × α) (Fin n × α) R} (hA : Matrix.IsBlockCirculant A)
    (k : ℕ) : Matrix.IsBlockCirculant (A ^ k) := by
  induction k with
  | zero => simpa using (Matrix.isBlockCirculant_one (n := n) (α := α) (R := R))
  | succ k ih => simpa [pow_succ] using ih.mul hA

@[simp] theorem bcirc_tPow [NeZero p] {R : Type*} [CommRing R]
    (C : Tensor3D (Fin m) (Fin m) p R) (n : ℕ) : bcirc (tPow C n) = (bcirc C) ^ n := by
  rw [tPow_def]
  exact bcirc_bcircInv
    (isBlockCirculant_pow (bcirc_def C ▸ Matrix.isBlockCirculant_blockCirculant C) n)

@[simp] theorem tPow_zero [NeZero p] {R : Type*} [CommRing R]
    (C : Tensor3D (Fin m) (Fin m) p R) : tPow C 0 = tIdentity :=
  bcirc_injective (by simp)

@[simp] theorem tPow_succ [NeZero p] {R : Type*} [CommRing R]
    (C : Tensor3D (Fin m) (Fin m) p R) (n : ℕ) :
    tPow C (n + 1) = tProd (tPow C n) C :=
  bcirc_injective (by simp [pow_succ])

@[simp] theorem toComplex_tPow [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℝ) (n : ℕ) :
    toComplex (tPow C n) = tPow (toComplex C) n := by
  refine bcirc_injective ?_
  rw [bcirc_toComplex, bcirc_tPow, bcirc_tPow, bcirc_toComplex]
  change (bcirc C ^ n).map (Complex.ofRealHom) = ((bcirc C).map Complex.ofRealHom) ^ n
  exact Matrix.map_pow (bcirc C) Complex.ofRealHom n

/-- Tensor exponential `exp(C) = bcircInv (NormedSpace.exp (bcirc C))`. -/
def tExp [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    Tensor3D (Fin m) (Fin m) p 𝕜 :=
  bcircInv (NormedSpace.exp (bcirc C))

theorem tExp_def [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tExp C = bcircInv (NormedSpace.exp (bcirc C)) := by rw [tExp]

@[simp] theorem bcirc_tExp [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3D (Fin m) (Fin m) p 𝕜) : bcirc (tExp C) = NormedSpace.exp (bcirc C) := by
  rw [tExp_def]
  exact bcirc_bcircInv
    (isBlockCirculant_exp (bcirc_def C ▸ Matrix.isBlockCirculant_blockCirculant C))

@[simp] theorem toComplex_tExp [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℝ) :
    toComplex (tExp C) = tExp (toComplex C) := by
  refine bcirc_injective ?_
  rw [bcirc_toComplex, bcirc_tExp, bcirc_tExp, bcirc_toComplex]
  exact matrix_exp_map_ofReal (bcirc C)

theorem isHermitian_tExp [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) : IsHermitian (tExp C) := by
  rw [isHermitian_iff_bcirc, bcirc_tExp]
  exact hC.bcirc_isHermitian.exp

theorem isSymmetric_tExp [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) : IsSymmetric (tExp C) :=
  isHermitian_iff_isSymmetric.mp (isHermitian_tExp (isHermitian_iff_isSymmetric.mpr hC))

theorem isTPD_tExp [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) : IsTPD (tExp C) := by
  rw [isTPD_iff_bcirc_posDef, bcirc_tExp]
  exact hC.bcirc_isHermitian.posDef_exp

theorem tDet_tExp [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tDet (tExp C) = NormedSpace.exp (spectralTrace C) := by
  rw [tDet_def, bcirc_tExp, Matrix.det_exp, spectralTrace_def]

/-- Tensor continuous functional calculus `f(C) = bcircInv (cfc f (bcirc C))`. -/
def tCfc [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → ℝ) (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    Tensor3D (Fin m) (Fin m) p 𝕜 :=
  bcircInv (cfc f (bcirc C))

theorem tCfc_def [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → ℝ)
    (C : Tensor3D (Fin m) (Fin m) p 𝕜) : tCfc f C = bcircInv (cfc f (bcirc C)) := by rw [tCfc]

@[simp] theorem bcirc_tCfc [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → ℝ)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    bcirc (tCfc f C) = cfc f (bcirc C) := by
  rw [tCfc_def]
  exact bcirc_bcircInv (isBlockCirculant_cfc f
    (bcirc_def C ▸ Matrix.isBlockCirculant_blockCirculant C) hC.bcirc_isHermitian)

theorem isHermitian_tCfc [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → ℝ)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) : IsHermitian (tCfc f C) := by
  rw [isHermitian_iff_bcirc, bcirc_tCfc f hC]
  exact Matrix.isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.cfc)

theorem isSymmetric_tCfc [NeZero p] (f : ℝ → ℝ) {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) : IsSymmetric (tCfc f C) :=
  isHermitian_iff_isSymmetric.mp (isHermitian_tCfc f (isHermitian_iff_isSymmetric.mpr hC))

theorem toComplex_tCfc [NeZero p] (f : ℝ → ℝ) {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) : toComplex (tCfc f C) = tCfc f (toComplex C) := by
  have hM := isHermitian_bcirc_of_isSymmetric hC
  refine bcirc_injective ?_
  rw [bcirc_toComplex, bcirc_tCfc f (isHermitian_toComplex_iff.mpr hC),
    bcirc_tCfc f (isHermitian_iff_isSymmetric.mpr hC)]
  let φ : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ →⋆ₐ[ℝ]
      Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    { toFun := fun A ↦ A.map Complex.ofReal
      map_one' := by ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : (i, a) = (j, b) <;> simp [Matrix.one_apply, h]
      map_mul' := fun A B ↦ by ext i j; simp [Matrix.mul_apply]
      map_zero' := by ext i j; simp
      map_add' := fun A B ↦ by ext i j; simp
      commutes' := fun r ↦ by
        ext ⟨i, a⟩ ⟨j, b⟩
        by_cases h : (i, a) = (j, b) <;> simp [Algebra.algebraMap_eq_smul_one, h]
      map_star' := fun A ↦ by ext i j; simp }
  have hcont : ContinuousOn f (spectrum ℝ (bcirc C)) :=
    (hM.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _).continuousOn f
  have hφ : Continuous φ := by
    change Continuous (fun A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ ↦ A.map Complex.ofReal)
    exact continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_apply_apply i j)
  have hsa : IsSelfAdjoint (bcirc C) := Matrix.isHermitian_iff_isSelfAdjoint.mp hM
  have hmap := StarAlgHom.map_cfc (R := ℝ) (S := ℝ) φ f (bcirc C) hcont hφ hsa
    (Matrix.isHermitian_iff_isSelfAdjoint.mp (hM.map_algebraMap_real (𝕜 := ℂ)))
  simpa [φ, ← bcirc_toComplex] using hmap

theorem isTPSD_tCfc [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → ℝ)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C)
    (hf : ∀ x ∈ spectrum ℝ (bcirc C), 0 ≤ f x) : IsTPSD (tCfc f C) := by
  rw [isTPSD_iff_bcirc_posSemidef, bcirc_tCfc f hC]
  exact Matrix.posSemidef_cfc_of_nonneg hf

theorem isTPSD_tCfc_of_nonneg [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → ℝ)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C)
    (hf : ∀ x : ℝ, 0 ≤ f x) : IsTPSD (tCfc f C) :=
  isTPSD_tCfc f hC fun x _ ↦ hf x

theorem isTPSD_tCfc_of_isTPSD [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → ℝ)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C)
    (hf : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) : IsTPSD (tCfc f C) := by
  refine isTPSD_tCfc f ((isTPSD_def C).mp hC).1 fun x hx ↦ hf x ?_
  have hM := isTPSD_iff_bcirc_posSemidef.mp hC
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  exact hM.eigenvalues_nonneg i

theorem isTPD_tCfc [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → ℝ)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C)
    (hf : ∀ x ∈ spectrum ℝ (bcirc C), 0 < f x) : IsTPD (tCfc f C) := by
  rw [isTPD_iff_bcirc_posDef, bcirc_tCfc f hC]
  have hherm : (cfc f (bcirc C)).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
  refine hherm.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
  have hmem : hherm.eigenvalues i ∈ spectrum ℝ (cfc f (bcirc C)) := by
    rw [hherm.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
  have hsp := cfc_map_spectrum (R := ℝ) (A := Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜)
    (p := IsSelfAdjoint) (f := f) (a := bcirc C)
    (Matrix.isHermitian_iff_isSelfAdjoint.mp hC.bcirc_isHermitian)
    ((hC.bcirc_isHermitian.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _).continuousOn f)
  have hmem' : hherm.eigenvalues i ∈ f '' spectrum ℝ (bcirc C) := by
    rwa [← hsp]
  rcases hmem' with ⟨x, hx, hfx⟩
  exact hfx ▸ hf x hx

theorem tEigVec_tCfc_eq_decSort_comp [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → ℝ)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    (isHermitian_tCfc f hC).tEigVec = TauCeti.decSort (f ∘ hC.tEigVec) := by
  have hM := hC.bcirc_isHermitian
  have hMc := (isHermitian_tCfc f hC).bcirc_isHermitian
  let d : Fin (p * m) → ℝ := TauCeti.decSort (f ∘ hC.tEigVec)
  have hch : (bcirc (tCfc f C)).charpoly =
      (Matrix.diagonal fun idx : Fin (p * m) ↦ (d idx : 𝕜)).charpoly := by
    rw [bcirc_tCfc f hC, hM.charpoly_cfc_eq f, Matrix.charpoly_diagonal]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p × Fin m)))
    let e' : Fin (p * m) ≃ Fin (Fintype.card (Fin p × Fin m)) :=
      (Fin.castOrderIso (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])).toEquiv
    rw [← Equiv.prod_comp e]
    have hprod1 : (∏ x : Fin (Fintype.card (Fin p × Fin m)),
        (Polynomial.X - Polynomial.C (f (hM.eigenvalues (e x)) : 𝕜))) =
        ∏ x : Fin (Fintype.card (Fin p × Fin m)),
          (Polynomial.X - Polynomial.C (f (hM.eigenvalues₀ x) : 𝕜)) := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [hM.eigenvalues_apply_equivOfCardEq]
    rw [hprod1, ← Equiv.prod_comp e', ← Equiv.prod_comp (Tuple.sortDesc (f ∘ hC.tEigVec))]
    refine Finset.prod_congr rfl fun idx _ ↦ ?_
    dsimp only [d]
    have hpt : f (hM.eigenvalues₀ (e' ((Tuple.sortDesc (f ∘ hC.tEigVec)) idx))) =
        (f ∘ hC.tEigVec) ((Tuple.sortDesc (f ∘ hC.tEigVec)) idx) := by
      simp [Function.comp_apply, IsHermitian.tEigVec_def, e']
    rw [hpt, ← Function.comp_apply (f := f ∘ hC.tEigVec) (g := Tuple.sortDesc (f ∘ hC.tEigVec)),
      ← TauCeti.decSort_eq_comp_sortDesc]
  have hd_herm : (Matrix.diagonal fun idx : Fin (p * m) ↦ (d idx : 𝕜)).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  let φ : Fin (p * m) ≃ Fin p × Fin m :=
    (Fin.castOrderIso (by simp [Fintype.card_prod])).toEquiv.trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p × Fin m))))
  have heq := tHermitianEigenvalues₀Reindex hMc φ.symm
  have hch' : (Matrix.reindex φ.symm φ.symm (bcirc (tCfc f C))).charpoly =
      (Matrix.diagonal fun idx : Fin (p * m) ↦ (d idx : 𝕜)).charpoly := by
    rw [Matrix.charpoly_reindex, hch]
  have heig := (hMc.reindex φ.symm).eigenvalues₀_eq_of_charpoly_eq hd_herm hch'
  have hdiag := tHermitianEigenvalues₀DiagonalOfAntitone (𝕜 := 𝕜)
    (TauCeti.decSort_antitone (f ∘ hC.tEigVec))
  ext idx
  rw [IsHermitian.tEigVec_def]
  dsimp only
  let idx' : Fin (Fintype.card (Fin (p * m))) := Fin.cast (Fintype.card_fin (p * m)).symm idx
  have h1 : hMc.eigenvalues₀ (Fin.cast (by simp) idx) =
      (hMc.reindex φ.symm).eigenvalues₀ idx' := by
    rw [heq]; congr 1
  have h2 := congr_fun heig idx'
  have h3 := hdiag idx'
  rw [h1, h2]
  simpa [d, idx'] using h3

theorem tEigVec_tCfc_of_monotone [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → ℝ} (hf : Monotone f)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    (isHermitian_tCfc f hC).tEigVec = f ∘ hC.tEigVec := by
  rw [tEigVec_tCfc_eq_decSort_comp f hC]
  exact TauCeti.decSort_eq_self_of_antitone fun _ _ h ↦ hf (hC.tEigVec_antitone h)

theorem tExp_eq_tCfc [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    tExp C = tCfc Real.exp C :=
  bcirc_injective
    (by rw [bcirc_tExp, bcirc_tCfc Real.exp hC, matrix_cfc_exp_eq hC.bcirc_isHermitian])

theorem tEigVec_tExp [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    (isHermitian_tExp hC).tEigVec = Real.exp ∘ hC.tEigVec := by
  have heq : tExp C = tCfc Real.exp C := tExp_eq_tCfc hC
  ext idx
  have h1 := congr_fun (tEigVec_tCfc_of_monotone Real.exp_monotone hC) idx
  simp only [IsHermitian.tEigVec_def] at h1 ⊢
  have hch : (bcirc (tExp C)).charpoly = (bcirc (tCfc Real.exp C)).charpoly := by rw [heq]
  have heig := (isHermitian_tExp hC).bcirc_isHermitian.eigenvalues₀_eq_of_charpoly_eq
    (isHermitian_tCfc Real.exp hC).bcirc_isHermitian hch
  rw [congr_fun heig _]
  exact h1

/-- Tensor logarithm `tLog C = tCfc Real.log C` for TPD tensors. -/
def tLog [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    Tensor3D (Fin m) (Fin m) p 𝕜 :=
  tCfc Real.log C

theorem tLog_def [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tLog C = tCfc Real.log C := by rw [tLog]

@[simp] theorem bcirc_tLog [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    bcirc (tLog C) = cfc Real.log (bcirc C) :=
  bcirc_tCfc Real.log hC

theorem isHermitian_tLog [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) : IsHermitian (tLog C) :=
  isHermitian_tCfc Real.log hC

theorem isSymmetric_tLog [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) :
    IsSymmetric (tLog C) :=
  isSymmetric_tCfc Real.log hC

@[simp] theorem toComplex_tLog [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) :
    toComplex (tLog C) = tLog (toComplex C) :=
  toComplex_tCfc Real.log hC

@[simp] theorem tLog_tExp [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) : tLog (tExp C) = C :=
  bcirc_injective (by
    rw [bcirc_tLog (isHermitian_tExp hC), bcirc_tExp, hC.bcirc_isHermitian.cfc_log_exp])

@[simp] theorem tExp_tLog [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C) : tExp (tLog C) = C :=
  bcirc_injective (by
    rw [bcirc_tExp, bcirc_tLog ((isTPD_def C).mp hC).1,
      (isTPD_iff_bcirc_posDef.mp hC).exp_cfc_log])

/-- Real power `C ^ q = bcircInv ((bcirc C) ^ q)` for TPSD tensors. -/
def tRpow [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3D (Fin m) (Fin m) p 𝕜) (q : ℝ) :
    Tensor3D (Fin m) (Fin m) p 𝕜 :=
  bcircInv ((bcirc C) ^ q)

theorem tRpow_def [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3D (Fin m) (Fin m) p 𝕜) (q : ℝ) :
    tRpow C q = bcircInv ((bcirc C) ^ q) := by rw [tRpow]

@[simp] theorem bcirc_tRpow [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) (q : ℝ) :
    bcirc (tRpow C q) = (bcirc C) ^ q := by
  rw [tRpow_def]
  exact bcirc_bcircInv (isBlockCirculant_rpow
    (bcirc_def C ▸ Matrix.isBlockCirculant_blockCirculant C) (isTPSD_iff_bcirc_posSemidef.mp hC) q)

theorem tRpow_eq_tCfc [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) (q : ℝ) :
    tRpow C q = tCfc (fun x ↦ x ^ q) C :=
  bcirc_injective (by
    rw [bcirc_tRpow hC q, bcirc_tCfc _ ((isTPSD_def C).mp hC).1,
      CFC.rpow_eq_cfc_real (isTPSD_iff_bcirc_posSemidef.mp hC).nonneg])

theorem isTPSD_tRpow [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) (q : ℝ) : IsTPSD (tRpow C q) := by
  rw [isTPSD_iff_bcirc_posSemidef, bcirc_tRpow hC q]
  exact Matrix.posSemidef_rpow (bcirc C) q

theorem isHermitian_tRpow [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) (q : ℝ) : IsHermitian (tRpow C q) :=
  ((isTPSD_def _).mp (isTPSD_tRpow hC q)).1

theorem isSymmetric_tRpow [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsTPSD C)
    (q : ℝ) : IsSymmetric (tRpow C q) :=
  isHermitian_iff_isSymmetric.mp (isHermitian_tRpow hC q)

theorem isTPD_tRpow [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C) (q : ℝ) : IsTPD (tRpow C q) := by
  rw [isTPD_iff_bcirc_posDef, bcirc_tRpow hC.isTPSD q]
  exact (isTPD_iff_bcirc_posDef.mp hC).rpow_posDef q

@[simp] theorem toComplex_tRpow [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsTPSD C)
    (q : ℝ) : toComplex (tRpow C q) = tRpow (toComplex C) q := by
  rw [tRpow_eq_tCfc hC q, tRpow_eq_tCfc (isTPSD_toComplex_iff.mpr hC) q]
  exact toComplex_tCfc _ (isHermitian_iff_isSymmetric.mp ((isTPSD_def C).mp hC).1)

theorem tEigVec_tRpow_nonneg [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) {q : ℝ} (hq : 0 ≤ q) :
    (isHermitian_tRpow hC q).tEigVec = fun idx ↦ (((isTPSD_def C).mp hC).1.tEigVec idx) ^ q := by
  have hCherm := ((isTPSD_def C).mp hC).1
  have heq : tRpow C q = tCfc (fun x ↦ x ^ q) C := tRpow_eq_tCfc hC q
  have hsort : TauCeti.decSort ((fun x : ℝ ↦ x ^ q) ∘ hCherm.tEigVec) =
      (fun x : ℝ ↦ x ^ q) ∘ hCherm.tEigVec := by
    refine TauCeti.decSort_eq_self_of_antitone fun i j hij ↦ ?_
    exact Real.rpow_le_rpow ((hCherm.isTPSD_iff_tEigVec_nonneg.mp hC) j)
      (hCherm.tEigVec_antitone hij) hq
  have h1 := tEigVec_tCfc_eq_decSort_comp (fun x : ℝ ↦ x ^ q) hCherm
  rw [hsort] at h1
  ext idx
  have h1i := congr_fun h1 idx
  simp only [IsHermitian.tEigVec_def] at h1i ⊢
  have hch : (bcirc (tRpow C q)).charpoly = (bcirc (tCfc (fun x ↦ x ^ q) C)).charpoly := by rw [heq]
  have heig := (isHermitian_tRpow hC q).bcirc_isHermitian.eigenvalues₀_eq_of_charpoly_eq
    (isHermitian_tCfc (fun x ↦ x ^ q) hCherm).bcirc_isHermitian hch
  rw [congr_fun heig _]
  exact h1i

theorem tDet_tRpow [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) (q : ℝ) :
    tDet (tRpow C q) = ((RCLike.re (tDet C) ^ q : ℝ) : 𝕜) := by
  rw [tDet_def, bcirc_tRpow hC q, tDet_def]
  exact (isTPSD_iff_bcirc_posSemidef.mp hC).det_rpow q

/-- Tensor modulus `|H| = √(Hᴴ ⋆ H)` defined via `bcircInv (CFC.abs (bcirc H))`. -/
def tAbs [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (H : Tensor3D (Fin m) (Fin m) p 𝕜) :
    Tensor3D (Fin m) (Fin m) p 𝕜 :=
  bcircInv (CFC.abs (bcirc H))

theorem tAbs_def [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (H : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tAbs H = bcircInv (CFC.abs (bcirc H)) := by rw [tAbs]

@[simp] theorem bcirc_tAbs [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (H : Tensor3D (Fin m) (Fin m) p 𝕜) : bcirc (tAbs H) = CFC.abs (bcirc H) := by
  rw [tAbs_def]
  exact bcirc_bcircInv
    (isBlockCirculant_abs (bcirc_def H ▸ Matrix.isBlockCirculant_blockCirculant H))

theorem isTPSD_tAbs [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (H : Tensor3D (Fin m) (Fin m) p 𝕜) : IsTPSD (tAbs H) := by
  rw [isTPSD_iff_bcirc_posSemidef, bcirc_tAbs]
  exact Matrix.posSemidef_abs (bcirc H)

theorem isHermitian_tAbs [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (H : Tensor3D (Fin m) (Fin m) p 𝕜) : IsHermitian (tAbs H) :=
  ((isTPSD_def _).mp (isTPSD_tAbs H)).1

theorem isSymmetric_tAbs [NeZero p] (H : Tensor3D (Fin m) (Fin m) p ℝ) : IsSymmetric (tAbs H) :=
  isHermitian_iff_isSymmetric.mp (isHermitian_tAbs H)

theorem tAbs_eq_tRpow_half [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (H : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tAbs H = tRpow (tProd (tConjTranspose H) H) (1 / 2 : ℝ) := by
  refine bcirc_injective ?_
  have hgram : IsTPSD (tProd (tConjTranspose H) H) := by
    rw [isTPSD_iff_bcirc_posSemidef, bcirc_tProd, bcirc_tConjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self (bcirc H)
  rw [bcirc_tAbs, bcirc_tRpow hgram (1 / 2 : ℝ), bcirc_tProd, bcirc_tConjTranspose]
  rw [CFC.rpow_eq_cfc_real (Matrix.posSemidef_conjTranspose_mul_self (bcirc H)).nonneg]
  have heq_sqrt : cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) ((bcirc H)ᴴ * bcirc H) =
      cfc Real.sqrt ((bcirc H)ᴴ * bcirc H) :=
    cfc_congr fun x _ ↦ (Real.sqrt_eq_rpow x).symm
  rw [heq_sqrt, ← cfc_real_sqrt_eq_sqrt (Matrix.posSemidef_conjTranspose_mul_self (bcirc H))]
  exact ((CFC.sqrt_eq_iff ((bcirc H)ᴴ * bcirc H) (CFC.abs (bcirc H))
    (Matrix.posSemidef_conjTranspose_mul_self (bcirc H)).nonneg (CFC.abs_nonneg (bcirc H))).mpr
    (Matrix.abs_mul_self (bcirc H))).symm

theorem tAbs_of_isTPSD [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {H : Tensor3D (Fin m) (Fin m) p 𝕜} (hH : IsTPSD H) : tAbs H = H :=
  bcirc_injective (by rw [bcirc_tAbs, Matrix.abs_of_posSemidef (isTPSD_iff_bcirc_posSemidef.mp hH)])

@[simp] theorem toComplex_tAbs [NeZero p] (H : Tensor3D (Fin m) (Fin m) p ℝ) :
    toComplex (tAbs H) = tAbs (toComplex H) := by
  refine bcirc_injective ?_
  rw [bcirc_toComplex, bcirc_tAbs, bcirc_tAbs, bcirc_toComplex]
  have hpos := Matrix.posSemidef_abs (bcirc H)
  have hposC : ((CFC.abs (bcirc H)).map Complex.ofReal).PosSemidef := by
    have he := hpos.isHermitian.map_algebraMap_real (𝕜 := ℂ)
    refine he.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ ?_
    have hi : 0 ≤ hpos.isHermitian.eigenvalues i := hpos.eigenvalues_nonneg i
    have hmap : he.eigenvalues i = hpos.isHermitian.eigenvalues i :=
      congr_fun (hpos.isHermitian.eigenvalues_map_algebraMap_real (𝕜 := ℂ)) i
    change 0 ≤ he.eigenvalues i
    rw [hmap]; exact hi
  have hmulC : (CFC.abs (bcirc H)).map Complex.ofReal *
      (CFC.abs (bcirc H)).map Complex.ofReal =
      ((bcirc H).map Complex.ofReal)ᴴ * (bcirc H).map Complex.ofReal := by
    change (CFC.abs (bcirc H)).map Complex.ofRealHom *
        (CFC.abs (bcirc H)).map Complex.ofRealHom =
      ((bcirc H).map Complex.ofRealHom)ᴴ * (bcirc H).map Complex.ofRealHom
    rw [← Matrix.map_mul, Matrix.abs_mul_self]
    ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hsq : CFC.sqrt (((bcirc H).map Complex.ofReal)ᴴ * (bcirc H).map Complex.ofReal) =
      (CFC.abs (bcirc H)).map Complex.ofReal :=
    (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg hposC.nonneg).mpr
      hmulC
  have habs : CFC.abs ((bcirc H).map Complex.ofReal) =
      CFC.sqrt (((bcirc H).map Complex.ofReal)ᴴ * (bcirc H).map Complex.ofReal) :=
    ((CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
      (CFC.abs_nonneg _)).mpr (Matrix.abs_mul_self _)).symm
  exact (habs.trans hsq).symm

/-- Complex tensor power `C ^ z = tExp (z • tLog C)` for TPD complex tensors. -/
def tCpow [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℂ) (z : ℂ) :
    Tensor3D (Fin m) (Fin m) p ℂ :=
  tExp (z • tLog C)

theorem tCpow_def [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℂ) (z : ℂ) :
    tCpow C z = tExp (z • tLog C) := by rw [tCpow]

/-- Complex tensor power `tCpowReal C z = tCpow (toComplex C) z` of a real TPD tensor. -/
def tCpowReal [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℝ) (z : ℂ) :
    Tensor3D (Fin m) (Fin m) p ℂ :=
  tCpow (toComplex C) z

theorem tCpowReal_def [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℝ) (z : ℂ) :
    tCpowReal C z = tCpow (toComplex C) z := by rw [tCpowReal]

@[simp] theorem bcirc_tCpow [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C)
    (z : ℂ) :
    bcirc (tCpow C z) = NormedSpace.exp (z • cfc Real.log (bcirc C)) := by
  rw [tCpow_def, bcirc_tExp, bcirc_smul, bcirc_tLog hC]

theorem isUnitary_tCpow_mul_I [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℂ}
    (hC : IsHermitian C) (t : ℝ) : IsUnitary (tCpow C ((t : ℂ) * Complex.I)) := by
  rw [isUnitary_iff_bcirc_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose, bcirc_tCpow hC]
  set L : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := cfc Real.log (bcirc C)
  have hL : L.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
  have hconj : (((t : ℂ) * Complex.I) • L)ᴴ = -(((t : ℂ) * Complex.I) • L) := by
    rw [Matrix.conjTranspose_smul, hL.eq, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_smul]
  rw [← Matrix.exp_conjTranspose, hconj]
  simp [Matrix.exp_mul_exp_neg]

theorem tCpow_ofReal [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsTPD C) (q : ℝ) :
    tCpow (toComplex C) (q : ℂ) = toComplex (tRpow C q) := by
  have hC' : IsTPD (toComplex C) := isTPD_toComplex_iff.mpr hC
  refine bcirc_injective ?_
  rw [bcirc_tCpow ((isTPD_def _).mp hC').1]
  have hM : (bcirc (toComplex C)).PosDef := isTPD_iff_bcirc_posDef.mp hC'
  have heq := hM.rpow_eq_exp_smul_cfc_log q
  have hsmul : (q : ℂ) • cfc Real.log (bcirc (toComplex C)) =
      q • cfc Real.log (bcirc (toComplex C)) := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul, ← heq]
  have hrpow_bcirc := congrArg bcirc (toComplex_tRpow hC.isTPSD q)
  rw [bcirc_tRpow (isTPSD_toComplex_iff.mpr hC.isTPSD) q] at hrpow_bcirc
  exact hrpow_bcirc.symm

/-- Determinant invariance for modulus of product of `C_i^{1 + i t}`:
`tDet (tAbs (∏ C_i^{1 + i t})) = ∏ tDet (toComplex (C_i))`. -/
theorem tDet_tAbs_prod_tCpow [NeZero p] {n : ℕ} (C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ)
    (hC : ∀ i, IsTPD (C i)) (t : ℝ) :
    tDet (tAbs ((List.ofFn fun i : Fin n ↦
        tCpow (toComplex (C i)) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity)) =
      ∏ i : Fin n, ((tDet (C i) : ℝ) : ℂ) := by
  set P : Tensor3D (Fin m) (Fin m) p ℂ :=
    (List.ofFn fun i : Fin n ↦ tCpow (toComplex (C i)) (1 + (t : ℂ) * Complex.I)).foldl tProd
      tIdentity
  have hdet_abs : tDet (tAbs P) = (‖tDet P‖ : ℂ) := by
    rw [tDet_def, bcirc_tAbs, tDet_def]
    have hM := (Matrix.posSemidef_abs (bcirc P)).isHermitian
    have h1 : (CFC.abs (bcirc P) * CFC.abs (bcirc P)).det =
        ((bcirc P)ᴴ * bcirc P).det := congrArg Matrix.det (Matrix.abs_mul_self (bcirc P))
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, ← sq] at h1
    have hdet_eq : (CFC.abs (bcirc P)).det = ((∏ i, hM.eigenvalues i : ℝ) : ℂ) := by
      rw [hM.det_eq_prod_eigenvalues]
      change (∏ i, ((hM.eigenvalues i : ℝ) : ℂ)) = _
      push_cast; rfl
    have hnonneg : 0 ≤ (CFC.abs (bcirc P)).det.re := by
      rw [hdet_eq, Complex.ofReal_re]
      exact Finset.prod_nonneg fun i _ ↦ (Matrix.posSemidef_abs (bcirc P)).eigenvalues_nonneg i
    have hreal : (CFC.abs (bcirc P)).det = ((CFC.abs (bcirc P)).det.re : ℂ) := by
      rw [hdet_eq, Complex.ofReal_re]
    rw [hreal] at h1 ⊢
    have hsq : (CFC.abs (bcirc P)).det.re ^ 2 = ‖(bcirc P).det‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
    have heq := (sq_eq_sq₀ hnonneg (norm_nonneg _)).mp hsq
    rw [heq]
  have hprod_bcirc : ∀ (l : List (Tensor3D (Fin m) (Fin m) p ℂ))
      (acc : Tensor3D (Fin m) (Fin m) p ℂ),
      tDet (l.foldl tProd acc) = tDet acc * (l.map tDet).prod := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, tDet_tProd]
        ring
  have hdetP : tDet P = (tDet (tIdentity (α := Fin m) (p := p) (R := ℂ))) *
      (List.ofFn fun i : Fin n ↦
        tDet (tCpow (toComplex (C i)) (1 + (t : ℂ) * Complex.I))).prod := by
    simpa [P, List.map_ofFn, Function.comp_def] using hprod_bcirc
      (List.ofFn fun i : Fin n ↦ tCpow (toComplex (C i)) (1 + (t : ℂ) * Complex.I)) tIdentity
  have hdet_single : ∀ i : Fin n,
      ‖tDet (tCpow (toComplex (C i)) (1 + (t : ℂ) * Complex.I))‖ = tDet (C i) := by
    intro i
    have hCi : IsTPD (toComplex (C i)) := isTPD_toComplex_iff.mpr (hC i)
    have hCiHerm : IsHermitian (toComplex (C i)) := ((isTPD_def _).mp hCi).1
    have hdet_pos : 0 < tDet (C i) := by
      rw [tDet_def]
      exact (isTPD_iff_bcirc_posDef.mp (hC i)).det_pos
    rw [tDet_def, bcirc_tCpow hCiHerm, Matrix.det_exp]
    have htr : ((1 + (t : ℂ) * Complex.I) • cfc Real.log (bcirc (toComplex (C i)))).trace =
        (1 + (t : ℂ) * Complex.I) * (cfc Real.log (bcirc (toComplex (C i)))).trace := by
      rw [Matrix.trace_smul, smul_eq_mul]
    have hre_tr : ((cfc Real.log (bcirc (toComplex (C i)))).trace).re =
        Real.log (tDet (C i)) := by
      have hMc := (isTPD_iff_bcirc_posDef.mp hCi).isHermitian
      rw [hMc.trace_cfc Real.log]
      change (∑ j, ((Real.log (hMc.eigenvalues j) : ℝ) : ℂ)).re = Real.log (tDet (C i))
      simp only [Complex.re_sum, Complex.ofReal_re]
      have hpos_eig : ∀ j, 0 < hMc.eigenvalues j :=
        (isTPD_iff_bcirc_posDef.mp hCi).eigenvalues_pos
      rw [← Real.log_prod (fun j _ ↦ (hpos_eig j).ne')]
      have hdetC : ((tDet (C i) : ℝ) : ℂ) =
          ((∏ j, hMc.eigenvalues j : ℝ) : ℂ) := by
        rw [← tDet_toComplex, tDet_def, hMc.det_eq_prod_eigenvalues]
        change (∏ j, ((hMc.eigenvalues j : ℝ) : ℂ)) = _
        push_cast; rfl
      rw [Complex.ofReal_injective hdetC]
    have him_tr : ((cfc Real.log (bcirc (toComplex (C i)))).trace).im = 0 := by
      have hMc := (isTPD_iff_bcirc_posDef.mp hCi).isHermitian
      rw [hMc.trace_cfc Real.log]
      simp [Complex.im_sum]
    have hnorm_exp :
        ‖NormedSpace.exp ((1 + (t : ℂ) * Complex.I) •
          cfc Real.log (bcirc (toComplex (C i)))).trace‖ =
          Real.exp (Real.log (tDet (C i))) := by
      rw [htr, ← congrFun Complex.exp_eq_exp_ℂ _, Complex.norm_exp, Complex.mul_re]
      simp [hre_tr, him_tr]
    rw [hnorm_exp, Real.exp_log hdet_pos]
  rw [hdet_abs, hdetP, tDet_tIdentity, one_mul]
  have hnorm_prod_list : ∀ xs : List ℂ, ‖xs.prod‖ = (xs.map norm).prod := fun xs ↦ by
    induction xs with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [hnorm_prod_list]
  simp only [List.map_ofFn, Function.comp_apply, hdet_single, List.prod_ofFn]
  push_cast; rfl

end TensorFunctionalCalculus

end Papers.arxiv_2109_10880
