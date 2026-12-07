module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Andolfo, Luigi Coppolino, Salvatore
   D'Antonio, Giovanni Mazzeo, Luigi Romano, Matthew Ficke, Arne Hollum, Darshan Vaydia,
   "Privacy-preserving Credit Scoring via Functional Encryption", arXiv:2109.10606,
   https://arxiv.org/abs/2109.10606, DOI: https://doi.org/10.1007/978-3-030-87010-2_3. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Functional
public import CslibFrontier.Crypto.Computational.Pairing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2109_10606.NeuralNetwork
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.Ring

/-!
# Bilinear-Pairing SGP Quadratic Functional Encryption and Linear Projection

This module formalizes the symmetric private-key quadratic functional encryption scheme (SGP)
used in Andolfo et al., *Privacy-preserving Credit Scoring via Functional Encryption*
(`arXiv:2109.10606`, Section 2.2, `main.tex:94-107`, and Section 4.1 Steps 3–8, `main.tex:163-196`),
constructed over asymmetric bilinear pairing groups and instantiated via a symmetric-key
functional encryption interface (`SymmetricFE`) reusing `Cslib.Crypto.FE.Functionality` and
`Cslib.Crypto.PairingGroupFamily`.

## Main definitions

* `Papers.arxiv_2109_10606.SGPMasterKey`: master secret key `(s, t)` for SGP (`main.tex:103`).
* `Papers.arxiv_2109_10606.SGPCiphertext`: pairing-group ciphertext `(c₀, a, b)` (`main.tex:104`).
* `Papers.arxiv_2109_10606.SGPFunctionalKey`: functional key bundling `F` and `feKey`
  (`main.tex:105`).
* `Papers.arxiv_2109_10606.sgpGenerateMasterKey`, `Papers.arxiv_2109_10606.sgpEncryptDet`,
  `Papers.arxiv_2109_10606.sgpEncrypt`, `Papers.arxiv_2109_10606.sgpDeriveKey`,
  `Papers.arxiv_2109_10606.sgpDecryptGroup`, `Papers.arxiv_2109_10606.sgpDecryptScalar`:
  the four SGP primitives (`main.tex:102-107`).
* `Papers.arxiv_2109_10606.projectEncryption`, `Papers.arxiv_2109_10606.projectSecKey`:
  ciphertext and secret-key linear projection primitives (Steps 5 and 6, `main.tex:173-182`).
* `Papers.arxiv_2109_10606.SymmetricFE`, `Papers.arxiv_2109_10606.SymmetricFE.ssExperiment`,
  `Papers.arxiv_2109_10606.SymmetricFE.indCpaExperiment`: symmetric private-key functional
  encryption scheme record and its single-challenge and adaptive multi-challenge IND-CPA games
  (never exposing `msk` to the adversary).
* `Papers.arxiv_2109_10606.sgpFunctionality`, `Papers.arxiv_2109_10606.sgpFE`,
  `Papers.arxiv_2109_10606.sgpFEOfPairingFamily`: `SymmetricFE` instantiation for SGP.
* `Papers.arxiv_2109_10606.boundedDlog`: computable bounded integer discrete-logarithm recovery
  in the target group `GT` for integer-quantized data (Step 1(f), `main.tex:149`).

## Main results

* `Papers.arxiv_2109_10606.sgpDecryptGroup_encryptDet`: exact algebraic correctness in `GT`,
  recovering `bilinearPoly F x y • gT`.
* `Papers.arxiv_2109_10606.sgpFE_correct`,
  `Papers.arxiv_2109_10606.sgpFEOfPairingFamily_correct`: `SymmetricFE.Correct` for SGP.
* `Papers.arxiv_2109_10606.projectEncryption_sgpEncryptDet`: exact homomorphism
  `projectEncryption (Encrypt(x, x, msk)) Pr = Encrypt(Prᵀ *ᵥ x, Prᵀ *ᵥ x, projectSecKey msk Pr)`.
* `Papers.arxiv_2109_10606.eval_projectEncryption_sgpEncrypt`: distributional projection
  homomorphism on `Cslib.ProbComp.eval`.
* `Papers.arxiv_2109_10606.boundedDlog_smul_eq`, `Papers.arxiv_2109_10606.valMinAbs_intCast_eq`:
  exact integer recovery without wraparound when `2 * B < q`.
-/

public section

namespace Papers.arxiv_2109_10606

open scoped Matrix BigOperators
open Cslib Cslib.Crypto

/-! ### SGP Keys and Ciphertext Structures -/

/-- Master secret key `msk = (s, t)` for the symmetric-key SGP quadratic functional encryption
scheme over `ZMod q` (`main.tex:103, 163-167`). -/
@[ext]
structure SGPMasterKey (q m n : ℕ) where
  /-- Left masking vector `s ∈ (ZMod q)^m`. -/
  s : Fin m → ZMod q
  /-- Right masking vector `t ∈ (ZMod q)^n`. -/
  t : Fin n → ZMod q

/-- Pairing-group ciphertext `c = (c₀, a, b)` encrypting `(x, y)` under SGP (`main.tex:104`).
Groups are written additively as `ZMod q`-modules matching `Cslib.Crypto.PairingGroupFamily`. -/
@[ext]
structure SGPCiphertext (G₀ G₁ : Type*) (m n : ℕ) where
  /-- Scalar blinding element `γ • g₀ ∈ G₀`. -/
  c₀ : G₀
  /-- Left encoded vectors `a i k ∈ G₀` for `i : Fin m`, `k : Fin 2`. -/
  a : Fin m → Fin 2 → G₀
  /-- Right encoded vectors `b j k ∈ G₁` for `j : Fin n`, `k : Fin 2`. -/
  b : Fin n → Fin 2 → G₁

/-- Functional decryption key bundling the custom matrix `F` and the derived group key element
`feKey ∈ G₁` (`main.tex:105-106`). -/
@[ext]
structure SGPFunctionalKey (G₁ : Type*) (q m n : ℕ) where
  /-- The `m × n` quadratic coefficient matrix `F`. -/
  funcMatrix : Matrix (Fin m) (Fin n) (ZMod q)
  /-- Derived key element `(∑ i, ∑ j, F i j * s i * t j) • g₁ ∈ G₁`. -/
  keyElem : G₁

/-! ### SGP Primitives (Section 2.2, `main.tex:102-107`, and Steps 5–6, `main.tex:173-182`) -/

section Primitives

variable {q m n d : ℕ}

/-- Primitive 1 (`GenerateMasterKey`, `main.tex:103, 165`): uniformly sample a master secret key
`msk = (s, t)` in `(ZMod q)^m × (ZMod q)^n`. -/
noncomputable def sgpGenerateMasterKey (q m n : ℕ) [NeZero q] : ProbComp (SGPMasterKey q m n) := do
  let s ← ProbComp.uniform (Fin m → ZMod q)
  let t ← ProbComp.uniform (Fin n → ZMod q)
  return ⟨s, t⟩

/-- Deterministic pairing-group SGP encryption (`Encrypt(X, Y, msk)`, `main.tex:104`) with explicit
randomness `γ : ZMod q` and invertible blinding matrix `W ∈ GL₂(ZMod q)`. -/
def sgpEncryptDet {G₀ G₁ : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁]
    (g₀ : G₀) (g₁ : G₁) (msk : SGPMasterKey q m n)
    (x : Fin m → ZMod q) (y : Fin n → ZMod q)
    (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) :
    SGPCiphertext G₀ G₁ m n where
  c₀ := γ • g₀
  a i k := ((↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)) *ᵥ ![x i, γ * msk.s i]) k • g₀
  b j k := ((↑W : Matrix (Fin 2) (Fin 2) (ZMod q))ᵀ *ᵥ ![y j, -msk.t j]) k • g₁

/-- Primitive 2 (`Encrypt(X, Y, msk)`, `main.tex:104`): probabilistic SGP encryption sampling
uniform randomness `(γ, W) ∈ ZMod q × GL₂(ZMod q)`. -/
noncomputable def sgpEncrypt {G₀ G₁ : Type} [NeZero q] [AddCommGroup G₀] [AddCommGroup G₁]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁]
    (g₀ : G₀) (g₁ : G₁) (msk : SGPMasterKey q m n)
    (x : Fin m → ZMod q) (y : Fin n → ZMod q) : ProbComp (SGPCiphertext G₀ G₁ m n) := do
  let γ ← ProbComp.uniform (ZMod q)
  let W ← ProbComp.uniform (Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
  return sgpEncryptDet g₀ g₁ msk x y γ W

/-- Primitive 3 (`DeriveKey(msk, F)`, `main.tex:105`): derive the functional decryption key element
`feKey = (∑ i, ∑ j, F i j * s i * t j) • g₁ ∈ G₁`. -/
def sgpDeriveKey {G₁ : Type*} [AddCommGroup G₁] [Module (ZMod q) G₁]
    (g₁ : G₁) (msk : SGPMasterKey q m n) (F : Matrix (Fin m) (Fin n) (ZMod q)) : G₁ :=
  (bilinearPoly F msk.s msk.t) • g₁

/-- Primitive 4 (`Decrypt(c, feKey, F)`, target-group pairing stage, `main.tex:106`): evaluate
`e(c₀, feKey) + ∑ i, ∑ j, F i j • ∑ k, e(a i k, b j k)` in the target group `GT`. -/
def sgpDecryptGroup {G₀ G₁ GT : Type*} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT)
    (c : SGPCiphertext G₀ G₁ m n) (feKey : G₁)
    (F : Matrix (Fin m) (Fin n) (ZMod q)) : GT :=
  e c.c₀ feKey + ∑ i : Fin m, ∑ j : Fin n, F i j • ∑ k : Fin 2, e (c.a i k) (c.b j k)

/-- Primitive 4 (`Decrypt(c, feKey, F)`, exact scalar recovery in `ZMod q`, `main.tex:106`):
invert the generator map `α ↦ α • gT` on the target-group decryption output. -/
noncomputable def sgpDecryptScalar {G₀ G₁ GT : Type*}
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) (gT : GT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (c : SGPCiphertext G₀ G₁ m n) (feKey : G₁)
    (F : Matrix (Fin m) (Fin n) (ZMod q)) : ZMod q :=
  (Equiv.ofBijective (fun α : ZMod q => α • gT) hbij).symm (sgpDecryptGroup e c feKey F)

/-- Step 5 (`projectEncryption(c, Pr)`, `main.tex:173-177`): linearly project an SGP ciphertext
of `(x, x)` through the first-layer weight matrix `Pr : Matrix (Fin n) (Fin d) (ZMod q)` to obtain
a ciphertext of `(Prᵀ *ᵥ x, Prᵀ *ᵥ x)`. -/
def projectEncryption {G₀ G₁ : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁]
    (c : SGPCiphertext G₀ G₁ n n) (Pr : Matrix (Fin n) (Fin d) (ZMod q)) :
    SGPCiphertext G₀ G₁ d d where
  c₀ := c.c₀
  a u k := ∑ r : Fin n, Pr r u • c.a r k
  b u k := ∑ r : Fin n, Pr r u • c.b r k

/-- Step 6 (`projectSecKey(msk, Pr)`, `main.tex:178-182`): linearly project a master secret key
`msk = (s, t)` through the weight matrix `Pr` to obtain `(Prᵀ *ᵥ s, Prᵀ *ᵥ t)`. -/
def projectSecKey (msk : SGPMasterKey q n n) (Pr : Matrix (Fin n) (Fin d) (ZMod q)) :
    SGPMasterKey q d d where
  s := Prᵀ *ᵥ msk.s
  t := Prᵀ *ᵥ msk.t

end Primitives

/-! ### Correctness and Linear Projection Homomorphism -/

section AlgebraicCorrectness

variable {q m n d : ℕ} {G₀ G₁ GT : Type*}
variable [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
variable [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]

/-- Key cancellation identity for `GL₂(ZMod q)` blinding in SGP:
`(W⁻¹ *ᵥ u) ⬝ᵥ (Wᵀ *ᵥ v) = u ⬝ᵥ v`. -/
private theorem gl2_blinding_dotProduct (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
    (u v : Fin 2 → ZMod q) :
    dotProduct ((↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)) *ᵥ u)
      ((↑W : Matrix (Fin 2) (Fin 2) (ZMod q))ᵀ *ᵥ v) =
      dotProduct u v := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod q) := ↑W⁻¹
  let B : Matrix (Fin 2) (Fin 2) (ZMod q) := (↑W : Matrix (Fin 2) (Fin 2) (ZMod q))ᵀ
  have hmul :
      (↑W : Matrix (Fin 2) (Fin 2) (ZMod q)) * (↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have htrans : Aᵀ * B = 1 := by
    change (↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q))ᵀ *
      (↑W : Matrix (Fin 2) (Fin 2) (ZMod q))ᵀ = 1
    rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
  calc
    dotProduct (A *ᵥ u) (B *ᵥ v) = dotProduct (B *ᵥ v) (A *ᵥ u) := dotProduct_comm _ _
    _ = dotProduct ((B *ᵥ v) ᵥ* A) u := Matrix.dotProduct_mulVec (B *ᵥ v) A u
    _ = dotProduct (Aᵀ *ᵥ (B *ᵥ v)) u := by rw [← Matrix.mulVec_transpose A (B *ᵥ v)]
    _ = dotProduct ((Aᵀ * B) *ᵥ v) u := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct v u := by rw [htrans, Matrix.one_mulVec]
    _ = dotProduct u v := dotProduct_comm _ _

/-- Exact algebraic correctness of SGP pairing decryption in `GT` (`main.tex:100-107`):
decrypting `sgpEncryptDet g₀ g₁ msk x y γ W` with `sgpDeriveKey g₁ msk F` produces
`bilinearPoly F x y • gT`. -/
theorem sgpDecryptGroup_encryptDet
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) {g₀ : G₀} {g₁ : G₁} {gT : GT}
    (he : e g₀ g₁ = gT)
    (msk : SGPMasterKey q m n) (x : Fin m → ZMod q) (y : Fin n → ZMod q)
    (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
    (F : Matrix (Fin m) (Fin n) (ZMod q)) :
    sgpDecryptGroup e (sgpEncryptDet g₀ g₁ msk x y γ W) (sgpDeriveKey g₁ msk F) F =
      bilinearPoly F x y • gT := by
  have hpair : ∀ α β : ZMod q, e (α • g₀) (β • g₁) = (α * β) • gT := fun α β => by
    rw [LinearMap.map_smul₂, map_smul, smul_smul, he]
  have hinner : ∀ (i : Fin m) (j : Fin n),
      ∑ k : Fin 2, e ((sgpEncryptDet g₀ g₁ msk x y γ W).a i k)
        ((sgpEncryptDet g₀ g₁ msk x y γ W).b j k) =
        (x i * y j - γ * msk.s i * msk.t j) • gT := fun i j => by
    simp only [sgpEncryptDet, hpair, ← Finset.sum_smul]
    congr 1
    have hdot := gl2_blinding_dotProduct W ![x i, γ * msk.s i] ![y j, -msk.t j]
    change dotProduct ((↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)) *ᵥ ![x i, γ * msk.s i])
      ((↑W : Matrix (Fin 2) (Fin 2) (ZMod q))ᵀ *ᵥ ![y j, -msk.t j]) =
      x i * y j - γ * msk.s i * msk.t j
    rw [hdot, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  unfold sgpDecryptGroup
  simp only [hinner]
  have hc0 :
      e (sgpEncryptDet g₀ g₁ msk x y γ W).c₀ (sgpDeriveKey g₁ msk F) =
        (γ * bilinearPoly F msk.s msk.t) • gT := by
    simp only [sgpEncryptDet, sgpDeriveKey, hpair]
  rw [hc0]
  have hsum :
      ∑ i : Fin m, ∑ j : Fin n, F i j • (x i * y j - γ * msk.s i * msk.t j) • gT =
        (∑ i : Fin m, ∑ j : Fin n, F i j * (x i * y j - γ * msk.s i * msk.t j)) • gT := by
    simp only [smul_smul, ← Finset.sum_smul]
  rw [hsum, ← add_smul]
  congr 1
  simp only [bilinearPoly_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Exact scalar correctness of SGP decryption in `ZMod q` (`main.tex:106`). -/
theorem sgpDecryptScalar_encryptDet
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) {g₀ : G₀} {g₁ : G₁} {gT : GT}
    (he : e g₀ g₁ = gT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (msk : SGPMasterKey q m n) (x : Fin m → ZMod q) (y : Fin n → ZMod q)
    (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
    (F : Matrix (Fin m) (Fin n) (ZMod q)) :
    sgpDecryptScalar e gT hbij (sgpEncryptDet g₀ g₁ msk x y γ W) (sgpDeriveKey g₁ msk F) F =
      bilinearPoly F x y := by
  unfold sgpDecryptScalar
  rw [sgpDecryptGroup_encryptDet e he msk x y γ W F]
  exact (Equiv.ofBijective (fun α : ZMod q => α • gT) hbij).symm_apply_apply (bilinearPoly F x y)

/-- Recovering the scalar decryption output from a target-group multiple `v • gT`. -/
theorem sgpDecryptScalar_eq_of_group_eq
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) {gT : GT}
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    {c : SGPCiphertext G₀ G₁ m n} {feKey : G₁} {F : Matrix (Fin m) (Fin n) (ZMod q)}
    {v : ZMod q} (h : sgpDecryptGroup e c feKey F = v • gT) :
    sgpDecryptScalar e gT hbij c feKey F = v := by
  unfold sgpDecryptScalar
  rw [h]
  exact (Equiv.ofBijective (fun α : ZMod q => α • gT) hbij).symm_apply_apply v

/-- Linear projection homomorphism (Steps 4, 5, and 6, `main.tex:168-182`): projecting an SGP
ciphertext of `(x, x)` under `msk` by matrix `Pr` produces the exact same ciphertext as directly
encrypting `(Prᵀ *ᵥ x, Prᵀ *ᵥ x)` under `projectSecKey msk Pr` with the same randomness `(γ, W)`. -/
theorem projectEncryption_sgpEncryptDet
    (g₀ : G₀) (g₁ : G₁) (msk : SGPMasterKey q n n) (x : Fin n → ZMod q)
    (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) :
    projectEncryption (sgpEncryptDet g₀ g₁ msk x x γ W) Pr =
      sgpEncryptDet g₀ g₁ (projectSecKey msk Pr) (Prᵀ *ᵥ x) (Prᵀ *ᵥ x) γ W := by
  ext u k
  · rfl
  · simp only [projectEncryption, sgpEncryptDet, projectSecKey, smul_smul, ← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.transpose_apply, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun r _ => ?_ <;> ring
  · simp only [projectEncryption, sgpEncryptDet, projectSecKey, smul_smul, ← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.transpose_apply, mul_neg, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun r _ => ?_ <;> ring

/-- Kernel collision property of `projectEncryption`: two borrower vectors `x₀, x₁` with the same
linear projection `Prᵀ *ᵥ x₀ = Prᵀ *ᵥ x₁` produce identical projected ciphertexts for every master
key and randomness `(γ, W)`. -/
theorem projectEncryption_eq_of_proj_eq
    (g₀ : G₀) (g₁ : G₁) (msk : SGPMasterKey q n n)
    {x₀ x₁ : Fin n → ZMod q} (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (hproj : Prᵀ *ᵥ x₀ = Prᵀ *ᵥ x₁)
    (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) :
    projectEncryption (sgpEncryptDet g₀ g₁ msk x₀ x₀ γ W) Pr =
      projectEncryption (sgpEncryptDet g₀ g₁ msk x₁ x₁ γ W) Pr := by
  rw [projectEncryption_sgpEncryptDet, projectEncryption_sgpEncryptDet, hproj]

end AlgebraicCorrectness

/-- Support characterization of `sgpEncrypt`: every supported ciphertext arises from
`sgpEncryptDet` for some randomness `(γ, W)`. -/
theorem mem_support_sgpEncrypt {q m n : ℕ} [NeZero q] {G₀ G₁ : Type}
    [AddCommGroup G₀] [AddCommGroup G₁] [Module (ZMod q) G₀] [Module (ZMod q) G₁]
    {g₀ : G₀} {g₁ : G₁} {msk : SGPMasterKey q m n}
    {x : Fin m → ZMod q} {y : Fin n → ZMod q} {c : SGPCiphertext G₀ G₁ m n}
    (hc : c ∈ (ProbComp.eval (sgpEncrypt g₀ g₁ msk x y)).support) :
    ∃ (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)),
      c = sgpEncryptDet g₀ g₁ msk x y γ W := by
  simp only [sgpEncrypt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hc
  rcases hc with ⟨γ, _, W, _, hc_eq⟩
  exact ⟨γ, W, hc_eq⟩

/-- Distributional projection homomorphism on `Cslib.ProbComp.eval`: encrypting `(x, x)` under `msk`
and applying `projectEncryption · Pr` has the exact same ciphertext distribution as encrypting
`(Prᵀ *ᵥ x, Prᵀ *ᵥ x)` directly under `projectSecKey msk Pr`. -/
theorem eval_projectEncryption_sgpEncrypt {q n d : ℕ} [NeZero q] {G₀ G₁ : Type}
    [AddCommGroup G₀] [AddCommGroup G₁] [Module (ZMod q) G₀] [Module (ZMod q) G₁]
    (g₀ : G₀) (g₁ : G₁) (msk : SGPMasterKey q n n) (x : Fin n → ZMod q)
    (Pr : Matrix (Fin n) (Fin d) (ZMod q)) :
    ProbComp.eval ((fun c => projectEncryption c Pr) <$> sgpEncrypt g₀ g₁ msk x x) =
      ProbComp.eval (sgpEncrypt g₀ g₁ (projectSecKey msk Pr) (Prᵀ *ᵥ x) (Prᵀ *ᵥ x)) := by
  simp only [sgpEncrypt, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine congrArg _ (funext fun γ => congrArg _ (funext fun W => ?_))
  rw [projectEncryption_sgpEncryptDet]

/-! ### Symmetric Private-Key FE Interface and `PairingGroupFamily` Instantiation -/

section SymmetricFEInterface

/-- A symmetric (private-key) functional encryption scheme (`main.tex:72, 94-107`):
* `setup` (`GenerateMasterKey`) samples a single master secret key `msk` (with no public
  encryption key).
* `keyGen` (`DeriveKey`) derives a functional decryption key for function identifier `f` from
  `msk`.
* `encrypt` (`Encrypt`) encrypts a message `m` using the secret master key `msk`.
* `decrypt` (`Decrypt`) deterministically evaluates a functional key on a ciphertext, returning
  `none` for `⊥` or rejection. -/
structure SymmetricFE (MSK Fn SK M C Y : Type) where
  /-- Setup algorithm (`GenerateMasterKey`): sample a master secret key `msk`. -/
  setup : ProbComp MSK
  /-- Key generation algorithm (`DeriveKey`): derive a secret key for function identifier `f`
  from `msk`. -/
  keyGen : MSK → Fn → ProbComp SK
  /-- Symmetric encryption algorithm (`Encrypt`): encrypt a message using the master secret key
  `msk`. -/
  encrypt : MSK → M → ProbComp C
  /-- Deterministic decryption algorithm (`Decrypt`): evaluate a functional key on a ciphertext,
  returning `none` for `⊥` or rejection. -/
  decrypt : SK → C → Option Y

namespace SymmetricFE

variable {MSK Fn SK M C Y σ : Type}

/-- Correctness of a symmetric functional encryption scheme for a `Cslib.Crypto.FE.Functionality`
`F`: for every supported master secret key `msk`, function identifier `f`, message `m`, and
output `y` with `F.eval f m = some y`, decrypting any supported encryption of `m` under `msk`
with any supported functional key for `f` yields `some y`. -/
@[expose]
def Correct (E : SymmetricFE MSK Fn SK M C Y) (F : FE.Functionality Fn M Y) : Prop :=
  ∀ msk ∈ (ProbComp.eval E.setup).support, ∀ f m y, F.eval f m = some y →
    ∀ sk ∈ (ProbComp.eval (E.keyGen msk f)).support,
      ∀ c ∈ (ProbComp.eval (E.encrypt msk m)).support, E.decrypt sk c = some y

/-- Combined oracle specification for single-challenge symmetric FE semantic security:
`Sum.inl f` queries `E.keyGen msk f`, and `Sum.inr m` queries `E.encrypt msk m`. -/
@[expose, reducible]
def ssOracleSpec (Fn SK M C : Type) : Fn ⊕ M → Type
  | .inl _ => SK
  | .inr _ => C

/-- Two-stage adversary in the single-challenge symmetric FE semantic-security experiment:
neither stage receives `msk`; both stages receive only `skNull` (or saved state) and may
adaptively query the key-generation oracle (`Sum.inl f`) and encryption oracle (`Sum.inr m`). -/
structure Adversary (Fn SK M C σ : Type) where
  /-- Stage 1: given `skNull`, query `keyGen` / `encrypt` oracles and output a challenge pair
  and saved state `σ`. -/
  choose : SK → ProbOracleComp (ssOracleSpec Fn SK M C) (MessagePair M × σ)
  /-- Stage 2: given saved state and challenge ciphertext, query `keyGen` / `encrypt` oracles
  and output a Boolean guess. -/
  guess : σ → C → ProbOracleComp (ssOracleSpec Fn SK M C) Bool

/-- Stateful challenger oracle answering `.inl f` via `E.keyGen msk f` (and logging `f`) and
`.inr m` via `E.encrypt msk m` (leaving the key-query log unchanged). -/
@[expose]
def ssOracle (E : SymmetricFE MSK Fn SK M C Y) (msk : MSK) :
    (q : Fn ⊕ M) → StateT (List Fn) ProbComp (ssOracleSpec Fn SK M C q)
  | .inl f => fun log => (fun sk => (sk, log ++ [f])) <$> E.keyGen msk f
  | .inr m => fun log => (fun c => (c, log)) <$> E.encrypt msk m

/-- Single-challenge symmetric FE semantic-security experiment `b`: draws `msk ← E.setup` and
`skNull ← E.keyGen msk F.null`, runs `A.choose skNull` and `A.guess state challenge` against
`ssOracle E msk` (never passing `msk` to `A`), and gates the guess by `F.admissible` on all
queried function identifiers. -/
@[expose]
def ssExperiment [DecidableEq Y] (E : SymmetricFE MSK Fn SK M C Y)
    (F : FE.Functionality Fn M Y) (A : Adversary Fn SK M C σ) (b : Bool) : Experiment := do
  let msk ← E.setup
  let skNull ← E.keyGen msk F.null
  let ((pair, state), log₁) ← ((A.choose skNull).runState (ssOracle E msk)).run []
  let challenge ← E.encrypt msk (pair.select b)
  let (guess, log₂) ← ((A.guess state challenge).runState (ssOracle E msk)).run log₁
  return guess && F.admissible log₂ pair

/-- Combined oracle specification for adaptive multi-challenge symmetric FE IND-CPA security
(`main.tex:100`): `Sum.inl f` queries `E.keyGen msk f`, and `Sum.inr pair` queries the
left-or-right encryption oracle `E.encrypt msk (pair.select b)`. -/
@[expose, reducible]
def indCpaOracleSpec (Fn SK M C : Type) : Fn ⊕ MessagePair M → Type
  | .inl _ => SK
  | .inr _ => C

/-- Stateful challenger oracle for adaptive left-or-right IND-CPA security of a symmetric FE
scheme: logs every function query `f` and every challenge pair `pair` while answering
`.inl f` with `E.keyGen msk f` and `.inr pair` with `E.encrypt msk (pair.select b)`. -/
@[expose]
def indCpaOracle (E : SymmetricFE MSK Fn SK M C Y) (msk : MSK) (b : Bool) :
    (q : Fn ⊕ MessagePair M) →
      StateT (List Fn × List (MessagePair M)) ProbComp (indCpaOracleSpec Fn SK M C q)
  | .inl f => fun (fns, pairs) =>
      (fun sk => (sk, (fns ++ [f], pairs))) <$> E.keyGen msk f
  | .inr pair => fun (fns, pairs) =>
      (fun c => (c, (fns, pairs ++ [pair]))) <$> E.encrypt msk (pair.select b)

/-- Adaptive left-or-right IND-CPA experiment `b` for a symmetric FE scheme (`main.tex:100`):
the adversary receives only `skNull` (never `msk`), adaptively queries key-generation and
left-or-right encryption oracles, and wins only if every queried pair is admissible with
respect to all queried functions (and `F.null`). -/
@[expose]
def indCpaExperiment [DecidableEq Y] (E : SymmetricFE MSK Fn SK M C Y)
    (F : FE.Functionality Fn M Y)
    (A : SK → ProbOracleComp (indCpaOracleSpec Fn SK M C) Bool) (b : Bool) : Experiment := do
  let msk ← E.setup
  let skNull ← E.keyGen msk F.null
  let (guess, (fns, pairs)) ← ((A skNull).runState (indCpaOracle E msk b)).run ([], [])
  return guess && pairs.all (F.admissible fns)

/-- Key-generation query evaluation of `SymmetricFE.ssOracle`. -/
theorem ssOracle_inl (E : SymmetricFE MSK Fn SK M C Y) (msk : MSK) (f : Fn) (log : List Fn) :
    E.ssOracle msk (.inl f) log = (fun sk => (sk, log ++ [f])) <$> E.keyGen msk f := rfl

/-- Encryption query evaluation of `SymmetricFE.ssOracle`. -/
theorem ssOracle_inr (E : SymmetricFE MSK Fn SK M C Y) (msk : MSK) (m : M) (log : List Fn) :
    E.ssOracle msk (.inr m) log = (fun c => (c, log)) <$> E.encrypt msk m := rfl

/-- Expansion of `SymmetricFE.ssExperiment` into its monadic bind sequence. -/
theorem ssExperiment_eq [DecidableEq Y] (E : SymmetricFE MSK Fn SK M C Y)
    (F : FE.Functionality Fn M Y) (A : Adversary Fn SK M C σ) (b : Bool) :
    E.ssExperiment F A b = do
      let msk ← E.setup
      let skNull ← E.keyGen msk F.null
      let ((pair, state), log₁) ← ((A.choose skNull).runState (E.ssOracle msk)).run []
      let challenge ← E.encrypt msk (pair.select b)
      let (guess, log₂) ← ((A.guess state challenge).runState (E.ssOracle msk)).run log₁
      return guess && F.admissible log₂ pair := rfl

/-- Key-generation query evaluation of `SymmetricFE.indCpaOracle`. -/
theorem indCpaOracle_inl (E : SymmetricFE MSK Fn SK M C Y) (msk : MSK) (b : Bool) (f : Fn)
    (fns : List Fn) (pairs : List (MessagePair M)) :
    E.indCpaOracle msk b (.inl f) (fns, pairs) =
      (fun sk => (sk, (fns ++ [f], pairs))) <$> E.keyGen msk f := rfl

/-- Left-or-right challenge encryption query evaluation of `SymmetricFE.indCpaOracle`. -/
theorem indCpaOracle_inr (E : SymmetricFE MSK Fn SK M C Y) (msk : MSK) (b : Bool)
    (pair : MessagePair M) (fns : List Fn) (pairs : List (MessagePair M)) :
    E.indCpaOracle msk b (.inr pair) (fns, pairs) =
      (fun c => (c, (fns, pairs ++ [pair]))) <$> E.encrypt msk (pair.select b) := rfl

/-- Expansion of `SymmetricFE.indCpaExperiment` into its monadic bind sequence. -/
theorem indCpaExperiment_eq [DecidableEq Y] (E : SymmetricFE MSK Fn SK M C Y)
    (F : FE.Functionality Fn M Y)
    (A : SK → ProbOracleComp (indCpaOracleSpec Fn SK M C) Bool) (b : Bool) :
    E.indCpaExperiment F A b = do
      let msk ← E.setup
      let skNull ← E.keyGen msk F.null
      let (guess, (fns, pairs)) ← ((A skNull).runState (E.indCpaOracle msk b)).run ([], [])
      return guess && pairs.all (F.admissible fns) := rfl

private theorem pmf_bind_congr {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a (Function.mem_support.mpr ha)]

/-- If every supported challenge pair emitted by `A.choose` induces identically distributed
ciphertexts under `E.encrypt msk`, then the single-challenge semantic-security experiments
`b = false` and `b = true` have identical output distributions. -/
theorem eval_ssExperiment_eq_of_encrypt_congr [DecidableEq Y]
    (E : SymmetricFE MSK Fn SK M C Y) (F : FE.Functionality Fn M Y)
    (A : Adversary Fn SK M C σ)
    (hA : ∀ msk ∈ (ProbComp.eval E.setup).support,
      ∀ skNull ∈ (ProbComp.eval (E.keyGen msk F.null)).support,
      ∀ out ∈ (ProbComp.eval (((A.choose skNull).runState (E.ssOracle msk)).run [])).support,
      ProbComp.eval (E.encrypt msk out.1.1.msg₀) = ProbComp.eval (E.encrypt msk out.1.1.msg₁)) :
    ProbComp.eval (E.ssExperiment F A false) = ProbComp.eval (E.ssExperiment F A true) := by
  simp only [ssExperiment, ProbComp.eval_bind]
  refine pmf_bind_congr (ProbComp.eval E.setup) fun msk hmsk => ?_
  refine pmf_bind_congr (ProbComp.eval (E.keyGen msk F.null)) fun skNull hskNull => ?_
  refine pmf_bind_congr
    (ProbComp.eval (((A.choose skNull).runState (E.ssOracle msk)).run []))
    fun out hout => ?_
  have henc :
      ProbComp.eval (E.encrypt msk out.1.1.msg₀) =
        ProbComp.eval (E.encrypt msk out.1.1.msg₁) :=
    hA msk hmsk skNull hskNull out hout
  simp only [MessagePair.select, Bool.cond_false, Bool.cond_true]
  rw [henc]

private theorem subset_pairs_of_mem_support_runWith_indCpaOracle {α : Type}
    (E : SymmetricFE MSK Fn SK M C Y) (msk : MSK) (b : Bool) :
    ∀ (p : ProbOracleComp (indCpaOracleSpec Fn SK M C) α)
      (fns : List Fn) (pairs : List (MessagePair M))
      {out : α × (List Fn × List (MessagePair M))},
      out ∈ (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (E.indCpaOracle msk b q s)) p (fns, pairs)).support →
      pairs ⊆ out.2.2 := by
  intro p
  induction p using OracleComp.induction with
  | pure a =>
    intro fns pairs out hout
    simp only [ProbOracleComp.runWith, OracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hout
    subst hout
    exact List.Subset.refl _
  | query_bind q cont ih =>
    intro fns pairs out hout
    simp only [ProbOracleComp.runWith] at hout
    rw [OracleComp.runWith_freeMBind, OracleComp.runWith_query, PMF.mem_support_bind_iff] at hout
    rcases hout with ⟨⟨r, fns', pairs'⟩, hr, hcont⟩
    have hstep : pairs ⊆ pairs' := by
      rcases q with n | (f | pair)
      · simp only [OracleComp.sumHandler, PMF.mem_support_map_iff, Prod.mk.injEq] at hr
        rcases hr with ⟨_, _, _, hpair_eq⟩
        exact hpair_eq.2 ▸ List.Subset.refl _
      · let r' : SK := r
        have hr' : (r', fns', pairs') ∈
            (ProbComp.eval ((fun sk => (sk, (fns ++ [f], pairs))) <$> E.keyGen msk f)).support :=
          hr
        rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hr'
        rcases hr' with ⟨_, _, hpair_eq⟩
        simp only [Prod.mk.injEq] at hpair_eq
        exact hpair_eq.2.2 ▸ List.Subset.refl _
      · let r' : C := r
        have hr' : (r', fns', pairs') ∈
            (ProbComp.eval
              ((fun c => (c, (fns, pairs ++ [pair]))) <$> E.encrypt msk (pair.select b))).support :=
          hr
        rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hr'
        rcases hr' with ⟨_, _, hpair_eq⟩
        simp only [Prod.mk.injEq] at hpair_eq
        exact hpair_eq.2.2 ▸ List.subset_append_left pairs [pair]
    exact List.Subset.trans hstep (ih r fns' pairs' hcont)

private theorem eval_runState_indCpaOracle_eq_of_encrypt_congr {α : Type}
    (E : SymmetricFE MSK Fn SK M C Y) (msk : MSK) :
    ∀ (p : ProbOracleComp (indCpaOracleSpec Fn SK M C) α)
      (fns : List Fn) (pairs : List (MessagePair M)),
      (∀ out ∈ (ProbComp.eval ((p.runState (E.indCpaOracle msk false)).run
          (fns, pairs))).support,
        ∀ pair ∈ out.2.2,
          ProbComp.eval (E.encrypt msk pair.msg₀) = ProbComp.eval (E.encrypt msk pair.msg₁)) →
      ProbComp.eval ((p.runState (E.indCpaOracle msk false)).run (fns, pairs)) =
      ProbComp.eval ((p.runState (E.indCpaOracle msk true)).run (fns, pairs)) := by
  intro p
  induction p using OracleComp.induction with
  | pure a =>
    intro fns pairs _
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]
  | query_bind qu cont ih =>
    intro fns pairs hp
    simp only [ProbOracleComp.eval_runState, ProbOracleComp.runWith] at hp ⊢
    rw [OracleComp.runWith_freeMBind, OracleComp.runWith_query,
      OracleComp.runWith_freeMBind, OracleComp.runWith_query]
    have hstep_eval :
        OracleComp.sumHandler
          (m := fun β => (List Fn × List (MessagePair M)) →
            PMF (β × (List Fn × List (MessagePair M))))
          (fun n state => PMF.map (fun x => (x, state)) (ProbComp.unifOracle n))
          (fun q state => (E.indCpaOracle msk false q state).eval) qu (fns, pairs) =
        OracleComp.sumHandler
          (m := fun β => (List Fn × List (MessagePair M)) →
            PMF (β × (List Fn × List (MessagePair M))))
          (fun n state => PMF.map (fun x => (x, state)) (ProbComp.unifOracle n))
          (fun q state => (E.indCpaOracle msk true q state).eval) qu (fns, pairs) := by
      rcases qu with m | (f | pair)
      · rfl
      · rfl
      · simp only [OracleComp.sumHandler, indCpaOracle, indCpaOracleSpec, ProbComp.eval_map]
        have hc₀ : (ProbComp.eval (E.encrypt msk (pair.select false))).support.Nonempty :=
          PMF.support_nonempty _
        rcases hc₀ with ⟨c₀, hc₀⟩
        have hz : (ProbOracleComp.runWith
            (fun q s => ProbComp.eval (E.indCpaOracle msk false q s))
            (cont c₀) (fns, pairs ++ [pair])).support.Nonempty :=
          PMF.support_nonempty _
        rcases hz with ⟨z, hz⟩
        have hmem_z : z ∈ (OracleComp.runWith
            (OracleComp.sumHandler
              (m := fun β => (List Fn × List (MessagePair M)) →
                PMF (β × (List Fn × List (MessagePair M))))
              (fun n state => PMF.map (fun x => (x, state)) (ProbComp.unifOracle n))
              (fun q state => (E.indCpaOracle msk false q state).eval))
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inr pair))) cont)
            (fns, pairs)).support := by
          rw [OracleComp.runWith_freeMBind, OracleComp.runWith_query, PMF.mem_support_bind_iff]
          refine ⟨(c₀, (fns, pairs ++ [pair])), ?_, hz⟩
          have hmem_c₀ : (c₀, (fns, pairs ++ [pair])) ∈
              (ProbComp.eval ((fun c => (c, (fns, pairs ++ [pair]))) <$>
                E.encrypt msk (pair.select false))).support := by
            rw [ProbComp.eval_map, PMF.mem_support_map_iff]
            exact ⟨c₀, hc₀, rfl⟩
          exact hmem_c₀
        have hsub := subset_pairs_of_mem_support_runWith_indCpaOracle E msk false (cont c₀) fns
          (pairs ++ [pair]) hz
        have hpair_mem : pair ∈ z.2.2 := hsub (by simp)
        have henc := hp z hmem_z pair hpair_mem
        simp only [MessagePair.select, Bool.cond_false, Bool.cond_true] at henc ⊢
        rw [henc]
    rw [hstep_eval]
    refine pmf_bind_congr _ fun x hx => ?_
    rcases x with ⟨r, fns', pairs'⟩
    have hcont_p : ∀ out ∈ (ProbComp.eval (((ProbOracleComp.runState (cont r)
        (E.indCpaOracle msk false))).run (fns', pairs'))).support,
        ∀ pair ∈ out.2.2,
          ProbComp.eval (E.encrypt msk pair.msg₀) = ProbComp.eval (E.encrypt msk pair.msg₁) := by
      intro out hout pair hpair
      refine hp out ?_ pair hpair
      rw [OracleComp.runWith_freeMBind, OracleComp.runWith_query, PMF.mem_support_bind_iff]
      rw [hstep_eval]
      rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith] at hout
      exact ⟨(r, fns', pairs'), hx, hout⟩
    simpa only [ProbOracleComp.eval_runState, ProbOracleComp.runWith] using
      ih r fns' pairs' hcont_p

/-- If every queried challenge pair emitted by `A` induces identically distributed ciphertexts
under `E.encrypt msk`, then the adaptive multi-challenge left-or-right IND-CPA experiments
`b = false` and `b = true` have identical output distributions. -/
theorem eval_indCpaExperiment_eq_of_encrypt_congr [DecidableEq Y]
    (E : SymmetricFE MSK Fn SK M C Y) (F : FE.Functionality Fn M Y)
    (A : SK → ProbOracleComp (indCpaOracleSpec Fn SK M C) Bool)
    (hA : ∀ msk ∈ (ProbComp.eval E.setup).support,
      ∀ skNull ∈ (ProbComp.eval (E.keyGen msk F.null)).support,
      ∀ out ∈ (ProbComp.eval (((A skNull).runState (E.indCpaOracle msk false)).run
        ([], []))).support,
      ∀ pair ∈ out.2.2,
        ProbComp.eval (E.encrypt msk pair.msg₀) = ProbComp.eval (E.encrypt msk pair.msg₁)) :
    ProbComp.eval (E.indCpaExperiment F A false) =
      ProbComp.eval (E.indCpaExperiment F A true) := by
  simp only [indCpaExperiment, ProbComp.eval_bind]
  refine pmf_bind_congr _ fun msk hmsk => ?_
  refine pmf_bind_congr _ fun skNull hskNull => ?_
  rw [eval_runState_indCpaOracle_eq_of_encrypt_congr E msk (A skNull) [] []
    (hA msk hmsk skNull hskNull)]

end SymmetricFE

/-- The two-variable quadratic polynomial functionality of Equation (1) (`main.tex:95-97`) as a
`Cslib.Crypto.FE.Functionality`, with the zero matrix as null identifier. -/
def sgpFunctionality (q m n : ℕ) :
    FE.Functionality (Matrix (Fin m) (Fin n) (ZMod q))
      ((Fin m → ZMod q) × (Fin n → ZMod q)) (ZMod q) where
  eval F xy := some (bilinearPoly F xy.1 xy.2)
  null := 0

/-- The symmetric private-key SGP scheme (`main.tex:94-107`) instantiated as a `SymmetricFE`
scheme over any bilinear pairing `e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT` with bijective target
generator map. -/
noncomputable def sgpFE {q m n : ℕ} [NeZero q] {G₀ G₁ GT : Type}
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) (g₀ : G₀) (g₁ : G₁) (gT : GT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT) :
    SymmetricFE (SGPMasterKey q m n)
      (Matrix (Fin m) (Fin n) (ZMod q)) (SGPFunctionalKey G₁ q m n)
      ((Fin m → ZMod q) × (Fin n → ZMod q)) (SGPCiphertext G₀ G₁ m n) (ZMod q) where
  setup := sgpGenerateMasterKey q m n
  keyGen msk F := pure ⟨F, sgpDeriveKey g₁ msk F⟩
  encrypt msk xy := sgpEncrypt g₀ g₁ msk xy.1 xy.2
  decrypt sk c := some (sgpDecryptScalar e gT hbij c sk.keyElem sk.funcMatrix)

/-- `SymmetricFE.Correct` for the bilinear-pairing SGP scheme (`main.tex:95-107`). -/
theorem sgpFE_correct {q m n : ℕ} [NeZero q] {G₀ G₁ GT : Type}
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) {g₀ : G₀} {g₁ : G₁} {gT : GT}
    (he : e g₀ g₁ = gT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT) :
    (sgpFE (m := m) (n := n) e g₀ g₁ gT hbij).Correct (sgpFunctionality q m n) := by
  intro msk hmsk F xy y hy sk hsk c hc
  simp only [sgpFunctionality, Option.some.injEq] at hy
  subst hy
  simp only [sgpFE, sgpGenerateMasterKey, sgpEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmsk hsk hc
  rcases hmsk with ⟨s, _, t, _, hmsk_eq⟩
  rcases hc with ⟨γ, _, W, _, hc_eq⟩
  subst hmsk_eq
  subst hsk
  subst hc_eq
  exact congrArg some (sgpDecryptScalar_encryptDet e he hbij ⟨s, t⟩ xy.1 xy.2 γ W F)

/-- Direct instantiation of SGP over an upstream `Cslib.Crypto.PairingGroupFamily` `P` at group
parameters `dP : P.G₀.Desc`. -/
noncomputable def sgpFEOfPairingFamily (P : PairingGroupFamily) (dP : P.G₀.Desc) (m n : ℕ) :
    SymmetricFE (SGPMasterKey (P.G₀.order dP) m n)
      (Matrix (Fin m) (Fin n) (ZMod (P.G₀.order dP)))
      (SGPFunctionalKey (P.G₁.Carrier dP) (P.G₀.order dP) m n)
      ((Fin m → ZMod (P.G₀.order dP)) × (Fin n → ZMod (P.G₀.order dP)))
      (SGPCiphertext (P.G₀.Carrier dP) (P.G₁.Carrier dP) m n) (ZMod (P.G₀.order dP)) :=
  sgpFE (P.pair dP) (P.G₀.generator dP) (P.G₁.generator dP) (P.GT.generator dP)
    (P.GT.toFamily.smul_generator_bijective dP)

/-- `SymmetricFE.Correct` for `sgpFEOfPairingFamily` on any
`Cslib.Crypto.PairingGroupFamily`. -/
theorem sgpFEOfPairingFamily_correct (P : PairingGroupFamily) (dP : P.G₀.Desc) (m n : ℕ) :
    (sgpFEOfPairingFamily P dP m n).Correct (sgpFunctionality (P.G₀.order dP) m n) :=
  sgpFE_correct (P.pair dP) (P.pair_generator dP) (P.GT.toFamily.smul_generator_bijective dP)

end SymmetricFEInterface

/-! ### Bounded Integer Discrete-Logarithm Recovery (Step 1(f), `main.tex:149`) -/

section BoundedDlog

/-- Computable bounded discrete-logarithm search in `GT` over the symmetric integer window
`[-B, B]`, matching integer-quantized decryption in SGP (`main.tex:149`). -/
def boundedDlog {q : ℕ} {GT : Type*} [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq GT]
    (B : ℕ) (gT h : GT) : Option ℤ :=
  (List.range (2 * B + 1)).findSome? fun (t : ℕ) =>
    let z : ℤ := (t : ℤ) - (B : ℤ)
    if ((z : ZMod q) • gT) = h then some z else none

/-- Centered lift `ZMod.valMinAbs` recovers any integer `z` satisfying `2 * |z| < q` without
modular wraparound. -/
theorem valMinAbs_intCast_eq {q : ℕ} [NeZero q] {z : ℤ} (hz : 2 * z.natAbs < q) :
    ((z : ZMod q)).valMinAbs = z := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩ <;> omega

/-- Exactness of computable `boundedDlog`: whenever `2 * B < q`, `|z| ≤ B`, and `α ↦ α • gT` is
injective on `ZMod q`, `boundedDlog B gT ((z : ZMod q) • gT) = some z`. -/
theorem boundedDlog_smul_eq {q : ℕ} {GT : Type*} [AddCommGroup GT] [Module (ZMod q) GT]
    [DecidableEq GT] {gT : GT} (hinj : Function.Injective fun α : ZMod q => α • gT)
    {B : ℕ} (hBq : 2 * B < q) {z : ℤ} (hz : |z| ≤ (B : ℤ)) :
    boundedDlog (q := q) B gT ((z : ZMod q) • gT) = some z := by
  unfold boundedDlog
  rw [List.findSome?_eq_some_iff]
  have hlow : -(B : ℤ) ≤ z := neg_le_of_abs_le hz
  have hhigh : z ≤ (B : ℤ) := le_of_abs_le hz
  let t₀ : ℕ := (z + B).toNat
  have ht₀_lt : t₀ < 2 * B + 1 := by omega
  have ht₀_eq : (t₀ : ℤ) - (B : ℤ) = z := by omega
  have huniq : ∀ t : ℕ, t < 2 * B + 1 →
      ((((t : ℤ) - (B : ℤ) : ℤ) : ZMod q) • gT = (z : ZMod q) • gT) →
      (t : ℤ) - (B : ℤ) = z := by
    intro t ht heq
    have hzmod : ((((t : ℤ) - (B : ℤ) : ℤ) : ZMod q)) = (z : ZMod q) := hinj heq
    have hdvd : (q : ℤ) ∣ (((t : ℤ) - (B : ℤ)) - z) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hzmod]
    rcases hdvd with ⟨k, hk⟩
    have hdiff_lt : |((t : ℤ) - (B : ℤ)) - z| < (q : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have hk0 : k = 0 := by
      by_contra hkne
      have habs : (q : ℤ) ≤ |(q : ℤ) * k| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
        have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
        nlinarith
      rw [← hk] at habs
      exact not_lt_of_ge habs hdiff_lt
    subst hk0
    simp only [mul_zero] at hk
    omega
  refine ⟨List.range t₀, t₀, (List.range (2 * B + 1)).drop (t₀ + 1), ?_, ?_, ?_⟩
  · have ht₀_len : t₀ < (List.range (2 * B + 1)).length := by
      simpa [List.length_range] using ht₀_lt
    have htake : (List.range (2 * B + 1)).take t₀ = List.range t₀ := by
      rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt ht₀_lt)]
    have hcons :
        List.range t₀ ++ t₀ :: (List.range (2 * B + 1)).drop (t₀ + 1) =
          (List.range (2 * B + 1)).take t₀ ++
            (List.range (2 * B + 1))[t₀]'ht₀_len :: (List.range (2 * B + 1)).drop (t₀ + 1) := by
      rw [htake, List.getElem_range]
    rw [hcons, ← List.drop_eq_getElem_cons ht₀_len, List.take_append_drop]
  · simp [ht₀_eq]
  · intro t ht
    rw [List.mem_range] at ht
    by_cases hmatch : ((((t : ℤ) - (B : ℤ) : ℤ) : ZMod q) • gT) = (z : ZMod q) • gT
    · exfalso
      have heq := huniq t (by omega) hmatch
      omega
    · exact ite_eq_right_iff.mpr fun h => absurd h hmatch

end BoundedDlog

end Papers.arxiv_2109_10606
