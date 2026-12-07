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
public import Papers.arxiv_2109_10606.NeuralNetwork
public import Papers.arxiv_2109_10606.SGPScheme
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# End-to-End FE-Based Credit Scoring Protocol, Exact Integer Recovery, and Kernel Privacy

This module formalizes the complete privacy-preserving credit scoring protocol of
Andolfo et al., *Privacy-preserving Credit Scoring via Functional Encryption* (`arXiv:2109.10606`,
Section 4, Steps 1(f) and 2–8, Equations (2)–(7), `main.tex:139-228`), connecting the neural
network algebra (`NeuralNetwork.lean`) and bilinear-pairing SGP scheme (`SGPScheme.lean`) to
`SymmetricFE`, `Cslib.Crypto.FE.Functionality`, and `Cslib.Crypto.PairingGroupFamily`.

## Main definitions

* `Papers.arxiv_2109_10606.creditScoringFunctionality`: the projected credit-scoring
  functionality `w, x ↦ squareElemWise (X * Pr) * w` as a `Cslib.Crypto.FE.Functionality`.
* `Papers.arxiv_2109_10606.creditScoringFE`,
  `Papers.arxiv_2109_10606.creditScoringFEOfPairingFamily`: full Steps 3–8 protocol instantiated
  as a `SymmetricFE` scheme (`GenerateMasterKey`, `Encrypt(X, X, msk)` + `projectEncryption`,
  `projectSecKey` + `DeriveKey(_, Diag_i)`, and `Decrypt(ProjC, feKey_i, Diag_i)`).
* `Papers.arxiv_2109_10606.protocolEvalGroup`, `Papers.arxiv_2109_10606.protocolEvalScalar`:
  deterministic Steps 4–8 evaluation helpers in `GT` and `ZMod q`.

## Main results

* `Papers.arxiv_2109_10606.creditScoringFE_correct`,
  `Papers.arxiv_2109_10606.creditScoringFEOfPairingFamily_correct`: `SymmetricFE.Correct`
  for the projected credit-scoring symmetric FE scheme.
* `Papers.arxiv_2109_10606.protocol_group_decrypt_eq_nnPrediction`,
  `Papers.arxiv_2109_10606.protocol_scalar_decrypt_eq_nnPrediction`: Steps 4–8 decryption
  recovers the exact neural network score of Equation (2) for every label `i`.
* `Papers.arxiv_2109_10606.protocol_int_boundedDlog_eq_nnPrediction`,
  `Papers.arxiv_2109_10606.protocol_int_softMax_eq_defaultProbabilities`: for integer-quantized
  inputs (Step 1(f), `main.tex:149`) with bounded scores `|score_i| ≤ B` (`2 * B < q`), computable
  bounded discrete-log recovery followed by `softMax` (Equation (4)) reproduces the exact plaintext
  `defaultProbabilities`.
* `Papers.arxiv_2109_10606.exists_distinct_borrower_same_projection`: whenever `d < n` (such as
  `d = 20 < 130 = n` in X-Margin, `main.tex:153`), every borrower vector collides with a distinct
  borrower under `Prᵀ *ᵥ ·` and hence under `projectEncryption`.
* `Papers.arxiv_2109_10606.creditScoringFE_advantage_ssExperiment_eq_zero_of_proj_eq`,
  `Papers.arxiv_2109_10606.creditScoringFE_advantage_indCpaExperiment_eq_zero_of_proj_eq`:
  unconditional zero advantage in both single-challenge `SymmetricFE.ssExperiment` and adaptive
  multi-challenge `SymmetricFE.indCpaExperiment` against any adversary whose challenge pairs share
  the same projected hidden vector `Prᵀ *ᵥ msg₀ = Prᵀ *ᵥ msg₁`.
-/

public section

namespace Papers.arxiv_2109_10606

open scoped Matrix BigOperators
open Cslib Cslib.Crypto

/-! ### Credit-Scoring `SymmetricFE` Instantiation (Steps 3–8, `main.tex:163-196`) -/

section CreditScoringFE

/-- The credit-scoring FE functionality parameterized by the trained first-layer weight matrix
`Pr : Matrix (Fin n) (Fin d) (ZMod q)`: given a label weight vector `w : Fin d → ZMod q` and a
borrower vector `x : Fin n → ZMod q`, evaluates the diagonal quadratic form
`(Prᵀ *ᵥ x)ᵀ * Diag(w) * (Prᵀ *ᵥ x)`. The null identifier `0` models zero intentional leakage. -/
def creditScoringFunctionality {q n d : ℕ} (Pr : Matrix (Fin n) (Fin d) (ZMod q)) :
    FE.Functionality (Fin d → ZMod q) (Fin n → ZMod q) (ZMod q) where
  eval w x := some (bilinearPoly (Matrix.diagonal w) (Prᵀ *ᵥ x) (Prᵀ *ᵥ x))
  null := 0

/-- Compatibility of `creditScoringFunctionality` with Equation (2) (`nnPrediction`): evaluating
on the `i`-th column of `D` and borrower row `X 0` returns `some (nnPrediction X Pr D 0 i)`. -/
theorem creditScoringFunctionality_eval_eq_nnPrediction {q n d l : ℕ}
    (X : Matrix (Fin 1) (Fin n) (ZMod q)) (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (D : Matrix (Fin d) (Fin l) (ZMod q)) (i : Fin l) :
    (creditScoringFunctionality Pr).eval (fun j => D j i) (fun r => X 0 r) =
      some (nnPrediction X Pr D 0 i) := by
  simp only [creditScoringFunctionality, ← labelDiag_eq_diagonal]
  exact congrArg some (nnPrediction_eq_bilinearPoly_projected X Pr D i).symm

/-- End-to-end credit-scoring protocol (Steps 3–8, `main.tex:163-196`) packaged as a
`SymmetricFE` scheme:
* `setup` runs `GenerateMasterKey` (Step 3), keeping `msk` secret from adversaries.
* `encrypt` runs `Encrypt(X, X, msk)` (Step 4) followed by `projectEncryption(c, Pr)` (Step 5).
* `keyGen` runs `projectSecKey(msk, Pr)` (Step 6) followed by `DeriveKey(ProjSecKey, Diag_i)`
  (Step 7).
* `decrypt` runs `Decrypt(ProjC, feKey_i, Diag_i)` (Step 8, Equation (3)). -/
noncomputable def creditScoringFE {q n d : ℕ} [NeZero q] {G₀ G₁ GT : Type}
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) (g₀ : G₀) (g₁ : G₁) (gT : GT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (Pr : Matrix (Fin n) (Fin d) (ZMod q)) :
    SymmetricFE (SGPMasterKey q n n)
      (Fin d → ZMod q) (SGPFunctionalKey G₁ q d d)
      (Fin n → ZMod q) (SGPCiphertext G₀ G₁ d d) (ZMod q) where
  setup := sgpGenerateMasterKey q n n
  keyGen msk w :=
    let projMsk := projectSecKey msk Pr
    let diagW := Matrix.diagonal w
    pure ⟨diagW, sgpDeriveKey g₁ projMsk diagW⟩
  encrypt msk x := (fun c => projectEncryption c Pr) <$> sgpEncrypt g₀ g₁ msk x x
  decrypt sk projC :=
    some (sgpDecryptScalar e gT hbij projC sk.keyElem sk.funcMatrix)

/-- `SymmetricFE.Correct` for the projected credit-scoring symmetric FE scheme
(`main.tex:163-196`). -/
theorem creditScoringFE_correct {q n d : ℕ} [NeZero q] {G₀ G₁ GT : Type}
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) {g₀ : G₀} {g₁ : G₁} {gT : GT}
    (he : e g₀ g₁ = gT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (Pr : Matrix (Fin n) (Fin d) (ZMod q)) :
    (creditScoringFE e g₀ g₁ gT hbij Pr).Correct (creditScoringFunctionality Pr) := by
  intro msk _hmsk w x y hy sk hsk projC hprojC
  simp only [creditScoringFunctionality, Option.some.injEq] at hy
  subst hy
  simp only [creditScoringFE, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.support_pure, Set.mem_singleton_iff] at hsk hprojC
  rw [PMF.mem_support_map_iff] at hprojC
  rcases hprojC with ⟨c, hc, hprojC_eq⟩
  rcases mem_support_sgpEncrypt hc with ⟨γ, W, hc_eq⟩
  subst hsk
  subst hc_eq
  subst hprojC_eq
  rw [projectEncryption_sgpEncryptDet]
  exact congrArg some
    (sgpDecryptScalar_encryptDet e he hbij (projectSecKey msk Pr) (Prᵀ *ᵥ x) (Prᵀ *ᵥ x)
      γ W (Matrix.diagonal w))

/-- Direct instantiation of `creditScoringFE` over an upstream `Cslib.Crypto.PairingGroupFamily`. -/
noncomputable def creditScoringFEOfPairingFamily (P : PairingGroupFamily) (dP : P.G₀.Desc)
    {n d : ℕ} (Pr : Matrix (Fin n) (Fin d) (ZMod (P.G₀.order dP))) :
    SymmetricFE (SGPMasterKey (P.G₀.order dP) n n)
      (Fin d → ZMod (P.G₀.order dP))
      (SGPFunctionalKey (P.G₁.Carrier dP) (P.G₀.order dP) d d)
      (Fin n → ZMod (P.G₀.order dP))
      (SGPCiphertext (P.G₀.Carrier dP) (P.G₁.Carrier dP) d d) (ZMod (P.G₀.order dP)) :=
  creditScoringFE (P.pair dP) (P.G₀.generator dP) (P.G₁.generator dP) (P.GT.generator dP)
    (P.GT.toFamily.smul_generator_bijective dP) Pr

/-- `SymmetricFE.Correct` for `creditScoringFEOfPairingFamily` on any
`Cslib.Crypto.PairingGroupFamily`. -/
theorem creditScoringFEOfPairingFamily_correct (P : PairingGroupFamily) (dP : P.G₀.Desc)
    {n d : ℕ} (Pr : Matrix (Fin n) (Fin d) (ZMod (P.G₀.order dP))) :
    (creditScoringFEOfPairingFamily P dP Pr).Correct (creditScoringFunctionality Pr) :=
  creditScoringFE_correct (P.pair dP) (P.pair_generator dP)
    (P.GT.toFamily.smul_generator_bijective dP) Pr

end CreditScoringFE

/-! ### End-to-End Correctness and Integer-Quantized Softmax Recovery -/

section EndToEnd

variable {q n d l : ℕ} {G₀ G₁ GT : Type*}
variable [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
variable [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]

/-- Execute Steps 4–8 of the credit-scoring protocol (`main.tex:168-196`) in the target group `GT`
for label `i`: encrypt `(X, X)` under `msk` with randomness `(γ, W)`, project the ciphertext and
master secret key through `Pr`, derive `feKey_i` for `Diag_i`, and run pairing decryption. -/
def protocolEvalGroup
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) (g₀ : G₀) (g₁ : G₁)
    (msk : SGPMasterKey q n n) (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
    (X : Matrix (Fin 1) (Fin n) (ZMod q)) (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (D : Matrix (Fin d) (Fin l) (ZMod q)) (i : Fin l) : GT :=
  let c := sgpEncryptDet g₀ g₁ msk (fun r => X 0 r) (fun r => X 0 r) γ W
  let projC := projectEncryption c Pr
  let projMsk := projectSecKey msk Pr
  let feKey := sgpDeriveKey g₁ projMsk (labelDiag D i)
  sgpDecryptGroup e projC feKey (labelDiag D i)

/-- Explicit expansion of `protocolEvalGroup` into the Steps 4–8 SGP primitives. -/
theorem protocolEvalGroup_eq
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) (g₀ : G₀) (g₁ : G₁)
    (msk : SGPMasterKey q n n) (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
    (X : Matrix (Fin 1) (Fin n) (ZMod q)) (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (D : Matrix (Fin d) (Fin l) (ZMod q)) (i : Fin l) :
    protocolEvalGroup e g₀ g₁ msk γ W X Pr D i =
      sgpDecryptGroup e
        (projectEncryption
          (sgpEncryptDet g₀ g₁ msk (fun r => X 0 r) (fun r => X 0 r) γ W) Pr)
        (sgpDeriveKey g₁ (projectSecKey msk Pr) (labelDiag D i))
        (labelDiag D i) := by rfl

/-- Execute Steps 4–8 of the credit-scoring protocol (`main.tex:168-196`) recovering the scalar
score in `ZMod q` for label `i`. -/
noncomputable def protocolEvalScalar
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) (g₀ : G₀) (g₁ : G₁) (gT : GT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (msk : SGPMasterKey q n n) (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
    (X : Matrix (Fin 1) (Fin n) (ZMod q)) (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (D : Matrix (Fin d) (Fin l) (ZMod q)) (i : Fin l) : ZMod q :=
  let c := sgpEncryptDet g₀ g₁ msk (fun r => X 0 r) (fun r => X 0 r) γ W
  let projC := projectEncryption c Pr
  let projMsk := projectSecKey msk Pr
  let feKey := sgpDeriveKey g₁ projMsk (labelDiag D i)
  sgpDecryptScalar e gT hbij projC feKey (labelDiag D i)

/-- End-to-end target-group correctness of Steps 4–8 (Equations (2), (3), (6), and (7),
`main.tex:155-196, 213-227`): encrypting borrower `X` as `(X, X)`, projecting the ciphertext
and master secret key by `Pr`, deriving `feKey_i` for `Diag_i`, and running pairing decryption
recovers `(nnPrediction X Pr D 0 i) • gT` in `GT`. -/
theorem protocol_group_decrypt_eq_nnPrediction
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) {g₀ : G₀} {g₁ : G₁} {gT : GT}
    (he : e g₀ g₁ = gT)
    (msk : SGPMasterKey q n n) (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
    (X : Matrix (Fin 1) (Fin n) (ZMod q)) (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (D : Matrix (Fin d) (Fin l) (ZMod q)) (i : Fin l) :
    protocolEvalGroup e g₀ g₁ msk γ W X Pr D i = nnPrediction X Pr D 0 i • gT := by
  rw [protocolEvalGroup_eq,
    projectEncryption_sgpEncryptDet g₀ g₁ msk (fun r => X 0 r) Pr γ W,
    sgpDecryptGroup_encryptDet e he, ← nnPrediction_eq_bilinearPoly_projected]

/-- End-to-end scalar correctness of Steps 4–8 in `ZMod q`. -/
theorem protocol_scalar_decrypt_eq_nnPrediction
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) {g₀ : G₀} {g₁ : G₁} {gT : GT}
    (he : e g₀ g₁ = gT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (msk : SGPMasterKey q n n) (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
    (X : Matrix (Fin 1) (Fin n) (ZMod q)) (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (D : Matrix (Fin d) (Fin l) (ZMod q)) (i : Fin l) :
    protocolEvalScalar e g₀ g₁ gT hbij msk γ W X Pr D i = nnPrediction X Pr D 0 i := by
  exact sgpDecryptScalar_eq_of_group_eq e hbij
    (protocol_group_decrypt_eq_nnPrediction e he msk γ W X Pr D i)

private theorem nnPrediction_intCast_zmod
    (X : Matrix (Fin 1) (Fin n) ℤ) (Pr : Matrix (Fin n) (Fin d) ℤ)
    (D : Matrix (Fin d) (Fin l) ℤ) (i : Fin l) :
    nnPrediction (X.map (Int.castRingHom (ZMod q))) (Pr.map (Int.castRingHom (ZMod q)))
        (D.map (Int.castRingHom (ZMod q))) 0 i =
      ((nnPrediction X Pr D 0 i : ℤ) : ZMod q) := by
  have hmap := nnPrediction_map (Int.castRingHom (ZMod q)) X Pr D
  simpa [Matrix.map_apply] using (congrFun (congrFun hmap 0) i).symm

/-- End-to-end computable integer recovery (Step 1(f) + Steps 4–8, `main.tex:149, 168-196`):
when integer-quantized borrower data `X`, first-layer weights `Pr`, and hidden-layer weights `D`
have score magnitude bounded by `B` with `2 * B < q`, computable `boundedDlog B` on the decrypted
target-group element recovers `some (nnPrediction X Pr D 0 i)` exactly in `ℤ`. -/
theorem protocol_int_boundedDlog_eq_nnPrediction [DecidableEq GT]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) {g₀ : G₀} {g₁ : G₁} {gT : GT}
    (he : e g₀ g₁ = gT)
    (hinj : Function.Injective fun α : ZMod q => α • gT)
    {B : ℕ} (hBq : 2 * B < q)
    (msk : SGPMasterKey q n n) (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
    (X : Matrix (Fin 1) (Fin n) ℤ) (Pr : Matrix (Fin n) (Fin d) ℤ)
    (D : Matrix (Fin d) (Fin l) ℤ) (i : Fin l)
    (hbound : |nnPrediction X Pr D 0 i| ≤ (B : ℤ)) :
    boundedDlog (q := q) B gT
      (protocolEvalGroup e g₀ g₁ msk γ W (X.map (Int.castRingHom (ZMod q)))
        (Pr.map (Int.castRingHom (ZMod q))) (D.map (Int.castRingHom (ZMod q))) i) =
      some (nnPrediction X Pr D 0 i) := by
  rw [protocol_group_decrypt_eq_nnPrediction e he, nnPrediction_intCast_zmod]
  exact boundedDlog_smul_eq hinj hBq hbound

/-- End-to-end centered-lift integer recovery via `ZMod.valMinAbs` (Step 1(f) + Steps 4–8). -/
theorem protocol_int_valMinAbs_eq_nnPrediction [NeZero q]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) {g₀ : G₀} {g₁ : G₁} {gT : GT}
    (he : e g₀ g₁ = gT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (msk : SGPMasterKey q n n) (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
    (X : Matrix (Fin 1) (Fin n) ℤ) (Pr : Matrix (Fin n) (Fin d) ℤ)
    (D : Matrix (Fin d) (Fin l) ℤ) (i : Fin l)
    (hbound : 2 * (nnPrediction X Pr D 0 i).natAbs < q) :
    (protocolEvalScalar e g₀ g₁ gT hbij msk γ W (X.map (Int.castRingHom (ZMod q)))
      (Pr.map (Int.castRingHom (ZMod q))) (D.map (Int.castRingHom (ZMod q))) i).valMinAbs =
      nnPrediction X Pr D 0 i := by
  rw [protocol_scalar_decrypt_eq_nnPrediction e he hbij, nnPrediction_intCast_zmod]
  exact valMinAbs_intCast_eq hbound

/-- Full end-to-end credit-scoring equivalence (Step 1(f) + Step 2 Eq. (2) + Steps 3–8 Eq. (3)–(4)
+ Section 4.2 Eq. (5)–(7)): recovering the integer scores from the projected FE decryption via
`ZMod.valMinAbs` (or equivalently `boundedDlog`), casting to `ℝ`, and applying `softMax` yields
the exact same `DefaultProbabilities` as running the plaintext neural network over `ℝ`. -/
theorem protocol_int_softMax_eq_defaultProbabilities [NeZero q]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) {g₀ : G₀} {g₁ : G₁} {gT : GT}
    (he : e g₀ g₁ = gT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (msk : SGPMasterKey q n n) (γ : ZMod q) (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q))
    (X : Matrix (Fin 1) (Fin n) ℤ) (Pr : Matrix (Fin n) (Fin d) ℤ)
    (D : Matrix (Fin d) (Fin l) ℤ)
    (hbound : ∀ i : Fin l, 2 * (nnPrediction X Pr D 0 i).natAbs < q) :
    softMax (fun i : Fin l =>
      ((protocolEvalScalar e g₀ g₁ gT hbij msk γ W (X.map (Int.castRingHom (ZMod q)))
        (Pr.map (Int.castRingHom (ZMod q)))
        (D.map (Int.castRingHom (ZMod q))) i).valMinAbs : ℝ)) =
      defaultProbabilities (X.map (Int.castRingHom ℝ)) (Pr.map (Int.castRingHom ℝ))
        (D.map (Int.castRingHom ℝ)) := by
  rw [defaultProbabilities_eq_softMax]
  congr 1
  ext i
  rw [protocol_int_valMinAbs_eq_nnPrediction e he hbij msk γ W X Pr D i (hbound i)]
  have hmap := nnPrediction_map (Int.castRingHom ℝ) X Pr D
  simpa [Matrix.map_apply] using congrFun (congrFun hmap 0) i

end EndToEnd

/-! ### Projection-Kernel Privacy, `SymmetricFE.ssExperiment`, and `SymmetricFE.indCpaExperiment` -/

section Privacy

/-- Two borrower records with the same hidden-layer projection `Prᵀ *ᵥ x₀ = Prᵀ *ᵥ x₁` induce
identically distributed projected ciphertexts in `creditScoringFE`. -/
theorem creditScoringFE_encrypt_eq_of_proj_eq {q n d : ℕ} [NeZero q] {G₀ G₁ GT : Type}
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) (g₀ : G₀) (g₁ : G₁) (gT : GT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (msk : SGPMasterKey q n n) {x₀ x₁ : Fin n → ZMod q}
    (hproj : Prᵀ *ᵥ x₀ = Prᵀ *ᵥ x₁) :
    ProbComp.eval ((creditScoringFE e g₀ g₁ gT hbij Pr).encrypt msk x₀) =
      ProbComp.eval ((creditScoringFE e g₀ g₁ gT hbij Pr).encrypt msk x₁) := by
  simp only [creditScoringFE]
  rw [eval_projectEncryption_sgpEncrypt, eval_projectEncryption_sgpEncrypt, hproj]

/-- Any pair of borrower records with equal hidden-layer projection `Prᵀ *ᵥ msg₀ = Prᵀ *ᵥ msg₁`
is admissible in `SymmetricFE.ssExperiment` and `SymmetricFE.indCpaExperiment` for every list
of queried label weight vectors. -/
theorem creditScoringFunctionality_admissible_of_proj_eq {q n d : ℕ}
    (Pr : Matrix (Fin n) (Fin d) (ZMod q)) (queried : List (Fin d → ZMod q))
    (pair : MessagePair (Fin n → ZMod q))
    (hproj : Prᵀ *ᵥ pair.msg₀ = Prᵀ *ᵥ pair.msg₁) :
    (creditScoringFunctionality Pr).admissible queried pair = true := by
  simp [FE.Functionality.admissible, creditScoringFunctionality, hproj]

/-- Negated borrower pairs `(x, -x)` are always admissible for `creditScoringFunctionality Pr`
regardless of which label weight vectors are queried. -/
theorem creditScoringFunctionality_admissible_neg {q n d : ℕ}
    (Pr : Matrix (Fin n) (Fin d) (ZMod q)) (queried : List (Fin d → ZMod q))
    (x : Fin n → ZMod q) :
    (creditScoringFunctionality Pr).admissible queried ⟨x, -x⟩ = true := by
  simp only [FE.Functionality.admissible, creditScoringFunctionality, List.all_cons,
    List.all_eq_true, decide_eq_true_eq, Option.some.injEq, Bool.and_eq_true]
  refine ⟨?_, fun w _ => ?_⟩
  · simp
  · rw [bilinearPoly_diagonal, bilinearPoly_diagonal]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mulVec_neg, Pi.neg_apply]
    ring

/-- Dimension-reduction collision (`d < n`, e.g., `d = 20 < 130 = n` in X-Margin, `main.tex:153`):
for every prime modulus `q`, every projection matrix `Pr : Matrix (Fin n) (Fin d) (ZMod q)`, and
every borrower record `x₀`, there exists a distinct borrower record `x₁ ≠ x₀` with identical
hidden-layer projection `Prᵀ *ᵥ x₁ = Prᵀ *ᵥ x₀` (and hence identical projected ciphertext
distributions for every master key). -/
theorem exists_distinct_borrower_same_projection {q n d : ℕ} [Fact q.Prime]
    (hdn : d < n) (Pr : Matrix (Fin n) (Fin d) (ZMod q)) (x₀ : Fin n → ZMod q) :
    ∃ x₁ : Fin n → ZMod q, x₁ ≠ x₀ ∧ Prᵀ *ᵥ x₁ = Prᵀ *ᵥ x₀ := by
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  have hcard : Fintype.card (Fin d → ZMod q) < Fintype.card (Fin n → ZMod q) := by
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_lt_pow_right hq hdn
  have hnotinj : ¬ Function.Injective (fun v : Fin n → ZMod q => Prᵀ *ᵥ v) := fun hinj =>
    not_lt_of_ge (Fintype.card_le_of_injective _ hinj) hcard
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨u, v, huv_proj, huv_ne⟩
  refine ⟨x₀ + (u - v), ?_, ?_⟩
  · intro heq
    have hdiff : u - v = 0 := add_left_cancel (heq.trans (add_zero x₀).symm)
    exact huv_ne (sub_eq_zero.mp hdiff)
  · rw [Matrix.mulVec_add, Matrix.mulVec_sub, huv_proj, sub_self, add_zero]

/-- Unconditional information-theoretic privacy on `ker Prᵀ` cosets in
`SymmetricFE.ssExperiment`: against any symmetric-key adversary `A` (receiving only `skNull`,
with oracle access to both `keyGen` and `encrypt`, never `msk`) whose challenge pairs satisfy
`Prᵀ *ᵥ pair.msg₀ = Prᵀ *ᵥ pair.msg₁`, the two semantic-security experiments (`b = false` and
`b = true`) have identical output distributions. -/
theorem creditScoringFE_eval_ssExperiment_eq_of_proj_eq {q n d : ℕ} [NeZero q]
    {G₀ G₁ GT σ : Type}
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) (g₀ : G₀) (g₁ : G₁) (gT : GT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (A : SymmetricFE.Adversary (Fin d → ZMod q) (SGPFunctionalKey G₁ q d d)
      (Fin n → ZMod q) (SGPCiphertext G₀ G₁ d d) σ)
    (hA : ∀ msk ∈ (ProbComp.eval (creditScoringFE e g₀ g₁ gT hbij Pr).setup).support,
      ∀ skNull ∈ (ProbComp.eval
        ((creditScoringFE e g₀ g₁ gT hbij Pr).keyGen msk
          (creditScoringFunctionality Pr).null)).support,
      ∀ out ∈ (ProbComp.eval
        (((A.choose skNull).runState
          ((creditScoringFE e g₀ g₁ gT hbij Pr).ssOracle msk)).run [])).support,
      Prᵀ *ᵥ out.1.1.msg₀ = Prᵀ *ᵥ out.1.1.msg₁) :
    ProbComp.eval ((creditScoringFE e g₀ g₁ gT hbij Pr).ssExperiment
      (creditScoringFunctionality Pr) A false) =
    ProbComp.eval ((creditScoringFE e g₀ g₁ gT hbij Pr).ssExperiment
      (creditScoringFunctionality Pr) A true) :=
  SymmetricFE.eval_ssExperiment_eq_of_encrypt_congr _ _ A fun msk hmsk skNull hskNull out hout =>
    creditScoringFE_encrypt_eq_of_proj_eq e g₀ g₁ gT hbij Pr msk
      (hA msk hmsk skNull hskNull out hout)

/-- Unconditional zero semantic-security advantage in `SymmetricFE.ssExperiment` against any
symmetric-key adversary whose challenge pairs share the same hidden-layer projection. -/
theorem creditScoringFE_advantage_ssExperiment_eq_zero_of_proj_eq {q n d : ℕ} [NeZero q]
    {G₀ G₁ GT σ : Type}
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) (g₀ : G₀) (g₁ : G₁) (gT : GT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (A : SymmetricFE.Adversary (Fin d → ZMod q) (SGPFunctionalKey G₁ q d d)
      (Fin n → ZMod q) (SGPCiphertext G₀ G₁ d d) σ)
    (hA : ∀ msk ∈ (ProbComp.eval (creditScoringFE e g₀ g₁ gT hbij Pr).setup).support,
      ∀ skNull ∈ (ProbComp.eval
        ((creditScoringFE e g₀ g₁ gT hbij Pr).keyGen msk
          (creditScoringFunctionality Pr).null)).support,
      ∀ out ∈ (ProbComp.eval
        (((A.choose skNull).runState
          ((creditScoringFE e g₀ g₁ gT hbij Pr).ssOracle msk)).run [])).support,
      Prᵀ *ᵥ out.1.1.msg₀ = Prᵀ *ᵥ out.1.1.msg₁) :
    Experiment.advantage
      ((creditScoringFE e g₀ g₁ gT hbij Pr).ssExperiment (creditScoringFunctionality Pr) A false)
      ((creditScoringFE e g₀ g₁ gT hbij Pr).ssExperiment (creditScoringFunctionality Pr) A true) =
      0 := by
  simp only [Experiment.advantage,
    creditScoringFE_eval_ssExperiment_eq_of_proj_eq e g₀ g₁ gT hbij Pr A hA, Game.advantage_self]

/-- Unconditional information-theoretic privacy on `ker Prᵀ` cosets in the adaptive
multi-challenge left-or-right IND-CPA game `SymmetricFE.indCpaExperiment`: against any
symmetric-key adversary `A` whose queried pairs satisfy `Prᵀ *ᵥ pair.msg₀ = Prᵀ *ᵥ pair.msg₁`,
the two IND-CPA experiments (`b = false` and `b = true`) have identical output distributions. -/
theorem creditScoringFE_eval_indCpaExperiment_eq_of_proj_eq {q n d : ℕ} [NeZero q]
    {G₀ G₁ GT : Type}
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) (g₀ : G₀) (g₁ : G₁) (gT : GT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (A : SGPFunctionalKey G₁ q d d → ProbOracleComp
      (SymmetricFE.indCpaOracleSpec (Fin d → ZMod q) (SGPFunctionalKey G₁ q d d)
        (Fin n → ZMod q) (SGPCiphertext G₀ G₁ d d)) Bool)
    (hA : ∀ msk ∈ (ProbComp.eval (creditScoringFE e g₀ g₁ gT hbij Pr).setup).support,
      ∀ skNull ∈ (ProbComp.eval
        ((creditScoringFE e g₀ g₁ gT hbij Pr).keyGen msk
          (creditScoringFunctionality Pr).null)).support,
      ∀ out ∈ (ProbComp.eval
        (((A skNull).runState
          ((creditScoringFE e g₀ g₁ gT hbij Pr).indCpaOracle msk false)).run ([], []))).support,
      ∀ pair ∈ out.2.2, Prᵀ *ᵥ pair.msg₀ = Prᵀ *ᵥ pair.msg₁) :
    ProbComp.eval ((creditScoringFE e g₀ g₁ gT hbij Pr).indCpaExperiment
      (creditScoringFunctionality Pr) A false) =
    ProbComp.eval ((creditScoringFE e g₀ g₁ gT hbij Pr).indCpaExperiment
      (creditScoringFunctionality Pr) A true) :=
  SymmetricFE.eval_indCpaExperiment_eq_of_encrypt_congr _ _ A
    fun msk hmsk skNull hskNull out hout pair hpair =>
      creditScoringFE_encrypt_eq_of_proj_eq e g₀ g₁ gT hbij Pr msk
        (hA msk hmsk skNull hskNull out hout pair hpair)

/-- Unconditional zero advantage in the adaptive multi-challenge left-or-right IND-CPA game
`SymmetricFE.indCpaExperiment` against any symmetric-key adversary whose queried challenge pairs
share the same hidden-layer projection. -/
theorem creditScoringFE_advantage_indCpaExperiment_eq_zero_of_proj_eq {q n d : ℕ} [NeZero q]
    {G₀ G₁ GT : Type}
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
    [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
    (e : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) (g₀ : G₀) (g₁ : G₁) (gT : GT)
    (hbij : Function.Bijective fun α : ZMod q => α • gT)
    (Pr : Matrix (Fin n) (Fin d) (ZMod q))
    (A : SGPFunctionalKey G₁ q d d → ProbOracleComp
      (SymmetricFE.indCpaOracleSpec (Fin d → ZMod q) (SGPFunctionalKey G₁ q d d)
        (Fin n → ZMod q) (SGPCiphertext G₀ G₁ d d)) Bool)
    (hA : ∀ msk ∈ (ProbComp.eval (creditScoringFE e g₀ g₁ gT hbij Pr).setup).support,
      ∀ skNull ∈ (ProbComp.eval
        ((creditScoringFE e g₀ g₁ gT hbij Pr).keyGen msk
          (creditScoringFunctionality Pr).null)).support,
      ∀ out ∈ (ProbComp.eval
        (((A skNull).runState
          ((creditScoringFE e g₀ g₁ gT hbij Pr).indCpaOracle msk false)).run ([], []))).support,
      ∀ pair ∈ out.2.2, Prᵀ *ᵥ pair.msg₀ = Prᵀ *ᵥ pair.msg₁) :
    Experiment.advantage
      ((creditScoringFE e g₀ g₁ gT hbij Pr).indCpaExperiment
        (creditScoringFunctionality Pr) A false)
      ((creditScoringFE e g₀ g₁ gT hbij Pr).indCpaExperiment
        (creditScoringFunctionality Pr) A true) =
      0 := by
  simp only [Experiment.advantage,
    creditScoringFE_eval_indCpaExperiment_eq_of_proj_eq e g₀ g₁ gT hbij Pr A hA,
    Game.advantage_self]

end Privacy

end Papers.arxiv_2109_10606
