module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Engineering
   geometrically flat Chern bands with Fubini-Study K\"ahler structure", arXiv:2107.09039 (v2),
   https://arxiv.org/abs/2107.09039, DOI: https://doi.org/10.1103/PhysRevB.104.115160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09039.BergmanAsymptotics
public import Papers.arxiv_2107_09039.ExplicitModel
public import Papers.arxiv_2107_09039.KahlerBands
public import Papers.arxiv_2107_09039.NoGoTheorem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Kähler Band Bridge, Exact Chern Number, and No-Go Specialization

Bridge between the Bergman/Fubini–Study holomorphic projector construction of Sections 5–6 and
the Kähler/flat-Kähler band geometry of Section 3 and Appendix C in Mera and Ozawa
(`arXiv:2107.09039v2`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Projector ↔ Bergman/Kähler geometry bridge**: for any entire nowhere-simultaneously-vanishing
   frame `a : Fin n → ℂ → ℂ`, `holoBandProjector a τ` is `j_τ`-holomorphic via the rank-1
   derivative identities `P * D P = r⁻¹ • |v⟩⟨w_η|` and `D P * P = r⁻¹ • |w_η⟩⟨v|`, and satisfies
   `Q_{01} = τ * ∂∂̄ log ∑|a_j|²`, `ω_{12} = pullbackFSSymp12`, `g = pullbackFSMetric`,
   `F_{12} = 2i ω_{12}`, and `det g = ω_{12}²`, matching `fubiniStudyPullbackDensity`; plus
   unconditional strict positivity `0 < pullbackFSSymp12 (explicitThetaBasis p τ) τ k` and
   Kähler-band proof `IsKahlerBand p (explicitBandProjector p τ)` for every `p ≥ 3`.
2. **2D periodic `ddbar` vanishing & exact Chern numbers**: vanishing of the Brillouin-zone
   integral of `Re(ddbarCoeff τ φ)` for `C²` doubly `2π`-periodic `φ`, yielding Chern number `-C`
   (and `-p` for `explicitBandProjector p τ`).
3. **No-go specialization**: `¬ IsFlatKahlerBand n (holoBandProjector a τ)` for finite-band
   projectively periodic holomorphic frames, and `¬ IsFlatKahlerBand p (explicitBandProjector p τ)`
   for all `p ≥ 2`.
4. **Sharp `p = 2` boundary**: `explicitBandProjector 2 τ` is a non-constant quasi-Kähler band
   with metric degeneration at `k = 0` (`¬ IsKahlerBand 2 (explicitBandProjector 2 τ)`).
-/

namespace Papers.arxiv_2107_09039

public section
noncomputable section

open ComplexConjugate Finset Matrix Projectivization
open scoped ContDiff UpperHalfPlane

/-! ### 1. Projector ↔ Bergman/Kähler Geometry Bridge -/

private lemma fderiv_pi_eval {ι E : Type*} {F' : ι → Type*}
    [(i : ι) → NormedAddCommGroup (F' i)] [(i : ι) → NormedSpace ℝ (F' i)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → (i : ι) → F' i} {k v : E}
    (hΦ : DifferentiableAt ℝ Φ k) (i : ι) : fderiv ℝ (fun x ↦ Φ x i) k v = fderiv ℝ Φ k v i := by
  simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (fderiv_apply hΦ i) v

private lemma differentiableAt_matrix_iff {n : ℕ}
    {A : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ} :
    DifferentiableAt ℝ A k ↔ ∀ a b, DifferentiableAt ℝ (fun x ↦ A x a b) k :=
  ⟨fun h a b ↦ (differentiableAt_pi.mp ((differentiableAt_pi.mp h) a)) b,
   fun h ↦ differentiableAt_pi.2 fun a ↦ differentiableAt_pi.2 fun b ↦ h a b⟩

private lemma fderiv_matrix_entry {n : ℕ} {A : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k v : Fin 2 → ℝ} (hA : DifferentiableAt ℝ A k) (a b : Fin n) :
    fderiv ℝ A k v a b = fderiv ℝ (fun x ↦ A x a b) k v := by
  rw [fderiv_pi_eval ((differentiableAt_pi.mp hA) a) b, fderiv_pi_eval hA a]; rfl

private lemma fderiv_matrix_mul {n : ℕ}
    {A B : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k v : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ A k) (hB : DifferentiableAt ℝ B k) :
    fderiv ℝ (fun x ↦ A x * B x) k v = fderiv ℝ A k v * B k + A k * fderiv ℝ B k v := by
  have hAe := differentiableAt_matrix_iff.mp hA; have hBe := differentiableAt_matrix_iff.mp hB
  have hm : DifferentiableAt ℝ (fun x ↦ A x * B x) k := differentiableAt_matrix_iff.mpr fun a b ↦
    by simpa [Matrix.mul_apply] using DifferentiableAt.fun_sum fun c _ ↦ (hAe a c).mul (hBe c b)
  ext a b; rw [fderiv_matrix_entry hm a b, show (fun x ↦ (A x * B x) a b) =
    fun x ↦ ∑ c : Fin n, A x a c * B x c b from funext fun _ ↦ by simp [Matrix.mul_apply]]
  simpa [Matrix.add_apply, Matrix.mul_apply, fderiv_matrix_entry hA, fderiv_matrix_entry hB,
    Finset.sum_add_distrib, mul_comm, add_comm] using DFunLike.congr_fun (HasFDerivAt.fun_sum
    fun c (_ : c ∈ Finset.univ) ↦ (hAe a c).hasFDerivAt.mul (hBe c b).hasFDerivAt).fderiv v

private lemma fderiv_matrix_mulVec {n : ℕ}
    {A : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {w : (Fin 2 → ℝ) → Fin n → ℂ}
    {k v : Fin 2 → ℝ} (hA : DifferentiableAt ℝ A k) (hw : DifferentiableAt ℝ w k) :
    fderiv ℝ (fun x ↦ A x *ᵥ w x) k v = fderiv ℝ A k v *ᵥ w k + A k *ᵥ fderiv ℝ w k v := by
  have hAe := differentiableAt_matrix_iff.mp hA; have hwe := differentiableAt_pi.mp hw
  have hmv : DifferentiableAt ℝ (fun x ↦ A x *ᵥ w x) k := differentiableAt_pi.2 fun a ↦ by
    simpa [Matrix.mulVec, dotProduct] using DifferentiableAt.fun_sum fun c _ ↦ (hAe a c).mul (hwe c)
  ext a; rw [← fderiv_pi_eval hmv a, show (fun x ↦ (A x *ᵥ w x) a) =
    fun x ↦ ∑ c : Fin n, A x a c * w x c from funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]]
  simpa [Matrix.mulVec, dotProduct, fderiv_matrix_entry hA, fderiv_pi_eval hw,
    Finset.sum_add_distrib, mul_comm, add_comm] using DFunLike.congr_fun (HasFDerivAt.fun_sum
    fun c (_ : c ∈ Finset.univ) ↦ (hAe a c).hasFDerivAt.mul (hwe c).hasFDerivAt).fderiv v

private lemma fsHinner_eq_dotProduct_star {n : ℕ} (u v : Fin n → ℂ) :
    TauCeti.fsHinner u v = star v ⬝ᵥ u :=
  TauCeti.fsHinner_def u v ▸ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma fsHinner_self_ne_zero {n : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0) :
    TauCeti.fsHinner v v ≠ 0 := by
  rw [TauCeti.fsHinner_self_eq_sum_norm_sq, Complex.ofReal_ne_zero]
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
  exact (Finset.sum_pos' (fun j _ ↦ sq_nonneg ‖v j‖)
    ⟨a, Finset.mem_univ a, sq_pos_of_pos (norm_pos_iff.mpr ha)⟩).ne'

private lemma holoLift_contDiff {n : ℕ} {a : Fin n → ℂ → ℂ} (ha : ∀ j, Differentiable ℂ (a j))
    (τ : ℍ) : ContDiff ℝ ⊤ (fun k : Fin 2 → ℝ ↦ fun j : Fin n ↦ a j (toComplexCoord τ k)) :=
  contDiff_pi.2 fun j ↦ by
    have hj : ContDiff ℝ ⊤ (a j) := (((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
      (ha j).differentiableOn).contDiff (n := ⊤)).restrict_scalars ℝ
    exact (show (fun k : Fin 2 → ℝ ↦ a j (toComplexCoord τ k)) = a j ∘ complexCoordEquiv τ from
      funext fun k ↦ by simp) ▸ hj.comp (complexCoordEquiv τ).contDiff

private lemma holoLift_ne_zero {n : ℕ} {a : Fin n → ℂ → ℂ} (ha_nz : ∀ z, ∃ j, a j z ≠ 0) (τ : ℍ)
    (k : Fin 2 → ℝ) : (fun j : Fin n ↦ a j (toComplexCoord τ k)) ≠ 0 :=
  Function.ne_iff.mpr (ha_nz (toComplexCoord τ k))

private lemma fderiv_holoLift {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (τ : ℍ) (k η : Fin 2 → ℝ) :
    fderiv ℝ (fun x j ↦ a j (toComplexCoord τ x)) k η =
      toComplexCoord τ η • fun j : Fin n ↦ deriv (a j) (toComplexCoord τ k) := by
  have hv_diff : DifferentiableAt ℝ (fun x j ↦ a j (toComplexCoord τ x)) k :=
    (holoLift_contDiff ha τ).differentiable (by simp) k
  ext j; rw [← fderiv_pi_eval hv_diff j]
  have hcomp : (fun x : Fin 2 → ℝ ↦ a j (toComplexCoord τ x)) =
      a j ∘ fun x ↦ complexCoordEquiv τ x := funext fun x ↦ by simp
  have hda := ((ha j (complexCoordEquiv τ k)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp k
    (complexCoordEquiv τ).toContinuousLinearMap.hasFDerivAt
  rw [hcomp, hda.fderiv]; simp [complexCoordEquiv_apply]

private lemma differentiableAt_rankOneHermitianProjector {n : ℕ}
    {v : (Fin 2 → ℝ) → Fin n → ℂ} {k : Fin 2 → ℝ} (hv_diff : DifferentiableAt ℝ v k)
    (hv_ne : v k ≠ 0) :
    DifferentiableAt ℝ (fun k' ↦ TauCeti.rankOneHermitianProjector (v k')) k := by
  have hvc (a : Fin n) := (differentiableAt_pi.mp hv_diff) a
  have hden : DifferentiableAt ℝ (fun k' ↦ TauCeti.fsHinner (v k') (v k')) k := by
    rw [show (fun k' ↦ TauCeti.fsHinner (v k') (v k')) =
      fun k' ↦ ∑ a : Fin n, v k' a * star (v k' a) from funext fun k' ↦ TauCeti.fsHinner_def _ _]
    exact DifferentiableAt.fun_sum fun a _ ↦
      (hvc a).mul (Complex.conjCLE.differentiableAt.comp k (hvc a))
  have hinv := ((hasDerivAt_inv (fsHinner_self_ne_zero hv_ne)).comp_hasFDerivAt k
    hden.hasFDerivAt).differentiableAt
  rw [differentiableAt_matrix_iff]; intro a b
  rw [show (fun k' ↦ TauCeti.rankOneHermitianProjector (v k') a b) =
    fun k' ↦ (v k' a * star (v k' b)) * (TauCeti.fsHinner (v k') (v k'))⁻¹ from funext fun k' ↦ by
      rw [TauCeti.rankOneHermitianProjector_apply, fsHinner_eq_dotProduct_star, div_eq_mul_inv]]
  exact ((hvc a).mul (Complex.conjCLE.differentiableAt.comp k (hvc b))).mul hinv

private lemma holoBandProjector_differentiableAt {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_nz : ∀ z, ∃ j, a j z ≠ 0) (τ : ℍ) (k : Fin 2 → ℝ) :
    DifferentiableAt ℝ (holoBandProjector a τ) k :=
  (show holoBandProjector a τ = fun x ↦ TauCeti.rankOneHermitianProjector
    (fun j ↦ a j (toComplexCoord τ x)) from funext (holoBandProjector_apply a τ)) ▸
    differentiableAt_rankOneHermitianProjector ((holoLift_contDiff ha τ).differentiable (by simp) k)
      (holoLift_ne_zero ha_nz τ k)

private lemma holoBandProjector_mem_locus {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha_nz : ∀ z, ∃ j, a j z ≠ 0) (τ : ℍ) (k : Fin 2 → ℝ) :
    holoBandProjector a τ k ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ :=
  holoBandProjector_apply a τ k ▸ TauCeti.rankOneHermitianProjector_mem_hermitianProjectorLocus
    ((fsHinner_eq_dotProduct_star _ _).symm ▸ fsHinner_self_ne_zero (holoLift_ne_zero ha_nz τ k))

/-- Rank-1 directional derivative identities `D P(η) * P = r⁻¹ • |w_η⟩⟨v|` and
`P * D P(η) = r⁻¹ • |v⟩⟨w_η|` for a smooth nowhere-vanishing lift `v`. -/
theorem rankOneHermitianProjector_fderiv_mul_and_mul_fderiv {n : ℕ}
    {v : (Fin 2 → ℝ) → Fin n → ℂ} {k : Fin 2 → ℝ} (hv_diff : DifferentiableAt ℝ v k)
    (hv_ne : v k ≠ 0) (η : Fin 2 → ℝ) :
    let P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
      fun x ↦ TauCeti.rankOneHermitianProjector (v x)
    let r : ℂ := TauCeti.fsHinner (v k) (v k)
    let w : Fin n → ℂ := fderiv ℝ v k η - P k *ᵥ fderiv ℝ v k η
    fderiv ℝ P k η * P k = r⁻¹ • vecMulVec w (star (v k)) ∧
      P k * fderiv ℝ P k η = r⁻¹ • vecMulVec (v k) (star w) := by
  intro P r w; have hP_diff := differentiableAt_rankOneHermitianProjector hv_diff hv_ne
  have hs := TauCeti.isStarProjection_rankOneHermitianProjector (v k)
  have hr_eq : star (v k) ⬝ᵥ v k = r := (fsHinner_eq_dotProduct_star (v k) (v k)).symm
  have hmulVec_self : fderiv ℝ P k η *ᵥ v k + P k *ᵥ fderiv ℝ v k η = fderiv ℝ v k η := by
    have heq : (fun x ↦ P x *ᵥ v x) = v := funext fun x ↦ by
      by_cases hx : v x = 0; · simp [P, hx]
      · exact TauCeti.rankOneHermitianProjector_mulVec_self
          (by rw [← fsHinner_eq_dotProduct_star]; exact fsHinner_self_ne_zero hx)
    have h := DFunLike.congr_fun (congrArg (fun f ↦ fderiv ℝ f k) heq) η
    rwa [fderiv_matrix_mulVec hP_diff hv_diff] at h
  have hdp : fderiv ℝ P k η *ᵥ v k = w := eq_sub_of_add_eq hmulVec_self
  have hdPP : fderiv ℝ P k η * P k = r⁻¹ • vecMulVec w (star (v k)) := by
    have hPm : P k = r⁻¹ • vecMulVec (v k) (star (v k)) := by
      change TauCeti.rankOneHermitianProjector (v k) = _
      rw [TauCeti.rankOneHermitianProjector_def, hr_eq]
    rw [hPm, Matrix.mul_smul]; congr 1; ext a b
    simp only [Matrix.mul_apply, vecMulVec_apply, ← mul_assoc, ← Finset.sum_mul]
    change (fderiv ℝ P k η *ᵥ v k) a * star (v k b) = w a * star (v k b); rw [hdp]
  have hst : star (fderiv ℝ P k η) = fderiv ℝ P k η := by
    ext a b; rw [Matrix.star_apply, fderiv_matrix_entry hP_diff, fderiv_matrix_entry hP_diff]
    have hconj := (Complex.conjCLE.hasFDerivAt.comp k
      (differentiableAt_matrix_iff.mp hP_diff b a).hasFDerivAt).fderiv
    have heq : (⇑Complex.conjCLE ∘ fun x ↦ P x b a) = fun x ↦ P x a b := funext fun x ↦ by
      simpa [Matrix.star_apply] using congrFun (congrFun
        (TauCeti.isStarProjection_rankOneHermitianProjector (v x)).isSelfAdjoint.star_eq a) b
    rw [heq] at hconj; simpa using (DFunLike.congr_fun hconj η).symm
  have hsr : star r = r := by rw [← hr_eq]; simp [dotProduct, mul_comm]
  refine ⟨hdPP, ?_⟩
  calc P k * fderiv ℝ P k η = star (fderiv ℝ P k η * P k) := by
        rw [star_mul, hs.isSelfAdjoint.star_eq, hst]
    _ = r⁻¹ • vecMulVec (v k) (star w) := by
        rw [hdPP]; ext a b; simp [star_inv₀, hsr, vecMulVec_apply, mul_comm]

/-- Holomorphicity of `holoBandProjector a τ` with respect to `fun _ ↦ complexStructMat τ`. -/
theorem holoBandProjector_isJHolomorphic {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_nz : ∀ z, ∃ j, a j z ≠ 0) (τ : ℍ) :
    IsJHolomorphic (holoBandProjector a τ) (fun _ ↦ complexStructMat τ) := by
  rw [isJHolomorphic_iff]; intro k η
  let v : (Fin 2 → ℝ) → Fin n → ℂ := fun x j ↦ a j (toComplexCoord τ x)
  let P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ := fun x ↦ TauCeti.rankOneHermitianProjector (v x)
  have hv_diff : DifferentiableAt ℝ v k := (holoLift_contDiff ha τ).differentiable (by simp) k
  have hv_ne := holoLift_ne_zero ha_nz τ k
  have hP_diff := differentiableAt_rankOneHermitianProjector hv_diff hv_ne
  have hfd_v : fderiv ℝ v k (complexStructMat τ *ᵥ η) = Complex.I • fderiv ℝ v k η := by
    rw [fderiv_holoLift ha τ k, fderiv_holoLift ha τ k, toComplexCoord_apply, ← complexCoord_apply,
      complexCoord_complexStructMat, complexCoord_apply, ← toComplexCoord_apply, smul_smul]
  obtain ⟨hdPP_η, hPdP_η⟩ := rankOneHermitianProjector_fderiv_mul_and_mul_fderiv hv_diff hv_ne η
  obtain ⟨hdPP_ξ, hPdP_ξ⟩ :=
    rankOneHermitianProjector_fderiv_mul_and_mul_fderiv hv_diff hv_ne (complexStructMat τ *ᵥ η)
  have hw_eq : fderiv ℝ v k (complexStructMat τ *ᵥ η) -
      P k *ᵥ fderiv ℝ v k (complexStructMat τ *ᵥ η) =
      Complex.I • (fderiv ℝ v k η - P k *ᵥ fderiv ℝ v k η) := by
    rw [hfd_v, Matrix.mulVec_smul, smul_sub]
  have hdP_idem : fderiv ℝ P k (complexStructMat τ *ᵥ η) * P k +
      P k * fderiv ℝ P k (complexStructMat τ *ᵥ η) = fderiv ℝ P k (complexStructMat τ *ᵥ η) := by
    have heq : (fun x ↦ P x * P x) = P := funext fun x ↦
      (TauCeti.isStarProjection_rankOneHermitianProjector (v x)).isIdempotentElem
    have h := DFunLike.congr_fun (congrArg (fun f ↦ fderiv ℝ f k) heq) (complexStructMat τ *ᵥ η)
    rwa [fderiv_matrix_mul hP_diff hP_diff] at h
  have h1 : fderiv ℝ P k (complexStructMat τ *ᵥ η) * P k = Complex.I • (fderiv ℝ P k η * P k) := by
    rw [hdPP_ξ, hdPP_η, hw_eq]; ext i j; simp [vecMulVec_apply]; ring
  have h2 : P k * fderiv ℝ P k (complexStructMat τ *ᵥ η) =
      (-Complex.I) • (P k * fderiv ℝ P k η) := by
    rw [hPdP_ξ, hPdP_η, hw_eq, star_smul]; ext i j; simp [vecMulVec_apply]; ring
  rw [show holoBandProjector a τ = P from funext (holoBandProjector_apply a τ), ← hdP_idem, h1, h2]
  ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring

/-- Quantum geometric tensor of `holoBandProjector a τ` in terms of `ddbarCoeff`. -/
theorem quantumGeomTensor_holoBandProjector {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_nz : ∀ z, ∃ j, a j z ≠ 0) (τ : ℍ)
    (k : Fin 2 → ℝ) (i j : Fin 2) :
    quantumGeomTensor (holoBandProjector a τ) i j k =
      (if i = 0 then (1 : ℂ) else star (τ : ℂ)) * (if j = 0 then (1 : ℂ) else (τ : ℂ)) *
        ddbarCoeff τ (fun x ↦ Real.log (sumSqNorm a (toComplexCoord τ x))) k := by
  let v : (Fin 2 → ℝ) → Fin n → ℂ := fun x l ↦ a l (toComplexCoord τ x)
  have hP_eq : holoBandProjector a τ = fun x ↦ TauCeti.rankOneHermitianProjector (v x) :=
    funext (holoBandProjector_apply a τ)
  have hv_diff : DifferentiableAt ℝ v k := (holoLift_contDiff ha τ).differentiable (by simp) k
  let z := toComplexCoord τ k; let dv : Fin n → ℂ := fun l ↦ deriv (a l) z
  have hvd (m : Fin 2) : vecDeriv v m k = (if m = 0 then (1 : ℂ) else (τ : ℂ)) • dv := by
    rw [vecDeriv_apply, fderiv_holoLift ha τ k (Pi.single m 1)]
    fin_cases m <;> simp [toComplexCoord_apply, dv, z]
  have hvv : TauCeti.fsHinner (v k) (v k) = (sumSqNorm a z : ℂ) := by
    simp only [TauCeti.fsHinner_self_eq_sum_norm_sq, sumSqNorm_apply, Complex.ofReal_sum,
      ← Complex.normSq_eq_norm_sq]; rfl
  have hdvdv : TauCeti.fsHinner dv dv = (∑ l : Fin n, Complex.normSq (deriv (a l) z) : ℝ) := by
    simp only [TauCeti.fsHinner_self_eq_sum_norm_sq, Complex.ofReal_sum,
      ← Complex.normSq_eq_norm_sq]; rfl
  have hdvv : TauCeti.fsHinner dv (v k) = ∑ l : Fin n, deriv (a l) z * star (a l z) := rfl
  have hvdv : TauCeti.fsHinner (v k) dv = star (∑ l : Fin n, deriv (a l) z * star (a l z)) := by
    rw [← hdvv, Complex.star_def, TauCeti.conj_fsHinner]
  have hmul_conj : (∑ l : Fin n, deriv (a l) z * star (a l z)) *
      star (∑ l : Fin n, deriv (a l) z * star (a l z)) =
      (Complex.normSq (∑ l : Fin n, deriv (a l) z * star (a l z)) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  rw [hP_eq, quantumGeomTensor_rankOne hv_diff (holoLift_ne_zero ha_nz τ k) i j, hvd i, hvd j,
    TauCeti.fsHinner_smul_left, TauCeti.fsHinner_smul_right, TauCeti.fsHinner_smul_left,
    TauCeti.fsHinner_smul_right, hvv, hdvdv, hdvv, hvdv, ddbar_log_sumSqNorm ha τ (ha_nz z)]
  have hS0 : (sumSqNorm a (toComplexCoord τ k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sumSqNorm_pos (ha_nz (toComplexCoord τ k))).ne'
  dsimp only [z] at *; push_cast
  rw [← hmul_conj, apply_ite (starRingEnd ℂ), map_one, ← Complex.star_def]; field_simp [hS0]

/-- Exact geometric identities for `P := holoBandProjector a τ`:
`ω_{12} = pullbackFSSymp12`, `g = pullbackFSMetric = ω_{12} • η⁻¹(τ)`,
`F_{12} = 2i ω_{12}`, and `det g = ω_{12}²`. -/
theorem holoBandProjector_geometry {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_nz : ∀ z, ∃ j, a j z ≠ 0) (τ : ℍ) (k : Fin 2 → ℝ) :
    let P := holoBandProjector a τ
    berrySymplectic12 P k = pullbackFSSymp12 a τ k ∧
      quantumMetric P k = pullbackFSMetric a τ k ∧
      quantumMetric P k = pullbackFSSymp12 a τ k • invUnimodularMetric τ ∧
      berryCurvature P k = 2 * Complex.I * (pullbackFSSymp12 a τ k : ℂ) ∧
      (quantumMetric P k).det = (pullbackFSSymp12 a τ k) ^ 2 := by
  intro P
  have hdiff := holoBandProjector_differentiableAt ha ha_nz τ k
  have hloc := holoBandProjector_mem_locus ha_nz τ
  have hdd_eq : ddbarCoeff τ (fun x ↦ Real.log (sumSqNorm a (toComplexCoord τ x))) k =
      ((ddbarCoeff τ (fun x ↦ Real.log (sumSqNorm a (toComplexCoord τ x))) k).re : ℂ) :=
    Complex.ext rfl
      (by rw [ddbar_log_sumSqNorm ha τ (ha_nz (toComplexCoord τ k))]; exact Complex.ofReal_im _)
  have hw : berrySymplectic12 P k = pullbackFSSymp12 a τ k := by
    rw [berrySymplectic12_eq_quantumGeomTensor_im hdiff hloc,
      show quantumGeomTensor P 0 1 k = _ from quantumGeomTensor_holoBandProjector ha ha_nz τ k 0 1,
      hdd_eq, pullbackFSSymp12_apply]
    simp only [one_ne_zero, ↓reduceIte, one_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, UpperHalfPlane.coe_im]; ring
  have hmet1 : quantumMetric P k = pullbackFSMetric a τ k := by
    ext i j; rw [← quantumGeomTensor_re_eq_quantumMetric hdiff hloc i j,
      quantumGeomTensor_holoBandProjector ha ha_nz τ k i j, hdd_eq, pullbackFSMetric_apply]
    fin_cases i <;> fin_cases j <;> simp [Complex.normSq_apply] <;> ring
  have hmet2 : quantumMetric P k = pullbackFSSymp12 a τ k • invUnimodularMetric τ := by
    rw [hmet1]; ext i j
    simp only [pullbackFSMetric_apply, Matrix.smul_apply, smul_eq_mul, pullbackFSSymp12_apply,
      invUnimodularMetric_apply]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [τ.im_pos.ne']
  have hcurv : berryCurvature P k = 2 * Complex.I * (pullbackFSSymp12 a τ k : ℂ) := by
    rw [berryCurvature_eq_two_mul_I_mul_im hdiff hloc,
      ← berrySymplectic12_eq_quantumGeomTensor_im hdiff hloc, hw]
  exact ⟨hw, hmet1, hmet2, hcurv,
    by rw [hmet2, Matrix.det_smul, Fintype.card_fin, det_invUnimodularMetric, mul_one]⟩

private lemma contDiff_sumSqNorm {n : ℕ} {a : Fin n → ℂ → ℂ} (ha : ∀ j, Differentiable ℂ (a j)) :
    ContDiff ℝ 2 (sumSqNorm a) :=
  (show sumSqNorm a = fun w ↦ ∑ j : Fin n, Complex.normSq (a j w) from
    funext (sumSqNorm_apply a)) ▸ ContDiff.sum fun j _ ↦ by
      have hj : ContDiff ℝ 2 (a j) := (((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
        (ha j).differentiableOn).contDiff (n := 2)).restrict_scalars ℝ
      exact (show (fun w : ℂ ↦ Complex.normSq (a j w)) = fun w ↦ (a j w).re ^ 2 + (a j w).im ^ 2
        from funext fun w ↦ by simp [Complex.normSq_apply, sq]) ▸
        ((Complex.reCLM.contDiff.comp hj).pow 2).add ((Complex.imCLM.contDiff.comp hj).pow 2)

/-- Equality between `pullbackFSSymp12 a τ k` and
`fubiniStudyPullbackDensity a τ (toComplexCoord τ k)`. -/
theorem pullbackFSSymp12_eq_fubiniStudyPullbackDensity {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (τ : ℍ) {k : Fin 2 → ℝ}
    (hz : ∃ j, a j (toComplexCoord τ k) ≠ 0) :
    pullbackFSSymp12 a τ k = fubiniStudyPullbackDensity a τ (toComplexCoord τ k) := by
  let u : ℂ → ℝ := fun w ↦ Real.log (sumSqNorm a w)
  have hu_sm : ContDiffAt ℝ 2 u (toComplexCoord τ k) :=
    (contDiff_sumSqNorm ha).contDiffAt.log (sumSqNorm_pos hz).ne'
  have hcomp : ((fun x ↦ (Real.log (sumSqNorm a (toComplexCoord τ x)) : ℂ)) ∘
      (complexCoordEquiv τ).symm) = fun y ↦ (u y : ℂ) := funext fun y ↦ by
    rw [Function.comp_apply, complexCoordEquiv_symm_apply, toComplexCoord_fromComplexCoord]
  have hbar : ((dDzBar τ fun x ↦ (Real.log (sumSqNorm a (toComplexCoord τ x)) : ℂ)) ∘
      (complexCoordEquiv τ).symm) = fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (u y : ℂ)) w 1 :=
    funext fun w ↦ by rw [Function.comp_apply, dDzBar_apply, complexCoordEquiv_symm_apply,
      toComplexCoord_fromComplexCoord, hcomp]
  rw [pullbackFSSymp12_apply, ddbarCoeff_apply, dDz_apply, hbar,
    wirtinger_conjWirtinger_eq_quarter_laplacian hu_sm, Complex.ofReal_re,
    fubiniStudyPullbackDensity_apply, show (fun w ↦ Real.log (∑ j : Fin n,
      Complex.normSq (a j w))) = u from funext fun w ↦ by simp [u, sumSqNorm_apply]]; ring

/-- Doubly `2π`-periodic holomorphic frame `a` defines a smooth band projector. -/
theorem holoBandProjector_isSmoothBandProjector {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_nz : ∀ z, ∃ j, a j z ≠ 0) (τ : ℍ)
    (hper : ∀ (k : Fin 2 → ℝ) (m₁ m₂ : ℤ), holoBandProjector a τ
        (fun i ↦ k i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) =
        holoBandProjector a τ k) : IsSmoothBandProjector n (holoBandProjector a τ) := by
  let v : (Fin 2 → ℝ) → Fin n → ℂ := fun x j ↦ a j (toComplexCoord τ x)
  have hv_sm : ContDiff ℝ ⊤ v := holoLift_contDiff ha τ
  refine (isSmoothBandProjector_iff n _).mpr ⟨?_, hper, holoBandProjector_mem_locus ha_nz τ⟩
  rw [show holoBandProjector a τ = fun x ↦ TauCeti.rankOneHermitianProjector (v x) from
    funext (holoBandProjector_apply a τ)]
  refine contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_
  have hcomp (l : Fin n) := (contDiff_apply ℝ (fun _ ↦ ℂ) l).comp hv_sm
  have hden : ContDiff ℝ ⊤ (fun k ↦ TauCeti.fsHinner (v k) (v k)) :=
    (show (fun k ↦ TauCeti.fsHinner (v k) (v k)) = fun k ↦ ∑ l : Fin n, v k l * star (v k l)
      from funext fun k ↦ TauCeti.fsHinner_def _ _) ▸
      ContDiff.sum fun l _ ↦ (hcomp l).mul (Complex.conjCLE.contDiff.comp (hcomp l))
  rw [show (fun k ↦ TauCeti.rankOneHermitianProjector (v k) i j) =
    fun k ↦ (v k i * star (v k j)) * (TauCeti.fsHinner (v k) (v k))⁻¹ from funext fun k' ↦ by
      rw [TauCeti.rankOneHermitianProjector_apply, fsHinner_eq_dotProduct_star, div_eq_mul_inv]]
  exact ((hcomp i).mul (Complex.conjCLE.contDiff.comp (hcomp j))).mul
    (hden.inv fun k ↦ fsHinner_self_ne_zero (holoLift_ne_zero ha_nz τ k))

private lemma proj_periodic_step {n : ℕ} {a : Fin n → ℂ → ℂ} {p : ℂ}
    (hstep : ∀ z : ℂ, ∃ c : ℂ, c ≠ 0 ∧ ∀ j : Fin n, a j (z + p) = c * a j z) (z : ℂ) (m : ℤ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ j : Fin n, a j (z + (m : ℂ) * p) = c * a j z := by
  induction m using Int.induction_on with
  | zero => exact ⟨1, one_ne_zero, fun j ↦ by simp⟩
  | succ k ih =>
    obtain ⟨c, hc, hck⟩ := ih; obtain ⟨c₁, hc₁, hcc₁⟩ := hstep (z + (k : ℂ) * p)
    refine ⟨c₁ * c, mul_ne_zero hc₁ hc, fun j ↦ ?_⟩; push_cast at hck ⊢
    rw [show z + ((k : ℂ) + 1) * p = (z + (k : ℂ) * p) + p by ring, hcc₁, hck, mul_assoc]
  | pred k ih =>
    obtain ⟨c, hc, hck⟩ := ih; obtain ⟨c₁, hc₁, hcc₁⟩ := hstep (z + (-(k : ℂ) - 1) * p)
    refine ⟨c₁⁻¹ * c, mul_ne_zero (inv_ne_zero hc₁) hc, fun j ↦ ?_⟩; push_cast at hck ⊢
    have h1 := hcc₁ j; rw [show z + (-(k : ℂ) - 1) * p + p = z + -(k : ℂ) * p by ring, hck] at h1
    rw [mul_assoc, h1, inv_mul_cancel_left₀ hc₁]

theorem holoBandProjector_isSmoothBandProjector_of_proj {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_nz : ∀ z, ∃ j, a j z ≠ 0) (τ : ℍ)
    (hper₁ : ∀ z : ℂ, ∃ c₁ : ℂ, c₁ ≠ 0 ∧ ∀ j : Fin n, a j (z + 2 * Real.pi) = c₁ * a j z)
    (hper₂ : ∀ z : ℂ, ∃ c₂ : ℂ, c₂ ≠ 0 ∧ ∀ j, a j (z + 2 * Real.pi * (τ : ℂ)) = c₂ * a j z) :
    IsSmoothBandProjector n (holoBandProjector a τ) := by
  refine holoBandProjector_isSmoothBandProjector ha ha_nz τ fun k m₁ m₂ ↦ ?_
  obtain ⟨c₁, hc₁, h1⟩ := proj_periodic_step hper₁ (toComplexCoord τ k) m₁
  obtain ⟨c₂, hc₂, h2⟩ :=
    proj_periodic_step hper₂ (toComplexCoord τ k + (m₁ : ℂ) * (2 * Real.pi)) m₂
  have hz : toComplexCoord τ (fun i ↦ k i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) =
      toComplexCoord τ k + (m₁ : ℂ) * (2 * Real.pi) + (m₂ : ℂ) * (2 * Real.pi * (τ : ℂ)) := by
    simp [toComplexCoord_apply]; ring
  rw [holoBandProjector_apply, holoBandProjector_apply, show (fun j ↦ a j (toComplexCoord τ
      (fun i ↦ k i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)))) =
      (c₂ * c₁) • fun j ↦ a j (toComplexCoord τ k) from funext fun j ↦ by
        rw [Pi.smul_apply, smul_eq_mul, hz, h2 j, h1 j, mul_assoc],
    TauCeti.rankOneHermitianProjector_smul (mul_ne_zero hc₂ hc₁)]

theorem holoBandProjector_isSmoothBandProjector_of_bundleSection {n : ℕ} {τ : ℍ}
    {e : ℤ × ℤ → ℂ → ℂ} (he : ∀ G z, e G z ≠ 0)
    {a : Fin n → ℂ → ℂ} (ha_sec : ∀ j, IsBundleSection τ e (a j))
    (ha_nz : ∀ z, ∃ j, a j z ≠ 0) :
    IsSmoothBandProjector n (holoBandProjector a τ) := by
  refine holoBandProjector_isSmoothBandProjector
    (fun j ↦ ((isBundleSection_iff _ _ _).mp (ha_sec j)).1) ha_nz τ fun k m₁ m₂ ↦ ?_
  have hz : toComplexCoord τ (fun i ↦ k i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) =
      toComplexCoord τ k + latticeShift τ (m₁, m₂) := by
    simp [toComplexCoord_apply, latticeShift_apply]; ring
  have hsec (j : Fin n) :=
    ((isBundleSection_iff _ _ _).mp (ha_sec j)).2 (m₁, m₂) (toComplexCoord τ k)
  rw [← hz] at hsec
  rw [holoBandProjector_apply, holoBandProjector_apply, show (fun j ↦ a j (toComplexCoord τ
      (fun i ↦ k i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)))) =
      e (m₁, m₂) (toComplexCoord τ k) • fun j ↦ a j (toComplexCoord τ k) from funext hsec,
    TauCeti.rankOneHermitianProjector_smul (he (m₁, m₂) (toComplexCoord τ k))]

/-- If `pullbackFSSymp12 a τ` is strictly positive everywhere and `holoBandProjector a τ` is
smooth and periodic, then `holoBandProjector a τ` is a Kähler band. -/
theorem holoBandProjector_isKahlerBand {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_nz : ∀ z, ∃ j, a j z ≠ 0) (τ : ℍ)
    (hsm : IsSmoothBandProjector n (holoBandProjector a τ))
    (hpos : ∀ k, 0 < pullbackFSSymp12 a τ k) : IsKahlerBand n (holoBandProjector a τ) := by
  rw [isKahlerBand_iff]
  refine ⟨hsm, fun _ ↦ complexStructMat τ, isOrientedComplexStruct_const_complexStructMat τ,
    holoBandProjector_isJHolomorphic ha ha_nz τ, fun k ↦ ?_⟩
  rw [(holoBandProjector_geometry ha ha_nz τ k).2.2.2.2]; exact sq_pos_of_pos (hpos k)

theorem explicitThetaBasis_sec (p : ℕ+) (τ : ℍ) (j : Fin p) :
    IsBundleSection τ (canonicalBundleMultiplier p τ) (explicitThetaBasis p τ j) := by
  simpa only [show explicitBundleLPowMultiplier p τ = canonicalBundleMultiplier p τ from
    funext fun G ↦ funext (explicitBundleLPowMultiplier_eq_canonical p τ G)] using
    explicitThetaBasis_isBundleSection p τ j

theorem explicitThetaBasis_diff (p : ℕ+) (τ : ℍ) (j : Fin p) :
    Differentiable ℂ (explicitThetaBasis p τ j) :=
  ((isBundleSection_iff _ _ _).mp (explicitThetaBasis_sec p τ j)).1

theorem explicitThetaBasis_nz (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ) (z : ℂ) :
    ∃ j : Fin p, explicitThetaBasis p τ j z ≠ 0 := by
  simpa [explicitThetaBasis_apply] using thetaBasisSection_not_simultaneously_zero τ p hp z

theorem explicitBandProjector_eq_holo (p : ℕ+) (τ : ℍ) :
    explicitBandProjector p τ = holoBandProjector (explicitThetaBasis p τ) τ := by
  ext k i j; simp [explicitBandProjector_apply, holoBandProjector_apply, explicitThetaBasis_apply]

theorem explicitBandProjector_isSmoothBandProjector (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ) :
    IsSmoothBandProjector p (explicitBandProjector p τ) :=
  explicitBandProjector_eq_holo p τ ▸ holoBandProjector_isSmoothBandProjector
    (explicitThetaBasis_diff p τ) (explicitThetaBasis_nz p hp τ) τ fun k m₁ m₂ ↦ by
      rw [← explicitBandProjector_eq_holo]; exact explicitBandProjector_periodic p hp τ (m₁, m₂) k

theorem explicitBandProjector_isJHolomorphic (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ) :
    IsJHolomorphic (explicitBandProjector p τ) (fun _ ↦ complexStructMat τ) :=
  explicitBandProjector_eq_holo p τ ▸ holoBandProjector_isJHolomorphic
    (explicitThetaBasis_diff p τ) (explicitThetaBasis_nz p hp τ) τ

theorem explicitBandProjector_geometry (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ) (k : Fin 2 → ℝ) :
    let P := explicitBandProjector p τ; let a := explicitThetaBasis p τ
    berrySymplectic12 P k = pullbackFSSymp12 a τ k ∧ quantumMetric P k = pullbackFSMetric a τ k ∧
      quantumMetric P k = pullbackFSSymp12 a τ k • invUnimodularMetric τ ∧
      berryCurvature P k = 2 * Complex.I * (pullbackFSSymp12 a τ k : ℂ) ∧
      (quantumMetric P k).det = (pullbackFSSymp12 a τ k) ^ 2 :=
  explicitBandProjector_eq_holo p τ ▸ holoBandProjector_geometry
    (explicitThetaBasis_diff p τ) (explicitThetaBasis_nz p hp τ) τ k

theorem explicitBandProjector_roys_equality (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ) (k : Fin 2 → ℝ) :
    Real.sqrt (quantumMetric (explicitBandProjector p τ) k).det =
      ‖berryCurvature (explicitBandProjector p τ) k‖ / 2 := by
  obtain ⟨_, _, _, hcurv, hdet⟩ := explicitBandProjector_geometry p hp τ k
  have hnn := pullbackFSSymp12_nonneg (explicitThetaBasis_diff p τ) τ
    (explicitThetaBasis_nz p hp τ (toComplexCoord τ k))
  rw [hdet, hcurv, Real.sqrt_sq hnn, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hnn]; ring

theorem explicitBandProjector_isKahlerBand_of_pos (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ)
    (hpos : ∀ k, 0 < pullbackFSSymp12 (explicitThetaBasis p τ) τ k) :
    IsKahlerBand p (explicitBandProjector p τ) :=
  explicitBandProjector_eq_holo p τ ▸ holoBandProjector_isKahlerBand (explicitThetaBasis_diff p τ)
    (explicitThetaBasis_nz p hp τ) τ (explicitBandProjector_eq_holo p τ ▸
      explicitBandProjector_isSmoothBandProjector p hp τ) hpos

private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma deriv_theta_half_one_add_tau_ne_zero (τ : ℍ) :
    deriv (fun u ↦ theta u τ) ((1 + (τ : ℂ)) / 2) ≠ 0 := by
  let sStar : ℂ := (1 + (τ : ℂ)) / 2
  have han : AnalyticOnNhd ℂ (fun u ↦ theta u τ) Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
      (differentiable_theta τ).differentiableOn
  have htop : analyticOrderAt (fun u ↦ theta u τ) sStar ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hev
    have hall := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ sStar) (hev.filter_mono nhdsWithin_le_nhds).frequently
    obtain ⟨w, hw⟩ := theta_not_identically_zero τ
    exact hw (hall (Set.mem_univ w))
  obtain ⟨h, hh_an, hh0, hev⟩ :=
    ((han sStar (Set.mem_univ sStar)).analyticOrderNatAt_eq_iff (n := 1) htop).mp
      (theta_half_one_add_tau_simple τ)
  have hd : HasDerivAt (fun u ↦ (u - sStar) * h u) (h sStar) sStar := by
    have h1 : HasDerivAt (fun u : ℂ ↦ u - sStar) 1 sStar :=
      (hasDerivAt_id sStar).sub_const sStar
    simpa [sub_self] using h1.fun_mul hh_an.differentiableAt.hasDerivAt
  have hev' : (fun u ↦ theta u τ) =ᶠ[nhds sStar] fun u ↦ (u - sStar) * h u := by
    filter_upwards [hev] with u hu
    simpa [pow_one, smul_eq_mul] using hu
  rw [(hd.congr_of_eventuallyEq hev').deriv]
  exact hh0

private lemma eq_mul_of_normSq_lagrange_zero {n : ℕ} (u v : Fin n → ℂ)
    (h : (∑ j : Fin n, Complex.normSq (u j)) * (∑ j : Fin n, Complex.normSq (v j)) -
      Complex.normSq (∑ j : Fin n, u j * star (v j)) = 0) :
    ∀ i j : Fin n, u i * v j = u j * v i := by
  have hsq (w : ℂ) : (Complex.normSq w : ℂ) = w * star w := by
    rw [Complex.star_def, Complex.mul_conj]
  have hsum4 (f g h' k' : Fin n → ℂ) :
      (∑ x : Fin n, ∑ y : Fin n, f x * g y * (h' x * k' y)) =
        (∑ x : Fin n, f x * h' x) * (∑ y : Fin n, g y * k' y) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hc : (∑ i : Fin n, ∑ j : Fin n, (Complex.normSq (u i * v j - u j * v i) : ℂ)) =
      2 * (((∑ j : Fin n, (Complex.normSq (u j) : ℂ)) * (∑ j : Fin n, (Complex.normSq (v j) : ℂ)))
        - (Complex.normSq (∑ j : Fin n, u j * star (v j)) : ℂ)) := by
    simp_rw [hsq, star_sub, star_mul, star_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ x : Fin n, ∑ y : Fin n, u x * v y * (star (v y) * star (u x))) =
        (∑ x : Fin n, u x * star (u x)) * (∑ y : Fin n, v y * star (v y)) := by
      simpa [mul_comm] using hsum4 u v (fun x ↦ star (u x)) (fun y ↦ star (v y))
    have h2 : (∑ x : Fin n, ∑ y : Fin n, u y * v x * (star (v x) * star (u y))) =
        (∑ x : Fin n, u x * star (u x)) * (∑ y : Fin n, v y * star (v y)) := by
      rw [Finset.sum_comm]; exact h1
    have h3 : (∑ x : Fin n, ∑ y : Fin n, u x * v y * (star (v x) * star (u y))) =
        (∑ x : Fin n, u x * star (v x)) * (∑ y : Fin n, v y * star (u y)) :=
      hsum4 u v (fun x ↦ star (v x)) (fun y ↦ star (u y))
    have h4 : (∑ x : Fin n, ∑ y : Fin n, u y * v x * (star (v y) * star (u x))) =
        (∑ x : Fin n, u x * star (v x)) * (∑ y : Fin n, v y * star (u y)) := by
      rw [Finset.sum_comm]; exact h3
    rw [h1, h2, h3, h4]; simp only [star_mul, star_star]; ring
  have hlag : ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (u i * v j - u j * v i) = 0 := by
    have hre : ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (u i * v j - u j * v i) =
        2 * ((∑ j : Fin n, Complex.normSq (u j)) * (∑ j : Fin n, Complex.normSq (v j)) -
          Complex.normSq (∑ j : Fin n, u j * star (v j))) :=
      Complex.ofReal_injective (by push_cast; exact hc)
    rw [hre, h, mul_zero]
  intro i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ Complex.normSq_nonneg _).mp hlag i (Finset.mem_univ i)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hij)

private lemma exists_disjoint_theta_zeros (p : ℕ+) (hp : 3 ≤ (p : ℕ)) (τ : ℍ) (w₀ : ℂ) :
    ∃ x : Fin p → ℂ,
      x ⟨0, p.pos⟩ = w₀ ∧
      (∑ r : Fin p, x r = -((p : ℂ) * ((1 + (τ : ℂ)) / 2))) ∧
      (∀ r : Fin p, r ≠ ⟨0, p.pos⟩ → ¬ ∃ m n : ℤ, w₀ = x r + (m : ℂ) + (n : ℂ) * (τ : ℂ)) := by
  let S_target : ℂ := -((p : ℂ) * ((1 + (τ : ℂ)) / 2))
  let R : ℂ :=
    S_target - w₀ - (((p : ℕ) - 3 : ℕ) : ℂ) * (w₀ + ((1 / 4 : ℝ) : ℂ) * (τ : ℂ))
  have hc_exists : ∃ c : ℝ, (c = 1 / 4 ∨ c = 1 / 3) ∧
      ¬ ∃ m n : ℤ, w₀ = (R - (w₀ + (c : ℂ) * (τ : ℂ))) + (m : ℂ) + (n : ℂ) * (τ : ℂ) := by
    by_cases h4 :
        ∃ m n : ℤ, w₀ = (R - (w₀ + ((1 / 4 : ℝ) : ℂ) * (τ : ℂ))) + (m : ℂ) + (n : ℂ) * (τ : ℂ)
    · by_cases h3 :
          ∃ m n : ℤ, w₀ = (R - (w₀ + ((1 / 3 : ℝ) : ℂ) * (τ : ℂ))) + (m : ℂ) + (n : ℂ) * (τ : ℂ)
      · exfalso
        obtain ⟨m₁, n₁, hm₁⟩ := h4
        obtain ⟨m₂, n₂, hm₂⟩ := h3
        have him := congr_arg Complex.im (hm₁.symm.trans hm₂)
        simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.intCast_im, Complex.intCast_re, UpperHalfPlane.coe_im,
          zero_mul] at him
        have hlin : ((1 / 12 : ℝ) + ((n₁ - n₂ : ℤ) : ℝ)) * τ.im = 0 := by push_cast; linarith
        have h1 := (mul_eq_zero.mp hlin).resolve_right τ.im_pos.ne'
        push_cast at h1
        have hZ : (12 * (n₁ - n₂) + 1 : ℤ) = 0 := by
          exact_mod_cast (by push_cast; linarith : ((12 * (n₁ - n₂) + 1 : ℤ) : ℝ) = 0)
        omega
      · exact ⟨1 / 3, Or.inr rfl, h3⟩
    · exact ⟨1 / 4, Or.inl rfl, h4⟩
  obtain ⟨c, hc, hc_disj⟩ := hc_exists
  let a₀ : ℂ := w₀
  let a₁ : ℂ := w₀ + (c : ℂ) * (τ : ℂ)
  let a₂ : ℂ := R - (w₀ + (c : ℂ) * (τ : ℂ))
  let a₃ : ℂ := w₀ + ((1 / 4 : ℝ) : ℂ) * (τ : ℂ)
  let x : Fin p → ℂ := fun r ↦
    if r.1 = 0 then a₀ else if r.1 = 1 then a₁ else if r.1 = 2 then a₂ else a₃
  refine ⟨x, by simp [x, a₀], ?_, ?_⟩
  · let r0 : Fin p := ⟨0, p.pos⟩
    let r1 : Fin p := ⟨1, by omega⟩
    let r2 : Fin p := ⟨2, by omega⟩
    have hx_eq (r : Fin p) :
        x r = a₃ + (if r = r0 then a₀ - a₃ else 0) +
          (if r = r1 then a₁ - a₃ else 0) +
          (if r = r2 then a₂ - a₃ else 0) := by
      dsimp only [x]
      have hr0 : r = r0 ↔ r.1 = 0 := Fin.ext_iff
      have hr1 : r = r1 ↔ r.1 = 1 := Fin.ext_iff
      have hr2 : r = r2 ↔ r.1 = 2 := Fin.ext_iff
      simp only [hr0, hr1, hr2]
      split_ifs <;> first | omega | ring
    have hsum : ∑ r : Fin p, x r = ∑ r : Fin p,
        (a₃ + (if r = r0 then a₀ - a₃ else 0) +
          (if r = r1 then a₁ - a₃ else 0) +
          (if r = r2 then a₂ - a₃ else 0)) :=
      Finset.sum_congr rfl fun r _ ↦ hx_eq r
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    dsimp only [a₀, a₁, a₂, a₃, R, S_target]
    have hp3 : ((p : ℕ) : ℂ) = (((p : ℕ) - 3 : ℕ) : ℂ) + 3 := by
      exact_mod_cast (by omega : (p : ℕ) = ((p : ℕ) - 3) + 3)
    rw [hp3]; ring
  · rintro ⟨k, hk⟩ hne ⟨m, n, hmn⟩
    rcases k with _ | _ | _ | k
    · exact hne rfl
    · have hmn' : w₀ = a₁ + (m : ℂ) + (n : ℂ) * (τ : ℂ) := by simpa [x] using hmn
      have him := congr_arg Complex.im hmn'
      simp only [a₁, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_im, Complex.intCast_re, UpperHalfPlane.coe_im] at him
      have hcn : (c + (n : ℝ)) * τ.im = 0 := by linarith
      have hc0 := (mul_eq_zero.mp hcn).resolve_right τ.im_pos.ne'
      rcases hc with rfl | rfl
      · have hZ : (4 * n + 1 : ℤ) = 0 := by
          exact_mod_cast (by push_cast; linarith : ((4 * n + 1 : ℤ) : ℝ) = 0)
        omega
      · have hZ : (3 * n + 1 : ℤ) = 0 := by
          exact_mod_cast (by push_cast; linarith : ((3 * n + 1 : ℤ) : ℝ) = 0)
        omega
    · have hmn' : w₀ = a₂ + (m : ℂ) + (n : ℂ) * (τ : ℂ) := by simpa [x] using hmn
      exact hc_disj ⟨m, n, hmn'⟩
    · have hmn' : w₀ = a₃ + (m : ℂ) + (n : ℂ) * (τ : ℂ) := by simpa [x] using hmn
      have him := congr_arg Complex.im hmn'
      simp only [a₃, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_im, Complex.intCast_re, UpperHalfPlane.coe_im] at him
      have hcn : ((1 / 4 : ℝ) + (n : ℝ)) * τ.im = 0 := by linarith
      have hc0 := (mul_eq_zero.mp hcn).resolve_right τ.im_pos.ne'
      have hZ : (4 * n + 1 : ℤ) = 0 := by
        exact_mod_cast (by push_cast; linarith : ((4 * n + 1 : ℤ) : ℝ) = 0)
      omega

/-- Unconditional strict positivity of the pullback Fubini–Study symplectic density for the
explicit theta basis whenever `p ≥ 3`. -/
theorem pullbackFSSymp12_explicitThetaBasis_pos (p : ℕ+) (hp : 3 ≤ (p : ℕ)) (τ : ℍ)
    (k : Fin 2 → ℝ) :
    0 < pullbackFSSymp12 (explicitThetaBasis p τ) τ k := by
  let z₀ : ℂ := toComplexCoord τ k
  have hz₀ : ∃ j : Fin p, explicitThetaBasis p τ j z₀ ≠ 0 :=
    explicitThetaBasis_nz p (by omega) τ z₀
  have hnn := pullbackFSSymp12_nonneg (explicitThetaBasis_diff p τ) τ hz₀
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  set u : Fin p → ℂ := fun j ↦ deriv (explicitThetaBasis p τ j) z₀
  set v : Fin p → ℂ := fun j ↦ explicitThetaBasis p τ j z₀
  have hdd := ddbar_log_sumSqNorm (explicitThetaBasis_diff p τ) τ hz₀
  have hzero' := hzero.symm
  rw [pullbackFSSymp12_apply, hdd, Complex.ofReal_re] at hzero'
  have hS_pos : 0 < sumSqNorm (explicitThetaBasis p τ) z₀ := sumSqNorm_pos hz₀
  have hnum0 : (∑ j : Fin p, Complex.normSq (u j)) * (∑ j : Fin p, Complex.normSq (v j)) -
      Complex.normSq (∑ j : Fin p, u j * star (v j)) = 0 := by
    have hfrac : ((∑ j : Fin p, Complex.normSq (u j)) *
          sumSqNorm (explicitThetaBasis p τ) z₀ -
        Complex.normSq (∑ j : Fin p, u j * star (v j))) /
          (sumSqNorm (explicitThetaBasis p τ) z₀) ^ 2 = 0 :=
      mul_left_cancel₀ τ.im_pos.ne' (by dsimp only [u, v, z₀]; rw [hzero', mul_zero])
    rw [div_eq_zero_iff] at hfrac
    simpa only [sumSqNorm_apply] using hfrac.resolve_right (pow_ne_zero 2 hS_pos.ne')
  have hcross := eq_mul_of_normSq_lagrange_zero u v hnum0
  obtain ⟨j₀, hj₀⟩ := hz₀
  let lam : ℂ := u j₀ / v j₀
  have hu_prop (j : Fin p) : deriv (explicitThetaBasis p τ j) z₀ =
      lam * explicitThetaBasis p τ j z₀ := by
    change u j = lam * v j
    have hv₀ : v j₀ ≠ 0 := hj₀
    calc u j = (u j * v j₀) / v j₀ := (mul_div_cancel_right₀ _ hv₀).symm
      _ = (u j₀ * v j) / v j₀ := by rw [hcross j j₀]
      _ = lam * v j := by dsimp only [lam]; ring
  have hsec_deriv : ∀ ψ : ℂ → ℂ, IsThetaBundleSection p τ ψ → deriv ψ z₀ = lam * ψ z₀ := by
    intro ψ hψ
    obtain ⟨c, hc⟩ := isThetaBundleSection_eq_sum_thetaBasisSection hψ
    have hsum_d : HasDerivAt (fun z ↦ ∑ j : Fin p, c j * thetaBasisSection p j τ z)
        (∑ j : Fin p, c j * deriv (explicitThetaBasis p τ j) z₀) z₀ :=
      HasDerivAt.fun_sum fun j _ ↦ by
        have hd := (explicitThetaBasis_diff p τ j z₀).hasDerivAt.const_mul (c j)
        simpa only [explicitThetaBasis_apply] using hd
    have hψ_eq : ψ = fun z ↦ ∑ j : Fin p, c j * thetaBasisSection p j τ z := funext hc
    rw [hψ_eq, hsum_d.deriv]
    simp_rw [hu_prop, explicitThetaBasis_apply,
      show ∀ j : Fin p, c j * (lam * thetaBasisSection p j τ z₀) =
        lam * (c j * thetaBasisSection p j τ z₀) from fun j ↦ by ring,
      ← Finset.mul_sum]
  let w₀ : ℂ := z₀ / (2 * Real.pi)
  obtain ⟨x, hx0, hx_sum, hx_disj⟩ := exists_disjoint_theta_zeros p hp τ w₀
  let ψ : ℂ → ℂ := fun z ↦ ∏ r : Fin p, translatedTheta (x r) (z / (2 * Real.pi)) τ
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  have hψ_sec : IsThetaBundleSection p τ ψ := by
    rw [isThetaBundleSection_iff]
    refine ⟨differentiable_finset_prod Finset.univ fun r _ ↦
        (differentiable_translatedTheta (x r) τ).comp (differentiable_id.div_const _),
      fun z ↦ ?_, fun z ↦ ?_⟩
    · dsimp only [ψ]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [show (z + 2 * Real.pi) / (2 * Real.pi) = z / (2 * Real.pi) + 1 by field_simp [h2pi],
        translatedTheta_add_one]
    · dsimp only [ψ]
      have harg : (z + 2 * Real.pi * (τ : ℂ)) / (2 * Real.pi) = z / (2 * Real.pi) + (τ : ℂ) := by
        field_simp [h2pi]
      simp_rw [harg, translatedTheta_add_tau, Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1; congr 1
      have hterm (r : Fin p) :
          -Real.pi * Complex.I * (τ : ℂ) - 2 * Real.pi * Complex.I *
              (z / (2 * Real.pi) - (1 + (τ : ℂ)) / 2 - x r) =
            (-Real.pi * Complex.I * (τ : ℂ) - Complex.I * z +
              Real.pi * Complex.I * (1 + (τ : ℂ))) + 2 * Real.pi * Complex.I * x r := by
        field_simp [h2pi]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, hx_sum]
      ring
  let r0 : Fin p := ⟨0, p.pos⟩
  let f₀ : ℂ → ℂ := fun z ↦ translatedTheta (x r0) (z / (2 * Real.pi)) τ
  let g₀ : ℂ → ℂ := fun z ↦
    ∏ r ∈ Finset.univ.erase r0, translatedTheta (x r) (z / (2 * Real.pi)) τ
  have hψ_split : ψ = fun z ↦ f₀ z * g₀ z := funext fun z ↦
    (Finset.mul_prod_erase Finset.univ
      (fun r : Fin p ↦ translatedTheta (x r) (z / (2 * Real.pi)) τ) (Finset.mem_univ r0)).symm
  have hf₀_zero : f₀ z₀ = 0 := by
    dsimp only [f₀]; rw [hx0]
    simpa [w₀] using translatedTheta_zero_at_lattice w₀ τ 0 0
  have hg₀_ne : g₀ z₀ ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    rw [Finset.mem_erase] at hr
    rw [ne_eq, translatedTheta_eq_zero_iff]
    exact hx_disj r hr.1
  have hf₀_deriv_ne : deriv f₀ z₀ ≠ 0 := by
    let sStar : ℂ := (1 + (τ : ℂ)) / 2
    let φ : ℂ → ℂ := fun z ↦ sStar + w₀ - z / (2 * Real.pi)
    have hf₀_eq : f₀ = fun z ↦ theta (φ z) τ := funext fun z ↦ by
      dsimp only [f₀, φ, sStar]
      rw [hx0, translatedTheta_apply, ← theta_neg]
      congr 1; ring
    have hφ_at : φ z₀ = sStar := by dsimp only [φ, w₀]; ring
    have hφ_deriv : HasDerivAt φ (-(2 * Real.pi : ℂ)⁻¹) z₀ := by
      have hdiv : HasDerivAt (fun z : ℂ ↦ z / (2 * Real.pi)) (1 / (2 * Real.pi : ℂ)) z₀ :=
        (hasDerivAt_id z₀).div_const (2 * Real.pi : ℂ)
      simpa [one_div] using hdiv.const_sub (sStar + w₀)
    have hth_deriv : HasDerivAt (fun u ↦ theta u τ) (deriv (fun u ↦ theta u τ) sStar) (φ z₀) :=
      by rw [hφ_at]; exact (differentiable_theta τ sStar).hasDerivAt
    have hf₀_hasDeriv := hth_deriv.comp z₀ hφ_deriv
    rw [show (fun u ↦ theta u τ) ∘ φ = f₀ from hf₀_eq.symm] at hf₀_hasDeriv
    rw [hf₀_hasDeriv.deriv]
    exact mul_ne_zero (deriv_theta_half_one_add_tau_ne_zero τ)
      (neg_ne_zero.mpr (inv_ne_zero h2pi))
  have hf₀_diff : DifferentiableAt ℂ f₀ z₀ :=
    ((differentiable_translatedTheta (x r0) τ).comp
      (differentiable_id.div_const (2 * Real.pi : ℂ))) z₀
  have hg₀_diff : DifferentiableAt ℂ g₀ z₀ :=
    (differentiable_finset_prod (Finset.univ.erase r0) fun r _ ↦
      (differentiable_translatedTheta (x r) τ).comp (differentiable_id.div_const _)) z₀
  have hψ_hasDeriv : HasDerivAt ψ (deriv f₀ z₀ * g₀ z₀) z₀ := by
    have hmul := hf₀_diff.hasDerivAt.fun_mul hg₀_diff.hasDerivAt
    rw [hf₀_zero, zero_mul, add_zero] at hmul
    simpa only [← hψ_split] using hmul
  have hψ_deriv_ne : deriv ψ z₀ ≠ 0 := by
    rw [hψ_hasDeriv.deriv]
    exact mul_ne_zero hf₀_deriv_ne hg₀_ne
  have hψ_zero : ψ z₀ = 0 := by rw [hψ_split]; dsimp only; rw [hf₀_zero, zero_mul]
  have hcontra := hsec_deriv ψ hψ_sec
  rw [hψ_zero, mul_zero] at hcontra
  exact hψ_deriv_ne hcontra

/-- Unconditionally, for every `p ≥ 3` and every `τ : ℍ`, `explicitBandProjector p τ` is a
Kähler band (`main.tex:513`). -/
theorem explicitBandProjector_isKahlerBand (p : ℕ+) (hp : 3 ≤ (p : ℕ)) (τ : ℍ) :
    IsKahlerBand p (explicitBandProjector p τ) :=
  explicitBandProjector_isKahlerBand_of_pos p (by omega) τ
    (pullbackFSSymp12_explicitThetaBasis_pos p hp τ)

example :
    0 < pullbackFSSymp12 (explicitThetaBasis (3 : ℕ+) ⟨Complex.I, by simp⟩)
      ⟨Complex.I, by simp⟩ 0 ∧
      IsKahlerBand (3 : ℕ+) (explicitBandProjector (3 : ℕ+) ⟨Complex.I, by simp⟩) :=
  ⟨pullbackFSSymp12_explicitThetaBasis_pos (3 : ℕ+) (by decide) ⟨Complex.I, by simp⟩ 0,
    explicitBandProjector_isKahlerBand (3 : ℕ+) (by decide) ⟨Complex.I, by simp⟩⟩

/-! ### 2. 2D Periodic `∂∂̄` Vanishing and Exact Chern Numbers -/

private lemma intervalIntegral_swap_two_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Continuous f) :
    (∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi), f (k₁, k₂)) =
      ∫ k₂ in (0 : ℝ)..(2 * Real.pi), ∫ k₁ in (0 : ℝ)..(2 * Real.pi), f (k₁, k₂) := by
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine MeasureTheory.integral_integral_swap ?_
  rw [MeasureTheory.Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma cont_sndFDeriv_coord {φ : (Fin 2 → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (i j : Fin 2) :
    Continuous
      (fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ φ) ![q.1, q.2] (Pi.single i 1) (Pi.single j 1)) :=
  (((hφ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).clm_apply
    continuous_const |>.clm_apply continuous_const).comp
    (continuous_pi fun m ↦ by fin_cases m <;> dsimp <;> fun_prop)

private lemma integral_sndFDeriv_line_eq_zero {φ : (Fin 2 → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i j : Fin 2) (q : Fin 2 → ℝ)
    (hper : ∀ k : Fin 2 → ℝ, φ (k + (2 * Real.pi) • Pi.single i 1) = φ k) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      fderiv ℝ (fderiv ℝ φ) (q + t • Pi.single i 1) (Pi.single i 1) (Pi.single j 1) = 0 := by
  have hφ_diff := hφ.differentiable (by simp)
  have hf1_diff := (hφ.fderiv_right (m := 1) le_rfl).differentiable (by simp)
  have hf2 := (hφ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt
      (fun x : ℝ ↦ fderiv ℝ φ (q + x • Pi.single i 1) (Pi.single j 1))
      (fderiv ℝ (fderiv ℝ φ) (q + t • Pi.single i 1) (Pi.single i 1) (Pi.single j 1)) t := by
    intro t _
    have hline : HasDerivAt (fun x : ℝ ↦ q + x • Pi.single i 1) (Pi.single i 1) t := by
      simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add q
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp (q + t • Pi.single i 1)
      (hf1_diff _).hasFDerivAt).comp_hasDerivAt t hline
  have hint : IntervalIntegrable (fun x : ℝ ↦
      fderiv ℝ (fderiv ℝ φ) (q + x • Pi.single i 1) (Pi.single i 1) (Pi.single j 1))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((((hf2.clm_apply continuous_const).clm_apply continuous_const).comp
      (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, zero_smul, add_zero]
  have hcomp : HasFDerivAt (fun x ↦ φ (x + (2 * Real.pi) • Pi.single i 1))
      (fderiv ℝ φ (q + (2 * Real.pi) • Pi.single i 1)) q :=
    (hφ_diff _).hasFDerivAt.comp q ((hasFDerivAt_id q).add_const _)
  rw [show (fun x ↦ φ (x + (2 * Real.pi) • Pi.single i 1)) = φ from funext hper] at hcomp
  rw [hcomp.unique (hφ_diff q).hasFDerivAt, sub_self]

private lemma integral_sndFDeriv_two_pi_eq_zero {φ : (Fin 2 → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper₀ : ∀ k : Fin 2 → ℝ, φ ![k 0 + 2 * Real.pi, k 1] = φ k)
    (hper₁ : ∀ k : Fin 2 → ℝ, φ ![k 0, k 1 + 2 * Real.pi] = φ k) (i j : Fin 2) :
    ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
      fderiv ℝ (fderiv ℝ φ) ![k₁, k₂] (Pi.single i 1) (Pi.single j 1) = 0 := by
  have hper0' : ∀ k, φ (k + (2 * Real.pi) • Pi.single 0 1) = φ k := fun k ↦ by
    convert hper₀ k using 2; ext m; fin_cases m <;> simp
  have hper1' : ∀ k, φ (k + (2 * Real.pi) • Pi.single 1 1) = φ k := fun k ↦ by
    convert hper₁ k using 2; ext m; fin_cases m <;> simp
  fin_cases i
  · change ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
      (fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ φ) ![q.1, q.2] (Pi.single 0 1) (Pi.single j 1))
        (k₁, k₂) = 0
    rw [intervalIntegral_swap_two_pi (cont_sndFDeriv_coord hφ 0 j)]
    refine (intervalIntegral.integral_congr fun k₂ _ ↦ ?_).trans intervalIntegral.integral_zero
    have ha (x : ℝ) : ![x, k₂] = ![0, k₂] + x • Pi.single 0 1 := by ext m; fin_cases m <;> simp
    exact (intervalIntegral.integral_congr fun x _ ↦ congrArg (fun p ↦
      fderiv ℝ (fderiv ℝ φ) p (Pi.single 0 1) (Pi.single j 1)) (ha x)).trans
      (integral_sndFDeriv_line_eq_zero hφ 0 j ![0, k₂] hper0')
  · change ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
      fderiv ℝ (fderiv ℝ φ) ![k₁, k₂] (Pi.single 1 1) (Pi.single j 1) = 0
    refine (intervalIntegral.integral_congr fun k₁ _ ↦ ?_).trans intervalIntegral.integral_zero
    have ha (y : ℝ) : ![k₁, y] = ![k₁, 0] + y • Pi.single 1 1 := by ext m; fin_cases m <;> simp
    exact (intervalIntegral.integral_congr fun y _ ↦ congrArg (fun p ↦
      fderiv ℝ (fderiv ℝ φ) p (Pi.single 1 1) (Pi.single j 1)) (ha y)).trans
      (integral_sndFDeriv_line_eq_zero hφ 1 j ![k₁, 0] hper1')

/-- The Brillouin-zone integral of `Re(ddbarCoeff τ φ)` vanishes for any `C²` doubly
`2π`-periodic function `φ : ℝ² → ℝ`. -/
theorem integral_ddbarCoeff_eq_zero_of_periodic (τ : ℍ) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hper₀ : ∀ k : Fin 2 → ℝ, φ ![k 0 + 2 * Real.pi, k 1] = φ k)
    (hper₁ : ∀ k : Fin 2 → ℝ, φ ![k 0, k 1 + 2 * Real.pi] = φ k) :
    ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
      (ddbarCoeff τ φ ![k₁, k₂]).re = 0 := by
  let d (i j : Fin 2) (k : Fin 2 → ℝ) := fderiv ℝ (fderiv ℝ φ) k (Pi.single i 1) (Pi.single j 1)
  have hint0 (i j : Fin 2) := integral_sndFDeriv_two_pi_eq_zero hφ hper₀ hper₁ i j
  have hint_in (i j : Fin 2) : IntervalIntegrable (fun k₁ ↦ ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
      d i j ![k₁, k₂]) MeasureTheory.volume 0 (2 * Real.pi) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (cont_sndFDeriv_coord hφ i j) 0 (2 * Real.pi)).intervalIntegrable _ _
  have hint_k2 (i j : Fin 2) (k₁ : ℝ) : IntervalIntegrable (fun k₂ ↦ d i j ![k₁, k₂])
      MeasureTheory.volume 0 (2 * Real.pi) := ((cont_sndFDeriv_coord hφ i j).comp
        ((continuous_const (y := k₁)).prodMk continuous_id)).intervalIntegrable _ _
  have hre (k₁ k₂ : ℝ) : (ddbarCoeff τ φ ![k₁, k₂]).re = (1 / (4 * τ.im ^ 2)) *
      (Complex.normSq (τ : ℂ) * d 0 0 ![k₁, k₂] - 2 * τ.re * d 0 1 ![k₁, k₂] +
        d 1 1 ![k₁, k₂]) := by rw [ddbarCoeff_eq_secondDeriv τ hφ.contDiffAt]; norm_cast
  have hsplit (k₁ : ℝ) : (∫ k₂ in (0 : ℝ)..(2 * Real.pi), Complex.normSq (τ : ℂ) * d 0 0 ![k₁, k₂] -
        2 * τ.re * d 0 1 ![k₁, k₂] + d 1 1 ![k₁, k₂]) =
      Complex.normSq (τ : ℂ) * (∫ k₂ in (0 : ℝ)..(2 * Real.pi), d 0 0 ![k₁, k₂]) -
        2 * τ.re * (∫ k₂ in (0 : ℝ)..(2 * Real.pi), d 0 1 ![k₁, k₂]) +
        (∫ k₂ in (0 : ℝ)..(2 * Real.pi), d 1 1 ![k₁, k₂]) := by
    simp only [intervalIntegral.integral_add (((hint_k2 0 0 k₁).const_mul _).sub
      ((hint_k2 0 1 k₁).const_mul _)) (hint_k2 1 1 k₁), intervalIntegral.integral_sub
      ((hint_k2 0 0 k₁).const_mul _) ((hint_k2 0 1 k₁).const_mul _),
      intervalIntegral.integral_const_mul]
  simp_rw [hre, intervalIntegral.integral_const_mul, hsplit]
  rw [intervalIntegral.integral_add (((hint_in 0 0).const_mul _).sub ((hint_in 0 1).const_mul _))
      (hint_in 1 1), intervalIntegral.integral_sub ((hint_in 0 0).const_mul _)
      ((hint_in 0 1).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hint0 0 0, hint0 0 1, hint0 1 1]; ring

/-- Exact first Chern number `-C` and symplectic integral `C * π` for any nowhere-vanishing
holomorphic frame `a : Fin n → ℂ → ℂ` of sections of `L^{⊗ C}`. -/
theorem chernNumber_of_bundleSection (C : ℕ+) {n : ℕ} (τ : ℍ)
    {a : Fin n → ℂ → ℂ} (ha_sec : ∀ j, IsBundleSection τ (canonicalBundleMultiplier C τ) (a j))
    (ha_nz : ∀ z, ∃ j, a j z ≠ 0) :
    (1 / Real.pi) * ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
        pullbackFSSymp12 a τ ![k₁, k₂] = (C : ℝ) ∧
      (1 / (2 * Real.pi) : ℂ) * ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
        Complex.I * berryCurvature (holoBandProjector a τ) ![k₁, k₂] = -(C : ℂ) := by
  have ha_diff (j) : Differentiable ℂ (a j) := ((isBundleSection_iff _ _ _).mp (ha_sec j)).1
  let B := bergmanDiag (hStar 1 τ) (C : ℕ) a τ; let φ : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.log (B x)
  have hB_pos (x) : 0 < B x := by
    rw [show B x = (hStar 1 τ x) ^ (C : ℕ) * sumSqNorm a (toComplexCoord τ x) from
      bergmanDiag_apply _ _ _ _ _]
    exact mul_pos (pow_pos (hStar_pos 1 τ x) _) (sumSqNorm_pos (ha_nz (toComplexCoord τ x)))
  have hB_cd : ContDiff ℝ 2 B := by
    rw [show B = fun x ↦ (hStar 1 τ x) ^ (C : ℕ) * sumSqNorm a (toComplexCoord τ x) from
      funext (bergmanDiag_apply (hStar 1 τ) (C : ℕ) a τ)]
    have hh : ContDiff ℝ 2 (hStar 1 τ) := (show hStar 1 τ = fun x ↦
      Real.exp (-((1 : ℝ) / (2 * Real.pi)) * τ.im * (x 1) ^ 2) from funext (hStar_apply 1 τ)) ▸
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) 1).pow 2)).exp
    exact (hh.pow _).mul (by simpa only [Function.comp_def, complexCoordEquiv_apply] using
      (contDiff_sumSqNorm ha_diff).comp (complexCoordEquiv τ).contDiff)
  have hB_per (G : ℤ × ℤ) (k : Fin 2 → ℝ) :
      B (fun i ↦ k i + 2 * Real.pi * if i = 0 then (G.1 : ℝ) else (G.2 : ℝ)) = B k := by
    apply Complex.ofReal_injective
    simp only [B, bergmanDiag_apply, sumSqNorm_apply, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp := IsBundleSection.hermitianPair_periodic (e := canonicalBundleMultiplier C τ)
      (h := fun x ↦ (hStar 1 τ x) ^ (C : ℕ)) (hStar_pow_multiplier_law C τ) (ha_sec j)
      (ha_sec j) (fun G' z' ↦ by simp [canonicalBundleMultiplier_apply]) G k
    have hns (z : ℂ) : (Complex.normSq (a j z) : ℂ) = star (a j z) * a j z := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hns, hns, ← mul_assoc, ← mul_assoc]; exact hp
  have hφ_cd : ContDiff ℝ 2 φ := hB_cd.log fun x ↦ (hB_pos x).ne'
  have hint0 := integral_ddbarCoeff_eq_zero_of_periodic τ hφ_cd
    (fun k ↦ by convert congrArg Real.log (hB_per (1, 0) k) using 2; ext i; fin_cases i <;> simp)
    (fun k ↦ by convert congrArg Real.log (hB_per (0, 1) k) using 2; ext i; fin_cases i <;> simp)
  have hid (k : Fin 2 → ℝ) :
      pullbackFSSymp12 a τ k = (C : ℝ) / (4 * Real.pi) + τ.im * (ddbarCoeff τ φ k).re := by
    have h := bergman_curvature_identity_hStar 1 (C : ℕ) ha_diff τ (ha_nz (toComplexCoord τ k))
    dsimp only [φ, B]; rw [flatSymplectic12_apply, ← mul_div_assoc, mul_one] at h; linarith
  have hdd_cont : Continuous (fun q : ℝ × ℝ ↦ (ddbarCoeff τ φ ![q.1, q.2]).re) := by
    rw [show (fun q : ℝ × ℝ ↦ (ddbarCoeff τ φ ![q.1, q.2]).re) = fun q ↦ (1 / (4 * τ.im ^ 2)) *
        (Complex.normSq (τ : ℂ) * fderiv ℝ (fderiv ℝ φ) ![q.1, q.2] (Pi.single 0 1) (Pi.single 0 1)
          - 2 * τ.re * fderiv ℝ (fderiv ℝ φ) ![q.1, q.2] (Pi.single 0 1) (Pi.single 1 1) +
          fderiv ℝ (fderiv ℝ φ) ![q.1, q.2] (Pi.single 1 1) (Pi.single 1 1)) from
      funext fun q ↦ by rw [ddbarCoeff_eq_secondDeriv τ hφ_cd.contDiffAt]; norm_cast]
    exact Continuous.mul continuous_const (((continuous_const.mul
      (cont_sndFDeriv_coord hφ_cd 0 0)).sub (continuous_const.mul
        (cont_sndFDeriv_coord hφ_cd 0 1))).add (cont_sndFDeriv_coord hφ_cd 1 1))
  have hint_in : IntervalIntegrable (fun k₁ ↦ ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
      τ.im * (ddbarCoeff τ φ ![k₁, k₂]).re) MeasureTheory.volume 0 (2 * Real.pi) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_const.mul hdd_cont) 0 (2 * Real.pi)).intervalIntegrable _ _
  have hint_symp : ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
      pullbackFSSymp12 a τ ![k₁, k₂] = (C : ℝ) * Real.pi := by
    have h1 (k₁ : ℝ) : (∫ k₂ in (0 : ℝ)..(2 * Real.pi), (C : ℝ) / (4 * Real.pi) +
          τ.im * (ddbarCoeff τ φ ![k₁, k₂]).re) =
        (∫ _ in (0 : ℝ)..(2 * Real.pi), (C : ℝ) / (4 * Real.pi)) +
          ∫ k₂ in (0 : ℝ)..(2 * Real.pi), τ.im * (ddbarCoeff τ φ ![k₁, k₂]).re :=
      intervalIntegral.integral_add intervalIntegrable_const ((continuous_const.mul (hdd_cont.comp
        ((continuous_const (y := k₁)).prodMk continuous_id))).intervalIntegrable 0 (2 * Real.pi))
    simp_rw [hid]; simp_rw [h1]; rw [intervalIntegral.integral_add intervalIntegrable_const hint_in]
    simp_rw [intervalIntegral.integral_const_mul, hint0, mul_zero, add_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [Real.pi_ne_zero]; ring
  refine ⟨by rw [hint_symp]; field_simp [Real.pi_ne_zero], ?_⟩
  have hcurv (k₁ k₂ : ℝ) : Complex.I * berryCurvature (holoBandProjector a τ) ![k₁, k₂] =
      (-2 : ℂ) * (pullbackFSSymp12 a τ ![k₁, k₂] : ℂ) := by
    rw [(holoBandProjector_geometry ha_diff ha_nz τ ![k₁, k₂]).2.2.2.1]
    calc _ = 2 * (Complex.I * Complex.I) * (pullbackFSSymp12 a τ ![k₁, k₂] : ℂ) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  simp_rw [hcurv, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hint_symp]
  push_cast; field_simp [Real.pi_ne_zero]

/-- Exact Chern number `-p` and symplectic integral `p * π` for `explicitBandProjector p τ`. -/
theorem explicitBandProjector_chernNumber (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ) :
    (1 / Real.pi) * ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
        pullbackFSSymp12 (explicitThetaBasis p τ) τ ![k₁, k₂] = (p : ℝ) ∧
      (1 / (2 * Real.pi) : ℂ) * ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
        Complex.I * berryCurvature (explicitBandProjector p τ) ![k₁, k₂] = -(p : ℂ) := by
  rw [explicitBandProjector_eq_holo]
  exact chernNumber_of_bundleSection p τ (explicitThetaBasis_sec p τ) (explicitThetaBasis_nz p hp τ)

/-! ### 3. No-Go Specialization to Band Projectors -/

/-- No finite-band entire projectively doubly periodic frame `a` with positive integer Chern
invariant `C : ℕ+` can yield a flat Kähler band `holoBandProjector a τ`. -/
theorem no_flat_kahler_band_holoBandProjector {n : ℕ} (C : ℕ+) (τ : ℍ) (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_nz : ∀ z, ∃ j, a j z ≠ 0)
    (hper₁ : ∀ z : ℂ, ∃ c₁ : ℂ, c₁ ≠ 0 ∧ ∀ j : Fin n, a j (z + 2 * Real.pi) = c₁ * a j z)
    (hper₂ : ∀ z : ℂ, ∃ c₂ : ℂ, c₂ ≠ 0 ∧ ∀ j, a j (z + 2 * Real.pi * (τ : ℂ)) = c₂ * a j z)
    (hchern : (1 / Real.pi) * ∫ k₁ in (0 : ℝ)..(2 * Real.pi),
      ∫ k₂ in (0 : ℝ)..(2 * Real.pi), pullbackFSSymp12 a τ ![k₁, k₂] = (C : ℝ)) :
    ¬ IsFlatKahlerBand n (holoBandProjector a τ) := by
  intro hFK; obtain ⟨⟨τ', C'⟩, ⟨_, _, hw'⟩, _⟩ := isFlatKahlerBand_triple_unique hFK
  have hw_const : ∀ k, pullbackFSSymp12 a τ k = C' / (4 * Real.pi) := fun k ↦ by
    rw [← (holoBandProjector_geometry ha ha_nz τ k).1]; exact hw' k
  have hC'_eq : C' = (C : ℝ) := by
    have hcalc : (1 / Real.pi) * ∫ k₁ in (0 : ℝ)..(2 * Real.pi),
        ∫ k₂ in (0 : ℝ)..(2 * Real.pi), pullbackFSSymp12 a τ ![k₁, k₂] = C' := by
      simp_rw [hw_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.pi_ne_zero]; ring
    linarith
  exact no_flat_kahler_band_finite C τ a ha ha_nz hper₁ hper₂ fun z ↦ by
    have hz := toComplexCoord_fromComplexCoord τ z
    rw [← hz, ← pullbackFSSymp12_eq_fubiniStudyPullbackDensity ha τ (by rw [hz]; exact ha_nz z),
      hw_const, hC'_eq, flatKahlerDensity_apply]

/-- Specialization of `no_flat_kahler_band_holoBandProjector` to sections of `L^{⊗ C}`. -/
theorem no_flat_kahler_band_holoBandProjector_of_bundleSection (C : ℕ+) {n : ℕ} (τ : ℍ)
    (a : Fin n → ℂ → ℂ) (ha_sec : ∀ j, IsBundleSection τ (canonicalBundleMultiplier C τ) (a j))
    (ha_nz : ∀ z, ∃ j, a j z ≠ 0) : ¬ IsFlatKahlerBand n (holoBandProjector a τ) :=
  no_flat_kahler_band_holoBandProjector C τ a
    (fun j ↦ ((isBundleSection_iff _ _ _).mp (ha_sec j)).1) ha_nz
    (fun z ↦ ⟨canonicalBundleMultiplier C τ (1, 0) z,
      by simp [canonicalBundleMultiplier_apply], fun j ↦ by
        simpa [latticeShift_apply] using ((isBundleSection_iff _ _ _).mp (ha_sec j)).2 (1, 0) z⟩)
    (fun z ↦ ⟨canonicalBundleMultiplier C τ (0, 1) z,
      by simp [canonicalBundleMultiplier_apply], fun j ↦ by
        simpa [latticeShift_apply] using ((isBundleSection_iff _ _ _).mp (ha_sec j)).2 (0, 1) z⟩)
    (chernNumber_of_bundleSection C τ ha_sec ha_nz).1

/-- No finite-band entire projectively doubly periodic frame `a` has constant `pullbackFSSymp12`
equal to `flatSymplectic12 C` (`C : ℕ+`). -/
theorem pullbackFSSymp12_ne_flatSymplectic12 {n : ℕ} (C : ℕ+) (τ : ℍ) (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_nz : ∀ z, ∃ j, a j z ≠ 0)
    (hper₁ : ∀ z : ℂ, ∃ c₁ : ℂ, c₁ ≠ 0 ∧ ∀ j : Fin n, a j (z + 2 * Real.pi) = c₁ * a j z)
    (hper₂ : ∀ z : ℂ, ∃ c₂ : ℂ, c₂ ≠ 0 ∧ ∀ j, a j (z + 2 * Real.pi * (τ : ℂ)) = c₂ * a j z) :
    ¬ ∀ k, pullbackFSSymp12 a τ k = flatSymplectic12 C := fun hflat ↦
  no_flat_kahler_band_finite C τ a ha ha_nz hper₁ hper₂ fun z ↦ by
    have hz := toComplexCoord_fromComplexCoord τ z
    rw [← hz, ← pullbackFSSymp12_eq_fubiniStudyPullbackDensity ha τ (by rw [hz]; exact ha_nz z),
      hflat, flatSymplectic12_apply, flatKahlerDensity_apply]

/-- For every `p ≥ 2`, `explicitBandProjector p τ` is never a flat Kähler band. -/
theorem explicitBandProjector_not_isFlatKahlerBand (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ) :
    ¬ IsFlatKahlerBand p (explicitBandProjector p τ) := by
  rw [explicitBandProjector_eq_holo]
  exact no_flat_kahler_band_holoBandProjector_of_bundleSection p τ (explicitThetaBasis p τ)
    (explicitThetaBasis_sec p τ) (explicitThetaBasis_nz p hp τ)

/-! ### 4. Unconditional Non-Degenerate Quasi-Kähler Witness (`p = 2`) -/

private lemma explicitThetaBasis_two_even (τ : ℍ) (j : Fin ((2 : ℕ+) : ℕ)) (z : ℂ) :
    explicitThetaBasis (2 : ℕ+) τ j (-z) = explicitThetaBasis (2 : ℕ+) τ j z := by
  let p2 : ℕ+ := (2 : ℕ+)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases j with ⟨j, hj⟩
  have hj2 : j < 2 := hj
  interval_cases j
  · change explicitThetaBasis p2 τ ⟨0, by decide⟩ (-z) = explicitThetaBasis p2 τ ⟨0, by decide⟩ z
    rw [explicitThetaBasis_eq_theta p2 τ ⟨0, by decide⟩ (-z),
      explicitThetaBasis_eq_theta p2 τ ⟨0, by decide⟩ z]
    simp only [Nat.cast_zero, sq, mul_zero, zero_div, zero_mul, add_zero, neg_zero,
      Complex.exp_zero, one_mul, mul_neg, neg_div]
    exact theta_neg _ _
  · change explicitThetaBasis p2 τ ⟨1, by decide⟩ (-z) = explicitThetaBasis p2 τ ⟨1, by decide⟩ z
    rw [explicitThetaBasis_eq_theta p2 τ ⟨1, by decide⟩ (-z),
      explicitThetaBasis_eq_theta p2 τ ⟨1, by decide⟩ z]
    simp only [Nat.cast_one, one_pow, mul_one, one_mul]
    have harg : (p2 : ℂ) * (-z) / (2 * Real.pi) + (τ : ℂ) =
        -(((p2 : ℂ) * z / (2 * Real.pi) + (τ : ℂ)) - (scaledUpperHalfPlane p2 τ : ℂ)) := by
      simp only [p2, scaledUpperHalfPlane_coe, PNat.val_ofNat, Nat.cast_ofNat]; ring
    rw [harg, theta_neg, theta_sub_tau, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [p2, scaledUpperHalfPlane_coe, PNat.val_ofNat, Nat.cast_ofNat]
    field_simp [hpi]; ring

private lemma explicitThetaBasis_two_deriv_zero (τ : ℍ) (j : Fin ((2 : ℕ+) : ℕ)) :
    deriv (explicitThetaBasis (2 : ℕ+) τ j) 0 = 0 := by
  let f := explicitThetaBasis (2 : ℕ+) τ j
  have hf : DifferentiableAt ℂ f 0 := explicitThetaBasis_diff (2 : ℕ+) τ j 0
  have hneg : HasDerivAt (fun z ↦ f (-z)) (deriv f (-0) * (-1)) 0 :=
    (show HasDerivAt f (deriv f (-0)) (-0) by rw [neg_zero]; exact hf.hasDerivAt).comp 0
      (hasDerivAt_id (0 : ℂ)).neg
  have heq : (fun z ↦ f (-z)) = f := funext (explicitThetaBasis_two_even τ j)
  rw [heq, neg_zero] at hneg
  have hd : deriv f 0 = deriv f 0 * (-1) := hf.hasDerivAt.unique hneg
  have h2 : (2 : ℂ) * deriv f 0 = 0 := by linear_combination hd
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma explicitBandProjector_two_det_zero (τ : ℍ) :
    (quantumMetric (explicitBandProjector (2 : ℕ+) τ) 0).det = 0 := by
  let p2 : ℕ+ := (2 : ℕ+)
  have hp2 : 2 ≤ (p2 : ℕ) := by decide
  rw [(explicitBandProjector_geometry p2 hp2 τ 0).2.2.2.2, pullbackFSSymp12_apply]
  have hdd := ddbar_log_sumSqNorm (explicitThetaBasis_diff p2 τ) τ
    (explicitThetaBasis_nz p2 hp2 τ (toComplexCoord τ 0))
  have hz0 : toComplexCoord τ 0 = 0 := by
    simp only [toComplexCoord_apply, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
  rw [hz0] at hdd
  dsimp only [p2] at hdd
  simp only [explicitThetaBasis_two_deriv_zero, Complex.normSq_zero, zero_mul,
    Finset.sum_const_zero, sub_zero, zero_div, Complex.ofReal_zero] at hdd
  rw [hdd, Complex.zero_re, mul_zero, zero_pow two_ne_zero]

/-- For every `τ ∈ ℍ`, the `p = 2` explicit theta-model projector is not a Kähler band because
its quantum metric degenerates at `k = 0`. -/
theorem explicitBandProjector_two_not_isKahlerBand (τ : ℍ) :
    ¬ IsKahlerBand ((2 : ℕ+) : ℕ) (explicitBandProjector (2 : ℕ+) τ) := by
  intro hK
  obtain ⟨_, _, _, _, hpos⟩ := (isKahlerBand_iff ((2 : ℕ+) : ℕ) _).mp hK
  exact (hpos 0).ne' (explicitBandProjector_two_det_zero τ)

/-- For every `τ ∈ ℍ`, the `p = 2` explicit theta-model projector is a non-constant
quasi-Kähler band. -/
theorem explicitBandProjector_two_isQuasiKahlerBand (τ : ℍ) :
    IsQuasiKahlerBand ((2 : ℕ+) : ℕ) (explicitBandProjector (2 : ℕ+) τ) := by
  have hp2 : 2 ≤ ((2 : ℕ+) : ℕ) := by decide
  rw [isQuasiKahlerBand_def]
  refine ⟨explicitBandProjector_isSmoothBandProjector (2 : ℕ+) hp2 τ, ?_,
    ⟨0, explicitBandProjector_two_det_zero τ⟩,
    fun _ ↦ complexStructMat τ, isOrientedComplexStruct_const_complexStructMat τ,
    explicitBandProjector_isJHolomorphic (2 : ℕ+) hp2 τ⟩
  let r0 : Fin ((2 : ℕ+) : ℕ) := ⟨0, by decide⟩
  let z₀ := thetaBasisZero (2 : ℕ+) 0 τ (r0 : ℤ) 0 0
  let z₁ := thetaBasisZero (2 : ℕ+) 1 τ (r0 : ℤ) 0 0
  have hz₀ : thetaBasisSection (2 : ℕ+) 0 τ z₀ = 0 := thetaBasisSection_zero_at (2 : ℕ+) 0 τ r0 0 0
  have hz₁ : thetaBasisSection (2 : ℕ+) 1 τ z₁ = 0 := thetaBasisSection_zero_at (2 : ℕ+) 1 τ r0 0 0
  have hnz : thetaBasisSection (2 : ℕ+) 0 τ z₁ ≠ 0 := by
    obtain ⟨j, hj⟩ := explicitThetaBasis_nz (2 : ℕ+) hp2 τ z₁
    rw [explicitThetaBasis_apply] at hj
    match j with
    | ⟨0, _⟩ => exact hj
    | ⟨1, _⟩ => exact False.elim (hj hz₁)
  refine ⟨fromComplexCoord τ z₀, fromComplexCoord τ z₁, fun heq ↦ ?_⟩
  have h00 := congrArg
    (fun M : Matrix (Fin ((2 : ℕ+) : ℕ)) (Fin ((2 : ℕ+) : ℕ)) ℂ ↦ M 0 0) heq
  rw [explicitBandProjector_entry, explicitBandProjector_entry,
    toComplexCoord_fromComplexCoord, toComplexCoord_fromComplexCoord] at h00
  simp only [Fin.val_zero, hz₀, zero_mul, zero_div] at h00
  have hnum : thetaBasisSection (2 : ℕ+) 0 τ z₁ * star (thetaBasisSection (2 : ℕ+) 0 τ z₁) ≠ 0 :=
    mul_ne_zero hnz (star_ne_zero.mpr hnz)
  have hden : ((sumSqNorm (explicitThetaBasis (2 : ℕ+) τ) z₁ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sumSqNorm_pos (explicitThetaBasis_nz (2 : ℕ+) hp2 τ z₁)).ne'
  exact div_ne_zero hnum hden h00.symm

end
end
end Papers.arxiv_2107_09039
