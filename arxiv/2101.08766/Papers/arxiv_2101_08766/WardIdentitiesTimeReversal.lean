module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Marguet, Elisabeth Agoritsas,
   Léonie Canet, Vivien Lecomte, "Supersymmetries in non-equilibrium Langevin dynamics",
   arXiv:2101.08766 (v4), https://arxiv.org/abs/2101.08766, DOI:
   https://doi.org/10.1103/PhysRevE.104.044120. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08766.GrassmannActions
public import Papers.arxiv_2101_08766.DiscreteTimeReversal
public import Papers.arxiv_2101_08766.ExteriorWardHelpers

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Ward Identities, Causal Modified FDRs, and Time-Reversal Dualities

Formalization of Sections 3 and 5 (Eqs. 14–18, Footnote 6, Schwinger–Dyson identity, and Eqs.
22–28) of Marguet, Agoritsas, Canet, and Lecomte (`arXiv:2101.08766v4`) under standard Lean
axioms:

1. **Grassmann left-cancellation & lifted expectations**: `grassmannLeftCancel`,
   `exteriorAlgebra_grassmannLeftCancel`, `liftGrassmannExpectation`.
2. **Berezin–Lebesgue Ward & Schwinger–Dyson identities**: `brst_ward_identity` (Eq. 14),
   `exteriorAlgebra_brst_ward_identity`, `ps1_ward_identity` (Eq. 15), `ps2_ward_identity` (Eq.
   16), `schwinger_dyson_noise_response_identity`, `schwinger_dyson_forwardNoise_identity`, proved
   via coordinate IBP (`IsHIBPAdmissible`, `IsKIBPAdmissible`) and `omWeight_bridge_bosonic` on
   `pathExpectation`.
3. **Causal inverse-transpose vanishing & causal modified FDRs**:
   `discreteCausalTransposeInv_eq_zero_of_gt` (Footnote 6),
   `stratonovichGrassmannMatrix_transposeInv_eq_zero_of_gt`, `modified_fdr_driving_of_causal`
   (Eq. 17), and `modified_fdr_potential_of_causal` (Eq. 18) for `timeIdx p₂ < timeIdx p₁`.
4. **Time-reversal $\mathrm{TR}_{1,2}$, adjoint dualities & Gaussian witnesses**: `timeRev`,
   `revField`, `adjointLangevinDrift`, `tr1ResponseField`, `tr2ResponseField`,
   `tr1_msrAction_eq_sub`, `tr2_msrAction_eq_sub`, `tr1_factorizedAdjointSusy_eq_adjointSusy`,
   `tr2_factorizedAdjointSusy_eq_adjointSusy`, `grassmann_correlator_eq_adjoint_response`,
   `adjoint_response_fdr_driving` (Eq. 26), `adjoint_response_fdr_potential` (Eq. 27), plus
   unconditional $K = 2$ witnesses (`brst_ward_identity_witness`,
   `schwinger_dyson_forwardNoise_stochastic_witness`, `ward_timeReversal_ou_witness`,
   `causal_modified_fdr_witness`).

## Source correspondence (`KPZ_symmetries_short_8.tex`)
* Eqs. (14)–(18), Footnote 6, Schwinger–Dyson (L840–940); Eqs. (22)–(28) (L1111–1246).
-/

public section

open ProbabilityTheory Matrix Superalgebra CliffordAlgebra MeasureTheory intervalIntegral

namespace Papers.arxiv_2101_08766

/-! ### 1. Grassmann parameter left-cancellation and ExteriorAlgebra instantiation -/

section GrassmannCancellation

/-- Left-cancellation of an odd Grassmann symmetry parameter `ε ∈ 𝒜 1` on any submodule
`V ≤ LinearMap.ker D` annihilated by an odd superderivation `D` of parity `1` satisfying
`D ε = 1`: applying `D` recovers `v` from `ε * v` via the graded Leibniz rule. -/
theorem grassmannLeftCancel {A : Type*} [Ring A] [Algebra ℝ A]
    {𝒜 : ZMod 2 → Submodule ℝ A} {ε : A} (hε : ε ∈ 𝒜 1) {D : A →ₗ[ℝ] A}
    (hD : IsSuperderivation 𝒜 1 D) (hDε : D ε = 1) {V : Submodule ℝ A}
    (hV : V ≤ LinearMap.ker D) {a b : A} (ha : a ∈ V) (hb : b ∈ V)
    (heq : ε * a = ε * b) : a = b := by
  have hretract : ∀ v ∈ V, D (ε * v) = v := fun v hv ↦ by
    have hDv : D v = 0 := LinearMap.mem_ker.mp (hV hv)
    rw [hD.leibniz hε v, hDε, one_mul, hDv, mul_zero, smul_zero, add_zero]
  rw [← hretract a ha, ← hretract b hb, heq]

/-- Zero-specialization of `grassmannLeftCancel`: if `ε * a = 0` for `a ∈ V`, then `a = 0`. -/
theorem grassmannLeftCancel_eq_zero {A : Type*} [Ring A] [Algebra ℝ A]
    {𝒜 : ZMod 2 → Submodule ℝ A} {ε : A} (hε : ε ∈ 𝒜 1) {D : A →ₗ[ℝ] A}
    (hD : IsSuperderivation 𝒜 1 D) (hDε : D ε = 1) {V : Submodule ℝ A}
    (hV : V ≤ LinearMap.ker D) {a : A} (ha : a ∈ V) (heq : ε * a = 0) : a = 0 :=
  grassmannLeftCancel hε hD hDε hV ha V.zero_mem (by rw [heq, mul_zero])

section ExteriorInstantiation

variable (W_fields : Type*) [AddCommGroup W_fields] [Module ℝ W_fields]

/-- The distinguished Grassmann symmetry parameter `ε = ExteriorAlgebra.ι ℝ (1, 0)` inside
`ExteriorAlgebra ℝ (ℝ × W_fields)`. -/
noncomputable def grassmannParam : ExteriorAlgebra ℝ (ℝ × W_fields) :=
  ExteriorAlgebra.ι ℝ ((1 : ℝ), (0 : W_fields))
/-- Definitional unfolding of `grassmannParam`. -/
theorem grassmannParam_def :
    grassmannParam W_fields = ExteriorAlgebra.ι ℝ ((1 : ℝ), (0 : W_fields)) := (rfl)

/-- The subalgebra of dynamical Grassmann field polynomials inside
`ExteriorAlgebra ℝ (ℝ × W_fields)` generated by `W_fields` via `LinearMap.inr`. -/
noncomputable def grassmannFieldSubalgebra :
    Subalgebra ℝ (ExteriorAlgebra ℝ (ℝ × W_fields)) :=
  AlgHom.range (ExteriorAlgebra.map (LinearMap.inr ℝ ℝ W_fields))
/-- Definitional unfolding of `grassmannFieldSubalgebra`. -/
theorem grassmannFieldSubalgebra_def : grassmannFieldSubalgebra W_fields =
    AlgHom.range (ExteriorAlgebra.map (LinearMap.inr ℝ ℝ W_fields)) := (rfl)
/-- Membership characterization for `grassmannFieldSubalgebra W_fields`. -/
@[simp, grind =] theorem mem_grassmannFieldSubalgebra_iff (x : ExteriorAlgebra ℝ (ℝ × W_fields)) :
    x ∈ grassmannFieldSubalgebra W_fields ↔
      ∃ w : ExteriorAlgebra ℝ W_fields, ExteriorAlgebra.map (LinearMap.inr ℝ ℝ W_fields) w = x :=
  (Iff.rfl)

/-- Odd interior contraction `∂_ε` on `ExteriorAlgebra ℝ (ℝ × W_fields)` along the first
coordinate functional `LinearMap.fst ℝ ℝ W_fields`. -/
noncomputable def grassmannParamDeriv :
    ExteriorAlgebra ℝ (ℝ × W_fields) →ₗ[ℝ] ExteriorAlgebra ℝ (ℝ × W_fields) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ℝ × W_fields)))
    (LinearMap.fst ℝ ℝ W_fields)
/-- Definitional unfolding of `grassmannParamDeriv`. -/
theorem grassmannParamDeriv_def : grassmannParamDeriv W_fields =
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ℝ × W_fields)))
      (LinearMap.fst ℝ ℝ W_fields) := (rfl)
/-- Pointwise evaluation of `grassmannParamDeriv`. -/
@[simp, grind =] theorem grassmannParamDeriv_apply (x : ExteriorAlgebra ℝ (ℝ × W_fields)) :
    grassmannParamDeriv W_fields x = CliffordAlgebra.contractLeft
      (Q := (0 : QuadraticForm ℝ (ℝ × W_fields))) (LinearMap.fst ℝ ℝ W_fields) x := (rfl)

/-- The Grassmann symmetry parameter `grassmannParam W_fields` has odd parity `1`. -/
theorem grassmannParam_mem_one : grassmannParam W_fields ∈
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (ℝ × W_fields)) 1 := by
  rw [grassmannParam_def]; exact CliffordAlgebra.ι_mem_evenOdd_one _ _
/-- `grassmannParamDeriv W_fields` is an odd superderivation of parity `1`. -/
theorem isSuperderivation_grassmannParamDeriv :
    IsSuperderivation (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (ℝ × W_fields))) 1
      (grassmannParamDeriv W_fields) := by
  rw [grassmannParamDeriv_def]; exact isSuperderivation_contractLeft (LinearMap.fst ℝ ℝ W_fields)
/-- `grassmannParamDeriv W_fields` maps `grassmannParam W_fields` to `1`. -/
theorem grassmannParamDeriv_grassmannParam :
    grassmannParamDeriv W_fields (grassmannParam W_fields) = 1 := by
  rw [grassmannParamDeriv_apply, grassmannParam_def,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℝ (ℝ × W_fields)),
    LinearMap.fst_apply, map_one]

/-- Every element of `grassmannFieldSubalgebra W_fields` is annihilated by `grassmannParamDeriv`. -/
theorem grassmannFieldSubalgebra_le_ker_grassmannParamDeriv :
    (grassmannFieldSubalgebra W_fields).toSubmodule ≤
      LinearMap.ker (grassmannParamDeriv W_fields) := by
  rintro x ⟨w, hw⟩; rw [← hw, LinearMap.mem_ker, grassmannParamDeriv_apply]
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ℝ × W_fields)))
    (LinearMap.fst ℝ ℝ W_fields) (ExteriorAlgebra.map (LinearMap.inr ℝ ℝ W_fields) w) = 0
  rw [ExteriorAlgebra.contractLeft_map]
  have hcomp : (LinearMap.fst ℝ ℝ W_fields).comp (LinearMap.inr ℝ ℝ W_fields) = 0 := by
    ext v; simp
  rw [hcomp, LinearMap.map_zero, LinearMap.zero_apply, map_zero]

/-- Explicit left-cancellation of `grassmannParam W_fields` on `grassmannFieldSubalgebra W_fields`:
if `ε * a = ε * b` for field elements `a, b ∈ grassmannFieldSubalgebra W_fields`, then `a = b`. -/
theorem exteriorAlgebra_grassmannLeftCancel {a b : ExteriorAlgebra ℝ (ℝ × W_fields)}
    (ha : a ∈ grassmannFieldSubalgebra W_fields) (hb : b ∈ grassmannFieldSubalgebra W_fields)
    (heq : grassmannParam W_fields * a = grassmannParam W_fields * b) : a = b :=
  grassmannLeftCancel (grassmannParam_mem_one W_fields)
    (isSuperderivation_grassmannParamDeriv W_fields) (grassmannParamDeriv_grassmannParam W_fields)
    (grassmannFieldSubalgebra_le_ker_grassmannParamDeriv W_fields) ha hb heq

/-- Left contraction by `grassmannParamDeriv W_fields` retracts multiplication by `grassmannParam`
on `grassmannFieldSubalgebra W_fields`. -/
theorem grassmannParamDeriv_grassmannParam_mul_of_mem {x : ExteriorAlgebra ℝ (ℝ × W_fields)}
    (hx : x ∈ grassmannFieldSubalgebra W_fields) :
    grassmannParamDeriv W_fields (grassmannParam W_fields * x) = x := by
  have hker : grassmannParamDeriv W_fields x = 0 :=
    LinearMap.mem_ker.mp (grassmannFieldSubalgebra_le_ker_grassmannParamDeriv W_fields hx)
  rw [grassmannParamDeriv_apply, grassmannParam_def, CliffordAlgebra.contractLeft_ι_mul,
    LinearMap.fst_apply, one_smul, ← grassmannParamDeriv_apply, hker, mul_zero, sub_zero]

/-- Canonical lift of an `ℝ`-linear dynamical expectation `E₀ : ExteriorAlgebra ℝ W_fields →ₗ[ℝ] ℝ`
to `ExteriorAlgebra ℝ (ℝ × W_fields)` preserving the external Grassmann parameter `ε`. -/
noncomputable def liftGrassmannExpectation (E₀ : ExteriorAlgebra ℝ W_fields →ₗ[ℝ] ℝ) :
    ExteriorAlgebra ℝ (ℝ × W_fields) →ₗ[ℝ] ExteriorAlgebra ℝ (ℝ × W_fields) :=
  let projW := E₀.comp (ExteriorAlgebra.map (LinearMap.snd ℝ ℝ W_fields)).toLinearMap
  (Algebra.linearMap ℝ _).comp projW + (LinearMap.mulLeft ℝ (grassmannParam W_fields)).comp
    ((Algebra.linearMap ℝ _).comp (projW.comp (grassmannParamDeriv W_fields)))

/-- Definitional unfolding of `liftGrassmannExpectation`. -/
theorem liftGrassmannExpectation_def (E₀ : ExteriorAlgebra ℝ W_fields →ₗ[ℝ] ℝ) :
    liftGrassmannExpectation W_fields E₀ =
      let projW := E₀.comp (ExteriorAlgebra.map (LinearMap.snd ℝ ℝ W_fields)).toLinearMap
      (Algebra.linearMap ℝ _).comp projW + (LinearMap.mulLeft ℝ (grassmannParam W_fields)).comp
        ((Algebra.linearMap ℝ _).comp (projW.comp (grassmannParamDeriv W_fields))) := (rfl)

/-- Pointwise evaluation of `liftGrassmannExpectation`. -/
@[simp, grind =] theorem liftGrassmannExpectation_apply
    (E₀ : ExteriorAlgebra ℝ W_fields →ₗ[ℝ] ℝ) (z : ExteriorAlgebra ℝ (ℝ × W_fields)) :
    liftGrassmannExpectation W_fields E₀ z =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × W_fields))
        (E₀ (ExteriorAlgebra.map (LinearMap.snd ℝ ℝ W_fields) z)) +
      grassmannParam W_fields * algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × W_fields))
        (E₀ (ExteriorAlgebra.map (LinearMap.snd ℝ ℝ W_fields)
          (grassmannParamDeriv W_fields z))) := (rfl)

private lemma map_snd_grassmannParam :
    ExteriorAlgebra.map (LinearMap.snd ℝ ℝ W_fields) (grassmannParam W_fields) = 0 := by
  rw [grassmannParam_def, ExteriorAlgebra.map_apply_ι, LinearMap.snd_apply, map_zero]

/-- `liftGrassmannExpectation` commutes with left multiplication by `grassmannParam W_fields`. -/
theorem liftGrassmannExpectation_grassmannParam_mul
    (E₀ : ExteriorAlgebra ℝ W_fields →ₗ[ℝ] ℝ) (z : ExteriorAlgebra ℝ (ℝ × W_fields)) :
    liftGrassmannExpectation W_fields E₀ (grassmannParam W_fields * z) =
      grassmannParam W_fields * liftGrassmannExpectation W_fields E₀ z := by
  rw [liftGrassmannExpectation_apply, liftGrassmannExpectation_apply, map_mul,
    map_snd_grassmannParam, zero_mul, map_zero, map_zero, zero_add]
  have hderiv : ExteriorAlgebra.map (LinearMap.snd ℝ ℝ W_fields)
      (grassmannParamDeriv W_fields (grassmannParam W_fields * z)) =
      ExteriorAlgebra.map (LinearMap.snd ℝ ℝ W_fields) z := by
    rw [grassmannParamDeriv_apply, grassmannParam_def, CliffordAlgebra.contractLeft_ι_mul,
      LinearMap.fst_apply, one_smul, map_sub, map_mul, ← grassmannParam_def,
      map_snd_grassmannParam, zero_mul, sub_zero]
  rw [hderiv, mul_add, ← mul_assoc, grassmannParam_def, ExteriorAlgebra.ι_sq_zero, zero_mul,
    add_zero]

/-- On `grassmannFieldSubalgebra W_fields`, `liftGrassmannExpectation` evaluates inside
`grassmannFieldSubalgebra W_fields`. -/
theorem liftGrassmannExpectation_mem_grassmannFieldSubalgebra
    (E₀ : ExteriorAlgebra ℝ W_fields →ₗ[ℝ] ℝ) {z : ExteriorAlgebra ℝ (ℝ × W_fields)}
    (hz : z ∈ grassmannFieldSubalgebra W_fields) :
    liftGrassmannExpectation W_fields E₀ z ∈ grassmannFieldSubalgebra W_fields := by
  have hker : grassmannParamDeriv W_fields z = 0 :=
    LinearMap.mem_ker.mp (grassmannFieldSubalgebra_le_ker_grassmannParamDeriv W_fields hz)
  rw [liftGrassmannExpectation_apply, hker, map_zero, map_zero, map_zero, mul_zero, add_zero]
  exact Subalgebra.algebraMap_mem _ _

end ExteriorInstantiation

end GrassmannCancellation

/-! ### 2. Berezin–Lebesgue BRST, PS₁, PS₂ Ward identities and Schwinger–Dyson identity -/

section WardIdentities

private lemma one_inv_mul_complex_eq {K : ℕ} (v : Fin K → ℝ) (p : Fin K) :
    (∑ l : Fin K, (((1 : Matrix (Fin K) (Fin K) ℝ)⁻¹ p l : ℝ) : ℂ) * (v l : ℂ)) =
      (v p : ℂ) := by
  simp [Matrix.inv_eq_right_inv (Matrix.one_mul 1), Matrix.one_apply, apply_ite Complex.ofReal]

private lemma omWeight_bridge_one {K : ℕ} (T : ℝ) {u gradH : (Fin K → ℝ) → Fin K → ℝ}
    (hDetEq : ∀ h, (corrSusyMat K (fun v p ↦ u v p + gradH v p) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat K 1 u gradH h).det)
    (F : (Fin K → ℝ) → (Fin K → ℝ) → ℂ) :
    pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (F h k)) =
      pathExpectation K (corrAdjSusyWeight K 1 T u gradH)
        (fun h k ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (F h k)) := by
  have hDetEq' : ∀ h, (corrSusyMat K (fun v p ↦ u v p +
      ∑ q, (1 : Matrix (Fin K) (Fin K) ℝ) p q * gradH v q) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat K 1 u gradH h).det := fun h ↦ by
    simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] using hDetEq h
  simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] using omWeight_bridge_bosonic (1 : Matrix (Fin K) (Fin K) ℝ) T u gradH hDetEq' F

/-- **BRST Ward identity** (Eq. 14, L854) in discrete-time Berezin–Lebesgue path integrals
for unit diffusion `D = 1`: $\langle h_{p_1} \hat{h}_{p_2} \rangle =
-\langle \Psi_{p_1} \bar{\Psi}_{p_2} \rangle$. -/
theorem brst_ward_identity {K : ℕ} (T : ℝ) {η : (Fin K → ℝ) → Fin K → ℝ} (p₁ p₂ : Fin K)
    (hη : ∀ h p, DifferentiableAt ℝ (fun u ↦ η u p) h)
    (hη₂ : ∀ h p q, DifferentiableAt ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single q 1)) h)
    (hSchwarz : ∀ h p q r,
      fderiv ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single q 1)) h (Pi.single r 1) =
      fderiv ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single r 1)) h (Pi.single q 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K 1 T η h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K 1 T η h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K 1 T η h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K 1 T η h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ grassmannGen K r *
      ((hAlg K p₁ h k * grassmannConjGen K p₂) * corrSusyWeight K 1 T η h k))) :
    pathExpectation K (corrSusyWeight K 1 T η) (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) =
      -pathExpectation K (corrSusyWeight K 1 T η)
        (fun _ _ ↦ grassmannGen K p₁ * grassmannConjGen K p₂) :=
  pathExpectation_brst_ward (1 : Matrix (Fin K) (Fin K) ℝ) T p₁ p₂ hη hη₂ hSchwarz hk₁ hk₂ hh₁
    hh₂ hHIBP

/-- Specialization of `liftGrassmannExpectation` and `exteriorAlgebra_grassmannLeftCancel` to
`berezinPathFunctional K T η`, lifting `brst_ward_identity` into
`ExteriorAlgebra ℝ (ℝ × (Fin K ⊕ Fin K → ℝ))`. -/
theorem exteriorAlgebra_brst_ward_identity {K : ℕ} (T : ℝ) {η : (Fin K → ℝ) → Fin K → ℝ}
    (p₁ p₂ : Fin K)
    (hη : ∀ h p, DifferentiableAt ℝ (fun u ↦ η u p) h)
    (hη₂ : ∀ h p q, DifferentiableAt ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single q 1)) h)
    (hSchwarz : ∀ h p q r,
      fderiv ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single q 1)) h (Pi.single r 1) =
      fderiv ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single r 1)) h (Pi.single q 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K 1 T η h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K 1 T η h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K 1 T η h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K 1 T η h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ grassmannGen K r *
      ((hAlg K p₁ h k * grassmannConjGen K p₂) * corrSusyWeight K 1 T η h k))) :
    let W := Fin K ⊕ Fin K → ℝ
    let E₀ := berezinPathFunctional K T η
    let B := algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × W))
      (pathExpectation K (corrSusyWeight K 1 T η) (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k)).re
    let ψ₁ := ExteriorAlgebra.map (LinearMap.inr ℝ ℝ W)
      (ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl p₁) (1 : ℝ)))
    let psiBar₂ := ExteriorAlgebra.map (LinearMap.inr ℝ ℝ W)
      (ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr p₂) (1 : ℝ)))
    liftGrassmannExpectation W E₀ (grassmannParam W * (ψ₁ * psiBar₂)) =
      grassmannParam W * liftGrassmannExpectation W E₀ (ψ₁ * psiBar₂) ∧
    liftGrassmannExpectation W E₀ (ψ₁ * psiBar₂) ∈ grassmannFieldSubalgebra W ∧
    B = -liftGrassmannExpectation W E₀ (ψ₁ * psiBar₂) := by
  intro W E₀ B ψ₁ psiBar₂
  have hmem : ψ₁ * psiBar₂ ∈ grassmannFieldSubalgebra W := Subalgebra.mul_mem _ ⟨_, rfl⟩ ⟨_, rfl⟩
  have hlift_mem := liftGrassmannExpectation_mem_grassmannFieldSubalgebra W E₀ hmem
  have hker : grassmannParamDeriv W (ψ₁ * psiBar₂) = 0 :=
    LinearMap.mem_ker.mp (grassmannFieldSubalgebra_le_ker_grassmannParamDeriv W hmem)
  have hPsi_val : liftGrassmannExpectation W E₀ (ψ₁ * psiBar₂) =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × W))
        (pathExpectation K (corrSusyWeight K 1 T η)
          (fun _ _ ↦ grassmannGen K p₁ * grassmannConjGen K p₂)).re := by
    rw [liftGrassmannExpectation_apply, hker, map_zero, map_zero, map_zero, mul_zero, add_zero]
    have hsnd : ExteriorAlgebra.map (LinearMap.snd ℝ ℝ W) (ψ₁ * psiBar₂) =
        ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl p₁) (1 : ℝ)) *
          ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr p₂) (1 : ℝ)) := by
      simp [ψ₁, psiBar₂, ExteriorAlgebra.map_apply_ι]
    rw [hsnd, berezinPathFunctional_gen_mul_conjGen]
  have hbr := congr_arg Complex.re
    (brst_ward_identity T p₁ p₂ hη hη₂ hSchwarz hk₁ hk₂ hh₁ hh₂ hHIBP)
  rw [Complex.neg_re] at hbr
  have hzero : grassmannParam W * (B + liftGrassmannExpectation W E₀ (ψ₁ * psiBar₂)) = 0 := by
    rw [show B + liftGrassmannExpectation W E₀ (ψ₁ * psiBar₂) = 0 by
      dsimp only [B]; rw [hPsi_val, ← map_add, hbr, neg_add_cancel, map_zero], mul_zero]
  exact ⟨liftGrassmannExpectation_grassmannParam_mul W E₀ (ψ₁ * psiBar₂), hlift_mem,
    eq_neg_of_add_eq_zero_left (exteriorAlgebra_grassmannLeftCancel W
      (Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _) hlift_mem)
      (grassmannFieldSubalgebra W).zero_mem (by rw [hzero, mul_zero]))⟩

/-- **First Parisi–Sourlas Ward identity ($\mathrm{PS}_1$)** (Eq. 15, L865) in discrete-time
Berezin–Lebesgue path integrals: $\langle h_{p_1} u_{p_2} \rangle =
T \langle h_{p_1} \hat{h}_{p_2} \rangle - T \langle \bar{\Psi}_{p_1} \Psi_{p_2} \rangle^\dagger$,
where $u = \partial_t h - g[h]$ and $\eta = u + \nabla \mathcal{H}$ satisfies the forward/adjoint
determinant-Jacobian balance `hDetEq`. -/
theorem ps1_ward_identity {K : ℕ} {T : ℝ} (hT : T ≠ 0)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} (p₁ p₂ : Fin K)
    (hDetEq : ∀ h,
      (corrSusyMat K (fun v p ↦ u v p + gradH v p) h).det =
        Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
          (corrAdjSusyMat K 1 u gradH h).det)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b,
      DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h q : ℂ)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hk₂ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K q h k)) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hk₃ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₁ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h q : ℂ)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₂ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K q h k)) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₃ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hHIBP : ∀ q r, IsHIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K 1 T u).cH r *
      ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hKIBP : ∀ q r, IsKIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K 1 T u).cK r h *
      ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K 1 T u gradH h k))) :
    pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h p₂ : ℂ)) =
      (T : ℂ) • pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) -
      (T : ℂ) • pathExpectation K (corrAdjSusyWeight K 1 T u gradH)
        (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) := by
  have hps1 := pathExpectation_corrPs1_ward_mul_D (D := (1 : Matrix (Fin K) (Fin K) ℝ))
    Matrix.isSymm_one (by simp) hT p₁ p₂ hu hgradH hu₂ hgradH₂ hSchwarz_u hSchwarz_gradH
    (fun q h ↦ by simpa only [one_inv_mul_complex_eq] using hk₁ q h) hk₂ hk₃
    (fun q ↦ by simpa only [one_inv_mul_complex_eq] using hh₁ q) hh₂ hh₃ hHIBP hKIBP
  simp only [hAlg_def, hHatAlg_def, ← map_mul] at hps1 ⊢
  rw [omWeight_bridge_one T hDetEq (fun h _ ↦ (h p₁ : ℂ) * (u h p₂ : ℂ)),
    omWeight_bridge_one T hDetEq (fun h k ↦ (h p₁ : ℂ) * (Complex.I * (k p₂ : ℂ)))]
  simpa only [Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← map_mul] using hps1

/-- **Second Parisi–Sourlas Ward identity ($\mathrm{PS}_2$)** (Eq. 16, L875) in discrete-time
Berezin–Lebesgue path integrals: $\langle h_{p_1} (\nabla \mathcal{H})_{p_2} \rangle =
T \langle h_{p_1} \hat{h}_{p_2} \rangle + T \langle \bar{\Psi}_{p_1} \Psi_{p_2} \rangle^\dagger$.
-/
theorem ps2_ward_identity {K : ℕ} {T : ℝ} (hT : T ≠ 0)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} (p₁ p₂ : Fin K)
    (hDetEq : ∀ h, (corrSusyMat K (fun v p ↦ u v p + gradH v p) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat K 1 u gradH h).det)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b,
      DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hk₃ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₃ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hKIBP : ∀ r, IsKIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K 1 T u gradH h k))) :
    pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) =
      (T : ℂ) • pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) +
      (T : ℂ) • pathExpectation K (corrAdjSusyWeight K 1 T u gradH)
        (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) := by
  have hps2 := pathExpectation_corrPs2_ward (D := (1 : Matrix (Fin K) (Fin K) ℝ))
    Matrix.isSymm_one hT p₁ p₂ hu hgradH hu₂ hgradH₂ hSchwarz_u hSchwarz_gradH
    hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP
  simp only [hAlg_def, hHatAlg_def, ← map_mul] at hps2 ⊢
  rw [omWeight_bridge_one T hDetEq (fun h _ ↦ (h p₁ : ℂ) * (gradH h p₂ : ℂ)),
    omWeight_bridge_one T hDetEq (fun h k ↦ (h p₁ : ℂ) * (Complex.I * (k p₂ : ℂ)))]
  exact hps2

/-- **Schwinger–Dyson noise-response identity** (L937–940) in discrete-time Berezin–Lebesgue path
integrals for unit diffusion `D = 1`: $\langle h_{p_1} (\eta_{p_2}(h) - 2T\hat{h}_{p_2}) \rangle
= 0$. -/
theorem schwinger_dyson_noise_response_identity {K : ℕ} (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (p₁ p₂ : Fin K)
    (hKIBP : IsKIBPAdmissible K (fun h k ↦ hAlg K p₁ h k * corrSusyWeight K 1 T η h k)) :
    pathExpectation K (corrSusyWeight K 1 T η) (fun h k ↦ hAlg K p₁ h k *
      (algebraMap ℂ (ComplexGrassmannAlgebra K) (η h p₂ : ℂ) -
        (2 * T) • hHatAlg K p₂ h k)) = 0 := by
  have hsd := pathExpectation_corrSchwingerDyson (D := (1 : Matrix (Fin K) (Fin K) ℝ))
    Matrix.isSymm_one T η p₁ p₂ hKIBP
  simpa only [Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hsd

/-- Decomposition of `forwardNoise` as $(\dot{h}_i(t) - g_i[h(t)]) + \partial_i\mathcal{H}[h(t)]$.
-/
theorem forwardNoise_eq_sub_add_coordPartial {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    forwardNoise H g h hDot t i = (hDot t i - g (h t) i) + coordPartial i H (h t) := by
  simp only [forwardNoise_apply, langevinDrift_apply]; ring

/-- Specialization of `schwinger_dyson_noise_response_identity` to the continuum-notation forward
noise `η v p = forwardNoise H g (hTraj v) (hDotTraj v) t₂ p`:
$\langle h_{p_1}(\eta^{\mathrm{fwd}}_{t_2, p_2}[h] - 2T\hat{h}_{p_2}) \rangle = 0$. -/
theorem schwinger_dyson_forwardNoise_identity {K : ℕ} (H : (Fin K → ℝ) → ℝ)
    (g : (Fin K → ℝ) → Fin K → ℝ) (T : ℝ) (hTraj hDotTraj : (Fin K → ℝ) → ℝ → Fin K → ℝ)
    (t₂ : ℝ) (p₁ p₂ : Fin K)
    (hKIBP : IsKIBPAdmissible K (fun h k ↦ hAlg K p₁ h k *
      corrSusyWeight K 1 T (fun v p ↦ forwardNoise H g (hTraj v) (hDotTraj v) t₂ p) h k)) :
    pathExpectation K
      (corrSusyWeight K 1 T (fun v p ↦ forwardNoise H g (hTraj v) (hDotTraj v) t₂ p))
      (fun h k ↦ hAlg K p₁ h k *
        (algebraMap ℂ (ComplexGrassmannAlgebra K)
          (forwardNoise H g (hTraj h) (hDotTraj h) t₂ p₂ : ℂ) -
          (2 * T) • hHatAlg K p₂ h k)) = 0 :=
  schwinger_dyson_noise_response_identity T
    (fun v p ↦ forwardNoise H g (hTraj v) (hDotTraj v) t₂ p) p₁ p₂ hKIBP

end WardIdentities

/-! ### 3. Discrete-time causal inverse-transpose vanishing and causal modified FDRs -/

section CausalMatrixAndModifiedFDRs

/-- **Discrete-time causal inverse vanishing** (L861): if $M$ is block lower-triangular in the
time index ($M_{(k', i), (k, j)} = 0$ whenever $k' < k$) and invertible (`IsUnit M.det`), then
$M^{-1}_{(k', i), (k, j)} = 0$ for all $k' < k$. -/
theorem discreteCausalInv_eq_zero_of_lt {N : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix (Fin N × ι) (Fin N × ι) R)
    (hLower : ∀ (k' k : Fin N) (i j : ι), k' < k → M (k', i) (k, j) = 0)
    (hUnit : IsUnit M.det) {k' k : Fin N} (hk : k' < k) (i j : ι) :
    M⁻¹ (k', i) (k, j) = 0 := by
  let : Invertible M.det := hUnit.invertible
  let : Invertible M := Matrix.invertibleOfDetInvertible M
  have hBlock : M.BlockTriangular (OrderDual.toDual ∘ Prod.fst) := fun p q hpq ↦
    hLower p.1 q.1 p.2 q.2 hpq
  exact (Matrix.blockTriangular_inv_of_blockTriangular hBlock) (i := (k', i)) (j := (k, j)) hk

/-- **Discrete-time causal inverse-transpose vanishing** (Footnote 6, L886–906): for any
invertible block lower-triangular matrix $M : \mathrm{Matrix}\,(\mathrm{Fin}\,N \times \iota)\,
(\mathrm{Fin}\,N \times \iota)\,R$ ($M_{(k', i), (k, j)} = 0$ whenever $k' < k$), its transpose
$M^T$ is block upper-triangular and therefore $((M^T)^{-1})_{(k', i), (k, j)} = 0$ for all
$k' > k$. -/
theorem discreteCausalTransposeInv_eq_zero_of_gt {N : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix (Fin N × ι) (Fin N × ι) R)
    (hLower : ∀ (k' k : Fin N) (i j : ι), k' < k → M (k', i) (k, j) = 0)
    (hUnit : IsUnit M.det) {k' k : Fin N} (hk : k' > k) (i j : ι) :
    (Mᵀ)⁻¹ (k', i) (k, j) = 0 := by
  let : Invertible Mᵀ.det := (Matrix.isUnit_det_transpose M hUnit).invertible
  let : Invertible Mᵀ := Matrix.invertibleOfDetInvertible Mᵀ
  have hBlock : M.BlockTriangular (OrderDual.toDual ∘ Prod.fst) := fun p q hpq ↦
    hLower p.1 q.1 p.2 q.2 hpq
  have hT : Mᵀ.BlockTriangular Prod.fst := hBlock.transpose
  exact (Matrix.blockTriangular_inv_of_blockTriangular hT) (i := (k', i)) (j := (k, j)) hk

/-- Specialization of `discreteCausalTransposeInv_eq_zero_of_gt` to the Stratonovich
Grassmann discretization matrix `stratonovichGrassmannMatrix dt J` when each equal-time diagonal
block $I - \frac{\Delta t}{2} J_k$ is nonsingular. -/
theorem stratonovichGrassmannMatrix_transposeInv_eq_zero_of_gt {N : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (dt : ℝ) (J : Fin N → Matrix ι ι ℝ)
    (hreg : ∀ k : Fin N, ((1 : Matrix ι ι ℝ) - (dt / 2) • J k).det ≠ 0)
    {k' k : Fin N} (hk : k' > k) (i j : ι) :
    ((stratonovichGrassmannMatrix dt J)ᵀ)⁻¹ (k', i) (k, j) = 0 := by
  have hdet : (stratonovichGrassmannMatrix dt J).det ≠ 0 := by
    rw [det_stratonovichGrassmannMatrix]; exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ hreg m
  exact discreteCausalTransposeInv_eq_zero_of_gt (stratonovichGrassmannMatrix dt J)
    (fun k₁ k₂ i₁ j₁ hk₁₂ ↦
      (stratonovichGrassmannMatrix_blockTriangular dt J) (i := (k₁, i₁)) (j := (k₂, j₁)) hk₁₂)
    (Ne.isUnit hdet) hk i j

/-- **Causal modified FDR for the driving sector** (Eq. 17, L912): combining `ps1_ward_identity`
with block lower-triangular adjoint Grassmann causality (`adjoint_causal_grassmann_eq_zero`) for
`timeIdx p₂ < timeIdx p₁` gives
$\langle h_{p_1} u_{p_2} \rangle = T \langle h_{p_1} \hat{h}_{p_2} \rangle$. -/
theorem modified_fdr_driving_of_causal {K : ℕ} {T : ℝ} (hT : T ≠ 0)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} (timeIdx : Fin K → ℕ)
    (hDetEq : ∀ h, (corrSusyMat K (fun v p ↦ u v p + gradH v p) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat K 1 u gradH h).det)
    (hTri : ∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat K 1 u gradH h r q = 0)
    (hDet : ∀ h, (corrAdjSusyMat K 1 u gradH h).det ≠ 0)
    {p₁ p₂ : Fin K} (hlt : timeIdx p₂ < timeIdx p₁)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b,
      DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h q : ℂ)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hk₂ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K q h k)) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hk₃ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₁ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h q : ℂ)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₂ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K q h k)) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₃ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hHIBP : ∀ q r, IsHIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K 1 T u).cH r *
      ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hKIBP : ∀ q r, IsKIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K 1 T u).cK r h *
      ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K 1 T u gradH h k))) :
    pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h p₂ : ℂ)) =
      (T : ℂ) • pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) := by
  rw [ps1_ward_identity hT p₁ p₂ hDetEq hu hgradH hu₂ hgradH₂ hSchwarz_u hSchwarz_gradH
      hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP,
    adjoint_causal_grassmann_eq_zero 1 T u gradH timeIdx hTri hDet hlt, smul_zero, sub_zero]

/-- **Causal modified FDR for the quasi-potential sector** (Eq. 18, L922): combining
`ps2_ward_identity` with block lower-triangular adjoint Grassmann causality
(`adjoint_causal_grassmann_eq_zero`) for `timeIdx p₂ < timeIdx p₁` gives
$\langle h_{p_1} (\nabla \mathcal{H})_{p_2} \rangle = T \langle h_{p_1} \hat{h}_{p_2} \rangle$.
-/
theorem modified_fdr_potential_of_causal {K : ℕ} {T : ℝ} (hT : T ≠ 0)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} (timeIdx : Fin K → ℕ)
    (hDetEq : ∀ h, (corrSusyMat K (fun v p ↦ u v p + gradH v p) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat K 1 u gradH h).det)
    (hTri : ∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat K 1 u gradH h r q = 0)
    (hDet : ∀ h, (corrAdjSusyMat K 1 u gradH h).det ≠ 0)
    {p₁ p₂ : Fin K} (hlt : timeIdx p₂ < timeIdx p₁)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b,
      DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hk₃ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₃ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hKIBP : ∀ r, IsKIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K 1 T u gradH h k))) :
    pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) =
      (T : ℂ) • pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) := by
  rw [ps2_ward_identity hT p₁ p₂ hDetEq hu hgradH hu₂ hgradH₂ hSchwarz_u hSchwarz_gradH
      hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP,
    adjoint_causal_grassmann_eq_zero 1 T u gradH timeIdx hTri hDet hlt, smul_zero, add_zero]

end CausalMatrixAndModifiedFDRs

/-! ### 4. Time-reversal transformations TR₁,₂ and adjoint action dualities -/

section TimeReversal

/-- Time-reversal coordinate map $t_{\mathrm{R}} = t_{\mathrm{f}} - t$ on $[0, t_{\mathrm{f}}]$. -/
def timeRev (tf t : ℝ) : ℝ := tf - t
/-- Function-level unfolding of `timeRev`. -/
theorem timeRev_def (tf : ℝ) : timeRev tf = fun t ↦ tf - t := (rfl)
/-- Pointwise evaluation of `timeRev`. -/
@[simp, grind =] theorem timeRev_apply (tf t : ℝ) : timeRev tf t = tf - t := (rfl)
/-- Involution property of `timeRev`: $t_{\mathrm{f}} - (t_{\mathrm{f}} - t) = t$. -/
theorem timeRev_involutive (tf t : ℝ) : timeRev tf (timeRev tf t) = t := by simp [timeRev_apply]

/-- Time-reversed field $X^{\mathrm{R}}(t) = X(t_{\mathrm{f}} - t)$ (L1133, L1194). -/
def revField {ι α : Type*} (tf : ℝ) (h : ℝ → ι → α) (t : ℝ) : ι → α := h (timeRev tf t)
/-- Function-level unfolding of `revField`. -/
theorem revField_def {ι α : Type*} (tf : ℝ) (h : ℝ → ι → α) :
    revField tf h = fun t ↦ h (timeRev tf t) := (rfl)
/-- Pointwise evaluation of `revField`. -/
@[simp, grind =] theorem revField_apply {ι α : Type*} (tf : ℝ) (h : ℝ → ι → α) (t : ℝ) :
    revField tf h t = h (timeRev tf t) := (rfl)
/-- Involution property `revField tf (revField tf h) = h`. -/
@[simp, grind =] theorem revField_involutive {ι α : Type*} (tf : ℝ) (h : ℝ → ι → α) :
    revField tf (revField tf h) = h := by ext t i; simp [revField_apply]

/-- Time derivative of a reversed field: if $h^{\mathrm{S}}$ has derivative $\dot{h}^{\mathrm{S}}$
at $t_{\mathrm{R}} = t_{\mathrm{f}} - t$, then $\frac{d}{dt} h^{\mathrm{S}}(t_{\mathrm{f}} - t) =
-\dot{h}^{\mathrm{S}}(t_{\mathrm{R}})$. -/
theorem hasDerivAt_revField {ι : Type*} (tf : ℝ) (hS hSDot : ℝ → ι → ℝ) (t : ℝ) (i : ι)
    (hhS : HasDerivAt (fun s ↦ hS s i) (hSDot (timeRev tf t) i) (timeRev tf t)) :
    HasDerivAt (fun s ↦ revField tf hS s i) (-hSDot (timeRev tf t) i) t := by
  have hrev : HasDerivAt (fun s : ℝ ↦ tf - s) (-1 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_sub tf
  convert HasDerivAt.comp t hhS hrev using 1
  · ext s; simp [revField_apply, timeRev_apply]
  · ring

/-- Adjoint Langevin drift $\tilde{f}_i[h] = -\partial_i\mathcal{H}[h] - g_i[h]$ (L1154). -/
noncomputable def adjointLangevinDrift {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h : ι → ℝ) (i : ι) : ℝ := -coordPartial i H h - g h i
/-- Function-level unfolding of `adjointLangevinDrift`. -/
theorem adjointLangevinDrift_def {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) :
    adjointLangevinDrift H g = fun h i ↦ -coordPartial i H h - g h i := (rfl)
/-- Pointwise evaluation of `adjointLangevinDrift`. -/
@[simp, grind =] theorem adjointLangevinDrift_apply {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h : ι → ℝ) (i : ι) :
    adjointLangevinDrift H g h i = -coordPartial i H h - g h i := (rfl)
/-- The adjoint drift equals the forward Langevin drift with negated driving force $-g$. -/
theorem adjointLangevinDrift_eq_langevinDrift_neg {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) : adjointLangevinDrift H g = langevinDrift H (-g) := by
  ext h i; simp [adjointLangevinDrift_apply, langevinDrift_apply, sub_eq_add_neg]

/-- The forward noise of the adjoint process (`forwardNoise H (-g)`) coincides with
`adjointNoise H g`. -/
theorem forwardNoise_neg_driving_eq_adjointNoise {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) : forwardNoise H (-g) = adjointNoise H g := by
  ext h hDot t i
  simp [forwardNoise_apply, adjointNoise_apply, langevinDrift_apply, sub_eq_add_neg]; ring

/-- First time-reversal response-field transformation $\mathrm{TR}_1$ (Eq. 23, L1138):
$\hat{h}_i(t) = \hat{h}_i^{\mathrm{S}}(t_{\mathrm{R}}) -
\frac{1}{T}(\dot{h}_i^{\mathrm{S}}(t_{\mathrm{R}}) + g_i[h^{\mathrm{S}}(t_{\mathrm{R}})])$. -/
noncomputable def tr1ResponseField {ι : Type*} (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ)
    (hS hSDot hSHat : ℝ → ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  hSHat (timeRev tf t) i - (1 / T) * (hSDot (timeRev tf t) i + g (hS (timeRev tf t)) i)
/-- Function-level unfolding of `tr1ResponseField`. -/
theorem tr1ResponseField_def {ι : Type*} (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ) :
    tr1ResponseField g T tf = fun hS hSDot hSHat t i ↦
      hSHat (timeRev tf t) i - (1 / T) * (hSDot (timeRev tf t) i + g (hS (timeRev tf t)) i) := (rfl)
/-- Pointwise evaluation of `tr1ResponseField`. -/
@[simp, grind =] theorem tr1ResponseField_apply {ι : Type*} (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ)
    (hS hSDot hSHat : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    tr1ResponseField g T tf hS hSDot hSHat t i =
      hSHat (timeRev tf t) i - (1 / T) * (hSDot (timeRev tf t) i + g (hS (timeRev tf t)) i) := (rfl)
/-- Rewriting $\mathrm{TR}_1$ in terms of the forward velocity $\dot{h}_i(t) =
-\dot{h}_i^{\mathrm{S}}(t_{\mathrm{R}})$: $\hat{h}_i(t) = \hat{h}_i^{\mathrm{S}}(t_{\mathrm{R}}) +
\frac{1}{T}(\dot{h}_i(t) - g_i[h(t)])$. -/
theorem tr1ResponseField_eq_add_sub {ι : Type*} (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ)
    (hS hSDot hSHat hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι)
    (hhDot : hDot t i = -hSDot (timeRev tf t) i) :
    tr1ResponseField g T tf hS hSDot hSHat t i =
      hSHat (timeRev tf t) i + (1 / T) * (hDot t i - g (revField tf hS t) i) := by
  rw [tr1ResponseField_apply, revField_apply, hhDot]; ring

/-- Second time-reversal response-field transformation $\mathrm{TR}_2$ (Eq. 24, L1148):
$\hat{h}_i(t) = -\hat{h}_i^{\mathrm{S}}(t_{\mathrm{R}}) +
\frac{1}{T}\partial_i \mathcal{H}[h^{\mathrm{S}}(t_{\mathrm{R}})]$. -/
noncomputable def tr2ResponseField {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ) (T tf : ℝ)
    (hS hSHat : ℝ → ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  -hSHat (timeRev tf t) i + (1 / T) * coordPartial i H (hS (timeRev tf t))
/-- Function-level unfolding of `tr2ResponseField`. -/
theorem tr2ResponseField_def {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ) (T tf : ℝ) :
    tr2ResponseField H T tf = fun hS hSHat t i ↦
      -hSHat (timeRev tf t) i + (1 / T) * coordPartial i H (hS (timeRev tf t)) := (rfl)
/-- Pointwise evaluation of `tr2ResponseField`. -/
@[simp, grind =] theorem tr2ResponseField_apply {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (T tf : ℝ) (hS hSHat : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    tr2ResponseField H T tf hS hSHat t i =
      -hSHat (timeRev tf t) i + (1 / T) * coordPartial i H (hS (timeRev tf t)) := (rfl)
/-- Rewriting $\mathrm{TR}_2$ in terms of the reversed field $h = h^{\mathrm{S}} \circ
t_{\mathrm{R}}$. -/
theorem tr2ResponseField_eq_neg_add {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ) (T tf : ℝ)
    (hS hSHat : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    tr2ResponseField H T tf hS hSHat t i =
      -hSHat (timeRev tf t) i + (1 / T) * coordPartial i H (revField tf hS t) := by
  rw [tr2ResponseField_apply, revField_apply]

private lemma tr_bosonic_quadratic_identity {T : ℝ} (hT : T ≠ 0) (sDot g dH sHat hHat : ℝ)
    (hmode : hHat = sHat - (1 / T) * (sDot + g) ∨ hHat = -sHat + (1 / T) * dH) :
    hHat * (-sDot + dH - g) - T * hHat ^ 2 =
      sHat * (sDot + dH + g) - T * sHat ^ 2 - (1 / T) * (sDot + g) * dH := by
  rcases hmode with rfl | rfl <;> · field_simp [hT]; ring

private lemma coordPartial_langevinDrift_self {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i : ι)
    (hH : DifferentiableAt ℝ (fun u : ℝ ↦ coordPartial i H (Function.update x i u)) (x i))
    (hg : DifferentiableAt ℝ (fun u : ℝ ↦ g (Function.update x i u) i) (x i)) :
    coordPartial i (fun y ↦ langevinDrift H g y i) x =
      -coordPartial i (coordPartial i H) x + coordPartial i (fun y ↦ g y i) x := by
  have heq : (fun y ↦ langevinDrift H g y i) = fun y ↦ -coordPartial i H y + g y i :=
    funext fun y ↦ langevinDrift_apply H g y i
  rw [heq, coordPartial_add_at i hH.neg hg, coordPartial_neg_at]

private lemma tr_msrLagrangian_identity_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T tf : ℝ} (hT : T ≠ 0)
    (hS hSDot hSHat hDot hHat : ℝ → ι → ℝ) (t : ℝ)
    (hhDot : ∀ i : ι, hDot t i = -hSDot (timeRev tf t) i)
    (hstat : StationaryDivergenceCondition H g T (hS (timeRev tf t)))
    (hH1 : ∀ i : ι, DifferentiableAt ℝ
      (fun u : ℝ ↦ coordPartial i H (Function.update (hS (timeRev tf t)) i u))
      (hS (timeRev tf t) i))
    (hg1 : ∀ i : ι, DifferentiableAt ℝ
      (fun u : ℝ ↦ g (Function.update (hS (timeRev tf t)) i u) i) (hS (timeRev tf t) i))
    (hmode : ∀ i : ι,
      hHat t i = hSHat (timeRev tf t) i -
        (1 / T) * (hSDot (timeRev tf t) i + g (hS (timeRev tf t)) i) ∨
      hHat t i = -hSHat (timeRev tf t) i + (1 / T) * coordPartial i H (hS (timeRev tf t))) :
    msrLagrangian H g T (revField tf hS) hDot hHat t =
      msrLagrangian H (-g) T hS hSDot hSHat (timeRev tf t) -
        (1 / T) * ∑ i : ι, coordPartial i H (hS (timeRev tf t)) * hSDot (timeRev tf t) i := by
  let tR := timeRev tf t
  have hstat' := (stationaryDivergenceCondition_iff H g T (hS tR)).mp hstat
  have hquad (i : ι) : hHat t i * forwardNoise H g (revField tf hS) hDot t i - T * hHat t i ^ 2 =
      hSHat tR i * forwardNoise H (-g) hS hSDot tR i - T * hSHat tR i ^ 2 -
        (1 / T) * g (hS tR) i * coordPartial i H (hS tR) -
        (1 / T) * (coordPartial i H (hS tR) * hSDot tR i) := by
    have hfwd : forwardNoise H g (revField tf hS) hDot t i =
        -hSDot tR i + coordPartial i H (hS tR) - g (hS tR) i := by
      simp only [forwardNoise_apply, langevinDrift_apply, revField_apply, hhDot i, tR]; ring
    have hadj : forwardNoise H (-g) hS hSDot tR i =
        hSDot tR i + coordPartial i H (hS tR) + g (hS tR) i := by
      simp only [forwardNoise_apply, langevinDrift_apply, Pi.neg_apply]; ring
    rw [hfwd, hadj, tr_bosonic_quadratic_identity hT _ _ _ _ _ (hmode i)]; ring
  have hjac (i : ι) :
      (1 / 2 : ℝ) * coordPartial i (fun y ↦ langevinDrift H g y i) (revField tf hS t) =
        (1 / 2 : ℝ) * coordPartial i (fun y ↦ langevinDrift H (-g) y i) (hS tR) +
          coordPartial i (fun y ↦ g y i) (hS tR) := by
    rw [revField_apply, coordPartial_langevinDrift_self H g (hS tR) i (hH1 i) (hg1 i),
      coordPartial_langevinDrift_self H (-g) (hS tR) i (hH1 i) ((hg1 i).neg),
      show coordPartial i (fun y ↦ (-g) y i) (hS tR) = -coordPartial i (fun y ↦ g y i) (hS tR) from
        coordPartial_neg_at i _ _]; ring
  simp only [msrLagrangian_apply]
  have hsplit : (∑ i : ι, (hHat t i * forwardNoise H g (revField tf hS) hDot t i -
      T * hHat t i ^ 2 + (1 / 2 : ℝ) * coordPartial i (fun y ↦ langevinDrift H g y i)
        (revField tf hS t))) =
      (∑ i : ι, (hSHat tR i * forwardNoise H (-g) hS hSDot tR i - T * hSHat tR i ^ 2 +
        (1 / 2 : ℝ) * coordPartial i (fun y ↦ langevinDrift H (-g) y i) (hS tR))) +
      (∑ i : ι, coordPartial i (fun y ↦ g y i) (hS tR) -
        (1 / T) * ∑ i : ι, g (hS tR) i * coordPartial i H (hS tR)) -
      (1 / T) * ∑ i : ι, coordPartial i H (hS tR) * hSDot tR i := by
    simp_rw [hquad, hjac]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]; abel
  rw [hsplit, hstat', sub_self, add_zero]

/-- **Pointwise MSRJD Lagrangian time-reversal identity under $\mathrm{TR}_1$** (L1160–1171):
under `StationaryDivergenceCondition H g T (hS tR)` and
$\dot{h}(t) = -\dot{h}^{\mathrm{S}}(t_{\mathrm{R}})$,
$L_{\mathrm{MSR}}[h, \hat{h}](t) = \tilde{L}_{\mathrm{MSR}}[h^{\mathrm{S}}, \hat{h}^{\mathrm{S}}]
(t_{\mathrm{R}}) - \frac{1}{T} \sum_i \partial_i \mathcal{H}[h^{\mathrm{S}}(t_{\mathrm{R}})]
\,\dot{h}_i^{\mathrm{S}}(t_{\mathrm{R}})$. -/
theorem tr1_msrLagrangian_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T tf : ℝ} (hT : T ≠ 0)
    (hS hSDot hSHat hDot : ℝ → ι → ℝ) (t : ℝ)
    (hhDot : ∀ i : ι, hDot t i = -hSDot (timeRev tf t) i)
    (hstat : StationaryDivergenceCondition H g T (hS (timeRev tf t)))
    (hH1 : ∀ i : ι, DifferentiableAt ℝ
      (fun u : ℝ ↦ coordPartial i H (Function.update (hS (timeRev tf t)) i u))
      (hS (timeRev tf t) i))
    (hg1 : ∀ i : ι, DifferentiableAt ℝ
      (fun u : ℝ ↦ g (Function.update (hS (timeRev tf t)) i u) i) (hS (timeRev tf t) i)) :
    msrLagrangian H g T (revField tf hS) hDot (tr1ResponseField g T tf hS hSDot hSHat) t =
      msrLagrangian H (-g) T hS hSDot hSHat (timeRev tf t) -
        (1 / T) * ∑ i : ι, coordPartial i H (hS (timeRev tf t)) * hSDot (timeRev tf t) i :=
  tr_msrLagrangian_identity_core hT hS hSDot hSHat hDot (tr1ResponseField g T tf hS hSDot hSHat) t
    hhDot hstat hH1 hg1 fun i ↦ Or.inl (tr1ResponseField_apply g T tf hS hSDot hSHat t i)

/-- **Pointwise MSRJD Lagrangian time-reversal identity under $\mathrm{TR}_2$** (L1160–1171):
under `StationaryDivergenceCondition H g T (hS tR)` and
$\dot{h}(t) = -\dot{h}^{\mathrm{S}}(t_{\mathrm{R}})$,
$L_{\mathrm{MSR}}[h, \hat{h}](t) = \tilde{L}_{\mathrm{MSR}}[h^{\mathrm{S}}, \hat{h}^{\mathrm{S}}]
(t_{\mathrm{R}}) - \frac{1}{T} \sum_i \partial_i \mathcal{H}[h^{\mathrm{S}}(t_{\mathrm{R}})]
\,\dot{h}_i^{\mathrm{S}}(t_{\mathrm{R}})$. -/
theorem tr2_msrLagrangian_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T tf : ℝ} (hT : T ≠ 0)
    (hS hSDot hSHat hDot : ℝ → ι → ℝ) (t : ℝ)
    (hhDot : ∀ i : ι, hDot t i = -hSDot (timeRev tf t) i)
    (hstat : StationaryDivergenceCondition H g T (hS (timeRev tf t)))
    (hH1 : ∀ i : ι, DifferentiableAt ℝ
      (fun u : ℝ ↦ coordPartial i H (Function.update (hS (timeRev tf t)) i u))
      (hS (timeRev tf t) i))
    (hg1 : ∀ i : ι, DifferentiableAt ℝ
      (fun u : ℝ ↦ g (Function.update (hS (timeRev tf t)) i u) i) (hS (timeRev tf t) i)) :
    msrLagrangian H g T (revField tf hS) hDot (tr2ResponseField H T tf hS hSHat) t =
      msrLagrangian H (-g) T hS hSDot hSHat (timeRev tf t) -
        (1 / T) * ∑ i : ι, coordPartial i H (hS (timeRev tf t)) * hSDot (timeRev tf t) i :=
  tr_msrLagrangian_identity_core hT hS hSDot hSHat hDot (tr2ResponseField H T tf hS hSHat) t
    hhDot hstat hH1 hg1 fun i ↦ Or.inr (tr2ResponseField_apply H T tf hS hSHat t i)

private lemma timeRev_mem_uIcc {tf t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) tf) :
    timeRev tf t ∈ Set.uIcc (0 : ℝ) tf := by
  rcases ht with ⟨_, _⟩; refine ⟨?_, ?_⟩ <;> simp only [timeRev_apply] <;> grind

private lemma tr_msrAction_eq_sub_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T tf : ℝ}
    (hS hSDot hSHat hDot hHat : ℝ → ι → ℝ)
    (hpt : ∀ t ∈ Set.uIcc (0 : ℝ) tf, msrLagrangian H g T (revField tf hS) hDot hHat t =
      msrLagrangian H (-g) T hS hSDot hSHat (timeRev tf t) -
        (1 / T) * ∑ i : ι, coordPartial i H (hS (timeRev tf t)) * hSDot (timeRev tf t) i)
    (hH_chain : ∀ u ∈ Set.uIcc (0 : ℝ) tf, HasDerivAt (fun s ↦ H (hS s))
      (∑ i : ι, coordPartial i H (hS u) * hSDot u i) u)
    (hint_adj : IntervalIntegrable (msrLagrangian H (-g) T hS hSDot hSHat) volume 0 tf)
    (hint_H : IntervalIntegrable (fun u ↦ ∑ i : ι, coordPartial i H (hS u) * hSDot u i)
      volume 0 tf) :
    msrAction H g T tf (revField tf hS) hDot hHat =
      msrAction H (-g) T tf hS hSDot hSHat - (1 / T) * (H (hS tf) - H (hS 0)) := by
  have hderiv_eq u (hu : u ∈ Set.uIcc (0 : ℝ) tf) :
      deriv (fun s ↦ H (hS s)) u = ∑ i : ι, coordPartial i H (hS u) * hSDot u i :=
    (hH_chain u hu).deriv
  have hftc : (∫ u in (0 : ℝ)..tf, ∑ i : ι, coordPartial i H (hS u) * hSDot u i) =
      H (hS tf) - H (hS 0) := by
    rw [intervalIntegral.integral_congr fun u hu ↦ (hderiv_eq u hu).symm]
    exact intervalIntegral.integral_deriv_eq_sub (fun u hu ↦ (hH_chain u hu).differentiableAt)
      (hint_H.congr fun u hu ↦ (hderiv_eq u (Set.uIoc_subset_uIcc hu)).symm)
  rw [msrAction_apply, msrAction_apply, intervalIntegral.integral_congr hpt]
  simp only [timeRev_apply]
  rw [intervalIntegral.integral_sub (by simpa using (hint_adj.comp_sub_left tf).symm)
      (by simpa using ((hint_H.const_mul (1 / T)).comp_sub_left tf).symm),
    intervalIntegral.integral_comp_sub_left (fun u ↦ msrLagrangian H (-g) T hS hSDot hSHat u) tf,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left
      (fun u ↦ ∑ i : ι, coordPartial i H (hS u) * hSDot u i) tf, sub_self, sub_zero, hftc]

/-- **MSRJD action time-reversal identity under $\mathrm{TR}_1$** (Eq. 25, L1160):
$S_{\mathrm{MSR}}[h, \hat{h}] = \tilde{S}_{\mathrm{MSR}}[h^{\mathrm{S}}, \hat{h}^{\mathrm{S}}] -
\frac{1}{T}[\mathcal{H}[h^{\mathrm{S}}]]_0^{t_{\mathrm{f}}}$. -/
theorem tr1_msrAction_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0) (tf : ℝ)
    (hS hSDot hSHat hDot : ℝ → ι → ℝ)
    (hhDot : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, hDot t i = -hSDot (timeRev tf t) i)
    (hstat : ∀ u ∈ Set.uIcc (0 : ℝ) tf, StationaryDivergenceCondition H g T (hS u))
    (hH1 : ∀ u ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, DifferentiableAt ℝ
      (fun x : ℝ ↦ coordPartial i H (Function.update (hS u) i x)) (hS u i))
    (hg1 : ∀ u ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, DifferentiableAt ℝ
      (fun x : ℝ ↦ g (Function.update (hS u) i x) i) (hS u i))
    (hH_chain : ∀ u ∈ Set.uIcc (0 : ℝ) tf, HasDerivAt (fun s ↦ H (hS s))
      (∑ i : ι, coordPartial i H (hS u) * hSDot u i) u)
    (hint_adj : IntervalIntegrable (msrLagrangian H (-g) T hS hSDot hSHat) volume 0 tf)
    (hint_H : IntervalIntegrable (fun u ↦ ∑ i : ι, coordPartial i H (hS u) * hSDot u i)
      volume 0 tf) :
    msrAction H g T tf (revField tf hS) hDot (tr1ResponseField g T tf hS hSDot hSHat) =
      msrAction H (-g) T tf hS hSDot hSHat - (1 / T) * (H (hS tf) - H (hS 0)) :=
  tr_msrAction_eq_sub_core hS hSDot hSHat hDot (tr1ResponseField g T tf hS hSDot hSHat)
    (fun t ht ↦ tr1_msrLagrangian_identity hT hS hSDot hSHat hDot t (hhDot t ht)
      (hstat _ (timeRev_mem_uIcc ht)) (hH1 _ (timeRev_mem_uIcc ht))
      (hg1 _ (timeRev_mem_uIcc ht))) hH_chain hint_adj hint_H

/-- **MSRJD action time-reversal identity under $\mathrm{TR}_2$** (Eq. 25, L1160):
$S_{\mathrm{MSR}}[h, \hat{h}] = \tilde{S}_{\mathrm{MSR}}[h^{\mathrm{S}}, \hat{h}^{\mathrm{S}}] -
\frac{1}{T}[\mathcal{H}[h^{\mathrm{S}}]]_0^{t_{\mathrm{f}}}$. -/
theorem tr2_msrAction_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0) (tf : ℝ)
    (hS hSDot hSHat hDot : ℝ → ι → ℝ)
    (hhDot : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, hDot t i = -hSDot (timeRev tf t) i)
    (hstat : ∀ u ∈ Set.uIcc (0 : ℝ) tf, StationaryDivergenceCondition H g T (hS u))
    (hH1 : ∀ u ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, DifferentiableAt ℝ
      (fun x : ℝ ↦ coordPartial i H (Function.update (hS u) i x)) (hS u i))
    (hg1 : ∀ u ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, DifferentiableAt ℝ
      (fun x : ℝ ↦ g (Function.update (hS u) i x) i) (hS u i))
    (hH_chain : ∀ u ∈ Set.uIcc (0 : ℝ) tf, HasDerivAt (fun s ↦ H (hS s))
      (∑ i : ι, coordPartial i H (hS u) * hSDot u i) u)
    (hint_adj : IntervalIntegrable (msrLagrangian H (-g) T hS hSDot hSHat) volume 0 tf)
    (hint_H : IntervalIntegrable (fun u ↦ ∑ i : ι, coordPartial i H (hS u) * hSDot u i)
      volume 0 tf) :
    msrAction H g T tf (revField tf hS) hDot (tr2ResponseField H T tf hS hSHat) =
      msrAction H (-g) T tf hS hSDot hSHat - (1 / T) * (H (hS tf) - H (hS 0)) :=
  tr_msrAction_eq_sub_core hS hSDot hSHat hDot (tr2ResponseField H T tf hS hSHat)
    (fun t ht ↦ tr2_msrLagrangian_identity hT hS hSDot hSHat hDot t (hhDot t ht)
      (hstat _ (timeRev_mem_uIcc ht)) (hH1 _ (timeRev_mem_uIcc ht))
      (hg1 _ (timeRev_mem_uIcc ht))) hH_chain hint_adj hint_H

private lemma tr_factorized_bosonic_term_eq {T : ℝ} (hT : T ≠ 0) (sDot g dH sHat hHat : ℝ)
    (hmode : hHat = sHat - (1 / T) * (sDot + g) ∨ hHat = -sHat + (1 / T) * dH) :
    hHat * (-sDot + dH - g) - T * hHat ^ 2 - (1 / T) * (-sDot - g) * dH =
      sHat * (sDot + dH + g) - T * sHat ^ 2 := by
  rw [tr_bosonic_quadratic_identity hT sDot g dH sHat hHat hmode]; ring

private lemma tr_factorizedAdjointSusyLagrangian_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type*} [Ring A] [Algebra ℝ A] {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T tf : ℝ}
    (hT : T ≠ 0) (hS hSDot hSHat hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ)
    (hhDot : ∀ i : ι, hDot t i = -hSDot (timeRev tf t) i)
    (hH1 : ∀ i j : ι, DifferentiableAt ℝ
      (fun u : ℝ ↦ coordPartial i H (Function.update (hS (timeRev tf t)) j u))
      (hS (timeRev tf t) j))
    (hg1 : ∀ i j : ι, DifferentiableAt ℝ
      (fun u : ℝ ↦ g (Function.update (hS (timeRev tf t)) j u) i) (hS (timeRev tf t) j))
    (hmode : ∀ i : ι,
      hHat t i = hSHat (timeRev tf t) i -
        (1 / T) * (hSDot (timeRev tf t) i + g (hS (timeRev tf t)) i) ∨
      hHat t i = -hSHat (timeRev tf t) i + (1 / T) * coordPartial i H (hS (timeRev tf t))) :
    factorizedAdjointSusyLagrangian H g T (revField tf hS) hDot hHat ψ psiBar psiBarDot t =
      susyLagrangian H (-g) T hS hSDot hSHat
        (fun s i ↦ -revField tf psiBar s i) (revField tf psiBarDot)
        (revField tf ψ) (timeRev tf t) := by
  let tR := timeRev tf t; simp only [factorizedAdjointSusyLagrangian_apply, susyLagrangian_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbos :
      hHat t i * forwardNoise H g (revField tf hS) hDot t i - T * hHat t i ^ 2 -
        (1 / T) * (hDot t i - g (revField tf hS t) i) * coordPartial i H (revField tf hS t) =
      hSHat tR i * forwardNoise H (-g) hS hSDot tR i - T * hSHat tR i ^ 2 := by
    have hfwd : forwardNoise H g (revField tf hS) hDot t i =
        -hSDot tR i + coordPartial i H (hS tR) - g (hS tR) i := by
      simp only [forwardNoise_apply, langevinDrift_apply, revField_apply, hhDot i, tR]; ring
    have hadj : forwardNoise H (-g) hS hSDot tR i =
        hSDot tR i + coordPartial i H (hS tR) + g (hS tR) i := by
      simp only [forwardNoise_apply, langevinDrift_apply, Pi.neg_apply]; ring
    rw [hfwd, hadj, revField_apply, hhDot i, tr_factorized_bosonic_term_eq hT _ _ _ _ _ (hmode i)]
  have hferm : ψ t i * revAdjointFrechetOp H g (revField tf hS) psiBar psiBarDot t i =
      -(revField tf ψ tR i * forwardFrechetOp H (-g) hS
        (fun s j ↦ -revField tf psiBar s j) (revField tf psiBarDot) tR i) := by
    rw [revAdjointFrechetOp_apply, forwardFrechetOp_apply,
      show revField tf ψ tR i = ψ t i by simp [revField_apply, tR],
      show revField tf psiBarDot tR i = psiBarDot t i by simp [revField_apply, tR], ← mul_neg]
    congr 1; rw [neg_sub, sub_eq_neg_add]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpart : coordPartial j (fun y ↦ langevinDrift H (-g) y i) (hS tR) =
        -(coordPartial j (coordPartial i H) (hS tR) + coordPartial j (fun y ↦ g y i) (hS tR)) := by
      rw [show (fun y ↦ langevinDrift H (-g) y i) = fun y ↦ -coordPartial i H y + (-g) y i from
          funext fun y ↦ langevinDrift_apply H (-g) y i,
        coordPartial_add_at j (hH1 i j).neg (hg1 i j).neg, coordPartial_neg_at,
        show coordPartial j (fun y ↦ (-g) y i) (hS tR) =
          -coordPartial j (fun y ↦ g y i) (hS tR) from coordPartial_neg_at j _ _]; ring
    rw [hpart, show revField tf psiBar tR j = psiBar t j by simp [revField_apply, tR],
      neg_smul, smul_neg, neg_neg, revField_apply]
  dsimp only [tR] at hbos hferm; rw [hbos, hferm]; exact (sub_eq_add_neg _ _).symm

/-- **Pointwise Eq. (28) Lagrangian identity under $\mathrm{TR}_1$** (L1220) without requiring
$\partial_i g_j = \partial_j g_i$ or Schwarz symmetry. -/
theorem tr1_factorizedAdjointSusyLagrangian_eq_susyLagrangian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Type*} [Ring A] [Algebra ℝ A] {H : (ι → ℝ) → ℝ}
    {g : (ι → ℝ) → ι → ℝ} {T tf : ℝ} (hT : T ≠ 0) (hS hSDot hSHat hDot : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ)
    (hhDot : ∀ i : ι, hDot t i = -hSDot (timeRev tf t) i)
    (hH1 : ∀ i j : ι, DifferentiableAt ℝ
      (fun u : ℝ ↦ coordPartial i H (Function.update (hS (timeRev tf t)) j u))
      (hS (timeRev tf t) j))
    (hg1 : ∀ i j : ι, DifferentiableAt ℝ
      (fun u : ℝ ↦ g (Function.update (hS (timeRev tf t)) j u) i) (hS (timeRev tf t) j)) :
    factorizedAdjointSusyLagrangian H g T (revField tf hS) hDot
        (tr1ResponseField g T tf hS hSDot hSHat) ψ psiBar psiBarDot t =
      susyLagrangian H (-g) T hS hSDot hSHat
        (fun s i ↦ -revField tf psiBar s i) (revField tf psiBarDot)
        (revField tf ψ) (timeRev tf t) :=
  tr_factorizedAdjointSusyLagrangian_core hT hS hSDot hSHat hDot
    (tr1ResponseField g T tf hS hSDot hSHat) ψ psiBar psiBarDot t hhDot hH1 hg1
    fun i ↦ Or.inl (tr1ResponseField_apply g T tf hS hSDot hSHat t i)

/-- **Pointwise Eq. (28) Lagrangian identity under $\mathrm{TR}_2$** (L1220) without requiring
$\partial_i g_j = \partial_j g_i$ or Schwarz symmetry. -/
theorem tr2_factorizedAdjointSusyLagrangian_eq_susyLagrangian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Type*} [Ring A] [Algebra ℝ A] {H : (ι → ℝ) → ℝ}
    {g : (ι → ℝ) → ι → ℝ} {T tf : ℝ} (hT : T ≠ 0) (hS hSDot hSHat hDot : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ)
    (hhDot : ∀ i : ι, hDot t i = -hSDot (timeRev tf t) i)
    (hH1 : ∀ i j : ι, DifferentiableAt ℝ
      (fun u : ℝ ↦ coordPartial i H (Function.update (hS (timeRev tf t)) j u))
      (hS (timeRev tf t) j))
    (hg1 : ∀ i j : ι, DifferentiableAt ℝ
      (fun u : ℝ ↦ g (Function.update (hS (timeRev tf t)) j u) i) (hS (timeRev tf t) j)) :
    factorizedAdjointSusyLagrangian H g T (revField tf hS) hDot
        (tr2ResponseField H T tf hS hSHat) ψ psiBar psiBarDot t =
      susyLagrangian H (-g) T hS hSDot hSHat
        (fun s i ↦ -revField tf psiBar s i) (revField tf psiBarDot)
        (revField tf ψ) (timeRev tf t) :=
  tr_factorizedAdjointSusyLagrangian_core hT hS hSDot hSHat hDot
    (tr2ResponseField H T tf hS hSHat) ψ psiBar psiBarDot t hhDot hH1 hg1
    fun i ↦ Or.inr (tr2ResponseField_apply H T tf hS hSHat t i)

private lemma tr_factorizedAdjointSusy_eq_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {H : (ι → ℝ) → ℝ}
    {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (tf : ℝ)
    (hS hSDot hSHat hDot hHat : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A)
    (hpt : ∀ t ∈ Set.uIcc (0 : ℝ) tf,
      factorizedAdjointSusyLagrangian H g T (revField tf hS) hDot hHat ψ psiBar psiBarDot t =
        susyLagrangian H (-g) T hS hSDot hSHat
          (fun s i ↦ -revField tf psiBar s i) (revField tf psiBarDot)
          (revField tf ψ) (timeRev tf t)) :
    factorizedAdjointSusyAction H g T tf (revField tf hS) hDot hHat ψ psiBar psiBarDot =
      susyAction H (-g) T tf hS hSDot hSHat
        (fun s i ↦ -revField tf psiBar s i) (revField tf psiBarDot) (revField tf ψ) := by
  rw [factorizedAdjointSusyAction_apply, susyAction_apply, intervalIntegral.integral_congr hpt]
  simpa only [timeRev_apply] using (intervalIntegral.integral_comp_sub_left
    (fun u ↦ susyLagrangian H (-g) T hS hSDot hSHat
      (fun s i ↦ -revField tf psiBar s i) (revField tf psiBarDot) (revField tf ψ) u) tf).trans
    (by rw [sub_self, sub_zero])

/-- **Extended SUSY action duality under $\mathrm{TR}_1$** (Eq. 28, L1220) without requiring
$\partial_i g_j = \partial_j g_i$. -/
theorem tr1_factorizedAdjointSusy_eq_adjointSusy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {H : (ι → ℝ) → ℝ}
    {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0) (tf : ℝ)
    (hS hSDot hSHat hDot : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A)
    (hhDot : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, hDot t i = -hSDot (timeRev tf t) i)
    (hH1 : ∀ u ∈ Set.uIcc (0 : ℝ) tf, ∀ i j : ι, DifferentiableAt ℝ
      (fun x : ℝ ↦ coordPartial i H (Function.update (hS u) j x)) (hS u j))
    (hg1 : ∀ u ∈ Set.uIcc (0 : ℝ) tf, ∀ i j : ι, DifferentiableAt ℝ
      (fun x : ℝ ↦ g (Function.update (hS u) j x) i) (hS u j)) :
    factorizedAdjointSusyAction H g T tf (revField tf hS) hDot
        (tr1ResponseField g T tf hS hSDot hSHat) ψ psiBar psiBarDot =
      susyAction H (-g) T tf hS hSDot hSHat
        (fun s i ↦ -revField tf psiBar s i) (revField tf psiBarDot) (revField tf ψ) :=
  tr_factorizedAdjointSusy_eq_core tf hS hSDot hSHat hDot _ ψ psiBar psiBarDot fun t ht ↦
    tr1_factorizedAdjointSusyLagrangian_eq_susyLagrangian hT hS hSDot hSHat hDot ψ psiBar
      psiBarDot t (hhDot t ht) (hH1 _ (timeRev_mem_uIcc ht)) (hg1 _ (timeRev_mem_uIcc ht))

/-- **Extended SUSY action duality under $\mathrm{TR}_2$** (Eq. 28, L1220) without requiring
$\partial_i g_j = \partial_j g_i$. -/
theorem tr2_factorizedAdjointSusy_eq_adjointSusy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {H : (ι → ℝ) → ℝ}
    {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0) (tf : ℝ)
    (hS hSDot hSHat hDot : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A)
    (hhDot : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, hDot t i = -hSDot (timeRev tf t) i)
    (hH1 : ∀ u ∈ Set.uIcc (0 : ℝ) tf, ∀ i j : ι, DifferentiableAt ℝ
      (fun x : ℝ ↦ coordPartial i H (Function.update (hS u) j x)) (hS u j))
    (hg1 : ∀ u ∈ Set.uIcc (0 : ℝ) tf, ∀ i j : ι, DifferentiableAt ℝ
      (fun x : ℝ ↦ g (Function.update (hS u) j x) i) (hS u j)) :
    factorizedAdjointSusyAction H g T tf (revField tf hS) hDot
        (tr2ResponseField H T tf hS hSHat) ψ psiBar psiBarDot =
      susyAction H (-g) T tf hS hSDot hSHat
        (fun s i ↦ -revField tf psiBar s i) (revField tf psiBarDot) (revField tf ψ) :=
  tr_factorizedAdjointSusy_eq_core tf hS hSDot hSHat hDot _ ψ psiBar psiBarDot fun t ht ↦
    tr2_factorizedAdjointSusyLagrangian_eq_susyLagrangian hT hS hSDot hSHat hDot ψ psiBar
      psiBarDot t (hhDot t ht) (hH1 _ (timeRev_mem_uIcc ht)) (hg1 _ (timeRev_mem_uIcc ht))

/-- **Identification of the adjoint Grassmann correlator with the time-reversed adjoint response
function** (Eq. 28, L1231–1240): combining `tr_berezin_grassmann_correlator` with
`brst_ward_identity` for the time-reversed weight `corrSusyWeight K 1 T ηRev` yields
$\langle \bar{\Psi}_{p_1} \Psi_{p_2} \rangle^\dagger =
\langle h_{\mathrm{rev}\,p_1} \hat{h}_{\mathrm{rev}\,p_2} \rangle_{\tilde{S}}$. -/
theorem grassmann_correlator_eq_adjoint_response {K : ℕ} {T : ℝ} (hT : 0 < T)
    (u gradH ηRev : (Fin K → ℝ) → Fin K → ℝ) (rev : Equiv.Perm (Fin K))
    (hSumSq : ∀ h : Fin K → ℝ,
      (∑ p : Fin K, (u h p - gradH h p) ^ 2) = ∑ p : Fin K, (ηRev (h ∘ rev) p) ^ 2)
    (hMat : ∀ (h : Fin K → ℝ) (p' q' : Fin K),
      corrAdjSusyMat K 1 u gradH h (rev.symm q') (rev.symm p') = corrSusyMat K ηRev (h ∘ rev) p' q')
    (p₁ p₂ : Fin K) (hη : ∀ h p, DifferentiableAt ℝ (fun v ↦ ηRev v p) h)
    (hη₂ : ∀ h p q, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ ηRev y p) v (Pi.single q 1)) h)
    (hSchwarz : ∀ h p q r,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ ηRev y p) v (Pi.single q 1)) h (Pi.single r 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ ηRev y p) v (Pi.single r 1)) h (Pi.single q 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K (rev p₁) h k * hHatAlg K (rev p₂) h k) * corrSusyWeight K 1 T ηRev h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((grassmannGen K (rev p₁) * grassmannConjGen K (rev p₂)) * corrSusyWeight K 1 T ηRev h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K (rev p₁) h k * hHatAlg K (rev p₂) h k) * corrSusyWeight K 1 T ηRev h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((grassmannGen K (rev p₁) * grassmannConjGen K (rev p₂)) * corrSusyWeight K 1 T ηRev h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ grassmannGen K r *
      ((hAlg K (rev p₁) h k * grassmannConjGen K (rev p₂)) * corrSusyWeight K 1 T ηRev h k))) :
    pathExpectation K (corrAdjSusyWeight K 1 T u gradH)
        (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) =
      pathExpectation K (corrSusyWeight K 1 T ηRev)
        (fun h k ↦ hAlg K (rev p₁) h k * hHatAlg K (rev p₂) h k) := by
  rw [tr_berezin_grassmann_correlator hT u gradH ηRev rev hSumSq hMat p₁ p₂,
    brst_ward_identity T (rev p₁) (rev p₂) hη hη₂ hSchwarz hk₁ hk₂ hh₁ hh₂ hHIBP]

/-- **Adjoint response FDR for the driving sector under time reversal** (Eq. 26, L1176):
combining `ps1_ward_identity` with `grassmann_correlator_eq_adjoint_response` yields
$\langle h_{p_1} u_{p_2} \rangle = T \langle h_{p_1} \hat{h}_{p_2} \rangle -
T \langle h_{\mathrm{rev}\,p_1} \hat{h}_{\mathrm{rev}\,p_2} \rangle_{\tilde{S}}$. -/
theorem adjoint_response_fdr_driving {K : ℕ} {T : ℝ} (hT : 0 < T)
    (u gradH ηRev : (Fin K → ℝ) → Fin K → ℝ) (rev : Equiv.Perm (Fin K)) (p₁ p₂ : Fin K)
    (hDetEq : ∀ h, (corrSusyMat K (fun v p ↦ u v p + gradH v p) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat K 1 u gradH h).det)
    (hSumSq : ∀ h : Fin K → ℝ,
      (∑ p : Fin K, (u h p - gradH h p) ^ 2) = ∑ p : Fin K, (ηRev (h ∘ rev) p) ^ 2)
    (hMat : ∀ (h : Fin K → ℝ) (p' q' : Fin K),
      corrAdjSusyMat K 1 u gradH h (rev.symm q') (rev.symm p') = corrSusyMat K ηRev (h ∘ rev) p' q')
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b,
      DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h q : ℂ)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hk₂ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K q h k)) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hk₃ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₁ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h q : ℂ)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₂ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K q h k)) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₃ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hHIBP : ∀ q r, IsHIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K 1 T u).cH r *
      ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hKIBP : ∀ q r, IsKIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K 1 T u).cK r h *
      ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hηR : ∀ h p, DifferentiableAt ℝ (fun v ↦ ηRev v p) h)
    (hηR₂ : ∀ h p q, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ ηRev y p) v (Pi.single q 1)) h)
    (hSchwarzR : ∀ h p q r,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ ηRev y p) v (Pi.single q 1)) h (Pi.single r 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ ηRev y p) v (Pi.single r 1)) h (Pi.single q 1))
    (hkR₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K (rev p₁) h k * hHatAlg K (rev p₂) h k) * corrSusyWeight K 1 T ηRev h k)))
    (hkR₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((grassmannGen K (rev p₁) * grassmannConjGen K (rev p₂)) * corrSusyWeight K 1 T ηRev h k)))
    (hhR₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K (rev p₁) h k * hHatAlg K (rev p₂) h k) * corrSusyWeight K 1 T ηRev h k)))
    (hhR₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((grassmannGen K (rev p₁) * grassmannConjGen K (rev p₂)) * corrSusyWeight K 1 T ηRev h k)))
    (hHIBPR : ∀ r, IsHIBPAdmissible K (fun h k ↦ grassmannGen K r *
      ((hAlg K (rev p₁) h k * grassmannConjGen K (rev p₂)) * corrSusyWeight K 1 T ηRev h k))) :
    pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h p₂ : ℂ)) =
      (T : ℂ) • pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) -
      (T : ℂ) • pathExpectation K (corrSusyWeight K 1 T ηRev)
        (fun h k ↦ hAlg K (rev p₁) h k * hHatAlg K (rev p₂) h k) := by
  rw [ps1_ward_identity hT.ne' p₁ p₂ hDetEq hu hgradH hu₂ hgradH₂ hSchwarz_u hSchwarz_gradH
      hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP,
    grassmann_correlator_eq_adjoint_response hT u gradH ηRev rev hSumSq hMat p₁ p₂ hηR hηR₂
      hSchwarzR hkR₁ hkR₂ hhR₁ hhR₂ hHIBPR]

/-- **Adjoint response FDR for the quasi-potential sector under time reversal** (Eq. 27, L1185):
combining `ps2_ward_identity` with `grassmann_correlator_eq_adjoint_response` yields
$\langle h_{p_1} (\nabla\mathcal{H})_{p_2} \rangle = T \langle h_{p_1} \hat{h}_{p_2} \rangle +
T \langle h_{\mathrm{rev}\,p_1} \hat{h}_{\mathrm{rev}\,p_2} \rangle_{\tilde{S}}$. -/
theorem adjoint_response_fdr_potential {K : ℕ} {T : ℝ} (hT : 0 < T)
    (u gradH ηRev : (Fin K → ℝ) → Fin K → ℝ) (rev : Equiv.Perm (Fin K)) (p₁ p₂ : Fin K)
    (hDetEq : ∀ h, (corrSusyMat K (fun v p ↦ u v p + gradH v p) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat K 1 u gradH h).det)
    (hSumSq : ∀ h : Fin K → ℝ,
      (∑ p : Fin K, (u h p - gradH h p) ^ 2) = ∑ p : Fin K, (ηRev (h ∘ rev) p) ^ 2)
    (hMat : ∀ (h : Fin K → ℝ) (p' q' : Fin K),
      corrAdjSusyMat K 1 u gradH h (rev.symm q') (rev.symm p') = corrSusyMat K ηRev (h ∘ rev) p' q')
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b,
      DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hk₃ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hh₃ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K 1 T u gradH h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hKIBP : ∀ r, IsKIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K 1 T u gradH h k)))
    (hηR : ∀ h p, DifferentiableAt ℝ (fun v ↦ ηRev v p) h)
    (hηR₂ : ∀ h p q, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ ηRev y p) v (Pi.single q 1)) h)
    (hSchwarzR : ∀ h p q r,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ ηRev y p) v (Pi.single q 1)) h (Pi.single r 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ ηRev y p) v (Pi.single r 1)) h (Pi.single q 1))
    (hkR₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K (rev p₁) h k * hHatAlg K (rev p₂) h k) * corrSusyWeight K 1 T ηRev h k)))
    (hkR₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((grassmannGen K (rev p₁) * grassmannConjGen K (rev p₂)) * corrSusyWeight K 1 T ηRev h k)))
    (hhR₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K (rev p₁) h k * hHatAlg K (rev p₂) h k) * corrSusyWeight K 1 T ηRev h k)))
    (hhR₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((grassmannGen K (rev p₁) * grassmannConjGen K (rev p₂)) * corrSusyWeight K 1 T ηRev h k)))
    (hHIBPR : ∀ r, IsHIBPAdmissible K (fun h k ↦ grassmannGen K r *
      ((hAlg K (rev p₁) h k * grassmannConjGen K (rev p₂)) * corrSusyWeight K 1 T ηRev h k))) :
    pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) =
      (T : ℂ) • pathExpectation K (corrSusyWeight K 1 T (fun v p ↦ u v p + gradH v p))
        (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) +
      (T : ℂ) • pathExpectation K (corrSusyWeight K 1 T ηRev)
        (fun h k ↦ hAlg K (rev p₁) h k * hHatAlg K (rev p₂) h k) := by
  rw [ps2_ward_identity hT.ne' p₁ p₂ hDetEq hu hgradH hu₂ hgradH₂ hSchwarz_u hSchwarz_gradH
      hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP,
    grassmann_correlator_eq_adjoint_response hT u gradH ηRev rev hSumSq hMat p₁ p₂ hηR hηR₂
      hSchwarzR hkR₁ hkR₂ hhR₁ hhR₂ hHIBPR]

end TimeReversal

/-! ### 5. Unconditional `K = 2` Berezin–Lebesgue Gaussian non-vacuity witnesses -/

section BerezinLebesgueWitnesses

/-- Unconditional $K = 2$ stationary rotational Ornstein–Uhlenbeck Berezin–Lebesgue witness
jointly satisfying `StationaryDivergenceCondition`, `brst_ward_identity`,
`schwinger_dyson_noise_response_identity`, `adjoint_response_fdr_driving`, and
`adjoint_response_fdr_potential` with $Z = 4\pi^2 \neq 0$ and nonzero expectations. -/
theorem ward_timeReversal_ou_witness :
    let u : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ ![-h 1, h 0]
    let gradH : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ h
    let H : (Fin 2 → ℝ) → ℝ := fun h ↦ (1 / 2 : ℝ) * ((h 0) ^ 2 + (h 1) ^ 2)
    let η : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h p ↦ u h p + gradH h p
    let ηRev : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h p ↦ -u h p + gradH h p
    let W := corrSusyWeight 2 1 1 η
    (∀ h, StationaryDivergenceCondition H u 1 h) ∧
    (pathExpectation 2 W 1 = (4 * Real.pi ^ 2 : ℂ) ∧ pathExpectation 2 W 1 ≠ 0) ∧
    (pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (u h 0 : ℂ)) =
      -(4 * Real.pi ^ 2 : ℂ) ∧ pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (u h 0 : ℂ)) ≠ 0) ∧
    (pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (gradH h 0 : ℂ)) =
      (4 * Real.pi ^ 2 : ℂ) ∧ pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (gradH h 0 : ℂ)) ≠ 0) ∧
    (pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k * hHatAlg 2 0 h k) =
      -pathExpectation 2 W (fun _ _ ↦ grassmannGen 2 0 * grassmannConjGen 2 0)) ∧
    (pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (u h 0 : ℂ)) =
      (1 : ℂ) • pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k * hHatAlg 2 0 h k) -
      (1 : ℂ) • pathExpectation 2 (corrSusyWeight 2 1 1 ηRev)
        (fun h k ↦ hAlg 2 1 h k * hHatAlg 2 0 h k)) ∧
    (pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (gradH h 0 : ℂ)) =
      (1 : ℂ) • pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k * hHatAlg 2 0 h k) +
      (1 : ℂ) • pathExpectation 2 (corrSusyWeight 2 1 1 ηRev)
        (fun h k ↦ hAlg 2 0 h k * hHatAlg 2 0 h k)) ∧
    (pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k *
        (algebraMap ℂ (ComplexGrassmannAlgebra 2) (η h 0 : ℂ) -
          (2 * (1 : ℝ)) • hHatAlg 2 0 h k)) = 0) := by
  intro u gradH H η ηRev W
  obtain ⟨hZ_val, h_eval_sq, _⟩ := fin2_ou_eval_helpers
  obtain ⟨hDetEq, hSumSq, hMat, ⟨hu_diff, hg_diff, hu_diff2, hg_diff2, hSchwarz_u,
    hSchwarz_gradH⟩, hη_diff, hη_diff2, hSchwarz_η, hηR_diff, hηR_diff2, hSchwarz_ηR⟩ :=
    fin2_ou_admissibility
  obtain ⟨hbrst_η, hps1, hps2, hR⟩ := fin2_ou_integrability
  have hStat : ∀ h, StationaryDivergenceCondition H u 1 h := fin2_ou_stat
  have hu0_val : _ = -(4 * Real.pi ^ 2 : ℂ) :=
    (h_eval_sq 1 1 (-2) (fun h ↦ u h 0) fun h ↦ by simp [u]; ring).trans (by ring)
  have hg0_val : _ = (4 * Real.pi ^ 2 : ℂ) :=
    (h_eval_sq 0 0 2 (fun h ↦ gradH h 0) fun h ↦ by simp [gradH]; ring).trans (by ring)
  have hne : (4 * Real.pi ^ 2 : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  refine ⟨hStat, ⟨hZ_val, by dsimp only [W]; rw [hZ_val]; exact hne⟩,
    ⟨hu0_val, by dsimp only [W]; rw [hu0_val]; exact neg_ne_zero.mpr hne⟩,
    ⟨hg0_val, by dsimp only [W]; rw [hg0_val]; exact hne⟩,
    brst_ward_identity 1 0 0 hη_diff hη_diff2 hSchwarz_η hbrst_η.1 hbrst_η.2.1 hbrst_η.2.2.1
      hbrst_η.2.2.2.1 hbrst_η.2.2.2.2,
    adjoint_response_fdr_driving one_pos u gradH ηRev (Equiv.refl (Fin 2)) 1 0 hDetEq hSumSq hMat
      hu_diff hg_diff hu_diff2 hg_diff2 hSchwarz_u hSchwarz_gradH
      (fun q h ↦ by simpa only [one_inv_mul_complex_eq] using hps1.1 q h) hps1.2.1 hps1.2.2.1
      (fun q ↦ by simpa only [one_inv_mul_complex_eq] using hps1.2.2.2.1 q) hps1.2.2.2.2.1
      hps1.2.2.2.2.2.1 hps1.2.2.2.2.2.2.1 hps1.2.2.2.2.2.2.2 hηR_diff hηR_diff2 hSchwarz_ηR
      (hR 1).1 (hR 1).2.1 (hR 1).2.2.1 (hR 1).2.2.2.1 (hR 1).2.2.2.2,
    adjoint_response_fdr_potential one_pos u gradH ηRev (Equiv.refl (Fin 2)) 0 0 hDetEq hSumSq
      hMat hu_diff hg_diff hu_diff2 hg_diff2 hSchwarz_u hSchwarz_gradH hps2.1 hps2.2.1 hps2.2.2.1
      hps2.2.2.2.1 hps2.2.2.2.2.1 hps2.2.2.2.2.2.1 hps2.2.2.2.2.2.2.1 hps2.2.2.2.2.2.2.2
      hηR_diff hηR_diff2 hSchwarz_ηR (hR 0).1 (hR 0).2.1 (hR 0).2.2.1 (hR 0).2.2.2.1 (hR 0).2.2.2.2,
    schwinger_dyson_noise_response_identity 1 η 0 0 (fin2_kibp_h η 0)⟩

/-- Unconditional $K = 2$ Berezin–Lebesgue witness for `causal_modified_fdr_witness`. -/
theorem causal_modified_fdr_witness :
    let u : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ ![-h 0 - h 1, 2 * h 0 + h 1]
    let gradH : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ ![4 * h 0 + 2 * h 1, 2 * h 0 + 2 * h 1]
    let timeIdx : Fin 2 → ℕ := ![0, 1]
    let η : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h p ↦ u h p + gradH h p
    let W := corrSusyWeight 2 1 1 η
    timeIdx 0 < timeIdx 1 ∧
    (∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat 2 1 u gradH h r q = 0) ∧
    (∀ h, (corrAdjSusyMat 2 1 u gradH h).det ≠ 0) ∧ pathExpectation 2 W 1 ≠ 0 ∧
    (pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (u h 0 : ℂ)) =
      (1 : ℂ) • pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k * hHatAlg 2 0 h k) ∧
      pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (u h 0 : ℂ)) ≠ 0) ∧
    (pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (gradH h 0 : ℂ)) =
      (1 : ℂ) • pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k * hHatAlg 2 0 h k) ∧
      pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (gradH h 0 : ℂ)) ≠ 0) ∧
    (grassmannConjGen 2 1 * grassmannGen 2 0 ≠ 0 ∧
      pathExpectation 2 (corrAdjSusyWeight 2 1 1 u gradH)
        (fun _ _ ↦ grassmannConjGen 2 1 * grassmannGen 2 0) = 0) ∧
    (pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k *
        (algebraMap ℂ (ComplexGrassmannAlgebra 2) (η h 0 : ℂ) -
          (2 * (1 : ℝ)) • hHatAlg 2 0 h k)) = 0) := by
  intro u gradH timeIdx η W
  obtain ⟨hZ_ne, hu0_ne, hg0_ne⟩ := fin2_causal_eval_helpers
  obtain ⟨hTri, hDet, hDetEq, ⟨hu_diff, hg_diff, hu_diff2, hg_diff2, hSchwarz_u,
    hSchwarz_gradH⟩, hps1, hps2⟩ := fin2_causal_admissibility
  refine ⟨by simp [timeIdx], hTri, hDet, hZ_ne,
    ⟨modified_fdr_driving_of_causal one_ne_zero timeIdx hDetEq hTri hDet (by simp [timeIdx]) hu_diff
      hg_diff hu_diff2 hg_diff2 hSchwarz_u hSchwarz_gradH
      (fun q h ↦ by simpa only [one_inv_mul_complex_eq] using hps1.1 q h) hps1.2.1 hps1.2.2.1
      (fun q ↦ by simpa only [one_inv_mul_complex_eq] using hps1.2.2.2.1 q) hps1.2.2.2.2.1
      hps1.2.2.2.2.2.1 hps1.2.2.2.2.2.2.1 hps1.2.2.2.2.2.2.2, hu0_ne⟩,
    ⟨modified_fdr_potential_of_causal one_ne_zero timeIdx hDetEq hTri hDet (by simp [timeIdx])
      hu_diff hg_diff hu_diff2 hg_diff2 hSchwarz_u hSchwarz_gradH hps2.1 hps2.2.1 hps2.2.2.1
      hps2.2.2.2.1 hps2.2.2.2.2.1 hps2.2.2.2.2.2.1 hps2.2.2.2.2.2.2.1 hps2.2.2.2.2.2.2.2, hg0_ne⟩,
    ⟨grassmannConjGen_mul_grassmannGen_ne_zero 1 0,
      adjoint_causal_grassmann_eq_zero 1 1 u gradH timeIdx hTri hDet (by simp [timeIdx])⟩,
    schwinger_dyson_noise_response_identity 1 η 1 0 (fin2_kibp_h η 1)⟩

/-- Unconditional $K = 2$ Berezin–Lebesgue witness for `exteriorAlgebra_brst_ward_identity` on
`corrSusyWeight 2 1 1 id`, with $Z = 4\pi^2 \neq 0$, `E₀ 1 = 1`, bosonic response `+1`, and
Grassmann correlator `-1`. -/
theorem brst_ward_identity_witness :
    let W := Fin 2 ⊕ Fin 2 → ℝ
    let W_wt := corrSusyWeight 2 1 1 (id : (Fin 2 → ℝ) → Fin 2 → ℝ)
    let Z := (pathExpectation 2 W_wt 1).re
    let E₀ : ExteriorAlgebra ℝ W →ₗ[ℝ] ℝ := Z⁻¹ • berezinPathFunctional 2 1 id
    let ψ₁ : ExteriorAlgebra ℝ (ℝ × W) :=
      ExteriorAlgebra.map (LinearMap.inr ℝ ℝ W)
        (ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl 0) (1 : ℝ)))
    let psiBar₂ : ExteriorAlgebra ℝ (ℝ × W) :=
      ExteriorAlgebra.map (LinearMap.inr ℝ ℝ W)
        (ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr 0) (1 : ℝ)))
    Z = 4 * Real.pi ^ 2 ∧ Z ≠ 0 ∧ liftGrassmannExpectation W E₀ 1 = 1 ∧
    (pathExpectation 2 W_wt (fun h k ↦ hAlg 2 0 h k * hHatAlg 2 0 h k)).re / Z = 1 ∧
    liftGrassmannExpectation W E₀ (ψ₁ * psiBar₂) = -1 ∧
    algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × W))
        ((pathExpectation 2 W_wt (fun h k ↦ hAlg 2 0 h k * hHatAlg 2 0 h k)).re / Z) =
      -liftGrassmannExpectation W E₀ (ψ₁ * psiBar₂) := by
  intro W W_wt Z E₀ ψ₁ psiBar₂
  obtain ⟨hZ, hG, hdiff, hdiff2, hSchw, hk1, hk2, hh1, hh2, hHIBP⟩ := fin2_id_brst_eval
  have hZ_eq : Z = 4 * Real.pi ^ 2 := by dsimp only [Z]; rw [hZ]; norm_cast
  have hZ_ne : Z ≠ 0 := by rw [hZ_eq]; positivity
  have hZre : (4 * Real.pi ^ 2 : ℂ).re = Z := by rw [hZ_eq]; norm_cast
  have hLift1 : liftGrassmannExpectation W E₀ 1 = 1 := by
    have hE0_1 : E₀ 1 = 1 := by
      change Z⁻¹ * berezinPathFunctional 2 1 id 1 = 1
      rw [berezinPathFunctional_one, inv_mul_cancel₀ hZ_ne]
    have hker1 : grassmannParamDeriv W 1 = 0 :=
      LinearMap.mem_ker.mp
        (grassmannFieldSubalgebra_le_ker_grassmannParamDeriv W (grassmannFieldSubalgebra W).one_mem)
    rw [liftGrassmannExpectation_apply, map_one, hker1, map_zero, map_zero, map_zero, mul_zero,
      add_zero, hE0_1, map_one]
  have hLiftPsi : liftGrassmannExpectation W E₀ (ψ₁ * psiBar₂) = -1 := by
    have hker : grassmannParamDeriv W (ψ₁ * psiBar₂) = 0 :=
      LinearMap.mem_ker.mp (grassmannFieldSubalgebra_le_ker_grassmannParamDeriv W
        (Subalgebra.mul_mem _ ⟨_, rfl⟩ ⟨_, rfl⟩))
    have hE0_psi : E₀ (ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl 0) (1 : ℝ)) *
        ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr 0) (1 : ℝ))) = -1 := by
      change Z⁻¹ * berezinPathFunctional 2 1 id _ = -1
      rw [berezinPathFunctional_gen_mul_conjGen, hG, Complex.neg_re, hZre, mul_neg,
        inv_mul_cancel₀ hZ_ne]
    rw [liftGrassmannExpectation_apply, hker, map_zero, map_zero, map_zero, mul_zero, add_zero,
      show ExteriorAlgebra.map (LinearMap.snd ℝ ℝ W) (ψ₁ * psiBar₂) =
          ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl 0) (1 : ℝ)) *
            ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr 0) (1 : ℝ)) by
        simp [ψ₁, psiBar₂, map_mul, ExteriorAlgebra.map_apply_ι], hE0_psi, map_neg, map_one]
  have hBos_val :
      (pathExpectation 2 W_wt (fun h k ↦ hAlg 2 0 h k * hHatAlg 2 0 h k)).re / Z = 1 := by
    rw [brst_ward_identity (K := 2) 1 (η := id) 0 0 hdiff hdiff2 hSchw hk1 hk2 hh1 hh2 hHIBP,
      hG, neg_neg, hZre, div_self hZ_ne]
  exact ⟨hZ_eq, hZ_ne, hLift1, hBos_val, hLiftPsi, by rw [hBos_val, hLiftPsi, map_one, neg_neg]⟩

/-- Unconditional $K = 2$ Berezin–Lebesgue stochastic witness for
`schwinger_dyson_forwardNoise_identity` on $H(h) = \frac{1}{4}(h_0^2 + h_1^2)$,
$g(h) = -\frac{1}{4} h$, $\dot{h} = \frac{1}{4} h$ ($\eta^{\mathrm{fwd}} = \mathrm{id}$). -/
theorem schwinger_dyson_forwardNoise_stochastic_witness :
    let H : (Fin 2 → ℝ) → ℝ := fun h ↦ (1 / 4 : ℝ) * ((h 0) ^ 2 + (h 1) ^ 2)
    let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ ![-(1 / 4 : ℝ) * h 0, -(1 / 4 : ℝ) * h 1]
    let hTraj : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun h _ ↦ h
    let hDotTraj : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun h _ ↦ ![(1 / 4 : ℝ) * h 0, (1 / 4 : ℝ) * h 1]
    let η := fun v p ↦ forwardNoise H g (hTraj v) (hDotTraj v) 0 p
    let W := corrSusyWeight 2 1 1 η
    (pathExpectation 2 W 1 = (4 * Real.pi ^ 2 : ℂ) ∧ pathExpectation 2 W 1 ≠ 0) ∧
    (pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k * hAlg 2 0 h k) ≠ 0 ∧
      pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k) = 0) ∧
    pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k *
      algebraMap ℂ (ComplexGrassmannAlgebra 2) (forwardNoise H g (hTraj h) (hDotTraj h) 0 0 : ℂ)) ≠
        0 ∧
    pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k *
      (algebraMap ℂ (ComplexGrassmannAlgebra 2) (forwardNoise H g (hTraj h) (hDotTraj h) 0 0 : ℂ) -
        (2 * (1 : ℝ)) • hHatAlg 2 0 h k)) = 0 := by
  intro H g hTraj hDotTraj η W
  have hη_eq : η = id := by
    ext h p
    have hH_cp : coordPartial p H h = (1 / 2 : ℝ) * h p := by
      rw [coordPartial_eq_deriv_update]
      have hd2 (x : ℝ) : deriv (fun y : ℝ ↦ y ^ 2) x = 2 * x := by
        simp [sq, two_mul]
      fin_cases p <;> simp [H, deriv_add_const, deriv_const_add, hd2] <;> ring
    simp only [η, forwardNoise_apply, langevinDrift_apply, hH_cp, hTraj, hDotTraj]
    fin_cases p <;> simp [g] <;> ring
  have hW_eq : W = corrSusyWeight 2 1 1 id := by simp only [W, hη_eq]
  obtain ⟨hZ, _⟩ := fin2_id_brst_eval
  obtain ⟨hsq, hmean⟩ := fin2_id_h0_sq_eval
  have hfwd_ne : pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k *
      algebraMap ℂ (ComplexGrassmannAlgebra 2)
        (forwardNoise H g (hTraj h) (hDotTraj h) 0 0 : ℂ)) ≠ 0 := by
    have hpt (h : Fin 2 → ℝ) : forwardNoise H g (hTraj h) (hDotTraj h) 0 0 = h 0 :=
      congrFun (congrFun hη_eq h) 0
    simp only [hAlg_def] at hsq
    simp only [hpt, hAlg_def, hW_eq, hsq]; norm_num [Real.pi_ne_zero]
  exact ⟨⟨by rw [hW_eq, hZ], by rw [hW_eq, hZ]; norm_num [Real.pi_ne_zero]⟩,
    ⟨by rw [hW_eq, hsq]; norm_num [Real.pi_ne_zero], by rw [hW_eq, hmean]⟩,
    hfwd_ne, schwinger_dyson_forwardNoise_identity H g 1 hTraj hDotTraj 0 0 0 (fin2_kibp_h η 0)⟩

end BerezinLebesgueWitnesses
end Papers.arxiv_2101_08766
