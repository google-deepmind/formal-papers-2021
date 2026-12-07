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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_08766.BerezinPathIntegral

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Discrete-Time SUSY Berezin–Lebesgue Path Integrals and Forward Ward Identities

Finite-dimensional Berezin–Lebesgue path-integral calculus for discrete-time MSRJD forward SUSY
actions (`arXiv:2101.08766v4`):

1. **Berezin–Lebesgue path integrals, coordinate IBP, and odd superderivations**:
   `pathIntegral`, `pathExpectation`, `IsKIBPAdmissible`, `IsHIBPAdmissible`,
   `isHIBPAdmissible_of_dominated`, `OddSuperderiv`, `OddSuperderiv.apply_mul`, and
   `pathExpectation_superderiv_eq_zero`.
2. **Forward discrete SUSY action (`corrSusyWeight`)**:
   unconditional BRST Ward identity (`pathExpectation_brst_ward`, Eq. 14), Schwinger–Dyson
   identity (`pathExpectation_corrSchwingerDyson`), and block lower-triangular Grassmann causality
   (`fwd_causal_grassmann_eq_zero`, `fwd_causal_response_eq_zero`).
-/

public section

open scoped ExteriorAlgebra Matrix
open MeasureTheory Superalgebra CliffordAlgebra

namespace Papers.arxiv_2101_08766

/-! ### 1. Berezin–Lebesgue path integrals, IBP, and odd superderivations -/

section PathIntegralIBP

/-- Finite-dimensional Berezin–Lebesgue path integral over `(h, k) ∈ (Fin K → ℝ)^2` followed by
the Grassmann Berezin integral. -/
noncomputable def pathIntegral (K : ℕ) (F : Superfield K) : ℂ :=
  ∫ h : Fin K → ℝ, ∫ k : Fin K → ℝ, berezinIntegral K (F h k)

theorem pathIntegral_def (K : ℕ) (F : Superfield K) :
    pathIntegral K F = ∫ h : Fin K → ℝ, ∫ k : Fin K → ℝ, berezinIntegral K (F h k) := (rfl)

/-- Unnormalized Berezin–Lebesgue path-integral expectation against weight `W`. -/
noncomputable def pathExpectation (K : ℕ) (W O : Superfield K) : ℂ :=
  pathIntegral K (fun h k ↦ O h k * W h k)

theorem pathExpectation_def (K : ℕ) (W O : Superfield K) :
    pathExpectation K W O = pathIntegral K (fun h k ↦ O h k * W h k) := (rfl)

theorem pathIntegral_zero (K : ℕ) : pathIntegral K 0 = 0 := by
  simp [pathIntegral_def]

theorem pathIntegral_const_smul (K : ℕ) (c : ℂ) (F : Superfield K) :
    pathIntegral K (fun h k ↦ c • F h k) = c * pathIntegral K F := by
  simp only [pathIntegral_def, map_smul, smul_eq_mul, integral_const_mul]

theorem pathExpectation_zero (K : ℕ) (W : Superfield K) : pathExpectation K W 0 = 0 := by
  rw [pathExpectation_def]
  simp only [Pi.zero_apply, zero_mul]
  exact pathIntegral_zero K

theorem pathExpectation_const_smul (K : ℕ) (c : ℂ) (W O : Superfield K) :
    pathExpectation K W (fun h k ↦ c • O h k) = c * pathExpectation K W O := by
  simp only [pathExpectation_def, smul_mul_assoc]
  exact pathIntegral_const_smul K c _

theorem pathExpectation_add (K : ℕ) (W O₁ O₂ : Superfield K)
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K (O₁ h k * W h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K (O₂ h k * W h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K (O₁ h k * W h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K (O₂ h k * W h k))) :
    pathExpectation K W (fun h k ↦ O₁ h k + O₂ h k) =
      pathExpectation K W O₁ + pathExpectation K W O₂ := by
  simp only [pathExpectation_def, pathIntegral_def, add_mul, map_add]
  have hk_add (h : Fin K → ℝ) :
      (∫ k, berezinIntegral K (O₁ h k * W h k) + berezinIntegral K (O₂ h k * W h k)) =
        (∫ k, berezinIntegral K (O₁ h k * W h k)) +
          ∫ k, berezinIntegral K (O₂ h k * W h k) :=
    integral_add (hk₁ h) (hk₂ h)
  simp_rw [hk_add]
  exact integral_add hh₁ hh₂

theorem pathExpectation_sub (K : ℕ) (W O₁ O₂ : Superfield K)
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K (O₁ h k * W h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K (O₂ h k * W h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K (O₁ h k * W h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K (O₂ h k * W h k))) :
    pathExpectation K W (fun h k ↦ O₁ h k - O₂ h k) =
      pathExpectation K W O₁ - pathExpectation K W O₂ := by
  simp only [pathExpectation_def, pathIntegral_def, sub_mul, map_sub]
  have hk_sub (h : Fin K → ℝ) :
      (∫ k, berezinIntegral K (O₁ h k * W h k) - berezinIntegral K (O₂ h k * W h k)) =
        (∫ k, berezinIntegral K (O₁ h k * W h k)) -
          ∫ k, berezinIntegral K (O₂ h k * W h k) :=
    integral_sub (hk₁ h) (hk₂ h)
  simp_rw [hk_sub]
  exact integral_sub hh₁ hh₂

/-- Coordinate integration by parts on `Fin K → ℝ` for integrable `ℂ`-valued functions with
integrable partial derivative. -/
theorem integral_fderiv_coord_eq_zero {K : ℕ} (p : Fin K) {G : (Fin K → ℝ) → ℂ}
    (hdiff : ∀ x, DifferentiableAt ℝ G x) (hG : Integrable G)
    (hdG : Integrable (fun x ↦ fderiv ℝ G x (Pi.single p 1))) :
    ∫ x : Fin K → ℝ, fderiv ℝ G x (Pi.single p 1) = 0 := by
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Fin K → ℝ ↦ (1 : ℂ)) (g := G) (v := Pi.single p 1) (μ := volume)
    (by simp) (by simpa using hdG) (by simpa using hG)
    (fun x _ ↦ differentiableAt_const 1) (fun x _ ↦ hdiff x)
  simpa using hibp

/-- Admissibility conditions for integration by parts in the auxiliary `k`-coordinates. -/
def IsKIBPAdmissible (K : ℕ) (F : Superfield K) : Prop :=
  ∀ (p : Fin K) (h : Fin K → ℝ),
    (∀ k, DifferentiableAt ℝ (fun v ↦ berezinIntegral K (F h v)) k) ∧
    Integrable (fun v ↦ berezinIntegral K (F h v)) ∧
    Integrable (fun v ↦ berezinIntegral K (dK K p F h v))

/-- Constructor for `IsKIBPAdmissible`. -/
theorem isKIBPAdmissible_mk {K : ℕ} {F : Superfield K}
    (hdiff : ∀ h k, DifferentiableAt ℝ (fun v ↦ berezinIntegral K (F h v)) k)
    (hInt : ∀ h, Integrable (fun v ↦ berezinIntegral K (F h v)))
    (hdInt : ∀ p h, Integrable (fun v ↦ berezinIntegral K (dK K p F h v))) :
    IsKIBPAdmissible K F := fun p h ↦ ⟨hdiff h, hInt h, hdInt p h⟩

/-- Admissibility conditions for integration by parts in the dynamical `h`-coordinates. -/
def IsHIBPAdmissible (K : ℕ) (F : Superfield K) : Prop :=
  ∀ (p : Fin K),
    Integrable (fun h ↦ ∫ k, berezinIntegral K (F h k)) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral K (dH K p F h k)) ∧
    (∀ h, Integrable (fun k ↦ fderiv ℝ (fun u ↦ berezinIntegral K (F u k)) h)) ∧
    ∀ h, HasFDerivAt (fun u ↦ ∫ k, berezinIntegral K (F u k))
      (∫ k, fderiv ℝ (fun u ↦ berezinIntegral K (F u k)) h) h

/-- Dominated-convergence constructor for `IsHIBPAdmissible`. -/
theorem isHIBPAdmissible_of_dominated {K : ℕ} {F : Superfield K}
    (hdiff : ∀ u k, DifferentiableAt ℝ (fun u' ↦ berezinIntegral K (F u' k)) u)
    (hk_int : ∀ u, Integrable (fun k ↦ berezinIntegral K (F u k)))
    (hh_int : Integrable (fun h ↦ ∫ k, berezinIntegral K (F h k)))
    (hdH_int : ∀ p, Integrable (fun h ↦ ∫ k, berezinIntegral K (dH K p F h k)))
    (hmeas : ∀ h, AEStronglyMeasurable
      (fun k ↦ fderiv ℝ (fun u' ↦ berezinIntegral K (F u' k)) h) volume)
    (hdom : ∀ h₀ : Fin K → ℝ, ∃ s ∈ nhds h₀, ∃ bound : (Fin K → ℝ) → ℝ,
      Integrable bound ∧
      ∀ k, ∀ u ∈ s, ‖fderiv ℝ (fun u' ↦ berezinIntegral K (F u' k)) u‖ ≤ bound k) :
    IsHIBPAdmissible K F := by
  intro p
  have hint (h : Fin K → ℝ) :
      Integrable (fun k ↦ fderiv ℝ (fun u' ↦ berezinIntegral K (F u' k)) h) := by
    rcases hdom h with ⟨s, hs, bound, hbd_int, hbd⟩
    exact hbd_int.mono' (hmeas h) (ae_of_all _ fun k ↦ hbd k h (mem_of_mem_nhds hs))
  refine ⟨hh_int, hdH_int p, hint, fun h ↦ ?_⟩
  rcases hdom h with ⟨s, hs, bound, hbd_int, hbd⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    (Filter.Eventually.of_forall fun u ↦ (hk_int u).aestronglyMeasurable)
    (hk_int h) (hmeas h) (ae_of_all _ hbd) hbd_int
    (ae_of_all _ fun k u _ ↦ (hdiff u k).hasFDerivAt)

theorem berezinIntegral_dH {K : ℕ} (p : Fin K) (F : Superfield K) (h k : Fin K → ℝ) :
    berezinIntegral K (dH K p F h k) =
      fderiv ℝ (fun u ↦ berezinIntegral K (F u k)) h (Pi.single p 1) := by
  rw [dH_def]
  exact berezinIntegral_coordPartialAlg K p (fun u ↦ F u k) h

theorem berezinIntegral_dK {K : ℕ} (p : Fin K) (F : Superfield K) (h k : Fin K → ℝ) :
    berezinIntegral K (dK K p F h k) =
      fderiv ℝ (fun v ↦ berezinIntegral K (F h v)) k (Pi.single p 1) := by
  rw [dK_def]
  exact berezinIntegral_coordPartialAlg K p (fun v ↦ F h v) k

theorem pathIntegral_dK_eq_zero {K : ℕ} (p : Fin K) {F : Superfield K}
    (hF : IsKIBPAdmissible K F) :
    pathIntegral K (dK K p F) = 0 := by
  simp only [pathIntegral_def]
  have hinner (h : Fin K → ℝ) : ∫ k : Fin K → ℝ, berezinIntegral K (dK K p F h k) = 0 := by
    rcases hF p h with ⟨hdiff, hInt, hdInt⟩
    simp_rw [berezinIntegral_dK]
    exact integral_fderiv_coord_eq_zero p hdiff hInt (by simpa [berezinIntegral_dK] using hdInt)
  simp_rw [hinner, integral_zero]

theorem pathIntegral_dH_eq_zero {K : ℕ} (p : Fin K) {F : Superfield K}
    (hF : IsHIBPAdmissible K F) :
    pathIntegral K (dH K p F) = 0 := by
  rcases hF p with ⟨hhInt, hdHInt, hkerInt, hfd⟩
  have happly (h : Fin K → ℝ) :
      fderiv ℝ (fun u ↦ ∫ k, berezinIntegral K (F u k)) h (Pi.single p 1) =
        ∫ k, berezinIntegral K (dH K p F h k) := by
    rw [(hfd h).fderiv, ContinuousLinearMap.integral_apply (hkerInt h)]
    simp_rw [berezinIntegral_dH]
  have hzero := integral_fderiv_coord_eq_zero p (fun h ↦ (hfd h).differentiableAt) hhInt
    (by simpa [happly] using hdHInt)
  simpa [pathIntegral_def, happly] using hzero

/-- First-order odd superderivation on `Superfield K`:
`δ = ∑_p (cH_p ∂_{h_p} + cK_p(h) ∂_{k_p} + cPsi_p(h,k) ∂_{Ψ_p} + cPsiBar_p(h,k) ∂_{barΨ_p})`.
-/
structure OddSuperderiv (K : ℕ) where
  /-- Odd coefficient multiplying `∂_{h_p}` (independent of `h, k`). -/
  cH : Fin K → ComplexGrassmannAlgebra K
  /-- Odd coefficient multiplying `∂_{k_p}` (independent of `k`). -/
  cK : Fin K → (Fin K → ℝ) → ComplexGrassmannAlgebra K
  /-- Scalar coefficient multiplying `∂_{Ψ_p}`. -/
  cPsi : Fin K → (Fin K → ℝ) → (Fin K → ℝ) → ℂ
  /-- Scalar coefficient multiplying `∂_{barΨ_p}`. -/
  cPsiBar : Fin K → (Fin K → ℝ) → (Fin K → ℝ) → ℂ
  /-- Parity-1 condition for `cH`. -/
  hcH_odd : ∀ p, cH p ∈ grassmannGrading K 1
  /-- Parity-1 condition for `cK`. -/
  hcK_odd : ∀ p h, cK p h ∈ grassmannGrading K 1

/-- Application of an `OddSuperderiv` to a superfield `F`. -/
noncomputable def OddSuperderiv.apply {K : ℕ} (D : OddSuperderiv K) (F : Superfield K)
    (h k : Fin K → ℝ) : ComplexGrassmannAlgebra K :=
  ∑ p : Fin K, (D.cH p * dH K p F h k + D.cK p h * dK K p F h k +
    algebraMap ℂ (ComplexGrassmannAlgebra K) (D.cPsi p h k) * dPsi K p (F h k) +
    algebraMap ℂ (ComplexGrassmannAlgebra K) (D.cPsiBar p h k) * dPsiBar K p (F h k))

theorem OddSuperderiv.apply_def {K : ℕ} (D : OddSuperderiv K) (F : Superfield K)
    (h k : Fin K → ℝ) :
    D.apply F h k = ∑ p : Fin K, (D.cH p * dH K p F h k + D.cK p h * dK K p F h k +
      algebraMap ℂ (ComplexGrassmannAlgebra K) (D.cPsi p h k) * dPsi K p (F h k) +
      algebraMap ℂ (ComplexGrassmannAlgebra K) (D.cPsiBar p h k) * dPsiBar K p (F h k)) := by
  rw [OddSuperderiv.apply]

private lemma involute_mul_of_odd {K : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 1) (y : ComplexGrassmannAlgebra K) :
    CliffordAlgebra.involute (Q := 0) y * x = x * y := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι v =>
    rw [CliffordAlgebra.involute_ι, neg_mul]
    have hv : ExteriorAlgebra.ι ℂ v ∈ grassmannGrading K 1 :=
      CliffordAlgebra.ι_mem_evenOdd_one _ _
    have hcomm := IsSuperCommutative.mul_comm_koszul (𝒜 := grassmannGrading K) hv hx
    rw [koszulSign_def] at hcomm
    simp only [mul_one, show (-1 : ℤˣ) ^ (1 : ZMod 2) = -1 from rfl, Units.neg_smul,
      one_smul] at hcomm
    rw [hcomm, neg_neg]
  | add a b iha ihb => simp only [map_add, add_mul, mul_add, iha, ihb]
  | mul a b iha ihb =>
    rw [map_mul, mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]

/-- Graded Leibniz rule for `OddSuperderiv.apply`. -/
theorem OddSuperderiv.apply_mul {K : ℕ} (D : OddSuperderiv K) {F G : Superfield K}
    {h k : Fin K → ℝ}
    (hFh : AlgDiffAt K (fun u ↦ F u k) h) (hGh : AlgDiffAt K (fun u ↦ G u k) h)
    (hFk : AlgDiffAt K (fun v ↦ F h v) k) (hGk : AlgDiffAt K (fun v ↦ G h v) k) :
    D.apply (fun u v ↦ F u v * G u v) h k =
      D.apply F h k * G h k + CliffordAlgebra.involute (Q := 0) (F h k) * D.apply G h k := by
  simp only [OddSuperderiv.apply, dH_def, dK_def, coordPartialAlg_mul _ hFh hGh,
    coordPartialAlg_mul _ hFk hGk, dPsi_mul, dPsiBar_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 : CliffordAlgebra.involute (Q := 0) (F h k) * (D.cH p * dH K p G h k) =
      D.cH p * (F h k * dH K p G h k) := by
    rw [← mul_assoc, involute_mul_of_odd (D.hcH_odd p), mul_assoc]
  have h2 : CliffordAlgebra.involute (Q := 0) (F h k) * (D.cK p h * dK K p G h k) =
      D.cK p h * (F h k * dK K p G h k) := by
    rw [← mul_assoc, involute_mul_of_odd (D.hcK_odd p h), mul_assoc]
  have h3 : CliffordAlgebra.involute (Q := 0) (F h k) *
      (algebraMap ℂ (ComplexGrassmannAlgebra K) (D.cPsi p h k) * dPsi K p (G h k)) =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (D.cPsi p h k) *
        (CliffordAlgebra.involute (Q := 0) (F h k) * dPsi K p (G h k)) := by
    rw [← mul_assoc, ← Algebra.commutes (D.cPsi p h k), mul_assoc]
  have h4 : CliffordAlgebra.involute (Q := 0) (F h k) *
      (algebraMap ℂ (ComplexGrassmannAlgebra K) (D.cPsiBar p h k) * dPsiBar K p (G h k)) =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (D.cPsiBar p h k) *
        (CliffordAlgebra.involute (Q := 0) (F h k) * dPsiBar K p (G h k)) := by
    rw [← mul_assoc, ← Algebra.commutes (D.cPsiBar p h k), mul_assoc]
  simp only [dH_def, dK_def] at h1 h2
  simp only [mul_add, add_mul, ← mul_assoc] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  abel

private lemma berezinIntegral_algebraMap_mul_dPsi {K : ℕ} (p : Fin K) (z : ℂ)
    (ω : ComplexGrassmannAlgebra K) :
    berezinIntegral K (algebraMap ℂ (ComplexGrassmannAlgebra K) z * dPsi K p ω) = 0 := by
  have heq : algebraMap ℂ (ComplexGrassmannAlgebra K) z * dPsi K p ω =
      dPsi K p (algebraMap ℂ (ComplexGrassmannAlgebra K) z * ω) := by
    rw [dPsi_mul, dPsi_algebraMap, zero_mul, zero_add,
      AlgHom.commutes (CliffordAlgebra.involute (Q := 0)) z]
  rw [heq, dPsi_eq_contractLeft]
  exact berezinIntegral_contractLeft_eq_zero K _ _

private lemma berezinIntegral_algebraMap_mul_dPsiBar {K : ℕ} (p : Fin K) (z : ℂ)
    (ω : ComplexGrassmannAlgebra K) :
    berezinIntegral K (algebraMap ℂ (ComplexGrassmannAlgebra K) z * dPsiBar K p ω) = 0 := by
  have heq : algebraMap ℂ (ComplexGrassmannAlgebra K) z * dPsiBar K p ω =
      dPsiBar K p (algebraMap ℂ (ComplexGrassmannAlgebra K) z * ω) := by
    rw [dPsiBar_mul, dPsiBar_algebraMap, zero_mul, zero_add,
      AlgHom.commutes (CliffordAlgebra.involute (Q := 0)) z]
  rw [heq, dPsiBar_eq_contractLeft]
  exact berezinIntegral_contractLeft_eq_zero K _ _

theorem pathIntegral_superderiv_eq_zero {K : ℕ} (D : OddSuperderiv K) {F : Superfield K}
    (hFh : ∀ h k, AlgDiffAt K (fun u ↦ F u k) h)
    (hFk : ∀ h k, AlgDiffAt K (fun v ↦ F h v) k)
    (hHIBP : ∀ p, IsHIBPAdmissible K (fun h k ↦ D.cH p * F h k))
    (hKIBP : ∀ p, IsKIBPAdmissible K (fun h k ↦ D.cK p h * F h k)) :
    pathIntegral K (D.apply F) = 0 := by
  have hber (h k : Fin K → ℝ) :
      berezinIntegral K (D.apply F h k) =
        ∑ p : Fin K, berezinIntegral K (dH K p (fun u v ↦ D.cH p * F u v) h k) +
          ∑ p : Fin K, berezinIntegral K (dK K p (fun u v ↦ D.cK p u * F u v) h k) := by
    simp only [OddSuperderiv.apply, map_sum, map_add,
      berezinIntegral_algebraMap_mul_dPsi, berezinIntegral_algebraMap_mul_dPsiBar, add_zero]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [dH_def, dH_def, coordPartialAlg_mul p (algDiffAt_const K (D.cH p) h) (hFh h k),
        coordPartialAlg_const, zero_mul, zero_add]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [dK_def, dK_def, coordPartialAlg_mul p (algDiffAt_const K (D.cK p h) k) (hFk h k),
        coordPartialAlg_const, zero_mul, zero_add]
  have hk_int_H (p : Fin K) (h : Fin K → ℝ) :
      Integrable (fun k ↦ berezinIntegral K (dH K p (fun u v ↦ D.cH p * F u v) h k)) := by
    have hin := (hHIBP p p).2.2.1 h
    have heq : (fun k ↦ berezinIntegral K (dH K p (fun u v ↦ D.cH p * F u v) h k)) =
        fun k ↦ fderiv ℝ (fun u ↦ berezinIntegral K (D.cH p * F u k)) h (Pi.single p 1) := by
      ext k; exact berezinIntegral_dH p _ h k
    rw [heq]
    exact hin.apply_continuousLinearMap (Pi.single p 1)
  have hk_int_K (p : Fin K) (h : Fin K → ℝ) :
      Integrable (fun k ↦ berezinIntegral K (dK K p (fun u v ↦ D.cK p u * F u v) h k)) :=
    (hKIBP p p h).2.2
  have hk_K_zero (p : Fin K) (h : Fin K → ℝ) :
      ∫ k : Fin K → ℝ, berezinIntegral K (dK K p (fun u v ↦ D.cK p u * F u v) h k) = 0 := by
    rcases hKIBP p p h with ⟨hd, hi, hdi⟩
    simp_rw [berezinIntegral_dK]
    exact integral_fderiv_coord_eq_zero p hd hi (by simpa [berezinIntegral_dK] using hdi)
  have hinner (h : Fin K → ℝ) :
      ∫ k : Fin K → ℝ, berezinIntegral K (D.apply F h k) =
        ∑ p : Fin K, ∫ k : Fin K → ℝ,
          berezinIntegral K (dH K p (fun u v ↦ D.cH p * F u v) h k) := by
    simp_rw [hber]
    rw [integral_add (integrable_finsetSum _ fun p _ ↦ hk_int_H p h)
      (integrable_finsetSum _ fun p _ ↦ hk_int_K p h),
      integral_finsetSum _ (fun p _ ↦ hk_int_H p h),
      integral_finsetSum _ (fun p _ ↦ hk_int_K p h)]
    simp_rw [hk_K_zero, Finset.sum_const_zero, add_zero]
  rw [pathIntegral_def]
  simp_rw [hinner]
  rw [integral_finsetSum _ (fun p _ ↦ (hHIBP p p).2.1)]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  exact pathIntegral_dH_eq_zero p (hHIBP p)

theorem pathExpectation_superderiv_eq_zero {K : ℕ} (D : OddSuperderiv K)
    {W O : Superfield K} (hW : ∀ h k, D.apply W h k = 0)
    (hOh : ∀ h k, AlgDiffAt K (fun u ↦ O u k) h)
    (hOk : ∀ h k, AlgDiffAt K (fun v ↦ O h v) k)
    (hWh : ∀ h k, AlgDiffAt K (fun u ↦ W u k) h)
    (hWk : ∀ h k, AlgDiffAt K (fun v ↦ W h v) k)
    (hHIBP : ∀ p, IsHIBPAdmissible K (fun h k ↦ D.cH p * (O h k * W h k)))
    (hKIBP : ∀ p, IsKIBPAdmissible K (fun h k ↦ D.cK p h * (O h k * W h k))) :
    pathExpectation K W (D.apply O) = 0 := by
  have heq : (fun h k ↦ D.apply O h k * W h k) =
      fun h k ↦ D.apply (fun u v ↦ O u v * W u v) h k := by
    ext h k
    rw [D.apply_mul (hOh h k) (hWh h k) (hOk h k) (hWk h k), hW h k, mul_zero, add_zero]
  rw [pathExpectation_def, heq]
  exact pathIntegral_superderiv_eq_zero D
    (fun h k ↦ algDiffAt_mul (hOh h k) (hWh h k))
    (fun h k ↦ algDiffAt_mul (hOk h k) (hWk h k)) hHIBP hKIBP

end PathIntegralIBP

/-! ### 2. Forward discrete SUSY action, BRST Ward identity, and Schwinger–Dyson identity -/

section ForwardDiscreteSUSY

/-- Scalar observable `h_p` lifted to `ComplexGrassmannAlgebra K`. -/
noncomputable def hAlg (K : ℕ) (p : Fin K) (h _ : Fin K → ℝ) : ComplexGrassmannAlgebra K :=
  algebraMap ℂ (ComplexGrassmannAlgebra K) (h p : ℂ)

theorem hAlg_def (K : ℕ) (p : Fin K) (h k : Fin K → ℝ) :
    hAlg K p h k = algebraMap ℂ (ComplexGrassmannAlgebra K) (h p : ℂ) := by rw [hAlg]

theorem algDiffAt_hAlg (K : ℕ) (p : Fin K) (h k : Fin K → ℝ) :
    AlgDiffAt K (fun u ↦ hAlg K p u k) h := by
  rw [show (fun u ↦ hAlg K p u k) =
      fun u ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (u p : ℂ) from
    funext fun _ ↦ hAlg_def K p _ k]
  exact algDiffAt_algebraMap (Complex.ofRealCLM.differentiableAt.comp h
    (differentiableAt_pi.mp differentiableAt_id p))

/-- Euclidean response observable `hHat_p = i k_p` lifted to `ComplexGrassmannAlgebra K`. -/
noncomputable def hHatAlg (K : ℕ) (p : Fin K) (_ k : Fin K → ℝ) : ComplexGrassmannAlgebra K :=
  algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * (k p : ℂ))

theorem hHatAlg_def (K : ℕ) (p : Fin K) (h k : Fin K → ℝ) :
    hHatAlg K p h k = algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * (k p : ℂ)) := by
  rw [hHatAlg]

/-- Forward discrete bosonic MSRJD exponent
`i ∑_p k_p η_p(h) + T ∑_{p,q} D_{pq} k_p k_q`. -/
noncomputable def corrSusyBos (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) : ℂ :=
  Complex.I * (∑ p : Fin K, (k p : ℂ) * (η h p : ℂ)) +
    (T : ℂ) * ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (k p : ℂ) * (k q : ℂ)

theorem corrSusyBos_def (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    corrSusyBos K D T η h k =
      Complex.I * (∑ p : Fin K, (k p : ℂ) * (η h p : ℂ)) +
        (T : ℂ) * ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (k p : ℂ) * (k q : ℂ) := by
  rw [corrSusyBos]

/-- Forward discrete Grassmann matrix `M_{pq}(h) = ∂_{h_q} η_p(h)`. -/
noncomputable def corrSusyMat (K : ℕ) (η : (Fin K → ℝ) → Fin K → ℝ) (h : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun p q ↦ (fderiv ℝ (fun u ↦ η u p) h (Pi.single q 1) : ℂ)

theorem corrSusyMat_def (K : ℕ) (η : (Fin K → ℝ) → Fin K → ℝ) (h : Fin K → ℝ) :
    corrSusyMat K η h =
      Matrix.of fun p q ↦ (fderiv ℝ (fun u ↦ η u p) h (Pi.single q 1) : ℂ) := by
  rw [corrSusyMat]

/-- Full forward discrete SUSY action `S_SUSY(h, k, Ψ, barΨ)`. -/
noncomputable def corrSusyAction (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) : ComplexGrassmannAlgebra K :=
  algebraMap ℂ (ComplexGrassmannAlgebra K) (corrSusyBos K D T η h k) -
    ∑ p : Fin K, ∑ q : Fin K,
      corrSusyMat K η h p q • (grassmannConjGen K p * grassmannGen K q)

/-- Forward discrete SUSY path-integral weight `exp(-S_SUSY)`. -/
noncomputable def corrSusyWeight (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) : ComplexGrassmannAlgebra K :=
  grassmannEvenExp K (-corrSusyAction K D T η h k)

/-- Discrete BRST odd superderivation:
`δ h_r = Ψ_r`, `δ k_p = 0`, `δ Ψ_q = 0`, `δ barΨ_p = i k_p`. -/
noncomputable def brstDerivDisc (K : ℕ) : OddSuperderiv K where
  cH p := grassmannGen K p
  cK _ _ := 0
  cPsi _ _ _ := 0
  cPsiBar p _ k := Complex.I * (k p : ℂ)
  hcH_odd := grassmannGen_mem_one K
  hcK_odd _ _ := Submodule.zero_mem _

private lemma corrSusyAction_eq_add_neg {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    corrSusyAction K D T η h k =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (corrSusyBos K D T η h k) +
        ∑ p : Fin K, ∑ q : Fin K,
          (-corrSusyMat K η h p q) • (grassmannConjGen K p * grassmannGen K q) := by
  simp only [corrSusyAction, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem corrSusyWeight_eq_smul_exp {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    corrSusyWeight K D T η h k =
      Complex.exp (-corrSusyBos K D T η h k) • grassmannExp K
        (∑ p : Fin K, ∑ q : Fin K,
          corrSusyMat K η h p q • (grassmannConjGen K p * grassmannGen K q)) := by
  have hbody : grassmannBody K
      (∑ p : Fin K, ∑ q : Fin K,
        corrSusyMat K η h p q • (grassmannConjGen K p * grassmannGen K q)) = 0 := by
    simp
  rw [corrSusyWeight, corrSusyAction, neg_sub, sub_eq_add_neg, add_comm, ← map_neg]
  exact grassmannEvenExp_algebraMap_add (-corrSusyBos K D T η h k) hbody

private lemma differentiableAt_corrSusyBos_h {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    {η : (Fin K → ℝ) → Fin K → ℝ} {h k : Fin K → ℝ}
    (hη : ∀ p, DifferentiableAt ℝ (fun u ↦ η u p) h) :
    DifferentiableAt ℝ (fun u ↦ corrSusyBos K D T η u k) h := by
  refine ((DifferentiableAt.fun_sum fun p _ ↦
    (differentiableAt_const _).mul (Complex.ofRealCLM.differentiableAt.comp h (hη p))).const_mul
      Complex.I).add (differentiableAt_const _)

private lemma fderiv_corrSusyBos_h {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    {η : (Fin K → ℝ) → Fin K → ℝ} {h k : Fin K → ℝ} (r : Fin K)
    (hη : ∀ p, DifferentiableAt ℝ (fun u ↦ η u p) h) :
    fderiv ℝ (fun u ↦ corrSusyBos K D T η u k) h (Pi.single r 1) =
      Complex.I * ∑ p : Fin K, (k p : ℂ) * corrSusyMat K η h p r := by
  have hηc (p : Fin K) : DifferentiableAt ℝ (fun u ↦ (η u p : ℂ)) h :=
    Complex.ofRealCLM.differentiableAt.comp h (hη p)
  have hsum_diff : DifferentiableAt ℝ (fun u ↦ ∑ p : Fin K, (k p : ℂ) * (η u p : ℂ)) h :=
    DifferentiableAt.fun_sum fun p _ ↦ (differentiableAt_const _).mul (hηc p)
  have hfd (p : Fin K) : fderiv ℝ (fun u ↦ (η u p : ℂ)) h (Pi.single r 1) =
      corrSusyMat K η h p r := by
    rw [show (fun u ↦ (η u p : ℂ)) = Complex.ofRealCLM ∘ fun u ↦ η u p from rfl,
      fderiv_comp h Complex.ofRealCLM.differentiableAt (hη p),
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM.fderiv]; rfl
  dsimp only [corrSusyBos]
  rw [fderiv_add_const, fderiv_const_mul hsum_diff, smul_apply, smul_eq_mul]
  congr 1
  rw [fderiv_fun_sum (u := Finset.univ) (A := fun p u ↦ (k p : ℂ) * (η u p : ℂ))
    (fun p _ ↦ (differentiableAt_const _).mul (hηc p)), sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [fderiv_const_mul (hηc p), smul_apply, smul_eq_mul, hfd p]

private lemma differentiableAt_corrSusyBos_k {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    DifferentiableAt ℝ (fun v ↦ corrSusyBos K D T η h v) k := by
  have hkcoord (p : Fin K) : DifferentiableAt ℝ (fun v : Fin K → ℝ ↦ (v p : ℂ)) k :=
    Complex.ofRealCLM.differentiableAt.comp k (differentiableAt_pi.mp differentiableAt_id p)
  exact ((DifferentiableAt.fun_sum fun p _ ↦ (hkcoord p).mul_const _).const_mul _).add
    ((DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
      ((differentiableAt_const _).mul (hkcoord p)).mul (hkcoord q)).const_mul _)

private lemma fderiv_corrSusyBos_k {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ} (hD : D.IsSymm)
    (T : ℝ) (η : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) (r : Fin K) :
    fderiv ℝ (fun v ↦ corrSusyBos K D T η h v) k (Pi.single r 1) =
      Complex.I * (η h r : ℂ) +
        (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D r q : ℂ) * (k q : ℂ) := by
  have hkcoord (p : Fin K) : DifferentiableAt ℝ (fun v : Fin K → ℝ ↦ (v p : ℂ)) k :=
    Complex.ofRealCLM.differentiableAt.comp k (differentiableAt_pi.mp differentiableAt_id p)
  have hfd_coord (p : Fin K) :
      fderiv ℝ (fun v : Fin K → ℝ ↦ (v p : ℂ)) k (Pi.single r 1) =
        if p = r then (1 : ℂ) else 0 := by
    have hlin : (fun v : Fin K → ℝ ↦ (v p : ℂ)) =
        Complex.ofRealCLM.comp (ContinuousLinearMap.proj p) := rfl
    rw [hlin, ContinuousLinearMap.fderiv]
    simp [Pi.single_apply, eq_comm, apply_ite Complex.ofReal]
  have hd1' : DifferentiableAt ℝ (fun v ↦ ∑ p : Fin K, (v p : ℂ) * (η h p : ℂ)) k :=
    DifferentiableAt.fun_sum fun p _ ↦ (hkcoord p).mul_const _
  have hd2' : DifferentiableAt ℝ
      (fun v ↦ ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k :=
    DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
      ((differentiableAt_const _).mul (hkcoord p)).mul (hkcoord q)
  have hfs1 : fderiv ℝ (fun v ↦ ∑ p : Fin K, (v p : ℂ) * (η h p : ℂ)) k =
      ∑ p : Fin K, fderiv ℝ (fun v ↦ (v p : ℂ) * (η h p : ℂ)) k :=
    fderiv_fun_sum fun p _ ↦ (hkcoord p).mul_const _
  have hfs2 : fderiv ℝ
      (fun v ↦ ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k =
      ∑ p : Fin K, fderiv ℝ (fun v ↦ ∑ q : Fin K, (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k :=
    fderiv_fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
      ((differentiableAt_const _).mul (hkcoord p)).mul (hkcoord q)
  dsimp only [corrSusyBos]
  rw [fderiv_fun_add (hd1'.const_mul Complex.I) (hd2'.const_mul (T : ℂ)), add_apply,
    fderiv_const_mul hd1', fderiv_const_mul hd2',
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hfs1, hfs2, sum_apply, sum_apply]
  have hs1 : (∑ p : Fin K, fderiv ℝ (fun v ↦ (v p : ℂ) * (η h p : ℂ)) k (Pi.single r 1)) =
      (η h r : ℂ) := by
    have hterm (p : Fin K) :
        fderiv ℝ (fun v ↦ (v p : ℂ) * (η h p : ℂ)) k (Pi.single r 1) =
          (if p = r then (1 : ℂ) else 0) * (η h p : ℂ) := by
      rw [fderiv_mul_const (hkcoord p), smul_apply, smul_eq_mul, hfd_coord p,
        mul_comm]
    simp [hterm]
  have hs2 : (∑ p : Fin K, fderiv ℝ (fun v ↦ ∑ q, (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k
      (Pi.single r 1)) = 2 * ∑ q : Fin K, (D r q : ℂ) * (k q : ℂ) := by
    have hinner (p : Fin K) :
        fderiv ℝ (fun v ↦ ∑ q, (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k (Pi.single r 1) =
          ∑ q : Fin K, ((D p q : ℂ) * (if p = r then (1 : ℂ) else 0) * (k q : ℂ) +
            (D p q : ℂ) * (k p : ℂ) * (if q = r then (1 : ℂ) else 0)) := by
      have hp_diff (q : Fin K) : DifferentiableAt ℝ (fun v ↦ (D p q : ℂ) * (v p : ℂ)) k :=
        (hkcoord p).const_mul _
      have hfq : fderiv ℝ (fun v ↦ ∑ q : Fin K, (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k =
          ∑ q : Fin K, fderiv ℝ (fun v ↦ (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k :=
        fderiv_fun_sum fun q _ ↦ (hp_diff q).mul (hkcoord q)
      rw [hfq, sum_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [fderiv_fun_mul (hp_diff q) (hkcoord q),
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        fderiv_const_mul (hkcoord p), smul_apply, smul_eq_mul,
        hfd_coord p, hfd_coord q]
      ring
    simp_rw [hinner, Finset.sum_add_distrib]
    have hA : (∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (if p = r then 1 else 0) * (k q : ℂ)) =
        ∑ q : Fin K, (D r q : ℂ) * (k q : ℂ) := by
      refine (Finset.sum_eq_single r (fun p _ hp ↦ ?_) (by simp)).trans (by simp)
      simp [hp]
    have hB : (∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (k p : ℂ) * (if q = r then 1 else 0)) =
        ∑ p : Fin K, (D r p : ℂ) * (k p : ℂ) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hsym : D p r = D r p := (congrFun (congrFun hD.eq p) r).symm
      simp [hsym]
    rw [hA, hB, two_mul]
  rw [hs1, hs2]
  ring

private lemma quad_mem_zero {K : ℕ} (A : Fin K → Fin K → ℂ) :
    (∑ p : Fin K, ∑ q : Fin K, A p q • (grassmannConjGen K p * grassmannGen K q)) ∈
      grassmannGrading K 0 :=
  Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (by
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
      SetLike.mul_mem_graded (grassmannConjGen_mem_one K p) (grassmannGen_mem_one K q))

private lemma ι_mem_extOne {K : ℕ} (v : Fin K ⊕ Fin K → ℂ) :
    ExteriorAlgebra.ι ℂ v ∈ ⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ) := by
  change ExteriorAlgebra.ι ℂ v ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ 1
  rw [pow_one]; exact LinearMap.mem_range_self _ v

private lemma quad_mem_extTwo {K : ℕ} (A : Fin K → Fin K → ℂ) :
    (∑ p : Fin K, ∑ q : Fin K, A p q • (grassmannConjGen K p * grassmannGen K q)) ∈
      ⋀[ℂ]^2 (Fin K ⊕ Fin K → ℂ) :=
  Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (by
    rw [grassmannConjGen_def, grassmannGen_def]
    simpa using SetLike.mul_mem_graded (ι_mem_extOne _) (ι_mem_extOne _))

private lemma exteriorPower_gt_eq_bot {K d : ℕ} (hd : 2 * K < d) :
    ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hrank : Module.finrank ℂ (Fin K ⊕ Fin K → ℂ) < d := by
    simp [two_mul] at hd ⊢; omega
  exact congrArg Subtype.val (exteriorPower.eq_zero_of_finrank_lt d hrank ⟨x, hx⟩)

private lemma contractLeft_mul_graded' {K : ℕ} (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ))
    (x y : ComplexGrassmannAlgebra K) :
    CliffordAlgebra.contractLeft (Q := 0) φ (x * y) =
      CliffordAlgebra.contractLeft (Q := 0) φ x * y +
        CliffordAlgebra.involute (Q := 0) x * CliffordAlgebra.contractLeft (Q := 0) φ y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [CliffordAlgebra.contractLeft_algebraMap_mul]
  | add a b iha ihb => simp only [add_mul, map_add]; rw [iha, ihb]; abel
  | ι_mul v a ih =>
    rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, ih, CliffordAlgebra.contractLeft_ι_mul,
      map_mul, CliffordAlgebra.involute_ι]
    simp only [add_mul, mul_add, smul_mul_assoc, neg_mul, mul_assoc, sub_eq_add_neg,
      neg_add, add_assoc]

private lemma contractLeft_grassmannExp_quad {K : ℕ} (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ))
    (A : Fin K → Fin K → ℂ) :
    CliffordAlgebra.contractLeft (Q := 0) φ
      (grassmannExp K (∑ p : Fin K, ∑ q : Fin K,
        A p q • (grassmannConjGen K p * grassmannGen K q))) =
      CliffordAlgebra.contractLeft (Q := 0) φ
        (∑ p : Fin K, ∑ q : Fin K,
          A p q • (grassmannConjGen K p * grassmannGen K q)) *
        grassmannExp K (∑ p : Fin K, ∑ q : Fin K,
          A p q • (grassmannConjGen K p * grassmannGen K q)) := by
  let Q : ComplexGrassmannAlgebra K :=
    ∑ p : Fin K, ∑ q : Fin K, A p q • (grassmannConjGen K p * grassmannGen K q)
  change CliffordAlgebra.contractLeft (Q := 0) φ (grassmannExp K Q) =
    CliffordAlgebra.contractLeft (Q := 0) φ Q * grassmannExp K Q
  have hQ_mem : Q ∈ grassmannGrading K 0 := quad_mem_zero A
  have hQ_deg : Q ∈ ⋀[ℂ]^2 (Fin K ⊕ Fin K → ℂ) := quad_mem_extTwo A
  have hpow_mem : ∀ n : ℕ, Q ^ n ∈ grassmannGrading K 0 := fun n ↦ by
    induction n with
    | zero => simpa using SetLike.one_mem_graded (grassmannGrading K)
    | succ n ih => rw [pow_succ]; exact (by simpa using SetLike.mul_mem_graded ih hQ_mem : _)
  have hpow_deg : ∀ n : ℕ, Q ^ n ∈ ⋀[ℂ]^(n * 2) (Fin K ⊕ Fin K → ℂ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Nat.succ_mul]; exact SetLike.mul_mem_graded ih hQ_deg
  have hdQ_deg : CliffordAlgebra.contractLeft (Q := 0) φ Q ∈
      ⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ) :=
    TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower φ hQ_deg
  have hcomm : Commute (CliffordAlgebra.contractLeft (Q := 0) φ Q) Q :=
    commute_of_mem_zero hQ_mem _ |>.symm
  have hpow_d : ∀ n : ℕ,
      CliffordAlgebra.contractLeft (Q := 0) φ (Q ^ n) =
        n • (Q ^ (n - 1) * CliffordAlgebra.contractLeft (Q := 0) φ Q) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, contractLeft_mul_graded', ih]
      rcases n with _ | m
      · simp
      · have hinv : CliffordAlgebra.involute (Q := 0) (Q ^ (m + 1)) = Q ^ (m + 1) :=
          CliffordAlgebra.involute_eq_self_iff.mpr (hpow_mem (m + 1))
        rw [hinv, Nat.succ_sub_one, ← Nat.cast_smul_eq_nsmul ℂ (m + 1), smul_mul_assoc,
          mul_assoc (Q ^ m), hcomm.eq, ← mul_assoc, ← pow_succ,
          Nat.cast_smul_eq_nsmul ℂ (m + 1), show m + 1 + 1 - 1 = m + 1 by omega]
        conv_rhs => rw [add_nsmul, one_nsmul]
  conv_lhs => rw [grassmannExp_def, map_sum]
  have hterm (i : ℕ) :
      CliffordAlgebra.contractLeft (Q := 0) φ (((i.factorial : ℂ)⁻¹) • Q ^ i) =
        ((i.factorial : ℂ)⁻¹ * (i : ℂ)) •
          (Q ^ (i - 1) * CliffordAlgebra.contractLeft (Q := 0) φ Q) := by
    rw [map_smul, hpow_d, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hsum_term :
      (∑ i ∈ Finset.range (K + 1),
        CliffordAlgebra.contractLeft (Q := 0) φ (((i.factorial : ℂ)⁻¹) • Q ^ i)) =
      ∑ i ∈ Finset.range (K + 1), ((i.factorial : ℂ)⁻¹ * (i : ℂ)) •
        (Q ^ (i - 1) * CliffordAlgebra.contractLeft (Q := 0) φ Q) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum_term, Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero]
  have hkill : ((K.factorial : ℂ)⁻¹) •
      (Q ^ K * CliffordAlgebra.contractLeft (Q := 0) φ Q) = 0 := by
    have hmem : Q ^ K * CliffordAlgebra.contractLeft (Q := 0) φ Q ∈
        ⋀[ℂ]^(K * 2 + 1) (Fin K ⊕ Fin K → ℂ) :=
      SetLike.mul_mem_graded (hpow_deg K) hdQ_deg
    rw [exteriorPower_gt_eq_bot (d := K * 2 + 1) (by omega)] at hmem
    rw [(Submodule.mem_bot ℂ).mp hmem, smul_zero]
  have hsum_eq : (∑ i ∈ Finset.range K, (((i + 1).factorial : ℂ)⁻¹ * ((i + 1 : ℕ) : ℂ)) •
      (Q ^ ((i + 1) - 1) * CliffordAlgebra.contractLeft (Q := 0) φ Q)) =
      (∑ i ∈ Finset.range (K + 1), ((i.factorial : ℂ)⁻¹) •
        (Q ^ i * CliffordAlgebra.contractLeft (Q := 0) φ Q)) := by
    rw [Finset.sum_range_succ, hkill, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.add_sub_cancel]
    congr 1; rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [show (i.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero i,
      show (i : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero i]
  rw [hsum_eq]
  have hlhs : (∑ i ∈ Finset.range (K + 1), ((i.factorial : ℂ)⁻¹) •
      (Q ^ i * CliffordAlgebra.contractLeft (Q := 0) φ Q)) =
      grassmannExp K Q * CliffordAlgebra.contractLeft (Q := 0) φ Q := by
    rw [grassmannExp_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_mul_assoc _ _ _).symm
  rw [hlhs, (commute_of_mem_zero (grassmannExp_mem_zero hQ_mem) _).eq]

private lemma dPsiBar_sum_conjGen_mul_gen {K : ℕ} (A : Fin K → Fin K → ℂ) (p : Fin K) :
    dPsiBar K p (∑ a : Fin K, ∑ b : Fin K, A a b • (grassmannConjGen K a * grassmannGen K b)) =
      ∑ b : Fin K, A p b • grassmannGen K b := by
  rw [dPsiBar_eq_contractLeft, map_sum]
  simp_rw [map_sum, map_smul, ← dPsiBar_eq_contractLeft]
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [dPsiBar_mul, dPsiBar_conjGen, dPsiBar_gen]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [dPsiBar_mul, dPsiBar_conjGen, dPsiBar_gen, ha.symm]
  · intro h; exact (h (Finset.mem_univ p)).elim

private lemma dPsi_sum_conjGen_mul_gen {K : ℕ} (A : Fin K → Fin K → ℂ) (q : Fin K) :
    dPsi K q (∑ a : Fin K, ∑ b : Fin K, A a b • (grassmannConjGen K a * grassmannGen K b)) =
      -(∑ a : Fin K, A a q • grassmannConjGen K a) := by
  rw [dPsi_eq_contractLeft, map_sum]
  simp_rw [map_sum, map_smul, ← dPsi_eq_contractLeft]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hinv : CliffordAlgebra.involute (Q := 0) (grassmannConjGen K a) = -grassmannConjGen K a :=
    CliffordAlgebra.involute_eq_neg_iff.mpr (grassmannConjGen_mem_one K a)
  rw [Finset.sum_eq_single q]
  · simp [dPsi_mul, dPsi_conjGen, dPsi_gen, hinv]
  · intro b _ hb
    simp [dPsi_mul, dPsi_conjGen, dPsi_gen, hb.symm]
  · intro h; exact (h (Finset.mem_univ q)).elim

theorem dPsiBar_grassmannEvenExp_quad {K : ℕ} (z : ℂ) (A : Fin K → Fin K → ℂ) (p : Fin K) :
    dPsiBar K p (grassmannEvenExp K (algebraMap ℂ (ComplexGrassmannAlgebra K) z +
      ∑ a : Fin K, ∑ b : Fin K, A a b • (grassmannConjGen K a * grassmannGen K b))) =
      (∑ b : Fin K, A p b • grassmannGen K b) *
        grassmannEvenExp K (algebraMap ℂ (ComplexGrassmannAlgebra K) z +
          ∑ a : Fin K, ∑ b : Fin K, A a b • (grassmannConjGen K a * grassmannGen K b)) := by
  have hbody : grassmannBody K
      (∑ a : Fin K, ∑ b : Fin K, A a b • (grassmannConjGen K a * grassmannGen K b)) = 0 := by
    simp
  rw [grassmannEvenExp_algebraMap_add z hbody, dPsiBar_eq_contractLeft, map_smul,
    contractLeft_grassmannExp_quad, ← dPsiBar_eq_contractLeft, dPsiBar_sum_conjGen_mul_gen,
    ← mul_smul_comm]

theorem dPsi_grassmannEvenExp_quad {K : ℕ} (z : ℂ) (A : Fin K → Fin K → ℂ) (q : Fin K) :
    dPsi K q (grassmannEvenExp K (algebraMap ℂ (ComplexGrassmannAlgebra K) z +
      ∑ a : Fin K, ∑ b : Fin K, A a b • (grassmannConjGen K a * grassmannGen K b))) =
      -(∑ a : Fin K, A a q • grassmannConjGen K a) *
        grassmannEvenExp K (algebraMap ℂ (ComplexGrassmannAlgebra K) z +
          ∑ a : Fin K, ∑ b : Fin K, A a b • (grassmannConjGen K a * grassmannGen K b)) := by
  have hbody : grassmannBody K
      (∑ a : Fin K, ∑ b : Fin K, A a b • (grassmannConjGen K a * grassmannGen K b)) = 0 := by
    simp
  rw [grassmannEvenExp_algebraMap_add z hbody, dPsi_eq_contractLeft, map_smul,
    contractLeft_grassmannExp_quad, ← dPsi_eq_contractLeft, dPsi_sum_conjGen_mul_gen,
    ← mul_smul_comm]

private lemma sum_odd_cubic_symm_eq_zero {K : ℕ} (C : Fin K → Fin K → Fin K → ℂ)
    (hC : ∀ p q r, C p q r = C p r q) :
    ∑ r : Fin K, grassmannGen K r * ∑ p : Fin K, ∑ q : Fin K,
      C p q r • (grassmannConjGen K p * grassmannGen K q) = 0 := by
  have heq : (∑ r : Fin K, grassmannGen K r * ∑ p : Fin K, ∑ q : Fin K,
      C p q r • (grassmannConjGen K p * grassmannGen K q)) =
      -(∑ p : Fin K, grassmannConjGen K p * ∑ r : Fin K, ∑ q : Fin K,
        C p q r • (grassmannGen K r * grassmannGen K q)) := by
    simp_rw [Finset.mul_sum, mul_smul_comm, ← mul_assoc, grassmannGen_mul_grassmannConjGen,
      neg_mul, smul_neg, Finset.sum_neg_distrib, mul_assoc]
    rw [Finset.sum_comm]
  rw [heq, neg_eq_zero]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hzero : (∑ r : Fin K, ∑ q : Fin K, C p q r • (grassmannGen K r * grassmannGen K q)) = 0 := by
    have hneg : (∑ r : Fin K, ∑ q : Fin K, C p q r • (grassmannGen K r * grassmannGen K q)) =
        -(∑ r : Fin K, ∑ q : Fin K, C p q r • (grassmannGen K r * grassmannGen K q)) := by
      calc (∑ r : Fin K, ∑ q : Fin K, C p q r • (grassmannGen K r * grassmannGen K q))
          = ∑ q : Fin K, ∑ r : Fin K, C p q r • (grassmannGen K r * grassmannGen K q) :=
            Finset.sum_comm
        _ = ∑ q : Fin K, ∑ r : Fin K, -(C p r q • (grassmannGen K q * grassmannGen K r)) := by
            refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [grassmannGen_mul_comm K r q, smul_neg, hC p q r]
        _ = -(∑ r : Fin K, ∑ q : Fin K, C p q r • (grassmannGen K r * grassmannGen K q)) := by
            simp_rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) •
        (∑ r : Fin K, ∑ q : Fin K, C p q r • (grassmannGen K r * grassmannGen K q)) = 0 := by
      rw [two_smul]; conv_lhs => lhs; rw [hneg]
      rw [neg_add_cancel]
    exact smul_eq_zero.mp h2 |>.resolve_left (by norm_num)
  rw [hzero, mul_zero]

/-- Invariance of the forward discrete SUSY weight under `brstDerivDisc`. -/
theorem brstDerivDisc_corrSusyWeight_eq_zero {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    {η : (Fin K → ℝ) → Fin K → ℝ} (h k : Fin K → ℝ)
    (hη : ∀ p, DifferentiableAt ℝ (fun u ↦ η u p) h)
    (hη₂ : ∀ p q, DifferentiableAt ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single q 1)) h)
    (hSchwarz : ∀ p q r,
      fderiv ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single q 1)) h (Pi.single r 1) =
      fderiv ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single r 1)) h (Pi.single q 1)) :
    (brstDerivDisc K).apply (corrSusyWeight K D T η) h k = 0 := by
  have hMdiff (p q : Fin K) : DifferentiableAt ℝ (fun u ↦ corrSusyMat K η u p q) h :=
    Complex.ofRealCLM.differentiableAt.comp h (hη₂ p q)
  have hbos := differentiableAt_corrSusyBos_h D T hη (k := k)
  have hdr (r : Fin K) :
      dH K r (corrSusyWeight K D T η) h k =
        -(coordPartialAlg K r (fun u ↦ corrSusyAction K D T η u k) h) *
          corrSusyWeight K D T η h k := by
    have heq : (fun u ↦ corrSusyWeight K D T η u k) = fun u ↦ grassmannEvenExp K
        (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (corrSusyBos K D T η u k) +
          ∑ p : Fin K, ∑ q : Fin K,
            (-corrSusyMat K η u p q) • (grassmannConjGen K p * grassmannGen K q))) := by
      ext u; rw [corrSusyWeight, corrSusyAction_eq_add_neg]
    rw [dH_def, heq, coordPartialAlg_grassmannEvenExp_neg (A := fun p q u ↦ -corrSusyMat K η u p q)
      r hbos fun p q ↦ (hMdiff p q).neg]
    simp_rw [← corrSusyAction_eq_add_neg]
    rfl
  have hdAct (r : Fin K) :
      coordPartialAlg K r (fun u ↦ corrSusyAction K D T η u k) h =
        algebraMap ℂ (ComplexGrassmannAlgebra K)
          (Complex.I * ∑ p : Fin K, (k p : ℂ) * corrSusyMat K η h p r) -
        ∑ p : Fin K, ∑ q : Fin K,
          fderiv ℝ (fun u ↦ corrSusyMat K η u p q) h (Pi.single r 1) •
            (grassmannConjGen K p * grassmannGen K q) := by
    have hdiffM (p q : Fin K) : AlgDiffAt K (fun u ↦
        corrSusyMat K η u p q • (grassmannConjGen K p * grassmannGen K q)) h :=
      algDiffAt_smul_const (hMdiff p q) _
    dsimp only [corrSusyAction]
    rw [coordPartialAlg_sub r (algDiffAt_algebraMap hbos)
      (algDiffAt_sum Finset.univ fun p _ ↦ algDiffAt_sum Finset.univ fun q _ ↦ hdiffM p q),
      coordPartialAlg_algebraMap r hbos, fderiv_corrSusyBos_h D T r hη]
    congr 1
    rw [coordPartialAlg_sum r Finset.univ fun p _ ↦ algDiffAt_sum Finset.univ fun q _ ↦ hdiffM p q]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coordPartialAlg_sum r Finset.univ fun q _ ↦ hdiffM p q]
    exact Finset.sum_congr rfl fun q _ ↦ coordPartialAlg_smul_const r (hMdiff p q) _
  have hdPsiBar_wt (p : Fin K) :
      dPsiBar K p (corrSusyWeight K D T η h k) =
        (∑ q : Fin K, corrSusyMat K η h p q • grassmannGen K q) *
          corrSusyWeight K D T η h k := by
    have hwt : corrSusyWeight K D T η h k = grassmannEvenExp K
        (algebraMap ℂ (ComplexGrassmannAlgebra K) (-corrSusyBos K D T η h k) +
          ∑ a : Fin K, ∑ b : Fin K,
            corrSusyMat K η h a b • (grassmannConjGen K a * grassmannGen K b)) := by
      rw [corrSusyWeight, corrSusyAction, neg_sub, sub_eq_add_neg, add_comm, ← map_neg]
    rw [hwt]
    exact dPsiBar_grassmannEvenExp_quad (-corrSusyBos K D T η h k) (corrSusyMat K η h) p
  have hcubic : (∑ r : Fin K, grassmannGen K r * ∑ p : Fin K, ∑ q : Fin K,
      fderiv ℝ (fun u ↦ corrSusyMat K η u p q) h (Pi.single r 1) •
        (grassmannConjGen K p * grassmannGen K q)) = 0 := by
    refine sum_odd_cubic_symm_eq_zero _ fun p q r ↦ ?_
    rw [show (fun u ↦ corrSusyMat K η u p q) =
          Complex.ofRealCLM ∘ fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single q 1) from rfl,
      show (fun u ↦ corrSusyMat K η u p r) =
          Complex.ofRealCLM ∘ fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single r 1) from rfl,
      fderiv_comp h Complex.ofRealCLM.differentiableAt (hη₂ p q),
      fderiv_comp h Complex.ofRealCLM.differentiableAt (hη₂ p r),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM.fderiv, Complex.ofRealCLM.fderiv]
    exact congrArg Complex.ofRealCLM (hSchwarz p q r)
  simp only [OddSuperderiv.apply, brstDerivDisc, dK_def, zero_mul, add_zero, map_zero]
  have hterm_H (r : Fin K) :
      grassmannGen K r * dH K r (corrSusyWeight K D T η) h k =
        (grassmannGen K r * ∑ p : Fin K, ∑ q : Fin K,
          fderiv ℝ (fun u ↦ corrSusyMat K η u p q) h (Pi.single r 1) •
            (grassmannConjGen K p * grassmannGen K q)) * corrSusyWeight K D T η h k -
        (grassmannGen K r * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (Complex.I * ∑ p : Fin K, (k p : ℂ) * corrSusyMat K η h p r)) *
          corrSusyWeight K D T η h k := by
    rw [hdr r, hdAct r, neg_sub, sub_mul, mul_sub, ← mul_assoc, ← mul_assoc]
  have hterm_PsiBar (p : Fin K) :
      algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * (k p : ℂ)) *
          dPsiBar K p (corrSusyWeight K D T η h k) =
        (algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * (k p : ℂ)) *
          ∑ q : Fin K, corrSusyMat K η h p q • grassmannGen K q) *
          corrSusyWeight K D T η h k := by
    rw [hdPsiBar_wt p, ← mul_assoc]
  have hsum_split :
      (∑ x : Fin K, (grassmannGen K x * dH K x (corrSusyWeight K D T η) h k +
        algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * (k x : ℂ)) *
          dPsiBar K x (corrSusyWeight K D T η h k))) =
        ((∑ r : Fin K, grassmannGen K r * ∑ p : Fin K, ∑ q : Fin K,
          fderiv ℝ (fun u ↦ corrSusyMat K η u p q) h (Pi.single r 1) •
            (grassmannConjGen K p * grassmannGen K q)) -
          (∑ r : Fin K, grassmannGen K r * algebraMap ℂ (ComplexGrassmannAlgebra K)
            (Complex.I * ∑ p : Fin K, (k p : ℂ) * corrSusyMat K η h p r)) +
          ∑ p : Fin K, algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * (k p : ℂ)) *
            ∑ q : Fin K, corrSusyMat K η h p q • grassmannGen K q) *
          corrSusyWeight K D T η h k := by
    rw [Finset.sum_add_distrib]
    simp_rw [hterm_H, hterm_PsiBar, Finset.sum_sub_distrib]
    simp only [← Finset.sum_mul, add_mul, sub_mul]
  rw [hsum_split, hcubic, zero_sub]
  have hcancel : (-(∑ r : Fin K, grassmannGen K r * algebraMap ℂ (ComplexGrassmannAlgebra K)
      (Complex.I * ∑ p : Fin K, (k p : ℂ) * corrSusyMat K η h p r))) +
      ∑ p : Fin K, algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * (k p : ℂ)) *
        ∑ q : Fin K, corrSusyMat K η h p q • grassmannGen K q = 0 := by
    have h1 : -(∑ r : Fin K, grassmannGen K r * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (Complex.I * ∑ p : Fin K, (k p : ℂ) * corrSusyMat K η h p r)) =
        -(∑ p : Fin K, ∑ r : Fin K, (Complex.I * (k p : ℂ) * corrSusyMat K η h p r) •
          grassmannGen K r) := by
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Algebra.commutes, ← Algebra.smul_def, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 1; ring
    have h2 : (∑ p : Fin K, algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * (k p : ℂ)) *
        ∑ q : Fin K, corrSusyMat K η h p q • grassmannGen K q) =
        ∑ p : Fin K, ∑ r : Fin K, (Complex.I * (k p : ℂ) * corrSusyMat K η h p r) •
          grassmannGen K r := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_smul_comm, ← Algebra.smul_def, smul_smul]
      congr 1; ring
    rw [h1, h2, neg_add_cancel]
  rw [hcancel, zero_mul]

/-- Unconditional discrete BRST Ward identity (Eq. 14):
`⟨h_{p₁} \hat{h}_{p₂}⟩ = -⟨Ψ_{p₁} \bar{Ψ}_{p₂}⟩`. -/
theorem pathExpectation_brst_ward {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    {η : (Fin K → ℝ) → Fin K → ℝ} (p₁ p₂ : Fin K)
    (hη : ∀ h p, DifferentiableAt ℝ (fun u ↦ η u p) h)
    (hη₂ : ∀ h p q, DifferentiableAt ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single q 1)) h)
    (hSchwarz : ∀ h p q r,
      fderiv ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single q 1)) h (Pi.single r 1) =
      fderiv ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single r 1)) h (Pi.single q 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K D T η h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K D T η h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K D T η h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K D T η h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ grassmannGen K r *
      ((hAlg K p₁ h k * grassmannConjGen K p₂) * corrSusyWeight K D T η h k))) :
    pathExpectation K (corrSusyWeight K D T η) (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) =
      -pathExpectation K (corrSusyWeight K D T η)
        (fun _ _ ↦ grassmannGen K p₁ * grassmannConjGen K p₂) := by
  let W := corrSusyWeight K D T η
  have hhAlg_diff (h k : Fin K → ℝ) : AlgDiffAt K (fun u ↦ hAlg K p₁ u k) h :=
    algDiffAt_algebraMap (Complex.ofRealCLM.differentiableAt.comp h
      (differentiableAt_pi.mp differentiableAt_id p₁))
  have hWh (h k : Fin K → ℝ) : AlgDiffAt K (fun u ↦ W u k) h := by
    have heq : (fun u ↦ W u k) = fun u ↦ grassmannEvenExp K
        (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (corrSusyBos K D T η u k) +
          ∑ p : Fin K, ∑ q : Fin K,
            (-corrSusyMat K η u p q) • (grassmannConjGen K p * grassmannGen K q))) := by
      ext u; dsimp only [W]; rw [corrSusyWeight, corrSusyAction_eq_add_neg]
    rw [heq]
    exact algDiffAt_grassmannEvenExp_neg (differentiableAt_corrSusyBos_h D T (hη h) (k := k))
      fun p q ↦ (Complex.ofRealCLM.differentiableAt.comp h (hη₂ h p q)).neg
  have hWk (h k : Fin K → ℝ) : AlgDiffAt K (fun v ↦ W h v) k := by
    have heq : (fun v ↦ W h v) = fun v ↦ grassmannEvenExp K
        (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (corrSusyBos K D T η h v) +
          ∑ p : Fin K, ∑ q : Fin K,
            (-corrSusyMat K η h p q) • (grassmannConjGen K p * grassmannGen K q))) := by
      ext v; dsimp only [W]; rw [corrSusyWeight, corrSusyAction_eq_add_neg]
    rw [heq]
    exact algDiffAt_grassmannEvenExp_neg (differentiableAt_corrSusyBos_k D T η h k)
      fun _ _ ↦ differentiableAt_const _
  have hKIBP : ∀ r, IsKIBPAdmissible K (fun h k ↦ (brstDerivDisc K).cK r h *
      ((hAlg K p₁ h k * grassmannConjGen K p₂) * W h k)) := fun _ _ _ ↦ by
    simp only [brstDerivDisc, zero_mul, map_zero, dK_def, coordPartialAlg_const]
    exact ⟨fun _ ↦ differentiableAt_const _, integrable_zero _ _ _, integrable_zero _ _ _⟩
  have h0 := pathExpectation_superderiv_eq_zero (brstDerivDisc K)
    (W := W) (O := fun h k ↦ hAlg K p₁ h k * grassmannConjGen K p₂)
    (fun h k ↦ brstDerivDisc_corrSusyWeight_eq_zero D T h k (hη h) (hη₂ h) (hSchwarz h))
    (fun h k ↦ algDiffAt_mul (hhAlg_diff h k) (algDiffAt_const K _ h))
    (fun h k ↦ algDiffAt_const K _ k) hWh hWk hHIBP hKIBP
  have happly (h k : Fin K → ℝ) :
      (brstDerivDisc K).apply (fun u v ↦ hAlg K p₁ u v * grassmannConjGen K p₂) h k =
        hAlg K p₁ h k * hHatAlg K p₂ h k + grassmannGen K p₁ * grassmannConjGen K p₂ := by
    have hdh (r : Fin K) :
        dH K r (fun u v ↦ hAlg K p₁ u v) h k =
          if p₁ = r then 1 else 0 := by
      have hcoord : DifferentiableAt ℝ (fun u : Fin K → ℝ ↦ (u p₁ : ℂ)) h :=
        Complex.ofRealCLM.differentiableAt.comp h (differentiableAt_pi.mp differentiableAt_id p₁)
      rw [dH_def]; dsimp only [hAlg]
      rw [coordPartialAlg_algebraMap r hcoord]
      have hlin : (fun u : Fin K → ℝ ↦ (u p₁ : ℂ)) =
          Complex.ofRealCLM.comp (ContinuousLinearMap.proj p₁) := rfl
      rw [hlin, ContinuousLinearMap.fderiv]
      simp [Pi.single_apply, apply_ite Complex.ofReal]
    rw [(brstDerivDisc K).apply_mul (hhAlg_diff h k) (algDiffAt_const K _ h)
      (algDiffAt_const K _ k) (algDiffAt_const K _ k)]
    have hfirst : (brstDerivDisc K).apply (fun u v ↦ hAlg K p₁ u v) h k =
        grassmannGen K p₁ := by
      have hdbar (r : Fin K) : dPsiBar K r (hAlg K p₁ h k) = 0 := dPsiBar_algebraMap K r _
      simp only [OddSuperderiv.apply, brstDerivDisc, dK_def, hdbar,
        zero_mul, mul_zero, add_zero, map_zero]
      rw [Finset.sum_eq_single p₁]
      · simp [hdh p₁]
      · intro r _ hr; simp [hdh r, hr.symm]
      · intro h'; exact (h' (Finset.mem_univ p₁)).elim
    have hinv : CliffordAlgebra.involute (Q := 0) (hAlg K p₁ h k) = hAlg K p₁ h k := by
      simp [hAlg]
    have hsecond : (brstDerivDisc K).apply (fun _ _ ↦ grassmannConjGen K p₂) h k =
        hHatAlg K p₂ h k := by
      simp only [OddSuperderiv.apply, brstDerivDisc, dH_def, dK_def, coordPartialAlg_const,
        mul_zero, add_zero, dPsi_conjGen, dPsiBar_conjGen]
      rw [Finset.sum_eq_single p₂]
      · simp [hHatAlg]
      · intro p _ hp; simp [hp]
      · intro h'; exact (h' (Finset.mem_univ p₂)).elim
    rw [hfirst, hinv, hsecond, add_comm]
  have happly_fn :
      (brstDerivDisc K).apply (fun h k ↦ hAlg K p₁ h k * grassmannConjGen K p₂) =
        fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k +
          grassmannGen K p₁ * grassmannConjGen K p₂ :=
    funext fun h ↦ funext fun k ↦ happly h k
  rw [happly_fn] at h0
  rw [pathExpectation_add K W _ _ hk₁ hk₂ hh₁ hh₂] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Unconditional discrete Schwinger–Dyson identity derived from `k`-integration by parts:
`⟨h_{p₁} (η_{p₂}(h) - 2T ∑_q D_{p₂ q} \hat{h}_q)⟩ = 0`. -/
theorem pathExpectation_corrSchwingerDyson {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) (T : ℝ) (η : (Fin K → ℝ) → Fin K → ℝ) (p₁ p₂ : Fin K)
    (hKIBP : IsKIBPAdmissible K (fun h k ↦ hAlg K p₁ h k * corrSusyWeight K D T η h k)) :
    pathExpectation K (corrSusyWeight K D T η) (fun h k ↦ hAlg K p₁ h k *
      (algebraMap ℂ (ComplexGrassmannAlgebra K) (η h p₂ : ℂ) -
        (2 * T) • ∑ q : Fin K, (D p₂ q : ℂ) • hHatAlg K q h k)) = 0 := by
  let W := corrSusyWeight K D T η
  have hdk (h k : Fin K → ℝ) :
      dK K p₂ (fun u v ↦ hAlg K p₁ u v * W u v) h k =
        (-Complex.I) • (hAlg K p₁ h k *
          (algebraMap ℂ (ComplexGrassmannAlgebra K) (η h p₂ : ℂ) -
            (2 * T) • ∑ q : Fin K, (D p₂ q : ℂ) • hHatAlg K q h k) * W h k) := by
    have heq : (fun v ↦ W h v) = fun v ↦ grassmannEvenExp K
        (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (corrSusyBos K D T η h v) +
          ∑ p : Fin K, ∑ q : Fin K,
            (-corrSusyMat K η h p q) • (grassmannConjGen K p * grassmannGen K q))) := by
      ext v; dsimp only [W]; rw [corrSusyWeight, corrSusyAction_eq_add_neg]
    have hWk : AlgDiffAt K (fun v ↦ W h v) k := by
      rw [heq]; exact algDiffAt_grassmannEvenExp_neg (differentiableAt_corrSusyBos_k D T η h k)
        fun _ _ ↦ differentiableAt_const _
    have hhAlg_k : AlgDiffAt K (fun v ↦ hAlg K p₁ h v) k := algDiffAt_const K _ k
    have hzero_k : coordPartialAlg K p₂ (fun v ↦ hAlg K p₁ h v) k = 0 := by
      dsimp only [hAlg]; exact coordPartialAlg_const K p₂ _ k
    rw [dK_def, coordPartialAlg_mul p₂ hhAlg_k hWk, hzero_k, zero_mul, zero_add, heq,
      coordPartialAlg_grassmannEvenExp_neg (A := fun p q v ↦ -corrSusyMat K η h p q)
        p₂ (differentiableAt_corrSusyBos_k D T η h k) fun _ _ ↦ differentiableAt_const _]
    have hd_sum : coordPartialAlg K p₂ (fun v ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
        (corrSusyBos K D T η h v) + ∑ p : Fin K, ∑ q : Fin K,
          (-corrSusyMat K η h p q) • (grassmannConjGen K p * grassmannGen K q)) k =
        algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * (η h p₂ : ℂ) +
          (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p₂ q : ℂ) * (k q : ℂ)) := by
      rw [coordPartialAlg_add p₂ (algDiffAt_algebraMap (differentiableAt_corrSusyBos_k D T η h k))
        (algDiffAt_const K _ k), coordPartialAlg_const, add_zero,
        coordPartialAlg_algebraMap p₂ (differentiableAt_corrSusyBos_k D T η h k),
        fderiv_corrSusyBos_k hD T η h k p₂]
    rw [hd_sum, ← congrFun heq k]
    have hscal : -(algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * (η h p₂ : ℂ) +
        (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p₂ q : ℂ) * (k q : ℂ))) =
        (-Complex.I) • (algebraMap ℂ (ComplexGrassmannAlgebra K) (η h p₂ : ℂ) -
          (2 * T) • ∑ q : Fin K, (D p₂ q : ℂ) • hHatAlg K q h k) := by
      have hr : ∀ x : ComplexGrassmannAlgebra K, (2 * T) • x =
          algebraMap ℂ (ComplexGrassmannAlgebra K) (2 * (T : ℂ)) * x := fun x ↦ by
        rw [← IsScalarTower.algebraMap_smul ℂ (2 * T) x, Algebra.smul_def]
        simp
      rw [hr, Algebra.smul_def (-Complex.I)]
      simp only [hHatAlg, Algebra.smul_def, Finset.mul_sum, ← map_mul, ← map_sum,
        ← map_sub, ← map_neg]
      congr 1
      rw [neg_add, mul_sub, Finset.mul_sum, sub_eq_add_neg, neg_mul]
      congr 2
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      calc 2 * (T : ℂ) * ((D p₂ q : ℂ) * (k q : ℂ))
          = (-Complex.I * Complex.I) * (2 * (T : ℂ) * ((D p₂ q : ℂ) * (k q : ℂ))) := by
            rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        _ = (-Complex.I) * (2 * (T : ℂ) * ((D p₂ q : ℂ) * (Complex.I * (k q : ℂ)))) := by ring
    rw [hscal, smul_mul_assoc, mul_smul_comm, mul_assoc]
  have h0 := pathIntegral_dK_eq_zero p₂ hKIBP
  have hdk_fn : dK K p₂ (fun h k ↦ hAlg K p₁ h k * corrSusyWeight K D T η h k) =
      fun h k ↦ (-Complex.I) • (hAlg K p₁ h k *
        (algebraMap ℂ (ComplexGrassmannAlgebra K) (η h p₂ : ℂ) -
          (2 * T) • ∑ q : Fin K, (D p₂ q : ℂ) • hHatAlg K q h k) *
        corrSusyWeight K D T η h k) :=
    funext fun h ↦ funext fun k ↦ hdk h k
  rw [hdk_fn, pathIntegral_const_smul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

/-- Unconditional forward Grassmann causality: if `corrSusyMat K η h` is block lower-triangular
with respect to `timeIdx` and invertible everywhere, then `⟨Ψ_{p₁} \bar{Ψ}_{p₂}⟩ = 0` for
`timeIdx p₁ < timeIdx p₂`. -/
theorem fwd_causal_grassmann_eq_zero {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (timeIdx : Fin K → ℕ)
    (hTri : ∀ h p q, timeIdx p < timeIdx q → corrSusyMat K η h p q = 0)
    (hDet : ∀ h, (corrSusyMat K η h).det ≠ 0)
    {p₁ p₂ : Fin K} (hlt : timeIdx p₁ < timeIdx p₂) :
    pathExpectation K (corrSusyWeight K D T η)
      (fun _ _ ↦ grassmannGen K p₁ * grassmannConjGen K p₂) = 0 := by
  have hber (h k : Fin K → ℝ) :
      berezinIntegral K ((grassmannGen K p₁ * grassmannConjGen K p₂) *
        corrSusyWeight K D T η h k) = 0 := by
    rw [corrSusyWeight_eq_smul_exp, mul_smul_comm, map_smul,
      berezinIntegral_gen_mul_conjGen_exp_quadratic]
    let M := corrSusyMat K η h
    have hBlock : M.BlockTriangular (OrderDual.toDual ∘ timeIdx) := fun p q hpq ↦
      hTri h p q hpq
    let : Invertible M.det := invertibleOfNonzero (hDet h)
    let : Invertible M := Matrix.invertibleOfDetInvertible M
    have hinv : M⁻¹ p₁ p₂ = 0 :=
      (Matrix.blockTriangular_inv_of_blockTriangular hBlock) (i := p₁) (j := p₂) hlt
    have hadj : M.adjugate = M.det • M⁻¹ := by
      rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ (hDet h), one_smul]
    change Complex.exp (-corrSusyBos K D T η h k) • (-(M.adjugate p₁ p₂)) = 0
    rw [hadj, Matrix.smul_apply, hinv, smul_zero, neg_zero, smul_zero]
  simp only [pathExpectation_def, pathIntegral_def, hber, integral_zero]

/-- Unconditional forward causal response vanishing: `⟨h_{p₁} \hat{h}_{p₂}⟩ = 0` for
`timeIdx p₁ < timeIdx p₂`. -/
theorem fwd_causal_response_eq_zero {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    {η : (Fin K → ℝ) → Fin K → ℝ} (timeIdx : Fin K → ℕ)
    (hTri : ∀ h p q, timeIdx p < timeIdx q → corrSusyMat K η h p q = 0)
    (hDet : ∀ h, (corrSusyMat K η h).det ≠ 0) {p₁ p₂ : Fin K} (hlt : timeIdx p₁ < timeIdx p₂)
    (hη : ∀ h p, DifferentiableAt ℝ (fun u ↦ η u p) h)
    (hη₂ : ∀ h p q, DifferentiableAt ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single q 1)) h)
    (hSchwarz : ∀ h p q r,
      fderiv ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single q 1)) h (Pi.single r 1) =
      fderiv ℝ (fun u ↦ fderiv ℝ (fun y ↦ η y p) u (Pi.single r 1)) h (Pi.single q 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K D T η h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K D T η h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ grassmannGen K r *
      ((hAlg K p₁ h k * grassmannConjGen K p₂) * corrSusyWeight K D T η h k))) :
    pathExpectation K (corrSusyWeight K D T η)
      (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) = 0 := by
  have hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K D T η h k)) := fun h ↦ by
    have heq : (fun k ↦ berezinIntegral K
        ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K D T η h k)) = 0 := by
      ext k; rw [corrSusyWeight_eq_smul_exp, mul_smul_comm, map_smul,
        berezinIntegral_gen_mul_conjGen_exp_quadratic]
      let M := corrSusyMat K η h
      have hBlock : M.BlockTriangular (OrderDual.toDual ∘ timeIdx) :=
        fun p q hpq ↦ hTri h p q hpq
      let : Invertible M.det := invertibleOfNonzero (hDet h)
      let : Invertible M := Matrix.invertibleOfDetInvertible M
      have hinv : M⁻¹ p₁ p₂ = 0 :=
        (Matrix.blockTriangular_inv_of_blockTriangular hBlock) (i := p₁) (j := p₂) hlt
      have hadj : M.adjugate = M.det • M⁻¹ := by
        rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ (hDet h), one_smul]
      change Complex.exp (-corrSusyBos K D T η h k) • (-(M.adjugate p₁ p₂)) = 0
      rw [hadj, Matrix.smul_apply, hinv, smul_zero, neg_zero, smul_zero]
    rw [heq]; exact integrable_zero _ _ _
  have hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K D T η h k)) := by
    have heq : (fun h ↦ ∫ k, berezinIntegral K
        ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K D T η h k)) = 0 := by
      ext h
      have hber : ∀ k, berezinIntegral K
          ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K D T η h k) = 0 := by
        intro k; rw [corrSusyWeight_eq_smul_exp, mul_smul_comm, map_smul,
          berezinIntegral_gen_mul_conjGen_exp_quadratic]
        let M := corrSusyMat K η h
        have hBlock : M.BlockTriangular (OrderDual.toDual ∘ timeIdx) :=
          fun p q hpq ↦ hTri h p q hpq
        let : Invertible M.det := invertibleOfNonzero (hDet h)
        let : Invertible M := Matrix.invertibleOfDetInvertible M
        have hinv : M⁻¹ p₁ p₂ = 0 :=
          (Matrix.blockTriangular_inv_of_blockTriangular hBlock) (i := p₁) (j := p₂) hlt
        have hadj : M.adjugate = M.det • M⁻¹ := by
          rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ (hDet h), one_smul]
        change Complex.exp (-corrSusyBos K D T η h k) • (-(M.adjugate p₁ p₂)) = 0
        rw [hadj, Matrix.smul_apply, hinv, smul_zero, neg_zero, smul_zero]
      simp [hber]
    rw [heq]; exact integrable_zero _ _ _
  rw [pathExpectation_brst_ward D T p₁ p₂ hη hη₂ hSchwarz hk₁ hk₂ hh₁ hh₂ hHIBP,
    fwd_causal_grassmann_eq_zero D T η timeIdx hTri hDet hlt, neg_zero]

end ForwardDiscreteSUSY

end Papers.arxiv_2101_08766
