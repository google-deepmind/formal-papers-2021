module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Achal Vinod, "Ermakov-Pinney
   equation for time-varying mass systems", arXiv:2103.10662 (v3),
   https://arxiv.org/abs/2103.10662. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_10662.Basic
public import PaperLib.Analysis.LocallyConvex.BastianiSmooth
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2: Constraining Equations for Time-Dependent Coefficients

Formalization of Section 2 (Eqs. `(2.1)`–`(2.13)`) of Bijan Bagchi and Achal Vinod,
*Ermakov-Pinney equation for time-varying mass systems*, `arXiv:2103.10662v3`, under standard Lean
axioms.

## Main declarations

* `factorizableStarkHamiltonian`, `starkHarmonicHamiltonian`, `isTDSESol1D_of_schwartz`,
  `quadInvariantOp`, `l2Inner_starkHarmonicHamiltonian_symm`, `l2Inner_quadInvariantOp_symm`.
* `autonomousPropagator`, `autonomousPropagator_ode`, `autonomousPropagator_inner_eq`.
* `hasDirectionalDerivAt_quadInvariantOp`, `IsLewisRiesenfeldInvariant`,
  `IsLewisRiesenfeldInvariantHbar`, `hasDerivAt_l2Inner_quadInvariantOp`,
  `l2Inner_quadInvariantOp_const`, `quadInvariantOp_solves_tdse`.
* `commOp_quadInvariantOp_starkHarmonicHamiltonian`,
  `commOp_quadInvariantOp_starkHarmonicHamiltonian_anticomm`,
  `lewisRiesenfeld_quadInvariant_iff_constraints`, `isInvariantCoeffs_const_mass_iff`.
* `electricField_eq_closed_form`, `isInvariantCoeffs_of_electricField`.
-/

public section

namespace Papers.arxiv_2103_10662

open MeasureTheory Complex
open scoped SchwartzMap Topology

/-! ### 1. Hamiltonians `(2.5)`, Quadratic Invariant `(2.6)`, and `L^2` Symmetry -/

private theorem hasDerivAt_mul_ofReal_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) * ψ y) (ψ x + (x : ℂ) * deriv ψ x) x := by
  refine (((hasDerivAt_id' x).smul ψ.differentiableAt.hasDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [Complex.real_smul])).congr_deriv ?_
  rw [one_smul, Complex.real_smul, add_comm]

private theorem momOp_comp_momOp_apply (ℏ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ((momOp ℏ).comp (momOp ℏ)) ψ x = -(ℏ : ℂ) ^ 2 * deriv (deriv ψ) x := by
  have h1 : ⇑(momOp ℏ ψ) = fun y : ℝ ↦ (-I * (ℏ : ℂ)) * deriv ψ y := by
    ext y; rw [momOp_apply, mul_assoc]
  have hd : deriv (momOp ℏ ψ) x = (-I * (ℏ : ℂ)) * deriv (deriv ψ) x := by
    rw [h1]; exact ((SchwartzMap.derivCLM ℂ ℂ ψ).differentiableAt.hasDerivAt.const_mul _).deriv
  change momOp ℏ (momOp ℏ ψ) x = _; rw [momOp_apply, hd]; ring_nf; rw [Complex.I_sq]; ring

private theorem posOp_comp_posOp_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (posOp.comp posOp) ψ x = (x : ℂ) ^ 2 * ψ x := by
  change posOp (posOp ψ) x = _; rw [posOp_apply, posOp_apply]; ring

private theorem anticommOp_posOp_momOp_apply (ℏ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    anticommOp posOp (momOp ℏ) ψ x = -I * (ℏ : ℂ) * (2 * (x : ℂ) * deriv ψ x + ψ x) := by
  rw [anticommOp_apply, add_apply, posOp_apply, momOp_apply, momOp_apply]
  have hfun : ⇑(posOp ψ) = fun y : ℝ ↦ (y : ℂ) * ψ y := by ext y; exact posOp_apply ψ y
  rw [hfun, (hasDerivAt_mul_ofReal_apply ψ x).deriv]; ring

/-- Temperate growth of the harmonic potential `x ↦ 1/2 * ω^2 * x^2`. -/
theorem hasTemperateGrowth_harmonicPotential (ω : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ ((1 / 2 * ω ^ 2 * x ^ 2 : ℝ) : ℂ)) := by
  have heq : (fun x : ℝ ↦ ((1 / 2 * ω ^ 2 * x ^ 2 : ℝ) : ℂ)) =
      (fun x : ℝ ↦ ((1 / 2 * ω ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) := by ext x; push_cast; ring
  rw [heq]
  exact (Function.HasTemperateGrowth.const ((1 / 2 * ω ^ 2 : ℝ) : ℂ)).mul
    (Complex.ofRealCLM.hasTemperateGrowth.pow 2)

/-- Time-dependent factorizable Stark-type Hamiltonian `(2.5)` (`main.tex:137-140`) on `𝓢(ℝ, ℂ)`:
`Ĥ(t) = p̂^2 / (2 m(t)) + κ(t) V₀(x̂) + E(t) x̂`. -/
@[expose] noncomputable def factorizableStarkHamiltonian (ℏ : ℝ) (m E κ : ℝ → ℝ) (V₀ : ℝ → ℝ)
    (_hV₀ : Function.HasTemperateGrowth (fun x ↦ (V₀ x : ℂ))) (t : ℝ) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (1 / (2 * (m t : ℂ))) • (momOp ℏ).comp (momOp ℏ) +
    (κ t : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x ↦ (V₀ x : ℂ)) + (E t : ℂ) • posOp

/-- Definitional unfolding of `factorizableStarkHamiltonian`. -/
theorem factorizableStarkHamiltonian_def (ℏ : ℝ) (m E κ : ℝ → ℝ) (V₀ : ℝ → ℝ)
    (hV₀ : Function.HasTemperateGrowth (fun x ↦ (V₀ x : ℂ))) (t : ℝ) :
    factorizableStarkHamiltonian ℏ m E κ V₀ hV₀ t =
      (1 / (2 * (m t : ℂ))) • (momOp ℏ).comp (momOp ℏ) +
        (κ t : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x ↦ (V₀ x : ℂ)) + (E t : ℂ) • posOp := rfl

/-- Pointwise evaluation of `factorizableStarkHamiltonian`. -/
@[simp, grind =]
theorem factorizableStarkHamiltonian_apply (ℏ : ℝ) (m E κ : ℝ → ℝ) (V₀ : ℝ → ℝ)
    (hV₀ : Function.HasTemperateGrowth (fun x ↦ (V₀ x : ℂ))) (t : ℝ)
    (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    factorizableStarkHamiltonian ℏ m E κ V₀ hV₀ t ψ x =
      -((ℏ : ℂ) ^ 2 / (2 * (m t : ℂ))) * deriv (deriv ψ) x +
        ((κ t : ℂ) * (V₀ x : ℂ) + (E t : ℂ) * (x : ℂ)) * ψ x := by
  rw [factorizableStarkHamiltonian_def]
  simp only [add_apply, smul_apply, smul_eq_mul, momOp_comp_momOp_apply, posOp_apply,
    SchwartzMap.smulLeftCLM_apply_apply hV₀]; ring

/-- Time-varying mass harmonic oscillator with Stark electric field (`main.tex:149-150`):
`Ĥ(t) = p̂^2 / (2 m(t)) + (1/2) m(t) ω^2 x̂^2 + E(t) x̂`. -/
@[expose] noncomputable def starkHarmonicHamiltonian (ℏ ω : ℝ) (m E : ℝ → ℝ) (t : ℝ) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (1 / (2 * (m t : ℂ))) • (momOp ℏ).comp (momOp ℏ) +
    ((m t : ℂ) * (ω : ℂ) ^ 2 / 2) • posOp.comp posOp + (E t : ℂ) • posOp

/-- Definitional unfolding of `starkHarmonicHamiltonian`. -/
theorem starkHarmonicHamiltonian_def (ℏ ω : ℝ) (m E : ℝ → ℝ) (t : ℝ) :
    starkHarmonicHamiltonian ℏ ω m E t =
      (1 / (2 * (m t : ℂ))) • (momOp ℏ).comp (momOp ℏ) +
        ((m t : ℂ) * (ω : ℂ) ^ 2 / 2) • posOp.comp posOp + (E t : ℂ) • posOp := rfl

/-- Pointwise evaluation of `starkHarmonicHamiltonian`. -/
@[simp, grind =]
theorem starkHarmonicHamiltonian_apply (ℏ ω : ℝ) (m E : ℝ → ℝ) (t : ℝ)
    (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    starkHarmonicHamiltonian ℏ ω m E t ψ x =
      -((ℏ : ℂ) ^ 2 / (2 * (m t : ℂ))) * deriv (deriv ψ) x +
        ((m t : ℂ) * (ω : ℂ) ^ 2 / 2 * (x : ℂ) ^ 2 + (E t : ℂ) * (x : ℂ)) * ψ x := by
  rw [starkHarmonicHamiltonian_def]
  simp only [add_apply, smul_apply, smul_eq_mul, momOp_comp_momOp_apply, posOp_comp_posOp_apply,
    posOp_apply]; ring

/-- `starkHarmonicHamiltonian` equals `factorizableStarkHamiltonian` with `κ = m` and
`V₀(x) = 1/2 * ω^2 * x^2`. -/
theorem starkHarmonicHamiltonian_eq_factorizable (ℏ ω : ℝ) (m E : ℝ → ℝ) (t : ℝ)
    (hV₀ : Function.HasTemperateGrowth (fun x : ℝ ↦ ((1 / 2 * ω ^ 2 * x ^ 2 : ℝ) : ℂ)) :=
      hasTemperateGrowth_harmonicPotential ω) :
    starkHarmonicHamiltonian ℏ ω m E t =
      factorizableStarkHamiltonian ℏ m E m (fun x ↦ 1 / 2 * ω ^ 2 * x ^ 2) hV₀ t := by
  ext ψ x; rw [starkHarmonicHamiltonian_apply, factorizableStarkHamiltonian_apply]
  push_cast; ring

private noncomputable def evalPointCLM (x : ℝ) : 𝓢(ℝ, ℂ) →L[ℝ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℝ) (fun f : 𝓢(ℝ, ℂ) ↦ f x) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) ⟨{(0, 0)}, 1, zero_le_one, fun f ↦ by simpa using f.le_seminorm ℝ 0 0 x⟩

private theorem evalPointCLM_apply (x : ℝ) (f : 𝓢(ℝ, ℂ)) : evalPointCLM x f = f x := rfl

private theorem hasDerivAt_of_hasDirectionalDerivAt_schwartz {ψ ψ' : ℝ → 𝓢(ℝ, ℂ)} {t : ℝ}
    (hψ : LocallyConvex.HasDirectionalDerivAt ψ (ψ' t) t 1) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ψ s x) (ψ' t x) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa [LocallyConvex.hasDirectionalDerivAt_def, evalPointCLM_apply, smul_eq_mul] using
    hψ.clm_comp (evalPointCLM x)

/-- A time-differentiable curve `ψ : ℝ → 𝓢(ℝ, ℂ)` solving `i ψ'(t) = Ĥ(t) ψ(t)` gives a
pointwise solution `IsTDSESol1D` to Eq. `(2.1)` (`main.tex:112-114`). -/
theorem isTDSESol1D_of_schwartz {ω : ℝ} {m E : ℝ → ℝ} {ψ ψ' : ℝ → 𝓢(ℝ, ℂ)}
    (hm : ∀ t : ℝ, m t ≠ 0) (hderiv : ∀ t : ℝ, LocallyConvex.HasDirectionalDerivAt ψ (ψ' t) t 1)
    (heq : ∀ t : ℝ, I • ψ' t = starkHarmonicHamiltonian 1 ω m E t (ψ t)) :
    IsTDSESol1D m (fun x t ↦ 1 / 2 * m t * ω ^ 2 * x ^ 2 + x * E t) (fun x t ↦ ψ t x) := by
  intro x t
  have ht_deriv := hasDerivAt_of_hasDirectionalDerivAt_schwartz (hderiv t) x
  have hsch := congr_arg (fun f : 𝓢(ℝ, ℂ) ↦ f x) (heq t)
  rw [smul_apply, smul_eq_mul, starkHarmonicHamiltonian_apply] at hsch
  refine ⟨hm t, ht_deriv.differentiableAt, (ψ t).differentiableAt,
    (SchwartzMap.derivCLM ℂ ℂ (ψ t)).differentiableAt, ?_⟩
  rw [ht_deriv.deriv, hsch]; push_cast; ring

/-- Quadratic Lewis–Riesenfeld invariant ansatz `(2.6)` (`main.tex:145`) on `𝓢(ℝ, ℂ)`:
`Î(t) = (1/2) [α(t) p̂^2 + γ(t) x̂ + δ(t) {x̂, p̂} + ε(t) x̂^2]`. -/
@[expose] noncomputable def quadInvariantOp (ℏ : ℝ) (α γ δ ε : ℝ → ℝ) (t : ℝ) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (2⁻¹ : ℂ) • ((α t : ℂ) • (momOp ℏ).comp (momOp ℏ) + (γ t : ℂ) • posOp +
    (δ t : ℂ) • anticommOp posOp (momOp ℏ) + (ε t : ℂ) • posOp.comp posOp)

/-- Definitional unfolding of `quadInvariantOp`. -/
theorem quadInvariantOp_def (ℏ : ℝ) (α γ δ ε : ℝ → ℝ) (t : ℝ) :
    quadInvariantOp ℏ α γ δ ε t =
      (2⁻¹ : ℂ) • ((α t : ℂ) • (momOp ℏ).comp (momOp ℏ) + (γ t : ℂ) • posOp +
        (δ t : ℂ) • anticommOp posOp (momOp ℏ) + (ε t : ℂ) • posOp.comp posOp) := rfl

/-- Pointwise evaluation of `quadInvariantOp`. -/
@[simp, grind =]
theorem quadInvariantOp_apply (ℏ : ℝ) (α γ δ ε : ℝ → ℝ) (t : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    quadInvariantOp ℏ α γ δ ε t ψ x =
      (2⁻¹ : ℂ) * ((α t : ℂ) * (-(ℏ : ℂ) ^ 2 * deriv (deriv ψ) x) + (γ t : ℂ) * ((x : ℂ) * ψ x) +
        (δ t : ℂ) * (-I * (ℏ : ℂ) * (2 * (x : ℂ) * deriv ψ x + ψ x)) +
        (ε t : ℂ) * ((x : ℂ) ^ 2 * ψ x)) := by
  rw [quadInvariantOp_def]
  simp only [smul_apply, add_apply, smul_eq_mul, momOp_comp_momOp_apply, posOp_apply,
    anticommOp_posOp_momOp_apply, posOp_comp_posOp_apply]

private theorem toLp_add (f g : 𝓢(ℝ, ℂ)) :
    (f + g).toLp 2 volume = f.toLp 2 volume + g.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add f g

private theorem toLp_sub (f g : 𝓢(ℝ, ℂ)) :
    (f - g).toLp 2 volume = f.toLp 2 volume - g.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_sub f g

private theorem toLp_smul (c : ℂ) (f : 𝓢(ℝ, ℂ)) :
    (c • f).toLp 2 volume = c • f.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul c f

section L2Symmetry

open scoped InnerProductSpace

private theorem l2Inner_posOp_sq_symm (f g : 𝓢(ℝ, ℂ)) :
    ⟪((posOp.comp posOp) f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, ((posOp.comp posOp) g).toLp 2⟫_ℂ := by
  change ⟪(posOp (posOp f)).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (posOp (posOp g)).toLp 2⟫_ℂ
  rw [l2Inner_posOp_symm, l2Inner_posOp_symm]

private theorem l2Inner_momOp_sq_symm (ℏ : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪(((momOp ℏ).comp (momOp ℏ)) f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (((momOp ℏ).comp (momOp ℏ)) g).toLp 2⟫_ℂ := by
  change ⟪(momOp ℏ (momOp ℏ f)).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (momOp ℏ (momOp ℏ g)).toLp 2⟫_ℂ
  rw [l2Inner_momOp_symm, l2Inner_momOp_symm]

private theorem l2Inner_anticommOp_posOp_momOp_symm (ℏ : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪(anticommOp posOp (momOp ℏ) f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (anticommOp posOp (momOp ℏ) g).toLp 2⟫_ℂ := by
  simp only [anticommOp_def, add_apply, ContinuousLinearMap.comp_apply, toLp_add,
    inner_add_left, inner_add_right]
  rw [l2Inner_posOp_symm (momOp ℏ f) g, l2Inner_momOp_symm ℏ f (posOp g),
    l2Inner_momOp_symm ℏ (posOp f) g, l2Inner_posOp_symm f (momOp ℏ g)]
  ring

/-- `starkHarmonicHamiltonian` is symmetric with respect to `L^2(ℝ, ℂ)` on `𝓢(ℝ, ℂ)`. -/
theorem l2Inner_starkHarmonicHamiltonian_symm (ℏ ω : ℝ) (m E : ℝ → ℝ) (t : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪(starkHarmonicHamiltonian ℏ ω m E t f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (starkHarmonicHamiltonian ℏ ω m E t g).toLp 2⟫_ℂ := by
  rw [starkHarmonicHamiltonian_def]
  simp only [add_apply, smul_apply, toLp_add, toLp_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, map_div₀, map_one, map_mul, map_pow, map_ofNat,
    Complex.conj_ofReal, l2Inner_momOp_sq_symm, l2Inner_posOp_sq_symm, l2Inner_posOp_symm]

/-- `quadInvariantOp` is symmetric with respect to `L^2(ℝ, ℂ)` on `𝓢(ℝ, ℂ)`. -/
theorem l2Inner_quadInvariantOp_symm (ℏ : ℝ) (α γ δ ε : ℝ → ℝ) (t : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪(quadInvariantOp ℏ α γ δ ε t f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (quadInvariantOp ℏ α γ δ ε t g).toLp 2⟫_ℂ := by
  rw [quadInvariantOp_def]
  simp only [add_apply, smul_apply, toLp_add, toLp_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, map_inv₀, map_ofNat, Complex.conj_ofReal,
    l2Inner_momOp_sq_symm, l2Inner_posOp_symm, l2Inner_anticommOp_posOp_momOp_symm,
    l2Inner_posOp_sq_symm]

end L2Symmetry

/-! ### 2. Autonomous Quantum Time-Evolution Propagator `(2.2)`–`(2.3)` -/

/-- Autonomous time-evolution operator `(2.3)` (`main.tex:125`):
`U(t, t₀) = exp (-i (t - t₀) Ĥ)` on a complex Banach space `E`. -/
@[expose] noncomputable def autonomousPropagator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (H : E →L[ℂ] E) (t t₀ : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-I * ((t - t₀ : ℝ) : ℂ)) • H)

/-- Definitional unfolding of `autonomousPropagator`. -/
theorem autonomousPropagator_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : E →L[ℂ] E) (t t₀ : ℝ) :
    autonomousPropagator H t t₀ = NormedSpace.exp ((-I * ((t - t₀ : ℝ) : ℂ)) • H) := rfl

/-- Initial condition `U(t₀, t₀) = I` from `(2.2)` (`main.tex:120`). -/
@[simp, grind =]
theorem autonomousPropagator_init {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : E →L[ℂ] E) (t₀ : ℝ) : autonomousPropagator H t₀ t₀ = 1 := by
  rw [autonomousPropagator_def, sub_self, ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero]

/-- Semigroup / composition identity `U(t₂, t₁) U(t₁, t₀) = U(t₂, t₀)`. -/
theorem autonomousPropagator_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (t₂ t₁ t₀ : ℝ) :
    autonomousPropagator H t₂ t₁ * autonomousPropagator H t₁ t₀ =
      autonomousPropagator H t₂ t₀ := by
  rw [autonomousPropagator_def, autonomousPropagator_def, autonomousPropagator_def]
  have hcomm : Commute ((-I * ((t₂ - t₁ : ℝ) : ℂ)) • H) ((-I * ((t₁ - t₀ : ℝ) : ℂ)) • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  have hrad : ∀ x : E →L[ℂ] E,
      x ∈ Metric.eball (0 : E →L[ℂ] E) (NormedSpace.expSeries ℂ (E →L[ℂ] E)).radius :=
    fun x ↦ (NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)).symm ▸ edist_lt_top x 0
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm (hrad _) (hrad _), ← add_smul]
  congr 2; push_cast; ring

/-- Derivative of `s ↦ U(s, t₀)` in operator norm: `U'(t, t₀) = -i H U(t, t₀)`. -/
theorem hasDerivAt_autonomousPropagator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (t t₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ autonomousPropagator H s t₀)
      ((-I) • (H * autonomousPropagator H t t₀)) t := by
  let A : E →L[ℂ] E := (-I) • H
  have hsmul : ∀ s : ℝ, (s - t₀) • A = (-I * ((s - t₀ : ℝ) : ℂ)) • H := fun s ↦ by
    dsimp only [A]; rw [← Complex.coe_smul, smul_smul, mul_comm]
  have hcomp := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (t - t₀)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).sub_const t₀)
  have hfun : (fun u : ℝ ↦ NormedSpace.exp (u • A)) ∘ (fun s : ℝ ↦ s - t₀) =
      fun s : ℝ ↦ autonomousPropagator H s t₀ := by
    ext1 s; dsimp only [Function.comp_def]; rw [autonomousPropagator_def, hsmul s]
  rw [hfun] at hcomp; refine hcomp.congr_deriv ?_
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, hsmul t, ← autonomousPropagator_def,
    smul_mul_assoc]

/-- Time-evolution ODE `(2.2)` (`main.tex:120`): `i U'(t, t₀) = Ĥ U(t, t₀)`. -/
theorem autonomousPropagator_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (t t₀ : ℝ) :
    I • deriv (fun s : ℝ ↦ autonomousPropagator H s t₀) t = H * autonomousPropagator H t t₀ := by
  rw [(hasDerivAt_autonomousPropagator H t t₀).deriv, smul_smul, mul_neg, I_mul_I, neg_neg,
    one_smul]

private noncomputable def evalOpCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) : (E →L[ℂ] E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ‖v‖ fun T ↦ by simpa [mul_comm] using T.le_opNorm v

/-- State-vector evolution ODE: `i d/dt (U(t, t₀) v) = Ĥ (U(t, t₀) v)`. -/
theorem autonomousPropagator_apply_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (t t₀ : ℝ) (v : E) :
    I • deriv (fun s : ℝ ↦ autonomousPropagator H s t₀ v) t =
      H (autonomousPropagator H t t₀ v) := by
  have hv : HasDerivAt (fun s : ℝ ↦ autonomousPropagator H s t₀ v)
      ((-I) • H (autonomousPropagator H t t₀ v)) t :=
    (evalOpCLM v).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_autonomousPropagator H t t₀)
  rw [hv.deriv, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]

section HilbertPropagator

open scoped InnerProductSpace

/-- Unitarity / inner-product preservation of `autonomousPropagator` on a complex Hilbert space
when `Ĥ` is symmetric (`main.tex:127`). -/
theorem autonomousPropagator_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (hH : ∀ u w : E, ⟪H u, w⟫_ℂ = ⟪u, H w⟫_ℂ)
    (t t₀ : ℝ) (v w : E) :
    ⟪autonomousPropagator H t t₀ v, autonomousPropagator H t t₀ w⟫_ℂ = ⟪v, w⟫_ℂ := by
  let φ : ℝ → ℂ := fun s ↦ ⟪autonomousPropagator H s t₀ v, autonomousPropagator H s t₀ w⟫_ℂ
  have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
    have hpt : ∀ x : E, HasDerivAt (fun u : ℝ ↦ autonomousPropagator H u t₀ x)
        ((-I) • H (autonomousPropagator H s t₀ x)) s := fun x ↦
      (evalOpCLM x).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_autonomousPropagator H s t₀)
    refine ((hpt v).inner ℂ (hpt w)).congr_deriv ?_
    rw [inner_smul_right, inner_smul_left, map_neg, Complex.conj_I, neg_neg,
      hH (autonomousPropagator H s t₀ v) (autonomousPropagator H s t₀ w)]
    ring
  simpa [φ, autonomousPropagator_init] using
    is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt) (fun s ↦ (hφ s).deriv) t t₀

end HilbertPropagator

/-! ### 3. Directional Derivatives in `𝓢(ℝ, ℂ)` and Lewis–Riesenfeld Invariance `(2.4)` -/

private theorem tendsto_add_of_hasDirectionalDerivAt {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    {φ : ℝ → G} {φ' : G} {t : ℝ} (hφ : LocallyConvex.HasDirectionalDerivAt φ φ' t 1) :
    Filter.Tendsto (fun s : ℝ ↦ φ (t + s)) (nhdsWithin 0 {0}ᶜ) (𝓝 (φ t)) := by
  have hq : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ • (φ (t + s) - φ t))
      (nhdsWithin 0 {0}ᶜ) (𝓝 φ') := by
    simpa [LocallyConvex.hasDirectionalDerivAt_def, smul_eq_mul] using hφ
  have hdiff : Filter.Tendsto (fun s : ℝ ↦ φ (t + s) - φ t) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
    rw [← zero_smul ℝ φ']
    exact ((continuous_id.continuousAt.mono_left nhdsWithin_le_nhds).smul hq).congr'
      (eventually_mem_nhdsWithin.mono fun s (hs : s ≠ 0) ↦ by simp [smul_inv_smul₀ hs])
  simpa using (tendsto_const_nhds.add hdiff).congr fun s ↦ by abel

private theorem hasDirectionalDerivAt_real_smul_curve {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    {c : ℝ → ℝ} {c' t : ℝ} {φ : ℝ → G} {φ' : G}
    (hc : HasDerivAt c c' t) (hφ : LocallyConvex.HasDirectionalDerivAt φ φ' t 1) :
    LocallyConvex.HasDirectionalDerivAt (fun s : ℝ ↦ c s • φ s) (c' • φ t + c t • φ') t 1 := by
  have hc_q : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ * (c (t + s) - c t))
      (nhdsWithin 0 {0}ᶜ) (𝓝 c') := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hc
  have hφ_q : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ • (φ (t + s) - φ t))
      (nhdsWithin 0 {0}ᶜ) (𝓝 φ') := by
    simpa [LocallyConvex.hasDirectionalDerivAt_def, smul_eq_mul] using hφ
  rw [LocallyConvex.hasDirectionalDerivAt_def]
  refine ((hc_q.smul (tendsto_add_of_hasDirectionalDerivAt hφ)).add
    ((tendsto_const_nhds (x := c t)).smul hφ_q)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s _
  simp only [smul_eq_mul, mul_one]
  rw [mul_smul, smul_comm (c t) s⁻¹, ← smul_add, sub_smul, smul_sub]
  congr 1; abel

private theorem hasDirectionalDerivAt_real_smul_clm_curve {c : ℝ → ℝ} {c' t : ℝ}
    {ψ : ℝ → 𝓢(ℝ, ℂ)} {ψ' : 𝓢(ℝ, ℂ)} (hc : HasDerivAt c c' t)
    (hψ : LocallyConvex.HasDirectionalDerivAt ψ ψ' t 1) (B : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
    LocallyConvex.HasDirectionalDerivAt (fun s : ℝ ↦ (c s : ℂ) • B (ψ s))
      ((c' : ℂ) • B (ψ t) + (c t : ℂ) • B ψ') t 1 := by
  simpa only [Complex.coe_smul, ContinuousLinearMap.coe_restrictScalars'] using
    hasDirectionalDerivAt_real_smul_curve hc (hψ.clm_comp (B.restrictScalars ℝ))

/-- Directional differentiability of `t ↦ quadInvariantOp ℏ α γ δ ε t (ψ t)` along any
differentiable curve `ψ : ℝ → 𝓢(ℝ, ℂ)` in the Schwartz space topology. -/
theorem hasDirectionalDerivAt_quadInvariantOp_apply (ℏ : ℝ) {α γ δ ε : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hγ : DifferentiableAt ℝ γ t)
    (hδ : DifferentiableAt ℝ δ t) (hε : DifferentiableAt ℝ ε t)
    {ψ : ℝ → 𝓢(ℝ, ℂ)} {ψ' : 𝓢(ℝ, ℂ)} (hψ : LocallyConvex.HasDirectionalDerivAt ψ ψ' t 1) :
    LocallyConvex.HasDirectionalDerivAt (fun s : ℝ ↦ quadInvariantOp ℏ α γ δ ε s (ψ s))
      (quadInvariantOp ℏ (deriv α) (deriv γ) (deriv δ) (deriv ε) t (ψ t) +
        quadInvariantOp ℏ α γ δ ε t ψ') t 1 := by
  have d1 := hasDirectionalDerivAt_real_smul_clm_curve hα.hasDerivAt hψ ((momOp ℏ).comp (momOp ℏ))
  have d2 := hasDirectionalDerivAt_real_smul_clm_curve hγ.hasDerivAt hψ posOp
  have d3 :=
    hasDirectionalDerivAt_real_smul_clm_curve hδ.hasDerivAt hψ (anticommOp posOp (momOp ℏ))
  have d4 := hasDirectionalDerivAt_real_smul_clm_curve hε.hasDerivAt hψ (posOp.comp posOp)
  have dhalf := (((d1.add d2).add d3).add d4).smul (2⁻¹ : ℝ)
  have hfun : (fun s : ℝ ↦ (2⁻¹ : ℝ) • (((α s : ℂ) • ((momOp ℏ).comp (momOp ℏ)) (ψ s) +
      (γ s : ℂ) • posOp (ψ s)) + (δ s : ℂ) • anticommOp posOp (momOp ℏ) (ψ s) +
      (ε s : ℂ) • (posOp.comp posOp) (ψ s))) =
      fun s : ℝ ↦ quadInvariantOp ℏ α γ δ ε s (ψ s) := by
    ext1 s; simp [quadInvariantOp_def, ← Complex.coe_smul]
  rw [hfun] at dhalf
  convert dhalf using 1
  simp only [quadInvariantOp_def, smul_apply, add_apply, ← Complex.coe_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, ← smul_add]
  congr 1; abel

/-- Directional differentiability of `t ↦ quadInvariantOp ℏ α γ δ ε t ψ` in `𝓢(ℝ, ℂ)` for a
fixed Schwartz state `ψ` (`main.tex:132`). -/
theorem hasDirectionalDerivAt_quadInvariantOp (ℏ : ℝ) {α γ δ ε : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hγ : DifferentiableAt ℝ γ t)
    (hδ : DifferentiableAt ℝ δ t) (hε : DifferentiableAt ℝ ε t) (ψ : 𝓢(ℝ, ℂ)) :
    LocallyConvex.HasDirectionalDerivAt (fun s : ℝ ↦ quadInvariantOp ℏ α γ δ ε s ψ)
      (quadInvariantOp ℏ (deriv α) (deriv γ) (deriv δ) (deriv ε) t ψ) t 1 := by
  have hconst : LocallyConvex.HasDirectionalDerivAt (fun _ : ℝ ↦ ψ) 0 t 1 :=
    (LocallyConvex.hasDirectionalDerivAt_const ψ t 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  simpa using hasDirectionalDerivAt_quadInvariantOp_apply ℏ hα hγ hδ hε hconst

/-- General-`ℏ` Lewis–Riesenfeld invariance equation `(2.4)` (`main.tex:132`):
`∂_t Î(t) + (1 / (i ħ)) [Î(t), Ĥ(t)] = 0`. -/
@[expose] def IsLewisRiesenfeldInvariantHbar (ℏ : ℝ)
    (Iop Iop' H : ℝ → (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))) : Prop :=
  ∀ t : ℝ, Iop' t + (I * (ℏ : ℂ))⁻¹ • commOp (Iop t) (H t) = 0

/-- Definitional unfolding of `IsLewisRiesenfeldInvariantHbar`. -/
theorem isLewisRiesenfeldInvariantHbar_def (ℏ : ℝ) (Iop Iop' H : ℝ → (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))) :
    IsLewisRiesenfeldInvariantHbar ℏ Iop Iop' H =
      (∀ t : ℝ, Iop' t + (I * (ℏ : ℂ))⁻¹ • commOp (Iop t) (H t) = 0) := rfl

/-- Characterization of `IsLewisRiesenfeldInvariantHbar`. -/
@[simp, grind =]
theorem isLewisRiesenfeldInvariantHbar_iff {ℏ : ℝ} {Iop Iop' H : ℝ → (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))} :
    IsLewisRiesenfeldInvariantHbar ℏ Iop Iop' H ↔
      ∀ t : ℝ, Iop' t + (I * (ℏ : ℂ))⁻¹ • commOp (Iop t) (H t) = 0 := Iff.rfl

/-- Lewis–Riesenfeld invariance equation `(2.4)` (`main.tex:132`) in natural units `ℏ = 1`:
`∂_t Î(t) + i⁻¹ [Î(t), Ĥ(t)] = 0`. -/
@[expose] def IsLewisRiesenfeldInvariant (Iop Iop' H : ℝ → (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))) : Prop :=
  ∀ t : ℝ, Iop' t + I⁻¹ • commOp (Iop t) (H t) = 0

/-- Definitional unfolding of `IsLewisRiesenfeldInvariant`. -/
theorem isLewisRiesenfeldInvariant_def (Iop Iop' H : ℝ → (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))) :
    IsLewisRiesenfeldInvariant Iop Iop' H =
      (∀ t : ℝ, Iop' t + I⁻¹ • commOp (Iop t) (H t) = 0) := rfl

/-- Characterization of `IsLewisRiesenfeldInvariant`. -/
@[simp, grind =]
theorem isLewisRiesenfeldInvariant_iff {Iop Iop' H : ℝ → (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))} :
    IsLewisRiesenfeldInvariant Iop Iop' H ↔
      ∀ t : ℝ, Iop' t + I⁻¹ • commOp (Iop t) (H t) = 0 := Iff.rfl

/-- Equivalence between `IsLewisRiesenfeldInvariant` and `IsLewisRiesenfeldInvariantHbar 1`. -/
theorem isLewisRiesenfeldInvariant_iff_hbar_one {Iop Iop' H : ℝ → (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))} :
    IsLewisRiesenfeldInvariant Iop Iop' H ↔ IsLewisRiesenfeldInvariantHbar 1 Iop Iop' H := by
  simp [isLewisRiesenfeldInvariant_iff, isLewisRiesenfeldInvariantHbar_iff]

/-- If `ψ(t)` solves the TDSE `i ψ'(t) = Ĥ(t) ψ(t)` and `Î(t) = quadInvariantOp 1 α γ δ ε t`
satisfies `(2.4)`, then `φ(t) = Î(t) ψ(t)` also solves the TDSE. -/
theorem quadInvariantOp_solves_tdse {H : ℝ → (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))} {α γ δ ε : ℝ → ℝ}
    (hα : Differentiable ℝ α) (hγ : Differentiable ℝ γ) (hδ : Differentiable ℝ δ)
    (hε : Differentiable ℝ ε) {ψ ψ' : ℝ → 𝓢(ℝ, ℂ)}
    (hderiv : ∀ t : ℝ, LocallyConvex.HasDirectionalDerivAt ψ (ψ' t) t 1)
    (htdse : ∀ t : ℝ, I • ψ' t = H t (ψ t))
    (hLR : IsLewisRiesenfeldInvariant (quadInvariantOp 1 α γ δ ε)
      (quadInvariantOp 1 (deriv α) (deriv γ) (deriv δ) (deriv ε)) H) :
    let φ : ℝ → 𝓢(ℝ, ℂ) := fun t ↦ quadInvariantOp 1 α γ δ ε t (ψ t)
    let φ' : ℝ → 𝓢(ℝ, ℂ) := fun t ↦
      quadInvariantOp 1 (deriv α) (deriv γ) (deriv δ) (deriv ε) t (ψ t) +
        quadInvariantOp 1 α γ δ ε t (ψ' t)
    (∀ t : ℝ, LocallyConvex.HasDirectionalDerivAt φ (φ' t) t 1) ∧
      (∀ t : ℝ, I • φ' t = H t (φ t)) := by
  intro φ φ'
  refine ⟨fun t ↦ hasDirectionalDerivAt_quadInvariantOp_apply 1 (hα t) (hγ t) (hδ t) (hε t)
    (hderiv t), fun t ↦ ?_⟩
  have hLRt := congr_arg (fun T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) ↦ T (ψ t)) (hLR t)
  simp only [add_apply, smul_apply, zero_apply, commOp_apply, inv_I] at hLRt
  have hsm := congr_arg (fun u : 𝓢(ℝ, ℂ) ↦ I • u) hLRt
  simp only [smul_add, smul_zero, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul] at hsm
  dsimp only [φ', φ]; rw [smul_add, eq_sub_of_add_eq hsm, ← map_smul, htdse t]; abel

/-- Corollary: `Î(t) ψ(t)` solves `IsTDSESol1D` whenever `ψ` solves the Schwartz TDSE for
`starkHarmonicHamiltonian 1 ω m E` and `Î` satisfies `(2.4)`. -/
theorem isTDSESol1D_quadInvariantOp {ω : ℝ} {m E α γ δ ε : ℝ → ℝ} (hm : ∀ t : ℝ, m t ≠ 0)
    (hα : Differentiable ℝ α) (hγ : Differentiable ℝ γ) (hδ : Differentiable ℝ δ)
    (hε : Differentiable ℝ ε) {ψ ψ' : ℝ → 𝓢(ℝ, ℂ)}
    (hderiv : ∀ t : ℝ, LocallyConvex.HasDirectionalDerivAt ψ (ψ' t) t 1)
    (htdse : ∀ t : ℝ, I • ψ' t = starkHarmonicHamiltonian 1 ω m E t (ψ t))
    (hLR : IsLewisRiesenfeldInvariant (quadInvariantOp 1 α γ δ ε)
      (quadInvariantOp 1 (deriv α) (deriv γ) (deriv δ) (deriv ε))
      (starkHarmonicHamiltonian 1 ω m E)) :
    IsTDSESol1D m (fun x t ↦ 1 / 2 * m t * ω ^ 2 * x ^ 2 + x * E t)
      (fun x t ↦ quadInvariantOp 1 α γ δ ε t (ψ t) x) :=
  have hsol := quadInvariantOp_solves_tdse hα hγ hδ hε hderiv htdse hLR
  isTDSESol1D_of_schwartz hm hsol.1 hsol.2

section ExpectationConservation

open scoped InnerProductSpace

private theorem hasDerivAt_toLp_of_hasDirectionalDerivAt {φ : ℝ → 𝓢(ℝ, ℂ)} {φ' : 𝓢(ℝ, ℂ)}
    {t : ℝ} (hφ : LocallyConvex.HasDirectionalDerivAt φ φ' t 1) :
    HasDerivAt (fun s : ℝ ↦ (φ s).toLp 2) (φ'.toLp 2) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa [LocallyConvex.hasDirectionalDerivAt_def, SchwartzMap.toLpCLM_apply] using
    hφ.clm_comp (SchwartzMap.toLpCLM ℝ ℂ 2 volume)

/-- **Expectation-value conservation**: for any `L^2`-symmetric Hamiltonian `Ĥ(t)` and TDSE
solution `ψ(t)` in `𝓢(ℝ, ℂ)`, a Lewis–Riesenfeld quadratic invariant `(2.4)` has zero
derivative of its `L^2` expectation value `⟪ψ(t), Î(t) ψ(t)⟫_ℂ`. -/
theorem hasDerivAt_l2Inner_quadInvariantOp {H : ℝ → (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))}
    (hH_symm : ∀ t : ℝ, ∀ f g : 𝓢(ℝ, ℂ),
      ⟪(H t f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (H t g).toLp 2⟫_ℂ)
    {α γ δ ε : ℝ → ℝ} (hα : Differentiable ℝ α) (hγ : Differentiable ℝ γ)
    (hδ : Differentiable ℝ δ) (hε : Differentiable ℝ ε) {ψ ψ' : ℝ → 𝓢(ℝ, ℂ)}
    (hderiv : ∀ t : ℝ, LocallyConvex.HasDirectionalDerivAt ψ (ψ' t) t 1)
    (htdse : ∀ t : ℝ, I • ψ' t = H t (ψ t))
    (hLR : IsLewisRiesenfeldInvariant (quadInvariantOp 1 α γ δ ε)
      (quadInvariantOp 1 (deriv α) (deriv γ) (deriv δ) (deriv ε)) H) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ⟪(ψ s).toLp 2, (quadInvariantOp 1 α γ δ ε s (ψ s)).toLp 2⟫_ℂ) 0 t := by
  have h1 := hasDerivAt_toLp_of_hasDirectionalDerivAt (hderiv t)
  have h2 := hasDerivAt_toLp_of_hasDirectionalDerivAt
    (hasDirectionalDerivAt_quadInvariantOp_apply 1 (hα t) (hγ t) (hδ t) (hε t) (hderiv t))
  refine (h1.inner ℂ h2).congr_deriv ?_
  let Iop := quadInvariantOp 1 α γ δ ε t
  let Iop' := quadInvariantOp 1 (deriv α) (deriv γ) (deriv δ) (deriv ε) t
  have hψ' : ψ' t = (-I) • H t (ψ t) := by
    simpa only [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] using
      congr_arg (fun u : 𝓢(ℝ, ℂ) ↦ (-I) • u) (htdse t)
  have hLRt := congr_arg (fun T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) ↦ T (ψ t)) (hLR t)
  simp only [add_apply, smul_apply, zero_apply, commOp_apply, inv_I] at hLRt
  have hI' : Iop' (ψ t) = I • (Iop (H t (ψ t)) - H t (Iop (ψ t))) := by
    dsimp only [Iop', Iop]; rw [eq_neg_of_add_eq_zero_left hLRt, neg_smul, neg_neg, smul_sub]
  change ⟪(ψ t).toLp 2, (Iop' (ψ t) + Iop (ψ' t)).toLp 2⟫_ℂ +
      ⟪(ψ' t).toLp 2, (Iop (ψ t)).toLp 2⟫_ℂ = 0
  rw [toLp_add, hI', hψ', map_smul, toLp_smul, toLp_sub, toLp_smul, toLp_smul, inner_add_right,
    inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_left, map_neg, Complex.conj_I,
    neg_neg, hH_symm t (ψ t) (Iop (ψ t))]
  ring

/-- Derivative form of expectation-value conservation for `quadInvariantOp`. -/
theorem deriv_l2Inner_quadInvariantOp_eq_zero {H : ℝ → (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))}
    (hH_symm : ∀ t : ℝ, ∀ f g : 𝓢(ℝ, ℂ),
      ⟪(H t f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (H t g).toLp 2⟫_ℂ)
    {α γ δ ε : ℝ → ℝ} (hα : Differentiable ℝ α) (hγ : Differentiable ℝ γ)
    (hδ : Differentiable ℝ δ) (hε : Differentiable ℝ ε) {ψ ψ' : ℝ → 𝓢(ℝ, ℂ)}
    (hderiv : ∀ t : ℝ, LocallyConvex.HasDirectionalDerivAt ψ (ψ' t) t 1)
    (htdse : ∀ t : ℝ, I • ψ' t = H t (ψ t))
    (hLR : IsLewisRiesenfeldInvariant (quadInvariantOp 1 α γ δ ε)
      (quadInvariantOp 1 (deriv α) (deriv γ) (deriv δ) (deriv ε)) H) (t : ℝ) :
    deriv (fun s : ℝ ↦ ⟪(ψ s).toLp 2, (quadInvariantOp 1 α γ δ ε s (ψ s)).toLp 2⟫_ℂ) t = 0 :=
  (hasDerivAt_l2Inner_quadInvariantOp hH_symm hα hγ hδ hε hderiv htdse hLR t).deriv

/-- Time-independence of the `L^2` expectation value `⟪ψ(t), Î(t) ψ(t)⟫_ℂ`. -/
theorem l2Inner_quadInvariantOp_const {H : ℝ → (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))}
    (hH_symm : ∀ t : ℝ, ∀ f g : 𝓢(ℝ, ℂ),
      ⟪(H t f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (H t g).toLp 2⟫_ℂ)
    {α γ δ ε : ℝ → ℝ} (hα : Differentiable ℝ α) (hγ : Differentiable ℝ γ)
    (hδ : Differentiable ℝ δ) (hε : Differentiable ℝ ε) {ψ ψ' : ℝ → 𝓢(ℝ, ℂ)}
    (hderiv : ∀ t : ℝ, LocallyConvex.HasDirectionalDerivAt ψ (ψ' t) t 1)
    (htdse : ∀ t : ℝ, I • ψ' t = H t (ψ t))
    (hLR : IsLewisRiesenfeldInvariant (quadInvariantOp 1 α γ δ ε)
      (quadInvariantOp 1 (deriv α) (deriv γ) (deriv δ) (deriv ε)) H) (t t₀ : ℝ) :
    ⟪(ψ t).toLp 2, (quadInvariantOp 1 α γ δ ε t (ψ t)).toLp 2⟫_ℂ =
      ⟪(ψ t₀).toLp 2, (quadInvariantOp 1 α γ δ ε t₀ (ψ t₀)).toLp 2⟫_ℂ :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_l2Inner_quadInvariantOp hH_symm hα hγ hδ hε hderiv htdse hLR
      s).differentiableAt)
    (deriv_l2Inner_quadInvariantOp_eq_zero hH_symm hα hγ hδ hε hderiv htdse hLR) t t₀

end ExpectationConservation

/-! ### 4. Exact Commutator `(2.7)` and Constraint Equivalence `(2.8)`–`(2.12)` -/

section CommutatorAlgebra

section
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

private theorem commOp_add_left (A B C : E →L[ℂ] E) :
    commOp (A + B) C = commOp A C + commOp B C := by
  ext v; simp only [commOp_apply, add_apply, map_add]; abel

private theorem commOp_add_right (A B C : E →L[ℂ] E) :
    commOp A (B + C) = commOp A B + commOp A C := by
  ext v; simp only [commOp_apply, add_apply, map_add]; abel

private theorem commOp_smul_left [ContinuousConstSMul ℂ E] (c : ℂ) (A B : E →L[ℂ] E) :
    commOp (c • A) B = c • commOp A B := by
  ext v; simp only [commOp_apply, smul_apply, map_smul, smul_sub]

private theorem commOp_smul_right [ContinuousConstSMul ℂ E] (c : ℂ) (A B : E →L[ℂ] E) :
    commOp A (c • B) = c • commOp A B := by
  ext v; simp only [commOp_apply, smul_apply, map_smul, smul_sub]

private theorem commOp_self (A : E →L[ℂ] E) : commOp A A = 0 := by ext v; simp [commOp_apply]

private theorem commOp_comp_self_left (A : E →L[ℂ] E) : commOp (A.comp A) A = 0 := by
  ext v; simp [commOp_apply]

private theorem commOp_comp_self_right (A : E →L[ℂ] E) : commOp A (A.comp A) = 0 := by
  ext v; simp [commOp_apply]

private theorem commOp_anticomm (A B : E →L[ℂ] E) : commOp A B = -commOp B A := by
  ext v; simp only [commOp_apply, neg_apply]; abel

private theorem commOp_comp_left (A B C : E →L[ℂ] E) :
    commOp (A.comp B) C = A.comp (commOp B C) + (commOp A C).comp B := by
  ext v; simp only [commOp_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]; abel

private theorem commOp_comp_right (A B C : E →L[ℂ] E) :
    commOp A (B.comp C) = (commOp A B).comp C + B.comp (commOp A C) := by
  ext v; simp only [commOp_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]; abel

end

private theorem commOp_momOp_posOp (ℏ : ℝ) :
    commOp (momOp ℏ) posOp = (-I * (ℏ : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  rw [commOp_anticomm, commOp_posOp_momOp]; ext ψ x; simp

private theorem commOp_posOp_momOp_sq (ℏ : ℝ) :
    commOp posOp ((momOp ℏ).comp (momOp ℏ)) = (2 * I * (ℏ : ℂ)) • momOp ℏ := by
  rw [commOp_comp_right, commOp_posOp_momOp]; ext ψ x; simp; ring

private theorem commOp_momOp_sq_posOp (ℏ : ℝ) :
    commOp ((momOp ℏ).comp (momOp ℏ)) posOp = (-2 * I * (ℏ : ℂ)) • momOp ℏ := by
  rw [commOp_anticomm, commOp_posOp_momOp_sq]; ext ψ x; simp

private theorem commOp_momOp_posOp_sq (ℏ : ℝ) :
    commOp (momOp ℏ) (posOp.comp posOp) = (-2 * I * (ℏ : ℂ)) • posOp := by
  rw [commOp_comp_right, commOp_momOp_posOp]; ext ψ x; simp; ring

private theorem commOp_posOp_sq_momOp_sq (ℏ : ℝ) :
    commOp (posOp.comp posOp) ((momOp ℏ).comp (momOp ℏ)) =
      (4 * I * (ℏ : ℂ)) • posOp.comp (momOp ℏ) +
        (2 * (ℏ : ℂ) ^ 2) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  rw [commOp_comp_left, commOp_posOp_momOp_sq]; ext ψ x
  have hp := congr_arg (fun T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) ↦ T ψ x) (commOp_posOp_momOp ℏ)
  simp only [commOp_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at hp ⊢
  linear_combination -(2 * I * (ℏ : ℂ)) * hp - (2 * (ℏ : ℂ) ^ 2 * ψ x) * Complex.I_sq

private theorem commOp_momOp_sq_posOp_sq (ℏ : ℝ) :
    commOp ((momOp ℏ).comp (momOp ℏ)) (posOp.comp posOp) =
      (-2 * I * (ℏ : ℂ)) • ((2 : ℂ) • posOp.comp (momOp ℏ)) -
        (2 * (ℏ : ℂ) ^ 2) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  rw [commOp_anticomm, commOp_posOp_sq_momOp_sq]; ext ψ x; simp; ring

private theorem commOp_anticomm_posOp_momOp_momOp_sq (ℏ : ℝ) :
    commOp (anticommOp posOp (momOp ℏ)) ((momOp ℏ).comp (momOp ℏ)) =
      (4 * I * (ℏ : ℂ)) • (momOp ℏ).comp (momOp ℏ) := by
  rw [anticommOp_def, commOp_add_left, commOp_comp_left, commOp_comp_left, commOp_comp_self_right,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add,
    commOp_posOp_momOp_sq]
  ext ψ x; simp; ring

private theorem commOp_anticomm_posOp_momOp_posOp_sq (ℏ : ℝ) :
    commOp (anticommOp posOp (momOp ℏ)) (posOp.comp posOp) =
      (-4 * I * (ℏ : ℂ)) • posOp.comp posOp := by
  rw [anticommOp_def, commOp_add_left, commOp_comp_left, commOp_comp_left, commOp_comp_self_right,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add,
    commOp_momOp_posOp_sq]
  ext ψ x; simp; ring

private theorem commOp_anticomm_posOp_momOp_posOp (ℏ : ℝ) :
    commOp (anticommOp posOp (momOp ℏ)) posOp = (-2 * I * (ℏ : ℂ)) • posOp := by
  rw [anticommOp_def, commOp_add_left, commOp_comp_left, commOp_comp_left, commOp_self,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add,
    commOp_momOp_posOp]
  ext ψ x; simp; ring

end CommutatorAlgebra

/-- **Exact commutator `(2.7)`** (`main.tex:151-154`) for arbitrary `ℏ : ℝ` on `𝓢(ℝ, ℂ)`:
`[Î(t), Ĥ(t)]` expanded directly in terms of `{1, x̂, p̂, x̂², x̂ p̂, p̂²}`. -/
theorem commOp_quadInvariantOp_starkHarmonicHamiltonian
    (ℏ ω : ℝ) (m E α γ δ ε : ℝ → ℝ) (t : ℝ) :
    commOp (quadInvariantOp ℏ α γ δ ε t) (starkHarmonicHamiltonian ℏ ω m E t) =
      (2⁻¹ : ℂ) •
        (((α t * m t : ℝ) : ℂ) •
          ((-(ℏ : ℂ) ^ 2 * (ω : ℂ) ^ 2) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) -
            (2 * I * (ℏ : ℂ) * (ω : ℂ) ^ 2) • posOp.comp (momOp ℏ)) +
        ((α t * E t : ℝ) : ℂ) • ((-2 * I * (ℏ : ℂ)) • momOp ℏ) +
        ((γ t / (2 * m t) : ℝ) : ℂ) • ((2 * I * (ℏ : ℂ)) • momOp ℏ) +
        ((δ t / (2 * m t) : ℝ) : ℂ) • ((4 * I * (ℏ : ℂ)) • (momOp ℏ).comp (momOp ℏ)) +
        ((δ t * m t : ℝ) : ℂ) • ((-2 * I * (ℏ : ℂ) * (ω : ℂ) ^ 2) • posOp.comp posOp) +
        ((δ t * E t : ℝ) : ℂ) • ((-2 * I * (ℏ : ℂ)) • posOp) +
        ((ε t / (2 * m t) : ℝ) : ℂ) •
          ((4 * I * (ℏ : ℂ)) • posOp.comp (momOp ℏ) +
            (2 * (ℏ : ℂ) ^ 2) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) := by
  rw [quadInvariantOp_def, starkHarmonicHamiltonian_def]
  simp only [commOp_smul_left, commOp_add_left, commOp_add_right, commOp_smul_right, commOp_self,
    commOp_comp_self_left, commOp_comp_self_right, smul_zero, add_zero, zero_add,
    commOp_momOp_sq_posOp_sq, commOp_momOp_sq_posOp, commOp_posOp_momOp_sq,
    commOp_anticomm_posOp_momOp_momOp_sq, commOp_anticomm_posOp_momOp_posOp_sq,
    commOp_anticomm_posOp_momOp_posOp, commOp_posOp_sq_momOp_sq]
  ext ψ x; simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]; push_cast; ring

private theorem two_mul_posOp_comp_momOp (ℏ : ℝ) :
    (2 : ℂ) • posOp.comp (momOp ℏ) =
      anticommOp posOp (momOp ℏ) + (I * (ℏ : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  have h := commOp_posOp_momOp ℏ
  rw [commOp_def] at h; rw [anticommOp_def]; ext ψ x
  have hp := congr_arg (fun T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) ↦ T ψ x) h
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, add_apply, smul_eq_mul] at hp ⊢
  linear_combination hp

/-- Reduced form of `(2.7)` in the anticommutator basis `{1, x̂, p̂, x̂², {x̂, p̂}, p̂²}` using
`2 x̂ p̂ = {x̂, p̂} + i ħ`, cancelling the `±ħ^2` scalar terms identically. -/
theorem commOp_quadInvariantOp_starkHarmonicHamiltonian_anticomm
    (ℏ ω : ℝ) (m E α γ δ ε : ℝ → ℝ) (t : ℝ) :
    commOp (quadInvariantOp ℏ α γ δ ε t) (starkHarmonicHamiltonian ℏ ω m E t) =
      (I * (ℏ : ℂ)) •
        ((2⁻¹ : ℂ) •
          (((2 * δ t / m t : ℝ) : ℂ) • (momOp ℏ).comp (momOp ℏ) +
            ((-2 * δ t * E t : ℝ) : ℂ) • posOp +
            ((ε t / m t - α t * m t * ω ^ 2 : ℝ) : ℂ) • anticommOp posOp (momOp ℏ) +
            ((-2 * δ t * m t * ω ^ 2 : ℝ) : ℂ) • posOp.comp posOp +
            ((γ t / m t - 2 * α t * E t : ℝ) : ℂ) • momOp ℏ)) := by
  rw [commOp_quadInvariantOp_starkHarmonicHamiltonian]
  have hxp : posOp.comp (momOp ℏ) =
      (2⁻¹ : ℂ) • (anticommOp posOp (momOp ℏ) +
        (I * (ℏ : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) := by
    rw [← two_mul_posOp_comp_momOp ℏ, smul_smul]; norm_num
  rw [hxp]; ext ψ x
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Equivalence between the general-`ℏ` Lewis–Riesenfeld invariance equation `(2.4)` and the
coefficient ODE/algebraic constraint system `IsInvariantCoeffs` `(2.8)`–`(2.12)`
(`main.tex:157-166`), proved via `linearIndependent_quadBasisOps`. -/
theorem lewisRiesenfeld_quadInvariantHbar_iff_constraints {ℏ ω : ℝ} (hℏ : ℏ ≠ 0)
    {m E α γ δ ε : ℝ → ℝ} (hm : ∀ t : ℝ, m t ≠ 0) (hα : Differentiable ℝ α)
    (hγ : Differentiable ℝ γ) (hδ : Differentiable ℝ δ) (hε : Differentiable ℝ ε) :
    IsLewisRiesenfeldInvariantHbar ℏ (quadInvariantOp ℏ α γ δ ε)
        (quadInvariantOp ℏ (deriv α) (deriv γ) (deriv δ) (deriv ε))
        (starkHarmonicHamiltonian ℏ ω m E) ↔ IsInvariantCoeffs ω m E α γ δ ε := by
  have hIhbar : I * (ℏ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hℏ)
  have hdecomp : ∀ t : ℝ,
      quadInvariantOp ℏ (deriv α) (deriv γ) (deriv δ) (deriv ε) t + (I * (ℏ : ℂ))⁻¹ •
          commOp (quadInvariantOp ℏ α γ δ ε t) (starkHarmonicHamiltonian ℏ ω m E t) =
        ∑ i : Fin 6,
          ![(0 : ℂ), ((2⁻¹ * (deriv γ t - 2 * δ t * E t) : ℝ) : ℂ),
            ((2⁻¹ * (γ t / m t - 2 * α t * E t) : ℝ) : ℂ),
            ((2⁻¹ * (deriv ε t - 2 * δ t * m t * ω ^ 2) : ℝ) : ℂ),
            ((2⁻¹ * (deriv δ t + ε t / m t - α t * m t * ω ^ 2) : ℝ) : ℂ),
            ((2⁻¹ * (deriv α t + 2 * δ t / m t) : ℝ) : ℂ)] i •
          ![ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ), posOp, momOp ℏ, posOp.comp posOp,
            anticommOp posOp (momOp ℏ), (momOp ℏ).comp (momOp ℏ)] i := fun t ↦ by
    rw [commOp_quadInvariantOp_starkHarmonicHamiltonian_anticomm, smul_smul,
      inv_mul_cancel₀ hIhbar, one_smul, quadInvariantOp_def]
    simp only [Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_smul, zero_add]
    ext ψ x; simp only [add_apply, smul_apply, smul_eq_mul]; push_cast; ring
  rw [isLewisRiesenfeldInvariantHbar_iff, isInvariantCoeffs_iff]
  refine ⟨fun hLR t ↦ ?_, fun hcoeff t ↦ ?_⟩
  · have hc := (Fintype.linearIndependent_iff.mp (linearIndependent_quadBasisOps hℏ)) _
      ((hdecomp t).symm.trans (hLR t))
    have hkill : ∀ r : ℝ, ((2⁻¹ * r : ℝ) : ℂ) = 0 → r = 0 := fun r hr ↦ by
      simpa [Complex.ofReal_eq_zero] using hr
    refine ⟨hm t, hα t, hδ t, hε t, hγ t,
      by rw [eq_neg_of_add_eq_zero_left (hkill _ (hc 5))]; ring,
      by linarith [hkill _ (hc 4)], by linarith [hkill _ (hc 3)],
      by linarith [hkill _ (hc 1)], ?_⟩
    rw [← div_mul_cancel₀ (γ t) (hm t), sub_eq_zero.mp (hkill _ (hc 2))]; ring
  · rcases hcoeff t with ⟨hmt, -, -, -, -, h28, h29, h30, h31, h32⟩
    rw [hdecomp t]
    simp only [Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hgm : γ t / m t - 2 * α t * E t = 0 := by rw [h32]; field_simp [hmt]; ring
    simp [(by rw [h31]; ring : deriv γ t - 2 * δ t * E t = 0), hgm,
      (by rw [h30]; ring : deriv ε t - 2 * δ t * m t * ω ^ 2 = 0),
      (by rw [h29]; ring : deriv δ t + ε t / m t - α t * m t * ω ^ 2 = 0),
      (by rw [h28]; ring : deriv α t + 2 * δ t / m t = 0)]

/-- **Constraint equivalence (`ℏ = 1`)**: Eq. `(2.4)` holds for `Î = quadInvariantOp 1 α γ δ ε`
and `Ĥ = starkHarmonicHamiltonian 1 ω m E` iff `IsInvariantCoeffs ω m E α γ δ ε` holds
(`(2.8)`–`(2.12)`). -/
theorem lewisRiesenfeld_quadInvariant_iff_constraints {ω : ℝ} {m E α γ δ ε : ℝ → ℝ}
    (hm : ∀ t : ℝ, m t ≠ 0) (hα : Differentiable ℝ α) (hγ : Differentiable ℝ γ)
    (hδ : Differentiable ℝ δ) (hε : Differentiable ℝ ε) :
    IsLewisRiesenfeldInvariant (quadInvariantOp 1 α γ δ ε)
        (quadInvariantOp 1 (deriv α) (deriv γ) (deriv δ) (deriv ε))
        (starkHarmonicHamiltonian 1 ω m E) ↔ IsInvariantCoeffs ω m E α γ δ ε :=
  isLewisRiesenfeldInvariant_iff_hbar_one.trans
    (lewisRiesenfeld_quadInvariantHbar_iff_constraints one_ne_zero hm hα hγ hδ hε)

/-- Constant-mass specialization (`main.tex:172`) of `(2.8)`–`(2.12)` for `m(t) = m₀`. -/
theorem isInvariantCoeffs_const_mass_iff {ω m₀ : ℝ} {E α γ δ ε : ℝ → ℝ} :
    IsInvariantCoeffs ω (fun _ ↦ m₀) E α γ δ ε ↔
      m₀ ≠ 0 ∧ ∀ t : ℝ, DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ δ t ∧
        DifferentiableAt ℝ ε t ∧ DifferentiableAt ℝ γ t ∧
        deriv α t = -2 * δ t / m₀ ∧ deriv δ t = α t * m₀ * ω ^ 2 - ε t / m₀ ∧
        deriv ε t = 2 * δ t * m₀ * ω ^ 2 ∧ deriv γ t = 2 * δ t * E t ∧
        γ t = 2 * m₀ * α t * E t := by
  rw [isInvariantCoeffs_iff]
  exact ⟨fun h ↦ ⟨(h 0).1, fun t ↦ (h t).2⟩, fun ⟨hm₀, h⟩ t ↦ ⟨hm₀, h t⟩⟩

/-- Unit-mass (`m(t) = 1`) Fring–Tenney specialization (`main.tex:172`) of `(2.8)`–`(2.12)`. -/
theorem isInvariantCoeffs_unit_mass_iff {ω : ℝ} {E α γ δ ε : ℝ → ℝ} :
    IsInvariantCoeffs ω (fun _ ↦ 1) E α γ δ ε ↔
      ∀ t : ℝ, DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ δ t ∧
        DifferentiableAt ℝ ε t ∧ DifferentiableAt ℝ γ t ∧
        deriv α t = -2 * δ t ∧ deriv δ t = α t * ω ^ 2 - ε t ∧
        deriv ε t = 2 * δ t * ω ^ 2 ∧ deriv γ t = 2 * δ t * E t ∧ γ t = 2 * α t * E t := by
  rw [isInvariantCoeffs_const_mass_iff]; simp [one_ne_zero]

/-! ### 5. Closed-Form Electric Field `(2.13)` -/

/-- **Closed-form electric field `(2.13)`** (`main.tex:170`): from `IsInvariantCoeffs` with
differentiable `m` and nonvanishing `α`,
`E(t) = (m(t₀) E(t₀) / m(t)) exp (∫ s in t₀..t, 3 δ(s) / (α(s) m(s)))`. -/
theorem electricField_eq_closed_form {ω : ℝ} {m E α γ δ ε : ℝ → ℝ}
    (hcoeff : IsInvariantCoeffs ω m E α γ δ ε) (hm_diff : Differentiable ℝ m)
    (hα_ne : ∀ t : ℝ, α t ≠ 0) (t t₀ : ℝ) :
    E t = (m t₀ * E t₀ / m t) * Real.exp (∫ s in t₀..t, 3 * δ s / (α s * m s)) := by
  let Q : ℝ → ℝ := fun s ↦ 3 * δ s / (α s * m s)
  let F : ℝ → ℝ := fun s ↦ γ s / (2 * α s)
  have hα_d : Differentiable ℝ α := fun s ↦ (hcoeff s).2.1
  have hδ_d : Differentiable ℝ δ := fun s ↦ (hcoeff s).2.2.1
  have hγ_d : Differentiable ℝ γ := fun s ↦ (hcoeff s).2.2.2.2.1
  have hQc : Continuous Q := (continuous_const.mul hδ_d.continuous).div
    (hα_d.continuous.mul hm_diff.continuous) fun s ↦ mul_ne_zero (hα_ne s) (hcoeff s).1
  have hFE : ∀ s : ℝ, F s = m s * E s := fun s ↦ by
    have h32 := (hcoeff s).2.2.2.2.2.2.2.2.2
    dsimp only [F]; rw [h32]; have ha := hα_ne s; field_simp [ha]
  have hFd : ∀ s : ℝ, HasDerivAt F (Q s * F s) s := fun s ↦ by
    rcases hcoeff s with ⟨hms, _, _, _, _, h28, _, _, h31, h32⟩
    refine ((hγ_d s).hasDerivAt.div ((hα_d s).hasDerivAt.const_mul (2 : ℝ))
      (mul_ne_zero two_ne_zero (hα_ne s))).congr_deriv ?_
    rw [h31, h28, h32, hFE s]; dsimp only [Q]; have ha := hα_ne s; field_simp [ha, hms]; ring
  let G : ℝ → ℝ := fun s ↦ F s * Real.exp (-∫ u in t₀..s, Q u)
  have hGd : ∀ s : ℝ, HasDerivAt G 0 s := fun s ↦ by
    have hint := intervalIntegral.integral_hasDerivAt_right (hQc.intervalIntegrable t₀ s)
      (hQc.stronglyMeasurableAtFilter _ _) hQc.continuousAt
    refine ((hFd s).mul (hint.neg).exp).congr_deriv ?_; ring
  have hGc := is_const_of_deriv_eq_zero (fun s ↦ (hGd s).differentiableAt)
    (fun s ↦ (hGd s).deriv) t t₀
  dsimp only [G] at hGc
  rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hGc
  have hFt : F t = F t₀ * Real.exp (∫ u in t₀..t, Q u) := by
    rw [← hGc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hFE t, hFE t₀] at hFt; have hmt := (hcoeff t).1
  calc E t = (m t * E t) / m t := by field_simp [hmt]
    _ = (m t₀ * E t₀ / m t) * Real.exp (∫ u in t₀..t, Q u) := by rw [hFt]; ring

/-- **Converse of `(2.13)`**: if `(m, α, δ, ε)` satisfy `(2.8)`–`(2.10)` with `m t ≠ 0`,
`α t ≠ 0`, differentiable `m`, and `E`, `γ` are defined by `(2.13)` and `(2.12)`, then the full
constraint system `IsInvariantCoeffs ω m E α γ δ ε` holds. -/
theorem isInvariantCoeffs_of_electricField {ω C t₀ : ℝ} {m E α γ δ ε : ℝ → ℝ}
    (hm_ne : ∀ t : ℝ, m t ≠ 0) (hm_diff : Differentiable ℝ m) (hα_ne : ∀ t : ℝ, α t ≠ 0)
    (hα_diff : Differentiable ℝ α) (hδ_diff : Differentiable ℝ δ) (hε_diff : Differentiable ℝ ε)
    (h28 : ∀ t : ℝ, deriv α t = -2 * δ t / m t)
    (h29 : ∀ t : ℝ, deriv δ t = α t * m t * ω ^ 2 - ε t / m t)
    (h30 : ∀ t : ℝ, deriv ε t = 2 * δ t * m t * ω ^ 2)
    (hE : ∀ t : ℝ, E t = (C / m t) * Real.exp (∫ s in t₀..t, 3 * δ s / (α s * m s)))
    (hγ : ∀ t : ℝ, γ t = 2 * m t * α t * E t) : IsInvariantCoeffs ω m E α γ δ ε := by
  let Q : ℝ → ℝ := fun s ↦ 3 * δ s / (α s * m s)
  have hQc : Continuous Q := (continuous_const.mul hδ_diff.continuous).div
    (hα_diff.continuous.mul hm_diff.continuous) fun s ↦ mul_ne_zero (hα_ne s) (hm_ne s)
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (2 * δ t * E t) t := fun t ↦ by
    have hint := intervalIntegral.integral_hasDerivAt_right (hQc.intervalIntegrable t₀ t)
      (hQc.stronglyMeasurableAtFilter _ _) hQc.continuousAt
    have hmul := ((hα_diff t).hasDerivAt.const_mul (2 * C)).mul hint.exp
    have hfun : ((fun y ↦ 2 * C * α y) * fun r ↦ Real.exp (∫ u in t₀..r, Q u)) = γ := by
      ext s; simp only [Pi.mul_apply, hγ s, hE s]; have hms := hm_ne s
      dsimp only [Q]; field_simp [hms]
    rw [hfun] at hmul; refine hmul.congr_deriv ?_
    rw [h28 t, hE t]; dsimp only [Q]; have ha := hα_ne t; have hmt := hm_ne t
    field_simp [ha, hmt]; ring
  exact fun t ↦ ⟨hm_ne t, hα_diff t, hδ_diff t, hε_diff t, (hγ_d t).differentiableAt,
    h28 t, h29 t, h30 t, (hγ_d t).deriv, hγ t⟩

end Papers.arxiv_2103_10662
