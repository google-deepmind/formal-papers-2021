module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Integrable time-dependent central potentials", arXiv:2111.08624 (v2),
   https://arxiv.org/abs/2111.08624, DOI: https://doi.org/10.1016/j.physleta.2021.127825.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08624.Reduction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Lewis–Leach One-Dimensional Invariants and Leach 1985 Hierarchy

Formalization of the background classifications surveyed in Section 1 (`sec.intro`, `NP.7`–`NP.9`,
`NP.3`, `NP.11`–`NP.14`) of `arXiv:2111.08624v2`:

1. Lewis–Leach 1D time-dependent potentials (`lewisLeachPotential`, `lewisLeachErmakovPotential`)
   and their conserved QFIs (`lewisLeachQfi`, `lewisLeachErmakovQfi`), linked via the Ermakov
   auxiliary system (`IsErmakovPair`).
2. Leach 1985 Cases I, II, III (`leachCaseIPotential`, `leachCaseIIPotential`,
   `leachCaseIIIPotential`) and the proof that Cases I and II are subcases of Case III.
3. Non-autonomous conservation witness (`lewisLeach_nonautonomous_witness`) and compiling errata
   counterexamples (`np11_literal_not_conserved`, `np3_np12_pointwise_offset_witness`).

## Main declarations

* Lewis–Leach invariants: `lewisLeachPotential`, `deriv_lewisLeachPotential`, `lewisLeachQfi`,
  `lewisLeachQfi_const_along_solution`, `IsErmakovPair`, `lewisLeachErmakovPotential`,
  `lewisLeachErmakovQfi`, `lewisLeachErmakovPotential_eq`,
  `lewisLeachErmakovQfi_eq_lewisLeachQfi`, `lewisLeachErmakovQfi_const_along_solution`.
* Leach 1985 hierarchy: `leachCaseIPotential`, `leachCaseIIPotential`, `leachCaseIIIPotential`,
  `leachCaseI_lambda1_eq_caseIII`, `leachCaseI_lambda2_eq_caseIII`, `leachCaseII_eq_caseIII`.
* Witnesses & counterexamples: `lewisLeach_nonautonomous_witness`, `np11_literal_not_conserved`,
  `np3_np12_pointwise_offset_witness`.

## Source correspondence

* `NP.7`–`NP.9`: `leachCaseIPotential`, `leachCaseIIPotential`, `leachCaseIIIPotential`,
  `leachCaseI_lambda1_eq_caseIII`, `leachCaseI_lambda2_eq_caseIII`, `leachCaseII_eq_caseIII`.
* `NP.3`, `NP.11`–`NP.14`: `lewisLeachPotential`, `lewisLeachQfi`, `IsErmakovPair`,
  `lewisLeachErmakovPotential`, `lewisLeachErmakovQfi`, `lewisLeachErmakovPotential_eq`,
  `lewisLeachErmakovQfi_eq_lewisLeachQfi`, `lewisLeachErmakovQfi_const_along_solution`.

## Formalization Notes

* **Velocity typo (`NP.11`, `NP.14`)**: printed formulas write
  $\rho(\dot{\rho} - \dot{\alpha}) - \dot{\rho}(q - \alpha)$ instead of
  $\rho(\dot{q} - \dot{\alpha}) - \dot{\rho}(q - \alpha)$, which is $\dot{q}$-independent and not
  conserved (`np11_literal_not_conserved`). `lewisLeachQfi` and `lewisLeachErmakovQfi` use
  $v = \dot{q}$.
* **Time-only gauge offset (`NP.3`, `NP.12`)**: under `IsErmakovPair` and
  $\widetilde{G}(u) = G(u) - \frac{k}{2} u^2$, `NP.12` equals `lewisLeachPotential` minus
  $k \alpha(t)^2 / (2 \rho(t)^4)$ (`lewisLeachErmakovPotential_eq`,
  `np3_np12_pointwise_offset_witness`); both have identical spatial derivatives.
-/

@[expose] public section

noncomputable section

open Filter Finset Topology

namespace Papers.arxiv_2111_08624

/-! ### 1. Lewis–Leach 1D Invariants (`NP.3`, `NP.11`–`NP.14`) -/

section LewisLeach

/-- Lewis–Leach 1D integrable potential. -/
def lewisLeachPotential (ρ α G : ℝ → ℝ) (t q : ℝ) : ℝ :=
  -(deriv^[2] ρ t / (2 * ρ t)) * q ^ 2 +
    (α t * (deriv^[2] ρ t / ρ t) - deriv^[2] α t) * q +
    (1 / (ρ t) ^ 2) * G ((q - α t) / ρ t)
theorem lewisLeachPotential_def (ρ α G : ℝ → ℝ) (t q : ℝ) :
    lewisLeachPotential ρ α G t q =
      -(deriv^[2] ρ t / (2 * ρ t)) * q ^ 2 +
        (α t * (deriv^[2] ρ t / ρ t) - deriv^[2] α t) * q +
        (1 / (ρ t) ^ 2) * G ((q - α t) / ρ t) := rfl

/-- Spatial derivative of `lewisLeachPotential` (`ρ t ≠ 0`, `G` differentiable). -/
theorem deriv_lewisLeachPotential {ρ α G : ℝ → ℝ} {t q : ℝ} (hρ : ρ t ≠ 0)
    (hG : DifferentiableAt ℝ G ((q - α t) / ρ t)) :
    deriv (lewisLeachPotential ρ α G t) q =
      -(deriv^[2] ρ t / ρ t) * (q - α t) - deriv^[2] α t +
        deriv G ((q - α t) / ρ t) / (ρ t) ^ 3 := by
  have hq2 : HasDerivAt (fun x : ℝ ↦ -(deriv^[2] ρ t / (2 * ρ t)) * x ^ 2)
      (-(deriv^[2] ρ t / ρ t) * q) q := by
    refine (((hasDerivAt_id' q).fun_pow 2).const_mul (-(deriv^[2] ρ t / (2 * ρ t)))).congr_deriv ?_
    field_simp [hρ]; ring
  have hq1 := (hasDerivAt_id' q).const_mul (α t * (deriv^[2] ρ t / ρ t) - deriv^[2] α t)
  have hu := ((hasDerivAt_id' q).sub_const (α t)).div_const (ρ t)
  have hGq : HasDerivAt (fun x : ℝ ↦ (1 / (ρ t) ^ 2) * G ((x - α t) / ρ t))
      (deriv G ((q - α t) / ρ t) / (ρ t) ^ 3) q := by
    refine ((hG.hasDerivAt.comp q hu).const_mul (1 / (ρ t) ^ 2)).congr_deriv ?_; field_simp [hρ]
  rw [show lewisLeachPotential ρ α G t = fun x ↦ -(deriv^[2] ρ t / (2 * ρ t)) * x ^ 2 +
      (α t * (deriv^[2] ρ t / ρ t) - deriv^[2] α t) * x + (1 / (ρ t) ^ 2) * G ((x - α t) / ρ t)
    from rfl, ((hq2.fun_add hq1).fun_add hGq).deriv]
  ring

/-- Lewis–Leach QFI (repaired with $v = \dot{q}$). -/
def lewisLeachQfi (ρ α G : ℝ → ℝ) (t q v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ρ t * (v - deriv α t) - deriv ρ t * (q - α t)) ^ 2 + G ((q - α t) / ρ t)
theorem lewisLeachQfi_def (ρ α G : ℝ → ℝ) (t q v : ℝ) :
    lewisLeachQfi ρ α G t q v =
      (1 / 2 : ℝ) * (ρ t * (v - deriv α t) - deriv ρ t * (q - α t)) ^ 2 +
        G ((q - α t) / ρ t) := rfl

/-- Conservation of `lewisLeachQfi` along any 1D Newtonian solution of `lewisLeachPotential`. -/
theorem lewisLeachQfi_const_along_solution {ρ α G q : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hsol : IsNewtonianSol (fun τ (x : Fin 1 → ℝ) ↦ lewisLeachPotential ρ α G τ (x 0))
      (fun τ ↦ ![q τ]) s) (hρ_ne : ∀ t ∈ s, ρ t ≠ 0)
    (hρ1 : ∀ t ∈ s, DifferentiableAt ℝ ρ t) (hρ2 : ∀ t ∈ s, DifferentiableAt ℝ (deriv ρ) t)
    (hα1 : ∀ t ∈ s, DifferentiableAt ℝ α t) (hα2 : ∀ t ∈ s, DifferentiableAt ℝ (deriv α) t)
    (hG : ∀ t ∈ s, DifferentiableAt ℝ G ((q t - α t) / ρ t))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    lewisLeachQfi ρ α G t₀ (q t₀) (deriv q t₀) =
      lewisLeachQfi ρ α G t₁ (q t₁) (deriv q t₁) := by
  have hderiv : ∀ t ∈ s, HasDerivAt (fun τ ↦ lewisLeachQfi ρ α G τ (q τ) (deriv q τ)) 0 t := by
    intro t ht; obtain ⟨hq1_vec, hq2_vec⟩ := (isNewtonianSol_iff.mp hsol) t ht
    have hq1 : HasDerivAt q (deriv q t) t :=
      ((hasDerivAt_pi.mp hq1_vec) 0).congr_deriv (by simp [deriv_fin1_vec])
    have hq2 : HasDerivAt (deriv q) (-deriv (lewisLeachPotential ρ α G t) (q t)) t := by
      rw [deriv_fin1_vec] at hq2_vec
      exact ((hasDerivAt_pi.mp hq2_vec) 0).congr_deriv
        (by simp [coordDeriv_fin1_eq_radialDeriv, radialDeriv_def])
    have hq2' : HasDerivAt (deriv q) (deriv^[2] ρ t / ρ t * (q t - α t) + deriv^[2] α t -
        deriv G ((q t - α t) / ρ t) / (ρ t) ^ 3) t := by
      refine hq2.congr_deriv ?_; rw [deriv_lewisLeachPotential (hρ_ne t ht) (hG t ht)]; ring
    let A : ℝ → ℝ := fun τ ↦ ρ τ * (deriv q τ - deriv α τ) - deriv ρ τ * (q τ - α τ)
    have hA : HasDerivAt A (-deriv G ((q t - α t) / ρ t) / (ρ t) ^ 2) t := by
      have h1 := (hρ1 t ht).hasDerivAt.fun_mul (hq2'.fun_sub (hα2 t ht).hasDerivAt)
      have h2 := (hρ2 t ht).hasDerivAt.fun_mul (hq1.fun_sub (hα1 t ht).hasDerivAt)
      refine (h1.fun_sub h2).congr_deriv ?_
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      have hne := hρ_ne t ht; field_simp [hne]; ring
    have hu : HasDerivAt (fun τ ↦ (q τ - α τ) / ρ τ) (A t / (ρ t) ^ 2) t := by
      refine ((hq1.fun_sub (hα1 t ht).hasDerivAt).fun_div (hρ1 t ht).hasDerivAt
        (hρ_ne t ht)).congr_deriv ?_; dsimp only [A]; ring
    refine ((((hA.fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by
      change (1 / 2 : ℝ) * (2 * A t ^ 1 * (-deriv G ((q t - α t) / ρ t) / (ρ t) ^ 2)) =
        A t * (-deriv G ((q t - α t) / ρ t) / (ρ t) ^ 2); ring)).fun_add
      ((hG t ht).hasDerivAt.comp t hu)).congr_deriv ?_; ring
  exact hs_open.is_const_of_deriv_eq_zero hs_conn
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) ht₀ ht₁

/-- Ermakov / auxiliary-equation pair on `s`. -/
def IsErmakovPair (Ω F1 ρ α : ℝ → ℝ) (k : ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, deriv^[2] ρ t + Ω t ^ 2 * ρ t - k / (ρ t) ^ 3 = 0 ∧
    deriv^[2] α t + Ω t ^ 2 * α t = F1 t

@[simp, grind =] theorem isErmakovPair_iff {Ω F1 ρ α : ℝ → ℝ} {k : ℝ} {s : Set ℝ} :
    IsErmakovPair Ω F1 ρ α k s ↔
      ∀ t ∈ s, deriv^[2] ρ t + Ω t ^ 2 * ρ t - k / (ρ t) ^ 3 = 0 ∧
        deriv^[2] α t + Ω t ^ 2 * α t = F1 t := Iff.rfl

/-- Ermakov-form Lewis–Leach potential. -/
def lewisLeachErmakovPotential (Ω F1 ρ α Gtilde : ℝ → ℝ) (t q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Ω t ^ 2 * q ^ 2 - F1 t * q + (1 / (ρ t) ^ 2) * Gtilde ((q - α t) / ρ t)
theorem lewisLeachErmakovPotential_def (Ω F1 ρ α Gtilde : ℝ → ℝ) (t q : ℝ) :
    lewisLeachErmakovPotential Ω F1 ρ α Gtilde t q =
      (1 / 2 : ℝ) * Ω t ^ 2 * q ^ 2 - F1 t * q + (1 / (ρ t) ^ 2) * Gtilde ((q - α t) / ρ t) :=
  rfl

/-- Ermakov-form Lewis–Leach QFI (repaired with $v = \dot{q}$). -/
def lewisLeachErmakovQfi (ρ α Gtilde : ℝ → ℝ) (k t q v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ρ t * (v - deriv α t) - deriv ρ t * (q - α t)) ^ 2 +
    (k / 2) * ((q - α t) / ρ t) ^ 2 + Gtilde ((q - α t) / ρ t)
theorem lewisLeachErmakovQfi_def (ρ α Gtilde : ℝ → ℝ) (k t q v : ℝ) :
    lewisLeachErmakovQfi ρ α Gtilde k t q v =
      (1 / 2 : ℝ) * (ρ t * (v - deriv α t) - deriv ρ t * (q - α t)) ^ 2 +
        (k / 2) * ((q - α t) / ρ t) ^ 2 + Gtilde ((q - α t) / ρ t) := rfl

/-- Equivalence between `lewisLeachErmakovPotential` and `lewisLeachPotential`
up to $k \alpha(t)^2 / (2 \rho(t)^4)$, plus equality of spatial derivatives. -/
theorem lewisLeachErmakovPotential_eq {Ω F1 ρ α G Gtilde : ℝ → ℝ} {k : ℝ} {s : Set ℝ}
    (herm : IsErmakovPair Ω F1 ρ α k s) {t : ℝ} (ht : t ∈ s) (hρ : ρ t ≠ 0)
    (hG : ∀ u : ℝ, Gtilde u = G u - k / 2 * u ^ 2) (q : ℝ) :
    lewisLeachErmakovPotential Ω F1 ρ α Gtilde t q + k * α t ^ 2 / (2 * (ρ t) ^ 4) =
      lewisLeachPotential ρ α G t q ∧
      deriv (lewisLeachErmakovPotential Ω F1 ρ α Gtilde t) q =
        deriv (lewisLeachPotential ρ α G t) q := by
  obtain ⟨hρ_eq, hα_eq⟩ := (isErmakovPair_iff.mp herm) t ht
  have hpot : ∀ x : ℝ,
      lewisLeachErmakovPotential Ω F1 ρ α Gtilde t x + k * α t ^ 2 / (2 * (ρ t) ^ 4) =
        lewisLeachPotential ρ α G t x := fun x ↦ by
    rw [lewisLeachErmakovPotential_def, lewisLeachPotential_def, hG]
    have hΩ : Ω t ^ 2 = k / (ρ t) ^ 4 - deriv^[2] ρ t / ρ t := by
      field_simp [hρ] at hρ_eq ⊢; linarith
    rw [← hα_eq, hΩ]; field_simp [hρ]; ring
  refine ⟨hpot q, ?_⟩
  rw [show lewisLeachErmakovPotential Ω F1 ρ α Gtilde t = fun x ↦
    lewisLeachPotential ρ α G t x - k * α t ^ 2 / (2 * (ρ t) ^ 4) from
    funext fun x ↦ by linarith [hpot x], deriv_sub_const]

/-- Exact equality between `lewisLeachErmakovQfi` and `lewisLeachQfi`. -/
theorem lewisLeachErmakovQfi_eq_lewisLeachQfi {ρ α G Gtilde : ℝ → ℝ} {k : ℝ}
    (hG : ∀ u : ℝ, Gtilde u = G u - k / 2 * u ^ 2) (t q v : ℝ) :
    lewisLeachErmakovQfi ρ α Gtilde k t q v = lewisLeachQfi ρ α G t q v := by
  rw [lewisLeachErmakovQfi_def, lewisLeachQfi_def, hG]; ring

/-- Conservation of `lewisLeachErmakovQfi` along any 1D Newtonian solution of
`lewisLeachErmakovPotential` under `IsErmakovPair`. -/
theorem lewisLeachErmakovQfi_const_along_solution {Ω F1 ρ α Gtilde q : ℝ → ℝ} {k : ℝ}
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (herm : IsErmakovPair Ω F1 ρ α k s)
    (hsol : IsNewtonianSol (fun τ (x : Fin 1 → ℝ) ↦
      lewisLeachErmakovPotential Ω F1 ρ α Gtilde τ (x 0)) (fun τ ↦ ![q τ]) s)
    (hρ_ne : ∀ t ∈ s, ρ t ≠ 0)
    (hρ1 : ∀ t ∈ s, DifferentiableAt ℝ ρ t) (hρ2 : ∀ t ∈ s, DifferentiableAt ℝ (deriv ρ) t)
    (hα1 : ∀ t ∈ s, DifferentiableAt ℝ α t) (hα2 : ∀ t ∈ s, DifferentiableAt ℝ (deriv α) t)
    (hGtilde : ∀ t ∈ s, DifferentiableAt ℝ Gtilde ((q t - α t) / ρ t))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    lewisLeachErmakovQfi ρ α Gtilde k t₀ (q t₀) (deriv q t₀) =
      lewisLeachErmakovQfi ρ α Gtilde k t₁ (q t₁) (deriv q t₁) := by
  let G : ℝ → ℝ := fun u ↦ Gtilde u + k / 2 * u ^ 2
  have hGrel : ∀ u : ℝ, Gtilde u = G u - k / 2 * u ^ 2 := fun u ↦ by dsimp only [G]; ring
  have hsol_LL : IsNewtonianSol (fun τ (x : Fin 1 → ℝ) ↦ lewisLeachPotential ρ α G τ (x 0))
      (fun τ ↦ ![q τ]) s := by
    rw [isNewtonianSol_iff] at hsol ⊢; intro t ht; obtain ⟨h1, h2⟩ := hsol t ht
    refine ⟨h1, h2.congr_deriv ?_⟩
    rw [funext_iff, Fin.forall_fin_one, coordDeriv_fin1_eq_radialDeriv,
      coordDeriv_fin1_eq_radialDeriv, radialDeriv_def, radialDeriv_def,
      (lewisLeachErmakovPotential_eq herm ht (hρ_ne t ht) hGrel (q t)).2]
  rw [lewisLeachErmakovQfi_eq_lewisLeachQfi hGrel, lewisLeachErmakovQfi_eq_lewisLeachQfi hGrel]
  exact lewisLeachQfi_const_along_solution hs_open hs_conn hsol_LL hρ_ne hρ1 hρ2 hα1 hα2
    (fun t ht ↦ (hGtilde t ht).fun_add (((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul _))
    ht₀ ht₁

end LewisLeach

/-! ### 2. Leach 1985 Hierarchy (`NP.7`–`NP.9`) -/

section LeachHierarchy

/-- Leach 1985 Case I potential: $V_I(t, r) = \frac{1}{2} \lambda(t) r^2$. -/
def leachCaseIPotential (lambda : ℝ → ℝ) (t r : ℝ) : ℝ := (1 / 2 : ℝ) * lambda t * r ^ 2
theorem leachCaseIPotential_def (lambda : ℝ → ℝ) (t r : ℝ) :
    leachCaseIPotential lambda t r = (1 / 2 : ℝ) * lambda t * r ^ 2 := rfl

/-- Leach 1985 Case II potential. -/
def leachCaseIIPotential (phi : ℝ → ℝ) (mu0 t r : ℝ) : ℝ :=
  -(deriv^[2] phi t / (2 * phi t)) * r ^ 2 - (mu0 / phi t) * r⁻¹
theorem leachCaseIIPotential_def (phi : ℝ → ℝ) (mu0 t r : ℝ) :
    leachCaseIIPotential phi mu0 t r =
      -(deriv^[2] phi t / (2 * phi t)) * r ^ 2 - (mu0 / phi t) * r⁻¹ := rfl

/-- Leach 1985 Case III potential. -/
def leachCaseIIIPotential (phi F : ℝ → ℝ) (t r : ℝ) : ℝ :=
  -(deriv^[2] phi t / (2 * phi t)) * r ^ 2 + (phi t) ^ (-2 : ℤ) * F (r / phi t)
theorem leachCaseIIIPotential_def (phi F : ℝ → ℝ) (t r : ℝ) :
    leachCaseIIIPotential phi F t r =
      -(deriv^[2] phi t / (2 * phi t)) * r ^ 2 + (phi t) ^ (-2 : ℤ) * F (r / phi t) := rfl

/-- Case I with $\lambda_1(t) = K / \phi^4 - \ddot{\phi} / \phi$ is Case III with
$F(u) = \frac{K}{2} u^2$. -/
theorem leachCaseI_lambda1_eq_caseIII {phi : ℝ → ℝ} {K t r : ℝ} (hphi : phi t ≠ 0) :
    leachCaseIPotential (fun τ ↦ K / (phi τ) ^ 4 - deriv^[2] phi τ / phi τ) t r =
      leachCaseIIIPotential phi (fun u ↦ (K / 2) * u ^ 2) t r := by
  rw [leachCaseIPotential_def, leachCaseIIIPotential_def, zpow_neg, zpow_two]
  field_simp [hphi]; ring

/-- Case I with $\lambda_2(t) = -\ddot{\phi}(t) / \phi(t)$ is Case III with $F = 0$. -/
theorem leachCaseI_lambda2_eq_caseIII {phi : ℝ → ℝ} {t r : ℝ} (hphi : phi t ≠ 0) :
    leachCaseIPotential (fun τ ↦ -deriv^[2] phi τ / phi τ) t r =
      leachCaseIIIPotential phi (fun _ ↦ 0) t r := by
  rw [leachCaseIPotential_def, leachCaseIIIPotential_def]; field_simp [hphi]; ring

/-- Case II is Case III with $F(u) = -\mu_0 u^{-1}$. -/
theorem leachCaseII_eq_caseIII {phi : ℝ → ℝ} {mu0 t r : ℝ} (hphi : phi t ≠ 0) (hr : r ≠ 0) :
    leachCaseIIPotential phi mu0 t r = leachCaseIIIPotential phi (fun u ↦ -mu0 * u⁻¹) t r := by
  rw [leachCaseIIPotential_def, leachCaseIIIPotential_def, zpow_neg, zpow_two]
  field_simp [hphi, hr]; ring

end LeachHierarchy

/-! ### 3. Concrete Non-Vacuity Witness and Errata Counterexamples -/

section Witness

private lemma isNewtonianSol_exp_const (c : ℝ) {q : ℝ → ℝ}
    (hq1 : ∀ t, HasDerivAt q (deriv q t) t) (hq2 : ∀ t, HasDerivAt (deriv q) (q t - c) t) :
    IsNewtonianSol (fun τ (x : Fin 1 → ℝ) ↦
      lewisLeachPotential Real.exp (fun _ ↦ c) (fun _ ↦ 0) τ (x 0)) (fun t ↦ ![q t]) Set.univ := by
  have hρ1 : deriv Real.exp = Real.exp := funext fun τ ↦ (Real.hasDerivAt_exp τ).deriv
  have hα1 : deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
  have hU : ∀ t r, lewisLeachPotential Real.exp (fun _ ↦ c) (fun _ ↦ 0) t r =
      -(1 / 2 : ℝ) * r ^ 2 + c * r := fun t r ↦ by
    rw [lewisLeachPotential_def]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hρ1, hα1,
      deriv_const', sub_zero, mul_zero, add_zero]; field_simp [Real.exp_ne_zero t]
  rw [isNewtonianSol_iff]; intro t _
  have hq_vec : HasDerivAt (fun τ : ℝ ↦ ![q τ]) ![deriv q t] t := by
    rw [hasDerivAt_pi, Fin.forall_fin_one]; exact hq1 t
  refine ⟨hq_vec.deriv ▸ hq_vec, ?_⟩
  rw [deriv_fin1_vec, hasDerivAt_pi, Fin.forall_fin_one]
  refine (hq2 t).congr_deriv ?_
  rw [coordDeriv_fin1_eq_radialDeriv, radialDeriv_def, show lewisLeachPotential Real.exp
    (fun _ ↦ c) (fun _ ↦ 0) t = fun r ↦ -(1 / 2 : ℝ) * r ^ 2 + c * r from funext (hU t),
    ((((hasDerivAt_id' (q t)).fun_pow 2).const_mul (-(1 / 2 : ℝ))).fun_add
      ((hasDerivAt_id' (q t)).const_mul c)).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring

/-- Non-autonomous Lewis–Leach witness: with $\rho(t) = e^t$, $\alpha(t) = 1$, $G = 0$, the
trajectory $q(t) = \cosh t + 1$ solves `lewisLeachPotential` and preserves `lewisLeachQfi = 1/2`. -/
theorem lewisLeach_nonautonomous_witness :
    let ρ : ℝ → ℝ := Real.exp
    let α : ℝ → ℝ := fun _ ↦ 1
    let G : ℝ → ℝ := fun _ ↦ 0
    let q : ℝ → ℝ := fun t ↦ Real.cosh t + 1
    IsNewtonianSol (fun τ (x : Fin 1 → ℝ) ↦ lewisLeachPotential ρ α G τ (x 0))
      (fun t ↦ ![q t]) Set.univ ∧
      (∀ t, lewisLeachQfi ρ α G t (q t) (deriv q t) = 1 / 2) := by
  intro ρ α G q
  have hρ1 : deriv ρ = Real.exp := funext fun t ↦ (Real.hasDerivAt_exp t).deriv
  have hα1 : deriv α = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
  have hq1 : ∀ t, HasDerivAt q (Real.sinh t) t := fun t ↦ (Real.hasDerivAt_cosh t).add_const (1 : ℝ)
  have hqd : deriv q = Real.sinh := funext fun t ↦ (hq1 t).deriv
  refine ⟨isNewtonianSol_exp_const 1 (fun t ↦ hqd ▸ hq1 t) (fun t ↦
    (hqd ▸ Real.hasDerivAt_sinh t).congr_deriv (by dsimp only [q]; ring)), fun t ↦ ?_⟩
  rw [lewisLeachQfi_def, hqd, hρ1, hα1]
  have hiden : Real.exp t * (Real.sinh t - 0) - Real.exp t * (Real.cosh t + 1 - 1) = -1 := by
    calc Real.exp t * (Real.sinh t - 0) - Real.exp t * (Real.cosh t + 1 - 1)
        = -(Real.exp t * (Real.cosh t - Real.sinh t)) := by ring
      _ = -(Real.exp t * Real.exp (-t)) := by rw [Real.cosh_eq, Real.sinh_eq]; ring_nf
      _ = -1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [G, add_zero, ρ, α]; rw [hiden]; norm_num

/-- Counterexample showing that the literal printed QFI formula (with `deriv ρ t` instead of `v`) is
not conserved along `q(t) = 0` for `lewisLeachPotential` when `ρ(t) = Real.exp t`, `α = 0`,
`G = 0`. -/
theorem np11_literal_not_conserved :
    let ρ : ℝ → ℝ := Real.exp
    let α : ℝ → ℝ := fun _ ↦ 0
    let G : ℝ → ℝ := fun _ ↦ 0
    let q : ℝ → ℝ := fun _ ↦ 0
    let I_printed : ℝ → ℝ := fun t ↦
      (1 / 2 : ℝ) * (ρ t * (deriv ρ t - deriv α t) - deriv ρ t * (q t - α t)) ^ 2 +
        G ((q t - α t) / ρ t)
    IsNewtonianSol (fun τ (x : Fin 1 → ℝ) ↦ lewisLeachPotential ρ α G τ (x 0))
        (fun t ↦ ![q t]) Set.univ ∧ I_printed 0 ≠ I_printed 1 := by
  intro ρ α G q I_printed
  have hρ1 : deriv ρ = Real.exp := funext fun t ↦ (Real.hasDerivAt_exp t).deriv
  have hα1 : deriv α = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
  have hqd : deriv q = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
  refine ⟨isNewtonianSol_exp_const 0 (fun t ↦ (differentiableAt_const (0 : ℝ)).hasDerivAt)
    (fun t ↦ by rw [hqd]; simpa [q] using hasDerivAt_const t (0 : ℝ)), ?_⟩
  simp only [I_printed, ρ, α, G, q, hρ1, hα1, Real.exp_zero, sub_zero, mul_zero, add_zero, one_mul]
  have h4 : (1 : ℝ) < Real.exp 1 ^ 4 := one_lt_pow₀ (Real.one_lt_exp_iff.mpr one_pos) (by norm_num)
  intro h; apply h4.ne'; linarith

/-- Counterexample witnessing the pointwise time-only gauge offset between
`lewisLeachPotential` and `lewisLeachErmakovPotential`:
with constant $\Omega = F_1 = \rho = \alpha = 1$, $k = 1$, $\widetilde{G} = 0$, $G(u) = u^2/2$,
the Ermakov pair holds identically while the two potentials differ by $1/2 \neq 0$ pointwise
(their spatial derivatives coincide). -/
theorem np3_np12_pointwise_offset_witness :
    let Ω : ℝ → ℝ := fun _ ↦ 1
    let F1 : ℝ → ℝ := fun _ ↦ 1
    let ρ : ℝ → ℝ := fun _ ↦ 1
    let α : ℝ → ℝ := fun _ ↦ 1
    let Gtilde : ℝ → ℝ := fun _ ↦ 0
    let G : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2
    IsErmakovPair Ω F1 ρ α 1 Set.univ ∧
      lewisLeachErmakovPotential Ω F1 ρ α Gtilde 0 0 ≠ lewisLeachPotential ρ α G 0 0 := by
  intro Ω F1 ρ α Gtilde G
  have hconst_d : ∀ c : ℝ, deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : ℝ) :=
    fun c ↦ funext fun _ ↦ deriv_const _ _
  refine ⟨isErmakovPair_iff.mpr fun t _ ↦ ?_, ?_⟩
  · simp [Ω, F1, ρ, α, Function.iterate_succ, hconst_d]
  · rw [lewisLeachErmakovPotential_def, lewisLeachPotential_def]
    simp [Ω, F1, ρ, α, Gtilde, G, Function.iterate_succ, hconst_d]

end Witness

end Papers.arxiv_2111_08624
