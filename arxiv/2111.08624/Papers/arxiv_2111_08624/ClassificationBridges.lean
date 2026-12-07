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

public import Papers.arxiv_2111_08624.Classification
public import Papers.arxiv_2111_08624.GeneralizedKilling

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bridges from Theorem 1 to Leach 1985, Inverse Noether Symmetry, and Lewis–Leach

Formalization of the bridging results in Subsection 2.2 (`eq.fx10.0`, `eq.fx10.1`, `eq.fx10.2`,
L285–312) of `arXiv:2111.08624v2`:

1. Recovery of Leach 1985 Case III potentials and QFIs (`qfiCentralPotential_eq_leachCaseIII`).
2. Associated gauged inverse Noether symmetry (`qfiInverseNoetherEta`, `qfiInverseNoetherGauge`)
   and satisfaction of the generalized Killing equations (`qfiInverseNoether_satisfies_killing`).
3. Exact equivalence between Case b potentials/QFIs and the Lewis–Leach 1D invariants
   (`qfi_eq_lewisLeach`).
4. Complete Theorem 1 (`theorem`) conservation and end-to-end central-potential classification
   (`centralPotential_classification_of_isQfiPdeSol`, `theorem_integrable_central_potentials`)
   with non-autonomous witnesses (`lfi_timeDependent_witness`, `qfi_timeDependent_witness`,
   `qfi_classification_Ioi_witness`).

## Main declarations

* `qfiCentralPotential_eq_leachCaseIII`
* `qfiInverseNoetherEta`, `qfiInverseNoetherGauge`, `qfiInverseNoether_satisfies_killing`
* `qfi_eq_lewisLeach`
* `centralPotential_classification_of_isQfiPdeSol`, `theorem_integrable_central_potentials`
* `lfi_timeDependent_witness`, `qfi_timeDependent_witness`, `qfi_classification_Ioi_witness`

## Source correspondence

* `eq.fx10.0`: `qfiCentralPotential_eq_leachCaseIII`.
* `eq.fx10.1`, `eq.fx10.2`: `qfiInverseNoetherEta`, `qfiInverseNoetherGauge`,
  `qfiInverseNoether_satisfies_killing`.
* Section 2.2 closing remark (L312): `qfi_eq_lewisLeach`.
* `theorem` (Theorem 1): `centralPotential_classification_of_isQfiPdeSol`,
  `theorem_integrable_central_potentials`.

## Formalization Notes

None in the sections formalized here.
-/

@[expose] public section

noncomputable section

open Filter Finset Topology

namespace Papers.arxiv_2111_08624

section ClassificationBridges

/-- Recovery of Leach 1985 Case III: for $g_1 = \phi^2 / 2$ ($\phi > 0$),
$g_2 = 0$, $h = 0$, and $F(u) = \bar{F}(u / \sqrt{2}) + L_3^2 / u^2$, `qfiCentralPotential` equals
`leachCaseIIIPotential` and `qfiFirstIntegral` gives the Case III QFI. -/
theorem qfiCentralPotential_eq_leachCaseIII {phi Fbar : ℝ → ℝ} {L3 t r v : ℝ}
    (hphi_pos : 0 < phi t) (hphi1 : DifferentiableAt ℝ phi t)
    (hphi2 : DifferentiableAt ℝ (deriv phi) t)
    (hphi_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ phi τ) (hr : r ≠ 0) :
    let g1 : ℝ → ℝ := fun τ ↦ phi τ ^ 2 / 2
    let F : ℝ → ℝ := fun u ↦ Fbar (u / Real.sqrt 2) + L3 ^ 2 / u ^ 2
    qfiCentralPotential g1 (fun _ ↦ 0) (fun _ ↦ 0) F L3 t r = leachCaseIIIPotential phi Fbar t r ∧
      qfiFirstIntegral g1 (fun _ ↦ 0) (fun _ ↦ 0) F t r v =
        (1 / 2 : ℝ) * (phi t * v - deriv phi t * r) ^ 2 +
          L3 ^ 2 * phi t ^ 2 / (2 * r ^ 2) + Fbar (r / phi t) := by
  intro g1 F
  have hdg1 : deriv g1 =ᶠ[𝓝 t] fun τ ↦ phi τ * deriv phi τ :=
    hphi_ev.mono fun τ hτ ↦
      ((((hτ.hasDerivAt.fun_pow 2).div_const 2).congr_deriv (by ring)).deriv)
  have hdg1_t : deriv g1 t = phi t * deriv phi t := hdg1.self_of_nhds
  have hddg1_t : deriv^[2] g1 t = deriv phi t ^ 2 + phi t * deriv^[2] phi t := by
    change deriv (deriv g1) t = _
    rw [hdg1.deriv_eq]
    exact ((hphi1.hasDerivAt.fun_mul hphi2.hasDerivAt).congr_deriv (by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      ring)).deriv
  have hsqrt : Real.sqrt (g1 t) = phi t / Real.sqrt 2 := by
    dsimp only [g1]; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hphi_pos.le]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hu : qfiSimilarityVar g1 (fun _ ↦ 0) t r = Real.sqrt 2 * r / phi t := by
    rw [qfiSimilarityVar_def, hsqrt]; field_simp [hphi_pos.ne', hs2]; ring
  have hu_div : qfiSimilarityVar g1 (fun _ ↦ 0) t r / Real.sqrt 2 = r / phi t := by
    rw [hu]; field_simp [hphi_pos.ne', hs2]
  have hF_val : F (qfiSimilarityVar g1 (fun _ ↦ 0) t r) =
      Fbar (r / phi t) + L3 ^ 2 * phi t ^ 2 / (2 * r ^ 2) := by
    dsimp only [F]; rw [hu_div, hu]
    have hsq : (Real.sqrt 2 * r / phi t) ^ 2 = 2 * r ^ 2 / phi t ^ 2 := by
      rw [div_pow, mul_pow, hs2_sq]
    rw [hsq]; field_simp [hphi_pos.ne', hr]
  refine ⟨?_, ?_⟩
  · rw [qfiCentralPotential_def, qfiEffectivePotential_def, leachCaseIIIPotential_def,
      hdg1_t, hddg1_t, hF_val, deriv_const, zpow_neg, zpow_two]
    dsimp only [g1]; field_simp [hphi_pos.ne', hr]; ring
  · rw [qfiFirstIntegral_def, hdg1_t, hF_val]
    dsimp only [g1]; field_simp [hphi_pos.ne', hr]; ring

/-- Inverse Noether generator $\eta_1 = -2 g_1 \dot{r} + \dot{g}_1 r - g_2$. -/
def qfiInverseNoetherEta (g1 g2 : ℝ → ℝ) (t r v : ℝ) : ℝ :=
  -2 * g1 t * v + deriv g1 t * r - g2 t
theorem qfiInverseNoetherEta_def (g1 g2 : ℝ → ℝ) (t r v : ℝ) :
    qfiInverseNoetherEta g1 g2 t r v = -2 * g1 t * v + deriv g1 t * r - g2 t := rfl

/-- Inverse Noether gauge function:
$f = -g_1 \dot{r}^2 + F(u) + \frac{1}{4 g_1}(\dot{g}_1 r - g_2)^2$. -/
def qfiInverseNoetherGauge (g1 g2 h F : ℝ → ℝ) (t r v : ℝ) : ℝ :=
  -g1 t * v ^ 2 + F (qfiSimilarityVar g1 h t r) + (1 / (4 * g1 t)) * (deriv g1 t * r - g2 t) ^ 2
theorem qfiInverseNoetherGauge_def (g1 g2 h F : ℝ → ℝ) (t r v : ℝ) :
    qfiInverseNoetherGauge g1 g2 h F t r v =
      -g1 t * v ^ 2 + F (qfiSimilarityVar g1 h t r) +
        (1 / (4 * g1 t)) * (deriv g1 t * r - g2 t) ^ 2 := rfl

/-- Inverse Noether verification: the Case b symmetry matches
`inverseNoetherEta`/`inverseNoetherGauge` and satisfies both generalized Killing equations. -/
theorem qfiInverseNoether_satisfies_killing {g1 g2 h F : ℝ → ℝ} {t r v : ℝ} (hg1_pos : 0 < g1 t)
    (hg1 : DifferentiableAt ℝ g1 t) (hg1' : DifferentiableAt ℝ (deriv g1) t)
    (hg2 : DifferentiableAt ℝ g2 t)
    (hh : HasDerivAt h ((1 / 2 : ℝ) * (g1 t) ^ (-(3 / 2 : ℝ)) * g2 t) t)
    (hF : DifferentiableAt ℝ F (qfiSimilarityVar g1 h t r)) :
    let U1 : ℝ → (Fin 1 → ℝ) → ℝ := fun τ x ↦ qfiEffectivePotential g1 g2 h F τ (x 0)
    let K01 : ℝ → (Fin 1 → ℝ) → ℝ := fun τ x ↦ qfiScalarK g1 g2 h F τ (x 0)
    inverseNoetherEta (oneDK2 g1) (oneDK1 g1 g2) t ![r] ![v] 0 =
        qfiInverseNoetherEta g1 g2 t r v ∧
      inverseNoetherGauge (oneDK2 g1) K01 t ![r] ![v] =
        qfiInverseNoetherGauge g1 g2 h F t r v ∧
      GeneralizedKillingEqOne (newtonianLagrangian U1) inverseNoetherXi
        (inverseNoetherEta (oneDK2 g1) (oneDK1 g1 g2))
        (inverseNoetherGauge (oneDK2 g1) K01) t ![r] ![v] ∧
      GeneralizedKillingEqTwo (newtonianLagrangian U1) inverseNoetherXi
        (inverseNoetherEta (oneDK2 g1) (oneDK1 g1 g2))
        (inverseNoetherGauge (oneDK2 g1) K01) t ![r] ![v] := by
  intro U1 K01
  have hcoord : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0) (t, ![r]) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))).differentiableAt
  have hK2d : ∀ a b : Fin 1, DifferentiableAt ℝ
      (fun p : ℝ × (Fin 1 → ℝ) ↦ oneDK2 g1 p.1 p.2 a b) (t, ![r]) := fun _ _ ↦
    hg1.comp (t, ![r]) (differentiableAt_fst (𝕜 := ℝ))
  have hK1d : ∀ a : Fin 1, DifferentiableAt ℝ
      (fun p : ℝ × (Fin 1 → ℝ) ↦ oneDK1 g1 g2 p.1 p.2 a) (t, ![r]) := fun _ ↦ by
    have hdg1p : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ deriv g1 p.1) (t, ![r]) := by
      simpa only [Function.comp_def] using hg1'.comp (t, ![r]) (differentiableAt_fst (𝕜 := ℝ))
    have hg2p : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ g2 p.1) (t, ![r]) := by
      simpa only [Function.comp_def] using hg2.comp (t, ![r]) (differentiableAt_fst (𝕜 := ℝ))
    exact ((hdg1p.fun_neg).fun_mul hcoord).fun_add hg2p
  have hK0d : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ K01 p.1 p.2) (t, ![r]) := by
    have hinv_s : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ (Real.sqrt (g1 p.1))⁻¹)
        (t, ![r]) := by
      simpa only [Function.comp_def] using
        (hasDerivAt_inv_sqrt_comp hg1_pos hg1).differentiableAt.comp (t, ![r])
          (differentiableAt_fst (𝕜 := ℝ))
    have hu : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ qfiSimilarityVar g1 h p.1 (p.2 0))
        (t, ![r]) :=
      (hinv_s.fun_mul hcoord).fun_add (hh.differentiableAt.comp (t, ![r])
        (differentiableAt_fst (𝕜 := ℝ)))
    have h1 : DifferentiableAt ℝ
        (fun p : ℝ × (Fin 1 → ℝ) ↦ F (qfiSimilarityVar g1 h p.1 (p.2 0))) (t, ![r]) := by
      simpa only [Function.comp_def] using hF.comp (t, ![r]) hu
    have hg1p : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ g1 p.1) (t, ![r]) := by
      simpa only [Function.comp_def] using hg1.comp (t, ![r]) (differentiableAt_fst (𝕜 := ℝ))
    have h2 : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ 1 / (4 * g1 p.1)) (t, ![r]) := by
      simpa only [one_div] using
        (hg1p.const_mul (4 : ℝ)).fun_inv (mul_ne_zero (by norm_num) hg1_pos.ne')
    have hdg1p : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ deriv g1 p.1) (t, ![r]) := by
      simpa only [Function.comp_def] using hg1'.comp (t, ![r]) (differentiableAt_fst (𝕜 := ℝ))
    have hg2p : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ g2 p.1) (t, ![r]) := by
      simpa only [Function.comp_def] using hg2.comp (t, ![r]) (differentiableAt_fst (𝕜 := ℝ))
    have h3 : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ (deriv g1 p.1 * p.2 0 - g2 p.1) ^ 2)
        (t, ![r]) :=
      ((hdg1p.fun_mul hcoord).fun_sub hg2p).fun_pow 2
    exact h1.fun_add (h2.fun_mul h3)
  have hpde := (isQfiPdeSol_oneD_iff hg1' hg2).mpr (isOneDQfiPdeSol_qfi hg1_pos hg1 hg1' hg2 hh hF)
  refine ⟨?_, ?_, ?_, inverseNoether_kil4 U1 (oneDK1 g1 g2) K01 (fun _ _ ↦ rfl)⟩
  · rw [inverseNoetherEta_def, qfiInverseNoetherEta_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, oneDK2_apply,
      oneDK1_apply, Matrix.cons_val_zero]; ring
  · rw [inverseNoetherGauge_def, qfiInverseNoetherGauge_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, oneDK2_apply,
      K01, qfiScalarK_def, Matrix.cons_val_zero]; ring
  · exact (inverseNoether_kil3_iff_qfiPdes U1 (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
      hK2d hK1d hK0d).mpr hpde ![v]

/-- Exact agreement with Lewis–Leach: setting $\rho(t) = \sqrt{2 g_1(t)}$,
$\alpha(t) = -\sqrt{g_1(t)} h(t)$, and $G(w) = F(\sqrt{2} w)$ identifies
`qfiEffectivePotential` with `lewisLeachPotential` and `qfiFirstIntegral` with `lewisLeachQfi`
identically. -/
theorem qfi_eq_lewisLeach {g1 g2 h F : ℝ → ℝ} {t r v : ℝ}
    (hg1_pos : ∀ᶠ τ in 𝓝 t, 0 < g1 τ)
    (hg1_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ g1 τ)
    (hg1' : DifferentiableAt ℝ (deriv g1) t) (hg2 : DifferentiableAt ℝ g2 t)
    (hh_ev : ∀ᶠ τ in 𝓝 t, HasDerivAt h ((1 / 2 : ℝ) * (g1 τ) ^ (-(3 / 2 : ℝ)) * g2 τ) τ) :
    let ρ : ℝ → ℝ := fun τ ↦ Real.sqrt (2 * g1 τ)
    let α : ℝ → ℝ := fun τ ↦ -Real.sqrt (g1 τ) * h τ
    let G : ℝ → ℝ := fun w ↦ F (Real.sqrt 2 * w)
    qfiEffectivePotential g1 g2 h F t r = lewisLeachPotential ρ α G t r ∧
      qfiFirstIntegral g1 g2 h F t r v = lewisLeachQfi ρ α G t r v := by
  intro ρ α G
  have hp := hg1_pos.self_of_nhds
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hsg1 : Real.sqrt (g1 t) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsg1_sq : Real.sqrt (g1 t) ^ 2 = g1 t := Real.sq_sqrt hp.le
  have hρ_val : ρ t = Real.sqrt 2 * Real.sqrt (g1 t) := Real.sqrt_mul two_pos.le (g1 t)
  have hρ_sq : ρ t ^ 2 = 2 * g1 t := Real.sq_sqrt (by linarith)
  have hρ_ne : ρ t ≠ 0 := by rw [hρ_val]; exact mul_ne_zero hs2 hsg1
  have hdρ : deriv ρ =ᶠ[𝓝 t] fun τ ↦ deriv g1 τ / ρ τ :=
    (hg1_pos.and hg1_ev).mono fun τ ⟨hτp, hτd⟩ ↦ by
      have hd := (hτd.hasDerivAt.const_mul 2).sqrt (mul_ne_zero two_ne_zero hτp.ne')
      exact (hd.congr_deriv (by ring)).deriv
  have hddρ : deriv^[2] ρ t = deriv^[2] g1 t / ρ t - (deriv g1 t) ^ 2 / (ρ t) ^ 3 := by
    change deriv (deriv ρ) t = _; rw [hdρ.deriv_eq]
    have hρd : HasDerivAt ρ (deriv g1 t / ρ t) t := by
      have hd := (hg1_ev.self_of_nhds.hasDerivAt.const_mul 2).sqrt (mul_ne_zero two_ne_zero hp.ne')
      exact hd.congr_deriv (by ring)
    refine ((hg1'.hasDerivAt.fun_div hρd hρ_ne).congr_deriv ?_).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    field_simp [hρ_ne]
  have hdα : deriv α =ᶠ[𝓝 t]
      fun τ ↦ -deriv g1 τ * h τ / (2 * Real.sqrt (g1 τ)) - g2 τ / (2 * g1 τ) :=
    (hg1_pos.and (hg1_ev.and hh_ev)).mono fun τ ⟨hτp, hτd, hτh⟩ ↦ by
      have hsq_ne : Real.sqrt (g1 τ) ≠ 0 := (Real.sqrt_pos.mpr hτp).ne'
      have hs : HasDerivAt (fun σ ↦ -Real.sqrt (g1 σ)) (-deriv g1 τ / (2 * Real.sqrt (g1 τ))) τ :=
        ((hτd.hasDerivAt.sqrt hτp.ne').fun_neg).congr_deriv (by ring)
      have hh' : HasDerivAt h (g2 τ / (2 * g1 τ * Real.sqrt (g1 τ))) τ := by
        refine hτh.congr_deriv ?_; rw [rpow_neg_three_halves_eq hτp]; field_simp [hτp.ne', hsq_ne]
      refine (hs.fun_mul hh').congr_deriv ?_ |>.deriv
      field_simp [hτp.ne', hsq_ne]; ring
  have hsg1_3 : Real.sqrt (g1 t) ^ 3 = g1 t * Real.sqrt (g1 t) := by
    rw [pow_succ, hsg1_sq]
  have hddα : deriv^[2] α t = -deriv^[2] g1 t * h t / (2 * Real.sqrt (g1 t)) +
      (deriv g1 t) ^ 2 * h t / (4 * g1 t * Real.sqrt (g1 t)) - deriv g2 t / (2 * g1 t) +
      deriv g1 t * g2 t / (4 * (g1 t) ^ 2) := by
    change deriv (deriv α) t = _; rw [hdα.deriv_eq]
    have hs : HasDerivAt (fun τ ↦ Real.sqrt (g1 τ)) (deriv g1 t / (2 * Real.sqrt (g1 t))) t :=
      ((hg1_ev.self_of_nhds.hasDerivAt).sqrt hp.ne').congr_deriv (by ring)
    have hh' : HasDerivAt h (g2 t / (2 * g1 t * Real.sqrt (g1 t))) t := by
      refine hh_ev.self_of_nhds.congr_deriv ?_; rw [rpow_neg_three_halves_eq hp]
      field_simp [hp.ne', hsg1]
    have hterm1 : HasDerivAt (fun τ ↦ -deriv g1 τ * h τ / (2 * Real.sqrt (g1 τ)))
        (-deriv^[2] g1 t * h t / (2 * Real.sqrt (g1 t)) -
          deriv g1 t * g2 t / (4 * (g1 t) ^ 2) +
          (deriv g1 t) ^ 2 * h t / (4 * g1 t * Real.sqrt (g1 t))) t := by
      refine ((((hg1'.hasDerivAt.fun_neg).fun_mul hh').fun_div (hs.const_mul 2)
        (mul_ne_zero two_ne_zero hsg1)).congr_deriv ?_)
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      field_simp [hp.ne', hsg1]; ring_nf; rw [hsg1_3, hsg1_sq]; ring
    have hterm2 : HasDerivAt (fun τ ↦ g2 τ / (2 * g1 τ))
        (deriv g2 t / (2 * g1 t) - g2 t * deriv g1 t / (2 * (g1 t) ^ 2)) t := by
      refine ((hg2.hasDerivAt.fun_div ((hg1_ev.self_of_nhds.hasDerivAt).const_mul 2)
        (mul_ne_zero two_ne_zero hp.ne')).congr_deriv ?_)
      field_simp [hp.ne']
    refine ((hterm1.fun_sub hterm2).congr_deriv ?_).deriv; field_simp [hp.ne', hsg1]; ring
  have harg : Real.sqrt 2 * ((r - α t) / ρ t) = qfiSimilarityVar g1 h t r := by
    rw [qfiSimilarityVar_def, hρ_val]; dsimp only [α]; field_simp [hs2, hsg1]; ring
  have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs2_sq]; norm_num
  have hsg1_4 : Real.sqrt (g1 t) ^ 4 = (g1 t) ^ 2 := by
    calc Real.sqrt (g1 t) ^ 4 = (Real.sqrt (g1 t) ^ 2) ^ 2 := by ring
      _ = (g1 t) ^ 2 := by rw [hsg1_sq]
  refine ⟨?_, ?_⟩
  · rw [qfiEffectivePotential_def, lewisLeachPotential_def]
    dsimp only [G]; rw [harg, hddρ, hddα, hρ_sq, hρ_val]; dsimp only [α]
    field_simp [hp.ne', hs2, hsg1]; ring_nf
    rw [hsg1_4, hs2_4, hsg1_3, hsg1_sq, hs2_sq]; ring
  · rw [qfiFirstIntegral_def, lewisLeachQfi_def]
    dsimp only [G]
    rw [harg, hdρ.self_of_nhds, hdα.self_of_nhds]; simp only [hρ_val]; dsimp only [α]
    have hlin : Real.sqrt 2 * Real.sqrt (g1 t) *
          (v - (-deriv g1 t * h t / (2 * Real.sqrt (g1 t)) - g2 t / (2 * g1 t))) -
        deriv g1 t / (Real.sqrt 2 * Real.sqrt (g1 t)) * (r - -Real.sqrt (g1 t) * h t) =
        Real.sqrt 2 * Real.sqrt (g1 t) * v +
          (g2 t - deriv g1 t * r) / (Real.sqrt 2 * Real.sqrt (g1 t)) := by
      field_simp [hp.ne', hs2, hsg1]; ring_nf; rw [hsg1_sq, hs2_sq]; ring
    rw [hlin]; field_simp [hp.ne', hs2, hsg1]; ring_nf
    rw [hsg1_4, hs2_4, hsg1_sq, hs2_sq]; ring

end ClassificationBridges

/-! ### 3. Theorem 1 (`theorem`) and Concrete Time-Dependent Witnesses -/

section MainTheorem

private lemma sign_const_of_ne_zero {g1 : ℝ → ℝ} {st : Set ℝ} (hst_conn : IsPreconnected st)
    (hg1_cont : ContinuousOn g1 st) (hg1_ne : ∀ t ∈ st, g1 t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ st) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ st, 0 < ε * g1 t := by
  rcases lt_or_gt_of_ne (hg1_ne t₀ ht₀) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
    by_contra hnot
    have hge : 0 ≤ g1 t := by linarith
    have hgt : 0 < g1 t := lt_of_le_of_ne hge (hg1_ne t ht).symm
    obtain ⟨c, hc, hzero⟩ := hst_conn.intermediate_value₂ ht₀ ht hg1_cont continuousOn_const
      hneg.le hgt.le
    exact hg1_ne c hc hzero
  · refine ⟨1, Or.inl rfl, fun t ht ↦ ?_⟩
    by_contra hnot
    have hle : g1 t ≤ 0 := by linarith
    have hlt : g1 t < 0 := lt_of_le_of_ne hle (hg1_ne t ht)
    obtain ⟨c, hc, hzero⟩ := hst_conn.intermediate_value₂ ht ht₀ hg1_cont continuousOn_const
      hlt.le hpos.le
    exact hg1_ne c hc hzero

private lemma isOneDQfiPdeSol_smul {g1 g2 : ℝ → ℝ} {K0 U : ℝ → ℝ → ℝ} {t r : ℝ} (ε : ℝ)
    (hg1 : DifferentiableAt ℝ g1 t) (hg1' : DifferentiableAt ℝ (deriv g1) t)
    (hg2 : DifferentiableAt ℝ g2 t) (hK0r : DifferentiableAt ℝ (K0 t) r)
    (hK0t : DifferentiableAt ℝ (fun τ ↦ K0 τ r) t)
    (hg1_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ g1 τ)
    (hpde : IsOneDQfiPdeSol g1 g2 K0 U t r) :
    IsOneDQfiPdeSol (fun τ ↦ ε * g1 τ) (fun τ ↦ ε * g2 τ) (fun τ ρ ↦ ε * K0 τ ρ) U t r := by
  obtain ⟨hp1, hp2⟩ := isOneDQfiPdeSol_iff.mp hpde
  rw [isOneDQfiPdeSol_iff]
  have hd_g1 : deriv (fun τ ↦ ε * g1 τ) =ᶠ[𝓝 t] fun τ ↦ ε * deriv g1 τ :=
    hg1_ev.mono fun τ hτ ↦ (hτ.hasDerivAt.const_mul ε).deriv
  have hd_g1_t : deriv (fun τ ↦ ε * g1 τ) t = ε * deriv g1 t :=
    ((hg1.hasDerivAt.const_mul ε)).deriv
  have hdd_g1_t : deriv^[2] (fun τ ↦ ε * g1 τ) t = ε * deriv^[2] g1 t := by
    change deriv (deriv (fun τ ↦ ε * g1 τ)) t = _
    rw [hd_g1.deriv_eq]
    exact ((hg1'.hasDerivAt.const_mul ε)).deriv
  have hd_g2_t : deriv (fun τ ↦ ε * g2 τ) t = ε * deriv g2 t :=
    ((hg2.hasDerivAt.const_mul ε)).deriv
  have hd_K0r : deriv (fun ρ ↦ ε * K0 t ρ) r = ε * deriv (K0 t) r :=
    ((hK0r.hasDerivAt.const_mul ε)).deriv
  have hd_K0t : deriv (fun τ ↦ ε * K0 τ r) t = ε * deriv (fun τ ↦ K0 τ r) t :=
    ((hK0t.hasDerivAt.const_mul ε)).deriv
  refine ⟨?_, ?_⟩
  · rw [hd_K0r, hdd_g1_t, hd_g2_t, hp1]; ring
  · rw [hd_K0t, hd_g1_t, hp2]; ring

/-- End-to-end converse classification for time-dependent central Newtonian potentials: if the
effective 1D radial potential `U = effectiveCentralPotential V L3` admits a solution `(K2, K1, K0)`
of the 1D direct-method PDEs `IsQfiPdeSol` on `st × sr` (`0 ∉ sr`, e.g. `sr = Set.Ioi 0`), then
`K_{11} = g_1(t)` and `K_1 = -\dot{g}_1(t) r + g_2(t)` for functions `g_1, g_2 : ℝ → ℝ` such that:
- **Case a (`g1 = 0`, `g2 ≠ 0`)**: `V(t, r) = lfiCentralPotential g2 g L3 t r + h̃(t)` and the
  associated 1D invariant equals `lfiFirstIntegral g2 g`.
- **Case b (`g1 ≠ 0` on `st`)**: there is a constant sign `ε ∈ {1, -1}` with `0 < ε * g1` on `st`
  such that around every `(t₀, r₀) ∈ st × sr` (and globally on `st × sr` whenever the
  characteristic fibers are preconnected, e.g. on `sr = Set.Ioi 0` when `g2` does not change sign),
  `V(t, r) = qfiCentralPotential (ε • g1) (ε • g2) (qfiIntegralArg (ε • g1) (ε • g2) t₀) F L3 t r
  + g̃(t)` and `ε * I = qfiFirstIntegral (ε • g1) (ε • g2) ... F`. -/
theorem centralPotential_classification_of_isQfiPdeSol
    {V : ℝ → ℝ → ℝ} {L3 : ℝ}
    {K2 : ℝ → (Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ}
    {K1 : ℝ → (Fin 1 → ℝ) → Fin 1 → ℝ}
    {K0 : ℝ → (Fin 1 → ℝ) → ℝ}
    {st sr : Set ℝ} (hst_open : IsOpen st) (hst_conn : IsPreconnected st) (hst_ne : st.Nonempty)
    (hsr_open : IsOpen sr) (hsr_conn : IsPreconnected sr) (hsr_ne : sr.Nonempty)
    (hsr_nz : ∀ r ∈ sr, r ≠ 0)
    (hK2_diff : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun ρ ↦ K2 t ![ρ] 0 0) r)
    (hK1_diff : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun ρ ↦ K1 t ![ρ] 0) r)
    (hK2_t : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun τ ↦ K2 τ ![r] 0 0) t)
    (hK2_tt : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (deriv fun τ ↦ K2 τ ![r] 0 0) t)
    (hK1_t : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun τ ↦ K1 τ ![r] 0) t)
    (hK1_tt : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (deriv fun τ ↦ K1 τ ![r] 0) t)
    (hK0_diff : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ K0 p.1 ![p.2]) (t, r))
    (hVr : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (V t) r)
    (hpde : ∀ t ∈ st, ∀ r ∈ sr,
      IsQfiPdeSol K2 K1 K0 (fun τ x ↦ effectiveCentralPotential V L3 τ (x 0)) t ![r]) :
    ∃ g1 g2 : ℝ → ℝ,
      (∀ t ∈ st, DifferentiableAt ℝ g1 t ∧ DifferentiableAt ℝ (deriv g1) t ∧
        DifferentiableAt ℝ g2 t) ∧
      (∀ t ∈ st, ∀ r ∈ sr,
        (∀ a b : Fin 1, K2 t ![r] a b = oneDK2 g1 t ![r] a b) ∧
        (∀ a : Fin 1, K1 t ![r] a = oneDK1 g1 g2 t ![r] a)) ∧
      (((∀ t ∈ st, g1 t = 0) → (∀ t ∈ st, g2 t ≠ 0) →
        ∃ g htilde : ℝ → ℝ, ∀ t ∈ st, ∀ r ∈ sr,
          V t r = lfiCentralPotential g2 g L3 t r + htilde t ∧
            ∀ v : ℝ, qfiValue K2 K1 K0 t ![r] ![v] = lfiFirstIntegral g2 g t r v) ∧
      ((∀ t ∈ st, g1 t ≠ 0) →
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ t ∈ st, 0 < ε * g1 t) ∧
          (∀ t₀ ∈ st, ∀ r₀ ∈ sr,
            let g1' : ℝ → ℝ := fun τ ↦ ε * g1 τ
            let g2' : ℝ → ℝ := fun τ ↦ ε * g2 τ
            let h : ℝ → ℝ := qfiIntegralArg g1' g2' t₀
            ∃ (st' sr' : Set ℝ) (F gtilde : ℝ → ℝ),
              IsOpen st' ∧ IsPreconnected st' ∧ t₀ ∈ st' ∧ st' ⊆ st ∧
              IsOpen sr' ∧ IsPreconnected sr' ∧ r₀ ∈ sr' ∧ sr' ⊆ sr ∧
              ∀ t ∈ st', ∀ r ∈ sr',
                V t r = qfiCentralPotential g1' g2' h F L3 t r + gtilde t ∧
                  ∀ v : ℝ, ε * qfiValue K2 K1 K0 t ![r] ![v] =
                    qfiFirstIntegral g1' g2' h F t r v) ∧
          (∀ t₀ ∈ st,
            let g1' : ℝ → ℝ := fun τ ↦ ε * g1 τ
            let g2' : ℝ → ℝ := fun τ ↦ ε * g2 τ
            let h : ℝ → ℝ := qfiIntegralArg g1' g2' t₀
            (∀ u : ℝ, IsPreconnected {τ ∈ st | Real.sqrt (g1' τ) * (u - h τ) ∈ sr}) →
            ∃ F gtilde : ℝ → ℝ, ∀ t ∈ st, ∀ r ∈ sr,
              V t r = qfiCentralPotential g1' g2' h F L3 t r + gtilde t ∧
                ∀ v : ℝ, ε * qfiValue K2 K1 K0 t ![r] ![v] =
                  qfiFirstIntegral g1' g2' h F t r v))) := by
  obtain ⟨r_base, hr_base⟩ := hsr_ne
  obtain ⟨g1, g2, hK21⟩ := exists_oneDK2_oneDK1_of_isQfiPdeSol hst_open hsr_open hsr_conn
    ⟨r_base, hr_base⟩ hK2_diff hK1_diff
    (fun t ht r hr ↦ (isQfiPdeSol_iff.mp (hpde t ht r hr)).1)
    (fun t ht r hr ↦ (isQfiPdeSol_iff.mp (hpde t ht r hr)).2.1)
  have hg1_ev : ∀ t ∈ st, g1 =ᶠ[𝓝 t] fun τ ↦ K2 τ ![r_base] 0 0 := fun t ht ↦
    Filter.eventually_of_mem (hst_open.mem_nhds ht) fun τ hτ ↦ by
      have h := (hK21 τ hτ r_base hr_base).1 0 0
      rw [oneDK2_apply] at h; exact h.symm
  have hg1_d : ∀ t ∈ st, DifferentiableAt ℝ g1 t := fun t ht ↦
    (hK2_t t ht r_base hr_base).congr_of_eventuallyEq (hg1_ev t ht)
  have hdg1_ev : ∀ t ∈ st, deriv g1 =ᶠ[𝓝 t] deriv (fun τ ↦ K2 τ ![r_base] 0 0) := fun t ht ↦
    Filter.eventually_of_mem (hst_open.mem_nhds ht) fun τ hτ ↦ (hg1_ev τ hτ).deriv_eq
  have hg1'_d : ∀ t ∈ st, DifferentiableAt ℝ (deriv g1) t := fun t ht ↦
    (hK2_tt t ht r_base hr_base).congr_of_eventuallyEq (hdg1_ev t ht)
  have hg2_ev : ∀ t ∈ st, g2 =ᶠ[𝓝 t]
      fun τ ↦ K1 τ ![r_base] 0 + deriv g1 τ * r_base := fun t ht ↦
    Filter.eventually_of_mem (hst_open.mem_nhds ht) fun τ hτ ↦ by
      have h := (hK21 τ hτ r_base hr_base).2 0
      rw [oneDK1_apply] at h; simp only [Matrix.cons_val_zero] at h; linarith
  have hg2_d : ∀ t ∈ st, DifferentiableAt ℝ g2 t := fun t ht ↦
    ((hK1_t t ht r_base hr_base).fun_add ((hg1'_d t ht).mul_const r_base)).congr_of_eventuallyEq
      (hg2_ev t ht)
  let K0_1 : ℝ → ℝ → ℝ := fun τ ρ ↦ K0 τ ![ρ]
  let U : ℝ → ℝ → ℝ := effectiveCentralPotential V L3
  have hUr : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (U t) r := fun t ht r hr ↦ by
    have h1 : DifferentiableAt ℝ (fun ρ : ℝ ↦ L3 ^ 2 / (2 * ρ ^ 2)) r :=
      (differentiableAt_const _).fun_div (((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hsr_nz r hr)))
    exact h1.fun_add (hVr t ht r hr)
  have hpde1 : ∀ t ∈ st, ∀ r ∈ sr, IsOneDQfiPdeSol g1 g2 K0_1 U t r := fun t ht r hr ↦ by
    apply (isQfiPdeSol_oneD_iff (hg1'_d t ht) (hg2_d t ht)).mp
    obtain ⟨_, _, hlin, hsc⟩ := isQfiPdeSol_iff.mp (hpde t ht r hr)
    rw [isQfiPdeSol_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [qfiSymmetrizedCurlEq_iff]; intro a b c
      obtain rfl := Fin.eq_zero a; obtain rfl := Fin.eq_zero b; obtain rfl := Fin.eq_zero c
      have hcd : coordDeriv 0 (fun τ x ↦ oneDK2 g1 τ x 0 0) t ![r] = 0 := by
        rw [coordDeriv_def]; simp [oneDK2_apply]
      linarith
    · rw [qfiTimeMixedEq_iff]; intro a b
      obtain rfl := Fin.eq_zero a; obtain rfl := Fin.eq_zero b
      have ht_d : timeDeriv (fun τ x ↦ oneDK2 g1 τ x 0 0) t ![r] = deriv g1 t := by
        rw [timeDeriv_def]; simp [oneDK2_apply]
      have hx_d : coordDeriv 0 (fun τ x ↦ oneDK1 g1 g2 τ x 0) t ![r] = -deriv g1 t := by
        rw [coordDeriv_def]
        have hfun : (fun τ : ℝ ↦
              oneDK1 g1 g2 t (![r] + τ • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) 0) =
            fun τ : ℝ ↦ -deriv g1 t * r + g2 t + (-deriv g1 t) * τ := by
          ext τ; simp only [oneDK1_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Pi.single_eq_same, mul_one]; ring
        rw [hfun]
        exact (((hasDerivAt_id' (0 : ℝ)).const_mul (-deriv g1 t)).const_add
          (-deriv g1 t * r + g2 t)).congr_deriv (by ring) |>.deriv
      linarith
    · rw [qfiLinearEq_iff] at hlin ⊢; intro a; obtain rfl := Fin.eq_zero a
      have hlin0 := hlin 0
      have hev_K1 : (fun τ ↦ K1 τ ![r] 0) =ᶠ[𝓝 t] fun τ ↦ oneDK1 g1 g2 τ ![r] 0 :=
        Filter.eventually_of_mem (hst_open.mem_nhds ht) fun τ hτ ↦ (hK21 τ hτ r hr).2 0
      have ht_eq : timeDeriv (fun τ x ↦ K1 τ x 0) t ![r] =
          timeDeriv (fun τ x ↦ oneDK1 g1 g2 τ x 0) t ![r] := by
        rw [timeDeriv_def, timeDeriv_def]; exact hev_K1.deriv_eq
      have hK2_eq : K2 t ![r] 0 0 = oneDK2 g1 t ![r] 0 0 := (hK21 t ht r hr).1 0 0
      have hK0_eq_fn : (fun τ (x : Fin 1 → ℝ) ↦ K0_1 τ (x 0)) = K0 := by
        ext τ x; dsimp only [K0_1]
        have hx : ![x 0] = x := by ext i; obtain rfl := Fin.eq_zero i; rfl
        rw [hx]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hlin0 ⊢
      rwa [← ht_eq, ← hK2_eq, hK0_eq_fn]
    · rw [qfiScalarEq_iff] at hsc ⊢
      have hK1_eq : K1 t ![r] 0 = oneDK1 g1 g2 t ![r] 0 := (hK21 t ht r hr).2 0
      have hK0_eq_fn : (fun τ (x : Fin 1 → ℝ) ↦ K0_1 τ (x 0)) = K0 := by
        ext τ x; dsimp only [K0_1]
        have hx : ![x 0] = x := by ext i; obtain rfl := Fin.eq_zero i; rfl
        rw [hx]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsc ⊢
      rwa [← hK1_eq, hK0_eq_fn]
  have hqfi_eq : ∀ t ∈ st, ∀ r ∈ sr, ∀ v : ℝ,
      qfiValue K2 K1 K0 t ![r] ![v] = oneDQfi g1 g2 K0_1 t r v := fun t ht r hr v ↦ by
    rw [oneDQfi_eq_qfiValue, qfiValue_def, qfiValue_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      (hK21 t ht r hr).1 0 0, (hK21 t ht r hr).2 0, K0_1, Matrix.cons_val_zero]
  have hK0t : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun τ ↦ K0_1 τ r) t := fun t ht r hr ↦ by
    simpa only [Function.comp_def, id_eq] using
      (hK0_diff t ht r hr).comp t ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const r))
  have hK0r : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (K0_1 t) r := fun t ht r hr ↦ by
    simpa only [Function.comp_def, id_eq] using
      (hK0_diff t ht r hr).comp r ((differentiableAt_const t).prodMk (differentiableAt_id (𝕜 := ℝ)))
  have hV_of_U : ∀ t r, V t r = U t r - L3 ^ 2 / (2 * r ^ 2) := fun t r ↦ by
    simpa only [centralPotentialOfEffective_def] using
      (centralPotentialOfEffective_effectiveCentralPotential V L3 t r).symm
  refine ⟨g1, g2, fun t ht ↦ ⟨hg1_d t ht, hg1'_d t ht, hg2_d t ht⟩, hK21, ⟨?_, ?_⟩⟩
  · -- Case a: g1 = 0, g2 ≠ 0
    intro hg1_zero hg2_ne
    have hdg1_zero : ∀ t ∈ st, deriv g1 t = 0 := fun t ht ↦ by
      have hev0 : g1 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hst_open.mem_nhds ht) fun τ hτ ↦ hg1_zero τ hτ
      rw [hev0.deriv_eq, deriv_const]
    have hpde0 : ∀ t ∈ st, ∀ r ∈ sr, IsOneDQfiPdeSol (fun _ ↦ 0) g2 K0_1 U t r := fun t ht r hr ↦ by
      obtain ⟨h1, h2⟩ := isOneDQfiPdeSol_iff.mp (hpde1 t ht r hr)
      have hd2 : deriv^[2] g1 t = 0 := by
        change deriv (deriv g1) t = 0
        have hev1 : deriv g1 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hst_open.mem_nhds ht) fun τ hτ ↦ hdg1_zero τ hτ
        rw [hev1.deriv_eq, deriv_const]
      rw [isOneDQfiPdeSol_iff]
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        deriv_const']
      rw [hg1_zero t ht, hd2] at h1
      rw [hdg1_zero t ht] at h2
      exact ⟨by linarith, by linarith⟩
    obtain ⟨g, htilde, hcls⟩ := lfi_classification_of_isOneDQfiPdeSol hst_open hsr_open hsr_conn
      ⟨r_base, hr_base⟩ hg2_ne (fun t ht ↦ by
        have h1 : DifferentiableAt ℝ (deriv fun τ ↦ K1 τ ![r_base] 0) t :=
          hK1_tt t ht r_base hr_base
        have hdg2_ev0 : deriv g2 =ᶠ[𝓝 t] deriv (fun τ ↦ K1 τ ![r_base] 0) :=
          Filter.eventually_of_mem (hst_open.mem_nhds ht) fun τ hτ ↦ by
            have hev_τ : g2 =ᶠ[𝓝 τ] fun σ ↦ K1 σ ![r_base] 0 :=
              (hg2_ev τ hτ).trans (Filter.eventually_of_mem (hst_open.mem_nhds hτ) fun σ hσ ↦ by
                dsimp only; rw [hdg1_zero σ hσ]; ring)
            exact hev_τ.deriv_eq
        exact h1.congr_of_eventuallyEq hdg2_ev0)
      hK0t hK0r hUr hpde0
    refine ⟨g, htilde, fun t ht r hr ↦ ⟨?_, fun v ↦ ?_⟩⟩
    · rw [hV_of_U, (hcls t ht r hr).2, lfiCentralPotential_def, lfiEffectivePotential_def]; ring
    · rw [hqfi_eq t ht r hr v, oneDQfi_def, (hcls t ht r hr).1, lfiScalarK_def,
        lfiFirstIntegral_def, hg1_zero t ht, hdg1_zero t ht]; ring
  · -- Case b: g1 ≠ 0 on st
    intro hg1_ne
    obtain ⟨t_init, ht_init⟩ := hst_ne
    obtain ⟨ε, hε_sign, hε_pos⟩ := sign_const_of_ne_zero hst_conn
      (fun t ht ↦ (hg1_d t ht).continuousAt.continuousWithinAt) hg1_ne ht_init
    refine ⟨ε, hε_sign, hε_pos, ?_, ?_⟩
    · -- Local flowbox classification around any (t₀, r₀) ∈ st × sr
      intro t₀ ht₀ r₀ hr₀ g1' g2' h
      let K0' : ℝ → ℝ → ℝ := fun τ ρ ↦ ε * K0_1 τ ρ
      have hg1'_pos : ∀ t ∈ st, 0 < g1' t := hε_pos
      have hg1'_d1 : ∀ t ∈ st, DifferentiableAt ℝ g1' t := fun t ht ↦ (hg1_d t ht).const_mul ε
      have hg1'_d2 : ∀ t ∈ st, DifferentiableAt ℝ (deriv g1') t := fun t ht ↦ by
        have hev : deriv g1' =ᶠ[𝓝 t] fun τ ↦ ε * deriv g1 τ :=
          Filter.eventually_of_mem (hst_open.mem_nhds ht) fun τ hτ ↦
            ((hg1_d τ hτ).hasDerivAt.const_mul ε).deriv
        exact ((hg1'_d t ht).const_mul ε).congr_of_eventuallyEq hev
      have hg2'_d1 : ∀ t ∈ st, DifferentiableAt ℝ g2' t := fun t ht ↦ (hg2_d t ht).const_mul ε
      have hh_d : ∀ t ∈ st, HasDerivAt h ((1 / 2 : ℝ) * (g1' t) ^ (-(3 / 2 : ℝ)) * g2' t) t :=
        fun t ht ↦ hasDerivAt_qfiIntegralArg hst_open hst_conn ht₀ ht hg1'_pos
          (fun τ hτ ↦ (hg1'_d1 τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ ↦ (hg2'_d1 τ hτ).continuousAt.continuousWithinAt)
      have hK0'_d : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ K0' p.1 p.2) (t, r) :=
        fun t ht r hr ↦ (hK0_diff t ht r hr).const_mul ε
      have hpde' : ∀ t ∈ st, ∀ r ∈ sr, IsOneDQfiPdeSol g1' g2' K0' U t r := fun t ht r hr ↦
        isOneDQfiPdeSol_smul ε (hg1_d t ht) (hg1'_d t ht) (hg2_d t ht)
          (hK0r t ht r hr) (hK0t t ht r hr)
          (Filter.eventually_of_mem (hst_open.mem_nhds ht) fun τ hτ ↦ hg1_d τ hτ)
          (hpde1 t ht r hr)
      obtain ⟨st', sr', F, gtilde, hst'o, hst'c, ht₀', hst's, hsr'o, hsr'c, hr₀', hsr's, hloc⟩ :=
        qfi_local_classification_of_isOneDQfiPdeSol hst_open hsr_open ht₀ hr₀ hg1'_pos hg1'_d1
          hg1'_d2 hg2'_d1 hh_d hK0'_d hUr hpde'
      refine ⟨st', sr', F, gtilde, hst'o, hst'c, ht₀', hst's, hsr'o, hsr'c, hr₀', hsr's,
        fun t ht r hr ↦ ⟨?_, fun v ↦ ?_⟩⟩
      · rw [hV_of_U, (hloc t ht r hr).2, qfiCentralPotential_def]; ring
      · have hdg1' : deriv g1' t = ε * deriv g1 t :=
          ((hg1_d t (hst's ht)).hasDerivAt.const_mul ε).deriv
        rw [hqfi_eq t (hst's ht) r (hsr's hr) v, oneDQfi_def, qfiFirstIntegral_def]
        have hK0_val := (hloc t ht r hr).1
        dsimp only [K0', g1', g2'] at hK0_val hdg1' ⊢
        rw [qfiScalarK_def] at hK0_val
        rw [hdg1'] at hK0_val ⊢
        linarith
    · -- Global fiberwise classification on st × sr
      intro t₀ ht₀ g1' g2' h hfib
      let K0' : ℝ → ℝ → ℝ := fun τ ρ ↦ ε * K0_1 τ ρ
      have hg1'_pos : ∀ t ∈ st, 0 < g1' t := hε_pos
      have hg1'_d1 : ∀ t ∈ st, DifferentiableAt ℝ g1' t := fun t ht ↦ (hg1_d t ht).const_mul ε
      have hg1'_d2 : ∀ t ∈ st, DifferentiableAt ℝ (deriv g1') t := fun t ht ↦ by
        have hev : deriv g1' =ᶠ[𝓝 t] fun τ ↦ ε * deriv g1 τ :=
          Filter.eventually_of_mem (hst_open.mem_nhds ht) fun τ hτ ↦
            ((hg1_d τ hτ).hasDerivAt.const_mul ε).deriv
        exact ((hg1'_d t ht).const_mul ε).congr_of_eventuallyEq hev
      have hg2'_d1 : ∀ t ∈ st, DifferentiableAt ℝ g2' t := fun t ht ↦ (hg2_d t ht).const_mul ε
      have hh_d : ∀ t ∈ st, HasDerivAt h ((1 / 2 : ℝ) * (g1' t) ^ (-(3 / 2 : ℝ)) * g2' t) t :=
        fun t ht ↦ hasDerivAt_qfiIntegralArg hst_open hst_conn ht₀ ht hg1'_pos
          (fun τ hτ ↦ (hg1'_d1 τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ ↦ (hg2'_d1 τ hτ).continuousAt.continuousWithinAt)
      have hK0'_d : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ K0' p.1 p.2) (t, r) :=
        fun t ht r hr ↦ (hK0_diff t ht r hr).const_mul ε
      have hpde' : ∀ t ∈ st, ∀ r ∈ sr, IsOneDQfiPdeSol g1' g2' K0' U t r := fun t ht r hr ↦
        isOneDQfiPdeSol_smul ε (hg1_d t ht) (hg1'_d t ht) (hg2_d t ht)
          (hK0r t ht r hr) (hK0t t ht r hr)
          (Filter.eventually_of_mem (hst_open.mem_nhds ht) fun τ hτ ↦ hg1_d τ hτ)
          (hpde1 t ht r hr)
      obtain ⟨F, gtilde, hglob⟩ := qfi_classification_of_isOneDQfiPdeSol hst_open hsr_open hsr_conn
        ⟨r_base, hr_base⟩ hg1'_pos hg1'_d1 hg1'_d2 hg2'_d1 hh_d hK0'_d hUr hfib hpde'
      refine ⟨F, gtilde, fun t ht r hr ↦ ⟨?_, fun v ↦ ?_⟩⟩
      · rw [hV_of_U, (hglob t ht r hr).2, qfiCentralPotential_def]; ring
      · have hdg1' : deriv g1' t = ε * deriv g1 t :=
          ((hg1_d t ht).hasDerivAt.const_mul ε).deriv
        rw [hqfi_eq t ht r hr v, oneDQfi_def, qfiFirstIntegral_def]
        have hK0_val := (hglob t ht r hr).1
        dsimp only [K0', g1', g2'] at hK0_val hdg1' ⊢
        rw [qfiScalarK_def] at hK0_val
        rw [hdg1'] at hK0_val ⊢
        linarith

/-- Combined conservation and complete classification theorem for integrable time-dependent central
Newtonian potentials with angular momentum `L₃`:
- **Case a (LFIs)**: $V(t, r) = -\frac{\ddot{g}_2}{2 g_2} r^2 + \frac{\dot{g}}{g_2} r
  - \frac{L_3^2}{2 r^2}$ admits the conserved LFI $I = g_2 \dot{r} - \dot{g}_2 r + g$.
- **Case b (QFIs, arbitrary `g1 ≠ 0` on preconnected `s`)**: for any nonvanishing $g_1$ on `s`
  (with constant sign $\varepsilon \in \{1, -1\}$, $\varepsilon g_1 > 0$),
  `qfiCentralPotential (ε • g1) (ε • g2) h F L3` admits the conserved QFI
  `qfiFirstIntegral (ε • g1) (ε • g2) h F` (equivalently $\varepsilon^{-1}$ times it).
- **Converse classification**: every central potential $V(t, r)$ on `s × sr` (`0 ∉ sr`) whose
  effective 1D radial potential `effectiveCentralPotential V L3` satisfies the 1D direct-method
  PDEs belongs to Case a (when $g_1 = 0, g_2 \neq 0$) or Case b (when $g_1 \neq 0$) up to a
  purely time-dependent gauge function. -/
theorem theorem_integrable_central_potentials {L3 : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) :
    (∀ (g2 g r θ : ℝ → ℝ),
      IsPolarCentralSol (lfiCentralPotential g2 g L3) L3 r θ s →
      (∀ t ∈ s, g2 t ≠ 0) → (∀ t ∈ s, DifferentiableAt ℝ g2 t) →
      (∀ t ∈ s, DifferentiableAt ℝ (deriv g2) t) → (∀ t ∈ s, DifferentiableAt ℝ g t) →
      ∀ t₀ ∈ s, ∀ t₁ ∈ s,
        lfiFirstIntegral g2 g t₀ (r t₀) (deriv r t₀) =
          lfiFirstIntegral g2 g t₁ (r t₁) (deriv r t₁)) ∧
    (∀ (g1 g2 r θ : ℝ → ℝ),
      (∀ t ∈ s, g1 t ≠ 0) → (∀ t ∈ s, DifferentiableAt ℝ g1 t) →
      (∀ t ∈ s, DifferentiableAt ℝ (deriv g1) t) → (∀ t ∈ s, DifferentiableAt ℝ g2 t) →
      s.Nonempty →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ t ∈ s, 0 < ε * g1 t) ∧
        ∀ (h F : ℝ → ℝ),
          IsPolarCentralSol
            (qfiCentralPotential (fun τ ↦ ε * g1 τ) (fun τ ↦ ε * g2 τ) h F L3) L3 r θ s →
          (∀ t ∈ s, HasDerivAt h
            ((1 / 2 : ℝ) * (ε * g1 t) ^ (-(3 / 2 : ℝ)) * (ε * g2 t)) t) →
          (∀ t ∈ s, DifferentiableAt ℝ F
            (qfiSimilarityVar (fun τ ↦ ε * g1 τ) h t (r t))) →
          ∀ t₀ ∈ s, ∀ t₁ ∈ s,
            qfiFirstIntegral (fun τ ↦ ε * g1 τ) (fun τ ↦ ε * g2 τ) h F t₀ (r t₀) (deriv r t₀) =
              qfiFirstIntegral (fun τ ↦ ε * g1 τ) (fun τ ↦ ε * g2 τ) h F t₁ (r t₁) (deriv r t₁)) ∧
    (∀ (V : ℝ → ℝ → ℝ) (K2 : ℝ → (Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ)
        (K1 : ℝ → (Fin 1 → ℝ) → Fin 1 → ℝ) (K0 : ℝ → (Fin 1 → ℝ) → ℝ) (sr : Set ℝ),
      s.Nonempty → IsOpen sr → IsPreconnected sr → sr.Nonempty → (∀ r ∈ sr, r ≠ 0) →
      (∀ t ∈ s, ∀ r ∈ sr, DifferentiableAt ℝ (fun ρ ↦ K2 t ![ρ] 0 0) r) →
      (∀ t ∈ s, ∀ r ∈ sr, DifferentiableAt ℝ (fun ρ ↦ K1 t ![ρ] 0) r) →
      (∀ t ∈ s, ∀ r ∈ sr, DifferentiableAt ℝ (fun τ ↦ K2 τ ![r] 0 0) t) →
      (∀ t ∈ s, ∀ r ∈ sr, DifferentiableAt ℝ (deriv fun τ ↦ K2 τ ![r] 0 0) t) →
      (∀ t ∈ s, ∀ r ∈ sr, DifferentiableAt ℝ (fun τ ↦ K1 τ ![r] 0) t) →
      (∀ t ∈ s, ∀ r ∈ sr, DifferentiableAt ℝ (deriv fun τ ↦ K1 τ ![r] 0) t) →
      (∀ t ∈ s, ∀ r ∈ sr, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ K0 p.1 ![p.2]) (t, r)) →
      (∀ t ∈ s, ∀ r ∈ sr, DifferentiableAt ℝ (V t) r) →
      (∀ t ∈ s, ∀ r ∈ sr,
        IsQfiPdeSol K2 K1 K0 (fun τ x ↦ effectiveCentralPotential V L3 τ (x 0)) t ![r]) →
      ∃ g1 g2 : ℝ → ℝ,
        (∀ t ∈ s, ∀ r ∈ sr,
          (∀ a b : Fin 1, K2 t ![r] a b = oneDK2 g1 t ![r] a b) ∧
          (∀ a : Fin 1, K1 t ![r] a = oneDK1 g1 g2 t ![r] a)) ∧
        (((∀ t ∈ s, g1 t = 0) → (∀ t ∈ s, g2 t ≠ 0) →
          ∃ g htilde : ℝ → ℝ, ∀ t ∈ s, ∀ r ∈ sr,
            V t r = lfiCentralPotential g2 g L3 t r + htilde t ∧
              ∀ v : ℝ, qfiValue K2 K1 K0 t ![r] ![v] = lfiFirstIntegral g2 g t r v) ∧
        ((∀ t ∈ s, g1 t ≠ 0) →
          ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ t ∈ s, 0 < ε * g1 t) ∧
            ∀ t₀ ∈ s, ∀ r₀ ∈ sr,
              let g1' : ℝ → ℝ := fun τ ↦ ε * g1 τ
              let g2' : ℝ → ℝ := fun τ ↦ ε * g2 τ
              let h : ℝ → ℝ := qfiIntegralArg g1' g2' t₀
              ∃ (st' sr' : Set ℝ) (F gtilde : ℝ → ℝ),
                IsOpen st' ∧ IsPreconnected st' ∧ t₀ ∈ st' ∧ st' ⊆ s ∧
                IsOpen sr' ∧ IsPreconnected sr' ∧ r₀ ∈ sr' ∧ sr' ⊆ sr ∧
                ∀ t ∈ st', ∀ r ∈ sr',
                  V t r = qfiCentralPotential g1' g2' h F L3 t r + gtilde t ∧
                    ∀ v : ℝ, ε * qfiValue K2 K1 K0 t ![r] ![v] =
                      qfiFirstIntegral g1' g2' h F t r v))) := by
  refine ⟨fun _ _ _ _ hsol hg2_ne hg2 hg2' hg _ ht₀ _ ht₁ ↦
      lfiFirstIntegral_const_along_polarCentralSol hs_open hs_conn hsol hg2_ne hg2 hg2' hg ht₀ ht₁,
    fun g1 g2 r θ hg1_ne hg1 hg1' hg2 ⟨t_init, ht_init⟩ ↦ ?_,
    fun V K2 K1 K0 sr hs_ne hsr_o hsr_c hsr_ne hsr_nz d1 d2 d3 d4 d5 d6 d7 d8 hpde ↦ ?_⟩
  · obtain ⟨ε, hε, hε_pos⟩ := sign_const_of_ne_zero hs_conn
      (fun t ht ↦ (hg1 t ht).continuousAt.continuousWithinAt) hg1_ne ht_init
    refine ⟨ε, hε, hε_pos, fun h F hsol hh hF t₀ ht₀ t₁ ht₁ ↦ ?_⟩
    have hg1'd : ∀ t ∈ s, DifferentiableAt ℝ (deriv fun τ ↦ ε * g1 τ) t := fun t ht ↦ by
      have hev : deriv (fun τ ↦ ε * g1 τ) =ᶠ[𝓝 t] fun τ ↦ ε * deriv g1 τ :=
        Filter.eventually_of_mem (hs_open.mem_nhds ht) fun τ hτ ↦
          ((hg1 τ hτ).hasDerivAt.const_mul ε).deriv
      exact ((hg1' t ht).const_mul ε).congr_of_eventuallyEq hev
    exact qfiFirstIntegral_const_along_polarCentralSol hs_open hs_conn hsol hε_pos
      (fun t ht ↦ (hg1 t ht).const_mul ε) hg1'd (fun t ht ↦ (hg2 t ht).const_mul ε) hh hF ht₀ ht₁
  · obtain ⟨g1, g2, _, hK21, ha, hb⟩ := centralPotential_classification_of_isQfiPdeSol hs_open
      hs_conn hs_ne hsr_o hsr_c hsr_ne hsr_nz d1 d2 d3 d4 d5 d6 d7 d8 hpde
    exact ⟨g1, g2, hK21, ha, fun hg1_ne ↦ by
      obtain ⟨ε, hε, hpos, hloc, _⟩ := hb hg1_ne
      exact ⟨ε, hε, hpos, hloc⟩⟩

/-- Concrete non-autonomous Case a witness: with $g_2(t) = e^t$, $g(t) = 0$, $L_3 = 1$,
the trajectory $r(t) = e^t$, $\theta(t) = -\frac{1}{2} e^{-2t}$ is an exact `IsPolarCentralSol`
for `lfiCentralPotential` with constant LFI `0`. -/
theorem lfi_timeDependent_witness :
    let g2 : ℝ → ℝ := Real.exp
    let g : ℝ → ℝ := fun _ ↦ 0
    let r : ℝ → ℝ := Real.exp
    let θ : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.exp (-2 * t)
    IsPolarCentralSol (lfiCentralPotential g2 g 1) 1 r θ Set.univ ∧
      (∀ t, lfiFirstIntegral g2 g t (r t) (deriv r t) = 0) := by
  intro g2 g r θ
  have hexp : deriv Real.exp = Real.exp := funext fun t ↦ (Real.hasDerivAt_exp t).deriv
  have h0d : deriv g = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
  have hθd : ∀ t, HasDerivAt θ (Real.exp (-2 * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (-2 : ℝ) * τ) (-2) t :=
      ((hasDerivAt_id t).const_mul (-2 : ℝ)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp (-2 * t)).comp t hlin).const_mul (-(1 / 2 : ℝ))).congr_deriv
      (by ring)
  have hθ_eq : deriv θ = fun t ↦ Real.exp (-2 * t) := funext fun t ↦ (hθd t).deriv
  have hV_der : ∀ t, radialDeriv (lfiCentralPotential g2 g 1) t (r t) =
      -r t + 1 / (r t) ^ 3 := fun t ↦ by
    rw [radialDeriv_def]
    have hV_eq : lfiCentralPotential g2 g 1 t = fun ρ ↦ -(1 / 2 : ℝ) * ρ ^ 2 - 1 / (2 * ρ ^ 2) := by
      ext ρ; rw [lfiCentralPotential_def]
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, g2, g,
        hexp, h0d, zero_div, zero_mul, add_zero, one_pow]
      field_simp [Real.exp_ne_zero t]
    rw [hV_eq]
    have hrne : r t ≠ 0 := Real.exp_ne_zero t
    have h1 := ((hasDerivAt_id' (r t)).fun_pow 2).const_mul (-(1 / 2 : ℝ))
    have h2 := (hasDerivAt_const (r t) (1 : ℝ)).fun_div
      (((hasDerivAt_id' (r t)).fun_pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hrne))
    refine ((h1.fun_sub h2).congr_deriv ?_).deriv
    field_simp [hrne]; ring
  refine ⟨isPolarCentralSol_iff.mpr fun t _ ↦ ?_, fun t ↦ ?_⟩
  · refine ⟨Real.exp_pos t, hexp ▸ Real.hasDerivAt_exp t, hθ_eq ▸ hθd t, ?_, ?_⟩
    · rw [hexp, hθ_eq, hV_der t]
      refine (Real.hasDerivAt_exp t).congr_deriv ?_
      have he : Real.exp t * (Real.exp (-2 * t)) ^ 2 = 1 / (Real.exp t) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]
        congr 1; ring
      dsimp only [r]; linarith
    · rw [hθ_eq]; dsimp only [r]
      rw [← Real.exp_nat_mul, ← Real.exp_add]; convert Real.exp_zero; ring
  · rw [lfiFirstIntegral_def]; simp [g2, g, r, hexp]

/-- Concrete non-autonomous Case b witness: with $g_1(t) = e^{2t}$, $g_2 = 0$, $h = 0$, $F = 0$,
$L_3 = 1$, the trajectory $r(t) = e^t$, $\theta(t) = -\frac{1}{2} e^{-2t}$ is an exact
`IsPolarCentralSol` for `qfiCentralPotential` with constant QFI `0`. -/
theorem qfi_timeDependent_witness :
    let g1 : ℝ → ℝ := fun t ↦ Real.exp (2 * t)
    let g2 : ℝ → ℝ := fun _ ↦ 0
    let h : ℝ → ℝ := fun _ ↦ 0
    let F : ℝ → ℝ := fun _ ↦ 0
    let r : ℝ → ℝ := Real.exp
    let θ : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.exp (-2 * t)
    IsPolarCentralSol (qfiCentralPotential g1 g2 h F 1) 1 r θ Set.univ ∧
      (∀ t, qfiFirstIntegral g1 g2 h F t (r t) (deriv r t) = 0) := by
  intro g1 g2 h F r θ
  have hlin : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ (2 : ℝ) * τ) 2 t := fun t ↦
    ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hg1d : deriv g1 = fun t ↦ 2 * Real.exp (2 * t) := funext fun t ↦
    (((Real.hasDerivAt_exp (2 * t)).comp t (hlin t)).congr_deriv (by ring)).deriv
  have hg1d2 : deriv^[2] g1 = fun t ↦ 4 * Real.exp (2 * t) := funext fun t ↦ by
    change deriv (deriv g1) t = _; rw [hg1d]
    exact ((((Real.hasDerivAt_exp (2 * t)).comp t (hlin t)).const_mul 2).congr_deriv
      (by ring)).deriv
  have hV_eq : qfiCentralPotential g1 g2 h F 1 = lfiCentralPotential Real.exp (fun _ ↦ 0) 1 := by
    ext t ρ; rw [qfiCentralPotential_def, qfiEffectivePotential_def, lfiCentralPotential_def]
    have hexp : deriv Real.exp = Real.exp := funext fun τ ↦ (Real.hasDerivAt_exp τ).deriv
    have h0d : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
    simp only [hg1d, hg1d2, g1, g2, F, h0d, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq, hexp]
    have hne1 : Real.exp (2 * t) ≠ 0 := Real.exp_ne_zero (2 * t)
    have hne2 : Real.exp t ≠ 0 := Real.exp_ne_zero t
    by_cases hρ : ρ = 0
    · simp [hρ]
    · field_simp [hne1, hne2, hρ]; ring
  refine ⟨hV_eq ▸ lfi_timeDependent_witness.1, fun t ↦ ?_⟩
  rw [qfiFirstIntegral_def, hg1d]
  have hexp : deriv Real.exp = Real.exp := funext fun τ ↦ (Real.hasDerivAt_exp τ).deriv
  simp only [g1, g2, F, r, hexp]
  field_simp [Real.exp_ne_zero (2 * t)]; ring

/-- Concrete intended-domain non-vacuity witness for `qfi_classification_of_isOneDQfiPdeSol` on
`st × sr = ℝ × (0, ∞)` with **both** $g_2 \neq 0$ and $L_3 = 1 \neq 0$ (where
`effectiveCentralPotential`
has a centrifugal pole $1 / (2 r^2)$ at $r = 0$): for $g_1 = 1$, $g_2 = 2$, $h(t) = t$, and
$F_0(u) = u^2$, the hypotheses of `qfi_classification_of_isOneDQfiPdeSol` hold globally on
`Set.univ × Set.Ioi 0` via `qfi_fiber_preconnected_Ioi`! -/
theorem qfi_classification_Ioi_witness :
    let g1 : ℝ → ℝ := fun _ ↦ 1
    let g2 : ℝ → ℝ := fun _ ↦ 2
    let h : ℝ → ℝ := id
    let F0 : ℝ → ℝ := fun u ↦ u ^ 2
    let V : ℝ → ℝ → ℝ := qfiCentralPotential g1 g2 h F0 1
    let U : ℝ → ℝ → ℝ := effectiveCentralPotential V 1
    let K0 : ℝ → ℝ → ℝ := qfiScalarK g1 g2 h F0
    g2 0 ≠ 0 ∧
      (∀ u : ℝ, IsPreconnected {τ ∈ (Set.univ : Set ℝ) |
        Real.sqrt (g1 τ) * (u - h τ) ∈ Set.Ioi (0 : ℝ)}) ∧
      (∀ t ∈ (Set.univ : Set ℝ), ∀ r ∈ Set.Ioi (0 : ℝ), IsOneDQfiPdeSol g1 g2 K0 U t r) ∧
      ∃ F gtilde : ℝ → ℝ, ∀ t ∈ (Set.univ : Set ℝ), ∀ r ∈ Set.Ioi (0 : ℝ),
        K0 t r = qfiScalarK g1 g2 h F t r ∧
          U t r = qfiEffectivePotential g1 g2 h F t r + gtilde t := by
  intro g1 g2 h F0 V U K0
  have hg1_pos : ∀ t ∈ (Set.univ : Set ℝ), 0 < g1 t := fun _ _ ↦ one_pos
  have hg1_d : ∀ t ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ g1 t := fun _ _ ↦
    differentiableAt_const 1
  have hg1_d0 : deriv g1 = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
  have hg1'_d : ∀ t ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (deriv g1) t := fun _ _ ↦ by
    rw [hg1_d0]; exact differentiableAt_const 0
  have hg2_d : ∀ t ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ g2 t := fun _ _ ↦
    differentiableAt_const 2
  have hh_d : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt h ((1 / 2 : ℝ) * (g1 t) ^ (-(3 / 2 : ℝ)) * g2 t) t := fun t _ ↦ by
    refine (hasDerivAt_id t).congr_deriv ?_
    simp [g1, g2]
  have hfib : ∀ u : ℝ, IsPreconnected {τ ∈ (Set.univ : Set ℝ) |
      Real.sqrt (g1 τ) * (u - h τ) ∈ Set.Ioi (0 : ℝ)} :=
    qfi_fiber_preconnected_Ioi isPreconnected_univ hg1_pos
      (Or.inl fun _ _ _ _ hle ↦ hle)
  have hU_eq : U = qfiEffectivePotential g1 g2 h F0 := funext fun t ↦ funext fun r ↦
    effectiveCentralPotential_qfiCentralPotential g1 g2 h F0 1 t r
  have hpde : ∀ t ∈ (Set.univ : Set ℝ), ∀ r ∈ Set.Ioi (0 : ℝ), IsOneDQfiPdeSol g1 g2 K0 U t r :=
    fun t ht r _ ↦ by
      rw [hU_eq]
      exact isOneDQfiPdeSol_qfi (hg1_pos t ht) (hg1_d t ht) (hg1'_d t ht) (hg2_d t ht) (hh_d t ht)
        ((differentiableAt_id (𝕜 := ℝ)).fun_pow 2)
  have hK0_d : ∀ t ∈ (Set.univ : Set ℝ), ∀ r ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ K0 p.1 p.2) (t, r) := fun t _ r _ ↦ by
    have heq : (fun p : ℝ × ℝ ↦ K0 p.1 p.2) = fun p : ℝ × ℝ ↦ (p.2 + p.1) ^ 2 + 1 := by
      ext p; dsimp only [K0]; rw [qfiScalarK_def, qfiSimilarityVar_def, hg1_d0]
      simp [g1, g2, h, F0]; ring
    rw [heq]
    exact (((differentiableAt_snd (𝕜 := ℝ)).fun_add
      (differentiableAt_fst (𝕜 := ℝ))).fun_pow 2).add_const 1
  have hUr : ∀ t ∈ (Set.univ : Set ℝ), ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (U t) r :=
    fun t _ r _ ↦ by
      have heq : U t = fun ρ : ℝ ↦ (1 / 2 : ℝ) * (ρ + t) ^ 2 := by
        ext ρ; rw [hU_eq, qfiEffectivePotential_def, qfiSimilarityVar_def, hg1_d0]
        simp [Function.iterate_succ, g1, g2, h, F0, deriv_const']
      rw [heq]
      exact (((differentiableAt_id (𝕜 := ℝ)).add_const t).fun_pow 2).const_mul (1 / 2 : ℝ)
  exact ⟨by norm_num [g2], hfib, hpde, qfi_classification_of_isOneDQfiPdeSol isOpen_univ isOpen_Ioi
    isPreconnected_Ioi ⟨1, one_pos⟩ hg1_pos hg1_d hg1'_d hg2_d hh_d hK0_d hUr hfib hpde⟩

end MainTheorem


end Papers.arxiv_2111_08624
