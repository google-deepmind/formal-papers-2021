module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Alho, Simone Calogero, Astrid
   Liljenberg, "Self-gravitating static balls of power-law elastic matter", arXiv:2104.11131
   (v1), https://arxiv.org/abs/2104.11131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11131.PowerLawDefs
public import Papers.arxiv_2104_11131.LameClassification

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SVK, Quasi-Linear Signorini, and Barotropic Power-Law Fluid Models

Formalization of the Saint Venant–Kirchhoff (``, Section 3.1), Signorini
(``, Section 3.4), and barotropic fluid (``, ``)
material models from `arXiv:2104.11131v2`.

## Main declarations

- **Saint Venant–Kirchhoff (SVK)**: `svkExponents`, `svkAlpha`, `svk_powerLawLinearSystem`,
  `svk_isAdmissiblePowerLaw`, `svk_isLameType`, `svkStoredEnergy_eq`, `svkPrad_eq`, `svkPtan_eq`,
  `svkPrad_diag`, `svkAHat_diag`, `svkDeltaFlat`, `svkDeltaFlat_gt_one`, `svkPrad_diag_pos_iff`,
  and `paperPowerBHat_svk_ne_generalBHat` (concrete `(2.5b)` counterexample).
- **Quasi-linear Signorini**: `sigExponents`, `sigAlpha`, `sig_powerLawLinearSystem`,
  `sig_isAdmissiblePowerLaw`, `sig_not_isLameType`, `sigPrad_eq`, `sigPtan_eq`, `sigPrad_diag`,
  `sigAHat_diag`, `sigDeltaStar`, `sigPrad_diag_pos_iff`, `sigAHat_diag_pos_of_prad_pos`.
- **Barotropic fluids**: `fluidStoredEnergy`, `FluidLinearSystem`, `fluidLinearSystem_nu_eq_half`,
  `fluidLinearSystem_infinite_of_ge_three`, `fluidAlphaTwo`, `fluidLinearSystem_two_iff`,
  `fluidPressureTwo_eq`.

## Source correspondence

- `Power_law_revision.tex` (`arXiv:2104.11131v2`):
  ``, ``, ``, ``, ``,
  ``.

## Formalization Notes

- `paperPowerBHat_svk_ne_generalBHat` falsifies `(2.5b)` on SVK at
  $\kappa = 1, \nu = 1/4, \delta = 1, \eta = 2$.
- Section 3.4 pressure displays (lines 895–897) omit the $\kappa^{-1}$ factor on the LHS.
-/

public section

namespace Papers.arxiv_2104_11131

open Real Finset

private lemma sum_fin_one {β : Type*} [AddCommMonoid β] {m : ℕ} (hm : m = 1)
    (f : Fin m → β) :
    ∑ j : Fin m, f j = f ⟨0, hm ▸ by decide⟩ := by
  rw [← Equiv.sum_comp (finCongr hm).symm, Fin.sum_univ_one]
  rfl

private lemma sum_fin_two {β : Type*} [AddCommMonoid β] {m : ℕ} (hm : m = 2)
    (f : Fin m → β) :
    ∑ j : Fin m, f j = f ⟨0, hm ▸ by decide⟩ + f ⟨1, hm ▸ by decide⟩ := by
  rw [← Equiv.sum_comp (finCongr hm).symm, Fin.sum_univ_two]
  rfl

private lemma sum_fin_three {β : Type*} [AddCommMonoid β] {m : ℕ} (hm : m = 3)
    (f : Fin m → β) :
    ∑ j : Fin m, f j = f ⟨0, hm ▸ by decide⟩ + f ⟨1, hm ▸ by decide⟩ + f ⟨2, hm ▸ by decide⟩ := by
  rw [← Equiv.sum_comp (finCongr hm).symm, Fin.sum_univ_three]
  rfl

/-! ### 1. Saint Venant–Kirchhoff (SVK) Model -/

/-- Exponent specification `(3, 2)` for the Saint Venant–Kirchhoff stored energy `(2.11)`. -/
@[expose] noncomputable def svkExponents : PowerLawExponents where
  m := 2
  hm := le_rfl
  n := fun | 0 => 3 | 1 => 2
  hn_pos j := by fin_cases j <;> decide
  θ := ![-4 / 3, -2 / 3]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all; norm_num
  β j := match j with | 0 => ![-4, -2, 0] | 1 => ![-2, 0]
  hβ_mono j a b hab := by
    fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all; norm_num
  h_singleton j hj := by fin_cases j <;> simp at hj
  h_nontriv_β := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by simp, by simp⟩
  h_gt_one := ⟨⟨0, by decide⟩, by decide⟩

private lemma svk_θ0 : svkExponents.θ ⟨0, by decide⟩ = -4 / 3 := rfl
private lemma svk_θ1 : svkExponents.θ ⟨1, by decide⟩ = -2 / 3 := rfl
private lemma svk_β00 : svkExponents.β ⟨0, by decide⟩ ⟨0, by decide⟩ = -4 := rfl
private lemma svk_β01 : svkExponents.β ⟨0, by decide⟩ ⟨1, by decide⟩ = -2 := rfl
private lemma svk_β02 : svkExponents.β ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 := rfl
private lemma svk_β10 : svkExponents.β ⟨1, by decide⟩ ⟨0, by decide⟩ = -2 := rfl
private lemma svk_β11 : svkExponents.β ⟨1, by decide⟩ ⟨1, by decide⟩ = 0 := rfl

/-- Coefficients $\alpha_{ij}(\nu)$ of the SVK stored energy `(2.11)`. -/
@[expose] noncomputable def svkAlpha (ν : ℝ) (j : Fin svkExponents.m) :
    Fin (svkExponents.n j) → ℝ :=
  fun i ↦ match j.val, i.val with
  | 0, 0 => 3 * (1 - ν) / (8 * (1 + ν))
  | 0, 1 => 3 * ν / (2 * (1 + ν))
  | 0, _ => 3 / (4 * (1 + ν))
  | _, 0 => -3 / 4
  | _, _ => -3 / 2

/-- Active inner index set for SVK block `0`: $I_0 = \{0, 1\}$. -/
theorem svk_activeInner_zero :
    activeInner svkExponents ⟨0, by decide⟩ = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  ext i
  rw [mem_activeInner_iff]
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · simp [svk_β00]
  · simp [svk_β01]
  · simp [svk_β02]
  · exfalso; change _ < 3 at hi; omega

/-- Active inner index set for SVK block `1`: $I_1 = \{0\}$. -/
theorem svk_activeInner_one :
    activeInner svkExponents ⟨1, by decide⟩ = {⟨0, by decide⟩} := by
  ext i
  rw [mem_activeInner_iff]
  rcases i with ⟨_ | _ | _, hi⟩
  · simp [svk_β10]
  · simp [svk_β11]
  · exfalso; change _ < 2 at hi; omega

/-- Active outer block set for SVK: $J = \{0, 1\}$. -/
theorem svk_activeOuter :
    activeOuter svkExponents = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  ext j
  rw [mem_activeOuter_iff]
  rcases j with ⟨_ | _ | _, hj⟩
  · simp [svk_activeInner_zero]
  · simp [svk_activeInner_one]
  · exfalso; change _ < 2 at hj; omega

/-- The SVK coefficients satisfy `(2.1a)`–`(2.1b)` for every $\nu \ne -1$. -/
theorem svk_powerLawLinearSystem {ν : ℝ} (hν : 1 + ν ≠ 0) :
    PowerLawLinearSystem svkExponents ν (svkAlpha ν) where
  sum_theta := by
    rw [sum_fin_two (rfl : svkExponents.m = 2),
      sum_fin_three (rfl : svkExponents.n ⟨0, by decide⟩ = 3),
      sum_fin_two (rfl : svkExponents.n ⟨1, by decide⟩ = 2)]
    simp only [svk_θ0, svk_θ1, svkAlpha]
    field_simp [hν]; ring
  sum_theta_sq := by
    rw [sum_fin_two (rfl : svkExponents.m = 2),
      sum_fin_three (rfl : svkExponents.n ⟨0, by decide⟩ = 3),
      sum_fin_two (rfl : svkExponents.n ⟨1, by decide⟩ = 2)]
    simp only [svk_θ0, svk_θ1, svkAlpha]
    field_simp [hν]; ring
  sum_beta_sq := by
    rw [sum_fin_two (rfl : svkExponents.m = 2),
      sum_fin_three (rfl : svkExponents.n ⟨0, by decide⟩ = 3),
      sum_fin_two (rfl : svkExponents.n ⟨1, by decide⟩ = 2)]
    simp only [svk_β00, svk_β01, svk_β02, svk_β10, svk_β11, svkAlpha]
    field_simp [hν]; ring
  iso_block j := by
    rcases j with ⟨_ | _ | _, hj⟩
    · rw [sum_fin_three (rfl : svkExponents.n ⟨0, by decide⟩ = 3)]
      simp only [svk_θ0, svk_β00, svk_β01, svk_β02, svkAlpha]
      field_simp [hν]; ring
    · change ∑ i : Fin (svkExponents.n ⟨1, by decide⟩),
        svkAlpha ν ⟨1, by decide⟩ i *
          (svkExponents.θ ⟨1, by decide⟩ - svkExponents.β ⟨1, by decide⟩ i) = 0
      rw [sum_fin_two (rfl : svkExponents.n ⟨1, by decide⟩ = 2)]
      simp only [svk_θ1, svk_β10, svk_β11, svkAlpha]
      norm_num
    · exfalso; change _ < 2 at hj; omega

/-- SVK satisfies Definition 1 (`IsAdmissiblePowerLaw`) on `(0, 1/2)`. -/
theorem svk_isAdmissiblePowerLaw : IsAdmissiblePowerLaw svkExponents := by
  rw [isAdmissiblePowerLaw_iff]
  refine ⟨Set.Ioo (0 : ℝ) (1 / 2), isIntervalInPoissonRange_Ioo (by norm_num) (by norm_num) le_rfl,
    fun ν ⟨hν0, hν2⟩ ↦ ⟨svkAlpha ν, fun j i ↦ ?_, svk_powerLawLinearSystem (by linarith)⟩⟩
  rcases j with ⟨_ | _ | _, hj⟩
  · rcases i with ⟨_ | _ | _ | _, hi⟩
    · dsimp only [svkAlpha]; exact div_ne_zero (by linarith) (by linarith)
    · dsimp only [svkAlpha]; exact div_ne_zero (by linarith) (by linarith)
    · dsimp only [svkAlpha]; exact div_ne_zero (by linarith) (by linarith)
    · exfalso; change _ < 3 at hi; omega
  · rcases i with ⟨_ | _ | _, hi⟩
    · dsimp only [svkAlpha]; norm_num
    · dsimp only [svkAlpha]; norm_num
    · exfalso; change _ < 2 at hi; omega
  · exfalso; change _ < 2 at hj; omega

private lemma svk_powerLawLinearSystem_unique {ν : ℝ} (hν : 1 + ν ≠ 0)
    {α : (j : Fin svkExponents.m) → Fin (svkExponents.n j) → ℝ}
    (h : PowerLawLinearSystem svkExponents ν α) : α = svkAlpha ν := by
  have h1 := h.sum_theta
  have h2 := h.sum_theta_sq
  have h3 := h.sum_beta_sq
  have h4 := h.iso_block ⟨0, by decide⟩
  have h5 := h.iso_block ⟨1, by decide⟩
  rw [sum_fin_two (rfl : svkExponents.m = 2),
    sum_fin_three (rfl : svkExponents.n ⟨0, by decide⟩ = 3),
    sum_fin_two (rfl : svkExponents.n ⟨1, by decide⟩ = 2)] at h1 h2 h3
  rw [sum_fin_three (rfl : svkExponents.n ⟨0, by decide⟩ = 3)] at h4
  change ∑ i : Fin (svkExponents.n ⟨1, by decide⟩),
    α ⟨1, by decide⟩ i *
      (svkExponents.θ ⟨1, by decide⟩ - svkExponents.β ⟨1, by decide⟩ i) = 0 at h5
  rw [sum_fin_two (rfl : svkExponents.n ⟨1, by decide⟩ = 2)] at h5
  simp only [svk_θ0, svk_θ1, svk_β00, svk_β01, svk_β02, svk_β10, svk_β11] at h1 h2 h3 h4 h5
  have ha10 : α ⟨1, by decide⟩ ⟨0, by decide⟩ = -3 / 4 := by linarith
  have ha11 : α ⟨1, by decide⟩ ⟨1, by decide⟩ = -3 / 2 := by linarith
  have ha00 : α ⟨0, by decide⟩ ⟨0, by decide⟩ = 3 * (1 - ν) / (8 * (1 + ν)) := by
    have hm : 8 * α ⟨0, by decide⟩ ⟨0, by decide⟩ = 3 * (1 - ν) / (1 + ν) := by linarith
    field_simp [hν] at hm ⊢; linarith
  have ha01 : α ⟨0, by decide⟩ ⟨1, by decide⟩ = 3 * ν / (2 * (1 + ν)) := by
    have hm : 4 * α ⟨0, by decide⟩ ⟨1, by decide⟩ = 3 - 3 * (1 - ν) / (1 + ν) := by
      linarith [show 8 * α ⟨0, by decide⟩ ⟨0, by decide⟩ = 3 * (1 - ν) / (1 + ν) by linarith]
    field_simp [hν] at hm ⊢; linarith
  have ha02 : α ⟨0, by decide⟩ ⟨2, by decide⟩ = 3 / (4 * (1 + ν)) := by
    have hm : 8 * α ⟨0, by decide⟩ ⟨2, by decide⟩ =
        9 - 8 * α ⟨0, by decide⟩ ⟨0, by decide⟩ - 8 * α ⟨0, by decide⟩ ⟨1, by decide⟩ := by
      linarith
    rw [ha00, ha01] at hm
    field_simp [hν] at hm ⊢; linarith
  ext j i
  rcases j with ⟨_ | _ | _, hj⟩
  · rcases i with ⟨_ | _ | _ | _, hi⟩
    · exact ha00
    · exact ha01
    · exact ha02
    · exfalso; change _ < 3 at hi; omega
  · rcases i with ⟨_ | _ | _, hi⟩
    · exact ha10
    · exact ha11
    · exfalso; change _ < 2 at hi; omega
  · exfalso; change _ < 2 at hj; omega

/-- The Saint Venant–Kirchhoff stored energy `(2.11)` is of Lamé type (Section 2.2). -/
theorem svk_isLameType : IsLameType svkExponents := by
  obtain ⟨V, hV, hsol⟩ := isAdmissiblePowerLaw_iff.mp svk_isAdmissiblePowerLaw
  rw [isLameType_def]
  refine ⟨svk_isAdmissiblePowerLaw, V, hV, fun ν hν ↦ ?_⟩
  obtain ⟨α, hnz, hsys⟩ := hsol ν hν
  have h1ν : 1 + ν ≠ 0 := by linarith [((isIntervalInPoissonRange_iff.mp hV).2.2 hν).1]
  refine ⟨α, ⟨hnz, hsys⟩, fun α' ⟨_, hsys'⟩ ↦ ?_⟩
  exact (svk_powerLawLinearSystem_unique h1ν hsys').trans
    (svk_powerLawLinearSystem_unique h1ν hsys).symm

/-- SVK stored energy `(2.11)` equals `powerStoredEnergy svkExponents κ (svkAlpha ν)`. -/
theorem svkStoredEnergy_eq (κ ν : ℝ) {δ η : ℝ} (hν : 1 + ν ≠ 0) :
    powerStoredEnergy svkExponents κ (svkAlpha ν) δ η =
      κ * (η ^ (-4 / 3 : ℝ) * (3 * (1 - ν) / (8 * (1 + ν)) * (δ / η) ^ (-4 : ℝ) +
          3 * ν / (2 * (1 + ν)) * (δ / η) ^ (-2 : ℝ) + 3 / (4 * (1 + ν))) +
        η ^ (-2 / 3 : ℝ) * (-(3 / 4) * (δ / η) ^ (-2 : ℝ) - 3 / 2) + 9 / 8) := by
  rw [powerStoredEnergy_def, sum_fin_two (rfl : svkExponents.m = 2),
    sum_fin_two (rfl : svkExponents.m = 2),
    sum_fin_three (rfl : svkExponents.n ⟨0, by decide⟩ = 3),
    sum_fin_two (rfl : svkExponents.n ⟨1, by decide⟩ = 2),
    sum_fin_three (rfl : svkExponents.n ⟨0, by decide⟩ = 3),
    sum_fin_two (rfl : svkExponents.n ⟨1, by decide⟩ = 2)]
  simp only [svk_θ0, svk_θ1, svk_β00, svk_β01, svk_β02, svk_β10, svk_β11, svkAlpha,
    Real.rpow_zero, mul_one]
  congr 1
  have hsum : 3 * (1 - ν) / (8 * (1 + ν)) + 3 * ν / (2 * (1 + ν)) +
      3 / (4 * (1 + ν)) + (-3 / 4 + -3 / 2) = -9 / 8 := by field_simp [hν]; ring
  linarith

/-- Explicit SVK radial pressure (`Section 3.1`, line 527). -/
theorem svkPrad_eq (κ ν δ η : ℝ) :
    powerPrad svkExponents κ (svkAlpha ν) δ η =
      κ * (η ^ (-1 / 3 : ℝ) * (-(3 * (1 - ν) / (2 * (1 + ν))) * (δ / η) ^ (-3 : ℝ) -
          3 * ν / (1 + ν) * (δ / η) ^ (-1 : ℝ)) +
        3 / 2 * η ^ (1 / 3 : ℝ) * (δ / η) ^ (-1 : ℝ)) := by
  rw [powerPrad_def, sum_fin_two (rfl : svkExponents.m = 2),
    sum_fin_three (rfl : svkExponents.n ⟨0, by decide⟩ = 3),
    sum_fin_two (rfl : svkExponents.n ⟨1, by decide⟩ = 2)]
  simp only [svk_θ0, svk_θ1, svk_β00, svk_β01, svk_β02, svk_β10, svk_β11, svkAlpha]
  rw [show (1 : ℝ) + -4 = -3 by norm_num, show (1 : ℝ) + -2 = -1 by norm_num,
    show (1 : ℝ) + -4 / 3 = -1 / 3 by norm_num, show (1 : ℝ) + -2 / 3 = 1 / 3 by norm_num]
  by_cases hν : 1 + ν = 0
  · have hν' : ν = -1 := by linarith
    subst hν'; simp only [add_neg_cancel, mul_zero, div_zero, neg_zero, zero_mul, zero_add,
      sub_zero]; ring
  · field_simp [hν]; ring

/-- Explicit SVK tangential pressure (`Section 3.1`, line 528). -/
theorem svkPtan_eq (κ ν δ η : ℝ) :
    powerPtan svkExponents κ (svkAlpha ν) δ η =
      κ * (η ^ (-1 / 3 : ℝ) * (-(3 * ν / (2 * (1 + ν))) * (δ / η) ^ (-1 : ℝ) -
          3 / (2 * (1 + ν)) * (δ / η)) +
        3 / 2 * η ^ (1 / 3 : ℝ) * (δ / η)) := by
  rw [powerPtan_def, sum_fin_two (rfl : svkExponents.m = 2),
    sum_fin_three (rfl : svkExponents.n ⟨0, by decide⟩ = 3),
    sum_fin_two (rfl : svkExponents.n ⟨1, by decide⟩ = 2)]
  simp only [svk_θ0, svk_θ1, svk_β00, svk_β01, svk_β02, svk_β10, svk_β11, svkAlpha]
  rw [show (1 : ℝ) + -2 = -1 by norm_num, show (1 : ℝ) + 0 = 1 by norm_num,
    show (1 : ℝ) + -4 / 3 = -1 / 3 by norm_num, show (1 : ℝ) + -2 / 3 = 1 / 3 by norm_num,
    Real.rpow_one]
  by_cases hν : 1 + ν = 0
  · have hν' : ν = -1 := by linarith
    subst hν'; simp only [add_neg_cancel, mul_zero, div_zero, neg_zero, zero_mul, zero_add,
      sub_zero]; ring
  · field_simp [hν]; ring

/-- SVK center pressure at $\delta = \eta = \delta_c > 0$ (`Section 3.1`, line 536). -/
theorem svkPrad_diag (κ ν : ℝ) (hν : 1 + ν ≠ 0) {δc : ℝ} (hδ : 0 < δc) :
    powerPrad svkExponents κ (svkAlpha ν) δc δc =
      κ * (3 * (δc ^ (2 / 3 : ℝ) - 1) / (2 * δc ^ (1 / 3 : ℝ))) := by
  rw [svkPrad_eq κ ν δc δc, div_self hδ.ne', Real.one_rpow, Real.one_rpow]
  have hinv : δc ^ (-1 / 3 : ℝ) = (δc ^ (1 / 3 : ℝ))⁻¹ := by
    rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hδ.le]
  have hsq : δc ^ (2 / 3 : ℝ) = (δc ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [sq, ← Real.rpow_add hδ]; norm_num
  rw [hinv, hsq]
  field_simp [hν, (Real.rpow_pos_of_pos hδ (1 / 3)).ne']
  ring

/-- SVK center hyperbolicity coefficient $\widehat{a}(\delta_c, \delta_c)$ (`line 537`). -/
theorem svkAHat_diag (κ ν : ℝ) (hν : 1 + ν ≠ 0) {δc : ℝ} (hδ : 0 < δc) :
    powerAHat svkExponents κ (svkAlpha ν) δc δc =
      κ * (3 * (3 - ν - (1 + ν) * δc ^ (2 / 3 : ℝ)) / (2 * (1 + ν) * δc ^ (4 / 3 : ℝ))) := by
  have ha0 : powerAHat svkExponents κ (svkAlpha ν) δc δc =
      κ * (δc ^ (-4 / 3 : ℝ) * (9 * (1 - ν) / (2 * (1 + ν)) + 3 * ν / (1 + ν)) -
        3 / 2 * δc ^ (-2 / 3 : ℝ)) := by
    rw [powerAHat_def, svk_activeOuter, Finset.sum_pair (by decide),
      svk_activeInner_zero, svk_activeInner_one, Finset.sum_pair (by decide),
      Finset.sum_singleton, div_self hδ.ne']
    simp only [svk_θ0, svk_θ1, svk_β00, svk_β01, svk_β10, svkAlpha, Real.one_rpow, mul_one]
    field_simp [hν]; ring
  rw [ha0]
  have hpow : δc ^ (-2 / 3 : ℝ) = δc ^ (-4 / 3 : ℝ) * δc ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hδ]; norm_num
  have hinv : δc ^ (-4 / 3 : ℝ) = (δc ^ (4 / 3 : ℝ))⁻¹ := by
    rw [show (-4 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num, Real.rpow_neg hδ.le]
  rw [hpow, hinv]
  field_simp [hν, (Real.rpow_pos_of_pos hδ (4 / 3)).ne']
  ring

/-- Concrete counterexample to `(2.5b)` (`paperPowerBHat`) on the SVK model at
$\kappa = 1, \nu = 1/4, \delta = 1, \eta = 2$. -/
theorem paperPowerBHat_svk_ne_generalBHat :
    paperPowerBHat svkExponents 1 (svkAlpha (1 / 4)) 1 2 ≠
      generalBHat (powerPrad svkExponents 1 (svkAlpha (1 / 4)))
        (powerPtan svkExponents 1 (svkAlpha (1 / 4))) 1 2 := by
  have hiso := (svk_powerLawLinearSystem (ν := 1 / 4) (by norm_num)).iso_block
  rw [generalBHat_powerStoredEnergy_eq svkExponents 1 hiso one_pos two_pos (by norm_num)]
  intro heq
  have hdiff := paperPowerBHat_sub_powerBHat svkExponents 1 (svkAlpha (1 / 4))
    (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 2)
  rw [heq, sub_self, svk_activeOuter, Finset.sum_pair (by decide),
    svk_activeInner_zero, svk_activeInner_one, Finset.sum_pair (by decide),
    Finset.sum_singleton] at hdiff
  simp only [svk_θ0, svk_θ1, svk_β00, svk_β01, svk_β10, svkAlpha] at hdiff
  norm_num at hdiff
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-4 / 3 : ℝ) := by positivity
  have h22 : (2 : ℝ) ^ (-2 / 3 : ℝ) = (2 : ℝ) ^ (-4 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add two_pos]; norm_num
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
  nlinarith

/-- Critical hyperbolicity threshold $\Delta_\flat = ((3 - \nu)/(1 + \nu))^{3/2}$ for SVK. -/
noncomputable def svkDeltaFlat (ν : ℝ) : ℝ :=
  ((3 - ν) / (1 + ν)) ^ (3 / 2 : ℝ)

theorem svkDeltaFlat_def (ν : ℝ) :
    svkDeltaFlat ν = ((3 - ν) / (1 + ν)) ^ (3 / 2 : ℝ) := by rfl

/-- For every Poisson ratio $\nu \in (-1, 1/2]$, $1 < \Delta_\flat(\nu)$. -/
theorem svkDeltaFlat_gt_one {ν : ℝ} (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2) :
    1 < svkDeltaFlat ν := by
  rw [svkDeltaFlat_def]
  have hbase : 1 < (3 - ν) / (1 + ν) := by rw [one_lt_div (by linarith)]; linarith
  exact Real.one_lt_rpow hbase (by norm_num)

/-- Positivity of SVK center pressure holds if and only if $\delta_c > 1$. -/
theorem svkPrad_diag_pos_iff {κ ν δc : ℝ} (hκ : 0 < κ) (hν : -1 < ν) (hδ : 0 < δc) :
    0 < powerPrad svkExponents κ (svkAlpha ν) δc δc ↔ 1 < δc := by
  rw [svkPrad_diag κ ν (by linarith) hδ]
  have hden : 0 < 2 * δc ^ (1 / 3 : ℝ) := mul_pos two_pos (Real.rpow_pos_of_pos hδ _)
  rw [mul_pos_iff_of_pos_left hκ, div_pos_iff_of_pos_right hden]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := Real.rpow_le_rpow hδ.le hle (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.one_rpow] at this
    linarith
  · intro h1
    have := Real.one_lt_rpow h1 (by norm_num : (0 : ℝ) < 2 / 3)
    linarith

/-! ### 2. Signorini Model (``, Section 3.4) -/

/-- Exponent specification `(1, 2, 3)` for the Signorini stored energy `(2.12)`. -/
@[expose] noncomputable def sigExponents : PowerLawExponents where
  m := 3
  hm := by decide
  n := fun | 0 => 1 | 1 => 2 | 2 => 3
  hn_pos j := by fin_cases j <;> decide
  θ := ![-1, -1 / 3, 1 / 3]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  β j := match j with
    | 0 => ![-1]
    | 1 => ![-1, 1]
    | 2 => ![-1, 1, 3]
  hβ_mono j a b hab := by fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all; norm_num
  h_singleton j hj := by
    fin_cases j
    · exact ⟨by norm_num, by simp⟩
    · simp at hj
    · simp at hj
  h_nontriv_β := ⟨⟨1, by decide⟩, ⟨1, by decide⟩, by simp, by simp; norm_num⟩
  h_gt_one := ⟨⟨1, by decide⟩, by decide⟩

private lemma sig_θ0 : sigExponents.θ ⟨0, by decide⟩ = -1 := rfl
private lemma sig_θ1 : sigExponents.θ ⟨1, by decide⟩ = -1 / 3 := rfl
private lemma sig_θ2 : sigExponents.θ ⟨2, by decide⟩ = 1 / 3 := rfl
private lemma sig_β00 : sigExponents.β ⟨0, by decide⟩ ⟨0, by decide⟩ = -1 := rfl
private lemma sig_β10 : sigExponents.β ⟨1, by decide⟩ ⟨0, by decide⟩ = -1 := rfl
private lemma sig_β11 : sigExponents.β ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 := rfl
private lemma sig_β20 : sigExponents.β ⟨2, by decide⟩ ⟨0, by decide⟩ = -1 := rfl
private lemma sig_β21 : sigExponents.β ⟨2, by decide⟩ ⟨1, by decide⟩ = 1 := rfl
private lemma sig_β22 : sigExponents.β ⟨2, by decide⟩ ⟨2, by decide⟩ = 3 := rfl

/-- Coefficients $\alpha_{ij}(\nu, \tau)$ of the Signorini stored energy `(2.12)`. -/
@[expose] noncomputable def sigAlpha (ν τ : ℝ) (j : Fin sigExponents.m) :
    Fin (sigExponents.n j) → ℝ :=
  fun i ↦ match j.val, i.val with
  | 0, _ => (3 * (5 + 8 * ν) - τ * (1 + ν)) / (16 * (1 + ν))
  | 1, 0 => (τ * (1 + ν) - 3 * (1 + 4 * ν)) / (4 * (1 + ν))
  | 1, _ => (τ * (1 + ν) - 3 * (1 + 4 * ν)) / (8 * (1 + ν))
  | _, 0 => 3 / (4 * (1 + ν))
  | _, 1 => (3 + τ * (1 + ν)) / (4 * (1 + ν))
  | _, _ => (3 - τ * (1 + ν)) / (16 * (1 + ν))

/-- The Signorini coefficients satisfy `(2.1a)`–`(2.1b)` for every $\tau \in \mathbb{R}$ and
$\nu \ne -1$. -/
theorem sig_powerLawLinearSystem {ν : ℝ} (τ : ℝ) (hν : 1 + ν ≠ 0) :
    PowerLawLinearSystem sigExponents ν (sigAlpha ν τ) where
  sum_theta := by
    rw [sum_fin_three (rfl : sigExponents.m = 3),
      sum_fin_one (rfl : sigExponents.n ⟨0, by decide⟩ = 1),
      sum_fin_two (rfl : sigExponents.n ⟨1, by decide⟩ = 2),
      sum_fin_three (rfl : sigExponents.n ⟨2, by decide⟩ = 3)]
    simp only [sig_θ0, sig_θ1, sig_θ2, sigAlpha]
    field_simp [hν]; ring
  sum_theta_sq := by
    rw [sum_fin_three (rfl : sigExponents.m = 3),
      sum_fin_one (rfl : sigExponents.n ⟨0, by decide⟩ = 1),
      sum_fin_two (rfl : sigExponents.n ⟨1, by decide⟩ = 2),
      sum_fin_three (rfl : sigExponents.n ⟨2, by decide⟩ = 3)]
    simp only [sig_θ0, sig_θ1, sig_θ2, sigAlpha]
    field_simp [hν]; ring
  sum_beta_sq := by
    rw [sum_fin_three (rfl : sigExponents.m = 3),
      sum_fin_one (rfl : sigExponents.n ⟨0, by decide⟩ = 1),
      sum_fin_two (rfl : sigExponents.n ⟨1, by decide⟩ = 2),
      sum_fin_three (rfl : sigExponents.n ⟨2, by decide⟩ = 3)]
    simp only [sig_β00, sig_β10, sig_β11, sig_β20, sig_β21, sig_β22, sigAlpha]
    field_simp [hν]; ring
  iso_block j := by
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · change ∑ i : Fin (sigExponents.n ⟨0, by decide⟩),
        sigAlpha ν τ ⟨0, by decide⟩ i *
          (sigExponents.θ ⟨0, by decide⟩ - sigExponents.β ⟨0, by decide⟩ i) = 0
      rw [sum_fin_one (rfl : sigExponents.n ⟨0, by decide⟩ = 1)]
      simp only [sig_θ0, sig_β00, sub_self, mul_zero]
    · change ∑ i : Fin (sigExponents.n ⟨1, by decide⟩),
        sigAlpha ν τ ⟨1, by decide⟩ i *
          (sigExponents.θ ⟨1, by decide⟩ - sigExponents.β ⟨1, by decide⟩ i) = 0
      rw [sum_fin_two (rfl : sigExponents.n ⟨1, by decide⟩ = 2)]
      simp only [sig_θ1, sig_β10, sig_β11, sigAlpha]; field_simp [hν]; ring
    · change ∑ i : Fin (sigExponents.n ⟨2, by decide⟩),
        sigAlpha ν τ ⟨2, by decide⟩ i *
          (sigExponents.θ ⟨2, by decide⟩ - sigExponents.β ⟨2, by decide⟩ i) = 0
      rw [sum_fin_three (rfl : sigExponents.n ⟨2, by decide⟩ = 3)]
      simp only [sig_θ2, sig_β20, sig_β21, sig_β22, sigAlpha]; field_simp [hν]; ring
    · exfalso; change _ < 3 at hj; omega

/-- Quasi-linear Signorini ($\tau = 0$) satisfies Definition 1 on `(0, 1/2)`. -/
theorem sig_isAdmissiblePowerLaw : IsAdmissiblePowerLaw sigExponents := by
  rw [isAdmissiblePowerLaw_iff]
  refine ⟨Set.Ioo (0 : ℝ) (1 / 2), isIntervalInPoissonRange_Ioo (by norm_num) (by norm_num) le_rfl,
    fun ν ⟨hν0, hν2⟩ ↦ ⟨sigAlpha ν 0, fun j i ↦ ?_, sig_powerLawLinearSystem 0 (by linarith)⟩⟩
  rcases j with ⟨_ | _ | _ | _, hj⟩ <;> rcases i with ⟨_ | _ | _ | _, hi⟩ <;>
    first | (exfalso; change _ < 3 at hj; omega) | (exfalso; change _ < 1 at hi; omega) |
      (exfalso; change _ < 2 at hi; omega) | (exfalso; change _ < 3 at hi; omega) |
      (dsimp only [sigAlpha]; exact div_ne_zero (by linarith) (by linarith))

/-- The Signorini stored energy `(2.12)` of type `(1, 2, 3)` is not of Lamé type (Section 2.2). -/
theorem sig_not_isLameType : ¬ IsLameType sigExponents := by
  intro hL
  rcases lameType_classification sigExponents hL with ⟨hm, _⟩ | ⟨_, _, hcases⟩
  · exact absurd hm (by decide)
  · rcases hcases with h | h | h | h | h | h | h <;> simp [sigExponents] at h

/-- Explicit quasi-linear Signorini ($\tau = 0$) radial pressure (`Section 3.4`, line 896). -/
theorem sigPrad_eq (κ ν δ η : ℝ) :
    powerPrad sigExponents κ (sigAlpha ν 0) δ η =
      κ * (3 * (1 + 4 * ν) / (8 * (1 + ν)) * η ^ (2 / 3 : ℝ) * (2 - (δ / η) ^ (2 : ℝ)) +
        3 / (16 * (1 + ν)) * η ^ (4 / 3 : ℝ) *
          (-4 + 4 * (δ / η) ^ (2 : ℝ) + 3 * (δ / η) ^ (4 : ℝ)) -
        3 * (5 + 8 * ν) / (16 * (1 + ν))) := by
  rw [powerPrad_def, sum_fin_three (rfl : sigExponents.m = 3),
    sum_fin_one (rfl : sigExponents.n ⟨0, by decide⟩ = 1),
    sum_fin_two (rfl : sigExponents.n ⟨1, by decide⟩ = 2),
    sum_fin_three (rfl : sigExponents.n ⟨2, by decide⟩ = 3)]
  simp only [sig_θ0, sig_θ1, sig_θ2, sig_β00, sig_β10, sig_β11, sig_β20, sig_β21, sig_β22,
    sigAlpha]
  rw [show (1 : ℝ) + -1 = 0 by norm_num, show (1 : ℝ) + -1 / 3 = 2 / 3 by norm_num,
    show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
    show (1 : ℝ) + 3 = 4 by norm_num]
  simp only [Real.rpow_zero]
  by_cases hν : 1 + ν = 0
  · have hν' : ν = -1 := by linarith
    subst hν'; norm_num
  · field_simp [hν]; ring

/-- Explicit quasi-linear Signorini ($\tau = 0$) tangential pressure (`Section 3.4`, line 897). -/
theorem sigPtan_eq (κ ν δ η : ℝ) :
    powerPtan sigExponents κ (sigAlpha ν 0) δ η =
      κ * (3 * (1 + 4 * ν) / (8 * (1 + ν)) * η ^ (2 / 3 : ℝ) * (δ / η) ^ (2 : ℝ) -
        3 / (16 * (1 + ν)) * η ^ (4 / 3 : ℝ) * (-4 + (δ / η) ^ (4 : ℝ)) -
        3 * (5 + 8 * ν) / (16 * (1 + ν))) := by
  rw [powerPtan_def, sum_fin_three (rfl : sigExponents.m = 3),
    sum_fin_one (rfl : sigExponents.n ⟨0, by decide⟩ = 1),
    sum_fin_two (rfl : sigExponents.n ⟨1, by decide⟩ = 2),
    sum_fin_three (rfl : sigExponents.n ⟨2, by decide⟩ = 3)]
  simp only [sig_θ0, sig_θ1, sig_θ2, sig_β00, sig_β10, sig_β11, sig_β20, sig_β21, sig_β22,
    sigAlpha]
  rw [show (1 : ℝ) + -1 = 0 by norm_num, show (1 : ℝ) + -1 / 3 = 2 / 3 by norm_num,
    show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
    show (1 : ℝ) + 3 = 4 by norm_num]
  simp only [Real.rpow_zero]
  by_cases hν : 1 + ν = 0
  · have hν' : ν = -1 := by linarith
    subst hν'; norm_num
  · field_simp [hν]; ring

/-- Quasi-linear Signorini center pressure (`Section 3.4`, line 906). -/
theorem sigPrad_diag (κ ν : ℝ) (hν : 1 + ν ≠ 0) {δc : ℝ} (hδ : 0 < δc) :
    powerPrad sigExponents κ (sigAlpha ν 0) δc δc =
      κ * (3 * (δc ^ (2 / 3 : ℝ) - 1) * (3 * δc ^ (2 / 3 : ℝ) + 8 * ν + 5) /
        (16 * (1 + ν))) := by
  rw [sigPrad_eq, div_self hδ.ne', Real.one_rpow, Real.one_rpow]
  have hsq : δc ^ (4 / 3 : ℝ) = (δc ^ (2 / 3 : ℝ)) ^ 2 := by
    rw [sq, ← Real.rpow_add hδ]; norm_num
  rw [hsq]
  field_simp [hν]; ring

/-- Quasi-linear Signorini center hyperbolicity coefficient (`Section 3.4`, line 907). -/
theorem sigAHat_diag (κ ν : ℝ) (hν : 1 + ν ≠ 0) {δc : ℝ} (hδ : 0 < δc) :
    powerAHat sigExponents κ (sigAlpha ν 0) δc δc =
      κ * (3 * (5 * δc ^ (2 / 3 : ℝ) - 4 * ν - 1) / (4 * (1 + ν) * δc ^ (1 / 3 : ℝ))) := by
  have h1 : activeInner sigExponents ⟨0, by decide⟩ = ∅ := by
    ext i; rw [mem_activeInner_iff]
    rcases i with ⟨_ | _, hi⟩
    · simp [sig_β00]
    · exfalso; change _ < 1 at hi; omega
  have h2 : activeInner sigExponents ⟨1, by decide⟩ = {⟨1, by decide⟩} := by
    ext i; rw [mem_activeInner_iff]
    rcases i with ⟨_ | _ | _, hi⟩
    · simp [sig_β10]
    · rw [sig_β11, Finset.mem_singleton, Fin.ext_iff]; norm_num
    · exfalso; change _ < 2 at hi; omega
  have h3 : activeInner sigExponents ⟨2, by decide⟩ = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext i; rw [mem_activeInner_iff]
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · simp [sig_β20]
    · rw [sig_β21, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]; norm_num
    · rw [sig_β22, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]; norm_num
    · exfalso; change _ < 3 at hi; omega
  have hO : activeOuter sigExponents = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext j; rw [mem_activeOuter_iff]
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · exfalso; change _ < 3 at hj; omega
  rw [powerAHat_def, hO, Finset.sum_pair (by decide), h2, h3, Finset.sum_singleton,
    Finset.sum_pair (by decide), div_self hδ.ne']
  simp only [sig_θ1, sig_θ2, sig_β11, sig_β21, sig_β22, sigAlpha, Real.one_rpow, mul_one]
  have hp1 : δc ^ (-1 / 3 : ℝ) = (δc ^ (1 / 3 : ℝ))⁻¹ := by
    rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hδ.le]
  have hp2 : δc ^ (2 / 3 : ℝ) = (δc ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [sq, ← Real.rpow_add hδ]; norm_num
  rw [hp1, hp2]
  field_simp [hν, (Real.rpow_pos_of_pos hδ (1 / 3)).ne']
  ring

/-- Signorini lower center-pressure threshold $\Delta_* = ((-5 - 8\nu)/3)^{3/2}$ (`line 911`). -/
noncomputable def sigDeltaStar (ν : ℝ) : ℝ :=
  ((-5 - 8 * ν) / 3) ^ (3 / 2 : ℝ)

theorem sigDeltaStar_def (ν : ℝ) : sigDeltaStar ν = ((-5 - 8 * ν) / 3) ^ (3 / 2 : ℝ) := by rfl

/-- Positivity characterization of Signorini center pressure (`Section 3.4`, line 909). -/
theorem sigPrad_diag_pos_iff {κ ν δc : ℝ} (hκ : 0 < κ) (hν : -1 < ν) (hδ : 0 < δc) :
    0 < powerPrad sigExponents κ (sigAlpha ν 0) δc δc ↔
      1 < δc ∨ (ν < -5 / 8 ∧ δc < sigDeltaStar ν) := by
  rw [sigPrad_diag κ ν (by linarith) hδ]
  have hden : 0 < 16 * (1 + ν) := by linarith
  rw [mul_pos_iff_of_pos_left hκ, div_pos_iff_of_pos_right hden]
  have h1iff : (1 : ℝ) < δc ^ (2 / 3 : ℝ) ↔ 1 < δc := by
    constructor
    · intro h; by_contra hle; push Not at hle
      have := Real.rpow_le_rpow hδ.le hle (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.one_rpow] at this; linarith
    · intro h; exact Real.one_lt_rpow h (by norm_num)
  have hlt1 : δc ^ (2 / 3 : ℝ) < 1 ↔ δc < 1 := by
    constructor
    · intro h; by_contra hge; push Not at hge
      have := Real.rpow_le_rpow zero_le_one hge (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.one_rpow] at this; linarith
    · intro h
      have := Real.rpow_lt_rpow hδ.le h (by norm_num : (0 : ℝ) < 2 / 3)
      rwa [Real.one_rpow] at this
  constructor
  · intro h
    rcases lt_trichotomy δc 1 with hlt | rfl | hgt
    · right
      have hp : δc ^ (2 / 3 : ℝ) < 1 := hlt1.mpr hlt
      have hneg : 3 * δc ^ (2 / 3 : ℝ) + 8 * ν + 5 < 0 := by nlinarith
      have hpos_d : 0 < δc ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hδ _
      have hν58 : ν < -5 / 8 := by linarith
      refine ⟨hν58, ?_⟩
      rw [sigDeltaStar_def]
      have hbase : δc ^ (2 / 3 : ℝ) < (-5 - 8 * ν) / 3 := by linarith
      have hr := Real.rpow_lt_rpow hpos_d.le hbase (by norm_num : (0 : ℝ) < 3 / 2)
      rw [← Real.rpow_mul hδ.le] at hr
      norm_num at hr
      exact hr
    · simp at h
    · exact Or.inl hgt
  · rintro (hgt | ⟨hν58, hlt⟩)
    · have h1 : 1 < δc ^ (2 / 3 : ℝ) := h1iff.mpr hgt
      nlinarith
    · have hbase_pos : 0 < (-5 - 8 * ν) / 3 := by linarith
      have hbase_lt1 : (-5 - 8 * ν) / 3 < 1 := by linarith
      have hr := Real.rpow_lt_rpow hδ.le hlt (by norm_num : (0 : ℝ) < 2 / 3)
      rw [sigDeltaStar_def, ← Real.rpow_mul hbase_pos.le] at hr
      norm_num at hr
      have hpos_d : 0 < δc ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hδ _
      have hlt_one : δc ^ (2 / 3 : ℝ) < 1 := hr.trans hbase_lt1
      nlinarith

/-- Remark on line 915: whenever the quasi-linear Signorini center pressure is positive, the center
hyperbolicity condition $\partial_\delta \widehat{p}_{\mathrm{rad}}(\delta_c, \delta_c) > 0$
automatically holds. -/
theorem sigAHat_diag_pos_of_prad_pos {κ ν δc : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δc) (hp : 0 < powerPrad sigExponents κ (sigAlpha ν 0) δc δc) :
    0 < powerAHat sigExponents κ (sigAlpha ν 0) δc δc := by
  rw [sigAHat_diag κ ν (by linarith) hδ]
  have hden : 0 < 4 * (1 + ν) * δc ^ (1 / 3 : ℝ) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos hδ _)
  rw [mul_pos_iff_of_pos_left hκ, div_pos_iff_of_pos_right hden]
  rcases (sigPrad_diag_pos_iff hκ hν1 hδ).mp hp with hgt | ⟨hν58, _⟩
  · have h1 : 1 < δc ^ (2 / 3 : ℝ) := Real.one_lt_rpow hgt (by norm_num)
    linarith
  · have hpos : 0 < δc ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hδ _
    linarith

/-! ### 3. Barotropic Power-Law Fluids (``, ``) -/

/-- Barotropic power-law fluid stored energy $\widehat{w}_{\mathrm{fluid}}^{(m)}(\delta)$ of type
`(1, …, 1)` (line 474). -/
noncomputable def fluidStoredEnergy {m : ℕ} (κ : ℝ) (θ α : Fin m → ℝ) (δ : ℝ) : ℝ :=
  κ * (∑ j : Fin m, α j * δ ^ (θ j) - ∑ j : Fin m, α j)

theorem fluidStoredEnergy_def {m : ℕ} (κ : ℝ) (θ α : Fin m → ℝ) (δ : ℝ) :
    fluidStoredEnergy κ θ α δ = κ * (∑ j : Fin m, α j * δ ^ (θ j) - ∑ j : Fin m, α j) := by rfl

/-- Linear system `(2.19)` (``) for barotropic fluid coefficients. -/
structure FluidLinearSystem {m : ℕ} (θ : Fin m → ℝ) (ν : ℝ) (α : Fin m → ℝ) : Prop where
  sum_theta : ∑ j : Fin m, α j * θ j = 0
  sum_theta_sq : ∑ j : Fin m, α j * θ j ^ 2 = 1
  sum_theta_sq_nu : ∑ j : Fin m, α j * θ j ^ 2 = 3 * (1 - ν) / (1 + ν)

/-- Any barotropic power-law fluid satisfying `(2.19)` must have Poisson ratio $\nu = 1/2$. -/
theorem fluidLinearSystem_nu_eq_half {m : ℕ} {θ α : Fin m → ℝ} {ν : ℝ} (hν : 1 + ν ≠ 0)
    (h : FluidLinearSystem θ ν α) : ν = 1 / 2 := by
  have heq : (1 : ℝ) = 3 * (1 - ν) / (1 + ν) := h.sum_theta_sq.symm.trans h.sum_theta_sq_nu
  have hmul := congrArg (fun x ↦ x * (1 + ν)) heq
  field_simp [hν] at hmul
  linarith

/-- Unique coefficient formula for the Lamé-type `(1, 1)` barotropic fluid (line 487). -/
noncomputable def fluidAlphaTwo (θ₁ θ₂ : ℝ) : Fin 2 → ℝ :=
  ![1 / (θ₁ * (θ₁ - θ₂)), -(1 / (θ₂ * (θ₁ - θ₂)))]

/-- For $m = 2$, $\theta_1 < \theta_2$, $\theta_1 \ne 0$, $\theta_2 \ne 0$, and $\nu = 1/2$, the
system `(2.19)` has the unique solution `fluidAlphaTwo θ₁ θ₂`. -/
theorem fluidLinearSystem_two_iff {θ₁ θ₂ : ℝ} (hlt : θ₁ < θ₂) (h1 : θ₁ ≠ 0) (h2 : θ₂ ≠ 0)
    (α : Fin 2 → ℝ) :
    FluidLinearSystem ![θ₁, θ₂] (1 / 2) α ↔ α = fluidAlphaTwo θ₁ θ₂ := by
  have hd : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr hlt.ne
  constructor
  · intro h
    have hs1 := h.sum_theta
    have hs2 := h.sum_theta_sq
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hs1 hs2
    have hα0 : α 0 = 1 / (θ₁ * (θ₁ - θ₂)) := by
      have hm : α 0 * (θ₁ * (θ₁ - θ₂)) = 1 := by
        linear_combination hs2 - θ₂ * hs1
      field_simp [h1, hd]; linarith
    have hα1 : α 1 = -(1 / (θ₂ * (θ₁ - θ₂))) := by
      have hm : α 1 * (θ₂ * (θ₁ - θ₂)) = -1 := by
        linear_combination θ₁ * hs1 - hs2
      field_simp [h2, hd]; linarith
    ext j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, fluidAlphaTwo,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hα0
    · exact hα1
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fluidAlphaTwo]
    · field_simp [h1, h2, hd]; ring
    · field_simp [h1, h2, hd]; ring
    · field_simp [h1, h2, hd]; ring

/-- For $m \ge 3$ with strictly ordered nonzero exponents $\theta_1 < \dots < \theta_m$ and
$\nu = 1/2$, the barotropic fluid system `(2.19)` has infinitely many solutions. -/
theorem fluidLinearSystem_infinite_of_ge_three {m : ℕ} (hm : 3 ≤ m) {θ : Fin m → ℝ}
    (hθ_mono : StrictMono θ) (hθ_nz : ∀ j, θ j ≠ 0) :
    Set.Infinite {α : Fin m → ℝ | FluidLinearSystem θ (1 / 2) α} := by
  let j0 : Fin m := ⟨0, by omega⟩
  let j1 : Fin m := ⟨1, by omega⟩
  let j2 : Fin m := ⟨2, by omega⟩
  have h01 : θ j0 - θ j1 ≠ 0 := sub_ne_zero.mpr (hθ_mono (by simp [j0, j1])).ne
  have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  have hj02 : j0 ≠ j2 := by simp [j0, j2, Fin.ext_iff]
  have hj12 : j1 ≠ j2 := by simp [j1, j2, Fin.ext_iff]
  let αfam : ℝ → Fin m → ℝ := fun t j ↦
    if j = j0 then 1 / (θ j0 * (θ j0 - θ j1)) + t * (θ j1 * θ j2 * (θ j2 - θ j1))
    else if j = j1 then -(1 / (θ j1 * (θ j0 - θ j1))) + t * (θ j0 * θ j2 * (θ j0 - θ j2))
    else if j = j2 then t * (θ j0 * θ j1 * (θ j1 - θ j0))
    else 0
  have hsub : Set.range αfam ⊆ {α : Fin m → ℝ | FluidLinearSystem θ (1 / 2) α} := by
    rintro _ ⟨t, rfl⟩
    have hsum : ∀ g : Fin m → ℝ, (∀ j, j ≠ j0 → j ≠ j1 → j ≠ j2 → g j = 0) →
        ∑ j : Fin m, g j = g j0 + g j1 + g j2 := by
      intro g hg
      have hsub3 : ({j0, j1, j2} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub3 fun j _ hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hg j hj.1 hj.2.1 hj.2.2]
      rw [Finset.sum_insert (by simp [hj01, hj02]), Finset.sum_pair hj12]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hsum _ fun j h0 h1 h2 ↦ by simp [αfam, h0, h1, h2]]
      simp only [αfam, ↓reduceIte, hj01.symm, hj02.symm, hj12.symm]
      field_simp [hθ_nz j0, hθ_nz j1, h01]; ring
    · rw [hsum _ fun j h0 h1 h2 ↦ by simp [αfam, h0, h1, h2]]
      simp only [αfam, ↓reduceIte, hj01.symm, hj02.symm, hj12.symm]
      field_simp [hθ_nz j0, hθ_nz j1, h01]; ring
    · rw [hsum _ fun j h0 h1 h2 ↦ by simp [αfam, h0, h1, h2]]
      simp only [αfam, ↓reduceIte, hj01.symm, hj02.symm, hj12.symm]
      field_simp [hθ_nz j0, hθ_nz j1, h01]; ring
  have hinj : Function.Injective αfam := by
    intro t₁ t₂ heq
    have hval := congrFun heq j2
    simp only [αfam, hj02.symm, hj12.symm, ↓reduceIte] at hval
    have hnz : θ j0 * θ j1 * (θ j1 - θ j0) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hθ_nz j0) (hθ_nz j1))
        (sub_ne_zero.mpr (hθ_mono (by simp [j0, j1])).ne')
    exact mul_right_cancel₀ hnz hval
  exact (Set.infinite_range_of_injective hinj).mono hsub

/-- Principal pressure formula `(2.20)` (``) for the `(1, 1)` barotropic fluid:
$\widehat{p}_{\mathrm{rad}}^{(1,1)}(\delta) = \widehat{p}_{\mathrm{tan}}^{(1,1)}(\delta) =
\kappa \frac{\delta(\delta^{\theta_2} - \delta^{\theta_1})}{\theta_2 - \theta_1}$. -/
theorem fluidPressureTwo_eq (κ : ℝ) {θ₁ θ₂ δ η : ℝ} (hlt : θ₁ < θ₂) (h1 : θ₁ ≠ 0) (h2 : θ₂ ≠ 0)
    (hδ : 0 < δ) :
    generalPrad (fun x _ ↦ fluidStoredEnergy κ ![θ₁, θ₂] (fluidAlphaTwo θ₁ θ₂) x) δ η =
      κ * (δ * (δ ^ θ₂ - δ ^ θ₁) / (θ₂ - θ₁)) ∧
    generalPtan (fun x _ ↦ fluidStoredEnergy κ ![θ₁, θ₂] (fluidAlphaTwo θ₁ θ₂) x) δ η =
      κ * (δ * (δ ^ θ₂ - δ ^ θ₁) / (θ₂ - θ₁)) := by
  have hd : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hd' : θ₂ - θ₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hfun : (fun x ↦ fluidStoredEnergy κ ![θ₁, θ₂] (fluidAlphaTwo θ₁ θ₂) x) =
      fun x ↦ κ * (1 / (θ₁ * (θ₁ - θ₂)) * x ^ θ₁ - 1 / (θ₂ * (θ₁ - θ₂)) * x ^ θ₂ -
        (1 / (θ₁ * (θ₁ - θ₂)) - 1 / (θ₂ * (θ₁ - θ₂)))) := by
    ext x
    simp only [fluidStoredEnergy_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      fluidAlphaTwo]
    ring
  have hd1 : HasDerivAt (fun x ↦ x ^ θ₁) (θ₁ * δ ^ (θ₁ - 1)) δ :=
    Real.hasDerivAt_rpow_const (Or.inl hδ.ne')
  have hd2 : HasDerivAt (fun x ↦ x ^ θ₂) (θ₂ * δ ^ (θ₂ - 1)) δ :=
    Real.hasDerivAt_rpow_const (Or.inl hδ.ne')
  have hderiv : HasDerivAt
      (fun x ↦ fluidStoredEnergy κ ![θ₁, θ₂] (fluidAlphaTwo θ₁ θ₂) x)
      (κ * ((δ ^ (θ₂ - 1) - δ ^ (θ₁ - 1)) / (θ₂ - θ₁))) δ := by
    rw [hfun]
    have h := (((hd1.const_mul (1 / (θ₁ * (θ₁ - θ₂)))).sub
      (hd2.const_mul (1 / (θ₂ * (θ₁ - θ₂))))).sub_const
      (1 / (θ₁ * (θ₁ - θ₂)) - 1 / (θ₂ * (θ₁ - θ₂)))).const_mul κ
    refine h.congr_deriv ?_
    field_simp [h1, h2, hd, hd']; ring
  have hprad : generalPrad (fun x _ ↦ fluidStoredEnergy κ ![θ₁, θ₂] (fluidAlphaTwo θ₁ θ₂) x) δ η =
      κ * (δ * (δ ^ θ₂ - δ ^ θ₁) / (θ₂ - θ₁)) := by
    rw [generalPrad_def, hderiv.deriv, Real.rpow_sub hδ, Real.rpow_sub hδ, Real.rpow_one]
    field_simp [hδ.ne', hd']
  refine ⟨hprad, ?_⟩
  rw [generalPtan_def, hprad, deriv_const, mul_zero, add_zero]

end Papers.arxiv_2104_11131
