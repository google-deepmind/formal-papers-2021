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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Linear John and Hadamard Material Models

Formalization of the John (``, Section 3.2) and Hadamard (``, Section 3.3)
hyperelastic material models from `arXiv:2104.11131v2`, including the `(2.13)` erratum disproof.

## Main declarations

- **John (repaired) and `(2.13)` erratum**: `johnExponents`, `johnAlpha`, `paperJohnAlpha`,
  `john_activeInner_zero`, `john_activeInner_one`, `john_activeInner_two`, `john_activeOuter`,
  `john_powerLawLinearSystem`, `john_isAdmissiblePowerLaw`, `john_not_isLameType`,
  `paperJohn_fails_linearSystem`, `paperJohn_fails_linearSystem_quarter`, `johnPrad_eq`,
  `johnPtan_eq`, `johnPrad_diag`, `johnAHat_diag`, `johnDeltaStar`, `johnPrad_diag_pos_iff`.
- **Hadamard**: `hadExponents`, `hadAlpha`, `had_activeInner_zero`, `had_activeInner_one`,
  `had_activeInner_two`, `had_activeOuter`, `had_powerLawLinearSystem`,
  `had_isAdmissiblePowerLaw`, `had_isLameType`, `hadPrad_eq`, `hadPtan_eq`, `hadPrad_diag`,
  `hadAHat_diag`, `hadDeltaFlat`, `hadDeltaSharp`, `hadDeltaSharp_bounds`, `hadPrad_diag_pos_iff`.

## Source correspondence

- `Power_law_revision.tex` (`arXiv:2104.11131v2`):
  ``, ``, ``, ``.

## Formalization Notes

- Equation `(2.13)` (lines 396–399) and Section 3.2 pressure displays (lines 609–610) use
  $1 + 4\nu$ denominators (and omit $(1 - \nu)$ factors), failing `(2.1a)` (`sum_beta_sq`) for
  all $\nu \notin \{-1/4, 0, 1/2\}$ (`paperJohn_fails_linearSystem`) and contradicting the center
  formulas in lines 618–620. The repaired formulas use $1 + \nu$ denominators matching
  Definition 1 and lines 618–620.
- The Section 3.3 pressure displays (lines 765–766) omit the $\kappa^{-1}$ factor on the LHS.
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

/-! ### 1. John Model (Repaired) and `(2.13)` Erratum Counterexample -/

/-- Exponent specification `(1, 3, 2)` for the John stored energy `(2.13)`. -/
@[expose] noncomputable def johnExponents : PowerLawExponents where
  m := 3
  hm := by decide
  n := fun | 0 => 1 | 1 => 3 | 2 => 2
  hn_pos j := by fin_cases j <;> decide
  θ := ![-1, -2 / 3, -1 / 3]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  β j := match j with
    | 0 => ![-1]
    | 1 => ![-2, -1, 0]
    | 2 => ![-1, 0]
  hβ_mono j a b hab := by fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
  h_singleton j hj := by
    fin_cases j
    · exact ⟨by norm_num, by simp⟩
    · simp at hj
    · simp at hj
  h_nontriv_β := ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by simp, by simp⟩
  h_gt_one := ⟨⟨1, by decide⟩, by decide⟩

private lemma john_θ0 : johnExponents.θ ⟨0, by decide⟩ = -1 := rfl
private lemma john_θ1 : johnExponents.θ ⟨1, by decide⟩ = -2 / 3 := rfl
private lemma john_θ2 : johnExponents.θ ⟨2, by decide⟩ = -1 / 3 := rfl
private lemma john_β00 : johnExponents.β ⟨0, by decide⟩ ⟨0, by decide⟩ = -1 := rfl
private lemma john_β10 : johnExponents.β ⟨1, by decide⟩ ⟨0, by decide⟩ = -2 := rfl
private lemma john_β11 : johnExponents.β ⟨1, by decide⟩ ⟨1, by decide⟩ = -1 := rfl
private lemma john_β12 : johnExponents.β ⟨1, by decide⟩ ⟨2, by decide⟩ = 0 := rfl
private lemma john_β20 : johnExponents.β ⟨2, by decide⟩ ⟨0, by decide⟩ = -1 := rfl
private lemma john_β21 : johnExponents.β ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 := rfl

/-- Repaired John model coefficients $\alpha_{ij}(\nu, \varepsilon)$ with $1 + \nu$ denominators,
matching Definition 1 and the Section 3.2 center formulas (lines 618–620). -/
@[expose] noncomputable def johnAlpha (ν ε : ℝ) (j : Fin johnExponents.m) :
    Fin (johnExponents.n j) → ℝ :=
  fun i ↦ match j.val, i.val with
  | 0, _ => -(3 * (1 - 2 * ν) / (1 + ν) + ε)
  | 1, 0 => 3 * (1 - ν) / (2 * (1 + ν))
  | 1, 1 => 6 * (1 - ν) / (1 + ν) + 2 * ε
  | 1, _ => 6 * (1 - ν) / (1 + ν) + ε
  | _, 0 => -(3 * (2 - ν) / (1 + ν) + ε)
  | _, _ => -(6 * (2 - ν) / (1 + ν) + 2 * ε)

/-- The exact coefficients printed in `(2.13)` (lines 396–399) of `arXiv:2104.11131v2`, which use
$1 + 4\nu$ denominators. -/
noncomputable def paperJohnAlpha (ν ε : ℝ) (j : Fin johnExponents.m) :
    Fin (johnExponents.n j) → ℝ :=
  fun i ↦ match j.val, i.val with
  | 0, _ => -((ε * (1 + 4 * ν) + 3 * (1 - 2 * ν)) / (1 + 4 * ν))
  | 1, 0 => 3 / (2 * (1 + 4 * ν))
  | 1, 1 => 2 * (3 + ε * (1 + 4 * ν)) / (1 + 4 * ν)
  | 1, _ => (6 + ε * (1 + 4 * ν)) / (1 + 4 * ν)
  | _, 0 => -((6 * (1 + ν) + ε * (1 + 4 * ν)) / (1 + 4 * ν))
  | _, _ => -(2 * (6 * (1 + ν) + ε * (1 + 4 * ν)) / (1 + 4 * ν))

/-- Active inner and outer index sets for the John model: only $(j, i) = (1, 0)$ is active. -/
theorem john_activeInner_zero : activeInner johnExponents ⟨0, by decide⟩ = ∅ := by
  ext i; rw [mem_activeInner_iff]
  rcases i with ⟨_ | _, hi⟩
  · simp [john_β00]
  · exfalso; change _ < 1 at hi; omega

theorem john_activeInner_one :
    activeInner johnExponents ⟨1, by decide⟩ = {⟨0, by decide⟩} := by
  ext i; rw [mem_activeInner_iff]
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · simp [john_β10]
  · simp [john_β11]
  · simp [john_β12]
  · exfalso; change _ < 3 at hi; omega

theorem john_activeInner_two : activeInner johnExponents ⟨2, by decide⟩ = ∅ := by
  ext i; rw [mem_activeInner_iff]
  rcases i with ⟨_ | _ | _, hi⟩
  · simp [john_β20]
  · simp [john_β21]
  · exfalso; change _ < 2 at hi; omega

theorem john_activeOuter : activeOuter johnExponents = {⟨1, by decide⟩} := by
  ext j; rw [mem_activeOuter_iff]
  rcases j with ⟨_ | _ | _ | _, hj⟩
  · simp [john_activeInner_zero]
  · simp [john_activeInner_one]
  · simp [john_activeInner_two]
  · exfalso; change _ < 3 at hj; omega

/-- The repaired John coefficients solve `(2.1a)`–`(2.1b)` for all $\varepsilon \in \mathbb{R}$
and $\nu \ne -1$. -/
theorem john_powerLawLinearSystem {ν : ℝ} (ε : ℝ) (hν : 1 + ν ≠ 0) :
    PowerLawLinearSystem johnExponents ν (johnAlpha ν ε) where
  sum_theta := by
    rw [sum_fin_three (rfl : johnExponents.m = 3),
      sum_fin_one (rfl : johnExponents.n ⟨0, by decide⟩ = 1),
      sum_fin_three (rfl : johnExponents.n ⟨1, by decide⟩ = 3),
      sum_fin_two (rfl : johnExponents.n ⟨2, by decide⟩ = 2)]
    simp only [john_θ0, john_θ1, john_θ2, johnAlpha]
    field_simp [hν]; ring
  sum_theta_sq := by
    rw [sum_fin_three (rfl : johnExponents.m = 3),
      sum_fin_one (rfl : johnExponents.n ⟨0, by decide⟩ = 1),
      sum_fin_three (rfl : johnExponents.n ⟨1, by decide⟩ = 3),
      sum_fin_two (rfl : johnExponents.n ⟨2, by decide⟩ = 2)]
    simp only [john_θ0, john_θ1, john_θ2, johnAlpha]
    field_simp [hν]; ring
  sum_beta_sq := by
    rw [sum_fin_three (rfl : johnExponents.m = 3),
      sum_fin_one (rfl : johnExponents.n ⟨0, by decide⟩ = 1),
      sum_fin_three (rfl : johnExponents.n ⟨1, by decide⟩ = 3),
      sum_fin_two (rfl : johnExponents.n ⟨2, by decide⟩ = 2)]
    simp only [john_β00, john_β10, john_β11, john_β12, john_β20, john_β21, johnAlpha]
    field_simp [hν]; ring
  iso_block j := by
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · change ∑ i : Fin (johnExponents.n ⟨0, by decide⟩),
        johnAlpha ν ε ⟨0, by decide⟩ i *
          (johnExponents.θ ⟨0, by decide⟩ - johnExponents.β ⟨0, by decide⟩ i) = 0
      rw [sum_fin_one (rfl : johnExponents.n ⟨0, by decide⟩ = 1)]
      simp only [john_θ0, john_β00, sub_self, mul_zero]
    · change ∑ i : Fin (johnExponents.n ⟨1, by decide⟩),
        johnAlpha ν ε ⟨1, by decide⟩ i *
          (johnExponents.θ ⟨1, by decide⟩ - johnExponents.β ⟨1, by decide⟩ i) = 0
      rw [sum_fin_three (rfl : johnExponents.n ⟨1, by decide⟩ = 3)]
      simp only [john_θ1, john_β10, john_β11, john_β12, johnAlpha]; field_simp [hν]; ring
    · change ∑ i : Fin (johnExponents.n ⟨2, by decide⟩),
        johnAlpha ν ε ⟨2, by decide⟩ i *
          (johnExponents.θ ⟨2, by decide⟩ - johnExponents.β ⟨2, by decide⟩ i) = 0
      rw [sum_fin_two (rfl : johnExponents.n ⟨2, by decide⟩ = 2)]
      simp only [john_θ2, john_β20, john_β21, johnAlpha]; field_simp [hν]; ring
    · exfalso; change _ < 3 at hj; omega

/-- Quasi-linear John ($\varepsilon = 0$) satisfies Definition 1 on `(-1/2, 1/2)`. -/
theorem john_isAdmissiblePowerLaw : IsAdmissiblePowerLaw johnExponents := by
  rw [isAdmissiblePowerLaw_iff]
  refine ⟨Set.Ioo (-1 / 2 : ℝ) (1 / 2), isIntervalInPoissonRange_Ioo (by norm_num) (by norm_num)
    le_rfl, fun ν ⟨hν1, hν2⟩ ↦ ⟨johnAlpha ν 0, fun j i ↦ ?_,
      john_powerLawLinearSystem 0 (by linarith)⟩⟩
  rcases j with ⟨_ | _ | _ | _, hj⟩
  · rcases i with ⟨_ | _, hi⟩
    · change -(3 * (1 - 2 * ν) / (1 + ν) + 0) ≠ 0
      rw [add_zero, neg_ne_zero]; exact div_ne_zero (by linarith) (by linarith)
    · exfalso; change _ < 1 at hi; omega
  · rcases i with ⟨_ | _ | _ | _, hi⟩
    · change 3 * (1 - ν) / (2 * (1 + ν)) ≠ 0
      exact div_ne_zero (by linarith) (by linarith)
    · change 6 * (1 - ν) / (1 + ν) + 2 * 0 ≠ 0
      rw [mul_zero, add_zero]; exact div_ne_zero (by linarith) (by linarith)
    · change 6 * (1 - ν) / (1 + ν) + 0 ≠ 0
      rw [add_zero]; exact div_ne_zero (by linarith) (by linarith)
    · exfalso; change _ < 3 at hi; omega
  · rcases i with ⟨_ | _ | _, hi⟩
    · change -(3 * (2 - ν) / (1 + ν) + 0) ≠ 0
      rw [add_zero, neg_ne_zero]; exact div_ne_zero (by linarith) (by linarith)
    · change -(6 * (2 - ν) / (1 + ν) + 2 * 0) ≠ 0
      rw [mul_zero, add_zero, neg_ne_zero]; exact div_ne_zero (by linarith) (by linarith)
    · exfalso; change _ < 2 at hi; omega
  · exfalso; change _ < 3 at hj; omega

/-- The John stored energy `(2.13)` of type `(1, 3, 2)` is not of Lamé type (Section 2.2). -/
theorem john_not_isLameType : ¬ IsLameType johnExponents := by
  intro hL
  rcases lameType_classification johnExponents hL with ⟨hm, _⟩ | ⟨_, _, hcases⟩
  · exact absurd hm (by decide)
  · rcases hcases with h | h | h | h | h | h | h <;> simp [johnExponents] at h

/-- Erratum counterexample for `(2.13)` (lines 396–399): the printed $1 + 4\nu$ John coefficients
give $\sum \alpha_{ij}\beta_{ij}^2 = 3/(1 + 4\nu)$ for every $\varepsilon$, violating `(2.1a)`
for every Poisson ratio $\nu \notin \{-1/4, 0, 1/2\}$. -/
theorem paperJohn_fails_linearSystem {ν : ℝ} (ε : ℝ) (h1ν : 1 + ν ≠ 0) (h4ν : 1 + 4 * ν ≠ 0)
    (hν0 : ν ≠ 0) (hν2 : ν ≠ 1 / 2) :
    ¬ PowerLawLinearSystem johnExponents ν (paperJohnAlpha ν ε) := by
  intro hsys
  have hb := hsys.sum_beta_sq
  rw [sum_fin_three (rfl : johnExponents.m = 3),
    sum_fin_one (rfl : johnExponents.n ⟨0, by decide⟩ = 1),
    sum_fin_three (rfl : johnExponents.n ⟨1, by decide⟩ = 3),
    sum_fin_two (rfl : johnExponents.n ⟨2, by decide⟩ = 2)] at hb
  simp only [john_β00, john_β10, john_β11, john_β12, john_β20, john_β21, paperJohnAlpha] at hb
  have hcalc : -((ε * (1 + 4 * ν) + 3 * (1 - 2 * ν)) / (1 + 4 * ν)) * (-1) ^ 2 +
      (3 / (2 * (1 + 4 * ν)) * (-2) ^ 2 + 2 * (3 + ε * (1 + 4 * ν)) / (1 + 4 * ν) * (-1) ^ 2 +
        (6 + ε * (1 + 4 * ν)) / (1 + 4 * ν) * 0 ^ 2) +
      (-((6 * (1 + ν) + ε * (1 + 4 * ν)) / (1 + 4 * ν)) * (-1) ^ 2 +
        -(2 * (6 * (1 + ν) + ε * (1 + 4 * ν)) / (1 + 4 * ν)) * 0 ^ 2) =
      3 / (1 + 4 * ν) := by
    field_simp [h4ν]; ring
  rw [hcalc] at hb
  have hpoly : ν * (2 * ν - 1) = 0 := by
    have hmul := congrArg (fun x ↦ x * ((1 + 4 * ν) * (1 + ν))) hb
    field_simp [h4ν, h1ν] at hmul
    nlinarith
  rcases mul_eq_zero.mp hpoly with h0 | h1
  · exact hν0 h0
  · exact hν2 (by linarith)

/-- Concrete instance of `paperJohn_fails_linearSystem` at $\nu = 1/4, \varepsilon = 0$. -/
theorem paperJohn_fails_linearSystem_quarter :
    ¬ PowerLawLinearSystem johnExponents (1 / 4) (paperJohnAlpha (1 / 4) 0) :=
  paperJohn_fails_linearSystem 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Explicit repaired quasi-linear John ($\varepsilon = 0$) radial pressure. -/
theorem johnPrad_eq (κ ν δ η : ℝ) :
    powerPrad johnExponents κ (johnAlpha ν 0) δ η =
      κ * (3 * (1 - 2 * ν) / (1 + ν) -
        3 * (1 - ν) / (1 + ν) * η ^ (1 / 3 : ℝ) * ((δ / η) ^ (-1 : ℝ) + 2) +
        3 * (2 - ν) / (1 + ν) * η ^ (2 / 3 : ℝ)) := by
  rw [powerPrad_def, sum_fin_three (rfl : johnExponents.m = 3),
    sum_fin_one (rfl : johnExponents.n ⟨0, by decide⟩ = 1),
    sum_fin_three (rfl : johnExponents.n ⟨1, by decide⟩ = 3),
    sum_fin_two (rfl : johnExponents.n ⟨2, by decide⟩ = 2)]
  simp only [john_θ0, john_θ1, john_θ2, john_β00, john_β10, john_β11, john_β12, john_β20,
    john_β21, johnAlpha]
  rw [show (1 : ℝ) + -1 = 0 by norm_num, show (1 : ℝ) + -2 / 3 = 1 / 3 by norm_num,
    show (1 : ℝ) + -1 / 3 = 2 / 3 by norm_num, show (1 : ℝ) + -2 = -1 by norm_num]
  simp only [Real.rpow_zero]
  by_cases hν : 1 + ν = 0
  · have hν' : ν = -1 := by linarith
    subst hν'; norm_num
  · field_simp [hν]; ring

/-- Explicit repaired quasi-linear John ($\varepsilon = 0$) tangential pressure. -/
theorem johnPtan_eq (κ ν δ η : ℝ) :
    powerPtan johnExponents κ (johnAlpha ν 0) δ η =
      κ * (3 * (1 - 2 * ν) / (1 + ν) -
        3 * (1 - ν) / (1 + ν) * η ^ (1 / 3 : ℝ) * (1 + 2 * (δ / η)) +
        3 * (2 - ν) / (1 + ν) * η ^ (2 / 3 : ℝ) * (δ / η)) := by
  rw [powerPtan_def, sum_fin_three (rfl : johnExponents.m = 3),
    sum_fin_one (rfl : johnExponents.n ⟨0, by decide⟩ = 1),
    sum_fin_three (rfl : johnExponents.n ⟨1, by decide⟩ = 3),
    sum_fin_two (rfl : johnExponents.n ⟨2, by decide⟩ = 2)]
  simp only [john_θ0, john_θ1, john_θ2, john_β00, john_β10, john_β11, john_β12, john_β20,
    john_β21, johnAlpha]
  rw [show (1 : ℝ) + -1 = 0 by norm_num, show (1 : ℝ) + -2 / 3 = 1 / 3 by norm_num,
    show (1 : ℝ) + -1 / 3 = 2 / 3 by norm_num, show (1 : ℝ) + -2 = -1 by norm_num,
    show (1 : ℝ) + 0 = 1 by norm_num]
  simp only [Real.rpow_zero, Real.rpow_one]
  ring

/-- Quasi-linear John center pressure (`Section 3.2`, line 618). -/
theorem johnPrad_diag (κ ν : ℝ) (hν : 1 + ν ≠ 0) {δc : ℝ} (hδ : 0 < δc) :
    powerPrad johnExponents κ (johnAlpha ν 0) δc δc =
      κ * (3 * (δc ^ (1 / 3 : ℝ) - 1) / (1 + ν) * ((2 - ν) * δc ^ (1 / 3 : ℝ) + 2 * ν - 1)) := by
  rw [johnPrad_eq, div_self hδ.ne', Real.one_rpow]
  have hsq : δc ^ (2 / 3 : ℝ) = (δc ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [sq, ← Real.rpow_add hδ]; norm_num
  rw [hsq]
  field_simp [hν]; ring

/-- Quasi-linear John center hyperbolicity coefficient (`Section 3.2`, line 619). -/
theorem johnAHat_diag (κ ν : ℝ) {δc : ℝ} (hδ : 0 < δc) :
    powerAHat johnExponents κ (johnAlpha ν 0) δc δc =
      κ * (3 * (1 - ν) / ((1 + ν) * δc ^ (2 / 3 : ℝ))) := by
  rw [powerAHat_def, john_activeOuter, Finset.sum_singleton, john_activeInner_one,
    Finset.sum_singleton, div_self hδ.ne']
  simp only [john_θ1, john_β10, johnAlpha, Real.one_rpow, mul_one]
  rw [show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hδ.le]
  by_cases hν : 1 + ν = 0
  · have hν' : ν = -1 := by linarith
    subst hν'; norm_num
  · field_simp [hν, (Real.rpow_pos_of_pos hδ (2 / 3)).ne']; ring

/-- John lower center-pressure threshold $\Delta_* = ((1 - 2\nu)/(2 - \nu))^3$ (`line 623`). -/
noncomputable def johnDeltaStar (ν : ℝ) : ℝ :=
  ((1 - 2 * ν) / (2 - ν)) ^ 3

theorem johnDeltaStar_def (ν : ℝ) : johnDeltaStar ν = ((1 - 2 * ν) / (2 - ν)) ^ 3 := by rfl

/-- Positivity characterization of quasi-linear John center pressure (`Section 3.2`, line 621). -/
theorem johnPrad_diag_pos_iff {κ ν δc : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δc) :
    0 < powerPrad johnExponents κ (johnAlpha ν 0) δc δc ↔
      1 < δc ∨ δc < johnDeltaStar ν := by
  rw [johnPrad_diag κ ν (by linarith) hδ]
  have h1ν : 0 < 1 + ν := by linarith
  have h2ν : 0 < 2 - ν := by linarith
  have hmul : 3 * (δc ^ (1 / 3 : ℝ) - 1) / (1 + ν) *
      ((2 - ν) * δc ^ (1 / 3 : ℝ) + 2 * ν - 1) =
      3 * ((δc ^ (1 / 3 : ℝ) - 1) * ((2 - ν) * δc ^ (1 / 3 : ℝ) + 2 * ν - 1)) / (1 + ν) := by
    ring
  rw [hmul, mul_pos_iff_of_pos_left hκ, div_pos_iff_of_pos_right h1ν]
  have hcube : (δc ^ (1 / 3 : ℝ)) ^ 3 = δc := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have hc_pos : 0 < δc ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hδ _
  have h1iff : (1 : ℝ) < δc ^ (1 / 3 : ℝ) ↔ 1 < δc := by
    constructor
    · intro h; rw [← hcube]; exact one_lt_pow₀ h (by norm_num)
    · intro h; exact Real.one_lt_rpow h (by norm_num)
  have hlt1 : δc ^ (1 / 3 : ℝ) < 1 ↔ δc < 1 := by
    constructor
    · intro h; rw [← hcube]; exact pow_lt_one₀ hc_pos.le h (by norm_num)
    · intro h
      have := Real.rpow_lt_rpow hδ.le h (by norm_num : (0 : ℝ) < 1 / 3)
      rwa [Real.one_rpow] at this
  constructor
  · intro h
    rcases lt_trichotomy δc 1 with hlt | rfl | hgt
    · right
      have hc1 : δc ^ (1 / 3 : ℝ) < 1 := hlt1.mpr hlt
      have hneg : (2 - ν) * δc ^ (1 / 3 : ℝ) + 2 * ν - 1 < 0 := by nlinarith
      have hlt_frac : δc ^ (1 / 3 : ℝ) < (1 - 2 * ν) / (2 - ν) := by
        rw [lt_div_iff₀ h2ν]; linarith
      rw [johnDeltaStar_def, ← hcube]
      exact pow_lt_pow_left₀ hlt_frac hc_pos.le (by norm_num)
    · simp at h
    · exact Or.inl hgt
  · rintro (hgt | hlt)
    · have hc1 : 1 < δc ^ (1 / 3 : ℝ) := h1iff.mpr hgt
      have hpos2 : 0 < (2 - ν) * δc ^ (1 / 3 : ℝ) + 2 * ν - 1 := by nlinarith
      nlinarith
    · rw [johnDeltaStar_def, ← hcube] at hlt
      have hbase_nn : 0 ≤ (1 - 2 * ν) / (2 - ν) := div_nonneg (by linarith) h2ν.le
      have hlt_frac : δc ^ (1 / 3 : ℝ) < (1 - 2 * ν) / (2 - ν) := by
        by_contra hge; push Not at hge
        exact absurd (pow_le_pow_left₀ hbase_nn hge 3) (not_le.mpr hlt)
      have hfrac_lt1 : (1 - 2 * ν) / (2 - ν) < 1 := by rw [div_lt_one h2ν]; linarith
      have hc1 : δc ^ (1 / 3 : ℝ) < 1 := hlt_frac.trans hfrac_lt1
      have hneg : (2 - ν) * δc ^ (1 / 3 : ℝ) + 2 * ν - 1 < 0 := by
        have := (lt_div_iff₀ h2ν).mp hlt_frac; linarith
      nlinarith

/-! ### 2. Hadamard Model (``, Section 3.3) -/

/-- Exponent specification `(2, 1, 2)` for the Hadamard stored energy `(2.14)`. -/
@[expose] noncomputable def hadExponents : PowerLawExponents where
  m := 3
  hm := by decide
  n := fun | 0 => 2 | 1 => 1 | 2 => 2
  hn_pos j := by fin_cases j <;> decide
  θ := ![-4 / 3, -1, -2 / 3]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  β j := match j with
    | 0 => ![-2, 0]
    | 1 => ![-1]
    | 2 => ![-2, 0]
  hβ_mono j a b hab := by fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
  h_singleton j hj := by
    fin_cases j
    · simp at hj
    · exact ⟨by norm_num, by simp⟩
    · simp at hj
  h_nontriv_β := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by simp, by simp⟩
  h_gt_one := ⟨⟨0, by decide⟩, by decide⟩

private lemma had_θ0 : hadExponents.θ ⟨0, by decide⟩ = -4 / 3 := rfl
private lemma had_θ1 : hadExponents.θ ⟨1, by decide⟩ = -1 := rfl
private lemma had_θ2 : hadExponents.θ ⟨2, by decide⟩ = -2 / 3 := rfl
private lemma had_β00 : hadExponents.β ⟨0, by decide⟩ ⟨0, by decide⟩ = -2 := rfl
private lemma had_β01 : hadExponents.β ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := rfl
private lemma had_β10 : hadExponents.β ⟨1, by decide⟩ ⟨0, by decide⟩ = -1 := rfl
private lemma had_β20 : hadExponents.β ⟨2, by decide⟩ ⟨0, by decide⟩ = -2 := rfl
private lemma had_β21 : hadExponents.β ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 := rfl

/-- Coefficients $\alpha_{ij}(\nu)$ of the Hadamard stored energy `(2.14)`. -/
@[expose] noncomputable def hadAlpha (ν : ℝ) (j : Fin hadExponents.m) :
    Fin (hadExponents.n j) → ℝ :=
  fun i ↦ match j.val, i.val with
  | 0, 0 => 3 / (2 * (1 + ν))
  | 0, _ => 3 / (4 * (1 + ν))
  | 1, _ => -(3 * (1 - ν) / (1 + ν))
  | _, 0 => -(3 * ν / (2 * (1 + ν)))
  | _, _ => -(3 * ν / (1 + ν))

/-- Active inner and outer index sets for the Hadamard model. -/
theorem had_activeInner_zero :
    activeInner hadExponents ⟨0, by decide⟩ = {⟨0, by decide⟩} := by
  ext i; rw [mem_activeInner_iff]
  rcases i with ⟨_ | _ | _, hi⟩
  · simp [had_β00]
  · simp [had_β01]
  · exfalso; change _ < 2 at hi; omega

theorem had_activeInner_one : activeInner hadExponents ⟨1, by decide⟩ = ∅ := by
  ext i; rw [mem_activeInner_iff]
  rcases i with ⟨_ | _, hi⟩
  · simp [had_β10]
  · exfalso; change _ < 1 at hi; omega

theorem had_activeInner_two :
    activeInner hadExponents ⟨2, by decide⟩ = {⟨0, by decide⟩} := by
  ext i; rw [mem_activeInner_iff]
  rcases i with ⟨_ | _ | _, hi⟩
  · simp [had_β20]
  · simp [had_β21]
  · exfalso; change _ < 2 at hi; omega

theorem had_activeOuter :
    activeOuter hadExponents = {⟨0, by decide⟩, ⟨2, by decide⟩} := by
  ext j; rw [mem_activeOuter_iff]
  rcases j with ⟨_ | _ | _ | _, hj⟩
  · simp [had_activeInner_zero]
  · simp [had_activeInner_one]
  · simp [had_activeInner_two]
  · exfalso; change _ < 3 at hj; omega

/-- The Hadamard coefficients satisfy `(2.1a)`–`(2.1b)` for every $\nu \ne -1$. -/
theorem had_powerLawLinearSystem {ν : ℝ} (hν : 1 + ν ≠ 0) :
    PowerLawLinearSystem hadExponents ν (hadAlpha ν) where
  sum_theta := by
    rw [sum_fin_three (rfl : hadExponents.m = 3),
      sum_fin_two (rfl : hadExponents.n ⟨0, by decide⟩ = 2),
      sum_fin_one (rfl : hadExponents.n ⟨1, by decide⟩ = 1),
      sum_fin_two (rfl : hadExponents.n ⟨2, by decide⟩ = 2)]
    simp only [had_θ0, had_θ1, had_θ2, hadAlpha]
    field_simp [hν]; ring
  sum_theta_sq := by
    rw [sum_fin_three (rfl : hadExponents.m = 3),
      sum_fin_two (rfl : hadExponents.n ⟨0, by decide⟩ = 2),
      sum_fin_one (rfl : hadExponents.n ⟨1, by decide⟩ = 1),
      sum_fin_two (rfl : hadExponents.n ⟨2, by decide⟩ = 2)]
    simp only [had_θ0, had_θ1, had_θ2, hadAlpha]
    field_simp [hν]; ring
  sum_beta_sq := by
    rw [sum_fin_three (rfl : hadExponents.m = 3),
      sum_fin_two (rfl : hadExponents.n ⟨0, by decide⟩ = 2),
      sum_fin_one (rfl : hadExponents.n ⟨1, by decide⟩ = 1),
      sum_fin_two (rfl : hadExponents.n ⟨2, by decide⟩ = 2)]
    simp only [had_β00, had_β01, had_β10, had_β20, had_β21, hadAlpha]
    field_simp [hν]; ring
  iso_block j := by
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · change ∑ i : Fin (hadExponents.n ⟨0, by decide⟩),
        hadAlpha ν ⟨0, by decide⟩ i *
          (hadExponents.θ ⟨0, by decide⟩ - hadExponents.β ⟨0, by decide⟩ i) = 0
      rw [sum_fin_two (rfl : hadExponents.n ⟨0, by decide⟩ = 2)]
      simp only [had_θ0, had_β00, had_β01, hadAlpha]; field_simp [hν]; ring
    · change ∑ i : Fin (hadExponents.n ⟨1, by decide⟩),
        hadAlpha ν ⟨1, by decide⟩ i *
          (hadExponents.θ ⟨1, by decide⟩ - hadExponents.β ⟨1, by decide⟩ i) = 0
      rw [sum_fin_one (rfl : hadExponents.n ⟨1, by decide⟩ = 1)]
      simp only [had_θ1, had_β10, sub_self, mul_zero]
    · change ∑ i : Fin (hadExponents.n ⟨2, by decide⟩),
        hadAlpha ν ⟨2, by decide⟩ i *
          (hadExponents.θ ⟨2, by decide⟩ - hadExponents.β ⟨2, by decide⟩ i) = 0
      rw [sum_fin_two (rfl : hadExponents.n ⟨2, by decide⟩ = 2)]
      simp only [had_θ2, had_β20, had_β21, hadAlpha]; field_simp [hν]; ring
    · exfalso; change _ < 3 at hj; omega

/-- Hadamard satisfies Definition 1 (`IsAdmissiblePowerLaw`) on `(0, 1/2)`. -/
theorem had_isAdmissiblePowerLaw : IsAdmissiblePowerLaw hadExponents := by
  rw [isAdmissiblePowerLaw_iff]
  refine ⟨Set.Ioo (0 : ℝ) (1 / 2), isIntervalInPoissonRange_Ioo (by norm_num) (by norm_num) le_rfl,
    fun ν ⟨hν0, hν2⟩ ↦ ⟨hadAlpha ν, fun j i ↦ ?_, had_powerLawLinearSystem (by linarith)⟩⟩
  rcases j with ⟨_ | _ | _ | _, hj⟩ <;> rcases i with ⟨_ | _ | _, hi⟩ <;>
    first | (exfalso; change _ < 3 at hj; omega) | (exfalso; change _ < 2 at hi; omega) |
      (exfalso; change _ < 1 at hi; omega) |
      (dsimp only [hadAlpha]; simp only [neg_ne_zero];
        exact div_ne_zero (by linarith) (by linarith))

private lemma had_powerLawLinearSystem_unique {ν : ℝ} (hν : 1 + ν ≠ 0)
    {α : (j : Fin hadExponents.m) → Fin (hadExponents.n j) → ℝ}
    (h : PowerLawLinearSystem hadExponents ν α) : α = hadAlpha ν := by
  have h1 := h.sum_theta
  have h2 := h.sum_theta_sq
  have h3 := h.sum_beta_sq
  have h4 := h.iso_block ⟨0, by decide⟩
  have h5 := h.iso_block ⟨2, by decide⟩
  rw [sum_fin_three (rfl : hadExponents.m = 3),
    sum_fin_two (rfl : hadExponents.n ⟨0, by decide⟩ = 2),
    sum_fin_one (rfl : hadExponents.n ⟨1, by decide⟩ = 1),
    sum_fin_two (rfl : hadExponents.n ⟨2, by decide⟩ = 2)] at h1 h2 h3
  change ∑ i : Fin (hadExponents.n ⟨0, by decide⟩),
    α ⟨0, by decide⟩ i *
      (hadExponents.θ ⟨0, by decide⟩ - hadExponents.β ⟨0, by decide⟩ i) = 0 at h4
  change ∑ i : Fin (hadExponents.n ⟨2, by decide⟩),
    α ⟨2, by decide⟩ i *
      (hadExponents.θ ⟨2, by decide⟩ - hadExponents.β ⟨2, by decide⟩ i) = 0 at h5
  rw [sum_fin_two (rfl : hadExponents.n ⟨0, by decide⟩ = 2)] at h4
  rw [sum_fin_two (rfl : hadExponents.n ⟨2, by decide⟩ = 2)] at h5
  simp only [had_θ0, had_θ1, had_θ2, had_β00, had_β01, had_β10, had_β20, had_β21] at h1 h2 h3 h4 h5
  have ha01 : α ⟨0, by decide⟩ ⟨1, by decide⟩ = 3 / (4 * (1 + ν)) := by
    have hm : 8 * α ⟨0, by decide⟩ ⟨1, by decide⟩ = 3 + 3 * (1 - ν) / (1 + ν) := by linarith
    field_simp [hν] at hm ⊢; linarith
  have ha00 : α ⟨0, by decide⟩ ⟨0, by decide⟩ = 3 / (2 * (1 + ν)) := by
    have hm : α ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 * α ⟨0, by decide⟩ ⟨1, by decide⟩ := by linarith
    rw [hm, ha01]; field_simp [hν]; ring
  have ha20 : α ⟨2, by decide⟩ ⟨0, by decide⟩ = -(3 * ν / (2 * (1 + ν))) := by
    have hm : 4 * α ⟨2, by decide⟩ ⟨0, by decide⟩ = 3 * (1 - ν) / (1 + ν) - 3 := by linarith
    field_simp [hν] at hm ⊢; linarith
  have ha21 : α ⟨2, by decide⟩ ⟨1, by decide⟩ = -(3 * ν / (1 + ν)) := by
    have hm : α ⟨2, by decide⟩ ⟨1, by decide⟩ = 2 * α ⟨2, by decide⟩ ⟨0, by decide⟩ := by linarith
    rw [hm, ha20]; field_simp [hν]
  have ha10 : α ⟨1, by decide⟩ ⟨0, by decide⟩ = -(3 * (1 - ν) / (1 + ν)) := by
    have hm : α ⟨1, by decide⟩ ⟨0, by decide⟩ =
        -4 * α ⟨0, by decide⟩ ⟨1, by decide⟩ - 2 * α ⟨2, by decide⟩ ⟨0, by decide⟩ := by linarith
    rw [hm, ha01, ha20]; field_simp [hν]; ring
  ext j i
  rcases j with ⟨_ | _ | _ | _, hj⟩
  · rcases i with ⟨_ | _ | _, hi⟩
    · exact ha00
    · exact ha01
    · exfalso; change _ < 2 at hi; omega
  · rcases i with ⟨_ | _, hi⟩
    · exact ha10
    · exfalso; change _ < 1 at hi; omega
  · rcases i with ⟨_ | _ | _, hi⟩
    · exact ha20
    · exact ha21
    · exfalso; change _ < 2 at hi; omega
  · exfalso; change _ < 3 at hj; omega

/-- The Hadamard stored energy `(2.14)` is of Lamé type (Section 2.2). -/
theorem had_isLameType : IsLameType hadExponents := by
  obtain ⟨V, hV, hsol⟩ := isAdmissiblePowerLaw_iff.mp had_isAdmissiblePowerLaw
  rw [isLameType_def]
  refine ⟨had_isAdmissiblePowerLaw, V, hV, fun ν hν ↦ ?_⟩
  obtain ⟨α, hnz, hsys⟩ := hsol ν hν
  have h1ν : 1 + ν ≠ 0 := by linarith [((isIntervalInPoissonRange_iff.mp hV).2.2 hν).1]
  refine ⟨α, ⟨hnz, hsys⟩, fun α' ⟨_, hsys'⟩ ↦ ?_⟩
  exact (had_powerLawLinearSystem_unique h1ν hsys').trans
    (had_powerLawLinearSystem_unique h1ν hsys).symm

/-- Explicit Hadamard radial pressure (`Section 3.3`, line 765, with $\kappa$ restored). -/
theorem hadPrad_eq (κ ν δ η : ℝ) :
    powerPrad hadExponents κ (hadAlpha ν) δ η =
      κ * (-(3 / (1 + ν)) * η ^ (-1 / 3 : ℝ) * (δ / η) ^ (-1 : ℝ) +
        3 * ν / (1 + ν) * η ^ (1 / 3 : ℝ) * (δ / η) ^ (-1 : ℝ) +
        3 * (1 - ν) / (1 + ν)) := by
  rw [powerPrad_def, sum_fin_three (rfl : hadExponents.m = 3),
    sum_fin_two (rfl : hadExponents.n ⟨0, by decide⟩ = 2),
    sum_fin_one (rfl : hadExponents.n ⟨1, by decide⟩ = 1),
    sum_fin_two (rfl : hadExponents.n ⟨2, by decide⟩ = 2)]
  simp only [had_θ0, had_θ1, had_θ2, had_β00, had_β01, had_β10, had_β20, had_β21, hadAlpha]
  rw [show (1 : ℝ) + -4 / 3 = -1 / 3 by norm_num, show (1 : ℝ) + -1 = 0 by norm_num,
    show (1 : ℝ) + -2 / 3 = 1 / 3 by norm_num, show (1 : ℝ) + -2 = -1 by norm_num]
  simp only [Real.rpow_zero]
  by_cases hν : 1 + ν = 0
  · have hν' : ν = -1 := by linarith
    subst hν'; norm_num
  · field_simp [hν]; ring

/-- Explicit Hadamard tangential pressure (`Section 3.3`, line 766, with $\kappa$ restored). -/
theorem hadPtan_eq (κ ν δ η : ℝ) :
    powerPtan hadExponents κ (hadAlpha ν) δ η =
      κ * (-(3 / (2 * (1 + ν))) * η ^ (-1 / 3 : ℝ) * ((δ / η) ^ (-1 : ℝ) + δ / η) +
        3 * ν / (1 + ν) * η ^ (1 / 3 : ℝ) * (δ / η) +
        3 * (1 - ν) / (1 + ν)) := by
  rw [powerPtan_def, sum_fin_three (rfl : hadExponents.m = 3),
    sum_fin_two (rfl : hadExponents.n ⟨0, by decide⟩ = 2),
    sum_fin_one (rfl : hadExponents.n ⟨1, by decide⟩ = 1),
    sum_fin_two (rfl : hadExponents.n ⟨2, by decide⟩ = 2)]
  simp only [had_θ0, had_θ1, had_θ2, had_β00, had_β01, had_β10, had_β20, had_β21, hadAlpha]
  rw [show (1 : ℝ) + -4 / 3 = -1 / 3 by norm_num, show (1 : ℝ) + -1 = 0 by norm_num,
    show (1 : ℝ) + -2 / 3 = 1 / 3 by norm_num, show (1 : ℝ) + -2 = -1 by norm_num,
    show (1 : ℝ) + 0 = 1 by norm_num]
  simp only [Real.rpow_zero, Real.rpow_one]
  by_cases hν : 1 + ν = 0
  · have hν' : ν = -1 := by linarith
    subst hν'; norm_num
  · field_simp [hν]; ring

/-- Hadamard center pressure (`Section 3.3`, line 774). -/
theorem hadPrad_diag (κ ν : ℝ) (hν : 1 + ν ≠ 0) {δc : ℝ} (hδ : 0 < δc) :
    powerPrad hadExponents κ (hadAlpha ν) δc δc =
      κ * (3 * (δc ^ (1 / 3 : ℝ) - 1) * (ν * δc ^ (1 / 3 : ℝ) + 1) /
        ((1 + ν) * δc ^ (1 / 3 : ℝ))) := by
  rw [hadPrad_eq, div_self hδ.ne', Real.one_rpow]
  have hinv : δc ^ (-1 / 3 : ℝ) = (δc ^ (1 / 3 : ℝ))⁻¹ := by
    rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hδ.le]
  rw [hinv]
  field_simp [hν, (Real.rpow_pos_of_pos hδ (1 / 3)).ne']
  ring

/-- Hadamard center hyperbolicity coefficient (`Section 3.3`, line 775). -/
theorem hadAHat_diag (κ ν : ℝ) (hν : 1 + ν ≠ 0) {δc : ℝ} (hδ : 0 < δc) :
    powerAHat hadExponents κ (hadAlpha ν) δc δc =
      κ * (3 * (1 - ν * δc ^ (2 / 3 : ℝ)) / ((1 + ν) * δc ^ (4 / 3 : ℝ))) := by
  rw [powerAHat_def, had_activeOuter, Finset.sum_pair (by decide),
    had_activeInner_zero, had_activeInner_two, Finset.sum_singleton, Finset.sum_singleton,
    div_self hδ.ne']
  simp only [had_θ0, had_θ2, had_β00, had_β20, hadAlpha, Real.one_rpow, mul_one]
  have hp1 : δc ^ (-4 / 3 : ℝ) = (δc ^ (4 / 3 : ℝ))⁻¹ := by
    rw [show (-4 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num, Real.rpow_neg hδ.le]
  have hp2 : δc ^ (-2 / 3 : ℝ) = δc ^ (2 / 3 : ℝ) * (δc ^ (4 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hδ.le, ← Real.rpow_add hδ]; norm_num
  rw [hp1, hp2]
  field_simp [hν, (Real.rpow_pos_of_pos hδ (4 / 3)).ne']
  ring

/-- Critical hyperbolicity threshold $\Delta_\flat = \nu^{-3/2}$ for Hadamard (`line 779`). -/
noncomputable def hadDeltaFlat (ν : ℝ) : ℝ := (1 / ν) ^ (3 / 2 : ℝ)

/-- Sufficient existence threshold $\Delta_\sharp = (1/(2\nu))^{3/2}$ for Hadamard (`line 785`). -/
noncomputable def hadDeltaSharp (ν : ℝ) : ℝ := (1 / (2 * ν)) ^ (3 / 2 : ℝ)

theorem hadDeltaFlat_def (ν : ℝ) : hadDeltaFlat ν = (1 / ν) ^ (3 / 2 : ℝ) := by rfl

theorem hadDeltaSharp_def (ν : ℝ) : hadDeltaSharp ν = (1 / (2 * ν)) ^ (3 / 2 : ℝ) := by rfl

/-- For $\nu \in (0, 1/2)$, $1 < \Delta_\sharp(\nu) < \Delta_\flat(\nu)$. -/
theorem hadDeltaSharp_bounds {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν < 1 / 2) :
    1 < hadDeltaSharp ν ∧ hadDeltaSharp ν < hadDeltaFlat ν := by
  rw [hadDeltaSharp_def, hadDeltaFlat_def]
  have h1 : 1 < 1 / (2 * ν) := by rw [one_lt_div (by linarith)]; linarith
  have h2 : 1 / (2 * ν) < 1 / ν := by
    rw [div_lt_div_iff₀ (by linarith) hν0]; linarith
  exact ⟨Real.one_lt_rpow h1 (by norm_num),
    Real.rpow_lt_rpow (by positivity) h2 (by norm_num)⟩

/-- Positivity of Hadamard center pressure for $\nu > 0$ holds iff $\delta_c > 1$. -/
theorem hadPrad_diag_pos_iff {κ ν δc : ℝ} (hκ : 0 < κ) (hν0 : 0 < ν) (hδ : 0 < δc) :
    0 < powerPrad hadExponents κ (hadAlpha ν) δc δc ↔ 1 < δc := by
  rw [hadPrad_diag κ ν (by linarith) hδ]
  have hden : 0 < (1 + ν) * δc ^ (1 / 3 : ℝ) := mul_pos (by linarith) (Real.rpow_pos_of_pos hδ _)
  have hfac : 0 < ν * δc ^ (1 / 3 : ℝ) + 1 := by
    have := Real.rpow_pos_of_pos hδ (1 / 3 : ℝ); nlinarith
  rw [mul_pos_iff_of_pos_left hκ, div_pos_iff_of_pos_right hden]
  constructor
  · intro h
    have h1 : 1 < δc ^ (1 / 3 : ℝ) := by nlinarith
    by_contra hle; push Not at hle
    have := Real.rpow_le_rpow hδ.le hle (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.one_rpow] at this; linarith
  · intro h1
    have := Real.one_lt_rpow h1 (by norm_num : (0 : ℝ) < 1 / 3)
    nlinarith

end Papers.arxiv_2104_11131
