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
public import Papers.arxiv_2104_11131.JohnHadamardModels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Power-Law Models and Self-Similar Static Elastic Balls

Formalization of the "Affine models" subsection (``, Proposition 1
``, eqs. `(2.15)`–`(2.17)`) of `arXiv:2104.11131v2`, including the exact derivation
from `(1.3a)`, repaired Proposition 1, and counterexamples to source discrepancies in `(2.15)`,
`(2.16)`,
and `(2.17)`. The affine polytropic family `(2.18)` and the unnumbered `C(θ)` display after
`(2.18)` (line 457) analysis live in `AffinePolytropic.lean`.

## Main declarations

- **Self-similar profile and `(1.3a)` vs `(2.15)`**: `selfSimilarDelta`, `selfSimilarEta`,
  `selfSimilarMassPrimitive`, `hasDerivAt_selfSimilarDelta`,
  `hasDerivAt_selfSimilarMassPrimitive`, `selfSimilarMassPrimitive_zero`,
  `hasDerivAt_cube_mul_selfSimilarEta`, `integral_selfSimilarDelta_mul_sq`,
  `selfSimilarEta_eq_integral`, `SatisfiesStaticBallODE`, `IsAffineConstitutive`,
  `PaperAffineCondition`, `selfSimilar_satisfiesStaticBallODE_iff`,
  `selfSimilar_satisfiesStaticBallODE_power_iff`,
  `not_paperAffineCondition_of_isAffineConstitutive`.
- **Repaired Proposition 1 (`(2.16)`–`(2.17)`) and errata**: `HasUniqueActiveBlock`,
  `powerBlockAffineCoeff`, `powerAHat_scale_single_block`, `powerBHat_scale_single_block`,
  `powerAffine_sum_blocks`, `propsim_activeBlock_vanish_or_match`,
  `propsim_necessary_unique_active_block`, `twoBlockExponents`, `twoBlockAlpha`,
  `twoBlock_activeOuter`, `twoBlock_powerLawLinearSystem`, `twoBlock_isAdmissiblePowerLaw`,
  `twoBlock_affine_counterexample`, `affineC`, `affineCoeff`, `paperAffineC`, `paperAffineCoeff`,
  `alpha_props_of_theta`, `propsim_iff`, `single_active_term_aHat_bHat`, `john_affineC_eq`,
  `john_paperAffineC_eq`, `john_paper_eq217_erratum`.

## Source correspondence

- `Power_law_revision.tex` (`arXiv:2104.11131v2`):
  ``, ``, ``, ``,
  ``.

## Formalization Notes

- Equation `(2.15)` (``, line 421) has a minus sign before $\widehat{b}$
  (should be plus, since $\eta - \delta = -\frac{\alpha}{\alpha+3}\delta$) and omits $G$.
- Proposition 1 necessity (``, lines 425–428, 441): a multi-block admissible power-law
  material can have an extra active block whose $\widehat{a}$ and $\widehat{b}$ terms cancel
  identically at $y = 3/(3+\alpha)$ (`twoBlock_affine_counterexample`); uniqueness of the active
  block requires non-cancellation of each active block (`propsim_necessary_unique_active_block`).
- Proposition 1 sufficiency (``, lines 432, 436, 444–445): `C(θ)` inherits the sign
  error on $\widehat{b}$, the proof double-counts $(3/(3+\alpha))^\theta$, causing `(1-3θ)/(3-3θ)`
  in `c` to appear to power $1$ instead of $1/(1-\theta)$, and $G$ is omitted
  (`john_paper_eq217_erratum`).
-/

public section

namespace Papers.arxiv_2104_11131

open Real Finset

private lemma sum_fin_one {β : Type*} [AddCommMonoid β] {m : ℕ} (hm : m = 1) (f : Fin m → β) :
    ∑ j : Fin m, f j = f ⟨0, hm ▸ by decide⟩ := by
  rw [← Equiv.sum_comp (finCongr hm).symm, Fin.sum_univ_one]; rfl

private lemma sum_fin_two {β : Type*} [AddCommMonoid β] {m : ℕ} (hm : m = 2) (f : Fin m → β) :
    ∑ j : Fin m, f j = f ⟨0, hm ▸ by decide⟩ + f ⟨1, hm ▸ by decide⟩ := by
  rw [← Equiv.sum_comp (finCongr hm).symm, Fin.sum_univ_two]; rfl

private lemma sum_fin_three {β : Type*} [AddCommMonoid β] {m : ℕ} (hm : m = 3) (f : Fin m → β) :
    ∑ j : Fin m, f j = f ⟨0, hm ▸ by decide⟩ + f ⟨1, hm ▸ by decide⟩ + f ⟨2, hm ▸ by decide⟩ := by
  rw [← Equiv.sum_comp (finCongr hm).symm, Fin.sum_univ_three]; rfl

/-! ### 1. Self-Similar Profile, Mass Integral, and Static Ball Equation `(1.3a)` vs `(2.15)` -/

/-- Self-similar density profile $\delta(r) = c r^\alpha$. -/
noncomputable def selfSimilarDelta (c α r : ℝ) : ℝ := c * r ^ α

theorem selfSimilarDelta_def (c α r : ℝ) : selfSimilarDelta c α r = c * r ^ α := by rfl

/-- Associated mean-density profile $\eta(r) = \frac{3}{3 + \alpha} c r^\alpha$. -/
noncomputable def selfSimilarEta (c α r : ℝ) : ℝ := 3 / (3 + α) * (c * r ^ α)

theorem selfSimilarEta_def (c α r : ℝ) :
    selfSimilarEta c α r = 3 / (3 + α) * (c * r ^ α) := by rfl

/-- Enclosed mass primitive $F(s) = \frac{c}{3 + \alpha} s^{3 + \alpha}$ for $\delta(s) s^2$. -/
noncomputable def selfSimilarMassPrimitive (c α s : ℝ) : ℝ := c / (3 + α) * s ^ (3 + α)

theorem selfSimilarMassPrimitive_def (c α s : ℝ) :
    selfSimilarMassPrimitive c α s = c / (3 + α) * s ^ (3 + α) := by rfl

/-- Derivative of `selfSimilarDelta c α` at $r > 0$. -/
theorem hasDerivAt_selfSimilarDelta {c α r : ℝ} (hr : 0 < r) :
    HasDerivAt (selfSimilarDelta c α) (c * α * r ^ (α - 1)) r :=
  ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hr.ne')).const_mul c).congr_deriv (by ring)

/-- Derivative of `selfSimilarMassPrimitive` for $\alpha > -3$ and $r > 0$. -/
theorem hasDerivAt_selfSimilarMassPrimitive {c α r : ℝ} (hα : -3 < α) (hr : 0 < r) :
    HasDerivAt (selfSimilarMassPrimitive c α) (selfSimilarDelta c α r * r ^ 2) r := by
  have h3α : 3 + α ≠ 0 := by linarith
  have h := (Real.hasDerivAt_rpow_const (p := 3 + α) (Or.inl hr.ne')).const_mul (c / (3 + α))
  refine h.congr_deriv ?_
  rw [selfSimilarDelta_def, show r ^ (3 + α - 1) = r ^ α * r ^ 2 by
    rw [show (3 : ℝ) + α - 1 = α + (2 : ℕ) by norm_num; ring, Real.rpow_add hr, Real.rpow_natCast]]
  field_simp [h3α]

/-- The mass primitive vanishes at $s = 0$ for all $\alpha > -3$. -/
theorem selfSimilarMassPrimitive_zero {c α : ℝ} (hα : -3 < α) :
    selfSimilarMassPrimitive c α 0 = 0 := by
  rw [selfSimilarMassPrimitive_def, Real.zero_rpow (by linarith), mul_zero]

/-- Differential form of the mean-density relation: $(r^3 \eta)' = 3 r^2 \delta$ for $r > 0$. -/
theorem hasDerivAt_cube_mul_selfSimilarEta {c α r : ℝ} (hα : -3 < α) (hr : 0 < r) :
    HasDerivAt (fun s ↦ s ^ 3 * selfSimilarEta c α s)
      (3 * r ^ 2 * selfSimilarDelta c α r) r := by
  have hprim := (hasDerivAt_selfSimilarMassPrimitive (c := c) hα hr).const_mul 3
  have heq : (fun s ↦ 3 * selfSimilarMassPrimitive c α s) =ᶠ[nhds r]
      fun s ↦ s ^ 3 * selfSimilarEta c α s := by
    filter_upwards [lt_mem_nhds hr] with s hs
    rw [selfSimilarMassPrimitive_def, selfSimilarEta_def,
      show (3 : ℝ) + α = (3 : ℕ) + α by norm_num, Real.rpow_add hs, Real.rpow_natCast]; ring
  exact (hprim.congr_of_eventuallyEq heq.symm).congr_deriv (by ring)

/-- Exact mass integral identity for all $\alpha > -3$ and $r > 0$. -/
theorem integral_selfSimilarDelta_mul_sq {c α r : ℝ} (hα : -3 < α) (hr : 0 < r) :
    ∫ s in (0 : ℝ)..r, selfSimilarDelta c α s * s ^ 2 = r ^ 3 / 3 * selfSimilarEta c α r := by
  have hcongr : ∫ s in (0 : ℝ)..r, selfSimilarDelta c α s * s ^ 2 =
      ∫ s in (0 : ℝ)..r, c * s ^ (α + 2) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le hr.le] at hs
    rw [selfSimilarDelta_def, mul_assoc, ← Real.rpow_natCast s 2, ← Real.rpow_add hs.1]; norm_num
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α + 2)),
    show (α + 2) + 1 = 3 + α by ring, Real.zero_rpow (by linarith), sub_zero, selfSimilarEta_def,
    show r ^ (3 + α) = r ^ 3 * r ^ α by
      rw [show (3 : ℝ) + α = (3 : ℕ) + α by norm_num, Real.rpow_add hr, Real.rpow_natCast]]
  ring

/-- Integral mean-density relation $\eta(r) = \frac{3}{r^3} \int_0^r \delta(s) s^2\,ds$ from
`(1.3a)` for all $\alpha > -3$ and $r > 0$. -/
theorem selfSimilarEta_eq_integral {c α r : ℝ} (hα : -3 < α) (hr : 0 < r) :
    selfSimilarEta c α r = 3 / r ^ 3 * ∫ s in (0 : ℝ)..r, selfSimilarDelta c α s * s ^ 2 := by
  rw [integral_selfSimilarDelta_mul_sq hα hr]; field_simp [hr.ne']

/-- Static self-gravitating elastic ball ODE `(1.3a)` (``) for $r > 0$. -/
def SatisfiesStaticBallODE (aHat bHat : ℝ → ℝ → ℝ) (G K : ℝ) (δ η : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r →
    aHat (δ r) (η r) * deriv δ r =
      bHat (δ r) (η r) / r * (η r - δ r) - (4 * Real.pi * G / 3) * K ^ 2 * r * η r * δ r

theorem satisfiesStaticBallODE_iff {aHat bHat : ℝ → ℝ → ℝ} {G K : ℝ} {δ η : ℝ → ℝ} :
    SatisfiesStaticBallODE aHat bHat G K δ η ↔
      ∀ r : ℝ, 0 < r →
        aHat (δ r) (η r) * deriv δ r =
          bHat (δ r) (η r) / r * (η r - δ r) -
            (4 * Real.pi * G / 3) * K ^ 2 * r * η r * δ r := by exact Iff.rfl

/-- Corrected affine constitutive condition derived from `(1.3a)` (for $\alpha \notin \{0, -3\}$,
with `+` before $\widehat{b}$ and Newton's constant $G$ retained). -/
def IsAffineConstitutive (aHat bHat : ℝ → ℝ → ℝ) (G K c α : ℝ) : Prop :=
  α ≠ 0 ∧ α ≠ -3 ∧
    ∀ δ : ℝ, 0 < δ →
      aHat δ (3 / (3 + α) * δ) * α + bHat δ (3 / (3 + α) * δ) * (α / (α + 3)) +
        (4 * Real.pi * G / 3) * K ^ 2 * (3 / (3 + α)) * c ^ (-(2 / α)) * δ ^ (1 + 2 / α) = 0

theorem isAffineConstitutive_iff {aHat bHat : ℝ → ℝ → ℝ} {G K c α : ℝ} :
    IsAffineConstitutive aHat bHat G K c α ↔
      α ≠ 0 ∧ α ≠ -3 ∧
        ∀ δ : ℝ, 0 < δ →
          aHat δ (3 / (3 + α) * δ) * α + bHat δ (3 / (3 + α) * δ) * (α / (α + 3)) +
            (4 * Real.pi * G / 3) * K ^ 2 * (3 / (3 + α)) * c ^ (-(2 / α)) *
              δ ^ (1 + 2 / α) = 0 := by exact Iff.rfl

/-- Verbatim printed equation `(2.15)` (``, line 421) of
`arXiv:2104.11131v2` (for $\alpha \notin \{0, -3\}$, with a minus sign before $\widehat{b}$
and $G$ omitted ($G = 1$)). -/
def PaperAffineCondition (aHat bHat : ℝ → ℝ → ℝ) (K c α : ℝ) : Prop :=
  α ≠ 0 ∧ α ≠ -3 ∧
    ∀ δ : ℝ, 0 < δ →
      aHat δ (3 / (3 + α) * δ) * α - bHat δ (3 / (3 + α) * δ) * (α / (α + 3)) +
        (4 * Real.pi / 3) * K ^ 2 * (3 / (3 + α)) * c ^ (-(2 / α)) * δ ^ (1 + 2 / α) = 0

theorem paperAffineCondition_iff {aHat bHat : ℝ → ℝ → ℝ} {K c α : ℝ} :
    PaperAffineCondition aHat bHat K c α ↔
      α ≠ 0 ∧ α ≠ -3 ∧
        ∀ δ : ℝ, 0 < δ →
          aHat δ (3 / (3 + α) * δ) * α - bHat δ (3 / (3 + α) * δ) * (α / (α + 3)) +
            (4 * Real.pi / 3) * K ^ 2 * (3 / (3 + α)) * c ^ (-(2 / α)) *
              δ ^ (1 + 2 / α) = 0 := by exact Iff.rfl

private lemma selfSimilar_ode_pointwise_iff (aHat bHat : ℝ → ℝ → ℝ) {G K c α r : ℝ}
    (hc : 0 < c) (hα : -3 < α) (hα0 : α ≠ 0) (hr : 0 < r) :
    (aHat (selfSimilarDelta c α r) (selfSimilarEta c α r) * deriv (selfSimilarDelta c α) r =
      bHat (selfSimilarDelta c α r) (selfSimilarEta c α r) / r *
        (selfSimilarEta c α r - selfSimilarDelta c α r) -
      (4 * Real.pi * G / 3) * K ^ 2 * r * selfSimilarEta c α r * selfSimilarDelta c α r) ↔
    (aHat (selfSimilarDelta c α r) (3 / (3 + α) * selfSimilarDelta c α r) * α +
      bHat (selfSimilarDelta c α r) (3 / (3 + α) * selfSimilarDelta c α r) * (α / (α + 3)) +
      (4 * Real.pi * G / 3) * K ^ 2 * (3 / (3 + α)) * c ^ (-(2 / α)) *
        (selfSimilarDelta c α r) ^ (1 + 2 / α) = 0) := by
  have h3α : 3 + α ≠ 0 := by linarith
  have hα3 : α + 3 ≠ 0 := by linarith
  set δ := selfSimilarDelta c α r
  have hδ : 0 < δ := mul_pos hc (Real.rpow_pos_of_pos hr α)
  have hderiv : deriv (selfSimilarDelta c α) r = α * δ / r := by
    rw [(hasDerivAt_selfSimilarDelta hr).deriv]; simp only [δ, selfSimilarDelta_def]
    rw [Real.rpow_sub hr, Real.rpow_one]; ring
  have hdiff : 3 / (3 + α) * δ - δ = -(α / (α + 3)) * δ := by field_simp [h3α, hα3]; ring
  have hgrav : c ^ (-(2 / α)) * δ ^ (1 + 2 / α) = r ^ 2 * δ := by
    rw [Real.rpow_add hδ, Real.rpow_one]
    have hpow : c ^ (-(2 / α)) * δ ^ (2 / α) = r ^ 2 := by
      simp only [δ, selfSimilarDelta_def]
      rw [Real.mul_rpow hc.le (Real.rpow_pos_of_pos hr α).le, ← Real.rpow_mul hr.le,
        mul_div_cancel₀ 2 hα0, ← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero,
        one_mul, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    calc c ^ (-(2 / α)) * (δ * δ ^ (2 / α)) = (c ^ (-(2 / α)) * δ ^ (2 / α)) * δ := by ring
      _ = r ^ 2 * δ := by rw [hpow]
  change (aHat δ (3 / (3 + α) * δ) * deriv (selfSimilarDelta c α) r =
      bHat δ (3 / (3 + α) * δ) / r * (3 / (3 + α) * δ - δ) -
        (4 * Real.pi * G / 3) * K ^ 2 * r * (3 / (3 + α) * δ) * δ) ↔ _
  rw [hderiv, hdiff, mul_assoc _ (c ^ (-(2 / α))), hgrav]
  constructor <;> intro h
  · have hm := congrArg (fun x ↦ x * (r / δ)) h; field_simp [hr.ne', hδ.ne'] at hm ⊢; linarith
  · have hm := congrArg (fun x ↦ x * (δ / r)) h; field_simp [hr.ne', hδ.ne'] at hm ⊢; linarith

/-- Exact equivalence between the static ball ODE `(1.3a)` for $\delta(r) = c r^\alpha$,
$\eta(r) = \frac{3}{3+\alpha}\delta(r)$ and `IsAffineConstitutive` for $c > 0$,
$\alpha > -3$, $\alpha \ne 0$. -/
theorem selfSimilar_satisfiesStaticBallODE_iff {aHat bHat : ℝ → ℝ → ℝ} {G K c α : ℝ}
    (hc : 0 < c) (hα : -3 < α) (hα0 : α ≠ 0) :
    SatisfiesStaticBallODE aHat bHat G K (selfSimilarDelta c α) (selfSimilarEta c α) ↔
      IsAffineConstitutive aHat bHat G K c α := by
  constructor
  · intro hode
    refine ⟨hα0, ne_of_gt hα, fun δ hδ ↦ ?_⟩
    set r := (δ / c) ^ (1 / α)
    have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hδ hc) _
    have hδr : selfSimilarDelta c α r = δ := by
      simp only [selfSimilarDelta_def, r]
      rw [← Real.rpow_mul (div_pos hδ hc).le, one_div_mul_cancel hα0, Real.rpow_one]
      field_simp [hc.ne']
    have hpt := (selfSimilar_ode_pointwise_iff aHat bHat hc hα hα0 hr).mp (hode r hr)
    rwa [hδr] at hpt
  · rintro ⟨_, _, haff⟩ r hr
    exact (selfSimilar_ode_pointwise_iff aHat bHat hc hα hα0 hr).mpr
      (haff _ (mul_pos hc (Real.rpow_pos_of_pos hr α)))

/-- Bridge connecting `(1.3a)` on `(generalAHat, generalBHat)` of a power-law material to
`IsAffineConstitutive (powerAHat e κ α) (powerBHat e κ α)`. -/
theorem selfSimilar_satisfiesStaticBallODE_power_iff (e : PowerLawExponents) (κ : ℝ)
    {α : (j : Fin e.m) → Fin (e.n j) → ℝ}
    (hiso : ∀ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) = 0)
    {G K c α_exp : ℝ} (hc : 0 < c) (hα : -3 < α_exp) (hα0 : α_exp ≠ 0) :
    SatisfiesStaticBallODE (generalAHat (powerPrad e κ α))
        (generalBHat (powerPrad e κ α) (powerPtan e κ α)) G K
        (selfSimilarDelta c α_exp) (selfSimilarEta c α_exp) ↔
      IsAffineConstitutive (powerAHat e κ α) (powerBHat e κ α) G K c α_exp := by
  rw [← selfSimilar_satisfiesStaticBallODE_iff hc hα hα0]
  refine forall_congr' fun r ↦ imp_congr_right fun hr ↦ ?_
  have hδ : 0 < selfSimilarDelta c α_exp r := mul_pos hc (Real.rpow_pos_of_pos hr α_exp)
  have hη : 0 < selfSimilarEta c α_exp r := mul_pos (div_pos (by norm_num) (by linarith)) hδ
  have hne : selfSimilarDelta c α_exp r ≠ selfSimilarEta c α_exp r := by
    rw [selfSimilarEta_def, ← selfSimilarDelta_def]; intro heq
    have h1 : (1 : ℝ) = 3 / (3 + α_exp) := mul_right_cancel₀ hδ.ne' (by linarith)
    have h3α : 3 + α_exp ≠ 0 := by linarith
    field_simp [h3α] at h1; exact hα0 (by linarith)
  rw [generalAHat_powerStoredEnergy_eq e κ α hδ hη,
    generalBHat_powerStoredEnergy_eq e κ hiso hδ hη hne]

/-- Any solution of `IsAffineConstitutive` at $G = 1$ with $\widehat{b}(\delta, \frac{3}{3+\alpha}
\delta) \ne 0$ for some $\delta > 0$ violates printed `(2.15)` (`PaperAffineCondition`). -/
theorem not_paperAffineCondition_of_isAffineConstitutive {aHat bHat : ℝ → ℝ → ℝ}
    {K c α δ : ℝ} (hα : -3 < α) (hα0 : α ≠ 0) (hδ : 0 < δ)
    (hb : bHat δ (3 / (3 + α) * δ) ≠ 0)
    (haff : IsAffineConstitutive aHat bHat 1 K c α) :
    ¬ PaperAffineCondition aHat bHat K c α := by
  intro hpaper
  have hzero : 2 * bHat δ (3 / (3 + α) * δ) * (α / (α + 3)) = 0 := by
    linarith [haff.2.2 δ hδ, hpaper.2.2 δ hδ]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hb) (div_ne_zero hα0 (by linarith)) hzero

/-! ### 2. Repaired Proposition 1 (``, eqs. `(2.16)`–`(2.17)`) and Errata -/

/-- Single-active-block condition `(2.16)` (``): $q$ is the unique block with
$I_q \ne \varnothing$. -/
def HasUniqueActiveBlock (e : PowerLawExponents) (q : Fin e.m) : Prop := activeOuter e = {q}

@[simp]
theorem hasUniqueActiveBlock_iff {e : PowerLawExponents} {q : Fin e.m} :
    HasUniqueActiveBlock e q ↔ activeOuter e = {q} := by exact Iff.rfl

/-- Exact coefficient of $\delta^{\theta_j}$ contributed by outer block $j$ in
`IsAffineConstitutive (powerAHat e κ α) (powerBHat e κ α)` at self-similar exponent $\alpha$. -/
noncomputable def powerBlockAffineCoeff (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (α_exp : ℝ) (j : Fin e.m) : ℝ :=
  let y := 3 / (3 + α_exp)
  κ * y ^ (e.θ j) *
    (α_exp * ∑ i ∈ activeInner e j,
        α j i * e.β j i * (1 + e.β j i) * (1 / y) ^ (e.β j i) +
      3 * (α_exp / (α_exp + 3)) * ∑ i ∈ activeInner e j,
        α j i * (e.θ j - e.β j i) *
          (((1 / y) ^ (1 + e.β j i) - 1 / y) / (1 - 1 / y) +
            e.β j i * (1 / y) ^ (1 + e.β j i)))

theorem powerBlockAffineCoeff_def (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (α_exp : ℝ) (j : Fin e.m) :
    powerBlockAffineCoeff e κ α α_exp j =
      κ * (3 / (3 + α_exp)) ^ (e.θ j) *
        (α_exp * ∑ i ∈ activeInner e j,
            α j i * e.β j i * (1 + e.β j i) * (1 / (3 / (3 + α_exp))) ^ (e.β j i) +
          3 * (α_exp / (α_exp + 3)) * ∑ i ∈ activeInner e j,
            α j i * (e.θ j - e.β j i) *
              (((1 / (3 / (3 + α_exp))) ^ (1 + e.β j i) - 1 / (3 / (3 + α_exp))) /
                  (1 - 1 / (3 / (3 + α_exp))) +
                e.β j i * (1 / (3 / (3 + α_exp))) ^ (1 + e.β j i))) := by rfl

/-- Exact $\delta$-scaling of `powerAHat` for a single active block (`powerAHat 1 y` already
contains $y^{\theta_q}$, unlike lines 444–445 of `arXiv:2104.11131v2`). -/
theorem powerAHat_scale_single_block {e : PowerLawExponents} {q : Fin e.m}
    (hq : HasUniqueActiveBlock e q) (κ : ℝ) (α : (j : Fin e.m) → Fin (e.n j) → ℝ)
    {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    powerAHat e κ α δ (y * δ) = powerAHat e κ α 1 y * δ ^ (e.θ q) := by
  rw [powerAHat_def, powerAHat_def, hasUniqueActiveBlock_iff.mp hq,
    Finset.sum_singleton, Finset.sum_singleton,
    show δ / (y * δ) = 1 / y by field_simp [hδ.ne', hy.ne'], Real.mul_rpow hy.le hδ.le]
  ring

/-- Exact $\delta$-scaling of `powerBHat` for a single active block ($y \ne 1$). -/
theorem powerBHat_scale_single_block {e : PowerLawExponents} {q : Fin e.m}
    (hq : HasUniqueActiveBlock e q) (κ : ℝ) (α : (j : Fin e.m) → Fin (e.n j) → ℝ)
    {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) (hy1 : y ≠ 1) :
    powerBHat e κ α δ (y * δ) = powerBHat e κ α 1 y * δ ^ (e.θ q) := by
  have hne : δ ≠ y * δ := fun h ↦ hy1 (mul_right_cancel₀ hδ.ne' (by linarith))
  have h1y : (1 : ℝ) ≠ y := hy1.symm
  rw [powerBHat_def, powerBHat_def, hasUniqueActiveBlock_iff.mp hq]
  simp only [hne, h1y, ↓reduceIte, Finset.sum_singleton]
  rw [show δ / (y * δ) = 1 / y by field_simp [hδ.ne', hy.ne'], Real.mul_rpow hy.le hδ.le]
  ring

/-- Block-by-block power-series expansion of the constitutive part of `IsAffineConstitutive`. -/
theorem powerAffine_sum_blocks (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ)
    {α_exp δ : ℝ} (hα : -3 < α_exp) (hα0 : α_exp ≠ 0) (hδ : 0 < δ) :
    powerAHat e κ α δ (3 / (3 + α_exp) * δ) * α_exp +
        powerBHat e κ α δ (3 / (3 + α_exp) * δ) * (α_exp / (α_exp + 3)) =
      ∑ j ∈ activeOuter e, powerBlockAffineCoeff e κ α α_exp j * δ ^ (e.θ j) := by
  set y := 3 / (3 + α_exp)
  have hy : 0 < y := div_pos (by norm_num) (by linarith)
  have hy1 : y ≠ 1 := fun h ↦ by
    have h3α : 3 + α_exp ≠ 0 := by linarith
    simp only [y] at h; field_simp [h3α] at h; exact hα0 (by linarith)
  have hne : δ ≠ y * δ := fun h ↦ hy1 (mul_right_cancel₀ hδ.ne' (by linarith))
  have hdiv : δ / (y * δ) = 1 / y := by field_simp [hδ.ne', hy.ne']
  rw [powerAHat_def, powerBHat_def]
  simp only [hne, ↓reduceIte]
  simp_rw [hdiv, Real.mul_rpow hy.le hδ.le, powerBlockAffineCoeff_def]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [y]; ring

private lemma sum_rpow_eq_zero_finset {ι : Type*} (s : Finset ι) {γ c : ι → ℝ}
    (hinj : Set.InjOn γ s) (h : ∀ δ : ℝ, 0 < δ → ∑ j ∈ s, c j * δ ^ (γ j) = 0) :
    ∀ j ∈ s, c j = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro j hj
    obtain ⟨jmax, hjmax, hmax⟩ := s.exists_max_image γ ⟨j, hj⟩
    have hcmax : c jmax = 0 := by
      have htend : Filter.Tendsto (fun x : ℝ ↦ ∑ k ∈ s, c k * Real.exp ((γ k - γ jmax) * x))
          Filter.atTop (nhds (c jmax)) := by
        have hsplit : ∀ x : ℝ, ∑ k ∈ s, c k * Real.exp ((γ k - γ jmax) * x) =
            c jmax + ∑ k ∈ s.erase jmax, c k * Real.exp ((γ k - γ jmax) * x) := fun x ↦ by
          rw [← Finset.add_sum_erase s _ hjmax]; simp
        simp_rw [hsplit]
        have hterm : ∀ k ∈ s.erase jmax,
            Filter.Tendsto (fun x : ℝ ↦ c k * Real.exp ((γ k - γ jmax) * x))
              Filter.atTop (nhds 0) := by
          intro k hk
          have hlt : γ k < γ jmax := lt_of_le_of_ne (hmax k (Finset.mem_erase.mp hk).2)
            fun heq ↦ (Finset.mem_erase.mp hk).1 (hinj (Finset.mem_erase.mp hk).2 hjmax heq)
          have hexp := Real.tendsto_exp_atBot.comp
            (Filter.Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hlt) Filter.tendsto_id)
          simpa using hexp.const_mul (c k)
        have hzero : Filter.Tendsto
            (fun x : ℝ ↦ ∑ k ∈ s.erase jmax, c k * Real.exp ((γ k - γ jmax) * x))
            Filter.atTop (nhds 0) := by
          simpa using tendsto_finsetSum _ hterm
        simpa only [add_zero] using tendsto_const_nhds.add hzero
      have h0 : ∀ x : ℝ, ∑ k ∈ s, c k * Real.exp ((γ k - γ jmax) * x) = 0 := fun x ↦ by
        have hm : (∑ k ∈ s, c k * (Real.exp x) ^ (γ k)) * Real.exp (-γ jmax * x) = 0 := by
          rw [h (Real.exp x) (Real.exp_pos x), zero_mul]
        rw [Finset.sum_mul] at hm; rw [← hm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, mul_assoc, ← Real.exp_add]
        congr 2; ring
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun x ↦ (h0 x).symm)
    by_cases hjj : j = jmax
    · exact hjj ▸ hcmax
    · refine ih (s.erase jmax) (Finset.erase_ssubset hjmax)
        (hinj.mono (Finset.erase_subset jmax s)) (fun δ hδ ↦ ?_) j (Finset.mem_erase.mpr ⟨hjj, hj⟩)
      have h1 := h δ hδ
      rwa [← Finset.add_sum_erase s _ hjmax, hcmax, zero_mul, zero_add] at h1

/-- Structural necessity for `IsAffineConstitutive` on any power-law material: $\alpha \ne 0$,
some active block $q \in J$ matches $\theta_q = 1 + 2/\alpha$, and every other active block
$j \in J \setminus \{q\}$ has `powerBlockAffineCoeff e κ α α_exp j = 0`. -/
theorem propsim_activeBlock_vanish_or_match {e : PowerLawExponents} {κ : ℝ}
    {α : (j : Fin e.m) → Fin (e.n j) → ℝ} {G K c α_exp : ℝ}
    (hG : 0 < G) (hK : 0 < K) (hc : 0 < c) (hα : -3 < α_exp)
    (haff : IsAffineConstitutive (powerAHat e κ α) (powerBHat e κ α) G K c α_exp) :
    α_exp ≠ 0 ∧
    (∃ q ∈ activeOuter e, e.θ q = 1 + 2 / α_exp ∧ powerBlockAffineCoeff e κ α α_exp q ≠ 0) ∧
    (∀ j ∈ activeOuter e, e.θ j ≠ 1 + 2 / α_exp → powerBlockAffineCoeff e κ α α_exp j = 0) := by
  rcases haff with ⟨hα0, -, haff_eq⟩
  set gCoeff := (4 * Real.pi * G / 3) * K ^ 2 * (3 / (3 + α_exp)) * c ^ (-(2 / α_exp))
  have hg_pos : 0 < gCoeff := by
    have h3α : 0 < 3 + α_exp := by linarith
    have hc_pow : 0 < c ^ (-(2 / α_exp)) := Real.rpow_pos_of_pos hc _
    positivity
  have hsum : ∀ δ : ℝ, 0 < δ →
      ∑ j ∈ activeOuter e, powerBlockAffineCoeff e κ α α_exp j * δ ^ (e.θ j) +
        gCoeff * δ ^ (1 + 2 / α_exp) = 0 := fun δ hδ ↦ by
    rw [← powerAffine_sum_blocks e κ α hα hα0 hδ]; exact haff_eq δ hδ
  by_cases hex : ∃ q ∈ activeOuter e, e.θ q = 1 + 2 / α_exp
  · obtain ⟨q, hq_mem, hq_eq⟩ := hex
    let coeff : Fin e.m → ℝ := fun j ↦
      if j = q then powerBlockAffineCoeff e κ α α_exp j + gCoeff
      else powerBlockAffineCoeff e κ α α_exp j
    have hzero := sum_rpow_eq_zero_finset (activeOuter e) (e.hθ_mono.injective.injOn) (c := coeff)
      fun δ hδ ↦ by
        have hrw : ∑ j ∈ activeOuter e, coeff j * δ ^ (e.θ j) =
            ∑ j ∈ activeOuter e, powerBlockAffineCoeff e κ α α_exp j * δ ^ (e.θ j) +
              gCoeff * δ ^ (1 + 2 / α_exp) := by
          rw [← Finset.add_sum_erase (activeOuter e) _ hq_mem,
            ← Finset.add_sum_erase (activeOuter e) _ hq_mem]
          have htail : ∑ j ∈ (activeOuter e).erase q, coeff j * δ ^ (e.θ j) =
              ∑ j ∈ (activeOuter e).erase q,
                powerBlockAffineCoeff e κ α α_exp j * δ ^ (e.θ j) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [coeff, (Finset.mem_erase.mp hj).1]
          rw [htail, hq_eq]; simp only [coeff, ↓reduceIte]; ring
        rw [hrw, hsum δ hδ]
    have hq_val : powerBlockAffineCoeff e κ α α_exp q + gCoeff = 0 := by
      simpa [coeff] using hzero q hq_mem
    refine ⟨hα0, ⟨q, hq_mem, hq_eq, by linarith⟩, fun j hj hne ↦ ?_⟩
    have hjq : j ≠ q := fun h ↦ hne (h ▸ hq_eq)
    simpa [coeff, hjq] using hzero j hj
  · exfalso; push Not at hex
    let s : Finset (Option (Fin e.m)) := insert none ((activeOuter e).image some)
    let γ : Option (Fin e.m) → ℝ := fun o ↦ o.elim (1 + 2 / α_exp) e.θ
    let cf : Option (Fin e.m) → ℝ := fun o ↦ o.elim gCoeff (powerBlockAffineCoeff e κ α α_exp)
    have hinj : Set.InjOn γ s := by
      intro a ha b hb hab
      cases a with
      | none => cases b with
        | none => rfl
        | some j =>
          simp only [s, Finset.mem_coe, Finset.mem_insert, reduceCtorEq, Finset.mem_image,
            Option.some.injEq, exists_eq_right, false_or] at hb
          exact absurd hab.symm (hex j hb)
      | some i => cases b with
        | none =>
          simp only [s, Finset.mem_coe, Finset.mem_insert, reduceCtorEq, Finset.mem_image,
            Option.some.injEq, exists_eq_right, false_or] at ha
          exact absurd hab (hex i ha)
        | some j => exact congrArg some (e.hθ_mono.injective hab)
    have h0 := sum_rpow_eq_zero_finset s (γ := γ) (c := cf) hinj (fun δ hδ ↦ by
      have hnot : (none : Option (Fin e.m)) ∉ (activeOuter e).image some := by simp
      rw [Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
      simpa [γ, cf, add_comm] using hsum δ hδ) none (Finset.mem_insert_self _ _)
    exact hg_pos.ne' h0

/-- Repaired necessity part of Proposition 1 (`(2.16)`): assuming every active block has a
non-vanishing combined affine coefficient at $y = 3/(3+\alpha)$, `IsAffineConstitutive` forces a
unique active outer block $q$ with $\theta_q = 1 + 2/\alpha$. -/
theorem propsim_necessary_unique_active_block {e : PowerLawExponents} {κ : ℝ}
    {α : (j : Fin e.m) → Fin (e.n j) → ℝ} {G K c α_exp : ℝ}
    (hG : 0 < G) (hK : 0 < K) (hc : 0 < c) (hα : -3 < α_exp)
    (haff : IsAffineConstitutive (powerAHat e κ α) (powerBHat e κ α) G K c α_exp)
    (hnoncancel : ∀ j ∈ activeOuter e, powerBlockAffineCoeff e κ α α_exp j ≠ 0) :
    ∃ q : Fin e.m, HasUniqueActiveBlock e q ∧ e.θ q = 1 + 2 / α_exp := by
  obtain ⟨_, ⟨q, hq_mem, hq_eq, _⟩, hvan⟩ :=
    propsim_activeBlock_vanish_or_match hG hK hc hα haff
  refine ⟨q, ?_, hq_eq⟩
  rw [hasUniqueActiveBlock_iff]; ext j; simp only [Finset.mem_singleton]
  exact ⟨fun hj ↦ by
    by_contra hne
    exact hnoncancel j hj (hvan j hj fun h ↦ hne (e.hθ_mono.injective (h.trans hq_eq.symm))),
    fun h ↦ h ▸ hq_mem⟩

/-- Counterexample exponent data of type `(1, 2, 2)` with $\theta = (-1, -2/3, 3)$ showing that
`(2.16)` is not necessary without a non-cancellation condition on active blocks. -/
noncomputable def twoBlockExponents : PowerLawExponents where
  m := 3
  hm := by decide
  n := fun | 0 => 1 | 1 => 2 | 2 => 2
  hn_pos j := by fin_cases j <;> decide
  θ := ![-1, -2 / 3, 3]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  β j := match j with | 0 => ![-1] | 1 => ![-2, 0] | 2 => ![-2, 0]
  hβ_mono j a b hab := by fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
  h_singleton j hj := by
    fin_cases j
    · exact ⟨by norm_num, by simp⟩
    · simp at hj
    · simp at hj
  h_nontriv_β := ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by simp, by simp⟩
  h_gt_one := ⟨⟨1, by decide⟩, by decide⟩

private lemma twoBlock_θ0 : twoBlockExponents.θ ⟨0, by decide⟩ = -1 := rfl
private lemma twoBlock_θ1 : twoBlockExponents.θ ⟨1, by decide⟩ = -2 / 3 := rfl
private lemma twoBlock_θ2 : twoBlockExponents.θ ⟨2, by decide⟩ = 3 := rfl
private lemma twoBlock_β00 : twoBlockExponents.β ⟨0, by decide⟩ ⟨0, by decide⟩ = -1 := rfl
private lemma twoBlock_β10 : twoBlockExponents.β ⟨1, by decide⟩ ⟨0, by decide⟩ = -2 := rfl
private lemma twoBlock_β11 : twoBlockExponents.β ⟨1, by decide⟩ ⟨1, by decide⟩ = 0 := rfl
private lemma twoBlock_β20 : twoBlockExponents.β ⟨2, by decide⟩ ⟨0, by decide⟩ = -2 := rfl
private lemma twoBlock_β21 : twoBlockExponents.β ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 := rfl

/-- Admissible coefficients $\alpha_{ij}(\nu)$ for `twoBlockExponents`. -/
noncomputable def twoBlockAlpha (ν : ℝ) (j : Fin twoBlockExponents.m) :
    Fin (twoBlockExponents.n j) → ℝ :=
  fun i ↦ match j.val, i.val with
  | 0, _ => -(3 * (1 - ν) / (1 + ν))
  | 1, 0 => (39 - 33 * ν) / (22 * (1 + ν))
  | 1, _ => (39 - 33 * ν) / (11 * (1 + ν))
  | _, 0 => -(3 / (11 * (1 + ν)))
  | _, _ => 5 / (11 * (1 + ν))

private lemma twoBlock_activeInner_one :
    activeInner twoBlockExponents ⟨1, by decide⟩ = {⟨0, by decide⟩} := by
  ext i; rw [mem_activeInner_iff]; rcases i with ⟨_ | _ | _, hi⟩
  · simp [twoBlock_β10]
  · simp [twoBlock_β11]
  · exfalso; change _ < 2 at hi; omega

private lemma twoBlock_activeInner_two :
    activeInner twoBlockExponents ⟨2, by decide⟩ = {⟨0, by decide⟩} := by
  ext i; rw [mem_activeInner_iff]; rcases i with ⟨_ | _ | _, hi⟩
  · simp [twoBlock_β20]
  · simp [twoBlock_β21]
  · exfalso; change _ < 2 at hi; omega

/-- `twoBlockExponents` has two active outer blocks, violating `(2.16)`. -/
theorem twoBlock_activeOuter :
    activeOuter twoBlockExponents = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
  have h0 : activeInner twoBlockExponents ⟨0, by decide⟩ = ∅ := by
    ext i; rw [mem_activeInner_iff]; rcases i with ⟨_ | _, hi⟩
    · simp [twoBlock_β00]
    · exfalso; change _ < 1 at hi; omega
  ext j; rw [mem_activeOuter_iff]; rcases j with ⟨_ | _ | _ | _, hj⟩
  · simp [h0]
  · simp [twoBlock_activeInner_one]
  · simp [twoBlock_activeInner_two]
  · exfalso; change _ < 3 at hj; omega

/-- `twoBlockAlpha ν` solves `(2.1a)`–`(2.1b)` for every $\nu \ne -1$. -/
theorem twoBlock_powerLawLinearSystem {ν : ℝ} (hν : 1 + ν ≠ 0) :
    PowerLawLinearSystem twoBlockExponents ν (twoBlockAlpha ν) where
  sum_theta := by
    rw [sum_fin_three (rfl : twoBlockExponents.m = 3),
      sum_fin_one (rfl : twoBlockExponents.n ⟨0, by decide⟩ = 1),
      sum_fin_two (rfl : twoBlockExponents.n ⟨1, by decide⟩ = 2),
      sum_fin_two (rfl : twoBlockExponents.n ⟨2, by decide⟩ = 2)]
    simp only [twoBlock_θ0, twoBlock_θ1, twoBlock_θ2, twoBlockAlpha]; field_simp [hν]; ring
  sum_theta_sq := by
    rw [sum_fin_three (rfl : twoBlockExponents.m = 3),
      sum_fin_one (rfl : twoBlockExponents.n ⟨0, by decide⟩ = 1),
      sum_fin_two (rfl : twoBlockExponents.n ⟨1, by decide⟩ = 2),
      sum_fin_two (rfl : twoBlockExponents.n ⟨2, by decide⟩ = 2)]
    simp only [twoBlock_θ0, twoBlock_θ1, twoBlock_θ2, twoBlockAlpha]; field_simp [hν]; ring
  sum_beta_sq := by
    rw [sum_fin_three (rfl : twoBlockExponents.m = 3),
      sum_fin_one (rfl : twoBlockExponents.n ⟨0, by decide⟩ = 1),
      sum_fin_two (rfl : twoBlockExponents.n ⟨1, by decide⟩ = 2),
      sum_fin_two (rfl : twoBlockExponents.n ⟨2, by decide⟩ = 2)]
    simp only [twoBlock_β00, twoBlock_β10, twoBlock_β11, twoBlock_β20, twoBlock_β21,
      twoBlockAlpha]; field_simp [hν]; ring
  iso_block j := by
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · change ∑ i : Fin (twoBlockExponents.n ⟨0, by decide⟩),
        twoBlockAlpha ν ⟨0, by decide⟩ i *
          (twoBlockExponents.θ ⟨0, by decide⟩ - twoBlockExponents.β ⟨0, by decide⟩ i) = 0
      rw [sum_fin_one (rfl : twoBlockExponents.n ⟨0, by decide⟩ = 1)]
      simp [twoBlock_θ0, twoBlock_β00]
    · change ∑ i : Fin (twoBlockExponents.n ⟨1, by decide⟩),
        twoBlockAlpha ν ⟨1, by decide⟩ i *
          (twoBlockExponents.θ ⟨1, by decide⟩ - twoBlockExponents.β ⟨1, by decide⟩ i) = 0
      rw [sum_fin_two (rfl : twoBlockExponents.n ⟨1, by decide⟩ = 2)]
      simp only [twoBlock_θ1, twoBlock_β10, twoBlock_β11, twoBlockAlpha]; field_simp [hν]; ring
    · change ∑ i : Fin (twoBlockExponents.n ⟨2, by decide⟩),
        twoBlockAlpha ν ⟨2, by decide⟩ i *
          (twoBlockExponents.θ ⟨2, by decide⟩ - twoBlockExponents.β ⟨2, by decide⟩ i) = 0
      rw [sum_fin_two (rfl : twoBlockExponents.n ⟨2, by decide⟩ = 2)]
      simp only [twoBlock_θ2, twoBlock_β20, twoBlock_β21, twoBlockAlpha]; field_simp [hν]; ring
    · exfalso; change _ < 3 at hj; omega

/-- `twoBlockExponents` is a valid admissible power-law material (Definition 1) on `(-1, 1/2)`. -/
theorem twoBlock_isAdmissiblePowerLaw : IsAdmissiblePowerLaw twoBlockExponents := by
  rw [isAdmissiblePowerLaw_iff]
  refine ⟨Set.Ioo (-1 : ℝ) (1 / 2), isIntervalInPoissonRange_Ioo (by norm_num) le_rfl le_rfl,
    fun ν ⟨hν1, hν2⟩ ↦ ⟨twoBlockAlpha ν, fun j i ↦ ?_, twoBlock_powerLawLinearSystem (by linarith)⟩⟩
  rcases j with ⟨_ | _ | _ | _, hj⟩ <;> rcases i with ⟨_ | _ | _, hi⟩ <;>
    first | (exfalso; change _ < 3 at hj; omega) | (exfalso; change _ < 2 at hi; omega) |
      (exfalso; change _ < 1 at hi; omega) |
      (dsimp only [twoBlockAlpha]; simp only [neg_ne_zero];
        exact div_ne_zero (by linarith) (by linarith))

private lemma rpow_three_fifths_neg_two : (3 / 5 : ℝ) ^ (-2 : ℝ) = 25 / 9 := by
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rpow_three_fifths_neg_one : (3 / 5 : ℝ) ^ (-1 : ℝ) = 5 / 3 := by
  rw [Real.rpow_neg_one]; norm_num

/-- Erratum counterexample to the unconditional necessity of `(2.16)` in Proposition 1: the
admissible two-active-block material `(twoBlockExponents, twoBlockAlpha ν)` violates
`HasUniqueActiveBlock` yet admits an exact self-similar solution $\delta(r) = c r^{-6/5}$ of
`(1.3a)` because block $j = 2$ ($\theta_2 = 3$) cancels identically at $y = 5/3$. -/
theorem twoBlock_affine_counterexample {κ G K ν : ℝ} (hκ : 0 < κ) (hG : 0 < G) (hK : 0 < K)
    (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2) :
    (¬ ∃ q, HasUniqueActiveBlock twoBlockExponents q) ∧
    ∃ c > 0,
      IsAffineConstitutive (powerAHat twoBlockExponents κ (twoBlockAlpha ν))
        (powerBHat twoBlockExponents κ (twoBlockAlpha ν)) G K c (-6 / 5) ∧
      SatisfiesStaticBallODE
        (generalAHat (powerPrad twoBlockExponents κ (twoBlockAlpha ν)))
        (generalBHat (powerPrad twoBlockExponents κ (twoBlockAlpha ν))
          (powerPtan twoBlockExponents κ (twoBlockAlpha ν)))
        G K (selfSimilarDelta c (-6 / 5)) (selfSimilarEta c (-6 / 5)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    rw [hasUniqueActiveBlock_iff, twoBlock_activeOuter] at hq
    have h1 : (⟨1, by decide⟩ : Fin twoBlockExponents.m) = q :=
      Finset.mem_singleton.mp (hq ▸ by simp)
    have h2 : (⟨2, by decide⟩ : Fin twoBlockExponents.m) = q :=
      Finset.mem_singleton.mp (hq ▸ by simp)
    exact absurd (congrArg Fin.val (h1.trans h2.symm)) (by decide)
  · set A : ℝ := 44 / 9 * κ * (5 / 3 : ℝ) ^ (-2 / 3 : ℝ) * ((39 - 33 * ν) / (22 * (1 + ν)))
    have hA_pos : 0 < A := by
      have h1 : 0 < (5 / 3 : ℝ) ^ (-2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      have h2 : 0 < (39 - 33 * ν) / (22 * (1 + ν)) := div_pos (by linarith) (by linarith)
      positivity
    set c : ℝ := (3 / (4 * Real.pi * G * K ^ 2) * (3 / 5) * A) ^ (3 / 5 : ℝ)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    have hc_pow : (4 * Real.pi * G / 3) * K ^ 2 * (3 / (3 + (-6 / 5 : ℝ))) *
        c ^ (-(2 / (-6 / 5 : ℝ))) = A := by
      rw [show -(2 / (-6 / 5 : ℝ)) = 5 / 3 by norm_num,
        show 3 / (3 + (-6 / 5 : ℝ)) = 5 / 3 by norm_num,
        show c ^ (5 / 3 : ℝ) = 3 / (4 * Real.pi * G * K ^ 2) * (3 / 5) * A by
          simp only [c]; rw [← Real.rpow_mul (by positivity)]; norm_num]
      field_simp [Real.pi_ne_zero, hG.ne', hK.ne']
    have hcoeff1 : powerBlockAffineCoeff twoBlockExponents κ (twoBlockAlpha ν) (-6 / 5)
        ⟨1, by decide⟩ = -A := by
      rw [powerBlockAffineCoeff_def, twoBlock_activeInner_one, Finset.sum_singleton,
        Finset.sum_singleton]
      simp only [twoBlock_θ1, twoBlock_β10, twoBlockAlpha]
      rw [show (3 : ℝ) / (3 + -6 / 5) = 5 / 3 by norm_num,
        show (1 : ℝ) / (5 / 3) = 3 / 5 by norm_num, show (1 : ℝ) + -2 = -1 by norm_num,
        rpow_three_fifths_neg_two, rpow_three_fifths_neg_one]
      simp only [A]; ring
    have hcoeff2 : powerBlockAffineCoeff twoBlockExponents κ (twoBlockAlpha ν) (-6 / 5)
        ⟨2, by decide⟩ = 0 := by
      rw [powerBlockAffineCoeff_def, twoBlock_activeInner_two, Finset.sum_singleton,
        Finset.sum_singleton]
      simp only [twoBlock_θ2, twoBlock_β20, twoBlockAlpha]
      rw [show (3 : ℝ) / (3 + -6 / 5) = 5 / 3 by norm_num,
        show (1 : ℝ) / (5 / 3) = 3 / 5 by norm_num, show (1 : ℝ) + -2 = -1 by norm_num,
        rpow_three_fifths_neg_two, rpow_three_fifths_neg_one]
      ring
    have haff : IsAffineConstitutive (powerAHat twoBlockExponents κ (twoBlockAlpha ν))
        (powerBHat twoBlockExponents κ (twoBlockAlpha ν)) G K c (-6 / 5) :=
      ⟨by norm_num, by norm_num, fun δ hδ ↦ by
        rw [powerAffine_sum_blocks twoBlockExponents κ (twoBlockAlpha ν)
          (by norm_num) (by norm_num) hδ, twoBlock_activeOuter,
          Finset.sum_pair (by decide), hcoeff1, hcoeff2, zero_mul, add_zero, hc_pow]
        simp only [twoBlock_θ1]
        rw [show (1 : ℝ) + 2 / (-6 / 5) = -2 / 3 by norm_num]; ring⟩
    exact ⟨c, hc_pos, haff,
      (selfSimilar_satisfiesStaticBallODE_power_iff twoBlockExponents κ
        (twoBlock_powerLawLinearSystem (by linarith)).iso_block hc_pos
        (by norm_num) (by norm_num)).mpr haff⟩

/-- Repaired self-similar constant $C(\theta)$ for Proposition 1 (`+` sign before $\widehat{b}$). -/
noncomputable def affineC (aHat bHat : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(2 / (θ - 1)) * (aHat 1 ((3 - 3 * θ) / (1 - 3 * θ)) +
    (1 - θ) / (1 - 3 * θ) * bHat 1 ((3 - 3 * θ) / (1 - 3 * θ)))

theorem affineC_def (aHat bHat : ℝ → ℝ → ℝ) (θ : ℝ) :
    affineC aHat bHat θ =
      -(2 / (θ - 1)) * (aHat 1 ((3 - 3 * θ) / (1 - 3 * θ)) +
        (1 - θ) / (1 - 3 * θ) * bHat 1 ((3 - 3 * θ) / (1 - 3 * θ))) := by rfl

/-- Repaired amplitude $c$ in Proposition 1 (retaining $G$ and raising $(1-3\theta)/(3-3\theta)$
to the $1/(1-\theta)$ power). -/
noncomputable def affineCoeff (G K θ Cval : ℝ) : ℝ :=
  (3 / (4 * Real.pi * G * K ^ 2)) ^ (1 / (1 - θ)) *
    ((1 - 3 * θ) / (3 - 3 * θ)) ^ (1 / (1 - θ)) * Cval ^ (1 / (1 - θ))

theorem affineCoeff_def (G K θ Cval : ℝ) :
    affineCoeff G K θ Cval =
      (3 / (4 * Real.pi * G * K ^ 2)) ^ (1 / (1 - θ)) *
        ((1 - 3 * θ) / (3 - 3 * θ)) ^ (1 / (1 - θ)) * Cval ^ (1 / (1 - θ)) := by rfl

/-- Printed constant $C(\theta)$ from Proposition 1 (line 432 of `arXiv:2104.11131v2`). -/
noncomputable def paperAffineC (aHat bHat : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  (2 / (θ - 1)) * ((1 - θ) / (1 - 3 * θ) * bHat 1 ((3 - 3 * θ) / (1 - 3 * θ)) -
    aHat 1 ((3 - 3 * θ) / (1 - 3 * θ)))

theorem paperAffineC_def (aHat bHat : ℝ → ℝ → ℝ) (θ : ℝ) :
    paperAffineC aHat bHat θ =
      (2 / (θ - 1)) * ((1 - θ) / (1 - 3 * θ) * bHat 1 ((3 - 3 * θ) / (1 - 3 * θ)) -
        aHat 1 ((3 - 3 * θ) / (1 - 3 * θ))) := by rfl

/-- Printed amplitude $c$ from `(2.17)` (``, line 436 of `arXiv:2104.11131v2`). -/
noncomputable def paperAffineCoeff (K θ Cval : ℝ) : ℝ :=
  (3 / (4 * Real.pi * K ^ 2)) ^ (1 / (1 - θ)) *
    ((1 - 3 * θ) / (3 - 3 * θ)) * Cval ^ (1 / (1 - θ))

theorem paperAffineCoeff_def (K θ Cval : ℝ) :
    paperAffineCoeff K θ Cval =
      (3 / (4 * Real.pi * K ^ 2)) ^ (1 / (1 - θ)) *
        ((1 - 3 * θ) / (3 - 3 * θ)) * Cval ^ (1 / (1 - θ)) := by rfl

private lemma theta_not_mem_Icc_iff_alpha {θ α_exp : ℝ} (hα : -3 < α_exp) (hα0 : α_exp ≠ 0)
    (heq : θ = 1 + 2 / α_exp) :
    θ ∉ Set.Icc (1 / 3 : ℝ) 1 ∧ α_exp = 2 / (θ - 1) := by
  have hθ1 : θ - 1 = 2 / α_exp := by linarith
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, by rw [hθ1]; field_simp [hα0]⟩
  rcases lt_or_gt_of_ne hα0 with hneg | hpos
  · have : 2 / α_exp < -2 / 3 := by rw [div_lt_iff_of_neg hneg]; linarith
    linarith
  · have : 0 < 2 / α_exp := div_pos two_pos hpos; linarith

/-- Algebraic positivity and nondegeneracy properties of $\theta \notin [1/3, 1]$. -/
theorem alpha_props_of_theta {θ : ℝ} (hθ : θ ∉ Set.Icc (1 / 3 : ℝ) 1) :
    θ ≠ 1 ∧ 1 - 3 * θ ≠ 0 ∧ 0 < (3 - 3 * θ) / (1 - 3 * θ) ∧
      (3 - 3 * θ) / (1 - 3 * θ) ≠ 1 ∧ 0 < (1 - 3 * θ) / (3 - 3 * θ) := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hθ
  rcases hθ with hlt | hgt
  · refine ⟨by linarith, by linarith, div_pos (by linarith) (by linarith), ?_,
      div_pos (by linarith) (by linarith)⟩
    intro h; field_simp [show (1 : ℝ) - 3 * θ ≠ 0 by linarith] at h; linarith
  · refine ⟨by linarith, by linarith, div_pos_of_neg_of_neg (by linarith) (by linarith), ?_,
      div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
    intro h; field_simp [show (1 : ℝ) - 3 * θ ≠ 0 by linarith] at h; linarith

private lemma alpha_identities_of_theta {θ α_exp : ℝ} (hθ : θ ∉ Set.Icc (1 / 3 : ℝ) 1)
    (hα_eq : α_exp = 2 / (θ - 1)) :
    3 / (3 + α_exp) = (3 - 3 * θ) / (1 - 3 * θ) ∧
    α_exp / (α_exp + 3) = (2 / (θ - 1)) * ((1 - θ) / (1 - 3 * θ)) ∧
    1 + 2 / α_exp = θ ∧ -(2 / α_exp) = 1 - θ := by
  obtain ⟨hθ1, h13θ, _, _, _⟩ := alpha_props_of_theta hθ
  have hθm1 : θ - 1 ≠ 0 := sub_ne_zero.mpr hθ1
  have h3α : 3 + α_exp = -(1 - 3 * θ) / (θ - 1) := by rw [hα_eq]; field_simp [hθm1]; ring
  refine ⟨by rw [h3α]; field_simp [hθm1, h13θ]; ring,
    by rw [add_comm, h3α, hα_eq]; field_simp [hθm1, h13θ]; ring,
    by rw [hα_eq]; field_simp [hθm1]; ring,
    by rw [hα_eq]; field_simp [hθm1]; ring⟩

/-- Repaired Proposition 1 (``): for a power-law material with a unique active
outer block $q$ ($\theta := \theta_q$), `IsAffineConstitutive` holds for $\alpha > -3, c > 0$
if and only if $\theta \notin [1/3, 1]$, `affineC > 0`, $\alpha = 2/(\theta - 1)$, and
$c = \mathrm{affineCoeff}(G, K, \theta, C(\theta))$. -/
theorem propsim_iff {e : PowerLawExponents} {q : Fin e.m} (hq : HasUniqueActiveBlock e q)
    (κ : ℝ) (α : (j : Fin e.m) → Fin (e.n j) → ℝ)
    {G K c α_exp : ℝ} (hG : 0 < G) (hK : 0 < K) (hc : 0 < c) (hα : -3 < α_exp) :
    IsAffineConstitutive (powerAHat e κ α) (powerBHat e κ α) G K c α_exp ↔
      (e.θ q ∉ Set.Icc (1 / 3 : ℝ) 1 ∧
        0 < affineC (powerAHat e κ α) (powerBHat e κ α) (e.θ q) ∧
        α_exp = 2 / (e.θ q - 1) ∧
        c = affineCoeff G K (e.θ q) (affineC (powerAHat e κ α) (powerBHat e κ α) (e.θ q))) := by
  constructor
  · intro haff
    obtain ⟨hα0, ⟨q', hq'_mem, hq'_eq, _⟩, _⟩ :=
      propsim_activeBlock_vanish_or_match hG hK hc hα haff
    rw [hq, Finset.mem_singleton] at hq'_mem; subst hq'_mem
    obtain ⟨hθ_out, hα_eq⟩ := theta_not_mem_Icc_iff_alpha hα hα0 hq'_eq
    obtain ⟨hθ1, h13θ, hy_pos, _, hinv_pos⟩ := alpha_props_of_theta hθ_out
    obtain ⟨hy_eq, hα_frac, _, hexp2⟩ := alpha_identities_of_theta hθ_out hα_eq
    have h1θ : 1 - e.θ q' ≠ 0 := fun h ↦ hθ1 (by linarith)
    have h33θ : 3 - 3 * e.θ q' ≠ 0 := fun h ↦ hθ1 (by linarith)
    have h1 := haff.2.2 1 one_pos
    simp only [mul_one, Real.one_rpow] at h1
    rw [hy_eq, hα_frac, hexp2, hα_eq] at h1
    have hC_eq : affineC (powerAHat e κ α) (powerBHat e κ α) (e.θ q') =
        (4 * Real.pi * G / 3) * K ^ 2 * ((3 - 3 * e.θ q') / (1 - 3 * e.θ q')) *
          c ^ (1 - e.θ q') := by rw [affineC_def]; linarith
    have hc_pow_pos : 0 < c ^ (1 - e.θ q') := Real.rpow_pos_of_pos hc _
    have hC_pos : 0 < affineC (powerAHat e κ α) (powerBHat e κ α) (e.θ q') := by
      rw [hC_eq]; positivity
    refine ⟨hθ_out, hC_pos, hα_eq, ?_⟩
    rw [affineCoeff_def, hC_eq]
    have hprod : (3 / (4 * Real.pi * G * K ^ 2)) * ((1 - 3 * e.θ q') / (3 - 3 * e.θ q')) *
        ((4 * Real.pi * G / 3) * K ^ 2 * ((3 - 3 * e.θ q') / (1 - 3 * e.θ q')) *
          c ^ (1 - e.θ q')) = c ^ (1 - e.θ q') := by
      field_simp [Real.pi_ne_zero, hG.ne', hK.ne', h13θ, h33θ]
    rw [← Real.mul_rpow (by positivity) hinv_pos.le,
      ← Real.mul_rpow (by positivity) (by positivity), hprod,
      ← Real.rpow_mul hc.le, mul_one_div_cancel h1θ, Real.rpow_one]
  · rintro ⟨hθ_out, hC_pos, hα_eq, hc_eq⟩
    obtain ⟨hθ1, h13θ, hy_pos, hy1, hinv_pos⟩ := alpha_props_of_theta hθ_out
    obtain ⟨hy_eq, hα_frac, hexp1, hexp2⟩ := alpha_identities_of_theta hθ_out hα_eq
    have h1θ : 1 - e.θ q ≠ 0 := fun h ↦ hθ1 (by linarith)
    have h33θ : 3 - 3 * e.θ q ≠ 0 := fun h ↦ hθ1 (by linarith)
    have hα0 : α_exp ≠ 0 := by rw [hα_eq]; exact div_ne_zero two_ne_zero (sub_ne_zero.mpr hθ1)
    have hc_pow : c ^ (1 - e.θ q) = 3 / (4 * Real.pi * G * K ^ 2) *
        ((1 - 3 * e.θ q) / (3 - 3 * e.θ q)) *
        affineC (powerAHat e κ α) (powerBHat e κ α) (e.θ q) := by
      rw [hc_eq, affineCoeff_def, ← Real.mul_rpow (by positivity) hinv_pos.le,
        ← Real.mul_rpow (by positivity) hC_pos.le,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ, Real.rpow_one]
    refine ⟨hα0, ne_of_gt hα, fun δ hδ ↦ ?_⟩
    rw [hy_eq, hexp1, hexp2, powerAHat_scale_single_block hq κ α hδ hy_pos,
      powerBHat_scale_single_block hq κ α hδ hy_pos hy1, hα_frac, hα_eq, hc_pow]
    have hgrav : (4 * Real.pi * G / 3) * K ^ 2 * ((3 - 3 * e.θ q) / (1 - 3 * e.θ q)) *
        (3 / (4 * Real.pi * G * K ^ 2) * ((1 - 3 * e.θ q) / (3 - 3 * e.θ q)) *
          affineC (powerAHat e κ α) (powerBHat e κ α) (e.θ q)) =
        affineC (powerAHat e κ α) (powerBHat e κ α) (e.θ q) := by
      field_simp [Real.pi_ne_zero, hG.ne', hK.ne', h13θ, h33θ]
    rw [hgrav, affineC_def]; ring

/-- Explicit evaluation of `powerAHat` and `powerBHat` at `(1, y)` when a unique outer block `q`
has a unique active inner index `i0`. -/
theorem single_active_term_aHat_bHat {e : PowerLawExponents} {q : Fin e.m}
    {i0 : Fin (e.n q)} (hq : HasUniqueActiveBlock e q) (hi0 : activeInner e q = {i0})
    (κ : ℝ) (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {y : ℝ} (hy : y ≠ 1) :
    powerAHat e κ α 1 y =
      κ * y ^ (e.θ q) * (α q i0 * e.β q i0 * (1 + e.β q i0) * (1 / y) ^ (e.β q i0)) ∧
    powerBHat e κ α 1 y =
      3 * κ * y ^ (e.θ q) * (α q i0 * (e.θ q - e.β q i0) *
        (((1 / y) ^ (1 + e.β q i0) - 1 / y) / (1 - 1 / y) +
          e.β q i0 * (1 / y) ^ (1 + e.β q i0))) := by
  refine ⟨by rw [powerAHat_def, hasUniqueActiveBlock_iff.mp hq, Finset.sum_singleton, hi0,
    Finset.sum_singleton]; ring, ?_⟩
  rw [powerBHat_def, hasUniqueActiveBlock_iff.mp hq]
  simp only [hy.symm, ↓reduceIte, Finset.sum_singleton, hi0]; ring

private lemma john_aHat_bHat_five_thirds (κ : ℝ) {ν : ℝ} (hν : 1 + ν ≠ 0) :
    powerAHat johnExponents κ (johnAlpha ν 0) 1 (5 / 3) =
      25 / 3 * κ * ((1 - ν) / (1 + ν)) * (5 / 3 : ℝ) ^ (-2 / 3 : ℝ) ∧
    powerBHat johnExponents κ (johnAlpha ν 0) 1 (5 / 3) =
      -(4 * κ * ((1 - ν) / (1 + ν)) * (5 / 3 : ℝ) ^ (-2 / 3 : ℝ)) := by
  obtain ⟨ha, hb⟩ := single_active_term_aHat_bHat john_activeOuter john_activeInner_one κ
    (johnAlpha ν 0) (by norm_num : (5 / 3 : ℝ) ≠ 1)
  rw [ha, hb]
  refine ⟨?_, ?_⟩
  · change κ * (5 / 3 : ℝ) ^ (-2 / 3 : ℝ) *
        (3 * (1 - ν) / (2 * (1 + ν)) * (-2) * (1 + -2) * (1 / (5 / 3 : ℝ)) ^ (-2 : ℝ)) = _
    rw [show (1 : ℝ) / (5 / 3) = 3 / 5 by norm_num, rpow_three_fifths_neg_two]
    field_simp [hν]; ring
  · change 3 * κ * (5 / 3 : ℝ) ^ (-2 / 3 : ℝ) *
        (3 * (1 - ν) / (2 * (1 + ν)) * (-2 / 3 - -2) *
          (((1 / (5 / 3 : ℝ)) ^ (1 + -2 : ℝ) - 1 / (5 / 3)) / (1 - 1 / (5 / 3)) +
            (-2) * (1 / (5 / 3 : ℝ)) ^ (1 + -2 : ℝ))) = _
    rw [show (1 : ℝ) / (5 / 3) = 3 / 5 by norm_num, show (1 : ℝ) + -2 = -1 by norm_num,
      rpow_three_fifths_neg_one]
    field_simp [hν]; ring

/-- Repaired Proposition 1 constant `affineC` for the repaired quasi-linear John model. -/
theorem john_affineC_eq (κ : ℝ) {ν : ℝ} (hν : 1 + ν ≠ 0) :
    affineC (powerAHat johnExponents κ (johnAlpha ν 0))
        (powerBHat johnExponents κ (johnAlpha ν 0)) (-2 / 3) =
      22 / 3 * κ * ((1 - ν) / (1 + ν)) * (5 / 3 : ℝ) ^ (-2 / 3 : ℝ) := by
  obtain ⟨ha, hb⟩ := john_aHat_bHat_five_thirds κ hν
  rw [affineC_def, show (3 - 3 * (-2 / 3 : ℝ)) / (1 - 3 * (-2 / 3 : ℝ)) = 5 / 3 by norm_num,
    ha, hb]; ring

/-- Printed Proposition 1 constant `paperAffineC` on the repaired quasi-linear John model
(giving $38/3$ instead of $22/3$). -/
theorem john_paperAffineC_eq (κ : ℝ) {ν : ℝ} (hν : 1 + ν ≠ 0) :
    paperAffineC (powerAHat johnExponents κ (johnAlpha ν 0))
        (powerBHat johnExponents κ (johnAlpha ν 0)) (-2 / 3) =
      38 / 3 * κ * ((1 - ν) / (1 + ν)) * (5 / 3 : ℝ) ^ (-2 / 3 : ℝ) := by
  obtain ⟨ha, hb⟩ := john_aHat_bHat_five_thirds κ hν
  rw [paperAffineC_def, show (3 - 3 * (-2 / 3 : ℝ)) / (1 - 3 * (-2 / 3 : ℝ)) = 5 / 3 by norm_num,
    ha, hb]; ring

/-- Erratum disproof for `(2.17)` (``) on the repaired quasi-linear John model at
$\nu = 1/4, \kappa = 1, G = 1, K = 1$: both `paperAffineC` and `paperAffineCoeff` disagree with
the true self-similar amplitude `affineCoeff`, and `paperAffineCoeff` fails the static ball ODE
`(1.3a)` (both with `paperAffineC` and with `affineC`). -/
theorem john_paper_eq217_erratum :
    let aH := powerAHat johnExponents 1 (johnAlpha (1 / 4) 0)
    let bH := powerBHat johnExponents 1 (johnAlpha (1 / 4) 0)
    let cTrue := affineCoeff 1 1 (-2 / 3) (affineC aH bH (-2 / 3))
    let cPaper := paperAffineCoeff 1 (-2 / 3) (paperAffineC aH bH (-2 / 3))
    let cPaperOnly := paperAffineCoeff 1 (-2 / 3) (affineC aH bH (-2 / 3))
    affineC aH bH (-2 / 3) ≠ paperAffineC aH bH (-2 / 3) ∧
    cTrue ≠ cPaper ∧ cTrue ≠ cPaperOnly ∧
    SatisfiesStaticBallODE (generalAHat (powerPrad johnExponents 1 (johnAlpha (1 / 4) 0)))
      (generalBHat (powerPrad johnExponents 1 (johnAlpha (1 / 4) 0))
        (powerPtan johnExponents 1 (johnAlpha (1 / 4) 0)))
      1 1 (selfSimilarDelta cTrue (-6 / 5)) (selfSimilarEta cTrue (-6 / 5)) ∧
    ¬ IsAffineConstitutive aH bH 1 1 cPaper (-6 / 5) ∧
    ¬ IsAffineConstitutive aH bH 1 1 cPaperOnly (-6 / 5) := by
  intro aH bH cTrue cPaper cPaperOnly
  have hC : affineC aH bH (-2 / 3) = 22 / 5 * (5 / 3 : ℝ) ^ (-2 / 3 : ℝ) := by
    rw [john_affineC_eq 1 (by norm_num)]; ring
  have hCp : paperAffineC aH bH (-2 / 3) = 38 / 5 * (5 / 3 : ℝ) ^ (-2 / 3 : ℝ) := by
    rw [john_paperAffineC_eq 1 (by norm_num)]; ring
  have hpow53 : 0 < (5 / 3 : ℝ) ^ (-2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hC_pos : 0 < affineC aH bH (-2 / 3) := by rw [hC]; positivity
  have hCp_pos : 0 < paperAffineC aH bH (-2 / 3) := by rw [hCp]; positivity
  have h35 : (1 : ℝ) / (1 - -2 / 3) = 3 / 5 := by norm_num
  have hfrac : (1 - 3 * (-2 / 3 : ℝ)) / (3 - 3 * (-2 / 3 : ℝ)) = 3 / 5 := by norm_num
  have hcT_pos : 0 < cTrue := by
    simp only [cTrue, affineCoeff_def]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (by norm_num) _)) (Real.rpow_pos_of_pos hC_pos _)
  have hcP_pos : 0 < cPaper := by
    simp only [cPaper, paperAffineCoeff_def]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by norm_num))
      (Real.rpow_pos_of_pos hCp_pos _)
  have hcPO_pos : 0 < cPaperOnly := by
    simp only [cPaperOnly, paperAffineCoeff_def]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by norm_num))
      (Real.rpow_pos_of_pos hC_pos _)
  have hne_P : cTrue ≠ cPaper := by
    intro heq
    have hpow := congrArg (fun x : ℝ ↦ x ^ (5 / 3 : ℝ)) heq
    have hL : cTrue ^ (5 / 3 : ℝ) = 3 / (4 * Real.pi) * (3 / 5) * affineC aH bH (-2 / 3) := by
      simp only [cTrue, affineCoeff_def, h35, hfrac, one_pow, mul_one]
      rw [← Real.mul_rpow (by positivity) (by norm_num),
        ← Real.mul_rpow (by positivity) hC_pos.le, ← Real.rpow_mul (by positivity)]; norm_num
    have hR : cPaper ^ (5 / 3 : ℝ) =
        3 / (4 * Real.pi) * (3 / 5 : ℝ) ^ (5 / 3 : ℝ) * paperAffineC aH bH (-2 / 3) := by
      simp only [cPaper, paperAffineCoeff_def, h35, hfrac, one_pow, mul_one]
      rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hCp_pos _).le,
        Real.mul_rpow (Real.rpow_pos_of_pos (by positivity) _).le (by norm_num),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hCp_pos.le]; norm_num
    rw [hL, hR, hC, hCp] at hpow
    have hcancel : (3 / 5 : ℝ) * (22 / 5) = (3 / 5 : ℝ) ^ (5 / 3 : ℝ) * (38 / 5) :=
      mul_right_cancel₀ (show 3 / (4 * Real.pi) * (5 / 3 : ℝ) ^ (-2 / 3 : ℝ) ≠ 0 by positivity)
        (by linarith)
    have h35_eq : (3 / 5 : ℝ) ^ (5 / 3 : ℝ) = 33 / 95 := by linarith
    have hcube := congrArg (fun x : ℝ ↦ x ^ (3 : ℕ)) h35_eq
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (5 / 3 : ℝ) * (3 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast] at hcube
    norm_num at hcube
  have hne_PO : cTrue ≠ cPaperOnly := by
    intro heq
    simp only [cTrue, cPaperOnly, affineCoeff_def, paperAffineCoeff_def, h35, hfrac,
      one_pow, mul_one] at heq
    have h1 : (3 / 5 : ℝ) ^ (3 / 5 : ℝ) = 3 / 5 :=
      mul_left_cancel₀ (Real.rpow_pos_of_pos (by positivity) (3 / 5)).ne'
        (mul_right_cancel₀ (Real.rpow_pos_of_pos hC_pos (3 / 5)).ne' heq)
    have hlt := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 3 / 5)
      (by norm_num : (3 / 5 : ℝ) < 1) (by norm_num : (3 / 5 : ℝ) < 1)
    rw [Real.rpow_one] at hlt; linarith
  have haffT : IsAffineConstitutive aH bH 1 1 cTrue (-6 / 5) := by
    rw [propsim_iff john_activeOuter 1 (johnAlpha (1 / 4) 0) one_pos one_pos hcT_pos (by norm_num)]
    change (-2 / 3 : ℝ) ∉ Set.Icc (1 / 3 : ℝ) 1 ∧ 0 < affineC aH bH (-2 / 3) ∧
      (-6 / 5 : ℝ) = 2 / (-2 / 3 - 1) ∧ cTrue = affineCoeff 1 1 (-2 / 3) (affineC aH bH (-2 / 3))
    exact ⟨fun ⟨h, _⟩ ↦ by linarith, hC_pos, by norm_num, rfl⟩
  refine ⟨by rw [hC, hCp]; intro h; linarith, hne_P, hne_PO,
    (selfSimilar_satisfiesStaticBallODE_power_iff johnExponents 1
      (john_powerLawLinearSystem 0 (by norm_num)).iso_block hcT_pos (by norm_num)
      (by norm_num)).mpr haffT, ?_, ?_⟩
  · rw [propsim_iff john_activeOuter 1 (johnAlpha (1 / 4) 0) one_pos one_pos hcP_pos (by norm_num)]
    rintro ⟨_, _, _, hc⟩; exact hne_P hc.symm
  · rw [propsim_iff john_activeOuter 1 (johnAlpha (1 / 4) 0) one_pos one_pos hcPO_pos (by norm_num)]
    rintro ⟨_, _, _, hc⟩; exact hne_PO hc.symm


end Papers.arxiv_2104_11131
