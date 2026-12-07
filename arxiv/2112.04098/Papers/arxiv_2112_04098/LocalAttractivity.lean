module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Santiago Schnell,
   Sebastian Walcher, "On the anti-quasi-steady-state conditions of enzyme kinetics",
   arXiv:2112.04098 (v3), https://arxiv.org/abs/2112.04098, DOI:
   https://doi.org/10.1016/j.mbs.2022.108870. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04098.MichaelisMentenModel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Local Attractivity Condition and Eigenvalue Ratio Bounds for QSSA

Formalizes the local attractivity analysis at the stationary point `(0, 0)` for planar attracting
nodes and the irreversible Michaelis--Menten reaction mechanism:

1. Intrinsic contraction ratio `exp(1 - λ₂ / λ₁)` on the slow local timescale `|λ₁|⁻¹`.
2. Symmetric characteristic-polynomial reformulation of the eigenvalue ratio `λ₁ / λ₂`
   (`lemma_elemlem_ge`, `lemma_elemlem_le`, `lemma_elemlem_eq`).
3. Exact eigenvalues `λ₂ ≤ λ₁ < 0` and local asymptotic stability of `(0, 0)` for `mmDrift`.
4. Explicit parameter-space characterization of `λ₁ / λ₂ ≥ δ` and `λ₁ / λ₂ ≤ δ`
   (`proposition_one_ge`, `proposition_one_le`, `proposition_one_eq`), simplex normalization
   `ψ(â, ĉ) = â ĉ / (1 - 2 â ĉ)`, Reich--Selkov comparison, and persistence of `λ₁ / λ₂ = 1`
   even when Tzafriri's parameter satisfies `ε_T ≤ 1 / 4`.

## Main declarations

- `Papers.arxiv_2112_04098.linearNodeContractionRatio`: intrinsic contraction ratio
  `exp(1 - λ₂ / λ₁)`.
- `Papers.arxiv_2112_04098.lemma_elemlem_ge`, `Papers.arxiv_2112_04098.lemma_elemlem_le`,
  `Papers.arxiv_2112_04098.lemma_elemlem_eq`: equivalence between `λ₁ / λ₂` bounds and
  `(σ₁² - 2 σ₂) / σ₂`.
- `Papers.arxiv_2112_04098.mmSlowEigenvalue`, `Papers.arxiv_2112_04098.mmFastEigenvalue`:
  ordered eigenvalues `λ₂ ≤ λ₁ < 0` of `mmJacobianZero`.
- `Papers.arxiv_2112_04098.isLocallyAsymptoticallyStable_mmDrift_zero`: local asymptotic
  stability of `(0, 0)` for `mmDrift`.
- `Papers.arxiv_2112_04098.proposition_one_ge`, `Papers.arxiv_2112_04098.proposition_one_le`,
  `Papers.arxiv_2112_04098.proposition_one_eq`: parameter inequalities for `λ₁ / λ₂`.
- `Papers.arxiv_2112_04098.simplexPsi`, `Papers.arxiv_2112_04098.simplexPsi_ge_iff`:
  normalized simplex representation of the anti-QSS region.

## Source correspondence

* `main.tex`: Section 3,
  Lemma, Proposition, Remark, and
  `\label{psieq}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04098

noncomputable section

open Real Set

/-- Solution `x(t) = u * exp(λ * t)` of the uncoupled linear mode `dx/dt = λ x`. -/
def linearNodeSolution (lam u t : ℝ) : ℝ :=
  u * Real.exp (lam * t)

theorem linearNodeSolution_def (lam u t : ℝ) :
    linearNodeSolution lam u t = u * Real.exp (lam * t) :=
  rfl

/-- Derivative `d/dt (u * exp(λ * t)) = λ * (u * exp(λ * t))`. -/
theorem hasDerivAt_linearNodeSolution (lam u t : ℝ) :
    HasDerivAt (linearNodeSolution lam u) (lam * linearNodeSolution lam u t) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ lam * τ) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  exact (((Real.hasDerivAt_exp (lam * t)).comp t h1).const_mul u).congr_deriv
    (by simp [linearNodeSolution_def]; ring)

/-- Ratio of fast to slow uncoupled coordinates `x₂(t) / x₁(t) = (u₂ / u₁) * exp((λ₂ - λ₁) * t)`. -/
theorem linearNodeSolution_ratio {lam₁ lam₂ u₁ u₂ t : ℝ} (hu₁ : u₁ ≠ 0) :
    linearNodeSolution lam₂ u₂ t / linearNodeSolution lam₁ u₁ t =
      (u₂ / u₁) * Real.exp ((lam₂ - lam₁) * t) := by
  rw [linearNodeSolution_def, linearNodeSolution_def, sub_mul, Real.exp_sub]
  have hexp : Real.exp (lam₁ * t) ≠ 0 := Real.exp_ne_zero _
  field_simp [hu₁, hexp]

/-- Intrinsic contraction ratio `exp(1 - λ₂ / λ₁)` on the slow local timescale `|λ₁|⁻¹`. -/
def linearNodeContractionRatio (lam₁ lam₂ : ℝ) : ℝ :=
  Real.exp (1 - lam₂ / lam₁)

theorem linearNodeContractionRatio_def (lam₁ lam₂ : ℝ) :
    linearNodeContractionRatio lam₁ lam₂ = Real.exp (1 - lam₂ / lam₁) :=
  rfl

/-- Evaluating `x₂(t) / x₁(t)` at the slow timescale `t = -λ₁⁻¹` yields
`(u₂ / u₁) * exp(1 - λ₂ / λ₁)`. -/
theorem linearNodeSolution_ratio_at_slowTimescale {lam₁ lam₂ u₁ u₂ : ℝ}
    (hlam₁ : lam₁ ≠ 0) (hu₁ : u₁ ≠ 0) :
    linearNodeSolution lam₂ u₂ (-lam₁⁻¹) / linearNodeSolution lam₁ u₁ (-lam₁⁻¹) =
      (u₂ / u₁) * linearNodeContractionRatio lam₁ lam₂ := by
  rw [linearNodeSolution_ratio hu₁, linearNodeContractionRatio_def]
  congr 2
  field_simp [hlam₁]
  ring

/-- For an attracting node with `λ₂ < λ₁ < 0`, the intrinsic contraction ratio is strictly less
than `1`. -/
theorem linearNodeContractionRatio_lt_one {lam₁ lam₂ : ℝ} (hlt : lam₂ < lam₁) (hlam₁ : lam₁ < 0) :
    linearNodeContractionRatio lam₁ lam₂ < 1 := by
  rw [linearNodeContractionRatio_def, Real.exp_lt_one_iff, sub_lt_zero, one_lt_div_of_neg hlam₁]
  exact hlt

/-- At the borderline `λ₁ = λ₂ ≠ 0`, the intrinsic contraction ratio equals `1`. -/
theorem linearNodeContractionRatio_eq_one {lam : ℝ} (hlam : lam ≠ 0) :
    linearNodeContractionRatio lam lam = 1 := by
  rw [linearNodeContractionRatio_def, div_self hlam, sub_self, Real.exp_zero]

/-- Algebraic identity `λ₂ / λ₁ + λ₁ / λ₂ = (λ₁² + λ₂²) / (λ₁ λ₂) = (σ₁² - 2 σ₂) / σ₂`
for `σ₁ = -(λ₁ + λ₂)` and `σ₂ = λ₁ λ₂`. -/
theorem eigenvalueRatioSymmIdentity {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) :
    let sig₁ := -(lam₁ + lam₂)
    let sig₂ := lam₁ * lam₂
    lam₂ / lam₁ + lam₁ / lam₂ = (lam₁ ^ 2 + lam₂ ^ 2) / (lam₁ * lam₂) ∧
      (lam₁ ^ 2 + lam₂ ^ 2) / (lam₁ * lam₂) = (sig₁ ^ 2 - 2 * sig₂) / sig₂ := by
  intro sig₁ sig₂
  have hsig₂ : sig₂ ≠ 0 := mul_ne_zero hlam₁ hlam₂
  constructor
  · field_simp [hlam₁, hlam₂]; ring
  · dsimp [sig₁, sig₂]
    field_simp [hlam₁, hlam₂]
    ring

/-- The function `x ↦ x + x⁻¹` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_add_inv : StrictAntiOn (fun x : ℝ ↦ x + x⁻¹) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  have hxy_pos : 0 < x * y := mul_pos hx.1 hy.1
  have hxy_lt_one : x * y < 1 := by nlinarith [hx.1, hy.2]
  have hdiff : (y + y⁻¹) - (x + x⁻¹) = (y - x) * (x * y - 1) / (x * y) := by
    field_simp [hx.1.ne', hy.1.ne']; ring
  have hneg : (y + y⁻¹) - (x + x⁻¹) < 0 := by
    rw [hdiff]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hxy_pos
  linarith

/-- AM-GM bound `2 ≤ x + x⁻¹` for `0 < x`, with equality iff `x = 1`. -/
theorem two_le_add_inv {x : ℝ} (hx : 0 < x) :
    2 ≤ x + x⁻¹ ∧ (x + x⁻¹ = 2 ↔ x = 1) := by
  have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
  have hiden : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by
    field_simp [hx.ne']; ring
  constructor
  · linarith [div_nonneg hsq hx.le]
  · constructor
    · intro heq
      have h0 : (x - 1) ^ 2 / x = 0 := by linarith
      have hsq0 : (x - 1) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hx.ne'
      linarith [sq_eq_zero_iff.mp hsq0]
    · rintro rfl; norm_num

/-- **Lower eigenvalue ratio characterization**: for `0 < δ ≤ 1` and `λ₂ ≤ λ₁ < 0`,
`λ₁ / λ₂ ≥ δ ↔ (σ₁² - 2 σ₂) / σ₂ ≤ δ + 1 / δ ↔ σ₂ / (σ₁² - 2 σ₂) ≥ δ / (1 + δ²)`. -/
theorem lemma_elemlem_ge {lam₁ lam₂ delta : ℝ}
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ 1)
    (hlam_le : lam₂ ≤ lam₁) (hlam₁_neg : lam₁ < 0) :
    let sig₁ := -(lam₁ + lam₂)
    let sig₂ := lam₁ * lam₂
    (delta ≤ lam₁ / lam₂ ↔ (sig₁ ^ 2 - 2 * sig₂) / sig₂ ≤ delta + 1 / delta) ∧
      ((sig₁ ^ 2 - 2 * sig₂) / sig₂ ≤ delta + 1 / delta ↔
        delta / (1 + delta ^ 2) ≤ sig₂ / (sig₁ ^ 2 - 2 * sig₂)) := by
  intro sig₁ sig₂
  have hlam₂_neg : lam₂ < 0 := lt_of_le_of_lt hlam_le hlam₁_neg
  have hx_pos : 0 < lam₁ / lam₂ := div_pos_of_neg_of_neg hlam₁_neg hlam₂_neg
  have hx_le_one : lam₁ / lam₂ ≤ 1 := (div_le_one_of_neg hlam₂_neg).mpr hlam_le
  have hid := eigenvalueRatioSymmIdentity hlam₁_neg.ne hlam₂_neg.ne
  have hsymm : (sig₁ ^ 2 - 2 * sig₂) / sig₂ = lam₁ / lam₂ + (lam₁ / lam₂)⁻¹ := by
    have h1 := hid.1.trans hid.2
    have hinv : (lam₁ / lam₂)⁻¹ = lam₂ / lam₁ := inv_div lam₁ lam₂
    linarith
  have hpos_val : 0 < (sig₁ ^ 2 - 2 * sig₂) / sig₂ := by
    rw [hsymm]; linarith [(two_le_add_inv hx_pos).1]
  have hdelta_val : delta + 1 / delta = (1 + delta ^ 2) / delta := by
    field_simp [hdelta_pos.ne']; ring
  constructor
  · rw [hsymm, one_div]
    exact (strictAntiOn_add_inv.le_iff_ge ⟨hx_pos, hx_le_one⟩ ⟨hdelta_pos, hdelta_le⟩).symm
  · rw [hdelta_val]
    have hinv_eq : sig₂ / (sig₁ ^ 2 - 2 * sig₂) = ((sig₁ ^ 2 - 2 * sig₂) / sig₂)⁻¹ :=
      (inv_div _ _).symm
    have hinv_delta : delta / (1 + delta ^ 2) = ((1 + delta ^ 2) / delta)⁻¹ :=
      (inv_div _ _).symm
    rw [hinv_eq, hinv_delta]
    exact (inv_le_inv₀ (by positivity : 0 < (1 + delta ^ 2) / delta) hpos_val).symm

/-- **Upper eigenvalue ratio characterization**: for `0 < δ ≤ 1` and `λ₂ ≤ λ₁ < 0`,
`λ₁ / λ₂ ≤ δ ↔ (σ₁² - 2 σ₂) / σ₂ ≥ δ + 1 / δ ↔ σ₂ / (σ₁² - 2 σ₂) ≤ δ / (1 + δ²)`. -/
theorem lemma_elemlem_le {lam₁ lam₂ delta : ℝ}
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ 1)
    (hlam_le : lam₂ ≤ lam₁) (hlam₁_neg : lam₁ < 0) :
    let sig₁ := -(lam₁ + lam₂)
    let sig₂ := lam₁ * lam₂
    (lam₁ / lam₂ ≤ delta ↔ delta + 1 / delta ≤ (sig₁ ^ 2 - 2 * sig₂) / sig₂) ∧
      (delta + 1 / delta ≤ (sig₁ ^ 2 - 2 * sig₂) / sig₂ ↔
        sig₂ / (sig₁ ^ 2 - 2 * sig₂) ≤ delta / (1 + delta ^ 2)) := by
  intro sig₁ sig₂
  have hlam₂_neg : lam₂ < 0 := lt_of_le_of_lt hlam_le hlam₁_neg
  have hx_pos : 0 < lam₁ / lam₂ := div_pos_of_neg_of_neg hlam₁_neg hlam₂_neg
  have hx_le_one : lam₁ / lam₂ ≤ 1 := (div_le_one_of_neg hlam₂_neg).mpr hlam_le
  have hid := eigenvalueRatioSymmIdentity hlam₁_neg.ne hlam₂_neg.ne
  have hsymm : (sig₁ ^ 2 - 2 * sig₂) / sig₂ = lam₁ / lam₂ + (lam₁ / lam₂)⁻¹ := by
    have h1 := hid.1.trans hid.2
    have hinv : (lam₁ / lam₂)⁻¹ = lam₂ / lam₁ := inv_div lam₁ lam₂
    linarith
  have hpos_val : 0 < (sig₁ ^ 2 - 2 * sig₂) / sig₂ := by
    rw [hsymm]; linarith [(two_le_add_inv hx_pos).1]
  have hdelta_val : delta + 1 / delta = (1 + delta ^ 2) / delta := by
    field_simp [hdelta_pos.ne']; ring
  constructor
  · rw [hsymm, one_div]
    exact (strictAntiOn_add_inv.le_iff_ge ⟨hdelta_pos, hdelta_le⟩ ⟨hx_pos, hx_le_one⟩).symm
  · rw [hdelta_val]
    have hinv_eq : sig₂ / (sig₁ ^ 2 - 2 * sig₂) = ((sig₁ ^ 2 - 2 * sig₂) / sig₂)⁻¹ :=
      (inv_div _ _).symm
    have hinv_delta : delta / (1 + delta ^ 2) = ((1 + delta ^ 2) / delta)⁻¹ :=
      (inv_div _ _).symm
    rw [hinv_eq, hinv_delta]
    exact (inv_le_inv₀ hpos_val (by positivity : 0 < (1 + delta ^ 2) / delta)).symm

/-- **Equal-eigenvalue characterization**: for `λ₂ ≤ λ₁ < 0`,
`λ₁ = λ₂ ↔ (σ₁² - 2 σ₂) / σ₂ = 2`. -/
theorem lemma_elemlem_eq {lam₁ lam₂ : ℝ} (hlam_le : lam₂ ≤ lam₁) (hlam₁_neg : lam₁ < 0) :
    let sig₁ := -(lam₁ + lam₂)
    let sig₂ := lam₁ * lam₂
    lam₁ = lam₂ ↔ (sig₁ ^ 2 - 2 * sig₂) / sig₂ = 2 := by
  intro sig₁ sig₂
  have hlam₂_neg : lam₂ < 0 := lt_of_le_of_lt hlam_le hlam₁_neg
  have hx_pos : 0 < lam₁ / lam₂ := div_pos_of_neg_of_neg hlam₁_neg hlam₂_neg
  have hid := eigenvalueRatioSymmIdentity hlam₁_neg.ne hlam₂_neg.ne
  have hsymm : (sig₁ ^ 2 - 2 * sig₂) / sig₂ = lam₁ / lam₂ + (lam₁ / lam₂)⁻¹ := by
    have h1 := hid.1.trans hid.2
    have hinv : (lam₁ / lam₂)⁻¹ = lam₂ / lam₁ := inv_div lam₁ lam₂
    linarith
  rw [hsymm, (two_le_add_inv hx_pos).2, div_eq_one_iff_eq hlam₂_neg.ne]

/-- Discriminant `(k_{-1} + k₂ + k₁ e₀)² - 4 k₁ k₂ e₀` of `mmJacobianZero`. -/
def mmCharDiscriminant (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  (km₁ + k₂ + k₁ * e₀) ^ 2 - 4 * k₁ * k₂ * e₀

theorem mmCharDiscriminant_def (k₁ km₁ k₂ e₀ : ℝ) :
    mmCharDiscriminant k₁ km₁ k₂ e₀ = (km₁ + k₂ + k₁ * e₀) ^ 2 - 4 * k₁ * k₂ * e₀ :=
  rfl

/-- Sum-of-squares decomposition of `mmCharDiscriminant`. -/
theorem mmCharDiscriminant_eq_sum_sq (k₁ km₁ k₂ e₀ : ℝ) :
    mmCharDiscriminant k₁ km₁ k₂ e₀ =
      (k₁ * e₀ - k₂) ^ 2 + km₁ ^ 2 + 2 * km₁ * (k₁ * e₀ + k₂) := by
  rw [mmCharDiscriminant_def]; ring

/-- Nonnegativity of `mmCharDiscriminant` for `k₁, k₂, e₀, k_{-1} ≥ 0`. -/
theorem mmCharDiscriminant_nonneg {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀) :
    0 ≤ mmCharDiscriminant k₁ km₁ k₂ e₀ := by
  rw [mmCharDiscriminant_eq_sum_sq]
  positivity

/-- `mmCharDiscriminant = 0` iff `k₁ e₀ = k₂` and `k_{-1} = 0` (when `k₁, k₂, e₀ > 0` and
`k_{-1} ≥ 0`). -/
theorem mmCharDiscriminant_eq_zero_iff {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    mmCharDiscriminant k₁ km₁ k₂ e₀ = 0 ↔ k₁ * e₀ = k₂ ∧ km₁ = 0 := by
  rw [mmCharDiscriminant_eq_sum_sq]
  constructor
  · intro h0
    have h1 : 0 ≤ (k₁ * e₀ - k₂) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ km₁ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ 2 * km₁ * (k₁ * e₀ + k₂) := by positivity
    have hsq1 : (k₁ * e₀ - k₂) ^ 2 = 0 := by linarith
    have hsq2 : km₁ ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1), sq_eq_zero_iff.mp hsq2⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; ring

/-- Slow eigenvalue `λ₁ = (-(k_{-1} + k₂ + k₁ e₀) + √Δ) / 2` of `mmJacobianZero`. -/
def mmSlowEigenvalue (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  (-(km₁ + k₂ + k₁ * e₀) + Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀)) / 2

theorem mmSlowEigenvalue_def (k₁ km₁ k₂ e₀ : ℝ) :
    mmSlowEigenvalue k₁ km₁ k₂ e₀ =
      (-(km₁ + k₂ + k₁ * e₀) + Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀)) / 2 :=
  rfl

/-- Fast eigenvalue `λ₂ = (-(k_{-1} + k₂ + k₁ e₀) - √Δ) / 2` of `mmJacobianZero`. -/
def mmFastEigenvalue (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  (-(km₁ + k₂ + k₁ * e₀) - Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀)) / 2

theorem mmFastEigenvalue_def (k₁ km₁ k₂ e₀ : ℝ) :
    mmFastEigenvalue k₁ km₁ k₂ e₀ =
      (-(km₁ + k₂ + k₁ * e₀) - Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀)) / 2 :=
  rfl

/-- The complex characteristic polynomial of `mmJacobianZero` has roots `λ₁` and `λ₂`. -/
theorem mmEigenvalues_charpoly {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (μ : ℂ) :
    ((mmJacobianZero k₁ km₁ k₂ e₀).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = (mmSlowEigenvalue k₁ km₁ k₂ e₀ : ℂ) ∨ μ = (mmFastEigenvalue k₁ km₁ k₂ e₀ : ℂ) := by
  set M := mmJacobianZero k₁ km₁ k₂ e₀
  have htr : M.trace < 0 := by simp only [M, mmJacobianZero_trace]; linarith [mul_pos hk₁ he₀]
  have hdet : 0 < M.det := by dsimp [M]; rw [mmJacobianZero_det]; positivity
  have hdisc_eq : M.trace ^ 2 - 4 * M.det = mmCharDiscriminant k₁ km₁ k₂ e₀ := by
    simp [M, mmCharDiscriminant_def]; ring
  have hdisc_nonneg : 0 ≤ mmCharDiscriminant k₁ km₁ k₂ e₀ :=
    mmCharDiscriminant_nonneg hk₁.le hkm₁ hk₂.le he₀.le
  rcases eq_or_lt_of_le hdisc_nonneg with h0 | hpos
  · have htr2 : M.trace ^ 2 = 4 * M.det := by linarith
    have hdeg := ODE.charpoly_finTwo_degenerateStableNode htr htr2
    rw [hdeg.2, mmSlowEigenvalue_def, mmFastEigenvalue_def, ← h0, Real.sqrt_zero]
    have hhalf : (-(km₁ + k₂ + k₁ * e₀) + 0) / 2 = M.trace / 2 := by
      simp only [M, mmJacobianZero_trace]; ring
    have hhalf' : (-(km₁ + k₂ + k₁ * e₀) - 0) / 2 = M.trace / 2 := by
      simp only [M, mmJacobianZero_trace]; ring
    rw [hhalf, hhalf', or_self]
  · have htr2 : 4 * M.det < M.trace ^ 2 := by linarith
    have hnode := ODE.charpoly_finTwo_stableNode htr hdet htr2
    rw [hnode.2.2.2, mmSlowEigenvalue_def, mmFastEigenvalue_def, ← hdisc_eq]
    have h1 : (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 =
        (-(km₁ + k₂ + k₁ * e₀) + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 := by
      simp only [M, mmJacobianZero_trace]
    have h2 : (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 =
        (-(km₁ + k₂ + k₁ * e₀) - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 := by
      simp only [M, mmJacobianZero_trace]
    rw [h1, h2]

/-- Local asymptotic stability of the stationary point `(0, 0)` for `mmDrift`. -/
theorem isLocallyAsymptoticallyStable_mmDrift_zero {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    ODE.IsLocallyAsymptoticallyStable (mmDrift k₁ km₁ k₂ e₀) (0, 0) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (mmDrift_zero k₁ km₁ k₂ e₀) (hasFDerivAt_mmDrift_zero k₁ km₁ k₂ e₀)
    (by simp only [mmJacobianZero_trace]; linarith [mul_pos hk₁ he₀])
    (by simp only [mmJacobianZero_det]; positivity)

/-- Ordering `λ₂ ≤ λ₁ < 0` for the eigenvalues of `mmJacobianZero`. -/
theorem mmSlowEigenvalue_le_fastEigenvalue_neg {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    mmFastEigenvalue k₁ km₁ k₂ e₀ ≤ mmSlowEigenvalue k₁ km₁ k₂ e₀ ∧
      mmSlowEigenvalue k₁ km₁ k₂ e₀ < 0 := by
  have hD : 0 ≤ mmCharDiscriminant k₁ km₁ k₂ e₀ :=
    mmCharDiscriminant_nonneg hk₁.le hkm₁ hk₂.le he₀.le
  have hsqrt_nonneg : 0 ≤ Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) := Real.sqrt_nonneg _
  have hS : 0 < km₁ + k₂ + k₁ * e₀ := by linarith [mul_pos hk₁ he₀]
  have hlt : Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) < km₁ + k₂ + k₁ * e₀ := by
    rw [← Real.sqrt_sq hS.le]
    apply Real.sqrt_lt_sqrt hD
    rw [mmCharDiscriminant_def]
    have hprod : 0 < 4 * k₁ * k₂ * e₀ := by positivity
    linarith
  rw [mmFastEigenvalue_def, mmSlowEigenvalue_def]
  exact ⟨by linarith, by linarith⟩

/-- Vieta relations `-(λ₁ + λ₂) = k_{-1} + k₂ + k₁ e₀` and `λ₁ λ₂ = k₁ k₂ e₀`. -/
theorem mmEigenvalues_sum_prod {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    -(mmSlowEigenvalue k₁ km₁ k₂ e₀ + mmFastEigenvalue k₁ km₁ k₂ e₀) = km₁ + k₂ + k₁ * e₀ ∧
      mmSlowEigenvalue k₁ km₁ k₂ e₀ * mmFastEigenvalue k₁ km₁ k₂ e₀ = k₁ * k₂ * e₀ := by
  have hD : 0 ≤ mmCharDiscriminant k₁ km₁ k₂ e₀ :=
    mmCharDiscriminant_nonneg hk₁.le hkm₁ hk₂.le he₀.le
  rw [mmSlowEigenvalue_def, mmFastEigenvalue_def]
  constructor
  · ring
  · have hsq : Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) ^ 2 = mmCharDiscriminant k₁ km₁ k₂ e₀ :=
      Real.sq_sqrt hD
    rw [mmCharDiscriminant_def] at hsq ⊢
    nlinarith [hsq]

/-- **Lower eigenvalue ratio threshold for Michaelis--Menten**: for `0 < δ ≤ 1`,
`λ₁ / λ₂ ≥ δ ↔ k₁ k₂ e₀ ≥ (δ / (1 + δ²)) ((k_{-1} + k₂ + k₁ e₀)² - 2 k₁ k₂ e₀)`. -/
theorem proposition_one_ge {k₁ km₁ k₂ e₀ delta : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ 1) :
    delta ≤ mmSlowEigenvalue k₁ km₁ k₂ e₀ / mmFastEigenvalue k₁ km₁ k₂ e₀ ↔
      delta / (1 + delta ^ 2) * ((km₁ + k₂ + k₁ * e₀) ^ 2 - 2 * k₁ * k₂ * e₀) ≤
        k₁ * k₂ * e₀ := by
  have hord := mmSlowEigenvalue_le_fastEigenvalue_neg hk₁ hkm₁ hk₂ he₀
  have hvieta := mmEigenvalues_sum_prod hk₁ hkm₁ hk₂ he₀
  have hlem := lemma_elemlem_ge hdelta_pos hdelta_le hord.1 hord.2
  have hiff := hlem.1.trans hlem.2
  rw [hvieta.1, hvieta.2] at hiff
  have hdenom_pos : 0 < (km₁ + k₂ + k₁ * e₀) ^ 2 - 2 * (k₁ * k₂ * e₀) := by
    have hD := mmCharDiscriminant_nonneg hk₁.le hkm₁ hk₂.le he₀.le
    rw [mmCharDiscriminant_def] at hD
    have hprod : 0 < k₁ * k₂ * e₀ := by positivity
    linarith
  rw [hiff, le_div_iff₀ hdenom_pos]
  ring_nf

/-- **Upper eigenvalue ratio threshold for Michaelis--Menten**: for `0 < δ ≤ 1`,
`λ₁ / λ₂ ≤ δ ↔ k₁ k₂ e₀ ≤ (δ / (1 + δ²)) ((k_{-1} + k₂ + k₁ e₀)² - 2 k₁ k₂ e₀)`. -/
theorem proposition_one_le {k₁ km₁ k₂ e₀ delta : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ 1) :
    mmSlowEigenvalue k₁ km₁ k₂ e₀ / mmFastEigenvalue k₁ km₁ k₂ e₀ ≤ delta ↔
      k₁ * k₂ * e₀ ≤
        delta / (1 + delta ^ 2) * ((km₁ + k₂ + k₁ * e₀) ^ 2 - 2 * k₁ * k₂ * e₀) := by
  have hord := mmSlowEigenvalue_le_fastEigenvalue_neg hk₁ hkm₁ hk₂ he₀
  have hvieta := mmEigenvalues_sum_prod hk₁ hkm₁ hk₂ he₀
  have hlem := lemma_elemlem_le hdelta_pos hdelta_le hord.1 hord.2
  have hiff := hlem.1.trans hlem.2
  rw [hvieta.1, hvieta.2] at hiff
  have hdenom_pos : 0 < (km₁ + k₂ + k₁ * e₀) ^ 2 - 2 * (k₁ * k₂ * e₀) := by
    have hD := mmCharDiscriminant_nonneg hk₁.le hkm₁ hk₂.le he₀.le
    rw [mmCharDiscriminant_def] at hD
    have hprod : 0 < k₁ * k₂ * e₀ := by positivity
    linarith
  rw [hiff, div_le_iff₀ hdenom_pos]
  ring_nf

/-- **Equal-eigenvalue condition for Michaelis--Menten**:
`(σ₁² - 2 σ₂) / σ₂ = 2 ↔ λ₁ = λ₂ ↔ k₁ e₀ = k₂ ∧ k_{-1} = 0`. -/
theorem proposition_one_eq {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    ((km₁ + k₂ + k₁ * e₀) ^ 2 - 2 * (k₁ * k₂ * e₀)) / (k₁ * k₂ * e₀) = 2 ↔
      k₁ * e₀ = k₂ ∧ km₁ = 0 := by
  have hord := mmSlowEigenvalue_le_fastEigenvalue_neg hk₁ hkm₁ hk₂ he₀
  have hvieta := mmEigenvalues_sum_prod hk₁ hkm₁ hk₂ he₀
  have heq := lemma_elemlem_eq hord.1 hord.2
  dsimp only at heq
  rw [hvieta.1, hvieta.2] at heq
  rw [← heq, mmSlowEigenvalue_def, mmFastEigenvalue_def]
  constructor
  · intro hlam
    have hsqrt0 : Real.sqrt (mmCharDiscriminant k₁ km₁ k₂ e₀) = 0 := by linarith
    have hD0 : mmCharDiscriminant k₁ km₁ k₂ e₀ = 0 := by
      have hsq := Real.sq_sqrt (mmCharDiscriminant_nonneg hk₁.le hkm₁ hk₂.le he₀.le)
      rw [hsqrt0] at hsq; linarith
    exact (mmCharDiscriminant_eq_zero_iff hk₁ hkm₁ hk₂ he₀).mp hD0
  · intro hparam
    have hD0 : mmCharDiscriminant k₁ km₁ k₂ e₀ = 0 :=
      (mmCharDiscriminant_eq_zero_iff hk₁ hkm₁ hk₂ he₀).mpr hparam
    rw [hD0, Real.sqrt_zero]; ring

/-- Comparison with the Reich--Selkov parameter:
`K e₀ / (K_M + e₀)² ≤ e₀ / K_M = ε_RS` for all `k₁, k₂, e₀ > 0` and `k_{-1} ≥ 0`. -/
theorem remark_two_le_epsRS {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    catalyticRatio k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 ≤
      epsRS k₁ km₁ k₂ e₀ := by
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁ hk₂
  have hK_le : catalyticRatio k₁ k₂ ≤ michaelisConst k₁ km₁ k₂ :=
    catalyticRatio_le_michaelisConst (k₁ := k₁) (km₁ := km₁) (k₂ := k₂) hk₁ hkm₁
  have hKM_le : michaelisConst k₁ km₁ k₂ ≤ michaelisConst k₁ km₁ k₂ + e₀ := by linarith
  have hsq : michaelisConst k₁ km₁ k₂ ^ 2 ≤ (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 := by
    nlinarith [hKM, he₀]
  rw [epsRS_def]
  calc catalyticRatio k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀) ^ 2
      ≤ michaelisConst k₁ km₁ k₂ * e₀ / michaelisConst k₁ km₁ k₂ ^ 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hK_le he₀.le)
          (sq_pos_of_pos hKM) hsq
    _ = e₀ / michaelisConst k₁ km₁ k₂ := by field_simp [hKM.ne']

/-- Algebraic identity `σ₂ / σ₁² = K e₀ / (K_M + e₀)²` from Remark 2. -/
theorem remark_two_sigma_ratio {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : k₁ ≠ 0) (hden : km₁ + k₂ + k₁ * e₀ ≠ 0) :
    let sig₁ := km₁ + k₂ + k₁ * e₀
    let sig₂ := k₁ * k₂ * e₀
    sig₂ / sig₁ ^ 2 =
      catalyticRatio k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 := by
  intro sig₁ sig₂
  have hden' : michaelisConst k₁ km₁ k₂ + e₀ ≠ 0 := by
    intro h0; apply hden; rw [michaelisConst_def] at h0; field_simp [hk₁] at h0; linarith
  dsimp [sig₁, sig₂]
  rw [catalyticRatio_def, michaelisConst_def]
  field_simp [hk₁, hden, hden']

/-- Normalized simplex function `ψ(â, ĉ) = â ĉ / (1 - 2 â ĉ)` on the parameter triangle. -/
def simplexPsi (aHat cHat : ℝ) : ℝ :=
  aHat * cHat / (1 - 2 * aHat * cHat)

theorem simplexPsi_def (aHat cHat : ℝ) :
    simplexPsi aHat cHat = aHat * cHat / (1 - 2 * aHat * cHat) :=
  rfl

/-- At the hypotenuse midpoint `(â, ĉ) = (1 / 2, 1 / 2)` (corresponding to `δ = 1`),
`ψ(1 / 2, 1 / 2) = 1 / 2`. -/
theorem simplexPsi_midpoint : simplexPsi (1 / 2) (1 / 2) = 1 / 2 := by
  rw [simplexPsi_def]; norm_num

/-- Homogeneity identity `σ₂ / (σ₁² - 2 σ₂) = ψ(â, ĉ)` for `â = k₁ e₀ / (k₁ e₀ + k_{-1} + k₂)`
and `ĉ = k₂ / (k₁ e₀ + k_{-1} + k₂)`. -/
theorem phi_eq_simplexPsi {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    let S := k₁ * e₀ + km₁ + k₂
    let aHat := k₁ * e₀ / S
    let cHat := k₂ / S
    (k₁ * k₂ * e₀) / ((km₁ + k₂ + k₁ * e₀) ^ 2 - 2 * k₁ * k₂ * e₀) =
      simplexPsi aHat cHat := by
  intro S aHat cHat
  have hS : 0 < S := by dsimp [S]; linarith [mul_pos hk₁ he₀]
  have hdenom1 : (km₁ + k₂ + k₁ * e₀) ^ 2 - 2 * k₁ * k₂ * e₀ ≠ 0 := by
    have hD := mmCharDiscriminant_nonneg hk₁.le hkm₁ hk₂.le he₀.le
    rw [mmCharDiscriminant_def] at hD
    have hprod : 0 < k₁ * k₂ * e₀ := by positivity
    linarith
  have hdenom2 : 1 - 2 * aHat * cHat ≠ 0 := by
    dsimp [aHat, cHat, S]
    intro h0
    apply hdenom1
    have hmul : (1 - 2 * (k₁ * e₀ / (k₁ * e₀ + km₁ + k₂)) * (k₂ / (k₁ * e₀ + km₁ + k₂))) *
        (k₁ * e₀ + km₁ + k₂) ^ 2 = 0 := by rw [h0, zero_mul]
    have heq : (1 - 2 * (k₁ * e₀ / (k₁ * e₀ + km₁ + k₂)) * (k₂ / (k₁ * e₀ + km₁ + k₂))) *
        (k₁ * e₀ + km₁ + k₂) ^ 2 =
        (km₁ + k₂ + k₁ * e₀) ^ 2 - 2 * k₁ * k₂ * e₀ := by
      field_simp [hS.ne']; ring
    linarith
  rw [simplexPsi_def]
  dsimp [aHat, cHat, S]
  field_simp [hS.ne', hdenom1, hdenom2]
  ring

/-- Sublevel equivalence `ψ(â, ĉ) ≥ γ ↔ â ĉ ≥ γ / (1 + 2 γ)` on the simplex
`â ≥ 0, ĉ ≥ 0, â + ĉ ≤ 1` for `0 ≤ γ ≤ 1`. -/
theorem simplexPsi_ge_iff {aHat cHat gamma : ℝ}
    (ha : 0 ≤ aHat) (hc : 0 ≤ cHat) (hsum : aHat + cHat ≤ 1)
    (hgamma_nonneg : 0 ≤ gamma) (_hgamma_le : gamma ≤ 1) :
    gamma ≤ simplexPsi aHat cHat ↔ gamma / (1 + 2 * gamma) ≤ aHat * cHat := by
  have hac_le : aHat * cHat ≤ 1 / 4 := by
    nlinarith [sq_nonneg (aHat - cHat)]
  have hdenom_pos : 0 < 1 - 2 * aHat * cHat := by linarith
  have h12g_pos : 0 < 1 + 2 * gamma := by linarith
  rw [simplexPsi_def, le_div_iff₀ hdenom_pos, div_le_iff₀ h12g_pos]
  constructor <;> intro h <;> nlinarith

/-- Even when Tzafriri's parameter satisfies `ε_T ≤ 1 / 4` for every `s₀ > 0`, the local
eigenvalue ratio `λ₁ / λ₂` can equal `1` (complete absence of spectral gap). -/
theorem exists_tzafriri_small_with_eigenvalueRatio_one :
    ∃ (k₁ km₁ k₂ e₀ : ℝ), 0 < k₁ ∧ 0 ≤ km₁ ∧ 0 < k₂ ∧ 0 < e₀ ∧
      (∀ s₀ > 0, epsTzafriri k₁ km₁ k₂ e₀ s₀ ≤ 1 / 4) ∧
      mmSlowEigenvalue k₁ km₁ k₂ e₀ / mmFastEigenvalue k₁ km₁ k₂ e₀ = 1 := by
  refine ⟨1, 0, 1, 1, zero_lt_one, le_rfl, zero_lt_one, zero_lt_one, ?_, ?_⟩
  · intro s₀ hs₀
    have h := epsTzafriri_le_quarter zero_lt_one le_rfl zero_lt_one zero_lt_one hs₀
    exact h.1.trans h.2
  · have hord := mmSlowEigenvalue_le_fastEigenvalue_neg
      zero_lt_one le_rfl zero_lt_one zero_lt_one
    have heq := (proposition_one_eq zero_lt_one le_rfl zero_lt_one zero_lt_one).mpr
      ⟨by norm_num, rfl⟩
    have hlam_eq : mmSlowEigenvalue 1 0 1 1 = mmFastEigenvalue 1 0 1 1 := by
      have h1 := lemma_elemlem_eq hord.1 hord.2
      have hvieta := mmEigenvalues_sum_prod zero_lt_one le_rfl zero_lt_one zero_lt_one
      dsimp only at h1
      rw [hvieta.1, hvieta.2] at h1
      exact h1.mpr heq
    have hlam₂_ne : mmFastEigenvalue 1 0 1 1 ≠ 0 := (lt_of_le_of_lt hord.1 hord.2).ne
    rw [hlam_eq, div_self hlam₂_ne]

end

end Papers.arxiv_2112_04098
