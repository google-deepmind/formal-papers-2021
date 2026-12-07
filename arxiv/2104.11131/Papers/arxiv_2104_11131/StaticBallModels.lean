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

public import Papers.arxiv_2104_11131.MaterialBounds
public import Papers.arxiv_2104_11131.StaticBallGlobal

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorems 1–3: Self-Gravitating Static Balls for SVK, John, and Hadamard Materials

Instantiates the global existence, monotonicity, and uniqueness theorem
`existsUnique_stronglyRegularStaticBall` on the Saint Venant–Kirchhoff (SVK), quasi-linear John
($\varepsilon = 0$), and Hadamard hyperelastic material models of `arXiv:2104.11131v2`, together
with necessity of $\delta_c := \rho_c / \mathcal{K} > 1$ for SVK and Hadamard and concrete
intended-domain non-vacuity witnesses.

## Main declarations

- **Theorem 1 (``)**: `svk_staticBall_delta_gt_one`,
  `svk_existsUnique_stronglyRegularStaticBall`.
- **Theorem 2 (``)**: `john_existsUnique_stronglyRegularStaticBall`.
- **Theorem 3 (``)**: `had_staticBall_delta_gt_one`,
  `had_existsUnique_stronglyRegularStaticBall`.
- **Joint non-vacuity witnesses**: `svk_staticBall_nonvacuous`, `john_staticBall_nonvacuous`,
  `had_staticBall_nonvacuous`.

## Source correspondence

- `Power_law_revision.tex` (`arXiv:2104.11131v2`):
  Theorem 1 (``, lines 544–552), Theorem 2 (``, lines 627–634),
  Theorem 3 (``, lines 782–793).
-/

public section

namespace Papers.arxiv_2104_11131

open Real Finset

/-! ### 1. General Power-Law Regularity, Isotropy, and Specialization Wrapper -/

private lemma differentiableAt_powerPrad (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) :
    ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (Function.uncurry (powerPrad e κ α)) p := by
  rintro ⟨δ, η⟩ ⟨hδ, hη⟩
  have heq : Function.uncurry (powerPrad e κ α) =
      fun q : ℝ × ℝ ↦ κ * ∑ j : Fin e.m, q.2 ^ (1 + e.θ j) *
        ∑ i : Fin (e.n j), α j i * e.β j i * (q.1 / q.2) ^ (1 + e.β j i) := by
    ext ⟨x, y⟩; exact powerPrad_def e κ α x y
  rw [heq]
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun j _ ↦ ?_) κ
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 ^ (1 + e.θ j)) (δ, η) := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (Or.inl hη.ne')).differentiableAt.comp (δ, η)
        differentiableAt_snd
  have hq : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 / q.2) (δ, η) := by
    have hinv : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2⁻¹) (δ, η) := by
      simpa [Function.comp_def] using
        (hasDerivAt_inv hη.ne').differentiableAt.comp (δ, η) differentiableAt_snd
    simpa [div_eq_mul_inv] using differentiableAt_fst.fun_mul hinv
  refine h1.fun_mul (DifferentiableAt.fun_sum fun i _ ↦ ?_)
  have hr : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (q.1 / q.2) ^ (1 + e.β j i)) (δ, η) := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (Or.inl (div_pos hδ hη).ne')).differentiableAt.comp (δ, η) hq
  exact hr.const_mul (α j i * e.β j i)

private lemma powerPtan_diag_eq_powerPrad_diag {e : PowerLawExponents} {κ : ℝ}
    {α : (j : Fin e.m) → Fin (e.n j) → ℝ}
    (hiso : ∀ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    powerPtan e κ α δ δ = powerPrad e κ α δ δ := by
  rw [powerPtan_def, powerPrad_def]
  simp only [div_self hδ.ne', Real.one_rpow, mul_one]
  have hinner : ∀ j : Fin e.m,
      ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) =
        2 * ∑ i : Fin (e.n j), α j i * e.β j i := fun j ↦ by
    have hsplit : ∀ i : Fin (e.n j),
        α j i * (3 * e.θ j - e.β j i) =
          2 * (α j i * e.β j i) + 3 * (α j i * (e.θ j - e.β j i)) := fun i ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hiso j, mul_zero, add_zero]
  simp_rw [hinner]
  rw [show (∑ j : Fin e.m, δ ^ (1 + e.θ j) * (2 * ∑ i : Fin (e.n j), α j i * e.β j i)) =
      2 * ∑ j : Fin e.m, δ ^ (1 + e.θ j) * ∑ i : Fin (e.n j), α j i * e.β j i by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
  ring

private lemma powerLaw_existsUnique_stronglyRegularStaticBall
    {e : PowerLawExponents} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} {G K κ ρc : ℝ}
    (hG : 0 < G) (hK : 0 < K) (hδc1 : 1 < ρc / K)
    (hiso : ∀ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) = 0)
    (haLip : ∃ L : NNReal, LipschitzOnWith L (Function.uncurry (powerAHat e κ α))
      (Set.Icc (1 / 2) (ρc / K + 1) ×ˢ Set.Icc (1 / 2) (ρc / K + 1)))
    (hbLip : ∃ L : NNReal, LipschitzOnWith L (Function.uncurry (powerBHat e κ α))
      (Set.Icc (1 / 2) (ρc / K + 1) ×ˢ Set.Icc (1 / 2) (ρc / K + 1)))
    (haPos : ∀ δ η, 1 ≤ δ → δ ≤ η → η ≤ ρc / K → 0 < powerAHat e κ α δ η)
    (hbNonpos : ∀ δ η, 1 ≤ δ → δ ≤ η → η ≤ ρc / K → powerBHat e κ α δ η ≤ 0)
    (hpCenter : 0 < powerPrad e κ α (ρc / K) (ρc / K))
    (hpOne : ∀ η ∈ Set.Icc 1 (ρc / K), powerPrad e κ α 1 η ≤ 0) :
    (∃ R δ, IsStronglyRegularStaticBall (powerPrad e κ α) (powerPtan e κ α) G K ρc R δ ∧
      (∀ r ∈ Set.Icc 0 R, 1 ≤ δ r ∧ δ r ≤ meanDensityRatio δ r ∧
        meanDensityRatio δ r ≤ ρc / K) ∧
      (∀ r ∈ Set.Ioc 0 R, δ r < meanDensityRatio δ r ∧ meanDensityRatio δ r < ρc / K)) ∧
    (∀ R₁ R₂ δ₁ δ₂,
      IsStronglyRegularStaticBall (powerPrad e κ α) (powerPtan e κ α) G K ρc R₁ δ₁ →
      IsStronglyRegularStaticBall (powerPrad e κ α) (powerPtan e κ α) G K ρc R₂ δ₂ →
      R₁ = R₂ ∧ Set.EqOn δ₁ δ₂ (Set.Icc 0 R₁)) := by
  have hKδ : K * (ρc / K) = ρc := mul_div_cancel₀ ρc hK.ne'
  have hmain := existsUnique_stronglyRegularStaticBall
    (pRad := powerPrad e κ α) (pTan := powerPtan e κ α)
    (aHat := powerAHat e κ α) (bHat := powerBHat e κ α)
    (a := 1 / 2) (b := ρc / K + 1)
    hG hK hδc1 (by norm_num) (by norm_num) (by linarith)
    (differentiableAt_powerPrad e κ α)
    (fun δ hδ ↦ powerPtan_diag_eq_powerPrad_diag hiso hδ)
    (fun δ hδ η hη ↦ generalAHat_powerStoredEnergy_eq e κ α hδ hη)
    (fun δ hδ η hη hne ↦ generalBHat_powerStoredEnergy_eq e κ hiso hδ hη hne)
    (fun δ _ ↦ powerBHat_diag e κ α δ)
    haLip hbLip haPos hbNonpos hpCenter hpOne
  simpa only [hKδ] using hmain

/-! ### 2. Theorem 1 (``): Saint Venant–Kirchhoff Static Balls -/

/-- Necessity part of Theorem 1 (``, lines 544–545): for the Saint Venant–Kirchhoff
model with $-1 < \nu$ and $\kappa > 0$, every regular static self-gravitating ball has central
density ratio $\delta_c := \rho_c / \mathcal{K} > 1$. -/
theorem svk_staticBall_delta_gt_one {G K κ ν ρc R : ℝ} {δ : ℝ → ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hν1 : -1 < ν)
    (h : IsRegularStaticBall (powerPrad svkExponents κ (svkAlpha ν))
      (powerPtan svkExponents κ (svkAlpha ν)) G K ρc R δ) :
    1 < ρc / K := by
  obtain ⟨hpos, hprad⟩ := regularStaticBall_center_prad_pos hK h
  exact (svkPrad_diag_pos_iff hκ hν1 hpos).mp hprad

/-- Existence, monotonicity, and uniqueness part of Theorem 1 (``, lines 544–552):
for the Saint Venant–Kirchhoff model with $-1 < \nu \le 1/2$ and
$1 < \delta_c := \rho_c / \mathcal{K} < \Delta_\flat(\nu)$, there exists a unique strongly regular
static self-gravitating ball with central density $\rho(0) = \rho_c$. -/
theorem svk_existsUnique_stronglyRegularStaticBall {G K κ ν ρc : ℝ}
    (hG : 0 < G) (hK : 0 < K) (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδc1 : 1 < ρc / K) (hδc2 : ρc / K < svkDeltaFlat ν) :
    (∃ R δ, IsStronglyRegularStaticBall (powerPrad svkExponents κ (svkAlpha ν))
        (powerPtan svkExponents κ (svkAlpha ν)) G K ρc R δ ∧
      (∀ r ∈ Set.Icc 0 R, 1 ≤ δ r ∧ δ r ≤ meanDensityRatio δ r ∧
        meanDensityRatio δ r ≤ ρc / K) ∧
      (∀ r ∈ Set.Ioc 0 R, δ r < meanDensityRatio δ r ∧ meanDensityRatio δ r < ρc / K)) ∧
    (∀ R₁ R₂ δ₁ δ₂,
      IsStronglyRegularStaticBall (powerPrad svkExponents κ (svkAlpha ν))
        (powerPtan svkExponents κ (svkAlpha ν)) G K ρc R₁ δ₁ →
      IsStronglyRegularStaticBall (powerPrad svkExponents κ (svkAlpha ν))
        (powerPtan svkExponents κ (svkAlpha ν)) G K ρc R₂ δ₂ →
      R₁ = R₂ ∧ Set.EqOn δ₁ δ₂ (Set.Icc 0 R₁)) :=
  powerLaw_existsUnique_stronglyRegularStaticBall hG hK hδc1
    (svk_powerLawLinearSystem (ν := ν) (by linarith)).iso_block
    (exists_lipschitzOnWith_svkAHat κ ν (by norm_num))
    (exists_lipschitzOnWith_svkBHat κ ν (by norm_num))
    (fun _ _ h1 h12 h2 ↦ svkAHat_pos hκ hν1 hν2 (by linarith) h12 (h2.trans_lt hδc2))
    (fun _ _ h1 h12 h2 ↦ svkBHat_nonpos hκ hν1 hν2 (by linarith) h12 (h2.trans hδc2.le))
    ((svkPrad_diag_pos_iff hκ hν1 (by linarith)).mpr hδc1)
    (fun _ hη ↦ svkPrad_one_nonpos hκ hν1 hν2 hη.1)

/-! ### 3. Theorem 2 (``): Quasi-Linear John Static Balls -/

/-- Theorem 2 (``, lines 627–634): for the quasi-linear John model
($\varepsilon = 0$) with $-1 < \nu \le 1/2$, for every central density ratio
$\delta_c := \rho_c / \mathcal{K} > 1$ there exists a unique strongly regular static
self-gravitating ball with central density $\rho(0) = \rho_c$. -/
theorem john_existsUnique_stronglyRegularStaticBall {G K κ ν ρc : ℝ}
    (hG : 0 < G) (hK : 0 < K) (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδc1 : 1 < ρc / K) :
    (∃ R δ, IsStronglyRegularStaticBall (powerPrad johnExponents κ (johnAlpha ν 0))
        (powerPtan johnExponents κ (johnAlpha ν 0)) G K ρc R δ ∧
      (∀ r ∈ Set.Icc 0 R, 1 ≤ δ r ∧ δ r ≤ meanDensityRatio δ r ∧
        meanDensityRatio δ r ≤ ρc / K) ∧
      (∀ r ∈ Set.Ioc 0 R, δ r < meanDensityRatio δ r ∧ meanDensityRatio δ r < ρc / K)) ∧
    (∀ R₁ R₂ δ₁ δ₂,
      IsStronglyRegularStaticBall (powerPrad johnExponents κ (johnAlpha ν 0))
        (powerPtan johnExponents κ (johnAlpha ν 0)) G K ρc R₁ δ₁ →
      IsStronglyRegularStaticBall (powerPrad johnExponents κ (johnAlpha ν 0))
        (powerPtan johnExponents κ (johnAlpha ν 0)) G K ρc R₂ δ₂ →
      R₁ = R₂ ∧ Set.EqOn δ₁ δ₂ (Set.Icc 0 R₁)) :=
  powerLaw_existsUnique_stronglyRegularStaticBall hG hK hδc1
    (john_powerLawLinearSystem (ν := ν) 0 (by linarith)).iso_block
    (exists_lipschitzOnWith_johnAHat κ ν (by norm_num))
    (exists_lipschitzOnWith_johnBHat κ ν (by norm_num))
    (fun _ _ h1 h12 _ ↦ johnAHat_pos hκ hν1 hν2 (by linarith) (by linarith))
    (fun _ _ h1 h12 _ ↦ johnBHat_nonpos hκ hν1 hν2 (by linarith) h12)
    ((johnPrad_diag_pos_iff hκ hν1 hν2 (by linarith)).mpr (Or.inl hδc1))
    (fun _ hη ↦ johnPrad_one_nonpos hκ hν1 hν2 hη.1)

/-! ### 4. Theorem 3 (``): Hadamard Static Balls -/

/-- Necessity part of Theorem 3 (``, lines 782–783): for the Hadamard model with
$\nu > 0$ and $\kappa > 0$, every regular static self-gravitating ball has central density ratio
$\delta_c := \rho_c / \mathcal{K} > 1$. -/
theorem had_staticBall_delta_gt_one {G K κ ν ρc R : ℝ} {δ : ℝ → ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hν : 0 < ν)
    (h : IsRegularStaticBall (powerPrad hadExponents κ (hadAlpha ν))
      (powerPtan hadExponents κ (hadAlpha ν)) G K ρc R δ) :
    1 < ρc / K := by
  obtain ⟨hpos, hprad⟩ := regularStaticBall_center_prad_pos hK h
  exact (hadPrad_diag_pos_iff hκ hν hpos).mp hprad

/-- Existence, monotonicity, and uniqueness part of Theorem 3 (``, lines 782–793):
for the Hadamard model with $\nu > 0$ and
$1 < \delta_c := \rho_c / \mathcal{K} < \Delta_\sharp(\nu) = (1 / (2\nu))^{3/2}$, there exists a
unique strongly regular static self-gravitating ball with central density $\rho(0) = \rho_c$. -/
theorem had_existsUnique_stronglyRegularStaticBall {G K κ ν ρc : ℝ}
    (hG : 0 < G) (hK : 0 < K) (hκ : 0 < κ) (hν : 0 < ν)
    (hδc1 : 1 < ρc / K) (hδc2 : ρc / K < hadDeltaSharp ν) :
    (∃ R δ, IsStronglyRegularStaticBall (powerPrad hadExponents κ (hadAlpha ν))
        (powerPtan hadExponents κ (hadAlpha ν)) G K ρc R δ ∧
      (∀ r ∈ Set.Icc 0 R, 1 ≤ δ r ∧ δ r ≤ meanDensityRatio δ r ∧
        meanDensityRatio δ r ≤ ρc / K) ∧
      (∀ r ∈ Set.Ioc 0 R, δ r < meanDensityRatio δ r ∧ meanDensityRatio δ r < ρc / K)) ∧
    (∀ R₁ R₂ δ₁ δ₂,
      IsStronglyRegularStaticBall (powerPrad hadExponents κ (hadAlpha ν))
        (powerPtan hadExponents κ (hadAlpha ν)) G K ρc R₁ δ₁ →
      IsStronglyRegularStaticBall (powerPrad hadExponents κ (hadAlpha ν))
        (powerPtan hadExponents κ (hadAlpha ν)) G K ρc R₂ δ₂ →
      R₁ = R₂ ∧ Set.EqOn δ₁ δ₂ (Set.Icc 0 R₁)) := by
  have hν2 : ν < 1 / 2 := hadDeltaSharp_gt_one_imp_lt_half hν (hδc1.trans hδc2)
  have hsharp_lt_flat : hadDeltaSharp ν < hadDeltaFlat ν := hadDeltaSharp_lt_hadDeltaFlat hν
  exact powerLaw_existsUnique_stronglyRegularStaticBall hG hK hδc1
    (had_powerLawLinearSystem (ν := ν) (by linarith)).iso_block
    (exists_lipschitzOnWith_hadAHat κ ν (by norm_num))
    (exists_lipschitzOnWith_hadBHat κ ν (by norm_num))
    (fun _ _ h1 h12 h2 ↦ hadAHat_pos hκ hν (by linarith) (by linarith)
      ((h2.trans_lt hδc2).trans hsharp_lt_flat))
    (fun _ _ h1 h12 h2 ↦ hadBHat_nonpos hκ hν (by linarith) h12 (h2.trans hδc2.le))
    ((hadPrad_diag_pos_iff hκ hν (by linarith)).mpr hδc1)
    (fun _ hη ↦ hadPrad_one_nonpos hκ hν hν2.le hη.1 (hη.2.trans hδc2.le))

/-! ### 5. Joint Non-Vacuity Witnesses for Theorems 1–3 -/

/-- Non-vacuity witness for Theorem 1 (``): at $G = \mathcal{K} = \kappa = 1$,
$\nu = 1/4$, and $\rho_c = 2$, a strongly regular SVK static ball exists. -/
theorem svk_staticBall_nonvacuous :
    ∃ R δ, IsStronglyRegularStaticBall
      (powerPrad svkExponents 1 (svkAlpha (1 / 4)))
      (powerPtan svkExponents 1 (svkAlpha (1 / 4))) 1 1 2 R δ := by
  have hflat : (2 : ℝ) / 1 < svkDeltaFlat (1 / 4) := by
    rw [div_one, svkDeltaFlat_def]
    have hbase : (3 - (1 / 4 : ℝ)) / (1 + 1 / 4) = 11 / 5 := by norm_num
    rw [hbase]
    have hsq : ((11 / 5 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (11 / 5 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hpos : 0 ≤ (11 / 5 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  obtain ⟨⟨R, δ, hball, _, _⟩, _⟩ :=
    svk_existsUnique_stronglyRegularStaticBall one_pos one_pos one_pos
      (by norm_num : (-1 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (by norm_num) hflat
  exact ⟨R, δ, hball⟩

/-- Non-vacuity witness for Theorem 2 (``): at $G = \mathcal{K} = \kappa = 1$,
$\nu = 1/4$, and $\rho_c = 2$, a strongly regular quasi-linear John static ball exists. -/
theorem john_staticBall_nonvacuous :
    ∃ R δ, IsStronglyRegularStaticBall
      (powerPrad johnExponents 1 (johnAlpha (1 / 4) 0))
      (powerPtan johnExponents 1 (johnAlpha (1 / 4) 0)) 1 1 2 R δ := by
  obtain ⟨⟨R, δ, hball, _, _⟩, _⟩ :=
    john_existsUnique_stronglyRegularStaticBall one_pos one_pos one_pos
      (by norm_num : (-1 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) < 2 / 1)
  exact ⟨R, δ, hball⟩

/-- Non-vacuity witness for Theorem 3 (``): at $G = \mathcal{K} = \kappa = 1$,
$\nu = 1/8$, and $\rho_c = 2$, a strongly regular Hadamard static ball exists. -/
theorem had_staticBall_nonvacuous :
    ∃ R δ, IsStronglyRegularStaticBall
      (powerPrad hadExponents 1 (hadAlpha (1 / 8)))
      (powerPtan hadExponents 1 (hadAlpha (1 / 8))) 1 1 2 R δ := by
  have hsharp : (2 : ℝ) / 1 < hadDeltaSharp (1 / 8) := by
    rw [div_one, hadDeltaSharp_def]
    have hbase : 1 / (2 * (1 / 8 : ℝ)) = 4 := by norm_num
    rw [hbase]
    have hsq : ((4 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (4 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hpos : 0 ≤ (4 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  obtain ⟨⟨R, δ, hball, _, _⟩, _⟩ :=
    had_existsUnique_stronglyRegularStaticBall one_pos one_pos one_pos
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) hsharp
  exact ⟨R, δ, hball⟩

end Papers.arxiv_2104_11131
