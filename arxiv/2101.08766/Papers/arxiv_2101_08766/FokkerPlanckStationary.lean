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

public import PaperLib.Probability.Diffusion.FokkerPlanckPotential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stationary Fokker–Planck Equation and Graham–Eyink Force Decomposition

This module formalizes the stationary Fokker–Planck setup and Graham–Eyink force decomposition
for overdamped non-equilibrium Langevin dynamics with additive Gaussian white noise from
Marguet, Agoritsas, Canet, and Lecomte (`arXiv:2101.08766v4`):

1. **Graham–Eyink force decomposition and Gibbs steady state** (`langevinDrift`,
   `gibbsDensity`, `isotropicDiffusionMatrix`, `StationaryDivergenceCondition`):
   given a quasi-potential $\mathcal{H} : (\iota \to \mathbb{R}) \to \mathbb{R}$, non-conservative
   driving force $g : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, and temperature $T \neq 0$,
   the deterministic drift decomposes as $f_i(h) = -\partial_i \mathcal{H}(h) + g_i(h)$ and the
   Gibbs steady state is $P_{\mathrm{st}}(h) = Z^{-1} \exp(-\mathcal{H}(h)/T)$.
2. **Stationary Fokker–Planck equivalence** (`isotropicCurrent_eq_driving_mul_gibbs`,
   `isotropicFokkerPlanck_gibbs_eq_zero_iff`):
   for $Z \neq 0$ and $T \neq 0$, the stationary Fokker–Planck equation
   $\mathbb{W} P_{\mathrm{st}}(h) = -\sum_i \partial_i(f_i P_{\mathrm{st}} -
   T \partial_i P_{\mathrm{st}})(h) = 0$ is equivalent to the divergence identity
   $\sum_i \partial_i g_i(h) = \frac{1}{T} \sum_i g_i(h)\,\partial_i \mathcal{H}(h)$.
3. **Correlated-noise generalization** (`correlatedLangevinDrift`, `correlatedDiffusionMatrix`,
   `CorrelatedStationaryCondition`, `correlatedCurrent_eq_driving_mul_gibbs`,
   `correlatedFokkerPlanck_gibbs_eq_zero_iff`):
   for a symmetric diffusion matrix $D \in \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$ and
   drift $f_i(h) = \sum_j D_{ij}(-\partial_j \mathcal{H}(h) + g_j(h))$, stationarity of
   $P_{\mathrm{st}}(h) = Z^{-1}\exp(-\mathcal{H}(h)/T)$ is equivalent to
   $\sum_{i,j} D_{ij}\,\partial_i g_j(h) =
   \frac{1}{T}\sum_{i,j} g_i(h)\,D_{ij}\,\partial_j \mathcal{H}(h)$.
4. **Non-equilibrium steady-state witness** (`rotationalOU_stationaryDivergenceCondition`,
   `rotationalOU_fokkerPlanck_eq_zero`):
   explicit two-dimensional Ornstein–Uhlenbeck system with non-vanishing rotational driving force
   $g(h_0, h_1) = (-h_1, h_0)$ satisfying the stationary divergence condition and
   $\mathbb{W} P_{\mathrm{st}} = 0$ at $T = 1$.

## Main declarations

* `Papers.arxiv_2101_08766.langevinDrift`: drift $f_i(h) = -\partial_i \mathcal{H}(h) + g_i(h)$.
* `Papers.arxiv_2101_08766.gibbsDensity`: Gibbs density $Z^{-1} \exp(-\mathcal{H}(h)/T)$.
* `Papers.arxiv_2101_08766.StationaryDivergenceCondition`: pointwise divergence identity
  $\sum_i \partial_i g_i(h) = \frac{1}{T}\sum_i g_i(h)\,\partial_i \mathcal{H}(h)$.
* `Papers.arxiv_2101_08766.isotropicFokkerPlanck_gibbs_eq_zero_iff`: equivalence between
  $\mathbb{W} P_{\mathrm{st}}(h) = 0$ and `StationaryDivergenceCondition`.
* `Papers.arxiv_2101_08766.CorrelatedStationaryCondition`,
  `Papers.arxiv_2101_08766.correlatedFokkerPlanck_gibbs_eq_zero_iff`: correlated-noise
  generalization with symmetric diffusion matrix $D$.
* `Papers.arxiv_2101_08766.rotationalOU_fokkerPlanck_eq_zero`: non-equilibrium steady-state
  witness on `Fin 2 → ℝ`.

## Source correspondence

Compiled source `KPZ_symmetries_short_8.tex`:
* Eq. (2) (line 346): `isotropicDiffusionMatrix`, `ProbabilityTheory.fokkerPlanckOperator`.
* Eq. (3) (line 371): `langevinDrift`.
* Eq. (4) (line 388): `StationaryDivergenceCondition`,
  `isotropicCurrent_eq_driving_mul_gibbs`, `isotropicFokkerPlanck_gibbs_eq_zero_iff`.
* Correlated-noise stationary condition (Section "Correlated noise", line 1268):
  `correlatedLangevinDrift`, `correlatedDiffusionMatrix`, `CorrelatedStationaryCondition`,
  `correlatedFokkerPlanck_gibbs_eq_zero_iff`.

## Formalization notes

None.
-/

public section

open ProbabilityTheory Matrix

namespace Papers.arxiv_2101_08766

section BasicDefs

/-- Graham–Eyink decomposition of the deterministic Langevin drift
$f_i[h] = -\partial_i \mathcal{H}[h] + g_i[h]$ into a conservative gradient part from the
quasi-potential $\mathcal{H}$ and a non-conservative driving force $g$. -/
noncomputable def langevinDrift {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h : ι → ℝ) (i : ι) : ℝ :=
  -coordPartial i H h + g h i

/-- Function-level unfolding of `langevinDrift`. -/
lemma langevinDrift_def {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) :
    langevinDrift H g = fun h i ↦ -coordPartial i H h + g h i := (rfl)

/-- Pointwise evaluation of `langevinDrift`. -/
@[simp, grind =] lemma langevinDrift_apply {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h : ι → ℝ) (i : ι) :
    langevinDrift H g h i = -coordPartial i H h + g h i := (rfl)

/-- Stationary Gibbs density $P_{\mathrm{st}}[h] = Z^{-1} \exp(-\mathcal{H}[h] / T)$ associated
with quasi-potential $\mathcal{H}$, temperature $T$, and partition normalization $Z$. -/
noncomputable def gibbsDensity {ι : Type*} (H : (ι → ℝ) → ℝ) (T Z : ℝ) (h : ι → ℝ) : ℝ :=
  Z⁻¹ * Real.exp (-H h / T)

/-- Function-level unfolding of `gibbsDensity`. -/
lemma gibbsDensity_def {ι : Type*} (H : (ι → ℝ) → ℝ) (T Z : ℝ) :
    gibbsDensity H T Z = fun h ↦ Z⁻¹ * Real.exp (-H h / T) := (rfl)

/-- Pointwise evaluation of `gibbsDensity`. -/
@[simp, grind =] lemma gibbsDensity_apply {ι : Type*} (H : (ι → ℝ) → ℝ) (T Z : ℝ) (h : ι → ℝ) :
    gibbsDensity H T Z h = Z⁻¹ * Real.exp (-H h / T) := (rfl)

/-- Constant isotropic Fokker–Planck diffusion matrix $B(h) = 2 T I$ corresponding to additive
white noise with covariance $\langle \eta_i(t) \eta_j(t') \rangle = 2 T \delta_{ij} \delta(t' - t)$.
-/
noncomputable def isotropicDiffusionMatrix (ι : Type*) [DecidableEq ι]
    (T : ℝ) (_ : ι → ℝ) : Matrix ι ι ℝ :=
  (2 * T) • (1 : Matrix ι ι ℝ)

/-- Function-level unfolding of `isotropicDiffusionMatrix`. -/
lemma isotropicDiffusionMatrix_def (ι : Type*) [DecidableEq ι] (T : ℝ) :
    isotropicDiffusionMatrix ι T = fun _ ↦ (2 * T) • (1 : Matrix ι ι ℝ) := (rfl)

/-- Pointwise evaluation of `isotropicDiffusionMatrix`. -/
@[simp, grind =] lemma isotropicDiffusionMatrix_apply (ι : Type*) [DecidableEq ι]
    (T : ℝ) (h : ι → ℝ) :
    isotropicDiffusionMatrix ι T h = (2 * T) • (1 : Matrix ι ι ℝ) := (rfl)

/-- Pointwise stationary divergence identity
$\sum_i \partial_i g_i[h] = \frac{1}{T} \sum_i g_i[h] \, \partial_i \mathcal{H}[h]$
characterizing stationarity of $P_{\mathrm{st}}[h] \propto \exp(-\mathcal{H}[h] / T)$. -/
def StationaryDivergenceCondition {ι : Type*} [Fintype ι] [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h : ι → ℝ) : Prop :=
  ∑ i : ι, coordPartial i (fun y ↦ g y i) h =
    (1 / T) * ∑ i : ι, g h i * coordPartial i H h

/-- Definitional unfolding of `StationaryDivergenceCondition`. -/
lemma stationaryDivergenceCondition_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h : ι → ℝ) :
    StationaryDivergenceCondition H g T h ↔
      ∑ i : ι, coordPartial i (fun y ↦ g y i) h =
        (1 / T) * ∑ i : ι, g h i * coordPartial i H h := Iff.rfl

private lemma coordPartial_gibbsDensity {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (T Z : ℝ) {h : ι → ℝ} (i : ι)
    (hH : DifferentiableAt ℝ (fun t : ℝ ↦ H (Function.update h i t)) (h i)) :
    coordPartial i (gibbsDensity H T Z) h =
      -(1 / T) * gibbsDensity H T Z h * coordPartial i H h := by
  have hscaled : DifferentiableAt ℝ (fun t : ℝ ↦ H (Function.update h i t) / T) (h i) :=
    hH.div_const T
  have heq : gibbsDensity H T Z = fun y ↦ Z⁻¹ * Real.exp (-(H y / T)) := by
    ext y
    simp only [gibbsDensity_apply, neg_div]
  rw [heq, coordPartial_const_mul_exp_neg_at i Z⁻¹ hscaled, coordPartial_eq_deriv_update,
    coordPartial_eq_deriv_update, deriv_div_const]
  ring

end BasicDefs

section IsotropicStationarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For $f_i = -\partial_i \mathcal{H} + g_i$ and
$P_{\mathrm{st}}(h) = Z^{-1}\exp(-\mathcal{H}(h)/T)$ with $T \neq 0$, the Fokker–Planck probability
current equals $J_i(h) = g_i(h)\,P_{\mathrm{st}}(h)$. -/
theorem isotropicCurrent_eq_driving_mul_gibbs {H : (ι → ℝ) → ℝ} (g : (ι → ℝ) → ι → ℝ)
    {T Z : ℝ} (hT : T ≠ 0) {h : ι → ℝ} (i : ι)
    (hH : DifferentiableAt ℝ (fun t : ℝ ↦ H (Function.update h i t)) (h i)) :
    fokkerPlanckCurrent (langevinDrift H g) (isotropicDiffusionMatrix ι T)
        (gibbsDensity H T Z) h i =
      g h i * gibbsDensity H T Z h := by
  rw [fokkerPlanckCurrent_apply]
  have hsum : (∑ β : ι, coordPartial β
      (fun y ↦ isotropicDiffusionMatrix ι T y i β * gibbsDensity H T Z y) h) =
      coordPartial i (fun y ↦ (2 * T) * gibbsDensity H T Z y) h := by
    rw [Finset.sum_eq_single i]
    · congr 1
      ext y
      simp [isotropicDiffusionMatrix_apply]
    · intro β _ hβ
      have hzero : (fun y ↦ isotropicDiffusionMatrix ι T y i β * gibbsDensity H T Z y) =
          fun _ ↦ (0 : ℝ) := by
        ext y
        simp [isotropicDiffusionMatrix_apply, Ne.symm hβ]
      rw [hzero, coordPartial_const]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum, coordPartial_const_mul_at, coordPartial_gibbsDensity H T Z i hH,
    langevinDrift_apply]
  field_simp [hT]
  ring

/-- Equivalence between stationary Fokker–Planck balance $\mathbb{W} P_{\mathrm{st}}(h) = 0$ and
the divergence condition
$\sum_i \partial_i g_i(h) = \frac{1}{T}\sum_i g_i(h)\,\partial_i \mathcal{H}(h)$
when $Z \neq 0$ and $T \neq 0$. -/
theorem isotropicFokkerPlanck_gibbs_eq_zero_iff {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ}
    {T Z : ℝ} (hT : T ≠ 0) (hZ : Z ≠ 0) {h : ι → ℝ}
    (hH1 : ∀ y : ι → ℝ, ∀ i : ι, DifferentiableAt ℝ (fun t : ℝ ↦ H (Function.update y i t)) (y i))
    (hH2 : ∀ i : ι, DifferentiableAt ℝ
      (fun t : ℝ ↦ coordPartial i H (Function.update h i t)) (h i))
    (hg : ∀ i : ι, DifferentiableAt ℝ (fun t : ℝ ↦ g (Function.update h i t) i) (h i)) :
    fokkerPlanckOperator (langevinDrift H g) (isotropicDiffusionMatrix ι T)
        (gibbsDensity H T Z) h = 0 ↔
      StationaryDivergenceCondition H g T h := by
  have hP_diff : ∀ i : ι, DifferentiableAt ℝ
      (fun t : ℝ ↦ gibbsDensity H T Z (Function.update h i t)) (h i) := by
    intro i
    have : (fun t : ℝ ↦ gibbsDensity H T Z (Function.update h i t)) =
        fun t : ℝ ↦ Z⁻¹ * Real.exp (-(H (Function.update h i t) / T)) := by
      ext t
      simp [gibbsDensity_apply, neg_div]
    rw [this]
    exact (((hH1 h i).div_const T).neg.exp).const_mul Z⁻¹
  have haF : ∀ i : ι, DifferentiableAt ℝ
      (fun t : ℝ ↦ langevinDrift H g (Function.update h i t) i *
        gibbsDensity H T Z (Function.update h i t)) (h i) := by
    intro i
    exact ((hH2 i).neg.fun_add (hg i)).fun_mul (hP_diff i)
  have hBF : ∀ i β : ι, DifferentiableAt ℝ
      (fun t : ℝ ↦ coordPartial β
        (fun y ↦ isotropicDiffusionMatrix ι T y i β * gibbsDensity H T Z y)
        (Function.update h i t)) (h i) := by
    intro i β
    by_cases hβ : β = i
    · subst hβ
      have hfun : (fun t : ℝ ↦ coordPartial β
          (fun y ↦ isotropicDiffusionMatrix ι T y β β * gibbsDensity H T Z y)
          (Function.update h β t)) =
          fun t : ℝ ↦ (-2 * Z⁻¹) * (Real.exp (-(H (Function.update h β t) / T)) *
            coordPartial β H (Function.update h β t)) := by
        ext t
        have h1 : (fun y ↦ isotropicDiffusionMatrix ι T y β β * gibbsDensity H T Z y) =
            fun y ↦ (2 * T) * gibbsDensity H T Z y := by
          ext y
          simp [isotropicDiffusionMatrix_apply]
        rw [h1, coordPartial_const_mul_at, coordPartial_gibbsDensity H T Z β (hH1 _ β)]
        simp only [gibbsDensity_apply, neg_div]
        field_simp [hT]
      rw [hfun]
      exact ((((hH1 h β).div_const T).neg.exp).fun_mul (hH2 β)).const_mul (-2 * Z⁻¹)
    · have hfun : (fun t : ℝ ↦ coordPartial β
          (fun y ↦ isotropicDiffusionMatrix ι T y i β * gibbsDensity H T Z y)
          (Function.update h i t)) = fun _ ↦ (0 : ℝ) := by
        ext t
        have hzero : (fun y ↦ isotropicDiffusionMatrix ι T y i β * gibbsDensity H T Z y) =
            fun _ ↦ (0 : ℝ) := by
          ext y
          simp [isotropicDiffusionMatrix_apply, Ne.symm hβ]
        rw [hzero, coordPartial_const]
      rw [hfun]
      exact differentiableAt_const 0
  rw [fokkerPlanckOperator_eq_neg_sum_coordPartial_current haF hBF]
  have hcur_eq : (∑ i : ι, coordPartial i
      (fun y ↦ fokkerPlanckCurrent (langevinDrift H g) (isotropicDiffusionMatrix ι T)
        (gibbsDensity H T Z) y i) h) =
      gibbsDensity H T Z h *
        (∑ i : ι, coordPartial i (fun y ↦ g y i) h -
          (1 / T) * ∑ i : ι, g h i * coordPartial i H h) := by
    have hterm : ∀ i : ι, coordPartial i
        (fun y ↦ fokkerPlanckCurrent (langevinDrift H g) (isotropicDiffusionMatrix ι T)
          (gibbsDensity H T Z) y i) h =
        gibbsDensity H T Z h *
          (coordPartial i (fun y ↦ g y i) h - (1 / T) * (g h i * coordPartial i H h)) := by
      intro i
      have hcongr : coordPartial i
          (fun y ↦ fokkerPlanckCurrent (langevinDrift H g) (isotropicDiffusionMatrix ι T)
            (gibbsDensity H T Z) y i) h =
          coordPartial i (fun y ↦ g y i * gibbsDensity H T Z y) h := by
        rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
        congr 1
        ext t
        exact isotropicCurrent_eq_driving_mul_gibbs g hT i (hH1 _ i)
      rw [hcongr, coordPartial_mul_at i (hg i) (hP_diff i),
        coordPartial_gibbsDensity H T Z i (hH1 h i)]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hcur_eq, neg_eq_zero, mul_eq_zero]
  simp [hZ, stationaryDivergenceCondition_iff, sub_eq_zero]

/-- In the reversible case $g \equiv 0$, `StationaryDivergenceCondition` holds trivially for all
$T$ and $h$. -/
theorem stationaryDivergenceCondition_zero_driving (H : (ι → ℝ) → ℝ) (T : ℝ) (h : ι → ℝ) :
    StationaryDivergenceCondition H 0 T h := by
  simp [stationaryDivergenceCondition_iff, coordPartial_const]

end IsotropicStationarity

section CorrelatedStationarity

/-- Anisotropic Langevin drift $f_i[h] = \sum_j D_{ij} (-\partial_j \mathcal{H}[h] + g_j[h])$
for correlated white noise with symmetric diffusion matrix $D$. -/
noncomputable def correlatedLangevinDrift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (h : ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, D i j * (-coordPartial j H h + g h j)

/-- Function-level unfolding of `correlatedLangevinDrift`. -/
lemma correlatedLangevinDrift_def {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) :
    correlatedLangevinDrift D H g = fun h i ↦
      ∑ j : ι, D i j * (-coordPartial j H h + g h j) := (rfl)

/-- Pointwise evaluation of `correlatedLangevinDrift`. -/
@[simp, grind =] lemma correlatedLangevinDrift_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (h : ι → ℝ) (i : ι) :
    correlatedLangevinDrift D H g h i = ∑ j : ι, D i j * (-coordPartial j H h + g h j) := (rfl)

/-- Constant anisotropic Fokker–Planck diffusion matrix $B(h) = 2 T D$. -/
def correlatedDiffusionMatrix {ι : Type*} (D : Matrix ι ι ℝ) (T : ℝ)
    (_ : ι → ℝ) : Matrix ι ι ℝ :=
  (2 * T) • D

/-- Function-level unfolding of `correlatedDiffusionMatrix`. -/
lemma correlatedDiffusionMatrix_def {ι : Type*} (D : Matrix ι ι ℝ) (T : ℝ) :
    correlatedDiffusionMatrix D T = fun _ ↦ (2 * T) • D := (rfl)

/-- Pointwise evaluation of `correlatedDiffusionMatrix`. -/
@[simp, grind =] lemma correlatedDiffusionMatrix_apply {ι : Type*} (D : Matrix ι ι ℝ) (T : ℝ)
    (h : ι → ℝ) :
    correlatedDiffusionMatrix D T h = (2 * T) • D := (rfl)

/-- Stationary divergence identity
$\sum_{i,j} D_{ij} \, \partial_i g_j[h] =
\frac{1}{T} \sum_{i,j} g_i[h] \, D_{ij} \, \partial_j \mathcal{H}[h]$
for correlated white noise with symmetric diffusion matrix $D$. -/
def CorrelatedStationaryCondition {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h : ι → ℝ) : Prop :=
  ∑ i : ι, ∑ j : ι, D i j * coordPartial i (fun y ↦ g y j) h =
    (1 / T) * ∑ i : ι, ∑ j : ι, g h i * D i j * coordPartial j H h

/-- Definitional unfolding of `CorrelatedStationaryCondition`. -/
lemma correlatedStationaryCondition_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h : ι → ℝ) :
    CorrelatedStationaryCondition D H g T h ↔
      ∑ i : ι, ∑ j : ι, D i j * coordPartial i (fun y ↦ g y j) h =
        (1 / T) * ∑ i : ι, ∑ j : ι, g h i * D i j * coordPartial j H h := Iff.rfl

/-- For correlated noise with diffusion matrix $D$ and $T \neq 0$, the Fokker–Planck probability
current equals $J_i(h) = (D g(h))_i \, P_{\mathrm{st}}(h)$. -/
theorem correlatedCurrent_eq_driving_mul_gibbs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) {H : (ι → ℝ) → ℝ} (g : (ι → ℝ) → ι → ℝ) {T Z : ℝ} (hT : T ≠ 0)
    {h : ι → ℝ} (i : ι)
    (hH : ∀ β : ι, DifferentiableAt ℝ (fun t : ℝ ↦ H (Function.update h β t)) (h β)) :
    fokkerPlanckCurrent (correlatedLangevinDrift D H g) (correlatedDiffusionMatrix D T)
        (gibbsDensity H T Z) h i =
      (∑ j : ι, D i j * g h j) * gibbsDensity H T Z h := by
  rw [fokkerPlanckCurrent_apply]
  have hterm : ∀ β : ι, coordPartial β
      (fun y ↦ correlatedDiffusionMatrix D T y i β * gibbsDensity H T Z y) h =
      -(2 : ℝ) * D i β * gibbsDensity H T Z h * coordPartial β H h := by
    intro β
    have hfun : (fun y ↦ correlatedDiffusionMatrix D T y i β * gibbsDensity H T Z y) =
        fun y ↦ (2 * T * D i β) * gibbsDensity H T Z y := by
      ext y
      simp only [correlatedDiffusionMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfun, coordPartial_const_mul_at, coordPartial_gibbsDensity H T Z β (hH β)]
    field_simp [hT]
  simp_rw [hterm, correlatedLangevinDrift_apply, Finset.sum_mul]
  have hhalf : (1 / 2 : ℝ) *
      ∑ β : ι, -2 * D i β * gibbsDensity H T Z h * coordPartial β H h =
      ∑ β : ι, -(D i β * gibbsDensity H T Z h * coordPartial β H h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hhalf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Equivalence between stationary Fokker–Planck balance $\mathbb{W}_D P_{\mathrm{st}}(h) = 0$ and
`CorrelatedStationaryCondition` for a symmetric diffusion matrix $D$ with $Z \neq 0$ and $T \neq 0$.
-/
theorem correlatedFokkerPlanck_gibbs_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.IsSymm) {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T Z : ℝ}
    (hT : T ≠ 0) (hZ : Z ≠ 0) {h : ι → ℝ}
    (hH1 : ∀ y : ι → ℝ, ∀ β : ι, DifferentiableAt ℝ (fun t : ℝ ↦ H (Function.update y β t)) (y β))
    (hH2 : ∀ i j : ι, DifferentiableAt ℝ
      (fun t : ℝ ↦ coordPartial j H (Function.update h i t)) (h i))
    (hg : ∀ i j : ι, DifferentiableAt ℝ (fun t : ℝ ↦ g (Function.update h i t) j) (h i)) :
    fokkerPlanckOperator (correlatedLangevinDrift D H g) (correlatedDiffusionMatrix D T)
        (gibbsDensity H T Z) h = 0 ↔
      CorrelatedStationaryCondition D H g T h := by
  have hP_diff : ∀ i : ι, DifferentiableAt ℝ
      (fun t : ℝ ↦ gibbsDensity H T Z (Function.update h i t)) (h i) := by
    intro i
    have : (fun t : ℝ ↦ gibbsDensity H T Z (Function.update h i t)) =
        fun t : ℝ ↦ Z⁻¹ * Real.exp (-(H (Function.update h i t) / T)) := by
      ext t
      simp [gibbsDensity_apply, neg_div]
    rw [this]
    exact (((hH1 h i).div_const T).neg.exp).const_mul Z⁻¹
  have haF : ∀ i : ι, DifferentiableAt ℝ
      (fun t : ℝ ↦ correlatedLangevinDrift D H g (Function.update h i t) i *
        gibbsDensity H T Z (Function.update h i t)) (h i) := by
    intro i
    have hsum : DifferentiableAt ℝ
        (fun t : ℝ ↦ ∑ j : ι, D i j *
          (-coordPartial j H (Function.update h i t) + g (Function.update h i t) j)) (h i) :=
      DifferentiableAt.fun_sum fun j _ ↦ ((hH2 i j).neg.fun_add (hg i j)).const_mul (D i j)
    exact hsum.fun_mul (hP_diff i)
  have hBF : ∀ i β : ι, DifferentiableAt ℝ
      (fun t : ℝ ↦ coordPartial β
        (fun y ↦ correlatedDiffusionMatrix D T y i β * gibbsDensity H T Z y)
        (Function.update h i t)) (h i) := by
    intro i β
    have hfun : (fun t : ℝ ↦ coordPartial β
        (fun y ↦ correlatedDiffusionMatrix D T y i β * gibbsDensity H T Z y)
        (Function.update h i t)) =
        fun t : ℝ ↦ (-2 * D i β * Z⁻¹) * (Real.exp (-(H (Function.update h i t) / T)) *
          coordPartial β H (Function.update h i t)) := by
      ext t
      have h1 : (fun y ↦ correlatedDiffusionMatrix D T y i β * gibbsDensity H T Z y) =
          fun y ↦ (2 * T * D i β) * gibbsDensity H T Z y := by
        ext y
        simp only [correlatedDiffusionMatrix_apply, Matrix.smul_apply, smul_eq_mul]
      rw [h1, coordPartial_const_mul_at, coordPartial_gibbsDensity H T Z β (hH1 _ β)]
      simp only [gibbsDensity_apply, neg_div]
      field_simp [hT]
    rw [hfun]
    exact ((((hH1 h i).div_const T).neg.exp).fun_mul (hH2 i β)).const_mul (-2 * D i β * Z⁻¹)
  rw [fokkerPlanckOperator_eq_neg_sum_coordPartial_current haF hBF]
  have hcur_eq : (∑ i : ι, coordPartial i
      (fun y ↦ fokkerPlanckCurrent (correlatedLangevinDrift D H g) (correlatedDiffusionMatrix D T)
        (gibbsDensity H T Z) y i) h) =
      gibbsDensity H T Z h *
        (∑ i : ι, ∑ j : ι, D i j * coordPartial i (fun y ↦ g y j) h -
          (1 / T) * ∑ i : ι, ∑ j : ι, g h i * D i j * coordPartial j H h) := by
    have hterm : ∀ i : ι, coordPartial i
        (fun y ↦ fokkerPlanckCurrent (correlatedLangevinDrift D H g) (correlatedDiffusionMatrix D T)
          (gibbsDensity H T Z) y i) h =
        gibbsDensity H T Z h *
          (∑ j : ι, D i j * coordPartial i (fun y ↦ g y j) h -
            (1 / T) * ∑ j : ι, g h j * D j i * coordPartial i H h) := by
      intro i
      have hcongr : coordPartial i
          (fun y ↦ fokkerPlanckCurrent (correlatedLangevinDrift D H g)
            (correlatedDiffusionMatrix D T) (gibbsDensity H T Z) y i) h =
          coordPartial i (fun y ↦ (∑ j : ι, D i j * g y j) * gibbsDensity H T Z y) h := by
        rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
        congr 1
        ext t
        exact correlatedCurrent_eq_driving_mul_gibbs D g hT i fun β ↦ hH1 _ β
      have hsum_diff : DifferentiableAt ℝ
          (fun t : ℝ ↦ ∑ j : ι, D i j * g (Function.update h i t) j) (h i) :=
        DifferentiableAt.fun_sum fun j _ ↦ (hg i j).const_mul (D i j)
      rw [hcongr, coordPartial_mul_at i hsum_diff (hP_diff i),
        coordPartial_finset_sum_at Finset.univ i (fun j _ ↦ (hg i j).const_mul (D i j)),
        coordPartial_gibbsDensity H T Z i (hH1 h i)]
      simp_rw [coordPartial_const_mul_at]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
        mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym : D i j = D j i := by
        have := congrFun (congrFun hD j) i
        simpa using this
      rw [hsym]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
  rw [hcur_eq, neg_eq_zero, mul_eq_zero]
  simp [hZ, correlatedStationaryCondition_iff, sub_eq_zero]

end CorrelatedStationarity

section RotationalOUWitness

/-- Harmonic quasi-potential $\mathcal{H}(h_0, h_1) = \frac{1}{2}(h_0^2 + h_1^2)$ on
$\mathrm{Fin}\,2 \to \mathbb{R}$. -/
noncomputable def rotationalOUQuasiPotential (h : Fin 2 → ℝ) : ℝ :=
  (h 0 ^ 2 + h 1 ^ 2) / 2

/-- Function-level unfolding of `rotationalOUQuasiPotential`. -/
lemma rotationalOUQuasiPotential_def :
    rotationalOUQuasiPotential = fun h ↦ (h 0 ^ 2 + h 1 ^ 2) / 2 := (rfl)

/-- Pointwise evaluation of `rotationalOUQuasiPotential`. -/
lemma rotationalOUQuasiPotential_apply (h : Fin 2 → ℝ) :
    rotationalOUQuasiPotential h = (h 0 ^ 2 + h 1 ^ 2) / 2 := (rfl)

/-- Irreversible rotational driving force $g(h_0, h_1) = (-h_1, h_0)$ orthogonal to
$\nabla \mathcal{H}(h_0, h_1) = (h_0, h_1)$ and divergence-free. -/
def rotationalOUDriving (h : Fin 2 → ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => -h 1
  | ⟨1, _⟩ => h 0

/-- Pointwise evaluation of `rotationalOUDriving` at index `0`. -/
lemma rotationalOUDriving_apply_zero (h : Fin 2 → ℝ) :
    rotationalOUDriving h 0 = -h 1 := (rfl)

/-- Pointwise evaluation of `rotationalOUDriving` at index `1`. -/
lemma rotationalOUDriving_apply_one (h : Fin 2 → ℝ) :
    rotationalOUDriving h 1 = h 0 := (rfl)

/-- Pointwise evaluation of `rotationalOUDriving`. -/
lemma rotationalOUDriving_apply (h : Fin 2 → ℝ) (i : Fin 2) :
    rotationalOUDriving h i = if i = 0 then -h 1 else h 0 := by
  fin_cases i <;> rfl

private lemma coordPartial_rotationalOUQuasiPotential (h : Fin 2 → ℝ) (i : Fin 2) :
    coordPartial i rotationalOUQuasiPotential h = h i := by
  rw [coordPartial_eq_deriv_update]
  fin_cases i <;> dsimp only
  · have hfn : (fun t : ℝ ↦ rotationalOUQuasiPotential (Function.update h 0 t)) =
        fun t : ℝ ↦ (t * t + h 1 ^ 2) / 2 := by
      ext t; simp [rotationalOUQuasiPotential, sq]
    change deriv (fun t : ℝ ↦ rotationalOUQuasiPotential (Function.update h 0 t)) (h 0) = h 0
    rw [hfn]
    have hd : HasDerivAt (fun t : ℝ ↦ (t * t + h 1 ^ 2) / 2) ((1 * h 0 + h 0 * 1) / 2) (h 0) :=
      (((hasDerivAt_id (h 0)).fun_mul (hasDerivAt_id (h 0))).add_const (h 1 ^ 2)).div_const 2
    rw [hd.deriv]
    ring
  · have hfn : (fun t : ℝ ↦ rotationalOUQuasiPotential (Function.update h 1 t)) =
        fun t : ℝ ↦ (h 0 ^ 2 + t * t) / 2 := by
      ext t; simp [rotationalOUQuasiPotential, sq]
    change deriv (fun t : ℝ ↦ rotationalOUQuasiPotential (Function.update h 1 t)) (h 1) = h 1
    rw [hfn]
    have hd : HasDerivAt (fun t : ℝ ↦ (h 0 ^ 2 + t * t) / 2) ((1 * h 1 + h 1 * 1) / 2) (h 1) :=
      (((hasDerivAt_id (h 1)).fun_mul (hasDerivAt_id (h 1))).const_add (h 0 ^ 2)).div_const 2
    rw [hd.deriv]
    ring

private lemma coordPartial_rotationalOUDriving_diag (h : Fin 2 → ℝ) (i : Fin 2) :
    coordPartial i (fun y ↦ rotationalOUDriving y i) h = 0 := by
  rw [coordPartial_eq_deriv_update]
  rcases i with ⟨_ | _ | k, hk⟩
  · have hfn : (fun t : ℝ ↦ rotationalOUDriving (Function.update h ⟨0, hk⟩ t) ⟨0, hk⟩) =
        fun _ ↦ -h 1 := by
      ext t; simp [rotationalOUDriving]
    rw [hfn, deriv_const]
  · have hfn : (fun t : ℝ ↦ rotationalOUDriving (Function.update h ⟨1, hk⟩ t) ⟨1, hk⟩) =
        fun _ ↦ h 0 := by
      ext t; simp [rotationalOUDriving]
    rw [hfn, deriv_const]
  · omega

/-- The irreversible rotational Ornstein–Uhlenbeck system satisfies `StationaryDivergenceCondition`
for every temperature $T$ and configuration $h \in \mathrm{Fin}\,2 \to \mathbb{R}$, with nonzero
driving force $g(1, 0) = (0, 1) \neq 0$. -/
theorem rotationalOU_stationaryDivergenceCondition (T : ℝ) (h : Fin 2 → ℝ) :
    StationaryDivergenceCondition rotationalOUQuasiPotential rotationalOUDriving T h := by
  rw [stationaryDivergenceCondition_iff, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [coordPartial_rotationalOUDriving_diag, coordPartial_rotationalOUDriving_diag]
  simp only [coordPartial_rotationalOUQuasiPotential, rotationalOUDriving]
  ring

/-- The Gibbs density $P_{\mathrm{st}}(h) = \exp(-(h_0^2 + h_1^2)/2)$ is an exact stationary
solution of the Fokker–Planck equation $\mathbb{W} P_{\mathrm{st}} = 0$ for the non-equilibrium
rotational Ornstein–Uhlenbeck system at $T = 1$, $Z = 1$. -/
theorem rotationalOU_fokkerPlanck_eq_zero (h : Fin 2 → ℝ) :
    fokkerPlanckOperator (langevinDrift rotationalOUQuasiPotential rotationalOUDriving)
      (isotropicDiffusionMatrix (Fin 2) 1)
      (gibbsDensity rotationalOUQuasiPotential 1 1) h = 0 := by
  refine (isotropicFokkerPlanck_gibbs_eq_zero_iff one_ne_zero one_ne_zero
    (fun y i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)).mpr
    (rotationalOU_stationaryDivergenceCondition 1 h)
  · rcases i with ⟨_ | _ | k, hk⟩
    · have hfn : (fun t : ℝ ↦ rotationalOUQuasiPotential (Function.update y ⟨0, hk⟩ t)) =
          fun t : ℝ ↦ (t * t + y 1 ^ 2) / 2 := by
        ext t; simp [rotationalOUQuasiPotential]; ring
      rw [hfn]; exact ((differentiableAt_id.fun_mul differentiableAt_id).add_const _).div_const 2
    · have hfn : (fun t : ℝ ↦ rotationalOUQuasiPotential (Function.update y ⟨1, hk⟩ t)) =
          fun t : ℝ ↦ (y 0 ^ 2 + t * t) / 2 := by
        ext t; simp [rotationalOUQuasiPotential]; ring
      rw [hfn]; exact ((differentiableAt_id.fun_mul differentiableAt_id).const_add _).div_const 2
    · omega
  · have hfn : (fun t : ℝ ↦ coordPartial i rotationalOUQuasiPotential (Function.update h i t)) =
        fun t : ℝ ↦ t := by
      ext t; rw [coordPartial_rotationalOUQuasiPotential, Function.update_self]
    rw [hfn]; exact differentiableAt_id
  · rcases i with ⟨_ | _ | k, hk⟩
    · have hfn : (fun t : ℝ ↦ rotationalOUDriving (Function.update h ⟨0, hk⟩ t) ⟨0, hk⟩) =
          fun _ ↦ -h 1 := by
        ext t; simp [rotationalOUDriving]
      rw [hfn]; exact differentiableAt_const _
    · have hfn : (fun t : ℝ ↦ rotationalOUDriving (Function.update h ⟨1, hk⟩ t) ⟨1, hk⟩) =
          fun _ ↦ h 0 := by
        ext t; simp [rotationalOUDriving]
      rw [hfn]; exact differentiableAt_const _
    · omega

end RotationalOUWitness

end Papers.arxiv_2101_08766
