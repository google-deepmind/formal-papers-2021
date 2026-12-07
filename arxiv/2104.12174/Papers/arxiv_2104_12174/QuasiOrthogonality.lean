module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Y. Tyukin, Alexander N. Gorban,
   Muhammad H. Alkhudaydi, Qinghua Zhou, "Demystification of Few-shot and One-shot Learning",
   arXiv:2104.12174 (v2), https://arxiv.org/abs/2104.12174, DOI:
   https://doi.org/10.1109/IJCNN52387.2021.9534395.. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2104_12174.PairwiseOrthogonality

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# High-Dimensional Pairwise Quasi-Orthogonality of Random Samples

Formalization of Lemma 1 and Remark 4 of Section III.B of `arXiv:2104.12174v2`: pairwise
quasi-orthogonality and spherical-shell concentration of $k$ i.i.d. random vectors drawn from a
bounded-density ball distribution `IsBoundedBallDensityMeasure` (in all three valid scaling
regimes and under both `Measure.pi` and `ProbabilityTheory.iIndepFun`), together with cosine
quasi-orthogonality bounds and asymptotic typicality for both fixed and exponentially growing
sample cardinality $k(n)$.

## Main declarations

- **Quasi-Orthogonality and Shell Concentration Bounds (`Measure.pi`)**:
  - `Papers.arxiv_2104_12174.measureReal_quasiOrthogonalEvent_ge_general`,
    `Papers.arxiv_2104_12174.measureReal_quasiOrthogonal_and_annulus_ge_general`: arbitrary-$v$
    bounds for $A_1$ and $A_1 \cap A_2$ with $\sqrt{v^2 - \delta^2}$.
  - `Papers.arxiv_2104_12174.measureReal_quasiOrthogonalEvent_ge_of_le_one`,
    `Papers.arxiv_2104_12174.measureReal_quasiOrthogonal_and_annulus_ge_of_le_one`: bounds for
    $A_1$ and $A_1 \cap A_2$ with $v \sqrt{1 - \delta^2}$ when $v \le 1$.
  - `Papers.arxiv_2104_12174.measureReal_quasiOrthogonalScaledEvent_ge`,
    `Papers.arxiv_2104_12174.measureReal_quasiOrthogonalScaled_and_annulus_ge`: homogeneously
    scaled bounds for $|\langle x_i - c, x_j - c \rangle| \le \delta v^2$ and arbitrary $v > 0$.
- **Random-Variable Formulations (`ProbabilityTheory.iIndepFun`)**:
  - `Papers.arxiv_2104_12174.measureReal_iIndepFun_quasiOrthogonalEvent_ge_of_le_one`,
    `Papers.arxiv_2104_12174.measureReal_iIndepFun_quasiOrthogonal_and_annulus_ge_of_le_one`,
    `Papers.arxiv_2104_12174.measureReal_iIndepFun_quasiOrthogonalEvent_ge_general`,
    `Papers.arxiv_2104_12174.measureReal_iIndepFun_quasiOrthogonal_and_annulus_ge_general`,
    `Papers.arxiv_2104_12174.measureReal_iIndepFun_quasiOrthogonalScaledEvent_ge`,
    `Papers.arxiv_2104_12174.measureReal_iIndepFun_quasiOrthogonalScaled_and_annulus_ge`:
    corresponding bounds for any `ProbabilityTheory.iIndepFun` family of random vectors.
- **Cosine Quasi-Orthogonality and Exponential Typicality (Remark 4)**:
  - `Papers.arxiv_2104_12174.abs_inner_div_norm_mul_norm_le`,
    `Papers.arxiv_2104_12174.abs_inner_div_norm_mul_norm_le_of_scaled`,
    `Papers.arxiv_2104_12174.measureReal_cosine_quasiOrthogonal_ge_of_le_one`,
    `Papers.arxiv_2104_12174.measureReal_cosine_quasiOrthogonal_ge_general`,
    `Papers.arxiv_2104_12174.measureReal_cosine_quasiOrthogonal_ge_of_scaled`,
    `Papers.arxiv_2104_12174.measureReal_iIndepFun_cosine_quasiOrthogonal_ge_of_le_one`:
    high-dimensional cosine bounds on $A_1 \cap A_2$.
  - `Papers.arxiv_2104_12174.tendsto_one_sub_orthogonalityErrorBound_one`,
    `Papers.arxiv_2104_12174.tendsto_one_sub_jointOrthogonalityErrorBound_one`,
    `Papers.arxiv_2104_12174.tendsto_one_sub_generalJointOrthogonalityErrorBound_one`,
    `Papers.arxiv_2104_12174.tendsto_one_sub_jointOrthogonalityErrorBound_exp_one`,
    `Papers.arxiv_2104_12174.tendsto_one_sub_generalJointOrthogonalityErrorBound_exp_one`,
    `Papers.arxiv_2104_12174.tendsto_one_sub_jointOrthogonalityErrorBound_floor_pow_one`:
    convergence of the quasi-orthogonality probability bounds to $1$ as $n \to \infty$ for fixed
    and exponentially growing $k(n)$.

## Source correspondence

- `geomtery_few_shot_learning_v2.tex` (`arXiv:2104.12174v2`):
  - Section III.B, Lemma 1 (`\label{lem:orthogonality}`, lines 319–450):
    `measureReal_quasiOrthogonalEvent_ge_of_le_one`,
    `measureReal_quasiOrthogonal_and_annulus_ge_of_le_one`,
    `measureReal_quasiOrthogonalEvent_ge_general`,
    `measureReal_quasiOrthogonal_and_annulus_ge_general`,
    `measureReal_quasiOrthogonalScaledEvent_ge`,
    `measureReal_quasiOrthogonalScaled_and_annulus_ge`, and `iIndepFun` variants.
  - Section III.B, Remark 4 (lines 452–460): `abs_inner_div_norm_mul_norm_le`,
    `abs_inner_div_norm_mul_norm_le_of_scaled`,
    `measureReal_cosine_quasiOrthogonal_ge_of_le_one`,
    `measureReal_cosine_quasiOrthogonal_ge_general`,
    `measureReal_cosine_quasiOrthogonal_ge_of_scaled`, and `tendsto_one_sub_*` asymptotics.

## Formalization Notes

- In the proof of Lemma 1, Eq. (13) (`\label{eq:lem:orthogonality:2}`,
  line 368) uses $v (1 - \delta^2)^{1/2}$ instead of $(v^2 - \delta^2)^{1/2}$. The stated bounds
  hold as written for $0 < v \le 1$, and for arbitrary $v > 0$ either with $(v^2 - \delta^2)^{1/2}$
  or under homogeneous scaling $|\langle x_i - c, x_j - c \rangle| \le \delta v^2$; for $v > 1$
  the unscaled formula is refuted in `Papers/arxiv_2104_12174/Counterexamples.lean`. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2104_12174

/-! ### 1. Quasi-Orthogonality and Shell Concentration Bounds (`Measure.pi`) -/

/-- Arbitrary-radius pairwise quasi-orthogonality lower bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` ($n > 0$, $\delta \ge 0$):
$$P^{\otimes k}(A_1) \ge 1 - C_{\mathrm{new}} \frac{k(k - 1)}{2}
\left[\rho (v^2 - \delta^2)^{1/2}\right]^n.$$ -/
theorem measureReal_quasiOrthogonalEvent_ge_general {n k : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - generalOrthogonalityErrorBound n k C_new v ρ δ ≤
      (Measure.pi fun _ : Fin k ↦ P).real (quasiOrthogonalEvent (k := k) c v δ) := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  let μ_k : Measure (Fin k → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin k ↦ P
  have hcompl : μ_k.real (quasiOrthogonalEvent (k := k) c v δ)ᶜ =
      1 - μ_k.real (quasiOrthogonalEvent (k := k) c v δ) := by
    rw [measureReal_compl (measurableSet_quasiOrthogonalEvent c v δ), probReal_univ]
  have hle := measureReal_compl_quasiOrthogonalEvent_le_general (k := k) hn hP hδ
  linarith

/-- Arbitrary-radius joint quasi-orthogonality and shell-concentration lower bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` ($n > 0$, $\delta \ge 0$, $\varepsilon \le 1$):
$$P^{\otimes k}(A_1 \cap A_2) \ge 1 - C_{\mathrm{new}} k [\rho v (1 - \varepsilon)]^n -
C_{\mathrm{new}} \frac{k(k - 1)}{2} \left[\rho (v^2 - \delta^2)^{1/2}\right]^n.$$ -/
theorem measureReal_quasiOrthogonal_and_annulus_ge_general {n k : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) :
    1 - generalJointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        (quasiOrthogonalEvent (k := k) c v δ ∩ annulusNormEvent (k := k) c v ε) := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  let μ_k : Measure (Fin k → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin k ↦ P
  let A₁ := quasiOrthogonalEvent (k := k) c v δ
  let A₂ := annulusNormEvent (k := k) c v ε
  have hmeas : MeasurableSet (A₁ ∩ A₂) :=
    (measurableSet_quasiOrthogonalEvent c v δ).inter (measurableSet_annulusNormEvent c v ε)
  have hcompl : μ_k.real (A₁ ∩ A₂)ᶜ = 1 - μ_k.real (A₁ ∩ A₂) := by
    rw [measureReal_compl hmeas, probReal_univ]
  have hunion : μ_k.real (A₁ ∩ A₂)ᶜ ≤ μ_k.real A₁ᶜ + μ_k.real A₂ᶜ := by
    rw [Set.compl_inter]
    exact measureReal_union_le A₁ᶜ A₂ᶜ
  have h1 := measureReal_compl_quasiOrthogonalEvent_le_general (k := k) hn hP hδ
  have h2 := measureReal_compl_annulusNormEvent_le (k := k) hn hP hε1
  rw [generalJointOrthogonalityErrorBound_def]
  linarith

/-- Pairwise quasi-orthogonality lower bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` with $v \le 1$ ($n > 0$, $\delta \ge 0$):
$$P^{\otimes k}(A_1) \ge 1 - C_{\mathrm{new}} \frac{k(k - 1)}{2}
\left[\rho v (1 - \delta^2)^{1/2}\right]^n.$$ -/
theorem measureReal_quasiOrthogonalEvent_ge_of_le_one {n k : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) (hv1 : v ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - orthogonalityErrorBound n k C_new v ρ δ ≤
      (Measure.pi fun _ : Fin k ↦ P).real (quasiOrthogonalEvent (k := k) c v δ) := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have h1 := measureReal_quasiOrthogonalEvent_ge_general (k := k) hn hP hδ
  have h2 := generalOrthogonalityErrorBound_le_of_le_one n k
    hP'.2.2.1.le hP'.2.1.le hv1 hP'.2.2.2.1.le δ
  linarith

/-- Joint quasi-orthogonality and shell-concentration lower bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` with $v \le 1$ ($n > 0$, $\delta \ge 0$,
$\varepsilon \le 1$):
$$P^{\otimes k}(A_1 \cap A_2) \ge 1 - C_{\mathrm{new}} k [\rho v (1 - \varepsilon)]^n -
C_{\mathrm{new}} \frac{k(k - 1)}{2} \left[\rho v (1 - \delta^2)^{1/2}\right]^n.$$ -/
theorem measureReal_quasiOrthogonal_and_annulus_ge_of_le_one {n k : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) (hv1 : v ≤ 1)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) :
    1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        (quasiOrthogonalEvent (k := k) c v δ ∩ annulusNormEvent (k := k) c v ε) := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have h1 := measureReal_quasiOrthogonal_and_annulus_ge_general (k := k) hn hP hδ hε1
  have h2 := generalJointOrthogonalityErrorBound_le_of_le_one n k
    hP'.2.2.1.le hP'.2.1.le hv1 hP'.2.2.2.1.le δ ε
  linarith

/-- Homogeneously scaled pairwise quasi-orthogonality lower bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` for arbitrary $v > 0$ ($n > 0$, $\delta \ge 0$):
$$P^{\otimes k}\left(\forall i \ne j,\ |\langle x_i - c, x_j - c \rangle| \le \delta v^2\right)
\ge 1 - C_{\mathrm{new}} \frac{k(k - 1)}{2} \left[\rho v (1 - \delta^2)^{1/2}\right]^n.$$ -/
theorem measureReal_quasiOrthogonalScaledEvent_ge {n k : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - orthogonalityErrorBound n k C_new v ρ δ ≤
      (Measure.pi fun _ : Fin k ↦ P).real (quasiOrthogonalScaledEvent (k := k) c v δ) := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hv0 : 0 ≤ v := hP'.2.1.le
  rw [quasiOrthogonalScaledEvent_eq_quasiOrthogonalEvent_mul,
    ← generalOrthogonalityErrorBound_mul_eq n k C_new hv0 ρ δ]
  exact measureReal_quasiOrthogonalEvent_ge_general hn hP (mul_nonneg hδ hv0)

/-- Homogeneously scaled joint quasi-orthogonality and shell-concentration lower bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` for arbitrary $v > 0$ ($n > 0$, $\delta \ge 0$,
$\varepsilon \le 1$):
$$P^{\otimes k}(A_{1,\mathrm{scaled}} \cap A_2) \ge
1 - C_{\mathrm{new}} k [\rho v (1 - \varepsilon)]^n -
C_{\mathrm{new}} \frac{k(k - 1)}{2} \left[\rho v (1 - \delta^2)^{1/2}\right]^n.$$ -/
theorem measureReal_quasiOrthogonalScaled_and_annulus_ge {n k : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) :
    1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        (quasiOrthogonalScaledEvent (k := k) c v δ ∩ annulusNormEvent (k := k) c v ε) := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hv0 : 0 ≤ v := hP'.2.1.le
  rw [quasiOrthogonalScaledEvent_eq_quasiOrthogonalEvent_mul,
    ← generalJointOrthogonalityErrorBound_mul_eq n k C_new hv0 ρ δ ε]
  exact measureReal_quasiOrthogonal_and_annulus_ge_general hn hP (mul_nonneg hδ hv0) hε1

/-! ### 2. Random-Variable Formulations via `ProbabilityTheory.iIndepFun` -/

/-- Random-variable formulation of `measureReal_quasiOrthogonalEvent_ge_of_le_one` for an
`iIndepFun` family `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` with common distribution `P`
satisfying `IsBoundedBallDensityMeasure P c v C_new ρ` ($v \le 1$). -/
theorem measureReal_iIndepFun_quasiOrthogonalEvent_ge_of_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n)
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) (hv1 : v ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - orthogonalityErrorBound n k C_new v ρ δ ≤
      μ.real {ω : Ω | (fun i ↦ X i ω) ∈ quasiOrthogonalEvent c v δ} := by
  rw [measureReal_iIndepFun_eq_pi hX_meas h_indep hX_law
    (measurableSet_quasiOrthogonalEvent c v δ)]
  exact measureReal_quasiOrthogonalEvent_ge_of_le_one hn hP hv1 hδ

/-- Random-variable formulation of `measureReal_quasiOrthogonal_and_annulus_ge_of_le_one` for an
`iIndepFun` family `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` with common distribution `P`
satisfying `IsBoundedBallDensityMeasure P c v C_new ρ` ($v \le 1$). -/
theorem measureReal_iIndepFun_quasiOrthogonal_and_annulus_ge_of_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n)
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) (hv1 : v ≤ 1)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) :
    1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      μ.real {ω : Ω |
        (fun i ↦ X i ω) ∈ quasiOrthogonalEvent c v δ ∩ annulusNormEvent c v ε} := by
  rw [measureReal_iIndepFun_eq_pi hX_meas h_indep hX_law
    ((measurableSet_quasiOrthogonalEvent c v δ).inter (measurableSet_annulusNormEvent c v ε))]
  exact measureReal_quasiOrthogonal_and_annulus_ge_of_le_one hn hP hv1 hδ hε1

/-- Random-variable formulation of `measureReal_quasiOrthogonalEvent_ge_general` for an
`iIndepFun` family `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` with common distribution `P`
satisfying `IsBoundedBallDensityMeasure P c v C_new ρ` (arbitrary $v > 0$). -/
theorem measureReal_iIndepFun_quasiOrthogonalEvent_ge_general
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n)
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - generalOrthogonalityErrorBound n k C_new v ρ δ ≤
      μ.real {ω : Ω | (fun i ↦ X i ω) ∈ quasiOrthogonalEvent c v δ} := by
  rw [measureReal_iIndepFun_eq_pi hX_meas h_indep hX_law
    (measurableSet_quasiOrthogonalEvent c v δ)]
  exact measureReal_quasiOrthogonalEvent_ge_general hn hP hδ

/-- Random-variable formulation of `measureReal_quasiOrthogonal_and_annulus_ge_general` for an
`iIndepFun` family `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` with common distribution `P`
satisfying `IsBoundedBallDensityMeasure P c v C_new ρ` (arbitrary $v > 0$). -/
theorem measureReal_iIndepFun_quasiOrthogonal_and_annulus_ge_general
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n)
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) :
    1 - generalJointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      μ.real {ω : Ω |
        (fun i ↦ X i ω) ∈ quasiOrthogonalEvent c v δ ∩ annulusNormEvent c v ε} := by
  rw [measureReal_iIndepFun_eq_pi hX_meas h_indep hX_law
    ((measurableSet_quasiOrthogonalEvent c v δ).inter (measurableSet_annulusNormEvent c v ε))]
  exact measureReal_quasiOrthogonal_and_annulus_ge_general hn hP hδ hε1

/-- Random-variable formulation of `measureReal_quasiOrthogonalScaledEvent_ge` for an
`iIndepFun` family `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` with common distribution `P`
satisfying `IsBoundedBallDensityMeasure P c v C_new ρ` (arbitrary $v > 0$). -/
theorem measureReal_iIndepFun_quasiOrthogonalScaledEvent_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n)
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - orthogonalityErrorBound n k C_new v ρ δ ≤
      μ.real {ω : Ω | (fun i ↦ X i ω) ∈ quasiOrthogonalScaledEvent c v δ} := by
  rw [measureReal_iIndepFun_eq_pi hX_meas h_indep hX_law
    (measurableSet_quasiOrthogonalScaledEvent c v δ)]
  exact measureReal_quasiOrthogonalScaledEvent_ge hn hP hδ

/-- Random-variable formulation of `measureReal_quasiOrthogonalScaled_and_annulus_ge` for an
`iIndepFun` family `X : Fin k → Ω → EuclideanSpace ℝ (Fin n)` with common distribution `P`
satisfying `IsBoundedBallDensityMeasure P c v C_new ρ` (arbitrary $v > 0$). -/
theorem measureReal_iIndepFun_quasiOrthogonalScaled_and_annulus_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n)
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) :
    1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      μ.real {ω : Ω |
        (fun i ↦ X i ω) ∈ quasiOrthogonalScaledEvent c v δ ∩ annulusNormEvent c v ε} := by
  rw [measureReal_iIndepFun_eq_pi hX_meas h_indep hX_law
    ((measurableSet_quasiOrthogonalScaledEvent c v δ).inter (measurableSet_annulusNormEvent c v ε))]
  exact measureReal_quasiOrthogonalScaled_and_annulus_ge hn hP hδ hε1

/-! ### 3. Cosine Quasi-Orthogonality and Exponential Typicality (Remark 4) -/

/-- On the joint event `quasiOrthogonalEvent c v δ ∩ annulusNormEvent c v ε` (with $v > 0$,
$\delta \ge 0$, and $\varepsilon < 1$), every distinct pair $i \ne j$ satisfies the cosine bound
$$\frac{|\langle x_i - c, x_j - c \rangle|}{\|x_i - c\| \|x_j - c\|} \le
\frac{\delta}{v (1 - \varepsilon)^2}.$$ -/
theorem abs_inner_div_norm_mul_norm_le {n k : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {v δ ε : ℝ}
    (hv : 0 < v) (hε : ε < 1)
    {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (h₁ : x ∈ quasiOrthogonalEvent c v δ)
    (h₂ : x ∈ annulusNormEvent c v ε)
    {i j : Fin k} (hij : i ≠ j) :
    |⟪x i - c, x j - c⟫| / (‖x i - c‖ * ‖x j - c‖) ≤ δ / (v * (1 - ε) ^ 2) := by
  rw [mem_quasiOrthogonalEvent_iff] at h₁
  rw [mem_annulusNormEvent_iff] at h₂
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  have hlow : 0 < (1 - ε) * v := mul_pos h1ε hv
  have hi_norm : (1 - ε) * v ≤ ‖x i - c‖ := h₂ i
  have hj_norm : (1 - ε) * v ≤ ‖x j - c‖ := h₂ j
  have hprod_le : ((1 - ε) * v) * ((1 - ε) * v) ≤ ‖x i - c‖ * ‖x j - c‖ :=
    mul_le_mul hi_norm hj_norm hlow.le (hlow.le.trans hi_norm)
  have hprod_pos : 0 < ((1 - ε) * v) * ((1 - ε) * v) := mul_pos hlow hlow
  have hinner : |⟪x i - c, x j - c⟫| ≤ δ * v := h₁ i j hij
  calc |⟪x i - c, x j - c⟫| / (‖x i - c‖ * ‖x j - c‖)
      ≤ |⟪x i - c, x j - c⟫| / (((1 - ε) * v) * ((1 - ε) * v)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hprod_pos hprod_le
    _ ≤ (δ * v) / (((1 - ε) * v) * ((1 - ε) * v)) :=
        div_le_div_of_nonneg_right hinner hprod_pos.le
    _ = δ / (v * (1 - ε) ^ 2) := by
        have hv_ne : v ≠ 0 := hv.ne'
        have h1ε_ne : 1 - ε ≠ 0 := h1ε.ne'
        field_simp [hv_ne, h1ε_ne]

/-- On the scaled joint event `quasiOrthogonalScaledEvent c v δ ∩ annulusNormEvent c v ε` (with
$v > 0$ and $\varepsilon < 1$), every distinct pair $i \ne j$ satisfies the scale-free cosine bound
$$\frac{|\langle x_i - c, x_j - c \rangle|}{\|x_i - c\| \|x_j - c\|} \le
\frac{\delta}{(1 - \varepsilon)^2}.$$ -/
theorem abs_inner_div_norm_mul_norm_le_of_scaled {n k : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {v δ ε : ℝ}
    (hv : 0 < v) (hε : ε < 1)
    {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (h₁ : x ∈ quasiOrthogonalScaledEvent c v δ)
    (h₂ : x ∈ annulusNormEvent c v ε)
    {i j : Fin k} (hij : i ≠ j) :
    |⟪x i - c, x j - c⟫| / (‖x i - c‖ * ‖x j - c‖) ≤ δ / (1 - ε) ^ 2 := by
  rw [quasiOrthogonalScaledEvent_eq_quasiOrthogonalEvent_mul] at h₁
  have h := abs_inner_div_norm_mul_norm_le hv hε h₁ h₂ hij
  have hv_ne : v ≠ 0 := hv.ne'
  have h1ε_ne : (1 - ε) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.mpr hε).ne'
  have hEq : δ * v / (v * (1 - ε) ^ 2) = δ / (1 - ε) ^ 2 := by
    field_simp [hv_ne, h1ε_ne]
  rwa [hEq] at h

/-- High-dimensional cosine quasi-orthogonality probability bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` with $v \le 1$ ($n > 0$, $\delta \ge 0$,
$\varepsilon < 1$). -/
theorem measureReal_cosine_quasiOrthogonal_ge_of_le_one {n k : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) (hv1 : v ≤ 1)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : ε < 1) :
    1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        {x : Fin k → EuclideanSpace ℝ (Fin n) |
          ∀ i j : Fin k, i ≠ j →
            |⟪x i - c, x j - c⟫| / (‖x i - c‖ * ‖x j - c‖) ≤ δ / (v * (1 - ε) ^ 2)} := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  refine (measureReal_quasiOrthogonal_and_annulus_ge_of_le_one hn hP hv1 hδ hε.le).trans ?_
  refine measureReal_mono ?_
  rintro x ⟨hx₁, hx₂⟩ i j hij
  exact abs_inner_div_norm_mul_norm_le hP'.2.1 hε hx₁ hx₂ hij

/-- High-dimensional cosine quasi-orthogonality probability bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` for arbitrary $v > 0$ ($n > 0$, $\delta \ge 0$,
$\varepsilon < 1$). -/
theorem measureReal_cosine_quasiOrthogonal_ge_general {n k : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : ε < 1) :
    1 - generalJointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        {x : Fin k → EuclideanSpace ℝ (Fin n) |
          ∀ i j : Fin k, i ≠ j →
            |⟪x i - c, x j - c⟫| / (‖x i - c‖ * ‖x j - c‖) ≤ δ / (v * (1 - ε) ^ 2)} := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  refine (measureReal_quasiOrthogonal_and_annulus_ge_general hn hP hδ hε.le).trans ?_
  refine measureReal_mono ?_
  rintro x ⟨hx₁, hx₂⟩ i j hij
  exact abs_inner_div_norm_mul_norm_le hP'.2.1 hε hx₁ hx₂ hij

/-- Scale-free high-dimensional cosine quasi-orthogonality probability bound under
`IsBoundedBallDensityMeasure P c v C_new ρ` for arbitrary $v > 0$ ($n > 0$, $\delta \ge 0$,
$\varepsilon < 1$). -/
theorem measureReal_cosine_quasiOrthogonal_ge_of_scaled {n k : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : ε < 1) :
    1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      (Measure.pi fun _ : Fin k ↦ P).real
        {x : Fin k → EuclideanSpace ℝ (Fin n) |
          ∀ i j : Fin k, i ≠ j →
            |⟪x i - c, x j - c⟫| / (‖x i - c‖ * ‖x j - c‖) ≤ δ / (1 - ε) ^ 2} := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  refine (measureReal_quasiOrthogonalScaled_and_annulus_ge hn hP hδ hε.le).trans ?_
  refine measureReal_mono ?_
  rintro x ⟨hx₁, hx₂⟩ i j hij
  exact abs_inner_div_norm_mul_norm_le_of_scaled hP'.2.1 hε hx₁ hx₂ hij

/-- Random-variable formulation of `measureReal_cosine_quasiOrthogonal_ge_of_le_one` for an
`iIndepFun` family (`v ≤ 1`). -/
theorem measureReal_iIndepFun_cosine_quasiOrthogonal_ge_of_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n)
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hX_law : ∀ i, μ.map (X i) = P)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C_new ρ) (hv1 : v ≤ 1)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : ε < 1) :
    1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε ≤
      μ.real {ω : Ω |
        ∀ i j : Fin k, i ≠ j →
          |⟪X i ω - c, X j ω - c⟫| / (‖X i ω - c‖ * ‖X j ω - c‖) ≤ δ / (v * (1 - ε) ^ 2)} := by
  refine (measureReal_iIndepFun_quasiOrthogonal_and_annulus_ge_of_le_one hn hX_meas h_indep hX_law
    hP hv1 hδ hε.le).trans ?_
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  refine measureReal_mono ?_
  rintro ω ⟨h₁, h₂⟩ i j hij
  exact abs_inner_div_norm_mul_norm_le hP'.2.1 hε h₁ h₂ hij

/-- Fixed-$k$ asymptotic convergence in Remark 4: when $0 \le \rho v (1 - \delta^2)^{1/2} < 1$,
$1 - R_\delta(n, k, v, \rho, \delta) \to 1$ as $n \to \infty$. -/
theorem tendsto_one_sub_orthogonalityErrorBound_one (k : ℕ) (C_new v ρ δ : ℝ)
    (h0 : 0 ≤ ρ * v * Real.sqrt (1 - δ ^ 2))
    (hlt : ρ * v * Real.sqrt (1 - δ ^ 2) < 1) :
    Tendsto (fun n : ℕ ↦ 1 - orthogonalityErrorBound n k C_new v ρ δ) atTop (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ ↦ (ρ * v * Real.sqrt (1 - δ ^ 2)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt
  have hmul : Tendsto (fun n : ℕ ↦
      (C_new * ((k : ℝ) * ((k : ℝ) - 1) / 2)) * (ρ * v * Real.sqrt (1 - δ ^ 2)) ^ n)
      atTop (𝓝 0) := by
    simpa using hpow.const_mul (C_new * ((k : ℝ) * ((k : ℝ) - 1) / 2))
  have hsub : Tendsto (fun n : ℕ ↦ 1 - orthogonalityErrorBound n k C_new v ρ δ)
      atTop (𝓝 (1 - 0)) := by
    simpa [orthogonalityErrorBound_def] using tendsto_const_nhds.sub hmul
  simpa using hsub

/-- Fixed-$k$ joint asymptotic convergence in Remark 4: when $0 \le \rho v (1 - \varepsilon) < 1$
and $0 \le \rho v (1 - \delta^2)^{1/2} < 1$,
$1 - R_{\varepsilon, \delta}(n, k, v, \rho, \delta, \varepsilon) \to 1$ as $n \to \infty$. -/
theorem tendsto_one_sub_jointOrthogonalityErrorBound_one (k : ℕ) (C_new v ρ δ ε : ℝ)
    (h0_ann : 0 ≤ ρ * v * (1 - ε)) (hlt_ann : ρ * v * (1 - ε) < 1)
    (h0_orth : 0 ≤ ρ * v * Real.sqrt (1 - δ ^ 2))
    (hlt_orth : ρ * v * Real.sqrt (1 - δ ^ 2) < 1) :
    Tendsto (fun n : ℕ ↦ 1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ C_new * (k : ℝ) * (ρ * v * (1 - ε)) ^ n) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_pow_atTop_nhds_zero_of_lt_one h0_ann hlt_ann).const_mul
      (C_new * (k : ℝ))
  have h2 : Tendsto (fun n : ℕ ↦ orthogonalityErrorBound n k C_new v ρ δ) atTop (𝓝 0) := by
    simpa [orthogonalityErrorBound_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0_orth hlt_orth).const_mul
        (C_new * ((k : ℝ) * ((k : ℝ) - 1) / 2))
  have hsub : Tendsto (fun n : ℕ ↦ 1 - jointOrthogonalityErrorBound n k C_new v ρ δ ε)
      atTop (𝓝 (1 - (0 + 0))) := by
    simpa [jointOrthogonalityErrorBound_def] using tendsto_const_nhds.sub (h1.add h2)
  simpa using hsub

/-- Fixed-$k$ arbitrary-radius asymptotic convergence: when $0 \le \rho v (1 - \varepsilon) < 1$ and
$0 \le \rho (v^2 - \delta^2)^{1/2} < 1$,
$1 - R_{\varepsilon, \delta, \mathrm{gen}}(n, k, v, \rho, \delta, \varepsilon) \to 1$ as
$n \to \infty$. -/
theorem tendsto_one_sub_generalJointOrthogonalityErrorBound_one (k : ℕ) (C_new v ρ δ ε : ℝ)
    (h0_ann : 0 ≤ ρ * v * (1 - ε)) (hlt_ann : ρ * v * (1 - ε) < 1)
    (h0_orth : 0 ≤ ρ * Real.sqrt (v ^ 2 - δ ^ 2))
    (hlt_orth : ρ * Real.sqrt (v ^ 2 - δ ^ 2) < 1) :
    Tendsto (fun n : ℕ ↦ 1 - generalJointOrthogonalityErrorBound n k C_new v ρ δ ε)
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ C_new * (k : ℝ) * (ρ * v * (1 - ε)) ^ n) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_pow_atTop_nhds_zero_of_lt_one h0_ann hlt_ann).const_mul
      (C_new * (k : ℝ))
  have h2 : Tendsto (fun n : ℕ ↦ generalOrthogonalityErrorBound n k C_new v ρ δ) atTop (𝓝 0) := by
    simpa [generalOrthogonalityErrorBound_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0_orth hlt_orth).const_mul
        (C_new * ((k : ℝ) * ((k : ℝ) - 1) / 2))
  have hsub : Tendsto (fun n : ℕ ↦ 1 - generalJointOrthogonalityErrorBound n k C_new v ρ δ ε)
      atTop (𝓝 (1 - (0 + 0))) := by
    simpa [generalJointOrthogonalityErrorBound_def] using tendsto_const_nhds.sub (h1.add h2)
  simpa using hsub

/-- Helper for non-negativity of `(k : ℝ) * ((k : ℝ) - 1) / 2`. -/
private lemma mul_sub_one_div_two_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  rcases k with _ | k
  · norm_num
  · push_cast
    ring_nf
    positivity

/-- Exponential-cardinality typicality (Remark 4): if the sample size $k(n)$ grows at most
exponentially as $k(n) \le K b^n$ ($b \ge 0$) with $b \cdot \rho v (1 - \varepsilon) < 1$ and
$b^2 \cdot \rho v (1 - \delta^2)^{1/2} < 1$, then
$1 - R_{\varepsilon, \delta}(n, k(n), v, \rho, \delta, \varepsilon) \to 1$ as $n \to \infty$. -/
theorem tendsto_one_sub_jointOrthogonalityErrorBound_exp_one (k : ℕ → ℕ)
    (C_new v ρ δ ε K b : ℝ) (hC : 0 ≤ C_new) (hb : 0 ≤ b)
    (hk : ∀ᶠ n in atTop, (k n : ℝ) ≤ K * b ^ n)
    (h0_ann : 0 ≤ ρ * v * (1 - ε)) (hlt_ann : b * (ρ * v * (1 - ε)) < 1)
    (h0_orth : 0 ≤ ρ * v * Real.sqrt (1 - δ ^ 2))
    (hlt_orth : b ^ 2 * (ρ * v * Real.sqrt (1 - δ ^ 2)) < 1) :
    Tendsto (fun n : ℕ ↦ 1 - jointOrthogonalityErrorBound n (k n) C_new v ρ δ ε)
      atTop (𝓝 1) := by
  let a₁ := ρ * v * (1 - ε)
  let a₂ := ρ * v * Real.sqrt (1 - δ ^ 2)
  let upper : ℕ → ℝ := fun n ↦ C_new * K * (b * a₁) ^ n + (C_new * K ^ 2 / 2) * (b ^ 2 * a₂) ^ n
  have hupper_tend : Tendsto upper atTop (𝓝 0) := by
    have ht₁ : Tendsto (fun n : ℕ ↦ C_new * K * (b * a₁) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hb h0_ann) hlt_ann).const_mul
        (C_new * K)
    have ht₂ : Tendsto (fun n : ℕ ↦ (C_new * K ^ 2 / 2) * (b ^ 2 * a₂) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (mul_nonneg (sq_nonneg b) h0_orth) hlt_orth).const_mul (C_new * K ^ 2 / 2)
    simpa [upper] using ht₁.add ht₂
  have hzero_le : ∀ᶠ n in atTop, 0 ≤ jointOrthogonalityErrorBound n (k n) C_new v ρ δ ε := by
    filter_upwards with n
    rw [jointOrthogonalityErrorBound_def, orthogonalityErrorBound_def]
    have hkn : 0 ≤ (k n : ℝ) * ((k n : ℝ) - 1) / 2 := mul_sub_one_div_two_nonneg (k n)
    positivity
  have hle_upper : ∀ᶠ n in atTop, jointOrthogonalityErrorBound n (k n) C_new v ρ δ ε ≤ upper n := by
    filter_upwards [hk] with n hkn
    rw [jointOrthogonalityErrorBound_def, orthogonalityErrorBound_def]
    have hk_le : (k n : ℝ) * ((k n : ℝ) - 1) / 2 ≤ (K * b ^ n) ^ 2 / 2 := by
      have hk0 : (0 : ℝ) ≤ k n := Nat.cast_nonneg _
      nlinarith
    have hterm1 : C_new * (k n : ℝ) * a₁ ^ n ≤ C_new * K * (b * a₁) ^ n := by
      have hpow1 : (b * a₁) ^ n = b ^ n * a₁ ^ n := mul_pow b a₁ n
      calc C_new * (k n : ℝ) * a₁ ^ n
          ≤ C_new * (K * b ^ n) * a₁ ^ n := by gcongr
        _ = C_new * K * (b ^ n * a₁ ^ n) := by ring
        _ = C_new * K * (b * a₁) ^ n := by rw [← hpow1]
    have hterm2 : C_new * ((k n : ℝ) * ((k n : ℝ) - 1) / 2) * a₂ ^ n ≤
        (C_new * K ^ 2 / 2) * (b ^ 2 * a₂) ^ n := by
      have hpow2 : (b ^ 2 * a₂) ^ n = (b ^ n) ^ 2 * a₂ ^ n := by
        rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
      calc C_new * ((k n : ℝ) * ((k n : ℝ) - 1) / 2) * a₂ ^ n
          ≤ C_new * ((K * b ^ n) ^ 2 / 2) * a₂ ^ n := by gcongr
        _ = (C_new * K ^ 2 / 2) * ((b ^ n) ^ 2 * a₂ ^ n) := by ring
        _ = (C_new * K ^ 2 / 2) * (b ^ 2 * a₂) ^ n := by rw [← hpow2]
    exact add_le_add hterm1 hterm2
  have herr_tend : Tendsto (fun n : ℕ ↦ jointOrthogonalityErrorBound n (k n) C_new v ρ δ ε)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend hzero_le hle_upper
  have hsub : Tendsto (fun n : ℕ ↦ 1 - jointOrthogonalityErrorBound n (k n) C_new v ρ δ ε)
      atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub herr_tend
  simpa using hsub

/-- Arbitrary-radius exponential-cardinality typicality (Remark 4): if $k(n) \le K b^n$
($b \ge 0$) with $b \cdot \rho v (1 - \varepsilon) < 1$ and
$b^2 \cdot \rho (v^2 - \delta^2)^{1/2} < 1$, then
$1 - R_{\varepsilon, \delta, \mathrm{gen}}(n, k(n), v, \rho, \delta, \varepsilon) \to 1$ as
$n \to \infty$. -/
theorem tendsto_one_sub_generalJointOrthogonalityErrorBound_exp_one (k : ℕ → ℕ)
    (C_new v ρ δ ε K b : ℝ) (hC : 0 ≤ C_new) (hb : 0 ≤ b)
    (hk : ∀ᶠ n in atTop, (k n : ℝ) ≤ K * b ^ n)
    (h0_ann : 0 ≤ ρ * v * (1 - ε)) (hlt_ann : b * (ρ * v * (1 - ε)) < 1)
    (h0_orth : 0 ≤ ρ * Real.sqrt (v ^ 2 - δ ^ 2))
    (hlt_orth : b ^ 2 * (ρ * Real.sqrt (v ^ 2 - δ ^ 2)) < 1) :
    Tendsto (fun n : ℕ ↦ 1 - generalJointOrthogonalityErrorBound n (k n) C_new v ρ δ ε)
      atTop (𝓝 1) := by
  let a₁ := ρ * v * (1 - ε)
  let a₂ := ρ * Real.sqrt (v ^ 2 - δ ^ 2)
  let upper : ℕ → ℝ := fun n ↦ C_new * K * (b * a₁) ^ n + (C_new * K ^ 2 / 2) * (b ^ 2 * a₂) ^ n
  have hupper_tend : Tendsto upper atTop (𝓝 0) := by
    have ht₁ : Tendsto (fun n : ℕ ↦ C_new * K * (b * a₁) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hb h0_ann) hlt_ann).const_mul
        (C_new * K)
    have ht₂ : Tendsto (fun n : ℕ ↦ (C_new * K ^ 2 / 2) * (b ^ 2 * a₂) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (mul_nonneg (sq_nonneg b) h0_orth) hlt_orth).const_mul (C_new * K ^ 2 / 2)
    simpa [upper] using ht₁.add ht₂
  have hzero_le :
      ∀ᶠ n in atTop, 0 ≤ generalJointOrthogonalityErrorBound n (k n) C_new v ρ δ ε := by
    filter_upwards with n
    rw [generalJointOrthogonalityErrorBound_def, generalOrthogonalityErrorBound_def]
    have hkn : 0 ≤ (k n : ℝ) * ((k n : ℝ) - 1) / 2 := mul_sub_one_div_two_nonneg (k n)
    positivity
  have hle_upper :
      ∀ᶠ n in atTop, generalJointOrthogonalityErrorBound n (k n) C_new v ρ δ ε ≤ upper n := by
    filter_upwards [hk] with n hkn
    rw [generalJointOrthogonalityErrorBound_def, generalOrthogonalityErrorBound_def]
    have hk_le : (k n : ℝ) * ((k n : ℝ) - 1) / 2 ≤ (K * b ^ n) ^ 2 / 2 := by
      have hk0 : (0 : ℝ) ≤ k n := Nat.cast_nonneg _
      nlinarith
    have hterm1 : C_new * (k n : ℝ) * a₁ ^ n ≤ C_new * K * (b * a₁) ^ n := by
      have hpow1 : (b * a₁) ^ n = b ^ n * a₁ ^ n := mul_pow b a₁ n
      calc C_new * (k n : ℝ) * a₁ ^ n
          ≤ C_new * (K * b ^ n) * a₁ ^ n := by gcongr
        _ = C_new * K * (b ^ n * a₁ ^ n) := by ring
        _ = C_new * K * (b * a₁) ^ n := by rw [← hpow1]
    have hterm2 : C_new * ((k n : ℝ) * ((k n : ℝ) - 1) / 2) * a₂ ^ n ≤
        (C_new * K ^ 2 / 2) * (b ^ 2 * a₂) ^ n := by
      have hpow2 : (b ^ 2 * a₂) ^ n = (b ^ n) ^ 2 * a₂ ^ n := by
        rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
      calc C_new * ((k n : ℝ) * ((k n : ℝ) - 1) / 2) * a₂ ^ n
          ≤ C_new * ((K * b ^ n) ^ 2 / 2) * a₂ ^ n := by gcongr
        _ = (C_new * K ^ 2 / 2) * ((b ^ n) ^ 2 * a₂ ^ n) := by ring
        _ = (C_new * K ^ 2 / 2) * (b ^ 2 * a₂) ^ n := by rw [← hpow2]
    exact add_le_add hterm1 hterm2
  have herr_tend : Tendsto
      (fun n : ℕ ↦ generalJointOrthogonalityErrorBound n (k n) C_new v ρ δ ε) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend hzero_le hle_upper
  have hsub : Tendsto
      (fun n : ℕ ↦ 1 - generalJointOrthogonalityErrorBound n (k n) C_new v ρ δ ε)
      atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub herr_tend
  simpa using hsub

/-- Concrete exponential-cardinality specialization ($k(n) = \lfloor b^n \rfloor$ for $b > 1$):
for $b \cdot \rho v (1 - \varepsilon) < 1$ and $b^2 \cdot \rho v (1 - \delta^2)^{1/2} < 1$,
exponentially large samples remain quasi-orthogonal with probability tending to $1$ as
$n \to \infty$. -/
theorem tendsto_one_sub_jointOrthogonalityErrorBound_floor_pow_one
    (C_new v ρ δ ε b : ℝ) (hC : 0 ≤ C_new) (hb : 1 < b)
    (h0_ann : 0 ≤ ρ * v * (1 - ε)) (hlt_ann : b * (ρ * v * (1 - ε)) < 1)
    (h0_orth : 0 ≤ ρ * v * Real.sqrt (1 - δ ^ 2))
    (hlt_orth : b ^ 2 * (ρ * v * Real.sqrt (1 - δ ^ 2)) < 1) :
    Tendsto (fun n : ℕ ↦ 1 - jointOrthogonalityErrorBound n (Nat.floor (b ^ n)) C_new v ρ δ ε)
      atTop (𝓝 1) := by
  refine tendsto_one_sub_jointOrthogonalityErrorBound_exp_one (fun n ↦ Nat.floor (b ^ n))
    C_new v ρ δ ε 1 b hC (by linarith) ?_ h0_ann hlt_ann h0_orth hlt_orth
  filter_upwards with n
  rw [one_mul]
  exact Nat.floor_le (pow_nonneg (by linarith) n)

end Papers.arxiv_2104_12174
