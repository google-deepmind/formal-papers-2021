module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Control theory approach to
continuous-time finite state mean field games", arXiv:2103.07493 (v2),
https://arxiv.org/abs/2103.07493. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_07493.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2103_07493.WellPosedness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# Multivalued Classical Master Equation and Smooth Value Function Calculus

Simplex measure derivatives, intrinsic $C^1$ regularity on `[0, T] × Σ^d` without interiority or
ambient extensions, the classical optimal Kolmogorov drift multifunction `𝒪(t, m, φ)`, derivation
of the multivalued master equation from a smooth unrelaxed value function, Danskin Fréchet
differentiability of the Hamiltonian under unique pre-Hamiltonian maximizers, specialization to
the single-valued master equation, and a closed-form two-state benchmark.

## Main declarations

* `Papers.arxiv_2103_07493.HasSimplexMeasureDerivAt`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex`,
  `Papers.arxiv_2103_07493.ContDiff.isC1OnTimeSimplex`, `Papers.arxiv_2103_07493.timeDeriv`,
  `Papers.arxiv_2103_07493.simplexMeasureDeriv`.
* `Papers.arxiv_2103_07493.HasSimplexMeasureDerivAt.vecMul_eq_of_sum_eq_zero`,
  `Papers.arxiv_2103_07493.HasSimplexMeasureDerivAt.vecMul_eq_of_mem_simplexTangent`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex.continuousOn`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex.exists_lipschitzOnWith`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex.fderivWithin_time`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex.hasDerivWithinAt_timeDeriv`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex.continuousOn_timeDeriv`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex.fderivWithin_measure_of_sum_eq_zero`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex.hasSimplexMeasureDerivAt`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex.continuousOn_simplexMeasureDeriv`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex.absolutelyContinuousOnInterval_comp`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex.hasDerivAt_comp_of_hasSimplexMeasureDerivAt`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex.hasDerivAt_comp`,
  `Papers.arxiv_2103_07493.IsC1OnTimeSimplex.ae_hasDerivAt_comp`.
* `Papers.arxiv_2103_07493.MeanFieldGame.optimalDriftSet`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.sum_eq_zero_of_mem_optimalDriftSet`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.mem_simplexTangent_of_mem_optimalDriftSet`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.optimalDriftSet_nonempty`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isCompact_optimalDriftSet`.
*
  `Papers.arxiv_2103_07493.
  MeanFieldGame.IsRegular.master_inclusion_simplexDeriv_of_unrelaxed_value`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.classical_master_inclusion_of_unrelaxed_value`.
* `Papers.arxiv_2103_07493.MeanFieldGame.hamiltonianJacobian`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.hasFDerivAt_hamiltonianCoord_of_unique_argmax`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.hasFDerivAt_hamiltonian_of_unique_argmax`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.hamiltonianJacobian_eq_of_unique_argmax`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.optimalDriftSet_eq_singleton_of_unique_argmax`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.classical_master_eq_of_unique_argmax`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.classical_master_eq_of_existsUnique_argmax`.
* `Papers.arxiv_2103_07493.twoStateMasterMFG`,
  `Papers.arxiv_2103_07493.isRegular_twoStateMasterMFG`,
  `Papers.arxiv_2103_07493.twoStateMasterValue`,
  `Papers.arxiv_2103_07493.isC1OnTimeSimplex_twoStateMasterValue`,
  `Papers.arxiv_2103_07493.exists_unrelaxedMFGSolution_twoStateMasterMFG`,
  `Papers.arxiv_2103_07493.classical_master_eq_twoStateMasterMFG`.

## Source correspondence

`averboukh_finite_mfg_b.tex`, Section ``
(lines 81–113):
* Measure derivative (``, line 85) and $C^1$ calculus on
  `[0, T] × Σ^d`: `HasSimplexMeasureDerivAt`, `IsC1OnTimeSimplex`, `timeDeriv`,
  `simplexMeasureDeriv`.
* Classical optimal drift multifunction `𝒪(t, m, φ)` (lines 88–89):
  `MeanFieldGame.optimalDriftSet`.
* Multivalued master equation for a $C^1$ value function (``,
  ``, ``, lines 92–105):
  `MeanFieldGame.IsRegular.master_inclusion_simplexDeriv_of_unrelaxed_value`,
  `MeanFieldGame.IsRegular.classical_master_inclusion_of_unrelaxed_value`.
* Unique maximizer, Danskin differentiability of `H` in `φ`, and single-valued master equation
  (lines 107–111): `MeanFieldGame.hamiltonianJacobian`,
  `MeanFieldGame.IsRegular.hasFDerivAt_hamiltonianCoord_of_unique_argmax`,
  `MeanFieldGame.IsRegular.hasFDerivAt_hamiltonian_of_unique_argmax`,
  `MeanFieldGame.IsRegular.hamiltonianJacobian_eq_of_unique_argmax`,
  `MeanFieldGame.IsRegular.optimalDriftSet_eq_singleton_of_unique_argmax`,
  `MeanFieldGame.IsRegular.classical_master_eq_of_unique_argmax`,
  `MeanFieldGame.IsRegular.classical_master_eq_of_existsUnique_argmax`.

## Formalization Notes

* On line 89, the set comprehension defining `𝒪(t, m, φ)` for fixed `(t, m, φ)` writes `φ_j(t)`
  and `m(t)` in place of `φ_j` and `m`.
* In `` (line 96) and the single-valued specialization on line 111, the
  Hamiltonian time argument is printed as `t` (`H(t, μ, Φ(s, μ))`) rather than `s`
  (`H(s, μ, Φ(s, μ))`), whereas the proof on line 104 evaluates `t = s` and `m(t) = μ`.
* On lines 108–109, the uniqueness hypothesis writes equality of the pre-Hamiltonian at `u_i` and
  `ū_i` to express uniqueness of `ū_i ∈ U` attaining `H_i(t, m, φ)` (cf. line 82); on line 111,
  the single-valued master equation omits the left row-vector factor `μ` before
  `(∂H/∂φ)(∂Φ/∂μ)` (multiplying the `d × d` Jacobian `∂H/∂φ` on the left by `μ` matches
  `𝒪(s, μ, Φ(s, μ)) = {μ 𝒬(s, μ, ū)}`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2103_07493

/-! ### 1. Simplex measure derivative and intrinsic $C^1$ calculus on `[0, T] × Σ^d` -/

section SimplexCalculus

/-- Simplex measure derivative `D` of `Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`
at `(s, μ)`: as `μ' → μ` within `Convex.probSimplex (Fin d)`,
`Φ(s, μ') - Φ(s, μ) = (μ' - μ) D + o(‖μ' - μ‖)`. -/
def HasSimplexMeasureDerivAt {d : ℕ}
    (Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) (μ : EuclideanSpace ℝ (Fin d)) (D : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (fun μ' ↦ Φ (s, μ') - Φ (s, μ) - WithLp.toLp 2 ((WithLp.ofLp (μ' - μ)) ᵥ* D))
    =o[𝓝[Convex.probSimplex (Fin d)] μ] (fun μ' ↦ μ' - μ)

/-- Definitional expansion of `HasSimplexMeasureDerivAt`. -/
theorem hasSimplexMeasureDerivAt_def {d : ℕ}
    (Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) (μ : EuclideanSpace ℝ (Fin d)) (D : Matrix (Fin d) (Fin d) ℝ) :
    HasSimplexMeasureDerivAt Φ s μ D =
      ((fun μ' ↦ Φ (s, μ') - Φ (s, μ) - WithLp.toLp 2 ((WithLp.ofLp (μ' - μ)) ᵥ* D))
        =o[𝓝[Convex.probSimplex (Fin d)] μ] (fun μ' ↦ μ' - μ)) := rfl

@[simp, grind =]
theorem hasSimplexMeasureDerivAt_iff {d : ℕ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ} {μ : EuclideanSpace ℝ (Fin d)} {D : Matrix (Fin d) (Fin d) ℝ} :
    HasSimplexMeasureDerivAt Φ s μ D ↔
      (fun μ' ↦ Φ (s, μ') - Φ (s, μ) - WithLp.toLp 2 ((WithLp.ofLp (μ' - μ)) ᵥ* D))
        =o[𝓝[Convex.probSimplex (Fin d)] μ] (fun μ' ↦ μ' - μ) := Iff.rfl

/-- Intrinsic continuous differentiability of `Φ` on `Icc 0 T ×ˢ Convex.probSimplex (Fin d)`:
there exists a continuous family `L` of continuous linear maps on `[0, T] × Σ^d` providing relative
Fréchet derivatives `HasFDerivWithinAt Φ (L p) (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) p` at every
point `p ∈ [0, T] × Σ^d`. -/
def IsC1OnTimeSimplex {d : ℕ} (T : ℝ)
    (Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ L : ℝ × EuclideanSpace ℝ (Fin d) →
      (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d),
    ContinuousOn L (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) ∧
    ∀ p ∈ Icc 0 T ×ˢ Convex.probSimplex (Fin d),
      HasFDerivWithinAt Φ (L p) (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) p

/-- Definitional expansion of `IsC1OnTimeSimplex`. -/
theorem isC1OnTimeSimplex_def {d : ℕ} (T : ℝ)
    (Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsC1OnTimeSimplex T Φ =
      ∃ L : ℝ × EuclideanSpace ℝ (Fin d) →
          (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d),
        ContinuousOn L (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) ∧
        ∀ p ∈ Icc 0 T ×ˢ Convex.probSimplex (Fin d),
          HasFDerivWithinAt Φ (L p) (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) p := rfl

@[simp, grind =]
theorem isC1OnTimeSimplex_iff {d : ℕ} {T : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsC1OnTimeSimplex T Φ ↔
      ∃ L : ℝ × EuclideanSpace ℝ (Fin d) →
          (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d),
        ContinuousOn L (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) ∧
        ∀ p ∈ Icc 0 T ×ˢ Convex.probSimplex (Fin d),
          HasFDerivWithinAt Φ (L p) (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) p := Iff.rfl

/-- Any ambiently $C^1$ map `Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` restricts
to an intrinsically $C^1$ map on `Icc 0 T ×ˢ Convex.probSimplex (Fin d)`. -/
theorem ContDiff.isC1OnTimeSimplex {d : ℕ} {T : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    IsC1OnTimeSimplex T Φ :=
  ⟨fderiv ℝ Φ, (hΦ.continuous_fderiv one_ne_zero).continuousOn,
    fun p _ ↦ (hΦ.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt⟩

/-- Intrinsic partial time derivative `(∂Φ/∂s)(s, μ)` within `Icc 0 T`. -/
def timeDeriv {d : ℕ} (T : ℝ) (Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) (μ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  derivWithin (fun τ ↦ Φ (τ, μ)) (Icc 0 T) s

/-- Definitional expansion of `timeDeriv`. -/
theorem timeDeriv_def {d : ℕ} (T : ℝ) (Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    timeDeriv T Φ s μ = derivWithin (fun τ ↦ Φ (τ, μ)) (Icc 0 T) s := rfl

@[simp, grind =]
theorem timeDeriv_apply {d : ℕ} (T : ℝ)
    (Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) (μ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    timeDeriv T Φ s μ i = (derivWithin (fun τ ↦ Φ (τ, μ)) (Icc 0 T) s) i := rfl

/-- Canonical intrinsic measure-derivative matrix `simplexMeasureDeriv Φ s μ` on `[0, T] × Σ^d`,
whose `(i, k)` entry is the right derivative at `θ = 0` along the simplex segment
`θ ↦ (1 - θ) • μ + θ • e_i` within `[0, 1]`. -/
def simplexMeasureDeriv {d : ℕ} (Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) (μ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k ↦
    derivWithin (fun θ : ℝ ↦ Φ (s, (1 - θ) • μ + θ • EuclideanSpace.single i 1) k)
      (Icc (0 : ℝ) 1) 0

/-- Definitional expansion of `simplexMeasureDeriv`. -/
theorem simplexMeasureDeriv_def {d : ℕ}
    (Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    simplexMeasureDeriv Φ s μ =
      Matrix.of fun i k ↦
        derivWithin (fun θ : ℝ ↦ Φ (s, (1 - θ) • μ + θ • EuclideanSpace.single i 1) k)
          (Icc (0 : ℝ) 1) 0 := rfl

@[simp, grind =]
theorem simplexMeasureDeriv_apply {d : ℕ}
    (Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) (μ : EuclideanSpace ℝ (Fin d)) (i k : Fin d) :
    simplexMeasureDeriv Φ s μ i k =
      derivWithin (fun θ : ℝ ↦ Φ (s, (1 - θ) • μ + θ • EuclideanSpace.single i 1) k)
        (Icc (0 : ℝ) 1) 0 := rfl

private lemma single_mem_probSimplex {d : ℕ} (i : Fin d) :
    EuclideanSpace.single i (1 : ℝ) ∈ Convex.probSimplex (Fin d) := by
  refine Convex.mem_probSimplex_iff.mpr ⟨fun j ↦ ?_, ?_⟩
  · rw [PiLp.single_apply]; split_ifs <;> norm_num
  · simp_rw [PiLp.single_apply]; rw [Finset.sum_ite_eq' Finset.univ i]; simp

private lemma segment_single_mem_probSimplex {d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    (hμ : μ ∈ Convex.probSimplex (Fin d)) (i : Fin d) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (1 - θ) • μ + θ • EuclideanSpace.single i 1 ∈ Convex.probSimplex (Fin d) :=
  Convex.convex_probSimplex (Fin d) hμ (single_mem_probSimplex i)
    (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)

private lemma sum_smul_single_sub_eq_of_sum_eq_zero {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {v : Fin d → ℝ} (hv : ∑ i : Fin d, v i = 0) :
    ∑ i : Fin d, v i • (EuclideanSpace.single i (1 : ℝ) - μ) = WithLp.toLp 2 v := by
  ext j
  have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) j)
    (fun i : Fin d ↦ v i • (EuclideanSpace.single i (1 : ℝ) - μ)) Finset.univ
  change (∑ i : Fin d, v i • (EuclideanSpace.single i (1 : ℝ) - μ)) j = v j
  change (∑ i : Fin d, v i • (EuclideanSpace.single i (1 : ℝ) - μ)) j = _ at hproj
  rw [hproj]
  simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.single_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv,
    zero_mul, sub_zero]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)]
  simp

/-- **Tangent-space uniqueness of the simplex measure derivative**: any two matrices `D₁, D₂`
satisfying `HasSimplexMeasureDerivAt Φ s μ` at `μ ∈ Σ^d` agree on every row vector `v : Fin d → ℝ`
with `∑ i, v i = 0`. -/
theorem HasSimplexMeasureDerivAt.vecMul_eq_of_sum_eq_zero {d : ℕ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {s : ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ Convex.probSimplex (Fin d))
    {D₁ D₂ : Matrix (Fin d) (Fin d) ℝ} (hD₁ : HasSimplexMeasureDerivAt Φ s μ D₁)
    (hD₂ : HasSimplexMeasureDerivAt Φ s μ D₂) {v : Fin d → ℝ} (hv : ∑ i : Fin d, v i = 0) :
    v ᵥ* D₁ = v ᵥ* D₂ := by
  have hdiff : (fun μ' ↦ WithLp.toLp 2 ((WithLp.ofLp (μ' - μ)) ᵥ* D₁) -
        WithLp.toLp 2 ((WithLp.ofLp (μ' - μ)) ᵥ* D₂))
      =o[𝓝[Convex.probSimplex (Fin d)] μ] (fun μ' ↦ μ' - μ) :=
    (hD₂.sub hD₁).congr' (Eventually.of_forall fun _ ↦ by abel_nf) EventuallyEq.rfl
  have hbasis : ∀ i : Fin d,
      (WithLp.ofLp (EuclideanSpace.single i (1 : ℝ) - μ)) ᵥ* D₁ =
        (WithLp.ofLp (EuclideanSpace.single i (1 : ℝ) - μ)) ᵥ* D₂ := fun i ↦ by
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    by_cases heμ : e = μ
    · change (WithLp.ofLp (e - μ)) ᵥ* D₁ = (WithLp.ofLp (e - μ)) ᵥ* D₂; simp [heμ]
    · have he_pos : 0 < ‖e - μ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heμ)
      let w : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 ((WithLp.ofLp (e - μ)) ᵥ* D₁) - WithLp.toLp 2 ((WithLp.ofLp (e - μ)) ᵥ* D₂)
      suffices hw0 : w = 0 by
        ext k
        simpa only [w, PiLp.sub_apply, PiLp.zero_apply, sub_eq_zero] using
          congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) hw0
      by_contra hw_ne
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let ε : ℝ := ‖w‖ / (2 * ‖e - μ‖)
      have hev := (Asymptotics.isLittleO_iff.mp hdiff) (div_pos hw_pos (mul_pos zero_lt_two he_pos))
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun θ ↦ (1 - θ) • μ + θ • e
      have hγ_sub (θ : ℝ) : γ θ - μ = θ • (e - μ) := by dsimp only [γ]; module
      have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[Convex.probSimplex (Fin d)] μ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ ?_ ?_
        · have hcont : Continuous γ :=
            ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          exact (show γ 0 = μ by simp [γ]) ▸
            hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with θ hθ
          exact segment_single_mem_probSimplex hμ i (Ioc_subset_Icc_self hθ)
      obtain ⟨θ, hθ_pos, hθ_bd⟩ :=
        (eventually_mem_nhdsWithin.and (hγ_tend.eventually hev)).exists
      have hlhs : WithLp.toLp 2 ((WithLp.ofLp (γ θ - μ)) ᵥ* D₁) -
            WithLp.toLp 2 ((WithLp.ofLp (γ θ - μ)) ᵥ* D₂) = θ • w := by
        ext k
        simp only [hγ_sub θ, w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.vecMul,
          dotProduct]
        simp_rw [mul_assoc, ← Finset.mul_sum, mul_sub]
      rw [hlhs, hγ_sub θ, norm_smul, norm_smul, Real.norm_of_nonneg hθ_pos.le] at hθ_bd
      have hcancel : ε * (θ * ‖e - μ‖) = θ * (‖w‖ / 2) := by dsimp only [ε]; field_simp [he_pos.ne']
      rw [hcancel] at hθ_bd
      linarith [le_of_mul_le_mul_left hθ_bd hθ_pos]
  have hv_eq (j : Fin d) : v j = ∑ i : Fin d, v i * (EuclideanSpace.single i (1 : ℝ) - μ) j := by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j)
      (sum_smul_single_sub_eq_of_sum_eq_zero μ hv).symm
    have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) j)
      (fun i : Fin d ↦ v i • (EuclideanSpace.single i (1 : ℝ) - μ)) Finset.univ
    change v j = (∑ i : Fin d, v i • (EuclideanSpace.single i (1 : ℝ) - μ)) j at h
    change (∑ i : Fin d, v i • (EuclideanSpace.single i (1 : ℝ) - μ)) j = _ at hproj
    rw [h, hproj]; rfl
  ext k
  have hsum_vecMul (D : Matrix (Fin d) (Fin d) ℝ) : (v ᵥ* D) k =
      ∑ i : Fin d, v i * ((WithLp.ofLp (EuclideanSpace.single i (1 : ℝ) - μ)) ᵥ* D) k := by
    simp only [Matrix.vecMul, dotProduct]
    calc ∑ j : Fin d, v j * D j k
      _ = ∑ j : Fin d, (∑ i : Fin d, v i * (EuclideanSpace.single i (1 : ℝ) - μ) j) * D j k :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← hv_eq j]
      _ = ∑ i : Fin d, v i * ∑ j : Fin d, (EuclideanSpace.single i (1 : ℝ) - μ) j * D j k := by
          simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum_vecMul D₁, hsum_vecMul D₂]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hbasis i]

/-- Tangent-subspace formulation of `HasSimplexMeasureDerivAt.vecMul_eq_of_sum_eq_zero` for
vectors `w ∈ Convex.simplexTangent (Fin d)`. -/
theorem HasSimplexMeasureDerivAt.vecMul_eq_of_mem_simplexTangent {d : ℕ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {s : ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ Convex.probSimplex (Fin d))
    {D₁ D₂ : Matrix (Fin d) (Fin d) ℝ} (hD₁ : HasSimplexMeasureDerivAt Φ s μ D₁)
    (hD₂ : HasSimplexMeasureDerivAt Φ s μ D₂) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ Convex.simplexTangent (Fin d)) :
    (WithLp.ofLp w) ᵥ* D₁ = (WithLp.ofLp w) ᵥ* D₂ :=
  hD₁.vecMul_eq_of_sum_eq_zero hμ hD₂ (Convex.mem_simplexTangent_iff.mp hw)

/-- Continuity of `Φ` on `Icc 0 T ×ˢ Convex.probSimplex (Fin d)` from `IsC1OnTimeSimplex T Φ`. -/
theorem IsC1OnTimeSimplex.continuousOn {d : ℕ} {T : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : IsC1OnTimeSimplex T Φ) :
    ContinuousOn Φ (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) := by
  obtain ⟨L, _, hL⟩ := hΦ
  exact fun p hp ↦ (hL p hp).continuousWithinAt

/-- Global Lipschitz continuity of `Φ` on the compact convex domain
`Icc 0 T ×ˢ Convex.probSimplex (Fin d)` from `IsC1OnTimeSimplex T Φ`. -/
theorem IsC1OnTimeSimplex.exists_lipschitzOnWith {d : ℕ} {T : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : IsC1OnTimeSimplex T Φ) :
    ∃ K : ℝ≥0, LipschitzOnWith K Φ (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) := by
  obtain ⟨L, hL_cont, hL_deriv⟩ := hΦ
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ Convex.probSimplex (Fin d)
  have hS_comp : IsCompact S := isCompact_Icc.prod (Convex.isCompact_probSimplex (Fin d))
  have hS_conv : Convex ℝ S := (convex_Icc 0 T).prod (Convex.convex_probSimplex (Fin d))
  obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn hL_cont
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  refine ⟨K, hS_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hL_deriv fun p hp ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hC p hp).trans (le_max_left C 0)

/-- Any relative Fréchet derivative `L` of `Φ` on `Icc 0 T ×ˢ Convex.probSimplex (Fin d)` at
`(s, μ)` (`0 < T`) evaluates on `(1, 0)` to `timeDeriv T Φ s μ`. -/
theorem IsC1OnTimeSimplex.fderivWithin_time {d : ℕ} {T : ℝ} (hT : 0 < T)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d)} {s : ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} (hp : (s, μ) ∈ Icc 0 T ×ˢ Convex.probSimplex (Fin d))
    (hL : HasFDerivWithinAt Φ L (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) (s, μ)) :
    L (1, 0) = timeDeriv T Φ s μ := by
  have hγ : HasDerivWithinAt (fun τ : ℝ ↦ (τ, μ)) (1, 0) (Icc 0 T) s :=
    (hasDerivWithinAt_id s (Icc 0 T)).prodMk (hasDerivWithinAt_const s (Icc 0 T) μ)
  have hcomp : HasDerivWithinAt (fun τ ↦ Φ (τ, μ)) (L (1, 0)) (Icc 0 T) s :=
    HasFDerivWithinAt.comp_hasDerivWithinAt s hL hγ fun τ hτ ↦ ⟨hτ, hp.2⟩
  exact (hcomp.derivWithin (uniqueDiffOn_Icc hT s hp.1)).symm

/-- For `0 < T` and `IsC1OnTimeSimplex T Φ`, `τ ↦ Φ (τ, μ)` has derivative `timeDeriv T Φ s μ`
within `Icc 0 T` at every `(s, μ) ∈ Icc 0 T ×ˢ Convex.probSimplex (Fin d)`. -/
theorem IsC1OnTimeSimplex.hasDerivWithinAt_timeDeriv {d : ℕ} {T : ℝ} (hT : 0 < T)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : IsC1OnTimeSimplex T Φ)
    {s : ℝ} {μ : EuclideanSpace ℝ (Fin d)} (hp : (s, μ) ∈ Icc 0 T ×ˢ Convex.probSimplex (Fin d)) :
    HasDerivWithinAt (fun τ ↦ Φ (τ, μ)) (timeDeriv T Φ s μ) (Icc 0 T) s := by
  obtain ⟨L, _, hL⟩ := hΦ
  have hγ : HasDerivWithinAt (fun τ : ℝ ↦ (τ, μ)) (1, 0) (Icc 0 T) s :=
    (hasDerivWithinAt_id s (Icc 0 T)).prodMk (hasDerivWithinAt_const s (Icc 0 T) μ)
  rw [← IsC1OnTimeSimplex.fderivWithin_time hT hp (hL (s, μ) hp)]
  exact HasFDerivWithinAt.comp_hasDerivWithinAt s (hL (s, μ) hp) hγ fun τ hτ ↦ ⟨hτ, hp.2⟩

/-- Joint continuity of `(s, μ) ↦ timeDeriv T Φ s μ` on `Icc 0 T ×ˢ Convex.probSimplex (Fin d)`
under `0 < T` and `IsC1OnTimeSimplex T Φ`. -/
theorem IsC1OnTimeSimplex.continuousOn_timeDeriv {d : ℕ} {T : ℝ} (hT : 0 < T)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : IsC1OnTimeSimplex T Φ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ timeDeriv T Φ p.1 p.2)
      (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) := by
  obtain ⟨L, hL_cont, hL_deriv⟩ := hΦ
  have h_app : ContinuousOn (fun p ↦ L p (1, 0)) (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (1, 0)).continuous.comp_continuousOn
      hL_cont
  exact h_app.congr fun p hp ↦ (IsC1OnTimeSimplex.fderivWithin_time hT hp (hL_deriv p hp)).symm

private lemma simplexMeasureDeriv_eq_fderivWithin {d : ℕ} {T : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d)} {s : ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} (hp : (s, μ) ∈ Icc 0 T ×ˢ Convex.probSimplex (Fin d))
    (hL : HasFDerivWithinAt Φ L (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) (s, μ)) (i k : Fin d) :
    simplexMeasureDeriv Φ s μ i k = L (0, EuclideanSpace.single i 1 - μ) k := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) := fun θ ↦ (s, (1 - θ) • μ + θ • e)
  have hγ_deriv : HasDerivWithinAt γ (0, e - μ) (Icc (0 : ℝ) 1) 0 := by
    have h1 := (((hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (1 : ℝ)).sub
      (hasDerivWithinAt_id (0 : ℝ) (Icc (0 : ℝ) 1))).smul_const μ).add
      ((hasDerivWithinAt_id (0 : ℝ) (Icc (0 : ℝ) 1)).smul_const e)
    exact (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) s).prodMk (h1.congr_deriv (by module))
  have hcomp : HasDerivWithinAt (fun θ ↦ Φ (γ θ)) (L (0, e - μ)) (Icc (0 : ℝ) 1) 0 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0 hL hγ_deriv
      (fun θ hθ ↦ ⟨hp.1, segment_single_mem_probSimplex hp.2 i hθ⟩) (by simp [γ])
  have hcomp_k : HasDerivWithinAt (fun θ ↦ Φ (γ θ) k) (L (0, e - μ) k) (Icc (0 : ℝ) 1) 0 :=
    HasFDerivAt.comp_hasDerivWithinAt 0 (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt hcomp
  exact hcomp_k.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))

/-- Any relative Fréchet derivative `L` of `Φ` on `Icc 0 T ×ˢ Convex.probSimplex (Fin d)` at
`(s, μ)` evaluates on a simplex tangent perturbation `(0, WithLp.toLp 2 v)` (`∑ i, v i = 0`) to
`WithLp.toLp 2 (v ᵥ* simplexMeasureDeriv Φ s μ)`. -/
theorem IsC1OnTimeSimplex.fderivWithin_measure_of_sum_eq_zero {d : ℕ} {T : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d)} {s : ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} (hp : (s, μ) ∈ Icc 0 T ×ˢ Convex.probSimplex (Fin d))
    (hL : HasFDerivWithinAt Φ L (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) (s, μ))
    {v : Fin d → ℝ} (hv : ∑ i : Fin d, v i = 0) :
    L (0, WithLp.toLp 2 v) = WithLp.toLp 2 (v ᵥ* simplexMeasureDeriv Φ s μ) := by
  ext k
  rw [← sum_smul_single_sub_eq_of_sum_eq_zero μ hv]
  have hinr : ((0 : ℝ), ∑ i : Fin d, v i • (EuclideanSpace.single i (1 : ℝ) - μ)) =
      ∑ i : Fin d, v i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ) - μ) :=
    Prod.ext (by rw [Prod.fst_sum]; simp) (by rw [Prod.snd_sum]; rfl)
  rw [hinr, map_sum]
  have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) k)
    (fun i : Fin d ↦ L (v i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ) - μ))) Finset.univ
  change (∑ i : Fin d, L (v i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ) - μ))) k =
    ∑ i : Fin d, v i * simplexMeasureDeriv Φ s μ i k
  change (∑ i : Fin d, L (v i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ) - μ))) k = _ at hproj
  rw [hproj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L.map_smul, simplexMeasureDeriv_eq_fderivWithin hp hL i k]; rfl

/-- At every `(s, μ) ∈ Icc 0 T ×ˢ Convex.probSimplex (Fin d)`, `IsC1OnTimeSimplex T Φ` implies
`HasSimplexMeasureDerivAt Φ s μ (simplexMeasureDeriv Φ s μ)`. -/
theorem IsC1OnTimeSimplex.hasSimplexMeasureDerivAt {d : ℕ} {T : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : IsC1OnTimeSimplex T Φ)
    {s : ℝ} {μ : EuclideanSpace ℝ (Fin d)} (hp : (s, μ) ∈ Icc 0 T ×ˢ Convex.probSimplex (Fin d)) :
    HasSimplexMeasureDerivAt Φ s μ (simplexMeasureDeriv Φ s μ) := by
  obtain ⟨L, _, hL⟩ := hΦ
  have hemb : HasFDerivWithinAt (fun μ' : EuclideanSpace ℝ (Fin d) ↦ (s, μ'))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))
      (Convex.probSimplex (Fin d)) μ :=
    ((hasFDerivWithinAt_const s _ _).prodMk (hasFDerivWithinAt_id μ _)).congr_fderiv
      (by ext <;> simp)
  have hslice := (hL (s, μ) hp).comp μ hemb fun μ' hμ' ↦ ⟨hp.1, hμ'⟩
  rw [hasSimplexMeasureDerivAt_iff]
  refine (hasFDerivWithinAt_iff_isLittleO.mp hslice).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with μ' hμ'
  have hsum0 : ∑ i : Fin d, (μ' - μ) i = 0 := by
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib, (Convex.mem_probSimplex_iff.mp hμ').2,
      (Convex.mem_probSimplex_iff.mp hp.2).2, sub_self]
  have hlin := IsC1OnTimeSimplex.fderivWithin_measure_of_sum_eq_zero hp (hL (s, μ) hp) hsum0
  change Φ (s, μ') - Φ (s, μ) - L (s, μ) (0, μ' - μ) =
    Φ (s, μ') - Φ (s, μ) - WithLp.toLp 2 ((WithLp.ofLp (μ' - μ)) ᵥ* simplexMeasureDeriv Φ s μ)
  rw [show μ' - μ = WithLp.toLp 2 (WithLp.ofLp (μ' - μ)) from rfl, hlin]

/-- Joint continuity of `(s, μ) ↦ simplexMeasureDeriv Φ s μ` on
`Icc 0 T ×ˢ Convex.probSimplex (Fin d)` from `IsC1OnTimeSimplex T Φ`. -/
theorem IsC1OnTimeSimplex.continuousOn_simplexMeasureDeriv {d : ℕ} {T : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : IsC1OnTimeSimplex T Φ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ simplexMeasureDeriv Φ p.1 p.2)
      (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) := by
  obtain ⟨L, hL_cont, hL_deriv⟩ := hΦ
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i k ↦ ?_
  have hdir : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ((0 : ℝ), EuclideanSpace.single i (1 : ℝ) - p.2) :=
    continuous_const.prodMk (continuous_const.sub continuous_snd)
  have happ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      L p (0, EuclideanSpace.single i 1 - p.2) k)
      (Icc 0 T ×ˢ Convex.probSimplex (Fin d)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn
      (hL_cont.clm_apply hdir.continuousOn)
  exact continuousOn_iff_continuous_domRestrict.mp
    (happ.congr fun p hp ↦ simplexMeasureDeriv_eq_fderivWithin hp (hL_deriv p hp) i k)

/-- Composition of `Φ` satisfying `IsC1OnTimeSimplex T Φ` with an absolutely continuous trajectory
`m` in `Convex.probSimplex (Fin d)` on `[s, r] ⊆ [0, T]` is absolutely continuous on `[s, r]`. -/
theorem IsC1OnTimeSimplex.absolutelyContinuousOnInterval_comp {d : ℕ} {T s r : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : IsC1OnTimeSimplex T Φ)
    (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) {m : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_ac : AbsolutelyContinuousOnInterval m s r)
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d)) :
    AbsolutelyContinuousOnInterval (fun t ↦ Φ (t, m t)) s r := by
  obtain ⟨K, hK⟩ := hΦ.exists_lipschitzOnWith
  have hpair_ac : AbsolutelyContinuousOnInterval (fun t ↦ (t, m t)) s r :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.prodMk hm_ac
  refine hK.comp_absolutelyContinuousOnInterval (fun t ht ↦ ?_) hpair_ac
  rw [uIcc_of_le hsr] at ht
  exact ⟨⟨hs.trans ht.1, ht.2.trans hr⟩, hm_simp t ht⟩

/-- Chain rule for `τ ↦ Φ (τ, m τ)` at an interior time `t ∈ Ioo 0 T` along any differentiable
trajectory `m` eventually in `Convex.probSimplex (Fin d)`, expressed using any simplex measure
derivative `D` of `Φ` at `(t, m t)`. -/
theorem IsC1OnTimeSimplex.hasDerivAt_comp_of_hasSimplexMeasureDerivAt {d : ℕ} {T t : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : IsC1OnTimeSimplex T Φ)
    (ht : t ∈ Ioo 0 T) {m : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hm_ev : ∀ᶠ τ in 𝓝 t, m τ ∈ Convex.probSimplex (Fin d)) (hm_deriv : HasDerivAt m v t)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : HasSimplexMeasureDerivAt Φ t (m t) D) :
    HasDerivAt (fun τ ↦ Φ (τ, m τ))
      (timeDeriv T Φ t (m t) + WithLp.toLp 2 ((WithLp.ofLp v) ᵥ* D)) t := by
  have hT : 0 < T := ht.1.trans ht.2
  have hmt : m t ∈ Convex.probSimplex (Fin d) := hm_ev.self_of_nhds
  have hp : (t, m t) ∈ Icc 0 T ×ˢ Convex.probSimplex (Fin d) := ⟨Ioo_subset_Icc_self ht, hmt⟩
  have hv_sum : ∑ i : Fin d, v i = 0 := by
    have hsum_d : HasDerivAt (fun τ ↦ ∑ i : Fin d, m τ i) (∑ i : Fin d, v i) t :=
      HasDerivAt.fun_sum fun i _ ↦
        HasFDerivAt.comp_hasDerivAt t (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt hm_deriv
    have hconst : (fun τ ↦ ∑ i : Fin d, m τ i) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
      hm_ev.mono fun _ hτ ↦ (Convex.mem_probSimplex_iff.mp hτ).2
    exact hsum_d.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hconst)
  obtain ⟨L, hL_cont, hL⟩ := hΦ
  have hγ_ev : ∀ᶠ τ in 𝓝 t, (τ, m τ) ∈ Icc 0 T ×ˢ Convex.probSimplex (Fin d) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, hm_ev] with _ hτI hτS
    exact ⟨Ioo_subset_Icc_self hτI, hτS⟩
  have hcomp : HasDerivAt (fun τ ↦ Φ (τ, m τ)) (L (t, m t) (1, v)) t :=
    HasFDerivWithinAt.comp_hasDerivAt t (hL (t, m t) hp) ((hasDerivAt_id t).prodMk hm_deriv) hγ_ev
  have hFM : IsC1OnTimeSimplex T Φ := ⟨L, hL_cont, hL⟩
  have hL_split : L (t, m t) (1, v) =
      timeDeriv T Φ t (m t) + WithLp.toLp 2 ((WithLp.ofLp v) ᵥ* D) := by
    have h1v : ((1 : ℝ), v) = (1, 0) + (0, WithLp.toLp 2 (WithLp.ofLp v)) := by ext <;> simp
    rw [h1v, map_add, IsC1OnTimeSimplex.fderivWithin_time hT hp (hL (t, m t) hp),
      IsC1OnTimeSimplex.fderivWithin_measure_of_sum_eq_zero hp (hL (t, m t) hp) hv_sum,
      (hFM.hasSimplexMeasureDerivAt hp).vecMul_eq_of_sum_eq_zero hmt hD hv_sum]
  exact hL_split ▸ hcomp

/-- Chain rule for `τ ↦ Φ (τ, m τ)` at `t ∈ Ioo 0 T` specialized to the canonical matrix
`simplexMeasureDeriv Φ t (m t)`. -/
theorem IsC1OnTimeSimplex.hasDerivAt_comp {d : ℕ} {T t : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : IsC1OnTimeSimplex T Φ)
    (ht : t ∈ Ioo 0 T) {m : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hm_ev : ∀ᶠ τ in 𝓝 t, m τ ∈ Convex.probSimplex (Fin d)) (hm_deriv : HasDerivAt m v t) :
    HasDerivAt (fun τ ↦ Φ (τ, m τ))
      (timeDeriv T Φ t (m t) +
        WithLp.toLp 2 ((WithLp.ofLp v) ᵥ* simplexMeasureDeriv Φ t (m t))) t :=
  hΦ.hasDerivAt_comp_of_hasSimplexMeasureDerivAt ht hm_ev hm_deriv
    (hΦ.hasSimplexMeasureDerivAt ⟨Ioo_subset_Icc_self ht, hm_ev.self_of_nhds⟩)

/-- Almost-everywhere chain rule on `[s, r] ⊆ [0, T]` along a trajectory `m` in `Σ^d` satisfying
`HasDerivAt m (m' t) t` for a.e. `t ∈ [s, r]`. -/
theorem IsC1OnTimeSimplex.ae_hasDerivAt_comp {d : ℕ} {T s r : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : IsC1OnTimeSimplex T Φ)
    (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) {m m' : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    (hm_deriv : ∀ᵐ t ∂volume.restrict (Icc s r), HasDerivAt m (m' t) t) :
    ∀ᵐ t ∂volume.restrict (Icc s r),
      HasDerivAt (fun τ ↦ Φ (τ, m τ))
        (timeDeriv T Φ t (m t) +
          WithLp.toLp 2 ((WithLp.ofLp (m' t)) ᵥ* simplexMeasureDeriv Φ t (m t))) t := by
  rcases hsr.eq_or_lt with rfl | hsr_lt
  · simp [Icc_self, Measure.restrict_singleton]
  · have hne_s : ∀ᵐ t ∂volume.restrict (Icc s r), t ≠ s :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    have hne_r : ∀ᵐ t ∂volume.restrict (Icc s r), t ≠ r :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [hm_deriv, ae_restrict_mem measurableSet_Icc, hne_s, hne_r] with
      t hd htI hts htr
    have ht_oo : t ∈ Ioo s r := ⟨htI.1.lt_of_ne' hts, htI.2.lt_of_ne htr⟩
    have hm_ev : ∀ᶠ τ in 𝓝 t, m τ ∈ Convex.probSimplex (Fin d) := by
      filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with τ hτ
      exact hm_simp τ (Ioo_subset_Icc_self hτ)
    exact hΦ.hasDerivAt_comp ⟨hs.trans_lt ht_oo.1, ht_oo.2.trans_le hr⟩ hm_ev hd

end SimplexCalculus

/-! ### 2. Classical optimal Kolmogorov drift multifunction `𝒪(t, m, φ)` -/

section OptimalDriftSet

/-- Classical optimal Kolmogorov drift multifunction `𝒪(t, m, φ)`, consisting of all row-vector
drifts `m 𝒬(t, m, u)` generated by pure state control tuples `u : Fin d → U` attaining
`G.hamiltonianCoord t m φ i` at every state `i : Fin d`. -/
def MeanFieldGame.optimalDriftSet {d : ℕ} {U : Type*} (G : MeanFieldGame d U) (t : ℝ)
    (m φ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∃ u : Fin d → U,
    (∀ i : Fin d, G.hamiltonianPre t m φ i (u i) = G.hamiltonianCoord t m φ i) ∧
    ∀ j : Fin d, ξ j = ∑ i : Fin d, m i * G.policyRateMatrix t m u i j}

/-- Definitional expansion of `MeanFieldGame.optimalDriftSet`. -/
theorem MeanFieldGame.optimalDriftSet_def {d : ℕ} {U : Type*} (G : MeanFieldGame d U) (t : ℝ)
    (m φ : EuclideanSpace ℝ (Fin d)) :
    G.optimalDriftSet t m φ =
      {ξ | ∃ u : Fin d → U,
        (∀ i : Fin d, G.hamiltonianPre t m φ i (u i) = G.hamiltonianCoord t m φ i) ∧
        ∀ j : Fin d, ξ j = ∑ i : Fin d, m i * G.policyRateMatrix t m u i j} := rfl

@[simp, grind =]
theorem MeanFieldGame.mem_optimalDriftSet_iff {d : ℕ} {U : Type*} {G : MeanFieldGame d U}
    {t : ℝ} {m φ ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ G.optimalDriftSet t m φ ↔
      ∃ u : Fin d → U,
        (∀ i : Fin d, G.hamiltonianPre t m φ i (u i) = G.hamiltonianCoord t m φ i) ∧
        ∀ j : Fin d, ξ j = ∑ i : Fin d, m i * G.policyRateMatrix t m u i j := Iff.rfl

/-- Matrix-vector characterization of membership in `MeanFieldGame.optimalDriftSet`. -/
theorem MeanFieldGame.mem_optimalDriftSet_iff_vecMul {d : ℕ} {U : Type*} {G : MeanFieldGame d U}
    {t : ℝ} {m φ ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ G.optimalDriftSet t m φ ↔
      ∃ u : Fin d → U,
        (∀ i : Fin d, G.hamiltonianPre t m φ i (u i) = G.hamiltonianCoord t m φ i) ∧
        ξ = WithLp.toLp 2 ((WithLp.ofLp m) ᵥ* G.policyRateMatrix t m u) := by
  rw [MeanFieldGame.mem_optimalDriftSet_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hξ ↦ by ext j; exact hξ j, fun hξ j ↦ congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) hξ⟩

section OptimalDriftRegularity

variable {d : ℕ} {U : Type*} [MetricSpace U]

/-- Every drift `ξ ∈ G.optimalDriftSet t m φ` of a regular game on `[0, T] × Σ^d` has zero
coordinate sum `∑ j, ξ j = 0`. -/
theorem MeanFieldGame.IsRegular.sum_eq_zero_of_mem_optimalDriftSet {G : MeanFieldGame d U}
    (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon)
    {m φ ξ : EuclideanSpace ℝ (Fin d)} (hm : m ∈ Convex.probSimplex (Fin d))
    (hξ : ξ ∈ G.optimalDriftSet t m φ) :
    ∑ j : Fin d, ξ j = 0 := by
  obtain ⟨u, _, hξ_eq⟩ := MeanFieldGame.mem_optimalDriftSet_iff.mp hξ
  have hQ := hG.isMarkovGenerator_policyRateMatrix ht hm u
  calc ∑ j : Fin d, ξ j
    _ = ∑ j : Fin d, ∑ i : Fin d, m i * G.policyRateMatrix t m u i j :=
        Finset.sum_congr rfl fun j _ ↦ hξ_eq j
    _ = ∑ i : Fin d, m i * ∑ j : Fin d, G.policyRateMatrix t m u i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 0 := by simp_rw [hQ.row_sum, mul_zero, Finset.sum_const_zero]

/-- Every drift `ξ ∈ G.optimalDriftSet t m φ` of a regular game on `[0, T] × Σ^d` lies in
`Convex.simplexTangent (Fin d)`. -/
theorem MeanFieldGame.IsRegular.mem_simplexTangent_of_mem_optimalDriftSet {G : MeanFieldGame d U}
    (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon)
    {m φ ξ : EuclideanSpace ℝ (Fin d)} (hm : m ∈ Convex.probSimplex (Fin d))
    (hξ : ξ ∈ G.optimalDriftSet t m φ) :
    ξ ∈ Convex.simplexTangent (Fin d) :=
  Convex.mem_simplexTangent_iff.mpr (hG.sum_eq_zero_of_mem_optimalDriftSet ht hm hξ)

variable [CompactSpace U]

/-- Nonemptiness of `G.optimalDriftSet t m φ` on `[0, T] × Σ^d` when `U` is nonempty and compact.
-/
theorem MeanFieldGame.IsRegular.optimalDriftSet_nonempty [Nonempty U] {G : MeanFieldGame d U}
    (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon)
    {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ Convex.probSimplex (Fin d))
    (φ : EuclideanSpace ℝ (Fin d)) :
    (G.optimalDriftSet t m φ).Nonempty := by
  choose u hu using fun i : Fin d ↦ hG.exists_mem_argmax_hamiltonianCoord ht hm φ i
  exact ⟨WithLp.toLp 2 ((WithLp.ofLp m) ᵥ* G.policyRateMatrix t m u),
    MeanFieldGame.mem_optimalDriftSet_iff_vecMul.mpr ⟨u, hu, rfl⟩⟩

/-- Compactness of `G.optimalDriftSet t m φ` on `[0, T] × Σ^d` when `U` is compact. -/
theorem MeanFieldGame.IsRegular.isCompact_optimalDriftSet {G : MeanFieldGame d U}
    (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon)
    {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ Convex.probSimplex (Fin d))
    (φ : EuclideanSpace ℝ (Fin d)) :
    IsCompact (G.optimalDriftSet t m φ) := by
  let A : Set (Fin d → U) :=
    {u | ∀ i : Fin d, G.hamiltonianPre t m φ i (u i) = G.hamiltonianCoord t m φ i}
  have hA_closed : IsClosed A := by
    rw [show A = ⋂ i : Fin d,
        {u : Fin d → U | G.hamiltonianPre t m φ i (u i) = G.hamiltonianCoord t m φ i} by
      ext u; simp [A]]
    exact isClosed_iInter fun i ↦
      isClosed_eq ((hG.continuous_hamiltonianPre ht hm φ i).comp (continuous_apply i))
        continuous_const
  let F : (Fin d → U) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ WithLp.toLp 2 ((WithLp.ofLp m) ᵥ* G.policyRateMatrix t m u)
  have hF_cont : Continuous F := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    refine continuous_finsetSum Finset.univ fun i _ ↦ (continuous_const (y := m i)).mul ?_
    let hmap : (Fin d → U) → Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U :=
      fun u ↦ (⟨t, ht⟩, ⟨m, hm⟩, u i)
    have hmap_cont : Continuous hmap :=
      (continuous_const (y := (⟨t, ht⟩ : Icc (0 : ℝ) G.horizon))).prodMk
        ((continuous_const (y := (⟨m, hm⟩ : ↥(Convex.probSimplex (Fin d))))).prodMk
          (continuous_apply i))
    exact (hG.continuous_rateMatrix i j).comp hmap_cont
  have heq : G.optimalDriftSet t m φ = F '' A := by
    ext ξ
    simp only [MeanFieldGame.mem_optimalDriftSet_iff_vecMul, mem_image, A, F, Set.mem_ofPred_eq,
      eq_comm (a := ξ)]
  rw [heq]
  exact hA_closed.isCompact.image hF_cont

end OptimalDriftRegularity

end OptimalDriftSet

/-! ### 3. Derivation of the multivalued master equation from a $C^1$ value function -/

section ClassicalMasterInclusion

variable {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U]

private lemma euclidean_norm_le_of_coord_le {v : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i : Fin d, |v i| ≤ B) :
    ‖v‖ ≤ (d : ℝ) * B := by
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Nat.cast_nonneg d) hB) ?_
  rw [← sq, ← sq, EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin d, ‖v i‖ ^ 2
    _ ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = (d : ℝ) * B ^ 2 := by simp
    _ ≤ ((d : ℝ) * B) ^ 2 := by
        have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast (sq d ▸ Nat.le_mul_self d)
        nlinarith [sq_nonneg B]

private lemma ae_hasDerivAt_of_solvesUnrelaxedKolmogorovOn [MeasurableSpace U] [BorelSpace U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {u : ℝ → Fin d → U} (hu : IsPureStrategyOn s r u)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm : G.SolvesUnrelaxedKolmogorovOn s r u m) :
    ∀ᵐ t ∂volume.restrict (Icc s r),
      HasDerivAt m
        (WithLp.toLp 2 ((WithLp.ofLp (m t)) ᵥ* G.policyRateMatrix t (m t) (u t))) t := by
  obtain ⟨hm_cont, hm_simp, hm_eq⟩ := MeanFieldGame.solvesUnrelaxedKolmogorovOn_iff.mp hm
  have hu_meas := isPureStrategyOn_iff.mp hu
  obtain ⟨C, _, hC⟩ := hG.exists_rateMatrix_bound
  let g : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun τ ↦ WithLp.toLp 2 ((WithLp.ofLp (m τ)) ᵥ* G.policyRateMatrix τ (m τ) (u τ))
  let gSub : Icc s r → EuclideanSpace ℝ (Fin d) := fun t ↦ g t.1
  have hgSub_meas : Measurable gSub := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
    refine Finset.measurable_sum (Finset.univ : Finset (Fin d)) fun i _ ↦ ?_
    have hm_i : Measurable fun t : Icc s r ↦ m t.1 i :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuousOn_iff_continuous_domRestrict.mp hm_cont)).measurable
    let q : Icc s r → Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U :=
      fun t ↦ (⟨t.1, ⟨hs.trans t.2.1, t.2.2.trans hr⟩⟩, ⟨m t.1, hm_simp t.1 t.2⟩, u t.1 i)
    have hq_meas : Measurable q :=
      (continuous_subtype_val.subtype_mk _).measurable.prodMk
        (((continuousOn_iff_continuous_domRestrict.mp hm_cont).subtype_mk _).measurable.prodMk
          (hu_meas i))
    exact hm_i.mul ((hG.continuous_rateMatrix i j).measurable.comp hq_meas)
  have hg_ae : AEStronglyMeasurable g (volume.restrict (Icc s r)) := by
    have h_ext : Measurable fun τ : ℝ ↦
        if τ ∈ Icc s r then gSub (Set.projIcc s r hsr τ) else 0 :=
      Measurable.ite measurableSet_Icc (hgSub_meas.comp continuous_projIcc.measurable)
        measurable_const
    refine h_ext.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    simp only [ite_eq_left hτ, Set.projIcc_of_mem hsr hτ, gSub]
  have hg_int : IntegrableOn g (Icc s r) := by
    refine (integrableOn_const (C := (d : ℝ) * ((d : ℝ) * max C 0))
      (hs := measure_Icc_lt_top.ne)).mono' hg_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hτT : τ ∈ Icc 0 G.horizon := ⟨hs.trans hτ.1, hτ.2.trans hr⟩
    refine euclidean_norm_le_of_coord_le (by positivity) fun j ↦ ?_
    calc |∑ i : Fin d, m τ i * G.policyRateMatrix τ (m τ) (u τ) i j|
      _ ≤ ∑ i : Fin d, |m τ i * G.policyRateMatrix τ (m τ) (u τ) i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, 1 * max C 0 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          have hmi : |m τ i| ≤ 1 := by
            rw [abs_of_nonneg ((Convex.mem_probSimplex_iff.mp (hm_simp τ hτ)).1 i)]
            exact Convex.coord_le_one_of_mem_probSimplex (hm_simp τ hτ) i
          exact mul_le_mul hmi
            ((hC τ hτT (m τ) (hm_simp τ hτ) (u τ i) i j).trans (le_max_left C 0))
            (abs_nonneg _) zero_le_one
      _ = (d : ℝ) * max C 0 := by simp
  have hm_vec : ∀ t ∈ Icc s r, m t = m s + ∫ τ in s..t, g τ := fun t ht ↦ by
    ext j
    have h_ii : IntervalIntegrable g volume s t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hg_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [PiLp.add_apply]
    change m t j = m s j + (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ τ in s..t, g τ)
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm h_ii]
    exact hm_eq t ht j
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hsr hg_int).mpr hm_vec).2

private lemma master_eq_of_tendsto {G : MeanFieldGame d U} (hG : G.IsRegular)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : IsC1OnTimeSimplex G.horizon Φ) {s : ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    {tSeq : ℕ → ℝ} {mSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (htSeq : ∀ n, tSeq n ∈ Icc 0 G.horizon) (hmSeq : ∀ n, mSeq n ∈ Convex.probSimplex (Fin d))
    (ht_lim : Tendsto tSeq atTop (𝓝 s)) (hm_lim : Tendsto mSeq atTop (𝓝 μ))
    (hseq : ∀ n, ∃ ξ ∈ G.optimalDriftSet (tSeq n) (mSeq n) (Φ (tSeq n, mSeq n)),
      timeDeriv G.horizon Φ (tSeq n) (mSeq n) +
        G.hamiltonian (tSeq n) (mSeq n) (Φ (tSeq n, mSeq n)) =
        -WithLp.toLp 2 ((WithLp.ofLp ξ) ᵥ* simplexMeasureDeriv Φ (tSeq n) (mSeq n))) :
    ∃ ξ ∈ G.optimalDriftSet s μ (Φ (s, μ)),
      timeDeriv G.horizon Φ s μ + G.hamiltonian s μ (Φ (s, μ)) =
        -WithLp.toLp 2 ((WithLp.ofLp ξ) ᵥ* simplexMeasureDeriv Φ s μ) := by
  have : CompactSpace ↥(Convex.probSimplex (Fin d)) :=
    isCompact_iff_compactSpace.mp (Convex.isCompact_probSimplex (Fin d))
  let P := Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × (Fin d → U)
  have hpair : Continuous fun p : P ↦ (p.1.1, p.2.1.1) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hΦ_c : Continuous fun p : P ↦ Φ (p.1.1, p.2.1.1) :=
    hΦ.continuousOn.comp_continuous hpair fun p ↦ ⟨p.1.2, p.2.1.2⟩
  have htd_c : Continuous fun p : P ↦ timeDeriv G.horizon Φ p.1.1 p.2.1.1 :=
    (hΦ.continuousOn_timeDeriv hG.horizon_pos).comp_continuous hpair fun p ↦ ⟨p.1.2, p.2.1.2⟩
  have hmd_c : Continuous fun p : P ↦ simplexMeasureDeriv Φ p.1.1 p.2.1.1 :=
    hΦ.continuousOn_simplexMeasureDeriv.comp_continuous hpair fun p ↦ ⟨p.1.2, p.2.1.2⟩
  have hH_c : Continuous fun p : P ↦ G.hamiltonian p.1.1 p.2.1.1 (Φ (p.1.1, p.2.1.1)) :=
    hG.continuous_hamiltonian.comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk hΦ_c))
  have hQ_c (i j : Fin d) : Continuous fun p : P ↦ G.rateMatrix p.1.1 p.2.1.1 (p.2.2 i) i j :=
    (hG.continuous_rateMatrix i j).comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))
  have hg_c (i : Fin d) : Continuous fun p : P ↦ G.runningPayoff p.1.1 i p.2.1.1 (p.2.2 i) :=
    (hG.continuous_runningPayoff i).comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))
  let rhs : P → EuclideanSpace ℝ (Fin d) := fun p ↦
    -WithLp.toLp 2 (((WithLp.ofLp p.2.1.1) ᵥ* G.policyRateMatrix p.1.1 p.2.1.1 p.2.2) ᵥ*
      simplexMeasureDeriv Φ p.1.1 p.2.1.1)
  have hrhs_c : Continuous rhs := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ ?_)).neg
    refine continuous_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦ ?_
    refine (continuous_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦ ?_).mul
      (((continuous_apply l).comp
        (continuous_apply j : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ A j)).comp hmd_c)
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul (hQ_c i j))
  let M : Set P := {p |
    (∀ i : Fin d, G.hamiltonianPre p.1.1 p.2.1.1 (Φ (p.1.1, p.2.1.1)) i (p.2.2 i) =
      G.hamiltonian p.1.1 p.2.1.1 (Φ (p.1.1, p.2.1.1)) i) ∧
    timeDeriv G.horizon Φ p.1.1 p.2.1.1 + G.hamiltonian p.1.1 p.2.1.1 (Φ (p.1.1, p.2.1.1)) = rhs p}
  have hM_closed : IsClosed M := by
    rw [show M = (⋂ i : Fin d, {p : P |
        G.hamiltonianPre p.1.1 p.2.1.1 (Φ (p.1.1, p.2.1.1)) i (p.2.2 i) =
          G.hamiltonian p.1.1 p.2.1.1 (Φ (p.1.1, p.2.1.1)) i}) ∩
      {p : P | timeDeriv G.horizon Φ p.1.1 p.2.1.1 +
        G.hamiltonian p.1.1 p.2.1.1 (Φ (p.1.1, p.2.1.1)) = rhs p} by ext p; simp [M]]
    refine (isClosed_iInter fun i ↦ isClosed_eq ?_ ?_).inter
      (isClosed_eq (htd_c.add hH_c) hrhs_c)
    · simp only [MeanFieldGame.hamiltonianPre_def]
      exact (continuous_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦
        (hQ_c i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hΦ_c)).add (hg_c i)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hH_c
  have hunpack (n : ℕ) : ∃ u : Fin d → U,
      ((⟨tSeq n, htSeq n⟩ : Icc (0 : ℝ) G.horizon),
        (⟨mSeq n, hmSeq n⟩ : ↥(Convex.probSimplex (Fin d))), u) ∈ M := by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hseq n
    obtain ⟨u, hu_opt, rfl⟩ := MeanFieldGame.mem_optimalDriftSet_iff_vecMul.mp hξ_mem
    exact ⟨u, hu_opt, hξ_eq⟩
  choose uSeq huSeq using hunpack
  obtain ⟨pStar, hpStar_M, k, hk_mono, hp_lim⟩ := hM_closed.isCompact.tendsto_subseq huSeq
  have hp1 : pStar.1.1 = s := tendsto_nhds_unique
    ((continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hp_lim)
    (ht_lim.comp hk_mono.tendsto_atTop)
  have hp2 : pStar.2.1.1 = μ := tendsto_nhds_unique
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp
      hp_lim)
    (hm_lim.comp hk_mono.tendsto_atTop)
  obtain ⟨huStar, heqStar⟩ := hpStar_M
  simp only [rhs, hp1, hp2, MeanFieldGame.hamiltonian_apply] at huStar heqStar
  exact ⟨WithLp.toLp 2 ((WithLp.ofLp μ) ᵥ* G.policyRateMatrix s μ pStar.2.2),
    MeanFieldGame.mem_optimalDriftSet_iff_vecMul.mpr ⟨pStar.2.2, huStar, rfl⟩, heqStar⟩

private lemma master_inclusion_of_lt_horizon [MeasurableSpace U] [BorelSpace U]
    {G : MeanFieldGame d U} (hG : G.IsRegular)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : IsC1OnTimeSimplex G.horizon Φ)
    (hsol : ∀ t₀ ∈ Icc 0 G.horizon, ∀ m₀ ∈ Convex.probSimplex (Fin d),
      ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d),
        G.IsUnrelaxedMFGSolution t₀ m₀ φ m ∧ m t₀ = m₀ ∧
          ∀ t ∈ Icc t₀ G.horizon, Φ (t, m t) = φ t)
    {s : ℝ} (hs : s ∈ Ico 0 G.horizon)
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ Convex.probSimplex (Fin d)) :
    ∃ ξ ∈ G.optimalDriftSet s μ (Φ (s, μ)),
      timeDeriv G.horizon Φ s μ + G.hamiltonian s μ (Φ (s, μ)) =
        -WithLp.toLp 2 ((WithLp.ofLp ξ) ᵥ* simplexMeasureDeriv Φ s μ) := by
  have hs_Icc : s ∈ Icc 0 G.horizon := ⟨hs.1, hs.2.le⟩
  obtain ⟨φ, m, hsol_m, hm_s, hΦ_eq⟩ := hsol s hs_Icc μ hμ
  obtain ⟨u, hu_with⟩ := MeanFieldGame.isUnrelaxedMFGSolution_iff.mp hsol_m
  obtain ⟨hu_pure, hm_kolm, -, hφ_bell, -, hu_opt⟩ :=
    MeanFieldGame.isUnrelaxedMFGSolutionWith_iff.mp hu_with
  obtain ⟨hm_cont, hm_simp, -⟩ := MeanFieldGame.solvesUnrelaxedKolmogorovOn_iff.mp hm_kolm
  have hm_deriv := ae_hasDerivAt_of_solvesUnrelaxedKolmogorovOn hG hs.1 hs.2.le le_rfl hu_pure
    hm_kolm
  have hφ_deriv := (hG.bellman_absolutelyContinuousOnInterval_and_ae_hasDerivAt
    hs.1 hs.2.le le_rfl hm_cont hm_simp hφ_bell).2
  have hne_s : ∀ᵐ t ∂volume.restrict (Icc s G.horizon), t ≠ s :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hne_T : ∀ᵐ t ∂volume.restrict (Icc s G.horizon), t ≠ G.horizon :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hgood : ∀ᵐ t ∂volume.restrict (Icc s G.horizon),
      ∃ ξ ∈ G.optimalDriftSet t (m t) (Φ (t, m t)),
        timeDeriv G.horizon Φ t (m t) + G.hamiltonian t (m t) (Φ (t, m t)) =
          -WithLp.toLp 2 ((WithLp.ofLp ξ) ᵥ* simplexMeasureDeriv Φ t (m t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_s, hne_T, hm_deriv, hφ_deriv,
      MeanFieldGame.isOptimalPureControl_iff.mp hu_opt] with t htI hts htT hmd hφd hu_t
    have htoo : t ∈ Ioo s G.horizon := ⟨htI.1.lt_of_ne' hts, htI.2.lt_of_ne htT⟩
    have hm_ev : ∀ᶠ τ in 𝓝 t, m τ ∈ Convex.probSimplex (Fin d) := by
      filter_upwards [Ioo_mem_nhds htoo.1 htoo.2] with τ hτ
      exact hm_simp τ (Ioo_subset_Icc_self hτ)
    have hΦφ_ev : (fun τ ↦ Φ (τ, m τ)) =ᶠ[𝓝 t] φ := by
      filter_upwards [Ioo_mem_nhds htoo.1 htoo.2] with τ hτ
      exact hΦ_eq τ (Ioo_subset_Icc_self hτ)
    have hchain := hΦ.hasDerivAt_comp ⟨hs.1.trans_lt htoo.1, htoo.2⟩ hm_ev hmd
    have hbell_t : HasDerivAt (fun τ ↦ Φ (τ, m τ)) (-G.hamiltonian t (m t) (Φ (t, m t))) t := by
      rw [hΦ_eq t htI]; exact hφd.congr_of_eventuallyEq hΦφ_ev
    have heq_deriv := hchain.unique hbell_t
    refine ⟨WithLp.toLp 2 ((WithLp.ofLp (m t)) ᵥ* G.policyRateMatrix t (m t) (u t)),
      MeanFieldGame.mem_optimalDriftSet_iff_vecMul.mpr
        ⟨u t, fun i ↦ by rw [hΦ_eq t htI]; exact hu_t i, rfl⟩, ?_⟩
    ext k
    have hk := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) heq_deriv
    simp only [PiLp.add_apply, PiLp.neg_apply] at hk ⊢; linarith
  have hex_seq (n : ℕ) : ∃ t ∈ Ioo s (min G.horizon (s + 1 / ((n : ℝ) + 1))),
      ∃ ξ ∈ G.optimalDriftSet t (m t) (Φ (t, m t)),
        timeDeriv G.horizon Φ t (m t) + G.hamiltonian t (m t) (Φ (t, m t)) =
          -WithLp.toLp 2 ((WithLp.ofLp ξ) ᵥ* simplexMeasureDeriv Φ t (m t)) := by
    let b : ℝ := min G.horizon (s + 1 / ((n : ℝ) + 1))
    have hsb : s < b := lt_min hs.2 (lt_add_of_pos_right s (by positivity))
    have hsub : Ioo s b ⊆ Icc s G.horizon :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (min_le_left _ _))
    by_contra hnone; push Not at hnone
    have hsub_null : Ioo s b ⊆ {t : ℝ | ¬ ∃ ξ ∈ G.optimalDriftSet t (m t) (Φ (t, m t)),
        timeDeriv G.horizon Φ t (m t) + G.hamiltonian t (m t) (Φ (t, m t)) =
          -WithLp.toLp 2 ((WithLp.ofLp ξ) ᵥ* simplexMeasureDeriv Φ t (m t))} :=
      fun t ht ⟨ξ, hξm, hξe⟩ ↦ hnone t ht ξ hξm hξe
    have hmeas0 : volume.restrict (Icc s G.horizon) (Ioo s b) = 0 :=
      measure_mono_null hsub_null (ae_iff.mp hgood)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
      Real.volume_Ioo] at hmeas0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsb)).ne' hmeas0
  choose tSeq htSeq_mem htSeq_eq using hex_seq
  have htSeq_sT (n : ℕ) : tSeq n ∈ Icc s G.horizon :=
    ⟨(htSeq_mem n).1.le, (htSeq_mem n).2.le.trans (min_le_left _ _)⟩
  have ht_lim : Tendsto tSeq atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ (htSeq_mem n).1.le) (fun n ↦ (htSeq_mem n).2.le.trans (min_le_right _ _))
  have hm_lim : Tendsto (fun n ↦ m (tSeq n)) atTop (𝓝 μ) := by
    rw [← hm_s]
    exact (hm_cont s (left_mem_Icc.mpr hs.2.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tSeq ht_lim
        (Eventually.of_forall htSeq_sT))
  exact master_eq_of_tendsto hG hΦ (fun n ↦ ⟨hs.1.trans (htSeq_sT n).1, (htSeq_sT n).2⟩)
    (fun n ↦ hm_simp (tSeq n) (htSeq_sT n)) ht_lim hm_lim htSeq_eq

/-- Multivalued classical master equation in terms of `simplexMeasureDeriv`: if `Φ` is
intrinsically $C^1$ on `[0, T] × Σ^d` and realizes an unrelaxed MFG solution from every initial
condition `(t₀, m₀) ∈ [0, T] × Σ^d`, then at every `(s, μ) ∈ [0, T] × Σ^d` there exists an optimal
drift `ξ ∈ G.optimalDriftSet s μ (Φ (s, μ))` satisfying
`∂_s Φ(s, μ) + H(s, μ, Φ(s, μ)) = -ξ ∂_μ Φ(s, μ)`. -/
theorem MeanFieldGame.IsRegular.master_inclusion_simplexDeriv_of_unrelaxed_value
    [MeasurableSpace U] [BorelSpace U] {G : MeanFieldGame d U} (hG : G.IsRegular)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : IsC1OnTimeSimplex G.horizon Φ)
    (hsol : ∀ t₀ ∈ Icc 0 G.horizon, ∀ m₀ ∈ Convex.probSimplex (Fin d),
      ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d),
        G.IsUnrelaxedMFGSolution t₀ m₀ φ m ∧ m t₀ = m₀ ∧
          ∀ t ∈ Icc t₀ G.horizon, Φ (t, m t) = φ t)
    {s : ℝ} (hs : s ∈ Icc 0 G.horizon)
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ Convex.probSimplex (Fin d)) :
    ∃ ξ ∈ G.optimalDriftSet s μ (Φ (s, μ)),
      timeDeriv G.horizon Φ s μ + G.hamiltonian s μ (Φ (s, μ)) =
        -WithLp.toLp 2 ((WithLp.ofLp ξ) ᵥ* simplexMeasureDeriv Φ s μ) := by
  rcases hs.2.lt_or_eq with hs_lt | rfl
  · exact master_inclusion_of_lt_horizon hG hΦ hsol ⟨hs.1, hs_lt⟩ hμ
  · let tSeq : ℕ → ℝ := fun n ↦ G.horizon - G.horizon / ((n : ℝ) + 2)
    have htSeq_Ico (n : ℕ) : tSeq n ∈ Ico 0 G.horizon := by
      have hpos : 0 < G.horizon / ((n : ℝ) + 2) := div_pos hG.horizon_pos (by positivity)
      have hlt : G.horizon / ((n : ℝ) + 2) < G.horizon :=
        div_lt_self hG.horizon_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by linarith, by linarith⟩
    have ht_lim : Tendsto tSeq atTop (𝓝 G.horizon) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have hdiv : Tendsto (fun n : ℕ ↦ G.horizon * (1 / (((n : ℝ) + 1) + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, mul_zero] using
          (tendsto_const_nhds (x := G.horizon)).mul h1
      rw [show tSeq = fun n : ℕ ↦ G.horizon - G.horizon * (1 / (((n : ℝ) + 1) + 1)) by
        ext n; dsimp only [tSeq]; ring]
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    exact master_eq_of_tendsto hG hΦ (fun n ↦ ⟨(htSeq_Ico n).1, (htSeq_Ico n).2.le⟩)
      (fun _ ↦ hμ) ht_lim tendsto_const_nhds
      (fun n ↦ master_inclusion_of_lt_horizon hG hΦ hsol (htSeq_Ico n) hμ)

/-- **Multivalued classical master equation for a smooth unrelaxed value function**: if `Φ`
satisfies `IsC1OnTimeSimplex G.horizon Φ` and realizes an unrelaxed MFG solution from every
initial condition `(t₀, m₀) ∈ [0, T] × Σ^d`, then at every `(s, μ) ∈ [0, T] × Σ^d` and for every
matrix `D` satisfying `HasSimplexMeasureDerivAt Φ s μ D`, there exists
`ξ ∈ G.optimalDriftSet s μ (Φ (s, μ))` such that
`∂_s Φ(s, μ) + H(s, μ, Φ(s, μ)) = -ξ D`. -/
theorem MeanFieldGame.IsRegular.classical_master_inclusion_of_unrelaxed_value
    [MeasurableSpace U] [BorelSpace U] {G : MeanFieldGame d U} (hG : G.IsRegular)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : IsC1OnTimeSimplex G.horizon Φ)
    (hsol : ∀ t₀ ∈ Icc 0 G.horizon, ∀ m₀ ∈ Convex.probSimplex (Fin d),
      ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d),
        G.IsUnrelaxedMFGSolution t₀ m₀ φ m ∧ m t₀ = m₀ ∧
          ∀ t ∈ Icc t₀ G.horizon, Φ (t, m t) = φ t)
    {s : ℝ} (hs : s ∈ Icc 0 G.horizon)
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ Convex.probSimplex (Fin d))
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : HasSimplexMeasureDerivAt Φ s μ D) :
    ∃ ξ ∈ G.optimalDriftSet s μ (Φ (s, μ)),
      timeDeriv G.horizon Φ s μ + G.hamiltonian s μ (Φ (s, μ)) =
        -WithLp.toLp 2 ((WithLp.ofLp ξ) ᵥ* D) := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    hG.master_inclusion_simplexDeriv_of_unrelaxed_value hΦ hsol hs hμ
  have hsum0 := hG.sum_eq_zero_of_mem_optimalDriftSet hs hμ hξ_mem
  have huniq := (hΦ.hasSimplexMeasureDerivAt ⟨hs, hμ⟩).vecMul_eq_of_sum_eq_zero hμ hD hsum0
  exact ⟨ξ, hξ_mem, by rwa [huniq] at hξ_eq⟩

end ClassicalMasterInclusion

/-! ### 4. Unique maximizer, Danskin differentiability of `H`, and single-valued master equation -/

section UniqueArgmaxMasterEquation

/-- Costate Jacobian matrix `(∂H_i / ∂φ_j)(t, m, φ)` of `φ ↦ G.hamiltonian t m φ`, with `(i, j)`
entry given by `fderiv ℝ (G.hamiltonian t m) φ (e_j) i`. -/
def MeanFieldGame.hamiltonianJacobian {d : ℕ} {U : Type*} (G : MeanFieldGame d U)
    (t : ℝ) (m φ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (G.hamiltonian t m) φ (EuclideanSpace.single j 1) i

/-- Definitional expansion of `MeanFieldGame.hamiltonianJacobian`. -/
theorem MeanFieldGame.hamiltonianJacobian_def {d : ℕ} {U : Type*} (G : MeanFieldGame d U)
    (t : ℝ) (m φ : EuclideanSpace ℝ (Fin d)) :
    G.hamiltonianJacobian t m φ =
      Matrix.of fun i j ↦ fderiv ℝ (G.hamiltonian t m) φ (EuclideanSpace.single j 1) i := rfl

@[simp, grind =]
theorem MeanFieldGame.hamiltonianJacobian_apply {d : ℕ} {U : Type*} (G : MeanFieldGame d U)
    (t : ℝ) (m φ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    G.hamiltonianJacobian t m φ i j =
      fderiv ℝ (G.hamiltonian t m) φ (EuclideanSpace.single j 1) i := rfl

/-- Under a unique maximizer tuple `uBar : Fin d → U` at `(s, μ, φ)`, the optimal drift
multifunction `G.optimalDriftSet s μ φ` reduces to the singleton `{μ 𝒬(s, μ, uBar)}`. -/
theorem MeanFieldGame.IsRegular.optimalDriftSet_eq_singleton_of_unique_argmax
    {d : ℕ} {U : Type*} {G : MeanFieldGame d U} {s : ℝ} {μ φ : EuclideanSpace ℝ (Fin d)}
    {uBar : Fin d → U}
    (huBar : ∀ i : Fin d, ∀ u : U,
      G.hamiltonianPre s μ φ i u = G.hamiltonianCoord s μ φ i ↔ u = uBar i) :
    G.optimalDriftSet s μ φ =
      {WithLp.toLp 2 ((WithLp.ofLp μ) ᵥ* G.policyRateMatrix s μ uBar)} := by
  ext ξ
  rw [MeanFieldGame.mem_optimalDriftSet_iff_vecMul, mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨uBar, fun i ↦ (huBar i (uBar i)).mpr rfl, rfl⟩⟩
  rintro ⟨u, hu, rfl⟩
  rw [show u = uBar from funext fun i ↦ (huBar i (u i)).mp (hu i)]

section UniqueArgmaxRegular

variable {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U]

/-- **Danskin differentiability of the coordinate Hamiltonian**: if at `(s, μ, φ)` (`s ∈ [0, T]`,
`μ ∈ Σ^d`) a control `u₀ : U` is the unique maximizer of `G.hamiltonianPre s μ φ i`, then
`φ' ↦ G.hamiltonianCoord s μ φ' i` is Fréchet differentiable at `φ` with derivative
`ψ ↦ ∑ j, Q_{i, j}(s, μ, u₀) ψ_j`. -/
theorem MeanFieldGame.IsRegular.hasFDerivAt_hamiltonianCoord_of_unique_argmax
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s : ℝ} (hs : s ∈ Icc 0 G.horizon)
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ Convex.probSimplex (Fin d))
    (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) {u₀ : U}
    (hu₀ : ∀ u : U, G.hamiltonianPre s μ φ i u = G.hamiltonianCoord s μ φ i ↔ u = u₀) :
    HasFDerivAt (fun φ' ↦ G.hamiltonianCoord s μ φ' i)
      (∑ j : Fin d, G.rateMatrix s μ u₀ i j • EuclideanSpace.proj (𝕜 := ℝ) j) φ := by
  have : Nonempty U := ⟨u₀⟩
  choose uSel huSel using fun φ' : EuclideanSpace ℝ (Fin d) ↦
    hG.exists_mem_argmax_hamiltonianCoord hs hμ φ' i
  let embU : U → Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U :=
    fun u ↦ (⟨s, hs⟩, ⟨μ, hμ⟩, u)
  have hembU : Continuous embU :=
    (continuous_const (y := (⟨s, hs⟩ : Icc (0 : ℝ) G.horizon))).prodMk
      ((continuous_const (y := (⟨μ, hμ⟩ : ↥(Convex.probSimplex (Fin d))))).prodMk continuous_id)
  have hQ_cont (j : Fin d) : Continuous fun u : U ↦ G.rateMatrix s μ u i j :=
    (hG.continuous_rateMatrix i j).comp hembU
  have hg_cont : Continuous fun u : U ↦ G.runningPayoff s i μ u :=
    (hG.continuous_runningPayoff i).comp hembU
  have hgr_closed : IsClosed {q : EuclideanSpace ℝ (Fin d) × U |
      G.hamiltonianPre s μ q.1 i q.2 = G.hamiltonianCoord s μ q.1 i} := by
    refine isClosed_eq ?_ ?_
    · simp only [MeanFieldGame.hamiltonianPre_def]
      exact (continuous_finsetSum _ fun j _ ↦ ((hQ_cont j).comp continuous_snd).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst)).add
        (hg_cont.comp continuous_snd)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (hG.continuous_hamiltonian.comp
          ((continuous_const (y := (⟨s, hs⟩ : Icc (0 : ℝ) G.horizon))).prodMk
            ((continuous_const (y := (⟨μ, hμ⟩ : ↥(Convex.probSimplex (Fin d))))).prodMk
              continuous_fst)))
  have huSel_tend : Tendsto uSel (𝓝 φ) (𝓝 u₀) := by
    by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push Not at hnot
    obtain ⟨ε, hε_pos, hfreq⟩ := hnot
    have hseq_ex (n : ℕ) : ∃ φ' : EuclideanSpace ℝ (Fin d),
        dist φ' φ < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (uSel φ') u₀ := by
      have hball : Metric.ball φ (1 / ((n : ℝ) + 1)) ∈ 𝓝 φ :=
        Metric.ball_mem_nhds φ (by positivity)
      obtain ⟨φ', hφ'_d, hφ'_b⟩ := (hfreq.and_eventually hball).exists
      exact ⟨φ', hφ'_b, hφ'_d⟩
    choose φSeq hφSeq_dist hφSeq_far using hseq_ex
    have hφSeq_lim : Tendsto φSeq atTop (𝓝 φ) :=
      Metric.tendsto_atTop.mpr fun δ hδ ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
        exact ⟨N, fun n hn ↦ (hφSeq_dist n).trans
          (((one_div_le_one_div (by positivity) (by positivity)).mpr
            (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)⟩
    obtain ⟨uInf, -, k, hk_mono, hu_sub⟩ :=
      isCompact_univ.tendsto_subseq (fun n : ℕ ↦ mem_univ (uSel (φSeq n)))
    have hmem_lim := hgr_closed.mem_of_tendsto
      ((hφSeq_lim.comp hk_mono.tendsto_atTop).prodMk_nhds hu_sub)
      (Eventually.of_forall fun n ↦ huSel (φSeq (k n)))
    have huInf_eq : uInf = u₀ := (hu₀ uInf).mp hmem_lim
    have hge : ε ≤ dist uInf u₀ := le_of_tendsto_of_tendsto tendsto_const_nhds
      (hu_sub.dist tendsto_const_nhds) (Eventually.of_forall fun n ↦ hφSeq_far (k n))
    rw [huInf_eq, dist_self] at hge; linarith
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hdiff_zero : Tendsto
      (fun φ' ↦ ∑ j : Fin d, |G.rateMatrix s μ (uSel φ') i j - G.rateMatrix s μ u₀ i j|)
      (𝓝 φ) (𝓝 0) := by
    simpa only [Function.comp_def, Finset.sum_const_zero, sub_self, abs_zero] using
      tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦
        (((hQ_cont j).continuousAt.tendsto.comp huSel_tend).sub
          (tendsto_const_nhds (x := G.rateMatrix s μ u₀ i j))).abs
  filter_upwards [hdiff_zero.eventually (gt_mem_nhds hε)] with φ' hφ'
  rw [Real.norm_eq_abs, show
    (∑ j : Fin d, G.rateMatrix s μ u₀ i j • EuclideanSpace.proj (𝕜 := ℝ) j) (φ' - φ) =
      ∑ j : Fin d, G.rateMatrix s μ u₀ i j * (φ' j - φ j) by simp [smul_eq_mul]]
  have hpre_diff (u : U) : G.hamiltonianPre s μ φ' i u - G.hamiltonianPre s μ φ i u =
      ∑ j : Fin d, G.rateMatrix s μ u i j * (φ' j - φ j) := by
    simp only [MeanFieldGame.hamiltonianPre_def, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
      mul_sub]
  have hlow : 0 ≤ G.hamiltonianCoord s μ φ' i - G.hamiltonianCoord s μ φ i -
      ∑ j : Fin d, G.rateMatrix s μ u₀ i j * (φ' j - φ j) := by
    linarith [hG.hamiltonianPre_le_hamiltonianCoord hs hμ φ' i u₀, (hu₀ u₀).mpr rfl, hpre_diff u₀]
  have hup : G.hamiltonianCoord s μ φ' i - G.hamiltonianCoord s μ φ i -
      ∑ j : Fin d, G.rateMatrix s μ u₀ i j * (φ' j - φ j) ≤ ε * ‖φ' - φ‖ := by
    have hstep : G.hamiltonianCoord s μ φ' i - G.hamiltonianCoord s μ φ i -
          ∑ j : Fin d, G.rateMatrix s μ u₀ i j * (φ' j - φ j) ≤
        ∑ j : Fin d, (G.rateMatrix s μ (uSel φ') i j - G.rateMatrix s μ u₀ i j) * (φ' j - φ j) := by
      have h4 : ∑ j : Fin d, G.rateMatrix s μ (uSel φ') i j * (φ' j - φ j) -
            ∑ j : Fin d, G.rateMatrix s μ u₀ i j * (φ' j - φ j) =
          ∑ j : Fin d,
            (G.rateMatrix s μ (uSel φ') i j - G.rateMatrix s μ u₀ i j) * (φ' j - φ j) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [huSel φ', hG.hamiltonianPre_le_hamiltonianCoord hs hμ φ i (uSel φ'),
        hpre_diff (uSel φ'), h4]
    refine hstep.trans ?_
    calc ∑ j : Fin d, (G.rateMatrix s μ (uSel φ') i j - G.rateMatrix s μ u₀ i j) * (φ' j - φ j)
      _ ≤ ∑ j : Fin d,
            |G.rateMatrix s μ (uSel φ') i j - G.rateMatrix s μ u₀ i j| * ‖φ' - φ‖ :=
          Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans <| by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
                PiLp.norm_apply_le (φ' - φ) j) (abs_nonneg _)
      _ = (∑ j : Fin d, |G.rateMatrix s μ (uSel φ') i j - G.rateMatrix s μ u₀ i j|) * ‖φ' - φ‖ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ε * ‖φ' - φ‖ := mul_le_mul_of_nonneg_right hφ'.le (norm_nonneg _)
  exact abs_le.mpr ⟨by linarith [norm_nonneg (φ' - φ)], hup⟩

/-- **Danskin Fréchet differentiability of the vector Hamiltonian**: if at `(s, μ, φ)`
(`s ∈ [0, T]`, `μ ∈ Σ^d`) `uBar : Fin d → U` is the unique maximizer of
`G.hamiltonianPre s μ φ i` for each `i`, then `G.hamiltonian s μ` is Fréchet differentiable at `φ`
with derivative represented by the matrix `G.policyRateMatrix s μ uBar`. -/
theorem MeanFieldGame.IsRegular.hasFDerivAt_hamiltonian_of_unique_argmax
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s : ℝ} (hs : s ∈ Icc 0 G.horizon)
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ Convex.probSimplex (Fin d))
    (φ : EuclideanSpace ℝ (Fin d)) {uBar : Fin d → U}
    (huBar : ∀ i : Fin d, ∀ u : U,
      G.hamiltonianPre s μ φ i u = G.hamiltonianCoord s μ φ i ↔ u = uBar i) :
    HasFDerivAt (G.hamiltonian s μ)
      (G.policyRateMatrix s μ uBar).toEuclideanLin.toContinuousLinearMap φ := by
  have hpi : HasFDerivAt (fun φ' ↦ G.hamiltonianCoord s μ φ')
      (ContinuousLinearMap.pi fun i : Fin d ↦
        ∑ j : Fin d, G.rateMatrix s μ (uBar i) i j • EuclideanSpace.proj (𝕜 := ℝ) j) φ :=
    hasFDerivAt_pi.mpr fun i ↦
      hG.hasFDerivAt_hamiltonianCoord_of_unique_argmax hs hμ φ i (huBar i)
  have htoLp : HasFDerivAt (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
      (G.hamiltonianCoord s μ φ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt
  refine (htoLp.comp φ hpi).congr_fderiv ?_
  ext ψ i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, smul_eq_mul]

/-- Under a unique maximizer tuple `uBar : Fin d → U` at `(s, μ, φ)`, the costate Jacobian
`G.hamiltonianJacobian s μ φ` equals `G.policyRateMatrix s μ uBar`. -/
theorem MeanFieldGame.IsRegular.hamiltonianJacobian_eq_of_unique_argmax
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s : ℝ} (hs : s ∈ Icc 0 G.horizon)
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ Convex.probSimplex (Fin d))
    (φ : EuclideanSpace ℝ (Fin d)) {uBar : Fin d → U}
    (huBar : ∀ i : Fin d, ∀ u : U,
      G.hamiltonianPre s μ φ i u = G.hamiltonianCoord s μ φ i ↔ u = uBar i) :
    G.hamiltonianJacobian s μ φ = G.policyRateMatrix s μ uBar := by
  have hf := (hG.hasFDerivAt_hamiltonian_of_unique_argmax hs hμ φ huBar).fderiv
  ext i j
  rw [MeanFieldGame.hamiltonianJacobian_apply, hf]
  change (WithLp.toLp 2
      (G.policyRateMatrix s μ uBar *ᵥ WithLp.ofLp (EuclideanSpace.single j 1))) i =
    G.policyRateMatrix s μ uBar i j
  simp only [Matrix.mulVec, dotProduct, PiLp.single_apply]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
  simp

/-- **Single-valued classical master equation under a unique pre-Hamiltonian maximizer**: when
`uBar : Fin d → U` uniquely maximizes `G.hamiltonianPre s μ (Φ (s, μ)) i` for each `i`, the
multivalued master inclusion collapses to the single-valued PDE
`∂_s Φ(s, μ) + H(s, μ, Φ(s, μ)) + μ (∂_φ H(s, μ, Φ(s, μ))) D = 0`. -/
theorem MeanFieldGame.IsRegular.classical_master_eq_of_unique_argmax
    [MeasurableSpace U] [BorelSpace U] {G : MeanFieldGame d U} (hG : G.IsRegular)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : IsC1OnTimeSimplex G.horizon Φ)
    (hsol : ∀ t₀ ∈ Icc 0 G.horizon, ∀ m₀ ∈ Convex.probSimplex (Fin d),
      ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d),
        G.IsUnrelaxedMFGSolution t₀ m₀ φ m ∧ m t₀ = m₀ ∧
          ∀ t ∈ Icc t₀ G.horizon, Φ (t, m t) = φ t)
    {s : ℝ} (hs : s ∈ Icc 0 G.horizon) {μ : EuclideanSpace ℝ (Fin d)}
    (hμ : μ ∈ Convex.probSimplex (Fin d)) {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : HasSimplexMeasureDerivAt Φ s μ D) {uBar : Fin d → U}
    (huBar : ∀ i : Fin d, ∀ u : U,
      G.hamiltonianPre s μ (Φ (s, μ)) i u = G.hamiltonianCoord s μ (Φ (s, μ)) i ↔ u = uBar i) :
    timeDeriv G.horizon Φ s μ + G.hamiltonian s μ (Φ (s, μ)) +
      WithLp.toLp 2 ((WithLp.ofLp μ) ᵥ* (G.hamiltonianJacobian s μ (Φ (s, μ)) * D)) = 0 ∧
    timeDeriv G.horizon Φ s μ + G.hamiltonian s μ (Φ (s, μ)) +
      WithLp.toLp 2 (((WithLp.ofLp μ) ᵥ* G.policyRateMatrix s μ uBar) ᵥ* D) = 0 := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hG.classical_master_inclusion_of_unrelaxed_value hΦ hsol hs hμ hD
  rw [MeanFieldGame.IsRegular.optimalDriftSet_eq_singleton_of_unique_argmax huBar,
    mem_singleton_iff] at hξ_mem
  subst hξ_mem
  have hjac := hG.hamiltonianJacobian_eq_of_unique_argmax hs hμ (Φ (s, μ)) huBar
  have heq₂ : timeDeriv G.horizon Φ s μ + G.hamiltonian s μ (Φ (s, μ)) +
      WithLp.toLp 2 (((WithLp.ofLp μ) ᵥ* G.policyRateMatrix s μ uBar) ᵥ* D) = 0 := by
    rw [hξ_eq]; exact neg_add_cancel _
  exact ⟨by rwa [hjac, ← Matrix.vecMul_vecMul], heq₂⟩

/-- Intrinsic formulation of the single-valued classical master equation under `∃! u` maximizing
the coordinate pre-Hamiltonian at `(s, μ, Φ (s, μ))`. -/
theorem MeanFieldGame.IsRegular.classical_master_eq_of_existsUnique_argmax
    [MeasurableSpace U] [BorelSpace U] {G : MeanFieldGame d U} (hG : G.IsRegular)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : IsC1OnTimeSimplex G.horizon Φ)
    (hsol : ∀ t₀ ∈ Icc 0 G.horizon, ∀ m₀ ∈ Convex.probSimplex (Fin d),
      ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d),
        G.IsUnrelaxedMFGSolution t₀ m₀ φ m ∧ m t₀ = m₀ ∧
          ∀ t ∈ Icc t₀ G.horizon, Φ (t, m t) = φ t)
    {s : ℝ} (hs : s ∈ Icc 0 G.horizon) {μ : EuclideanSpace ℝ (Fin d)}
    (hμ : μ ∈ Convex.probSimplex (Fin d)) {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : HasSimplexMeasureDerivAt Φ s μ D)
    (huniq : ∀ i : Fin d, ∃! u : U,
      G.hamiltonianPre s μ (Φ (s, μ)) i u = G.hamiltonianCoord s μ (Φ (s, μ)) i) :
    DifferentiableAt ℝ (G.hamiltonian s μ) (Φ (s, μ)) ∧
      timeDeriv G.horizon Φ s μ + G.hamiltonian s μ (Φ (s, μ)) +
        WithLp.toLp 2 ((WithLp.ofLp μ) ᵥ* (G.hamiltonianJacobian s μ (Φ (s, μ)) * D)) = 0 := by
  choose uBar huBar_eq huBar_uniq using huniq
  have huBar : ∀ i : Fin d, ∀ u : U,
      G.hamiltonianPre s μ (Φ (s, μ)) i u = G.hamiltonianCoord s μ (Φ (s, μ)) i ↔ u = uBar i :=
    fun i u ↦ ⟨huBar_uniq i u, fun h ↦ h ▸ huBar_eq i⟩
  exact ⟨(hG.hasFDerivAt_hamiltonian_of_unique_argmax hs hμ (Φ (s, μ)) huBar).differentiableAt,
    (hG.classical_master_eq_of_unique_argmax hΦ hsol hs hμ hD huBar).1⟩

end UniqueArgmaxRegular

end UniqueArgmaxMasterEquation

/-! ### 5. Closed-form two-state smooth master benchmark -/

section MasterBenchmark

/-- Non-degenerate regular two-state mean field game on `U = Icc (0 : ℝ) 1` with horizon `T = 1`,
controlled symmetric switching rates `Q(u) = [[-u, u], [u, -u]]`, strictly concave distribution-
dependent running payoff `g(t, i, m, u) = -(u - 1/2)^2 + m_0`, and terminal payoff `σ(i, m) = m_0`.
-/
def twoStateMasterMFG : MeanFieldGame 2 (Icc (0 : ℝ) 1) where
  horizon := 1
  rateMatrix _ _ u := Matrix.of fun i j ↦ if i = j then -u.1 else u.1
  runningPayoff _ _ m u := -(u.1 - 1 / 2) ^ 2 + m 0
  terminalPayoff _ m := m 0

/-- Definitional expansion of `twoStateMasterMFG`. -/
theorem twoStateMasterMFG_def :
    twoStateMasterMFG =
      { horizon := 1
        rateMatrix := fun _ _ u ↦ Matrix.of fun i j ↦ if i = j then -u.1 else u.1
        runningPayoff := fun _ _ m u ↦ -(u.1 - 1 / 2) ^ 2 + m 0
        terminalPayoff := fun _ m ↦ m 0 } := rfl

/-- `twoStateMasterMFG` satisfies all standing regularity conditions `MeanFieldGame.IsRegular`. -/
theorem isRegular_twoStateMasterMFG : twoStateMasterMFG.IsRegular := by
  refine ⟨by norm_num [twoStateMasterMFG], ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ u
    refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp only [twoStateMasterMFG, Matrix.of_apply, hij, ↓reduceIte]; exact u.2.1
    · fin_cases i <;> simp [twoStateMasterMFG, Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [twoStateMasterMFG, Matrix.of_apply, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, one_ne_zero, zero_ne_one, ↓reduceIte]
    · exact (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).neg
    · exact continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    · exact continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    · exact (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).neg
  · intro _
    simp only [twoStateMasterMFG]
    exact (((continuous_subtype_val.comp (continuous_snd.comp continuous_snd) |>.sub
      continuous_const).pow 2).neg).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  · intro _; exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val
  · refine ⟨1, fun _ _ _ _ _ ↦ LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by
        simp [twoStateMasterMFG],
      fun _ _ _ _ ↦ LipschitzOnWith.of_dist_le_mul fun m₁ _ m₂ _ ↦ ?_⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    simp only [twoStateMasterMFG]
    rw [show (-(_ - 1 / 2) ^ 2 + m₁ 0) - (-(_ - 1 / 2) ^ 2 + m₂ 0) = m₁ 0 - m₂ 0 by ring]
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (m₁ - m₂) 0

/-- Explicit smooth master value function `Φ_i(s, μ) = (1 - s) / 2 + μ_0` of `twoStateMasterMFG`.
-/
def twoStateMasterValue (p : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 - p.1) / 2 + p.2 0)

/-- Definitional expansion of `twoStateMasterValue`. -/
theorem twoStateMasterValue_def (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    twoStateMasterValue p = WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 - p.1) / 2 + p.2 0) := rfl

@[simp, grind =]
theorem twoStateMasterValue_apply (p : ℝ × EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    twoStateMasterValue p i = (1 - p.1) / 2 + p.2 0 := rfl

/-- `twoStateMasterValue` satisfies `IsC1OnTimeSimplex twoStateMasterMFG.horizon`. -/
theorem isC1OnTimeSimplex_twoStateMasterValue :
    IsC1OnTimeSimplex twoStateMasterMFG.horizon twoStateMasterValue := by
  refine ContDiff.isC1OnTimeSimplex ?_
  have hpi : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fun _ : Fin 2 ↦ (1 - p.1) / 2 + p.2 0) :=
    contDiff_pi.mpr fun _ ↦ ((contDiff_const.sub contDiff_fst).div_const 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hpi

private lemma hamiltonianCoord_twoStateMasterMFG_of_eq {t : ℝ} {m φ : EuclideanSpace ℝ (Fin 2)}
    (hφ : φ 0 = φ 1) (i : Fin 2) :
    twoStateMasterMFG.hamiltonianCoord t m φ i = m 0 ∧
      ∀ u : Icc (0 : ℝ) 1,
        twoStateMasterMFG.hamiltonianPre t m φ i u = twoStateMasterMFG.hamiltonianCoord t m φ i ↔
          u = ⟨1 / 2, by norm_num⟩ := by
  have hpre (u : Icc (0 : ℝ) 1) :
      twoStateMasterMFG.hamiltonianPre t m φ i u = -(u.1 - 1 / 2) ^ 2 + m 0 := by
    fin_cases i <;> simp [MeanFieldGame.hamiltonianPre_def, twoStateMasterMFG, Fin.sum_univ_two, hφ]
  let uHalf : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hmax : twoStateMasterMFG.hamiltonianCoord t m φ i = m 0 := by
    rw [MeanFieldGame.hamiltonianCoord_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨twoStateMasterMFG.hamiltonianPre t m φ i uHalf,
        mem_image_of_mem _ (mem_univ uHalf)⟩ ?_
      rintro _ ⟨u, -, rfl⟩; rw [hpre u]; nlinarith [sq_nonneg (u.1 - 1 / 2)]
    · have hbd : BddAbove (twoStateMasterMFG.hamiltonianPre t m φ i '' Set.univ) :=
        ⟨m 0, by rintro _ ⟨u, -, rfl⟩; rw [hpre u]; nlinarith [sq_nonneg (u.1 - 1 / 2)]⟩
      have hle := le_csSup hbd (mem_image_of_mem _ (mem_univ uHalf))
      have heval : twoStateMasterMFG.hamiltonianPre t m φ i uHalf = m 0 := by
        rw [hpre uHalf]; dsimp only [uHalf]; ring
      linarith
  refine ⟨hmax, fun u ↦ ?_⟩
  rw [hpre u, hmax]
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by rw [h]; dsimp only [uHalf]; ring⟩
  have hsub : u.1 - 1 / 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  dsimp only [uHalf]; linarith

/-- Joint inhabitation witness for `classical_master_inclusion_of_unrelaxed_value`: from every
`(t₀, m₀) ∈ [0, 1] × Σ^2`, `twoStateMasterMFG` admits an explicit unrelaxed MFG solution `(φ, m)`
with `twoStateMasterValue (t, m t) = φ t` on `[t₀, 1]`. -/
theorem exists_unrelaxedMFGSolution_twoStateMasterMFG
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 twoStateMasterMFG.horizon)
    {m₀ : EuclideanSpace ℝ (Fin 2)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin 2)) :
    ∃ φ m : ℝ → EuclideanSpace ℝ (Fin 2),
      twoStateMasterMFG.IsUnrelaxedMFGSolution t₀ m₀ φ m ∧ m t₀ = m₀ ∧
        ∀ t ∈ Icc t₀ twoStateMasterMFG.horizon, twoStateMasterValue (t, m t) = φ t := by
  let m : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ 1 / 2 + (m₀ i - 1 / 2) * Real.exp (-(t - t₀)))
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ twoStateMasterValue (t, m t)
  let uConst : ℝ → Fin 2 → Icc (0 : ℝ) 1 := fun _ _ ↦ ⟨1 / 2, by norm_num⟩
  have hm₀_nn := (Convex.mem_probSimplex_iff.mp hm₀).1
  have hm₀_sum : m₀ 0 + m₀ 1 = 1 := by
    simpa only [Fin.sum_univ_two] using (Convex.mem_probSimplex_iff.mp hm₀).2
  have hm_init : m t₀ = m₀ := by ext i; simp [m]
  have hm_cont : Continuous m := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
    continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_id.sub continuous_const).neg))))
  have hφ_cont : Continuous φ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
    ((continuous_const.sub continuous_id).div_const 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hm_cont))
  have hsum_m (τ : ℝ) : m τ 0 + m τ 1 = 1 := by
    change (1 / 2 + (m₀ 0 - 1 / 2) * Real.exp (-(τ - t₀))) +
      (1 / 2 + (m₀ 1 - 1 / 2) * Real.exp (-(τ - t₀))) = 1
    calc (1 / 2 + (m₀ 0 - 1 / 2) * Real.exp (-(τ - t₀))) +
          (1 / 2 + (m₀ 1 - 1 / 2) * Real.exp (-(τ - t₀)))
      _ = 1 + (m₀ 0 + m₀ 1 - 1) * Real.exp (-(τ - t₀)) := by ring
      _ = 1 := by rw [hm₀_sum]; ring
  have hm_simp : ∀ t ∈ Icc t₀ twoStateMasterMFG.horizon, m t ∈ Convex.probSimplex (Fin 2) :=
    fun t ht ↦ Convex.mem_probSimplex_iff.mpr ⟨fun i ↦ by
      have hexp_pos : 0 < Real.exp (-(t - t₀)) := Real.exp_pos _
      have hexp_le : Real.exp (-(t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      change 0 ≤ 1 / 2 + (m₀ i - 1 / 2) * Real.exp (-(t - t₀))
      nlinarith [hm₀_nn i], by simpa only [Fin.sum_univ_two] using hsum_m t⟩
  have hm_deriv_all (τ : ℝ) (j : Fin 2) : HasDerivAt (fun s ↦ m s j) (1 / 2 - m τ j) τ := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(s - t₀)) (-1) τ :=
      (((hasDerivAt_id τ).sub_const t₀).neg).congr_deriv rfl
    have hd2 := ((Real.hasDerivAt_exp _).comp τ hd1).const_mul (m₀ j - 1 / 2) |>.const_add (1 / 2)
    exact hd2.congr_deriv (by dsimp only [m]; ring)
  refine ⟨φ, m, MeanFieldGame.isUnrelaxedMFGSolution_iff.mpr ⟨uConst,
    MeanFieldGame.isUnrelaxedMFGSolutionWith_iff.mpr ⟨isPureStrategyOn_iff.mpr fun _ ↦
      measurable_const, ?_, hm_init, ?_, ?_, ?_⟩⟩, hm_init, fun _ _ ↦ rfl⟩
  · refine MeanFieldGame.solvesUnrelaxedKolmogorovOn_iff.mpr
      ⟨hm_cont.continuousOn, hm_simp, fun t ht j ↦ ?_⟩
    have hrhs_eq (τ : ℝ) :
        (∑ i : Fin 2, m τ i * twoStateMasterMFG.policyRateMatrix τ (m τ) (uConst τ) i j) =
          1 / 2 - m τ j := by
      fin_cases j <;> simp only [Fin.sum_univ_two, MeanFieldGame.policyRateMatrix_apply,
        twoStateMasterMFG, uConst, Matrix.of_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        one_ne_zero, zero_ne_one, ↓reduceIte] <;> linarith [hsum_m τ]
    simp_rw [hrhs_eq]
    have hcont_rhs : Continuous fun τ : ℝ ↦ 1 / 2 - m τ j :=
      continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hm_cont)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hm_deriv_all s j) (hcont_rhs.intervalIntegrable t₀ t)
    linarith
  · refine MeanFieldGame.solvesBellmanOn_iff.mpr ⟨hφ_cont.continuousOn, fun t ht ↦ ?_⟩
    ext i
    have hH_coord (τ : ℝ) : twoStateMasterMFG.hamiltonian τ (m τ) (φ τ) i = m τ 0 := by
      rw [MeanFieldGame.hamiltonian_apply]
      exact (hamiltonianCoord_twoStateMasterMFG_of_eq (by simp [φ]) i).1
    have h_ii : IntervalIntegrable (fun τ ↦ twoStateMasterMFG.hamiltonian τ (m τ) (φ τ))
        volume t twoStateMasterMFG.horizon :=
      ((isRegular_twoStateMasterMFG.continuousOn_hamiltonian_comp ht₀.1 le_rfl
        hm_cont.continuousOn hm_simp hφ_cont.continuousOn).mono
        (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    rw [PiLp.add_apply]
    change φ t i = φ twoStateMasterMFG.horizon i +
      (EuclideanSpace.proj (𝕜 := ℝ) i)
        (∫ τ in t..twoStateMasterMFG.horizon, twoStateMasterMFG.hamiltonian τ (m τ) (φ τ))
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm h_ii]
    change φ t i = φ 1 i + ∫ τ in t..(1 : ℝ), twoStateMasterMFG.hamiltonian τ (m τ) (φ τ) i
    simp_rw [hH_coord]
    have hφ_deriv (τ : ℝ) : HasDerivAt (fun s ↦ φ s i) (-m τ 0) τ := by
      have hd_lin : HasDerivAt (fun s : ℝ ↦ (1 - s) / 2) (-1 / 2) τ :=
        (((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).div_const 2).congr_deriv (by ring)
      exact (hd_lin.add (hm_deriv_all τ 0)).congr_deriv (by ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s)
      (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hm_cont).neg.intervalIntegrable t 1)
    rw [intervalIntegral.integral_neg] at hint; linarith
  · ext i; simp [φ, twoStateMasterMFG, MeanFieldGame.terminalVec_apply]
  · exact MeanFieldGame.isOptimalPureControl_iff.mpr (Eventually.of_forall fun t i ↦
      ((hamiltonianCoord_twoStateMasterMFG_of_eq (by simp [φ]) i).2 (uConst t i)).mpr rfl)

/-- Concrete verification of the single-valued classical master equation on `twoStateMasterMFG` and
`twoStateMasterValue` across all `(s, μ) ∈ [0, 1] × Σ^2`. -/
theorem classical_master_eq_twoStateMasterMFG
    {s : ℝ} (hs : s ∈ Icc 0 twoStateMasterMFG.horizon)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ Convex.probSimplex (Fin 2)) :
    DifferentiableAt ℝ (twoStateMasterMFG.hamiltonian s μ) (twoStateMasterValue (s, μ)) ∧
      timeDeriv twoStateMasterMFG.horizon twoStateMasterValue s μ +
        twoStateMasterMFG.hamiltonian s μ (twoStateMasterValue (s, μ)) +
        WithLp.toLp 2 ((WithLp.ofLp μ) ᵥ*
          (twoStateMasterMFG.hamiltonianJacobian s μ (twoStateMasterValue (s, μ)) *
            simplexMeasureDeriv twoStateMasterValue s μ)) = 0 := by
  refine isRegular_twoStateMasterMFG.classical_master_eq_of_existsUnique_argmax
    isC1OnTimeSimplex_twoStateMasterValue
    (fun _ ht₀ _ hm₀ ↦ exists_unrelaxedMFGSolution_twoStateMasterMFG ht₀ hm₀)
    hs hμ (isC1OnTimeSimplex_twoStateMasterValue.hasSimplexMeasureDerivAt ⟨hs, hμ⟩) fun i ↦ ?_
  exact ⟨⟨1 / 2, by norm_num⟩,
    ((hamiltonianCoord_twoStateMasterMFG_of_eq (by simp) i).2 _).mpr rfl,
    fun u hu ↦ ((hamiltonianCoord_twoStateMasterMFG_of_eq (by simp) i).2 u).mp hu⟩

end MasterBenchmark

end Papers.arxiv_2103_07493
