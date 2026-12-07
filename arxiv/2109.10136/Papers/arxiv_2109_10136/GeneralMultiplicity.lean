module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.SiegelShidlovsky.NilssonMultiplicity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology

/-!
# General Nilsson-Class Multiplicity Estimate

This module formalizes the multi-point differential-Galois multiplicity estimate of Section 2.3
(`arXiv:2109.10136v3`, Theorem 3) together with the analytic bridge from small open disks centered
at finite points `σ₀ ∈ ℂ` to punctured angular sectors. All declarations in this module are proved
under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

1. **Nonsingular-disk to sectorial-Nilsson bridge**:
   Proves that whenever a family of analytic functions or remainder forms `remFn S (Y j)` of
   analytic solutions of `Y' = A Y` is `ℂ`-linearly independent on an open disk
   `Metric.ball σ₀ ε` (`0 < ε`), its restriction to any nonempty open subsector
   `sectorSet (some σ₀) (Real.log ε) θ₁ θ₂` (`θ₁ < θ₂`) remains `ℂ`-linearly independent by the
   identity principle for analytic functions, belongs to the sectorial Nilsson class
   `IsNilssonSector`, and has `nilssonOrder` equal to the finite analytic vanishing order
   `analyticOrderNatAt` at `σ₀`.
2. **General multi-point multiplicity estimate (`theorem_three_multiplicity_estimate`)**:
   Establishes the general bound on the sum of sectorial Nilsson vanishing orders across a finite
   set `S_pts ⊂ OnePoint ℂ` containing `∞` (`none`) for arbitrary `N × N` rational differential
   systems `Y' = A Y` (including irregular singularities), via
   `SiegelShidlovsky.bertrand_beukers_fischler_multiplicity` (proved in `PaperLib` under standard
   Lean axioms). The strictly lower-triangular Fuchsian case used in Section 4.5 is also proved
   independently in `ShidlovskyMultiplicity.lean`.

## Main declarations

- **Disk-to-sector restriction and vanishing-order bridge**:
  `Papers.arxiv_2109_10136.sectorSet_some_log_subset_ball`,
  `Papers.arxiv_2109_10136.isAnalyticVecSolution_mono`,
  `Papers.arxiv_2109_10136.annihilatesOn_mono`,
  `Papers.arxiv_2109_10136.analyticOnNhd_remFn`,
  `Papers.arxiv_2109_10136.linearIndependent_domRestrict_of_analyticOnNhd`,
  `Papers.arxiv_2109_10136.linearIndependent_sectorSet_of_analyticOn_ball`,
  `Papers.arxiv_2109_10136.isNilssonSector_and_order_of_analyticOn_ball`,
  `Papers.arxiv_2109_10136.remFn_sector_of_analyticVecSolution_ball`.
- **Multi-point multiplicity estimate**:
  `Papers.arxiv_2109_10136.theorem_three_multiplicity_estimate`.

## Source correspondence

- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`):
  - Section 2.3 (Theorem 3, lines 569–596):
    remainder functions $R(Y)(z) = \sum_{i=0}^{N-1} S_i(z) y_i(z)$, Nilsson-class and open-disk
    linear independence hypotheses at $\sigma \in \Sigma$, and the multiplicity bound
    $\sum_{\sigma \in \Sigma} \sum_{j \in J_\sigma} \mathrm{ord}_\sigma(R(Y_j)) \le
    (m + 1)(\mu - \mathrm{Card}\, J_\infty) + c_1$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_10136

open Filter Set SiegelShidlovsky
open scoped Topology

/-! ### Part 1: Nonsingular-Disk to Sectorial-Nilsson Bridge -/

section NonsingularDiskBridge

/-- At a finite point `σ₀ ∈ ℂ`, the punctured sector of logarithmic radius `Real.log ε` (`0 < ε`)
is contained in the open disk `Metric.ball σ₀ ε`. -/
theorem sectorSet_some_log_subset_ball (σ₀ : ℂ) {ε : ℝ} (hε : 0 < ε) (θ₁ θ₂ : ℝ) :
    sectorSet (some σ₀) (Real.log ε) θ₁ θ₂ ⊆ Metric.ball σ₀ ε := by
  simpa only [Real.exp_log hε] using sectorSet_subset_ball σ₀ (Real.log ε) θ₁ θ₂

/-- Restriction of an analytic vector solution of `Y' = A Y` from `V` to any subset `U ⊆ V`. -/
theorem isAnalyticVecSolution_mono {N : ℕ} {A : Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {U V : Set ℂ} (hUV : U ⊆ V) {Y : ℂ → Fin N → ℂ}
    (hY : IsAnalyticVecSolution A V Y) :
    IsAnalyticVecSolution A U Y := by
  rcases isAnalyticVecSolution_iff.mp hY with ⟨hden, han, hder⟩
  exact isAnalyticVecSolution_iff.mpr
    ⟨fun z hz ↦ hden z (hUV hz),
     fun i ↦ (han i).mono hUV,
     fun z hz ↦ hder z (hUV hz)⟩

/-- Restriction of operator annihilation `AnnihilatesOn L V f` to any subset `U ⊆ V`. -/
theorem annihilatesOn_mono {L : ComplexRatDiffOp} {U V : Set ℂ} (hUV : U ⊆ V) {f : ℂ → ℂ}
    (hf : AnnihilatesOn L V f) :
    AnnihilatesOn L U f := by
  rw [annihilatesOn_iff] at hf ⊢
  exact fun z hz ↦ hf z (hUV hz)

private lemma analyticAt_polynomial_eval (P : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ P.eval w) z := by
  have hfun : (fun w : ℂ ↦ P.eval w) = fun w ↦ ∑ k ∈ P.support, P.coeff k * w ^ k :=
    funext fun w ↦ Polynomial.eval_eq_sum
  rw [hfun]
  exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (analyticAt_id.pow k)

/-- If every component of `Y : ℂ → Fin N → ℂ` is complex-analytic on `U`, then the linear-form
remainder `remFn S Y` is complex-analytic on `U`. -/
theorem analyticOnNhd_remFn {N : ℕ} (S : Fin N → Polynomial ℂ) {U : Set ℂ}
    {Y : ℂ → Fin N → ℂ} (hY : ∀ i : Fin N, AnalyticOnNhd ℂ (fun z ↦ Y z i) U) :
    AnalyticOnNhd ℂ (remFn S Y) U := by
  intro z hz
  rw [remFn_def]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦
    (analyticAt_polynomial_eval (S i) z).mul (hY i z hz)

/-- Identity-principle transfer of `ℂ`-linear independence: if `V ⊆ ℂ` is preconnected, `U ⊆ V`
is nonempty and open, and `f : J → ℂ → ℂ` is a family of functions complex-analytic on `V` whose
restrictions to `V` are `ℂ`-linearly independent, then their restrictions to `U` remain
`ℂ`-linearly independent. -/
theorem linearIndependent_domRestrict_of_analyticOnNhd {J : Type*} {U V : Set ℂ}
    (hUV : U ⊆ V) (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hV_conn : IsPreconnected V)
    {f : J → ℂ → ℂ} (hf : ∀ j : J, AnalyticOnNhd ℂ (f j) V)
    (hLI : LinearIndependent ℂ (fun j : J ↦ Set.domRestrict V (f j))) :
    LinearIndependent ℂ (fun j : J ↦ Set.domRestrict U (f j)) := by
  rw [linearIndependent_iff'] at hLI ⊢
  intro s c hsum
  apply hLI s c
  let F : ℂ → ℂ := fun z ↦ ∑ j ∈ s, c j * f j z
  have hF_an : AnalyticOnNhd ℂ F V := fun z hz ↦
    Finset.analyticAt_fun_sum s fun j _ ↦ analyticAt_const.mul (hf j z hz)
  have hF_zero_U : ∀ u ∈ U, F u = 0 := fun u hu ↦ by
    have hu_eval := congr_fun hsum ⟨u, hu⟩
    simpa only [F, Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
      Pi.zero_apply] using hu_eval
  obtain ⟨z₀, hz₀U⟩ := hU_ne
  have hF_ev : F =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hU_open.mem_nhds hz₀U] with u hu
    exact hF_zero_U u hu
  have hF_zero_V : EqOn F 0 V :=
    hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV_conn (hUV hz₀U) hF_ev
  ext ⟨z, hz⟩
  simpa only [F, Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
    Pi.zero_apply] using hF_zero_V hz

/-- If a family `f : J → ℂ → ℂ` of analytic functions on `Metric.ball σ₀ ε` (`0 < ε`) is
`ℂ`-linearly independent on `Metric.ball σ₀ ε`, then its restrictions to any nonempty open
subsector `sectorSet (some σ₀) (Real.log ε) θ₁ θ₂` (`θ₁ < θ₂`) are `ℂ`-linearly independent. -/
theorem linearIndependent_sectorSet_of_analyticOn_ball {J : Type*} {σ₀ : ℂ} {ε θ₁ θ₂ : ℝ}
    (hε : 0 < ε) (hθ : θ₁ < θ₂) {f : J → ℂ → ℂ}
    (hf : ∀ j : J, AnalyticOnNhd ℂ (f j) (Metric.ball σ₀ ε))
    (hLI : LinearIndependent ℂ (fun j : J ↦ Set.domRestrict (Metric.ball σ₀ ε) (f j))) :
    LinearIndependent ℂ
      (fun j : J ↦ Set.domRestrict (sectorSet (some σ₀) (Real.log ε) θ₁ θ₂) (f j)) :=
  linearIndependent_domRestrict_of_analyticOnNhd
    (sectorSet_some_log_subset_ball σ₀ hε θ₁ θ₂)
    (isOpen_sectorSet (some σ₀) (Real.log ε) θ₁ θ₂)
    (sectorSet_nonempty (some σ₀) hθ)
    (convex_ball σ₀ ε).isPreconnected hf hLI

/-- Nonsingular-disk Nilsson-class and vanishing-order bridge: if `f : J → ℂ → ℂ` is complex-
analytic and `ℂ`-linearly independent on `Metric.ball σ₀ ε` (`0 < ε`), then for every `j : J`
and any angular bounds `θ₁ < θ₂`, `f j` has finite analytic vanishing order at `σ₀`, belongs to
`IsNilssonSector (some σ₀) (Real.log ε) θ₁ θ₂`, and has sectorial Nilsson order equal to
`(analyticOrderNatAt (f j) σ₀ : ℝ)`. -/
theorem isNilssonSector_and_order_of_analyticOn_ball {J : Type*} {σ₀ : ℂ} {ε θ₁ θ₂ : ℝ}
    (hε : 0 < ε) (hθ : θ₁ < θ₂) {f : J → ℂ → ℂ}
    (hf : ∀ j : J, AnalyticOnNhd ℂ (f j) (Metric.ball σ₀ ε))
    (hLI : LinearIndependent ℂ (fun j : J ↦ Set.domRestrict (Metric.ball σ₀ ε) (f j))) (j : J) :
    analyticOrderAt (f j) σ₀ ≠ ⊤ ∧
      IsNilssonSector (some σ₀) (Real.log ε) θ₁ θ₂ (f j) ∧
      nilssonOrder (some σ₀) (Real.log ε) θ₁ θ₂ (f j) =
        (analyticOrderNatAt (f j) σ₀ : ℝ) := by
  have hne : analyticOrderAt (f j) σ₀ ≠ ⊤ := by
    intro htop
    have hzero_V : EqOn (f j) 0 (Metric.ball σ₀ ε) :=
      (hf j).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball σ₀ ε).isPreconnected (Metric.mem_ball_self hε)
        (analyticOrderAt_eq_top.mp htop)
    have hdom_zero : Set.domRestrict (Metric.ball σ₀ ε) (f j) = 0 := by
      ext ⟨z, hz⟩
      exact hzero_V hz
    exact hLI.ne_zero j hdom_zero
  have hd : analyticOrderAt (f j) σ₀ = (analyticOrderNatAt (f j) σ₀ : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hne).symm
  have hf_exp : AnalyticOnNhd ℂ (f j) (Metric.ball σ₀ (Real.exp (Real.log ε))) := by
    rw [Real.exp_log hε]; exact hf j
  exact ⟨hne, isNilssonSector_of_analyticOrderAt θ₁ θ₂ hf_exp hd,
    nilssonOrder_eq_of_analyticOrderAt hf_exp hd hθ⟩

/-- Complete nonsingular-disk bridge for differential system solutions: if `(Y j)_{j : J}` are
analytic vector solutions of `Y' = A Y` on `Metric.ball σ₀ ε` (`0 < ε`) whose remainders
`remFn S (Y j)` are `ℂ`-linearly independent on `Metric.ball σ₀ ε`, then on any open subsector
`sectorSet (some σ₀) (Real.log ε) θ₁ θ₂` (`θ₁ < θ₂`), the solutions restrict to analytic vector
solutions, their remainders belong to `IsNilssonSector`, remain `ℂ`-linearly independent on the
sector, and satisfy `nilssonOrder = analyticOrderNatAt`. -/
theorem remFn_sector_of_analyticVecSolution_ball {J : Type*} {N : ℕ}
    {A : Matrix (Fin N) (Fin N) (RatFunc ℂ)} (S : Fin N → Polynomial ℂ)
    {σ₀ : ℂ} {ε θ₁ θ₂ : ℝ} (hε : 0 < ε) (hθ : θ₁ < θ₂)
    {Y : J → ℂ → Fin N → ℂ}
    (hSol : ∀ j : J, IsAnalyticVecSolution A (Metric.ball σ₀ ε) (Y j))
    (hLI : LinearIndependent ℂ
      (fun j : J ↦ Set.domRestrict (Metric.ball σ₀ ε) (remFn S (Y j)))) :
    (∀ j : J,
      IsAnalyticVecSolution A (sectorSet (some σ₀) (Real.log ε) θ₁ θ₂) (Y j)) ∧
    (∀ j : J, IsNilssonSector (some σ₀) (Real.log ε) θ₁ θ₂ (remFn S (Y j))) ∧
    LinearIndependent ℂ
      (fun j : J ↦
        Set.domRestrict (sectorSet (some σ₀) (Real.log ε) θ₁ θ₂) (remFn S (Y j))) ∧
    (∀ j : J,
      nilssonOrder (some σ₀) (Real.log ε) θ₁ θ₂ (remFn S (Y j)) =
        (analyticOrderNatAt (remFn S (Y j)) σ₀ : ℝ)) := by
  have hRemAn : ∀ j : J, AnalyticOnNhd ℂ (remFn S (Y j)) (Metric.ball σ₀ ε) := fun j ↦
    analyticOnNhd_remFn S (isAnalyticVecSolution_iff.mp (hSol j)).2.1
  refine ⟨fun j ↦ isAnalyticVecSolution_mono (sectorSet_some_log_subset_ball σ₀ hε θ₁ θ₂)
      (hSol j),
    fun j ↦ (isNilssonSector_and_order_of_analyticOn_ball hε hθ hRemAn hLI j).2.1,
    linearIndependent_sectorSet_of_analyticOn_ball hε hθ hRemAn hLI,
    fun j ↦ (isNilssonSector_and_order_of_analyticOn_ball hε hθ hRemAn hLI j).2.2⟩

end NonsingularDiskBridge

/-! ### Part 2: General Multi-Point Multiplicity Estimate -/

section MultiPointEstimate

/-- Multi-point Nilsson-class multiplicity estimate: for any positive integer `1 ≤ N`, any
`N × N` rational matrix `A : Matrix (Fin N) (Fin N) (RatFunc ℂ)`, and any finite subset
`S_pts : Finset (OnePoint ℂ)` containing `∞` (`none : OnePoint ℂ`), there exists a constant
`c₁ ≥ 0` depending only on `A` and `S_pts` such that for every degree bound `m : ℕ`, every
polynomial tuple `S : Fin N → Polynomial ℂ` of degree `≤ m`, every collection of open sectors
`sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)` of angular opening `0 < θ₂ σ - θ₁ σ ≤ 2π`, every finite-index
family `Y σ j` (`j : J σ`) of analytic solutions of `Y' = A Y` whose remainders `remFn S (Y σ j)`
belong to `IsNilssonSector` and are `ℂ`-linearly independent on each sector, and every nonzero
differential operator `L : ComplexRatDiffOp` annihilating all remainders, the sum of vanishing
orders across `S_pts` is at most
`(m + 1) * (L.natDegree - Fintype.card (J OnePoint.infty)) + c₁`. -/
theorem theorem_three_multiplicity_estimate.{u}
    {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (S_pts : Finset (OnePoint ℂ)) (h_inf : (none : OnePoint ℂ) ∈ S_pts) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      ∀ (m : ℕ) (S : Fin N → Polynomial ℂ), (∀ i, (S i).natDegree ≤ m) →
      ∀ (R θ₁ θ₂ : OnePoint ℂ → ℝ),
        (∀ σ ∈ S_pts, θ₁ σ < θ₂ σ ∧ θ₂ σ - θ₁ σ ≤ 2 * Real.pi) →
      ∀ (J : OnePoint ℂ → Type u) [∀ σ, Fintype (J σ)]
        (Y : ∀ σ, J σ → ℂ → Fin N → ℂ),
        (∀ σ ∈ S_pts, ∀ j : J σ,
          IsAnalyticVecSolution A (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (Y σ j)) →
        (∀ σ ∈ S_pts, ∀ j : J σ,
          IsNilssonSector σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j))) →
        (∀ σ ∈ S_pts, LinearIndependent ℂ
          (fun j : J σ ↦
            Set.domRestrict (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (remFn S (Y σ j)))) →
      ∀ (L : ComplexRatDiffOp), L ≠ 0 →
        (∀ σ ∈ S_pts, ∀ j : J σ,
          AnnihilatesOn L (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (remFn S (Y σ j))) →
      ∑ σ ∈ S_pts, ∑ j : J σ,
          nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) ≤
        ((m + 1 : ℝ) * ((L.natDegree : ℝ) - (Fintype.card (J OnePoint.infty) : ℝ))) + c₁ :=
  bertrand_beukers_fischler_multiplicity_fintype.{u} hN A S_pts h_inf

end MultiPointEstimate

end Papers.arxiv_2109_10136
