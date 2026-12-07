module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Esquivel, Arun Prakash, Guang Lin,
   "Flow-driven spectral chaos (FSC) method for long-time integration of second-order stochastic
   dynamical systems", arXiv:2105.10544, https://arxiv.org/abs/2105.10544, DOI:
   https://doi.org/10.1016/j.cam.2021.113674. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10544.EnrichedFlowMap
public import Papers.arxiv_2105_10544.FreeVibrationMoments
public import Papers.arxiv_2105_10544.SpectralGalerkin

/-!
# Flow-Driven Spectral Chaos Scheme, Mode Transfer, and SDOF Benchmark Dynamics

Formalizes Section 5.4, Section 6 (including Sections 6.1--6.3), and Appendix A (Table A.4) of
Esquivel, Prakash, and Lin (`arXiv:2105.10544v2`): Gram--Schmidt orthogonalization of flow-driven
candidate bases and evolving $p$-discretized subspaces $\mathscr{Z}_i^{[P]}$ in
$L^2(\Xi, \mu; \mathbb{R})$, mean-square random-mode transfer across reset times $t_i$ with normal
equations, orthogonal-projection optimality, unconditional mean preservation, exact zero-loss state
reconstruction, linear-dependence analysis for deterministic and collinear initial conditions,
local/global/discrete temporal error functionals, and the analytical solutions, modal projections,
and non-orthogonalized flow-driven random bases for undamped free, sinusoidally forced, and cubic
Duffing nonlinear single-degree-of-freedom (SDOF) oscillators.

## Main declarations

* **Gram--Schmidt orthogonalization & evolving subspace**:
  `Papers.arxiv_2105_10544.fscGramSchmidt`,
  `Papers.arxiv_2105_10544.fscGramSchmidt_def`,
  `Papers.arxiv_2105_10544.fscGramSchmidt_eq_sub_sum`,
  `Papers.arxiv_2105_10544.fscGramSchmidt_zero_eq`,
  `Papers.arxiv_2105_10544.fscGramSchmidt_zero_eq_rfsUnit`,
  `Papers.arxiv_2105_10544.fscGramSchmidt_orthogonal`,
  `Papers.arxiv_2105_10544.integral_fscGramSchmidt_eq_zero_of_ne_zero`,
  `Papers.arxiv_2105_10544.span_fscGramSchmidt_eq`,
  `Papers.arxiv_2105_10544.span_fscGramSchmidt_cons_eq_fscFlowSubspace`,
  `Papers.arxiv_2105_10544.fscGramSchmidt_ne_zero`,
  `Papers.arxiv_2105_10544.inner_fscGramSchmidt_self_pos`,
  `Papers.arxiv_2105_10544.linearIndependent_fscGramSchmidt`,
  `Papers.arxiv_2105_10544.finrank_span_fscGramSchmidt`,
  `Papers.arxiv_2105_10544.fscEvolvingComb`,
  `Papers.arxiv_2105_10544.fscEvolvingComb_def`,
  `Papers.arxiv_2105_10544.fscEvolvingComb_eq_modalCombine`,
  `Papers.arxiv_2105_10544.fscEvolvingComb_add`, `Papers.arxiv_2105_10544.fscEvolvingComb_sub`,
  `Papers.arxiv_2105_10544.fscEvolvingComb_mem_span`,
  `Papers.arxiv_2105_10544.mem_span_range_iff_exists_fscEvolvingComb`.
* **Mean-square mode transfer & initial-condition rank analysis**:
  `Papers.arxiv_2105_10544.fscTransferMode`, `Papers.arxiv_2105_10544.fscTransferMode_def`,
  `Papers.arxiv_2105_10544.fscTransferMode_eq_inner_div`,
  `Papers.arxiv_2105_10544.eq_fscTransferMode_iff_normalEq`,
  `Papers.arxiv_2105_10544.fscEvolvingComb_fscTransferMode_eq_starProjection`,
  `Papers.arxiv_2105_10544.norm_fscEvolvingComb_fscTransferMode_sub_le`,
  `Papers.arxiv_2105_10544.forall_norm_fscEvolvingComb_sub_le_iff`,
  `Papers.arxiv_2105_10544.integral_fscEvolvingComb_fscTransferMode_eq`,
  `Papers.arxiv_2105_10544.fscEvolvingComb_fscTransferMode_state_eq`,
  `Papers.arxiv_2105_10544.not_linearIndependent_of_deterministic_ic`,
  `Papers.arxiv_2105_10544.not_linearIndependent_of_collinear_ic`.
* **Temporal response error functionals**: `Papers.arxiv_2105_10544.localResponseError`,
  `Papers.arxiv_2105_10544.localResponseError_def`,
  `Papers.arxiv_2105_10544.localResponseError_nonneg`,
  `Papers.arxiv_2105_10544.localResponseError_triangle`,
  `Papers.arxiv_2105_10544.globalResponseError`,
  `Papers.arxiv_2105_10544.globalResponseError_def`,
  `Papers.arxiv_2105_10544.globalResponseError_nonneg`,
  `Papers.arxiv_2105_10544.globalResponseError_triangle`,
  `Papers.arxiv_2105_10544.globalResponseError_le_of_le`,
  `Papers.arxiv_2105_10544.globalResponseError_eq_zero_iff`,
  `Papers.arxiv_2105_10544.discreteGlobalError`,
  `Papers.arxiv_2105_10544.discreteGlobalError_def`,
  `Papers.arxiv_2105_10544.discreteGlobalError_nonneg`,
  `Papers.arxiv_2105_10544.discreteGlobalError_triangle`.
* **Free, forced, and cubic Duffing SDOF benchmarks & Appendix A bases**:
  `Papers.arxiv_2105_10544.fscBasisFreeSDOF`, `Papers.arxiv_2105_10544.fscBasisFreeSDOF_def`,
  `Papers.arxiv_2105_10544.fscBasisFreeSDOF_recurrence`,
  `Papers.arxiv_2105_10544.fscBasisFreeSDOF_succ_eq_iteratedDeriv`,
  `Papers.arxiv_2105_10544.modalStiffnessProjection_eq_sum`,
  `Papers.arxiv_2105_10544.sdofForcedDisp`,
  `Papers.arxiv_2105_10544.sdofForcedDisp_def`, `Papers.arxiv_2105_10544.sdofForcedVel`,
  `Papers.arxiv_2105_10544.sdofForcedVel_def`,
  `Papers.arxiv_2105_10544.contDiff_sdofForcedDisp`,
  `Papers.arxiv_2105_10544.hasDerivAt_sdofForcedDisp`,
  `Papers.arxiv_2105_10544.deriv_sdofForcedDisp_zero`,
  `Papers.arxiv_2105_10544.sdofForcedDisp_ode_eq`,
  `Papers.arxiv_2105_10544.satisfiesStochasticIVP_sdofForcedDisp`,
  `Papers.arxiv_2105_10544.fscBasisForcedSDOF`,
  `Papers.arxiv_2105_10544.fscBasisForcedSDOF_def`,
  `Papers.arxiv_2105_10544.fscBasisForcedSDOF_succ_eq_iteratedDeriv`,
  `Papers.arxiv_2105_10544.modalDuffingProjection_eq_sum`,
  `Papers.arxiv_2105_10544.fscBasisDuffingSDOF`,
  `Papers.arxiv_2105_10544.fscBasisDuffingSDOF_def`,
  `Papers.arxiv_2105_10544.fscBasisDuffingSDOF_succ_eq_iteratedDeriv`,
  `Papers.arxiv_2105_10544.duffingEnergy`,
  `Papers.arxiv_2105_10544.duffingEnergy_def`,
  `Papers.arxiv_2105_10544.hasDerivAt_duffingEnergy`,
  `Papers.arxiv_2105_10544.duffingEnergy_conserved`.

## Source correspondence

* `body1.tex`:
  - Section 5.4 (`\label{sec1FSCSch}`, `\label{eq1FSCMet3010}`--`\label{eq1FSCMet3040}`,
    Remark 1 `\label{rmk1paper100}`): `Papers.arxiv_2105_10544.fscGramSchmidt` through
    `Papers.arxiv_2105_10544.not_linearIndependent_of_collinear_ic`.
  - Section 6 (`\label{sec1NumRes}`, lines 443--450; `\label{sec1NumRes10}`, Footnote 3;
    `\label{sec1NumRes20}`, lines 617--627, 729; `\label{sec1NumRes30}`,
    Remark 3): `Papers.arxiv_2105_10544.localResponseError` through
    `Papers.arxiv_2105_10544.discreteGlobalError_triangle`,
    `Papers.arxiv_2105_10544.modalStiffnessProjection_eq_sum` through
    `Papers.arxiv_2105_10544.satisfiesStochasticIVP_sdofForcedDisp`,
    `Papers.arxiv_2105_10544.modalDuffingProjection_eq_sum`, and
    `Papers.arxiv_2105_10544.duffingEnergy` through
    `Papers.arxiv_2105_10544.duffingEnergy_conserved`.
* `appendix1.tex`:
  - Appendix A (`\label{appsec1RanBasTimInt}`, Table A.4 `\label{apptab1RanBasTimInt1000}`):
    `Papers.arxiv_2105_10544.fscBasisFreeSDOF`,
    `Papers.arxiv_2105_10544.fscBasisFreeSDOF_recurrence`,
    `Papers.arxiv_2105_10544.fscBasisFreeSDOF_succ_eq_iteratedDeriv`,
    `Papers.arxiv_2105_10544.fscBasisForcedSDOF`,
    `Papers.arxiv_2105_10544.fscBasisForcedSDOF_succ_eq_iteratedDeriv`,
    `Papers.arxiv_2105_10544.fscBasisDuffingSDOF`,
    `Papers.arxiv_2105_10544.fscBasisDuffingSDOF_succ_eq_iteratedDeriv`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set TauCeti.Probability
open scoped ContDiff InnerProductSpace

open ProbabilityTheory

namespace Papers.arxiv_2105_10544

/-! ### 1. Gram--Schmidt Orthogonalization and Evolving Subspace $\mathscr{Z}_i^{[P]}$ -/

section GramSchmidtAndEvolvingSubspace
variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}

/-- Unnormalized Gram--Schmidt orthogonalization of `Φ : Fin (P + 1) → Lp ℝ 2 μ`. -/
noncomputable def fscGramSchmidt {P : ℕ} (Φ : Fin (P + 1) → Lp ℝ 2 μ) :
    Fin (P + 1) → Lp ℝ 2 μ := InnerProductSpace.gramSchmidt ℝ Φ
/-- Definitional identity for `fscGramSchmidt`. -/
theorem fscGramSchmidt_def {P : ℕ} (Φ : Fin (P + 1) → Lp ℝ 2 μ) :
    fscGramSchmidt Φ = InnerProductSpace.gramSchmidt ℝ Φ := rfl
/-- Explicit Gram--Schmidt recurrence in $L^2(\Xi, \mu; \mathbb{R})$ subtracting normalized
projections onto preceding modes `k < j`. -/
theorem fscGramSchmidt_eq_sub_sum {P : ℕ} (Φ : Fin (P + 1) → Lp ℝ 2 μ) (j : Fin (P + 1)) :
    fscGramSchmidt Φ j = Φ j - ∑ k ∈ Finset.Iio j,
      (⟪Φ j, fscGramSchmidt Φ k⟫_ℝ / ⟪fscGramSchmidt Φ k, fscGramSchmidt Φ k⟫_ℝ) •
        fscGramSchmidt Φ k := by
  rw [fscGramSchmidt_def, InnerProductSpace.gramSchmidt_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Submodule.starProjection_singleton, real_inner_comm, real_inner_self_eq_norm_sq]; rfl
@[simp, grind =]
theorem fscGramSchmidt_zero_eq {P : ℕ} (Φ : Fin (P + 1) → Lp ℝ 2 μ) :
    fscGramSchmidt Φ 0 = Φ 0 := by
  rw [fscGramSchmidt_def]; exact InnerProductSpace.gramSchmidt_bot (ι := Fin (P + 1)) ℝ Φ
/-- Preservation of the unit constant mode `rfsUnit μ` at index `0` under `fscGramSchmidt`. -/
theorem fscGramSchmidt_zero_eq_rfsUnit [IsFiniteMeasure μ] {P : ℕ}
    {Φ : Fin (P + 1) → Lp ℝ 2 μ} (hΦ0 : Φ 0 = rfsUnit μ) :
    fscGramSchmidt Φ 0 = rfsUnit μ := by rw [fscGramSchmidt_zero_eq, hΦ0]
/-- Pairwise $L^2(\mu)$-orthogonality of `fscGramSchmidt Φ`. -/
theorem fscGramSchmidt_orthogonal {P : ℕ} (Φ : Fin (P + 1) → Lp ℝ 2 μ) {j k : Fin (P + 1)}
    (hjk : j ≠ k) : ⟪fscGramSchmidt Φ j, fscGramSchmidt Φ k⟫_ℝ = 0 := by
  rw [fscGramSchmidt_def]; exact InnerProductSpace.gramSchmidt_orthogonal ℝ Φ hjk
/-- Every positive-index mode `fscGramSchmidt Φ j` (`j ≠ 0`) has zero expectation whenever
`Φ 0 = rfsUnit μ`. -/
theorem integral_fscGramSchmidt_eq_zero_of_ne_zero [IsFiniteMeasure μ] {P : ℕ}
    {Φ : Fin (P + 1) → Lp ℝ 2 μ} (hΦ0 : Φ 0 = rfsUnit μ) {j : Fin (P + 1)} (hj : j ≠ 0) :
    ∫ xi, fscGramSchmidt Φ j xi ∂μ = 0 := by
  rw [← inner_rfsUnit_left, ← fscGramSchmidt_zero_eq_rfsUnit hΦ0]
  exact fscGramSchmidt_orthogonal Φ hj.symm
/-- Span invariance of `fscGramSchmidt`: the orthogonalized basis spans the same evolving subspace
$\mathscr{Z}_i^{[P]}$ as the raw flow-driven family `Φ`. -/
theorem span_fscGramSchmidt_eq {P : ℕ} (Φ : Fin (P + 1) → Lp ℝ 2 μ) :
    Submodule.span ℝ (Set.range (fscGramSchmidt Φ)) = Submodule.span ℝ (Set.range Φ) := by
  rw [fscGramSchmidt_def]; exact InnerProductSpace.span_gramSchmidt ℝ Φ
/-- Identification of the full-order (`P = M + 2`) orthogonalized span of `Fin.cons (rfsUnit μ) ŝ`
with `fscFlowSubspace M ŝ`. -/
theorem span_fscGramSchmidt_cons_eq_fscFlowSubspace [IsFiniteMeasure μ] (M : ℕ)
    (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    Submodule.span ℝ (Set.range (fscGramSchmidt (Fin.cons (rfsUnit μ) ŝ))) =
      fscFlowSubspace M ŝ := by
  rw [span_fscGramSchmidt_eq, fscFlowSubspace_def, Fin.range_cons]
/-- Nonvanishing of every Gram--Schmidt mode `fscGramSchmidt Φ j` for linearly independent `Φ`. -/
theorem fscGramSchmidt_ne_zero {P : ℕ} {Φ : Fin (P + 1) → Lp ℝ 2 μ}
    (hli : LinearIndependent ℝ Φ) (j : Fin (P + 1)) : fscGramSchmidt Φ j ≠ 0 := by
  rw [fscGramSchmidt_def]; exact InnerProductSpace.gramSchmidt_ne_zero j hli
/-- Positivity of `⟪fscGramSchmidt Φ j, fscGramSchmidt Φ j⟫_ℝ` for linearly independent `Φ`. -/
theorem inner_fscGramSchmidt_self_pos {P : ℕ} {Φ : Fin (P + 1) → Lp ℝ 2 μ}
    (hli : LinearIndependent ℝ Φ) (j : Fin (P + 1)) :
    0 < ⟪fscGramSchmidt Φ j, fscGramSchmidt Φ j⟫_ℝ :=
  real_inner_self_pos.mpr (fscGramSchmidt_ne_zero hli j)
/-- Linear independence of `fscGramSchmidt Φ` whenever `Φ` is `ℝ`-linearly independent. -/
theorem linearIndependent_fscGramSchmidt {P : ℕ} {Φ : Fin (P + 1) → Lp ℝ 2 μ}
    (hli : LinearIndependent ℝ Φ) : LinearIndependent ℝ (fscGramSchmidt Φ) := by
  rw [fscGramSchmidt_def]; exact InnerProductSpace.gramSchmidt_linearIndependent hli
/-- Exact dimension `P + 1` of `Submodule.span ℝ (Set.range (fscGramSchmidt Φ))` for linearly
independent `Φ`. -/
theorem finrank_span_fscGramSchmidt {P : ℕ} {Φ : Fin (P + 1) → Lp ℝ 2 μ}
    (hli : LinearIndependent ℝ Φ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fscGramSchmidt Φ))) = P + 1 := by
  rw [span_fscGramSchmidt_eq, finrank_span_eq_card hli, Fintype.card_fin]
/-- Finite modal expansion `∑ j : Fin (P + 1), c j • Ψ_i j` in an evolving random basis `Ψ_i`. -/
def fscEvolvingComb {P : ℕ} (Ψ_i : Fin (P + 1) → Lp ℝ 2 μ) (c : Fin (P + 1) → ℝ) : Lp ℝ 2 μ :=
  ∑ j : Fin (P + 1), c j • Ψ_i j
/-- Definitional expansion of `fscEvolvingComb`. -/
theorem fscEvolvingComb_def {P : ℕ} (Ψ_i : Fin (P + 1) → Lp ℝ 2 μ) (c : Fin (P + 1) → ℝ) :
    fscEvolvingComb Ψ_i c = ∑ j : Fin (P + 1), c j • Ψ_i j := rfl
/-- Compatibility of `fscEvolvingComb` with `modalCombine` along any sequence `Ψ : ℕ → Lp ℝ 2 μ`. -/
theorem fscEvolvingComb_eq_modalCombine {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (c : Fin (P + 1) → ℝ) :
    fscEvolvingComb (fun j : Fin (P + 1) ↦ Ψ j) c = modalCombine Ψ c := by
  rw [fscEvolvingComb_def, modalCombine_def]
@[simp]
theorem fscEvolvingComb_zero {P : ℕ} (Ψ_i : Fin (P + 1) → Lp ℝ 2 μ) :
    fscEvolvingComb Ψ_i 0 = 0 := by simp [fscEvolvingComb_def]
/-- Additivity of `fscEvolvingComb` in the modal coefficient vector. -/
theorem fscEvolvingComb_add {P : ℕ} (Ψ_i : Fin (P + 1) → Lp ℝ 2 μ) (c d : Fin (P + 1) → ℝ) :
    fscEvolvingComb Ψ_i (c + d) = fscEvolvingComb Ψ_i c + fscEvolvingComb Ψ_i d := by
  simp only [fscEvolvingComb_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
/-- Subtraction of modal coefficient vectors in `fscEvolvingComb`. -/
theorem fscEvolvingComb_sub {P : ℕ} (Ψ_i : Fin (P + 1) → Lp ℝ 2 μ) (c d : Fin (P + 1) → ℝ) :
    fscEvolvingComb Ψ_i (c - d) = fscEvolvingComb Ψ_i c - fscEvolvingComb Ψ_i d := by
  simp only [fscEvolvingComb_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
/-- Every evolving modal combination belongs to `Submodule.span ℝ (Set.range Ψ_i)`. -/
theorem fscEvolvingComb_mem_span {P : ℕ} (Ψ_i : Fin (P + 1) → Lp ℝ 2 μ) (c : Fin (P + 1) → ℝ) :
    fscEvolvingComb Ψ_i c ∈ Submodule.span ℝ (Set.range Ψ_i) := by
  rw [fscEvolvingComb_def]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
/-- Characterization of `Submodule.span ℝ (Set.range Ψ_i)` as the range of `fscEvolvingComb Ψ_i`. -/
theorem mem_span_range_iff_exists_fscEvolvingComb {P : ℕ} (Ψ_i : Fin (P + 1) → Lp ℝ 2 μ)
    (w : Lp ℝ 2 μ) :
    w ∈ Submodule.span ℝ (Set.range Ψ_i) ↔ ∃ c : Fin (P + 1) → ℝ, fscEvolvingComb Ψ_i c = w := by
  simp only [Submodule.mem_span_range_iff_exists_fun, fscEvolvingComb_def]
end GramSchmidtAndEvolvingSubspace

local instance instFiniteDimensionalSpanRangeLp {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    {P : ℕ} (Ψ_i : Fin (P + 1) → Lp ℝ 2 μ) :
    FiniteDimensional ℝ (Submodule.span ℝ (Set.range Ψ_i)) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range Ψ_i)

local instance instCompleteSpaceSpanRangeLp {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    {P : ℕ} (Ψ_i : Fin (P + 1) → Lp ℝ 2 μ) :
    CompleteSpace (Submodule.span ℝ (Set.range Ψ_i)) :=
  FiniteDimensional.completeSpace ℝ (Submodule.span ℝ (Set.range Ψ_i))

/-! ### 2. Mean-Square Random-Mode Transfer and Initial-Condition Rank Analysis -/

section ModeTransferAndInitialRank
variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}

/-- Mean-square mode transfer operator mapping pre-reset modes `cPrev : Fin (Pprev + 1) → ℝ` in
`Ψprev` to post-reset modes in `Ψcurr`. -/
noncomputable def fscTransferMode {Pprev P : ℕ} (Ψcurr : Fin (P + 1) → Lp ℝ 2 μ)
    (Ψprev : Fin (Pprev + 1) → Lp ℝ 2 μ) (cPrev : Fin (Pprev + 1) → ℝ) (j : Fin (P + 1)) : ℝ :=
  ∑ k : Fin (Pprev + 1), (⟪Ψcurr j, Ψprev k⟫_ℝ / ⟪Ψcurr j, Ψcurr j⟫_ℝ) * cPrev k
/-- Definitional formula for `fscTransferMode`. -/
theorem fscTransferMode_def {Pprev P : ℕ} (Ψcurr : Fin (P + 1) → Lp ℝ 2 μ)
    (Ψprev : Fin (Pprev + 1) → Lp ℝ 2 μ) (cPrev : Fin (Pprev + 1) → ℝ) (j : Fin (P + 1)) :
    fscTransferMode Ψcurr Ψprev cPrev j =
      ∑ k : Fin (Pprev + 1), (⟪Ψcurr j, Ψprev k⟫_ℝ / ⟪Ψcurr j, Ψcurr j⟫_ℝ) * cPrev k := rfl
/-- Representation of `fscTransferMode` as the normalized $L^2(\mu)$ inner product against
`fscEvolvingComb Ψprev cPrev`. -/
theorem fscTransferMode_eq_inner_div {Pprev P : ℕ} (Ψcurr : Fin (P + 1) → Lp ℝ 2 μ)
    (Ψprev : Fin (Pprev + 1) → Lp ℝ 2 μ) (cPrev : Fin (Pprev + 1) → ℝ) (j : Fin (P + 1)) :
    fscTransferMode Ψcurr Ψprev cPrev j =
      ⟪Ψcurr j, fscEvolvingComb Ψprev cPrev⟫_ℝ / ⟪Ψcurr j, Ψcurr j⟫_ℝ := by
  rw [fscTransferMode_def, fscEvolvingComb_def, inner_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [inner_smul_right]; ring
private lemma inner_fscEvolvingComb_right_of_orthogonal {P : ℕ}
    {Ψcurr : Fin (P + 1) → Lp ℝ 2 μ} (hΨ_orth : Pairwise fun j k ↦ ⟪Ψcurr j, Ψcurr k⟫_ℝ = 0)
    (c : Fin (P + 1) → ℝ) (j : Fin (P + 1)) :
    ⟪Ψcurr j, fscEvolvingComb Ψcurr c⟫_ℝ = c j * ⟪Ψcurr j, Ψcurr j⟫_ℝ := by
  rw [fscEvolvingComb_def, inner_sum]
  have hterm : ∀ k : Fin (P + 1),
      ⟪Ψcurr j, c k • Ψcurr k⟫_ℝ = if k = j then c j * ⟪Ψcurr j, Ψcurr j⟫_ℝ else 0 := fun k ↦ by
    rw [inner_smul_right]
    split_ifs with hkj; · (subst hkj; rfl)
    · rw [hΨ_orth (Ne.symm hkj), mul_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
/-- **Normal-equation characterization of mode transfer**: for pairwise orthogonal nonzero `Ψcurr`,
`c = fscTransferMode Ψcurr Ψprev cPrev` iff the Galerkin normal equations hold for every `j`. -/
theorem eq_fscTransferMode_iff_normalEq {Pprev P : ℕ} {Ψcurr : Fin (P + 1) → Lp ℝ 2 μ}
    (hΨ_ne : ∀ j, Ψcurr j ≠ 0) (hΨ_orth : Pairwise fun j k ↦ ⟪Ψcurr j, Ψcurr k⟫_ℝ = 0)
    (Ψprev : Fin (Pprev + 1) → Lp ℝ 2 μ) (cPrev : Fin (Pprev + 1) → ℝ) (c : Fin (P + 1) → ℝ) :
    c = fscTransferMode Ψcurr Ψprev cPrev ↔
      ∀ j : Fin (P + 1), ∑ k : Fin (P + 1), c k * ⟪Ψcurr j, Ψcurr k⟫_ℝ =
        ∑ k : Fin (Pprev + 1), cPrev k * ⟪Ψcurr j, Ψprev k⟫_ℝ := by
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_
  have hpos : ⟪Ψcurr j, Ψcurr j⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr (hΨ_ne j)).ne'
  have hlhs : ∑ k : Fin (P + 1), c k * ⟪Ψcurr j, Ψcurr k⟫_ℝ = c j * ⟪Ψcurr j, Ψcurr j⟫_ℝ := by
    have h := inner_fscEvolvingComb_right_of_orthogonal hΨ_orth c j
    rw [fscEvolvingComb_def, inner_sum] at h; simpa only [inner_smul_right] using h
  have hrhs : ∑ k : Fin (Pprev + 1), cPrev k * ⟪Ψcurr j, Ψprev k⟫_ℝ =
      ⟪Ψcurr j, fscEvolvingComb Ψprev cPrev⟫_ℝ := by
    rw [fscEvolvingComb_def, inner_sum]; simp only [inner_smul_right]
  rw [hlhs, hrhs, fscTransferMode_eq_inner_div, eq_div_iff hpos]
private lemma inner_sub_fscTransferMode_eq_zero {Pprev P : ℕ} {Ψcurr : Fin (P + 1) → Lp ℝ 2 μ}
    (hΨ_ne : ∀ j, Ψcurr j ≠ 0) (hΨ_orth : Pairwise fun j k ↦ ⟪Ψcurr j, Ψcurr k⟫_ℝ = 0)
    (Ψprev : Fin (Pprev + 1) → Lp ℝ 2 μ) (cPrev : Fin (Pprev + 1) → ℝ)
    {w : Lp ℝ 2 μ} (hw : w ∈ Submodule.span ℝ (Set.range Ψcurr)) :
    ⟪fscEvolvingComb Ψprev cPrev -
      fscEvolvingComb Ψcurr (fscTransferMode Ψcurr Ψprev cPrev), w⟫_ℝ = 0 := by
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun a _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
  rcases hx with ⟨j, rfl⟩
  have hpos : ⟪Ψcurr j, Ψcurr j⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr (hΨ_ne j)).ne'
  rw [real_inner_comm, inner_sub_right, inner_fscEvolvingComb_right_of_orthogonal hΨ_orth _ j,
    fscTransferMode_eq_inner_div, div_mul_cancel₀ _ hpos, sub_self]
/-- **Orthogonal-projection identity**: for pairwise orthogonal nonzero modes `Ψcurr`, the
transferred combination equals `(Submodule.span ℝ (Set.range Ψcurr)).starProjection` applied to
`fscEvolvingComb Ψprev cPrev`. -/
theorem fscEvolvingComb_fscTransferMode_eq_starProjection {Pprev P : ℕ}
    {Ψcurr : Fin (P + 1) → Lp ℝ 2 μ} (hΨ_ne : ∀ j, Ψcurr j ≠ 0)
    (hΨ_orth : Pairwise fun j k ↦ ⟪Ψcurr j, Ψcurr k⟫_ℝ = 0)
    (Ψprev : Fin (Pprev + 1) → Lp ℝ 2 μ) (cPrev : Fin (Pprev + 1) → ℝ) :
    fscEvolvingComb Ψcurr (fscTransferMode Ψcurr Ψprev cPrev) =
      (Submodule.span ℝ (Set.range Ψcurr)).starProjection (fscEvolvingComb Ψprev cPrev) :=
  (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (fscEvolvingComb_mem_span Ψcurr _)
    fun _ hw ↦ inner_sub_fscTransferMode_eq_zero hΨ_ne hΨ_orth Ψprev cPrev hw).symm
private lemma norm_fscEvolvingComb_sub_sq_eq {Pprev P : ℕ} {Ψcurr : Fin (P + 1) → Lp ℝ 2 μ}
    (hΨ_ne : ∀ j, Ψcurr j ≠ 0) (hΨ_orth : Pairwise fun j k ↦ ⟪Ψcurr j, Ψcurr k⟫_ℝ = 0)
    (Ψprev : Fin (Pprev + 1) → Lp ℝ 2 μ) (cPrev : Fin (Pprev + 1) → ℝ) (c : Fin (P + 1) → ℝ) :
    ‖fscEvolvingComb Ψcurr c - fscEvolvingComb Ψprev cPrev‖ ^ 2 =
      ‖fscEvolvingComb Ψcurr c -
          fscEvolvingComb Ψcurr (fscTransferMode Ψcurr Ψprev cPrev)‖ ^ 2 +
        ‖fscEvolvingComb Ψcurr (fscTransferMode Ψcurr Ψprev cPrev) -
          fscEvolvingComb Ψprev cPrev‖ ^ 2 := by
  set cStar := fscTransferMode Ψcurr Ψprev cPrev; set u := fscEvolvingComb Ψprev cPrev
  have hmem : fscEvolvingComb Ψcurr c - fscEvolvingComb Ψcurr cStar ∈
      Submodule.span ℝ (Set.range Ψcurr) :=
    Submodule.sub_mem _ (fscEvolvingComb_mem_span Ψcurr c) (fscEvolvingComb_mem_span Ψcurr cStar)
  have horth : ⟪fscEvolvingComb Ψcurr c - fscEvolvingComb Ψcurr cStar,
      fscEvolvingComb Ψcurr cStar - u⟫_ℝ = 0 := by
    rw [real_inner_comm, ← neg_sub u (fscEvolvingComb Ψcurr cStar), inner_neg_left,
      inner_sub_fscTransferMode_eq_zero hΨ_ne hΨ_orth Ψprev cPrev hmem, neg_zero]
  have hsplit : fscEvolvingComb Ψcurr c - u =
      (fscEvolvingComb Ψcurr c - fscEvolvingComb Ψcurr cStar) +
        (fscEvolvingComb Ψcurr cStar - u) := by abel
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
/-- **Mean-square ($L^2(\mu)$) optimality of `fscTransferMode`**: minimizes
`‖fscEvolvingComb Ψcurr c - fscEvolvingComb Ψprev cPrev‖` over all `c : Fin (P + 1) → ℝ`. -/
theorem norm_fscEvolvingComb_fscTransferMode_sub_le {Pprev P : ℕ}
    {Ψcurr : Fin (P + 1) → Lp ℝ 2 μ} (hΨ_ne : ∀ j, Ψcurr j ≠ 0)
    (hΨ_orth : Pairwise fun j k ↦ ⟪Ψcurr j, Ψcurr k⟫_ℝ = 0)
    (Ψprev : Fin (Pprev + 1) → Lp ℝ 2 μ) (cPrev : Fin (Pprev + 1) → ℝ) (c : Fin (P + 1) → ℝ) :
    ‖fscEvolvingComb Ψcurr (fscTransferMode Ψcurr Ψprev cPrev) -
        fscEvolvingComb Ψprev cPrev‖ ≤
      ‖fscEvolvingComb Ψcurr c - fscEvolvingComb Ψprev cPrev‖ := by
  have hpyth := norm_fscEvolvingComb_sub_sq_eq hΨ_ne hΨ_orth Ψprev cPrev c
  nlinarith [sq_nonneg ‖fscEvolvingComb Ψcurr c -
      fscEvolvingComb Ψcurr (fscTransferMode Ψcurr Ψprev cPrev)‖,
    norm_nonneg (fscEvolvingComb Ψcurr (fscTransferMode Ψcurr Ψprev cPrev) -
      fscEvolvingComb Ψprev cPrev),
    norm_nonneg (fscEvolvingComb Ψcurr c - fscEvolvingComb Ψprev cPrev)]
/-- **Unique mean-square optimality of `fscTransferMode`**: `c` minimizes
`‖fscEvolvingComb Ψcurr c - fscEvolvingComb Ψprev cPrev‖` across all `d` iff
`c = fscTransferMode Ψcurr Ψprev cPrev`. -/
theorem forall_norm_fscEvolvingComb_sub_le_iff {Pprev P : ℕ}
    {Ψcurr : Fin (P + 1) → Lp ℝ 2 μ} (hΨ_ne : ∀ j, Ψcurr j ≠ 0)
    (hΨ_orth : Pairwise fun j k ↦ ⟪Ψcurr j, Ψcurr k⟫_ℝ = 0)
    (Ψprev : Fin (Pprev + 1) → Lp ℝ 2 μ) (cPrev : Fin (Pprev + 1) → ℝ) (c : Fin (P + 1) → ℝ) :
    (∀ d : Fin (P + 1) → ℝ,
        ‖fscEvolvingComb Ψcurr c - fscEvolvingComb Ψprev cPrev‖ ≤
          ‖fscEvolvingComb Ψcurr d - fscEvolvingComb Ψprev cPrev‖) ↔
      c = fscTransferMode Ψcurr Ψprev cPrev := by
  refine ⟨fun hmin ↦ ?_, fun hc d ↦ hc ▸
    norm_fscEvolvingComb_fscTransferMode_sub_le hΨ_ne hΨ_orth Ψprev cPrev d⟩
  set cStar := fscTransferMode Ψcurr Ψprev cPrev
  have hpyth := norm_fscEvolvingComb_sub_sq_eq hΨ_ne hΨ_orth Ψprev cPrev c
  have hsq_le := pow_le_pow_left₀ (norm_nonneg _) (hmin cStar) 2
  have hdiff_zero : ‖fscEvolvingComb Ψcurr c - fscEvolvingComb Ψcurr cStar‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hcomb_eq : fscEvolvingComb Ψcurr (c - cStar) = 0 := by
    rw [fscEvolvingComb_sub, ← norm_eq_zero]; exact hdiff_zero
  have hli : LinearIndependent ℝ Ψcurr :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hΨ_ne fun _ _ hjk ↦ hΨ_orth hjk
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hli (c - cStar) hcomb_eq))
/-- **Unconditional mean preservation across reset times**: on any probability space, if `Ψcurr` is
pairwise orthogonal with `Ψcurr 0 = rfsUnit μ`, `fscTransferMode` preserves the exact mean. -/
theorem integral_fscEvolvingComb_fscTransferMode_eq [IsProbabilityMeasure μ] {Pprev P : ℕ}
    {Ψcurr : Fin (P + 1) → Lp ℝ 2 μ} (hΨ0 : Ψcurr 0 = rfsUnit μ)
    (hΨ_orth : Pairwise fun j k ↦ ⟪Ψcurr j, Ψcurr k⟫_ℝ = 0)
    (Ψprev : Fin (Pprev + 1) → Lp ℝ 2 μ) (cPrev : Fin (Pprev + 1) → ℝ) :
    ∫ xi, fscEvolvingComb Ψcurr (fscTransferMode Ψcurr Ψprev cPrev) xi ∂μ =
      ∫ xi, fscEvolvingComb Ψprev cPrev xi ∂μ := by
  rw [← inner_rfsUnit_left, ← inner_rfsUnit_left, ← hΨ0,
    inner_fscEvolvingComb_right_of_orthogonal hΨ_orth _ 0, fscTransferMode_eq_inner_div,
    hΨ0, inner_rfsUnit_self μ, div_one, mul_one]
/-- **Exact zero-loss state transfer in FSC**: when `Ψcurr = fscGramSchmidt Φ` is constructed from
linearly independent candidates `Φ` (`2 ≤ P`) containing the pre-reset displacement `Φ ⟨1, _⟩` and
velocity `Φ ⟨2, _⟩`, mode transfer reconstructs both states with zero $L^2(\mu)$ error. -/
theorem fscEvolvingComb_fscTransferMode_state_eq {Pprev P : ℕ} (hP : 2 ≤ P)
    {Φ : Fin (P + 1) → Lp ℝ 2 μ} (hli : LinearIndependent ℝ Φ)
    (Ψprev : Fin (Pprev + 1) → Lp ℝ 2 μ) (uPrev vPrev : Fin (Pprev + 1) → ℝ)
    (hu : Φ ⟨1, by omega⟩ = fscEvolvingComb Ψprev uPrev)
    (hv : Φ ⟨2, by omega⟩ = fscEvolvingComb Ψprev vPrev) :
    fscEvolvingComb (fscGramSchmidt Φ)
        (fscTransferMode (fscGramSchmidt Φ) Ψprev uPrev) = fscEvolvingComb Ψprev uPrev ∧
      fscEvolvingComb (fscGramSchmidt Φ)
        (fscTransferMode (fscGramSchmidt Φ) Ψprev vPrev) = fscEvolvingComb Ψprev vPrev := by
  have hne : ∀ j, fscGramSchmidt Φ j ≠ 0 := fscGramSchmidt_ne_zero hli
  have horth : Pairwise fun j k ↦ ⟪fscGramSchmidt Φ j, fscGramSchmidt Φ k⟫_ℝ = 0 :=
    fun _ _ hjk ↦ fscGramSchmidt_orthogonal Φ hjk
  have hu_mem : fscEvolvingComb Ψprev uPrev ∈
      Submodule.span ℝ (Set.range (fscGramSchmidt Φ)) := by
    rw [span_fscGramSchmidt_eq, ← hu]; exact Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
  have hv_mem : fscEvolvingComb Ψprev vPrev ∈
      Submodule.span ℝ (Set.range (fscGramSchmidt Φ)) := by
    rw [span_fscGramSchmidt_eq, ← hv]; exact Submodule.subset_span ⟨⟨2, by omega⟩, rfl⟩
  exact ⟨by rw [fscEvolvingComb_fscTransferMode_eq_starProjection hne horth,
      Submodule.starProjection_eq_self_iff.mpr hu_mem],
    by rw [fscEvolvingComb_fscTransferMode_eq_starProjection hne horth,
      Submodule.starProjection_eq_self_iff.mpr hv_mem]⟩
private lemma not_linearIndependent_of_eq_smul {P : ℕ} {Φ : Fin (P + 1) → Lp ℝ 2 μ}
    {i₀ i₁ : Fin (P + 1)} (hne : i₁ ≠ i₀) {c : ℝ} (hcol : Φ i₁ = c • Φ i₀) :
    ¬ LinearIndependent ℝ Φ := by
  classical
  intro hli
  let w : Fin (P + 1) → ℝ := fun j ↦ if j = i₁ then 1 else if j = i₀ then -c else 0
  have hsum : ∑ j : Fin (P + 1), w j • Φ j = 0 := by
    have hsplit : ∑ j : Fin (P + 1), w j • Φ j =
        w i₁ • Φ i₁ + ∑ j ∈ Finset.univ.erase i₁, w j • Φ j :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ w j • Φ j) (Finset.mem_univ i₁)).symm
    have hi₀_mem : i₀ ∈ Finset.univ.erase i₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₀⟩
    have hsplit2 : ∑ j ∈ Finset.univ.erase i₁, w j • Φ j =
        w i₀ • Φ i₀ + ∑ j ∈ (Finset.univ.erase i₁).erase i₀, w j • Φ j :=
      (Finset.add_sum_erase _ (fun j ↦ w j • Φ j) hi₀_mem).symm
    have hrest : ∑ j ∈ (Finset.univ.erase i₁).erase i₀, w j • Φ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj₀ : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        have hj₁ : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [w, hj₁, hj₀]
    rw [hsplit, hsplit2, hrest, add_zero]
    simp only [w, ite_true, ite_eq_right hne.symm, one_smul, hcol, neg_smul, add_neg_cancel]
  have hw1 : w i₁ = 0 := Fintype.linearIndependent_iff.mp hli w hsum i₁
  simp [w] at hw1
/-- **Deterministic initial-condition linear dependence**: when `2 ≤ P`, `Φ 0 = rfsUnit μ`,
`Φ ⟨1, _⟩ = u₀ • rfsUnit μ`, and `Φ ⟨2, _⟩ = v₀ • rfsUnit μ`, `Φ` is linearly dependent and
removing indices `1` and `2` preserves `Submodule.span ℝ (Set.range Φ)`. -/
theorem not_linearIndependent_of_deterministic_ic [IsFiniteMeasure μ] {P : ℕ} (hP : 2 ≤ P)
    {Φ : Fin (P + 1) → Lp ℝ 2 μ} {u₀ v₀ : ℝ} (hΦ0 : Φ 0 = rfsUnit μ)
    (hΦ1 : Φ ⟨1, by omega⟩ = u₀ • rfsUnit μ) (hΦ2 : Φ ⟨2, by omega⟩ = v₀ • rfsUnit μ) :
    ¬ LinearIndependent ℝ Φ ∧
      Submodule.span ℝ (Φ '' {j : Fin (P + 1) | (j : ℕ) ≠ 1 ∧ (j : ℕ) ≠ 2}) =
        Submodule.span ℝ (Set.range Φ) := by
  refine ⟨not_linearIndependent_of_eq_smul (i₀ := 0) (i₁ := ⟨1, by omega⟩)
    (by intro h; exact absurd (congrArg Fin.val h) (by simp)) (by rw [hΦ1, hΦ0]), ?_⟩
  refine le_antisymm (Submodule.span_mono (Set.image_subset_range Φ _)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  have h0_mem : Φ 0 ∈ Submodule.span ℝ (Φ '' {k : Fin (P + 1) | (k : ℕ) ≠ 1 ∧ (k : ℕ) ≠ 2}) :=
    Submodule.subset_span ⟨0, by simp, rfl⟩
  by_cases hj1 : (j : ℕ) = 1
  · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
    rw [hj_eq, hΦ1, ← hΦ0]; exact Submodule.smul_mem _ u₀ h0_mem
  · by_cases hj2 : (j : ℕ) = 2
    · have hj_eq : j = ⟨2, by omega⟩ := Fin.ext hj2
      rw [hj_eq, hΦ2, ← hΦ0]; exact Submodule.smul_mem _ v₀ h0_mem
    · exact Submodule.subset_span ⟨j, ⟨hj1, hj2⟩, rfl⟩
/-- **Collinear stochastic initial-condition linear dependence**: when `2 ≤ P` and
`Φ ⟨2, _⟩ = α • Φ ⟨1, _⟩`, `Φ` is linearly dependent and removing index `2` preserves
`Submodule.span ℝ (Set.range Φ)`. -/
theorem not_linearIndependent_of_collinear_ic {P : ℕ} (hP : 2 ≤ P)
    {Φ : Fin (P + 1) → Lp ℝ 2 μ} {α : ℝ}
    (hΦ2 : Φ ⟨2, by omega⟩ = α • Φ ⟨1, by omega⟩) :
    ¬ LinearIndependent ℝ Φ ∧
      Submodule.span ℝ (Φ '' {j : Fin (P + 1) | (j : ℕ) ≠ 2}) =
        Submodule.span ℝ (Set.range Φ) := by
  refine ⟨not_linearIndependent_of_eq_smul (i₀ := ⟨1, by omega⟩) (i₁ := ⟨2, by omega⟩)
    (by intro h; exact absurd (congrArg Fin.val h) (by simp)) hΦ2, ?_⟩
  refine le_antisymm (Submodule.span_mono (Set.image_subset_range Φ _)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  by_cases hj2 : (j : ℕ) = 2
  · have hj_eq : j = ⟨2, by omega⟩ := Fin.ext hj2
    rw [hj_eq, hΦ2]
    exact Submodule.smul_mem _ α (Submodule.subset_span ⟨⟨1, by omega⟩, by simp, rfl⟩)
  · exact Submodule.subset_span ⟨j, hj2, rfl⟩
end ModeTransferAndInitialRank

/-! ### 3. Local, Global, and Discrete Temporal Response Error Functionals -/

section ResponseErrors
/-- Pointwise local response error $\epsilon[f](t) = |f(t) - f_{\mathrm{exact}}(t)|$. -/
def localResponseError (f fExact : ℝ → ℝ) (t : ℝ) : ℝ := |f t - fExact t|
/-- Definitional formula for `localResponseError`. -/
theorem localResponseError_def (f fExact : ℝ → ℝ) (t : ℝ) :
    localResponseError f fExact t = |f t - fExact t| := rfl
@[simp, grind =]
theorem localResponseError_self (f : ℝ → ℝ) (t : ℝ) : localResponseError f f t = 0 := by
  simp [localResponseError_def]
/-- Nonnegativity of `localResponseError`. -/
theorem localResponseError_nonneg (f fExact : ℝ → ℝ) (t : ℝ) :
    0 ≤ localResponseError f fExact t := abs_nonneg _
/-- Pointwise triangle inequality for `localResponseError`. -/
theorem localResponseError_triangle (f g h : ℝ → ℝ) (t : ℝ) :
    localResponseError f h t ≤ localResponseError f g t + localResponseError g h t :=
  abs_sub_le (f t) (g t) (h t)
/-- Continuous time-averaged global response error
$\epsilon_G[f] = \frac{1}{T} \int_0^T |f(t) - f_{\mathrm{exact}}(t)|\,\mathrm{d}t$. -/
noncomputable def globalResponseError (T : ℝ) (f fExact : ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, |f t - fExact t|
/-- Definitional formula for `globalResponseError`. -/
theorem globalResponseError_def (T : ℝ) (f fExact : ℝ → ℝ) :
    globalResponseError T f fExact = (1 / T) * ∫ t in (0 : ℝ)..T, |f t - fExact t| := rfl
@[simp, grind =]
theorem globalResponseError_self (T : ℝ) (f : ℝ → ℝ) : globalResponseError T f f = 0 := by
  simp [globalResponseError_def]
/-- Nonnegativity of `globalResponseError T f fExact` for `0 ≤ T`. -/
theorem globalResponseError_nonneg {T : ℝ} (hT : 0 ≤ T) (f fExact : ℝ → ℝ) :
    0 ≤ globalResponseError T f fExact := by
  rw [globalResponseError_def]
  exact mul_nonneg (one_div_nonneg.mpr hT)
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _)
/-- Triangle inequality for `globalResponseError` over `0 ≤ T` for functions continuous on
`temporalInterval T`. -/
theorem globalResponseError_triangle {T : ℝ} (hT : 0 ≤ T) {f g h : ℝ → ℝ}
    (hf : ContinuousOn f (temporalInterval T)) (hg : ContinuousOn g (temporalInterval T))
    (hh : ContinuousOn h (temporalInterval T)) :
    globalResponseError T f h ≤ globalResponseError T f g + globalResponseError T g h := by
  rw [globalResponseError_def, globalResponseError_def, globalResponseError_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hT)
  have huIcc : Set.uIcc 0 T = temporalInterval T := by
    rw [Set.uIcc_of_le hT, temporalInterval_def]
  have hint_fh : IntervalIntegrable (fun t ↦ |f t - h t|) volume 0 T :=
    (huIcc ▸ (hf.sub hh).abs).intervalIntegrable
  have hint_fg : IntervalIntegrable (fun t ↦ |f t - g t|) volume 0 T :=
    (huIcc ▸ (hf.sub hg).abs).intervalIntegrable
  have hint_gh : IntervalIntegrable (fun t ↦ |g t - h t|) volume 0 T :=
    (huIcc ▸ (hg.sub hh).abs).intervalIntegrable
  rw [← intervalIntegral.integral_add hint_fg hint_gh]
  exact intervalIntegral.integral_mono_on hT hint_fh (hint_fg.add hint_gh)
    fun t _ ↦ abs_sub_le (f t) (g t) (h t)
/-- Uniform error bound: if `|f t - fExact t| ≤ M` on `temporalInterval T` (`0 < T`) and the
pointwise error is interval-integrable, then `globalResponseError T f fExact ≤ M`. -/
theorem globalResponseError_le_of_le {T M : ℝ} (hT : 0 < T) {f fExact : ℝ → ℝ}
    (hint : IntervalIntegrable (fun t ↦ |f t - fExact t|) volume 0 T)
    (hM : ∀ t ∈ temporalInterval T, |f t - fExact t| ≤ M) :
    globalResponseError T f fExact ≤ M := by
  rw [globalResponseError_def]
  have hint_le : ∫ t in (0 : ℝ)..T, |f t - fExact t| ≤ ∫ _ in (0 : ℝ)..T, M :=
    intervalIntegral.integral_mono_on hT.le hint intervalIntegrable_const
      fun t ht ↦ hM t (temporalInterval_def T ▸ ht)
  have hconst : ∫ _ in (0 : ℝ)..T, M = T * M := by simp [smul_eq_mul]
  rw [hconst] at hint_le
  calc (1 / T) * ∫ t in (0 : ℝ)..T, |f t - fExact t|
      ≤ (1 / T) * (T * M) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = M := by field_simp [hT.ne']
/-- **Faithfulness of `globalResponseError`**: for `0 < T` and `f, fExact` continuous on
`temporalInterval T`, `globalResponseError T f fExact = 0` iff they agree on `[0, T]`. -/
theorem globalResponseError_eq_zero_iff {T : ℝ} (hT : 0 < T) {f fExact : ℝ → ℝ}
    (hf : ContinuousOn f (temporalInterval T))
    (hfExact : ContinuousOn fExact (temporalInterval T)) :
    globalResponseError T f fExact = 0 ↔ Set.EqOn f fExact (temporalInterval T) := by
  refine ⟨fun hzero t ht ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hne
    have hcont : ContinuousOn (fun s ↦ |f s - fExact s|) (Set.Icc 0 T) :=
      temporalInterval_def T ▸ (hf.sub hfExact).abs
    have hpos : 0 < ∫ s in (0 : ℝ)..T, |f s - fExact s| :=
      intervalIntegral.integral_pos hT hcont (fun _ _ ↦ abs_nonneg _)
        ⟨t, temporalInterval_def T ▸ ht, abs_sub_pos.mpr hne⟩
    have hprod : 0 < globalResponseError T f fExact := by
      rw [globalResponseError_def]; exact mul_pos (one_div_pos.mpr hT) hpos
    linarith
  · rw [globalResponseError_def]
    have hcongr : ∫ t in (0 : ℝ)..T, |f t - fExact t| = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le, ← temporalInterval_def] at ht; simp [heq ht]
    rw [hcongr]; simp
/-- Quadrature-discretized global response error
$\frac{\Delta t}{T} \sum_{i=0}^N |f(i \Delta t) - f_{\mathrm{exact}}(i \Delta t)|$. -/
noncomputable def discreteGlobalError (T Δt : ℝ) (N : ℕ) (f fExact : ℝ → ℝ) : ℝ :=
  (Δt / T) * ∑ i ∈ Finset.range (N + 1), |f (i * Δt) - fExact (i * Δt)|
/-- Definitional formula for `discreteGlobalError`. -/
theorem discreteGlobalError_def (T Δt : ℝ) (N : ℕ) (f fExact : ℝ → ℝ) :
    discreteGlobalError T Δt N f fExact =
      (Δt / T) * ∑ i ∈ Finset.range (N + 1), |f (i * Δt) - fExact (i * Δt)| := rfl
@[simp, grind =]
theorem discreteGlobalError_self (T Δt : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    discreteGlobalError T Δt N f f = 0 := by simp [discreteGlobalError_def]
/-- Nonnegativity of `discreteGlobalError` for `0 ≤ T` and `0 ≤ Δt`. -/
theorem discreteGlobalError_nonneg {T Δt : ℝ} (hT : 0 ≤ T) (hΔt : 0 ≤ Δt) (N : ℕ)
    (f fExact : ℝ → ℝ) : 0 ≤ discreteGlobalError T Δt N f fExact := by
  rw [discreteGlobalError_def]
  exact mul_nonneg (div_nonneg hΔt hT) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- Triangle inequality for `discreteGlobalError` when `0 ≤ T` and `0 ≤ Δt`. -/
theorem discreteGlobalError_triangle {T Δt : ℝ} (hT : 0 ≤ T) (hΔt : 0 ≤ Δt) (N : ℕ)
    (f g h : ℝ → ℝ) :
    discreteGlobalError T Δt N f h ≤
      discreteGlobalError T Δt N f g + discreteGlobalError T Δt N g h := by
  rw [discreteGlobalError_def, discreteGlobalError_def, discreteGlobalError_def, ← mul_add,
    ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ abs_sub_le (f (i * Δt)) (g (i * Δt)) (h (i * Δt)))
    (div_nonneg hΔt hT)
end ResponseErrors

/-! ### 4. Undamped Free-Vibration SDOF Basis and Modal Stiffness Projection -/

section FreeVibrationSDOF
/-- Non-orthogonalized 7-element FSC candidate basis
`(1, u, v, -(k/m)u, -(k/m)v, (k/m)^2 u, (k/m)^2 v)` at time $t_i$ for $m \ddot{u} + k u = 0$. -/
noncomputable def fscBasisFreeSDOF (m k u_ti v_ti : ℝ) : Fin 7 → ℝ :=
  ![1, u_ti, v_ti, -(k / m) * u_ti, -(k / m) * v_ti, (k / m) ^ 2 * u_ti, (k / m) ^ 2 * v_ti]
/-- Definitional formula for `fscBasisFreeSDOF`. -/
theorem fscBasisFreeSDOF_def (m k u_ti v_ti : ℝ) :
    fscBasisFreeSDOF m k u_ti v_ti =
      ![1, u_ti, v_ti, -(k / m) * u_ti, -(k / m) * v_ti,
        (k / m) ^ 2 * u_ti, (k / m) ^ 2 * v_ti] := rfl
/-- Two-step harmonic recurrence `Φ_{r+3} = -(k / m) Φ_{r+1}` (`r : Fin 4`) for
`fscBasisFreeSDOF`. -/
theorem fscBasisFreeSDOF_recurrence (m k u_ti v_ti : ℝ) (r : Fin 4) :
    fscBasisFreeSDOF m k u_ti v_ti ⟨r.1 + 3, by omega⟩ =
      -(k / m) * fscBasisFreeSDOF m k u_ti v_ti ⟨r.1 + 1, by omega⟩ := by
  fin_cases r <;> simp [fscBasisFreeSDOF_def] <;> ring
/-- Exact jet consistency of `fscBasisFreeSDOF`: along `sdofFreeDisp m u₀ v₀ · k` (`0 < m`,
`0 < k`), each candidate entry `j.succ` (`j : Fin 6`) equals
`iteratedDeriv j (fun t ↦ sdofFreeDisp m u₀ v₀ t k) t_i`. -/
theorem fscBasisFreeSDOF_succ_eq_iteratedDeriv {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (u₀ v₀ t_i : ℝ) (j : Fin 6) :
    fscBasisFreeSDOF m k (sdofFreeDisp m u₀ v₀ t_i k) (sdofFreeVel m u₀ v₀ t_i k) j.succ =
      iteratedDeriv (j : ℕ) (fun t ↦ sdofFreeDisp m u₀ v₀ t k) t_i := by
  let u : ℝ → ℝ := fun t ↦ sdofFreeDisp m u₀ v₀ t k
  let v : ℝ → ℝ := fun t ↦ sdofFreeVel m u₀ v₀ t k
  have hd1 : deriv u = v := funext fun s ↦ (hasDerivAt_sdofFreeDisp hm hk u₀ v₀ s).deriv
  have hd2 : deriv v = fun s ↦ -(k / m) * u s := funext fun s ↦ by
    rw [(hasDerivAt_sdofFreeVel m u₀ v₀ s k).deriv]
    have hode := sdofFree_ode_eq hm hk u₀ v₀ s
    have hacc : sdofFreeAcc m u₀ v₀ s k = -(k * sdofFreeDisp m u₀ v₀ s k) / m :=
      (eq_div_iff hm.ne').mpr (by linarith)
    rw [hacc]; dsimp [u]; ring
  have h2 : iteratedDeriv 2 u = fun s ↦ -(k / m) * u s := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', hd1, iteratedDeriv_one, hd2]
  have h3 : iteratedDeriv 3 u = fun s ↦ -(k / m) * v s := funext fun s ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h2]
    exact ((hasDerivAt_sdofFreeDisp hm hk u₀ v₀ s).const_mul (-(k / m))).deriv
  have h4 : iteratedDeriv 4 u = fun s ↦ (k / m) ^ 2 * u s := funext fun s ↦ by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, h3]
    have hv_s : sdofFreeAcc m u₀ v₀ s k = -(k / m) * u s := by
      have := congrFun hd2 s; rwa [(hasDerivAt_sdofFreeVel m u₀ v₀ s k).deriv] at this
    exact (((hasDerivAt_sdofFreeVel m u₀ v₀ s k).const_mul (-(k / m))).deriv).trans
      (by rw [hv_s]; ring)
  have h5 : iteratedDeriv 5 u = fun s ↦ (k / m) ^ 2 * v s := funext fun s ↦ by
    rw [show (5 : ℕ) = 4 + 1 from rfl, iteratedDeriv_succ, h4]
    exact ((hasDerivAt_sdofFreeDisp hm hk u₀ v₀ s).const_mul ((k / m) ^ 2)).deriv
  let B := fscBasisFreeSDOF m k (u t_i) (v t_i)
  fin_cases j
  · change B 1 = u t_i; simp [B, fscBasisFreeSDOF_def]
  · change B 2 = iteratedDeriv 1 u t_i; simp [B, fscBasisFreeSDOF_def, iteratedDeriv_one, hd1]
  · change B 3 = iteratedDeriv 2 u t_i; simp [B, fscBasisFreeSDOF_def, h2]
  · change B 4 = iteratedDeriv 3 u t_i; simp [B, fscBasisFreeSDOF_def, h3]
  · change B 5 = iteratedDeriv 4 u t_i; simp [B, fscBasisFreeSDOF_def, h4]
  · change B 6 = iteratedDeriv 5 u t_i; simp [B, fscBasisFreeSDOF_def, h5]
/-- **Modal stiffness projection identity**: projecting `k(ξ) * ∑ j, uMode j * Ψ j ξ` onto `Ψ i`
decomposes into `∑ j, ((∫ ξ, Ψ i ξ * (k ξ * Ψ j ξ) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ) * uMode j`. -/
theorem modalStiffnessProjection_eq_sum {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} {P : ℕ}
    (Ψ : Fin (P + 1) → Lp ℝ 2 μ) (k : Ξ → ℝ) (uMode : Fin (P + 1) → ℝ) (i : Fin (P + 1))
    (hint : ∀ j : Fin (P + 1), Integrable (fun xi ↦ Ψ i xi * (k xi * Ψ j xi)) μ) :
    (∫ xi, Ψ i xi * (k xi * (∑ j : Fin (P + 1), uMode j * Ψ j xi)) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ =
      ∑ j : Fin (P + 1),
        ((∫ xi, Ψ i xi * (k xi * Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ) * uMode j := by
  have hfun : (fun xi ↦ Ψ i xi * (k xi * ∑ j : Fin (P + 1), uMode j * Ψ j xi)) =
      fun xi ↦ ∑ j : Fin (P + 1), uMode j * (Ψ i xi * (k xi * Ψ j xi)) := by
    ext xi; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun j _ ↦ (hint j).const_mul (uMode j), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_const_mul]; ring
end FreeVibrationSDOF

/-! ### 5. Sinusoidally Forced SDOF Analytical Response, Stochastic IVP, and FSC Basis -/

section ForcedVibrationSDOF
/-- Exact analytical displacement response of an undamped linear SDOF oscillator
$m \ddot{u} + k u = q \sin t$ (`m ≠ k`, `0 < m`, `0 < k`). -/
noncomputable def sdofForcedDisp (m u₀ v₀ t k q : ℝ) : ℝ :=
  sdofFreeDisp m u₀ v₀ t k +
    (q / (k - m)) * (Real.sin t - Real.sin (sdofNatFreq m k * t) / sdofNatFreq m k)
/-- Definitional formula for `sdofForcedDisp`. -/
theorem sdofForcedDisp_def (m u₀ v₀ t k q : ℝ) :
    sdofForcedDisp m u₀ v₀ t k q = sdofFreeDisp m u₀ v₀ t k +
      (q / (k - m)) * (Real.sin t - Real.sin (sdofNatFreq m k * t) / sdofNatFreq m k) := rfl
/-- Exact analytical velocity response of the sinusoidally forced SDOF oscillator. -/
noncomputable def sdofForcedVel (m u₀ v₀ t k q : ℝ) : ℝ :=
  sdofFreeVel m u₀ v₀ t k + (q / (k - m)) * (Real.cos t - Real.cos (sdofNatFreq m k * t))
/-- Definitional formula for `sdofForcedVel`. -/
theorem sdofForcedVel_def (m u₀ v₀ t k q : ℝ) :
    sdofForcedVel m u₀ v₀ t k q = sdofFreeVel m u₀ v₀ t k +
      (q / (k - m)) * (Real.cos t - Real.cos (sdofNatFreq m k * t)) := rfl
@[simp, grind =]
theorem sdofForcedDisp_zero (m u₀ v₀ k q : ℝ) : sdofForcedDisp m u₀ v₀ 0 k q = u₀ := by
  simp [sdofForcedDisp_def]
@[simp, grind =]
theorem sdofForcedVel_zero (m u₀ v₀ k q : ℝ) : sdofForcedVel m u₀ v₀ 0 k q = v₀ := by
  simp [sdofForcedVel_def]
/-- Smoothness ($C^\infty$) of `t ↦ sdofForcedDisp m u₀ v₀ t k q` on `ℝ`. -/
theorem contDiff_sdofForcedDisp (m u₀ v₀ k q : ℝ) :
    ContDiff ℝ ∞ (fun t ↦ sdofForcedDisp m u₀ v₀ t k q) := by
  have heq : (fun t ↦ sdofForcedDisp m u₀ v₀ t k q) = fun t ↦
      (u₀ * Real.cos (sdofNatFreq m k * t) +
        (v₀ / sdofNatFreq m k) * Real.sin (sdofNatFreq m k * t)) +
      (q / (k - m)) * (Real.sin t - Real.sin (sdofNatFreq m k * t) / sdofNatFreq m k) := by
    ext t; rw [sdofForcedDisp_def, sdofFreeDisp_def]
  rw [heq]; fun_prop
/-- Time derivative of `sdofForcedDisp` equals `sdofForcedVel` for `0 < m` and `0 < k`. -/
theorem hasDerivAt_sdofForcedDisp {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (u₀ v₀ q t : ℝ) :
    HasDerivAt (fun s ↦ sdofForcedDisp m u₀ v₀ s k q) (sdofForcedVel m u₀ v₀ t k q) t := by
  have hw : sdofNatFreq m k ≠ 0 := sdofNatFreq_ne_zero hm hk
  have hsin_w : HasDerivAt (fun s ↦ Real.sin (sdofNatFreq m k * s) / sdofNatFreq m k)
      (Real.cos (sdofNatFreq m k * t)) t := by
    refine (((Real.hasDerivAt_sin (sdofNatFreq m k * t)).comp t
      ((hasDerivAt_id t).const_mul (sdofNatFreq m k))).div_const (sdofNatFreq m k)).congr_deriv ?_
    simp only [mul_one]; field_simp [hw]
  have hp : HasDerivAt
      (fun s ↦ (q / (k - m)) * (Real.sin s - Real.sin (sdofNatFreq m k * s) / sdofNatFreq m k))
      ((q / (k - m)) * (Real.cos t - Real.cos (sdofNatFreq m k * t))) t :=
    ((Real.hasDerivAt_sin t).fun_sub hsin_w).const_mul (q / (k - m))
  simpa only [sdofForcedDisp_def, sdofForcedVel_def] using
    (hasDerivAt_sdofFreeDisp hm hk u₀ v₀ t).fun_add hp
/-- Initial velocity identity `deriv (fun t ↦ sdofForcedDisp m u₀ v₀ t k q) 0 = v₀` (`0 < m`,
`0 < k`). -/
theorem deriv_sdofForcedDisp_zero {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (u₀ v₀ q : ℝ) :
    deriv (fun t ↦ sdofForcedDisp m u₀ v₀ t k q) 0 = v₀ := by
  rw [(hasDerivAt_sdofForcedDisp hm hk u₀ v₀ q 0).deriv, sdofForcedVel_zero]
private lemma hasDerivAt_sdofForcedVel (m u₀ v₀ k q t : ℝ) :
    HasDerivAt (fun s ↦ sdofForcedVel m u₀ v₀ s k q)
      (sdofFreeAcc m u₀ v₀ t k +
        (q / (k - m)) * (-Real.sin t + sdofNatFreq m k * Real.sin (sdofNatFreq m k * t))) t := by
  have hcos_w : HasDerivAt (fun s ↦ Real.cos (sdofNatFreq m k * s))
      (-Real.sin (sdofNatFreq m k * t) * sdofNatFreq m k) t :=
    (Real.hasDerivAt_cos (sdofNatFreq m k * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (sdofNatFreq m k))
  have hp : HasDerivAt (fun s ↦ (q / (k - m)) * (Real.cos s - Real.cos (sdofNatFreq m k * s)))
      ((q / (k - m)) * (-Real.sin t + sdofNatFreq m k * Real.sin (sdofNatFreq m k * t))) t :=
    (((Real.hasDerivAt_cos t).fun_sub hcos_w).const_mul (q / (k - m))).congr_deriv (by ring)
  simpa only [sdofForcedVel_def] using (hasDerivAt_sdofFreeVel m u₀ v₀ t k).fun_add hp
/-- **Exact forced-vibration ODE satisfaction**: for `0 < m`, `0 < k`, and `m ≠ k`,
`sdofForcedDisp` satisfies `m * u''(t) + k * u(t) = q * sin t` for all `t : ℝ`. -/
theorem sdofForcedDisp_ode_eq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (hmk : m ≠ k)
    (u₀ v₀ q t : ℝ) :
    m * iteratedDeriv 2 (fun s ↦ sdofForcedDisp m u₀ v₀ s k q) t +
      k * sdofForcedDisp m u₀ v₀ t k q = q * Real.sin t := by
  have hd1 : deriv (fun s ↦ sdofForcedDisp m u₀ v₀ s k q) =
      fun s ↦ sdofForcedVel m u₀ v₀ s k q :=
    funext fun s ↦ (hasDerivAt_sdofForcedDisp hm hk u₀ v₀ q s).deriv
  have hd2 : iteratedDeriv 2 (fun s ↦ sdofForcedDisp m u₀ v₀ s k q) t =
      sdofFreeAcc m u₀ v₀ t k +
        (q / (k - m)) * (-Real.sin t + sdofNatFreq m k * Real.sin (sdofNatFreq m k * t)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', hd1, iteratedDeriv_one]
    exact (hasDerivAt_sdofForcedVel m u₀ v₀ k q t).deriv
  rw [hd2, sdofForcedDisp_def]
  have hfree := sdofFree_ode_eq hm hk u₀ v₀ t
  let w := sdofNatFreq m k
  have hw : w ≠ 0 := sdofNatFreq_ne_zero hm hk
  have hkm : k - m ≠ 0 := sub_ne_zero.mpr hmk.symm
  have hmw : m * w = k / w := by
    apply mul_right_cancel₀ hw
    calc m * w * w = m * w ^ 2 := by ring
      _ = m * (k / m) := by dsimp [w]; rw [sdofNatFreq_sq hm hk.le]
      _ = k := mul_div_cancel₀ k hm.ne'
      _ = k / w * w := (div_mul_cancel₀ k hw).symm
  have hpart : m * ((q / (k - m)) * (-Real.sin t + w * Real.sin (w * t))) +
      k * ((q / (k - m)) * (Real.sin t - Real.sin (w * t) / w)) = q * Real.sin t := by
    calc m * ((q / (k - m)) * (-Real.sin t + w * Real.sin (w * t))) +
          k * ((q / (k - m)) * (Real.sin t - Real.sin (w * t) / w))
        = (q / (k - m)) * ((k - m) * Real.sin t +
            (m * w - k / w) * Real.sin (w * t)) := by ring
      _ = (q / (k - m)) * ((k - m) * Real.sin t) := by rw [hmw, sub_self, zero_mul, add_zero]
      _ = q * Real.sin t := by field_simp [hkm]
  dsimp [w] at hpart; linarith
/-- **Intended-domain witness for forced SDOF stochastic IVP**: on the two-dimensional product law
`Measure.pi ![uniformMeasure 340 460, intervalBetaMeasure 51 69 2 5]` with mass `m = 100`
(`340 > 100`, so `k ≠ m` almost everywhere), `sdofForcedDisp 100 u₀ v₀` satisfies
`SatisfiesStochasticIVP` on `[0, T]` (`0 < T`). -/
theorem satisfiesStochasticIVP_sdofForcedDisp {T : ℝ} (hT : 0 < T) (u₀ v₀ : ℝ) :
    let μ : Measure (Fin 2 → ℝ) :=
      Measure.pi ![TauCeti.Probability.uniformMeasure 340 460, intervalBetaMeasure 51 69 2 5]
    IsProbabilityMeasure μ ∧
      SatisfiesStochasticIVP T μ
        (fun t xi ↦ sdofForcedDisp 100 u₀ v₀ t (xi 0) (xi 1)) (fun _ _ ↦ 100)
        (fun t xi ↦ xi 0 * sdofForcedDisp 100 u₀ v₀ t (xi 0) (xi 1))
        (fun t xi ↦ xi 1 * Real.sin t) (fun _ ↦ u₀) (fun _ ↦ v₀) := by
  intro μ
  have hmarg : ∀ i : Fin 2, IsProbabilityMeasure
      (![TauCeti.Probability.uniformMeasure 340 460, intervalBetaMeasure 51 69 2 5] i) := by
    intro i; fin_cases i
    · exact caseStudy1_isProbabilityMeasure
    · exact forcedAmpBeta_isProbabilityMeasure
  have hprob : IsProbabilityMeasure μ := inferInstance
  refine ⟨hprob, satisfiesStochasticIVP_of_contDiff hT (fun _ _ _ ↦ by norm_num) ?_⟩
  have hae0 : ∀ᵐ xi ∂μ, xi 0 ∈ Set.Ioc (340 : ℝ) 460 :=
    (Measure.quasiMeasurePreserving_eval
      ![TauCeti.Probability.uniformMeasure 340 460, intervalBetaMeasure 51 69 2 5] 0).ae
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  filter_upwards [hae0] with xi hxi0
  have hk_pos : 0 < xi 0 := by linarith [hxi0.1]
  have hmk : (100 : ℝ) ≠ xi 0 := by linarith [hxi0.1]
  have hm_pos : (0 : ℝ) < 100 := by norm_num
  refine ⟨(contDiff_sdofForcedDisp 100 u₀ v₀ (xi 0) (xi 1)).of_le (by simp),
    sdofForcedDisp_zero 100 u₀ v₀ (xi 0) (xi 1),
    deriv_sdofForcedDisp_zero hm_pos hk_pos u₀ v₀ (xi 1), fun t _ ↦ ?_⟩
  have hd2_eq : deriv (deriv fun r ↦ sdofForcedDisp 100 u₀ v₀ r (xi 0) (xi 1)) t =
      iteratedDeriv (1 + 1) (fun r ↦ sdofForcedDisp 100 u₀ v₀ r (xi 0) (xi 1)) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hd2_eq]; exact sdofForcedDisp_ode_eq hm_pos hk_pos hmk u₀ v₀ (xi 1) t
/-- Non-orthogonalized 7-element FSC candidate basis at time $t_i$ for the sinusoidally forced
linear SDOF oscillator $m \ddot{u} + k u = q \sin t$. -/
noncomputable def fscBasisForcedSDOF (m k q t_i u_ti v_ti : ℝ) : Fin 7 → ℝ :=
  let a₂ := (1 / m) * (q * Real.sin t_i - k * u_ti)
  let a₃ := (1 / m) * (q * Real.cos t_i - k * v_ti)
  let a₄ := (1 / m) * (-q * Real.sin t_i - k * a₂)
  let a₅ := (1 / m) * (-q * Real.cos t_i - k * a₃)
  ![1, u_ti, v_ti, a₂, a₃, a₄, a₅]
/-- Definitional formula for `fscBasisForcedSDOF`. -/
theorem fscBasisForcedSDOF_def (m k q t_i u_ti v_ti : ℝ) :
    fscBasisForcedSDOF m k q t_i u_ti v_ti =
      let a₂ := (1 / m) * (q * Real.sin t_i - k * u_ti)
      let a₃ := (1 / m) * (q * Real.cos t_i - k * v_ti)
      let a₄ := (1 / m) * (-q * Real.sin t_i - k * a₂)
      let a₅ := (1 / m) * (-q * Real.cos t_i - k * a₃)
      ![1, u_ti, v_ti, a₂, a₃, a₄, a₅] := rfl
/-- Exact jet consistency of `fscBasisForcedSDOF`: for `0 < m`, `0 < k`, `m ≠ k`, each candidate
entry `j.succ` (`j : Fin 6`) evaluated along `sdofForcedDisp` equals
`iteratedDeriv j (fun t ↦ sdofForcedDisp m u₀ v₀ t k q) t_i`. -/
theorem fscBasisForcedSDOF_succ_eq_iteratedDeriv {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hmk : m ≠ k) (u₀ v₀ q t_i : ℝ) (j : Fin 6) :
    fscBasisForcedSDOF m k q t_i (sdofForcedDisp m u₀ v₀ t_i k q)
        (deriv (fun t ↦ sdofForcedDisp m u₀ v₀ t k q) t_i) j.succ =
      iteratedDeriv (j : ℕ) (fun t ↦ sdofForcedDisp m u₀ v₀ t k q) t_i := by
  let u : ℝ → ℝ := fun t ↦ sdofForcedDisp m u₀ v₀ t k q
  have hcd5 : ContDiff ℝ 5 u := (contDiff_sdofForcedDisp m u₀ v₀ k q).of_le (by simp)
  have hdu : ∀ s, HasDerivAt u (deriv u s) s :=
    fun s ↦ (hcd5.differentiable (by norm_num) s).hasDerivAt
  have hd_iter : ∀ {n : ℕ}, (n : ℕ∞ω) < 5 → ∀ s,
      HasDerivAt (iteratedDeriv n u) (iteratedDeriv (n + 1) u s) s := fun {n} hn s ↦ by
    have hd := (hcd5.differentiable_iteratedDeriv n hn s).hasDerivAt
    rwa [← congrFun (iteratedDeriv_succ (n := n) (f := u)) s] at hd
  have h2 : iteratedDeriv 2 u = fun s ↦ (1 / m) * (q * Real.sin s - k * u s) := funext fun s ↦ by
    have hode := sdofForcedDisp_ode_eq hm hk hmk u₀ v₀ q s
    dsimp [u] at hode ⊢; rw [one_div, inv_mul_eq_div, eq_div_iff hm.ne']; linarith
  have h3 : iteratedDeriv 3 u = fun s ↦ (1 / m) * (q * Real.cos s - k * deriv u s) :=
    funext fun s ↦ by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h2]
      exact ((((Real.hasDerivAt_sin s).const_mul q).fun_sub
        ((hdu s).const_mul k)).const_mul (1 / m)).deriv
  have h4 : iteratedDeriv 4 u =
      fun s ↦ (1 / m) * (-q * Real.sin s - k * iteratedDeriv 2 u s) := funext fun s ↦ by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, h3]
    have hd1 : HasDerivAt (deriv u) (iteratedDeriv 2 u s) s := by
      simpa only [iteratedDeriv_one] using hd_iter (n := 1) (by norm_num) s
    exact ((((Real.hasDerivAt_cos s).const_mul q).fun_sub
      (hd1.const_mul k)).const_mul (1 / m)).deriv.trans (by ring)
  have h5 : iteratedDeriv 5 u =
      fun s ↦ (1 / m) * (-q * Real.cos s - k * iteratedDeriv 3 u s) := funext fun s ↦ by
    rw [show (5 : ℕ) = 4 + 1 from rfl, iteratedDeriv_succ, h4]
    exact (((((Real.hasDerivAt_sin s).const_mul (-q)).fun_sub
      ((hd_iter (n := 2) (by norm_num) s).const_mul k)).const_mul (1 / m))).deriv
  let B := fscBasisForcedSDOF m k q t_i (u t_i) (deriv u t_i)
  fin_cases j
  · change B 1 = u t_i; simp [B, fscBasisForcedSDOF_def]
  · change B 2 = iteratedDeriv 1 u t_i; simp [B, fscBasisForcedSDOF_def, iteratedDeriv_one]
  · change B 3 = iteratedDeriv 2 u t_i; simp [B, fscBasisForcedSDOF_def, h2]
  · change B 4 = iteratedDeriv 3 u t_i; simp [B, fscBasisForcedSDOF_def, h3]
  · change B 5 = iteratedDeriv 4 u t_i; simp [B, fscBasisForcedSDOF_def, h4, h2]
  · change B 6 = iteratedDeriv 5 u t_i; simp [B, fscBasisForcedSDOF_def, h5, h3]
end ForcedVibrationSDOF

/-! ### 6. Cubic Duffing Nonlinear SDOF: 4-Tensor Galerkin Projection, FSC Basis, and Energy -/

section DuffingNonlinearSDOF
/-- **4-tensor Galerkin projection for the cubic Duffing restoring force**: for
`uComb ξ = ∑ j, uMode j * Ψ j ξ`, projecting `(1 + ρ(ξ) uComb(ξ)^2) k(ξ) uComb(ξ)` onto `Ψ i`
yields the sum of the 2-tensor linear stiffness contraction and the 4-tensor cubic contraction. -/
theorem modalDuffingProjection_eq_sum {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} {P : ℕ}
    (Ψ : Fin (P + 1) → Lp ℝ 2 μ) (k ρ : Ξ → ℝ) (uMode : Fin (P + 1) → ℝ) (i : Fin (P + 1))
    (hint_lin : ∀ j : Fin (P + 1), Integrable (fun xi ↦ Ψ i xi * (k xi * Ψ j xi)) μ)
    (hint_cub : ∀ j l r : Fin (P + 1),
      Integrable (fun xi ↦ Ψ i xi * (ρ xi * k xi * Ψ j xi * Ψ l xi * Ψ r xi)) μ) :
    let uComb : Ξ → ℝ := fun xi ↦ ∑ j : Fin (P + 1), uMode j * Ψ j xi
    (∫ xi, Ψ i xi * ((1 + ρ xi * (uComb xi) ^ 2) * k xi * uComb xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ =
      (∑ j : Fin (P + 1),
          ((∫ xi, Ψ i xi * (k xi * Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ) * uMode j) +
        ∑ j : Fin (P + 1), ∑ l : Fin (P + 1), ∑ r : Fin (P + 1),
          ((∫ xi, Ψ i xi * (ρ xi * k xi * Ψ j xi * Ψ l xi * Ψ r xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ) *
            (uMode j * uMode l * uMode r) := by
  intro uComb
  let linFun : Ξ → ℝ := fun xi ↦ Ψ i xi * (k xi * uComb xi)
  let cubTerm (j l r : Fin (P + 1)) : Ξ → ℝ := fun xi ↦
    (uMode j * uMode l * uMode r) * (Ψ i xi * (ρ xi * k xi * Ψ j xi * Ψ l xi * Ψ r xi))
  let cubFun : Ξ → ℝ := fun xi ↦
    ∑ j : Fin (P + 1), ∑ l : Fin (P + 1), ∑ r : Fin (P + 1), cubTerm j l r xi
  have hlin_eq : linFun = fun xi ↦ ∑ j : Fin (P + 1), uMode j * (Ψ i xi * (k xi * Ψ j xi)) := by
    ext xi; dsimp [linFun, uComb]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin_int : Integrable linFun μ := by
    rw [hlin_eq]; exact integrable_finsetSum _ fun j _ ↦ (hint_lin j).const_mul (uMode j)
  have hcub_int_lr : ∀ j l : Fin (P + 1),
      Integrable (fun xi ↦ ∑ r : Fin (P + 1), cubTerm j l r xi) μ :=
    fun j l ↦ integrable_finsetSum _ fun r _ ↦ (hint_cub j l r).const_mul _
  have hcub_int_j : ∀ j : Fin (P + 1),
      Integrable (fun xi ↦ ∑ l : Fin (P + 1), ∑ r : Fin (P + 1), cubTerm j l r xi) μ :=
    fun j ↦ integrable_finsetSum _ fun l _ ↦ hcub_int_lr j l
  have hcub_int : Integrable cubFun μ := integrable_finsetSum _ fun j _ ↦ hcub_int_j j
  have hsplit : (fun xi ↦ Ψ i xi * ((1 + ρ xi * (uComb xi) ^ 2) * k xi * uComb xi)) =
      fun xi ↦ linFun xi + cubFun xi := by
    ext xi
    have hcube : Ψ i xi * (ρ xi * k xi * (uComb xi * uComb xi * uComb xi)) = cubFun xi := by
      calc Ψ i xi * (ρ xi * k xi * (uComb xi * uComb xi * uComb xi))
          = Ψ i xi * (ρ xi * k xi * ((∑ j, uMode j * Ψ j xi) *
              (∑ l, uMode l * Ψ l xi) * (∑ r, uMode r * Ψ r xi))) := rfl
        _ = ∑ j, ∑ l, ∑ r, cubTerm j l r xi := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp [cubTerm]; ring
    calc Ψ i xi * ((1 + ρ xi * (uComb xi) ^ 2) * k xi * uComb xi)
        = linFun xi + Ψ i xi * (ρ xi * k xi * (uComb xi * uComb xi * uComb xi)) := by
          dsimp [linFun]; ring
      _ = linFun xi + cubFun xi := by rw [hcube]
  rw [hsplit, integral_add hlin_int hcub_int, add_div]
  congr 1
  · exact modalStiffnessProjection_eq_sum Ψ k uMode i hint_lin
  · dsimp [cubFun]
    rw [integral_finsetSum _ fun j _ ↦ hcub_int_j j, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hcub_int_lr j l, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum _ fun r _ ↦ (hint_cub j l r).const_mul _, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [integral_const_mul]; ring
/-- Non-orthogonalized 6-element FSC candidate basis `(Φ_0, ..., Φ_5)` at time $t_i$ for the
autonomous cubic Duffing oscillator $m \ddot{u} + (1 + \rho u^2) k u = 0$. -/
noncomputable def fscBasisDuffingSDOF (m k ρ u_ti v_ti : ℝ) : Fin 6 → ℝ :=
  let a₂ := -(k / m) * (1 + ρ * u_ti ^ 2) * u_ti
  let a₃ := -(k / m) * (1 + 3 * ρ * u_ti ^ 2) * v_ti
  let a₄ := -(k / m) * (1 + 3 * ρ * u_ti ^ 2) * a₂ - (6 * ρ * k / m) * v_ti ^ 2 * u_ti
  ![1, u_ti, v_ti, a₂, a₃, a₄]
/-- Definitional formula for `fscBasisDuffingSDOF`. -/
theorem fscBasisDuffingSDOF_def (m k ρ u_ti v_ti : ℝ) :
    fscBasisDuffingSDOF m k ρ u_ti v_ti =
      let a₂ := -(k / m) * (1 + ρ * u_ti ^ 2) * u_ti
      let a₃ := -(k / m) * (1 + 3 * ρ * u_ti ^ 2) * v_ti
      let a₄ := -(k / m) * (1 + 3 * ρ * u_ti ^ 2) * a₂ - (6 * ρ * k / m) * v_ti ^ 2 * u_ti
      ![1, u_ti, v_ti, a₂, a₃, a₄] := rfl
/-- **Exact nonlinear jet consistency of `fscBasisDuffingSDOF`**: along any $C^4$ trajectory
`u : ℝ → ℝ` solving `m * u''(t) + (1 + ρ * u(t)^2) * k * u(t) = 0` (`m ≠ 0`), every entry `j.succ`
(`j : Fin 5`) equals `iteratedDeriv j u t_i`, matching `exactNonlinearJet4_duffing` at `j = 4`. -/
theorem fscBasisDuffingSDOF_succ_eq_iteratedDeriv {m k ρ : ℝ} (hm : m ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u)
    (hode : ∀ t, m * iteratedDeriv 2 u t + (1 + ρ * (u t) ^ 2) * k * u t = 0)
    (t_i : ℝ) (j : Fin 5) :
    fscBasisDuffingSDOF m k ρ (u t_i) (deriv u t_i) j.succ = iteratedDeriv (j : ℕ) u t_i := by
  have hode_std : ∀ s, iteratedDeriv 2 u s = -(k / m) * (1 + ρ * (u s) ^ 2) * u s := fun s ↦ by
    have hmul : iteratedDeriv 2 u s * m = -((1 + ρ * (u s) ^ 2) * k * u s) := by linarith [hode s]
    rw [← eq_div_iff hm] at hmul; rw [hmul]; ring
  fin_cases j
  · simp [fscBasisDuffingSDOF_def]
  · simp [fscBasisDuffingSDOF_def, iteratedDeriv_one]
  · simp [fscBasisDuffingSDOF_def, hode_std]
  · change fscBasisDuffingSDOF m k ρ (u t_i) (deriv u t_i) 4 = iteratedDeriv 3 u t_i
    rw [iteratedDeriv_three_eq_paperAutoJet3 (g := fun x _ ↦ -(k / m) * (1 + ρ * x ^ 2) * x)
        (hu.of_le (by norm_num)) (by fun_prop) hode_std t_i, paperAutoJet3_def]
    have hdu : deriv (fun x : ℝ ↦ -(k / m) * (1 + ρ * x ^ 2) * x) (u t_i) =
        -(k / m) * (1 + 3 * ρ * (u t_i) ^ 2) := by
      have heq : (fun x : ℝ ↦ -(k / m) * (1 + ρ * x ^ 2) * x) =
          fun x ↦ -(k / m) * x - (k / m * ρ) * x ^ 3 := by ext x; ring
      rw [heq]
      exact (((hasDerivAt_id (u t_i)).const_mul (-(k / m))).fun_sub
        ((hasDerivAt_pow 3 (u t_i)).const_mul (k / m * ρ))).deriv.trans (by ring)
    have hdv : deriv (fun _ : ℝ ↦ -(k / m) * (1 + ρ * (u t_i) ^ 2) * u t_i) (deriv u t_i) = 0 :=
      deriv_const _ _
    rw [hdu, hdv, zero_mul, add_zero]; simp [fscBasisDuffingSDOF_def]
  · change fscBasisDuffingSDOF m k ρ (u t_i) (deriv u t_i) 5 = iteratedDeriv 4 u t_i
    rw [iteratedDeriv_four_eq_exactNonlinearJet4
        (f := fun _ x _ ↦ -(k / m) * (1 + ρ * x ^ 2) * x) hu (by fun_prop) hode_std t_i,
      exactNonlinearJet4_duffing k m ρ u t_i, hode_std t_i]
    simp [fscBasisDuffingSDOF_def]
/-- Mechanical Hamiltonian
$E(u, v) = \frac{1}{2} m v^2 + \frac{1}{2} k u^2 + \frac{1}{4} \rho k u^4$ of the undamped cubic
Duffing oscillator. -/
noncomputable def duffingEnergy (m k ρ u v : ℝ) : ℝ :=
  (1 / 2) * m * v ^ 2 + (1 / 2) * k * u ^ 2 + (1 / 4) * ρ * k * u ^ 4
/-- Definitional formula for `duffingEnergy`. -/
theorem duffingEnergy_def (m k ρ u v : ℝ) :
    duffingEnergy m k ρ u v =
      (1 / 2) * m * v ^ 2 + (1 / 2) * k * u ^ 2 + (1 / 4) * ρ * k * u ^ 4 := rfl
/-- Time derivative of `duffingEnergy` along any $C^2$ trajectory `u : ℝ → ℝ`: equals
`u'(t) * (m * u''(t) + (1 + ρ * u(t)^2) * k * u(t))`. -/
theorem hasDerivAt_duffingEnergy (m k ρ : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    HasDerivAt (fun s ↦ duffingEnergy m k ρ (u s) (deriv u s))
      (deriv u t * (m * iteratedDeriv 2 u t + (1 + ρ * (u t) ^ 2) * k * u t)) t := by
  have hu0 : HasDerivAt u (deriv u t) t := (hu.differentiable (by norm_num) t).hasDerivAt
  have hu1 : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
    have hcd1 : ContDiff ℝ 1 (deriv u) := by simpa using hu.iterate_deriv' 1 1
    have hd := (hcd1.differentiable (by norm_num) t).hasDerivAt
    rwa [show deriv (deriv u) t = iteratedDeriv 2 u t by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]] at hd
  have hv2 : HasDerivAt (fun s ↦ (1 / 2) * m * (deriv u s) ^ 2)
      (m * deriv u t * iteratedDeriv 2 u t) t :=
    ((hu1.fun_pow 2).const_mul ((1 / 2) * m)).congr_deriv (by ring)
  have hu2 : HasDerivAt (fun s ↦ (1 / 2) * k * (u s) ^ 2) (k * u t * deriv u t) t :=
    ((hu0.fun_pow 2).const_mul ((1 / 2) * k)).congr_deriv (by ring)
  have hu4 : HasDerivAt (fun s ↦ (1 / 4) * ρ * k * (u s) ^ 4)
      (ρ * k * (u t) ^ 3 * deriv u t) t :=
    ((hu0.fun_pow 4).const_mul ((1 / 4) * ρ * k)).congr_deriv (by ring)
  simpa only [duffingEnergy_def] using ((hv2.fun_add hu2).fun_add hu4).congr_deriv (by ring)
/-- **Conservation of the Duffing Hamiltonian**: along any $C^2$ solution `u : ℝ → ℝ` of
`m * u''(t) + (1 + ρ * u(t)^2) * k * u(t) = 0`, `duffingEnergy m k ρ (u t) (deriv u t)` is
invariant across all `t : ℝ`. -/
theorem duffingEnergy_conserved (m k ρ : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hode : ∀ t, m * iteratedDeriv 2 u t + (1 + ρ * (u t) ^ 2) * k * u t = 0) (t : ℝ) :
    duffingEnergy m k ρ (u t) (deriv u t) = duffingEnergy m k ρ (u 0) (deriv u 0) := by
  have hd : ∀ s, HasDerivAt (fun r ↦ duffingEnergy m k ρ (u r) (deriv u r)) 0 s := fun s ↦ by
    simpa only [hode s, mul_zero] using hasDerivAt_duffingEnergy m k ρ hu s
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
end DuffingNonlinearSDOF

end Papers.arxiv_2105_10544
