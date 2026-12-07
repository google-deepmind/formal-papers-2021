module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Prescribing discrete
   Gaussian curvature on polyhedral surfaces", arXiv:2110.12326v1,
   https://arxiv.org/abs/2110.12326v1. Original paper copyright (c) 2021 Xu Xu, Chao Zheng,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12326.AlphaCurvature

/-!
# Inequality Constraint Sets, Variational Reduction, and Subsequential Coercivity

This module formalizes Section 3 (Proposition 3.1, Lemma 3.2, Theorem 3.3, and the Lagrange
multiplier claim) and Section 4 (Theorem 4.1) of Xu Xu and Chao Zheng, *Prescribing discrete
Gaussian curvature on polyhedral surfaces* (`arXiv:2110.12326v1`), building on
`Papers.arxiv_2110_12326.AlphaCurvature`:

1. **Equality constraint boundary hypersurface**: `Papers.arxiv_2110_12326.constraintBoundary` with
   its definitional and `@[simp, grind =]` membership API and `[Nontrivial]` tetrahedral witness.
2. **Closedness, regime-omission counterexamples, and sharp unboundedness**: unconditional
   closedness of $\mathcal{A}, \mathcal{B}, \mathcal{C}$ and the boundary hypersurface, compiling
   `[Nontrivial]` counterexamples refuting unconditional unboundedness when the Euler-characteristic
   sign fails, and sharp repaired nonemptiness and unboundedness theorems.
3. **Boundary-attainment shift law and constrained variational realization**: standard Lean axioms
   shift-law boundary attainment, algebraic Lagrange-multiplier equivalence, smooth
   logarithmic-shift retraction criticality engine, and concrete Gu–Luo–Sun–Wu $\alpha$-curvature
   realization.
4. **Subsequential coercivity minimum principle on proper pseudometric spaces**: compiling
   `[Nontrivial]` empty-domain counterexample, sharp repaired minimum theorem on `ProperSpace`, and
   `[Nontrivial]` quadratic half-space witness on `Fin 2 → ℝ`.

## Main declarations

- `Papers.arxiv_2110_12326.constraintBoundary`,
  `Papers.arxiv_2110_12326.isClosed_constraintBoundary`
- `Papers.arxiv_2110_12326.isClosed_constraintSetA`,
  `Papers.arxiv_2110_12326.isClosed_constraintSetB`,
  `Papers.arxiv_2110_12326.isClosed_constraintSetC`
- `Papers.arxiv_2110_12326.isBounded_constraintSetA_tetra_counterexample`,
  `Papers.arxiv_2110_12326.isBounded_constraintSetC_tetra_counterexample`,
  `Papers.arxiv_2110_12326.isBounded_constraintSetB_genusTwo_counterexample`
- `Papers.arxiv_2110_12326.nonempty_and_not_isBounded_constraintSetA`,
  `Papers.arxiv_2110_12326.nonempty_and_not_isBounded_constraintSetB`,
  `Papers.arxiv_2110_12326.nonempty_and_not_isBounded_constraintSetC`
- `Papers.arxiv_2110_12326.mem_constraintBoundary_of_isMinOn_constraintSetA`,
  `Papers.arxiv_2110_12326.mem_constraintBoundary_of_isMinOn_constraintSetB`,
  `Papers.arxiv_2110_12326.mem_constraintBoundary_of_isMinOn_constraintSetC`
- `Papers.arxiv_2110_12326.lagrange_multiplier_eq_neg_inv`,
  `Papers.arxiv_2110_12326.exists_lagrange_multiplier_iff_realize`
- `Papers.arxiv_2110_12326.realize_of_isMinOn_constraintSetA`,
  `Papers.arxiv_2110_12326.realize_of_isMinOn_constraintSetB`,
  `Papers.arxiv_2110_12326.realize_of_isMinOn_constraintSetC`
- `Papers.arxiv_2110_12326.alphaCurvature_eq_of_isMinOn_constraintSetA`,
  `Papers.arxiv_2110_12326.alphaCurvature_eq_of_isMinOn_constraintSetB`,
  `Papers.arxiv_2110_12326.alphaCurvature_eq_of_isMinOn_constraintSetC`,
  `Papers.arxiv_2110_12326.glsw_inequality_constraints_theorem`
- `Papers.arxiv_2110_12326.not_exists_isMinOn_empty_counterexample`,
  `Papers.arxiv_2110_12326.exists_isMinOn_of_subseq_tendsto_atTop`,
  `Papers.arxiv_2110_12326.exists_isMinOn_quad_halfspace_fin_two`

## Source correspondence

- Specification file: `main.tex`
- Section 3 (lines 632–748):
  - Boundary hypersurface (line 685): `Papers.arxiv_2110_12326.constraintBoundary`,
    `Papers.arxiv_2110_12326.exists_mem_and_notMem_constraintBoundary_tetra`
  - Proposition 3.1 (lines 652–675):
    `Papers.arxiv_2110_12326.isClosed_constraintSetA`,
    `Papers.arxiv_2110_12326.isClosed_constraintSetB`,
    `Papers.arxiv_2110_12326.isClosed_constraintSetC`,
    `Papers.arxiv_2110_12326.isClosed_constraintBoundary`,
    `Papers.arxiv_2110_12326.isBounded_constraintSetA_tetra_counterexample`,
    `Papers.arxiv_2110_12326.isBounded_constraintSetC_tetra_counterexample`,
    `Papers.arxiv_2110_12326.isBounded_constraintSetB_genusTwo_counterexample`,
    `Papers.arxiv_2110_12326.nonempty_and_not_isBounded_constraintSetA`,
    `Papers.arxiv_2110_12326.nonempty_and_not_isBounded_constraintSetB`,
    `Papers.arxiv_2110_12326.nonempty_and_not_isBounded_constraintSetC`
  - Lemma 3.2 (lines 678–701):
    `Papers.arxiv_2110_12326.mem_constraintBoundary_of_isMinOn_constraintSetA`,
    `Papers.arxiv_2110_12326.mem_constraintBoundary_of_isMinOn_constraintSetB`,
    `Papers.arxiv_2110_12326.mem_constraintBoundary_of_isMinOn_constraintSetC`
  - Theorem 3.3 and Lagrange-Multiplier Claim (lines 705–747):
    `Papers.arxiv_2110_12326.lagrange_multiplier_eq_neg_inv`,
    `Papers.arxiv_2110_12326.exists_lagrange_multiplier_iff_realize`,
    `Papers.arxiv_2110_12326.realize_of_isMinOn_constraintSetA`,
    `Papers.arxiv_2110_12326.realize_of_isMinOn_constraintSetB`,
    `Papers.arxiv_2110_12326.realize_of_isMinOn_constraintSetC`,
    `Papers.arxiv_2110_12326.alphaCurvature_eq_of_isMinOn_constraintSetA`,
    `Papers.arxiv_2110_12326.alphaCurvature_eq_of_isMinOn_constraintSetB`,
    `Papers.arxiv_2110_12326.alphaCurvature_eq_of_isMinOn_constraintSetC`,
    `Papers.arxiv_2110_12326.glsw_inequality_constraints_theorem`
- Section 4 (lines 757–761):
  - Theorem 4.1:
    `Papers.arxiv_2110_12326.not_exists_isMinOn_empty_counterexample`,
    `Papers.arxiv_2110_12326.exists_isMinOn_of_subseq_tendsto_atTop`,
    `Papers.arxiv_2110_12326.exists_isMinOn_quad_halfspace_fin_two`

## Formalization notes

1. `main.tex`, Proposition 3.1 (lines 652–675): asserts unconditionally that $\mathcal{A}$,
   $\mathcal{B}$, and $\mathcal{C}$ are unbounded closed subsets of $\mathbb{R}^V$ for any marked
   polyhedral surface $(S, V, d)$, nonzero $\alpha \in \mathbb{R}$, and $\overline{R} : V \to
   \mathbb{R}$. While closedness holds unconditionally (`isClosed_constraintSetA`,
   `isClosed_constraintSetB`, `isClosed_constraintSetC`), unboundedness fails whenever the
   Euler-characteristic or curvature sign hypotheses are violated, in which case the set is empty
   and hence bounded. Concrete `[Nontrivial]` counterexamples: on `tetraRibbonGraph`
   ($\chi = 2 > 0$) with $\overline{R} \equiv -1$, both $\mathcal{A}$ and $\mathcal{C}$ equal
   $\emptyset$ and satisfy `Bornology.IsBounded` (`isBounded_constraintSetA_tetra_counterexample`,
   `isBounded_constraintSetC_tetra_counterexample`); on `genusTwoTriRibbonGraph`
   ($\chi = -2 < 0$) with $\overline{R} \equiv 1$, $\mathcal{B}$ equals $\emptyset$ and satisfies
   `Bornology.IsBounded` (`isBounded_constraintSetB_genusTwo_counterexample`). Repaired under the
   sharp regime hypotheses (`nonempty_and_not_isBounded_constraintSetA`,
   `nonempty_and_not_isBounded_constraintSetB`, `nonempty_and_not_isBounded_constraintSetC`).
2. `main.tex`, Theorem 4.1 (lines 757–761): omits the nonemptiness hypothesis $A \neq \emptyset$.
   On $\mathbb{R}^2$ with $A = \emptyset$ and $f = 0$, $A$ is closed, $f$ is continuous on $A$,
   and every unbounded sequence in $A$ vacuously admits a subsequence along which $f \to +\infty$,
   yet $f$ attains no minimum on $A$ (`not_exists_isMinOn_empty_counterexample`). Repaired by
   requiring `A.Nonempty` (`exists_isMinOn_of_subseq_tendsto_atTop`).
-/

public section

noncomputable section

open DiscreteConformal PaperLib.DiscreteConformal Filter Metric Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2110_12326

/-! ### Part 1: Equality Constraint Boundary Hypersurface -/

/-- Equality constraint hypersurface
$\{u \in \mathbb{R}^V \mid \sum_{i \in V} \overline{R}_i e^{\alpha u_i} = 2\pi\chi(S)\}$. -/
def constraintBoundary (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S] {V : Type*}
    [Fintype V] (α : ℝ) (Rbar : V → ℝ) : Set (V → ℝ) :=
  {u : V → ℝ | ∑ i : V, Rbar i * Real.exp (α * u i) = 2 * Real.pi * (TauCeti.eulerChar S : ℝ)}

/-- Definitional unfolding of `constraintBoundary`. -/
theorem constraintBoundary_def (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (α : ℝ) (Rbar : V → ℝ) :
    constraintBoundary S α Rbar =
      {u : V → ℝ |
        ∑ i : V, Rbar i * Real.exp (α * u i) = 2 * Real.pi * (TauCeti.eulerChar S : ℝ)} := by rfl

/-- Membership characterization for `constraintBoundary`. -/
@[simp, grind =]
theorem mem_constraintBoundary {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] {α : ℝ} {Rbar u : V → ℝ} :
    u ∈ constraintBoundary S α Rbar ↔
      ∑ i : V, Rbar i * Real.exp (α * u i) = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) := by rfl

/-- Non-vacuity and non-tautology witness on `[Nontrivial tetraRibbonGraph.Vertex]`: on the
tetrahedral surface ($\chi = 2$) with $\alpha = 1$ and $\overline{R} \equiv \pi$, `0` lies in
`constraintBoundary` while `fun _ ↦ 1` does not. -/
theorem exists_mem_and_notMem_constraintBoundary_tetra :
    let S := TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph
    (0 : tetraRibbonGraph.Vertex → ℝ) ∈
        constraintBoundary S 1 (fun _ : tetraRibbonGraph.Vertex ↦ Real.pi) ∧
      (fun _ : tetraRibbonGraph.Vertex ↦ (1 : ℝ)) ∉
        constraintBoundary S 1 (fun _ : tetraRibbonGraph.Vertex ↦ Real.pi) := by
  have hcard : Fintype.card tetraRibbonGraph.Vertex = 4 := by decide
  have heuler :
      TauCeti.eulerChar
        (TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph) = 2 :=
    (TauCeti.eulerChar_equilateralSurface _ _).trans eulerChar_tetraRibbonGraph
  refine ⟨?_, ?_⟩
  · rw [mem_constraintBoundary, heuler]
    simp [hcard]
    ring
  · rw [mem_constraintBoundary, heuler]
    simp only [one_mul, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat,
      Int.cast_ofNat]
    intro heq
    have hexp : (1 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    nlinarith [Real.pi_pos]

/-! ### Part 2: Closedness, Counterexamples, and Sharp Unboundedness -/

private lemma continuous_sum_mul_exp {V : Type*} [Fintype V] (α : ℝ) (Rbar : V → ℝ) :
    Continuous (fun u : V → ℝ ↦ ∑ i : V, Rbar i * Real.exp (α * u i)) := by
  fun_prop

private lemma sum_mul_exp_neg_of_nonpos_ne_zero {V : Type*} [Fintype V] {α : ℝ} {Rbar : V → ℝ}
    (hR_le : ∀ i : V, Rbar i ≤ 0) (hR_ne : ∃ i : V, Rbar i ≠ 0) (u : V → ℝ) :
    ∑ i : V, Rbar i * Real.exp (α * u i) < 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hR_ne
  have hi₀_neg : Rbar i₀ < 0 := lt_of_le_of_ne (hR_le i₀) hi₀
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hfirst : Rbar i₀ * Real.exp (α * u i₀) < 0 := mul_neg_of_neg_of_pos hi₀_neg (Real.exp_pos _)
  have hrest : ∑ i ∈ Finset.univ.erase i₀, Rbar i * Real.exp (α * u i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hR_le i) (Real.exp_pos _).le
  linarith

private lemma sum_neg_of_nonpos_ne_zero {V : Type*} [Fintype V] {Rbar : V → ℝ}
    (hR_le : ∀ i : V, Rbar i ≤ 0) (hR_ne : ∃ i : V, Rbar i ≠ 0) :
    ∑ i : V, Rbar i < 0 := by
  simpa using sum_mul_exp_neg_of_nonpos_ne_zero (α := 0) hR_le hR_ne 0

private lemma sum_mul_exp_add_const {V : Type*} [Fintype V] (α : ℝ) (Rbar u : V → ℝ) (c : ℝ) :
    ∑ i : V, Rbar i * Real.exp (α * (u i + c)) =
      Real.exp (α * c) * ∑ i : V, Rbar i * Real.exp (α * u i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_add, Real.exp_add]; ring

private lemma sum_mul_exp_const {V : Type*} [Fintype V] (Rbar : V → ℝ) (x : ℝ) :
    ∑ i : V, Rbar i * Real.exp x = Real.exp x * ∑ i : V, Rbar i := by
  rw [← Finset.sum_mul, mul_comm]

/-- The constraint boundary hypersurface `constraintBoundary S α Rbar` is closed in `V → ℝ` for
every surface `S`, exponent `α`, and prescribed function `Rbar`. -/
theorem isClosed_constraintBoundary (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (α : ℝ) (Rbar : V → ℝ) :
    IsClosed (constraintBoundary S α Rbar) :=
  isClosed_eq (continuous_sum_mul_exp α Rbar) continuous_const

/-- The constraint set `constraintSetA S α Rbar` is closed in `V → ℝ` unconditionally (reducing to
a closed superlevel set when `Rbar ≤ 0` and `Rbar ≢ 0`, and to `∅` otherwise). -/
theorem isClosed_constraintSetA (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (α : ℝ) (Rbar : V → ℝ) :
    IsClosed (constraintSetA S α Rbar) := by
  by_cases hR : (∀ i : V, Rbar i ≤ 0) ∧ ∃ i : V, Rbar i ≠ 0
  · have heq : constraintSetA S α Rbar =
        {u : V → ℝ |
          2 * Real.pi * (TauCeti.eulerChar S : ℝ) ≤ ∑ i : V, Rbar i * Real.exp (α * u i)} := by
      ext u
      simp only [mem_constraintSetA, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2.1,
        fun hle ↦ ⟨sum_mul_exp_neg_of_nonpos_ne_zero hR.1 hR.2 u, hle, hR.1, hR.2⟩⟩
    rw [heq]
    exact isClosed_le continuous_const (continuous_sum_mul_exp α Rbar)
  · have heq : constraintSetA S α Rbar = ∅ := by
      ext u
      simp only [mem_constraintSetA, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hR h.2.2
    rw [heq]
    exact isClosed_empty

/-- The constraint set `constraintSetB S α Rbar` is closed in `V → ℝ` unconditionally (reducing to
a closed sublevel set when `V` is nonempty and `Rbar > 0`, and to `∅` otherwise). -/
theorem isClosed_constraintSetB (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (α : ℝ) (Rbar : V → ℝ) :
    IsClosed (constraintSetB S α Rbar) := by
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · have heq : constraintSetB S α Rbar = ∅ := by
      ext u
      simp [mem_constraintSetB]
    rw [heq]
    exact isClosed_empty
  · by_cases hR : ∀ i : V, 0 < Rbar i
    · have heq : constraintSetB S α Rbar =
          {u : V → ℝ |
            ∑ i : V, Rbar i * Real.exp (α * u i) ≤ 2 * Real.pi * (TauCeti.eulerChar S : ℝ)} := by
        ext u
        simp only [mem_constraintSetB, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2.1, fun hle ↦
          ⟨Finset.sum_pos (fun i _ ↦ mul_pos (hR i) (Real.exp_pos _)) Finset.univ_nonempty,
            hle, hR⟩⟩
      rw [heq]
      exact isClosed_le (continuous_sum_mul_exp α Rbar) continuous_const
    · have heq : constraintSetB S α Rbar = ∅ := by
        ext u
        simp only [mem_constraintSetB, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hR h.2.2
      rw [heq]
      exact isClosed_empty

/-- The constraint set `constraintSetC S α Rbar` is closed in `V → ℝ` unconditionally (reducing to
a closed sublevel set when `2π χ(S) < 0`, `Rbar ≤ 0`, and `Rbar ≢ 0`, and to `∅` otherwise). -/
theorem isClosed_constraintSetC (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (α : ℝ) (Rbar : V → ℝ) :
    IsClosed (constraintSetC S α Rbar) := by
  by_cases hC :
      2 * Real.pi * (TauCeti.eulerChar S : ℝ) < 0 ∧ (∀ i : V, Rbar i ≤ 0) ∧ ∃ i : V, Rbar i ≠ 0
  · have heq : constraintSetC S α Rbar =
        {u : V → ℝ |
          ∑ i : V, Rbar i * Real.exp (α * u i) ≤ 2 * Real.pi * (TauCeti.eulerChar S : ℝ)} := by
      ext u
      simp only [mem_constraintSetC, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.1, fun hle ↦ ⟨hle, hC.1, hC.2.1, hC.2.2⟩⟩
    rw [heq]
    exact isClosed_le (continuous_sum_mul_exp α Rbar) continuous_const
  · have heq : constraintSetC S α Rbar = ∅ := by
      ext u
      simp only [mem_constraintSetC, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hC h.2
    rw [heq]
    exact isClosed_empty

/-- Compiling `[Nontrivial]` counterexample to unconditional unboundedness of $\mathcal{A}$: on the
tetrahedral surface `EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph` ($\chi = 2
> 0$) with $\overline{R} \equiv -1 < 0$, `constraintSetA` equals `∅` and is bounded for every
`α : ℝ` (in particular every `α ≠ 0`). -/
theorem isBounded_constraintSetA_tetra_counterexample (α : ℝ) :
    constraintSetA (TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph)
        α (fun _ : tetraRibbonGraph.Vertex ↦ (-1 : ℝ)) = ∅ ∧
      Bornology.IsBounded
        (constraintSetA (TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph)
          α (fun _ : tetraRibbonGraph.Vertex ↦ (-1 : ℝ))) := by
  have hempty := tetra_alphaCurvature_and_constraintSetB_witness.2.2 α (fun _ ↦ -1)
  exact ⟨hempty, hempty ▸ Bornology.isBounded_empty⟩

/-- Compiling `[Nontrivial]` counterexample to unconditional unboundedness of $\mathcal{C}$: on the
tetrahedral surface `EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph` ($\chi = 2
> 0$) with $\overline{R} \equiv -1 < 0$, `constraintSetC` equals `∅` and is bounded for every
`α : ℝ` (in particular every `α ≠ 0`). -/
theorem isBounded_constraintSetC_tetra_counterexample (α : ℝ) :
    constraintSetC (TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph)
        α (fun _ : tetraRibbonGraph.Vertex ↦ (-1 : ℝ)) = ∅ ∧
      Bornology.IsBounded
        (constraintSetC (TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph)
          α (fun _ : tetraRibbonGraph.Vertex ↦ (-1 : ℝ))) := by
  have heuler :
      TauCeti.eulerChar
        (TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph) = 2 :=
    (TauCeti.eulerChar_equilateralSurface _ _).trans eulerChar_tetraRibbonGraph
  have hempty :
      constraintSetC (TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph)
        α (fun _ : tetraRibbonGraph.Vertex ↦ (-1 : ℝ)) = ∅ := by
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hu ↦ by
      have hneg := eulerChar_neg_of_mem_constraintSetC hu
      omega
  exact ⟨hempty, hempty ▸ Bornology.isBounded_empty⟩

/-- Compiling `[Nontrivial]` counterexample to unconditional unboundedness of $\mathcal{B}$: on the
genus-$2$ surface `EquilateralSurface genusTwoTriRibbonGraph isConnected_genusTwoTriRibbonGraph`
($\chi = -2 < 0$) with $\overline{R} \equiv 1 > 0$, `constraintSetB` equals `∅` and is bounded for
every `α : ℝ` (in particular every `α ≠ 0`). -/
theorem isBounded_constraintSetB_genusTwo_counterexample (α : ℝ) :
    constraintSetB
        (TauCeti.EquilateralSurface genusTwoTriRibbonGraph isConnected_genusTwoTriRibbonGraph)
        α (fun _ : genusTwoTriRibbonGraph.Vertex ↦ (1 : ℝ)) = ∅ ∧
      Bornology.IsBounded
        (constraintSetB
          (TauCeti.EquilateralSurface genusTwoTriRibbonGraph isConnected_genusTwoTriRibbonGraph)
          α (fun _ : genusTwoTriRibbonGraph.Vertex ↦ (1 : ℝ))) := by
  have heuler :
      TauCeti.eulerChar
        (TauCeti.EquilateralSurface genusTwoTriRibbonGraph isConnected_genusTwoTriRibbonGraph) =
        -2 :=
    (TauCeti.eulerChar_equilateralSurface _ _).trans eulerChar_genusTwoTriRibbonGraph
  have hempty :
      constraintSetB
        (TauCeti.EquilateralSurface genusTwoTriRibbonGraph isConnected_genusTwoTriRibbonGraph)
        α (fun _ : genusTwoTriRibbonGraph.Vertex ↦ (1 : ℝ)) = ∅ := by
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hu ↦ by
      have hpos := eulerChar_pos_of_mem_constraintSetB hu
      omega
  exact ⟨hempty, hempty ▸ Bornology.isBounded_empty⟩

private lemma nonempty_and_not_isBounded_of_affine_ray {V : Type*} (v₀ : V) {s : Set (V → ℝ)}
    (a b : ℝ) (hb : b ≠ 0) (hmem : ∀ t : ℝ, 0 ≤ t → (fun _ : V ↦ a + b * t) ∈ s) :
    s.Nonempty ∧ ¬ Bornology.IsBounded s := by
  refine ⟨⟨fun _ ↦ a + b * 0, hmem 0 le_rfl⟩, fun hbdd ↦ ?_⟩
  obtain ⟨M, hM⟩ := Metric.isBounded_iff.mp (hbdd.image_eval v₀)
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  let t : ℝ := (max M 0 + 1) / |b|
  have ht : 0 ≤ t := by positivity
  have hdist := hM (Set.mem_image_of_mem (Function.eval v₀) (hmem t ht))
    (Set.mem_image_of_mem (Function.eval v₀) (hmem 0 le_rfl))
  have hval : dist (a + b * t) (a + b * 0) = max M 0 + 1 := by
    rw [Real.dist_eq, mul_zero, add_zero, add_sub_cancel_left, abs_mul,
      abs_of_nonneg ht, mul_div_cancel₀ _ hb_pos.ne']
  change dist (a + b * t) (a + b * 0) ≤ M at hdist
  linarith [le_max_left M 0]

/-- Sharp repaired nonemptiness and unboundedness of `constraintSetA`: if `eulerChar S < 0`,
`α ≠ 0`, `Rbar ≤ 0`, and `Rbar ≢ 0`, then `constraintSetA S α Rbar` is nonempty and unbounded. -/
theorem nonempty_and_not_isBounded_constraintSetA {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] (hchi : TauCeti.eulerChar S < 0)
    {α : ℝ} (hα : α ≠ 0) {Rbar : V → ℝ} (hR_le : ∀ i : V, Rbar i ≤ 0)
    (hR_ne : ∃ i : V, Rbar i ≠ 0) :
    (constraintSetA S α Rbar).Nonempty ∧ ¬ Bornology.IsBounded (constraintSetA S α Rbar) := by
  obtain ⟨v₀, hv₀⟩ := hR_ne
  have hS₀ : ∑ i : V, Rbar i < 0 := sum_neg_of_nonpos_ne_zero hR_le ⟨v₀, hv₀⟩
  have hchi_neg : 2 * Real.pi * (TauCeti.eulerChar S : ℝ) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (Int.cast_lt_zero.mpr hchi)
  let q : ℝ := (2 * Real.pi * (TauCeti.eulerChar S : ℝ)) / (∑ i : V, Rbar i)
  have hq_pos : 0 < q := div_pos_of_neg_of_neg hchi_neg hS₀
  refine nonempty_and_not_isBounded_of_affine_ray v₀ (Real.log q / α) (-(1 / α))
    (neg_ne_zero.mpr (one_div_ne_zero hα)) fun t ht ↦ ?_
  rw [mem_constraintSetA]
  refine ⟨sum_mul_exp_neg_of_nonpos_ne_zero hR_le ⟨v₀, hv₀⟩ _, ?_, hR_le, v₀, hv₀⟩
  have hexp : α * (Real.log q / α + -(1 / α) * t) = Real.log q - t := by field_simp; ring
  rw [hexp, sum_mul_exp_const]
  have hexp_le : Real.exp (Real.log q - t) ≤ q :=
    (Real.exp_le_exp.mpr (sub_le_self _ ht)).trans_eq (Real.exp_log hq_pos)
  calc 2 * Real.pi * (TauCeti.eulerChar S : ℝ)
      = q * ∑ i : V, Rbar i := (div_mul_cancel₀ _ hS₀.ne).symm
    _ ≤ Real.exp (Real.log q - t) * ∑ i : V, Rbar i := mul_le_mul_of_nonpos_right hexp_le hS₀.le

/-- Sharp repaired nonemptiness and unboundedness of `constraintSetB`: if `[Nonempty V]`,
`0 < eulerChar S`, `α ≠ 0`, and `0 < Rbar i` for all `i`, then `constraintSetB S α Rbar` is
nonempty and unbounded. -/
theorem nonempty_and_not_isBounded_constraintSetB {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V]
    (hchi : 0 < TauCeti.eulerChar S) {α : ℝ} (hα : α ≠ 0) {Rbar : V → ℝ}
    (hR_pos : ∀ i : V, 0 < Rbar i) :
    (constraintSetB S α Rbar).Nonempty ∧ ¬ Bornology.IsBounded (constraintSetB S α Rbar) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hS₀ : 0 < ∑ i : V, Rbar i := Finset.sum_pos (fun i _ ↦ hR_pos i) Finset.univ_nonempty
  have hchi_pos : 0 < 2 * Real.pi * (TauCeti.eulerChar S : ℝ) :=
    mul_pos (by positivity) (Int.cast_pos.mpr hchi)
  let q : ℝ := (2 * Real.pi * (TauCeti.eulerChar S : ℝ)) / (∑ i : V, Rbar i)
  have hq_pos : 0 < q := div_pos hchi_pos hS₀
  refine nonempty_and_not_isBounded_of_affine_ray v₀ (Real.log q / α) (-(1 / α))
    (neg_ne_zero.mpr (one_div_ne_zero hα)) fun t ht ↦ ?_
  rw [mem_constraintSetB]
  refine ⟨Finset.sum_pos (fun i _ ↦ mul_pos (hR_pos i) (Real.exp_pos _)) Finset.univ_nonempty,
    ?_, hR_pos⟩
  have hexp : α * (Real.log q / α + -(1 / α) * t) = Real.log q - t := by field_simp; ring
  rw [hexp, sum_mul_exp_const]
  have hexp_le : Real.exp (Real.log q - t) ≤ q :=
    (Real.exp_le_exp.mpr (sub_le_self _ ht)).trans_eq (Real.exp_log hq_pos)
  calc Real.exp (Real.log q - t) * ∑ i : V, Rbar i
      ≤ q * ∑ i : V, Rbar i := mul_le_mul_of_nonneg_right hexp_le hS₀.le
    _ = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) := div_mul_cancel₀ _ hS₀.ne'

/-- Sharp repaired nonemptiness and unboundedness of `constraintSetC`: if `eulerChar S < 0`,
`α ≠ 0`, `Rbar ≤ 0`, and `Rbar ≢ 0`, then `constraintSetC S α Rbar` is nonempty and unbounded. -/
theorem nonempty_and_not_isBounded_constraintSetC {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] (hchi : TauCeti.eulerChar S < 0)
    {α : ℝ} (hα : α ≠ 0) {Rbar : V → ℝ} (hR_le : ∀ i : V, Rbar i ≤ 0)
    (hR_ne : ∃ i : V, Rbar i ≠ 0) :
    (constraintSetC S α Rbar).Nonempty ∧ ¬ Bornology.IsBounded (constraintSetC S α Rbar) := by
  obtain ⟨v₀, hv₀⟩ := hR_ne
  have hS₀ : ∑ i : V, Rbar i < 0 := sum_neg_of_nonpos_ne_zero hR_le ⟨v₀, hv₀⟩
  have hchi_neg : 2 * Real.pi * (TauCeti.eulerChar S : ℝ) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (Int.cast_lt_zero.mpr hchi)
  let q : ℝ := (2 * Real.pi * (TauCeti.eulerChar S : ℝ)) / (∑ i : V, Rbar i)
  have hq_pos : 0 < q := div_pos_of_neg_of_neg hchi_neg hS₀
  refine nonempty_and_not_isBounded_of_affine_ray v₀ (Real.log q / α) (1 / α)
    (one_div_ne_zero hα) fun t ht ↦ ?_
  rw [mem_constraintSetC]
  refine ⟨?_, hchi_neg, hR_le, v₀, hv₀⟩
  have hexp : α * (Real.log q / α + (1 / α) * t) = Real.log q + t := by field_simp
  rw [hexp, sum_mul_exp_const]
  have hexp_ge : q ≤ Real.exp (Real.log q + t) :=
    (Real.exp_log hq_pos).symm.trans_le (Real.exp_le_exp.mpr (le_add_of_nonneg_right ht))
  calc Real.exp (Real.log q + t) * ∑ i : V, Rbar i
      ≤ q * ∑ i : V, Rbar i := mul_le_mul_of_nonpos_right hexp_ge hS₀.le
    _ = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) := div_mul_cancel₀ _ hS₀.ne

/-! ### Part 3: Shift-Law Boundary Attainment -/

private def constraintProjShift {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (α : ℝ) (Rbar w : V → ℝ) : V → ℝ :=
  fun v ↦ w v + (1 / α) *
    Real.log ((2 * Real.pi * (TauCeti.eulerChar S : ℝ)) /
      (∑ j : V, Rbar j * Real.exp (α * w j)))

private lemma constraintProjShift_mem_constraintBoundary {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] {α : ℝ} (hα : α ≠ 0) {Rbar w : V → ℝ}
    (hq_pos : 0 < (2 * Real.pi * (TauCeti.eulerChar S : ℝ)) /
      (∑ j : V, Rbar j * Real.exp (α * w j))) :
    constraintProjShift (S := S) α Rbar w ∈ constraintBoundary S α Rbar := by
  have hdenom_ne : ∑ j : V, Rbar j * Real.exp (α * w j) ≠ 0 := fun h0 ↦ by
    simp [h0] at hq_pos
  rw [mem_constraintBoundary]
  dsimp only [constraintProjShift]
  rw [sum_mul_exp_add_const]
  have hlog : α * ((1 / α) * Real.log ((2 * Real.pi * (TauCeti.eulerChar S : ℝ)) /
      (∑ j : V, Rbar j * Real.exp (α * w j)))) =
      Real.log ((2 * Real.pi * (TauCeti.eulerChar S : ℝ)) /
        (∑ j : V, Rbar j * Real.exp (α * w j))) := by
    field_simp
  rw [hlog, Real.exp_log hq_pos, div_mul_cancel₀ _ hdenom_ne]

private lemma mem_constraintBoundary_of_shift_le {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] {E : (V → ℝ) → ℝ}
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      E (fun v ↦ w v + c) = E w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} (hα : α ≠ 0) {Rbar u : V → ℝ}
    (hchi_ne : 2 * Real.pi * (TauCeti.eulerChar S : ℝ) ≠ 0)
    (hq_pos : 0 < (2 * Real.pi * (TauCeti.eulerChar S : ℝ)) /
      (∑ i : V, Rbar i * Real.exp (α * u i)))
    (hterm_nonpos : (2 * Real.pi * (TauCeti.eulerChar S : ℝ)) *
      ((1 / α) * Real.log ((2 * Real.pi * (TauCeti.eulerChar S : ℝ)) /
        (∑ i : V, Rbar i * Real.exp (α * u i)))) ≤ 0)
    (hE_le : E u ≤ E (constraintProjShift (S := S) α Rbar u)) :
    u ∈ constraintBoundary S α Rbar := by
  set χR : ℝ := 2 * Real.pi * (TauCeti.eulerChar S : ℝ)
  set Φu : ℝ := ∑ i : V, Rbar i * Real.exp (α * u i)
  have hΦ_ne : Φu ≠ 0 := fun h0 ↦ by simp [Φu, h0] at hq_pos
  let c₀ : ℝ := (1 / α) * Real.log (χR / Φu)
  have hshift_eq : E (constraintProjShift (S := S) α Rbar u) = E u + χR * c₀ := by
    dsimp only [constraintProjShift, χR, Φu, c₀]
    exact hshift u ((1 / α) * Real.log (χR / Φu))
  have hzero_term : χR * c₀ = 0 := by linarith [hE_le.trans_eq hshift_eq]
  have hc₀_zero : c₀ = 0 := (mul_eq_zero.mp hzero_term).resolve_left hchi_ne
  have hlog_zero : Real.log (χR / Φu) = 0 :=
    (mul_eq_zero.mp hc₀_zero).resolve_left (one_div_ne_zero hα)
  have hq_one : χR / Φu = 1 := by
    rw [← Real.exp_log hq_pos, hlog_zero, Real.exp_zero]
  rw [mem_constraintBoundary]
  exact ((div_eq_one_iff_eq hΦ_ne).mp hq_one).symm

/-- Any minimizer `u` of a functional `E` satisfying the additive shift law
`E (u + c) = E u + 2π χ(S) c` on `constraintSetA S α Rbar` with `0 < α` lies on the equality
boundary `constraintBoundary S α Rbar`. -/
theorem mem_constraintBoundary_of_isMinOn_constraintSetA {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] {E : (V → ℝ) → ℝ}
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      E (fun v ↦ w v + c) = E w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} (hα : 0 < α) {Rbar u : V → ℝ} (hu : u ∈ constraintSetA S α Rbar)
    (hmin : IsMinOn E (constraintSetA S α Rbar) u) :
    u ∈ constraintBoundary S α Rbar := by
  obtain ⟨hΦ_neg, hle, hR_le, hR_ne⟩ := mem_constraintSetA.mp hu
  set χR : ℝ := 2 * Real.pi * (TauCeti.eulerChar S : ℝ)
  set Φu : ℝ := ∑ i : V, Rbar i * Real.exp (α * u i)
  have hchi_neg : χR < 0 := lt_of_le_of_lt hle hΦ_neg
  have hq_pos : 0 < χR / Φu := div_pos_of_neg_of_neg hchi_neg hΦ_neg
  have hq_ge_one : 1 ≤ χR / Φu := by
    have hprod : (χR / Φu - 1) * (-Φu) = Φu - χR := by field_simp [hΦ_neg.ne]; ring
    nlinarith
  have hc₀_nonneg : 0 ≤ (1 / α) * Real.log (χR / Φu) :=
    mul_nonneg (by positivity) (Real.log_nonneg hq_ge_one)
  have hbdry := constraintProjShift_mem_constraintBoundary hα.ne' hq_pos
  refine mem_constraintBoundary_of_shift_le hshift hα.ne' hchi_neg.ne hq_pos
    (mul_nonpos_of_nonpos_of_nonneg hchi_neg.le hc₀_nonneg) (hmin ?_)
  rw [mem_constraintSetA, mem_constraintBoundary.mp hbdry]
  exact ⟨hchi_neg, le_rfl, hR_le, hR_ne⟩

/-- Any minimizer `u` of a functional `E` satisfying the additive shift law
`E (u + c) = E u + 2π χ(S) c` on `constraintSetB S α Rbar` with `α < 0` lies on the equality
boundary `constraintBoundary S α Rbar`. -/
theorem mem_constraintBoundary_of_isMinOn_constraintSetB {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] {E : (V → ℝ) → ℝ}
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      E (fun v ↦ w v + c) = E w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} (hα : α < 0) {Rbar u : V → ℝ} (hu : u ∈ constraintSetB S α Rbar)
    (hmin : IsMinOn E (constraintSetB S α Rbar) u) :
    u ∈ constraintBoundary S α Rbar := by
  obtain ⟨hΦ_pos, hle, hR_pos⟩ := mem_constraintSetB.mp hu
  set χR : ℝ := 2 * Real.pi * (TauCeti.eulerChar S : ℝ)
  set Φu : ℝ := ∑ i : V, Rbar i * Real.exp (α * u i)
  have hchi_pos : 0 < χR := lt_of_lt_of_le hΦ_pos hle
  have hq_pos : 0 < χR / Φu := div_pos hchi_pos hΦ_pos
  have hq_ge_one : 1 ≤ χR / Φu := by
    have hprod : (χR / Φu - 1) * Φu = χR - Φu := by field_simp [hΦ_pos.ne']
    nlinarith
  have hc₀_nonpos : (1 / α) * Real.log (χR / Φu) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (one_div_neg.mpr hα).le (Real.log_nonneg hq_ge_one)
  have hbdry := constraintProjShift_mem_constraintBoundary hα.ne hq_pos
  refine mem_constraintBoundary_of_shift_le hshift hα.ne hchi_pos.ne' hq_pos
    (mul_nonpos_of_nonneg_of_nonpos hchi_pos.le hc₀_nonpos) (hmin ?_)
  rw [mem_constraintSetB, mem_constraintBoundary.mp hbdry]
  exact ⟨hchi_pos, le_rfl, hR_pos⟩

/-- Any minimizer `u` of a functional `E` satisfying the additive shift law
`E (u + c) = E u + 2π χ(S) c` on `constraintSetC S α Rbar` with `α < 0` lies on the equality
boundary `constraintBoundary S α Rbar`. -/
theorem mem_constraintBoundary_of_isMinOn_constraintSetC {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] {E : (V → ℝ) → ℝ}
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      E (fun v ↦ w v + c) = E w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} (hα : α < 0) {Rbar u : V → ℝ} (hu : u ∈ constraintSetC S α Rbar)
    (hmin : IsMinOn E (constraintSetC S α Rbar) u) :
    u ∈ constraintBoundary S α Rbar := by
  obtain ⟨hle, hchi_neg, hR_le, hR_ne⟩ := mem_constraintSetC.mp hu
  set χR : ℝ := 2 * Real.pi * (TauCeti.eulerChar S : ℝ)
  set Φu : ℝ := ∑ i : V, Rbar i * Real.exp (α * u i)
  have hΦ_neg : Φu < 0 := lt_of_le_of_lt hle hchi_neg
  have hq_pos : 0 < χR / Φu := div_pos_of_neg_of_neg hchi_neg hΦ_neg
  have hq_le_one : χR / Φu ≤ 1 := by
    have hprod : (1 - χR / Φu) * (-Φu) = χR - Φu := by field_simp [hΦ_neg.ne]; ring
    nlinarith
  have hc₀_nonneg : 0 ≤ (1 / α) * Real.log (χR / Φu) :=
    mul_nonneg_of_nonpos_of_nonpos (one_div_neg.mpr hα).le (Real.log_nonpos hq_pos.le hq_le_one)
  have hbdry := constraintProjShift_mem_constraintBoundary hα.ne hq_pos
  refine mem_constraintBoundary_of_shift_le hshift hα.ne hchi_neg.ne hq_pos
    (mul_nonpos_of_nonpos_of_nonneg hchi_neg.le hc₀_nonneg) (hmin ?_)
  rw [mem_constraintSetC, mem_constraintBoundary.mp hbdry]
  exact ⟨le_rfl, hchi_neg, hR_le, hR_ne⟩

/-! ### Part 4: Lagrange-Multiplier Claim and Smooth Retraction Criticality Engine -/

/-- Under the Gauss–Bonnet sum `∑ v, K v = 2π χ(S)` with `χ(S) ≠ 0`, `α ≠ 0`, and
`u ∈ constraintBoundary S α Rbar`, any Lagrange multiplier `lam` satisfying
`∀ v, K v + lam * α * Rbar v * exp (α * u v) = 0` equals `-(1 / α)`. -/
theorem lagrange_multiplier_eq_neg_inv {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (hchi : TauCeti.eulerChar S ≠ 0) {α : ℝ} (hα : α ≠ 0)
    {Rbar u K : V → ℝ} (hu : u ∈ constraintBoundary S α Rbar)
    (hGB : ∑ v : V, K v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ)) {lam : ℝ}
    (hlam : ∀ v : V, K v + lam * α * Rbar v * Real.exp (α * u v) = 0) :
    lam = -(1 / α) := by
  have hsum : ∑ v : V, (K v + lam * α * Rbar v * Real.exp (α * u v)) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ hlam v
  have hsplit : ∑ v : V, (K v + lam * α * Rbar v * Real.exp (α * u v)) =
      (∑ v : V, K v) + lam * α * ∑ v : V, Rbar v * Real.exp (α * u v) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  rw [hsplit, hGB, mem_constraintBoundary.mp hu] at hsum
  have hchi_ne : 2 * Real.pi * (TauCeti.eulerChar S : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hchi)
  have hprod : (1 + lam * α) * (2 * Real.pi * (TauCeti.eulerChar S : ℝ)) = 0 := by linarith
  have h1 : 1 + lam * α = 0 := (mul_eq_zero.mp hprod).resolve_right hchi_ne
  exact eq_of_sub_eq_zero (by field_simp; linarith)

/-- Algebraic Lagrange-multiplier equivalence: when `χ(S) ≠ 0`, `α ≠ 0`,
`u ∈ constraintBoundary S α Rbar`, and `∑ v, K v = 2π χ(S)`, existence of a Lagrange multiplier
`lam` with `∀ v, K v + lam * α * Rbar v * exp (α * u v) = 0` is equivalent to prescribed
combinatorial $\alpha$-curvature `∀ v, K v / exp (α * u v) = Rbar v`. -/
theorem exists_lagrange_multiplier_iff_realize {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] (hchi : TauCeti.eulerChar S ≠ 0) {α : ℝ}
    (hα : α ≠ 0) {Rbar u K : V → ℝ} (hu : u ∈ constraintBoundary S α Rbar)
    (hGB : ∑ v : V, K v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ)) :
    (∃ lam : ℝ, ∀ v : V, K v + lam * α * Rbar v * Real.exp (α * u v) = 0) ↔
      ∀ v : V, K v / Real.exp (α * u v) = Rbar v := by
  constructor
  · rintro ⟨lam, hlam⟩ v
    have hlam_eq := lagrange_multiplier_eq_neg_inv hchi hα hu hGB hlam
    have hv := hlam v
    have hprod : lam * α = -1 := by rw [hlam_eq]; field_simp
    rw [hprod] at hv
    rw [div_eq_iff (Real.exp_pos (α * u v)).ne']
    linarith
  · intro hreal
    refine ⟨-(1 / α), fun v ↦ ?_⟩
    have hv : K v = Rbar v * Real.exp (α * u v) :=
      (div_eq_iff (Real.exp_pos (α * u v)).ne').mp (hreal v)
    rw [hv]
    field_simp
    ring

private lemma realize_of_boundary_retraction {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] {E : (V → ℝ) → ℝ}
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      E (fun v ↦ w v + c) = E w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    (hchi_ne : 2 * Real.pi * (TauCeti.eulerChar S : ℝ) ≠ 0) {α : ℝ} (hα : α ≠ 0)
    {Rbar u K : V → ℝ} (hu_bdry : u ∈ constraintBoundary S α Rbar)
    (hmin_proj : ∀ w : V → ℝ, E u ≤ E (constraintProjShift (S := S) α Rbar w))
    (hderiv : HasFDerivAt E
      (∑ v : V, K v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u) :
    ∀ v : V, K v / Real.exp (α * u v) = Rbar v := by
  classical
  set χR : ℝ := 2 * Real.pi * (TauCeti.eulerChar S : ℝ)
  let Φ : (V → ℝ) → ℝ := fun w ↦ ∑ j : V, Rbar j * Real.exp (α * w j)
  let Ψ : (V → ℝ) → ℝ := fun w ↦ E w + χR * ((1 / α) * Real.log (χR / Φ w))
  have hΦu : Φ u = χR := mem_constraintBoundary.mp hu_bdry
  have hΨ_eq : ∀ w : V → ℝ, Ψ w = E (constraintProjShift (S := S) α Rbar w) := fun w ↦ by
    dsimp only [Ψ, Φ, χR, constraintProjShift]
    exact (hshift w ((1 / α) * Real.log (χR / Φ w))).symm
  have hΨu : Ψ u = E u := by
    dsimp only [Ψ]
    rw [hΦu, div_self hchi_ne, Real.log_one, mul_zero, mul_zero, add_zero]
  intro v
  let δ : V → ℝ := fun w ↦ if w = v then 1 else 0
  let γ : ℝ → (V → ℝ) := fun t ↦ u + t • δ
  have hγ : HasDerivAt γ δ 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add u
  have hγ0 : γ 0 = u := by simp [γ]
  have hE_γ : HasDerivAt (fun t : ℝ ↦ E (γ t)) (K v) 0 := by
    have hcomp := (hγ0 ▸ hderiv).comp_hasDerivAt 0 hγ
    have hval : (∑ w : V, K w • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) w) δ =
        K v := by
      simp [δ]
    exact hval ▸ hcomp
  have hg_deriv : HasDerivAt (fun t : ℝ ↦ Φ (γ t)) (α * (Rbar v * Real.exp (α * u v))) 0 := by
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j : V, Rbar j * Real.exp (α * (u j + t * δ j)))
        (∑ j : V, Rbar j * (Real.exp (α * u j) * (α * δ j))) 0 := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hlin : HasDerivAt (fun t : ℝ ↦ α * (u j + t * δ j)) (α * δ j) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (δ j)).const_add (u j)).const_mul α
      have hexp := (Real.hasDerivAt_exp (α * (u j + 0 * δ j))).comp 0 hlin
      rw [zero_mul, add_zero] at hexp
      exact hexp.const_mul (Rbar j)
    have hval : ∑ j : V, Rbar j * (Real.exp (α * u j) * (α * δ j)) =
        α * (Rbar v * Real.exp (α * u v)) := by
      simp [δ]
      ring
    exact hval ▸ hsum
  have hg0 : Φ (γ 0) = χR := by rw [hγ0, hΦu]
  have hquot_deriv : HasDerivAt (fun t : ℝ ↦ χR / Φ (γ t))
      (-(α * (Rbar v * Real.exp (α * u v))) / χR) 0 := by
    have hinv := (hg_deriv.inv (hg0 ▸ hchi_ne)).const_mul χR
    have hsimp : χR * (-(α * (Rbar v * Real.exp (α * u v))) / Φ (γ 0) ^ 2) =
        -(α * (Rbar v * Real.exp (α * u v))) / χR := by
      rw [hg0]
      field_simp [hchi_ne]
    exact (hsimp ▸ hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (div_eq_mul_inv χR (Φ (γ t))).symm)
  have hquot0 : χR / Φ (γ 0) = 1 := by rw [hg0, div_self hchi_ne]
  have hlog_deriv : HasDerivAt (fun t : ℝ ↦ χR * ((1 / α) * Real.log (χR / Φ (γ t))))
      (-(Rbar v * Real.exp (α * u v))) 0 := by
    have hlog := ((hquot_deriv.log (hquot0 ▸ one_ne_zero)).const_mul (1 / α)).const_mul χR
    have hsimp : χR * (1 / α * (-(α * (Rbar v * Real.exp (α * u v))) / χR / (χR / Φ (γ 0)))) =
        -(Rbar v * Real.exp (α * u v)) := by
      rw [hquot0, div_one]
      field_simp [hchi_ne, hα]
    exact hsimp ▸ hlog
  have hΨ_deriv : HasDerivAt (fun t : ℝ ↦ Ψ (γ t)) (K v - Rbar v * Real.exp (α * u v)) 0 := by
    have hadd := hE_γ.fun_add hlog_deriv
    exact sub_eq_add_neg (K v) (Rbar v * Real.exp (α * u v)) ▸ hadd
  have hloc_min : IsLocalMin (fun t : ℝ ↦ Ψ (γ t)) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    change Ψ (γ 0) ≤ Ψ (γ t)
    rw [hγ0, hΨu, hΨ_eq (γ t)]
    exact hmin_proj (γ t)
  have hzero : K v - Rbar v * Real.exp (α * u v) = 0 := hloc_min.hasDerivAt_eq_zero hΨ_deriv
  rw [div_eq_iff (Real.exp_pos (α * u v)).ne']
  linarith

/-- Constrained variational realization on `constraintSetA`: if `E` satisfies the shift law
`E (w + c) = E w + 2π χ(S) c` and has Fréchet derivative `∑ v, K v • proj v` at a minimizer `u` of
`E` on `constraintSetA S α Rbar` with `0 < α`, then `u ∈ constraintBoundary S α Rbar` and
`∀ v, K v / exp (α * u v) = Rbar v`. -/
theorem realize_of_isMinOn_constraintSetA {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] {E : (V → ℝ) → ℝ}
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      E (fun v ↦ w v + c) = E w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} (hα : 0 < α) {Rbar u K : V → ℝ} (hu : u ∈ constraintSetA S α Rbar)
    (hmin : IsMinOn E (constraintSetA S α Rbar) u)
    (hderiv : HasFDerivAt E
      (∑ v : V, K v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u) :
    u ∈ constraintBoundary S α Rbar ∧ ∀ v : V, K v / Real.exp (α * u v) = Rbar v := by
  have hu_bdry := mem_constraintBoundary_of_isMinOn_constraintSetA hshift hα hu hmin
  obtain ⟨hΦ_neg, hle, hR_le, hR_ne⟩ := mem_constraintSetA.mp hu
  have hchi_neg : 2 * Real.pi * (TauCeti.eulerChar S : ℝ) < 0 := lt_of_le_of_lt hle hΦ_neg
  have hq_pos : ∀ w : V → ℝ,
      0 < (2 * Real.pi * (TauCeti.eulerChar S : ℝ)) / (∑ j : V, Rbar j * Real.exp (α * w j)) :=
    fun w ↦ div_pos_of_neg_of_neg hchi_neg (sum_mul_exp_neg_of_nonpos_ne_zero hR_le hR_ne w)
  refine ⟨hu_bdry, realize_of_boundary_retraction hshift hchi_neg.ne hα.ne' hu_bdry
    (fun w ↦ hmin ?_) hderiv⟩
  have hbdry_w := constraintProjShift_mem_constraintBoundary hα.ne' (hq_pos w)
  rw [mem_constraintSetA, mem_constraintBoundary.mp hbdry_w]
  exact ⟨hchi_neg, le_rfl, hR_le, hR_ne⟩

/-- Constrained variational realization on `constraintSetB`: if `E` satisfies the shift law
`E (w + c) = E w + 2π χ(S) c` and has Fréchet derivative `∑ v, K v • proj v` at a minimizer `u` of
`E` on `constraintSetB S α Rbar` with `α < 0`, then `u ∈ constraintBoundary S α Rbar` and
`∀ v, K v / exp (α * u v) = Rbar v`. -/
theorem realize_of_isMinOn_constraintSetB {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] {E : (V → ℝ) → ℝ}
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      E (fun v ↦ w v + c) = E w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} (hα : α < 0) {Rbar u K : V → ℝ} (hu : u ∈ constraintSetB S α Rbar)
    (hmin : IsMinOn E (constraintSetB S α Rbar) u)
    (hderiv : HasFDerivAt E
      (∑ v : V, K v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u) :
    u ∈ constraintBoundary S α Rbar ∧ ∀ v : V, K v / Real.exp (α * u v) = Rbar v := by
  have hu_bdry := mem_constraintBoundary_of_isMinOn_constraintSetB hshift hα hu hmin
  obtain ⟨hΦ_pos, hle, hR_pos⟩ := mem_constraintSetB.mp hu
  have hchi_pos : 0 < 2 * Real.pi * (TauCeti.eulerChar S : ℝ) := lt_of_lt_of_le hΦ_pos hle
  have _ : Nonempty V := nonempty_of_mem_constraintSetB hu
  have hq_pos : ∀ w : V → ℝ,
      0 < (2 * Real.pi * (TauCeti.eulerChar S : ℝ)) / (∑ j : V, Rbar j * Real.exp (α * w j)) :=
    fun w ↦ div_pos hchi_pos
      (Finset.sum_pos (fun j _ ↦ mul_pos (hR_pos j) (Real.exp_pos _)) Finset.univ_nonempty)
  refine ⟨hu_bdry, realize_of_boundary_retraction hshift hchi_pos.ne' hα.ne hu_bdry
    (fun w ↦ hmin ?_) hderiv⟩
  have hbdry_w := constraintProjShift_mem_constraintBoundary hα.ne (hq_pos w)
  rw [mem_constraintSetB, mem_constraintBoundary.mp hbdry_w]
  exact ⟨hchi_pos, le_rfl, hR_pos⟩

/-- Constrained variational realization on `constraintSetC`: if `E` satisfies the shift law
`E (w + c) = E w + 2π χ(S) c` and has Fréchet derivative `∑ v, K v • proj v` at a minimizer `u` of
`E` on `constraintSetC S α Rbar` with `α < 0`, then `u ∈ constraintBoundary S α Rbar` and
`∀ v, K v / exp (α * u v) = Rbar v`. -/
theorem realize_of_isMinOn_constraintSetC {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] {E : (V → ℝ) → ℝ}
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      E (fun v ↦ w v + c) = E w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} (hα : α < 0) {Rbar u K : V → ℝ} (hu : u ∈ constraintSetC S α Rbar)
    (hmin : IsMinOn E (constraintSetC S α Rbar) u)
    (hderiv : HasFDerivAt E
      (∑ v : V, K v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u) :
    u ∈ constraintBoundary S α Rbar ∧ ∀ v : V, K v / Real.exp (α * u v) = Rbar v := by
  have hu_bdry := mem_constraintBoundary_of_isMinOn_constraintSetC hshift hα hu hmin
  obtain ⟨-, hchi_neg, hR_le, hR_ne⟩ := mem_constraintSetC.mp hu
  have hq_pos : ∀ w : V → ℝ,
      0 < (2 * Real.pi * (TauCeti.eulerChar S : ℝ)) / (∑ j : V, Rbar j * Real.exp (α * w j)) :=
    fun w ↦ div_pos_of_neg_of_neg hchi_neg (sum_mul_exp_neg_of_nonpos_ne_zero hR_le hR_ne w)
  refine ⟨hu_bdry, realize_of_boundary_retraction hshift hchi_neg.ne hα.ne hu_bdry
    (fun w ↦ hmin ?_) hderiv⟩
  have hbdry_w := constraintProjShift_mem_constraintBoundary hα.ne (hq_pos w)
  rw [mem_constraintSetC, mem_constraintBoundary.mp hbdry_w]
  exact ⟨le_rfl, hchi_neg, hR_le, hR_ne⟩

/-- Polyhedral $\alpha$-curvature realization on `constraintSetA`: if `E` satisfies the shift law
and has gradient `g'.vertexCurvature` at a minimizer `u` on `constraintSetA S α Rbar` with
`0 < α`, then `u ∈ constraintBoundary S α Rbar` and `alphaCurvature g' α u = Rbar`. -/
theorem alphaCurvature_eq_of_isMinOn_constraintSetA {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] {embed : V ↪ S}
    {g' : PolyhedralMetric S embed} {E : (V → ℝ) → ℝ}
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      E (fun v ↦ w v + c) = E w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} (hα : 0 < α) {Rbar u : V → ℝ} (hu : u ∈ constraintSetA S α Rbar)
    (hmin : IsMinOn E (constraintSetA S α Rbar) u)
    (hderiv : HasFDerivAt E
      (∑ v : V, g'.vertexCurvature v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v)
      u) :
    u ∈ constraintBoundary S α Rbar ∧ alphaCurvature g' α u = Rbar := by
  obtain ⟨hbdry, hreal⟩ := realize_of_isMinOn_constraintSetA hshift hα hu hmin hderiv
  exact ⟨hbdry, funext fun v ↦ (alphaCurvature_apply g' α u v).trans (hreal v)⟩

/-- Polyhedral $\alpha$-curvature realization on `constraintSetB`: if `E` satisfies the shift law
and has gradient `g'.vertexCurvature` at a minimizer `u` on `constraintSetB S α Rbar` with
`α < 0`, then `u ∈ constraintBoundary S α Rbar` and `alphaCurvature g' α u = Rbar`. -/
theorem alphaCurvature_eq_of_isMinOn_constraintSetB {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] {embed : V ↪ S}
    {g' : PolyhedralMetric S embed} {E : (V → ℝ) → ℝ}
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      E (fun v ↦ w v + c) = E w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} (hα : α < 0) {Rbar u : V → ℝ} (hu : u ∈ constraintSetB S α Rbar)
    (hmin : IsMinOn E (constraintSetB S α Rbar) u)
    (hderiv : HasFDerivAt E
      (∑ v : V, g'.vertexCurvature v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v)
      u) :
    u ∈ constraintBoundary S α Rbar ∧ alphaCurvature g' α u = Rbar := by
  obtain ⟨hbdry, hreal⟩ := realize_of_isMinOn_constraintSetB hshift hα hu hmin hderiv
  exact ⟨hbdry, funext fun v ↦ (alphaCurvature_apply g' α u v).trans (hreal v)⟩

/-- Polyhedral $\alpha$-curvature realization on `constraintSetC`: if `E` satisfies the shift law
and has gradient `g'.vertexCurvature` at a minimizer `u` on `constraintSetC S α Rbar` with
`α < 0`, then `u ∈ constraintBoundary S α Rbar` and `alphaCurvature g' α u = Rbar`. -/
theorem alphaCurvature_eq_of_isMinOn_constraintSetC {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] {embed : V ↪ S}
    {g' : PolyhedralMetric S embed} {E : (V → ℝ) → ℝ}
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      E (fun v ↦ w v + c) = E w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} (hα : α < 0) {Rbar u : V → ℝ} (hu : u ∈ constraintSetC S α Rbar)
    (hmin : IsMinOn E (constraintSetC S α Rbar) u)
    (hderiv : HasFDerivAt E
      (∑ v : V, g'.vertexCurvature v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v)
      u) :
    u ∈ constraintBoundary S α Rbar ∧ alphaCurvature g' α u = Rbar := by
  obtain ⟨hbdry, hreal⟩ := realize_of_isMinOn_constraintSetC hshift hα hu hmin hderiv
  exact ⟨hbdry, funext fun v ↦ (alphaCurvature_apply g' α u v).trans (hreal v)⟩

/-- Concrete Gu–Luo–Sun–Wu global energy variational reduction on a compact, Hausdorff, connected
marked polyhedral surface `(S, embed, g)` admitting a geodesic triangulation: there exist the
global discrete conformal parameterization `metricAt` (parameterizing the discrete conformal class
up to marked isometry and transforming additive shifts into metric rescalings) and the canonical
$C^2$ convex global energy `energy` (normalized by `energy 0 = 0`, having Fréchet gradient
`(metricAt u).vertexCurvature`, and satisfying the topological Gauss–Bonnet shift law) such that
every constrained minimizer of `energy` on `constraintSetA` (`0 < α`), `constraintSetB` (`α < 0`),
or `constraintSetC` (`α < 0`) lies on `constraintBoundary S α Rbar` and realizes prescribed
combinatorial $\alpha$-curvature `alphaCurvature (metricAt u) α u = Rbar`. -/
theorem glsw_inequality_constraints_theorem
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g)) :
    ∃ (metricAt : (V → ℝ) → PolyhedralMetric S embed) (energy : (V → ℝ) → ℝ),
      metricAt 0 = g ∧
      (∀ u : V → ℝ, IsDiscreteConformal g (metricAt u)) ∧
      (∀ g' : PolyhedralMetric S embed, IsDiscreteConformal g g' →
        ∃! u : V → ℝ, IsMarkedIsometric g' (metricAt u)) ∧
      (∀ (u : V → ℝ) (c : ℝ),
        IsMarkedIsometric (metricAt (fun v ↦ u v + c))
          ((metricAt u).scale (Real.exp c) (Real.exp_pos c))) ∧
      ContDiff ℝ 2 energy ∧
      ConvexOn ℝ Set.univ energy ∧
      StrictConvexOn ℝ {u : V → ℝ | ∑ v : V, u v = 0} energy ∧
      energy 0 = 0 ∧
      (∀ u : V → ℝ, HasFDerivAt energy
        (∑ v : V, (metricAt u).vertexCurvature v •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u) ∧
      (∀ (u : V → ℝ) (c : ℝ),
        energy (fun v ↦ u v + c) =
          energy u + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c) ∧
      (∀ {α : ℝ} {Rbar u : V → ℝ}, 0 < α → u ∈ constraintSetA S α Rbar →
        IsMinOn energy (constraintSetA S α Rbar) u →
        u ∈ constraintBoundary S α Rbar ∧ alphaCurvature (metricAt u) α u = Rbar) ∧
      (∀ {α : ℝ} {Rbar u : V → ℝ}, α < 0 → u ∈ constraintSetB S α Rbar →
        IsMinOn energy (constraintSetB S α Rbar) u →
        u ∈ constraintBoundary S α Rbar ∧ alphaCurvature (metricAt u) α u = Rbar) ∧
      (∀ {α : ℝ} {Rbar u : V → ℝ}, α < 0 → u ∈ constraintSetC S α Rbar →
        IsMinOn energy (constraintSetC S α Rbar) u →
        u ∈ constraintBoundary S α Rbar ∧ alphaCurvature (metricAt u) α u = Rbar) := by
  obtain ⟨metricAt, energy, _, _, _, _, h0, hdc, hparam, hscale, _, _, _, _, _, _, _, _, hc2,
    hconv, hsconv, he0, hfderiv, hshift, _⟩ := glsw_discrete_uniformization_variational g htri
  refine ⟨metricAt, energy, h0, fun u ↦ (hdc u).1, hparam, hscale, hc2, hconv, hsconv, he0,
    hfderiv, hshift, ?_, ?_, ?_⟩
  · intro α Rbar u hα hu hmin
    exact alphaCurvature_eq_of_isMinOn_constraintSetA hshift hα hu hmin (hfderiv u)
  · intro α Rbar u hα hu hmin
    exact alphaCurvature_eq_of_isMinOn_constraintSetB hshift hα hu hmin (hfderiv u)
  · intro α Rbar u hα hu hmin
    exact alphaCurvature_eq_of_isMinOn_constraintSetC hshift hα hu hmin (hfderiv u)

/-! ### Part 5: Subsequential Coercivity Implies Minimum on Proper Spaces -/

/-- Compiling `[Nontrivial]` counterexample to the subsequential coercivity minimum theorem when
`A = ∅`: on `Fin 2 → ℝ`, `∅` is closed, the zero function is continuous on `∅`, and every
unbounded sequence in `∅` vacuously has a subsequence along which the function tends to `atTop`,
yet no minimum point exists in `∅`. -/
theorem not_exists_isMinOn_empty_counterexample :
    IsClosed (∅ : Set (Fin 2 → ℝ)) ∧
      ContinuousOn (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) (∅ : Set (Fin 2 → ℝ)) ∧
      (∀ u : ℕ → (Fin 2 → ℝ),
        (∀ n : ℕ, u n ∈ (∅ : Set (Fin 2 → ℝ))) →
        ¬ Bornology.IsBounded (Set.range u) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k : ℕ ↦ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) (u (φ k))) atTop atTop) ∧
      ¬ ∃ x ∈ (∅ : Set (Fin 2 → ℝ)),
          IsMinOn (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) (∅ : Set (Fin 2 → ℝ)) x :=
  ⟨isClosed_empty, continuousOn_empty _,
    fun _ hu _ ↦ (Set.notMem_empty _ (hu 0)).elim,
    fun ⟨_, hx, _⟩ ↦ Set.notMem_empty _ hx⟩

/-- Sharp repaired subsequential coercivity minimum principle on a proper pseudometric space `E`
(including `V → ℝ` for any `[Fintype V]`): if `A ⊆ E` is closed and nonempty, `f : E → ℝ` is
continuous on `A`, and every unbounded sequence in `A` admits a subsequence along which `f` tends
to `atTop`, then `f` attains its minimum on `A`. -/
theorem exists_isMinOn_of_subseq_tendsto_atTop {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {A : Set E} (hA_closed : IsClosed A) (hA_ne : A.Nonempty) {f : E → ℝ} (hf : ContinuousOn f A)
    (hcoerc : ∀ u : ℕ → E, (∀ n : ℕ, u n ∈ A) → ¬ Bornology.IsBounded (Set.range u) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k : ℕ ↦ f (u (φ k))) atTop atTop) :
    ∃ x ∈ A, IsMinOn f A x := by
  obtain ⟨x₀, hx₀⟩ := hA_ne
  have hex_R : ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ A, y ∉ Metric.closedBall x₀ R → f x₀ ≤ f y := by
    by_contra! hno
    have hn : ∀ n : ℕ, ∃ y ∈ A, y ∉ Metric.closedBall x₀ (n : ℝ) ∧ f y < f x₀ :=
      fun n ↦ hno (n : ℝ) (Nat.cast_nonneg n)
    choose u huA hu_ball hu_lt using hn
    have hunbdd : ¬ Bornology.IsBounded (Set.range u) := by
      intro hbdd
      obtain ⟨r, hr⟩ := hbdd.subset_closedBall x₀
      let n : ℕ := ⌈max r 0⌉₊
      have hmem : u n ∈ Metric.closedBall x₀ r := hr (Set.mem_range_self n)
      have hsub : Metric.closedBall x₀ r ⊆ Metric.closedBall x₀ (n : ℝ) :=
        Metric.closedBall_subset_closedBall
          ((le_max_left r 0).trans (Nat.le_ceil (max r 0)))
      exact hu_ball n (hsub hmem)
    obtain ⟨φ, -, hlim⟩ := hcoerc u huA hunbdd
    obtain ⟨k, hk⟩ := (hlim.eventually_ge_atTop (f x₀)).exists
    exact (hu_lt (φ k)).not_ge hk
  obtain ⟨R, hR₀, hR⟩ := hex_R
  let K : Set E := Metric.closedBall x₀ R ∩ A
  have hK_compact : IsCompact K := (isCompact_closedBall x₀ R).inter_right hA_closed
  have hx₀K : x₀ ∈ K := ⟨Metric.mem_closedBall_self hR₀, hx₀⟩
  obtain ⟨x, hxK, hxmin⟩ := hK_compact.exists_isMinOn ⟨x₀, hx₀K⟩ (hf.mono Set.inter_subset_right)
  refine ⟨x, hxK.2, fun y hyA ↦ ?_⟩
  by_cases hyB : y ∈ Metric.closedBall x₀ R
  · exact hxmin ⟨hyB, hyA⟩
  · exact (hxmin hx₀K).trans (hR y hyA hyB)

private def unboundedSubseq {E : Type*} [NormedAddCommGroup E] {u : ℕ → E}
    (hex : ∀ (N : ℕ) (M : ℝ), ∃ n : ℕ, N < n ∧ M ≤ ‖u n‖) : ℕ → ℕ
  | 0 => (hex 0 0).choose
  | k + 1 => (hex (unboundedSubseq hex k) (k + 1 : ℝ)).choose

/-- Non-vacuity positive witness on `[Nontrivial (Fin 2 → ℝ)]`: the quadratic functional
`x ↦ (x 0)^2 + (x 1)^2` satisfies the hypotheses of `exists_isMinOn_of_subseq_tendsto_atTop` on the
unbounded closed half-space `{x : Fin 2 → ℝ | 1 ≤ x 0 + x 1}` and therefore attains a minimum. -/
theorem exists_isMinOn_quad_halfspace_fin_two :
    let A : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | 1 ≤ x 0 + x 1}
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2
    ∃ x ∈ A, IsMinOn f A x := by
  let A : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | 1 ≤ x 0 + x 1}
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2
  have hnorm_sq : ∀ x : Fin 2 → ℝ, ‖x‖ ^ 2 ≤ f x := fun x ↦ by
    have hle : ‖x‖ ≤ max |x 0| |x 1| := by
      refine pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg (x 0))) |>.mpr fun i ↦ ?_
      fin_cases i
      · simp [Real.norm_eq_abs]
      · simp [Real.norm_eq_abs]
    have hmax_sq : (max |x 0| |x 1|) ^ 2 ≤ f x := by
      rcases max_choice |x 0| |x 1| with h | h <;> rw [h, sq_abs]
      · exact le_add_of_nonneg_right (sq_nonneg (x 1))
      · exact le_add_of_nonneg_left (sq_nonneg (x 0))
    exact (pow_le_pow_left₀ (norm_nonneg x) hle 2).trans hmax_sq
  refine exists_isMinOn_of_subseq_tendsto_atTop
    (isClosed_le continuous_const ((continuous_apply 0).add (continuous_apply 1)))
    ⟨fun _ ↦ 1, by change (1 : ℝ) ≤ 1 + 1; norm_num⟩
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).continuousOn
    fun u _ hunbdd ↦ ?_
  have hex_after : ∀ (N : ℕ) (M : ℝ), ∃ n : ℕ, N < n ∧ M ≤ ‖u n‖ := fun N M ↦ by
    by_contra! hbdd_tail
    have hfin : (u '' {n : ℕ | n ≤ N}).Finite := (Set.finite_le_nat N).image u
    have hsub : Set.range u ⊆ (u '' {n : ℕ | n ≤ N}) ∪ Metric.closedBall 0 M := by
      rintro _ ⟨n, rfl⟩
      rcases le_or_gt n N with hn | hn
      · exact Or.inl ⟨n, hn, rfl⟩
      · exact Or.inr (mem_closedBall_zero_iff.mpr (hbdd_tail n hn).le)
    exact hunbdd ((hfin.isBounded.union Metric.isBounded_closedBall).subset hsub)
  let φ : ℕ → ℕ := unboundedSubseq hex_after
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (hex_after (φ k) (k + 1 : ℝ)).choose_spec.1
  have hφ_ge : ∀ k : ℕ, (k : ℝ) ≤ ‖u (φ k)‖ := fun k ↦ by
    cases k with
    | zero =>
      change ((0 : ℕ) : ℝ) ≤ ‖u (hex_after 0 0).choose‖
      simpa only [Nat.cast_zero] using (hex_after 0 0).choose_spec.2
    | succ k =>
      change ((k + 1 : ℕ) : ℝ) ≤ ‖u (hex_after (φ k) (k + 1 : ℝ)).choose‖
      exact_mod_cast (hex_after (φ k) (k + 1 : ℝ)).choose_spec.2
  refine ⟨φ, hφ_mono, tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop⟩
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk_nat : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
    exact_mod_cast hk_nat
  exact hk_sq.trans ((pow_le_pow_left₀ (Nat.cast_nonneg k) (hφ_ge k) 2).trans (hnorm_sq (u (φ k))))

end Papers.arxiv_2110_12326

end
