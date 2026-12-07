module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhang, Victor M. Zavala,
   "Remunerating Space-Time, Load-Shifting Flexibility from Data Centers in Electricity
   Markets", arXiv:2105.11416 (v1), https://arxiv.org/abs/2105.11416. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Analysis.Convex.Hull
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Papers.arxiv_2105_11416.MarketProperties
public import TauCeti.Analysis.Convex.Differentiability
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.MaxAffineEnvelope
import Mathlib.Tactic
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Nonsmooth Subgradient Calculus and Virtual-Link Price-Difference Convergence

Nonsmooth convex subgradient analysis (Appendix A) and partial-subgradient convergence of nodal
adjusted price differences under large virtual-link capacities (Section 3.2, Theorem 3.8) from
Zhang and Zavala, *Remunerating Space-Time, Load-Shifting Flexibility from Data Centers in
Electricity Markets* (`arXiv:2105.11416v3`).

## Main declarations

- **Appendix A — Nonsmooth subdifferential review on real inner-product spaces**:
  `euclideanSubdiff`, `mem_euclideanSubdiff_iff`, `convex_euclideanSubdiff`,
  `isClosed_euclideanSubdiff`, `nonempty_and_isCompact_euclideanSubdiff`,
  `euclideanSubdiff_eq_singleton_of_hasGradientAt`, `euclideanSubdiff_eq_singleton_gradient`,
  `euclideanSubdiff_finset_sum_mul`, `euclideanSubdiff_finset_sum`, `euclideanSubdiff_finset_sup'`,
  `euclideanSubdiff_finset_sup'_of_hasGradientAt`, `isMinOn_univ_iff_zero_mem_euclideanSubdiff`,
  `isMinOn_univ_iff_grad_eq_zero`.
- **Section 3.2 — Dual partial subdifferentials and Theorem 3.8 (`thm:convergence`)**:
  `updatePrice`, `partialSubdiff`, `dualPartialSuperdiff`, `stMaxConsumerProfit`,
  `stMaxSupplierProfit`, `stMaxVirtualLinkProfit`, `neg_stDualFun_eq_sum_maxProfits`,
  `partialSubdiff_stMaxSupplierProfit`, `partialSubdiff_stMaxConsumerProfit`,
  `partialSubdiff_stMaxVirtualLinkProfit_recv`, `partialSubdiff_stMaxVirtualLinkProfit_snd`,
  `partialSubdiff_stMaxVirtualLinkProfit_selfLoop`,
  `partialSubdiff_stMaxVirtualLinkProfit_of_nonincident`,
  `exists_counterexample_swapped_piHat_subdiff`, `convexOn_stTransMaxProfit_coord`,
  `partialSubdiff_neg_stDualFun_eq`, `dualPartialSuperdiff_eq`,
  `zero_mem_dualPartialSuperdiff_of_isSTDualOptimal`, `stTransSubdiffBound`,
  `abs_le_of_mem_partialSubdiff_stTransMaxProfit`, `st_convergence_of_transSubdiff_bounded`,
  `st_convergence`, `st_convergence_zero_flow_of_lt`, `st_convergence_equilibrium_persists`.

## Source correspondence

- Appendix A: `\eqref{eq:subgrad_def}`, singleton gradient rule,
  Minkowski sum rule, pointwise-maximum convex-hull rule, and global minimizer characterization.
- Section 3.2: player optimal profits `\eqref{eq:optimal_profit_flows}`, dual partial
  subdifferential decomposition and piecewise subgradient formulas, and Theorem `thm:convergence`.

## Formalization Notes

- As noted in `Lagrangian.lean`, the closed-form dual display in Section 3.2 omits the constant
  term `-\sum_{n,t} \omega^u_{n,t} \bar{d}^{\max}_{n,t}`; since it is independent of `\pi`, its
  partial subdifferential in `\pi_{n,t}` is `{0}`, leaving `dualPartialSuperdiff_eq` unchanged.
- In Section 3.2, the case conditions of the supplier and consumer partial subdifferential displays
  transpose `\hat{\pi}_{n(i)}` and `\pi_{n(j)}` relative to `\phi^{p*}_{i,t}(\pi_{n(i),t})` and
  `\phi^{d*}_{j,t}(\hat{\pi}_{n(j),t})`; `partialSubdiff_stMaxSupplierProfit` and
  `partialSubdiff_stMaxConsumerProfit` match the exact arguments of `\phi^{p*}_{i,t}` and
  `\phi^{d*}_{j,t}`, and `exists_counterexample_swapped_piHat_subdiff` exhibits a genuine market
  where the transposed case conditions fail whenever `\omega_{n,t} \ne 0`.
-/

public section

namespace Papers.arxiv_2105_11416

open scoped Pointwise

/-! ### 1. Appendix A: Nonsmooth subdifferential calculus on real inner-product spaces -/

section AppendixNonsmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex subdifferential `\partial f(x)` of `f : E → ℝ` at `x : E` via `TauCeti.subdifferential`
paired by `innerₗ E`. -/
noncomputable def euclideanSubdiff (f : E → ℝ) (x : E) : Set E :=
  TauCeti.subdifferential (innerₗ E) (fun z => (f z : EReal)) x

/-- Unfolding identity for `euclideanSubdiff`. -/
lemma euclideanSubdiff_def (f : E → ℝ) (x : E) :
    euclideanSubdiff f x = TauCeti.subdifferential (innerₗ E) (fun z => (f z : EReal)) x := by rfl

/-- Subgradient inequality characterization: `g \in \partial f(x)` iff
`f(x) + \langle g, y - x \rangle \le f(y)` for all `y : E`. -/
theorem mem_euclideanSubdiff_iff {f : E → ℝ} {x g : E} :
    g ∈ euclideanSubdiff f x ↔ ∀ y : E, f x + inner ℝ g (y - x) ≤ f y := by
  rw [euclideanSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  exact forall_congr' fun y => by rw [innerₗ_apply_apply, real_inner_comm]

/-- The subdifferential `\partial f(x)` is convex for every `f : E → ℝ` and `x : E`. -/
theorem convex_euclideanSubdiff (f : E → ℝ) (x : E) : Convex ℝ (euclideanSubdiff f x) :=
  TauCeti.convex_subdifferential (innerₗ E) (fun z => (f z : EReal)) x

/-- The subdifferential `\partial f(x)` is closed for every `f : E → ℝ` and `x : E`. -/
theorem isClosed_euclideanSubdiff (f : E → ℝ) (x : E) : IsClosed (euclideanSubdiff f x) :=
  TauCeti.isClosed_subdifferential (innerₗ E)
    (fun z => by
      have hfn : (⇑((innerₗ E) z) : E → ℝ) = fun y : E => inner ℝ z y :=
        funext fun y => innerₗ_apply_apply z y
      rw [hfn]
      exact continuous_const.inner continuous_id)
    (fun z => (f z : EReal)) x

private lemma convex_epigraph_coe_univ {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | ((f p.1 : EReal) ≤ (p.2 : EReal))} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  have hconv := hf.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  change f (a • p.1 + b • q.1) ≤ a * p.2 + b * q.2
  simp only [smul_eq_mul] at hconv
  nlinarith

/-- On a finite-dimensional real inner-product space, `\partial f(x)` is nonempty and compact for
every globally convex `f : E → ℝ` and `x : E`. -/
theorem nonempty_and_isCompact_euclideanSubdiff [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (euclideanSubdiff f x).Nonempty ∧ IsCompact (euclideanSubdiff f x) := by
  have hepi := convex_epigraph_coe_univ hf
  have hbot : ∀ z : E, ((f z : EReal)) ≠ ⊥ := fun z => EReal.coe_ne_bot (f z)
  refine ⟨TauCeti.nonempty_subdifferential_of_mem_interior hepi hbot (by simp), ?_⟩
  rw [euclideanSubdiff_def, ← TauCeti.subgradientImage_singleton]
  exact TauCeti.isCompact_subgradientImage hepi hbot isCompact_singleton (by simp)

/-- Differentiable singleton rule: if `f : E → ℝ` is convex on `Set.univ` and has gradient `grad`
at `x`, then `\partial f(x) = \{grad\}`. -/
theorem euclideanSubdiff_eq_singleton_of_hasGradientAt [CompleteSpace E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x grad : E} (hg : HasGradientAt f grad x) :
    euclideanSubdiff f x = {grad} := by
  ext y; rw [Set.mem_singleton_iff]
  refine ⟨fun hy => ?_, ?_⟩
  · have hgrad : HasGradientAt f y x := by
      simpa only [EReal.toReal_coe] using
        TauCeti.hasGradientAt_toReal_of_mem_subdifferential hy
          (Filter.Eventually.of_forall fun z => EReal.coe_ne_top (f z)) hg.differentiableAt
    exact (InnerProductSpace.toDual ℝ E).injective (hgrad.hasFDerivAt.unique hg.hasFDerivAt)
  · rintro rfl
    have hd : HasFDerivAt (fun z : E => ((f z : EReal)).toReal)
        (InnerProductSpace.toDual ℝ E y) x := by
      simpa only [EReal.toReal_coe] using hg.hasFDerivAt
    exact TauCeti.mem_subdifferential_of_hasFDerivAt (innerₗ E) (convex_epigraph_coe_univ hf)
      (fun z => EReal.coe_ne_bot (f z)) (EReal.coe_ne_top (f x)) hd
      (fun v => by simp [innerₗ_apply_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm])

/-- Differentiable singleton rule in terms of `gradient f x` on a complete inner-product space. -/
theorem euclideanSubdiff_eq_singleton_gradient [CompleteSpace E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E} (hd : DifferentiableAt ℝ f x) :
    euclideanSubdiff f x = {gradient f x} :=
  euclideanSubdiff_eq_singleton_of_hasGradientAt hf hd.hasGradientAt

private lemma setOf_exists_sum_smul_eq_finset_sum {ι : Type*} (s : Finset ι)
    (α : ι → ℝ) (S : ι → Set E) :
    {u : E | ∃ ξ : ι → E, (∀ i ∈ s, ξ i ∈ S i) ∧ u = ∑ i ∈ s, α i • ξ i} =
      ∑ i ∈ s, α i • S i := by
  ext u; rw [Set.mem_ofPred_eq, Set.mem_finsetSum]
  refine ⟨fun ⟨ξ, hξ, hu⟩ => ⟨fun i => α i • ξ i, fun {i} hi => Set.smul_mem_smul_set (hξ i hi),
    hu.symm⟩, fun ⟨g, hg, hu⟩ => ?_⟩
  classical
  have hex : ∀ i : ι, ∃ z : E, i ∈ s → z ∈ S i ∧ α i • z = g i := fun i =>
    if hi : i ∈ s then let ⟨z, hz, hzg⟩ := Set.mem_smul_set.mp (hg hi); ⟨z, fun _ => ⟨hz, hzg⟩⟩
    else ⟨0, fun h => False.elim (hi h)⟩
  choose ξ hξ using hex
  exact ⟨ξ, fun i hi => (hξ i hi).1, hu ▸ (Finset.sum_congr rfl fun i hi => (hξ i hi).2).symm⟩

/-- Nonnegative weighted Minkowski sum rule `\partial(\sum_i \alpha_i f_i)(x) =
\sum_i \alpha_i \partial f_i(x)` on a finite-dimensional real inner-product space. -/
theorem euclideanSubdiff_finset_sum_mul {ι : Type*} [FiniteDimensional ℝ E]
    (s : Finset ι) {α : ι → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) (x : E) :
    euclideanSubdiff (fun z => ∑ i ∈ s, α i * f i z) x =
      ∑ i ∈ s, α i • euclideanSubdiff (f i) x := by
  have hcont : ∀ i ∈ s, ContinuousAt (f i) x :=
    fun i hi => (hf i hi).locallyLipschitz.continuous.continuousAt
  rw [euclideanSubdiff_def, Optimization.subdifferential_innerₗ_finset_sum_mul s hα hf hcont]
  exact setOf_exists_sum_smul_eq_finset_sum s α (fun i => euclideanSubdiff (f i) x)

/-- Unweighted finite Minkowski sum rule `\partial(\sum_{i \in s} f_i)(x) =
\sum_{i \in s} \partial f_i(x)` on a finite-dimensional real inner-product space. -/
theorem euclideanSubdiff_finset_sum {ι : Type*} [FiniteDimensional ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) (x : E) :
    euclideanSubdiff (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, euclideanSubdiff (f i) x := by
  simpa only [one_mul, one_smul] using
    euclideanSubdiff_finset_sum_mul s (α := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hf x

/-- Pointwise finite-maximum active-set convex-hull rule: `\partial(\max_{i \in s} f_i)(x) =
\mathrm{conv}(\bigcup_{i \in I(x)} \partial f_i(x))` on a finite-dimensional inner-product space. -/
theorem euclideanSubdiff_finset_sup' {ι : Type*} [FiniteDimensional ℝ E]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) (x : E) :
    euclideanSubdiff (fun z => s.sup' hs (fun i => f i z)) x =
      convexHull ℝ (⋃ i ∈ {i ∈ (s : Set ι) | f i x = s.sup' hs (fun j => f j x)},
        euclideanSubdiff (f i) x) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hP_ne : (s : Set ι).Nonempty := Finset.coe_nonempty.mpr hs
  have hP_comp : IsCompact (s : Set ι) := s.finite_toSet.isCompact
  have hcont : ∀ z : E, ContinuousOn (fun i => f i z) (s : Set ι) :=
    fun _ => continuous_of_discreteTopology.continuousOn
  have henv : ∀ z : E, Optimization.supEnvelope (s : Set ι) f z = s.sup' hs (fun i => f i z) := by
    intro z; rw [Optimization.supEnvelope_def]; apply le_antisymm
    · refine csSup_le (hP_ne.image _) ?_; rintro _ ⟨i, hi, rfl⟩
      exact Finset.le_sup' (fun j => f j z) hi
    · exact Finset.sup'_le hs _ fun i hi =>
        le_csSup (s.finite_toSet.image (fun j => f j z)).bddAbove ⟨i, hi, rfl⟩
  have hfun : (fun z : E => ((s.sup' hs fun i => f i z : ℝ) : EReal)) =
      fun z : E => (Optimization.supEnvelope (s : Set ι) f z : EReal) :=
    funext fun z => congrArg (fun r : ℝ => (r : EReal)) (henv z).symm
  rw [euclideanSubdiff_def, hfun,
    Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull hP_ne hP_comp
      (fun i hi => hf i hi) hcont x]
  simp only [Optimization.activeSupSet_def, henv x, euclideanSubdiff_def]

/-- Differentiable specialization of the pointwise finite-maximum subdifferential rule:
`\partial(\max_{i \in s} f_i)(x) = \mathrm{conv}\{grad_i \mid i \in I(x)\}`. -/
theorem euclideanSubdiff_finset_sup'_of_hasGradientAt {ι : Type*} [FiniteDimensional ℝ E]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → E → ℝ} {grad : ι → E} {x : E}
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i ∈ s, HasGradientAt (f i) (grad i) x) :
    euclideanSubdiff (fun z => s.sup' hs (fun i => f i z)) x =
      convexHull ℝ (grad '' {i ∈ (s : Set ι) | f i x = s.sup' hs (fun j => f j x)}) := by
  rw [euclideanSubdiff_finset_sup' hs hf x]; congr 1; ext y
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_image]
  refine ⟨fun ⟨i, ⟨his, hact⟩, hy⟩ => ?_, fun ⟨i, ⟨his, hact⟩, hy⟩ => ?_⟩
  · rw [euclideanSubdiff_eq_singleton_of_hasGradientAt (hf i his) (hg i his),
      Set.mem_singleton_iff] at hy
    exact ⟨i, ⟨his, hact⟩, hy.symm⟩
  · refine ⟨i, ⟨his, hact⟩, ?_⟩
    rw [euclideanSubdiff_eq_singleton_of_hasGradientAt (hf i his) (hg i his), ← hy]
    exact Set.mem_singleton _

/-- Global Fermat optimality characterization: `xStar` globally minimizes `f : E → ℝ` iff
`0 \in \partial f(xStar)`. -/
theorem isMinOn_univ_iff_zero_mem_euclideanSubdiff {f : E → ℝ} {xStar : E} :
    (∀ y : E, f xStar ≤ f y) ↔ (0 : E) ∈ euclideanSubdiff f xStar := by
  rw [mem_euclideanSubdiff_iff]; simp

/-- Smooth convex global optimality condition: if `f : E → ℝ` is convex on `Set.univ` and has
gradient `grad` at `xStar`, then `xStar` globally minimizes `f` iff `grad = 0`. -/
theorem isMinOn_univ_iff_grad_eq_zero [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {xStar grad : E} (hg : HasGradientAt f grad xStar) :
    (∀ y : E, f xStar ≤ f y) ↔ grad = 0 := by
  rw [isMinOn_univ_iff_zero_mem_euclideanSubdiff,
    euclideanSubdiff_eq_singleton_of_hasGradientAt hf hg, Set.mem_singleton_iff, eq_comm]

end AppendixNonsmooth

/-! ### 2. Partial subdifferentials and piecewise player-profit formulas (Section 3.2) -/

/-- Single-coordinate nodal price perturbation replacing `\pi_{n,t}` by `\xi`. -/
def updatePrice {N T : Type*} [DecidableEq N] [DecidableEq T]
    (π : N → T → ℝ) (n : N) (t : T) (ξ : ℝ) (n' : N) (t' : T) : ℝ :=
  if n' = n ∧ t' = t then ξ else π n' t'

/-- Unfolding identity for `updatePrice`. -/
lemma updatePrice_def {N T : Type*} [DecidableEq N] [DecidableEq T]
    (π : N → T → ℝ) (n : N) (t : T) (ξ : ℝ) (n' : N) (t' : T) :
    updatePrice π n t ξ n' t' = if n' = n ∧ t' = t then ξ else π n' t' := by rfl

/-- Evaluating `updatePrice` at `(n, t)` returns `ξ`. -/
@[simp, grind =]
lemma updatePrice_self {N T : Type*} [DecidableEq N] [DecidableEq T]
    (π : N → T → ℝ) (n : N) (t : T) (ξ : ℝ) :
    updatePrice π n t ξ n t = ξ := by simp [updatePrice_def]

/-- Evaluating `updatePrice` at `(n', t') ≠ (n, t)` returns `π n' t'`. -/
@[simp, grind =]
lemma updatePrice_of_ne {N T : Type*} [DecidableEq N] [DecidableEq T]
    (π : N → T → ℝ) {n n' : N} {t t' : T} (ξ : ℝ) (h : (n', t') ≠ (n, t)) :
    updatePrice π n t ξ n' t' = π n' t' := by
  rw [updatePrice_def]; split_ifs with heq
  · exact False.elim (h (Prod.ext heq.1 heq.2))
  · rfl

/-- Updating `(n, t)` with its original value `π n t` leaves `π` unchanged. -/
@[simp, grind =]
lemma updatePrice_eq_self {N T : Type*} [DecidableEq N] [DecidableEq T]
    (π : N → T → ℝ) (n : N) (t : T) :
    updatePrice π n t (π n t) = π := by
  ext n' t'; rw [updatePrice_def]; split_ifs with h
  · rw [h.1, h.2]
  · rfl

private lemma updatePrice_affine_eq {N T : Type*} [DecidableEq N] [DecidableEq T]
    (π : N → T → ℝ) (n n' : N) (t t' : T) (ξ : ℝ) :
    updatePrice π n t ξ n' t' =
      (if n' = n ∧ t' = t then (1 : ℝ) else 0) * ξ +
      (if n' = n ∧ t' = t then (0 : ℝ) else π n' t') := by
  rw [updatePrice_def]; split_ifs <;> ring

/-- Partial convex subdifferential `\partial_{\pi_{n,t}} h(\pi)` with respect to `\pi_{n,t}`. -/
noncomputable def partialSubdiff {N T : Type*} [DecidableEq N] [DecidableEq T]
    (h : (N → T → ℝ) → ℝ) (π : N → T → ℝ) (n : N) (t : T) : Set ℝ :=
  euclideanSubdiff (fun ξ : ℝ => h (updatePrice π n t ξ)) (π n t)

/-- Unfolding identity for `partialSubdiff`. -/
lemma partialSubdiff_def {N T : Type*} [DecidableEq N] [DecidableEq T]
    (h : (N → T → ℝ) → ℝ) (π : N → T → ℝ) (n : N) (t : T) :
    partialSubdiff h π n t = euclideanSubdiff (fun ξ : ℝ => h (updatePrice π n t ξ)) (π n t) := by
  rfl

/-- Coordinate subgradient inequality for `partialSubdiff`. -/
theorem mem_partialSubdiff_iff {N T : Type*} [DecidableEq N] [DecidableEq T]
    {h : (N → T → ℝ) → ℝ} {π : N → T → ℝ} {n : N} {t : T} {g : ℝ} :
    g ∈ partialSubdiff h π n t ↔ ∀ ξ : ℝ, h π + g * (ξ - π n t) ≤ h (updatePrice π n t ξ) := by
  rw [partialSubdiff_def, mem_euclideanSubdiff_iff, updatePrice_eq_self]
  exact forall_congr' fun _ => by simp [mul_comm]

/-- Concave partial superdifferential `\partial_{\pi_{n,t}} \mathcal{D}(\pi, \omega) :=
-\partial_{\pi_{n,t}}(-\mathcal{D})(\pi, \omega)` of `stDualFun`. -/
noncomputable def dualPartialSuperdiff {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (y : STDualSol N T) (n : N) (t : T) : Set ℝ :=
  -(partialSubdiff (fun π' => -stDualFun M links δbar { y with π := π' }) y.π n t)

/-- Unfolding identity for `dualPartialSuperdiff`. -/
lemma dualPartialSuperdiff_def {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (y : STDualSol N T) (n : N) (t : T) :
    dualPartialSuperdiff M links δbar y n t =
      -(partialSubdiff (fun π' => -stDualFun M links δbar { y with π := π' }) y.π n t) := by rfl

/-- Concave supergradient inequality characterization of `dualPartialSuperdiff`. -/
theorem mem_dualPartialSuperdiff_iff {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    {M : SpaceTimeMarket N T S D L} {links : V → VirtualLink N T}
    {δbar : V → ℝ} {y : STDualSol N T} {n : N} {t : T} {g : ℝ} :
    g ∈ dualPartialSuperdiff M links δbar y n t ↔
      ∀ ξ : ℝ, stDualFun M links δbar { y with π := updatePrice y.π n t ξ } ≤
        stDualFun M links δbar y + g * (ξ - y.π n t) := by
  rw [dualPartialSuperdiff_def, Set.mem_neg, mem_partialSubdiff_iff]
  exact forall_congr' fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- Optimal period-`t` profit `\phi^{d*}_{j,t}` of consumer `j`. -/
def stMaxConsumerProfit {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (y : STDualSol N T) (j : D) (t : T) : ℝ :=
  max (M.bidPriceD j t - y.piHat (M.consumerNode j) t) 0 * M.capD j t

/-- Unfolding identity for `stMaxConsumerProfit`. -/
lemma stMaxConsumerProfit_def {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (y : STDualSol N T) (j : D) (t : T) :
    stMaxConsumerProfit M y j t =
      max (M.bidPriceD j t - y.piHat (M.consumerNode j) t) 0 * M.capD j t := by rfl

/-- Optimal period-`t` profit `\phi^{p*}_{i,t}` of supplier `i`. -/
def stMaxSupplierProfit {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (y : STDualSol N T) (i : S) (t : T) : ℝ :=
  max (y.π (M.supplierNode i) t - M.bidPriceP i t) 0 * M.capP i t

/-- Unfolding identity for `stMaxSupplierProfit`. -/
lemma stMaxSupplierProfit_def {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (y : STDualSol N T) (i : S) (t : T) :
    stMaxSupplierProfit M y i t =
      max (y.π (M.supplierNode i) t - M.bidPriceP i t) 0 * M.capP i t := by rfl

/-- Optimal profit `\phi^{\delta*}_v` of virtual link `v`. -/
def stMaxVirtualLinkProfit {N T V : Type*}
    (links : V → VirtualLink N T) (δbar : V → ℝ) (y : STDualSol N T) (v : V) : ℝ :=
  max (virtualLinkUnitProfit (links v) y.piHat) 0 * δbar v

/-- Unfolding identity for `stMaxVirtualLinkProfit`. -/
lemma stMaxVirtualLinkProfit_def {N T V : Type*}
    (links : V → VirtualLink N T) (δbar : V → ℝ) (y : STDualSol N T) (v : V) :
    stMaxVirtualLinkProfit links δbar y v =
      max (virtualLinkUnitProfit (links v) y.piHat) 0 * δbar v := by rfl

/-- Exact decomposition of `-stDualFun` into optimal player profits plus the computing-capacity
upper-bound term. -/
theorem neg_stDualFun_eq_sum_maxProfits {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (y : STDualSol N T) :
    -stDualFun M links δbar y =
      (∑ t, ((∑ j, stMaxConsumerProfit M y j t) + (∑ i, stMaxSupplierProfit M y i t) +
        stTransMaxProfit M (fun n => y.π n t) t)) +
      (∑ v, stMaxVirtualLinkProfit links δbar y v) +
      (∑ n, ∑ t, y.ωu n t * M.compCap n t) := by
  rw [stDualFun_def]
  simp only [stMaxConsumerProfit_def, stMaxSupplierProfit_def, stMaxVirtualLinkProfit_def,
    virtualLinkUnitProfit_def]
  ring

private lemma euclideanSubdiff_const_real (γ ξ₀ : ℝ) :
    euclideanSubdiff (fun _ : ℝ => γ) ξ₀ = {0} := by
  ext g; rw [mem_euclideanSubdiff_iff, Set.mem_singleton_iff]
  refine ⟨fun hg => ?_, fun hg _ => by simp [hg]⟩
  have h1 := hg (ξ₀ + 1); have h2 := hg (ξ₀ - 1); simp at h1 h2; linarith

private lemma convexOn_max_affine_real (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun ξ : ℝ => max (a * ξ + b) 0 * c) := by
  refine ⟨convex_univ, fun x _ z _ u v hu hv huv => ?_⟩
  simp only [smul_eq_mul]
  have hlin : a * (u * x + v * z) + b = u * (a * x + b) + v * (a * z + b) := by
    rw [show v = 1 - u by linarith]; ring
  rw [hlin]
  have hmax : max (u * (a * x + b) + v * (a * z + b)) 0 ≤
      u * max (a * x + b) 0 + v * max (a * z + b) 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hv))
      (add_nonneg (mul_nonneg hu (le_max_right _ _)) (mul_nonneg hv (le_max_right _ _)))
  linarith [mul_le_mul_of_nonneg_right hmax hc]

private lemma euclideanSubdiff_max_affine_real (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) (ξ₀ : ℝ) :
    euclideanSubdiff (fun ξ : ℝ => max (a * ξ + b) 0 * c) ξ₀ =
      if a * ξ₀ + b < 0 then {0}
      else if 0 < a * ξ₀ + b then {a * c}
      else Set.Icc (min 0 (a * c)) (max 0 (a * c)) := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_mul, zero_add, min_self, max_self, Set.Icc_self]
    rw [euclideanSubdiff_const_real]; split_ifs <;> rfl
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    ext g; rw [mem_euclideanSubdiff_iff]; simp only [RCLike.inner_apply, conj_trivial]
    split_ifs with hneg hpos
    · simp only [Set.mem_singleton_iff, max_eq_right hneg.le, zero_mul, zero_add]
      refine ⟨fun hg => ?_,
        fun hg y => by rw [hg, mul_zero]; exact mul_nonneg (le_max_right _ _) hc⟩
      let δ := -(a * ξ₀ + b) / (2 * |a|)
      have hδ : 0 < δ := div_pos (by linarith) (by positivity)
      have hbnd : ∀ s : ℝ, |s| ≤ 1 → a * (ξ₀ + s * δ) + b ≤ 0 := fun s hs => by
        have hmul : a * (s * δ) ≤ |a| * δ := by
          calc a * (s * δ) ≤ |a * (s * δ)| := le_abs_self _
            _ = |a| * |s| * δ := by rw [abs_mul, abs_mul, abs_of_pos hδ]; ring
            _ ≤ |a| * 1 * δ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hs (abs_nonneg a)) hδ.le
            _ = |a| * δ := by ring
        have hδ_eq : |a| * δ = -(a * ξ₀ + b) / 2 := by
          dsimp only [δ]; field_simp [ha_pos.ne']
        linarith
      have h1 := hg (ξ₀ + 1 * δ); have h2 := hg (ξ₀ + (-1) * δ)
      rw [max_eq_right (hbnd 1 (by norm_num)), zero_mul] at h1
      rw [max_eq_right (hbnd (-1) (by norm_num)), zero_mul] at h2
      nlinarith
    · simp only [Set.mem_singleton_iff, max_eq_left hpos.le]
      refine ⟨fun hg => ?_, fun hg y => ?_⟩
      · let δ := (a * ξ₀ + b) / (2 * |a|)
        have hδ : 0 < δ := div_pos hpos (by positivity)
        have hbnd : ∀ s : ℝ, |s| ≤ 1 → 0 ≤ a * (ξ₀ + s * δ) + b := fun s hs => by
          have hmul : -(|a| * δ) ≤ a * (s * δ) := by
            have hle : |a * (s * δ)| ≤ |a| * δ := by
              rw [abs_mul, abs_mul, abs_of_pos hδ]
              nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg a)]
            linarith [neg_abs_le (a * (s * δ))]
          have hδ_eq : |a| * δ = (a * ξ₀ + b) / 2 := by
            dsimp only [δ]; field_simp [ha_pos.ne']
          linarith
        have h1 := hg (ξ₀ + 1 * δ); have h2 := hg (ξ₀ + (-1) * δ)
        rw [max_eq_left (hbnd 1 (by norm_num))] at h1
        rw [max_eq_left (hbnd (-1) (by norm_num))] at h2
        nlinarith
      · rw [hg]; linarith [mul_le_mul_of_nonneg_right (le_max_left (a * y + b) 0) hc]
    · have hz : a * ξ₀ + b = 0 := by linarith
      have hlin : ∀ y : ℝ, a * y + b = a * (y - ξ₀) := fun y => by linarith
      simp only [hz, max_self, zero_mul, zero_add, hlin, Set.mem_Icc]
      refine ⟨fun hg => ?_, fun ⟨hlo, hhi⟩ y => ?_⟩
      · have h1 := hg (ξ₀ + 1); have h2 := hg (ξ₀ - 1)
        simp only [add_sub_cancel_left, mul_one, one_mul, sub_sub_cancel_left] at h1 h2
        rcases le_total 0 a with ha0 | ha0
        · rw [min_eq_left (mul_nonneg ha0 hc), max_eq_right (mul_nonneg ha0 hc)]
          rw [max_eq_left ha0] at h1; rw [max_eq_right (by linarith), zero_mul] at h2
          exact ⟨by linarith, by linarith⟩
        · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg ha0 hc),
            max_eq_left (mul_nonpos_of_nonpos_of_nonneg ha0 hc)]
          rw [max_eq_right ha0, zero_mul] at h1; rw [max_eq_left (by linarith)] at h2
          exact ⟨by linarith, by linarith⟩
      · rcases le_total 0 (y - ξ₀) with hd | hd
        · have h1 : (y - ξ₀) * g ≤ (y - ξ₀) * max 0 (a * c) := mul_le_mul_of_nonneg_left hhi hd
          rcases le_total 0 a with ha0 | ha0
          · rw [max_eq_right (mul_nonneg ha0 hc)] at h1
            rw [max_eq_left (mul_nonneg ha0 hd)]; linarith
          · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg ha0 hc)] at h1
            rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg ha0 hd)]; linarith
        · have h1 : (ξ₀ - y) * (-g) ≤ (ξ₀ - y) * (-min 0 (a * c)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          rcases le_total 0 a with ha0 | ha0
          · rw [min_eq_left (mul_nonneg ha0 hc)] at h1
            rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha0 hd)]; linarith
          · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg ha0 hc)] at h1
            rw [max_eq_left (mul_nonneg_of_nonpos_of_nonpos ha0 hd)]; linarith

private lemma euclideanSubdiff_max_affine_subset_Icc (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) (ξ₀ : ℝ) :
    euclideanSubdiff (fun ξ : ℝ => max (a * ξ + b) 0 * c) ξ₀ ⊆
      Set.Icc (min 0 (a * c)) (max 0 (a * c)) := by
  rw [euclideanSubdiff_max_affine_real a b hc ξ₀]
  split_ifs <;> intro g hg <;> simp only [Set.mem_singleton_iff, Set.mem_Icc] at hg ⊢
  · subst hg; exact ⟨min_le_left _ _, le_max_left _ _⟩
  · subst hg; exact ⟨min_le_right _ _, le_max_right _ _⟩
  · exact hg

/-- Partial subdifferential of supplier `i`'s optimal profit `\phi^{p*}_{i,t}` at `(n, t)`. -/
theorem partialSubdiff_stMaxSupplierProfit {N T S D L : Type*} [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (y : STDualSol N T) (i : S) (n : N) (t : T)
    (hcap : 0 ≤ M.capP i t) :
    partialSubdiff (fun π' => stMaxSupplierProfit M { y with π := π' } i t) y.π n t =
      if M.supplierNode i = n then
        if y.π (M.supplierNode i) t < M.bidPriceP i t then {0}
        else if M.bidPriceP i t < y.π (M.supplierNode i) t then {M.capP i t}
        else Set.Icc 0 (M.capP i t)
      else {0} := by
  rw [partialSubdiff_def]; by_cases hn : M.supplierNode i = n
  · simp only [hn, ↓reduceIte]
    have hfun : (fun ξ : ℝ => stMaxSupplierProfit M { y with π := updatePrice y.π n t ξ } i t) =
        fun ξ : ℝ => max (1 * ξ + (-M.bidPriceP i t)) 0 * M.capP i t := by
      ext ξ; simp [stMaxSupplierProfit_def, hn, sub_eq_add_neg]
    rw [hfun, euclideanSubdiff_max_affine_real 1 (-M.bidPriceP i t) hcap (y.π n t)]
    simp only [one_mul, min_eq_left hcap, max_eq_right hcap]
    split_ifs <;> first | rfl | (exfalso; linarith)
  · simp only [hn, ↓reduceIte]
    have hne : (M.supplierNode i, t) ≠ (n, t) := fun h => hn (Prod.mk.inj h).1
    have hfun : (fun ξ : ℝ => stMaxSupplierProfit M { y with π := updatePrice y.π n t ξ } i t) =
        fun _ : ℝ => stMaxSupplierProfit M y i t := by
      ext ξ; simp [stMaxSupplierProfit_def, updatePrice_of_ne y.π ξ hne]
    rw [hfun, euclideanSubdiff_const_real]

/-- Partial subdifferential of consumer `j`'s optimal profit `\phi^{d*}_{j,t}` at `(n, t)`. -/
theorem partialSubdiff_stMaxConsumerProfit {N T S D L : Type*} [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (y : STDualSol N T) (j : D) (n : N) (t : T)
    (hcap : 0 ≤ M.capD j t) :
    partialSubdiff (fun π' => stMaxConsumerProfit M { y with π := π' } j t) y.π n t =
      if M.consumerNode j = n then
        if y.piHat (M.consumerNode j) t < M.bidPriceD j t then {-M.capD j t}
        else if M.bidPriceD j t < y.piHat (M.consumerNode j) t then {0}
        else Set.Icc (-M.capD j t) 0
      else {0} := by
  rw [partialSubdiff_def]; by_cases hn : M.consumerNode j = n
  · simp only [hn, ↓reduceIte]
    have hfun : (fun ξ : ℝ => stMaxConsumerProfit M { y with π := updatePrice y.π n t ξ } j t) =
        fun ξ : ℝ => max ((-1) * ξ + (M.bidPriceD j t - y.omega n t)) 0 * M.capD j t := by
      ext ξ; simp only [stMaxConsumerProfit_def, STDualSol.piHat_def, STDualSol.omega_def, hn,
        updatePrice_self]; ring_nf
    have hpi : y.piHat n t = y.π n t + y.omega n t := STDualSol.piHat_def y n t
    rw [hfun, euclideanSubdiff_max_affine_real (-1) (M.bidPriceD j t - y.omega n t) hcap (y.π n t)]
    simp only [neg_one_mul, min_eq_right (neg_nonpos.mpr hcap), max_eq_left (neg_nonpos.mpr hcap)]
    split_ifs <;> first | rfl | (exfalso; linarith)
  · simp only [hn, ↓reduceIte]
    have hne : (M.consumerNode j, t) ≠ (n, t) := fun h => hn (Prod.mk.inj h).1
    have hfun : (fun ξ : ℝ => stMaxConsumerProfit M { y with π := updatePrice y.π n t ξ } j t) =
        fun _ : ℝ => stMaxConsumerProfit M y j t := by
      ext ξ; simp [stMaxConsumerProfit_def, updatePrice_of_ne y.π ξ hne]
    rw [hfun, euclideanSubdiff_const_real]

/-- Partial subdifferential of virtual link `v`'s optimal profit `\phi^{\delta*}_v` at its
receiving space-time node `(n, t) = (links v).recv` when `(links v).snd ≠ (n, t)`. -/
theorem partialSubdiff_stMaxVirtualLinkProfit_recv {N T V : Type*} [DecidableEq N] [DecidableEq T]
    (links : V → VirtualLink N T) (δbar : V → ℝ) (y : STDualSol N T) (v : V) (n : N) (t : T)
    (hrec : (links v).recv = (n, t)) (hsnd : (links v).snd ≠ (n, t)) (hδ : 0 ≤ δbar v) :
    partialSubdiff (fun π' => stMaxVirtualLinkProfit links δbar { y with π := π' } v) y.π n t =
      if virtualLinkUnitProfit (links v) y.piHat < 0 then {0}
      else if 0 < virtualLinkUnitProfit (links v) y.piHat then {-δbar v}
      else Set.Icc (-δbar v) 0 := by
  rw [partialSubdiff_def]
  have hsnd' : ((links v).snd.1, (links v).snd.2) ≠ (n, t) := by simpa using hsnd
  have hrec1 : (links v).recv.1 = n := congrArg Prod.fst hrec
  have hrec2 : (links v).recv.2 = t := congrArg Prod.snd hrec
  let b₀ := y.piHat (links v).snd.1 (links v).snd.2 - y.omega n t - (links v).bidPrice
  have hfun : (fun ξ : ℝ => stMaxVirtualLinkProfit links δbar
      { y with π := updatePrice y.π n t ξ } v) = fun ξ : ℝ => max ((-1) * ξ + b₀) 0 * δbar v := by
    ext ξ; simp only [stMaxVirtualLinkProfit_def, virtualLinkUnitProfit_def, STDualSol.piHat_def,
      STDualSol.omega_def, hrec1, hrec2, updatePrice_self, updatePrice_of_ne y.π ξ hsnd', b₀]
    ring_nf
  have hunit : virtualLinkUnitProfit (links v) y.piHat = (-1) * y.π n t + b₀ := by
    simp only [virtualLinkUnitProfit_def, STDualSol.piHat_def, hrec1, hrec2, b₀]; ring
  rw [hfun, euclideanSubdiff_max_affine_real (-1) b₀ hδ (y.π n t), ← hunit]
  simp only [neg_one_mul, min_eq_right (neg_nonpos.mpr hδ), max_eq_left (neg_nonpos.mpr hδ)]

/-- Partial subdifferential of virtual link `v`'s optimal profit `\phi^{\delta*}_v` at its
sending space-time node `(n, t) = (links v).snd` when `(links v).recv ≠ (n, t)`. -/
theorem partialSubdiff_stMaxVirtualLinkProfit_snd {N T V : Type*} [DecidableEq N] [DecidableEq T]
    (links : V → VirtualLink N T) (δbar : V → ℝ) (y : STDualSol N T) (v : V) (n : N) (t : T)
    (hsnd : (links v).snd = (n, t)) (hrec : (links v).recv ≠ (n, t)) (hδ : 0 ≤ δbar v) :
    partialSubdiff (fun π' => stMaxVirtualLinkProfit links δbar { y with π := π' } v) y.π n t =
      if virtualLinkUnitProfit (links v) y.piHat < 0 then {0}
      else if 0 < virtualLinkUnitProfit (links v) y.piHat then {δbar v}
      else Set.Icc 0 (δbar v) := by
  rw [partialSubdiff_def]
  have hrec' : ((links v).recv.1, (links v).recv.2) ≠ (n, t) := by simpa using hrec
  have hsnd1 : (links v).snd.1 = n := congrArg Prod.fst hsnd
  have hsnd2 : (links v).snd.2 = t := congrArg Prod.snd hsnd
  let b₀ := y.omega n t - y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice
  have hfun : (fun ξ : ℝ => stMaxVirtualLinkProfit links δbar
      { y with π := updatePrice y.π n t ξ } v) = fun ξ : ℝ => max (1 * ξ + b₀) 0 * δbar v := by
    ext ξ; simp only [stMaxVirtualLinkProfit_def, virtualLinkUnitProfit_def, STDualSol.piHat_def,
      STDualSol.omega_def, hsnd1, hsnd2, updatePrice_self, updatePrice_of_ne y.π ξ hrec', b₀]
    ring_nf
  have hunit : virtualLinkUnitProfit (links v) y.piHat = 1 * y.π n t + b₀ := by
    simp only [virtualLinkUnitProfit_def, STDualSol.piHat_def, hsnd1, hsnd2, b₀]; ring
  rw [hfun, euclideanSubdiff_max_affine_real 1 b₀ hδ (y.π n t), ← hunit]
  simp only [one_mul, min_eq_left hδ, max_eq_right hδ]

/-- Partial subdifferential of a self-loop virtual link (`(links v).snd = (links v).recv`) is `{0}`
at every space-time node `(n, t)`. -/
theorem partialSubdiff_stMaxVirtualLinkProfit_selfLoop {N T V : Type*}
    [DecidableEq N] [DecidableEq T]
    (links : V → VirtualLink N T) (δbar : V → ℝ) (y : STDualSol N T)
    (v : V) (n : N) (t : T) (hloop : (links v).snd = (links v).recv) :
    partialSubdiff (fun π' => stMaxVirtualLinkProfit links δbar { y with π := π' } v) y.π n t =
      {0} := by
  rw [partialSubdiff_def]
  have hfun : (fun ξ : ℝ => stMaxVirtualLinkProfit links δbar
      { y with π := updatePrice y.π n t ξ } v) =
      fun _ : ℝ => max (-(links v).bidPrice) 0 * δbar v := by
    ext ξ; simp [stMaxVirtualLinkProfit_def, virtualLinkUnitProfit_def,
      congrArg Prod.fst hloop, congrArg Prod.snd hloop]
  rw [hfun, euclideanSubdiff_const_real]

/-- Partial subdifferential of a virtual link at any non-incident node `(n, t)` is `{0}`. -/
theorem partialSubdiff_stMaxVirtualLinkProfit_of_nonincident {N T V : Type*}
    [DecidableEq N] [DecidableEq T]
    (links : V → VirtualLink N T) (δbar : V → ℝ) (y : STDualSol N T)
    (v : V) (n : N) (t : T) (hsnd : (links v).snd ≠ (n, t)) (hrec : (links v).recv ≠ (n, t)) :
    partialSubdiff (fun π' => stMaxVirtualLinkProfit links δbar { y with π := π' } v) y.π n t =
      {0} := by
  rw [partialSubdiff_def]
  have hsnd' : ((links v).snd.1, (links v).snd.2) ≠ (n, t) := by simpa using hsnd
  have hrec' : ((links v).recv.1, (links v).recv.2) ≠ (n, t) := by simpa using hrec
  have hfun : (fun ξ : ℝ => stMaxVirtualLinkProfit links δbar
      { y with π := updatePrice y.π n t ξ } v) =
      fun _ : ℝ => stMaxVirtualLinkProfit links δbar y v := by
    ext ξ; simp [stMaxVirtualLinkProfit_def, virtualLinkUnitProfit_def,
      updatePrice_of_ne y.π ξ hsnd', updatePrice_of_ne y.π ξ hrec']
  rw [hfun, euclideanSubdiff_const_real]

/-- **Genuine-carrier counterexample to transposed `\hat{\pi}`/`\pi` case conditions**: when
`\omega_{n,t} > 0`, the supplier partial subdifferential depends on `\pi` (not `\hat{\pi}`) and
the consumer partial subdifferential depends on `\hat{\pi}` (not `\pi`). -/
theorem exists_counterexample_swapped_piHat_subdiff :
    ∃ (M : SpaceTimeMarket Unit Unit Unit Unit Empty) (y : STDualSol Unit Unit),
      M.Nonneg ∧ IsSTDualFeasible y ∧
      partialSubdiff (fun π' => stMaxSupplierProfit M { y with π := π' } () ()) y.π () () ≠
        (if y.piHat () () < M.bidPriceP () () then {0}
         else if M.bidPriceP () () < y.piHat () () then {M.capP () ()}
         else Set.Icc 0 (M.capP () ())) ∧
      partialSubdiff (fun π' => stMaxConsumerProfit M { y with π := π' } () ()) y.π () () ≠
        (if y.π () () < M.bidPriceD () () then {-M.capD () ()}
         else if M.bidPriceD () () < y.π () () then {0}
         else Set.Icc (-M.capD () ()) 0) := by
  let M : SpaceTimeMarket Unit Unit Unit Unit Empty :=
    SpaceTimeMarket.ofTemporal (fun _ _ => 10) (fun _ _ => 5)
      (fun _ => 10) (fun _ => 5) (fun _ => 5)
  let y : STDualSol Unit Unit := ⟨fun _ _ => 8, fun _ _ => 5, fun _ _ => 0⟩
  refine ⟨M, y, ?_, ?_, ?_, ?_⟩
  · rw [SpaceTimeMarket.nonneg_ofTemporal_iff]; norm_num
  · rw [isSTDualFeasible_iff]; simp [y]
  · rw [partialSubdiff_stMaxSupplierProfit M y () () () (by simp [M])]
    simp only [M, y, SpaceTimeMarket.ofTemporal_supplierNode, SpaceTimeMarket.ofTemporal_bidPriceP,
      SpaceTimeMarket.ofTemporal_capP, STDualSol.piHat_apply]
    norm_num
  · rw [partialSubdiff_stMaxConsumerProfit M y () () () (by simp [M])]
    simp only [M, y, SpaceTimeMarket.ofTemporal_consumerNode, SpaceTimeMarket.ofTemporal_bidPriceD,
      SpaceTimeMarket.ofTemporal_capD, STDualSol.piHat_apply]
    norm_num

/-! ### 3. Transmission convexity/Lipschitz bound, Minkowski decomposition, and Theorem 3.8 -/

private lemma convexOn_finset_sum_univ {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun z => ∑ i ∈ s, f i z) := by
  simpa only [one_mul] using Optimization.convexOn_finset_sum_mul convex_univ s
    (p := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hf

private lemma convexOn_add_univ {f g : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun z => f z + g z) := hf.add hg

/-- Coordinate convexity of the maximum period-`t'` transmission profit `\phi^{f*}_{t'}(\pi)` in
each nodal price `\pi_{n,t}` when phase-angle limits and transmission bid prices are nonnegative. -/
theorem convexOn_stTransMaxProfit_coord {N T S D L : Type*} [Fintype L]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (π : N → T → ℝ) (n : N) (t t' : T)
    (hang : ∀ l, 0 ≤ M.angleLimit l t') (hbpF : ∀ l, 0 ≤ M.bidPriceF l t') :
    ConvexOn ℝ Set.univ
      (fun ξ : ℝ => stTransMaxProfit M (fun n' => updatePrice π n t ξ n' t') t') := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]; rw [stTransMaxProfit_def]
  refine csSup_le (nonempty_stTransProfitSet M _ t' hang) fun _ hval => ?_
  rw [stTransProfitSet_def] at hval
  rcases hval with ⟨f_t, θ_t, hkvl, hang_t, hf_t, rfl⟩
  have hsum : (∑ k, stDirEdgeProfit M (fun n' => updatePrice π n t (a * x + b * z) n' t') t' k f_t)
      = a * (∑ k, stDirEdgeProfit M (fun n' => updatePrice π n t x n' t') t' k f_t) +
        b * (∑ k, stDirEdgeProfit M (fun n' => updatePrice π n t z n' t') t' k f_t) := by
    simp_rw [stDirEdgeProfit_def, updatePrice_affine_eq π n _ t t', Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show b = 1 - a by linarith]; ring
  rw [hsum]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sum_stDirEdgeProfit_le_stTransMaxProfit M _ t' hbpF hkvl hang_t
      hf_t) ha)
    (mul_le_mul_of_nonneg_left (sum_stDirEdgeProfit_le_stTransMaxProfit M _ t' hbpF hkvl hang_t
      hf_t) hb)

private lemma euclideanSubdiff_add_real {f g : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (x : ℝ) :
    euclideanSubdiff (fun z => f z + g z) x = euclideanSubdiff f x + euclideanSubdiff g x := by
  simpa using euclideanSubdiff_finset_sum ({true, false} : Finset Bool)
    (f := fun b z => if b then f z else g z) (fun b _ => by cases b <;> simpa) x

private lemma stMaxConsumerProfit_coord_eq {N T S D L : Type*} [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (y : STDualSol N T) (j : D) (n : N) (t t' : T) :
    (fun ξ => stMaxConsumerProfit M { y with π := updatePrice y.π n t ξ } j t') =
      fun ξ => max ((-(if M.consumerNode j = n ∧ t' = t then (1 : ℝ) else 0)) * ξ +
        (M.bidPriceD j t' - (if M.consumerNode j = n ∧ t' = t then 0 else y.π (M.consumerNode j) t')
          - y.omega (M.consumerNode j) t')) 0 * M.capD j t' := by
  ext ξ; simp only [stMaxConsumerProfit_def, STDualSol.piHat_def, STDualSol.omega_def,
    updatePrice_affine_eq]; ring_nf

private lemma stMaxSupplierProfit_coord_eq {N T S D L : Type*} [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (y : STDualSol N T) (i : S) (n : N) (t t' : T) :
    (fun ξ => stMaxSupplierProfit M { y with π := updatePrice y.π n t ξ } i t') =
      fun ξ => max ((if M.supplierNode i = n ∧ t' = t then (1 : ℝ) else 0) * ξ +
        ((if M.supplierNode i = n ∧ t' = t then 0 else y.π (M.supplierNode i) t') -
          M.bidPriceP i t')) 0 * M.capP i t' := by
  ext ξ; simp only [stMaxSupplierProfit_def, updatePrice_affine_eq]; ring_nf

private lemma stMaxVirtualLinkProfit_coord_eq {N T V : Type*} [DecidableEq N] [DecidableEq T]
    (links : V → VirtualLink N T) (δbar : V → ℝ) (y : STDualSol N T) (v : V) (n : N) (t : T) :
    (fun ξ => stMaxVirtualLinkProfit links δbar { y with π := updatePrice y.π n t ξ } v) =
      fun ξ => max (((if (links v).snd.1 = n ∧ (links v).snd.2 = t then (1 : ℝ) else 0) -
        (if (links v).recv.1 = n ∧ (links v).recv.2 = t then (1 : ℝ) else 0)) * ξ +
        ((if (links v).snd.1 = n ∧ (links v).snd.2 = t then 0
            else y.π (links v).snd.1 (links v).snd.2) +
          y.omega (links v).snd.1 (links v).snd.2 -
          (if (links v).recv.1 = n ∧ (links v).recv.2 = t then 0
            else y.π (links v).recv.1 (links v).recv.2) -
          y.omega (links v).recv.1 (links v).recv.2 - (links v).bidPrice)) 0 * δbar v := by
  ext ξ; simp only [stMaxVirtualLinkProfit_def, virtualLinkUnitProfit_def, STDualSol.piHat_def,
    STDualSol.omega_def, updatePrice_affine_eq]; ring_nf

/-- Minkowski sum decomposition of the partial subdifferential of `-stDualFun` with respect to
`\pi_{n,t}` across incident consumers, suppliers, virtual links, and transmission profit. -/
theorem partialSubdiff_neg_stDualFun_eq {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (hcapD : ∀ j t, 0 ≤ M.capD j t) (hcapP : ∀ i t, 0 ≤ M.capP i t)
    (hang : ∀ l t, 0 ≤ M.angleLimit l t) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t)
    (hδ : ∀ v, 0 ≤ δbar v) (y : STDualSol N T) (n : N) (t : T) :
    partialSubdiff (fun π' => -stDualFun M links δbar { y with π := π' }) y.π n t =
      (∑ j with M.consumerNode j = n,
        partialSubdiff (fun π' => stMaxConsumerProfit M { y with π := π' } j t) y.π n t) +
      (∑ i with M.supplierNode i = n,
        partialSubdiff (fun π' => stMaxSupplierProfit M { y with π := π' } i t) y.π n t) +
      (∑ v with (links v).recv = (n, t) ∨ (links v).snd = (n, t),
        partialSubdiff (fun π' => stMaxVirtualLinkProfit links δbar { y with π := π' } v) y.π n t) +
      partialSubdiff (fun π' => stTransMaxProfit M (fun n' => π' n' t) t) y.π n t := by
  have hcCon : ∀ j t', ConvexOn ℝ Set.univ
      (fun ξ => stMaxConsumerProfit M { y with π := updatePrice y.π n t ξ } j t') := fun j t' => by
    rw [stMaxConsumerProfit_coord_eq]; exact convexOn_max_affine_real _ _ (hcapD j t')
  have hcSup : ∀ i t', ConvexOn ℝ Set.univ
      (fun ξ => stMaxSupplierProfit M { y with π := updatePrice y.π n t ξ } i t') := fun i t' => by
    rw [stMaxSupplierProfit_coord_eq]; exact convexOn_max_affine_real _ _ (hcapP i t')
  have hcVL : ∀ v, ConvexOn ℝ Set.univ
      (fun ξ => stMaxVirtualLinkProfit links δbar { y with π := updatePrice y.π n t ξ } v) :=
    fun v => by rw [stMaxVirtualLinkProfit_coord_eq]; exact convexOn_max_affine_real _ _ (hδ v)
  let φD (t' : T) (ξ : ℝ) : ℝ :=
    ∑ j, stMaxConsumerProfit M { y with π := updatePrice y.π n t ξ } j t'
  let φS (t' : T) (ξ : ℝ) : ℝ :=
    ∑ i, stMaxSupplierProfit M { y with π := updatePrice y.π n t ξ } i t'
  let φF (t' : T) (ξ : ℝ) : ℝ := stTransMaxProfit M (fun n' => updatePrice y.π n t ξ n' t') t'
  let φT (t' : T) (ξ : ℝ) : ℝ := φD t' ξ + φS t' ξ + φF t' ξ
  let φV (ξ : ℝ) : ℝ :=
    ∑ v, stMaxVirtualLinkProfit links δbar { y with π := updatePrice y.π n t ξ } v
  let cω : ℝ := ∑ n', ∑ t', y.ωu n' t' * M.compCap n' t'
  have hcD : ∀ t', ConvexOn ℝ Set.univ (φD t') :=
    fun t' => convexOn_finset_sum_univ Finset.univ fun j _ => hcCon j t'
  have hcS : ∀ t', ConvexOn ℝ Set.univ (φS t') :=
    fun t' => convexOn_finset_sum_univ Finset.univ fun i _ => hcSup i t'
  have hcF : ∀ t', ConvexOn ℝ Set.univ (φF t') :=
    fun t' => convexOn_stTransMaxProfit_coord M y.π n t t' (fun l => hang l t') (fun l => hbpF l t')
  have hcT : ∀ t', ConvexOn ℝ Set.univ (φT t') :=
    fun t' => convexOn_add_univ (convexOn_add_univ (hcD t') (hcS t')) (hcF t')
  have hcV : ConvexOn ℝ Set.univ φV := convexOn_finset_sum_univ Finset.univ fun v _ => hcVL v
  have hfun : (fun ξ : ℝ => -stDualFun M links δbar { y with π := updatePrice y.π n t ξ }) =
      fun ξ : ℝ => ((∑ t', φT t' ξ) + φV ξ) + cω :=
    funext fun ξ => neg_stDualFun_eq_sum_maxProfits M links δbar
      { y with π := updatePrice y.π n t ξ }
  rw [partialSubdiff_def, hfun,
    euclideanSubdiff_add_real
      (convexOn_add_univ (convexOn_finset_sum_univ Finset.univ fun t' _ => hcT t') hcV)
      (convexOn_const cω convex_univ),
    euclideanSubdiff_const_real, show ({0} : Set ℝ) = (0 : Set ℝ) from rfl, add_zero,
    euclideanSubdiff_add_real (convexOn_finset_sum_univ Finset.univ fun t' _ => hcT t') hcV,
    euclideanSubdiff_finset_sum Finset.univ (fun t' _ => hcT t')]
  have ht_single : (∑ t' : T, euclideanSubdiff (φT t') (y.π n t)) =
      euclideanSubdiff (φT t) (y.π n t) := by
    refine Finset.sum_eq_single t (fun t' _ ht' => ?_)
      (fun ht => False.elim (ht (Finset.mem_univ t)))
    have hconst : φT t' = fun _ : ℝ => φT t' (y.π n t) := by
      ext ξ
      have hne : ∀ n' : N, (n', t') ≠ (n, t) := fun n' h => ht' (Prod.mk.inj h).2
      simp only [φT, φD, φS, φF, stMaxConsumerProfit_def, stMaxSupplierProfit_def,
        STDualSol.piHat_apply, updatePrice_of_ne y.π ξ (hne _), updatePrice_eq_self]
    rw [hconst, euclideanSubdiff_const_real]; rfl
  rw [ht_single, euclideanSubdiff_add_real (convexOn_add_univ (hcD t) (hcS t)) (hcF t),
    euclideanSubdiff_add_real (hcD t) (hcS t),
    euclideanSubdiff_finset_sum Finset.univ (fun j _ => hcCon j t),
    euclideanSubdiff_finset_sum Finset.univ (fun i _ => hcSup i t),
    euclideanSubdiff_finset_sum Finset.univ (fun v _ => hcVL v)]
  have hD_filt : (∑ j : D, partialSubdiff
      (fun π' => stMaxConsumerProfit M { y with π := π' } j t) y.π n t) =
      ∑ j with M.consumerNode j = n,
        partialSubdiff (fun π' => stMaxConsumerProfit M { y with π := π' } j t) y.π n t := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    have hjn : M.consumerNode j ≠ n := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    rw [partialSubdiff_stMaxConsumerProfit M y j n t (hcapD j t)]; simp only [hjn, ↓reduceIte]; rfl
  have hS_filt : (∑ i : S, partialSubdiff
      (fun π' => stMaxSupplierProfit M { y with π := π' } i t) y.π n t) =
      ∑ i with M.supplierNode i = n,
        partialSubdiff (fun π' => stMaxSupplierProfit M { y with π := π' } i t) y.π n t := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hin : M.supplierNode i ≠ n := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    rw [partialSubdiff_stMaxSupplierProfit M y i n t (hcapP i t)]; simp only [hin, ↓reduceIte]; rfl
  have hV_filt : (∑ v : V, partialSubdiff
      (fun π' => stMaxVirtualLinkProfit links δbar { y with π := π' } v) y.π n t) =
      ∑ v with (links v).recv = (n, t) ∨ (links v).snd = (n, t),
        partialSubdiff
          (fun π' => stMaxVirtualLinkProfit links δbar { y with π := π' } v) y.π n t := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
    have hvn : ¬((links v).recv = (n, t) ∨ (links v).snd = (n, t)) :=
      fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    push Not at hvn
    rw [partialSubdiff_stMaxVirtualLinkProfit_of_nonincident links δbar y v n t hvn.2 hvn.1]; rfl
  change ((∑ j : D, partialSubdiff
        (fun π' => stMaxConsumerProfit M { y with π := π' } j t) y.π n t) +
      (∑ i : S, partialSubdiff
        (fun π' => stMaxSupplierProfit M { y with π := π' } i t) y.π n t) +
      partialSubdiff (fun π' => stTransMaxProfit M (fun n' => π' n' t) t) y.π n t) +
      (∑ v : V, partialSubdiff
        (fun π' => stMaxVirtualLinkProfit links δbar { y with π := π' } v) y.π n t) = _
  rw [hD_filt, hS_filt, hV_filt]; abel

/-- Concave partial superdifferential Minkowski decomposition of `\mathcal{D}(\pi, \omega)`. -/
theorem dualPartialSuperdiff_eq {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (hcapD : ∀ j t, 0 ≤ M.capD j t) (hcapP : ∀ i t, 0 ≤ M.capP i t)
    (hang : ∀ l t, 0 ≤ M.angleLimit l t) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t)
    (hδ : ∀ v, 0 ≤ δbar v) (y : STDualSol N T) (n : N) (t : T) :
    dualPartialSuperdiff M links δbar y n t =
      -((∑ j with M.consumerNode j = n,
          partialSubdiff (fun π' => stMaxConsumerProfit M { y with π := π' } j t) y.π n t) +
        (∑ i with M.supplierNode i = n,
          partialSubdiff (fun π' => stMaxSupplierProfit M { y with π := π' } i t) y.π n t) +
        (∑ v with (links v).recv = (n, t) ∨ (links v).snd = (n, t),
          partialSubdiff
            (fun π' => stMaxVirtualLinkProfit links δbar { y with π := π' } v) y.π n t) +
        partialSubdiff (fun π' => stTransMaxProfit M (fun n' => π' n' t) t) y.π n t) := by
  rw [dualPartialSuperdiff_def,
    partialSubdiff_neg_stDualFun_eq M links δbar hcapD hcapP hang hbpF hδ y n t]

/-- First-order nodal price optimality condition `0 \in \partial_{\pi_{n,t}} \mathcal{D}` for any
dual optimal solution `y`. -/
theorem zero_mem_dualPartialSuperdiff_of_isSTDualOptimal {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    {M : SpaceTimeMarket N T S D L} {links : V → VirtualLink N T}
    {δbar : V → ℝ} {y : STDualSol N T}
    (hy : IsSTDualOptimal M links δbar y) (n : N) (t : T) :
    (0 : ℝ) ∈ dualPartialSuperdiff M links δbar y n t := by
  rw [mem_dualPartialSuperdiff_iff]; rw [isSTDualOptimal_iff] at hy; intro ξ
  have hfeas : IsSTDualFeasible { y with π := updatePrice y.π n t ξ } := by
    rw [isSTDualFeasible_iff]; exact (isSTDualFeasible_iff y).mp hy.1
  simpa using hy.2 { y with π := updatePrice y.π n t ξ } hfeas

/-- Explicit uniform Lipschitz bound `\sum_{l \in \mathcal{L}} 2 |B_l| \Delta\bar{\theta}_{l,t}`
on the partial subdifferential of period-`t` DC transmission profit `\phi^{f*}_t`. -/
def stTransSubdiffBound {N T S D L : Type*} [Fintype L]
    (M : SpaceTimeMarket N T S D L) (t : T) : ℝ :=
  ∑ l : L, 2 * |M.susceptance l| * M.angleLimit l t

/-- Unfolding identity for `stTransSubdiffBound`. -/
lemma stTransSubdiffBound_def {N T S D L : Type*} [Fintype L]
    (M : SpaceTimeMarket N T S D L) (t : T) :
    stTransSubdiffBound M t = ∑ l : L, 2 * |M.susceptance l| * M.angleLimit l t := by rfl

private lemma stTransMaxProfit_sub_le {N T S D L : Type*} [Fintype L]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (π : N → T → ℝ) (n : N) (t : T)
    (hang : ∀ l, 0 ≤ M.angleLimit l t) (hbpF : ∀ l, 0 ≤ M.bidPriceF l t) (ξ₁ ξ₂ : ℝ) :
    stTransMaxProfit M (fun n' => updatePrice π n t ξ₁ n' t) t -
      stTransMaxProfit M (fun n' => updatePrice π n t ξ₂ n' t) t ≤
      stTransSubdiffBound M t * |ξ₁ - ξ₂| := by
  rw [sub_le_iff_le_add']
  let π₁ : N → ℝ := fun n' => updatePrice π n t ξ₁ n' t
  let π₂ : N → ℝ := fun n' => updatePrice π n t ξ₂ n' t
  rw [stTransMaxProfit_def (π_t := π₁)]
  refine csSup_le (nonempty_stTransProfitSet M π₁ t hang) fun _ hval => ?_
  rw [stTransProfitSet_def] at hval
  rcases hval with ⟨f_t, θ_t, hkvl, hang_t, hf_t, rfl⟩
  have hle2 := sum_stDirEdgeProfit_le_stTransMaxProfit M π₂ t hbpF hkvl hang_t hf_t
  have hdiff : (∑ k, stDirEdgeProfit M π₁ t k f_t) - (∑ k, stDirEdgeProfit M π₂ t k f_t) ≤
      stTransSubdiffBound M t * |ξ₁ - ξ₂| := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    rw [← Finset.sum_sub_distrib, stTransSubdiffBound_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    have hline : (stDirEdgeProfit M π₁ t (l, true) f_t + stDirEdgeProfit M π₁ t (l, false) f_t) -
        (stDirEdgeProfit M π₂ t (l, true) f_t + stDirEdgeProfit M π₂ t (l, false) f_t) =
        ((π₁ (M.recv l) - π₂ (M.recv l)) - (π₁ (M.snd l) - π₂ (M.snd l))) *
          M.susceptance l * (θ_t (M.snd l) - θ_t (M.recv l)) := by
      simp only [stDirEdgeProfit_def, stDirRec_true, stDirSnd_true, stDirRec_false,
        stDirSnd_false, stDirBidPrice_apply]
      linear_combination ((π₁ (M.recv l) - π₂ (M.recv l)) - (π₁ (M.snd l) - π₂ (M.snd l))) * hkvl l
    have hcoord : ∀ n' : N, |π₁ n' - π₂ n'| ≤ |ξ₁ - ξ₂| := fun n' => by
      dsimp only [π₁, π₂]; rw [updatePrice_def, updatePrice_def]; split_ifs
      · exact le_rfl
      · rw [sub_self, abs_zero]; exact abs_nonneg _
    have hpdiff : |(π₁ (M.recv l) - π₂ (M.recv l)) - (π₁ (M.snd l) - π₂ (M.snd l))| ≤
        2 * |ξ₁ - ξ₂| := by
      linarith [abs_sub (π₁ (M.recv l) - π₂ (M.recv l)) (π₁ (M.snd l) - π₂ (M.snd l)),
        hcoord (M.recv l), hcoord (M.snd l)]
    have hθ : |θ_t (M.snd l) - θ_t (M.recv l)| ≤ M.angleLimit l t :=
      abs_le.mpr ⟨by linarith [(hang_t l).2], by linarith [(hang_t l).1]⟩
    rw [hline]
    calc
      ((π₁ (M.recv l) - π₂ (M.recv l)) - (π₁ (M.snd l) - π₂ (M.snd l))) *
          M.susceptance l * (θ_t (M.snd l) - θ_t (M.recv l))
        ≤ (|(π₁ (M.recv l) - π₂ (M.recv l)) - (π₁ (M.snd l) - π₂ (M.snd l))| *
            |M.susceptance l|) * |θ_t (M.snd l) - θ_t (M.recv l)| := by
          rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      _ ≤ (2 * |ξ₁ - ξ₂| * |M.susceptance l|) * M.angleLimit l t :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpdiff (abs_nonneg _)) hθ
            (abs_nonneg _) (by positivity)
      _ = 2 * |M.susceptance l| * M.angleLimit l t * |ξ₁ - ξ₂| := by ring
  linarith

/-- Uniform boundedness of `\partial_{\pi_{n,t}} \phi^{f*}_t(\pi)` across all `\pi`. -/
theorem abs_le_of_mem_partialSubdiff_stTransMaxProfit {N T S D L : Type*} [Fintype L]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (π : N → T → ℝ) (n : N) (t : T)
    (hang : ∀ l, 0 ≤ M.angleLimit l t) (hbpF : ∀ l, 0 ≤ M.bidPriceF l t) {g : ℝ}
    (hg : g ∈ partialSubdiff (fun π' => stTransMaxProfit M (fun n' => π' n' t) t) π n t) :
    |g| ≤ stTransSubdiffBound M t := by
  rw [mem_partialSubdiff_iff] at hg
  have h1 := hg (π n t + 1); have h2 := hg (π n t - 1)
  have hb1 := stTransMaxProfit_sub_le M π n t hang hbpF (π n t + 1) (π n t)
  have hb2 := stTransMaxProfit_sub_le M π n t hang hbpF (π n t - 1) (π n t)
  rw [updatePrice_eq_self, show |(π n t + 1) - π n t| = 1 by norm_num, mul_one] at hb1
  rw [updatePrice_eq_self, show |(π n t - 1) - π n t| = 1 by norm_num, mul_one] at hb2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma finsetSum_subset_Icc {ι : Type*} (s : Finset ι) (S : ι → Set ℝ) (lo hi : ι → ℝ)
    (hsub : ∀ i ∈ s, S i ⊆ Set.Icc (lo i) (hi i)) :
    (∑ i ∈ s, S i) ⊆ Set.Icc (∑ i ∈ s, lo i) (∑ i ∈ s, hi i) := by
  intro u hu; rw [Set.mem_finsetSum] at hu; rcases hu with ⟨g, hg, rfl⟩
  exact ⟨Finset.sum_le_sum fun i hi' => (hsub i hi' (hg hi')).1,
    Finset.sum_le_sum fun i hi' => (hsub i hi' (hg hi')).2⟩

private lemma add_subset_Icc {A B : Set ℝ} {a₁ a₂ b₁ b₂ : ℝ}
    (hA : A ⊆ Set.Icc a₁ a₂) (hB : B ⊆ Set.Icc b₁ b₂) :
    A + B ⊆ Set.Icc (a₁ + b₁) (a₂ + b₂) := by
  rintro u ⟨a, ha, b, hb, rfl⟩
  exact ⟨add_le_add (hA ha).1 (hB hb).1, add_le_add (hA ha).2 (hB hb).2⟩

private lemma neg_subset_Icc {A : Set ℝ} {a₁ a₂ : ℝ} (hA : A ⊆ Set.Icc a₁ a₂) :
    -A ⊆ Set.Icc (-a₂) (-a₁) := by
  intro u hu; rw [Set.mem_neg] at hu; exact ⟨by linarith [(hA hu).2], by linarith [(hA hu).1]⟩

/-- **Price-difference convergence under bounded transmission partial subgradients**: if
`\partial_{\pi_{n,t}} \phi^{f*}_t` is uniformly bounded across `\pi`, then for any virtual link
`v₀` (either non-self-loop or with `0 ≤ (links v₀).bidPrice`), there exists `M_v > 0` such that
for every `\epsilon > M_v` and every dual optimal `yε` of `\mathcal{M}(\epsilon)`,
`\hat{\pi}^{*\epsilon}_{\mathrm{snd}(v₀)} - \hat{\pi}^{*\epsilon}_{\mathrm{rec}(v₀)} \le
\alpha^\delta_{v₀}`. -/
theorem st_convergence_of_transSubdiff_bounded {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar₀ : V → ℝ)
    (hcapD : ∀ j t, 0 ≤ M.capD j t) (hcapP : ∀ i t, 0 ≤ M.capP i t)
    (hang : ∀ l t, 0 ≤ M.angleLimit l t) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t)
    (hδ₀ : ∀ v, 0 ≤ δbar₀ v)
    (hTransBdd : ∃ B : ℝ, ∀ n t π,
      ∀ g ∈ partialSubdiff (fun π' => stTransMaxProfit M (fun n' => π' n' t) t) π n t, |g| ≤ B)
    (v₀ : V) (hlink : (links v₀).snd ≠ (links v₀).recv ∨ 0 ≤ (links v₀).bidPrice) :
    ∃ M_v > 0, ∀ ε > M_v, ∀ yε : STDualSol N T,
      IsSTDualOptimal M links (expandVirtualLinkCap δbar₀ v₀ ε) yε →
        yε.piHat (links v₀).snd.1 (links v₀).snd.2 -
          yε.piHat (links v₀).recv.1 (links v₀).recv.2 ≤ (links v₀).bidPrice := by
  by_cases hne : (links v₀).snd = (links v₀).recv
  · refine ⟨1, zero_lt_one, fun ε _ yε _ => ?_⟩
    rw [congrArg Prod.fst hne, congrArg Prod.snd hne, sub_self]
    exact hlink.resolve_left (not_not.mpr hne)
  · obtain ⟨B, hB⟩ := hTransBdd
    let B₀ : ℝ := max B 0
    let ns : N := (links v₀).snd.1; let ts : T := (links v₀).snd.2
    let nr : N := (links v₀).recv.1; let tr : T := (links v₀).recv.2
    let incS : Finset V := Finset.univ.filter
      fun v => (links v).recv = (ns, ts) ∨ (links v).snd = (ns, ts)
    let incR : Finset V := Finset.univ.filter
      fun v => (links v).recv = (nr, tr) ∨ (links v).snd = (nr, tr)
    let aMinus : ℝ := -(∑ j with M.consumerNode j = ns, M.capD j ts) -
      (∑ v ∈ incS.erase v₀, δbar₀ v) - B₀
    let aPlus : ℝ := (∑ i with M.supplierNode i = ns, M.capP i ts) +
      (∑ v ∈ incS.erase v₀, δbar₀ v) + B₀
    let bPlus : ℝ := (∑ i with M.supplierNode i = nr, M.capP i tr) +
      (∑ v ∈ incR.erase v₀, δbar₀ v) + B₀
    let M_v : ℝ := max (max (-aMinus - δbar₀ v₀) (bPlus - δbar₀ v₀)) 1
    refine ⟨M_v, lt_of_lt_of_le zero_lt_one (le_max_right _ 1), fun ε hε yε hyε => ?_⟩
    by_contra hgt; replace hgt := not_le.mp hgt
    have hpos_unit : 0 < virtualLinkUnitProfit (links v₀) yε.piHat := by
      rw [virtualLinkUnitProfit_def]; linarith
    have hε_pos : 0 < ε := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right _ 1)) hε
    let δbarε : V → ℝ := expandVirtualLinkCap δbar₀ v₀ ε
    have hδε : ∀ v, 0 ≤ δbarε v := fun v => by
      dsimp only [δbarε]; rw [expandVirtualLinkCap_def]; split_ifs <;> linarith [hδ₀ v, hδ₀ v₀]
    have h0_mem := zero_mem_dualPartialSuperdiff_of_isSTDualOptimal hyε ns ts
    rw [dualPartialSuperdiff_eq M links δbarε hcapD hcapP hang hbpF hδε yε ns ts] at h0_mem
    have hv₀_incS : v₀ ∈ incS :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, Or.inr (Prod.mk.eta (p := (links v₀).snd)).symm⟩
    have hsplitS : (∑ v ∈ incS, partialSubdiff
        (fun π' => stMaxVirtualLinkProfit links δbarε { yε with π := π' } v) yε.π ns ts) =
        (∑ v ∈ incS.erase v₀, partialSubdiff
          (fun π' => stMaxVirtualLinkProfit links δbarε { yε with π := π' } v) yε.π ns ts) +
        partialSubdiff
          (fun π' => stMaxVirtualLinkProfit links δbarε { yε with π := π' } v₀) yε.π ns ts :=
      (Finset.sum_erase_add incS _ hv₀_incS).symm
    have hDsnd : (∑ j with M.consumerNode j = ns,
        partialSubdiff (fun π' => stMaxConsumerProfit M { yε with π := π' } j ts) yε.π ns ts) ⊆
        Set.Icc (-(∑ j with M.consumerNode j = ns, M.capD j ts)) 0 := by
      simpa [Finset.sum_neg_distrib] using finsetSum_subset_Icc _ _
        (fun j => -M.capD j ts) (fun _ => 0) fun j _ => by
          rw [partialSubdiff_def, stMaxConsumerProfit_coord_eq]
          refine (euclideanSubdiff_max_affine_subset_Icc _ _ (hcapD j ts) _).trans fun g hg => ?_
          split_ifs at hg <;>
            simp only [Set.mem_Icc, neg_one_mul, neg_zero, zero_mul,
              min_eq_right (neg_nonpos.mpr (hcapD j ts)),
              max_eq_left (neg_nonpos.mpr (hcapD j ts)), min_self, max_self] at hg <;>
            exact ⟨by linarith [hg.1, hcapD j ts], by linarith [hg.2, hcapD j ts]⟩
    have hSsnd : (∑ i with M.supplierNode i = ns,
        partialSubdiff (fun π' => stMaxSupplierProfit M { yε with π := π' } i ts) yε.π ns ts) ⊆
        Set.Icc 0 (∑ i with M.supplierNode i = ns, M.capP i ts) := by
      simpa using finsetSum_subset_Icc _ _ (fun _ => 0) (fun i => M.capP i ts) fun i _ => by
        rw [partialSubdiff_def, stMaxSupplierProfit_coord_eq]
        refine (euclideanSubdiff_max_affine_subset_Icc _ _ (hcapP i ts) _).trans fun g hg => ?_
        split_ifs at hg <;>
          simp only [Set.mem_Icc, one_mul, zero_mul,
            min_eq_left (hcapP i ts), max_eq_right (hcapP i ts), min_self, max_self] at hg <;>
          exact ⟨by linarith [hg.1, hcapP i ts], by linarith [hg.2, hcapP i ts]⟩
    have hVsnd_other : (∑ v ∈ incS.erase v₀, partialSubdiff
        (fun π' => stMaxVirtualLinkProfit links δbarε { yε with π := π' } v) yε.π ns ts) ⊆
        Set.Icc (-(∑ v ∈ incS.erase v₀, δbar₀ v)) (∑ v ∈ incS.erase v₀, δbar₀ v) := by
      simpa [Finset.sum_neg_distrib] using finsetSum_subset_Icc (incS.erase v₀) _
        (fun v => -δbar₀ v) (fun v => δbar₀ v) fun v hv => by
          have hvne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
          have hcapv : δbarε v = δbar₀ v := expandVirtualLinkCap_of_ne δbar₀ ε hvne
          rw [partialSubdiff_def, stMaxVirtualLinkProfit_coord_eq]
          refine (euclideanSubdiff_max_affine_subset_Icc _ _ (hδε v) _).trans fun g hg => ?_
          rw [hcapv] at hg
          split_ifs at hg <;>
            simp only [Set.mem_Icc, sub_self, sub_zero, zero_sub, one_mul, neg_one_mul, zero_mul,
              min_eq_left (hδ₀ v), max_eq_right (hδ₀ v),
              min_eq_right (neg_nonpos.mpr (hδ₀ v)), max_eq_left (neg_nonpos.mpr (hδ₀ v)),
              min_self, max_self] at hg <;>
            exact ⟨by linarith [hg.1, hδ₀ v], by linarith [hg.2, hδ₀ v]⟩
    have hVsnd_v₀ : partialSubdiff
        (fun π' => stMaxVirtualLinkProfit links δbarε { yε with π := π' } v₀) yε.π ns ts ⊆
        Set.Icc (δbar₀ v₀ + ε) (δbar₀ v₀ + ε) := by
      have hsnd_eq : (links v₀).snd = (ns, ts) := (Prod.mk.eta (p := (links v₀).snd)).symm
      have hrec_ne : (links v₀).recv ≠ (ns, ts) := fun h => hne (hsnd_eq.trans h.symm)
      rw [partialSubdiff_stMaxVirtualLinkProfit_snd links δbarε yε v₀ ns ts hsnd_eq hrec_ne
        (hδε v₀)]
      split_ifs <;> try linarith
      dsimp only [δbarε]; rw [expandVirtualLinkCap_self]; rintro g rfl; exact ⟨le_rfl, le_rfl⟩
    have hFsnd : partialSubdiff
        (fun π' => stTransMaxProfit M (fun n' => π' n' ts) ts) yε.π ns ts ⊆
        Set.Icc (-B₀) B₀ := fun g hg =>
      abs_le.mp ((hB ns ts yε.π g hg).trans (le_max_left B 0))
    have htot_pos : -(((∑ j with M.consumerNode j = ns,
          partialSubdiff (fun π' => stMaxConsumerProfit M { yε with π := π' } j ts) yε.π ns ts) +
        (∑ i with M.supplierNode i = ns,
          partialSubdiff (fun π' => stMaxSupplierProfit M { yε with π := π' } i ts) yε.π ns ts) +
        (∑ v ∈ incS, partialSubdiff
          (fun π' => stMaxVirtualLinkProfit links δbarε { yε with π := π' } v) yε.π ns ts) +
        partialSubdiff (fun π' => stTransMaxProfit M (fun n' => π' n' ts) ts) yε.π ns ts)) ⊆
        Set.Icc (-aPlus - δbar₀ v₀ - ε) (-aMinus - δbar₀ v₀ - ε) := by
      rw [hsplitS]
      have hsum4 := add_subset_Icc
        (add_subset_Icc (add_subset_Icc hDsnd hSsnd) (add_subset_Icc hVsnd_other hVsnd_v₀)) hFsnd
      exact (neg_subset_Icc hsum4).trans fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h0_Icc := htot_pos h0_mem
    have hM1 : -aMinus - δbar₀ v₀ ≤ M_v :=
      (le_max_left (-aMinus - δbar₀ v₀) (bPlus - δbar₀ v₀)).trans (le_max_left _ 1)
    linarith [h0_Icc.2]

/-- **Unconditional price-difference convergence**: for any `M.Nonneg` and
`AreNonnegVirtualLinks links δbar₀`, every virtual link `v₀` admits `M_v > 0` above which
`\hat{\pi}^{*\epsilon}_{\mathrm{snd}(v₀)} - \hat{\pi}^{*\epsilon}_{\mathrm{rec}(v₀)} \le
\alpha^\delta_{v₀}` at all dual optima of `\mathcal{M}(\epsilon)`. -/
theorem st_convergence {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar₀ : V → ℝ)
    (hM : M.Nonneg) (hlinks : AreNonnegVirtualLinks links δbar₀) (v₀ : V) :
    ∃ M_v > 0, ∀ ε > M_v, ∀ yε : STDualSol N T,
      IsSTDualOptimal M links (expandVirtualLinkCap δbar₀ v₀ ε) yε →
        yε.piHat (links v₀).snd.1 (links v₀).snd.2 -
          yε.piHat (links v₀).recv.1 (links v₀).recv.2 ≤ (links v₀).bidPrice := by
  classical
  rw [SpaceTimeMarket.nonneg_iff] at hM
  rcases hM with ⟨_, hcapP, _, hcapD, _, hbpF, hang, _⟩
  rw [areNonnegVirtualLinks_iff] at hlinks
  have hTransBdd : ∃ B : ℝ, ∀ n t π,
      ∀ g ∈ partialSubdiff (fun π' => stTransMaxProfit M (fun n' => π' n' t) t) π n t, |g| ≤ B := by
    refine ⟨∑ t : T, stTransSubdiffBound M t, fun n t π g hg => ?_⟩
    refine (abs_le_of_mem_partialSubdiff_stTransMaxProfit M π n t
      (fun l => hang l t) (fun l => hbpF l t) hg).trans
      (Finset.single_le_sum (fun t' _ => ?_) (Finset.mem_univ t))
    rw [stTransSubdiffBound_def]
    exact Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (hang l t')
  exact st_convergence_of_transSubdiff_bounded M links δbar₀ hcapD hcapP hang hbpF
    (fun v => (hlinks v).2) hTransBdd v₀ (Or.inr (hlinks v₀).1)

/-- At any competitive equilibrium `(x, y)` where `\hat{\pi}_{\mathrm{snd}(v₀)} -
\hat{\pi}_{\mathrm{rec}(v₀)} < \alpha^\delta_{v₀}`, link `v₀` carries zero flow `x.δ v₀ = 0`. -/
theorem st_convergence_zero_flow_of_lt {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    {M : SpaceTimeMarket N T S D L} {links : V → VirtualLink N T}
    {δbar : V → ℝ} {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y) (v₀ : V)
    (hlt : y.piHat (links v₀).snd.1 (links v₀).snd.2 -
      y.piHat (links v₀).recv.1 (links v₀).recv.2 < (links v₀).bidPrice) :
    x.δ v₀ = 0 := by
  rw [isSTCompetitiveEquilibrium_iff] at hce
  rcases hce with ⟨hx, _, _, _, hVopt, _, _, _⟩
  rw [isSTPrimalFeasible_iff] at hx
  have hδ0 : 0 ≤ x.δ v₀ := (hx.2.2.2.2.2.2.1 v₀).1
  have h0 := hVopt v₀ 0 le_rfl (hδ0.trans (hx.2.2.2.2.2.2.1 v₀).2)
  rw [stVirtualLinkProfit_def, mul_zero] at h0
  by_contra hne; nlinarith [lt_of_le_of_ne hδ0 (Ne.symm hne)]

/-- **Unused additional capacity beyond the critical threshold**: once `\hat{\pi}^{*\epsilon₁}
_{\mathrm{snd}(v₀)} - \hat{\pi}^{*\epsilon₁}_{\mathrm{rec}(v₀)} \le \alpha^\delta_{v₀}` at a
competitive equilibrium `(x₁, y₁)` of `\mathcal{M}(\epsilon₁)`, `(x₁, y₁)` persists as a competitive
equilibrium for all `\epsilon₂ \ge \epsilon₁` with `x₁.δ v₀ ≤ δbar₀ v₀ + ε₁`. -/
theorem st_convergence_equilibrium_persists {N T S D L V : Type*}
    [Finite N] [Finite T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar₀ : V → ℝ)
    (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t) (v₀ : V) {ε₁ ε₂ : ℝ} (hε₁₂ : ε₁ ≤ ε₂)
    {x₁ : STPrimalSol N T S D L V} {y₁ : STDualSol N T}
    (hce₁ : IsSTCompetitiveEquilibrium M links (expandVirtualLinkCap δbar₀ v₀ ε₁) x₁ y₁)
    (hconv : y₁.piHat (links v₀).snd.1 (links v₀).snd.2 -
      y₁.piHat (links v₀).recv.1 (links v₀).recv.2 ≤ (links v₀).bidPrice) :
    IsSTCompetitiveEquilibrium M links (expandVirtualLinkCap δbar₀ v₀ ε₂) x₁ y₁ ∧
      x₁.δ v₀ ≤ δbar₀ v₀ + ε₁ := by
  cases nonempty_fintype N; cases nonempty_fintype T
  have hce₁' := hce₁; rw [isSTCompetitiveEquilibrium_iff] at hce₁'
  have hx₁_feas := hce₁'.1; have hy₁_feas := hce₁'.2.1
  have hgap₁ := (stZeroGap_iff M links (expandVirtualLinkCap δbar₀ v₀ ε₁)
    hbpF hx₁_feas hy₁_feas).mpr hce₁
  rw [isSTPrimalFeasible_iff] at hx₁_feas
  have hx₁_cap : x₁.δ v₀ ≤ δbar₀ v₀ + ε₁ := by
    simpa [expandVirtualLinkCap_self] using (hx₁_feas.2.2.2.2.2.2.1 v₀).2
  have hx₂_feas : IsSTPrimalFeasible M links (expandVirtualLinkCap δbar₀ v₀ ε₂) x₁ := by
    rw [isSTPrimalFeasible_iff]
    refine ⟨hx₁_feas.1, hx₁_feas.2.1, hx₁_feas.2.2.1, hx₁_feas.2.2.2.1, hx₁_feas.2.2.2.2.1,
      hx₁_feas.2.2.2.2.2.1, fun v => ?_, hx₁_feas.2.2.2.2.2.2.2⟩
    by_cases hv : v = v₀
    · subst hv; rw [expandVirtualLinkCap_self]; exact ⟨(hx₁_feas.2.2.2.2.2.2.1 v).1, by linarith⟩
    · rw [expandVirtualLinkCap_of_ne δbar₀ ε₂ hv]
      simpa [expandVirtualLinkCap_of_ne δbar₀ ε₁ hv] using hx₁_feas.2.2.2.2.2.2.1 v
  have hdual_eq : stDualFun M links (expandVirtualLinkCap δbar₀ v₀ ε₂) y₁ =
      stDualFun M links (expandVirtualLinkCap δbar₀ v₀ ε₁) y₁ := by
    rw [stDualFun_def, stDualFun_def]; congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v = v₀
    · subst hv
      rw [max_eq_right (by linarith : y₁.piHat (links v).snd.1 (links v).snd.2 -
        y₁.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice ≤ 0), zero_mul, zero_mul]
    · rw [expandVirtualLinkCap_of_ne δbar₀ ε₂ hv, expandVirtualLinkCap_of_ne δbar₀ ε₁ hv]
  exact ⟨st_competitive_equilibrium_of_zero_gap M links (expandVirtualLinkCap δbar₀ v₀ ε₂) hbpF
    hx₂_feas hy₁_feas (hdual_eq.trans hgap₁), hx₁_cap⟩

end Papers.arxiv_2105_11416
