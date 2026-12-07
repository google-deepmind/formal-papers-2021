module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Relaxed Indexability and Index
   Policy for Partially Observable Restless Bandits", arXiv:2107.11939 (v4),
   https://arxiv.org/abs/2107.11939, DOI: https://doi.org/10.1287/mnsc.2022.02831. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import «Papers».arxiv_2107_11939.ValueFunction

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Topology of the Active Set, Passive Set, and Decision Boundary (Lemma 2)

Analyzes the geometric and topological structure of the active set $A(m)$, passive set $P(m)$,
and decision boundary $C(m)$ on the belief simplex `Convexity.StdSimplex ℝ (Fin K)` (Lemma 2,
`lm:boundary`).

1. **Unconditional properties:** For any row-stochastic transition matrix `P`, reward vector `B`,
   discount factor $\beta \in (0, 1)$, and subsidy $m \in \mathbb{R}$, $A(m)$ is open and convex
   (hence path-connected when nonempty), $P(m)$ and $C(m)$ are closed and compact, and whenever
   $A(m) \neq \emptyset$ we have $C(m) = \partial A(m) = \overline{A(m)} \setminus A(m)$ with
   $\mathrm{int}(C(m)) = \emptyset$.
2. **Radial homeomorphism and repaired Lemma 2:** Radial projection from any active vertex
   $e_k$ ($m < B_k$) gives a homeomorphism
   $C(m) \simeq_t P(m) \cap \{\omega : \omega_k = 0\}$. Under either the single-passive-vertex
   regime ($B_{i_0} < m < B_i$ for all $i \neq i_0$) or the passive-opposite-face regime
   ($m < B_k$ and $\{\omega : \omega_k = 0\} \subseteq P(m)$), $C(m)$ is homeomorphic to the
   $(K-2)$-simplex `StdSimplex ℝ {i : Fin K // i ≠ k}` (hence compact, contractible, simply
   connected, and path-connected for $K \ge 2$) and $P(m)$ is contractible and path-connected.
3. **Counterexample to unconditional Lemma 2:** An explicit 3-state primitive row-stochastic
   matrix `counterexampleP`, strictly increasing rewards `counterexampleB = ![0, 1, 20]`,
   $\beta = 9/10$, and $m = 11/10 \in (B_1, B_2)$ for which the exact closed-form value function
   shows that both $P(m)$ and $C(m)$ are disconnected.

## Main declarations
- `gapFn`, `single_mem_activeSet_iff`, `single_mem_passiveSet_iff`,
  `single_mem_decisionBoundary_iff`: convex continuous decision gap
  $V_{\beta, m}(\omega; u = 0) - V_{\beta, m}(\omega; u = 1)$ and vertex classifications.
- `activeSet_isOpen`, `activeSet_convex`, `activeSet_isPathConnected`, `passiveSet_isClosed`,
  `passiveSet_isCompact`, `decisionBoundary_isClosed`, `decisionBoundary_isCompact`,
  `activeSet_disjoint_passiveSet`, `activeSet_union_passiveSet`,
  `decisionBoundary_eq_frontier_activeSet`, `interior_decisionBoundary_eq_empty`,
  `decisionBoundary_nonempty_of_between_rewards`: unconditional Part 1 results.
- `oppositeFace`, `oppositeFaceHomeomorph`, `radialProj`,
  `decisionBoundaryHomeoPassiveOppositeFace`: general radial projection homeomorphism.
- `decisionBoundaryHomeoSimplexOfSinglePassive`, `decisionBoundary_contractible_of_single_passive`,
  `decisionBoundary_simplyConnected_of_single_passive`,
  `decisionBoundary_isPathConnected_of_single_passive`,
  `passiveSet_starConvex_of_single_passive`, `passiveSet_contractible_of_single_passive`,
  `passiveSet_isPathConnected_of_single_passive`: Repaired Lemma 2, Regime A.
- `decisionBoundaryHomeoSimplexOfPassiveOppositeFace`,
  `decisionBoundary_contractible_of_passive_oppositeFace`,
  `decisionBoundary_simplyConnected_of_passive_oppositeFace`,
  `decisionBoundary_isPathConnected_of_passive_oppositeFace`,
  `passiveSet_contractible_of_passive_oppositeFace`,
  `passiveSet_isPathConnected_of_passive_oppositeFace`: Repaired Lemma 2, Regime B.
- `counterexampleP`, `counterexampleB`, `counterexampleP_mem_rowStochastic`,
  `counterexampleP_isPrimitive`, `counterexample_passiveSet_not_connected`,
  `counterexample_decisionBoundary_not_connected`: explicit 3-state primitive counterexample.

## Source correspondence
- `Liu22ArXiv_v2.tex` (`arXiv:2107.11939v4`), Section 2.3
  (Lemma `lm:boundary`, eqs. `def:active`–`def:boundary`) and e-companion `proof:lmBoundary`.

## Formalization Notes
Lemma 2 (`lm:boundary`, `arXiv:2107.11939v4`) asserts unconditionally that $C(m)$ is simply
connected and $P(m)$ is connected; `counterexample_passiveSet_not_connected` and
`counterexample_decisionBoundary_not_connected` exhibit a 3-state primitive instance with
$0 = B_0 < B_1 < m < B_2$ where both $P(m)$ and $C(m)$ are disconnected. The repaired statements
under the single-passive-vertex and passive-opposite-face regimes are proved in Part 2.
-/

@[expose] public section

namespace Papers.arxiv_2107_11939

open Convexity
open scoped Matrix NNReal

section GapAndUnconditional

variable {K : ℕ} (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
  (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)

/-- The passive-minus-active value gap
$g_{\beta, m}(\omega) = V_{\beta, m}(\omega; u = 0) - V_{\beta, m}(\omega; u = 1)$.
It is continuous and convex in $\omega$, strictly negative on $A(m)$, nonnegative on $P(m)$,
and zero on $C(m)$. -/
noncomputable def gapFn (m : ℝ) (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  passiveValue P hP B hβ₀ hβ₁ m ω - activeValue P hP B hβ₀ hβ₁ m ω

lemma gapFn_def (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    gapFn P hP B hβ₀ hβ₁ m ω =
      passiveValue P hP B hβ₀ hβ₁ m ω - activeValue P hP B hβ₀ hβ₁ m ω := rfl

lemma continuous_gapFn (m : ℝ) : Continuous (gapFn P hP B hβ₀ hβ₁ m) :=
  (continuous_passiveValue P hP B hβ₀ hβ₁ m).sub (continuous_activeValue P hP B hβ₀ hβ₁ m)

lemma mem_activeSet_iff_gapFn_neg {P : Matrix (Fin K) (Fin K) ℝ}
    {hP : P ∈ Matrix.rowStochastic ℝ (Fin K)} {B : Fin K → ℝ} {β : ℝ} {hβ₀ : 0 < β}
    {hβ₁ : β < 1} {m : ℝ} {ω : StdSimplex ℝ (Fin K)} :
    ω ∈ activeSet P hP B hβ₀ hβ₁ m ↔ gapFn P hP B hβ₀ hβ₁ m ω < 0 := by
  rw [mem_activeSet_iff, gapFn_def, sub_lt_zero]

lemma mem_passiveSet_iff_gapFn_nonneg {P : Matrix (Fin K) (Fin K) ℝ}
    {hP : P ∈ Matrix.rowStochastic ℝ (Fin K)} {B : Fin K → ℝ} {β : ℝ} {hβ₀ : 0 < β}
    {hβ₁ : β < 1} {m : ℝ} {ω : StdSimplex ℝ (Fin K)} :
    ω ∈ passiveSet P hP B hβ₀ hβ₁ m ↔ 0 ≤ gapFn P hP B hβ₀ hβ₁ m ω := by
  rw [mem_passiveSet_iff, gapFn_def, sub_nonneg]

lemma mem_decisionBoundary_iff_gapFn_eq_zero {P : Matrix (Fin K) (Fin K) ℝ}
    {hP : P ∈ Matrix.rowStochastic ℝ (Fin K)} {B : Fin K → ℝ} {β : ℝ} {hβ₀ : 0 < β}
    {hβ₁ : β < 1} {m : ℝ} {ω : StdSimplex ℝ (Fin K)} :
    ω ∈ decisionBoundary P hP B hβ₀ hβ₁ m ↔ gapFn P hP B hβ₀ hβ₁ m ω = 0 := by
  rw [mem_decisionBoundary_iff, gapFn_def, sub_eq_zero, eq_comm]

@[simp]
lemma gapFn_single (m : ℝ) (k : Fin K) :
    gapFn P hP B hβ₀ hβ₁ m (StdSimplex.single k) = m - B k := by
  have h := activeValue_sub_passiveValue_single P hP B hβ₀ hβ₁ m k
  rw [gapFn_def]; linarith

lemma single_mem_activeSet_iff {P : Matrix (Fin K) (Fin K) ℝ}
    {hP : P ∈ Matrix.rowStochastic ℝ (Fin K)} {B : Fin K → ℝ} {β : ℝ} {hβ₀ : 0 < β}
    {hβ₁ : β < 1} {m : ℝ} {k : Fin K} :
    StdSimplex.single k ∈ activeSet P hP B hβ₀ hβ₁ m ↔ m < B k := by
  rw [mem_activeSet_iff_gapFn_neg, gapFn_single, sub_lt_zero]

lemma single_mem_passiveSet_iff {P : Matrix (Fin K) (Fin K) ℝ}
    {hP : P ∈ Matrix.rowStochastic ℝ (Fin K)} {B : Fin K → ℝ} {β : ℝ} {hβ₀ : 0 < β}
    {hβ₁ : β < 1} {m : ℝ} {k : Fin K} :
    StdSimplex.single k ∈ passiveSet P hP B hβ₀ hβ₁ m ↔ B k ≤ m := by
  rw [mem_passiveSet_iff_gapFn_nonneg, gapFn_single, sub_nonneg]

lemma single_mem_decisionBoundary_iff {P : Matrix (Fin K) (Fin K) ℝ}
    {hP : P ∈ Matrix.rowStochastic ℝ (Fin K)} {B : Fin K → ℝ} {β : ℝ} {hβ₀ : 0 < β}
    {hβ₁ : β < 1} {m : ℝ} {k : Fin K} :
    StdSimplex.single k ∈ decisionBoundary P hP B hβ₀ hβ₁ m ↔ B k = m := by
  rw [mem_decisionBoundary_iff_gapFn_eq_zero, gapFn_single, sub_eq_zero, eq_comm]

/-- Active-action value $V_{\beta, m}(\omega; u = 1)$ is affine in the belief vector $\omega$. -/
lemma activeValue_convexCombPair (m : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ω₁ ω₂ : StdSimplex ℝ (Fin K)) :
    activeValue P hP B hβ₀ hβ₁ m (convexCombPair a b ha hb hab ω₁ ω₂) =
      a * activeValue P hP B hβ₀ hβ₁ m ω₁ + b * activeValue P hP B hβ₀ hβ₁ m ω₂ := by
  rw [activeValue_def, activeValue_def, activeValue_def, immediateReward_convexCombPair]
  simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Passive-action value $V_{\beta, m}(\omega; u = 0)$ is convex in the belief vector $\omega$. -/
lemma passiveValue_convex_belief (m : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ω₁ ω₂ : StdSimplex ℝ (Fin K)) :
    passiveValue P hP B hβ₀ hβ₁ m (convexCombPair a b ha hb hab ω₁ ω₂) ≤
      a * passiveValue P hP B hβ₀ hβ₁ m ω₁ + b * passiveValue P hP B hβ₀ hβ₁ m ω₂ := by
  rw [passiveValue_def, passiveValue_def, passiveValue_def, beliefUpdate_convexCombPair]
  have hV := valueFn_convex_belief P hP B hβ₀ hβ₁ m ha hb hab (beliefUpdate P hP ω₁)
    (beliefUpdate P hP ω₂)
  have hβV := mul_le_mul_of_nonneg_left hV hβ₀.le
  have hm : m = a * m + b * m := by rw [← add_mul, hab, one_mul]
  linarith

/-- The decision gap $g_{\beta, m}(\omega)$ is convex on `StdSimplex ℝ (Fin K)`. -/
lemma gapFn_convex_belief (m : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ω₁ ω₂ : StdSimplex ℝ (Fin K)) :
    gapFn P hP B hβ₀ hβ₁ m (convexCombPair a b ha hb hab ω₁ ω₂) ≤
      a * gapFn P hP B hβ₀ hβ₁ m ω₁ + b * gapFn P hP B hβ₀ hβ₁ m ω₂ := by
  rw [gapFn_def, gapFn_def, gapFn_def, activeValue_convexCombPair]
  linarith [passiveValue_convex_belief P hP B hβ₀ hβ₁ m ha hb hab ω₁ ω₂]

/-- By Jensen's inequality on `valueFn`, the passive-minus-active gap is bounded above by the
myopic subsidy-minus-reward gap $m - r(\omega)$. -/
lemma gapFn_le_sub_immediateReward (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    gapFn P hP B hβ₀ hβ₁ m ω ≤ m - immediateReward B ω := by
  have hf := valueFn_convexOn_weights P hP B hβ₀ hβ₁ m
  have hjensen := hf.map_sum_le (t := Finset.univ) (w := fun i : Fin K ↦ ω.weights i)
    (p := fun i : Fin K ↦ ((rowBelief P hP i).weights : Fin K → ℝ))
    (fun i _ ↦ ω.weights_nonneg i) ω.total_of_fintype (fun i _ ↦ ⟨rowBelief P hP i, rfl⟩)
  have hsum_eq : ∑ i : Fin K, ω.weights i • ((rowBelief P hP i).weights : Fin K → ℝ) =
      ((beliefUpdate P hP ω).weights : Fin K → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, beliefUpdate_weights, rowBelief_weights]
  have hf_apply : ∀ x : StdSimplex ℝ (Fin K),
      (if hx : (∀ i, 0 ≤ x.weights i) ∧ ∑ i, x.weights i = 1 then
        valueFn P hP B hβ₀ hβ₁ m (mkBelief (x.weights : Fin K → ℝ) hx.1 hx.2)
      else 0) = valueFn P hP B hβ₀ hβ₁ m x := fun x ↦ by
    have hx : (∀ i, 0 ≤ x.weights i) ∧ ∑ i, x.weights i = 1 :=
      ⟨x.weights_nonneg, x.total_of_fintype⟩
    rw [dite_eq_left hx]
    congr 1; ext i; rfl
  rw [hsum_eq, hf_apply] at hjensen
  simp_rw [smul_eq_mul, hf_apply] at hjensen
  rw [gapFn_def, passiveValue_def, activeValue_def]
  linarith [mul_le_mul_of_nonneg_left hjensen hβ₀.le]

/-- **Lemma 2 (Step 2):** The active set $A(m)$ is open in `StdSimplex ℝ (Fin K)`. -/
theorem activeSet_isOpen (m : ℝ) : IsOpen (activeSet P hP B hβ₀ hβ₁ m) :=
  isOpen_lt (continuous_passiveValue P hP B hβ₀ hβ₁ m) (continuous_activeValue P hP B hβ₀ hβ₁ m)

/-- **Lemma 2 (Step 1):** The active set $A(m)$ is convex on `StdSimplex ℝ (Fin K)`. -/
theorem activeSet_convex (m : ℝ) {ω₁ ω₂ : StdSimplex ℝ (Fin K)}
    (h₁ : ω₁ ∈ activeSet P hP B hβ₀ hβ₁ m) (h₂ : ω₂ ∈ activeSet P hP B hβ₀ hβ₁ m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    convexCombPair a b ha hb hab ω₁ ω₂ ∈ activeSet P hP B hβ₀ hβ₁ m := by
  rw [mem_activeSet_iff_gapFn_neg] at h₁ h₂ ⊢
  have hconv := gapFn_convex_belief P hP B hβ₀ hβ₁ m ha hb hab ω₁ ω₂
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · have h1' := mul_neg_of_pos_of_neg ha_pos h₁
    have h2' := mul_nonpos_of_nonneg_of_nonpos hb h₂.le
    linarith

/-- Whenever $A(m)$ is nonempty, it is path-connected (hence connected). -/
theorem activeSet_isPathConnected (m : ℝ) (hne : (activeSet P hP B hβ₀ hβ₁ m).Nonempty) :
    IsPathConnected (activeSet P hP B hβ₀ hβ₁ m) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨x₀, hx₀, fun y hy ↦ ⟨{
    toContinuousMap := ⟨fun t ↦ convexCombPair (R := ℝ) (unitInterval.symm t) t
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x₀ y,
      StdSimplex.continuous_convexCombPair x₀ y⟩
    source' := by simp
    target' := by simp }, fun t ↦ activeSet_convex P hP B hβ₀ hβ₁ m hx₀ hy _ _ _⟩⟩

/-- The passive set $P(m)$ is closed in `StdSimplex ℝ (Fin K)`. -/
theorem passiveSet_isClosed (m : ℝ) : IsClosed (passiveSet P hP B hβ₀ hβ₁ m) :=
  isClosed_le (continuous_activeValue P hP B hβ₀ hβ₁ m) (continuous_passiveValue P hP B hβ₀ hβ₁ m)

/-- The passive set $P(m)$ is compact. -/
theorem passiveSet_isCompact (m : ℝ) : IsCompact (passiveSet P hP B hβ₀ hβ₁ m) :=
  (passiveSet_isClosed P hP B hβ₀ hβ₁ m).isCompact

/-- **Lemma 2 (Step 3, closedness):** The decision boundary $C(m)$ is closed. -/
theorem decisionBoundary_isClosed (m : ℝ) : IsClosed (decisionBoundary P hP B hβ₀ hβ₁ m) :=
  isClosed_eq (continuous_activeValue P hP B hβ₀ hβ₁ m) (continuous_passiveValue P hP B hβ₀ hβ₁ m)

/-- **Lemma 2 (Step 3, compactness):** The decision boundary $C(m)$ is compact. -/
theorem decisionBoundary_isCompact (m : ℝ) : IsCompact (decisionBoundary P hP B hβ₀ hβ₁ m) :=
  (decisionBoundary_isClosed P hP B hβ₀ hβ₁ m).isCompact

/-- $A(m)$ and $P(m)$ are disjoint. -/
theorem activeSet_disjoint_passiveSet (m : ℝ) :
    Disjoint (activeSet P hP B hβ₀ hβ₁ m) (passiveSet P hP B hβ₀ hβ₁ m) := by
  rw [activeSet_eq_compl_passiveSet]; exact disjoint_compl_left

lemma activeSet_inter_passiveSet (m : ℝ) :
    activeSet P hP B hβ₀ hβ₁ m ∩ passiveSet P hP B hβ₀ hβ₁ m = ∅ :=
  (activeSet_disjoint_passiveSet P hP B hβ₀ hβ₁ m).inter_eq

/-- $A(m) \cup P(m)$ covers the entire belief simplex. -/
theorem activeSet_union_passiveSet (m : ℝ) :
    activeSet P hP B hβ₀ hβ₁ m ∪ passiveSet P hP B hβ₀ hβ₁ m = Set.univ := by
  rw [activeSet_eq_compl_passiveSet]; exact Set.compl_union_self _

/-- Whenever $A(m)$ is nonempty, $C(m) = \overline{A(m)} \setminus A(m)$. -/
theorem decisionBoundary_eq_closure_diff_activeSet (m : ℝ)
    (hne : (activeSet P hP B hβ₀ hβ₁ m).Nonempty) :
    decisionBoundary P hP B hβ₀ hβ₁ m =
      closure (activeSet P hP B hβ₀ hβ₁ m) \ activeSet P hP B hβ₀ hβ₁ m := by
  ext x
  constructor
  · intro hx
    rw [mem_decisionBoundary_iff_gapFn_eq_zero] at hx
    refine ⟨?_, by rw [mem_activeSet_iff_gapFn_neg, hx]; exact lt_irrefl 0⟩
    obtain ⟨y, hy⟩ := hne
    rw [mem_activeSet_iff_gapFn_neg] at hy
    let γ : unitInterval → StdSimplex ℝ (Fin K) := fun t ↦
      convexCombPair (R := ℝ) (unitInterval.symm t) t
        (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x y
    let seq : ℕ → unitInterval := fun n ↦
      ⟨((n : ℝ) + 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
    have hseq : Filter.Tendsto seq Filter.atTop (nhds (0 : unitInterval)) := by
      rw [tendsto_subtype_rng]
      simpa [seq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hγ_tend : Filter.Tendsto (γ ∘ seq) Filter.atTop (nhds x) := by
      have hcont : Continuous γ := StdSimplex.continuous_convexCombPair x y
      have h0 : γ 0 = x := by simp [γ]
      have hcomp := (hcont.tendsto 0).comp hseq
      rwa [h0] at hcomp
    refine mem_closure_of_tendsto hγ_tend (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Function.comp_apply, mem_activeSet_iff_gapFn_neg]
    have hconv := gapFn_convex_belief P hP B hβ₀ hβ₁ m
      (unitInterval.nonneg (unitInterval.symm (seq n)))
      (unitInterval.nonneg (seq n)) (by simp) x y
    rw [hx, mul_zero, zero_add] at hconv
    have hpos : (0 : ℝ) < (seq n : ℝ) := by change (0 : ℝ) < ((n : ℝ) + 1)⁻¹; positivity
    exact lt_of_le_of_lt hconv (mul_neg_of_pos_of_neg hpos hy)
  · rintro ⟨hx_cl, hx_nact⟩
    rw [mem_decisionBoundary_iff_gapFn_eq_zero]
    rw [mem_activeSet_iff_gapFn_neg, not_lt] at hx_nact
    have hsub : activeSet P hP B hβ₀ hβ₁ m ⊆ {ω | gapFn P hP B hβ₀ hβ₁ m ω ≤ 0} :=
      fun _ h ↦ (mem_activeSet_iff_gapFn_neg.mp h).le
    have hcl : IsClosed {ω | gapFn P hP B hβ₀ hβ₁ m ω ≤ 0} :=
      isClosed_le (continuous_gapFn P hP B hβ₀ hβ₁ m) continuous_const
    exact le_antisymm (closure_minimal hsub hcl hx_cl) hx_nact

/-- Whenever $A(m)$ is nonempty, $C(m)$ coincides with the topological frontier $\partial A(m)$. -/
theorem decisionBoundary_eq_frontier_activeSet (m : ℝ)
    (hne : (activeSet P hP B hβ₀ hβ₁ m).Nonempty) :
    decisionBoundary P hP B hβ₀ hβ₁ m = frontier (activeSet P hP B hβ₀ hβ₁ m) := by
  rw [decisionBoundary_eq_closure_diff_activeSet P hP B hβ₀ hβ₁ m hne, frontier,
    (activeSet_isOpen P hP B hβ₀ hβ₁ m).interior_eq]

/-- **Lemma 2 (Step 5):** Whenever $A(m)$ is nonempty, the decision boundary $C(m)$ has empty
interior (it cannot bulge into a full-dimensional subset of the belief simplex). -/
theorem interior_decisionBoundary_eq_empty (m : ℝ)
    (hne : (activeSet P hP B hβ₀ hβ₁ m).Nonempty) :
    interior (decisionBoundary P hP B hβ₀ hβ₁ m) = ∅ := by
  rw [decisionBoundary_eq_frontier_activeSet P hP B hβ₀ hβ₁ m hne, ← frontier_compl]
  exact interior_frontier (activeSet_isOpen P hP B hβ₀ hβ₁ m).isClosed_compl

lemma activeSet_nonempty_of_lt_reward {m : ℝ} {i₁ : Fin K} (h₁ : m < B i₁) :
    (activeSet P hP B hβ₀ hβ₁ m).Nonempty :=
  ⟨StdSimplex.single i₁, single_mem_activeSet_iff.mpr h₁⟩

/-- Clamped affine segment $[x, y]$ parameterized by $t \in \mathbb{R}$ via `Set.projIcc 0 1`. -/
noncomputable def simplexSeg (x y : StdSimplex ℝ (Fin K)) (t : ℝ) : StdSimplex ℝ (Fin K) :=
  let u : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one t
  convexCombPair (R := ℝ) (unitInterval.symm u) u
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x y

lemma continuous_simplexSeg (x y : StdSimplex ℝ (Fin K)) : Continuous (simplexSeg x y) :=
  (StdSimplex.continuous_convexCombPair x y).comp continuous_projIcc

lemma simplexSeg_zero (x y : StdSimplex ℝ (Fin K)) : simplexSeg x y 0 = x := by
  simp [simplexSeg]

lemma simplexSeg_one (x y : StdSimplex ℝ (Fin K)) : simplexSeg x y 1 = y := by
  simp [simplexSeg]

lemma simplexSeg_of_mem_Icc (x y : StdSimplex ℝ (Fin K)) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    simplexSeg x y t =
      convexCombPair (1 - t) t (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t) x y := by
  ext i
  simp only [simplexSeg, StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq,
    Set.coe_projIcc, min_eq_right ht₁, max_eq_right ht₀]

/-- Whenever some state has $B_{i_0} \le m$ and another has $m < B_{i_1}$, the decision boundary
$C(m)$ is nonempty (by the intermediate value theorem along the edge $[e_{i_1}, e_{i_0}]$). -/
theorem decisionBoundary_nonempty_of_between_rewards {m : ℝ} {i₀ i₁ : Fin K}
    (h₀ : B i₀ ≤ m) (h₁ : m < B i₁) :
    (decisionBoundary P hP B hβ₀ hβ₁ m).Nonempty := by
  let x := StdSimplex.single (R := ℝ) i₁
  let y := StdSimplex.single (R := ℝ) i₀
  have hcont : ContinuousOn (fun t ↦ gapFn P hP B hβ₀ hβ₁ m (simplexSeg x y t)) (Set.Icc 0 1) :=
    ((continuous_gapFn P hP B hβ₀ hβ₁ m).comp (continuous_simplexSeg x y)).continuousOn
  have hf0 : gapFn P hP B hβ₀ hβ₁ m (simplexSeg x y 0) ≤ 0 := by
    rw [simplexSeg_zero, gapFn_single]; linarith
  have hf1 : 0 ≤ gapFn P hP B hβ₀ hβ₁ m (simplexSeg x y 1) := by
    rw [simplexSeg_one, gapFn_single]; linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hcont ⟨hf0, hf1⟩
  exact ⟨simplexSeg x y t, mem_decisionBoundary_iff_gapFn_eq_zero.mpr ht⟩

end GapAndUnconditional

section RadialHomeomorphism

variable {K : ℕ}

private lemma stdSimplex_contractibleSpace (M : Type*) [Finite M] [Nonempty M] :
    ContractibleSpace (StdSimplex ℝ M) := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  let x₀ : StdSimplex ℝ M := StdSimplex.single m₀
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨x₀, ⟨{
    toFun := fun p ↦ convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 x₀
    continuous_toFun := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous_iff]
      refine continuous_pi fun i ↦ ?_
      simp only [Function.comp_apply, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
      fun_prop
    map_zero_left := fun ω ↦ by simp
    map_one_left := fun ω ↦ by simp }⟩⟩

private lemma nonempty_ne_of_two_le (hK : 2 ≤ K) (k : Fin K) : Nonempty {i : Fin K // i ≠ k} := by
  by_cases h0 : k.val = 0
  · refine ⟨⟨⟨1, by omega⟩, fun heq ↦ ?_⟩⟩
    have := congrArg Fin.val heq
    dsimp at this; omega
  · refine ⟨⟨⟨0, by omega⟩, fun heq ↦ ?_⟩⟩
    have := congrArg Fin.val heq
    dsimp at this; omega

/-- The facet of `StdSimplex ℝ (Fin K)` opposite vertex `k`, consisting of beliefs with
$\omega_k = 0$. -/
def oppositeFace (k : Fin K) : Set (StdSimplex ℝ (Fin K)) :=
  {ω | ω.weights k = 0}

@[simp]
lemma mem_oppositeFace_iff {k : Fin K} {ω : StdSimplex ℝ (Fin K)} :
    ω ∈ oppositeFace k ↔ ω.weights k = 0 := Iff.rfl

lemma oppositeFace_isClosed (k : Fin K) : IsClosed (oppositeFace k) :=
  isClosed_eq (StdSimplex.continuous_weights_apply ℝ k) continuous_const

lemma oppositeFace_isCompact (k : Fin K) : IsCompact (oppositeFace k) :=
  (oppositeFace_isClosed k).isCompact

/-- The facet `oppositeFace k` is canonically homeomorphic to the $(K-2)$-simplex
`StdSimplex ℝ {i : Fin K // i ≠ k}`. -/
noncomputable def oppositeFaceHomeomorph (k : Fin K) :
    oppositeFace k ≃ₜ StdSimplex ℝ {i : Fin K // i ≠ k} := by
  let f : oppositeFace k → StdSimplex ℝ {i : Fin K // i ≠ k} := fun ω ↦
    { weights := Finsupp.equivFunOnFinite.symm fun i ↦ ω.1.weights i.1
      nonneg := fun i ↦ by simp
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        have hsum :
            ∑ i : {i : Fin K // i ≠ k}, ω.1.weights i.1 =
              ∑ i ∈ Finset.univ.erase k, ω.1.weights i := by
          refine Finset.sum_nbij (fun i ↦ i.1)
            (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        have hadd := Finset.add_sum_erase Finset.univ (fun i : Fin K ↦ ω.1.weights i)
          (Finset.mem_univ k)
        have hwk : ω.1.weights k = 0 := ω.2
        have htot : ∑ i : Fin K, ω.1.weights i = 1 := ω.1.total_of_fintype
        have herase : ∑ i ∈ Finset.univ.erase k, ω.1.weights i = 1 := by linarith
        simpa [hsum] using herase }
  let g : StdSimplex ℝ {i : Fin K // i ≠ k} → oppositeFace k := fun u ↦
    ⟨u.map Subtype.val, by
      change (u.map Subtype.val).weights k = 0
      simpa using Finsupp.mapDomain_of_notMem_range u.weights k (by simp)⟩
  refine ⟨⟨f, g, fun ω ↦ ?_, fun u ↦ ?_⟩, ?_, ?_⟩
  · apply Subtype.ext
    ext j
    by_cases hj : j = k
    · rw [hj]
      change (Finsupp.mapDomain Subtype.val (f ω).weights) k = ω.1.weights k
      rw [Finsupp.mapDomain_of_notMem_range _ k (by simp)]
      exact ω.2.symm
    · change (Finsupp.mapDomain Subtype.val (f ω).weights)
        (Subtype.val (⟨j, hj⟩ : {i : Fin K // i ≠ k})) = ω.1.weights j
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      simp [f]
  · ext ⟨j, hj⟩
    change (Finsupp.mapDomain Subtype.val u.weights)
      (Subtype.val (⟨j, hj⟩ : {i : Fin K // i ≠ k})) = u.weights ⟨j, hj⟩
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ {i : Fin K // i ≠ k}).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    change Continuous fun ω : oppositeFace k ↦ ω.1.weights i.1
    fun_prop
  · exact (StdSimplex.continuous_map ℝ Subtype.val).subtype_mk _

/-- Radial projection of a belief state $\omega \neq e_k$ from vertex $e_k$ onto the opposite
face $\{\omega : \omega_k = 0\}$. -/
noncomputable def radialProj (k : Fin K) (ω : StdSimplex ℝ (Fin K)) (h : ω.weights k < 1) :
    StdSimplex ℝ (Fin K) :=
  mkBelief (fun i ↦ if i = k then 0 else ω.weights i / (1 - ω.weights k))
    (fun i ↦ by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (ω.weights_nonneg i) (sub_pos.mpr h).le)
    (by
      have hpos : 0 < 1 - ω.weights k := sub_pos.mpr h
      have hsum :
          ∑ i : Fin K, (if i = k then (0 : ℝ) else ω.weights i / (1 - ω.weights k)) =
            (∑ i ∈ Finset.univ.erase k, ω.weights i) / (1 - ω.weights k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ite_eq_left rfl, zero_add,
          Finset.sum_div]
        exact Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1
      have htot := Finset.add_sum_erase Finset.univ (fun i : Fin K ↦ ω.weights i)
        (Finset.mem_univ k)
      rw [ω.total_of_fintype] at htot
      rw [hsum, show ∑ i ∈ Finset.univ.erase k, ω.weights i = 1 - ω.weights k by linarith,
        div_self hpos.ne'])

@[simp]
lemma radialProj_weights (k : Fin K) (ω : StdSimplex ℝ (Fin K)) (h : ω.weights k < 1) (i : Fin K) :
    (radialProj k ω h).weights i = if i = k then 0 else ω.weights i / (1 - ω.weights k) := rfl

lemma radialProj_mem_oppositeFace (k : Fin K) (ω : StdSimplex ℝ (Fin K)) (h : ω.weights k < 1) :
    radialProj k ω h ∈ oppositeFace k := by
  simp [mem_oppositeFace_iff]

lemma convexCombPair_single_radialProj (k : Fin K) (ω : StdSimplex ℝ (Fin K))
    (h : ω.weights k < 1) :
    convexCombPair (ω.weights k) (1 - ω.weights k) (ω.weights_nonneg k)
      (sub_pos.mpr h).le (add_sub_cancel _ _) (StdSimplex.single k) (radialProj k ω h) = ω := by
  have hne : 1 - ω.weights k ≠ 0 := (sub_pos.mpr h).ne'
  ext i
  simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, StdSimplex.weights_single, Finsupp.single_apply, radialProj_weights]
  by_cases hi : i = k
  · subst hi; simp
  · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi, mul_zero, zero_add, mul_div_cancel₀ _ hne]

lemma radialProj_convexCombPair_single {k : Fin K} {q : StdSimplex ℝ (Fin K)}
    (hq : q ∈ oppositeFace k) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    let x := convexCombPair (1 - t) t (sub_nonneg.mpr ht₁) ht₀.le (sub_add_cancel 1 t)
      (StdSimplex.single k) q
    ∃ hx : x.weights k < 1, radialProj k x hx = q := by
  intro x
  have hxk : x.weights k = 1 - t := by simp [x, StdSimplex.weights_convexCombPair, hq.out]
  refine ⟨by linarith, ?_⟩
  ext i
  by_cases hi : i = k
  · subst hi; simp [hq.out]
  · simp only [radialProj_weights, ite_eq_right hi, hxk, sub_sub_cancel]
    have hxi : x.weights i = t * q.weights i := by
      simp [x, StdSimplex.weights_convexCombPair, Ne.symm hi]
    rw [hxi, mul_div_cancel_left₀ _ ht₀.ne']

lemma radialProj_of_mem_oppositeFace {k : Fin K} {q : StdSimplex ℝ (Fin K)}
    (hq : q ∈ oppositeFace k) : radialProj k q (by rw [hq.out]; norm_num) = q := by
  ext i
  by_cases hi : i = k
  · subst hi; simp [hq.out]
  · simp [ite_eq_right hi, hq.out]

lemma weights_lt_one_of_ne_single {k : Fin K} {ω : StdSimplex ℝ (Fin K)}
    (hne : ω ≠ StdSimplex.single k) : ω.weights k < 1 := by
  refine lt_of_le_of_ne (ω.weights_apply_le_one k) fun heq ↦ hne ?_
  have hrest : ∑ i ∈ Finset.univ.erase k, ω.weights i = 0 := by
    have hadd := Finset.add_sum_erase Finset.univ (fun i : Fin K ↦ ω.weights i) (Finset.mem_univ k)
    linarith [ω.total_of_fintype]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ω.weights_nonneg i).mp hrest
  ext i
  by_cases hi : i = k
  · subst hi; simp [heq]
  · simp [Ne.symm hi, hzero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]

lemma continuous_radialProj_on {X : Type*} [TopologicalSpace X] (k : Fin K)
    {f : X → StdSimplex ℝ (Fin K)} (hf : Continuous f) (hlt : ∀ x, (f x).weights k < 1) :
    Continuous (fun x ↦ radialProj k (f x) (hlt x)) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).continuous_iff]
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x ↦ if i = k then (0 : ℝ) else (f x).weights i / (1 - (f x).weights k)
  by_cases hi : i = k
  · simp only [ite_eq_left hi]; exact continuous_const
  · simp only [ite_eq_right hi]
    exact ((StdSimplex.continuous_weights_apply ℝ i).comp hf).div
      (continuous_const.sub ((StdSimplex.continuous_weights_apply ℝ k).comp hf))
      fun x ↦ (sub_pos.mpr (hlt x)).ne'

variable (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
  (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)

lemma gapFn_neg_of_lt_of_left_neg (m : ℝ) {x y : StdSimplex ℝ (Fin K)}
    (hx : gapFn P hP B hβ₀ hβ₁ m x < 0) {s t : ℝ} (hs₀ : 0 ≤ s) (hst : s < t) (ht₁ : t ≤ 1)
    (hgt : gapFn P hP B hβ₀ hβ₁ m
      (convexCombPair (1 - t) t (sub_nonneg.mpr ht₁) (hs₀.trans hst.le) (sub_add_cancel 1 t) x y) ≤
      0) :
    gapFn P hP B hβ₀ hβ₁ m
      (convexCombPair (1 - s) s (sub_nonneg.mpr (hst.le.trans ht₁)) hs₀ (sub_add_cancel 1 s) x y) <
      0 := by
  have ht_pos : 0 < t := lt_of_le_of_lt hs₀ hst
  let μ : ℝ := s / t
  have hμ₀ : 0 ≤ μ := div_nonneg hs₀ ht_pos.le
  have hμ₁ : μ < 1 := (div_lt_one ht_pos).mpr hst
  let zt := convexCombPair (1 - t) t (sub_nonneg.mpr ht₁) ht_pos.le (sub_add_cancel 1 t) x y
  have heq : convexCombPair (1 - s) s (sub_nonneg.mpr (hst.le.trans ht₁)) hs₀ (sub_add_cancel 1 s)
      x y = convexCombPair (1 - μ) μ (sub_pos.mpr hμ₁).le hμ₀ (sub_add_cancel 1 μ) x zt := by
    ext i
    simp only [zt, μ, StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ht_pos.ne']; ring
  rw [heq]
  have hconv := gapFn_convex_belief P hP B hβ₀ hβ₁ m (sub_pos.mpr hμ₁).le hμ₀
    (sub_add_cancel 1 μ) x zt
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hμ₁) hx, mul_nonpos_of_nonneg_of_nonpos hμ₀ hgt]

lemma gapFn_neg_of_lt_of_right_neg (m : ℝ) {x y : StdSimplex ℝ (Fin K)}
    (hy : gapFn P hP B hβ₀ hβ₁ m y < 0) {s t : ℝ} (hs₀ : 0 ≤ s) (hst : s < t) (ht₁ : t ≤ 1)
    (hgs : gapFn P hP B hβ₀ hβ₁ m
      (convexCombPair (1 - s) s (sub_nonneg.mpr (hst.le.trans ht₁)) hs₀ (sub_add_cancel 1 s) x y) ≤
      0) :
    gapFn P hP B hβ₀ hβ₁ m
      (convexCombPair (1 - t) t (sub_nonneg.mpr ht₁) (hs₀.trans hst.le) (sub_add_cancel 1 t) x y) <
      0 := by
  have h1s : 0 < 1 - s := by linarith
  let a₁ : ℝ := (1 - t) / (1 - s)
  let b₁ : ℝ := (t - s) / (1 - s)
  have ha₀ : 0 ≤ a₁ := div_nonneg (sub_nonneg.mpr ht₁) h1s.le
  have hb_pos : 0 < b₁ := div_pos (sub_pos.mpr hst) h1s
  have hsum : a₁ + b₁ = 1 := by dsimp only [a₁, b₁]; field_simp [h1s.ne']; ring
  let zs := convexCombPair (1 - s) s (sub_nonneg.mpr (hst.le.trans ht₁)) hs₀ (sub_add_cancel 1 s)
    x y
  have heq : convexCombPair (1 - t) t (sub_nonneg.mpr ht₁) (hs₀.trans hst.le) (sub_add_cancel 1 t)
      x y = convexCombPair a₁ b₁ ha₀ hb_pos.le hsum zs y := by
    ext i
    simp only [zs, a₁, b₁, StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [h1s.ne']; ring
  rw [heq]
  have hconv := gapFn_convex_belief P hP B hβ₀ hβ₁ m ha₀ hb_pos.le hsum zs y
  linarith [mul_nonpos_of_nonneg_of_nonpos ha₀ hgs, mul_neg_of_pos_of_neg hb_pos hy]

/-- Shared radial-projection homeomorphism builder from a vertex `k` to a target subset
`T ⊆ oppositeFace k`. -/
noncomputable def radialBoundaryHomeo (m : ℝ) (k : Fin K) (T : Set (StdSimplex ℝ (Fin K)))
    (hT_face : T ⊆ oppositeFace k)
    (hlt : ∀ c : decisionBoundary P hP B hβ₀ hβ₁ m, c.1.weights k < 1)
    (hmem : ∀ c : decisionBoundary P hP B hβ₀ hβ₁ m, radialProj k c.1 (hlt c) ∈ T)
    (huniq : ∀ q ∈ T, ∀ {t₁ t₂ : ℝ} (h₁₀ : 0 ≤ t₁) (h₁₁ : t₁ ≤ 1) (h₂₀ : 0 ≤ t₂) (h₂₁ : t₂ ≤ 1),
      gapFn P hP B hβ₀ hβ₁ m
        (convexCombPair (1 - t₁) t₁ (sub_nonneg.mpr h₁₁) h₁₀ (sub_add_cancel 1 t₁)
          (StdSimplex.single k) q) = 0 →
      gapFn P hP B hβ₀ hβ₁ m
        (convexCombPair (1 - t₂) t₂ (sub_nonneg.mpr h₂₁) h₂₀ (sub_add_cancel 1 t₂)
          (StdSimplex.single k) q) = 0 → t₁ = t₂)
    (hex : ∀ q ∈ T, ∃ t : ℝ, ∃ ht₀ : 0 < t, ∃ ht₁ : t ≤ 1,
      gapFn P hP B hβ₀ hβ₁ m
        (convexCombPair (1 - t) t (sub_nonneg.mpr ht₁) ht₀.le (sub_add_cancel 1 t)
          (StdSimplex.single k) q) = 0) :
    decisionBoundary P hP B hβ₀ hβ₁ m ≃ₜ {q : StdSimplex ℝ (Fin K) // q ∈ T} := by
  have : CompactSpace (decisionBoundary P hP B hβ₀ hβ₁ m) :=
    isCompact_iff_compactSpace.mp (decisionBoundary_isCompact P hP B hβ₀ hβ₁ m)
  have : T2Space (StdSimplex ℝ (Fin K)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).t2Space
  let toFun : decisionBoundary P hP B hβ₀ hβ₁ m → {q : StdSimplex ℝ (Fin K) // q ∈ T} :=
    fun c ↦ ⟨radialProj k c.1 (hlt c), hmem c⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro c₁ c₂ hEq
      have hq : radialProj k c₁.1 (hlt c₁) = radialProj k c₂.1 (hlt c₂) :=
        congrArg Subtype.val hEq
      let q := radialProj k c₁.1 (hlt c₁)
      let t₁ := 1 - c₁.1.weights k
      let t₂ := 1 - c₂.1.weights k
      have ht₁₀ : 0 ≤ t₁ := (sub_pos.mpr (hlt c₁)).le
      have ht₂₀ : 0 ≤ t₂ := (sub_pos.mpr (hlt c₂)).le
      have ht₁₁ : t₁ ≤ 1 := sub_le_self 1 (c₁.1.weights_nonneg k)
      have ht₂₁ : t₂ ≤ 1 := sub_le_self 1 (c₂.1.weights_nonneg k)
      have hc₁ : convexCombPair (1 - t₁) t₁ (sub_nonneg.mpr ht₁₁) ht₁₀ (sub_add_cancel 1 t₁)
          (StdSimplex.single k) q = c₁.1 := by
        convert convexCombPair_single_radialProj k c₁.1 (hlt c₁) using 2; simp [t₁]
      have hc₂ : convexCombPair (1 - t₂) t₂ (sub_nonneg.mpr ht₂₁) ht₂₀ (sub_add_cancel 1 t₂)
          (StdSimplex.single k) q = c₂.1 := by
        rw [show q = radialProj k c₂.1 (hlt c₂) from hq]
        convert convexCombPair_single_radialProj k c₂.1 (hlt c₂) using 2; simp [t₂]
      have ht_eq := huniq q (hmem c₁) ht₁₀ ht₁₁ ht₂₀ ht₂₁
        (by rw [hc₁]; exact mem_decisionBoundary_iff_gapFn_eq_zero.mp c₁.2)
        (by rw [hc₂]; exact mem_decisionBoundary_iff_gapFn_eq_zero.mp c₂.2)
      apply Subtype.ext; rw [← hc₁, ← hc₂]; simp [ht_eq]
    · intro ⟨q, hqT⟩
      obtain ⟨t, ht₀, ht₁, hroot⟩ := hex q hqT
      let c := convexCombPair (1 - t) t (sub_nonneg.mpr ht₁) ht₀.le (sub_add_cancel 1 t)
        (StdSimplex.single k) q
      obtain ⟨hx, hproj⟩ := radialProj_convexCombPair_single (hT_face hqT) ht₀ ht₁
      refine ⟨⟨c, mem_decisionBoundary_iff_gapFn_eq_zero.mpr hroot⟩, Subtype.ext ?_⟩
      exact hproj
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun hbij)
    ((continuous_radialProj_on k continuous_subtype_val hlt).subtype_mk _)

/-- **General radial homeomorphism (Part 2.1):** For any active vertex $e_k$ ($m < B_k$), radial
projection from $e_k$ yields a homeomorphism from the decision boundary $C(m)$ onto the passive
subset of the opposite face, $P(m) \cap \{\omega : \omega_k = 0\}$. -/
noncomputable def decisionBoundaryHomeoPassiveOppositeFace {m : ℝ} {k : Fin K} (hk : m < B k) :
    decisionBoundary P hP B hβ₀ hβ₁ m ≃ₜ
      {q : StdSimplex ℝ (Fin K) // q ∈ passiveSet P hP B hβ₀ hβ₁ m ∩ oppositeFace k} := by
  have hgk : gapFn P hP B hβ₀ hβ₁ m (StdSimplex.single k) < 0 := by rw [gapFn_single]; linarith
  have hlt : ∀ c : decisionBoundary P hP B hβ₀ hβ₁ m, c.1.weights k < 1 := fun c ↦
    weights_lt_one_of_ne_single fun heq ↦ by
      have hc0 := mem_decisionBoundary_iff_gapFn_eq_zero.mp c.2
      rw [heq] at hc0; linarith
  refine radialBoundaryHomeo P hP B hβ₀ hβ₁ m k _ Set.inter_subset_right hlt
    (fun c ↦ ⟨?_, radialProj_mem_oppositeFace k c.1 (hlt c)⟩)
    (fun q _ t₁ t₂ h₁₀ h₁₁ h₂₀ h₂₁ h10 h20 ↦ ?_) (fun q ⟨hq_pass, _⟩ ↦ ?_)
  · rw [mem_passiveSet_iff_gapFn_nonneg]
    have hconv := gapFn_convex_belief P hP B hβ₀ hβ₁ m (c.1.weights_nonneg k)
      (sub_pos.mpr (hlt c)).le (add_sub_cancel _ _) (StdSimplex.single k)
      (radialProj k c.1 (hlt c))
    rw [convexCombPair_single_radialProj, mem_decisionBoundary_iff_gapFn_eq_zero.mp c.2] at hconv
    have h1 := mul_nonpos_of_nonneg_of_nonpos (c.1.weights_nonneg k) hgk.le
    exact nonneg_of_mul_nonneg_right (by linarith) (sub_pos.mpr (hlt c))
  · rcases lt_trichotomy t₁ t₂ with hlt' | heq | hgt'
    · exfalso; linarith [gapFn_neg_of_lt_of_left_neg P hP B hβ₀ hβ₁ m hgk h₁₀ hlt' h₂₁ h20.le]
    · exact heq
    · exfalso; linarith [gapFn_neg_of_lt_of_left_neg P hP B hβ₀ hβ₁ m hgk h₂₀ hgt' h₁₁ h10.le]
  · have hcont : ContinuousOn
        (fun t ↦ gapFn P hP B hβ₀ hβ₁ m (simplexSeg (StdSimplex.single k) q t)) (Set.Icc 0 1) :=
      ((continuous_gapFn P hP B hβ₀ hβ₁ m).comp (continuous_simplexSeg _ _)).continuousOn
    have hf0 : gapFn P hP B hβ₀ hβ₁ m (simplexSeg (StdSimplex.single k) q 0) ≤ 0 := by
      rw [simplexSeg_zero]; exact hgk.le
    have hf1 : 0 ≤ gapFn P hP B hβ₀ hβ₁ m (simplexSeg (StdSimplex.single k) q 1) := by
      rw [simplexSeg_one]; exact mem_passiveSet_iff_gapFn_nonneg.mp hq_pass
    obtain ⟨t, ⟨ht₀, ht₁⟩, ht_root⟩ := intermediate_value_Icc zero_le_one hcont ⟨hf0, hf1⟩
    dsimp only at ht_root
    have ht_pos : 0 < t := lt_of_le_of_ne ht₀ fun h0 ↦ by
      rw [← h0, simplexSeg_zero] at ht_root; linarith
    rw [simplexSeg_of_mem_Icc _ _ ht₀ ht₁] at ht_root
    exact ⟨t, ht_pos, ht₁, ht_root⟩

/-- **Regime A (single passive vertex):** If $m < B_i$ for every $i \neq i_0$, the entire face
opposite vertex $e_{i_0}$ lies in the active set $A(m)$. -/
theorem oppositeFace_subset_activeSet_of_single_passive {m : ℝ} {i₀ : Fin K}
    (hother : ∀ i ≠ i₀, m < B i) :
    oppositeFace i₀ ⊆ activeSet P hP B hβ₀ hβ₁ m := by
  intro q hq
  rw [mem_activeSet_iff_gapFn_neg]
  have hle := gapFn_le_sub_immediateReward P hP B hβ₀ hβ₁ m q
  have hex : ∃ j : Fin K, 0 < q.weights j := by
    by_contra h
    push Not at h
    have hsum : ∑ i : Fin K, q.weights i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (q.weights_nonneg i)
    linarith [q.total_of_fintype]
  obtain ⟨j, hj⟩ := hex
  have hjne : j ≠ i₀ := fun heq ↦ by rw [heq, hq.out] at hj; exact lt_irrefl 0 hj
  have hrew : m < immediateReward B q := by
    calc
      m = ∑ i : Fin K, q.weights i * m := by rw [← Finset.sum_mul, q.total_of_fintype, one_mul]
      _ < ∑ i : Fin K, q.weights i * B i := by
            refine Finset.sum_lt_sum (fun i _ ↦ ?_)
              ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hother j hjne) hj⟩
            by_cases hi : i = i₀
            · subst hi; simp [hq.out]
            · exact mul_le_mul_of_nonneg_left (hother i hi).le (q.weights_nonneg i)
      _ = immediateReward B q := rfl
  linarith

/-- **Repaired Lemma 2 — Regime A (single passive vertex):** When $B_{i_0} < m$ and
$m < B_i$ for all $i \neq i_0$, radial projection from $e_{i_0}$ gives a homeomorphism from
$C(m)$ onto the $(K-2)$-simplex `StdSimplex ℝ {i : Fin K // i ≠ i₀}`. -/
noncomputable def decisionBoundaryHomeoSimplexOfSinglePassive {m : ℝ} {i₀ : Fin K}
    (hi₀ : B i₀ < m) (hother : ∀ i ≠ i₀, m < B i) :
    decisionBoundary P hP B hβ₀ hβ₁ m ≃ₜ StdSimplex ℝ {i : Fin K // i ≠ i₀} := by
  have hgi₀ : 0 < gapFn P hP B hβ₀ hβ₁ m (StdSimplex.single i₀) := by rw [gapFn_single]; linarith
  have hface_act := oppositeFace_subset_activeSet_of_single_passive P hP B hβ₀ hβ₁ hother
  have hlt : ∀ c : decisionBoundary P hP B hβ₀ hβ₁ m, c.1.weights i₀ < 1 := fun c ↦
    weights_lt_one_of_ne_single fun heq ↦ by
      have hc0 := mem_decisionBoundary_iff_gapFn_eq_zero.mp c.2
      rw [heq] at hc0; linarith
  refine (radialBoundaryHomeo P hP B hβ₀ hβ₁ m i₀ (oppositeFace i₀) Set.Subset.rfl hlt
    (fun c ↦ radialProj_mem_oppositeFace i₀ c.1 (hlt c))
    (fun q hq t₁ t₂ h₁₀ h₁₁ h₂₀ h₂₁ h10 h20 ↦ ?_) (fun q hq ↦ ?_)).trans
    (oppositeFaceHomeomorph i₀)
  · have hq_neg := mem_activeSet_iff_gapFn_neg.mp (hface_act hq)
    rcases lt_trichotomy t₁ t₂ with hlt' | heq | hgt'
    · exfalso; linarith [gapFn_neg_of_lt_of_right_neg P hP B hβ₀ hβ₁ m hq_neg h₁₀ hlt' h₂₁ h10.le]
    · exact heq
    · exfalso; linarith [gapFn_neg_of_lt_of_right_neg P hP B hβ₀ hβ₁ m hq_neg h₂₀ hgt' h₁₁ h20.le]
  · have hq_neg := mem_activeSet_iff_gapFn_neg.mp (hface_act hq)
    have hcont : ContinuousOn
        (fun t ↦ gapFn P hP B hβ₀ hβ₁ m (simplexSeg (StdSimplex.single i₀) q t)) (Set.Icc 0 1) :=
      ((continuous_gapFn P hP B hβ₀ hβ₁ m).comp (continuous_simplexSeg _ _)).continuousOn
    have hf1 : gapFn P hP B hβ₀ hβ₁ m (simplexSeg (StdSimplex.single i₀) q 1) ≤ 0 := by
      rw [simplexSeg_one]; exact hq_neg.le
    have hf0 : 0 ≤ gapFn P hP B hβ₀ hβ₁ m (simplexSeg (StdSimplex.single i₀) q 0) := by
      rw [simplexSeg_zero]; exact hgi₀.le
    obtain ⟨t, ⟨ht₀, ht₁⟩, ht_root⟩ := intermediate_value_Icc' zero_le_one hcont ⟨hf1, hf0⟩
    dsimp only at ht_root
    have ht_pos : 0 < t := lt_of_le_of_ne ht₀ fun h0 ↦ by
      rw [← h0, simplexSeg_zero] at ht_root; linarith
    rw [simplexSeg_of_mem_Icc _ _ ht₀ ht₁] at ht_root
    exact ⟨t, ht_pos, ht₁, ht_root⟩

/-- Under Regime A with $K \ge 2$, the decision boundary $C(m)$ is contractible. -/
theorem decisionBoundary_contractible_of_single_passive (hK : 2 ≤ K) {m : ℝ} {i₀ : Fin K}
    (hi₀ : B i₀ < m) (hother : ∀ i ≠ i₀, m < B i) :
    ContractibleSpace (decisionBoundary P hP B hβ₀ hβ₁ m) := by
  have : Nonempty {i : Fin K // i ≠ i₀} := nonempty_ne_of_two_le hK i₀
  have : ContractibleSpace (StdSimplex ℝ {i : Fin K // i ≠ i₀}) :=
    stdSimplex_contractibleSpace {i : Fin K // i ≠ i₀}
  exact (decisionBoundaryHomeoSimplexOfSinglePassive P hP B hβ₀ hβ₁ hi₀ hother).contractibleSpace

/-- Under Regime A with $K \ge 2$, the decision boundary $C(m)$ is simply connected. -/
theorem decisionBoundary_simplyConnected_of_single_passive (hK : 2 ≤ K) {m : ℝ} {i₀ : Fin K}
    (hi₀ : B i₀ < m) (hother : ∀ i ≠ i₀, m < B i) :
    IsSimplyConnected (decisionBoundary P hP B hβ₀ hβ₁ m) := by
  have := decisionBoundary_contractible_of_single_passive P hP B hβ₀ hβ₁ hK hi₀ hother
  exact SimplyConnectedSpace.ofContractible _

/-- Under Regime A with $K \ge 2$, the decision boundary $C(m)$ is path-connected. -/
theorem decisionBoundary_isPathConnected_of_single_passive (hK : 2 ≤ K) {m : ℝ} {i₀ : Fin K}
    (hi₀ : B i₀ < m) (hother : ∀ i ≠ i₀, m < B i) :
    IsPathConnected (decisionBoundary P hP B hβ₀ hβ₁ m) := by
  have := decisionBoundary_contractible_of_single_passive P hP B hβ₀ hβ₁ hK hi₀ hother
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- **Regime A (star-convexity of $P(m)$):** When $B_{i_0} \le m$ and $m < B_i$ for all
$i \neq i_0$, the passive set $P(m)$ is star-convex with respect to vertex $e_{i_0}$. -/
theorem passiveSet_starConvex_of_single_passive {m : ℝ} {i₀ : Fin K} (hi₀ : B i₀ ≤ m)
    (hother : ∀ i ≠ i₀, m < B i) {ω : StdSimplex ℝ (Fin K)}
    (hω : ω ∈ passiveSet P hP B hβ₀ hβ₁ m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    convexCombPair a b ha hb hab (StdSimplex.single i₀) ω ∈ passiveSet P hP B hβ₀ hβ₁ m := by
  by_cases heq : ω = StdSimplex.single i₀
  · subst heq
    have hself : convexCombPair a b ha hb hab (StdSimplex.single (R := ℝ) i₀)
        (StdSimplex.single i₀) = StdSimplex.single i₀ := by
      ext i
      simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, ← add_mul, hab, one_mul]
    rw [hself, single_mem_passiveSet_iff]; exact hi₀
  · have hlt := weights_lt_one_of_ne_single heq
    let q := radialProj i₀ ω hlt
    have hq_neg := mem_activeSet_iff_gapFn_neg.mp
      (oppositeFace_subset_activeSet_of_single_passive P hP B hβ₀ hβ₁ hother
        (radialProj_mem_oppositeFace i₀ ω hlt))
    let t := 1 - ω.weights i₀
    have ht_pos : 0 < t := sub_pos.mpr hlt
    have ht₁ : t ≤ 1 := sub_le_self 1 (ω.weights_nonneg i₀)
    let s := b * t
    have hs₀ : 0 ≤ s := mul_nonneg hb ht_pos.le
    have hst : s ≤ t := by nlinarith
    have hω_repr : convexCombPair (1 - t) t (sub_nonneg.mpr ht₁) ht_pos.le (sub_add_cancel 1 t)
        (StdSimplex.single i₀) q = ω := by
      convert convexCombPair_single_radialProj i₀ ω hlt using 2; simp [t]
    have hz_eq : convexCombPair a b ha hb hab (StdSimplex.single i₀) ω =
        convexCombPair (1 - s) s (sub_nonneg.mpr (hst.trans ht₁)) hs₀ (sub_add_cancel 1 s)
          (StdSimplex.single i₀) q := by
      ext i
      have h1 := congrArg (fun x : StdSimplex ℝ (Fin K) ↦ x.weights i) hω_repr.symm
      simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [h1]; dsimp only [s, t]
      rw [show a = 1 - b by linarith]; ring
    rw [mem_passiveSet_iff_gapFn_nonneg] at hω ⊢
    rw [hz_eq]
    rcases hst.eq_or_lt with hst_eq | hst_lt
    · convert hω using 2; rw [← hω_repr]; simp [hst_eq]
    · by_contra hneg; push Not at hneg
      have := gapFn_neg_of_lt_of_right_neg P hP B hβ₀ hβ₁ m hq_neg hs₀ hst_lt ht₁ hneg.le
      rw [hω_repr] at this; linarith

/-- Under Regime A, the passive set $P(m)$ is contractible (via radial contraction to $e_{i_0}$). -/
theorem passiveSet_contractible_of_single_passive {m : ℝ} {i₀ : Fin K} (hi₀ : B i₀ ≤ m)
    (hother : ∀ i ≠ i₀, m < B i) : ContractibleSpace (passiveSet P hP B hβ₀ hβ₁ m) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨StdSimplex.single i₀, single_mem_passiveSet_iff.mpr hi₀⟩, ⟨{
    toFun := fun p ↦
      ⟨convexCombPair (R := ℝ) p.1 (unitInterval.symm p.1)
        (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
        (StdSimplex.single i₀) p.2.1,
       passiveSet_starConvex_of_single_passive P hP B hβ₀ hβ₁ hi₀ hother p.2.2 _ _ _⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).continuous_iff]
      refine continuous_pi fun i ↦ ?_
      simp only [Function.comp_apply, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
      fun_prop
    map_zero_left := fun x ↦ by apply Subtype.ext; simp
    map_one_left := fun x ↦ by apply Subtype.ext; simp }⟩⟩

/-- Under Regime A, the passive set $P(m)$ is path-connected. -/
theorem passiveSet_isPathConnected_of_single_passive {m : ℝ} {i₀ : Fin K} (hi₀ : B i₀ ≤ m)
    (hother : ∀ i ≠ i₀, m < B i) : IsPathConnected (passiveSet P hP B hβ₀ hβ₁ m) := by
  have := passiveSet_contractible_of_single_passive P hP B hβ₀ hβ₁ hi₀ hother
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- **Repaired Lemma 2 — Regime B (passive opposite face):** If vertex $e_k$ is active
($m < B_k$) and its opposite face $\{\omega : \omega_k = 0\}$ lies entirely in $P(m)$, then
$C(m)$ is homeomorphic to the $(K-2)$-simplex `StdSimplex ℝ {i : Fin K // i ≠ k}`. -/
noncomputable def decisionBoundaryHomeoSimplexOfPassiveOppositeFace {m : ℝ} {k : Fin K}
    (hk : m < B k) (hface : oppositeFace k ⊆ passiveSet P hP B hβ₀ hβ₁ m) :
    decisionBoundary P hP B hβ₀ hβ₁ m ≃ₜ StdSimplex ℝ {i : Fin K // i ≠ k} :=
  ((decisionBoundaryHomeoPassiveOppositeFace P hP B hβ₀ hβ₁ hk).trans
    (Homeomorph.setCongr (Set.inter_eq_right.mpr hface))).trans
    (oppositeFaceHomeomorph k)

/-- Under Regime B with $K \ge 2$, the decision boundary $C(m)$ is contractible. -/
theorem decisionBoundary_contractible_of_passive_oppositeFace (hK : 2 ≤ K) {m : ℝ} {k : Fin K}
    (hk : m < B k) (hface : oppositeFace k ⊆ passiveSet P hP B hβ₀ hβ₁ m) :
    ContractibleSpace (decisionBoundary P hP B hβ₀ hβ₁ m) := by
  have : Nonempty {i : Fin K // i ≠ k} := nonempty_ne_of_two_le hK k
  have : ContractibleSpace (StdSimplex ℝ {i : Fin K // i ≠ k}) :=
    stdSimplex_contractibleSpace {i : Fin K // i ≠ k}
  exact (decisionBoundaryHomeoSimplexOfPassiveOppositeFace P hP B hβ₀ hβ₁ hk hface)
    |>.contractibleSpace

/-- Under Regime B with $K \ge 2$, the decision boundary $C(m)$ is simply connected. -/
theorem decisionBoundary_simplyConnected_of_passive_oppositeFace (hK : 2 ≤ K) {m : ℝ} {k : Fin K}
    (hk : m < B k) (hface : oppositeFace k ⊆ passiveSet P hP B hβ₀ hβ₁ m) :
    IsSimplyConnected (decisionBoundary P hP B hβ₀ hβ₁ m) := by
  have := decisionBoundary_contractible_of_passive_oppositeFace P hP B hβ₀ hβ₁ hK hk hface
  exact SimplyConnectedSpace.ofContractible _

/-- Under Regime B with $K \ge 2$, the decision boundary $C(m)$ is path-connected. -/
theorem decisionBoundary_isPathConnected_of_passive_oppositeFace (hK : 2 ≤ K) {m : ℝ} {k : Fin K}
    (hk : m < B k) (hface : oppositeFace k ⊆ passiveSet P hP B hβ₀ hβ₁ m) :
    IsPathConnected (decisionBoundary P hP B hβ₀ hβ₁ m) := by
  have := decisionBoundary_contractible_of_passive_oppositeFace P hP B hβ₀ hβ₁ hK hk hface
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- Under Regime B, radially pushing any passive point $\omega \in P(m)$ away from the active
vertex $e_k$ toward its projection on `oppositeFace k` stays inside $P(m)$. -/
lemma passiveSet_radialSegment_mem_of_active_vertex {m : ℝ} {k : Fin K} (hk : m < B k)
    {ω : StdSimplex ℝ (Fin K)} (hω : ω ∈ passiveSet P hP B hβ₀ hβ₁ m) (hlt : ω.weights k < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    convexCombPair a b ha hb hab ω (radialProj k ω hlt) ∈ passiveSet P hP B hβ₀ hβ₁ m := by
  have hgk : gapFn P hP B hβ₀ hβ₁ m (StdSimplex.single k) < 0 := by rw [gapFn_single]; linarith
  let q := radialProj k ω hlt
  let s := 1 - ω.weights k
  have hs_pos : 0 < s := sub_pos.mpr hlt
  have hs₁ : s ≤ 1 := sub_le_self 1 (ω.weights_nonneg k)
  let u := a * s + b
  have hsu : s ≤ u := by
    have : a * s + b - s = b * (1 - s) := by rw [show a = 1 - b by linarith]; ring
    nlinarith
  have hu₁ : u ≤ 1 := by nlinarith
  have hω_eq : convexCombPair (1 - s) s (sub_nonneg.mpr hs₁) hs_pos.le (sub_add_cancel 1 s)
      (StdSimplex.single k) q = ω := by
    convert convexCombPair_single_radialProj k ω hlt using 2; simp [s]
  have hz_eq : convexCombPair a b ha hb hab ω q =
      convexCombPair (1 - u) u (sub_nonneg.mpr hu₁) (hs_pos.le.trans hsu) (sub_add_cancel 1 u)
        (StdSimplex.single k) q := by
    ext i
    have h1 := congrArg (fun x : StdSimplex ℝ (Fin K) ↦ x.weights i) hω_eq.symm
    simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1]; dsimp only [u]; rw [show a = 1 - b by linarith]; ring
  rw [mem_passiveSet_iff_gapFn_nonneg] at hω ⊢
  rw [hz_eq]
  rcases hsu.eq_or_lt with hsu_eq | hsu_lt
  · convert hω using 2; rw [← hω_eq]; simp [hsu_eq]
  · by_contra hneg; push Not at hneg
    have := gapFn_neg_of_lt_of_left_neg P hP B hβ₀ hβ₁ m hgk hs_pos.le hsu_lt hu₁ hneg.le
    rw [hω_eq] at this; linarith

/-- **Repaired Lemma 2 — Regime B (contractibility of $P(m)$):** Under Regime B with $K \ge 2$,
radial projection away from $e_k$ deformation-retracts $P(m)$ onto `oppositeFace k`, so $P(m)$
is contractible. -/
theorem passiveSet_contractible_of_passive_oppositeFace (hK : 2 ≤ K) {m : ℝ} {k : Fin K}
    (hk : m < B k) (hface : oppositeFace k ⊆ passiveSet P hP B hβ₀ hβ₁ m) :
    ContractibleSpace (passiveSet P hP B hβ₀ hβ₁ m) := by
  have : Nonempty {i : Fin K // i ≠ k} := nonempty_ne_of_two_le hK k
  have : ContractibleSpace (StdSimplex ℝ {i : Fin K // i ≠ k}) :=
    stdSimplex_contractibleSpace {i : Fin K // i ≠ k}
  have : ContractibleSpace (oppositeFace k) := (oppositeFaceHomeomorph k).contractibleSpace
  have hlt : ∀ x : passiveSet P hP B hβ₀ hβ₁ m, x.1.weights k < 1 := fun x ↦
    weights_lt_one_of_ne_single fun heq ↦ by
      have hx := mem_passiveSet_iff_gapFn_nonneg.mp x.2
      rw [heq, gapFn_single] at hx; linarith
  let toFace : C(passiveSet P hP B hβ₀ hβ₁ m, oppositeFace k) :=
    ⟨fun x ↦ ⟨radialProj k x.1 (hlt x), radialProj_mem_oppositeFace k x.1 (hlt x)⟩,
     (continuous_radialProj_on k continuous_subtype_val hlt).subtype_mk _⟩
  let incl : C(oppositeFace k, passiveSet P hP B hβ₀ hβ₁ m) :=
    ⟨fun q ↦ ⟨q.1, hface q.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hhe : ContinuousMap.HomotopyEquiv (passiveSet P hP B hβ₀ hβ₁ m) (oppositeFace k) :=
    { toFun := toFace
      invFun := incl
      left_inv := ⟨{
        toFun := fun p ↦
          ⟨convexCombPair (R := ℝ) p.1 (unitInterval.symm p.1)
            (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
            p.2.1 (radialProj k p.2.1 (hlt p.2)),
           passiveSet_radialSegment_mem_of_active_vertex P hP B hβ₀ hβ₁ hk p.2.2 (hlt p.2)
            _ _ _⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).continuous_iff]
          refine continuous_pi fun i ↦ ?_
          have hproj : Continuous fun p : unitInterval × passiveSet P hP B hβ₀ hβ₁ m ↦
              (radialProj k p.2.1 (hlt p.2)).weights i :=
            (StdSimplex.continuous_weights_apply ℝ i).comp
              ((continuous_radialProj_on k continuous_subtype_val hlt).comp continuous_snd)
          have hw : Continuous fun p : unitInterval × passiveSet P hP B hβ₀ hβ₁ m ↦
              p.2.1.weights i :=
            (StdSimplex.continuous_weights_apply ℝ i).comp
              (continuous_subtype_val.comp continuous_snd)
          have ht : Continuous fun p : unitInterval × passiveSet P hP B hβ₀ hβ₁ m ↦ (p.1 : ℝ) :=
            continuous_subtype_val.comp continuous_fst
          simp only [Function.comp_apply, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
            Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
          exact (ht.mul hw).add ((continuous_const.sub ht).mul hproj)
        map_zero_left := fun x ↦ by apply Subtype.ext; simp [incl, toFace]
        map_one_left := fun x ↦ by apply Subtype.ext; simp }⟩
      right_inv := by
        have hcomp : toFace.comp incl = ContinuousMap.id (oppositeFace k) :=
          ContinuousMap.ext fun q ↦ Subtype.ext (radialProj_of_mem_oppositeFace q.2)
        rw [hcomp] }
  exact hhe.contractibleSpace

/-- Under Regime B with $K \ge 2$, the passive set $P(m)$ is path-connected. -/
theorem passiveSet_isPathConnected_of_passive_oppositeFace (hK : 2 ≤ K) {m : ℝ} {k : Fin K}
    (hk : m < B k) (hface : oppositeFace k ⊆ passiveSet P hP B hβ₀ hβ₁ m) :
    IsPathConnected (passiveSet P hP B hβ₀ hβ₁ m) := by
  have := passiveSet_contractible_of_passive_oppositeFace P hP B hβ₀ hβ₁ hK hk hface
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

end RadialHomeomorphism

section CounterexampleLemma2

/-- Explicit 3-state primitive row-stochastic transition matrix refuting unconditional
connectedness of $P(m)$ and $C(m)$ in Lemma 2 (`lm:boundary`). -/
noncomputable def counterexampleP : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 100 | 0, 1 => 1 / 100 | 0, 2 => 98 / 100
    | 1, 0 => 98 / 100 | 1, 1 => 1 / 100 | 1, 2 => 1 / 100
    | 2, 0 => 1 / 100 | 2, 1 => 1 / 100 | 2, 2 => 98 / 100

/-- Strictly increasing state rewards $0 = B_0 < B_1 < B_2$ for the Lemma 2 counterexample. -/
def counterexampleB : Fin 3 → ℝ := ![0, 1, 20]

/-- `counterexampleP` is row-stochastic. -/
theorem counterexampleP_mem_rowStochastic :
    counterexampleP ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [counterexampleP] <;> norm_num
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, counterexampleP, Fin.sum_univ_three] <;> norm_num

/-- `counterexampleP` is primitive (all entries of $P^1 = P$ are strictly positive, $\ge 1/100$). -/
theorem counterexampleP_isPrimitive : counterexampleP.IsPrimitive := by
  refine ⟨fun i j ↦ ?_, 1, Nat.one_pos, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [counterexampleP] <;> norm_num
  · rw [pow_one]
    fin_cases i <;> fin_cases j <;> simp [counterexampleP]

private lemma cexβ₀ : (0 : ℝ) < 9 / 10 := by norm_num
private lemma cexβ₁ : (9 / 10 : ℝ) < 1 := by norm_num
private noncomputable abbrev cexVp0 : ℝ := 98091643 / 504500
private noncomputable abbrev cexVp1 : ℝ := 88749343 / 504500
private noncomputable abbrev cexVq : ℝ := 9799377 / 50450

private noncomputable def cexQStar : StdSimplex ℝ (Fin 3) :=
  mkBelief ![197 / 10000, 1 / 100, 9703 / 10000]
    (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

private lemma cex_rowBelief_two_eq_zero :
    rowBelief counterexampleP counterexampleP_mem_rowStochastic 2 =
      rowBelief counterexampleP counterexampleP_mem_rowStochastic 0 := by
  ext j; fin_cases j <;> simp [rowBelief_weights, counterexampleP]

private lemma cex_beliefUpdate_weight_one (ω : StdSimplex ℝ (Fin 3)) :
    (beliefUpdate counterexampleP counterexampleP_mem_rowStochastic ω).weights 1 = 1 / 100 := by
  rw [beliefUpdate_weights, Fin.sum_univ_three]
  have htot := ω.total_of_fintype
  rw [Fin.sum_univ_three] at htot
  simp only [counterexampleP, Matrix.of_apply]
  linarith

private lemma cex_beliefUpdate_twice (ω : StdSimplex ℝ (Fin 3)) :
    beliefUpdate counterexampleP counterexampleP_mem_rowStochastic
      (beliefUpdate counterexampleP counterexampleP_mem_rowStochastic ω) = cexQStar := by
  set w := beliefUpdate counterexampleP counterexampleP_mem_rowStochastic ω
  have hw1 : w.weights 1 = 1 / 100 := cex_beliefUpdate_weight_one ω
  have htot := w.total_of_fintype
  rw [Fin.sum_univ_three] at htot
  ext j
  rw [beliefUpdate_weights, Fin.sum_univ_three]
  fin_cases j <;>
    · simp [counterexampleP, cexQStar]
      linarith

private noncomputable def cexVCand (ω : StdSimplex ℝ (Fin 3)) : ℝ :=
  max (immediateReward counterexampleB ω +
        (9 / 10 : ℝ) * ((1 - ω.weights 1) * cexVp0 + ω.weights 1 * cexVp1))
      ((11 / 10 : ℝ) + (9 / 10 : ℝ) *
        max (immediateReward counterexampleB
              (beliefUpdate counterexampleP counterexampleP_mem_rowStochastic ω) +
              (9 / 10 : ℝ) * ((99 / 100 : ℝ) * cexVp0 + (1 / 100 : ℝ) * cexVp1))
            ((11 / 10 : ℝ) + (9 / 10 : ℝ) * cexVq))

private lemma cex_immediateReward_row0 :
    immediateReward counterexampleB
      (rowBelief counterexampleP counterexampleP_mem_rowStochastic 0) = 1961 / 100 := by
  rw [immediateReward_def, Fin.sum_univ_three]
  simp [rowBelief_weights, counterexampleP, counterexampleB]; norm_num

private lemma cex_immediateReward_row1 :
    immediateReward counterexampleB
      (rowBelief counterexampleP counterexampleP_mem_rowStochastic 1) = 21 / 100 := by
  rw [immediateReward_def, Fin.sum_univ_three]
  simp [rowBelief_weights, counterexampleP, counterexampleB]; norm_num

private lemma cex_immediateReward_qStar :
    immediateReward counterexampleB cexQStar = 2427 / 125 := by
  rw [immediateReward_def, Fin.sum_univ_three]
  simp [cexQStar, counterexampleB]; norm_num

private lemma cex_beliefUpdate_row (i : Fin 3) :
    beliefUpdate counterexampleP counterexampleP_mem_rowStochastic
      (rowBelief counterexampleP counterexampleP_mem_rowStochastic i) = cexQStar := by
  rw [← beliefUpdate_single]; exact cex_beliefUpdate_twice (StdSimplex.single i)

private lemma cexVCand_row0 :
    cexVCand (rowBelief counterexampleP counterexampleP_mem_rowStochastic 0) = cexVp0 := by
  unfold cexVCand
  rw [cex_immediateReward_row0, cex_beliefUpdate_row, cex_immediateReward_qStar]
  simp only [rowBelief_weights, counterexampleP, Matrix.of_apply]; norm_num

private lemma cexVCand_row1 :
    cexVCand (rowBelief counterexampleP counterexampleP_mem_rowStochastic 1) = cexVp1 := by
  unfold cexVCand
  rw [cex_immediateReward_row1, cex_beliefUpdate_row, cex_immediateReward_qStar]
  simp only [rowBelief_weights, counterexampleP, Matrix.of_apply]; norm_num

private lemma cexVCand_row2 :
    cexVCand (rowBelief counterexampleP counterexampleP_mem_rowStochastic 2) = cexVp0 := by
  rw [cex_rowBelief_two_eq_zero, cexVCand_row0]

private lemma cex_valueFn_eq :
    valueFn counterexampleP counterexampleP_mem_rowStochastic counterexampleB cexβ₀ cexβ₁
      (11 / 10) = cexVCand := by
  symm
  refine eq_valueFn_of_continuous_bellman counterexampleP counterexampleP_mem_rowStochastic
    counterexampleB cexβ₀ cexβ₁ (11 / 10) ?_ fun ω ↦ ?_
  · unfold cexVCand
    have h1 := continuous_immediateReward counterexampleB
    have h2 := continuous_beliefUpdate counterexampleP counterexampleP_mem_rowStochastic
    have h3 : Continuous fun ω : StdSimplex ℝ (Fin 3) ↦
        immediateReward counterexampleB
          (beliefUpdate counterexampleP counterexampleP_mem_rowStochastic ω) := h1.comp h2
    fun_prop
  · have htot := ω.total_of_fintype
    rw [Fin.sum_univ_three] at htot
    have hsum :
        ∑ i : Fin 3, ω.weights i *
          cexVCand (rowBelief counterexampleP counterexampleP_mem_rowStochastic i) =
        (1 - ω.weights 1) * cexVp0 + ω.weights 1 * cexVp1 := by
      rw [Fin.sum_univ_three, cexVCand_row0, cexVCand_row1, cexVCand_row2]
      have h02 : ω.weights 0 + ω.weights 2 = 1 - ω.weights 1 := by linarith
      calc
        ω.weights 0 * cexVp0 + ω.weights 1 * cexVp1 + ω.weights 2 * cexVp0
          = (ω.weights 0 + ω.weights 2) * cexVp0 + ω.weights 1 * cexVp1 := by ring
        _ = (1 - ω.weights 1) * cexVp0 + ω.weights 1 * cexVp1 := by rw [h02]
    have hstep_pass :
        cexVCand (beliefUpdate counterexampleP counterexampleP_mem_rowStochastic ω) =
        max (immediateReward counterexampleB
              (beliefUpdate counterexampleP counterexampleP_mem_rowStochastic ω) +
              (9 / 10 : ℝ) * ((99 / 100 : ℝ) * cexVp0 + (1 / 100 : ℝ) * cexVp1))
            ((11 / 10 : ℝ) + (9 / 10 : ℝ) * cexVq) := by
      unfold cexVCand
      rw [cex_beliefUpdate_weight_one, cex_beliefUpdate_twice, cex_immediateReward_qStar]
      have h1 : (1 : ℝ) - 1 / 100 = 99 / 100 := by norm_num
      have hq_max :
          max ((2427 / 125 : ℝ) +
                (9 / 10 : ℝ) * ((99 / 100 : ℝ) * cexVp0 + (1 / 100 : ℝ) * cexVp1))
              ((11 / 10 : ℝ) + (9 / 10 : ℝ) * cexVq) = cexVq := by norm_num
      rw [h1, hq_max]
    rw [bellmanStep_def, hsum, hstep_pass]
    rfl

/-- The interior active point $\omega^* = (1/10, 9/10, 0)$ separating vertices $e_0$ and $e_1$
inside the passive set of the counterexample. -/
noncomputable def counterexampleOmegaStar : StdSimplex ℝ (Fin 3) :=
  mkBelief ![1 / 10, 9 / 10, 0]
    (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

private lemma cex_omegaStar_mem_activeSet :
    counterexampleOmegaStar ∈ activeSet counterexampleP counterexampleP_mem_rowStochastic
      counterexampleB cexβ₀ cexβ₁ (11 / 10) := by
  rw [mem_activeSet_iff, activeValue_def, passiveValue_def, cex_valueFn_eq, Fin.sum_univ_three,
    cexVCand_row0, cexVCand_row1, cexVCand_row2]
  have hrew : immediateReward counterexampleB counterexampleOmegaStar = 9 / 10 := by
    rw [immediateReward_def, Fin.sum_univ_three]; simp [counterexampleOmegaStar, counterexampleB]
  have hupd_rew :
      immediateReward counterexampleB
        (beliefUpdate counterexampleP counterexampleP_mem_rowStochastic counterexampleOmegaStar) =
      215 / 100 := by
    rw [immediateReward_def, Fin.sum_univ_three]
    simp only [beliefUpdate_weights, Fin.sum_univ_three, counterexampleOmegaStar, mkBelief_weights,
      counterexampleP, counterexampleB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hpass_val :
      cexVCand (beliefUpdate counterexampleP counterexampleP_mem_rowStochastic
        counterexampleOmegaStar) =
      (215 / 100 : ℝ) + (9 / 10 : ℝ) * ((99 / 100 : ℝ) * cexVp0 + (1 / 100 : ℝ) * cexVp1) := by
    unfold cexVCand
    rw [hupd_rew, cex_beliefUpdate_weight_one, cex_beliefUpdate_twice, cex_immediateReward_qStar]
    norm_num
  rw [hrew, hpass_val]
  simp only [counterexampleOmegaStar, mkBelief_weights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

private lemma cex_separatingLine_subset_activeSet {ω : StdSimplex ℝ (Fin 3)}
    (hline : 9 * ω.weights 0 = ω.weights 1) :
    ω ∈ activeSet counterexampleP counterexampleP_mem_rowStochastic counterexampleB cexβ₀ cexβ₁
      (11 / 10) := by
  have he2 : StdSimplex.single (2 : Fin 3) ∈
      activeSet counterexampleP counterexampleP_mem_rowStochastic counterexampleB cexβ₀ cexβ₁
        (11 / 10) := by
    rw [single_mem_activeSet_iff]; simp [counterexampleB]; norm_num
  have htot := ω.total_of_fintype
  rw [Fin.sum_univ_three] at htot
  have hcomb : ω = convexCombPair (ω.weights 2) (1 - ω.weights 2) (ω.weights_nonneg 2)
      (sub_nonneg.mpr (ω.weights_apply_le_one 2)) (add_sub_cancel _ _)
      (StdSimplex.single 2) counterexampleOmegaStar := by
    ext i
    fin_cases i
    · simp [StdSimplex.weights_convexCombPair, counterexampleOmegaStar]; linarith
    · simp [StdSimplex.weights_convexCombPair, counterexampleOmegaStar]; linarith
    · simp [StdSimplex.weights_convexCombPair, counterexampleOmegaStar]
  rw [hcomb]
  exact activeSet_convex counterexampleP counterexampleP_mem_rowStochastic counterexampleB cexβ₀
    cexβ₁ (11 / 10) he2 cex_omegaStar_mem_activeSet _ _ _

private lemma cex_not_connected_of_subset_passiveSet {S : Set (StdSimplex ℝ (Fin 3))}
    (hS : S ⊆ passiveSet counterexampleP counterexampleP_mem_rowStochastic counterexampleB cexβ₀
      cexβ₁ (11 / 10))
    (hpos : ∃ ω ∈ S, 0 < 9 * ω.weights 0 - ω.weights 1)
    (hneg : ∃ ω ∈ S, 9 * ω.weights 0 - ω.weights 1 < 0) : ¬ IsConnected S := by
  intro hconn
  let U : Set (StdSimplex ℝ (Fin 3)) := {ω | 0 < 9 * ω.weights 0 - ω.weights 1}
  let V : Set (StdSimplex ℝ (Fin 3)) := {ω | 9 * ω.weights 0 - ω.weights 1 < 0}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hcov : S ⊆ U ∪ V := fun ω hω ↦ by
    by_cases h0 : 9 * ω.weights 0 - ω.weights 1 = 0
    · exfalso
      have hact := cex_separatingLine_subset_activeSet (by linarith)
      exact Set.disjoint_left.mp (activeSet_disjoint_passiveSet _ _ _ _ _ _) hact (hS hω)
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
  obtain ⟨ω₁, hω₁S, hω₁⟩ := hpos
  obtain ⟨ω₂, hω₂S, hω₂⟩ := hneg
  obtain ⟨ω, _, hωU, hωV⟩ := hconn.2 U V hU hV hcov ⟨ω₁, hω₁S, hω₁⟩ ⟨ω₂, hω₂S, hω₂⟩
  rw [Set.mem_ofPred_eq] at hωU hωV
  exact absurd (lt_trans hωU hωV) (lt_irrefl 0)

/-- **Counterexample to unconditional Lemma 2 (passive set):** For the 3-state primitive
bandit `(counterexampleP, counterexampleB)` with $\beta = 9/10$ and $m = 11/10 \in (B_1, B_2)$,
the passive set $P(m)$ is disconnected. -/
theorem counterexample_passiveSet_not_connected :
    ¬ IsConnected (passiveSet counterexampleP counterexampleP_mem_rowStochastic counterexampleB
      (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (9 / 10 : ℝ) < 1) (11 / 10)) := by
  refine cex_not_connected_of_subset_passiveSet Set.Subset.rfl ?_ ?_
  · refine ⟨StdSimplex.single 0, ?_, by simp⟩
    rw [single_mem_passiveSet_iff]; simp [counterexampleB]; norm_num
  · refine ⟨StdSimplex.single 1, ?_, by simp⟩
    rw [single_mem_passiveSet_iff]; simp [counterexampleB]; norm_num

/-- **Counterexample to unconditional Lemma 2 (decision boundary):** For the same 3-state
primitive bandit `(counterexampleP, counterexampleB)` with $\beta = 9/10$ and
$m = 11/10 \in (B_1, B_2)$, the decision boundary $C(m)$ is disconnected. -/
theorem counterexample_decisionBoundary_not_connected :
    ¬ IsConnected (decisionBoundary counterexampleP counterexampleP_mem_rowStochastic
      counterexampleB (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (9 / 10 : ℝ) < 1)
      (11 / 10)) := by
  have hstar_neg := mem_activeSet_iff_gapFn_neg.mp cex_omegaStar_mem_activeSet
  have hne_seg : ∀ (k : Fin 3), counterexampleB k ≤ (11 / 10 : ℝ) →
      ∃ t : ℝ, ∃ ht₀ : 0 ≤ t, ∃ ht₁ : t < 1,
        convexCombPair (1 - t) t (sub_pos.mpr ht₁).le ht₀ (sub_add_cancel 1 t)
          (StdSimplex.single k) counterexampleOmegaStar ∈
          decisionBoundary counterexampleP counterexampleP_mem_rowStochastic counterexampleB
            cexβ₀ cexβ₁ (11 / 10) := by
    intro k hk
    have hcont : ContinuousOn
        (fun t ↦ gapFn counterexampleP counterexampleP_mem_rowStochastic counterexampleB cexβ₀ cexβ₁
          (11 / 10) (simplexSeg (StdSimplex.single k) counterexampleOmegaStar t)) (Set.Icc 0 1) :=
      ((continuous_gapFn _ _ _ _ _ _).comp (continuous_simplexSeg _ _)).continuousOn
    have hf1 : gapFn counterexampleP counterexampleP_mem_rowStochastic counterexampleB cexβ₀ cexβ₁
        (11 / 10) (simplexSeg (StdSimplex.single k) counterexampleOmegaStar 1) ≤ 0 := by
      rw [simplexSeg_one]; exact hstar_neg.le
    have hf0 : 0 ≤ gapFn counterexampleP counterexampleP_mem_rowStochastic counterexampleB cexβ₀
        cexβ₁ (11 / 10) (simplexSeg (StdSimplex.single k) counterexampleOmegaStar 0) := by
      rw [simplexSeg_zero, gapFn_single]; linarith
    obtain ⟨t, ⟨ht₀, ht₁⟩, ht_root⟩ := intermediate_value_Icc' zero_le_one hcont ⟨hf1, hf0⟩
    dsimp only at ht_root
    have ht_lt : t < 1 := lt_of_le_of_ne ht₁ fun h1 ↦ by
      rw [h1, simplexSeg_one] at ht_root; linarith
    rw [simplexSeg_of_mem_Icc _ _ ht₀ ht₁] at ht_root
    exact ⟨t, ht₀, ht_lt, mem_decisionBoundary_iff_gapFn_eq_zero.mpr ht_root⟩
  obtain ⟨t₀, ht₀, ht₀_lt, hc₀⟩ := hne_seg 0 (by simp [counterexampleB]; norm_num)
  obtain ⟨t₁, ht₁, ht₁_lt, hc₁⟩ := hne_seg 1 (by simp [counterexampleB]; norm_num)
  refine cex_not_connected_of_subset_passiveSet (decisionBoundary_subset_passiveSet _ _ _ _ _ _)
    ⟨_, hc₀, ?_⟩ ⟨_, hc₁, ?_⟩
  · simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, StdSimplex.weights_single, Finsupp.single_apply,
      counterexampleOmegaStar, mkBelief_weights, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; linarith
  · simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, StdSimplex.weights_single, Finsupp.single_apply,
      counterexampleOmegaStar, mkBelief_weights, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; linarith

end CounterexampleLemma2

end Papers.arxiv_2107_11939
