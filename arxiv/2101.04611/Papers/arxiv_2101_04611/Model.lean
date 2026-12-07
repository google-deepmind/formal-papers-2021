module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiandong Wang, Panpan Zhang, "Directed
   Hybrid Random Networks Mixing Preferential Attachment with Uniform Attachment Mechanisms",
   arXiv:2101.04611 (v2), https://arxiv.org/abs/2101.04611. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Filtration

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Directed Hybrid Random Networks: State Space, Transitions, and Markov Path Law

This module formalizes the directed hybrid random network (HRN) model mixing preferential
attachment (PA) and uniform attachment (UA) rules, its directed multigraph state space, and its
canonical homogeneous Markov chain law on trajectory space `ℕ → HRNState` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».HRNParams`: parameter space
  $\bm{\theta} = (\alpha, \beta, \gamma, p, \delta_{\mathrm{in}}, \delta_{\mathrm{out}})$ with
  growth exponents `growthExpIn` / `growthExpOut`, shifted offsets `tildeDeltaIn` /
  `tildeDeltaOut`, in/out duality `swapInOut`, and `benchmarkParams`.
* `Papers.«arxiv-2101.04611».HRNState`: directed multigraph state $\mathcal{H}_n = (V_n, E_n)$ on
  vertex set $V_n = \{1, \dots, |V_n|\}$, with `Digraph` and `Quiver` bridges, in/out-degrees,
  degree counts, handshaking identities, and edge-reversal involution `reverse`.
* `Papers.«arxiv-2101.04611».hrnInitialState`, `Papers.«arxiv-2101.04611».StepChoice`,
  `Papers.«arxiv-2101.04611».applyStep`, `Papers.«arxiv-2101.04611».hrnStepPMF`: initial
  single-loop graph $\mathcal{H}_0$ and the three-scenario one-step transition mechanism.
* `Papers.«arxiv-2101.04611».hrnKernel`, `Papers.«arxiv-2101.04611».hrnPathLaw`,
  `Papers.«arxiv-2101.04611».hrnPathLaw_map_reverse`: Markov transition kernel, path measure on
  `ℕ → HRNState`, and exact in/out reversal symmetry.
* `Papers.«arxiv-2101.04611».IsHRNTraj`, `Papers.«arxiv-2101.04611».ae_isHRNTraj`,
  `Papers.«arxiv-2101.04611».condExp_piLE_step`: almost-sure trajectory invariants and one-step
  conditional expectation formula with respect to `MeasureTheory.Filtration.piLE`.

## Source correspondence

* Section 2 (`\label{Sec:HRNs}`), Equations `\eqref{eq:scenario1}`–`\eqref{eq:scenario3}`, and
  total weight simplifications in `HRN-arxiv.tex`
  (`arXiv:2101.04611v2`).
* Section 3 (`\label{Sec:degdist}`), growth exponents $C_1, C_2$ (`\label{thm:focus}`), shifted
  offsets $\tilde{\delta}_{\mathrm{in}}, \tilde{\delta}_{\mathrm{out}}$ (`\label{thm:degnum}`),
  and degree counts $N_m^{\mathrm{in}}(n), N_m^{\mathrm{out}}(n), N_{>m}^{\mathrm{in}}(n),
  N_{>m}^{\mathrm{out}}(n)$.
* Section 5 (`\label{Sec:sim}`), Table 1 benchmark parameter configuration.

## Source discrepancies

None.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

/-! ### Directed Multigraph States -/

/-- State $\mathcal{H}_n = (V_n, E_n)$ of a directed hybrid random network, with vertex count
$|V_n| \ge 1$ ($V_n = \{1, \dots, |V_n|\}$) and a nonempty ordered edge list in $V_n^2$. -/
@[ext]
structure HRNState where
  /-- Number of vertices $|V_n| \ge 1$ currently in the network. -/
  vertexCount : ℕ
  /-- Ordered list of directed edges $(u, v)$ added up to the current step. -/
  edges : List (ℕ × ℕ)
  /-- Every network state contains at least the initial vertex `1`. -/
  vertexCount_pos : 1 ≤ vertexCount
  /-- Every network state contains at least the initial self-loop `(1, 1)`. -/
  edges_nonempty : edges ≠ []
  /-- Both endpoints of every edge belong to $\{1, \dots, \mathrm{vertexCount}\}$. -/
  edges_mem : ∀ e ∈ edges,
    e.1 ∈ Finset.Icc 1 vertexCount ∧ e.2 ∈ Finset.Icc 1 vertexCount

namespace HRNState

/-- Every state has at least one edge. -/
theorem edges_length_pos (s : HRNState) : 1 ≤ s.edges.length :=
  Nat.succ_le_of_lt (List.length_pos_of_ne_nil s.edges_nonempty)

/-- The finite vertex set $V_n = \{1, \dots, |V_n|\}$ of a network state. -/
def vertexSet (s : HRNState) : Finset ℕ := Finset.Icc 1 s.vertexCount

theorem vertexSet_def (s : HRNState) : s.vertexSet = Finset.Icc 1 s.vertexCount := (rfl)

@[simp]
theorem card_vertexSet (s : HRNState) : s.vertexSet.card = s.vertexCount := by simp [vertexSet]

@[simp]
theorem mem_vertexSet_iff (s : HRNState) (i : ℕ) : i ∈ s.vertexSet ↔ 1 ≤ i ∧ i ≤ s.vertexCount :=
  Finset.mem_Icc

theorem one_mem_vertexSet (s : HRNState) : 1 ∈ s.vertexSet :=
  Finset.mem_Icc.mpr ⟨le_rfl, s.vertexCount_pos⟩

/-- The vertex set of any network state is nonempty. -/
theorem vertexSet_nonempty (s : HRNState) : s.vertexSet.Nonempty := ⟨1, s.one_mem_vertexSet⟩

/-- Underlying simple directed graph on `ℕ` recording presence of a directed edge in `s.edges`. -/
def toDigraph (s : HRNState) : Digraph ℕ where
  Adj u v := (u, v) ∈ s.edges

@[simp]
theorem toDigraph_adj (s : HRNState) (u v : ℕ) : s.toDigraph.Adj u v ↔ (u, v) ∈ s.edges := Iff.rfl

/-- Directed multigraph (`Quiver`) structure on `↥s.vertexSet` whose arrows from `u` to `v` are
the edge-list indices pointing from `u.1` to `v.1`. -/
@[instance_reducible]
def toQuiver (s : HRNState) : Quiver s.vertexSet where
  Hom u v := { idx : Fin s.edges.length // s.edges[idx] = (u.1, v.1) }

/-- In-degree $D_i^{\mathrm{in}}$ of vertex `i` in state `s`. -/
def inDegree (s : HRNState) (i : ℕ) : ℕ := (s.edges.filter (fun e => e.2 = i)).length

theorem inDegree_def (s : HRNState) (i : ℕ) :
    s.inDegree i = (s.edges.filter (fun e => e.2 = i)).length := (rfl)

/-- Out-degree $D_i^{\mathrm{out}}$ of vertex `i` in state `s`. -/
def outDegree (s : HRNState) (i : ℕ) : ℕ := (s.edges.filter (fun e => e.1 = i)).length

theorem outDegree_def (s : HRNState) (i : ℕ) :
    s.outDegree i = (s.edges.filter (fun e => e.1 = i)).length := (rfl)

/-- Number $N_m^{\mathrm{in}}$ of vertices in $V_n$ with in-degree equal to `m`. -/
def inDegCount (s : HRNState) (m : ℕ) : ℕ := (s.vertexSet.filter (fun i => s.inDegree i = m)).card

theorem inDegCount_def (s : HRNState) (m : ℕ) :
    s.inDegCount m = (s.vertexSet.filter (fun i => s.inDegree i = m)).card := (rfl)

/-- Number $N_m^{\mathrm{out}}$ of vertices in $V_n$ with out-degree equal to `m`. -/
def outDegCount (s : HRNState) (m : ℕ) : ℕ :=
  (s.vertexSet.filter (fun i => s.outDegree i = m)).card

theorem outDegCount_def (s : HRNState) (m : ℕ) :
    s.outDegCount m = (s.vertexSet.filter (fun i => s.outDegree i = m)).card := (rfl)

/-- Number $N_{>m}^{\mathrm{in}}$ of vertices in $V_n$ with in-degree strictly exceeding `m`. -/
def inDegGtCount (s : HRNState) (m : ℕ) : ℕ :=
  (s.vertexSet.filter (fun i => m < s.inDegree i)).card

theorem inDegGtCount_def (s : HRNState) (m : ℕ) :
    s.inDegGtCount m = (s.vertexSet.filter (fun i => m < s.inDegree i)).card := (rfl)

/-- Number $N_{>m}^{\mathrm{out}}$ of vertices in $V_n$ with out-degree strictly exceeding `m`. -/
def outDegGtCount (s : HRNState) (m : ℕ) : ℕ :=
  (s.vertexSet.filter (fun i => m < s.outDegree i)).card

theorem outDegGtCount_def (s : HRNState) (m : ℕ) :
    s.outDegGtCount m = (s.vertexSet.filter (fun i => m < s.outDegree i)).card := (rfl)

/-- Any vertex outside `s.vertexSet` has in-degree `0`. -/
theorem inDegree_eq_zero_of_not_mem (s : HRNState) {i : ℕ} (hi : i ∉ s.vertexSet) :
    s.inDegree i = 0 := by
  rw [inDegree, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  simp only [decide_eq_true_eq]
  rintro rfl
  exact hi (s.edges_mem e he).2

/-- Any vertex outside `s.vertexSet` has out-degree `0`. -/
theorem outDegree_eq_zero_of_not_mem (s : HRNState) {i : ℕ} (hi : i ∉ s.vertexSet) :
    s.outDegree i = 0 := by
  rw [outDegree, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  simp only [decide_eq_true_eq]
  rintro rfl
  exact hi (s.edges_mem e he).1

/-- The in-degree of any vertex is at most the total number of edges. -/
theorem inDegree_le_edges_length (s : HRNState) (i : ℕ) : s.inDegree i ≤ s.edges.length :=
  List.length_filter_le _ _

/-- The out-degree of any vertex is at most the total number of edges. -/
theorem outDegree_le_edges_length (s : HRNState) (i : ℕ) : s.outDegree i ≤ s.edges.length :=
  List.length_filter_le _ _

/-- Edge-reversal involution on `HRNState`, flipping every directed edge `(u, v)` to `(v, u)`. -/
def reverse (s : HRNState) : HRNState where
  vertexCount := s.vertexCount
  edges := s.edges.map Prod.swap
  vertexCount_pos := s.vertexCount_pos
  edges_nonempty := by simpa using s.edges_nonempty
  edges_mem := by
    intro e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    exact (s.edges_mem e' he').symm

@[simp]
theorem reverse_reverse (s : HRNState) : s.reverse.reverse = s := by
  ext <;> simp [reverse]

@[simp]
theorem vertexCount_reverse (s : HRNState) : s.reverse.vertexCount = s.vertexCount := by
  simp [reverse]

@[simp]
theorem vertexSet_reverse (s : HRNState) : s.reverse.vertexSet = s.vertexSet := by
  simp [vertexSet]

@[simp]
theorem edges_reverse (s : HRNState) : s.reverse.edges = s.edges.map Prod.swap := (rfl)

theorem edges_length_reverse (s : HRNState) : s.reverse.edges.length = s.edges.length := by
  simp [reverse]

@[simp]
theorem inDegree_reverse (s : HRNState) (i : ℕ) : s.reverse.inDegree i = s.outDegree i := by
  simp only [inDegree, outDegree, reverse, List.filter_map, List.length_map]
  rfl

@[simp]
theorem outDegree_reverse (s : HRNState) (i : ℕ) : s.reverse.outDegree i = s.inDegree i := by
  rw [← s.reverse_reverse, inDegree_reverse, reverse_reverse]

@[simp]
theorem inDegCount_reverse (s : HRNState) (m : ℕ) : s.reverse.inDegCount m = s.outDegCount m := by
  simp [inDegCount, outDegCount]

@[simp]
theorem outDegCount_reverse (s : HRNState) (m : ℕ) : s.reverse.outDegCount m = s.inDegCount m := by
  simp [inDegCount, outDegCount]

@[simp]
theorem inDegGtCount_reverse (s : HRNState) (m : ℕ) :
    s.reverse.inDegGtCount m = s.outDegGtCount m := by
  simp [inDegGtCount, outDegGtCount]

@[simp]
theorem outDegGtCount_reverse (s : HRNState) (m : ℕ) :
    s.reverse.outDegGtCount m = s.inDegGtCount m := by
  simp [inDegGtCount, outDegGtCount]

private theorem sum_filter_snd_eq_length (V : Finset ℕ) (L : List (ℕ × ℕ))
    (hL : ∀ e ∈ L, e.2 ∈ V) :
    ∑ i ∈ V, (L.filter (fun e => e.2 = i)).length = L.length := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have he : e.2 ∈ V := hL e List.mem_cons_self
    have hL' : ∀ x ∈ L, x.2 ∈ V := fun x hx => hL x (List.mem_cons_of_mem e hx)
    have hsplit : ∀ i : ℕ,
        ((e :: L).filter (fun x => x.2 = i)).length =
          (if e.2 = i then 1 else 0) + (L.filter (fun x => x.2 = i)).length := by
      intro i
      by_cases h : e.2 = i <;> simp [h, Nat.add_comm]
    have h1 : ∑ i ∈ V, (if e.2 = i then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq V e.2 (fun _ => 1)]
      exact ite_eq_left_iff.mpr fun h => absurd he h
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, h1, ih hL', List.length_cons, Nat.add_comm]

/-- Handshaking identity for in-degrees: the sum of in-degrees over all vertices equals `|E|`. -/
theorem sum_inDegree (s : HRNState) : ∑ i ∈ s.vertexSet, s.inDegree i = s.edges.length :=
  sum_filter_snd_eq_length s.vertexSet s.edges fun e he => (s.edges_mem e he).2

/-- Handshaking identity for out-degrees: the sum of out-degrees over all vertices equals `|E|`. -/
theorem sum_outDegree (s : HRNState) : ∑ i ∈ s.vertexSet, s.outDegree i = s.edges.length := by
  simpa using s.reverse.sum_inDegree

/-- Total shifted in-degree weight
$\sum_{k \in V_n} (D_k^{\mathrm{in}} + \delta) = |E_n| + \delta |V_n|$. -/
theorem sum_inDegree_add_delta (s : HRNState) (δ : ℝ) :
    ∑ i ∈ s.vertexSet, ((s.inDegree i : ℝ) + δ) =
      (s.edges.length : ℝ) + δ * (s.vertexCount : ℝ) := by
  rw [Finset.sum_add_distrib, ← Nat.cast_sum, s.sum_inDegree, Finset.sum_const, s.card_vertexSet,
    nsmul_eq_mul, mul_comm]

/-- Total shifted out-degree weight
$\sum_{k \in V_n} (D_k^{\mathrm{out}} + \delta) = |E_n| + \delta |V_n|$. -/
theorem sum_outDegree_add_delta (s : HRNState) (δ : ℝ) :
    ∑ i ∈ s.vertexSet, ((s.outDegree i : ℝ) + δ) =
      (s.edges.length : ℝ) + δ * (s.vertexCount : ℝ) := by
  simpa using s.reverse.sum_inDegree_add_delta δ

/-- The number of vertices with in-degree `m` is at most the vertex count. -/
theorem inDegCount_le_vertexCount (s : HRNState) (m : ℕ) : s.inDegCount m ≤ s.vertexCount :=
  (Finset.card_filter_le _ _).trans_eq s.card_vertexSet

/-- The number of vertices with out-degree `m` is at most the vertex count. -/
theorem outDegCount_le_vertexCount (s : HRNState) (m : ℕ) : s.outDegCount m ≤ s.vertexCount := by
  simpa using s.reverse.inDegCount_le_vertexCount m

/-- Partition identity $\sum_{m = 0}^{|E_n|} N_m^{\mathrm{in}} = |V_n|$. -/
theorem sum_inDegCount (s : HRNState) :
    ∑ m ∈ Finset.range (s.edges.length + 1), s.inDegCount m = s.vertexCount := by
  have hmaps : ∀ i ∈ s.vertexSet, s.inDegree i ∈ Finset.range (s.edges.length + 1) :=
    fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (s.inDegree_le_edges_length i))
  simpa [inDegCount, s.card_vertexSet] using
    (Finset.card_eq_sum_card_fiberwise (f := s.inDegree) hmaps).symm

/-- Partition identity $\sum_{m = 0}^{|E_n|} N_m^{\mathrm{out}} = |V_n|$. -/
theorem sum_outDegCount (s : HRNState) :
    ∑ m ∈ Finset.range (s.edges.length + 1), s.outDegCount m = s.vertexCount := by
  simpa using s.reverse.sum_inDegCount

/-- Tail degree count identity
$N_{>m}^{\mathrm{in}} = \sum_{k = m + 1}^{|E_n|} N_k^{\mathrm{in}}$. -/
theorem inDegGtCount_eq_sum (s : HRNState) (m : ℕ) :
    s.inDegGtCount m = ∑ k ∈ Finset.Ico (m + 1) (s.edges.length + 1), s.inDegCount k := by
  let S := s.vertexSet.filter (fun i => m < s.inDegree i)
  have hmaps : ∀ i ∈ S, s.inDegree i ∈ Finset.Ico (m + 1) (s.edges.length + 1) := by
    intro i hi
    simp only [S, Finset.mem_filter] at hi
    exact Finset.mem_Ico.mpr ⟨hi.2, Nat.lt_succ_of_le (s.inDegree_le_edges_length i)⟩
  have hfib : ∀ k ∈ Finset.Ico (m + 1) (s.edges.length + 1),
      (S.filter (fun i => s.inDegree i = k)).card = s.inDegCount k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    congr 1
    ext i
    simp only [S, Finset.mem_filter]
    exact ⟨fun ⟨⟨hi, _⟩, hik⟩ => ⟨hi, hik⟩, fun ⟨hi, hik⟩ => ⟨⟨hi, by omega⟩, hik⟩⟩
  calc
    s.inDegGtCount m = S.card := rfl
    _ = ∑ k ∈ Finset.Ico (m + 1) (s.edges.length + 1),
        (S.filter (fun i => s.inDegree i = k)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ k ∈ Finset.Ico (m + 1) (s.edges.length + 1), s.inDegCount k :=
      Finset.sum_congr rfl hfib

/-- Tail degree count identity
$N_{>m}^{\mathrm{out}} = \sum_{k = m + 1}^{|E_n|} N_k^{\mathrm{out}}$. -/
theorem outDegGtCount_eq_sum (s : HRNState) (m : ℕ) :
    s.outDegGtCount m = ∑ k ∈ Finset.Ico (m + 1) (s.edges.length + 1), s.outDegCount k := by
  simpa using s.reverse.inDegGtCount_eq_sum m

/-- No vertex can have in-degree strictly greater than the total number of edges. -/
theorem inDegGtCount_eq_zero_of_ge (s : HRNState) {m : ℕ} (hm : s.edges.length ≤ m) :
    s.inDegGtCount m = 0 := by
  rw [inDegGtCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact not_lt.mpr ((s.inDegree_le_edges_length i).trans hm)

/-- No vertex can have out-degree strictly greater than the total number of edges. -/
theorem outDegGtCount_eq_zero_of_ge (s : HRNState) {m : ℕ} (hm : s.edges.length ≤ m) :
    s.outDegGtCount m = 0 := by
  simpa using s.reverse.inDegGtCount_eq_zero_of_ge (s.edges_length_reverse ▸ hm)

end HRNState

/-- Decidable equality on `HRNState`. -/
instance instDecidableEqHRNState : DecidableEq HRNState
  | ⟨v₁, e₁, _, _, _⟩, ⟨v₂, e₂, _, _, _⟩ =>
    if hv : v₁ = v₂ then
      if he : e₁ = e₂ then isTrue (by subst hv he; rfl)
      else isFalse (fun h => he (HRNState.mk.inj h).2)
    else isFalse (fun h => hv (HRNState.mk.inj h).1)

/-- Countability of `HRNState` inherited from `ℕ × List (ℕ × ℕ)`. -/
instance instCountableHRNState : Countable HRNState :=
  Function.Injective.countable (f := fun s : HRNState => (s.vertexCount, s.edges))
    (fun a b h => by cases a; cases b; cases h; rfl)

/-- Discrete measurable space structure on `HRNState`. -/
instance instMeasurableSpaceHRNState : MeasurableSpace HRNState := ⊤

/-- Every subset of `HRNState` is measurable. -/
instance instDiscreteMeasurableSpaceHRNState : DiscreteMeasurableSpace HRNState :=
  ⟨fun _ => trivial⟩

/-- Every singleton subset of `HRNState` is measurable. -/
instance instMeasurableSingletonClassHRNState : MeasurableSingletonClass HRNState :=
  ⟨fun _ => trivial⟩

/-- Discrete topology on `HRNState`. -/
instance instTopologicalSpaceHRNState : TopologicalSpace HRNState := ⊥

/-- `HRNState` carries the discrete topology. -/
instance instDiscreteTopologyHRNState : DiscreteTopology HRNState := ⟨rfl⟩

/-- The discrete measurable space on `HRNState` coincides with its Borel $\sigma$-algebra. -/
instance instBorelSpaceHRNState : BorelSpace HRNState :=
  ⟨(borel_eq_top_of_discrete).symm⟩

/-- Initial network state $\mathcal{H}_0$: a single vertex `1` with one self-loop `(1, 1)`. -/
def hrnInitialState : HRNState where
  vertexCount := 1
  edges := [(1, 1)]
  vertexCount_pos := le_rfl
  edges_nonempty := List.cons_ne_nil _ _
  edges_mem := by simp

/-- Canonical `Inhabited` instance on `HRNState` given by `hrnInitialState`. -/
instance instInhabitedHRNState : Inhabited HRNState := ⟨hrnInitialState⟩

@[simp]
theorem vertexCount_hrnInitialState : hrnInitialState.vertexCount = 1 := (rfl)

@[simp]
theorem edges_hrnInitialState : hrnInitialState.edges = [(1, 1)] := (rfl)

@[simp]
theorem inDegree_hrnInitialState (i : ℕ) :
    hrnInitialState.inDegree i = if i = 1 then 1 else 0 := by
  by_cases h : i = 1
  · subst h; simp [HRNState.inDegree, hrnInitialState]
  · simp [HRNState.inDegree, hrnInitialState, h, Ne.symm h]

@[simp]
theorem outDegree_hrnInitialState (i : ℕ) :
    hrnInitialState.outDegree i = if i = 1 then 1 else 0 := by
  by_cases h : i = 1
  · subst h; simp [HRNState.outDegree, hrnInitialState]
  · simp [HRNState.outDegree, hrnInitialState, h, Ne.symm h]

@[simp]
theorem reverse_hrnInitialState : hrnInitialState.reverse = hrnInitialState := by
  ext <;> simp [hrnInitialState, HRNState.reverse]

/-! ### Parameter Space -/

noncomputable section

/-- Parameter tuple
$\bm{\theta} = (\alpha, \beta, \gamma, p, \delta_{\mathrm{in}}, \delta_{\mathrm{out}})$
governing the directed hybrid random network model. -/
@[ext]
structure HRNParams where
  /-- Probability $\alpha \ge 0$ of Scenario 1 (edge from newcomer to existing vertex). -/
  alpha : ℝ
  /-- Probability $\beta \ge 0$ of Scenario 2 (edge between two existing vertices). -/
  beta : ℝ
  /-- Probability $\gamma \ge 0$ of Scenario 3 (edge from existing vertex to newcomer). -/
  gamma : ℝ
  /-- Preferential attachment mixture weight $p \in [0, 1]$. -/
  p : ℝ
  /-- Positive in-degree preferential attachment offset $\delta_{\mathrm{in}} > 0$. -/
  deltaIn : ℝ
  /-- Positive out-degree preferential attachment offset $\delta_{\mathrm{out}} > 0$. -/
  deltaOut : ℝ
  /-- Nonnegativity of $\alpha$. -/
  alpha_nonneg : 0 ≤ alpha
  /-- Nonnegativity of $\beta$. -/
  beta_nonneg : 0 ≤ beta
  /-- Nonnegativity of $\gamma$. -/
  gamma_nonneg : 0 ≤ gamma
  /-- Scenario probabilities sum to $1$: $\alpha + \beta + \gamma = 1$. -/
  sum_scenarios : alpha + beta + gamma = 1
  /-- Lower bound $0 \le p$. -/
  p_nonneg : 0 ≤ p
  /-- Upper bound $p \le 1$. -/
  p_le_one : p ≤ 1
  /-- Strict positivity $\delta_{\mathrm{in}} > 0$. -/
  deltaIn_pos : 0 < deltaIn
  /-- Strict positivity $\delta_{\mathrm{out}} > 0$. -/
  deltaOut_pos : 0 < deltaOut

namespace HRNParams

theorem alpha_le_one (θ : HRNParams) : θ.alpha ≤ 1 := by
  linarith [θ.beta_nonneg, θ.gamma_nonneg, θ.sum_scenarios]

theorem beta_le_one (θ : HRNParams) : θ.beta ≤ 1 := by
  linarith [θ.alpha_nonneg, θ.gamma_nonneg, θ.sum_scenarios]

theorem gamma_le_one (θ : HRNParams) : θ.gamma ≤ 1 := by
  linarith [θ.alpha_nonneg, θ.beta_nonneg, θ.sum_scenarios]

theorem one_sub_beta_eq (θ : HRNParams) : 1 - θ.beta = θ.alpha + θ.gamma := by
  linarith [θ.sum_scenarios]

theorem one_sub_beta_nonneg (θ : HRNParams) : 0 ≤ 1 - θ.beta := by
  linarith [θ.beta_le_one]

theorem one_sub_beta_pos (θ : HRNParams) (hβ : θ.beta < 1) : 0 < 1 - θ.beta := by
  linarith

theorem one_sub_p_nonneg (θ : HRNParams) : 0 ≤ 1 - θ.p := by
  linarith [θ.p_le_one]

theorem alpha_add_beta_nonneg (θ : HRNParams) : 0 ≤ θ.alpha + θ.beta := by
  linarith [θ.alpha_nonneg, θ.beta_nonneg]

theorem alpha_add_beta_le_one (θ : HRNParams) : θ.alpha + θ.beta ≤ 1 := by
  linarith [θ.gamma_nonneg, θ.sum_scenarios]

theorem beta_add_gamma_nonneg (θ : HRNParams) : 0 ≤ θ.beta + θ.gamma := by
  linarith [θ.beta_nonneg, θ.gamma_nonneg]

theorem beta_add_gamma_le_one (θ : HRNParams) : θ.beta + θ.gamma ≤ 1 := by
  linarith [θ.alpha_nonneg, θ.sum_scenarios]

/-- Dual parameter tuple exchanging in-degree and out-degree roles
($\alpha \leftrightarrow \gamma$ and
$\delta_{\mathrm{in}} \leftrightarrow \delta_{\mathrm{out}}$). -/
def swapInOut (θ : HRNParams) : HRNParams where
  alpha := θ.gamma
  beta := θ.beta
  gamma := θ.alpha
  p := θ.p
  deltaIn := θ.deltaOut
  deltaOut := θ.deltaIn
  alpha_nonneg := θ.gamma_nonneg
  beta_nonneg := θ.beta_nonneg
  gamma_nonneg := θ.alpha_nonneg
  sum_scenarios := by linarith [θ.sum_scenarios]
  p_nonneg := θ.p_nonneg
  p_le_one := θ.p_le_one
  deltaIn_pos := θ.deltaOut_pos
  deltaOut_pos := θ.deltaIn_pos

@[simp]
theorem swapInOut_alpha (θ : HRNParams) : θ.swapInOut.alpha = θ.gamma := by simp [swapInOut]

@[simp]
theorem swapInOut_beta (θ : HRNParams) : θ.swapInOut.beta = θ.beta := by simp [swapInOut]

@[simp]
theorem swapInOut_gamma (θ : HRNParams) : θ.swapInOut.gamma = θ.alpha := by simp [swapInOut]

@[simp]
theorem swapInOut_p (θ : HRNParams) : θ.swapInOut.p = θ.p := by simp [swapInOut]

@[simp]
theorem swapInOut_deltaIn (θ : HRNParams) : θ.swapInOut.deltaIn = θ.deltaOut := by simp [swapInOut]

@[simp]
theorem swapInOut_deltaOut (θ : HRNParams) : θ.swapInOut.deltaOut = θ.deltaIn := by simp [swapInOut]

@[simp]
theorem swapInOut_swapInOut (θ : HRNParams) : θ.swapInOut.swapInOut = θ := by
  ext <;> simp

/-- Asymptotic in-degree growth exponent
$C_1 = \frac{(\alpha + \beta)p}{1 + \delta_{\mathrm{in}}(1 - \beta)}$. -/
def growthExpIn (θ : HRNParams) : ℝ :=
  (θ.alpha + θ.beta) * θ.p / (1 + θ.deltaIn * (1 - θ.beta))

theorem growthExpIn_def (θ : HRNParams) :
    θ.growthExpIn = (θ.alpha + θ.beta) * θ.p / (1 + θ.deltaIn * (1 - θ.beta)) := (rfl)

/-- Asymptotic out-degree growth exponent
$C_2 = \frac{(\beta + \gamma)p}{1 + \delta_{\mathrm{out}}(1 - \beta)}$. -/
def growthExpOut (θ : HRNParams) : ℝ :=
  (θ.beta + θ.gamma) * θ.p / (1 + θ.deltaOut * (1 - θ.beta))

theorem growthExpOut_def (θ : HRNParams) :
    θ.growthExpOut = (θ.beta + θ.gamma) * θ.p / (1 + θ.deltaOut * (1 - θ.beta)) := (rfl)

/-- The in-degree growth exponent $C_1$ is nonnegative. -/
theorem growthExpIn_nonneg (θ : HRNParams) : 0 ≤ θ.growthExpIn := by
  have h1 : 0 ≤ (θ.alpha + θ.beta) * θ.p := mul_nonneg θ.alpha_add_beta_nonneg θ.p_nonneg
  have h2 : 0 ≤ 1 + θ.deltaIn * (1 - θ.beta) := by
    have := mul_nonneg θ.deltaIn_pos.le θ.one_sub_beta_nonneg; linarith
  exact div_nonneg h1 h2

/-- The in-degree growth exponent $C_1$ is at most $1$. -/
theorem growthExpIn_le_one (θ : HRNParams) : θ.growthExpIn ≤ 1 := by
  have hnum : (θ.alpha + θ.beta) * θ.p ≤ 1 := by
    simpa using mul_le_mul θ.alpha_add_beta_le_one θ.p_le_one θ.p_nonneg zero_le_one
  have hden : 1 ≤ 1 + θ.deltaIn * (1 - θ.beta) := by
    have := mul_nonneg θ.deltaIn_pos.le θ.one_sub_beta_nonneg; linarith
  exact (div_le_one (by linarith)).mpr (hnum.trans hden)

/-- Whenever $\beta < 1$, the in-degree growth exponent satisfies $C_1 < 1$. -/
theorem growthExpIn_lt_one (θ : HRNParams) (hβ : θ.beta < 1) : θ.growthExpIn < 1 := by
  have hnum : (θ.alpha + θ.beta) * θ.p ≤ 1 := by
    simpa using mul_le_mul θ.alpha_add_beta_le_one θ.p_le_one θ.p_nonneg zero_le_one
  have hdelta : 0 < θ.deltaIn * (1 - θ.beta) := mul_pos θ.deltaIn_pos (θ.one_sub_beta_pos hβ)
  exact (div_lt_one (by linarith)).mpr (hnum.trans_lt (by linarith))

/-- Whenever $p < 1$, the in-degree growth exponent satisfies $C_1 < 1$. -/
theorem growthExpIn_lt_one_of_p_lt_one (θ : HRNParams) (hp : θ.p < 1) : θ.growthExpIn < 1 := by
  have hnum : (θ.alpha + θ.beta) * θ.p < 1 :=
    (mul_le_mul_of_nonneg_right θ.alpha_add_beta_le_one θ.p_nonneg).trans_lt (by simpa using hp)
  have hden : 1 ≤ 1 + θ.deltaIn * (1 - θ.beta) := by
    have := mul_nonneg θ.deltaIn_pos.le θ.one_sub_beta_nonneg; linarith
  exact (div_lt_one (by linarith)).mpr (hnum.trans_le hden)

/-- The out-degree growth exponent $C_2$ equals $C_1$ under in/out parameter duality. -/
theorem growthExpOut_eq_swapInOut (θ : HRNParams) : θ.growthExpOut = θ.swapInOut.growthExpIn := by
  simp [growthExpOut, growthExpIn, add_comm]

/-- The out-degree growth exponent $C_2$ is nonnegative. -/
theorem growthExpOut_nonneg (θ : HRNParams) : 0 ≤ θ.growthExpOut := by
  rw [θ.growthExpOut_eq_swapInOut]; exact θ.swapInOut.growthExpIn_nonneg

/-- Whenever $\beta < 1$, the out-degree growth exponent satisfies $C_2 < 1$. -/
theorem growthExpOut_lt_one (θ : HRNParams) (hβ : θ.beta < 1) : θ.growthExpOut < 1 := by
  rw [θ.growthExpOut_eq_swapInOut]; exact θ.swapInOut.growthExpIn_lt_one hβ

/-- Adding uniform attachment ($p < 1$) strictly reduces the in-degree growth exponent compared
with pure preferential attachment ($p = 1$) whenever $\alpha + \beta > 0$. -/
theorem growthExpIn_strictMono_p (θ : HRNParams) (hab : 0 < θ.alpha + θ.beta) (hp : θ.p < 1) :
    θ.growthExpIn <
      ({ θ with p := 1, p_nonneg := zero_le_one, p_le_one := le_rfl } : HRNParams).growthExpIn := by
  simp only [growthExpIn]
  have hden : 0 < 1 + θ.deltaIn * (1 - θ.beta) := by
    have := mul_nonneg θ.deltaIn_pos.le θ.one_sub_beta_nonneg; linarith
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hp hab) hden

/-- Effective shifted in-degree offset
$\tilde{\delta}_{\mathrm{in}} = \frac{\delta_{\mathrm{in}}}{p} + \frac{1 - p}{p(1 - \beta)}$. -/
def tildeDeltaIn (θ : HRNParams) : ℝ := θ.deltaIn / θ.p + (1 - θ.p) / (θ.p * (1 - θ.beta))

theorem tildeDeltaIn_def (θ : HRNParams) :
    θ.tildeDeltaIn = θ.deltaIn / θ.p + (1 - θ.p) / (θ.p * (1 - θ.beta)) := (rfl)

/-- Effective shifted out-degree offset
$\tilde{\delta}_{\mathrm{out}} = \frac{\delta_{\mathrm{out}}}{p} + \frac{1 - p}{p(1 - \beta)}$. -/
def tildeDeltaOut (θ : HRNParams) : ℝ := θ.deltaOut / θ.p + (1 - θ.p) / (θ.p * (1 - θ.beta))

theorem tildeDeltaOut_def (θ : HRNParams) :
    θ.tildeDeltaOut = θ.deltaOut / θ.p + (1 - θ.p) / (θ.p * (1 - θ.beta)) := (rfl)

/-- The shifted out-degree offset equals the shifted in-degree offset under parameter duality. -/
theorem tildeDeltaOut_eq_swapInOut (θ : HRNParams) :
    θ.tildeDeltaOut = θ.swapInOut.tildeDeltaIn := by
  simp [tildeDeltaOut, tildeDeltaIn]

/-- For $p > 0$ and $\beta < 1$, the shifted offset $\tilde{\delta}_{\mathrm{in}}$ is strictly
positive. -/
theorem tildeDeltaIn_pos (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    0 < θ.tildeDeltaIn := by
  unfold tildeDeltaIn
  have h1 : 0 < θ.deltaIn / θ.p := div_pos θ.deltaIn_pos hp
  have h2 : 0 ≤ (1 - θ.p) / (θ.p * (1 - θ.beta)) :=
    div_nonneg θ.one_sub_p_nonneg (mul_pos hp (θ.one_sub_beta_pos hβ)).le
  linarith

/-- Exact algebraic relation
$p(\tilde{\delta}_{\mathrm{in}} - \delta_{\mathrm{in}}) =
\frac{(1 - p)(1 + \delta_{\mathrm{in}}(1 - \beta))}{1 - \beta}$. -/
theorem p_mul_tildeDeltaIn_sub_deltaIn (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    θ.p * (θ.tildeDeltaIn - θ.deltaIn) =
      (1 - θ.p) * (1 + θ.deltaIn * (1 - θ.beta)) / (1 - θ.beta) := by
  have hp_ne : θ.p ≠ 0 := hp.ne'
  have hβ_ne : 1 - θ.beta ≠ 0 := (θ.one_sub_beta_pos hβ).ne'
  unfold tildeDeltaIn; field_simp [hp_ne, hβ_ne]; ring

/-- For $p > 0$ and $\beta < 1$, the shifted offset satisfies
$\delta_{\mathrm{in}} \le \tilde{\delta}_{\mathrm{in}}$. -/
theorem deltaIn_le_tildeDeltaIn (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    θ.deltaIn ≤ θ.tildeDeltaIn := by
  have hdiff : 0 ≤ θ.p * (θ.tildeDeltaIn - θ.deltaIn) := by
    rw [θ.p_mul_tildeDeltaIn_sub_deltaIn hp hβ]
    have h2 : 0 ≤ 1 + θ.deltaIn * (1 - θ.beta) := by
      have := mul_nonneg θ.deltaIn_pos.le θ.one_sub_beta_nonneg; linarith
    exact div_nonneg (mul_nonneg θ.one_sub_p_nonneg h2) (θ.one_sub_beta_pos hβ).le
  linarith [nonneg_of_mul_nonneg_right hdiff hp]

end HRNParams

/-- Concrete benchmark parameter choice
$(\alpha, \beta, \gamma, p, \delta_{\mathrm{in}}, \delta_{\mathrm{out}}) =
(0.1, 0.8, 0.1, 0.8, 1.3, 0.7)$ from the simulation study. -/
def benchmarkParams : HRNParams where
  alpha := 1 / 10; beta := 4 / 5; gamma := 1 / 10
  p := 4 / 5; deltaIn := 13 / 10; deltaOut := 7 / 10
  alpha_nonneg := (by norm_num); beta_nonneg := (by norm_num); gamma_nonneg := (by norm_num)
  sum_scenarios := (by norm_num); p_nonneg := (by norm_num); p_le_one := (by norm_num)
  deltaIn_pos := (by norm_num); deltaOut_pos := (by norm_num)

@[simp] theorem benchmarkParams_alpha : benchmarkParams.alpha = 1 / 10 := by rfl
@[simp] theorem benchmarkParams_beta : benchmarkParams.beta = 4 / 5 := by rfl
@[simp] theorem benchmarkParams_gamma : benchmarkParams.gamma = 1 / 10 := by rfl
@[simp] theorem benchmarkParams_p : benchmarkParams.p = 4 / 5 := by rfl
@[simp] theorem benchmarkParams_deltaIn : benchmarkParams.deltaIn = 13 / 10 := by rfl
@[simp] theorem benchmarkParams_deltaOut : benchmarkParams.deltaOut = 7 / 10 := by rfl

/-- Canonical `Inhabited` instance on `HRNParams` given by `benchmarkParams`. -/
instance instInhabitedHRNParams : Inhabited HRNParams := ⟨benchmarkParams⟩

/-! ### Attachment Probabilities and Single-Step Transitions -/

/-- Hybrid attachment probability for choosing existing node `i` as the target of a new edge
(mixing preferential attachment by in-degree with uniform selection). -/
def inAttachProb (θ : HRNParams) (s : HRNState) (i : ℕ) : ℝ :=
  θ.p * (((s.inDegree i : ℝ) + θ.deltaIn) /
    ∑ k ∈ s.vertexSet, ((s.inDegree k : ℝ) + θ.deltaIn)) +
  (1 - θ.p) * (1 / (s.vertexCount : ℝ))

/-- Hybrid attachment probability for choosing existing node `j` as the source of a new edge
(mixing preferential attachment by out-degree with uniform selection). -/
def outAttachProb (θ : HRNParams) (s : HRNState) (j : ℕ) : ℝ :=
  θ.p * (((s.outDegree j : ℝ) + θ.deltaOut) /
    ∑ k ∈ s.vertexSet, ((s.outDegree k : ℝ) + θ.deltaOut)) +
  (1 - θ.p) * (1 / (s.vertexCount : ℝ))

/-- Simplified closed-form denominator for `inAttachProb` using the handshaking identity. -/
theorem inAttachProb_eq (θ : HRNParams) (s : HRNState) (i : ℕ) :
    inAttachProb θ s i =
      θ.p * (((s.inDegree i : ℝ) + θ.deltaIn) /
        ((s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ))) +
      (1 - θ.p) * (1 / (s.vertexCount : ℝ)) := by
  rw [inAttachProb, s.sum_inDegree_add_delta]

/-- Simplified closed-form denominator for `outAttachProb` using the handshaking identity. -/
theorem outAttachProb_eq (θ : HRNParams) (s : HRNState) (j : ℕ) :
    outAttachProb θ s j =
      θ.p * (((s.outDegree j : ℝ) + θ.deltaOut) /
        ((s.edges.length : ℝ) + θ.deltaOut * (s.vertexCount : ℝ))) +
      (1 - θ.p) * (1 / (s.vertexCount : ℝ)) := by
  rw [outAttachProb, s.sum_outDegree_add_delta]

/-- Reversing edges swaps `inAttachProb` and `outAttachProb` along `HRNParams.swapInOut`. -/
theorem inAttachProb_reverse (θ : HRNParams) (s : HRNState) (i : ℕ) :
    inAttachProb θ s.reverse i = outAttachProb θ.swapInOut s i := by
  simp [inAttachProb_eq, outAttachProb_eq]

/-- Reversing edges swaps `outAttachProb` and `inAttachProb` along `HRNParams.swapInOut`. -/
theorem outAttachProb_reverse (θ : HRNParams) (s : HRNState) (j : ℕ) :
    outAttachProb θ s.reverse j = inAttachProb θ.swapInOut s j := by
  simp [inAttachProb_eq, outAttachProb_eq]

/-- Every hybrid in-attachment probability is nonnegative. -/
theorem inAttachProb_nonneg (θ : HRNParams) (s : HRNState) (i : ℕ) :
    0 ≤ inAttachProb θ s i := by
  rw [inAttachProb_eq]
  have hnum : 0 ≤ (s.inDegree i : ℝ) + θ.deltaIn := by positivity [θ.deltaIn_pos]
  have hden : 0 ≤ (s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ) := by
    positivity [θ.deltaIn_pos]
  exact add_nonneg (mul_nonneg θ.p_nonneg (div_nonneg hnum hden))
    (mul_nonneg θ.one_sub_p_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)))

/-- Every hybrid out-attachment probability is nonnegative. -/
theorem outAttachProb_nonneg (θ : HRNParams) (s : HRNState) (j : ℕ) :
    0 ≤ outAttachProb θ s j := by
  have h := inAttachProb_reverse θ.swapInOut s j
  rw [θ.swapInOut_swapInOut] at h
  rw [← h]
  exact inAttachProb_nonneg θ.swapInOut s.reverse j

/-- The hybrid in-attachment probabilities sum to `1` over `s.vertexSet`. -/
theorem sum_inAttachProb (θ : HRNParams) (s : HRNState) :
    ∑ i ∈ s.vertexSet, inAttachProb θ s i = 1 := by
  have hv_pos : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hv_ne : (s.vertexCount : ℝ) ≠ 0 := hv_pos.ne'
  have hden_pos : 0 < (s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ) := by
    have h1 : (0 : ℝ) < s.edges.length := Nat.cast_pos.mpr s.edges_length_pos
    have h2 : 0 < θ.deltaIn * (s.vertexCount : ℝ) := mul_pos θ.deltaIn_pos hv_pos
    linarith
  have hden_ne : (s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ) ≠ 0 := hden_pos.ne'
  simp_rw [inAttachProb_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    s.sum_inDegree_add_delta, Finset.sum_const, s.card_vertexSet, nsmul_eq_mul]
  field_simp [hv_ne, hden_ne]
  ring

/-- The hybrid out-attachment probabilities sum to `1` over `s.vertexSet`. -/
theorem sum_outAttachProb (θ : HRNParams) (s : HRNState) :
    ∑ j ∈ s.vertexSet, outAttachProb θ s j = 1 := by
  have h : ∀ j, outAttachProb θ s j = inAttachProb θ.swapInOut s.reverse j := by
    intro j
    simpa using (inAttachProb_reverse θ.swapInOut s j).symm
  simp_rw [h]
  exact sum_inAttachProb θ.swapInOut s.reverse

/-- Discrete choice made at a single evolutionary step from state `s`:
* `sc1 i`: Scenario 1, adding newcomer $|V| + 1$ with an edge $(|V| + 1, i)$ to $i \in V$;
* `sc2 j i`: Scenario 2, adding an edge $(j, i)$ between existing vertices $j, i \in V$;
* `sc3 j`: Scenario 3, adding newcomer $|V| + 1$ with an edge $(j, |V| + 1)$ from $j \in V$. -/
inductive StepChoice (s : HRNState) where
  | sc1 (i : ↥s.vertexSet)
  | sc2 (j i : ↥s.vertexSet)
  | sc3 (j : ↥s.vertexSet)

/-- Equivalence decomposing `StepChoice s` into a sum of finite vertex/pair types. -/
def StepChoice.equivSum (s : HRNState) :
    StepChoice s ≃ (↥s.vertexSet ⊕ (↥s.vertexSet × ↥s.vertexSet) ⊕ ↥s.vertexSet) where
  toFun
    | .sc1 i => Sum.inl i
    | .sc2 j i => Sum.inr (Sum.inl (j, i))
    | .sc3 j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl i => .sc1 i
    | Sum.inr (Sum.inl (j, i)) => .sc2 j i
    | Sum.inr (Sum.inr j) => .sc3 j
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with i | ⟨j, i⟩ | j <;> rfl

/-- Decidable equality on `StepChoice s`. -/
instance instDecidableEqStepChoice (s : HRNState) : DecidableEq (StepChoice s) :=
  fun a b => decidable_of_iff (StepChoice.equivSum s a = StepChoice.equivSum s b)
    ⟨fun h => (StepChoice.equivSum s).injective h, congrArg (StepChoice.equivSum s)⟩

/-- Finiteness of `StepChoice s` for any state `s`. -/
instance instFintypeStepChoice (s : HRNState) : Fintype (StepChoice s) :=
  Fintype.ofEquiv _ (StepChoice.equivSum s).symm

/-- Discrete measurable space structure on `StepChoice s`. -/
instance instMeasurableSpaceStepChoice (s : HRNState) : MeasurableSpace (StepChoice s) := ⊤

/-- Every singleton subset of `StepChoice s` is measurable. -/
instance instMeasurableSingletonClassStepChoice (s : HRNState) :
    MeasurableSingletonClass (StepChoice s) :=
  ⟨fun _ => trivial⟩

/-- Splitting a finite sum over `StepChoice s` into the three scenario sums. -/
private theorem sum_stepChoice (s : HRNState) {M : Type*} [AddCommMonoid M]
    (f : StepChoice s → M) :
    ∑ c : StepChoice s, f c =
      (∑ i : ↥s.vertexSet, f (.sc1 i)) +
      (∑ j : ↥s.vertexSet, ∑ i : ↥s.vertexSet, f (.sc2 j i)) +
      (∑ j : ↥s.vertexSet, f (.sc3 j)) := by
  rw [Fintype.sum_equiv (StepChoice.equivSum s) f
    (fun x => f ((StepChoice.equivSum s).symm x)) (fun c => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [StepChoice.equivSum, Equiv.coe_fn_symm_mk, add_assoc]

/-- Dual step choice under edge reversal, swapping `sc1 ↔ sc3` and transposing `sc2`. -/
def StepChoice.reverse {s : HRNState} : StepChoice s → StepChoice s.reverse
  | .sc1 i => .sc3 ⟨i.1, i.2⟩
  | .sc2 j i => .sc2 ⟨i.1, i.2⟩ ⟨j.1, j.2⟩
  | .sc3 j => .sc1 ⟨j.1, j.2⟩

private def stepVertexCount (s : HRNState) : StepChoice s → ℕ
  | .sc1 _ => s.vertexCount + 1
  | .sc2 _ _ => s.vertexCount
  | .sc3 _ => s.vertexCount + 1

private def stepEdge (s : HRNState) : StepChoice s → ℕ × ℕ
  | .sc1 i => (s.vertexCount + 1, i.1)
  | .sc2 j i => (j.1, i.1)
  | .sc3 j => (j.1, s.vertexCount + 1)

private theorem stepEdge_injective (s : HRNState) : Function.Injective (stepEdge s) := by
  intro c₁ c₂ h
  cases c₁ with
  | sc1 i₁ =>
    cases c₂ with
    | sc1 i₂ =>
      simp only [stepEdge, Prod.mk.injEq, true_and] at h
      exact congrArg StepChoice.sc1 (Subtype.ext h)
    | sc2 j₂ i₂ =>
      have := (Finset.mem_Icc.mp j₂.2).2; simp only [stepEdge, Prod.mk.injEq] at h; omega
    | sc3 j₂ =>
      have := (Finset.mem_Icc.mp j₂.2).2; simp only [stepEdge, Prod.mk.injEq] at h; omega
  | sc2 j₁ i₁ =>
    cases c₂ with
    | sc1 i₂ =>
      have := (Finset.mem_Icc.mp j₁.2).2; simp only [stepEdge, Prod.mk.injEq] at h; omega
    | sc2 j₂ i₂ =>
      simp only [stepEdge, Prod.mk.injEq] at h
      exact congrArg₂ StepChoice.sc2 (Subtype.ext h.1) (Subtype.ext h.2)
    | sc3 j₂ =>
      have := (Finset.mem_Icc.mp i₁.2).2; simp only [stepEdge, Prod.mk.injEq] at h; omega
  | sc3 j₁ =>
    cases c₂ with
    | sc1 i₂ =>
      have := (Finset.mem_Icc.mp j₁.2).2; simp only [stepEdge, Prod.mk.injEq] at h; omega
    | sc2 j₂ i₂ =>
      have := (Finset.mem_Icc.mp i₂.2).2; simp only [stepEdge, Prod.mk.injEq] at h; omega
    | sc3 j₂ =>
      simp only [stepEdge, Prod.mk.injEq, and_true] at h
      exact congrArg StepChoice.sc3 (Subtype.ext h)

/-- Deterministic state transition `applyStep s c` executing step choice `c` from state `s`. -/
def applyStep (s : HRNState) (c : StepChoice s) : HRNState where
  vertexCount := stepVertexCount s c
  edges := s.edges ++ [stepEdge s c]
  vertexCount_pos := by
    cases c with
    | sc1 _ => exact Nat.le_add_right_of_le s.vertexCount_pos
    | sc2 _ _ => exact s.vertexCount_pos
    | sc3 _ => exact Nat.le_add_right_of_le s.vertexCount_pos
  edges_nonempty := by simp
  edges_mem := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · have hm := s.edges_mem e he
      cases c <;> simp only [stepVertexCount]
      · exact ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm.1).1,
          Nat.le_succ_of_le (Finset.mem_Icc.mp hm.1).2⟩,
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm.2).1,
          Nat.le_succ_of_le (Finset.mem_Icc.mp hm.2).2⟩⟩
      · exact hm
      · exact ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm.1).1,
          Nat.le_succ_of_le (Finset.mem_Icc.mp hm.1).2⟩,
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm.2).1,
          Nat.le_succ_of_le (Finset.mem_Icc.mp hm.2).2⟩⟩
    · simp only [List.mem_singleton] at he
      subst he
      cases c with
      | sc1 i =>
        have hi := Finset.mem_Icc.mp i.2
        exact ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, le_rfl⟩,
          Finset.mem_Icc.mpr ⟨hi.1, Nat.le_succ_of_le hi.2⟩⟩
      | sc2 j i => exact ⟨j.2, i.2⟩
      | sc3 j =>
        have hj := Finset.mem_Icc.mp j.2
        exact ⟨Finset.mem_Icc.mpr ⟨hj.1, Nat.le_succ_of_le hj.2⟩,
          Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, le_rfl⟩⟩

/-- Different step choices from the same state `s` always produce distinct successor states. -/
theorem applyStep_injective (s : HRNState) : Function.Injective (applyStep s) := by
  intro c₁ c₂ h
  have hedges : (applyStep s c₁).edges = (applyStep s c₂).edges := congrArg HRNState.edges h
  simp only [applyStep, List.append_cancel_left_eq, List.cons.injEq, and_true] at hedges
  exact stepEdge_injective s hedges

/-- Edge reversal commutes with `applyStep` via `StepChoice.reverse`. -/
theorem applyStep_reverse (s : HRNState) (c : StepChoice s) :
    (applyStep s c).reverse = applyStep s.reverse c.reverse := by
  cases c <;> ext <;>
    simp [applyStep, stepVertexCount, stepEdge, HRNState.reverse, StepChoice.reverse]

@[simp]
theorem vertexCount_applyStep_sc1 (s : HRNState) (i : ↥s.vertexSet) :
    (applyStep s (.sc1 i)).vertexCount = s.vertexCount + 1 := by simp [applyStep, stepVertexCount]

@[simp]
theorem vertexCount_applyStep_sc2 (s : HRNState) (j i : ↥s.vertexSet) :
    (applyStep s (.sc2 j i)).vertexCount = s.vertexCount := by simp [applyStep, stepVertexCount]

@[simp]
theorem vertexCount_applyStep_sc3 (s : HRNState) (j : ↥s.vertexSet) :
    (applyStep s (.sc3 j)).vertexCount = s.vertexCount + 1 := by simp [applyStep, stepVertexCount]

@[simp]
theorem vertexSet_applyStep_sc1 (s : HRNState) (i : ↥s.vertexSet) :
    (applyStep s (.sc1 i)).vertexSet = insert (s.vertexCount + 1) s.vertexSet := by
  ext k
  simp only [HRNState.vertexSet, vertexCount_applyStep_sc1, Finset.mem_Icc, Finset.mem_insert]
  omega

@[simp]
theorem vertexSet_applyStep_sc2 (s : HRNState) (j i : ↥s.vertexSet) :
    (applyStep s (.sc2 j i)).vertexSet = s.vertexSet := by
  simp [HRNState.vertexSet]

@[simp]
theorem vertexSet_applyStep_sc3 (s : HRNState) (j : ↥s.vertexSet) :
    (applyStep s (.sc3 j)).vertexSet = insert (s.vertexCount + 1) s.vertexSet := by
  ext k
  simp only [HRNState.vertexSet, vertexCount_applyStep_sc3, Finset.mem_Icc, Finset.mem_insert]
  omega

@[simp]
theorem edges_applyStep_sc1 (s : HRNState) (i : ↥s.vertexSet) :
    (applyStep s (.sc1 i)).edges = s.edges ++ [(s.vertexCount + 1, i.1)] := by
  simp [applyStep, stepEdge]

@[simp]
theorem edges_applyStep_sc2 (s : HRNState) (j i : ↥s.vertexSet) :
    (applyStep s (.sc2 j i)).edges = s.edges ++ [(j.1, i.1)] := by
  simp [applyStep, stepEdge]

@[simp]
theorem edges_applyStep_sc3 (s : HRNState) (j : ↥s.vertexSet) :
    (applyStep s (.sc3 j)).edges = s.edges ++ [(j.1, s.vertexCount + 1)] := by
  simp [applyStep, stepEdge]

@[simp]
theorem edges_length_applyStep (s : HRNState) (c : StepChoice s) :
    (applyStep s c).edges.length = s.edges.length + 1 := by
  cases c <;> simp

@[simp]
theorem inDegree_applyStep_sc1 (s : HRNState) (i : ↥s.vertexSet) (k : ℕ) :
    (applyStep s (.sc1 i)).inDegree k = s.inDegree k + if i.1 = k then 1 else 0 := by
  by_cases h : i.1 = k <;> simp [HRNState.inDegree, h]

@[simp]
theorem inDegree_applyStep_sc2 (s : HRNState) (j i : ↥s.vertexSet) (k : ℕ) :
    (applyStep s (.sc2 j i)).inDegree k = s.inDegree k + if i.1 = k then 1 else 0 := by
  by_cases h : i.1 = k <;> simp [HRNState.inDegree, h]

@[simp]
theorem inDegree_applyStep_sc3 (s : HRNState) (j : ↥s.vertexSet) (k : ℕ) :
    (applyStep s (.sc3 j)).inDegree k =
      s.inDegree k + if s.vertexCount + 1 = k then 1 else 0 := by
  by_cases h : s.vertexCount + 1 = k <;> simp [HRNState.inDegree, h]

@[simp]
theorem outDegree_applyStep_sc1 (s : HRNState) (i : ↥s.vertexSet) (k : ℕ) :
    (applyStep s (.sc1 i)).outDegree k =
      s.outDegree k + if s.vertexCount + 1 = k then 1 else 0 := by
  by_cases h : s.vertexCount + 1 = k <;> simp [HRNState.outDegree, h]

@[simp]
theorem outDegree_applyStep_sc2 (s : HRNState) (j i : ↥s.vertexSet) (k : ℕ) :
    (applyStep s (.sc2 j i)).outDegree k = s.outDegree k + if j.1 = k then 1 else 0 := by
  by_cases h : j.1 = k <;> simp [HRNState.outDegree, h]

@[simp]
theorem outDegree_applyStep_sc3 (s : HRNState) (j : ↥s.vertexSet) (k : ℕ) :
    (applyStep s (.sc3 j)).outDegree k = s.outDegree k + if j.1 = k then 1 else 0 := by
  by_cases h : j.1 = k <;> simp [HRNState.outDegree, h]

private theorem card_filter_vertexSet_split (s s' : HRNState) (i : ↥s.vertexSet) (m : ℕ)
    (hagree : ∀ k ∈ s.vertexSet, k ≠ i.1 → s'.inDegree k = s.inDegree k) :
    (s.vertexSet.filter (fun k => s'.inDegree k = m)).card +
        (if s.inDegree i.1 = m then 1 else 0) =
      s.inDegCount m + (if s'.inDegree i.1 = m then 1 else 0) := by
  classical
  have hins : insert i.1 (s.vertexSet.erase i.1) = s.vertexSet := Finset.insert_erase i.2
  have hsplit : ∀ d : ℕ → ℕ, (s.vertexSet.filter (fun k => d k = m)).card =
      ((s.vertexSet.erase i.1).filter (fun k => d k = m)).card + if d i.1 = m then 1 else 0 := by
    intro d
    conv_lhs => rw [← hins]
    rw [Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_of_notMem (by simp)
    · rfl
  have herase : ((s.vertexSet.erase i.1).filter (fun k => s'.inDegree k = m)) =
      (s.vertexSet.erase i.1).filter (fun k => s.inDegree k = m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨hne, hk⟩, hd⟩ => ⟨⟨hne, hk⟩, hagree k hk hne ▸ hd⟩,
      fun ⟨⟨hne, hk⟩, hd⟩ => ⟨⟨hne, hk⟩, (hagree k hk hne).symm ▸ hd⟩⟩
  rw [hsplit s'.inDegree, HRNState.inDegCount, hsplit s.inDegree, herase]
  omega

/-- Exact in-degree count update under Scenario 1. -/
theorem inDegCount_applyStep_sc1 (s : HRNState) (i : ↥s.vertexSet) (m : ℕ) :
    (applyStep s (.sc1 i)).inDegCount m =
      s.inDegCount m + (if m = 0 then 1 else 0) +
        (if s.inDegree i.1 + 1 = m then 1 else 0) -
        (if s.inDegree i.1 = m then 1 else 0) := by
  classical
  have hnew_not_mem : s.vertexCount + 1 ∉ s.vertexSet := by
    simp only [HRNState.mem_vertexSet_iff]; omega
  have hnew_deg : (applyStep s (.sc1 i)).inDegree (s.vertexCount + 1) = 0 := by
    have hne : i.1 ≠ s.vertexCount + 1 := fun h => hnew_not_mem (h ▸ i.2)
    simp [s.inDegree_eq_zero_of_not_mem hnew_not_mem, hne]
  have hsplit : (applyStep s (.sc1 i)).inDegCount m =
      (s.vertexSet.filter (fun k => (applyStep s (.sc1 i)).inDegree k = m)).card +
        (if m = 0 then 1 else 0) := by
    simp only [HRNState.inDegCount, vertexSet_applyStep_sc1, Finset.filter_insert, hnew_deg]
    by_cases hm : m = 0
    · subst hm; simp [Finset.card_insert_of_notMem, hnew_not_mem]
    · have h0 : ¬ (0 = m) := Ne.symm hm
      simp [hm, h0]
  have hbase := card_filter_vertexSet_split s (applyStep s (.sc1 i)) i m
    (fun k _ hne => by have hnk : i.1 ≠ k := Ne.symm hne; simp [hnk])
  have hi_deg : (applyStep s (.sc1 i)).inDegree i.1 = s.inDegree i.1 + 1 := by simp
  rw [hi_deg] at hbase
  omega

/-- Exact in-degree count update under Scenario 2. -/
theorem inDegCount_applyStep_sc2 (s : HRNState) (j i : ↥s.vertexSet) (m : ℕ) :
    (applyStep s (.sc2 j i)).inDegCount m =
      s.inDegCount m + (if s.inDegree i.1 + 1 = m then 1 else 0) -
        (if s.inDegree i.1 = m then 1 else 0) := by
  have hbase := card_filter_vertexSet_split s (applyStep s (.sc2 j i)) i m
    (fun k _ hne => by have hnk : i.1 ≠ k := Ne.symm hne; simp [hnk])
  have hi_deg : (applyStep s (.sc2 j i)).inDegree i.1 = s.inDegree i.1 + 1 := by simp
  rw [hi_deg] at hbase
  change (s.vertexSet.filter (fun k => (applyStep s (.sc2 j i)).inDegree k = m)).card = _
  omega

/-- Exact in-degree count update under Scenario 3. -/
theorem inDegCount_applyStep_sc3 (s : HRNState) (j : ↥s.vertexSet) (m : ℕ) :
    (applyStep s (.sc3 j)).inDegCount m = s.inDegCount m + (if m = 1 then 1 else 0) := by
  classical
  have hnew_not_mem : s.vertexCount + 1 ∉ s.vertexSet := by
    simp only [HRNState.mem_vertexSet_iff]; omega
  have hnew_deg : (applyStep s (.sc3 j)).inDegree (s.vertexCount + 1) = 1 := by
    simp [s.inDegree_eq_zero_of_not_mem hnew_not_mem]
  have hrest : (s.vertexSet.filter (fun k => (applyStep s (.sc3 j)).inDegree k = m)).card =
      s.inDegCount m := by
    rw [HRNState.inDegCount]
    congr 1
    ext k
    simp only [Finset.mem_filter, inDegree_applyStep_sc3]
    refine ⟨fun ⟨hk, hd⟩ => ⟨hk, ?_⟩, fun ⟨hk, hd⟩ => ⟨hk, ?_⟩⟩
    · have hne : s.vertexCount + 1 ≠ k := fun h => hnew_not_mem (h ▸ hk)
      simpa [hne] using hd
    · have hne : s.vertexCount + 1 ≠ k := fun h => hnew_not_mem (h ▸ hk)
      simpa [hne] using hd
  rw [HRNState.inDegCount, vertexSet_applyStep_sc3, Finset.filter_insert, hnew_deg]
  by_cases hm : m = 1
  · subst hm
    simp only [ite_true]
    rw [Finset.card_insert_of_notMem (by simp [hnew_not_mem]), hrest]
  · have h1 : ¬ (1 = m) := Ne.symm hm
    simp only [h1, ite_false, hm, add_zero]
    exact hrest

/-- Exact out-degree count update under Scenario 1. -/
theorem outDegCount_applyStep_sc1 (s : HRNState) (i : ↥s.vertexSet) (m : ℕ) :
    (applyStep s (.sc1 i)).outDegCount m = s.outDegCount m + (if m = 1 then 1 else 0) := by
  rw [← (applyStep s (.sc1 i)).inDegCount_reverse, applyStep_reverse]
  simpa [StepChoice.reverse] using inDegCount_applyStep_sc3 s.reverse ⟨i.1, i.2⟩ m

/-- Exact out-degree count update under Scenario 2. -/
theorem outDegCount_applyStep_sc2 (s : HRNState) (j i : ↥s.vertexSet) (m : ℕ) :
    (applyStep s (.sc2 j i)).outDegCount m =
      s.outDegCount m + (if s.outDegree j.1 + 1 = m then 1 else 0) -
        (if s.outDegree j.1 = m then 1 else 0) := by
  rw [← (applyStep s (.sc2 j i)).inDegCount_reverse, applyStep_reverse]
  simpa [StepChoice.reverse] using inDegCount_applyStep_sc2 s.reverse ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ m

/-- Exact out-degree count update under Scenario 3. -/
theorem outDegCount_applyStep_sc3 (s : HRNState) (j : ↥s.vertexSet) (m : ℕ) :
    (applyStep s (.sc3 j)).outDegCount m =
      s.outDegCount m + (if m = 0 then 1 else 0) +
        (if s.outDegree j.1 + 1 = m then 1 else 0) -
        (if s.outDegree j.1 = m then 1 else 0) := by
  rw [← (applyStep s (.sc3 j)).inDegCount_reverse, applyStep_reverse]
  simpa [StepChoice.reverse] using inDegCount_applyStep_sc1 s.reverse ⟨j.1, j.2⟩ m

/-- Scenario index $J_n \in \{1, 2, 3\}$ inferred from the newly appended edge of a transition
$s \to s'$ (returning `0` only if `s'.edges` were empty). -/
def stepScenario (s s' : HRNState) : ℕ :=
  match s'.edges.getLast? with
  | some (u, v) =>
    if u = s.vertexCount + 1 then 1 else if v = s.vertexCount + 1 then 3 else 2
  | none => 0

theorem stepScenario_def (s s' : HRNState) :
    stepScenario s s' = match s'.edges.getLast? with
      | some (u, v) =>
        if u = s.vertexCount + 1 then 1 else if v = s.vertexCount + 1 then 3 else 2
      | none => 0 := (rfl)

@[simp]
theorem stepScenario_applyStep_sc1 (s : HRNState) (i : ↥s.vertexSet) :
    stepScenario s (applyStep s (.sc1 i)) = 1 := by simp [stepScenario]

@[simp]
theorem stepScenario_applyStep_sc2 (s : HRNState) (j i : ↥s.vertexSet) :
    stepScenario s (applyStep s (.sc2 j i)) = 2 := by
  have hj : j.1 ≠ s.vertexCount + 1 := by have := (Finset.mem_Icc.mp j.2).2; omega
  have hi : i.1 ≠ s.vertexCount + 1 := by have := (Finset.mem_Icc.mp i.2).2; omega
  simp [stepScenario, hj, hi]

@[simp]
theorem stepScenario_applyStep_sc3 (s : HRNState) (j : ↥s.vertexSet) :
    stepScenario s (applyStep s (.sc3 j)) = 3 := by
  have hj : j.1 ≠ s.vertexCount + 1 := by have := (Finset.mem_Icc.mp j.2).2; omega
  simp [stepScenario, hj]

/-! ### Transition Weights, Markov Kernel, and Path Law -/

/-- Nonnegative transition probability weight assigned to `c : StepChoice s` under `θ`. -/
def stepWeight (θ : HRNParams) (s : HRNState) : StepChoice s → ℝ≥0
  | .sc1 i => ⟨θ.alpha * inAttachProb θ s i.1,
      mul_nonneg θ.alpha_nonneg (inAttachProb_nonneg θ s i.1)⟩
  | .sc2 j i => ⟨θ.beta * outAttachProb θ s j.1 * inAttachProb θ s i.1,
      mul_nonneg (mul_nonneg θ.beta_nonneg (outAttachProb_nonneg θ s j.1))
        (inAttachProb_nonneg θ s i.1)⟩
  | .sc3 j => ⟨θ.gamma * outAttachProb θ s j.1,
      mul_nonneg θ.gamma_nonneg (outAttachProb_nonneg θ s j.1)⟩

@[simp]
theorem coe_stepWeight_sc1 (θ : HRNParams) (s : HRNState) (i : ↥s.vertexSet) :
    (stepWeight θ s (.sc1 i) : ℝ) = θ.alpha * inAttachProb θ s i.1 := by rw [stepWeight]; rfl

@[simp]
theorem coe_stepWeight_sc2 (θ : HRNParams) (s : HRNState) (j i : ↥s.vertexSet) :
    (stepWeight θ s (.sc2 j i) : ℝ) =
      θ.beta * outAttachProb θ s j.1 * inAttachProb θ s i.1 := by rw [stepWeight]; rfl

@[simp]
theorem coe_stepWeight_sc3 (θ : HRNParams) (s : HRNState) (j : ↥s.vertexSet) :
    (stepWeight θ s (.sc3 j) : ℝ) = θ.gamma * outAttachProb θ s j.1 := by rw [stepWeight]; rfl

/-- Step weights are preserved under edge reversal and in/out parameter duality. -/
theorem stepWeight_reverse (θ : HRNParams) (s : HRNState) (c : StepChoice s) :
    stepWeight θ.swapInOut s.reverse c.reverse = stepWeight θ s c := by
  apply NNReal.coe_injective
  cases c with
  | sc1 i => simp [StepChoice.reverse, outAttachProb_reverse]
  | sc2 j i =>
    simp only [StepChoice.reverse, coe_stepWeight_sc2, HRNParams.swapInOut_beta,
      outAttachProb_reverse, inAttachProb_reverse, HRNParams.swapInOut_swapInOut]
    ring
  | sc3 j => simp [StepChoice.reverse, inAttachProb_reverse]

/-- The step transition weights over all choices from state `s` sum to `1`. -/
theorem sum_stepWeight (θ : HRNParams) (s : HRNState) :
    ∑ c : StepChoice s, stepWeight θ s c = 1 := by
  apply NNReal.coe_injective
  push_cast
  rw [sum_stepChoice s (fun c => (stepWeight θ s c : ℝ))]
  have h1 : ∑ i : ↥s.vertexSet, (stepWeight θ s (.sc1 i) : ℝ) = θ.alpha := by
    simp only [coe_stepWeight_sc1, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort s.vertexSet (inAttachProb θ s), sum_inAttachProb, mul_one]
  have h2 : ∑ j : ↥s.vertexSet, ∑ i : ↥s.vertexSet, (stepWeight θ s (.sc2 j i) : ℝ) = θ.beta := by
    simp only [coe_stepWeight_sc2, mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort s.vertexSet (inAttachProb θ s), sum_inAttachProb]
    simp only [mul_one]
    rw [Finset.sum_coe_sort s.vertexSet (outAttachProb θ s), sum_outAttachProb, mul_one]
  have h3 : ∑ j : ↥s.vertexSet, (stepWeight θ s (.sc3 j) : ℝ) = θ.gamma := by
    simp only [coe_stepWeight_sc3, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort s.vertexSet (outAttachProb θ s), sum_outAttachProb, mul_one]
  rw [h1, h2, h3, θ.sum_scenarios]

/-- Probability mass function over `StepChoice s` for a single HRN transition. -/
def stepChoicePMF (θ : HRNParams) (s : HRNState) : PMF (StepChoice s) :=
  PMF.ofFintype (fun c => (stepWeight θ s c : ℝ≥0∞)) (by
    rw [← ENNReal.ofNNReal_finsetSum, sum_stepWeight, ENNReal.coe_one])

@[simp]
theorem stepChoicePMF_apply (θ : HRNParams) (s : HRNState) (c : StepChoice s) :
    stepChoicePMF θ s c = stepWeight θ s c := by simp [stepChoicePMF]

/-- One-step transition probability mass function on `HRNState` starting from state `s`. -/
def hrnStepPMF (θ : HRNParams) (s : HRNState) : PMF HRNState :=
  (stepChoicePMF θ s).map (applyStep s)

theorem hrnStepPMF_def (θ : HRNParams) (s : HRNState) :
    hrnStepPMF θ s = (stepChoicePMF θ s).map (applyStep s) := (rfl)

/-- Exact evaluation of `hrnStepPMF` at a reachable successor state `applyStep s c`. -/
@[simp]
theorem hrnStepPMF_applyStep (θ : HRNParams) (s : HRNState) (c : StepChoice s) :
    hrnStepPMF θ s (applyStep s c) = stepWeight θ s c := by
  classical
  rw [hrnStepPMF, PMF.map_apply, tsum_eq_single c]
  · simp
  · intro c' hc'
    have hne : applyStep s c ≠ applyStep s c' := fun h => hc' ((applyStep_injective s h).symm)
    simp [hne]

/-- Pushing `hrnStepPMF θ s` forward along `HRNState.reverse` yields
`hrnStepPMF θ.swapInOut s.reverse`. -/
theorem hrnStepPMF_map_reverse (θ : HRNParams) (s : HRNState) :
    (hrnStepPMF θ s).map HRNState.reverse = hrnStepPMF θ.swapInOut s.reverse := by
  ext s'
  classical
  simp only [hrnStepPMF, PMF.map_comp, Function.comp_def, applyStep_reverse, PMF.map_apply,
    stepChoicePMF_apply, ← stepWeight_reverse θ s]
  let e : StepChoice s ≃ StepChoice s.reverse :=
    { toFun := StepChoice.reverse
      invFun := fun c => match c with
        | .sc1 i => .sc3 ⟨i.1, i.2⟩
        | .sc2 j i => .sc2 ⟨i.1, i.2⟩ ⟨j.1, j.2⟩
        | .sc3 j => .sc1 ⟨j.1, j.2⟩
      left_inv := fun c => by cases c <;> rfl
      right_inv := fun c => by cases c <;> rfl }
  exact Equiv.tsum_eq e (fun c => if s' = applyStep s.reverse c then
    (stepWeight θ.swapInOut s.reverse c : ℝ≥0∞) else 0)

/-- Homogeneous Markov transition kernel of the directed hybrid random network. -/
def hrnKernel (θ : HRNParams) : Kernel HRNState HRNState :=
  Kernel.ofPMF (hrnStepPMF θ)

theorem hrnKernel_apply (θ : HRNParams) (s : HRNState) :
    hrnKernel θ s = (hrnStepPMF θ s).toMeasure :=
  Kernel.ofPMF_apply (hrnStepPMF θ) s

/-- `hrnKernel θ` is a Markov kernel. -/
instance instIsMarkovKernelHrnKernel (θ : HRNParams) : IsMarkovKernel (hrnKernel θ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF (hrnStepPMF θ)))

/-- Canonical path law on `ℕ → HRNState` of the HRN started from $\mathcal{H}_0$. -/
def hrnPathLaw (θ : HRNParams) : Measure (ℕ → HRNState) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac hrnInitialState) (hrnKernel θ)

theorem hrnPathLaw_def (θ : HRNParams) :
    hrnPathLaw θ =
      TauCeti.Probability.markovChainLaw (Measure.dirac hrnInitialState) (hrnKernel θ) := (rfl)

/-- `hrnPathLaw θ` is a probability measure on `ℕ → HRNState`. -/
instance instIsProbabilityMeasureHrnPathLaw (θ : HRNParams) :
    IsProbabilityMeasure (hrnPathLaw θ) :=
  inferInstanceAs (IsProbabilityMeasure
    (TauCeti.Probability.markovChainLaw (Measure.dirac hrnInitialState) (hrnKernel θ)))

/-- Edge-reversal invariance of the HRN path law: reversing all edges at every time step maps
`hrnPathLaw θ` to `hrnPathLaw θ.swapInOut`. -/
theorem hrnPathLaw_map_reverse (θ : HRNParams) :
    (hrnPathLaw θ).map (fun ω n => (ω n).reverse) = hrnPathLaw θ.swapInOut := by
  have hrev_meas : Measurable HRNState.reverse := measurable_of_countable _
  have hkern : ∀ s : HRNState,
      (hrnKernel θ s).map HRNState.reverse = hrnKernel θ.swapInOut s.reverse := by
    intro s
    rw [hrnKernel, Kernel.ofPMF_apply,
      PMF.toMeasure_map HRNState.reverse (hrnStepPMF θ s) hrev_meas,
      hrnStepPMF_map_reverse, hrnKernel, Kernel.ofPMF_apply]
  have hinit : (Measure.dirac hrnInitialState).map HRNState.reverse =
      Measure.dirac hrnInitialState := by
    ext E hE
    rw [Measure.map_apply hrev_meas hE, Measure.dirac_apply' _ (hrev_meas hE),
      Measure.dirac_apply' _ hE]
    change E.indicator (fun _ => (1 : ℝ≥0∞)) hrnInitialState.reverse = _
    rw [reverse_hrnInitialState]; rfl
  simpa only [hrnPathLaw, hinit] using
    Measure.markovChainLaw_map_comp (Measure.dirac hrnInitialState) (hrnKernel θ)
      (hrnKernel θ.swapInOut) hrev_meas hkern

/-! ### Reachable Trajectories and Deterministic Bounds -/

/-- A trajectory `ω : ℕ → HRNState` is a valid HRN evolution if it starts at `hrnInitialState`
and advances at each step by `applyStep`. -/
structure IsHRNTraj (ω : ℕ → HRNState) : Prop where
  /-- Initial state at time zero is $\mathcal{H}_0$. -/
  zero : ω 0 = hrnInitialState
  /-- Each transition advances by a valid `StepChoice`. -/
  step : ∀ n, ∃ c : StepChoice (ω n), ω (n + 1) = applyStep (ω n) c

theorem isHRNTraj_iff (ω : ℕ → HRNState) :
    IsHRNTraj ω ↔
      ω 0 = hrnInitialState ∧ ∀ n, ∃ c : StepChoice (ω n), ω (n + 1) = applyStep (ω n) c :=
  ⟨fun h => ⟨h.zero, h.step⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Almost every trajectory under `hrnPathLaw θ` is a valid HRN evolution. -/
theorem ae_isHRNTraj (θ : HRNParams) : ∀ᵐ ω ∂(hrnPathLaw θ), IsHRNTraj ω := by
  have h0 : ∀ᵐ ω ∂(hrnPathLaw θ), ω 0 = hrnInitialState :=
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (hrnKernel θ) hrnInitialState
  have hstep : ∀ᵐ ω ∂(hrnPathLaw θ),
      ∀ n, ∃ c : StepChoice (ω n), ω (n + 1) = applyStep (ω n) c := by
    refine ae_all_iff.2 fun n => ?_
    have hp : MeasurableSet {p : HRNState × HRNState |
        ∃ c : StepChoice p.1, p.2 = applyStep p.1 c} := (Set.to_countable _).measurableSet
    apply (ae_map_iff (μ := hrnPathLaw θ)
      (p := fun p : HRNState × HRNState => ∃ c : StepChoice p.1, p.2 = applyStep p.1 c)
      (f := fun ω : ℕ → HRNState => (ω n, ω (n + 1))) (by fun_prop) hp).1
    rw [hrnPathLaw, TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.ae_compProd_iff hp]
    refine ae_of_all _ fun y => ae_iff_of_countable.2 fun z hz => ?_
    rw [hrnKernel, Kernel.ofPMF_apply_singleton, hrnStepPMF, PMF.map_apply] at hz
    by_contra hno
    push Not at hno
    refine hz ?_
    rw [tsum_fintype]
    exact Finset.sum_eq_zero fun c _ => by simp [hno c]
  filter_upwards [h0, hstep] with ω h0ω hstepω
  exact ⟨h0ω, hstepω⟩

namespace IsHRNTraj

/-- At step `n`, a valid HRN trajectory has exactly `n + 1` edges. -/
theorem edges_length {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (n : ℕ) :
    (ω n).edges.length = n + 1 := by
  induction n with
  | zero => simp [hω.1, hrnInitialState]
  | succ n ih => obtain ⟨c, hc⟩ := hω.2 n; rw [hc, edges_length_applyStep, ih]

/-- At step `n`, a valid HRN trajectory has at most `n + 1` vertices. -/
theorem vertexCount_le {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (n : ℕ) :
    (ω n).vertexCount ≤ n + 1 := by
  induction n with
  | zero => simp [hω.1, hrnInitialState]
  | succ n ih => obtain ⟨c, hc⟩ := hω.2 n; rw [hc]; cases c <;> simp <;> omega

/-- Vertex counts are nondecreasing along any valid HRN trajectory. -/
theorem vertexCount_mono {ω : ℕ → HRNState} (hω : IsHRNTraj ω) {m n : ℕ} (hmn : m ≤ n) :
    (ω m).vertexCount ≤ (ω n).vertexCount := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => obtain ⟨c, hc⟩ := hω.2 k; rw [hc]; cases c <;> simp <;> omega

/-- Vertex sets are nested along any valid HRN trajectory. -/
theorem vertexSet_mono {ω : ℕ → HRNState} (hω : IsHRNTraj ω) {m n : ℕ} (hmn : m ≤ n) :
    (ω m).vertexSet ⊆ (ω n).vertexSet := by
  intro k hk
  simp only [HRNState.mem_vertexSet_iff] at hk ⊢
  exact ⟨hk.1, hk.2.trans (hω.vertexCount_mono hmn)⟩

/-- In-degrees are nondecreasing along any valid HRN trajectory. -/
theorem inDegree_mono {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (i : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    (ω m).inDegree i ≤ (ω n).inDegree i := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => obtain ⟨c, hc⟩ := hω.2 k; rw [hc]; cases c <;> simp <;> omega

/-- At step `n`, the in-degree of any vertex is at most `n + 1`. -/
theorem inDegree_le {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (i n : ℕ) :
    (ω n).inDegree i ≤ n + 1 :=
  ((ω n).inDegree_le_edges_length i).trans_eq (hω.edges_length n)

/-- Reversing every state preserves `IsHRNTraj`. -/
theorem reverse {ω : ℕ → HRNState} (hω : IsHRNTraj ω) :
    IsHRNTraj (fun n => (ω n).reverse) := by
  refine ⟨by simp [hω.1], fun n => ?_⟩
  obtain ⟨c, hc⟩ := hω.2 n
  exact ⟨c.reverse, by simp [hc, applyStep_reverse]⟩

/-- Out-degrees are nondecreasing along any valid HRN trajectory. -/
theorem outDegree_mono {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (i : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    (ω m).outDegree i ≤ (ω n).outDegree i := by
  simpa using hω.reverse.inDegree_mono i hmn

/-- At step `n`, the out-degree of any vertex is at most `n + 1`. -/
theorem outDegree_le {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (i n : ℕ) :
    (ω n).outDegree i ≤ n + 1 :=
  ((ω n).outDegree_le_edges_length i).trans_eq (hω.edges_length n)

/-- The edge list at time `n` extends the edge list at any earlier time `m ≤ n`. -/
theorem edges_take {ω : ℕ → HRNState} (hω : IsHRNTraj ω) {m n : ℕ} (hmn : m ≤ n) :
    (ω n).edges.take (m + 1) = (ω m).edges := by
  induction n, hmn using Nat.le_induction with
  | base => rw [← hω.edges_length m, List.take_length]
  | succ k hmk ih =>
    obtain ⟨c, hc⟩ := hω.2 k
    have hlen : m + 1 ≤ (ω k).edges.length := by rw [hω.edges_length k]; omega
    rw [hc]
    cases c <;> simp [List.take_append_of_le_length hlen, ih]

end IsHRNTraj

/-! ### One-Step Conditional Expectations -/

private theorem dirac_compProd_eq_map (s : HRNState) (κ : Kernel HRNState HRNState)
    [IsMarkovKernel κ] :
    Measure.dirac s ⊗ₘ κ = (κ s).map (Prod.mk s) := by
  ext E hE
  rw [Measure.dirac_compProd_apply hE, Measure.map_apply measurable_prodMk_left hE]

/-- One-step conditional expectation formula with respect to the natural filtration
`MeasureTheory.Filtration.piLE`: for any bounded function `g : HRNState → HRNState → ℝ`, the
conditional expectation of `g (ω n) (ω (n + 1))` given the history up to time `n` equals the
step-weighted sum over `StepChoice (ω n)`. -/
theorem condExp_piLE_step (θ : HRNParams) (n : ℕ) (g : HRNState → HRNState → ℝ)
    (hg_bdd : ∃ C : ℝ, ∀ s s', |g s s'| ≤ C) :
    (hrnPathLaw θ)[fun ω => g (ω n) (ω (n + 1)) | MeasureTheory.Filtration.piLE n]
      =ᵐ[hrnPathLaw θ]
      fun ω => ∑ c : StepChoice (ω n),
        (stepWeight θ (ω n) c : ℝ) * g (ω n) (applyStep (ω n) c) := by
  obtain ⟨C, hC⟩ := hg_bdd
  let f : (ℕ → HRNState) → ℝ := fun y => g (y 0) (y 1)
  have hg_meas : Measurable (Function.uncurry g) := measurable_of_countable _
  have hf_meas : Measurable f := by
    change Measurable (Function.uncurry g ∘ fun y : ℕ → HRNState => (y 0, y 1))
    exact hg_meas.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hf_int : Integrable f
      (TauCeti.Probability.markovChainLaw
        (((hrnKernel θ) ^ n : Kernel HRNState HRNState) ∘ₘ Measure.dirac hrnInitialState)
        (hrnKernel θ)) :=
    ⟨hf_meas.aestronglyMeasurable, .of_bounded (Eventually.of_forall fun y => by
      simpa [f, Real.norm_eq_abs] using hC (y 0) (y 1))⟩
  have hce := Measure.condExp_shift_iterate_markovChainLaw
    (Measure.dirac hrnInitialState) (hrnKernel θ) n hf_int
  have hshift : (fun ω : ℕ → HRNState => f ((TauCeti.Probability.shift HRNState)^[n] ω)) =
      fun ω => g (ω n) (ω (n + 1)) := by
    funext ω
    simp [f, TauCeti.Probability.shift_iterate_apply, Nat.add_comm]
  have heval : ∀ s : HRNState,
      (∫ y : ℕ → HRNState, f y
        ∂TauCeti.Probability.markovChainLaw (Measure.dirac s) (hrnKernel θ)) =
        ∑ c : StepChoice s, (stepWeight θ s c : ℝ) * g s (applyStep s c) := by
    intro s
    have hpair : (TauCeti.Probability.markovChainLaw (Measure.dirac s) (hrnKernel θ)).map
        (fun y : ℕ → HRNState => (y 0, y 1)) = (hrnKernel θ s).map (Prod.mk s) := by
      rw [TauCeti.Probability.markovChainLaw_map_pair_succ,
        TauCeti.Probability.markovChainLaw_map_eval_zero, dirac_compProd_eq_map]
    have h1 : (∫ y : ℕ → HRNState, f y
        ∂TauCeti.Probability.markovChainLaw (Measure.dirac s) (hrnKernel θ)) =
        ∫ p : HRNState × HRNState, Function.uncurry g p
          ∂((TauCeti.Probability.markovChainLaw (Measure.dirac s) (hrnKernel θ)).map
            (fun y : ℕ → HRNState => (y 0, y 1))) := by
      rw [integral_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).aemeasurable
        hg_meas.aestronglyMeasurable]
      rfl
    rw [h1, hpair, integral_map measurable_prodMk_left.aemeasurable hg_meas.aestronglyMeasurable]
    simp only [Function.uncurry_apply_pair, hrnKernel, Kernel.ofPMF_apply, hrnStepPMF]
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable,
      PMF.integral_eq_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [smul_eq_mul]
  rw [hshift] at hce
  filter_upwards [hce] with ω hω
  exact hω.trans (heval (ω n))

end

end Papers.arxiv_2101_04611
