module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritajit Majumdar, Dhiraj Madan, Debasmita
   Bhoumik, Dhinakaran Vinayagamurthy, Shesha S. Raghunathan, Susmita Sur-Kolay, "Optimizing Ansatz
   Design in QAOA for Max-cut", arXiv:2106.02812v4, https://arxiv.org/abs/2106.02812v4. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Papers.arxiv_2106_02812.DFSOptimization

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Error Model, Device Parameter `λ`, and Depth–CNOT Trade-off (Sections 5.1–5.2)

Formalizes Sections 5.1, 5.1.1, and 5.2 (Eqs. (11)–(15) and Table 1) of Majumdar, Madan, Bhoumik,
Vinayagamurthy, Raghunathan, and Sur-Kolay, *Optimizing Ansatz Design in QAOA for Max-cut*
(`arXiv:2106.02812`):

- **Analytical error model (Eqs. (11)–(13))**: success probabilities `pSuccess` and `pSuccessOpt`,
  the hardware parameter `deviceLambda p_cx t_cx T1 = -ln(1 - p_cx) · T1 / t_cx`, and the exact
  threshold equivalence `pSuccessOpt_ge_pSuccess_iff` (`pSuccessOpt ≥ pSuccess ↔ N₁ ≤ λ · k₁`).
- **Comparative statics of `λ` (Section 5.1.1)**: `deviceLambda_strictMono_T1`,
  `deviceLambda_strictAnti_tcx`, and `deviceLambda_strictMono_pcx`.
- **Spanning-tree residual degree and edge-colorability (Section 5.2)**: deleting any spanning
  tree `T` (in particular any DFS tree) from a connected graph on `n ≥ 2` vertices reduces the
  maximum degree to at most `Δ - 1` (`maxDegree_sdiff_spanningTree_le`), so by Vizing's theorem
  `G \ T` is `Δ`-edge-colorable (`edgeColorable_sdiff_spanningTree`).
- **Depth–CNOT trade-off (Eqs. (14)–(15) and Table 1)**: worst-case depth-bound difference
  `n - 2` (`dfs_depth_bound_increase`), threshold equivalence `dfs_useful_lambda_iff`, asymptotic
  limit `lambda_threshold_tendsto_one`, sufficiency of `λ ≥ 1` (`dfs_useful_of_one_le_lambda`),
  verification of the four IBM Quantum devices in Table 1 (`ibm_devices_satisfy_dfs_threshold`),
  and a joint intended-domain non-vacuity witness (`joint_nonvacuity_witness_c4`). Formalizes the
  authors' updated Vizing-layer derivation (`main.tex:485–527`), replacing the erroneous
  ceiling-depth formulas printed in `arXiv:2106.02812v4`.
-/

public section

namespace Papers.arxiv_2106_02812

open Filter Topology

/-! ### Section 5.1: Noise model and Eqs. (11)–(13) -/

section NoiseModel

/-- Probability of error-free execution of an unoptimized circuit with `k` CNOT gates arranged in
`N` CNOT layers under CNOT error rate `p_cx`, CNOT duration `t_cx`, and coherence time `T1`
(Eq. (11), `eq:no_err`, `main.tex:447`). -/
noncomputable def pSuccess (p_cx t_cx T1 : ℝ) (k N : ℕ) : ℝ :=
  (1 - p_cx) ^ k * Real.exp (-((N : ℝ) * t_cx / T1))

/-- Probability of error-free execution after reducing `k₁` CNOT gates at the cost of `N₁`
additional layers (Eq. (12), `eq:opt_err`, `main.tex:455`). -/
noncomputable def pSuccessOpt (p_cx t_cx T1 : ℝ) (k N k₁ N₁ : ℕ) : ℝ :=
  (1 - p_cx) ^ (k - k₁) * Real.exp (-(((N + N₁ : ℕ) : ℝ) * t_cx / T1))

/-- Hardware-dependent trade-off constant `λ = -ln(1 - p_cx) · T1 / t_cx`
(Eq. (13), `eq:cond1`, `main.tex:468`). -/
noncomputable def deviceLambda (p_cx t_cx T1 : ℝ) : ℝ :=
  -Real.log (1 - p_cx) * T1 / t_cx

/-- `pSuccess` is strictly positive whenever `p_cx < 1`. -/
theorem pSuccess_pos {p_cx t_cx T1 : ℝ} (hp : p_cx < 1) (k N : ℕ) :
    0 < pSuccess p_cx t_cx T1 k N := by
  unfold pSuccess
  have h1 : 0 < 1 - p_cx := sub_pos.mpr hp
  positivity

/-- `pSuccess ≤ 1` under physical parameters `0 ≤ p_cx < 1`, `0 ≤ t_cx`, `0 < T1`. -/
theorem pSuccess_le_one {p_cx t_cx T1 : ℝ} (hp0 : 0 ≤ p_cx) (hp1 : p_cx < 1)
    (ht : 0 ≤ t_cx) (hT1 : 0 < T1) (k N : ℕ) :
    pSuccess p_cx t_cx T1 k N ≤ 1 := by
  unfold pSuccess
  have h1 : 0 ≤ 1 - p_cx := by linarith
  have h2 : 1 - p_cx ≤ 1 := by linarith
  have hpow : (1 - p_cx) ^ k ≤ 1 := pow_le_one₀ h1 h2
  have hexp_le : Real.exp (-((N : ℝ) * t_cx / T1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ (N : ℝ) * t_cx / T1 := by positivity
    linarith
  have hexp_nn : 0 ≤ Real.exp (-((N : ℝ) * t_cx / T1)) := (Real.exp_pos _).le
  nlinarith [pow_nonneg h1 k]

/-- `pSuccessOpt` is the success probability for `k - k₁` CNOT gates in `N + N₁` layers. -/
theorem pSuccessOpt_eq_pSuccess (p_cx t_cx T1 : ℝ) (k N k₁ N₁ : ℕ) :
    pSuccessOpt p_cx t_cx T1 k N k₁ N₁ = pSuccess p_cx t_cx T1 (k - k₁) (N + N₁) := by
  rfl

/-- Increasing circuit depth strictly decreases `pSuccess` under physical parameters
`p_cx < 1`, `0 < t_cx`, `0 < T1`. -/
theorem pSuccess_strictAnti_layers {p_cx t_cx T1 : ℝ} (hp1 : p_cx < 1) (ht : 0 < t_cx)
    (hT1 : 0 < T1) (k : ℕ) {N N' : ℕ} (hN : N < N') :
    pSuccess p_cx t_cx T1 k N' < pSuccess p_cx t_cx T1 k N := by
  unfold pSuccess
  have h1 : 0 < (1 - p_cx) ^ k := pow_pos (sub_pos.mpr hp1) k
  have hlt : (N : ℝ) < (N' : ℝ) := Nat.cast_lt.mpr hN
  have hdiv : (N : ℝ) * t_cx / T1 < (N' : ℝ) * t_cx / T1 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt ht) hT1
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hdiv)) h1

/-- Exact multiplicative ratio relating `pSuccessOpt` to `pSuccess` (`main.tex:460`). -/
theorem pSuccessOpt_eq_pSuccess_mul_ratio {p_cx t_cx T1 : ℝ} (hp1 : p_cx < 1)
    {k k₁ : ℕ} (hk : k₁ ≤ k) (N N₁ : ℕ) :
    pSuccessOpt p_cx t_cx T1 k N k₁ N₁ =
      pSuccess p_cx t_cx T1 k N *
        (Real.exp (-((N₁ : ℝ) * t_cx / T1)) / (1 - p_cx) ^ k₁) := by
  unfold pSuccessOpt pSuccess
  have h1ne : (1 - p_cx) ≠ 0 := (sub_pos.mpr hp1).ne'
  have hpow_ne : (1 - p_cx) ^ k₁ ≠ 0 := pow_ne_zero k₁ h1ne
  have hpow : (1 - p_cx) ^ k = (1 - p_cx) ^ (k - k₁) * (1 - p_cx) ^ k₁ := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hexp : Real.exp (-(((N + N₁ : ℕ) : ℝ) * t_cx / T1)) =
      Real.exp (-((N : ℝ) * t_cx / T1)) * Real.exp (-((N₁ : ℝ) * t_cx / T1)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hpow, hexp]
  field_simp [hpow_ne]

/-- **Eq. (13) (`eq:cond1`, `main.tex:465–469`)**:
Under physical parameters (`0 ≤ p_cx < 1`, `0 < t_cx`, `0 < T1`, `k₁ ≤ k`), the optimized circuit
has at least as high a success probability iff the depth increase `N₁` satisfies
`N₁ ≤ λ · k₁`. -/
theorem pSuccessOpt_ge_pSuccess_iff {p_cx t_cx T1 : ℝ}
    (hp1 : p_cx < 1) (ht : 0 < t_cx) (hT1 : 0 < T1)
    {k k₁ : ℕ} (hk : k₁ ≤ k) (N N₁ : ℕ) :
    pSuccess p_cx t_cx T1 k N ≤ pSuccessOpt p_cx t_cx T1 k N k₁ N₁ ↔
      (N₁ : ℝ) ≤ deviceLambda p_cx t_cx T1 * (k₁ : ℝ) := by
  have hpos := pSuccess_pos hp1 (t_cx := t_cx) (T1 := T1) k N
  have h1pos : 0 < 1 - p_cx := sub_pos.mpr hp1
  have hpow_pos : 0 < (1 - p_cx) ^ k₁ := pow_pos h1pos k₁
  rw [pSuccessOpt_eq_pSuccess_mul_ratio hp1 hk]
  have h1 : pSuccess p_cx t_cx T1 k N ≤
      pSuccess p_cx t_cx T1 k N * (Real.exp (-((N₁ : ℝ) * t_cx / T1)) / (1 - p_cx) ^ k₁) ↔
      1 ≤ Real.exp (-((N₁ : ℝ) * t_cx / T1)) / (1 - p_cx) ^ k₁ := by
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
      rwa [inv_mul_cancel₀ hpos.ne', ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at this
    · intro h
      have := mul_le_mul_of_nonneg_left h hpos.le
      rwa [mul_one] at this
  rw [h1, one_le_div hpow_pos, ← Real.log_le_log_iff hpow_pos (Real.exp_pos _),
    Real.log_pow, Real.log_exp]
  unfold deviceLambda
  constructor
  · intro h
    have hmul : (N₁ : ℝ) * t_cx ≤ (-Real.log (1 - p_cx) * T1) * (k₁ : ℝ) := by
      have := mul_le_mul_of_nonneg_right h hT1.le
      rw [neg_mul, div_mul_cancel₀ _ hT1.ne'] at this
      linarith
    have hdiv := (le_div_iff₀ ht).mpr hmul
    have heq : -Real.log (1 - p_cx) * T1 * (k₁ : ℝ) / t_cx =
        -Real.log (1 - p_cx) * T1 / t_cx * (k₁ : ℝ) := by ring
    rwa [heq] at hdiv
  · intro h
    have hmul : (N₁ : ℝ) * t_cx ≤ (-Real.log (1 - p_cx) * T1) * (k₁ : ℝ) := by
      have := mul_le_mul_of_nonneg_right h ht.le
      have heq : -Real.log (1 - p_cx) * T1 / t_cx * (k₁ : ℝ) * t_cx =
          -Real.log (1 - p_cx) * T1 * (k₁ : ℝ) := by
        field_simp [ht.ne']
      linarith
    have hdiv : (N₁ : ℝ) * t_cx / T1 ≤ -Real.log (1 - p_cx) * (k₁ : ℝ) := by
      rw [div_le_iff₀ hT1]
      linarith
    linarith

/-- Nonnegativity of `λ` for `0 ≤ p_cx < 1`, `0 < t_cx`, `0 < T1`. -/
theorem deviceLambda_nonneg {p_cx t_cx T1 : ℝ} (hp0 : 0 ≤ p_cx) (hp1 : p_cx < 1)
    (ht : 0 < t_cx) (hT1 : 0 < T1) :
    0 ≤ deviceLambda p_cx t_cx T1 := by
  unfold deviceLambda
  have hlog : Real.log (1 - p_cx) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hneg : 0 ≤ -Real.log (1 - p_cx) := by linarith
  positivity

/-- Positivity of `λ` for `0 < p_cx < 1`, `0 < t_cx`, `0 < T1`. -/
theorem deviceLambda_pos {p_cx t_cx T1 : ℝ} (hp0 : 0 < p_cx) (hp1 : p_cx < 1)
    (ht : 0 < t_cx) (hT1 : 0 < T1) :
    0 < deviceLambda p_cx t_cx T1 := by
  unfold deviceLambda
  have hlog : Real.log (1 - p_cx) < 0 := Real.log_neg (by linarith) (by linarith)
  have hneg : 0 < -Real.log (1 - p_cx) := by linarith
  positivity

/-! ### Section 5.1.1: Effect of varying `λ` (`main.tex:475–483`) -/

/-- `λ` strictly increases with coherence time `T1` (`main.tex:476, 482`). -/
theorem deviceLambda_strictMono_T1 {p_cx t_cx T1 T1' : ℝ}
    (hp0 : 0 < p_cx) (hp1 : p_cx < 1) (ht : 0 < t_cx) (hT : T1 < T1') :
    deviceLambda p_cx t_cx T1 < deviceLambda p_cx t_cx T1' := by
  unfold deviceLambda
  have hneg : 0 < -Real.log (1 - p_cx) := by
    linarith [Real.log_neg (by linarith : 0 < 1 - p_cx) (by linarith : 1 - p_cx < 1)]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hT hneg) ht

/-- `λ` strictly decreases with CNOT gate duration `t_cx` (equivalently, increases as `t_cx`
decreases, `main.tex:476, 482`). -/
theorem deviceLambda_strictAnti_tcx {p_cx t_cx t_cx' T1 : ℝ}
    (hp0 : 0 < p_cx) (hp1 : p_cx < 1) (hT1 : 0 < T1) (ht : 0 < t_cx) (hlt : t_cx < t_cx') :
    deviceLambda p_cx t_cx' T1 < deviceLambda p_cx t_cx T1 := by
  unfold deviceLambda
  have hneg : 0 < -Real.log (1 - p_cx) := by
    linarith [Real.log_neg (by linarith : 0 < 1 - p_cx) (by linarith : 1 - p_cx < 1)]
  exact div_lt_div_of_pos_left (mul_pos hneg hT1) ht hlt

/-- `λ` strictly increases with CNOT error rate `p_cx` (equivalently, decreases as `p_cx`
decreases, `main.tex:476, 480`). -/
theorem deviceLambda_strictMono_pcx {p_cx p_cx' t_cx T1 : ℝ}
    (hp1' : p_cx' < 1) (ht : 0 < t_cx) (hT1 : 0 < T1) (hlt : p_cx < p_cx') :
    deviceLambda p_cx t_cx T1 < deviceLambda p_cx' t_cx T1 := by
  unfold deviceLambda
  have hlog : Real.log (1 - p_cx') < Real.log (1 - p_cx) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hneg : -Real.log (1 - p_cx) < -Real.log (1 - p_cx') := by linarith
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hneg hT1) ht

end NoiseModel

/-! ### Section 5.2: Residual degree, Vizing bound on `G \ T`, and Eqs. (14)–(15) -/

section DepthTradeoff

variable {V : Type*} [Fintype V]

/-- Deleting any spanning tree `T` (in particular any DFS tree) from a connected finite simple
graph `G` with `|V| ≥ 2` reduces the degree of every vertex by at least `1`, so
`Δ(G \ T) ≤ Δ(G) - 1` (`main.tex:490`). -/
theorem maxDegree_sdiff_spanningTree_le (G T : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hcard : 2 ≤ Fintype.card V) (hTG : T ≤ G) (hT : T.IsTree) :
    (∀ v : V, 1 ≤ T.degree v) ∧
    (G \ T).maxDegree ≤ G.maxDegree - 1 ∧
    1 ≤ G.maxDegree := by
  classical
  have hdegT : ∀ v : V, 1 ≤ T.degree v := by
    intro v
    have hne : ∃ w : V, w ≠ v := by
      by_contra h
      push Not at h
      have hsub : Subsingleton V := ⟨fun a b ↦ (h a).trans (h b).symm⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨w, hwv⟩ := hne
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact absurd rfl hwv
    | cons hadj _ =>
      exact Finset.card_pos.mpr ⟨_, (T.mem_neighborFinset v _).mpr hadj⟩
  have hdeg_sdiff : ∀ v : V, (G \ T).degree v ≤ G.maxDegree - 1 := by
    intro v
    have hsub : T.neighborFinset v ⊆ G.neighborFinset v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hTG hw
    have hsdiff_eq : (G \ T).neighborFinset v = G.neighborFinset v \ T.neighborFinset v := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    have hdeg_eq : (G \ T).degree v = G.degree v - T.degree v := by
      simp only [SimpleGraph.degree, hsdiff_eq, Finset.card_sdiff_of_subset hsub]
    have hle_max : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    have hge1 : 1 ≤ T.degree v := hdegT v
    omega
  have hmax_sdiff : (G \ T).maxDegree ≤ G.maxDegree - 1 :=
    (G \ T).maxDegree_le_of_forall_degree_le _ hdeg_sdiff
  have h1le : 1 ≤ G.maxDegree := by
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hneV
    have hle : T.degree v ≤ G.degree v :=
      Finset.card_le_card fun w hw ↦
        (G.mem_neighborFinset v w).mpr (hTG ((T.mem_neighborFinset v w).mp hw))
    exact le_trans (hdegT v) (hle.trans (G.degree_le_maxDegree v))
  exact ⟨hdegT, hmax_sdiff, h1le⟩

/-- **Residual edge-colorability (`main.tex:490`)**: after removing a spanning tree `T` (in
particular any DFS tree) from a connected graph `G` on `n ≥ 2` vertices, the remaining non-tree
subgraph `G \ T` is `Δ(G)`-edge-colorable (`χ'(G \ T) ≤ Δ(G)`). -/
theorem edgeColorable_sdiff_spanningTree (G T : SimpleGraph V)
    [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hTG : T ≤ G) (hT : T.IsTree) :
    (G \ T).EdgeColorable G.maxDegree ∧ (G \ T).chromaticIndex ≤ (G.maxDegree : ℕ∞) := by
  classical
  obtain ⟨_, hmax_sdiff, h1le⟩ := maxDegree_sdiff_spanningTree_le G T hcard hTG hT
  have hvizing := simpleGraph_edgeColorable_maxDegree_add_one (G \ T)
  have hle : (G \ T).maxDegree + 1 ≤ G.maxDegree := by omega
  have hcol : (G \ T).EdgeColorable G.maxDegree := hvizing.mono hle
  exact ⟨hcol, (SimpleGraph.chromaticIndex_le_iff_edgeColorable (G \ T)).mpr hcol⟩

/-- **Eq. (14) (`eq:cond2`, `main.tex:496`)**: difference between the worst-case DFS edge-layer
depth bound `(n - 1) + Δ` and the Vizing edge-coloring depth bound `Δ + 1` is `n - 2`; likewise
the CNOT-layer bound increase vs edge-coloring-optimized `(1 + 2Δ)` is `n - 2`, and vs traditional
`(2Δ + 2)` is `n - 3 ≤ n - 2`. (Replaces the erroneous `arXiv:2106.02812v4` ceiling-depth
formula `n - 1 + ⌈(m - n + 1)/Δ⌉ - ⌈m/(Δ + 1)⌉`, which underestimated residual triangle layers
such as `K₄`.) -/
theorem dfs_depth_bound_increase (n Δ : ℕ) (hn : 2 ≤ n) :
    ((n - 1) + Δ) - (Δ + 1) = n - 2 ∧
    ((n - 1) + 2 * Δ) - (1 + 2 * Δ) = n - 2 ∧
    ((n - 1) + 2 * Δ) - (2 * (Δ + 1)) = n - 3 ∧
    ((n - 1) + 2 * Δ) - 2 * Δ = n - 1 := by
  omega

/-- **Eq. (15) (`eq:condition`, `main.tex:501–504`)**: for every `n ≥ 2`, the depth-vs-CNOT
trade-off inequality `n - 2 ≤ λ · (n - 1)` is equivalent to `(n - 2) / (n - 1) ≤ λ`. (Formalizes
the authors' updated Vizing-layer threshold, replacing `arXiv:2106.02812v4`'s erroneous ceiling
inequality `n ≥ 1 + m/((Δ + 1)(Δ(λ - 1) + 1))`.) -/
theorem dfs_useful_lambda_iff {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    ((n - 2 : ℕ) : ℝ) ≤ lam * ((n - 1 : ℕ) : ℝ) ↔
      ((n : ℝ) - 2) / ((n : ℝ) - 1) ≤ lam := by
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [h1, h2, div_le_iff₀ hpos]

/-- Strict upper bound `(n - 2) / (n - 1) < 1` for every `n ≥ 2` (`main.tex:527`). -/
theorem lambda_threshold_lt_one {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) - 2) / ((n : ℝ) - 1) < 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_lt_one hpos]
  linarith

/-- Asymptotic limit `(n - 2) / (n - 1) → 1` as `n → ∞` (`main.tex:527`). -/
theorem lambda_threshold_tendsto_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have hrew : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) - 2) / ((n : ℝ) - 1) = 1 - 1 / ((n : ℝ) - 1) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hne : ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [hne]
    ring
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsub
  simpa using tendsto_const_nhds.sub hinv

/-- **Universal sufficiency of `λ ≥ 1` (`main.tex:527`)**:
On any quantum hardware with `λ ≥ 1`, for every `n ≥ 2`, every depth increase `N₁ ≤ n - 1`
(covering both the worst-case bound `N₁ = n - 2` of Eq. (14) and the Class-1 bound `N₁ = n - 1`),
and `k₁ = n - 1 ≤ k`, the DFS-optimized circuit satisfies `pSuccessOpt ≥ pSuccess`. -/
theorem dfs_useful_of_one_le_lambda {p_cx t_cx T1 : ℝ}
    (hp1 : p_cx < 1) (ht : 0 < t_cx) (hT1 : 0 < T1)
    (hlam : 1 ≤ deviceLambda p_cx t_cx T1)
    {n k N N₁ : ℕ} (hk : n - 1 ≤ k) (hN₁ : N₁ ≤ n - 1) :
    pSuccess p_cx t_cx T1 k N ≤ pSuccessOpt p_cx t_cx T1 k N (n - 1) N₁ := by
  rw [pSuccessOpt_ge_pSuccess_iff hp1 ht hT1 hk]
  have hN₁' : (N₁ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hN₁
  have hnn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Table 1 (`tab:lambda`, `main.tex:508–527`)**: all four reported IBM Quantum devices
(`ibmq_manhattan` `3.6`, `ibmq_montreal` `2.47`, `ibmq_sydney` `3.35`, `ibmq_melbourne` `2.03`)
satisfy `λ ≥ 1` and therefore strictly exceed the DFS threshold `(n - 2) / (n - 1)` for every
`n ≥ 2`. -/
theorem ibm_devices_satisfy_dfs_threshold {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) - 2) / ((n : ℝ) - 1) < (3.6 : ℝ) ∧
    ((n : ℝ) - 2) / ((n : ℝ) - 1) < (2.47 : ℝ) ∧
    ((n : ℝ) - 2) / ((n : ℝ) - 1) < (3.35 : ℝ) ∧
    ((n : ℝ) - 2) / ((n : ℝ) - 1) < (2.03 : ℝ) := by
  have hlt := lambda_threshold_lt_one hn
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Joint non-vacuity witness on intended-domain objects -/

/-- Concrete joint non-vacuity witness: on the connected 2-regular graph `c4Graph` (`n = 4`,
`m = 4`, `Δ = 2`) with realistic superconducting device parameters (`p_cx = 1/100`, `t_cx = 300`,
`T1 = 100000`), all hypotheses of the DFS optimization theorem, residual Vizing edge-coloring
theorem, and error-reduction criterion hold simultaneously with `λ ≥ 10/3 > 1`. -/
theorem joint_nonvacuity_witness_c4 :
    c4Graph.Connected ∧
    (1 : ℝ) ≤ deviceLambda (1 / 100) 300 100000 ∧
    (∃ (D : SimpleGraph (Fin 4)) (sched : List (EdgeStep 4)),
      c4Graph.IsDFSTreeAt D 0 ∧
      CoversGraph c4Graph sched ∧
      IsCorCondValid sched ∧
      optimizedCount sched = 3 ∧
      (c4Graph \ D).EdgeColorable 2) ∧
    pSuccess (1 / 100) 300 100000 8 4 ≤ pSuccessOpt (1 / 100) 300 100000 8 4 3 2 := by
  classical
  have hconn : c4Graph.Connected := c4Graph_connected
  have hlam : (1 : ℝ) ≤ deviceLambda (1 / 100) 300 100000 := by
    unfold deviceLambda
    have hlog : Real.log (1 - (1 / 100 : ℝ)) ≤ -(1 / 100 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 100)
      linarith
    linarith
  obtain ⟨D, sched, hD, hcov, hval, hopt, -, -⟩ := theorem_dfs_optimization c4Graph hconn 0
  have hmax2 : c4Graph.maxDegree = 2 := by
    have hdeg_all : ∀ v : Fin 4, c4Graph.degree v = 2 := by
      intro v
      fin_cases v
      · have h : c4Graph.neighborFinset 0 = {1, 3} := by
          ext w; rw [SimpleGraph.mem_neighborFinset, c4Graph_adj]; fin_cases w <;> decide
        change (c4Graph.neighborFinset 0).card = 2; rw [h]; decide
      · have h : c4Graph.neighborFinset 1 = {0, 2} := by
          ext w; rw [SimpleGraph.mem_neighborFinset, c4Graph_adj]; fin_cases w <;> decide
        change (c4Graph.neighborFinset 1).card = 2; rw [h]; decide
      · have h : c4Graph.neighborFinset 2 = {1, 3} := by
          ext w; rw [SimpleGraph.mem_neighborFinset, c4Graph_adj]; fin_cases w <;> decide
        change (c4Graph.neighborFinset 2).card = 2; rw [h]; decide
      · have h : c4Graph.neighborFinset 3 = {0, 2} := by
          ext w; rw [SimpleGraph.mem_neighborFinset, c4Graph_adj]; fin_cases w <;> decide
        change (c4Graph.neighborFinset 3).card = 2; rw [h]; decide
    exact le_antisymm (c4Graph.maxDegree_le_of_forall_degree_le 2 fun v ↦ (hdeg_all v).le)
      (hdeg_all 0 ▸ c4Graph.degree_le_maxDegree 0)
  have hres : (c4Graph \ D).EdgeColorable 2 :=
    hmax2 ▸ (edgeColorable_sdiff_spanningTree c4Graph D (by simp) hD.le hD.isTree).1
  have hsucc := dfs_useful_of_one_le_lambda (p_cx := 1 / 100) (t_cx := 300) (T1 := 100000)
    (by norm_num) (by norm_num) (by norm_num) hlam (n := 4) (k := 8) (N := 4) (N₁ := 2)
    (by omega) (by omega)
  exact ⟨hconn, hlam, ⟨D, sched, hD, hcov, hval, hopt, hres⟩, hsucc⟩

end DepthTradeoff

end Papers.arxiv_2106_02812
