module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.CountableBellman
public import Papers.arxiv_2109_12562.ActionSpace
public import Papers.arxiv_2109_12562.ClosedLoop
public import Papers.arxiv_2109_12562.CostAlgebra
public import Papers.arxiv_2109_12562.CostProposition

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Countable and Truncated Pre-Decision MDP Formulation (Section IV-C, Remark 4)

Formalizes the Section IV-C MDP formulation (Eqs. (24)–(25)), Remark 4 truncated state spaces and
iteration bounds, and Bellman optimality (`CountableBellman`) for `arXiv:2109.12562v5`, together
with the counterexample showing why the literal printed rules in Eqs. (17)–(18) are non-Markovian.

## Main declarations

- `Papers.«arxiv-2109.12562».literal_mdp_nonmarkov_disproof`: refutation of Markov causality for
  the literal transition `paperStateStep` / `paperStateTraj` (Eqs. (17)–(18)).
- `Papers.«arxiv-2109.12562».bernPMF`, `Papers.«arxiv-2109.12562».pmfPiFin`.
- `Papers.«arxiv-2109.12562».WncsMdpState`, `Papers.«arxiv-2109.12562».wncsMdpKernel`,
  `Papers.«arxiv-2109.12562».wncsMdpCost`: repaired full countable pre-decision MDP.
- `Papers.«arxiv-2109.12562».AoiTruncatedState`,
  `Papers.«arxiv-2109.12562».card_aoiTruncatedState`: truncated AoI state space and its
  cardinality $|\mathcal{S}_L| = L^{2\sum v_i + 2N}$ (Remark 4).
- `Papers.«arxiv-2109.12562».TruncatedMdpState`, `Papers.«arxiv-2109.12562».truncMdpKernel`,
  `Papers.«arxiv-2109.12562».truncMdpCost`: finite-state truncated pre-decision MDP with
  Bellman fixed points, greedy optimal policy, finite-horizon agreement, and truncation error
  bound (`CountableBellman`).

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Section IV-A (Eqs. (17)–(19), lines 493–530):
    `literal_mdp_nonmarkov_disproof`, `WncsMdpState`.
  - Section IV-C (Eqs. (24)–(25), Remark 4, lines 630–669): `wncsMdpKernel`, `wncsMdpCost`,
    `AoiTruncatedState`, `card_aoiTruncatedState`, `TruncatedMdpState`,
    `truncMdp_bellman_optimalValue`, `truncMdp_optimalValue_eq_sInf_discountedCost`,
    `abs_truncMdpDiscountedCost_sub_le`.
  - Section V-A (Eq. (26), lines 709–715): `truncMdp_bellmanQ_optimalQValue`,
    `truncMdp_optimalValue_eq_inf_optimalQValue`.

## Formalization notes

- `Manuscript.tex:493–524, 631` (Eqs. (17)–(18) and Section IV-C): the literal update depends on
  future reception $\gamma_{k+1}$ (`paperStateStep`); repaired by the pre-decision state
  `ExtendedAoiState` and `preExtStateStep` (`WncsMdpState`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_12562

/-! ### Non-Markovianity counterexample for literal `paperStateStep` -/

section NonMarkovDisproof

/-- **Disproof of Literal Markov Causality (Eqs. (17)–(18), Section IV-C, `Manuscript.tex:631`)**:
`paperStateTraj s₀ β γ 1` depends on $\gamma_1$ (the slot-$1$ outcome under $a_1$), so two schedules
sharing `(s₀, β 0, γ 0)` but differing at $\gamma_1$ produce distinct states at $k = 1$, failing
Markovianity w.r.t. `(s₀, a₀)`. -/
theorem literal_mdp_nonmarkov_disproof :
    let β : ℕ → Bool := fun _ ↦ false
    let γ₁ : ℕ → Bool := fun k ↦ decide (k = 1)
    let γ₂ : ℕ → Bool := fun _ ↦ false
    γ₁ 0 = γ₂ 0 ∧
    (∀ s₀ : AoiState 1, 1 ≤ s₀.eta 0 →
      paperStateTraj s₀ β γ₁ 1 ≠ paperStateTraj s₀ β γ₂ 1) ∧
    (∀ s₀ : AoiState 1, s₀.tau 0 ≠ s₀.tau 1 →
      paperStateTraj s₀ β γ₁ 1 ≠ paperStateTraj s₀ β γ₂ 1) ∧
    ∃ s₀ : AoiState 1, 1 ≤ s₀.eta 0 ∧ s₀.tau 0 ≠ s₀.tau 1 ∧
      paperStateTraj s₀ β γ₁ 1 ≠ paperStateTraj s₀ β γ₂ 1 := by
  intro β γ₁ γ₂
  have h0 : γ₁ 0 = γ₂ 0 := rfl
  have h1t : γ₁ 1 = true := rfl
  have h1f : γ₂ 1 = false := rfl
  have hEta : ∀ s₀ : AoiState 1, 1 ≤ s₀.eta 0 →
      paperStateTraj s₀ β γ₁ 1 ≠ paperStateTraj s₀ β γ₂ 1 := by
    intro s₀ hs₀ heq
    have hη := congrArg (fun st : AoiState 1 ↦ st.eta 0) heq
    simp only [paperStateTraj_succ, paperStateTraj_zero, paperStateStep_eta,
      paperEtaUpdate_zero, h1t, h1f, ↓reduceIte, Bool.false_eq_true] at hη
    omega
  have hTau : ∀ s₀ : AoiState 1, s₀.tau 0 ≠ s₀.tau 1 →
      paperStateTraj s₀ β γ₁ 1 ≠ paperStateTraj s₀ β γ₂ 1 := by
    intro s₀ hs₀ heq
    have hτ := congrArg (fun st : AoiState 1 ↦ st.tau 1) heq
    simp only [paperStateTraj_succ, paperStateTraj_zero, paperStateStep_tau] at hτ
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, paperTauUpdate_succ, paperTauUpdate_succ,
      h1t, h1f] at hτ
    exact hs₀ hτ
  let s₀ : AoiState 1 := ⟨![1, 2], ![1, 1]⟩
  exact ⟨h0, hEta, hTau, s₀, by decide, by decide, hEta s₀ (by decide)⟩

end NonMarkovDisproof

/-! ### Bernoulli and finite-product `PMF` helpers -/

section PmfHelpers

/-- Bernoulli `PMF` on `Bool` with parameter `p ∈ [0, 1]`. -/
noncomputable def bernPMF (p : ℝ) (hp : p ∈ Set.Icc 0 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)])

@[simp, grind =]
lemma bernPMF_apply_true (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    bernPMF p hp true = ENNReal.ofReal p := by
  simp [bernPMF]

@[simp, grind =]
lemma bernPMF_apply_false (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    bernPMF p hp false = ENNReal.ofReal (1 - p) := by
  simp [bernPMF]

@[grind =]
lemma bernPMF_toReal_true (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (bernPMF p hp true).toReal = p := by
  simp [hp.1]

@[grind =]
lemma bernPMF_toReal_false (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (bernPMF p hp false).toReal = 1 - p := by
  simp [sub_nonneg.mpr hp.2]

/-- Finite independent product `PMF` over a `Fin n`-indexed family of distributions. -/
noncomputable def pmfPiFin : ∀ {n : ℕ} {α : Fin n → Type*},
    ((i : Fin n) → PMF (α i)) → PMF ((i : Fin n) → α i)
  | 0, _, _ => PMF.pure (fun i : Fin 0 ↦ i.elim0)
  | _ + 1, _, p =>
    (p 0).bind fun x₀ ↦ (pmfPiFin fun i ↦ p i.succ).map fun xs ↦ Fin.cons x₀ xs

@[simp, grind =]
lemma pmfPiFin_apply {n : ℕ} {α : Fin n → Type*} (p : (i : Fin n) → PMF (α i))
    (x : (i : Fin n) → α i) :
    pmfPiFin p x = ∏ i : Fin n, p i (x i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    change PMF.pure (fun i : Fin 0 ↦ i.elim0) x = 1
    rw [PMF.pure_apply]
    simp [Subsingleton.elim x (fun i : Fin 0 ↦ i.elim0)]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    dsimp only [pmfPiFin]
    rw [PMF.bind_apply, tsum_eq_single (x 0)]
    · rw [PMF.map_apply, tsum_eq_single (Fin.tail x)]
      · simp only [Fin.cons_self_tail, ↓reduceIte, ih]
        rfl
      · intro xs hxs
        have hne : x ≠ Fin.cons (x 0) xs := fun h ↦ hxs (by
          ext i
          exact congrArg (fun f : (j : Fin (n + 1)) → α j ↦ f i.succ) h.symm)
        simp [hne]
    · intro y hy
      rw [PMF.map_apply]
      have h0 : ∀ xs, ¬ x = Fin.cons y xs := fun xs h ↦ hy (by
        exact (congrArg (fun f : (j : Fin (n + 1)) → α j ↦ f 0) h).symm)
      simp [h0]

lemma pmfPiFin_toReal {n : ℕ} {α : Fin n → Type*} (p : (i : Fin n) → PMF (α i))
    (x : (i : Fin n) → α i) :
    (pmfPiFin p x).toReal = ∏ i : Fin n, (p i (x i)).toReal := by
  rw [pmfPiFin_apply, ENNReal.toReal_prod]

end PmfHelpers

/-! ### Repaired full countable pre-decision MDP (`sec:MDP`) -/

section FullWncsMdp

/-- Repaired full countable pre-decision MDP state $\mathbf{s}_k^{\mathrm{pre}} =
(\mathbf{s}_{1,k}^{\mathrm{pre}}, \dots, \mathbf{s}_{N,k}^{\mathrm{pre}})$ combining
`ExtendedAoiState (net.plants i).v` across all plants $i \in \mathrm{Fin}\,N$. -/
abbrev WncsMdpState (net : WncsNetwork) : Type :=
  (i : Fin net.N) → ExtendedAoiState (net.plants i).v

/-- Uplink packet success probability $\mathbb{P}(\beta_{i,k} = 1 \mid a_k)$ under action `a`. -/
def upSuccessProb (net : WncsNetwork) (a : SchedAction net.N net.M) (i : Fin net.N) : ℝ :=
  match a.uplinkFreq i with | some m => net.xiS m i | none => 0

lemma upSuccessProb_def (net : WncsNetwork) (a : SchedAction net.N net.M) (i : Fin net.N) :
    upSuccessProb net a i =
      match a.uplinkFreq i with | some m => net.xiS m i | none => 0 := by rfl

lemma upSuccessProb_mem_Icc (net : WncsNetwork) (a : SchedAction net.N net.M) (i : Fin net.N) :
    upSuccessProb net a i ∈ Set.Icc 0 1 := by
  rw [upSuccessProb_def]
  cases a.uplinkFreq i with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some m => exact net.hxiS m i

/-- Downlink packet success probability $\mathbb{P}(\gamma_{i,k} = 1 \mid a_k)$ under action `a`.
-/
def dnSuccessProb (net : WncsNetwork) (a : SchedAction net.N net.M) (i : Fin net.N) : ℝ :=
  match a.downlinkFreq i with | some m => net.xiC m i | none => 0

lemma dnSuccessProb_def (net : WncsNetwork) (a : SchedAction net.N net.M) (i : Fin net.N) :
    dnSuccessProb net a i =
      match a.downlinkFreq i with | some m => net.xiC m i | none => 0 := by rfl

lemma dnSuccessProb_mem_Icc (net : WncsNetwork) (a : SchedAction net.N net.M) (i : Fin net.N) :
    dnSuccessProb net a i ∈ Set.Icc 0 1 := by
  rw [dnSuccessProb_def]
  cases a.downlinkFreq i with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some m => exact net.hxiC m i

/-- Bernoulli law of the slot uplink ACK $\beta_{i,k}$ for plant `i` under action `a`. -/
noncomputable def plantBetaPMF (net : WncsNetwork) (a : SchedAction net.N net.M)
    (i : Fin net.N) : PMF Bool :=
  bernPMF (upSuccessProb net a i) (upSuccessProb_mem_Icc net a i)

lemma plantBetaPMF_def (net : WncsNetwork) (a : SchedAction net.N net.M) (i : Fin net.N) :
    plantBetaPMF net a i = bernPMF (upSuccessProb net a i) (upSuccessProb_mem_Icc net a i) :=
  by rfl

/-- Bernoulli law of the slot downlink ACK $\gamma_{i,k}$ for plant `i` under action `a`. -/
noncomputable def plantGammaPMF (net : WncsNetwork) (a : SchedAction net.N net.M)
    (i : Fin net.N) : PMF Bool :=
  bernPMF (dnSuccessProb net a i) (dnSuccessProb_mem_Icc net a i)

lemma plantGammaPMF_def (net : WncsNetwork) (a : SchedAction net.N net.M) (i : Fin net.N) :
    plantGammaPMF net a i = bernPMF (dnSuccessProb net a i) (dnSuccessProb_mem_Icc net a i) :=
  by rfl

/-- Per-plant pre-decision AoI transition kernel induced by action `a`. -/
noncomputable def wncsMdpPlantKernel (net : WncsNetwork) (a : SchedAction net.N net.M)
    (i : Fin net.N) (s : ExtendedAoiState (net.plants i).v) :
    PMF (ExtendedAoiState (net.plants i).v) :=
  (plantBetaPMF net a i).bind fun β ↦
    (plantGammaPMF net a i).map fun γ ↦ preExtStateStep s β γ

lemma wncsMdpPlantKernel_def (net : WncsNetwork) (a : SchedAction net.N net.M)
    (i : Fin net.N) (s : ExtendedAoiState (net.plants i).v) :
    wncsMdpPlantKernel net a i s =
      (plantBetaPMF net a i).bind fun β ↦
        (plantGammaPMF net a i).map fun γ ↦ preExtStateStep s β γ := by rfl

/-- Full countable MDP transition kernel $P(\mathbf{s}_{k+1}^{\mathrm{pre}} \mid
\mathbf{s}_k^{\mathrm{pre}}, \mathbf{a}_k)$ (Section IV-C). -/
noncomputable def wncsMdpKernel (net : WncsNetwork) (s : WncsMdpState net)
    (a : SchedAction net.N net.M) : PMF (WncsMdpState net) :=
  pmfPiFin fun i ↦ wncsMdpPlantKernel net a i (s i)

lemma wncsMdpKernel_def (net : WncsNetwork) (s : WncsMdpState net)
    (a : SchedAction net.N net.M) :
    wncsMdpKernel net s a = pmfPiFin fun i ↦ wncsMdpPlantKernel net a i (s i) := by rfl

@[simp, grind =]
lemma wncsMdpKernel_apply (net : WncsNetwork) (s : WncsMdpState net)
    (a : SchedAction net.N net.M) (s' : WncsMdpState net) :
    wncsMdpKernel net s a s' = ∏ i : Fin net.N, wncsMdpPlantKernel net a i (s i) (s' i) := by
  rw [wncsMdpKernel_def net s a, pmfPiFin_apply]

lemma wncsMdpKernel_toReal (net : WncsNetwork) (s : WncsMdpState net)
    (a : SchedAction net.N net.M) (s' : WncsMdpState net) :
    (wncsMdpKernel net s a s').toReal =
      ∏ i : Fin net.N, (wncsMdpPlantKernel net a i (s i) (s' i)).toReal := by
  rw [wncsMdpKernel_apply net s a s', ENNReal.toReal_prod]

/-- Per-plant expected stage cost $c_i(\mathbf{s}_i, \mathbf{a}) = J^x_i(\mathbf{s}_i) +
\mathbb{E}[J^u_i(\mathbf{s}_i^{\mathrm{pre}}, \gamma_i) \mid \mathbf{a}]$ (Eq. (24)). -/
noncomputable def wncsMdpPlantCost (P : LinearPlant) (Sx : Matrix (Fin P.n) (Fin P.n) ℝ)
    (Su : Matrix (Fin P.m) (Fin P.m) ℝ) (pγ : PMF Bool) (s : ExtendedAoiState P.v) : ℝ :=
  stateCost P Sx s.toAoiState + ∑ γ : Bool, (pγ γ).toReal * repairedCtrlCost P Su s γ

lemma wncsMdpPlantCost_def (P : LinearPlant) (Sx : Matrix (Fin P.n) (Fin P.n) ℝ)
    (Su : Matrix (Fin P.m) (Fin P.m) ℝ) (pγ : PMF Bool) (s : ExtendedAoiState P.v) :
    wncsMdpPlantCost P Sx Su pγ s =
      stateCost P Sx s.toAoiState + ∑ γ : Bool, (pγ γ).toReal * repairedCtrlCost P Su s γ :=
  by rfl

/-- Total expected per-step MDP cost $c(\mathbf{s}^{\mathrm{pre}}, \mathbf{a}) =
\sum_{i=1}^N c_i(\mathbf{s}_i^{\mathrm{pre}}, \mathbf{a})$ (Eq. (24)). -/
noncomputable def wncsMdpCost (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (s : WncsMdpState net) (a : SchedAction net.N net.M) : ℝ :=
  ∑ i : Fin net.N, wncsMdpPlantCost (net.plants i) (Sx i) (Su i) (plantGammaPMF net a i) (s i)

lemma wncsMdpCost_def (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (s : WncsMdpState net) (a : SchedAction net.N net.M) :
    wncsMdpCost net Sx Su s a = ∑ i : Fin net.N,
      wncsMdpPlantCost (net.plants i) (Sx i) (Su i) (plantGammaPMF net a i) (s i) := by rfl

@[simp, grind =]
lemma wncsMdpCost_apply (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (s : WncsMdpState net) (a : SchedAction net.N net.M) :
    wncsMdpCost net Sx Su s a = ∑ i : Fin net.N, (stateCost (net.plants i) (Sx i) (s i).toAoiState +
      ∑ γ : Bool, (plantGammaPMF net a i γ).toReal *
        repairedCtrlCost (net.plants i) (Su i) (s i) γ) := by
  rw [wncsMdpCost_def net Sx Su s a]
  exact Finset.sum_congr rfl fun i _ ↦ wncsMdpPlantCost_def _ _ _ _ _

lemma preExtStateStep_coord_bounds {v M : ℕ} {s : ExtendedAoiState v}
    (hPos : (∀ j, 1 ≤ s.tau j) ∧ (∀ j, 1 ≤ s.eta j))
    (hLe : (∀ j, s.tau j ≤ M) ∧ (∀ j, s.eta j ≤ M)) (β γ : Bool) :
    ((∀ j, 1 ≤ (preExtStateStep s β γ).tau j) ∧ (∀ j, 1 ≤ (preExtStateStep s β γ).eta j)) ∧
    ((∀ j, (preExtStateStep s β γ).tau j ≤ M + 1) ∧
      (∀ j, (preExtStateStep s β γ).eta j ≤ M + 1)) := by
  refine ⟨⟨Fin.cases ?_ (fun j ↦ ?_), Fin.cases ?_ (fun j ↦ ?_)⟩,
      ⟨Fin.cases ?_ (fun j ↦ ?_), Fin.cases ?_ (fun j ↦ ?_)⟩⟩
  · simp only [preExtStateStep_tau, preTauUpdate_zero]; split_ifs <;> have := hPos.1 0 <;> omega
  · simp only [preExtStateStep_tau, preTauUpdate_succ]
    split_ifs <;> [exact hPos.1 j.castSucc; exact hPos.1 j.succ]
  · simp only [preExtStateStep_eta, preEtaUpdate_zero]; split_ifs <;> have := hPos.2 0 <;> omega
  · simp only [preExtStateStep_eta, preEtaUpdate_succ]
    split_ifs <;> [exact hPos.2 j.castSucc; exact hPos.2 j.succ]
  · simp only [preExtStateStep_tau, preTauUpdate_zero]; split_ifs <;> have := hLe.1 0 <;> omega
  · simp only [preExtStateStep_tau, preTauUpdate_succ]
    split_ifs <;> [exact (hLe.1 j.castSucc).trans (Nat.le_succ M);
      exact (hLe.1 j.succ).trans (Nat.le_succ M)]
  · simp only [preExtStateStep_eta, preEtaUpdate_zero]; split_ifs <;> have := hLe.2 0 <;> omega
  · simp only [preExtStateStep_eta, preEtaUpdate_succ]
    split_ifs <;> [exact (hLe.2 j.castSucc).trans (Nat.le_succ M);
      exact (hLe.2 j.succ).trans (Nat.le_succ M)]

lemma wncsMdpKernel_support_bounds (net : WncsNetwork) {M : ℕ}
    {s : WncsMdpState net}
    (hs1 : ∀ i, (∀ j, 1 ≤ (s i).tau j) ∧ (∀ j, 1 ≤ (s i).eta j))
    (hsM : ∀ i, (∀ j, (s i).tau j ≤ M) ∧ (∀ j, (s i).eta j ≤ M))
    (a : SchedAction net.N net.M) {s' : WncsMdpState net}
    (hs' : s' ∈ (wncsMdpKernel net s a).support) :
    (∀ i, (∀ j, 1 ≤ (s' i).tau j) ∧ (∀ j, 1 ≤ (s' i).eta j)) ∧
    (∀ i, (∀ j, (s' i).tau j ≤ M + 1) ∧ (∀ j, (s' i).eta j ≤ M + 1)) := by
  have hne : ∀ i : Fin net.N, wncsMdpPlantKernel net a i (s i) (s' i) ≠ 0 := by
    intro i hi
    apply (PMF.mem_support_iff _ _).mp hs'
    rw [wncsMdpKernel_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hstep : ∀ i : Fin net.N, ∃ β γ : Bool, s' i = preExtStateStep (s i) β γ := fun i ↦ by
    have hmem : s' i ∈ (wncsMdpPlantKernel net a i (s i)).support :=
      (PMF.mem_support_iff _ _).mpr (hne i)
    rw [wncsMdpPlantKernel, PMF.mem_support_bind_iff] at hmem
    obtain ⟨β, _, hmap⟩ := hmem
    rw [PMF.mem_support_map_iff] at hmap
    obtain ⟨γ, _, hγ⟩ := hmap
    exact ⟨β, γ, hγ.symm⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    · obtain ⟨β, γ, hEq⟩ := hstep i
      rw [hEq]
      first | exact (preExtStateStep_coord_bounds (hs1 i) (hsM i) β γ).1 |
        exact (preExtStateStep_coord_bounds (hs1 i) (hsM i) β γ).2

end FullWncsMdp

/-! ### Truncated finite MDP (`re:complexity`), `CountableBellman` optimality, and agreement -/

section TruncatedWncsMdp

/-- Truncated length-`(2v + 2)` AoI state for one plant with entries in `{1, ..., L}`
(Remark 4). -/
abbrev AoiTruncatedPlantState (v L : ℕ) : Type :=
  {s : AoiState v // (∀ j, s.tau j ∈ Finset.Icc 1 L) ∧ (∀ j, s.eta j ∈ Finset.Icc 1 L)}

/-- Truncated length-`(2v + 4)` pre-decision AoI state for one plant with entries in `{1, ..., L}`.
-/
abbrev TruncatedMdpPlantState (v L : ℕ) : Type :=
  {s : ExtendedAoiState v // (∀ j, s.tau j ∈ Finset.Icc 1 L) ∧ (∀ j, s.eta j ∈ Finset.Icc 1 L)}

/-- Local finite-type instance for `AoiTruncatedPlantState v L`. -/
local instance instFintypeAoiTruncatedPlant (v L : ℕ) :
    Fintype (AoiTruncatedPlantState v L) :=
  Fintype.ofEquiv
      ((Fin (v + 1) → ↥(Finset.Icc 1 L)) × (Fin (v + 1) → ↥(Finset.Icc 1 L)))
      { toFun := fun p ↦
          ⟨⟨fun j ↦ (p.1 j).1, fun j ↦ (p.2 j).1⟩,
            fun j ↦ (p.1 j).2, fun j ↦ (p.2 j).2⟩
        invFun := fun s ↦ (fun j ↦ ⟨s.1.tau j, s.2.1 j⟩, fun j ↦ ⟨s.1.eta j, s.2.2 j⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

/-- Local finite-type instance for `TruncatedMdpPlantState v L`. -/
local instance instFintypeTruncatedPlant (v L : ℕ) :
    Fintype (TruncatedMdpPlantState v L) :=
  Fintype.ofEquiv
      ((Fin (v + 2) → ↥(Finset.Icc 1 L)) × (Fin (v + 2) → ↥(Finset.Icc 1 L)))
      { toFun := fun p ↦
          ⟨⟨fun j ↦ (p.1 j).1, fun j ↦ (p.2 j).1⟩,
            fun j ↦ (p.1 j).2, fun j ↦ (p.2 j).2⟩
        invFun := fun s ↦ (fun j ↦ ⟨s.1.tau j, s.2.1 j⟩, fun j ↦ ⟨s.1.eta j, s.2.2 j⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

/-- Truncated post-decision AoI state space $\mathcal{S}_L$ from Remark 4. -/
abbrev AoiTruncatedState (net : WncsNetwork) (L : ℕ) : Type :=
  (i : Fin net.N) → AoiTruncatedPlantState (net.plants i).v L

/-- Truncated finite pre-decision MDP state space with all entries in `{1, ..., L}`. -/
abbrev TruncatedMdpState (net : WncsNetwork) (L : ℕ) : Type :=
  (i : Fin net.N) → TruncatedMdpPlantState (net.plants i).v L

/-- Exact cardinality $|\mathcal{S}_L| = L^{2 \sum_{i=1}^N v_i + 2N}$ from Remark 4. -/
theorem card_aoiTruncatedState (net : WncsNetwork) (L : ℕ) :
    let _ := instFintypeAoiTruncatedPlant
    Fintype.card (AoiTruncatedState net L) =
      L ^ (2 * (∑ i : Fin net.N, (net.plants i).v) + 2 * net.N) := by
  dsimp only
  have hplant : ∀ v : ℕ, Fintype.card (AoiTruncatedPlantState v L) = L ^ (2 * v + 2) := by
    intro v
    let e : AoiTruncatedPlantState v L ≃
        (Fin (v + 1) → ↥(Finset.Icc 1 L)) × (Fin (v + 1) → ↥(Finset.Icc 1 L)) :=
      { toFun := fun s ↦ (fun j ↦ ⟨s.1.tau j, s.2.1 j⟩, fun j ↦ ⟨s.1.eta j, s.2.2 j⟩)
        invFun := fun p ↦ ⟨⟨fun j ↦ (p.1 j).1, fun j ↦ (p.2 j).1⟩,
          fun j ↦ (p.1 j).2, fun j ↦ (p.2 j).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi, Fintype.card_coe,
      Nat.card_Icc, show L + 1 - 1 = L by omega, Finset.prod_const, Finset.card_fin, ← pow_add]
    congr 1; omega
  rw [Fintype.card_pi]
  simp_rw [hplant, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_fin, smul_eq_mul]
  congr 1; omega

/-- Exact cardinality $L^{2 \sum_{i=1}^N v_i + 4N}$ of the pre-decision truncated state space
`TruncatedMdpState net L`. -/
theorem card_truncatedMdpState (net : WncsNetwork) (L : ℕ) :
    let _ := instFintypeTruncatedPlant
    Fintype.card (TruncatedMdpState net L) =
      L ^ (2 * (∑ i : Fin net.N, (net.plants i).v) + 4 * net.N) := by
  dsimp only
  have hplant : ∀ v : ℕ, Fintype.card (TruncatedMdpPlantState v L) = L ^ (2 * v + 4) := by
    intro v
    let e : TruncatedMdpPlantState v L ≃
        (Fin (v + 2) → ↥(Finset.Icc 1 L)) × (Fin (v + 2) → ↥(Finset.Icc 1 L)) :=
      { toFun := fun s ↦ (fun j ↦ ⟨s.1.tau j, s.2.1 j⟩, fun j ↦ ⟨s.1.eta j, s.2.2 j⟩)
        invFun := fun p ↦ ⟨⟨fun j ↦ (p.1 j).1, fun j ↦ (p.2 j).1⟩,
          fun j ↦ (p.1 j).2, fun j ↦ (p.2 j).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi, Fintype.card_coe,
      Nat.card_Icc, show L + 1 - 1 = L by omega, Finset.prod_const, Finset.card_fin, ← pow_add]
    congr 1; omega
  rw [Fintype.card_pi]
  simp_rw [hplant, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_fin, smul_eq_mul]
  congr 1; omega

/-- Clamp natural number `x` into `{1, ..., L}` when `1 ≤ L`. -/
def clampNatOne (L x : ℕ) : ℕ := min (max x 1) L

lemma clampNatOne_mem_Icc {L : ℕ} (hL : 1 ≤ L) (x : ℕ) : clampNatOne L x ∈ Finset.Icc 1 L := by
  rw [Finset.mem_Icc, clampNatOne]
  omega

lemma clampNatOne_eq_self {L x : ℕ} (hx : x ∈ Finset.Icc 1 L) : clampNatOne L x = x := by
  rw [Finset.mem_Icc] at hx
  rw [clampNatOne]
  omega

/-- Clamp an `ExtendedAoiState v` entrywise into `{1, ..., L}`. -/
def clampExtAoi (v L : ℕ) (hL : 1 ≤ L) (s : ExtendedAoiState v) : TruncatedMdpPlantState v L :=
  ⟨⟨fun j ↦ clampNatOne L (s.tau j), fun j ↦ clampNatOne L (s.eta j)⟩,
    fun _ ↦ clampNatOne_mem_Icc hL _, fun _ ↦ clampNatOne_mem_Icc hL _⟩

/-- Clamp a full `WncsMdpState net` into `TruncatedMdpState net L`. -/
def clampTruncatedMdpState (net : WncsNetwork) (L : ℕ) (hL : 1 ≤ L)
    (s : WncsMdpState net) : TruncatedMdpState net L :=
  fun i ↦ clampExtAoi (net.plants i).v L hL (s i)

@[simp, grind =]
lemma clampTruncatedMdpState_apply (net : WncsNetwork) (L : ℕ) (hL : 1 ≤ L)
    (s : WncsMdpState net) (i : Fin net.N) :
    clampTruncatedMdpState net L hL s i = clampExtAoi (net.plants i).v L hL (s i) := by
  unfold clampTruncatedMdpState; rfl

lemma clampTruncatedMdpState_eq_self {net : WncsNetwork} {L : ℕ} (hL : 1 ≤ L)
    {s : WncsMdpState net}
    (hs1 : ∀ i, (∀ j, 1 ≤ (s i).tau j) ∧ (∀ j, 1 ≤ (s i).eta j))
    (hsL : ∀ i, (∀ j, (s i).tau j ≤ L) ∧ (∀ j, (s i).eta j ≤ L))
    (t : TruncatedMdpState net L) (ht : ∀ i, (t i).1 = s i) :
    clampTruncatedMdpState net L hL s = t := by
  ext i j
  · change clampNatOne L ((s i).tau j) = (t i).1.tau j
    rw [ht i, clampNatOne_eq_self (Finset.mem_Icc.mpr ⟨(hs1 i).1 j, (hsL i).1 j⟩)]
  · change clampNatOne L ((s i).eta j) = (t i).1.eta j
    rw [ht i, clampNatOne_eq_self (Finset.mem_Icc.mpr ⟨(hs1 i).2 j, (hsL i).2 j⟩)]

lemma clampTruncatedMdpState_val_eq_self {net : WncsNetwork} {L : ℕ} (hL : 1 ≤ L)
    {s : WncsMdpState net}
    (hs1 : ∀ i, (∀ j, 1 ≤ (s i).tau j) ∧ (∀ j, 1 ≤ (s i).eta j))
    (hsL : ∀ i, (∀ j, (s i).tau j ≤ L) ∧ (∀ j, (s i).eta j ≤ L)) (i : Fin net.N) :
    (clampTruncatedMdpState net L hL s i).1 = s i := by
  ext j
  · exact clampNatOne_eq_self (Finset.mem_Icc.mpr ⟨(hs1 i).1 j, (hsL i).1 j⟩)
  · exact clampNatOne_eq_self (Finset.mem_Icc.mpr ⟨(hs1 i).2 j, (hsL i).2 j⟩)

/-- Default all-ones state showing `TruncatedMdpState net L` is nonempty whenever `1 ≤ L`. -/
def truncDefaultState (net : WncsNetwork) (L : ℕ) (hL : 1 ≤ L) : TruncatedMdpState net L :=
  fun _ ↦ ⟨⟨fun _ ↦ 1, fun _ ↦ 1⟩,
    fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩

/-- Transition kernel of the truncated finite MDP on `TruncatedMdpState net L`. -/
noncomputable def truncMdpKernel (net : WncsNetwork) (L : ℕ) (hL : 1 ≤ L)
    (s : TruncatedMdpState net L) (a : SchedAction net.N net.M) : PMF (TruncatedMdpState net L) :=
  (wncsMdpKernel net (fun i ↦ (s i).1) a).map (clampTruncatedMdpState net L hL)

lemma truncMdpKernel_def (net : WncsNetwork) (L : ℕ) (hL : 1 ≤ L)
    (s : TruncatedMdpState net L) (a : SchedAction net.N net.M) :
    truncMdpKernel net L hL s a =
      (wncsMdpKernel net (fun i ↦ (s i).1) a).map (clampTruncatedMdpState net L hL) := by rfl

/-- Per-step cost of the truncated finite MDP on `TruncatedMdpState net L`. -/
noncomputable def truncMdpCost (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (s : TruncatedMdpState net L) (a : SchedAction net.N net.M) : ℝ :=
  wncsMdpCost net Sx Su (fun i ↦ (s i).1) a

lemma truncMdpCost_def (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (s : TruncatedMdpState net L) (a : SchedAction net.N net.M) :
    truncMdpCost net Sx Su L s a = wncsMdpCost net Sx Su (fun i ↦ (s i).1) a := by rfl

/-- Uniform stage-cost bound for the truncated finite MDP whenever `1 ≤ L`. -/
theorem exists_abs_truncMdpCost_le (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) :
    ∃ B : ℝ, ∀ s : TruncatedMdpState net L, ∀ a : SchedAction net.N net.M,
      |truncMdpCost net Sx Su L s a| ≤ B := by
  let _ : Nonempty (TruncatedMdpState net L) := ⟨truncDefaultState net L hL⟩
  let _ : Nonempty (SchedAction net.N net.M) := ⟨SchedAction.idle net.N net.M⟩
  simpa [Prod.forall] using Finite.exists_le
    fun sa : TruncatedMdpState net L × SchedAction net.N net.M ↦
      |truncMdpCost net Sx Su L sa.1 sa.2|

/-- Bellman fixed-point equation $T V^* = V^*$ for the truncated WNCS MDP. -/
theorem truncMdp_bellman_optimalValue (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1) :
    countableMdpBellmanOp (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ
        (countableMdpOptimalValue (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ) =
      countableMdpOptimalValue (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ :=
  countableMdpBellmanOp_optimalValue _ _ hϑ₀ hϑ₁ (exists_abs_truncMdpCost_le net Sx Su L hL)

/-- Bellman $Q$-value fixed-point equation (Eq. (26)) for the truncated WNCS MDP. -/
theorem truncMdp_bellmanQ_optimalQValue (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1) :
    countableMdpBellmanQOp (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ
        (countableMdpOptimalQValue (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ) =
      countableMdpOptimalQValue (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ :=
  countableMdpBellmanQOp_optimalQValue _ _ hϑ₀ hϑ₁ (exists_abs_truncMdpCost_le net Sx Su L hL)

/-- Exact state-value / $Q$-value duality $V^*(s) = \min_a Q^*(s, a)$ for the truncated MDP. -/
theorem truncMdp_optimalValue_eq_inf_optimalQValue (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1) (s : TruncatedMdpState net L) :
    countableMdpOptimalValue (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ s =
      Finset.univ.inf' Finset.univ_nonempty fun a ↦
        countableMdpOptimalQValue (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ (s, a) :=
  countableMdpOptimalValue_eq_inf_optimalQValue _ _ hϑ₀ hϑ₁
    (exists_abs_truncMdpCost_le net Sx Su L hL) s

/-- Optimality of the stationary deterministic greedy rule for the truncated WNCS MDP. -/
theorem truncMdp_discountedCost_greedyRule (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1) (s : TruncatedMdpState net L) :
    countableMdpDiscountedCost (PMF.pure s) (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ
        (RandCausalMdpStrategy.ofStationary
          (countableMdpGreedyRule (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ)) =
      countableMdpOptimalValue (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ s :=
  countableMdpDiscountedCost_ofStationary_greedyRule _ _ hϑ₀ hϑ₁
    (exists_abs_truncMdpCost_le net Sx Su L hL) s

/-- Global infimum characterization $V^*(s) = \inf_\sigma J^\sigma(\delta_s)$ over all randomized
causal scheduling strategies for the truncated WNCS MDP. -/
theorem truncMdp_optimalValue_eq_sInf_discountedCost (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1) (s : TruncatedMdpState net L) :
    countableMdpOptimalValue (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ s =
      sInf (Set.range fun σ : RandCausalMdpStrategy (TruncatedMdpState net L)
          (SchedAction net.N net.M) ↦
        countableMdpDiscountedCost (PMF.pure s) (truncMdpKernel net L hL)
          (truncMdpCost net Sx Su L) ϑ σ) :=
  countableMdpOptimalValue_eq_sInf_discountedCost _ _ hϑ₀ hϑ₁
    (exists_abs_truncMdpCost_le net Sx Su L hL) s

private lemma pmf_bind_congr {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext y
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have ha0 : p a = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr ha)
    simp [ha0]

/-- Restriction of a causal strategy on `WncsMdpState net` to `TruncatedMdpState net L`. -/
def truncStrategy {net : WncsNetwork} (L : ℕ)
    (σ : RandCausalMdpStrategy (WncsMdpState net) (SchedAction net.N net.M)) :
    RandCausalMdpStrategy (TruncatedMdpState net L) (SchedAction net.N net.M) :=
  fun r htr ↦ σ r fun q i ↦ (htr q i).1

lemma truncStrategy_def {net : WncsNetwork} (L : ℕ)
    (σ : RandCausalMdpStrategy (WncsMdpState net) (SchedAction net.N net.M)) :
    truncStrategy L σ = fun r htr ↦ σ r fun q i ↦ (htr q i).1 := by
  unfold truncStrategy; rfl

@[simp, grind =]
lemma truncStrategy_apply {net : WncsNetwork} (L : ℕ)
    (σ : RandCausalMdpStrategy (WncsMdpState net) (SchedAction net.N net.M))
    (r : ℕ) (htr : Fin (r + 1) → TruncatedMdpState net L) :
    truncStrategy L σ r htr = σ r fun q i ↦ (htr q i).1 := by
  rw [truncStrategy_def]

private lemma truncMdp_trajLaw_eq_full {net : WncsNetwork} {M₀ L : ℕ} (hM₀ : 1 ≤ M₀)
    (hL : 1 ≤ L) {s₀ : WncsMdpState net}
    (hs1 : ∀ i, (∀ j, 1 ≤ (s₀ i).tau j) ∧ (∀ j, 1 ≤ (s₀ i).eta j))
    (hsM : ∀ i, (∀ j, (s₀ i).tau j ≤ M₀) ∧ (∀ j, (s₀ i).eta j ≤ M₀))
    (σ : RandCausalMdpStrategy (WncsMdpState net) (SchedAction net.N net.M)) (t : ℕ)
    (ht : M₀ + t ≤ L) :
    let clampPrefix : ∀ r, (Fin (r + 1) → WncsMdpState net) →
        (Fin (r + 1) → TruncatedMdpState net L) :=
      fun _ h q ↦ clampTruncatedMdpState net L hL (h q)
    countableMdpTrajLaw (PMF.pure (clampTruncatedMdpState net L hL s₀))
        (truncMdpKernel net L hL) (truncStrategy L σ) t =
      (countableMdpTrajLaw (PMF.pure s₀) (wncsMdpKernel net) σ t).map (clampPrefix t) ∧
    ∀ h ∈ (countableMdpTrajLaw (PMF.pure s₀) (wncsMdpKernel net) σ t).support,
      ∀ q : Fin (t + 1),
        (∀ i, (∀ j, 1 ≤ (h q i).tau j) ∧ (∀ j, 1 ≤ (h q i).eta j)) ∧
        (∀ i, (∀ j, (h q i).tau j ≤ M₀ + q) ∧ (∀ j, (h q i).eta j ≤ M₀ + q)) := by
  intro clampPrefix
  have _ := hM₀
  induction t with
  | zero =>
    refine ⟨?_, fun h hh q ↦ ?_⟩
    · rw [countableMdpTrajLaw_zero, countableMdpTrajLaw_zero, PMF.pure_map, PMF.pure_map,
        PMF.pure_map]
    · rw [countableMdpTrajLaw_zero, PMF.mem_support_map_iff] at hh
      obtain ⟨u, hu, rfl⟩ := hh
      rw [PMF.mem_support_pure_iff] at hu; subst hu
      simp only [Fin.eq_zero q, Fin.val_zero, add_zero]
      exact ⟨hs1, hsM⟩
  | succ t ih =>
    obtain ⟨ih_law, ih_bds⟩ := ih (by omega)
    have hsupp_eq : ∀ h ∈ (countableMdpTrajLaw (PMF.pure s₀) (wncsMdpKernel net) σ t).support,
        (fun q i ↦ (clampPrefix t h q i).1) = h := fun h hh ↦ by
      ext q i j
      · have hq := (ih_bds h hh q)
        have hle : ∀ i j, (h q i).tau j ≤ L := fun i' j' ↦
          (hq.2 i').1 j' |>.trans (by have := q.isLt; omega)
        have hle' : ∀ i j, (h q i).eta j ≤ L := fun i' j' ↦
          (hq.2 i').2 j' |>.trans (by have := q.isLt; omega)
        exact congrArg (fun st : ExtendedAoiState _ ↦ st.tau j)
          (clampTruncatedMdpState_val_eq_self hL hq.1 (fun i' ↦ ⟨hle i', hle' i'⟩) i)
      · have hq := (ih_bds h hh q)
        have hle : ∀ i j, (h q i).tau j ≤ L := fun i' j' ↦
          (hq.2 i').1 j' |>.trans (by have := q.isLt; omega)
        have hle' : ∀ i j, (h q i).eta j ≤ L := fun i' j' ↦
          (hq.2 i').2 j' |>.trans (by have := q.isLt; omega)
        exact congrArg (fun st : ExtendedAoiState _ ↦ st.eta j)
          (clampTruncatedMdpState_val_eq_self hL hq.1 (fun i' ↦ ⟨hle i', hle' i'⟩) i)
    have hlaw : countableMdpTrajLaw (PMF.pure (clampTruncatedMdpState net L hL s₀))
          (truncMdpKernel net L hL) (truncStrategy L σ) (t + 1) =
        (countableMdpTrajLaw (PMF.pure s₀) (wncsMdpKernel net) σ (t + 1)).map
          (clampPrefix (t + 1)) := by
      rw [countableMdpTrajLaw_succ, ih_law, PMF.bind_map, countableMdpTrajLaw_succ, PMF.map_bind]
      refine pmf_bind_congr _ _ _ fun h hh ↦ ?_
      have hpr := hsupp_eq h hh
      dsimp only [Function.comp_def]
      rw [truncStrategy_apply, hpr, PMF.map_bind]
      refine pmf_bind_congr _ _ _ fun a _ ↦ ?_
      have hlast : (fun i ↦ (clampPrefix t h (Fin.last t) i).1) = h (Fin.last t) :=
        congrFun hpr (Fin.last t)
      rw [truncMdpKernel_def, hlast, PMF.map_comp, PMF.map_comp]
      congr 1; funext s'
      ext q i j
      all_goals
        refine Fin.lastCases ?_ (fun r ↦ ?_) q
        · simp [clampPrefix, Fin.snoc_last]
        · simp [clampPrefix, Fin.snoc_castSucc]
    refine ⟨hlaw, fun h' hh' q ↦ ?_⟩
    rw [countableMdpTrajLaw_succ, PMF.mem_support_bind_iff] at hh'
    obtain ⟨h, hh, hh'⟩ := hh'
    rw [PMF.mem_support_bind_iff] at hh'
    obtain ⟨a, _, hh'⟩ := hh'
    rw [PMF.mem_support_map_iff] at hh'
    obtain ⟨s', hs', rfl⟩ := hh'
    refine Fin.lastCases ?_ (fun r ↦ ?_) q
    · rw [Fin.snoc_last]
      have hlast := ih_bds h hh (Fin.last t)
      have hs'_bds := wncsMdpKernel_support_bounds net hlast.1 hlast.2 a hs'
      simpa [Fin.val_last, add_assoc] using hs'_bds
    · rw [Fin.snoc_castSucc, Fin.val_castSucc]
      exact ih_bds h hh r

/-- Support coordinate bounds for trajectories of the full countable pre-decision MDP:
starting from `1 ≤ s₀ ≤ M₀`, every state at slot `q ≤ t` in the support of `countableMdpTrajLaw`
lies in `[1, M₀ + q]`. -/
lemma wncsMdpTrajLaw_support_bounds {net : WncsNetwork} {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    {s₀ : WncsMdpState net}
    (hs1 : ∀ i, (∀ j, 1 ≤ (s₀ i).tau j) ∧ (∀ j, 1 ≤ (s₀ i).eta j))
    (hsM : ∀ i, (∀ j, (s₀ i).tau j ≤ M₀) ∧ (∀ j, (s₀ i).eta j ≤ M₀))
    (σ : RandCausalMdpStrategy (WncsMdpState net) (SchedAction net.N net.M)) (t : ℕ)
    {h : Fin (t + 1) → WncsMdpState net}
    (hh : h ∈ (countableMdpTrajLaw (PMF.pure s₀) (wncsMdpKernel net) σ t).support)
    (q : Fin (t + 1)) :
    (∀ i, (∀ j, 1 ≤ (h q i).tau j) ∧ (∀ j, 1 ≤ (h q i).eta j)) ∧
    (∀ i, (∀ j, (h q i).tau j ≤ M₀ + q) ∧ (∀ j, (h q i).eta j ≤ M₀ + q)) :=
  (truncMdp_trajLaw_eq_full hM₀ (by omega : 1 ≤ M₀ + t) hs1 hsM σ t le_rfl).2 h hh q

private lemma tsum_pmf_map_of_retract_fintype {α β : Type*} [Fintype β] (ν : PMF α)
    (g : α → β) (lift : β → α) (hret : ∀ a ∈ ν.support, lift (g a) = a) (F : α → ℝ) :
    (∑' a : α, (ν a).toReal * F a) = ∑ b : β, ((ν.map g) b).toReal * F (lift b) := by
  classical
  let S : Finset β := Finset.univ.filter fun b ↦ b = g (lift b)
  have hS_inj : ∀ b₁ ∈ S, ∀ b₂ ∈ S, lift b₁ = lift b₂ → b₁ = b₂ := fun b₁ hb₁ b₂ hb₂ heq ↦ by
    rw [Finset.mem_filter] at hb₁ hb₂
    rw [hb₁.2, hb₂.2, heq]
  have hmap : ∀ b : β, (ν.map g) b = if b ∈ S then ν (lift b) else 0 := fun b ↦ by
    rw [PMF.map_apply]
    by_cases hb : b ∈ S
    · simp only [hb, ↓reduceIte]
      rw [tsum_eq_single (lift b)]
      · have hbeq : b = g (lift b) := (Finset.mem_filter.mp hb).2
        rw [← hbeq]; simp
      · intro a ha
        by_cases hasup : a ∈ ν.support
        · have hne : b ≠ g a := fun heq ↦ ha (by
            have := (Finset.mem_filter.mp hb).2
            rw [← hret a hasup, ← heq])
          simp [hne]
        · have h0 : ν a = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr hasup)
          simp [h0]
    · simp only [hb, ↓reduceIte]
      rw [tsum_eq_zero_iff.mpr]
      intro a
      by_cases hasup : a ∈ ν.support
      · have hne : b ≠ g a := fun heq ↦ hb (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [heq, hret a hasup]⟩)
        simp [hne]
      · have h0 : ν a = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr hasup)
        simp [h0]
  have hsum_left : ∑' a : α, (ν a).toReal * F a =
      ∑ a ∈ S.image lift, (ν a).toReal * F a := by
    refine tsum_eq_sum fun a ha ↦ ?_
    by_cases hasup : a ∈ ν.support
    · exfalso; apply ha; rw [Finset.mem_image]
      refine ⟨g a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hret a hasup]⟩,
        hret a hasup⟩
    · have h0 : ν a = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr hasup)
      simp [h0]
  have hsum_right : ∑ b : β, ((ν.map g) b).toReal * F (lift b) =
      ∑ b ∈ S, (ν (lift b)).toReal * F (lift b) := by
    calc ∑ b : β, ((ν.map g) b).toReal * F (lift b)
        = ∑ b : β, if b ∈ S then (ν (lift b)).toReal * F (lift b) else 0 := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hmap b]; split_ifs <;> simp
      _ = ∑ b ∈ S, (ν (lift b)).toReal * F (lift b) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum_left, hsum_right, Finset.sum_image hS_inj]

/-- Exact stage-cost equality between the full countable MDP and any sufficiently large
truncation `L` up to horizon `t ≤ L - M₀`. -/
theorem truncMdp_stageCost_eq_full_of_le {net : WncsNetwork}
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    {M₀ L : ℕ} (hM₀ : 1 ≤ M₀) (hL : 1 ≤ L) {s₀ : WncsMdpState net}
    (hs1 : ∀ i, (∀ j, 1 ≤ (s₀ i).tau j) ∧ (∀ j, 1 ≤ (s₀ i).eta j))
    (hsM : ∀ i, (∀ j, (s₀ i).tau j ≤ M₀) ∧ (∀ j, (s₀ i).eta j ≤ M₀))
    (σ : RandCausalMdpStrategy (WncsMdpState net) (SchedAction net.N net.M)) (t : ℕ)
    (ht : M₀ + t ≤ L) :
    countableMdpStageCost (PMF.pure (clampTruncatedMdpState net L hL s₀))
        (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) (truncStrategy L σ) t =
      countableMdpStageCost (PMF.pure s₀) (wncsMdpKernel net) (wncsMdpCost net Sx Su) σ t := by
  classical
  let _ := instFintypeTruncatedPlant
  obtain ⟨hlaw, hbds⟩ := truncMdp_trajLaw_eq_full hM₀ hL hs1 hsM σ t ht
  rw [countableMdpStageCost_apply, countableMdpStageCost_apply, hlaw, tsum_fintype]
  let ν := countableMdpTrajLaw (PMF.pure s₀) (wncsMdpKernel net) σ t
  let g : (Fin (t + 1) → WncsMdpState net) → (Fin (t + 1) → TruncatedMdpState net L) :=
    fun h q ↦ clampTruncatedMdpState net L hL (h q)
  let lift : (Fin (t + 1) → TruncatedMdpState net L) → (Fin (t + 1) → WncsMdpState net) :=
    fun htr q i ↦ (htr q i).1
  have hret : ∀ h ∈ ν.support, lift (g h) = h := fun h hh ↦ by
    ext q i j
    · have hq := hbds h hh q
      have hle : ∀ i', (∀ j', (h q i').tau j' ≤ L) ∧ (∀ j', (h q i').eta j' ≤ L) := fun i' ↦
        ⟨fun j' ↦ (hq.2 i').1 j' |>.trans (by have := q.isLt; omega),
          fun j' ↦ (hq.2 i').2 j' |>.trans (by have := q.isLt; omega)⟩
      exact congrArg (fun st : ExtendedAoiState _ ↦ st.tau j)
        (clampTruncatedMdpState_val_eq_self hL hq.1 hle i)
    · have hq := hbds h hh q
      have hle : ∀ i', (∀ j', (h q i').tau j' ≤ L) ∧ (∀ j', (h q i').eta j' ≤ L) := fun i' ↦
        ⟨fun j' ↦ (hq.2 i').1 j' |>.trans (by have := q.isLt; omega),
          fun j' ↦ (hq.2 i').2 j' |>.trans (by have := q.isLt; omega)⟩
      exact congrArg (fun st : ExtendedAoiState _ ↦ st.eta j)
        (clampTruncatedMdpState_val_eq_self hL hq.1 hle i)
  let F : (Fin (t + 1) → WncsMdpState net) → ℝ := fun h ↦
    ∑ a, (σ t h a).toReal * wncsMdpCost net Sx Su (h (Fin.last t)) a
  exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans
    (tsum_pmf_map_of_retract_fintype ν g lift hret F).symm

/-- Truncated MDP approximation error bound: if `1 ≤ M₀ ≤ L₁ ≤ L₂` and the initial state
coordinates lie in `{1, ..., M₀}`, the discounted costs at truncation levels `L₁` and `L₂` under
any causal strategy `σ` differ by at most `2 * B * ϑ ^ (L₁ + 1 - M₀) / (1 - ϑ)`, where `B` is
a uniform stage-cost bound at truncation `L₂`. -/
theorem abs_truncMdpDiscountedCost_sub_le {net : WncsNetwork}
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    {M₀ L₁ L₂ : ℕ} (hM₀ : 1 ≤ M₀) (hML₁ : M₀ ≤ L₁) (hL₁₂ : L₁ ≤ L₂) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ)
    (hϑ₁ : ϑ < 1) {s₀ : WncsMdpState net}
    (hs1 : ∀ i, (∀ j, 1 ≤ (s₀ i).tau j) ∧ (∀ j, 1 ≤ (s₀ i).eta j))
    (hsM : ∀ i, (∀ j, (s₀ i).tau j ≤ M₀) ∧ (∀ j, (s₀ i).eta j ≤ M₀))
    (σ : RandCausalMdpStrategy (WncsMdpState net) (SchedAction net.N net.M)) :
    let hL₁ : 1 ≤ L₁ := hM₀.trans hML₁
    let hL₂ : 1 ≤ L₂ := hL₁.trans hL₁₂
    ∃ B : ℝ, (∀ s a, |truncMdpCost net Sx Su L₂ s a| ≤ B) ∧
      |countableMdpDiscountedCost (PMF.pure (clampTruncatedMdpState net L₁ hL₁ s₀))
          (truncMdpKernel net L₁ hL₁) (truncMdpCost net Sx Su L₁) ϑ (truncStrategy L₁ σ) -
        countableMdpDiscountedCost (PMF.pure (clampTruncatedMdpState net L₂ hL₂ s₀))
          (truncMdpKernel net L₂ hL₂) (truncMdpCost net Sx Su L₂) ϑ (truncStrategy L₂ σ)| ≤
        2 * B * ϑ ^ (L₁ + 1 - M₀) / (1 - ϑ) := by
  intro hL₁ hL₂
  obtain ⟨B, hB₂⟩ := exists_abs_truncMdpCost_le net Sx Su L₂ hL₂
  have hB₁ : ∀ s : TruncatedMdpState net L₁, ∀ a : SchedAction net.N net.M,
      |truncMdpCost net Sx Su L₁ s a| ≤ B := fun s a ↦ by
    let s₂ : TruncatedMdpState net L₂ := fun i ↦
      ⟨(s i).1,
        fun j ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ((s i).2.1 j)).1,
          (Finset.mem_Icc.mp ((s i).2.1 j)).2.trans hL₁₂⟩,
        fun j ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ((s i).2.2 j)).1,
          (Finset.mem_Icc.mp ((s i).2.2 j)).2.trans hL₁₂⟩⟩
    simpa [truncMdpCost, s₂] using hB₂ s₂ a
  refine ⟨B, hB₂, abs_countableMdpDiscountedCost_sub_le_of_stageCost_eq
    (PMF.pure (clampTruncatedMdpState net L₁ hL₁ s₀)) (truncMdpKernel net L₁ hL₁)
    (PMF.pure (clampTruncatedMdpState net L₂ hL₂ s₀)) (truncMdpKernel net L₂ hL₂)
    hB₁ hB₂ hϑ₀ hϑ₁ (truncStrategy L₁ σ) (truncStrategy L₂ σ) (N := L₁ + 1 - M₀)
    fun t ht ↦ ?_⟩
  rw [truncMdp_stageCost_eq_full_of_le Sx Su hM₀ hL₁ hs1 hsM σ t (by omega),
    truncMdp_stageCost_eq_full_of_le Sx Su hM₀ hL₂ hs1 hsM σ t (by omega)]

end TruncatedWncsMdp

end Papers.arxiv_2109_12562
