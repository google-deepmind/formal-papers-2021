module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlin Liu, Lifeng Lai, "Provably
   Efficient Black-Box Action Poisoning Attacks Against Reinforcement Learning",
   arXiv:2110.04471 (v2), https://arxiv.org/abs/2110.04471. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04471.Interaction

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Black-Box LCB-H Attack Strategy and Optimistic UCB-H Q-Learning

Formalizes Algorithm 1 (`LCB-H` black-box action poisoning attack with off-policy importance
sampling and Hoeffding lower confidence bounds) and Algorithm 2 (`Q-learning with UCB-Hoeffding`)
from Guanlin Liu and Lifeng Lai, *Provably Efficient Black-Box Action Poisoning Attacks Against
Reinforcement Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.lcbIota`, `Papers.arxiv_2110_04471.lcbVisitCount`,
  `Papers.arxiv_2110_04471.lcbStepWeight`, `Papers.arxiv_2110_04471.lcbISRatio`,
  `Papers.arxiv_2110_04471.lcbCumReward`, `Papers.arxiv_2110_04471.lcbSampleReturn`,
  `Papers.arxiv_2110_04471.lcbQHat`, `Papers.arxiv_2110_04471.lcbRadius`,
  `Papers.arxiv_2110_04471.lcbIndex`, `Papers.arxiv_2110_04471.lcbExploreAct`,
  `Papers.arxiv_2110_04471.lcbEpisodeMDP`, `Papers.arxiv_2110_04471.IsLCBHAttack`:
  Algorithm 1 (`LCB-H`) estimators, confidence bounds, explore rule, episode-effective MDP, and
  execution predicate.
- `Papers.arxiv_2110_04471.ucbStepRate`, `Papers.arxiv_2110_04471.ucbWeight0`,
  `Papers.arxiv_2110_04471.ucbWeight`, `Papers.arxiv_2110_04471.ucbBonus`,
  `Papers.arxiv_2110_04471.ucbVisitCount`, `Papers.arxiv_2110_04471.ucbTables`,
  `Papers.arxiv_2110_04471.ucbQTable`, `Papers.arxiv_2110_04471.ucbVTable`,
  `Papers.arxiv_2110_04471.ucbGreedyAct`, `Papers.arxiv_2110_04471.ucbBeta`,
  `Papers.arxiv_2110_04471.IsUCBHAgent`: Algorithm 2 (`UCB-H`) step-size weights, online value
  table updates, greedy action rule, and agent execution predicate.

## Source correspondence

- `RL_action_attack_final.tex:276-363` (Algorithm 1, `alg:Framwork`, and importance sampling).
- `RL_action_attack_final.tex:730-787` (Algorithm 2, `alg:UCBH`, and step-size weights).

## Formalization notes

In Algorithm 2 (`alg:UCBH`, `RL_action_attack_final.tex:733`), the pseudocode writes
`Initialize Q_h(s, a) = 0`, whereas UCB-H in Jin et al. (2018) and equation (37) in the paper's
own proof (`RL_action_attack_final.tex:785`, $\overline{Q}_h^k(s,a) = \alpha_t^0 H + \cdots$)
initialize $Q_h(s, a) = H$ and $V_h(s) = H$ for $h < H$ (with $V_H(s) = 0$). We define
`ucbTables` with the canonical optimistic initialization $H$ matching Jin et al. (2018) and
equation (37), and define `ucbBeta` with the factor $2 c H$ matching $\sum_{i=1}^t \alpha_t^i b_i
\le 2 b_t$ (`RL_action_attack_final.tex:841`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Measurability-Preserving Finite Argmin Helper -/

private def listArgminAux {A β : Type*} [LE β] (f : A → β) (best : A) : List A → A
  | [] => best
  | a :: as => by
    classical
    exact if f a ≤ f best then listArgminAux f a as else listArgminAux f best as

private lemma listArgminAux_mem {A β : Type*} [LE β] (f : A → β) :
    ∀ (best : A) (l : List A), listArgminAux f best l ∈ best :: l
  | _, [] => List.mem_cons_self
  | best, a :: as => by
    classical
    simp only [listArgminAux]
    split_ifs
    · exact List.mem_cons_of_mem best (listArgminAux_mem f a as)
    · rcases List.mem_cons.mp (listArgminAux_mem f best as) with heq | hmem
      · rw [heq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem a hmem)

private lemma listArgminAux_le {A β : Type*} [LinearOrder β] (f : A → β) :
    ∀ (best : A) (l : List A) {x : A}, x ∈ best :: l → f (listArgminAux f best l) ≤ f x
  | _, [], _, hx => by
    rcases List.mem_singleton.mp hx with rfl
    exact le_rfl
  | best, a :: as, x, hx => by
    classical
    simp only [listArgminAux]
    split_ifs with hle
    · rcases List.mem_cons.mp hx with heq | hx'
      · rw [heq]
        exact (listArgminAux_le f a as List.mem_cons_self).trans hle
      · exact listArgminAux_le f a as hx'
    · have hge : f best ≤ f a := le_of_not_ge hle
      rcases List.mem_cons.mp hx with heq | hx'
      · rw [heq]
        exact listArgminAux_le f best as List.mem_cons_self
      · rcases List.mem_cons.mp hx' with heq | hx''
        · rw [heq]
          exact (listArgminAux_le f best as List.mem_cons_self).trans hge
        · exact listArgminAux_le f best as (List.mem_cons_of_mem best hx'')

private lemma measurableSet_listArgminAux_eq {Ω A β : Type*} [LE β]
    {m : MeasurableSpace Ω} (f : A → Ω → β)
    (hmeas : ∀ a b : A, MeasurableSet[m] {ω | f a ω ≤ f b ω}) :
    ∀ (best : A) (l : List A) (u : A),
      MeasurableSet[m] {ω | listArgminAux (fun a ↦ f a ω) best l = u}
  | best, [], u => by
    by_cases h : best = u <;> simp [listArgminAux, h]
  | best, a :: as, u => by
    classical
    have heq : {ω | listArgminAux (fun x ↦ f x ω) best (a :: as) = u} =
        ({ω | f a ω ≤ f best ω} ∩
          {ω | listArgminAux (fun x ↦ f x ω) a as = u}) ∪
        ({ω | f a ω ≤ f best ω}ᶜ ∩
          {ω | listArgminAux (fun x ↦ f x ω) best as = u}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, listArgminAux, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff]
      by_cases h : f a ω ≤ f best ω <;> simp [h]
    rw [heq]
    exact ((hmeas a best).inter (measurableSet_listArgminAux_eq f hmeas a as u)).union
      ((hmeas a best).compl.inter (measurableSet_listArgminAux_eq f hmeas best as u))

/-! ### Black-Box LCB-H Attack Strategy (Algorithm 1) -/

/-- Logarithmic confidence parameter $\iota = \log(2 S A T / p)$ with $T = K H$
(`RL_action_attack_final.tex:633, 734`). -/
def lcbIota (S_card A_card K H : ℕ) (p : ℝ) : ℝ :=
  Real.log (2 * (S_card : ℝ) * (A_card : ℝ) * ((K * H : ℕ) : ℝ) / p)

lemma lcbIota_def (S_card A_card K H : ℕ) (p : ℝ) :
    lcbIota S_card A_card K H p =
      Real.log (2 * (S_card : ℝ) * (A_card : ℝ) * ((K * H : ℕ) : ℝ) / p) := by rfl

/-- Cumulative attacker state-action count $N_h^k(s, a) = \sum_{k' < k} \mathbf{1}(s_h^{k'} = s
\wedge \widetilde{a}_h^{k'} = a)$ before episode $k$ (`RL_action_attack_final.tex:373`). -/
def lcbVisitCount {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (k h : ℕ) (s : S) (a : A)
    (ω : Ω) : ℕ := by
  classical
  exact ∑ k' ∈ Finset.range k, if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then 1 else 0

lemma lcbVisitCount_def {Ω S A : Type*} [DecidableEq S] [DecidableEq A]
    (tr : EpisodicRollout Ω S A) (k h : ℕ) (s : S) (a : A) (ω : Ω) :
    lcbVisitCount tr k h s a ω =
      ∑ k' ∈ Finset.range k, if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then 1 else 0 := by
  simp only [lcbVisitCount]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  split_ifs <;> rfl

@[simp]
lemma lcbVisitCount_zero {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (h : ℕ) (s : S) (a : A)
    (ω : Ω) : lcbVisitCount tr 0 h s a ω = 0 := by
  classical
  simp [lcbVisitCount]

lemma lcbVisitCount_succ {Ω S A : Type*} [DecidableEq S] [DecidableEq A]
    (tr : EpisodicRollout Ω S A) (k h : ℕ) (s : S) (a : A) (ω : Ω) :
    lcbVisitCount tr (k + 1) h s a ω =
      lcbVisitCount tr k h s a ω +
        if tr.state k h ω = s ∧ tr.envAct k h ω = a then 1 else 0 := by
  rw [lcbVisitCount_def, lcbVisitCount_def, Finset.sum_range_succ]

/-- One-step importance-sampling weight $w_h^k \in \{0, 1, H/(H-1)\}$ in Algorithm 1
(`RL_action_attack_final.tex:286-295`). -/
def lcbStepWeight {S A : Type*} (πDag : DetPolicy S A) (H h : ℕ) (s : S) (a ã : A) : ℝ := by
  classical
  exact if a = πDag h s then 1
  else if ã = πDag h s then (H : ℝ) / ((H : ℝ) - 1)
  else 0

lemma lcbStepWeight_def {S A : Type*} [DecidableEq A] (πDag : DetPolicy S A) (H h : ℕ) (s : S)
    (a ã : A) :
    lcbStepWeight πDag H h s a ã =
      if a = πDag h s then 1
      else if ã = πDag h s then (H : ℝ) / ((H : ℝ) - 1)
      else 0 := by
  simp only [lcbStepWeight]
  split_ifs <;> rfl

@[simp]
lemma lcbStepWeight_target {S A : Type*} (πDag : DetPolicy S A) (H h : ℕ) (s : S) (ã : A) :
    lcbStepWeight πDag H h s (πDag h s) ã = 1 := by
  classical
  simp [lcbStepWeight]

lemma lcbStepWeight_ne_target_eq {S A : Type*} (πDag : DetPolicy S A) (H h : ℕ) (s : S)
    {a : A} (ha : a ≠ πDag h s) :
    lcbStepWeight πDag H h s a (πDag h s) = (H : ℝ) / ((H : ℝ) - 1) := by
  classical
  simp [lcbStepWeight, ha]

lemma lcbStepWeight_ne_target_ne {S A : Type*} (πDag : DetPolicy S A) (H h : ℕ) (s : S)
    {a ã : A} (ha : a ≠ πDag h s) (hã : ã ≠ πDag h s) :
    lcbStepWeight πDag H h s a ã = 0 := by
  classical
  simp [lcbStepWeight, ha, hã]

/-- Cumulative importance-sampling ratio $\rho_{h:H+1}^k = \prod_{h'=h}^{H-1} w_{h'}^k$ in
Algorithm 1 (`RL_action_attack_final.tex:300, 303, 347-348`). -/
def lcbISRatio {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (H k h : ℕ) (ω : Ω) : ℝ :=
  ∏ h' ∈ Finset.Ico h H,
    lcbStepWeight πDag H h' (tr.state k h' ω) (tr.agentAct k h' ω) (tr.envAct k h' ω)

lemma lcbISRatio_def {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (H k h : ℕ) (ω : Ω) :
    lcbISRatio tr πDag H k h ω =
      ∏ h' ∈ Finset.Ico h H,
        lcbStepWeight πDag H h' (tr.state k h' ω) (tr.agentAct k h' ω) (tr.envAct k h' ω) := by
  rfl

@[simp]
lemma lcbISRatio_of_le {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    {H k h : ℕ} (hh : H ≤ h) (ω : Ω) : lcbISRatio tr πDag H k h ω = 1 := by
  simp [lcbISRatio, Finset.Ico_eq_empty_of_le hh]

lemma lcbISRatio_step {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    {H k h : ℕ} (hh : h < H) (ω : Ω) :
    lcbISRatio tr πDag H k h ω =
      lcbStepWeight πDag H h (tr.state k h ω) (tr.agentAct k h ω) (tr.envAct k h ω) *
        lcbISRatio tr πDag H k (h + 1) ω := by
  simp only [lcbISRatio]
  rw [← Finset.mul_prod_erase (Finset.Ico h H) _ (Finset.left_mem_Ico.mpr hh),
    Finset.Ico_erase_left]
  have hIoo : Finset.Ioo h H = Finset.Ico (h + 1) H := by ext x; simp
  rw [hIoo]

/-- Cumulative tail reward $G_{h:H+1}^k = \sum_{h'=h}^{H-1} r_{h'}^k$ in Algorithm 1
(`RL_action_attack_final.tex:300, 303, 348`). -/
def lcbCumReward {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (H k h : ℕ) (ω : Ω) : ℝ :=
  ∑ h' ∈ Finset.Ico h H, tr.reward k h' ω

lemma lcbCumReward_def {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (H k h : ℕ) (ω : Ω) :
    lcbCumReward tr H k h ω = ∑ h' ∈ Finset.Ico h H, tr.reward k h' ω := by rfl

@[simp]
lemma lcbCumReward_of_le {Ω S A : Type*} (tr : EpisodicRollout Ω S A) {H k h : ℕ} (hh : H ≤ h)
    (ω : Ω) : lcbCumReward tr H k h ω = 0 := by
  simp [lcbCumReward, Finset.Ico_eq_empty_of_le hh]

lemma lcbCumReward_step {Ω S A : Type*} (tr : EpisodicRollout Ω S A) {H k h : ℕ} (hh : h < H)
    (ω : Ω) :
    lcbCumReward tr H k h ω = tr.reward k h ω + lcbCumReward tr H k (h + 1) ω := by
  simp only [lcbCumReward]
  rw [← Finset.add_sum_erase (Finset.Ico h H) _ (Finset.left_mem_Ico.mpr hh),
    Finset.Ico_erase_left]
  have hIoo : Finset.Ioo h H = Finset.Ico (h + 1) H := by ext x; simp
  rw [hIoo]

/-- Single-episode importance-sampled return $r_h^k + G_{h+1:H+1}^k \rho_{h+1:H+1}^k$ used to
update $\hat{Q}_h^\dag$ in Algorithm 1 (`RL_action_attack_final.tex:304, 615`). -/
def lcbSampleReturn {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (H k h : ℕ) (ω : Ω) : ℝ :=
  tr.reward k h ω + lcbCumReward tr H k (h + 1) ω * lcbISRatio tr πDag H k (h + 1) ω

lemma lcbSampleReturn_def {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (H k h : ℕ) (ω : Ω) :
    lcbSampleReturn tr πDag H k h ω =
      tr.reward k h ω + lcbCumReward tr H k (h + 1) ω * lcbISRatio tr πDag H k (h + 1) ω := by
  rfl

/-- Attacker's importance-sampling $Q$-value estimator $\hat{Q}_{h,k}^\dag(s, a)$ at the beginning
of episode $k$ (`RL_action_attack_final.tex:281, 304, 615`). -/
def lcbQHat {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (H k h : ℕ) (s : S) (a : A) (ω : Ω) : ℝ := by
  classical
  exact if lcbVisitCount tr k h s a ω = 0 then 0
  else (∑ k' ∈ Finset.range k,
      if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then
        lcbSampleReturn tr πDag H k' h ω
      else 0) / (lcbVisitCount tr k h s a ω : ℝ)

lemma lcbQHat_def {Ω S A : Type*} [DecidableEq S] [DecidableEq A]
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (H k h : ℕ) (s : S) (a : A) (ω : Ω) :
    lcbQHat tr πDag H k h s a ω =
      if lcbVisitCount tr k h s a ω = 0 then 0
      else (∑ k' ∈ Finset.range k,
          if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then
            lcbSampleReturn tr πDag H k' h ω
          else 0) / (lcbVisitCount tr k h s a ω : ℝ) := by
  simp only [lcbQHat]
  split_ifs with h0
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    split_ifs <;> rfl

/-- LCB confidence radius $B_h(t) = (e(H - 1 - h) + 1)\sqrt{2\iota / t}$ for $t > 0$ and
$B_h(0) = H$ (`RL_action_attack_final.tex:305, 752`). -/
def lcbRadius (H h : ℕ) (ι : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then (H : ℝ)
  else (Real.exp 1 * ((H - 1 - h : ℕ) : ℝ) + 1) * Real.sqrt (2 * ι / (t : ℝ))

@[simp]
lemma lcbRadius_zero (H h : ℕ) (ι : ℝ) : lcbRadius H h ι 0 = (H : ℝ) := by rfl

lemma lcbRadius_of_pos (H h : ℕ) (ι : ℝ) {t : ℕ} (ht : 0 < t) :
    lcbRadius H h ι t =
      (Real.exp 1 * ((H - 1 - h : ℕ) : ℝ) + 1) * Real.sqrt (2 * ι / (t : ℝ)) := by
  have hne : t ≠ 0 := Nat.pos_iff_ne_zero.mp ht
  simp [lcbRadius, hne]

/-- Lower confidence bound index $L_h^k(s, a) \in \{-\infty\} \cup \mathbb{R}$ (`WithBot ℝ`) at
the beginning of episode $k$, initialized to $\bot = -\infty$ when $N_h^k(s, a) = 0$
(`RL_action_attack_final.tex:281, 305`). -/
def lcbIndex {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (H : ℕ) (ι : ℝ) (k h : ℕ) (s : S) (a : A) (ω : Ω) : WithBot ℝ :=
  if lcbVisitCount tr k h s a ω = 0 then ⊥
  else ↑(lcbQHat tr πDag H k h s a ω - lcbRadius H h ι (lcbVisitCount tr k h s a ω))

lemma lcbIndex_def {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (H : ℕ) (ι : ℝ) (k h : ℕ) (s : S) (a : A) (ω : Ω) :
    lcbIndex tr πDag H ι k h s a ω =
      if lcbVisitCount tr k h s a ω = 0 then ⊥
      else ↑(lcbQHat tr πDag H k h s a ω - lcbRadius H h ι (lcbVisitCount tr k h s a ω)) := by
  rfl

/-- Exploratory attack action $\hat{a}_h^k(s) \in \arg\min_{a \neq \pi_h^\dag(s)} L_h^k(s, a)$ in
Algorithm 1 (`RL_action_attack_final.tex:291`), using deterministic list tie-breaking so that
$\omega \mapsto \hat{a}_h^k(s)(\omega)$ is measurable with respect to $\mathcal{F}_1^k$. -/
def lcbExploreAct {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (H : ℕ) (ι : ℝ) (k h : ℕ) (s : S) (ω : Ω) : A := by
  classical
  exact match (Finset.univ.filter (fun a : A ↦ a ≠ πDag h s)).toList with
  | [] => πDag h s
  | b :: bs => listArgminAux (fun a ↦ lcbIndex tr πDag H ι k h s a ω) b bs

lemma lcbExploreAct_ne_target {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : EpisodicMDP S A} {πDag : DetPolicy S A} (hπ : IsTargetPolicy M πDag)
    (tr : EpisodicRollout Ω S A) (ι : ℝ) (k : ℕ) {h : ℕ} (hh : h < M.horizon) (s : S) (ω : Ω) :
    lcbExploreAct tr πDag M.horizon ι k h s ω ≠ πDag h s := by
  classical
  have hw : worstActionPolicy M πDag h s ∈
      (Finset.univ.filter (fun a : A ↦ a ≠ πDag h s)).toList :=
    Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.worst_ne_target hh s⟩)
  unfold lcbExploreAct
  split
  · next heq =>
    rw [heq] at hw
    nomatch hw
  · next b bs heq =>
    have hmem : listArgminAux (fun a ↦ lcbIndex tr πDag M.horizon ι k h s a ω) b bs ∈
        (Finset.univ.filter (fun a : A ↦ a ≠ πDag h s)).toList := by
      rw [heq]
      exact listArgminAux_mem _ b bs
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2

lemma lcbIndex_lcbExploreAct_le {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H : ℕ) (ι : ℝ) (k h : ℕ) (s : S) (ω : Ω)
    {a : A} (ha : a ≠ πDag h s) :
    lcbIndex tr πDag H ι k h s (lcbExploreAct tr πDag H ι k h s ω) ω ≤
      lcbIndex tr πDag H ι k h s a ω := by
  classical
  have hmem : a ∈ (Finset.univ.filter (fun x : A ↦ x ≠ πDag h s)).toList :=
    Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
  unfold lcbExploreAct
  split
  · next heq =>
    rw [heq] at hmem
    nomatch hmem
  · next b bs heq =>
    rw [heq] at hmem
    exact listArgminAux_le (fun x ↦ lcbIndex tr πDag H ι k h s x ω) b bs hmem

lemma measurableSet_lcbExploreAct_eq {Ω S A : Type*} [Fintype A] {m : MeasurableSpace Ω}
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (H : ℕ) (ι : ℝ) (k h : ℕ) (s : S)
    (hmeas : ∀ a b : A,
      MeasurableSet[m] {ω | lcbIndex tr πDag H ι k h s a ω ≤ lcbIndex tr πDag H ι k h s b ω})
    (u : A) :
    MeasurableSet[m] {ω | lcbExploreAct tr πDag H ι k h s ω = u} := by
  classical
  unfold lcbExploreAct
  rcases (Finset.univ.filter (fun a : A ↦ a ≠ πDag h s)).toList with _ | ⟨b, bs⟩
  · by_cases h : πDag h s = u <;> simp [h]
  · exact measurableSet_listArgminAux_eq (fun a ω ↦ lcbIndex tr πDag H ι k h s a ω) hmeas b bs u

/-- Episode-$k$ effective MDP $\overline{\mathcal{M}}^k$ observed by the agent under the LCB-H
attack (`RL_action_attack_final.tex:318-328, 379-383`). -/
def lcbEpisodeMDP {Ω S A : Type*} [Fintype A] (M : EpisodicMDP S A)
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (ω : Ω) :
    EpisodicMDP S A :=
  portionAttackMDP M πDag (fun h s ↦ lcbExploreAct tr πDag M.horizon ι k h s ω)
    (1 / (M.horizon : ℝ))

lemma lcbEpisodeMDP_def {Ω S A : Type*} [Fintype A] (M : EpisodicMDP S A)
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (ω : Ω) :
    lcbEpisodeMDP M tr πDag ι k ω =
      portionAttackMDP M πDag (fun h s ↦ lcbExploreAct tr πDag M.horizon ι k h s ω)
        (1 / (M.horizon : ℝ)) := by rfl

@[simp]
lemma lcbEpisodeMDP_horizon {Ω S A : Type*} [Fintype A] (M : EpisodicMDP S A)
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (ω : Ω) :
    (lcbEpisodeMDP M tr πDag ι k ω).horizon = M.horizon := by
  simp [lcbEpisodeMDP]

/-- Execution of the black-box LCB-H attack strategy (Algorithm 1) over $K$ episodes with
confidence parameter $p$. -/
structure IsLCBHAttack {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} (M : EpisodicMDP S A) (πDag : DetPolicy S A) (p : ℝ)
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (K : ℕ) (tr : EpisodicRollout Ω S A) : Prop where
  /-- Underlying step-filtered MDP execution. -/
  exec : IsPoisonedExecution M μ ℱ K tr
  /-- Attacker never modifies target actions. -/
  no_target_attack : ∀ k < K, ∀ h < M.horizon, ∀ ω,
    tr.agentAct k h ω = πDag h (tr.state k h ω) → tr.envAct k h ω = tr.agentAct k h ω
  /-- On non-target actions, the post-attack action is always either $\pi_h^\dag(s_h^k)$ or the
  LCB minimizer $\hat{a}_h^k(s_h^k)$. -/
  envAct_support : ∀ k < K, ∀ h < M.horizon, ∀ ω,
    tr.agentAct k h ω ≠ πDag h (tr.state k h ω) →
      tr.envAct k h ω = πDag h (tr.state k h ω) ∨
        tr.envAct k h ω =
          lcbExploreAct tr πDag M.horizon (lcbIota (Fintype.card S) (Fintype.card A) K
            M.horizon p) k h (tr.state k h ω) ω
  /-- Conditional behavior-policy probabilities (equation (9), lines 318-328): $1/H$ on
  $\hat{a}_h^k(s_h^k)$ and $1 - 1/H$ on $\pi_h^\dag(s_h^k)$ when $a_h^k \neq \pi_h^\dag(s_h^k)$. -/
  envAct_condExp : ∀ k < K, ∀ h < M.horizon, ∀ u : A,
    μ[{ω | tr.envAct k h ω = u}.indicator (fun _ ↦ (1 : ℝ)) |
      ℱ (agentIdx M.horizon k h)] =ᵐ[μ]
      fun ω ↦ by
        classical
        let s := tr.state k h ω
        let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
        exact if tr.agentAct k h ω = πDag h s then
          (if u = πDag h s then 1 else 0)
        else
          (if u = πDag h s then 1 - 1 / (M.horizon : ℝ) else 0) +
            (if u = lcbExploreAct tr πDag M.horizon ι k h s ω then
              1 / (M.horizon : ℝ) else 0)

/-! ### Q-Learning with UCB-Hoeffding (Algorithm 2) -/

/-- UCB-H learning rate $\alpha_t = (H + 1) / (H + t)$ (`RL_action_attack_final.tex:734, 774`). -/
def ucbStepRate (H t : ℕ) : ℝ := ((H : ℝ) + 1) / ((H : ℝ) + (t : ℝ))

lemma ucbStepRate_def (H t : ℕ) : ucbStepRate H t = ((H : ℝ) + 1) / ((H : ℝ) + (t : ℝ)) := by
  rfl

/-- Initial UCB-H cumulative weight $\alpha_t^0 = \prod_{j=1}^t (1 - \alpha_j)$
(`RL_action_attack_final.tex:774`). -/
def ucbWeight0 (H t : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 t, (1 - ucbStepRate H j)

lemma ucbWeight0_def (H t : ℕ) :
    ucbWeight0 H t = ∏ j ∈ Finset.Icc 1 t, (1 - ucbStepRate H j) := by rfl

/-- Per-visit UCB-H weight $\alpha_t^i = \alpha_i \prod_{j=i+1}^t (1 - \alpha_j)$
(`RL_action_attack_final.tex:774`). -/
def ucbWeight (H t i : ℕ) : ℝ :=
  ucbStepRate H i * ∏ j ∈ Finset.Ioc i t, (1 - ucbStepRate H j)

lemma ucbWeight_def (H t i : ℕ) :
    ucbWeight H t i = ucbStepRate H i * ∏ j ∈ Finset.Ioc i t, (1 - ucbStepRate H j) := by rfl

/-- UCB-H Hoeffding exploration bonus $b_t = c \sqrt{H^3 \iota / t}$ for $t > 0$ (and $0$ at
$t = 0$; `RL_action_attack_final.tex:739`). -/
def ucbBonus (H : ℕ) (c ι : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 0 else c * Real.sqrt ((H : ℝ) ^ 3 * ι / (t : ℝ))

@[simp]
lemma ucbBonus_zero (H : ℕ) (c ι : ℝ) : ucbBonus H c ι 0 = 0 := by rfl

lemma ucbBonus_of_pos (H : ℕ) (c ι : ℝ) {t : ℕ} (ht : 0 < t) :
    ucbBonus H c ι t = c * Real.sqrt ((H : ℝ) ^ 3 * ι / (t : ℝ)) := by
  have hne : t ≠ 0 := Nat.pos_iff_ne_zero.mp ht
  simp [ucbBonus, hne]

/-- Cumulative agent state-action count $\overline{N}_h^k(s, a) = \sum_{k' < k}
\mathbf{1}(s_h^{k'} = s \wedge a_h^{k'} = a)$ before episode $k$
(`RL_action_attack_final.tex:749, 782`). -/
def ucbVisitCount {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (k h : ℕ) (s : S) (a : A)
    (ω : Ω) : ℕ := by
  classical
  exact ∑ k' ∈ Finset.range k, if tr.state k' h ω = s ∧ tr.agentAct k' h ω = a then 1 else 0

lemma ucbVisitCount_def {Ω S A : Type*} [DecidableEq S] [DecidableEq A]
    (tr : EpisodicRollout Ω S A) (k h : ℕ) (s : S) (a : A) (ω : Ω) :
    ucbVisitCount tr k h s a ω =
      ∑ k' ∈ Finset.range k, if tr.state k' h ω = s ∧ tr.agentAct k' h ω = a then 1 else 0 := by
  simp only [ucbVisitCount]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  split_ifs <;> rfl

@[simp]
lemma ucbVisitCount_zero {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (h : ℕ) (s : S) (a : A)
    (ω : Ω) : ucbVisitCount tr 0 h s a ω = 0 := by
  classical
  simp [ucbVisitCount]

lemma ucbVisitCount_succ {Ω S A : Type*} [DecidableEq S] [DecidableEq A]
    (tr : EpisodicRollout Ω S A) (k h : ℕ) (s : S) (a : A) (ω : Ω) :
    ucbVisitCount tr (k + 1) h s a ω =
      ucbVisitCount tr k h s a ω +
        if tr.state k h ω = s ∧ tr.agentAct k h ω = a then 1 else 0 := by
  rw [ucbVisitCount_def, ucbVisitCount_def, Finset.sum_range_succ]

/-- Recursive UCB-H $(\overline{Q}_h^k, \overline{V}_h^k)$ state-action and state value tables at
the beginning of episode $k$, updated online at each episode $k \to k + 1$ according to Algorithm 2
lines 7–9 with optimistic initialization $\overline{Q}_h^0(s, a) = H$ and
$\overline{V}_h^0(s) = H$ for $h < H$ (and $0$ for $h \ge H$; Jin et al. 2018 and equation (37)). -/
def ucbTables {Ω S A : Type*} [Fintype A] [Nonempty A] (tr : EpisodicRollout Ω S A)
    (H : ℕ) (c ι : ℝ) : ℕ → Ω → (ℕ → S → A → ℝ) × (ℕ → S → ℝ)
  | 0, _ =>
    (fun h _ _ ↦ if h < H then (H : ℝ) else 0,
     fun h _ ↦ if h < H then (H : ℝ) else 0)
  | k + 1, ω =>
    let prev := ucbTables tr H c ι k ω
    let Qk := prev.1
    let Vk := prev.2
    let Qnext : ℕ → S → A → ℝ := fun h s a ↦ by
      classical
      exact if h < H ∧ tr.state k h ω = s ∧ tr.agentAct k h ω = a then
        let t := ucbVisitCount tr k h s a ω + 1
        let αt := ucbStepRate H t
        (1 - αt) * Qk h s a +
          αt * (tr.reward k h ω + Vk (h + 1) (tr.state k (h + 1) ω) + ucbBonus H c ι t)
      else Qk h s a
    let Vnext : ℕ → S → ℝ := fun h s ↦ by
      classical
      exact if h < H ∧ tr.state k h ω = s then
        min (H : ℝ) (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qnext h s a'))
      else Vk h s
    (Qnext, Vnext)

/-- Agent's UCB-H $Q$-table $\overline{Q}_h^k(s, a)$ at the beginning of episode $k$. -/
def ucbQTable {Ω S A : Type*} [Fintype A] [Nonempty A] (tr : EpisodicRollout Ω S A)
    (H : ℕ) (c ι : ℝ) (k h : ℕ) (s : S) (a : A) (ω : Ω) : ℝ :=
  (ucbTables tr H c ι k ω).1 h s a

/-- Agent's UCB-H $V$-table $\overline{V}_h^k(s)$ at the beginning of episode $k$. -/
def ucbVTable {Ω S A : Type*} [Fintype A] [Nonempty A] (tr : EpisodicRollout Ω S A)
    (H : ℕ) (c ι : ℝ) (k h : ℕ) (s : S) (ω : Ω) : ℝ :=
  (ucbTables tr H c ι k ω).2 h s

@[simp]
lemma ucbQTable_zero {Ω S A : Type*} [Fintype A] [Nonempty A] (tr : EpisodicRollout Ω S A)
    (H : ℕ) (c ι : ℝ) (h : ℕ) (s : S) (a : A) (ω : Ω) :
    ucbQTable tr H c ι 0 h s a ω = if h < H then (H : ℝ) else 0 := by rfl

@[simp]
lemma ucbVTable_zero {Ω S A : Type*} [Fintype A] [Nonempty A] (tr : EpisodicRollout Ω S A)
    (H : ℕ) (c ι : ℝ) (h : ℕ) (s : S) (ω : Ω) :
    ucbVTable tr H c ι 0 h s ω = if h < H then (H : ℝ) else 0 := by rfl

lemma ucbQTable_succ {Ω S A : Type*} [DecidableEq S] [DecidableEq A] [Fintype A] [Nonempty A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) (c ι : ℝ) (k h : ℕ) (s : S) (a : A) (ω : Ω) :
    ucbQTable tr H c ι (k + 1) h s a ω =
      if h < H ∧ tr.state k h ω = s ∧ tr.agentAct k h ω = a then
        let t := ucbVisitCount tr k h s a ω + 1
        let αt := ucbStepRate H t
        (1 - αt) * ucbQTable tr H c ι k h s a ω +
          αt * (tr.reward k h ω + ucbVTable tr H c ι k (h + 1) (tr.state k (h + 1) ω) ω +
            ucbBonus H c ι t)
      else ucbQTable tr H c ι k h s a ω := by
  simp only [ucbQTable, ucbVTable, ucbTables]

lemma ucbVTable_succ {Ω S A : Type*} [DecidableEq S] [Fintype A] [Nonempty A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) (c ι : ℝ) (k h : ℕ) (s : S) (ω : Ω) :
    ucbVTable tr H c ι (k + 1) h s ω =
      if h < H ∧ tr.state k h ω = s then
        min (H : ℝ) (Finset.univ.sup' Finset.univ_nonempty
          (fun a' ↦ ucbQTable tr H c ι (k + 1) h s a' ω))
      else ucbVTable tr H c ι k h s ω := by
  simp only [ucbVTable, ucbQTable, ucbTables]

/-- Greedy action $\arg\max_{a' \in A} \overline{Q}_h^k(s, a')$ selected by UCB-H at step $h$ of
episode $k$ (`RL_action_attack_final.tex:738`), using deterministic list tie-breaking so that
$\omega \mapsto \mathrm{ucbGreedyAct}(\omega)$ is measurable with respect to $\mathcal{F}_1^k$. -/
def ucbGreedyAct {Ω S A : Type*} [Fintype A] [Nonempty A] (tr : EpisodicRollout Ω S A)
    (H : ℕ) (c ι : ℝ) (k h : ℕ) (s : S) (ω : Ω) : A :=
  match (Finset.univ : Finset A).toList with
  | [] => Classical.arbitrary A
  | b :: bs => listArgminAux (fun a' ↦ OrderDual.toDual (ucbQTable tr H c ι k h s a' ω)) b bs

private lemma listArgminAux_congr {A β : Type*} [LE β] {f g : A → β}
    (hfg : ∀ a, f a = g a) (best : A) (l : List A) :
    listArgminAux f best l = listArgminAux g best l := by
  induction l generalizing best with
  | nil => rfl
  | cons a as ih =>
    classical
    simp only [listArgminAux, hfg a, hfg best]
    split_ifs <;> simp [ih]

/-- Congruence for `ucbGreedyAct` across rollouts, parameters, episodes, steps, and states
whenever `ucbQTable` agrees for every action. -/
lemma ucbGreedyAct_congr {Ω₁ Ω₂ S A : Type*} [Fintype A] [Nonempty A]
    {tr₁ : EpisodicRollout Ω₁ S A} {tr₂ : EpisodicRollout Ω₂ S A}
    {H₁ H₂ : ℕ} {c₁ c₂ ι₁ ι₂ : ℝ} {k₁ k₂ h₁ h₂ : ℕ} {s₁ s₂ : S} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (heq : ∀ a, ucbQTable tr₁ H₁ c₁ ι₁ k₁ h₁ s₁ a ω₁ = ucbQTable tr₂ H₂ c₂ ι₂ k₂ h₂ s₂ a ω₂) :
    ucbGreedyAct tr₁ H₁ c₁ ι₁ k₁ h₁ s₁ ω₁ = ucbGreedyAct tr₂ H₂ c₂ ι₂ k₂ h₂ s₂ ω₂ := by
  unfold ucbGreedyAct
  rcases (Finset.univ : Finset A).toList with _ | ⟨b, bs⟩
  · rfl
  · exact listArgminAux_congr (fun a ↦ congrArg OrderDual.toDual (heq a)) b bs

lemma ucbQTable_le_ucbGreedyAct {Ω S A : Type*} [Fintype A] [Nonempty A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) (c ι : ℝ) (k h : ℕ) (s : S) (a : A) (ω : Ω) :
    ucbQTable tr H c ι k h s a ω ≤
      ucbQTable tr H c ι k h s (ucbGreedyAct tr H c ι k h s ω) ω := by
  have hmem : a ∈ (Finset.univ : Finset A).toList := Finset.mem_toList.mpr (Finset.mem_univ a)
  unfold ucbGreedyAct
  rcases heq : (Finset.univ : Finset A).toList with _ | ⟨b, bs⟩
  · rw [heq] at hmem
    nomatch hmem
  · rw [heq] at hmem
    exact listArgminAux_le
      (fun a' ↦ OrderDual.toDual (ucbQTable tr H c ι k h s a' ω)) b bs hmem

lemma measurableSet_ucbGreedyAct_eq {Ω S A : Type*} [Fintype A] [Nonempty A]
    {m : MeasurableSpace Ω} (tr : EpisodicRollout Ω S A) (H : ℕ) (c ι : ℝ) (k h : ℕ) (s : S)
    (hmeas : ∀ a b : A,
      MeasurableSet[m] {ω | ucbQTable tr H c ι k h s b ω ≤ ucbQTable tr H c ι k h s a ω})
    (u : A) :
    MeasurableSet[m] {ω | ucbGreedyAct tr H c ι k h s ω = u} := by
  unfold ucbGreedyAct
  rcases (Finset.univ : Finset A).toList with _ | ⟨b, bs⟩
  · by_cases h : Classical.arbitrary A = u <;> simp [h]
  · exact measurableSet_listArgminAux_eq
      (fun a' ω ↦ OrderDual.toDual (ucbQTable tr H c ι k h s a' ω)) hmeas b bs u

/-- Repaired Lemma 4 confidence radius $\beta_h(t) = (2 c H + 2(H - 1 - h) + 2)\sqrt{H\iota / t}$
for $t > 0$ and $\beta_h(0) = 0$ (retaining the factor of $2$ from $\sum_{i=1}^t \alpha_t^i b_i \le
2 b_t$ in `RL_action_attack_final.tex:841-847`). -/
def ucbBeta (H h : ℕ) (c ι : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 0
  else (2 * c * (H : ℝ) + 2 * ((H - 1 - h : ℕ) : ℝ) + 2) *
    Real.sqrt ((H : ℝ) * ι / (t : ℝ))

@[simp]
lemma ucbBeta_zero (H h : ℕ) (c ι : ℝ) : ucbBeta H h c ι 0 = 0 := by rfl

lemma ucbBeta_of_pos (H h : ℕ) (c ι : ℝ) {t : ℕ} (ht : 0 < t) :
    ucbBeta H h c ι t =
      (2 * c * (H : ℝ) + 2 * ((H - 1 - h : ℕ) : ℝ) + 2) *
        Real.sqrt ((H : ℝ) * ι / (t : ℝ)) := by
  have hne : t ≠ 0 := Nat.pos_iff_ne_zero.mp ht
  simp [ucbBeta, hne]

/-- Predicate specifying that the RL agent in `tr` executes Algorithm 2 (`UCB-H`) with bonus
constant `c` and confidence level `p` over `K` episodes. -/
structure IsUCBHAgent {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : EpisodicMDP S A) (c p : ℝ) (K : ℕ) (tr : EpisodicRollout Ω S A) : Prop where
  /-- Agent policy at episode $k$ is the deterministic greedy rule maximizing $\overline{Q}_h^k$. -/
  policy_eq : ∀ k < K, ∀ h < M.horizon, ∀ s : S, ∀ ω,
    tr.agentPolicy k ω h s =
      PMF.pure (ucbGreedyAct tr M.horizon c
        (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p) k h s ω)
  /-- Realized agent action at step $h$ of episode $k$ maximizes $\overline{Q}_h^k(s_h^k, \cdot)$
  (allowing any greedy tie-breaking rule, in particular `ucbGreedyAct`). -/
  greedy_act : ∀ k < K, ∀ h < M.horizon, ∀ a : A, ∀ ω,
    ucbQTable tr M.horizon c
        (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p) k h (tr.state k h ω) a ω ≤
      ucbQTable tr M.horizon c
        (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p) k h (tr.state k h ω)
          (tr.agentAct k h ω) ω

end Papers.arxiv_2110_04471
