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
public import Papers.arxiv_2109_12562.MdpDefs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Action-Space-Reduced WNCS MDP (Section V-B) and Optimality Comparison

Formalizes the Section V-B action-space-reduced MDP (`Manuscript.tex:726–748`) for
`arXiv:2109.12562v5`:

1. **Link-direction indicators and action lifting**: `LinkDir` ($s^{\mathrm{link}}_{i,k} \in
   \{1, -1\}$), `reducedLinkStep` (`Manuscript.tex:735–741`), and `reducedToSchedAction` mapping
   `(dirs, ra : ReducedSchedAction net.N net.M)` to `SchedAction net.N net.M`.
2. **Reduced countable and truncated MDPs**: `ReducedMdpState`, `reducedMdpKernel`,
   `reducedMdpCost`, `TruncatedReducedMdpState`, `truncReducedMdpKernel`, `truncReducedMdpCost`,
   exact state-space cardinality $L^{2\sum v_i + 4N} 2^N$, and AoI pushforward identity
   `truncReducedMdpKernel_map_fst`.
3. **Bellman optimality (`CountableBellman`) and dominance**: Bellman state/`Q`-value fixed
   points (Eq. (26)), optimal reduced greedy rule, and
   `truncMdp_optimalValue_le_truncReducedMdp` ($V^*_{\mathrm{full}}(\mathbf{s}) \le
   V^*_{\mathrm{red}}(\mathbf{s}, \mathbf{s}^{\mathrm{link}})$).

## Main declarations

- `Papers.«arxiv-2109.12562».LinkDir`, `Papers.«arxiv-2109.12562».reducedLinkStep`,
  `Papers.«arxiv-2109.12562».reducedToSchedAction`.
- `Papers.«arxiv-2109.12562».ReducedMdpState`, `Papers.«arxiv-2109.12562».reducedMdpKernel`,
  `Papers.«arxiv-2109.12562».reducedMdpCost`.
- `Papers.«arxiv-2109.12562».TruncatedReducedMdpState`,
  `Papers.«arxiv-2109.12562».card_truncatedReducedMdpState`,
  `Papers.«arxiv-2109.12562».truncReducedMdpKernel`,
  `Papers.«arxiv-2109.12562».truncReducedMdpCost`.
- `Papers.«arxiv-2109.12562».truncReducedMdp_bellman_optimalValue`,
  `Papers.«arxiv-2109.12562».truncReducedMdp_bellmanQ_optimalQValue`,
  `Papers.«arxiv-2109.12562».truncReducedMdp_discountedCost_greedyRule`,
  `Papers.«arxiv-2109.12562».truncMdp_optimalValue_le_truncReducedMdp`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Section V-B (lines 726–748): `LinkDir`, `reducedLinkStep`, `reducedToSchedAction`,
    `ReducedMdpState`, `reducedMdpKernel`, `reducedMdpCost`,
    `truncReducedMdp_bellmanQ_optimalQValue`, `truncMdp_optimalValue_le_truncReducedMdp`.
  - Remark 4 (lines 658–669): `card_truncatedReducedMdpState`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_12562

/-! ### Link-direction indicator (`eq:s_link`) and reduced-to-full action lifting -/

section ReducedActionLifting

/-- Binary link-direction mode $s_{i,k}^{\mathrm{link}} \in \{+1, -1\}$ selecting whether
scheduling plant `i` activates its uplink (`.uplink`) or downlink (`.downlink`)
(Section V-B, `Manuscript.tex:734–741`). -/
inductive LinkDir : Type
  | uplink : LinkDir
  | downlink : LinkDir
  deriving DecidableEq

instance : Fintype LinkDir :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .uplink else .downlink
      invFun := fun d ↦ match d with | .uplink => true | .downlink => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun d ↦ by cases d <;> rfl }

lemma card_linkDir : Fintype.card LinkDir = 2 := by
  let e : LinkDir ≃ Bool :=
    { toFun := fun d ↦ match d with | .uplink => true | .downlink => false
      invFun := fun b ↦ if b then .uplink else .downlink
      left_inv := fun d ↦ by cases d <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_bool]

/-- Link-direction mode update (Section V-B, `Manuscript.tex:735–741`): flips between `.uplink`
and `.downlink` upon a successful transmission on the active link, and stays unchanged otherwise.
-/
def reducedLinkStep (dir : LinkDir) (β γ : Bool) : LinkDir :=
  match dir with
  | .uplink => if β then .downlink else .uplink
  | .downlink => if γ then .uplink else .downlink

lemma reducedLinkStep_def (dir : LinkDir) (β γ : Bool) :
    reducedLinkStep dir β γ =
      match dir with
      | .uplink => if β then .downlink else .uplink
      | .downlink => if γ then .uplink else .downlink := by
  unfold reducedLinkStep; rfl

@[simp, grind =]
lemma reducedLinkStep_uplink (β γ : Bool) :
    reducedLinkStep .uplink β γ = if β then .downlink else .uplink := by
  rw [reducedLinkStep_def]

@[simp, grind =]
lemma reducedLinkStep_downlink (β γ : Bool) :
    reducedLinkStep .downlink β γ = if γ then .uplink else .downlink := by
  rw [reducedLinkStep_def]

/-- Lift a reduced scheduling action `ra : ReducedSchedAction N M` to a full `SchedAction N M`
using each plant's active link mode `dirs : Fin N → LinkDir` (`Manuscript.tex:743–744`). -/
def reducedToSchedAction {N M : ℕ} (dirs : Fin N → LinkDir) (ra : ReducedSchedAction N M) :
    SchedAction N M where
  alloc m :=
    if h : (ra.alloc m : ℕ) = 0 then 0
    else if dirs ⟨(ra.alloc m : ℕ) - 1, by have := (ra.alloc m).isLt; omega⟩ = .uplink then
      ((ra.alloc m : ℕ) : ℤ)
    else -((ra.alloc m : ℕ) : ℤ)
  bounds m := by
    have hlt := (ra.alloc m).isLt
    split_ifs <;> omega
  injOn m₁ m₂ hne h0 heq := by
    have h1 := (ra.alloc m₁).isLt
    have h2 := (ra.alloc m₂).isLt
    split_ifs at h0 heq with hz1 hd1 hz2 hd2
    all_goals try exact absurd rfl h0
    all_goals try omega
    all_goals
      exact ra.injOn m₁ m₂ hne (fun hz ↦ hz1 (congrArg Fin.val hz)) (Fin.ext (by omega))

lemma reducedToSchedAction_isUplink_iff {N M : ℕ} (dirs : Fin N → LinkDir)
    (ra : ReducedSchedAction N M) (m : Fin M) (i : Fin N) :
    (reducedToSchedAction dirs ra).isUplink m i ↔
      (ra.alloc m : ℕ) = (i : ℕ) + 1 ∧ dirs i = .uplink := by
  rw [SchedAction.isUplink_iff]
  dsimp only [reducedToSchedAction]
  split_ifs with hz hd
  · constructor <;> intro h <;> omega
  · constructor
    · intro heq
      have hjeq : (⟨(ra.alloc m : ℕ) - 1, by have := (ra.alloc m).isLt; omega⟩ : Fin N) = i :=
        Fin.ext (by dsimp only; omega)
      exact ⟨by omega, hjeq ▸ hd⟩
    · rintro ⟨heq, _⟩; omega
  · constructor
    · intro heq; omega
    · rintro ⟨heq, hdir⟩
      have hjeq : (⟨(ra.alloc m : ℕ) - 1, by have := (ra.alloc m).isLt; omega⟩ : Fin N) = i :=
        Fin.ext (by dsimp only; omega)
      exact absurd (hjeq ▸ hdir) hd

lemma reducedToSchedAction_isDownlink_iff {N M : ℕ} (dirs : Fin N → LinkDir)
    (ra : ReducedSchedAction N M) (m : Fin M) (i : Fin N) :
    (reducedToSchedAction dirs ra).isDownlink m i ↔
      (ra.alloc m : ℕ) = (i : ℕ) + 1 ∧ dirs i = .downlink := by
  rw [SchedAction.isDownlink_iff]
  dsimp only [reducedToSchedAction]
  split_ifs with hz hd
  · constructor <;> intro h <;> omega
  · constructor
    · intro heq; omega
    · rintro ⟨heq, hdir⟩
      have hjeq : (⟨(ra.alloc m : ℕ) - 1, by have := (ra.alloc m).isLt; omega⟩ : Fin N) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hjeq, hdir] at hd
      cases hd
  · constructor
    · intro heq
      have hjeq : (⟨(ra.alloc m : ℕ) - 1, by have := (ra.alloc m).isLt; omega⟩ : Fin N) = i :=
        Fin.ext (by dsimp only; omega)
      have hdn : dirs ⟨(ra.alloc m : ℕ) - 1, by have := (ra.alloc m).isLt; omega⟩ = .downlink := by
        cases hc : dirs ⟨(ra.alloc m : ℕ) - 1, by have := (ra.alloc m).isLt; omega⟩
        · exact absurd hc hd
        · rfl
      exact ⟨by omega, hjeq ▸ hdn⟩
    · rintro ⟨heq, _⟩; omega

lemma reducedToSchedAction_uplinkFreq_eq_some_iff {N M : ℕ} (dirs : Fin N → LinkDir)
    (ra : ReducedSchedAction N M) (i : Fin N) (m : Fin M) :
    (reducedToSchedAction dirs ra).uplinkFreq i = some m ↔
      (ra.alloc m : ℕ) = (i : ℕ) + 1 ∧ dirs i = .uplink :=
  (SchedAction.uplinkFreq_eq_some_iff _ i m).trans (reducedToSchedAction_isUplink_iff dirs ra m i)

lemma reducedToSchedAction_downlinkFreq_eq_some_iff {N M : ℕ} (dirs : Fin N → LinkDir)
    (ra : ReducedSchedAction N M) (i : Fin N) (m : Fin M) :
    (reducedToSchedAction dirs ra).downlinkFreq i = some m ↔
      (ra.alloc m : ℕ) = (i : ℕ) + 1 ∧ dirs i = .downlink :=
  (SchedAction.downlinkFreq_eq_some_iff _ i m).trans
    (reducedToSchedAction_isDownlink_iff dirs ra m i)

end ReducedActionLifting

/-! ### Full countable reduced-action MDP (`sec:reduced`) -/

section FullReducedMdp

/-- Repaired full countable reduced-action MDP state $\breve{\mathbf{s}}_k =
(\mathbf{s}_{i,k}^{\mathrm{pre}}, s_{i,k}^{\mathrm{link}})_{i=1}^N$ (Section V-B). -/
abbrev ReducedMdpState (net : WncsNetwork) : Type :=
  (i : Fin net.N) → ExtendedAoiState (net.plants i).v × LinkDir

/-- Per-plant transition kernel of the reduced-action MDP given full action `a`. -/
noncomputable def reducedMdpPlantKernel (net : WncsNetwork) (a : SchedAction net.N net.M)
    (i : Fin net.N) (sd : ExtendedAoiState (net.plants i).v × LinkDir) :
    PMF (ExtendedAoiState (net.plants i).v × LinkDir) :=
  (plantBetaPMF net a i).bind fun β ↦
    (plantGammaPMF net a i).map fun γ ↦
      (preExtStateStep sd.1 β γ, reducedLinkStep sd.2 β γ)

private lemma reducedMdpPlantKernel_map_fst (net : WncsNetwork) (a : SchedAction net.N net.M)
    (i : Fin net.N) (sd : ExtendedAoiState (net.plants i).v × LinkDir) :
    (reducedMdpPlantKernel net a i sd).map Prod.fst = wncsMdpPlantKernel net a i sd.1 := by
  unfold reducedMdpPlantKernel
  rw [wncsMdpPlantKernel_def, PMF.map_bind]
  refine congrArg _ (funext fun β ↦ ?_)
  rw [PMF.map_comp]
  rfl

private lemma ennreal_tsum_pi_prod : ∀ {n : ℕ} {α : Fin n → Type*}
    (f : (i : Fin n) → α i → ℝ≥0∞),
    (∑' x : (i : Fin n) → α i, ∏ i : Fin n, f i (x i)) = ∏ i : Fin n, ∑' a : α i, f i a
  | 0, _, _ => by
    simp only [Fin.prod_univ_zero]
    exact tsum_eq_single (fun i : Fin 0 ↦ i.elim0) fun x hx ↦
      (hx (Subsingleton.elim x _)).elim
  | n + 1, α, f => by
    let e : ((i : Fin (n + 1)) → α i) ≃ α 0 × ((i : Fin n) → α i.succ) :=
      { toFun := fun x ↦ (x 0, fun i ↦ x i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun x ↦ Fin.cons_self_tail x
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← e.symm.tsum_eq,
      tsum_prod (f := fun x₀ (xs : (i : Fin n) → α i.succ) ↦ ∏ i, f i (e.symm (x₀, xs) i))]
    have hterm : ∀ x₀ : α 0, (∑' xs : (i : Fin n) → α i.succ,
        ∏ i : Fin (n + 1), f i (e.symm (x₀, xs) i)) =
        f 0 x₀ * ∏ i : Fin n, ∑' a : α i.succ, f i.succ a := fun x₀ ↦ by
      have hprod : ∀ xs : (i : Fin n) → α i.succ,
          (∏ i : Fin (n + 1), f i (e.symm (x₀, xs) i)) =
            f 0 x₀ * ∏ i : Fin n, f i.succ (xs i) := fun xs ↦ by
        rw [Fin.prod_univ_succ]; rfl
      simp_rw [hprod]
      rw [ENNReal.tsum_mul_left, ennreal_tsum_pi_prod (fun i ↦ f i.succ)]
    simp_rw [hterm, ENNReal.tsum_mul_right, Fin.prod_univ_succ]

private lemma pmfPiFin_map {n : ℕ} {α β : Fin n → Type*}
    (p : (i : Fin n) → PMF (α i)) (g : ∀ i, α i → β i) :
    (pmfPiFin p).map (fun x i ↦ g i (x i)) = pmfPiFin fun i ↦ (p i).map (g i) := by
  classical
  ext y
  rw [PMF.map_apply, pmfPiFin_apply]
  trans ∑' x : (i : Fin n) → α i, ∏ i : Fin n, (if y i = g i (x i) then p i (x i) else 0)
  · refine tsum_congr fun x ↦ ?_
    rw [pmfPiFin_apply]
    by_cases hy : y = fun i ↦ g i (x i)
    · simp only [hy, ↓reduceIte]
    · have hex : ∃ i, y i ≠ g i (x i) := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      simp only [hy, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])).symm
  · rw [ennreal_tsum_pi_prod fun i a ↦ if y i = g i a then p i a else 0]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PMF.map_apply]

/-- Full countable reduced-action MDP transition kernel $P(\breve{\mathbf{s}}_{k+1} \mid
\breve{\mathbf{s}}_k, \breve{\mathbf{a}}_k)$ (Section V-B). -/
noncomputable def reducedMdpKernel (net : WncsNetwork) (s : ReducedMdpState net)
    (ra : ReducedSchedAction net.N net.M) : PMF (ReducedMdpState net) :=
  pmfPiFin fun i ↦
    reducedMdpPlantKernel net (reducedToSchedAction (fun j ↦ (s j).2) ra) i (s i)

lemma reducedMdpKernel_def (net : WncsNetwork) (s : ReducedMdpState net)
    (ra : ReducedSchedAction net.N net.M) :
    reducedMdpKernel net s ra =
      pmfPiFin fun i ↦
        reducedMdpPlantKernel net (reducedToSchedAction (fun j ↦ (s j).2) ra) i (s i) := by rfl

/-- Exact marginal law identity: projecting `reducedMdpKernel` onto pre-decision AoI states
equals `wncsMdpKernel` evaluated at the lifted action `reducedToSchedAction`. -/
lemma reducedMdpKernel_map_fst (net : WncsNetwork) (s : ReducedMdpState net)
    (ra : ReducedSchedAction net.N net.M) :
    (reducedMdpKernel net s ra).map (fun s' i ↦ (s' i).1) =
      wncsMdpKernel net (fun i ↦ (s i).1) (reducedToSchedAction (fun j ↦ (s j).2) ra) := by
  rw [reducedMdpKernel_def net s ra, wncsMdpKernel_def net _ _, pmfPiFin_map]
  refine congrArg pmfPiFin (funext fun i ↦ reducedMdpPlantKernel_map_fst net _ i (s i))

/-- Per-step expected cost of the reduced-action MDP (Section V-B). -/
noncomputable def reducedMdpCost (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (s : ReducedMdpState net) (ra : ReducedSchedAction net.N net.M) : ℝ :=
  wncsMdpCost net Sx Su (fun i ↦ (s i).1) (reducedToSchedAction (fun j ↦ (s j).2) ra)

lemma reducedMdpCost_def (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (s : ReducedMdpState net) (ra : ReducedSchedAction net.N net.M) :
    reducedMdpCost net Sx Su s ra =
      wncsMdpCost net Sx Su (fun i ↦ (s i).1) (reducedToSchedAction (fun j ↦ (s j).2) ra) :=
  by rfl

end FullReducedMdp

/-! ### Truncated reduced-action MDP, optimality (`CountableBellman`), and Bellman dominance -/

section TruncatedReducedMdp

/-- Single-plant truncated reduced pre-decision state `(s_i^{pre}, s_i^{link})`. -/
abbrev TruncatedReducedMdpPlantState (v L : ℕ) : Type :=
  TruncatedMdpPlantState v L × LinkDir

/-- Truncated finite reduced-action MDP state space with AoI coordinates in `{1, ..., L}`. -/
abbrev TruncatedReducedMdpState (net : WncsNetwork) (L : ℕ) : Type :=
  (i : Fin net.N) → TruncatedReducedMdpPlantState (net.plants i).v L

/-- Local finite-type instance for `TruncatedReducedMdpPlantState v L`. -/
local instance instFintypeTruncatedReducedPlant (v L : ℕ) :
    Fintype (TruncatedReducedMdpPlantState v L) :=
  Fintype.ofEquiv
      (((Fin (v + 2) → ↥(Finset.Icc 1 L)) × (Fin (v + 2) → ↥(Finset.Icc 1 L))) × LinkDir)
      { toFun := fun p ↦
          (⟨⟨fun j ↦ (p.1.1 j).1, fun j ↦ (p.1.2 j).1⟩,
            fun j ↦ (p.1.1 j).2, fun j ↦ (p.1.2 j).2⟩, p.2)
        invFun := fun s ↦
          ((fun j ↦ ⟨s.1.1.tau j, s.1.2.1 j⟩, fun j ↦ ⟨s.1.1.eta j, s.1.2.2 j⟩), s.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

/-- Exact cardinality $L^{2 \sum_{i=1}^N v_i + 4N} 2^N$ of `TruncatedReducedMdpState net L`. -/
theorem card_truncatedReducedMdpState (net : WncsNetwork) (L : ℕ) :
    let _ := instFintypeTruncatedReducedPlant
    Fintype.card (TruncatedReducedMdpState net L) =
      L ^ (2 * (∑ i : Fin net.N, (net.plants i).v) + 4 * net.N) * 2 ^ net.N := by
  dsimp only
  have hplant : ∀ v : ℕ,
      Fintype.card (TruncatedReducedMdpPlantState v L) = L ^ (2 * v + 4) * 2 := by
    intro v
    let e : TruncatedReducedMdpPlantState v L ≃
        ((Fin (v + 2) → ↥(Finset.Icc 1 L)) × (Fin (v + 2) → ↥(Finset.Icc 1 L))) × LinkDir :=
      { toFun := fun s ↦
          ((fun j ↦ ⟨s.1.1.tau j, s.1.2.1 j⟩, fun j ↦ ⟨s.1.1.eta j, s.1.2.2 j⟩), s.2)
        invFun := fun p ↦
          (⟨⟨fun j ↦ (p.1.1 j).1, fun j ↦ (p.1.2 j).1⟩,
            fun j ↦ (p.1.1 j).2, fun j ↦ (p.1.2 j).2⟩, p.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_coe, Nat.card_Icc, show L + 1 - 1 = L by omega, Finset.prod_const,
      Finset.card_fin, card_linkDir, ← pow_add]
    congr 2; omega
  rw [Fintype.card_pi]
  simp_rw [hplant, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, Finset.prod_const, Finset.card_fin]
  congr 2; omega

/-- Clamp a full `ReducedMdpState net` into `TruncatedReducedMdpState net L`. -/
def clampTruncatedReducedMdpState (net : WncsNetwork) (L : ℕ) (hL : 1 ≤ L)
    (s : ReducedMdpState net) : TruncatedReducedMdpState net L :=
  fun i ↦ (clampExtAoi (net.plants i).v L hL (s i).1, (s i).2)

/-- Default all-ones uplink state showing `TruncatedReducedMdpState net L` is nonempty for `1 ≤ L`.
-/
def truncReducedDefaultState (net : WncsNetwork) (L : ℕ) (hL : 1 ≤ L) :
    TruncatedReducedMdpState net L :=
  fun i ↦ ((truncDefaultState net L hL i), .uplink)

/-- Transition kernel of the truncated reduced-action MDP on `TruncatedReducedMdpState net L`. -/
noncomputable def truncReducedMdpKernel (net : WncsNetwork) (L : ℕ) (hL : 1 ≤ L)
    (s : TruncatedReducedMdpState net L) (ra : ReducedSchedAction net.N net.M) :
    PMF (TruncatedReducedMdpState net L) :=
  (reducedMdpKernel net (fun i ↦ ((s i).1.1, (s i).2)) ra).map
    (clampTruncatedReducedMdpState net L hL)

lemma truncReducedMdpKernel_def (net : WncsNetwork) (L : ℕ) (hL : 1 ≤ L)
    (s : TruncatedReducedMdpState net L) (ra : ReducedSchedAction net.N net.M) :
    truncReducedMdpKernel net L hL s ra =
      (reducedMdpKernel net (fun i ↦ ((s i).1.1, (s i).2)) ra).map
        (clampTruncatedReducedMdpState net L hL) := by rfl

/-- Exact marginal pushforward equality between `truncReducedMdpKernel` and `truncMdpKernel`. -/
lemma truncReducedMdpKernel_map_fst (net : WncsNetwork) (L : ℕ) (hL : 1 ≤ L)
    (sm : TruncatedReducedMdpState net L) (ra : ReducedSchedAction net.N net.M) :
    (truncReducedMdpKernel net L hL sm ra).map (fun sm' i ↦ (sm' i).1) =
      truncMdpKernel net L hL (fun i ↦ (sm i).1)
        (reducedToSchedAction (fun i ↦ (sm i).2) ra) := by
  rw [truncReducedMdpKernel_def, truncMdpKernel_def, PMF.map_comp,
    ← reducedMdpKernel_map_fst net (fun i ↦ ((sm i).1.1, (sm i).2)) ra, PMF.map_comp]
  congr 1; funext s' i
  exact (clampTruncatedMdpState_apply net L hL (fun j ↦ (s' j).1) i).symm

/-- Per-step expected cost of the truncated reduced-action MDP. -/
noncomputable def truncReducedMdpCost (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (s : TruncatedReducedMdpState net L) (ra : ReducedSchedAction net.N net.M) : ℝ :=
  truncMdpCost net Sx Su L (fun i ↦ (s i).1) (reducedToSchedAction (fun i ↦ (s i).2) ra)

lemma truncReducedMdpCost_def (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (s : TruncatedReducedMdpState net L) (ra : ReducedSchedAction net.N net.M) :
    truncReducedMdpCost net Sx Su L s ra =
      truncMdpCost net Sx Su L (fun i ↦ (s i).1) (reducedToSchedAction (fun i ↦ (s i).2) ra) :=
  by rfl

/-- Uniform stage-cost bound for the truncated reduced-action MDP whenever `1 ≤ L`. -/
theorem exists_abs_truncReducedMdpCost_le (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) :
    ∃ B : ℝ, ∀ s : TruncatedReducedMdpState net L, ∀ ra : ReducedSchedAction net.N net.M,
      |truncReducedMdpCost net Sx Su L s ra| ≤ B := by
  obtain ⟨B, hB⟩ := exists_abs_truncMdpCost_le net Sx Su L hL
  exact ⟨B, fun s ra ↦ hB (fun i ↦ (s i).1) (reducedToSchedAction (fun i ↦ (s i).2) ra)⟩

/-- Bellman fixed-point equation $T_{\mathrm{red}} V^*_{\mathrm{red}} = V^*_{\mathrm{red}}$. -/
theorem truncReducedMdp_bellman_optimalValue (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1) :
    countableMdpBellmanOp (truncReducedMdpKernel net L hL) (truncReducedMdpCost net Sx Su L) ϑ
        (countableMdpOptimalValue (truncReducedMdpKernel net L hL)
          (truncReducedMdpCost net Sx Su L) ϑ) =
      countableMdpOptimalValue (truncReducedMdpKernel net L hL)
        (truncReducedMdpCost net Sx Su L) ϑ :=
  countableMdpBellmanOp_optimalValue _ _ hϑ₀ hϑ₁ (exists_abs_truncReducedMdpCost_le net Sx Su L hL)

/-- Bellman $Q$-value fixed-point equation (Eq. (26)) for the truncated reduced-action
MDP (Section V-B). -/
theorem truncReducedMdp_bellmanQ_optimalQValue (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1) :
    countableMdpBellmanQOp (truncReducedMdpKernel net L hL) (truncReducedMdpCost net Sx Su L) ϑ
        (countableMdpOptimalQValue (truncReducedMdpKernel net L hL)
          (truncReducedMdpCost net Sx Su L) ϑ) =
      countableMdpOptimalQValue (truncReducedMdpKernel net L hL)
        (truncReducedMdpCost net Sx Su L) ϑ :=
  countableMdpBellmanQOp_optimalQValue _ _ hϑ₀ hϑ₁
    (exists_abs_truncReducedMdpCost_le net Sx Su L hL)

/-- State-value / $Q$-value duality $V^*_{\mathrm{red}}(\breve{\mathbf{s}}) =
\min_{\breve{\mathbf{a}}} Q^*_{\mathrm{red}}(\breve{\mathbf{s}}, \breve{\mathbf{a}})$. -/
theorem truncReducedMdp_optimalValue_eq_inf_optimalQValue (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1)
    (s : TruncatedReducedMdpState net L) :
    countableMdpOptimalValue (truncReducedMdpKernel net L hL)
        (truncReducedMdpCost net Sx Su L) ϑ s =
      Finset.univ.inf' Finset.univ_nonempty fun ra ↦
        countableMdpOptimalQValue (truncReducedMdpKernel net L hL)
          (truncReducedMdpCost net Sx Su L) ϑ (s, ra) :=
  countableMdpOptimalValue_eq_inf_optimalQValue _ _ hϑ₀ hϑ₁
    (exists_abs_truncReducedMdpCost_le net Sx Su L hL) s

/-- Optimality of the stationary deterministic greedy rule on `TruncatedReducedMdpState net L`. -/
theorem truncReducedMdp_discountedCost_greedyRule (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1)
    (s : TruncatedReducedMdpState net L) :
    countableMdpDiscountedCost (PMF.pure s) (truncReducedMdpKernel net L hL)
        (truncReducedMdpCost net Sx Su L) ϑ
        (RandCausalMdpStrategy.ofStationary
          (countableMdpGreedyRule (truncReducedMdpKernel net L hL)
            (truncReducedMdpCost net Sx Su L) ϑ)) =
      countableMdpOptimalValue (truncReducedMdpKernel net L hL)
        (truncReducedMdpCost net Sx Su L) ϑ s :=
  countableMdpDiscountedCost_ofStationary_greedyRule _ _ hϑ₀ hϑ₁
    (exists_abs_truncReducedMdpCost_le net Sx Su L hL) s

/-- Global infimum characterization over all randomized causal reduced-action strategies. -/
theorem truncReducedMdp_optimalValue_eq_sInf_discountedCost (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1)
    (s : TruncatedReducedMdpState net L) :
    countableMdpOptimalValue (truncReducedMdpKernel net L hL)
        (truncReducedMdpCost net Sx Su L) ϑ s =
      sInf (Set.range fun σ : RandCausalMdpStrategy (TruncatedReducedMdpState net L)
          (ReducedSchedAction net.N net.M) ↦
        countableMdpDiscountedCost (PMF.pure s) (truncReducedMdpKernel net L hL)
          (truncReducedMdpCost net Sx Su L) ϑ σ) :=
  countableMdpOptimalValue_eq_sInf_discountedCost _ _ hϑ₀ hϑ₁
    (exists_abs_truncReducedMdpCost_le net Sx Su L hL) s

private local instance instFintypeTruncatedPlantRed (v L : ℕ) :
    Fintype (TruncatedMdpPlantState v L) :=
  Fintype.ofEquiv
      ((Fin (v + 2) → ↥(Finset.Icc 1 L)) × (Fin (v + 2) → ↥(Finset.Icc 1 L)))
      { toFun := fun p ↦
          ⟨⟨fun j ↦ (p.1 j).1, fun j ↦ (p.2 j).1⟩,
            fun j ↦ (p.1 j).2, fun j ↦ (p.2 j).2⟩
        invFun := fun s ↦ (fun j ↦ ⟨s.1.tau j, s.2.1 j⟩, fun j ↦ ⟨s.1.eta j, s.2.2 j⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

private lemma sum_fintype_pmf_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (φ : α → β) (f : β → ℝ) :
    (∑ b : β, ((p.map φ) b).toReal * f b) = ∑ a : α, (p a).toReal * f (φ a) := by
  classical
  have h1 : ∀ b : β, ((p.map φ) b).toReal * f b =
      ∑ a ∈ Finset.univ.filter (fun a ↦ φ a = b), (p a).toReal * f (φ a) := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype]
    have hsum : (∑ a : α, if b = φ a then p a else 0) =
        ∑ a ∈ Finset.univ.filter (fun a ↦ φ a = b), p a := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext a; simp [eq_comm]) fun _ _ ↦ rfl
    rw [hsum, ENNReal.toReal_sum (fun _ _ ↦ p.apply_ne_top _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [(Finset.mem_filter.mp ha).2]
  simp_rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- **Optimal Value Comparison (`sec:reduced`)**: restricting scheduling actions to the reduced
action space yields optimal discounted value no better than the full action space:
$V^*_{\mathrm{full}}(\mathbf{s}) \le V^*_{\mathrm{red}}(\mathbf{s}, \mathbf{s}^{\mathrm{link}})$.
-/
theorem truncMdp_optimalValue_le_truncReducedMdp (net : WncsNetwork)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (L : ℕ) (hL : 1 ≤ L) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1)
    (sm : TruncatedReducedMdpState net L) :
    countableMdpOptimalValue (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ
        (fun i ↦ (sm i).1) ≤
      countableMdpOptimalValue (truncReducedMdpKernel net L hL)
        (truncReducedMdpCost net Sx Su L) ϑ sm := by
  classical
  let Vfull := countableMdpOptimalValue (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ
  let Vred := countableMdpOptimalValue (truncReducedMdpKernel net L hL)
    (truncReducedMdpCost net Sx Su L) ϑ
  let Δ : TruncatedReducedMdpState net L → ℝ := fun u ↦ Vfull (fun i ↦ (u i).1) - Vred u
  let _ : Nonempty (TruncatedReducedMdpState net L) := ⟨truncReducedDefaultState net L hL⟩
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image (Finset.univ :
    Finset (TruncatedReducedMdpState net L)) Δ Finset.univ_nonempty
  let ra : ReducedSchedAction net.N net.M :=
    countableMdpGreedyRule (truncReducedMdpKernel net L hL) (truncReducedMdpCost net Sx Su L) ϑ u₀
  let a : SchedAction net.N net.M := reducedToSchedAction (fun i ↦ (u₀ i).2) ra
  have hVred : Vred u₀ = truncReducedMdpCost net Sx Su L u₀ ra +
      ϑ * ∑ sm' : TruncatedReducedMdpState net L,
        (truncReducedMdpKernel net L hL u₀ ra sm').toReal * Vred sm' := by
    have hq := (countableMdpOptimalQValue_greedyRule (truncReducedMdpKernel net L hL)
      (truncReducedMdpCost net Sx Su L) ϑ u₀).trans
      (truncReducedMdp_optimalValue_eq_inf_optimalQValue net Sx Su L hL hϑ₀ hϑ₁ u₀).symm
    rw [countableMdpOptimalQValue_eq _ _ hϑ₀ hϑ₁
      (exists_abs_truncReducedMdpCost_le net Sx Su L hL) u₀ ra, tsum_fintype] at hq
    exact hq.symm
  have hVfull : Vfull (fun i ↦ (u₀ i).1) ≤ truncMdpCost net Sx Su L (fun i ↦ (u₀ i).1) a +
      ϑ * ∑ s' : TruncatedMdpState net L,
        (truncMdpKernel net L hL (fun i ↦ (u₀ i).1) a s').toReal * Vfull s' := by
    have hfp := congr_fun (truncMdp_bellman_optimalValue net Sx Su L hL hϑ₀ hϑ₁)
      (fun i ↦ (u₀ i).1)
    change countableMdpBellmanOp (truncMdpKernel net L hL) (truncMdpCost net Sx Su L) ϑ Vfull
      (fun i ↦ (u₀ i).1) = Vfull (fun i ↦ (u₀ i).1) at hfp
    rw [← hfp, countableMdpBellmanOp_apply]
    simpa only [tsum_fintype] using Finset.inf'_le (fun b : SchedAction net.N net.M ↦
      truncMdpCost net Sx Su L (fun i ↦ (u₀ i).1) b +
        ϑ * ∑' s', (truncMdpKernel net L hL (fun i ↦ (u₀ i).1) b s').toReal * Vfull s')
      (Finset.mem_univ a)
  have hpush : (∑ s' : TruncatedMdpState net L,
        (truncMdpKernel net L hL (fun i ↦ (u₀ i).1) a s').toReal * Vfull s') =
      ∑ sm' : TruncatedReducedMdpState net L,
        (truncReducedMdpKernel net L hL u₀ ra sm').toReal * Vfull (fun i ↦ (sm' i).1) := by
    rw [← truncReducedMdpKernel_map_fst net L hL u₀ ra]
    exact sum_fintype_pmf_map_mul (truncReducedMdpKernel net L hL u₀ ra)
      (fun sm' i ↦ (sm' i).1) Vfull
  have hcost : truncMdpCost net Sx Su L (fun i ↦ (u₀ i).1) a =
      truncReducedMdpCost net Sx Su L u₀ ra := rfl
  rw [hpush, hcost] at hVfull
  have hΔ_le : Δ u₀ ≤ ϑ * Δ u₀ := by
    calc Δ u₀
        = Vfull (fun i ↦ (u₀ i).1) - Vred u₀ := rfl
      _ ≤ (truncReducedMdpCost net Sx Su L u₀ ra + ϑ * ∑ sm',
            (truncReducedMdpKernel net L hL u₀ ra sm').toReal * Vfull (fun i ↦ (sm' i).1)) -
          (truncReducedMdpCost net Sx Su L u₀ ra + ϑ * ∑ sm',
            (truncReducedMdpKernel net L hL u₀ ra sm').toReal * Vred sm') := by
          linarith [hVfull, hVred]
      _ = ϑ * ∑ sm', (truncReducedMdpKernel net L hL u₀ ra sm').toReal * Δ sm' := by
          have hsub : (truncReducedMdpCost net Sx Su L u₀ ra + ϑ * ∑ sm',
                (truncReducedMdpKernel net L hL u₀ ra sm').toReal * Vfull (fun i ↦ (sm' i).1)) -
              (truncReducedMdpCost net Sx Su L u₀ ra + ϑ * ∑ sm',
                (truncReducedMdpKernel net L hL u₀ ra sm').toReal * Vred sm') =
              ϑ * ((∑ sm', (truncReducedMdpKernel net L hL u₀ ra sm').toReal *
                  Vfull (fun i ↦ (sm' i).1)) -
                (∑ sm', (truncReducedMdpKernel net L hL u₀ ra sm').toReal * Vred sm')) := by ring
          rw [hsub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun sm' _ ↦ by dsimp only [Δ]; ring
      _ ≤ ϑ * ∑ sm', (truncReducedMdpKernel net L hL u₀ ra sm').toReal * Δ u₀ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sm' _ ↦
            mul_le_mul_of_nonneg_left (hu₀ sm' (Finset.mem_univ sm')) ENNReal.toReal_nonneg) hϑ₀
      _ = ϑ * Δ u₀ := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hu₀_nonpos : Δ u₀ ≤ 0 := by nlinarith
  have hsm_nonpos : Δ sm ≤ 0 := (hu₀ sm (Finset.mem_univ sm)).trans hu₀_nonpos
  exact sub_nonpos.mp hsm_nonpos

end TruncatedReducedMdp

end Papers.arxiv_2109_12562
