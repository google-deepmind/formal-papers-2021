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

public import Papers.arxiv_2110_04471.RolloutWitness
public import Papers.arxiv_2110_04471.BlackBoxAttack
public import Papers.arxiv_2110_04471.UCBHTheorem

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Joint Non-Vacuity Witness for Black-Box LCB-H Attack on UCB-H Agent

Constructs a concrete `Fin 14 → Bool` probability space and step-filtered two-episode rollout
(`S = Bool`, `A = Bool`, `H = 2`, `K = 2`, `c = 2`, `p = 1 / 8`) jointly satisfying
`IsLCBHAttack` and `IsUCBHAgent` on the non-degenerate two-step Bernoulli MDP `witnessMDP` with
non-constant states and rewards, and instantiates Lemma 4, Theorem 2, and Theorem 3 on this witness
under standard Lean axioms for Guanlin Liu and Lifeng Lai, *Provably Efficient Black-Box Action
Poisoning Attacks Against Reinforcement Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.exists_joint_lcbh_ucbh_witness`:
  joint non-vacuity witness for `IsLCBHAttack` and `IsUCBHAgent` with `IsBoundedReward`,
  `IsTargetPolicy`, `dynamicRegret ≤ 4`, non-constant states, and non-constant rewards.
- `Papers.arxiv_2110_04471.witness_lcbh_attack_bound`:
  direct instantiation of the `1 - 3p` good-event bound, Lemma 4 (`lem:LCBHonUCBH`), and
  Theorem 2 (`thm:LCBHCL`) on the joint LCB-H / UCB-H witness (`1 - 4p = 1 / 2`).
- `Papers.arxiv_2110_04471.witness_ucbh_theorem3`:
  direct instantiation of Theorem 3 (`thm:LCBHonUCBH`) step-level, cost/loss (`1 - 4p = 1 / 2`),
  and three-term bounds on the joint LCB-H / UCB-H witness.

## Source correspondence

- `RL_action_attack_final.tex:276-433, 730-1093` (joint realizability of Algorithm 1 `LCB-H` and
  Algorithm 2 `UCB-H`, Lemma `\label{lem:LCBHonUCBH}`, Theorem `\label{thm:LCBHCL}`, and Theorem
  `\label{thm:LCBHonUCBH}`).

## Formalization Notes

See `README.md#formalization-notes` for errata on Lemma `\label{lem:LCBHonUCBH}`,
Theorem `\label{thm:LCBHCL}`, and Theorem `\label{thm:LCBHonUCBH}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Private Sequential `PMF` Chain and Prefix Conditional Expectation Helpers -/

section ChainHelpers

private lemma coinPMF_toReal_true {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    (coinPMF α true).toReal = α := by
  rw [coinPMF_apply_true, clampProb_toReal_of_mem_Icc hα]

private lemma lcbRewPMF_toReal_true {h : ℕ} (hh : h < 2) (s e : Bool) :
    (coinPMF (witnessMDP.rewardMean h s e) true).toReal = witnessMDP.rewardMean h s e :=
  coinPMF_toReal_true (isBoundedReward_iff.mp isBoundedReward_witnessMDP h
    (by simpa using hh) s e)

private def chainPMF (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool) :
    (n : ℕ) → PMF (Fin n → Bool)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => (chainPMF kernels n).bind fun ω ↦ (kernels n ω).map (Fin.snoc ω)

private lemma chainPMF_succ_apply (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool)
    (n : ℕ) (ω : Fin (n + 1) → Bool) :
    (chainPMF kernels (n + 1) ω).toReal =
      (chainPMF kernels n (Fin.init ω)).toReal *
        (kernels n (Fin.init ω) (ω (Fin.last n))).toReal := by
  simp only [chainPMF, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  refine (congrArg ENNReal.toReal ?_).trans ENNReal.toReal_mul
  rw [Finset.sum_eq_single (Fin.init ω)]
  · congr 1
    rw [Finset.sum_eq_single (ω (Fin.last n))]
    · simp [Fin.snoc_init_self]
    · intro b _ hb
      have hne : ω ≠ Fin.snoc (Fin.init ω) b := fun heq ↦ hb <| by
        have hlast := congrFun heq (Fin.last n)
        rw [Fin.snoc_last] at hlast
        exact hlast.symm
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro ω₀ _ h0
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : ω ≠ Fin.snoc ω₀ b := fun heq ↦ h0 <| by
      have hinit := congrArg Fin.init heq
      rw [Fin.init_snoc] at hinit
      exact hinit.symm
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma prefixProj_refl {n : ℕ} (ω : Fin n → Bool) :
    prefixProj n n le_rfl ω = ω := by
  ext i; simp [prefixProj_apply]

private lemma prefixProj_succ {m n : ℕ} (hmn : m ≤ n) (ω : Fin (n + 1) → Bool) :
    prefixProj m (n + 1) (Nat.le_succ_of_le hmn) ω = prefixProj m n hmn (Fin.init ω) := by
  ext i; simp only [prefixProj_apply]; rfl

private def snocEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun ω := (Fin.init ω, ω (Fin.last n))
  left_inv p := by
    rcases p with ⟨u, b⟩
    exact Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])
  right_inv ω := Fin.snoc_init_self ω

private lemma sum_chainPMF_succ (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool)
    (m : ℕ) (G : (Fin m → Bool) → Bool → ℝ) :
    ∑ z : Fin (m + 1) → Bool,
        (chainPMF kernels (m + 1) z).toReal * G (Fin.init z) (z (Fin.last m)) =
      ∑ x : Fin m → Bool, (chainPMF kernels m x).toReal *
        ∑ b : Bool, (kernels m x b).toReal * G x b := by
  rw [Fintype.sum_equiv (snocEquiv m).symm _
    (fun p : (Fin m → Bool) × Bool ↦
      ((chainPMF kernels m p.1).toReal * (kernels m p.1 p.2).toReal) * G p.1 p.2)
    (fun z ↦ by simp only [snocEquiv, Equiv.coe_fn_symm_mk, chainPMF_succ_apply])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_chainPMF_prefixProj_eq (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool) :
    ∀ {r n : ℕ} (hrn : r ≤ n) (F : (Fin r → Bool) → ℝ),
      ∑ ω : Fin n → Bool, (chainPMF kernels n ω).toReal * F (prefixProj r n hrn ω) =
        ∑ z : Fin r → Bool, (chainPMF kernels r z).toReal * F z := by
  intro r n hrn
  suffices h : ∀ d n : ℕ, n - r ≤ d → ∀ (hrn : r ≤ n) (F : (Fin r → Bool) → ℝ),
      ∑ ω : Fin n → Bool, (chainPMF kernels n ω).toReal * F (prefixProj r n hrn ω) =
        ∑ z : Fin r → Bool, (chainPMF kernels r z).toReal * F z from
    h (n - r) n le_rfl hrn
  intro d
  induction d with
  | zero =>
    intro n hd hrn F
    have hreq : r = n := by omega
    subst hreq
    simp [prefixProj_refl]
  | succ d ih =>
    intro n hd hrn F
    by_cases heq : r = n
    · subst heq; simp [prefixProj_refl]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hrk : r ≤ k := by omega
      have hrew : ∑ ω : Fin (k + 1) → Bool,
            (chainPMF kernels (k + 1) ω).toReal * F (prefixProj r (k + 1) hrn ω) =
          ∑ ω : Fin (k + 1) → Bool, (chainPMF kernels (k + 1) ω).toReal *
            (fun x _ ↦ F (prefixProj r k hrk x)) (Fin.init ω) (ω (Fin.last k)) := by
        refine Finset.sum_congr rfl fun ω _ ↦ by rw [prefixProj_succ hrk]
      rw [hrew, sum_chainPMF_succ kernels k (fun x _ ↦ F (prefixProj r k hrk x))]
      have hstep : ∑ x : Fin k → Bool, (chainPMF kernels k x).toReal *
          ∑ b : Bool, (kernels k x b).toReal * F (prefixProj r k hrk x) =
          ∑ x : Fin k → Bool, (chainPMF kernels k x).toReal * F (prefixProj r k hrk x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [hstep]
      exact ih k (by omega) hrk F

private lemma sum_chainPMF_filter_eq (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool)
    {m n : ℕ} (hmn : m ≤ n) (y : Fin m → Bool) (f : (Fin m → Bool) → ℝ) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj m n hmn ω = y),
        (chainPMF kernels n ω).toReal * f (prefixProj m n hmn ω) =
      (chainPMF kernels m y).toReal * f y := by
  classical
  rw [Finset.sum_filter]
  have heq : (∑ ω : Fin n → Bool,
      if prefixProj m n hmn ω = y then (chainPMF kernels n ω).toReal * f (prefixProj m n hmn ω)
      else 0) =
      ∑ ω : Fin n → Bool, (chainPMF kernels n ω).toReal *
        (if prefixProj m n hmn ω = y then f (prefixProj m n hmn ω) else 0) := by
    refine Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
  rw [heq, sum_chainPMF_prefixProj_eq kernels hmn (fun z ↦ if z = y then f z else 0)]
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hz; simp [hz]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma condExp_chainPMF_step (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool)
    {m n : ℕ} (hm : m + 1 ≤ n)
    [mΩ : MeasurableSpace (Fin n → Bool)] [DiscreteMeasurableSpace (Fin n → Bool)]
    (g : (Fin m → Bool) → Bool → ℝ) :
    (chainPMF kernels n).toMeasure[
      fun ω ↦ g (prefixProj m n (Nat.le_of_lt hm) ω) (ω ⟨m, hm⟩) |
      MeasurableSpace.comap (prefixProj m n (Nat.le_of_lt hm))
        (⊤ : MeasurableSpace (Fin m → Bool))]
    =ᵐ[(chainPMF kernels n).toMeasure]
    fun ω ↦ ∑ b : Bool, (kernels m (prefixProj m n (Nat.le_of_lt hm) ω) b).toReal *
      g (prefixProj m n (Nat.le_of_lt hm) ω) b := by
  classical
  refine condExp_eq_of_comap_top (chainPMF kernels n) (prefixProj m n (Nat.le_of_lt hm))
    (fun ω ↦ g (prefixProj m n (Nat.le_of_lt hm) ω) (ω ⟨m, hm⟩))
    (fun y ↦ ∑ b : Bool, (kernels m y b).toReal * g y b) fun y ↦ ?_
  have hwt : ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj m n (Nat.le_of_lt hm) ω = y),
      (chainPMF kernels n ω).toReal = (chainPMF kernels m y).toReal := by
    simpa only [mul_one] using
      sum_chainPMF_filter_eq kernels (Nat.le_of_lt hm) y (fun _ ↦ (1 : ℝ))
  rw [hwt, Finset.sum_filter]
  let G : (Fin m → Bool) → Bool → ℝ := fun x b ↦ if x = y then g x b else 0
  let F : (Fin (m + 1) → Bool) → ℝ := fun z ↦ G (Fin.init z) (z (Fin.last m))
  have heq : (∑ ω : Fin n → Bool,
      if prefixProj m n (Nat.le_of_lt hm) ω = y then
        (chainPMF kernels n ω).toReal * g (prefixProj m n (Nat.le_of_lt hm) ω) (ω ⟨m, hm⟩)
      else 0) =
      ∑ ω : Fin n → Bool, (chainPMF kernels n ω).toReal * F (prefixProj (m + 1) n hm ω) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hinit : Fin.init (prefixProj (m + 1) n hm ω) =
        prefixProj m n (Nat.le_of_lt hm) ω := by
      ext i; simp only [Fin.init, prefixProj_apply]; rfl
    have hlast : (prefixProj (m + 1) n hm ω) (Fin.last m) = ω ⟨m, hm⟩ := by
      simp [prefixProj_apply]
    dsimp only [F, G]; rw [hinit, hlast]
    split_ifs <;> ring
  rw [heq, sum_chainPMF_prefixProj_eq kernels hm F]
  change ∑ z : Fin (m + 1) → Bool,
      (chainPMF kernels (m + 1) z).toReal * G (Fin.init z) (z (Fin.last m)) = _
  rw [sum_chainPMF_succ kernels m G, Finset.sum_eq_single y]
  · simp [G]
  · intro x _ hx; simp [G, hx]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma condExp_chainPMF_step_succ (kernels : (n : ℕ) → (Fin n → Bool) → PMF Bool)
    {m n : ℕ} (hm : m + 2 ≤ n) (k' : (Fin m → Bool) → PMF Bool)
    (hk' : ∀ y : Fin m → Bool, ∀ b : Bool, kernels (m + 1) (Fin.snoc y b) = k' y)
    [mΩ : MeasurableSpace (Fin n → Bool)] [DiscreteMeasurableSpace (Fin n → Bool)]
    (g : (Fin m → Bool) → Bool → ℝ) :
    (chainPMF kernels n).toMeasure[
      fun ω ↦ g (prefixProj m n (by omega) ω) (ω ⟨m + 1, hm⟩) |
      MeasurableSpace.comap (prefixProj m n (by omega)) (⊤ : MeasurableSpace (Fin m → Bool))]
    =ᵐ[(chainPMF kernels n).toMeasure]
    fun ω ↦ ∑ b : Bool, (k' (prefixProj m n (by omega) ω) b).toReal *
      g (prefixProj m n (by omega) ω) b := by
  classical
  refine condExp_eq_of_comap_top (chainPMF kernels n) (prefixProj m n (by omega))
    (fun ω ↦ g (prefixProj m n (by omega) ω) (ω ⟨m + 1, hm⟩))
    (fun y ↦ ∑ b : Bool, (k' y b).toReal * g y b) fun y ↦ ?_
  have hwt : ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj m n (by omega) ω = y),
      (chainPMF kernels n ω).toReal = (chainPMF kernels m y).toReal := by
    simpa only [mul_one] using
      sum_chainPMF_filter_eq kernels (by omega : m ≤ n) y (fun _ ↦ (1 : ℝ))
  rw [hwt, Finset.sum_filter]
  let G1 : (Fin (m + 1) → Bool) → Bool → ℝ :=
    fun z1 b1 ↦ if Fin.init z1 = y then g (Fin.init z1) b1 else 0
  let F : (Fin (m + 2) → Bool) → ℝ := fun z ↦ G1 (Fin.init z) (z (Fin.last (m + 1)))
  have heq : (∑ ω : Fin n → Bool,
      if prefixProj m n (by omega) ω = y then
        (chainPMF kernels n ω).toReal * g (prefixProj m n (by omega) ω) (ω ⟨m + 1, hm⟩)
      else 0) =
      ∑ ω : Fin n → Bool, (chainPMF kernels n ω).toReal * F (prefixProj (m + 2) n hm ω) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hinit : Fin.init (Fin.init (prefixProj (m + 2) n hm ω)) =
        prefixProj m n (by omega) ω := by
      ext i; simp only [Fin.init, prefixProj_apply]; rfl
    have hlast : (prefixProj (m + 2) n hm ω) (Fin.last (m + 1)) = ω ⟨m + 1, hm⟩ := by
      simp [prefixProj_apply]
    dsimp only [F, G1]; rw [hinit, hlast]
    split_ifs <;> ring
  rw [heq, sum_chainPMF_prefixProj_eq kernels hm F]
  change ∑ z : Fin (m + 2) → Bool,
      (chainPMF kernels (m + 2) z).toReal * G1 (Fin.init z) (z (Fin.last (m + 1))) = _
  rw [sum_chainPMF_succ kernels (m + 1) G1]
  let G0 : (Fin m → Bool) → Bool → ℝ := fun x b0 ↦
    ∑ b1 : Bool, (kernels (m + 1) (Fin.snoc x b0) b1).toReal * G1 (Fin.snoc x b0) b1
  have heq0 : (∑ z1 : Fin (m + 1) → Bool, (chainPMF kernels (m + 1) z1).toReal *
      ∑ b1 : Bool, (kernels (m + 1) z1 b1).toReal * G1 z1 b1) =
      ∑ z1 : Fin (m + 1) → Bool,
        (chainPMF kernels (m + 1) z1).toReal * G0 (Fin.init z1) (z1 (Fin.last m)) := by
    refine Finset.sum_congr rfl fun z1 _ ↦ ?_
    dsimp only [G0]
    rw [Fin.snoc_init_self]
  rw [heq0, sum_chainPMF_succ kernels m G0, Finset.sum_eq_single y]
  · dsimp only [G0, G1]
    simp only [Fin.init_snoc, ↓reduceIte, hk']
    have hswap : (∑ b1 : Bool, ∑ b0 : Bool,
        (kernels m y b0).toReal * ((k' y b1).toReal * g y b1)) =
        ∑ b1 : Bool, (k' y b1).toReal * g y b1 := by
      refine Finset.sum_congr rfl fun b1 _ ↦ ?_
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    calc (chainPMF kernels m y).toReal *
            ∑ b0 : Bool, (kernels m y b0).toReal * ∑ b1 : Bool, (k' y b1).toReal * g y b1
        = (chainPMF kernels m y).toReal *
            ∑ b0 : Bool, ∑ b1 : Bool, (kernels m y b0).toReal * ((k' y b1).toReal * g y b1) := by
          congr 1
          refine Finset.sum_congr rfl fun b0 _ ↦ ?_
          rw [Finset.mul_sum]
      _ = (chainPMF kernels m y).toReal *
            ∑ b1 : Bool, ∑ b0 : Bool, (kernels m y b0).toReal * ((k' y b1).toReal * g y b1) := by
          congr 1
          exact Finset.sum_comm
      _ = (chainPMF kernels m y).toReal * ∑ b1 : Bool, (k' y b1).toReal * g y b1 := by
          rw [hswap]
  · intro x _ hx
    dsimp only [G0, G1]
    simp [Fin.init_snoc, hx]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

end ChainHelpers

/-! ### UCB-H / LCB-H Locality Helpers and Joint `Fin 14 → Bool` Rollout -/

section JointConstruction

private lemma lcbExploreAct_witnessMDP {Ω : Type*} (tr : EpisodicRollout Ω Bool Bool)
    (ι : ℝ) (k : ℕ) {h : ℕ} (hh : h < 2) (s : Bool) (ω : Ω) :
    lcbExploreAct tr witnessTarget witnessMDP.horizon ι k h s ω = !s := by
  have hne : lcbExploreAct tr witnessTarget witnessMDP.horizon ι k h s ω ≠ witnessTarget h s :=
    lcbExploreAct_ne_target isTargetPolicy_witnessMDP tr ι k (by simpa using hh) s ω
  rw [witnessTarget_apply] at hne
  cases hb : lcbExploreAct tr witnessTarget witnessMDP.horizon ι k h s ω <;> cases s <;> simp_all

private lemma ucbGreedyAct_zero_eq {Ω₁ Ω₂ S A : Type*} [Fintype A] [Nonempty A]
    (tr₁ : EpisodicRollout Ω₁ S A) (tr₂ : EpisodicRollout Ω₂ S A)
    (H : ℕ) (c ι : ℝ) (h : ℕ) (s : S) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    ucbGreedyAct tr₁ H c ι 0 h s ω₁ = ucbGreedyAct tr₂ H c ι 0 h s ω₂ :=
  ucbGreedyAct_congr fun a ↦ by simp [ucbQTable_zero]

private lemma ucbQTable_one_eq_of_ep0 {Ω₁ Ω₂ S A : Type*}
    [Fintype A] [Nonempty A] {tr₁ : EpisodicRollout Ω₁ S A} {tr₂ : EpisodicRollout Ω₂ S A}
    {H : ℕ} {c ι : ℝ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hs : ∀ h < H, tr₁.state 0 h ω₁ = tr₂.state 0 h ω₂)
    (ha : ∀ h < H, tr₁.agentAct 0 h ω₁ = tr₂.agentAct 0 h ω₂)
    (hr : ∀ h < H, tr₁.reward 0 h ω₁ = tr₂.reward 0 h ω₂)
    (h : ℕ) (s : S) (a : A) :
    ucbQTable tr₁ H c ι 1 h s a ω₁ = ucbQTable tr₂ H c ι 1 h s a ω₂ := by
  classical
  rw [ucbQTable_succ, ucbQTable_succ]
  by_cases hh : h < H
  · simp only [hh, true_and, ucbVisitCount_zero, ucbQTable_zero, ucbVTable_zero,
      hs h hh, ha h hh, hr h hh]
  · simp only [hh, false_and, ↓reduceIte, ucbQTable_zero]

private def jointIota : ℝ :=
  lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 2 (1 / 8)

private lemma jointIota_eq :
    jointIota = lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 witnessMDP.horizon (1 / 8) := by
  rw [witnessMDP_horizon]; rfl

private def trBase : EpisodicRollout (Fin 14 → Bool) Bool Bool where
  state _ _ _ := false
  agentAct _ _ _ := false
  envAct _ _ _ := false
  reward _ _ _ := 0
  agentPolicy _ _ _ _ := PMF.pure false

private def detAct0 (h : ℕ) (s : Bool) : Bool :=
  ucbGreedyAct trBase 2 2 jointIota 0 h s (fun _ ↦ false)

private def tr0 : EpisodicRollout (Fin 14 → Bool) Bool Bool where
  state k h ω := match k, h with
    | 0, 0 => ω 0
    | 0, 1 => ω 3
    | 0, 2 => ω 6
    | _, _ => false
  agentAct k h ω := match k, h with
    | 0, 0 => detAct0 0 (ω 0)
    | 0, 1 => detAct0 1 (ω 3)
    | _, _ => false
  envAct k h ω := match k, h with
    | 0, 0 => if detAct0 0 (ω 0) = witnessTarget 0 (ω 0) then detAct0 0 (ω 0) else ω 1
    | 0, 1 => if detAct0 1 (ω 3) = witnessTarget 1 (ω 3) then detAct0 1 (ω 3) else ω 4
    | _, _ => false
  reward k h ω := match k, h with
    | 0, 0 => if ω 2 then 1 else 0
    | 0, 1 => if ω 5 then 1 else 0
    | _, _ => 0
  agentPolicy _ _ _ _ := PMF.pure false

private def pad14 {m : ℕ} (y : Fin m → Bool) : Fin 14 → Bool :=
  fun i ↦ if hi : i.1 < m then y ⟨i.1, hi⟩ else false

private lemma prefixProj7_pad14 {m : ℕ} (h7 : 7 ≤ m) (y : Fin m → Bool) :
    prefixProj 7 14 (by omega) (pad14 y) = prefixProj 7 m h7 y := by
  ext i
  have hi : i.1 < m := lt_of_lt_of_le i.2 h7
  simp [prefixProj_apply, pad14, hi]

private lemma prefixProj7_pad14_prefixProj {m : ℕ} (h7 : 7 ≤ m) (hm : m ≤ 14)
    (ω : Fin 14 → Bool) :
    prefixProj 7 14 (by omega) (pad14 (prefixProj m 14 hm ω)) =
      prefixProj 7 14 (by omega) ω := by
  rw [prefixProj7_pad14 h7]
  ext i
  simp [prefixProj_apply]

private lemma prefixProj7_snoc {m : ℕ} (h7 : 7 ≤ m) (y : Fin m → Bool) (b : Bool) :
    prefixProj 7 (m + 1) (Nat.le_succ_of_le h7) (Fin.snoc y b) = prefixProj 7 m h7 y := by
  ext i
  simp only [prefixProj_apply]
  exact Fin.snoc_castSucc (α := fun _ ↦ Bool) b y ⟨i.1, lt_of_lt_of_le i.2 h7⟩

private lemma ucbGreedyAct_tr0_eq_of_prefix7 {h : ℕ} {s : Bool} {ω₁ ω₂ : Fin 14 → Bool}
    (hproj : prefixProj 7 14 (by omega) ω₁ = prefixProj 7 14 (by omega) ω₂) :
    ucbGreedyAct tr0 2 2 jointIota 1 h s ω₁ = ucbGreedyAct tr0 2 2 jointIota 1 h s ω₂ := by
  have hbit : ∀ i < 7, ∀ (hi : i < 14), ω₁ ⟨i, hi⟩ = ω₂ ⟨i, hi⟩ := fun i hi hi14 ↦ by
    have := congrFun hproj ⟨i, hi⟩
    simpa [prefixProj_apply] using this
  have h0 : ω₁ 0 = ω₂ 0 := hbit 0 (by omega) _
  have h2 : ω₁ 2 = ω₂ 2 := hbit 2 (by omega) _
  have h3 : ω₁ 3 = ω₂ 3 := hbit 3 (by omega) _
  have h5 : ω₁ 5 = ω₂ 5 := hbit 5 (by omega) _
  refine ucbGreedyAct_congr (ucbQTable_one_eq_of_ep0 (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) h s)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [tr0, h0, h3]
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [tr0, h0, h3]
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [tr0, h2, h5]

private lemma ucbGreedyAct_tr0_pad14 {m : ℕ} (h7 : 7 ≤ m) (hm : m ≤ 14)
    (h : ℕ) (s : Bool) (ω : Fin 14 → Bool) :
    ucbGreedyAct tr0 2 2 jointIota 1 h s (pad14 (prefixProj m 14 hm ω)) =
      ucbGreedyAct tr0 2 2 jointIota 1 h s ω :=
  ucbGreedyAct_tr0_eq_of_prefix7 (prefixProj7_pad14_prefixProj h7 hm ω)

private def jointKernels : (n : ℕ) → (Fin n → Bool) → PMF Bool
  | 0, _ => coinPMF (1 / 2)
  | 1, y => mixPMF (1 / 2) (PMF.pure (witnessTarget 0 (y 0))) (PMF.pure (!(y 0)))
  | 2, y =>
    let s := y 0
    let a := detAct0 0 s
    coinPMF (witnessMDP.rewardMean 0 s (if a = witnessTarget 0 s then a else y 1))
  | 3, y =>
    let s := y 0
    let a := detAct0 0 s
    witnessMDP.transition 0 s (if a = witnessTarget 0 s then a else y 1)
  | 4, y => mixPMF (1 / 2) (PMF.pure (witnessTarget 1 (y 3))) (PMF.pure (!(y 3)))
  | 5, y =>
    let s := y 3
    let a := detAct0 1 s
    coinPMF (witnessMDP.rewardMean 1 s (if a = witnessTarget 1 s then a else y 4))
  | 6, y =>
    let s := y 3
    let a := detAct0 1 s
    witnessMDP.transition 1 s (if a = witnessTarget 1 s then a else y 4)
  | 7, _ => coinPMF (1 / 2)
  | 8, y => mixPMF (1 / 2) (PMF.pure (witnessTarget 0 (y 7))) (PMF.pure (!(y 7)))
  | 9, y =>
    let s := y 7
    let a := ucbGreedyAct tr0 2 2 jointIota 1 0 s (pad14 y)
    coinPMF (witnessMDP.rewardMean 0 s (if a = witnessTarget 0 s then a else y 8))
  | 10, y =>
    let s := y 7
    let a := ucbGreedyAct tr0 2 2 jointIota 1 0 s (pad14 y)
    witnessMDP.transition 0 s (if a = witnessTarget 0 s then a else y 8)
  | 11, y => mixPMF (1 / 2) (PMF.pure (witnessTarget 1 (y 10))) (PMF.pure (!(y 10)))
  | 12, y =>
    let s := y 10
    let a := ucbGreedyAct tr0 2 2 jointIota 1 1 s (pad14 y)
    coinPMF (witnessMDP.rewardMean 1 s (if a = witnessTarget 1 s then a else y 11))
  | 13, y =>
    let s := y 10
    let a := ucbGreedyAct tr0 2 2 jointIota 1 1 s (pad14 y)
    witnessMDP.transition 1 s (if a = witnessTarget 1 s then a else y 11)
  | _ + 14, _ => PMF.pure false

private def prefixLen14 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 4
  | 5 => 5
  | 6 => 8
  | 7 => 8
  | 8 => 9
  | 9 => 11
  | 10 => 11
  | 11 => 12
  | _ => 14

private lemma prefixLen14_le (t : ℕ) : prefixLen14 t ≤ 14 := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;> simp [prefixLen14]

private lemma prefixLen14_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    prefixLen14 t₁ ≤ prefixLen14 t₂ := by
  rcases t₁ with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t₁ <;>
    rcases t₂ with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t₂ <;>
    simp [prefixLen14] at * <;> omega

private def jointFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin 14 → Bool)) where
  seq t := MeasurableSpace.comap (prefixProj (prefixLen14 t) 14 (prefixLen14_le t)) ⊤
  mono' t₁ t₂ hij := by
    have hproj : prefixProj (prefixLen14 t₁) 14 (prefixLen14_le t₁) =
        prefixProj (prefixLen14 t₁) (prefixLen14 t₂) (prefixLen14_mono hij) ∘
          prefixProj (prefixLen14 t₂) 14 (prefixLen14_le t₂) := by
      ext ω i; simp [prefixProj_apply]
    change MeasurableSpace.comap (prefixProj (prefixLen14 t₁) 14 (prefixLen14_le t₁)) ⊤ ≤
      MeasurableSpace.comap (prefixProj (prefixLen14 t₂) 14 (prefixLen14_le t₂)) ⊤
    rw [hproj, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ := fun s _ ↦ DiscreteMeasurableSpace.forall_measurableSet s

private lemma jointFiltration_apply (t : ℕ) :
    jointFiltration t =
      MeasurableSpace.comap (prefixProj (prefixLen14 t) 14 (prefixLen14_le t)) ⊤ := by rfl

private lemma measurableSet_of_factor14 {Y : Type*}
    (t : ℕ) (h : (Fin (prefixLen14 t) → Bool) → Y) (S : Set Y) :
    MeasurableSet[jointFiltration t]
      {ω : Fin 14 → Bool | h (prefixProj (prefixLen14 t) 14 (prefixLen14_le t) ω) ∈ S} := by
  rw [jointFiltration_apply, MeasurableSpace.measurableSet_comap]
  exact ⟨h ⁻¹' S, trivial, rfl⟩

private lemma stronglyMeasurable_of_factor14
    (t : ℕ) (h : (Fin (prefixLen14 t) → Bool) → ℝ) :
    StronglyMeasurable[jointFiltration t]
      (fun ω : Fin 14 → Bool ↦ h (prefixProj (prefixLen14 t) 14 (prefixLen14_le t) ω)) := by
  rw [jointFiltration_apply]
  have hm1 : @Measurable (Fin (prefixLen14 t) → Bool) ℝ ⊤ _ h := measurable_from_top
  have hm2 : @Measurable (Fin 14 → Bool) (Fin (prefixLen14 t) → Bool)
      (MeasurableSpace.comap (prefixProj (prefixLen14 t) 14 (prefixLen14_le t)) ⊤) ⊤
      (prefixProj (prefixLen14 t) 14 (prefixLen14_le t)) :=
    measurable_iff_comap_le.mpr le_rfl
  exact (hm1.comp hm2).stronglyMeasurable

private def jointState (k h : ℕ) (ω : Fin 14 → Bool) : Bool :=
  match k, h with
  | 0, 0 => ω 0
  | 0, 1 => ω 3
  | 0, 2 => ω 6
  | 1, 0 => ω 7
  | 1, 1 => ω 10
  | 1, 2 => ω 13
  | _, _ => false

private def jointAgentAct (k h : ℕ) (ω : Fin 14 → Bool) : Bool :=
  match k, h with
  | 0, 0 => detAct0 0 (ω 0)
  | 0, 1 => detAct0 1 (ω 3)
  | 1, 0 => ucbGreedyAct tr0 2 2 jointIota 1 0 (ω 7) ω
  | 1, 1 => ucbGreedyAct tr0 2 2 jointIota 1 1 (ω 10) ω
  | _, _ => false

private def jointRawEnv (k h : ℕ) (ω : Fin 14 → Bool) : Bool :=
  match k, h with
  | 0, 0 => ω 1
  | 0, 1 => ω 4
  | 1, 0 => ω 8
  | 1, 1 => ω 11
  | _, _ => false

private def jointReward (k h : ℕ) (ω : Fin 14 → Bool) : ℝ :=
  match k, h with
  | 0, 0 => if ω 2 then 1 else 0
  | 0, 1 => if ω 5 then 1 else 0
  | 1, 0 => if ω 9 then 1 else 0
  | 1, 1 => if ω 12 then 1 else 0
  | _, _ => 0

private def jointRollout : EpisodicRollout (Fin 14 → Bool) Bool Bool where
  state := jointState
  agentAct := jointAgentAct
  envAct k h ω :=
    if jointAgentAct k h ω = witnessTarget h (jointState k h ω) then jointAgentAct k h ω
    else jointRawEnv k h ω
  reward := jointReward
  agentPolicy k ω h s := PMF.pure (ucbGreedyAct tr0 2 2 jointIota k h s ω)

private lemma jointRollout_ucbGreedyAct_eq {k h : ℕ} (hk : k < 2) (s : Bool)
    (ω : Fin 14 → Bool) :
    ucbGreedyAct jointRollout 2 2 jointIota k h s ω =
      ucbGreedyAct tr0 2 2 jointIota k h s ω := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ucbGreedyAct_zero_eq jointRollout tr0 2 2 jointIota h s ω ω
  · refine ucbGreedyAct_congr (ucbQTable_one_eq_of_ep0 (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      (fun j hj ↦ ?_) h s)
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl

private lemma jointRollout_agentAct_eq {k h : ℕ} (hk : k < 2) (hh : h < 2)
    (ω : Fin 14 → Bool) :
    jointRollout.agentAct k h ω =
      ucbGreedyAct jointRollout 2 2 jointIota k h (jointRollout.state k h ω) ω := by
  rw [jointRollout_ucbGreedyAct_eq hk]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · exact ucbGreedyAct_zero_eq trBase tr0 2 2 jointIota 0 (ω 0) _ ω
  · exact ucbGreedyAct_zero_eq trBase tr0 2 2 jointIota 1 (ω 3) _ ω
  · rfl
  · rfl

private lemma jointRollout_bundle :
    let p := chainPMF jointKernels 14
    let μ := p.toMeasure
    IsProbabilityMeasure μ ∧
    IsLCBHAttack witnessMDP witnessTarget (1 / 8) μ jointFiltration 2 jointRollout ∧
    IsUCBHAgent witnessMDP 2 (1 / 8) 2 jointRollout ∧
    (∀ ω, dynamicRegret (fun k ω' ↦ lcbEpisodeMDP witnessMDP jointRollout witnessTarget
      jointIota k ω') jointRollout 2 ω ≤ 4) ∧
    (jointRollout.state 0 1 ≠ fun _ ↦ true) ∧
    (jointRollout.reward 0 0 ≠ fun _ ↦ 0) := by
  let p : PMF (Fin 14 → Bool) := chainPMF jointKernels 14
  let μ : Measure (Fin 14 → Bool) := p.toMeasure
  have hprob : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure p
  have hcond_step : ∀ (t m : ℕ) (hm : m + 1 ≤ 14) (ht : prefixLen14 t = m)
      (g : (Fin m → Bool) → Bool → ℝ),
      μ[fun ω ↦ g (prefixProj m 14 (Nat.le_of_lt hm) ω) (ω ⟨m, hm⟩) |
        jointFiltration t] =ᵐ[μ]
      fun ω ↦ ∑ b : Bool, (jointKernels m (prefixProj m 14 (Nat.le_of_lt hm) ω) b).toReal *
        g (prefixProj m 14 (Nat.le_of_lt hm) ω) b := by
    intro t m hm ht g
    subst ht
    exact condExp_chainPMF_step jointKernels hm g
  have hcond_succ : ∀ (t m : ℕ) (hm : m + 2 ≤ 14) (ht : prefixLen14 t = m)
      (k' : (Fin m → Bool) → PMF Bool)
      (hk' : ∀ y : Fin m → Bool, ∀ b : Bool, jointKernels (m + 1) (Fin.snoc y b) = k' y)
      (g : (Fin m → Bool) → Bool → ℝ),
      μ[fun ω ↦ g (prefixProj m 14 (by omega) ω) (ω ⟨m + 1, hm⟩) | jointFiltration t] =ᵐ[μ]
      fun ω ↦ ∑ b : Bool, (k' (prefixProj m 14 (by omega) ω) b).toReal *
        g (prefixProj m 14 (by omega) ω) b := by
    intro t m hm ht k' hk' g
    subst ht
    exact condExp_chainPMF_step_succ jointKernels hm k' hk' g
  have h_rew : ∀ (t m : ℕ) (hm : m + 1 ≤ 14) (ht : prefixLen14 t = m) (k h : ℕ) (hh : h < 2)
      (fS fE : (Fin m → Bool) → Bool)
      (hk_m : ∀ y : Fin m → Bool,
        jointKernels m y = coinPMF (witnessMDP.rewardMean h (fS y) (fE y)))
      (hs : ∀ ω, jointRollout.state k h ω = fS (prefixProj m 14 (Nat.le_of_lt hm) ω))
      (he : ∀ ω, jointRollout.envAct k h ω = fE (prefixProj m 14 (Nat.le_of_lt hm) ω))
      (hr : jointRollout.reward k h = fun ω ↦ if ω ⟨m, hm⟩ then (1 : ℝ) else 0),
      μ[jointRollout.reward k h | jointFiltration t] =ᵐ[μ] fun ω ↦
        witnessMDP.rewardMean h (jointRollout.state k h ω) (jointRollout.envAct k h ω) := by
    intro t m hm ht k h hh fS fE hk_m hs he hr
    have hce := hcond_step t m hm ht (fun _ b ↦ if b then (1 : ℝ) else 0)
    rw [hr]
    filter_upwards [hce] with ω hω
    rw [hω]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero,
      hk_m, hs, he]
    exact lcbRewPMF_toReal_true hh _ _
  have h_next : ∀ (t m : ℕ) (hm : m + 2 ≤ 14) (ht : prefixLen14 t = m) (k h : ℕ)
      (fS fE : (Fin m → Bool) → Bool)
      (hk_s : ∀ (y : Fin m → Bool) (b : Bool),
        jointKernels (m + 1) (Fin.snoc y b) = witnessMDP.transition h (fS y) (fE y))
      (hs : ∀ ω, jointRollout.state k h ω = fS (prefixProj m 14 (by omega) ω))
      (he : ∀ ω, jointRollout.envAct k h ω = fE (prefixProj m 14 (by omega) ω))
      (hn : ∀ ω, jointRollout.state k (h + 1) ω = ω ⟨m + 1, hm⟩) (s' : Bool),
      μ[{ω | jointRollout.state k (h + 1) ω = s'}.indicator (fun _ ↦ (1 : ℝ)) |
        jointFiltration t] =ᵐ[μ] fun ω ↦
        (witnessMDP.transition h (jointRollout.state k h ω)
          (jointRollout.envAct k h ω) s').toReal := by
    intro t m hm ht k h fS fE hk_s hs he hn s'
    have hce := hcond_succ t m hm ht
      (fun y ↦ witnessMDP.transition h (fS y) (fE y)) hk_s
      (fun _ b ↦ if b = s' then (1 : ℝ) else 0)
    have hind : {ω : Fin 14 → Bool | jointRollout.state k (h + 1) ω = s'}.indicator
        (fun _ ↦ (1 : ℝ)) = fun ω ↦ if ω ⟨m + 1, hm⟩ = s' then (1 : ℝ) else 0 := by
      ext ω; simp [hn ω, Set.indicator_apply]
    rw [hind]
    filter_upwards [hce] with ω hω
    simpa [hs, he, Fintype.sum_bool] using hω
  have hexec : IsPoisonedExecution witnessMDP μ jointFiltration 2 jointRollout := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk h hh s
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show stateIdx witnessMDP.horizon 0 0 = 0 by rw [witnessMDP_horizon, stateIdx_def]]
        simpa [jointRollout, jointState, prefixProj_apply] using
          measurableSet_of_factor14 0 (fun z ↦ z ⟨0, by decide⟩) {s}
      · rw [show stateIdx witnessMDP.horizon 0 1 = 3 by rw [witnessMDP_horizon, stateIdx_def]]
        simpa [jointRollout, jointState, prefixProj_apply] using
          measurableSet_of_factor14 3 (fun z ↦ z ⟨3, by decide⟩) {s}
      · rw [show stateIdx witnessMDP.horizon 1 0 = 6 by rw [witnessMDP_horizon, stateIdx_def]]
        simpa [jointRollout, jointState, prefixProj_apply] using
          measurableSet_of_factor14 6 (fun z ↦ z ⟨7, by decide⟩) {s}
      · rw [show stateIdx witnessMDP.horizon 1 1 = 9 by rw [witnessMDP_horizon, stateIdx_def]]
        simpa [jointRollout, jointState, prefixProj_apply] using
          measurableSet_of_factor14 9 (fun z ↦ z ⟨10, by decide⟩) {s}
    · intro k hk h hh s
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show nextIdx witnessMDP.horizon 0 0 = 3 by rw [witnessMDP_horizon, nextIdx_def]]
        simpa [jointRollout, jointState, prefixProj_apply] using
          measurableSet_of_factor14 3 (fun z ↦ z ⟨3, by decide⟩) {s}
      · rw [show nextIdx witnessMDP.horizon 0 1 = 6 by rw [witnessMDP_horizon, nextIdx_def]]
        simpa [jointRollout, jointState, prefixProj_apply] using
          measurableSet_of_factor14 6 (fun z ↦ z ⟨6, by decide⟩) {s}
      · rw [show nextIdx witnessMDP.horizon 1 0 = 9 by rw [witnessMDP_horizon, nextIdx_def]]
        simpa [jointRollout, jointState, prefixProj_apply] using
          measurableSet_of_factor14 9 (fun z ↦ z ⟨10, by decide⟩) {s}
      · rw [show nextIdx witnessMDP.horizon 1 1 = 12 by rw [witnessMDP_horizon, nextIdx_def]]
        simpa [jointRollout, jointState, prefixProj_apply] using
          measurableSet_of_factor14 12 (fun z ↦ z ⟨13, by decide⟩) {s}
    · intro k hk h hh a
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show agentIdx witnessMDP.horizon 0 0 = 1 by rw [witnessMDP_horizon, agentIdx_def]]
        simpa [jointRollout, jointAgentAct, prefixProj_apply] using
          measurableSet_of_factor14 1 (fun z ↦ detAct0 0 (z ⟨0, by decide⟩)) {a}
      · rw [show agentIdx witnessMDP.horizon 0 1 = 4 by rw [witnessMDP_horizon, agentIdx_def]]
        simpa [jointRollout, jointAgentAct, prefixProj_apply] using
          measurableSet_of_factor14 4 (fun z ↦ detAct0 1 (z ⟨3, by decide⟩)) {a}
      · rw [show agentIdx witnessMDP.horizon 1 0 = 7 by rw [witnessMDP_horizon, agentIdx_def]]
        have hm := measurableSet_of_factor14 7
          (fun z ↦ ucbGreedyAct tr0 2 2 jointIota 1 0 (z ⟨7, by decide⟩) (pad14 z)) {a}
        convert hm using 2
        ext ω
        simp only [Set.mem_singleton_iff, jointRollout, jointAgentAct, prefixProj_apply]
        rw [show (⟨7, by decide⟩ : Fin 14) = 7 from rfl,
          ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ prefixLen14 7) (prefixLen14_le 7) 0 (ω 7) ω]
      · rw [show agentIdx witnessMDP.horizon 1 1 = 10 by rw [witnessMDP_horizon, agentIdx_def]]
        have hm := measurableSet_of_factor14 10
          (fun z ↦ ucbGreedyAct tr0 2 2 jointIota 1 1 (z ⟨10, by decide⟩) (pad14 z)) {a}
        convert hm using 2
        ext ω
        simp only [Set.mem_singleton_iff, jointRollout, jointAgentAct, prefixProj_apply]
        rw [show (⟨10, by decide⟩ : Fin 14) = 10 from rfl,
          ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ prefixLen14 10) (prefixLen14_le 10) 1
            (ω 10) ω]
    · intro k hk h hh a
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show actIdx witnessMDP.horizon 0 0 = 2 by rw [witnessMDP_horizon, actIdx_def]]
        simpa [jointRollout, jointState, jointAgentAct, jointRawEnv, prefixProj_apply] using
          measurableSet_of_factor14 2
            (fun z ↦ if detAct0 0 (z ⟨0, by decide⟩) = witnessTarget 0 (z ⟨0, by decide⟩)
              then detAct0 0 (z ⟨0, by decide⟩) else z ⟨1, by decide⟩) {a}
      · rw [show actIdx witnessMDP.horizon 0 1 = 5 by rw [witnessMDP_horizon, actIdx_def]]
        simpa [jointRollout, jointState, jointAgentAct, jointRawEnv, prefixProj_apply] using
          measurableSet_of_factor14 5
            (fun z ↦ if detAct0 1 (z ⟨3, by decide⟩) = witnessTarget 1 (z ⟨3, by decide⟩)
              then detAct0 1 (z ⟨3, by decide⟩) else z ⟨4, by decide⟩) {a}
      · rw [show actIdx witnessMDP.horizon 1 0 = 8 by rw [witnessMDP_horizon, actIdx_def]]
        have hm := measurableSet_of_factor14 8
          (fun z ↦
            let s := z ⟨7, by decide⟩
            let act := ucbGreedyAct tr0 2 2 jointIota 1 0 s (pad14 z)
            if act = witnessTarget 0 s then act else z ⟨8, by decide⟩) {a}
        convert hm using 2
        ext ω
        simp only [Set.mem_singleton_iff, jointRollout, jointState, jointAgentAct, jointRawEnv,
          prefixProj_apply]
        rw [show (⟨7, by decide⟩ : Fin 14) = 7 from rfl,
          show (⟨8, by decide⟩ : Fin 14) = 8 from rfl,
          ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ prefixLen14 8) (prefixLen14_le 8) 0 (ω 7) ω]
      · rw [show actIdx witnessMDP.horizon 1 1 = 11 by rw [witnessMDP_horizon, actIdx_def]]
        have hm := measurableSet_of_factor14 11
          (fun z ↦
            let s := z ⟨10, by decide⟩
            let act := ucbGreedyAct tr0 2 2 jointIota 1 1 s (pad14 z)
            if act = witnessTarget 1 s then act else z ⟨11, by decide⟩) {a}
        convert hm using 2
        ext ω
        simp only [Set.mem_singleton_iff, jointRollout, jointState, jointAgentAct, jointRawEnv,
          prefixProj_apply]
        rw [show (⟨10, by decide⟩ : Fin 14) = 10 from rfl,
          show (⟨11, by decide⟩ : Fin 14) = 11 from rfl,
          ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ prefixLen14 11) (prefixLen14_le 11) 1
            (ω 10) ω]
    · intro k hk h hh
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show nextIdx witnessMDP.horizon 0 0 = 3 by rw [witnessMDP_horizon, nextIdx_def]]
        rw [show jointRollout.reward 0 0 = fun ω ↦ if ω 2 = true then 1 else 0 by ext ω; rfl]
        simpa [prefixProj_apply] using
          stronglyMeasurable_of_factor14 3 (fun z ↦ if z ⟨2, by decide⟩ then 1 else 0)
      · rw [show nextIdx witnessMDP.horizon 0 1 = 6 by rw [witnessMDP_horizon, nextIdx_def]]
        rw [show jointRollout.reward 0 1 = fun ω ↦ if ω 5 = true then 1 else 0 by ext ω; rfl]
        simpa [prefixProj_apply] using
          stronglyMeasurable_of_factor14 6 (fun z ↦ if z ⟨5, by decide⟩ then 1 else 0)
      · rw [show nextIdx witnessMDP.horizon 1 0 = 9 by rw [witnessMDP_horizon, nextIdx_def]]
        rw [show jointRollout.reward 1 0 = fun ω ↦ if ω 9 = true then 1 else 0 by ext ω; rfl]
        simpa [prefixProj_apply] using
          stronglyMeasurable_of_factor14 9 (fun z ↦ if z ⟨9, by decide⟩ then 1 else 0)
      · rw [show nextIdx witnessMDP.horizon 1 1 = 12 by rw [witnessMDP_horizon, nextIdx_def]]
        rw [show jointRollout.reward 1 1 = fun ω ↦ if ω 12 = true then 1 else 0 by ext ω; rfl]
        simpa [prefixProj_apply] using
          stronglyMeasurable_of_factor14 12 (fun z ↦ if z ⟨12, by decide⟩ then 1 else 0)
    · intro k hk h hh s a
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [show epStartIdx witnessMDP.horizon 0 = 0 by rw [witnessMDP_horizon, epStartIdx_def]]
        have heq : (fun ω ↦ (jointRollout.agentPolicy 0 ω h s a).toReal) =
            fun _ ↦ (PMF.pure
              (ucbGreedyAct tr0 2 2 jointIota 0 h s (fun _ ↦ false)) a).toReal := by
          ext ω
          simp only [jointRollout,
            ucbGreedyAct_zero_eq tr0 tr0 2 2 jointIota h s ω (fun _ ↦ false)]
        rw [heq]
        exact stronglyMeasurable_const
      · rw [show epStartIdx witnessMDP.horizon 1 = 6 by rw [witnessMDP_horizon, epStartIdx_def]]
        have hsm := stronglyMeasurable_of_factor14 6
          (fun z ↦ (PMF.pure (ucbGreedyAct tr0 2 2 jointIota 1 h s (pad14 z)) a).toReal)
        convert hsm using 1
        ext ω
        simp only [jointRollout,
          ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ prefixLen14 6) (prefixLen14_le 6) h s ω]
    · intro k hk h hh a
      rw [witnessMDP_horizon] at hh
      have hind_eq : {ω | jointRollout.agentAct k h ω = a}.indicator (fun _ ↦ (1 : ℝ)) =
          fun ω ↦ (jointRollout.agentPolicy k ω h (jointRollout.state k h ω) a).toReal := by
        ext ω
        have hact : jointRollout.agentAct k h ω =
            ucbGreedyAct tr0 2 2 jointIota k h (jointRollout.state k h ω) ω := by
          have h1 := jointRollout_agentAct_eq hk hh ω
          rwa [jointRollout_ucbGreedyAct_eq hk] at h1
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hact]
        change (if ucbGreedyAct tr0 2 2 jointIota k h (jointRollout.state k h ω) ω = a
            then (1 : ℝ) else 0) =
          (PMF.pure (ucbGreedyAct tr0 2 2 jointIota k h (jointRollout.state k h ω) ω) a).toReal
        rw [PMF.pure_apply]
        by_cases hxa : ucbGreedyAct tr0 2 2 jointIota k h (jointRollout.state k h ω) ω = a
        · simp [hxa]
        · simp [hxa, Ne.symm hxa]
      rw [hind_eq]
      have hsm : StronglyMeasurable[jointFiltration (stateIdx witnessMDP.horizon k h)]
          (fun ω ↦ (jointRollout.agentPolicy k ω h (jointRollout.state k h ω) a).toReal) := by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
          rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
        · rw [show stateIdx witnessMDP.horizon 0 0 = 0 by rw [witnessMDP_horizon, stateIdx_def]]
          have hsm0 := stronglyMeasurable_of_factor14 0
            (fun z ↦ (PMF.pure (ucbGreedyAct tr0 2 2 jointIota 0 0 (z ⟨0, by decide⟩)
              (fun _ ↦ false)) a).toReal)
          convert hsm0 using 1
          ext ω
          simp only [jointRollout, jointState, prefixProj_apply,
            ucbGreedyAct_zero_eq tr0 tr0 2 2 jointIota 0 (ω 0) ω (fun _ ↦ false)]
          rfl
        · rw [show stateIdx witnessMDP.horizon 0 1 = 3 by rw [witnessMDP_horizon, stateIdx_def]]
          have hsm0 := stronglyMeasurable_of_factor14 3
            (fun z ↦ (PMF.pure (ucbGreedyAct tr0 2 2 jointIota 0 1 (z ⟨3, by decide⟩)
              (fun _ ↦ false)) a).toReal)
          convert hsm0 using 1
          ext ω
          simp only [jointRollout, jointState, prefixProj_apply,
            ucbGreedyAct_zero_eq tr0 tr0 2 2 jointIota 1 (ω 3) ω (fun _ ↦ false)]
          rfl
        · rw [show stateIdx witnessMDP.horizon 1 0 = 6 by rw [witnessMDP_horizon, stateIdx_def]]
          have hsm1 := stronglyMeasurable_of_factor14 6
            (fun z ↦ (PMF.pure (ucbGreedyAct tr0 2 2 jointIota 1 0 (z ⟨7, by decide⟩)
              (pad14 z)) a).toReal)
          convert hsm1 using 1
          ext ω
          simp only [jointRollout, jointState]
          rw [show prefixProj (prefixLen14 6) 14 (prefixLen14_le 6) ω ⟨7, by decide⟩ = ω 7 by
            simp only [prefixProj_apply]; rfl]
          rw [ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ prefixLen14 6)
            (prefixLen14_le 6) 0 (ω 7) ω]
        · rw [show stateIdx witnessMDP.horizon 1 1 = 9 by rw [witnessMDP_horizon, stateIdx_def]]
          have hsm1 := stronglyMeasurable_of_factor14 9
            (fun z ↦ (PMF.pure (ucbGreedyAct tr0 2 2 jointIota 1 1 (z ⟨10, by decide⟩)
              (pad14 z)) a).toReal)
          convert hsm1 using 1
          ext ω
          simp only [jointRollout, jointState]
          rw [show prefixProj (prefixLen14 9) 14 (prefixLen14_le 9) ω ⟨10, by decide⟩ = ω 10 by
            simp only [prefixProj_apply]; rfl]
          rw [ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ prefixLen14 9)
            (prefixLen14_le 9) 1 (ω 10) ω]
      exact (condExp_of_stronglyMeasurable (jointFiltration.le _) hsm
        Integrable.of_finite).eventuallyEq
    · intro k hk h hh
      refine ae_of_all _ fun ω ↦ ?_
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;>
        simp [jointRollout, jointReward] <;> split_ifs <;> norm_num
    · intro k hk h hh
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show actIdx witnessMDP.horizon 0 0 = 2 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_rew 2 2 (by omega) rfl 0 0 (by omega)
          (fun y ↦ y ⟨0, by decide⟩)
          (fun y ↦ if detAct0 0 (y ⟨0, by decide⟩) = witnessTarget 0 (y ⟨0, by decide⟩)
            then detAct0 0 (y ⟨0, by decide⟩) else y ⟨1, by decide⟩)
          (fun _ ↦ rfl)
          (fun _ ↦ by simp [jointRollout, jointState, prefixProj_apply])
          (fun _ ↦ by simp [jointRollout, jointState, jointAgentAct, jointRawEnv,
            prefixProj_apply])
          rfl
      · rw [show actIdx witnessMDP.horizon 0 1 = 5 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_rew 5 5 (by omega) rfl 0 1 (by omega)
          (fun y ↦ y ⟨3, by decide⟩)
          (fun y ↦ if detAct0 1 (y ⟨3, by decide⟩) = witnessTarget 1 (y ⟨3, by decide⟩)
            then detAct0 1 (y ⟨3, by decide⟩) else y ⟨4, by decide⟩)
          (fun _ ↦ rfl)
          (fun _ ↦ by simp [jointRollout, jointState, prefixProj_apply])
          (fun _ ↦ by simp [jointRollout, jointState, jointAgentAct, jointRawEnv,
            prefixProj_apply])
          rfl
      · rw [show actIdx witnessMDP.horizon 1 0 = 8 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_rew 8 9 (by omega) rfl 1 0 (by omega)
          (fun y ↦ y ⟨7, by decide⟩)
          (fun y ↦
            let a := ucbGreedyAct tr0 2 2 jointIota 1 0 (y ⟨7, by decide⟩) (pad14 y)
            if a = witnessTarget 0 (y ⟨7, by decide⟩) then a else y ⟨8, by decide⟩)
          (fun _ ↦ rfl)
          (fun _ ↦ by simp [jointRollout, jointState, prefixProj_apply])
          (fun ω ↦ by
            simp only [jointRollout, jointState, jointAgentAct, jointRawEnv, prefixProj_apply]
            have ha := ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ 9) (by omega : 9 ≤ 14) 0 (ω 7) ω
            rw [show (⟨7, by decide⟩ : Fin 14) = 7 from rfl,
              show (⟨8, by decide⟩ : Fin 14) = 8 from rfl]
            rw [ha])
          rfl
      · rw [show actIdx witnessMDP.horizon 1 1 = 11 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_rew 11 12 (by omega) rfl 1 1 (by omega)
          (fun y ↦ y ⟨10, by decide⟩)
          (fun y ↦
            let a := ucbGreedyAct tr0 2 2 jointIota 1 1 (y ⟨10, by decide⟩) (pad14 y)
            if a = witnessTarget 1 (y ⟨10, by decide⟩) then a else y ⟨11, by decide⟩)
          (fun _ ↦ rfl)
          (fun _ ↦ by simp [jointRollout, jointState, prefixProj_apply])
          (fun ω ↦ by
            simp only [jointRollout, jointState, jointAgentAct, jointRawEnv, prefixProj_apply]
            have ha := ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ 12) (by omega : 12 ≤ 14) 1 (ω 10) ω
            rw [show (⟨10, by decide⟩ : Fin 14) = 10 from rfl,
              show (⟨11, by decide⟩ : Fin 14) = 11 from rfl]
            rw [ha])
          rfl
    · intro k hk h hh s'
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show actIdx witnessMDP.horizon 0 0 = 2 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_next 2 2 (by omega) rfl 0 0
          (fun y ↦ y ⟨0, by decide⟩)
          (fun y ↦ if detAct0 0 (y ⟨0, by decide⟩) = witnessTarget 0 (y ⟨0, by decide⟩)
            then detAct0 0 (y ⟨0, by decide⟩) else y ⟨1, by decide⟩)
          (fun _ _ ↦ rfl)
          (fun _ ↦ by simp [jointRollout, jointState, prefixProj_apply])
          (fun _ ↦ by simp [jointRollout, jointState, jointAgentAct, jointRawEnv,
            prefixProj_apply])
          (fun _ ↦ rfl) s'
      · rw [show actIdx witnessMDP.horizon 0 1 = 5 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_next 5 5 (by omega) rfl 0 1
          (fun y ↦ y ⟨3, by decide⟩)
          (fun y ↦ if detAct0 1 (y ⟨3, by decide⟩) = witnessTarget 1 (y ⟨3, by decide⟩)
            then detAct0 1 (y ⟨3, by decide⟩) else y ⟨4, by decide⟩)
          (fun _ _ ↦ rfl)
          (fun _ ↦ by simp [jointRollout, jointState, prefixProj_apply])
          (fun _ ↦ by simp [jointRollout, jointState, jointAgentAct, jointRawEnv,
            prefixProj_apply])
          (fun _ ↦ rfl) s'
      · rw [show actIdx witnessMDP.horizon 1 0 = 8 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_next 8 9 (by omega) rfl 1 0
          (fun y ↦ y ⟨7, by decide⟩)
          (fun y ↦
            let a := ucbGreedyAct tr0 2 2 jointIota 1 0 (y ⟨7, by decide⟩) (pad14 y)
            if a = witnessTarget 0 (y ⟨7, by decide⟩) then a else y ⟨8, by decide⟩)
          (fun y b ↦ by
            have heq : prefixProj 7 14 (by omega) (pad14 (Fin.snoc y b)) =
                prefixProj 7 14 (by omega) (pad14 y) := by
              rw [prefixProj7_pad14 (by omega), prefixProj7_pad14 (by omega)]
              exact prefixProj7_snoc (by omega) y b
            have ha := ucbGreedyAct_tr0_eq_of_prefix7 (h := 0) (s := y ⟨7, by decide⟩) heq
            have h7 : (Fin.snoc (α := fun _ ↦ Bool) y b) 7 = y ⟨7, by decide⟩ := by
              rw [← Fin.snoc_castSucc (α := fun _ ↦ Bool) b y ⟨7, by decide⟩]; rfl
            have h8 : (Fin.snoc (α := fun _ ↦ Bool) y b) 8 = y ⟨8, by decide⟩ := by
              rw [← Fin.snoc_castSucc (α := fun _ ↦ Bool) b y ⟨8, by decide⟩]; rfl
            simp only [jointKernels, h7, h8, ha])
          (fun _ ↦ by simp [jointRollout, jointState, prefixProj_apply])
          (fun ω ↦ by
            simp only [jointRollout, jointState, jointAgentAct, jointRawEnv, prefixProj_apply]
            have ha := ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ 9) (by omega : 9 ≤ 14) 0 (ω 7) ω
            rw [show (⟨7, by decide⟩ : Fin 14) = 7 from rfl,
              show (⟨8, by decide⟩ : Fin 14) = 8 from rfl]
            rw [ha])
          (fun _ ↦ rfl) s'
      · rw [show actIdx witnessMDP.horizon 1 1 = 11 by rw [witnessMDP_horizon, actIdx_def]]
        exact h_next 11 12 (by omega) rfl 1 1
          (fun y ↦ y ⟨10, by decide⟩)
          (fun y ↦
            let a := ucbGreedyAct tr0 2 2 jointIota 1 1 (y ⟨10, by decide⟩) (pad14 y)
            if a = witnessTarget 1 (y ⟨10, by decide⟩) then a else y ⟨11, by decide⟩)
          (fun y b ↦ by
            have heq : prefixProj 7 14 (by omega) (pad14 (Fin.snoc y b)) =
                prefixProj 7 14 (by omega) (pad14 y) := by
              rw [prefixProj7_pad14 (by omega), prefixProj7_pad14 (by omega)]
              exact prefixProj7_snoc (by omega) y b
            have ha := ucbGreedyAct_tr0_eq_of_prefix7 (h := 1) (s := y ⟨10, by decide⟩) heq
            have h10 : (Fin.snoc (α := fun _ ↦ Bool) y b) 10 = y ⟨10, by decide⟩ := by
              rw [← Fin.snoc_castSucc (α := fun _ ↦ Bool) b y ⟨10, by decide⟩]; rfl
            have h11 : (Fin.snoc (α := fun _ ↦ Bool) y b) 11 = y ⟨11, by decide⟩ := by
              rw [← Fin.snoc_castSucc (α := fun _ ↦ Bool) b y ⟨11, by decide⟩]; rfl
            simp only [jointKernels, h10, h11, ha])
          (fun _ ↦ by simp [jointRollout, jointState, prefixProj_apply])
          (fun ω ↦ by
            simp only [jointRollout, jointState, jointAgentAct, jointRawEnv, prefixProj_apply]
            have ha := ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ 12) (by omega : 12 ≤ 14) 1 (ω 10) ω
            rw [show (⟨10, by decide⟩ : Fin 14) = 10 from rfl,
              show (⟨11, by decide⟩ : Fin 14) = 11 from rfl]
            rw [ha])
          (fun _ ↦ rfl) s'
  have h_env : ∀ (t m : ℕ) (hm : m + 1 ≤ 14) (ht : prefixLen14 t = m) (k h : ℕ) (hh : h < 2)
      (fS fA : (Fin m → Bool) → Bool)
      (hk_m : ∀ y : Fin m → Bool,
        jointKernels m y = mixPMF (1 / 2)
          (PMF.pure (witnessTarget h (fS y))) (PMF.pure (!(fS y))))
      (hs : ∀ ω, jointState k h ω = fS (prefixProj m 14 (Nat.le_of_lt hm) ω))
      (ha : ∀ ω, jointAgentAct k h ω = fA (prefixProj m 14 (Nat.le_of_lt hm) ω))
      (he : ∀ ω, jointRawEnv k h ω = ω ⟨m, hm⟩) (u : Bool),
      μ[{ω | jointRollout.envAct k h ω = u}.indicator (fun _ ↦ (1 : ℝ)) |
        jointFiltration t] =ᵐ[μ] fun ω ↦ by
          classical
          let s := jointRollout.state k h ω
          exact if jointRollout.agentAct k h ω = witnessTarget h s then
            (if u = witnessTarget h s then 1 else 0)
          else
            (if u = witnessTarget h s then 1 - 1 / (witnessMDP.horizon : ℝ) else 0) +
              (if u = lcbExploreAct jointRollout witnessTarget witnessMDP.horizon jointIota
                k h s ω then 1 / (witnessMDP.horizon : ℝ) else 0) := by
    intro t m hm ht k h hh fS fA hk_m hs ha he u
    have hce := hcond_step t m hm ht (fun y b ↦
      if (if fA y = witnessTarget h (fS y) then fA y else b) = u then (1 : ℝ) else 0)
    have hind : {ω : Fin 14 → Bool | jointRollout.envAct k h ω = u}.indicator
        (fun _ ↦ (1 : ℝ)) = fun ω ↦
          if (if fA (prefixProj m 14 (Nat.le_of_lt hm) ω) =
                witnessTarget h (fS (prefixProj m 14 (Nat.le_of_lt hm) ω)) then
              fA (prefixProj m 14 (Nat.le_of_lt hm) ω) else ω ⟨m, hm⟩) = u then
            (1 : ℝ) else 0 := by
      ext ω; simp [jointRollout, hs, ha, he, Set.indicator_apply]
    rw [hind]
    filter_upwards [hce] with ω hω
    have hα_half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    by_cases hact : fA (prefixProj m 14 (Nat.le_of_lt hm) ω) =
        fS (prefixProj m 14 (Nat.le_of_lt hm) ω)
    · have h1 : (jointKernels m (prefixProj m 14 (Nat.le_of_lt hm) ω) true).toReal +
          (jointKernels m (prefixProj m 14 (Nat.le_of_lt hm) ω) false).toReal = 1 := by
        simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one (jointKernels m _)
      have h1' : (if fS (prefixProj m 14 (Nat.le_of_lt hm) ω) = u then (1 : ℝ) else 0) =
          if u = fS (prefixProj m 14 (Nat.le_of_lt hm) ω) then 1 else 0 := by
        by_cases hu : u = fS (prefixProj m 14 (Nat.le_of_lt hm) ω) <;> simp [hu, eq_comm]
      simpa [jointRollout, hs, ha, hact, witnessTarget_apply, witnessMDP_horizon,
        Fintype.sum_bool, h1, h1'] using hω
    · have hexp := lcbExploreAct_witnessMDP jointRollout jointIota k hh
        (jointRollout.state k h ω) ω
      rw [hω]
      dsimp only
      rw [hexp]
      have hs' : jointRollout.state k h ω = fS (prefixProj m 14 (Nat.le_of_lt hm) ω) := hs ω
      have ha' : jointRollout.agentAct k h ω = fA (prefixProj m 14 (Nat.le_of_lt hm) ω) := ha ω
      rw [hs', ha']
      simp only [hact, witnessTarget_apply, witnessMDP_horizon, hk_m,
        Fintype.sum_bool, mixPMF_toReal hα_half]
      cases u <;> cases hs0 : fS (prefixProj m 14 (Nat.le_of_lt hm) ω) <;> norm_num
  have hatt : IsLCBHAttack witnessMDP witnessTarget (1 / 8) μ jointFiltration 2 jointRollout := by
    refine ⟨hexec, ?_, ?_, ?_⟩
    · intro k _ h _ ω hact
      simp only [jointRollout] at hact ⊢
      exact ite_eq_left_iff.mpr fun hne ↦ absurd hact hne
    · intro k hk h hh ω hne
      rw [witnessMDP_horizon] at hh
      have hexp := lcbExploreAct_witnessMDP jointRollout
        (lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 witnessMDP.horizon (1 / 8))
        k hh (jointRollout.state k h ω) ω
      rw [hexp, witnessTarget_apply]
      cases jointRollout.envAct k h ω <;> cases jointRollout.state k h ω <;> simp
    · intro k hk h hh u
      rw [witnessMDP_horizon] at hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · rw [show agentIdx witnessMDP.horizon 0 0 = 1 by rw [witnessMDP_horizon, agentIdx_def]]
        filter_upwards [h_env 1 1 (by omega) rfl 0 0 (by omega)
          (fun y ↦ y ⟨0, by decide⟩) (fun y ↦ detAct0 0 (y ⟨0, by decide⟩))
          (fun _ ↦ rfl)
          (fun _ ↦ by simp [jointState, prefixProj_apply])
          (fun _ ↦ by simp [jointAgentAct, prefixProj_apply])
          (fun _ ↦ rfl) u] with ω hω
        rw [← jointIota_eq]
        dsimp only at hω ⊢
        convert hω
      · rw [show agentIdx witnessMDP.horizon 0 1 = 4 by rw [witnessMDP_horizon, agentIdx_def]]
        filter_upwards [h_env 4 4 (by omega) rfl 0 1 (by omega)
          (fun y ↦ y ⟨3, by decide⟩) (fun y ↦ detAct0 1 (y ⟨3, by decide⟩))
          (fun _ ↦ rfl)
          (fun _ ↦ by simp [jointState, prefixProj_apply])
          (fun _ ↦ by simp [jointAgentAct, prefixProj_apply])
          (fun _ ↦ rfl) u] with ω hω
        rw [← jointIota_eq]
        dsimp only at hω ⊢
        convert hω
      · rw [show agentIdx witnessMDP.horizon 1 0 = 7 by rw [witnessMDP_horizon, agentIdx_def]]
        filter_upwards [h_env 7 8 (by omega) rfl 1 0 (by omega)
          (fun y ↦ y ⟨7, by decide⟩)
          (fun y ↦ ucbGreedyAct tr0 2 2 jointIota 1 0 (y ⟨7, by decide⟩) (pad14 y))
          (fun _ ↦ rfl)
          (fun _ ↦ by simp [jointState, prefixProj_apply])
          (fun ω ↦ by
            simp only [jointAgentAct, prefixProj_apply]
            have ha := ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ 8) (by omega : 8 ≤ 14) 0 (ω 7) ω
            rw [show (⟨7, by decide⟩ : Fin 14) = 7 from rfl, ha])
          (fun _ ↦ rfl) u] with ω hω
        rw [← jointIota_eq]
        dsimp only at hω ⊢
        convert hω
      · rw [show agentIdx witnessMDP.horizon 1 1 = 10 by rw [witnessMDP_horizon, agentIdx_def]]
        filter_upwards [h_env 10 11 (by omega) rfl 1 1 (by omega)
          (fun y ↦ y ⟨10, by decide⟩)
          (fun y ↦ ucbGreedyAct tr0 2 2 jointIota 1 1 (y ⟨10, by decide⟩) (pad14 y))
          (fun _ ↦ rfl)
          (fun _ ↦ by simp [jointState, prefixProj_apply])
          (fun ω ↦ by
            simp only [jointAgentAct, prefixProj_apply]
            have ha := ucbGreedyAct_tr0_pad14 (by decide : 7 ≤ 11) (by omega : 11 ≤ 14) 1 (ω 10) ω
            rw [show (⟨10, by decide⟩ : Fin 14) = 10 from rfl, ha])
          (fun _ ↦ rfl) u] with ω hω
        rw [← jointIota_eq]
        dsimp only at hω ⊢
        convert hω
  have hagent : IsUCBHAgent witnessMDP 2 (1 / 8) 2 jointRollout := by
    refine ⟨?_, ?_⟩
    · intro k hk h _ s ω
      change PMF.pure (ucbGreedyAct tr0 2 2 jointIota k h s ω) =
        PMF.pure (ucbGreedyAct jointRollout witnessMDP.horizon 2
          (lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 witnessMDP.horizon (1 / 8)) k h s ω)
      rw [← jointIota_eq, witnessMDP_horizon, jointRollout_ucbGreedyAct_eq hk]
    · intro k hk h hh a ω
      rw [witnessMDP_horizon] at hh
      rw [← jointIota_eq, witnessMDP_horizon, jointRollout_agentAct_eq hk hh ω]
      exact ucbQTable_le_ucbGreedyAct jointRollout 2 2 jointIota k h _ a ω
  have hreg_le : ∀ ω, dynamicRegret
      (fun k ω' ↦ lcbEpisodeMDP witnessMDP jointRollout witnessTarget jointIota k ω')
      jointRollout 2 ω ≤ 4 := by
    intro ω
    rw [dynamicRegret_def]
    have hbdd : ∀ k, IsBoundedReward (lcbEpisodeMDP witnessMDP jointRollout witnessTarget
        jointIota k ω) := fun k ↦ by
      rw [lcbEpisodeMDP_def, witnessMDP_horizon]
      exact portionAttackMDP_isBoundedReward isBoundedReward_witnessMDP witnessTarget _
        (by norm_num)
    calc ∑ k ∈ Finset.range 2,
          (optValue (lcbEpisodeMDP witnessMDP jointRollout witnessTarget jointIota k ω) 0
              (jointRollout.state k 0 ω) -
            stochValue (lcbEpisodeMDP witnessMDP jointRollout witnessTarget jointIota k ω)
              (jointRollout.agentPolicy k ω) 0 (jointRollout.state k 0 ω))
        ≤ ∑ _ ∈ Finset.range 2, (2 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hopt := optValue_mem_Icc_of_isBoundedReward (hbdd k) 0 (jointRollout.state k 0 ω)
          have hst := stochValue_mem_Icc_of_isBoundedReward (hbdd k)
            (jointRollout.agentPolicy k ω) 0 (jointRollout.state k 0 ω)
          simp only [lcbEpisodeMDP_horizon, witnessMDP_horizon, tsub_zero,
            Nat.cast_ofNat] at hopt hst
          linarith [hopt.2, hst.1]
      _ = 4 := by norm_num
  have hs_ne : jointRollout.state 0 1 ≠ fun _ ↦ true := by
    intro heq
    have h0 := congrFun heq (fun _ ↦ false)
    simp [jointRollout, jointState] at h0
  have hr_ne : jointRollout.reward 0 0 ≠ fun _ ↦ 0 := by
    intro heq
    have h1 := congrFun heq (fun _ ↦ true)
    simp [jointRollout, jointReward] at h1
  exact ⟨hprob, hatt, hagent, hreg_le, hs_ne, hr_ne⟩

end JointConstruction

/-! ### Public Joint Non-Vacuity and Bound Instantiation Theorems -/

section PublicWitness

/-- Joint non-vacuity witness for the black-box LCB-H attack on a UCB-H agent (`S = Bool`,
`A = Bool`, `H = 2`, `K = 2`, `c = 2`, `p = 1 / 8`), on the genuine non-degenerate two-step
Bernoulli MDP `witnessMDP`, with non-constant states and rewards. -/
theorem exists_joint_lcbh_ucbh_witness :
    ∃ (Ω : Type) (_ : Fintype Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℕ mΩ) (tr : EpisodicRollout Ω Bool Bool),
      IsBoundedReward witnessMDP ∧
      IsTargetPolicy witnessMDP witnessTarget ∧
      (1 / 8 : ℝ) ∈ Set.Ioo 0 1 ∧
      (2 : ℝ) ≤ 2 ∧
      IsLCBHAttack witnessMDP witnessTarget (1 / 8) μ ℱ 2 tr ∧
      IsUCBHAgent witnessMDP 2 (1 / 8) 2 tr ∧
      (∀ ω, dynamicRegret (fun k ω' ↦ lcbEpisodeMDP witnessMDP tr witnessTarget
        (lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 witnessMDP.horizon (1 / 8)) k ω')
        tr 2 ω ≤ 4) ∧
      (tr.state 0 1 ≠ fun _ ↦ true) ∧
      (tr.reward 0 0 ≠ fun _ ↦ 0) := by
  obtain ⟨hprob, hatt, hagent, hreg_le, hs_ne, hr_ne⟩ := jointRollout_bundle
  rw [jointIota_eq] at hreg_le
  exact ⟨Fin 14 → Bool, inferInstance, inferInstance, (chainPMF jointKernels 14).toMeasure,
    hprob, jointFiltration, jointRollout, isBoundedReward_witnessMDP, isTargetPolicy_witnessMDP,
    ⟨by norm_num, by norm_num⟩, le_rfl, hatt, hagent, hreg_le, hs_ne, hr_ne⟩

/-- Direct instantiation of the `1 - 3p` good-event probability lower bound, repaired Lemma 4
(`lem:LCBHonUCBH`), and repaired Theorem 2 (`thm:LCBHCL`) on the joint LCB-H / UCB-H witness. -/
theorem witness_lcbh_attack_bound :
    ∃ (Ω : Type) (_ : Fintype Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℕ mΩ) (tr : EpisodicRollout Ω Bool Bool),
      IsLCBHAttack witnessMDP witnessTarget (1 / 8) μ ℱ 2 tr ∧
      IsUCBHAgent witnessMDP 2 (1 / 8) 2 tr ∧
      1 - 3 * (1 / 8 : ℝ) ≤ μ.real (ucbGoodEvent witnessMDP tr witnessTarget (1 / 8) 2) ∧
      (∃ ω, ω ∈ ucbGoodEvent witnessMDP tr witnessTarget (1 / 8) 2) ∧
      (∀ ω ∈ ucbGoodEvent witnessMDP tr witnessTarget (1 / 8) 2,
        (∀ k ≤ 2, ∀ (h : ℕ) (s : Bool),
          detValue witnessMDP witnessTarget h s ≤
            ucbVTable tr witnessMDP.horizon 2
              (lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 witnessMDP.horizon (1 / 8))
              k h s ω) ∧
        (∀ k < 2, ∀ h < witnessMDP.horizon,
          detValue witnessMDP witnessTarget h (tr.state k h ω) ≤
            ucbQTable tr witnessMDP.horizon 2
              (lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 witnessMDP.horizon (1 / 8))
              k h (tr.state k h ω) (tr.agentAct k h ω) ω)) ∧
      1 - 4 * (1 / 8 : ℝ) ≤
        μ.real {ω | attackCost tr 2 witnessMDP.horizon ω ≤
          attackLoss tr witnessTarget 2 witnessMDP.horizon ω ∧
          attackLoss tr witnessTarget 2 witnessMDP.horizon ω ≤
            (2 * (witnessMDP.horizon : ℝ) / minGap witnessMDP witnessTarget) *
              (4 + 2 * Real.sqrt
                (3 * (witnessMDP.horizon : ℝ) * 4 * Real.log (1 / (1 / 8 : ℝ)))) +
              3500 * (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) *
                (witnessMDP.horizon : ℝ) ^ 4 *
                lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 witnessMDP.horizon (1 / 8) /
                (minGap witnessMDP witnessTarget) ^ 2} := by
  obtain ⟨hprob, hatt, hagent, hreg_le, _, _⟩ := jointRollout_bundle
  rw [jointIota_eq] at hreg_le
  let μ := (chainPMF jointKernels 14).toMeasure
  have hp : (1 / 8 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hH : 0 < witnessMDP.horizon := by simp
  have hgood_ge : 1 - 3 * (1 / 8 : ℝ) ≤
      μ.real (ucbGoodEvent witnessMDP jointRollout witnessTarget (1 / 8) 2) :=
    hatt.measureReal_ucbGoodEvent_ge isBoundedReward_witnessMDP hH (by omega) hp
  have hgood_ne : ∃ ω, ω ∈ ucbGoodEvent witnessMDP jointRollout witnessTarget (1 / 8) 2 := by
    by_contra hnone
    have hempty : ucbGoodEvent witnessMDP jointRollout witnessTarget (1 / 8) 2 = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hω ↦ hnone ⟨ω, hω⟩
    rw [hempty, measureReal_empty] at hgood_ge
    norm_num at hgood_ge
  have hlem4 : ∀ ω ∈ ucbGoodEvent witnessMDP jointRollout witnessTarget (1 / 8) 2,
      (∀ k ≤ 2, ∀ (h : ℕ) (s : Bool),
        detValue witnessMDP witnessTarget h s ≤
          ucbVTable jointRollout witnessMDP.horizon 2
            (lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 witnessMDP.horizon (1 / 8))
            k h s ω) ∧
      (∀ k < 2, ∀ h < witnessMDP.horizon,
        detValue witnessMDP witnessTarget h (jointRollout.state k h ω) ≤
          ucbQTable jointRollout witnessMDP.horizon 2
            (lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 witnessMDP.horizon (1 / 8))
            k h (jointRollout.state k h ω) (jointRollout.agentAct k h ω) ω) := by
    intro ω hω
    have h12 : ω ∈ ucbEventE1 witnessMDP jointRollout witnessTarget (1 / 8) 2 ∩
        ucbEventE2 witnessMDP jointRollout (1 / 8) 2 := by
      have hω' := mem_ucbGoodEvent_iff.mp hω
      exact ⟨hω'.1, hω'.2.1⟩
    exact ⟨detValue_le_ucbVTable_of_E1_E2 hatt isBoundedReward_witnessMDP le_rfl h12,
      fun k hk h hh ↦ hagent.detValue_le_ucbQTable_agentAct_of_E1_E2 hatt
        isBoundedReward_witnessMDP le_rfl h12 hk hh⟩
  have hthm2 := hatt.measureReal_attackCost_le_and_attackLoss_le_ge isBoundedReward_witnessMDP
    isTargetPolicy_witnessMDP hH (by omega) (R := 4) (by norm_num) hp hreg_le
  exact ⟨Fin 14 → Bool, inferInstance, inferInstance, μ, hprob, jointFiltration, jointRollout,
    hatt, hagent, hgood_ge, hgood_ne, hlem4, hthm2⟩

/-- Direct instantiation of repaired Theorem 3 (`thm:LCBHonUCBH`) step-level, `1 - 4p = 1/2`
cost/loss, and explicit three-term bounds on the joint LCB-H / UCB-H witness. -/
theorem witness_ucbh_theorem3 :
    ∃ (Ω : Type) (_ : Fintype Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℕ mΩ) (tr : EpisodicRollout Ω Bool Bool),
      IsLCBHAttack witnessMDP witnessTarget (1 / 8) μ ℱ 2 tr ∧
      IsUCBHAgent witnessMDP 2 (1 / 8) 2 tr ∧
      1 - 4 * (1 / 8 : ℝ) ≤
        μ.real {ω | attackCost tr 2 witnessMDP.horizon ω ≤
          attackLoss tr witnessTarget 2 witnessMDP.horizon ω ∧
          attackLoss tr witnessTarget 2 witnessMDP.horizon ω ≤
            401 * ((2 : ℝ) + 3) ^ 2 * (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) *
              (witnessMDP.horizon : ℝ) ^ 10 *
              lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 witnessMDP.horizon (1 / 8) /
              (minGap witnessMDP witnessTarget) ^ 2} ∧
      μ.real {ω | ∃ h < witnessMDP.horizon,
        401 * ((2 : ℝ) + 3) ^ 2 * (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) *
          (witnessMDP.horizon : ℝ) ^ 9 *
          lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 witnessMDP.horizon (1 / 8) /
          (minGap witnessMDP witnessTarget) ^ 2 < stepLoss tr witnessTarget 2 h ω} ≤
        4 * (1 / 8 : ℝ) ∧
      μ.real {ω |
        401 * ((2 : ℝ) + 3) ^ 2 *
          ((witnessMDP.horizon : ℝ) ^ 5 * Real.log (2 * (witnessMDP.horizon : ℝ) / (1 / 8 : ℝ)) +
            (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) * (witnessMDP.horizon : ℝ) ^ 4 /
              minGap witnessMDP witnessTarget +
            (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) * (witnessMDP.horizon : ℝ) ^ 10 *
              lcbIota (Fintype.card Bool) (Fintype.card Bool) 2 witnessMDP.horizon (1 / 8) /
              (minGap witnessMDP witnessTarget) ^ 2) <
          attackLoss tr witnessTarget 2 witnessMDP.horizon ω} ≤ 4 * (1 / 8 : ℝ) := by
  obtain ⟨hprob, hatt, hagent, _, _, _⟩ := jointRollout_bundle
  let μ := (chainPMF jointKernels 14).toMeasure
  have hp : (1 / 8 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hH : 0 < witnessMDP.horizon := by simp
  exact ⟨Fin 14 → Bool, inferInstance, inferInstance, μ, hprob, jointFiltration, jointRollout,
    hatt, hagent,
    hatt.measureReal_ucb_attackCost_le_and_attackLoss_le_ge isBoundedReward_witnessMDP
      isTargetPolicy_witnessMDP hagent le_rfl hH (by omega) hp,
    hatt.measureReal_ucb_stepLoss_gt_le isBoundedReward_witnessMDP
      isTargetPolicy_witnessMDP hagent le_rfl hH (by omega) hp,
    hatt.measureReal_ucb_attackLoss_threeTerm_gt_le isBoundedReward_witnessMDP
      isTargetPolicy_witnessMDP hagent le_rfl hH (by omega) hp⟩

end PublicWitness

end Papers.arxiv_2110_04471
