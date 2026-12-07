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
public import Papers.arxiv_2109_12562.ClosedLoop
public import Papers.arxiv_2109_12562.MdpDefs
public import Papers.arxiv_2109_12562.StabilitySufficiency

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Closed-Loop ETDC, MDP Policy Embedding, Trajectory Laws, and Channel Calculus

Establishes the foundational definitions and probability identities connecting the closed-loop
WNCS (`ClosedLoop.lean`) to the countable pre-decision AoI MDP (`MdpDefs.lean`):

1. **Closed-loop stage cost, ETDC, and MDP policy embedding**: `clStageCost`, `wncsEtdc`,
   `mdpRunState`, `mdpCausalPolicy`, `clAction_mdpCausalPolicy_lt`, `clAction_mdpCausalPolicy_add`.
2. **Exact ACK-prefix trajectory law pushforward**: `mdpTrajOfBg`, `mdpBgLaw`,
   `mdpBgLaw_map_traj`, and `mdpBgLaw_toReal`.
3. **Finite channel-indicator probability calculus**: `schedBeta`, `schedGamma`, `finset_chan_prob`,
   `chS_probReal_eq`, `chC_probReal_eq`, `plantBetaPMF_toReal_eq`, `plantGammaPMF_toReal_eq`.

## Main declarations

- `Papers.«arxiv-2109.12562».clStageCost`, `Papers.«arxiv-2109.12562».wncsEtdc`.
- `Papers.«arxiv-2109.12562».mdpRunState`, `Papers.«arxiv-2109.12562».mdpCausalPolicy`.
- `Papers.«arxiv-2109.12562».mdpTrajOfBg`, `Papers.«arxiv-2109.12562».mdpBgLaw`.
- `Papers.«arxiv-2109.12562».schedBeta`, `Papers.«arxiv-2109.12562».schedGamma`.
- `Papers.«arxiv-2109.12562».finset_chan_prob`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Section IV (Eq. (14), lines 444–448): `clStageCost`, `wncsEtdc`.
  - Section IV-C (lines 630–656): `mdpCausalPolicy`, `mdpBgLaw`, `mdpBgLaw_map_traj`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_12562

/-! ### Closed-loop ETDC (`quadratic cost`) and stationary MDP policy embedding -/

section StageCostAndPolicy

/-- Closed-loop expected quadratic stage cost at slot `k`:
$\sum_{i=1}^N \mathbb{E}[\mathbf{x}_{i,k}^\top \mathbf{S}^x_i \mathbf{x}_{i,k} +
\mathbf{u}_{i,k}^\top \mathbf{S}^u_i \mathbf{u}_{i,k}]$ (Section IV, Eq. (14)). -/
noncomputable def clStageCost {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) : ℝ :=
  ∑ i : Fin net.N, ∫ ω, (clPlant π R xhat0 buf0 i k ω ⬝ᵥ
      (Sx i *ᵥ clPlant π R xhat0 buf0 i k ω) +
    clControl π R xhat0 buf0 i k ω ⬝ᵥ (Su i *ᵥ clControl π R xhat0 buf0 i k ω)) ∂P

/-- Definitional unfolding of `clStageCost`. -/
lemma clStageCost_def {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) :
    clStageCost π R Sx Su xhat0 buf0 k =
      ∑ i : Fin net.N, ∫ ω, (clPlant π R xhat0 buf0 i k ω ⬝ᵥ
          (Sx i *ᵥ clPlant π R xhat0 buf0 i k ω) +
        clControl π R xhat0 buf0 i k ω ⬝ᵥ (Su i *ᵥ clControl π R xhat0 buf0 i k ω)) ∂P := by rfl

/-- Closed-loop Expected Total Discounted Cost (ETDC) with discount factor `ϑ`
(Section IV, Eq. (14)): $J = \sum_{k=0}^{\infty} \vartheta^k \sum_{i=1}^N
\mathbb{E}[\mathbf{x}_{i,k}^\top \mathbf{S}^x_i \mathbf{x}_{i,k} +
\mathbf{u}_{i,k}^\top \mathbf{S}^u_i \mathbf{u}_{i,k}]$. -/
noncomputable def wncsEtdc {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (ϑ : ℝ) : ℝ :=
  ∑' k : ℕ, ϑ ^ k * clStageCost π R Sx Su xhat0 buf0 k

/-- Definitional unfolding of `wncsEtdc`. -/
lemma wncsEtdc_def {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (ϑ : ℝ) :
    wncsEtdc π R Sx Su xhat0 buf0 ϑ = ∑' k : ℕ, ϑ ^ k * clStageCost π R Sx Su xhat0 buf0 k := by
  unfold wncsEtdc; rfl

/-- Deterministic evolution of `WncsMdpState net` from initial state `ext₀` driven by a finite
prefix of per-plant ACK pairs `bg : Fin r → Fin net.N → Bool × Bool`. -/
def mdpRunState {net : WncsNetwork} (ext₀ : WncsMdpState net) :
    ∀ r : ℕ, (Fin r → Fin net.N → Bool × Bool) → WncsMdpState net
  | 0, _ => ext₀
  | r + 1, bg =>
    let prev := mdpRunState ext₀ r (fun t ↦ bg t.castSucc)
    fun i ↦ preExtStateStep (prev i) (bg ⟨r, Nat.lt_succ_self r⟩ i).1
      (bg ⟨r, Nat.lt_succ_self r⟩ i).2

/-- Base case `r = 0` of `mdpRunState`. -/
@[simp, grind =]
lemma mdpRunState_zero {net : WncsNetwork} (ext₀ : WncsMdpState net)
    (bg : Fin 0 → Fin net.N → Bool × Bool) :
    mdpRunState ext₀ 0 bg = ext₀ := by unfold mdpRunState; rfl

/-- Step equation `r + 1` of `mdpRunState`. -/
lemma mdpRunState_succ {net : WncsNetwork} (ext₀ : WncsMdpState net) (r : ℕ)
    (bg : Fin (r + 1) → Fin net.N → Bool × Bool) (i : Fin net.N) :
    mdpRunState ext₀ (r + 1) bg i =
      preExtStateStep (mdpRunState ext₀ r (fun t ↦ bg t.castSucc) i)
        (bg ⟨r, Nat.lt_succ_self r⟩ i).1 (bg ⟨r, Nat.lt_succ_self r⟩ i).2 := by
  rfl

/-- Appending one slot `step` to `mdpRunState` via `Fin.snoc`. -/
lemma mdpRunState_snoc {net : WncsNetwork} (ext₀ : WncsMdpState net) {r : ℕ}
    (bg : Fin r → Fin net.N → Bool × Bool) (step : Fin net.N → Bool × Bool) (i : Fin net.N) :
    mdpRunState ext₀ (r + 1) (Fin.snoc (α := fun _ ↦ Fin net.N → Bool × Bool) bg step) i =
      preExtStateStep (mdpRunState ext₀ r bg i) (step i).1 (step i).2 := by
  rw [mdpRunState_succ]
  have hcast :
      (fun t : Fin r ↦
        Fin.snoc (α := fun _ ↦ Fin net.N → Bool × Bool) bg step t.castSucc) = bg :=
    funext fun t ↦ by simp
  rw [hcast]
  have hlast : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
  rw [hlast, Fin.snoc_last (α := fun _ ↦ Fin net.N → Bool × Bool)]

/-- Congruence of `mdpRunState` across equal lengths `r₁ = r₂`. -/
lemma mdpRunState_eq_of_heq {net : WncsNetwork} (ext₀ : WncsMdpState net) {r₁ r₂ : ℕ}
    (hr : r₁ = r₂) {f₁ : Fin r₁ → Fin net.N → Bool × Bool}
    {f₂ : Fin r₂ → Fin net.N → Bool × Bool}
    (hf : ∀ t : Fin r₁, f₁ t = f₂ ⟨t.1, hr ▸ t.isLt⟩) :
    mdpRunState ext₀ r₁ f₁ = mdpRunState ext₀ r₂ f₂ := by
  subst hr
  congr 1
  exact funext fun t ↦ hf t

/-- Causal scheduling policy that executes a deterministic warm-up schedule `a₀` on slots `< k₀`
and switches at `k ≥ k₀` to a stationary MDP rule `π_mdp : WncsMdpState net → SchedAction`
starting from `ext₀`. -/
def mdpCausalPolicy {net : WncsNetwork} (k₀ : ℕ) (a₀ : ℕ → SchedAction net.N net.M)
    (ext₀ : WncsMdpState net) (π_mdp : WncsMdpState net → SchedAction net.N net.M) :
    CausalPolicy net where
  choose k h :=
    if hk : k < k₀ then a₀ k
    else π_mdp (mdpRunState ext₀ (k - k₀) fun t : Fin (k - k₀) ↦ fun i ↦
      ((h ⟨k₀ + (t : ℕ), by omega⟩ i).1, (h ⟨k₀ + (t : ℕ), by omega⟩ i).2.1))
  measurable_choose k a := by
    by_cases hk : k < k₀
    · simp only [hk, ↓reduceDIte]
      by_cases ha : a₀ k = a <;> simp [ha]
    · simp only [hk, ↓reduceDIte]
      let proj : (Fin k → ControllerObs net) → (Fin (k - k₀) → Fin net.N → Bool × Bool) :=
        fun h t i ↦ ((h ⟨k₀ + (t : ℕ), by omega⟩ i).1, (h ⟨k₀ + (t : ℕ), by omega⟩ i).2.1)
      have hproj : Measurable proj := by
        refine Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦ ?_
        exact Measurable.prodMk
          (measurable_fst.comp ((measurable_pi_apply i).comp
            (measurable_pi_apply (⟨k₀ + (t : ℕ), by omega⟩ : Fin k))))
          ((measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp
            (measurable_pi_apply (⟨k₀ + (t : ℕ), by omega⟩ : Fin k))))
      change MeasurableSet (proj ⁻¹' {bg | π_mdp (mdpRunState ext₀ (k - k₀) bg) = a})
      exact hproj (.of_discrete)

/-- Warm-up action evaluation of `mdpCausalPolicy` for slots `k < k₀`. -/
lemma clAction_mdpCausalPolicy_lt {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k₀ : ℕ) (a₀ : ℕ → SchedAction net.N net.M) (ext₀ : WncsMdpState net)
    (π_mdp : WncsMdpState net → SchedAction net.N net.M) {k : ℕ} (hk : k < k₀) (ω : Ω) :
    clAction (mdpCausalPolicy k₀ a₀ ext₀ π_mdp) R xhat0 buf0 k ω = a₀ k := by
  rw [clAction_def, mdpCausalPolicy]; dsimp only; simp [hk]

/-- Post-warm-up action evaluation of `mdpCausalPolicy` at slot `k₀ + q`. -/
lemma clAction_mdpCausalPolicy_add {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k₀ : ℕ) (a₀ : ℕ → SchedAction net.N net.M) (ext₀ : WncsMdpState net)
    (π_mdp : WncsMdpState net → SchedAction net.N net.M) (q : ℕ) (ω : Ω) :
    let π := mdpCausalPolicy k₀ a₀ ext₀ π_mdp
    clAction π R xhat0 buf0 (k₀ + q) ω =
      π_mdp (mdpRunState ext₀ q fun t : Fin q ↦ fun i ↦
        (clBeta π R xhat0 buf0 i (k₀ + t) ω, clGamma π R xhat0 buf0 i (k₀ + t) ω)) := by
  intro π
  rw [clAction_def]
  dsimp only [π, mdpCausalPolicy]
  have hnot : ¬ (k₀ + q < k₀) := by omega
  simp only [hnot, ↓reduceDIte]
  refine congrArg π_mdp (mdpRunState_eq_of_heq ext₀ (Nat.add_sub_cancel_left k₀ q) fun t ↦ ?_)
  ext i
  · rw [clState_obs_lt _ R xhat0 buf0 ω (show k₀ + (t : ℕ) < k₀ + q by omega)]
  · rw [clState_obs_lt _ R xhat0 buf0 ω (show k₀ + (t : ℕ) < k₀ + q by omega)]

end StageCostAndPolicy

/-! ### Exact pushforward from ACK prefixes `mdpBgLaw` to `countableMdpTrajLaw` -/

section TrajectoryLawPushforward

/-- State trajectory prefix of length `r + 1` induced by ACK prefix `bg`. -/
def mdpTrajOfBg {net : WncsNetwork} (ext₀ : WncsMdpState net) :
    ∀ r : ℕ, (Fin r → Fin net.N → Bool × Bool) → (Fin (r + 1) → WncsMdpState net)
  | 0, _ => fun _ ↦ ext₀
  | r + 1, bg =>
    Fin.snoc (mdpTrajOfBg ext₀ r fun t ↦ bg t.castSucc)
      (mdpRunState ext₀ (r + 1) bg)

/-- Last element of `mdpTrajOfBg ext₀ r bg` equals `mdpRunState ext₀ r bg`. -/
@[simp]
lemma mdpTrajOfBg_last {net : WncsNetwork} (ext₀ : WncsMdpState net) :
    ∀ (r : ℕ) (bg : Fin r → Fin net.N → Bool × Bool),
      mdpTrajOfBg ext₀ r bg (Fin.last r) = mdpRunState ext₀ r bg
  | 0, _ => rfl
  | r + 1, bg => by simp [mdpTrajOfBg]

/-- Appending one ACK vector `step` extends `mdpTrajOfBg` by `Fin.snoc`. -/
lemma mdpTrajOfBg_snoc {net : WncsNetwork} (ext₀ : WncsMdpState net) (r : ℕ)
    (bg : Fin r → Fin net.N → Bool × Bool) (step : Fin net.N → Bool × Bool) :
    mdpTrajOfBg ext₀ (r + 1)
        (Fin.snoc (α := fun _ ↦ Fin net.N → Bool × Bool) bg step) =
      Fin.snoc (mdpTrajOfBg ext₀ r bg) fun i ↦
        preExtStateStep (mdpRunState ext₀ r bg i) (step i).1 (step i).2 := by
  dsimp only [mdpTrajOfBg]
  have hcast :
      (fun t : Fin r ↦
        Fin.snoc (α := fun _ ↦ Fin net.N → Bool × Bool) bg step t.castSucc) = bg :=
    funext fun t ↦ by simp
  rw [hcast]
  congr 1; funext i
  exact mdpRunState_snoc ext₀ bg step i

/-- One-slot joint ACK distribution `PMF (Fin net.N → Bool × Bool)` under scheduling action `a`.
-/
noncomputable def stepPairPMF (net : WncsNetwork) (a : SchedAction net.N net.M) :
    PMF (Fin net.N → Bool × Bool) :=
  pmfPiFin fun i ↦
    (plantBetaPMF net a i).bind fun β ↦ (plantGammaPMF net a i).map fun γ ↦ (β, γ)

private lemma stepPairPMF_toReal (net : WncsNetwork) (a : SchedAction net.N net.M)
    (step : Fin net.N → Bool × Bool) :
    (stepPairPMF net a step).toReal = ∏ i : Fin net.N,
      (plantBetaPMF net a i (step i).1).toReal * (plantGammaPMF net a i (step i).2).toReal := by
  unfold stepPairPMF
  rw [pmfPiFin_toReal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.bind_apply, tsum_eq_single (step i).1]
  · rw [PMF.map_apply, tsum_eq_single (step i).2]
    · simp only [Prod.mk.eta, ↓reduceIte, ENNReal.toReal_mul]
    · intro γ hγ
      simp [Prod.ext_iff, Ne.symm hγ]
  · intro β hβ
    simp only [PMF.map_apply]
    rw [tsum_eq_zero_iff.mpr fun γ ↦ by simp [Prod.ext_iff, Ne.symm hβ], mul_zero]

/-- Distribution on length-`r` ACK prefixes induced by stationary MDP policy `π_mdp` starting from
`ext₀`. -/
noncomputable def mdpBgLaw {net : WncsNetwork} (ext₀ : WncsMdpState net)
    (π_mdp : WncsMdpState net → SchedAction net.N net.M) :
    ∀ r : ℕ, PMF (Fin r → Fin net.N → Bool × Bool)
  | 0 => PMF.pure Fin.elim0
  | r + 1 =>
    (mdpBgLaw ext₀ π_mdp r).bind fun bg ↦
      (stepPairPMF net (π_mdp (mdpRunState ext₀ r bg))).map fun step ↦
        Fin.snoc (α := fun _ ↦ Fin net.N → Bool × Bool) bg step

private lemma ennreal_tsum_pi_prod_bg : ∀ {n : ℕ} {α : Fin n → Type*}
    (f : (i : Fin n) → α i → ℝ≥0∞),
    (∑' x : (i : Fin n) → α i, ∏ i : Fin n, f i (x i)) = ∏ i : Fin n, ∑' a : α i, f i a
  | 0, _, _ => by
    simp only [Fin.prod_univ_zero]
    exact tsum_eq_single (fun i : Fin 0 ↦ i.elim0) fun x hx ↦ (hx (Subsingleton.elim x _)).elim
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
      rw [ENNReal.tsum_mul_left, ennreal_tsum_pi_prod_bg (fun i ↦ f i.succ)]
    simp_rw [hterm, ENNReal.tsum_mul_right, Fin.prod_univ_succ]

private lemma pmfPiFin_map_bg {n : ℕ} {α β : Fin n → Type*}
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
  · rw [ennreal_tsum_pi_prod_bg fun i a ↦ if y i = g i a then p i a else 0]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PMF.map_apply]

private lemma stepPairPMF_map_preExt {net : WncsNetwork} (s : WncsMdpState net)
    (a : SchedAction net.N net.M) :
    (stepPairPMF net a).map (fun step i ↦ preExtStateStep (s i) (step i).1 (step i).2) =
      wncsMdpKernel net s a := by
  unfold stepPairPMF
  trans pmfPiFin fun i ↦ ((plantBetaPMF net a i).bind fun β ↦
      (plantGammaPMF net a i).map fun γ ↦ (β, γ)).map
    fun p ↦ preExtStateStep (s i) p.1 p.2
  · exact pmfPiFin_map_bg
      (fun i ↦ (plantBetaPMF net a i).bind fun β ↦ (plantGammaPMF net a i).map fun γ ↦ (β, γ))
      (fun i p ↦ preExtStateStep (s i) p.1 p.2)
  · rw [wncsMdpKernel_def]
    refine congrArg pmfPiFin (funext fun i ↦ ?_)
    rw [PMF.map_bind, wncsMdpPlantKernel_def]
    refine congrArg _ (funext fun β ↦ ?_)
    rw [PMF.map_comp]; rfl

/-- Exact pushforward identity: `mdpBgLaw` pushes forward along `mdpTrajOfBg` to
`countableMdpTrajLaw`. -/
lemma mdpBgLaw_map_traj {net : WncsNetwork} (ext₀ : WncsMdpState net)
    (π_mdp : WncsMdpState net → SchedAction net.N net.M) :
    ∀ r : ℕ, (mdpBgLaw ext₀ π_mdp r).map (mdpTrajOfBg ext₀ r) =
      countableMdpTrajLaw (PMF.pure ext₀) (wncsMdpKernel net)
        (.ofStationary π_mdp) r
  | 0 => by
    dsimp only [mdpBgLaw, mdpTrajOfBg]
    rw [countableMdpTrajLaw_zero, PMF.pure_map, PMF.pure_map]
  | r + 1 => by
    dsimp only [mdpBgLaw]
    rw [PMF.map_bind, countableMdpTrajLaw_succ, ← mdpBgLaw_map_traj ext₀ π_mdp r, PMF.bind_map]
    refine congrArg _ (funext fun bg ↦ ?_)
    dsimp only [Function.comp_def]
    rw [RandCausalMdpStrategy.ofStationary_apply, mdpTrajOfBg_last, PMF.pure_bind, PMF.map_comp]
    have hmap :
        ((mdpTrajOfBg ext₀ (r + 1)) ∘
          Fin.snoc (α := fun _ ↦ Fin net.N → Bool × Bool) bg) =
          (Fin.snoc (mdpTrajOfBg ext₀ r bg)) ∘
            fun step i ↦ preExtStateStep (mdpRunState ext₀ r bg i) (step i).1 (step i).2 :=
      funext fun step ↦ mdpTrajOfBg_snoc ext₀ r bg step
    rw [hmap, ← PMF.map_comp, stepPairPMF_map_preExt]

/-- Exact probability formula for `mdpBgLaw ext₀ π_mdp r bg`. -/
lemma mdpBgLaw_toReal {net : WncsNetwork} (ext₀ : WncsMdpState net)
    (π_mdp : WncsMdpState net → SchedAction net.N net.M) :
    ∀ (r : ℕ) (bg : Fin r → Fin net.N → Bool × Bool),
      (mdpBgLaw ext₀ π_mdp r bg).toReal =
        ∏ q : Fin r, ∏ i : Fin net.N,
          let act := π_mdp (mdpRunState ext₀ q.1 fun t : Fin q.1 ↦ bg ⟨t.1, by omega⟩)
          (plantBetaPMF net act i (bg q i).1).toReal *
            (plantGammaPMF net act i (bg q i).2).toReal
  | 0, bg => by
    rw [Fin.prod_univ_zero]
    dsimp only [mdpBgLaw]
    rw [PMF.pure_apply]
    simp [Subsingleton.elim bg Fin.elim0]
  | r + 1, bg => by
    let bg' : Fin r → Fin net.N → Bool × Bool := fun t ↦ bg t.castSucc
    let last : Fin net.N → Bool × Bool := bg (Fin.last r)
    have hsnoc : bg = Fin.snoc (α := fun _ ↦ Fin net.N → Bool × Bool) bg' last := by
      ext t i
      · refine Fin.lastCases ?_ (fun t' ↦ ?_) t <;> simp [bg', last]
      · refine Fin.lastCases ?_ (fun t' ↦ ?_) t <;> simp [bg', last]
    have hbind : mdpBgLaw ext₀ π_mdp (r + 1) bg =
        mdpBgLaw ext₀ π_mdp r bg' * stepPairPMF net (π_mdp (mdpRunState ext₀ r bg')) last := by
      dsimp only [mdpBgLaw]
      rw [PMF.bind_apply, tsum_eq_single bg']
      · rw [PMF.map_apply, tsum_eq_single last]
        · simp [hsnoc]
        · intro st hst
          have hne : bg ≠ Fin.snoc (α := fun _ ↦ Fin net.N → Bool × Bool) bg' st := fun h ↦
            hst (by
              have h' := congrFun (hsnoc.symm.trans h) (Fin.last r)
              simpa [last] using h'.symm)
          simp [hne]
      · intro bg₀ hbg₀
        refine mul_eq_zero_of_right _ ?_
        simp only [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun st ↦ ?_
        have hne : bg ≠ Fin.snoc (α := fun _ ↦ Fin net.N → Bool × Bool) bg₀ st := fun h ↦
          hbg₀ (by
            ext t i
            · have h' := congrFun (h.symm.trans hsnoc) t.castSucc
              simp only [Fin.snoc_castSucc] at h'
              exact congrArg (fun f ↦ (f i).1) h'
            · have h' := congrFun (h.symm.trans hsnoc) t.castSucc
              simp only [Fin.snoc_castSucc] at h'
              exact congrArg (fun f ↦ (f i).2) h')
        simp [hne]
    rw [hbind, ENNReal.toReal_mul, mdpBgLaw_toReal ext₀ π_mdp r bg',
      stepPairPMF_toReal, Fin.prod_univ_castSucc]
    simp only [Fin.val_last, last, bg']
    rfl

end TrajectoryLawPushforward

/-! ### Finite shock-index intersection probabilities and channel indicator calculus -/

section ShockProbabilityCalculus

private def shockMatch {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) : (idx : WncsShockIdx net.N net.M) → Ω → WncsShockType net idx
  | Sum.inl () => fun ω i ↦ (R.x0 i ω, R.es0 i ω)
  | Sum.inr (Sum.inl (i, k)) => R.w i k
  | Sum.inr (Sum.inr (Sum.inl (i, k))) => R.v i (k + 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k)))) => R.chS m i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k)))) => R.chC m i k

private lemma aemeasurable_shockMatch {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (idx : WncsShockIdx net.N net.M) :
    AEMeasurable (shockMatch R idx) P := by
  rcases idx with ⟨⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨m, i, k⟩ | ⟨m, i, k⟩
  · exact (Measurable.of_eval fun i ↦
      Measurable.prodMk (R.hx0_meas i) (R.hes0_meas i)).aemeasurable
  · exact (WithLp.measurable_ofLp 2 (Fin (net.plants i).n → ℝ)).comp_aemeasurable
      (R.hw_gauss i k).aemeasurable
  · exact (WithLp.measurable_ofLp 2 (Fin (net.plants i).p → ℝ)).comp_aemeasurable
      (R.hv_gauss i (k + 1)).aemeasurable
  · exact (R.hchS_meas m i k).aemeasurable
  · exact (R.hchC_meas m i k).aemeasurable

private lemma finset_event_prob {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P)
    (Pidx : ∀ idx : WncsShockIdx net.N net.M, WncsShockType net idx → Prop)
    (hPidx : ∀ idx, MeasurableSet {y | Pidx idx y}) :
    ∀ S : Finset (WncsShockIdx net.N net.M),
      P.real {ω | ∀ idx ∈ S, Pidx idx (shockMatch R idx ω)} =
        ∏ idx ∈ S, P.real {ω | Pidx idx (shockMatch R idx ω)} := by
  classical
  have := R.hProb
  intro S
  induction S using Finset.induction_on with
  | empty => simp [probReal_univ]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    let f₁ := fun ω (idx : ({a} : Finset (WncsShockIdx net.N net.M))) ↦ shockMatch R idx.1 ω
    let f₂ := fun ω (idx : S) ↦ shockMatch R idx.1 ω
    have hf₁ : AEMeasurable f₁ P := AEMeasurable.of_eval fun idx ↦ aemeasurable_shockMatch R idx.1
    have hf₂ : AEMeasurable f₂ P := AEMeasurable.of_eval fun idx ↦ aemeasurable_shockMatch R idx.1
    let A₁ : Set ((idx : ({a} : Finset _)) → WncsShockType net idx.1) :=
      {p | Pidx a (p ⟨a, Finset.mem_singleton_self a⟩)}
    let A₂ : Set ((idx : S) → WncsShockType net idx.1) :=
      {p | ∀ idx : S, Pidx idx.1 (p idx)}
    have hA₁ : MeasurableSet A₁ := (hPidx a).preimage (measurable_pi_apply _)
    have hA₂ : MeasurableSet A₂ := by
      have : A₂ = ⋂ idx : S, (fun p ↦ p idx) ⁻¹' {y | Pidx idx.1 y} := by
        ext p; simp [A₂]
      rw [this]
      exact MeasurableSet.iInter fun idx ↦ (hPidx idx.1).preimage (measurable_pi_apply idx)
    have hind0 : IndepFun f₁ f₂ P :=
      R.hIndep.indepFun_finset₀ {a} S (Finset.disjoint_singleton_left.mpr ha)
        (aemeasurable_shockMatch R)
    have hind := hind0.comp₀ hf₁ hf₂
      (Measurable.indicator (f := fun _ ↦ (1 : ℝ)) measurable_const hA₁).aemeasurable
      (Measurable.indicator (f := fun _ ↦ (1 : ℝ)) measurable_const hA₂).aemeasurable
    have hE₁ : {ω | Pidx a (shockMatch R a ω)} = f₁ ⁻¹' A₁ := rfl
    have hE₂ : {ω | ∀ idx ∈ S, Pidx idx (shockMatch R idx ω)} = f₂ ⁻¹' A₂ := by
      ext ω; simp [A₂, f₂]
    have hE₁₂ : {ω | ∀ idx ∈ insert a S, Pidx idx (shockMatch R idx ω)} =
        f₁ ⁻¹' A₁ ∩ f₂ ⁻¹' A₂ := by
      ext ω; simp [A₁, A₂, f₁, f₂]
    have hmul : P.real (f₁ ⁻¹' A₁ ∩ f₂ ⁻¹' A₂) = P.real (f₁ ⁻¹' A₁) * P.real (f₂ ⁻¹' A₂) := by
      have heq : ∫ ω, (f₁ ⁻¹' A₁ ∩ f₂ ⁻¹' A₂).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
          ∫ ω, (A₁.indicator (fun _ ↦ (1 : ℝ)) ∘ f₁) ω *
            (A₂.indicator (fun _ ↦ (1 : ℝ)) ∘ f₂) ω ∂P := by
        congr 1; ext ω; by_cases h1 : f₁ ω ∈ A₁ <;> by_cases h2 : f₂ ω ∈ A₂ <;> simp [h1, h2]
      rw [show P.real (f₁ ⁻¹' A₁ ∩ f₂ ⁻¹' A₂) =
            ∫ ω, (f₁ ⁻¹' A₁ ∩ f₂ ⁻¹' A₂).indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
          rw [integral_indicator₀ ((hf₁.nullMeasurableSet_preimage hA₁).inter
            (hf₂.nullMeasurableSet_preimage hA₂)), setIntegral_const, smul_eq_mul, mul_one],
        heq, hind.integral_fun_mul_eq_mul_integral
          ((Measurable.indicator (f := fun _ ↦ (1 : ℝ)) measurable_const
            hA₁).aestronglyMeasurable.comp_aemeasurable hf₁)
          ((Measurable.indicator (f := fun _ ↦ (1 : ℝ)) measurable_const
            hA₂).aestronglyMeasurable.comp_aemeasurable hf₂)]
      have hi1 : ∫ ω, (A₁.indicator (fun _ ↦ (1 : ℝ)) ∘ f₁) ω ∂P = P.real (f₁ ⁻¹' A₁) := by
        change ∫ ω, (f₁ ⁻¹' A₁).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = _
        rw [integral_indicator₀ (hf₁.nullMeasurableSet_preimage hA₁), setIntegral_const,
          smul_eq_mul, mul_one]
      have hi2 : ∫ ω, (A₂.indicator (fun _ ↦ (1 : ℝ)) ∘ f₂) ω ∂P = P.real (f₂ ⁻¹' A₂) := by
        change ∫ ω, (f₂ ⁻¹' A₂).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = _
        rw [integral_indicator₀ (hf₂.nullMeasurableSet_preimage hA₂), setIntegral_const,
          smul_eq_mul, mul_one]
      rw [hi1, hi2]
    rw [hE₁₂, hmul, ← hE₁, ← hE₂, ih]

/-- Marginal probability of uplink channel realization `R.chS m i t ω = b`. -/
lemma chS_probReal_eq {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (m : Fin net.M) (i : Fin net.N) (t : ℕ)
    (b : Bool) :
    P.real {ω | R.chS m i t ω = b} = if b then net.xiS m i else 1 - net.xiS m i := by
  have := R.hProb
  have ht : P.real {ω | R.chS m i t ω = true} = net.xiS m i := by
    rw [Measure.real_def, R.hchS_prob m i t, ENNReal.toReal_ofReal (net.hxiS m i).1]
  cases b
  · have hc : {ω | R.chS m i t ω = false} = (R.chS m i t ⁻¹' {true})ᶜ := by
      ext ω; simp
    rw [hc, measureReal_compl (R.hchS_meas m i t (measurableSet_singleton true)),
      probReal_univ, show P.real (R.chS m i t ⁻¹' {true}) = net.xiS m i from ht]
    simp
  · simpa using ht

/-- Marginal probability of downlink channel realization `R.chC m i t ω = b`. -/
lemma chC_probReal_eq {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (m : Fin net.M) (i : Fin net.N) (t : ℕ)
    (b : Bool) :
    P.real {ω | R.chC m i t ω = b} = if b then net.xiC m i else 1 - net.xiC m i := by
  have := R.hProb
  have ht : P.real {ω | R.chC m i t ω = true} = net.xiC m i := by
    rw [Measure.real_def, R.hchC_prob m i t, ENNReal.toReal_ofReal (net.hxiC m i).1]
  cases b
  · have hc : {ω | R.chC m i t ω = false} = (R.chC m i t ⁻¹' {true})ᶜ := by
      ext ω; simp
    rw [hc, measureReal_compl (R.hchC_meas m i t (measurableSet_singleton true)),
      probReal_univ, show P.real (R.chC m i t ⁻¹' {true}) = net.xiC m i from ht]
    simp
  · simpa using ht

/-- Factorization of joint channel-event probabilities across distinct `(dir, i, t)` locations. -/
lemma finset_chan_prob {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) {ι : Type*}
    (loc : ι → Bool × Fin net.M × Fin net.N × ℕ) (tgt : ι → Bool) (S : Finset ι)
    (hinj : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      ((loc u₁).1, (loc u₁).2.2.1, (loc u₁).2.2.2) =
        ((loc u₂).1, (loc u₂).2.2.1, (loc u₂).2.2.2) → u₁ = u₂) :
    let chAt : (Bool × Fin net.M × Fin net.N × ℕ) → Ω → Bool := fun p ω ↦
      if p.1 then R.chC p.2.1 p.2.2.1 p.2.2.2 ω else R.chS p.2.1 p.2.2.1 p.2.2.2 ω
    P.real {ω | ∀ u ∈ S, chAt (loc u) ω = tgt u} =
      ∏ u ∈ S, P.real {ω | chAt (loc u) ω = tgt u} := by
  classical
  intro chAt
  let toIdx : (Bool × Fin net.M × Fin net.N × ℕ) → WncsShockIdx net.N net.M := fun p ↦
    if p.1 then Sum.inr (Sum.inr (Sum.inr (Sum.inr (p.2.1, p.2.2.1, p.2.2.2))))
    else Sum.inr (Sum.inr (Sum.inr (Sum.inl (p.2.1, p.2.2.1, p.2.2.2))))
  have hS_inj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, toIdx (loc u₁) = toIdx (loc u₂) → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    apply hinj u₁ hu₁ u₂ hu₂
    rcases hd1 : (loc u₁).1 <;> rcases hd2 : (loc u₂).1 <;>
      simp only [toIdx, hd1, hd2, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq,
        Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at heq
    · exact Prod.ext rfl (Prod.ext heq.2.1 heq.2.2)
    · exact Prod.ext rfl (Prod.ext heq.2.1 heq.2.2)
  let Pidx : ∀ idx : WncsShockIdx net.N net.M, WncsShockType net idx → Prop := fun idx y ↦
    if h : ∃ u ∈ S, toIdx (loc u) = idx then
      match idx, y with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), y => y = tgt h.choose
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), y => y = tgt h.choose
      | _, _ => True
    else True
  have hPidx_meas : ∀ idx, MeasurableSet {y | Pidx idx y} := fun idx ↦ by
    dsimp only [Pidx]
    split_ifs
    · rcases idx with ⟨⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_ | _⟩ <;> simp
    · simp
  have hmatch : ∀ u ∈ S, ∀ ω,
      Pidx (toIdx (loc u)) (shockMatch R (toIdx (loc u)) ω) ↔
        (chAt (loc u) ω = tgt u) := by
    intro u hu ω
    rcases hd : (loc u).1 with _ | _
    · have hidx : toIdx (loc u) =
          Sum.inr (Sum.inr (Sum.inr (Sum.inl ((loc u).2.1, (loc u).2.2.1, (loc u).2.2.2)))) := by
        simp [toIdx, hd]
      rw [hidx]; dsimp only [Pidx]
      split_ifs with hex'
      · have hch : hex'.choose = u :=
          hS_inj hex'.choose hex'.choose_spec.1 u hu (hex'.choose_spec.2.trans hidx.symm)
        rw [hch]; simp [chAt, hd, shockMatch]
      · exact absurd ⟨u, hu, hidx⟩ hex'
    · have hidx : toIdx (loc u) =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr ((loc u).2.1, (loc u).2.2.1, (loc u).2.2.2)))) := by
        simp [toIdx, hd]
      rw [hidx]; dsimp only [Pidx]
      split_ifs with hex'
      · have hch : hex'.choose = u :=
          hS_inj hex'.choose hex'.choose_spec.1 u hu (hex'.choose_spec.2.trans hidx.symm)
        rw [hch]; simp [chAt, hd, shockMatch]
      · exact absurd ⟨u, hu, hidx⟩ hex'
  have hset : {ω | ∀ u ∈ S, chAt (loc u) ω = tgt u} =
      {ω | ∀ idx ∈ S.image (fun u ↦ toIdx (loc u)), Pidx idx (shockMatch R idx ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp]
    exact ⟨fun h _ u hu heq ↦ heq ▸ (hmatch u hu ω).mpr (h u hu),
      fun h u hu ↦ (hmatch u hu ω).mp (h _ u hu rfl)⟩
  rw [hset, finset_event_prob R Pidx hPidx_meas (S.image (fun u ↦ toIdx (loc u))),
    Finset.prod_image hS_inj]
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; exact hmatch u hu ω

/-- Uplink packet reception event indicator for scheduling action `a` at slot `t` and plant `i`. -/
def schedBeta {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (a : SchedAction net.N net.M) (t : ℕ) (i : Fin net.N)
    (ω : Ω) : Bool :=
  match a.uplinkFreq i with | some m => R.chS m i t ω | none => false

/-- Downlink packet reception event indicator for scheduling action `a` at slot `t` and plant `i`.
-/
def schedGamma {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (a : SchedAction net.N net.M) (t : ℕ) (i : Fin net.N)
    (ω : Ω) : Bool :=
  match a.downlinkFreq i with | some m => R.chC m i t ω | none => false

/-- Pointwise evaluation of `schedBeta`. -/
@[simp, grind =]
lemma schedBeta_def {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (a : SchedAction net.N net.M) (t : ℕ) (i : Fin net.N)
    (ω : Ω) :
    schedBeta R a t i ω =
      match a.uplinkFreq i with | some m => R.chS m i t ω | none => false := by rfl

/-- Pointwise evaluation of `schedGamma`. -/
@[simp, grind =]
lemma schedGamma_def {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (a : SchedAction net.N net.M) (t : ℕ) (i : Fin net.N)
    (ω : Ω) :
    schedGamma R a t i ω =
      match a.downlinkFreq i with | some m => R.chC m i t ω | none => false := by rfl

/-- Real-valued probability of `plantBetaPMF net a i b`. -/
lemma plantBetaPMF_toReal_eq (net : WncsNetwork) (a : SchedAction net.N net.M)
    (i : Fin net.N) (b : Bool) :
    (plantBetaPMF net a i b).toReal =
      match a.uplinkFreq i with
      | some m => if b then net.xiS m i else 1 - net.xiS m i
      | none => if b then 0 else 1 := by
  have h : ∀ (p : ℝ) (hp : p ∈ Set.Icc 0 1) (b : Bool),
      (bernPMF p hp b).toReal = if b then p else 1 - p := fun p hp b ↦ by
    cases b
    · simpa using bernPMF_toReal_false p hp
    · simpa using bernPMF_toReal_true p hp
  rw [plantBetaPMF_def, h, upSuccessProb_def]
  cases a.uplinkFreq i <;> simp

/-- Real-valued probability of `plantGammaPMF net a i g`. -/
lemma plantGammaPMF_toReal_eq (net : WncsNetwork) (a : SchedAction net.N net.M)
    (i : Fin net.N) (g : Bool) :
    (plantGammaPMF net a i g).toReal =
      match a.downlinkFreq i with
      | some m => if g then net.xiC m i else 1 - net.xiC m i
      | none => if g then 0 else 1 := by
  have h : ∀ (p : ℝ) (hp : p ∈ Set.Icc 0 1) (g : Bool),
      (bernPMF p hp g).toReal = if g then p else 1 - p := fun p hp g ↦ by
    cases g
    · simpa using bernPMF_toReal_false p hp
    · simpa using bernPMF_toReal_true p hp
  rw [plantGammaPMF_def, h, dnSuccessProb_def]
  cases a.downlinkFreq i <;> simp

end ShockProbabilityCalculus

end Papers.arxiv_2109_12562
