module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "A Lyapunov Theory for Finite-Sample Guarantees of
   Asynchronous Q-Learning and TD-Learning Variants", arXiv:2102.01567 (v4),
   https://arxiv.org/abs/2102.01567. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_01567.MarkovianSA.StepSizes
public import Papers.arxiv_2102_01567.RL.MDP
/-! # On-Policy $n$-Step TD: Contraction, Finite-Sample Bounds, and Bootstrapping Trade-Off

Asynchronous on-policy $n$-step TD-learning (`arXiv:2102.01567v4`, Section 3.3 and Appendix D):
stochastic approximation reformulation, uniform $\ell_p$ contraction ($1 \le p \le \infty$) of
the expected operator, constant-step and linear-diminishing-step finite-sample MSE bounds,
explicit sample complexity, and the bootstrapping optimality regime $\gamma \le e^{-1}$.

## Main declarations
* `nStepTemporalDiff`, `nStepTDIterate`, `nStepTDOp`, `nStepTDIterate_eq_saIterate`.
* `IsNStepTDErgodic`, `nStepStationary`, `nStepMinStationary`, `nStepContractionFactor`,
  `norm_nStepTDOp_sub_le_sqrt_two`, `norm_nStepTDOp_sub_le`, `norm_nStepTDOp_zero_le`,
  `isUniformlyLipschitzBounded_nStepTDOp`, `hasGeometricTVMixing_stepWindowMatrix`,
  `nStepTDContractionMatrix`, `nStepTDContractionMatrix_eq`, `expectedOp_nStepTDOp_eq`,
  `norm_expectedOp_nStepTDOp_sub_lp_le`, `norm_expectedOp_nStepTDOp_sub_le`,
  `isExpectedContraction_nStepTDOp`, `expectedOp_nStepTDOp_mdpPolicyValue`,
  `eq_mdpPolicyValue_of_expectedOp_nStepTDOp`, `saFixedPoint_nStepTDOp_eq`.
* `nStepTDConstC1`, `nStepTDConstC2`, `nStepTD_constStep_bound`, `nStepTD_constStep_bound_of_le`,
  `nStepTD_linearStep_bound`, `nStepTD_linearStep_bound_of_le`.
* `norm_mdpPolicyValue_le_sqrt_card_div`, `nStepTD_sampleComplexity`,
  `n_optimal_eq_one_of_le_exp_neg_one`, `n_two_lt_one_of_gt_sqrt_two_sub_one`.

## Source correspondence
`arXiv.tex` (`arXiv:2102.01567v4`): `\label{algo:TDn}` (531), `\label{as:TDn}` (543),
`\label{prop:TDn}` (559), `\label{thm:TDn}` (590), `\label{thm:TDn-diminishing}` (1702),
`\label{subsec:n-step TD}` (606–621). Note that constant/diminishing-step bounds require `2 ≤ |S|`
tacitly where `log |S| > 0`; `nStepTD_constStep_bound` uses exact `nStepTDConstC1`, specializing
via `nStepTDConstC1_le_four_of_le` when `γ ≤ 11 / 12`.

## Formalization notes
* In `\label{thm:TDn}` (595, 1679, 1707), `ĉ₁` replaces `B / A`
  (`1 / (3(1 - γ))` or `1 / (4(1 - γ))`) by `4`, which fails for `γ > 11 / 12`
  (and `γ > 15 / 16` even with `A = 4`).
* In the sample-complexity corollary (609, 613), `ĉ₂ = 228(4(1 - γ)‖V_π‖₂ + 1)²` scales linearly
  in `|S|` via `‖V_π‖₂ ≤ |S|^(1/2) / (1 - γ)` rather than `|S|^(1/2)`.
* Line 617 writes `min(1, ⌊1 / log(1 / γ)⌉)` instead of `max(1, ⌊1 / log(1 / γ)⌉)`.
-/
@[expose] public section
namespace Papers.arxiv_2102_01567
open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal

/-! ### 1. On-Policy $n$-Step TD Algorithm and SA Equivalence -/
section Algorithm
variable {S A Ω : Type*}

/-- The $n$-step temporal difference
$\Gamma_3(V, y) = \sum_{i=0}^{n-1} \gamma^i R(s_i, a_i) + \gamma^n V(s_n) - V(s_0)$. -/
def nStepTemporalDiff (R : S → A → ℝ) (γ : ℝ) (n : ℕ) (V : S → ℝ) (y : StepWindow S A n) : ℝ :=
  ∑ i : Fin n, γ ^ i.1 * R (stepWindowState y i.castSucc) (stepWindowAct y i) +
    γ ^ n * V (stepWindowState y (.last n)) - V (stepWindowState y 0)
/-- Evaluation formula for `nStepTemporalDiff`. -/
@[simp, grind =] theorem nStepTemporalDiff_apply (R : S → A → ℝ) (γ : ℝ) (n : ℕ) (V : S → ℝ)
    (y : StepWindow S A n) : nStepTemporalDiff R γ n V y =
      ∑ i : Fin n, γ ^ i.1 * R (stepWindowState y i.castSucc) (stepWindowAct y i) +
        γ ^ n * V (stepWindowState y (.last n)) - V (stepWindowState y 0) := rfl
/-- Evaluation of `stepWindowState` along `trajStepWindow`. -/
@[simp, grind =] theorem stepWindowState_trajStepWindow (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A)
    (n k : ℕ) (ω : Ω) (i : Fin (n + 1)) :
    stepWindowState (trajStepWindow S_seq A_seq n k ω) i = S_seq (k + i.1) ω := by
  cases i using Fin.cases with
  | zero => rfl | succ j => exact congrArg (S_seq · ω) (add_assoc k j.1 1).symm
/-- Evaluation of `stepWindowAct` along `trajStepWindow`. -/
@[grind =] theorem stepWindowAct_trajStepWindow (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A)
    (n k : ℕ) (ω : Ω) (i : Fin n) :
    stepWindowAct (trajStepWindow S_seq A_seq n k ω) i = A_seq (k + i.1) ω := rfl
/-- Evaluation of `nStepTemporalDiff` on `trajStepWindow S_seq A_seq n k ω`. -/
theorem nStepTemporalDiff_trajStepWindow (R : S → A → ℝ) (γ : ℝ) (n : ℕ) (V : S → ℝ)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (k : ℕ) (ω : Ω) :
    nStepTemporalDiff R γ n V (trajStepWindow S_seq A_seq n k ω) =
      ∑ i : Fin n, γ ^ i.1 * R (S_seq (k + i.1) ω) (A_seq (k + i.1) ω) +
        γ ^ n * V (S_seq (k + n) ω) - V (S_seq k ω) := by
  simp only [nStepTemporalDiff_apply, stepWindowState_trajStepWindow,
    stepWindowAct_trajStepWindow, Fin.val_zero, add_zero, Fin.val_last, Fin.val_castSucc]
/-- Sample-path iterate sequence $\{V_k\}$ of the on-policy $n$-step TD algorithm. -/
noncomputable def nStepTDIterate [DecidableEq S] (R : S → A → ℝ) (γ : ℝ) (n : ℕ) (α : ℕ → ℝ)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (V₀ : EuclideanSpace ℝ S) :
    ℕ → Ω → EuclideanSpace ℝ S
  | 0 => fun _ ↦ V₀
  | k + 1 => fun ω ↦
    let Vk := nStepTDIterate R γ n α S_seq A_seq V₀ k ω
    WithLp.toLp 2 fun s ↦ Vk.ofLp s + if S_seq k ω = s then
      α k * nStepTemporalDiff R γ n Vk.ofLp (trajStepWindow S_seq A_seq n k ω) else 0
/-- At step `0`, `nStepTDIterate` equals the initial vector `V₀`. -/
@[simp, grind =] theorem nStepTDIterate_zero [DecidableEq S] (R : S → A → ℝ) (γ : ℝ) (n : ℕ)
    (α : ℕ → ℝ) (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (V₀ : EuclideanSpace ℝ S) (ω : Ω) :
    nStepTDIterate R γ n α S_seq A_seq V₀ 0 ω = V₀ := rfl
/-- One-step sample-path update formula for `nStepTDIterate` at index `k + 1`. -/
@[simp, grind =] theorem nStepTDIterate_succ [DecidableEq S] (R : S → A → ℝ) (γ : ℝ) (n : ℕ)
    (α : ℕ → ℝ) (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (V₀ : EuclideanSpace ℝ S) (k : ℕ)
    (ω : Ω) : nStepTDIterate R γ n α S_seq A_seq V₀ (k + 1) ω =
      WithLp.toLp 2 fun s ↦ (nStepTDIterate R γ n α S_seq A_seq V₀ k ω).ofLp s +
        if S_seq k ω = s then α k * nStepTemporalDiff R γ n
          (nStepTDIterate R γ n α S_seq A_seq V₀ k ω).ofLp
          (trajStepWindow S_seq A_seq n k ω) else 0 := rfl
/-- Asynchronous $n$-step TD stochastic approximation operator $F(V, y)$. -/
noncomputable def nStepTDOp [DecidableEq S] (R : S → A → ℝ) (γ : ℝ) (n : ℕ)
    (V : EuclideanSpace ℝ S) (y : StepWindow S A n) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun s ↦
    (if stepWindowState y 0 = s then nStepTemporalDiff R γ n V.ofLp y else 0) + V.ofLp s
/-- Coordinate evaluation of `nStepTDOp`. -/
@[simp, grind =] theorem nStepTDOp_apply [DecidableEq S] (R : S → A → ℝ) (γ : ℝ) (n : ℕ)
    (V : EuclideanSpace ℝ S) (y : StepWindow S A n) (s : S) :
    (nStepTDOp R γ n V y).ofLp s =
      (if stepWindowState y 0 = s then nStepTemporalDiff R γ n V.ofLp y else 0) + V.ofLp s := rfl
/-- Equivalence between `nStepTDIterate` and `saIterate` via `nStepTDOp` and `trajStepWindow`. -/
theorem nStepTDIterate_eq_saIterate [DecidableEq S] (R : S → A → ℝ) (γ : ℝ) (n : ℕ) (α : ℕ → ℝ)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (V₀ : EuclideanSpace ℝ S) (k : ℕ) (ω : Ω) :
    nStepTDIterate R γ n α S_seq A_seq V₀ k ω =
      saIterate (nStepTDOp R γ n) α (trajStepWindow S_seq A_seq n) 0 V₀ k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext s; simp only [nStepTDIterate_succ, saIterate_succ, ih, WithLp.ofLp_add, WithLp.ofLp_smul,
      WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
      nStepTDOp_apply, stepWindowState_trajStepWindow, Fin.val_zero, add_zero]
    by_cases hs : S_seq k ω = s <;> simp [hs]
end Algorithm

/-! ### 2. Ergodicity, Operator Lipschitz/Growth Bounds, Mixing, and $\ell_p$ Contraction -/
section Properties
variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- On-policy ergodicity for $n$-step TD: `P` is an MDP kernel, `π` is stochastic, and $P_\pi$ is
irreducible and aperiodic. -/
def IsNStepTDErgodic [Fintype A] (P : S → A → S → ℝ) (π : Matrix S A ℝ) : Prop :=
  IsMDPTransitionKernel P ∧ IsStochasticMatrix π ∧ (mdpPolicyTransitionMatrix P π).IsIrreducible ∧
    (mdpPolicyTransitionMatrix P π).IsAperiodic
/-- Unfolding formula for `IsNStepTDErgodic`. -/
theorem isNStepTDErgodic_def [Fintype A] (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    IsNStepTDErgodic P π = (IsMDPTransitionKernel P ∧ IsStochasticMatrix π ∧
      (mdpPolicyTransitionMatrix P π).IsIrreducible ∧
        (mdpPolicyTransitionMatrix P π).IsAperiodic) := rfl
/-- Characterization of `IsNStepTDErgodic`. -/
@[simp, grind =] theorem isNStepTDErgodic_iff [Fintype A] (P : S → A → S → ℝ)
    (π : Matrix S A ℝ) : IsNStepTDErgodic P π ↔ IsMDPTransitionKernel P ∧ IsStochasticMatrix π ∧
      (mdpPolicyTransitionMatrix P π).IsIrreducible ∧
        (mdpPolicyTransitionMatrix P π).IsAperiodic := Iff.rfl
private lemma unichain_of_erg [Nonempty S] [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hErg : IsNStepTDErgodic P π) : (mdpPolicyTransitionMatrix P π).IsUnichain :=
  hErg.2.2.1.isUnichain (isStochasticMatrix_mdpPolicyTransitionMatrix hErg.1 hErg.2.1)
private lemma nonempty_act_of_erg [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) : Nonempty A :=
  univ_nonempty_iff.mp <| nonempty_of_sum_ne_zero
    (hErg.2.1.row_sum (Classical.arbitrary S) ▸ one_ne_zero)
/-- Unique stationary distribution $\kappa$ of the state chain $P_\pi$ under `IsNStepTDErgodic`. -/
noncomputable def nStepStationary [Fintype A] (P : S → A → S → ℝ) (π : Matrix S A ℝ) : S → ℝ :=
  @dite _ ((mdpPolicyTransitionMatrix P π).IsUnichain) (Classical.propDecidable _)
    (fun h ↦ h.stationary) (fun _ ↦ 0)
private lemma nStepStationary_eq_stationary [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) :
    nStepStationary P π = (unichain_of_erg hErg).stationary := by
  simp only [nStepStationary, unichain_of_erg hErg, ↓reduceDIte]
/-- `nStepStationary P π` is a probability distribution under `[Nonempty S]` and
`IsNStepTDErgodic P π`. -/
theorem isProbDist_nStepStationary [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) : IsProbDist (nStepStationary P π) :=
  nStepStationary_eq_stationary hErg ▸ (unichain_of_erg hErg).isProbDist_stationary
/-- `nStepStationary P π` is stationary for $P_\pi$ under `[Nonempty S]` and
`IsNStepTDErgodic P π`. -/
theorem isStationaryMeasure_nStepStationary [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) :
    IsStationaryMeasure (mdpPolicyTransitionMatrix P π) (nStepStationary P π) :=
  nStepStationary_eq_stationary hErg ▸ (unichain_of_erg hErg).isStationaryMeasure_stationary
/-- Strict positivity of `nStepStationary P π` at every state under `IsNStepTDErgodic P π`. -/
theorem nStepStationary_pos [Nonempty S] [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hErg : IsNStepTDErgodic P π) (s : S) : 0 < nStepStationary P π s :=
  nStepStationary_eq_stationary hErg ▸
    ((unichain_of_erg hErg).stationary_pos_iff_mem_uniqueClosedClass s).mpr
      (hErg.2.2.1.uniqueClosedClass_eq_univ (unichain_of_erg hErg) ▸ Set.mem_univ s)
/-- Minimum stationary probability $\mathcal{K}_{\min} = \min_{s \in \mathcal{S}} \kappa(s)$. -/
noncomputable def nStepMinStationary [Nonempty S] [Fintype A] (P : S → A → S → ℝ)
    (π : Matrix S A ℝ) : ℝ := univ.inf' univ_nonempty (nStepStationary P π)
/-- Strict positivity of `nStepMinStationary P π` under `IsNStepTDErgodic P π`. -/
theorem nStepMinStationary_pos [Nonempty S] [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hErg : IsNStepTDErgodic P π) : 0 < nStepMinStationary P π :=
  (lt_inf'_iff univ_nonempty).mpr fun s _ ↦ nStepStationary_pos hErg s
/-- Upper bound `nStepMinStationary P π ≤ 1` under `IsNStepTDErgodic P π`. -/
theorem nStepMinStationary_le_one [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) : nStepMinStationary P π ≤ 1 :=
  (inf'_le _ (mem_univ (Classical.arbitrary S))).trans ((isProbDist_nStepStationary hErg).le_one _)
/-- Pointwise lower bound `nStepMinStationary P π ≤ nStepStationary P π s`. -/
theorem nStepMinStationary_le [Nonempty S] [Fintype A] (P : S → A → S → ℝ) (π : Matrix S A ℝ)
    (s : S) : nStepMinStationary P π ≤ nStepStationary P π s := inf'_le _ (mem_univ s)
/-- Common $\ell_p$ contraction factor $\beta_3 = 1 - \mathcal{K}_{\min}(1 - \gamma^n)$. -/
noncomputable def nStepContractionFactor [Nonempty S] [Fintype A] (P : S → A → S → ℝ)
    (π : Matrix S A ℝ) (γ : ℝ) (n : ℕ) : ℝ := 1 - nStepMinStationary P π * (1 - γ ^ n)
/-- Unfolding formula for `nStepContractionFactor`. -/
theorem nStepContractionFactor_def [Nonempty S] [Fintype A] (P : S → A → S → ℝ)
    (π : Matrix S A ℝ) (γ : ℝ) (n : ℕ) :
    nStepContractionFactor P π γ n = 1 - nStepMinStationary P π * (1 - γ ^ n) := rfl
/-- Contraction factor $\beta_3 \in (0, 1)$ for $1 \le n$ and $\gamma \in (0, 1)$. -/
theorem nStepContractionFactor_mem_Ioo [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) : nStepContractionFactor P π γ n ∈ Set.Ioo (0 : ℝ) 1 := by
  have hk0 := nStepMinStationary_pos hErg; have hk1 := nStepMinStationary_le_one hErg
  have hgn0 : 0 < γ ^ n := pow_pos hγ.1 n
  have hgn1 : γ ^ n < 1 := pow_lt_one₀ hγ.1.le hγ.2 (by omega)
  rw [nStepContractionFactor_def, Set.mem_Ioo]; exact ⟨by nlinarith, by nlinarith⟩

/-- Sharp Euclidean Lipschitz bound $\|F(V_1, y) - F(V_2, y)\|_2 \le \sqrt{2}\|V_1 - V_2\|_2$
obtained by canceling $(V_1 - V_2)(s_0)$ at $s = s_0$. -/
theorem norm_nStepTDOp_sub_le_sqrt_two (R : S → A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (n : ℕ) (V₁ V₂ : EuclideanSpace ℝ S) (y : StepWindow S A n) :
    ‖nStepTDOp R γ n V₁ y - nStepTDOp R γ n V₂ y‖ ≤ Real.sqrt 2 * ‖V₁ - V₂‖ := by
  let d := V₁ - V₂; let s₀ := stepWindowState y 0; let sₙ := stepWindowState y (.last n)
  have hcoord (s : S) : (nStepTDOp R γ n V₁ y - nStepTDOp R γ n V₂ y).ofLp s =
      if s₀ = s then γ ^ n * d.ofLp sₙ else d.ofLp s := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, nStepTDOp_apply, nStepTemporalDiff_apply, d, s₀, sₙ]
    split_ifs with h <;> [subst h; skip] <;> ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq]
  simp_rw [hcoord, Real.norm_eq_abs, sq_abs]
  rw [← add_sum_erase univ _ (mem_univ s₀), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hnd : ‖d‖ ^ 2 = ∑ s : S, (d.ofLp s) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
  have hgn : (γ ^ n) ^ 2 ≤ 1 := by nlinarith [pow_nonneg hγ0 n, pow_le_one₀ hγ0 hγ1 (n := n)]
  have h1 : (γ ^ n * d.ofLp sₙ) ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [mul_pow, hnd]
    have hsn := single_le_sum (f := fun s : S ↦ (d.ofLp s) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (mem_univ sₙ)
    nlinarith [sq_nonneg (d.ofLp sₙ)]
  have h2 : ∑ s ∈ univ.erase s₀, (if s₀ = s then γ ^ n * d.ofLp sₙ else d.ofLp s) ^ 2 ≤
      ‖d‖ ^ 2 := by
    rw [hnd]; refine (sum_le_sum fun s hs ↦ ?_).trans (sum_le_univ_sum_of_nonneg fun _ ↦
      sq_nonneg _); rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (mem_erase.mp hs).1]
  linarith
/-- Uniform Euclidean Lipschitz bound $\|F(V_1, y) - F(V_2, y)\|_2 \le 2\|V_1 - V_2\|_2$. -/
theorem norm_nStepTDOp_sub_le (R : S → A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (n : ℕ)
    (V₁ V₂ : EuclideanSpace ℝ S) (y : StepWindow S A n) :
    ‖nStepTDOp R γ n V₁ y - nStepTDOp R γ n V₂ y‖ ≤ 2 * ‖V₁ - V₂‖ :=
  (norm_nStepTDOp_sub_le_sqrt_two R hγ0 hγ1 n V₁ V₂ y).trans <|
    mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (norm_nonneg _)
/-- Uniform Euclidean norm bound at zero: $\|F(0, y)\|_2 \le (1 - \gamma)^{-1}$. -/
theorem norm_nStepTDOp_zero_le {R : S → A → ℝ} (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (y : StepWindow S A n) :
    ‖nStepTDOp R γ n 0 y‖ ≤ 1 / (1 - γ) := by
  let c : ℝ := ∑ i : Fin n, γ ^ i.1 * R (stepWindowState y i.castSucc) (stepWindowAct y i)
  have hgeom : ∑ i ∈ range n, γ ^ i ≤ 1 / (1 - γ) := one_div (1 - γ) ▸
    tsum_geometric_of_lt_one hγ.1.le hγ.2 ▸ (summable_geometric_of_lt_one hγ.1.le hγ.2).sum_le_tsum
      _ fun _ _ ↦ pow_nonneg hγ.1.le _
  have hc1 : c ≤ 1 / (1 - γ) := (sum_le_sum fun i _ ↦ mul_le_of_le_one_right
    (pow_nonneg hγ.1.le _) (hR _ _).2).trans (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ γ ^ i) n ▸
    hgeom)
  refine le_of_sq_le_sq ?_ (div_nonneg zero_le_one (sub_pos.mpr hγ.2).le)
  rw [EuclideanSpace.norm_sq_eq]
  have hpt (s : S) : ‖(nStepTDOp R γ n 0 y).ofLp s‖ ^ 2 =
      if stepWindowState y 0 = s then c ^ 2 else 0 := by
    simp only [nStepTDOp_apply, WithLp.ofLp_zero, Pi.zero_apply, nStepTemporalDiff_apply,
      mul_zero, add_zero, sub_zero, Real.norm_eq_abs, sq_abs]; split_ifs <;> simp [c]
  simp only [hpt, sum_ite_eq, mem_univ, ↓reduceIte]
  exact pow_le_pow_left₀ (sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hγ.1.le _) (hR _ _).1) hc1 2
/-- Uniform Lipschitz/zero-bound witness for `nStepTDOp` with $A_1 = 2$, $B_1 = (1-\gamma)^{-1}$. -/
theorem isUniformlyLipschitzBounded_nStepTDOp {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    IsUniformlyLipschitzBounded (l2Seminorm S) (nStepTDOp R γ n) 2 (1 / (1 - γ)) :=
  ⟨by norm_num, div_pos zero_lt_one (sub_pos.mpr hγ.2),
    fun V₁ V₂ y ↦ norm_nStepTDOp_sub_le R hγ.1.le hγ.2.le n V₁ V₂ y,
    fun y ↦ norm_nStepTDOp_zero_le hR hγ n y⟩
/-- Geometric TV mixing of `stepWindowMatrix P π n` toward `stepWindowStationary` for $n \ge 1$. -/
theorem hasGeometricTVMixing_stepWindowMatrix [Nonempty S] [Fintype A] [DecidableEq A]
    {P : S → A → S → ℝ} {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C₃ > 0, ∃ σ₃ ∈ Set.Ioo (0 : ℝ) 1, HasGeometricTVMixing (stepWindowMatrix P π n)
        (stepWindowStationary P π (nStepStationary P π) n) (max 1 C₃ / σ₃ ^ n) σ₃ ∧
      ∀ k : ℕ, (stepWindowMatrix P π n).maxTvDist
        (stepWindowStationary P π (nStepStationary P π) n) (k + n) ≤ C₃ * σ₃ ^ k := by
  let _ : Nonempty A := nonempty_act_of_erg hErg
  have hPπ := isStochasticMatrix_mdpPolicyTransitionMatrix hErg.1 hErg.2.1
  have hκp := isProbDist_nStepStationary hErg; have hκs := isStationaryMeasure_nStepStationary hErg
  obtain ⟨C₃, hC₃, σ₃, ⟨hσ₀, hσ₁⟩, hm⟩ := exists_geometric_tv_mixing_of_isIrreducible_isAperiodic
    hPπ hErg.2.2.1 hErg.2.2.2 hκp hκs
  exact ⟨C₃, hC₃, σ₃, ⟨hσ₀, hσ₁⟩, ⟨isStochasticMatrix_stepWindowMatrix hErg.1 hErg.2.1 n,
      isProbDist_stepWindowStationary hErg.1 hErg.2.1 hκp n,
      isStationaryMeasure_stepWindowStationary hκs n,
      fun μY hp hs ↦ (nStepStationary_eq_stationary hErg).symm ▸
        eq_stepWindowStationary_of_isUnichain hErg.1 hErg.2.1 (unichain_of_erg hErg) hn hp hs,
      div_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C₃)) (pow_pos hσ₀ _), hσ₀, hσ₁,
      exists_geometric_tv_mixing_stepWindow hErg.1 hErg.2.1 hκp hn hσ₀ hσ₁ hm⟩,
    fun k ↦ (maxTvDist_stepWindowMatrix_add hErg.1 hErg.2.1 _ hn k).trans_le (hm k)⟩

/-- System matrix $G = I - \mathcal{K} \sum_{i=0}^{n-1} (\gamma P_\pi)^i (I - \gamma P_\pi)$
of the expected $n$-step TD operator. -/
noncomputable def nStepTDContractionMatrix [Fintype A] (P : S → A → S → ℝ) (π : Matrix S A ℝ)
    (κ : S → ℝ) (γ : ℝ) (n : ℕ) : Matrix S S ℝ :=
  1 - diagonal κ * (∑ i ∈ range n, (γ • mdpPolicyTransitionMatrix P π) ^ i) *
    (1 - γ • mdpPolicyTransitionMatrix P π)
/-- Telescoping matrix identity $G = (I - \mathcal{K}) + \mathcal{K}(\gamma^n P_\pi^n)$. -/
theorem nStepTDContractionMatrix_eq [Fintype A] (P : S → A → S → ℝ) (π : Matrix S A ℝ)
    (κ : S → ℝ) (γ : ℝ) (n : ℕ) :
    nStepTDContractionMatrix P π κ γ n =
      (1 - diagonal κ) + diagonal κ * (γ ^ n • (mdpPolicyTransitionMatrix P π) ^ n) := by
  have htel : (∑ i ∈ range n, (γ • mdpPolicyTransitionMatrix P π) ^ i) *
      (1 - γ • mdpPolicyTransitionMatrix P π) = 1 - (γ • mdpPolicyTransitionMatrix P π) ^ n := by
    rw [sum_mul, sum_congr rfl fun i _ ↦ by rw [mul_sub, mul_one, ← pow_succ],
      sum_range_sub' (fun i ↦ (γ • mdpPolicyTransitionMatrix P π) ^ i) n, pow_zero]
  dsimp only [nStepTDContractionMatrix]
  rw [Matrix.mul_assoc, htel, smul_pow, mul_sub, mul_one]; abel
private lemma Pπ_pow_mulVec_one [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    ∀ n : ℕ, (mdpPolicyTransitionMatrix P π ^ n) *ᵥ (1 : S → ℝ) = 1
  | 0 => by simp
  | m + 1 => by
    have h1 : mdpPolicyTransitionMatrix P π *ᵥ (1 : S → ℝ) = 1 := funext fun u ↦ by
      simpa [mulVec, dotProduct] using
        (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ).row_sum u
    rw [pow_succ, ← mulVec_mulVec, h1, Pπ_pow_mulVec_one hP hπ m]
private noncomputable def pathWt (P : S → A → S → ℝ) (π : Matrix S A ℝ) (n : ℕ)
    (s₀ : S) (ps : Fin n → A × S) : ℝ :=
  ∏ i : Fin n, π (stepWindowState (s₀, ps) i.castSucc) (ps i).1 *
    P (stepWindowState (s₀, ps) i.castSucc) (ps i).1 (ps i).2
omit [Fintype S] [DecidableEq S] in
private lemma stepWindowState_cons (s₀ : S) (p : A × S) {n : ℕ} (ps : Fin n → A × S)
    (i : Fin (n + 1)) :
    stepWindowState (s₀, Fin.cons p ps) i.succ = stepWindowState (p.2, ps) i := by
  cases i using Fin.cases <;> rfl
omit [Fintype S] [DecidableEq S] in
private lemma pathWt_cons (P : S → A → S → ℝ) (π : Matrix S A ℝ) {n : ℕ}
    (s₀ : S) (p : A × S) (ps : Fin n → A × S) :
    pathWt P π (n + 1) s₀ (Fin.cons p ps) = (π s₀ p.1 * P s₀ p.1 p.2) * pathWt P π n p.2 ps := by
  simp only [pathWt, Fin.prod_univ_succ, Fin.castSucc_zero, stepWindowState_zero, Fin.cons_zero]
  exact congrArg _ (prod_congr rfl fun j _ ↦ by
    rw [← Fin.succ_castSucc, stepWindowState_cons, Fin.cons_succ])
private lemma pathWt_mulVec [Fintype A] (P : S → A → S → ℝ) (π : Matrix S A ℝ) (g : S → ℝ) :
    ∀ (n : ℕ) (s₀ : S),
      ∑ ps : Fin n → A × S, pathWt P π n s₀ ps * g (stepWindowState (s₀, ps) (.last n)) =
        ((mdpPolicyTransitionMatrix P π ^ n) *ᵥ g) s₀
  | 0, s₀ => by simp [pathWt]
  | n + 1, s₀ => by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ A × S)).sum_comp, Fintype.sum_prod_type]
    have h1 (p : A × S) : ∑ ps : Fin n → A × S, pathWt P π (n + 1) s₀ (Fin.cons p ps) *
        g (stepWindowState (s₀, Fin.cons p ps) (.last (n + 1))) =
        (π s₀ p.1 * P s₀ p.1 p.2) * ((mdpPolicyTransitionMatrix P π ^ n) *ᵥ g) p.2 := by
      simp_rw [pathWt_cons, ← Fin.succ_last, stepWindowState_cons, mul_assoc, ← mul_sum,
        pathWt_mulVec P π g n p.2]
    simp only [Fin.consEquiv_apply]
    rw [sum_congr rfl fun p _ ↦ h1 p, Fintype.sum_prod_type, pow_succ', ← mulVec_mulVec,
      mulVec_apply, dotProduct, sum_comm]
    refine sum_congr rfl fun s₁ _ ↦ ?_
    simp only [Matrix.row_apply, mdpPolicyTransitionMatrix_apply, sum_mul]
    exact sum_congr rfl fun a₀ _ ↦ by ring
omit [DecidableEq S] in
private lemma pathWt_sum_eq_one [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (n : ℕ) (s : S) :
    ∑ ps : Fin n → A × S, pathWt P π n s ps = 1 := by
  classical
  simpa using (pathWt_mulVec P π (fun _ ↦ 1) n s).trans (congrFun (Pπ_pow_mulVec_one hP hπ n) s)
private lemma pathWt_reward [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (R : S → A → ℝ) (γ : ℝ) :
    ∀ (n : ℕ) (s₀ : S), ∑ ps : Fin n → A × S, pathWt P π n s₀ ps *
          (∑ i : Fin n, γ ^ i.1 * R (stepWindowState (s₀, ps) i.castSucc) (ps i).1) =
        ((∑ i ∈ range n, (γ • mdpPolicyTransitionMatrix P π) ^ i) *ᵥ mdpPolicyCost R π) s₀
  | 0, s₀ => by simp
  | n + 1, s₀ => by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ A × S)).sum_comp, Fintype.sum_prod_type]
    have h1 (p : A × S) : ∑ ps : Fin n → A × S, pathWt P π (n + 1) s₀ (Fin.cons p ps) *
          (∑ i : Fin (n + 1), γ ^ i.1 * R (stepWindowState (s₀, Fin.cons p ps) i.castSucc)
            ((Fin.cons p ps : Fin (n + 1) → A × S) i).1) =
        (π s₀ p.1 * P s₀ p.1 p.2) * (R s₀ p.1 + γ * ((∑ i ∈ range n,
          (γ • mdpPolicyTransitionMatrix P π) ^ i) *ᵥ mdpPolicyCost R π) p.2) := by
      have hterm (ps : Fin n → A × S) :
          (∑ i : Fin (n + 1), γ ^ i.1 * R (stepWindowState (s₀, Fin.cons p ps) i.castSucc)
            ((Fin.cons p ps : Fin (n + 1) → A × S) i).1) = R s₀ p.1 + γ * ∑ j : Fin n,
            γ ^ j.1 * R (stepWindowState (p.2, ps) j.castSucc) (ps j).1 := by
        rw [Fin.sum_univ_succ]; simp only [Fin.castSucc_zero, stepWindowState_zero, Fin.val_zero,
          pow_zero, one_mul, Fin.cons_zero, Fin.val_succ, pow_succ', mul_sum]
        exact congrArg _ (sum_congr rfl fun j _ ↦ by
          rw [← Fin.succ_castSucc, stepWindowState_cons, Fin.cons_succ]; ring)
      simp_rw [hterm, mul_add, sum_add_distrib, pathWt_cons, mul_assoc, ← mul_sum]
      refine congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) (congrArg _ (congrArg _ ?_))
        (congrArg _ (congrArg _ ?_))
      · rw [← sum_mul, pathWt_sum_eq_one hP hπ n p.2, one_mul]
      · simp_rw [mul_left_comm (pathWt P π n p.2 _) γ, ← mul_sum, pathWt_reward hP hπ R γ n p.2]
    simp only [Fin.consEquiv_apply]
    rw [sum_congr rfl fun p _ ↦ h1 p, Fintype.sum_prod_type]; simp_rw [mul_add, sum_add_distrib]
    have hRπ : ∑ a₀ : A, ∑ s₁ : S, π s₀ a₀ * P s₀ a₀ s₁ * R s₀ a₀ = mdpPolicyCost R π s₀ := by
      simp_rw [mul_right_comm (π s₀ _) _ (R s₀ _), ← mul_sum, hP.sum_eq_one, mul_one]
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    have htail : ∑ a₀ : A, ∑ s₁ : S, π s₀ a₀ * P s₀ a₀ s₁ * (γ * ((∑ i ∈ range n,
          (γ • mdpPolicyTransitionMatrix P π) ^ i) *ᵥ mdpPolicyCost R π) s₁) =
        ((∑ i ∈ range n, (γ • mdpPolicyTransitionMatrix P π) ^ (i + 1)) *ᵥ
          mdpPolicyCost R π) s₀ := by
      rw [sum_comm]
      trans ((γ • mdpPolicyTransitionMatrix P π) *ᵥ ((∑ i ∈ range n,
          (γ • mdpPolicyTransitionMatrix P π) ^ i) *ᵥ mdpPolicyCost R π)) s₀
      · simp only [mulVec_apply, dotProduct, Matrix.row_apply, Matrix.smul_apply, smul_eq_mul,
          mdpPolicyTransitionMatrix_apply]
        refine sum_congr rfl fun s₁ _ ↦ ?_
        rw [← sum_mul, sum_congr rfl fun _ _ ↦ mul_comm (π s₀ _) _]; ring
      · rw [mulVec_mulVec, Matrix.mul_sum, sum_mulVec, Finset.sum_apply]
        simp_rw [← pow_succ']; simp only [sum_mulVec, Finset.sum_apply]
    rw [hRπ, htail, sum_range_succ' (fun i ↦ (γ • mdpPolicyTransitionMatrix P π) ^ i) n]
    simp only [add_mulVec, pow_zero, one_mulVec, Pi.add_apply]; rw [add_comm]
/-- Explicit matrix representation of the expected $n$-step TD operator $\bar{F}(V)$. -/
theorem expectedOp_nStepTDOp_eq [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) {κ : S → ℝ} (hκp : IsProbDist κ)
    (R : S → A → ℝ) (γ : ℝ) (n : ℕ) (V : EuclideanSpace ℝ S) :
    expectedOp (nStepTDOp R γ n) (stepWindowStationary P π κ n) V =
      WithLp.toLp 2 (nStepTDContractionMatrix P π κ γ n *ᵥ V.ofLp +
        (diagonal κ * ∑ i ∈ range n, (γ • mdpPolicyTransitionMatrix P π) ^ i) *ᵥ
          mdpPolicyCost R π) := by
  have hμp := isProbDist_stepWindowStationary hP hπ hκp n; ext s
  rw [expectedOp_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, nStepTDOp_apply, Pi.add_apply]
  rw [show (∑ y : StepWindow S A n, stepWindowStationary P π κ n y *
      ((if stepWindowState y 0 = s then nStepTemporalDiff R γ n V.ofLp y else 0) + V.ofLp s)) =
      (∑ y : StepWindow S A n, stepWindowStationary P π κ n y *
        (if stepWindowState y 0 = s then nStepTemporalDiff R γ n V.ofLp y else 0)) + V.ofLp s by
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, hμp.sum_eq_one, one_mul], Fintype.sum_prod_type]
  have hstep : (∑ x : S, ∑ ps : Fin n → A × S, stepWindowStationary P π κ n (x, ps) *
        (if stepWindowState (x, ps) 0 = s then nStepTemporalDiff R γ n V.ofLp (x, ps) else 0)) =
      κ s * ∑ ps : Fin n → A × S, pathWt P π n s ps * nStepTemporalDiff R γ n V.ofLp (s, ps) := by
    rw [sum_eq_single s]
    · have hsws (ps : Fin n → A × S) : stepWindowStationary P π κ n (s, ps) =
          κ s * pathWt P π n s ps := rfl
      simp only [stepWindowState_zero, ↓reduceIte, hsws, mul_sum]
      exact sum_congr rfl fun ps _ ↦ by ring
    · intro x _ hx; simp [hx]
    · simp
  have hdiff : ∑ ps : Fin n → A × S, pathWt P π n s ps * nStepTemporalDiff R γ n V.ofLp (s, ps) =
      ((∑ i ∈ range n, (γ • mdpPolicyTransitionMatrix P π) ^ i) *ᵥ mdpPolicyCost R π) s +
        γ ^ n * ((mdpPolicyTransitionMatrix P π ^ n) *ᵥ V.ofLp) s - V.ofLp s := by
    simp only [nStepTemporalDiff_apply, stepWindowAct_apply, stepWindowState_zero]
    simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← mul_assoc,
      mul_comm (pathWt P π n s _) (γ ^ n), mul_assoc, ← mul_sum, pathWt_mulVec,
      ← sum_mul, pathWt_sum_eq_one hP hπ n s, one_mul, pathWt_reward hP hπ R γ n s]
  rw [hstep, hdiff, nStepTDContractionMatrix_eq]
  simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.sub_apply,
    mulVec_diagonal, smul_mulVec, Pi.smul_apply, smul_eq_mul]; ring
private lemma G_nonneg [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) {κ : S → ℝ} (hκ : IsProbDist κ)
    {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (s s' : S) : 0 ≤ nStepTDContractionMatrix P π κ γ n s s' := by
  rw [nStepTDContractionMatrix_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.mul_apply, diagonal_apply]
  have h1K : 0 ≤ (if s = s' then (1 : ℝ) else 0) - if s = s' then κ s else 0 := by
    by_cases h : s = s' <;> simp [h, hκ.le_one]
  have hK (w : S) : 0 ≤ diagonal κ s w := by
    simp only [diagonal_apply]; split_ifs with h <;> [exact h ▸ hκ.nonneg _; exact le_rfl]
  have hPn (w : S) : 0 ≤ (γ ^ n • (mdpPolicyTransitionMatrix P π) ^ n) w s' := by
    rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg (pow_nonneg hγ n)
      (((isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ).pow n).nonneg w s')
  linarith [sum_nonneg fun w (_ : w ∈ univ) ↦ mul_nonneg (hK w) (hPn w)]
private lemma G_norms_le [Nonempty S] [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hErg : IsNStepTDErgodic P π) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    let G := nStepTDContractionMatrix P π (nStepStationary P π) γ n
    G.maxColL1Norm ≤ nStepContractionFactor P π γ n ∧
      G.maxRowL1Norm ≤ nStepContractionFactor P π γ n := by
  intro G; let κ := nStepStationary P π
  have hκp := isProbDist_nStepStationary hErg; have hκs := isStationaryMeasure_nStepStationary hErg
  have hκn : κ ᵥ* mdpPolicyTransitionMatrix P π ^ n = κ :=
    (isStationaryMeasure_iff _ _).mp (hκs.pow n)
  have hGnn := G_nonneg hErg.1 hErg.2.1 hκp hγ0 n
  have hβ0 : 0 ≤ nStepContractionFactor P π γ n := by
    have := pow_nonneg hγ0 n; have := pow_le_one₀ hγ0 hγ1 (n := n)
    rw [nStepContractionFactor_def]; nlinarith [nStepMinStationary_le_one hErg]
  have h1K : (1 : S → ℝ) ᵥ* diagonal κ = κ :=
    funext fun j ↦ by simp [vecMul, dotProduct, diagonal_apply]
  have htl (s : S) : 1 - κ s * (1 - γ ^ n) ≤ nStepContractionFactor P π γ n :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (nStepMinStationary_le P π s)
      (sub_nonneg.mpr (pow_le_one₀ hγ0 hγ1))) 1
  refine ⟨(maxColL1Norm_le_iff G).mpr ⟨hβ0, fun s' ↦ ?_⟩,
    (maxRowL1Norm_le_iff G).mpr ⟨hβ0, fun s ↦ ?_⟩⟩
  · have hc : G.colL1Norm s' = ((1 : S → ℝ) ᵥ* G) s' := by
      rw [colL1Norm_def]; simp only [vecMul, dotProduct, Pi.one_apply, one_mul, Real.norm_eq_abs]
      exact sum_congr rfl fun x _ ↦ abs_of_nonneg (hGnn x s')
    have h1 : (1 : S → ℝ) ᵥ* G = fun u ↦ 1 - κ u * (1 - γ ^ n) := by
      ext u; change ((1 : S → ℝ) ᵥ* nStepTDContractionMatrix P π κ γ n) u = _
      rw [nStepTDContractionMatrix_eq]
      simp only [vecMul_add, vecMul_sub, vecMul_one, ← vecMul_vecMul, h1K, vecMul_smul, hκn,
        Pi.add_apply, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact (hc.trans (congrFun h1 s')).trans_le (htl s')
  · have hr : G.rowL1Norm s = (G *ᵥ (1 : S → ℝ)) s := by
      rw [rowL1Norm_def]; simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Real.norm_eq_abs]
      exact sum_congr rfl fun x _ ↦ abs_of_nonneg (hGnn s x)
    have h1 : G *ᵥ (1 : S → ℝ) = fun u ↦ 1 - κ u * (1 - γ ^ n) := by
      ext u; dsimp only [G]
      simp only [nStepTDContractionMatrix_eq, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec,
        smul_mulVec, Pπ_pow_mulVec_one hErg.1 hErg.2.1 n, mulVec_diagonal, Pi.add_apply,
        Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one]; ring
    exact (hr.trans (congrFun h1 s)).trans_le (htl s)
/-- Uniform $\ell_p$ contraction ($1 \le p \le \infty$) of $\bar{F}$ with factor $\beta_3$. -/
theorem norm_expectedOp_nStepTDOp_sub_lp_le [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) (R : S → A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (n : ℕ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (V₁ V₂ : PiLp p (fun _ : S ↦ ℝ)) :
    ‖(WithLp.toLp p (expectedOp (nStepTDOp R γ n)
        (stepWindowStationary P π (nStepStationary P π) n) (WithLp.toLp 2 V₁.ofLp)).ofLp :
        PiLp p (fun _ : S ↦ ℝ)) -
      (WithLp.toLp p (expectedOp (nStepTDOp R γ n)
        (stepWindowStationary P π (nStepStationary P π) n) (WithLp.toLp 2 V₂.ofLp)).ofLp :
        PiLp p (fun _ : S ↦ ℝ))‖ ≤ nStepContractionFactor P π γ n * ‖V₁ - V₂‖ := by
  let G := nStepTDContractionMatrix P π (nStepStationary P π) γ n
  have hκp := isProbDist_nStepStationary hErg
  rw [show (WithLp.toLp p (expectedOp (nStepTDOp R γ n)
        (stepWindowStationary P π (nStepStationary P π) n) (WithLp.toLp 2 V₁.ofLp)).ofLp :
        PiLp p (fun _ : S ↦ ℝ)) -
      (WithLp.toLp p (expectedOp (nStepTDOp R γ n)
        (stepWindowStationary P π (nStepStationary P π) n) (WithLp.toLp 2 V₂.ofLp)).ofLp :
        PiLp p (fun _ : S ↦ ℝ)) = WithLp.toLp p (G *ᵥ (V₁ - V₂).ofLp) by
    ext s; rw [expectedOp_nStepTDOp_eq hErg.1 hErg.2.1 hκp R γ n,
      expectedOp_nStepTDOp_eq hErg.1 hErg.2.1 hκp R γ n]; simp [G, mulVec_sub]]
  obtain ⟨hcol, hrow⟩ := G_norms_le hErg hγ0 hγ1 n
  exact nonneg_matrix_lp_norm_le_of_le (G_nonneg hErg.1 hErg.2.1 hκp hγ0 n) hcol hrow hp1 (V₁ - V₂)
/-- Euclidean ($\ell_2$) contraction inequality for the expected $n$-step TD operator. -/
theorem norm_expectedOp_nStepTDOp_sub_le [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) (R : S → A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (n : ℕ) (V₁ V₂ : EuclideanSpace ℝ S) :
    ‖expectedOp (nStepTDOp R γ n) (stepWindowStationary P π (nStepStationary P π) n) V₁ -
      expectedOp (nStepTDOp R γ n) (stepWindowStationary P π (nStepStationary P π) n) V₂‖ ≤
      nStepContractionFactor P π γ n * ‖V₁ - V₂‖ :=
  norm_expectedOp_nStepTDOp_sub_lp_le hErg R hγ0 hγ1 n (by norm_num) V₁ V₂
/-- `IsExpectedContraction` witness for `expectedOp (nStepTDOp R γ n)` in `l2Seminorm S`. -/
theorem isExpectedContraction_nStepTDOp [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) (R : S → A → ℝ) :
    IsExpectedContraction (l2Seminorm S)
      (expectedOp (nStepTDOp R γ n) (stepWindowStationary P π (nStepStationary P π) n))
      (nStepContractionFactor P π γ n) :=
  let hβ := nStepContractionFactor_mem_Ioo hErg hγ hn
  ⟨hβ.1, hβ.2, fun V₁ V₂ ↦ norm_expectedOp_nStepTDOp_sub_le hErg R hγ.1.le hγ.2.le n V₁ V₂⟩
/-- Fixed-point property $\bar{F}(V_\pi) = V_\pi$ for the policy value function. -/
theorem expectedOp_nStepTDOp_mdpPolicyValue [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) (R : S → A → ℝ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    expectedOp (nStepTDOp R γ n) (stepWindowStationary P π (nStepStationary P π) n)
      (WithLp.toLp 2 (mdpPolicyValue P R γ π)) = WithLp.toLp 2 (mdpPolicyValue P R γ π) := by
  rw [expectedOp_nStepTDOp_eq hErg.1 hErg.2.1 (isProbDist_nStepStationary hErg) R γ n]; ext s
  simp only [nStepTDContractionMatrix, sub_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply]
  rw [← mulVec_mulVec, bellman_matrix_eq_mdpPolicyCost hErg.1 R hγ.1.le hγ.2 hErg.2.1]; ring
/-- Uniqueness of the fixed point $V_\pi$ of $\bar{F}$ for $n \ge 1$. -/
theorem eq_mdpPolicyValue_of_expectedOp_nStepTDOp [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) (R : S → A → ℝ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {V : EuclideanSpace ℝ S}
    (hV : expectedOp (nStepTDOp R γ n)
      (stepWindowStationary P π (nStepStationary P π) n) V = V) :
    V = WithLp.toLp 2 (mdpPolicyValue P R γ π) := by
  let Vπ : EuclideanSpace ℝ S := WithLp.toLp 2 (mdpPolicyValue P R γ π)
  have hc := norm_expectedOp_nStepTDOp_sub_le hErg R hγ.1.le hγ.2.le n V Vπ
  rw [hV, expectedOp_nStepTDOp_mdpPolicyValue hErg R hγ n] at hc
  have hβ1 := (nStepContractionFactor_mem_Ioo hErg hγ hn).2
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (V - Vπ)]))
/-- Identification of `saFixedPoint` of the expected $n$-step TD operator with `V_π`. -/
theorem saFixedPoint_nStepTDOp_eq [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) (R : S → A → ℝ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    saFixedPoint (l2Seminorm S)
        (expectedOp (nStepTDOp R γ n) (stepWindowStationary P π (nStepStationary P π) n)) =
      WithLp.toLp 2 (mdpPolicyValue P R γ π) :=
  ((isExpectedContraction_nStepTDOp hErg hγ hn R).eq_saFixedPoint
    (fun _ ↦ eq_zero_of_l2Seminorm_eq_zero)
    (expectedOp_nStepTDOp_mdpPolicyValue hErg R hγ n)).symm
end Properties

/-! ### 3. Finite-Sample Convergence Bounds (Constant and Linear Step Sizes) -/
section FiniteSample
variable {S A Ω : Type*} [Fintype S]

/-- Exact initial-error constant $\hat{c}_1 = (\|V_0 - V_\pi\|_2 + \|V_0\|_2 +
\frac{1}{3(1 - \gamma)})^2$ from $A = 3$ and $B = \frac{1}{1 - \gamma}$. -/
noncomputable def nStepTDConstC1 (γ : ℝ) (V₀ Vπ : EuclideanSpace ℝ S) : ℝ :=
  (‖V₀ - Vπ‖ + ‖V₀‖ + 1 / (3 * (1 - γ))) ^ 2
/-- Unfolding formula for `nStepTDConstC1`. -/
theorem nStepTDConstC1_def (γ : ℝ) (V₀ Vπ : EuclideanSpace ℝ S) :
    nStepTDConstC1 γ V₀ Vπ = (‖V₀ - Vπ‖ + ‖V₀‖ + 1 / (3 * (1 - γ))) ^ 2 := rfl
/-- When $\gamma \le 11/12$, $\frac{1}{3(1-\gamma)} \le 4$ and hence
`nStepTDConstC1 γ V₀ Vπ ≤ (‖V₀ - Vπ‖ + ‖V₀‖ + 4) ^ 2`. -/
theorem nStepTDConstC1_le_four_of_le {γ : ℝ} (hγ1 : γ ≤ 11 / 12) (V₀ Vπ : EuclideanSpace ℝ S) :
    nStepTDConstC1 γ V₀ Vπ ≤ (‖V₀ - Vπ‖ + ‖V₀‖ + 4) ^ 2 := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hle : 1 / (3 * (1 - γ)) ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [nStepTDConstC1_def]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
/-- Stationary noise-variance constant $\hat{c}_2 = 228 (4(1 - \gamma)\|V_\pi\|_2 + 1)^2$. -/
noncomputable def nStepTDConstC2 (γ : ℝ) (Vπ : EuclideanSpace ℝ S) : ℝ :=
  228 * (4 * (1 - γ) * ‖Vπ‖ + 1) ^ 2
/-- Unfolding formula for `nStepTDConstC2`. -/
theorem nStepTDConstC2_def (γ : ℝ) (Vπ : EuclideanSpace ℝ S) :
    nStepTDConstC2 γ Vπ = 228 * (4 * (1 - γ) * ‖Vπ‖ + 1) ^ 2 := rfl
private lemma saC2_le_nStepTDConstC2 {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Vπ : EuclideanSpace ℝ S) :
    228 * saConstC2 (l2Seminorm S) Vπ (effLip 2 0) (effBound (1 / (1 - γ)) 0) ≤
      nStepTDConstC2 γ Vπ / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  rw [saConstC2_def, effLip_def, effBound_def, nStepTDConstC2_def, l2Seminorm_apply]
  have h0 : (2 + 0 + 1) * ‖Vπ‖ + (1 / (1 - γ) + 0) = (3 * (1 - γ) * ‖Vπ‖ + 1) / (1 - γ) := by
    field_simp [h1γ.ne']; ring
  have hsq : (3 * (1 - γ) * ‖Vπ‖ + 1) ^ 2 ≤ (4 * (1 - γ) * ‖Vπ‖ + 1) ^ 2 :=
    pow_le_pow_left₀ (by nlinarith [norm_nonneg Vπ, h1γ]) (by nlinarith [norm_nonneg Vπ, h1γ]) 2
  rw [h0, div_pow, show 228 * ((3 * (1 - γ) * ‖Vπ‖ + 1) ^ 2 / (1 - γ) ^ 2) =
      228 * (3 * (1 - γ) * ‖Vπ‖ + 1) ^ 2 / (1 - γ) ^ 2 by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (sq_nonneg _)
variable [DecidableEq S]
omit [DecidableEq S] in
private lemma saC1_eq_nStepTDConstC1 {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (V₀ Vπ : EuclideanSpace ℝ S) :
    saConstC1 (l2Seminorm S) V₀ Vπ (effLip 2 0) (effBound (1 / (1 - γ)) 0) =
      nStepTDConstC1 γ V₀ Vπ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  rw [saConstC1_def, effLip_def, effBound_def, nStepTDConstC1_def, l2Seminorm_apply,
    l2Seminorm_apply]; congr 1; field_simp [h1γ.ne']; ring
private lemma hasGeometricTVMixing_policy [Nonempty S] [Fintype A] {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π) :
    ∃ C > 0, ∃ σ ∈ Set.Ioo (0 : ℝ) 1,
      HasGeometricTVMixing (mdpPolicyTransitionMatrix P π) (nStepStationary P π) C σ := by
  have hPπ := isStochasticMatrix_mdpPolicyTransitionMatrix hErg.1 hErg.2.1
  have hκp := isProbDist_nStepStationary hErg; have hκs := isStationaryMeasure_nStepStationary hErg
  obtain ⟨C, hC, σ, ⟨hσ₀, hσ₁⟩, hm⟩ := exists_geometric_tv_mixing_of_isIrreducible_isAperiodic
    hPπ hErg.2.2.1 hErg.2.2.2 hκp hκs
  exact ⟨C, hC, σ, ⟨hσ₀, hσ₁⟩, hPπ, hκp, hκs, fun ν hp hs ↦
    (nStepStationary_eq_stationary hErg).symm ▸ (unichain_of_erg hErg).eq_stationary hp hs,
    hC, hσ₀, hσ₁, hm⟩
/-- Finite-sample MSE bound for constant-step-size on-policy $n$-step TD. -/
theorem nStepTD_constStep_bound [Nonempty S] [Fintype A] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π)
    {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ α : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) (hα : 0 < α) (V₀ : EuclideanSpace ℝ S)
    (hstep : α * (((mdpPolicyTransitionMatrix P π).mixingTime (nStepStationary P π) α + n : ℕ) :
      ℝ) ≤ (1 - nStepContractionFactor P π γ n) / 2052)
    {k : ℕ} (hk : (mdpPolicyTransitionMatrix P π).mixingTime (nStepStationary P π) α + n ≤ k) :
    let t_α := (mdpPolicyTransitionMatrix P π).mixingTime (nStepStationary P π) α
    let β₃ := nStepContractionFactor P π γ n
    let Vπ : EuclideanSpace ℝ S := WithLp.toLp 2 (mdpPolicyValue P R γ π)
    ∫ ω, ‖nStepTDIterate R γ n (fun _ ↦ α) S_seq A_seq V₀ k ω - Vπ‖ ^ 2 ∂μ ≤
      nStepTDConstC1 γ V₀ Vπ * (1 - (1 - β₃) * α) ^ (k - (t_α + n)) +
        nStepTDConstC2 γ Vπ * (α * ((t_α + n : ℕ) : ℝ)) / ((1 - γ) ^ 2 * (1 - β₃)) := by
  classical
  intro t_α β₃ Vπ; let _ : Nonempty A := nonempty_act_of_erg hErg
  have hβ := nStepContractionFactor_mem_Ioo hErg hγ hn; have h1β : 0 < 1 - β₃ := sub_pos.mpr hβ.2
  obtain ⟨normS, L, θ, ℓ_cs, u_cs, hS, hL, hθ, hℓ, hu, hg, hℓ_le, hu_le, _, hφ₁, hφ₂, hφ₃⟩ :=
    exists_l2_moreau_constants S hβ
  obtain ⟨_, _, _, _, hMC, _⟩ := hasGeometricTVMixing_stepWindowMatrix hErg hn
  have htv : (stepWindowMatrix P π n).maxTvDist
      (stepWindowStationary P π (nStepStationary P π) n) (t_α + n) ≤ α := by
    rw [maxTvDist_stepWindowMatrix_add hErg.1 hErg.2.1 _ hn]
    have hPrim := (isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr ⟨hErg.2.2.1, hErg.2.2.2⟩
    exact hPrim.maxTvDist_mixingTime_le (isStochasticMatrix_mdpPolicyTransitionMatrix hErg.1
      hErg.2.1) (isStationaryMeasure_nStepStationary hErg) (isProbDist_nStepStationary hErg) hα
  have hβ' : β₃ ∈ Set.Ioo (0 : ℝ) 1 := hβ
  have hmin : min ((1 - β₃) / (228 * (effLip 2 0) ^ 2)) (1 / (4 * effLip 2 0)) =
      (1 - β₃) / 2052 := by
    rw [effLip_def]; exact (min_eq_left (by linarith [hβ'.1, hβ'.2])).trans (by ring)
  have hbd := sa_constStep_from_lag (fun _ ↦ eq_zero_of_l2Seminorm_eq_zero) hS hθ hL hℓ hu
    hℓ_le hu_le hg (isUniformlyLipschitzBounded_nStepTDOp hR hγ n) hMC
    (isMarkovChain_trajStepWindow hErg.1 hErg.2.1 hT hn)
    (isExpectedContraction_nStepTDOp hErg hγ hn R) hφ₁.le hφ₃.le h1β hφ₂.ge
    (isAffineBoundedMartingaleDiff_zero (l2Seminorm S) (filtrationShift 𝒢 n) μ
      (saIterate (nStepTDOp R γ n) (fun _ ↦ α) (trajStepWindow S_seq A_seq n) 0 V₀))
    hα (by omega) htv (hstep.trans_eq hmin.symm) hk
  simp_rw [← nStepTDIterate_eq_saIterate, saFixedPoint_nStepTDOp_eq hErg R hγ hn,
    l2Seminorm_apply] at hbd
  rw [saC1_eq_nStepTDConstC1 hγ V₀ _, one_mul] at hbd
  have hvar : 228 * saConstC2 (l2Seminorm S) Vπ (effLip 2 0) (effBound (1 / (1 - γ)) 0) /
      (1 - β₃) * α * ((t_α + n : ℕ) : ℝ) ≤
      nStepTDConstC2 γ Vπ * (α * ((t_α + n : ℕ) : ℝ)) / ((1 - γ) ^ 2 * (1 - β₃)) := by
    refine (le_of_eq (by ring)).trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (saC2_le_nStepTDConstC2 hγ Vπ) (mul_nonneg hα.le (Nat.cast_nonneg _))) h1β.le).trans_eq ?_)
    field_simp [(sub_pos.mpr hγ.2).ne', h1β.ne']
  exact hbd.trans (add_le_add le_rfl hvar)
/-- Constant-step $n$-step TD bound with `(‖V₀ - Vπ‖ + ‖V₀‖ + 4) ^ 2` when $\gamma \le 11/12$. -/
theorem nStepTD_constStep_bound_of_le [Nonempty S] [Fintype A] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π)
    {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 11 / 12)
    {n : ℕ} (hn : 1 ≤ n) (hα : 0 < α) (V₀ : EuclideanSpace ℝ S)
    (hstep : α * (((mdpPolicyTransitionMatrix P π).mixingTime (nStepStationary P π) α + n : ℕ) :
      ℝ) ≤ (1 - nStepContractionFactor P π γ n) / 3648)
    {k : ℕ} (hk : (mdpPolicyTransitionMatrix P π).mixingTime (nStepStationary P π) α + n ≤ k) :
    let t_α := (mdpPolicyTransitionMatrix P π).mixingTime (nStepStationary P π) α
    let β₃ := nStepContractionFactor P π γ n
    let Vπ : EuclideanSpace ℝ S := WithLp.toLp 2 (mdpPolicyValue P R γ π)
    ∫ ω, ‖nStepTDIterate R γ n (fun _ ↦ α) S_seq A_seq V₀ k ω - Vπ‖ ^ 2 ∂μ ≤
      (‖V₀ - Vπ‖ + ‖V₀‖ + 4) ^ 2 * (1 - (1 - β₃) * α) ^ (k - (t_α + n)) +
        nStepTDConstC2 γ Vπ * (α * ((t_α + n : ℕ) : ℝ)) / ((1 - γ) ^ 2 * (1 - β₃)) := by
  intro t_α β₃ Vπ; have hγ : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ0, by linarith⟩
  have hβ := nStepContractionFactor_mem_Ioo hErg hγ hn
  have hbd := nStepTD_constStep_bound hErg hT hR hγ hn hα V₀ (hstep.trans (div_le_div_of_nonneg_left
    (sub_pos.mpr hβ.2).le (by norm_num) (by norm_num))) hk
  have hr0 : 0 ≤ 1 - (1 - β₃) * α := by
    have h1 : (1 : ℝ) ≤ (t_α + n : ℕ) := by exact_mod_cast (show 1 ≤ t_α + n by omega)
    dsimp [β₃] at *; nlinarith [hβ.1, hβ.2]
  exact hbd.trans (add_le_add (mul_le_mul_of_nonneg_right
    (nStepTDConstC1_le_four_of_le hγ1 V₀ _) (pow_nonneg hr0 _)) le_rfl)
/-- Finite-sample MSE bound for linear diminishing step sizes
$\alpha_k = \frac{2}{(1 - \beta_3)(k + h)}$. -/
theorem nStepTD_linearStep_bound [Nonempty S] [Fintype A] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π)
    {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) (V₀ : EuclideanSpace ℝ S) :
    let β₃ := nStepContractionFactor P π γ n
    let α₀ := 2 / (1 - β₃)
    let Vπ : EuclideanSpace ℝ S := WithLp.toLp 2 (mdpPolicyValue P R γ π)
    ∃ h_bar ≥ (1 : ℝ), ∀ h ≥ h_bar, ∃ K₀ ≥ 1,
      (∀ k ≤ K₀, ∀ ω,
        ‖nStepTDIterate R γ n (polyStepSeq α₀ h 1) S_seq A_seq V₀ k ω - Vπ‖ ^ 2 ≤
          nStepTDConstC1 γ V₀ Vπ) ∧
      ∀ k ≥ K₀,
        ∫ ω, ‖nStepTDIterate R γ n (polyStepSeq α₀ h 1) S_seq A_seq V₀ k ω - Vπ‖ ^ 2 ∂μ ≤
          nStepTDConstC1 γ V₀ Vπ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ 2 +
            7296 * Real.exp 1 * (4 * (1 - γ) * ‖Vπ‖ + 1) ^ 2 *
              (((mdpPolicyTransitionMatrix P π).mixingTime (nStepStationary P π)
                (polyStepSeq α₀ h 1 k) + n : ℕ) : ℝ) /
              ((1 - β₃) ^ 2 * (1 - γ) ^ 2 * ((k : ℝ) + h)) := by
  classical
  intro β₃ α₀ Vπ; let _ : Nonempty A := nonempty_act_of_erg hErg
  have hβ := nStepContractionFactor_mem_Ioo hErg hγ hn
  have h1β : 0 < 1 - β₃ := sub_pos.mpr hβ.2; have hα₀ : 0 < α₀ := div_pos zero_lt_two h1β
  obtain ⟨normS, L, θ, ℓ_cs, u_cs, hS, hL, hθ, hℓ, hu, hg, hℓ_le, hu_le, _, hφ₁, hφ₂, hφ₃⟩ :=
    exists_l2_moreau_constants S hβ
  obtain ⟨_, _, _, _, hMC, _⟩ := hasGeometricTVMixing_stepWindowMatrix hErg hn
  obtain ⟨_, _, _, _, hMC_S⟩ := hasGeometricTVMixing_policy hErg
  let Pπ := mdpPolicyTransitionMatrix P π; let κ := nStepStationary P π; let M := (1 - β₃) / 2052
  obtain ⟨h_bar, hh1, hth⟩ := exists_polyStep_lag_threshold hMC_S (by positivity : 0 < M) hα₀
    zero_lt_one le_rfl n
  refine ⟨h_bar, hh1, fun h hh ↦ ?_⟩
  have hh_1 : 1 ≤ h := hh1.trans hh; obtain ⟨_, K₀, hK₀1, hinit, hpost⟩ := hth h hh
  let α := polyStepSeq α₀ h 1; let T : ℕ → ℕ := fun j ↦ Pπ.mixingTime κ (α j) + n
  have hT_max (j : ℕ) : max (Pπ.mixingTime κ (α j) + n) 1 = T j := max_eq_left (by omega)
  have hpos := polyStepSeq_pos hα₀ (zero_lt_one.trans_le hh_1) 1
  have hmonoT : Monotone T := fun i j hij ↦ Nat.add_le_add_right
    (hMC_S.mixingTime_antitone_on (hpos j) (polyStepSeq_antitone hα₀.le (by linarith) zero_le_one
      hij)) n
  have htv (j : ℕ) (_ : K₀ ≤ j) : (stepWindowMatrix P π n).maxTvDist
      (stepWindowStationary P π κ n) (T j) ≤ α j := by
    dsimp [T]; rw [maxTvDist_stepWindowMatrix_add hErg.1 hErg.2.1 κ hn]
    exact hMC_S.maxTvDist_mixingTime_le (hpos j)
  have hβ' : β₃ ∈ Set.Ioo (0 : ℝ) 1 := hβ; have hφ₂' : moreauPhi2 β₃ θ ℓ_cs u_cs = 1 - β₃ := hφ₂
  have hmin : min ((2 * moreauPhi2 β₃ θ ℓ_cs u_cs - (1 - β₃)) / (228 * (effLip 2 0) ^ 2))
      (1 / (4 * effLip 2 0)) = M := by
    rw [hφ₂', effLip_def]
    exact (min_eq_left (by linarith [hβ'.1, hβ'.2])).trans (by dsimp [M]; ring)
  have hbd := sa_linearStep_from_lag_bound (fun _ ↦ eq_zero_of_l2Seminorm_eq_zero) hS hθ hL hℓ
    hu hℓ_le hu_le hg (isUniformlyLipschitzBounded_nStepTDOp hR hγ n) hMC
    (isMarkovChain_trajStepWindow hErg.1 hErg.2.1 hT hn)
    (isExpectedContraction_nStepTDOp hErg hγ hn R) hφ₁.le hφ₃.le
    (isAffineBoundedMartingaleDiff_zero (l2Seminorm S) (filtrationShift 𝒢 n) μ
      (saIterate (nStepTDOp R γ n) α (trajStepWindow S_seq A_seq n) 0 V₀)) h1β
    (by rw [hφ₂']; linarith) hα₀ hh_1 hmonoT (fun j _ ↦ by dsimp [T]; omega)
    (fun j hj ↦ hT_max j ▸ (hpost j hj).1) htv (fun j hj ↦ hT_max j ▸ (hpost j hj).2.1)
    (hinit.trans (by rw [effLip_def]; exact (by dsimp [M]; linarith [hβ'.1, hβ'.2] :
      M ≤ 1 / (4 * (2 + 0 + 1)))))
    (fun j hj ↦ (hT_max j ▸ (hpost j hj).2.2).trans_eq hmin.symm)
  have hprod2 : (1 - β₃) * α₀ = 2 := by dsimp [α₀]; field_simp [h1β.ne']
  refine ⟨K₀, hK₀1, fun k hk ω ↦ ?_, fun k hk ↦ ?_⟩
  · simpa only [← nStepTDIterate_eq_saIterate, saFixedPoint_nStepTDOp_eq hErg R hγ hn,
      l2Seminorm_apply, saC1_eq_nStepTDConstC1 hγ V₀ _] using hbd.1 k hk ω
  · have hpost_k := hbd.2.2.2.1 (by rw [hprod2]; norm_num) k hk
    simp only [← nStepTDIterate_eq_saIterate, saFixedPoint_nStepTDOp_eq hErg R hγ hn,
      l2Seminorm_apply, saC1_eq_nStepTDConstC1 hγ V₀ _, hprod2, one_mul, Real.rpow_two] at hpost_k
    have hvar : 8 * Real.exp 1 * α₀ ^ 2 * 228 *
        saConstC2 (l2Seminorm S) Vπ (effLip 2 0) (effBound (1 / (1 - γ)) 0) / (2 - 1) *
        ((T k : ℝ) / ((k : ℝ) + h)) ≤ 7296 * Real.exp 1 * (4 * (1 - γ) * ‖Vπ‖ + 1) ^ 2 *
          (T k : ℝ) / ((1 - β₃) ^ 2 * (1 - γ) ^ 2 * ((k : ℝ) + h)) := by
      have hkh : 0 < (k : ℝ) + h := by positivity
      have hle := mul_le_mul_of_nonneg_right (saC2_le_nStepTDConstC2 hγ Vπ)
        (show 0 ≤ 32 * Real.exp 1 * (T k : ℝ) / ((1 - β₃) ^ 2 * ((k : ℝ) + h)) by positivity)
      refine (le_of_eq ?_).trans (hle.trans_eq ?_)
      · dsimp [α₀]; field_simp [h1β.ne', hkh.ne']; ring
      · dsimp [nStepTDConstC2]; field_simp [h1β.ne', (sub_pos.mpr hγ.2).ne', hkh.ne']; ring
    dsimp only [T, Pπ, κ, α, Vπ] at hpost_k hvar ⊢; exact hpost_k.trans (add_le_add le_rfl hvar)
/-- Linear-step $n$-step TD bound with `(‖V₀ - Vπ‖ + ‖V₀‖ + 4) ^ 2` and linear decay
`(K₀ + h) / (k + h)` when $\gamma \le 11/12$. -/
theorem nStepTD_linearStep_bound_of_le [Nonempty S] [Fintype A] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π)
    {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 11 / 12)
    {n : ℕ} (hn : 1 ≤ n) (V₀ : EuclideanSpace ℝ S) :
    let β₃ := nStepContractionFactor P π γ n
    let α₀ := 2 / (1 - β₃)
    let Vπ : EuclideanSpace ℝ S := WithLp.toLp 2 (mdpPolicyValue P R γ π)
    ∃ h_bar ≥ (1 : ℝ), ∀ h ≥ h_bar, ∃ K₀ ≥ 1, ∀ k ≥ K₀,
      ∫ ω, ‖nStepTDIterate R γ n (polyStepSeq α₀ h 1) S_seq A_seq V₀ k ω - Vπ‖ ^ 2 ∂μ ≤
        (‖V₀ - Vπ‖ + ‖V₀‖ + 4) ^ 2 * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) +
          7296 * Real.exp 1 * (4 * (1 - γ) * ‖Vπ‖ + 1) ^ 2 *
            (((mdpPolicyTransitionMatrix P π).mixingTime (nStepStationary P π)
              (polyStepSeq α₀ h 1 k) + n : ℕ) : ℝ) /
            ((1 - β₃) ^ 2 * (1 - γ) ^ 2 * ((k : ℝ) + h)) := by
  have hγ : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ0, by linarith⟩
  obtain ⟨h_bar, hh1, hbd⟩ := nStepTD_linearStep_bound hErg hT hR hγ hn V₀
  refine ⟨h_bar, hh1, fun h hh ↦ ?_⟩; obtain ⟨K₀, hK₀1, _, hpost⟩ := hbd h hh
  refine ⟨K₀, hK₀1, fun k hk ↦ ?_⟩; have hh0 : 0 < h := by linarith
  have hr0 : 0 ≤ ((K₀ : ℝ) + h) / ((k : ℝ) + h) := by positivity
  have hr1 : ((K₀ : ℝ) + h) / ((k : ℝ) + h) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by have : (K₀ : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith)
  dsimp only at hpost ⊢
  exact (hpost k hk).trans (add_le_add ((mul_le_mul_of_nonneg_right
    (nStepTDConstC1_le_four_of_le hγ1 V₀ _) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _))) le_rfl)
end FiniteSample

/-! ### 4. Sample Complexity and Optimal Bootstrapping Horizon -/
section SampleComplexityAndOptimalN
variable {S A Ω : Type*} [Fintype S]

/-- Euclidean norm bound $\|V_\pi\|_2 \le \frac{|\mathcal{S}|^{1/2}}{1 - \gamma}$ for rewards in
$[0, 1]$. -/
theorem norm_mdpPolicyValue_le_sqrt_card_div [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ‖(WithLp.toLp 2 (mdpPolicyValue P R γ π) : EuclideanSpace ℝ S)‖ ≤
      Real.sqrt (Fintype.card S : ℝ) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  refine le_of_sq_le_sq ?_ (div_nonneg (Real.sqrt_nonneg _) h1γ.le)
  rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hpt (s : S) : ‖(WithLp.toLp 2 (mdpPolicyValue P R γ π) : EuclideanSpace ℝ S).ofLp s‖ ^ 2 ≤
      (1 / (1 - γ)) ^ 2 := by
    rw [PiLp.toLp_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_mdpPolicyValue_le_inv_one_sub hP hR hγ0 hγ1 hπ s) 2
  exact (sum_le_sum fun s _ ↦ hpt s).trans_eq (by simp [div_eq_mul_inv])
private lemma saIterate_integrable {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : EuclideanSpace ℝ S → Y → EuclideanSpace ℝ S}
    {A₁ B₁ : ℝ} (hF : IsUniformlyLipschitzBounded (l2Seminorm S) F A₁ B₁)
    (α : ℕ → ℝ) {Y_seq : ℕ → Ω → Y} (hY : ∀ j, Measurable[𝒢 j] (Y_seq j))
    (V₀ Vπ : EuclideanSpace ℝ S) (k : ℕ) :
    Integrable (fun ω ↦ ‖saIterate F α Y_seq 0 V₀ k ω - Vπ‖) μ ∧
      Integrable (fun ω ↦ ‖saIterate F α Y_seq 0 V₀ k ω - Vπ‖ ^ 2) μ :=
  let hnorm : MemLp (fun ω ↦ ‖saIterate F α Y_seq 0 V₀ k ω - Vπ‖) ⊤ μ :=
    ((hF.memLp_top_saIterate (fun _ ↦ eq_zero_of_l2Seminorm_eq_zero) α μ hY
      (fun _ ↦ stronglyMeasurable_zero) le_rfl le_rfl (fun _ _ ↦ by simp) k).sub
      (memLp_const Vπ)).norm
  ⟨hnorm.integrable le_top, (hnorm.mono_exponent (by simp)).integrable_sq⟩
private lemma nStepTDIterate_integrable [Finite A] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π : Matrix S A ℝ} {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ)
    (α : ℕ → ℝ) (V₀ Vπ : EuclideanSpace ℝ S) (k : ℕ) :
    Integrable (fun ω ↦ ‖nStepTDIterate R γ n α S_seq A_seq V₀ k ω - Vπ‖) μ ∧
      Integrable (fun ω ↦ ‖nStepTDIterate R γ n α S_seq A_seq V₀ k ω - Vπ‖ ^ 2) μ := by
  have hY (j : ℕ) : Measurable[filtrationShift 𝒢 n j] (trajStepWindow S_seq A_seq n j) := by
    rw [filtrationShift_apply]
    exact ((hT.1 j).mono (𝒢.mono (by omega)) le_rfl).prodMk
      ((@measurable_pi_iff _ _ _ (𝒢 (j + n)) _ _).mpr fun (i : Fin n) ↦
        have hi := i.isLt
        ((hT.2.1 (j + i.1)).mono (𝒢.mono (by omega)) le_rfl).prodMk
          ((hT.1 (j + i.1 + 1)).mono (𝒢.mono (by omega)) le_rfl))
  simp_rw [nStepTDIterate_eq_saIterate]
  exact saIterate_integrable (isUniformlyLipschitzBounded_nStepTDOp (S := S) (A := A) hR hγ n)
    α hY V₀ Vπ k
/-- Explicit sample-complexity bound for constant-step $n$-step TD exhibiting the exact
$\mathcal{O}\!\left(\frac{\log^2(1/\epsilon)}{\epsilon^2} \cdot \frac{1}{(1-\gamma)^2} \cdot
\frac{n}{(1-\gamma^n)^2} \cdot \mathcal{K}_{\min}^{-2} \cdot |\mathcal{S}|\right)$ scaling. -/
theorem nStepTD_sampleComplexity [DecidableEq S] [Nonempty S] [Fintype A] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π : Matrix S A ℝ} (hErg : IsNStepTDErgodic P π)
    {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π 𝒢 S_seq A_seq μ) :
    ∃ L_mix ≥ (1 : ℝ),
      (∀ δ ∈ Set.Ioc (0 : ℝ) 1,
        ((mdpPolicyTransitionMatrix P π).mixingTime (nStepStationary P π) δ : ℝ) ≤
          L_mix * (Real.log (1 / δ) + 1)) ∧
      ∀ {R : S → A → ℝ}, (∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) →
      ∀ {γ : ℝ}, γ ∈ Set.Ioo (0 : ℝ) 1 → ∀ {n : ℕ}, 1 ≤ n →
      ∀ (V₀ : EuclideanSpace ℝ S), ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        let Vπ : EuclideanSpace ℝ S := WithLp.toLp 2 (mdpPolicyValue P R γ π)
        let K_min := nStepMinStationary P π
        let D₀ := 22800 * (L_mix + 1) * (Fintype.card S : ℝ) * (n : ℝ) /
          ((1 - γ) ^ 2 * K_min * (1 - γ ^ n))
        let polyLog := 159600 * (L_mix + 1) * (2 * Real.log D₀ + 4) *
          (2 * Real.log (2 * (nStepTDConstC1 γ V₀ Vπ + 1)) + 2)
        ∃ α > 0, ∃ K : ℕ,
          (mdpPolicyTransitionMatrix P π).mixingTime (nStepStationary P π) α + n ≤ K ∧
          (K : ℝ) ≤ polyLog * ((Real.log (1 / ε)) ^ 2 / ε ^ 2) * (1 / (1 - γ) ^ 2) *
            ((n : ℝ) / (1 - γ ^ n) ^ 2) * K_min ^ (-2 : ℝ) * (Fintype.card S : ℝ) ∧
          ∀ k ≥ K, ∫ ω, ‖nStepTDIterate R γ n (fun _ ↦ α) S_seq A_seq V₀ k ω - Vπ‖ ∂μ ≤ ε := by
  classical
  obtain ⟨C_S, hC_S, σ_S, ⟨hσ₀, hσ₁⟩, hMC_S⟩ := hasGeometricTVMixing_policy hErg
  let Pπ := mdpPolicyTransitionMatrix P π; let κ := nStepStationary P π
  have hlogσ : 0 < Real.log (1 / σ_S) := Real.log_pos (one_lt_one_div hσ₀ hσ₁)
  let L_mix : ℝ := max 1 ((1 + max 0 (Real.log (C_S / σ_S))) / Real.log (1 / σ_S))
  have hL_ge1 : 1 ≤ L_mix := le_max_left _ _
  have hL_bd (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
      (Pπ.mixingTime κ δ : ℝ) ≤ L_mix * (Real.log (1 / δ) + 1) := by
    have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ.1 hδ.2)
    have hnum : Real.log (1 / δ) + Real.log (C_S / σ_S) ≤
        (1 + max 0 (Real.log (C_S / σ_S))) * (Real.log (1 / δ) + 1) := by
      nlinarith [le_max_left (0 : ℝ) (Real.log (C_S / σ_S)),
        le_max_right (0 : ℝ) (Real.log (C_S / σ_S))]
    exact (hMC_S.mixingTime_le_max_log hδ.1).trans <| max_le (mul_nonneg (by positivity)
      (by linarith)) <| ((div_le_div_of_nonneg_right hnum hlogσ.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  refine ⟨L_mix, hL_ge1, hL_bd, fun {R} hR {γ} hγ {n} hn V₀ {ε} ⟨hε0, hε_half⟩ ↦ ?_⟩
  let Vπ : EuclideanSpace ℝ S := WithLp.toLp 2 (mdpPolicyValue P R γ π)
  let K_min := nStepMinStationary P π; let β₃ := nStepContractionFactor P π γ n
  let τ₁ := 1 - β₃; let d : ℝ := (Fintype.card S : ℝ)
  have hd1 : 1 ≤ d := Nat.one_le_cast.mpr Fintype.card_pos; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h1gn : 0 < 1 - γ ^ n := sub_pos.mpr (pow_lt_one₀ hγ.1.le hγ.2 (by omega))
  have hK_min_pos : 0 < K_min := nStepMinStationary_pos hErg
  have hτ₁_eq : τ₁ = K_min * (1 - γ ^ n) := by
    dsimp only [τ₁, β₃, K_min]; rw [nStepContractionFactor_def]; ring
  have hτ₁0 : 0 < τ₁ := hτ₁_eq ▸ mul_pos hK_min_pos h1gn
  have hτ₁1 : τ₁ ≤ 1 := by
    rw [hτ₁_eq]; have := nStepMinStationary_le_one hErg
    nlinarith [pow_nonneg hγ.1.le n, pow_le_one₀ hγ.1.le hγ.2.le (n := n)]
  let τ₂ : ℝ := 5700 * d / ((1 - γ) ^ 2 * τ₁); have hτ₂_pos : 0 < τ₂ := by positivity
  have hc₂_le : nStepTDConstC2 γ Vπ / ((1 - γ) ^ 2 * τ₁) ≤ τ₂ := by
    have h1 : (1 - γ) * ‖Vπ‖ ≤ Real.sqrt d :=
      (mul_le_mul_of_nonneg_left (norm_mdpPolicyValue_le_sqrt_card_div hErg.1 hErg.2.1 hR
        hγ.1.le hγ.2) h1γ.le).trans_eq (mul_div_cancel₀ _ h1γ.ne')
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd1
    have hsq : (4 * (1 - γ) * ‖Vπ‖ + 1) ^ 2 ≤ 25 * d :=
      (pow_le_pow_left₀ (b := 5 * Real.sqrt d) (by positivity) (by linarith) 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num)
    exact div_le_div_of_nonneg_right (by rw [nStepTDConstC2_def]; nlinarith) (by positivity)
  let D₀ : ℝ := 22800 * (L_mix + 1) * d * (n : ℝ) / ((1 - γ) ^ 2 * K_min * (1 - γ ^ n))
  have hD₀_eq : D₀ = 4 * τ₂ * (L_mix + 1) * (n : ℝ) := by
    dsimp [D₀, τ₂]; rw [hτ₁_eq]; field_simp [h1γ.ne', hK_min_pos.ne', h1gn.ne']; ring
  have hτ₂_ge : 5700 / τ₁ ≤ τ₂ := by
    have h1γ_sq : (1 - γ) ^ 2 ≤ 1 := by nlinarith only [hγ.1, hγ.2]
    rw [show 5700 / τ₁ = 5700 * (1 - γ) ^ 2 / ((1 - γ) ^ 2 * τ₁) by field_simp [h1γ.ne', hτ₁0.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith only [hd1, h1γ_sq]) (by positivity)
  have hτ2_5700 : (5700 : ℝ) ≤ τ₂ :=
    ((le_div_iff₀ hτ₁0).mpr (by nlinarith only [hτ₁0, hτ₁1])).trans hτ₂_ge
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; have hL2 : (2 : ℝ) ≤ L_mix + 1 := by linarith
  have hD₀_ge : 45600 ≤ D₀ := by
    have h1 : 11400 ≤ τ₂ * (L_mix + 1) := by nlinarith only [hτ2_5700, hL2]
    rw [hD₀_eq]; nlinarith only [h1, hn1]
  let Q₀ : ℝ := D₀ / ε ^ 2
  have hQ₀_ge : 4 ≤ Q₀ :=
    (le_div_iff₀ (sq_pos_of_pos hε0)).mpr (by nlinarith only [hD₀_ge, hε0, hε_half])
  have hexp_half : Real.exp (1 / 2) < 2 := by
    have := Real.add_one_lt_exp (show -(1 / 2 : ℝ) ≠ 0 by norm_num); rw [Real.exp_neg] at this
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mp (by linarith)
  have hexp4 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith only [hexp_half, Real.exp_pos (1 / 2)]
  let L_q : ℝ := Real.log Q₀ + 1
  have hLq_ge : 2 ≤ L_q := by
    have h1 : 1 ≤ Real.log Q₀ :=
      (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) (hexp4.trans hQ₀_ge)
    dsimp [L_q]; linarith
  let α : ℝ := ε ^ 2 / (4 * D₀ * L_q); have hα_pos : 0 < α := by positivity
  have hα_le_one : α ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith only [hD₀_ge, hLq_ge, hε0, hε_half])
  have hlog_inv_α : Real.log (1 / α) + 1 ≤ 4 * L_q := by
    have hinv : 1 / α = 4 * Q₀ * L_q := by
      dsimp [α, Q₀]; field_simp [hε0.ne', (by positivity : D₀ ≠ 0), (by linarith : L_q ≠ 0)]
    rw [hinv, Real.log_mul (by positivity) (by linarith : L_q ≠ 0),
      Real.log_mul (by norm_num) (by linarith : Q₀ ≠ 0)]
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < L_q); dsimp [L_q] at *; linarith
  have ht_le : ((Pπ.mixingTime κ α + n : ℕ) : ℝ) ≤ (L_mix + 1) * (n : ℝ) * (4 * L_q) := by
    have hlogα0 : 1 ≤ Real.log (1 / α) + 1 := by
      linarith [Real.log_nonneg (one_le_one_div hα_pos hα_le_one)]
    have hadd : (Pπ.mixingTime κ α : ℝ) + n ≤ (L_mix + 1) * (n : ℝ) * (Real.log (1 / α) + 1) := by
      nlinarith only [hL_bd α ⟨hα_pos, hα_le_one⟩, hlogα0, hn1, hL_ge1]
    exact (by push_cast; exact hadd : ((Pπ.mixingTime κ α + n : ℕ) : ℝ) ≤ _).trans
      (mul_le_mul_of_nonneg_left hlog_inv_α (by positivity))
  have hαt_le : α * ((Pπ.mixingTime κ α + n : ℕ) : ℝ) ≤ ε ^ 2 / (4 * τ₂) :=
    (mul_le_mul_of_nonneg_left ht_le hα_pos.le).trans_eq (by
      dsimp [α]; rw [hD₀_eq]; field_simp [hτ₂_pos.ne', (by positivity : L_mix + 1 ≠ 0),
        (by positivity : (n : ℝ) ≠ 0), (by linarith : L_q ≠ 0)])
  have hstep : α * ((Pπ.mixingTime κ α + n : ℕ) : ℝ) ≤ τ₁ / 2052 := by
    have : 5700 ≤ τ₂ * τ₁ := (div_le_iff₀ hτ₁0).mp hτ₂_ge
    exact hαt_le.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by nlinarith only [this, hε0, hε_half]))
  let c₁ := nStepTDConstC1 γ V₀ Vπ; let Λ : ℝ := Real.log (1 / ε)
  have hc₁0 : 0 ≤ c₁ := by dsimp [c₁]; rw [nStepTDConstC1_def]; positivity
  have hΛ_eq : Λ = -Real.log ε := by dsimp [Λ]; rw [one_div, Real.log_inv]
  have hΛ_pos : 1 / 2 < Λ := ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_half).trans_le
    (Real.log_le_log zero_lt_two ((lt_one_div zero_lt_two hε0).mpr hε_half).le)
  let N_r : ℝ := (Real.log (2 * (c₁ + 1)) + 2 * Λ) / (τ₁ * α)
  have hc1_log : 0 < Real.log (2 * (c₁ + 1)) := Real.log_pos (by linarith)
  have hNr_pos : 0 < N_r := div_pos (by linarith) (mul_pos hτ₁0 hα_pos)
  let K : ℕ := Pπ.mixingTime κ α + n + ⌈N_r⌉₊
  refine ⟨α, hα_pos, K, Nat.le_add_right _ _, ?_, fun k hk ↦ ?_⟩
  · let polyLog := 159600 * (L_mix + 1) * (2 * Real.log D₀ + 4) *
      (2 * Real.log (2 * (c₁ + 1)) + 2)
    let W : ℝ := (L_mix + 1) * (2 * Real.log D₀ + 4) * (2 * Real.log (2 * (c₁ + 1)) + 2) *
      (τ₂ / τ₁) * (n : ℝ) * (Λ ^ 2 / ε ^ 2)
    have hD₀_log : 0 ≤ Real.log D₀ := Real.log_nonneg (by linarith)
    have hLq_le : L_q ≤ (2 * Real.log D₀ + 4) * Λ := by
      have h1 : Real.log Q₀ = Real.log D₀ + 2 * Λ := by
        dsimp [Q₀]; rw [Real.log_div (by positivity) (sq_pos_of_pos hε0).ne', Real.log_pow,
          Nat.cast_ofNat, hΛ_eq]; ring
      dsimp [L_q]; rw [h1]; nlinarith only [hD₀_log, hΛ_pos]
    have hNr_le : N_r ≤ 16 * W := by
      rw [show N_r = (Real.log (2 * (c₁ + 1)) + 2 * Λ) * (4 * D₀ * L_q / (τ₁ * ε ^ 2)) by
        dsimp [N_r, α]; field_simp [hτ₁0.ne', hε0.ne', (by positivity : D₀ ≠ 0),
          (by linarith : L_q ≠ 0)]]
      have hdiv_le : 4 * D₀ * L_q / (τ₁ * ε ^ 2) ≤
          4 * D₀ * ((2 * Real.log D₀ + 4) * Λ) / (τ₁ * ε ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLq_le (by positivity))
          (by positivity)
      refine (mul_le_mul (by nlinarith only [hc1_log, hΛ_pos] :
          Real.log (2 * (c₁ + 1)) + 2 * Λ ≤ (2 * Real.log (2 * (c₁ + 1)) + 2) * Λ)
        hdiv_le (by positivity) (by positivity)).trans_eq ?_
      rw [show 4 * D₀ * ((2 * Real.log D₀ + 4) * Λ) =
          16 * τ₂ * (L_mix + 1) * (n : ℝ) * ((2 * Real.log D₀ + 4) * Λ) by rw [hD₀_eq]; ring]
      dsimp [W]; field_simp [hτ₁0.ne', hε0.ne']
    have h1Λ : 1 ≤ Λ ^ 2 / ε ^ 2 :=
      (one_le_div (sq_pos_of_pos hε0)).mpr (by nlinarith only [hε0, hε_half, hΛ_pos])
    have h2Λ : 1 ≤ 2 * Λ / ε ^ 2 :=
      (one_le_div (sq_pos_of_pos hε0)).mpr (by nlinarith only [hε0, hε_half, hΛ_pos])
    have hτ_rat : 1 ≤ τ₂ / τ₁ := (one_le_div hτ₁0).mpr (by nlinarith only [hτ2_5700, hτ₁0, hτ₁1])
    have ht_W : ((Pπ.mixingTime κ α + n : ℕ) : ℝ) ≤ 8 * W := by
      have h1 : (L_mix + 1) * (n : ℝ) * (4 * L_q) ≤
          4 * (L_mix + 1) * (2 * Real.log D₀ + 4) * (n : ℝ) * Λ :=
        (mul_le_mul_of_nonneg_left (by linarith : 4 * L_q ≤ 4 * (2 * Real.log D₀ + 4) * Λ)
          (by positivity)).trans_eq (by ring)
      have h2a : 1 ≤ (2 * Λ / ε ^ 2) * (τ₂ / τ₁) := by nlinarith only [h2Λ, hτ_rat]
      have h2 : 1 ≤ (2 * Λ / ε ^ 2) * (τ₂ / τ₁) * (2 * Real.log (2 * (c₁ + 1)) + 2) := by
        nlinarith only [h2a, hc1_log]
      exact ((ht_le.trans h1).trans (le_mul_of_one_le_right (by positivity) h2)).trans_eq
        (by dsimp [W]; ring)
    have hW1 : 1 ≤ W := by
      have h12 : 4 ≤ (L_mix + 1) * (2 * Real.log D₀ + 4) := by nlinarith only [hL2, hD₀_log]
      have h13 : 1 ≤ (τ₂ / τ₁) * (n : ℝ) := by nlinarith only [hτ_rat, hn1]
      have h14 : 1 ≤ (L_mix + 1) * (2 * Real.log D₀ + 4) * (2 * Real.log (2 * (c₁ + 1)) + 2) := by
        nlinarith only [h12, hc1_log]
      have h15 : 1 ≤ (τ₂ / τ₁) * (n : ℝ) * (Λ ^ 2 / ε ^ 2) := by nlinarith only [h13, h1Λ]
      dsimp only [W]; nlinarith only [h14, h15]
    have hK_le : (K : ℝ) ≤ ((Pπ.mixingTime κ α + n : ℕ) : ℝ) + N_r + 1 := by
      rw [show (K : ℝ) = ((Pπ.mixingTime κ α + n : ℕ) : ℝ) + (⌈N_r⌉₊ : ℝ) by
        dsimp [K]; push_cast; rfl]; linarith [(Nat.ceil_lt_add_one hNr_pos.le).le]
    have hW_eq : 28 * W = polyLog * (Λ ^ 2 / ε ^ 2) * (1 / (1 - γ) ^ 2) *
        ((n : ℝ) / (1 - γ ^ n) ^ 2) * K_min ^ (-2 : ℝ) * d := by
      have hKpow : K_min ^ (-2 : ℝ) = 1 / K_min ^ 2 := by
        rw [← Real.rpow_natCast K_min 2, Real.rpow_neg hK_min_pos.le, Nat.cast_ofNat, one_div]
      dsimp [polyLog, W, τ₂]; rw [hKpow, hτ₁_eq]
      field_simp [h1γ.ne', hK_min_pos.ne', h1gn.ne', hε0.ne']; ring
    exact (show (K : ℝ) ≤ 28 * W by linarith).trans_eq hW_eq
  · have hk_sub : ⌈N_r⌉₊ ≤ k - (Pπ.mixingTime κ α + n) := by dsimp [K] at hk; omega
    have hsq := nStepTD_constStep_bound hErg hT hR hγ hn hα_pos V₀ hstep
      (le_trans (Nat.le_add_right _ _) hk)
    have hpow : (1 - τ₁ * α) ^ (k - (Pπ.mixingTime κ α + n)) ≤
        Real.exp (-(τ₁ * α * ((k - (Pπ.mixingTime κ α + n) : ℕ) : ℝ))) :=
      (pow_le_pow_left₀ (by nlinarith only [hτ₁1, hα_pos, hα_le_one]) (b := Real.exp (-(τ₁ * α)))
        (by linarith [Real.add_one_le_exp (-(τ₁ * α))]) _).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hNr_le_k : Real.log (2 * (c₁ + 1)) + 2 * Λ ≤
        τ₁ * α * ((k - (Pπ.mixingTime κ α + n) : ℕ) : ℝ) :=
      ((div_le_iff₀ (mul_pos hτ₁0 hα_pos)).mp
        ((Nat.le_ceil N_r).trans (Nat.cast_le.mpr hk_sub))).trans_eq (mul_comm _ _)
    have hexp : Real.exp (-(τ₁ * α * ((k - (Pπ.mixingTime κ α + n) : ℕ) : ℝ))) ≤
        (ε ^ 2 / 2) / (c₁ + 1) :=
      (Real.exp_le_exp.mpr (neg_le_neg hNr_le_k)).trans_eq (by
        rw [show -(Real.log (2 * (c₁ + 1)) + 2 * Λ) = Real.log ((ε ^ 2 / 2) / (c₁ + 1)) by
          rw [Real.log_div (by positivity) (by positivity), Real.log_div (sq_pos_of_pos hε0).ne'
            two_ne_zero, Real.log_pow, Nat.cast_ofNat, Real.log_mul two_ne_zero (by positivity),
            hΛ_eq]; ring, Real.exp_log (by positivity)])
    have hbias : c₁ * (1 - τ₁ * α) ^ (k - (Pπ.mixingTime κ α + n)) ≤ ε ^ 2 / 2 :=
      ((mul_le_mul_of_nonneg_left (hpow.trans hexp) hc₁0).trans_eq
        (by ring : c₁ * ((ε ^ 2 / 2) / (c₁ + 1)) = (ε ^ 2 / 2) * (c₁ / (c₁ + 1)))).trans
        (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))
    have hvar_bd : nStepTDConstC2 γ Vπ * (α * ((Pπ.mixingTime κ α + n : ℕ) : ℝ)) /
        ((1 - γ) ^ 2 * τ₁) ≤ ε ^ 2 / 4 :=
      (le_of_eq (by ring)).trans ((mul_le_mul hc₂_le hαt_le (by positivity) hτ₂_pos.le).trans_eq
        (by field_simp [hτ₂_pos.ne']))
    obtain ⟨hi1, hi2⟩ := nStepTDIterate_integrable hT hR hγ n (fun _ ↦ α) V₀ Vπ k
    refine integral_seminorm_le_of_sq_le (l2Seminorm S) hε0.le hi1 hi2 ?_
    dsimp only [Vπ, β₃, τ₁, c₁, Pπ, κ] at *
    exact hsq.trans ((add_le_add hbias hvar_bd).trans (by linarith [sq_nonneg ε]))
/-- Optimal bootstrapping horizon for $\gamma \le e^{-1}$: the $n$-step sample-complexity factor
$n / (1 - \gamma^n)^2$ is minimized at $n = 1$. -/
theorem n_optimal_eq_one_of_le_exp_neg_one {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)))
    {n : ℕ} (hn : 1 ≤ n) : 1 / (1 - γ) ^ 2 ≤ (n : ℝ) / (1 - γ ^ n) ^ 2 := by
  have hexp_ge : (27 / 10 : ℝ) < Real.exp 1 := by
    have := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
    have hval : ∑ i ∈ range 5, (1 : ℝ) ^ i / (i.factorial : ℝ) = 65 / 24 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hγ_lt : γ < 10 / 27 := by
    have h2 := mul_lt_mul_of_pos_right (by linarith : (1 : ℝ) < (10 / 27) * Real.exp 1)
      (Real.exp_pos (-1))
    rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
    exact hγ.2.trans_lt h2
  have hγ1 : γ < 1 := by linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γn : 0 < 1 - γ ^ n := sub_pos.mpr (pow_lt_one₀ hγ.1.le hγ1 (by omega))
  have hgeom : 1 - γ ^ n = (1 - γ) * ∑ i ∈ range n, γ ^ i := by
    rw [geom_sum_eq hγ1.ne]; field_simp [h1γ.ne', (show γ - 1 ≠ 0 by linarith)]; ring
  rw [div_le_div_iff₀ (sq_pos_of_pos h1γ) (sq_pos_of_pos h1γn), one_mul, hgeom, mul_pow]
  suffices hsum : (∑ i ∈ range n, γ ^ i) ^ 2 ≤ (n : ℝ) by nlinarith [sq_pos_of_pos h1γ]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · norm_num [Finset.sum_range_succ]; nlinarith [hγ.1]
    · have hsum_le : ∑ i ∈ range n, γ ^ i ≤ 1 / (1 - γ) := by
        rw [geom_sum_eq hγ1.ne, show (γ ^ n - 1) / (γ - 1) = (1 - γ ^ n) / (1 - γ) by
          field_simp [h1γ.ne', (show γ - 1 ≠ 0 by linarith)]; ring]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hγ.1.le n]) h1γ.le
      have hsq : (1 / (1 - γ)) ^ 2 < 3 := by
        have hinv : 1 / (1 - γ) < 27 / 17 := (div_lt_iff₀ h1γ).mpr (by linarith)
        nlinarith only [hinv, div_nonneg zero_le_one h1γ.le]
      exact (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ pow_nonneg hγ.1.le _) hsum_le 2).trans
        (hsq.le.trans (by exact_mod_cast hn3))

/-- For $\sqrt{2} - 1 < \gamma < 1$, two-step bootstrapping strictly reduces the
sample-complexity factor $n / (1 - \gamma^n)^2$ compared to $n = 1$. -/
theorem n_two_lt_one_of_gt_sqrt_two_sub_one {γ : ℝ} (hγ0 : Real.sqrt 2 - 1 < γ)
    (hγ1 : γ < 1) : (2 : ℝ) / (1 - γ ^ 2) ^ 2 < 1 / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hs : (Real.sqrt 2 : ℝ) < 1 + γ := by linarith
  have h2 : (2 : ℝ) < (1 + γ) ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [show (1 - γ ^ 2) ^ 2 = (1 - γ) ^ 2 * (1 + γ) ^ 2 by ring,
    div_lt_div_iff₀ (mul_pos (sq_pos_of_pos h1γ) (by positivity)) (sq_pos_of_pos h1γ)]
  nlinarith [sq_pos_of_pos h1γ]
end SampleComplexityAndOptimalN
end Papers.arxiv_2102_01567
end
