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
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
/-! # Finite-State Reward MDPs, Geometric Mixing, and Trajectory Chains
Reward Bellman operators, geometric TV mixing for primitive chains, filtered MDP trajectories,
sliding-window Markov chains, and matrix $\ell_p$ bounds for `arXiv:2102.01567v4`.
## Main declarations
* `bellman_matrix_eq_mdpPolicyCost`, `bellmanRewardQOp`, `optimalRewardQValue`,
  `isOptimalPolicy_iff_greedy_optimalRewardQValue`, `IsMDPTrajectory`, `StepWindow`, `TraceWindow`.
## Source correspondence
`arXiv.tex` (`arXiv:2102.01567v4`): `\label{sec:RL}`, `\label{pf:prop:Q}`, `\label{prop:Vtrace}`,
`\label{prop:TDn}`, `\label{prop:TDlambda}`, `\label{le:matrix}`, `\label{le:summation}`.
## Formalization notes
None. -/
@[expose] public section
open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal
namespace Papers.arxiv_2102_01567
section RewardBellman
variable {S A} [Fintype S] [Fintype A] {P : S → A → S → ℝ} {R} {γ : ℝ} {π : Matrix S A ℝ}
/-- Matrix-vector Bellman equation $(I - \gamma P_\pi) V_\pi = R_\pi$. -/
theorem bellman_matrix_eq_mdpPolicyCost [DecidableEq S] (hP : IsMDPTransitionKernel P) (R : S → A →
    ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsStochasticMatrix π) : (1 - γ • mdpPolicyTransitionMatrix
    P π) *ᵥ mdpPolicyValue P R γ π = mdpPolicyCost R π := by
  ext s; have hs := congr_fun (mdpPolicyBellmanOp_mdpPolicyValue hP R hγ₀ hγ₁ hπ) s; simp only
    [mdpPolicyBellmanOp_apply] at hs; rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]; linarith
private lemma mv_it [DecidableEq S] (M : Matrix S S ℝ) (v : _) : ∀ t, (M *ᵥ ·)^[t] v = (M ^ t) *ᵥ v
  | 0 => by simp
  | t + 1 => by rw [Function.iterate_succ_apply', mv_it M v t, pow_succ', mulVec_mulVec]
/-- Nonnegativity $V_\pi(s) \ge 0$ when $R(s, a) \ge 0$ and $\gamma \ge 0$. -/
theorem mdpPolicyValue_nonneg (hP : IsMDPTransitionKernel P) (hR : ∀ s a, 0 ≤ R s a) (hγ₀ : 0 ≤ γ)
    (hπ : IsStochasticMatrix π) (s : S) : 0 ≤ mdpPolicyValue P R γ π s := by
  classical
  refine tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) ?_; rw [mv_it]
  exact sum_nonneg fun u _ ↦ mul_nonneg (((isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ).pow
    t).nonneg s u) (sum_nonneg fun a _ ↦ mul_nonneg (hR u a) (hπ.nonneg u a))
/-- Upper bound $V_\pi(s) \le (1 - \gamma)^{-1}$ when $R(s, a) \le 1$ and $0 \le \gamma < 1$. -/
theorem mdpPolicyValue_le_inv_one_sub (hP : IsMDPTransitionKernel P) (hR : ∀ s a, R s a ≤ 1) (hγ₀ :
    0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsStochasticMatrix π) (s : S) :
    mdpPolicyValue P R γ π s ≤ 1 / (1 - γ) := by
  classical
  have hPπ := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  have hRπ (u : S) : mdpPolicyCost R π u ≤ 1 := (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
    (hR u a) (hπ.nonneg u a)).trans_eq (by simp [hπ.row_sum u])
  rw [mdpPolicyValue_apply, one_div, ← tsum_geometric_of_lt_one hγ₀ hγ₁]
  refine (summable_mdpPolicyValue hP R hγ₀ hγ₁ hπ s).tsum_le_tsum (fun t ↦ ?_)
    (summable_geometric_of_lt_one hγ₀ hγ₁); rw [mv_it]
  exact (mul_le_mul_of_nonneg_left ((sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hRπ u)
    ((hPπ.pow t).nonneg s u)).trans_eq (by simpa using (hPπ.pow t).row_sum s))
    (pow_nonneg hγ₀ t)).trans_eq (mul_one _)
/-- Bound $|V_\pi(s)| \le (1 - \gamma)^{-1}$ when $R(s, a) \in [0, 1]$ and $0 \le \gamma < 1$. -/
theorem abs_mdpPolicyValue_le_inv_one_sub (hP : IsMDPTransitionKernel P) (hR : ∀ s a, R s a ∈
  Set.Icc (0 : ℝ) 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsStochasticMatrix π) (s : S) :
  |mdpPolicyValue P R γ π s| ≤ 1 / (1 - γ) := (abs_of_nonneg (mdpPolicyValue_nonneg hP (fun u a ↦
  (hR u a).1) hγ₀ hπ s)).symm ▸ mdpPolicyValue_le_inv_one_sub hP (fun u a ↦ (hR u a).2) hγ₀ hγ₁ hπ s
private lemma v_neg (hP : IsMDPTransitionKernel P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ :
    IsStochasticMatrix π) (s : S) : mdpPolicyValue P (-R) γ π s = -mdpPolicyValue P R γ π s := by
  refine (congr_fun (eq_mdpPolicyValue_of_fixedPt hP (-R) hγ₀ hγ₁ hπ
    (V := -mdpPolicyValue P R γ π) (funext fun u ↦ ?_)) s).symm
  have hs := congr_fun (mdpPolicyBellmanOp_mdpPolicyValue hP R hγ₀ hγ₁ hπ) u
  simp only [mdpPolicyBellmanOp_apply, mdpPolicyCost_apply, Pi.neg_apply, neg_mul, mul_neg,
    sum_neg_distrib] at hs ⊢; linarith
variable [Nonempty A]
/-- Reward-maximization Bellman optimality $Q$-operator. -/
noncomputable def bellmanRewardQOp (P : S → A → S → ℝ) (R : S → A → ℝ) (γ : ℝ) (Q : S × A → ℝ) (sa :
  S × A) : ℝ := R sa.1 sa.2 + γ * ∑ s', P sa.1 sa.2 s' * univ.sup' univ_nonempty (fun a' ↦ Q (s',
  a'))
/-- Pointwise evaluation of `bellmanRewardQOp`. -/
@[simp, grind =] lemma bellmanRewardQOp_apply (P : S → A → S → ℝ) (R : S → A → ℝ) (γ : ℝ) (Q : S × A
  → ℝ) (sa : S × A) : bellmanRewardQOp P R γ Q sa = R sa.1 sa.2 + γ * ∑ s', P sa.1 sa.2 s' *
  univ.sup' univ_nonempty (fun a' ↦ Q (s', a')) := rfl
private lemma neg_inf'_neg (f : A → ℝ) : -univ.inf' univ_nonempty (fun a ↦ -f a) = univ.sup'
  univ_nonempty f := le_antisymm (neg_le.mpr ((le_inf'_iff _ _).mpr fun a _ ↦ neg_le_neg (le_sup' f
  (mem_univ a)))) ((sup'_le_iff _ _).mpr fun a _ ↦ le_neg.mpr (inf'_le (fun b ↦ -f b) (mem_univ a)))
/-- Sign-conjugation identity relating `bellmanRewardQOp` to `ProbabilityTheory.mdpBellmanQOp`. -/
theorem bellmanRewardQOp_eq_neg_mdpBellmanQOp (P : S → A → S → ℝ) (R : S → A → ℝ) (γ : ℝ) (Q : S × A
    → ℝ) : bellmanRewardQOp P R γ Q = -mdpBellmanQOp P (-R) γ (-Q) := by
  ext sa; simp only [bellmanRewardQOp_apply, Pi.neg_apply, mdpBellmanQOp_apply]; simp_rw [show ∀ s',
    univ.inf' univ_nonempty (fun b ↦ -Q (s', b)) = -univ.sup' univ_nonempty (fun b ↦ Q (s', b)) from
    fun _ ↦ neg_eq_iff_eq_neg.mp (neg_inf'_neg _), mul_neg, sum_neg_distrib]; ring
/-- Optimal discounted reward state-action value function $Q^* : S \times A \to \mathbb{R}$. -/
noncomputable def optimalRewardQValue (P : S → A → S → ℝ) (R : S → A → ℝ) (γ : ℝ) : S × A → ℝ :=
  -mdpOptimalQValue P (-R) γ
/-- Pointwise evaluation of `optimalRewardQValue`. -/
@[simp, grind =] lemma optimalRewardQValue_apply (P : S → A → S → ℝ) (R : S → A → ℝ) (γ : ℝ) (sa : S
  × A) : optimalRewardQValue P R γ sa = -mdpOptimalQValue P (-R) γ sa := rfl
/-- `bellmanRewardQOp P R γ` is a $\gamma$-contraction in the supremum metric. -/
theorem contractingWith_bellmanRewardQOp (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) (hγ₀ : 0 ≤
    γ) (hγ₁ : γ < 1) : ContractingWith ⟨γ, hγ₀⟩ (bellmanRewardQOp P R γ) := by
  have hc := contractingWith_mdpBellmanQOp hP (-R) hγ₀ hγ₁; refine ⟨hc.1,
    LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩; rw [bellmanRewardQOp_eq_neg_mdpBellmanQOp,
    bellmanRewardQOp_eq_neg_mdpBellmanQOp, dist_neg_neg]; simpa only [dist_neg_neg] using
    hc.2.dist_le_mul (-Q₁) (-Q₂)
/-- Fixed-point equation $\mathcal{H} Q^* = Q^*$ for `optimalRewardQValue`. -/
theorem bellmanRewardQOp_optimalRewardQValue (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) (hγ₀ : 0
    ≤ γ) (hγ₁ : γ < 1) : bellmanRewardQOp P R γ (optimalRewardQValue P R γ) =
      optimalRewardQValue P R γ := (bellmanRewardQOp_eq_neg_mdpBellmanQOp P R γ _).trans <|
  by rw [optimalRewardQValue, neg_neg, mdpBellmanQOp_mdpOptimalQValue hP (-R) hγ₀ hγ₁]
/-- Uniqueness of the fixed point of `bellmanRewardQOp`. -/
theorem eq_optimalRewardQValue_of_fixedPt (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) (hγ₀ : 0 ≤
    γ) (hγ₁ : γ < 1) {Q : S × A → ℝ} (hQ : bellmanRewardQOp P R γ Q = Q) : Q = optimalRewardQValue P
    R γ := by
  have hn : mdpBellmanQOp P (-R) γ (-Q) = -Q := neg_inj.mp
    (by rw [← bellmanRewardQOp_eq_neg_mdpBellmanQOp, hQ, neg_neg]); ext sa; rw
    [optimalRewardQValue_apply, ← eq_mdpOptimalQValue_of_fixedPt hP (-R) hγ₀ hγ₁ hn]; simp
private lemma vS_sup (hP : IsMDPTransitionKernel P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    -mdpOptimalValue P (-R) γ s =
      univ.sup' univ_nonempty (fun a ↦ optimalRewardQValue P R γ (s, a)) := by
  simp [mdpOptimalValue_eq_inf_mdpOptimalQValue hP (-R) hγ₀ hγ₁ s, ← neg_inf'_neg]
private lemma qS_eq (hP : IsMDPTransitionKernel P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optimalRewardQValue P R γ (s, a) =
      R s a + γ * ∑ s', P s a s' * (-mdpOptimalValue P (-R) γ s') := by
  simpa only [bellmanRewardQOp_apply, ← vS_sup hP hγ₀ hγ₁] using
    (congr_fun (bellmanRewardQOp_optimalRewardQValue hP R hγ₀ hγ₁) (s, a)).symm
private lemma vS_eq_gr (hP : IsMDPTransitionKernel P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    -mdpOptimalValue P (-R) γ s = mdpPolicyValue P R γ (deterministicPolicyMatrix (mdpGreedyRule P
    (-R) γ)) s := by
  have hg := congr_fun (mdpPolicyValue_mdpGreedyRule hP (-R) hγ₀ hγ₁) s
  rw [v_neg hP hγ₀ hγ₁ (isStochasticMatrix_deterministicPolicyMatrix _)] at hg; linarith
private lemma v_le_vS (hP : IsMDPTransitionKernel P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ :
    IsStochasticMatrix π) (s : S) : mdpPolicyValue P R γ π s ≤ -mdpOptimalValue P (-R) γ s := by
  linarith [mdpOptimalValue_le_mdpPolicyValue hP (-R) hγ₀ hγ₁ hπ s, v_neg (R := R) hP hγ₀ hγ₁ hπ s]
/-- Nonnegativity of `optimalRewardQValue` when every one-step reward is nonnegative. -/
theorem optimalRewardQValue_nonneg (hP : IsMDPTransitionKernel P) (hR : ∀ s a, 0 ≤ R s a) (hγ₀ : 0 ≤
    γ) (hγ₁ : γ < 1) (sa : S × A) : 0 ≤ optimalRewardQValue P R γ sa := by
  rw [qS_eq hP hγ₀ hγ₁]; exact add_nonneg (hR sa.1 sa.2) (mul_nonneg hγ₀ (sum_nonneg fun s' _ ↦
    mul_nonneg (hP.nonneg sa.1 sa.2 s') ((vS_eq_gr (R := R) hP hγ₀ hγ₁ s').symm ▸
    mdpPolicyValue_nonneg hP hR hγ₀ (isStochasticMatrix_deterministicPolicyMatrix _) s')))
/-- Upper bound $Q^*(s, a) \le (1 - \gamma)^{-1}$ when $R(s, a) \le 1$ and $0 \le \gamma < 1$. -/
theorem optimalRewardQValue_le_inv_one_sub (hP : IsMDPTransitionKernel P) (hR : ∀ s a, R s a ≤ 1)
  (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (sa : S × A) : optimalRewardQValue P R γ sa ≤ 1 / (1 - γ) := (le_sup'
  (fun a ↦ optimalRewardQValue P R γ (sa.1, a)) (mem_univ sa.2)).trans ((vS_sup hP hγ₀ hγ₁
  sa.1).symm.trans_le ((vS_eq_gr (R := R) hP hγ₀ hγ₁ sa.1).trans_le (mdpPolicyValue_le_inv_one_sub
  hP hR hγ₀ hγ₁ (isStochasticMatrix_deterministicPolicyMatrix _) sa.1)))
/-- Greedy support characterization of optimal stationary policies. -/
theorem isOptimalPolicy_iff_greedy_optimalRewardQValue (hP : IsMDPTransitionKernel P) (R : S → A →
    ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {πs : Matrix S A ℝ} (hπs : IsStochasticMatrix πs) : (∀ π : Matrix
    S A ℝ, IsStochasticMatrix π → ∀ s, mdpPolicyValue P R γ π s ≤ mdpPolicyValue P R γ πs s) ↔ ∀ s
    a, 0 < πs s a → optimalRewardQValue P R γ (s, a) = univ.sup' univ_nonempty (fun a' ↦
    optimalRewardQValue P R γ (s, a')) := by
  let Qs := optimalRewardQValue P R γ; let Vs (s : S) := -mdpOptimalValue P (-R) γ s
  have hVs (s : S) : Vs s = univ.sup' univ_nonempty (fun a ↦ Qs (s, a)) := vS_sup hP hγ₀ hγ₁ s
  have hB (s : S) : mdpPolicyBellmanOp P R γ πs Vs s = ∑ a, πs s a * Qs (s, a) := by
    simp only [Qs, mdpPolicyBellmanOp_apply, mdpPolicyCost_apply, mdpPolicyTransitionMatrix_apply,
      qS_eq hP hγ₀ hγ₁, mul_add, sum_add_distrib, mul_sum, sum_mul]; exact congrArg₂ (· + ·)
        (sum_congr rfl fun _ _ ↦ mul_comm _ _)
        (sum_comm.trans <| sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
  refine ⟨fun hopt s a ha ↦ ?_, fun hgr π hπ s ↦ ?_⟩
  · have hV : mdpPolicyValue P R γ πs = Vs := funext fun u ↦ by
      linarith [v_le_vS (R := R) hP hγ₀ hγ₁ hπs u, vS_eq_gr (R := R) hP hγ₀ hγ₁ u,
        hopt _ (isStochasticMatrix_deterministicPolicyMatrix (mdpGreedyRule P (-R) γ)) u]
    have hfp := congr_fun (mdpPolicyBellmanOp_mdpPolicyValue hP R hγ₀ hγ₁ hπs) s; rw [hV, hB] at hfp
    have h0 : ∑ b, πs s b * (Vs s - Qs (s, b)) = 0 := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]; rw [hπs.row_sum s, one_mul, hfp, sub_self]
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_nonneg (hπs.nonneg s b)
      (sub_nonneg.mpr (hVs s ▸ le_sup' (fun b' ↦ Qs (s, b')) (mem_univ b)))).mp h0 a
      (mem_univ a))).elim (absurd · ha.ne') fun h ↦ by rw [← hVs s]; linarith
  · have hfp : mdpPolicyBellmanOp P R γ πs Vs = Vs := funext fun u ↦ by
      rw [hB u]; simp_rw [show ∀ b, πs u b * Qs (u, b) = πs u b * Vs u from fun b ↦
        (eq_or_lt_of_le (hπs.nonneg u b)).elim (fun h0 ↦ by rw [← h0, zero_mul, zero_mul])
          (fun hp ↦ by dsimp only [Qs]; rw [hgr u b hp, hVs u]), ← sum_mul, hπs.row_sum u, one_mul]
    linarith [v_le_vS (R := R) hP hγ₀ hγ₁ hπ s,
      congr_fun (eq_mdpPolicyValue_of_fixedPt hP R hγ₀ hγ₁ hπs hfp) s]
end RewardBellman
section GeometricMixing
variable {S : Type*} [Fintype S] [Nonempty S] {P : Matrix S S ℝ}
/-- Unique strictly positive stationary probability distribution of an irreducible finite chain. -/
theorem existsUnique_stationary_pos_of_isIrreducible (hP : IsStochasticMatrix P) (hIrr :
    P.IsIrreducible) : ∃! κ : S → ℝ, IsProbDist κ ∧ IsStationaryMeasure P κ ∧ ∀ s, 0 < κ s := by
  classical
  let hU := hIrr.isUnichain hP; refine ⟨hU.stationary, ⟨hU.isProbDist_stationary,
    hU.isStationaryMeasure_stationary, fun s ↦ (hU.stationary_pos_iff_mem_uniqueClosedClass s).mpr
    (hIrr.uniqueClosedClass_eq_univ hU ▸ Set.mem_univ s)⟩, fun _ ⟨hp, hs, _⟩ ↦ hU.eq_stationary hp
    hs⟩
/-- Submultiplicativity of worst-case total-variation distance: $d(t + s) \le 2\,d(t)\,d(s)$. -/
theorem maxTvDist_add_le_two_mul [DecidableEq S] (hP : IsStochasticMatrix P) {π : S → ℝ} (hπp :
    IsProbDist π) (hπs : IsStationaryMeasure P π) (t s : ℕ) : P.maxTvDist π (t + s) ≤ 2 *
    P.maxTvDist π t * P.maxTvDist π s := by
  refine maxTvDist_le_of_forall (mul_nonneg (mul_nonneg (by norm_num) (maxTvDist_nonneg P π t))
    (maxTvDist_nonneg P π s)) fun ν hν ↦ ?_
  let μ := ν ᵥ* P ^ t; have hs0 : ∑ x, (μ x - π x) = 0 := by
    rw [sum_sub_distrib, ((hP.pow t).vecMul_isProbDist hν).sum_eq_one, hπp.sum_eq_one, sub_self]
  have hd (z : S) : (ν ᵥ* P ^ (t + s)) z - π z = ∑ x, (μ x - π x) * ((P ^ s) x z - π z) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hs0, zero_mul, sub_zero]; rw [pow_add, ←
      vecMul_vecMul, ← congr_fun (hπs.pow s) z]; simp [μ, vecMul, dotProduct, sub_mul,
      sum_sub_distrib]
  have hr (x : S) : ∑ z, |(P ^ s) x z - π z| ≤ 2 * P.maxTvDist π s := by
    have hx := le_sup' (f := fun u : S ↦ tvDistVec ((P ^ s) u) π) (mem_univ x); rw [←
      maxTvDist_eq_sup', tvDistVec_apply] at hx; linarith
  rw [tvDistVec_apply]; simp_rw [hd]; refine (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦
    abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_; rw [sum_comm]; simp_rw [abs_mul, ← mul_sum];
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hr x)
    (abs_nonneg _)) (by norm_num)).trans ?_; rw [← sum_mul, show (1 / 2 : ℝ) * ((∑ x, |μ x - π x|) *
    (2 * P.maxTvDist π s)) = 2 * tvDistVec μ π * P.maxTvDist π s by rw [tvDistVec_apply]; ring];
    nlinarith [tvDistVec_vecMul_pow_le_maxTvDist P π t hν, maxTvDist_nonneg P π s]
/-- Quantitative geometric TV mixing for any irreducible, aperiodic row-stochastic matrix. -/
theorem exists_geometric_tv_mixing_of_isIrreducible_isAperiodic [DecidableEq S] (hP :
    IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) {κ : S → ℝ} (hκp :
    IsProbDist κ) (hκs : IsStationaryMeasure P κ) : ∃ C > 0, ∃ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
    P.maxTvDist κ k ≤ C * σ ^ k := by
  have hPr := (isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩; obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (hPr.tendsto_maxTvDist hP hκs hκp) (1 / 4) (by norm_num)
  let m : ℕ := max N 1; have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hm_le : P.maxTvDist κ m ≤ 1 / 4 := by
    simpa [Real.dist_eq, abs_of_nonneg (maxTvDist_nonneg P κ m)] using (hN m (le_max_left N 1)).le
  have hmp (q : ℕ) : P.maxTvDist κ (q * m) ≤ (2⁻¹ : ℝ) ^ q := by
    induction q with
    | zero => exact maxTvDist_le_of_forall (by simp) fun _ h ↦ by simpa using tvDistVec_le_one h hκp
    | succ q ih =>
      exact (Nat.succ_mul q m).symm ▸ (maxTvDist_add_le_two_mul hP hκp hκs _ _).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left ih (by norm_num)) hm_le (maxTvDist_nonneg P κ m)
        (by positivity)).trans_eq (by rw [pow_succ]; ring))
  let σ : ℝ := (2⁻¹ : ℝ) ^ (m : ℝ)⁻¹; have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hσ₀ : 0 < σ := Real.rpow_pos_of_pos (by norm_num) _; have hσ₁ : σ < 1 := Real.rpow_lt_one
    (by norm_num) (by norm_num) (inv_pos.mpr hmr); have hσm : σ ^ m = 2⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; simp [hmr.ne']
  refine ⟨2, by norm_num, σ, ⟨hσ₀, hσ₁⟩, fun k ↦ (maxTvDist_antitone hP hκs
    (Nat.div_mul_le_self k m)).trans ((hmp _).trans ?_)⟩; rw [show (2⁻¹ : ℝ) ^ (k / m) =
    2 * σ ^ ((k / m + 1) * m) by rw [pow_mul', hσm, pow_succ]; ring]; linarith
    [pow_le_pow_of_le_one hσ₀.le hσ₁.le (show k ≤ (k / m + 1) * m by
      nlinarith [Nat.div_add_mod k m, Nat.mod_lt k hm0])]
end GeometricMixing
/-- A filtered state-action trajectory $(S_k, A_k)_{k \ge 0}$ generated by policy $\pi_b$. -/
def IsMDPTrajectory {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
  (P : S → A → S → ℝ) (π_b : Matrix S A ℝ) (𝒢 : Filtration ℕ mΩ) (S_ : ℕ → Ω → S) (A_ : ℕ → Ω → A)
  (μ : Measure Ω) : Prop := (∀ k, Measurable[𝒢 k] (S_ k)) ∧ (∀ k, Measurable[𝒢 (k + 1)] (A_ k)) ∧ ∀
  k (a : A) (s' : S), μ[({ω | A_ k ω = a ∧ S_ (k + 1) ω = s'}).indicator (1 : Ω → ℝ) | 𝒢 k] =ᵐ[μ]
  fun ω ↦ π_b (S_ k ω) a * P (S_ k ω) a s'
/-- Definitional unfolding of `IsMDPTrajectory`. -/
@[simp, grind =] lemma isMDPTrajectory_iff {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A]
  {mΩ : MeasurableSpace Ω} (P : S → A → S → ℝ) (π_b : Matrix S A ℝ) (𝒢 : Filtration ℕ mΩ) (S_ : ℕ →
  Ω → S) (A_ : ℕ → Ω → A) (μ : Measure Ω) : IsMDPTrajectory P π_b 𝒢 S_ A_ μ ↔ (∀ k, Measurable[𝒢 k]
  (S_ k)) ∧ (∀ k, Measurable[𝒢 (k + 1)] (A_ k)) ∧ ∀ k (a : A) (s' : S), μ[({ω | A_ k ω = a ∧ S_ (k +
  1) ω = s'}).indicator (1 : Ω → ℝ) | 𝒢 k] =ᵐ[μ] fun ω ↦ π_b (S_ k ω) a * P (S_ k ω) a s' := Iff.rfl
/-- Time-shifted filtration $m \mapsto \mathcal{G}_{m + d}$. -/
def filtrationShift {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ mΩ) (d : ℕ) : Filtration
  ℕ mΩ := ⟨fun m ↦ 𝒢 (m + d), fun _ _ h ↦ 𝒢.mono (Nat.add_le_add_right h d), fun m ↦ 𝒢.le (m + d)⟩
/-- Pointwise evaluation of `filtrationShift`. -/
@[simp, grind =] lemma filtrationShift_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ
  mΩ) (d m : ℕ) : filtrationShift 𝒢 d m = 𝒢 (m + d) := rfl
/-- Canonical realization of `IsMDPTrajectory` on `ℕ → A × S` with initial state law `ν₀`. -/
theorem exists_canonical_mdpTrajectory {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π_b : Matrix S A ℝ} (hπ :
    IsStochasticMatrix π_b) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) : ∃ μ : Measure (ℕ → A × S),
    IsProbabilityMeasure μ ∧ IsMDPTrajectory P π_b (Filtration.piLE (X := fun _ : ℕ ↦ A × S)) (fun k
    ω ↦ (ω k).2) (fun k ω ↦ (ω (k + 1)).1) μ ∧ ∀ s : S, μ.real {ω | (ω 0).2 = s} = ν₀ s := by
  classical
  let M : Matrix (A × S) (A × S) ℝ := of fun p q ↦ π_b p.2 q.1 * P p.2 q.1 q.2
  have hM : IsStochasticMatrix M := ⟨fun _ _ ↦ mul_nonneg (hπ.nonneg _ _) (hP.nonneg _ _ _), fun p ↦
    by simp only [M, of_apply, Fintype.sum_prod_type]; simp_rw [← mul_sum, hP.sum_eq_one,
      mul_one]; exact hπ.row_sum p.2⟩; let κ := rowStochastic.toKernel hM.toRowStochastic
  let ν : Measure (A × S) := hν₀.toPMF.toMeasure.map (Classical.arbitrary A, ·)
  have : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply .of_discrete .univ]; simp⟩
  let hMC := isMarkovChain_markovChainLaw ν κ; refine ⟨markovChainLaw ν κ, inferInstance, ⟨fun k ↦
    measurable_snd.comp (hMC.adapted k), fun k ↦ measurable_fst.comp (hMC.adapted (k + 1)), fun k a
    s' ↦ ?_⟩, fun s ↦ ?_⟩
  · rw [show {ω : ℕ → A × S | (ω (k + 1)).1 = a ∧ (ω (k + 1)).2 = s'} = (fun ω ↦ ω (k + 1)) ⁻¹'
      {(a, s')} by ext; simp [Prod.ext_iff]]; filter_upwards [hMC.condExp_indicator_add k 1
      .of_discrete] with ω hω; change (markovChainLaw ν κ)[((fun x ↦ x (k + 1)) ⁻¹'
      {(a, s')}).indicator (fun _ ↦ 1) | Filtration.piLE k] ω = _; rw [show π_b (ω k).2 a *
      P (ω k).2 a s' = (κ (ω k) {(a, s')}).toReal by simp [κ, M]]; simpa only [pow_one,
      Measure.real_def] using hω
  · dsimp only [ν]; rw [Measure.real_def, show {ω : ℕ → A × S | (ω 0).2 = s} = (fun ω ↦ ω 0) ⁻¹'
      (Prod.snd ⁻¹' {s}) from rfl, ← Measure.map_apply (measurable_pi_apply (X := fun _ ↦ A × S) 0)
      .of_discrete, markovChainLaw_map_eval_zero, Measure.map_apply .of_discrete .of_discrete]; simp
      [Set.preimage_preimage, ENNReal.toReal_ofReal (hν₀.nonneg s)]
private abbrev pMat := @mdpPolicyTransitionMatrix
section WindowChainBridge
private def shN {α : Type*} {m : ℕ} (f : Fin m → α) (x : α) : Fin m → α := fun i ↦ if _ : i.1 + 1 <
  m then f ⟨i.1 + 1, by omega⟩ else x
private lemma ne_act {S A} [Fintype A] {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    Nonempty A := univ_nonempty_iff.mp <| nonempty_of_sum_ne_zero (hπ.row_sum s ▸ one_ne_zero)
private def iterSh {Q X : Type*} (sh : Q → X → Q) : ∀ d : ℕ, Q → (Fin d → X) → Q
  | 0, q, _ => q
  | d + 1, q, ps => iterSh sh d (sh q (ps 0)) (ps ∘ Fin.succ)
private lemma shN_iter {α : Type*} {m : ℕ} : ∀ r (_ : r ≤ m) (f : Fin m → α) (xs : _) (i : Fin m),
  iterSh shN r f xs i = if h : i.1 + r < m then f ⟨i.1 + r, h⟩ else xs ⟨i.1 + r - m, by omega⟩
  | 0, _, _, _, _ => by simp [iterSh]
  | r + 1, _, f, xs, i => by
    rw [iterSh, shN_iter r (by omega) (shN f (xs 0)) (xs ∘ Fin.succ) i]; split_ifs with h1 h2
    · simp only [shN, show i.1 + r + 1 < m by omega, ↓reduceDIte]; rfl
    · simp only [shN, show ¬(i.1 + r + 1 < m) by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega
    · omega
    · exact congrArg xs (Fin.ext (by dsimp; omega))
private lemma shN_full {α : Type*} {m : ℕ} (f xs : Fin m → α) : iterSh shN m f xs = xs := funext fun
  i ↦ (shN_iter m le_rfl f xs i).trans (by simp [show ¬(i.1 + m < m) by omega])
private lemma wf_iter {S X Y Q : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] {PY : Matrix Y Y ℝ}
  {K : S → X → ℝ} {nx : X → S} (pr : Y → Q) (eS : Q → S) (sh : Q → X → Q) (hend : ∀ q x, eS (sh q x)
  = nx x) (hsum : ∀ y (g : Q → ℝ), ∑ z, PY y z * g (pr z) = ∑ x, K (eS (pr y)) x * g (sh (pr y) x))
  : ∀ d y (g : Q → ℝ), ∑ z, (PY ^ d) y z * g (pr z) = ∑ ps : Fin d → X, (∏ i : Fin d, K (Fin.cases
  (eS (pr y)) (fun j ↦ nx (ps j)) i.castSucc) (ps i)) * g (iterSh sh d (pr y) ps)
  | 0, _, _ => by simp [iterSh, Matrix.one_apply, ite_mul, Finset.univ_unique]
  | d + 1, y, g => by
    simp_rw [pow_succ', Matrix.mul_apply, sum_mul, mul_assoc]; rw [sum_comm]; simp_rw [← mul_sum,
      wf_iter pr eS sh hend hsum d _ g]; rw [hsum y (fun q ↦ ∑ ps : Fin d → X, (∏ i : Fin d, K
      (Fin.cases (eS q) (fun j ↦ nx (ps j)) i.castSucc) (ps i)) * g (iterSh sh d q ps))]; simp_rw
      [hend, mul_sum, ← mul_assoc]; let f (ps : Fin (d + 1) → X) := (∏ i : Fin (d + 1), K (Fin.cases
      (eS (pr y)) (fun j ↦ nx (ps j)) i.castSucc) (ps i)) * g (iterSh sh (d + 1) (pr y) ps); rw [←
      (Fin.consEquiv (fun _ : Fin (d + 1) ↦ X)).sum_comp f, Fintype.sum_prod_type]; exact sum_congr
      rfl fun x _ ↦ sum_congr rfl fun ps' _ ↦ by
      have hc : Fin.cons x ps' ∘ Fin.succ = ps' := funext fun _ ↦ rfl; simp only [f,
        Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cases_zero, Fin.cons_zero,
        iterSh, hc, mul_assoc]; congr 2; exact prod_congr rfl fun j _ ↦ by
        rw [← Fin.succ_castSucc, Fin.cases_succ, Fin.cons_succ]
        rcases d with _ | _ <;> [exact Fin.elim0 j; (cases j using Fin.cases <;> rfl)]
variable {S A Y : Type*} [Fintype S] [Fintype A] [Fintype Y] [DecidableEq Y]
private lemma wf_pow [DecidableEq S] {P : S → A → S → ℝ} {π : Matrix S A ℝ} {PY : Matrix Y Y ℝ} (eS
    sS : Y → S) (sh : Y → A × S → Y) (w : Y → ℝ) (d : ℕ) (hend : ∀ y p, eS (sh y p) = p.2) (hsum : ∀
    y (g : Y → ℝ), ∑ z, PY y z * g z = ∑ a, ∑ s', π (eS y) a * P (eS y) a s' * g (sh y (a, s'))) (hb
    : ∀ y z, (PY ^ d) y z = (if eS y = sS z then 1 else 0) * w z) (k : ℕ) (y z : Y) : (PY ^ (k + d))
    y z = ((pMat P π) ^ k) (eS y) (sS z) * w z := by
  induction k generalizing y with
  | zero => rw [zero_add, pow_zero, Matrix.one_apply, hb]
  | succ k ih =>
    rw [Nat.succ_add, pow_succ', Matrix.mul_apply]; simp_rw [ih, ← mul_assoc, ← sum_mul]; rw [hsum y
      (fun u ↦ ((pMat P π) ^ k) (eS u) (sS z))]; simp_rw [hend, pow_succ', Matrix.mul_apply,
      mdpPolicyTransitionMatrix_apply, sum_mul]; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦
      sum_congr rfl fun _ _ ↦ by ring
private lemma wf_mc {Ω : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] {mΩ :
    MeasurableSpace Ω} {P : S → A → S → ℝ} {π : Matrix S A ℝ} {PY : Matrix Y Y ℝ} (hPY :
    IsStochasticMatrix PY) {𝒢 : Filtration ℕ mΩ} {S_ : ℕ → Ω → S} {A_ : ℕ → Ω → A} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π 𝒢 S_ A_ μ) {d : ℕ} {Y_ : ℕ → Ω → Y} (eS : Y →
    S) (sh : Y → A × S → Y) (had : Adapted (filtrationShift 𝒢 d) Y_) (hnx : ∀ k ω, Y_ (k + 1) ω = sh
    (Y_ k ω) (A_ (k + d) ω, S_ (k + d + 1) ω)) (heY : ∀ k ω, eS (Y_ k ω) = S_ (k + d) ω) (hsum : ∀ y
    (g : Y → ℝ), ∑ z, PY y z * g z = ∑ a, ∑ s', π (eS y) a * P (eS y) a s' * g (sh y (a, s'))) :
    IsMarkovChain (filtrationShift 𝒢 d) Y_ (rowStochastic.toKernel hPY.toRowStochastic) μ := by
  classical
  refine ⟨had, fun k f _ _ ↦ ?_⟩; let m := k + d; let fY (p : A × S) (ω : Ω) := f (sh (Y_ k ω) p)
  let iAS (p : A × S) : Ω → ℝ := ({ω | A_ m ω = p.1 ∧ S_ (m + 1) ω = p.2}).indicator 1
  have hZ (p : A × S) : StronglyMeasurable[𝒢 m] (fY p) := ((Measurable.of_discrete (f := fun y ↦ f
    (sh y p))).comp (had k)).stronglyMeasurable
  have hI (p : A × S) : Integrable (iAS p) μ := (integrable_const (1 : ℝ)).indicator (((hT.2.1
    m).mono (𝒢.le _) le_rfl (t := {a | a = p.1}) .of_discrete).inter ((hT.1 (m + 1)).mono (𝒢.le _)
    le_rfl (t := {s | s = p.2}) .of_discrete))
  have hpI (p : A × S) : Integrable (fY p * iAS p) μ := (hI p).bdd_mul (c := ∑ y, ‖f (sh y p)‖) ((hZ
    p).mono (𝒢.le m)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ single_le_sum (fun y _ ↦
    norm_nonneg (f (sh y p))) (mem_univ (Y_ k ω)))
  have ht (p : A × S) : μ[fY p * iAS p | 𝒢 m] =ᵐ[μ] fun ω ↦ fY p ω * (π (S_ m ω) p.1 * P (S_ m ω)
    p.1 p.2) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hZ p) (hpI p) (hI p), hT.2.2 m p.1 p.2]
      with ω hp htr; rw [Pi.mul_apply] at hp; rw [hp, htr]
  rw [filtrationShift_apply, show (fun ω ↦ f (Y_ (k + 1) ω)) = ∑ p : A × S, fY p * iAS p by
    ext ω; rw [hnx k]; simp [fY, iAS, m, Set.indicator_apply, Fintype.sum_prod_type, ite_and]]
  filter_upwards [condExp_finsetSum (fun p _ ↦ hpI p) (𝒢 m), ae_all_iff.mpr ht] with ω hsc hts
  rw [hsc, Finset.sum_apply, sum_congr rfl fun p _ ↦ hts p, Fintype.sum_prod_type, integral_fintype
    Integrable.of_finite]; simp_rw [show ∀ z : Y, (rowStochastic.toKernel
    hPY.toRowStochastic (Y_ k ω)).real {z} • f z = PY (Y_ k ω) z * f z from fun _ ↦ by
      simp [Measure.real_def], hsum, heY k ω]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by dsimp [fY]; ring
variable [DecidableEq S]
private def WinF (PS : Matrix S S ℝ) (PY : Matrix Y Y ℝ) (eS sS : Y → S) (w : Y → ℝ) (d : ℕ) : Prop
  := IsStochasticMatrix PY ∧ (∀ k y z, (PY ^ (k + d)) y z = (PS ^ k) (eS y) (sS z) * w z) ∧ (∀ z, 0
  ≤ w z) ∧ Function.Surjective eS
variable {PS : Matrix S S ℝ} {PY : Matrix Y Y ℝ} {eS sS : Y → S} {w : Y → ℝ} {d : ℕ}
private lemma wf_sum (hW : WinF PS PY eS sS w d) (s) : ∑ z, (if sS z = s then w z else 0) = 1 := by
  obtain ⟨y, hy⟩ := hW.2.2.2 s; rw [← (hW.1.pow d).row_sum y]; refine sum_congr rfl fun z _ ↦ ?_;
    have h0 := hW.2.1 0 y z; simp only [zero_add, pow_zero, Matrix.one_apply, hy] at h0; rw [h0];
    by_cases h : sS z = s <;> [(rw [h]; simp); simp [h, Ne.symm h]]
private lemma wf_prob (hW : WinF PS PY eS sS w d) {κ : S → ℝ} (hκ : IsProbDist κ) : IsProbDist (fun
    z ↦ κ (sS z) * w z) := by
  refine ⟨fun z ↦ mul_nonneg (hκ.nonneg _) (hW.2.2.1 z), ?_⟩; have h := sum_congr (s₁ := (univ :
    Finset S)) rfl fun s _ ↦ congrArg (κ s * ·) (wf_sum hW s); simp only [mul_one, mul_sum] at h; rw
    [← hκ.sum_eq_one, ← h, sum_comm]; exact sum_congr rfl fun z _ ↦ by simp [mul_ite]
private lemma wf_uniq (hW : WinF PS PY eS sS w d) (hU : PS.IsUnichain) {νY : Y → ℝ} (hp : IsProbDist
    νY) (hs : IsStationaryMeasure PY νY) : νY = fun z ↦ hU.stationary (sS z) * w z := by
  let ν : S → ℝ := fun s ↦ ∑ y : Y, if eS y = s then νY y else 0
  have hνp : IsProbDist ν := ⟨fun _ ↦ sum_nonneg fun y _ ↦ by
      split_ifs <;> [exact hp.nonneg y; exact le_rfl],
    by rw [sum_comm]; simp only [sum_ite_eq, mem_univ, ↓reduceIte]; exact hp.sum_eq_one⟩
  have hf (k : ℕ) (z : Y) : νY z = (ν ᵥ* PS ^ k) (sS z) * w z := by
    rw [congr_fun (hs.pow (k + d)).symm z]; simp only [vecMul, dotProduct, hW.2.1 k]; simp_rw [←
      mul_assoc, ← sum_mul]; congr 1; simp only [ν, sum_mul]; rw [sum_comm]; exact sum_congr rfl
      fun _ _ ↦ by simp [ite_mul, sum_ite_eq]
  have hm (k : ℕ) (s : S) : (ν ᵥ* PS ^ k) s = ∑ z : Y, if sS z = s then νY z else 0 := by
    rw [← mul_one ((ν ᵥ* PS ^ k) s), ← wf_sum hW s, mul_sum]; exact sum_congr rfl fun z _ ↦ by
      split_ifs with hz <;> [rw [hf k z, hz]; rw [mul_zero]]
  have hνs : IsStationaryMeasure PS ν := (isStationaryMeasure_iff PS ν).mpr <| funext fun s ↦ by
    simpa only [pow_zero, vecMul_one, pow_one] using (hm 1 s).trans (hm 0 s).symm
  ext z; rw [hf 0 z, pow_zero, vecMul_one, hU.eq_stationary hνp hνs]
private lemma wf_tv [Nonempty S] [Nonempty Y] (hW : WinF PS PY eS sS w d) (κ : S → ℝ) (k : ℕ) :
    PY.maxTvDist (fun z ↦ κ (sS z) * w z) (k + d) = PS.maxTvDist κ k := by
  have hrow (y : Y) : tvDistVec ((PY ^ (k + d)) y) (fun z ↦ κ (sS z) * w z) = tvDistVec ((PS ^ k)
    (eS y)) κ := by
    rw [tvDistVec_apply, tvDistVec_apply]; congr 1; simp_rw [hW.2.1 k y, ← sub_mul, abs_mul, show ∀
      z, |w z| = w z from fun z ↦ abs_of_nonneg (hW.2.2.1 z)]; have hw (s : S) := congrArg (|(PS ^
      k) (eS y) s - κ s| * ·) (wf_sum hW s); simp only [mul_one, mul_sum, mul_ite, mul_zero] at hw;
      conv_rhs => rw [← sum_congr rfl fun s _ ↦ hw s, sum_comm]
    exact (sum_congr rfl fun _ _ ↦ by simp [sum_ite_eq]).symm
  rw [maxTvDist_eq_sup', maxTvDist_eq_sup']; exact le_antisymm (sup'_le _ _ fun y _ ↦ (hrow
    y).le.trans (le_sup' (fun s : S ↦ tvDistVec ((PS ^ k) s) κ) (mem_univ _))) (sup'_le _ _
    fun s _ ↦ by obtain ⟨y, hy⟩ := hW.2.2.2 s; rw [← hy, ← hrow y]; exact le_sup' (fun u ↦
      tvDistVec ((PY ^ (k + d)) u) _) (mem_univ y))
private lemma wf_mix [Nonempty S] [Nonempty Y] (hW : WinF PS PY eS sS w d) {κ : S → ℝ} (hκ :
    IsProbDist κ) {C σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hmix : ∀ k, PS.maxTvDist κ k ≤ C * σ ^ k)
    (k : ℕ) : PY.maxTvDist (fun z ↦ κ (sS z) * w z) k ≤ (max 1 C / σ ^ d) * σ ^ k := by
  have hσd : 0 < σ ^ d := pow_pos hσ₀ d; by_cases hkd : d ≤ k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkd; rw [wf_tv hW κ m]; exact (hmix m).trans
      ((mul_le_mul_of_nonneg_right (le_max_right 1 C) (pow_nonneg hσ₀.le m)).trans_eq
      (by rw [pow_add]; field_simp [hσd.ne']))
  · refine (maxTvDist_le_of_forall zero_le_one fun ν hν ↦ tvDistVec_le_one ((hW.1.pow
      k).vecMul_isProbDist hν) (wf_prob hW hκ)).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hσd, one_mul]
    exact (pow_le_pow_of_le_one hσ₀.le hσ₁.le (by omega)).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left 1 C))
private lemma wf_stat {κ : S → ℝ} (hpow : ∀ k y z, (PY ^ (k + d)) y z = (PS ^ k) (eS y) (sS z) *
    w z) (hκ : IsStationaryMeasure PS κ) (sec : Y → S → Y) (hsec : ∀ z s, eS (sec z s) = s) :
    IsStationaryMeasure PY (fun z ↦ κ (sS z) * w z) := by
  rw [isStationaryMeasure_iff]; ext z; let ν₀ (y : Y) := ∑ s : S, if sec z s = y then κ s else 0
  have hp (k : ℕ) : ν₀ ᵥ* PY ^ (k + d) = fun u ↦ κ (sS u) * w u := funext fun u ↦ by
    simp only [vecMul, dotProduct, ν₀, hpow k, sum_mul]; rw [sum_comm]; simp_rw [fun s ↦ show ∑ y,
      (if sec z s = y then κ s else 0) * ((PS ^ k) (eS y) (sS u) * w u) = κ s * (PS ^ k) s (sS u) *
      w u by simp [ite_mul, hsec z s, mul_assoc], ← sum_mul]; exact congrArg (· * w u)
      (congr_fun (hκ.pow k) _)
  have h1 := hp 1; rw [Nat.add_comm 1 d, pow_succ, ← vecMul_vecMul, show ν₀ ᵥ* PY ^ d = _ by
    simpa using hp 0] at h1; exact congr_fun h1 z
end WindowChainBridge
/-- State space of the forward $n$-step window $(s_0, (a_0, s_1), \dots, (a_{n-1}, s_n))$. -/
abbrev StepWindow (S A : Type*) (n : ℕ) : Type _ := S × (Fin n → A × S)
section StepWindowDefs
variable {S A : Type*} {n : ℕ}
/-- Extract the $i$-th state ($0 \le i \le n$) from a forward $n$-step window. -/
def stepWindowState (y : StepWindow S A n) (i : Fin (n + 1)) : S := Fin.cases y.1 (Prod.snd ∘ y.2) i
/-- Extract the $i$-th action ($0 \le i < n$) from a forward $n$-step window. -/
def stepWindowAct (y : StepWindow S A n) (i : Fin n) : A := (y.2 i).1
/-- Zero-index evaluation of `stepWindowState`. -/
@[simp, grind =] lemma stepWindowState_zero (y : StepWindow S A n) : stepWindowState y 0 = y.1 :=
  rfl
/-- Successor-index evaluation of `stepWindowState`. -/
@[simp, grind =] lemma stepWindowState_succ (y : StepWindow S A n) (j : Fin n) : stepWindowState y
  j.succ = (y.2 j).2 := rfl
/-- Pointwise evaluation of `stepWindowAct`. -/
@[simp, grind =] lemma stepWindowAct_apply (y : StepWindow S A n) (j : Fin n) : stepWindowAct y j =
  (y.2 j).1 := rfl
/-- Construct the $k$-th forward $n$-step window along a state-action trajectory. -/
def trajStepWindow {Ω : Type*} (S_ : ℕ → Ω → S) (A_ : ℕ → Ω → A) (n k : ℕ) (ω : Ω) : StepWindow S A
  n := (S_ k ω, fun j ↦ (A_ (k + j.1) ω, S_ (k + j.1 + 1) ω))
/-- One-step transition matrix of the forward $n$-step trajectory window chain ($n \ge 1$). -/
def stepWindowMatrix [DecidableEq S] [DecidableEq A] (P : S → A → S → ℝ) (π_b : Matrix S A ℝ) (n :
  ℕ) : Matrix (StepWindow S A n) (StepWindow S A n) ℝ := of fun y z ↦ if hn : 1 ≤ n then if z =
  ((y.2 ⟨0, hn⟩).2, fun i ↦ if _ : i.1 + 1 < n then y.2 ⟨i.1 + 1, by omega⟩ else z.2 ⟨n - 1, by
  omega⟩) then π_b (stepWindowState y (.last n)) (z.2 ⟨n - 1, by omega⟩).1 * P (stepWindowState y
  (.last n)) (z.2 ⟨n - 1, by omega⟩).1 (z.2 ⟨n - 1, by omega⟩).2 else 0 else if y = z then 1 else 0
/-- Stationary probability weight of the forward $n$-step trajectory window chain. -/
def stepWindowStationary (P : S → A → S → ℝ) (π_b : Matrix S A ℝ) (κ : S → ℝ) (n : ℕ) (y :
  StepWindow S A n) : ℝ := κ (stepWindowState y 0) * ∏ i : Fin n, π_b (stepWindowState y i.castSucc)
  (stepWindowAct y i) * P (stepWindowState y i.castSucc) (stepWindowAct y i) (stepWindowState y
  i.succ)
private def swSnoc (y : StepWindow S A n) (p) (hn) := ((y.2 ⟨0, hn⟩).2, shN y.2 p)
private abbrev swEnd (y : StepWindow S A n) : S := stepWindowState y (Fin.last n)
private lemma swLast (hn : 1 ≤ n) (y : StepWindow S A n) : swEnd y = (y.2 ⟨n - 1, by omega⟩).2 := by
  cases n with | zero => omega | succ _ => rfl
private lemma swSnocLast (hn : 1 ≤ n) (y : StepWindow S A n) (p : A × S) : swEnd (swSnoc y p hn) =
  p.2 := by rw [swLast hn]; simp [swSnoc, shN, show ¬(n - 1 + 1 < n) by omega]
private abbrev stepW (P : S → A → S → ℝ) (π_b : Matrix S A ℝ) (n) (z) := ∏ i : Fin n, π_b
  (stepWindowState z i.castSucc) (stepWindowAct z i) * P (stepWindowState z i.castSucc)
  (stepWindowAct z i) (stepWindowState z i.succ)
private lemma sw_sh (hn : 1 ≤ n) : ∀ r (_ : r ≤ n) (y : StepWindow S A n) (ps : Fin r → A × S),
  iterSh (fun u p ↦ swSnoc u p hn) r y ps = (stepWindowState y ⟨r, by omega⟩, iterSh shN r y.2 ps)
  | 0, _, _, _ => rfl
  | r + 1, _, y, ps => (sw_sh hn r (by omega) _ _).trans <| Prod.ext (by
      rcases r with _ | k <;> [exact (stepWindowState_succ y ⟨0, hn⟩).symm;
        (change ((swSnoc y (ps 0) hn).2 ⟨k, by omega⟩).2 = (y.2 ⟨k + 1, by omega⟩).2
         simp [swSnoc, shN, show k + 1 < n by omega])]) rfl
private lemma swMat_eq [DecidableEq S] [DecidableEq A] {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hn : 1 ≤ n) (y z : StepWindow S A n) : stepWindowMatrix P π_b n y z = if z = swSnoc y (z.2
    ⟨n - 1, by omega⟩) hn then π_b (swEnd y) (z.2 ⟨n - 1, by omega⟩).1 * P (swEnd y) (z.2 ⟨n - 1,
    by omega⟩).1 (z.2 ⟨n - 1, by omega⟩).2 else 0 := by simp [stepWindowMatrix, hn]; rfl
end StepWindowDefs
section StepWindowProps
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {P : S → A → S → ℝ}
  {π_b : Matrix S A ℝ}
private lemma swSum {n : ℕ} (hn : 1 ≤ n) (y : StepWindow S A n) (g : StepWindow S A n → ℝ) : ∑ z,
    stepWindowMatrix P π_b n y z * g z = ∑ a, ∑ s', π_b (swEnd y) a * P (swEnd y) a s' * g (swSnoc y
    (a, s') hn) := by
  have key (z : StepWindow S A n) (p : A × S) : (if z.2 ⟨n - 1, by omega⟩ = p then stepWindowMatrix
    P π_b n y z * g z else 0) = if z = swSnoc y p hn then π_b (swEnd y) p.1 * P (swEnd y) p.1 p.2 *
    g (swSnoc y p hn) else 0 := by
    by_cases hz : z = swSnoc y p hn <;> [(subst hz; simp [swMat_eq hn, swSnoc, shN,
      show ¬(n - 1 + 1 < n) by omega]); (by_cases hp : z.2 ⟨n - 1, by omega⟩ = p <;>
        simp [swMat_eq hn, hz, hp])]
  rw [show ∑ z, stepWindowMatrix P π_b n y z * g z = ∑ z, ∑ p : A × S, if z.2 ⟨n - 1, by omega⟩ = p
    then stepWindowMatrix P π_b n y z * g z else 0 from sum_congr rfl fun z _ ↦ by simp, sum_comm];
    simp [key, Fintype.sum_prod_type]
/-- The forward $n$-step window transition matrix is row-stochastic. -/
theorem isStochasticMatrix_stepWindowMatrix (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix
    π_b) (n : ℕ) : IsStochasticMatrix (stepWindowMatrix P π_b n) := by
  by_cases hn : 1 ≤ n
  · refine ⟨fun _ _ ↦ by
      simp only [swMat_eq hn]
      split_ifs <;> [exact mul_nonneg (hπ.nonneg _ _) (hP.nonneg _ _ _); exact le_rfl], fun y ↦ ?_⟩
    have h := swSum (P := P) (π_b := π_b) hn y (fun _ ↦ 1); simp only [mul_one] at h
    rw [h]; simp_rw [← mul_sum, hP.sum_eq_one, mul_one]; exact hπ.row_sum _
  · exact ⟨fun _ _ ↦ by
      simp only [stepWindowMatrix, of_apply, hn, ↓reduceDIte]; split_ifs <;> norm_num,
      fun _ ↦ by simp [stepWindowMatrix, hn]⟩
private lemma swPowAdd {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (y z : StepWindow S A n) : ((stepWindowMatrix P
  π_b n) ^ (k + n)) y z = ((pMat P π_b) ^ k) (swEnd y) (stepWindowState z 0) * stepW P π_b n z := by
  refine wf_pow (P := P) (π := π_b) swEnd (fun u ↦ stepWindowState u 0) (fun u p ↦ swSnoc u p hn)
    (stepW P π_b n) n (swSnocLast hn) (swSum hn) (fun u v ↦ ?_) k y z; have hi := wf_iter (PY :=
    stepWindowMatrix P π_b n) (K := fun (s : S) (p : A × S) ↦ π_b s p.1 * P s p.1 p.2) (nx :=
    Prod.snd) id swEnd (fun w p ↦ swSnoc w p hn) (swSnocLast hn) (fun w g ↦ (swSum hn w g).trans
    (Fintype.sum_prod_type fun p : A × S ↦ π_b (swEnd w) p.1 * P (swEnd w) p.1 p.2 * g (swSnoc w p
    hn)).symm) n u (fun w ↦ if w = v then 1 else 0); simp only [id_eq, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte] at hi; rw [hi]; simp_rw [show ∀ ps, iterSh (fun w p ↦ swSnoc
    w p hn) n u ps = (swEnd u, ps) from fun ps ↦ (sw_sh hn n le_rfl u ps).trans (congrArg (swEnd u,
    ·) (shN_full u.2 ps)), Prod.ext_iff, ite_and, stepWindowState_zero]; by_cases h0 : swEnd u = v.1
    <;> [simp [h0, stepW, stepWindowState, stepWindowAct, Function.comp_def]; simp [h0]]
private lemma swFact (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π_b) {n : ℕ} (hn : 1 ≤
  n) : WinF (pMat P π_b) (stepWindowMatrix P π_b n) swEnd (fun u ↦ stepWindowState u 0) (stepW P π_b
  n) n := ⟨isStochasticMatrix_stepWindowMatrix hP hπ n, swPowAdd hn, fun _ ↦ prod_nonneg fun _ _ ↦
  mul_nonneg (hπ.nonneg _ _) (hP.nonneg _ _ _), fun s ↦ ⟨(s, fun _ ↦ ((ne_act hπ s).some, s)),
  swLast hn _⟩⟩
/-- `stepWindowStationary P π_b κ n` is stationary for `stepWindowMatrix P π_b n`. -/
theorem isStationaryMeasure_stepWindowStationary {κ : S → ℝ} (hκ : IsStationaryMeasure
    (mdpPolicyTransitionMatrix P π_b) κ) (n : ℕ) : IsStationaryMeasure (stepWindowMatrix P π_b n)
    (stepWindowStationary P π_b κ n) :=
  if hn : 1 ≤ n then wf_stat (swPowAdd hn) hκ (fun z s ↦ (s, fun _ ↦ ((z.2 ⟨0, hn⟩).1, s)))
    fun _ _ ↦ swLast hn _ else (isStationaryMeasure_iff _ _).mpr <| funext fun z ↦ by
      simp [vecMul, dotProduct, stepWindowMatrix, hn]
/-- Uniqueness of the stationary distribution of `stepWindowMatrix P π_b n` ($n \ge 1$). -/
theorem eq_stepWindowStationary_of_isUnichain (hP : IsMDPTransitionKernel P) (hπ :
  IsStochasticMatrix π_b) (hU : (mdpPolicyTransitionMatrix P π_b).IsUnichain) {n : ℕ} (hn : 1 ≤ n)
  {μY : StepWindow S A n → ℝ} (hp : IsProbDist μY) (hs : IsStationaryMeasure (stepWindowMatrix P π_b
  n) μY) : μY = stepWindowStationary P π_b hU.stationary n := wf_uniq (swFact hP hπ hn) hU hp hs
/-- Filtered Markov chain bridge for the forward $n$-step window process ($n \ge 1$). -/
theorem isMarkovChain_trajStepWindow {Ω : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {mΩ : MeasurableSpace Ω} (hP :
    IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π_b) {𝒢 : Filtration ℕ mΩ} {S_ : ℕ → Ω → S}
    {A_ : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π_b 𝒢 S_ A_ μ)
    {n : ℕ} (hn : 1 ≤ n) : IsMarkovChain (filtrationShift 𝒢 n) (trajStepWindow S_ A_ n)
    (rowStochastic.toKernel (isStochasticMatrix_stepWindowMatrix hP hπ n).toRowStochastic) μ := by
  have mS {j m} (h : j ≤ m) : Measurable[𝒢 m] (S_ j) := (hT.1 j).mono (𝒢.mono h) le_rfl; have mA {j
    m} (h : j + 1 ≤ m) : Measurable[𝒢 m] (A_ j) := (hT.2.1 j).mono (𝒢.mono h) le_rfl; refine wf_mc
    (isStochasticMatrix_stepWindowMatrix hP hπ n) hT swEnd (fun y p ↦ swSnoc y p hn) (fun k ↦ (mS
    (Nat.le_add_right k n)).prodMk ((@measurable_pi_iff _ _ _ (filtrationShift 𝒢 n k) _ _).mpr fun _
    ↦ (mA (by omega)).prodMk (mS (by omega)))) (fun k ω ↦ Prod.ext
    (by simp [trajStepWindow, swSnoc]) (funext fun i ↦ by
      simp only [trajStepWindow, swSnoc, shN]; split_ifs <;> exact Prod.ext (congrArg (A_ · ω)
        (by omega)) (congrArg (S_ · ω) (by omega))))
    (fun k ω ↦ by rw [swLast hn]; exact congrArg (S_ · ω) (by dsimp; omega)) (swSum hn)
variable [Nonempty S] [Nonempty A]
/-- Exact $(k + n)$-step TV identity for the forward $n$-step window chain ($n \ge 1$). -/
theorem maxTvDist_stepWindowMatrix_add (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π_b)
  (κ : S → ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : (stepWindowMatrix P π_b n).maxTvDist
  (stepWindowStationary P π_b κ n) (k + n) = (mdpPolicyTransitionMatrix P π_b).maxTvDist κ k :=
  wf_tv (swFact hP hπ hn) κ k
/-- Geometric TV decay for the forward $n$-step window chain ($n \ge 1$). -/
theorem exists_geometric_tv_mixing_stepWindow (hP : IsMDPTransitionKernel P) (hπ :
  IsStochasticMatrix π_b) {κ : S → ℝ} (hκ : IsProbDist κ) {n : ℕ} (hn : 1 ≤ n) {C σ : ℝ} (hσ₀ : 0 <
  σ) (hσ₁ : σ < 1) (hmix : ∀ k : ℕ, (mdpPolicyTransitionMatrix P π_b).maxTvDist κ k ≤ C * σ ^ k) : ∀
  k : ℕ, (stepWindowMatrix P π_b n).maxTvDist (stepWindowStationary P π_b κ n) k ≤ (max 1 C / σ ^ n)
  * σ ^ k := wf_mix (swFact hP hπ hn) hκ hσ₀ hσ₁ hmix
/-- Delayed mixing-time bound $t_\delta(\mathcal{M}_Y) \le t_\delta(\mathcal{M}_S) + n$. -/
theorem mixingTime_stepWindowMatrix_le (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π_b)
  (κ : S → ℝ) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hreach : ∃ t : ℕ, (mdpPolicyTransitionMatrix P
  π_b).maxTvDist κ t ≤ δ) : (stepWindowMatrix P π_b n).mixingTime (stepWindowStationary P π_b κ n) δ
  ≤ (mdpPolicyTransitionMatrix P π_b).mixingTime κ δ + n := mixingTime_le_of_le
  ((maxTvDist_stepWindowMatrix_add hP hπ κ hn _).trans_le (maxTvDist_mixingTime_le hreach))
end StepWindowProps
/-- `stepWindowStationary P π_b κ n` is a probability distribution whenever `κ` is. -/
theorem isProbDist_stepWindowStationary {S A : Type*} [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π_b : Matrix S A ℝ} (hπ : IsStochasticMatrix π_b) {κ : S → ℝ}
    (hκ : IsProbDist κ) (n : ℕ) : IsProbDist (stepWindowStationary P π_b κ n) := by
  classical
  exact if hn : 1 ≤ n then wf_prob (swFact hP hπ hn) hκ else (Nat.eq_zero_of_not_pos hn) ▸
    ⟨fun y ↦ by simp [stepWindowStationary, hκ.nonneg y.1], by
      simp [stepWindowStationary, Fintype.sum_prod_type, hκ.sum_eq_one]⟩
/-- State space of the truncated past-trace window $(s_0, \dots, s_\tau, a_\tau, s_{\tau+1})$. -/
abbrev TraceWindow (S A : Type*) (τ : ℕ) : Type _ := (Fin (τ + 1) → S) × A × S
/-- Construct the $k$-th past-trace window $(S_{k-\tau}, \dots, S_k, A_k, S_{k+1})$. -/
def trajTraceWindow {S A Ω : Type*} (S_ : ℕ → Ω → S) (A_ : ℕ → Ω → A) (τ k : ℕ) (ω : Ω) :
  TraceWindow S A τ := (fun i ↦ S_ (k - τ + i.1) ω, A_ k ω, S_ (k + 1) ω)
/-- One-step transition matrix of the past-trace window chain for $\mathrm{TD}(\lambda)$. -/
def traceWindowMatrix {S A : Type*} [DecidableEq S] (P : S → A → S → ℝ) (π : Matrix S A ℝ) (τ : ℕ) :
  Matrix (TraceWindow S A τ) (TraceWindow S A τ) ℝ := of fun y z ↦ if z.1 = (fun i : Fin (τ + 1) ↦
  if _ : i.1 + 1 < τ + 1 then y.1 ⟨i.1 + 1, by omega⟩ else y.2.2) then π y.2.2 z.2.1 * P y.2.2
  z.2.1 z.2.2 else 0
/-- Stationary probability weight of the truncated past-trace window chain. -/
def traceWindowStationary {S A : Type*} [Fintype A] (P : S → A → S → ℝ) (π : Matrix S A ℝ) (κ : S →
  ℝ) (τ : ℕ) (y : TraceWindow S A τ) : ℝ := κ (y.1 0) * ((∏ i : Fin τ, mdpPolicyTransitionMatrix P π
  (y.1 i.castSucc) (y.1 i.succ)) * (π (y.1 (Fin.last τ)) y.2.1 * P (y.1 (Fin.last τ)) y.2.1 y.2.2))
private abbrev tsh {S} {τ} (q : (Fin (τ + 1) → S) × S) (s' : S) := (shN q.1 q.2, s')
private lemma tw_fc {S : Type*} {τ : ℕ} : ∀ r (q : (Fin (τ + 1) → S) × S) (ss : Fin r → S), shN
  (iterSh tsh r q ss).1 (iterSh tsh r q ss).2 = iterSh shN (r + 1) q.1 (Fin.cons q.2 ss)
  | 0, _, _ => rfl
  | r + 1, q, ss => (tw_fc r (tsh q (ss 0)) (ss ∘ Fin.succ)).trans <| by
      rw [show Fin.cons (ss 0) (ss ∘ Fin.succ) = ss from funext fun j ↦
        Fin.cases rfl (fun _ ↦ rfl) j]; rfl
section TraceWindowProps
variable {S A} [Fintype S] [Fintype A] [DecidableEq S] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
private abbrev twL (P : S → A → S → ℝ) (π : Matrix S A ℝ) {τ : ℕ} (z : TraceWindow S A τ) : ℝ := π
  (z.1 (Fin.last τ)) z.2.1 * P (z.1 (Fin.last τ)) z.2.1 z.2.2
private abbrev traceW (P : S → A → S → ℝ) (π : Matrix S A ℝ) (τ : ℕ) (z : TraceWindow S A τ) : ℝ :=
  (∏ i : Fin τ, pMat P π (z.1 i.castSucc) (z.1 i.succ)) * twL P π z
private lemma twSum {τ : ℕ} (y : TraceWindow S A τ) (g : TraceWindow S A τ → ℝ) : ∑ z,
    traceWindowMatrix P π τ y z * g z = ∑ a, ∑ s', π y.2.2 a * P y.2.2 a s' * g (shN y.1 y.2.2, a,
    s') := by
  simp only [traceWindowMatrix, of_apply, Fintype.sum_prod_type]; change ∑ q, ∑ a, ∑ s', (if
    q = shN y.1 y.2.2 then _ else 0) * g (q, a, s') = _; rw [sum_eq_single (shN y.1 y.2.2)] <;> simp
    +contextual
/-- The past-trace window transition matrix is row-stochastic. -/
theorem isStochasticMatrix_traceWindowMatrix (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix
    π) (τ : ℕ) : IsStochasticMatrix (traceWindowMatrix P π τ) :=
  ⟨fun _ _ ↦ by
    simp only [traceWindowMatrix, of_apply]
    split_ifs <;> [exact mul_nonneg (hπ.nonneg _ _) (hP.nonneg _ _ _); exact le_rfl], fun y ↦ by
      have h := twSum (P := P) (π := π) y (fun _ ↦ 1); simp only [mul_one] at h; rw [h]; simp_rw [←
        mul_sum, hP.sum_eq_one, mul_one]; exact hπ.row_sum _⟩
private lemma twPowAdd [DecidableEq A] (τ k : ℕ) (y z : TraceWindow S A τ) : ((traceWindowMatrix P π
    τ) ^ (k + (τ + 1))) y z = ((pMat P π) ^ k) y.2.2 (z.1 0) * traceW P π τ z := by
  refine wf_pow (P := P) (π := π) (fun u ↦ u.2.2) (fun u ↦ u.1 0) (fun u p ↦ (shN u.1 u.2.2, p))
    (traceW P π τ) (τ + 1) (fun _ _ ↦ rfl) twSum (fun u v ↦ ?_) k y z
  have hMv (w : TraceWindow S A τ) : traceWindowMatrix P π τ w v = if v.1 = shN w.1 w.2.2 then twL P
    π v else 0 := by
    dsimp only [traceWindowMatrix, of_apply]; change (if v.1 = shN w.1 w.2.2 then _ else 0) =
      _; split_ifs with h <;> [simp [twL, show w.2.2 = v.1 (Fin.last τ) by simpa [shN, Fin.last]
        using (congrFun h (Fin.last τ)).symm]; rfl]
  rw [pow_succ, Matrix.mul_apply]; simp_rw [hMv]; rw [wf_iter (PY := traceWindowMatrix P π τ) (K :=
    pMat P π) (nx := id) (fun w ↦ (w.1, w.2.2)) Prod.snd tsh (fun _ _ ↦ rfl) (fun w g ↦ by
      rw [twSum]; simp_rw [pMat, mdpPolicyTransitionMatrix_apply, sum_mul]; rw [sum_comm]; exact
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
    τ u (fun q ↦ if v.1 = shN q.1 q.2 then twL P π v else 0)]
  have heq (ss : Fin τ → S) : (v.1 = Fin.cons u.2.2 ss) ↔ (u.2.2 = v.1 0 ∧ ss = fun j ↦ v.1 j.succ)
    := ⟨fun h ↦ ⟨(congrFun h 0).symm, funext fun j ↦ (congrFun h j.succ).symm⟩, fun ⟨h0, hs⟩ ↦
    funext fun i ↦ Fin.cases h0.symm (fun j ↦ (congrFun hs j).symm) i⟩
  simp_rw [fun ss ↦ (tw_fc τ (u.1, u.2.2) ss).trans (shN_full _ _), heq]; by_cases h0 : u.2.2 =
    v.1 0 <;> [(simp only [h0, true_and, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
      one_mul, traceW]; exact congrArg (· * twL P π v) (prod_congr rfl fun i _ ↦ congrArg
        (pMat P π · (v.1 i.succ)) (by cases h : i.castSucc using Fin.cases <;> rfl))); simp [h0]]
private lemma twFact [DecidableEq A] (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (τ :
  ℕ) : WinF (pMat P π) (traceWindowMatrix P π τ) (fun u ↦ u.2.2) (fun u ↦ u.1 0) (traceW P π τ) (τ +
  1) := ⟨isStochasticMatrix_traceWindowMatrix hP hπ τ, twPowAdd τ, fun _ ↦ mul_nonneg (prod_nonneg
  fun _ _ ↦ (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ).nonneg _ _) (mul_nonneg (hπ.nonneg
  _ _) (hP.nonneg _ _ _)), fun s ↦ ⟨(fun _ ↦ s, (ne_act hπ s).some, s), rfl⟩⟩
/-- `traceWindowStationary P π κ τ` is stationary for `traceWindowMatrix P π τ`. -/
theorem isStationaryMeasure_traceWindowStationary {κ : S → ℝ} (hκ : IsStationaryMeasure
    (mdpPolicyTransitionMatrix P π) κ) (τ : ℕ) : IsStationaryMeasure (traceWindowMatrix P π τ)
    (traceWindowStationary P π κ τ) := by
  classical exact wf_stat (twPowAdd τ) hκ (fun z s ↦ (fun _ ↦ s, z.2.1, s)) fun _ _ ↦ rfl
/-- Uniqueness of the stationary distribution of `traceWindowMatrix P π τ`. -/
theorem eq_traceWindowStationary_of_isUnichain (hP : IsMDPTransitionKernel P) (hπ :
    IsStochasticMatrix π) (hU : (mdpPolicyTransitionMatrix P π).IsUnichain) (τ : ℕ) {μY :
    TraceWindow S A τ → ℝ} (hp : IsProbDist μY) (hs : IsStationaryMeasure (traceWindowMatrix P π τ)
    μY) : μY = traceWindowStationary P π hU.stationary τ := by
  classical exact wf_uniq (twFact hP hπ τ) hU hp hs
variable [DecidableEq A]
/-- Filtered Markov chain bridge for the truncated past-trace window process. -/
theorem isMarkovChain_trajTraceWindow {Ω : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {mΩ : MeasurableSpace Ω} (hP :
    IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) {𝒢 : Filtration ℕ mΩ} {S_ : ℕ → Ω → S} {A_
    : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π 𝒢 S_ A_ μ) (τ :
    ℕ) : IsMarkovChain (filtrationShift 𝒢 (τ + 1)) (fun m ω ↦ trajTraceWindow S_ A_ τ (m + τ) ω)
    (rowStochastic.toKernel (isStochasticMatrix_traceWindowMatrix hP hπ τ).toRowStochastic) μ := by
  have mS {j m} (h : j ≤ m) : Measurable[𝒢 m] (S_ j) := (hT.1 j).mono (𝒢.mono h) le_rfl; have mA {j
    m} (h : j + 1 ≤ m) : Measurable[𝒢 m] (A_ j) := (hT.2.1 j).mono (𝒢.mono h) le_rfl; refine wf_mc
    (isStochasticMatrix_traceWindowMatrix hP hπ τ) hT (fun y ↦ y.2.2) (fun y p ↦ (shN y.1 y.2.2, p))
    (fun m ↦ (((@measurable_pi_iff _ _ _ (filtrationShift 𝒢 (τ + 1) m) _ _).mpr fun _ ↦ mS
    (by omega)).prodMk ((mA (by omega)).prodMk (mS (by omega)))))
    (fun m ω ↦ Prod.ext (funext fun i ↦ by
        simp only [trajTraceWindow, shN]; split_ifs <;> exact congrArg (S_ · ω) (by omega))
      (Prod.ext (congrArg (A_ · ω) (by omega)) (congrArg (S_ · ω) (by omega))))
    (fun m ω ↦ congrArg (S_ · ω) (by omega)) twSum
variable [Nonempty S] [Nonempty A]
/-- Exact $(k + \tau + 1)$-step total-variation identity for the past-trace window chain. -/
theorem maxTvDist_traceWindowMatrix_add (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
  (κ : S → ℝ) (τ k : ℕ) : (traceWindowMatrix P π τ).maxTvDist (traceWindowStationary P π κ τ) (k + τ
  + 1) = (mdpPolicyTransitionMatrix P π).maxTvDist κ k := (Nat.add_assoc k τ 1).symm ▸
  wf_tv (twFact hP hπ τ) κ k
/-- Geometric TV decay for the past-trace window chain of $\mathrm{TD}(\lambda)$. -/
theorem exists_geometric_tv_mixing_traceWindow (hP : IsMDPTransitionKernel P) (hπ :
  IsStochasticMatrix π) {κ : S → ℝ} (hκ : IsProbDist κ) (τ : ℕ) {C σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ <
  1) (hmix : ∀ k : ℕ, (mdpPolicyTransitionMatrix P π).maxTvDist κ k ≤ C * σ ^ k) : ∀ k : ℕ,
  (traceWindowMatrix P π τ).maxTvDist (traceWindowStationary P π κ τ) k ≤ (max 1 C / σ ^ (τ + 1)) *
  σ ^ k := wf_mix (twFact hP hπ τ) hκ hσ₀ hσ₁ hmix
/-- Delayed mixing-time bound $t_\delta(\mathcal{M}_Y) \le t_\delta(\mathcal{M}_S) + \tau + 1$. -/
theorem mixingTime_traceWindowMatrix_le (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
  (κ : S → ℝ) (τ : ℕ) {δ : ℝ} (hreach : ∃ t : ℕ, (mdpPolicyTransitionMatrix P π).maxTvDist κ t ≤ δ)
  : (traceWindowMatrix P π τ).mixingTime (traceWindowStationary P π κ τ) δ ≤
  (mdpPolicyTransitionMatrix P π).mixingTime κ δ + τ + 1 := mixingTime_le_of_le
  ((maxTvDist_traceWindowMatrix_add hP hπ κ τ _).trans_le (maxTvDist_mixingTime_le hreach))
end TraceWindowProps
/-- `traceWindowStationary P π κ τ` is a probability distribution whenever `κ` is. -/
theorem isProbDist_traceWindowStationary {S A : Type*} [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) {κ : S → ℝ} (hκ :
    IsProbDist κ) (τ : ℕ) : IsProbDist (traceWindowStationary P π κ τ) := by
  classical exact wf_prob (twFact hP hπ τ) hκ
/-- Schur / Riesz–Thorin $\ell_p$-norm bound ($1 \le p < \infty$) for nonnegative $G$. -/
theorem nonneg_matrix_lp_norm_le {S : Type*} [Fintype S] {G : Matrix S S ℝ} (hG : ∀ i j, 0 ≤ G i j)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) (x : PiLp p (fun _ : S ↦ ℝ)) : ‖(WithLp.toLp p (G *ᵥ
    WithLp.ofLp x) : PiLp p (fun _ : S ↦ ℝ))‖ ≤ (G.maxColL1Norm ^ (1 / p.toReal) * G.maxRowL1Norm ^
    (1 - 1 / p.toReal)) * ‖x‖ := by
  let q := p.toReal; let R := G.maxRowL1Norm; let C := G.maxColL1Norm; let y := x.ofLp; have hR0 : 0
    ≤ R := G.maxRowL1Norm_nonneg; have hC0 : 0 ≤ C := G.maxColL1Norm_nonneg; have hq1 : (1 : ℝ) ≤ q
    := ENNReal.toReal_one ▸ ENNReal.toReal_mono hptop hp1; have hq0 : 0 < q := lt_of_lt_of_le
    zero_lt_one hq1; have hyn (j : S) : 0 ≤ ‖y j‖ ^ q := Real.rpow_nonneg (norm_nonneg _) q; have
    hr_eq (i : S) : ∑ j, G i j = G.rowL1Norm i := sum_congr rfl fun j _ ↦ (Real.norm_of_nonneg (hG i
    j)).symm; have hc_eq (j : S) : ∑ i, G i j = G.colL1Norm j := sum_congr rfl fun i _ ↦
    (Real.norm_of_nonneg (hG i j)).symm; have hpt (i : S) : ‖(G *ᵥ y) i‖ ^ q ≤ R ^ (q - 1) * ∑ j, G
    i j * ‖y j‖ ^ q := by
    let ri := G.rowL1Norm i; by_cases hri : ri = 0
    · have hz (j : S) := (sum_eq_zero_iff_of_nonneg fun k _ ↦ hG i k).mp (hr_eq i ▸ hri) j (mem_univ
        j); rw [show (G *ᵥ y) i = 0 by simp [mulVec, dotProduct, hz], norm_zero, Real.zero_rpow
        hq0.ne']; exact mul_nonneg (Real.rpow_nonneg hR0 _) (sum_nonneg fun j _ ↦ mul_nonneg (hG i
        j) (hyn j))
    · have hp : 0 < ri := lt_of_le_of_ne (G.rowL1Norm_nonneg i) (Ne.symm hri); have hj :=
        (convexOn_rpow hq1).map_sum_le (fun j _ ↦ div_nonneg (hG i j) hp.le)
        (by rw [← sum_div, hr_eq i, div_self hri]) (fun j _ ↦ norm_nonneg (y j)); simp only
        [smul_eq_mul, div_mul_eq_mul_div, ← sum_div] at hj; rw [Real.div_rpow (sum_nonneg fun j _ ↦
        mul_nonneg (hG i j) (norm_nonneg _)) hp.le, div_le_iff₀ (by positivity)] at hj; have hn :
        ‖(G *ᵥ y) i‖ ≤ ∑ j, G i j * ‖y j‖ := (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦
        (norm_mul _ _).trans (congrArg (· * ‖y j‖) (Real.norm_of_nonneg (hG i j)))); refine
        (Real.rpow_le_rpow (norm_nonneg _) hn hq0.le).trans (hj.trans ?_); rw [div_mul_eq_mul_div,
        mul_div_assoc, show ri ^ q / ri = ri ^ (q - 1) by rw [Real.rpow_sub hp, Real.rpow_one],
        mul_comm]; exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le
        (G.rowL1Norm_le_maxRowL1Norm i) (sub_nonneg.mpr hq1)) (sum_nonneg fun j _ ↦ mul_nonneg (hG i
        j) (hyn j))
  have hsp : ∑ i, ‖(G *ᵥ y) i‖ ^ q ≤ (C * R ^ (q - 1)) * ∑ j, ‖y j‖ ^ q := by
    refine (sum_le_sum fun i _ ↦ hpt i).trans ?_; rw [← mul_sum, sum_comm, show ∑ j, ∑ i, G i j * ‖y
      j‖ ^ q = ∑ j, G.colL1Norm j * ‖y j‖ ^ q from sum_congr rfl fun j _ ↦ (sum_mul univ (G · j)
      _).symm.trans (congrArg (· * _) (hc_eq j))]; exact (mul_le_mul_of_nonneg_left (sum_le_sum
      fun j _ ↦ mul_le_mul_of_nonneg_right (G.colL1Norm_le_maxColL1Norm j) (hyn j))
      (by positivity)).trans_eq (by rw [← mul_sum]; ring)
  rw [PiLp.norm_eq_sum hq0, PiLp.norm_eq_sum hq0]; refine (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦
    by positivity) hsp (by positivity)).trans_eq ?_; rw [Real.mul_rpow (by positivity) (sum_nonneg
    fun j _ ↦ hyn j), Real.mul_rpow hC0 (by positivity), ← Real.rpow_mul hR0]; congr 3; rw [sub_mul,
    one_mul, mul_one_div_cancel hq0.ne']
/-- Induced $\ell_\infty$-norm bound $\|G x\|_\infty \le \|G\|_\infty \|x\|_\infty$. -/
theorem nonneg_matrix_linfty_norm_le {S : Type*} [Fintype S] (G : Matrix S S ℝ) (x : PiLp ⊤ (fun _ :
    S ↦ ℝ)) : ‖(WithLp.toLp ⊤ (G *ᵥ WithLp.ofLp x) : PiLp ⊤ (fun _ : S ↦ ℝ))‖ ≤ G.maxRowL1Norm * ‖x‖
    := by simpa only [PiLp.norm_toLp, PiLp.norm_ofLp] using G.norm_mulVec_le_maxRowL1Norm_mul x.ofLp
/-- Uniform $\ell_p$-norm contraction bound for all $1 \le p \le \infty$. -/
theorem nonneg_matrix_lp_norm_le_of_le {S : Type*} [Fintype S] {G : Matrix S S ℝ} (hG : ∀ i j, 0 ≤ G
    i j) {β : ℝ} (hcol : G.maxColL1Norm ≤ β) (hrow : G.maxRowL1Norm ≤ β) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (x
    : PiLp p (fun _ : S ↦ ℝ)) : ‖(WithLp.toLp p (G *ᵥ WithLp.ofLp x) : PiLp p (fun _ : S ↦ ℝ))‖ ≤ β
    * ‖x‖ := by
  have : Fact (1 ≤ p) := ⟨hp1⟩; by_cases htop : p = ⊤
  · subst htop; exact (nonneg_matrix_linfty_norm_le G x).trans (mul_le_mul_of_nonneg_right hrow
      (norm_nonneg x))
  · have hβ : 0 ≤ β := G.maxColL1Norm_nonneg.trans hcol; let q := p.toReal
    have hq1 : 1 ≤ q := ENNReal.toReal_one ▸ ENNReal.toReal_mono htop hp1
    have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    refine (nonneg_matrix_lp_norm_le hG hp1 htop x).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg x))
    refine (mul_le_mul (Real.rpow_le_rpow G.maxColL1Norm_nonneg hcol (by positivity))
      (Real.rpow_le_rpow G.maxRowL1Norm_nonneg hrow (sub_nonneg.mpr (div_le_one_of_le₀ hq1 hq0.le)))
      (Real.rpow_nonneg G.maxRowL1Norm_nonneg _) (Real.rpow_nonneg hβ _)).trans_eq ?_
    rcases eq_or_lt_of_le hβ with rfl | h0 <;>
      [rw [Real.zero_rpow (one_div_pos.mpr hq0).ne', zero_mul];
       rw [← Real.rpow_add h0, add_sub_cancel, Real.rpow_one]]
/-- Indicator-sum Euclidean norm bound $\|x\|_2 \le \sum_{t=0}^k a_t$ for nonnegative $a_t$. -/
theorem indicator_sum_l2_le {S : Type*} [Fintype S] [DecidableEq S] (idx : ℕ → S) (a : ℕ → ℝ) (k :
    ℕ) (ha : ∀ t ≤ k, 0 ≤ a t) : ‖(WithLp.toLp 2 (fun s : S ↦ ∑ t ∈ range (k + 1), if idx t = s then
    a t else 0) : EuclideanSpace ℝ S)‖ ≤ ∑ t ∈ range (k + 1), a t := by
  let x : S → ℝ := fun s ↦ ∑ t ∈ range (k + 1), if idx t = s then a t else 0; have hx (s : S) : 0 ≤
    x s := sum_nonneg fun t ht ↦ ite_nonneg (ha t (Nat.lt_succ_iff.mp (mem_range.mp ht))) le_rfl;
    have hsx : ∑ s, x s = ∑ t ∈ range (k + 1), a t := (by dsimp [x]; rw [sum_comm]; simp); refine
    le_of_sq_le_sq ?_ (hsx ▸ sum_nonneg fun s _ ↦ hx s); rw [EuclideanSpace.norm_sq_eq]; simpa only
    [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, hsx] using sum_sq_le_sq_sum_of_nonneg (s := univ) (f
    := x) fun s _ ↦ hx s
end Papers.arxiv_2102_01567
