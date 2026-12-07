module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Nan Li, Robert A. E. Zidek,
   Ilya Kolmanovsky, "Continuous Optimization-Based Drift Counteraction Optimal Control: A
   Spacecraft Attitude Control Case Study", arXiv:2112.11611, https://arxiv.org/abs/2112.11611.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11611.Sensitivity

import Mathlib.Analysis.Convex.Star

/-!
# Theoretical Results: Equivalence of DCOC and the Continuous NLP Reformulation

Formalizes the main theorems of Section 3 (`main_v2.tex:213-300`) of Tang, Li,
Zidek, and Kolmanovsky (`arXiv:2112.11611v1`), building on `Papers.arxiv_2112_11611.Sensitivity`:

1. **Assumptions 1 and 2 (, `main_v2.tex:213-230`)**:
   Local $C^2$ strong second-order sufficient conditions (`IsKKTPoint`, `HasStrictComplementarity`,
   `HasLICQ`, `HasSSOSC`) at $\eta = \mathbf{0}$ for a continuous parametric minimizer selection
   `zParam θ η` of Problem (7) (`AssumptionSSC`), from which we **prove** the Büskens–Maurer
   sensitivity identity Eq. (9) (`hasDerivAt_phiCost_of_assumptionSSC`), paired with the uniform
   right-hand derivative bound $L > 0$ (`AssumptionSens`, Eq. (10)).
2. **Repaired Lemma 2 (`main_v2.tex:236-241`; see
   `README.md#formalization-notes`)**:
   - *Local exactness* (`lemma_equal_local_forward`, `lemma_equal_local_reverse`): For
     $\theta \ge L + 1$, under Assumptions 1 and 2, $z(\theta, \mathbf{0})$ is a strict local
     minimizer of Problem (8) and a local minimizer of Problem (6); conversely, every local
     minimizer of Problem (8) feasible for Problem (7)
     at $\eta = \mathbf{0}$ is a local minimizer of Problem (7) at $\eta = \mathbf{0}$.
   - *Global minimizer equivalence* (`lemma_equal_globalMinimizers`): Under Assumptions 1 and 2
     together with directional ray feasibility into $\Omega_{(8)}$ from $z(\theta, \mathbf{0})$
     (`ExactOcpRayFeasible`, automatic when $\Omega_{(8)}$ is convex), Problem (7) at
     $\eta = \mathbf{0}$ and Problem (8) share the exact same set of global minimizers for all
     $\theta \ge L + 1$.
3. **Repaired Lemma 3 (`main_v2.tex:257-267`) and Repaired Theorem 1
   (`main_v2.tex:271-276`)**: Under Assumptions 1 and 2 plus directional ray
   feasibility (counterexample without convexity/ray feasibility in `Counterexample.lean` and
   `README.md#formalization-notes`), Problems (6) and (8) share the same global minimizers
   (`lemma_absolute`), and
   every global minimizer $(u^*, \epsilon^*)$ of Problem (6) satisfies $\epsilon^*_k = 0$ for
   $k \le \kappa^*(x_0)$ and solves DCOC Problem (5) (`thm_main`, `thm_main_of_nlpRayFeasible`).
4. **Assumption 3 and Theorem 2 (`main_v2.tex:283-300`)**: Under directional convexity of the
feasible region $Z$ of Problem (6)
   toward a global minimizer $z^*$ (holding whenever $Z$ is star-shaped at $z^*$ or when $f_d$ is
   affine, $U$ is convex, and $H_k$ is convex), every local minimizer of Problem (6) is a global
   minimizer (`thm_convexity`) and, combined with Assumptions 1 and 2, solves the DCOC problem (5)
   (`nlpLocalMinimizer_dcocGlobalOptimizer_of_assumptions`).

## Main declarations

- `Papers.arxiv_2112_11611.AssumptionSSC`,
  `Papers.arxiv_2112_11611.hasDerivAt_phiCost_of_assumptionSSC`,
  `Papers.arxiv_2112_11611.AssumptionSens`.
- `Papers.arxiv_2112_11611.lemma_equal_local_forward`,
  `Papers.arxiv_2112_11611.lemma_equal_local_reverse`,
  `Papers.arxiv_2112_11611.ExactOcpRayFeasible`,
  `Papers.arxiv_2112_11611.NLPRayFeasible`,
  `Papers.arxiv_2112_11611.lemma_equal_globalMinimizers`,
  `Papers.arxiv_2112_11611.lemma_absolute`,
  `Papers.arxiv_2112_11611.thm_main`,
  `Papers.arxiv_2112_11611.thm_main_of_nlpRayFeasible`.
- `Papers.arxiv_2112_11611.AssumptionConvex`,
  `Papers.arxiv_2112_11611.assumptionConvex_of_starConvex`,
  `Papers.arxiv_2112_11611.assumptionConvex_of_convex`,
  `Papers.arxiv_2112_11611.convex_nlpFeasibleSet_of_affine_convex`,
  `Papers.arxiv_2112_11611.convex_exactOcpFeasibleSet_of_affine_convex`,
  `Papers.arxiv_2112_11611.thm_convexity`,
  `Papers.arxiv_2112_11611.nlpLocalMinimizer_dcocGlobalOptimizer_of_assumptions`.
-/

public section

open Set Filter Optimization
open scoped Topology BigOperators

namespace Papers.arxiv_2112_11611

variable {n_x n_u N : ℕ} {n_h : ℕ → ℕ}

/-! ### 1. Assumptions 1 and 2 and Derived Sensitivity Equation (9) -/

/-- **Assumption 1 (`main_v2.tex:213-222`)**:
For each $\theta > 1$, `(P θ).combine hPen Empty.elim` represents the equality-constrained
Problem (7) at $\eta = \mathbf{0}$ (with `(P θ).obj = eqconsCost κ θ` and
`(P θ).feasibleSet = exactOcpFeasibleSet`), the pair
$(z(\theta, \mathbf{0}), (\mu(\theta), \lambda_{\mathrm{ineq}}(\theta)))$ satisfies the $C^2$
strong second-order sufficient conditions (`IsKKTPoint`, `HasStrictComplementarity`, `HasLICQ`,
`HasSSOSC`), and $\eta \mapsto z(\theta, \eta)$ is a continuous selection of local minimizers of
Problem (7) near $\eta = \mathbf{0}$. The Büskens–Maurer sensitivity equation (Eq. (9)) is derived
from these hypotheses in `hasDerivAt_phiCost_of_assumptionSSC`. -/
def AssumptionSSC {ιEqH ιIneqH : Type*} [Fintype ιEqH] [Fintype ιIneqH]
    (N : ℕ) {κ : ℕ} (hκ : κ ≤ N)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (P : ℝ → NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH)
    (zParam : ℝ → (Fin (κ + 1) → ℝ) → NLPDecision n_u N)
    (μParam : ℝ → ιEqH ⊕ Fin (κ + 1) → ℝ)
    (lamIneqParam : ℝ → ιIneqH ⊕ Empty → ℝ) : Prop :=
  let hPen : Fin (κ + 1) → NLPDecision n_u N → ℝ :=
    fun k w ↦ w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩
  ∀ θ > 1,
    (P θ).obj = eqconsCost κ θ ∧
    (P θ).feasibleSet = exactOcpFeasibleSet N f_d U H h M x₀ κ ∧
    let Q := (P θ).combine hPen Empty.elim
    ContDiffAt ℝ 2 Q.obj (zParam θ 0) ∧
    (∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (zParam θ 0)) ∧
    (∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (zParam θ 0)) ∧
    Q.IsKKTPoint (zParam θ 0) (μParam θ) (lamIneqParam θ) ∧
    Q.HasStrictComplementarity (zParam θ 0) (lamIneqParam θ) ∧
    Q.HasLICQ (zParam θ 0) ∧
    Q.HasSSOSC (zParam θ 0) (μParam θ) (lamIneqParam θ) ∧
    ContinuousAt (zParam θ) 0 ∧
    (∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ),
      IsEqconsLocalMinimizer f_d U H h M θ x₀ κ η (zParam θ η))

theorem assumptionSSC_def {ιEqH ιIneqH : Type*} [Fintype ιEqH] [Fintype ιIneqH]
    (N : ℕ) {κ : ℕ} (hκ : κ ≤ N)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (P : ℝ → NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH)
    (zParam : ℝ → (Fin (κ + 1) → ℝ) → NLPDecision n_u N)
    (μParam : ℝ → ιEqH ⊕ Fin (κ + 1) → ℝ)
    (lamIneqParam : ℝ → ιIneqH ⊕ Empty → ℝ) :
    AssumptionSSC N hκ f_d U H h M x₀ P zParam μParam lamIneqParam =
      let hPen : Fin (κ + 1) → NLPDecision n_u N → ℝ :=
        fun k w ↦ w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩
      ∀ θ > 1,
        (P θ).obj = eqconsCost κ θ ∧
        (P θ).feasibleSet = exactOcpFeasibleSet N f_d U H h M x₀ κ ∧
        let Q := (P θ).combine hPen Empty.elim
        ContDiffAt ℝ 2 Q.obj (zParam θ 0) ∧
        (∀ i, ContDiffAt ℝ 2 (Q.eqCon i) (zParam θ 0)) ∧
        (∀ j, ContDiffAt ℝ 2 (Q.ineqCon j) (zParam θ 0)) ∧
        Q.IsKKTPoint (zParam θ 0) (μParam θ) (lamIneqParam θ) ∧
        Q.HasStrictComplementarity (zParam θ 0) (lamIneqParam θ) ∧
        Q.HasLICQ (zParam θ 0) ∧
        Q.HasSSOSC (zParam θ 0) (μParam θ) (lamIneqParam θ) ∧
        ContinuousAt (zParam θ) 0 ∧
        (∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ),
          IsEqconsLocalMinimizer f_d U H h M θ x₀ κ η (zParam θ η)) := by rfl

/-- **Assumption 2 (Eq. (10) , `main_v2.tex:224-230`)**:
There exists $L > 0$ such that for all $\theta > 1$, all post-exit indices
$i = \kappa + 1, \dots, N$, and all pre-exit indices $k = 0, 1, \dots, \kappa$, the right-hand
sensitivity derivative
$\lim_{\eta_k \to 0^+} \frac{\epsilon_i(\eta^{(k)}) - \epsilon_i(\mathbf{0})}{\eta_k - 0}$ exists
and has magnitude at most $L$. -/
def AssumptionSens (N κ : ℕ)
    (zParam : ℝ → (Fin (κ + 1) → ℝ) → NLPDecision n_u N) (L : ℝ) : Prop :=
  0 < L ∧
  ∀ θ > 1, ∀ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
    ∀ k : Fin (κ + 1), ∃ d : ℝ,
      HasDerivWithinAt (fun s : ℝ ↦ (zParam θ (etaCoord k s)).2 i) d (Set.Ioi 0) 0 ∧
      |d| ≤ L

theorem assumptionSens_def (N κ : ℕ)
    (zParam : ℝ → (Fin (κ + 1) → ℝ) → NLPDecision n_u N) (L : ℝ) :
    AssumptionSens N κ zParam L =
      (0 < L ∧
        ∀ θ > 1, ∀ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
          ∀ k : Fin (κ + 1), ∃ d : ℝ,
            HasDerivWithinAt (fun s : ℝ ↦ (zParam θ (etaCoord k s)).2 i) d (Set.Ioi 0) 0 ∧
            |d| ≤ L) := by rfl

/-- Derived Sensitivity Equation (9) (`main_v2.tex:218-222`):
under `AssumptionSSC`, for every $\theta > 1$ and every pre-exit index $k = 0, \dots, \kappa$,
the directional derivative of $\phi(\epsilon(\eta^{(k)}(s)))$ at $s = 0$ equals
$\mu_k(\theta) = -\lambda_k(\mathbf{0})$. -/
theorem hasDerivAt_phiCost_of_assumptionSSC {ιEqH ιIneqH : Type*}
    [Fintype ιEqH] [Fintype ιIneqH] {κ : ℕ} (hκ : κ ≤ N)
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M θ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {P : ℝ → NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH}
    {zParam : ℝ → (Fin (κ + 1) → ℝ) → NLPDecision n_u N}
    {μParam : ℝ → ιEqH ⊕ Fin (κ + 1) → ℝ}
    {lamIneqParam : ℝ → ιIneqH ⊕ Empty → ℝ}
    (hSSC : AssumptionSSC N hκ f_d U H h M x₀ P zParam μParam lamIneqParam)
    (hθ : 1 < θ) (k : Fin (κ + 1)) :
    HasDerivAt (fun s : ℝ ↦ phiCost κ θ (zParam θ (etaCoord k s)).2)
      (μParam θ (Sum.inr k)) 0 := by
  rcases hSSC θ hθ with
    ⟨hPobj, hPfeas, hObjC2, hEqC2, hIneqC2, hkkt, hstrict, hlicq, hssosc, hcont, hloc⟩
  have hz_loc : ∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ),
      let Qη := (P θ).combine (fun m : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(m : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ m.2) hκ)⟩ - η m)
        Empty.elim
      Qη.IsFeasible (zParam θ η) ∧ IsLocalMinOn Qη.obj Qη.feasibleSet (zParam θ η) := by
    filter_upwards [hloc] with η hη
    let Qη := (P θ).combine (fun m : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
      w.2 ⟨(m : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ m.2) hκ)⟩ - η m)
      Empty.elim
    have hfeas_eq : Qη.feasibleSet = eqconsFeasibleSet N f_d U H h M x₀ κ η := by
      ext w
      rw [Qη.mem_feasibleSet_iff, Qη.isFeasible_iff, mem_eqconsFeasibleSet_iff,
        isEqconsFeasible_iff]
      have hPmem : w ∈ (P θ).feasibleSet ↔ IsExactOcpFeasible f_d U H h M x₀ κ w := by
        rw [hPfeas, mem_exactOcpFeasibleSet_iff]
      rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff] at hPmem
      constructor
      · rintro ⟨heq, hineq⟩
        have hwP : IsExactOcpFeasible f_d U H h M x₀ κ w :=
          hPmem.1 ⟨fun i ↦ heq (Sum.inl i), fun j ↦ hineq (Sum.inl j)⟩
        rw [isExactOcpFeasible_iff] at hwP
        refine ⟨hwP.1, hwP.2.1, hwP.2.2, fun m hm ↦ ?_⟩
        have h0 := heq (Sum.inr ⟨(m : ℕ), Nat.lt_succ_of_le hm⟩)
        exact sub_eq_zero.1 h0
      · rintro ⟨hu, hmono, hH, hηeq⟩
        have hwP : (∀ i, (P θ).eqCon i w = 0) ∧ ∀ j, 0 ≤ (P θ).ineqCon j w :=
          hPmem.2 ((isExactOcpFeasible_iff f_d U H h M x₀ κ w).2 ⟨hu, hmono, hH⟩)
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · cases i with
          | inl iH => exact hwP.1 iH
          | inr m =>
              change w.2 ⟨(m : ℕ), _⟩ - η m = 0
              exact sub_eq_zero.2 (hηeq ⟨(m : ℕ), _⟩ (Nat.le_of_lt_succ m.2))
        · cases j with
          | inl jH => exact hwP.2 jH
          | inr jE => exact jE.elim
    rw [isEqconsLocalMinimizer_iff] at hη
    refine ⟨(Qη.mem_feasibleSet_iff).1 (hfeas_eq.symm ▸ hη.1), ?_⟩
    have hobj_eq : Qη.obj = eqconsCost κ θ := hPobj
    rw [hobj_eq, hfeas_eq]
    exact hη.2
  exact hasDerivAt_phiCost_etaCoord_of_ssosc_kkt hκ (P θ) hPobj
    hObjC2 hEqC2 hIneqC2 hkkt hstrict hlicq hssosc rfl hcont hz_loc k

/-- Auxiliary feasibility extraction from `AssumptionSSC`: `zParam θ 0` is feasible for Problem (7)
at $\eta = \mathbf{0}$ (and hence also for Problem (6) and Problem (8)). -/
theorem isEqconsFeasible_zero_of_assumptionSSC {ιEqH ιIneqH : Type*}
    [Fintype ιEqH] [Fintype ιIneqH] {κ : ℕ} (hκ : κ ≤ N)
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M θ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {P : ℝ → NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH}
    {zParam : ℝ → (Fin (κ + 1) → ℝ) → NLPDecision n_u N}
    {μParam : ℝ → ιEqH ⊕ Fin (κ + 1) → ℝ}
    {lamIneqParam : ℝ → ιIneqH ⊕ Empty → ℝ}
    (hSSC : AssumptionSSC N hκ f_d U H h M x₀ P zParam μParam lamIneqParam)
    (hθ : 1 < θ) :
    IsEqconsFeasible f_d U H h M x₀ κ 0 (zParam θ 0) := by
  rcases hSSC θ hθ with ⟨_, hPfeas, _, _, _, hkkt, _, _, _, _, _⟩
  have hzP : zParam θ 0 ∈ (P θ).feasibleSet :=
    ⟨fun i ↦ hkkt.1.1 (Sum.inl i), fun j ↦ hkkt.1.2 (Sum.inl j)⟩
  rw [hPfeas, mem_exactOcpFeasibleSet_iff, isExactOcpFeasible_iff] at hzP
  rw [isEqconsFeasible_iff]
  refine ⟨hzP.1, hzP.2.1, hzP.2.2, fun k hk ↦ ?_⟩
  have hpen := hkkt.1.1 (Sum.inr ⟨(k : ℕ), Nat.lt_succ_of_le hk⟩)
  simpa using hpen

/-! ### 2. Repaired Lemma 2, Lemma 3, and Theorem 1 -/

/-- **Repaired Lemma 2 — Local Forward Exactness (`main_v2.tex:236-241`; see
`README.md#formalization-notes`)**: Under Assumptions 1 and 2, for $\theta_0 = L + 1 > 1$ and every
$\theta \ge \theta_0$, the equality-constraint multipliers satisfy $|\mu_k(\theta)| < \theta^{N-k}$
for all $k = 0, \dots, \kappa$, and $z(\theta, \mathbf{0})$ is a strict local minimizer (and hence
a local minimizer) of Problem (8) and Problem (6). -/
theorem lemma_equal_local_forward {ιEqH ιIneqH : Type*}
    [Fintype ιEqH] [Fintype ιIneqH] {κ : ℕ} (hκ : κ ≤ N)
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {P : ℝ → NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH}
    {zParam : ℝ → (Fin (κ + 1) → ℝ) → NLPDecision n_u N}
    {μParam : ℝ → ιEqH ⊕ Fin (κ + 1) → ℝ}
    {lamIneqParam : ℝ → ιIneqH ⊕ Empty → ℝ}
    {L : ℝ}
    (hSSC : AssumptionSSC N hκ f_d U H h M x₀ P zParam μParam lamIneqParam)
    (hSens : AssumptionSens N κ zParam L) :
    ∃ θ₀ > 1, ∀ θ ≥ θ₀,
      (∀ k : Fin (κ + 1), |μParam θ (Sum.inr k)| < θ ^ (N - (k : ℕ))) ∧
      Optimization.IsStrictLocalMinOn (exactOcpCost κ θ)
        (exactOcpFeasibleSet N f_d U H h M x₀ κ) (zParam θ 0) ∧
      IsExactOcpLocalMinimizer f_d U H h M θ x₀ κ (zParam θ 0) ∧
      IsNLPLocalMinimizer f_d U H h M θ x₀ (zParam θ 0) := by
  have hL : 0 < L := hSens.1
  refine ⟨L + 1, by linarith, fun θ hθ ↦ ?_⟩
  have hθ1 : 1 < θ := by linarith
  rcases hSSC θ hθ1 with
    ⟨hPobj, hPfeas, hObjC2, hEqC2, hIneqC2, hkkt, hstrict, hlicq, hssosc, _, _⟩
  have hμ : ∀ k : Fin (κ + 1), |μParam θ (Sum.inr k)| < θ ^ (N - (k : ℕ)) := by
    intro k
    have hsens :=
      (hasDerivAt_phiCost_of_assumptionSSC hκ hSSC hθ1 k).hasDerivWithinAt (s := Set.Ioi 0)
    have hchoice : ∀ i : Fin (N + 1),
        ∃ d : ℝ, i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)) →
          HasDerivWithinAt (fun s : ℝ ↦ (zParam θ (etaCoord k s)).2 i) d (Set.Ioi 0) 0 ∧
          |d| ≤ L := by
      intro i
      by_cases hi : i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ))
      · obtain ⟨d, hd, hle⟩ := hSens.2 θ hθ1 i hi k
        exact ⟨d, fun _ ↦ ⟨hd, hle⟩⟩
      · exact ⟨0, fun hbad ↦ absurd hbad hi⟩
    choose d hd using hchoice
    exact abs_lagrangeMultiplier_lt_pow hκ hL hθ (zParam θ) (fun j ↦ μParam θ (Sum.inr j))
      k d hsens (fun i hi ↦ hd i hi)
  have hstrict8 : Optimization.IsStrictLocalMinOn (exactOcpCost κ θ)
      (exactOcpFeasibleSet N f_d U H h M x₀ κ) (zParam θ 0) := by
    rw [← hPfeas]
    exact isStrictLocalMinOn_exactOcpCost_of_ssosc_kkt hκ (P θ) hPobj
      hObjC2 hEqC2 hIneqC2 hkkt hstrict hlicq hssosc hμ
  have hloc8 : IsExactOcpLocalMinimizer f_d U H h M θ x₀ κ (zParam θ 0) :=
    (isExactOcpLocalMinimizer_iff f_d U H h M θ x₀ κ (zParam θ 0)).2
      ⟨hstrict8.mem, hstrict8.isLocalMinOn⟩
  have hz7 : IsEqconsFeasible f_d U H h M x₀ κ 0 (zParam θ 0) :=
    isEqconsFeasible_zero_of_assumptionSSC hκ hSSC hθ1
  have hz7_mem : zParam θ 0 ∈ eqconsFeasibleSet N f_d U H h M x₀ κ 0 :=
    (mem_eqconsFeasibleSet_iff f_d U H h M x₀ κ 0 _).2 hz7
  have hz6 : zParam θ 0 ∈ nlpFeasibleSet N f_d U H h M x₀ :=
    eqconsFeasibleSet_zero_subset_nlpFeasibleSet N f_d U H h M x₀ hκ hz7_mem
  have hloc6 : IsNLPLocalMinimizer f_d U H h M θ x₀ (zParam θ 0) := by
    rw [isNLPLocalMinimizer_iff]
    refine ⟨hz6, ?_⟩
    have hmin8 := hstrict8.isLocalMinOn
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin8 ⊢
    filter_upwards [hmin8] with w hw hw6
    have hw8 : w ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ :=
      nlpFeasibleSet_subset_exactOcpFeasibleSet N f_d U H h M x₀ κ hw6
    have hw6_feas : IsNLPFeasible f_d U H h M x₀ w := by rwa [mem_nlpFeasibleSet_iff] at hw6
    have hz6_feas : IsNLPFeasible f_d U H h M x₀ (zParam θ 0) := by
      rwa [mem_nlpFeasibleSet_iff] at hz6
    rw [nlpCost_eq_exactOcpCost_of_isNLPFeasible hz6_feas κ θ,
      nlpCost_eq_exactOcpCost_of_isNLPFeasible hw6_feas κ θ]
    exact hw hw8
  exact ⟨hμ, hstrict8, hloc8, hloc6⟩

/-- **Repaired Lemma 2 — Local Reverse Exactness on Feasible Points (`main_v2.tex:236-241`; see
`README.md#formalization-notes`)**: Every local minimizer of Problem (8)
that is feasible
for Problem (7) at $\eta = \mathbf{0}$ (i.e., satisfies $\epsilon_k = 0$ for all $k \le \kappa$)
is a local minimizer of Problem (7) at $\eta = \mathbf{0}$. -/
theorem lemma_equal_local_reverse {κ : ℕ}
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M θ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {z : NLPDecision n_u N}
    (hz8 : IsExactOcpLocalMinimizer f_d U H h M θ x₀ κ z)
    (hz7 : IsEqconsFeasible f_d U H h M x₀ κ 0 z) :
    IsEqconsLocalMinimizer f_d U H h M θ x₀ κ 0 z := by
  rw [isExactOcpLocalMinimizer_iff] at hz8
  rw [isEqconsLocalMinimizer_iff]
  refine ⟨(mem_eqconsFeasibleSet_iff f_d U H h M x₀ κ 0 _).2 hz7, ?_⟩
  have hmin8 := hz8.2
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin8 ⊢
  filter_upwards [hmin8] with w hw hw7
  have hw8 : w ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ :=
    eqconsFeasibleSet_subset_exactOcpFeasibleSet N f_d U H h M x₀ κ 0 hw7
  have hw7_feas : IsEqconsFeasible f_d U H h M x₀ κ 0 w := by
    rwa [mem_eqconsFeasibleSet_iff] at hw7
  have h1 : exactOcpCost κ θ z ≤ exactOcpCost κ θ w := hw hw8
  rw [exactOcpCost_eq_eqconsCost_of_isEqconsFeasible_zero hz7 θ,
    exactOcpCost_eq_eqconsCost_of_isEqconsFeasible_zero hw7_feas θ] at h1
  exact h1

/-- Directional ray feasibility into the feasible set $\Omega_{(8)}$ of Problem (8) from a base
point $z_0$: for every $z \in \Omega_{(8)}$, there exists $r_0 > 0$ such that
$z_0 + r(z - z_0) \in \Omega_{(8)}$ for all $r \in [0, r_0]$. Holds automatically when
$\Omega_{(8)}$ is star-shaped at $z_0$ or convex (e.g., affine $f_d$, convex $U$, convex $H_k$). -/
def ExactOcpRayFeasible (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (z₀ : NLPDecision n_u N) : Prop :=
  ∀ z ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ,
    ∃ r₀ > 0, ∀ r ∈ Set.Icc (0 : ℝ) r₀,
      z₀ + r • (z - z₀) ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ

theorem exactOcpRayFeasible_def (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (z₀ : NLPDecision n_u N) :
    ExactOcpRayFeasible N f_d U H h M x₀ κ z₀ =
      (∀ z ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ,
        ∃ r₀ > 0, ∀ r ∈ Set.Icc (0 : ℝ) r₀,
          z₀ + r • (z - z₀) ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ) := by rfl

theorem exactOcpRayFeasible_of_starConvex
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {κ : ℕ} {z₀ : NLPDecision n_u N}
    (hstar : StarConvex ℝ z₀ (exactOcpFeasibleSet N f_d U H h M x₀ κ)) :
    ExactOcpRayFeasible N f_d U H h M x₀ κ z₀ := by
  intro z hz
  refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
  have hcomb : z₀ + r • (z - z₀) = (1 - r) • z₀ + r • z := by
    ext <;> simp [sub_smul, smul_sub] <;> ring
  rw [hcomb]
  exact hstar hz (sub_nonneg.2 hr.2) hr.1 (by ring)

theorem exactOcpRayFeasible_of_convex
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {κ : ℕ} {z₀ : NLPDecision n_u N}
    (hz₀ : z₀ ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ)
    (hconv : Convex ℝ (exactOcpFeasibleSet N f_d U H h M x₀ κ)) :
    ExactOcpRayFeasible N f_d U H h M x₀ κ z₀ :=
  exactOcpRayFeasible_of_starConvex (hconv.starConvex hz₀)

/-- If $f_d$ is affine, $U$ is convex, and every component of $H_k$ is convex, then the feasible
region $\Omega_{(8)}$ of Problem (8) is convex. -/
theorem convex_exactOcpFeasibleSet_of_affine_convex
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    (hf : ∀ x₁ x₂ u₁ u₂ (a b : ℝ), a + b = 1 →
      f_d (a • x₁ + b • x₂) (a • u₁ + b • u₂) = a • f_d x₁ u₁ + b • f_d x₂ u₂)
    {U : Set (EuclideanSpace ℝ (Fin n_u))} (hU : Convex ℝ U)
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    (hH : ∀ k (j : Fin (n_h k)), ConvexOn ℝ Set.univ (fun x ↦ H k x j))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) :
    Convex ℝ (exactOcpFeasibleSet N f_d U H h M x₀ κ) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_exactOcpFeasibleSet_iff, isExactOcpFeasible_iff, isAdmissibleControl_iff] at hz₁ hz₂ ⊢
  have htraj : ∀ k : ℕ,
      stateTrajectory f_d x₀ (a • z₁.1 + b • z₂.1) k =
        a • stateTrajectory f_d x₀ z₁.1 k + b • stateTrajectory f_d x₀ z₂.1 k := by
    intro k
    induction k with
    | zero =>
        simp only [stateTrajectory_zero]
        rw [← add_smul, hab, one_smul]
    | succ k ih =>
        by_cases hk : k < N
        · simp only [stateTrajectory_succ_of_lt _ _ _ hk, Pi.add_apply, Pi.smul_apply]
          rw [ih, hf _ _ _ _ a b hab]
        · simp only [stateTrajectory_succ, hk, ↓reduceDIte, ih]
  refine ⟨fun k ↦ hU (hz₁.1 k) (hz₂.1 k) ha hb hab,
    fun k₁ k₂ hk₁ hk₁₂ ↦ add_le_add (mul_le_mul_of_nonneg_left (hz₁.2.1 k₁ k₂ hk₁ hk₁₂) ha)
      (mul_le_mul_of_nonneg_left (hz₂.2.1 k₁ k₂ hk₁ hk₁₂) hb),
    fun k j ↦ ?_⟩
  change H k (stateTrajectory f_d x₀ (a • z₁.1 + b • z₂.1) k) j ≤
    h k j + M * (a * z₁.2 k + b * z₂.2 k)
  rw [htraj k]
  have hconv_j := (hH k j).2
    (Set.mem_univ (stateTrajectory f_d x₀ z₁.1 k))
    (Set.mem_univ (stateTrajectory f_d x₀ z₂.1 k)) ha hb hab
  simp only [smul_eq_mul] at hconv_j
  have h1 := hz₁.2.2 k j
  have h2 := hz₂.2.2 k j
  have hcomb : a * (h k j + M * z₁.2 k) + b * (h k j + M * z₂.2 k) =
      (a + b) * h k j + M * (a * z₁.2 k + b * z₂.2 k) := by ring
  have hle1 := mul_le_mul_of_nonneg_left h1 ha
  have hle2 := mul_le_mul_of_nonneg_left h2 hb
  rw [hab, one_mul] at hcomb
  linarith

/-- Directional ray feasibility into the feasible set $\Omega_{(6)}$ of Problem (6) from a base
point $z_0$: holds automatically when $\Omega_{(6)}$ is star-shaped at $z_0$ or convex (e.g.,
affine $f_d$, convex $U$, convex $H_k$). -/
def NLPRayFeasible (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (z₀ : NLPDecision n_u N) : Prop :=
  ∀ z ∈ nlpFeasibleSet N f_d U H h M x₀,
    ∃ r₀ > 0, ∀ r ∈ Set.Icc (0 : ℝ) r₀,
      z₀ + r • (z - z₀) ∈ nlpFeasibleSet N f_d U H h M x₀

theorem nlpRayFeasible_def (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (z₀ : NLPDecision n_u N) :
    NLPRayFeasible N f_d U H h M x₀ z₀ =
      (∀ z ∈ nlpFeasibleSet N f_d U H h M x₀,
        ∃ r₀ > 0, ∀ r ∈ Set.Icc (0 : ℝ) r₀,
          z₀ + r • (z - z₀) ∈ nlpFeasibleSet N f_d U H h M x₀) := by rfl

theorem nlpRayFeasible_of_convex
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {z₀ : NLPDecision n_u N}
    (hz₀ : z₀ ∈ nlpFeasibleSet N f_d U H h M x₀)
    (hconv : Convex ℝ (nlpFeasibleSet N f_d U H h M x₀)) :
    NLPRayFeasible N f_d U H h M x₀ z₀ := by
  intro z hz
  refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
  have hcomb : z₀ + r • (z - z₀) = (1 - r) • z₀ + r • z := by
    ext <;> simp [sub_smul, smul_sub] <;> ring
  rw [hcomb]
  exact hconv hz₀ hz (sub_nonneg.2 hr.2) hr.1 (by ring)

/-- **Repaired Lemma 2 — Global Minimizers (`main_v2.tex:236-241`; see
`README.md#formalization-notes`)**: Under Assumptions 1 and 2 together with directional ray
feasibility into
$\Omega_{(8)}$ from $z(\theta, \mathbf{0})$ (e.g., convex $\Omega_{(8)}$), for
$\theta_0 = L + 1 > 1$ and every $\theta \ge \theta_0$, $z(\theta, \mathbf{0})$ is the unique
global minimizer of both Problem (7) at $\eta = \mathbf{0}$ and Problem (8); in particular, the
two problems share the exact same set of global minimizers. -/
theorem lemma_equal_globalMinimizers {ιEqH ιIneqH : Type*}
    [Fintype ιEqH] [Fintype ιIneqH] {κ : ℕ} (hκ : κ ≤ N)
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {P : ℝ → NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH}
    {zParam : ℝ → (Fin (κ + 1) → ℝ) → NLPDecision n_u N}
    {μParam : ℝ → ιEqH ⊕ Fin (κ + 1) → ℝ}
    {lamIneqParam : ℝ → ιIneqH ⊕ Empty → ℝ}
    {L : ℝ}
    (hSSC : AssumptionSSC N hκ f_d U H h M x₀ P zParam μParam lamIneqParam)
    (hSens : AssumptionSens N κ zParam L)
    (hray : ∀ θ > 1, ExactOcpRayFeasible N f_d U H h M x₀ κ (zParam θ 0)) :
    ∃ θ₀ > 1, ∀ θ ≥ θ₀,
      {z : NLPDecision n_u N | IsEqconsGlobalMinimizer f_d U H h M θ x₀ κ 0 z} =
        {z : NLPDecision n_u N | IsExactOcpGlobalMinimizer f_d U H h M θ x₀ κ z} ∧
      {z : NLPDecision n_u N | IsExactOcpGlobalMinimizer f_d U H h M θ x₀ κ z} =
        {zParam θ 0} := by
  obtain ⟨θ₀, hθ₀, hloc⟩ := lemma_equal_local_forward hκ hSSC hSens
  refine ⟨θ₀, hθ₀, fun θ hθ ↦ ?_⟩
  have hθ1 : 1 < θ := lt_of_lt_of_le hθ₀ hθ
  have hθ0 : 0 ≤ θ := by linarith
  rcases hloc θ hθ with ⟨_, hstrict8, _, _⟩
  have hz7_feas : IsEqconsFeasible f_d U H h M x₀ κ 0 (zParam θ 0) :=
    isEqconsFeasible_zero_of_assumptionSSC hκ hSSC hθ1
  have hz7_mem : zParam θ 0 ∈ eqconsFeasibleSet N f_d U H h M x₀ κ 0 :=
    (mem_eqconsFeasibleSet_iff f_d U H h M x₀ κ 0 _).2 hz7_feas
  have hz8_strict_glob : ∀ z ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ,
      z ≠ zParam θ 0 → exactOcpCost κ θ (zParam θ 0) < exactOcpCost κ θ z := by
    intro z hz hne
    rcases hray θ hθ1 z hz with ⟨r₀, hr₀, hseg⟩
    rw [Optimization.isStrictLocalMinOn_iff] at hstrict8
    have hcont : Continuous (fun r : ℝ ↦ zParam θ 0 + r • (z - zParam θ 0)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Tendsto (fun r : ℝ ↦ zParam θ 0 + r • (z - zParam θ 0))
        (𝓝 0) (𝓝 (zParam θ 0)) := by
      have h1 := hcont.tendsto 0
      rwa [zero_smul, add_zero] at h1
    have hray_ev := htend.eventually hstrict8.2
    rw [Metric.eventually_nhds_iff] at hray_ev
    rcases hray_ev with ⟨δ, hδ, hball⟩
    let r₁ := min (min r₀ 1) (δ / 2)
    have hr₁_pos : 0 < r₁ := lt_min (lt_min hr₀ zero_lt_one) (half_pos hδ)
    have hr₁_le_r0 : r₁ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hr₁_le1 : r₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hr₁_dist : dist r₁ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr₁_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    have hfeas_r₁ : zParam θ 0 + r₁ • (z - zParam θ 0) ∈
        exactOcpFeasibleSet N f_d U H h M x₀ κ :=
      hseg r₁ ⟨le_of_lt hr₁_pos, hr₁_le_r0⟩
    have hne_r₁ : zParam θ 0 + r₁ • (z - zParam θ 0) ≠ zParam θ 0 := by
      intro heq
      have hsmul0 : r₁ • (z - zParam θ 0) = 0 := by
        simpa using congr_arg (fun w ↦ w - zParam θ 0) heq
      rcases smul_eq_zero.1 hsmul0 with hr0' | hsub0
      · exact (ne_of_gt hr₁_pos) hr0'
      · exact hne (sub_eq_zero.1 hsub0)
    have hlt_r₁ : exactOcpCost κ θ (zParam θ 0) <
        exactOcpCost κ θ (zParam θ 0 + r₁ • (z - zParam θ 0)) :=
      hball hr₁_dist hfeas_r₁ hne_r₁
    have hconv_r₁ := exactOcpCost_affine_combination_le (κ := κ) hθ0
      (le_of_lt hr₁_pos) hr₁_le1 (zParam θ 0) z
    nlinarith
  have h8_eq : {z : NLPDecision n_u N | IsExactOcpGlobalMinimizer f_d U H h M θ x₀ κ z} =
      {zParam θ 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isExactOcpGlobalMinimizer_iff]
    constructor
    · rintro ⟨hz_feas, hz_min⟩
      by_contra hne
      have hlt := hz8_strict_glob z hz_feas hne
      have hle : exactOcpCost κ θ z ≤ exactOcpCost κ θ (zParam θ 0) := hz_min hstrict8.mem
      linarith
    · rintro rfl
      refine ⟨hstrict8.mem, fun w hw ↦ ?_⟩
      by_cases hweq : w = zParam θ 0
      · subst hweq; exact le_rfl
      · exact le_of_lt (hz8_strict_glob w hw hweq)
  have h7_eq : {z : NLPDecision n_u N | IsEqconsGlobalMinimizer f_d U H h M θ x₀ κ 0 z} =
      {zParam θ 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isEqconsGlobalMinimizer_iff]
    constructor
    · rintro ⟨hz_feas, hz_min⟩
      by_contra hne
      have hz8_feas : z ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ :=
        eqconsFeasibleSet_subset_exactOcpFeasibleSet N f_d U H h M x₀ κ 0 hz_feas
      have hlt := hz8_strict_glob z hz8_feas hne
      have hz7_z : IsEqconsFeasible f_d U H h M x₀ κ 0 z := by
        rwa [mem_eqconsFeasibleSet_iff] at hz_feas
      rw [exactOcpCost_eq_eqconsCost_of_isEqconsFeasible_zero hz7_feas θ,
        exactOcpCost_eq_eqconsCost_of_isEqconsFeasible_zero hz7_z θ] at hlt
      have hle : eqconsCost κ θ z ≤ eqconsCost κ θ (zParam θ 0) := hz_min hz7_mem
      linarith
    · rintro rfl
      refine ⟨hz7_mem, fun w hw ↦ ?_⟩
      by_cases hweq : w = zParam θ 0
      · subst hweq; exact le_rfl
      · have hw8 : w ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ :=
          eqconsFeasibleSet_subset_exactOcpFeasibleSet N f_d U H h M x₀ κ 0 hw
        have hlt := hz8_strict_glob w hw8 hweq
        have hw7 : IsEqconsFeasible f_d U H h M x₀ κ 0 w := by
          rwa [mem_eqconsFeasibleSet_iff] at hw
        rw [exactOcpCost_eq_eqconsCost_of_isEqconsFeasible_zero hz7_feas θ,
          exactOcpCost_eq_eqconsCost_of_isEqconsFeasible_zero hw7 θ] at hlt
        exact le_of_lt hlt
  exact ⟨h7_eq.trans h8_eq.symm, h8_eq⟩

/-- **Repaired Lemma 3 (`main_v2.tex:257-267`; see
`README.md#formalization-notes`)**: Under
Assumptions 1 and 2 together with directional ray feasibility into $\Omega_{(8)}$ from
$z(\theta, \mathbf{0})$, when $\theta \ge \theta_0 = L + 1 > 1$, the continuous NLP Problem (6)
and the exact-penalty Problem (8) share the same set
of global minimizers (following the inclusion and cost-agreement proof on `main_v2.tex:260-267`). -/
theorem lemma_absolute {ιEqH ιIneqH : Type*}
    [Fintype ιEqH] [Fintype ιIneqH] {κ : ℕ} (hκ : κ ≤ N)
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {P : ℝ → NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH}
    {zParam : ℝ → (Fin (κ + 1) → ℝ) → NLPDecision n_u N}
    {μParam : ℝ → ιEqH ⊕ Fin (κ + 1) → ℝ}
    {lamIneqParam : ℝ → ιIneqH ⊕ Empty → ℝ}
    {L : ℝ}
    (hSSC : AssumptionSSC N hκ f_d U H h M x₀ P zParam μParam lamIneqParam)
    (hSens : AssumptionSens N κ zParam L)
    (hray : ∀ θ > 1, ExactOcpRayFeasible N f_d U H h M x₀ κ (zParam θ 0)) :
    ∃ θ₀ > 1, ∀ θ ≥ θ₀,
      {z : NLPDecision n_u N | IsNLPGlobalMinimizer f_d U H h M θ x₀ z} =
        {z : NLPDecision n_u N | IsExactOcpGlobalMinimizer f_d U H h M θ x₀ κ z} := by
  obtain ⟨θ₀, hθ₀, heq_glob⟩ := lemma_equal_globalMinimizers hκ hSSC hSens hray
  refine ⟨θ₀, hθ₀, fun θ hθ ↦ Set.ext fun z ↦ ?_⟩
  have hθ1 : 1 < θ := lt_of_lt_of_le hθ₀ hθ
  rcases heq_glob θ hθ with ⟨h78, h8_sing⟩
  have hz0_min8 : IsExactOcpGlobalMinimizer f_d U H h M θ x₀ κ (zParam θ 0) := by
    have : zParam θ 0 ∈ {w : NLPDecision n_u N | IsExactOcpGlobalMinimizer f_d U H h M θ x₀ κ w} :=
      h8_sing.symm ▸ Set.mem_singleton (zParam θ 0)
    exact this
  have hz0_feas7 : IsEqconsFeasible f_d U H h M x₀ κ 0 (zParam θ 0) :=
    isEqconsFeasible_zero_of_assumptionSSC hκ hSSC hθ1
  have hz0_mem7 : zParam θ 0 ∈ eqconsFeasibleSet N f_d U H h M x₀ κ 0 :=
    (mem_eqconsFeasibleSet_iff f_d U H h M x₀ κ 0 _).2 hz0_feas7
  have hz0_feas6 : zParam θ 0 ∈ nlpFeasibleSet N f_d U H h M x₀ :=
    eqconsFeasibleSet_zero_subset_nlpFeasibleSet N f_d U H h M x₀ hκ hz0_mem7
  have hz0_isNLP6 : IsNLPFeasible f_d U H h M x₀ (zParam θ 0) := by
    rwa [mem_nlpFeasibleSet_iff] at hz0_feas6
  have hz0_min8' := hz0_min8
  rw [isExactOcpGlobalMinimizer_iff] at hz0_min8'
  change IsNLPGlobalMinimizer f_d U H h M θ x₀ z ↔
    IsExactOcpGlobalMinimizer f_d U H h M θ x₀ κ z
  constructor
  · intro hz
    have hz' := hz
    rw [isNLPGlobalMinimizer_iff] at hz'
    have hz_feas8 : z ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ :=
      nlpFeasibleSet_subset_exactOcpFeasibleSet N f_d U H h M x₀ κ hz'.1
    have hz_isNLP6 : IsNLPFeasible f_d U H h M x₀ z := by
      have h1 := hz'.1
      rwa [mem_nlpFeasibleSet_iff] at h1
    rw [isExactOcpGlobalMinimizer_iff]
    refine ⟨hz_feas8, fun w hw ↦ ?_⟩
    have h1 : nlpCost θ z ≤ nlpCost θ (zParam θ 0) := hz'.2 hz0_feas6
    have h2 : nlpCost θ (zParam θ 0) = exactOcpCost κ θ (zParam θ 0) :=
      nlpCost_eq_exactOcpCost_of_isNLPFeasible hz0_isNLP6 κ θ
    have h3 : exactOcpCost κ θ (zParam θ 0) ≤ exactOcpCost κ θ w := hz0_min8'.2 hw
    have h4 : nlpCost θ z = exactOcpCost κ θ z :=
      nlpCost_eq_exactOcpCost_of_isNLPFeasible hz_isNLP6 κ θ
    change exactOcpCost κ θ z ≤ exactOcpCost κ θ w
    linarith
  · intro hz
    have hz' := hz
    rw [isExactOcpGlobalMinimizer_iff] at hz'
    have hz_min7 : IsEqconsGlobalMinimizer f_d U H h M θ x₀ κ 0 z := by
      have : z ∈ {w : NLPDecision n_u N | IsEqconsGlobalMinimizer f_d U H h M θ x₀ κ 0 w} :=
        h78.symm ▸ hz
      exact this
    rw [isEqconsGlobalMinimizer_iff] at hz_min7
    have hz_feas6 : z ∈ nlpFeasibleSet N f_d U H h M x₀ :=
      eqconsFeasibleSet_zero_subset_nlpFeasibleSet N f_d U H h M x₀ hκ hz_min7.1
    have hz_isNLP6 : IsNLPFeasible f_d U H h M x₀ z := by
      have h1 := hz_feas6
      rwa [mem_nlpFeasibleSet_iff] at h1
    rw [isNLPGlobalMinimizer_iff]
    refine ⟨hz_feas6, fun w hw ↦ ?_⟩
    have hw_feas8 : w ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ :=
      nlpFeasibleSet_subset_exactOcpFeasibleSet N f_d U H h M x₀ κ hw
    have hw_isNLP6 : IsNLPFeasible f_d U H h M x₀ w := by
      rwa [mem_nlpFeasibleSet_iff] at hw
    have h1 : exactOcpCost κ θ z ≤ exactOcpCost κ θ w := hz'.2 hw_feas8
    have h2 : nlpCost θ z = exactOcpCost κ θ z :=
      nlpCost_eq_exactOcpCost_of_isNLPFeasible hz_isNLP6 κ θ
    have h3 : nlpCost θ w = exactOcpCost κ θ w :=
      nlpCost_eq_exactOcpCost_of_isNLPFeasible hw_isNLP6 κ θ
    change nlpCost θ z ≤ nlpCost θ w
    linarith

/-- **Repaired Theorem 1 (`main_v2.tex:271-276`; see
`README.md#formalization-notes`)**: Under
Assumptions 1 and 2 together with directional ray feasibility into $\Omega_{(8)}$ from
$z(\theta, \mathbf{0})$ (e.g., convex $\Omega_{(8)}$), there exists $\theta_0 = L + 1 > 1$ such
that for every $\theta \ge \theta_0$, any global minimizer $z^* = (u^*, \epsilon^*)$ of the
continuous NLP Problem (6) satisfies $\epsilon^*_k = 0$ for all $k = 0, 1, \dots, \kappa^*(x_0)$,
and $u^*$ is a global optimizer of the discrete-time DCOC problem (5). -/
theorem thm_main {ιEqH ιIneqH : Type*}
    [Fintype ιEqH] [Fintype ιIneqH]
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {P : ℝ → NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH}
    {zParam : ℝ → (Fin (maxTimeBeforeExit N f_d U H h x₀ + 1) → ℝ) → NLPDecision n_u N}
    {μParam : ℝ → ιEqH ⊕ Fin (maxTimeBeforeExit N f_d U H h x₀ + 1) → ℝ}
    {lamIneqParam : ℝ → ιIneqH ⊕ Empty → ℝ}
    {L : ℝ}
    (hSSC : AssumptionSSC N (maxTimeBeforeExit_le_horizon N f_d U H h x₀)
      f_d U H h M x₀ P zParam μParam lamIneqParam)
    (hSens : AssumptionSens N (maxTimeBeforeExit N f_d U H h x₀) zParam L)
    (hray : ∀ θ > 1, ExactOcpRayFeasible N f_d U H h M x₀
      (maxTimeBeforeExit N f_d U H h x₀) (zParam θ 0)) :
    ∃ θ₀ > 1, ∀ θ ≥ θ₀, ∀ zStar : NLPDecision n_u N,
      IsNLPGlobalMinimizer f_d U H h M θ x₀ zStar →
        (∀ k : Fin (N + 1), (k : ℕ) ≤ maxTimeBeforeExit N f_d U H h x₀ → zStar.2 k = 0) ∧
        IsDCOCGlobalOptimizer f_d U H h x₀ zStar.1 := by
  let κ := maxTimeBeforeExit N f_d U H h x₀
  have hκ : κ ≤ N := maxTimeBeforeExit_le_horizon N f_d U H h x₀
  obtain ⟨θ₁, hθ₁, h12⟩ := lemma_equal_globalMinimizers hκ hSSC hSens hray
  obtain ⟨θ₂, hθ₂, h23⟩ := lemma_absolute hκ hSSC hSens hray
  refine ⟨max θ₁ θ₂, lt_of_lt_of_le hθ₁ (le_max_left _ _), fun θ hθ zStar hzStar ↦ ?_⟩
  have hz8 : IsExactOcpGlobalMinimizer f_d U H h M θ x₀ κ zStar := by
    have hset := h23 θ (le_trans (le_max_right _ _) hθ)
    have : zStar ∈ {w : NLPDecision n_u N | IsExactOcpGlobalMinimizer f_d U H h M θ x₀ κ w} :=
      hset ▸ hzStar
    exact this
  have hz7 : IsEqconsGlobalMinimizer f_d U H h M θ x₀ κ 0 zStar := by
    have hset := (h12 θ (le_trans (le_max_left _ _) hθ)).1
    have : zStar ∈ {w : NLPDecision n_u N | IsEqconsGlobalMinimizer f_d U H h M θ x₀ κ 0 w} :=
      hset.symm ▸ hz8
    exact this
  have hz7_feas : IsEqconsFeasible f_d U H h M x₀ κ 0 zStar := by
    rw [isEqconsGlobalMinimizer_iff, mem_eqconsFeasibleSet_iff] at hz7
    exact hz7.1
  refine ⟨fun k hk ↦ ?_, lemma_dcoc_int hz7_feas⟩
  have hz7_feas' := hz7_feas
  rw [isEqconsFeasible_iff] at hz7_feas'
  simpa using hz7_feas'.2.2.2 k hk

/-- **Sharp Repaired Theorem 1 under $\Omega_{(6)}$ Ray Feasibility**:
Even without ray feasibility on all of $\Omega_{(8)}$, directional ray feasibility solely inside
the NLP feasible set $\Omega_{(6)}$ from $z(\theta, \mathbf{0})$ (e.g., convex $\Omega_{(6)}$)
together with Assumptions 1 and 2 suffices to prove that for $\theta \ge L + 1$, $z(\theta,
\mathbf{0})$ is the unique global minimizer of Problem (6), so every global minimizer of Problem
(6) satisfies $\epsilon^*_k = 0$ for all $k \le \kappa^*(x_0)$ and solves DCOC Problem (5). -/
theorem thm_main_of_nlpRayFeasible {ιEqH ιIneqH : Type*}
    [Fintype ιEqH] [Fintype ιIneqH]
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {P : ℝ → NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH}
    {zParam : ℝ → (Fin (maxTimeBeforeExit N f_d U H h x₀ + 1) → ℝ) → NLPDecision n_u N}
    {μParam : ℝ → ιEqH ⊕ Fin (maxTimeBeforeExit N f_d U H h x₀ + 1) → ℝ}
    {lamIneqParam : ℝ → ιIneqH ⊕ Empty → ℝ}
    {L : ℝ}
    (hSSC : AssumptionSSC N (maxTimeBeforeExit_le_horizon N f_d U H h x₀)
      f_d U H h M x₀ P zParam μParam lamIneqParam)
    (hSens : AssumptionSens N (maxTimeBeforeExit N f_d U H h x₀) zParam L)
    (hray : ∀ θ > 1, NLPRayFeasible N f_d U H h M x₀ (zParam θ 0)) :
    ∃ θ₀ > 1, ∀ θ ≥ θ₀, ∀ zStar : NLPDecision n_u N,
      IsNLPGlobalMinimizer f_d U H h M θ x₀ zStar →
        zStar = zParam θ 0 ∧
        (∀ k : Fin (N + 1), (k : ℕ) ≤ maxTimeBeforeExit N f_d U H h x₀ → zStar.2 k = 0) ∧
        IsDCOCGlobalOptimizer f_d U H h x₀ zStar.1 := by
  let κ := maxTimeBeforeExit N f_d U H h x₀
  have hκ : κ ≤ N := maxTimeBeforeExit_le_horizon N f_d U H h x₀
  obtain ⟨θ₀, hθ₀, hloc⟩ := lemma_equal_local_forward hκ hSSC hSens
  refine ⟨θ₀, hθ₀, fun θ hθ zStar hzStar ↦ ?_⟩
  have hθ1 : 1 < θ := lt_of_lt_of_le hθ₀ hθ
  rcases hloc θ hθ with ⟨_, hstrict8, _, _⟩
  have hz7_0 : IsEqconsFeasible f_d U H h M x₀ κ 0 (zParam θ 0) :=
    isEqconsFeasible_zero_of_assumptionSSC hκ hSSC hθ1
  have hz7_0_mem : zParam θ 0 ∈ eqconsFeasibleSet N f_d U H h M x₀ κ 0 :=
    (mem_eqconsFeasibleSet_iff f_d U H h M x₀ κ 0 _).2 hz7_0
  have hz6_0 : zParam θ 0 ∈ nlpFeasibleSet N f_d U H h M x₀ :=
    eqconsFeasibleSet_zero_subset_nlpFeasibleSet N f_d U H h M x₀ hκ hz7_0_mem
  have hzStar' := hzStar
  rw [isNLPGlobalMinimizer_iff] at hzStar'
  have heq : zStar = zParam θ 0 := by
    by_contra hne
    rcases hray θ hθ1 zStar hzStar'.1 with ⟨r₀, hr₀, hseg⟩
    rw [Optimization.isStrictLocalMinOn_iff] at hstrict8
    have hcont : Continuous (fun r : ℝ ↦ zParam θ 0 + r • (zStar - zParam θ 0)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Tendsto (fun r : ℝ ↦ zParam θ 0 + r • (zStar - zParam θ 0))
        (𝓝 0) (𝓝 (zParam θ 0)) := by
      have h1 := hcont.tendsto 0
      rwa [zero_smul, add_zero] at h1
    have hray_ev := htend.eventually hstrict8.2
    rw [Metric.eventually_nhds_iff] at hray_ev
    rcases hray_ev with ⟨δ, hδ, hball⟩
    let r₁ := min r₀ (δ / 2)
    have hr₁_pos : 0 < r₁ := lt_min hr₀ (half_pos hδ)
    have hr₁_dist : dist r₁ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr₁_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    have hfeas6_r₁ : zParam θ 0 + r₁ • (zStar - zParam θ 0) ∈ nlpFeasibleSet N f_d U H h M x₀ :=
      hseg r₁ ⟨le_of_lt hr₁_pos, min_le_left _ _⟩
    have hfeas8_r₁ : zParam θ 0 + r₁ • (zStar - zParam θ 0) ∈
        exactOcpFeasibleSet N f_d U H h M x₀ κ :=
      nlpFeasibleSet_subset_exactOcpFeasibleSet N f_d U H h M x₀ κ hfeas6_r₁
    have hne_r₁ : zParam θ 0 + r₁ • (zStar - zParam θ 0) ≠ zParam θ 0 := by
      intro h1
      have hsmul0 : r₁ • (zStar - zParam θ 0) = 0 := by
        simpa using congr_arg (fun w ↦ w - zParam θ 0) h1
      rcases smul_eq_zero.1 hsmul0 with hr0' | hsub0
      · exact (ne_of_gt hr₁_pos) hr0'
      · exact hne (sub_eq_zero.1 hsub0)
    have hlt8 := hball hr₁_dist hfeas8_r₁ hne_r₁
    have h6_0 : IsNLPFeasible f_d U H h M x₀ (zParam θ 0) := by
      rwa [mem_nlpFeasibleSet_iff] at hz6_0
    have h6_r₁ : IsNLPFeasible f_d U H h M x₀ (zParam θ 0 + r₁ • (zStar - zParam θ 0)) := by
      rwa [mem_nlpFeasibleSet_iff] at hfeas6_r₁
    rw [← nlpCost_eq_exactOcpCost_of_isNLPFeasible h6_0 κ θ,
      ← nlpCost_eq_exactOcpCost_of_isNLPFeasible h6_r₁ κ θ,
      nlpCost_affine_combination θ r₁ (zParam θ 0) zStar] at hlt8
    have hle_glob : nlpCost θ zStar ≤ nlpCost θ (zParam θ 0) := hzStar'.2 hz6_0
    nlinarith
  subst heq
  refine ⟨rfl, fun k hk ↦ ?_, lemma_dcoc_int hz7_0⟩
  have hz7_0' := hz7_0
  rw [isEqconsFeasible_iff] at hz7_0'
  simpa using hz7_0'.2.2.2 k hk

/-! ### 3. Assumption 3 and Theorem 2: Extension to Local Minimizers -/

/-- **Assumption 3 (`main_v2.tex:283-285`)**: Let
$Z \subset \mathbb{R}^{n_z}$ denote the feasible region of Problem (6), and let
$z^*$ be a global minimizer of Problem (6). For any $z_0 \in Z$, there exists $r_0(z_0) > 0$ such
that $z_0 + r(z^* - z_0) \in Z$ for all $r \in [0, r_0(z_0)]$. -/
def AssumptionConvex (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∃ zStar : NLPDecision n_u N,
    IsNLPGlobalMinimizer f_d U H h M θ x₀ zStar ∧
    ∀ z₀ ∈ nlpFeasibleSet N f_d U H h M x₀,
      ∃ r₀ > 0, ∀ r ∈ Set.Icc (0 : ℝ) r₀,
        z₀ + r • (zStar - z₀) ∈ nlpFeasibleSet N f_d U H h M x₀

theorem assumptionConvex_def (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    AssumptionConvex N f_d U H h M θ x₀ =
      (∃ zStar : NLPDecision n_u N,
        IsNLPGlobalMinimizer f_d U H h M θ x₀ zStar ∧
        ∀ z₀ ∈ nlpFeasibleSet N f_d U H h M x₀,
          ∃ r₀ > 0, ∀ r ∈ Set.Icc (0 : ℝ) r₀,
            z₀ + r • (zStar - z₀) ∈ nlpFeasibleSet N f_d U H h M x₀) := by rfl

/-- If the feasible region $Z$ of Problem (6) is star-shaped with a global minimizer $z^*$ as star
center (`StarConvex ℝ zStar Z`), then Assumption 3 holds (`main_v2.tex:287`). -/
theorem assumptionConvex_of_starConvex
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M θ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {zStar : NLPDecision n_u N}
    (hzStar : IsNLPGlobalMinimizer f_d U H h M θ x₀ zStar)
    (hstar : StarConvex ℝ zStar (nlpFeasibleSet N f_d U H h M x₀)) :
    AssumptionConvex N f_d U H h M θ x₀ := by
  refine ⟨zStar, hzStar, fun z₀ hz₀ ↦ ⟨1, zero_lt_one, fun r hr ↦ ?_⟩⟩
  have hcomb : z₀ + r • (zStar - z₀) = r • zStar + (1 - r) • z₀ := by
    ext <;> simp [sub_smul, smul_sub] <;> ring
  rw [hcomb]
  exact hstar hz₀ hr.1 (sub_nonneg.2 hr.2) (by ring)

/-- If the feasible region $Z$ of Problem (6) is convex and admits a global minimizer $z^*$, then
Assumption 3 holds (`main_v2.tex:287`). -/
theorem assumptionConvex_of_convex
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M θ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {zStar : NLPDecision n_u N}
    (hzStar : IsNLPGlobalMinimizer f_d U H h M θ x₀ zStar)
    (hconv : Convex ℝ (nlpFeasibleSet N f_d U H h M x₀)) :
    AssumptionConvex N f_d U H h M θ x₀ := by
  have hzStar_feas : zStar ∈ nlpFeasibleSet N f_d U H h M x₀ := by
    have h1 := hzStar
    rw [isNLPGlobalMinimizer_iff] at h1
    exact h1.1
  exact assumptionConvex_of_starConvex hzStar (hconv.starConvex hzStar_feas)

/-- If $f_d$ is affine, $U$ is convex, and every component of $H_k$ is convex, then the feasible
region $Z$ of Problem (6) is convex (`main_v2.tex:287`). -/
theorem convex_nlpFeasibleSet_of_affine_convex
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    (hf : ∀ x₁ x₂ u₁ u₂ (a b : ℝ), a + b = 1 →
      f_d (a • x₁ + b • x₂) (a • u₁ + b • u₂) = a • f_d x₁ u₁ + b • f_d x₂ u₂)
    {U : Set (EuclideanSpace ℝ (Fin n_u))} (hU : Convex ℝ U)
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    (hH : ∀ k (j : Fin (n_h k)), ConvexOn ℝ Set.univ (fun x ↦ H k x j))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    Convex ℝ (nlpFeasibleSet N f_d U H h M x₀) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_nlpFeasibleSet_iff, isNLPFeasible_iff, isAdmissibleControl_iff] at hz₁ hz₂ ⊢
  have htraj : ∀ k : ℕ,
      stateTrajectory f_d x₀ (a • z₁.1 + b • z₂.1) k =
        a • stateTrajectory f_d x₀ z₁.1 k + b • stateTrajectory f_d x₀ z₂.1 k := by
    intro k
    induction k with
    | zero =>
        simp only [stateTrajectory_zero]
        rw [← add_smul, hab, one_smul]
    | succ k ih =>
        by_cases hk : k < N
        · simp only [stateTrajectory_succ_of_lt _ _ _ hk, Pi.add_apply, Pi.smul_apply]
          rw [ih, hf _ _ _ _ a b hab]
        · simp only [stateTrajectory_succ, hk, ↓reduceDIte, ih]
  refine ⟨fun k ↦ hU (hz₁.1 k) (hz₂.1 k) ha hb hab,
    fun k ↦ add_nonneg (mul_nonneg ha (hz₁.2.1 k)) (mul_nonneg hb (hz₂.2.1 k)),
    fun k₁ k₂ hk₁₂ ↦ add_le_add (mul_le_mul_of_nonneg_left (hz₁.2.2.1 k₁ k₂ hk₁₂) ha)
      (mul_le_mul_of_nonneg_left (hz₂.2.2.1 k₁ k₂ hk₁₂) hb),
    fun k j ↦ ?_⟩
  change H k (stateTrajectory f_d x₀ (a • z₁.1 + b • z₂.1) k) j ≤
    h k j + M * (a * z₁.2 k + b * z₂.2 k)
  rw [htraj k]
  have hconv_j := (hH k j).2
    (Set.mem_univ (stateTrajectory f_d x₀ z₁.1 k))
    (Set.mem_univ (stateTrajectory f_d x₀ z₂.1 k)) ha hb hab
  simp only [smul_eq_mul] at hconv_j
  have h1 := hz₁.2.2.2 k j
  have h2 := hz₂.2.2.2 k j
  have hcomb : a * (h k j + M * z₁.2 k) + b * (h k j + M * z₂.2 k) =
      (a + b) * h k j + M * (a * z₁.2 k + b * z₂.2 k) := by ring
  have hle1 := mul_le_mul_of_nonneg_left h1 ha
  have hle2 := mul_le_mul_of_nonneg_left h2 hb
  rw [hab, one_mul] at hcomb
  linarith

/-- **Theorem 2 (`main_v2.tex:289-294`)**: Under Assumption 3, all local minimizers of the
continuous NLP Problem (6) are global minimizers. -/
theorem thm_convexity
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M θ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    (hconv : AssumptionConvex N f_d U H h M θ x₀)
    {z' : NLPDecision n_u N} (hz' : IsNLPLocalMinimizer f_d U H h M θ x₀ z') :
    IsNLPGlobalMinimizer f_d U H h M θ x₀ z' := by
  rcases hconv with ⟨zStar, hzStar, hdir⟩
  have hz'' := hz'
  rw [isNLPLocalMinimizer_iff] at hz''
  have hzStar' := hzStar
  rw [isNLPGlobalMinimizer_iff] at hzStar'
  rcases hdir z' hz''.1 with ⟨r₀, hr₀, hseg⟩
  have hcont : Continuous (fun r : ℝ ↦ z' + r • (zStar - z')) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun r : ℝ ↦ z' + r • (zStar - z')) (𝓝 0) (𝓝 z') := by
    have h1 := hcont.tendsto 0
    rwa [zero_smul, add_zero] at h1
  have hloc_ev : ∀ᶠ z in 𝓝 z',
      z ∈ nlpFeasibleSet N f_d U H h M x₀ → nlpCost θ z' ≤ nlpCost θ z := by
    simpa only [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] using hz''.2
  have hray_ev := htend.eventually hloc_ev
  rw [Metric.eventually_nhds_iff] at hray_ev
  rcases hray_ev with ⟨δ, hδ, hball⟩
  let r₁ := min r₀ (δ / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (half_pos hδ)
  have hr₁_le : r₁ ≤ r₀ := min_le_left _ _
  have hr₁_dist : dist r₁ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr₁_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hfeas_r₁ : z' + r₁ • (zStar - z') ∈ nlpFeasibleSet N f_d U H h M x₀ :=
    hseg r₁ ⟨le_of_lt hr₁_pos, hr₁_le⟩
  have hle_r₁ : nlpCost θ z' ≤ nlpCost θ (z' + r₁ • (zStar - z')) :=
    hball hr₁_dist hfeas_r₁
  rw [nlpCost_affine_combination θ r₁ z' zStar] at hle_r₁
  have hle_star : nlpCost θ z' ≤ nlpCost θ zStar := by
    nlinarith [hle_r₁, hr₁_pos]
  rw [isNLPGlobalMinimizer_iff]
  refine ⟨hz''.1, fun w hw ↦ le_trans hle_star (hzStar'.2 hw)⟩

/-- Corollary of Theorems 1 and 2 (`main_v2.tex:299`): Under Assumptions 1, 2, and 3 together with
directional ray feasibility into $\Omega_{(6)}$ from $z(\theta, \mathbf{0})$ (e.g., convex
$\Omega_{(6)}$), for $\theta \ge \theta_0 = L + 1 > 1$, any local minimizer $(u', \epsilon')$ of
the continuous NLP Problem (6) is a global minimizer, satisfies $\epsilon'_k = 0$ for all
$k = 0, 1, \dots, \kappa^*(x_0)$, and provides a global optimizer $u'$ of the DCOC problem (5). -/
theorem nlpLocalMinimizer_dcocGlobalOptimizer_of_assumptions {ιEqH ιIneqH : Type*}
    [Fintype ιEqH] [Fintype ιIneqH]
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {P : ℝ → NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH}
    {zParam : ℝ → (Fin (maxTimeBeforeExit N f_d U H h x₀ + 1) → ℝ) → NLPDecision n_u N}
    {μParam : ℝ → ιEqH ⊕ Fin (maxTimeBeforeExit N f_d U H h x₀ + 1) → ℝ}
    {lamIneqParam : ℝ → ιIneqH ⊕ Empty → ℝ}
    {L : ℝ}
    (hSSC : AssumptionSSC N (maxTimeBeforeExit_le_horizon N f_d U H h x₀)
      f_d U H h M x₀ P zParam μParam lamIneqParam)
    (hSens : AssumptionSens N (maxTimeBeforeExit N f_d U H h x₀) zParam L)
    (hray : ∀ θ > 1, NLPRayFeasible N f_d U H h M x₀ (zParam θ 0)) :
    ∃ θ₀ > 1, ∀ θ ≥ θ₀,
      AssumptionConvex N f_d U H h M θ x₀ →
      ∀ z' : NLPDecision n_u N,
        IsNLPLocalMinimizer f_d U H h M θ x₀ z' →
          IsNLPGlobalMinimizer f_d U H h M θ x₀ z' ∧
          (∀ k : Fin (N + 1), (k : ℕ) ≤ maxTimeBeforeExit N f_d U H h x₀ → z'.2 k = 0) ∧
          IsDCOCGlobalOptimizer f_d U H h x₀ z'.1 := by
  obtain ⟨θ₀, hθ₀, hmain⟩ := thm_main_of_nlpRayFeasible hSSC hSens hray
  refine ⟨θ₀, hθ₀, fun θ hθ hconv z' hz' ↦ ?_⟩
  have hglob := thm_convexity hconv hz'
  exact ⟨hglob, (hmain θ hθ z' hglob).2⟩

end Papers.arxiv_2112_11611
