module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saskia Dietze, Martin A. Grepl, "Reduced
   Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations",
   arXiv:2111.00597, https://arxiv.org/abs/2111.00597. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00597.Trajectories
public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Truth Well-Posedness, Summation by Parts, and MPC Feedback

Proves discrete summation by parts, the adjoint dual representation of directional cost
derivatives, KKT necessity and sufficiency, existence and uniqueness of the truth optimal
triple `(y*, p*, u*)` via `GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone`,
and defines the truth finite-horizon optimal value function $J^\ast$ and FE-MPC feedback law
$\kappa(y_0) = u^{\ast,1}$ from Sections 1.4 and 1.5 of Saskia Dietze and Martin A. Grepl,
*"Reduced Order Model Predictive Control for Parametrized Parabolic Partial Differential
Equations"* (`arXiv:2111.00597v2`, updated `2022-10-25`, compiled source `rb_mpc_arxiv.tex`).

## Main declarations

- `Papers.arxiv_2111_00597.ParabolicOcp.sum_mass_diff_eq`: discrete summation-by-parts
  identity linking forward state increments and backward adjoint increments.
- `Papers.arxiv_2111_00597.ParabolicOcp.sum_obsInner_eq_controlInner_of_eq`: adjoint dual
  identity for linear state/adjoint pairs.
- `Papers.arxiv_2111_00597.ParabolicOcp.costFunctional_sub_eq_of_eq`: exact quadratic Taylor
  expansion of `costFunctional`.
- `Papers.arxiv_2111_00597.ParabolicOcp.isMinOn_costFunctional_iff_isOptimalityTriple`:
  necessary and sufficient KKT conditions (`FOTD = FDTO`).
- `Papers.arxiv_2111_00597.ParabolicOcp.existsUnique_optimalityTriple`: existence and uniqueness
  of `(y*, p*, u*)`.
- `Papers.arxiv_2111_00597.ParabolicOcp.optimalTriple`,
  `Papers.arxiv_2111_00597.ParabolicOcp.optimalValue`,
  `Papers.arxiv_2111_00597.ParabolicOcp.optimalFeedback`: unique truth optimal triple, optimal
  value function $J^\ast$, and FE-MPC feedback law $\kappa$.

## Source correspondence

- `rb_mpc_arxiv.tex`:
  - Section 1.4 (`eq:FE_OCP`–`eq:FE_OCPSystem`): `isMinOn_costFunctional_iff_isOptimalityTriple`,
    `existsUnique_optimalityTriple`, `optimalTriple`.
  - Section 1.5 (`def:FE_MPC_kappa`): `optimalValue`, `optimalFeedback`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2111_00597

namespace ParabolicOcp

variable {Y H H_D : Type*} {m K : ℕ}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]
variable (S : ParabolicOcp Y H H_D m)

/-! ### 1. Summation by Parts and Quadratic Cost Expansion -/

private lemma sum_fin_succ_sub_castSucc' :
    ∀ {N : ℕ} (f : Fin (N + 1) → ℝ),
      ∑ k : Fin N, (f k.succ - f k.castSucc) = f (Fin.last N) - f 0
  | 0, f => by simp
  | N + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin N, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin N, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hcongr, sum_fin_succ_sub_castSucc' (fun i : Fin (N + 1) ↦ f i.castSucc)]
    have h2 : (Fin.last N : Fin (N + 1)).succ = Fin.last (N + 1) := rfl
    have h3 : (0 : Fin (N + 1)).castSucc = 0 := rfl
    rw [h2, h3]
    ring

/-- General discrete summation-by-parts identity (`eq:ProofDeltaALT_Step5` / DWR):
for any `z : Fin (K + 1) → Y` and `p : Fin K → Y`,
`∑ k, m(z^k - z^{k-1}, p^k) + m(z^0, p^1) = ∑_{k < K-1} m(z^k, p^k - p^{k+1}) + m(z^K, p^K)`. -/
theorem sum_mass_diff_eq (hK : 0 < K) (z : Fin (K + 1) → Y) (p : Fin K → Y) :
    ∑ k : Fin K, S.mass (z k.succ - z k.castSucc) (p k) + S.mass (z 0) (p ⟨0, hK⟩) =
      ∑ k : Fin K,
        if hk : k.val + 1 < K then S.mass (z k.succ) (p k - p ⟨k.val + 1, hk⟩)
        else S.mass (z k.succ) (p k) := by
  let q : Fin (K + 1) → ℝ := fun i ↦ if hi : i.val < K then S.mass (z i) (p ⟨i.val, hi⟩) else 0
  have hdiff : ∀ k : Fin K,
      (if hk : k.val + 1 < K then S.mass (z k.succ) (p k - p ⟨k.val + 1, hk⟩)
        else S.mass (z k.succ) (p k)) - S.mass (z k.succ - z k.castSucc) (p k) =
        q k.castSucc - q k.succ := by
    intro k
    have hq0 : q k.castSucc = S.mass (z k.castSucc) (p k) := by
      simp only [q, Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.eta]
    rw [hq0, S.mass_sub_left]
    by_cases hk : k.val + 1 < K
    · simp only [hk, ↓reduceDIte, S.mass_sub_right, q, Fin.val_succ]
      ring
    · simp only [hk, ↓reduceDIte, q, Fin.val_succ]
      ring
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hdiff k
  rw [Finset.sum_sub_distrib] at hsum
  have htel := sum_fin_succ_sub_castSucc' q
  have hneg : ∑ k : Fin K, (q k.castSucc - q k.succ) = -(q (Fin.last K) - q 0) := by
    rw [← htel, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hq0 : q 0 = S.mass (z 0) (p ⟨0, hK⟩) := by simp [q, hK]
  have hqK : q (Fin.last K) = 0 := by simp [q]
  linarith

/-- Dual representation of the directional cost term via the adjoint variable:
if `z 0 = 0`, `z` satisfies the linearized state equation for control `h` (tested against `p`),
and `p` satisfies the adjoint equation (tested against `z`),
then the state cost derivative equals `-(B⋆ p, h)_U`. -/
theorem sum_obsInner_eq_controlInner_of_eq (hK : 0 < K) {y_d : Fin K → Y} {y : Fin (K + 1) → Y}
    {p : Fin K → Y} {z : Fin (K + 1) → Y} {h : Fin K → EuclideanSpace ℝ (Fin m)}
    (hz0 : z 0 = 0)
    (hz_step : ∀ k : Fin K,
      S.mass (z k.succ - z k.castSucc) (p k) + S.τ * S.a (z k.succ) (p k) =
        S.τ * S.controlForm (h k) (p k))
    (hp_lt : ∀ (k : Fin K) (hk : k.val + 1 < K),
      S.mass (z k.succ) (p k - p ⟨k.val + 1, hk⟩) + S.τ * S.a (z k.succ) (p k) =
        S.τ * S.σ₁ * S.obsInner (y_d k - y k.succ) (z k.succ))
    (hp_last : S.mass (z (Fin.last K)) (p (lastStep hK)) +
        S.τ * S.a (z (Fin.last K)) (p (lastStep hK)) =
      (S.τ * S.σ₁ + S.σ₂) * S.obsInner (y_d (lastStep hK) - y (Fin.last K)) (z (Fin.last K))) :
    S.τ * S.σ₁ * ∑ k : Fin K, S.obsInner (y k.succ - y_d k) (z k.succ) +
        S.σ₂ * S.obsInner (y (Fin.last K) - y_d (lastStep hK)) (z (Fin.last K)) =
      -controlInner S.τ (S.controlAdjoint p) h := by
  have hsbp := S.sum_mass_diff_eq hK z p
  rw [hz0, S.mass_zero_left, add_zero] at hsbp
  have hlhs : ∑ k : Fin K, S.mass (z k.succ - z k.castSucc) (p k) +
      S.τ * ∑ k : Fin K, S.a (z k.succ) (p k) =
      controlInner S.τ (S.controlAdjoint p) h := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, S.controlInner_controlAdjoint, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hz_step k
  have hrhs_term : ∀ k : Fin K,
      (if hk : k.val + 1 < K then S.mass (z k.succ) (p k - p ⟨k.val + 1, hk⟩)
        else S.mass (z k.succ) (p k)) + S.τ * S.a (z k.succ) (p k) =
        -(S.τ * S.σ₁ * S.obsInner (y k.succ - y_d k) (z k.succ)) -
          if k.val + 1 < K then 0
          else S.σ₂ * S.obsInner (y (Fin.last K) - y_d (lastStep hK)) (z (Fin.last K)) := by
    intro k
    have hneg : ∀ a b : Y, S.obsInner (a - b) (z k.succ) = -S.obsInner (b - a) (z k.succ) := by
      intro a b; simp only [obsInner_def, map_sub, inner_sub_left]; ring
    by_cases hk : k.val + 1 < K
    · simp only [hk, ↓reduceDIte, ↓reduceIte, sub_zero, hp_lt k hk]
      rw [hneg (y_d k) (y k.succ)]
      ring
    · have hk_eq : k = lastStep hK := by ext; rw [lastStep_val]; omega
      subst hk_eq
      simp only [not_lastStep_add_lt hK, ↓reduceDIte, ↓reduceIte]
      rw [lastStep_succ hK, hp_last, ← lastStep_succ hK,
        hneg (y_d (lastStep hK)) (y (lastStep hK).succ), lastStep_succ hK]
      ring
  have hlast_sum : ∑ k : Fin K, (if k.val + 1 < K then 0
      else S.σ₂ * S.obsInner (y (Fin.last K) - y_d (lastStep hK)) (z (Fin.last K))) =
      S.σ₂ * S.obsInner (y (Fin.last K) - y_d (lastStep hK)) (z (Fin.last K)) := by
    rw [Finset.sum_eq_single (lastStep hK)]
    · simp only [not_lastStep_add_lt hK, ↓reduceIte]
    · intro k _ hk_ne
      have hk_lt : k.val + 1 < K := by
        have := Fin.val_ne_of_ne hk_ne; rw [lastStep_val] at this; omega
      simp only [hk_lt, ↓reduceIte]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hrhs : ∑ k : Fin K,
      ((if hk : k.val + 1 < K then S.mass (z k.succ) (p k - p ⟨k.val + 1, hk⟩)
          else S.mass (z k.succ) (p k)) + S.τ * S.a (z k.succ) (p k)) =
      -(S.τ * S.σ₁ * ∑ k : Fin K, S.obsInner (y k.succ - y_d k) (z k.succ)) -
        S.σ₂ * S.obsInner (y (Fin.last K) - y_d (lastStep hK)) (z (Fin.last K)) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hrhs_term k, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hlast_sum]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hrhs
  linarith

/-- Quadratic Taylor expansion of `J(y(v), v) - J(y(u), u)` along any trajectory family whose
differences satisfy the state equation and adjoint equations. -/
theorem costFunctional_sub_eq_of_eq (hK : 0 < K)
    {y_d : Fin K → Y} {u_d u v : Fin K → EuclideanSpace ℝ (Fin m)}
    {y_u y_v : Fin (K + 1) → Y} {p_u : Fin K → Y}
    (hy_zero : y_v 0 - y_u 0 = 0)
    (hz_step : ∀ k : Fin K,
      S.mass ((y_v k.succ - y_u k.succ) - (y_v k.castSucc - y_u k.castSucc)) (p_u k) +
        S.τ * S.a (y_v k.succ - y_u k.succ) (p_u k) = S.τ * S.controlForm (v k - u k) (p_u k))
    (hp_lt : ∀ (k : Fin K) (hk : k.val + 1 < K),
      S.mass (y_v k.succ - y_u k.succ) (p_u k - p_u ⟨k.val + 1, hk⟩) +
        S.τ * S.a (y_v k.succ - y_u k.succ) (p_u k) =
        S.τ * S.σ₁ * S.obsInner (y_d k - y_u k.succ) (y_v k.succ - y_u k.succ))
    (hp_last : S.mass (y_v (Fin.last K) - y_u (Fin.last K)) (p_u (lastStep hK)) +
        S.τ * S.a (y_v (Fin.last K) - y_u (Fin.last K)) (p_u (lastStep hK)) =
      (S.τ * S.σ₁ + S.σ₂) *
        S.obsInner (y_d (lastStep hK) - y_u (Fin.last K)) (y_v (Fin.last K) - y_u (Fin.last K))) :
    S.costFunctional hK y_d u_d y_v v - S.costFunctional hK y_d u_d y_u u =
      controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p_u) (v - u) +
        ((S.σ₁ / 2) * S.τ *
            ∑ k : Fin K, S.obsInner (y_v k.succ - y_u k.succ) (y_v k.succ - y_u k.succ) +
          (S.σ₂ / 2) * S.obsInner (y_v (Fin.last K) - y_u (Fin.last K))
            (y_v (Fin.last K) - y_u (Fin.last K)) +
          (S.lam / 2) * controlNormSq S.τ (v - u)) := by
  have hobs_quad : ∀ a b c : Y,
      S.obsInner (b - c) (b - c) - S.obsInner (a - c) (a - c) =
        2 * S.obsInner (a - c) (b - a) + S.obsInner (b - a) (b - a) := by
    intro a b c
    have hsplit : b - c = (a - c) + (b - a) := by abel
    rw [hsplit, obsInner_def, obsInner_def, obsInner_def, obsInner_def, map_add, inner_add_left,
      inner_add_right, inner_add_right, real_inner_comm (S.obs (b - a)) (S.obs (a - c))]
    ring
  have hctrl_quad :
      controlNormSq S.τ (v - u_d) - controlNormSq S.τ (u - u_d) =
        2 * controlInner S.τ (u - u_d) (v - u) + controlNormSq S.τ (v - u) := by
    have hsplit : v - u_d = (u - u_d) + (v - u) := by abel
    have hcomm : controlInner S.τ (v - u) (u - u_d) = controlInner S.τ (u - u_d) (v - u) :=
      controlInner_comm S.τ (v - u) (u - u_d)
    rw [← controlInner_self, ← controlInner_self, ← controlInner_self, hsplit,
      controlInner_add_left, controlInner_add_right, controlInner_add_right, hcomm]
    ring
  have hdual := S.sum_obsInner_eq_controlInner_of_eq hK (y_d := y_d) (y := y_u) (p := p_u)
    (z := y_v - y_u) (h := v - u) hy_zero hz_step hp_lt hp_last
  have hinner_split :
      controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p_u) (v - u) =
        S.lam * controlInner S.τ (u - u_d) (v - u) -
          controlInner S.τ (S.controlAdjoint p_u) (v - u) := by
    rw [controlInner_sub_left, controlInner_smul_left]
  have hsum_obs :
      ∑ k : Fin K, S.obsInner (y_v k.succ - y_d k) (y_v k.succ - y_d k) -
        ∑ k : Fin K, S.obsInner (y_u k.succ - y_d k) (y_u k.succ - y_d k) =
      2 * ∑ k : Fin K, S.obsInner (y_u k.succ - y_d k) (y_v k.succ - y_u k.succ) +
        ∑ k : Fin K, S.obsInner (y_v k.succ - y_u k.succ) (y_v k.succ - y_u k.succ) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [fun k : Fin K ↦ hobs_quad (y_u k.succ) (y_v k.succ) (y_d k)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_sum_diff :
      (S.σ₁ / 2) * S.τ * ∑ k : Fin K, S.obsInner (y_v k.succ - y_d k) (y_v k.succ - y_d k) -
        (S.σ₁ / 2) * S.τ * ∑ k : Fin K, S.obsInner (y_u k.succ - y_d k) (y_u k.succ - y_d k) =
      S.τ * S.σ₁ * ∑ k : Fin K, S.obsInner (y_u k.succ - y_d k) (y_v k.succ - y_u k.succ) +
        (S.σ₁ / 2) * S.τ *
          ∑ k : Fin K, S.obsInner (y_v k.succ - y_u k.succ) (y_v k.succ - y_u k.succ) := by
    rw [← mul_sub, hsum_obs]
    ring
  have h_last_diff :
      (S.σ₂ / 2) * S.obsInner (y_v (Fin.last K) - y_d (lastStep hK))
          (y_v (Fin.last K) - y_d (lastStep hK)) -
        (S.σ₂ / 2) * S.obsInner (y_u (Fin.last K) - y_d (lastStep hK))
          (y_u (Fin.last K) - y_d (lastStep hK)) =
      S.σ₂ * S.obsInner (y_u (Fin.last K) - y_d (lastStep hK))
          (y_v (Fin.last K) - y_u (Fin.last K)) +
        (S.σ₂ / 2) * S.obsInner (y_v (Fin.last K) - y_u (Fin.last K))
          (y_v (Fin.last K) - y_u (Fin.last K)) := by
    rw [← mul_sub, hobs_quad (y_u (Fin.last K)) (y_v (Fin.last K)) (y_d (lastStep hK))]
    ring
  have h_ctrl_diff :
      (S.lam / 2) * controlNormSq S.τ (v - u_d) - (S.lam / 2) * controlNormSq S.τ (u - u_d) =
      S.lam * controlInner S.τ (u - u_d) (v - u) +
        (S.lam / 2) * controlNormSq S.τ (v - u) := by
    rw [← mul_sub, hctrl_quad]
    ring
  simp only [Pi.sub_apply] at hdual
  rw [costFunctional_def, costFunctional_def, hinner_split]
  linarith

/-! ### 2. Truth KKT Conditions and Well-Posedness -/

/-- **KKT necessity and sufficiency** for the truth optimal control problem `(P)`:
for a convex admissible control set `U_ad` and `u ∈ U_ad`, `u` minimizes
`v ↦ J(stateTrajectory y₀ v, v)` over `U_ad` if and only if `(stateTrajectory y₀ u, p(u), u)`
satisfies `IsOptimalityTriple`. -/
theorem isMinOn_costFunctional_iff_isOptimalityTriple (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    {u : Fin K → EuclideanSpace ℝ (Fin m)} (hu : u ∈ U_ad) :
    IsMinOn (fun v ↦ S.costFunctional hK y_d u_d (S.stateTrajectory y₀ v) v) U_ad u ↔
      S.IsOptimalityTriple hK U_ad y₀ y_d u_d
        (S.stateTrajectory y₀ u)
        (S.adjointTrajectory hK y_d (S.stateTrajectory y₀ u)) u := by
  set y := S.stateTrajectory y₀ u
  set p := S.adjointTrajectory hK y_d y
  have hexp : ∀ v, S.costFunctional hK y_d u_d (S.stateTrajectory y₀ v) v -
      S.costFunctional hK y_d u_d y u =
      controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p) (v - u) +
        ((S.σ₁ / 2) * S.τ *
            ∑ k : Fin K, S.obsInner (S.stateTrajectory y₀ v k.succ - y k.succ)
              (S.stateTrajectory y₀ v k.succ - y k.succ) +
          (S.σ₂ / 2) * S.obsInner (S.stateTrajectory y₀ v (Fin.last K) - y (Fin.last K))
            (S.stateTrajectory y₀ v (Fin.last K) - y (Fin.last K)) +
          (S.lam / 2) * controlNormSq S.τ (v - u)) := by
    intro v
    refine S.costFunctional_sub_eq_of_eq hK (by simp [y]) ?_ ?_ ?_
    · intro k
      have h1 := (S.isStateSolution_stateTrajectory y₀ v).2 k (p k)
      have h2 := (S.isStateSolution_stateTrajectory y₀ u).2 k (p k)
      have hsub : (S.stateTrajectory y₀ v k.succ - y k.succ) -
          (S.stateTrajectory y₀ v k.castSucc - y k.castSucc) =
          (S.stateTrajectory y₀ v k.succ - S.stateTrajectory y₀ v k.castSucc) -
            (y k.succ - y k.castSucc) := by abel
      rw [hsub, S.mass_sub_left, map_sub, sub_apply, S.controlForm_sub_left]
      linarith
    · intro k hk
      exact S.apply_adjointTrajectory_lt hK y_d y hk _
    · exact S.apply_adjointTrajectory_last hK y_d y _
  rw [isOptimalityTriple_iff, isControlOptimal_iff]
  have hsy : S.IsStateSolution y₀ u y := S.isStateSolution_stateTrajectory y₀ u
  have hsp : S.IsAdjointSolution hK y_d y p := S.isAdjointSolution_adjointTrajectory hK y_d y
  simp only [hsy, hsp, hu, true_and]
  constructor
  · intro hmin v hv
    set g := S.lam • (u - u_d) - S.controlAdjoint p
    set a : ℝ := controlInner S.τ g (v - u)
    set z := S.stateTrajectory 0 (v - u)
    set b : ℝ := (S.σ₁ / 2) * S.τ * ∑ k : Fin K, S.obsInner (z k.succ) (z k.succ) +
        (S.σ₂ / 2) * S.obsInner (z (Fin.last K)) (z (Fin.last K)) +
        (S.lam / 2) * controlNormSq S.τ (v - u)
    have hb_nonneg : 0 ≤ b := by
      have h1 : 0 ≤ ∑ k : Fin K, S.obsInner (z k.succ) (z k.succ) :=
        Finset.sum_nonneg fun k _ ↦ S.obsInner_self_nonneg _
      have h2 := S.obsInner_self_nonneg (z (Fin.last K))
      have h3 := controlNormSq_nonneg S.hτ_pos.le (v - u)
      have hσ₁ := S.hσ₁_nonneg
      have hσ₂ := S.hσ₂_nonneg
      have hτ := S.hτ_pos.le
      have hlam := S.hlam_pos.le
      positivity
    have hlin : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ a + t * b := by
      intro t ht0 ht1
      have hmem : u + t • (v - u) ∈ U_ad := by
        rw [show u + t • (v - u) = (1 - t) • u + t • v by module]
        exact hconv hu hv (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
      have hle : S.costFunctional hK y_d u_d y u ≤
          S.costFunctional hK y_d u_d (S.stateTrajectory y₀ (u + t • (v - u)))
            (u + t • (v - u)) := hmin hmem
      have htraj : S.stateTrajectory y₀ (u + t • (v - u)) - y = t • z := by
        have hsub : S.stateTrajectory y₀ (u + t • (v - u)) - y =
            S.stateTrajectory 0 (t • (v - u)) := by
          rw [show y = S.stateTrajectory y₀ u from rfl, ← S.stateTrajectory_sub, sub_self,
            add_sub_cancel_left]
        rw [hsub]
        simpa only [smul_zero] using S.stateTrajectory_smul t 0 (v - u)
      have h_obs : ∀ i : Fin (K + 1),
          S.obsInner (S.stateTrajectory y₀ (u + t • (v - u)) i - y i)
            (S.stateTrajectory y₀ (u + t • (v - u)) i - y i) =
          t ^ 2 * S.obsInner (z i) (z i) := by
        intro i
        have hi := congr_fun htraj i
        simp only [Pi.sub_apply, Pi.smul_apply] at hi
        rw [hi, obsInner_def, obsInner_def, map_smul, real_inner_smul_left,
          real_inner_smul_right]
        ring
      have hexp_t := hexp (u + t • (v - u))
      rw [show u + t • (v - u) - u = t • (v - u) by abel, controlInner_smul_right] at hexp_t
      simp only [h_obs, ← Finset.mul_sum] at hexp_t
      have hctrl_t : controlNormSq S.τ (t • (v - u)) = t ^ 2 * controlNormSq S.τ (v - u) := by
        rw [← controlInner_self, controlInner_smul_left, controlInner_smul_right,
          controlInner_self]
        ring
      rw [hctrl_t] at hexp_t
      have hpos : 0 ≤ t * (a + t * b) := by dsimp only [a, b, g]; linarith
      exact (mul_nonneg_iff_of_pos_left ht0).mp hpos
    by_contra ha
    push Not at ha
    rcases eq_or_lt_of_le hb_nonneg with hb0 | hb_pos
    · linarith [hlin 1 zero_lt_one le_rfl]
    · set t : ℝ := min 1 ((-a) / (2 * b))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) (by linarith))
      have htb : t * b ≤ (-a) / 2 := calc
        t * b ≤ ((-a) / (2 * b)) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb_pos.le
        _ = (-a) / 2 := by field_simp [hb_pos.ne']
      linarith [hlin t ht0 (min_le_left _ _)]
  · intro hvi v hv
    have hexp_v := hexp v
    have h1 : 0 ≤ controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p) (v - u) := hvi v hv
    have h2 : 0 ≤ ∑ k : Fin K, S.obsInner (S.stateTrajectory y₀ v k.succ - y k.succ)
        (S.stateTrajectory y₀ v k.succ - y k.succ) :=
      Finset.sum_nonneg fun k _ ↦ S.obsInner_self_nonneg _
    have h3 := S.obsInner_self_nonneg (S.stateTrajectory y₀ v (Fin.last K) - y (Fin.last K))
    have h4 := controlNormSq_nonneg S.hτ_pos.le (v - u)
    have hσ₁ := S.hσ₁_nonneg
    have hσ₂ := S.hσ₂_nonneg
    have hτ := S.hτ_pos.le
    have hlam := S.hlam_pos.le
    have hq : 0 ≤ (S.σ₁ / 2) * S.τ *
          ∑ k : Fin K, S.obsInner (S.stateTrajectory y₀ v k.succ - y k.succ)
            (S.stateTrajectory y₀ v k.succ - y k.succ) +
        (S.σ₂ / 2) * S.obsInner (S.stateTrajectory y₀ v (Fin.last K) - y (Fin.last K))
          (S.stateTrajectory y₀ v (Fin.last K) - y (Fin.last K)) +
        (S.lam / 2) * controlNormSq S.τ (v - u) := by positivity
    change S.costFunctional hK y_d u_d y u ≤ S.costFunctional hK y_d u_d (S.stateTrajectory y₀ v) v
    linarith

/-- **Existence and uniqueness of the truth optimality triple** `(y*, p*, u*)` solving
`IsOptimalityTriple hK U_ad y₀ y_d u_d` for any nonempty closed convex `U_ad`, via
`GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone` (`Lions–Stampacchia`). -/
theorem existsUnique_optimalityTriple (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    ∃! t : (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)),
      S.IsOptimalityTriple hK U_ad y₀ y_d u_d t.1 t.2.1 t.2.2 := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin m))
  let E := PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin m))
  let K_lp : Set E := e ⁻¹' U_ad
  have hK_ne : K_lp.Nonempty := let ⟨u, hu⟩ := hne; ⟨e.symm u, by simpa [K_lp] using hu⟩
  have hK_closed : IsClosed K_lp := hclosed.preimage e.continuous
  have hK_conv : Convex ℝ K_lp := hconv.linear_preimage e.toLinearMap
  let G : E → E := fun u ↦
    e.symm (S.lam • (e u - u_d) -
      S.controlAdjoint (S.adjointTrajectory hK y_d (S.stateTrajectory y₀ (e u))))
  have hG_diff : ∀ u₁ u₂ : E,
      let δu := e u₁ - e u₂
      let δy := S.stateTrajectory 0 δu
      let δp := S.adjointTrajectory hK 0 δy
      G u₁ - G u₂ = e.symm (S.lam • δu - S.controlAdjoint δp) := by
    intro u₁ u₂ δu δy δp
    have hdy : S.stateTrajectory y₀ (e u₁) - S.stateTrajectory y₀ (e u₂) = δy := by
      rw [← S.stateTrajectory_sub]; simp [δu, δy]
    have hdp : S.adjointTrajectory hK y_d (S.stateTrajectory y₀ (e u₁)) -
        S.adjointTrajectory hK y_d (S.stateTrajectory y₀ (e u₂)) = δp := by
      have hsub := S.adjointTrajectory_sub hK y_d y_d (S.stateTrajectory y₀ (e u₁))
        (S.stateTrajectory y₀ (e u₂))
      rw [sub_self, hdy] at hsub
      exact hsub.symm
    rw [← map_sub]
    congr 1
    ext k i
    simp only [Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      controlAdjoint_apply, δu]
    rw [← hdp, Pi.sub_apply, map_sub (S.b i)]
    ring
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn K_lp S.lam G := by
    intro u₁ _ u₂ _
    set δu := e u₁ - e u₂
    set δy := S.stateTrajectory 0 δu
    set δp := S.adjointTrajectory hK 0 δy
    rw [hG_diff u₁ u₂]
    have hinner : ⟪e.symm (S.lam • δu - S.controlAdjoint δp), u₁ - u₂⟫_ℝ =
        S.lam * ‖u₁ - u₂‖ ^ 2 - ∑ k : Fin K, S.controlForm (δu k) (δp k) := by
      rw [PiLp.inner_apply]
      have hterm : ∀ k : Fin K,
          ⟪(e.symm (S.lam • δu - S.controlAdjoint δp)) k, (u₁ - u₂) k⟫_ℝ =
            S.lam * ‖(u₁ - u₂) k‖ ^ 2 - S.controlForm (δu k) (δp k) := by
        intro k
        have heq : (e.symm (S.lam • δu - S.controlAdjoint δp)) k =
            S.lam • (u₁ - u₂) k - S.controlAdjointVec (δp k) := by
          rw [controlAdjoint_def]; rfl
        rw [heq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          S.inner_controlAdjointVec]
        rfl
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [PiLp.norm_sq_eq_of_L2 _ (u₁ - u₂)]
    have hdual : -controlInner S.τ (S.controlAdjoint δp) δu =
        S.τ * S.σ₁ * ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ) +
          S.σ₂ * S.obsInner (δy (Fin.last K)) (δy (Fin.last K)) := by
      have h1 := S.sum_obsInner_eq_controlInner_of_eq hK (y_d := 0) (y := δy) (p := δp)
        (z := δy) (h := δu) (S.stateTrajectory_zero 0 δu)
        (fun k ↦ (S.isStateSolution_stateTrajectory 0 δu).2 k (δp k))
        (fun k hk ↦ S.apply_adjointTrajectory_lt hK 0 δy hk (δy k.succ))
        (S.apply_adjointTrajectory_last hK 0 δy (δy (Fin.last K)))
      simpa only [Pi.zero_apply, sub_zero] using h1.symm
    have h_neg : controlInner S.τ (S.controlAdjoint δp) δu ≤ 0 := by
      have h1 : 0 ≤ ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ) :=
        Finset.sum_nonneg fun k _ ↦ S.obsInner_self_nonneg _
      have h2 := S.obsInner_self_nonneg (δy (Fin.last K))
      have hσ₁ := S.hσ₁_nonneg
      have hσ₂ := S.hσ₂_nonneg
      have hτ := S.hτ_pos.le
      have hpos : 0 ≤ S.τ * S.σ₁ * ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ) +
          S.σ₂ * S.obsInner (δy (Fin.last K)) (δy (Fin.last K)) := by positivity
      linarith
    have h_nonpos : ∑ k : Fin K, S.controlForm (δu k) (δp k) ≤ 0 := by
      rw [S.controlInner_controlAdjoint δp δu] at h_neg
      exact le_of_mul_le_mul_left (by simpa only [mul_zero] using h_neg) S.hτ_pos
    rw [hinner]
    linarith
  set Cp : ℝ := (S.controlDualNormSq / S.αLB ^ 2) *
      (2 * S.cD ^ 4 * S.σ₁ ^ 2 / S.αLB ^ 2 + S.σ₂ ^ 2)
  have hCp_nonneg : 0 ≤ Cp := by
    have := S.controlDualNormSq_nonneg
    have := S.hαLB_pos.le
    have := S.hC_D_nonneg
    have := S.hσ₁_nonneg
    have := S.hσ₂_nonneg
    positivity
  set L : ℝ := S.lam + Real.sqrt (S.controlDualNormSq * Cp)
  have hL : S.lam ≤ L := by linarith [Real.sqrt_nonneg (S.controlDualNormSq * Cp)]
  have hlip : ∀ u₁ ∈ K_lp, ∀ u₂ ∈ K_lp, ‖G u₁ - G u₂‖ ≤ L * ‖u₁ - u₂‖ := by
    intro u₁ _ u₂ _
    set δu := e u₁ - e u₂
    set δy := S.stateTrajectory 0 δu
    set δp := S.adjointTrajectory hK 0 δy
    rw [hG_diff u₁ u₂]
    have htri : ‖e.symm (S.lam • δu - S.controlAdjoint δp)‖ ≤
        ‖e.symm (S.lam • δu)‖ + ‖e.symm (S.controlAdjoint δp)‖ := by
      have : e.symm (S.lam • δu - S.controlAdjoint δp) =
          e.symm (S.lam • δu) - e.symm (S.controlAdjoint δp) := map_sub _ _ _
      rw [this]
      exact norm_sub_le _ _
    have h_lam : ‖e.symm (S.lam • δu)‖ = S.lam * ‖u₁ - u₂‖ := by
      have : e.symm (S.lam • δu) = S.lam • (u₁ - u₂) := rfl
      rw [this, norm_smul, Real.norm_of_nonneg S.hlam_pos.le]
    have h_y : S.mass (δy (Fin.last K)) (δy (Fin.last K)) +
        S.τ * ∑ k : Fin K, S.a (δy k.succ) (δy k.succ) ≤
        (S.controlDualNormSq / S.αLB) * (S.τ * ‖u₁ - u₂‖ ^ 2) := by
      have h := S.mass_last_add_sum_a_le_of_stateEq (y := δy) (u := δu)
        (S.stateTrajectory_zero 0 δu)
        (fun k ↦ (S.isStateSolution_stateTrajectory 0 δu).2 k (δy k.succ))
      have hc : controlNormSq S.τ δu = S.τ * ‖u₁ - u₂‖ ^ 2 := by
        rw [controlNormSq_def, PiLp.norm_sq_eq_of_L2 _ (u₁ - u₂)]
        rfl
      simp only [hK, ↓reduceIte] at h
      rw [hc] at h
      exact h
    have h_p := S.sum_a_adjoint_le_of_adjointEq hK (δy := δy) (δp := δp)
      (fun k hk ↦ by
        simpa only [Pi.zero_apply, zero_sub] using
          S.apply_adjointTrajectory_lt hK 0 δy hk (δp k))
      (by
        simpa only [Pi.zero_apply, zero_sub] using
          S.apply_adjointTrajectory_last hK 0 δy (δp (lastStep hK)))
    have ha_y_nonneg : ∀ k : Fin K, S.αLB * ‖δy k.succ‖ ^ 2 ≤ S.a (δy k.succ) (δy k.succ) :=
      fun k ↦ S.ha_coercive _
    have ha_p_nonneg : ∀ k : Fin K, S.αLB * ‖δp k‖ ^ 2 ≤ S.a (δp k) (δp k) :=
      fun k ↦ S.ha_coercive _
    have hobs_sum : S.τ * ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ) ≤
        (S.cD ^ 2 / S.αLB) * (S.τ * ∑ k : Fin K, S.a (δy k.succ) (δy k.succ)) := by
      have h1 : ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ) ≤
          ∑ k : Fin K, (S.cD ^ 2 / S.αLB) * S.a (δy k.succ) (δy k.succ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hcd := S.obsInner_self_le_C_D_sq (δy k.succ)
        have ha := ha_y_nonneg k
        have hα := S.hαLB_pos
        calc S.obsInner (δy k.succ) (δy k.succ) ≤ S.cD ^ 2 * ‖δy k.succ‖ ^ 2 := hcd
          _ = (S.cD ^ 2 / S.αLB) * (S.αLB * ‖δy k.succ‖ ^ 2) := by field_simp [hα.ne']
          _ ≤ (S.cD ^ 2 / S.αLB) * S.a (δy k.succ) (δy k.succ) :=
            mul_le_mul_of_nonneg_left ha (div_nonneg (sq_nonneg _) hα.le)
      rw [← Finset.mul_sum] at h1
      nlinarith [S.hτ_pos.le]
    have hm_y := S.mass_self_nonneg (δy (Fin.last K))
    have h_ey : S.τ * ∑ k : Fin K, S.a (δy k.succ) (δy k.succ) ≤
        (S.controlDualNormSq / S.αLB) * (S.τ * ‖u₁ - u₂‖ ^ 2) := by linarith
    have h_mK : S.obsInner (δy (Fin.last K)) (δy (Fin.last K)) ≤
        (S.controlDualNormSq / S.αLB) * (S.τ * ‖u₁ - u₂‖ ^ 2) :=
      (S.obsInner_self_le_mass _).trans (by
        have ha_sum_y : 0 ≤ S.τ * ∑ k : Fin K, S.a (δy k.succ) (δy k.succ) :=
          mul_nonneg S.hτ_pos.le
            (Finset.sum_nonneg fun k _ ↦ S.isCoercive_a.apply_self_nonneg _)
        linarith)
    have h_p_a : S.τ * (S.αLB * ∑ k : Fin K, ‖δp k‖ ^ 2) ≤
        S.τ * ∑ k : Fin K, S.a (δp k) (δp k) := by
      refine mul_le_mul_of_nonneg_left ?_ S.hτ_pos.le
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ ha_p_nonneg k
    have hm_p := S.mass_self_nonneg (δp ⟨0, hK⟩)
    have h_p_sq : ∑ k : Fin K, ‖δp k‖ ^ 2 ≤ Cp * ‖u₁ - u₂‖ ^ 2 := by
      have h1 : S.τ * (S.αLB * ∑ k : Fin K, ‖δp k‖ ^ 2) ≤
          (2 * S.cD ^ 2 * S.σ₁ ^ 2 / S.αLB) *
              (S.τ * ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ)) +
            S.σ₂ ^ 2 * S.obsInner (δy (Fin.last K)) (δy (Fin.last K)) := by
        have h_assoc : (2 * S.cD ^ 2 * S.σ₁ ^ 2 * S.τ / S.αLB) *
              ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ) =
            (2 * S.cD ^ 2 * S.σ₁ ^ 2 / S.αLB) *
              (S.τ * ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ)) := by ring
        linarith
      have hα_pos := S.hαLB_pos
      have hσ₁ := S.hσ₁_nonneg
      have hCD := S.hC_D_nonneg
      have h2 : (2 * S.cD ^ 2 * S.σ₁ ^ 2 / S.αLB) *
            (S.τ * ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ)) +
            S.σ₂ ^ 2 * S.obsInner (δy (Fin.last K)) (δy (Fin.last K)) ≤
          S.τ * (S.αLB * (Cp * ‖u₁ - u₂‖ ^ 2)) := by
        have h_first : (2 * S.cD ^ 2 * S.σ₁ ^ 2 / S.αLB) *
              (S.τ * ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ)) ≤
            (2 * S.cD ^ 2 * S.σ₁ ^ 2 / S.αLB) *
              ((S.cD ^ 2 / S.αLB) * ((S.controlDualNormSq / S.αLB) * (S.τ * ‖u₁ - u₂‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (hobs_sum.trans (mul_le_mul_of_nonneg_left h_ey (by positivity))) (by positivity)
        have h_second : S.σ₂ ^ 2 * S.obsInner (δy (Fin.last K)) (δy (Fin.last K)) ≤
            S.σ₂ ^ 2 * ((S.controlDualNormSq / S.αLB) * (S.τ * ‖u₁ - u₂‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h_mK (sq_nonneg _)
        have h_eq : (2 * S.cD ^ 2 * S.σ₁ ^ 2 / S.αLB) *
              ((S.cD ^ 2 / S.αLB) * ((S.controlDualNormSq / S.αLB) * (S.τ * ‖u₁ - u₂‖ ^ 2))) +
            S.σ₂ ^ 2 * ((S.controlDualNormSq / S.αLB) * (S.τ * ‖u₁ - u₂‖ ^ 2)) =
            S.τ * (S.αLB * (Cp * ‖u₁ - u₂‖ ^ 2)) := by
          have hα := S.hαLB_pos.ne'
          dsimp only [Cp]; field_simp [hα]
        linarith
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_left (h1.trans h2) S.hτ_pos) S.hαLB_pos
    have h_adj_sq : ‖e.symm (S.controlAdjoint δp)‖ ^ 2 ≤
        S.controlDualNormSq * Cp * ‖u₁ - u₂‖ ^ 2 := by
      have hsum_adj : ‖e.symm (S.controlAdjoint δp)‖ ^ 2 =
          ∑ k : Fin K, ‖S.controlAdjointVec (δp k)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 _ (e.symm (S.controlAdjoint δp)), controlAdjoint_def]
        exact Finset.sum_congr rfl fun k _ ↦ rfl
      have hstep_adj : ∀ k : Fin K, ‖S.controlAdjointVec (δp k)‖ ^ 2 ≤
          S.controlDualNormSq * ‖δp k‖ ^ 2 := by
        intro k
        rw [EuclideanSpace.norm_sq_eq, controlDualNormSq_def, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [controlAdjointVec_apply, Real.norm_eq_abs, sq_abs]
        have hb := (S.b i).le_opNorm (δp k)
        calc (S.b i (δp k)) ^ 2 = |S.b i (δp k)| ^ 2 := (sq_abs _).symm
          _ ≤ (‖S.b i‖ * ‖δp k‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
          _ = ‖S.b i‖ ^ 2 * ‖δp k‖ ^ 2 := by ring
      calc ‖e.symm (S.controlAdjoint δp)‖ ^ 2
          = ∑ k : Fin K, ‖S.controlAdjointVec (δp k)‖ ^ 2 := hsum_adj
        _ ≤ ∑ k : Fin K, S.controlDualNormSq * ‖δp k‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hstep_adj k
        _ = S.controlDualNormSq * ∑ k : Fin K, ‖δp k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ S.controlDualNormSq * (Cp * ‖u₁ - u₂‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h_p_sq S.controlDualNormSq_nonneg
        _ = S.controlDualNormSq * Cp * ‖u₁ - u₂‖ ^ 2 := by ring
    have h_adj : ‖e.symm (S.controlAdjoint δp)‖ ≤
        Real.sqrt (S.controlDualNormSq * Cp) * ‖u₁ - u₂‖ := by
      have hsq : ‖e.symm (S.controlAdjoint δp)‖ ^ 2 ≤
          (Real.sqrt (S.controlDualNormSq * Cp) * ‖u₁ - u₂‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg S.controlDualNormSq_nonneg hCp_nonneg)]
        exact h_adj_sq
      exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) hsq
    calc ‖e.symm (S.lam • δu - S.controlAdjoint δp)‖
        ≤ ‖e.symm (S.lam • δu)‖ + ‖e.symm (S.controlAdjoint δp)‖ := htri
      _ ≤ S.lam * ‖u₁ - u₂‖ + Real.sqrt (S.controlDualNormSq * Cp) * ‖u₁ - u₂‖ := by linarith
      _ = L * ‖u₁ - u₂‖ := by ring
  obtain ⟨u_lp, hu_vi, hu_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hK_ne hK_closed.isComplete hK_conv S.hlam_pos hL hstrong hlip
  have hiff : ∀ u : Fin K → EuclideanSpace ℝ (Fin m),
      S.IsControlOptimal U_ad u_d (S.adjointTrajectory hK y_d (S.stateTrajectory y₀ u)) u ↔
        GameTheory.IsVariationalInequalitySol K_lp G (e.symm u) := by
    intro u
    rw [isControlOptimal_iff, GameTheory.isVariationalInequalitySol_iff]
    refine and_congr (by simp [K_lp]) ⟨fun h ψ hψ ↦ ?_, fun h ψ hψ ↦ ?_⟩
    · have h1 := h (e ψ) hψ
      rw [controlInner_def] at h1
      have hpos' : 0 ≤ ∑ k : Fin K,
          ⟪(S.lam • (u - u_d) -
            S.controlAdjoint (S.adjointTrajectory hK y_d (S.stateTrajectory y₀ u))) k,
            (e ψ - u) k⟫_ℝ :=
        (mul_nonneg_iff_of_pos_left S.hτ_pos).mp h1
      have heq : ∑ k : Fin K, ⟪(G (e.symm u)) k, (ψ - e.symm u) k⟫_ℝ =
          ∑ k : Fin K,
            ⟪(S.lam • (u - u_d) -
              S.controlAdjoint (S.adjointTrajectory hK y_d (S.stateTrajectory y₀ u))) k,
              (e ψ - u) k⟫_ℝ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hG : (G (e.symm u)) k = (S.lam • (u - u_d) -
            S.controlAdjoint (S.adjointTrajectory hK y_d (S.stateTrajectory y₀ u))) k := by
          simp only [G, e.apply_symm_apply]; rfl
        have hψ' : (ψ - e.symm u) k = (e ψ - u) k := rfl
        rw [hG, hψ']
      rw [PiLp.inner_apply, heq]
      exact hpos'
    · have h1 := h (e.symm ψ) (by simpa [K_lp] using hψ)
      rw [PiLp.inner_apply] at h1
      rw [controlInner_def]
      refine mul_nonneg S.hτ_pos.le ?_
      have heq : ∑ k : Fin K, ⟪(G (e.symm u)) k, (e.symm ψ - e.symm u) k⟫_ℝ =
          ∑ k : Fin K,
            ⟪(S.lam • (u - u_d) -
              S.controlAdjoint (S.adjointTrajectory hK y_d (S.stateTrajectory y₀ u))) k,
              (ψ - u) k⟫_ℝ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hG : (G (e.symm u)) k = (S.lam • (u - u_d) -
            S.controlAdjoint (S.adjointTrajectory hK y_d (S.stateTrajectory y₀ u))) k := by
          simp only [G, e.apply_symm_apply]; rfl
        have hψ' : (e.symm ψ - e.symm u) k = (ψ - u) k := rfl
        rw [hG, hψ']
      linarith
  refine ⟨⟨S.stateTrajectory y₀ (e u_lp),
      S.adjointTrajectory hK y_d (S.stateTrajectory y₀ (e u_lp)), e u_lp⟩, ?_, ?_⟩
  · refine ⟨S.isStateSolution_stateTrajectory y₀ (e u_lp),
      S.isAdjointSolution_adjointTrajectory hK y_d (S.stateTrajectory y₀ (e u_lp)), ?_⟩
    exact (hiff (e u_lp)).mpr (by simpa only [e.symm_apply_apply] using hu_vi)
  · rintro ⟨y, p, u⟩ ⟨hy, hp, hu⟩
    dsimp only at hy hp hu
    rw [S.isStateSolution_iff_eq_stateTrajectory] at hy
    subst hy
    rw [S.isAdjointSolution_iff_eq_adjointTrajectory] at hp
    subst hp
    have hu_eq : e.symm u = u_lp := hu_uniq (e.symm u) ((hiff u).mp hu)
    have he : u = e u_lp := by rw [← hu_eq, e.apply_symm_apply]
    subst he
    rfl

/-- Unique truth optimality triple `(y*, p*, u*)` solving `eq:FE_OCPSystem`. -/
def optimalTriple (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)) :=
  (S.existsUnique_optimalityTriple hK hne hclosed hconv y₀ y_d u_d).choose

theorem optimalTriple_spec (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    let t := S.optimalTriple hK hne hclosed hconv y₀ y_d u_d
    S.IsOptimalityTriple hK U_ad y₀ y_d u_d t.1 t.2.1 t.2.2 :=
  (S.existsUnique_optimalityTriple hK hne hclosed hconv y₀ y_d u_d).choose_spec.1

theorem eq_optimalTriple (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    {y₀ : Y} {y_d : Fin K → Y} {u_d : Fin K → EuclideanSpace ℝ (Fin m)}
    {y : Fin (K + 1) → Y} {p : Fin K → Y} {u : Fin K → EuclideanSpace ℝ (Fin m)}
    (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u) :
    (y, p, u) = S.optimalTriple hK hne hclosed hconv y₀ y_d u_d :=
  (S.existsUnique_optimalityTriple hK hne hclosed hconv y₀ y_d u_d).choose_spec.2 (y, p, u) ht

/-- Finite-horizon optimal value function `J*(y₀; μ)` (`dfntn` Optimal value function). -/
def optimalValue (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let t := S.optimalTriple hK hne hclosed hconv y₀ y_d u_d
  S.costFunctional hK y_d u_d t.1 t.2.2

theorem optimalValue_def (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.optimalValue hK hne hclosed hconv y₀ y_d u_d =
      S.costFunctional hK y_d u_d
        (S.optimalTriple hK hne hclosed hconv y₀ y_d u_d).1
        (S.optimalTriple hK hne hclosed hconv y₀ y_d u_d).2.2 := by rfl

theorem optimalValue_nonneg (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    0 ≤ S.optimalValue hK hne hclosed hconv y₀ y_d u_d :=
  S.costFunctional_nonneg hK y_d u_d _ _

theorem optimalValue_le_costFunctional (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    {v : Fin K → EuclideanSpace ℝ (Fin m)} (hv : v ∈ U_ad) :
    S.optimalValue hK hne hclosed hconv y₀ y_d u_d ≤
      S.costFunctional hK y_d u_d (S.stateTrajectory y₀ v) v := by
  have hspec := S.optimalTriple_spec hK hne hclosed hconv y₀ y_d u_d
  have hy := (S.isStateSolution_iff_eq_stateTrajectory y₀ _ _).mp hspec.1
  have hp := (S.isAdjointSolution_iff_eq_adjointTrajectory hK y_d _ _).mp hspec.2.1
  have htri : S.IsOptimalityTriple hK U_ad y₀ y_d u_d
      (S.stateTrajectory y₀ (S.optimalTriple hK hne hclosed hconv y₀ y_d u_d).2.2)
      (S.adjointTrajectory hK y_d
        (S.stateTrajectory y₀ (S.optimalTriple hK hne hclosed hconv y₀ y_d u_d).2.2))
      (S.optimalTriple hK hne hclosed hconv y₀ y_d u_d).2.2 := by
    rw [← hy, ← hp]; exact hspec
  have hmin := (S.isMinOn_costFunctional_iff_isOptimalityTriple hK hconv y₀ y_d u_d
    hspec.2.2.1).mpr htri
  rw [optimalValue_def, hy]
  exact hmin hv

theorem optimalValue_mono_set (hK : 0 < K)
    {U₁ U₂ : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne₁ : U₁.Nonempty) (hclosed₁ : IsClosed U₁) (hconv₁ : Convex ℝ U₁)
    (hne₂ : U₂.Nonempty) (hclosed₂ : IsClosed U₂) (hconv₂ : Convex ℝ U₂)
    (hsub : U₁ ⊆ U₂) (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.optimalValue hK hne₂ hclosed₂ hconv₂ y₀ y_d u_d ≤
      S.optimalValue hK hne₁ hclosed₁ hconv₁ y₀ y_d u_d := by
  have hspec₁ := S.optimalTriple_spec hK hne₁ hclosed₁ hconv₁ y₀ y_d u_d
  have hy₁ := (S.isStateSolution_iff_eq_stateTrajectory y₀ _ _).mp hspec₁.1
  calc S.optimalValue hK hne₂ hclosed₂ hconv₂ y₀ y_d u_d
      ≤ S.costFunctional hK y_d u_d
          (S.stateTrajectory y₀ (S.optimalTriple hK hne₁ hclosed₁ hconv₁ y₀ y_d u_d).2.2)
          (S.optimalTriple hK hne₁ hclosed₁ hconv₁ y₀ y_d u_d).2.2 :=
        S.optimalValue_le_costFunctional hK hne₂ hclosed₂ hconv₂ y₀ y_d u_d (hsub hspec₁.2.2.1)
    _ = S.optimalValue hK hne₁ hclosed₁ hconv₁ y₀ y_d u_d := by rw [optimalValue_def, hy₁]

/-- FE-MPC feedback law `κ(y₀) = u^{*,1}` (`def:FE_MPC_kappa`). -/
def optimalFeedback (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    EuclideanSpace ℝ (Fin m) :=
  (S.optimalTriple hK hne hclosed hconv y₀ y_d u_d).2.2 ⟨0, hK⟩

theorem optimalFeedback_def (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.optimalFeedback hK hne hclosed hconv y_d u_d y₀ =
      (S.optimalTriple hK hne hclosed hconv y₀ y_d u_d).2.2 ⟨0, hK⟩ := by rfl

end ParabolicOcp

end Papers.arxiv_2111_00597
