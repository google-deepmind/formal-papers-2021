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

public import Papers.arxiv_2111_00597.WellPosedness
public import Papers.arxiv_2111_00597.ReducedTrajectories

/-!
# Reduced Basis Optimal Control Well-Posedness and Feedback Law

Proves KKT necessity and sufficiency and existence and uniqueness of the reduced basis optimal
triple `(y_N*, p_N*, u_N*)` solving `(P_N)` via strongly monotone variational inequalities, and
defines the reduced basis optimal value function $J_N^\ast$ and RB-MPC feedback law
$\kappa_N(y_0) = u_N^{\ast,1}$ from Sections 2.1 and 3 of Saskia Dietze and Martin A. Grepl,
*"Reduced Order Model Predictive Control for Parametrized Parabolic Partial Differential
Equations"* (`arXiv:2111.00597v2`, updated `2022-10-25`, compiled source `rb_mpc_arxiv.tex`).

## Main declarations

- `Papers.arxiv_2111_00597.ParabolicOcp.isMinOn_reducedCostFunctional_iff`: KKT necessity and
  sufficiency for the reduced basis optimal control problem `(P_N)`.
- `Papers.arxiv_2111_00597.ParabolicOcp.existsUnique_reducedOptimalityTriple_of_init`,
  `Papers.arxiv_2111_00597.ParabolicOcp.existsUnique_reducedOptimalityTriple`: existence and
  uniqueness of `(y_N*, p_N*, u_N*)`.
- `Papers.arxiv_2111_00597.ParabolicOcp.reducedOptimalTriple`,
  `Papers.arxiv_2111_00597.ParabolicOcp.reducedOptimalValue`,
  `Papers.arxiv_2111_00597.ParabolicOcp.reducedOptimalFeedback`: unique RB optimal triple,
  reduced optimal value $J_N^\ast$, and RB-MPC feedback law $\kappa_N$.

## Source correspondence

- `rb_mpc_arxiv.tex`:
  - Section 2.1 (`eq:RB_OCP`–`eq:RB_OCPSystem`): `isMinOn_reducedCostFunctional_iff`,
    `existsUnique_reducedOptimalityTriple`.
  - Section 3 (`eq:kappa_N`, `dfntn` $J_N^\ast$): `reducedOptimalValue`,
    `reducedOptimalFeedback`.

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

/-! ### 1. Reduced Basis KKT Characterization -/

/-- **KKT necessity and sufficiency** for the reduced basis optimal control problem `(P_N)`. -/
theorem isMinOn_reducedCostFunctional_iff (Y_N : Submodule ℝ Y) [CompleteSpace Y_N] (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} (hconv : Convex ℝ U_ad)
    {y₀ y_N₀ : Y} (hy₀_mem : y_N₀ ∈ Y_N) (hy₀_mass : ∀ φ ∈ Y_N, S.mass y_N₀ φ = S.mass y₀ φ)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    {u : Fin K → EuclideanSpace ℝ (Fin m)} (hu : u ∈ U_ad) :
    IsMinOn (fun v ↦ S.costFunctional hK y_d u_d (S.reducedStateTrajectory Y_N y_N₀ v) v) U_ad u ↔
      S.IsReducedOptimalityTriple Y_N hK U_ad y₀ y_d u_d
        (S.reducedStateTrajectory Y_N y_N₀ u)
        (S.reducedAdjointTrajectory Y_N hK y_d (S.reducedStateTrajectory Y_N y_N₀ u)) u := by
  set y := S.reducedStateTrajectory Y_N y_N₀ u
  set p := S.reducedAdjointTrajectory Y_N hK y_d y
  have hexp : ∀ v, S.costFunctional hK y_d u_d (S.reducedStateTrajectory Y_N y_N₀ v) v -
      S.costFunctional hK y_d u_d y u =
      controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p) (v - u) +
        ((S.σ₁ / 2) * S.τ *
            ∑ k : Fin K, S.obsInner (S.reducedStateTrajectory Y_N y_N₀ v k.succ - y k.succ)
              (S.reducedStateTrajectory Y_N y_N₀ v k.succ - y k.succ) +
          (S.σ₂ / 2) * S.obsInner
            (S.reducedStateTrajectory Y_N y_N₀ v (Fin.last K) - y (Fin.last K))
            (S.reducedStateTrajectory Y_N y_N₀ v (Fin.last K) - y (Fin.last K)) +
          (S.lam / 2) * controlNormSq S.τ (v - u)) := by
    intro v
    refine S.costFunctional_sub_eq_of_eq hK (by simp [y]) ?_ ?_ ?_
    · intro k
      have h1 := S.apply_reducedStateStep_eq Y_N
        (S.reducedStateTrajectory Y_N y_N₀ v k.castSucc) (v k)
        (S.reducedAdjointTrajectory_mem Y_N hK y_d y k)
      have h2 := S.apply_reducedStateStep_eq Y_N (y k.castSucc) (u k)
        (S.reducedAdjointTrajectory_mem Y_N hK y_d y k)
      rw [← S.reducedStateTrajectory_succ Y_N y_N₀ v k] at h1
      rw [← S.reducedStateTrajectory_succ Y_N y_N₀ u k] at h2
      have hsub : (S.reducedStateTrajectory Y_N y_N₀ v k.succ - y k.succ) -
          (S.reducedStateTrajectory Y_N y_N₀ v k.castSucc - y k.castSucc) =
          (S.reducedStateTrajectory Y_N y_N₀ v k.succ -
            S.reducedStateTrajectory Y_N y_N₀ v k.castSucc) - (y k.succ - y k.castSucc) := by abel
      rw [hsub, S.mass_sub_left, map_sub, sub_apply, S.controlForm_sub_left]
      linarith
    · intro k hk
      exact S.apply_reducedAdjointTrajectory_lt Y_N hK y_d y hk
        (Y_N.sub_mem (S.reducedStateTrajectory_mem Y_N hy₀_mem v k.succ)
          (S.reducedStateTrajectory_mem Y_N hy₀_mem u k.succ))
    · exact S.apply_reducedAdjointTrajectory_last Y_N hK y_d y
        (Y_N.sub_mem (S.reducedStateTrajectory_mem Y_N hy₀_mem v (Fin.last K))
          (S.reducedStateTrajectory_mem Y_N hy₀_mem u (Fin.last K)))
  rw [isReducedOptimalityTriple_iff, isControlOptimal_iff]
  have hsy : S.IsReducedStateSolution Y_N y₀ u y :=
    S.isReducedStateSolution_reducedStateTrajectory Y_N hy₀_mem hy₀_mass u
  have hsp : S.IsReducedAdjointSolution Y_N hK y_d y p :=
    S.isReducedAdjointSolution_reducedAdjointTrajectory Y_N hK y_d y
  simp only [hsy, hsp, hu, true_and]
  constructor
  · intro hmin v hv
    set g := S.lam • (u - u_d) - S.controlAdjoint p
    set a : ℝ := controlInner S.τ g (v - u)
    set z := S.reducedStateTrajectory Y_N 0 (v - u)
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
          S.costFunctional hK y_d u_d
            (S.reducedStateTrajectory Y_N y_N₀ (u + t • (v - u))) (u + t • (v - u)) := hmin hmem
      have htraj : S.reducedStateTrajectory Y_N y_N₀ (u + t • (v - u)) - y = t • z := by
        have hsub : S.reducedStateTrajectory Y_N y_N₀ (u + t • (v - u)) - y =
            S.reducedStateTrajectory Y_N 0 (t • (v - u)) := by
          rw [show y = S.reducedStateTrajectory Y_N y_N₀ u from rfl,
            ← S.reducedStateTrajectory_sub, sub_self, add_sub_cancel_left]
        rw [hsub]
        simpa only [smul_zero] using S.reducedStateTrajectory_smul Y_N t 0 (v - u)
      have h_obs : ∀ i : Fin (K + 1),
          S.obsInner (S.reducedStateTrajectory Y_N y_N₀ (u + t • (v - u)) i - y i)
            (S.reducedStateTrajectory Y_N y_N₀ (u + t • (v - u)) i - y i) =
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
      exact (mul_nonneg_iff_of_pos_left ht0).mp (by dsimp only [a, b, g]; linarith)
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
    have h2 : 0 ≤ ∑ k : Fin K, S.obsInner
        (S.reducedStateTrajectory Y_N y_N₀ v k.succ - y k.succ)
        (S.reducedStateTrajectory Y_N y_N₀ v k.succ - y k.succ) :=
      Finset.sum_nonneg fun k _ ↦ S.obsInner_self_nonneg _
    have h3 := S.obsInner_self_nonneg
      (S.reducedStateTrajectory Y_N y_N₀ v (Fin.last K) - y (Fin.last K))
    have h4 := controlNormSq_nonneg S.hτ_pos.le (v - u)
    have hσ₁ := S.hσ₁_nonneg
    have hσ₂ := S.hσ₂_nonneg
    have hτ := S.hτ_pos.le
    have hlam := S.hlam_pos.le
    have hq : 0 ≤ (S.σ₁ / 2) * S.τ * ∑ k : Fin K, S.obsInner
          (S.reducedStateTrajectory Y_N y_N₀ v k.succ - y k.succ)
          (S.reducedStateTrajectory Y_N y_N₀ v k.succ - y k.succ) +
        (S.σ₂ / 2) * S.obsInner
          (S.reducedStateTrajectory Y_N y_N₀ v (Fin.last K) - y (Fin.last K))
          (S.reducedStateTrajectory Y_N y_N₀ v (Fin.last K) - y (Fin.last K)) +
        (S.lam / 2) * controlNormSq S.τ (v - u) := by positivity
    change S.costFunctional hK y_d u_d y u ≤
      S.costFunctional hK y_d u_d (S.reducedStateTrajectory Y_N y_N₀ v) v
    linarith

/-! ### 2. Reduced Basis Existence, Uniqueness, Value Function, and RB-MPC Feedback -/

/-- **Existence and uniqueness of the reduced basis optimality triple** given `y_N₀ ∈ Y_N`
satisfying `m(y_N₀, φ) = m(y₀, φ)` on `Y_N`. -/
theorem existsUnique_reducedOptimalityTriple_of_init (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    {y₀ y_N₀ : Y} (hy₀_mem : y_N₀ ∈ Y_N) (hy₀_mass : ∀ φ ∈ Y_N, S.mass y_N₀ φ = S.mass y₀ φ)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    ∃! t : (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)),
      t.1 0 = y_N₀ ∧ S.IsReducedOptimalityTriple Y_N hK U_ad y₀ y_d u_d t.1 t.2.1 t.2.2 := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin m))
  let E := PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin m))
  let K_lp : Set E := e ⁻¹' U_ad
  have hK_ne : K_lp.Nonempty := let ⟨u, hu⟩ := hne; ⟨e.symm u, by simpa [K_lp] using hu⟩
  have hK_closed : IsClosed K_lp := hclosed.preimage e.continuous
  have hK_conv : Convex ℝ K_lp := hconv.linear_preimage e.toLinearMap
  let G : E → E := fun u ↦
    e.symm (S.lam • (e u - u_d) - S.controlAdjoint
      (S.reducedAdjointTrajectory Y_N hK y_d (S.reducedStateTrajectory Y_N y_N₀ (e u))))
  have hG_diff : ∀ u₁ u₂ : E,
      let δu := e u₁ - e u₂
      let δy := S.reducedStateTrajectory Y_N 0 δu
      let δp := S.reducedAdjointTrajectory Y_N hK 0 δy
      G u₁ - G u₂ = e.symm (S.lam • δu - S.controlAdjoint δp) := by
    intro u₁ u₂ δu δy δp
    have hdy : S.reducedStateTrajectory Y_N y_N₀ (e u₁) -
        S.reducedStateTrajectory Y_N y_N₀ (e u₂) = δy := by
      rw [← S.reducedStateTrajectory_sub]; simp [δu, δy]
    have hdp : S.reducedAdjointTrajectory Y_N hK y_d
          (S.reducedStateTrajectory Y_N y_N₀ (e u₁)) -
        S.reducedAdjointTrajectory Y_N hK y_d
          (S.reducedStateTrajectory Y_N y_N₀ (e u₂)) = δp := by
      have hsub := S.reducedAdjointTrajectory_sub Y_N hK y_d y_d
        (S.reducedStateTrajectory Y_N y_N₀ (e u₁))
        (S.reducedStateTrajectory Y_N y_N₀ (e u₂))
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
    set δy := S.reducedStateTrajectory Y_N 0 δu
    set δp := S.reducedAdjointTrajectory Y_N hK 0 δy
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
        (z := δy) (h := δu) (S.reducedStateTrajectory_zero Y_N 0 δu)
        (fun k ↦ by
          have := S.apply_reducedStateStep_eq Y_N (δy k.castSucc) (δu k)
            (S.reducedAdjointTrajectory_mem Y_N hK 0 δy k)
          rwa [← S.reducedStateTrajectory_succ Y_N 0 δu k] at this)
        (fun k hk ↦ S.apply_reducedAdjointTrajectory_lt Y_N hK 0 δy hk
          (S.reducedStateTrajectory_mem Y_N Y_N.zero_mem δu k.succ))
        (S.apply_reducedAdjointTrajectory_last Y_N hK 0 δy
          (S.reducedStateTrajectory_mem Y_N Y_N.zero_mem δu (Fin.last K)))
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
    set δy := S.reducedStateTrajectory Y_N 0 δu
    set δp := S.reducedAdjointTrajectory Y_N hK 0 δy
    rw [hG_diff u₁ u₂]
    have htri : ‖e.symm (S.lam • δu - S.controlAdjoint δp)‖ ≤
        ‖e.symm (S.lam • δu)‖ + ‖e.symm (S.controlAdjoint δp)‖ := by
      have : e.symm (S.lam • δu - S.controlAdjoint δp) =
          e.symm (S.lam • δu) - e.symm (S.controlAdjoint δp) := map_sub _ _ _
      rw [this]; exact norm_sub_le _ _
    have h_lam : ‖e.symm (S.lam • δu)‖ = S.lam * ‖u₁ - u₂‖ := by
      have : e.symm (S.lam • δu) = S.lam • (u₁ - u₂) := rfl
      rw [this, norm_smul, Real.norm_of_nonneg S.hlam_pos.le]
    have h_y : S.mass (δy (Fin.last K)) (δy (Fin.last K)) +
        S.τ * ∑ k : Fin K, S.a (δy k.succ) (δy k.succ) ≤
        (S.controlDualNormSq / S.αLB) * (S.τ * ‖u₁ - u₂‖ ^ 2) := by
      have h := S.mass_last_add_sum_a_le_of_stateEq (y := δy) (u := δu)
        (S.reducedStateTrajectory_zero Y_N 0 δu) fun k ↦ by
        have := S.apply_reducedStateStep_eq Y_N (δy k.castSucc) (δu k)
          (S.reducedStateTrajectory_mem Y_N Y_N.zero_mem δu k.succ)
        rwa [← S.reducedStateTrajectory_succ Y_N 0 δu k] at this
      have hc : controlNormSq S.τ δu = S.τ * ‖u₁ - u₂‖ ^ 2 := by
        rw [controlNormSq_def, PiLp.norm_sq_eq_of_L2 _ (u₁ - u₂)]
        rfl
      simp only [hK, ↓reduceIte] at h
      rw [hc] at h
      exact h
    have h_p := S.sum_a_adjoint_le_of_adjointEq hK (δy := δy) (δp := δp)
      (fun k hk ↦ by
        simpa only [Pi.zero_apply, zero_sub] using
          S.apply_reducedAdjointTrajectory_lt Y_N hK 0 δy hk
            (S.reducedAdjointTrajectory_mem Y_N hK 0 δy k))
      (by
        simpa only [Pi.zero_apply, zero_sub] using
          S.apply_reducedAdjointTrajectory_last Y_N hK 0 δy
            (S.reducedAdjointTrajectory_mem Y_N hK 0 δy (lastStep hK)))
    have hobs_sum : S.τ * ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ) ≤
        (S.cD ^ 2 / S.αLB) * (S.τ * ∑ k : Fin K, S.a (δy k.succ) (δy k.succ)) := by
      have h1 : ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ) ≤
          ∑ k : Fin K, (S.cD ^ 2 / S.αLB) * S.a (δy k.succ) (δy k.succ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hcd := S.obsInner_self_le_C_D_sq (δy k.succ)
        have ha := S.ha_coercive (δy k.succ)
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
      exact Finset.sum_le_sum fun k _ ↦ S.ha_coercive _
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
      S.IsControlOptimal U_ad u_d
          (S.reducedAdjointTrajectory Y_N hK y_d (S.reducedStateTrajectory Y_N y_N₀ u)) u ↔
        GameTheory.IsVariationalInequalitySol K_lp G (e.symm u) := by
    intro u
    rw [isControlOptimal_iff, GameTheory.isVariationalInequalitySol_iff]
    refine and_congr (by simp [K_lp]) ⟨fun h ψ hψ ↦ ?_, fun h ψ hψ ↦ ?_⟩
    · have h1 := h (e ψ) hψ
      rw [controlInner_def] at h1
      have hpos' : 0 ≤ ∑ k : Fin K,
          ⟪(S.lam • (u - u_d) -
            S.controlAdjoint (S.reducedAdjointTrajectory Y_N hK y_d
              (S.reducedStateTrajectory Y_N y_N₀ u))) k, (e ψ - u) k⟫_ℝ :=
        (mul_nonneg_iff_of_pos_left S.hτ_pos).mp h1
      have heq : ∑ k : Fin K, ⟪(G (e.symm u)) k, (ψ - e.symm u) k⟫_ℝ =
          ∑ k : Fin K,
            ⟪(S.lam • (u - u_d) -
              S.controlAdjoint (S.reducedAdjointTrajectory Y_N hK y_d
                (S.reducedStateTrajectory Y_N y_N₀ u))) k, (e ψ - u) k⟫_ℝ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hG : (G (e.symm u)) k = (S.lam • (u - u_d) -
            S.controlAdjoint (S.reducedAdjointTrajectory Y_N hK y_d
              (S.reducedStateTrajectory Y_N y_N₀ u))) k := by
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
              S.controlAdjoint (S.reducedAdjointTrajectory Y_N hK y_d
                (S.reducedStateTrajectory Y_N y_N₀ u))) k, (ψ - u) k⟫_ℝ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hG : (G (e.symm u)) k = (S.lam • (u - u_d) -
            S.controlAdjoint (S.reducedAdjointTrajectory Y_N hK y_d
              (S.reducedStateTrajectory Y_N y_N₀ u))) k := by
          simp only [G, e.apply_symm_apply]; rfl
        have hψ' : (e.symm ψ - e.symm u) k = (ψ - u) k := rfl
        rw [hG, hψ']
      linarith
  refine ⟨⟨S.reducedStateTrajectory Y_N y_N₀ (e u_lp),
      S.reducedAdjointTrajectory Y_N hK y_d (S.reducedStateTrajectory Y_N y_N₀ (e u_lp)),
      e u_lp⟩, ⟨S.reducedStateTrajectory_zero Y_N y_N₀ (e u_lp),
      S.isReducedStateSolution_reducedStateTrajectory Y_N hy₀_mem hy₀_mass _,
      S.isReducedAdjointSolution_reducedAdjointTrajectory Y_N hK y_d _,
      (hiff (e u_lp)).mpr (by simpa only [e.symm_apply_apply] using hu_vi)⟩, ?_⟩
  rintro ⟨y, p, u⟩ ⟨h0, hy, hp, hu⟩
  dsimp only at h0 hy hp hu
  have hy_eq := S.eq_reducedStateTrajectory_of_init Y_N u h0 hy
  subst hy_eq
  rw [S.isReducedAdjointSolution_iff_eq] at hp
  subst hp
  have hu_eq : e.symm u = u_lp := hu_uniq (e.symm u) ((hiff u).mp hu)
  have he : u = e u_lp := by rw [← hu_eq, e.apply_symm_apply]
  subst he
  rfl

/-- **Existence and uniqueness of the reduced basis optimality triple** `(y_N*, p_N*, u_N*)`
solving `(P_N)` when `S.massBilin` is coercive on `Y_N`. -/
theorem existsUnique_reducedOptimalityTriple (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    ∃! t : (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)),
      S.IsReducedOptimalityTriple Y_N hK U_ad y₀ y_d u_d t.1 t.2.1 t.2.2 := by
  set y_N₀ := S.reducedInitProj Y_N hm y₀
  have huniq := S.existsUnique_reducedOptimalityTriple_of_init Y_N hK hne hclosed hconv
    (S.reducedInitProj_mem Y_N hm y₀) (fun φ hφ ↦ S.apply_reducedInitProj_eq Y_N hm y₀ hφ)
    y_d u_d
  obtain ⟨t, ⟨-, ht⟩, ht_uniq⟩ := huniq
  refine ⟨t, ht, fun s hs ↦ ht_uniq s ⟨?_, hs⟩⟩
  have hs0 : (s.1 0 : Y) - y_N₀ = 0 := by
    have hdiff := Y_N.sub_mem (hs.1.1 0) (S.reducedInitProj_mem Y_N hm y₀)
    have hm0 : S.mass (s.1 0 - y_N₀) (s.1 0 - y_N₀) = 0 := by
      rw [S.mass_sub_left, hs.1.2.1 _ hdiff, S.apply_reducedInitProj_eq Y_N hm y₀ hdiff, sub_self]
    obtain ⟨c, hc_pos, hc⟩ := hm
    have h1 := hc ⟨s.1 0 - y_N₀, hdiff⟩
    simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
      massBilin_apply, hm0] at h1
    have hnorm0 : ‖(⟨s.1 0 - y_N₀, hdiff⟩ : Y_N)‖ = 0 := by
      have hsq : c * ‖(⟨s.1 0 - y_N₀, hdiff⟩ : Y_N)‖ ^ 2 ≤ 0 := by
        calc c * ‖(⟨s.1 0 - y_N₀, hdiff⟩ : Y_N)‖ ^ 2
            = c * ‖(⟨s.1 0 - y_N₀, hdiff⟩ : Y_N)‖ * ‖(⟨s.1 0 - y_N₀, hdiff⟩ : Y_N)‖ := by ring
          _ ≤ 0 := h1
      have hsq0 : ‖(⟨s.1 0 - y_N₀, hdiff⟩ : Y_N)‖ ^ 2 ≤ 0 :=
        le_of_mul_le_mul_left (by simpa only [mul_zero] using hsq) hc_pos
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact congr_arg Subtype.val (norm_eq_zero.mp hnorm0)
  exact sub_eq_zero.mp hs0

/-- Unique reduced basis optimality triple `(y_N*, p_N*, u_N*)` solving `eq:RB_OCPSystem`. -/
def reducedOptimalTriple (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)) :=
  (S.existsUnique_reducedOptimalityTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).choose

theorem reducedOptimalTriple_spec (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    let t := S.reducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
    S.IsReducedOptimalityTriple Y_N hK U_ad y₀ y_d u_d t.1 t.2.1 t.2.2 :=
  (S.existsUnique_reducedOptimalityTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).choose_spec.1

theorem eq_reducedOptimalTriple (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    {y₀ : Y} {y_d : Fin K → Y} {u_d : Fin K → EuclideanSpace ℝ (Fin m)}
    {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y} {u_N : Fin K → EuclideanSpace ℝ (Fin m)}
    (ht : S.IsReducedOptimalityTriple Y_N hK U_ad y₀ y_d u_d y_N p_N u_N) :
    (y_N, p_N, u_N) = S.reducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d :=
  (S.existsUnique_reducedOptimalityTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).choose_spec.2
    (y_N, p_N, u_N) ht

/-- Reduced basis finite-horizon optimal value function `J_N*(y_{N,0}; μ)` (`dfntn` $J_N^\ast$). -/
def reducedOptimalValue (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let t := S.reducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
  S.costFunctional hK y_d u_d t.1 t.2.2

theorem reducedOptimalValue_def (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.reducedOptimalValue Y_N hm hK hne hclosed hconv y₀ y_d u_d =
      S.costFunctional hK y_d u_d
        (S.reducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).1
        (S.reducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).2.2 := by rfl

/-- Reduced basis MPC feedback law `κ_N(y₀) = u_N^{*,1}` (`eq:kappa_N`). -/
def reducedOptimalFeedback (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    EuclideanSpace ℝ (Fin m) :=
  (S.reducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).2.2 ⟨0, hK⟩

theorem reducedOptimalFeedback_def (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.reducedOptimalFeedback Y_N hm hK hne hclosed hconv y_d u_d y₀ =
      (S.reducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).2.2 ⟨0, hK⟩ := by rfl

end ParabolicOcp

end Papers.arxiv_2111_00597
