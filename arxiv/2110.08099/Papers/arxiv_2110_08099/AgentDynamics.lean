module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v1, 2021-10-15), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_08099.FlowJacobianTools
public import Papers.arxiv_2110_08099.ThreeAgentDiscontinuity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Velocity-Resolved Agent Dynamics and A Priori Estimates

This module formalizes the velocity-resolved rank weights and a priori support and Lipschitz
estimates of Section 3 (``) in Benedetto–Caglioti–Rossi (arXiv:2110.08099v2):

1. **Velocity-resolved communication weights and trajectories (`resolvedRankMass`,
   `resolvedWeightMatrix`, `resolvedAgentVelField`, `IsAgentTrajectory`)**: resolves iso-rank
   ties on $\mathcal{S}_r^*$ according to the sign of the radial relative velocity difference
   $(v_i - v_k) \cdot \hat{n}_{ik} - (v_j - v_k) \cdot \hat{n}_{jk}$, matching the standard
   empirical topological Cucker–Smale field on $\mathcal{R}$ and encoding left and right velocity
   derivatives at crossings.
2. **A priori support and Lipschitz bounds (`norm_agentVel_le_of_isAgentTrajectory`,
   `norm_agentPos_le_of_isAgentTrajectory`, `lipschitzOnWith_agentVel_of_isAgentTrajectory`,
   `lipschitzOnWith_agentPos_of_isAgentTrajectory`)**: maximum-velocity norm dissipation
   $\|V_i(t)\| \le R_v$, linear position growth $\|X_i(t)\| \le R_x + t R_v$, and uniform
   velocity Lipschitz constant $2 R_v K(0)$.

## Main declarations

* Velocity-resolved weights & trajectories: `resolvedRankMass`, `resolvedWeightMatrix`,
  `resolvedAgentVelField`, `IsAgentTrajectory`, `isAgentTrajectory_iff`,
  `IsAgentTrajectory.hasDerivAt_vel_of_isRegularAgentState`.
* A priori estimates: `norm_agentVel_le_of_isAgentTrajectory`,
  `norm_agentPos_le_of_isAgentTrajectory`, `lipschitzOnWith_agentVel_of_isAgentTrajectory`,
  `lipschitzOnWith_agentPos_of_isAgentTrajectory`.

## Source correspondence

* Section 3 (`` a priori estimates):
  `Papers.arxiv_2110_08099.norm_agentVel_le_of_isAgentTrajectory`,
  `Papers.arxiv_2110_08099.norm_agentPos_le_of_isAgentTrajectory`,
  `Papers.arxiv_2110_08099.lipschitzOnWith_agentVel_of_isAgentTrajectory`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_08099

section TrajectoryAndAPrioriBounds

/-- Velocity-resolved normalized rank mass of agent `j` with respect to agent `k` in direction
`sgn ∈ {-1, 1}`: agrees with `rankMass (spatialMarginal μ) (X k) (dist (X k) (X j))` on
$\mathcal{R}$ and breaks ties $|X_i - X_k| = |X_j - X_k|$ on $\mathcal{S}_r^*$ according to the
sign of `sgn * ((V_i - V_k) · \hat{n}_{ik} - (V_j - V_k) · \hat{n}_{jk})`. -/
def resolvedRankMass {N d : ℕ} (X V : Fin N → EuclideanSpace ℝ (Fin d))
    (sgn : ℝ) (k j : Fin N) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦
    dist (X i) (X k) < dist (X j) (X k) ∨
    (dist (X i) (X k) = dist (X j) (X k) ∧
      (i = k ∨ i = j ∨
        sgn * inner ℝ (V i - V k) ((dist (X i) (X k))⁻¹ • (X i - X k)) ≤
          sgn * inner ℝ (V j - V k) ((dist (X j) (X k))⁻¹ • (X j - X k))))).card : ℝ) / N

/-- Defining equation for `resolvedRankMass`. -/
theorem resolvedRankMass_def {N d : ℕ} (X V : Fin N → EuclideanSpace ℝ (Fin d))
    (sgn : ℝ) (k j : Fin N) :
    resolvedRankMass X V sgn k j =
      ((Finset.univ.filter fun i : Fin N ↦
        dist (X i) (X k) < dist (X j) (X k) ∨
        (dist (X i) (X k) = dist (X j) (X k) ∧
          (i = k ∨ i = j ∨
            sgn * inner ℝ (V i - V k) ((dist (X i) (X k))⁻¹ • (X i - X k)) ≤
              sgn * inner ℝ (V j - V k) ((dist (X j) (X k))⁻¹ • (X j - X k))))).card : ℝ) / N :=
  rfl

/-- `resolvedRankMass` always takes values in `[0, 1]`. -/
theorem resolvedRankMass_mem_Icc {N d : ℕ} [NeZero N]
    (X V : Fin N → EuclideanSpace ℝ (Fin d)) (sgn : ℝ) (k j : Fin N) :
    resolvedRankMass X V sgn k j ∈ Set.Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [resolvedRankMass_def]
  refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_one hN).mpr ?_⟩
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- On the regular locus $\mathcal{R}$, `resolvedRankMass` coincides with the empirical
`rankMass` for every sign parameter `sgn`. -/
theorem resolvedRankMass_eq_rankMass_of_isRegularAgentState {N d : ℕ} [NeZero N]
    {X V : Fin N → EuclideanSpace ℝ (Fin d)} (hreg : isRegularAgentState X V)
    (sgn : ℝ) (k j : Fin N) :
    resolvedRankMass X V sgn k j =
      rankMass (TauCeti.Probability.empiricalMeasureOfFintype X :
        Measure (EuclideanSpace ℝ (Fin d))) (X k) (dist (X k) (X j)) := by
  rw [resolvedRankMass_def, rankMass_empiricalMeasureOfFintype, dist_comm (X k) (X j)]
  congr 3
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hlt | ⟨heq, _⟩)
    · exact hlt.le
    · exact heq.le
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      by_cases hik : i = k
      · exact Or.inl hik
      · by_cases hij : i = j
        · exact Or.inr (Or.inl hij)
        · by_cases hjk : j = k
          · subst hjk
            simp only [dist_self, dist_eq_zero] at heq
            simp only [heq, dist_self, inv_zero, zero_smul, inner_zero_right, mul_zero, le_rfl,
              or_true]
          · exact absurd heq (hreg i j k hij hik hjk)

/-- Velocity-resolved interaction weight matrix $w_{kj} = K(\mathrm{resolvedRankMass}(X, V,
\mathrm{sgn}, k, j))$. -/
def resolvedWeightMatrix {N d : ℕ} (K : ℝ → ℝ) (X V : Fin N → EuclideanSpace ℝ (Fin d))
    (sgn : ℝ) : Fin N → Fin N → ℝ :=
  fun k j ↦ K (resolvedRankMass X V sgn k j)

/-- Defining equation for `resolvedWeightMatrix`. -/
theorem resolvedWeightMatrix_def {N d : ℕ} (K : ℝ → ℝ) (X V : Fin N → EuclideanSpace ℝ (Fin d))
    (sgn : ℝ) :
    resolvedWeightMatrix K X V sgn = fun k j ↦ K (resolvedRankMass X V sgn k j) := rfl

/-- Velocity-resolved topological Cucker–Smale acceleration field on agent `k`. -/
def resolvedAgentVelField {N d : ℕ} (K : ℝ → ℝ) (X V : Fin N → EuclideanSpace ℝ (Fin d))
    (sgn : ℝ) (k : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ j : Fin N, resolvedWeightMatrix K X V sgn k j • (V j - V k)

/-- Defining equation for `resolvedAgentVelField`. -/
theorem resolvedAgentVelField_def {N d : ℕ} (K : ℝ → ℝ) (X V : Fin N → EuclideanSpace ℝ (Fin d))
    (sgn : ℝ) (k : Fin N) :
    resolvedAgentVelField K X V sgn k =
      (N : ℝ)⁻¹ • ∑ j : Fin N, resolvedWeightMatrix K X V sgn k j • (V j - V k) := rfl

/-- On the regular locus $\mathcal{R}$, `resolvedAgentVelField` matches `topCuckerSmaleField` on
the empirical phase-space measure. -/
theorem resolvedAgentVelField_eq_topCuckerSmaleField_of_isRegularAgentState {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {X V : Fin N → EuclideanSpace ℝ (Fin d)} (hreg : isRegularAgentState X V)
    (sgn : ℝ) (k : Fin N) :
    let μ := (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ (X j, V j) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    resolvedAgentVelField K X V sgn k =
      topCuckerSmaleField K (spatialMarginal μ) μ (X k) (V k) := by
  intro μ
  rw [topCuckerSmaleField_empirical K X V k, resolvedAgentVelField_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [resolvedWeightMatrix_def]
  dsimp only
  rw [topCommWeight_def, resolvedRankMass_eq_rankMass_of_isRegularAgentState hreg sgn k j]
  have hρ : spatialMarginal μ =
      (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin d))) :=
    spatialMarginal_empiricalMeasureOfFintype _
  rw [hρ]

/-- A solution `(X, V)` of the $N$-agent topological Cucker–Smale system on an interval `I`:
`(X, V)` is continuous on `I`, `X` is differentiable on `interior I` with derivative `V`, the
state remains in $\mathcal{R} \cup \mathcal{S}_r^*$ on `interior I`, and `V` has right and left
derivatives matching the velocity-resolved rank fields. -/
def IsAgentTrajectory {N d : ℕ} (K : ℝ → ℝ) (I : Set ℝ)
    (X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ContinuousOn (fun t ↦ X t i) I ∧ ContinuousOn (fun t ↦ V t i) I) ∧
  (∀ i, ∀ t ∈ interior I, HasDerivAt (fun s ↦ X s i) (V t i) t) ∧
  (∀ t ∈ interior I, isRegularAgentState (X t) (V t) ∨ isIsoRankRegularStateExt (X t) (V t)) ∧
  (∀ i, ∀ t ∈ interior I,
    HasDerivWithinAt (fun s ↦ V s i) (resolvedAgentVelField K (X t) (V t) 1 i) (Ici t) t ∧
    HasDerivWithinAt (fun s ↦ V s i) (resolvedAgentVelField K (X t) (V t) (-1) i) (Iic t) t)

/-- Unfolding characterization of `IsAgentTrajectory`. -/
theorem isAgentTrajectory_iff {N d : ℕ} (K : ℝ → ℝ) (I : Set ℝ)
    (X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsAgentTrajectory K I X V ↔
      (∀ i, ContinuousOn (fun t ↦ X t i) I ∧ ContinuousOn (fun t ↦ V t i) I) ∧
      (∀ i, ∀ t ∈ interior I, HasDerivAt (fun s ↦ X s i) (V t i) t) ∧
      (∀ t ∈ interior I,
        isRegularAgentState (X t) (V t) ∨ isIsoRankRegularStateExt (X t) (V t)) ∧
      (∀ i, ∀ t ∈ interior I,
        HasDerivWithinAt (fun s ↦ V s i) (resolvedAgentVelField K (X t) (V t) 1 i) (Ici t) t ∧
        HasDerivWithinAt (fun s ↦ V s i) (resolvedAgentVelField K (X t) (V t) (-1) i) (Iic t) t) :=
  Iff.rfl

/-- At every time `t ∈ interior I` where `(X t, V t) ∈ ℛ`, `V · i` is two-sided differentiable
with derivative equal to `topCuckerSmaleField` on the empirical measure. -/
theorem IsAgentTrajectory.hasDerivAt_vel_of_isRegularAgentState {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {I : Set ℝ} {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAgentTrajectory K I X V) {t : ℝ} (ht : t ∈ interior I)
    (hreg : isRegularAgentState (X t) (V t)) (i : Fin N) :
    let μt := (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ (X t j, V t j) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    HasDerivAt (fun s ↦ V s i)
      (topCuckerSmaleField K (spatialMarginal μt) μt (X t i) (V t i)) t := by
  intro μt
  obtain ⟨hr, hl⟩ := htraj.2.2.2 i t ht
  rw [resolvedAgentVelField_eq_topCuckerSmaleField_of_isRegularAgentState K hreg 1 i] at hr
  rw [resolvedAgentVelField_eq_topCuckerSmaleField_of_isRegularAgentState K hreg (-1) i] at hl
  have hunion : HasDerivWithinAt (fun s ↦ V s i)
      (topCuckerSmaleField K (spatialMarginal μt) μt (X t i) (V t i)) (Iic t ∪ Ici t) t :=
    hl.union hr
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  exact hunion

private lemma inner_resolvedAgentVelField_nonpos_of_isMax {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    (X V : Fin N → EuclideanSpace ℝ (Fin d)) (sgn : ℝ) {i : Fin N}
    (hmax : ∀ j : Fin N, ‖V j‖ ≤ ‖V i‖) :
    inner ℝ (V i) (resolvedAgentVelField K X V sgn i) ≤ 0 := by
  rw [resolvedAgentVelField_def, inner_smul_right, inner_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  refine Finset.sum_nonpos fun j _ ↦ ?_
  rw [inner_smul_right, inner_sub_right]
  have hw : 0 ≤ resolvedWeightMatrix K X V sgn i j :=
    hK.nonneg (resolvedRankMass_mem_Icc X V sgn i j)
  have hcs : inner ℝ (V i) (V j) ≤ inner ℝ (V i) (V i) := by
    rw [real_inner_self_eq_norm_sq, sq]
    exact (real_inner_le_norm (V i) (V j)).trans
      (mul_le_mul_of_nonneg_left (hmax j) (norm_nonneg _))
  exact mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr hcs)

private lemma norm_agentVel_le_on_Ioo {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {I : Set ℝ} {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAgentTrajectory K I X V) {T Rv : ℝ} (hsub : Icc 0 T ⊆ I)
    (h0 : ∀ i, ‖V 0 i‖ ≤ Rv) {t : ℝ} (ht : t ∈ Ioo 0 T) (i : Fin N) :
    ‖V t i‖ ≤ Rv := by
  have hRv_nonneg : 0 ≤ Rv := (norm_nonneg (V 0 i)).trans (h0 i)
  by_contra hgt
  push Not at hgt
  let δ : ℝ := (‖V t i‖ ^ 2 - Rv ^ 2) / (2 * t)
  have hδ_pos : 0 < δ := by
    have hsq : Rv ^ 2 < ‖V t i‖ ^ 2 := by nlinarith
    exact div_pos (sub_pos.mpr hsq) (by linarith [ht.1])
  let g : ℝ → ℝ := fun s ↦ (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖V s j‖ ^ 2) - δ * s
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    refine ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn
    have hcont_j : ∀ j : Fin N, ContinuousOn (fun s ↦ ‖V s j‖ ^ 2) (Icc 0 t) := fun j ↦
      ((htraj.1 j).2.mono ((Icc_subset_Icc_right ht.2.le).trans hsub)).norm.pow 2
    have hgeneral : ∀ S : Finset (Fin N), ∀ hS : S.Nonempty,
        ContinuousOn (fun s ↦ S.sup' hS fun j ↦ ‖V s j‖ ^ 2) (Icc 0 t) := by
      intro S
      induction S using Finset.cons_induction_on with
      | empty => rintro ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
      | cons a S ha ih =>
        intro hS
        rcases S.eq_empty_or_nonempty with rfl | hSne
        · simpa using hcont_j a
        · have heq : (fun s ↦ (Finset.cons a S ha).sup' hS fun j ↦ ‖V s j‖ ^ 2) =
              fun s ↦ ‖V s a‖ ^ 2 ⊔ S.sup' hSne fun j ↦ ‖V s j‖ ^ 2 := by
            ext s; exact Finset.sup'_cons hSne (fun j ↦ ‖V s j‖ ^ 2)
          rw [heq]
          exact ContinuousOn.sup (hcont_j a) (ih hSne)
    exact hgeneral Finset.univ Finset.univ_nonempty
  obtain ⟨t_star, ht_star_mem, ht_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, ht.1.le⟩⟩ hg_cont
  have hgt_t : Rv ^ 2 < g t := by
    have hle_sup : ‖V t i‖ ^ 2 ≤
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖V t j‖ ^ 2 :=
      Finset.le_sup' (fun j ↦ ‖V t j‖ ^ 2) (Finset.mem_univ i)
    dsimp only [g, δ]
    have ht_ne : t ≠ 0 := ht.1.ne'
    have hcalc : ‖V t i‖ ^ 2 - (‖V t i‖ ^ 2 - Rv ^ 2) / (2 * t) * t =
        (‖V t i‖ ^ 2 + Rv ^ 2) / 2 := by field_simp [ht_ne]; ring
    linarith [show Rv ^ 2 < (‖V t i‖ ^ 2 + Rv ^ 2) / 2 by nlinarith]
  have hg0 : g 0 ≤ Rv ^ 2 := by
    dsimp only [g]
    rw [mul_zero, sub_zero, Finset.sup'_le_iff]
    intro j _
    nlinarith [h0 j, norm_nonneg (V 0 j)]
  have ht_star_ne0 : t_star ≠ 0 := by
    intro h0_eq
    have hle : g t ≤ g t_star := ht_star_max (⟨ht.1.le, le_rfl⟩ : t ∈ Icc 0 t)
    rw [h0_eq] at hle
    linarith
  have ht_star_int : t_star ∈ interior I := by
    have hmem_Ioo : t_star ∈ Ioo 0 T :=
      ⟨lt_of_le_of_ne ht_star_mem.1 (Ne.symm ht_star_ne0),
        lt_of_le_of_lt ht_star_mem.2 ht.2⟩
    exact interior_mono hsub (by rw [interior_Icc]; exact hmem_Ioo)
  obtain ⟨i_star, _, hi_star_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ‖V t_star j‖ ^ 2)
  have hmax_vel : ∀ j : Fin N, ‖V t_star j‖ ≤ ‖V t_star i_star‖ := by
    intro j
    have hsq : ‖V t_star j‖ ^ 2 ≤ ‖V t_star i_star‖ ^ 2 := by
      rw [← hi_star_eq]
      exact Finset.le_sup' (fun k ↦ ‖V t_star k‖ ^ 2) (Finset.mem_univ j)
    nlinarith [norm_nonneg (V t_star j), norm_nonneg (V t_star i_star)]
  have hleft_deriv : HasDerivWithinAt (fun s ↦ ‖V s i_star‖ ^ 2)
      (2 * inner ℝ (V t_star i_star)
        (resolvedAgentVelField K (X t_star) (V t_star) (-1) i_star)) (Iic t_star) t_star := by
    have hv := (htraj.2.2.2 i_star t_star ht_star_int).2
    have hinner : HasDerivWithinAt (fun s ↦ inner ℝ (V s i_star) (V s i_star))
        (inner ℝ (V t_star i_star) (resolvedAgentVelField K (X t_star) (V t_star) (-1) i_star) +
          inner ℝ (resolvedAgentVelField K (X t_star) (V t_star) (-1) i_star) (V t_star i_star))
        (Iic t_star) t_star := HasDerivWithinAt.inner ℝ hv hv
    simp_rw [real_inner_self_eq_norm_sq] at hinner
    refine hinner.congr_deriv ?_
    rw [real_inner_comm (resolvedAgentVelField K (X t_star) (V t_star) (-1) i_star)]
    ring
  have hderiv_nonpos :
      2 * inner ℝ (V t_star i_star)
        (resolvedAgentVelField K (X t_star) (V t_star) (-1) i_star) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (inner_resolvedAgentVelField_nonpos_of_isMax hK (X t_star) (V t_star) (-1) hmax_vel)
  have hlim_ge : δ ≤
      2 * inner ℝ (V t_star i_star)
        (resolvedAgentVelField K (X t_star) (V t_star) (-1) i_star) := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right] at hleft_deriv
    have ht_star_pos : 0 < t_star := lt_of_le_of_ne ht_star_mem.1 (Ne.symm ht_star_ne0)
    have hnhds : Ioo 0 t_star ∈ 𝓝[<] t_star := Ioo_mem_nhdsLT ht_star_pos
    have : (𝓝[<] t_star).NeBot := nhdsWithin_Iio_neBot le_rfl
    refine ge_of_tendsto hleft_deriv ?_
    filter_upwards [hnhds] with s hs
    have hs_mem : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le.trans ht_star_mem.2⟩
    have hgs : g s ≤ g t_star := ht_star_max hs_mem
    have hsup_s : ‖V s i_star‖ ^ 2 ≤
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖V s j‖ ^ 2 :=
      Finset.le_sup' (fun j ↦ ‖V s j‖ ^ 2) (Finset.mem_univ i_star)
    have hdiff : ‖V s i_star‖ ^ 2 - ‖V t_star i_star‖ ^ 2 ≤ δ * (s - t_star) := by
      dsimp only [g] at hgs
      rw [hi_star_eq] at hgs
      linarith
    rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hs.2)]
    linarith
  linarith

/-- **A priori velocity bound (``)**: under `StandingKernelAssumptions`, if
`‖V 0 i‖ ≤ Rv` for all `i`, then `‖V t i‖ ≤ Rv` for all `t ∈ Icc 0 T` and all `i`. -/
theorem norm_agentVel_le_of_isAgentTrajectory {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {I : Set ℝ} {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAgentTrajectory K I X V) {T Rv : ℝ} (hsub : Icc 0 T ⊆ I)
    (h0 : ∀ i, ‖V 0 i‖ ≤ Rv) {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin N) :
    ‖V t i‖ ≤ Rv := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact h0 i
  · rcases eq_or_lt_of_le ht.2 with rfl | htT
    · have hcont : ContinuousWithinAt (fun s ↦ ‖V s i‖) (Ioo 0 t) t :=
        ((htraj.1 i).2.mono hsub).norm.continuousWithinAt (⟨ht0.le, le_rfl⟩ : t ∈ Icc 0 t)
          |>.mono Ioo_subset_Icc_self
      have : (𝓝[Ioo 0 t] t).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsLT ht0]
        exact nhdsWithin_Iio_neBot le_rfl
      exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦
        norm_agentVel_le_on_Ioo hK htraj hsub h0 hs i)
    · exact norm_agentVel_le_on_Ioo hK htraj hsub h0 ⟨ht0, htT⟩ i

/-- Upper bound on the one-sided right derivative norm along `(a, b)` implies `LipschitzOnWith` on
`Icc a b` for continuous functions into a normed space. -/
theorem lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, ∃ f' : E, HasDerivWithinAt f f' (Ici t) t ∧ ‖f'‖ ≤ C) :
    LipschitzOnWith (Real.toNNReal C) f (Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · intro x hx y hy
    simp_all
  have hlip_Ioo : LipschitzOnWith (Real.toNNReal C) f (Ioo a b) := by
    rw [lipschitzOnWith_iff_norm_sub_le, Real.coe_toNNReal C hC]
    suffices hmono : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → ‖f y - f x‖ ≤ C * (y - x) by
      intro x hx y hy
      rcases le_total x y with hxy | hyx
      · rw [norm_sub_rev (f x) (f y), Real.norm_eq_abs, abs_sub_comm x y,
          abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact hmono x hx y hy hxy
      · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact hmono y hy x hx hyx
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hgoal : ‖f y - f x‖ ≤ (C + ε / (y - x)) * (y - x) := by
      let δ : ℝ := ε / (y - x)
      have hδ_pos : 0 < δ := div_pos hε (sub_pos.mpr hlt)
      let S : Set ℝ := {t ∈ Icc x y | ‖f t - f x‖ ≤ (C + δ) * (t - x)}
      have hxS : x ∈ S := ⟨⟨le_rfl, hlt.le⟩, by simp⟩
      have hS_closed : IsClosed S := by
        have hcont_xy : ContinuousOn f (Icc x y) :=
          hcont.mono (Icc_subset_Icc hx.1.le hy.2.le)
        exact isClosed_Icc.isClosed_le
          (hcont_xy.sub continuousOn_const).norm
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      have hS_bdd : BddAbove S := ⟨y, fun _ ht ↦ ht.1.2⟩
      let t_star : ℝ := sSup S
      have ht_star_mem : t_star ∈ S := hS_closed.csSup_mem ⟨x, hxS⟩ hS_bdd
      by_cases hty : t_star = y
      · rw [hty] at ht_star_mem
        exact ht_star_mem.2
      · exfalso
        have ht_lt_y : t_star < y := lt_of_le_of_ne ht_star_mem.1.2 hty
        have ht_Ioo : t_star ∈ Ioo a b :=
          ⟨lt_of_lt_of_le hx.1 ht_star_mem.1.1, lt_trans ht_lt_y hy.2⟩
        obtain ⟨f', hf', hf'_norm⟩ := hderiv t_star ht_Ioo
        rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left] at hf'
        have hev : ∀ᶠ s in 𝓝[>] t_star, ‖slope f t_star s - f'‖ < δ :=
          (Metric.tendsto_nhds.mp hf' δ hδ_pos).mono fun s hs ↦ by simpa [dist_eq_norm] using hs
        have hnhds_mem : Ioo t_star y ∈ 𝓝[>] t_star := Ioo_mem_nhdsGT ht_lt_y
        obtain ⟨s, hs_slope, hs_Ioo⟩ := (hev.and hnhds_mem).exists
        have hs_sub : ‖f s - f t_star‖ ≤ (C + δ) * (s - t_star) := by
          have hpos_s : 0 < s - t_star := sub_pos.mpr hs_Ioo.1
          rw [slope_def_module] at hs_slope
          have h1 : ‖(s - t_star)⁻¹ • (f s - f t_star)‖ ≤ ‖f'‖ + δ := by
            have := norm_sub_norm_le ((s - t_star)⁻¹ • (f s - f t_star)) f'
            linarith [hs_slope]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_s),
            inv_mul_le_iff₀ hpos_s] at h1
          nlinarith
        have hs_S : s ∈ S := by
          refine ⟨⟨ht_star_mem.1.1.trans hs_Ioo.1.le, hs_Ioo.2.le⟩, ?_⟩
          calc ‖f s - f x‖ = ‖(f s - f t_star) + (f t_star - f x)‖ := by rw [sub_add_sub_cancel]
            _ ≤ ‖f s - f t_star‖ + ‖f t_star - f x‖ := norm_add_le _ _
            _ ≤ (C + δ) * (s - t_star) + (C + δ) * (t_star - x) :=
                add_le_add hs_sub ht_star_mem.2
            _ = (C + δ) * (s - x) := by ring
        exact not_lt_of_ge (le_csSup hS_bdd hs_S) hs_Ioo.1
    have hne : y - x ≠ 0 := (sub_pos.mpr hlt).ne'
    have hcalc : (C + ε / (y - x)) * (y - x) = C * (y - x) + ε := by field_simp [hne]
    linarith
  rw [← closure_Ioo hab_lt.ne] at hcont ⊢
  exact hlip_Ioo.closure hcont

/-- **A priori velocity Lipschitz estimate (``)**: under
`StandingKernelAssumptions`, if `‖V 0 i‖ ≤ Rv` for all `i`, then `s ↦ V s i` is Lipschitz on
`Icc 0 T` with Lipschitz constant `2 * Rv * K 0`. -/
theorem lipschitzOnWith_agentVel_of_isAgentTrajectory {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {I : Set ℝ} {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAgentTrajectory K I X V) {T Rv : ℝ} (hT : 0 ≤ T) (hsub : Icc 0 T ⊆ I)
    (h0 : ∀ i, ‖V 0 i‖ ≤ Rv) (i : Fin N) :
    LipschitzOnWith (Real.toNNReal (2 * Rv * K 0)) (fun s ↦ V s i) (Icc 0 T) := by
  have hRv : 0 ≤ Rv := (norm_nonneg (V 0 i)).trans (h0 i)
  have hK0 : 0 ≤ K 0 := hK.nonneg ⟨le_rfl, zero_le_one⟩
  refine lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hT
    (mul_nonneg (mul_nonneg zero_le_two hRv) hK0) ((htraj.1 i).2.mono hsub) fun t ht ↦ ?_
  have ht_int : t ∈ interior I := interior_mono hsub (by rw [interior_Icc]; exact ht)
  refine ⟨resolvedAgentVelField K (X t) (V t) 1 i, (htraj.2.2.2 i t ht_int).1, ?_⟩
  rw [resolvedAgentVelField_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
    (Nat.cast_nonneg _))]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, resolvedWeightMatrix K (X t) (V t) 1 i j • (V t j - V t i)‖
      ≤ (N : ℝ)⁻¹ * ∑ j : Fin N,
          ‖resolvedWeightMatrix K (X t) (V t) 1 i j • (V t j - V t i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, K 0 * (2 * Rv) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (inv_nonneg.mpr hN_pos.le)
        have hrm := resolvedRankMass_mem_Icc (X t) (V t) 1 i j
        have hw0 : 0 ≤ resolvedWeightMatrix K (X t) (V t) 1 i j := hK.nonneg hrm
        have hwK : resolvedWeightMatrix K (X t) (V t) 1 i j ≤ K 0 := hK.le_zero hrm
        have hvel_j := norm_agentVel_le_of_isAgentTrajectory hK htraj hsub h0
          (Ioo_subset_Icc_self ht) j
        have hvel_i := norm_agentVel_le_of_isAgentTrajectory hK htraj hsub h0
          (Ioo_subset_Icc_self ht) i
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
        exact mul_le_mul hwK ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hK0
    _ = 2 * Rv * K 0 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

/-- **A priori position Lipschitz estimate (``)**: under
`StandingKernelAssumptions`, if `‖V 0 i‖ ≤ Rv` for all `i`, then `s ↦ X s i` is `Rv`-Lipschitz on
`Icc 0 T`. -/
theorem lipschitzOnWith_agentPos_of_isAgentTrajectory {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {I : Set ℝ} {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAgentTrajectory K I X V) {T Rv : ℝ} (hT : 0 ≤ T) (hsub : Icc 0 T ⊆ I)
    (h0 : ∀ i, ‖V 0 i‖ ≤ Rv) (i : Fin N) :
    LipschitzOnWith (Real.toNNReal Rv) (fun s ↦ X s i) (Icc 0 T) := by
  refine lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hT
    ((norm_nonneg (V 0 i)).trans (h0 i)) ((htraj.1 i).1.mono hsub) fun t ht ↦ ?_
  have ht_int : t ∈ interior I := interior_mono hsub (by rw [interior_Icc]; exact ht)
  exact ⟨V t i, (htraj.2.1 i t ht_int).hasDerivWithinAt,
    norm_agentVel_le_of_isAgentTrajectory hK htraj hsub h0 (Ioo_subset_Icc_self ht) i⟩

/-- **A priori position support bound (``)**: under `StandingKernelAssumptions`,
if `‖X 0 i‖ ≤ Rx` and `‖V 0 i‖ ≤ Rv` for all `i`, then `‖X t i‖ ≤ Rx + t * Rv` for all
`t ∈ Icc 0 T`. -/
theorem norm_agentPos_le_of_isAgentTrajectory {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {I : Set ℝ} {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAgentTrajectory K I X V) {T Rx Rv : ℝ} (hsub : Icc 0 T ⊆ I)
    (hX0 : ∀ i, ‖X 0 i‖ ≤ Rx) (hV0 : ∀ i, ‖V 0 i‖ ≤ Rv) {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin N) :
    ‖X t i‖ ≤ Rx + t * Rv := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hlip := lipschitzOnWith_agentPos_of_isAgentTrajectory hK htraj hT hsub hV0 i
  have hdist := hlip.dist_le_mul t ht 0 ⟨le_rfl, hT⟩
  rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg ht.1,
    Real.coe_toNNReal Rv ((norm_nonneg (V 0 i)).trans (hV0 i)), mul_comm] at hdist
  calc ‖X t i‖ = ‖X 0 i + (X t i - X 0 i)‖ := by rw [add_sub_cancel]
    _ ≤ ‖X 0 i‖ + ‖X t i - X 0 i‖ := norm_add_le _ _
    _ ≤ Rx + t * Rv := add_le_add (hX0 i) hdist

end TrajectoryAndAPrioriBounds


end Papers.arxiv_2110_08099
