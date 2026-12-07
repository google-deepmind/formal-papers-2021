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

public import Papers.arxiv_2110_08099.AgentLocalFlow

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Section 3: Flow Jacobian ODE (`\eqref{Jacobian}`) and Joint Local Lipschitz Flow

This module formalizes two core components of Section 3 (`main.tex:847-870`) in
Benedetto–Caglioti–Rossi (`arXiv:2110.08099v2`):

1. **Exact Jacobian ODE on the regular locus (`gammaN`,
   `sum_resolvedWeightMatrix_eq_gammaN_of_isRegularAgentState`,
   `trace_agentLinearFieldCLM_eq_of_isRegularAgentState`,
   `det_exp_smul_agentLinearFieldCLM_of_isRegularAgentState`,
   `hasDerivAt_det_exp_smul_agentLinearFieldCLM_of_isRegularAgentState`,
   `exists_localFlow_jacobian_ode_of_isRegularAgentState`, ``)**:
   for every regular configuration $(X, V) \in \mathcal{R}$,
   $$\frac{d}{dt} J(t) = -\left(\frac{d}{N} \sum_{i \ne j} p_{ij}\right) J(t)
     = -d N \gamma_N J(t), \qquad
     \gamma_N := \frac{1}{N} \sum_{n=2}^N K(n / N).$$
2. **Trajectory gluing, uniqueness, time-reversal, and right-endpoint continuation on
   $\mathcal{R} \cup \mathcal{S}_r^*$ (`IsAgentTrajectory.shift`, `IsAgentTrajectory.time_rev`,
   `eventually_right_const_weights_of_isAgentTrajectory`, `agentTrajectory_unique_on_Ioo`,
   `agentTrajectory_glue_Ioo`, `agentTrajectory_extend_right_of_tendsto`)**:
   agent trajectories are invariant under time shifts and `(t ↦ X(-t), t ↦ -V(-t), K ↦ -K)`
   reversal, uniquely determined on open intervals, gluable on overlaps, and extendable past any
   finite right endpoint whose left limit lies in $\mathcal{R} \cup \mathcal{S}_r^*$.

## Main declarations

* `gammaN`, `gammaN_def`
* `sum_resolvedWeightMatrix_eq_gammaN_of_isRegularAgentState`
* `trace_agentLinearFieldCLM_eq_of_isRegularAgentState`
* `det_exp_smul_agentLinearFieldCLM_of_isRegularAgentState`,
  `hasDerivAt_det_exp_smul_agentLinearFieldCLM_of_isRegularAgentState`,
  `exists_localFlow_jacobian_ode_of_isRegularAgentState`
* `IsAgentTrajectory.shift`, `IsAgentTrajectory.time_rev`,
  `eventually_right_const_weights_of_isAgentTrajectory`,
  `agentTrajectory_unique_on_Ioo`, `agentTrajectory_glue_Ioo`,
  `agentTrajectory_extend_right_of_tendsto`

## Source correspondence

* Section 3, Eq. `(3.2)` (`main.tex:859-868`, ``):
  `Papers.arxiv_2110_08099.gammaN`,
  `Papers.arxiv_2110_08099.sum_resolvedWeightMatrix_eq_gammaN_of_isRegularAgentState`,
  `Papers.arxiv_2110_08099.exists_localFlow_jacobian_ode_of_isRegularAgentState`.
* Section 3, Lemma 3.1 continuation (`main.tex:847-856`, ``):
  `Papers.arxiv_2110_08099.agentTrajectory_unique_on_Ioo`,
  `Papers.arxiv_2110_08099.agentTrajectory_extend_right_of_tendsto`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev AgentPos (N d : ℕ) := Fin N → Space d
private abbrev AgentState (N d : ℕ) := AgentPos N d × AgentPos N d

/-! ### 1. Discrete Damping Rate `\gamma_N` and Flow Jacobian ODE `\eqref{Jacobian}` -/
section JacobianODE

/-- Discrete topological damping rate
$\gamma_N := \frac{1}{N} \sum_{n=2}^N K(n / N)$ (`main.tex:867`). -/
def gammaN (K : ℝ → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 2 N, K ((n : ℝ) / N)

/-- Defining equation for `gammaN`. -/
theorem gammaN_def (K : ℝ → ℝ) (N : ℕ) :
    gammaN K N = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 2 N, K ((n : ℝ) / N) := rfl

/-- On the regular locus $\mathcal{R}$, for each agent $i$ the off-diagonal communication weights
permute $\{K(2/N), \dots, K(N/N)\}$, so $\sum_{j \ne i} p_{ij} = N \gamma_N$. -/
theorem sum_resolvedWeightMatrix_eq_gammaN_of_isRegularAgentState {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {X V : Fin N → EuclideanSpace ℝ (Fin d)} (hreg : isRegularAgentState X V)
    (sgn : ℝ) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, resolvedWeightMatrix K X V sgn i j =
      (N : ℝ) * gammaN K N := by
  classical
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [gammaN_def, mul_inv_cancel_left₀ hN_pos.ne']
  let S : Finset (Fin N) := Finset.univ.erase i
  have hS_card : S.card = N - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ i)]
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) with hN1 | hN2
  · have hS_emp : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hIcc_emp : Finset.Icc 2 N = ∅ := by rw [← hN1]; decide
    change ∑ j ∈ S, resolvedWeightMatrix K X V sgn i j = _
    rw [hS_emp, hIcc_emp, Finset.sum_empty, Finset.sum_empty]
  · let rk (j : Fin N) : ℕ := 2 + (S.filter fun m ↦ dist (X m) (X i) < dist (X j) (X i)).card
    have hw_eq : ∀ j ∈ S, resolvedWeightMatrix K X V sgn i j = K ((rk j : ℝ) / N) := by
      intro j hjS
      have hji : j ≠ i := Finset.ne_of_mem_erase hjS
      simp only [resolvedWeightMatrix_def, resolvedRankMass_def]
      congr 2
      have hfilt_eq :
          (Finset.univ.filter fun m : Fin N ↦
            dist (X m) (X i) < dist (X j) (X i) ∨
            (dist (X m) (X i) = dist (X j) (X i) ∧
              (m = i ∨ m = j ∨
                sgn * inner ℝ (V m - V i) ((dist (X m) (X i))⁻¹ • (X m - X i)) ≤
                  sgn * inner ℝ (V j - V i) ((dist (X j) (X i))⁻¹ • (X j - X i))))) =
          insert i (insert j (S.filter fun m ↦ dist (X m) (X i) < dist (X j) (X i))) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S,
          Finset.mem_erase]
        by_cases hmi : m = i
        · subst hmi
          simp only [dist_self, true_or, iff_true]
          rcases lt_or_eq_of_le (dist_nonneg (x := X j) (y := X m)) with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, trivial⟩
        · by_cases hmj : m = j
          · subst hmj; simp
          · simp only [hmi, hmj, false_or, ne_eq, not_false_eq_true, true_and]
            constructor
            · rintro (hlt | ⟨heq, _⟩)
              · exact hlt
              · exact absurd heq (hreg m j i hmj hmi hji)
            · exact Or.inl
      have hi_not : i ∉ insert j (S.filter fun m ↦ dist (X m) (X i) < dist (X j) (X i)) := by
        simp [S, hji.symm]
      have hj_not : j ∉ S.filter fun m ↦ dist (X m) (X i) < dist (X j) (X i) := by simp
      have hcard :
          (insert i (insert j (S.filter fun m ↦ dist (X m) (X i) < dist (X j) (X i)))).card =
            rk j := by
        rw [Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_not]
        dsimp only [rk]; omega
      rw [hfilt_eq, hcard]
    have hrk_mem : ∀ j ∈ S, rk j ∈ Finset.Icc 2 N := by
      intro j hjS
      rw [Finset.mem_Icc]
      refine ⟨Nat.le_add_right 2 _, ?_⟩
      have hsub : (S.filter fun m ↦ dist (X m) (X i) < dist (X j) (X i)) ⊆ S.erase j := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_erase] at hm ⊢
        exact ⟨fun hmj ↦ (hmj ▸ hm.2).false, hm.1⟩
      have hc1 := Finset.card_le_card hsub
      have hc2 : (S.erase j).card = N - 2 := by
        rw [Finset.card_erase_of_mem hjS, hS_card]; omega
      dsimp only [rk]; omega
    have hrk_inj : Set.InjOn rk (S : Set (Fin N)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have hd_ne := hreg j₁ j₂ i hne (Finset.ne_of_mem_erase hj₁) (Finset.ne_of_mem_erase hj₂)
      have hlt_card {a b : Fin N} (ha : a ∈ S)
          (hlt : dist (X a) (X i) < dist (X b) (X i)) : rk a < rk b := by
        dsimp only [rk]
        refine Nat.add_lt_add_left (Finset.card_lt_card ?_) 2
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun m hm ↦ ?_, fun hset_eq ↦ ?_⟩
        · simp only [Finset.mem_filter] at hm ⊢
          exact ⟨hm.1, hm.2.trans hlt⟩
        · have ha_rhs : a ∈ S.filter fun m ↦ dist (X m) (X i) < dist (X b) (X i) :=
            Finset.mem_filter.mpr ⟨ha, hlt⟩
          rw [← hset_eq, Finset.mem_filter] at ha_rhs
          exact (lt_irrefl _ ha_rhs.2).elim
      rcases lt_or_gt_of_ne hd_ne with h12 | h21
      · exact (hlt_card hj₁ h12).ne heq
      · exact (hlt_card hj₂ h21).ne' heq
    have himg_eq : S.image rk = Finset.Icc 2 N := by
      refine Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_
      · obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hn
        exact hrk_mem j hjS
      · rw [Finset.card_image_of_injOn hrk_inj, hS_card, Nat.card_Icc]; omega
    change ∑ j ∈ S, resolvedWeightMatrix K X V sgn i j = _
    rw [Finset.sum_congr rfl hw_eq, ← himg_eq, Finset.sum_image hrk_inj]

/-- On the regular locus $\mathcal{R}$, the trace of the $N$-agent linear generator equals
$-d N \gamma_N$. -/
theorem trace_agentLinearFieldCLM_eq_of_isRegularAgentState {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {X V : Fin N → EuclideanSpace ℝ (Fin d)} (hreg : isRegularAgentState X V)
    (sgn : ℝ) :
    LinearMap.trace ℝ
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
      (agentLinearFieldCLM (d := d) (resolvedWeightMatrix K X V sgn)).toLinearMap =
      -(d : ℝ) * (N : ℝ) * gammaN K N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [trace_agentLinearFieldCLM]
  simp_rw [sum_resolvedWeightMatrix_eq_gammaN_of_isRegularAgentState K hreg sgn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_pos.ne']

/-- Exact Jacobian determinant $J(t) = \exp(-d N \gamma_N t)$ of the local linear agent flow on
$\mathcal{R}$ (``, `main.tex:863-868`). -/
theorem det_exp_smul_agentLinearFieldCLM_of_isRegularAgentState {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {X V : Fin N → EuclideanSpace ℝ (Fin d)} (hreg : isRegularAgentState X V)
    (sgn t : ℝ) :
    (NormedSpace.exp
      (t • agentLinearFieldCLM (d := d) (resolvedWeightMatrix K X V sgn))).toLinearMap.det =
      Real.exp (-(d : ℝ) * (N : ℝ) * gammaN K N * t) := by
  rw [continuousLinearMap_det_exp_smul,
    trace_agentLinearFieldCLM_eq_of_isRegularAgentState K hreg sgn]
  ring_nf

/-- Differential form of Eq. `(3.2)` (``, `main.tex:863-865`):
$\frac{d}{dt} J(t) = -d N \gamma_N J(t)$ on $\mathcal{R}$. -/
theorem hasDerivAt_det_exp_smul_agentLinearFieldCLM_of_isRegularAgentState {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {X V : Fin N → EuclideanSpace ℝ (Fin d)} (hreg : isRegularAgentState X V)
    (sgn t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (NormedSpace.exp
        (s • agentLinearFieldCLM (d := d) (resolvedWeightMatrix K X V sgn))).toLinearMap.det)
      (-(d : ℝ) * (N : ℝ) * gammaN K N *
        (NormedSpace.exp
          (t • agentLinearFieldCLM (d := d) (resolvedWeightMatrix K X V sgn))).toLinearMap.det)
      t := by
  simpa only [trace_agentLinearFieldCLM_eq_of_isRegularAgentState K hreg sgn] using
    hasDerivAt_det_exp_smul
      (agentLinearFieldCLM (d := d) (resolvedWeightMatrix K X V sgn)) t

/-- **Section 3 Jacobian ODE (``, `main.tex:859-868`)**: around any
$(X_0, V_0) \in \mathcal{R}$, there exist $\tau > 0$ and an open neighborhood $U \subseteq
\mathcal{R}$ such that the local $N$-agent flow $\Phi_t(z)$ is smooth on $(-\tau, \tau) \times U$
and its spatial Fréchet Jacobian $J(z, t) := \det(D_z \Phi_t(z))$ satisfies both identities of
Eq. `(3.2)`:
$$\frac{d}{dt} J(z, t)
  = -\left(\frac{d}{N} \sum_{i} \sum_{j \ne i} p_{ij}(z)\right) J(z, t)
  = -d N \gamma_N J(z, t), \qquad
  J(z, t) = \exp(-d N \gamma_N t).$$ -/
theorem exists_localFlow_jacobian_ode_of_isRegularAgentState {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hreg₀ : isRegularAgentState X₀ V₀) :
    ∃ (τ : ℝ) (U : Set ((Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d))))
      (Φ : ℝ → ((Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d))) →
        (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))),
      0 < τ ∧ IsOpen U ∧ (X₀, V₀) ∈ U ∧
      (∀ z ∈ U, isRegularAgentState z.1 z.2) ∧
      (∀ z ∈ U, IsAgentTrajectory K (Ioo (-τ) τ)
        (fun t ↦ (Φ t z).1) (fun t ↦ (Φ t z).2) ∧ Φ 0 z = z) ∧
      ∀ z ∈ U, ∀ t ∈ Ioo (-τ) τ,
        let J := fun s : ℝ ↦ (fderiv ℝ (Φ s) z).det
        J t = Real.exp (-(d : ℝ) * (N : ℝ) * gammaN K N * t) ∧
        HasDerivAt J
          (-((d : ℝ) * (N : ℝ)⁻¹ *
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              resolvedWeightMatrix K z.1 z.2 1 i j) * J t) t ∧
        HasDerivAt J (-(d : ℝ) * (N : ℝ) * gammaN K N * J t) t := by
  classical
  obtain ⟨τ, U, w, hτ_pos, hU_open, hz₀_U, hU_reg, _, hU_traj⟩ :=
    exists_smooth_localFlow_of_isRegularAgentState K hreg₀
  let A := agentLinearFieldCLM (d := d) w
  let Φ (t : ℝ) (z : AgentState N d) : AgentState N d := NormedSpace.exp (t • A) z
  have hJ_fn (z : AgentState N d) :
      (fun s : ℝ ↦ (fderiv ℝ (Φ s) z).det) =
        fun s : ℝ ↦ (NormedSpace.exp (s • A)).toLinearMap.det := by
    ext s
    dsimp only [Φ]
    rw [(NormedSpace.exp (s • A)).fderiv]
  have htr_w :
      LinearMap.trace ℝ (AgentState N d) A.toLinearMap = -(d : ℝ) * (N : ℝ) * gammaN K N := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [trace_agentLinearFieldCLM]; simp
    · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open (X₀, V₀) hz₀_U
      let e₀ : Space d := EuclideanSpace.single ⟨0, hd_pos⟩ 1
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      let ε : ℝ := r / 2
      have hε_pos : 0 < ε := half_pos hr_pos
      have h0_int : (0 : ℝ) ∈ interior (Ioo (-τ) τ) := by
        rw [interior_Ioo]; exact ⟨neg_lt_zero.mpr hτ_pos, hτ_pos⟩
      have hvel_at_zero (z : AgentState N d) (hz : z ∈ U) (i : Fin N) :
          (A z).2 i = resolvedAgentVelField K z.1 z.2 1 i := by
        let hproj : AgentState N d →L[ℝ] Space d :=
          (ContinuousLinearMap.proj (R := ℝ) i).comp
            (ContinuousLinearMap.snd ℝ (AgentPos N d) (AgentPos N d))
        have hd1 : HasDerivWithinAt (fun s : ℝ ↦ (Φ s z).2 i) ((A z).2 i) (Ici 0) 0 := by
          have hd := hproj.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_apply A z 0)
          rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hd
          exact (by simpa [Φ, hproj, Function.comp_def] using hd :
            HasDerivAt (fun s : ℝ ↦ (Φ s z).2 i) ((A z).2 i) 0).hasDerivWithinAt
        have hd2 : HasDerivWithinAt (fun s : ℝ ↦ (Φ s z).2 i)
            (resolvedAgentVelField K z.1 z.2 1 i) (Ici 0) 0 := by
          simpa [Φ] using (hU_traj z hz).2.2.2 i 0 h0_int |>.1
        exact (hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
          (hd2.derivWithin (uniqueDiffWithinAt_Ici 0))
      have hw_off (i : Fin N) (j : Fin N) (hji : j ≠ i) :
          w i j = resolvedWeightMatrix K X₀ V₀ 1 i j := by
        let δV : AgentPos N d := Pi.single j (ε • e₀)
        let z' : AgentState N d := (X₀, V₀ + δV)
        have hz'_U : z' ∈ U := by
          refine hr_ball ?_
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
            add_sub_cancel_left]
          have hle_ε : ‖δV‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε_pos.le).mpr fun m ↦ by
            by_cases hmj : m = j
            · subst hmj; simp [δV, norm_smul, abs_of_pos hε_pos, he₀_norm]
            · simp [δV, hmj, hε_pos.le]
          exact hle_ε.trans_lt (half_lt_self hr_pos)
        have h1 := hvel_at_zero z' hz'_U i
        have h0 := hvel_at_zero (X₀, V₀) hz₀_U i
        have hw_z' : resolvedWeightMatrix K X₀ (V₀ + δV) 1 = resolvedWeightMatrix K X₀ V₀ 1 := by
          have hreg_z' : isRegularAgentState X₀ (V₀ + δV) := hreg₀
          ext a b
          simp only [resolvedWeightMatrix_def,
            resolvedRankMass_eq_rankMass_of_isRegularAgentState hreg₀,
            resolvedRankMass_eq_rankMass_of_isRegularAgentState hreg_z']
        have hdiff_lhs : (A (X₀, V₀ + δV)).2 i - (A (X₀, V₀)).2 i =
            (N : ℝ)⁻¹ • (w i j • (ε • e₀)) := by
          have hlin : A (X₀, V₀ + δV) - A (X₀, V₀) = A (0, δV) := by
            rw [← map_sub]; congr 1; ext <;> simp
          have h2 := congrArg (fun p : AgentState N d ↦ p.2 i) hlin
          dsimp only [A] at h2
          change ((agentLinearFieldCLM w) (X₀, V₀ + δV) -
            (agentLinearFieldCLM w) (X₀, V₀)).2 i = _
          rw [h2, agentLinearFieldCLM_apply]
          dsimp only
          congr 1
          rw [Finset.sum_eq_single j]
          · simp [δV, hji.symm]
          · intro m _ hmj
            have hmi : i ≠ j := hji.symm
            simp [δV, hmj, hmi]
          · intro hj_abs; exact absurd (Finset.mem_univ j) hj_abs
        have hdiff_rhs :
            resolvedAgentVelField K X₀ (V₀ + δV) 1 i - resolvedAgentVelField K X₀ V₀ 1 i =
              (N : ℝ)⁻¹ • (resolvedWeightMatrix K X₀ V₀ 1 i j • (ε • e₀)) := by
          rw [resolvedAgentVelField_def, resolvedAgentVelField_def, hw_z', ← smul_sub,
            ← Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_eq_single j]
          · simp [δV, hji.symm, smul_sub]
          · intro m _ hmj
            have hmi : i ≠ j := hji.symm
            simp [δV, hmj, hmi]
          · intro hj_abs; exact absurd (Finset.mem_univ j) hj_abs
        dsimp only [z'] at h1
        have heq_vec : (N : ℝ)⁻¹ • (w i j • (ε • e₀)) =
            (N : ℝ)⁻¹ • (resolvedWeightMatrix K X₀ V₀ 1 i j • (ε • e₀)) := by
          rw [← hdiff_lhs, h1, h0, hdiff_rhs]
        have hN_ne : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
        have he₀_ne : e₀ ≠ 0 := by intro h0e; rw [h0e, norm_zero] at he₀_norm; norm_num at he₀_norm
        have hsm1 := smul_right_injective (Space d) hN_ne heq_vec
        rw [smul_smul, smul_smul] at hsm1
        have hsm2 := smul_left_injective ℝ he₀_ne hsm1
        exact mul_right_cancel₀ hε_pos.ne' hsm2
      rw [trace_agentLinearFieldCLM]
      have hsum_eq : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, w i j) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, resolvedWeightMatrix K X₀ V₀ 1 i j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
          hw_off i j (Finset.ne_of_mem_erase hj)
      rw [hsum_eq, ← trace_agentLinearFieldCLM,
        trace_agentLinearFieldCLM_eq_of_isRegularAgentState K hreg₀ 1]
  refine ⟨τ, U, Φ, hτ_pos, hU_open, hz₀_U, hU_reg, fun z hz ↦ ⟨hU_traj z hz, by simp [Φ]⟩,
    fun z hz t _ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum_z : -((d : ℝ) * (N : ℝ)⁻¹ *
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, resolvedWeightMatrix K z.1 z.2 1 i j) =
      -(d : ℝ) * (N : ℝ) * gammaN K N := by
    simp_rw [sum_resolvedWeightMatrix_eq_gammaN_of_isRegularAgentState K (hU_reg z hz) 1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hJt : (fderiv ℝ (Φ t) z).det = (NormedSpace.exp (t • A)).toLinearMap.det :=
    congrFun (hJ_fn z) t
  dsimp only
  rw [hJ_fn z, hJt]
  have hdet_t : (NormedSpace.exp (t • A)).toLinearMap.det =
      Real.exp (-(d : ℝ) * (N : ℝ) * gammaN K N * t) := by
    rw [continuousLinearMap_det_exp_smul, htr_w]
    ring_nf
  have hd_t : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)).toLinearMap.det)
      (-(d : ℝ) * (N : ℝ) * gammaN K N * (NormedSpace.exp (t • A)).toLinearMap.det) t := by
    simpa only [htr_w] using hasDerivAt_det_exp_smul A t
  refine ⟨hdet_t, ?_, hd_t⟩
  rwa [hsum_z]

end JacobianODE

/-! ### 2. Shift, Time-Reversal, Uniqueness, and Gluing of Agent Trajectories -/
section TrajectoryOperations

/-- Time-translation invariance of `IsAgentTrajectory`. -/
theorem IsAgentTrajectory.shift {N d : ℕ} {K : ℝ → ℝ} {I : Set ℝ}
    {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (htraj : IsAgentTrajectory K I X V) (t₀ : ℝ) :
    IsAgentTrajectory K ((fun s ↦ t₀ + s) ⁻¹' I)
      (fun s ↦ X (t₀ + s)) (fun s ↦ V (t₀ + s)) := by
  have hsh_cont : Continuous (fun s : ℝ ↦ t₀ + s) := continuous_const.add continuous_id
  have hsh_open : IsOpenMap (fun s : ℝ ↦ t₀ + s) := isOpenMap_add_left t₀
  have hint_sub : interior ((fun s ↦ t₀ + s) ⁻¹' I) ⊆ (fun s ↦ t₀ + s) ⁻¹' interior I :=
    fun s hs ↦ by
      rw [mem_preimage]
      exact interior_maximal ((image_mono interior_subset).trans (image_preimage_subset _ _))
        (hsh_open _ isOpen_interior) ⟨s, hs, rfl⟩
  rw [isAgentTrajectory_iff]
  refine ⟨fun i ↦ ⟨(htraj.1 i).1.comp hsh_cont.continuousOn (mapsTo_preimage _ _),
      (htraj.1 i).2.comp hsh_cont.continuousOn (mapsTo_preimage _ _)⟩,
    fun i s hs ↦ ?_, fun s hs ↦ htraj.2.2.1 (t₀ + s) (hint_sub hs), fun i s hs ↦ ?_⟩
  · have hd_t : HasDerivAt (fun u : ℝ ↦ t₀ + u) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₀
    simpa [Function.comp_def, one_smul] using
      HasDerivAt.scomp s (htraj.2.1 i (t₀ + s) (hint_sub hs)) hd_t
  · obtain ⟨hr, hl⟩ := htraj.2.2.2 i (t₀ + s) (hint_sub hs)
    have hd_t : HasDerivAt (fun u : ℝ ↦ t₀ + u) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₀
    have hmr : MapsTo (fun u : ℝ ↦ t₀ + u) (Ici s) (Ici (t₀ + s)) :=
      fun u (hu : s ≤ u) ↦ by rw [mem_Ici]; linarith
    have hml : MapsTo (fun u : ℝ ↦ t₀ + u) (Iic s) (Iic (t₀ + s)) :=
      fun u (hu : u ≤ s) ↦ by rw [mem_Iic]; linarith
    exact ⟨by simpa [Function.comp_def, one_smul] using
        HasDerivWithinAt.scomp s hr hd_t.hasDerivWithinAt hmr,
      by simpa [Function.comp_def, one_smul] using
        HasDerivWithinAt.scomp s hl hd_t.hasDerivWithinAt hml⟩

private lemma resolvedRankMass_neg_vel {N d : ℕ}
    (X V : AgentPos N d) (sgn : ℝ) (k j : Fin N) :
    resolvedRankMass X (-V) sgn k j = resolvedRankMass X V (-sgn) k j := by
  rw [resolvedRankMass_def, resolvedRankMass_def]
  congr 3
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
  have h1 : -V i - -V k = -(V i - V k) := by abel
  have h2 : -V j - -V k = -(V j - V k) := by abel
  rw [h1, h2, inner_neg_left, inner_neg_left]
  have hmul1 : sgn * -inner ℝ (V i - V k) ((dist (X i) (X k))⁻¹ • (X i - X k)) =
      (-sgn) * inner ℝ (V i - V k) ((dist (X i) (X k))⁻¹ • (X i - X k)) := by ring
  have hmul2 : sgn * -inner ℝ (V j - V k) ((dist (X j) (X k))⁻¹ • (X j - X k)) =
      (-sgn) * inner ℝ (V j - V k) ((dist (X j) (X k))⁻¹ • (X j - X k)) := by ring
  rw [hmul1, hmul2]

private lemma resolvedAgentVelField_neg_vel {N d : ℕ} (K : ℝ → ℝ)
    (X V : AgentPos N d) (sgn : ℝ) (i : Fin N) :
    resolvedAgentVelField (-K) X (-V) sgn i = resolvedAgentVelField K X V (-sgn) i := by
  rw [resolvedAgentVelField_def, resolvedAgentVelField_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [resolvedWeightMatrix_def, resolvedRankMass_neg_vel, Pi.neg_apply]
  rw [show -V j - -V i = -(V j - V i) by abel, neg_smul, smul_neg, neg_neg]

private lemma isRegularOrIsoRankExt_neg_vel {N d : ℕ} (X V : AgentPos N d) :
    (isRegularAgentState X (-V) ∨ isIsoRankRegularStateExt X (-V)) ↔
      (isRegularAgentState X V ∨ isIsoRankRegularStateExt X V) := by
  simp only [isRegularAgentState_iff, isIsoRankRegularStateExt_iff, isIsoRankState_iff,
    Pi.neg_apply]
  have hneg_sub (a b : Fin N) : -V a - -V b = -(V a - V b) := by abel
  refine or_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun k ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        imp_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_))
  rw [hneg_sub i k, hneg_sub j k, inner_neg_left, inner_neg_left, neg_inj.ne]

/-- Exact time-reversal involution `(t ↦ X (-t), t ↦ -V (-t))` between `IsAgentTrajectory K` on
`(a, b)` and `IsAgentTrajectory (-K)` on `(-b, -a)`. -/
theorem IsAgentTrajectory.time_rev {N d : ℕ} {K : ℝ → ℝ} {a b : ℝ}
    {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAgentTrajectory K (Ioo a b) X V) :
    IsAgentTrajectory (-K) (Ioo (-b) (-a)) (fun t ↦ X (-t)) (fun t ↦ -V (-t)) := by
  have hneg_maps : MapsTo Neg.neg (Ioo (-b) (-a)) (Ioo a b) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [isAgentTrajectory_iff, interior_Ioo]
  refine ⟨fun i ↦ ⟨(htraj.1 i).1.comp continuous_neg.continuousOn hneg_maps,
      ((htraj.1 i).2.comp continuous_neg.continuousOn hneg_maps).neg⟩,
    fun i t ht ↦ ?_, fun t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · have ht' : -t ∈ interior (Ioo a b) := by rw [interior_Ioo]; exact hneg_maps ht
    have hd_neg : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) t := (hasDerivAt_id t).neg
    simpa [Function.comp_def] using HasDerivAt.scomp t (htraj.2.1 i (-t) ht') hd_neg
  · have ht' : -t ∈ interior (Ioo a b) := by rw [interior_Ioo]; exact hneg_maps ht
    exact (isRegularOrIsoRankExt_neg_vel (X (-t)) (V (-t))).mpr (htraj.2.2.1 (-t) ht')
  · have ht' : -t ∈ interior (Ioo a b) := by rw [interior_Ioo]; exact hneg_maps ht
    obtain ⟨hr, hl⟩ := htraj.2.2.2 i (-t) ht'
    have hd_neg : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) t := (hasDerivAt_id t).neg
    have hmr : MapsTo (fun s : ℝ ↦ -s) (Ici t) (Iic (-t)) :=
      fun s (hs : t ≤ s) ↦ neg_le_neg hs
    have hml : MapsTo (fun s : ℝ ↦ -s) (Iic t) (Ici (-t)) :=
      fun s (hs : s ≤ t) ↦ neg_le_neg hs
    have hcomp_r := (HasDerivWithinAt.scomp t hl hd_neg.hasDerivWithinAt hmr).fun_neg
    have hcomp_l := (HasDerivWithinAt.scomp t hr hd_neg.hasDerivWithinAt hml).fun_neg
    rw [resolvedAgentVelField_neg_vel, resolvedAgentVelField_neg_vel, neg_neg]
    exact ⟨by simpa [Function.comp_def] using hcomp_r,
      by simpa [Function.comp_def] using hcomp_l⟩

private lemma eq_zero_of_linear_deriv_on_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →L[ℝ] E) {a b : ℝ} (hab : a ≤ b)
    {D : ℝ → E} (hcont : ContinuousOn D (Icc a b)) (hDa : D a = 0)
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt D (A (D s)) s) :
    ∀ t ∈ Icc a b, D t = 0 := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · intro t ht; rw [Set.mem_Icc] at ht; rw [le_antisymm ht.2 ht.1, hDa]
  · let m : ℕ := ⌈2 * (b - a) * (‖A‖ + 1)⌉₊ + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    let h : ℝ := (b - a) / (m : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab_lt) hm_cast_pos
    have hm_h : (m : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hm_cast_pos.ne'
    have hsmall : ‖A‖ * h ≤ 1 / 2 := by
      have hceil : 2 * (b - a) * (‖A‖ + 1) ≤ (m : ℝ) := by
        dsimp only [m]; push_cast
        linarith [Nat.le_ceil (2 * (b - a) * (‖A‖ + 1))]
      have hprod : (2 * (‖A‖ * h)) * (m : ℝ) ≤ 1 * (m : ℝ) := by
        calc (2 * (‖A‖ * h)) * (m : ℝ)
            = 2 * ((m : ℝ) * h) * ‖A‖ := by ring
          _ = 2 * (b - a) * ‖A‖ := by rw [hm_h]
          _ ≤ 2 * (b - a) * (‖A‖ + 1) := by nlinarith [sub_pos.mpr hab_lt, norm_nonneg A]
          _ ≤ 1 * (m : ℝ) := by rw [one_mul]; exact hceil
      have h1 := le_of_mul_le_mul_right hprod hm_cast_pos
      linarith
    have hstep : ∀ k < m, ∀ s ∈ Icc (a + (k : ℝ) * h) (a + ((k + 1 : ℕ) : ℝ) * h),
        D (a + (k : ℝ) * h) = 0 → D s = 0 := by
      intro k hk s hs hDk0
      set p : ℝ := a + (k : ℝ) * h
      set q : ℝ := a + ((k + 1 : ℕ) : ℝ) * h
      have hpq : p ≤ q := by dsimp only [p, q]; push_cast; linarith [hh_pos]
      have hq_sub : q - p = h := by dsimp only [p, q]; push_cast; ring
      have hp_ge : a ≤ p := by dsimp only [p]; nlinarith [hh_pos]
      have hq_le : q ≤ b := by
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
        calc a + ((k + 1 : ℕ) : ℝ) * h ≤ a + (m : ℝ) * h :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hk_le hh_pos.le)
          _ = b := by rw [hm_h]; ring
      obtain ⟨r_star, hr_mem, hr_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨p, le_rfl, hpq⟩
          ((hcont.mono (Icc_subset_Icc hp_ge hq_le)).norm)
      set M_k : ℝ := ‖D r_star‖
      have hMk_nn : 0 ≤ M_k := norm_nonneg _
      have hlip := lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hr_mem.1
        (mul_nonneg (norm_nonneg A) hMk_nn)
        (hcont.mono (Icc_subset_Icc hp_ge (hr_mem.2.trans hq_le)))
        fun u hu ↦ ⟨A (D u), (hderiv u ⟨hp_ge.trans_lt hu.1,
          hu.2.trans_le (hr_mem.2.trans hq_le)⟩).hasDerivWithinAt,
          (A.le_opNorm (D u)).trans
            (mul_le_mul_of_nonneg_left (hr_max ⟨hu.1.le, hu.2.le.trans hr_mem.2⟩) (norm_nonneg A))⟩
      have hd := hlip.dist_le_mul r_star ⟨hr_mem.1, le_rfl⟩ p ⟨le_rfl, hr_mem.1⟩
      rw [hDk0, dist_zero_right, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_mem.1),
        Real.coe_toNNReal _ (mul_nonneg (norm_nonneg A) hMk_nn)] at hd
      have hMk_le : M_k ≤ (1 / 2) * M_k := by
        calc M_k ≤ (‖A‖ * M_k) * (r_star - p) := hd
          _ ≤ (‖A‖ * M_k) * h :=
              mul_le_mul_of_nonneg_left (by linarith [hr_mem.2, hq_sub])
                (mul_nonneg (norm_nonneg A) hMk_nn)
          _ = M_k * (‖A‖ * h) := by ring
          _ ≤ M_k * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hMk_nn
          _ = (1 / 2) * M_k := mul_comm _ _
      have hMk0 : M_k = 0 := le_antisymm (by linarith) hMk_nn
      exact norm_le_zero_iff.mp ((hr_max hs).trans_eq hMk0)
    have hgrid : ∀ k ≤ m, D (a + (k : ℝ) * h) = 0 := by
      intro k; induction k with
      | zero => intro _; simpa using hDa
      | succ k ih =>
          intro hk1
          exact hstep k hk1 (a + ((k + 1 : ℕ) : ℝ) * h)
            ⟨by push_cast; linarith [hh_pos], le_rfl⟩ (ih (Nat.le_of_succ_le hk1))
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt_b
    · have hb_eq : a + (m : ℝ) * h = t := by rw [hm_h]; ring
      rw [← hb_eq]; exact hgrid m le_rfl
    · let k : ℕ := ⌊(t - a) / h⌋₊
      have hk_lt : k < m := by
        have hlt_m : (t - a) / h < (m : ℝ) := by
          rw [div_lt_iff₀ hh_pos, hm_h]; linarith
        exact_mod_cast (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le)).trans_lt hlt_m
      have ht_mem : t ∈ Icc (a + (k : ℝ) * h) (a + ((k + 1 : ℕ) : ℝ) * h) := by
        have hlo := (le_div_iff₀ hh_pos).mp
          (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le))
        have hhi := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((t - a) / h))
        exact ⟨by linarith, by push_cast; linarith⟩
      exact hstep k hk_lt t ht_mem (hgrid k hk_lt.le)

/-- Any curve continuous on `[a, b]` solving `Z' = A Z` on `(a, b)` for constant weights `w`
equals `exp ((t - a) • agentLinearFieldCLM w) (Z a)` on `[a, b]`. -/
theorem eq_exp_smul_of_const_weights_Icc {N d : ℕ}
    {w : Fin N → Fin N → ℝ} {a b : ℝ} (hab : a ≤ b)
    {Z : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (hcont : ContinuousOn Z (Icc a b))
    (hderiv : ∀ u ∈ Ioo a b, HasDerivAt Z (agentLinearFieldCLM w (Z u)) u) :
    ∀ t ∈ Icc a b, Z t = NormedSpace.exp ((t - a) • agentLinearFieldCLM w) (Z a) := by
  let A := agentLinearFieldCLM (d := d) w
  let G (s : ℝ) : AgentState N d := NormedSpace.exp ((s - a) • A) (Z a)
  have hG_deriv (s : ℝ) : HasDerivAt G (A (G s)) s := by
    have hd1 := hasDerivAt_exp_smul_apply A (Z a) (s - a)
    have hd2 : HasDerivAt (fun u : ℝ ↦ u - a) 1 s := by simpa using (hasDerivAt_id s).sub_const a
    simpa [G, Function.comp_def, one_smul] using HasDerivAt.scomp s hd1 hd2
  have hG_cont : Continuous G :=
    Differentiable.continuous fun s ↦ (hG_deriv s).differentiableAt
  have hzero := eq_zero_of_linear_deriv_on_Icc A hab (hcont.sub hG_cont.continuousOn)
    (by simp [G]) (fun u hu ↦ ((hderiv u hu).sub (hG_deriv u)).congr_deriv (map_sub A _ _).symm)
  intro t ht
  exact sub_eq_zero.mp (hzero t ht)

/-- Time derivative of inter-particle Euclidean distance away from coincidence. -/
theorem hasDerivAt_dist_of_ne_euclidean {d : ℕ}
    {x y : ℝ → EuclideanSpace ℝ (Fin d)} {x' y' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (hne : x t ≠ y t) :
    HasDerivAt (fun s ↦ dist (x s) (y s))
      (inner ℝ (x' - y') ((dist (x t) (y t))⁻¹ • (x t - y t))) t := by
  have hne' : x t - y t ≠ 0 := sub_ne_zero.mpr hne
  have hsq : HasDerivAt (fun s ↦ ‖x s - y s‖ ^ 2)
      (2 * inner ℝ (x t - y t) (x' - y')) t := (hx.sub hy).norm_sq
  have hpos : ‖x t - y t‖ ^ 2 ≠ 0 :=
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne')).ne'
  have hsqrt := (Real.hasDerivAt_sqrt hpos).comp t hsq
  have hfun : (Real.sqrt ∘ fun s ↦ ‖x s - y s‖ ^ 2) = fun s ↦ dist (x s) (y s) := by
    ext s; simp [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  rw [hfun] at hsqrt
  refine hsqrt.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg _), ← dist_eq_norm, inner_smul_right, real_inner_comm]
  have hd_ne : dist (x t) (y t) ≠ 0 := dist_ne_zero.mpr hne
  field_simp [hd_ne]

/-- Immediately to the right of any interior time `t₀`, an `IsAgentTrajectory` stays strictly in
`ℛ` with constant forward communication weights `resolvedWeightMatrix K (X t₀) (V t₀) 1`. -/
theorem eventually_right_const_weights_of_isAgentTrajectory {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {a b : ℝ} {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAgentTrajectory K (Ioo a b) X V) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) :
    ∃ δ > 0, t₀ + δ ≤ b ∧ ∀ t ∈ Ioo t₀ (t₀ + δ),
      isRegularAgentState (X t) (V t) ∧
      HasDerivAt (fun s ↦ (X s, V s))
        (agentLinearFieldCLM (resolvedWeightMatrix K (X t₀) (V t₀) 1) (X t, V t)) t := by
  have ht₀_int : t₀ ∈ interior (Ioo a b) := by rw [interior_Ioo]; exact ht₀
  have hstate := htraj.2.2.1 t₀ ht₀_int
  have hnhds : Ioo a b ∈ 𝓝 t₀ := Ioo_mem_nhds ht₀.1 ht₀.2
  have hX_cont : ∀ i, ContinuousAt (fun s ↦ X s i) t₀ :=
    fun i ↦ ((htraj.1 i).1.continuousAt hnhds)
  have htriple : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      ∀ᶠ t in 𝓝[>] t₀,
        dist (X t i) (X t k) ≠ dist (X t j) (X t k) ∧
        (dist (X t i) (X t k) < dist (X t j) (X t k) ↔
          (dist (X t₀ i) (X t₀ k) < dist (X t₀ j) (X t₀ k) ∨
            (dist (X t₀ i) (X t₀ k) = dist (X t₀ j) (X t₀ k) ∧
              inner ℝ (V t₀ i - V t₀ k)
                  ((dist (X t₀ i) (X t₀ k))⁻¹ • (X t₀ i - X t₀ k)) ≤
                inner ℝ (V t₀ j - V t₀ k)
                  ((dist (X t₀ j) (X t₀ k))⁻¹ • (X t₀ j - X t₀ k))))) := by
    intro i j k hij hik hjk
    let d_fn (s : ℝ) : ℝ := dist (X s i) (X s k) - dist (X s j) (X s k)
    have hd_cont : ContinuousAt d_fn t₀ :=
      (((hX_cont i).dist (hX_cont k)).sub ((hX_cont j).dist (hX_cont k)))
    rcases lt_trichotomy (dist (X t₀ i) (X t₀ k)) (dist (X t₀ j) (X t₀ k)) with hlt | heq | hgt
    · have hev : ∀ᶠ t in 𝓝 t₀, d_fn t < 0 :=
        hd_cont.eventually (Iio_mem_nhds (sub_neg.mpr hlt))
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with t ht_neg
      have hlt_t : dist (X t i) (X t k) < dist (X t j) (X t k) := sub_neg.mp ht_neg
      exact ⟨hlt_t.ne, by simp [hlt_t, hlt]⟩
    · rcases hstate with hreg₀ | hsr₀
      · exact absurd heq (hreg₀ i j k hij hik hjk)
      · obtain ⟨hik_ne, hjk_ne, hv_ne⟩ := hsr₀.2 i j k hij hik hjk heq
        have hd_deriv : HasDerivAt d_fn
            (inner ℝ (V t₀ i - V t₀ k) ((dist (X t₀ i) (X t₀ k))⁻¹ • (X t₀ i - X t₀ k)) -
              inner ℝ (V t₀ j - V t₀ k) ((dist (X t₀ j) (X t₀ k))⁻¹ • (X t₀ j - X t₀ k))) t₀ :=
          (hasDerivAt_dist_of_ne_euclidean (htraj.2.1 i t₀ ht₀_int)
            (htraj.2.1 k t₀ ht₀_int) hik_ne).sub
            (hasDerivAt_dist_of_ne_euclidean (htraj.2.1 j t₀ ht₀_int)
              (htraj.2.1 k t₀ ht₀_int) hjk_ne)
        have hd0 : d_fn t₀ = 0 := sub_eq_zero.mpr heq
        have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd_deriv.hasDerivWithinAt).mono_left
          (nhdsWithin_mono t₀ fun s (hs : s ∈ Ioi t₀) ↦
            ⟨Set.mem_Ici.mpr (le_of_lt hs), Set.mem_compl_singleton_iff.mpr (ne_of_gt hs)⟩)
        rcases lt_or_gt_of_ne hv_ne with hv_lt | hv_gt
        · have hev_sl : ∀ᶠ t in 𝓝[>] t₀, slope d_fn t₀ t < 0 :=
            hslope.eventually (Iio_mem_nhds (sub_neg.mpr hv_lt))
          filter_upwards [hev_sl, self_mem_nhdsWithin] with t hsl ht_gt
          rw [slope_def_field, hd0, sub_zero, div_neg_iff] at hsl
          have hdn : d_fn t < 0 := by
            rcases hsl with ⟨_, hpos⟩ | ⟨hneg, _⟩
            · linarith [Set.mem_Ioi.mp ht_gt]
            · exact hneg
          have hlt_t : dist (X t i) (X t k) < dist (X t j) (X t k) := sub_neg.mp hdn
          have hv_lt' := hv_lt; rw [heq] at hv_lt'
          exact ⟨hlt_t.ne, by simp [hlt_t, heq, hv_lt'.le]⟩
        · have hev_sl : ∀ᶠ t in 𝓝[>] t₀, 0 < slope d_fn t₀ t :=
            hslope.eventually (Ioi_mem_nhds (sub_pos.mpr hv_gt))
          filter_upwards [hev_sl, self_mem_nhdsWithin] with t hsl ht_gt
          rw [slope_def_field, hd0, sub_zero, div_pos_iff] at hsl
          have hdp : 0 < d_fn t := by
            rcases hsl with ⟨hpos, _⟩ | ⟨_, hneg⟩
            · exact hpos
            · linarith [Set.mem_Ioi.mp ht_gt]
          have hgt_t : dist (X t j) (X t k) < dist (X t i) (X t k) := sub_pos.mp hdp
          have hv_gt' := hv_gt; rw [heq] at hv_gt'
          exact ⟨hgt_t.ne', by simp [not_lt.mpr hgt_t.le, heq, not_le.mpr hv_gt']⟩
    · have hev : ∀ᶠ t in 𝓝 t₀, 0 < d_fn t :=
        hd_cont.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with t ht_pos
      have hgt_t : dist (X t j) (X t k) < dist (X t i) (X t k) := sub_pos.mp ht_pos
      exact ⟨hgt_t.ne', by simp [not_lt.mpr hgt_t.le, not_lt.mpr hgt.le, hgt.ne']⟩
  classical
  let T_all : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
  have hev_all : ∀ᶠ t in 𝓝[>] t₀, ∀ p ∈ T_all,
      dist (X t p.1) (X t p.2.2) ≠ dist (X t p.2.1) (X t p.2.2) ∧
      (dist (X t p.1) (X t p.2.2) < dist (X t p.2.1) (X t p.2.2) ↔
        (dist (X t₀ p.1) (X t₀ p.2.2) < dist (X t₀ p.2.1) (X t₀ p.2.2) ∨
          (dist (X t₀ p.1) (X t₀ p.2.2) = dist (X t₀ p.2.1) (X t₀ p.2.2) ∧
            inner ℝ (V t₀ p.1 - V t₀ p.2.2)
                ((dist (X t₀ p.1) (X t₀ p.2.2))⁻¹ • (X t₀ p.1 - X t₀ p.2.2)) ≤
              inner ℝ (V t₀ p.2.1 - V t₀ p.2.2)
                ((dist (X t₀ p.2.1) (X t₀ p.2.2))⁻¹ • (X t₀ p.2.1 - X t₀ p.2.2))))) :=
    (Filter.eventually_all_finset T_all).mpr fun p hp ↦ by
      have hm := (Finset.mem_filter.mp hp).2
      exact htriple p.1 p.2.1 p.2.2 hm.1 hm.2.1 hm.2.2
  rw [eventually_nhdsWithin_iff] at hev_all
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  let δ : ℝ := min (δ₀ / 2) (b - t₀)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (sub_pos.mpr ht₀.2)
  refine ⟨δ, hδ_pos, by dsimp only [δ]; linarith [min_le_right (δ₀ / 2) (b - t₀)], fun t ht ↦ ?_⟩
  have ht_dist : dist t t₀ < δ₀ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    exact (by linarith [ht.2, min_le_left (δ₀ / 2) (b - t₀)] : t - t₀ < δ₀ / 2).trans
      (half_lt_self hδ₀_pos)
  have hall_t := hball ht_dist ht.1
  have hreg_t : isRegularAgentState (X t) (V t) := fun i j k hij hik hjk ↦
    (hall_t (i, j, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hik, hjk⟩)).1
  have ht_int : t ∈ interior (Ioo a b) := by
    rw [interior_Ioo]
    exact ⟨ht₀.1.trans ht.1,
      ht.2.trans_le (by dsimp only [δ]; linarith [min_le_right (δ₀ / 2) (b - t₀)])⟩
  refine ⟨hreg_t, (hasDerivAt_pi.mpr fun i ↦ htraj.2.1 i t ht_int).prodMk
    (hasDerivAt_pi.mpr fun i ↦ ?_)⟩
  have hvel_d := htraj.hasDerivAt_vel_of_isRegularAgentState ht_int hreg_t i
  dsimp only at hvel_d
  rw [← resolvedAgentVelField_eq_topCuckerSmaleField_of_isRegularAgentState K hreg_t 1 i] at hvel_d
  refine hvel_d.congr_deriv ?_
  change resolvedAgentVelField K (X t) (V t) 1 i =
    ((agentLinearFieldCLM (resolvedWeightMatrix K (X t₀) (V t₀) 1)) (X t, V t)).2 i
  rw [resolvedAgentVelField_def, agentLinearFieldCLM_apply]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp
  · congr 1
    simp only [resolvedWeightMatrix_def, resolvedRankMass_def]
    congr 4; ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul]
    by_cases hmi : m = i
    · subst hmi
      simp only [dist_self, true_or]
      constructor
      · intro _
        rcases lt_or_eq_of_le (dist_nonneg (x := X t₀ j) (y := X t₀ m)) with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, trivial⟩
      · intro _
        rcases lt_or_eq_of_le (dist_nonneg (x := X t j) (y := X t m)) with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, trivial⟩
    · by_cases hmj : m = j
      · subst hmj; simp
      · have hp_t := hall_t (m, j, i)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj, hmi, hji⟩)
        simp only [hmi, hmj, false_or]
        constructor
        · rintro (hlt | ⟨heq, _⟩)
          · exact hp_t.2.mp hlt
          · exact absurd heq hp_t.1
        · intro hrhs
          exact Or.inl (hp_t.2.mpr hrhs)

/-- **Global uniqueness of `IsAgentTrajectory` on any open interval `(a, b)`**: any two agent
trajectories on `Ioo a b` agreeing at some `t₀ ∈ Ioo a b` coincide everywhere on `Ioo a b`. -/
theorem agentTrajectory_unique_on_Ioo {N d : ℕ} [NeZero N] {K : ℝ → ℝ} {a b : ℝ}
    {X₁ V₁ X₂ V₂ : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsAgentTrajectory K (Ioo a b) X₁ V₁)
    (h₂ : IsAgentTrajectory K (Ioo a b) X₂ V₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hX0 : X₁ t₀ = X₂ t₀) (hV0 : V₁ t₀ = V₂ t₀) :
    ∀ t ∈ Ioo a b, X₁ t = X₂ t ∧ V₁ t = V₂ t := by
  have hright {K' : ℝ → ℝ} {p q : ℝ} {Y₁ W₁ Y₂ W₂ : ℝ → AgentPos N d}
      (hy₁ : IsAgentTrajectory K' (Ioo p q) Y₁ W₁)
      (hy₂ : IsAgentTrajectory K' (Ioo p q) Y₂ W₂)
      {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo p q) (hyX0 : Y₁ s₀ = Y₂ s₀) (hyV0 : W₁ s₀ = W₂ s₀) :
      ∀ t ∈ Ico s₀ q, Y₁ t = Y₂ t ∧ W₁ t = W₂ t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t_bad, ht_bad, hne_bad⟩ := hnot
    let S : Set ℝ := {t | t ∈ Ico s₀ q ∧ (Y₁ t, W₁ t) ≠ (Y₂ t, W₂ t)}
    have hS_bdd : BddBelow S := ⟨s₀, fun _ hs ↦ hs.1.1⟩
    have hS_ne : S.Nonempty := ⟨t_bad, ht_bad, fun heq ↦
      hne_bad (congrArg Prod.fst heq) (congrArg Prod.snd heq)⟩
    let tStar : ℝ := sInf S
    have hs₀_le : s₀ ≤ tStar := le_csInf hS_ne fun _ hs ↦ hs.1.1
    have htStar_lt : tStar < q :=
      (csInf_le hS_bdd ⟨ht_bad, fun heq ↦
        hne_bad (congrArg Prod.fst heq) (congrArg Prod.snd heq)⟩).trans_lt ht_bad.2
    have htStar_Ioo : tStar ∈ Ioo p q := ⟨hs₀.1.trans_le hs₀_le, htStar_lt⟩
    have hc₁ : ContinuousOn (fun t ↦ (Y₁ t, W₁ t)) (Ioo p q) :=
      (continuousOn_pi.mpr fun i ↦ (hy₁.1 i).1).prodMk (continuousOn_pi.mpr fun i ↦ (hy₁.1 i).2)
    have hc₂ : ContinuousOn (fun t ↦ (Y₂ t, W₂ t)) (Ioo p q) :=
      (continuousOn_pi.mpr fun i ↦ (hy₂.1 i).1).prodMk (continuousOn_pi.mpr fun i ↦ (hy₂.1 i).2)
    have heq_tStar : (Y₁ tStar, W₁ tStar) = (Y₂ tStar, W₂ tStar) := by
      rcases eq_or_lt_of_le hs₀_le with h_eq0 | hgt
      · rw [← h_eq0]; exact Prod.ext hyX0 hyV0
      · have hev : (fun s ↦ (Y₁ s, W₁ s)) =ᶠ[𝓝[<] tStar] fun s ↦ (Y₂ s, W₂ s) := by
          filter_upwards [Ico_mem_nhdsLT hgt] with s hs
          exact Classical.byContradiction fun hne ↦
            (not_le_of_gt hs.2) (csInf_le hS_bdd ⟨⟨hs.1, hs.2.trans htStar_lt⟩, hne⟩)
        have hnhds : Ioo p q ∈ 𝓝 tStar := Ioo_mem_nhds htStar_Ioo.1 htStar_Ioo.2
        exact tendsto_nhds_unique
          (((hc₁.continuousAt hnhds).tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
          ((hc₂.continuousAt hnhds).tendsto.mono_left nhdsWithin_le_nhds)
    obtain ⟨δ₁, hδ₁, hδ₁_le, hd₁⟩ :=
      eventually_right_const_weights_of_isAgentTrajectory hy₁ htStar_Ioo
    obtain ⟨δ₂, hδ₂, hδ₂_le, hd₂⟩ :=
      eventually_right_const_weights_of_isAgentTrajectory hy₂ htStar_Ioo
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    have hδ_lt1 : δ < δ₁ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
    have hδ_lt2 : δ < δ₂ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
    have hsub_Icc : Icc tStar (tStar + δ) ⊆ Ioo p q := fun s hs ↦
      ⟨htStar_Ioo.1.trans_le hs.1, by linarith [hs.2, hδ_lt1, hδ₁_le]⟩
    let wStar := resolvedWeightMatrix K' (Y₁ tStar) (W₁ tStar) 1
    have hw_eq : resolvedWeightMatrix K' (Y₂ tStar) (W₂ tStar) 1 = wStar := by
      obtain ⟨heqY, heqW⟩ := Prod.mk.inj heq_tStar
      rw [← heqY, ← heqW]
    have hzero := eq_zero_of_linear_deriv_on_Icc (agentLinearFieldCLM wStar)
      (by linarith [hδ_pos]) ((hc₁.sub hc₂).mono hsub_Icc)
      (sub_eq_zero.mpr heq_tStar) fun s hs ↦ by
        have hs1 := (hd₁ s ⟨hs.1, by linarith [hs.2, hδ_lt1]⟩).2
        have hs2 := (hd₂ s ⟨hs.1, by linarith [hs.2, hδ_lt2]⟩).2
        rw [hw_eq] at hs2
        exact (hs1.sub hs2).congr_deriv (map_sub _ _ _).symm
    have hge_δ : tStar + δ ≤ tStar := by
      refine le_csInf hS_ne fun s hs ↦ ?_
      by_contra hslt
      push Not at hslt
      have hs_ge : tStar ≤ s := csInf_le hS_bdd hs
      exact hs.2 (sub_eq_zero.mp (hzero s ⟨hs_ge, hslt.le⟩))
    linarith
  intro t ht
  rcases le_or_gt t₀ t with hge | hlt
  · exact hright h₁ h₂ ht₀ hX0 hV0 t ⟨hge, ht.2⟩
  · have hrev := hright h₁.time_rev h₂.time_rev
      (s₀ := -t₀) ⟨neg_lt_neg ht₀.2, neg_lt_neg ht₀.1⟩
      (by simpa using hX0) (by simpa using congrArg Neg.neg hV0)
      (-t) ⟨neg_le_neg hlt.le, neg_lt_neg ht.1⟩
    exact ⟨by simpa using hrev.1, by simpa using congrArg Neg.neg hrev.2⟩

/-- **Gluing of overlapping `IsAgentTrajectory` curves**: if `(X₁, V₁)` on `Ioo a b` and
`(X₂, V₂)` on `Ioo c d` (`a ≤ c < b ≤ d`) agree at some `t₀ ∈ Ioo c b`, then gluing them produces
a valid `IsAgentTrajectory` on `Ioo a d`. -/
theorem agentTrajectory_glue_Ioo {N d : ℕ} [NeZero N] {K : ℝ → ℝ} {a b c d_end : ℝ}
    (hac : a ≤ c) (hcb : c < b) (hbd : b ≤ d_end)
    {X₁ V₁ X₂ V₂ : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsAgentTrajectory K (Ioo a b) X₁ V₁)
    (h₂ : IsAgentTrajectory K (Ioo c d_end) X₂ V₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo c b) (hX0 : X₁ t₀ = X₂ t₀) (hV0 : V₁ t₀ = V₂ t₀) :
    let X := fun t ↦ if t < b then X₁ t else X₂ t
    let V := fun t ↦ if t < b then V₁ t else V₂ t
    IsAgentTrajectory K (Ioo a d_end) X V ∧
    (∀ t ∈ Ioo a b, X t = X₁ t ∧ V t = V₁ t) ∧
    (∀ t ∈ Ioo c d_end, X t = X₂ t ∧ V t = V₂ t) := by
  intro X V
  have h1_sub : Ioo c b ⊆ Ioo a b := Ioo_subset_Ioo hac le_rfl
  have h2_sub : Ioo c b ⊆ Ioo c d_end := Ioo_subset_Ioo le_rfl hbd
  have h_restr {I J : Set ℝ} (hIJ : J ⊆ I) (hJ_open : IsOpen J)
      {Y W : ℝ → AgentPos N d} (hy : IsAgentTrajectory K I Y W) :
      IsAgentTrajectory K J Y W := by
    rw [isAgentTrajectory_iff, hJ_open.interior_eq]
    have hsub_int : J ⊆ interior I := interior_maximal hIJ hJ_open
    exact ⟨fun i ↦ ⟨(hy.1 i).1.mono hIJ, (hy.1 i).2.mono hIJ⟩,
      fun i t ht ↦ hy.2.1 i t (hsub_int ht),
      fun t ht ↦ hy.2.2.1 t (hsub_int ht),
      fun i t ht ↦ hy.2.2.2 i t (hsub_int ht)⟩
  have hagree := agentTrajectory_unique_on_Ioo (h_restr h1_sub isOpen_Ioo h₁)
    (h_restr h2_sub isOpen_Ioo h₂) ht₀ hX0 hV0
  have heq1 : ∀ t ∈ Ioo a b, X t = X₁ t ∧ V t = V₁ t := fun t ht ↦
    ⟨ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h⟩
  have heq2 : ∀ t ∈ Ioo c d_end, X t = X₂ t ∧ V t = V₂ t := fun t ht ↦ by
    by_cases htb : t < b
    · have hcb_t : t ∈ Ioo c b := ⟨ht.1, htb⟩
      exact ⟨(heq1 t (h1_sub hcb_t)).1.trans (hagree t hcb_t).1,
        (heq1 t (h1_sub hcb_t)).2.trans (hagree t hcb_t).2⟩
    · exact ⟨ite_eq_right_iff.mpr fun h ↦ absurd h htb,
        ite_eq_right_iff.mpr fun h ↦ absurd h htb⟩
  refine ⟨?_, heq1, heq2⟩
  rw [isAgentTrajectory_iff, interior_Ioo]
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i t ht ↦ ?_, fun t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · intro t ht
    by_cases htb : t < b
    · exact (((h₁.1 i).1.continuousAt (Ioo_mem_nhds ht.1 htb)).congr
        (Filter.Eventually.mono (Ioo_mem_nhds ht.1 htb) fun s hs ↦
          (congrFun (heq1 s hs).1 i).symm)).continuousWithinAt
    · have htc : c < t := hcb.trans_le (not_lt.mp htb)
      exact (((h₂.1 i).1.continuousAt (Ioo_mem_nhds htc ht.2)).congr
        (Filter.Eventually.mono (Ioo_mem_nhds htc ht.2) fun s hs ↦
          (congrFun (heq2 s hs).1 i).symm)).continuousWithinAt
  · intro t ht
    by_cases htb : t < b
    · exact (((h₁.1 i).2.continuousAt (Ioo_mem_nhds ht.1 htb)).congr
        (Filter.Eventually.mono (Ioo_mem_nhds ht.1 htb) fun s hs ↦
          (congrFun (heq1 s hs).2 i).symm)).continuousWithinAt
    · have htc : c < t := hcb.trans_le (not_lt.mp htb)
      exact (((h₂.1 i).2.continuousAt (Ioo_mem_nhds htc ht.2)).congr
        (Filter.Eventually.mono (Ioo_mem_nhds htc ht.2) fun s hs ↦
          (congrFun (heq2 s hs).2 i).symm)).continuousWithinAt
  · by_cases htb : t < b
    · have hd := h₁.2.1 i t (by rw [interior_Ioo]; exact ⟨ht.1, htb⟩)
      rw [(heq1 t ⟨ht.1, htb⟩).2]
      exact hd.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds ht.1 htb) fun s hs ↦ congrFun (heq1 s hs).1 i)
    · have htc : c < t := hcb.trans_le (not_lt.mp htb)
      have hd := h₂.2.1 i t (by rw [interior_Ioo]; exact ⟨htc, ht.2⟩)
      rw [(heq2 t ⟨htc, ht.2⟩).2]
      exact hd.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds htc ht.2) fun s hs ↦ congrFun (heq2 s hs).1 i)
  · by_cases htb : t < b
    · rw [(heq1 t ⟨ht.1, htb⟩).1, (heq1 t ⟨ht.1, htb⟩).2]
      exact h₁.2.2.1 t (by rw [interior_Ioo]; exact ⟨ht.1, htb⟩)
    · have htc : c < t := hcb.trans_le (not_lt.mp htb)
      rw [(heq2 t ⟨htc, ht.2⟩).1, (heq2 t ⟨htc, ht.2⟩).2]
      exact h₂.2.2.1 t (by rw [interior_Ioo]; exact ⟨htc, ht.2⟩)
  · by_cases htb : t < b
    · obtain ⟨hr, hl⟩ := h₁.2.2.2 i t (by rw [interior_Ioo]; exact ⟨ht.1, htb⟩)
      have hev : (fun s ↦ V s i) =ᶠ[𝓝 t] fun s ↦ V₁ s i :=
        Filter.Eventually.mono (Ioo_mem_nhds ht.1 htb) fun s hs ↦ congrFun (heq1 s hs).2 i
      rw [(heq1 t ⟨ht.1, htb⟩).1, (heq1 t ⟨ht.1, htb⟩).2]
      exact ⟨hr.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds,
        hl.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds⟩
    · have htc : c < t := hcb.trans_le (not_lt.mp htb)
      obtain ⟨hr, hl⟩ := h₂.2.2.2 i t (by rw [interior_Ioo]; exact ⟨htc, ht.2⟩)
      have hev : (fun s ↦ V s i) =ᶠ[𝓝 t] fun s ↦ V₂ s i :=
        Filter.Eventually.mono (Ioo_mem_nhds htc ht.2) fun s hs ↦ congrFun (heq2 s hs).2 i
      rw [(heq2 t ⟨htc, ht.2⟩).1, (heq2 t ⟨htc, ht.2⟩).2]
      exact ⟨hr.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds,
        hl.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds⟩

private lemma hasDerivWithinAt_Iic_of_tendsto_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) {f f' : ℝ → E} {L : E}
    (hcont : ContinuousOn f (Ioc a b))
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (htend : Tendsto f' (𝓝[<] b) (𝓝 L)) :
    HasDerivWithinAt f L (Iic b) b := by
  have hdiff : Iic b \ {b} = Iio b := by ext x; simp [lt_iff_le_and_ne]
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff, Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp htend) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let c : ℝ := max a (b - δ / 2)
  have hcb : c < b := max_lt hab (by linarith [hδ_pos])
  filter_upwards [Ioo_mem_nhdsLT hcb] with s hs
  let g (u : ℝ) : E := f u - (u - b) • L
  have hg_cont : ContinuousOn g (Icc s b) :=
    (hcont.mono (fun u (hu : u ∈ Icc s b) ↦
      ⟨(le_max_left _ _).trans_lt (hs.1.trans_le hu.1), hu.2⟩)).sub
      ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)
  have hlip := lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hs.2.le (half_pos hε).le hg_cont
    fun u hu ↦ by
      have hu_ab : u ∈ Ioo a b := ⟨(le_max_left _ _).trans_lt (hs.1.trans hu.1), hu.2⟩
      have hu_dist : dist u b < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu.2)]
        have hle : b - δ / 2 ≤ c := le_max_right _ _
        linarith [hs.1, hu.1, hδ_pos]
      have hd_lin : HasDerivAt (fun x : ℝ ↦ (x - b) • L) L u := by
        simpa [one_smul] using ((hasDerivAt_id u).sub_const b).smul_const L
      exact ⟨f' u - L, ((hderiv u hu_ab).sub hd_lin).hasDerivWithinAt,
        dist_eq_norm (f' u) L ▸ (hball hu_dist hu.2).le⟩
  have hd_le := hlip.dist_le_mul b ⟨hs.2.le, le_rfl⟩ s ⟨le_rfl, hs.2.le⟩
  rw [Real.coe_toNNReal _ (half_pos hε).le, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2.le),
    dist_eq_norm] at hd_le
  have hgb_gs : g b - g s = -(f s - f b - (s - b) • L) := by
    simp only [g, sub_self, zero_smul, sub_zero]
    abel
  rw [hgb_gs, norm_neg] at hd_le
  have hsb_neg : s - b < 0 := sub_neg.mpr hs.2
  have hsl : slope f b s - L = (s - b)⁻¹ • (f s - f b - (s - b) • L) := by
    calc slope f b s - L
        = (s - b)⁻¹ • (f s - f b) - (s - b)⁻¹ • ((s - b) • L) := by
          rw [slope_def_module, inv_smul_smul₀ hsb_neg.ne]
      _ = (s - b)⁻¹ • (f s - f b - (s - b) • L) := (smul_sub _ _ _).symm
  rw [dist_eq_norm, hsl, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_neg hsb_neg, neg_sub]
  calc (b - s)⁻¹ * ‖f s - f b - (s - b) • L‖
      ≤ (b - s)⁻¹ * ((ε / 2) * (b - s)) :=
        mul_le_mul_of_nonneg_left hd_le (inv_nonneg.mpr (sub_pos.mpr hs.2).le)
    _ = ε / 2 := by field_simp [(sub_pos.mpr hs.2).ne']
    _ < ε := half_lt_self hε

/-- **Right-endpoint continuation of `IsAgentTrajectory`**: if `(X, V)` is a valid agent trajectory
on `Ioo a b` whose left limit as `t → b⁻` exists and belongs to `ℛ ∪ 𝒮_r^*`, then `(X, V)` extends
to a valid `IsAgentTrajectory` on `Ioo a (b + δ)` for some `δ > 0`. -/
theorem agentTrajectory_extend_right_of_tendsto {N d : ℕ} [NeZero N] {K : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAgentTrajectory K (Ioo a b) X V)
    {wStar : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (htend : Tendsto (fun s ↦ (X s, V s)) (𝓝[<] b) (𝓝 wStar))
    (hw_om : isRegularAgentState wStar.1 wStar.2 ∨ isIsoRankRegularStateExt wStar.1 wStar.2) :
    ∃ δ > 0, ∃ (X_ext V_ext : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
      IsAgentTrajectory K (Ioo a (b + δ)) X_ext V_ext ∧
      (∀ t ∈ Ioo a b, X_ext t = X t ∧ V_ext t = V t) ∧
      X_ext b = wStar.1 ∧ V_ext b = wStar.2 := by
  obtain ⟨δ, hδ_pos, X_loc, V_loc, hloc, hX_loc0, hV_loc0, _, _⟩ :=
    exists_unique_local_agentTrajectory K hw_om
  let X_ext (t : ℝ) : AgentPos N d := if t < b then X t else X_loc (t - b)
  let V_ext (t : ℝ) : AgentPos N d := if t < b then V t else V_loc (t - b)
  have hXb : X_ext b = wStar.1 := by simp [X_ext, hX_loc0]
  have hVb : V_ext b = wStar.2 := by simp [V_ext, hV_loc0]
  have heq_left : ∀ t < b, X_ext t = X t ∧ V_ext t = V t := fun t htb ↦
    ⟨ite_eq_left_iff.mpr fun h ↦ absurd htb h, ite_eq_left_iff.mpr fun h ↦ absurd htb h⟩
  have heq_right : ∀ t : ℝ, b ≤ t → X_ext t = X_loc (t - b) ∧ V_ext t = V_loc (t - b) :=
    fun t hbt ↦ ⟨ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hbt),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hbt)⟩
  have hX_tend_i (i : Fin N) : Tendsto (fun s ↦ X s i) (𝓝[<] b) (𝓝 (wStar.1 i)) :=
    ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp htend
  have hV_tend_i (i : Fin N) : Tendsto (fun s ↦ V s i) (𝓝[<] b) (𝓝 (wStar.2 i)) :=
    ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp htend
  have hglue_cont_at {f₁ f₂ : ℝ → Space d} {y₀ : Space d}
      (hl : Tendsto f₁ (𝓝[<] b) (𝓝 y₀)) (hr : ContinuousAt f₂ 0) (hr0 : f₂ 0 = y₀) :
      ContinuousAt (fun t : ℝ ↦ if t < b then f₁ t else f₂ (t - b)) b := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hev1 := (Metric.tendsto_nhds.mp hl) ε hε
    rw [eventually_nhdsWithin_iff] at hev1
    obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.eventually_nhds_iff.mp hev1
    have hr_b : ContinuousAt (fun t : ℝ ↦ f₂ (t - b)) b :=
      ContinuousAt.comp (g := f₂) (f := fun t : ℝ ↦ t - b)
        (by simpa [sub_self] using hr) (continuousAt_id.fun_sub continuousAt_const)
    obtain ⟨δ₂, hδ₂, hb2⟩ := Metric.continuousAt_iff.mp hr_b ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
    simp only [lt_irrefl, ↓reduceIte, sub_self, hr0]
    by_cases htb : t < b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd htb h]
      exact hb1 (ht.trans_le (min_le_left _ _)) htb
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htb]
      simpa [sub_self, hr0] using hb2 (ht.trans_le (min_le_right _ _))
  have h0_nhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos
  have hX_cont (i : Fin N) : ContinuousOn (fun t ↦ X_ext t i) (Ioo a (b + δ)) := by
    intro t ht
    rcases lt_trichotomy t b with htb | htb_eq | hbt
    · exact (((htraj.1 i).1.continuousAt (Ioo_mem_nhds ht.1 htb)).congr
        (Filter.Eventually.mono (Ioo_mem_nhds ht.1 htb) fun s hs ↦
          (congrFun (heq_left s hs.2).1 i).symm)).continuousWithinAt
    · subst htb_eq
      have hfn : (fun s : ℝ ↦ X_ext s i) =
          fun s : ℝ ↦ if s < t then X s i else X_loc (s - t) i := by
        ext s; dsimp only [X_ext]; split_ifs <;> rfl
      rw [hfn]
      exact (hglue_cont_at (hX_tend_i i) ((hloc.1 i).1.continuousAt h0_nhds)
        (congrFun hX_loc0 i)).continuousWithinAt
    · have hsub_nhds : Ioo (-δ) δ ∈ 𝓝 (t - b) :=
        Ioo_mem_nhds (by linarith [hδ_pos, hbt]) (by linarith [ht.2])
      have hc : ContinuousAt (fun s : ℝ ↦ X_loc (s - b) i) t :=
        ContinuousAt.comp (g := fun u : ℝ ↦ X_loc u i) (f := fun s : ℝ ↦ s - b)
          ((hloc.1 i).1.continuousAt hsub_nhds) (continuousAt_id.fun_sub continuousAt_const)
      exact (hc.congr (Filter.Eventually.mono (Ioi_mem_nhds hbt) fun s (hs : b < s) ↦
        (congrFun (heq_right s hs.le).1 i).symm)).continuousWithinAt
  have hV_cont (i : Fin N) : ContinuousOn (fun t ↦ V_ext t i) (Ioo a (b + δ)) := by
    intro t ht
    rcases lt_trichotomy t b with htb | htb_eq | hbt
    · exact (((htraj.1 i).2.continuousAt (Ioo_mem_nhds ht.1 htb)).congr
        (Filter.Eventually.mono (Ioo_mem_nhds ht.1 htb) fun s hs ↦
          (congrFun (heq_left s hs.2).2 i).symm)).continuousWithinAt
    · subst htb_eq
      have hfn : (fun s : ℝ ↦ V_ext s i) =
          fun s : ℝ ↦ if s < t then V s i else V_loc (s - t) i := by
        ext s; dsimp only [V_ext]; split_ifs <;> rfl
      rw [hfn]
      exact (hglue_cont_at (hV_tend_i i) ((hloc.1 i).2.continuousAt h0_nhds)
        (congrFun hV_loc0 i)).continuousWithinAt
    · have hsub_nhds : Ioo (-δ) δ ∈ 𝓝 (t - b) :=
        Ioo_mem_nhds (by linarith [hδ_pos, hbt]) (by linarith [ht.2])
      have hc : ContinuousAt (fun s : ℝ ↦ V_loc (s - b) i) t :=
        ContinuousAt.comp (g := fun u : ℝ ↦ V_loc u i) (f := fun s : ℝ ↦ s - b)
          ((hloc.1 i).2.continuousAt hsub_nhds) (continuousAt_id.fun_sub continuousAt_const)
      exact (hc.congr (Filter.Eventually.mono (Ioi_mem_nhds hbt) fun s (hs : b < s) ↦
        (congrFun (heq_right s hs.le).2 i).symm)).continuousWithinAt
  have hX_deriv_b (i : Fin N) : HasDerivAt (fun s ↦ X_ext s i) (wStar.2 i) b := by
    let c₀ : ℝ := (a + b) / 2
    have hac₀ : a < c₀ := by dsimp only [c₀]; linarith
    have hc₀b : c₀ < b := by dsimp only [c₀]; linarith
    have hdL : HasDerivWithinAt (fun s ↦ X_ext s i) (wStar.2 i) (Iic b) b :=
      hasDerivWithinAt_Iic_of_tendsto_deriv hc₀b
        ((hX_cont i).mono fun s hs ↦ ⟨hac₀.trans hs.1, hs.2.trans_lt (by linarith [hδ_pos])⟩)
        (fun s hs ↦ by
          have hs_ab : s ∈ Ioo a b := ⟨hac₀.trans hs.1, hs.2⟩
          exact (htraj.2.1 i s (by rw [interior_Ioo]; exact hs_ab)).congr_of_eventuallyEq
            (Filter.Eventually.mono (Ioo_mem_nhds hs_ab.1 hs_ab.2) fun u hu ↦
              congrFun (heq_left u hu.2).1 i))
        (hV_tend_i i)
    have hd_loc0 : HasDerivAt (fun s : ℝ ↦ X_loc (s - b) i) (wStar.2 i) b := by
      have h0_int : (0 : ℝ) ∈ interior (Ioo (-δ) δ) := by
        rw [interior_Ioo]; exact ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
      have hd1 : HasDerivAt (fun u : ℝ ↦ X_loc u i) (wStar.2 i) (b - b) := by
        simpa [sub_self, hV_loc0] using hloc.2.1 i 0 h0_int
      have hd2 : HasDerivAt (fun s : ℝ ↦ s - b) 1 b := by
        simpa using (hasDerivAt_id b).sub_const b
      simpa [Function.comp_def, one_smul] using
        HasDerivAt.scomp (h := fun s : ℝ ↦ s - b) b hd1 hd2
    have hdR : HasDerivWithinAt (fun s ↦ X_ext s i) (wStar.2 i) (Ici b) b :=
      hd_loc0.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun s (hs : b ≤ s) ↦
          congrFun (heq_right s hs).1 i))
        (by simp [hXb, hX_loc0])
    have hunion := hdL.union hdR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  have hev_left_reg : ∃ c ∈ Ico a b, ∀ s ∈ Ioo c b,
      isRegularAgentState (X s) (V s) ∧
      ∀ i : Fin N, resolvedAgentVelField K (X s) (V s) 1 i =
        (N : ℝ)⁻¹ • ∑ j : Fin N,
          resolvedWeightMatrix K wStar.1 wStar.2 (-1) i j • (V s j - V s i) := by
    classical
    let T_all : Finset (Fin N × Fin N × Fin N) :=
      Finset.univ.filter fun p ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
    have htriple : ∀ p ∈ T_all, ∀ᶠ s in 𝓝[<] b,
        dist (X s p.1) (X s p.2.2) ≠ dist (X s p.2.1) (X s p.2.2) ∧
        (dist (X s p.1) (X s p.2.2) < dist (X s p.2.1) (X s p.2.2) ↔
          (dist (wStar.1 p.1) (wStar.1 p.2.2) < dist (wStar.1 p.2.1) (wStar.1 p.2.2) ∨
            (dist (wStar.1 p.1) (wStar.1 p.2.2) = dist (wStar.1 p.2.1) (wStar.1 p.2.2) ∧
              (-1 : ℝ) * inner ℝ (wStar.2 p.1 - wStar.2 p.2.2)
                  ((dist (wStar.1 p.1) (wStar.1 p.2.2))⁻¹ • (wStar.1 p.1 - wStar.1 p.2.2)) ≤
                (-1 : ℝ) * inner ℝ (wStar.2 p.2.1 - wStar.2 p.2.2)
                  ((dist (wStar.1 p.2.1) (wStar.1 p.2.2))⁻¹ •
                    (wStar.1 p.2.1 - wStar.1 p.2.2))))) := by
      intro p hp
      obtain ⟨hmj, hmi, hji⟩ := (Finset.mem_filter.mp hp).2
      let d_fn (s : ℝ) : ℝ := dist (X_ext s p.1) (X_ext s p.2.2) -
        dist (X_ext s p.2.1) (X_ext s p.2.2)
      have hd_tend : Tendsto (fun s ↦ dist (X s p.1) (X s p.2.2) - dist (X s p.2.1) (X s p.2.2))
          (𝓝[<] b) (𝓝 (dist (wStar.1 p.1) (wStar.1 p.2.2) -
            dist (wStar.1 p.2.1) (wStar.1 p.2.2))) :=
        (((hX_tend_i p.1).dist (hX_tend_i p.2.2)).sub ((hX_tend_i p.2.1).dist (hX_tend_i p.2.2)))
      rcases lt_trichotomy (dist (wStar.1 p.1) (wStar.1 p.2.2))
          (dist (wStar.1 p.2.1) (wStar.1 p.2.2)) with hlt | heq | hgt
      · filter_upwards [hd_tend.eventually (Iio_mem_nhds (sub_neg.mpr hlt))] with s hs
        have hlt_s : dist (X s p.1) (X s p.2.2) < dist (X s p.2.1) (X s p.2.2) := sub_neg.mp hs
        exact ⟨hlt_s.ne, by simp [hlt_s, hlt]⟩
      · rcases hw_om with hreg_w | hsr_w
        · exact absurd heq (hreg_w p.1 p.2.1 p.2.2 hmj hmi hji)
        · obtain ⟨hne1, hne2, hv_ne⟩ := hsr_w.2 p.1 p.2.1 p.2.2 hmj hmi hji heq
          have hd_deriv : HasDerivAt d_fn
              (inner ℝ (wStar.2 p.1 - wStar.2 p.2.2)
                  ((dist (wStar.1 p.1) (wStar.1 p.2.2))⁻¹ • (wStar.1 p.1 - wStar.1 p.2.2)) -
                inner ℝ (wStar.2 p.2.1 - wStar.2 p.2.2)
                  ((dist (wStar.1 p.2.1) (wStar.1 p.2.2))⁻¹ • (wStar.1 p.2.1 - wStar.1 p.2.2)))
              b := by
            have hd1 := hasDerivAt_dist_of_ne_euclidean (hX_deriv_b p.1) (hX_deriv_b p.2.2)
              (by simpa [hXb] using hne1)
            have hd2 := hasDerivAt_dist_of_ne_euclidean (hX_deriv_b p.2.1) (hX_deriv_b p.2.2)
              (by simpa [hXb] using hne2)
            simpa [d_fn, hXb] using hd1.fun_sub hd2
          have hd_b : d_fn b = 0 := by simp [d_fn, hXb, heq]
          have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hd_deriv.hasDerivWithinAt).mono_left
            (nhdsWithin_mono b fun s (hs : s ∈ Iio b) ↦
              ⟨Set.mem_Iic.mpr hs.le, Set.mem_compl_singleton_iff.mpr hs.ne⟩)
          rcases lt_or_gt_of_ne hv_ne with hv_lt | hv_gt
          · filter_upwards [hsl.eventually (Iio_mem_nhds (sub_neg.mpr hv_lt)),
              self_mem_nhdsWithin] with s hs_sl hs_lt
            have hs_b : s < b := hs_lt
            rw [slope_def_field, hd_b, sub_zero, div_neg_iff] at hs_sl
            have hdp : 0 < d_fn s := by
              rcases hs_sl with ⟨hpos, _⟩ | ⟨_, hpos_sb⟩
              · exact hpos
              · linarith
            have hd_eq_s : d_fn s =
                dist (X s p.1) (X s p.2.2) - dist (X s p.2.1) (X s p.2.2) := by
              simp [d_fn, (heq_left s hs_b).1]
            have hgt_s : dist (X s p.2.1) (X s p.2.2) < dist (X s p.1) (X s p.2.2) :=
              sub_pos.mp (hd_eq_s ▸ hdp)
            have hv_lt' := hv_lt; rw [heq] at hv_lt'
            exact ⟨hgt_s.ne', by simp [not_lt.mpr hgt_s.le, heq, not_le.mpr hv_lt']⟩
          · filter_upwards [hsl.eventually (Ioi_mem_nhds (sub_pos.mpr hv_gt)),
              self_mem_nhdsWithin] with s hs_sl hs_lt
            have hs_b : s < b := hs_lt
            rw [slope_def_field, hd_b, sub_zero, div_pos_iff] at hs_sl
            have hdn : d_fn s < 0 := by
              rcases hs_sl with ⟨_, hpos_sb⟩ | ⟨hneg, _⟩
              · linarith
              · exact hneg
            have hd_eq_s : d_fn s =
                dist (X s p.1) (X s p.2.2) - dist (X s p.2.1) (X s p.2.2) := by
              simp [d_fn, (heq_left s hs_b).1]
            have hlt_s : dist (X s p.1) (X s p.2.2) < dist (X s p.2.1) (X s p.2.2) :=
              sub_neg.mp (hd_eq_s ▸ hdn)
            have hv_gt' := hv_gt; rw [heq] at hv_gt'
            exact ⟨hlt_s.ne, by simp [hlt_s, heq, hv_gt'.le]⟩
      · filter_upwards [hd_tend.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))] with s hs
        have hgt_s : dist (X s p.2.1) (X s p.2.2) < dist (X s p.1) (X s p.2.2) := sub_pos.mp hs
        exact ⟨hgt_s.ne', by simp [not_lt.mpr hgt_s.le, not_lt.mpr hgt.le, hgt.ne']⟩
    have hev_all := (Filter.eventually_all_finset T_all).mpr htriple
    rw [eventually_nhdsWithin_iff] at hev_all
    obtain ⟨η, hη_pos, hball_η⟩ := Metric.eventually_nhds_iff.mp hev_all
    let c : ℝ := max a (b - η / 2)
    have hcb : c < b := max_lt hab (by linarith [hη_pos])
    refine ⟨c, ⟨le_max_left _ _, hcb⟩, fun s hs ↦ ?_⟩
    have hs_dist : dist s b < η := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
      have hle : b - η / 2 ≤ c := le_max_right _ _
      linarith [hs.1, hη_pos]
    have hall_s := hball_η hs_dist hs.2
    have hreg_s : isRegularAgentState (X s) (V s) := fun m j i hmj hmi hji ↦
      (hall_s (m, j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj, hmi, hji⟩)).1
    refine ⟨hreg_s, fun i ↦ ?_⟩
    rw [resolvedAgentVelField_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · congr 1
      simp only [resolvedWeightMatrix_def, resolvedRankMass_def]
      congr 4; ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hmi : m = i
      · subst hmi
        simp only [dist_self, true_or]
        constructor
        · intro _
          rcases lt_or_eq_of_le (dist_nonneg (x := wStar.1 j) (y := wStar.1 m)) with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, trivial⟩
        · intro _
          rcases lt_or_eq_of_le (dist_nonneg (x := X s j) (y := X s m)) with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, trivial⟩
      · by_cases hmj : m = j
        · subst hmj; simp
        · have hp_s := hall_s (m, j, i)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj, hmi, hji⟩)
          simp only [hmi, hmj, false_or]
          constructor
          · rintro (hlt | ⟨heq, _⟩)
            · exact hp_s.2.mp hlt
            · exact absurd heq hp_s.1
          · exact fun hrhs ↦ Or.inl (hp_s.2.mpr hrhs)
  obtain ⟨c, hc_mem, hc_reg⟩ := hev_left_reg
  refine ⟨δ, hδ_pos, X_ext, V_ext, ?_, fun t ht ↦ heq_left t ht.2, hXb, hVb⟩
  rw [isAgentTrajectory_iff, interior_Ioo]
  refine ⟨fun i ↦ ⟨hX_cont i, hV_cont i⟩, fun i t ht ↦ ?_, fun t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · rcases lt_trichotomy t b with htb | htb_eq | hbt
    · rw [(heq_left t htb).2]
      exact (htraj.2.1 i t (by rw [interior_Ioo]; exact ⟨ht.1, htb⟩)).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds ht.1 htb) fun s hs ↦ congrFun (heq_left s hs.2).1 i)
    · subst htb_eq
      rw [hVb]; exact hX_deriv_b i
    · have ht_loc : t - b ∈ interior (Ioo (-δ) δ) := by
        rw [interior_Ioo]; exact ⟨by linarith [hδ_pos], by linarith [ht.2]⟩
      have hd1 := hloc.2.1 i (t - b) ht_loc
      have hd2 : HasDerivAt (fun s : ℝ ↦ s - b) 1 t := by
        simpa using (hasDerivAt_id t).sub_const b
      have hd_comp : HasDerivAt (fun s : ℝ ↦ X_loc (s - b) i) (V_loc (t - b) i) t := by
        simpa [Function.comp_def, one_smul] using HasDerivAt.scomp t hd1 hd2
      rw [(heq_right t hbt.le).2]
      exact hd_comp.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hbt) fun s (hs : b < s) ↦
          congrFun (heq_right s hs.le).1 i)
  · rcases lt_trichotomy t b with htb | htb_eq | hbt
    · rw [(heq_left t htb).1, (heq_left t htb).2]
      exact htraj.2.2.1 t (by rw [interior_Ioo]; exact ⟨ht.1, htb⟩)
    · subst htb_eq
      rw [hXb, hVb]; exact hw_om
    · rw [(heq_right t hbt.le).1, (heq_right t hbt.le).2]
      exact hloc.2.2.1 (t - b)
        (by rw [interior_Ioo]; exact ⟨by linarith [hδ_pos], by linarith [ht.2]⟩)
  · rcases lt_trichotomy t b with htb | htb_eq | hbt
    · obtain ⟨hr, hl⟩ := htraj.2.2.2 i t (by rw [interior_Ioo]; exact ⟨ht.1, htb⟩)
      have hev : (fun s ↦ V_ext s i) =ᶠ[𝓝 t] fun s ↦ V s i :=
        Filter.Eventually.mono (Ioo_mem_nhds ht.1 htb) fun s hs ↦ congrFun (heq_left s hs.2).2 i
      rw [(heq_left t htb).1, (heq_left t htb).2]
      exact ⟨hr.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds,
        hl.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds⟩
    · subst htb_eq
      rw [hXb, hVb]
      have h0_int : (0 : ℝ) ∈ interior (Ioo (-δ) δ) := by
        rw [interior_Ioo]; exact ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
      obtain ⟨hr_loc, _⟩ := hloc.2.2.2 i 0 h0_int
      have hr_loc' : HasDerivWithinAt (fun u ↦ V_loc u i)
          (resolvedAgentVelField K wStar.1 wStar.2 1 i) (Ici (t - t)) (t - t) := by
        simpa [sub_self, hX_loc0, hV_loc0] using hr_loc
      have hd_sh : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t
      have hmr : MapsTo (fun s : ℝ ↦ s - t) (Ici t) (Ici (t - t)) :=
        fun s (hs : t ≤ s) ↦ by rw [mem_Ici]; linarith
      have hr_b : HasDerivWithinAt (fun s ↦ V_ext s i)
          (resolvedAgentVelField K wStar.1 wStar.2 1 i) (Ici t) t := by
        have hcomp : HasDerivWithinAt (fun s : ℝ ↦ V_loc (s - t) i)
            (resolvedAgentVelField K wStar.1 wStar.2 1 i) (Ici t) t := by
          simpa [Function.comp_def, one_smul] using
            HasDerivWithinAt.scomp (h := fun s : ℝ ↦ s - t) t hr_loc'
              hd_sh.hasDerivWithinAt hmr
        exact hcomp.congr_of_eventuallyEq
          (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun s (hs : t ≤ s) ↦
            congrFun (heq_right s hs).2 i))
          (by simp [V_ext])
      let c₁ : ℝ := (c + t) / 2
      have hcc₁ : c < c₁ := by dsimp only [c₁]; linarith [hc_mem.2]
      have hc₁b : c₁ < t := by dsimp only [c₁]; linarith [hc_mem.2]
      have hac₁ : a < c₁ := hc_mem.1.trans_lt hcc₁
      let L_fn (s : ℝ) : Space d := (N : ℝ)⁻¹ • ∑ j : Fin N,
        resolvedWeightMatrix K wStar.1 wStar.2 (-1) i j • (V s j - V s i)
      have hl_b : HasDerivWithinAt (fun s ↦ V_ext s i)
          (resolvedAgentVelField K wStar.1 wStar.2 (-1) i) (Iic t) t :=
        hasDerivWithinAt_Iic_of_tendsto_deriv (f' := L_fn) hc₁b
          ((hV_cont i).mono fun s hs ↦ ⟨hac₁.trans hs.1, hs.2.trans_lt (by linarith [hδ_pos])⟩)
          (fun s hs ↦ by
            have hs_cb : s ∈ Ioo c t := ⟨hcc₁.trans hs.1, hs.2⟩
            have hs_ab : s ∈ Ioo a t := ⟨hc_mem.1.trans_lt hs_cb.1, hs_cb.2⟩
            have hd_v := htraj.hasDerivAt_vel_of_isRegularAgentState
              (by rw [interior_Ioo]; exact hs_ab) (hc_reg s hs_cb).1 i
            dsimp only at hd_v
            rw [← resolvedAgentVelField_eq_topCuckerSmaleField_of_isRegularAgentState
              K (hc_reg s hs_cb).1 1 i, (hc_reg s hs_cb).2 i] at hd_v
            exact hd_v.congr_of_eventuallyEq
              (Filter.Eventually.mono (Ioo_mem_nhds hs_ab.1 hs_ab.2) fun u hu ↦
                congrFun (heq_left u hu.2).2 i))
          (by
            have hsum_tend : ∀ S : Finset (Fin N),
                Tendsto (fun s ↦ ∑ j ∈ S,
                  resolvedWeightMatrix K wStar.1 wStar.2 (-1) i j • (V s j - V s i))
                  (𝓝[<] t)
                  (𝓝 (∑ j ∈ S,
                    resolvedWeightMatrix K wStar.1 wStar.2 (-1) i j •
                      (wStar.2 j - wStar.2 i))) := fun S ↦ by
              induction S using Finset.induction_on with
              | empty => simp
              | insert j S hj ih =>
                  simp only [Finset.sum_insert hj]
                  exact (((hV_tend_i j).sub (hV_tend_i i)).const_smul _).add ih
            rw [resolvedAgentVelField_def]
            exact (hsum_tend Finset.univ).const_smul _)
      exact ⟨hr_b, hl_b⟩
    · have ht_loc : t - b ∈ interior (Ioo (-δ) δ) := by
        rw [interior_Ioo]; exact ⟨by linarith [hδ_pos], by linarith [ht.2]⟩
      obtain ⟨hr_loc, hl_loc⟩ := hloc.2.2.2 i (t - b) ht_loc
      have hd_sh : HasDerivAt (fun s : ℝ ↦ s - b) 1 t := by
        simpa using (hasDerivAt_id t).sub_const b
      have hmr : MapsTo (fun s : ℝ ↦ s - b) (Ici t) (Ici (t - b)) :=
        fun s (hs : t ≤ s) ↦ sub_le_sub_right hs b
      have hml : MapsTo (fun s : ℝ ↦ s - b) (Iic t) (Iic (t - b)) :=
        fun s (hs : s ≤ t) ↦ sub_le_sub_right hs b
      have hev : (fun s ↦ V_ext s i) =ᶠ[𝓝 t] fun s ↦ V_loc (s - b) i :=
        Filter.Eventually.mono (Ioi_mem_nhds hbt) fun s (hs : b < s) ↦
          congrFun (heq_right s hs.le).2 i
      rw [(heq_right t hbt.le).1, (heq_right t hbt.le).2]
      exact ⟨(by simpa [Function.comp_def, one_smul] using
            HasDerivWithinAt.scomp t hr_loc hd_sh.hasDerivWithinAt hmr :
            HasDerivWithinAt (fun s ↦ V_loc (s - b) i) _ (Ici t) t).congr_of_eventuallyEq
          (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds,
        (by simpa [Function.comp_def, one_smul] using
            HasDerivWithinAt.scomp t hl_loc hd_sh.hasDerivWithinAt hml :
            HasDerivWithinAt (fun s ↦ V_loc (s - b) i) _ (Iic t) t).congr_of_eventuallyEq
          (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds⟩

end TrajectoryOperations

end Papers.arxiv_2110_08099
end
