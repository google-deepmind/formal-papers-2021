module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Camilli, Adriano Festa, "A system of
   of Hamilton-Jacobi equations characterizing geodesic centroidal tessellations",
   arXiv:2106.10663 (v3), https://arxiv.org/abs/2106.10663. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10663.MetricExamples
public import Papers.arxiv_2106_10663.ViscosityUniqueness
public import Papers.arxiv_2106_10663.MeanFieldGames

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Semi-Lagrangian Scheme and Single-Component MFG Fixed Point

Formalization of:
* Section 5 (`\eqref{semi_lag_scheme}`, `\eqref{eq:numerics_HJ}`): Legendre–Fenchel conjugate of
  `supportHamiltonian C x` as the convex indicator of `C x`, attainment, monotonicity, additive
  shift, nonexpansiveness, dynamic programming inequalities (exact for constant control fields and
  `O(h^2)`-corrected for general `(L, δ)`-admissible control fields), exact Euclidean Bellman
  identity, first-order consistency of `semiLagrangianStep`, the full Bellman operator
  `semiLagrangianBellmanStep`, the discrete grid interpolation operator `gridLinearInterp` and
  discrete scheme `discreteSLStep` (monotonicity, constant-shift equivariance, Fenchel-conjugate
  running cost), the Euclidean Bellman fixed-point property
  `semiLagrangianBellmanStep_euclidean_fixed_point`, and `numerics_hj_printed_counterexample`
  showing why the printed equation `G_i(U) = 1` in `\eqref{eq:numerics_HJ}` fails while
  `(u(x) - semiLagrangianStep C h u(x)) / h = 1` holds.
* Section 4 (`\eqref{eq:intro_MFG}`–`\eqref{eq:intro_resp}`): single-component (`K = 1`)
  self-consistent Gaussian fixed point realizing posterior responsibilities, mean, covariance, and
  the viscous Mean Field Games PDE system.

(Concrete 2D non-vacuity witnesses reside in `Papers.arxiv_2106_10663.ConcreteWitnesses`.)

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Read against `Camilli_Festa_17_5_22.tex` (`arXiv:2106.10663v3`):

* Section 5 (`\label{sec:numerics}`, `\eqref{semi_lag_scheme}`, `\eqref{eq:numerics_HJ}`):
  `fenchelConjugate_supportHamiltonian_eq_indicator`, `fenchelConjugate_supportHamiltonian_sub_one`,
  `semiLagrangianStep_attained`,
  `semiLagrangianStep_mono`, `semiLagrangianStep_add_const`, `semiLagrangianStep_nonexpansive`,
  `geodesicDist_le_semiLagrangianStep_add`, `geodesicDist_le_semiLagrangianStep_add_of_admissible`,
  `semiLagrangianStep_euclidean_geodesicDist`, `semiLagrangianStep_consistency`,
  `semiLagrangianBellmanStep`, `semiLagrangianBellmanStep_mono`,
  `semiLagrangianBellmanStep_add_const`, `gridLinearInterp`, `gridLinearInterp_mono`,
  `gridLinearInterp_add_const`, `discreteSLStep`, `discreteSLStep_eq_semiLagrangianBellmanStep`,
  `discreteSLStep_mono`, `discreteSLStep_add_const`,
  `discreteSLStep_integrand_eq_fenchelConjugate`,
  `semiLagrangianBellmanStep_euclidean_fixed_point`, `numerics_hj_printed_counterexample`.
* Section 4 (`\eqref{eq:intro_MFG}`–`\eqref{eq:intro_resp}`):
  `mfg_single_component_self_consistent`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section SemiLagrangian

/-- Legendre–Fenchel conjugate of the support Hamiltonian (`\eqref{semi_lag_scheme}`):
`H^*(x, α) = sup_p (⟪p, α⟫ - H(x, p))` equals the convex indicator `I_{C(x)}(α)` (`0` on `C x`,
`⊤` outside `C x`). -/
theorem fenchelConjugate_supportHamiltonian_eq_indicator {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x α : EuclideanSpace ℝ (Fin d)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun p ↦ (supportHamiltonian C x p : EReal)) α =
      @ite _ (α ∈ C x) (Classical.propDecidable _) (0 : EReal) ⊤ := by
  classical
  by_cases hα : α ∈ C x
  · simp only [hα, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le _ fun p ↦ ?_
      have hle : (innerₗ (EuclideanSpace ℝ (Fin d)) p α : ℝ) ≤ supportHamiltonian C x p := by
        change ⟪p, α⟫ ≤ supportHamiltonian C x p
        exact le_csSup (bddAbove_inner_convexBody (C x) p) ⟨α, hα, rfl⟩
      rw [← EReal.coe_sub, EReal.coe_nonpos]
      exact sub_nonpos.mpr hle
    · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun p ↦ (supportHamiltonian C x p : EReal)) 0 α
      simpa using h0
  · simp only [hα, ↓reduceIte]
    have hα' : α ∉ (C x : Set (EuclideanSpace ℝ (Fin d))) := hα
    obtain ⟨f, u, hfu, huα⟩ :=
      geometric_hahn_banach_closed_point (C x).convex (C x).isClosed hα'
    let p : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
    have hf_eq : ∀ q, f q = ⟪p, q⟫ := fun q ↦ by
      rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).apply_symm_apply f,
        InnerProductSpace.toDual_apply_apply]
    obtain ⟨q₀, hq₀, hsup_eq⟩ := exists_mem_supportHamiltonian_eq C x p
    have hgap : 0 < ⟪p, α⟫ - supportHamiltonian C x p := by
      rw [← hsup_eq, ← hf_eq q₀, ← hf_eq α]
      linarith [hfu q₀ hq₀, huα]
    by_contra hne
    have hnot_bot :
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun q ↦ (supportHamiltonian C x q : EReal)) α ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin d)))
        (f := fun q ↦ (supportHamiltonian C x q : EReal))
        (x := 0) (EReal.coe_ne_top _) α
    let M : ℝ :=
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun q ↦ (supportHamiltonian C x q : EReal)) α).toReal + 1
    let t : ℝ := max 0 (M / (⟪p, α⟫ - supportHamiltonian C x p))
    have ht_nn : 0 ≤ t := le_max_left _ _
    have hM_le : M ≤ t * (⟪p, α⟫ - supportHamiltonian C x p) := by
      have hdiv : M / (⟪p, α⟫ - supportHamiltonian C x p) ≤ t := le_max_right _ _
      calc M = (M / (⟪p, α⟫ - supportHamiltonian C x p)) * (⟪p, α⟫ - supportHamiltonian C x p) :=
            (div_mul_cancel₀ M hgap.ne').symm
        _ ≤ t * (⟪p, α⟫ - supportHamiltonian C x p) :=
            mul_le_mul_of_nonneg_right hdiv hgap.le
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun q ↦ (supportHamiltonian C x q : EReal)) (t • p) α
    have hval :
        (innerₗ (EuclideanSpace ℝ (Fin d)) (t • p) α : ℝ) -
          supportHamiltonian C x (t • p) = t * (⟪p, α⟫ - supportHamiltonian C x p) := by
      change ⟪t • p, α⟫ - supportHamiltonian C x (t • p) = _
      rw [real_inner_smul_left, supportHamiltonian_smul_of_nonneg C x p ht_nn]
      ring
    have hcoe_le : ((M : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun q ↦ (supportHamiltonian C x q : EReal)) α := by
      refine le_trans ?_ hsub
      rw [← EReal.coe_sub, hval, EReal.coe_le_coe_iff]
      exact hM_le
    rw [← EReal.coe_toReal hne hnot_bot, EReal.coe_le_coe_iff] at hcoe_le
    dsimp only [M] at hcoe_le
    linarith

/-- For continuous `U`, the image `{U (x - h • α) | α ∈ C x}` in `semiLagrangianStep` is
bounded below. -/
lemma bddBelow_semiLagrangianStep_image_of_continuous {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : Continuous U)
    (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow ((fun α ↦ U (x - h • α)) '' (C x : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((C x).isCompact.image
    (hU.comp (by fun_prop : Continuous fun α : EuclideanSpace ℝ (Fin d) ↦ x - h • α))).bddBelow

/-- Attainment (`\eqref{semi_lag_scheme}`): for continuous `U`, the infimum defining
`semiLagrangianStep C h U x` is attained at some `α ∈ C x`. -/
theorem semiLagrangianStep_attained {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : Continuous U)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ α ∈ C x, semiLagrangianStep C h U x = U (x - h • α) := by
  have hcont : Continuous (fun α : EuclideanSpace ℝ (Fin d) ↦ U (x - h • α)) :=
    hU.comp (by fun_prop)
  obtain ⟨α, hα, hmin⟩ := (C x).isCompact.exists_isMinOn (C x).nonempty hcont.continuousOn
  refine ⟨α, hα, le_antisymm ?_ ?_⟩
  · rw [semiLagrangianStep_def]
    exact csInf_le (bddBelow_semiLagrangianStep_image_of_continuous C h hU x) ⟨α, hα, rfl⟩
  · rw [semiLagrangianStep_def]
    refine le_csInf ((C x).nonempty.image _) ?_
    rintro _ ⟨β, hβ, rfl⟩
    exact hmin hβ

/-- Monotonicity of `semiLagrangianStep C h`: if `U ≤ V` pointwise and `U` is bounded below on
`x - h • C x`, then `semiLagrangianStep C h U x ≤ semiLagrangianStep C h V x`. -/
theorem semiLagrangianStep_mono {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) {U V : EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d))
    (hU : BddBelow ((fun α ↦ U (x - h • α)) '' (C x : Set (EuclideanSpace ℝ (Fin d)))))
    (hUV : ∀ z, U z ≤ V z) :
    semiLagrangianStep C h U x ≤ semiLagrangianStep C h V x := by
  rw [semiLagrangianStep_def, semiLagrangianStep_def]
  refine le_csInf ((C x).nonempty.image _) ?_
  rintro _ ⟨α, hα, rfl⟩
  exact (csInf_le hU ⟨α, hα, rfl⟩).trans (hUV (x - h • α))

/-- Constant-shift equivariance of `semiLagrangianStep C h`: adding a constant `c` to `U` shifts
`semiLagrangianStep C h U x` by `c` whenever `U` is bounded below on `x - h • C x`. -/
theorem semiLagrangianStep_add_const {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) {U : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hU : BddBelow ((fun α ↦ U (x - h • α)) '' (C x : Set (EuclideanSpace ℝ (Fin d))))) :
    semiLagrangianStep C h (fun z ↦ U z + c) x = semiLagrangianStep C h U x + c := by
  obtain ⟨m, hm⟩ := hU
  have hUc : BddBelow ((fun α ↦ U (x - h • α) + c) ''
      (C x : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine ⟨m + c, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    exact add_le_add_left (hm ⟨α, hα, rfl⟩) c
  rw [semiLagrangianStep_def, semiLagrangianStep_def]
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf ((C x).nonempty.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    rw [sub_le_iff_le_add]
    exact csInf_le hUc ⟨α, hα, rfl⟩
  · refine le_csInf ((C x).nonempty.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    exact add_le_add_left (csInf_le ⟨m, hm⟩ ⟨α, hα, rfl⟩) c

/-- `L^∞`-nonexpansiveness of `semiLagrangianStep C h`: if `∀ z, |U z - V z| ≤ M`, then
`|semiLagrangianStep C h U x - semiLagrangianStep C h V x| ≤ M`. -/
theorem semiLagrangianStep_nonexpansive {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) {U V : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hUV : ∀ z, |U z - V z| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    |semiLagrangianStep C h U x - semiLagrangianStep C h V x| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hUV 0)
  by_cases hU : BddBelow ((fun α ↦ U (x - h • α)) ''
      (C x : Set (EuclideanSpace ℝ (Fin d))))
  · obtain ⟨m, hm⟩ := hU
    have hV : BddBelow ((fun α ↦ V (x - h • α)) ''
        (C x : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine ⟨m - M, ?_⟩
      rintro _ ⟨α, hα, rfl⟩
      have h1 := (abs_sub_le_iff.mp (hUV (x - h • α))).1
      linarith [hm ⟨α, hα, rfl⟩]
    rw [semiLagrangianStep_def, semiLagrangianStep_def, abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have hle : sInf ((fun α ↦ U (x - h • α)) ''
          (C x : Set (EuclideanSpace ℝ (Fin d)))) - M ≤
          sInf ((fun α ↦ V (x - h • α)) ''
          (C x : Set (EuclideanSpace ℝ (Fin d)))) := by
        refine le_csInf ((C x).nonempty.image (fun α ↦ V (x - h • α))) ?_
        rintro _ ⟨α, hα, rfl⟩
        rw [sub_le_iff_le_add]
        have h1 := (abs_sub_le_iff.mp (hUV (x - h • α))).1
        linarith [csInf_le ⟨m, hm⟩ ⟨α, hα, rfl⟩]
      linarith
    · have hle : sInf ((fun α ↦ V (x - h • α)) ''
          (C x : Set (EuclideanSpace ℝ (Fin d)))) - M ≤
          sInf ((fun α ↦ U (x - h • α)) ''
          (C x : Set (EuclideanSpace ℝ (Fin d)))) := by
        refine le_csInf ((C x).nonempty.image (fun α ↦ U (x - h • α))) ?_
        rintro _ ⟨α, hα, rfl⟩
        rw [sub_le_iff_le_add]
        have h2 := (abs_sub_le_iff.mp (hUV (x - h • α))).2
        linarith [csInf_le hV ⟨α, hα, rfl⟩]
      linarith
  · have hV : ¬ BddBelow ((fun α ↦ V (x - h • α)) ''
        (C x : Set (EuclideanSpace ℝ (Fin d)))) := by
      rintro ⟨m, hm⟩
      apply hU
      refine ⟨m - M, ?_⟩
      rintro _ ⟨α, hα, rfl⟩
      have h2 := (abs_sub_le_iff.mp (hUV (x - h • α))).2
      linarith [hm ⟨α, hα, rfl⟩]
    rw [semiLagrangianStep_def, semiLagrangianStep_def,
      Real.sInf_of_not_bddBelow hU, Real.sInf_of_not_bddBelow hV, sub_self, abs_zero]
    exact hM

/-- Exact discrete dynamic-programming lower bound for a constant `(L, δ)`-admissible control
field (`∀ z, C z = C x`): for `u(z) = -ω + geodesicDist C y z` and `0 ≤ h`,
`u x ≤ semiLagrangianStep C h u x + h`. -/
theorem geodesicDist_le_semiLagrangianStep_add {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (y x : EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (hC_const : ∀ z, C z = C x) {h : ℝ} (hh : 0 ≤ h) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -ω + geodesicDist C y z
    u x ≤ semiLagrangianStep C h u x + h := by
  intro u
  rw [semiLagrangianStep_def, ← sub_le_iff_le_add]
  refine le_csInf ((C x).nonempty.image _) ?_
  rintro _ ⟨α, hα, rfl⟩
  let X : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (x - h • α) + t • α
  have hlip : LipschitzWith ‖α‖₊ X := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    dsimp only [X]
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, coe_nnNorm, Real.norm_eq_abs,
      ← Real.dist_eq, mul_comm]
  have htraj : IsControlTraj C (x - h • α) x h X := by
    refine ⟨hh, by simp [X], by simp [X], hlip.continuous.continuousOn, ∅, fun _ ↦ α,
      fun t _ ↦ ⟨?_, ?_⟩, ⟨‖α‖₊, hlip.lipschitzOnWith⟩⟩
    · simpa only [X, id, one_smul] using ((hasDerivAt_id t).smul_const α).const_add (x - h • α)
    · rw [hC_const (X t)]
      exact hα
  have hstep : geodesicDist C (x - h • α) x ≤ h := geodesicDist_le_of_isControlTraj htraj
  have htri := geodesicDist_triangle hC y (x - h • α) x
  dsimp only [u]
  linarith

/-- Approximate discrete dynamic-programming lower bound for a general spatially varying
`(L, δ)`-admissible control field `C`: if `∀ α ∈ C x, ‖α‖ ≤ R`, then for
`u(z) = -ω + geodesicDist C y z` and `0 ≤ h`,
`u x ≤ semiLagrangianStep C h u x + h + (L * R / δ) * h ^ 2`. -/
theorem geodesicDist_le_semiLagrangianStep_add_of_admissible {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (y x : EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    {R : ℝ} (hR : ∀ α ∈ C x, ‖α‖ ≤ R) {h : ℝ} (hh : 0 ≤ h) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -ω + geodesicDist C y z
    u x ≤ semiLagrangianStep C h u x + h + (L * R / δ) * h ^ 2 := by
  intro u
  rcases hC with ⟨hL, hδ, h0C, hLip, hball⟩
  have hC' : IsAdmissibleControlField C L δ := ⟨hL, hδ, h0C, hLip, hball⟩
  rw [semiLagrangianStep_def, add_assoc, ← sub_le_iff_le_add]
  refine le_csInf ((C x).nonempty.image _) ?_
  rintro _ ⟨α, hα, rfl⟩
  have hαR : ‖α‖ ≤ R := hR α hα
  have hR_nn : 0 ≤ R := (norm_nonneg α).trans hαR
  let r : ℝ := L * h * ‖α‖
  have hr_nn : 0 ≤ r := by positivity
  let c : ℝ := δ / (δ + r)
  have hc_pos : 0 < c := div_pos hδ (by linarith)
  let T : ℝ := h * ((δ + r) / δ)
  have hT_nn : 0 ≤ T := mul_nonneg hh (div_nonneg (by linarith) hδ.le)
  let X : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (x - h • α) + (s * c) • α
  have hXT : X T = x := by
    dsimp only [X, T, c]
    have hmul : (h * ((δ + r) / δ)) * (δ / (δ + r)) = h := by
      field_simp [hδ.ne', show δ + r ≠ 0 by linarith]
    rw [hmul, sub_add_cancel]
  have hX_mem : ∀ s ∈ Set.Icc 0 T, c • α ∈ C (X s) := by
    intro s hs
    have hdist_X : dist (X s) x ≤ h * ‖α‖ := by
      rw [dist_eq_norm]
      dsimp only [X]
      have hsc_nn : 0 ≤ s * c := mul_nonneg hs.1 hc_pos.le
      have hsc_le : s * c ≤ h := by
        calc s * c ≤ T * c := mul_le_mul_of_nonneg_right hs.2 hc_pos.le
          _ = h := by dsimp only [T, c]; field_simp [hδ.ne', show δ + r ≠ 0 by linarith]
      rw [show (x - h • α) + (s * c) • α - x = (s * c - h) • α by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg α)
    have hdist_C : dist (C (X s)) (C x) ≤ r := by
      calc dist (C (X s)) (C x) ≤ L * dist (X s) x := hLip (X s) x
        _ ≤ L * (h * ‖α‖) := mul_le_mul_of_nonneg_left hdist_X hL.le
        _ = r := by dsimp only [r]; ring
    exact smul_mem_of_closedBall_subset_of_dist_le hδ hr_nn (hball (X s)) hα hdist_C
  have hderiv : ∀ s : ℝ, HasDerivAt X (c • α) s := fun s ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ * c) • α) ((1 * c) • α) s :=
      ((hasDerivAt_id s).mul_const c).smul_const α
    rw [one_mul] at h1
    simpa only [X] using h1.const_add (x - h • α)
  have hlip : LipschitzWith ‖c • α‖₊ X := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    dsimp only [X]
    rw [dist_add_left, dist_eq_norm, ← sub_smul, ← sub_mul, norm_smul, Real.norm_eq_abs,
      abs_mul, coe_nnNorm, norm_smul, Real.norm_eq_abs, Real.dist_eq]
    ring_nf
    exact le_rfl
  have htraj : IsControlTraj C (x - h • α) x T X :=
    ⟨hT_nn, by simp [X], hXT, hlip.continuous.continuousOn, ∅, fun _ ↦ c • α,
      fun s hs ↦ ⟨hderiv s, hX_mem s hs.1⟩, ⟨‖c • α‖₊, hlip.lipschitzOnWith⟩⟩
  have hstep : geodesicDist C (x - h • α) x ≤ T := geodesicDist_le_of_isControlTraj htraj
  have hT_le : T ≤ h + (L * R / δ) * h ^ 2 := by
    have hT_eq : T = h + (L * ‖α‖ / δ) * h ^ 2 := by
      dsimp only [T, r]
      field_simp [hδ.ne']
    rw [hT_eq]
    gcongr
  have htri := geodesicDist_triangle hC' y (x - h • α) x
  dsimp only [u]
  linarith

/-- Exact Euclidean Bellman identity (`\eqref{semi_lag_scheme}` with `C = euclideanControlField`):
for `u(z) = -ω + dist y z` and `0 ≤ h`,
`semiLagrangianStep euclideanControlField h u x + h = max (-ω + h) (u x)`. -/
theorem semiLagrangianStep_euclidean_geodesicDist {d : ℕ}
    (y x : EuclideanSpace ℝ (Fin d)) (ω : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -ω + dist y z
    semiLagrangianStep euclideanControlField h u x + h = max (-ω + h) (u x) := by
  intro u
  have hu_cont : Continuous u := continuous_const.add (continuous_const.dist continuous_id)
  have hC_const : ∀ z, euclideanControlField (d := d) z = euclideanControlField x := fun _ ↦ rfl
  refine le_antisymm ?_ ?_
  · rcases le_or_gt (dist y x) h with hle | hlt
    · let α : EuclideanSpace ℝ (Fin d) := if h = 0 then 0 else h⁻¹ • (x - y)
      have hα_mem : α ∈ euclideanControlField x := by
        change α ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only [α]
        split_ifs with h0
        · simp
        · have hh_pos : 0 < h := lt_of_le_of_ne hh (Ne.symm h0)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh), ← dist_eq_norm, dist_comm x y,
            ← div_eq_inv_mul]
          exact (div_le_one hh_pos).mpr hle
      have hval : u (x - h • α) = -ω := by
        dsimp only [u, α]
        split_ifs with h0
        · subst h0
          have hd0 : dist y x = 0 := le_antisymm hle dist_nonneg
          simp [hd0]
        · rw [smul_smul, mul_inv_cancel₀ h0, one_smul, sub_sub_cancel, dist_self, add_zero]
      have hinf_le : semiLagrangianStep euclideanControlField h u x ≤ -ω := by
        rw [semiLagrangianStep_def, ← hval]
        exact csInf_le (bddBelow_semiLagrangianStep_image_of_continuous _ h hu_cont x)
          ⟨α, hα_mem, rfl⟩
      linarith [le_max_left (-ω + h) (u x)]
    · have hd_pos : 0 < dist y x := lt_of_le_of_lt hh hlt
      let α : EuclideanSpace ℝ (Fin d) := (dist y x)⁻¹ • (x - y)
      have hα_mem : α ∈ euclideanControlField x := by
        change α ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only [α]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm,
          dist_comm x y, inv_mul_cancel₀ hd_pos.ne']
      have hpt : x - h • α = y - (1 - h / dist y x) • (y - x) := by
        dsimp only [α]
        rw [smul_smul, div_eq_mul_inv]
        module
      have hsub_nn : 0 ≤ 1 - h / dist y x := sub_nonneg.mpr ((div_le_one hd_pos).mpr hlt.le)
      have hdist_val : dist y (x - h • α) = dist y x - h := by
        rw [hpt, dist_eq_norm, sub_sub_self, norm_smul,
          Real.norm_of_nonneg hsub_nn, ← dist_eq_norm, sub_mul, one_mul,
          div_mul_cancel₀ _ hd_pos.ne']
      have hval : u (x - h • α) = u x - h := by
        dsimp only [u]
        rw [hdist_val]
        ring
      have hinf_le : semiLagrangianStep euclideanControlField h u x ≤ u x - h := by
        rw [semiLagrangianStep_def, ← hval]
        exact csInf_le (bddBelow_semiLagrangianStep_image_of_continuous _ h hu_cont x)
          ⟨α, hα_mem, rfl⟩
      linarith [le_max_right (-ω + h) (u x)]
  · refine max_le ?_ ?_
    · rw [semiLagrangianStep_def]
      have hω : -ω ≤ sInf ((fun α ↦ u (x - h • α)) ''
          (euclideanControlField x : Set (EuclideanSpace ℝ (Fin d)))) := by
        refine le_csInf ((euclideanControlField x).nonempty.image _) ?_
        rintro _ ⟨α, _, rfl⟩
        dsimp only [u]
        linarith [dist_nonneg (x := y) (y := x - h • α)]
      linarith
    · have hgd := geodesicDist_le_semiLagrangianStep_add
        (isAdmissible_euclideanControlField (d := d)).1 y x ω hC_const hh
      have heq : (fun z ↦ -ω + geodesicDist euclideanControlField y z) = u := by
        ext z
        simp only [u, (geodesicDist_euclidean y z).1]
      rwa [heq] at hgd

/-- First-order consistency of the semi-Lagrangian operator (`\eqref{semi_lag_scheme}`):
for any `φ` differentiable at `x`, `(φ x - semiLagrangianStep C h φ x) / h → H(x, ∇φ(x))` as
`h → 0^+`. -/
theorem semiLagrangianStep_consistency {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) :
    Tendsto (fun h : ℝ ↦ (φ x - semiLagrangianStep C h φ x) / h) (𝓝[>] 0)
      (𝓝 (supportHamiltonian C x (gradient φ x))) := by
  let p : EuclideanSpace ℝ (Fin d) := gradient φ x
  have hgrad : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ p) x :=
    hφ.hasFDerivAt.congr_fderiv (by simp [p, gradient])
  obtain ⟨R, hR_pos, hR⟩ := (C x).isCompact.isBounded.exists_pos_norm_le
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let ε₁ : ℝ := ε / (2 * R)
  have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (hgrad.isLittleO.def hε₁_pos)
  refine ⟨r / R, div_pos hr_pos hR_pos, fun {h} hh_pos hh_dist ↦ ?_⟩
  have hh_lt : h < r / R := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_dist
    exact hh_dist
  have hrem : ∀ α ∈ C x, |φ (x - h • α) - φ x + h * ⟪p, α⟫| ≤ (ε / 2) * h := fun α hα ↦ by
    have hball : x - h • α ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, show (x - h • α) - x = -h • α by module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh_pos]
      have hleR : h * ‖α‖ ≤ h * R := mul_le_mul_of_nonneg_left (hR α hα) hh_pos.le
      have hltR : h * R < r := (lt_div_iff₀ hR_pos).mp hh_lt
      nlinarith [norm_nonneg α]
    have ho := hr_ball hball
    dsimp only [Set.mem_ofPred_eq] at ho
    rw [show (x - h • α) - x = -(h • α) by module, map_neg, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg hh_pos.le,
      Real.norm_eq_abs] at ho
    have hrhs : ε₁ * (h * ‖α‖) ≤ (ε / 2) * h := by
      calc ε₁ * (h * ‖α‖) ≤ ε₁ * (h * R) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hR α hα) hh_pos.le) hε₁_pos.le
        _ = (ε / 2) * h := by dsimp only [ε₁]; field_simp [hR_pos.ne']
    have heq : φ (x - h • α) - φ x - -(h * ⟪p, α⟫) = φ (x - h • α) - φ x + h * ⟪p, α⟫ := by ring
    rw [heq] at ho
    linarith
  have hbdd : BddBelow ((fun α ↦ φ (x - h • α)) ''
      (C x : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine ⟨φ x - h * supportHamiltonian C x p - (ε / 2) * h, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    have hlow := (abs_le.mp (hrem α hα)).1
    have hsup : ⟪p, α⟫ ≤ supportHamiltonian C x p :=
      le_csSup (bddAbove_inner_convexBody (C x) p) ⟨α, hα, rfl⟩
    nlinarith [hh_pos.le]
  have hlower : φ x - h * supportHamiltonian C x p - (ε / 2) * h ≤
      semiLagrangianStep C h φ x := by
    rw [semiLagrangianStep_def]
    refine le_csInf ((C x).nonempty.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    have hlow := (abs_le.mp (hrem α hα)).1
    have hsup : ⟪p, α⟫ ≤ supportHamiltonian C x p :=
      le_csSup (bddAbove_inner_convexBody (C x) p) ⟨α, hα, rfl⟩
    nlinarith [hh_pos.le]
  obtain ⟨α₀, hα₀, hα₀_eq⟩ := exists_mem_supportHamiltonian_eq C x p
  have hupper : semiLagrangianStep C h φ x ≤
      φ x - h * supportHamiltonian C x p + (ε / 2) * h := by
    have hup := (abs_le.mp (hrem α₀ hα₀)).2
    have hinf : semiLagrangianStep C h φ x ≤ φ (x - h • α₀) := by
      rw [semiLagrangianStep_def]
      exact csInf_le hbdd ⟨α₀, hα₀, rfl⟩
    rw [hα₀_eq] at hup
    linarith
  have habs_num : |φ x - semiLagrangianStep C h φ x - h * supportHamiltonian C x p| ≤
      (ε / 2) * h := by
    rw [abs_le]
    constructor <;> linarith
  have hdiv_le : |(φ x - semiLagrangianStep C h φ x) / h - supportHamiltonian C x p| ≤ ε / 2 := by
    have hquot : (φ x - semiLagrangianStep C h φ x) / h - supportHamiltonian C x p =
        (φ x - semiLagrangianStep C h φ x - h * supportHamiltonian C x p) / h := by
      field_simp [hh_pos.ne']
    rw [hquot, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    exact habs_num
  rw [Real.dist_eq]
  linarith

/-- Full semi-Lagrangian Bellman operator (`\eqref{semi_lag_scheme}` with `L(x, α) = I_{C(x)}(α)`):
`G(U)(x) = inf_{α ∈ C(x)} {U(x - h • α) + h} = semiLagrangianStep C h U x + h`. -/
@[expose] def semiLagrangianBellmanStep {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  semiLagrangianStep C h U x + h

/-- Defining formula for `semiLagrangianBellmanStep`. -/
theorem semiLagrangianBellmanStep_def {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    semiLagrangianBellmanStep C h U x = semiLagrangianStep C h U x + h := rfl

/-- `@[simp]` evaluation formula for `semiLagrangianBellmanStep`. -/
@[simp]
theorem semiLagrangianBellmanStep_apply {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    semiLagrangianBellmanStep C h U x = semiLagrangianStep C h U x + h := rfl

/-- Monotonicity of `semiLagrangianBellmanStep C h`: if `U ≤ V` pointwise and `U` is bounded
below on `x - h • C x`, then `semiLagrangianBellmanStep C h U x ≤
  semiLagrangianBellmanStep C h V x`. -/
theorem semiLagrangianBellmanStep_mono {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) {U V : EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d))
    (hU : BddBelow ((fun α ↦ U (x - h • α)) '' (C x : Set (EuclideanSpace ℝ (Fin d)))))
    (hUV : ∀ z, U z ≤ V z) :
    semiLagrangianBellmanStep C h U x ≤ semiLagrangianBellmanStep C h V x :=
  add_le_add_left (semiLagrangianStep_mono C h x hU hUV) h

/-- Constant-shift equivariance of `semiLagrangianBellmanStep C h`. -/
theorem semiLagrangianBellmanStep_add_const {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) {U : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hU : BddBelow ((fun α ↦ U (x - h • α)) '' (C x : Set (EuclideanSpace ℝ (Fin d))))) :
    semiLagrangianBellmanStep C h (fun z ↦ U z + c) x =
      semiLagrangianBellmanStep C h U x + c := by
  simp only [semiLagrangianBellmanStep_apply]
  rw [semiLagrangianStep_add_const C h c x hU]
  ring

/-- Convex-combination grid interpolation operator `\mathbb{I}[U](z) = ∑ j, w(z)_j U_j`
(`Camilli_Festa_17_5_22.tex`, `\eqref{semi_lag_scheme}`). -/
@[expose] def gridLinearInterp {d N : ℕ}
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (U : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin N, w z j * U j

/-- Defining formula for `gridLinearInterp`. -/
theorem gridLinearInterp_def {d N : ℕ}
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (U : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    gridLinearInterp w U z = ∑ j : Fin N, w z j * U j := rfl

/-- `@[simp]` evaluation formula for `gridLinearInterp`. -/
@[simp]
theorem gridLinearInterp_apply {d N : ℕ}
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (U : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    gridLinearInterp w U z = ∑ j : Fin N, w z j * U j := rfl

/-- Monotonicity of `gridLinearInterp` under nonnegative weights `w z j ≥ 0`. -/
theorem gridLinearInterp_mono {d N : ℕ}
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (hw_nn : ∀ z j, 0 ≤ w z j)
    {U V : Fin N → ℝ} (hUV : ∀ j, U j ≤ V j)
    (z : EuclideanSpace ℝ (Fin d)) :
    gridLinearInterp w U z ≤ gridLinearInterp w V z :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hUV j) (hw_nn z j)

/-- Constant-shift equivariance of `gridLinearInterp` under partition-of-unity weights
`∑ j, w z j = 1`. -/
theorem gridLinearInterp_add_const {d N : ℕ}
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (hw_sum : ∀ z, ∑ j : Fin N, w z j = 1)
    (U : Fin N → ℝ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    gridLinearInterp w (fun j ↦ U j + c) z = gridLinearInterp w U z + c := by
  simp only [gridLinearInterp_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum z,
    one_mul]

/-- Discrete grid semi-Lagrangian Bellman operator (`\eqref{semi_lag_scheme}`):
`G_i(U) = inf_{α ∈ C(X_i)} { \mathbb{I}[U](X_i - h • α) + h }`. -/
@[expose] def discreteSLStep {d N : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (X : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (h : ℝ) (U : Fin N → ℝ) (i : Fin N) : ℝ :=
  sInf ((fun α ↦ gridLinearInterp w U (X i - h • α) + h) ''
    (C (X i) : Set (EuclideanSpace ℝ (Fin d))))

/-- Defining formula for `discreteSLStep`. -/
theorem discreteSLStep_def {d N : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (X : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (h : ℝ) (U : Fin N → ℝ) (i : Fin N) :
    discreteSLStep C X w h U i =
      sInf ((fun α ↦ gridLinearInterp w U (X i - h • α) + h) ''
        (C (X i) : Set (EuclideanSpace ℝ (Fin d)))) := rfl

/-- `@[simp]` evaluation formula for `discreteSLStep`. -/
@[simp]
theorem discreteSLStep_apply {d N : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (X : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (h : ℝ) (U : Fin N → ℝ) (i : Fin N) :
    discreteSLStep C X w h U i =
      sInf ((fun α ↦ gridLinearInterp w U (X i - h • α) + h) ''
        (C (X i) : Set (EuclideanSpace ℝ (Fin d)))) := rfl

/-- Relation between `discreteSLStep` and `semiLagrangianBellmanStep` applied to
`gridLinearInterp w U` when the interpolated values on `X i - h • C (X i)` are bounded below. -/
theorem discreteSLStep_eq_semiLagrangianBellmanStep {d N : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (X : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (h : ℝ) (U : Fin N → ℝ) (i : Fin N)
    (hbdd : BddBelow ((fun α ↦ gridLinearInterp w U (X i - h • α)) ''
      (C (X i) : Set (EuclideanSpace ℝ (Fin d))))) :
    discreteSLStep C X w h U i =
      semiLagrangianBellmanStep C h (gridLinearInterp w U) (X i) := by
  rw [discreteSLStep_def, semiLagrangianBellmanStep_def, semiLagrangianStep_def]
  have hbdd_add : BddBelow ((fun α ↦ gridLinearInterp w U (X i - h • α) + h) ''
      (C (X i) : Set (EuclideanSpace ℝ (Fin d)))) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨m + h, by rintro _ ⟨α, hα, rfl⟩; exact add_le_add_left (hm ⟨α, hα, rfl⟩) h⟩
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf ((C (X i)).nonempty.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    rw [sub_le_iff_le_add]
    exact csInf_le hbdd_add ⟨α, hα, rfl⟩
  · refine le_csInf ((C (X i)).nonempty.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    exact add_le_add_left (csInf_le hbdd ⟨α, hα, rfl⟩) h

/-- Under barycentric weights (`0 ≤ w z j` and `∑ j, w z j = 1`), the candidate set of
`discreteSLStep` is always bounded below by `(Finset.univ.inf' hN U) + h`. -/
lemma bddBelow_discreteSLStep_image {d N : ℕ} [NeZero N]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (X : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (hw_nn : ∀ z j, 0 ≤ w z j)
    (hw_sum : ∀ z, ∑ j : Fin N, w z j = 1)
    (h : ℝ) (U : Fin N → ℝ) (i : Fin N) :
    BddBelow ((fun α ↦ gridLinearInterp w U (X i - h • α) + h) ''
      (C (X i) : Set (EuclideanSpace ℝ (Fin d)))) := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty U
  refine ⟨m + h, ?_⟩
  rintro _ ⟨α, _, rfl⟩
  have hm_le : m ≤ gridLinearInterp w U (X i - h • α) := by
    calc m = gridLinearInterp w (fun _ ↦ m) (X i - h • α) := by
          simp only [gridLinearInterp_apply, ← Finset.sum_mul, hw_sum _, one_mul]
      _ ≤ gridLinearInterp w U (X i - h • α) :=
          gridLinearInterp_mono w hw_nn (fun j ↦ Finset.inf'_le U (Finset.mem_univ j)) _
  linarith

/-- Discrete monotonicity (`\eqref{semi_lag_scheme}`): under nonnegative weights `w z j ≥ 0`,
`U ≤ V` pointwise implies `discreteSLStep C X w h U i ≤ discreteSLStep C X w h V i`. -/
theorem discreteSLStep_mono {d N : ℕ} [NeZero N]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (X : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (hw_nn : ∀ z j, 0 ≤ w z j)
    (hw_sum : ∀ z, ∑ j : Fin N, w z j = 1)
    (h : ℝ) {U V : Fin N → ℝ} (hUV : ∀ j, U j ≤ V j) (i : Fin N) :
    discreteSLStep C X w h U i ≤ discreteSLStep C X w h V i := by
  rw [discreteSLStep_def, discreteSLStep_def]
  refine le_csInf ((C (X i)).nonempty.image _) ?_
  rintro _ ⟨α, hα, rfl⟩
  have hle := csInf_le (bddBelow_discreteSLStep_image C X w hw_nn hw_sum h U i) ⟨α, hα, rfl⟩
  have hinterp := gridLinearInterp_mono w hw_nn hUV (X i - h • α)
  linarith

/-- Discrete constant-shift equivariance (`\eqref{semi_lag_scheme}`): under barycentric weights
(`0 ≤ w z j` and `∑ j, w z j = 1`), `discreteSLStep C X w h (fun j ↦ U j + c) i =
discreteSLStep C X w h U i + c`. -/
theorem discreteSLStep_add_const {d N : ℕ} [NeZero N]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (X : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (hw_nn : ∀ z j, 0 ≤ w z j)
    (hw_sum : ∀ z, ∑ j : Fin N, w z j = 1)
    (h : ℝ) (U : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    discreteSLStep C X w h (fun j ↦ U j + c) i = discreteSLStep C X w h U i + c := by
  have hbdd : BddBelow ((fun α ↦ gridLinearInterp w U (X i - h • α)) ''
      (C (X i) : Set (EuclideanSpace ℝ (Fin d)))) := by
    obtain ⟨M, hM⟩ := bddBelow_discreteSLStep_image C X w hw_nn hw_sum h U i
    refine ⟨M - h, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    linarith [hM ⟨α, hα, rfl⟩]
  have hbdd_c : BddBelow ((fun α ↦ gridLinearInterp w (fun j ↦ U j + c) (X i - h • α)) ''
      (C (X i) : Set (EuclideanSpace ℝ (Fin d)))) := by
    obtain ⟨M, hM⟩ := bddBelow_discreteSLStep_image C X w hw_nn hw_sum h (fun j ↦ U j + c) i
    refine ⟨M - h, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    linarith [hM ⟨α, hα, rfl⟩]
  rw [discreteSLStep_eq_semiLagrangianBellmanStep C X w h (fun j ↦ U j + c) i hbdd_c,
    discreteSLStep_eq_semiLagrangianBellmanStep C X w h U i hbdd]
  have hcongr : gridLinearInterp w (fun j ↦ U j + c) = fun z ↦ gridLinearInterp w U z + c := by
    ext z; exact gridLinearInterp_add_const w hw_sum U c z
  rw [hcongr]
  exact semiLagrangianBellmanStep_add_const C h c (X i) hbdd

/-- Legendre–Fenchel conjugate of the shifted eikonal Hamiltonian `H(x, p) - 1`
(`\eqref{semi_lag_scheme}` for `H(x, Du) = 1`): `(H(x, ·) - 1)^*(α) = 1 + H^*(x, α)`. -/
theorem fenchelConjugate_supportHamiltonian_sub_one {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x α : EuclideanSpace ℝ (Fin d)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun p ↦ ((supportHamiltonian C x p - 1 : ℝ) : EReal)) α =
      (1 : EReal) +
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun p ↦ (supportHamiltonian C x p : EReal)) α := by
  classical
  have hfun : (fun p ↦ ((supportHamiltonian C x p - 1 : ℝ) : EReal)) =
      fun p ↦ (supportHamiltonian C x p : EReal) + ((-1 : ℝ) : EReal) := by
    ext p
    rw [sub_eq_add_neg, EReal.coe_add]
  rw [hfun, TauCeti.fenchelConjugate_add_const, fenchelConjugate_supportHamiltonian_eq_indicator]
  by_cases hα : α ∈ C x
  · simp only [hα, ↓reduceIte, add_zero]
    norm_num
  · simp only [hα, ↓reduceIte, EReal.top_sub_coe]
    exact (EReal.add_top_of_ne_bot (EReal.coe_one ▸ EReal.coe_ne_bot 1)).symm

/-- Fenchel-conjugate Legendre transform form of the discrete running cost
`\eqref{semi_lag_scheme}` for the eikonal Hamiltonian `H(x, Du) = 1`: with running cost
`L(x, α) = (H(x, ·) - 1)^*(α) = 1 + H^*(x, α)` (`1` on `C x` and `⊤` outside `C x`),
`(gridLinearInterp w U (X i - h • α) : EReal) + h * (1 + H^*(X i, α))` equals
`gridLinearInterp w U (X i - h • α) + h` on `C (X i)` and `⊤` outside `C (X i)` (for `0 < h`). -/
theorem discreteSLStep_integrand_eq_fenchelConjugate {d N : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (X : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    {h : ℝ} (hh : 0 < h) (U : Fin N → ℝ) (i : Fin N)
    (α : EuclideanSpace ℝ (Fin d)) :
    ((gridLinearInterp w U (X i - h • α) : ℝ) : EReal) +
        ((h : ℝ) : EReal) *
          ((1 : EReal) +
            TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
              (fun p ↦ (supportHamiltonian C (X i) p : EReal)) α) =
      @ite _ (α ∈ C (X i)) (Classical.propDecidable _)
        (((gridLinearInterp w U (X i - h • α) + h : ℝ) : EReal)) ⊤ := by
  classical
  rw [fenchelConjugate_supportHamiltonian_eq_indicator]
  by_cases hα : α ∈ C (X i)
  · simp only [hα, ↓reduceIte, add_zero, mul_one]
    rw [EReal.coe_add]
  · simp only [hα, ↓reduceIte, EReal.add_top_of_ne_bot (EReal.coe_one ▸ EReal.coe_ne_bot 1),
      EReal.mul_top_of_pos (EReal.coe_pos.mpr hh),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- Euclidean Bellman fixed-point property (`\eqref{semi_lag_scheme}` vs. `\eqref{eq:numerics_HJ}`):
for `u(z) = dist y z` (`ω = 0`) and `0 ≤ h`,
1. whenever `h ≤ dist y x`, `semiLagrangianBellmanStep euclideanControlField h u x = u x` (i.e.
   `G(u)(x) = u(x)`, NOT `G(u)(x) = 1`), and for `0 < h`, the incremental quotient
   `(u x - semiLagrangianStep euclideanControlField h u x) / h = 1`;
2. at the generator `x = y`, `semiLagrangianBellmanStep euclideanControlField h u y = h`. -/
theorem semiLagrangianBellmanStep_euclidean_fixed_point {d : ℕ}
    (y x : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 ≤ h) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ dist y z
    (h ≤ dist y x → semiLagrangianBellmanStep euclideanControlField h u x = u x) ∧
      (0 < h → h ≤ dist y x →
        (u x - semiLagrangianStep euclideanControlField h u x) / h = 1) ∧
      semiLagrangianBellmanStep euclideanControlField h u y = h := by
  intro u
  have hu_eq : u = fun z ↦ -(0 : ℝ) + dist y z := by ext z; simp [u]
  refine ⟨fun hle ↦ ?_, fun hh_pos hle ↦ ?_, ?_⟩
  · rw [semiLagrangianBellmanStep_apply, hu_eq,
      semiLagrangianStep_euclidean_geodesicDist y x 0 hh]
    simp only [neg_zero, zero_add]
    exact max_eq_right hle
  · have hstep := semiLagrangianStep_euclidean_geodesicDist y x 0 hh
    simp only [neg_zero, zero_add, max_eq_right hle] at hstep
    change semiLagrangianStep euclideanControlField h u x + h = dist y x at hstep
    have hval : semiLagrangianStep euclideanControlField h u x = dist y x - h := by linarith
    rw [hval]
    dsimp only [u]
    rw [show dist y x - (dist y x - h) = h by ring, div_self hh_pos.ne']
  · rw [semiLagrangianBellmanStep_apply, hu_eq,
      semiLagrangianStep_euclidean_geodesicDist y y 0 hh]
    simp only [neg_zero, zero_add, dist_self]
    exact max_eq_left hh

/-- Exact 1D barycentric hat weight on two nodes `X 0 = 0`, `X 1 = 2`. -/
@[expose] def hatWeight2 (z : EuclideanSpace ℝ (Fin 1)) (j : Fin 2) : ℝ :=
  if j = 0 then max 0 (min 1 (1 - z 0 / 2)) else 1 - max 0 (min 1 (1 - z 0 / 2))

/-- Nonnegativity of the 1D barycentric hat weights `hatWeight2`. -/
lemma hatWeight2_nonneg (z : EuclideanSpace ℝ (Fin 1)) (j : Fin 2) :
    0 ≤ hatWeight2 z j := by
  fin_cases j
  · exact le_max_left _ _
  · dsimp only [hatWeight2]
    norm_num

/-- Partition-of-unity sum of the 1D barycentric hat weights `hatWeight2`. -/
lemma hatWeight2_sum (z : EuclideanSpace ℝ (Fin 1)) :
    ∑ j : Fin 2, hatWeight2 z j = 1 := by
  rw [Fin.sum_univ_two]
  dsimp only [hatWeight2]
  norm_num

/-- Counterexample refuting the printed discrete equation `G_i(U) = 1` in `\eqref{eq:numerics_HJ}`
(`Camilli_Festa_17_5_22.tex`, lines 540 and 641):
1. At the continuous level for `u(z) = dist y z` (`u y = 0`) and `h = 1 / 2`: at `x` with
   `dist y x = 2`, the quotient `(u x - semiLagrangianStep euclideanControlField (1/2) u x) / (1/2)`
   equals `1`, whereas `semiLagrangianBellmanStep euclideanControlField (1/2) u y = 1 / 2 ≠ 1` and
   `semiLagrangianBellmanStep euclideanControlField (1/2) u x = 2 ≠ 1` (`G(u) = u`, not `G(u) = 1`).
2. At the discrete grid level on two nodes `X = ![0, 2]` in `EuclideanSpace ℝ (Fin 1)` with exact
   barycentric linear interpolation `hatWeight2` (`0 ≤ w z j`, `∑ j, w z j = 1`) and `h = 1 / 2`:
   no grid vector `U : Fin 2 → ℝ` satisfies `U 0 = 0 ∧ ∀ i : Fin 2,
   discreteSLStep euclideanControlField X hatWeight2 (1 / 2) U i = 1` (since for every `U` with
   `U 0 = 0`, `discreteSLStep ... U 0 = min (1 / 2) (1 / 2 + U 1 / 4) ≤ 1 / 2 < 1`). -/
theorem numerics_hj_printed_counterexample :
    (let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ dist (0 : EuclideanSpace ℝ (Fin 1)) z
     let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
     (u x - semiLagrangianStep euclideanControlField (1 / 2) u x) / (1 / 2) = 1 ∧
       semiLagrangianBellmanStep euclideanControlField (1 / 2) u 0 ≠ 1 ∧
       semiLagrangianBellmanStep euclideanControlField (1 / 2) u x ≠ 1) ∧
    (let X : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![(2 : ℝ)]]
     (∀ z j, 0 ≤ hatWeight2 z j) ∧ (∀ z, ∑ j : Fin 2, hatWeight2 z j = 1) ∧
       (∀ U : Fin 2 → ℝ, gridLinearInterp hatWeight2 U (X 0) = U 0 ∧
         gridLinearInterp hatWeight2 U (X 1) = U 1) ∧
       ¬ ∃ U : Fin 2 → ℝ, U 0 = 0 ∧
         ∀ i : Fin 2, discreteSLStep euclideanControlField X hatWeight2 (1 / 2) U i = 1) := by
  refine ⟨?_, ?_⟩
  · intro u x
    have hx_dist : dist (0 : EuclideanSpace ℝ (Fin 1)) x = 2 := by
      rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      change Real.sqrt (|(2 : ℝ)| ^ 2) = 2
      rw [abs_of_pos (by norm_num), Real.sqrt_sq (by norm_num)]
    have hfp_x := semiLagrangianBellmanStep_euclidean_fixed_point
      (0 : EuclideanSpace ℝ (Fin 1)) x (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hfp_0 := semiLagrangianBellmanStep_euclidean_fixed_point
      (0 : EuclideanSpace ℝ (Fin 1)) 0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine ⟨hfp_x.2.1 (by norm_num) (by linarith), ?_, ?_⟩
    · rw [hfp_0.2.2]; norm_num
    · rw [hfp_x.1 (by linarith)]; change dist (0 : EuclideanSpace ℝ (Fin 1)) x ≠ 1; linarith
  · intro X
    refine ⟨hatWeight2_nonneg, hatWeight2_sum, fun U ↦ ⟨?_, ?_⟩, ?_⟩
    · simp only [gridLinearInterp_apply, Fin.sum_univ_two, hatWeight2, Fin.isValue, ↓reduceIte,
        one_ne_zero]
      have hX0 : (X 0) 0 = 0 := rfl
      rw [hX0]
      norm_num
    · simp only [gridLinearInterp_apply, Fin.sum_univ_two, hatWeight2, Fin.isValue, ↓reduceIte,
        one_ne_zero]
      have hX1 : (X 1) 0 = 2 := rfl
      rw [hX1]
      norm_num
    · rintro ⟨U, hU0, hG⟩
      have hG0 := hG 0
      have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ euclideanControlField (X 0) :=
        Metric.mem_closedBall_self zero_le_one
      have hle : discreteSLStep euclideanControlField X hatWeight2 (1 / 2) U 0 ≤ 1 / 2 := by
        rw [discreteSLStep_def]
        have hbdd := bddBelow_discreteSLStep_image euclideanControlField X hatWeight2
          hatWeight2_nonneg hatWeight2_sum (1 / 2) U 0
        have hle0 := csInf_le hbdd ⟨0, h0_mem, rfl⟩
        dsimp only at hle0
        have hpt : X 0 - (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) = X 0 := by module
        have hinterp0 : gridLinearInterp hatWeight2 U (X 0) = 0 := by
          simp only [gridLinearInterp_apply, Fin.sum_univ_two, hatWeight2, Fin.isValue, ↓reduceIte,
            one_ne_zero]
          have hX0 : (X 0) 0 = 0 := rfl
          rw [hX0, hU0]
          norm_num
        rw [hpt, hinterp0] at hle0
        linarith
      linarith

end SemiLagrangian

section MeanFieldGamesWitness

/-- Section 4 (`\eqref{eq:intro_MFG}`–`\eqref{eq:intro_resp}`) single-component (`K = 1`)
self-consistent Gaussian fixed point: for `α = ![1]`, `μ₀ : EuclideanSpace ℝ (Fin d)`,
`S₀.PosDef`, and `ρ = TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀`, the posterior
responsibilities satisfy `γ 0 z = 1`, `∫ z, γ 0 z * ρ z = 1 = α 0`,
`∫ z, (γ 0 z * ρ z) • z = μ₀`, and `(∫ z, (γ 0 z * ρ z) * ((z i - μ₀ i) * (z j - μ₀ j))) /
(∫ z, γ 0 z * ρ z) = S₀ i j`, together with the viscous HJB and Fokker–Planck PDEs of
`\eqref{eq:intro_MFG}`. -/
theorem mfg_single_component_self_consistent {d : ℕ}
    {ε : ℝ} (hε : 0 < ε)
    (μ₀ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    let α : Fin 1 → ℝ := ![1]
    let ρ : EuclideanSpace ℝ (Fin d) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀
    let m : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ ρ
    let γ : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ := mixtureResponsibility α m
    let prec : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) S₀⁻¹
    let lam : ℝ := ε ^ 2 * S₀⁻¹.trace
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ (ε / 2) * ⟪S₀⁻¹.toEuclideanLin (z - μ₀), z - μ₀⟫
    let Du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ ε • prec (z - μ₀)
    let lapU : ℝ :=
      ∑ i : Fin d,
        deriv (fun t : ℝ ↦
          ⟪Du (x + t • EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) 0
    let Dm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (-(ρ z / ε : ℝ)) • Du z
    let flux : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ ε • Dm z + ρ z • Du z
    (∀ z, γ 0 z = 1) ∧
      (∫ z, γ 0 z * ρ z = 1) ∧
      (∫ z, γ 0 z * ρ z = α 0) ∧
      (∫ z, (γ 0 z * ρ z) • z = μ₀) ∧
      (∀ i j : Fin d,
        (∫ z, (γ 0 z * ρ z) * ((z i - μ₀ i) * (z j - μ₀ j))) /
          (∫ z, γ 0 z * ρ z) = S₀ i j) ∧
      (∀ z, 0 ≤ ρ z) ∧
      (∫ z, ρ z = 1) ∧
      u μ₀ = 0 ∧
      (-ε * lapU + (1 / 2 : ℝ) * ‖Du x‖ ^ 2 + lam =
        (ε ^ 2 / 2 : ℝ) * ⟪(S₀⁻¹ᵀ * S₀⁻¹).toEuclideanLin (x - μ₀), x - μ₀⟫) ∧
      (∑ i : Fin d,
        deriv (fun t : ℝ ↦
          ⟪flux (x + t • EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) 0 = 0) := by
  intro α ρ m γ prec lam u Du lapU Dm flux
  have hγ : ∀ z, γ 0 z = 1 := fun z ↦ by
    have hpos : 0 < ρ z := TauCeti.Probability.multivariateGaussianPDFReal_pos hS₀.det_pos μ₀ z
    simp only [γ, mixtureResponsibility_apply, Fin.sum_univ_one, α, m, Fin.isValue,
      Matrix.cons_val_zero, one_mul]
    exact div_self hpos.ne'
  have hsys := mfg_gaussian_system_posDef hε μ₀ hS₀ x
  dsimp only at hsys
  rcases hsys with
    ⟨_, hρ_nn, hρ_int, huμ, _, _, _, _, hhjb, _, _, _, hfp⟩
  have hmeas_pdf : Measurable (TauCeti.Probability.multivariateGaussianPDF μ₀ S₀) :=
    TauCeti.Probability.measurable_multivariateGaussianPDF μ₀ S₀
  have hlt_top : ∀ᵐ z ∂volume, TauCeti.Probability.multivariateGaussianPDF μ₀ S₀ z < ∞ :=
    Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top μ₀ S₀)
  have hlaw_eq :
      ProbabilityTheory.multivariateGaussian μ₀ S₀ =
        volume.withDensity (TauCeti.Probability.multivariateGaussianPDF μ₀ S₀) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ μ₀
  have hmean : ∫ z, (γ 0 z * ρ z) • z = μ₀ := by
    have heq : (fun z ↦ (γ 0 z * ρ z) • z) = fun z ↦ ρ z • z := by
      ext z; rw [hγ z, one_mul]
    rw [heq]
    have hwith :
        ∫ z, z ∂(ProbabilityTheory.multivariateGaussian μ₀ S₀) = ∫ z, ρ z • z := by
      rw [hlaw_eq, integral_withDensity_eq_integral_toReal_smul hmeas_pdf hlt_top]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [TauCeti.Probability.toReal_multivariateGaussianPDF]
    rw [← hwith]
    exact ProbabilityTheory.integral_id_multivariateGaussian
  have hcov : ∀ i j : Fin d,
      (∫ z, (γ 0 z * ρ z) * ((z i - μ₀ i) * (z j - μ₀ j))) / (∫ z, γ 0 z * ρ z) = S₀ i j := by
    intro i j
    have hmass : ∫ z, γ 0 z * ρ z = 1 := by
      simp_rw [hγ, one_mul]; exact hρ_int
    rw [hmass, div_one]
    have heq : (fun z ↦ (γ 0 z * ρ z) * ((z i - μ₀ i) * (z j - μ₀ j))) =
        fun z ↦ ρ z • ((z i - μ₀ i) * (z j - μ₀ j)) := by
      ext z; rw [hγ z, one_mul, smul_eq_mul]
    rw [heq]
    have hcov_eq := ProbabilityTheory.covariance_eval_multivariateGaussian
      (μ := μ₀) hS₀.posSemidef i j
    rw [ProbabilityTheory.covariance,
      TauCeti.Probability.integral_eval_multivariateGaussian μ₀ S₀ i,
      TauCeti.Probability.integral_eval_multivariateGaussian μ₀ S₀ j] at hcov_eq
    have hwith :
        ∫ z, (z i - μ₀ i) * (z j - μ₀ j) ∂(ProbabilityTheory.multivariateGaussian μ₀ S₀) =
          ∫ z, ρ z • ((z i - μ₀ i) * (z j - μ₀ j)) := by
      rw [hlaw_eq, integral_withDensity_eq_integral_toReal_smul hmeas_pdf hlt_top]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [TauCeti.Probability.toReal_multivariateGaussianPDF]
    rw [← hwith, hcov_eq]
  have hγ_int : ∫ z, γ 0 z * ρ z = 1 := by
    simp_rw [hγ, one_mul]; exact hρ_int
  refine ⟨hγ, hγ_int, ?_, hmean, hcov, hρ_nn, hρ_int, huμ, hhjb, hfp⟩
  simpa [α] using hγ_int

end MeanFieldGamesWitness

end Papers.arxiv_2106_10663
