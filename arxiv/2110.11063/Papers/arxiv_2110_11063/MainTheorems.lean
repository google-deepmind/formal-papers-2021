module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Covi, "Uniqueness for the
   Fractional Calderón Problem with Quasilocal Perturbations", arXiv:2110.11063v1 (submitted
   2021-10-21), https://arxiv.org/abs/2110.11063 (subsequently published in SIAM J. Math. Anal.,
   DOI: https://doi.org/10.1137/22m1478641). Original preprint copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SchwartzKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2110_11063.LogStability
public import Papers.arxiv_2110_11063.Quasilocal
public import Papers.arxiv_2110_11063.UcpRunge
public import Papers.arxiv_2110_11063.WellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Main Uniqueness Theorems, Polar-Cone Geometry, and Schwartz Kernel Uniqueness

This module formalizes Section 1 and Section 6 of Giovanni Covi, *Uniqueness for the Fractional
Calderón Problem with Quasilocal Perturbations* (`arXiv:2110.11063v1`):

1. **Finite-propagation uniqueness (`uniqueness_finite_propagation`)**: proved strictly under
   standard Lean axioms via the Alessandrini identity, finite-propagation Runge approximation, and
   non-strict metric separation of open sets.
2. **Quasilocal uniqueness (`uniqueness_quasilocal`)**: proved for `L²`-bounded quasilocal
   perturbations by reducing degenerate vanishing decay (`∃ R₀ > 0, μ R₀ = 0`) to
   `uniqueness_finite_propagation` and combining Alessandrini's identity with smooth quantitative
   Runge approximation when `∀ r > 0, 0 < μ r`.
3. **Polar-cone geometry and smooth opposite paraboloids**: the polar cone `polarCone`, its
   symmetry, the geometric distance condition for sets in opposite polar cones, opposite orthants in
   `EuclideanSpace ℝ (Fin n)`, and smooth unbounded opposite paraboloids `posParaboloid` and
   `negParaboloid` in any finite-dimensional real inner product space.
4. **Schwartz kernel uniqueness**: the canonical distributional kernel `opSchwartzKernel` of an
   operator in `B(H̃^s(Ω), H^{-s}(Ω))`, its injectivity, uniqueness corollaries for finite
   propagation and quasilocal perturbations, and `LocallyIntegrableOn` a.e. / `ContinuousOn`
   pointwise kernel uniqueness.

## Main declarations

* **Metric separation and Theorem 1.1 (standard Lean axioms)**:
  `subset_exterior_closedNeighborhood_of_isOpen_of_le_dist`, `uniqueness_finite_propagation`.
* **Theorem 1.3 (quasilocal uniqueness)**: `hasL2PropagationBound_of_decay_eq_zero`,
  `uniqueness_quasilocal`.
* **Remark 6.2 (polar cones, opposite orthants, smooth opposite paraboloids)**:
  `polarCone`, `subset_polarCone_comm`, `ge_max_infDist_of_subset_polarCone`,
  `posOrthant`, `negOrthant`, `negOrthant_subset_polarCone_posOrthant`,
  `posOrthant_subset_polarCone_negOrthant`, `posParaboloid`, `negParaboloid`,
  `isSmoothOpenSet_posParaboloid`, `isSmoothOpenSet_negParaboloid`,
  `not_isBounded_posParaboloid`, `not_isBounded_negParaboloid`,
  `posParaboloid_subset_exterior_ball`, `negParaboloid_subset_exterior_ball`,
  `negParaboloid_subset_polarCone_posParaboloid`, `paraboloids_satisfy_quasilocal_geometry`.
* **Corollary 6.3 (Schwartz kernel uniqueness)**: `opSchwartzKernel`,
  `opSchwartzKernel_apply_prodMul`, `opSchwartzKernel_eq_iff`, `opSchwartzKernel_eq_ofFun_iff`,
  `schwartzKernel_eq_of_finite_propagation`, `schwartzKernel_eq_of_quasilocal`,
  `ae_eq_of_opSchwartzKernel_eq`, `eqOn_of_opSchwartzKernel_eq`.

## Source correspondence

* `MAIN.tex` (`arXiv:2110.11063v1`):
  * Section 1 (lines 173--176) and Section 6 (lines 585--597), Theorem 1.1:
    `subset_exterior_closedNeighborhood_of_isOpen_of_le_dist`, `uniqueness_finite_propagation`.
  * Section 1 (lines 191--195) and Section 6 (lines 601--627), Theorem 1.3:
    `uniqueness_quasilocal`.
  * Section 6 (lines 629--636), Remark 6.2: `polarCone`,
    `subset_polarCone_comm`, `ge_max_infDist_of_subset_polarCone`, `posOrthant`, `negOrthant`,
    `posParaboloid`, `negParaboloid`, `paraboloids_satisfy_quasilocal_geometry`.
  * Section 6 (lines 646--653), Corollary 6.3: `opSchwartzKernel`, `opSchwartzKernel_eq_iff`,
    `opSchwartzKernel_eq_ofFun_iff`, `schwartzKernel_eq_of_finite_propagation`,
    `schwartzKernel_eq_of_quasilocal`, `ae_eq_of_opSchwartzKernel_eq`,
    `eqOn_of_opSchwartzKernel_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_11063

open Filter FractionalSobolev MeasureTheory Metric PaperLib PaperLib.FractionalSobolev
  PaperLib.RealFracSobolev Set TauCeti TauCeti.RealFracSobolev TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real Topology

/-! ### Part 1: Metric Separation and Finite-Propagation Uniqueness -/

section MetricSeparation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, if `0 ≤ r`, `V` is open and disjoint from `U`, and every `x ∈ U`,
`y ∈ V` satisfy `r ≤ dist x y`, then `V ⊆ exterior (closedNeighborhood U r)`. -/
theorem subset_exterior_closedNeighborhood_of_isOpen_of_le_dist {U V : Set E} {r : ℝ}
    (hr : 0 ≤ r) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hsep : ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y) :
    V ⊆ exterior (closedNeighborhood U r) := fun y hyV ↦ by
  rw [mem_exterior_closedNeighborhood_iff]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV y hyV
  have hlt : ENNReal.ofReal r < ENNReal.ofReal (r + δ / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  refine hlt.trans_le (Metric.le_infEDist.mpr fun x hxU ↦ ?_)
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx_not_ball : x ∉ ball y δ := fun hmem ↦ Set.disjoint_left.mp hdisj hxU (hball hmem)
  have hδ_le : δ ≤ ‖x - y‖ := by
    simpa [mem_ball, dist_eq_norm, not_lt] using hx_not_ball
  have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hδ_pos hδ_le
  have hhalf_lt : δ / 2 < ‖x - y‖ := by linarith
  set t : ℝ := (δ / 2) / ‖x - y‖
  have ht_pos : 0 < t := div_pos (half_pos hδ_pos) hxy_pos
  have ht_lt : t < 1 := (div_lt_one hxy_pos).mpr hhalf_lt
  set z : E := y + t • (x - y)
  have hz_ball : z ∈ ball y δ := by
    rw [mem_ball, dist_eq_norm, show z - y = t • (x - y) by simp [z], norm_smul,
      Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ (δ / 2) hxy_pos.ne']
    linarith
  have hxz_ge : r ≤ dist x z := hsep x hxU z (hball hz_ball)
  have hxz_eq : dist x z = dist y x - δ / 2 := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y x,
      show x - z = (1 - t) • (x - y) by dsimp only [z]; rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, one_mul,
      div_mul_cancel₀ (δ / 2) hxy_pos.ne']
  linarith

private theorem exists_disjoint_open_subsets_of_nonempty [Nontrivial E] {W₁ W₂ : Set E}
    (hW₁_open : IsOpen W₁) (hW₁_ne : W₁.Nonempty)
    (hW₂_open : IsOpen W₂) (hW₂_ne : W₂.Nonempty) :
    ∃ W₁' W₂' : Set E,
      IsOpen W₁' ∧ W₁'.Nonempty ∧ W₁' ⊆ W₁ ∧
      IsOpen W₂' ∧ W₂'.Nonempty ∧ W₂' ⊆ W₂ ∧
      Disjoint W₁' W₂' := by
  obtain ⟨x₁, hx₁⟩ := hW₁_ne
  obtain ⟨x₂', hx₂'⟩ := hW₂_ne
  have hex₂ : ∃ x₂ ∈ W₂, x₂ ≠ x₁ := by
    by_cases hne : x₂' ≠ x₁
    · exact ⟨x₂', hx₂', hne⟩
    · push Not at hne
      subst hne
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hW₂_open x₂' hx₂'
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set x₂ : E := x₂' + ((δ / 2) / ‖v‖) • v
      refine ⟨x₂, hball ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, show x₂ - x₂' = ((δ / 2) / ‖v‖) • v by simp [x₂],
          norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ (δ / 2) hv_pos.ne']
        linarith
      · intro heq
        have hzero : ((δ / 2) / ‖v‖) • v = 0 := by simpa [x₂] using heq
        exact smul_ne_zero (div_pos (half_pos hδ_pos) hv_pos).ne' hv hzero
  obtain ⟨x₂, hx₂, hne⟩ := hex₂
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hW₁_open x₁ hx₁
  obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.isOpen_iff.mp hW₂_open x₂ hx₂
  have hdist_pos : 0 < dist x₁ x₂ := dist_pos.mpr hne.symm
  set r : ℝ := min (min δ₁ δ₂) (dist x₁ x₂ / 2)
  have hr_pos : 0 < r := lt_min (lt_min hδ₁_pos hδ₂_pos) (half_pos hdist_pos)
  refine ⟨ball x₁ r, ball x₂ r, isOpen_ball, ⟨x₁, mem_ball_self hr_pos⟩,
    (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hball₁,
    isOpen_ball, ⟨x₂, mem_ball_self hr_pos⟩,
    (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hball₂,
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
  have h1 : dist x₁ z < r := by rwa [mem_ball, dist_comm] at hz₁
  have h2 : dist z x₂ < r := mem_ball.mp hz₂
  have hr_le : r ≤ dist x₁ x₂ / 2 := min_le_right _ _
  linarith [dist_triangle x₁ z x₂]

end MetricSeparation

section FinitePropagationUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Uniqueness for the fractional Calderón problem with finite-propagation perturbations**:
for `[Nontrivial E]`, `0 < s < 1`, bounded open `Ω`, nonempty open exterior measuring sets
`W₁, W₂ ⊆ exterior Ω`, and finite-propagation perturbations `Ψ₁, Ψ₂ ∈ B₀(H^s, H^{-s})` not having
`0` as a Dirichlet eigenvalue on `Ω`, if all pairwise distances between `Ω`, `W₁`, and `W₂` are at
least `p := max (propagation hs₀.le Ψ₁) (propagation hs₀.le Ψ₂)` and
`Λ_{Ψ₁} f|_{W₂} = Λ_{Ψ₂} f|_{W₂}` for all `f ∈ C_c^∞(W₁)`, then `Ψ₁ = Ψ₂` as operators in
`B(H̃^s(Ω), H^{-s}(Ω))`. Proved strictly under standard Lean axioms. -/
theorem uniqueness_finite_propagation [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W₁ W₂ : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW₁_open : IsOpen W₁) (hW₁_ne : W₁.Nonempty) (hW₁_ext : W₁ ⊆ exterior Ω)
    (hW₂_open : IsOpen W₂) (hW₂_ne : W₂.Nonempty) (hW₂_ext : W₂ ⊆ exterior Ω)
    {Ψ₁ Ψ₂ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ₁ : Ψ₁ ∈ B0Submodule E s) (hΨ₂ : Ψ₂ ∈ B0Submodule E s)
    (hΨ₁0 : ZeroNotDirichletEigenvalue Ω Ψ₁) (hΨ₂0 : ZeroNotDirichletEigenvalue Ω Ψ₂)
    (hfp₁ : HasFinitePropagation hs₀.le Ψ₁) (hfp₂ : HasFinitePropagation hs₀.le Ψ₂)
    (hsep₁ : ∀ x ∈ Ω, ∀ y ∈ W₁,
      max (propagation hs₀.le Ψ₁) (propagation hs₀.le Ψ₂) ≤ dist x y)
    (hsep₂ : ∀ x ∈ Ω, ∀ y ∈ W₂,
      max (propagation hs₀.le Ψ₁) (propagation hs₀.le Ψ₂) ≤ dist x y)
    (hsep₁₂ : ∀ x ∈ W₁, ∀ y ∈ W₂,
      max (propagation hs₀.le Ψ₁) (propagation hs₀.le Ψ₂) ≤ dist x y)
    (hDN : ∀ (f₁ f₂ : E → ℝ) (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hc₁ : HasCompactSupport f₁)
      (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂) (hc₂ : HasCompactSupport f₂),
      tsupport f₁ ⊆ W₁ → tsupport f₂ ⊆ W₂ →
        dnMap hs₀ hs₁ hΩ_bdd hΨ₁ hΨ₁0
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₁ hc₁))
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₂ hc₂)) =
        dnMap hs₀ hs₁ hΩ_bdd hΨ₂ hΨ₂0
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₁ hc₁))
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₂ hc₂))) :
    hsNegOpToDomainCLM E s Ω Ψ₁ = hsNegOpToDomainCLM E s Ω Ψ₂ := by
  set p : ℝ := max (propagation hs₀.le Ψ₁) (propagation hs₀.le Ψ₂)
  have hp_nn : 0 ≤ p := le_trans (propagation_nonneg hs₀.le Ψ₁) (le_max_left _ _)
  have hP₁ : HasPropagationBound hs₀.le Ψ₁ p :=
    (hasPropagationBound_propagation hfp₁).mono (le_max_left _ _)
  have hP₂ : HasPropagationBound hs₀.le Ψ₂ p :=
    (hasPropagationBound_propagation hfp₂).mono (le_max_right _ _)
  -- Reduce to disjoint nonempty open subsets `W₁' ⊆ W₁`, `W₂' ⊆ W₂` (automatic when `p > 0`).
  obtain ⟨W₁', W₂', hW₁'_open, hW₁'_ne, hW₁'_sub, hW₂'_open, hW₂'_ne, hW₂'_sub, hdisj₁₂⟩ :
      ∃ W₁' W₂' : Set E,
        IsOpen W₁' ∧ W₁'.Nonempty ∧ W₁' ⊆ W₁ ∧
        IsOpen W₂' ∧ W₂'.Nonempty ∧ W₂' ⊆ W₂ ∧
        Disjoint W₁' W₂' := by
    by_cases hp_pos : 0 < p
    · refine ⟨W₁, W₂, hW₁_open, hW₁_ne, Subset.rfl, hW₂_open, hW₂_ne, Subset.rfl,
        Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
      have hle := hsep₁₂ x hx₁ x hx₂
      rw [dist_self] at hle
      linarith
    · exact exists_disjoint_open_subsets_of_nonempty hW₁_open hW₁_ne hW₂_open hW₂_ne
  have hdisj_Ω₁ : Disjoint Ω W₁' :=
    (disjoint_exterior Ω).mono_right (hW₁'_sub.trans hW₁_ext)
  have hdisj_Ω₂ : Disjoint Ω W₂' :=
    (disjoint_exterior Ω).mono_right (hW₂'_sub.trans hW₂_ext)
  have hW₁'_ext_Ω : W₁' ⊆ exterior (closedNeighborhood Ω p) :=
    subset_exterior_closedNeighborhood_of_isOpen_of_le_dist hp_nn hW₁'_open hdisj_Ω₁
      fun x hx y hy ↦ hsep₁ x hx y (hW₁'_sub hy)
  have hW₂'_ext_Ω : W₂' ⊆ exterior (closedNeighborhood Ω p) :=
    subset_exterior_closedNeighborhood_of_isOpen_of_le_dist hp_nn hW₂'_open hdisj_Ω₂
      fun x hx y hy ↦ hsep₂ x hx y (hW₂'_sub hy)
  have hΩ_ext_W₁' : Ω ⊆ exterior (closedNeighborhood W₁' p) :=
    subset_exterior_closedNeighborhood_of_isOpen_of_le_dist hp_nn hΩ_open hdisj_Ω₁.symm
      fun x hx y hy ↦ by rw [dist_comm]; exact hsep₁ y hy x (hW₁'_sub hx)
  have hW₂'_ext_W₁' : W₂' ⊆ exterior (closedNeighborhood W₁' p) :=
    subset_exterior_closedNeighborhood_of_isOpen_of_le_dist hp_nn hW₂'_open hdisj₁₂
      fun x hx y hy ↦ hsep₁₂ x (hW₁'_sub hx) y (hW₂'_sub hy)
  have hgeom₁ : (W₁' ∩ exterior (closedNeighborhood Ω (propagation hs₀.le Ψ₁))).Nonempty := by
    obtain ⟨x, hx⟩ := hW₁'_ne
    exact ⟨x, hx, exterior_anti (closedNeighborhood_mono_radius Ω (le_max_left _ _))
      (hW₁'_ext_Ω hx)⟩
  have hgeom₂ :
      (W₂' ∩ exterior (closedNeighborhood Ω (propagation hs₀.le (opAdjoint Ψ₂)))).Nonempty := by
    obtain ⟨x, hx⟩ := hW₂'_ne
    rw [propagation_opAdjoint_eq hs₀.le Ψ₂]
    exact ⟨x, hx, exterior_anti (closedNeighborhood_mono_radius Ω (le_max_right _ _))
      (hW₂'_ext_Ω hx)⟩
  let hΨ₂a := opAdjoint_mem_B0Submodule hΨ₂
  let hΨ₂a0 := hΨ₂0.opAdjoint hs₀ hs₁ hΩ_bdd hΨ₂
  have hfp₂a : HasFinitePropagation hs₀.le (opAdjoint Ψ₂) := hasFinitePropagation_opAdjoint hfp₂
  ext u v
  rw [hsNegOpToDomainCLM_apply_apply, hsNegOpToDomainCLM_apply_apply]
  refine sub_eq_zero.mp ?_
  change (Ψ₁ - Ψ₂) u.1 v.1 = 0
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (abs_nonneg _))
  rw [zero_add]
  set L : ℝ := ‖Ψ₁ - Ψ₂‖ + 1
  set B : ℝ := ‖u.1‖ + ‖v.1‖ + 1
  have hL_pos : 0 < L := by positivity
  have hB_pos : 0 < B := by positivity
  set ε : ℝ := min 1 (η / (L * B))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hη (mul_pos hL_pos hB_pos))
  obtain ⟨f₁, hf₁, hc₁, hsupp₁, hr₁_lt⟩ := exists_runge_approx_finite_propagation hs₀ hs₁ hΩ_bdd
    hW₁'_open hΨ₁ hΨ₁0 hfp₁ hgeom₁ u.2 hε_pos
  obtain ⟨f₂, hf₂, hc₂, hsupp₂, hr₂_lt⟩ := exists_runge_approx_finite_propagation hs₀ hs₁ hΩ_bdd
    hW₂'_open hΨ₂a hΨ₂a0 hfp₂a hgeom₂ v.2 hε_pos
  set F₁ : RealFracSobolev E s := ofCompactSupport hf₁ hc₁
  set F₂ : RealFracSobolev E s := ofCompactSupport hf₂ hc₂
  set P₁F₁ : RealFracSobolev E s := poissonOp hs₀ hs₁ hΩ_bdd hΨ₁ hΨ₁0 F₁
  set P₂F₂ : RealFracSobolev E s := poissonOp hs₀ hs₁ hΩ_bdd hΨ₂a hΨ₂a0 F₂
  set r₁ : RealFracSobolev E s := P₁F₁ - F₁ - u.1
  set r₂ : RealFracSobolev E s := P₂F₂ - F₂ - v.1
  have hF₁_mem : F₁ ∈ tildeSubmodule E s W₁' :=
    ofCompactSupport_mem_tildeSubmodule hf₁ hc₁ hsupp₁
  have hF₂_mem : F₂ ∈ tildeSubmodule E s W₂' :=
    ofCompactSupport_mem_tildeSubmodule hf₂ hc₂ hsupp₂
  have hr₁_mem : r₁ ∈ tildeSubmodule E s Ω :=
    (tildeSubmodule E s Ω).sub_mem (poissonOp_sub_mem_tildeSubmodule hs₀ hs₁ hΩ_bdd hΨ₁ hΨ₁0 F₁) u.2
  have hr₂_mem : r₂ ∈ tildeSubmodule E s Ω :=
    (tildeSubmodule E s Ω).sub_mem
      (poissonOp_sub_mem_tildeSubmodule hs₀ hs₁ hΩ_bdd hΨ₂a hΨ₂a0 F₂) v.2
  have hu₁_mem : u.1 + r₁ ∈ tildeSubmodule E s Ω := (tildeSubmodule E s Ω).add_mem u.2 hr₁_mem
  have hv₂_mem : v.1 + r₂ ∈ tildeSubmodule E s Ω := (tildeSubmodule E s Ω).add_mem v.2 hr₂_mem
  have hP₁_eq : P₁F₁ = F₁ + (u.1 + r₁) := by dsimp only [r₁]; abel
  have hP₂_eq : P₂F₂ = F₂ + (v.1 + r₂) := by dsimp only [r₂]; abel
  have halex : (Ψ₁ - Ψ₂) P₁F₁ P₂F₂ = 0 := by
    rw [← alessandrini_identity hs₀ hs₁ hΩ_bdd hΨ₁ hΨ₁0 hΨ₂ hΨ₂0 F₁ F₂,
      hDN f₁ f₂ hf₁ hc₁ hf₂ hc₂ (hsupp₁.trans hW₁'_sub) (hsupp₂.trans hW₂'_sub), sub_self]
  have hcross₁₂ : (Ψ₁ - Ψ₂) F₁ F₂ = 0 := by
    simp only [sub_apply,
      pairing_eq_zero_of_hasPropagationBound hP₁ hF₁_mem hF₂_mem hW₂'_ext_W₁',
      pairing_eq_zero_of_hasPropagationBound hP₂ hF₁_mem hF₂_mem hW₂'_ext_W₁', sub_self]
  have hcross₁Ω : (Ψ₁ - Ψ₂) F₁ (v.1 + r₂) = 0 := by
    simp only [sub_apply,
      pairing_eq_zero_of_hasPropagationBound hP₁ hF₁_mem hv₂_mem hΩ_ext_W₁',
      pairing_eq_zero_of_hasPropagationBound hP₂ hF₁_mem hv₂_mem hΩ_ext_W₁', sub_self]
  have hcrossΩ₂ : (Ψ₁ - Ψ₂) (u.1 + r₁) F₂ = 0 := by
    simp only [sub_apply,
      pairing_eq_zero_of_hasPropagationBound hP₁ hu₁_mem hF₂_mem hW₂'_ext_Ω,
      pairing_eq_zero_of_hasPropagationBound hP₂ hu₁_mem hF₂_mem hW₂'_ext_Ω, sub_self]
  have hred : (Ψ₁ - Ψ₂) (u.1 + r₁) (v.1 + r₂) = 0 := by
    rw [hP₁_eq, hP₂_eq, map_add (Ψ₁ - Ψ₂) F₁ (u.1 + r₁), add_apply,
      map_add ((Ψ₁ - Ψ₂) F₁) F₂ (v.1 + r₂), map_add ((Ψ₁ - Ψ₂) (u.1 + r₁)) F₂ (v.1 + r₂),
      hcross₁₂, hcross₁Ω, hcrossΩ₂] at halex
    linarith
  have hdiff_eq : (Ψ₁ - Ψ₂) u.1 v.1 = -((Ψ₁ - Ψ₂) r₁ (v.1 + r₂) + (Ψ₁ - Ψ₂) u.1 r₂) := by
    have hexp : (Ψ₁ - Ψ₂) (u.1 + r₁) (v.1 + r₂) =
        (Ψ₁ - Ψ₂) u.1 v.1 + (Ψ₁ - Ψ₂) u.1 r₂ + (Ψ₁ - Ψ₂) r₁ (v.1 + r₂) := by
      rw [map_add (Ψ₁ - Ψ₂) u.1 r₁, add_apply, map_add ((Ψ₁ - Ψ₂) u.1) v.1 r₂]
    linarith
  have hterm₁ : |(Ψ₁ - Ψ₂) r₁ (v.1 + r₂)| ≤ ‖Ψ₁ - Ψ₂‖ * ‖r₁‖ * (‖v.1‖ + ‖r₂‖) := by
    rw [← Real.norm_eq_abs]
    calc ‖(Ψ₁ - Ψ₂) r₁ (v.1 + r₂)‖
        ≤ ‖(Ψ₁ - Ψ₂) r₁‖ * ‖v.1 + r₂‖ := ((Ψ₁ - Ψ₂) r₁).le_opNorm _
      _ ≤ (‖Ψ₁ - Ψ₂‖ * ‖r₁‖) * (‖v.1‖ + ‖r₂‖) :=
          mul_le_mul ((Ψ₁ - Ψ₂).le_opNorm r₁) (norm_add_le v.1 r₂) (norm_nonneg _) (by positivity)
  have hterm₂ : |(Ψ₁ - Ψ₂) u.1 r₂| ≤ ‖Ψ₁ - Ψ₂‖ * ‖u.1‖ * ‖r₂‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖(Ψ₁ - Ψ₂) u.1 r₂‖
        ≤ ‖(Ψ₁ - Ψ₂) u.1‖ * ‖r₂‖ := ((Ψ₁ - Ψ₂) u.1).le_opNorm r₂
      _ ≤ (‖Ψ₁ - Ψ₂‖ * ‖u.1‖) * ‖r₂‖ :=
          mul_le_mul_of_nonneg_right ((Ψ₁ - Ψ₂).le_opNorm u.1) (norm_nonneg r₂)
  have hr₁_le : ‖r₁‖ ≤ ε := hr₁_lt.le
  have hr₂_le : ‖r₂‖ ≤ ε := hr₂_lt.le
  have hr₂_le_one : ‖r₂‖ ≤ 1 := hr₂_le.trans (min_le_left _ _)
  have hL_ge : ‖Ψ₁ - Ψ₂‖ ≤ L := by dsimp only [L]; linarith
  have hε_le : ε ≤ η / (L * B) := min_le_right _ _
  calc |(Ψ₁ - Ψ₂) u.1 v.1|
      = |(Ψ₁ - Ψ₂) r₁ (v.1 + r₂) + (Ψ₁ - Ψ₂) u.1 r₂| := by rw [hdiff_eq, abs_neg]
    _ ≤ |(Ψ₁ - Ψ₂) r₁ (v.1 + r₂)| + |(Ψ₁ - Ψ₂) u.1 r₂| := abs_add_le _ _
    _ ≤ ‖Ψ₁ - Ψ₂‖ * ‖r₁‖ * (‖v.1‖ + ‖r₂‖) + ‖Ψ₁ - Ψ₂‖ * ‖u.1‖ * ‖r₂‖ := add_le_add hterm₁ hterm₂
    _ ≤ L * ε * (‖v.1‖ + 1) + L * ‖u.1‖ * ε := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (mul_le_mul hL_ge hr₁_le (norm_nonneg _) hL_pos.le)
            (by linarith) (by positivity) (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_right hL_ge (norm_nonneg _))
            hr₂_le (norm_nonneg _) (by positivity)
    _ = L * B * ε := by dsimp only [B]; ring
    _ ≤ L * B * (η / (L * B)) := mul_le_mul_of_nonneg_left hε_le (by positivity)
    _ = η := mul_div_cancel₀ η (mul_pos hL_pos hB_pos).ne'

end FinitePropagationUniqueness

/-! ### Part 2: Quasilocal Uniqueness -/

section ExteriorShellMetric

variable {E : Type*} [NormedAddCommGroup E]

private theorem lt_infDist_of_mem_exteriorShell {Ω W : Set E} (hΩ_ne : Ω.Nonempty) {R : ℝ} {x : E}
    (hx : x ∈ exteriorShell Ω W R) : R < Metric.infDist x Ω := by
  by_cases hR : R < 0
  · exact lt_of_lt_of_le hR Metric.infDist_nonneg
  · push Not at hR
    have hlt : ENNReal.ofReal R < ENNReal.ofReal (Metric.infDist x Ω) := by
      rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hΩ_ne)]
      exact (mem_exteriorShell_iff.mp hx).2
    by_contra hle
    push Not at hle
    exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle)

private theorem exteriorShell_subset_exterior_closedNeighborhood_of_geom
    {Ω W₁ W₂ K₁ : Set E} (hΩ_ne : Ω.Nonempty)
    (hgeom : ∀ x₁ ∈ W₁, ∀ x₂ ∈ W₂, max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) ≤ dist x₁ x₂)
    {R : ℝ} (hR : 0 < R) (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ exteriorShell Ω W₁ R) :
    exteriorShell Ω W₂ R ⊆ exterior (closedNeighborhood K₁ R) := fun y hy ↦ by
  rw [mem_exterior_closedNeighborhood_iff]
  rcases K₁.eq_empty_or_nonempty with rfl | hK₁ne
  · simp
  · obtain ⟨x, hxK₁, hx_eq⟩ := hK₁.exists_infEDist_eq_edist hK₁ne y
    rw [hx_eq, edist_dist]
    have hx_shell : x ∈ exteriorShell Ω W₁ R := hK₁_sub hxK₁
    have hR_lt : R < dist y x := by
      rw [dist_comm]
      exact (lt_infDist_of_mem_exteriorShell hΩ_ne hx_shell).trans_le
        ((le_max_left _ _).trans
          (hgeom x (mem_exteriorShell_iff.mp hx_shell).1 y (mem_exteriorShell_iff.mp hy).1))
    exact (ENNReal.ofReal_lt_ofReal_iff (hR.trans hR_lt)).mpr hR_lt

end ExteriorShellMetric

section QuasilocalUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If an `L²`-quasilocal operator `Ψ` has decay function `μ` vanishing at some `R₀ > 0`, then
`Ψ` satisfies the `L²` propagation bound `R₀`. -/
theorem hasL2PropagationBound_of_decay_eq_zero
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {μ : ℝ → ℝ}
    (hΨq : IsL2Quasilocal Ψ μ) {R₀ : ℝ} (hR₀ : 0 < R₀) (hμ0 : μ R₀ = 0) :
    HasL2PropagationBound Ψ R₀ := by
  obtain ⟨_, _, hbound⟩ := (isL2Quasilocal_iff Ψ μ).mp hΨq
  refine (hasL2PropagationBound_iff Ψ R₀).mpr ⟨hR₀.le, fun u ↦ ?_⟩
  rw [l2Support_subset_iff_ae_eq_zero_compl isClosed_closedNeighborhood]
  change ∀ᵐ x ∂volume, x ∈ (closedNeighborhood (l2Support u) R₀)ᶜ → (Ψ u) x = 0
  rw [← restrictToDomainLp_eq_zero_iff_ae isClosed_closedNeighborhood.isOpen_compl.measurableSet,
    ← exterior_closedNeighborhood_eq_compl]
  have hle : ‖restrictToDomainLp (exterior (closedNeighborhood (l2Support u) R₀)) (Ψ u)‖ ≤ 0 := by
    simpa only [hμ0, zero_mul] using hbound u R₀ hR₀
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

private theorem inner_eq_inner_restrictToDomainLp_of_ae_zero_compl {U : Set E}
    (hU : MeasurableSet U) (f g : Lp ℝ 2 (volume : Measure E))
    (hg : ∀ᵐ x ∂volume, x ∉ U → g x = 0) :
    ⟪f, g⟫_ℝ = ⟪restrictToDomainLp U f, restrictToDomainLp U g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hcompl : ∫ x in Uᶜ, inner ℝ (f x) (g x) = 0 :=
    setIntegral_eq_zero_of_ae_eq_zero <| hg.mono fun x hx hxUc ↦ by simp [hx hxUc]
  rw [← integral_add_compl hU (L2.integrable_inner (𝕜 := ℝ) f g), hcompl, add_zero]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictToDomainLp U f, coeFn_restrictToDomainLp U g] with x h1 h2
  rw [h1, h2]

private theorem abs_inner_quasilocal_le_of_support_subset {U : Set E}
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {μ : ℝ → ℝ}
    (hΨq : IsL2Quasilocal Ψ μ) {R : ℝ} (hR : 0 < R)
    (f g : Lp ℝ 2 (volume : Measure E))
    (hU_sub : U ⊆ exterior (closedNeighborhood (l2Support f) R))
    (hg_zero : ∀ᵐ x ∂volume, x ∉ U → g x = 0) :
    |⟪Ψ f, g⟫_ℝ| ≤ μ R * ‖f‖ * ‖g‖ := by
  obtain ⟨hμ_nn, _, hbound⟩ := (isL2Quasilocal_iff Ψ μ).mp hΨq
  set V : Set E := exterior (closedNeighborhood (l2Support f) R)
  have hg_V : ∀ᵐ x ∂volume, x ∉ V → g x = 0 :=
    hg_zero.mono fun x hx hxV ↦ hx fun hxU ↦ hxV (hU_sub hxU)
  rw [inner_eq_inner_restrictToDomainLp_of_ae_zero_compl isOpen_exterior.measurableSet (Ψ f) g hg_V]
  calc |⟪restrictToDomainLp V (Ψ f), restrictToDomainLp V g⟫_ℝ|
      ≤ ‖restrictToDomainLp V (Ψ f)‖ * ‖restrictToDomainLp V g‖ := abs_real_inner_le_norm _ _
    _ ≤ (μ R * ‖f‖) * ‖g‖ :=
        mul_le_mul (hbound f R hR) (norm_restrictToDomainLp_le V g) (norm_nonneg _)
          (mul_nonneg (hμ_nn R hR) (norm_nonneg f))

private theorem poissonOp_opAdjoint_l2Op_eq [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω)
    (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hΨ0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ))
    (hΨa0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ.adjoint))
    (g : RealFracSobolev E s) :
    poissonOp hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ.adjoint) hΨa0 g =
      poissonOp hs₀ hs₁ hΩ_bdd
        (opAdjoint_mem_B0Submodule (l2OpToHsNegCLM_mem_B0Submodule Ψ))
        (hΨ0.opAdjoint hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ)) g := by
  refine eq_poissonOp_of_sub_mem hs₀ hs₁ hΩ_bdd _ _
    (poissonOp_sub_mem_tildeSubmodule hs₀ hs₁ hΩ_bdd _ hΨa0 g) fun v hv ↦ ?_
  rw [opAdjoint_l2OpToHsNegCLM]
  exact perturbationFormCLM_poissonOp_eq_zero hs₀ hs₁ hΩ_bdd _ hΨa0 g hv

private theorem norm_poissonOp_sub_self_sub_toLp_le [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω W : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    {F u : RealFracSobolev E s} (hF : F ∈ tildeSubmodule E s (exteriorShell Ω W R))
    (hu : u ∈ tildeSubmodule E s Ω) {c : ℝ}
    (herr : ‖restrictToDomainLp Ω (poissonOp hs₀ hs₁ hΩ_bdd hΨ hΨ0 F).toLp -
      restrictToDomainLp Ω u.toLp‖ ≤ c) :
    ‖((poissonOp hs₀ hs₁ hΩ_bdd hΨ hΨ0 F - F) - u).toLp‖ ≤ c := by
  have hmem : (poissonOp hs₀ hs₁ hΩ_bdd hΨ hΨ0 F - F) - u ∈ tildeSubmodule E s Ω :=
    (tildeSubmodule E s Ω).sub_mem (poissonOp_sub_mem_tildeSubmodule hs₀ hs₁ hΩ_bdd hΨ hΨ0 F) hu
  rw [← norm_restrictToDomainLp_eq_norm_toLp hmem]
  have hdisj : Disjoint Ω (exteriorShell Ω W R) :=
    Set.disjoint_left.mpr fun _ hxΩ hxW ↦
      exteriorShell_subset_compl_closure Ω W R hxW (subset_closure hxΩ)
  have h1 := tildeToDomainLpCLM_poissonOp_sub_self_eq_of_disjoint hs₀ hs₁ hΩ_meas hΩ_bdd
    hdisj hΨ hΨ0 hF
  rw [tildeToDomainLpCLM_apply, coe_poissonOpSubSelfCLM] at h1
  rwa [toLp_sub, map_sub, h1]

private theorem quasilocal_pairing_err_le {s : ℝ} {Ω W₂ : Set E}
    {T : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {μ : ℝ → ℝ}
    {M R ε t : ℝ} (hM_nn : 0 ≤ M) (hT_le : ‖T‖ ≤ M) (hTq : IsL2Quasilocal T μ)
    (hR_pos : 0 < R) (hμR_pos : 0 < μ R) (hε_nn : 0 ≤ ε) (hε_le_one : ε ≤ 1)
    (hμ_rpow₁ : μ R * (μ R) ^ (-(1 / 4 : ℝ)) ≤ t)
    (hμ_rpow₂ : μ R * (μ R) ^ (-(1 / 4 : ℝ)) * (μ R) ^ (-(1 / 4 : ℝ)) = t)
    {u v F₁ F₂ r₁ r₂ u₁ u₂ : RealFracSobolev E s}
    (hu₁_eq : u₁ = F₁ + (u + r₁)) (hu₂_eq : u₂ = F₂ + (v + r₂))
    (hr₁_lp : ‖r₁.toLp‖ ≤ 2 * ε * ‖u‖) (hr₂_lp : ‖r₂.toLp‖ ≤ 2 * ε * ‖v‖)
    (hF₁_lp : ‖F₁.toLp‖ ≤ 2 * (μ R) ^ (-(1 / 4 : ℝ)) * ‖u‖)
    (hF₂_lp : ‖F₂.toLp‖ ≤ 2 * (μ R) ^ (-(1 / 4 : ℝ)) * ‖v‖)
    (hU₁ : Ω ∪ exteriorShell Ω W₂ R ⊆ exterior (closedNeighborhood (l2Support F₁.toLp) R))
    (hU₂ : Ω ⊆ exterior (closedNeighborhood (l2Support F₂.toLp) R))
    (hu₂_zero : ∀ᵐ x ∂volume, x ∉ Ω ∪ exteriorShell Ω W₂ R → u₂.toLp x = 0)
    (hu₁_zero : ∀ᵐ x ∂volume, x ∉ Ω → (u + r₁).toLp x = 0) :
    |⟪T u₁.toLp, u₂.toLp⟫_ℝ - ⟪T u.toLp, v.toLp⟫_ℝ| ≤
      (16 * t + 8 * M * ε) * (‖u‖ * ‖v‖) := by
  have hpow_nn : 0 ≤ (μ R) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hμR_pos.le _
  have huv_nn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  have hdecomp : ⟪T u₁.toLp, u₂.toLp⟫_ℝ - ⟪T u.toLp, v.toLp⟫_ℝ =
      ⟪T F₁.toLp, u₂.toLp⟫_ℝ + ⟪T (u + r₁).toLp, F₂.toLp⟫_ℝ +
        ⟪T r₁.toLp, (v + r₂).toLp⟫_ℝ + ⟪T u.toLp, r₂.toLp⟫_ℝ := by
    have h1 : u₁.toLp = F₁.toLp + (u + r₁).toLp := by rw [hu₁_eq, toLp_add]
    have h2 : u₂.toLp = F₂.toLp + (v + r₂).toLp := by rw [hu₂_eq, toLp_add]
    rw [h1, map_add, inner_add_left]
    conv_lhs => arg 1; arg 2; rw [h2, inner_add_right]
    simp only [toLp_add, map_add, inner_add_left, inner_add_right]
    ring
  have hr₁_le2 : ‖r₁.toLp‖ ≤ 2 * ‖u‖ := hr₁_lp.trans (by nlinarith [norm_nonneg u])
  have hr₂_le2 : ‖r₂.toLp‖ ≤ 2 * ‖v‖ := hr₂_lp.trans (by nlinarith [norm_nonneg v])
  have hur₁_norm : ‖(u + r₁).toLp‖ ≤ 3 * ‖u‖ := by
    rw [toLp_add]; linarith [norm_add_le u.toLp r₁.toLp, norm_toLp_le u]
  have hvr₂_norm : ‖(v + r₂).toLp‖ ≤ 3 * ‖v‖ := by
    rw [toLp_add]; linarith [norm_add_le v.toLp r₂.toLp, norm_toLp_le v]
  have hu₂_norm : ‖u₂.toLp‖ ≤ 2 * (μ R) ^ (-(1 / 4 : ℝ)) * ‖v‖ + 3 * ‖v‖ := by
    rw [hu₂_eq, toLp_add]; linarith [norm_add_le F₂.toLp (v + r₂).toLp]
  have hterm1 : |⟪T F₁.toLp, u₂.toLp⟫_ℝ| ≤ 10 * t * (‖u‖ * ‖v‖) := by
    have hq1 := abs_inner_quasilocal_le_of_support_subset hTq hR_pos F₁.toLp u₂.toLp hU₁ hu₂_zero
    calc |⟪T F₁.toLp, u₂.toLp⟫_ℝ|
        ≤ μ R * ‖F₁.toLp‖ * ‖u₂.toLp‖ := hq1
      _ ≤ μ R * (2 * (μ R) ^ (-(1 / 4 : ℝ)) * ‖u‖) *
            (2 * (μ R) ^ (-(1 / 4 : ℝ)) * ‖v‖ + 3 * ‖v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF₁_lp hμR_pos.le) hu₂_norm (norm_nonneg _)
            (mul_nonneg hμR_pos.le (mul_nonneg (mul_nonneg zero_le_two hpow_nn) (norm_nonneg u)))
      _ = (4 * (μ R * (μ R) ^ (-(1 / 4 : ℝ)) * (μ R) ^ (-(1 / 4 : ℝ))) +
            6 * (μ R * (μ R) ^ (-(1 / 4 : ℝ)))) * (‖u‖ * ‖v‖) := by ring
      _ ≤ (4 * t + 6 * t) * (‖u‖ * ‖v‖) := by
          rw [hμ_rpow₂]; exact mul_le_mul_of_nonneg_right (by linarith) huv_nn
      _ = 10 * t * (‖u‖ * ‖v‖) := by ring
  have hterm2 : |⟪T (u + r₁).toLp, F₂.toLp⟫_ℝ| ≤ 6 * t * (‖u‖ * ‖v‖) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have hq2 := abs_inner_quasilocal_le_of_support_subset (isL2Quasilocal_adjoint hTq) hR_pos
      F₂.toLp (u + r₁).toLp hU₂ hu₁_zero
    calc |⟪T.adjoint F₂.toLp, (u + r₁).toLp⟫_ℝ|
        ≤ μ R * ‖F₂.toLp‖ * ‖(u + r₁).toLp‖ := hq2
      _ ≤ μ R * (2 * (μ R) ^ (-(1 / 4 : ℝ)) * ‖v‖) * (3 * ‖u‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF₂_lp hμR_pos.le) hur₁_norm (norm_nonneg _)
            (mul_nonneg hμR_pos.le (mul_nonneg (mul_nonneg zero_le_two hpow_nn) (norm_nonneg v)))
      _ = 6 * (μ R * (μ R) ^ (-(1 / 4 : ℝ))) * (‖u‖ * ‖v‖) := by ring
      _ ≤ 6 * t * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_right (by linarith) huv_nn
  have hterm3 : |⟪T r₁.toLp, (v + r₂).toLp⟫_ℝ| ≤ 6 * M * ε * (‖u‖ * ‖v‖) := by
    calc |⟪T r₁.toLp, (v + r₂).toLp⟫_ℝ|
        ≤ ‖T r₁.toLp‖ * ‖(v + r₂).toLp‖ := abs_real_inner_le_norm _ _
      _ ≤ (M * (2 * ε * ‖u‖)) * (3 * ‖v‖) :=
          mul_le_mul ((T.le_opNorm _).trans (mul_le_mul hT_le hr₁_lp (norm_nonneg _) hM_nn))
            hvr₂_norm (norm_nonneg _)
            (mul_nonneg hM_nn (mul_nonneg (mul_nonneg zero_le_two hε_nn) (norm_nonneg u)))
      _ = 6 * M * ε * (‖u‖ * ‖v‖) := by ring
  have hterm4 : |⟪T u.toLp, r₂.toLp⟫_ℝ| ≤ 2 * M * ε * (‖u‖ * ‖v‖) := by
    calc |⟪T u.toLp, r₂.toLp⟫_ℝ|
        ≤ ‖T u.toLp‖ * ‖r₂.toLp‖ := abs_real_inner_le_norm _ _
      _ ≤ (M * ‖u‖) * (2 * ε * ‖v‖) :=
          mul_le_mul ((T.le_opNorm _).trans (mul_le_mul hT_le (norm_toLp_le u)
            (norm_nonneg _) hM_nn)) hr₂_lp (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg u))
      _ = 2 * M * ε * (‖u‖ * ‖v‖) := by ring
  rw [hdecomp]
  have htri1 := abs_add_le (⟪T F₁.toLp, u₂.toLp⟫_ℝ + ⟪T (u + r₁).toLp, F₂.toLp⟫_ℝ +
    ⟪T r₁.toLp, (v + r₂).toLp⟫_ℝ) (⟪T u.toLp, r₂.toLp⟫_ℝ)
  have htri2 := abs_add_le (⟪T F₁.toLp, u₂.toLp⟫_ℝ + ⟪T (u + r₁).toLp, F₂.toLp⟫_ℝ)
    (⟪T r₁.toLp, (v + r₂).toLp⟫_ℝ)
  have htri3 := abs_add_le (⟪T F₁.toLp, u₂.toLp⟫_ℝ) (⟪T (u + r₁).toLp, F₂.toLp⟫_ℝ)
  linarith

private theorem abs_inner_diff_le_of_decay_pos [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W₁ W₂ : Set E} (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) (hW₁_open : IsOpen W₁) (hW₁_unbdd : ¬ Bornology.IsBounded W₁)
    (hW₂_open : IsOpen W₂) (hW₂_unbdd : ¬ Bornology.IsBounded W₂)
    (hgeom : ∀ x₁ ∈ W₁, ∀ x₂ ∈ W₂,
      max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) ≤ dist x₁ x₂)
    {Ψ₁ Ψ₂ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {μ : ℝ → ℝ}
    (hΨ₁0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ₁))
    (hΨ₂0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ₂))
    (hΨ₁q : IsL2Quasilocal Ψ₁ μ) (hΨ₂q : IsL2Quasilocal Ψ₂ μ)
    (hμ_pos : ∀ r > 0, 0 < μ r)
    (hdec₁ : SatisfiesDecayCondition E s Ω W₁ (max ‖Ψ₁‖ ‖Ψ₂‖) μ)
    (hdec₂ : SatisfiesDecayCondition E s Ω W₂ (max ‖Ψ₁‖ ‖Ψ₂‖) μ)
    (hDN : ∀ (f₁ f₂ : E → ℝ) (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hc₁ : HasCompactSupport f₁)
      (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂) (hc₂ : HasCompactSupport f₂),
      tsupport f₁ ⊆ W₁ → tsupport f₂ ⊆ W₂ →
        dnMap hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ₁) hΨ₁0
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₁ hc₁))
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₂ hc₂)) =
        dnMap hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ₂) hΨ₂0
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₁ hc₁))
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₂ hc₂)))
    (u v : tildeSubmodule E s Ω) {η : ℝ} (hη : 0 < η) :
    |⟪Ψ₁ u.1.toLp - Ψ₂ u.1.toLp, v.1.toLp⟫_ℝ| ≤ η := by
  obtain ⟨_, hμ_tendsto, _⟩ := (isL2Quasilocal_iff Ψ₁ μ).mp hΨ₁q
  set M : ℝ := max ‖Ψ₁‖ ‖Ψ₂‖
  have hΨ₁_le : ‖Ψ₁‖ ≤ M := le_max_left _ _
  have hΨ₂_le : ‖Ψ₂‖ ≤ M := le_max_right _ _
  have hΨ₂a_le : ‖Ψ₂.adjoint‖ ≤ M := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hM_nn : 0 ≤ M := (norm_nonneg Ψ₁).trans hΨ₁_le
  have hΨ₂a0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ₂.adjoint) := by
    rw [← opAdjoint_l2OpToHsNegCLM]
    exact hΨ₂0.opAdjoint hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ₂)
  have hΨ₂aq : IsL2Quasilocal Ψ₂.adjoint μ := isL2Quasilocal_adjoint hΨ₂q
  set B : ℝ := (‖u.1‖ + 1) * (‖v.1‖ + 1)
  have hB_pos : 0 < B := mul_pos (by positivity) (by positivity)
  have huv_le_B : ‖u.1‖ * ‖v.1‖ ≤ B :=
    mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)
  set ε : ℝ := min 1 (η / (32 * (M + 1) * B))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hη (by positivity))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_le_eta : ε ≤ η / (32 * (M + 1) * B) := min_le_right _ _
  set τ : ℝ := min 1 ((η / (64 * B)) ^ 2)
  have hτ_pos : 0 < τ := lt_min zero_lt_one (sq_pos_of_pos (div_pos hη (by positivity)))
  have hev₁ := eventually_Qrunge_radius hdec₁ hμ_tendsto ((eventually_gt_atTop (0 : ℝ)).mono hμ_pos)
    hε_pos (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    (norm_nonneg (homogSolOp hs₀ hs₁ hΩ_bdd
      (opAdjoint_mem_B0Submodule (l2OpToHsNegCLM_mem_B0Submodule Ψ₁))
      (hΨ₁0.opAdjoint hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ₁))))
  have hev₂ := eventually_Qrunge_radius hdec₂ hμ_tendsto ((eventually_gt_atTop (0 : ℝ)).mono hμ_pos)
    hε_pos (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    (norm_nonneg (homogSolOp hs₀ hs₁ hΩ_bdd
      (opAdjoint_mem_B0Submodule (l2OpToHsNegCLM_mem_B0Submodule Ψ₂.adjoint))
      (hΨ₂a0.opAdjoint hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ₂.adjoint))))
  have hevμ := hμ_tendsto.eventually (Iio_mem_nhds hτ_pos)
  obtain ⟨R, ⟨hR_pos, hμR_pos, hsmall₁, hlog₁⟩, ⟨_, _, hsmall₂, hlog₂⟩, hμR_lt_τ⟩ :=
    (hev₁.and (hev₂.and hevμ)).exists
  have hμR_lt_one : μ R < 1 := lt_of_lt_of_le hμR_lt_τ (min_le_left _ _)
  have hμR_lt_sq : μ R < (η / (64 * B)) ^ 2 := lt_of_lt_of_le hμR_lt_τ (min_le_right _ _)
  set t : ℝ := (μ R) ^ (1 / 2 : ℝ)
  have ht_le : t ≤ η / (64 * B) := by
    have h1 := Real.rpow_le_rpow hμR_pos.le hμR_lt_sq.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : ((η / (64 * B)) ^ 2) ^ (1 / 2 : ℝ) = η / (64 * B) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hη.le (by positivity))]
      norm_num
    exact h1.trans_eq h2
  have hμ_rpow₁ : μ R * (μ R) ^ (-(1 / 4 : ℝ)) ≤ t := by
    have heq : μ R * (μ R) ^ (-(1 / 4 : ℝ)) = (μ R) ^ (3 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (μ R)]
      rw [← Real.rpow_add hμR_pos]; norm_num
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_ge hμR_pos hμR_lt_one.le (by norm_num)
  have hμ_rpow₂ : μ R * (μ R) ^ (-(1 / 4 : ℝ)) * (μ R) ^ (-(1 / 4 : ℝ)) = t := by
    conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (μ R)]
    rw [← Real.rpow_add hμR_pos, ← Real.rpow_add hμR_pos]
    dsimp only [t]; congr 1; norm_num
  obtain ⟨f₁, hf₁, hc₁, hsupp₁, herr₁, hnorm₁⟩ := quantitative_runge_smooth_at_radius hs₀ hs₁
    hΩ_smooth hΩ_bdd hW₁_open hW₁_unbdd hΨ₁_le hΨ₁0 hΨ₁q hR_pos hμR_pos hsmall₁ hlog₁ u.2
  obtain ⟨f₂, hf₂, hc₂, hsupp₂, herr₂, hnorm₂⟩ := quantitative_runge_smooth_at_radius hs₀ hs₁
    hΩ_smooth hΩ_bdd hW₂_open hW₂_unbdd hΨ₂a_le hΨ₂a0 hΨ₂aq hR_pos hμR_pos hsmall₂ hlog₂ v.2
  have h34 : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by norm_num
  rw [h34] at hnorm₁ hnorm₂
  let F₁ : RealFracSobolev E s := ofCompactSupport hf₁ hc₁
  let F₂ : RealFracSobolev E s := ofCompactSupport hf₂ hc₂
  let u₁ : RealFracSobolev E s :=
    poissonOp hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ₁) hΨ₁0 F₁
  let u₂ : RealFracSobolev E s :=
    poissonOp hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ₂.adjoint) hΨ₂a0 F₂
  let r₁ : RealFracSobolev E s := (u₁ - F₁) - u.1
  let r₂ : RealFracSobolev E s := (u₂ - F₂) - v.1
  have hF₁_mem : F₁ ∈ tildeSubmodule E s (exteriorShell Ω W₁ R) :=
    ofCompactSupport_mem_tildeSubmodule hf₁ hc₁ hsupp₁
  have hF₂_mem : F₂ ∈ tildeSubmodule E s (exteriorShell Ω W₂ R) :=
    ofCompactSupport_mem_tildeSubmodule hf₂ hc₂ hsupp₂
  have hr₁_mem : r₁ ∈ tildeSubmodule E s Ω :=
    (tildeSubmodule E s Ω).sub_mem (poissonOp_sub_mem_tildeSubmodule hs₀ hs₁ hΩ_bdd _ hΨ₁0 F₁) u.2
  have hr₂_mem : r₂ ∈ tildeSubmodule E s Ω :=
    (tildeSubmodule E s Ω).sub_mem (poissonOp_sub_mem_tildeSubmodule hs₀ hs₁ hΩ_bdd _ hΨ₂a0 F₂) v.2
  have hu₁_eq : u₁ = F₁ + (u.1 + r₁) := by dsimp only [r₁]; abel
  have hu₂_eq : u₂ = F₂ + (v.1 + r₂) := by dsimp only [r₂]; abel
  have hr₁_lp : ‖r₁.toLp‖ ≤ 2 * ε * ‖u.1‖ :=
    norm_poissonOp_sub_self_sub_toLp_le hs₀ hs₁ hΩ_smooth.isOpen.measurableSet hΩ_bdd _ hΨ₁0
      hF₁_mem u.2 herr₁
  have hr₂_lp : ‖r₂.toLp‖ ≤ 2 * ε * ‖v.1‖ :=
    norm_poissonOp_sub_self_sub_toLp_le hs₀ hs₁ hΩ_smooth.isOpen.measurableSet hΩ_bdd _ hΨ₂a0
      hF₂_mem v.2 herr₂
  have hF₁_lp : ‖F₁.toLp‖ ≤ 2 * (μ R) ^ (-(1 / 4 : ℝ)) * ‖u.1‖ :=
    (norm_toLp_le F₁).trans (hnorm₁.trans (mul_le_mul_of_nonneg_left (norm_toLp_le u.1)
      (mul_nonneg zero_le_two (Real.rpow_nonneg hμR_pos.le _))))
  have hF₂_lp : ‖F₂.toLp‖ ≤ 2 * (μ R) ^ (-(1 / 4 : ℝ)) * ‖v.1‖ :=
    (norm_toLp_le F₂).trans (hnorm₂.trans (mul_le_mul_of_nonneg_left (norm_toLp_le v.1)
      (mul_nonneg zero_le_two (Real.rpow_nonneg hμR_pos.le _))))
  have hK₁_sub_ext : tsupport f₁ ⊆ exterior (closedNeighborhood Ω R) :=
    hsupp₁.trans (by
      rw [exteriorShell_eq_inter_exterior_closedNeighborhood]; exact inter_subset_right)
  have hK₂_sub_ext : tsupport f₂ ⊆ exterior (closedNeighborhood Ω R) :=
    hsupp₂.trans (by
      rw [exteriorShell_eq_inter_exterior_closedNeighborhood]; exact inter_subset_right)
  have hΩ_sub_U₁ : Ω ⊆ exterior (closedNeighborhood (l2Support F₁.toLp) R) :=
    (subset_exterior_closedNeighborhood_of_isCompact hc₁ hK₁_sub_ext).trans
      (exterior_anti (closedNeighborhood_mono_set
        (hsSupport_eq_l2Support hs₀.le F₁ ▸ hsSupport_ofCompactSupport_subset hs₀.le hf₁ hc₁) R))
  have hW₂_sub_U₁ : exteriorShell Ω W₂ R ⊆ exterior (closedNeighborhood (l2Support F₁.toLp) R) :=
    (exteriorShell_subset_exterior_closedNeighborhood_of_geom hΩ_ne hgeom hR_pos hc₁ hsupp₁).trans
      (exterior_anti (closedNeighborhood_mono_set
        (hsSupport_eq_l2Support hs₀.le F₁ ▸ hsSupport_ofCompactSupport_subset hs₀.le hf₁ hc₁) R))
  have hΩ_sub_U₂ : Ω ⊆ exterior (closedNeighborhood (l2Support F₂.toLp) R) :=
    (subset_exterior_closedNeighborhood_of_isCompact hc₂ hK₂_sub_ext).trans
      (exterior_anti (closedNeighborhood_mono_set
        (hsSupport_eq_l2Support hs₀.le F₂ ▸ hsSupport_ofCompactSupport_subset hs₀.le hf₂ hc₂) R))
  have hu₂_zero_compl : ∀ᵐ x ∂volume, x ∉ Ω ∪ exteriorShell Ω W₂ R → u₂.toLp x = 0 := by
    have h1 := mem_zeroOutsideSubmodule_iff.mp
      (tildeSubmodule_le_zeroOutsideSubmodule s (exteriorShell Ω W₂ R) hF₂_mem)
    have h2 := mem_zeroOutsideSubmodule_iff.mp
      (tildeSubmodule_le_zeroOutsideSubmodule s Ω ((tildeSubmodule E s Ω).add_mem v.2 hr₂_mem))
    filter_upwards [h1, h2, Lp.coeFn_add F₂.toLp (v.1 + r₂).toLp] with x hx1 hx2 hadd hnot
    have hnotΩ : x ∉ Ω := fun hm ↦ hnot (Or.inl hm)
    have hnotW : x ∉ exteriorShell Ω W₂ R := fun hm ↦ hnot (Or.inr hm)
    rw [hu₂_eq, toLp_add, hadd, Pi.add_apply, hx1 hnotW, hx2 hnotΩ, add_zero]
  have hu₁_rem_zero_compl : ∀ᵐ x ∂volume, x ∉ Ω → (u.1 + r₁).toLp x = 0 :=
    mem_zeroOutsideSubmodule_iff.mp
      (tildeSubmodule_le_zeroOutsideSubmodule s Ω ((tildeSubmodule E s Ω).add_mem u.2 hr₁_mem))
  have halex : ⟪Ψ₁ u₁.toLp, u₂.toLp⟫_ℝ = ⟪Ψ₂ u₁.toLp, u₂.toLp⟫_ℝ := by
    have h0 := alessandrini_identity hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ₁) hΨ₁0
      (l2OpToHsNegCLM_mem_B0Submodule Ψ₂) hΨ₂0 F₁ F₂
    rw [hDN f₁ f₂ hf₁ hc₁ hf₂ hc₂ (hsupp₁.trans (exteriorShell_subset_left _ _ _))
        (hsupp₂.trans (exteriorShell_subset_left _ _ _)), sub_self,
      ← poissonOp_opAdjoint_l2Op_eq hs₀ hs₁ hΩ_bdd Ψ₂ hΨ₂0 hΨ₂a0 F₂] at h0
    simp only [sub_apply, l2OpToHsNegCLM_apply_apply] at h0
    exact sub_eq_zero.mp h0.symm
  have hrew : ⟪Ψ₁ u.1.toLp - Ψ₂ u.1.toLp, v.1.toLp⟫_ℝ =
      (⟪Ψ₂ u₁.toLp, u₂.toLp⟫_ℝ - ⟪Ψ₂ u.1.toLp, v.1.toLp⟫_ℝ) -
        (⟪Ψ₁ u₁.toLp, u₂.toLp⟫_ℝ - ⟪Ψ₁ u.1.toLp, v.1.toLp⟫_ℝ) := by
    rw [inner_sub_left, halex]; ring
  have he1 := quasilocal_pairing_err_le hM_nn hΨ₁_le hΨ₁q hR_pos hμR_pos hε_pos.le hε_le_one
    hμ_rpow₁ hμ_rpow₂ hu₁_eq hu₂_eq hr₁_lp hr₂_lp hF₁_lp hF₂_lp
    (union_subset hΩ_sub_U₁ hW₂_sub_U₁) hΩ_sub_U₂ hu₂_zero_compl hu₁_rem_zero_compl
  have he2 := quasilocal_pairing_err_le hM_nn hΨ₂_le hΨ₂q hR_pos hμR_pos hε_pos.le hε_le_one
    hμ_rpow₁ hμ_rpow₂ hu₁_eq hu₂_eq hr₁_lp hr₂_lp hF₁_lp hF₂_lp
    (union_subset hΩ_sub_U₁ hW₂_sub_U₁) hΩ_sub_U₂ hu₂_zero_compl hu₁_rem_zero_compl
  have hpart1 : 32 * t * (‖u.1‖ * ‖v.1‖) ≤ η / 2 := by
    calc 32 * t * (‖u.1‖ * ‖v.1‖)
        ≤ 32 * (η / (64 * B)) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht_le (by norm_num)) huv_le_B
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = η / 2 := by field_simp [hB_pos.ne']; ring
  have hpart2 : 16 * M * ε * (‖u.1‖ * ‖v.1‖) ≤ η / 2 := by
    calc 16 * M * ε * (‖u.1‖ * ‖v.1‖)
        ≤ 16 * (M + 1) * (η / (32 * (M + 1) * B)) * B :=
          mul_le_mul (mul_le_mul (by linarith) hε_le_eta hε_pos.le (by positivity)) huv_le_B
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = η / 2 := by field_simp [hB_pos.ne', (show M + 1 ≠ 0 by positivity)]; ring
  calc |⟪Ψ₁ u.1.toLp - Ψ₂ u.1.toLp, v.1.toLp⟫_ℝ|
      ≤ |⟪Ψ₂ u₁.toLp, u₂.toLp⟫_ℝ - ⟪Ψ₂ u.1.toLp, v.1.toLp⟫_ℝ| +
          |⟪Ψ₁ u₁.toLp, u₂.toLp⟫_ℝ - ⟪Ψ₁ u.1.toLp, v.1.toLp⟫_ℝ| := by
        rw [hrew]; exact abs_sub _ _
    _ ≤ (16 * t + 8 * M * ε) * (‖u.1‖ * ‖v.1‖) + (16 * t + 8 * M * ε) * (‖u.1‖ * ‖v.1‖) :=
        add_le_add he2 he1
    _ = 32 * t * (‖u.1‖ * ‖v.1‖) + 16 * M * ε * (‖u.1‖ * ‖v.1‖) := by ring
    _ ≤ η / 2 + η / 2 := add_le_add hpart1 hpart2
    _ = η := add_halves η

/-- **Uniqueness for the fractional Calderón problem with quasilocal perturbations**:
for `[Nontrivial E]`, `0 < s < 1`, smooth bounded open `Ω`, unbounded open sets `W₁, W₂` satisfying
`max (infDist x₁ Ω) (infDist x₂ Ω) ≤ dist x₁ x₂` for all `x₁ ∈ W₁, x₂ ∈ W₂`, and `L²`-quasilocal
perturbations `Ψ₁, Ψ₂ : L²(E) →L[ℝ] L²(E)` with common decay function `μ` satisfying
`SatisfiesDecayCondition` on both `W₁` and `W₂` at norm bound `max ‖Ψ₁‖ ‖Ψ₂‖` and
`ZeroNotDirichletEigenvalue Ω`, equality of local DN data `Λ_{Ψ₁} f|_{W₂} = Λ_{Ψ₂} f|_{W₂}` for
all `f ∈ C_c^∞(W₁)` implies `Ψ₁ = Ψ₂` as operators in `B(H̃^s(Ω), H^{-s}(Ω))`. Exterior containment
`W₁, W₂ ⊆ exterior Ω` is not required as an extra hypothesis because the proof restricts to
exterior shells `exteriorShell Ω W_j R ⊆ exterior Ω`. -/
theorem uniqueness_quasilocal [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W₁ W₂ : Set E} (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW₁_open : IsOpen W₁) (hW₁_unbdd : ¬ Bornology.IsBounded W₁)
    (hW₂_open : IsOpen W₂) (hW₂_unbdd : ¬ Bornology.IsBounded W₂)
    (hgeom : ∀ x₁ ∈ W₁, ∀ x₂ ∈ W₂,
      max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) ≤ dist x₁ x₂)
    {Ψ₁ Ψ₂ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {μ : ℝ → ℝ}
    (hΨ₁0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ₁))
    (hΨ₂0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ₂))
    (hΨ₁q : IsL2Quasilocal Ψ₁ μ) (hΨ₂q : IsL2Quasilocal Ψ₂ μ)
    (hdec₁ : SatisfiesDecayCondition E s Ω W₁ (max ‖Ψ₁‖ ‖Ψ₂‖) μ)
    (hdec₂ : SatisfiesDecayCondition E s Ω W₂ (max ‖Ψ₁‖ ‖Ψ₂‖) μ)
    (hDN : ∀ (f₁ f₂ : E → ℝ) (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hc₁ : HasCompactSupport f₁)
      (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂) (hc₂ : HasCompactSupport f₂),
      tsupport f₁ ⊆ W₁ → tsupport f₂ ⊆ W₂ →
        dnMap hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ₁) hΨ₁0
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₁ hc₁))
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₂ hc₂)) =
        dnMap hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ₂) hΨ₂0
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₁ hc₁))
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₂ hc₂))) :
    hsNegOpToDomainCLM E s Ω (l2OpToHsNegCLM E s Ψ₁) =
      hsNegOpToDomainCLM E s Ω (l2OpToHsNegCLM E s Ψ₂) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · ext u v
    have hu0 : u.1 = 0 := by
      have h0 := mem_zeroOutsideSubmodule_iff.mp (tildeSubmodule_le_zeroOutsideSubmodule s ∅ u.2)
      refine toLp_injective (Lp.ext ?_)
      filter_upwards [h0, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx hz
      rw [hx (notMem_empty x), toLp_zero, hz, Pi.zero_apply]
    simp [hu0]
  by_cases hzero : ∃ R₀ > 0, μ R₀ = 0
  · obtain ⟨R₀, hR₀_pos, hμR₀⟩ := hzero
    have hP₁ : HasPropagationBound hs₀.le (l2OpToHsNegCLM E s Ψ₁) R₀ :=
      hasPropagationBound_l2OpToHsNegCLM hs₀.le
        (hasL2PropagationBound_of_decay_eq_zero hΨ₁q hR₀_pos hμR₀)
    have hP₂ : HasPropagationBound hs₀.le (l2OpToHsNegCLM E s Ψ₂) R₀ :=
      hasPropagationBound_l2OpToHsNegCLM hs₀.le
        (hasL2PropagationBound_of_decay_eq_zero hΨ₂q hR₀_pos hμR₀)
    have hp_le : max (propagation hs₀.le (l2OpToHsNegCLM E s Ψ₁))
        (propagation hs₀.le (l2OpToHsNegCLM E s Ψ₂)) ≤ R₀ :=
      max_le (propagation_le_of_hasPropagationBound hP₁)
        (propagation_le_of_hasPropagationBound hP₂)
    refine uniqueness_finite_propagation hs₀ hs₁ hΩ_smooth.isOpen hΩ_bdd
      (isOpen_exteriorShell hW₁_open (R₀ + 1))
      (exteriorShell_nonempty_of_isBounded_not_isBounded hΩ_bdd hW₁_unbdd (R₀ + 1))
      ((exterior_def Ω).symm ▸ exteriorShell_subset_compl_closure Ω W₁ (R₀ + 1))
      (isOpen_exteriorShell hW₂_open (R₀ + 1))
      (exteriorShell_nonempty_of_isBounded_not_isBounded hΩ_bdd hW₂_unbdd (R₀ + 1))
      ((exterior_def Ω).symm ▸ exteriorShell_subset_compl_closure Ω W₂ (R₀ + 1))
      (l2OpToHsNegCLM_mem_B0Submodule Ψ₁) (l2OpToHsNegCLM_mem_B0Submodule Ψ₂)
      hΨ₁0 hΨ₂0
      ((hasFinitePropagation_iff hs₀.le _).mpr ⟨R₀, hP₁⟩)
      ((hasFinitePropagation_iff hs₀.le _).mpr ⟨R₀, hP₂⟩)
      (fun x hx y hy ↦ hp_le.trans (by
        have hlt := lt_dist_of_mem_exteriorShell hy hx
        rw [dist_comm]; linarith))
      (fun x hx y hy ↦ hp_le.trans (by
        have hlt := lt_dist_of_mem_exteriorShell hy hx
        rw [dist_comm]; linarith))
      (fun x₁ hx₁ x₂ hx₂ ↦ hp_le.trans (by
        have hlt := lt_infDist_of_mem_exteriorShell hΩ_ne hx₁
        have hge := (le_max_left _ _).trans
          (hgeom x₁ (mem_exteriorShell_iff.mp hx₁).1 x₂ (mem_exteriorShell_iff.mp hx₂).1)
        linarith))
      (fun f₁ f₂ hf₁ hc₁ hf₂ hc₂ h₁ h₂ ↦
        hDN f₁ f₂ hf₁ hc₁ hf₂ hc₂
          (h₁.trans (exteriorShell_subset_left _ _ _))
          (h₂.trans (exteriorShell_subset_left _ _ _)))
  push Not at hzero
  obtain ⟨hμ_nn, _, _⟩ := (isL2Quasilocal_iff Ψ₁ μ).mp hΨ₁q
  have hμ_pos : ∀ r > 0, 0 < μ r := fun r hr ↦ lt_of_le_of_ne (hμ_nn r hr) (Ne.symm (hzero r hr))
  ext u v
  rw [hsNegOpToDomainCLM_apply_apply, hsNegOpToDomainCLM_apply_apply,
    l2OpToHsNegCLM_apply_apply, l2OpToHsNegCLM_apply_apply]
  refine sub_eq_zero.mp ?_
  rw [← inner_sub_left]
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (abs_nonneg _))
  rw [zero_add]
  exact abs_inner_diff_le_of_decay_pos hs₀ hs₁ hΩ_smooth hΩ_bdd hΩ_ne hW₁_open hW₁_unbdd
    hW₂_open hW₂_unbdd hgeom hΨ₁0 hΨ₂0 hΨ₁q hΨ₂q hμ_pos hdec₁ hdec₂ hDN u v hη

end QuasilocalUniqueness

/-! ### Part 3: Polar Cones, Opposite Orthants, and Smooth Unbounded Opposite Paraboloids -/

section PolarConeAndGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The polar cone `C^O(W) := {x : E | ∀ w ∈ W, ⟪x, w⟫_ℝ ≤ 0}` of a subset `W ⊆ E`. -/
def polarCone (W : Set E) : Set E := {x : E | ∀ w ∈ W, ⟪x, w⟫_ℝ ≤ 0}

/-- Definitional formula for `polarCone`. -/
theorem polarCone_def (W : Set E) : polarCone W = {x : E | ∀ w ∈ W, ⟪x, w⟫_ℝ ≤ 0} := by rfl

/-- Membership characterization for `polarCone`. -/
@[simp, grind =]
theorem mem_polarCone_iff {W : Set E} {x : E} : x ∈ polarCone W ↔ ∀ w ∈ W, ⟪x, w⟫_ℝ ≤ 0 := Iff.rfl

/-- Symmetry of polar-cone inclusion: `W₂ ⊆ polarCone W₁ ↔ W₁ ⊆ polarCone W₂`. -/
theorem subset_polarCone_comm {W₁ W₂ : Set E} : W₂ ⊆ polarCone W₁ ↔ W₁ ⊆ polarCone W₂ :=
  ⟨fun h x₁ hx₁ x₂ hx₂ ↦ by rw [real_inner_comm]; exact h hx₂ x₁ hx₁,
   fun h x₂ hx₂ x₁ hx₁ ↦ by rw [real_inner_comm]; exact h hx₁ x₂ hx₂⟩

/-- Polar-cone sufficient condition for the quasilocal geometric hypothesis: if `0 ∈ Ω` and
`W₂ ⊆ polarCone W₁`, then `max (infDist x₁ Ω) (infDist x₂ Ω) ≤ dist x₁ x₂` for all
`x₁ ∈ W₁, x₂ ∈ W₂`. -/
theorem ge_max_infDist_of_subset_polarCone {Ω W₁ W₂ : Set E} (h0 : (0 : E) ∈ Ω)
    (hpol : W₂ ⊆ polarCone W₁) {x₁ x₂ : E} (hx₁ : x₁ ∈ W₁) (hx₂ : x₂ ∈ W₂) :
    max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) ≤ dist x₁ x₂ := by
  have hinn : ⟪x₁, x₂⟫_ℝ ≤ 0 := by rw [real_inner_comm]; exact hpol hx₂ x₁ hx₁
  have hsq : dist x₁ x₂ ^ 2 = ‖x₁‖ ^ 2 - 2 * ⟪x₁, x₂⟫_ℝ + ‖x₂‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
  have h1 : ‖x₁‖ ≤ dist x₁ x₂ :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ‖x₂‖]) dist_nonneg
  have h2 : ‖x₂‖ ≤ dist x₁ x₂ :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ‖x₁‖]) dist_nonneg
  have hd1 : Metric.infDist x₁ Ω ≤ ‖x₁‖ := by
    simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := x₁) h0
  have hd2 : Metric.infDist x₂ Ω ≤ ‖x₂‖ := by
    simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := x₂) h0
  exact max_le (hd1.trans h1) (hd2.trans h2)

/-- Open positive orthant `{x | ∀ i, 0 < x i}` in `EuclideanSpace ℝ (Fin n)`. -/
def posOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, 0 < x i}

/-- Definitional formula for `posOrthant`. -/
theorem posOrthant_def (n : ℕ) : posOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i} := by
  rfl

/-- Membership characterization for `posOrthant`. -/
@[simp, grind =]
theorem mem_posOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ posOrthant n ↔ ∀ i, 0 < x i := Iff.rfl

/-- Open negative orthant `{x | ∀ i, x i < 0}` in `EuclideanSpace ℝ (Fin n)`. -/
def negOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i < 0}

/-- Definitional formula for `negOrthant`. -/
theorem negOrthant_def (n : ℕ) : negOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i < 0} := by
  rfl

/-- Membership characterization for `negOrthant`. -/
@[simp, grind =]
theorem mem_negOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ negOrthant n ↔ ∀ i, x i < 0 := Iff.rfl

/-- Opposite orthants lie in each other's polar cones: `negOrthant n ⊆ polarCone (posOrthant n)`. -/
theorem negOrthant_subset_polarCone_posOrthant (n : ℕ) :
    negOrthant n ⊆ polarCone (posOrthant n) := fun x hx w hw ↦ by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  change inner ℝ (x i) (w i) ≤ 0
  rw [RCLike.inner_apply, conj_trivial]
  exact mul_nonpos_of_nonneg_of_nonpos (hw i).le (hx i).le

/-- Symmetric opposite-orthant polar-cone inclusion: `posOrthant n ⊆ polarCone (negOrthant n)`. -/
theorem posOrthant_subset_polarCone_negOrthant (n : ℕ) :
    posOrthant n ⊆ polarCone (negOrthant n) :=
  subset_polarCone_comm.mp (negOrthant_subset_polarCone_posOrthant n)

/-- Openness of `posOrthant n`. -/
theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  have heq : posOrthant n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 < x i} := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)

/-- Openness of `negOrthant n`. -/
theorem isOpen_negOrthant (n : ℕ) : IsOpen (negOrthant n) := by
  have heq : negOrthant n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | x i < 0} := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const

/-- Unboundedness of `posOrthant n` for `0 < n`. -/
theorem not_isBounded_posOrthant {n : ℕ} (hn : 0 < n) : ¬ Bornology.IsBounded (posOrthant n) :=
  fun hbdd ↦ by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set t : ℝ := max 1 (R + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have htR : R + 1 ≤ t := le_max_right _ _
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ t)
  have hx_mem : x ∈ posOrthant n := fun _ ↦ by change 0 < t; linarith
  have hx_norm : ‖x‖ ≤ R := by
    simpa [mem_closedBall, dist_zero_right] using hR hx_mem
  have hcoord : t ≤ ‖x‖ := by
    have hle := PiLp.norm_apply_le x ⟨0, hn⟩
    simpa [x, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t)] using hle
  linarith

/-- Unboundedness of `negOrthant n` for `0 < n`. -/
theorem not_isBounded_negOrthant {n : ℕ} (hn : 0 < n) : ¬ Bornology.IsBounded (negOrthant n) :=
  fun hbdd ↦ by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set t : ℝ := max 1 (R + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have htR : R + 1 ≤ t := le_max_right _ _
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ -t)
  have hx_mem : x ∈ negOrthant n := fun _ ↦ by change -t < 0; linarith
  have hx_norm : ‖x‖ ≤ R := by
    simpa [mem_closedBall, dist_zero_right] using hR hx_mem
  have hcoord : t ≤ ‖x‖ := by
    have hle := PiLp.norm_apply_le x ⟨0, hn⟩
    simpa [x, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith : 0 < t)] using hle
  linarith

/-- Positive open paraboloid `{x : E | 2 + ‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2 < ⟪x, e⟫_ℝ}` along direction
`e : E`. -/
def posParaboloid (e : E) : Set E :=
  {x : E | 2 + ‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2 < ⟪x, e⟫_ℝ}

/-- Definitional formula for `posParaboloid`. -/
theorem posParaboloid_def (e : E) :
    posParaboloid e = {x : E | 2 + ‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2 < ⟪x, e⟫_ℝ} := by rfl

/-- Membership characterization for `posParaboloid`. -/
@[simp, grind =]
theorem mem_posParaboloid_iff {e x : E} :
    x ∈ posParaboloid e ↔ 2 + ‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2 < ⟪x, e⟫_ℝ := Iff.rfl

/-- Negative open paraboloid `{x : E | ⟪x, e⟫_ℝ < -(2 + ‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2)}` along direction
`-e`. -/
def negParaboloid (e : E) : Set E :=
  {x : E | ⟪x, e⟫_ℝ < -(2 + ‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2)}

/-- Definitional formula for `negParaboloid`. -/
theorem negParaboloid_def (e : E) :
    negParaboloid e = {x : E | ⟪x, e⟫_ℝ < -(2 + ‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2)} := by rfl

/-- Membership characterization for `negParaboloid`. -/
@[simp, grind =]
theorem mem_negParaboloid_iff {e x : E} :
    x ∈ negParaboloid e ↔ ⟪x, e⟫_ℝ < -(2 + ‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2) := Iff.rfl

/-- Symmetry identity `negParaboloid e = posParaboloid (-e)`. -/
theorem negParaboloid_eq_posParaboloid_neg (e : E) : negParaboloid e = posParaboloid (-e) := by
  ext x
  simp only [mem_negParaboloid_iff, mem_posParaboloid_iff, inner_neg_right, neg_sq]
  constructor <;> intro h <;> linarith

/-- For any unit vector `e` (`‖e‖ = 1`), `posParaboloid e` is unbounded. -/
theorem not_isBounded_posParaboloid {e : E} (he : ‖e‖ = 1) :
    ¬ Bornology.IsBounded (posParaboloid e) := fun hbdd ↦ by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  set t : ℝ := max 3 (R + 1)
  have ht3 : 3 ≤ t := le_max_left _ _
  have htR : R + 1 ≤ t := le_max_right _ _
  have hmem : t • e ∈ posParaboloid e := by
    rw [mem_posParaboloid_iff, norm_smul, Real.norm_of_nonneg (by linarith), he, mul_one,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    linarith
  have hdist : dist (t • e) 0 ≤ R := mem_closedBall.mp (hR hmem)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith), he, mul_one] at hdist
  linarith

/-- For any unit vector `e` (`‖e‖ = 1`), `negParaboloid e` is unbounded. -/
theorem not_isBounded_negParaboloid {e : E} (he : ‖e‖ = 1) :
    ¬ Bornology.IsBounded (negParaboloid e) := by
  rw [negParaboloid_eq_posParaboloid_neg]
  exact not_isBounded_posParaboloid (by rwa [norm_neg])

/-- For any unit vector `e` (`‖e‖ = 1`), `posParaboloid e` lies in `exterior (ball 0 1)`. -/
theorem posParaboloid_subset_exterior_ball {e : E} (he : ‖e‖ = 1) :
    posParaboloid e ⊆ exterior (ball (0 : E) 1) := fun x hx ↦ by
  rw [mem_exterior_iff]
  intro hcl
  have hx1 : ‖x‖ ≤ 1 := by
    simpa [mem_closedBall, dist_zero_right] using closure_ball_subset_closedBall hcl
  have hcs : |⟪x, e⟫_ℝ| ≤ ‖x‖ := by
    simpa [he] using abs_real_inner_le_norm x e
  have hsq : ⟪x, e⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg ⟪x, e⟫_ℝ, norm_nonneg x]) hcs
  have hx' : 2 + ‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2 < ⟪x, e⟫_ℝ := hx
  linarith [le_abs_self ⟪x, e⟫_ℝ]

/-- For any unit vector `e` (`‖e‖ = 1`), `negParaboloid e` lies in `exterior (ball 0 1)`. -/
theorem negParaboloid_subset_exterior_ball {e : E} (he : ‖e‖ = 1) :
    negParaboloid e ⊆ exterior (ball (0 : E) 1) := by
  rw [negParaboloid_eq_posParaboloid_neg]
  exact posParaboloid_subset_exterior_ball (by rwa [norm_neg])

/-- Opposite paraboloids lie in each other's polar cones: for `‖e‖ = 1`,
`negParaboloid e ⊆ polarCone (posParaboloid e)`. -/
theorem negParaboloid_subset_polarCone_posParaboloid {e : E} (he : ‖e‖ = 1) :
    negParaboloid e ⊆ polarCone (posParaboloid e) := fun y hy x hx ↦ by
  set a : ℝ := ⟪x, e⟫_ℝ
  set b : ℝ := -⟪y, e⟫_ℝ
  set xPerp : E := x - a • e
  set yPerp : E := y + b • e
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hxPerp_sq : ‖xPerp‖ ^ 2 = ‖x‖ ^ 2 - a ^ 2 := by
    dsimp only [xPerp]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
      real_inner_smul_right]
    dsimp only [a]; ring
  have hyPerp_sq : ‖yPerp‖ ^ 2 = ‖y‖ ^ 2 - b ^ 2 := by
    dsimp only [yPerp]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
      real_inner_smul_right]
    dsimp only [b]; ring
  have ha : 2 + ‖xPerp‖ ^ 2 < a := by
    have hx' : 2 + ‖x‖ ^ 2 - a ^ 2 < a := mem_posParaboloid_iff.mp hx
    linarith [hxPerp_sq]
  have hb : 2 + ‖yPerp‖ ^ 2 < b := by
    have hy' : -b < -(2 + ‖y‖ ^ 2 - b ^ 2) := by
      simpa only [mem_negParaboloid_iff, b, neg_neg, neg_sq] using hy
    linarith [hyPerp_sq]
  have hinner_eq : ⟪y, x⟫_ℝ = -a * b + ⟪yPerp, xPerp⟫_ℝ := by
    have hx_split : x = a • e + xPerp := by dsimp only [xPerp]; abel
    have hy_split : y = (-b) • e + yPerp := by dsimp only [yPerp]; rw [neg_smul]; abel
    have hx_orth : ⟪e, xPerp⟫_ℝ = 0 := by
      dsimp only [xPerp]; rw [inner_sub_right, real_inner_smul_right, hee, real_inner_comm]
      dsimp only [a]; ring
    have hy_orth : ⟪yPerp, e⟫_ℝ = 0 := by
      dsimp only [yPerp]; rw [inner_add_left, real_inner_smul_left, hee]
      dsimp only [b]; ring
    conv_lhs => rw [hy_split, hx_split]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hee, hx_orth, hy_orth]
    ring
  have hcs : ⟪yPerp, xPerp⟫_ℝ ≤ ‖yPerp‖ * ‖xPerp‖ := real_inner_le_norm yPerp xPerp
  have hamgm : 2 * (‖yPerp‖ * ‖xPerp‖) ≤ ‖yPerp‖ ^ 2 + ‖xPerp‖ ^ 2 := by
    nlinarith [sq_nonneg (‖yPerp‖ - ‖xPerp‖)]
  nlinarith [sq_nonneg ‖xPerp‖, sq_nonneg ‖yPerp‖]

section SmoothParaboloids

variable [FiniteDimensional ℝ E]

/-- In any finite-dimensional real inner product space, `posParaboloid e` is a smooth open set for
every unit vector `e` (`‖e‖ = 1`). -/
theorem isSmoothOpenSet_posParaboloid {e : E} (he : ‖e‖ = 1) :
    IsSmoothOpenSet (posParaboloid e) := by
  let φ : E → ℝ := fun x ↦ 2 + ‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2 - ⟪x, e⟫_ℝ
  have hset : posParaboloid e = {x : E | φ x < 0} := by
    ext x; simp only [mem_posParaboloid_iff, Set.mem_ofPred_eq, φ, sub_neg]
  have hφ_eq : φ = fun x : E ↦ 2 + ⟪x, x⟫_ℝ - ⟪x, e⟫_ℝ ^ 2 - ⟪x, e⟫_ℝ := by
    ext x; simp only [φ, real_inner_self_eq_norm_sq]
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := by
    rw [hφ_eq]
    exact (((contDiff_const.add (contDiff_id.inner ℝ contDiff_id)).sub
      ((contDiff_id.inner ℝ contDiff_const).pow 2)).sub (contDiff_id.inner ℝ contDiff_const))
  refine isSmoothOpenSet_of_global_defining hφ_smooth hset fun x _ ↦ ?_
  set g : E := (2 : ℝ) • x - (2 * ⟪x, e⟫_ℝ + 1) • e
  have hinner_self : HasFDerivAt (fun y : E ↦ ⟪y, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    refine h1.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm v x]
    ring
  have hinner_e : HasFDerivAt (fun y : E ↦ ⟪y, e⟫_ℝ) (innerSL ℝ e) x := by
    have heq : (fun y : E ↦ ⟪y, e⟫_ℝ) = (innerSL ℝ e : E → ℝ) := by
      ext y; exact (real_inner_comm y e).symm
    rw [heq]
    exact (innerSL ℝ e).hasFDerivAt
  have hinner_e_sq :
      HasFDerivAt (fun y : E ↦ ⟪y, e⟫_ℝ ^ 2) ((2 * ⟪x, e⟫_ℝ) • innerSL ℝ e) x := by
    have h1 := hinner_e.pow 2
    refine h1.congr_fderiv ?_
    ext v
    simp [mul_assoc]
  have hφ_fderiv : HasFDerivAt φ (InnerProductSpace.toDual ℝ E g) x := by
    rw [hφ_eq]
    refine (((hasFDerivAt_const (2 : ℝ) x).add hinner_self).sub hinner_e_sq).sub hinner_e
      |>.congr_fderiv ?_
    ext v
    change ((0 : E →L[ℝ] ℝ) + (2 : ℝ) • innerSL ℝ x - (2 * ⟪x, e⟫_ℝ) • innerSL ℝ e -
        innerSL ℝ e) v = ⟪g, v⟫_ℝ
    simp only [sub_apply, add_apply, zero_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      g, inner_sub_left, real_inner_smul_left]
    ring
  have hgrad : gradient φ x = g := (hasGradientAt_iff_hasFDerivAt.mpr hφ_fderiv).gradient
  rw [hgrad]
  intro hg0
  have hdot : ⟪g, e⟫_ℝ = -1 := by
    dsimp only [g]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he, one_pow]
    ring
  rw [hg0, inner_zero_left] at hdot
  norm_num at hdot

/-- In any finite-dimensional real inner product space, `negParaboloid e` is a smooth open set for
every unit vector `e` (`‖e‖ = 1`). -/
theorem isSmoothOpenSet_negParaboloid {e : E} (he : ‖e‖ = 1) :
    IsSmoothOpenSet (negParaboloid e) := by
  rw [negParaboloid_eq_posParaboloid_neg]
  exact isSmoothOpenSet_posParaboloid (by rwa [norm_neg])

/-- Joint non-vacuity witness for the geometric hypotheses of `uniqueness_quasilocal`: in every
nontrivial finite-dimensional real inner product space `E`, `Ω = ball 0 1`, `W₁ = posParaboloid e`,
and `W₂ = negParaboloid e` (`‖e‖ = 1`) are smooth open sets with `Ω` bounded, `W₁, W₂` unbounded
and contained in `exterior Ω`, satisfying `max (infDist x₁ Ω) (infDist x₂ Ω) ≤ dist x₁ x₂` for all
`x₁ ∈ W₁, x₂ ∈ W₂`. -/
theorem paraboloids_satisfy_quasilocal_geometry {e : E} (he : ‖e‖ = 1) :
    let Ω : Set E := ball (0 : E) 1
    let W₁ : Set E := posParaboloid e
    let W₂ : Set E := negParaboloid e
    IsSmoothOpenSet Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    IsSmoothOpenSet W₁ ∧ ¬ Bornology.IsBounded W₁ ∧ W₁ ⊆ exterior Ω ∧
    IsSmoothOpenSet W₂ ∧ ¬ Bornology.IsBounded W₂ ∧ W₂ ⊆ exterior Ω ∧
    ∀ x₁ ∈ W₁, ∀ x₂ ∈ W₂, max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) ≤ dist x₁ x₂ :=
  ⟨isSmoothOpenSet_ball 0 zero_lt_one, isBounded_ball, ⟨0, mem_ball_self zero_lt_one⟩,
    isSmoothOpenSet_posParaboloid he, not_isBounded_posParaboloid he,
    posParaboloid_subset_exterior_ball he,
    isSmoothOpenSet_negParaboloid he, not_isBounded_negParaboloid he,
    negParaboloid_subset_exterior_ball he,
    fun _ hx₁ _ hx₂ ↦ ge_max_infDist_of_subset_polarCone (mem_ball_self zero_lt_one)
      (negParaboloid_subset_polarCone_posParaboloid he) hx₁ hx₂⟩

end SmoothParaboloids

end PolarConeAndGeometry

/-! ### Part 4: Schwartz Kernel Uniqueness -/

section SchwartzKernelUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Canonical global Schwartz kernel `K_T : 𝓓'(Ω ×ˢ Ω, ℝ)` of a bounded operator
`T : tildeSubmodule E s Ω →L[ℝ] DomainNegFracSobolev E s Ω` (`0 ≤ s`, `Ω : Opens E`), constructed
via `Distribution.schwartzKernelOfNormedBilin`. -/
def opSchwartzKernel {s : ℝ} (hs : 0 ≤ s) (Ω : Opens E)
    (T : tildeSubmodule E s Ω →L[ℝ] DomainNegFracSobolev E s Ω) :
    𝓓'(Ω ×ˢ Ω, ℝ) :=
  Distribution.schwartzKernelOfNormedBilin (testToTildeCLM E s hs Ω) (testToTildeCLM E s hs Ω) T

/-- Definitional formula for `opSchwartzKernel`. -/
theorem opSchwartzKernel_def {s : ℝ} (hs : 0 ≤ s) (Ω : Opens E)
    (T : tildeSubmodule E s Ω →L[ℝ] DomainNegFracSobolev E s Ω) :
    opSchwartzKernel hs Ω T =
      Distribution.schwartzKernelOfNormedBilin
        (testToTildeCLM E s hs Ω) (testToTildeCLM E s hs Ω) T := by rfl

/-- Defining pairing identity of `opSchwartzKernel` on separable test functions `prodMul φ ψ`. -/
@[simp, grind =]
theorem opSchwartzKernel_apply_prodMul {s : ℝ} (hs : 0 ≤ s) (Ω : Opens E)
    (T : tildeSubmodule E s Ω →L[ℝ] DomainNegFracSobolev E s Ω)
    (φ ψ : 𝓓(Ω, ℝ)) :
    opSchwartzKernel hs Ω T (TestFunction.prodMul φ ψ) =
      T (testToTildeCLM E s hs Ω φ) (testToTildeCLM E s hs Ω ψ) :=
  Distribution.schwartzKernelOfNormedBilin_apply_prodMul _ _ T φ ψ

/-- Two operators in `B(H̃^s(Ω), H^{-s}(Ω))` have equal Schwartz kernels if and only if they are
equal as operators. -/
theorem opSchwartzKernel_eq_iff {s : ℝ} (hs : 0 ≤ s) (Ω : Opens E)
    {T₁ T₂ : tildeSubmodule E s Ω →L[ℝ] DomainNegFracSobolev E s Ω} :
    opSchwartzKernel hs Ω T₁ = opSchwartzKernel hs Ω T₂ ↔ T₁ = T₂ := by
  refine ⟨fun hK ↦ ?_, fun h ↦ by rw [h]⟩
  have hdense := denseRange_testToTildeCLM (E := E) s hs Ω
  have htest : ∀ φ : 𝓓(Ω, ℝ),
      T₁ (testToTildeCLM E s hs Ω φ) = T₂ (testToTildeCLM E s hs Ω φ) := fun φ ↦ by
    refine ContinuousLinearMap.ext fun w ↦
      congrFun (hdense.equalizer (T₁ (testToTildeCLM E s hs Ω φ)).continuous
        (T₂ (testToTildeCLM E s hs Ω φ)).continuous (funext fun ψ ↦ ?_)) w
    have hev := congrArg (fun D : 𝓓'(Ω ×ˢ Ω, ℝ) ↦ D (TestFunction.prodMul φ ψ)) hK
    rwa [opSchwartzKernel_apply_prodMul, opSchwartzKernel_apply_prodMul] at hev
  exact ContinuousLinearMap.ext fun u ↦
    congrFun (hdense.equalizer T₁.continuous T₂.continuous (funext htest)) u

/-- Characterization of when `opSchwartzKernel hs Ω T` is represented by a `LocallyIntegrableOn`
function `k : E × E → ℝ` via the iterated integral formula
`T φ ψ = ∫ x, ∫ y, k (x, y) * φ x * ψ y`. -/
theorem opSchwartzKernel_eq_ofFun_iff {s : ℝ} (hs : 0 ≤ s) (Ω : Opens E)
    (T : tildeSubmodule E s Ω →L[ℝ] DomainNegFracSobolev E s Ω)
    {k : E × E → ℝ} (hk : LocallyIntegrableOn k ((Ω : Set E) ×ˢ (Ω : Set E)) volume) :
    opSchwartzKernel hs Ω T = Distribution.ofFun (Ω ×ˢ Ω) k volume ⊤ ↔
      ∀ φ ψ : 𝓓(Ω, ℝ),
        T (testToTildeCLM E s hs Ω φ) (testToTildeCLM E s hs Ω ψ) =
          ∫ x : E, ∫ y : E, k (x, y) * φ x * ψ y := by
  constructor
  · intro hK φ ψ
    have hev := congrArg (fun D : 𝓓'(Ω ×ˢ Ω, ℝ) ↦ D (TestFunction.prodMul φ ψ)) hK
    rw [opSchwartzKernel_apply_prodMul, Distribution.ofFun_apply_prodMul_iterated hk] at hev
    exact hev
  · intro hint
    refine Distribution.eq_of_forall_prodMul fun φ ψ ↦ ?_
    rw [opSchwartzKernel_apply_prodMul, Distribution.ofFun_apply_prodMul_iterated hk]
    exact hint φ ψ

/-- **Schwartz kernel uniqueness for finite-propagation perturbations**: under the hypotheses of
`uniqueness_finite_propagation`, the distributional Schwartz kernels of `Ψ₁` and `Ψ₂` coincide in
`𝓓'(Ω ×ˢ Ω, ℝ)`. Proved strictly under standard Lean axioms. -/
theorem schwartzKernel_eq_of_finite_propagation [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W₁ W₂ : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW₁_open : IsOpen W₁) (hW₁_ne : W₁.Nonempty) (hW₁_ext : W₁ ⊆ exterior Ω)
    (hW₂_open : IsOpen W₂) (hW₂_ne : W₂.Nonempty) (hW₂_ext : W₂ ⊆ exterior Ω)
    {Ψ₁ Ψ₂ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ₁ : Ψ₁ ∈ B0Submodule E s) (hΨ₂ : Ψ₂ ∈ B0Submodule E s)
    (hΨ₁0 : ZeroNotDirichletEigenvalue Ω Ψ₁) (hΨ₂0 : ZeroNotDirichletEigenvalue Ω Ψ₂)
    (hfp₁ : HasFinitePropagation hs₀.le Ψ₁) (hfp₂ : HasFinitePropagation hs₀.le Ψ₂)
    (hsep₁ : ∀ x ∈ Ω, ∀ y ∈ W₁,
      max (propagation hs₀.le Ψ₁) (propagation hs₀.le Ψ₂) ≤ dist x y)
    (hsep₂ : ∀ x ∈ Ω, ∀ y ∈ W₂,
      max (propagation hs₀.le Ψ₁) (propagation hs₀.le Ψ₂) ≤ dist x y)
    (hsep₁₂ : ∀ x ∈ W₁, ∀ y ∈ W₂,
      max (propagation hs₀.le Ψ₁) (propagation hs₀.le Ψ₂) ≤ dist x y)
    (hDN : ∀ (f₁ f₂ : E → ℝ) (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hc₁ : HasCompactSupport f₁)
      (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂) (hc₂ : HasCompactSupport f₂),
      tsupport f₁ ⊆ W₁ → tsupport f₂ ⊆ W₂ →
        dnMap hs₀ hs₁ hΩ_bdd hΨ₁ hΨ₁0
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₁ hc₁))
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₂ hc₂)) =
        dnMap hs₀ hs₁ hΩ_bdd hΨ₂ hΨ₂0
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₁ hc₁))
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₂ hc₂))) :
    opSchwartzKernel hs₀.le ⟨Ω, hΩ_open⟩ (hsNegOpToDomainCLM E s Ω Ψ₁) =
      opSchwartzKernel hs₀.le ⟨Ω, hΩ_open⟩ (hsNegOpToDomainCLM E s Ω Ψ₂) :=
  congrArg (opSchwartzKernel hs₀.le ⟨Ω, hΩ_open⟩)
    (uniqueness_finite_propagation hs₀ hs₁ hΩ_open hΩ_bdd hW₁_open hW₁_ne hW₁_ext
      hW₂_open hW₂_ne hW₂_ext hΨ₁ hΨ₂ hΨ₁0 hΨ₂0 hfp₁ hfp₂ hsep₁ hsep₂ hsep₁₂ hDN)

/-- **Schwartz kernel uniqueness for quasilocal perturbations**: under the hypotheses of
`uniqueness_quasilocal`, the distributional Schwartz kernels of `Ψ₁` and `Ψ₂` coincide in
`𝓓'(Ω ×ˢ Ω, ℝ)`. -/
theorem schwartzKernel_eq_of_quasilocal [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W₁ W₂ : Set E} (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW₁_open : IsOpen W₁) (hW₁_unbdd : ¬ Bornology.IsBounded W₁)
    (hW₂_open : IsOpen W₂) (hW₂_unbdd : ¬ Bornology.IsBounded W₂)
    (hgeom : ∀ x₁ ∈ W₁, ∀ x₂ ∈ W₂,
      max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) ≤ dist x₁ x₂)
    {Ψ₁ Ψ₂ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {μ : ℝ → ℝ}
    (hΨ₁0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ₁))
    (hΨ₂0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ₂))
    (hΨ₁q : IsL2Quasilocal Ψ₁ μ) (hΨ₂q : IsL2Quasilocal Ψ₂ μ)
    (hdec₁ : SatisfiesDecayCondition E s Ω W₁ (max ‖Ψ₁‖ ‖Ψ₂‖) μ)
    (hdec₂ : SatisfiesDecayCondition E s Ω W₂ (max ‖Ψ₁‖ ‖Ψ₂‖) μ)
    (hDN : ∀ (f₁ f₂ : E → ℝ) (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hc₁ : HasCompactSupport f₁)
      (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂) (hc₂ : HasCompactSupport f₂),
      tsupport f₁ ⊆ W₁ → tsupport f₂ ⊆ W₂ →
        dnMap hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ₁) hΨ₁0
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₁ hc₁))
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₂ hc₂)) =
        dnMap hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ₂) hΨ₂0
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₁ hc₁))
          (exteriorTraceCLM E s Ω (ofCompactSupport hf₂ hc₂))) :
    opSchwartzKernel hs₀.le ⟨Ω, hΩ_smooth.isOpen⟩
        (hsNegOpToDomainCLM E s Ω (l2OpToHsNegCLM E s Ψ₁)) =
      opSchwartzKernel hs₀.le ⟨Ω, hΩ_smooth.isOpen⟩
        (hsNegOpToDomainCLM E s Ω (l2OpToHsNegCLM E s Ψ₂)) :=
  congrArg (opSchwartzKernel hs₀.le ⟨Ω, hΩ_smooth.isOpen⟩)
    (uniqueness_quasilocal hs₀ hs₁ hΩ_smooth hΩ_bdd hW₁_open hW₁_unbdd hW₂_open hW₂_unbdd
      hgeom hΨ₁0 hΨ₂0 hΨ₁q hΨ₂q hdec₁ hdec₂ hDN)

/-- **Regular `LocallyIntegrableOn` kernel uniqueness**: if two operators in
`B(H̃^s(Ω), H^{-s}(Ω))` have equal Schwartz kernels represented by locally integrable functions
`k₁, k₂`, then `k₁` and `k₂` coincide almost everywhere on `(Ω : Set E) ×ˢ (Ω : Set E)`. -/
theorem ae_eq_of_opSchwartzKernel_eq {s : ℝ} (hs : 0 ≤ s) (Ω : Opens E)
    {T₁ T₂ : tildeSubmodule E s Ω →L[ℝ] DomainNegFracSobolev E s Ω}
    {k₁ k₂ : E × E → ℝ}
    (hk₁ : LocallyIntegrableOn k₁ ((Ω : Set E) ×ˢ (Ω : Set E)) volume)
    (hk₂ : LocallyIntegrableOn k₂ ((Ω : Set E) ×ˢ (Ω : Set E)) volume)
    (hK₁ : opSchwartzKernel hs Ω T₁ = Distribution.ofFun (Ω ×ˢ Ω) k₁ volume ⊤)
    (hK₂ : opSchwartzKernel hs Ω T₂ = Distribution.ofFun (Ω ×ˢ Ω) k₂ volume ⊤)
    (hT : opSchwartzKernel hs Ω T₁ = opSchwartzKernel hs Ω T₂) :
    k₁ =ᵐ[volume.restrict ((Ω : Set E) ×ˢ (Ω : Set E))] k₂ :=
  Distribution.ae_eq_of_ofFun_eq hk₁ hk₂ (hK₁.symm.trans (hT.trans hK₂))

/-- **Continuous kernel pointwise uniqueness**: if two operators in `B(H̃^s(Ω), H^{-s}(Ω))` have
equal Schwartz kernels represented by locally integrable functions `k₁, k₂` that are continuous on
`(Ω : Set E) ×ˢ (Ω : Set E)`, then `k₁` and `k₂` coincide pointwise on
`(Ω : Set E) ×ˢ (Ω : Set E)`. -/
theorem eqOn_of_opSchwartzKernel_eq {s : ℝ} (hs : 0 ≤ s) (Ω : Opens E)
    {T₁ T₂ : tildeSubmodule E s Ω →L[ℝ] DomainNegFracSobolev E s Ω}
    {k₁ k₂ : E × E → ℝ}
    (hk₁ : LocallyIntegrableOn k₁ ((Ω : Set E) ×ˢ (Ω : Set E)) volume)
    (hk₂ : LocallyIntegrableOn k₂ ((Ω : Set E) ×ˢ (Ω : Set E)) volume)
    (hc₁ : ContinuousOn k₁ ((Ω : Set E) ×ˢ (Ω : Set E)))
    (hc₂ : ContinuousOn k₂ ((Ω : Set E) ×ˢ (Ω : Set E)))
    (hK₁ : opSchwartzKernel hs Ω T₁ = Distribution.ofFun (Ω ×ˢ Ω) k₁ volume ⊤)
    (hK₂ : opSchwartzKernel hs Ω T₂ = Distribution.ofFun (Ω ×ˢ Ω) k₂ volume ⊤)
    (hT : opSchwartzKernel hs Ω T₁ = opSchwartzKernel hs Ω T₂) :
    Set.EqOn k₁ k₂ ((Ω : Set E) ×ˢ (Ω : Set E)) :=
  Distribution.eqOn_of_ofFun_eq hk₁ hk₂ hc₁ hc₂ (hK₁.symm.trans (hT.trans hK₂))

end SchwartzKernelUniqueness

end Papers.arxiv_2110_11063
