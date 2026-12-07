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

public import Papers.arxiv_2110_08099.AgentDynamics
public import Papers.arxiv_2110_08099.FlowJacobianTools
public import Papers.arxiv_2110_08099.ThreeAgentDiscontinuity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Local Well-Posedness and Smoothness for the $N$-Agent Dynamics

This module formalizes Lemma 3.1 (``) of Benedetto–Caglioti–Rossi
(arXiv:2110.08099v2), establishing local existence, uniqueness, Lipschitz regularity, and smooth
exponential flow structure for the microscopic topological Cucker–Smale $N$-agent system on
$\mathcal{R} \cup \mathcal{S}_r^*$.

## Main declarations

* `isOpen_regularAgentState`
* `isOpen_regularOrIsoRankRegularExt`
* `exists_unique_local_agentTrajectory`
* `exists_smooth_localFlow_of_isRegularAgentState`

## Source correspondence

* Section 3 (``):
  `Papers.arxiv_2110_08099.exists_unique_local_agentTrajectory`,
  `Papers.arxiv_2110_08099.exists_smooth_localFlow_of_isRegularAgentState`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_08099

section LocalExistenceAndUniqueness

private abbrev AgentPos (N d : ℕ) := Fin N → EuclideanSpace ℝ (Fin d)
private abbrev AgentState (N d : ℕ) := AgentPos N d × AgentPos N d

/-- The regular locus $\mathcal{R}$ is an open subset of the $N$-agent phase space. -/
theorem isOpen_regularAgentState {N d : ℕ} :
    IsOpen {p : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) |
      isRegularAgentState p.1 p.2} := by
  have hpos (m : Fin N) : Continuous (fun p : AgentState N d ↦ p.1 m) :=
    (continuous_apply (A := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) m).comp continuous_fst
  have heq : {p : AgentState N d | isRegularAgentState p.1 p.2} =
      ⋂ (i : Fin N) (j : Fin N) (k : Fin N) (_ : i ≠ j) (_ : i ≠ k) (_ : j ≠ k),
        (fun p : AgentState N d ↦ dist (p.1 i) (p.1 k) - dist (p.1 j) (p.1 k)) ⁻¹'
          {x : ℝ | x ≠ 0} := by
    ext p; simp [isRegularAgentState_iff, sub_ne_zero]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦ ?_
  exact isOpen_ne.preimage (((hpos i).dist (hpos k)).sub ((hpos j).dist (hpos k)))

/-- The union $\mathcal{R} \cup \mathcal{S}_r^*$ is an open subset of the $N$-agent phase space
(equivalently, $\mathcal{S} \setminus \mathcal{S}_r^*$ is closed). -/
theorem isOpen_regularOrIsoRankRegularExt {N d : ℕ} :
    IsOpen {p : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) |
      isRegularAgentState p.1 p.2 ∨ isIsoRankRegularStateExt p.1 p.2} := by
  have hpos (m : Fin N) : Continuous (fun p : AgentState N d ↦ p.1 m) :=
    (continuous_apply (A := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) m).comp continuous_fst
  have hvel (m : Fin N) : Continuous (fun p : AgentState N d ↦ p.2 m) :=
    (continuous_apply (A := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) m).comp continuous_snd
  have heq : {p : AgentState N d |
      isRegularAgentState p.1 p.2 ∨ isIsoRankRegularStateExt p.1 p.2} =
      ⋂ (i : Fin N) (j : Fin N) (k : Fin N) (_ : i ≠ j) (_ : i ≠ k) (_ : j ≠ k),
        ({p : AgentState N d | dist (p.1 i) (p.1 k) ≠ dist (p.1 j) (p.1 k)} ∪
          ({p : AgentState N d | p.1 i ≠ p.1 k} ∩ {p : AgentState N d | p.1 j ≠ p.1 k} ∩
            {p : AgentState N d |
              inner ℝ (p.2 i - p.2 k) ((dist (p.1 i) (p.1 k))⁻¹ • (p.1 i - p.1 k)) ≠
                inner ℝ (p.2 j - p.2 k) ((dist (p.1 j) (p.1 k))⁻¹ • (p.1 j - p.1 k))})) := by
    ext p
    simp only [mem_ofPred_eq, isRegularAgentState_iff, isIsoRankRegularStateExt_iff,
      isIsoRankState_iff, mem_iInter, mem_union, mem_inter_iff]
    constructor
    · rintro (hreg | ⟨_, hsr⟩) i j k hij hik hjk
      · exact Or.inl (hreg i j k hij hik hjk)
      · by_cases hd : dist (p.1 i) (p.1 k) = dist (p.1 j) (p.1 k)
        · obtain ⟨hik', hjk', hv⟩ := hsr i j k hij hik hjk hd
          exact Or.inr ⟨⟨hik', hjk'⟩, hv⟩
        · exact Or.inl hd
    · intro h
      by_cases hreg : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
          dist (p.1 i) (p.1 k) ≠ dist (p.1 j) (p.1 k)
      · exact Or.inl hreg
      · right
        push Not at hreg
        obtain ⟨i₀, j₀, k₀, hij₀, hik₀, hjk₀, hd₀⟩ := hreg
        refine ⟨⟨i₀, j₀, k₀, hij₀, hik₀, hjk₀, hd₀⟩, fun i j k hij hik hjk hd ↦ ?_⟩
        rcases h i j k hij hik hjk with hne | ⟨⟨hik', hjk'⟩, hv⟩
        · exact absurd hd hne
        · exact ⟨hik', hjk', hv⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦ IsOpen.union ?_ ?_
  · have hdist_eq : {p : AgentState N d | dist (p.1 i) (p.1 k) ≠ dist (p.1 j) (p.1 k)} =
        (fun p : AgentState N d ↦ dist (p.1 i) (p.1 k) - dist (p.1 j) (p.1 k)) ⁻¹'
          {x : ℝ | x ≠ 0} := by
      ext p; simp [sub_ne_zero]
    rw [hdist_eq]
    exact isOpen_ne.preimage (((hpos i).dist (hpos k)).sub ((hpos j).dist (hpos k)))
  · let U : Set (AgentState N d) :=
      {p | p.1 i ≠ p.1 k} ∩ {p | p.1 j ≠ p.1 k}
    have hU_eq : U =
        ((fun p : AgentState N d ↦ p.1 i - p.1 k) ⁻¹' {v | v ≠ 0}) ∩
          ((fun p : AgentState N d ↦ p.1 j - p.1 k) ⁻¹' {v | v ≠ 0}) := by
      ext p; simp [U, sub_ne_zero]
    have hU_open : IsOpen U := by
      rw [hU_eq]
      exact (isOpen_ne.preimage ((hpos i).sub (hpos k))).inter
        (isOpen_ne.preimage ((hpos j).sub (hpos k)))
    let f : AgentState N d → ℝ := fun p ↦
      inner ℝ (p.2 i - p.2 k) ((dist (p.1 i) (p.1 k))⁻¹ • (p.1 i - p.1 k)) -
        inner ℝ (p.2 j - p.2 k) ((dist (p.1 j) (p.1 k))⁻¹ • (p.1 j - p.1 k))
    have hf_cont : ContinuousOn f U := by
      have h1 : ContinuousOn (fun p : AgentState N d ↦
          inner ℝ (p.2 i - p.2 k) ((dist (p.1 i) (p.1 k))⁻¹ • (p.1 i - p.1 k))) U := by
        refine ContinuousOn.inner ((hvel i).sub (hvel k)).continuousOn ?_
        refine ContinuousOn.smul
          (ContinuousOn.inv₀ ((hpos i).dist (hpos k)).continuousOn
            fun p (hp : p.1 i ≠ p.1 k ∧ p.1 j ≠ p.1 k) ↦ dist_ne_zero.mpr hp.1)
          ((hpos i).sub (hpos k)).continuousOn
      have h2 : ContinuousOn (fun p : AgentState N d ↦
          inner ℝ (p.2 j - p.2 k) ((dist (p.1 j) (p.1 k))⁻¹ • (p.1 j - p.1 k))) U := by
        refine ContinuousOn.inner ((hvel j).sub (hvel k)).continuousOn ?_
        refine ContinuousOn.smul
          (ContinuousOn.inv₀ ((hpos j).dist (hpos k)).continuousOn
            fun p (hp : p.1 i ≠ p.1 k ∧ p.1 j ≠ p.1 k) ↦ dist_ne_zero.mpr hp.2)
          ((hpos j).sub (hpos k)).continuousOn
      exact h1.sub h2
    have heqU : U ∩ {p : AgentState N d |
        inner ℝ (p.2 i - p.2 k) ((dist (p.1 i) (p.1 k))⁻¹ • (p.1 i - p.1 k)) ≠
          inner ℝ (p.2 j - p.2 k) ((dist (p.1 j) (p.1 k))⁻¹ • (p.1 j - p.1 k))} =
        U ∩ f ⁻¹' {x : ℝ | x ≠ 0} := by
      ext p; simp [U, f, sub_ne_zero]
    rw [heqU]
    exact hf_cont.isOpen_inter_preimage hU_open isOpen_ne

private lemma hasDerivAt_dist_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : ℝ → E} {x' y' : E} {t : ℝ}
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

private lemma local_sign_resolution {N d : ℕ} (K : ℝ → ℝ)
    {X₀ V₀ : AgentPos N d}
    (h0 : isRegularAgentState X₀ V₀ ∨ isIsoRankRegularStateExt X₀ V₀)
    {X V : ℝ → AgentPos N d} (hX0 : X 0 = X₀) (_hV0 : V 0 = V₀)
    (hX_cont : ContinuousAt X 0) (hX_deriv : ∀ i, HasDerivAt (fun s ↦ X s i) (V₀ i) 0) :
    ∃ δ > 0,
      (∀ t ∈ Ioo 0 δ, isRegularAgentState (X t) (V t) ∧
        (∀ k j, j ≠ k → resolvedWeightMatrix K (X t) (V t) 1 k j =
          resolvedWeightMatrix K X₀ V₀ 1 k j) ∧
        (∀ k j, j ≠ k → resolvedWeightMatrix K (X t) (V t) (-1) k j =
          resolvedWeightMatrix K X₀ V₀ 1 k j)) ∧
      (∀ t ∈ Ioo (-δ) 0, isRegularAgentState (X t) (V t) ∧
        (∀ k j, j ≠ k → resolvedWeightMatrix K (X t) (V t) 1 k j =
          resolvedWeightMatrix K X₀ V₀ (-1) k j) ∧
        (∀ k j, j ≠ k → resolvedWeightMatrix K (X t) (V t) (-1) k j =
          resolvedWeightMatrix K X₀ V₀ (-1) k j)) := by
  have htriple : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      ∀ᶠ t in 𝓝 (0 : ℝ),
        (0 < t → (dist (X t i) (X t k) < dist (X t j) (X t k) ↔
          (dist (X₀ i) (X₀ k) < dist (X₀ j) (X₀ k) ∨
            (dist (X₀ i) (X₀ k) = dist (X₀ j) (X₀ k) ∧
              inner ℝ (V₀ i - V₀ k) ((dist (X₀ i) (X₀ k))⁻¹ • (X₀ i - X₀ k)) ≤
                inner ℝ (V₀ j - V₀ k) ((dist (X₀ j) (X₀ k))⁻¹ • (X₀ j - X₀ k)))))) ∧
        (t < 0 → (dist (X t i) (X t k) < dist (X t j) (X t k) ↔
          (dist (X₀ i) (X₀ k) < dist (X₀ j) (X₀ k) ∨
            (dist (X₀ i) (X₀ k) = dist (X₀ j) (X₀ k) ∧
              (-1 : ℝ) * inner ℝ (V₀ i - V₀ k) ((dist (X₀ i) (X₀ k))⁻¹ • (X₀ i - X₀ k)) ≤
                (-1 : ℝ) * inner ℝ (V₀ j - V₀ k) ((dist (X₀ j) (X₀ k))⁻¹ • (X₀ j - X₀ k)))))) ∧
        (t ≠ 0 → dist (X t i) (X t k) ≠ dist (X t j) (X t k)) := by
    intro i j k hij hik hjk
    have hcont_d1 : ContinuousAt (fun s ↦ dist (X s i) (X s k)) 0 :=
      (continuousAt_pi.mp hX_cont i).dist (continuousAt_pi.mp hX_cont k)
    have hcont_d2 : ContinuousAt (fun s ↦ dist (X s j) (X s k)) 0 :=
      (continuousAt_pi.mp hX_cont j).dist (continuousAt_pi.mp hX_cont k)
    rcases lt_trichotomy (dist (X₀ i) (X₀ k)) (dist (X₀ j) (X₀ k)) with hlt | heq | hgt
    · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), dist (X t i) (X t k) < dist (X t j) (X t k) :=
        hcont_d1.tendsto.eventually_lt hcont_d2.tendsto (by simpa [hX0] using hlt)
      refine hev.mono fun t ht ↦ ?_
      refine ⟨fun _ ↦ ⟨fun _ ↦ Or.inl hlt, fun _ ↦ ht⟩,
        fun _ ↦ ⟨fun _ ↦ Or.inl hlt, fun _ ↦ ht⟩, fun _ ↦ ht.ne⟩
    · have hsr : X₀ i ≠ X₀ k ∧ X₀ j ≠ X₀ k ∧
          inner ℝ (V₀ i - V₀ k) ((dist (X₀ i) (X₀ k))⁻¹ • (X₀ i - X₀ k)) ≠
            inner ℝ (V₀ j - V₀ k) ((dist (X₀ j) (X₀ k))⁻¹ • (X₀ j - X₀ k)) := by
        rcases h0 with hreg | ⟨_, hsr⟩
        · exact absurd heq (hreg i j k hij hik hjk)
        · exact hsr i j k hij hik hjk heq
      let g : ℝ → ℝ := fun s ↦ dist (X s i) (X s k) - dist (X s j) (X s k)
      let g' : ℝ := inner ℝ (V₀ i - V₀ k) ((dist (X₀ i) (X₀ k))⁻¹ • (X₀ i - X₀ k)) -
        inner ℝ (V₀ j - V₀ k) ((dist (X₀ j) (X₀ k))⁻¹ • (X₀ j - X₀ k))
      have hg0 : g 0 = 0 := by simp [g, hX0, heq]
      have hg_deriv : HasDerivAt g g' 0 := by
        have hd1 := hasDerivAt_dist_of_ne (hX_deriv i) (hX_deriv k) (by simpa [hX0] using hsr.1)
        have hd2 := hasDerivAt_dist_of_ne (hX_deriv j) (hX_deriv k) (by simpa [hX0] using hsr.2.1)
        simpa [g, g', hX0] using hd1.fun_sub hd2
      have hg'_ne : g' ≠ 0 := sub_ne_zero.mpr hsr.2.2
      rw [hasDerivAt_iff_tendsto_slope_zero] at hg_deriv
      rcases lt_or_gt_of_ne hg'_ne with hg'_neg | hg'_pos
      · have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • g t < 0 :=
          (Metric.tendsto_nhds.mp hg_deriv (-g') (neg_pos.mpr hg'_neg)).mono fun t ht ↦ by
            rw [Real.dist_eq, abs_lt] at ht
            simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht ⊢
            linarith
        rw [eventually_nhdsWithin_iff] at hev
        refine hev.mono fun t ht ↦ ?_
        have hgt_neg (ht0 : t < 0) : dist (X t j) (X t k) < dist (X t i) (X t k) := by
          have h1 : t⁻¹ * g t < 0 := by simpa [smul_eq_mul] using ht ht0.ne
          have h2 : 0 < g t := by
            have := mul_lt_mul_of_neg_left h1 ht0
            rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht0.ne, one_mul] at this
            exact this
          linarith [show g t = dist (X t i) (X t k) - dist (X t j) (X t k) from rfl]
        have hgt_pos (ht0 : 0 < t) : dist (X t i) (X t k) < dist (X t j) (X t k) := by
          have h1 : t⁻¹ * g t < 0 := by simpa [smul_eq_mul] using ht ht0.ne'
          have h2 : g t < 0 := by
            have := mul_lt_mul_of_pos_left h1 ht0
            rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at this
            exact this
          linarith [show g t = dist (X t i) (X t k) - dist (X t j) (X t k) from rfl]
        refine ⟨fun ht0 ↦ ⟨fun _ ↦ Or.inr ⟨heq, le_of_lt (sub_neg.mp hg'_neg)⟩,
          fun _ ↦ hgt_pos ht0⟩,
          fun ht0 ↦ ⟨fun hlt_t ↦ absurd (hgt_neg ht0) (not_lt_of_gt hlt_t), ?_⟩,
          fun ht0 ↦ ?_⟩
        · rintro (hlt0 | ⟨_, hle0⟩)
          · exact absurd heq hlt0.ne
          · linarith [show g' < 0 from hg'_neg]
        · rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
          · exact (hgt_neg ht_neg).ne'
          · exact (hgt_pos ht_pos).ne
      · have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ • g t :=
          (Metric.tendsto_nhds.mp hg_deriv g' hg'_pos).mono fun t ht ↦ by
            rw [Real.dist_eq, abs_lt] at ht
            simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht ⊢
            linarith
        rw [eventually_nhdsWithin_iff] at hev
        refine hev.mono fun t ht ↦ ?_
        have hgt_pos (ht0 : 0 < t) : dist (X t j) (X t k) < dist (X t i) (X t k) := by
          have h1 : 0 < t⁻¹ * g t := by simpa [smul_eq_mul] using ht ht0.ne'
          have h2 : 0 < g t := by
            have := mul_lt_mul_of_pos_left h1 ht0
            rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at this
            exact this
          linarith [show g t = dist (X t i) (X t k) - dist (X t j) (X t k) from rfl]
        have hgt_neg (ht0 : t < 0) : dist (X t i) (X t k) < dist (X t j) (X t k) := by
          have h1 : 0 < t⁻¹ * g t := by simpa [smul_eq_mul] using ht ht0.ne
          have h2 : g t < 0 := by
            have := mul_lt_mul_of_neg_left h1 ht0
            rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht0.ne, one_mul] at this
            exact this
          linarith [show g t = dist (X t i) (X t k) - dist (X t j) (X t k) from rfl]
        refine ⟨fun ht0 ↦ ⟨fun hlt_t ↦ absurd (hgt_pos ht0) (not_lt_of_gt hlt_t), ?_⟩,
          fun ht0 ↦ ⟨fun _ ↦ Or.inr ⟨heq, by linarith [show 0 < g' from hg'_pos]⟩,
            fun _ ↦ hgt_neg ht0⟩, fun ht0 ↦ ?_⟩
        · rintro (hlt0 | ⟨_, hle0⟩)
          · exact absurd heq hlt0.ne
          · linarith [show 0 < g' from hg'_pos]
        · rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
          · exact (hgt_neg ht_neg).ne
          · exact (hgt_pos ht_pos).ne'
    · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), dist (X t j) (X t k) < dist (X t i) (X t k) :=
        hcont_d2.tendsto.eventually_lt hcont_d1.tendsto (by simpa [hX0] using hgt)
      refine hev.mono fun t ht ↦ ?_
      refine ⟨fun _ ↦ ⟨fun hlt_t ↦ absurd ht (not_lt_of_gt hlt_t), ?_⟩,
        fun _ ↦ ⟨fun hlt_t ↦ absurd ht (not_lt_of_gt hlt_t), ?_⟩, fun _ ↦ ht.ne'⟩
      · rintro (hlt0 | ⟨heq0, _⟩) <;> linarith
      · rintro (hlt0 | ⟨heq0, _⟩) <;> linarith
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      (0 < t → (dist (X t i) (X t k) < dist (X t j) (X t k) ↔
        (dist (X₀ i) (X₀ k) < dist (X₀ j) (X₀ k) ∨
          (dist (X₀ i) (X₀ k) = dist (X₀ j) (X₀ k) ∧
            inner ℝ (V₀ i - V₀ k) ((dist (X₀ i) (X₀ k))⁻¹ • (X₀ i - X₀ k)) ≤
              inner ℝ (V₀ j - V₀ k) ((dist (X₀ j) (X₀ k))⁻¹ • (X₀ j - X₀ k)))))) ∧
      (t < 0 → (dist (X t i) (X t k) < dist (X t j) (X t k) ↔
        (dist (X₀ i) (X₀ k) < dist (X₀ j) (X₀ k) ∨
          (dist (X₀ i) (X₀ k) = dist (X₀ j) (X₀ k) ∧
            (-1 : ℝ) * inner ℝ (V₀ i - V₀ k) ((dist (X₀ i) (X₀ k))⁻¹ • (X₀ i - X₀ k)) ≤
              (-1 : ℝ) * inner ℝ (V₀ j - V₀ k) ((dist (X₀ j) (X₀ k))⁻¹ • (X₀ j - X₀ k)))))) ∧
      (t ≠ 0 → dist (X t i) (X t k) ≠ dist (X t j) (X t k)) := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    rw [eventually_all]; intro k
    rw [eventually_all]; intro hij
    rw [eventually_all]; intro hik
    rw [eventually_all]; intro hjk
    exact htriple i j k hij hik hjk
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hall
  have hrm_eq : ∀ t : ℝ, t ∈ Metric.ball 0 δ → t ≠ 0 →
      (0 < t → ∀ sgn k j, j ≠ k →
        resolvedRankMass (X t) (V t) sgn k j = resolvedRankMass X₀ V₀ 1 k j) ∧
      (t < 0 → ∀ sgn k j, j ≠ k →
        resolvedRankMass (X t) (V t) sgn k j = resolvedRankMass X₀ V₀ (-1) k j) := by
    intro t ht_ball ht0
    have ht_prop := hδ ht_ball
    have hreg_t : isRegularAgentState (X t) (V t) := fun i j k hij hik hjk ↦
      (ht_prop i j k hij hik hjk).2.2 ht0
    refine ⟨fun ht_pos sgn k j hjk ↦ ?_, fun ht_neg sgn k j hjk ↦ ?_⟩
    · rw [resolvedRankMass_def, resolvedRankMass_def]; congr 3; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul]
      by_cases hik : i = k
      · subst hik; simp; tauto
      · by_cases hij : i = j
        · subst hij; simp
        · have hne_t := hreg_t i j k hij hik hjk
          have iff_t := (ht_prop i j k hij hik hjk).1 ht_pos
          simp only [hik, hij, false_or]
          constructor
          · rintro (hlt | ⟨heq, _⟩)
            · exact iff_t.mp hlt
            · exact absurd heq hne_t
          · intro hr; exact Or.inl (iff_t.mpr hr)
    · rw [resolvedRankMass_def, resolvedRankMass_def]; congr 3; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hik : i = k
      · subst hik; simp; tauto
      · by_cases hij : i = j
        · subst hij; simp
        · have hne_t := hreg_t i j k hij hik hjk
          have iff_t := (ht_prop i j k hij hik hjk).2.1 ht_neg
          simp only [hik, hij, false_or]
          constructor
          · rintro (hlt | ⟨heq, _⟩)
            · exact iff_t.mp hlt
            · exact absurd heq hne_t
          · intro hr; exact Or.inl (iff_t.mpr hr)
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_ball : t ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
    refine ⟨fun i j k hij hik hjk ↦ (hδ ht_ball i j k hij hik hjk).2.2 ht.1.ne', ?_, ?_⟩
    · intro k j hjk
      simp [resolvedWeightMatrix_def, (hrm_eq t ht_ball ht.1.ne').1 ht.1 1 k j hjk]
    · intro k j hjk
      simp [resolvedWeightMatrix_def, (hrm_eq t ht_ball ht.1.ne').1 ht.1 (-1) k j hjk]
  · have ht_ball : t ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht.2]; linarith [ht.1]
    refine ⟨fun i j k hij hik hjk ↦ (hδ ht_ball i j k hij hik hjk).2.2 ht.2.ne, ?_, ?_⟩
    · intro k j hjk
      simp [resolvedWeightMatrix_def, (hrm_eq t ht_ball ht.2.ne).2 ht.2 1 k j hjk]
    · intro k j hjk
      simp [resolvedWeightMatrix_def, (hrm_eq t ht_ball ht.2.ne).2 ht.2 (-1) k j hjk]

private lemma exp_smul_eq_of_const_weights {N d : ℕ}
    {w : Fin N → Fin N → ℝ} {X V : ℝ → AgentPos N d} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hcont : ContinuousOn (fun t ↦ (X t, V t)) (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ (X s, V s)) (agentLinearFieldCLM w (X t, V t)) t) :
    ∀ t ∈ Icc a b,
      (X t, V t) = NormedSpace.exp ((t - t₀) • agentLinearFieldCLM w) (X t₀, V t₀) := by
  let A : AgentState N d →L[ℝ] AgentState N d := agentLinearFieldCLM w
  let Y : ℝ → AgentState N d := fun t ↦ NormedSpace.exp ((-(t - t₀)) • A) (X t, V t)
  have hY_cont : ContinuousOn Y (Icc a b) := by
    have hsmul : Continuous fun t : ℝ ↦ (-(t - t₀)) • A :=
      (((continuous_id : Continuous fun t : ℝ ↦ t).sub
        (continuous_const : Continuous fun _ : ℝ ↦ t₀)).neg.smul
        (continuous_const : Continuous fun _ : ℝ ↦ A))
    have hexp : Continuous fun A' : AgentState N d →L[ℝ] AgentState N d ↦ NormedSpace.exp A' :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ⊤)).continuous
    exact (hexp.comp hsmul).continuousOn.clm_apply hcont
  have hY_deriv : ∀ t ∈ Ioo a b, HasDerivAt Y 0 t := by
    intro t ht
    have h1 := hasStrictFDerivAt_exp_smul_apply A (-(t - t₀)) (X t, V t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (-(s - t₀), (X s, V s))) (-1, A (X t, V t)) t :=
      ((hasDerivAt_id t).sub_const t₀).neg.prodMk (hderiv t ht)
    refine (h1.hasFDerivAt.comp_hasDerivAt t h2).congr_deriv ?_
    change NormedSpace.exp ((-(t - t₀)) • A) (A (X t, V t) + (-1 : ℝ) • A (X t, V t)) = 0
    simp
  have hY_const : ∀ t ∈ Icc a b, Y t = Y t₀ := by
    have hlip := lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le (ht₀.1.trans ht₀.2) le_rfl
      hY_cont fun t ht ↦ ⟨0, (hY_deriv t ht).hasDerivWithinAt, by simp⟩
    intro t ht
    simpa using hlip.dist_le_mul t ht t₀ ht₀
  intro t ht
  have hYt := hY_const t ht
  dsimp only [Y] at hYt
  rw [sub_self, neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hYt
  calc (X t, V t) = NormedSpace.exp ((t - t₀) • A)
        (NormedSpace.exp ((-(t - t₀)) • A) (X t, V t)) := by
          rw [neg_smul, exp_apply_exp_neg_apply]
    _ = NormedSpace.exp ((t - t₀) • A) (X t₀, V t₀) := by rw [hYt]

private lemma hasDerivAt_exp_smul_fst {N d : ℕ} (A : AgentState N d →L[ℝ] AgentState N d)
    (z₀ : AgentState N d) (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) z₀).1 i)
      ((A (NormedSpace.exp (t • A) z₀)).1 i) t :=
  (hasDerivAt_pi.mp ((ContinuousLinearMap.fst ℝ (AgentPos N d)
    (AgentPos N d)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_apply A z₀ t))) i

private lemma hasDerivAt_exp_smul_snd {N d : ℕ} (A : AgentState N d →L[ℝ] AgentState N d)
    (z₀ : AgentState N d) (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) z₀).2 i)
      ((A (NormedSpace.exp (t • A) z₀)).2 i) t :=
  (hasDerivAt_pi.mp ((ContinuousLinearMap.snd ℝ (AgentPos N d)
    (AgentPos N d)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_apply A z₀ t))) i

private lemma exp_isAgentTrajectory_on_Ioo {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) (w : Fin N → Fin N → ℝ) (z₀ : AgentState N d) {a b : ℝ}
    (hw : ∀ t ∈ Ioo a b,
      let z := NormedSpace.exp (t • agentLinearFieldCLM w) z₀
      isRegularAgentState z.1 z.2 ∧ ∀ k j, j ≠ k → resolvedWeightMatrix K z.1 z.2 1 k j = w k j) :
    IsAgentTrajectory K (Ioo a b)
      (fun t ↦ (NormedSpace.exp (t • agentLinearFieldCLM w) z₀).1)
      (fun t ↦ (NormedSpace.exp (t • agentLinearFieldCLM w) z₀).2) := by
  let A : AgentState N d →L[ℝ] AgentState N d := agentLinearFieldCLM w
  let Φ : ℝ → AgentState N d := fun t ↦ NormedSpace.exp (t • A) z₀
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (A (Φ t)) t := hasDerivAt_exp_smul_apply A z₀
  have hΦ_cont : Continuous Φ := Differentiable.continuous fun t ↦ (hΦ_deriv t).differentiableAt
  rw [isAgentTrajectory_iff, interior_Ioo]
  refine ⟨fun i ↦ ⟨((continuous_apply i).comp (continuous_fst.comp hΦ_cont)).continuousOn,
      ((continuous_apply i).comp (continuous_snd.comp hΦ_cont)).continuousOn⟩,
    fun i t _ ↦ ?_,
    fun t ht ↦ Or.inl (hw t ht).1,
    fun i t ht ↦ ?_⟩
  · simpa [A, Φ] using hasDerivAt_exp_smul_fst A z₀ t i
  · obtain ⟨hreg_t, hw_eq⟩ := hw t ht
    have hd_vel := hasDerivAt_exp_smul_snd A z₀ t i
    have hfield (sgn : ℝ) : (A (Φ t)).2 i = resolvedAgentVelField K (Φ t).1 (Φ t).2 sgn i := by
      simp only [A, agentLinearFieldCLM_apply, resolvedAgentVelField_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp
      · have hrm : resolvedRankMass (Φ t).1 (Φ t).2 sgn i j =
            resolvedRankMass (Φ t).1 (Φ t).2 1 i j := by
          rw [resolvedRankMass_eq_rankMass_of_isRegularAgentState hreg_t sgn i j,
            resolvedRankMass_eq_rankMass_of_isRegularAgentState hreg_t 1 i j]
        have hw_ij : resolvedWeightMatrix K (Φ t).1 (Φ t).2 sgn i j = w i j := by
          change K (resolvedRankMass (Φ t).1 (Φ t).2 sgn i j) = w i j
          rw [hrm]
          exact hw_eq i j hji
        rw [hw_ij]
    exact ⟨(hd_vel.congr_deriv (hfield 1)).hasDerivWithinAt,
      (hd_vel.congr_deriv (hfield (-1))).hasDerivWithinAt⟩

private lemma hasDerivAt_vel_of_isAgentTrajectory_on_const_weights {N d : ℕ}
    {K : ℝ → ℝ} {I : Set ℝ} {X V : ℝ → AgentPos N d}
    (htraj : IsAgentTrajectory K I X V) {w : Fin N → Fin N → ℝ} {t : ℝ} (ht : t ∈ interior I)
    (hw1 : ∀ k j, j ≠ k → resolvedWeightMatrix K (X t) (V t) 1 k j = w k j)
    (hw2 : ∀ k j, j ≠ k → resolvedWeightMatrix K (X t) (V t) (-1) k j = w k j) :
    HasDerivAt (fun s ↦ (X s, V s)) (agentLinearFieldCLM w (X t, V t)) t := by
  have hX : HasDerivAt X (V t) t := hasDerivAt_pi.mpr fun i ↦ htraj.2.1 i t ht
  have hV : HasDerivAt V ((agentLinearFieldCLM w (X t, V t)).2) t := by
    rw [hasDerivAt_pi]
    intro i
    obtain ⟨hr, hl⟩ := htraj.2.2.2 i t ht
    have hval (sgn : ℝ) (hws : ∀ k j, j ≠ k → resolvedWeightMatrix K (X t) (V t) sgn k j = w k j) :
        resolvedAgentVelField K (X t) (V t) sgn i = (agentLinearFieldCLM w (X t, V t)).2 i := by
      simp only [resolvedAgentVelField_def, agentLinearFieldCLM_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp
      · rw [hws i j hji]
    rw [hval 1 hw1] at hr
    rw [hval (-1) hw2] at hl
    have hunion := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  exact hX.prodMk hV

private noncomputable def localPiecewiseFlow {N d : ℕ}
    (APos ANeg : AgentState N d →L[ℝ] AgentState N d)
    (z₀ : AgentState N d) (t : ℝ) : AgentState N d :=
  if 0 ≤ t then NormedSpace.exp (t • APos) z₀ else NormedSpace.exp (t • ANeg) z₀

private theorem localPiecewiseFlow_lipschitzOnWith {N d : ℕ}
    (APos ANeg : AgentState N d →L[ℝ] AgentState N d)
    (z₀ : AgentState N d) {τ : ℝ} (hτ_pos : 0 < τ)
    (hΦ_cont : Continuous (localPiecewiseFlow APos ANeg z₀)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (localPiecewiseFlow APos ANeg z₀) (Ioo (-τ) τ) := by
  let Φ := localPiecewiseFlow APos ANeg z₀
  have hΦ_eq_pos : ∀ t : ℝ, 0 ≤ t → Φ t = NormedSpace.exp (t • APos) z₀ :=
    fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hΦ_eq_neg : ∀ t : ℝ, t < 0 → Φ t = NormedSpace.exp (t • ANeg) z₀ :=
    fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)
  let CPos : ℝ := ‖APos‖ * (‖z₀‖ * Real.exp (τ * ‖APos‖))
  let CNeg : ℝ := ‖ANeg‖ * (‖z₀‖ * Real.exp (τ * ‖ANeg‖))
  have hCPos : 0 ≤ CPos :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
  have hCNeg : 0 ≤ CNeg :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
  have hlip_pos : LipschitzOnWith (Real.toNNReal CPos) Φ (Icc 0 τ) := by
    refine lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hτ_pos.le hCPos
      hΦ_cont.continuousOn fun t ht ↦ ?_
    have hd_t : HasDerivAt Φ (APos (Φ t)) t := by
      rw [hΦ_eq_pos t ht.1.le]
      exact (hasDerivAt_exp_smul_apply APos z₀ t).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds ht.1) fun s hs ↦ hΦ_eq_pos s hs.le)
    refine ⟨APos (Φ t), hd_t.hasDerivWithinAt, ?_⟩
    rw [hΦ_eq_pos t ht.1.le]
    have hexp_le : ‖NormedSpace.exp (t • APos)‖ ≤ Real.exp (τ * ‖APos‖) :=
      (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le APos t).trans
        (Real.exp_le_exp.mpr (by
          rw [Real.norm_eq_abs, abs_of_nonneg ht.1.le, mul_comm]
          exact mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)))
    calc ‖APos (NormedSpace.exp (t • APos) z₀)‖
        ≤ ‖APos‖ * ‖NormedSpace.exp (t • APos) z₀‖ := APos.le_opNorm _
      _ ≤ ‖APos‖ * (‖NormedSpace.exp (t • APos)‖ * ‖z₀‖) :=
          mul_le_mul_of_nonneg_left ((NormedSpace.exp (t • APos)).le_opNorm z₀) (norm_nonneg _)
      _ ≤ ‖APos‖ * (Real.exp (τ * ‖APos‖) * ‖z₀‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
            (norm_nonneg _)
      _ = CPos := by dsimp only [CPos]; ring
  have hlip_neg : LipschitzOnWith (Real.toNNReal CNeg) Φ (Icc (-τ) 0) := by
    refine lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le (neg_nonpos.mpr hτ_pos.le) hCNeg
      hΦ_cont.continuousOn fun t ht ↦ ?_
    have hd_t : HasDerivAt Φ (ANeg (Φ t)) t := by
      rw [hΦ_eq_neg t ht.2]
      exact (hasDerivAt_exp_smul_apply ANeg z₀ t).congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds ht.2) fun s hs ↦ hΦ_eq_neg s hs)
    refine ⟨ANeg (Φ t), hd_t.hasDerivWithinAt, ?_⟩
    rw [hΦ_eq_neg t ht.2]
    have hexp_le : ‖NormedSpace.exp (t • ANeg)‖ ≤ Real.exp (τ * ‖ANeg‖) :=
      (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le ANeg t).trans
        (Real.exp_le_exp.mpr (by
          rw [Real.norm_eq_abs, abs_of_neg ht.2, mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _)))
    calc ‖ANeg (NormedSpace.exp (t • ANeg) z₀)‖
        ≤ ‖ANeg‖ * ‖NormedSpace.exp (t • ANeg) z₀‖ := ANeg.le_opNorm _
      _ ≤ ‖ANeg‖ * (‖NormedSpace.exp (t • ANeg)‖ * ‖z₀‖) :=
          mul_le_mul_of_nonneg_left ((NormedSpace.exp (t • ANeg)).le_opNorm z₀) (norm_nonneg _)
      _ ≤ ‖ANeg‖ * (Real.exp (τ * ‖ANeg‖) * ‖z₀‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
            (norm_nonneg _)
      _ = CNeg := by dsimp only [CNeg]; ring
  let L : ℝ≥0 := max (Real.toNNReal CPos) (Real.toNNReal CNeg)
  refine ⟨L, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hL_pos : (Real.toNNReal CPos : ℝ) ≤ L := by exact_mod_cast le_max_left _ _
  have hL_neg : (Real.toNNReal CNeg : ℝ) ≤ L := by exact_mod_cast le_max_right _ _
  rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
  · exact (hlip_pos.dist_le_mul x ⟨hx0, hx.2.le⟩ y ⟨hy0, hy.2.le⟩).trans
      (mul_le_mul_of_nonneg_right hL_pos dist_nonneg)
  · calc dist (Φ x) (Φ y) ≤ dist (Φ x) (Φ 0) + dist (Φ 0) (Φ y) := dist_triangle _ _ _
      _ ≤ (Real.toNNReal CPos : ℝ) * dist x 0 + (Real.toNNReal CNeg : ℝ) * dist 0 y :=
          add_le_add (hlip_pos.dist_le_mul x ⟨hx0, hx.2.le⟩ 0 ⟨le_rfl, hτ_pos.le⟩)
            (hlip_neg.dist_le_mul 0 ⟨neg_nonpos.mpr hτ_pos.le, le_rfl⟩ y ⟨hy.1.le, hy0.le⟩)
      _ ≤ (L : ℝ) * dist x 0 + (L : ℝ) * dist 0 y :=
          add_le_add (mul_le_mul_of_nonneg_right hL_pos dist_nonneg)
            (mul_le_mul_of_nonneg_right hL_neg dist_nonneg)
      _ = (L : ℝ) * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg,
            abs_of_nonneg hx0, abs_of_nonneg (sub_nonneg.mpr (hy0.le.trans hx0)),
            abs_of_neg hy0]
          ring
  · calc dist (Φ x) (Φ y) ≤ dist (Φ x) (Φ 0) + dist (Φ 0) (Φ y) := dist_triangle _ _ _
      _ ≤ (Real.toNNReal CNeg : ℝ) * dist x 0 + (Real.toNNReal CPos : ℝ) * dist 0 y :=
          add_le_add
            (hlip_neg.dist_le_mul x ⟨hx.1.le, hx0.le⟩ 0 ⟨neg_nonpos.mpr hτ_pos.le, le_rfl⟩)
            (hlip_pos.dist_le_mul 0 ⟨le_rfl, hτ_pos.le⟩ y ⟨hy0, hy.2.le⟩)
      _ ≤ (L : ℝ) * dist x 0 + (L : ℝ) * dist 0 y :=
          add_le_add (mul_le_mul_of_nonneg_right hL_neg dist_nonneg)
            (mul_le_mul_of_nonneg_right hL_pos dist_nonneg)
      _ = (L : ℝ) * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg,
            abs_of_neg hx0, abs_of_nonneg hy0, abs_of_neg (sub_neg.mpr (hx0.trans_le hy0))]
          ring
  · exact (hlip_neg.dist_le_mul x ⟨hx.1.le, hx0.le⟩ y ⟨hy.1.le, hy0.le⟩).trans
      (mul_le_mul_of_nonneg_right hL_neg dist_nonneg)

private theorem agentTrajectory_agree_Ico_right {N d : ℕ}
    (K : ℝ → ℝ) {τ : ℝ} (hτ_pos : 0 < τ)
    {X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {Φ : ℝ → AgentState N d} (hΦ0 : Φ 0 = (X₀, V₀)) (hΦ_cont : Continuous Φ)
    (hΦ_traj : IsAgentTrajectory K (Ioo (-τ) τ) (fun t ↦ (Φ t).1) (fun t ↦ (Φ t).2))
    {X' V' : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj' : IsAgentTrajectory K (Ioo (-τ) τ) X' V')
    (hX'0 : X' 0 = X₀) (hV'0 : V' 0 = V₀) :
    ∀ t ∈ Ico 0 τ, (X' t, V' t) = Φ t := by
  have hcont' : ContinuousOn (fun t ↦ (X' t, V' t)) (Ioo (-τ) τ) :=
    (continuousOn_pi.mpr fun i ↦ (htraj'.1 i).1).prodMk
      (continuousOn_pi.mpr fun i ↦ (htraj'.1 i).2)
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t ∈ Ico 0 τ | (X' t, V' t) ≠ Φ t}
  obtain ⟨t₁, ht₁S⟩ := hnot
  let tStar : ℝ := sInf S
  have htStar_ge0 : 0 ≤ tStar := le_csInf ⟨t₁, ht₁S⟩ fun _ hs ↦ hs.1.1
  have htStar_le_t₁ : tStar ≤ t₁ := csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩ ht₁S
  have htStar_lt_τ : tStar < τ := lt_of_le_of_lt htStar_le_t₁ ht₁S.1.2
  have htStar_Ioo : tStar ∈ Ioo (-τ) τ := ⟨by linarith, htStar_lt_τ⟩
  have hnhds_tStar : Ioo (-τ) τ ∈ 𝓝 tStar := Ioo_mem_nhds htStar_Ioo.1 htStar_Ioo.2
  have heq_tStar : (X' tStar, V' tStar) = Φ tStar := by
    rcases eq_or_lt_of_le htStar_ge0 with h0_eq | htStar_pos
    · rw [← h0_eq, hX'0, hV'0]; exact hΦ0.symm
    · have hev : (fun s ↦ (X' s, V' s)) =ᶠ[𝓝[<] tStar] Φ := by
        filter_upwards [Ico_mem_nhdsLT htStar_pos] with s hs
        by_contra hne
        have hs_ge : tStar ≤ s :=
          csInf_le ⟨0, fun _ hv ↦ hv.1.1⟩ ⟨⟨hs.1, hs.2.trans htStar_lt_τ⟩, hne⟩
        linarith [hs.2]
      have hc1 : Tendsto (fun s ↦ (X' s, V' s)) (𝓝[<] tStar) (𝓝 (X' tStar, V' tStar)) :=
        (hcont'.continuousAt (x := tStar) hnhds_tStar).tendsto.mono_left nhdsWithin_le_nhds
      have hc2 : Tendsto Φ (𝓝[<] tStar) (𝓝 (Φ tStar)) :=
        hΦ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (hc1.congr' hev) hc2
  have hstateStar : isRegularAgentState (Φ tStar).1 (Φ tStar).2 ∨
      isIsoRankRegularStateExt (Φ tStar).1 (Φ tStar).2 :=
    hΦ_traj.2.2.1 tStar (by rw [interior_Ioo]; exact htStar_Ioo)
  have hshift_cont : ContinuousAt (fun s : ℝ ↦ tStar + s) 0 :=
    (continuous_const.add (continuous_id : Continuous fun s : ℝ ↦ s)).continuousAt
  have hshift_deriv : HasDerivAt (fun s : ℝ ↦ tStar + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add tStar
  have hc_shift' : ContinuousAt (fun s : ℝ ↦ (X' (tStar + s), V' (tStar + s))) 0 := by
    have hc0 : ContinuousAt (fun t ↦ (X' t, V' t)) (tStar + 0) := by
      simpa using hcont'.continuousAt (x := tStar) hnhds_tStar
    exact hc0.comp hshift_cont
  obtain ⟨δ₁, hδ₁_pos, hδ₁_reg, _⟩ := local_sign_resolution K hstateStar
    (X := fun s ↦ X' (tStar + s)) (V := fun s ↦ V' (tStar + s))
    (by simpa using congrArg Prod.fst heq_tStar) (by simpa using congrArg Prod.snd heq_tStar)
    (continuous_fst.continuousAt.comp hc_shift')
    (fun i ↦ by
      have hd0 : HasDerivAt (fun s ↦ X' s i) (V' tStar i) (tStar + 0) := by
        simpa using htraj'.2.1 i tStar (by rw [interior_Ioo]; exact htStar_Ioo)
      have hd : HasDerivAt (fun s ↦ X' (tStar + s) i) (V' tStar i) 0 := by
        simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (0 : ℝ) hd0 hshift_deriv
      rw [← show V' tStar i = (Φ tStar).2 i from
        congrArg (fun p : AgentState N d ↦ p.2 i) heq_tStar]
      exact hd)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_reg, _⟩ := local_sign_resolution K hstateStar
    (X := fun s ↦ (Φ (tStar + s)).1) (V := fun s ↦ (Φ (tStar + s)).2)
    (by simp) (by simp)
    (continuous_fst.continuousAt.comp (hΦ_cont.continuousAt.comp hshift_cont))
    (fun i ↦ by
      have hd0 : HasDerivAt (fun s ↦ (Φ s).1 i) ((Φ tStar).2 i) (tStar + 0) := by
        simpa using hΦ_traj.2.1 i tStar (by rw [interior_Ioo]; exact htStar_Ioo)
      simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (0 : ℝ) hd0 hshift_deriv)
  let δ : ℝ := min (min δ₁ δ₂) (τ - tStar)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (sub_pos.mpr htStar_lt_τ)
  have hδ_le1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le3 : δ ≤ τ - tStar := min_le_right _ _
  have hagree_right : ∀ s ∈ Ico tStar (tStar + δ), (X' s, V' s) = Φ s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt_s
    · exact heq_tStar
    · let wStar := resolvedWeightMatrix K (Φ tStar).1 (Φ tStar).2 1
      have hsub_s : Icc tStar s ⊆ Ioo (-τ) τ := fun u hu ↦
        ⟨lt_of_lt_of_le htStar_Ioo.1 hu.1, by linarith [hu.2, hs.2, hδ_le3]⟩
      have hsmul1 := exp_smul_eq_of_const_weights
        (w := wStar) (a := tStar) (b := s) (t₀ := tStar)
        ⟨le_rfl, hgt_s.le⟩ (hcont'.mono hsub_s)
        (fun u hu ↦ by
          have hu_shift : u - tStar ∈ Ioo 0 δ₁ :=
            ⟨sub_pos.mpr hu.1, by linarith [hu.2, hs.2, hδ_le1]⟩
          have hr := hδ₁_reg (u - tStar) hu_shift
          simp only [add_sub_cancel] at hr
          exact hasDerivAt_vel_of_isAgentTrajectory_on_const_weights htraj'
            (by rw [interior_Ioo]; exact hsub_s (Ioo_subset_Icc_self hu)) hr.2.1 hr.2.2)
        s ⟨hgt_s.le, le_rfl⟩
      have hsmul2 := exp_smul_eq_of_const_weights
        (w := wStar) (a := tStar) (b := s) (t₀ := tStar)
        ⟨le_rfl, hgt_s.le⟩ (hΦ_cont.continuousOn.mono hsub_s)
        (fun u hu ↦ by
          have hu_shift : u - tStar ∈ Ioo 0 δ₂ :=
            ⟨sub_pos.mpr hu.1, by linarith [hu.2, hs.2, hδ_le2]⟩
          have hr := hδ₂_reg (u - tStar) hu_shift
          simp only [add_sub_cancel] at hr
          exact hasDerivAt_vel_of_isAgentTrajectory_on_const_weights hΦ_traj
            (by rw [interior_Ioo]; exact hsub_s (Ioo_subset_Icc_self hu)) hr.2.1 hr.2.2)
        s ⟨hgt_s.le, le_rfl⟩
      calc (X' s, V' s)
          = NormedSpace.exp ((s - tStar) • agentLinearFieldCLM wStar) (X' tStar, V' tStar) :=
            hsmul1
        _ = NormedSpace.exp ((s - tStar) • agentLinearFieldCLM wStar) (Φ tStar) := by
            congr 1
        _ = Φ s := hsmul2.symm
  have hge_δ : tStar + δ ≤ tStar := by
    refine le_csInf ⟨t₁, ht₁S⟩ fun s hs ↦ ?_
    by_contra hslt
    push Not at hslt
    have hs_ge : tStar ≤ s := csInf_le ⟨0, fun _ hu ↦ hu.1.1⟩ hs
    exact hs.2 (hagree_right s ⟨hs_ge, hslt⟩)
  linarith

private theorem agentTrajectory_agree_Ioc_left {N d : ℕ}
    (K : ℝ → ℝ) {τ : ℝ} (hτ_pos : 0 < τ)
    {X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {Φ : ℝ → AgentState N d} (hΦ0 : Φ 0 = (X₀, V₀)) (hΦ_cont : Continuous Φ)
    (hΦ_traj : IsAgentTrajectory K (Ioo (-τ) τ) (fun t ↦ (Φ t).1) (fun t ↦ (Φ t).2))
    {X' V' : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj' : IsAgentTrajectory K (Ioo (-τ) τ) X' V')
    (hX'0 : X' 0 = X₀) (hV'0 : V' 0 = V₀) :
    ∀ t ∈ Ioc (-τ) 0, (X' t, V' t) = Φ t := by
  have hcont' : ContinuousOn (fun t ↦ (X' t, V' t)) (Ioo (-τ) τ) :=
    (continuousOn_pi.mpr fun i ↦ (htraj'.1 i).1).prodMk
      (continuousOn_pi.mpr fun i ↦ (htraj'.1 i).2)
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t ∈ Ioc (-τ) 0 | (X' t, V' t) ≠ Φ t}
  obtain ⟨t₁, ht₁S⟩ := hnot
  let tStar : ℝ := sSup S
  have htStar_le0 : tStar ≤ 0 := csSup_le ⟨t₁, ht₁S⟩ fun _ hs ↦ hs.1.2
  have ht₁_le_tStar : t₁ ≤ tStar := le_csSup ⟨0, fun _ hs ↦ hs.1.2⟩ ht₁S
  have hnegτ_lt_tStar : -τ < tStar := lt_of_lt_of_le ht₁S.1.1 ht₁_le_tStar
  have htStar_Ioo : tStar ∈ Ioo (-τ) τ := ⟨hnegτ_lt_tStar, by linarith⟩
  have hnhds_tStar : Ioo (-τ) τ ∈ 𝓝 tStar := Ioo_mem_nhds htStar_Ioo.1 htStar_Ioo.2
  have heq_tStar : (X' tStar, V' tStar) = Φ tStar := by
    rcases eq_or_lt_of_le htStar_le0 with h0_eq | htStar_neg
    · rw [h0_eq, hX'0, hV'0]; exact hΦ0.symm
    · have hev : (fun s ↦ (X' s, V' s)) =ᶠ[𝓝[>] tStar] Φ := by
        filter_upwards [Ioc_mem_nhdsGT htStar_neg] with s hs
        by_contra hne
        have hs_le : s ≤ tStar :=
          le_csSup ⟨0, fun _ hv ↦ hv.1.2⟩ ⟨⟨hnegτ_lt_tStar.trans hs.1, hs.2⟩, hne⟩
        linarith [hs.1]
      have hc1 : Tendsto (fun s ↦ (X' s, V' s)) (𝓝[>] tStar) (𝓝 (X' tStar, V' tStar)) :=
        (hcont'.continuousAt (x := tStar) hnhds_tStar).tendsto.mono_left nhdsWithin_le_nhds
      have hc2 : Tendsto Φ (𝓝[>] tStar) (𝓝 (Φ tStar)) :=
        hΦ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (hc1.congr' hev) hc2
  have hstateStar : isRegularAgentState (Φ tStar).1 (Φ tStar).2 ∨
      isIsoRankRegularStateExt (Φ tStar).1 (Φ tStar).2 :=
    hΦ_traj.2.2.1 tStar (by rw [interior_Ioo]; exact htStar_Ioo)
  have hshift_cont : ContinuousAt (fun s : ℝ ↦ tStar + s) 0 :=
    (continuous_const.add (continuous_id : Continuous fun s : ℝ ↦ s)).continuousAt
  have hshift_deriv : HasDerivAt (fun s : ℝ ↦ tStar + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add tStar
  have hc_shift' : ContinuousAt (fun s : ℝ ↦ (X' (tStar + s), V' (tStar + s))) 0 := by
    have hc0 : ContinuousAt (fun t ↦ (X' t, V' t)) (tStar + 0) := by
      simpa using hcont'.continuousAt (x := tStar) hnhds_tStar
    exact hc0.comp hshift_cont
  obtain ⟨δ₁, hδ₁_pos, _, hδ₁_reg⟩ := local_sign_resolution K hstateStar
    (X := fun s ↦ X' (tStar + s)) (V := fun s ↦ V' (tStar + s))
    (by simpa using congrArg Prod.fst heq_tStar) (by simpa using congrArg Prod.snd heq_tStar)
    (continuous_fst.continuousAt.comp hc_shift')
    (fun i ↦ by
      have hd0 : HasDerivAt (fun s ↦ X' s i) (V' tStar i) (tStar + 0) := by
        simpa using htraj'.2.1 i tStar (by rw [interior_Ioo]; exact htStar_Ioo)
      have hd : HasDerivAt (fun s ↦ X' (tStar + s) i) (V' tStar i) 0 := by
        simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (0 : ℝ) hd0 hshift_deriv
      rw [← show V' tStar i = (Φ tStar).2 i from
        congrArg (fun p : AgentState N d ↦ p.2 i) heq_tStar]
      exact hd)
  obtain ⟨δ₂, hδ₂_pos, _, hδ₂_reg⟩ := local_sign_resolution K hstateStar
    (X := fun s ↦ (Φ (tStar + s)).1) (V := fun s ↦ (Φ (tStar + s)).2)
    (by simp) (by simp)
    (continuous_fst.continuousAt.comp (hΦ_cont.continuousAt.comp hshift_cont))
    (fun i ↦ by
      have hd0 : HasDerivAt (fun s ↦ (Φ s).1 i) ((Φ tStar).2 i) (tStar + 0) := by
        simpa using hΦ_traj.2.1 i tStar (by rw [interior_Ioo]; exact htStar_Ioo)
      simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (0 : ℝ) hd0 hshift_deriv)
  let δ : ℝ := min (min δ₁ δ₂) (tStar - (-τ))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (sub_pos.mpr hnegτ_lt_tStar)
  have hδ_le1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le3 : δ ≤ tStar - (-τ) := min_le_right _ _
  have hagree_left : ∀ s ∈ Ioc (tStar - δ) tStar, (X' s, V' s) = Φ s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt_s
    · exact heq_tStar
    · let wStar := resolvedWeightMatrix K (Φ tStar).1 (Φ tStar).2 (-1)
      have hsub_s : Icc s tStar ⊆ Ioo (-τ) τ := fun u hu ↦
        ⟨by linarith [hs.1, hu.1, hδ_le3], lt_of_le_of_lt hu.2 htStar_Ioo.2⟩
      have hsmul1 := exp_smul_eq_of_const_weights
        (w := wStar) (a := s) (b := tStar) (t₀ := tStar)
        ⟨hlt_s.le, le_rfl⟩ (hcont'.mono hsub_s)
        (fun u hu ↦ by
          have hu_shift : u - tStar ∈ Ioo (-δ₁) 0 :=
            ⟨by linarith [hs.1, hu.1, hδ_le1], sub_neg.mpr hu.2⟩
          have hr := hδ₁_reg (u - tStar) hu_shift
          simp only [add_sub_cancel] at hr
          exact hasDerivAt_vel_of_isAgentTrajectory_on_const_weights htraj'
            (by rw [interior_Ioo]; exact hsub_s (Ioo_subset_Icc_self hu)) hr.2.1 hr.2.2)
        s ⟨le_rfl, hlt_s.le⟩
      have hsmul2 := exp_smul_eq_of_const_weights
        (w := wStar) (a := s) (b := tStar) (t₀ := tStar)
        ⟨hlt_s.le, le_rfl⟩ (hΦ_cont.continuousOn.mono hsub_s)
        (fun u hu ↦ by
          have hu_shift : u - tStar ∈ Ioo (-δ₂) 0 :=
            ⟨by linarith [hs.1, hu.1, hδ_le2], sub_neg.mpr hu.2⟩
          have hr := hδ₂_reg (u - tStar) hu_shift
          simp only [add_sub_cancel] at hr
          exact hasDerivAt_vel_of_isAgentTrajectory_on_const_weights hΦ_traj
            (by rw [interior_Ioo]; exact hsub_s (Ioo_subset_Icc_self hu)) hr.2.1 hr.2.2)
        s ⟨le_rfl, hlt_s.le⟩
      calc (X' s, V' s)
          = NormedSpace.exp ((s - tStar) • agentLinearFieldCLM wStar) (X' tStar, V' tStar) :=
            hsmul1
        _ = NormedSpace.exp ((s - tStar) • agentLinearFieldCLM wStar) (Φ tStar) := by
            congr 1
        _ = Φ s := hsmul2.symm
  have hle_δ : tStar ≤ tStar - δ := by
    refine csSup_le ⟨t₁, ht₁S⟩ fun s hs ↦ ?_
    by_contra hsgt
    push Not at hsgt
    have hs_le : s ≤ tStar := le_csSup ⟨0, fun _ hu ↦ hu.1.2⟩ hs
    exact hs.2 (hagree_left s ⟨hsgt, hs_le⟩)
  linarith

/-- **Lemma 3.1 (``)**: for every initial datum
`(X₀, V₀) ∈ ℛ ∪ 𝒮_r^*`, there exists `τ > 0` such that the $N$-agent topological Cucker–Smale
system admits a unique locally Lipschitz trajectory `(X, V)` on `Ioo (-τ) τ` starting at
`(X₀, V₀)`. -/
theorem exists_unique_local_agentTrajectory {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (h0 : isRegularAgentState X₀ V₀ ∨ isIsoRankRegularStateExt X₀ V₀) :
    ∃ τ > 0, ∃ (X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
      IsAgentTrajectory K (Ioo (-τ) τ) X V ∧
      X 0 = X₀ ∧ V 0 = V₀ ∧
      (∀ X' V', IsAgentTrajectory K (Ioo (-τ) τ) X' V' → X' 0 = X₀ → V' 0 = V₀ →
        ∀ t ∈ Ioo (-τ) τ, X' t = X t ∧ V' t = V t) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (fun t ↦ (X t, V t)) (Ioo (-τ) τ) := by
  let z₀ : AgentState N d := (X₀, V₀)
  let wPos : Fin N → Fin N → ℝ := resolvedWeightMatrix K X₀ V₀ 1
  let wNeg : Fin N → Fin N → ℝ := resolvedWeightMatrix K X₀ V₀ (-1)
  let APos : AgentState N d →L[ℝ] AgentState N d := agentLinearFieldCLM wPos
  let ANeg : AgentState N d →L[ℝ] AgentState N d := agentLinearFieldCLM wNeg
  let Φ : ℝ → AgentState N d := localPiecewiseFlow APos ANeg z₀
  have hΦ0 : Φ 0 = z₀ := by simp [Φ, localPiecewiseFlow]
  have hΦ_cont : Continuous Φ := by
    refine Continuous.if ?_
      (Differentiable.continuous fun t ↦ (hasDerivAt_exp_smul_apply APos z₀ t).differentiableAt)
      (Differentiable.continuous fun t ↦ (hasDerivAt_exp_smul_apply ANeg z₀ t).differentiableAt)
    intro t ht
    have ht0 : t = 0 := by
      change t ∈ frontier (Ici (0 : ℝ)) at ht
      rwa [frontier_Ici] at ht
    subst ht0
    simp
  have hΦ_eq_pos : ∀ t : ℝ, 0 ≤ t → Φ t = NormedSpace.exp (t • APos) z₀ :=
    fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hΦ_eq_neg : ∀ t : ℝ, t < 0 → Φ t = NormedSpace.exp (t • ANeg) z₀ :=
    fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)
  have hΦ_pos_deriv0 : ∀ i, HasDerivAt (fun s ↦ (Φ s).1 i) (V₀ i) 0 := by
    intro i
    have hdPos : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • APos) z₀).1 i) (V₀ i) 0 := by
      simpa [APos, z₀] using hasDerivAt_exp_smul_fst APos z₀ 0 i
    have hdNeg : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • ANeg) z₀).1 i) (V₀ i) 0 := by
      simpa [ANeg, z₀] using hasDerivAt_exp_smul_fst ANeg z₀ 0 i
    have hdR : HasDerivWithinAt (fun s ↦ (Φ s).1 i) (V₀ i) (Ici (0 : ℝ)) 0 :=
      hdPos.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun s (hs : 0 ≤ s) ↦
          by simp [hΦ_eq_pos s hs]))
        (by simp [Φ, localPiecewiseFlow, z₀])
    have hdL : HasDerivWithinAt (fun s ↦ (Φ s).1 i) (V₀ i) (Iic (0 : ℝ)) 0 :=
      hdNeg.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun s (hs : s ≤ 0) ↦ by
          rcases eq_or_lt_of_le hs with rfl | hs_neg
          · simp [Φ, localPiecewiseFlow, z₀]
          · simp [hΦ_eq_neg s hs_neg]))
        (by simp [Φ, localPiecewiseFlow, z₀])
    have hunion := hdL.union hdR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  obtain ⟨τ, hτ_pos, hτ_pos_reg, hτ_neg_reg⟩ := local_sign_resolution K h0
    (X := fun t ↦ (Φ t).1) (V := fun t ↦ (Φ t).2)
    (congrArg Prod.fst hΦ0) (congrArg Prod.snd hΦ0)
    (continuous_fst.continuousAt.comp hΦ_cont.continuousAt) hΦ_pos_deriv0
  have hΦ_traj : IsAgentTrajectory K (Ioo (-τ) τ) (fun t ↦ (Φ t).1) (fun t ↦ (Φ t).2) := by
    rw [isAgentTrajectory_iff, interior_Ioo]
    refine ⟨fun i ↦ ⟨((continuous_apply i).comp (continuous_fst.comp hΦ_cont)).continuousOn,
        ((continuous_apply i).comp (continuous_snd.comp hΦ_cont)).continuousOn⟩,
      fun i t ht ↦ ?_, fun t ht ↦ ?_, fun i t ht ↦ ?_⟩
    · rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · have hsub := exp_isAgentTrajectory_on_Ioo K wNeg z₀ (a := -τ) (b := 0) fun s hs ↦ by
          have hr := hτ_neg_reg s hs
          rw [hΦ_eq_neg s hs.2] at hr
          exact ⟨hr.1, hr.2.1⟩
        have hd : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • ANeg) z₀).1 i)
            ((NormedSpace.exp (t • ANeg) z₀).2 i) t :=
          hsub.2.1 i t (by rw [interior_Ioo]; exact ⟨ht.1, ht_neg⟩)
        have hΦt : Φ t = NormedSpace.exp (t • ANeg) z₀ := hΦ_eq_neg t ht_neg
        rw [show (Φ t).2 = (NormedSpace.exp (t • ANeg) z₀).2 by rw [hΦt]]
        exact hd.congr_of_eventuallyEq
          (Filter.Eventually.mono (Iio_mem_nhds ht_neg) fun s hs ↦ by
            dsimp only; rw [hΦ_eq_neg s hs])
      · simpa [hΦ0, z₀] using hΦ_pos_deriv0 i
      · have hsub := exp_isAgentTrajectory_on_Ioo K wPos z₀ (a := 0) (b := τ) fun s hs ↦ by
          have hr := hτ_pos_reg s hs
          rw [hΦ_eq_pos s hs.1.le] at hr
          exact ⟨hr.1, hr.2.1⟩
        have hd : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • APos) z₀).1 i)
            ((NormedSpace.exp (t • APos) z₀).2 i) t :=
          hsub.2.1 i t (by rw [interior_Ioo]; exact ⟨ht_pos, ht.2⟩)
        have hΦt : Φ t = NormedSpace.exp (t • APos) z₀ := hΦ_eq_pos t ht_pos.le
        rw [show (Φ t).2 = (NormedSpace.exp (t • APos) z₀).2 by rw [hΦt]]
        exact hd.congr_of_eventuallyEq
          (Filter.Eventually.mono (Ioi_mem_nhds ht_pos) fun s hs ↦ by
            dsimp only; rw [hΦ_eq_pos s hs.le])
    · rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · exact Or.inl (hτ_neg_reg t ⟨ht.1, ht_neg⟩).1
      · simpa [hΦ0, z₀] using h0
      · exact Or.inl (hτ_pos_reg t ⟨ht_pos, ht.2⟩).1
    · rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · have hsub := exp_isAgentTrajectory_on_Ioo K wNeg z₀ (a := -τ) (b := 0) fun s hs ↦ by
          have hr := hτ_neg_reg s hs
          rw [hΦ_eq_neg s hs.2] at hr
          exact ⟨hr.1, hr.2.1⟩
        obtain ⟨hr, hl⟩ := hsub.2.2.2 i t (by rw [interior_Ioo]; exact ⟨ht.1, ht_neg⟩)
        have hΦt : Φ t = NormedSpace.exp (t • agentLinearFieldCLM wNeg) z₀ := hΦ_eq_neg t ht_neg
        have heq_nhds : (fun s ↦ (Φ s).2 i) =ᶠ[𝓝 t]
            fun s ↦ (NormedSpace.exp (s • agentLinearFieldCLM wNeg) z₀).2 i := by
          filter_upwards [Iio_mem_nhds ht_neg] with s hs
          exact congrArg (fun p : AgentState N d ↦ p.2 i) (hΦ_eq_neg s hs)
        exact ⟨by
            rw [congrArg Prod.fst hΦt, congrArg Prod.snd hΦt]
            exact hr.congr_of_eventuallyEq (heq_nhds.filter_mono nhdsWithin_le_nhds)
              heq_nhds.eq_of_nhds,
          by
            rw [congrArg Prod.fst hΦt, congrArg Prod.snd hΦt]
            exact hl.congr_of_eventuallyEq (heq_nhds.filter_mono nhdsWithin_le_nhds)
              heq_nhds.eq_of_nhds⟩
      · have hdPos : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • APos) z₀).2 i)
            (resolvedAgentVelField K X₀ V₀ 1 i) 0 := by
          refine (hasDerivAt_exp_smul_snd APos z₀ 0 i).congr_deriv ?_
          rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
          simp only [APos, wPos, z₀, agentLinearFieldCLM_apply, resolvedAgentVelField_def]
        have hdNeg : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • ANeg) z₀).2 i)
            (resolvedAgentVelField K X₀ V₀ (-1) i) 0 := by
          refine (hasDerivAt_exp_smul_snd ANeg z₀ 0 i).congr_deriv ?_
          rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
          simp only [ANeg, wNeg, z₀, agentLinearFieldCLM_apply, resolvedAgentVelField_def]
        rw [show (Φ 0).1 = X₀ from congrArg Prod.fst hΦ0,
          show (Φ 0).2 = V₀ from congrArg Prod.snd hΦ0]
        refine ⟨hdPos.hasDerivWithinAt.congr_of_eventuallyEq
            (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun s (hs : 0 ≤ s) ↦
              congrArg (fun p : AgentState N d ↦ p.2 i) (hΦ_eq_pos s hs)))
            (by rw [hΦ0, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]),
          hdNeg.hasDerivWithinAt.congr_of_eventuallyEq
            (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun s (hs : s ≤ 0) ↦ ?_))
            (by rw [hΦ0, zero_smul, NormedSpace.exp_zero, one_apply_eq_self])⟩
        rcases eq_or_lt_of_le hs with rfl | hs_neg
        · exact (congrArg (fun p : AgentState N d ↦ p.2 i) hΦ0).trans
            (by dsimp only; rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self])
        · exact congrArg (fun p : AgentState N d ↦ p.2 i) (hΦ_eq_neg s hs_neg)
      · have hsub := exp_isAgentTrajectory_on_Ioo K wPos z₀ (a := 0) (b := τ) fun s hs ↦ by
          have hr := hτ_pos_reg s hs
          rw [hΦ_eq_pos s hs.1.le] at hr
          exact ⟨hr.1, hr.2.1⟩
        obtain ⟨hr, hl⟩ := hsub.2.2.2 i t (by rw [interior_Ioo]; exact ⟨ht_pos, ht.2⟩)
        have hΦt : Φ t = NormedSpace.exp (t • APos) z₀ := hΦ_eq_pos t ht_pos.le
        have heq_nhds : (fun s ↦ (Φ s).2 i) =ᶠ[𝓝 t]
            fun s ↦ (NormedSpace.exp (s • APos) z₀).2 i := by
          filter_upwards [Ioi_mem_nhds ht_pos] with s hs
          exact congrArg (fun p : AgentState N d ↦ p.2 i) (hΦ_eq_pos s hs.le)
        have hAPos : APos = agentLinearFieldCLM wPos := rfl
        rw [hAPos] at hΦt heq_nhds
        exact ⟨by
            rw [congrArg Prod.fst hΦt, congrArg Prod.snd hΦt]
            exact hr.congr_of_eventuallyEq (heq_nhds.filter_mono nhdsWithin_le_nhds)
              heq_nhds.eq_of_nhds,
          by
            rw [congrArg Prod.fst hΦt, congrArg Prod.snd hΦt]
            exact hl.congr_of_eventuallyEq (heq_nhds.filter_mono nhdsWithin_le_nhds)
              heq_nhds.eq_of_nhds⟩
  refine ⟨τ, hτ_pos, fun t ↦ (Φ t).1, fun t ↦ (Φ t).2, hΦ_traj,
    congrArg Prod.fst hΦ0, congrArg Prod.snd hΦ0, ?_, ?_⟩
  · intro X' V' htraj' hX'0 hV'0 t ht
    rcases le_or_gt 0 t with ht0 | ht0
    · have heq := agentTrajectory_agree_Ico_right K hτ_pos hΦ0 hΦ_cont hΦ_traj htraj'
        hX'0 hV'0 t ⟨ht0, ht.2⟩
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    · have heq := agentTrajectory_agree_Ioc_left K hτ_pos hΦ0 hΦ_cont hΦ_traj htraj'
        hX'0 hV'0 t ⟨ht.1, ht0.le⟩
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · exact localPiecewiseFlow_lipschitzOnWith APos ANeg z₀ hτ_pos hΦ_cont

/-- On the regular locus $\mathcal{R}$, the local flow around `(X₀, V₀)` is given by a single
smooth ($C^\infty$) linear operator exponential on a neighborhood `U ⊆ ℛ` and `Ioo (-τ) τ`. -/
theorem exists_smooth_localFlow_of_isRegularAgentState {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hreg : isRegularAgentState X₀ V₀) :
    ∃ (τ : ℝ) (U : Set ((Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d))))
      (w : Fin N → Fin N → ℝ),
      0 < τ ∧ IsOpen U ∧ (X₀, V₀) ∈ U ∧
      (∀ z ∈ U, isRegularAgentState z.1 z.2) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ((Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d))) ↦
        NormedSpace.exp (p.1 • agentLinearFieldCLM w) p.2) ∧
      ∀ z ∈ U, IsAgentTrajectory K (Ioo (-τ) τ)
        (fun t ↦ (NormedSpace.exp (t • agentLinearFieldCLM w) z).1)
        (fun t ↦ (NormedSpace.exp (t • agentLinearFieldCLM w) z).2) := by
  let w₀ : Fin N → Fin N → ℝ := resolvedWeightMatrix K X₀ V₀ 1
  let A : AgentState N d →L[ℝ] AgentState N d := agentLinearFieldCLM w₀
  let U₀ : Set (AgentState N d) :=
    ⋂ (i : Fin N) (j : Fin N) (k : Fin N) (_ : i ≠ j) (_ : i ≠ k) (_ : j ≠ k)
      (_ : dist (X₀ i) (X₀ k) < dist (X₀ j) (X₀ k)),
      {p : AgentState N d | dist (p.1 i) (p.1 k) < dist (p.1 j) (p.1 k)}
  have hU₀_open : IsOpen U₀ := by
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦ ?_
    exact isOpen_lt
      (((continuous_apply i).comp continuous_fst).dist ((continuous_apply k).comp continuous_fst))
      (((continuous_apply j).comp continuous_fst).dist ((continuous_apply k).comp continuous_fst))
  have hz₀_U₀ : (X₀, V₀) ∈ U₀ := by
    simp only [U₀, mem_iInter, Set.mem_ofPred_eq]
    intro _ _ _ _ _ _ hlt; exact hlt
  have hU₀_reg : ∀ z ∈ U₀,
      isRegularAgentState z.1 z.2 ∧
      ∀ k j, j ≠ k → resolvedWeightMatrix K z.1 z.2 1 k j = w₀ k j := by
    intro z hz
    simp only [U₀, mem_iInter, Set.mem_ofPred_eq] at hz
    have hreg_z : isRegularAgentState z.1 z.2 := by
      intro i j k hij hik hjk
      rcases lt_or_gt_of_ne (hreg i j k hij hik hjk) with hlt | hgt
      · exact (hz i j k hij hik hjk hlt).ne
      · exact (hz j i k hij.symm hjk hik hgt).ne'
    refine ⟨hreg_z, fun k j hjk ↦ ?_⟩
    have hcard :
        (Finset.univ.filter fun i : Fin N ↦
          dist (z.1 i) (z.1 k) < dist (z.1 j) (z.1 k) ∨
          (dist (z.1 i) (z.1 k) = dist (z.1 j) (z.1 k) ∧
            (i = k ∨ i = j ∨
              (1 : ℝ) * inner ℝ (z.2 i - z.2 k)
                  ((dist (z.1 i) (z.1 k))⁻¹ • (z.1 i - z.1 k)) ≤
                (1 : ℝ) * inner ℝ (z.2 j - z.2 k)
                  ((dist (z.1 j) (z.1 k))⁻¹ • (z.1 j - z.1 k))))).card =
        (Finset.univ.filter fun i : Fin N ↦
          dist (X₀ i) (X₀ k) < dist (X₀ j) (X₀ k) ∨
          (dist (X₀ i) (X₀ k) = dist (X₀ j) (X₀ k) ∧
            (i = k ∨ i = j ∨
              (1 : ℝ) * inner ℝ (V₀ i - V₀ k)
                  ((dist (X₀ i) (X₀ k))⁻¹ • (X₀ i - X₀ k)) ≤
                (1 : ℝ) * inner ℝ (V₀ j - V₀ k)
                  ((dist (X₀ j) (X₀ k))⁻¹ • (X₀ j - X₀ k))))).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul]
      by_cases hik : i = k
      · subst hik; simp; tauto
      · by_cases hij : i = j
        · subst hij; simp
        · simp only [hik, hij, false_or]
          constructor
          · rintro (hlt | ⟨heq, _⟩)
            · by_cases h0_lt : dist (X₀ i) (X₀ k) < dist (X₀ j) (X₀ k)
              · exact Or.inl h0_lt
              · exfalso
                have h0_gt : dist (X₀ j) (X₀ k) < dist (X₀ i) (X₀ k) :=
                  lt_of_le_of_ne (not_lt.mp h0_lt) (hreg i j k hij hik hjk).symm
                linarith [hz j i k (Ne.symm hij) hjk hik h0_gt]
            · exact absurd heq (hreg_z i j k hij hik hjk)
          · rintro (hlt | ⟨heq, _⟩)
            · exact Or.inl (hz i j k hij hik hjk hlt)
            · exact absurd heq (hreg i j k hij hik hjk)
    simpa only [w₀, resolvedWeightMatrix_def, resolvedRankMass_def] using
      congrArg (fun c : ℕ ↦ K ((c : ℝ) / N)) hcard
  let Ψ : ℝ × AgentState N d → AgentState N d := fun p ↦ NormedSpace.exp (p.1 • A) p.2
  have hΨ_cd : ContDiff ℝ ⊤ Ψ :=
    ((NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_fst.smul contDiff_const)).clm_apply
      contDiff_snd
  have hnhds : Ψ ⁻¹' U₀ ∈ 𝓝 ((0 : ℝ), (X₀, V₀)) :=
    hΨ_cd.continuous.continuousAt.preimage_mem_nhds
      (by simpa [Ψ] using hU₀_open.mem_nhds hz₀_U₀)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨V_t, hV_t, U_z, hU_z, hVU⟩ := hnhds
  obtain ⟨τ, hτ_pos, hball_t⟩ := Metric.mem_nhds_iff.mp hV_t
  obtain ⟨U, hU_sub, hU_open, hz₀_U⟩ := mem_nhds_iff.mp hU_z
  refine ⟨τ, U, w₀, hτ_pos, hU_open, hz₀_U, fun z hz ↦ ?_, hΨ_cd, fun z hz ↦ ?_⟩
  · have hmem : Ψ (0, z) ∈ U₀ := hVU ⟨hball_t (Metric.mem_ball_self hτ_pos), hU_sub hz⟩
    have hmem' : z ∈ U₀ := by simpa [Ψ, NormedSpace.exp_zero] using hmem
    exact (hU₀_reg z hmem').1
  · refine exp_isAgentTrajectory_on_Ioo K w₀ z fun t ht ↦ ?_
    have ht_ball : t ∈ Metric.ball (0 : ℝ) τ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ht
    exact hU₀_reg (Ψ (t, z)) (hVU ⟨hball_t ht_ball, hU_sub hz⟩)

end LocalExistenceAndUniqueness

end Papers.arxiv_2110_08099
