

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, Nikos I. Karachalios,
   "Dynamics of nonlocal and local discrete Ginzburg-Landau equations: global attractors and
   their congruence", arXiv:2104.00338v3, https://arxiv.org/abs/2104.00338v3, DOI:
   https://doi.org/10.1016/j.na.2021.112647. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00338.GlobalWellPosedness

import PaperLib.Dynamics.Semigroup.GlobalAttractor

/-!
# Asymptotic Compactness and Restricted Global Attractor for NL-DGL

This module establishes the zero-contradiction weighted tail-cutoff decay estimate, asymptotic
tail smallness, sequential precompactness, asymptotic compactness, asymptotic smoothness on the
eventual invariant core, and the existence, uniqueness, nonemptiness, connectedness, and sharp
radius-$R_2$ confinement of the restricted compact global attractor $\mathcal{A}_v$ for the
nonlocal discrete Ginzburg–Landau (NL-DGL) semiflow `DiscreteGL.nldglSemigroup` on
$\ell^2(\mathbb{Z}, \mathbb{C})$.

## Main declarations

* **Weighted tail-cutoff decay and uniform asymptotic tails**:
  `DiscreteGL.nldgl_tailWeight_bound`, `DiscreteGL.nldgl_asymptotic_tail`.
* **Sequential precompactness, asymptotic compactness, and asymptotic smoothness**:
  `DiscreteGL.nldgl_restrict_seq_precompact`,
  `DiscreteGL.isAsymptoticallyCompact_restrictSemigroup_nldgl`,
  `DiscreteGL.isAsymptoticallySmooth_eventualInvariantCore_nldgl`.
* **Restricted compact global attractor and its structure**:
  `DiscreteGL.nldglRestrictedAttractor`, `DiscreteGL.nldglRestrictedAttractor_def`,
  `DiscreteGL.isCompactGlobalAttractorOn_nldglRestrictedAttractor`,
  `DiscreteGL.nldglRestrictedAttractor_eq_of_isCompactGlobalAttractorOn`,
  `DiscreteGL.nldglRestrictedAttractor_nonempty`,
  `DiscreteGL.isConnected_nldglRestrictedAttractor`,
  `DiscreteGL.nldglRestrictedAttractor_subset_closedBall_absorbing`,
  `DiscreteGL.nldglRestrictedAttractor_subset_sqrt_R2`,
  `DiscreteGL.nldglRestrictedAttractor_eq_of_radius_le`,
  `DiscreteGL.nldglRestrictedAttractor_zero_eq_singleton`,
  `DiscreteGL.nldglRestrictedAttractor_nonzero_forcing_witness`.

## Source correspondence

`GLEv27_NonlinearAnalysis.tex`:
- Section 3 (`\label{Lemma:asymtailmu}`, line 724):
  `DiscreteGL.nldgl_tailWeight_bound`, `DiscreteGL.nldgl_asymptotic_tail`.
- Section 3 (`\label{Proposition:asymcompmu}`, line 910):
  `DiscreteGL.nldgl_restrict_seq_precompact`,
  `DiscreteGL.isAsymptoticallyCompact_restrictSemigroup_nldgl`,
  `DiscreteGL.isAsymptoticallySmooth_eventualInvariantCore_nldgl`.
- Section 3 (`\label{Theorem:attractorALS}`, line 989):
  `DiscreteGL.nldglRestrictedAttractor`,
  `DiscreteGL.isCompactGlobalAttractorOn_nldglRestrictedAttractor`,
  `DiscreteGL.nldglRestrictedAttractor_eq_of_isCompactGlobalAttractorOn`,
  `DiscreteGL.nldglRestrictedAttractor_nonempty`,
  `DiscreteGL.isConnected_nldglRestrictedAttractor`,
  `DiscreteGL.nldglRestrictedAttractor_subset_closedBall_absorbing`,
  `DiscreteGL.nldglRestrictedAttractor_subset_sqrt_R2`,
  `DiscreteGL.nldglRestrictedAttractor_eq_of_radius_le`,
  `DiscreteGL.nldglRestrictedAttractor_zero_eq_singleton`,
  `DiscreteGL.nldglRestrictedAttractor_nonzero_forcing_witness`.

## Formalization Notes

1. **Wrong discriminant and domain-radius hypotheses in `\label{Lemma:asymtailmu}` and
   `\label{Proposition:asymcompmu}` (`GLEv27_NonlinearAnalysis.tex`, lines 726 and 910–914)**:
   The source invokes `\eqref{dALS0a}` ($(\delta - 1)^3 < 8\sqrt{1+\beta^2}\|g\|_{\ell^2}^2$,
   where `nldglDisc < 0`) and `\eqref{rescond}` ($R_{v,0}^2 = (\delta-1)/(2\sqrt{1+\beta^2})$,
   which exceeds `nldglR1` whenever $g \ne 0$). The valid dissipative trapping regime is
   `0 ≤ nldglDisc β δ g` (and `0 < nldglDisc β δ g` for strict Riccati absorption) with
   `R_v ^ 2 ≤ nldglR1 β δ g` (and `nldglR2 β δ g ≤ R_v ^ 2` for forward invariance of
   `Metric.closedBall 0 R_v`).
2. **Invalid contradiction arguments in `\label{Lemma:asymtailmu}` (lines 735–809) and
   `\label{Proposition:asymcompmu}` (lines 916–941)**:
   The source negates uniform tail decay into a fixed subsequence independent of time $t$ and
   falsely extracts a decoupled single-site ODE, and later attempts to prove sequential
   precompactness by claiming unboundedness in $\ell^2$. This module gives direct constructive
   proofs via `DiscreteGL.tailWeightOp`, Grönwall decay (`DiscreteGL.nldgl_tailWeight_bound`),
   and `DiscreteGL.lpTwo_isSeqPrecompact_of_bdd_of_uniform_tails`.
3. **Unnecessary positivity restriction $\beta > 0$**:
   All results hold for arbitrary real parameters $\alpha, \beta \in \mathbb{R}$.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2104_00338

/-! ### 1. Weighted Tail-Cutoff Estimate and Uniform Asymptotic Tail Smallness -/

section TailEstimate

private lemma nldgl_norm_sq_le_nldglR1 (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g)
    (hv₀ : ‖v₀‖ ^ 2 ≤ nldglR1 β δ g) {t : ℝ} (ht : 0 ≤ t) :
    ‖nldglSemigroup α β δ g t v₀‖ ^ 2 ≤ nldglR1 β δ g :=
  (norm_sq_nldglSemigroup_le_max_R2 α β hδ g v₀ hD hv₀ ht).trans
    (max_le hv₀ (nldglR2_le_nldglR1 β δ g))

private lemma inner_tailWeightOp_self_le_norm_sq (K : ℕ) (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪tailWeightOp K v, v⟫_ℝ ≤ ‖v‖ ^ 2 := by
  calc ⟪tailWeightOp K v, v⟫_ℝ
      ≤ ‖tailWeightOp K v‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (norm_tailWeightOp_le K v) (norm_nonneg _)
    _ = ‖v‖ ^ 2 := by ring

/-- **Explicit weighted tail-cutoff decay estimate for NL-DGL**: under `1 < δ`,
`0 ≤ nldglDisc β δ g`, `‖v₀‖ ^ 2 ≤ nldglR1 β δ g`, `1 ≤ K`, and `0 ≤ t`, the weighted tail energy
`⟪tailWeightOp K (S_v(t) v₀), S_v(t) v₀⟫_ℝ` decays exponentially at rate `(δ - 1) / 2` up to an
explicit `O(1 / K)` commutator/nonlocal term and the `|n| > K` tail of the forcing `g`. -/
theorem nldgl_tailWeight_bound (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g)
    (hv₀ : ‖v₀‖ ^ 2 ≤ nldglR1 β δ g) {K : ℕ} (hK : 1 ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    ⟪tailWeightOp K (nldglSemigroup α β δ g t v₀), nldglSemigroup α β δ g t v₀⟫_ℝ ≤
      ‖v₀‖ ^ 2 * Real.exp (-((δ - 1) / 2) * t) +
        (8 * Real.sqrt (1 + α ^ 2) * nldglR1 β δ g +
          2 * Real.sqrt (1 + β ^ 2) * nldglR1 β δ g ^ 2) / ((δ - 1) * (K : ℝ)) +
        (4 / (δ - 1) ^ 2) * ∑' n : ℤ, (if (K : ℤ) < |n| then ‖g n‖ ^ 2 else 0) := by
  let v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2 := fun s ↦ nldglSemigroup α β δ g s v₀
  let W : ℝ → ℝ := fun s ↦ ⟪tailWeightOp K (v s), v s⟫_ℝ
  have hsol := isGlobalForwardODESol_nldglSemigroup α β hδ g v₀ hD hv₀
  have hloc : ODE.IsLocalForwardODESol (salernoOp α β 0 1 δ g) Set.univ v₀ t v := by
    simpa only [nldglOp_def] using hsol.restrict_Icc ht
  have hW_cont : ContinuousOn W (Set.Icc 0 t) :=
    ((tailWeightOp K).continuous.continuousOn.comp hloc.continuousOn
      (Set.mapsTo_univ _ _)).inner hloc.continuousOn
  let d : ℝ → ℝ := fun s ↦
    2 * ⟪dglLinearOp α (v s), tailWeightOp K (v s)⟫_ℝ +
      2 * (1 - δ) * ⟪tailWeightOp K (v s), v s⟫_ℝ -
      2 * 0 * ∑' n : ℤ, tailWeight K n * ‖v s n‖ ^ 4 -
      1 * ∑' n : ℤ, tailWeight K n *
        ((((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖v s n‖ ^ 2 : ℂ) * (v s (n + 1) + v s (n - 1)))) *
            starRingEnd ℂ (v s n)).re +
      2 * ⟪g, tailWeightOp K (v s)⟫_ℝ
  have hd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt W (d s) s := fun s hs ↦
    (hasDerivWithinAt_tailWeight_salernoOp α β 0 1 δ K g v₀ hloc
      (Set.Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  let tailG : ℝ := ∑' n : ℤ, (if (K : ℤ) < |n| then ‖g n‖ ^ 2 else 0)
  let b : ℝ :=
    (4 * Real.sqrt (1 + α ^ 2) / (K : ℝ)) * nldglR1 β δ g +
      (Real.sqrt (1 + β ^ 2) / (K : ℝ)) * nldglR1 β δ g ^ 2 + (2 / (δ - 1)) * tailG
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hR1_nonneg : 0 ≤ nldglR1 β δ g := (nldglR1_pos β hδ g).le
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hineq : ∀ s ∈ Set.Ioo 0 t, d s + ((δ - 1) / 2) * W s ≤ b := fun s hs ↦ by
    let x := v s
    have hx_R1 : ‖x‖ ^ 2 ≤ nldglR1 β δ g :=
      nldgl_norm_sq_le_nldglR1 α β hδ g v₀ hD hv₀ hs.1.le
    have hlin := inner_dglLinearOp_tailWeightOp_le α hK x
    have hnl := tsum_tailWeight_nonlocal_le β hK x
    have hforc := inner_forcing_tailWeightOp_le K g x (half_pos hδpos)
    have hW_nn : 0 ≤ W s := inner_tailWeightOp_self_nonneg K x
    have hhalf : nldglR1 β δ g ≤ (δ - 1) / (2 * Real.sqrt (1 + β ^ 2)) :=
      nldglR1_le_half_ratio β hδ g
    have hsqrt_pos : 0 < 2 * Real.sqrt (1 + β ^ 2) := by positivity
    have h_nl_coef : 2 * Real.sqrt (1 + β ^ 2) * ‖x‖ ^ 2 ≤ δ - 1 := by
      calc 2 * Real.sqrt (1 + β ^ 2) * ‖x‖ ^ 2
          ≤ 2 * Real.sqrt (1 + β ^ 2) * nldglR1 β δ g :=
            mul_le_mul_of_nonneg_left hx_R1 hsqrt_pos.le
        _ ≤ 2 * Real.sqrt (1 + β ^ 2) * ((δ - 1) / (2 * Real.sqrt (1 + β ^ 2))) :=
            mul_le_mul_of_nonneg_left hhalf hsqrt_pos.le
        _ = δ - 1 := mul_div_cancel₀ _ hsqrt_pos.ne'
    have h_nl_term :
        -(∑' n : ℤ, tailWeight K n *
            ((((1 : ℂ) + (β : ℂ) * Complex.I) *
              ((‖x n‖ ^ 2 : ℂ) * (x (n + 1) + x (n - 1)))) *
                starRingEnd ℂ (x n)).re) ≤
          (δ - 1) * W s + (Real.sqrt (1 + β ^ 2) / (K : ℝ)) * nldglR1 β δ g ^ 2 := by
      have h1 :
          -(∑' n : ℤ, tailWeight K n *
              ((((1 : ℂ) + (β : ℂ) * Complex.I) *
                ((‖x n‖ ^ 2 : ℂ) * (x (n + 1) + x (n - 1)))) *
                  starRingEnd ℂ (x n)).re) ≤
            Real.sqrt (1 + β ^ 2) * ‖x‖ ^ 2 * (2 * W s + (1 / (K : ℝ)) * ‖x‖ ^ 2) :=
        (neg_le_abs _).trans hnl
      have h2 : Real.sqrt (1 + β ^ 2) * ‖x‖ ^ 2 * (2 * W s) ≤ (δ - 1) * W s := by
        rw [show Real.sqrt (1 + β ^ 2) * ‖x‖ ^ 2 * (2 * W s) =
          (2 * Real.sqrt (1 + β ^ 2) * ‖x‖ ^ 2) * W s from by ring]
        exact mul_le_mul_of_nonneg_right h_nl_coef hW_nn
      have h3 : Real.sqrt (1 + β ^ 2) * ‖x‖ ^ 2 * ((1 / (K : ℝ)) * ‖x‖ ^ 2) ≤
          (Real.sqrt (1 + β ^ 2) / (K : ℝ)) * nldglR1 β δ g ^ 2 := by
        rw [show Real.sqrt (1 + β ^ 2) * ‖x‖ ^ 2 * ((1 / (K : ℝ)) * ‖x‖ ^ 2) =
          (Real.sqrt (1 + β ^ 2) / (K : ℝ)) * (‖x‖ ^ 2 * ‖x‖ ^ 2) from by ring,
          show nldglR1 β δ g ^ 2 = nldglR1 β δ g * nldglR1 β δ g from sq _]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hx_R1 hx_R1 (sq_nonneg _) hR1_nonneg) (by positivity)
      linarith
    have hlin_term : 2 * ⟪dglLinearOp α x, tailWeightOp K x⟫_ℝ ≤
        (4 * Real.sqrt (1 + α ^ 2) / (K : ℝ)) * nldglR1 β δ g := by
      have h1 : 2 * ⟪dglLinearOp α x, tailWeightOp K x⟫_ℝ ≤
          (4 * Real.sqrt (1 + α ^ 2) / (K : ℝ)) * ‖x‖ ^ 2 := by
        calc 2 * ⟪dglLinearOp α x, tailWeightOp K x⟫_ℝ
            ≤ 2 * ((2 * Real.sqrt (1 + α ^ 2) / (K : ℝ)) * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hlin zero_le_two
          _ = (4 * Real.sqrt (1 + α ^ 2) / (K : ℝ)) * ‖x‖ ^ 2 := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left hx_R1 (by positivity))
    have hforc_term : 2 * ⟪g, tailWeightOp K x⟫_ℝ ≤
        ((δ - 1) / 2) * W s + (2 / (δ - 1)) * tailG := by
      have h2 : 2 * (1 / (2 * ((δ - 1) / 2))) = 2 / (δ - 1) := by field_simp [hδpos.ne']
      have h1 : 2 * (((δ - 1) / 2 / 2) * W s + (1 / (2 * ((δ - 1) / 2))) * tailG) =
          ((δ - 1) / 2) * W s + (2 / (δ - 1)) * tailG := by
        calc 2 * (((δ - 1) / 2 / 2) * W s + (1 / (2 * ((δ - 1) / 2))) * tailG)
            = ((δ - 1) / 2) * W s + (2 * (1 / (2 * ((δ - 1) / 2)))) * tailG := by ring
          _ = ((δ - 1) / 2) * W s + (2 / (δ - 1)) * tailG := by rw [h2]
      linarith [hforc, h1]
    have hd_eq : d s = 2 * ⟪dglLinearOp α x, tailWeightOp K x⟫_ℝ - 2 * (δ - 1) * W s -
        ∑' n : ℤ, tailWeight K n *
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖x n‖ ^ 2 : ℂ) * (x (n + 1) + x (n - 1)))) *
              starRingEnd ℂ (x n)).re +
        2 * ⟪g, tailWeightOp K x⟫_ℝ := by
      dsimp only [d, W, x]
      ring
    dsimp only [b]
    linarith
  have hgr := scalar_gronwall_le_of_deriv_add_mul_le hW_cont hd hineq (half_pos hδpos).ne'
    t ⟨ht, le_rfl⟩
  have hW0 : W 0 ≤ ‖v₀‖ ^ 2 := by
    have hv_zero : v 0 = v₀ := nldglSemigroup_zero α β δ g v₀
    dsimp only [W]
    rw [hv_zero]
    exact inner_tailWeightOp_self_le_norm_sq K v₀
  have htailG_nonneg : 0 ≤ tailG := tsum_nonneg fun n ↦ by split_ifs <;> positivity
  have hb_nonneg : 0 ≤ b := by dsimp only [b]; positivity
  have h_one_sub_exp : 1 - Real.exp (-((δ - 1) / 2) * t) ≤ 1 := by
    linarith [Real.exp_pos (-((δ - 1) / 2) * t)]
  have hterm1 : W 0 * Real.exp (-((δ - 1) / 2) * t) ≤
      ‖v₀‖ ^ 2 * Real.exp (-((δ - 1) / 2) * t) :=
    mul_le_mul_of_nonneg_right hW0 (Real.exp_pos _).le
  have hterm2 : (b / ((δ - 1) / 2)) * (1 - Real.exp (-((δ - 1) / 2) * t)) ≤
      b / ((δ - 1) / 2) :=
    mul_le_of_le_one_right (div_nonneg hb_nonneg (half_pos hδpos).le) h_one_sub_exp
  have hb_div : b / ((δ - 1) / 2) =
      (8 * Real.sqrt (1 + α ^ 2) * nldglR1 β δ g +
        2 * Real.sqrt (1 + β ^ 2) * nldglR1 β δ g ^ 2) / ((δ - 1) * (K : ℝ)) +
        (4 / (δ - 1) ^ 2) * tailG := by
    dsimp only [b]
    field_simp [hδpos.ne', hKpos.ne']
    ring
  dsimp only [W, v, tailG] at hgr hterm1 hterm2 hb_div
  linarith

private lemma tsum_forcing_tail_lt (g : lp (fun _ : ℤ ↦ ℂ) 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ K : ℕ, M < K →
      ∑' n : ℤ, (if (K : ℤ) < |n| then ‖g n‖ ^ 2 else 0) < ε := by
  have hs : Summable fun n : ℤ ↦ ‖g n‖ ^ 2 := lpTwo_summable_norm_sq g
  obtain ⟨s, hs_ball⟩ := Metric.tendsto_atTop.mp hs.hasSum ε hε
  refine ⟨s.sup Int.natAbs, fun K hK ↦ ?_⟩
  have hs_sub : s ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := fun n hn ↦ by
    have hnat : n.natAbs ≤ K := (Finset.le_sup (f := Int.natAbs) hn).trans hK.le
    have habs : |n| ≤ (K : ℤ) := Int.natCast_natAbs n ▸ Int.ofNat_le.mpr hnat
    exact Finset.mem_Icc.mpr (abs_le.mp habs)
  have hdist := hs_ball (Finset.Icc (-(K : ℤ)) (K : ℤ)) hs_sub
  rw [Real.dist_eq] at hdist
  have hsum_Icc : ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖g n‖ ^ 2 =
      ∑' n : ℤ, (if |n| ≤ (K : ℤ) then ‖g n‖ ^ 2 else 0) := by
    have hts : ∑' n : ℤ, (if |n| ≤ (K : ℤ) then ‖g n‖ ^ 2 else 0) =
        ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (if |n| ≤ (K : ℤ) then ‖g n‖ ^ 2 else 0) := by
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [Finset.mem_Icc, ← abs_le] at hn
      simp [hn]
    rw [hts]
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).symm
    rw [Finset.mem_Icc, ← abs_le] at hn
    simp [hn]
  have hs1 : Summable fun n : ℤ ↦ if |n| ≤ (K : ℤ) then ‖g n‖ ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp) hs
  have hs2 : Summable fun n : ℤ ↦ if (K : ℤ) < |n| then ‖g n‖ ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp) hs
  have hadd : (∑' n : ℤ, (if |n| ≤ (K : ℤ) then ‖g n‖ ^ 2 else 0)) +
      (∑' n : ℤ, (if (K : ℤ) < |n| then ‖g n‖ ^ 2 else 0)) = ∑' n : ℤ, ‖g n‖ ^ 2 := by
    rw [← hs1.tsum_add hs2]
    congr 1 with n
    by_cases h : |n| ≤ (K : ℤ)
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hdiff : ∑' n : ℤ, (if (K : ℤ) < |n| then ‖g n‖ ^ 2 else 0) =
      ∑' n : ℤ, ‖g n‖ ^ 2 - ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖g n‖ ^ 2 := by
    rw [hsum_Icc]
    linarith
  rw [hdiff]
  exact (le_abs_self _).trans_lt (by simpa only [abs_sub_comm] using hdist)

/-- **Uniform asymptotic tail smallness for NL-DGL** (repaired version without contradiction or
wrong-sign discriminant/radius): for any `1 < δ`, `0 ≤ nldglDisc β δ g`, `0 ≤ R_v`,
`R_v ^ 2 ≤ nldglR1 β δ g`, `B ⊆ Metric.closedBall 0 R_v`, and `ξ > 0`, there exist `T ≥ 0` and
`M : ℕ` such that for all `v₀ ∈ B`, `t ≥ T`, and `K > M`, the `|n| ≥ 2K` tail of
`nldglSemigroup α β δ g t v₀` is at most `ξ`. -/
theorem nldgl_asymptotic_tail (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR1 : R_v ^ 2 ≤ nldglR1 β δ g) {B : Set (lp (fun _ : ℤ ↦ ℂ) 2)}
    (hB : B ⊆ Metric.closedBall 0 R_v) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ T ≥ 0, ∃ M : ℕ, ∀ v₀ ∈ B, ∀ ⦃t : ℝ⦄, T ≤ t → ∀ K : ℕ, M < K →
      ∑' n : ℤ, (if 2 * (K : ℤ) ≤ |n| then ‖nldglSemigroup α β δ g t v₀ n‖ ^ 2 else 0) ≤ ξ := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have ha : 0 < (δ - 1) / 2 := half_pos hδpos
  have h_tend := Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero ha
    (nldglR1 β δ g)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((tendsto_order.mp h_tend).2 (ξ / 3) (by positivity))
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
  let C₁ : ℝ := (8 * Real.sqrt (1 + α ^ 2) * nldglR1 β δ g +
    2 * Real.sqrt (1 + β ^ 2) * nldglR1 β δ g ^ 2) / (δ - 1)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (C₁ / (ξ / 3))
  have hcoef_pos : 0 < 4 / (δ - 1) ^ 2 := by positivity
  obtain ⟨M₂, hM₂⟩ := tsum_forcing_tail_lt g (ε := (ξ / 3) / (4 / (δ - 1) ^ 2)) (by positivity)
  refine ⟨T, hT_nonneg, max M₁ M₂, fun v₀ hv₀ t ht K hK ↦ ?_⟩
  have hv₀_ball : ‖v₀‖ ≤ R_v := by simpa [Metric.mem_closedBall, dist_zero_right] using hB hv₀
  have hv₀_sq : ‖v₀‖ ^ 2 ≤ R_v ^ 2 := (sq_le_sq₀ (norm_nonneg v₀) hRv0).mpr hv₀_ball
  have hv₀_R1 : ‖v₀‖ ^ 2 ≤ nldglR1 β δ g := hv₀_sq.trans hR1
  have hK1 : 1 ≤ K :=
    Nat.succ_le_of_lt ((Nat.zero_le M₁).trans_lt ((le_max_left M₁ M₂).trans_lt hK))
  have ht0 : 0 ≤ t := hT_nonneg.trans ht
  have h_tail := (tsum_tail_le_inner_tailWeightOp hK1 (nldglSemigroup α β δ g t v₀)).trans
    (nldgl_tailWeight_bound α β hδ g v₀ hD hv₀_R1 hK1 ht0)
  have hterm1 : ‖v₀‖ ^ 2 * Real.exp (-((δ - 1) / 2) * t) ≤ ξ / 3 := by
    have h1 : ‖v₀‖ ^ 2 * Real.exp (-((δ - 1) / 2) * t) ≤
        nldglR1 β δ g * Real.exp (-((δ - 1) / 2) * t) :=
      mul_le_mul_of_nonneg_right hv₀_R1 (Real.exp_pos _).le
    exact h1.trans (hT₀ t ((le_max_left T₀ 0).trans ht)).le
  have hterm2 :
      (8 * Real.sqrt (1 + α ^ 2) * nldglR1 β δ g +
        2 * Real.sqrt (1 + β ^ 2) * nldglR1 β δ g ^ 2) / ((δ - 1) * (K : ℝ)) ≤ ξ / 3 := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hM₁_lt_K : (M₁ : ℝ) < (K : ℝ) :=
      Nat.cast_lt.mpr ((le_max_left M₁ M₂).trans_lt hK)
    have hdiv_lt : C₁ / (ξ / 3) < (K : ℝ) := hM₁.trans hM₁_lt_K
    have hC₁_lt : C₁ < (K : ℝ) * (ξ / 3) := (div_lt_iff₀ (by positivity)).mp hdiv_lt
    have hdivK : C₁ / (K : ℝ) ≤ ξ / 3 := ((div_lt_iff₀ hK_pos).mpr (by linarith)).le
    have hEq : (8 * Real.sqrt (1 + α ^ 2) * nldglR1 β δ g +
        2 * Real.sqrt (1 + β ^ 2) * nldglR1 β δ g ^ 2) / ((δ - 1) * (K : ℝ)) = C₁ / (K : ℝ) := by
      dsimp only [C₁]
      rw [div_div]
    rwa [hEq]
  have hterm3 :
      (4 / (δ - 1) ^ 2) * ∑' n : ℤ, (if (K : ℤ) < |n| then ‖g n‖ ^ 2 else 0) ≤ ξ / 3 := by
    have hM₂_lt : M₂ < K := (le_max_right M₁ M₂).trans_lt hK
    have hlt := (lt_div_iff₀' hcoef_pos).mp (hM₂ K hM₂_lt)
    exact hlt.le
  linarith

end TailEstimate

/-! ### 2. Sequential Precompactness, Asymptotic Compactness, and Asymptotic Smoothness -/

section AsymptoticCompactness

/-- **Sequential precompactness on closed forward-invariant subsets inside `closedBall 0 R_v`**:
for any `1 < δ`, `0 ≤ nldglDisc β δ g`, `0 ≤ R_v`, `R_v ^ 2 ≤ nldglR1 β δ g`, and any closed
forward-invariant subset `C ⊆ Metric.closedBall 0 R_v`, every sequence
`restrictSemigroup (nldglSemigroup α β δ g) C hC_inv (t n) (x n)` with `t n → ∞` admits a
convergent subsequence in `C`. -/
theorem nldgl_restrict_seq_precompact (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR1 : R_v ^ 2 ≤ nldglR1 β δ g) {C : Set (lp (fun _ : ℤ ↦ ℂ) 2)}
    (hC_closed : IsClosed C) (hC_sub : C ⊆ Metric.closedBall 0 R_v)
    (hC_inv : IsForwardInvariant (nldglSemigroup α β δ g) C)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (x : ℕ → C) :
    ∃ a : C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto
        (fun n ↦ Dynamics.Semigroup.restrictSemigroup (nldglSemigroup α β δ g) C hC_inv
          (t (φ n)) (x (φ n)))
        atTop (𝓝 a) := by
  let z : ℕ → lp (fun _ : ℤ ↦ ℂ) 2 := fun n ↦
    (Dynamics.Semigroup.restrictSemigroup (nldglSemigroup α β δ g) C hC_inv (t n) (x n) :
      lp (fun _ : ℤ ↦ ℂ) 2)
  have hz_mem : ∀ n : ℕ, z n ∈ C := fun n ↦
    (Dynamics.Semigroup.restrictSemigroup (nldglSemigroup α β δ g) C hC_inv (t n) (x n)).2
  have hbdd : ∃ R : ℝ, ∀ n : ℕ, ‖z n‖ ≤ R := ⟨R_v, fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC_sub (hz_mem n)⟩
  have htails : ∀ ε > 0, ∃ N M : ℕ, ∀ n ≥ N,
      ∑' k : ℤ, (if (M : ℤ) < |k| then ‖z n k‖ ^ 2 else 0) ≤ ε := fun ε hε ↦ by
    obtain ⟨T, hT0, M₀, htail⟩ := nldgl_asymptotic_tail α β hδ g hD hRv0 hR1 hC_sub hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop T))
    let K : ℕ := M₀ + 1
    refine ⟨N, 2 * K, fun n hn ↦ ?_⟩
    have htn : T ≤ t n := hN n hn
    have ht_nn : 0 ≤ t n := hT0.trans htn
    have hz_eq : z n = nldglSemigroup α β δ g (t n) (x n).1 :=
      Dynamics.Semigroup.coe_restrictSemigroup_of_nonneg (nldglSemigroup α β δ g) C hC_inv ht_nn
        (x n)
    have h_tsum_le :
        ∑' k : ℤ, (if ((2 * K : ℕ) : ℤ) < |k| then ‖z n k‖ ^ 2 else 0) ≤
          ∑' k : ℤ, (if 2 * (K : ℤ) ≤ |k| then ‖z n k‖ ^ 2 else 0) := by
      have hs_lhs : Summable fun k : ℤ ↦
          if ((2 * K : ℕ) : ℤ) < |k| then ‖z n k‖ ^ 2 else 0 :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs <;> simp) (lpTwo_summable_norm_sq (z n))
      have hs_rhs : Summable fun k : ℤ ↦ if 2 * (K : ℤ) ≤ |k| then ‖z n k‖ ^ 2 else 0 :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs <;> simp) (lpTwo_summable_norm_sq (z n))
      refine hs_lhs.tsum_le_tsum (fun k ↦ ?_) hs_rhs
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        exact h2 (by exact_mod_cast h1.le)
      · positivity
      · exact le_rfl
    refine h_tsum_le.trans ?_
    rw [hz_eq]
    exact htail (x n).1 (x n).2 htn K (Nat.lt_succ_self M₀)
  obtain ⟨a₀, φ, hφ, hlim⟩ := lpTwo_isSeqPrecompact_of_bdd_of_uniform_tails hbdd htails
  have ha₀ : a₀ ∈ C := hC_closed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ hz_mem (φ n))
  refine ⟨⟨a₀, ha₀⟩, φ, hφ, ?_⟩
  exact tendsto_subtype_rng.mpr hlim

private lemma isAsymptoticallyCompact_restrictSemigroup_of_subset (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR1 : R_v ^ 2 ≤ nldglR1 β δ g) {C : Set (lp (fun _ : ℤ ↦ ℂ) 2)}
    (hC_closed : IsClosed C) (hC_sub : C ⊆ Metric.closedBall 0 R_v)
    (hC_inv : IsForwardInvariant (nldglSemigroup α β δ g) C) :
    Dynamics.Semigroup.IsAsymptoticallyCompact
      (Dynamics.Semigroup.restrictSemigroup (nldglSemigroup α β δ g) C hC_inv) := by
  let S_C := Dynamics.Semigroup.restrictSemigroup (nldglSemigroup α β δ g) C hC_inv
  have h_seq : ∀ (t : ℕ → ℝ), Tendsto t atTop atTop → ∀ (x : ℕ → C),
      (∀ n, x n ∈ (Set.univ : Set C)) →
      ∃ a : C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ S_C (t (φ n)) (x (φ n))) atTop (𝓝 a) :=
    fun _ ht x _ ↦
      nldgl_restrict_seq_precompact α β hδ g hD hRv0 hR1 hC_closed hC_sub hC_inv ht x
  refine ⟨omegaLimit atTop S_C Set.univ,
    Dynamics.Semigroup.isCompact_omegaLimit_of_seq_compact h_seq, fun D _ ↦ ?_⟩
  exact (Dynamics.Semigroup.uniformlyAttracts_omegaLimit_of_seq_compact h_seq).mono_right
    (Set.subset_univ D)

/-- **Asymptotic compactness of the restricted NL-DGL semigroup on `Metric.closedBall 0 R_v`**:
for `1 < δ`, `0 ≤ nldglDisc β δ g`, `0 ≤ R_v`, `nldglR2 β δ g ≤ R_v ^ 2`, and
`R_v ^ 2 ≤ nldglR1 β δ g`, `restrictSemigroup (nldglSemigroup α β δ g) (Metric.closedBall 0 R_v)`
is asymptotically compact. -/
theorem isAsymptoticallyCompact_restrictSemigroup_nldgl (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 ≤ nldglR1 β δ g) :
    Dynamics.Semigroup.IsAsymptoticallyCompact
      (Dynamics.Semigroup.restrictSemigroup (nldglSemigroup α β δ g) (Metric.closedBall 0 R_v)
        (isForwardInvariant_closedBall_nldglSemigroup α β hδ g hD hR2 hR1)) :=
  isAsymptoticallyCompact_restrictSemigroup_of_subset α β hδ g hD hRv0 hR1
    Metric.isClosed_closedBall Subset.rfl
    (isForwardInvariant_closedBall_nldglSemigroup α β hδ g hD hR2 hR1)

/-- **Asymptotic smoothness on the eventual invariant core for NL-DGL**: under `1 < δ`,
`0 ≤ nldglDisc β δ g`, `0 ≤ R_v`, `nldglR2 β δ g ≤ R_v ^ 2`, and `R_v ^ 2 ≤ nldglR1 β δ g`,
the restricted semigroup on `eventualInvariantCore (nldglSemigroup α β δ g) (closedBall 0 R_v) 0`
is asymptotically smooth. -/
theorem isAsymptoticallySmooth_eventualInvariantCore_nldgl (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 ≤ nldglR1 β δ g) :
    Dynamics.Semigroup.IsAsymptoticallySmooth
      (Dynamics.Semigroup.restrictSemigroup (nldglSemigroup α β δ g)
        (Dynamics.Semigroup.eventualInvariantCore (nldglSemigroup α β δ g)
          (Metric.closedBall 0 R_v) 0)
        (Dynamics.Semigroup.isForwardInvariant_eventualInvariantCore_of_isSemiflowOn
          (isSemiflowOn_closedBall_nldglSemigroup α β hδ g hD hR1)
          Metric.isClosed_closedBall le_rfl
          (isForwardInvariant_closedBall_nldglSemigroup α β hδ g hD hR2 hR1))) :=
  Dynamics.Semigroup.isAsymptoticallySmooth_of_isAsymptoticallyCompact
    (isAsymptoticallyCompact_restrictSemigroup_of_subset α β hδ g hD hRv0 hR1
      (Dynamics.Semigroup.isClosed_eventualInvariantCore (nldglSemigroup α β δ g)
        (Metric.closedBall 0 R_v) 0)
      (Dynamics.Semigroup.eventualInvariantCore_subset Metric.isClosed_closedBall
        (isForwardInvariant_closedBall_nldglSemigroup α β hδ g hD hR2 hR1))
      (Dynamics.Semigroup.isForwardInvariant_eventualInvariantCore_of_isSemiflowOn
        (isSemiflowOn_closedBall_nldglSemigroup α β hδ g hD hR1)
        Metric.isClosed_closedBall le_rfl
        (isForwardInvariant_closedBall_nldglSemigroup α β hδ g hD hR2 hR1)))

end AsymptoticCompactness

/-! ### 3. Restricted Compact Global Attractor for NL-DGL and Structure Results -/

section RestrictedAttractor

/-- The restricted compact global attractor $\mathcal{A}_v = \omega(\overline{B}(0, R_v))$ of the
NL-DGL semiflow `DiscreteGL.nldglSemigroup α β δ g` on `Metric.closedBall 0 R_v`. -/
def nldglRestrictedAttractor (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) (R_v : ℝ) :
    Set (lp (fun _ : ℤ ↦ ℂ) 2) :=
  omegaLimit Filter.atTop (nldglSemigroup α β δ g) (Metric.closedBall 0 R_v)

/-- Definitional formula for `DiscreteGL.nldglRestrictedAttractor`. -/
theorem nldglRestrictedAttractor_def (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) (R_v : ℝ) :
    nldglRestrictedAttractor α β δ g R_v =
      omegaLimit Filter.atTop (nldglSemigroup α β δ g) (Metric.closedBall 0 R_v) :=
  rfl

/-- **Existence of the restricted compact global attractor for NL-DGL**: for `1 < δ`,
`0 ≤ nldglDisc β δ g`, `0 ≤ R_v`, `nldglR2 β δ g ≤ R_v ^ 2`, and `R_v ^ 2 ≤ nldglR1 β δ g`,
`DiscreteGL.nldglRestrictedAttractor α β δ g R_v` is a compact global attractor of
`DiscreteGL.nldglSemigroup α β δ g` relative to `Metric.closedBall 0 R_v`. -/
theorem isCompactGlobalAttractorOn_nldglRestrictedAttractor (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 ≤ nldglR1 β δ g) :
    Dynamics.Semigroup.IsCompactGlobalAttractorOn (nldglSemigroup α β δ g)
      (Metric.closedBall 0 R_v) (nldglRestrictedAttractor α β δ g R_v) := by
  rw [nldglRestrictedAttractor_def]
  exact Dynamics.Semigroup.isCompactGlobalAttractorOn_omegaLimit_of_eventualInvariantCore
    (isSemiflowOn_closedBall_nldglSemigroup α β hδ g hD hR1)
    Metric.isBounded_closedBall Metric.isClosed_closedBall le_rfl
    (isForwardInvariant_closedBall_nldglSemigroup α β hδ g hD hR2 hR1)
    (isAsymptoticallySmooth_eventualInvariantCore_nldgl α β hδ g hD hRv0 hR2 hR1)

/-- **Uniqueness of the restricted compact global attractor for NL-DGL**: any compact global
attractor `A` of `DiscreteGL.nldglSemigroup α β δ g` relative to `Metric.closedBall 0 R_v` equals
`DiscreteGL.nldglRestrictedAttractor α β δ g R_v`. -/
theorem nldglRestrictedAttractor_eq_of_isCompactGlobalAttractorOn (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 ≤ nldglR1 β δ g)
    {A : Set (lp (fun _ : ℤ ↦ ℂ) 2)}
    (hA : Dynamics.Semigroup.IsCompactGlobalAttractorOn (nldglSemigroup α β δ g)
      (Metric.closedBall 0 R_v) A) :
    nldglRestrictedAttractor α β δ g R_v = A :=
  (isCompactGlobalAttractorOn_nldglRestrictedAttractor α β hδ g hD hRv0 hR2 hR1)
    |>.eq_of_isCompactGlobalAttractorOn hA

/-- `DiscreteGL.nldglRestrictedAttractor α β δ g R_v` is nonempty under `1 < δ`,
`0 ≤ nldglDisc β δ g`, `0 ≤ R_v`, `nldglR2 β δ g ≤ R_v ^ 2`, and `R_v ^ 2 ≤ nldglR1 β δ g`. -/
theorem nldglRestrictedAttractor_nonempty (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 ≤ nldglR1 β δ g) :
    (nldglRestrictedAttractor α β δ g R_v).Nonempty :=
  (isCompactGlobalAttractorOn_nldglRestrictedAttractor α β hδ g hD hRv0 hR2 hR1).nonempty
    ⟨0, Metric.mem_closedBall_self hRv0⟩

/-- `DiscreteGL.nldglRestrictedAttractor α β δ g R_v` is connected in
$\ell^2(\mathbb{Z}, \mathbb{C})$ under `1 < δ`, `0 ≤ nldglDisc β δ g`, `0 ≤ R_v`,
`nldglR2 β δ g ≤ R_v ^ 2`, and `R_v ^ 2 ≤ nldglR1 β δ g`. -/
theorem isConnected_nldglRestrictedAttractor (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 ≤ nldglR1 β δ g) :
    IsConnected (nldglRestrictedAttractor α β δ g R_v) :=
  (isCompactGlobalAttractorOn_nldglRestrictedAttractor α β hδ g hD hRv0 hR2 hR1).isConnected
    ⟨⟨0, Metric.mem_closedBall_self hRv0⟩,
      (convex_closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) R_v).isPreconnected⟩
    (eventually_ge_atTop (0 : ℝ) |>.mono fun _ ht ↦
      (isSemiflowOn_closedBall_nldglSemigroup α β hδ g hD hR1).continuousOn ht)

/-- **Confinement inside every Riccati absorbing ball**: under `1 < δ`, `0 < nldglDisc β δ g`,
`R_v ^ 2 < nldglR1 β δ g`, `0 ≤ ρtilde`, and `nldglR2 β δ g < ρtilde ^ 2`, the restricted attractor
`DiscreteGL.nldglRestrictedAttractor α β δ g R_v` is contained in `Metric.closedBall 0 ρtilde`. -/
theorem nldglRestrictedAttractor_subset_closedBall_absorbing (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g) {R_v : ℝ}
    (hR1 : R_v ^ 2 < nldglR1 β δ g) {ρtilde : ℝ} (hρ0 : 0 ≤ ρtilde)
    (hρ2 : nldglR2 β δ g < ρtilde ^ 2) :
    nldglRestrictedAttractor α β δ g R_v ⊆ Metric.closedBall 0 ρtilde := by
  let t₀ : ℝ := riccatiAbsorbTime (δ - 1) (2 * Real.sqrt (1 + β ^ 2)) (‖g‖ ^ 2 / (δ - 1))
    (R_v ^ 2) (ρtilde ^ 2)
  have ht₀ : 0 ≤ t₀ := riccatiAbsorbTime_nonneg _ _ _ _ _
  have h_tail :
      Dynamics.Semigroup.tailOrbit (nldglSemigroup α β δ g) (Metric.closedBall 0 R_v) t₀ ⊆
        Metric.closedBall 0 ρtilde := by
    intro y hy
    rcases Dynamics.Semigroup.mem_tailOrbit_iff.mp hy with ⟨τ, hτ, v₀, hv₀, rfl⟩
    exact nldglSemigroup_mapsTo_closedBall_of_absorbing_time α β hδ g hD hR1 hρ0 hρ2 hτ hv₀
  rw [nldglRestrictedAttractor_def]
  exact (Dynamics.Semigroup.omegaLimit_subset_closure_tailOrbit _ _ ht₀).trans
    (closure_minimal h_tail Metric.isClosed_closedBall)

/-- **Sharp confinement inside $\overline{B}(0, \sqrt{R_2})$**: under `1 < δ`,
`0 < nldglDisc β δ g`, and `R_v ^ 2 < nldglR1 β δ g`, every element of
`DiscreteGL.nldglRestrictedAttractor α β δ g R_v` has norm at most
`Real.sqrt (nldglR2 β δ g)`. -/
theorem nldglRestrictedAttractor_subset_sqrt_R2 (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g) {R_v : ℝ}
    (hR1 : R_v ^ 2 < nldglR1 β δ g) :
    nldglRestrictedAttractor α β δ g R_v ⊆ Metric.closedBall 0 (Real.sqrt (nldglR2 β δ g)) := by
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  have hR2_nn : 0 ≤ nldglR2 β δ g := nldglR2_nonneg β hδ g
  have hsq : ‖v‖ ^ 2 ≤ nldglR2 β δ g := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ρtilde : ℝ := Real.sqrt (nldglR2 β δ g + ε)
    have hρ_sq : ρtilde ^ 2 = nldglR2 β δ g + ε := Real.sq_sqrt (by linarith)
    have hv_ball := nldglRestrictedAttractor_subset_closedBall_absorbing α β hδ g hD hR1
      (Real.sqrt_nonneg _) (by linarith) hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv_ball
    have hv_sq := (sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg _)).mpr hv_ball
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- **Basin-radius independence of the restricted attractor**: under `1 < δ`,
`0 < nldglDisc β δ g`, `0 ≤ r`, `r ≤ R`, `nldglR2 β δ g ≤ r ^ 2`, and `R ^ 2 < nldglR1 β δ g`,
the restricted attractors on `Metric.closedBall 0 r` and `Metric.closedBall 0 R` coincide. -/
theorem nldglRestrictedAttractor_eq_of_radius_le (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g) {r R : ℝ} (hr0 : 0 ≤ r)
    (hrR : r ≤ R) (hr2 : nldglR2 β δ g ≤ r ^ 2) (hR1 : R ^ 2 < nldglR1 β δ g) :
    nldglRestrictedAttractor α β δ g r = nldglRestrictedAttractor α β δ g R := by
  have hR0 : 0 ≤ R := hr0.trans hrR
  have hR2 : nldglR2 β δ g ≤ R ^ 2 := hr2.trans ((sq_le_sq₀ hr0 hR0).mpr hrR)
  have hA_R := isCompactGlobalAttractorOn_nldglRestrictedAttractor α β hδ g hD.le hR0 hR2 hR1.le
  have hsub_r : nldglRestrictedAttractor α β δ g R ⊆ Metric.closedBall 0 r := by
    refine (nldglRestrictedAttractor_subset_sqrt_R2 α β hδ g hD hR1).trans ?_
    exact Metric.closedBall_subset_closedBall (Real.sqrt_le_iff.mpr ⟨hr0, hr2⟩)
  have h_att_r : Dynamics.Semigroup.IsCompactGlobalAttractorOn (nldglSemigroup α β δ g)
      (Metric.closedBall 0 r) (nldglRestrictedAttractor α β δ g R) :=
    ⟨hsub_r, hA_R.isCompact, hA_R.isStrictlyInvariant,
      hA_R.uniformlyAttracts_of_subset (Metric.closedBall_subset_closedBall hrR)⟩
  exact nldglRestrictedAttractor_eq_of_isCompactGlobalAttractorOn α β hδ g hD.le hr0 hr2
    (((sq_le_sq₀ hr0 hR0).mpr hrR).trans hR1.le) h_att_r

/-- **Zero-forcing reduction**: when `g = 0`, `1 < δ`, `0 ≤ R_v`, and
`R_v ^ 2 < nldglR1 β δ 0`, the restricted attractor collapses to `{0}`. -/
theorem nldglRestrictedAttractor_zero_eq_singleton (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    {R_v : ℝ} (hRv0 : 0 ≤ R_v) (hR1 : R_v ^ 2 < nldglR1 β δ 0) :
    nldglRestrictedAttractor α β δ 0 R_v = {0} := by
  have hD : 0 < nldglDisc β δ 0 := by
    rw [nldglDisc_pos_iff β hδ 0, norm_zero, zero_pow two_ne_zero, mul_zero]
    have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
    positivity
  have hR2_zero : nldglR2 β δ 0 = 0 := by
    rw [nldglR2_def, riccatiR2_def, norm_zero, zero_pow two_ne_zero, zero_div,
      riccatiDisc_zero_right, Real.sqrt_sq (sub_pos.mpr hδ).le, sub_self, zero_div]
  have hsub : nldglRestrictedAttractor α β δ 0 R_v ⊆ {0} := by
    have h := nldglRestrictedAttractor_subset_sqrt_R2 α β hδ 0 hD hR1
    rwa [hR2_zero, Real.sqrt_zero, Metric.closedBall_zero] at h
  have hne := nldglRestrictedAttractor_nonempty α β hδ 0 hD.le hRv0
    (hR2_zero.symm ▸ sq_nonneg R_v) hR1.le
  exact hne.subset_singleton_iff.mp hsub

private lemma nldglRestrictedAttractor_ne_singleton_zero (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    {g : lp (fun _ : ℤ ↦ ℂ) 2} (hg : g ≠ 0) (hD : 0 ≤ nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 ≤ nldglR1 β δ g) :
    nldglRestrictedAttractor α β δ g R_v ≠ {0} := by
  intro h_eq
  have h_inv :=
    (isCompactGlobalAttractorOn_nldglRestrictedAttractor α β hδ g hD hRv0 hR2 hR1)
      |>.isStrictlyInvariant
  rw [h_eq] at h_inv
  have h_zero_sol : ∀ t : ℝ, 0 ≤ t → nldglSemigroup α β δ g t 0 = 0 := fun t ht ↦ by
    have himg := Dynamics.Semigroup.isStrictlyInvariant_iff.mp h_inv ht
    have hmem : nldglSemigroup α β δ g t 0 ∈ ({0} : Set (lp (fun _ : ℤ ↦ ℂ) 2)) := by
      rw [← himg]
      exact ⟨0, Set.mem_singleton 0, rfl⟩
    exact Set.mem_singleton_iff.mp hmem
  have hR1_nn : ‖(0 : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 ≤ nldglR1 β δ g := by
    rw [norm_zero, zero_pow two_ne_zero]
    exact (nldglR1_pos β hδ g).le
  have hsol := isGlobalForwardODESol_nldglSemigroup α β hδ g 0 hD hR1_nn
  have hd_zero : HasDerivWithinAt (fun t ↦ nldglSemigroup α β δ g t 0) 0 (Set.Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : lp (fun _ : ℤ ↦ ℂ) 2)).congr
      ?_ (h_zero_sol 0 le_rfl)
    intro s hs
    exact h_zero_sol s hs
  have hd_op : HasDerivWithinAt (fun t ↦ nldglSemigroup α β δ g t 0)
      (nldglOp α β δ g 0) (Set.Ici 0) 0 := by
    have hd := hsol.hasDerivWithinAt (le_rfl : (0 : ℝ) ≤ 0)
    rwa [nldglSemigroup_zero] at hd
  have huniq : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 :=
    uniqueDiffOn_Ici 0 0 le_rfl
  have heq : nldglOp α β δ g 0 = 0 := by
    rw [← hd_op.derivWithin huniq, hd_zero.derivWithin huniq]
  have hop0 : nldglOp α β δ g 0 = g := by
    ext n
    rw [nldglOp_apply_apply]
    simp
  rw [hop0] at heq
  exact hg heq

/-- **Active nonzero-forcing restricted attractor witness**: for `α = 0`, `β = 1`, `δ = 2`,
`g = ((1 / 4 : ℝ) : ℂ) • lp.single 2 0 1`, and
`R_v = Real.sqrt ((nldglR2 1 2 g + nldglR1 1 2 g) / 2)`, `nldglRestrictedAttractor 0 1 2 g R_v`
is a nonempty, connected compact global attractor relative to `Metric.closedBall 0 R_v`,
contained in `Metric.closedBall 0 (Real.sqrt (nldglR2 1 2 g))`, and strictly distinct from `{0}`. -/
theorem nldglRestrictedAttractor_nonzero_forcing_witness :
    let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 4 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
    let R_v : ℝ := Real.sqrt ((nldglR2 1 2 g + nldglR1 1 2 g) / 2)
    Dynamics.Semigroup.IsCompactGlobalAttractorOn (nldglSemigroup 0 1 2 g)
      (Metric.closedBall 0 R_v) (nldglRestrictedAttractor 0 1 2 g R_v) ∧
      IsConnected (nldglRestrictedAttractor 0 1 2 g R_v) ∧
      (nldglRestrictedAttractor 0 1 2 g R_v).Nonempty ∧
      nldglRestrictedAttractor 0 1 2 g R_v ⊆ Metric.closedBall 0 (Real.sqrt (nldglR2 1 2 g)) ∧
      nldglRestrictedAttractor 0 1 2 g R_v ≠ {0} := by
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 4 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  let R_v : ℝ := Real.sqrt ((nldglR2 1 2 g + nldglR1 1 2 g) / 2)
  have hg_norm : ‖g‖ = 1 / 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      lp.norm_single (by norm_num), norm_one, mul_one]
  have hg_ne : g ≠ 0 := by
    intro h
    rw [h, norm_zero] at hg_norm
    norm_num at hg_norm
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hD : 0 < nldglDisc 1 2 g := by
    rw [nldglDisc_pos_iff 1 one_lt_two g, hg_norm]
    norm_num
    nlinarith
  have hR2_pos : 0 < nldglR2 1 2 g := nldglR2_pos 1 one_lt_two hg_ne
  have hR2_lt_R1 : nldglR2 1 2 g < nldglR1 1 2 g := nldglR2_lt_nldglR1 1 2 g hD
  have hRv0 : 0 ≤ R_v := Real.sqrt_nonneg _
  have hRv_sq : R_v ^ 2 = (nldglR2 1 2 g + nldglR1 1 2 g) / 2 :=
    Real.sq_sqrt (by linarith)
  have hR2_le : nldglR2 1 2 g ≤ R_v ^ 2 := by linarith
  have hR1_lt : R_v ^ 2 < nldglR1 1 2 g := by linarith
  exact ⟨isCompactGlobalAttractorOn_nldglRestrictedAttractor 0 1 one_lt_two g hD.le hRv0
      hR2_le hR1_lt.le,
    isConnected_nldglRestrictedAttractor 0 1 one_lt_two g hD.le hRv0 hR2_le hR1_lt.le,
    nldglRestrictedAttractor_nonempty 0 1 one_lt_two g hD.le hRv0 hR2_le hR1_lt.le,
    nldglRestrictedAttractor_subset_sqrt_R2 0 1 one_lt_two g hD hR1_lt,
    nldglRestrictedAttractor_ne_singleton_zero 0 1 one_lt_two hg_ne hD.le hRv0 hR2_le hR1_lt.le⟩

end RestrictedAttractor

end Papers.arxiv_2104_00338

end
