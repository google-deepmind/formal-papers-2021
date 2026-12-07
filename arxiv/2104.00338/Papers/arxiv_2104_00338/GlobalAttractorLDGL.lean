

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
# Global Attractor for the Local Discrete Ginzburg–Landau Equation (L-DGL)

This module establishes asymptotic tail decay, sequential precompactness, asymptotic compactness,
asymptotic smoothness, and existence, uniqueness, connectedness, and sharp absorbing-ball bounds of
the compact global attractor on $\ell^2(\mathbb{Z}, \mathbb{C})$ for the local discrete
Ginzburg–Landau equation (L-DGL), corresponding to Section 3.2 of
`GLEv27_NonlinearAnalysis.tex`.

## Main declarations

* `DiscreteGL.ldgl_tailWeight_bound`: explicit tail-ramp exponential decay, commutator, and
  forcing-tail estimate for
  `⟪tailWeightOp K (ldglSemigroup α β δ g t u₀), ldglSemigroup α β δ g t u₀⟫_ℝ`.
* `DiscreteGL.ldgl_asymptotic_tail`: uniform asymptotic $\ell^2$ tail decay on bounded sets for
  `DiscreteGL.ldglSemigroup` (`1 < δ`).
* `DiscreteGL.ldgl_seq_precompact`: sequential precompactness of L-DGL asymptotic trajectories
  $S_u(t_n) u_n^0$ ($t_n \to \infty$, $u_n^0 \in B$).
* `DiscreteGL.isAsymptoticallyCompact_ldglSemigroup`: asymptotic compactness of
  `DiscreteGL.ldglSemigroup` on $\ell^2(\mathbb{Z}, \mathbb{C})$.
* `DiscreteGL.isAsymptoticallySmooth_ldglSemigroup`: asymptotic smoothness of
  `DiscreteGL.ldglSemigroup` on $\ell^2(\mathbb{Z}, \mathbb{C})$.
* `DiscreteGL.ldglGlobalAttractor`, `DiscreteGL.ldglGlobalAttractor_def`: canonical global
  attractor $\mathcal{A}_u = \omega(\overline{B}(0, \rho + 1))$ for L-DGL.
* `DiscreteGL.isCompactGlobalAttractor_ldglGlobalAttractor`: existence of the compact global
  attractor for `DiscreteGL.ldglSemigroup` under `1 < δ`.
* `DiscreteGL.ldglGlobalAttractor_eq_of_isCompactGlobalAttractor`,
  `DiscreteGL.ldglGlobalAttractor_eq_omegaLimit_of_absorbing`,
  `DiscreteGL.ldglGlobalAttractor_subset_closedBall`,
  `DiscreteGL.ldglGlobalAttractor_subset_absorbRadius`,
  `DiscreteGL.isConnected_ldglGlobalAttractor`, `DiscreteGL.ldglGlobalAttractor_nonempty`,
  `DiscreteGL.ldglGlobalAttractor_zero_eq_singleton`,
  `DiscreteGL.ldglGlobalAttractor_nonzero_forcing_witness`: uniqueness, $\omega$-limit
  characterization, absorbing-ball inclusions, connectedness, nonemptiness, zero-forcing collapse,
  and an active nonzero-forcing non-triviality witness.

## Source correspondence

`GLEv27_NonlinearAnalysis.tex`, Section 3.2:
- `\label{Lemma:asymtailgamma}` (line 1069): `DiscreteGL.ldgl_asymptotic_tail` (proved via the
  ramp-cutoff estimate `DiscreteGL.ldgl_tailWeight_bound`).
- `\label{Proposition:asymcompgamma}` (line 1114):
  `DiscreteGL.isAsymptoticallyCompact_ldglSemigroup` (via `DiscreteGL.ldgl_seq_precompact`).
- `\label{Theorem:attractorDNLS1}` (line 1155):
  `DiscreteGL.isCompactGlobalAttractor_ldglGlobalAttractor`, with uniqueness, connectedness, and
  absorbing-ball inclusion $\mathcal{A}_u \subset \mathcal{B}_{u,0}$.

## Formalization Notes

1. **Missing `1 < δ` hypothesis and commutator gap in `\label{Lemma:asymtailgamma}`**
   (`GLEv27_NonlinearAnalysis.tex`, lines 1069–1106): The local statement of `Lemma:asymtailgamma`
   omits the dissipative condition `1 < δ` (inherited from `Lemma:asymboundgamma`), while
   `Lemma:asymboundgamma` unnecessarily restricts to `β > 0`. Furthermore, the source proof drops
   lattice-coupling terms along an arbitrary index subsequence without a cutoff commutator bound.
   Here we require `1 < δ` for all `α, β : ℝ` and prove `DiscreteGL.ldgl_asymptotic_tail`
   rigorously via the piecewise-linear ramp `tailWeightOp K` (`DiscreteGL.ldgl_tailWeight_bound`).
2. **Cross-reference typo before `\label{Theorem:attractorDNLS1}`**
   (`GLEv27_NonlinearAnalysis.tex`, line 1152): The source cites
   `Proposition~\ref{Proposition:asymcompmu}` (the NL-DGL proposition) instead of
   `Proposition~\ref{Proposition:asymcompgamma}` (the L-DGL proposition).
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2104_00338

/-! ### 1. Tail-Ramp Energy Estimate, Asymptotic Tail Decay, and Precompactness -/

section AsymptoticCompactness

private lemma exists_tsum_tail_le (u : lp (fun _ : ℤ ↦ ℂ) 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ K : ℕ, M ≤ K → ∑' n : ℤ, (if (K : ℤ) < |n| then ‖u n‖ ^ 2 else 0) ≤ ε := by
  have hs : Summable fun n : ℤ ↦ ‖u n‖ ^ 2 := lpTwo_summable_norm_sq u
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hs.hasSum) ε hε)
  refine ⟨s₀.sup Int.natAbs, fun K hK ↦ ?_⟩
  let sK : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hs₀_sub : s₀ ⊆ sK := fun n hn ↦ by
    rw [Finset.mem_Icc, ← abs_le]
    have h1 : (n.natAbs : ℤ) ≤ (K : ℤ) := Int.ofNat_le.mpr ((Finset.le_sup hn).trans hK)
    simpa [Int.natCast_natAbs] using h1
  have hdist := hs₀ sK hs₀_sub
  have hsum_le : ∑ n ∈ sK, ‖u n‖ ^ 2 ≤ ∑' n : ℤ, ‖u n‖ ^ 2 :=
    hs.sum_le_tsum sK (fun _ _ ↦ sq_nonneg _)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsum_le), neg_sub] at hdist
  have hs_in : Summable fun n : ℤ ↦ if |n| ≤ (K : ℤ) then ‖u n‖ ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp) hs
  have hs_out : Summable fun n : ℤ ↦ if (K : ℤ) < |n| then ‖u n‖ ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp) hs
  have hsplit : (∑' n : ℤ, ‖u n‖ ^ 2) =
      (∑' n : ℤ, if |n| ≤ (K : ℤ) then ‖u n‖ ^ 2 else 0) +
        ∑' n : ℤ, if (K : ℤ) < |n| then ‖u n‖ ^ 2 else 0 := by
    rw [← hs_in.tsum_add hs_out]
    congr 1 with n
    by_cases h : |n| ≤ (K : ℤ)
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hfin : (∑' n : ℤ, if |n| ≤ (K : ℤ) then ‖u n‖ ^ 2 else 0) = ∑ n ∈ sK, ‖u n‖ ^ 2 := by
    rw [tsum_eq_sum (s := sK) fun n hn ↦ ?_]
    · exact Finset.sum_congr rfl fun n hn ↦ by simp [abs_le.mpr (Finset.mem_Icc.mp hn)]
    · have hnot : ¬(|n| ≤ (K : ℤ)) := fun h ↦ hn (Finset.mem_Icc.mpr (abs_le.mp h))
      simp [hnot]
  linarith

/-- Explicit tail-ramp bound for `DiscreteGL.ldglSemigroup`: for `1 < δ`, `1 ≤ K`, `R ≥ 0`,
`u₀ ∈ Metric.closedBall 0 R`, and `0 ≤ t`,
$\mathrm{Re}\langle \mathrm{tailWeightOp}\,K\,(S_u(t)u^0), S_u(t)u^0\rangle_{\ell^2} \le
R^2 e^{-(\delta - 1)t} +
\frac{4\sqrt{1+\alpha^2}\max(R^2, \|g\|^2/(\delta-1)^2)}{(\delta-1)K} +
\frac{1}{(\delta-1)^2}\sum_{|n| > K} |g_n|^2$. -/
theorem ldgl_tailWeight_bound (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) {K : ℕ} (hK : 1 ≤ K) {R : ℝ} (hR : 0 ≤ R)
    {u₀ : lp (fun _ : ℤ ↦ ℂ) 2} (hu₀ : u₀ ∈ Metric.closedBall 0 R) {t : ℝ} (ht : 0 ≤ t) :
    ⟪tailWeightOp K (ldglSemigroup α β δ g t u₀), ldglSemigroup α β δ g t u₀⟫_ℝ ≤
      R ^ 2 * Real.exp (-(δ - 1) * t) +
        (4 * Real.sqrt (1 + α ^ 2) * max (R ^ 2) (‖g‖ ^ 2 / (δ - 1) ^ 2)) /
          ((δ - 1) * (K : ℝ)) +
        (∑' n : ℤ, if (K : ℤ) < |n| then ‖g n‖ ^ 2 else 0) / (δ - 1) ^ 2 := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2 := fun s ↦ ldglSemigroup α β δ g s u₀
  let φ : ℝ → ℝ := fun s ↦ ⟪tailWeightOp K (u s), u s⟫_ℝ
  let φ' : ℝ → ℝ := fun s ↦
    2 * ⟪dglLinearOp α (u s), tailWeightOp K (u s)⟫_ℝ +
      2 * (1 - δ) * ⟪tailWeightOp K (u s), u s⟫_ℝ -
      2 * 1 * ∑' n : ℤ, tailWeight K n * ‖u s n‖ ^ 4 -
      0 * ∑' n : ℤ, tailWeight K n *
        ((((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖u s n‖ ^ 2 : ℂ) * (u s (n + 1) + u s (n - 1)))) * starRingEnd ℂ (u s n)).re +
      2 * ⟪g, tailWeightOp K (u s)⟫_ℝ
  have hu_loc : ODE.IsLocalForwardODESol (salernoOp α β 1 0 δ g) Set.univ u₀ t u := by
    simpa only [ldglOp_def] using (isGlobalForwardODESol_ldglSemigroup α β δ g u₀).restrict_Icc ht
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
    ((tailWeightOp K).continuous.continuousOn.comp hu_loc.continuousOn
      (Set.mapsTo_univ _ _)).inner hu_loc.continuousOn
  have hφ_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt φ (φ' s) s := fun s hs ↦
    (hasDerivWithinAt_tailWeight_salernoOp α β 1 0 δ K g u₀ hu_loc
      (Set.Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hu₀_norm : ‖u₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₀
  have hu₀_sq : ‖u₀‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg u₀) hR).mpr hu₀_norm
  let C : ℝ := max (R ^ 2) (‖g‖ ^ 2 / (δ - 1) ^ 2)
  let gTail : ℝ := ∑' n : ℤ, if (K : ℤ) < |n| then ‖g n‖ ^ 2 else 0
  let b : ℝ := (4 * Real.sqrt (1 + α ^ 2) * C) / (K : ℝ) + gTail / (δ - 1)
  have hineq : ∀ s ∈ Set.Ioo 0 t, φ' s + (δ - 1) * φ s ≤ b := fun s hs ↦ by
    have hus_sq : ‖u s‖ ^ 2 ≤ C :=
      (norm_sq_ldglSemigroup_le_max α β hδ g u₀ hs.1.le).trans (max_le_max_right _ hu₀_sq)
    have hcomm : ⟪dglLinearOp α (u s), tailWeightOp K (u s)⟫_ℝ ≤
        (2 * Real.sqrt (1 + α ^ 2) / (K : ℝ)) * C :=
      (inner_dglLinearOp_tailWeightOp_le α hK (u s)).trans
        (mul_le_mul_of_nonneg_left hus_sq (by positivity))
    have hquart : 0 ≤ ∑' n : ℤ, tailWeight K n * ‖u s n‖ ^ 4 :=
      tsum_nonneg fun _ ↦ mul_nonneg (tailWeight_nonneg K _) (by positivity)
    have hforc := inner_forcing_tailWeightOp_le K g (u s) hδpos
    have hforc2 : 2 * ⟪g, tailWeightOp K (u s)⟫_ℝ ≤ (δ - 1) * φ s + gTail / (δ - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hforc zero_le_two
      have h2 : 2 * (((δ - 1) / 2) * φ s + (1 / (2 * (δ - 1))) * gTail) =
          (δ - 1) * φ s + gTail / (δ - 1) := by
        field_simp [hδpos.ne']
      exact h1.trans_eq h2
    have hcomm2 : 2 * ⟪dglLinearOp α (u s), tailWeightOp K (u s)⟫_ℝ ≤
        (4 * Real.sqrt (1 + α ^ 2) * C) / (K : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hcomm zero_le_two
      have h2 : 2 * ((2 * Real.sqrt (1 + α ^ 2) / (K : ℝ)) * C) =
          (4 * Real.sqrt (1 + α ^ 2) * C) / (K : ℝ) := by ring
      exact h1.trans_eq h2
    dsimp only [φ', φ, b]
    linarith
  have hgr := scalar_gronwall_le_of_deriv_add_mul_le hφ_cont hφ_deriv hineq hδpos.ne' t
    ⟨ht, le_rfl⟩
  have hφ0 : φ 0 ≤ R ^ 2 := by
    have hu0 : u 0 = u₀ := ldglSemigroup_zero α β δ g u₀
    have hcs : ⟪tailWeightOp K u₀, u₀⟫_ℝ ≤ ‖tailWeightOp K u₀‖ * ‖u₀‖ := real_inner_le_norm _ _
    have hnorm : ‖tailWeightOp K u₀‖ * ‖u₀‖ ≤ ‖u₀‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right (norm_tailWeightOp_le K u₀) (norm_nonneg u₀)
      simpa only [sq] using h1
    dsimp only [φ]
    rw [hu0]
    exact (hcs.trans hnorm).trans hu₀_sq
  have hgTail_nonneg : 0 ≤ gTail := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have hC_nonneg : 0 ≤ C := le_trans (sq_nonneg R) (le_max_left _ _)
  have hb_nonneg : 0 ≤ b / (δ - 1) := by dsimp only [b]; positivity
  have hexp_pos : 0 < Real.exp (-(δ - 1) * t) := Real.exp_pos _
  have hterm1 : φ 0 * Real.exp (-(δ - 1) * t) ≤ R ^ 2 * Real.exp (-(δ - 1) * t) :=
    mul_le_mul_of_nonneg_right hφ0 hexp_pos.le
  have hterm2 : (b / (δ - 1)) * (1 - Real.exp (-(δ - 1) * t)) ≤ b / (δ - 1) := by
    have hle1 : 1 - Real.exp (-(δ - 1) * t) ≤ 1 := by linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 hb_nonneg
  have hb_div : b / (δ - 1) =
      (4 * Real.sqrt (1 + α ^ 2) * C) / ((δ - 1) * (K : ℝ)) + gTail / (δ - 1) ^ 2 := by
    dsimp only [b]
    field_simp [hδpos.ne', hKpos.ne']
  dsimp only [φ] at hgr
  change ⟪tailWeightOp K (ldglSemigroup α β δ g t u₀), ldglSemigroup α β δ g t u₀⟫_ℝ ≤ _
  linarith

/-- **Uniform asymptotic $\ell^2$ tail decay for L-DGL** (for all $\alpha, \beta \in \mathbb{R}$
under $1 < \delta$): for every bounded set $B \subseteq \ell^2(\mathbb{Z}, \mathbb{C})$ and
$\xi > 0$, there exist $T \ge 0$ and $M \in \mathbb{N}$ such that for all $u^0 \in B$, $t \ge T$,
and $K > M$, $\sum_{|n| \ge 2K} |(S_u(t) u^0)_n|^2 \le \xi$. -/
theorem ldgl_asymptotic_tail (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) {B : Set (lp (fun _ : ℤ ↦ ℂ) 2)} (hB : Bornology.IsBounded B)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ T ≥ 0, ∃ M : ℕ, ∀ u₀ ∈ B, ∀ ⦃t : ℝ⦄, T ≤ t → ∀ K : ℕ, M < K →
      ∑' n : ℤ, (if 2 * (K : ℤ) ≤ |n| then ‖ldglSemigroup α β δ g t u₀ n‖ ^ 2 else 0) ≤ ξ := by
  obtain ⟨R₀, hRB⟩ := hB.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hB_sub : B ⊆ Metric.closedBall 0 R :=
    hRB.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have h_exp : Filter.Tendsto (fun t : ℝ ↦ R ^ 2 * Real.exp (-(δ - 1) * t)) Filter.atTop (𝓝 0) :=
    Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hδpos (R ^ 2)
  obtain ⟨T₁, hT₁⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp h_exp).2 (ξ / 3) (by positivity))
  let C : ℝ := max (R ^ 2) (‖g‖ ^ 2 / (δ - 1) ^ 2)
  let A : ℝ := (4 * Real.sqrt (1 + α ^ 2) * C) / (δ - 1)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (3 * A / ξ)
  obtain ⟨M₂, hM₂⟩ := exists_tsum_tail_le g (ε := (δ - 1) ^ 2 * (ξ / 3)) (by positivity)
  refine ⟨max T₁ 0, le_max_right T₁ 0, max M₁ M₂, fun u₀ hu₀ t ht K hK ↦ ?_⟩
  have hK1 : 1 ≤ K := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hK)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have ht0 : 0 ≤ t := (le_max_right T₁ 0).trans ht
  have htail := tsum_tail_le_inner_tailWeightOp hK1 (ldglSemigroup α β δ g t u₀)
  have hbd := ldgl_tailWeight_bound α β hδ g hK1 hR (hB_sub hu₀) ht0
  have hterm1 : R ^ 2 * Real.exp (-(δ - 1) * t) ≤ ξ / 3 :=
    (hT₁ t ((le_max_left T₁ 0).trans ht)).le
  have hterm2 : (4 * Real.sqrt (1 + α ^ 2) * C) / ((δ - 1) * (K : ℝ)) ≤ ξ / 3 := by
    have hK_gt : 3 * A / ξ < (K : ℝ) :=
      hM₁.trans (by exact_mod_cast (le_max_left M₁ M₂).trans_lt hK)
    have hAK : A < (K : ℝ) * (ξ / 3) := by
      rw [div_lt_iff₀ hξ] at hK_gt
      linarith
    have hmul : A / (K : ℝ) ≤ ξ / 3 := (div_le_iff₀ hK_pos).mpr (by linarith)
    have hdiv : (4 * Real.sqrt (1 + α ^ 2) * C) / ((δ - 1) * (K : ℝ)) = A / (K : ℝ) := by
      dsimp only [A]
      rw [div_div]
    exact hdiv ▸ hmul
  have hterm3 : (∑' n : ℤ, if (K : ℤ) < |n| then ‖g n‖ ^ 2 else 0) / (δ - 1) ^ 2 ≤ ξ / 3 := by
    have hg_tail := hM₂ K ((le_max_right M₁ M₂).trans hK.le)
    exact (div_le_iff₀ (sq_pos_of_pos hδpos)).mpr (by linarith)
  linarith

/-- **Sequential precompactness of L-DGL asymptotic trajectories**: for `1 < δ`, any bounded set
$B \subseteq \ell^2(\mathbb{Z}, \mathbb{C})$, any sequence of times $t_n \to \infty$, and any
sequence of initial data $(u_n^0)$ in $B$, the trajectory sequence $(S_u(t_n) u_n^0)$ admits a
convergent subsequence in $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem ldgl_seq_precompact (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) {B : Set (lp (fun _ : ℤ ↦ ℂ) 2)} (hB : Bornology.IsBounded B)
    {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
    {u₀ : ℕ → lp (fun _ : ℤ ↦ ℂ) 2} (hu₀ : ∀ n, u₀ n ∈ B) :
    ∃ a : lp (fun _ : ℤ ↦ ℂ) 2, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun n ↦ ldglSemigroup α β δ g (t (φ n)) (u₀ (φ n))) Filter.atTop (𝓝 a) := by
  obtain ⟨R₀, hRB⟩ := hB.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hB_sub : B ⊆ Metric.closedBall 0 R :=
    hRB.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  let C : ℝ := max (R ^ 2) (‖g‖ ^ 2 / (δ - 1) ^ 2)
  have hC : 0 ≤ C := le_trans (sq_nonneg R) (le_max_left _ _)
  have hbdd : ∃ M : ℝ, ∀ n, ‖ldglSemigroup α β δ g (t n) (u₀ n)‖ ≤ M := by
    refine ⟨Real.sqrt C, fun n ↦ ?_⟩
    have hu₀n : ‖u₀ n‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_sub (hu₀ n)
    have hu₀n_sq : ‖u₀ n‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (u₀ n)]
    have hsq : ‖ldglSemigroup α β δ g (t n) (u₀ n)‖ ^ 2 ≤ C := by
      by_cases htn : 0 ≤ t n
      · exact (norm_sq_ldglSemigroup_le_max α β hδ g (u₀ n) htn).trans (max_le_max_right _ hu₀n_sq)
      · rw [ldglSemigroup_of_neg α β δ g (u₀ n) (lt_of_not_ge htn)]
        exact hu₀n_sq.trans (le_max_left _ _)
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg C)).mp (hsq.trans_eq (Real.sq_sqrt hC).symm)
  have htails : ∀ ε > 0, ∃ N M : ℕ, ∀ n ≥ N,
      ∑' k : ℤ, (if (M : ℤ) < |k| then ‖ldglSemigroup α β δ g (t n) (u₀ n) k‖ ^ 2 else 0) ≤ ε :=
    fun ε hε ↦ by
      obtain ⟨T, _, M₀, htail⟩ := ldgl_asymptotic_tail α β hδ g hB hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht T)
      refine ⟨N, 2 * (M₀ + 1), fun n hn ↦ ?_⟩
      have h1 := htail (u₀ n) (hu₀ n) (hN n hn) (M₀ + 1) (Nat.lt_succ_self M₀)
      refine le_trans (Summable.tsum_le_tsum (fun k ↦ ?_) ?_ ?_) h1
      · split_ifs with hlt hle
        · exact le_rfl
        · exact False.elim (hle (by push_cast at hlt ⊢; omega))
        · positivity
        · exact le_rfl
      · exact Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs <;> simp)
          (lpTwo_summable_norm_sq (ldglSemigroup α β δ g (t n) (u₀ n)))
      · exact Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs <;> simp)
          (lpTwo_summable_norm_sq (ldglSemigroup α β δ g (t n) (u₀ n)))
  exact lpTwo_isSeqPrecompact_of_bdd_of_uniform_tails hbdd htails

/-- **Asymptotic compactness of the L-DGL semigroup** (for all $\alpha, \beta \in \mathbb{R}$
under $1 < \delta$): there exists a compact set in $\ell^2(\mathbb{Z}, \mathbb{C})$ uniformly
attracting every bounded subset under `DiscreteGL.ldglSemigroup α β δ g`. -/
theorem isAsymptoticallyCompact_ldglSemigroup (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    Dynamics.Semigroup.IsAsymptoticallyCompact (ldglSemigroup α β δ g) := by
  let B₀ : Set (lp (fun _ : ℤ ↦ ℂ) 2) := Metric.closedBall 0 (ldglAbsorbRadius δ g + 1)
  have hseq : ∀ (t : ℕ → ℝ), Filter.Tendsto t Filter.atTop Filter.atTop →
      ∀ (x : ℕ → lp (fun _ : ℤ ↦ ℂ) 2), (∀ n, x n ∈ B₀) →
        ∃ a : lp (fun _ : ℤ ↦ ℂ) 2, ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Filter.Tendsto (fun n ↦ ldglSemigroup α β δ g (t (φ n)) (x (φ n))) Filter.atTop (𝓝 a) :=
    fun _ ht _ hx ↦ ldgl_seq_precompact α β hδ g Metric.isBounded_closedBall ht hx
  refine Dynamics.Semigroup.isAsymptoticallyCompact_iff.mpr
    ⟨omegaLimit Filter.atTop (ldglSemigroup α β δ g) B₀,
      Dynamics.Semigroup.isCompact_omegaLimit_of_seq_compact hseq, fun D hD ↦ ?_⟩
  exact Dynamics.Semigroup.uniformlyAttracts_of_isAbsorbingSet
    (isContinuousSemigroup_ldglSemigroup α β δ g)
    (isAbsorbingSet_closedBall_ldglSemigroup α β hδ g (by linarith))
    (Dynamics.Semigroup.uniformlyAttracts_omegaLimit_of_seq_compact hseq) hD

/-- For `1 < δ`, `DiscreteGL.ldglSemigroup α β δ g` is asymptotically smooth on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem isAsymptoticallySmooth_ldglSemigroup (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    Dynamics.Semigroup.IsAsymptoticallySmooth (ldglSemigroup α β δ g) :=
  Dynamics.Semigroup.isAsymptoticallySmooth_of_isAsymptoticallyCompact
    (isAsymptoticallyCompact_ldglSemigroup α β hδ g)

end AsymptoticCompactness

/-! ### 2. Global Attractor Existence, Uniqueness, Connectedness, and Sharp Bounds -/

section GlobalAttractor

/-- The global attractor $\mathcal{A}_u = \omega(\overline{B}(0, \rho + 1)) \subseteq
\ell^2(\mathbb{Z}, \mathbb{C})$ of the L-DGL semigroup `DiscreteGL.ldglSemigroup α β δ g`,
where $\rho = \mathrm{ldglAbsorbRadius}\,\delta\,g$. -/
def ldglGlobalAttractor (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    Set (lp (fun _ : ℤ ↦ ℂ) 2) :=
  omegaLimit Filter.atTop (ldglSemigroup α β δ g) (Metric.closedBall 0 (ldglAbsorbRadius δ g + 1))

/-- Definitional formula for `DiscreteGL.ldglGlobalAttractor`. -/
theorem ldglGlobalAttractor_def (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    ldglGlobalAttractor α β δ g =
      omegaLimit Filter.atTop (ldglSemigroup α β δ g)
        (Metric.closedBall 0 (ldglAbsorbRadius δ g + 1)) :=
  rfl

/-- **Existence of the compact global attractor for L-DGL**
(for all $\alpha, \beta \in \mathbb{R}$ under $1 < \delta$):
`DiscreteGL.ldglGlobalAttractor α β δ g` is a compact global attractor for
`DiscreteGL.ldglSemigroup α β δ g` on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem isCompactGlobalAttractor_ldglGlobalAttractor (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    Dynamics.Semigroup.IsCompactGlobalAttractor (ldglSemigroup α β δ g)
      (ldglGlobalAttractor α β δ g) := by
  rw [ldglGlobalAttractor_def]
  exact Dynamics.Semigroup.isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth
    (isContinuousSemigroup_ldglSemigroup α β δ g) Metric.isBounded_closedBall
    (isAbsorbingSet_closedBall_ldglSemigroup α β hδ g (by linarith))
    (isAsymptoticallySmooth_ldglSemigroup α β hδ g)

/-- **Uniqueness of the L-DGL global attractor**: any compact global attractor for
`DiscreteGL.ldglSemigroup α β δ g` coincides with `DiscreteGL.ldglGlobalAttractor α β δ g`. -/
theorem ldglGlobalAttractor_eq_of_isCompactGlobalAttractor (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) {A : Set (lp (fun _ : ℤ ↦ ℂ) 2)}
    (hA : Dynamics.Semigroup.IsCompactGlobalAttractor (ldglSemigroup α β δ g) A) :
    ldglGlobalAttractor α β δ g = A :=
  (isCompactGlobalAttractor_ldglGlobalAttractor α β hδ g).eq_of_isCompactGlobalAttractor hA

/-- For every $\tilde{\rho} > \mathrm{ldglAbsorbRadius}\,\delta\,g$,
`DiscreteGL.ldglGlobalAttractor α β δ g` equals the $\omega$-limit set of
$\overline{B}(0, \tilde{\rho})$. -/
theorem ldglGlobalAttractor_eq_omegaLimit_of_absorbing (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) {ρtilde : ℝ} (hρ : ldglAbsorbRadius δ g < ρtilde) :
    ldglGlobalAttractor α β δ g =
      omegaLimit Filter.atTop (ldglSemigroup α β δ g) (Metric.closedBall 0 ρtilde) :=
  (isCompactGlobalAttractor_ldglGlobalAttractor α β hδ g).eq_omegaLimit_of_isBounded_isAbsorbingSet
    (isContinuousSemigroup_ldglSemigroup α β δ g) Metric.isBounded_closedBall
    (isAbsorbingSet_closedBall_ldglSemigroup α β hδ g hρ)

/-- For every $\tilde{\rho} > \mathrm{ldglAbsorbRadius}\,\delta\,g$, the L-DGL global attractor is
contained in the absorbing ball $\overline{B}(0, \tilde{\rho})$
($\mathcal{A}_u \subset \mathcal{B}_{u,0}$). -/
theorem ldglGlobalAttractor_subset_closedBall (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) {ρtilde : ℝ} (hρ : ldglAbsorbRadius δ g < ρtilde) :
    ldglGlobalAttractor α β δ g ⊆ Metric.closedBall 0 ρtilde := by
  rw [ldglGlobalAttractor_eq_omegaLimit_of_absorbing α β hδ g hρ]
  refine Dynamics.Semigroup.omegaLimit_subset_of_eventually_mapsTo Metric.isClosed_closedBall le_rfl
    fun t ht ↦ ?_
  exact ldglSemigroup_mapsTo_closedBall_of_absorbing_time α β hδ g hρ
    (by simp [ldglAbsorbTime_def, ht])

/-- Sharp asymptotic radius inclusion: `DiscreteGL.ldglGlobalAttractor α β δ g` is contained in the
closed ball of radius $\rho = \mathrm{ldglAbsorbRadius}\,\delta\,g$. -/
theorem ldglGlobalAttractor_subset_absorbRadius (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    ldglGlobalAttractor α β δ g ⊆ Metric.closedBall 0 (ldglAbsorbRadius δ g) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmem := ldglGlobalAttractor_subset_closedBall α β hδ g
    (by linarith : ldglAbsorbRadius δ g < ldglAbsorbRadius δ g + ε) hu
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- The L-DGL global attractor `DiscreteGL.ldglGlobalAttractor α β δ g` is connected in
$\ell^2(\mathbb{Z}, \mathbb{C})$ whenever `1 < δ`. -/
theorem isConnected_ldglGlobalAttractor (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    IsConnected (ldglGlobalAttractor α β δ g) :=
  (isCompactGlobalAttractor_ldglGlobalAttractor α β hδ g).isConnected
    (isContinuousSemigroup_ldglSemigroup α β δ g)

/-- The L-DGL global attractor `DiscreteGL.ldglGlobalAttractor α β δ g` is nonempty whenever
`1 < δ`. -/
theorem ldglGlobalAttractor_nonempty (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    (ldglGlobalAttractor α β δ g).Nonempty :=
  (isConnected_ldglGlobalAttractor α β hδ g).nonempty

/-- For zero external forcing ($g = 0$) and `1 < δ`, the L-DGL global attractor collapses to
$\{0\}$. -/
theorem ldglGlobalAttractor_zero_eq_singleton (α β : ℝ) {δ : ℝ} (hδ : 1 < δ) :
    ldglGlobalAttractor α β δ 0 = {0} := by
  have hsub : ldglGlobalAttractor α β δ 0 ⊆ {0} := fun u hu ↦ by
    have hmem := ldglGlobalAttractor_subset_absorbRadius α β hδ 0 hu
    rw [Metric.mem_closedBall, dist_zero_right, ldglAbsorbRadius_def, norm_zero, zero_div,
      norm_le_zero_iff] at hmem
    exact hmem
  obtain ⟨x, hx⟩ := ldglGlobalAttractor_nonempty α β hδ 0
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hsub hx ▸ hx))

/-- **Active non-triviality witness for L-DGL global attractors**: for $\alpha = 0$, $\beta = 1$,
$\delta = 2$, and $g = \frac{1}{4} e_0$, `DiscreteGL.ldglGlobalAttractor 0 1 2 g` is a nonempty
connected compact global attractor contained in $\overline{B}(0, \frac{1}{4})$ and strictly
distinct from $\{0\}$. -/
theorem ldglGlobalAttractor_nonzero_forcing_witness :
    let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 4 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
    Dynamics.Semigroup.IsCompactGlobalAttractor (ldglSemigroup 0 1 2 g)
        (ldglGlobalAttractor 0 1 2 g) ∧
      IsConnected (ldglGlobalAttractor 0 1 2 g) ∧
      (ldglGlobalAttractor 0 1 2 g).Nonempty ∧
      ldglGlobalAttractor 0 1 2 g ⊆ Metric.closedBall 0 (1 / 4) ∧
      ldglGlobalAttractor 0 1 2 g ≠ {0} := by
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 4 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  have hg_norm : ‖g‖ = 1 / 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      lp.norm_single (by norm_num), norm_one, mul_one]
  have hrad : ldglAbsorbRadius 2 g = 1 / 4 := by
    rw [ldglAbsorbRadius_def, hg_norm]
    norm_num
  have hcomp := isCompactGlobalAttractor_ldglGlobalAttractor 0 1 one_lt_two g
  refine ⟨hcomp, isConnected_ldglGlobalAttractor 0 1 one_lt_two g,
    ldglGlobalAttractor_nonempty 0 1 one_lt_two g, ?_, ?_⟩
  · simpa only [hrad] using ldglGlobalAttractor_subset_absorbRadius 0 1 one_lt_two g
  · intro heq
    have hinv : Dynamics.Semigroup.IsStrictlyInvariant (ldglSemigroup 0 1 2 g) ({0} : Set _) :=
      heq ▸ hcomp.isStrictlyInvariant
    have hzero : ∀ t : ℝ, 0 ≤ t → ldglSemigroup 0 1 2 g t 0 = 0 := fun t ht ↦ by
      have himg := hinv ht
      have hmem : ldglSemigroup 0 1 2 g t 0 ∈ ({0} : Set (lp (fun _ : ℤ ↦ ℂ) 2)) := by
        rw [← himg]
        exact ⟨0, rfl, rfl⟩
      exact Set.mem_singleton_iff.mp hmem
    have hloc := (isGlobalForwardODESol_ldglSemigroup 0 1 2 g 0).restrict_Icc zero_le_one
    have hd_zero : HasDerivWithinAt (fun t ↦ ldglSemigroup 0 1 2 g t 0) 0 (Set.Icc 0 1) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 1) (0 : lp (fun _ : ℤ ↦ ℂ) 2)).congr
        (fun t ht ↦ hzero t ht.1) (hzero 0 le_rfl)
    have hd_op : HasDerivWithinAt (fun t ↦ ldglSemigroup 0 1 2 g t 0)
        (ldglOp 0 1 2 g 0) (Set.Icc 0 1) 0 := by
      simpa only [ldglSemigroup_zero] using hloc.hasDerivWithinAt ⟨le_rfl, zero_le_one⟩
    have huniq := uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
    have hop_eq : ldglOp 0 1 2 g 0 = 0 := by
      rw [← hd_op.derivWithin huniq, hd_zero.derivWithin huniq]
    have hop0 : ldglOp 0 1 2 g 0 = g := by
      ext n
      rw [ldglOp_apply_apply]
      simp
    rw [hop0] at hop_eq
    rw [hop_eq, norm_zero] at hg_norm
    norm_num at hg_norm

end GlobalAttractor

end Papers.arxiv_2104_00338

end
