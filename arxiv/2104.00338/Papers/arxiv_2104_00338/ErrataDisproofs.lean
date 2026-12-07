

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from Dirk Hennig, Nikos I. Karachalios (https://arxiv.org/abs/2104.00338v3); copyright
   (c) 2021 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2104.00338/README.md.
-/

public import Papers.arxiv_2104_00338.GlobalAttractorLDGL
public import Papers.arxiv_2104_00338.RestrictedAttractorNLDGL
import Mathlib.Analysis.InnerProductSpace.Calculus
/-!
# Counterexamples and Disproofs of Source Discrepancies for Discrete Ginzburg–Landau Equations
Self-contained Lean 4 disproofs, satisfying all remaining original hypotheses, for all six errata
in Dirk Hennig and Nikos I. Karachalios, *Dynamics of nonlocal and local discrete Ginzburg–Landau
equations: global attractors and their congruence*
(`GLEv27_NonlinearAnalysis.tex`; see
`README.md#formalization-notes`).
## Main declarations and source correspondence
* **Erratum 1 (`\eqref{prop}`, line 202)**: `DiscreteGL.not_norm_discreteLaplacian_sq_le_four`.
* **Erratum 2 (`\eqref{integ1}`, line 211)**: `DiscreteGL.not_duhamel_full_vector_field`.
* **Erratum 3 (`\label{nLDGL1}` Case 1, lines 421–430; `\label{Lemma:absorbingmu}` Cases 1–2,
  lines 611–632)**: `DiscreteGL.exists_blowup_nldgl_of_disc_neg`,
  `DiscreteGL.not_absorbing_ball_of_disc_neg`.
* **Erratum 4 (`\eqref{dANLS0d}` line 444; `\eqref{inan}` line 638)**:
  `DiscreteGL.not_nldgl_tendsto_R2_of_disc_pos`.
* **Erratum 5 (`\label{Theorem:closeness}`, lines 81–105)**:
  `DiscreteGL.not_closeness_of_nonzero_forcing`, `DiscreteGL.exists_blowup_nldgl_zero_forcing`.
* **Erratum 6 (`\label{Theorem:congruence}`, line 140)**: `DiscreteGL.ldgl_contraction_witness`,
  `DiscreteGL.nldgl_contraction_witness`, `DiscreteGL.not_congruence_of_nonzero_forcing`.
## Formalization Notes
All six mathematical errata in `GLEv27_NonlinearAnalysis.tex` are disproved here on $\ell^2$.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2104_00338

private lemma inner_real_smul_cast_left' (r : ℝ) (u v : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪((r : ℝ) : ℂ) • u, v⟫_ℝ = r * ⟪u, v⟫_ℝ := by
  have hsmul : ((r : ℝ) : ℂ) • u = r • u := by
    ext n; rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul]
  rw [hsmul, real_inner_smul_left]

private lemma tendsto_nhdsLT_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) : Tendsto f (𝓝[<] b) (𝓝 (f b)) := by
  have hc := hf.continuousWithinAt ⟨hab.le, le_rfl⟩
  rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hab] at hc
  exact hc.mono_left (nhdsWithin_mono b Iio_subset_Iic_self)

/-! ### 1. Erratum 1: Discrete Laplacian Squared $\ell^2$ Norm Bound -/

section ErratumOne

/-- There exists $u \in \ell^2(\mathbb{Z}, \mathbb{C})$ satisfying
$4\|u\|_{\ell^2}^2 < \|\Delta_d u\|_{\ell^2}^2$ (witnessed by $u = e_0$, where
$4\|u\|^2 = 4 < 6 = \|\Delta_d u\|^2$). -/
theorem not_norm_discreteLaplacian_sq_le_four :
    ∃ u : lp (fun _ : ℤ ↦ ℂ) 2, 4 * ‖u‖ ^ 2 < ‖discreteLaplacian u‖ ^ 2 := by
  let u : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ); refine ⟨u, ?_⟩
  have hu : ‖u‖ = 1 := by simp [u, lp.norm_single]
  have hsum : ∑ n ∈ ({-1, 0, 1} : Finset ℤ), ‖discreteLaplacian u n‖ ^ 2 ≤
      ‖discreteLaplacian u‖ ^ 2 := by
    rw [← lpTwo_tsum_norm_sq]
    exact (lpTwo_summable_norm_sq (discreteLaplacian u)).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hfin : ∑ n ∈ ({-1, 0, 1} : Finset ℤ), ‖discreteLaplacian u n‖ ^ 2 = 6 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      discreteLaplacian_apply, discreteLaplacian_apply, discreteLaplacian_apply]
    simp [u, lp.single_apply]; norm_num
  rw [hu]; linarith

end ErratumOne

/-! ### 2. Erratum 2: Duhamel Integral With the Full Vector Field -/

section ErratumTwo

/-- There exist parameters $\alpha, \beta, \gamma, \mu, \delta \in \mathbb{R}$, forcing $g$,
initial datum $u^0$, horizon $T > 0$, and an ODE solution $u$ of `DiscreteGL.salernoOp` on
$[0, T]$ that fails the variation-of-constants identity when `DiscreteGL.salernoOp` replaces
`DiscreteGL.salernoPerturb` inside the Duhamel integral. -/
theorem not_duhamel_full_vector_field :
    ∃ (α β γ μ δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) (T : ℝ)
      (u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2),
      0 < T ∧ ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T u ∧
      u T ≠ (dglLinearSemigroup α).realOperator T u₀ +
        ∫ s in (0 : ℝ)..T,
          (dglLinearSemigroup α).realOperator (T - s) (salernoOp α β γ μ δ g (u s)) := by
  let u₀ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ)
  let u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2 := fun t ↦ (dglLinearSemigroup 0).realOperator t u₀
  have h0_val : dglLinearOp 0 u₀ 0 = -2 := by
    rw [dglLinearOp_apply_apply]; simp [u₀, lp.single_apply]
  have h0_ne : dglLinearOp 0 u₀ ≠ 0 := fun h ↦ by
    have h0 : dglLinearOp 0 u₀ 0 = 0 := by rw [h]; rfl
    rw [h0_val] at h0; norm_num at h0
  have hcont_w : ContinuousAt (fun t ↦ (dglLinearSemigroup 0).realOperator t (dglLinearOp 0 u₀))
      0 := (dglLinearSemigroup 0).realOperator_continuousAt_zero (dglLinearOp 0 u₀)
  have hne_nhds : ∀ᶠ t in 𝓝 (0 : ℝ),
      (dglLinearSemigroup 0).realOperator t (dglLinearOp 0 u₀) ≠ 0 :=
    hcont_w.eventually_ne (by
      simpa only [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero,
        ContinuousLinearMap.id_apply] using h0_ne)
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨T, hT_pos, hT_ne⟩ := (hpos_ev.and (hne_nhds.filter_mono nhdsWithin_le_nhds)).exists
  have hcont : ContinuousOn u (Set.Icc 0 T) := by
    have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp (s • dglLinearOp 0) u₀ :=
      (differentiable_exp_smul_const ℝ (dglLinearOp 0)).continuous.clm_apply continuous_const
    exact hexp.continuousOn.congr fun s hs ↦ by
      change (dglLinearSemigroup 0).realOperator s u₀ = NormedSpace.exp (s • dglLinearOp 0) u₀
      rw [dglLinearSemigroup_realOperator_eq 0 hs.1]
  have hpert0 : ∀ x : lp (fun _ : ℤ ↦ ℂ) 2, salernoPerturb 0 0 0 1 0 x = 0 := fun x ↦ by
    ext n; rw [salernoPerturb_apply]; simp
  have hsol : ODE.IsLocalForwardODESol (salernoOp 0 0 0 0 1 0) Set.univ u₀ T u := by
    rw [isLocalForwardODESol_salernoOp_iff_duhamel 0 0 0 0 1 0 u₀ hT_pos.le u]
    exact ⟨hcont, fun t _ ↦ by simp [u, hpert0]⟩
  have hop_eq : ∀ x : lp (fun _ : ℤ ↦ ℂ) 2, salernoOp 0 0 0 0 1 0 x = dglLinearOp 0 x :=
    fun x ↦ by rw [salernoOp_def, hpert0, add_zero]
  have hint_const : ∀ s ∈ Set.Icc (0 : ℝ) T,
      (dglLinearSemigroup 0).realOperator (T - s) (salernoOp 0 0 0 0 1 0 (u s)) =
        (dglLinearSemigroup 0).realOperator T (dglLinearOp 0 u₀) := fun s hs ↦ by
    rw [hop_eq]; dsimp only [u]; rw [dglLinearSemigroup_realOperator_eq 0 hs.1]
    have hcomm : dglLinearOp 0 (NormedSpace.exp (s • dglLinearOp 0) u₀) =
        NormedSpace.exp (s • dglLinearOp 0) (dglLinearOp 0 u₀) :=
      congrArg (fun f : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℂ) 2 ↦ f u₀)
        (((Commute.refl (dglLinearOp 0)).smul_right s).exp_right.eq)
    rw [hcomm, ← dglLinearSemigroup_realOperator_eq 0 hs.1,
      ← (dglLinearSemigroup 0).realOperator_add_apply (T - s) s (sub_nonneg.mpr hs.2) hs.1,
      sub_add_cancel]
  refine ⟨0, 0, 0, 0, 1, 0, u₀, T, u, hT_pos, hsol, fun heq ↦ ?_⟩
  have hint0 : ∫ s in (0 : ℝ)..T, (dglLinearSemigroup 0).realOperator (T - s)
      (salernoOp 0 0 0 0 1 0 (u s)) = 0 := add_eq_left.mp (show u T + ∫ s in (0 : ℝ)..T,
    (dglLinearSemigroup 0).realOperator (T - s) (salernoOp 0 0 0 0 1 0 (u s)) = u T from heq.symm)
  have hint_eval : ∫ s in (0 : ℝ)..T, (dglLinearSemigroup 0).realOperator (T - s)
      (salernoOp 0 0 0 0 1 0 (u s)) =
      T • (dglLinearSemigroup 0).realOperator T (dglLinearOp 0 u₀) := by
    rw [intervalIntegral.integral_congr fun s hs ↦
      hint_const s ((Set.uIcc_of_le hT_pos.le) ▸ hs), intervalIntegral.integral_const, sub_zero]
  rw [hint_eval, smul_eq_zero] at hint0
  exact hint0.elim hT_pos.ne' hT_ne

end ErratumTwo

/-! ### 3. Erratum 3 (and Zero-Forcing Blowup for Erratum 5): NL-DGL Finite-Time Blowup -/

section ErratumThree

private def reflectLp : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦ -u (1 - n), memℓp_gen (by
        simpa [Function.comp_def] using
          (Equiv.subLeft (1 : ℤ)).summable_iff.mpr (lpTwo_summable_norm_sq u))⟩
      map_add' := fun _ _ ↦ by ext n; simp only [lp.coeFn_add, Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext n; simp only [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring }
    1 fun u ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp ?_
      rw [← lpTwo_tsum_norm_sq, ← lpTwo_tsum_norm_sq u]
      have heq : (fun n : ℤ ↦ ‖-u (1 - n)‖ ^ 2) = fun n : ℤ ↦ ‖u (Equiv.subLeft (1 : ℤ) n)‖ ^ 2 :=
        by ext n; simp
      change ∑' n : ℤ, ‖-u (1 - n)‖ ^ 2 ≤ ∑' n : ℤ, ‖u n‖ ^ 2
      rw [heq, (Equiv.subLeft (1 : ℤ)).tsum_eq fun n ↦ ‖u n‖ ^ 2]

private lemma reflectLp_apply (u : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) : reflectLp u n = -u (1 - n) :=
  rfl

private lemma reflectLp_smul_complex (c : ℂ) (u : lp (fun _ : ℤ ↦ ℂ) 2) :
    reflectLp (c • u) = c • reflectLp u := by ext n; simp [reflectLp_apply]

private lemma nldglOp_reflectLp (α β δ : ℝ) {g u : lp (fun _ : ℤ ↦ ℂ) 2} (hg : reflectLp g = g) :
    nldglOp α β δ g (reflectLp u) = reflectLp (nldglOp α β δ g u) := by
  ext n; rw [reflectLp_apply, nldglOp_apply_apply, nldglOp_apply_apply]
  have hgn : g n = -g (1 - n) := by
    simpa [reflectLp_apply] using (congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x n) hg).symm
  rw [hgn]; simp only [reflectLp_apply, norm_neg, show (1 : ℤ) - (n + 1) = (1 - n) - 1 by ring,
    show (1 : ℤ) - (n - 1) = (1 - n) + 1 by ring]; ring

private lemma nldgl_reflect_coord_one {α β δ : ℝ} {g v₀ : lp (fun _ : ℤ ↦ ℂ) 2}
    (hg : reflectLp g = g) (hv₀ : reflectLp v₀ = v₀) {T : ℝ} {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ T v)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : reflectLp (v t) = v t ∧ v t 1 = -v t 0 := by
  have hsol_r : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ T
      (fun t ↦ reflectLp (v t)) :=
    ⟨hv.nonneg, by simp [hv.apply_zero, hv₀], fun _ _ ↦ Set.mem_univ _, fun s hs ↦ by
      simpa only [Function.comp_def, nldglOp_reflectLp α β δ hg] using
        reflectLp.hasFDerivAt.comp_hasDerivWithinAt s (hv.hasDerivWithinAt hs)⟩
  have heq := eqOn_Icc_of_isLocalForwardODESol_salernoOp α β 0 1 δ g v₀ hsol_r hv ht
  exact ⟨heq, by simpa [reflectLp_apply] using
    (congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x 1) heq).symm⟩

private def tailProjLp : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦ if n = 0 ∨ n = 1 then 0 else u n,
        memℓp_two_of_norm_le (u := u) zero_le_one fun n ↦ by split_ifs <;> simp [norm_nonneg]⟩
      map_add' := fun _ _ ↦ by ext n; simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext n; simp only [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
        split_ifs <;> simp }
    1 fun u ↦ by
      rw [one_mul]; exact lp.norm_mono (by norm_num) fun n ↦ by
        change ‖if n = 0 ∨ n = 1 then (0 : ℂ) else u n‖ ≤ ‖u n‖; split_ifs <;> simp [norm_nonneg]

private lemma tailProjLp_apply (u : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    tailProjLp u n = if n = 0 ∨ n = 1 then 0 else u n := rfl

private lemma tailProjLp_smul_complex (c : ℂ) (u : lp (fun _ : ℤ ↦ ℂ) 2) :
    tailProjLp (c • u) = c • tailProjLp u := by
  ext n; simp only [tailProjLp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma tailProjLp_symmetric (x y : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪tailProjLp x, y⟫_ℝ = ⟪x, tailProjLp y⟫_ℝ := by
  rw [lpTwo_inner_real_eq_tsum, lpTwo_inner_real_eq_tsum]
  congr 1 with n; by_cases h : n = 0 ∨ n = 1 <;> simp [tailProjLp_apply, h]

private lemma tailProjLp_idemp (u : lp (fun _ : ℤ ↦ ℂ) 2) :
    tailProjLp (tailProjLp u) = tailProjLp u := by
  ext n; by_cases h : n = 0 ∨ n = 1 <;> simp [tailProjLp_apply, h]

private def coordZeroCLM : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by rw [one_mul]; exact lpTwo_norm_apply_le u 0

private def e0SubE1 : lp (fun _ : ℤ ↦ ℂ) 2 :=
  lp.single 2 (0 : ℤ) (1 : ℂ) - lp.single 2 (1 : ℤ) (1 : ℂ)

private lemma e0SubE1_apply (n : ℤ) :
    e0SubE1 n = if n = 0 then 1 else if n = 1 then -1 else 0 := by
  simp only [e0SubE1, lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_apply]
  split_ifs with h0 h1
  · exfalso; exact zero_ne_one (h0.symm.trans h1)
  all_goals simp

private lemma reflectLp_e0SubE1 : reflectLp e0SubE1 = e0SubE1 := by
  ext n; rw [reflectLp_apply, e0SubE1_apply, e0SubE1_apply]
  by_cases hn0 : n = 0
  · simp [hn0]
  · by_cases hn1 : n = 1
    · simp [hn1]
    · simp [hn0, hn1, show (1 : ℤ) - n ≠ 0 by omega, show (1 : ℤ) - n ≠ 1 by omega]

private lemma tailProjLp_e0SubE1 : tailProjLp e0SubE1 = 0 := by
  ext n; rw [tailProjLp_apply, e0SubE1_apply]
  simp only [lp.coeFn_zero, Pi.zero_apply]; split_ifs with h0 h1 <;> simp_all

private lemma norm_sq_e0SubE1 : ‖e0SubE1‖ ^ 2 = 2 := by
  rw [← lpTwo_tsum_norm_sq, tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun n hn ↦ by
    simp [e0SubE1_apply, show n ≠ 0 from fun h ↦ hn (by simp [h]),
      show n ≠ 1 from fun h ↦ hn (by simp [h])]]
  rw [Finset.sum_pair (by decide), e0SubE1_apply, e0SubE1_apply]; norm_num

private lemma hasDerivAt_coordZero_norm_sq {α β δ : ℝ} {g v₀ : lp (fun _ : ℤ ↦ ℂ) 2}
    {T : ℝ} {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ T v)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ ‖v s 0‖ ^ 2)
      (2 * (nldglOp α β δ g (v t) 0 * starRingEnd ℂ (v t 0)).re) t := by
  have hd : HasDerivAt (fun s ↦ coordZeroCLM (v s)) (nldglOp α β δ g (v t) 0) t :=
    coordZeroCLM.hasFDerivAt.comp_hasDerivAt t (hv.hasDerivAt ht)
  have hi := hd.inner (𝕜 := ℝ) hd
  rw [show (fun s ↦ ‖v s 0‖ ^ 2) = fun s ↦ ⟪coordZeroCLM (v s), coordZeroCLM (v s)⟫_ℝ from
    funext fun s ↦ (real_inner_self_eq_norm_sq (v s 0)).symm]
  refine hi.congr_deriv ?_
  change ⟪v t 0, nldglOp α β δ g (v t) 0⟫_ℝ + ⟪nldglOp α β δ g (v t) 0, v t 0⟫_ℝ = _
  rw [real_inner_comm (v t 0) (nldglOp α β δ g (v t) 0), ← two_mul]; rfl

private lemma hasDerivAt_tailProj_norm_sq {α β δ : ℝ} {g v₀ : lp (fun _ : ℤ ↦ ℂ) 2}
    {T : ℝ} {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ T v)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ ‖tailProjLp (v s)‖ ^ 2)
      (2 * ⟪nldglOp α β δ g (v t), tailProjLp (v t)⟫_ℝ) t := by
  have hd : HasDerivAt (fun s ↦ tailProjLp (v s)) (tailProjLp (nldglOp α β δ g (v t))) t :=
    tailProjLp.hasFDerivAt.comp_hasDerivAt t (hv.hasDerivAt ht)
  have hi := hd.inner (𝕜 := ℝ) hd
  rw [show (fun s ↦ ‖tailProjLp (v s)‖ ^ 2) =
      fun s ↦ ⟪tailProjLp (v s), tailProjLp (v s)⟫_ℝ from
    funext fun s ↦ (real_inner_self_eq_norm_sq (tailProjLp (v s))).symm]
  refine hi.congr_deriv ?_
  have h1 : ⟪tailProjLp (v t), tailProjLp (nldglOp α β δ g (v t))⟫_ℝ =
      ⟪nldglOp α β δ g (v t), tailProjLp (v t)⟫_ℝ := by
    rw [real_inner_comm, tailProjLp_symmetric, tailProjLp_idemp]
  have h2 : ⟪tailProjLp (nldglOp α β δ g (v t)), tailProjLp (v t)⟫_ℝ =
      ⟪nldglOp α β δ g (v t), tailProjLp (v t)⟫_ℝ := by rw [tailProjLp_symmetric, tailProjLp_idemp]
  rw [h1, h2, ← two_mul]

private lemma norm_one_add_mul_I_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖(1 : ℂ) + (r : ℂ) * Complex.I‖ ≤ 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simpa using Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩

private lemma re_mul_conj_le_norm (a b : ℂ) : |(a * starRingEnd ℂ b).re| ≤ ‖a‖ * ‖b‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])

private lemma nldgl_coordZero_deriv_ge {α β δ c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ2 : δ ≤ 2) {x : lp (fun _ : ℤ ↦ ℂ) 2}
    (hx1 : x 1 = -x 0) (hw : ‖tailProjLp x‖ ≤ 1) (hz : 99 ≤ ‖x 0‖)
    (hc : 8 * |c| ≤ ‖x 0‖ ^ 3) :
    (1 / 2 : ℝ) * ‖x 0‖ ^ 4 ≤
      2 * (nldglOp α β δ ((c : ℂ) • e0SubE1) x 0 * starRingEnd ℂ (x 0)).re := by
  let z : ℂ := x 0; let y : ℂ := x (-1)
  have hy_norm : ‖y‖ ≤ 1 :=
    (show y = tailProjLp x (-1) by simp [y, tailProjLp_apply]) ▸
      (lpTwo_norm_apply_le (tailProjLp x) (-1)).trans hw
  have h1α := norm_one_add_mul_I_le_two hα0 hα1
  have h1β := norm_one_add_mul_I_le_two hβ0 hβ1
  have hzz : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj]; simp [Complex.normSq_eq_norm_sq]
  have hop0 : nldglOp α β δ ((c : ℂ) • e0SubE1) x 0 * starRingEnd ℂ z =
      ((1 - δ : ℝ) : ℂ) * (z * starRingEnd ℂ z) -
        3 * ((1 : ℂ) + (α : ℂ) * Complex.I) * (z * starRingEnd ℂ z) +
        ((1 : ℂ) + (α : ℂ) * Complex.I) * y * starRingEnd ℂ z +
        ((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ) *
          (z * starRingEnd ℂ z) -
        ((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ) * y *
          starRingEnd ℂ z + (c : ℂ) * starRingEnd ℂ z := by
    rw [nldglOp_apply_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e0SubE1_apply]
    simp only [↓reduceIte, mul_one, show (0 : ℤ) + 1 = 1 by ring, show (0 : ℤ) - 1 = -1 by ring]
    rw [hx1]; push_cast; ring
  have hre1 : (((1 - δ : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)).re = (1 - δ) * ‖z‖ ^ 2 := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hre2 : (3 * ((1 : ℂ) + (α : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ)).re = 3 * ‖z‖ ^ 2 := by
    rw [mul_comm (3 * _), Complex.re_ofReal_mul]; simp; ring
  have hre4 : (((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ) *
      ((‖z‖ ^ 2 : ℝ) : ℂ)).re = (1 / 2 : ℝ) * ‖z‖ ^ 4 := by
    rw [show ((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ) *
      ((‖z‖ ^ 2 : ℝ) : ℂ) = (((1 / 2 : ℝ) * ‖z‖ ^ 4 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I)
      by push_cast; ring, Complex.re_ofReal_mul]; simp
  have ht3 : |(((1 : ℂ) + (α : ℂ) * Complex.I) * y * starRingEnd ℂ z).re| ≤ 2 * ‖z‖ := by
    refine (re_mul_conj_le_norm _ _).trans ?_; rw [norm_mul]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul h1α hy_norm (norm_nonneg y) (by norm_num))
      (norm_nonneg z)
    linarith
  have ht5 : |(((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ) * y *
      starRingEnd ℂ z).re| ≤ ‖z‖ ^ 3 := by
    refine (re_mul_conj_le_norm _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    calc (1 / 2 : ℝ) * ‖(1 : ℂ) + (β : ℂ) * Complex.I‖ * ‖z‖ ^ 2 * ‖y‖ * ‖z‖
        ≤ (1 / 2 : ℝ) * 2 * ‖z‖ ^ 2 * 1 * ‖z‖ := by gcongr
      _ = ‖z‖ ^ 3 := by ring
  have ht6 : |((c : ℂ) * starRingEnd ℂ z).re| ≤ |c| * ‖z‖ :=
    (re_mul_conj_le_norm _ _).trans_eq (by rw [Complex.norm_real, Real.norm_eq_abs])
  have hre : (nldglOp α β δ ((c : ℂ) • e0SubE1) x 0 * starRingEnd ℂ z).re =
      (1 - δ) * ‖z‖ ^ 2 - 3 * ‖z‖ ^ 2 +
        (((1 : ℂ) + (α : ℂ) * Complex.I) * y * starRingEnd ℂ z).re + (1 / 2 : ℝ) * ‖z‖ ^ 4 -
        (((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ) * y *
          starRingEnd ℂ z).re + ((c : ℂ) * starRingEnd ℂ z).re := by
    rw [hop0, hzz]; simp only [Complex.add_re, Complex.sub_re, hre1, hre2, hre4]
  have hlin_bd : -2 * ‖z‖ ^ 2 ≤ 2 * (1 - δ) * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
  have hc_bd : 2 * |c| * ‖z‖ ≤ (1 / 4 : ℝ) * ‖z‖ ^ 4 := by
    have := mul_le_mul_of_nonneg_right hc (norm_nonneg z); linarith
  have hrem_bd : 8 * ‖z‖ ^ 2 + 4 * ‖z‖ + 2 * ‖z‖ ^ 3 ≤ (1 / 4 : ℝ) * ‖z‖ ^ 4 := by
    have : (4 : ℝ) ≤ ‖z‖ := by linarith
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 99),
      mul_nonneg (norm_nonneg z) (sq_nonneg (‖z‖ - 99))]
  have h3 := (abs_le.mp ht3).1; have h5 := (abs_le.mp ht5).2; have h6 := (abs_le.mp ht6).1
  change _ ≤ 2 * (nldglOp α β δ ((c : ℂ) • e0SubE1) x 0 * starRingEnd ℂ z).re
  rw [hre]; linarith

private lemma nldgl_tailProj_deriv_le {α β δ c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ0 : 0 ≤ δ) {x : lp (fun _ : ℤ ↦ ℂ) 2}
    (hx1 : x 1 = -x 0) (hw : ‖tailProjLp x‖ ≤ 1) :
    2 * ⟪nldglOp α β δ ((c : ℂ) • e0SubE1) x, tailProjLp x⟫_ℝ ≤
      (6 + 12 * ‖x 0‖) * ‖tailProjLp x‖ := by
  let w : lp (fun _ : ℤ ↦ ℂ) 2 := tailProjLp x; let q : lp (fun _ : ℤ ↦ ℂ) 2 := x - w
  have hw_le1 : ‖w‖ ≤ 1 := hw
  have hw0 : w 0 = 0 := by simp [w, tailProjLp_apply]
  have hw1 : w 1 = 0 := by simp [w, tailProjLp_apply]
  have hq_apply : ∀ n : ℤ, q n = if n = 0 ∨ n = 1 then x n else 0 := fun n ↦ by
    simp only [q, w, lp.coeFn_sub, Pi.sub_apply, tailProjLp_apply]; split_ifs <;> ring
  have hsplit : nldglOp α β δ ((c : ℂ) • e0SubE1) x =
      ((1 - δ : ℝ) : ℂ) • x + dglLinearOp α w + dglLinearOp α q +
        salernoNonlinOp β 0 1 x + (c : ℂ) • e0SubE1 := by
    rw [nldglOp_apply, salernoOp_def, salernoPerturb_def]
    have hlin : dglLinearOp α x = dglLinearOp α w + dglLinearOp α q := by
      conv_lhs => rw [show x = w + q by simp [q], map_add]
    rw [hlin]; abel
  have h1α := norm_one_add_mul_I_le_two hα0 hα1
  have h1β := norm_one_add_mul_I_le_two hβ0 hβ1
  have h_damp : ⟪((1 - δ : ℝ) : ℂ) • x, w⟫_ℝ ≤ ‖w‖ := by
    have hxw : ⟪x, w⟫_ℝ = ‖w‖ ^ 2 := by
      change ⟪x, tailProjLp x⟫_ℝ = ‖tailProjLp x‖ ^ 2
      rw [← tailProjLp_idemp x, ← tailProjLp_symmetric, tailProjLp_idemp,
        real_inner_self_eq_norm_sq]
    rw [inner_real_smul_cast_left', hxw]
    nlinarith [norm_nonneg w, sq_nonneg ‖w‖]
  have h_lap_w : ⟪dglLinearOp α w, w⟫_ℝ ≤ 0 := by
    rw [dglLinearOp_apply, inner_smul_discreteLaplacian_self]
    exact neg_nonpos.mpr (tsum_nonneg fun _ ↦ sq_nonneg _)
  have h_lap_q : ⟪dglLinearOp α q, w⟫_ℝ ≤ 4 * ‖x 0‖ * ‖w‖ := by
    rw [lpTwo_inner_real_eq_tsum]
    have hsum : ∑' n : ℤ, (dglLinearOp α q n * starRingEnd ℂ (w n)).re =
        ∑ n ∈ ({-1, 2} : Finset ℤ), (dglLinearOp α q n * starRingEnd ℂ (w n)).re :=
      tsum_eq_sum fun n hn ↦ by
        have hnm1 : n ≠ -1 := fun h ↦ hn (by simp [h])
        have hn2 : n ≠ 2 := fun h ↦ hn (by simp [h])
        by_cases h01 : n = 0 ∨ n = 1
        · rcases h01 with rfl | rfl <;> simp [hw0, hw1]
        · rw [dglLinearOp_apply_apply, hq_apply (n + 1), hq_apply n, hq_apply (n - 1)]
          simp [show n + 1 ≠ 0 by omega, show n + 1 ≠ 1 by omega, show n ≠ 0 from fun h ↦
            h01 (Or.inl h), show n ≠ 1 from fun h ↦ h01 (Or.inr h), show n - 1 ≠ 0 by omega,
            show n - 1 ≠ 1 by omega]
    have hm1 : ‖dglLinearOp α q (-1)‖ ≤ 2 * ‖x 0‖ := by
      rw [dglLinearOp_apply_apply, show (-1 : ℤ) + 1 = 0 by ring, show (-1 : ℤ) - 1 = -2 by ring,
        hq_apply 0, hq_apply (-1), hq_apply (-2)]
      simp only [true_or, ↓reduceIte, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega,
        show (-2 : ℤ) ≠ 0 by omega, show (-2 : ℤ) ≠ 1 by omega, or_self, mul_zero, sub_zero,
        add_zero, norm_mul]
      exact mul_le_mul_of_nonneg_right h1α (norm_nonneg _)
    have h2 : ‖dglLinearOp α q 2‖ ≤ 2 * ‖x 0‖ := by
      rw [dglLinearOp_apply_apply, show (2 : ℤ) + 1 = 3 by ring, show (2 : ℤ) - 1 = 1 by ring,
        hq_apply 3, hq_apply 2, hq_apply 1]
      simp only [show (3 : ℤ) ≠ 0 by omega, show (3 : ℤ) ≠ 1 by omega,
        show (2 : ℤ) ≠ 0 by omega, show (2 : ℤ) ≠ 1 by omega, or_self, ↓reduceIte,
        or_true, mul_zero, sub_zero, zero_add, hx1, norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right h1α (norm_nonneg _)
    have hb1 : (dglLinearOp α q (-1) * starRingEnd ℂ (w (-1))).re ≤ 2 * ‖x 0‖ * ‖w‖ :=
      (le_abs_self _).trans ((re_mul_conj_le_norm _ _).trans (mul_le_mul hm1
        (lpTwo_norm_apply_le w (-1)) (norm_nonneg _) (by positivity)))
    have hb2 : (dglLinearOp α q 2 * starRingEnd ℂ (w 2)).re ≤ 2 * ‖x 0‖ * ‖w‖ :=
      (le_abs_self _).trans ((re_mul_conj_le_norm _ _).trans (mul_le_mul h2
        (lpTwo_norm_apply_le w 2) (norm_nonneg _) (by positivity)))
    rw [hsum, Finset.sum_pair (by decide)]; linarith
  have h_forc : ⟪(c : ℂ) • e0SubE1, w⟫_ℝ = 0 := by
    rw [← tailProjLp_symmetric ((c : ℂ) • e0SubE1) x, tailProjLp_smul_complex, tailProjLp_e0SubE1,
      smul_zero, inner_zero_left]
  have h_nl : ⟪salernoNonlinOp β 0 1 x, w⟫_ℝ ≤ 2 * ‖w‖ + 2 * ‖x 0‖ * ‖w‖ := by
    let rem : ℤ → ℝ := fun n ↦ (-((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) *
      ((‖w n‖ ^ 2 : ℝ) : ℂ) * (q (n + 1) + q (n - 1)) * starRingEnd ℂ (w n)).re
    have hsplit_n : (fun n : ℤ ↦ (salernoNonlinOp β 0 1 x n * starRingEnd ℂ (w n)).re) =
        fun n : ℤ ↦ (salernoNonlinOp β 0 1 w n * starRingEnd ℂ (w n)).re + rem n := by
      ext n; by_cases h01 : n = 0 ∨ n = 1
      · rcases h01 with rfl | rfl <;> simp [hw0, hw1, rem]
      · have hxn : x n = w n := by simp [w, tailProjLp_apply, h01]
        have hxp : x (n + 1) = w (n + 1) + q (n + 1) := by simp [q]
        have hxm : x (n - 1) = w (n - 1) + q (n - 1) := by simp [q]
        rw [← Complex.add_re]; congr 1
        rw [salernoNonlinOp_apply, salernoNonlinOp_apply, hxn, hxp, hxm]
        simp only [Complex.ofReal_zero, zero_mul, zero_add]; push_cast; ring
    have hs_rem : Summable rem := ((lpTwo_summable_inner_mul_re (salernoNonlinOp β 0 1 x) w).sub
      (lpTwo_summable_inner_mul_re (salernoNonlinOp β 0 1 w) w)).congr fun n ↦ by
      change (salernoNonlinOp β 0 1 x n * starRingEnd ℂ (w n)).re -
        (salernoNonlinOp β 0 1 w n * starRingEnd ℂ (w n)).re = rem n
      rw [congrFun hsplit_n n]; ring
    have hrem_sum : ∑' n : ℤ, rem n = rem (-1) + rem 2 :=
      (tsum_eq_sum (s := ({-1, 2} : Finset ℤ)) fun n hn ↦ by
        have hnm1 : n ≠ -1 := fun h ↦ hn (by simp [h])
        have hn2 : n ≠ 2 := fun h ↦ hn (by simp [h])
        by_cases h01 : n = 0 ∨ n = 1
        · rcases h01 with rfl | rfl <;> simp [rem, hw0, hw1]
        · simp [rem, hq_apply (n + 1), hq_apply (n - 1), show n + 1 ≠ 0 by omega,
            show n + 1 ≠ 1 by omega, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega]).trans
        (Finset.sum_pair (by decide))
    have hrem_bd : ∀ {n : ℤ} {a : ℂ}, q (n + 1) + q (n - 1) = a → ‖a‖ ≤ ‖x 0‖ →
        rem n ≤ ‖x 0‖ * ‖w‖ := fun {n a} ha ha_le ↦ by
      dsimp only [rem]; rw [ha]
      refine (le_abs_self _).trans ((re_mul_conj_le_norm _ _).trans ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num), Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hwn : ‖w n‖ ≤ 1 := (lpTwo_norm_apply_le w n).trans hw_le1
      have hwn' : ‖w n‖ ≤ ‖w‖ := lpTwo_norm_apply_le w n
      calc (1 / 2 : ℝ) * ‖(1 : ℂ) + (β : ℂ) * Complex.I‖ * ‖w n‖ ^ 2 * ‖a‖ * ‖w n‖
          ≤ (1 / 2 : ℝ) * 2 * 1 ^ 2 * ‖x 0‖ * ‖w‖ := by gcongr
        _ = ‖x 0‖ * ‖w‖ := by ring
    have hm1 := hrem_bd (n := -1) (a := x 0) (by
      rw [show (-1 : ℤ) + 1 = 0 by ring, show (-1 : ℤ) - 1 = -2 by ring, hq_apply 0,
        hq_apply (-2)]; simp) le_rfl
    have h2 := hrem_bd (n := 2) (a := -x 0) (by
      rw [show (2 : ℤ) + 1 = 3 by ring, show (2 : ℤ) - 1 = 1 by ring, hq_apply 3,
        hq_apply 1]; simp [hx1]) (by rw [norm_neg])
    have h_w_nl : ⟪salernoNonlinOp β 0 1 w, w⟫_ℝ ≤ 2 * ‖w‖ := by
      rw [lpTwo_inner_real_eq_tsum]
      have htsum_eq : ∑' n : ℤ, (salernoNonlinOp β 0 1 w n * starRingEnd ℂ (w n)).re =
          -(1 / 2 : ℝ) * ∑' n : ℤ, ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖w n‖ ^ 2 : ℂ) * (w (n + 1) + w (n - 1)))) * starRingEnd ℂ (w n)).re := by
        rw [← tsum_mul_left]; congr 1 with n; rw [salernoNonlinOp_apply]
        simp only [Complex.ofReal_zero, zero_mul, zero_add]
        have hcc : (-((1 : ℂ) + (β : ℂ) * Complex.I) * (((1 / 2 : ℝ) : ℂ) *
            ((‖w n‖ ^ 2 : ℂ) * (w (n + 1) + w (n - 1)))) * starRingEnd ℂ (w n)) =
            ((-(1 / 2 : ℝ) : ℝ) : ℂ) * ((((1 : ℂ) + (β : ℂ) * Complex.I) *
              ((‖w n‖ ^ 2 : ℂ) * (w (n + 1) + w (n - 1)))) * starRingEnd ℂ (w n)) := by
          push_cast; ring
        rw [hcc, Complex.re_ofReal_mul]
      rw [htsum_eq]
      have habs := abs_tsum_nonlocal_cubic_le β w
      have h4 := mul_le_mul_of_nonneg_left (lpTwo_tsum_norm_pow_four_le w)
        (show 0 ≤ 2 * Real.sqrt (1 + β ^ 2) by positivity)
      have hneg := neg_le_abs (∑' n : ℤ, ((((1 : ℂ) + (β : ℂ) * Complex.I) *
        ((‖w n‖ ^ 2 : ℂ) * (w (n + 1) + w (n - 1)))) * starRingEnd ℂ (w n)).re)
      have h1β' : Real.sqrt (1 + β ^ 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
      have hw4 : ‖w‖ ^ 4 ≤ ‖w‖ := (show ‖w‖ ^ 4 = ‖w‖ * ‖w‖ ^ 3 by ring).trans_le
        (mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ (norm_nonneg w) hw_le1))
      have hsqrt_bd : Real.sqrt (1 + β ^ 2) * ‖w‖ ^ 4 ≤ 2 * ‖w‖ :=
        mul_le_mul h1β' hw4 (by positivity) (by norm_num)
      linarith
    rw [lpTwo_inner_real_eq_tsum, hsplit_n,
      (lpTwo_summable_inner_mul_re (salernoNonlinOp β 0 1 w) w).tsum_add hs_rem, hrem_sum,
      ← lpTwo_inner_real_eq_tsum]; linarith
  rw [hsplit, inner_add_left, inner_add_left, inner_add_left, inner_add_left]
  change 2 * _ ≤ _; linarith

private lemma hc8_of_Z {z Z c : ℝ} (hZ : 100 ≤ Z) (hZc : 10 * |c| ≤ Z ^ 3) (hz : Z - 1 ≤ z) :
    8 * |c| ≤ z ^ 3 := by
  have hZ_pow : (8 : ℝ) * Z ^ 3 ≤ 10 * (Z - 1) ^ 3 := by
    have : (0 : ℝ) ≤ Z := by linarith
    nlinarith [sq_nonneg (Z - 100)]
  have h1 : (Z - 1) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by linarith) hz 3
  linarith

private lemma blowup_barrier_empty {α β δ c Z T : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hZ : 100 ≤ Z)
    (hZc : 10 * |c| ≤ Z ^ 3) {v₀ : lp (fun _ : ℤ ↦ ℂ) 2} (hR : reflectLp v₀ = v₀)
    (hv₀_z : Z ≤ ‖v₀ 0‖) (hv₀_w : ‖tailProjLp v₀‖ ≤ 1 / 4) {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ ((c : ℂ) • e0SubE1)) Set.univ v₀ T v) :
    {s ∈ Set.Icc 0 T | 3 / 4 ≤ ‖tailProjLp (v s)‖ ∨ ‖v s 0‖ ≤ Z - 1} = ∅ := by
  have hgR : reflectLp ((c : ℂ) • e0SubE1) = (c : ℂ) • e0SubE1 := by
    rw [reflectLp_smul_complex, reflectLp_e0SubE1]
  have hcont_w : ContinuousOn (fun s ↦ ‖tailProjLp (v s)‖) (Set.Icc 0 T) :=
    (tailProjLp.continuous.continuousOn.comp hv.continuousOn (Set.mapsTo_univ _ _)).norm
  have hcont_z : ContinuousOn (fun s ↦ ‖v s 0‖) (Set.Icc 0 T) :=
    (coordZeroCLM.continuous.continuousOn.comp hv.continuousOn (Set.mapsTo_univ _ _)).norm
  by_contra hne; rw [Set.eq_empty_iff_forall_notMem] at hne; push Not at hne
  obtain ⟨s₀, hs₀⟩ := hne
  let S : Set ℝ := {s ∈ Set.Icc 0 T | 3 / 4 ≤ ‖tailProjLp (v s)‖ ∨ ‖v s 0‖ ≤ Z - 1}
  have hS_closed : IsClosed S := by
    rw [show S = {s ∈ Set.Icc 0 T | 3 / 4 ≤ ‖tailProjLp (v s)‖} ∪
        {s ∈ Set.Icc 0 T | ‖v s 0‖ ≤ Z - 1} by ext s; simp [S]]
    exact (hcont_w.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
      (hcont_z.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨s₀, hs₀⟩ hS_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
    have hm := ht₁_mem.2; rw [← h0, hv.apply_zero] at hm
    rcases hm with h | h <;> linarith
  have hlt_b : ∀ s ∈ Set.Ico 0 t₁, ‖tailProjLp (v s)‖ < 3 / 4 ∧ Z - 1 < ‖v s 0‖ := fun s hs ↦ by
    by_contra hnot; apply not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩,
      by by_contra hnor; push Not at hnor; exact hnot hnor⟩) hs.2
  have hle_b : ∀ s ∈ Set.Icc 0 t₁, ‖tailProjLp (v s)‖ ≤ 3 / 4 ∧ Z - 1 ≤ ‖v s 0‖ := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hst
    · have hIoo : ∀ᶠ r in 𝓝[<] t₁, ‖tailProjLp (v r)‖ < 3 / 4 ∧ Z - 1 < ‖v r 0‖ :=
          Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) fun r hr ↦ hlt_b r ⟨hr.1.le, hr.2⟩
      exact ⟨le_of_tendsto (tendsto_nhdsLT_of_continuousOn ht₁_pos
          (hcont_w.mono (Icc_subset_Icc_right ht₁_mem.1.2))) (hIoo.mono fun _ h ↦ h.1.le),
        ge_of_tendsto (tendsto_nhdsLT_of_continuousOn ht₁_pos
          (hcont_z.mono (Icc_subset_Icc_right ht₁_mem.1.2))) (hIoo.mono fun _ h ↦ h.2.le)⟩
    · exact ⟨(hlt_b s ⟨hs.1, hst⟩).1.le, (hlt_b s ⟨hs.1, hst⟩).2.le⟩
  have hv_sub := hv.restrict_Icc ht₁_pos.le ht₁_mem.1.2
  have hdz_ge : ∀ s ∈ Set.Ioo 0 t₁, (1 / 2 : ℝ) * ‖v s 0‖ ^ 4 ≤
      2 * (nldglOp α β δ ((c : ℂ) • e0SubE1) (v s) 0 * starRingEnd ℂ (v s 0)).re :=
    fun s hs ↦ by
      have hbar := hle_b s (Ioo_subset_Icc_self hs)
      exact nldgl_coordZero_deriv_ge hα0 hα1 hβ0 hβ1 hδ2
        (nldgl_reflect_coord_one hgR hR hv (Ioo_subset_Icc_self
          ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩)).2
        (hbar.1.trans (by norm_num)) (by linarith [hbar.2]) (hc8_of_Z hZ hZc hbar.2)
  have hz_mono : ∀ s ∈ Set.Icc 0 t₁, Z ≤ ‖v s 0‖ := fun s hs ↦ by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₁)
      ((hcont_z.mono (Icc_subset_Icc_right ht₁_mem.1.2)).pow 2)
      (fun r hr ↦ by rw [interior_Icc] at hr; exact (hasDerivAt_coordZero_norm_sq hv_sub
        hr).hasDerivWithinAt)
      (fun r hr ↦ by rw [interior_Icc] at hr; exact le_trans (by positivity) (hdz_ge r hr))
    have hsq : ‖v 0 0‖ ^ 2 ≤ ‖v s 0‖ ^ 2 := hm ⟨le_rfl, ht₁_pos.le⟩ hs hs.1
    rw [hv.apply_zero] at hsq
    exact hv₀_z.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
  have ht₁_w : 3 / 4 ≤ ‖tailProjLp (v t₁)‖ :=
    ht₁_mem.2.resolve_right (not_le_of_gt (by linarith [hz_mono t₁ ⟨ht₁_pos.le, le_rfl⟩]))
  let η : ℝ := 1 / 100; let φ : ℝ → ℝ := fun s ↦ Real.sqrt (‖tailProjLp (v s)‖ ^ 2 + η ^ 2)
  let ψ : ℝ → ℝ := fun s ↦ 1 / 4 + 40 * (‖v 0 0‖)⁻¹ - 40 * (‖v s 0‖)⁻¹ + 2 * η
  have hz_pos : ∀ s ∈ Set.Icc 0 t₁, 0 < ‖v s 0‖ := fun s hs ↦ by linarith [hz_mono s hs]
  have hdiff_cont : ContinuousOn (fun s ↦ φ s - ψ s) (Set.Icc 0 t₁) :=
    (((hcont_w.mono (Icc_subset_Icc_right ht₁_mem.1.2)).pow 2).add continuousOn_const).sqrt.sub
      ((continuousOn_const.sub (continuousOn_const.mul ((hcont_z.mono
        (Icc_subset_Icc_right ht₁_mem.1.2)).inv₀ fun s hs ↦ (hz_pos s hs).ne'))).add
        continuousOn_const)
  have hdiff_deriv : ∀ s ∈ Set.Ioo 0 t₁, HasDerivAt (fun r ↦ φ r - ψ r)
      ((2 * ⟪nldglOp α β δ ((c : ℂ) • e0SubE1) (v s), tailProjLp (v s)⟫_ℝ) / (2 * φ s) -
        40 * (2 * (nldglOp α β δ ((c : ℂ) • e0SubE1) (v s) 0 * starRingEnd ℂ (v s 0)).re) /
          (2 * ‖v s 0‖ ^ 3)) s := fun s hs ↦ by
    have hφ_d : HasDerivAt φ
        ((2 * ⟪nldglOp α β δ ((c : ℂ) • e0SubE1) (v s), tailProjLp (v s)⟫_ℝ) / (2 * φ s)) s :=
      ((Real.hasDerivAt_sqrt (by positivity)).comp s
        ((hasDerivAt_tailProj_norm_sq hv_sub hs).add_const (η ^ 2))).congr_deriv (by
        dsimp [φ]; ring)
    have hz_norm_d : HasDerivAt (fun r ↦ ‖v r 0‖)
        ((2 * (nldglOp α β δ ((c : ℂ) • e0SubE1) (v s) 0 * starRingEnd ℂ (v s 0)).re) /
          (2 * ‖v s 0‖)) s := by
      rw [show (fun r ↦ ‖v r 0‖) = fun r ↦ Real.sqrt (‖v r 0‖ ^ 2) from
        funext fun r ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
      refine ((Real.hasDerivAt_sqrt (sq_pos_of_pos (hz_pos s
        (Ioo_subset_Icc_self hs))).ne').comp s (hasDerivAt_coordZero_norm_sq hv_sub
        hs)).congr_deriv ?_
      rw [Real.sqrt_sq (norm_nonneg _)]; ring
    have hinv_d : HasDerivAt (fun r ↦ 40 * (‖v r 0‖)⁻¹)
        (-(40 * (2 * (nldglOp α β δ ((c : ℂ) • e0SubE1) (v s) 0 *
          starRingEnd ℂ (v s 0)).re) / (2 * ‖v s 0‖ ^ 3))) s := by
      have hzne : ‖v s 0‖ ≠ 0 := (hz_pos s (Ioo_subset_Icc_self hs)).ne'
      refine ((hz_norm_d.inv hzne).const_mul 40).congr_deriv ?_; field_simp [hzne]
    exact hφ_d.sub ((((hasDerivAt_const s (1 / 4 + 40 * (‖v 0 0‖)⁻¹)).sub hinv_d).add_const
      (2 * η)).congr_deriv (by ring))
  have hdiff_nonpos : ∀ s ∈ Set.Ioo 0 t₁,
      (2 * ⟪nldglOp α β δ ((c : ℂ) • e0SubE1) (v s), tailProjLp (v s)⟫_ℝ) / (2 * φ s) -
        40 * (2 * (nldglOp α β δ ((c : ℂ) • e0SubE1) (v s) 0 * starRingEnd ℂ (v s 0)).re) /
          (2 * ‖v s 0‖ ^ 3) ≤ 0 := fun s hs ↦ by
    have hbar := hle_b s (Ioo_subset_Icc_self hs)
    have hw_deriv := nldgl_tailProj_deriv_le (c := c) hα0 hα1 hβ0 hβ1 hδ0
      (nldgl_reflect_coord_one hgR hR hv (Ioo_subset_Icc_self
        ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩)).2 (hbar.1.trans (by norm_num))
    have hz_100 : 100 ≤ ‖v s 0‖ := hZ.trans (hz_mono s (Ioo_subset_Icc_self hs))
    have hφ_pos : 0 < φ s := by dsimp [φ]; positivity
    have hw_le_φ : ‖tailProjLp (v s)‖ ≤ φ s :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg η]))
    have hdw_le : 2 * ⟪nldglOp α β δ ((c : ℂ) • e0SubE1) (v s), tailProjLp (v s)⟫_ℝ ≤
        13 * ‖v s 0‖ * φ s :=
      hw_deriv.trans ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hw_le_φ (by linarith)))
    have hterm1 : (2 * ⟪nldglOp α β δ ((c : ℂ) • e0SubE1) (v s), tailProjLp (v s)⟫_ℝ) /
        (2 * φ s) ≤ (13 / 2 : ℝ) * ‖v s 0‖ := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have hterm2 : 10 * ‖v s 0‖ ≤
        40 * (2 * (nldglOp α β δ ((c : ℂ) • e0SubE1) (v s) 0 * starRingEnd ℂ (v s 0)).re) /
          (2 * ‖v s 0‖ ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      calc 10 * ‖v s 0‖ * (2 * ‖v s 0‖ ^ 3) = 40 * ((1 / 2 : ℝ) * ‖v s 0‖ ^ 4) := by ring
        _ ≤ 40 * (2 * (nldglOp α β δ ((c : ℂ) • e0SubE1) (v s) 0 *
              starRingEnd ℂ (v s 0)).re) := mul_le_mul_of_nonneg_left (hdz_ge s hs) (by norm_num)
    linarith
  have hgr := scalar_gronwall_le_of_deriv_le hdiff_cont hdiff_deriv hdiff_nonpos t₁
    ⟨ht₁_pos.le, le_rfl⟩
  rw [zero_mul, add_zero] at hgr
  have hφ0 : φ 0 ≤ ‖tailProjLp v₀‖ + η := by
    dsimp [φ]; rw [hv.apply_zero]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [norm_nonneg (tailProjLp v₀), show 0 ≤ η by norm_num]⟩
  have hψ0 : ψ 0 = 1 / 4 + 2 * η := by dsimp [ψ]; ring
  have hw_t₁ : ‖tailProjLp (v t₁)‖ ≤ φ t₁ :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg η]))
  have hdiv0 : 40 * (‖v 0 0‖)⁻¹ ≤ 40 / 100 := by
    rw [hv.apply_zero, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (hZ.trans hv₀_z)
  have hdiv_t : 0 ≤ 40 * (‖v t₁ 0‖)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.mpr (norm_nonneg _))
  dsimp [ψ] at hgr hψ0; dsimp [η] at hφ0 hψ0 hgr; linarith

private lemma blowup_horizon_le {α β δ c Z T : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hZ : 100 ≤ Z)
    (hZc : 10 * |c| ≤ Z ^ 3) {v₀ : lp (fun _ : ℤ ↦ ℂ) 2} (hR : reflectLp v₀ = v₀)
    (hv₀_z : Z ≤ ‖v₀ 0‖) (hv₀_w : ‖tailProjLp v₀‖ ≤ 1 / 4) {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ ((c : ℂ) • e0SubE1)) Set.univ v₀ T v) :
    T ≤ 2 / Z ^ 2 := by
  have hT : 0 ≤ T := hv.nonneg
  have hgR : reflectLp ((c : ℂ) • e0SubE1) = (c : ℂ) • e0SubE1 := by
    rw [reflectLp_smul_complex, reflectLp_e0SubE1]
  have hcont_z : ContinuousOn (fun s ↦ ‖v s 0‖) (Set.Icc 0 T) :=
    (coordZeroCLM.continuous.continuousOn.comp hv.continuousOn (Set.mapsTo_univ _ _)).norm
  have hS_empty := blowup_barrier_empty hα0 hα1 hβ0 hβ1 hδ0 hδ2 hZ hZc hR hv₀_z hv₀_w hv
  have hlt_all : ∀ s ∈ Set.Icc 0 T, ‖tailProjLp (v s)‖ < 3 / 4 ∧ Z - 1 < ‖v s 0‖ := fun s hs ↦ by
    by_contra hnot; rw [← Set.mem_empty_iff_false s, ← hS_empty]
    exact ⟨hs, by by_contra hnor; push Not at hnor; exact hnot hnor⟩
  have hz_pos : ∀ s ∈ Set.Icc 0 T, 0 < ‖v s 0‖ := fun s hs ↦ by linarith [(hlt_all s hs).2]
  let χ : ℝ → ℝ := fun s ↦ (‖v s 0‖ ^ 2)⁻¹ + s / 2
  have hχ_cont : ContinuousOn χ (Set.Icc 0 T) :=
    ((hcont_z.pow 2).inv₀ fun s hs ↦ (sq_pos_of_pos (hz_pos s hs)).ne').add
      (continuousOn_id.div_const 2)
  have hχ_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt χ
      (-(2 * (nldglOp α β δ ((c : ℂ) • e0SubE1) (v s) 0 * starRingEnd ℂ (v s 0)).re) /
          ‖v s 0‖ ^ 4 + 1 / 2) s := fun s hs ↦ by
    have hinv := (hasDerivAt_coordZero_norm_sq hv hs).inv
      (sq_pos_of_pos (hz_pos s (Ioo_subset_Icc_self hs))).ne'
    have hid : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' s).mul_const (2⁻¹ : ℝ)
    refine (hinv.add hid).congr_deriv ?_; rw [show (‖v s 0‖ ^ 2) ^ 2 = ‖v s 0‖ ^ 4 by ring]
  have hχ_nonpos : ∀ s ∈ Set.Ioo 0 T,
      -(2 * (nldglOp α β δ ((c : ℂ) • e0SubE1) (v s) 0 * starRingEnd ℂ (v s 0)).re) /
          ‖v s 0‖ ^ 4 + 1 / 2 ≤ 0 := fun s hs ↦ by
    have hbar := hlt_all s (Ioo_subset_Icc_self hs)
    have hdz := nldgl_coordZero_deriv_ge hα0 hα1 hβ0 hβ1 hδ2
      (nldgl_reflect_coord_one hgR hR hv (Ioo_subset_Icc_self hs)).2
      (hbar.1.le.trans (by norm_num)) (by linarith [hbar.2]) (hc8_of_Z hZ hZc hbar.2.le)
    have hz4_pos : 0 < ‖v s 0‖ ^ 4 := pow_pos (hz_pos s (Ioo_subset_Icc_self hs)) 4
    have hdiv : 1 / 2 ≤ (2 * (nldglOp α β δ ((c : ℂ) • e0SubE1) (v s) 0 *
        starRingEnd ℂ (v s 0)).re) / ‖v s 0‖ ^ 4 :=
      (div_le_div_iff₀ two_pos hz4_pos).mpr (by linarith)
    rw [neg_div]; linarith
  have hgr := scalar_gronwall_le_of_deriv_le hχ_cont hχ_deriv hχ_nonpos T ⟨hT, le_rfl⟩
  rw [zero_mul, add_zero] at hgr
  have hT_pos : 0 < (‖v T 0‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hz_pos T ⟨hT, le_rfl⟩))
  have h0_le : (‖v 0 0‖ ^ 2)⁻¹ ≤ 1 / Z ^ 2 := by
    rw [hv.apply_zero, one_div]; exact inv_anti₀ (by positivity) (by gcongr)
  dsimp [χ] at hgr; have h2 : (2 / Z ^ 2 : ℝ) = 2 * (1 / Z ^ 2) := (by ring); linarith

private lemma maxExistenceTime_lt_one_of_blowup {α β δ c Z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hZ : 100 ≤ Z)
    (hZc : 10 * |c| ≤ Z ^ 3) {v₀ : lp (fun _ : ℤ ↦ ℂ) 2} (hR : reflectLp v₀ = v₀)
    (hv₀_z : Z ≤ ‖v₀ 0‖) (hv₀_w : ‖tailProjLp v₀‖ ≤ 1 / 4) :
    maxExistenceTime α β 0 1 δ ((c : ℂ) • e0SubE1) v₀ < ENNReal.ofReal 1 ∧
      ¬ ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsGlobalForwardODESol (nldglOp α β δ ((c : ℂ) • e0SubE1)) Set.univ v₀ v := by
  have h_le : maxExistenceTime α β 0 1 δ ((c : ℂ) • e0SubE1) v₀ ≤ ENNReal.ofReal (2 / Z ^ 2) := by
    rw [maxExistenceTime_def]; refine sSup_le ?_
    rintro _ ⟨T, ⟨v, hv⟩, rfl⟩
    exact ENNReal.ofReal_le_ofReal (blowup_horizon_le hα0 hα1 hβ0 hβ1 hδ0 hδ2 hZ hZc hR
      hv₀_z hv₀_w (by simpa only [nldglOp_def] using hv))
  have hlt : ENNReal.ofReal (2 / Z ^ 2) < ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_lt_ofReal_iff zero_lt_one, div_lt_one (by positivity)]; nlinarith
  have hmax_lt := h_le.trans_lt hlt
  refine ⟨hmax_lt, fun ⟨v, hv⟩ ↦ ?_⟩
  have htop := (maxExistenceTime_eq_top_iff α β 0 1 δ ((c : ℂ) • e0SubE1) v₀).mpr
    ⟨v, by simpa only [nldglOp_def] using hv⟩
  rw [htop] at hmax_lt; exact not_lt_of_ge le_top (hmax_lt.trans ENNReal.ofReal_lt_top)

private lemma blowup_init_props :
    let v₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((100 : ℝ) : ℂ) • e0SubE1
    reflectLp v₀ = v₀ ∧ (100 : ℝ) ≤ ‖v₀ 0‖ ∧ ‖tailProjLp v₀‖ ≤ 1 / 4 := by
  let v₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((100 : ℝ) : ℂ) • e0SubE1
  refine ⟨by rw [reflectLp_smul_complex, reflectLp_e0SubE1], ?_, ?_⟩
  · rw [show v₀ 0 = ((100 : ℝ) : ℂ) * e0SubE1 0 from rfl, e0SubE1_apply]; simp
  · rw [tailProjLp_smul_complex, tailProjLp_e0SubE1, smul_zero, norm_zero]; norm_num

/-- There exist $\alpha, \beta > 0$, $\delta > 1$, $g \ne 0$, and $v^0 \in \ell^2(\mathbb{Z},
\mathbb{C})$ with `nldglDisc β δ g < 0` whose maximal existence time satisfies
`maxExistenceTime α β 0 1 δ g v₀ < ENNReal.ofReal 1` (and `< ⊤`), admitting no global forward
solution of `DiscreteGL.nldglOp`. -/
theorem exists_blowup_nldgl_of_disc_neg :
    ∃ (α β δ : ℝ) (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2),
      0 < α ∧ 0 < β ∧ 1 < δ ∧ g ≠ 0 ∧ nldglDisc β δ g < 0 ∧
      maxExistenceTime α β 0 1 δ g v₀ < ENNReal.ofReal 1 ∧
      maxExistenceTime α β 0 1 δ g v₀ < ⊤ ∧
      ¬ ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v := by
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((10 : ℝ) : ℂ) • e0SubE1
  let v₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((100 : ℝ) : ℂ) • e0SubE1
  have hg_norm_sq : ‖g‖ ^ 2 = 200 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), mul_pow,
      norm_sq_e0SubE1]; norm_num
  have hg_ne : g ≠ 0 := fun h ↦ by rw [h, norm_zero] at hg_norm_sq; norm_num at hg_norm_sq
  have hD : nldglDisc 1 2 g < 0 := by
    rw [nldglDisc_neg_iff 1 one_lt_two g, hg_norm_sq]
    have hsq : (1 : ℝ) ≤ Real.sqrt (1 + (1 : ℝ) ^ 2) := Real.one_le_sqrt.mpr (by norm_num)
    nlinarith
  obtain ⟨hv₀_R, hv₀_z, hv₀_w⟩ := blowup_init_props
  obtain ⟨hmax, hno⟩ := maxExistenceTime_lt_one_of_blowup (c := 10) zero_le_one le_rfl
    zero_le_one le_rfl (by norm_num) le_rfl le_rfl (by norm_num) hv₀_R hv₀_z hv₀_w
  exact ⟨1, 1, 2, g, v₀, one_pos, one_pos, one_lt_two, hg_ne, hD, hmax,
    hmax.trans ENNReal.ofReal_lt_top, hno⟩

/-- For zero forcing ($g = 0$), there exist $\alpha, \beta > 0$ and $v^0 \in \ell^2(\mathbb{Z},
\mathbb{C})$ such that for every $\delta \in [0, 2]$, the maximal NL-DGL existence time satisfies
`maxExistenceTime α β 0 1 δ 0 v₀ < ENNReal.ofReal 1` (and `< ⊤`), with no global forward
solution. -/
theorem exists_blowup_nldgl_zero_forcing :
    ∃ (α β : ℝ) (v₀ : lp (fun _ : ℤ ↦ ℂ) 2),
      0 < α ∧ 0 < β ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) 2,
        maxExistenceTime α β 0 1 δ 0 v₀ < ENNReal.ofReal 1 ∧
        maxExistenceTime α β 0 1 δ 0 v₀ < ⊤ ∧
        ¬ ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
          ODE.IsGlobalForwardODESol (nldglOp α β δ 0) Set.univ v₀ v := by
  let v₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((100 : ℝ) : ℂ) • e0SubE1
  obtain ⟨hv₀_R, hv₀_z, hv₀_w⟩ := blowup_init_props
  refine ⟨1, 1, v₀, one_pos, one_pos, fun δ hδ ↦ ?_⟩
  have hzero : ((0 : ℝ) : ℂ) • e0SubE1 = 0 := by simp
  obtain ⟨hmax, hno⟩ := maxExistenceTime_lt_one_of_blowup (c := 0) zero_le_one le_rfl
    zero_le_one le_rfl hδ.1 hδ.2 le_rfl (by norm_num) hv₀_R hv₀_z hv₀_w
  rw [hzero] at hmax hno; exact ⟨hmax, hmax.trans ENNReal.ofReal_lt_top, hno⟩

private lemma nldgl_coordZero_re_ge {x : lp (fun _ : ℤ ↦ ℂ) 2} (hx1 : x 1 = -x 0)
    (hw : ‖tailProjLp x‖ ≤ 1 / 4) (hz : ‖x 0‖ ≤ 500) (hre_lo : -1 ≤ (x 0).re) :
    (9 * 10 ^ 6 : ℝ) ≤
      (nldglOp (1 / 1000) (1 / 1000) 2 (((10 ^ 7 : ℝ) : ℂ) • e0SubE1) x 0).re := by
  let α : ℝ := 1 / 1000; let β : ℝ := 1 / 1000; let c : ℝ := 10 ^ 7
  let z := x 0; let y := x (-1)
  have hy_norm : ‖y‖ ≤ 1 / 4 :=
    (show y = tailProjLp x (-1) by simp [y, tailProjLp_apply]) ▸
      (lpTwo_norm_apply_le (tailProjLp x) (-1)).trans hw
  rw [nldglOp_apply_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e0SubE1_apply]
  simp only [↓reduceIte, mul_one, show (0 : ℤ) + 1 = 1 by ring, show (0 : ℤ) - 1 = -1 by ring,
    hx1]
  have halg : ((1 - (2 : ℝ) : ℝ) : ℂ) * z + ((1 : ℂ) + (α : ℂ) * Complex.I) * (-z - 2 * z + y) -
      ((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℂ) * (-z + y)) +
      (c : ℂ) =
      ((-4 : ℝ) : ℂ) * z - ((3 * α : ℝ) : ℂ) * (Complex.I * z) +
        ((1 : ℂ) + (α : ℂ) * Complex.I) * y + (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : ℂ) * z +
        (((1 / 2 : ℝ) * β * ‖z‖ ^ 2 : ℝ) : ℂ) * (Complex.I * z) -
        ((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ) * y +
        (c : ℂ) := by push_cast; ring
  change _ ≤ (((1 - (2 : ℝ) : ℝ) : ℂ) * z + ((1 : ℂ) + (α : ℂ) * Complex.I) * (-z - 2 * z + y) -
    ((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℂ) * (-z + y)) +
    (c : ℂ)).re
  rw [halg]; simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [show (Complex.I * z).re = -z.im by simp]
  have h1α := norm_one_add_mul_I_le_two (r := α) (by norm_num) (by norm_num)
  have h1β := norm_one_add_mul_I_le_two (r := β) (by norm_num) (by norm_num)
  have ht_y1 : |(((1 : ℂ) + (α : ℂ) * Complex.I) * y).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul]
    calc ‖(1 : ℂ) + (α : ℂ) * Complex.I‖ * ‖y‖ ≤ 2 * (1 / 4) := by gcongr
      _ ≤ 1 := by norm_num
  have ht_y2 : |(((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ) *
      y).re| ≤ 500 ^ 2 / 4 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hz2 : ‖z‖ ^ 2 ≤ 500 ^ 2 := by nlinarith [hz, norm_nonneg z]
    calc (1 / 2 : ℝ) * ‖(1 : ℂ) + (β : ℂ) * Complex.I‖ * ‖z‖ ^ 2 * ‖y‖
        ≤ (1 / 2 : ℝ) * 2 * 500 ^ 2 * (1 / 4) := by gcongr
      _ = 500 ^ 2 / 4 := by ring
  have hzre : |z.re| ≤ 500 := (Complex.abs_re_le_norm z).trans hz
  have hzim : |z.im| ≤ 500 := (Complex.abs_im_le_norm z).trans hz
  have hz2 : ‖z‖ ^ 2 ≤ 500 ^ 2 := by nlinarith [hz, norm_nonneg z]
  have hz_sq_ge : -(1 / 2 : ℝ) * 500 ^ 2 ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 * z.re := by
    by_cases hz0 : 0 ≤ z.re
    · exact le_trans (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hz0)
    · nlinarith [sq_nonneg ‖z‖]
  have him_bd : (1 / 2 : ℝ) * β * ‖z‖ ^ 2 * (-z.im) ≥ -(500 ^ 3 / 2000) := by
    have h2 := abs_le.mp hzim; dsimp [β]; nlinarith [sq_nonneg ‖z‖]
  have hre_bd : -2000 ≤ (-4 : ℝ) * z.re := by linarith [(abs_le.mp hzre).2]
  have h3im : -(3 * α * -z.im) ≥ -2 := by have h2 := abs_le.mp hzim; dsimp [α]; linarith
  have ha1 := (abs_le.mp ht_y1).1; have ha2 := (abs_le.mp ht_y2).2
  dsimp [α, β, c] at *; linarith

/-- There exist $\alpha, \beta > 0$, $\delta > 1$, and $g \ne 0$ with `nldglDisc β δ g < 0`
such that $v^0 = 0$ satisfies $\|0\|^2 \le \frac{\delta - 1}{2\sqrt{1 + \beta^2}}$ yet
`maxExistenceTime α β 0 1 δ g 0 < ENNReal.ofReal 1`, admitting no global forward NL-DGL solution
from $0$. -/
theorem not_absorbing_ball_of_disc_neg :
    ∃ (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2),
      0 < α ∧ 0 < β ∧ 1 < δ ∧ g ≠ 0 ∧ nldglDisc β δ g < 0 ∧
      ‖(0 : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 ≤ (δ - 1) / (2 * Real.sqrt (1 + β ^ 2)) ∧
      maxExistenceTime α β 0 1 δ g 0 < ENNReal.ofReal 1 ∧
      ¬ ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ 0 v := by
  let α : ℝ := 1 / 1000; let β : ℝ := 1 / 1000; let c : ℝ := 10 ^ 7
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := (c : ℂ) • e0SubE1
  have hg_norm_sq : ‖g‖ ^ 2 = 2 * c ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [c]; norm_num), mul_pow,
      norm_sq_e0SubE1]; ring
  have hg_ne : g ≠ 0 := fun h ↦ by rw [h, norm_zero] at hg_norm_sq; dsimp [c] at *; norm_num at *
  have hD : nldglDisc β 2 g < 0 := by
    rw [nldglDisc_neg_iff β one_lt_two g, hg_norm_sq]
    have hsq : (1 : ℝ) ≤ Real.sqrt (1 + β ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg β])
    have hlt : (2 - 1 : ℝ) ^ 3 < 8 * 1 * (2 * c ^ 2) := by dsimp [c]; norm_num
    nlinarith [sq_nonneg c]
  have hgR : reflectLp g = g := by rw [reflectLp_smul_complex, reflectLp_e0SubE1]
  have h0R : reflectLp (0 : lp (fun _ : ℤ ↦ ℂ) 2) = 0 := map_zero _
  have hno_half : ¬ ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (nldglOp α β 2 g) Set.univ 0 (1 / 2) v := by
    rintro ⟨v, hv⟩
    let T₀ : ℝ := 1 / 15000
    let S₀ : Set ℝ :=
      {s ∈ Set.Icc 0 T₀ | 1 / 4 ≤ ‖tailProjLp (v s)‖ ∨ 500 ≤ ‖v s 0‖ ∨ (v s 0).re ≤ -1}
    have hv_T₀_le : T₀ ≤ 1 / 2 := by dsimp [T₀]; norm_num
    have hv_T₀ := hv.restrict_Icc (by dsimp [T₀]; norm_num) hv_T₀_le
    have hcont_w : ContinuousOn (fun s ↦ ‖tailProjLp (v s)‖) (Set.Icc 0 T₀) :=
      (tailProjLp.continuous.continuousOn.comp hv_T₀.continuousOn (Set.mapsTo_univ _ _)).norm
    have hcont_z : ContinuousOn (fun s ↦ ‖v s 0‖) (Set.Icc 0 T₀) :=
      (coordZeroCLM.continuous.continuousOn.comp hv_T₀.continuousOn (Set.mapsTo_univ _ _)).norm
    have hcont_re : ContinuousOn (fun s ↦ (v s 0).re) (Set.Icc 0 T₀) :=
      Complex.continuous_re.continuousOn.comp
        (coordZeroCLM.continuous.continuousOn.comp hv_T₀.continuousOn (Set.mapsTo_univ _ _))
        (Set.mapsTo_univ _ _)
    have hS_ne : S₀.Nonempty := by
      by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty] at h_emp
      have hnot_mem : ∀ s ∈ Set.Icc 0 T₀,
          ‖tailProjLp (v s)‖ < 1 / 4 ∧ ‖v s 0‖ < 500 ∧ -1 < (v s 0).re := fun s hs ↦ by
        by_contra hnot; rw [← Set.mem_empty_iff_false s, ← h_emp]
        exact ⟨hs, by by_contra hnor; push Not at hnor; exact hnot hnor⟩
      have hgr := scalar_gronwall_le_of_deriv_le hcont_re.neg
        (fun s hs ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
          (coordZeroCLM.hasFDerivAt.comp_hasDerivAt s (hv_T₀.hasDerivAt hs))).neg)
        (fun s hs ↦ neg_le_neg (by
          have hbar := hnot_mem s (Ioo_subset_Icc_self hs)
          exact nldgl_coordZero_re_ge (nldgl_reflect_coord_one hgR h0R hv_T₀
            (Ioo_subset_Icc_self hs)).2 hbar.1.le hbar.2.1.le hbar.2.2.le))
        T₀ ⟨by dsimp [T₀]; norm_num, le_rfl⟩
      have hv0_re : (v 0 0).re = 0 := by rw [hv.apply_zero]; simp
      have hT0_lt := (hnot_mem T₀ ⟨by dsimp [T₀]; norm_num, le_rfl⟩).2.1
      have hre_le := (le_abs_self _).trans (Complex.abs_re_le_norm (v T₀ 0))
      dsimp [T₀] at hgr; rw [hv0_re, neg_zero, zero_add] at hgr; linarith
    have hS_closed : IsClosed S₀ := by
      rw [show S₀ = ({s ∈ Set.Icc 0 T₀ | 1 / 4 ≤ ‖tailProjLp (v s)‖} ∪
          {s ∈ Set.Icc 0 T₀ | 500 ≤ ‖v s 0‖}) ∪ {s ∈ Set.Icc 0 T₀ | (v s 0).re ≤ -1} by
        ext s; simp only [S₀, Set.mem_ofPred_eq, Set.mem_union]; tauto]
      exact ((hcont_w.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
        (hcont_z.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)).union
        (hcont_re.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    have hS_bdd : BddBelow S₀ := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₀ : ℝ := sInf S₀
    have ht₀_mem : t₀ ∈ S₀ := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
      have hm := ht₀_mem.2; rw [← h0, hv.apply_zero] at hm
      rcases hm with h | h | h <;> simp at h <;> linarith
    have hlt_b : ∀ s ∈ Set.Ico 0 t₀,
        ‖tailProjLp (v s)‖ < 1 / 4 ∧ ‖v s 0‖ < 500 ∧ -1 < (v s 0).re := fun s hs ↦ by
      by_contra hnot; apply not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩,
        by by_contra hnor; push Not at hnor; exact hnot hnor⟩) hs.2
    have hle_b : ∀ s ∈ Set.Icc 0 t₀,
        ‖tailProjLp (v s)‖ ≤ 1 / 4 ∧ ‖v s 0‖ ≤ 500 ∧ -1 ≤ (v s 0).re := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hst
      · have hIoo : ∀ᶠ r in 𝓝[<] t₀,
            ‖tailProjLp (v r)‖ < 1 / 4 ∧ ‖v r 0‖ < 500 ∧ -1 < (v r 0).re :=
          Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) fun r hr ↦ hlt_b r ⟨hr.1.le, hr.2⟩
        exact ⟨le_of_tendsto (tendsto_nhdsLT_of_continuousOn ht₀_pos (hcont_w.mono
            (Icc_subset_Icc_right ht₀_mem.1.2))) (hIoo.mono fun _ h ↦ h.1.le),
          le_of_tendsto (tendsto_nhdsLT_of_continuousOn ht₀_pos (hcont_z.mono
            (Icc_subset_Icc_right ht₀_mem.1.2))) (hIoo.mono fun _ h ↦ h.2.1.le),
          ge_of_tendsto (tendsto_nhdsLT_of_continuousOn ht₀_pos (hcont_re.mono
            (Icc_subset_Icc_right ht₀_mem.1.2))) (hIoo.mono fun _ h ↦ h.2.2.le)⟩
      · exact ⟨(hlt_b s ⟨hs.1, hst⟩).1.le, (hlt_b s ⟨hs.1, hst⟩).2.1.le,
          (hlt_b s ⟨hs.1, hst⟩).2.2.le⟩
    have hv_t₀ := hv_T₀.restrict_Icc ht₀_pos.le ht₀_mem.1.2
    have hw_bound : ‖tailProjLp (v t₀)‖ ≤ 3005 * t₀ := by
      have hgr := scalar_norm_gronwall_le_zero (b := 3005)
        (hcont_w.mono (Icc_subset_Icc_right ht₀_mem.1.2))
        (fun _ _ ↦ norm_nonneg _) (fun s hs ↦ hasDerivAt_tailProj_norm_sq hv_t₀ hs)
        (fun s hs ↦ by
          have hbar := hle_b s (Ioo_subset_Icc_self hs)
          have hd := nldgl_tailProj_deriv_le (α := α) (β := β) (δ := 2) (c := c)
            (by dsimp [α]; norm_num) (by dsimp [α]; norm_num) (by dsimp [β]; norm_num)
            (by dsimp [β]; norm_num) (by norm_num) (nldgl_reflect_coord_one hgR h0R hv_t₀
              (Ioo_subset_Icc_self hs)).2 (hbar.1.trans (by norm_num))
          exact hd.trans (mul_le_mul_of_nonneg_right (by linarith [hbar.2.1]) (norm_nonneg _)))
        (by norm_num) t₀ ⟨ht₀_pos.le, le_rfl⟩
      rw [hv.apply_zero, map_zero, norm_zero, zero_add] at hgr; exact hgr
    have hre_mono : ∀ s ∈ Set.Icc 0 t₀, 0 ≤ (v s 0).re := fun s hs ↦ by
      have hmon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
        (hcont_re.mono (Icc_subset_Icc_right ht₀_mem.1.2))
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
            (coordZeroCLM.hasFDerivAt.comp_hasDerivAt r (hv_t₀.hasDerivAt hr))).hasDerivWithinAt)
        (fun r hr ↦ by
          rw [interior_Icc] at hr; have hbar := hle_b r (Ioo_subset_Icc_self hr)
          exact le_trans (by norm_num) (nldgl_coordZero_re_ge (nldgl_reflect_coord_one hgR h0R hv_t₀
            (Ioo_subset_Icc_self hr)).2 hbar.1 hbar.2.1 hbar.2.2))
      simpa [hv.apply_zero] using hmon ⟨le_rfl, ht₀_pos.le⟩ hs hs.1
    have ht₀_le : t₀ ≤ 1 / 15000 := ht₀_mem.1.2
    have hw_lt : ‖tailProjLp (v t₀)‖ < 1 / 4 := by linarith
    have hre_gt : -1 < (v t₀ 0).re := by linarith [hre_mono t₀ ⟨ht₀_pos.le, le_rfl⟩]
    have hz_500 : 500 ≤ ‖v t₀ 0‖ :=
      (ht₀_mem.2.resolve_left (not_le_of_gt hw_lt)).resolve_right (not_le_of_gt hre_gt)
    have hle_rem := blowup_horizon_le (Z := 500) (c := c) (by dsimp [α]; norm_num)
      (by dsimp [α]; norm_num) (by dsimp [β]; norm_num) (by dsimp [β]; norm_num)
      (by norm_num) le_rfl (by norm_num) (by dsimp [c]; norm_num)
      (nldgl_reflect_coord_one hgR h0R hv (t := t₀) ⟨ht₀_pos.le, ht₀_mem.1.2.trans hv_T₀_le⟩).1
      hz_500 hw_lt.le (hv.shift ⟨ht₀_pos.le, ht₀_mem.1.2.trans hv_T₀_le⟩)
    linarith
  have hmax_le : maxExistenceTime α β 0 1 2 g 0 ≤ ENNReal.ofReal (1 / 2) := by
    rw [maxExistenceTime_def]; refine sSup_le ?_; rintro _ ⟨T, ⟨v, hv⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_; by_contra hlt; push Not at hlt
    exact hno_half ⟨v, (by simpa only [nldglOp_def] using hv :
      ODE.IsLocalForwardODESol (nldglOp α β 2 g) Set.univ 0 T v).restrict_Icc (by norm_num)
      hlt.le⟩
  have hmax_lt := hmax_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
  have h0_mem : ‖(0 : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 ≤ (2 - 1) / (2 * Real.sqrt (1 + β ^ 2)) := by
    rw [norm_zero, zero_pow two_ne_zero]; positivity
  exact ⟨α, β, 2, g, by norm_num, by norm_num, one_lt_two, hg_ne, hD, h0_mem, hmax_lt,
    fun ⟨v, hv⟩ ↦ hno_half ⟨v, hv.restrict_Icc (by norm_num)⟩⟩

end ErratumThree

/-! ### 4. Erratum 5: Closeness of L-DGL and NL-DGL Under Nonzero Forcing -/

section ErratumFiveCloseness

private lemma ldglOp_ne_nldglOp_of_ne_zero (α β δ : ℝ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) {w : lp (fun _ : ℤ ↦ ℂ) 2} (hw : w ≠ 0) :
    ldglOp α β δ g w ≠ nldglOp α β δ g w := by
  intro heq
  have hmid : ∀ n : ℤ, w n ≠ 0 → w n = (1 / 2 : ℂ) * (w (n + 1) + w (n - 1)) := by
    intro n hwn
    have hcoord := congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x n) heq
    rw [ldglOp_apply_apply, nldglOp_apply_apply] at hcoord
    have hnl : ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖w n‖ ^ 2 : ℂ) * w n) =
        ((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖w n‖ ^ 2 : ℂ) * (w (n + 1) + w (n - 1))) := by linear_combination -hcoord
    have hc_ne : (1 : ℂ) + (β : ℂ) * Complex.I ≠ 0 := fun h ↦ by
      simpa using congrArg Complex.re h
    have hnw_ne : (‖w n‖ ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hwn)).ne'
    apply mul_left_cancel₀ hnw_ne; apply mul_left_cancel₀ hc_ne
    calc ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖w n‖ ^ 2 : ℂ) * w n)
        = ((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖w n‖ ^ 2 : ℂ) * (w (n + 1) + w (n - 1))) := hnl
      _ = ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖w n‖ ^ 2 : ℂ) *
            ((1 / 2 : ℂ) * (w (n + 1) + w (n - 1)))) := by push_cast; ring
  have hne_coord : ∃ k : ℤ, w k ≠ 0 := by
    by_contra h_all; push Not at h_all; exact hw (lp.ext (funext h_all))
  obtain ⟨k, hk⟩ := hne_coord
  have htend : Tendsto (fun n : ℤ ↦ ‖w n‖ ^ 2) cofinite (𝓝 0) :=
    (lpTwo_summable_norm_sq w).tendsto_cofinite_zero
  have hfin : {n : ℤ | ¬ ‖w n‖ ^ 2 < ‖w k‖ ^ 2}.Finite :=
    htend (Iio_mem_nhds (sq_pos_of_pos (norm_pos_iff.mpr hk)))
  let F : Finset ℤ := hfin.toFinset
  have hkF : k ∈ F := hfin.mem_toFinset.mpr (not_lt.mpr le_rfl)
  obtain ⟨n₀, _, hn₀_max⟩ := Finset.exists_max_image F (fun n ↦ ‖w n‖) ⟨k, hkF⟩
  have hmax : ∀ n : ℤ, ‖w n‖ ≤ ‖w n₀‖ := fun n ↦ by
    by_cases hn : n ∈ F
    · exact hn₀_max n hn
    · have hlt : ‖w n‖ ^ 2 < ‖w k‖ ^ 2 := by by_contra hnot; exact hn (hfin.mem_toFinset.mpr hnot)
      exact ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt).le.trans (hn₀_max k hkF)
  have hn₀_pos : 0 < ‖w n₀‖ := (norm_pos_iff.mpr hk).trans_le (hmax k)
  have hchain : ∀ m : ℕ, ‖w (n₀ + m)‖ = ‖w n₀‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have heqm := hmid (n₀ + m) (norm_pos_iff.mp (ih ▸ hn₀_pos))
      have hnorm : ‖w (n₀ + m)‖ ≤ (1 / 2 : ℝ) * (‖w (n₀ + m + 1)‖ + ‖w (n₀ + m - 1)‖) := by
        calc ‖w (n₀ + m)‖ = ‖(1 / 2 : ℂ) * (w (n₀ + m + 1) + w (n₀ + m - 1))‖ :=
            congrArg norm heqm
          _ = (1 / 2 : ℝ) * ‖w (n₀ + m + 1) + w (n₀ + m - 1)‖ := by
              rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
          _ ≤ (1 / 2 : ℝ) * (‖w (n₀ + m + 1)‖ + ‖w (n₀ + m - 1)‖) := by
              gcongr; exact norm_add_le _ _
      have h1 := hmax (n₀ + m + 1); have h2 := hmax (n₀ + m - 1); rw [ih] at hnorm
      simpa [Nat.cast_add, add_assoc] using (show ‖w (n₀ + m + 1)‖ = ‖w n₀‖ by linarith)
  have hinj : Injective (fun m : ℕ ↦ n₀ + (m : ℤ)) := fun _ _ h ↦ Int.ofNat.inj (add_left_cancel h)
  have hconst : (fun m : ℕ ↦ ‖w (n₀ + m)‖ ^ 2) = fun _ ↦ ‖w n₀‖ ^ 2 :=
    funext fun m ↦ by rw [hchain m]
  have htend_nat : Tendsto (fun m : ℕ ↦ ‖w (n₀ + m)‖ ^ 2) atTop (𝓝 0) :=
    htend.comp (Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite)
  rw [hconst] at htend_nat
  linarith [sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds htend_nat)]

/-- For arbitrary $\alpha, \beta, \delta \in \mathbb{R}$ and any nonzero forcing $g \ne 0$,
starting both L-DGL and NL-DGL at $0$ yields a local NL-DGL solution $v$ on $[0, t]$ with
$t \in (0, 1)$ strictly separated from `ldglSemigroup α β δ g t 0`, falsifying any uniform
`C * ε ^ 3` closeness bound as $\varepsilon \to 0^+$. -/
theorem not_closeness_of_nonzero_forcing (α β δ : ℝ)
    {g : lp (fun _ : ℤ ↦ ℂ) 2} (hg : g ≠ 0) :
    (∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ 0 t v ∧
      0 < ‖ldglSemigroup α β δ g t 0 - v t‖) ∧
    (∀ C : ℝ, ∃ ε > (0 : ℝ), ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ 0 t v ∧
      C * ε ^ 3 < ‖ldglSemigroup α β δ g t 0 - v t‖) := by
  obtain ⟨T, hT, v, hv⟩ := exists_localForwardODESol_salernoOp α β 0 1 δ g 0
  have hv_nl : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ 0 T v := by
    simpa only [nldglOp_def] using hv
  let T₁ : ℝ := min T (1 / 2)
  have hT₁_pos : 0 < T₁ := lt_min hT (by norm_num)
  have hT₁_le : T₁ ≤ T := min_le_left _ _
  have hT₁_lt1 : T₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hex : ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ v' : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ 0 t v' ∧
      0 < ‖ldglSemigroup α β δ g t 0 - v' t‖ := by
    by_contra h_none; push Not at h_none
    have heq_Icc : Set.EqOn (fun t ↦ ldglSemigroup α β δ g t 0) v (Set.Icc 0 T₁) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · dsimp only; rw [ldglSemigroup_zero, hv_nl.apply_zero]
      · exact sub_eq_zero.mp (norm_le_zero_iff.mp (h_none t ⟨ht_pos, ht.2.trans_lt hT₁_lt1⟩ v
          (hv_nl.restrict_Icc ht_pos.le (ht.2.trans hT₁_le))))
    have hu_loc := (isGlobalForwardODESol_ldglSemigroup α β δ g 0).restrict_Icc hT₁_pos.le
    have hu_also_nl := (hv_nl.restrict_Icc hT₁_pos.le hT₁_le).congr heq_Icc
    have huniq := uniqueDiffOn_Icc hT₁_pos
    have hnonzero : ∃ s ∈ Set.Ioo 0 T₁, ldglSemigroup α β δ g s 0 ≠ 0 := by
      by_contra h_all0; push Not at h_all0
      have h0_Icc : ∀ s ∈ Set.Icc 0 T₁, ldglSemigroup α β δ g s 0 = 0 := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · exact ldglSemigroup_zero α β δ g 0
        · rcases eq_or_lt_of_le hs.2 with rfl | hsT
          · have hc := hu_loc.continuousOn T₁ ⟨hT₁_pos.le, le_rfl⟩
            rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hT₁_pos] at hc
            have hev : ∀ᶠ r in 𝓝[<] T₁, 0 = ldglSemigroup α β δ g r 0 :=
              Filter.mem_of_superset (Ioo_mem_nhdsLT hT₁_pos) fun r hr ↦ (h_all0 r hr).symm
            exact tendsto_nhds_unique (hc.mono_left (nhdsWithin_mono T₁ Iio_subset_Iic_self))
              (tendsto_const_nhds.congr' hev)
          · exact h_all0 s ⟨hs0, hsT⟩
      have hd_zero := (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 T₁) 0).congr h0_Icc
        (h0_Icc 0 ⟨le_rfl, hT₁_pos.le⟩)
      have hd_op : HasDerivWithinAt (fun s ↦ ldglSemigroup α β δ g s 0)
          (ldglOp α β δ g 0) (Set.Icc 0 T₁) 0 := by
        simpa only [ldglSemigroup_zero] using hu_loc.hasDerivWithinAt ⟨le_rfl, hT₁_pos.le⟩
      have hg0 : ldglOp α β δ g 0 = g := by ext n; rw [ldglOp_apply_apply]; simp
      exact hg (hg0 ▸ by
        rw [← hd_op.derivWithin (huniq 0 ⟨le_rfl, hT₁_pos.le⟩),
          hd_zero.derivWithin (huniq 0 ⟨le_rfl, hT₁_pos.le⟩)])
    obtain ⟨s, hs, hws⟩ := hnonzero
    exact ldglOp_ne_nldglOp_of_ne_zero α β δ g hws
      ((hu_loc.hasDerivAt hs).unique (hu_also_nl.hasDerivAt hs))
  refine ⟨hex, fun C ↦ ?_⟩
  obtain ⟨t, ht, v', hv', hpos⟩ := hex
  let K : ℝ := max C 1; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let ε : ℝ := min 1 (‖ldglSemigroup α β δ g t 0 - v' t‖ / (2 * K))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hpos (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_cube : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
  have hK_lt : K * ε ^ 3 < ‖ldglSemigroup α β δ g t 0 - v' t‖ := by
    calc K * ε ^ 3 ≤ K * ε := mul_le_mul_of_nonneg_left hε_cube hK_pos.le
      _ ≤ K * (‖ldglSemigroup α β δ g t 0 - v' t‖ / (2 * K)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le
      _ = ‖ldglSemigroup α β δ g t 0 - v' t‖ / 2 := by field_simp [hK_pos.ne']
      _ < ‖ldglSemigroup α β δ g t 0 - v' t‖ := half_lt_self hpos
  exact ⟨ε, hε_pos, t, ht, v', hv',
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)).trans_lt hK_lt⟩

end ErratumFiveCloseness

/-! ### 5. Erratum 6: Non-Congruence of Attractors Under Nonzero Forcing -/

section ErratumSix

private lemma re_one_add_mul_I_cubic_diff_sub_nonneg {β : ℝ} (hβ : β ^ 2 ≤ 1) (z w : ℂ) :
    0 ≤ (((1 : ℂ) + (β : ℂ) * Complex.I) *
      ((‖z‖ ^ 2 : ℂ) * z - (‖w‖ ^ 2 : ℂ) * w) * starRingEnd ℂ (z - w)).re := by
  let p : ℂ := z * starRingEnd ℂ w
  let a : ℝ := ‖z‖; let b : ℝ := ‖w‖; let c : ℝ := p.re; let d : ℝ := p.im
  have hp_sq : c ^ 2 + d ^ 2 = a ^ 2 * b ^ 2 := by
    have hns : c ^ 2 + d ^ 2 = Complex.normSq p := by simp [c, d, Complex.normSq_apply, sq]
    rw [hns, Complex.normSq_eq_norm_sq]; dsimp [p, a, b]; rw [norm_mul, Complex.norm_conj]; ring
  have hz : z * starRingEnd ℂ z = ((a ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj]; simp [a, Complex.normSq_eq_norm_sq]
  have hw : w * starRingEnd ℂ w = ((b ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj]; simp [b, Complex.normSq_eq_norm_sq]
  have hq : ((‖z‖ ^ 2 : ℂ) * z - (‖w‖ ^ 2 : ℂ) * w) * starRingEnd ℂ (z - w) =
      ((a ^ 4 + b ^ 4 : ℝ) : ℂ) - ((a ^ 2 : ℝ) : ℂ) * p - ((b ^ 2 : ℝ) : ℂ) * starRingEnd ℂ p := by
    have hwz : w * starRingEnd ℂ z = starRingEnd ℂ p := by simp [p, mul_comm]
    calc _ = (‖z‖ ^ 2 : ℂ) * (z * starRingEnd ℂ z) - (‖z‖ ^ 2 : ℂ) * (z * starRingEnd ℂ w) -
          (‖w‖ ^ 2 : ℂ) * (w * starRingEnd ℂ z) + (‖w‖ ^ 2 : ℂ) * (w * starRingEnd ℂ w) := by
          simp only [map_sub]; ring
      _ = _ := by rw [hz, hw, hwz]; dsimp [p, a, b]; push_cast; ring
  have hre : (((1 : ℂ) + (β : ℂ) * Complex.I) *
      ((‖z‖ ^ 2 : ℂ) * z - (‖w‖ ^ 2 : ℂ) * w) * starRingEnd ℂ (z - w)).re =
      a ^ 4 + b ^ 4 - ((a ^ 2 + b ^ 2) * c - β * (a ^ 2 - b ^ 2) * d) := by
    rw [mul_assoc, hq]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    dsimp only [c, d]; ring
  let S : ℝ := (a ^ 2 + b ^ 2) * c - β * (a ^ 2 - b ^ 2) * d
  have hS_sq : S ^ 2 ≤ (a ^ 4 + b ^ 4) ^ 2 := by
    have hid1 : S ^ 2 + ((a ^ 2 + b ^ 2) * d + β * (a ^ 2 - b ^ 2) * c) ^ 2 =
        ((a ^ 2 + b ^ 2) ^ 2 + β ^ 2 * (a ^ 2 - b ^ 2) ^ 2) * (c ^ 2 + d ^ 2) := by
      dsimp [S]; ring
    have hnn : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 * (a ^ 4 + (1 - β ^ 2) * (a ^ 2 * b ^ 2) + b ^ 4) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg a, sq_nonneg b])
    have hid2 : (a ^ 4 + b ^ 4) ^ 2 -
        ((a ^ 2 + b ^ 2) ^ 2 + β ^ 2 * (a ^ 2 - b ^ 2) ^ 2) * (a ^ 2 * b ^ 2) =
        (a ^ 2 - b ^ 2) ^ 2 * (a ^ 4 + (1 - β ^ 2) * (a ^ 2 * b ^ 2) + b ^ 4) := by ring
    rw [hp_sq] at hid1
    nlinarith [sq_nonneg ((a ^ 2 + b ^ 2) * d + β * (a ^ 2 - b ^ 2) * c)]
  rw [hre]; change 0 ≤ a ^ 4 + b ^ 4 - S
  by_cases hS : S ≤ 0
  · nlinarith [sq_nonneg a, sq_nonneg b]
  · have := (sq_le_sq₀ (le_of_not_ge hS) (by positivity)).mp hS_sq; linarith

private lemma hasDerivWithinAt_diff_norm_sq {v : lp (fun _ : ℤ ↦ ℂ) 2 → lp (fun _ : ℤ ↦ ℂ) 2}
    {x₀ y₀ : lp (fun _ : ℤ ↦ ℂ) 2} {T : ℝ} {x y : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hx : ODE.IsLocalForwardODESol v Set.univ x₀ T x)
    (hy : ODE.IsLocalForwardODESol v Set.univ y₀ T y) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ ‖x s - y s‖ ^ 2) (2 * ⟪v (x t) - v (y t), x t - y t⟫_ℝ) t := by
  have hd := ((hx.hasDerivAt ht).sub (hy.hasDerivAt ht)).inner (𝕜 := ℝ)
    ((hx.hasDerivAt ht).sub (hy.hasDerivAt ht))
  rw [show (fun s ↦ ‖x s - y s‖ ^ 2) = fun s ↦ ⟪x s - y s, x s - y s⟫_ℝ from
    funext fun s ↦ (real_inner_self_eq_norm_sq (x s - y s)).symm]
  refine hd.congr_deriv ?_
  change ⟪x t - y t, v (x t) - v (y t)⟫_ℝ + ⟪v (x t) - v (y t), x t - y t⟫_ℝ = _
  rw [real_inner_comm (x t - y t)]; ring

/-- **Exponential contraction of L-DGL for $\beta = \frac{1}{10}$ and $\delta = 2$**: for any
$\alpha \in \mathbb{R}$, $g, u_1, u_2 \in \ell^2(\mathbb{Z}, \mathbb{C})$, and $t \ge 0$,
$\|S_u(t)u_1 - S_u(t)u_2\| \le e^{-t}\|u_1 - u_2\|$. -/
theorem ldgl_contraction_witness (α : ℝ) (g u₁ u₂ : lp (fun _ : ℤ ↦ ℂ) 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖ldglSemigroup α (1 / 10) 2 g t u₁ - ldglSemigroup α (1 / 10) 2 g t u₂‖ ≤
      Real.exp (-t) * ‖u₁ - u₂‖ := by
  let x₁ : ℝ → lp (fun _ : ℤ ↦ ℂ) 2 := fun s ↦ ldglSemigroup α (1 / 10) 2 g s u₁
  let x₂ : ℝ → lp (fun _ : ℤ ↦ ℂ) 2 := fun s ↦ ldglSemigroup α (1 / 10) 2 g s u₂
  have hx₁ := (isGlobalForwardODESol_ldglSemigroup α (1 / 10) 2 g u₁).restrict_Icc ht
  have hx₂ := (isGlobalForwardODESol_ldglSemigroup α (1 / 10) 2 g u₂).restrict_Icc ht
  have hgr := scalar_gronwall_le_of_deriv_add_mul_le (a := 2) (b := 0)
    ((hx₁.continuousOn.sub hx₂.continuousOn).norm.pow 2)
    (fun s hs ↦ hasDerivWithinAt_diff_norm_sq hx₁ hx₂ hs)
    (fun s _ ↦ by
      let Δ := x₁ s - x₂ s
      have hsplit : ldglOp α (1 / 10) 2 g (x₁ s) - ldglOp α (1 / 10) 2 g (x₂ s) =
          dglLinearOp α Δ + ((-1 : ℝ) : ℂ) • Δ +
            (salernoNonlinOp (1 / 10) 1 0 (x₁ s) - salernoNonlinOp (1 / 10) 1 0 (x₂ s)) := by
        rw [ldglOp_apply, ldglOp_apply, salernoOp_def, salernoOp_def, salernoPerturb_def,
          salernoPerturb_def, map_sub, show (1 - (2 : ℝ)) = -1 by ring, smul_sub]; abel
      have hlin : ⟪dglLinearOp α Δ, Δ⟫_ℝ ≤ 0 := by
        rw [dglLinearOp_apply, inner_smul_discreteLaplacian_self]
        exact neg_nonpos.mpr (tsum_nonneg fun _ ↦ sq_nonneg _)
      have hdamp : ⟪((-1 : ℝ) : ℂ) • Δ, Δ⟫_ℝ = -‖Δ‖ ^ 2 := by
        rw [inner_real_smul_cast_left', real_inner_self_eq_norm_sq]; ring
      have hnl :
          ⟪salernoNonlinOp (1 / 10) 1 0 (x₁ s) - salernoNonlinOp (1 / 10) 1 0 (x₂ s), Δ⟫_ℝ ≤ 0 := by
        rw [lpTwo_inner_real_eq_tsum]
        refine tsum_nonpos fun n ↦ ?_
        have ht_eq :
            ((salernoNonlinOp (1 / 10) 1 0 (x₁ s) - salernoNonlinOp (1 / 10) 1 0 (x₂ s)) n *
              starRingEnd ℂ (Δ n)).re =
            -(((1 : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I) *
              ((‖x₁ s n‖ ^ 2 : ℂ) * x₁ s n - (‖x₂ s n‖ ^ 2 : ℂ) * x₂ s n) *
              starRingEnd ℂ (x₁ s n - x₂ s n)).re := by
          rw [lp.coeFn_sub, Pi.sub_apply, salernoNonlinOp_apply, salernoNonlinOp_apply,
            ← Complex.neg_re]; congr 1
          dsimp only [Δ]; rw [lp.coeFn_sub, Pi.sub_apply]; push_cast; ring
        rw [ht_eq]
        exact neg_nonpos.mpr (re_one_add_mul_I_cubic_diff_sub_nonneg (by norm_num) _ _)
      change 2 * ⟪ldglOp α (1 / 10) 2 g (x₁ s) - ldglOp α (1 / 10) 2 g (x₂ s), Δ⟫_ℝ +
        2 * ‖Δ‖ ^ 2 ≤ 0
      rw [hsplit, inner_add_left, inner_add_left, hdamp]; linarith)
    two_ne_zero t ⟨ht, le_rfl⟩
  change ‖x₁ t - x₂ t‖ ^ 2 ≤ ‖x₁ 0 - x₂ 0‖ ^ 2 * Real.exp (-2 * t) +
    (0 / 2) * (1 - Real.exp (-2 * t)) at hgr
  have hφ0 : ‖x₁ 0 - x₂ 0‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 := by
    dsimp [x₁, x₂]; rw [ldglSemigroup_zero, ldglSemigroup_zero]
  rw [hφ0, zero_div, zero_mul, add_zero] at hgr
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hgr.trans_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

/-- **Exponential contraction of NL-DGL on $\overline{B}(0, \frac{1}{4})$ for
$\beta = \frac{1}{10}$ and $\delta = 2$**: for any $\alpha \in \mathbb{R}$ and forcing $g$ with
`0 ≤ nldglDisc (1 / 10) 2 g` and `nldglR2 (1 / 10) 2 g ≤ (1 / 4) ^ 2 ≤ nldglR1 (1 / 10) 2 g`, any
two solutions in $\overline{B}(0, \frac{1}{4})$ satisfy
$\|S_v(t)v_1 - S_v(t)v_2\| \le e^{-\frac{127}{160} t}\|v_1 - v_2\|$ for all $t \ge 0$. -/
theorem nldgl_contraction_witness (α : ℝ) {g : lp (fun _ : ℤ ↦ ℂ) 2}
    (hD : 0 ≤ nldglDisc (1 / 10) 2 g) (hR2 : nldglR2 (1 / 10) 2 g ≤ (1 / 4 : ℝ) ^ 2)
    (hR1 : (1 / 4 : ℝ) ^ 2 ≤ nldglR1 (1 / 10) 2 g)
    {v₁ v₂ : lp (fun _ : ℤ ↦ ℂ) 2}
    (hv₁ : v₁ ∈ Metric.closedBall 0 (1 / 4)) (hv₂ : v₂ ∈ Metric.closedBall 0 (1 / 4))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖nldglSemigroup α (1 / 10) 2 g t v₁ - nldglSemigroup α (1 / 10) 2 g t v₂‖ ≤
      Real.exp (-(127 / 160 : ℝ) * t) * ‖v₁ - v₂‖ := by
  have hsq_le : ∀ {x : lp (fun _ : ℤ ↦ ℂ) 2}, x ∈ Metric.closedBall 0 (1 / 4) →
      ‖x‖ ^ 2 ≤ nldglR1 (1 / 10) 2 g := fun {x} hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact ((sq_le_sq₀ (norm_nonneg x) (by norm_num)).mpr hx).trans hR1
  let y₁ : ℝ → lp (fun _ : ℤ ↦ ℂ) 2 := fun s ↦ nldglSemigroup α (1 / 10) 2 g s v₁
  let y₂ : ℝ → lp (fun _ : ℤ ↦ ℂ) 2 := fun s ↦ nldglSemigroup α (1 / 10) 2 g s v₂
  have hy₁ := (isGlobalForwardODESol_nldglSemigroup α (1 / 10) one_lt_two g v₁ hD
    (hsq_le hv₁)).restrict_Icc ht
  have hy₂ := (isGlobalForwardODESol_nldglSemigroup α (1 / 10) one_lt_two g v₂ hD
    (hsq_le hv₂)).restrict_Icc ht
  have hinv := isForwardInvariant_closedBall_nldglSemigroup α (1 / 10) one_lt_two g hD hR2 hR1
  have hlip := lipschitzOnWith_salernoNonlinOp_closedBall (1 / 10) 0 1 (R := 1 / 4) (by norm_num)
  have hsqrt : Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) ≤ 11 / 10 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hgr := scalar_gronwall_le_of_deriv_add_mul_le (a := (127 / 80 : ℝ)) (b := 0)
    ((hy₁.continuousOn.sub hy₂.continuousOn).norm.pow 2)
    (fun s hs ↦ hasDerivWithinAt_diff_norm_sq hy₁ hy₂ hs)
    (fun s hs ↦ by
      let Δ := y₁ s - y₂ s
      have hsplit : nldglOp α (1 / 10) 2 g (y₁ s) - nldglOp α (1 / 10) 2 g (y₂ s) =
          dglLinearOp α Δ + ((-1 : ℝ) : ℂ) • Δ +
            (salernoNonlinOp (1 / 10) 0 1 (y₁ s) - salernoNonlinOp (1 / 10) 0 1 (y₂ s)) := by
        rw [nldglOp_apply, nldglOp_apply, salernoOp_def, salernoOp_def, salernoPerturb_def,
          salernoPerturb_def, map_sub, show (1 - (2 : ℝ)) = -1 by ring, smul_sub]; abel
      have hlin : ⟪dglLinearOp α Δ, Δ⟫_ℝ ≤ 0 := by
        rw [dglLinearOp_apply, inner_smul_discreteLaplacian_self]
        exact neg_nonpos.mpr (tsum_nonneg fun _ ↦ sq_nonneg _)
      have hdamp : ⟪((-1 : ℝ) : ℂ) • Δ, Δ⟫_ℝ = -‖Δ‖ ^ 2 := by
        rw [inner_real_smul_cast_left', real_inner_self_eq_norm_sq]; ring
      have hdist := hlip.dist_le_mul (y₁ s) (hinv hs.1.le hv₁) (y₂ s) (hinv hs.1.le hv₂)
      rw [dist_eq_norm, dist_eq_norm] at hdist
      have hc : Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) * (3 * |(0 : ℝ)| + 3 * |(1 : ℝ)|) *
          (1 / 4 : ℝ) ^ 2 ≤ 33 / 160 := by
        have : (3 * |(0 : ℝ)| + 3 * |(1 : ℝ)|) * (1 / 4 : ℝ) ^ 2 = 3 / 16 := by norm_num
        nlinarith
      have hnl : ⟪salernoNonlinOp (1 / 10) 0 1 (y₁ s) - salernoNonlinOp (1 / 10) 0 1 (y₂ s), Δ⟫_ℝ ≤
          (33 / 160 : ℝ) * ‖Δ‖ ^ 2 := by
        have hcs := real_inner_le_norm
          (salernoNonlinOp (1 / 10) 0 1 (y₁ s) - salernoNonlinOp (1 / 10) 0 1 (y₂ s)) Δ
        have hmul := mul_le_mul_of_nonneg_right
          (hdist.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg Δ))) (norm_nonneg Δ)
        nlinarith [norm_nonneg Δ]
      change 2 * ⟪nldglOp α (1 / 10) 2 g (y₁ s) - nldglOp α (1 / 10) 2 g (y₂ s), Δ⟫_ℝ +
        (127 / 80 : ℝ) * ‖Δ‖ ^ 2 ≤ 0
      rw [hsplit, inner_add_left, inner_add_left, hdamp]; linarith)
    (by norm_num) t ⟨ht, le_rfl⟩
  change ‖y₁ t - y₂ t‖ ^ 2 ≤ ‖y₁ 0 - y₂ 0‖ ^ 2 * Real.exp (-(127 / 80 : ℝ) * t) +
    (0 / (127 / 80)) * (1 - Real.exp (-(127 / 80 : ℝ) * t)) at hgr
  have hφ0 : ‖y₁ 0 - y₂ 0‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
    dsimp [y₁, y₂]; rw [nldglSemigroup_zero, nldglSemigroup_zero]
  rw [hφ0, zero_div, zero_mul, add_zero] at hgr
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hgr.trans_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

private lemma eq_singleton_of_strictlyInvariant_contract
    {S : ℝ → lp (fun _ : ℤ ↦ ℂ) 2 → lp (fun _ : ℤ ↦ ℂ) 2} {A : Set (lp (fun _ : ℤ ↦ ℂ) 2)}
    (hA_ne : A.Nonempty) (hinv : Dynamics.Semigroup.IsStrictlyInvariant S A) {R κ : ℝ}
    (hκ : 0 < κ) (hA_bdd : A ⊆ Metric.closedBall 0 R)
    (hcontract : ∀ {t : ℝ}, 0 ≤ t → ∀ x₁ ∈ A, ∀ x₂ ∈ A,
      ‖S t x₁ - S t x₂‖ ≤ Real.exp (-κ * t) * ‖x₁ - x₂‖) :
    ∃ x_eq ∈ A, A = {x_eq} ∧ ∀ t : ℝ, 0 ≤ t → S t x_eq = x_eq := by
  obtain ⟨x_eq, hx_eq⟩ := hA_ne
  have hset : A = {x_eq} := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr hx_eq)
    rw [Set.mem_singleton_iff]
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    obtain ⟨t, ht0, ht_lt⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((tendsto_order.mp
      (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hκ (2 * R))).2 ε
      hε)).exists
    have himg := hinv ht0
    rcases (by rwa [himg] : x ∈ S t '' A) with ⟨y₁, hy₁, rfl⟩
    rcases (by rwa [himg] : x_eq ∈ S t '' A) with ⟨y₂, hy₂, rfl⟩
    have hy₁_n : ‖y₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hA_bdd hy₁
    have hy₂_n : ‖y₂‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hA_bdd hy₂
    have hdiff : ‖y₁ - y₂‖ ≤ 2 * R := (norm_sub_le y₁ y₂).trans (by linarith)
    calc ‖S t y₁ - S t y₂‖ ≤ Real.exp (-κ * t) * ‖y₁ - y₂‖ := hcontract ht0 y₁ hy₁ y₂ hy₂
      _ ≤ Real.exp (-κ * t) * (2 * R) := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
      _ = (2 * R) * Real.exp (-κ * t) := mul_comm _ _
      _ ≤ ε := ht_lt.le
  refine ⟨x_eq, hx_eq, hset, fun t ht ↦ ?_⟩
  have himg : S t '' {x_eq} = {x_eq} := by rw [← hset, hinv ht]
  exact Set.mem_singleton_iff.mp (himg ▸ ⟨x_eq, rfl, rfl⟩)

private lemma op_eq_zero_of_semigroup_fixed {F : lp (fun _ : ℤ ↦ ℂ) 2 → lp (fun _ : ℤ ↦ ℂ) 2}
    {S : ℝ → lp (fun _ : ℤ ↦ ℂ) 2 → lp (fun _ : ℤ ↦ ℂ) 2} {x₀ : lp (fun _ : ℤ ↦ ℂ) 2}
    (hsol : ODE.IsLocalForwardODESol F Set.univ x₀ 1 (fun t ↦ S t x₀))
    (h0 : S 0 x₀ = x₀) (hfix : ∀ t : ℝ, 0 ≤ t → S t x₀ = x₀) : F x₀ = 0 := by
  have huniq := uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
  rw [← (by simpa only [h0] using hsol.hasDerivWithinAt ⟨le_rfl, zero_le_one⟩ :
    HasDerivWithinAt (fun t ↦ S t x₀) (F x₀) (Set.Icc 0 1) 0).derivWithin huniq,
    ((hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 1) x₀).congr (fun t ht ↦ hfix t ht.1)
      (hfix 0 le_rfl)).derivWithin huniq]

private lemma norm_smul_e0 {r : ℝ} (hr : 0 ≤ r) :
    ‖((r : ℝ) : ℂ) • lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ)‖ = r := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr, lp.norm_single (by norm_num),
    norm_one, mul_one]

private lemma witness_g_params :
    let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
    ‖g‖ = 1 / 10 ∧ g ≠ 0 ∧ 0 < nldglDisc (1 / 10) 2 g ∧
      nldglR2 (1 / 10) 2 g < (1 / 4 : ℝ) ^ 2 ∧ (1 / 4 : ℝ) ^ 2 < nldglR1 (1 / 10) 2 g := by
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  have hg_norm : ‖g‖ = 1 / 10 := norm_smul_e0 (by norm_num)
  have hg_ne : g ≠ 0 := fun h ↦ by rw [h, norm_zero] at hg_norm; norm_num at hg_norm
  have hsq_lo : (1 : ℝ) ≤ Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) := Real.one_le_sqrt.mpr (by norm_num)
  have hsq_hi : Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) < 11 / 10 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hD_gt : 9 / 10 < nldglDisc (1 / 10) 2 g := by
    rw [nldglDisc_def, riccatiDisc_def, hg_norm]; nlinarith
  have hsqrt_gt : (9 / 10 : ℝ) < Real.sqrt (nldglDisc (1 / 10) 2 g) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  refine ⟨hg_norm, hg_ne, by linarith, ?_, ?_⟩
  · rw [nldglR2_def, riccatiR2_def, ← nldglDisc_def, div_lt_iff₀ (by positivity)]; nlinarith
  · rw [nldglR1_def, riccatiR1_def, ← nldglDisc_def, lt_div_iff₀ (by positivity)]; nlinarith

private lemma nldgl_witness_equilibrium :
    let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
    ∃ v_eq ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) (1 / 4),
      nldglRestrictedAttractor 1 (1 / 10) 2 g (1 / 4) = {v_eq} ∧
      nldglOp 1 (1 / 10) 2 g v_eq = 0 ∧ v_eq ≠ 0 ∧
      (∀ t : ℝ, 0 ≤ t → nldglSemigroup 1 (1 / 10) 2 g t v_eq = v_eq) ∧
      ‖v_eq‖ ^ 2 < nldglR2 (1 / 10) 2 g := by
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  obtain ⟨_, hg_ne, hD, hR2, hR1⟩ := witness_g_params
  have hcomp_v := isCompactGlobalAttractorOn_nldglRestrictedAttractor 1 (1 / 10) one_lt_two g hD.le
    (by norm_num) hR2.le hR1.le
  obtain ⟨v_eq, hv_in, hv_set, hv_fix⟩ := eq_singleton_of_strictlyInvariant_contract
    (nldglRestrictedAttractor_nonempty 1 (1 / 10) one_lt_two g hD.le (by norm_num) hR2.le hR1.le)
    hcomp_v.isStrictlyInvariant (R := 1 / 4) (κ := 127 / 160) (by norm_num) hcomp_v.subset
    (fun {_} ht y₁ hy₁ y₂ hy₂ ↦ nldgl_contraction_witness 1 hD.le hR2.le hR1.le
      (hcomp_v.subset hy₁) (hcomp_v.subset hy₂) ht)
  have hv_ball := hcomp_v.subset hv_in
  have hv_sq_le : ‖v_eq‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hv_ball)
  have hv_op : nldglOp 1 (1 / 10) 2 g v_eq = 0 := op_eq_zero_of_semigroup_fixed
    ((isGlobalForwardODESol_nldglSemigroup 1 (1 / 10) one_lt_two g v_eq hD.le
      (hv_sq_le.trans hR1.le)).restrict_Icc zero_le_one)
    (nldglSemigroup_zero 1 (1 / 10) 2 g v_eq) hv_fix
  have hv_ne : v_eq ≠ 0 := fun h0 ↦ by
    rw [h0] at hv_op
    have hg0 : nldglOp 1 (1 / 10) 2 g 0 = g := by ext n; rw [nldglOp_apply_apply]; simp
    exact hg_ne (by change g = 0; rw [← hg0, hv_op])
  have hD_grad := lpTwo_tsum_diff_norm_sq_pos hv_ne
  have hd_norm := hasDerivWithinAt_norm_sq_nldglOp 1 (1 / 10) 2 g v_eq ⟨zero_le_one, rfl, fun _ _ ↦
    Set.mem_univ _, fun t _ ↦ by rw [hv_op]; exact hasDerivWithinAt_const t (Set.Icc 0 1) v_eq⟩
    ⟨le_rfl, zero_le_one⟩
  have huniq := uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
  have heq_deriv : -2 * (2 - 1) * ‖v_eq‖ ^ 2 - 2 * ∑' n : ℤ, ‖v_eq (n + 1) - v_eq n‖ ^ 2 -
      ∑' n : ℤ, ((((1 : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I) * ((‖v_eq n‖ ^ 2 : ℂ) *
        (v_eq (n + 1) + v_eq (n - 1)))) * starRingEnd ℂ (v_eq n)).re + 2 * ⟪g, v_eq⟫_ℝ = 0 :=
    (hd_norm.derivWithin huniq).symm.trans
      ((hasDerivWithinAt_const 0 (Set.Icc 0 1) (‖v_eq‖ ^ 2)).derivWithin huniq)
  have hnl_bd : -(∑' n : ℤ, ((((1 : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I) * ((‖v_eq n‖ ^ 2 : ℂ) *
      (v_eq (n + 1) + v_eq (n - 1)))) * starRingEnd ℂ (v_eq n)).re) ≤
      2 * Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) * (‖v_eq‖ ^ 2) ^ 2 :=
    (neg_le_abs _).trans ((abs_tsum_nonlocal_cubic_le (1 / 10) v_eq).trans
      (mul_le_mul_of_nonneg_left
        (by simpa only [← pow_mul] using lpTwo_tsum_norm_pow_four_le v_eq) (by positivity)))
  have hyoung : 2 * ⟪g, v_eq⟫_ℝ ≤ ‖v_eq‖ ^ 2 + ‖g‖ ^ 2 := by
    have hcs := real_inner_le_norm g v_eq; nlinarith [sq_nonneg (‖g‖ - ‖v_eq‖)]
  have hpoly_neg : (2 - 1 : ℝ) * ‖v_eq‖ ^ 2 - (2 * Real.sqrt (1 + (1 / 10 : ℝ) ^ 2)) *
      (‖v_eq‖ ^ 2) ^ 2 - ‖g‖ ^ 2 / (2 - 1) < 0 := by linarith
  have hfac := riccati_poly_factor (A := (2 - 1 : ℝ))
    (B := 2 * Real.sqrt (1 + (1 / 10 : ℝ) ^ 2)) (C := ‖g‖ ^ 2 / (2 - 1))
    (by positivity) hD.le (‖v_eq‖ ^ 2)
  rw [← nldglR1_def, ← nldglR2_def] at hfac
  have hprod_pos : 0 < 2 * Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) *
      (nldglR1 (1 / 10) 2 g - ‖v_eq‖ ^ 2) := mul_pos (by positivity) (by linarith)
  exact ⟨v_eq, hv_ball, hv_set, hv_op, hv_ne, hv_fix,
    sub_neg.mp (by rw [hfac] at hpoly_neg; nlinarith)⟩

/-- There exist $\alpha, \beta > 0$, $\delta > 1$, nonzero forcing $g \ne 0$, initial data
$u^0, v^0 \in \overline{B}(0, R_v)$, and constants $\varepsilon, C_{u,0}, C_{v,0} > 0$ satisfying
`0 < nldglDisc β δ g`, `nldglR2 β δ g ≤ R_v ^ 2 < nldglR1 β δ g`, `‖u₀‖ ≤ C_u0 * ε`, and
`‖v₀‖ ≤ C_v0 * ε`, yet both `Metric.hausdorffSemidist` and `Metric.hausdorffDist` between
`DiscreteGL.nldglRestrictedAttractor` and `DiscreteGL.ldglGlobalAttractor` are positive. -/
theorem not_congruence_of_nonzero_forcing :
    ∃ (α β δ : ℝ) (g u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2) (R_v ε C_u0 C_v0 : ℝ),
      0 < α ∧ 0 < β ∧ 1 < δ ∧ g ≠ 0 ∧ 0 < nldglDisc β δ g ∧
      nldglR2 β δ g ≤ R_v ^ 2 ∧ R_v ^ 2 < nldglR1 β δ g ∧
      0 < ε ∧ 0 < C_u0 ∧ 0 < C_v0 ∧
      u₀ ∈ Metric.closedBall 0 R_v ∧ v₀ ∈ Metric.closedBall 0 R_v ∧
      ‖u₀‖ ≤ C_u0 * ε ∧ ‖v₀‖ ≤ C_v0 * ε ∧
      0 < Metric.hausdorffSemidist (nldglRestrictedAttractor α β δ g R_v)
        (ldglGlobalAttractor α β δ g) ∧
      0 < Metric.hausdorffDist (nldglRestrictedAttractor α β δ g R_v)
        (ldglGlobalAttractor α β δ g) := by
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  let v₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 4 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  obtain ⟨hg_norm, hg_ne, hD, hR2, hR1⟩ := witness_g_params
  have hv₀_norm : ‖v₀‖ = 1 / 4 := norm_smul_e0 (by norm_num)
  have hsub : ldglGlobalAttractor 1 (1 / 10) 2 g ⊆ Metric.closedBall 0 (1 / 10) := by
    have h := ldglGlobalAttractor_subset_absorbRadius 1 (1 / 10) one_lt_two g
    rwa [ldglAbsorbRadius_def, hg_norm, show (1 / 10 : ℝ) / (2 - 1) = 1 / 10 by norm_num] at h
  obtain ⟨u_eq, _, hu_set, hu_fix⟩ := eq_singleton_of_strictlyInvariant_contract
    (ldglGlobalAttractor_nonempty 1 (1 / 10) one_lt_two g)
    (isCompactGlobalAttractor_ldglGlobalAttractor 1 (1 / 10) one_lt_two g).isStrictlyInvariant
    (R := 1 / 10) (κ := 1) one_pos hsub
    (fun {_} ht x₁ _ x₂ _ ↦ by simpa using ldgl_contraction_witness 1 g x₁ x₂ ht)
  have hu_op := op_eq_zero_of_semigroup_fixed ((isGlobalForwardODESol_ldglSemigroup 1 (1 / 10) 2 g
    u_eq).restrict_Icc zero_le_one) (ldglSemigroup_zero 1 (1 / 10) 2 g u_eq) hu_fix
  obtain ⟨v_eq, _, hv_set, hv_op, hv_ne, _, _⟩ := nldgl_witness_equilibrium
  have huv_ne : v_eq ≠ u_eq := fun heq ↦
    ldglOp_ne_nldglOp_of_ne_zero 1 (1 / 10) 2 g hv_ne ((heq.symm ▸ hu_op).trans hv_op.symm)
  refine ⟨1, 1 / 10, 2, g, g, v₀, 1 / 4, 1 / 4, 1, 1, one_pos, by norm_num, one_lt_two, hg_ne, hD,
    hR2.le, hR1, by norm_num, one_pos, one_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, hg_norm]; norm_num
  · rw [Metric.mem_closedBall, dist_zero_right, hv₀_norm]
  · rw [hg_norm]; norm_num
  · rw [hv₀_norm]; norm_num
  · rw [hv_set, hu_set, Metric.hausdorffSemidist_singleton]; exact dist_pos.mpr huv_ne
  · rw [hv_set, hu_set, Metric.hausdorffDist_singleton]; exact dist_pos.mpr huv_ne

end ErratumSix

/-! ### 6. Erratum 4: Annulus Exit and Failure of $\|v(t)\|^2 \to R_2$ -/

section ErratumFour

/-- There exist $\alpha, \beta > 0$, $\delta > 1$, nonzero forcing $g \ne 0$, and initial datum
$v^0 \in \ell^2(\mathbb{Z}, \mathbb{C})$ with `0 < nldglDisc β δ g` and
`nldglR2 β δ g < ‖v₀‖ ^ 2 ≤ nldglR1 β δ g` whose trajectory norm squared fails to tend to
`nldglR2 β δ g` and exits strictly below `nldglR2 β δ g` at some time $t > 0$. -/
theorem not_nldgl_tendsto_R2_of_disc_pos :
    ∃ (α β δ : ℝ) (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2),
      0 < α ∧ 0 < β ∧ 1 < δ ∧ g ≠ 0 ∧ 0 < nldglDisc β δ g ∧
      nldglR2 β δ g < ‖v₀‖ ^ 2 ∧ ‖v₀‖ ^ 2 ≤ nldglR1 β δ g ∧
      ¬ Filter.Tendsto (fun t ↦ ‖nldglSemigroup α β δ g t v₀‖ ^ 2)
        Filter.atTop (𝓝 (nldglR2 β δ g)) ∧
      ∃ t > (0 : ℝ), ‖nldglSemigroup α β δ g t v₀‖ ^ 2 < nldglR2 β δ g := by
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  let v₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 4 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  obtain ⟨_, hg_ne, hD, hR2, hR1⟩ := witness_g_params
  have hv₀_norm : ‖v₀‖ = 1 / 4 := norm_smul_e0 (by norm_num)
  have hv₀_ball : v₀ ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right, hv₀_norm]
  obtain ⟨v_eq, hv_ball, _, _, _, hv_fix, hv_eq_lt⟩ := nldgl_witness_equilibrium
  have htend : Tendsto (fun t ↦ nldglSemigroup 1 (1 / 10) 2 g t v₀) atTop (𝓝 v_eq) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun t : ℝ ↦ Real.exp (-(127 / 160 : ℝ) * t) * ‖v₀ - v_eq‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa [mul_comm] using
        (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero
          (by norm_num : (0 : ℝ) < 127 / 160) ‖v₀ - v_eq‖))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    calc ‖nldglSemigroup 1 (1 / 10) 2 g t v₀ - v_eq‖ = ‖nldglSemigroup 1 (1 / 10) 2 g t v₀ -
          nldglSemigroup 1 (1 / 10) 2 g t v_eq‖ := by rw [hv_fix t ht]
      _ ≤ Real.exp (-(127 / 160 : ℝ) * t) * ‖v₀ - v_eq‖ := by
          dsimp only [g]; exact nldgl_contraction_witness 1 hD.le hR2.le hR1.le hv₀_ball hv_ball ht
  have htend_sq := (htend.norm).pow 2
  obtain ⟨t, ht0, ht_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_order.mp htend_sq).2 (nldglR2 (1 / 10) 2 g) hv_eq_lt)).exists
  exact ⟨1, 1 / 10, 2, g, v₀, one_pos, by norm_num, one_lt_two, hg_ne, hD,
    by rw [hv₀_norm]; exact hR2, by rw [hv₀_norm]; exact hR1.le,
    fun h ↦ hv_eq_lt.ne (tendsto_nhds_unique htend_sq h), ⟨t, ht0, ht_lt⟩⟩

end ErratumFour

end Papers.arxiv_2104_00338

end
