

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
/-!
# Closeness of DGL Solutions and Congruence of Global and Restricted Attractors
This module formalizes Section 1 and Section 4 of Dirk Hennig and Nikos I. Karachalios,
*Dynamics of nonlocal and local discrete Ginzburg–Landau equations: global attractors and their
congruence* (`GLEv27_NonlinearAnalysis.tex`), establishing:
1. The continuous embedding `DiscreteGL.toLpInfty` from $\ell^2(\mathbb{Z}, \mathbb{C})$ into
   $\ell^\infty(\mathbb{Z}, \mathbb{C})$.
2. General a priori trajectory closeness estimates on $[0, T]$ for L-DGL and NL-DGL solutions with
   shared forcing $g$, together with zero-forcing energy bounds for $\delta \le 1$ (including
   finite-horizon existence and uniqueness for NL-DGL via a Bernoulli ODE barrier) and the sharp
   algebraic estimates for $R_2(\beta, \delta, g)$.
3. Repaired $\mathcal{O}(\epsilon^3)$ closeness theorems (`\label{Theorem:closeness}`) in $\ell^2$,
   $\ell^\infty$, and pointwise site norms (`\label{infdist}`), for both $\delta > 1$ (with $g = 0$
   and with $\mathcal{O}(\epsilon)$-scaled forcing $g$) and $\delta \le 1$ (with $g = 0$ on
   $[0, T_f]$).
4. Repaired attractor congruence and quantitative proximity (`\label{Theorem:congruence}`) between
   `DiscreteGL.nldglRestrictedAttractor` and `DiscreteGL.ldglGlobalAttractor` in the dissipative
   regime $\delta > 1$.
5. Active joint-hypothesis non-vacuity witnesses on nonzero initial data and nonzero forcing.
## Main declarations
* **$\ell^2 \hookrightarrow \ell^\infty$ embedding**:
  `DiscreteGL.toLpInfty`, `DiscreteGL.toLpInfty_def`, `DiscreteGL.toLpInfty_apply`,
  `DiscreteGL.norm_toLpInfty_le`, `DiscreteGL.dist_toLpInfty_le`.
* **General closeness & a priori bounds**:
  `DiscreteGL.norm_ldgl_sub_nldgl_le`, `DiscreteGL.norm_ldgl_sub_nldgl_le_one`,
  `DiscreteGL.norm_sq_ldglSemigroup_zero_le`, `DiscreteGL.norm_ldglSemigroup_zero_le`,
  `DiscreteGL.nldglTimeFactor`, `DiscreteGL.nldglTimeFactor_def`,
  `DiscreteGL.nldglTimeFactor_one`, `DiscreteGL.nldglTimeFactor_ne_one`,
  `DiscreteGL.nldglTimeFactor_zero`, `DiscreteGL.nldglTimeFactor_nonneg`,
  `DiscreteGL.existsUnique_localForwardODESol_nldglOp_zero`,
  `DiscreteGL.ldglAbsorbRadius_sq_le_nldglR2`, `DiscreteGL.ldglAbsorbRadius_le_sqrt_nldglR2`,
  `DiscreteGL.nldglR2_le_two_mul_div_sq`.
* **Closeness theorems & $\ell^\infty$ corollaries**:
  `DiscreteGL.ldgl_sub_nldgl_closeness_zero_sqrt_of_one_lt`,
  `DiscreteGL.ldgl_sub_nldgl_closeness_zero_of_one_lt`,
  `DiscreteGL.limsup_ldgl_sub_nldgl_of_one_lt`,
  `DiscreteGL.tendsto_ldgl_sub_nldgl_zero_of_one_lt`,
  `DiscreteGL.ldgl_sub_nldgl_closeness_forcing_of_one_lt`,
  `DiscreteGL.limsup_ldgl_sub_nldgl_forcing_of_one_lt`,
  `DiscreteGL.closenessConstLeOne`, `DiscreteGL.closenessConstLeOne_def`,
  `DiscreteGL.closenessConstLeOne_nonneg`,
  `DiscreteGL.ldgl_sub_nldgl_closeness_of_le_one`,
  `DiscreteGL.ldgl_sub_nldgl_closeness_eventually_of_le_one`,
  `DiscreteGL.toLpInfty_ldgl_sub_nldgl_closeness_zero_of_one_lt`,
  `DiscreteGL.toLpInfty_ldgl_sub_nldgl_closeness_forcing_of_one_lt`,
  `DiscreteGL.toLpInfty_ldgl_sub_nldgl_closeness_of_le_one`,
  `DiscreteGL.site_ldgl_sub_nldgl_closeness_zero_of_one_lt`,
  `DiscreteGL.site_ldgl_sub_nldgl_closeness_of_le_one`.
* **Congruence and quantitative proximity of attractors**:
  `DiscreteGL.nldglRestrictedAttractor_eq_ldglGlobalAttractor_zero`,
  `DiscreteGL.hausdorffSemidist_nldgl_ldgl_zero`,
  `DiscreteGL.hausdorffDist_nldgl_ldgl_zero`,
  `DiscreteGL.ldglGlobalAttractor_subset_closedBall_of_nldglR2_le`,
  `DiscreteGL.hausdorffSemidist_nldgl_ldgl_le`,
  `DiscreteGL.hausdorffSemidist_ldgl_nldgl_le`,
  `DiscreteGL.hausdorffDist_nldgl_ldgl_le`,
  `DiscreteGL.hausdorffDist_nldgl_ldgl_le_eps_cube`.
* **Joint-hypothesis witnesses**:
  `DiscreteGL.closeness_one_lt_active_witness`, `DiscreteGL.closeness_le_one_active_witness`,
  `DiscreteGL.congruence_nonzero_forcing_active_witness`.
## Source correspondence
`GLEv27_NonlinearAnalysis.tex`:
- Section 2 (`(187)–(188)`): `DiscreteGL.toLpInfty`, `DiscreteGL.norm_toLpInfty_le`.
- Section 1 & Section 4 (`\label{Theorem:closeness}`, lines 81–105 and 1167–1235):
  `DiscreteGL.norm_ldgl_sub_nldgl_le`, `DiscreteGL.norm_ldgl_sub_nldgl_le_one`,
  `DiscreteGL.ldgl_sub_nldgl_closeness_zero_of_one_lt`,
  `DiscreteGL.ldgl_sub_nldgl_closeness_forcing_of_one_lt`,
  `DiscreteGL.ldgl_sub_nldgl_closeness_of_le_one`.
- Section 4 (`\label{infdist}`, lines 1240–1243):
  `DiscreteGL.toLpInfty_ldgl_sub_nldgl_closeness_zero_of_one_lt`,
  `DiscreteGL.toLpInfty_ldgl_sub_nldgl_closeness_forcing_of_one_lt`,
  `DiscreteGL.toLpInfty_ldgl_sub_nldgl_closeness_of_le_one`.
- Section 1 & Section 4 (`\label{Theorem:congruence}`, lines 135–142 and 1248–1293):
  `DiscreteGL.nldglRestrictedAttractor_eq_ldglGlobalAttractor_zero`,
  `DiscreteGL.hausdorffSemidist_nldgl_ldgl_zero`, `DiscreteGL.hausdorffDist_nldgl_ldgl_zero`,
  `DiscreteGL.hausdorffSemidist_nldgl_ldgl_le`, `DiscreteGL.hausdorffSemidist_ldgl_nldgl_le`,
  `DiscreteGL.hausdorffDist_nldgl_ldgl_le`.
## Formalization Notes
1. **Missing smallness and forcing-scaling guards in `\label{Theorem:closeness}`**
   (`GLEv27_NonlinearAnalysis.tex`, lines 81–105): When $1 < \delta$, NL-DGL global existence
   requires `0 ≤ nldglDisc β δ g` and `(C_v0 * ε) ^ 2 ≤ nldglR1 β δ g`; when $g \ne 0$ is fixed
   independent of $\epsilon$, trajectories remain $\mathcal{O}(\|g\|)$ rather than
   $\mathcal{O}(\epsilon)$, so uniform $\mathcal{O}(\epsilon^3)$ closeness requires either $g = 0$
   or $\|g\| \le C_g \epsilon$. When $\delta \le 1$, NL-DGL requires an $\epsilon$-smallness
   threshold on $[0, T_f]$ to avoid finite-time blow-up.
2. **Factor-of-$2$, exponent, and sign typos in `(1197)–(1234)`**:
   Line 1197 omits dividing by $2$ when passing from $\frac{d}{dt}\|\Delta\|^2$ to
   $\frac{d}{dt}\|\Delta\|$, leaving spurious factors of $2$ in `(1202)` and `(1221)`. Line 1227
   prints $\exp[-2(1-\delta)t] - 1$, and `(1233)` omits the $e^{3(1-\delta)T_f}$ amplification of
   $R_u^3 + R_v^3$ on $[0, T_f]$ for $\delta < 1$. Line 1217 erroneously inserts $\epsilon^3$ into
   $C_1$ inside `(97)`.
3. **Asymmetry and scaling flaws in `\label{Theorem:congruence}`** (`lines 135–142, 1248–1293`):
   Line 1264 falsely equates $d_H(S_u(t)\mathcal{B}, \mathcal{A}_u)$ with
   $d_H(\mathcal{A}_u, S_u(t)\mathcal{B})$, `(1273)` writes $\inf$ instead of $\sup$, and sending
   $\epsilon \to 0$ on a fixed set $\mathcal{B}$ contradicts fixed nonzero forcing $g \ne 0$.
   Exact congruence $\mathcal{A}_v = \mathcal{A}_u = \{0\}$ holds at $g = 0$; for general $g$ with
   $0 < \mathrm{nldglDisc}\,\beta\,\delta\,g$, both directional Hausdorff semidistances and the
   symmetric Hausdorff distance are $\mathcal{O}(\|g\|^3)$ (`≤ 2√(1+β²) R₂^{3/2} / (δ - 1)`).
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2104_00338

/-! ### 1. Continuous Embedding $\ell^2(\mathbb{Z}, \mathbb{C}) \hookrightarrow \ell^\infty$ -/

section LpEmbedding

/-- The continuous $\mathbb{C}$-linear embedding $\ell^2(\mathbb{Z}, \mathbb{C}) \hookrightarrow
\ell^\infty(\mathbb{Z}, \mathbb{C})$. -/
def toLpInfty : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u, (lp.memℓp u).of_exponent_ge le_top⟩
      map_add' := fun _ _ ↦ lp.ext rfl
      map_smul' := fun _ _ ↦ lp.ext rfl }
    1
    fun u ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg u) (lpTwo_norm_apply_le u)

/-- Function-level definitional formula for `DiscreteGL.toLpInfty`. -/
theorem toLpInfty_def (u : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⇑(toLpInfty u) = ⇑u :=
  rfl

/-- Coordinate evaluation of `DiscreteGL.toLpInfty`. -/
@[simp, grind =]
theorem toLpInfty_apply (u : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    toLpInfty u n = u n :=
  rfl

/-- Norm contraction `‖toLpInfty u‖ ≤ ‖u‖` for the embedding $\ell^2 \hookrightarrow \ell^\infty$.
-/
theorem norm_toLpInfty_le (u : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖toLpInfty u‖ ≤ ‖u‖ :=
  lp.norm_le_of_forall_le (norm_nonneg u) (lpTwo_norm_apply_le u)

/-- Distance contraction `dist (toLpInfty u) (toLpInfty v) ≤ dist u v`. -/
theorem dist_toLpInfty_le (u v : lp (fun _ : ℤ ↦ ℂ) 2) :
    dist (toLpInfty u) (toLpInfty v) ≤ dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_toLpInfty_le (u - v)

end LpEmbedding

/-! ### 2. General Closeness Comparison and A Priori Bounds -/

section GeneralBounds

private lemma sqrt_one_add_sq_le (β : ℝ) : Real.sqrt (1 + β ^ 2) ≤ 1 + |β| := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_abs β, abs_nonneg β]

private lemma hasDerivAt_norm_sq_ldgl_sub_nldgl_Ioo (α β δ : ℝ)
    (g u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T : ℝ} {u v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (ldglOp α β δ g) Set.univ u₀ T u)
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ T v)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ ‖u s - v s‖ ^ 2)
      (2 * (1 - δ) * ‖u t - v t‖ ^ 2 -
        2 * ∑' n : ℤ, ‖(u t - v t) (n + 1) - (u t - v t) n‖ ^ 2 +
        2 * ⟪salernoNonlinOp β 1 0 (u t) - salernoNonlinOp β 0 1 (v t), u t - v t⟫_ℝ) t :=
  (hasDerivWithinAt_norm_sq_ldgl_sub_nldgl α β δ g u₀ v₀ hu hv
    (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma ldgl_sub_nldgl_deriv_bound (β δ : ℝ) {T R_u R_v : ℝ}
    {u v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2} (hRu : ∀ s ∈ Set.Icc 0 T, ‖u s‖ ≤ R_u)
    (hRv : ∀ s ∈ Set.Icc 0 T, ‖v s‖ ≤ R_v) {s : ℝ} (hs : s ∈ Set.Ioo 0 T) :
    2 * (1 - δ) * ‖u s - v s‖ ^ 2 -
        2 * ∑' n : ℤ, ‖(u s - v s) (n + 1) - (u s - v s) n‖ ^ 2 +
        2 * ⟪salernoNonlinOp β 1 0 (u s) - salernoNonlinOp β 0 1 (v s), u s - v s⟫_ℝ ≤
      -2 * (δ - 1) * ‖u s - v s‖ ^ 2 +
        2 * (Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3)) * ‖u s - v s‖ := by
  have hsIcc := Set.Ioo_subset_Icc_self hs
  have h1 := deriv_norm_sq_ldgl_sub_nldgl_le β δ (u s) (v s)
  have hus : ‖u s‖ ^ 3 ≤ R_u ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hRu s hsIcc) 3
  have hvs : ‖v s‖ ^ 3 ≤ R_v ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hRv s hsIcc) 3
  have hmul1 : Real.sqrt (1 + β ^ 2) * (‖u s‖ ^ 3 + ‖v s‖ ^ 3) ≤
      Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3) :=
    mul_le_mul_of_nonneg_left (add_le_add hus hvs) (Real.sqrt_nonneg _)
  have hmul2 : 2 * Real.sqrt (1 + β ^ 2) * (‖u s‖ ^ 3 + ‖v s‖ ^ 3) ≤
      2 * (Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3)) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul1 zero_le_two
  have hcub := mul_le_mul_of_nonneg_right hmul2 (norm_nonneg (u s - v s))
  linarith

/-- **General L-DGL vs NL-DGL closeness comparison (`δ ≠ 1`)**: when `u` solves L-DGL and `v`
solves NL-DGL on `[0, T]` with the same forcing `g` and bounds `‖u s‖ ≤ R_u`, `‖v s‖ ≤ R_v`,
their $\ell^2$ distance satisfies the Grönwall estimate on `[0, T]`. -/
theorem norm_ldgl_sub_nldgl_le (α β : ℝ) {δ : ℝ} (hδ : δ ≠ 1)
    (g u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T R_u R_v : ℝ} {u v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (ldglOp α β δ g) Set.univ u₀ T u)
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ T v)
    (hRu : ∀ s ∈ Set.Icc 0 T, ‖u s‖ ≤ R_u)
    (hRv : ∀ s ∈ Set.Icc 0 T, ‖v s‖ ≤ R_v) :
    ∀ t ∈ Set.Icc 0 T,
      ‖u t - v t‖ ≤ ‖u₀ - v₀‖ * Real.exp (-(δ - 1) * t) +
        (Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3) / (δ - 1)) *
          (1 - Real.exp (-(δ - 1) * t)) := by
  have hRu0 : 0 ≤ R_u := (norm_nonneg _).trans (hRu 0 ⟨le_rfl, hu.nonneg⟩)
  have hRv0 : 0 ≤ R_v := (norm_nonneg _).trans (hRv 0 ⟨le_rfl, hu.nonneg⟩)
  have hcont : ContinuousOn (fun s ↦ ‖u s - v s‖) (Set.Icc 0 T) :=
    (hu.continuousOn.sub hv.continuousOn).norm
  have hgr := scalar_norm_gronwall_le hcont (fun _ _ ↦ norm_nonneg _)
    (fun s hs ↦ hasDerivAt_norm_sq_ldgl_sub_nldgl_Ioo α β δ g u₀ v₀ hu hv hs)
    (fun s hs ↦ ldgl_sub_nldgl_deriv_bound β δ hRu hRv hs) (by positivity) (sub_ne_zero.mpr hδ)
  intro t ht
  simpa only [hu.apply_zero, hv.apply_zero] using hgr t ht

/-- **General L-DGL vs NL-DGL closeness comparison (`δ = 1`)**: when `u` solves L-DGL and `v`
solves NL-DGL at `δ = 1` on `[0, T]` with the same forcing `g` and bounds `‖u s‖ ≤ R_u`,
`‖v s‖ ≤ R_v`, their $\ell^2$ distance grows at most linearly on `[0, T]`. -/
theorem norm_ldgl_sub_nldgl_le_one (α β : ℝ)
    (g u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T R_u R_v : ℝ} {u v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (ldglOp α β 1 g) Set.univ u₀ T u)
    (hv : ODE.IsLocalForwardODESol (nldglOp α β 1 g) Set.univ v₀ T v)
    (hRu : ∀ s ∈ Set.Icc 0 T, ‖u s‖ ≤ R_u)
    (hRv : ∀ s ∈ Set.Icc 0 T, ‖v s‖ ≤ R_v) :
    ∀ t ∈ Set.Icc 0 T,
      ‖u t - v t‖ ≤ ‖u₀ - v₀‖ + Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3) * t := by
  have hRu0 : 0 ≤ R_u := (norm_nonneg _).trans (hRu 0 ⟨le_rfl, hu.nonneg⟩)
  have hRv0 : 0 ≤ R_v := (norm_nonneg _).trans (hRv 0 ⟨le_rfl, hu.nonneg⟩)
  have hcont : ContinuousOn (fun s ↦ ‖u s - v s‖) (Set.Icc 0 T) :=
    (hu.continuousOn.sub hv.continuousOn).norm
  have hgr := scalar_norm_gronwall_le_zero hcont (fun _ _ ↦ norm_nonneg _)
    (fun s hs ↦ hasDerivAt_norm_sq_ldgl_sub_nldgl_Ioo α β 1 g u₀ v₀ hu hv hs)
    (fun s hs ↦ by simpa using ldgl_sub_nldgl_deriv_bound β 1 hRu hRv hs) (by positivity)
  intro t ht
  simpa only [hu.apply_zero, hv.apply_zero] using hgr t ht

/-- **Zero-forcing L-DGL energy bound**: for all `α, β, δ : ℝ` and `0 ≤ t`,
`‖ldglSemigroup α β δ 0 t u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 * Real.exp (2 * (1 - δ) * t)`. -/
theorem norm_sq_ldglSemigroup_zero_le (α β δ : ℝ) (u₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖ldglSemigroup α β δ 0 t u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 * Real.exp (2 * (1 - δ) * t) := by
  let u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2 := fun s ↦ ldglSemigroup α β δ 0 s u₀
  have hu : ODE.IsLocalForwardODESol (ldglOp α β δ 0) Set.univ u₀ t u :=
    (isGlobalForwardODESol_ldglSemigroup α β δ 0 u₀).restrict_Icc ht
  have hcont : ContinuousOn (fun s ↦ ‖u s‖ ^ 2) (Set.Icc 0 t) :=
    (hu.continuousOn.norm).pow 2
  let d : ℝ → ℝ := fun s ↦
    -2 * (δ - 1) * ‖u s‖ ^ 2 - 2 * ∑' n : ℤ, ‖u s (n + 1) - u s n‖ ^ 2 -
      2 * ∑' n : ℤ, ‖u s n‖ ^ 4 + 2 * ⟪(0 : lp (fun _ : ℤ ↦ ℂ) 2), u s⟫_ℝ
  have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r ↦ ‖u r‖ ^ 2) (d s) s := fun s hs ↦
    (hasDerivWithinAt_norm_sq_ldglOp α β δ 0 u₀ hu
      (Set.Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hd_le : ∀ s ∈ Set.Ioo 0 t, d s ≤ 2 * (1 - δ) * ‖u s‖ ^ 2 := fun s _ ↦ by
    have h1 : 0 ≤ ∑' n : ℤ, ‖u s (n + 1) - u s n‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑' n : ℤ, ‖u s n‖ ^ 4 := tsum_nonneg fun _ ↦ by positivity
    have h0 : ⟪(0 : lp (fun _ : ℤ ↦ ℂ) 2), u s⟫_ℝ = 0 := inner_zero_left _
    dsimp [d]; linarith
  have hu0 : ‖u 0‖ ^ 2 = ‖u₀‖ ^ 2 := by simp [u, ldglSemigroup_zero]
  by_cases hδ : δ = 1
  · subst hδ
    have hgr := scalar_gronwall_le_of_deriv_le hcont hderiv
      (fun s hs ↦ by simpa using hd_le s hs) t ⟨ht, le_rfl⟩
    simpa [u, hu0] using hgr
  · have ha : -2 * (1 - δ) ≠ 0 := fun h ↦ hδ (by linarith)
    simpa [u, hu0] using scalar_gronwall_le_of_deriv_add_mul_le (b := 0) hcont hderiv
      (fun s hs ↦ by linarith [hd_le s hs]) ha t ⟨ht, le_rfl⟩

/-- Zero-forcing L-DGL norm bound:
`‖ldglSemigroup α β δ 0 t u₀‖ ≤ ‖u₀‖ * Real.exp ((1 - δ) * t)` for `0 ≤ t`. -/
theorem norm_ldglSemigroup_zero_le (α β δ : ℝ) (u₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖ldglSemigroup α β δ 0 t u₀‖ ≤ ‖u₀‖ * Real.exp ((1 - δ) * t) := by
  have hpow : (‖u₀‖ * Real.exp ((1 - δ) * t)) ^ 2 = ‖u₀‖ ^ 2 * Real.exp (2 * (1 - δ) * t) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; simp only [Nat.cast_ofNat]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    ((norm_sq_ldglSemigroup_zero_le α β δ u₀ ht).trans_eq hpow.symm)

/-- Horizon growth integral $M_0(\delta, T_f) = \int_0^{T_f} e^{2(1-\delta)s}\,ds$, equal to
$T_f$ when $\delta = 1$ and $(e^{2(1-\delta)T_f} - 1)/(2(1-\delta))$ when $\delta \ne 1$. -/
def nldglTimeFactor (δ T_f : ℝ) : ℝ :=
  if δ = 1 then T_f else (Real.exp (2 * (1 - δ) * T_f) - 1) / (2 * (1 - δ))

/-- Definitional formula for `DiscreteGL.nldglTimeFactor`. -/
theorem nldglTimeFactor_def (δ T_f : ℝ) :
    nldglTimeFactor δ T_f =
      if δ = 1 then T_f else (Real.exp (2 * (1 - δ) * T_f) - 1) / (2 * (1 - δ)) :=
  rfl

/-- At `δ = 1`, `DiscreteGL.nldglTimeFactor 1 T_f = T_f`. -/
@[simp, grind =]
theorem nldglTimeFactor_one (T_f : ℝ) : nldglTimeFactor 1 T_f = T_f := by
  simp [nldglTimeFactor_def]

/-- For `δ ≠ 1`, `DiscreteGL.nldglTimeFactor δ T_f` equals
`(exp (2 * (1 - δ) * T_f) - 1) / (2 * (1 - δ))`. -/
theorem nldglTimeFactor_ne_one {δ : ℝ} (hδ : δ ≠ 1) (T_f : ℝ) :
    nldglTimeFactor δ T_f = (Real.exp (2 * (1 - δ) * T_f) - 1) / (2 * (1 - δ)) := by
  simp [nldglTimeFactor_def, hδ]

/-- At `T_f = 0`, `DiscreteGL.nldglTimeFactor δ 0 = 0`. -/
@[simp, grind =]
theorem nldglTimeFactor_zero (δ : ℝ) : nldglTimeFactor δ 0 = 0 := by
  rw [nldglTimeFactor_def]
  split_ifs <;> simp

private lemma hasDerivAt_nldglTimeFactor (δ t : ℝ) :
    HasDerivAt (nldglTimeFactor δ) (Real.exp (2 * (1 - δ) * t)) t := by
  by_cases hδ : δ = 1
  · subst hδ; simpa [show nldglTimeFactor (1 : ℝ) = id from funext nldglTimeFactor_one] using
      hasDerivAt_id t
  · have h2 : 2 * (1 - δ) ≠ 0 := fun h ↦ hδ (by linarith)
    rw [show nldglTimeFactor δ = fun s ↦ (Real.exp (2 * (1 - δ) * s) - 1) / (2 * (1 - δ)) from
      funext (nldglTimeFactor_ne_one hδ)]
    exact ((((hasDerivAt_id t).const_mul (2 * (1 - δ))).exp.sub_const 1).div_const
      (2 * (1 - δ))).congr_deriv (by simp [h2])

private lemma monotone_nldglTimeFactor (δ : ℝ) : Monotone (nldglTimeFactor δ) :=
  monotone_of_deriv_nonneg
    (fun t ↦ (hasDerivAt_nldglTimeFactor δ t).differentiableAt)
    (fun t ↦ by rw [(hasDerivAt_nldglTimeFactor δ t).deriv]; exact (Real.exp_pos _).le)

/-- Nonnegativity of `DiscreteGL.nldglTimeFactor δ t` for `0 ≤ t`. -/
theorem nldglTimeFactor_nonneg (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ nldglTimeFactor δ t := by
  simpa only [nldglTimeFactor_zero] using monotone_nldglTimeFactor δ ht

private lemma neg_tsum_nonlocal_cubic_le (β : ℝ) (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    -(∑' n : ℤ,
        ((((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re) ≤
      2 * Real.sqrt (1 + β ^ 2) * (‖v‖ ^ 2) ^ 2 := by
  have h4 : ∑' n : ℤ, ‖v n‖ ^ 4 ≤ (‖v‖ ^ 2) ^ 2 := by
    simpa only [← pow_mul] using lpTwo_tsum_norm_pow_four_le v
  exact (neg_le_abs _).trans ((abs_tsum_nonlocal_cubic_le β v).trans
    (mul_le_mul_of_nonneg_left h4 (by positivity)))

private lemma nldgl_zero_deriv_norm_sq_le (α β δ : ℝ) (v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {T' : ℝ} {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ 0) Set.univ v₀ T' v)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T') :
    ∃ d : ℝ, HasDerivAt (fun s ↦ ‖v s‖ ^ 2) d t ∧
      d ≤ 2 * (1 - δ) * ‖v t‖ ^ 2 + 2 * Real.sqrt (1 + β ^ 2) * (‖v t‖ ^ 2) ^ 2 := by
  let d : ℝ :=
    -2 * (δ - 1) * ‖v t‖ ^ 2 - 2 * ∑' n : ℤ, ‖v t (n + 1) - v t n‖ ^ 2 -
      ∑' n : ℤ,
        ((((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖v t n‖ ^ 2 : ℂ) * (v t (n + 1) + v t (n - 1)))) * starRingEnd ℂ (v t n)).re +
      2 * ⟪(0 : lp (fun _ : ℤ ↦ ℂ) 2), v t⟫_ℝ
  refine ⟨d, (hasDerivWithinAt_norm_sq_nldglOp α β δ 0 v₀ hv
    (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2), ?_⟩
  have h1 : 0 ≤ ∑' n : ℤ, ‖v t (n + 1) - v t n‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have h0 : ⟪(0 : lp (fun _ : ℤ ↦ ℂ) 2), v t⟫_ℝ = 0 := inner_zero_left _
  have hnl := neg_tsum_nonlocal_cubic_le β (v t)
  dsimp [d]; linarith

private lemma nldgl_zero_barrier_eta (α β δ : ℝ) (v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {T' : ℝ} (v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2)
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ 0) Set.univ v₀ T' v)
    {η : ℝ} (hη : 0 < η)
    (hk_Tf : (2 * Real.sqrt (1 + β ^ 2) + η) * (‖v₀‖ ^ 2 + η) * nldglTimeFactor δ T' < 3 / 4) :
    ∀ t ∈ Set.Icc 0 T',
      ‖v t‖ ^ 2 * Real.exp (-2 * (1 - δ) * t) ≤
        (‖v₀‖ ^ 2 + η) /
          (1 - (2 * Real.sqrt (1 + β ^ 2) + η) * (‖v₀‖ ^ 2 + η) * nldglTimeFactor δ t) := by
  let A' : ℝ := 2 * (1 - δ)
  let B : ℝ := 2 * Real.sqrt (1 + β ^ 2)
  let M₀ : ℝ → ℝ := nldglTimeFactor δ
  let c : ℝ := ‖v₀‖ ^ 2 + η
  let k : ℝ := (B + η) * c
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hk_pos : 0 < k := by dsimp [k, B]; positivity
  let z : ℝ → ℝ := fun t ↦ ‖v t‖ ^ 2 * Real.exp (-A' * t)
  let w : ℝ → ℝ := fun s ↦ c / (1 - k * M₀ s)
  have hz_cont : ContinuousOn z (Set.Icc 0 T') := ((hv.continuousOn.norm).pow 2).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hdenom_pos : ∀ s ∈ Set.Icc 0 T', 1 / 4 < 1 - k * M₀ s := fun s hs ↦ by
    have hks := mul_le_mul_of_nonneg_left (monotone_nldglTimeFactor δ hs.2) hk_pos.le
    dsimp [k, c, B, M₀] at hks hk_Tf ⊢; linarith
  have hw_cont : ContinuousOn w (Set.Icc 0 T') :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul
      fun s _ ↦ (hasDerivAt_nldglTimeFactor δ s).continuousAt.continuousWithinAt))
      fun s hs ↦ by linarith [hdenom_pos s hs]
  have hw_deriv : ∀ s ∈ Set.Ioo 0 T',
      HasDerivAt w ((B + η) * Real.exp (A' * s) * w s ^ 2) s := fun s hs ↦ by
    have hden_ne : 1 - k * M₀ s ≠ 0 := by linarith [hdenom_pos s (Set.Ioo_subset_Icc_self hs)]
    have hden_d : HasDerivAt (fun r ↦ 1 - k * M₀ r) (-k * Real.exp (A' * s)) s :=
      (((hasDerivAt_nldglTimeFactor δ s).const_mul k).const_sub (1 : ℝ)).congr_deriv (by ring)
    refine ((hasDerivAt_const s c).div hden_d hden_ne).congr_deriv ?_
    dsimp [w, k]; field_simp [hden_ne]; ring
  intro t ht
  by_contra hnot
  have hnot' : w t < z t := by simpa [w, z, A', B, M₀, neg_mul] using lt_of_not_ge hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 T' | w s ≤ z s}
  have hS_closed : IsClosed S := by
    rw [show S = Set.Icc 0 T' ∩ (fun s ↦ z s - w s) ⁻¹' Set.Ici 0 by ext s; simp [S, sub_nonneg]]
    exact (hz_cont.sub hw_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨t, ht, hnot'.le⟩ hS_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
    have hwz := ht₁_mem.2; rw [← h0] at hwz
    have hz0 : z 0 = ‖v₀‖ ^ 2 := by simp [z, hv.apply_zero]
    have hw0 : w 0 = c := by simp [w, M₀]
    dsimp [c] at hw0; linarith
  have hlt_before : ∀ s ∈ Set.Ico 0 t₁, z s < w s := fun s hs ↦ by_contra fun hle ↦
    not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hle⟩) hs.2
  have ht₁_lt : t₁ < T' := lt_of_le_of_ne ht₁_mem.1.2 fun hEq ↦ by
    have ht_eq : t = T' := le_antisymm ht.2 (hEq ▸ csInf_le hS_bdd ⟨ht, hnot'.le⟩)
    have hdiff_cont : ContinuousWithinAt (fun s ↦ z s - w s) (Set.Icc 0 T') T' :=
      (hz_cont.sub hw_cont) T' ⟨ht.1.trans ht.2, le_rfl⟩
    dsimp only [ContinuousWithinAt] at hdiff_cont
    rw [nhdsWithin_Icc_eq_nhdsLE (ht₁_pos.trans_eq hEq)] at hdiff_cont
    have hev_T' : ∀ᶠ s in 𝓝[<] T', 0 < z s - w s :=
      (hdiff_cont.mono_left (nhdsWithin_mono T' (s := Set.Iio T') fun _ hr ↦ hr.le))
        (Ioi_mem_nhds (sub_pos.mpr (ht_eq ▸ hnot')))
    obtain ⟨s, hs_pos, hs_Ioo⟩ := (hev_T'.and (Ioo_mem_nhdsLT (ht₁_pos.trans_eq hEq))).exists
    linarith [hs_Ioo.2, hEq,
      csInf_le hS_bdd (⟨⟨hs_Ioo.1.le, hs_Ioo.2.le⟩, (sub_pos.mp hs_pos).le⟩ : s ∈ S)]
  have hz_eq_w : z t₁ = w t₁ := by
    have hcont_l : Filter.Tendsto (fun s ↦ z s - w s) (𝓝[<] t₁) (𝓝 (z t₁ - w t₁)) :=
      ((hz_cont.sub hw_cont) t₁ ht₁_mem.1).tendsto.mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) fun r hr ↦ ⟨hr.1.le, hr.2.le.trans ht₁_mem.1.2⟩))
    have hev : ∀ᶠ s in 𝓝[<] t₁, z s - w s ≤ 0 := mem_of_superset (Ioo_mem_nhdsLT ht₁_pos)
      fun s hs ↦ sub_nonpos.mpr (hlt_before s ⟨hs.1.le, hs.2⟩).le
    exact le_antisymm (sub_nonpos.mp (le_of_tendsto hcont_l hev)) ht₁_mem.2
  obtain ⟨d, hd, hd_le⟩ := nldgl_zero_deriv_norm_sq_le α β δ v₀ hv ⟨ht₁_pos, ht₁_lt⟩
  have hexp_d : HasDerivAt (fun s ↦ Real.exp (-A' * s)) (-A' * Real.exp (-A' * t₁)) t₁ :=
    (((hasDerivAt_id' t₁).const_mul (-A')).exp).congr_deriv (by ring)
  have hz_d := hd.mul hexp_d
  have hz_d_le : d * Real.exp (-A' * t₁) + ‖v t₁‖ ^ 2 * (-A' * Real.exp (-A' * t₁)) ≤
      B * Real.exp (A' * t₁) * z t₁ ^ 2 := by
    have h2 : d - A' * ‖v t₁‖ ^ 2 ≤ B * (‖v t₁‖ ^ 2) ^ 2 := by dsimp [A', B]; linarith
    have hid : Real.exp (A' * t₁) * Real.exp ((2 : ℕ) * (-A' * t₁)) = Real.exp (-A' * t₁) := by
      rw [← Real.exp_add]; simp only [Nat.cast_ofNat]; congr 1; ring
    have hexp_eq : B * (‖v t₁‖ ^ 2) ^ 2 * Real.exp (-A' * t₁) =
        B * Real.exp (A' * t₁) * z t₁ ^ 2 := by
      dsimp [z]; rw [mul_pow, ← Real.exp_nat_mul]; calc
        _ = B * (‖v t₁‖ ^ 2) ^ 2 *
            (Real.exp (A' * t₁) * Real.exp ((2 : ℕ) * (-A' * t₁))) := by rw [hid]
        _ = _ := by ring
    exact ((show d * Real.exp (-A' * t₁) + ‖v t₁‖ ^ 2 * (-A' * Real.exp (-A' * t₁)) =
        (d - A' * ‖v t₁‖ ^ 2) * Real.exp (-A' * t₁) by ring).le.trans
      (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)).trans_eq hexp_eq
  have hz_pos : 0 < z t₁ := hz_eq_w.symm ▸ (div_pos hc_pos (by linarith [hdenom_pos t₁ ht₁_mem.1]))
  have hdiff_neg : (d * Real.exp (-A' * t₁) + ‖v t₁‖ ^ 2 * (-A' * Real.exp (-A' * t₁))) -
      (B + η) * Real.exp (A' * t₁) * w t₁ ^ 2 < 0 := by
    rw [← hz_eq_w]
    have hlt : B * Real.exp (A' * t₁) * z t₁ ^ 2 <
        (B + η) * Real.exp (A' * t₁) * z t₁ ^ 2 :=
      mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right (show B < B + η by linarith) (Real.exp_pos (A' * t₁)))
        (sq_pos_of_pos hz_pos)
    linarith
  have hslope : Tendsto (slope (fun s ↦ z s - w s) t₁) (𝓝[<] t₁)
      (𝓝 ((d * Real.exp (-A' * t₁) + ‖v t₁‖ ^ 2 * (-A' * Real.exp (-A' * t₁))) -
        (B + η) * Real.exp (A' * t₁) * w t₁ ^ 2)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hz_d.sub (hw_deriv t₁ ⟨ht₁_pos, ht₁_lt⟩))).mono_left
      (nhdsWithin_mono t₁ fun _ (hr : _ < t₁) ↦ ne_of_lt hr)
  obtain ⟨s, hs_neg, hs_Ioo⟩ :=
    ((hslope.eventually (Iio_mem_nhds hdiff_neg)).and (Ioo_mem_nhdsLT ht₁_pos)).exists
  rw [slope_def_field, hz_eq_w, sub_self, sub_zero] at hs_neg
  have hst : s - t₁ < 0 := sub_neg.mpr hs_Ioo.2
  have hs_gt : 0 < z s - w s := by
    nlinarith [mul_pos_of_neg_of_neg hs_neg hst, mul_div_cancel₀ (z s - w s) hst.ne]
  exact not_lt_of_ge (hlt_before s ⟨hs_Ioo.1.le, hs_Ioo.2⟩).le (sub_pos.mp hs_gt)

private lemma nldgl_zero_barrier_bound (α β δ : ℝ) (v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {T_f T' : ℝ} (hT' : T' ∈ Set.Icc 0 T_f)
    (hsmall : 2 * Real.sqrt (1 + β ^ 2) * ‖v₀‖ ^ 2 * nldglTimeFactor δ T_f ≤ 1 / 2)
    {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ 0) Set.univ v₀ T' v) :
    ∀ t ∈ Set.Icc 0 T', ‖v t‖ ^ 2 ≤ 2 * Real.exp (2 * (1 - δ) * t) * ‖v₀‖ ^ 2 := by
  let B : ℝ := 2 * Real.sqrt (1 + β ^ 2)
  let M₀ : ℝ → ℝ := nldglTimeFactor δ
  have hf_cont : Continuous fun η : ℝ ↦ (B + η) * (‖v₀‖ ^ 2 + η) * M₀ T_f := by fun_prop
  obtain ⟨η₀, hη₀_pos, hη₀_lt⟩ := Metric.mem_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hf_cont.continuousAt (x := 0)) (3 / 4 - B * ‖v₀‖ ^ 2 * M₀ T_f)
      (by dsimp [B, M₀]; linarith))
  intro t ht
  let rhs : ℝ → ℝ := fun η ↦ (‖v₀‖ ^ 2 + η) / (1 - (B + η) * (‖v₀‖ ^ 2 + η) * M₀ t)
  have hden0_ge : 1 / 2 ≤ 1 - B * ‖v₀‖ ^ 2 * M₀ t := by
    have hmul := mul_le_mul_of_nonneg_left (monotone_nldglTimeFactor δ (ht.2.trans hT'.2))
      (show 0 ≤ B * ‖v₀‖ ^ 2 by dsimp [B]; positivity)
    dsimp [B, M₀] at hmul ⊢; linarith
  have htend : Tendsto rhs (𝓝[>] (0 : ℝ)) (𝓝 (rhs 0)) :=
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hz_le_rhs0 : ‖v t‖ ^ 2 * Real.exp (-2 * (1 - δ) * t) ≤ rhs 0 := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hη₀_pos] with η hη
    have hdist : dist ((B + η) * (‖v₀‖ ^ 2 + η) * M₀ T_f) (B * ‖v₀‖ ^ 2 * M₀ T_f) <
        3 / 4 - B * ‖v₀‖ ^ 2 * M₀ T_f := by
      simpa using hη₀_lt (show η ∈ Metric.ball 0 η₀ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη.1]; exact hη.2)
    have hk_Tf : (B + η) * (‖v₀‖ ^ 2 + η) * M₀ T_f < 3 / 4 := by
      rw [Real.dist_eq] at hdist; linarith [(le_abs_self _).trans_lt hdist]
    have hk_nn : 0 ≤ (B + η) * (‖v₀‖ ^ 2 + η) := by dsimp [B]; have := hη.1; positivity
    exact nldgl_zero_barrier_eta α β δ v₀ v hv hη.1
      ((mul_le_mul_of_nonneg_left (monotone_nldglTimeFactor δ hT'.2) hk_nn).trans_lt hk_Tf) t ht
  have hrhs0_le : rhs 0 ≤ 2 * ‖v₀‖ ^ 2 := by
    dsimp [rhs]; simp only [add_zero]; rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg ‖v₀‖]
  have hmul := mul_le_mul_of_nonneg_right (hz_le_rhs0.trans hrhs0_le)
    (Real.exp_pos (2 * (1 - δ) * t)).le
  rw [mul_assoc, ← Real.exp_add, show -2 * (1 - δ) * t + 2 * (1 - δ) * t = 0 by ring,
    Real.exp_zero, mul_one] at hmul
  linarith

/-- **Zero-forcing finite-horizon NL-DGL existence, uniqueness, and energy bound (`δ ≤ 1`)**:
for `δ ≤ 1`, `0 < T_f`, and small initial data satisfying
`2 * Real.sqrt (1 + β ^ 2) * ‖v₀‖ ^ 2 * nldglTimeFactor δ T_f ≤ 1 / 2`, a unique local forward
NL-DGL solution `v` exists on `[0, T_f]` and satisfies
`‖v t‖ ^ 2 ≤ 2 * Real.exp (2 * (1 - δ) * t) * ‖v₀‖ ^ 2` for all `t ∈ [0, T_f]`. -/
theorem existsUnique_localForwardODESol_nldglOp_zero (α β δ : ℝ) (hδ : δ ≤ 1)
    (v₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T_f : ℝ} (hTf : 0 < T_f)
    (hsmall : 2 * Real.sqrt (1 + β ^ 2) * ‖v₀‖ ^ 2 * nldglTimeFactor δ T_f ≤ 1 / 2) :
    ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (nldglOp α β δ 0) Set.univ v₀ T_f v ∧
      (∀ t ∈ Set.Icc 0 T_f, ‖v t‖ ^ 2 ≤ 2 * Real.exp (2 * (1 - δ) * t) * ‖v₀‖ ^ 2) ∧
      ∀ y : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsLocalForwardODESol (nldglOp α β δ 0) Set.univ v₀ T_f y →
          Set.EqOn y v (Set.Icc 0 T_f) := by
  let M : ℝ := Real.sqrt 2 * Real.exp ((1 - δ) * T_f) * ‖v₀‖
  have hM_sq : M ^ 2 = 2 * Real.exp (2 * (1 - δ) * T_f) * ‖v₀‖ ^ 2 := by
    have h2 : Real.exp ((1 - δ) * T_f) ^ 2 = Real.exp (2 * (1 - δ) * T_f) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    dsimp [M]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), h2]
  have hbound : ∀ T' ∈ Set.Icc 0 T_f, ∀ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (salernoOp α β 0 1 δ 0) Set.univ v₀ T' v →
        ∀ t ∈ Set.Icc 0 T', ‖v t‖ ≤ M := by
    intro T' hT' v hv t ht
    have hv_nl : ODE.IsLocalForwardODESol (nldglOp α β δ 0) Set.univ v₀ T' v := by
      simpa only [nldglOp_def] using hv
    have hsq := nldgl_zero_barrier_bound α β δ v₀ hT' hsmall hv_nl t ht
    have hexp_le : Real.exp (2 * (1 - δ) * t) ≤ Real.exp (2 * (1 - δ) * T_f) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hT'.2) (by linarith))
    have hsq_M : ‖v t‖ ^ 2 ≤ M ^ 2 := by
      rw [hM_sq]; exact hsq.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le zero_le_two) (sq_nonneg _))
    exact (sq_le_sq₀ (norm_nonneg _) (by dsimp [M]; positivity)).mp hsq_M
  obtain ⟨v, hv, _, huniq⟩ := existsUnique_localForwardODESol_salernoOp_of_norm_bound
    α β 0 1 δ 0 v₀ hTf.le hbound
  have hv_nl : ODE.IsLocalForwardODESol (nldglOp α β δ 0) Set.univ v₀ T_f v := by
    simpa only [nldglOp_def] using hv
  refine ⟨v, hv_nl, nldgl_zero_barrier_bound α β δ v₀ ⟨hTf.le, le_rfl⟩ hsmall hv_nl,
    fun y hy ↦ huniq y (by simpa only [nldglOp_def] using hy)⟩

private lemma nldglR2_mul_add_sqrt_eq (β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) :
    nldglR2 β δ g * ((δ - 1) + Real.sqrt (nldglDisc β δ g)) =
      2 * (‖g‖ ^ 2 / (δ - 1)) := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hB : 2 * Real.sqrt (1 + β ^ 2) ≠ 0 := by positivity
  rw [nldglR2_def, riccatiR2_def, ← nldglDisc_def]
  have hsq : Real.sqrt (nldglDisc β δ g) ^ 2 =
      (δ - 1) ^ 2 - 4 * (2 * Real.sqrt (1 + β ^ 2)) * (‖g‖ ^ 2 / (δ - 1)) := by
    rw [Real.sq_sqrt hD, nldglDisc_def, riccatiDisc_def]
  field_simp [hB, hδpos.ne'] at hsq ⊢
  linear_combination -hsq

/-- **Upper bound on $R_2(\beta, \delta, g)$**: when `1 < δ` and `0 ≤ nldglDisc β δ g`,
`nldglR2 β δ g ≤ 2 * ‖g‖ ^ 2 / (δ - 1) ^ 2`. -/
theorem nldglR2_le_two_mul_div_sq (β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) :
    nldglR2 β δ g ≤ 2 * ‖g‖ ^ 2 / (δ - 1) ^ 2 := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hmul : nldglR2 β δ g * (δ - 1) ≤ 2 * (‖g‖ ^ 2 / (δ - 1)) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (nldglR2_nonneg β hδ g)).trans_eq (nldglR2_mul_add_sqrt_eq β hδ g hD)
  rw [le_div_iff₀ (sq_pos_of_pos hδpos)]
  calc nldglR2 β δ g * (δ - 1) ^ 2 = (nldglR2 β δ g * (δ - 1)) * (δ - 1) := by ring
    _ ≤ (2 * (‖g‖ ^ 2 / (δ - 1))) * (δ - 1) := mul_le_mul_of_nonneg_right hmul hδpos.le
    _ = 2 * ‖g‖ ^ 2 := by field_simp [hδpos.ne']

/-- **Lower bound on $R_2(\beta, \delta, g)$**: when `1 < δ` and `0 ≤ nldglDisc β δ g`,
`ldglAbsorbRadius δ g ^ 2 ≤ nldglR2 β δ g`. -/
theorem ldglAbsorbRadius_sq_le_nldglR2 (β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) :
    ldglAbsorbRadius δ g ^ 2 ≤ nldglR2 β δ g := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hD_le : nldglDisc β δ g ≤ (δ - 1) ^ 2 := by
    rw [nldglDisc_def, riccatiDisc_def]
    linarith [show 0 ≤ 4 * (2 * Real.sqrt (1 + β ^ 2)) * (‖g‖ ^ 2 / (δ - 1)) by positivity]
  have hsqrt := (Real.sqrt_le_sqrt hD_le).trans_eq (Real.sqrt_sq hδpos.le)
  have hmul : 2 * (‖g‖ ^ 2 / (δ - 1)) ≤ nldglR2 β δ g * (2 * (δ - 1)) :=
    (nldglR2_mul_add_sqrt_eq β hδ g hD).symm.trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (nldglR2_nonneg β hδ g))
  rw [ldglAbsorbRadius_def, div_pow, div_le_iff₀ (sq_pos_of_pos hδpos)]
  have h1 := mul_le_mul_of_nonneg_right hmul hδpos.le
  rw [show 2 * (‖g‖ ^ 2 / (δ - 1)) * (δ - 1) = 2 * ‖g‖ ^ 2 by field_simp [hδpos.ne']] at h1
  linarith

/-- **Radius comparison between L-DGL and NL-DGL**: when `1 < δ` and `0 ≤ nldglDisc β δ g`,
`‖g‖ / (δ - 1) ≤ Real.sqrt (nldglR2 β δ g)`. -/
theorem ldglAbsorbRadius_le_sqrt_nldglR2 (β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) :
    ldglAbsorbRadius δ g ≤ Real.sqrt (nldglR2 β δ g) :=
  Real.le_sqrt_of_sq_le (ldglAbsorbRadius_sq_le_nldglR2 β hδ g hD)

end GeneralBounds

/-! ### 3. Repaired Closeness Theorems and $\ell^\infty$ / Pointwise Corollaries -/

section ClosenessTheorems

private lemma nldglDisc_zero_pos (β : ℝ) {δ : ℝ} (hδ : 1 < δ) :
    0 < nldglDisc β δ (0 : lp (fun _ : ℤ ↦ ℂ) 2) := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  rw [nldglDisc_pos_iff β hδ 0, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity

private lemma nldglR2_zero_eq_zero (β : ℝ) {δ : ℝ} (hδ : 1 < δ) :
    nldglR2 β δ (0 : lp (fun _ : ℤ ↦ ℂ) 2) = 0 := by
  rw [nldglR2_def, riccatiR2_def, norm_zero, zero_pow two_ne_zero, zero_div,
    riccatiDisc_zero_right, Real.sqrt_sq (sub_pos.mpr hδ).le, sub_self, zero_div]

/-- **Sharper `√(1 + β²)` Case (a) closeness (`1 < δ`, `g = 0`)**: uniform-in-time
`O(ε^3)` estimate between `ldglSemigroup α β δ 0` and `nldglSemigroup α β δ 0` under the
smallness guard `(C_v0 * ε) ^ 2 ≤ nldglR1 β δ 0`. -/
theorem ldgl_sub_nldgl_closeness_zero_sqrt_of_one_lt (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    {ε C₀ C_u0 C_v0 : ℝ} (hε : 0 ≤ ε) (hC0 : 0 ≤ C₀) (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0)
    (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hdiff : ‖u₀ - v₀‖ ≤ C₀ * ε ^ 3) (hu₀ : ‖u₀‖ ≤ C_u0 * ε) (hv₀ : ‖v₀‖ ≤ C_v0 * ε)
    (hR1 : (C_v0 * ε) ^ 2 ≤ nldglR1 β δ 0) :
    ∀ t ≥ (0 : ℝ),
      ‖ldglSemigroup α β δ 0 t u₀ - nldglSemigroup α β δ 0 t v₀‖ ≤
        (C₀ + (Real.sqrt (1 + β ^ 2) / (δ - 1)) * (C_u0 ^ 3 + C_v0 ^ 3)) * ε ^ 3 := by
  intro t ht
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hD : 0 < nldglDisc β δ 0 := nldglDisc_zero_pos β hδ
  have hv₀_sq : ‖v₀‖ ^ 2 ≤ nldglR1 β δ 0 := (pow_le_pow_left₀ (norm_nonneg _) hv₀ 2).trans hR1
  have hu_sol := (isGlobalForwardODESol_ldglSemigroup α β δ 0 u₀).restrict_Icc ht
  have hv_sol := (isGlobalForwardODESol_nldglSemigroup α β hδ 0 v₀ hD.le hv₀_sq).restrict_Icc ht
  have hRu : ∀ s ∈ Set.Icc 0 t, ‖ldglSemigroup α β δ 0 s u₀‖ ≤ C_u0 * ε := fun s hs ↦
    (norm_ldglSemigroup_zero_le α β δ u₀ hs.1).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1))).trans hu₀)
  have hRv : ∀ s ∈ Set.Icc 0 t, ‖nldglSemigroup α β δ 0 s v₀‖ ≤ C_v0 * ε := fun s hs ↦ by
    have hsq := norm_sq_nldglSemigroup_le_max_R2 α β hδ 0 v₀ hD.le hv₀_sq hs.1
    rw [nldglR2_zero_eq_zero β hδ, max_eq_left (sq_nonneg _)] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCv0.le hε)).mp
      (hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hv₀ 2))
  have hgr := norm_ldgl_sub_nldgl_le α β hδ.ne' 0 u₀ v₀ hu_sol hv_sol hRu hRv t ⟨ht, le_rfl⟩
  have hexp_le : Real.exp (-(δ - 1) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (show -(δ - 1) ≤ 0 by linarith) ht)
  have hterm1 : ‖u₀ - v₀‖ * Real.exp (-(δ - 1) * t) ≤ C₀ * ε ^ 3 :=
    (mul_le_mul hdiff hexp_le (Real.exp_pos _).le (mul_nonneg hC0 (pow_nonneg hε 3))).trans_eq
      (mul_one _)
  have hterm2 : (Real.sqrt (1 + β ^ 2) * ((C_u0 * ε) ^ 3 + (C_v0 * ε) ^ 3) / (δ - 1)) *
      (1 - Real.exp (-(δ - 1) * t)) ≤
      (Real.sqrt (1 + β ^ 2) / (δ - 1)) * (C_u0 ^ 3 + C_v0 ^ 3) * ε ^ 3 := by
    have h1 : 0 ≤ C_u0 * ε := mul_nonneg hCu0.le hε
    have h2 : 0 ≤ C_v0 * ε := mul_nonneg hCv0.le hε
    have h1e : 1 - Real.exp (-(δ - 1) * t) ≤ 1 := by linarith [Real.exp_pos (-(δ - 1) * t)]
    exact (mul_le_of_le_one_right (show 0 ≤ Real.sqrt (1 + β ^ 2) *
      ((C_u0 * ε) ^ 3 + (C_v0 * ε) ^ 3) / (δ - 1) by positivity) h1e).trans_eq (by ring)
  linarith

/-- **Repaired Case (a) closeness (`1 < δ`, `g = 0`, `(1 + |β|)` constant)**: uniform-in-time
`O(ε^3)` closeness between L-DGL and NL-DGL when `g = 0` and `(C_v0 * ε) ^ 2 ≤ nldglR1 β δ 0`. -/
theorem ldgl_sub_nldgl_closeness_zero_of_one_lt (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    {ε C₀ C_u0 C_v0 : ℝ} (hε : 0 ≤ ε) (hC0 : 0 ≤ C₀) (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0)
    (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hdiff : ‖u₀ - v₀‖ ≤ C₀ * ε ^ 3) (hu₀ : ‖u₀‖ ≤ C_u0 * ε) (hv₀ : ‖v₀‖ ≤ C_v0 * ε)
    (hR1 : (C_v0 * ε) ^ 2 ≤ nldglR1 β δ 0) :
    ∀ t ≥ (0 : ℝ),
      ‖ldglSemigroup α β δ 0 t u₀ - nldglSemigroup α β δ 0 t v₀‖ ≤
        (C₀ + ((1 + |β|) / (δ - 1)) * (C_u0 ^ 3 + C_v0 ^ 3)) * ε ^ 3 := fun t ht ↦ by
  have h := ldgl_sub_nldgl_closeness_zero_sqrt_of_one_lt α β hδ hε hC0 hCu0 hCv0 u₀ v₀ hdiff
    hu₀ hv₀ hR1 t ht
  have hdiv : Real.sqrt (1 + β ^ 2) / (δ - 1) ≤ (1 + |β|) / (δ - 1) :=
    div_le_div_of_nonneg_right (sqrt_one_add_sq_le β) (sub_pos.mpr hδ).le
  have hsum : 0 ≤ C_u0 ^ 3 + C_v0 ^ 3 := by positivity
  have hpow : 0 ≤ ε ^ 3 := pow_nonneg hε 3
  nlinarith [mul_le_mul_of_nonneg_right hdiv hsum]

/-- **Zero-forcing asymptotic convergence (`1 < δ`, `g = 0`)**: when `1 < δ` and
`‖v₀‖ ^ 2 ≤ nldglR1 β δ 0`, both trajectories converge to `0` so
`‖ldglSemigroup α β δ 0 t u₀ - nldglSemigroup α β δ 0 t v₀‖ → 0` as `t → ∞`. -/
theorem tendsto_ldgl_sub_nldgl_zero_of_one_lt (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2) (hv₀ : ‖v₀‖ ^ 2 ≤ nldglR1 β δ 0) :
    Filter.Tendsto (fun t : ℝ ↦ ‖ldglSemigroup α β δ 0 t u₀ - nldglSemigroup α β δ 0 t v₀‖)
      Filter.atTop (𝓝 0) := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hD : 0 < nldglDisc β δ 0 := nldglDisc_zero_pos β hδ
  have hu_tend : Filter.Tendsto (fun t : ℝ ↦ ‖ldglSemigroup α β δ 0 t u₀‖) Filter.atTop (𝓝 0) :=
    squeeze_zero' (g := fun t : ℝ ↦ ‖u₀‖ * Real.exp (-(δ - 1) * t))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
        simpa [show (1 - δ) * t = -(δ - 1) * t by ring] using
          norm_ldglSemigroup_zero_le α β δ u₀ ht)
      (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hδpos ‖u₀‖)
  have hv_tend_of_lt : ∀ w₀ : lp (fun _ : ℤ ↦ ℂ) 2, ‖w₀‖ ^ 2 < nldglR1 β δ 0 →
      Filter.Tendsto (fun t : ℝ ↦ ‖nldglSemigroup α β δ 0 t w₀‖) Filter.atTop (𝓝 0) := by
    intro w₀ hw₀
    refine Metric.tendsto_atTop.mpr fun ξ hξ ↦ ⟨riccatiAbsorbTime (δ - 1)
      (2 * Real.sqrt (1 + β ^ 2)) (‖(0 : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 / (δ - 1))
      (‖w₀‖ ^ 2) ((ξ / 2) ^ 2), fun t ht ↦ ?_⟩
    have hmap := nldglSemigroup_mapsTo_closedBall_of_absorbing_time α β hδ 0 hD hw₀
      (by positivity) (by rw [nldglR2_zero_eq_zero β hδ]; positivity) ht
      (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
    rw [Metric.mem_closedBall, dist_zero_right] at hmap
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; linarith
  have hv_tend : Filter.Tendsto (fun t : ℝ ↦ ‖nldglSemigroup α β δ 0 t v₀‖) Filter.atTop (𝓝 0) := by
    rcases hv₀.lt_or_eq with hv₀_lt | hv₀_eq
    · exact hv_tend_of_lt v₀ hv₀_lt
    · have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hv₀_eq; exact (nldglR1_pos β hδ 0).ne hv₀_eq
      have hc_pos := mul_pos two_pos (lpTwo_tsum_diff_norm_sq_pos hv₀_ne)
      have hsol := isGlobalForwardODESol_nldglSemigroup α β hδ 0 v₀ hD.le hv₀
      let d₀ : ℝ := -2 * (δ - 1) * ‖v₀‖ ^ 2 - 2 * ∑' n : ℤ, ‖v₀ (n + 1) - v₀ n‖ ^ 2 -
        ∑' n : ℤ, ((((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖v₀ n‖ ^ 2 : ℂ) * (v₀ (n + 1) + v₀ (n - 1)))) * starRingEnd ℂ (v₀ n)).re +
        2 * ⟪(0 : lp (fun _ : ℤ ↦ ℂ) 2), v₀⟫_ℝ
      have hd₀ :
          HasDerivWithinAt (fun s ↦ ‖nldglSemigroup α β δ 0 s v₀‖ ^ 2) d₀ (Set.Icc 0 1) 0 := by
        have hd := hasDerivWithinAt_norm_sq_nldglOp α β δ 0 v₀ (hsol.restrict_Icc zero_le_one)
          ⟨le_rfl, zero_le_one⟩
        rwa [nldglSemigroup_zero] at hd
      have hd₀_neg : d₀ < 0 := by
        have hnl := neg_tsum_nonlocal_cubic_le β v₀
        have hroot := riccati_poly_eq_zero_R1 (A := δ - 1) (B := 2 * Real.sqrt (1 + β ^ 2))
          (C := ‖(0 : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 / (δ - 1)) (by positivity)
          (by simpa [nldglDisc_def] using hD.le)
        rw [← nldglR1_def] at hroot
        simp only [norm_zero, zero_pow two_ne_zero, zero_div, sub_zero] at hroot
        have h0 : ⟪(0 : lp (fun _ : ℤ ↦ ℂ) 2), v₀⟫_ℝ = 0 := inner_zero_left _
        have hR1_pos := mul_nonneg hδpos.le (nldglR1_pos β hδ 0).le
        dsimp [d₀]; rw [hv₀_eq] at hnl ⊢; linarith
      have hmem : Set.Icc (0 : ℝ) 1 \ {0} ∈ 𝓝[>] (0 : ℝ) :=
        mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun s hs ↦ ⟨⟨hs.1.le, hs.2⟩, hs.1.ne'⟩
      obtain ⟨t₁, ht₁_neg, ht₁_Ioc⟩ :=
        (((hasDerivWithinAt_iff_tendsto_slope.mp hd₀).mono_left
          (nhdsWithin_le_of_mem hmem)).eventually (Iio_mem_nhds hd₀_neg) |>.and
            (Ioc_mem_nhdsGT zero_lt_one)).exists
      rw [slope_def_field, nldglSemigroup_zero, sub_zero, hv₀_eq] at ht₁_neg
      have ht₁_lt : ‖nldglSemigroup α β δ 0 t₁ v₀‖ ^ 2 < nldglR1 β δ 0 := by
        have ht₁_pos := ht₁_Ioc.1
        nlinarith [mul_neg_of_neg_of_pos ht₁_neg ht₁_pos,
          div_mul_cancel₀ (‖nldglSemigroup α β δ 0 t₁ v₀‖ ^ 2 - nldglR1 β δ 0) ht₁_pos.ne']
      refine ((hv_tend_of_lt _ ht₁_lt).comp
        (tendsto_atTop_add_const_right Filter.atTop (-t₁) tendsto_id)).congr' ?_
      filter_upwards [eventually_ge_atTop t₁] with t ht
      have hadd := nldglSemigroup_add_of_exists α β δ 0 v₀ ⟨_, hsol⟩ (sub_nonneg.mpr ht)
        ht₁_Ioc.1.le
      rw [sub_add_cancel] at hadd
      simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg, hadd]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ norm_sub_le _ _)
    (by simpa using hu_tend.add hv_tend)

/-- **Asymptotic `limsup` bound for Case (a) (`1 < δ`, `g = 0`)**: under the
smallness guard `(C_v0 * ε) ^ 2 ≤ nldglR1 β δ 0`, the `limsup` is `0` and in particular at most
`(((1 + |β|) / (δ - 1)) * (C_u0 ^ 3 + C_v0 ^ 3)) * ε ^ 3`. -/
theorem limsup_ldgl_sub_nldgl_of_one_lt (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    {ε C_u0 C_v0 : ℝ} (hε : 0 ≤ ε) (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0)
    (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2) (hv₀ : ‖v₀‖ ≤ C_v0 * ε)
    (hR1 : (C_v0 * ε) ^ 2 ≤ nldglR1 β δ 0) :
    Filter.limsup (fun t : ℝ ↦ ‖ldglSemigroup α β δ 0 t u₀ - nldglSemigroup α β δ 0 t v₀‖)
        Filter.atTop ≤
      (((1 + |β|) / (δ - 1)) * (C_u0 ^ 3 + C_v0 ^ 3)) * ε ^ 3 := by
  have hv₀_sq : ‖v₀‖ ^ 2 ≤ nldglR1 β δ 0 := (pow_le_pow_left₀ (norm_nonneg _) hv₀ 2).trans hR1
  rw [(tendsto_ldgl_sub_nldgl_zero_of_one_lt α β hδ u₀ v₀ hv₀_sq).limsup_eq]
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ; positivity

private lemma ldgl_sub_nldgl_forcing_rhs_le (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g)
    {ε C_u0 C_v0 C_g : ℝ} (hε : 0 ≤ ε) (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0) (hCg : 0 ≤ C_g)
    (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2) (hu₀ : ‖u₀‖ ≤ C_u0 * ε) (hv₀ : ‖v₀‖ ≤ C_v0 * ε)
    (hg : ‖g‖ ≤ C_g * ε) (hR1 : (C_v0 * ε) ^ 2 ≤ nldglR1 β δ g) :
    let R_u_c : ℝ := max C_u0 (C_g / (δ - 1))
    let R_v_c : ℝ := max C_v0 (Real.sqrt 2 * C_g / (δ - 1))
    ∀ t ≥ (0 : ℝ),
      ‖ldglSemigroup α β δ g t u₀ - nldglSemigroup α β δ g t v₀‖ ≤
        ‖u₀ - v₀‖ * Real.exp (-(δ - 1) * t) +
          (Real.sqrt (1 + β ^ 2) * ((R_u_c * ε) ^ 3 + (R_v_c * ε) ^ 3) / (δ - 1)) *
            (1 - Real.exp (-(δ - 1) * t)) := by
  intro R_u_c R_v_c t ht
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hv₀_sq : ‖v₀‖ ^ 2 ≤ nldglR1 β δ g := (pow_le_pow_left₀ (norm_nonneg _) hv₀ 2).trans hR1
  have hu_sol := (isGlobalForwardODESol_ldglSemigroup α β δ g u₀).restrict_Icc ht
  have hv_sol := (isGlobalForwardODESol_nldglSemigroup α β hδ g v₀ hD hv₀_sq).restrict_Icc ht
  have hRuc_pos : 0 ≤ R_u_c := le_trans hCu0.le (le_max_left _ _)
  have hRvc_pos : 0 ≤ R_v_c := le_trans hCv0.le (le_max_left _ _)
  have hRu : ∀ s ∈ Set.Icc 0 t, ‖ldglSemigroup α β δ g s u₀‖ ≤ R_u_c * ε := fun s hs ↦ by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (hu₀.trans (mul_le_mul_of_nonneg_right (le_max_left C_u0 (C_g / (δ - 1))) hε)) 2
    have h2 : ‖g‖ ^ 2 / (δ - 1) ^ 2 ≤ (R_u_c * ε) ^ 2 := by
      have hg_div : ‖g‖ / (δ - 1) ≤ R_u_c * ε := calc
        ‖g‖ / (δ - 1) ≤ (C_g * ε) / (δ - 1) := div_le_div_of_nonneg_right hg hδpos.le
        _ = (C_g / (δ - 1)) * ε := by ring
        _ ≤ R_u_c * ε := mul_le_mul_of_nonneg_right (le_max_right C_u0 (C_g / (δ - 1))) hε
      simpa only [div_pow] using pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hδpos.le) hg_div 2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hRuc_pos hε)).mp
      ((norm_sq_ldglSemigroup_le_max α β hδ g u₀ hs.1).trans (max_le h1 h2))
  have hRv : ∀ s ∈ Set.Icc 0 t, ‖nldglSemigroup α β δ g s v₀‖ ≤ R_v_c * ε := fun s hs ↦ by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (hv₀.trans (mul_le_mul_of_nonneg_right (le_max_left C_v0 (Real.sqrt 2 * C_g / (δ - 1))) hε))
      2
    have h2 : nldglR2 β δ g ≤ (R_v_c * ε) ^ 2 := by
      have hsq2 : (Real.sqrt 2 * C_g / (δ - 1) * ε) ^ 2 = 2 * (C_g * ε) ^ 2 / (δ - 1) ^ 2 := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      have hstep : 2 * ‖g‖ ^ 2 / (δ - 1) ^ 2 ≤ (Real.sqrt 2 * C_g / (δ - 1) * ε) ^ 2 := by
        rw [hsq2]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2) zero_le_two)
          (by positivity)
      exact ((nldglR2_le_two_mul_div_sq β hδ g hD).trans hstep).trans
        (pow_le_pow_left₀ (mul_nonneg (div_nonneg (by positivity) hδpos.le) hε)
          (mul_le_mul_of_nonneg_right (le_max_right C_v0 (Real.sqrt 2 * C_g / (δ - 1))) hε) 2)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hRvc_pos hε)).mp
      ((norm_sq_nldglSemigroup_le_max_R2 α β hδ g v₀ hD hv₀_sq hs.1).trans (max_le h1 h2))
  exact norm_ldgl_sub_nldgl_le α β hδ.ne' g u₀ v₀ hu_sol hv_sol hRu hRv t ⟨ht, le_rfl⟩

/-- **Repaired Case (a) closeness with $\mathcal{O}(\epsilon)$-scaled forcing (`1 < δ`)**:
if `‖g‖ ≤ C_g * ε`, `0 ≤ nldglDisc β δ g`, and `(C_v0 * ε) ^ 2 ≤ nldglR1 β δ g`, then for all
`t ≥ 0` the $\ell^2$ difference is uniformly bounded by `C * ε ^ 3` with `C` depending only on
`(C₀, C_u0, C_v0, C_g, β, δ)`. -/
theorem ldgl_sub_nldgl_closeness_forcing_of_one_lt (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g)
    {ε C₀ C_u0 C_v0 C_g : ℝ} (hε : 0 ≤ ε) (hC0 : 0 ≤ C₀) (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0)
    (hCg : 0 ≤ C_g) (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hdiff : ‖u₀ - v₀‖ ≤ C₀ * ε ^ 3) (hu₀ : ‖u₀‖ ≤ C_u0 * ε) (hv₀ : ‖v₀‖ ≤ C_v0 * ε)
    (hg : ‖g‖ ≤ C_g * ε) (hR1 : (C_v0 * ε) ^ 2 ≤ nldglR1 β δ g) :
    let R_u_c : ℝ := max C_u0 (C_g / (δ - 1))
    let R_v_c : ℝ := max C_v0 (Real.sqrt 2 * C_g / (δ - 1))
    ∀ t ≥ (0 : ℝ),
      ‖ldglSemigroup α β δ g t u₀ - nldglSemigroup α β δ g t v₀‖ ≤
        (C₀ + (Real.sqrt (1 + β ^ 2) / (δ - 1)) * (R_u_c ^ 3 + R_v_c ^ 3)) * ε ^ 3 := by
  intro R_u_c R_v_c t ht
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hgr := ldgl_sub_nldgl_forcing_rhs_le α β hδ g hD hε hCu0 hCv0 hCg u₀ v₀ hu₀ hv₀ hg hR1 t ht
  have hexp_le : Real.exp (-(δ - 1) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have hterm1 : ‖u₀ - v₀‖ * Real.exp (-(δ - 1) * t) ≤ C₀ * ε ^ 3 :=
    (mul_le_mul hdiff hexp_le (Real.exp_pos _).le (mul_nonneg hC0 (pow_nonneg hε 3))).trans_eq
      (mul_one _)
  have hterm2 : (Real.sqrt (1 + β ^ 2) * ((R_u_c * ε) ^ 3 + (R_v_c * ε) ^ 3) / (δ - 1)) *
      (1 - Real.exp (-(δ - 1) * t)) ≤
      (Real.sqrt (1 + β ^ 2) / (δ - 1)) * (R_u_c ^ 3 + R_v_c ^ 3) * ε ^ 3 :=
    (mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-(δ - 1) * t)])).trans_eq
      (by ring)
  linarith

/-- **Asymptotic `limsup` closeness with $\mathcal{O}(\epsilon)$-scaled forcing (`1 < δ`)**:
under the hypotheses of `DiscreteGL.ldgl_sub_nldgl_closeness_forcing_of_one_lt`, the `limsup` of
`‖ldglSemigroup α β δ g t u₀ - nldglSemigroup α β δ g t v₀‖` drops the `C₀` transient term. -/
theorem limsup_ldgl_sub_nldgl_forcing_of_one_lt (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g)
    {ε C_u0 C_v0 C_g : ℝ} (hε : 0 ≤ ε) (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0) (hCg : 0 ≤ C_g)
    (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hu₀ : ‖u₀‖ ≤ C_u0 * ε) (hv₀ : ‖v₀‖ ≤ C_v0 * ε)
    (hg : ‖g‖ ≤ C_g * ε) (hR1 : (C_v0 * ε) ^ 2 ≤ nldglR1 β δ g) :
    let R_u_c : ℝ := max C_u0 (C_g / (δ - 1))
    let R_v_c : ℝ := max C_v0 (Real.sqrt 2 * C_g / (δ - 1))
    Filter.limsup (fun t : ℝ ↦ ‖ldglSemigroup α β δ g t u₀ - nldglSemigroup α β δ g t v₀‖)
        Filter.atTop ≤
      (Real.sqrt (1 + β ^ 2) / (δ - 1)) * (R_u_c ^ 3 + R_v_c ^ 3) * ε ^ 3 := by
  intro R_u_c R_v_c
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  let c : ℝ := Real.sqrt (1 + β ^ 2) * ((R_u_c * ε) ^ 3 + (R_v_c * ε) ^ 3) / (δ - 1)
  let rhs : ℝ → ℝ := fun t ↦
    ‖u₀ - v₀‖ * Real.exp (-(δ - 1) * t) + c * (1 - Real.exp (-(δ - 1) * t))
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(δ - 1) * t)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδpos))
  have htend : Filter.Tendsto rhs Filter.atTop
      (𝓝 ((Real.sqrt (1 + β ^ 2) / (δ - 1)) * (R_u_c ^ 3 + R_v_c ^ 3) * ε ^ 3)) := by
    have ht0 : Filter.Tendsto rhs Filter.atTop (𝓝 (‖u₀ - v₀‖ * 0 + c * (1 - 0))) :=
      ((tendsto_const_nhds (x := ‖u₀ - v₀‖)).mul hexp).add
        ((tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp))
    rwa [show ‖u₀ - v₀‖ * 0 + c * (1 - 0) =
      (Real.sqrt (1 + β ^ 2) / (δ - 1)) * (R_u_c ^ 3 + R_v_c ^ 3) * ε ^ 3 by dsimp [c]; ring] at ht0
  have hls : Filter.limsup (fun t : ℝ ↦ ‖ldglSemigroup α β δ g t u₀ - nldglSemigroup α β δ g t v₀‖)
      Filter.atTop ≤ Filter.limsup rhs Filter.atTop :=
    Filter.limsup_le_limsup
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono
        (ldgl_sub_nldgl_forcing_rhs_le α β hδ g hD hε hCu0 hCv0 hCg u₀ v₀ hu₀ hv₀ hg hR1))
      (isCoboundedUnder_le_of_eventually_le (l := Filter.atTop) (x := (0 : ℝ))
        (Eventually.of_forall fun _ ↦ norm_nonneg _))
      htend.isBoundedUnder_le
  exact hls.trans_eq htend.limsup_eq

/-- Explicit closeness constant `C₂(C₀, C_u0, C_v0, β, δ, T_f)` for Case (b) (`δ ≤ 1`,
`g = 0`) on `[0, T_f]`. -/
def closenessConstLeOne (C₀ C_u0 C_v0 β δ T_f : ℝ) : ℝ :=
  if δ = 1 then
    C₀ + Real.sqrt (1 + β ^ 2) * (C_u0 ^ 3 + 2 * Real.sqrt 2 * C_v0 ^ 3) * T_f
  else
    C₀ * Real.exp ((1 - δ) * T_f) +
      (Real.sqrt (1 + β ^ 2) * (C_u0 ^ 3 + 2 * Real.sqrt 2 * C_v0 ^ 3) *
        Real.exp (3 * (1 - δ) * T_f) / (1 - δ)) * (Real.exp ((1 - δ) * T_f) - 1)

/-- Definitional formula for `DiscreteGL.closenessConstLeOne`. -/
theorem closenessConstLeOne_def (C₀ C_u0 C_v0 β δ T_f : ℝ) :
    closenessConstLeOne C₀ C_u0 C_v0 β δ T_f =
      if δ = 1 then
        C₀ + Real.sqrt (1 + β ^ 2) * (C_u0 ^ 3 + 2 * Real.sqrt 2 * C_v0 ^ 3) * T_f
      else
        C₀ * Real.exp ((1 - δ) * T_f) +
          (Real.sqrt (1 + β ^ 2) * (C_u0 ^ 3 + 2 * Real.sqrt 2 * C_v0 ^ 3) *
            Real.exp (3 * (1 - δ) * T_f) / (1 - δ)) * (Real.exp ((1 - δ) * T_f) - 1) :=
  rfl

/-- Nonnegativity of `DiscreteGL.closenessConstLeOne` for `δ ≤ 1`, `0 ≤ T_f`, `0 ≤ C₀`, `0 ≤ C_u0`,
`0 ≤ C_v0`. -/
theorem closenessConstLeOne_nonneg {C₀ C_u0 C_v0 β δ T_f : ℝ} (hδ : δ ≤ 1) (hTf : 0 ≤ T_f)
    (hC0 : 0 ≤ C₀) (hCu0 : 0 ≤ C_u0) (hCv0 : 0 ≤ C_v0) :
    0 ≤ closenessConstLeOne C₀ C_u0 C_v0 β δ T_f := by
  rw [closenessConstLeOne_def]
  split_ifs with h
  · positivity
  · have h1δ : 0 < 1 - δ := sub_pos.mpr (lt_of_le_of_ne hδ h)
    have hsub : 0 ≤ Real.exp ((1 - δ) * T_f) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg h1δ.le hTf))
    positivity

/-- **Repaired Case (b) closeness on `[0, T_f]` (`δ ≤ 1`, `g = 0`)**: under the explicit smallness
threshold `2 * √(1 + β²) * (C_v0 * ε)² * nldglTimeFactor δ T_f ≤ 1 / 2`, a unique NL-DGL
solution `v` exists on `[0, T_f]` and satisfies
`‖ldglSemigroup α β δ 0 t u₀ - v t‖ ≤ closenessConstLeOne C₀ C_u0 C_v0 β δ T_f * ε ^ 3`
for all `t ∈ [0, T_f]`. -/
theorem ldgl_sub_nldgl_closeness_of_le_one (α β : ℝ) {δ : ℝ} (hδ : δ ≤ 1)
    {T_f : ℝ} (hTf : 0 < T_f) {ε C₀ C_u0 C_v0 : ℝ} (hε : 0 ≤ ε) (hC0 : 0 ≤ C₀)
    (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0) (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hdiff : ‖u₀ - v₀‖ ≤ C₀ * ε ^ 3) (hu₀ : ‖u₀‖ ≤ C_u0 * ε) (hv₀ : ‖v₀‖ ≤ C_v0 * ε)
    (hsmall : 2 * Real.sqrt (1 + β ^ 2) * (C_v0 * ε) ^ 2 * nldglTimeFactor δ T_f ≤ 1 / 2) :
    ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (nldglOp α β δ 0) Set.univ v₀ T_f v ∧
      ∀ t ∈ Set.Icc 0 T_f,
        ‖ldglSemigroup α β δ 0 t u₀ - v t‖ ≤
          closenessConstLeOne C₀ C_u0 C_v0 β δ T_f * ε ^ 3 := by
  have hv₀_sq : ‖v₀‖ ^ 2 ≤ (C_v0 * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv₀ 2
  have hfac : 0 ≤ 2 * Real.sqrt (1 + β ^ 2) * nldglTimeFactor δ T_f :=
    mul_nonneg (by positivity) (nldglTimeFactor_nonneg δ hTf.le)
  have hsmall_v₀ : 2 * Real.sqrt (1 + β ^ 2) * ‖v₀‖ ^ 2 * nldglTimeFactor δ T_f ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hv₀_sq hfac]
  obtain ⟨v, hv_sol, hv_bound, _⟩ :=
    existsUnique_localForwardODESol_nldglOp_zero α β δ hδ v₀ hTf hsmall_v₀
  refine ⟨v, hv_sol, fun t ht ↦ ?_⟩
  have hu_sol := (isGlobalForwardODESol_ldglSemigroup α β δ 0 u₀).restrict_Icc hTf.le
  let R_u : ℝ := C_u0 * Real.exp ((1 - δ) * T_f) * ε
  let R_v : ℝ := Real.sqrt 2 * C_v0 * Real.exp ((1 - δ) * T_f) * ε
  have hRu : ∀ s ∈ Set.Icc 0 T_f, ‖ldglSemigroup α β δ 0 s u₀‖ ≤ R_u := fun s hs ↦
    (norm_ldglSemigroup_zero_le α β δ u₀ hs.1).trans
      ((mul_le_mul hu₀ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hδ)))
        (Real.exp_pos _).le (mul_nonneg hCu0.le hε)).trans_eq (by dsimp [R_u]; ring))
  have hRv : ∀ s ∈ Set.Icc 0 T_f, ‖v s‖ ≤ R_v := fun s hs ↦ by
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ 2 * (1 - δ) by linarith))
    have hsq_R : R_v ^ 2 = 2 * Real.exp (2 * (1 - δ) * T_f) * (C_v0 * ε) ^ 2 := by
      have h2 : Real.exp ((1 - δ) * T_f) ^ 2 = Real.exp (2 * (1 - δ) * T_f) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
      dsimp [R_v]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h2]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (by dsimp [R_v]; positivity)).mp
      (((hv_bound s hs).trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp zero_le_two) hv₀_sq
        (sq_nonneg _) (by positivity))).trans_eq hsq_R.symm)
  have hcub_eq : R_u ^ 3 + R_v ^ 3 =
      (C_u0 ^ 3 + 2 * Real.sqrt 2 * C_v0 ^ 3) * Real.exp (3 * (1 - δ) * T_f) * ε ^ 3 := by
    have hsqrt_cub : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, pow_two, Real.mul_self_sqrt (by norm_num)]
    have hexp_cub : Real.exp ((1 - δ) * T_f) ^ 3 = Real.exp (3 * (1 - δ) * T_f) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    simp only [R_u, R_v, mul_pow, hsqrt_cub, hexp_cub]; ring
  by_cases h1 : δ = 1
  · subst h1
    have hgr := norm_ldgl_sub_nldgl_le_one α β 0 u₀ v₀ hu_sol hv_sol hRu hRv t ht
    have hcub1 : R_u ^ 3 + R_v ^ 3 = (C_u0 ^ 3 + 2 * Real.sqrt 2 * C_v0 ^ 3) * ε ^ 3 := by
      simpa using hcub_eq
    have hmul_t := mul_le_mul_of_nonneg_left ht.2
      (show 0 ≤ Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3) by positivity)
    simp only [closenessConstLeOne_def, ↓reduceIte]
    calc ‖ldglSemigroup α β 1 0 t u₀ - v t‖
        ≤ ‖u₀ - v₀‖ + Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3) * t := hgr
      _ ≤ C₀ * ε ^ 3 + Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3) * T_f := add_le_add hdiff hmul_t
      _ = _ := by rw [hcub1]; ring
  · have hgr := norm_ldgl_sub_nldgl_le α β h1 0 u₀ v₀ hu_sol hv_sol hRu hRv t ht
    have h1δ : 0 < 1 - δ := sub_pos.mpr (lt_of_le_of_ne hδ h1)
    have hexp_t : Real.exp (-(δ - 1) * t) = Real.exp ((1 - δ) * t) := by congr 1; ring
    have hexp_Tf : Real.exp ((1 - δ) * t) ≤ Real.exp ((1 - δ) * T_f) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 h1δ.le)
    have hterm1 : ‖u₀ - v₀‖ * Real.exp (-(δ - 1) * t) ≤
        C₀ * Real.exp ((1 - δ) * T_f) * ε ^ 3 := by
      rw [hexp_t]
      exact (mul_le_mul hdiff hexp_Tf (Real.exp_pos _).le
        (mul_nonneg hC0 (pow_nonneg hε 3))).trans_eq (by ring)
    have hfrac : (1 - Real.exp (-(δ - 1) * t)) / (δ - 1) =
        (Real.exp ((1 - δ) * t) - 1) / (1 - δ) := by
      rw [hexp_t]; field_simp [sub_ne_zero.mpr h1, h1δ.ne']; ring
    have hterm2 : (Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3) / (δ - 1)) *
          (1 - Real.exp (-(δ - 1) * t)) ≤
        (Real.sqrt (1 + β ^ 2) * (C_u0 ^ 3 + 2 * Real.sqrt 2 * C_v0 ^ 3) *
          Real.exp (3 * (1 - δ) * T_f) / (1 - δ)) * (Real.exp ((1 - δ) * T_f) - 1) * ε ^ 3 := by
      have hlhs : (Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3) / (δ - 1)) *
            (1 - Real.exp (-(δ - 1) * t)) =
          (Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3) / (1 - δ)) *
            (Real.exp ((1 - δ) * t) - 1) := by
        rw [show Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3) / (δ - 1) *
          (1 - Real.exp (-(δ - 1) * t)) = Real.sqrt (1 + β ^ 2) * (R_u ^ 3 + R_v ^ 3) *
            ((1 - Real.exp (-(δ - 1) * t)) / (δ - 1)) by ring, hfrac]; ring
      rw [hlhs, hcub_eq]
      have hnn : 0 ≤ Real.sqrt (1 + β ^ 2) * ((C_u0 ^ 3 + 2 * Real.sqrt 2 * C_v0 ^ 3) *
          Real.exp (3 * (1 - δ) * T_f) * ε ^ 3) / (1 - δ) := by positivity
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_Tf 1) hnn).trans_eq (by ring)
    simp only [closenessConstLeOne_def, h1, ↓reduceIte]
    exact (hgr.trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

/-- **Existential `ε₀ > 0` packaging for Case (b) (`δ ≤ 1`, `g = 0`)**: for any `0 < T_f` and
constants `C₀ ≥ 0`, `C_u0, C_v0 > 0`, there exist `C₂ ≥ 0` and `ε₀ > 0` such that for all
`ε ∈ [0, ε₀]` and matching initial data, the unique NL-DGL solution `v` exists on `[0, T_f]` and
stays within `C₂ * ε ^ 3` of L-DGL. -/
theorem ldgl_sub_nldgl_closeness_eventually_of_le_one (α β : ℝ) {δ : ℝ} (hδ : δ ≤ 1)
    {T_f : ℝ} (hTf : 0 < T_f) {C₀ C_u0 C_v0 : ℝ} (hC0 : 0 ≤ C₀)
    (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0) :
    ∃ C₂ ≥ (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Icc 0 ε₀,
      ∀ u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2,
        ‖u₀ - v₀‖ ≤ C₀ * ε ^ 3 → ‖u₀‖ ≤ C_u0 * ε → ‖v₀‖ ≤ C_v0 * ε →
          ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
            ODE.IsLocalForwardODESol (nldglOp α β δ 0) Set.univ v₀ T_f v ∧
            ∀ t ∈ Set.Icc 0 T_f, ‖ldglSemigroup α β δ 0 t u₀ - v t‖ ≤ C₂ * ε ^ 3 := by
  let K : ℝ := 2 * Real.sqrt (1 + β ^ 2) * C_v0 ^ 2 * nldglTimeFactor δ T_f + 1
  have hK_pos : 0 < K := by have := nldglTimeFactor_nonneg δ hTf.le; dsimp [K]; positivity
  let ε₀ : ℝ := 1 / (2 * Real.sqrt K)
  refine ⟨closenessConstLeOne C₀ C_u0 C_v0 β δ T_f,
    closenessConstLeOne_nonneg hδ hTf.le hC0 hCu0.le hCv0.le, ε₀,
    by dsimp [ε₀]; positivity, fun ε hε u₀ v₀ hdiff hu₀ hv₀ ↦ ?_⟩
  have hε_sq : ε ^ 2 ≤ 1 / (4 * K) := by
    have hε₀_sq : ε₀ ^ 2 = 1 / (4 * K) := by
      dsimp [ε₀]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hK_pos.le]; ring
    exact (pow_le_pow_left₀ hε.1 hε.2 2).trans_eq hε₀_sq
  have hsmall : 2 * Real.sqrt (1 + β ^ 2) * (C_v0 * ε) ^ 2 * nldglTimeFactor δ T_f ≤ 1 / 2 := by
    have hM_nn := nldglTimeFactor_nonneg δ hTf.le
    have hK_ge : 2 * Real.sqrt (1 + β ^ 2) * C_v0 ^ 2 * nldglTimeFactor δ T_f ≤ K := by
      dsimp [K]; linarith
    calc 2 * Real.sqrt (1 + β ^ 2) * (C_v0 * ε) ^ 2 * nldglTimeFactor δ T_f
        = (2 * Real.sqrt (1 + β ^ 2) * C_v0 ^ 2 * nldglTimeFactor δ T_f) * ε ^ 2 := by ring
      _ ≤ K * (1 / (4 * K)) := mul_le_mul hK_ge hε_sq (sq_nonneg _) hK_pos.le
      _ = 1 / 4 := by field_simp [hK_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  exact ldgl_sub_nldgl_closeness_of_le_one α β hδ hTf hε.1 hC0 hCu0 hCv0 u₀ v₀
    hdiff hu₀ hv₀ hsmall

/-- **$\ell^\infty$ corollary for Case (a) (`1 < δ`, `g = 0`)**: uniform
`O(ε^3)` bound and `limsup` bound in `lp _ ⊤` via `DiscreteGL.toLpInfty`. -/
theorem toLpInfty_ldgl_sub_nldgl_closeness_zero_of_one_lt (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    {ε C₀ C_u0 C_v0 : ℝ} (hε : 0 ≤ ε) (hC0 : 0 ≤ C₀) (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0)
    (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hdiff : ‖u₀ - v₀‖ ≤ C₀ * ε ^ 3) (hu₀ : ‖u₀‖ ≤ C_u0 * ε) (hv₀ : ‖v₀‖ ≤ C_v0 * ε)
    (hR1 : (C_v0 * ε) ^ 2 ≤ nldglR1 β δ 0) :
    (∀ t ≥ (0 : ℝ),
      ‖toLpInfty (ldglSemigroup α β δ 0 t u₀) - toLpInfty (nldglSemigroup α β δ 0 t v₀)‖ ≤
        (C₀ + ((1 + |β|) / (δ - 1)) * (C_u0 ^ 3 + C_v0 ^ 3)) * ε ^ 3) ∧
    Filter.limsup (fun t : ℝ ↦
        ‖toLpInfty (ldglSemigroup α β δ 0 t u₀) - toLpInfty (nldglSemigroup α β δ 0 t v₀)‖)
        Filter.atTop ≤
      (((1 + |β|) / (δ - 1)) * (C_u0 ^ 3 + C_v0 ^ 3)) * ε ^ 3 := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [← map_sub]
    exact (norm_toLpInfty_le _).trans
      (ldgl_sub_nldgl_closeness_zero_of_one_lt α β hδ hε hC0 hCu0 hCv0 u₀ v₀ hdiff hu₀ hv₀ hR1
        t ht)
  · have hv₀_sq : ‖v₀‖ ^ 2 ≤ nldglR1 β δ 0 := (pow_le_pow_left₀ (norm_nonneg _) hv₀ 2).trans hR1
    have htend : Filter.Tendsto (fun t : ℝ ↦
        ‖toLpInfty (ldglSemigroup α β δ 0 t u₀) - toLpInfty (nldglSemigroup α β δ 0 t v₀)‖)
        Filter.atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun t ↦ by rw [← map_sub]; exact norm_toLpInfty_le _)
        (tendsto_ldgl_sub_nldgl_zero_of_one_lt α β hδ u₀ v₀ hv₀_sq)
    rw [htend.limsup_eq]; have hδpos : 0 < δ - 1 := sub_pos.mpr hδ; positivity

/-- **$\ell^\infty$ corollary for Case (a) with $\mathcal{O}(\epsilon)$-scaled
forcing (`1 < δ`)**. -/
theorem toLpInfty_ldgl_sub_nldgl_closeness_forcing_of_one_lt (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g)
    {ε C₀ C_u0 C_v0 C_g : ℝ} (hε : 0 ≤ ε) (hC0 : 0 ≤ C₀) (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0)
    (hCg : 0 ≤ C_g) (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hdiff : ‖u₀ - v₀‖ ≤ C₀ * ε ^ 3) (hu₀ : ‖u₀‖ ≤ C_u0 * ε) (hv₀ : ‖v₀‖ ≤ C_v0 * ε)
    (hg : ‖g‖ ≤ C_g * ε) (hR1 : (C_v0 * ε) ^ 2 ≤ nldglR1 β δ g) :
    let R_u_c : ℝ := max C_u0 (C_g / (δ - 1))
    let R_v_c : ℝ := max C_v0 (Real.sqrt 2 * C_g / (δ - 1))
    (∀ t ≥ (0 : ℝ),
      ‖toLpInfty (ldglSemigroup α β δ g t u₀) - toLpInfty (nldglSemigroup α β δ g t v₀)‖ ≤
        (C₀ + (Real.sqrt (1 + β ^ 2) / (δ - 1)) * (R_u_c ^ 3 + R_v_c ^ 3)) * ε ^ 3) ∧
    Filter.limsup (fun t : ℝ ↦
        ‖toLpInfty (ldglSemigroup α β δ g t u₀) - toLpInfty (nldglSemigroup α β δ g t v₀)‖)
        Filter.atTop ≤
      (Real.sqrt (1 + β ^ 2) / (δ - 1)) * (R_u_c ^ 3 + R_v_c ^ 3) * ε ^ 3 := by
  intro R_u_c R_v_c
  have hpt := ldgl_sub_nldgl_closeness_forcing_of_one_lt α β hδ g hD hε hC0 hCu0 hCv0 hCg u₀ v₀
    hdiff hu₀ hv₀ hg hR1
  refine ⟨fun t ht ↦ by rw [← map_sub]; exact (norm_toLpInfty_le _).trans (hpt t ht), ?_⟩
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  refine (Filter.limsup_le_limsup (Eventually.of_forall fun t ↦ by
      rw [← map_sub]; exact norm_toLpInfty_le _)
    (isCoboundedUnder_le_of_eventually_le (l := Filter.atTop) (x := (0 : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _))
    (isBoundedUnder_of_eventually_le (eventually_ge_atTop (0 : ℝ) |>.mono hpt))).trans
    (limsup_ldgl_sub_nldgl_forcing_of_one_lt α β hδ g hD hε hCu0 hCv0 hCg u₀ v₀ hu₀ hv₀ hg hR1)

/-- **$\ell^\infty$ corollary for Case (b) (`δ ≤ 1`, `g = 0`)**: uniform
`O(ε^3)` closeness on `[0, T_f]` in `lp _ ⊤` via `DiscreteGL.toLpInfty`. -/
theorem toLpInfty_ldgl_sub_nldgl_closeness_of_le_one (α β : ℝ) {δ : ℝ} (hδ : δ ≤ 1)
    {T_f : ℝ} (hTf : 0 < T_f) {ε C₀ C_u0 C_v0 : ℝ} (hε : 0 ≤ ε) (hC0 : 0 ≤ C₀)
    (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0) (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hdiff : ‖u₀ - v₀‖ ≤ C₀ * ε ^ 3) (hu₀ : ‖u₀‖ ≤ C_u0 * ε) (hv₀ : ‖v₀‖ ≤ C_v0 * ε)
    (hsmall : 2 * Real.sqrt (1 + β ^ 2) * (C_v0 * ε) ^ 2 * nldglTimeFactor δ T_f ≤ 1 / 2) :
    ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (nldglOp α β δ 0) Set.univ v₀ T_f v ∧
      ∀ t ∈ Set.Icc 0 T_f,
        ‖toLpInfty (ldglSemigroup α β δ 0 t u₀) - toLpInfty (v t)‖ ≤
          closenessConstLeOne C₀ C_u0 C_v0 β δ T_f * ε ^ 3 :=
  let ⟨v, hv_sol, hv_close⟩ := ldgl_sub_nldgl_closeness_of_le_one α β hδ hTf hε hC0 hCu0 hCv0
    u₀ v₀ hdiff hu₀ hv₀ hsmall
  ⟨v, hv_sol, fun t ht ↦ by rw [← map_sub]; exact (norm_toLpInfty_le _).trans (hv_close t ht)⟩

/-- **Pointwise site corollary for Case (a) (`1 < δ`, `g = 0`)**: every
lattice coordinate satisfies the uniform `O(ε^3)` estimate for all `t ≥ 0`. -/
theorem site_ldgl_sub_nldgl_closeness_zero_of_one_lt (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    {ε C₀ C_u0 C_v0 : ℝ} (hε : 0 ≤ ε) (hC0 : 0 ≤ C₀) (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0)
    (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hdiff : ‖u₀ - v₀‖ ≤ C₀ * ε ^ 3) (hu₀ : ‖u₀‖ ≤ C_u0 * ε) (hv₀ : ‖v₀‖ ≤ C_v0 * ε)
    (hR1 : (C_v0 * ε) ^ 2 ≤ nldglR1 β δ 0) :
    ∀ t ≥ (0 : ℝ), ∀ n : ℤ,
      ‖ldglSemigroup α β δ 0 t u₀ n - nldglSemigroup α β δ 0 t v₀ n‖ ≤
        (C₀ + ((1 + |β|) / (δ - 1)) * (C_u0 ^ 3 + C_v0 ^ 3)) * ε ^ 3 := fun t ht n ↦
  (lpTwo_norm_apply_le (ldglSemigroup α β δ 0 t u₀ - nldglSemigroup α β δ 0 t v₀) n).trans
    (ldgl_sub_nldgl_closeness_zero_of_one_lt α β hδ hε hC0 hCu0 hCv0 u₀ v₀ hdiff hu₀ hv₀ hR1 t ht)

/-- **Pointwise site corollary for Case (b) (`δ ≤ 1`, `g = 0`)**: every
lattice coordinate satisfies the `O(ε^3)` estimate on `[0, T_f]`. -/
theorem site_ldgl_sub_nldgl_closeness_of_le_one (α β : ℝ) {δ : ℝ} (hδ : δ ≤ 1)
    {T_f : ℝ} (hTf : 0 < T_f) {ε C₀ C_u0 C_v0 : ℝ} (hε : 0 ≤ ε) (hC0 : 0 ≤ C₀)
    (hCu0 : 0 < C_u0) (hCv0 : 0 < C_v0) (u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hdiff : ‖u₀ - v₀‖ ≤ C₀ * ε ^ 3) (hu₀ : ‖u₀‖ ≤ C_u0 * ε) (hv₀ : ‖v₀‖ ≤ C_v0 * ε)
    (hsmall : 2 * Real.sqrt (1 + β ^ 2) * (C_v0 * ε) ^ 2 * nldglTimeFactor δ T_f ≤ 1 / 2) :
    ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (nldglOp α β δ 0) Set.univ v₀ T_f v ∧
      ∀ t ∈ Set.Icc 0 T_f, ∀ n : ℤ,
        ‖ldglSemigroup α β δ 0 t u₀ n - v t n‖ ≤
          closenessConstLeOne C₀ C_u0 C_v0 β δ T_f * ε ^ 3 := by
  obtain ⟨v, hv_sol, hv_close⟩ := ldgl_sub_nldgl_closeness_of_le_one α β hδ hTf hε hC0 hCu0 hCv0
    u₀ v₀ hdiff hu₀ hv₀ hsmall
  refine ⟨v, hv_sol, fun t ht n ↦ ?_⟩
  exact (lpTwo_norm_apply_le (ldglSemigroup α β δ 0 t u₀ - v t) n).trans (hv_close t ht)

end ClosenessTheorems

/-! ### 4. Repaired Attractor Congruence and Quantitative Proximity -/

section Congruence

/-- **Exact zero-forcing congruence (`g = 0`)**: when `1 < δ`, `0 ≤ R_v`, and
`R_v ^ 2 < nldglR1 β δ 0`, `nldglRestrictedAttractor α β δ 0 R_v` equals
`ldglGlobalAttractor α β δ 0` (both collapse to `{0}`). -/
theorem nldglRestrictedAttractor_eq_ldglGlobalAttractor_zero (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    {R_v : ℝ} (hRv0 : 0 ≤ R_v) (hR1 : R_v ^ 2 < nldglR1 β δ 0) :
    nldglRestrictedAttractor α β δ 0 R_v = ldglGlobalAttractor α β δ 0 := by
  rw [nldglRestrictedAttractor_zero_eq_singleton α β hδ hRv0 hR1,
    ldglGlobalAttractor_zero_eq_singleton α β hδ]

/-- **Zero-forcing Hausdorff semidistance congruence (`g = 0`)**: under the hypotheses of
`DiscreteGL.nldglRestrictedAttractor_eq_ldglGlobalAttractor_zero`, the directed Hausdorff
semidistance vanishes. -/
theorem hausdorffSemidist_nldgl_ldgl_zero (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    {R_v : ℝ} (hRv0 : 0 ≤ R_v) (hR1 : R_v ^ 2 < nldglR1 β δ 0) :
    Metric.hausdorffSemidist (nldglRestrictedAttractor α β δ 0 R_v)
        (ldglGlobalAttractor α β δ 0) = 0 := by
  rw [nldglRestrictedAttractor_eq_ldglGlobalAttractor_zero α β hδ hRv0 hR1,
    Metric.hausdorffSemidist_self]

/-- **Zero-forcing symmetric Hausdorff distance congruence (`g = 0`)**: under the hypotheses of
`DiscreteGL.nldglRestrictedAttractor_eq_ldglGlobalAttractor_zero`, the symmetric Hausdorff
distance vanishes. -/
theorem hausdorffDist_nldgl_ldgl_zero (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    {R_v : ℝ} (hRv0 : 0 ≤ R_v) (hR1 : R_v ^ 2 < nldglR1 β δ 0) :
    Metric.hausdorffDist (nldglRestrictedAttractor α β δ 0 R_v)
        (ldglGlobalAttractor α β δ 0) = 0 := by
  rw [nldglRestrictedAttractor_eq_ldglGlobalAttractor_zero α β hδ hRv0 hR1,
    Metric.hausdorffDist_self_zero]

/-- **Inclusion of the L-DGL global attractor inside the NL-DGL trapping ball**: under `1 < δ`,
`0 ≤ nldglDisc β δ g`, `0 ≤ R_v`, and `nldglR2 β δ g ≤ R_v ^ 2`, we have
`ldglGlobalAttractor α β δ g ⊆ Metric.closedBall 0 R_v`. -/
theorem ldglGlobalAttractor_subset_closedBall_of_nldglR2_le (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) :
    ldglGlobalAttractor α β δ g ⊆ Metric.closedBall 0 R_v :=
  (ldglGlobalAttractor_subset_absorbRadius α β hδ g).trans
    (Metric.closedBall_subset_closedBall
      ((ldglAbsorbRadius_le_sqrt_nldglR2 β hδ g hD).trans (Real.sqrt_le_iff.mpr ⟨hRv0, hR2⟩)))

private lemma norm_ldgl_sub_nldgl_same_init_le (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g)
    {x₀ : lp (fun _ : ℤ ↦ ℂ) 2} (hx₀ : ‖x₀‖ ≤ Real.sqrt (nldglR2 β δ g))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖ldglSemigroup α β δ g t x₀ - nldglSemigroup α β δ g t x₀‖ ≤
      (2 * Real.sqrt (1 + β ^ 2) * Real.sqrt (nldglR2 β δ g) ^ 3) / (δ - 1) := by
  let r₂ : ℝ := Real.sqrt (nldglR2 β δ g)
  have hr₂_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₂_sq : r₂ ^ 2 = nldglR2 β δ g := Real.sq_sqrt (nldglR2_nonneg β hδ g)
  have hx₀_sq : ‖x₀‖ ^ 2 ≤ nldglR2 β δ g :=
    (pow_le_pow_left₀ (norm_nonneg _) hx₀ 2).trans_eq hr₂_sq
  have hx₀_R1 : ‖x₀‖ ^ 2 ≤ nldglR1 β δ g := hx₀_sq.trans (nldglR2_le_nldglR1 β δ g)
  have hu_sol := (isGlobalForwardODESol_ldglSemigroup α β δ g x₀).restrict_Icc ht
  have hv_sol := (isGlobalForwardODESol_nldglSemigroup α β hδ g x₀ hD hx₀_R1).restrict_Icc ht
  have hRu : ∀ s ∈ Set.Icc 0 t, ‖ldglSemigroup α β δ g s x₀‖ ≤ r₂ := fun s hs ↦ by
    have hsq := (norm_sq_ldglSemigroup_le_max α β hδ g x₀ hs.1).trans
      (max_le hx₀_sq (by simpa [ldglAbsorbRadius_def, div_pow] using
        ldglAbsorbRadius_sq_le_nldglR2 β hδ g hD))
    exact (sq_le_sq₀ (norm_nonneg _) hr₂_nn).mp (hsq.trans_eq hr₂_sq.symm)
  have hRv : ∀ s ∈ Set.Icc 0 t, ‖nldglSemigroup α β δ g s x₀‖ ≤ r₂ := fun s hs ↦ by
    have hsq := (norm_sq_nldglSemigroup_le_max_R2 α β hδ g x₀ hD hx₀_R1 hs.1).trans
      (max_le hx₀_sq le_rfl)
    exact (sq_le_sq₀ (norm_nonneg _) hr₂_nn).mp (hsq.trans_eq hr₂_sq.symm)
  have hgr := norm_ldgl_sub_nldgl_le α β hδ.ne' g x₀ x₀ hu_sol hv_sol hRu hRv t ⟨ht, le_rfl⟩
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have h1 : 1 - Real.exp (-(δ - 1) * t) ≤ 1 := by linarith [Real.exp_pos (-(δ - 1) * t)]
  rw [sub_self, norm_zero, zero_mul, zero_add] at hgr
  refine hgr.trans ((mul_le_of_le_one_right (by positivity) h1).trans_eq ?_)
  dsimp [r₂]
  ring

private lemma infDist_nldgl_ldgl_le (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 < nldglR1 β δ g)
    {a : lp (fun _ : ℤ ↦ ℂ) 2} (ha : a ∈ nldglRestrictedAttractor α β δ g R_v) :
    Metric.infDist a (ldglGlobalAttractor α β δ g) ≤
      (2 * Real.sqrt (1 + β ^ 2) * Real.sqrt (nldglR2 β δ g) ^ 3) / (δ - 1) := by
  let r₂ : ℝ := Real.sqrt (nldglR2 β δ g)
  let B : ℝ := (2 * Real.sqrt (1 + β ^ 2) * r₂ ^ 3) / (δ - 1)
  have hAu := isCompactGlobalAttractor_ldglGlobalAttractor α β hδ g
  have hAv := isCompactGlobalAttractorOn_nldglRestrictedAttractor α β hδ g hD.le hRv0 hR2 hR1.le
  refine le_of_forall_pos_le_add fun ξ hξ ↦ ?_
  have hattr := (ENNReal.tendsto_nhds_zero.mp (Dynamics.Semigroup.uniformlyAttracts_iff.mp
    (hAu.uniformlyAttracts (Metric.isBounded_closedBall (x := (0 : lp (fun _ : ℤ ↦ ℂ) 2))
      (r := r₂))))) (ENNReal.ofReal (ξ / 2)) (ENNReal.ofReal_pos.mpr (half_pos hξ))
  obtain ⟨t, ht0, ht_le⟩ := ((eventually_ge_atTop (0 : ℝ)).and hattr).exists
  have ht_lt := ht_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hξ).mpr (half_lt_self hξ))
  have ha_img : a ∈ nldglSemigroup α β δ g t '' nldglRestrictedAttractor α β δ g R_v := by
    rw [Dynamics.Semigroup.isStrictlyInvariant_iff.mp hAv.isStrictlyInvariant ht0]; exact ha
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := ha_img
  have hx₀_ball := nldglRestrictedAttractor_subset_sqrt_R2 α β hδ g hD hR1 hx₀
  have hx₀_norm : ‖x₀‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_ball
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.exists_dist_lt_of_hausdorffESemidist_lt ht_lt
    ⟨x₀, hx₀_ball, rfl⟩
  have hclose : dist a (ldglSemigroup α β δ g t x₀) ≤ B := by
    rw [← hx₀_eq, dist_comm, dist_eq_norm]
    exact norm_ldgl_sub_nldgl_same_init_le α β hδ g hD.le hx₀_norm ht0
  exact (Metric.infDist_le_dist_of_mem hy_mem).trans
    ((dist_triangle a (ldglSemigroup α β δ g t x₀) y).trans (add_le_add hclose hy_dist.le))

private lemma infDist_ldgl_nldgl_le (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 < nldglR1 β δ g)
    {b : lp (fun _ : ℤ ↦ ℂ) 2} (hb : b ∈ ldglGlobalAttractor α β δ g) :
    Metric.infDist b (nldglRestrictedAttractor α β δ g R_v) ≤
      (2 * Real.sqrt (1 + β ^ 2) * Real.sqrt (nldglR2 β δ g) ^ 3) / (δ - 1) := by
  let B : ℝ := (2 * Real.sqrt (1 + β ^ 2) * Real.sqrt (nldglR2 β δ g) ^ 3) / (δ - 1)
  have hAu := isCompactGlobalAttractor_ldglGlobalAttractor α β hδ g
  have hAv := isCompactGlobalAttractorOn_nldglRestrictedAttractor α β hδ g hD.le hRv0 hR2 hR1.le
  refine le_of_forall_pos_le_add fun ξ hξ ↦ ?_
  have hattr := (ENNReal.tendsto_nhds_zero.mp (Dynamics.Semigroup.uniformlyAttracts_iff.mp
    hAv.uniformlyAttracts)) (ENNReal.ofReal (ξ / 2)) (ENNReal.ofReal_pos.mpr (half_pos hξ))
  obtain ⟨t, ht0, ht_le⟩ := ((eventually_ge_atTop (0 : ℝ)).and hattr).exists
  have ht_lt := ht_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hξ).mpr (half_lt_self hξ))
  have hb_img : b ∈ ldglSemigroup α β δ g t '' ldglGlobalAttractor α β δ g := by
    rw [Dynamics.Semigroup.isStrictlyInvariant_iff.mp hAu.isStrictlyInvariant ht0]; exact hb
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := hb_img
  have hy₀_ball := ldglGlobalAttractor_subset_closedBall_of_nldglR2_le α β hδ g hD.le hRv0 hR2 hy₀
  have hy₀_norm : ‖y₀‖ ≤ Real.sqrt (nldglR2 β δ g) := by
    have hmem := ldglGlobalAttractor_subset_absorbRadius α β hδ g hy₀
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (ldglAbsorbRadius_le_sqrt_nldglR2 β hδ g hD.le)
  obtain ⟨a, ha_mem, ha_dist⟩ := Metric.exists_dist_lt_of_hausdorffESemidist_lt ht_lt
    ⟨y₀, hy₀_ball, rfl⟩
  have hclose : dist b (nldglSemigroup α β δ g t y₀) ≤ B := by
    rw [← hy₀_eq, dist_eq_norm]
    exact norm_ldgl_sub_nldgl_same_init_le α β hδ g hD.le hy₀_norm ht0
  exact (Metric.infDist_le_dist_of_mem ha_mem).trans
    ((dist_triangle b (nldglSemigroup α β δ g t y₀) a).trans (add_le_add hclose ha_dist.le))

/-- **Quantitative Hausdorff semidistance from `nldglRestrictedAttractor` to
`ldglGlobalAttractor`**: under `1 < δ`, `0 < nldglDisc β δ g`, `0 ≤ R_v`,
`nldglR2 β δ g ≤ R_v ^ 2`, and `R_v ^ 2 < nldglR1 β δ g`,
`hausdorffSemidist A_v A_u ≤ (2 * √(1 + β²) * √(R₂)^3) / (δ - 1)`. -/
theorem hausdorffSemidist_nldgl_ldgl_le (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 < nldglR1 β δ g) :
    Metric.hausdorffSemidist (nldglRestrictedAttractor α β δ g R_v) (ldglGlobalAttractor α β δ g) ≤
      (2 * Real.sqrt (1 + β ^ 2) * Real.sqrt (nldglR2 β δ g) ^ 3) / (δ - 1) :=
  Metric.hausdorffSemidist_le_of_forall_le (div_nonneg (by positivity) (sub_pos.mpr hδ).le)
    fun _ ha ↦ infDist_nldgl_ldgl_le α β hδ g hD hRv0 hR2 hR1 ha

/-- **Quantitative Hausdorff semidistance from `ldglGlobalAttractor` to
`nldglRestrictedAttractor`**: under `1 < δ`, `0 < nldglDisc β δ g`, `0 ≤ R_v`,
`nldglR2 β δ g ≤ R_v ^ 2`, and `R_v ^ 2 < nldglR1 β δ g`,
`hausdorffSemidist A_u A_v ≤ (2 * √(1 + β²) * √(R₂)^3) / (δ - 1)`. -/
theorem hausdorffSemidist_ldgl_nldgl_le (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 < nldglR1 β δ g) :
    Metric.hausdorffSemidist (ldglGlobalAttractor α β δ g) (nldglRestrictedAttractor α β δ g R_v) ≤
      (2 * Real.sqrt (1 + β ^ 2) * Real.sqrt (nldglR2 β δ g) ^ 3) / (δ - 1) :=
  Metric.hausdorffSemidist_le_of_forall_le (div_nonneg (by positivity) (sub_pos.mpr hδ).le)
    fun _ hb ↦ infDist_ldgl_nldgl_le α β hδ g hD hRv0 hR2 hR1 hb

/-- **Quantitative symmetric Hausdorff distance between `nldglRestrictedAttractor` and
`ldglGlobalAttractor`** (general forcing `g`): under `1 < δ`,
`0 < nldglDisc β δ g`, `0 ≤ R_v`, `nldglR2 β δ g ≤ R_v ^ 2`, and `R_v ^ 2 < nldglR1 β δ g`,
`hausdorffDist A_v A_u ≤ (2 * √(1 + β²) * √(R₂)^3) / (δ - 1)`. -/
theorem hausdorffDist_nldgl_ldgl_le (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 < nldglR1 β δ g) :
    Metric.hausdorffDist (nldglRestrictedAttractor α β δ g R_v) (ldglGlobalAttractor α β δ g) ≤
      (2 * Real.sqrt (1 + β ^ 2) * Real.sqrt (nldglR2 β δ g) ^ 3) / (δ - 1) :=
  Metric.hausdorffDist_le_of_infDist (div_nonneg (by positivity) (sub_pos.mpr hδ).le)
    (fun _ ha ↦ infDist_nldgl_ldgl_le α β hδ g hD hRv0 hR2 hR1 ha)
    (fun _ hb ↦ infDist_ldgl_nldgl_le α β hδ g hD hRv0 hR2 hR1 hb)

/-- **$\mathcal{O}(\epsilon^3)$ attractor proximity corollary**: when `‖g‖ ≤ C_g * ε`, the
symmetric Hausdorff distance between `nldglRestrictedAttractor` and `ldglGlobalAttractor` is
bounded by `(4 * √2 * √(1 + β²) * C_g ^ 3 / (δ - 1) ^ 4) * ε ^ 3`. -/
theorem hausdorffDist_nldgl_ldgl_le_eps_cube (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g) {R_v : ℝ} (hRv0 : 0 ≤ R_v)
    (hR2 : nldglR2 β δ g ≤ R_v ^ 2) (hR1 : R_v ^ 2 < nldglR1 β δ g)
    {ε C_g : ℝ} (hε : 0 ≤ ε) (hCg : 0 ≤ C_g) (hg : ‖g‖ ≤ C_g * ε) :
    Metric.hausdorffDist (nldglRestrictedAttractor α β δ g R_v) (ldglGlobalAttractor α β δ g) ≤
      (4 * Real.sqrt 2 * Real.sqrt (1 + β ^ 2) * C_g ^ 3 / (δ - 1) ^ 4) * ε ^ 3 := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hr2_le : Real.sqrt (nldglR2 β δ g) ≤ Real.sqrt 2 * C_g / (δ - 1) * ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq2 : (Real.sqrt 2 * C_g / (δ - 1) * ε) ^ 2 = 2 * (C_g * ε) ^ 2 / (δ - 1) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hsq2]; exact (nldglR2_le_two_mul_div_sq β hδ g hD.le).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2) zero_le_two)
      (by positivity))
  have hcub := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr2_le 3
  have hcub_eq : (Real.sqrt 2 * C_g / (δ - 1) * ε) ^ 3 =
      (2 * Real.sqrt 2 * C_g ^ 3 / (δ - 1) ^ 3) * ε ^ 3 := by
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, pow_two, Real.mul_self_sqrt (by norm_num)]
    rw [mul_pow, div_pow, mul_pow, h3]
  have hstep : (2 * Real.sqrt (1 + β ^ 2) * Real.sqrt (nldglR2 β δ g) ^ 3) / (δ - 1) ≤
      (4 * Real.sqrt 2 * Real.sqrt (1 + β ^ 2) * C_g ^ 3 / (δ - 1) ^ 4) * ε ^ 3 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcub
      (by positivity : 0 ≤ 2 * Real.sqrt (1 + β ^ 2))) hδpos.le).trans_eq ?_
    rw [hcub_eq]; field_simp [hδpos.ne']; ring
  exact (hausdorffDist_nldgl_ldgl_le α β hδ g hD hRv0 hR2 hR1).trans hstep

end Congruence

/-! ### 5. Active Joint-Hypothesis Non-Vacuity Witnesses -/

section Witnesses

private lemma norm_lp_single_one_zero :
    ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ)‖ = 1 := by simp [lp.norm_single]

private lemma witness_init_props :
    let e₀ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ)
    let u₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • e₀
    let v₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 + (1 / 10 : ℝ) ^ 3 : ℝ) : ℂ) • e₀
    u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ u₀ ≠ v₀ ∧
      ‖u₀‖ ≤ 1 * (1 / 10 : ℝ) ∧ ‖v₀‖ ≤ 2 * (1 / 10 : ℝ) ∧ ‖u₀ - v₀‖ ≤ 1 * (1 / 10 : ℝ) ^ 3 := by
  let e₀ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ)
  let u₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • e₀
  let v₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 + (1 / 10 : ℝ) ^ 3 : ℝ) : ℂ) • e₀
  have hu₀_norm : ‖u₀‖ = 1 / 10 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      norm_lp_single_one_zero, mul_one]
  have hv₀_norm : ‖v₀‖ = 101 / 1000 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      norm_lp_single_one_zero]; norm_num
  have hdiff_norm : ‖u₀ - v₀‖ = (1 / 10 : ℝ) ^ 3 := by
    have hsub : u₀ - v₀ = ((-(1 / 10 : ℝ) ^ 3 : ℝ) : ℂ) • e₀ := by
      ext n; change (u₀ n - v₀ n : ℂ) = (((-(1 / 10 : ℝ) ^ 3 : ℝ) : ℂ) • e₀) n
      simp only [u₀, v₀, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by norm_num), norm_lp_single_one_zero, mul_one]
  exact ⟨fun h ↦ by have hn := congrArg norm h; rw [hu₀_norm, norm_zero] at hn; norm_num at hn,
    fun h ↦ by have hn := congrArg norm h; rw [hv₀_norm, norm_zero] at hn; norm_num at hn,
    fun h ↦ by
      have hn := congrArg (fun z ↦ ‖z - v₀‖) h
      rw [sub_self, norm_zero, hdiff_norm] at hn; norm_num at hn,
    by rw [hu₀_norm]; norm_num, by rw [hv₀_norm]; norm_num, by rw [hdiff_norm]; norm_num⟩

/-- **Joint intended-domain witness for Case (a) closeness (`1 < δ`, `g = 0`)**: with
`α = 1`, `β = 1`, `δ = 2`, `ε = 1 / 10`, `u₀ = (1 / 10) • e₀`, `v₀ = (1 / 10 + 1 / 1000) • e₀`,
all hypotheses hold simultaneously with nonzero distinct initial data. -/
theorem closeness_one_lt_active_witness :
    let e₀ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ)
    let u₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • e₀
    let v₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 + (1 / 10 : ℝ) ^ 3 : ℝ) : ℂ) • e₀
    u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ u₀ ≠ v₀ ∧
      ((2 : ℝ) * (1 / 10)) ^ 2 ≤ nldglR1 1 2 0 ∧
      (∀ t ≥ (0 : ℝ),
        ‖ldglSemigroup 1 1 2 0 t u₀ - nldglSemigroup 1 1 2 0 t v₀‖ ≤
          (1 + ((1 + |(1 : ℝ)|) / (2 - 1)) * (1 ^ 3 + 2 ^ 3)) * (1 / 10 : ℝ) ^ 3) ∧
      Filter.limsup (fun t : ℝ ↦ ‖ldglSemigroup 1 1 2 0 t u₀ - nldglSemigroup 1 1 2 0 t v₀‖)
          Filter.atTop ≤
        (((1 + |(1 : ℝ)|) / (2 - 1)) * (1 ^ 3 + 2 ^ 3)) * (1 / 10 : ℝ) ^ 3 ∧
      Filter.Tendsto (fun t : ℝ ↦ ‖ldglSemigroup 1 1 2 0 t u₀ - nldglSemigroup 1 1 2 0 t v₀‖)
        Filter.atTop (𝓝 0) := by
  obtain ⟨hu_ne, hv_ne, huv_ne, hu_le, hv_le, hdiff⟩ := witness_init_props
  have hR1_val : nldglR1 1 2 (0 : lp (fun _ : ℤ ↦ ℂ) 2) = 1 / (2 * Real.sqrt 2) := by
    rw [nldglR1_def, riccatiR1_def, riccatiDisc_def, norm_zero]
    norm_num [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)]; ring
  have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hR1 : ((2 : ℝ) * (1 / 10)) ^ 2 ≤ nldglR1 1 2 0 := by
    rw [hR1_val, le_div_iff₀ (by positivity)]; nlinarith
  have hv₀_sq := (pow_le_pow_left₀ (norm_nonneg _) hv_le 2).trans hR1
  refine ⟨hu_ne, hv_ne, huv_ne, hR1,
    ldgl_sub_nldgl_closeness_zero_of_one_lt 1 1 one_lt_two (ε := 1 / 10) (C₀ := 1) (C_u0 := 1)
      (C_v0 := 2) (by norm_num) zero_le_one one_pos two_pos _ _ hdiff hu_le hv_le hR1,
    limsup_ldgl_sub_nldgl_of_one_lt 1 1 one_lt_two (ε := 1 / 10) (C_u0 := 1) (C_v0 := 2)
      (by norm_num) one_pos two_pos _ _ hv_le hR1,
    tendsto_ldgl_sub_nldgl_zero_of_one_lt 1 1 one_lt_two _ _ hv₀_sq⟩

/-- **Joint intended-domain witness for Case (b) closeness (`δ = 1`, `g = 0`, `T_f = 1`)**: with
`α = 1`, `β = 1`, `δ = 1`, `T_f = 1`, `ε = 1 / 10`, `u₀ = (1 / 10) • e₀`,
`v₀ = (1 / 10 + 1 / 1000) • e₀`, the finite-horizon smallness hypothesis and `O(ε^3)` closeness
bound hold on `[0, 1]` with nonzero distinct initial data. -/
theorem closeness_le_one_active_witness :
    let e₀ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ)
    let u₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • e₀
    let v₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 + (1 / 10 : ℝ) ^ 3 : ℝ) : ℂ) • e₀
    u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ u₀ ≠ v₀ ∧
      2 * Real.sqrt (1 + 1 ^ 2) * ((2 : ℝ) * (1 / 10)) ^ 2 * nldglTimeFactor 1 1 ≤ 1 / 2 ∧
      ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsLocalForwardODESol (nldglOp 1 1 1 0) Set.univ v₀ 1 v ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖ldglSemigroup 1 1 1 0 t u₀ - v t‖ ≤
            closenessConstLeOne 1 1 2 1 1 1 * (1 / 10 : ℝ) ^ 3 := by
  obtain ⟨hu_ne, hv_ne, huv_ne, hu_le, hv_le, hdiff⟩ := witness_init_props
  have hsqrt2 : Real.sqrt (1 + (1 : ℝ) ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hsmall :
      2 * Real.sqrt (1 + 1 ^ 2) * ((2 : ℝ) * (1 / 10)) ^ 2 * nldglTimeFactor 1 1 ≤ 1 / 2 := by
    rw [nldglTimeFactor_one]
    calc 2 * Real.sqrt (1 + 1 ^ 2) * ((2 : ℝ) * (1 / 10)) ^ 2 * 1
        ≤ 2 * 2 * ((2 : ℝ) * (1 / 10)) ^ 2 * 1 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  exact ⟨hu_ne, hv_ne, huv_ne, hsmall,
    ldgl_sub_nldgl_closeness_of_le_one 1 1 le_rfl zero_lt_one (ε := 1 / 10) (C₀ := 1) (C_u0 := 1)
      (C_v0 := 2) (by norm_num) zero_le_one one_pos two_pos _ _ hdiff hu_le hv_le hsmall⟩

/-- **Joint intended-domain witness for quantitative attractor proximity**: for `α = 1`, `β = 1`,
`δ = 2`, `g = ((1 / 10 : ℝ) : ℂ) • lp.single 2 0 1`, and `R_v = 1 / 4`, all hypotheses of the
quantitative congruence theorem hold jointly with nonzero forcing `g ≠ 0` and nonempty attractors.
-/
theorem congruence_nonzero_forcing_active_witness :
    let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
    g ≠ 0 ∧ 0 < nldglDisc 1 2 g ∧ nldglR2 1 2 g ≤ (1 / 4 : ℝ) ^ 2 ∧
      (1 / 4 : ℝ) ^ 2 < nldglR1 1 2 g ∧
      ldglGlobalAttractor 1 1 2 g ⊆ Metric.closedBall 0 (1 / 4) ∧
      (nldglRestrictedAttractor 1 1 2 g (1 / 4)).Nonempty ∧
      (ldglGlobalAttractor 1 1 2 g).Nonempty ∧
      Metric.hausdorffDist (nldglRestrictedAttractor 1 1 2 g (1 / 4))
          (ldglGlobalAttractor 1 1 2 g) ≤
        (2 * Real.sqrt (1 + 1 ^ 2) * Real.sqrt (nldglR2 1 2 g) ^ 3) / (2 - 1) := by
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  have hg_norm : ‖g‖ = 1 / 10 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      norm_lp_single_one_zero, mul_one]
  have hg_ne : g ≠ 0 := fun h ↦ by rw [h, norm_zero] at hg_norm; norm_num at hg_norm
  have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hD : 0 < nldglDisc 1 2 g := by
    rw [nldglDisc_pos_iff 1 one_lt_two g, hg_norm]; norm_num; linarith
  have hR2 : nldglR2 1 2 g ≤ (1 / 4 : ℝ) ^ 2 :=
    (nldglR2_le_two_mul_div_sq 1 one_lt_two g hD.le).trans (by rw [hg_norm]; norm_num)
  have hR1 : (1 / 4 : ℝ) ^ 2 < nldglR1 1 2 g := by
    rw [nldglR1_def, riccatiR1_def, ← nldglDisc_def]; rw [lt_div_iff₀ (by positivity)]; norm_num
    linarith [Real.sqrt_nonneg (nldglDisc 1 2 g)]
  exact ⟨hg_ne, hD, hR2, hR1,
    ldglGlobalAttractor_subset_closedBall_of_nldglR2_le 1 1 one_lt_two g hD.le (by norm_num) hR2,
    nldglRestrictedAttractor_nonempty 1 1 one_lt_two g hD.le (by norm_num) hR2 hR1.le,
    ldglGlobalAttractor_nonempty 1 1 one_lt_two g,
    hausdorffDist_nldgl_ldgl_le 1 1 one_lt_two g hD (by norm_num) hR2 hR1⟩

end Witnesses

end Papers.arxiv_2104_00338

end
