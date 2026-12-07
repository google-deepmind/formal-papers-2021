module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Giacomo Como, Fabio
   Fagnani, "On SIR epidemic models with feedback-controlled interactions and network effects",
   arXiv:2105.01538 (v1), https://arxiv.org/abs/2105.01538. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2105_01538.SmoothSIRBasic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Effective Reproduction Dichotomy and Classical Invariants for Smooth SIR Models

Formalization of Proposition 1, Theorem 1,
Remark 1, and the feedback examples in Section II of
Alutto, Como, and Fagnani (`arXiv:2105.01538v2`).

1. **Effective reproduction threshold dichotomy**: `sirEffReprod` (`R(x, y, z) = x f(x, y) / γ`),
   forward invariance of `{R < 1}` (`sirEffReprod_lt_one_of_nonneg_deriv`, `sirEffReprod_lt_one`),
   subthreshold monotone decay (`sirModified_subthreshold_of_nonneg_deriv`,
   `sirModified_subthreshold`), and superthreshold unimodal outbreak
   (`sirModified_superthreshold_of_nonneg_deriv`, `sirModified_superthreshold`).
2. **Classical SIR motion invariant, orbit manifold, peak infection, and asymptotic limit**:
   `sirMotionInvariant` (`Γ(x, y, z) = ρ log x + z`), conservation law
   `sirMotionInvariant_eq_const`, orbit manifold equation `sirClassical_orbit_eq`, peak infection
   formula `sirPeakInfection` (`M(ε, ρ) = 1 - ρ + ρ log ρ - ρ log (1 - ε)`), general and
   `(1 - ε, ε, 0)` peak characterizations (`sirClassical_peak_of_init`,
   `sirClassical_peak_eq_sirPeakInfection`), and asymptotic susceptible bound
   `sirClassical_tendsto_fst_lt_rho`.
3. **Intended-domain witnesses**: `sirModified_intended_domain_witnesses`, instantiating
   `f(x, y) = exp x`, `f(x, y) = 1 - y`, and `f(x, y) = (1 - y) ^ 2` on `sirSimplex`.

## Main declarations

- `Papers.arxiv_2105_01538.sirEffReprod`,
  `Papers.arxiv_2105_01538.sirEffReprod_lt_one_of_nonneg_deriv`,
  `Papers.arxiv_2105_01538.sirEffReprod_lt_one`,
  `Papers.arxiv_2105_01538.sirModified_subthreshold_of_nonneg_deriv`,
  `Papers.arxiv_2105_01538.sirModified_subthreshold`,
  `Papers.arxiv_2105_01538.sirModified_superthreshold_of_nonneg_deriv`,
  `Papers.arxiv_2105_01538.sirModified_superthreshold`.
- `Papers.arxiv_2105_01538.sirMotionInvariant`,
  `Papers.arxiv_2105_01538.sirMotionInvariant_eq_of_mem_sirSimplex`,
  `Papers.arxiv_2105_01538.sirMotionInvariant_eq_const`,
  `Papers.arxiv_2105_01538.sirClassical_orbit_eq`,
  `Papers.arxiv_2105_01538.sirPeakInfection`,
  `Papers.arxiv_2105_01538.sirClassical_peak_of_init`,
  `Papers.arxiv_2105_01538.sirClassical_peak_eq_sirPeakInfection`,
  `Papers.arxiv_2105_01538.sirClassical_tendsto_fst_lt_rho`.
- `Papers.arxiv_2105_01538.sirModified_intended_domain_witnesses`.

## Source correspondence

- Source file: `SIR-nonlinear-CDC21-Giacomo.tex`, Section II
  (`\label{sec:2}`, lines 201–313):
  - Effective reproduction ratio (line 202): `sirEffReprod`.
  - `\label{prop-invariant}`: `sirEffReprod_lt_one_of_nonneg_deriv`, `sirEffReprod_lt_one`.
  - `\label{theo-SIRmod}`: `sirModified_subthreshold_of_nonneg_deriv`, `sirModified_subthreshold`,
    `sirModified_superthreshold_of_nonneg_deriv`, `sirModified_superthreshold`.
  - `\label{remark:classical}`, `\label{ymax}`: `sirMotionInvariant`,
    `sirMotionInvariant_eq_const`, `sirClassical_orbit_eq`, `sirPeakInfection`,
    `sirClassical_peak_of_init`, `sirClassical_peak_eq_sirPeakInfection`,
    `sirClassical_tendsto_fst_lt_rho`.
  - `\label{fig1}` (examples `f(y) = 1 - y` and `f(y) = (1 - y)^2`, line 300):
    `sirModified_intended_domain_witnesses`.

## Formalization notes

- Both the generalized weak-monotonicity forms (`0 ≤ ∂f/∂x` and `0 ≤ f` on `sirSimplex`, which
  cover the constant-rate classical SIR model in `\label{remark:classical}` and the infection-only
  feedback rates `f(y) = 1 - y` and `f(y) = (1 - y) ^ 2` around `\label{fig1}`) and the literal
  strict-monotonicity specializations (`0 < ∂f/∂x` on `sirSimplex`, `0 ≤ f` on `ℝ × ℝ`) are proved.
- In the subthreshold regime (`R(0) < 1`), `y(t)` is nonincreasing (`AntitoneOn`) on `[0, ∞)` for
  all `q 0 ∈ sirSimplex` and strictly decreasing (`StrictAntiOn`) whenever `0 < (q 0).2.1`.

## Formalization Notes

None for Section II; see `README.md#formalization-notes` for verified statement discrepancies
in Sections III and IV.
-/

@[expose] public section

open Filter Function MeasureTheory Metric ODE Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2105_01538

private lemma hasDerivAt_fst {g : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (hg : HasDerivAt g v t) : HasDerivAt (fun s ↦ (g s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hg

private lemma hasDerivAt_snd_fst {g : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (hg : HasDerivAt g v t) : HasDerivAt (fun s ↦ (g s).2.1) v.2.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hg)

private lemma hasDerivWithinAt_fst {g : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g v s t) : HasDerivWithinAt (fun r ↦ (g r).1) v.1 s t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hg

private lemma hasDerivWithinAt_snd_snd {g : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g v s t) : HasDerivWithinAt (fun r ↦ (g r).2.2) v.2.2 s t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hg)

private lemma monotoneOn_Ici_of_hasDerivAt_nonneg {t₀ : ℝ} {g g' : ℝ → ℝ}
    (hc : ContinuousOn g (Ici t₀)) (hd : ∀ t > t₀, HasDerivAt g (g' t) t)
    (hnn : ∀ t > t₀, 0 ≤ g' t) : MonotoneOn g (Ici t₀) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀) (f' := g') hc
    (fun t ht ↦ (hd t (by rwa [interior_Ici] at ht)).hasDerivWithinAt)
    (fun t ht ↦ hnn t (by rwa [interior_Ici] at ht))

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {t₀ : ℝ} {g g' : ℝ → ℝ}
    (hc : ContinuousOn g (Ici t₀)) (hd : ∀ t > t₀, HasDerivAt g (g' t) t)
    (hnp : ∀ t > t₀, g' t ≤ 0) : AntitoneOn g (Ici t₀) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀) (f' := g') hc
    (fun t ht ↦ (hd t (by rwa [interior_Ici] at ht)).hasDerivWithinAt)
    (fun t ht ↦ hnp t (by rwa [interior_Ici] at ht))

private lemma strictAntiOn_Ici_of_hasDerivAt_neg {t₀ : ℝ} {g g' : ℝ → ℝ}
    (hc : ContinuousOn g (Ici t₀)) (hd : ∀ t > t₀, HasDerivAt g (g' t) t)
    (hn : ∀ t > t₀, g' t < 0) : StrictAntiOn g (Ici t₀) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici t₀) (f' := g') hc
    (fun t ht ↦ (hd t (by rwa [interior_Ici] at ht)).hasDerivWithinAt)
    (fun t ht ↦ hn t (by rwa [interior_Ici] at ht))

private lemma strictMonoOn_Icc_of_hasDerivAt_pos {a b : ℝ} {g g' : ℝ → ℝ}
    (hc : ContinuousOn g (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hp : ∀ t ∈ Ioo a b, 0 < g' t) : StrictMonoOn g (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) (f' := g') hc
    (fun t ht ↦ (hd t (by rwa [interior_Icc] at ht)).hasDerivWithinAt)
    (fun t ht ↦ hp t (by rwa [interior_Icc] at ht))

private lemma eq_const_on_Ici_of_hasDerivWithinAt_zero {t₀ : ℝ} {g : ℝ → ℝ}
    (hg : ∀ s ∈ Ici t₀, HasDerivWithinAt g 0 (Ici t₀) s) :
    ∀ t ∈ Ici t₀, g t = g t₀ := by
  intro t ht
  have hab : t₀ ≤ t := ht
  have hc : ContinuousOn g (Icc t₀ t) := fun s hs ↦
    (hg s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hd : ∀ s ∈ interior (Icc t₀ t), HasDerivWithinAt g 0 (interior (Icc t₀ t)) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    exact ((hg s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t) (f' := fun _ ↦ 0)
    hc hd (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t) (f' := fun _ ↦ 0)
    hc hd (fun _ _ ↦ le_rfl)
  exact le_antisymm (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

private lemma contDiff_sirModifiedField' {f : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (γ : ℝ) : ContDiff ℝ n (sirModifiedField f γ) := by
  have heq : sirModifiedField f γ =
      fun p ↦ (-p.1 * p.2.1 * f (p.1, p.2.1), p.1 * p.2.1 * f (p.1, p.2.1) - γ * p.2.1,
        γ * p.2.1) := funext fun p ↦ sirModifiedField_def f γ p
  rw [heq]
  have hf_pair : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ f (p.1, p.2.1)) :=
    hf.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact (((contDiff_fst.neg.mul (contDiff_fst.comp contDiff_snd)).mul hf_pair).prodMk
    ((((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).mul hf_pair).sub
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd))))

/-! ### 1. Effective Reproduction Function and Epidemic Threshold Dichotomy -/

/-- State-dependent **effective reproduction number** `R(x, y, z) = x * f(x, y) / γ`. -/
noncomputable def sirEffReprod (f : ℝ × ℝ → ℝ) (γ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 * f (p.1, p.2.1) / γ

/-- Defining equality for `sirEffReprod`. -/
theorem sirEffReprod_def (f : ℝ × ℝ → ℝ) (γ : ℝ) (p : ℝ × ℝ × ℝ) :
    sirEffReprod f γ p = p.1 * f (p.1, p.2.1) / γ :=
  rfl

@[simp, grind =]
theorem sirEffReprod_apply (f : ℝ × ℝ → ℝ) (γ : ℝ) (p : ℝ × ℝ × ℝ) :
    sirEffReprod f γ p = p.1 * f (p.1, p.2.1) / γ :=
  rfl

private lemma hasDerivAt_comp_pair_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ f (x s, y s))
      (deriv (fun u ↦ f (u, y t)) (x t) * x' + deriv (fun v ↦ f (x t, v)) (y t) * y') t := by
  let L := fderiv ℝ f (x t, y t)
  have hf_at : HasFDerivAt f L (x t, y t) :=
    (hf.differentiable one_ne_zero (x t, y t)).hasFDerivAt
  have hpx : deriv (fun u ↦ f (u, y t)) (x t) = L (1, 0) :=
    (hf_at.comp_hasDerivAt (x t)
      ((hasDerivAt_id' (x t)).prodMk (hasDerivAt_const (x t) (y t)))).deriv
  have hpy : deriv (fun v ↦ f (x t, v)) (y t) = L (0, 1) :=
    (hf_at.comp_hasDerivAt (y t)
      ((hasDerivAt_const (y t) (x t)).prodMk (hasDerivAt_id' (y t)))).deriv
  have hcomp : HasDerivAt (fun s ↦ f (x s, y s)) (L (x', y')) t :=
    hf_at.comp_hasDerivAt t (hx.prodMk hy)
  have hdecomp : (x', y') = x' • ((1 : ℝ), (0 : ℝ)) + y' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hL : L (x', y') =
      deriv (fun u ↦ f (u, y t)) (x t) * x' + deriv (fun v ↦ f (x t, v)) (y t) * y' := by
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpx, hpy]
    ring
  exact hL ▸ hcomp

private lemma exists_hasDerivAt_sirEffReprod_neg_at_unit {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} (hγ : 0 < γ)
    (hf : ContDiff ℝ 1 f) (hfx : ∀ p ∈ sirSimplex, 0 ≤ deriv (fun u ↦ f (u, p.2.1)) p.1)
    {q : ℝ → ℝ × ℝ × ℝ} (hq : IsSIRModifiedSolFrom f γ t₀ q) {t : ℝ} (ht : t₀ < t)
    (hqt : q t ∈ sirSimplex) (hxt : 0 < (q t).1) (hyt : 0 < (q t).2.1)
    (hRt : sirEffReprod f γ (q t) = 1) :
    ∃ R' < 0, HasDerivAt (fun s ↦ sirEffReprod f γ (q s)) R' t := by
  have hxf : (q t).1 * f ((q t).1, (q t).2.1) = γ := (div_eq_one_iff_eq hγ.ne').mp hRt
  have hft_pos : 0 < f ((q t).1, (q t).2.1) := pos_of_mul_pos_right (hxf ▸ hγ) hxt.le
  have hx_d : HasDerivAt (fun s ↦ (q s).1) (-γ * (q t).2.1) t :=
    (hasDerivAt_fst (hq.hasDerivAt_of_gt ht)).congr_deriv (by simp; nlinarith [hxf])
  have hy_d : HasDerivAt (fun s ↦ (q s).2.1) 0 t :=
    (hasDerivAt_snd_fst (hq.hasDerivAt_of_gt ht)).congr_deriv (by simp; nlinarith [hxf])
  have hf_d := hasDerivAt_comp_pair_of_contDiff hf hx_d hy_d
  have hR_d : HasDerivAt (fun s ↦ sirEffReprod f γ (q s))
      (((-γ * (q t).2.1) * f ((q t).1, (q t).2.1) +
        (q t).1 * (deriv (fun u ↦ f (u, (q t).2.1)) (q t).1 * (-γ * (q t).2.1) +
          deriv (fun v ↦ f ((q t).1, v)) (q t).2.1 * 0)) / γ) t :=
    (hx_d.mul hf_d).div_const γ
  refine ⟨_, ?_, hR_d⟩
  have hinner_pos :
      0 < f ((q t).1, (q t).2.1) + (q t).1 * deriv (fun u ↦ f (u, (q t).2.1)) (q t).1 :=
    add_pos_of_pos_of_nonneg hft_pos (mul_nonneg hxt.le (hfx (q t) hqt))
  have hnum_neg :
      (-γ * (q t).2.1) * f ((q t).1, (q t).2.1) +
        (q t).1 * (deriv (fun u ↦ f (u, (q t).2.1)) (q t).1 * (-γ * (q t).2.1) +
          deriv (fun v ↦ f ((q t).1, v)) (q t).2.1 * 0) < 0 := by
    have heq :
        (-γ * (q t).2.1) * f ((q t).1, (q t).2.1) +
          (q t).1 * (deriv (fun u ↦ f (u, (q t).2.1)) (q t).1 * (-γ * (q t).2.1) +
            deriv (fun v ↦ f ((q t).1, v)) (q t).2.1 * 0) =
        -(γ * (q t).2.1 * (f ((q t).1, (q t).2.1) +
          (q t).1 * deriv (fun u ↦ f (u, (q t).2.1)) (q t).1)) := by ring
    rw [heq, neg_lt_zero]
    exact mul_pos (mul_pos hγ hyt) hinner_pos
  exact div_neg_of_neg_of_pos hnum_neg hγ

/-- **Forward invariance of the subthreshold region `{R < 1}` under weak susceptible monotonicity**
(`0 ≤ ∂f/∂x` on `sirSimplex`): if `q` solves the modified SIR ODE from `0` with
`q 0 ∈ sirSimplex` and `sirEffReprod f γ (q 0) < 1`, then `sirEffReprod f γ (q t) < 1` for
all `t ≥ 0`. -/
theorem sirEffReprod_lt_one_of_nonneg_deriv {f : ℝ × ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf : ContDiff ℝ 1 f)
    (hfx : ∀ p ∈ sirSimplex, 0 ≤ deriv (fun u ↦ f (u, p.2.1)) p.1)
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q 0 ∈ sirSimplex) (hq : IsSIRModifiedSolFrom f γ 0 q)
    (hR0 : sirEffReprod f γ (q 0) < 1) :
    ∀ t ∈ Ici (0 : ℝ), sirEffReprod f γ (q t) < 1 := by
  have hmem := mem_sirSimplex_of_isSIRModifiedSolFrom hγ.le hf.continuous hq0 hq
  rcases eq_or_lt_of_le hq0.1 with hx0_zero | hx0_pos
  · intro t ht
    have hxt := fst_eq_zero_of_init_eq_zero hf.continuous hx0_zero.symm hq t ht
    simp [sirEffReprod, hxt]
  · rcases eq_or_lt_of_le hq0.2.1 with hy0_zero | hy0_pos
    · have hconst : EqOn q (fun _ ↦ q 0) (Ici 0) :=
        eqOn_Ici_of_contDiffOn_open isOpen_univ (contDiff_sirModifiedField' hf γ).contDiffOn
          (fun t ht ↦ ⟨mem_univ _, hq t ht⟩)
          (fun t _ ↦ ⟨mem_univ _, by
            have hv0 : sirModifiedField f γ (q 0) = 0 := by ext <;> simp [← hy0_zero]
            exact hv0 ▸ hasDerivWithinAt_const t (Ici 0) (q 0)⟩)
          rfl
      intro t ht
      rw [hconst ht]
      exact hR0
    · intro t ht
      by_contra hnot
      have hRt_ge : 1 ≤ sirEffReprod f γ (q t) := not_lt.mp hnot
      have hR_cont : ContinuousOn (fun s ↦ sirEffReprod f γ (q s)) (Icc 0 t) := by
        have hqc := hq.continuousOn.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
        have hxc := continuous_fst.comp_continuousOn hqc
        have hyc := (continuous_fst.comp continuous_snd).comp_continuousOn hqc
        exact (hxc.mul (hf.continuous.comp_continuousOn (hxc.prodMk hyc))).div_const γ
      let S : Set ℝ := {s ∈ Icc 0 t | 1 ≤ sirEffReprod f γ (q s)}
      have hS_closed : IsClosed S := hR_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let tStar : ℝ := sInf S
      have htStar_mem : tStar ∈ S :=
        hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hRt_ge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
      have htStar_pos : 0 < tStar :=
        lt_of_le_of_ne htStar_mem.1.1 fun h0 ↦ by linarith [h0 ▸ htStar_mem.2]
      have hbefore : ∀ s ∈ Ico 0 tStar, sirEffReprod f γ (q s) < 1 := fun s hs ↦ by
        by_contra hge
        exact (not_le_of_gt hs.2)
          (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, not_lt.mp hge⟩)
      have hRtStar_le : sirEffReprod f γ (q tStar) ≤ 1 := by
        have hlim : Tendsto (fun s ↦ sirEffReprod f γ (q s)) (𝓝[<] tStar)
            (𝓝 (sirEffReprod f γ (q tStar))) :=
          (hR_cont tStar htStar_mem.1).mono_left <| nhdsWithin_le_of_mem <|
            mem_of_superset (Ioo_mem_nhdsLT htStar_pos) fun s hs ↦
              ⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩
        exact le_of_tendsto hlim <| mem_of_superset (Ioo_mem_nhdsLT htStar_pos) fun s hs ↦
          (hbefore s ⟨hs.1.le, hs.2⟩).le
      have hRtStar_eq : sirEffReprod f γ (q tStar) = 1 := le_antisymm hRtStar_le htStar_mem.2
      obtain ⟨R', hR'_neg, hR_deriv⟩ :=
        exists_hasDerivAt_sirEffReprod_neg_at_unit hγ hf hfx hq htStar_pos
          (hmem tStar htStar_mem.1.1)
          (fst_pos_of_init_pos hf.continuous hx0_pos hq tStar htStar_mem.1.1)
          (snd_fst_pos_of_init_pos hf.continuous hy0_pos hq tStar htStar_mem.1.1)
          hRtStar_eq
      have hslope : Tendsto (slope (fun s ↦ sirEffReprod f γ (q s)) tStar) (𝓝[<] tStar) (𝓝 R') :=
        (hasDerivAt_iff_tendsto_slope.mp hR_deriv).mono_left
          (nhdsWithin_mono tStar fun _ hr ↦ ne_of_lt hr)
      obtain ⟨s, hs_slope, hs_Ioo⟩ :=
        ((hslope.eventually (Iio_mem_nhds hR'_neg)).and (Ioo_mem_nhdsLT htStar_pos)).exists
      have hRs_lt : sirEffReprod f γ (q s) < 1 := hbefore s ⟨hs_Ioo.1.le, hs_Ioo.2⟩
      rw [slope_def_field, hRtStar_eq] at hs_slope
      have hslope_pos : 0 < (sirEffReprod f γ (q s) - 1) / (s - tStar) :=
        div_pos_of_neg_of_neg (by linarith) (by linarith [hs_Ioo.2])
      linarith

/-- **Forward invariance of the subthreshold region `{R < 1}`** under strict susceptible
monotonicity `0 < ∂f/∂x` on `sirSimplex`. -/
theorem sirEffReprod_lt_one {f : ℝ × ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf : ContDiff ℝ 1 f)
    (hfx : ∀ p ∈ sirSimplex, 0 < deriv (fun u ↦ f (u, p.2.1)) p.1)
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q 0 ∈ sirSimplex) (hq : IsSIRModifiedSolFrom f γ 0 q)
    (hR0 : sirEffReprod f γ (q 0) < 1) :
    ∀ t ∈ Ici (0 : ℝ), sirEffReprod f γ (q t) < 1 :=
  sirEffReprod_lt_one_of_nonneg_deriv hγ hf (fun p hp ↦ (hfx p hp).le) hq0 hq hR0

/-- **Subthreshold epidemic regime under weak susceptible monotonicity** (`0 ≤ ∂f/∂x` and
`0 ≤ f` on `sirSimplex`): if `sirEffReprod f γ (q 0) < 1`, then the infected fraction
`t ↦ (q t).2.1` is nonincreasing on `[0, ∞)`, strictly decreasing whenever `0 < (q 0).2.1`, and
converges to `0` as `t → ∞`. -/
theorem sirModified_subthreshold_of_nonneg_deriv {f : ℝ × ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf : ContDiff ℝ 1 f) (hf_nonneg : ∀ p ∈ sirSimplex, 0 ≤ f (p.1, p.2.1))
    (hfx : ∀ p ∈ sirSimplex, 0 ≤ deriv (fun u ↦ f (u, p.2.1)) p.1)
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q 0 ∈ sirSimplex) (hq : IsSIRModifiedSolFrom f γ 0 q)
    (hR0 : sirEffReprod f γ (q 0) < 1) :
    AntitoneOn (fun t ↦ (q t).2.1) (Ici 0) ∧
      (0 < (q 0).2.1 → StrictAntiOn (fun t ↦ (q t).2.1) (Ici 0)) ∧
      Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) := by
  have hmem := mem_sirSimplex_of_isSIRModifiedSolFrom hγ.le hf.continuous hq0 hq
  have hR_lt := sirEffReprod_lt_one_of_nonneg_deriv hγ hf hfx hq0 hq hR0
  have hy_cont : ContinuousOn (fun t ↦ (q t).2.1) (Ici 0) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hq.continuousOn
  have hstrict : 0 < (q 0).2.1 → StrictAntiOn (fun t ↦ (q t).2.1) (Ici 0) := fun hy0 ↦ by
    have hy_pos := snd_fst_pos_of_init_pos hf.continuous hy0 hq
    refine strictAntiOn_Ici_of_hasDerivAt_neg hy_cont
      (fun _ ht ↦ hasDerivAt_snd_fst (hq.hasDerivAt_of_gt ht)) fun t ht ↦ ?_
    have hRt : (q t).1 * f ((q t).1, (q t).2.1) < γ := (div_lt_one hγ).mp (hR_lt t ht.le)
    have hyt : 0 < (q t).2.1 := hy_pos t ht.le
    simp only [sirModifiedField_snd_fst]
    nlinarith
  have hanti : AntitoneOn (fun t ↦ (q t).2.1) (Ici 0) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos hy_cont
      (fun _ ht ↦ hasDerivAt_snd_fst (hq.hasDerivAt_of_gt ht)) fun t ht ↦ ?_
    have hRt : (q t).1 * f ((q t).1, (q t).2.1) < γ := (div_lt_one hγ).mp (hR_lt t ht.le)
    have hyt : 0 ≤ (q t).2.1 := (hmem t ht.le).2.1
    simp only [sirModifiedField_snd_fst]
    nlinarith
  exact ⟨hanti, hstrict,
    tendsto_snd_fst_zero_of_isSIRModifiedSolFrom hγ hf.continuous hf_nonneg hq0 hq⟩

/-- **Subthreshold epidemic regime** (`sirEffReprod f γ (q 0) < 1`) under `0 < ∂f/∂x` on
`sirSimplex` and `0 ≤ f` on `ℝ × ℝ`. -/
theorem sirModified_subthreshold {f : ℝ × ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf : ContDiff ℝ 1 f) (hf_nonneg : ∀ x y, 0 ≤ f (x, y))
    (hfx : ∀ p ∈ sirSimplex, 0 < deriv (fun u ↦ f (u, p.2.1)) p.1)
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q 0 ∈ sirSimplex) (hq : IsSIRModifiedSolFrom f γ 0 q)
    (hR0 : sirEffReprod f γ (q 0) < 1) :
    AntitoneOn (fun t ↦ (q t).2.1) (Ici 0) ∧
      (0 < (q 0).2.1 → StrictAntiOn (fun t ↦ (q t).2.1) (Ici 0)) ∧
      Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) :=
  sirModified_subthreshold_of_nonneg_deriv hγ hf (fun p _ ↦ hf_nonneg p.1 p.2.1)
    (fun p hp ↦ (hfx p hp).le) hq0 hq hR0

/-- **Superthreshold epidemic outbreak regime under weak susceptible monotonicity** (`0 ≤ ∂f/∂x`
and `0 ≤ f` on `sirSimplex`): if `1 < sirEffReprod f γ (q 0)` and `0 < (q 0).2.1`, then there
exists a peak time `tStar > 0` with `sirEffReprod f γ (q tStar) = 1` such that `t ↦ (q t).2.1` is
strictly increasing on `[0, tStar]`, strictly decreasing on `[tStar, ∞)`, and converges to `0` as
`t → ∞`. -/
theorem sirModified_superthreshold_of_nonneg_deriv {f : ℝ × ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf : ContDiff ℝ 1 f) (hf_nonneg : ∀ p ∈ sirSimplex, 0 ≤ f (p.1, p.2.1))
    (hfx : ∀ p ∈ sirSimplex, 0 ≤ deriv (fun u ↦ f (u, p.2.1)) p.1)
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q 0 ∈ sirSimplex) (hq : IsSIRModifiedSolFrom f γ 0 q)
    (hR0 : 1 < sirEffReprod f γ (q 0)) (hy0 : 0 < (q 0).2.1) :
    ∃ tStar > 0,
      StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 tStar) ∧
      MonotoneOn (fun t ↦ (q t).2.1) (Icc 0 tStar) ∧
      StrictAntiOn (fun t ↦ (q t).2.1) (Ici tStar) ∧
      AntitoneOn (fun t ↦ (q t).2.1) (Ici tStar) ∧
      sirEffReprod f γ (q tStar) = 1 ∧
      Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) := by
  have hmem := mem_sirSimplex_of_isSIRModifiedSolFrom hγ.le hf.continuous hq0 hq
  have hy_pos := snd_fst_pos_of_init_pos hf.continuous hy0 hq
  have hx0_pos : 0 < (q 0).1 := by
    have hxf0 : γ < (q 0).1 * f ((q 0).1, (q 0).2.1) := (one_lt_div hγ).mp hR0
    exact pos_of_mul_pos_left (hγ.trans hxf0) (hf_nonneg (q 0) hq0)
  have hx_pos := fst_pos_of_init_pos hf.continuous hx0_pos hq
  have hy_tend := tendsto_snd_fst_zero_of_isSIRModifiedSolFrom hγ hf.continuous hf_nonneg hq0 hq
  have hy_cont : ContinuousOn (fun t ↦ (q t).2.1) (Ici 0) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hq.continuousOn
  have hR_cont : ContinuousOn (fun t ↦ sirEffReprod f γ (q t)) (Ici 0) := by
    have hxc := continuous_fst.comp_continuousOn hq.continuousOn
    exact (hxc.mul (hf.continuous.comp_continuousOn (hxc.prodMk hy_cont))).div_const γ
  have hexists_lt : ∃ T > 0, sirEffReprod f γ (q T) < 1 := by
    by_contra hnone
    push Not at hnone
    have hR_ge : ∀ t ∈ Ici (0 : ℝ), 1 ≤ sirEffReprod f γ (q t) := fun t ht ↦ by
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with hEq | hgt
      · exact hEq ▸ hR0.le
      · exact hnone t hgt
    have hy_mono : MonotoneOn (fun t ↦ (q t).2.1) (Ici 0) :=
      monotoneOn_Ici_of_hasDerivAt_nonneg hy_cont
        (fun _ ht ↦ hasDerivAt_snd_fst (hq.hasDerivAt_of_gt ht)) fun t ht ↦ by
          have hxf : 1 * γ ≤ (q t).1 * f ((q t).1, (q t).2.1) :=
            (le_div_iff₀ hγ).mp (hR_ge t ht.le)
          have hyt : 0 ≤ (q t).2.1 := (hy_pos t ht.le).le
          simp only [sirModifiedField_snd_fst]
          nlinarith
    have h0_ge : (q 0).2.1 ≤ 0 :=
      ge_of_tendsto hy_tend (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hy_mono le_rfl ht ht)
    linarith
  obtain ⟨T, hT_pos, hRT_lt⟩ := hexists_lt
  let S : Set ℝ := {s ∈ Icc 0 T | sirEffReprod f γ (q s) ≤ 1}
  have hS_closed : IsClosed S :=
    (hR_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tStar : ℝ := sInf S
  have htStar_mem : tStar ∈ S :=
    hS_closed.csInf_mem ⟨T, ⟨hT_pos.le, le_rfl⟩, hRT_lt.le⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have htStar_pos : 0 < tStar :=
    lt_of_le_of_ne htStar_mem.1.1 fun h0 ↦ by linarith [h0 ▸ htStar_mem.2]
  have hgt_before : ∀ s ∈ Ico 0 tStar, 1 < sirEffReprod f γ (q s) := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, not_lt.mp hle⟩)
  have hRtStar_ge : 1 ≤ sirEffReprod f γ (q tStar) := by
    have hlim : Tendsto (fun s ↦ sirEffReprod f γ (q s)) (𝓝[<] tStar)
        (𝓝 (sirEffReprod f γ (q tStar))) :=
      (hR_cont tStar htStar_mem.1.1).mono_left <| nhdsWithin_le_of_mem <|
        mem_of_superset (Ioo_mem_nhdsLT htStar_pos) fun s hs ↦ hs.1.le
    exact ge_of_tendsto hlim <| mem_of_superset (Ioo_mem_nhdsLT htStar_pos) fun s hs ↦
      (hgt_before s ⟨hs.1.le, hs.2⟩).le
  have hRtStar_eq : sirEffReprod f γ (q tStar) = 1 := le_antisymm htStar_mem.2 hRtStar_ge
  have hsmono : StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 tStar) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (hy_cont.mono Icc_subset_Ici_self)
      (fun _ hs ↦ hasDerivAt_snd_fst (hq.hasDerivAt_of_gt hs.1)) fun s hs ↦ by
        have hRs : γ < (q s).1 * f ((q s).1, (q s).2.1) :=
          (one_lt_div hγ).mp (hgt_before s ⟨hs.1.le, hs.2⟩)
        have hys : 0 < (q s).2.1 := hy_pos s hs.1.le
        simp only [sirModifiedField_snd_fst]
        nlinarith
  obtain ⟨R', hR'_neg, hR_deriv⟩ :=
    exists_hasDerivAt_sirEffReprod_neg_at_unit hγ hf hfx hq htStar_pos
      (hmem tStar htStar_mem.1.1) (hx_pos tStar htStar_mem.1.1) (hy_pos tStar htStar_mem.1.1)
      hRtStar_eq
  have hR_after : ∀ t > tStar, sirEffReprod f γ (q t) < 1 := by
    intro t ht
    have hslope : Tendsto (slope (fun s ↦ sirEffReprod f γ (q s)) tStar) (𝓝[>] tStar) (𝓝 R') :=
      (hasDerivAt_iff_tendsto_slope.mp hR_deriv).mono_left
        (nhdsWithin_mono tStar fun _ hr ↦ ne_of_gt hr)
    obtain ⟨s, hs_slope, hs_Ioo⟩ :=
      ((hslope.eventually (Iio_mem_nhds hR'_neg)).and (Ioo_mem_nhdsGT ht)).exists
    rw [slope_def_field, hRtStar_eq] at hs_slope
    have hds_pos : 0 < s - tStar := sub_pos.mpr hs_Ioo.1
    have hRs_lt : sirEffReprod f γ (q s) < 1 := by
      have hmul := mul_neg_of_neg_of_pos hs_slope hds_pos
      rw [div_mul_cancel₀ _ hds_pos.ne'] at hmul
      linarith
    have hs_nn : 0 ≤ s := (htStar_pos.trans hs_Ioo.1).le
    have hshift := sirEffReprod_lt_one_of_nonneg_deriv hγ hf hfx
      (q := fun u ↦ q (s + u))
      (by simpa using hmem s hs_nn)
      (hq.mono_from hs_nn).reanchor_zero
      (by simpa using hRs_lt) (t - s) (sub_nonneg.mpr hs_Ioo.2.le)
    simpa only [add_sub_cancel] using hshift
  have hsanti : StrictAntiOn (fun t ↦ (q t).2.1) (Ici tStar) :=
    strictAntiOn_Ici_of_hasDerivAt_neg (hy_cont.mono (Ici_subset_Ici.mpr htStar_pos.le))
      (fun _ ht ↦ hasDerivAt_snd_fst (hq.hasDerivAt_of_gt (htStar_pos.trans ht))) fun t ht ↦ by
        have hRt : (q t).1 * f ((q t).1, (q t).2.1) < γ := (div_lt_one hγ).mp (hR_after t ht)
        have hyt : 0 < (q t).2.1 := hy_pos t (htStar_pos.trans ht).le
        simp only [sirModifiedField_snd_fst]
        nlinarith
  exact ⟨tStar, htStar_pos, hsmono, hsmono.monotoneOn, hsanti, hsanti.antitoneOn, hRtStar_eq,
    hy_tend⟩

/-- **Superthreshold epidemic outbreak regime** (`1 < sirEffReprod f γ (q 0)` and `0 < (q 0).2.1`)
under `0 < ∂f/∂x` on `sirSimplex` and `0 ≤ f` on `ℝ × ℝ`. -/
theorem sirModified_superthreshold {f : ℝ × ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf : ContDiff ℝ 1 f) (hf_nonneg : ∀ x y, 0 ≤ f (x, y))
    (hfx : ∀ p ∈ sirSimplex, 0 < deriv (fun u ↦ f (u, p.2.1)) p.1)
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q 0 ∈ sirSimplex) (hq : IsSIRModifiedSolFrom f γ 0 q)
    (hR0 : 1 < sirEffReprod f γ (q 0)) (hy0 : 0 < (q 0).2.1) :
    ∃ tStar > 0,
      StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 tStar) ∧
      MonotoneOn (fun t ↦ (q t).2.1) (Icc 0 tStar) ∧
      StrictAntiOn (fun t ↦ (q t).2.1) (Ici tStar) ∧
      AntitoneOn (fun t ↦ (q t).2.1) (Ici tStar) ∧
      sirEffReprod f γ (q tStar) = 1 ∧
      Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) :=
  sirModified_superthreshold_of_nonneg_deriv hγ hf (fun p _ ↦ hf_nonneg p.1 p.2.1)
    (fun p hp ↦ (hfx p hp).le) hq0 hq hR0 hy0

/-! ### 2. Classical SIR Motion Invariant, Orbit Manifold, Peak Infection, and Asymptotic Limit -/

/-- Classical SIR **motion invariant** `Γ(x, y, z) = ρ * log x + z` with `ρ = γ / β`. -/
noncomputable def sirMotionInvariant (ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ρ * Real.log p.1 + p.2.2

/-- Defining equality for `sirMotionInvariant`. -/
theorem sirMotionInvariant_def (ρ : ℝ) (p : ℝ × ℝ × ℝ) :
    sirMotionInvariant ρ p = ρ * Real.log p.1 + p.2.2 :=
  rfl

@[simp, grind =]
theorem sirMotionInvariant_apply (ρ : ℝ) (p : ℝ × ℝ × ℝ) :
    sirMotionInvariant ρ p = ρ * Real.log p.1 + p.2.2 :=
  rfl

/-- On `sirSimplex`, `sirMotionInvariant ρ p` equals `ρ * log p.1 - p.1 + 1 - p.2.1`. -/
theorem sirMotionInvariant_eq_of_mem_sirSimplex (ρ : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ sirSimplex) :
    sirMotionInvariant ρ p = ρ * Real.log p.1 - p.1 + 1 - p.2.1 := by
  simp only [sirMotionInvariant_apply]
  linarith [hp.2.2.2]

/-- **Conservation of the classical SIR motion invariant** from an arbitrary initial time `t₀`:
for `0 < β`, `0 < γ`, `q t₀ ∈ sirSimplex`, and `0 < (q t₀).1`, any solution of the classical
`β`-SIR system on `[t₀, ∞)` remains in `sirSimplex` with `0 < (q t).1` and constant
`sirMotionInvariant (γ / β) (q t) = sirMotionInvariant (γ / β) (q t₀)`. -/
theorem sirMotionInvariant_eq_const {β γ t₀ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex) (hx0 : 0 < (q t₀).1)
    (hq : IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀ q) :
    ∀ t ∈ Ici t₀,
      q t ∈ sirSimplex ∧
      0 < (q t).1 ∧
      sirMotionInvariant (γ / β) (q t) = sirMotionInvariant (γ / β) (q t₀) := by
  have hmem := mem_sirSimplex_of_isSIRModifiedSolFrom hγ.le continuous_const hq0 hq
  have hx_pos := fst_pos_of_init_pos continuous_const hx0 hq
  have hconst : ∀ t ∈ Ici t₀,
      sirMotionInvariant (γ / β) (q t) = sirMotionInvariant (γ / β) (q t₀) := by
    refine eq_const_on_Ici_of_hasDerivWithinAt_zero fun s hs ↦ ?_
    have hlog_d := (hasDerivWithinAt_fst (hq s hs)).log (hx_pos s hs).ne'
    have hd := (hlog_d.const_mul (γ / β)).add (hasDerivWithinAt_snd_snd (hq s hs))
    refine hd.congr_deriv ?_
    have hxs_ne : (q s).1 ≠ 0 := (hx_pos s hs).ne'
    have hβ_ne : β ≠ 0 := hβ.ne'
    simp only [sirModifiedField_fst, sirModifiedField_snd_snd]
    field_simp [hxs_ne, hβ_ne]
    ring
  exact fun t ht ↦ ⟨hmem t ht, hx_pos t ht, hconst t ht⟩

/-- **Classical SIR orbit manifold equation** for initial condition `(1 - ε, ε, 0)` with
`0 ≤ ε < 1`: for all `t ≥ 0`, `q t ∈ sirSimplex`, `0 < (q t).1`, and
`(q t).2.1 = 1 - (q t).1 + (γ / β) * log (q t).1 - (γ / β) * log (1 - ε)`. -/
theorem sirClassical_orbit_eq {β γ ε : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q 0 = (1 - ε, ε, 0))
    (hq : IsSIRModifiedSolFrom (fun _ ↦ β) γ 0 q) :
    ∀ t ∈ Ici (0 : ℝ),
      q t ∈ sirSimplex ∧
      0 < (q t).1 ∧
      (q t).2.1 = 1 - (q t).1 + (γ / β) * Real.log (q t).1 - (γ / β) * Real.log (1 - ε) := by
  have hp0 : q 0 ∈ sirSimplex := by
    rw [hq0, mem_sirSimplex_iff]
    exact ⟨by linarith, hε0, le_rfl, by ring⟩
  have hx0 : 0 < (q 0).1 := by rw [hq0]; linarith
  have hinv := sirMotionInvariant_eq_const hβ hγ hp0 hx0 hq
  intro t ht
  obtain ⟨hqt, hxt, heq⟩ := hinv t ht
  rw [sirMotionInvariant_eq_of_mem_sirSimplex (γ / β) hqt, hq0, sirMotionInvariant_apply] at heq
  exact ⟨hqt, hxt, by linarith⟩

/-- Classical SIR **peak infection formula** `M(ε, ρ) = 1 - ρ + ρ * log ρ - ρ * log (1 - ε)`. -/
noncomputable def sirPeakInfection (ε ρ : ℝ) : ℝ :=
  1 - ρ + ρ * Real.log ρ - ρ * Real.log (1 - ε)

/-- Defining equality for `sirPeakInfection`. -/
theorem sirPeakInfection_def (ε ρ : ℝ) :
    sirPeakInfection ε ρ = 1 - ρ + ρ * Real.log ρ - ρ * Real.log (1 - ε) :=
  rfl

@[simp, grind =]
theorem sirPeakInfection_apply (ε ρ : ℝ) :
    sirPeakInfection ε ρ = 1 - ρ + ρ * Real.log ρ - ρ * Real.log (1 - ε) :=
  rfl

/-- **Classical SIR peak characterization from an arbitrary initial time `t₀` and state
`q t₀ ∈ sirSimplex`** when `0 < (q t₀).2.1` and `γ / β < (q t₀).1`. -/
theorem sirClassical_peak_of_init {β γ t₀ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex) (hy0 : 0 < (q t₀).2.1)
    (hx0 : γ / β < (q t₀).1) (hq : IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀ q) :
    ∃ tStar > t₀,
      (q tStar).1 = γ / β ∧
      (q tStar).2.1 =
        1 - γ / β + (γ / β) * Real.log (γ / β) - sirMotionInvariant (γ / β) (q t₀) ∧
      StrictMonoOn (fun t ↦ (q t).2.1) (Icc t₀ tStar) ∧
      StrictAntiOn (fun t ↦ (q t).2.1) (Ici tStar) ∧
      StrictAntiOn (fun t ↦ (q t).1) (Ici t₀) ∧
      IsGreatest ((fun t ↦ (q t).2.1) '' Ici t₀) (q tStar).2.1 ∧
      Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) := by
  have hx0_pos : 0 < (q t₀).1 := (div_pos hγ hβ).trans hx0
  have hR0 : 1 < sirEffReprod (fun _ ↦ β) γ (q t₀) := by
    rw [sirEffReprod_apply, one_lt_div hγ]
    exact (div_lt_iff₀ hβ).mp hx0
  obtain ⟨uStar, huStar_pos, hsmono_u, -, hsanti_u, -, hRuStar, -⟩ :=
    sirModified_superthreshold_of_nonneg_deriv hγ contDiff_const (fun _ _ ↦ hβ.le)
      (fun _ _ ↦ by simp) (by simpa using hq0) hq.reanchor_zero (by simpa using hR0)
      (by simpa using hy0)
  let tStar : ℝ := t₀ + uStar
  have htStar_gt : t₀ < tStar := by dsimp [tStar]; linarith
  have hxtStar : (q tStar).1 = γ / β :=
    eq_div_of_mul_eq hβ.ne' ((div_eq_one_iff_eq hγ.ne').mp hRuStar)
  have hinv := sirMotionInvariant_eq_const hβ hγ hq0 hx0_pos hq tStar htStar_gt.le
  have hytStar : (q tStar).2.1 =
      1 - γ / β + (γ / β) * Real.log (γ / β) - sirMotionInvariant (γ / β) (q t₀) := by
    have heq := hinv.2.2
    rw [sirMotionInvariant_eq_of_mem_sirSimplex (γ / β) hinv.1, hxtStar] at heq
    linarith
  have hsmono : StrictMonoOn (fun t ↦ (q t).2.1) (Icc t₀ tStar) := fun a ha b hb hab ↦ by
    have ha' : a - t₀ ∈ Icc 0 uStar := ⟨by linarith [ha.1], by dsimp [tStar] at ha; linarith [ha.2]⟩
    have hb' : b - t₀ ∈ Icc 0 uStar := ⟨by linarith [hb.1], by dsimp [tStar] at hb; linarith [hb.2]⟩
    simpa only [add_sub_cancel] using hsmono_u ha' hb' (by linarith)
  have hsanti : StrictAntiOn (fun t ↦ (q t).2.1) (Ici tStar) := fun a ha b hb hab ↦ by
    have ha' : a - t₀ ∈ Ici uStar := by dsimp [tStar] at ha; exact le_sub_iff_add_le'.mpr ha
    have hb' : b - t₀ ∈ Ici uStar := by dsimp [tStar] at hb; exact le_sub_iff_add_le'.mpr hb
    simpa only [add_sub_cancel] using hsanti_u ha' hb' (by linarith)
  have hgreat : IsGreatest ((fun t ↦ (q t).2.1) '' Ici t₀) (q tStar).2.1 := by
    refine ⟨⟨tStar, htStar_gt.le, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total t tStar with hle | hge
    · exact hsmono.monotoneOn ⟨ht, hle⟩ ⟨htStar_gt.le, le_rfl⟩ hle
    · exact hsanti.antitoneOn le_rfl hge hge
  exact ⟨tStar, htStar_gt, hxtStar, hytStar, hsmono, hsanti,
    strictAntiOn_fst_of_pos hγ.le continuous_const (fun _ _ ↦ hβ) hq0 hx0_pos hy0 hq, hgreat,
    tendsto_snd_fst_zero_of_isSIRModifiedSolFrom hγ continuous_const (fun _ _ ↦ hβ.le) hq0 hq⟩

/-- **Classical SIR peak infection formula for initial condition `(1 - ε, ε, 0)`**: when `0 < β`,
`0 < γ`, `0 < ε`, and `1 < (1 - ε) / (γ / β)`, the maximum infected fraction equals
`sirPeakInfection ε (γ / β)` and is attained at a unique peak time `tStar > 0` where
`(q tStar).1 = γ / β`. -/
theorem sirClassical_peak_eq_sirPeakInfection {β γ ε : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hε : 0 < ε) (hR0 : 1 < (1 - ε) / (γ / β))
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q 0 = (1 - ε, ε, 0))
    (hq : IsSIRModifiedSolFrom (fun _ ↦ β) γ 0 q) :
    ∃ tStar > 0,
      (q tStar).1 = γ / β ∧
      (q tStar).2.1 = sirPeakInfection ε (γ / β) ∧
      StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 tStar) ∧
      StrictAntiOn (fun t ↦ (q t).2.1) (Ici tStar) ∧
      StrictAntiOn (fun t ↦ (q t).1) (Ici 0) ∧
      IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0) (sirPeakInfection ε (γ / β)) := by
  have hρ_pos : 0 < γ / β := div_pos hγ hβ
  have hρ_lt : γ / β < 1 - ε := (one_lt_div hρ_pos).mp hR0
  have hp0 : q 0 ∈ sirSimplex := by
    rw [hq0, mem_sirSimplex_iff]
    exact ⟨by dsimp; linarith, hε.le, le_rfl, by dsimp; ring⟩
  obtain ⟨tStar, htStar, hxtStar, hytStar, hsmono, hsanti, hx_santi, hgreat, -⟩ :=
    sirClassical_peak_of_init hβ hγ hp0 (by rw [hq0]; exact hε) (by rw [hq0]; exact hρ_lt) hq
  have hytStar_eq : (q tStar).2.1 = sirPeakInfection ε (γ / β) := by
    rw [hytStar, hq0, sirMotionInvariant_apply, sirPeakInfection_apply]
    ring
  exact ⟨tStar, htStar, hxtStar, hytStar_eq, hsmono, hsanti, hx_santi, hytStar_eq ▸ hgreat⟩

/-- **Asymptotic susceptible limit bound in the classical SIR model**: if `0 < β`, `0 < γ`,
`q t₀ ∈ sirSimplex`, `0 < (q t₀).1`, and `0 < (q t₀).2.1`, then `(q t).1` converges as
`t → ∞` to a limit `xInf` satisfying `0 < xInf < γ / β`. -/
theorem sirClassical_tendsto_fst_lt_rho {β γ t₀ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex) (hx0 : 0 < (q t₀).1) (hy0 : 0 < (q t₀).2.1)
    (hq : IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀ q) :
    ∃ xInf : ℝ,
      0 < xInf ∧ xInf < γ / β ∧ Tendsto (fun t ↦ (q t).1) atTop (𝓝 xInf) := by
  obtain ⟨xInf, zInf, -, -, -, hlim⟩ :=
    exists_tendsto_atTop_of_isSIRModifiedSolFrom hγ continuous_const (fun _ _ ↦ hβ.le) hq0 hq
  have hx_lim : Tendsto (fun t ↦ (q t).1) atTop (𝓝 xInf) :=
    (continuous_fst.tendsto (xInf, 0, zInf)).comp hlim
  have hy_lim : Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) :=
    ((continuous_fst.comp continuous_snd).tendsto (xInf, 0, zInf)).comp hlim
  have hinv := sirMotionInvariant_eq_const hβ hγ hq0 hx0 hq
  have hρ_pos : 0 < γ / β := div_pos hγ hβ
  let C : ℝ := sirMotionInvariant (γ / β) (q t₀)
  have hx_lower : ∀ t ≥ t₀, Real.exp ((C - 1) / (γ / β)) ≤ (q t).1 := by
    intro t ht
    obtain ⟨hqt, hxt, heq⟩ := hinv t ht
    have hz_le : (q t).2.2 ≤ 1 := snd_snd_le_one_of_mem_sirSimplex hqt
    have hlog_ge : (C - 1) / (γ / β) ≤ Real.log (q t).1 := by
      rw [div_le_iff₀ hρ_pos]
      have h1 : (γ / β) * Real.log (q t).1 + (q t).2.2 = C := heq
      linarith
    exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log hxt)
  have hxInf_pos : 0 < xInf :=
    (Real.exp_pos ((C - 1) / (γ / β))).trans_le
      (ge_of_tendsto hx_lim (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hx_lower t ht))
  have hx_santi : StrictAntiOn (fun t ↦ (q t).1) (Ici t₀) :=
    strictAntiOn_fst_of_pos hγ.le continuous_const (fun _ _ ↦ hβ) hq0 hx0 hy0 hq
  have hxInf_lt_all : ∀ t ≥ t₀, xInf < (q t).1 := by
    intro t ht
    have ht1 : t + 1 ∈ Ici t₀ := mem_Ici.mpr (by linarith)
    have hle : xInf ≤ (q (t + 1)).1 :=
      le_of_tendsto hx_lim (eventually_ge_atTop (t + 1) |>.mono fun s hs ↦
        hx_santi.antitoneOn ht1 (mem_Ici.mpr (by linarith)) hs)
    exact hle.trans_lt (hx_santi ht ht1 (by linarith))
  have hxInf_lt_rho : xInf < γ / β := by
    by_contra hge
    have hρ_le : γ / β ≤ xInf := not_lt.mp hge
    have hy_pos := snd_fst_pos_of_init_pos continuous_const hy0 hq
    have hy_mono : MonotoneOn (fun t ↦ (q t).2.1) (Ici t₀) :=
      monotoneOn_Ici_of_hasDerivAt_nonneg
        ((continuous_fst.comp continuous_snd).comp_continuousOn hq.continuousOn)
        (fun _ ht ↦ hasDerivAt_snd_fst (hq.hasDerivAt_of_gt ht)) fun t ht ↦ by
          have hβx : γ < (q t).1 * β := (div_lt_iff₀ hβ).mp (hρ_le.trans_lt (hxInf_lt_all t ht.le))
          have hyt : 0 ≤ (q t).2.1 := (hy_pos t ht.le).le
          simp only [sirModifiedField_snd_fst]
          nlinarith
    have h0_ge : (q t₀).2.1 ≤ 0 :=
      ge_of_tendsto hy_lim (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hy_mono le_rfl ht ht)
    linarith
  exact ⟨xInf, hxInf_pos, hxInf_lt_rho, hx_lim⟩

/-! ### 3. Concrete Intended-Domain Witnesses -/

/-- **Intended-domain joint satisfiability witnesses** on `sirSimplex` at initial state
`p₀ = (4 / 5, 1 / 5, 0)`:
1. For `f(x, y) = exp x` (`0 < ∂f/∂x = exp x` on `sirSimplex`), both the subthreshold regime
   (`γ = 3`) and the superthreshold outbreak regime (`γ = 1 / 2`) satisfy `sirEffReprod_lt_one`,
   `sirModified_subthreshold`, and `sirModified_superthreshold`.
2. For `f(x, y) = 1 - y` (`∂f/∂x = 0`, `0 ≤ f` on `sirSimplex`), both the subthreshold regime
   (`γ = 1`) and the superthreshold regime (`γ = 1 / 2`) satisfy
   `sirModified_subthreshold_of_nonneg_deriv` and `sirModified_superthreshold_of_nonneg_deriv`.
3. For `f(x, y) = (1 - y) ^ 2` (`∂f/∂x = 0`, `0 ≤ f` everywhere), the superthreshold regime
   (`γ = 1 / 2`) satisfies `sirModified_superthreshold_of_nonneg_deriv`. -/
theorem sirModified_intended_domain_witnesses :
    let p₀ : ℝ × ℝ × ℝ := (4 / 5, 1 / 5, 0)
    p₀ ∈ sirSimplex ∧
    (∃ qSub : ℝ → ℝ × ℝ × ℝ,
      qSub 0 = p₀ ∧
      IsSIRModifiedSolFrom (fun p ↦ Real.exp p.1) 3 0 qSub ∧
      (∀ t ∈ Ici (0 : ℝ), qSub t ∈ sirSimplex ∧
        sirEffReprod (fun p ↦ Real.exp p.1) 3 (qSub t) < 1) ∧
      StrictAntiOn (fun t ↦ (qSub t).2.1) (Ici 0) ∧
      Tendsto (fun t ↦ (qSub t).2.1) atTop (𝓝 0)) ∧
    (∃ (qSup : ℝ → ℝ × ℝ × ℝ) (tStar : ℝ),
      0 < tStar ∧
      qSup 0 = p₀ ∧
      IsSIRModifiedSolFrom (fun p ↦ Real.exp p.1) (1 / 2) 0 qSup ∧
      StrictMonoOn (fun t ↦ (qSup t).2.1) (Icc 0 tStar) ∧
      StrictAntiOn (fun t ↦ (qSup t).2.1) (Ici tStar) ∧
      sirEffReprod (fun p ↦ Real.exp p.1) (1 / 2) (qSup tStar) = 1 ∧
      Tendsto (fun t ↦ (qSup t).2.1) atTop (𝓝 0)) ∧
    (∃ qLinSub : ℝ → ℝ × ℝ × ℝ,
      qLinSub 0 = p₀ ∧
      IsSIRModifiedSolFrom (fun p ↦ 1 - p.2) 1 0 qLinSub ∧
      StrictAntiOn (fun t ↦ (qLinSub t).2.1) (Ici 0) ∧
      Tendsto (fun t ↦ (qLinSub t).2.1) atTop (𝓝 0)) ∧
    (∃ (qLinSup : ℝ → ℝ × ℝ × ℝ) (tStar : ℝ),
      0 < tStar ∧
      qLinSup 0 = p₀ ∧
      IsSIRModifiedSolFrom (fun p ↦ 1 - p.2) (1 / 2) 0 qLinSup ∧
      StrictMonoOn (fun t ↦ (qLinSup t).2.1) (Icc 0 tStar) ∧
      StrictAntiOn (fun t ↦ (qLinSup t).2.1) (Ici tStar) ∧
      sirEffReprod (fun p ↦ 1 - p.2) (1 / 2) (qLinSup tStar) = 1 ∧
      Tendsto (fun t ↦ (qLinSup t).2.1) atTop (𝓝 0)) ∧
    (∃ (qQuadSup : ℝ → ℝ × ℝ × ℝ) (tStar : ℝ),
      0 < tStar ∧
      qQuadSup 0 = p₀ ∧
      IsSIRModifiedSolFrom (fun p ↦ (1 - p.2) ^ 2) (1 / 2) 0 qQuadSup ∧
      StrictMonoOn (fun t ↦ (qQuadSup t).2.1) (Icc 0 tStar) ∧
      StrictAntiOn (fun t ↦ (qQuadSup t).2.1) (Ici tStar) ∧
      sirEffReprod (fun p ↦ (1 - p.2) ^ 2) (1 / 2) (qQuadSup tStar) = 1 ∧
      Tendsto (fun t ↦ (qQuadSup t).2.1) atTop (𝓝 0)) := by
  intro p₀
  have hp₀ : p₀ ∈ sirSimplex := by simp [p₀, mem_sirSimplex_iff]; norm_num
  have hf_exp : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Real.exp p.1) :=
    Real.contDiff_exp.comp contDiff_fst
  have hf_exp_nn : ∀ x y : ℝ, 0 ≤ Real.exp x := fun x _ ↦ (Real.exp_pos x).le
  have hfx_exp : ∀ p ∈ sirSimplex, 0 < deriv (fun u ↦ Real.exp u) p.1 := fun p _ ↦ by
    rw [Real.deriv_exp]; exact Real.exp_pos p.1
  have hf_lin : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ 1 - p.2) :=
    contDiff_const.sub contDiff_snd
  have hf_lin_nn : ∀ p ∈ sirSimplex, 0 ≤ 1 - p.2.1 := fun p hp ↦
    sub_nonneg.mpr (snd_fst_le_one_of_mem_sirSimplex hp)
  have hfx_lin : ∀ p ∈ sirSimplex, 0 ≤ deriv (fun _ : ℝ ↦ 1 - p.2.1) p.1 := fun _ _ ↦ by simp
  have hf_quad : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (1 - p.2) ^ 2) := hf_lin.pow 2
  have hf_quad_nn : ∀ p ∈ sirSimplex, 0 ≤ (1 - p.2.1) ^ 2 := fun _ _ ↦ sq_nonneg _
  have hfx_quad : ∀ p ∈ sirSimplex, 0 ≤ deriv (fun _ : ℝ ↦ (1 - p.2.1) ^ 2) p.1 := fun _ _ ↦ by simp
  refine ⟨hp₀, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨qSub, hq0, hq_mem, -, hq_sol, -⟩ :=
      existsUnique_sirModifiedSol (by norm_num : (0 : ℝ) < 3) hf_exp hp₀
    have hR0 : sirEffReprod (fun p : ℝ × ℝ ↦ Real.exp p.1) 3 (qSub 0) < 1 := by
      rw [hq0, sirEffReprod_apply]
      have h1 : (3 / 5 : ℝ) ≤ Real.exp (-(2 / 5 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(2 / 5 : ℝ))]
      have h2 : Real.exp (2 / 5 : ℝ) ≤ 5 / 3 := by
        have hprod : Real.exp (-(2 / 5 : ℝ)) * Real.exp (2 / 5 : ℝ) = 1 := by
          rw [← Real.exp_add]; simp
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 / 5 : ℝ)).le
        linarith
      have h3 : Real.exp (4 / 5 : ℝ) ≤ 25 / 9 := by
        have heq : (4 / 5 : ℝ) = 2 / 5 + 2 / 5 := by norm_num
        rw [heq, Real.exp_add]
        nlinarith [Real.exp_pos (2 / 5 : ℝ)]
      dsimp [p₀]
      linarith
    have hR_all := sirEffReprod_lt_one (by norm_num) hf_exp hfx_exp (hq0 ▸ hp₀) hq_sol hR0
    obtain ⟨-, hsanti, htend⟩ :=
      sirModified_subthreshold (by norm_num) hf_exp hf_exp_nn hfx_exp (hq0 ▸ hp₀) hq_sol hR0
    exact ⟨qSub, hq0, hq_sol, fun t ht ↦ ⟨hq_mem t ht, hR_all t ht⟩,
      hsanti (by rw [hq0]; norm_num [p₀]), htend⟩
  · obtain ⟨qSup, hq0, -, -, hq_sol, -⟩ :=
      existsUnique_sirModifiedSol (by norm_num : (0 : ℝ) < 1 / 2) hf_exp hp₀
    have hR0 : 1 < sirEffReprod (fun p : ℝ × ℝ ↦ Real.exp p.1) (1 / 2) (qSup 0) := by
      rw [hq0, sirEffReprod_apply]
      have hexp_ge : (9 / 5 : ℝ) ≤ Real.exp (4 / 5 : ℝ) := by
        linarith [Real.add_one_le_exp (4 / 5 : ℝ)]
      dsimp [p₀]
      linarith
    obtain ⟨tStar, htStar, hsmono, -, hsanti, -, hRtStar, htend⟩ :=
      sirModified_superthreshold (by norm_num) hf_exp hf_exp_nn hfx_exp (hq0 ▸ hp₀) hq_sol hR0
        (by rw [hq0]; norm_num [p₀])
    exact ⟨qSup, tStar, htStar, hq0, hq_sol, hsmono, hsanti, hRtStar, htend⟩
  · obtain ⟨qLinSub, hq0, -, -, hq_sol, -⟩ :=
      existsUnique_sirModifiedSol (by norm_num : (0 : ℝ) < 1) hf_lin hp₀
    have hR0 : sirEffReprod (fun p : ℝ × ℝ ↦ 1 - p.2) 1 (qLinSub 0) < 1 := by
      rw [hq0, sirEffReprod_apply]; norm_num [p₀]
    obtain ⟨-, hsanti, htend⟩ :=
      sirModified_subthreshold_of_nonneg_deriv (by norm_num) hf_lin hf_lin_nn hfx_lin
        (hq0 ▸ hp₀) hq_sol hR0
    exact ⟨qLinSub, hq0, hq_sol, hsanti (by rw [hq0]; norm_num [p₀]), htend⟩
  · obtain ⟨qLinSup, hq0, -, -, hq_sol, -⟩ :=
      existsUnique_sirModifiedSol (by norm_num : (0 : ℝ) < 1 / 2) hf_lin hp₀
    have hR0 : 1 < sirEffReprod (fun p : ℝ × ℝ ↦ 1 - p.2) (1 / 2) (qLinSup 0) := by
      rw [hq0, sirEffReprod_apply]; norm_num [p₀]
    obtain ⟨tStar, htStar, hsmono, -, hsanti, -, hRtStar, htend⟩ :=
      sirModified_superthreshold_of_nonneg_deriv (by norm_num) hf_lin hf_lin_nn hfx_lin
        (hq0 ▸ hp₀) hq_sol hR0 (by rw [hq0]; norm_num [p₀])
    exact ⟨qLinSup, tStar, htStar, hq0, hq_sol, hsmono, hsanti, hRtStar, htend⟩
  · obtain ⟨qQuadSup, hq0, -, -, hq_sol, -⟩ :=
      existsUnique_sirModifiedSol (by norm_num : (0 : ℝ) < 1 / 2) hf_quad hp₀
    have hR0 : 1 < sirEffReprod (fun p : ℝ × ℝ ↦ (1 - p.2) ^ 2) (1 / 2) (qQuadSup 0) := by
      rw [hq0, sirEffReprod_apply]; norm_num [p₀]
    obtain ⟨tStar, htStar, hsmono, -, hsanti, -, hRtStar, htend⟩ :=
      sirModified_superthreshold_of_nonneg_deriv (by norm_num) hf_quad hf_quad_nn hfx_quad
        (hq0 ▸ hp₀) hq_sol hR0 (by rw [hq0]; norm_num [p₀])
    exact ⟨qQuadSup, tStar, htStar, hq0, hq_sol, hsmono, hsanti, hRtStar, htend⟩

end Papers.arxiv_2105_01538
