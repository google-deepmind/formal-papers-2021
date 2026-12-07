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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Smooth Feedback-Controlled Scalar SIR Model: Simplex, Well-Posedness, and Asymptotics

Foundational dynamics of Section II ("A SIR model with general interaction term") of Alutto,
Como, and Fagnani (`arXiv:2105.01538v2`), studying the modified deterministic compartmental SIR
epidemic system on `ℝ × ℝ × ℝ` with state-dependent contact rate `f : ℝ × ℝ → ℝ` and constant
recovery rate `γ > 0`:
$$\dot{x} = -x y f(x, y), \qquad \dot{y} = x y f(x, y) - \gamma y, \qquad \dot{z} = \gamma y.$$

1. **Probability simplex, vector fields, and forward solutions**: `sirSimplex`,
   `sirModifiedField`, `sirClassicalField`, and `IsSIRModifiedSolFrom`.
2. **Global well-posedness, simplex invariance, sign preservation, and asymptotics**: total-mass
   conservation (`sum_eq_const_of_isSIRModifiedSolFrom`), integrating-factor sign invariance
   (`fst_eq_zero_of_init_eq_zero`, `fst_pos_of_init_pos`,
   `snd_fst_eq_zero_of_init_eq_zero`, `snd_fst_pos_of_init_pos`), forward simplex invariance
   global `C¹` forward existence and uniqueness (`existsUnique_sirModifiedSol`,
   `existsUnique_sirModifiedSolFrom`), coordinate monotonicity
   (`antitoneOn_fst_of_isSIRModifiedSolFrom`, `strictAntiOn_fst_of_pos`,
   `monotoneOn_snd_snd_of_isSIRModifiedSolFrom`), and large-time convergence
   (`exists_tendsto_atTop_of_isSIRModifiedSolFrom`, `tendsto_snd_fst_zero_of_isSIRModifiedSolFrom`).

## Main declarations

- `Papers.arxiv_2105_01538.sirSimplex`, `Papers.arxiv_2105_01538.convex_sirSimplex`,
  `Papers.arxiv_2105_01538.isClosed_sirSimplex`, `Papers.arxiv_2105_01538.isCompact_sirSimplex`,
  `Papers.arxiv_2105_01538.fst_le_one_of_mem_sirSimplex`,
  `Papers.arxiv_2105_01538.snd_fst_le_one_of_mem_sirSimplex`,
  `Papers.arxiv_2105_01538.snd_snd_le_one_of_mem_sirSimplex`.
- `Papers.arxiv_2105_01538.sirModifiedField`, `Papers.arxiv_2105_01538.sirClassicalField`,
  `Papers.arxiv_2105_01538.sirClassicalField_eq_sirModifiedField`,
  `Papers.arxiv_2105_01538.IsSIRModifiedSolFrom`,
  `Papers.arxiv_2105_01538.IsSIRModifiedSolFrom.continuousOn`,
  `Papers.arxiv_2105_01538.IsSIRModifiedSolFrom.hasDerivAt_of_gt`,
  `Papers.arxiv_2105_01538.IsSIRModifiedSolFrom.mono_from`,
  `Papers.arxiv_2105_01538.IsSIRModifiedSolFrom.shift`,
  `Papers.arxiv_2105_01538.isSIRModifiedSolFrom_of_hasDerivAt_Ioi`,
  `Papers.arxiv_2105_01538.isSIRModifiedSolFrom_const_iff_sirClassicalField`.
- `Papers.arxiv_2105_01538.sum_eq_const_of_isSIRModifiedSolFrom`,
  `Papers.arxiv_2105_01538.fst_eq_zero_of_init_eq_zero`,
  `Papers.arxiv_2105_01538.fst_pos_of_init_pos`,
  `Papers.arxiv_2105_01538.snd_fst_eq_zero_of_init_eq_zero`,
  `Papers.arxiv_2105_01538.snd_fst_pos_of_init_pos`,
  `Papers.arxiv_2105_01538.mem_sirSimplex_of_isSIRModifiedSolFrom`,
  `Papers.arxiv_2105_01538.existsUnique_sirModifiedSolFrom`,
  `Papers.arxiv_2105_01538.existsUnique_sirModifiedSol`,
  `Papers.arxiv_2105_01538.antitoneOn_fst_of_isSIRModifiedSolFrom`,
  `Papers.arxiv_2105_01538.strictAntiOn_fst_of_pos`,
  `Papers.arxiv_2105_01538.monotoneOn_snd_snd_of_isSIRModifiedSolFrom`,
  `Papers.arxiv_2105_01538.exists_tendsto_atTop_of_isSIRModifiedSolFrom`,
  `Papers.arxiv_2105_01538.tendsto_snd_fst_zero_of_isSIRModifiedSolFrom`.

## Source correspondence

- Source file: `SIR-nonlinear-CDC21-Giacomo.tex`, Section II
  (`\label{sec:2}`, lines 175–204):
  - `\label{eq:eq2}`: `sirModifiedField`, `IsSIRModifiedSolFrom`.
  - `\label{eq:eq0}`: `sirClassicalField`, `sirClassicalField_eq_sirModifiedField`,
    `isSIRModifiedSolFrom_const_iff_sirClassicalField`.
  - Simplex invariance, global well-posedness, coordinate monotonicity, and asymptotic extinction
    (lines 196–200): `sirSimplex`, `sum_eq_const_of_isSIRModifiedSolFrom`,
    `mem_sirSimplex_of_isSIRModifiedSolFrom`, `existsUnique_sirModifiedSolFrom`,
    `existsUnique_sirModifiedSol`, `antitoneOn_fst_of_isSIRModifiedSolFrom`,
    `monotoneOn_snd_snd_of_isSIRModifiedSolFrom`,
    `exists_tendsto_atTop_of_isSIRModifiedSolFrom`, `tendsto_snd_fst_zero_of_isSIRModifiedSolFrom`.

## Formalization Notes

None for the well-posedness and asymptotic results in this module; see `SmoothSIRThreshold.lean`
and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric ODE Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2105_01538

/-! ### 1. Simplex, Vector Fields, and Forward Solution Predicate -/

/-- The compartmental **SIR probability simplex**
`{(x, y, z) ∈ ℝ × ℝ × ℝ | 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1}`. -/
def sirSimplex : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 = 1}

/-- Defining equality for `sirSimplex`. -/
theorem sirSimplex_def :
    sirSimplex = {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 = 1} :=
  rfl

@[simp, grind =]
theorem mem_sirSimplex_iff {p : ℝ × ℝ × ℝ} :
    p ∈ sirSimplex ↔ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 = 1 :=
  Iff.rfl

/-- Every state in `sirSimplex` has susceptible fraction `p.1 ≤ 1`. -/
theorem fst_le_one_of_mem_sirSimplex {p : ℝ × ℝ × ℝ} (hp : p ∈ sirSimplex) : p.1 ≤ 1 := by
  linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]

/-- Every state in `sirSimplex` has infected fraction `p.2.1 ≤ 1`. -/
theorem snd_fst_le_one_of_mem_sirSimplex {p : ℝ × ℝ × ℝ} (hp : p ∈ sirSimplex) : p.2.1 ≤ 1 := by
  linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]

/-- Every state in `sirSimplex` has recovered fraction `p.2.2 ≤ 1`. -/
theorem snd_snd_le_one_of_mem_sirSimplex {p : ℝ × ℝ × ℝ} (hp : p ∈ sirSimplex) : p.2.2 ≤ 1 := by
  linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]

/-- The SIR probability simplex `sirSimplex` is convex over `ℝ`. -/
theorem convex_sirSimplex : Convex ℝ sirSimplex := by
  intro p hp q hq a b ha hb hab
  simp only [mem_sirSimplex_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1),
    add_nonneg (mul_nonneg ha hp.2.2.1) (mul_nonneg hb hq.2.2.1), ?_⟩
  nlinarith [hp.2.2.2, hq.2.2.2, hab]

/-- The SIR probability simplex `sirSimplex` is closed in `ℝ × ℝ × ℝ`. -/
theorem isClosed_sirSimplex : IsClosed sirSimplex := by
  have h1 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.1} := isClosed_Ici.preimage continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.2.1} :=
    isClosed_Ici.preimage (continuous_fst.comp continuous_snd)
  have h3 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} :=
    isClosed_Ici.preimage (continuous_snd.comp continuous_snd)
  have h4 : IsClosed {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 = 1} :=
    isClosed_eq
      ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
        (continuous_snd.comp continuous_snd))
      continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- The SIR probability simplex `sirSimplex` is compact in `ℝ × ℝ × ℝ`. -/
theorem isCompact_sirSimplex : IsCompact sirSimplex := by
  have hbox : IsCompact ((Icc (0 : ℝ) 1) ×ˢ ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine hbox.of_isClosed_subset isClosed_sirSimplex fun p hp ↦ ?_
  exact ⟨⟨hp.1, fst_le_one_of_mem_sirSimplex hp⟩,
    ⟨hp.2.1, snd_fst_le_one_of_mem_sirSimplex hp⟩,
    ⟨hp.2.2.1, snd_snd_le_one_of_mem_sirSimplex hp⟩⟩

/-- Vector field of the **modified scalar SIR epidemic model** with state-dependent contact rate
`f : ℝ × ℝ → ℝ` and recovery rate `γ : ℝ`:
`(x, y, z) ↦ (-x y f(x, y), x y f(x, y) - γ y, γ y)`. -/
def sirModifiedField (f : ℝ × ℝ → ℝ) (γ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-p.1 * p.2.1 * f (p.1, p.2.1), p.1 * p.2.1 * f (p.1, p.2.1) - γ * p.2.1, γ * p.2.1)

/-- Defining equality for `sirModifiedField`. -/
theorem sirModifiedField_def (f : ℝ × ℝ → ℝ) (γ : ℝ) (p : ℝ × ℝ × ℝ) :
    sirModifiedField f γ p =
      (-p.1 * p.2.1 * f (p.1, p.2.1), p.1 * p.2.1 * f (p.1, p.2.1) - γ * p.2.1, γ * p.2.1) :=
  rfl

@[simp, grind =]
theorem sirModifiedField_fst (f : ℝ × ℝ → ℝ) (γ : ℝ) (p : ℝ × ℝ × ℝ) :
    (sirModifiedField f γ p).1 = -p.1 * p.2.1 * f (p.1, p.2.1) :=
  rfl

@[simp, grind =]
theorem sirModifiedField_snd_fst (f : ℝ × ℝ → ℝ) (γ : ℝ) (p : ℝ × ℝ × ℝ) :
    (sirModifiedField f γ p).2.1 = p.1 * p.2.1 * f (p.1, p.2.1) - γ * p.2.1 :=
  rfl

@[simp, grind =]
theorem sirModifiedField_snd_snd (f : ℝ × ℝ → ℝ) (γ : ℝ) (p : ℝ × ℝ × ℝ) :
    (sirModifiedField f γ p).2.2 = γ * p.2.1 :=
  rfl

private lemma contDiff_sirModifiedField {f : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (γ : ℝ) : ContDiff ℝ n (sirModifiedField f γ) := by
  unfold sirModifiedField
  have hf_pair : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ f (p.1, p.2.1)) :=
    hf.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact (((contDiff_fst.neg.mul (contDiff_fst.comp contDiff_snd)).mul hf_pair).prodMk
    ((((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).mul hf_pair).sub
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd))))

/-- Vector field of the **classical Kermack–McKendrick SIR model** with constant infection rate `β`
and recovery rate `γ`, defined as `sirModifiedField (fun _ ↦ β) γ`. -/
def sirClassicalField (β γ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  sirModifiedField (fun _ ↦ β) γ p

/-- Defining equality for `sirClassicalField`. -/
theorem sirClassicalField_def (β γ : ℝ) (p : ℝ × ℝ × ℝ) :
    sirClassicalField β γ p = sirModifiedField (fun _ ↦ β) γ p :=
  rfl

/-- Function-level equality identifying `sirClassicalField β γ` with
`sirModifiedField (fun _ ↦ β) γ`. -/
theorem sirClassicalField_eq_sirModifiedField (β γ : ℝ) :
    sirClassicalField β γ = sirModifiedField (fun _ ↦ β) γ :=
  rfl

@[simp, grind =]
theorem sirClassicalField_fst (β γ : ℝ) (p : ℝ × ℝ × ℝ) :
    (sirClassicalField β γ p).1 = -β * p.1 * p.2.1 := by
  simp [sirClassicalField_def]; ring

@[simp, grind =]
theorem sirClassicalField_snd_fst (β γ : ℝ) (p : ℝ × ℝ × ℝ) :
    (sirClassicalField β γ p).2.1 = β * p.1 * p.2.1 - γ * p.2.1 := by
  simp [sirClassicalField_def]; ring

@[simp, grind =]
theorem sirClassicalField_snd_snd (β γ : ℝ) (p : ℝ × ℝ × ℝ) :
    (sirClassicalField β γ p).2.2 = γ * p.2.1 :=
  rfl

/-- Forward solution predicate on `[t₀, ∞)` for the modified scalar SIR ODE
`q'(t) = sirModifiedField f γ (q t)`. -/
def IsSIRModifiedSolFrom (f : ℝ × ℝ → ℝ) (γ t₀ : ℝ) (q : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ t ∈ Ici t₀, HasDerivWithinAt q (sirModifiedField f γ (q t)) (Ici t₀) t

/-- Defining equality for `IsSIRModifiedSolFrom`. -/
theorem isSIRModifiedSolFrom_def (f : ℝ × ℝ → ℝ) (γ t₀ : ℝ) (q : ℝ → ℝ × ℝ × ℝ) :
    IsSIRModifiedSolFrom f γ t₀ q =
      ∀ t ∈ Ici t₀, HasDerivWithinAt q (sirModifiedField f γ (q t)) (Ici t₀) t :=
  rfl

@[simp, grind =]
theorem isSIRModifiedSolFrom_iff {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} {q : ℝ → ℝ × ℝ × ℝ} :
    IsSIRModifiedSolFrom f γ t₀ q ↔
      ∀ t ∈ Ici t₀, HasDerivWithinAt q (sirModifiedField f γ (q t)) (Ici t₀) t :=
  Iff.rfl

/-- Every forward solution of the modified SIR ODE on `[t₀, ∞)` is continuous on `[t₀, ∞)`. -/
theorem IsSIRModifiedSolFrom.continuousOn {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : IsSIRModifiedSolFrom f γ t₀ q) : ContinuousOn q (Ici t₀) :=
  fun t ht ↦ (hq t ht).continuousWithinAt

/-- Every forward solution on `[t₀, ∞)` has a two-sided derivative strictly after `t₀`. -/
theorem IsSIRModifiedSolFrom.hasDerivAt_of_gt {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : IsSIRModifiedSolFrom f γ t₀ q) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt q (sirModifiedField f γ (q t)) t :=
  (hq t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Restriction of a forward SIR solution from `[t₀, ∞)` to `[t₁, ∞)` for `t₀ ≤ t₁`. -/
theorem IsSIRModifiedSolFrom.mono_from {f : ℝ × ℝ → ℝ} {γ t₀ t₁ : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : IsSIRModifiedSolFrom f γ t₀ q) (ht : t₀ ≤ t₁) :
    IsSIRModifiedSolFrom f γ t₁ q :=
  fun t ht' ↦ (hq t (ht.trans ht')).mono (Ici_subset_Ici.mpr ht)

/-- Autonomous forward time-shift invariance of `IsSIRModifiedSolFrom`. -/
theorem IsSIRModifiedSolFrom.shift {f : ℝ × ℝ → ℝ} {γ t₀ s : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : IsSIRModifiedSolFrom f γ t₀ q) (hs : 0 ≤ s) :
    IsSIRModifiedSolFrom f γ t₀ (fun t ↦ q (t + s)) := by
  intro t ht
  have hts : t + s ∈ Ici t₀ := mem_Ici.mpr (by linarith [mem_Ici.mp ht])
  have hmaps : MapsTo (fun r : ℝ ↦ r + s) (Ici t₀) (Ici t₀) :=
    fun r hr ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hr])
  have hd : HasDerivWithinAt (fun r : ℝ ↦ r + s) 1 (Ici t₀) t :=
    ((hasDerivAt_id' t).add_const s).hasDerivWithinAt
  simpa only [Function.comp_def, one_smul] using (hq (t + s) hts).scomp t hd hmaps

/-- Re-anchoring a forward SIR solution on `[t₀, ∞)` to `[0, ∞)` via `u ↦ q (t₀ + u)`. -/
theorem IsSIRModifiedSolFrom.reanchor_zero {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : IsSIRModifiedSolFrom f γ t₀ q) :
    IsSIRModifiedSolFrom f γ 0 (fun u ↦ q (t₀ + u)) := by
  intro u hu
  have htu : t₀ + u ∈ Ici t₀ := mem_Ici.mpr (by linarith [mem_Ici.mp hu])
  have hmaps : MapsTo (fun r : ℝ ↦ t₀ + r) (Ici 0) (Ici t₀) :=
    fun r hr ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hr])
  have hd : HasDerivWithinAt (fun r : ℝ ↦ t₀ + r) 1 (Ici 0) u :=
    ((hasDerivAt_id' u).const_add t₀).hasDerivWithinAt
  simpa only [Function.comp_def, one_smul] using (hq (t₀ + u) htu).scomp u hd hmaps

/-- Shifting a forward SIR solution on `[0, ∞)` to `[t₀, ∞)` via `t ↦ q (t - t₀)`. -/
theorem isSIRModifiedSolFrom_of_reanchor_zero {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : IsSIRModifiedSolFrom f γ 0 (fun u ↦ q (t₀ + u))) :
    IsSIRModifiedSolFrom f γ t₀ q := by
  intro t ht
  have hsub : t - t₀ ∈ Ici (0 : ℝ) := sub_nonneg.mpr ht
  have hmaps : MapsTo (fun r : ℝ ↦ r - t₀) (Ici t₀) (Ici 0) :=
    fun r hr ↦ sub_nonneg.mpr hr
  have hd : HasDerivWithinAt (fun r : ℝ ↦ r - t₀) 1 (Ici t₀) t :=
    ((hasDerivAt_id' t).sub_const t₀).hasDerivWithinAt
  have hcomp := (hq (t - t₀) hsub).scomp t hd hmaps
  have heq : (fun r ↦ q (t₀ + (r - t₀))) = q := funext fun r ↦ by ring_nf
  simpa only [Function.comp_def, one_smul, add_sub_cancel, heq] using hcomp

/-- A curve continuous on `[t₀, ∞)` that solves `q'(t) = sirModifiedField f γ (q t)` strictly after
`t₀` is a forward solution on `[t₀, ∞)` whenever `f` is continuous at `((q t₀).1, (q t₀).2.1)`. -/
theorem isSIRModifiedSolFrom_of_hasDerivAt_Ioi {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hf : ContinuousAt f ((q t₀).1, (q t₀).2.1))
    (hcont : ContinuousOn q (Ici t₀))
    (hderiv : ∀ t > t₀, HasDerivAt q (sirModifiedField f γ (q t)) t) :
    IsSIRModifiedSolFrom f γ t₀ q := by
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with hEq | hgt
  · subst hEq
    have hq_lim : Tendsto q (𝓝[>] t₀) (𝓝 (q t₀)) :=
      (hcont t₀ le_rfl).mono_left (nhdsWithin_mono t₀ Ioi_subset_Ici_self)
    have hp_lim : Tendsto (fun s ↦ ((q s).1, (q s).2.1)) (𝓝[>] t₀) (𝓝 ((q t₀).1, (q t₀).2.1)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp hq_lim
    have hf_lim : Tendsto (fun s ↦ f ((q s).1, (q s).2.1)) (𝓝[>] t₀)
        (𝓝 (f ((q t₀).1, (q t₀).2.1))) := hf.tendsto.comp hp_lim
    have hx_lim : Tendsto (fun s ↦ (q s).1) (𝓝[>] t₀) (𝓝 (q t₀).1) :=
      continuous_fst.continuousAt.tendsto.comp hq_lim
    have hy_lim : Tendsto (fun s ↦ (q s).2.1) (𝓝[>] t₀) (𝓝 (q t₀).2.1) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hq_lim
    have hfield_lim : Tendsto (fun s ↦ sirModifiedField f γ (q s)) (𝓝[>] t₀)
        (𝓝 (sirModifiedField f γ (q t₀))) :=
      (((hx_lim.neg.mul hy_lim).mul hf_lim).prodMk_nhds
        ((((hx_lim.mul hy_lim).mul hf_lim).sub (hy_lim.const_mul γ)).prodMk_nhds
          (hy_lim.const_mul γ)))
    have hderiv_lim : Tendsto (deriv q) (𝓝[>] t₀) (𝓝 (sirModifiedField f γ (q t₀))) :=
      hfield_lim.congr' (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun s hs ↦
        ((hderiv s hs).deriv).symm)
    exact hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
      ((hcont t₀ le_rfl).mono Ioi_subset_Ici_self) self_mem_nhdsWithin hderiv_lim
  · exact (hderiv t hgt).hasDerivWithinAt

/-- Bridge identifying solutions of `sirClassicalField β γ` with
`IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀`. -/
theorem isSIRModifiedSolFrom_const_iff_sirClassicalField {β γ t₀ : ℝ} {q : ℝ → ℝ × ℝ × ℝ} :
    IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀ q ↔
      ∀ t ∈ Ici t₀, HasDerivWithinAt q (sirClassicalField β γ (q t)) (Ici t₀) t :=
  Iff.rfl

private lemma hasDerivAt_fst {g : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (hg : HasDerivAt g v t) : HasDerivAt (fun s ↦ (g s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hg

private lemma hasDerivAt_snd_fst {g : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (hg : HasDerivAt g v t) : HasDerivAt (fun s ↦ (g s).2.1) v.2.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hg)

private lemma hasDerivAt_snd_snd {g : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (hg : HasDerivAt g v t) : HasDerivAt (fun s ↦ (g s).2.2) v.2.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hg)

private lemma hasDerivWithinAt_fst {g : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g v s t) : HasDerivWithinAt (fun r ↦ (g r).1) v.1 s t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hg

private lemma hasDerivWithinAt_snd_fst {g : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g v s t) : HasDerivWithinAt (fun r ↦ (g r).2.1) v.2.1 s t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hg)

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

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {a b : ℝ} {g g' : ℝ → ℝ}
    (hc : ContinuousOn g (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Ioo a b, 0 ≤ g' t) : MonotoneOn g (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f' := g') hc
    (fun t ht ↦ (hd t (by rwa [interior_Icc] at ht)).hasDerivWithinAt)
    (fun t ht ↦ hnn t (by rwa [interior_Icc] at ht))

/-! ### 2. Global Well-Posedness, Simplex Invariance, Sign Preservation, and Asymptotics -/

private lemma eq_const_on_Icc_of_hasDerivAt_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g 0 s) :
    ∀ t ∈ Icc a b, g t = g a := by
  have hd : ∀ s ∈ interior (Icc a b), HasDerivWithinAt g 0 (interior (Icc a b)) s := fun s hs ↦
    (hg_deriv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f' := fun _ ↦ 0)
    hg_cont hd (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (f' := fun _ ↦ 0)
    hg_cont hd (fun _ _ ↦ le_rfl)
  exact fun t ht ↦ le_antisymm (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

private lemma eq_const_on_Ici_of_hasDerivWithinAt_zero {t₀ : ℝ} {g : ℝ → ℝ}
    (hg : ∀ s ∈ Ici t₀, HasDerivWithinAt g 0 (Ici t₀) s) :
    ∀ t ∈ Ici t₀, g t = g t₀ := fun t ht ↦
  eq_const_on_Icc_of_hasDerivAt_zero
    (fun s hs ↦ (hg s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hg s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    t ⟨ht, le_rfl⟩

/-- **Total-mass conservation** along any forward solution of the modified SIR ODE:
`(q t).1 + (q t).2.1 + (q t).2.2 = (q t₀).1 + (q t₀).2.1 + (q t₀).2.2` for all `t ≥ t₀`. -/
theorem sum_eq_const_of_isSIRModifiedSolFrom {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : IsSIRModifiedSolFrom f γ t₀ q) :
    ∀ t ∈ Ici t₀, (q t).1 + (q t).2.1 + (q t).2.2 = (q t₀).1 + (q t₀).2.1 + (q t₀).2.2 := by
  refine eq_const_on_Ici_of_hasDerivWithinAt_zero fun s hs ↦ ?_
  have hd := ((hasDerivWithinAt_fst (hq s hs)).add
    (hasDerivWithinAt_snd_fst (hq s hs))).add (hasDerivWithinAt_snd_snd (hq s hs))
  exact hd.congr_deriv (by simp; ring)

private lemma mul_exp_integral_eq_init_Icc {a b : ℝ} {u rate : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b))
    (hrate_cont : ContinuousOn rate (Icc a b))
    (hu_deriv : ∀ s ∈ Ioo a b, HasDerivAt u (-(rate s * u s)) s) :
    ∀ t ∈ Icc a b, u t * Real.exp (∫ s in a..t, rate s) = u a := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  · have hab : a ≤ b := ht.1.trans ht.2
    let Φ : ℝ → ℝ := fun r ↦ ∫ s in a..r, rate s
    have hΦ_cont : ContinuousOn Φ (Icc a b) := by
      have hI : IntegrableOn rate (uIcc a b) := by
        rw [uIcc_of_le hab]; exact hrate_cont.integrableOn_Icc
      simpa only [uIcc_of_le hab] using continuousOn_primitive_interval hI
    have hprod_cont : ContinuousOn (fun r ↦ u r * Real.exp (Φ r)) (Icc a b) :=
      hu_cont.mul (Real.continuous_exp.comp_continuousOn hΦ_cont)
    have hprod_deriv : ∀ s ∈ Ioo a b, HasDerivAt (fun r ↦ u r * Real.exp (Φ r)) 0 s := by
      intro s hs
      have hΦ_d : HasDerivAt Φ (rate s) s :=
        integral_hasDerivAt_right
          ((hrate_cont.mono
            (uIcc_subset_Icc ⟨le_rfl, hab⟩ (Ioo_subset_Icc_self hs))).intervalIntegrable)
          ⟨Icc a b, Icc_mem_nhds hs.1 hs.2, hrate_cont.integrableOn_Icc.aestronglyMeasurable⟩
          (hrate_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
      exact ((hu_deriv s hs).mul hΦ_d.exp).congr_deriv (by ring)
    simpa [Φ] using eq_const_on_Icc_of_hasDerivAt_zero hprod_cont hprod_deriv t ht

private lemma fst_mul_exp_eq_init_Icc {f : ℝ × ℝ → ℝ} (hf : Continuous f) {γ a b : ℝ}
    {q : ℝ → ℝ × ℝ × ℝ} (hq_cont : ContinuousOn q (Icc a b))
    (hq_deriv : ∀ s ∈ Ioo a b, HasDerivAt q (sirModifiedField f γ (q s)) s) :
    ∀ t ∈ Icc a b,
      (q t).1 * Real.exp (∫ s in a..t, (q s).2.1 * f ((q s).1, (q s).2.1)) = (q a).1 := by
  have hx_cont := continuous_fst.comp_continuousOn hq_cont
  have hy_cont := (continuous_fst.comp continuous_snd).comp_continuousOn hq_cont
  refine mul_exp_integral_eq_init_Icc hx_cont
    (hy_cont.mul (hf.comp_continuousOn (hx_cont.prodMk hy_cont))) fun s hs ↦ ?_
  exact (hasDerivAt_fst (hq_deriv s hs)).congr_deriv (by simp; ring)

private lemma snd_fst_mul_exp_eq_init_Icc {f : ℝ × ℝ → ℝ} (hf : Continuous f) {γ a b : ℝ}
    {q : ℝ → ℝ × ℝ × ℝ} (hq_cont : ContinuousOn q (Icc a b))
    (hq_deriv : ∀ s ∈ Ioo a b, HasDerivAt q (sirModifiedField f γ (q s)) s) :
    ∀ t ∈ Icc a b,
      (q t).2.1 * Real.exp (∫ s in a..t, (γ - (q s).1 * f ((q s).1, (q s).2.1))) = (q a).2.1 := by
  have hx_cont := continuous_fst.comp_continuousOn hq_cont
  have hy_cont := (continuous_fst.comp continuous_snd).comp_continuousOn hq_cont
  refine mul_exp_integral_eq_init_Icc hy_cont
    (continuousOn_const.sub (hx_cont.mul (hf.comp_continuousOn (hx_cont.prodMk hy_cont))))
    fun s hs ↦ ?_
  exact (hasDerivAt_snd_fst (hq_deriv s hs)).congr_deriv (by simp; ring)

/-- If the initial susceptible fraction `(q t₀).1` is zero, then `(q t).1 = 0` for all `t ≥ t₀`. -/
theorem fst_eq_zero_of_init_eq_zero {f : ℝ × ℝ → ℝ} (hf : Continuous f) {γ t₀ : ℝ}
    {q : ℝ → ℝ × ℝ × ℝ} (hx0 : (q t₀).1 = 0) (hq : IsSIRModifiedSolFrom f γ t₀ q) :
    ∀ t ∈ Ici t₀, (q t).1 = 0 := by
  intro t ht
  have hid := fst_mul_exp_eq_init_Icc hf (hq.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ hq.hasDerivAt_of_gt hs.1) t ⟨ht, le_rfl⟩
  exact (mul_eq_zero.mp (hx0 ▸ hid)).resolve_right (Real.exp_ne_zero _)

/-- If the initial susceptible fraction `(q t₀).1` is strictly positive, then `0 < (q t).1` for
all `t ≥ t₀`. -/
theorem fst_pos_of_init_pos {f : ℝ × ℝ → ℝ} (hf : Continuous f) {γ t₀ : ℝ}
    {q : ℝ → ℝ × ℝ × ℝ} (hx0 : 0 < (q t₀).1) (hq : IsSIRModifiedSolFrom f γ t₀ q) :
    ∀ t ∈ Ici t₀, 0 < (q t).1 := by
  intro t ht
  have hid := fst_mul_exp_eq_init_Icc hf (hq.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ hq.hasDerivAt_of_gt hs.1) t ⟨ht, le_rfl⟩
  exact pos_of_mul_pos_left (hid.symm ▸ hx0) (Real.exp_pos _).le

/-- If the initial infected fraction `(q t₀).2.1` is zero, then `(q t).2.1 = 0` for all `t ≥ t₀`. -/
theorem snd_fst_eq_zero_of_init_eq_zero {f : ℝ × ℝ → ℝ} (hf : Continuous f) {γ t₀ : ℝ}
    {q : ℝ → ℝ × ℝ × ℝ} (hy0 : (q t₀).2.1 = 0) (hq : IsSIRModifiedSolFrom f γ t₀ q) :
    ∀ t ∈ Ici t₀, (q t).2.1 = 0 := by
  intro t ht
  have hid := snd_fst_mul_exp_eq_init_Icc hf (hq.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ hq.hasDerivAt_of_gt hs.1) t ⟨ht, le_rfl⟩
  exact (mul_eq_zero.mp (hy0 ▸ hid)).resolve_right (Real.exp_ne_zero _)

/-- If the initial infected fraction `(q t₀).2.1` is strictly positive, then `0 < (q t).2.1` for
all `t ≥ t₀`. -/
theorem snd_fst_pos_of_init_pos {f : ℝ × ℝ → ℝ} (hf : Continuous f) {γ t₀ : ℝ}
    {q : ℝ → ℝ × ℝ × ℝ} (hy0 : 0 < (q t₀).2.1) (hq : IsSIRModifiedSolFrom f γ t₀ q) :
    ∀ t ∈ Ici t₀, 0 < (q t).2.1 := by
  intro t ht
  have hid := snd_fst_mul_exp_eq_init_Icc hf (hq.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ hq.hasDerivAt_of_gt hs.1) t ⟨ht, le_rfl⟩
  exact pos_of_mul_pos_left (hid.symm ▸ hy0) (Real.exp_pos _).le

private lemma mem_sirSimplex_on_Icc_of_hasDerivAt {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {γ a b : ℝ} (hγ : 0 ≤ γ) {q : ℝ → ℝ × ℝ × ℝ}
    (hq_cont : ContinuousOn q (Icc a b))
    (hq_deriv : ∀ s ∈ Ioo a b, HasDerivAt q (sirModifiedField f γ (q s)) s)
    (hqa : q a ∈ sirSimplex) :
    ∀ t ∈ Icc a b, q t ∈ sirSimplex := by
  have hy_nn : ∀ s ∈ Icc a b, 0 ≤ (q s).2.1 := fun s hs ↦
    nonneg_of_mul_nonneg_left (snd_fst_mul_exp_eq_init_Icc hf hq_cont hq_deriv s hs ▸ hqa.2.1)
      (Real.exp_pos _)
  intro t ht
  have hx_nn : 0 ≤ (q t).1 :=
    nonneg_of_mul_nonneg_left (fst_mul_exp_eq_init_Icc hf hq_cont hq_deriv t ht ▸ hqa.1)
      (Real.exp_pos _)
  have hz_mono : MonotoneOn (fun s ↦ (q s).2.2) (Icc a b) :=
    monotoneOn_Icc_of_hasDerivAt_nonneg
      ((continuous_snd.comp continuous_snd).comp_continuousOn hq_cont)
      (fun s hs ↦ hasDerivAt_snd_snd (hq_deriv s hs))
      (fun s hs ↦ mul_nonneg hγ (hy_nn s (Ioo_subset_Icc_self hs)))
  have hz_nn : 0 ≤ (q t).2.2 := hqa.2.2.1.trans (hz_mono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
  have hsum : (q t).1 + (q t).2.1 + (q t).2.2 = 1 :=
    (eq_const_on_Icc_of_hasDerivAt_zero
      (((continuous_fst.add (continuous_fst.comp continuous_snd)).add
        (continuous_snd.comp continuous_snd)).comp_continuousOn hq_cont)
      (fun s hs ↦ (((hasDerivAt_fst (hq_deriv s hs)).add
        (hasDerivAt_snd_fst (hq_deriv s hs))).add
        (hasDerivAt_snd_snd (hq_deriv s hs))).congr_deriv (by simp; ring))
      t ht).trans hqa.2.2.2
  exact ⟨hx_nn, hy_nn t ht, hz_nn, hsum⟩

/-- **Forward invariance of `sirSimplex`**: for `0 ≤ γ` and continuous `f`, every forward solution
of the modified SIR ODE starting in `sirSimplex` at `t₀` remains in `sirSimplex` for all
`t ≥ t₀`. -/
theorem mem_sirSimplex_of_isSIRModifiedSolFrom {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} (hγ : 0 ≤ γ)
    (hf : Continuous f) {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex)
    (hq : IsSIRModifiedSolFrom f γ t₀ q) :
    ∀ t ∈ Ici t₀, q t ∈ sirSimplex := fun t ht ↦
  mem_sirSimplex_on_Icc_of_hasDerivAt hf hγ (hq.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ hq.hasDerivAt_of_gt hs.1) hq0 t ⟨ht, le_rfl⟩

/-- **Global forward existence and uniqueness from `0`** for the `C¹` modified SIR ODE on
`sirSimplex`, with uniqueness among all forward solutions on `[0, ∞)` (without requiring
competitor curves to stay in `sirSimplex`). -/
theorem existsUnique_sirModifiedSol {f : ℝ × ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ) (hf : ContDiff ℝ 1 f)
    {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ sirSimplex) :
    ∃ q : ℝ → ℝ × ℝ × ℝ,
      q 0 = p₀ ∧
      (∀ t ∈ Ici (0 : ℝ), q t ∈ sirSimplex) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt q (sirModifiedField f γ (q t)) t) ∧
      IsSIRModifiedSolFrom f γ 0 q ∧
      ∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = p₀ → IsSIRModifiedSolFrom f γ 0 q' →
        EqOn q' q (Ici 0) := by
  have hv : ContDiffOn ℝ 1 (sirModifiedField f γ) univ :=
    (contDiff_sirModifiedField hf γ).contDiffOn
  obtain ⟨q, hq0, hq_all, huniq⟩ :=
    existsUnique_globalForward_of_compactTrapping isOpen_univ hv (mem_univ p₀)
      isCompact_sirSimplex (subset_univ _)
      (fun T δ _ hδ0 hδ t ht ↦
        mem_sirSimplex_on_Icc_of_hasDerivAt hf.continuous hγ.le
          (fun s hs ↦ (hδ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.continuousWithinAt.mono
            Icc_subset_Ici_self)
          (fun s hs ↦ (hδ s ⟨hs.1.le, hs.2.trans ht.2⟩).2.hasDerivAt (Ici_mem_nhds hs.1))
          (hδ0 ▸ hp₀) t ⟨ht.1, le_rfl⟩)
  refine ⟨q, hq0, fun t ht ↦ (hq_all t ht).2.1, fun t ht ↦ (hq_all t ht).2.2,
    fun t ht ↦ ((hq_all t ht).2.2).hasDerivWithinAt,
    fun q' hq'0 hq' ↦ huniq q' hq'0 fun t ht ↦ ⟨mem_univ _, hq' t ht⟩⟩

/-- **Global forward existence and uniqueness from an arbitrary initial time `t₀`** for the `C¹`
modified SIR ODE on `sirSimplex`, with uniqueness among all forward solutions on `[t₀, ∞)`. -/
theorem existsUnique_sirModifiedSolFrom {f : ℝ × ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ) (hf : ContDiff ℝ 1 f)
    (t₀ : ℝ) {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ sirSimplex) :
    ∃ q : ℝ → ℝ × ℝ × ℝ,
      q t₀ = p₀ ∧
      (∀ t ∈ Ici t₀, q t ∈ sirSimplex) ∧
      (∀ t ∈ Ici t₀, HasDerivAt q (sirModifiedField f γ (q t)) t) ∧
      IsSIRModifiedSolFrom f γ t₀ q ∧
      ∀ q' : ℝ → ℝ × ℝ × ℝ, q' t₀ = p₀ → IsSIRModifiedSolFrom f γ t₀ q' →
        EqOn q' q (Ici t₀) := by
  obtain ⟨q₀, hq₀0, hq₀_mem, hq₀_deriv, hq₀_sol, hq₀_uniq⟩ :=
    existsUnique_sirModifiedSol hγ hf hp₀
  let q : ℝ → ℝ × ℝ × ℝ := fun t ↦ q₀ (t - t₀)
  have hshift_eq : (fun u ↦ q (t₀ + u)) = q₀ := funext fun u ↦ by simp [q]
  refine ⟨q, by simp [q, hq₀0], fun t ht ↦ hq₀_mem (t - t₀) (sub_nonneg.mpr ht),
    fun t ht ↦ ?_, isSIRModifiedSolFrom_of_reanchor_zero (hshift_eq ▸ hq₀_sol),
    fun q' hq'0 hq' t ht ↦ ?_⟩
  · have hd := (hq₀_deriv (t - t₀) (sub_nonneg.mpr ht)).scomp t ((hasDerivAt_id' t).sub_const t₀)
    simpa only [Function.comp_def, one_smul, q] using hd
  · have heq := hq₀_uniq (fun u ↦ q' (t₀ + u)) (by simpa using hq'0) hq'.reanchor_zero
      (sub_nonneg.mpr ht)
    simpa [q] using heq

/-- Along any forward SIR trajectory in `sirSimplex` with `0 ≤ f` on `sirSimplex`, the
susceptible fraction `t ↦ (q t).1` is nonincreasing (`AntitoneOn`) on `[t₀, ∞)`. -/
theorem antitoneOn_fst_of_isSIRModifiedSolFrom {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} (hγ : 0 ≤ γ)
    (hf : Continuous f) (hf_nonneg : ∀ p ∈ sirSimplex, 0 ≤ f (p.1, p.2.1))
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex) (hq : IsSIRModifiedSolFrom f γ t₀ q) :
    AntitoneOn (fun t ↦ (q t).1) (Ici t₀) := by
  have hmem := mem_sirSimplex_of_isSIRModifiedSolFrom hγ hf hq0 hq
  refine antitoneOn_Ici_of_hasDerivAt_nonpos
    (continuous_fst.comp_continuousOn hq.continuousOn)
    (fun _ ht ↦ hasDerivAt_fst (hq.hasDerivAt_of_gt ht)) fun t ht ↦ ?_
  have hp := hmem t ht.le
  have hprod : 0 ≤ (q t).1 * (q t).2.1 * f ((q t).1, (q t).2.1) :=
    mul_nonneg (mul_nonneg hp.1 hp.2.1) (hf_nonneg (q t) hp)
  simp only [sirModifiedField_fst]
  linarith

/-- If `(q t₀).1 > 0`, `(q t₀).2.1 > 0`, and `f > 0` on `sirSimplex`, then the susceptible
fraction `t ↦ (q t).1` is strictly decreasing (`StrictAntiOn`) on `[t₀, ∞)`. -/
theorem strictAntiOn_fst_of_pos {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} (hγ : 0 ≤ γ)
    (hf : Continuous f) (hf_pos : ∀ p ∈ sirSimplex, 0 < f (p.1, p.2.1))
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex) (hx0 : 0 < (q t₀).1) (hy0 : 0 < (q t₀).2.1)
    (hq : IsSIRModifiedSolFrom f γ t₀ q) :
    StrictAntiOn (fun t ↦ (q t).1) (Ici t₀) := by
  have hmem := mem_sirSimplex_of_isSIRModifiedSolFrom hγ hf hq0 hq
  have hx_pos := fst_pos_of_init_pos hf hx0 hq
  have hy_pos := snd_fst_pos_of_init_pos hf hy0 hq
  refine strictAntiOn_Ici_of_hasDerivAt_neg
    (continuous_fst.comp_continuousOn hq.continuousOn)
    (fun _ ht ↦ hasDerivAt_fst (hq.hasDerivAt_of_gt ht)) fun t ht ↦ ?_
  have hprod : 0 < (q t).1 * (q t).2.1 * f ((q t).1, (q t).2.1) :=
    mul_pos (mul_pos (hx_pos t ht.le) (hy_pos t ht.le)) (hf_pos (q t) (hmem t ht.le))
  simp only [sirModifiedField_fst]
  linarith

/-- Along any forward SIR trajectory in `sirSimplex` with `0 ≤ γ`, the recovered fraction
`t ↦ (q t).2.2` is nondecreasing (`MonotoneOn`) on `[t₀, ∞)`. -/
theorem monotoneOn_snd_snd_of_isSIRModifiedSolFrom {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} (hγ : 0 ≤ γ)
    (hf : Continuous f) {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex)
    (hq : IsSIRModifiedSolFrom f γ t₀ q) :
    MonotoneOn (fun t ↦ (q t).2.2) (Ici t₀) := by
  have hmem := mem_sirSimplex_of_isSIRModifiedSolFrom hγ hf hq0 hq
  exact monotoneOn_Ici_of_hasDerivAt_nonneg
    ((continuous_snd.comp continuous_snd).comp_continuousOn hq.continuousOn)
    (fun _ ht ↦ hasDerivAt_snd_snd (hq.hasDerivAt_of_gt ht))
    (fun t ht ↦ mul_nonneg hγ (hmem t ht.le).2.1)

/-- **Large-time convergence of the full SIR state vector**: for `0 < γ`, continuous `f`
nonnegative on `sirSimplex`, and initial state `q t₀ ∈ sirSimplex`, there exist `xInf ≥ 0` and
`zInf ≥ 0` with `xInf + zInf = 1` such that `q t → (xInf, 0, zInf)` as `t → ∞`. -/
theorem exists_tendsto_atTop_of_isSIRModifiedSolFrom {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} (hγ : 0 < γ)
    (hf : Continuous f) (hf_nonneg : ∀ p ∈ sirSimplex, 0 ≤ f (p.1, p.2.1))
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex) (hq : IsSIRModifiedSolFrom f γ t₀ q) :
    ∃ xInf zInf : ℝ,
      0 ≤ xInf ∧ 0 ≤ zInf ∧ xInf + zInf = 1 ∧
      Tendsto q atTop (𝓝 (xInf, 0, zInf)) := by
  have hmem := mem_sirSimplex_of_isSIRModifiedSolFrom hγ.le hf hq0 hq
  have hx_anti : Antitone (fun u : Ici t₀ ↦ (q u).1) :=
    fun u v huv ↦ antitoneOn_fst_of_isSIRModifiedSolFrom hγ.le hf hf_nonneg hq0 hq u.2 v.2 huv
  have hz_mono : Monotone (fun u : Ici t₀ ↦ (q u).2.2) :=
    fun u v huv ↦ monotoneOn_snd_snd_of_isSIRModifiedSolFrom hγ.le hf hq0 hq u.2 v.2 huv
  have hx_bdd : BddBelow (range fun u : Ici t₀ ↦ (q u).1) :=
    ⟨0, forall_mem_range.mpr fun u ↦ (hmem u u.2).1⟩
  have hz_bdd : BddAbove (range fun u : Ici t₀ ↦ (q u).2.2) :=
    ⟨1, forall_mem_range.mpr fun u ↦ snd_snd_le_one_of_mem_sirSimplex (hmem u u.2)⟩
  let xInf : ℝ := ⨅ u : Ici t₀, (q u).1
  let zInf : ℝ := ⨆ u : Ici t₀, (q u).2.2
  have hlift : ∀ {g : ℝ → ℝ} {L : ℝ}, Tendsto (fun u : Ici t₀ ↦ g u) atTop (𝓝 L) →
      Tendsto g atTop (𝓝 L) := by
    intro g L hg
    rw [Metric.tendsto_atTop] at hg ⊢
    intro ε hε
    obtain ⟨u₀, hu₀⟩ := hg ε hε
    exact ⟨u₀, fun t ht ↦ hu₀ ⟨t, u₀.2.trans ht⟩ ht⟩
  have hx_lim : Tendsto (fun t ↦ (q t).1) atTop (𝓝 xInf) :=
    hlift (tendsto_atTop_ciInf hx_anti hx_bdd)
  have hz_lim : Tendsto (fun t ↦ (q t).2.2) atTop (𝓝 zInf) :=
    hlift (tendsto_atTop_ciSup hz_mono hz_bdd)
  let yInf : ℝ := 1 - xInf - zInf
  have hy_lim : Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 yInf) :=
    ((tendsto_const_nhds.sub hx_lim).sub hz_lim).congr'
      (eventually_ge_atTop t₀ |>.mono fun t ht ↦ by linarith [(hmem t ht).2.2.2])
  have hyInf_nn : 0 ≤ yInf :=
    ge_of_tendsto hy_lim (eventually_ge_atTop t₀ |>.mono fun t ht ↦ (hmem t ht).2.1)
  have hyInf_zero : yInf = 0 := by
    by_contra hne
    have hyInf_pos : 0 < yInf := lt_of_le_of_ne hyInf_nn (Ne.symm hne)
    obtain ⟨T₀, hT₀⟩ :=
      (hy_lim.eventually (Ioi_mem_nhds (half_lt_self hyInf_pos))).exists_forall_of_atTop
    let T : ℝ := max t₀ T₀ + 1
    have hT_gt : t₀ < T := by dsimp [T]; linarith [le_max_left t₀ T₀]
    have hT_ge_T₀ : T₀ ≤ T := by dsimp [T]; linarith [le_max_right t₀ T₀]
    let step : ℝ := 4 / (γ * yInf)
    have hstep_pos : 0 < step := by positivity
    have hsub_T : Icc T (T + step) ⊆ Ici t₀ := fun _ hs ↦ hT_gt.le.trans hs.1
    have hg_cont : ContinuousOn (fun s ↦ (q s).2.2 - γ * (yInf / 2) * (s - T))
        (Icc T (T + step)) :=
      (((continuous_snd.comp continuous_snd).comp_continuousOn hq.continuousOn).mono hsub_T).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hg_mono := monotoneOn_Icc_of_hasDerivAt_nonneg hg_cont
      (fun s hs ↦ (hasDerivAt_snd_snd (hq.hasDerivAt_of_gt (hT_gt.trans hs.1))).sub
        (((hasDerivAt_id' s).sub_const T).const_mul (γ * (yInf / 2))))
      (fun s hs ↦ by
        have hys : yInf / 2 < (q s).2.1 := hT₀ s (hT_ge_T₀.trans hs.1.le)
        simp only [sirModifiedField_snd_snd, mul_one, sub_nonneg]
        exact mul_le_mul_of_nonneg_left hys.le hγ.le)
    have hT_le : T ≤ T + step := le_add_of_nonneg_right hstep_pos.le
    have hle := hg_mono ⟨le_rfl, hT_le⟩ ⟨hT_le, le_rfl⟩ hT_le
    have hprod_two : γ * (yInf / 2) * (T + step - T) = 2 := by
      dsimp [step]; field_simp [hγ.ne', hyInf_pos.ne']; ring
    have hz_T : 0 ≤ (q T).2.2 := (hmem T hT_gt.le).2.2.1
    have hz_end : (q (T + step)).2.2 ≤ 1 :=
      snd_snd_le_one_of_mem_sirSimplex (hmem (T + step) (hT_gt.le.trans hT_le))
    dsimp only at hle
    linarith
  have hxInf_nn : 0 ≤ xInf :=
    ge_of_tendsto hx_lim (eventually_ge_atTop t₀ |>.mono fun t ht ↦ (hmem t ht).1)
  have hzInf_nn : 0 ≤ zInf :=
    ge_of_tendsto hz_lim (eventually_ge_atTop t₀ |>.mono fun t ht ↦ (hmem t ht).2.2.1)
  refine ⟨xInf, zInf, hxInf_nn, hzInf_nn, by linarith [hyInf_zero], ?_⟩
  rw [hyInf_zero] at hy_lim
  exact hx_lim.prodMk_nhds (hy_lim.prodMk_nhds hz_lim)

/-- **Asymptotic extinction of the infected fraction**: along every forward SIR trajectory in
`sirSimplex` with `0 < γ` and continuous `f ≥ 0` on `sirSimplex`, `(q t).2.1 → 0` as
`t → ∞`. -/
theorem tendsto_snd_fst_zero_of_isSIRModifiedSolFrom {f : ℝ × ℝ → ℝ} {γ t₀ : ℝ} (hγ : 0 < γ)
    (hf : Continuous f) (hf_nonneg : ∀ p ∈ sirSimplex, 0 ≤ f (p.1, p.2.1))
    {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex) (hq : IsSIRModifiedSolFrom f γ t₀ q) :
    Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) := by
  obtain ⟨xInf, zInf, -, -, -, hlim⟩ :=
    exists_tendsto_atTop_of_isSIRModifiedSolFrom hγ hf hf_nonneg hq0 hq
  exact ((continuous_fst.comp continuous_snd).tendsto (xInf, 0, zInf)).comp hlim

end Papers.arxiv_2105_01538
