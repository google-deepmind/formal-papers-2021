module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Richard Nock, Lalitha
   Sankar, "Being Properly Improper", arXiv:2106.09920 (v2), https://arxiv.org/abs/2106.09920.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Core Definitions for Twist-Proper Class-Probability Estimation Losses

This module defines the foundational mathematical objects of Sypherd, Nock, and Sankar,
*Being Properly Improper* (`arXiv:2106.09920v2`):

## Main declarations

* `Papers.arxiv_2106_09920.labelSign`: binary class encoding mapping `Bool` to `{-1, 1} ⊂ ℝ`.
* `Papers.arxiv_2106_09920.CPELoss`: class-probability estimation loss given by extended-real
  partial losses `lossPos` (`ℓ₁`) and `lossNeg` (`ℓ₋₁`) on `[0, 1]`.
* `Papers.arxiv_2106_09920.CPELoss.pointwiseRisk`: conditional Bernoulli risk `L(u, v)`.
* `Papers.arxiv_2106_09920.CPELoss.bayesRisk`: pointwise Bayes risk
  `L̲(v) = inf_{u ∈ [0, 1]} L(u, v)`.
* `Papers.arxiv_2106_09920.CPELoss.surrogateLoss`: convex conjugate surrogate `F(z) = (-L̲)⋆(-z)`.
* `Papers.arxiv_2106_09920.CPELoss.bayesTiltedEstimate`: set-valued minimizer `t_ℓ(ṽ)`.
* `Papers.arxiv_2106_09920.IsBayesBlunting`, `IsStrictlyBayesBlunting`,
  `IsInteriorStrictlyBayesBlunting`, `slnPosterior`: posterior twist predicates and symmetric
  label noise (SLN).
* `Papers.arxiv_2106_09920.IsTwistProper`, `IsStrictlyTwistProper`: hyperparameterized
  twist-properness and strict twist-properness.
* `Papers.arxiv_2106_09920.logit`, `holderConj`: logit transform `ι(u) = log(u / (1 - u))` and
  Hölder conjugate `αᶜ = α / (α - 1)`.
* `Papers.arxiv_2106_09920.alphaLoss`, `alphaTiltedProb`: extended `α`-loss family on
  `α ∈ [-∞, +∞]` (`EReal`) and the `α`-tilted probability `u^α / (u^α + (1 - u)^α)`.

## Source correspondence

* Section 3: `CPELoss`,
  `CPELoss.eval`, `CPELoss.pointwiseRisk`, `CPELoss.bayesRisk`, `CPELoss.surrogateLoss`.
* Section 4:
  `CPELoss.bayesTiltedEstimate`, `IsBayesBlunting`, `slnPosterior`, `IsTwistProper`,
  `IsStrictlyTwistProper`, `logit`, `alphaLoss`, `alphaTiltedProb`.
* Appendix A.6 (`main.tex:1660`): `holderConj`.

## Source notes

See `Papers/arxiv_2106_09920/README.md` (`## Formalization Notes`) for documented statement
discrepancies; `Defs.lean` provides both the verbatim strictly Bayes blunting predicate
(`IsStrictlyBayesBlunting`, `main.tex:537`) and its interior refinement
(`IsInteriorStrictlyBayesBlunting`, excluding `η_t = 1 / 2`).
-/

public section

namespace Papers.arxiv_2106_09920

open Set

/-! ### Binary labels `{-1, +1}` -/

/-- Real sign encoding of a binary class label (`true ↦ 1`, `false ↦ -1`). -/
def labelSign (y : Bool) : ℝ :=
  if y then 1 else -1

lemma labelSign_def (y : Bool) : labelSign y = if y then 1 else -1 := by rfl

@[simp]
lemma labelSign_true : labelSign true = 1 := by rfl

@[simp]
lemma labelSign_false : labelSign false = -1 := by rfl

@[simp]
lemma abs_labelSign (y : Bool) : |labelSign y| = 1 := by
  cases y <;> simp [labelSign]

@[simp]
lemma sq_labelSign (y : Bool) : labelSign y ^ 2 = 1 := by
  cases y <;> norm_num [labelSign]

@[simp]
lemma labelSign_mul_self (y : Bool) : labelSign y * labelSign y = 1 := by
  cases y <;> norm_num [labelSign]

lemma labelSign_eq_one_or_neg_one (y : Bool) : labelSign y = 1 ∨ labelSign y = -1 := by
  cases y <;> simp [labelSign]

/-! ### Class-probability estimation (CPE) losses -/

/-- A loss for binary class-probability estimation, specified by its positive-class partial loss
`lossPos` (`ℓ₁`) and negative-class partial loss `lossNeg` (`ℓ₋₁`) taking values in `EReal` so
logarithmic and inverse-power boundary divergences (`+∞` at `0` or `1`) are represented without
junk totalization. -/
@[ext]
structure CPELoss where
  /-- Partial loss `ℓ₁(u)` incurred on positive label `y = +1` for prediction `u ∈ [0, 1]`. -/
  lossPos : ℝ → EReal
  /-- Partial loss `ℓ₋₁(u)` incurred on negative label `y = -1` for prediction `u ∈ [0, 1]`. -/
  lossNeg : ℝ → EReal

namespace CPELoss

/-- Evaluation `ℓ(y, u) = ⟦y = +1⟧ ℓ₁(u) + ⟦y = -1⟧ ℓ₋₁(u)` on a binary label (`main.tex:282`). -/
def eval (ℓ : CPELoss) (y : Bool) (u : ℝ) : EReal :=
  if y then ℓ.lossPos u else ℓ.lossNeg u

lemma eval_def (ℓ : CPELoss) (y : Bool) (u : ℝ) :
    ℓ.eval y u = if y then ℓ.lossPos u else ℓ.lossNeg u := by rfl

@[simp]
lemma eval_true (ℓ : CPELoss) (u : ℝ) : ℓ.eval true u = ℓ.lossPos u := by rfl

@[simp]
lemma eval_false (ℓ : CPELoss) (u : ℝ) : ℓ.eval false u = ℓ.lossNeg u := by rfl

/-- Embeds finite real-valued partial losses `ℓ₁, ℓ₋₁ : ℝ → ℝ` as a `CPELoss`. -/
def ofReal (lossPos lossNeg : ℝ → ℝ) : CPELoss where
  lossPos u := (lossPos u : EReal)
  lossNeg u := (lossNeg u : EReal)

lemma ofReal_def (lossPos lossNeg : ℝ → ℝ) :
    ofReal lossPos lossNeg = ⟨fun u ↦ (lossPos u : EReal), fun u ↦ (lossNeg u : EReal)⟩ := by rfl

@[simp]
lemma ofReal_lossPos (lossPos lossNeg : ℝ → ℝ) (u : ℝ) :
    (ofReal lossPos lossNeg).lossPos u = (lossPos u : EReal) := by rfl

@[simp]
lemma ofReal_lossNeg (lossPos lossNeg : ℝ → ℝ) (u : ℝ) :
    (ofReal lossPos lossNeg).lossNeg u = (lossNeg u : EReal) := by rfl

/-- Standing regularity of a CPE loss (`main.tex:285`): partial losses are continuous as maps
`[0, 1] → EReal`, never take `-∞` on `[0, 1]`, and are finite real numbers on `(0, 1)`. -/
def IsWellBehaved (ℓ : CPELoss) : Prop :=
  ContinuousOn ℓ.lossPos (Icc 0 1) ∧
    ContinuousOn ℓ.lossNeg (Icc 0 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ℓ.lossPos u ≠ ⊥ ∧ ℓ.lossNeg u ≠ ⊥) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, ℓ.lossPos u ≠ ⊤ ∧ ℓ.lossNeg u ≠ ⊤)

lemma isWellBehaved_iff (ℓ : CPELoss) :
    ℓ.IsWellBehaved ↔
      ContinuousOn ℓ.lossPos (Icc 0 1) ∧
        ContinuousOn ℓ.lossNeg (Icc 0 1) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ℓ.lossPos u ≠ ⊥ ∧ ℓ.lossNeg u ≠ ⊥) ∧
        (∀ u ∈ Ioo (0 : ℝ) 1, ℓ.lossPos u ≠ ⊤ ∧ ℓ.lossNeg u ≠ ⊤) := by rfl

/-- Any finite real-valued partial losses continuous on `[0, 1]` form a well-behaved CPE loss. -/
lemma isWellBehaved_ofReal {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h₁ : ContinuousOn ℓ₁ (Icc 0 1)) (h₂ : ContinuousOn ℓ₂ (Icc 0 1)) :
    (ofReal ℓ₁ ℓ₂).IsWellBehaved := by
  refine ⟨EReal.continuous_coe_iff.mpr continuous_id |>.comp_continuousOn h₁,
    EReal.continuous_coe_iff.mpr continuous_id |>.comp_continuousOn h₂, ?_, ?_⟩
  · intro u _
    simp
  · intro u _
    simp

/-- Standard monotonicity orientation on `[0, 1]` (`ℓ₁` non-increasing, `ℓ₋₁` non-decreasing),
used in `main.tex:1029`. -/
def IsStandardMonotone (ℓ : CPELoss) : Prop :=
  AntitoneOn ℓ.lossPos (Icc 0 1) ∧ MonotoneOn ℓ.lossNeg (Icc 0 1)

@[simp]
lemma isStandardMonotone_iff (ℓ : CPELoss) :
    ℓ.IsStandardMonotone ↔ AntitoneOn ℓ.lossPos (Icc 0 1) ∧ MonotoneOn ℓ.lossNeg (Icc 0 1) := by
  rfl

/-- General monotonicity property **(M)** (`main.tex:287`): each partial loss is monotonic
(either non-increasing or non-decreasing) on `[0, 1]`. -/
def IsMonotone (ℓ : CPELoss) : Prop :=
  (AntitoneOn ℓ.lossPos (Icc 0 1) ∨ MonotoneOn ℓ.lossPos (Icc 0 1)) ∧
    (AntitoneOn ℓ.lossNeg (Icc 0 1) ∨ MonotoneOn ℓ.lossNeg (Icc 0 1))

@[simp]
lemma isMonotone_iff (ℓ : CPELoss) :
    ℓ.IsMonotone ↔
      (AntitoneOn ℓ.lossPos (Icc 0 1) ∨ MonotoneOn ℓ.lossPos (Icc 0 1)) ∧
        (AntitoneOn ℓ.lossNeg (Icc 0 1) ∨ MonotoneOn ℓ.lossNeg (Icc 0 1)) := by rfl

lemma IsStandardMonotone.isMonotone {ℓ : CPELoss} (h : ℓ.IsStandardMonotone) :
    ℓ.IsMonotone :=
  ⟨Or.inl h.1, Or.inr h.2⟩

/-- Interior differentiability **(D)** (`main.tex:288`): the finite real restrictions of `ℓ₁` and
`ℓ₋₁` on `(0, 1)` are differentiable on `(0, 1)` (holding for log, Matusita, square, and nonzero
finite `α`-losses). -/
def IsDifferentiableOnOpen (ℓ : CPELoss) : Prop :=
  (∀ u ∈ Ioo (0 : ℝ) 1, ℓ.lossPos u ≠ ⊥ ∧ ℓ.lossPos u ≠ ⊤ ∧
      ℓ.lossNeg u ≠ ⊥ ∧ ℓ.lossNeg u ≠ ⊤) ∧
    DifferentiableOn ℝ (fun u ↦ (ℓ.lossPos u).toReal) (Ioo 0 1) ∧
    DifferentiableOn ℝ (fun u ↦ (ℓ.lossNeg u).toReal) (Ioo 0 1)

lemma isDifferentiableOnOpen_iff (ℓ : CPELoss) :
    ℓ.IsDifferentiableOnOpen ↔
      (∀ u ∈ Ioo (0 : ℝ) 1, ℓ.lossPos u ≠ ⊥ ∧ ℓ.lossPos u ≠ ⊤ ∧
          ℓ.lossNeg u ≠ ⊥ ∧ ℓ.lossNeg u ≠ ⊤) ∧
        DifferentiableOn ℝ (fun u ↦ (ℓ.lossPos u).toReal) (Ioo 0 1) ∧
        DifferentiableOn ℝ (fun u ↦ (ℓ.lossNeg u).toReal) (Ioo 0 1) := by rfl

/-- Symmetry **(S)** (`main.tex:289`): `ℓ₁(u) = ℓ₋₁(1 - u)` for all `u ∈ [0, 1]`. -/
def IsSymmetric (ℓ : CPELoss) : Prop :=
  ∀ u ∈ Icc (0 : ℝ) 1, ℓ.lossPos u = ℓ.lossNeg (1 - u)

@[simp]
lemma isSymmetric_iff (ℓ : CPELoss) :
    ℓ.IsSymmetric ↔ ∀ u ∈ Icc (0 : ℝ) 1, ℓ.lossPos u = ℓ.lossNeg (1 - u) := by rfl

/-- Extreme-value normalization **(E)** (`main.tex:999`): `ℓ₁(1) = ℓ₋₁(0) = 0` and both partial
losses are non-negative on `[0, 1]`. -/
def HasExtremeZeroes (ℓ : CPELoss) : Prop :=
  ℓ.lossPos 1 = 0 ∧ ℓ.lossNeg 0 = 0 ∧
    (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ.lossPos u) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ.lossNeg u)

lemma hasExtremeZeroes_iff (ℓ : CPELoss) :
    ℓ.HasExtremeZeroes ↔
      ℓ.lossPos 1 = 0 ∧ ℓ.lossNeg 0 = 0 ∧
        (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ.lossPos u) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ.lossNeg u) := by rfl

/-- Pointwise conditional Bernoulli risk `L(u, v) = v ℓ₁(u) + (1 - v) ℓ₋₁(u)` (`main.tex:293`).
Because `(0 : EReal) * ⊤ = 0`, at `v = 0` and `v = 1` this coincides with
the pure-class expectations `ℓ₋₁(u)` and `ℓ₁(u)` even when the opposite partial loss is `⊤`. -/
noncomputable def pointwiseRisk (ℓ : CPELoss) (u v : ℝ) : EReal :=
  (v : EReal) * ℓ.lossPos u + ((1 - v : ℝ) : EReal) * ℓ.lossNeg u

lemma pointwiseRisk_def (ℓ : CPELoss) (u v : ℝ) :
    ℓ.pointwiseRisk u v = (v : EReal) * ℓ.lossPos u + ((1 - v : ℝ) : EReal) * ℓ.lossNeg u := by
  rfl

@[simp]
lemma pointwiseRisk_zero_right (ℓ : CPELoss) (u : ℝ) :
    ℓ.pointwiseRisk u 0 = ℓ.lossNeg u := by
  simp [pointwiseRisk]

@[simp]
lemma pointwiseRisk_one_right (ℓ : CPELoss) (u : ℝ) :
    ℓ.pointwiseRisk u 1 = ℓ.lossPos u := by
  simp [pointwiseRisk]

@[simp]
lemma pointwiseRisk_ofReal (ℓ₁ ℓ₂ : ℝ → ℝ) (u v : ℝ) :
    (ofReal ℓ₁ ℓ₂).pointwiseRisk u v = ((v * ℓ₁ u + (1 - v) * ℓ₂ u : ℝ) : EReal) := by
  simp [pointwiseRisk, EReal.coe_add, EReal.coe_mul]

/-- Extended-real pointwise Bayes risk `inf_{u ∈ [0, 1]} L(u, v)` (`main.tex:297`). -/
noncomputable def bayesRiskEReal (ℓ : CPELoss) (v : ℝ) : EReal :=
  ⨅ u ∈ Icc (0 : ℝ) 1, ℓ.pointwiseRisk u v

lemma bayesRiskEReal_def (ℓ : CPELoss) (v : ℝ) :
    ℓ.bayesRiskEReal v = ⨅ u ∈ Icc (0 : ℝ) 1, ℓ.pointwiseRisk u v := by rfl

/-- Real-valued pointwise Bayes risk `L̲(v) = (inf_{u ∈ [0, 1]} L(u, v)).toReal`
(`main.tex:297`). -/
noncomputable def bayesRisk (ℓ : CPELoss) (v : ℝ) : ℝ :=
  (ℓ.bayesRiskEReal v).toReal

lemma bayesRisk_def (ℓ : CPELoss) (v : ℝ) :
    ℓ.bayesRisk v = (ℓ.bayesRiskEReal v).toReal := by rfl

/-- Convex-conjugate surrogate loss `F(z) = (-L̲)⋆(-z) = sup_{v ∈ [0, 1]} (-z v + L̲(v))`
(`main.tex:302`, and `main.tex:963–969`). -/
noncomputable def surrogateLoss (ℓ : CPELoss) (z : ℝ) : ℝ :=
  sSup ((fun v : ℝ ↦ -z * v + ℓ.bayesRisk v) '' Icc 0 1)

lemma surrogateLoss_def (ℓ : CPELoss) (z : ℝ) :
    ℓ.surrogateLoss z = sSup ((fun v : ℝ ↦ -z * v + ℓ.bayesRisk v) '' Icc 0 1) := by rfl

/-- Set-valued pointwise Bayes tilted estimate `t_ℓ(ṽ) = argmin_{u ∈ [0, 1]} L(u, ṽ)`
(`main.tex:331`). -/
def bayesTiltedEstimate (ℓ : CPELoss) (v : ℝ) : Set ℝ :=
  {u ∈ Icc (0 : ℝ) 1 | ℓ.pointwiseRisk u v = ℓ.bayesRiskEReal v}

lemma bayesTiltedEstimate_def (ℓ : CPELoss) (v : ℝ) :
    ℓ.bayesTiltedEstimate v = {u ∈ Icc (0 : ℝ) 1 | ℓ.pointwiseRisk u v = ℓ.bayesRiskEReal v} := by
  rfl

@[simp]
lemma mem_bayesTiltedEstimate_iff (ℓ : CPELoss) (v u : ℝ) :
    u ∈ ℓ.bayesTiltedEstimate v ↔
      u ∈ Icc (0 : ℝ) 1 ∧ ℓ.pointwiseRisk u v = ℓ.bayesRiskEReal v := by rfl

lemma bayesTiltedEstimate_subset_Icc (ℓ : CPELoss) (v : ℝ) :
    ℓ.bayesTiltedEstimate v ⊆ Icc 0 1 :=
  fun _ hu ↦ hu.1

/-- A CPE loss is proper iff `v ∈ t_ℓ(v)` (i.e. `L(v, v) = inf_{u ∈ [0, 1]} L(u, v)`) for every
ground truth `v ∈ [0, 1]` (`main.tex:297, 335`). -/
def IsProper (ℓ : CPELoss) : Prop :=
  ∀ v ∈ Icc (0 : ℝ) 1, v ∈ ℓ.bayesTiltedEstimate v

@[simp]
lemma isProper_iff (ℓ : CPELoss) :
    ℓ.IsProper ↔ ∀ v ∈ Icc (0 : ℝ) 1, v ∈ ℓ.bayesTiltedEstimate v := by rfl

/-- A CPE loss is strictly proper iff `t_ℓ(v) = {v}` for every ground truth `v ∈ [0, 1]`
(`main.tex:297, 335`). -/
def IsStrictlyProper (ℓ : CPELoss) : Prop :=
  ∀ v ∈ Icc (0 : ℝ) 1, ℓ.bayesTiltedEstimate v = {v}

@[simp]
lemma isStrictlyProper_iff (ℓ : CPELoss) :
    ℓ.IsStrictlyProper ↔ ∀ v ∈ Icc (0 : ℝ) 1, ℓ.bayesTiltedEstimate v = {v} := by rfl

lemma IsStrictlyProper.isProper {ℓ : CPELoss} (h : ℓ.IsStrictlyProper) : ℓ.IsProper := by
  intro v hv
  rw [h v hv]
  exact Set.mem_singleton v

end CPELoss

/-! ### Twists, Bayes blunting, symmetric label noise, and twist-properness -/

/-- Pointwise Bayes blunting twist (`main.tex:364`):
`(η_c ≤ η_t ≤ 1 / 2) ∨ (η_c ≥ η_t ≥ 1 / 2)`. -/
def IsBayesBlunting (ηc ηt : ℝ) : Prop :=
  (ηc ≤ ηt ∧ ηt ≤ 1 / 2) ∨ (1 / 2 ≤ ηt ∧ ηt ≤ ηc)

@[simp]
lemma isBayesBlunting_iff (ηc ηt : ℝ) :
    IsBayesBlunting ηc ηt ↔ (ηc ≤ ηt ∧ ηt ≤ 1 / 2) ∨ (1 / 2 ≤ ηt ∧ ηt ≤ ηc) := by rfl

/-- Pointwise strictly Bayes blunting twist as written in `main.tex:537`:
`(η_c < η_t ≤ 1 / 2) ∨ (η_c > η_t ≥ 1 / 2)`. -/
def IsStrictlyBayesBlunting (ηc ηt : ℝ) : Prop :=
  (ηc < ηt ∧ ηt ≤ 1 / 2) ∨ (1 / 2 ≤ ηt ∧ ηt < ηc)

@[simp]
lemma isStrictlyBayesBlunting_iff (ηc ηt : ℝ) :
    IsStrictlyBayesBlunting ηc ηt ↔ (ηc < ηt ∧ ηt ≤ 1 / 2) ∨ (1 / 2 ≤ ηt ∧ ηt < ηc) := by rfl

lemma IsStrictlyBayesBlunting.isBayesBlunting {ηc ηt : ℝ}
    (h : IsStrictlyBayesBlunting ηc ηt) : IsBayesBlunting ηc ηt := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.le, h2⟩
  · exact Or.inr ⟨h1, h2.le⟩

/-- Interior strictly Bayes blunting twist (`(η_c < η_t < 1 / 2) ∨ (1 / 2 < η_t < η_c)`),
excluding the uninformative midpoint `η_t = 1 / 2` where `t_{ℓ^α}(1 / 2) = {1 / 2}` for all
nonzero finite `α`. -/
def IsInteriorStrictlyBayesBlunting (ηc ηt : ℝ) : Prop :=
  (ηc < ηt ∧ ηt < 1 / 2) ∨ (1 / 2 < ηt ∧ ηt < ηc)

@[simp]
lemma isInteriorStrictlyBayesBlunting_iff (ηc ηt : ℝ) :
    IsInteriorStrictlyBayesBlunting ηc ηt ↔
      (ηc < ηt ∧ ηt < 1 / 2) ∨ (1 / 2 < ηt ∧ ηt < ηc) := by rfl

lemma IsInteriorStrictlyBayesBlunting.isStrictlyBayesBlunting {ηc ηt : ℝ}
    (h : IsInteriorStrictlyBayesBlunting ηc ηt) : IsStrictlyBayesBlunting ηc ηt := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2.le⟩
  · exact Or.inr ⟨h1.le, h2⟩

/-- Twisted posterior `η_t = η_c (1 - p) + (1 - η_c) p` under symmetric label noise (SLN) with
flip probability `p` (`main.tex:372`). -/
def slnPosterior (p ηc : ℝ) : ℝ :=
  ηc * (1 - p) + (1 - ηc) * p

lemma slnPosterior_def (p ηc : ℝ) :
    slnPosterior p ηc = ηc * (1 - p) + (1 - ηc) * p := by rfl

@[simp]
lemma slnPosterior_zero (ηc : ℝ) : slnPosterior 0 ηc = ηc := by
  simp [slnPosterior]

lemma slnPosterior_half (ηc : ℝ) : slnPosterior (1 / 2) ηc = 1 / 2 := by
  rw [slnPosterior]
  ring

@[simp]
lemma slnPosterior_two_inv (ηc : ℝ) : slnPosterior 2⁻¹ ηc = 2⁻¹ := by
  rw [slnPosterior]
  ring

/-- A hyperparameterized loss family `family : Θ → CPELoss` is twist-proper iff for every clean
and twisted posterior pair `η_c, η_t ∈ [0, 1]`, some hyperparameter `θ : Θ` satisfies
`η_c ∈ t_{family θ}(η_t)` (`main.tex:385`). -/
def IsTwistProper {Θ : Type*} (family : Θ → CPELoss) : Prop :=
  ∀ ηc ∈ Icc (0 : ℝ) 1, ∀ ηt ∈ Icc (0 : ℝ) 1,
    ∃ θ : Θ, ηc ∈ (family θ).bayesTiltedEstimate ηt

lemma isTwistProper_iff {Θ : Type*} (family : Θ → CPELoss) :
    IsTwistProper family ↔
      ∀ ηc ∈ Icc (0 : ℝ) 1, ∀ ηt ∈ Icc (0 : ℝ) 1,
        ∃ θ : Θ, ηc ∈ (family θ).bayesTiltedEstimate ηt := by rfl

/-- A hyperparameterized loss family `family : Θ → CPELoss` is strictly twist-proper iff for
every `η_c, η_t ∈ [0, 1]`, some hyperparameter `θ : Θ` satisfies `{η_c} = t_{family θ}(η_t)`
(`main.tex:385`). -/
def IsStrictlyTwistProper {Θ : Type*} (family : Θ → CPELoss) : Prop :=
  ∀ ηc ∈ Icc (0 : ℝ) 1, ∀ ηt ∈ Icc (0 : ℝ) 1,
    ∃ θ : Θ, ({ηc} : Set ℝ) = (family θ).bayesTiltedEstimate ηt

lemma isStrictlyTwistProper_iff {Θ : Type*} (family : Θ → CPELoss) :
    IsStrictlyTwistProper family ↔
      ∀ ηc ∈ Icc (0 : ℝ) 1, ∀ ηt ∈ Icc (0 : ℝ) 1,
        ∃ θ : Θ, ({ηc} : Set ℝ) = (family θ).bayesTiltedEstimate ηt := by rfl

lemma IsStrictlyTwistProper.isTwistProper {Θ : Type*} {family : Θ → CPELoss}
    (h : IsStrictlyTwistProper family) : IsTwistProper family := by
  intro ηc hηc ηt hηt
  obtain ⟨θ, hθ⟩ := h ηc hηc ηt hηt
  exact ⟨θ, hθ ▸ Set.mem_singleton ηc⟩

/-! ### Logit transform, Hölder conjugate, and extended `α`-loss -/

/-- Logit transform `ι(u) = log(u / (1 - u))` for `u ∈ (0, 1)` (`main.tex:458`). -/
noncomputable def logit (u : ℝ) : ℝ :=
  Real.log (u / (1 - u))

lemma logit_def (u : ℝ) : logit u = Real.log (u / (1 - u)) := by rfl

lemma logit_half : logit (1 / 2) = 0 := by
  norm_num [logit]

@[simp]
lemma logit_two_inv : logit 2⁻¹ = 0 := by
  norm_num [logit]

lemma logit_one_sub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    logit (1 - u) = -logit u := by
  have h1 : 0 < u := hu.1
  have h2 : 0 < 1 - u := sub_pos.mpr hu.2
  rw [logit, logit, sub_sub_cancel, ← Real.log_inv, inv_div]

@[simp]
lemma logit_sigmoid (x : ℝ) : logit (Real.sigmoid x) = x := by
  rw [logit, Real.sigmoid_def]
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : 0 < 1 + Real.exp (-x) := by linarith
  have hsub : 1 - (1 + Real.exp (-x))⁻¹ = Real.exp (-x) / (1 + Real.exp (-x)) := by
    field_simp
    ring
  rw [hsub, inv_eq_one_div, div_div_div_cancel_right₀ hden.ne', one_div,
    Real.exp_neg, inv_inv, Real.log_exp]

@[simp]
lemma sigmoid_logit {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Real.sigmoid (logit u) = u := by
  have hpos : 0 < u := hu.1
  have hlt : 0 < 1 - u := sub_pos.mpr hu.2
  rw [Real.sigmoid_def, logit, ← Real.log_inv, inv_div, Real.exp_log (div_pos hlt hpos)]
  field_simp
  ring

lemma strictMonoOn_logit : StrictMonoOn logit (Ioo 0 1) := by
  intro a ha b hb hab
  have h1 : 0 < a := ha.1
  have h2 : 0 < 1 - a := sub_pos.mpr ha.2
  have h3 : 0 < b := hb.1
  have h4 : 0 < 1 - b := sub_pos.mpr hb.2
  rw [logit, logit]
  apply Real.log_lt_log (div_pos h1 h2)
  rw [div_lt_div_iff₀ h2 h4]
  nlinarith

lemma logit_neg_of_lt_half {u : ℝ} (h0 : 0 < u) (hu : u < 1 / 2) : logit u < 0 := by
  rw [← logit_half]
  exact strictMonoOn_logit ⟨h0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hu

lemma logit_pos_of_gt_half {u : ℝ} (hu : 1 / 2 < u) (h1 : u < 1) : 0 < logit u := by
  rw [← logit_half]
  exact strictMonoOn_logit ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ hu

lemma logit_eq_zero_iff {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    logit u = 0 ↔ u = 1 / 2 := by
  constructor
  · intro h
    have := congrArg Real.sigmoid h
    rw [sigmoid_logit hu, Real.sigmoid_zero] at this
    norm_num at this
    exact this
  · rintro rfl
    exact logit_half

/-- Hölder conjugate exponent `αᶜ = α / (α - 1)` satisfying `1 / αᶜ + 1 / α = 1`
(`main.tex:1660`). -/
noncomputable def holderConj (α : ℝ) : ℝ :=
  α / (α - 1)

lemma holderConj_def (α : ℝ) : holderConj α = α / (α - 1) := by rfl

lemma inv_holderConj_add_inv {α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ 1) :
    (holderConj α)⁻¹ + α⁻¹ = 1 := by
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [holderConj, inv_div]
  field_simp
  ring

/-- Positive-parameter branch `ℓ₁^α(u)` for `α > 0` (`main.tex:441, 444`), preserving exact
continuous limits `+∞` at `u = 0` when `0 < α ≤ 1` and `α / (α - 1)` at `u = 0` when `α > 1`. -/
noncomputable def alphaLossPosBranch (α u : ℝ) : EReal :=
  if α = 1 then
    if u ≤ 0 then ⊤ else ((-Real.log u : ℝ) : EReal)
  else if u ≤ 0 then
    if α < 1 then ⊤ else ((α / (α - 1) : ℝ) : EReal)
  else
    (((α / (α - 1)) * (1 - u ^ ((α - 1) / α)) : ℝ) : EReal)

/-- Positive-class partial loss `ℓ₁^α(u)` for extended hyperparameter `α ∈ [-∞, +∞]` (`EReal`)
(`main.tex:437–450`). -/
noncomputable def alphaLossPos (α : EReal) (u : ℝ) : EReal :=
  if α = ⊥ then (u : EReal)
  else if α = ⊤ then ((1 - u : ℝ) : EReal)
  else
    let a := α.toReal
    if a = 0 then ⊤
    else if 0 < a then alphaLossPosBranch a u
    else alphaLossPosBranch (-a) (1 - u)

/-- Extended `α`-loss family on `α ∈ [-∞, +∞]` (`main.tex:437–450`),
defined symmetrically via `ℓ₋₁^α(u) = ℓ₁^α(1 - u)`. -/
noncomputable def alphaLoss (α : EReal) : CPELoss where
  lossPos u := alphaLossPos α u
  lossNeg u := alphaLossPos α (1 - u)

lemma alphaLoss_def (α : EReal) :
    alphaLoss α = ⟨alphaLossPos α, fun u ↦ alphaLossPos α (1 - u)⟩ := by rfl

@[simp]
lemma alphaLoss_lossPos (α : EReal) (u : ℝ) :
    (alphaLoss α).lossPos u = alphaLossPos α u := by rfl

@[simp]
lemma alphaLoss_lossNeg (α : EReal) (u : ℝ) :
    (alphaLoss α).lossNeg u = alphaLossPos α (1 - u) := by rfl

@[simp]
lemma alphaLossPos_zero (u : ℝ) : alphaLossPos 0 u = ⊤ := by
  simp [alphaLossPos]

@[simp]
lemma alphaLossPos_top (u : ℝ) : alphaLossPos ⊤ u = ((1 - u : ℝ) : EReal) := by
  simp [alphaLossPos]

@[simp]
lemma alphaLossPos_bot (u : ℝ) : alphaLossPos ⊥ u = (u : EReal) := by
  simp [alphaLossPos]

lemma alphaLoss_zero_lossPos (u : ℝ) : (alphaLoss 0).lossPos u = ⊤ := by
  simp

lemma alphaLoss_zero_lossNeg (u : ℝ) : (alphaLoss 0).lossNeg u = ⊤ := by
  simp

lemma alphaLoss_top_lossPos (u : ℝ) : (alphaLoss ⊤).lossPos u = ((1 - u : ℝ) : EReal) := by
  simp

lemma alphaLoss_top_lossNeg (u : ℝ) : (alphaLoss ⊤).lossNeg u = (u : EReal) := by
  simp

lemma alphaLoss_bot_lossPos (u : ℝ) : (alphaLoss ⊥).lossPos u = (u : EReal) := by
  simp

lemma alphaLoss_bot_lossNeg (u : ℝ) : (alphaLoss ⊥).lossNeg u = ((1 - u : ℝ) : EReal) := by
  simp

lemma alphaLoss_one_lossPos_of_pos {u : ℝ} (hu : 0 < u) :
    (alphaLoss 1).lossPos u = ((-Real.log u : ℝ) : EReal) := by
  have hle : ¬ u ≤ 0 := not_le.mpr hu
  have hbot : (1 : EReal) ≠ ⊥ := by decide
  have htop : (1 : EReal) ≠ ⊤ := by decide
  simp [alphaLoss, alphaLossPos, alphaLossPosBranch, hbot, htop, hle]

lemma alphaLoss_one_lossPos_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    (alphaLoss 1).lossPos u = ⊤ := by
  have hbot : (1 : EReal) ≠ ⊥ := by decide
  have htop : (1 : EReal) ≠ ⊤ := by decide
  simp [alphaLoss, alphaLossPos, alphaLossPosBranch, hbot, htop, hu]

lemma alphaLoss_coe_lossPos_of_pos {α u : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hu : 0 < u) :
    (alphaLoss (α : EReal)).lossPos u =
      (((α / (α - 1)) * (1 - u ^ ((α - 1) / α)) : ℝ) : EReal) := by
  have hle : ¬ u ≤ 0 := not_le.mpr hu
  simp [alphaLoss, alphaLossPos, alphaLossPosBranch, hα.ne', hα, hα1, hle]

lemma alphaLoss_coe_lossPos_of_nonpos_of_lt_one {α u : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hu : u ≤ 0) :
    (alphaLoss (α : EReal)).lossPos u = ⊤ := by
  simp [alphaLoss, alphaLossPos, alphaLossPosBranch, hα.ne', hα, hα1.ne, hα1, hu]

lemma alphaLoss_coe_lossPos_of_nonpos_of_one_lt {α u : ℝ}
    (hα1 : 1 < α) (hu : u ≤ 0) :
    (alphaLoss (α : EReal)).lossPos u = ((α / (α - 1) : ℝ) : EReal) := by
  have hα : 0 < α := by linarith
  have hlt : ¬ α < 1 := not_lt.mpr hα1.le
  simp [alphaLoss, alphaLossPos, alphaLossPosBranch, hα.ne', hα, hα1.ne', hlt, hu]

lemma alphaLoss_coe_neg {α : ℝ} (hα : α < 0) (u : ℝ) :
    (alphaLoss (α : EReal)).lossPos u = (alphaLoss ((-α : ℝ) : EReal)).lossNeg u := by
  have hne : α ≠ 0 := hα.ne
  have hpos : ¬ 0 < α := not_lt.mpr hα.le
  have hneg_pos : 0 < -α := neg_pos.mpr hα
  simp [alphaLoss, alphaLossPos, hne, hpos, hneg_pos.ne', hneg_pos]

lemma isSymmetric_alphaLoss (α : EReal) : (alphaLoss α).IsSymmetric := by
  intro u _
  simp [sub_sub_cancel]

/-- Scalar `α`-tilted probability `u^α / (u^α + (1 - u)^α)` (`main.tex:464, 474`). -/
noncomputable def alphaTiltedProb (α u : ℝ) : ℝ :=
  u ^ α / (u ^ α + (1 - u) ^ α)

lemma alphaTiltedProb_def (α u : ℝ) :
    alphaTiltedProb α u = u ^ α / (u ^ α + (1 - u) ^ α) := by rfl

@[simp]
lemma alphaTiltedProb_zero {u : ℝ} : alphaTiltedProb 0 u = 1 / 2 := by
  norm_num [alphaTiltedProb]

@[simp]
lemma alphaTiltedProb_one {u : ℝ} : alphaTiltedProb 1 u = u := by
  simp [alphaTiltedProb]

lemma alphaTiltedProb_half (α : ℝ) : alphaTiltedProb α (1 / 2) = 1 / 2 := by
  have hpos : 0 < (1 / 2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [alphaTiltedProb, hsub]
  field_simp
  ring

@[simp]
lemma alphaTiltedProb_two_inv (α : ℝ) : alphaTiltedProb α 2⁻¹ = 2⁻¹ := by
  simpa [one_div] using alphaTiltedProb_half α

lemma alphaTiltedProb_one_sub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    alphaTiltedProb α (1 - u) = 1 - alphaTiltedProb α u := by
  have hp0 : 0 < u ^ α := Real.rpow_pos_of_pos hu.1 α
  have hp1 : 0 < (1 - u) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr hu.2) α
  have hsum : u ^ α + (1 - u) ^ α ≠ 0 := by linarith
  rw [alphaTiltedProb, alphaTiltedProb, sub_sub_cancel, add_comm]
  field_simp
  ring

lemma alphaTiltedProb_neg_alpha {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    alphaTiltedProb (-α) (1 - u) = alphaTiltedProb α u := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hp0 : 0 < u ^ α := Real.rpow_pos_of_pos hu0 α
  have hp1 : 0 < (1 - u) ^ α := Real.rpow_pos_of_pos hu1 α
  rw [alphaTiltedProb, alphaTiltedProb, sub_sub_cancel, Real.rpow_neg hu0.le, Real.rpow_neg hu1.le]
  field_simp

lemma alphaTiltedProb_eq_sigmoid_mul_logit {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    alphaTiltedProb α u = Real.sigmoid (α * logit u) := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hp0 : 0 < u ^ α := Real.rpow_pos_of_pos hu0 α
  have hp1 : 0 < (1 - u) ^ α := Real.rpow_pos_of_pos hu1 α
  have hdiv : 0 < (1 - u) / u := div_pos hu1 hu0
  have hlog : -(α * logit u) = α * Real.log ((1 - u) / u) := by
    rw [logit, ← mul_neg, ← Real.log_inv, inv_div]
  rw [alphaTiltedProb, Real.sigmoid_def, hlog, mul_comm α, ← Real.rpow_def_of_pos hdiv,
    Real.div_rpow hu1.le hu0.le]
  field_simp

lemma alphaTiltedProb_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    alphaTiltedProb α u ∈ Ioo 0 1 := by
  rw [alphaTiltedProb_eq_sigmoid_mul_logit hu]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

end Papers.arxiv_2106_09920
