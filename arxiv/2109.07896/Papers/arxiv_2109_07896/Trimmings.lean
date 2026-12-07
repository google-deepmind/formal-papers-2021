module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrián Esteban-Pérez and Juan M. Morales, "Distributionally Robust Optimal Power Flow with
Contextual Information", arXiv:2109.07896v3 (2021), https://arxiv.org/abs/2109.07896.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.ChanceConstrained.TrimmingAmbiguity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2109_07896.Network

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Trimmings-Based Contextual Ambiguity Set and DRCC-OPF Formulation

Formalization of Sections 2.2–2.3 of Adrián Esteban-Pérez and Juan M. Morales,
*Distributionally Robust Optimal Power Flow with Contextual Information* (`arXiv:2109.07896v3`),
all inside `namespace Papers.arxiv_2109_07896.DCOPF`:

1. **Joint feature-error space and 1-Wasserstein metric**: `JointSpace`, coordinatewise
   `ℓ₁`-norm and distance identities (`jointSpace_norm_eq`, `jointSpace_norm_sub_eq`,
   `jointSpace_dist_eq`), and `opfWassersteinDist` over `JointSpace W`.
2. **Empirical `(1 - α)`-trimmings and Example 1**: `opfTrimmingSet` (built directly on
   `ChanceConstrained.empiricalTrimmingSet`), bridge to `ProbabilityTheory.measureTrimmingSet`,
   and full verification of all five measures in Example 1 (`N = 3`, `α = 1 / 2`).
3. **Minimum transportation budget and ambiguity set**: `opfMinTransportBudget` and
   `opfAmbiguitySet` (built directly on `ChanceConstrained.minTransportBudget` and
   `ChanceConstrained.trimmingsWassersteinBall`), closed-form formula, attainment, nonemptiness
   threshold, convexity, and weak compactness in `ProbabilityMeasure (JointSpace W)`.
4. **DRCC-OPF model**: `opfWorstCaseExpectedCost` (with boundedness, monotonicity, and
   attainment), `opfConstraintAt`, `card_opfConstraintIndex`, `opfJointConstraintFun`,
   `IsOPFChanceFeasible` (built on `ChanceConstrained.IsDRJCCFeasible`), and `IsDRCCOPFFeasible`.
5. **Three-bus DRCC-OPF witnesses**: exact evaluation of the minimum transportation budget and
   worst-case expected cost, positive feasibility witness for `sampleThreeBusGrid`, and negative
   witness when upward reserves are shrunk below the worst-case disturbance.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2109_07896.DCOPF`:

- `JointSpace`, `jointSpace_norm_eq`, `jointSpace_norm_sub_eq`, `jointSpace_dist_eq`,
  `opfWassersteinDist`, `opfWassersteinDist_def`, `opfWassersteinDist_self`,
  `opfWassersteinDist_comm`, `opfWassersteinDist_triangle`, `opfWassersteinDist_eq_zero_iff`.
- `opfTrimmingSet`, `opfTrimmingSet_def`, `mem_opfTrimmingSet_iff`,
  `opfTrimmingSet_eq_measureTrimmingSet`, `jointPair1`, `exampleOneSample`, `exampleOneQHat`,
  `exampleOneQ`, `exampleOneP`, `exampleOneS`, `exampleOneV`,
  `exampleOneQHat_mem_opfTrimmingSet`, `exampleOneQ_mem_opfTrimmingSet`,
  `exampleOneP_notMem_opfTrimmingSet`, `exampleOneS_mem_opfTrimmingSet`,
  `exampleOneV_notMem_opfTrimmingSet`.
- `opfMinTransportBudget`, `opfMinTransportBudget_def`, `opfMinTransportBudget_nonneg`,
  `opfMinTransportBudget_eq_formula`, `exists_optimal_opfMinTransportBudget`, `opfAmbiguitySet`,
  `opfAmbiguitySet_def`, `mem_opfAmbiguitySet_iff`, `opfAmbiguitySet_nonempty_iff`,
  `convex_opfAmbiguitySet`, `isCompact_opfAmbiguitySet_probabilityMeasure`.
- `opfWorstCaseExpectedCost`, `opfWorstCaseExpectedCost_def`,
  `bddAbove_opfWorstCaseExpectedCost`, `opfWorstCaseExpectedCost_mono_radius`,
  `exists_optimal_opfWorstCaseExpectedCost`, `opfConstraintAt`, `card_opfConstraintIndex`,
  `opfJointConstraintFun`, `jointSatisfied_opfJointConstraintFun_iff`, `IsOPFChanceFeasible`,
  `isOPFChanceFeasible_iff_forall_prob_ge`, `IsDRCCOPFFeasible`.
- `threeBusTrainSample`, `opfMinTransportBudget_threeBus_witness`,
  `opfWorstCaseExpectedCost_threeBus_witness`, `isDRCCOPFFeasible_threeBus_witness`,
  `threeBusShrunkDispatch`, `not_isDRCCOPFFeasible_threeBus_shrunk_witness`.

## Source correspondence

Corresponds to `arxiv_new.tex`:

- Section 2.2:
  `opfWorstCaseExpectedCost`, `opfConstraintAt`, `opfJointConstraintFun`, `IsOPFChanceFeasible`,
  `IsDRCCOPFFeasible`.
- Section 2.3: `JointSpace`, `jointSpace_norm_sub_eq`, `opfWassersteinDist`.
- Section 2.3 (Definition 2 and Example 1, `arxiv_new.tex:397-420`): `opfTrimmingSet`,
  `opfTrimmingSet_eq_measureTrimmingSet`, `exampleOneQHat_mem_opfTrimmingSet`,
  `exampleOneQ_mem_opfTrimmingSet`, `exampleOneP_notMem_opfTrimmingSet`,
  `exampleOneS_mem_opfTrimmingSet`, `exampleOneV_notMem_opfTrimmingSet`.
- Section 2.3:
  `opfMinTransportBudget`, `opfMinTransportBudget_eq_formula`,
  `exists_optimal_opfMinTransportBudget`, `opfAmbiguitySet`, `opfAmbiguitySet_nonempty_iff`,
  `convex_opfAmbiguitySet`, `isCompact_opfAmbiguitySet_probabilityMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07896.DCOPF

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

/-! ### 1. Joint feature-error space and 1-Wasserstein metric -/

section WassersteinMetric

open TauCeti (wassersteinEDist_self wassersteinEDist_comm wassersteinEDist_triangle
  wassersteinEDist_eq_zero_iff)

/-- Joint feature-error space `\Xi \subseteq \mathbb{R}^{|\mathcal{W}|} \times
\mathbb{R}^{|\mathcal{W}|}` equipped with the product `\ell_1`-norm. -/
abbrev JointSpace (W : Type*) :=
  WithLp 1 (PiLp 1 (fun _ : W ↦ ℝ) × PiLp 1 (fun _ : W ↦ ℝ))

variable {W : Type*} [Fintype W]

/-- Exact `\ell_1`-norm expansion on `JointSpace W`:
`‖x‖ = ∑ m, |x.fst m| + ∑ m, |x.snd m|`. -/
theorem jointSpace_norm_eq (x : JointSpace W) :
    ‖x‖ = ∑ m, |x.fst m| + ∑ m, |x.snd m| := by
  rw [WithLp.prod_norm_eq_add (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one,
    PiLp.norm_eq_of_L1, Real.norm_eq_abs]

/-- Coordinatewise `\ell_1`-norm identity for differences on `JointSpace W`:
`‖x - y‖ = ∑ m, |x.fst m - y.fst m| + ∑ m, |x.snd m - y.snd m|`. -/
theorem jointSpace_norm_sub_eq (x y : JointSpace W) :
    ‖x - y‖ = ∑ m, |x.fst m - y.fst m| + ∑ m, |x.snd m - y.snd m| := by
  simpa only [WithLp.sub_fst, WithLp.sub_snd, PiLp.sub_apply] using
    jointSpace_norm_eq (x - y)

/-- Coordinatewise `\ell_1`-distance identity on `JointSpace W`:
`dist x y = ∑ m, |x.fst m - y.fst m| + ∑ m, |x.snd m - y.snd m|`. -/
theorem jointSpace_dist_eq (x y : JointSpace W) :
    dist x y = ∑ m, |x.fst m - y.fst m| + ∑ m, |x.snd m - y.snd m| := by
  rw [dist_eq_norm, jointSpace_norm_sub_eq]

/-- Extended `1`-Wasserstein distance `W_1(P, Q)` on `JointSpace W` with respect to the
`\ell_1` ground metric. -/
@[expose] noncomputable def opfWassersteinDist (P Q : Measure (JointSpace W)) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 1 P Q

/-- Definitional unfolding of `opfWassersteinDist`. -/
theorem opfWassersteinDist_def (P Q : Measure (JointSpace W)) :
    opfWassersteinDist P Q = TauCeti.wassersteinEDist 1 P Q := rfl

/-- Reflexivity of `opfWassersteinDist`. -/
@[simp] theorem opfWassersteinDist_self (P : Measure (JointSpace W)) :
    opfWassersteinDist P P = 0 := by
  rw [opfWassersteinDist_def]
  exact wassersteinEDist_self 1 P

/-- Symmetry of `opfWassersteinDist`. -/
theorem opfWassersteinDist_comm (P Q : Measure (JointSpace W)) :
    opfWassersteinDist P Q = opfWassersteinDist Q P := by
  rw [opfWassersteinDist_def, opfWassersteinDist_def]
  exact wassersteinEDist_comm measurable_edist 1 P Q

/-- Triangle inequality for `opfWassersteinDist` with a finite intermediate measure. -/
theorem opfWassersteinDist_triangle (P Q R : Measure (JointSpace W)) [IsFiniteMeasure Q] :
    opfWassersteinDist P R ≤ opfWassersteinDist P Q + opfWassersteinDist Q R := by
  rw [opfWassersteinDist_def, opfWassersteinDist_def, opfWassersteinDist_def]
  exact wassersteinEDist_triangle measurable_edist (by simp) P Q R

/-- Separation of finite measures under `opfWassersteinDist`: `W_1(P, Q) = 0` iff `P = Q`
when `IsFiniteMeasure P`. -/
theorem opfWassersteinDist_eq_zero_iff (P Q : Measure (JointSpace W)) [IsFiniteMeasure P] :
    opfWassersteinDist P Q = 0 ↔ P = Q := by
  rw [opfWassersteinDist_def]
  exact wassersteinEDist_eq_zero_iff (by simp) (by simp) P Q

end WassersteinMetric

/-! ### 2. Empirical `(1 - α)`-trimmings and Example 1 -/

section EmpiricalTrimmings

variable {W : Type*} {N : ℕ}

/-- The set `\mathcal{R}_{1 - α}(\widehat{\mathbb{Q}}_N)` of empirical `(1 - α)`-trimmings
of joint samples `ξ : Fin N → JointSpace W`. -/
@[expose] noncomputable def opfTrimmingSet (α : ℝ) (ξ : Fin N → JointSpace W) :
    Set (Measure (JointSpace W)) :=
  ChanceConstrained.empiricalTrimmingSet α ξ

/-- Definitional unfolding of `opfTrimmingSet`. -/
theorem opfTrimmingSet_def (α : ℝ) (ξ : Fin N → JointSpace W) :
    opfTrimmingSet α ξ = ChanceConstrained.empiricalTrimmingSet α ξ := rfl

/-- Membership characterization for `opfTrimmingSet`. -/
@[grind =]
theorem mem_opfTrimmingSet_iff {α : ℝ} {ξ : Fin N → JointSpace W} {B : Measure (JointSpace W)} :
    B ∈ opfTrimmingSet α ξ ↔
      ∃ b : Fin N → ℝ, ChanceConstrained.IsEmpiricalTrimmingWeights α b ∧
        B = finiteProbMeasure ξ b :=
  ChanceConstrained.mem_empiricalTrimmingSet_iff

/-- Every measure in `opfTrimmingSet` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_opfTrimmingSet {α : ℝ} {ξ : Fin N → JointSpace W}
    {B : Measure (JointSpace W)} (hB : B ∈ opfTrimmingSet α ξ) : IsProbabilityMeasure B :=
  ChanceConstrained.isProbabilityMeasure_of_mem_empiricalTrimmingSet hB

/-- At `α = 1` with `0 < N`, `opfTrimmingSet 1 ξ` collapses to the singleton empirical
measure. -/
theorem opfTrimmingSet_one (hN : 0 < N) (ξ : Fin N → JointSpace W) :
    opfTrimmingSet 1 ξ =
      {(TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (JointSpace W))} :=
  ChanceConstrained.empiricalTrimmingSet_one hN ξ

/-- Antitonicity of `opfTrimmingSet` in `α`: for `0 < α₁ ≤ α₂`,
`opfTrimmingSet α₂ ξ ⊆ opfTrimmingSet α₁ ξ`. -/
theorem opfTrimmingSet_antitone_alpha {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (ξ : Fin N → JointSpace W) :
    opfTrimmingSet α₂ ξ ⊆ opfTrimmingSet α₁ ξ :=
  ChanceConstrained.empiricalTrimmingSet_antitone_alpha hα₁ hα ξ

/-- Closure of `opfTrimmingSet` under convex combinations
`ENNReal.ofReal t • B₁ + ENNReal.ofReal (1 - t) • B₂` for `t ∈ [0, 1]`. -/
theorem convex_opfTrimmingSet (α : ℝ) (ξ : Fin N → JointSpace W) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {B₁ B₂ : Measure (JointSpace W)}
    (hB₁ : B₁ ∈ opfTrimmingSet α ξ) (hB₂ : B₂ ∈ opfTrimmingSet α ξ) :
    ENNReal.ofReal t • B₁ + ENNReal.ofReal (1 - t) • B₂ ∈ opfTrimmingSet α ξ :=
  ChanceConstrained.convex_empiricalTrimmingSet α ξ ht hB₁ hB₂

/-- Bridge identifying `opfTrimmingSet α ξ` with `ProbabilityTheory.measureTrimmingSet
(1 - α)` of the empirical measure for `0 < N` and `0 < α`. -/
theorem opfTrimmingSet_eq_measureTrimmingSet [Finite W] (hN : 0 < N) {α : ℝ} (hα0 : 0 < α)
    (ξ : Fin N → JointSpace W) :
    opfTrimmingSet α ξ =
      measureTrimmingSet (1 - α)
        (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (JointSpace W)) := by
  let _ := Fintype.ofFinite W
  exact ChanceConstrained.empiricalTrimmingSet_eq_measureTrimmingSet hN hα0 ξ

/-- Weak compactness of `opfTrimmingSet α ξ` in `ProbabilityMeasure (JointSpace W)`. -/
theorem isCompact_opfTrimmingSet_probabilityMeasure [Finite W] (α : ℝ)
    (ξ : Fin N → JointSpace W) :
    IsCompact {B : ProbabilityMeasure (JointSpace W) |
      (B : Measure (JointSpace W)) ∈ opfTrimmingSet α ξ} := by
  let _ := Fintype.ofFinite W
  exact ChanceConstrained.isCompact_empiricalTrimmingSet_probabilityMeasure α ξ

end EmpiricalTrimmings

section ExampleOne

/-- Canonical embedding of a scalar pair `(z, ω) ∈ ℝ × ℝ` into `JointSpace (Fin 1)`. -/
@[expose] noncomputable def jointPair1 (z ω : ℝ) : JointSpace (Fin 1) :=
  WithLp.toLp 1 (WithLp.toLp 1 (fun _ : Fin 1 ↦ z), WithLp.toLp 1 (fun _ : Fin 1 ↦ ω))

@[simp] theorem jointPair1_fst (z ω : ℝ) (i : Fin 1) : (jointPair1 z ω).fst i = z := rfl
@[simp] theorem jointPair1_snd (z ω : ℝ) (i : Fin 1) : (jointPair1 z ω).snd i = ω := rfl

/-- Equality of embedded scalar pairs in `JointSpace (Fin 1)`. -/
@[simp] theorem jointPair1_inj {z₁ ω₁ z₂ ω₂ : ℝ} :
    jointPair1 z₁ ω₁ = jointPair1 z₂ ω₂ ↔ z₁ = z₂ ∧ ω₁ = ω₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hf : (jointPair1 z₁ ω₁).fst 0 = (jointPair1 z₂ ω₂).fst 0 :=
      congrArg (fun p : JointSpace (Fin 1) ↦ p.fst 0) h
    have hs : (jointPair1 z₁ ω₁).snd 0 = (jointPair1 z₂ ω₂).snd 0 :=
      congrArg (fun p : JointSpace (Fin 1) ↦ p.snd 0) h
    simpa using And.intro hf hs
  · rintro ⟨rfl, rfl⟩; rfl

/-- Three-point joint sample `ξ = ![(1, 0), (0, 5), (2, 3)]` (`N = 3`). -/
@[expose] noncomputable def exampleOneSample : Fin 3 → JointSpace (Fin 1) :=
  ![jointPair1 1 0, jointPair1 0 5, jointPair1 2 3]

/-- Uniform empirical measure `\widehat{\mathbb{Q}}_3 = \frac{1}{3}(\delta_{(1,0)} +
\delta_{(0,5)} + \delta_{(2,3)})` on `exampleOneSample`. -/
@[expose] noncomputable def exampleOneQHat : Measure (JointSpace (Fin 1)) :=
  ENNReal.ofReal (1 / 3) • Measure.dirac (jointPair1 1 0) +
    ENNReal.ofReal (1 / 3) • Measure.dirac (jointPair1 0 5) +
    ENNReal.ofReal (1 / 3) • Measure.dirac (jointPair1 2 3)

/-- Reweighted discrete measure `\mathcal{Q} = \frac{2}{3}\delta_{(1,0)} +
\frac{1}{3}\delta_{(0,5)}` on `exampleOneSample`. -/
@[expose] noncomputable def exampleOneQ : Measure (JointSpace (Fin 1)) :=
  ENNReal.ofReal (2 / 3) • Measure.dirac (jointPair1 1 0) +
    ENNReal.ofReal (1 / 3) • Measure.dirac (jointPair1 0 5)

/-- Point-mass measure `\mathcal{P} = \delta_{(1,0)}` on the first point of `exampleOneSample`. -/
@[expose] noncomputable def exampleOneP : Measure (JointSpace (Fin 1)) :=
  Measure.dirac (jointPair1 1 0)

/-- Reweighted discrete measure `\mathcal{S} = \frac{2}{3}\delta_{(1,0)} +
\frac{1}{6}\delta_{(0,5)} + \frac{1}{6}\delta_{(2,3)}` on `exampleOneSample`. -/
@[expose] noncomputable def exampleOneS : Measure (JointSpace (Fin 1)) :=
  ENNReal.ofReal (2 / 3) • Measure.dirac (jointPair1 1 0) +
    ENNReal.ofReal (1 / 6) • Measure.dirac (jointPair1 0 5) +
    ENNReal.ofReal (1 / 6) • Measure.dirac (jointPair1 2 3)

/-- Reweighted discrete measure `\mathcal{V} = \frac{3}{4}\delta_{(1,0)} +
\frac{1}{12}\delta_{(0,5)} + \frac{2}{12}\delta_{(2,3)}` on `exampleOneSample`. -/
@[expose] noncomputable def exampleOneV : Measure (JointSpace (Fin 1)) :=
  ENNReal.ofReal (3 / 4) • Measure.dirac (jointPair1 1 0) +
    ENNReal.ofReal (1 / 12) • Measure.dirac (jointPair1 0 5) +
    ENNReal.ofReal (2 / 12) • Measure.dirac (jointPair1 2 3)

/-- `exampleOneQHat` coincides with the empirical finite measure of `exampleOneSample`. -/
theorem exampleOneQHat_eq_empiricalFiniteMeasure :
    exampleOneQHat =
      (TauCeti.Probability.empiricalFiniteMeasure exampleOneSample :
        Measure (JointSpace (Fin 1))) := by
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Fintype.card_fin, Fin.sum_univ_three]
  have hinv : (((3 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    norm_cast
  have h0 : exampleOneSample 0 = jointPair1 1 0 := rfl
  have h1 : exampleOneSample 1 = jointPair1 0 5 := rfl
  have h2 : exampleOneSample 2 = jointPair1 2 3 := rfl
  rw [h0, h1, h2, hinv]
  simp only [exampleOneQHat, add_assoc]

private lemma finiteProbMeasure_exampleOneSample_singleton_zero (b : Fin 3 → ℝ) :
    finiteProbMeasure exampleOneSample b {jointPair1 1 0} = ENNReal.ofReal (b 0) := by
  rw [finiteProbMeasure_apply_of_measurableSingletonClass, Fin.sum_univ_three]
  have h0 : exampleOneSample 0 ∈ ({jointPair1 1 0} : Set (JointSpace (Fin 1))) := rfl
  have h1 : exampleOneSample 1 ∉ ({jointPair1 1 0} : Set (JointSpace (Fin 1))) := by
    simp [exampleOneSample]
  have h2 : exampleOneSample 2 ∉ ({jointPair1 1 0} : Set (JointSpace (Fin 1))) := by
    simp [exampleOneSample]
  rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  simp

private lemma finiteProbMeasure_exampleOneSample_eq_sum (b : Fin 3 → ℝ) :
    finiteProbMeasure exampleOneSample b =
      ENNReal.ofReal (b 0) • Measure.dirac (jointPair1 1 0) +
        ENNReal.ofReal (b 1) • Measure.dirac (jointPair1 0 5) +
        ENNReal.ofReal (b 2) • Measure.dirac (jointPair1 2 3) := by
  rw [finiteProbMeasure_def, Fin.sum_univ_three]
  have h0 : exampleOneSample 0 = jointPair1 1 0 := rfl
  have h1 : exampleOneSample 1 = jointPair1 0 5 := rfl
  have h2 : exampleOneSample 2 = jointPair1 2 3 := rfl
  rw [h0, h1, h2, add_assoc]

private lemma notMem_opfTrimmingSet_exampleOne_of_mass_gt {μ : Measure (JointSpace (Fin 1))}
    {r : ℝ} (hr : 2 / 3 < r) (hμ : ENNReal.ofReal r ≤ μ {jointPair1 1 0}) :
    μ ∉ opfTrimmingSet (1 / 2) exampleOneSample := by
  rw [mem_opfTrimmingSet_iff]
  rintro ⟨b, hb, rfl⟩
  rw [finiteProbMeasure_exampleOneSample_singleton_zero] at hμ
  have hb0 : b 0 ≤ 2 / 3 := by
    have hle := ChanceConstrained.IsEmpiricalTrimmingWeights.le_bound hb 0
    simpa [Fin.isValue] using hle.trans_eq (by norm_num)
  have hle : ENNReal.ofReal r ≤ ENNReal.ofReal (2 / 3) :=
    hμ.trans (ENNReal.ofReal_le_ofReal hb0)
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  linarith

/-- At `α = 1 / 2` and `N = 3`, `exampleOneQHat` belongs to `opfTrimmingSet (1 / 2)
exampleOneSample`. -/
theorem exampleOneQHat_mem_opfTrimmingSet :
    exampleOneQHat ∈ opfTrimmingSet (1 / 2) exampleOneSample := by
  rw [exampleOneQHat_eq_empiricalFiniteMeasure, opfTrimmingSet_def]
  exact ChanceConstrained.empiricalFiniteMeasure_mem_empiricalTrimmingSet (by norm_num)
    (by norm_num) (by norm_num) exampleOneSample

/-- At `α = 1 / 2` and `N = 3`, `exampleOneQ` belongs to `opfTrimmingSet (1 / 2)
exampleOneSample`. -/
theorem exampleOneQ_mem_opfTrimmingSet :
    exampleOneQ ∈ opfTrimmingSet (1 / 2) exampleOneSample := by
  rw [mem_opfTrimmingSet_iff]
  refine ⟨![2 / 3, 1 / 3, 0], ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · rw [finiteProbMeasure_exampleOneSample_eq_sum]; simp [exampleOneQ]

/-- At `α = 1 / 2` and `N = 3`, `exampleOneP = δ_{(1, 0)}` does not belong to
`opfTrimmingSet (1 / 2) exampleOneSample` since unit mass on `(1, 0)` exceeds
`(3 * (1 / 2))⁻¹ = 2 / 3`. -/
theorem exampleOneP_notMem_opfTrimmingSet :
    exampleOneP ∉ opfTrimmingSet (1 / 2) exampleOneSample := by
  refine notMem_opfTrimmingSet_exampleOne_of_mass_gt (r := 1) (by norm_num) ?_
  rw [exampleOneP, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, ENNReal.ofReal_one]

/-- At `α = 1 / 2` and `N = 3`, `exampleOneS` belongs to `opfTrimmingSet (1 / 2)
exampleOneSample`. -/
theorem exampleOneS_mem_opfTrimmingSet :
    exampleOneS ∈ opfTrimmingSet (1 / 2) exampleOneSample := by
  rw [mem_opfTrimmingSet_iff]
  refine ⟨![2 / 3, 1 / 6, 1 / 6], ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · rw [finiteProbMeasure_exampleOneSample_eq_sum]; simp [exampleOneS, add_assoc]

/-- At `α = 1 / 2` and `N = 3`, `exampleOneV` does not belong to `opfTrimmingSet (1 / 2)
exampleOneSample` because its first weight `3 / 4` exceeds `2 / 3`. -/
theorem exampleOneV_notMem_opfTrimmingSet :
    exampleOneV ∉ opfTrimmingSet (1 / 2) exampleOneSample := by
  refine notMem_opfTrimmingSet_exampleOne_of_mass_gt (r := 3 / 4) (by norm_num) ?_
  have h10_ne_05 : jointPair1 1 0 ≠ jointPair1 0 5 := by simp
  have h10_ne_23 : jointPair1 1 0 ≠ jointPair1 2 3 := by simp
  simp [exampleOneV, Measure.dirac_apply' _ (measurableSet_singleton _),
    h10_ne_05.symm, h10_ne_23.symm]

end ExampleOne

/-! ### 3. Minimum transportation budget and trimmings-based ambiguity set -/

section AmbiguitySet

/-- Minimum transportation budget `\underline{\rho}_{N\alpha}` required to transport an
empirical `(1 - α)`-trimming of `ξ` onto `contextEvent zStar f grid.windCap`. -/
@[expose] noncomputable def opfMinTransportBudget {B L G W : Type*} [Fintype W] {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α : ℝ) : ℝ :=
  ChanceConstrained.minTransportBudget α ξ
    (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap)

/-- Definitional unfolding of `opfMinTransportBudget`. -/
theorem opfMinTransportBudget_def {B L G W : Type*} [Fintype W] {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α : ℝ) :
    opfMinTransportBudget grid zStar f ξ α =
      ChanceConstrained.minTransportBudget α ξ
        (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap) := rfl

/-- Nonnegativity of `opfMinTransportBudget`. -/
theorem opfMinTransportBudget_nonneg {B L G W : Type*} [Fintype W] {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α : ℝ) :
    0 ≤ opfMinTransportBudget grid zStar f ξ α :=
  ChanceConstrained.minTransportBudget_nonneg α ξ
    (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap)

/-- Exact closed-form evaluation of `opfMinTransportBudget` via the sorted-distance greedy
formula `ChanceConstrained.minTransportBudgetFormula` for `0 < N`, `0 < α ≤ 1`, and a physical
grid. -/
theorem opfMinTransportBudget_eq_formula {B L G W : Type*} [Fintype W] {N : ℕ}
    (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) :
    opfMinTransportBudget grid zStar f ξ α =
      ChanceConstrained.minTransportBudgetFormula α ξ
        (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap) :=
  ChanceConstrained.minTransportBudget_eq_formula hN hα0 hα1 ξ
    (nonempty_contextEvent (WithLp.ofLp zStar) hgrid.windCap_nonneg)
    (isClosed_contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap).measurableSet

/-- Attainment of `opfMinTransportBudget`: for `0 < N`, `0 < α ≤ 1`, and a physical grid,
there exist `B ∈ opfTrimmingSet α ξ` and a probability measure `Q` concentrated on
`contextEvent zStar f grid.windCap` with `opfWassersteinDist B Q ≤ ENNReal.ofReal ρ_min`. -/
theorem exists_optimal_opfMinTransportBudget {B L G W : Type*} [Fintype W] {N : ℕ}
    (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) :
    ∃ B ∈ opfTrimmingSet α ξ, ∃ Q : Measure (JointSpace W),
      IsProbabilityMeasure Q ∧
        Q (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap)ᶜ = 0 ∧
        opfWassersteinDist B Q ≤ ENNReal.ofReal (opfMinTransportBudget grid zStar f ξ α) :=
  ChanceConstrained.exists_optimal_minTransportBudget hN hα0 hα1 ξ
    (nonempty_contextEvent (WithLp.ofLp zStar) hgrid.windCap_nonneg)
    (isClosed_contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap)

/-- Contextual trimmings-based 1-Wasserstein ambiguity set `\widehat{\mathcal{U}}_N(α, ρ)` of
probability measures supported on `contextEvent zStar f grid.windCap` within `1`-Wasserstein
distance `ρ` of some `(1 - α)`-trimming of the sample `ξ` (empty for `ρ < 0`). -/
@[expose] noncomputable def opfAmbiguitySet {B L G W : Type*} [Fintype W] {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α ρ : ℝ) : Set (Measure (JointSpace W)) :=
  ChanceConstrained.trimmingsWassersteinBall α
    (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap) ξ ρ

/-- Definitional unfolding of `opfAmbiguitySet`. -/
theorem opfAmbiguitySet_def {B L G W : Type*} [Fintype W] {N : ℕ} (grid : PowerGrid B L G W)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ) :
    opfAmbiguitySet grid zStar f ξ α ρ =
      ChanceConstrained.trimmingsWassersteinBall α
        (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap) ξ ρ := rfl

/-- Membership characterization for `opfAmbiguitySet`. -/
@[grind =]
theorem mem_opfAmbiguitySet_iff {B L G W : Type*} [Fintype W] {N : ℕ} {grid : PowerGrid B L G W}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α ρ : ℝ}
    {Q : Measure (JointSpace W)} :
    Q ∈ opfAmbiguitySet grid zStar f ξ α ρ ↔
      0 ≤ ρ ∧ IsProbabilityMeasure Q ∧
        Q (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap)ᶜ = 0 ∧
        ∃ B ∈ opfTrimmingSet α ξ, opfWassersteinDist B Q ≤ ENNReal.ofReal ρ :=
  ChanceConstrained.mem_trimmingsWassersteinBall_iff

/-- Every measure belonging to `opfAmbiguitySet` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_opfAmbiguitySet {B L G W : Type*} [Fintype W] {N : ℕ}
    {grid : PowerGrid B L G W} {zStar f : PiLp 1 (fun _ : W ↦ ℝ)}
    {ξ : Fin N → JointSpace W} {α ρ : ℝ} {Q : Measure (JointSpace W)}
    (hQ : Q ∈ opfAmbiguitySet grid zStar f ξ α ρ) :
    IsProbabilityMeasure Q := hQ.2.1

/-- Monotonicity of `opfAmbiguitySet` in the transportation budget `ρ`. -/
theorem opfAmbiguitySet_mono_radius {B L G W : Type*} [Fintype W] {N : ℕ} (grid : PowerGrid B L G W)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α : ℝ)
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    opfAmbiguitySet grid zStar f ξ α ρ₁ ⊆ opfAmbiguitySet grid zStar f ξ α ρ₂ :=
  ChanceConstrained.trimmingsWassersteinBall_mono_radius α
    (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap) ξ hρ

/-- Antitonicity of `opfAmbiguitySet` in the trimming level `α` for `0 < α₁ ≤ α₂`. -/
theorem opfAmbiguitySet_antitone_alpha {B L G W : Type*} [Fintype W] {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (ρ : ℝ) :
    opfAmbiguitySet grid zStar f ξ α₂ ρ ⊆ opfAmbiguitySet grid zStar f ξ α₁ ρ :=
  ChanceConstrained.trimmingsWassersteinBall_antitone_alpha hα₁ hα
    (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap) ξ ρ

/-- Nonemptiness characterization of `opfAmbiguitySet` for `0 < N`, `0 < α ≤ 1`, and a
physical grid: it is nonempty iff the transportation budget `ρ` meets `opfMinTransportBudget`. -/
theorem opfAmbiguitySet_nonempty_iff {B L G W : Type*} [Fintype W] {N : ℕ}
    (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (ρ : ℝ) :
    (opfAmbiguitySet grid zStar f ξ α ρ).Nonempty ↔
      opfMinTransportBudget grid zStar f ξ α ≤ ρ :=
  ChanceConstrained.trimmingsWassersteinBall_nonempty_iff hN hα0 hα1
    (nonempty_contextEvent (WithLp.ofLp zStar) hgrid.windCap_nonneg)
    (isClosed_contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap) ξ ρ

/-- Closure of `opfAmbiguitySet` under convex combinations
`ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂` for `t ∈ [0, 1]`. -/
theorem convex_opfAmbiguitySet {B L G W : Type*} [Fintype W] {N : ℕ} (grid : PowerGrid B L G W)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {Q₁ Q₂ : Measure (JointSpace W)}
    (hQ₁ : Q₁ ∈ opfAmbiguitySet grid zStar f ξ α ρ)
    (hQ₂ : Q₂ ∈ opfAmbiguitySet grid zStar f ξ α ρ) :
    ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂ ∈
      opfAmbiguitySet grid zStar f ξ α ρ :=
  ChanceConstrained.convex_trimmingsWassersteinBall α
    (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap) ξ ρ ht hQ₁ hQ₂

/-- Weak compactness of `opfAmbiguitySet` viewed inside
`ProbabilityMeasure (JointSpace W)`. -/
theorem isCompact_opfAmbiguitySet_probabilityMeasure {B L G W : Type*} [Fintype W] {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α ρ : ℝ) :
    IsCompact {Q : ProbabilityMeasure (JointSpace W) |
      (Q : Measure (JointSpace W)) ∈ opfAmbiguitySet grid zStar f ξ α ρ} :=
  ChanceConstrained.isCompact_trimmingsWassersteinBall_probabilityMeasure α
    (isCompact_contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap) ξ ρ

end AmbiguitySet

/-! ### 4. Distributionally robust chance-constrained OPF model -/

section DRCCOPF

/-- Worst-case expected total operational cost over `opfAmbiguitySet`:
`\sup_{Q \in \widehat{\mathcal{U}}_N(α, ρ)} \mathbb{E}_Q[C(\tilde{g}(ω)) + ⟨c^D, r^D⟩ +
⟨c^U, r^U⟩]`. -/
@[expose] noncomputable def opfWorstCaseExpectedCost {B L G W : Type*} [Fintype G] [Fintype W]
    {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ) : ℝ :=
  sSup ((fun Q : Measure (JointSpace W) ↦
    ∫ p, dispatchOpCost grid x (WithLp.ofLp p.snd) ∂Q) ''
      opfAmbiguitySet grid zStar f ξ α ρ)

/-- Definitional unfolding of `opfWorstCaseExpectedCost`. -/
theorem opfWorstCaseExpectedCost_def {B L G W : Type*} [Fintype G] [Fintype W]
    {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ) :
    opfWorstCaseExpectedCost grid x zStar f ξ α ρ =
      sSup ((fun Q : Measure (JointSpace W) ↦
        ∫ p, dispatchOpCost grid x (WithLp.ofLp p.snd) ∂Q) ''
          opfAmbiguitySet grid zStar f ξ α ρ) := rfl

private lemma continuous_jointOpCost {B L G W : Type*} [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (x : DispatchDecision G) :
    Continuous (fun p : JointSpace W ↦ dispatchOpCost grid x (WithLp.ofLp p.snd)) :=
  (continuous_dispatchOpCost_piLp grid x).comp
    (WithLp.continuous_snd 1 (PiLp 1 (fun _ : W ↦ ℝ)) (PiLp 1 (fun _ : W ↦ ℝ)))

private lemma contextEvent_nonempty_of_mem_opfAmbiguitySet {B L G W : Type*}
    [Fintype W] {N : ℕ} {grid : PowerGrid B L G W}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α ρ : ℝ}
    {Q : Measure (JointSpace W)}    (hQ : Q ∈ opfAmbiguitySet grid zStar f ξ α ρ) :
    (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap).Nonempty := by
  have hQ_prob : IsProbabilityMeasure Q := hQ.2.1
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hcompl : Q (contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap)ᶜ = 1 := by
    rw [hne, Set.compl_empty]; exact hQ_prob.measure_univ
  have h0 := hQ.2.2.1
  rw [h0] at hcompl
  exact zero_ne_one hcompl

private lemma exists_jointOpCost_bounds {B L G W : Type*} [Fintype G] [Fintype W]
    {N : ℕ} {grid : PowerGrid B L G W} (x : DispatchDecision G)
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α ρ : ℝ}
    {Q₀ : Measure (JointSpace W)} (hQ₀ : Q₀ ∈ opfAmbiguitySet grid zStar f ξ α ρ) :
    ∃ pm pM : JointSpace W,
      ∀ p ∈ contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap,
        dispatchOpCost grid x (WithLp.ofLp pm.snd) ≤ dispatchOpCost grid x (WithLp.ofLp p.snd) ∧
          dispatchOpCost grid x (WithLp.ofLp p.snd) ≤
            dispatchOpCost grid x (WithLp.ofLp pM.snd) := by
  let S := contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap
  let φ : JointSpace W → ℝ := fun p ↦ dispatchOpCost grid x (WithLp.ofLp p.snd)
  have hSne : S.Nonempty := contextEvent_nonempty_of_mem_opfAmbiguitySet hQ₀
  have hSc : IsCompact S := isCompact_contextEvent _ _ _
  have hcont : Continuous φ := continuous_jointOpCost grid x
  obtain ⟨pM, _, hpM⟩ := hSc.exists_isMaxOn hSne hcont.continuousOn
  obtain ⟨pm, _, hpm⟩ := hSc.exists_isMinOn hSne hcont.continuousOn
  exact ⟨pm, pM, fun p hp ↦ ⟨hpm hp, hpM hp⟩⟩

/-- Every `Q ∈ opfAmbiguitySet` integrates `dispatchOpCost` finitely because `Q` is
concentrated on the compact contextual event `contextEvent`. -/
theorem integrable_dispatchOpCost_of_mem_opfAmbiguitySet {B L G W : Type*}
    [Fintype G] [Fintype W] {N : ℕ} {grid : PowerGrid B L G W}
    (x : DispatchDecision G) {zStar f : PiLp 1 (fun _ : W ↦ ℝ)}
    {ξ : Fin N → JointSpace W} {α ρ : ℝ} {Q : Measure (JointSpace W)}
    (hQ : Q ∈ opfAmbiguitySet grid zStar f ξ α ρ) :
    Integrable (fun p : JointSpace W ↦ dispatchOpCost grid x (WithLp.ofLp p.snd)) Q := by
  have hQ_prob : IsProbabilityMeasure Q := hQ.2.1
  let φ : JointSpace W → ℝ := fun p ↦ dispatchOpCost grid x (WithLp.ofLp p.snd)
  obtain ⟨pm, pM, hbounds⟩ := exists_jointOpCost_bounds x hQ
  refine Integrable.of_bound (continuous_jointOpCost grid x).aestronglyMeasurable
    (max |φ pm| |φ pM|) ?_
  filter_upwards [mem_ae_iff.mpr hQ.2.2.1] with p hp
  rw [Real.norm_eq_abs, abs_le]
  have ⟨hpm_le, hpM_ge⟩ := hbounds p hp
  exact ⟨by linarith [neg_abs_le (φ pm), le_max_left |φ pm| |φ pM|],
    hpM_ge.trans ((le_abs_self (φ pM)).trans (le_max_right |φ pm| |φ pM|))⟩

/-- Boundedness from above of the expected-cost image set defining
`opfWorstCaseExpectedCost`. -/
theorem bddAbove_opfWorstCaseExpectedCost {B L G W : Type*} [Fintype G] [Fintype W]
    {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ) :
    BddAbove ((fun Q : Measure (JointSpace W) ↦
      ∫ p, dispatchOpCost grid x (WithLp.ofLp p.snd) ∂Q) ''
        opfAmbiguitySet grid zStar f ξ α ρ) := by
  by_cases hne : (opfAmbiguitySet grid zStar f ξ α ρ).Nonempty
  · obtain ⟨Q₀, hQ₀⟩ := hne
    obtain ⟨_, pM, hbounds⟩ := exists_jointOpCost_bounds x hQ₀
    refine ⟨dispatchOpCost grid x (WithLp.ofLp pM.snd), ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have hQ_prob : IsProbabilityMeasure Q := hQ.2.1
    have hae : ∀ᵐ p ∂Q, dispatchOpCost grid x (WithLp.ofLp p.snd) ≤
        dispatchOpCost grid x (WithLp.ofLp pM.snd) := by
      filter_upwards [mem_ae_iff.mpr hQ.2.2.1] with p hp
      exact (hbounds p hp).2
    calc ∫ p, dispatchOpCost grid x (WithLp.ofLp p.snd) ∂Q
        ≤ ∫ _, dispatchOpCost grid x (WithLp.ofLp pM.snd) ∂Q :=
          integral_mono_ae (integrable_dispatchOpCost_of_mem_opfAmbiguitySet x hQ)
            (integrable_const _) hae
      _ = dispatchOpCost grid x (WithLp.ofLp pM.snd) := by simp
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- For every `Q ∈ opfAmbiguitySet`, its expected operational cost is bounded above by
`opfWorstCaseExpectedCost`. -/
theorem integral_dispatchOpCost_le_opfWorstCaseExpectedCost {B L G W : Type*}
    [Fintype G] [Fintype W] {N : ℕ} {grid : PowerGrid B L G W}
    {x : DispatchDecision G} {zStar f : PiLp 1 (fun _ : W ↦ ℝ)}
    {ξ : Fin N → JointSpace W} {α ρ : ℝ} {Q : Measure (JointSpace W)}
    (hQ : Q ∈ opfAmbiguitySet grid zStar f ξ α ρ) :
    ∫ p, dispatchOpCost grid x (WithLp.ofLp p.snd) ∂Q ≤
      opfWorstCaseExpectedCost grid x zStar f ξ α ρ :=
  le_csSup (bddAbove_opfWorstCaseExpectedCost grid x zStar f ξ α ρ) ⟨Q, hQ, rfl⟩

/-- Uniform upper bound characterization for `opfWorstCaseExpectedCost` when the ambiguity
set is nonempty. -/
theorem opfWorstCaseExpectedCost_le_of_forall {B L G W : Type*} [Fintype G] [Fintype W]
    {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α ρ c : ℝ}
    (hne : (opfAmbiguitySet grid zStar f ξ α ρ).Nonempty)
    (hc : ∀ Q ∈ opfAmbiguitySet grid zStar f ξ α ρ,
      ∫ p, dispatchOpCost grid x (WithLp.ofLp p.snd) ∂Q ≤ c) :
    opfWorstCaseExpectedCost grid x zStar f ξ α ρ ≤ c := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩; exact hc Q hQ

/-- Monotonicity of `opfWorstCaseExpectedCost` in the transportation budget `ρ` when the
smaller ambiguity set is nonempty. -/
theorem opfWorstCaseExpectedCost_mono_radius_of_nonempty {B L G W : Type*}
    [Fintype G] [Fintype W] {N : ℕ} (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α : ℝ) {ρ₁ ρ₂ : ℝ}
    (hne : (opfAmbiguitySet grid zStar f ξ α ρ₁).Nonempty) (hρ : ρ₁ ≤ ρ₂) :
    opfWorstCaseExpectedCost grid x zStar f ξ α ρ₁ ≤
      opfWorstCaseExpectedCost grid x zStar f ξ α ρ₂ :=
  csSup_le_csSup (bddAbove_opfWorstCaseExpectedCost grid x zStar f ξ α ρ₂) (hne.image _)
    (Set.image_mono (opfAmbiguitySet_mono_radius grid zStar f ξ α hρ))

/-- Monotonicity of `opfWorstCaseExpectedCost` in the transportation budget `ρ` whenever
`ρ₁ ≥ opfMinTransportBudget`. -/
theorem opfWorstCaseExpectedCost_mono_radius {B L G W : Type*} [Fintype G] [Fintype W]
    {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) {ρ₁ ρ₂ : ℝ}
    (hmin : opfMinTransportBudget grid zStar f ξ α ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    opfWorstCaseExpectedCost grid x zStar f ξ α ρ₁ ≤
      opfWorstCaseExpectedCost grid x zStar f ξ α ρ₂ :=
  opfWorstCaseExpectedCost_mono_radius_of_nonempty grid x zStar f ξ α
    ((opfAmbiguitySet_nonempty_iff hN hα0 hα1 hgrid zStar f ξ ρ₁).mpr hmin) hρ

/-- **Attainment of the worst-case expected operational cost**: whenever `opfAmbiguitySet`
is nonempty, there exists `Q ∈ opfAmbiguitySet` realizing `opfWorstCaseExpectedCost`. -/
theorem exists_optimal_opfWorstCaseExpectedCost {B L G W : Type*} [Fintype G] [Fintype W]
    {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ)
    (hne : (opfAmbiguitySet grid zStar f ξ α ρ).Nonempty) :
    ∃ Q ∈ opfAmbiguitySet grid zStar f ξ α ρ,
      ∫ p, dispatchOpCost grid x (WithLp.ofLp p.snd) ∂Q =
        opfWorstCaseExpectedCost grid x zStar f ξ α ρ := by
  obtain ⟨Q₀, hQ₀⟩ := hne
  let S := contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap
  let φ : JointSpace W → ℝ := fun p ↦ dispatchOpCost grid x (WithLp.ofLp p.snd)
  have hSne : S.Nonempty := contextEvent_nonempty_of_mem_opfAmbiguitySet hQ₀
  obtain ⟨pm, pM, hbounds⟩ := exists_jointOpCost_bounds x hQ₀
  let C : ℝ := max |φ pm| |φ pM|
  let ψFun : JointSpace W → ℝ := fun p ↦ max (φ pm) (min (φ pM) (φ p))
  have hψ_cont : Continuous ψFun :=
    continuous_const.max (continuous_const.min (continuous_jointOpCost grid x))
  have hψ_bdd : ∀ p₁ p₂ : JointSpace W, dist (ψFun p₁) (ψFun p₂) ≤ 2 * C := by
    have hpmM : φ pm ≤ φ pM :=
      (hbounds hSne.some hSne.some_mem).1.trans (hbounds hSne.some hSne.some_mem).2
    have hmem : ∀ p, φ pm ≤ ψFun p ∧ ψFun p ≤ φ pM := fun p ↦
      ⟨le_max_left _ _, max_le hpmM (min_le_left _ _)⟩
    intro p₁ p₂; rw [Real.dist_eq, abs_le]
    have hlo : -C ≤ φ pm := by linarith [neg_abs_le (φ pm), le_max_left |φ pm| |φ pM|]
    have hhi : φ pM ≤ C := (le_abs_self (φ pM)).trans (le_max_right |φ pm| |φ pM|)
    exact ⟨by linarith [(hmem p₁).1, (hmem p₂).2], by linarith [(hmem p₁).2, (hmem p₂).1]⟩
  let ψ : BoundedContinuousFunction (JointSpace W) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨ψFun, hψ_cont⟩ (2 * C) hψ_bdd
  have hint_eq : ∀ Q ∈ opfAmbiguitySet grid zStar f ξ α ρ,
      ∫ p, φ p ∂Q = ∫ p, ψ p ∂Q := fun Q hQ ↦ by
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.mpr hQ.2.2.1] with p hp
    change φ p = max (φ pm) (min (φ pM) (φ p))
    rw [min_eq_right (hbounds p hp).2, max_eq_right (hbounds p hp).1]
  let Kpm : Set (ProbabilityMeasure (JointSpace W)) :=
    {Q : ProbabilityMeasure (JointSpace W) |
      (Q : Measure (JointSpace W)) ∈ opfAmbiguitySet grid zStar f ξ α ρ}
  obtain ⟨Qmax, hQmax_mem, hQmax_max⟩ :=
    (isCompact_opfAmbiguitySet_probabilityMeasure grid zStar f ξ α ρ).exists_isMaxOn
      ⟨⟨Q₀, hQ₀.2.1⟩, hQ₀⟩
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψ).continuousOn
  refine ⟨(Qmax : Measure (JointSpace W)), hQmax_mem, le_antisymm ?_ ?_⟩
  · exact integral_dispatchOpCost_le_opfWorstCaseExpectedCost hQmax_mem
  · refine opfWorstCaseExpectedCost_le_of_forall ⟨Q₀, hQ₀⟩ fun Q hQ ↦ ?_
    rw [hint_eq Q hQ, hint_eq _ hQmax_mem]
    exact hQmax_max (show (⟨Q, hQ.2.1⟩ : ProbabilityMeasure (JointSpace W)) ∈ Kpm from hQ)

/-- Individual affine operational constraint evaluation at index `idx : Fin 2 × (G ⊕ L)` for
dispatch decision `x` and joint realization `p : JointSpace W`, formatted as `≤ 0`. -/
@[expose] def opfConstraintAt {B L G W : Type*} [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : PiLp 1 (fun _ : W ↦ ℝ))
    (idx : Fin 2 × (G ⊕ L)) (x : DispatchDecision G) (p : JointSpace W) : ℝ :=
  let ω : W → ℝ := WithLp.ofLp p.snd
  let fVec : W → ℝ := WithLp.ofLp f
  match idx.2 with
  | Sum.inl j =>
      if idx.1 = 0 then -x.rDown j - deployedReserve x ω j
      else deployedReserve x ω j - x.rUp j
  | Sum.inr l =>
      let flow := (grid.ptdfGen *ᵥ actualGen x ω + grid.ptdfWind *ᵥ (fVec + ω) -
        grid.ptdfBus *ᵥ grid.load) l
      if idx.1 = 0 then -grid.lineCap l - flow else flow - grid.lineCap l

/-- Definitional unfolding of `opfConstraintAt`. -/
theorem opfConstraintAt_def {B L G W : Type*} [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : PiLp 1 (fun _ : W ↦ ℝ))
    (idx : Fin 2 × (G ⊕ L)) (x : DispatchDecision G) (p : JointSpace W) :
    opfConstraintAt grid f idx x p =
      let ω : W → ℝ := WithLp.ofLp p.snd
      let fVec : W → ℝ := WithLp.ofLp f
      match idx.2 with
      | Sum.inl j =>
          if idx.1 = 0 then -x.rDown j - deployedReserve x ω j
          else deployedReserve x ω j - x.rUp j
      | Sum.inr l =>
          let flow := (grid.ptdfGen *ᵥ actualGen x ω + grid.ptdfWind *ᵥ (fVec + ω) -
            grid.ptdfBus *ᵥ grid.load) l
          if idx.1 = 0 then -grid.lineCap l - flow else flow - grid.lineCap l := rfl

private lemma continuous_snd_ofLp {W : Type*} :
    Continuous (fun p : JointSpace W ↦ WithLp.ofLp p.snd) :=
  (PiLp.continuous_ofLp 1 (fun _ : W ↦ ℝ)).comp
    (WithLp.continuous_snd 1 (PiLp 1 (fun _ : W ↦ ℝ)) (PiLp 1 (fun _ : W ↦ ℝ)))

/-- Continuity of `p ↦ opfConstraintAt grid f idx x p` on `JointSpace W`. -/
theorem continuous_opfConstraintAt {B L G W : Type*} [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : PiLp 1 (fun _ : W ↦ ℝ))
    (idx : Fin 2 × (G ⊕ L)) (x : DispatchDecision G) :
    Continuous (fun p : JointSpace W ↦ opfConstraintAt grid f idx x p) := by
  have hagg : Continuous (fun p : JointSpace W ↦ aggWindError (WithLp.ofLp p.snd)) :=
    continuous_aggWindError.comp continuous_snd_ofLp
  have hres : ∀ j : G, Continuous (fun p : JointSpace W ↦
      deployedReserve x (WithLp.ofLp p.snd) j) := fun j ↦ by
    have hfun : (fun p : JointSpace W ↦ deployedReserve x (WithLp.ofLp p.snd) j) =
        fun p ↦ -x.beta j * aggWindError (WithLp.ofLp p.snd) :=
      funext fun p ↦ deployedReserve_apply x _ j
    rw [hfun]; exact continuous_const.mul hagg
  have hact : ∀ j : G, Continuous (fun p : JointSpace W ↦
      actualGen x (WithLp.ofLp p.snd) j) := fun j ↦ by
    have hfun : (fun p : JointSpace W ↦ actualGen x (WithLp.ofLp p.snd) j) =
        fun p ↦ x.g j + deployedReserve x (WithLp.ofLp p.snd) j :=
      funext fun p ↦ actualGen_apply x _ j
    rw [hfun]; exact continuous_const.add (hres j)
  have hω : ∀ m : W, Continuous (fun p : JointSpace W ↦ WithLp.ofLp p.snd m) := fun m ↦
    (continuous_apply m).comp continuous_snd_ofLp
  rcases idx with ⟨s, c⟩
  cases c with
  | inl j =>
      by_cases hs : s = 0
      · simp only [opfConstraintAt_def, hs, ↓reduceIte]; exact continuous_const.sub (hres j)
      · simp only [opfConstraintAt_def, hs, ↓reduceIte]; exact (hres j).sub continuous_const
  | inr l =>
      have hflow : Continuous (fun p : JointSpace W ↦
          (grid.ptdfGen *ᵥ actualGen x (WithLp.ofLp p.snd) +
            grid.ptdfWind *ᵥ (WithLp.ofLp f + WithLp.ofLp p.snd) -
            grid.ptdfBus *ᵥ grid.load) l) := by
        simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
        refine Continuous.sub (Continuous.add ?_ ?_) continuous_const
        · exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hact j)
        · exact continuous_finsetSum Finset.univ fun m _ ↦
            continuous_const.mul (continuous_const.add (hω m))
      by_cases hs : s = 0
      · simp only [opfConstraintAt_def, hs, ↓reduceIte]; exact continuous_const.sub hflow
      · simp only [opfConstraintAt_def, hs, ↓reduceIte]; exact hflow.sub continuous_const

/-- Cardinality of the joint operational constraint index type `Fin 2 × (G ⊕ L)` equals
`2 * |𝒢| + 2 * |ℒ|`. -/
theorem card_opfConstraintIndex {G L : Type*} [Fintype G] [Fintype L] :
    Fintype.card (Fin 2 × (G ⊕ L)) = 2 * Fintype.card G + 2 * Fintype.card L := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, mul_add]

/-- Joint operational constraint map on `Fin (Fintype.card (Fin 2 × (G ⊕ L)))` encoding the
`2|𝒢| + 2|ℒ|` reserve and DC transmission line flow inequalities for
`ChanceConstrained.IsDRJCCFeasible`. -/
@[expose] noncomputable def opfJointConstraintFun {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (f : PiLp 1 (fun _ : W ↦ ℝ)) :
    Fin (Fintype.card (Fin 2 × (G ⊕ L))) → DispatchDecision G → JointSpace W → ℝ :=
  fun k x p ↦ opfConstraintAt grid f ((Fintype.equivFin (Fin 2 × (G ⊕ L))).symm k) x p

/-- Definitional unfolding of `opfJointConstraintFun`. -/
theorem opfJointConstraintFun_def {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (f : PiLp 1 (fun _ : W ↦ ℝ)) :
    opfJointConstraintFun grid f =
      fun k x p ↦ opfConstraintAt grid f ((Fintype.equivFin (Fin 2 × (G ⊕ L))).symm k) x p := rfl

/-- Evaluation of `opfJointConstraintFun` at index
`Fintype.equivFin (Fin 2 × (G ⊕ L)) idx`. -/
@[grind =]
theorem opfJointConstraintFun_equivFin {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (f : PiLp 1 (fun _ : W ↦ ℝ)) (idx : Fin 2 × (G ⊕ L))
    (x : DispatchDecision G) (p : JointSpace W) :
    opfJointConstraintFun grid f (Fintype.equivFin (Fin 2 × (G ⊕ L)) idx) x p =
      opfConstraintAt grid f idx x p := by
  change opfConstraintAt grid f
    ((Fintype.equivFin (Fin 2 × (G ⊕ L))).symm (Fintype.equivFin (Fin 2 × (G ⊕ L)) idx)) x p =
    opfConstraintAt grid f idx x p
  rw [Equiv.symm_apply_apply]

/-- Continuity of `p ↦ opfJointConstraintFun grid f k x p` for every constraint index `k`. -/
theorem continuous_opfJointConstraintFun {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (f : PiLp 1 (fun _ : W ↦ ℝ)) (k : Fin (Fintype.card (Fin 2 × (G ⊕ L))))
    (x : DispatchDecision G) :
    Continuous (fun p : JointSpace W ↦ opfJointConstraintFun grid f k x p) :=
  continuous_opfConstraintAt grid f _ x

/-- Exact equivalence between `ChanceConstrained.JointSatisfied (opfJointConstraintFun grid f) x p`
and simultaneous reserve and transmission line limit satisfaction. -/
theorem jointSatisfied_opfJointConstraintFun_iff {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (f : PiLp 1 (fun _ : W ↦ ℝ)) (x : DispatchDecision G) (p : JointSpace W) :
    ChanceConstrained.JointSatisfied (opfJointConstraintFun grid f) x p ↔
      ReserveWithinLimits x (WithLp.ofLp p.snd) ∧
        LineFlowsWithinLimits grid (WithLp.ofLp f) x (WithLp.ofLp p.snd) := by
  rw [ChanceConstrained.jointSatisfied_iff]
  have heq : (∀ k, opfJointConstraintFun grid f k x p ≤ 0) ↔
      ∀ idx : Fin 2 × (G ⊕ L), opfConstraintAt grid f idx x p ≤ 0 := by
    refine ⟨fun h idx ↦ ?_, fun h k ↦ h _⟩
    have hidx := h (Fintype.equivFin (Fin 2 × (G ⊕ L)) idx)
    rwa [opfJointConstraintFun_equivFin] at hidx
  rw [heq, Prod.forall, Fin.forall_fin_two, Sum.forall, Sum.forall,
    reserveWithinLimits_iff, lineFlowsWithinLimits_iff]
  simp only [opfConstraintAt_def, Fin.isValue, ↓reduceIte, one_ne_zero, sub_nonpos]
  exact ⟨fun ⟨⟨r0, l0⟩, ⟨r1, l1⟩⟩ ↦ ⟨fun j ↦ ⟨r0 j, r1 j⟩, fun l ↦ ⟨l0 l, l1 l⟩⟩,
    fun ⟨hr, hl⟩ ↦ ⟨⟨fun j ↦ (hr j).1, fun l ↦ (hl l).1⟩,
      ⟨fun j ↦ (hr j).2, fun l ↦ (hl l).2⟩⟩⟩

/-- Set equality identifying `ChanceConstrained.jointSatisfiedEvent` of
`opfJointConstraintFun` with the simultaneous reserve and line-flow safety event. -/
theorem jointSatisfiedEvent_opfJointConstraintFun_eq {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (f : PiLp 1 (fun _ : W ↦ ℝ)) (x : DispatchDecision G) :
    ChanceConstrained.jointSatisfiedEvent (opfJointConstraintFun grid f) x =
      {p : JointSpace W | ReserveWithinLimits x (WithLp.ofLp p.snd) ∧
        LineFlowsWithinLimits grid (WithLp.ofLp f) x (WithLp.ofLp p.snd)} := by
  ext p
  rw [ChanceConstrained.mem_jointSatisfiedEvent_iff,
    jointSatisfied_opfJointConstraintFun_iff grid f x p]
  rfl

/-- Measurability of the joint safety event for `opfJointConstraintFun`. -/
theorem measurableSet_jointSatisfiedEvent_opfJointConstraintFun {B L G W : Type*} [Fintype B]
    [Fintype L] [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (f : PiLp 1 (fun _ : W ↦ ℝ)) (x : DispatchDecision G) :
    MeasurableSet (ChanceConstrained.jointSatisfiedEvent (opfJointConstraintFun grid f) x) :=
  ChanceConstrained.measurableSet_jointSatisfiedEvent (opfJointConstraintFun grid f) x
    fun k ↦ (continuous_opfJointConstraintFun grid f k x).measurable

/-- Distributionally robust joint chance-constraint feasibility:
`\inf_{Q \in \widehat{\mathcal{U}}_N(α, ρ)} Q(\text{reserve and line limits}) ≥ 1 - ε`. -/
@[expose] def IsOPFChanceFeasible {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ ε : ℝ) : Prop :=
  ChanceConstrained.IsDRJCCFeasible (opfAmbiguitySet grid zStar f ξ α ρ)
    (opfJointConstraintFun grid f) ε x

/-- Definitional unfolding of `IsOPFChanceFeasible`. -/
theorem isOPFChanceFeasible_def {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ ε : ℝ) :
    IsOPFChanceFeasible grid x zStar f ξ α ρ ε ↔
      ChanceConstrained.IsDRJCCFeasible (opfAmbiguitySet grid zStar f ξ α ρ)
        (opfJointConstraintFun grid f) ε x :=
  (Iff.rfl : IsOPFChanceFeasible grid x zStar f ξ α ρ ε ↔
    ChanceConstrained.IsDRJCCFeasible (opfAmbiguitySet grid zStar f ξ α ρ)
      (opfJointConstraintFun grid f) ε x)

/-- Characterization of `IsOPFChanceFeasible` via `ChanceConstrained.IsDRJCCFeasible`. -/
@[grind =]
theorem isOPFChanceFeasible_iff {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α ρ ε : ℝ} :
    IsOPFChanceFeasible grid x zStar f ξ α ρ ε ↔
      ChanceConstrained.IsDRJCCFeasible (opfAmbiguitySet grid zStar f ξ α ρ)
        (opfJointConstraintFun grid f) ε x := Iff.rfl

/-- Explicit probability-bound equivalence for `IsOPFChanceFeasible`:
`∀ Q ∈ opfAmbiguitySet ..., 1 - ε ≤ Q.real {p | ReserveWithinLimits x p.snd ∧
LineFlowsWithinLimits grid f x p.snd}`. -/
theorem isOPFChanceFeasible_iff_forall_prob_ge {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ ε : ℝ) :
    IsOPFChanceFeasible grid x zStar f ξ α ρ ε ↔
      ∀ Q ∈ opfAmbiguitySet grid zStar f ξ α ρ,
        1 - ε ≤ Q.real {p : JointSpace W | ReserveWithinLimits x (WithLp.ofLp p.snd) ∧
          LineFlowsWithinLimits grid (WithLp.ofLp f) x (WithLp.ofLp p.snd)} := by
  simp only [isOPFChanceFeasible_iff (grid := grid) (x := x),
    ChanceConstrained.isDRJCCFeasible_iff, ChanceConstrained.isMeasureJCCFeasible_iff,
    jointSatisfiedEvent_opfJointConstraintFun_eq]

/-- Monotonicity of `IsOPFChanceFeasible` in the violation tolerance `ε`. -/
theorem IsOPFChanceFeasible.mono_eps {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α ρ ε₁ ε₂ : ℝ}
    (h : IsOPFChanceFeasible grid x zStar f ξ α ρ ε₁) (hε : ε₁ ≤ ε₂) :
    IsOPFChanceFeasible grid x zStar f ξ α ρ ε₂ :=
  ChanceConstrained.IsDRJCCFeasible.mono_eps h hε

/-- Antitonicity of `IsOPFChanceFeasible` in the transportation budget `ρ`. -/
theorem IsOPFChanceFeasible.antitone_radius {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α ρ₁ ρ₂ ε : ℝ}
    (h : IsOPFChanceFeasible grid x zStar f ξ α ρ₂ ε) (hρ : ρ₁ ≤ ρ₂) :
    IsOPFChanceFeasible grid x zStar f ξ α ρ₁ ε :=
  ChanceConstrained.IsDRJCCFeasible.antitone_set h
    (opfAmbiguitySet_mono_radius grid zStar f ξ α hρ)

/-- Monotonicity of `IsOPFChanceFeasible` in the trimming level `α` for `0 < α₁ ≤ α₂`. -/
theorem IsOPFChanceFeasible.mono_alpha {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α₁ α₂ ρ ε : ℝ}
    (h : IsOPFChanceFeasible grid x zStar f ξ α₁ ρ ε) (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) :
    IsOPFChanceFeasible grid x zStar f ξ α₂ ρ ε :=
  ChanceConstrained.IsDRJCCFeasible.antitone_set h
    (opfAmbiguitySet_antitone_alpha grid zStar f ξ hα₁ hα ρ)

/-- Full feasibility predicate for the contextual DRCC-OPF program: deterministic first-stage
feasibility `x ∈ X` together with distributionally robust joint chance-constraint feasibility. -/
@[expose] def IsDRCCOPFFeasible {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ ε : ℝ) : Prop :=
  IsDeterministicFeasible grid (WithLp.ofLp f) x ∧
    IsOPFChanceFeasible grid x zStar f ξ α ρ ε

/-- Definitional unfolding of `IsDRCCOPFFeasible`. -/
theorem isDRCCOPFFeasible_def {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ ε : ℝ) :
    IsDRCCOPFFeasible grid x zStar f ξ α ρ ε ↔
      IsDeterministicFeasible grid (WithLp.ofLp f) x ∧
        IsOPFChanceFeasible grid x zStar f ξ α ρ ε :=
  (Iff.rfl : IsDRCCOPFFeasible grid x zStar f ξ α ρ ε ↔
    IsDeterministicFeasible grid (WithLp.ofLp f) x ∧
      IsOPFChanceFeasible grid x zStar f ξ α ρ ε)

/-- Equivalence characterization for `IsDRCCOPFFeasible`. -/
theorem isDRCCOPFFeasible_iff {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α ρ ε : ℝ} :
    IsDRCCOPFFeasible grid x zStar f ξ α ρ ε ↔
      IsDeterministicFeasible grid (WithLp.ofLp f) x ∧
        IsOPFChanceFeasible grid x zStar f ξ α ρ ε := Iff.rfl

/-- Monotonicity of `IsDRCCOPFFeasible` in the violation tolerance `ε`. -/
theorem IsDRCCOPFFeasible.mono_eps {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α ρ ε₁ ε₂ : ℝ}
    (h : IsDRCCOPFFeasible grid x zStar f ξ α ρ ε₁) (hε : ε₁ ≤ ε₂) :
    IsDRCCOPFFeasible grid x zStar f ξ α ρ ε₂ := ⟨h.1, h.2.mono_eps hε⟩

/-- Antitonicity of `IsDRCCOPFFeasible` in the transportation budget `ρ`. -/
theorem IsDRCCOPFFeasible.antitone_radius {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α ρ₁ ρ₂ ε : ℝ}
    (h : IsDRCCOPFFeasible grid x zStar f ξ α ρ₂ ε) (hρ : ρ₁ ≤ ρ₂) :
    IsDRCCOPFFeasible grid x zStar f ξ α ρ₁ ε := ⟨h.1, h.2.antitone_radius hρ⟩

/-- Monotonicity of `IsDRCCOPFFeasible` in the trimming level `α` for `0 < α₁ ≤ α₂`. -/
theorem IsDRCCOPFFeasible.mono_alpha {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α₁ α₂ ρ ε : ℝ}
    (h : IsDRCCOPFFeasible grid x zStar f ξ α₁ ρ ε) (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) :
    IsDRCCOPFFeasible grid x zStar f ξ α₂ ρ ε := ⟨h.1, h.2.mono_alpha hα₁ hα⟩

end DRCCOPF

/-! ### 5. Non-degenerate three-bus DRCC-OPF witness -/

section Witness

/-- Explicit 2-point joint training sample `(z_i, ω_i)` around `sampleForecast = ![15, 25]`:
`ξ₀ = (![14, 25], ![-4, 2])` (at `ℓ₁` distance `1` from the contextual support) and
`ξ₁ = (![5, 15], ![12, 12])` (at `ℓ₁` distance `20` from the contextual support). -/
@[expose] noncomputable def threeBusTrainSample : Fin 2 → JointSpace (Fin 2) :=
  ![WithLp.toLp 1 (WithLp.toLp 1 ![14, 25], WithLp.toLp 1 sampleWindError),
    WithLp.toLp 1 (WithLp.toLp 1 ![5, 15], WithLp.toLp 1 ![12, 12])]

/-- Deterministically feasible three-bus dispatch with upward reserve capacity shrunk to `1 / 2`,
below the deployed upward reserve `1` required at `sampleWindError = ![-4, 2]`. -/
@[expose] noncomputable def threeBusShrunkDispatch : DispatchDecision (Fin 2) where
  g := sampleDispatch.g
  beta := sampleDispatch.beta
  rDown := sampleDispatch.rDown
  rUp := ![1 / 2, 1 / 2]

private lemma sampleThreeBusGrid_windCap_eq : sampleThreeBusGrid.windCap = ![30, 40] := rfl
private lemma sampleThreeBusGrid_gMax_eq : sampleThreeBusGrid.gMax = ![60, 70] := rfl
private lemma sampleThreeBusGrid_gMin_eq : sampleThreeBusGrid.gMin = ![10, 10] := rfl
private lemma sampleThreeBusGrid_load_eq : sampleThreeBusGrid.load = ![20, 30, 50] := rfl
private lemma sampleForecast_eq : sampleForecast = ![15, 25] := rfl
private lemma sampleWindError_eq : sampleWindError = ![-4, 2] := rfl
private lemma threeBusShrunkDispatch_g_eq : threeBusShrunkDispatch.g = ![25, 35] := rfl
private lemma threeBusShrunkDispatch_beta_eq : threeBusShrunkDispatch.beta = ![1 / 2, 1 / 2] := rfl
private lemma threeBusShrunkDispatch_rDown_eq : threeBusShrunkDispatch.rDown = ![10, 10] := rfl
private lemma threeBusShrunkDispatch_rUp_eq : threeBusShrunkDispatch.rUp = ![1 / 2, 1 / 2] := rfl

private noncomputable def threeBusTargetPoint : JointSpace (Fin 2) :=
  WithLp.toLp 1 (WithLp.toLp 1 sampleForecast, WithLp.toLp 1 sampleWindError)

private lemma threeBusTargetPoint_mem_contextEvent :
    threeBusTargetPoint ∈
      contextEvent sampleForecast sampleForecast sampleThreeBusGrid.windCap := by
  rw [mem_contextEvent_iff]; exact ⟨rfl, sampleWindError_mem_condWindSupport⟩

private lemma dist_threeBusTrainSample_zero_eq (p : JointSpace (Fin 2))
    (hp : p ∈ contextEvent sampleForecast sampleForecast sampleThreeBusGrid.windCap) :
    dist (threeBusTrainSample 0) p =
      1 + dist (WithLp.toLp 1 sampleWindError) p.snd := by
  rw [mem_contextEvent_iff] at hp
  rw [jointSpace_dist_eq, dist_eq_norm, PiLp.norm_eq_of_L1]
  have hfst : p.fst = WithLp.toLp 1 sampleForecast := hp.1
  have hfst0 : (threeBusTrainSample 0).fst = WithLp.toLp 1 ![14, 25] := rfl
  have hsnd0 : (threeBusTrainSample 0).snd = WithLp.toLp 1 sampleWindError := rfl
  simp only [Fin.sum_univ_two, Fin.isValue, hfst, hfst0, hsnd0, PiLp.sub_apply,
    Real.norm_eq_abs, PiLp.toLp_apply, sampleForecast_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num [add_assoc]

private lemma infDist_threeBusTrainSample_zero :
    Metric.infDist (threeBusTrainSample 0)
        (contextEvent sampleForecast sampleForecast sampleThreeBusGrid.windCap) = 1 := by
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem threeBusTargetPoint_mem_contextEvent).trans_eq ?_
    rw [dist_threeBusTrainSample_zero_eq threeBusTargetPoint threeBusTargetPoint_mem_contextEvent]
    have hsnd : threeBusTargetPoint.snd = WithLp.toLp 1 sampleWindError := rfl
    simp [hsnd]
  · refine (Metric.le_infDist ⟨threeBusTargetPoint, threeBusTargetPoint_mem_contextEvent⟩).mpr
      fun p hp ↦ ?_
    rw [dist_threeBusTrainSample_zero_eq p hp]
    linarith [dist_nonneg (x := WithLp.toLp 1 sampleWindError) (y := p.snd)]

private lemma dist_threeBusTrainSample_one_ge (p : JointSpace (Fin 2))
    (hp : p ∈ contextEvent sampleForecast sampleForecast sampleThreeBusGrid.windCap) :
    20 ≤ dist (threeBusTrainSample 1) p := by
  rw [mem_contextEvent_iff] at hp
  rw [jointSpace_dist_eq]
  have hfst : p.fst = WithLp.toLp 1 sampleForecast := hp.1
  have hfst1 : (threeBusTrainSample 1).fst = WithLp.toLp 1 ![5, 15] := rfl
  simp only [Fin.sum_univ_two, Fin.isValue, hfst, hfst1, PiLp.toLp_apply, sampleForecast_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hnonneg : 0 ≤ |((threeBusTrainSample 1).snd 0) - p.snd 0| +
      |((threeBusTrainSample 1).snd 1) - p.snd 1| := by positivity
  norm_num at hnonneg ⊢; linarith

private lemma infDist_threeBusTrainSample_one :
    Metric.infDist (threeBusTrainSample 1)
        (contextEvent sampleForecast sampleForecast sampleThreeBusGrid.windCap) = 20 := by
  let p₁ : JointSpace (Fin 2) :=
    WithLp.toLp 1 (WithLp.toLp 1 sampleForecast, WithLp.toLp 1 ![12, 12])
  have hp₁ : p₁ ∈ contextEvent sampleForecast sampleForecast sampleThreeBusGrid.windCap := by
    rw [mem_contextEvent_iff]
    refine ⟨rfl, fun m ↦ ?_⟩
    fin_cases m <;> norm_num [p₁, sampleThreeBusGrid_windCap_eq, sampleForecast_eq, PiLp.toLp_apply]
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem hp₁).trans_eq ?_
    rw [jointSpace_dist_eq]
    have hfst1 : (threeBusTrainSample 1).fst = WithLp.toLp 1 ![5, 15] := rfl
    have hsnd1 : (threeBusTrainSample 1).snd = WithLp.toLp 1 ![12, 12] := rfl
    have hfstp : p₁.fst = WithLp.toLp 1 sampleForecast := rfl
    have hsndp : p₁.snd = WithLp.toLp 1 ![12, 12] := rfl
    simp only [Fin.sum_univ_two, Fin.isValue, hfst1, hsnd1, hfstp, hsndp, PiLp.toLp_apply,
      sampleForecast_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · exact (Metric.le_infDist ⟨p₁, hp₁⟩).mpr dist_threeBusTrainSample_one_ge

/-- Exact evaluation of the minimum transportation budget on `sampleThreeBusGrid` around
`sampleForecast` with `threeBusTrainSample` and `α = 1 / 2`: `\underline{ρ}_{2, 1/2} = 1`. -/
theorem opfMinTransportBudget_threeBus_witness :
    opfMinTransportBudget sampleThreeBusGrid (WithLp.toLp 1 sampleForecast)
      (WithLp.toLp 1 sampleForecast) threeBusTrainSample (1 / 2) = 1 := by
  rw [opfMinTransportBudget_eq_formula (by norm_num) (by norm_num) (by norm_num)
    isPhysicalGrid_sampleThreeBusGrid]
  let S := contextEvent sampleForecast sampleForecast sampleThreeBusGrid.windCap
  let d : Fin 2 → ℝ := fun i ↦ Metric.infDist (threeBusTrainSample i) S
  have hd0 : d 0 = 1 := infDist_threeBusTrainSample_zero
  have hd1 : d 1 = 20 := infDist_threeBusTrainSample_one
  have hd_mono : Monotone d := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · simp [hd0, hd1]
    · exact absurd hij (by decide)
    · exact le_rfl
  have hsort : d ∘ Tuple.sort d = d ∘ Equiv.refl (Fin 2) :=
    (Tuple.comp_sort_eq_comp_iff_monotone.mpr hd_mono).symm
  have hsort_k : ∀ k : Fin 2, d (Tuple.sort d k) = d k := fun k ↦ congrFun hsort k
  rw [ChanceConstrained.minTransportBudgetFormula_def, Fin.sum_univ_two]
  have hm : Nat.floor (((2 : ℕ) : ℝ) * (1 / 2)) = 1 := by norm_num
  have h0 : ChanceConstrained.minTransportWeights 2 (1 / 2) 0 = 1 := by
    rw [ChanceConstrained.minTransportWeights_def, hm]; norm_num
  have h1 : ChanceConstrained.minTransportWeights 2 (1 / 2) 1 = 0 := by
    rw [ChanceConstrained.minTransportWeights_def, hm]; norm_num
  change ChanceConstrained.minTransportWeights 2 (1 / 2) 0 * d (Tuple.sort d 0) +
      ChanceConstrained.minTransportWeights 2 (1 / 2) 1 * d (Tuple.sort d 1) = 1
  rw [hsort_k 0, hsort_k 1, h0, h1, hd0, hd1]
  norm_num

private lemma eq_dirac_threeBusTargetPoint_of_mem_opfAmbiguitySet {Q : Measure (JointSpace (Fin 2))}
    (hQ : Q ∈ opfAmbiguitySet sampleThreeBusGrid (WithLp.toLp 1 sampleForecast)
      (WithLp.toLp 1 sampleForecast) threeBusTrainSample (1 / 2) 1) :
    ∀ᵐ p ∂Q, p = threeBusTargetPoint := by
  rw [mem_opfAmbiguitySet_iff] at hQ
  obtain ⟨_, hQ_prob, hQS, B, hB, hW⟩ := hQ
  have hQS' : Q (contextEvent sampleForecast sampleForecast sampleThreeBusGrid.windCap)ᶜ = 0 := by
    simpa [WithLp.ofLp_toLp] using hQS
  rw [mem_opfTrimmingSet_iff] at hB
  obtain ⟨b, hb, rfl⟩ := hB
  let S := contextEvent sampleForecast sampleForecast sampleThreeBusGrid.windCap
  let φ₁ : JointSpace (Fin 2) → ℝ := fun p ↦ Metric.infDist p S
  have hB_val : ∫ p, φ₁ p ∂finiteProbMeasure threeBusTrainSample b = b 0 * 1 + b 1 * 20 := by
    rw [integral_finiteProbMeasure _ hb.nonneg _, Fin.sum_univ_two]
    dsimp only [smul_eq_mul, φ₁, S]
    rw [infDist_threeBusTrainSample_zero, infDist_threeBusTrainSample_one]
  have hQ_ae0 : φ₁ =ᵐ[Q] fun _ ↦ 0 := by
    filter_upwards [mem_ae_iff.mpr hQS'] with p hp
    exact Metric.infDist_zero_of_mem hp
  have hKR := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
    (Metric.lipschitz_infDist_pt S) (integrable_finiteProbMeasure _ _ _)
    ((integrable_const (0 : ℝ)).congr hQ_ae0.symm)).trans hW
  rw [hB_val, integral_congr_ae hQ_ae0, integral_const, smul_eq_mul, mul_zero, sub_zero,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hKR
  have hb_sum : b 0 + b 1 = 1 := by simpa [Fin.sum_univ_two] using hb.sum_eq_one
  have hb1_0 : b 1 = 0 := le_antisymm (by linarith [hb.nonneg 1]) (hb.nonneg 1)
  have hb0_1 : b 0 = 1 := by linarith
  have hB_dirac : finiteProbMeasure threeBusTrainSample b =
      Measure.dirac (threeBusTrainSample 0) := by
    rw [finiteProbMeasure_def, Fin.sum_univ_two, hb0_1, hb1_0]; simp
  rw [opfWassersteinDist_def, hB_dirac, TauCeti.wassersteinEDist_dirac_left measurable_edist,
    eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable] at hW
  simp_rw [eNorm_eq_self] at hW
  have hae_edist : (fun p : JointSpace (Fin 2) ↦ edist (threeBusTrainSample 0) p) =ᵐ[Q]
      fun p ↦ 1 + edist (WithLp.toLp 1 sampleWindError) p.snd := by
    filter_upwards [mem_ae_iff.mpr hQS'] with p hp
    rw [edist_dist, dist_threeBusTrainSample_zero_eq p hp, ENNReal.ofReal_add (by norm_num)
      dist_nonneg, ENNReal.ofReal_one, edist_dist]
  rw [lintegral_congr_ae hae_edist, ENNReal.ofReal_one, lintegral_add_left measurable_const,
    lintegral_const, hQ_prob.measure_univ, mul_one] at hW
  have hmeas_snd : Measurable fun p : JointSpace (Fin 2) ↦
      edist (WithLp.toLp 1 sampleWindError) p.snd :=
    measurable_edist_right.comp
      (WithLp.continuous_snd 1 (PiLp 1 (fun _ : Fin 2 ↦ ℝ))
        (PiLp 1 (fun _ : Fin 2 ↦ ℝ))).measurable
  have hzero : ∫⁻ p : JointSpace (Fin 2), edist (WithLp.toLp 1 sampleWindError) p.snd ∂Q = 0 :=
    le_antisymm ((ENNReal.add_le_add_iff_left (a := (1 : ℝ≥0∞)) ENNReal.one_ne_top).mp
      (by simpa using hW)) bot_le
  have hae_snd : ∀ᵐ p ∂Q, p.snd = WithLp.toLp 1 sampleWindError := by
    filter_upwards [(lintegral_eq_zero_iff hmeas_snd).mp hzero] with p hp
    exact (edist_eq_zero.mp hp).symm
  filter_upwards [mem_ae_iff.mpr hQS', hae_snd] with p hp hpsnd
  rw [mem_contextEvent_iff] at hp
  exact WithLp.ofLp_injective 1 (Prod.ext hp.1 hpsnd)

private lemma expected_dispatchOpCost_threeBus_eq {Q : Measure (JointSpace (Fin 2))}
    (hQ : Q ∈ opfAmbiguitySet sampleThreeBusGrid (WithLp.toLp 1 sampleForecast)
      (WithLp.toLp 1 sampleForecast) threeBusTrainSample (1 / 2) 1) :
    ∫ p, dispatchOpCost sampleThreeBusGrid sampleDispatch (WithLp.ofLp p.snd) ∂Q = 1115 := by
  have hQ_prob : IsProbabilityMeasure Q := hQ.2.1
  have hae : (fun p : JointSpace (Fin 2) ↦
      dispatchOpCost sampleThreeBusGrid sampleDispatch (WithLp.ofLp p.snd)) =ᵐ[Q]
      fun _ ↦ 1115 := by
    filter_upwards [eq_dirac_threeBusTargetPoint_of_mem_opfAmbiguitySet hQ] with p hp
    rw [hp]; exact dispatchOpCost_sampleWindError
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Exact evaluation of the worst-case expected operational cost on `sampleThreeBusGrid` at
`ρ = 1 = opfMinTransportBudget`: `opfWorstCaseExpectedCost = 1115`. -/
theorem opfWorstCaseExpectedCost_threeBus_witness :
    opfWorstCaseExpectedCost sampleThreeBusGrid sampleDispatch
      (WithLp.toLp 1 sampleForecast) (WithLp.toLp 1 sampleForecast)
      threeBusTrainSample (1 / 2) 1 = 1115 := by
  have hmin : opfMinTransportBudget sampleThreeBusGrid (WithLp.toLp 1 sampleForecast)
      (WithLp.toLp 1 sampleForecast) threeBusTrainSample (1 / 2) ≤ 1 := by
    rw [opfMinTransportBudget_threeBus_witness]
  have hne : (opfAmbiguitySet sampleThreeBusGrid (WithLp.toLp 1 sampleForecast)
      (WithLp.toLp 1 sampleForecast) threeBusTrainSample (1 / 2) 1).Nonempty :=
    (opfAmbiguitySet_nonempty_iff (by norm_num) (by norm_num) (by norm_num)
      isPhysicalGrid_sampleThreeBusGrid _ _ _ 1).mpr hmin
  refine le_antisymm ?_ ?_
  · exact opfWorstCaseExpectedCost_le_of_forall hne fun Q hQ ↦
      (expected_dispatchOpCost_threeBus_eq hQ).le
  · obtain ⟨Q₀, hQ₀⟩ := hne
    exact (expected_dispatchOpCost_threeBus_eq hQ₀).symm.le.trans
      (integral_dispatchOpCost_le_opfWorstCaseExpectedCost hQ₀)

/-- Positive DRCC-OPF feasibility witness on `sampleThreeBusGrid`: `sampleDispatch` is
`IsDRCCOPFFeasible` at `ε = 1 / 10`, `α = 1 / 2`, and `ρ = opfMinTransportBudget`. -/
theorem isDRCCOPFFeasible_threeBus_witness :
    IsDRCCOPFFeasible sampleThreeBusGrid sampleDispatch
      (WithLp.toLp 1 sampleForecast) (WithLp.toLp 1 sampleForecast)
      threeBusTrainSample (1 / 2)
      (opfMinTransportBudget sampleThreeBusGrid (WithLp.toLp 1 sampleForecast)
        (WithLp.toLp 1 sampleForecast) threeBusTrainSample (1 / 2))
      (1 / 10) := by
  rw [opfMinTransportBudget_threeBus_witness, isDRCCOPFFeasible_iff,
    isOPFChanceFeasible_iff_forall_prob_ge]
  refine ⟨isDeterministicFeasible_sampleDispatch, fun Q hQ ↦ ?_⟩
  have hQ_prob : IsProbabilityMeasure Q := hQ.2.1
  let E : Set (JointSpace (Fin 2)) :=
    {p | ReserveWithinLimits sampleDispatch (WithLp.ofLp p.snd) ∧
      LineFlowsWithinLimits sampleThreeBusGrid sampleForecast sampleDispatch (WithLp.ofLp p.snd)}
  have hp₀ : threeBusTargetPoint ∈ E :=
    ⟨reserveWithinLimits_sampleWindError, lineFlowsWithinLimits_sampleWindError⟩
  have hae : ∀ᵐ p ∂Q, p ∈ E := by
    filter_upwards [eq_dirac_threeBusTargetPoint_of_mem_opfAmbiguitySet hQ] with p hp
    rwa [hp]
  have hm : MeasurableSet E := by
    have heq : E = ChanceConstrained.jointSatisfiedEvent
        (opfJointConstraintFun sampleThreeBusGrid (WithLp.toLp 1 sampleForecast))
        sampleDispatch :=
      (jointSatisfiedEvent_opfJointConstraintFun_eq sampleThreeBusGrid
        (WithLp.toLp 1 sampleForecast) sampleDispatch).symm
    rw [heq]; exact measurableSet_jointSatisfiedEvent_opfJointConstraintFun _ _ _
  have hnull : Q Eᶜ = 0 := mem_ae_iff.mp hae
  have hcompl : Q.real Eᶜ = 0 := by rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hreal : Q.real E = 1 := by
    linarith [measureReal_add_measureReal_compl (μ := Q) hm, probReal_univ (μ := Q)]
  change 1 - 1 / 10 ≤ Q.real E
  rw [hreal]; norm_num

/-- Negative non-tautology witness on `sampleThreeBusGrid`: `threeBusShrunkDispatch` remains
deterministically feasible (`IsDeterministicFeasible`), yet fails `IsDRCCOPFFeasible` at
`ε = 1 / 10`, `α = 1 / 2`, and `ρ = opfMinTransportBudget` because its upward reserve `1 / 2`
cannot accommodate the worst-case disturbance `deployedReserve = ![1, 1]`. -/
theorem not_isDRCCOPFFeasible_threeBus_shrunk_witness :
    IsDeterministicFeasible sampleThreeBusGrid sampleForecast threeBusShrunkDispatch ∧
      ¬ IsDRCCOPFFeasible sampleThreeBusGrid threeBusShrunkDispatch
        (WithLp.toLp 1 sampleForecast) (WithLp.toLp 1 sampleForecast)
        threeBusTrainSample (1 / 2)
        (opfMinTransportBudget sampleThreeBusGrid (WithLp.toLp 1 sampleForecast)
          (WithLp.toLp 1 sampleForecast) threeBusTrainSample (1 / 2))
        (1 / 10) := by
  refine ⟨?_, ?_⟩
  · rw [isDeterministicFeasible_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, fun j ↦ ?_⟩
    · fin_cases j <;>
        norm_num [threeBusShrunkDispatch_g_eq, threeBusShrunkDispatch_rUp_eq,
          sampleThreeBusGrid_gMax_eq]
    · fin_cases j <;>
        norm_num [threeBusShrunkDispatch_g_eq, threeBusShrunkDispatch_rDown_eq,
          sampleThreeBusGrid_gMin_eq]
    · norm_num [threeBusShrunkDispatch_g_eq, sampleForecast_eq, sampleThreeBusGrid_load_eq,
        Fin.sum_univ_two, Fin.sum_univ_three]
    · norm_num [threeBusShrunkDispatch_beta_eq, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [threeBusShrunkDispatch_beta_eq]
  · rw [opfMinTransportBudget_threeBus_witness, isDRCCOPFFeasible_iff]
    rintro ⟨_, hchance⟩
    rw [isOPFChanceFeasible_iff_forall_prob_ge] at hchance
    let Q₀ : Measure (JointSpace (Fin 2)) := Measure.dirac threeBusTargetPoint
    have hQ₀_mem : Q₀ ∈ opfAmbiguitySet sampleThreeBusGrid (WithLp.toLp 1 sampleForecast)
        (WithLp.toLp 1 sampleForecast) threeBusTrainSample (1 / 2) 1 := by
      rw [mem_opfAmbiguitySet_iff]
      refine ⟨by norm_num, inferInstance, ?_, Measure.dirac (threeBusTrainSample 0), ?_, ?_⟩
      · have hp₀ : threeBusTargetPoint ∈
            contextEvent (WithLp.toLp 1 sampleForecast).ofLp (WithLp.toLp 1 sampleForecast).ofLp
              sampleThreeBusGrid.windCap := by
          simpa [WithLp.ofLp_toLp] using threeBusTargetPoint_mem_contextEvent
        rw [Measure.dirac_apply' _ (isClosed_contextEvent _ _ _).measurableSet.compl,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp₀)]
      · rw [mem_opfTrimmingSet_iff]
        refine ⟨![1, 0], ⟨fun i ↦ ?_, ?_⟩, ?_⟩
        · fin_cases i <;> norm_num
        · simp [Fin.sum_univ_two]
        · rw [finiteProbMeasure_def, Fin.sum_univ_two]; simp
      · rw [opfWassersteinDist_def, TauCeti.wassersteinEDist_dirac_dirac (by simp),
          ENNReal.ofReal_one, edist_dist, dist_threeBusTrainSample_zero_eq threeBusTargetPoint
            threeBusTargetPoint_mem_contextEvent]
        have hsnd : threeBusTargetPoint.snd = WithLp.toLp 1 sampleWindError := rfl
        simp [hsnd]
    have hprob := hchance Q₀ hQ₀_mem
    let E : Set (JointSpace (Fin 2)) :=
      {p | ReserveWithinLimits threeBusShrunkDispatch (WithLp.ofLp p.snd) ∧
        LineFlowsWithinLimits sampleThreeBusGrid sampleForecast
          threeBusShrunkDispatch (WithLp.ofLp p.snd)}
    have hnot_mem : threeBusTargetPoint ∉ E := by
      intro hmem
      have h0 := (hmem.1 0).2
      have hagg : aggWindError sampleWindError = -2 := by
        rw [aggWindError_def, sampleWindError_eq, Fin.sum_univ_two]; norm_num
      have hsnd : WithLp.ofLp threeBusTargetPoint.snd = sampleWindError := rfl
      rw [hsnd, deployedReserve_apply, hagg] at h0
      norm_num [threeBusShrunkDispatch_beta_eq, threeBusShrunkDispatch_rUp_eq] at h0
    have hm : MeasurableSet E := by
      have heq : E = ChanceConstrained.jointSatisfiedEvent
          (opfJointConstraintFun sampleThreeBusGrid (WithLp.toLp 1 sampleForecast))
          threeBusShrunkDispatch :=
        (jointSatisfiedEvent_opfJointConstraintFun_eq sampleThreeBusGrid
          (WithLp.toLp 1 sampleForecast) threeBusShrunkDispatch).symm
      rw [heq]; exact measurableSet_jointSatisfiedEvent_opfJointConstraintFun _ _ _
    have hreal0 : Q₀.real E = 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ hm, Set.indicator_of_notMem hnot_mem,
        ENNReal.toReal_zero]
    change 1 - 1 / 10 ≤ Q₀.real E at hprob
    rw [hreal0] at hprob; norm_num at hprob

end Witness

end Papers.arxiv_2109_07896.DCOPF
