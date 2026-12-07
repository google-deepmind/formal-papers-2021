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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2110_08099.Model

/-!
# Three-Agent Discontinuity Example and Phase-Space Partition

This module formalizes the three-agent discontinuity counterexample and the phase-space
partition $\mathcal{R}, \mathcal{S}, \mathcal{S}_r, \mathcal{S}_r^*$ from Section 3 of
Benedetto–Caglioti–Rossi (arXiv:2110.08099v2):

1. **Three-agent trajectory and empirical-measure discontinuity**: explicit closed-form trajectories
   (`threeAgentPos`, `threeAgentVel`) for $N = 3$ agents on $\mathrm{EuclideanSpace}\ \mathbb{R}\
   (\mathrm{Fin}\ 1)$ with communication kernel `threeAgentKernel` satisfying $K(2/3) = 3$ and
   $K(1) = 0$. For every $\varepsilon \in (-1, 1) \setminus \{0\}$, the trajectories preserve agent
   ordering and rank masses for all $t \ge 0$, solve the microscopic topological Cucker–Smale
   dynamics, and induce weak solutions `threeAgentEmpirical` whose initial laws vary continuously
   at $\varepsilon = 0$ while having distinct left and right limits at every $t > 0$.
2. **Phase-space partition**: the regular configuration locus `isRegularAgentState` ($\mathcal{R}$),
   iso-rank locus `isIsoRankState` ($\mathcal{S}$), literal iso-rank regular set
   `isIsoRankRegularState` ($\mathcal{S}_r$), and all-dimension completion
   `isIsoRankRegularStateExt` ($\mathcal{S}_r^*$).

## Main declarations

* Three-agent discontinuity example: `threeAgentKernel`, `threeAgentVel`, `threeAgentPos`,
  `threeAgentEmpirical`, `threeAgentTestBCF`, `threeAgentPos_strictMono_and_dist_neg`,
  `threeAgentPos_strictMono_and_dist_pos`, `rankMass_threeAgentEmpirical_eq_initial`,
  `hasDerivAt_threeAgentPos`, `hasDerivAt_threeAgentVel_linear`,
  `hasDerivAt_threeAgentVel_topCuckerSmaleField`, `isWeakTopCuckerSmaleSol_threeAgentEmpirical`,
  `norm_threeAgentVel_pos_sub_neg`, `continuous_threeAgentEmpirical_zero`,
  `threeAgentEmpirical_integral_limits_ne`, `not_exists_tendsto_threeAgentEmpirical_nhdsNE_zero`.
* Phase-space partition: `isRegularAgentState`, `isIsoRankState`, `isIsoRankRegularState`,
  `isIsoRankRegularStateExt`, `isRegularAgentState_iff_not_isIsoRankState`,
  `isIsoRankRegularStateExt_of_isIsoRankRegularState`,
  `isIsoRankRegularState_iff_ext_and_pairwise_ne`, `isIsoRankRegularState_iff_ext_of_injective`.

## Source correspondence

* Section 3 (``, ``):
  `Papers.arxiv_2110_08099.threeAgentKernel`, `Papers.arxiv_2110_08099.threeAgentVel`,
  `Papers.arxiv_2110_08099.threeAgentPos`, `Papers.arxiv_2110_08099.threeAgentEmpirical`,
  `Papers.arxiv_2110_08099.hasDerivAt_threeAgentVel_topCuckerSmaleField`,
  `Papers.arxiv_2110_08099.not_exists_tendsto_threeAgentEmpirical_nhdsNE_zero`.
* Section 3, Definition 3.1 ($\mathcal{R}$, $\mathcal{S}$, $\mathcal{S}_r$):
  `Papers.arxiv_2110_08099.isRegularAgentState`, `Papers.arxiv_2110_08099.isIsoRankState`,
  `Papers.arxiv_2110_08099.isIsoRankRegularState`,
  `Papers.arxiv_2110_08099.isIsoRankRegularStateExt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2110_08099

section Helpers1D

private lemma fin3_forall {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i; exacts [h0, h1, h2]⟩

private lemma eq_single0 (v : EuclideanSpace ℝ (Fin 1)) :
    v = EuclideanSpace.single 0 (v 0) := by
  ext i; rw [Subsingleton.elim i 0]; simp

private lemma single0_apply (x : ℝ) : (EuclideanSpace.single (0 : Fin 1) x) 0 = x := by simp

private lemma dist_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : dist u v = |u 0 - v 0| := by
  conv_lhs => rw [eq_single0 u, eq_single0 v]
  rw [dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]

private lemma hasDerivAt_single0 {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ EuclideanSpace.single (0 : Fin 1) (f s))
      (EuclideanSpace.single (0 : Fin 1) f') t := by
  have hfun : (fun s ↦ EuclideanSpace.single (0 : Fin 1) (f s)) =
      fun s ↦ f s • EuclideanSpace.single (0 : Fin 1) 1 := by
    ext s i; rw [Subsingleton.elim i 0]; simp
  have hpt : EuclideanSpace.single (0 : Fin 1) f' =
      f' • EuclideanSpace.single (0 : Fin 1) 1 := by
    ext i; rw [Subsingleton.elim i 0]; simp
  rw [hfun, hpt]
  exact hf.smul_const _

private lemma dist_fin3_ordered {X : Fin 3 → EuclideanSpace ℝ (Fin 1)}
    (h01 : (X 0) 0 < (X 1) 0) (h12 : (X 1) 0 < (X 2) 0) :
    dist (X 0) (X 1) = (X 1) 0 - (X 0) 0 ∧ dist (X 1) (X 0) = (X 1) 0 - (X 0) 0 ∧
    dist (X 0) (X 2) = (X 2) 0 - (X 0) 0 ∧ dist (X 2) (X 0) = (X 2) 0 - (X 0) 0 ∧
    dist (X 1) (X 2) = (X 2) 0 - (X 1) 0 ∧ dist (X 2) (X 1) = (X 2) 0 - (X 1) 0 := by
  have h0 : dist (X 0) (X 1) = (X 1) 0 - (X 0) 0 := by
    rw [dist_fin1, abs_of_neg (by linarith)]; ring
  have h1 : dist (X 0) (X 2) = (X 2) 0 - (X 0) 0 := by
    rw [dist_fin1, abs_of_neg (by linarith)]; ring
  have h2 : dist (X 1) (X 2) = (X 2) 0 - (X 1) 0 := by
    rw [dist_fin1, abs_of_neg (by linarith)]; ring
  exact ⟨h0, (dist_comm _ _).trans h0, h1, (dist_comm _ _).trans h1, h2, (dist_comm _ _).trans h2⟩

private lemma rankMass_fin3_eval (X : Fin 3 → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    rankMass (TauCeti.Probability.empiricalMeasureOfFintype X : Measure _) x r =
      ((if dist (X 0) x ≤ r then (1 : ℝ) else 0) +
        (if dist (X 1) x ≤ r then 1 else 0) +
        (if dist (X 2) x ≤ r then 1 else 0)) / 3 := by
  classical
  rw [rankMass_empiricalMeasureOfFintype]
  simp only [Finset.card_filter, Fin.sum_univ_three, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Nat.cast_ofNat]

private lemma rankMass_fin3_left (X : Fin 3 → EuclideanSpace ℝ (Fin 1))
    (h01 : (X 0) 0 < (X 1) 0) (hdist : (X 1) 0 - (X 0) 0 < (X 2) 0 - (X 1) 0) :
    let ν := (TauCeti.Probability.empiricalMeasureOfFintype X : Measure _)
    (∀ i, rankMass ν (X i) (dist (X i) (X i)) = 1 / 3) ∧
    rankMass ν (X 0) (dist (X 0) (X 1)) = 2 / 3 ∧ rankMass ν (X 0) (dist (X 0) (X 2)) = 1 ∧
    rankMass ν (X 1) (dist (X 1) (X 0)) = 2 / 3 ∧ rankMass ν (X 1) (dist (X 1) (X 2)) = 1 ∧
    rankMass ν (X 2) (dist (X 2) (X 1)) = 2 / 3 ∧ rankMass ν (X 2) (dist (X 2) (X 0)) = 1 := by
  dsimp only
  obtain ⟨hd01, hd10, hd02, hd20, hd12, hd21⟩ := dist_fin3_ordered h01 (by linarith)
  rw [fin3_forall]
  simp only [rankMass_fin3_eval, dist_self, hd01, hd10, hd02, hd20, hd12, hd21]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> linarith)

private lemma rankMass_fin3_right (X : Fin 3 → EuclideanSpace ℝ (Fin 1))
    (h12 : (X 1) 0 < (X 2) 0) (hdist : (X 2) 0 - (X 1) 0 < (X 1) 0 - (X 0) 0) :
    let ν := (TauCeti.Probability.empiricalMeasureOfFintype X : Measure _)
    (∀ i, rankMass ν (X i) (dist (X i) (X i)) = 1 / 3) ∧
    rankMass ν (X 0) (dist (X 0) (X 1)) = 2 / 3 ∧ rankMass ν (X 0) (dist (X 0) (X 2)) = 1 ∧
    rankMass ν (X 1) (dist (X 1) (X 2)) = 2 / 3 ∧ rankMass ν (X 1) (dist (X 1) (X 0)) = 1 ∧
    rankMass ν (X 2) (dist (X 2) (X 1)) = 2 / 3 ∧ rankMass ν (X 2) (dist (X 2) (X 0)) = 1 := by
  dsimp only
  obtain ⟨hd01, hd10, hd02, hd20, hd12, hd21⟩ := dist_fin3_ordered (by linarith) h12
  rw [fin3_forall]
  simp only [rankMass_fin3_eval, dist_self, hd01, hd10, hd02, hd20, hd12, hd21]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> linarith)

private lemma topCuckerSmaleField_fin3_eval (K : ℝ → ℝ) (X V : Fin 3 → EuclideanSpace ℝ (Fin 1)) :
    let μ := (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ (X j, V j) : Measure _)
    let ν := (TauCeti.Probability.empiricalMeasureOfFintype X : Measure _)
    topCuckerSmaleField K (spatialMarginal μ) μ (X 0) (V 0) =
      (3 : ℝ)⁻¹ • (K (rankMass ν (X 0) (dist (X 0) (X 1))) • (V 1 - V 0) +
        K (rankMass ν (X 0) (dist (X 0) (X 2))) • (V 2 - V 0)) ∧
    topCuckerSmaleField K (spatialMarginal μ) μ (X 1) (V 1) =
      (3 : ℝ)⁻¹ • (K (rankMass ν (X 1) (dist (X 1) (X 0))) • (V 0 - V 1) +
        K (rankMass ν (X 1) (dist (X 1) (X 2))) • (V 2 - V 1)) ∧
    topCuckerSmaleField K (spatialMarginal μ) μ (X 2) (V 2) =
      (3 : ℝ)⁻¹ • (K (rankMass ν (X 2) (dist (X 2) (X 0))) • (V 0 - V 2) +
        K (rankMass ν (X 2) (dist (X 2) (X 1))) • (V 1 - V 2)) := by
  intro μ ν
  have hρ : spatialMarginal μ = ν := spatialMarginal_empiricalMeasureOfFintype _
  refine ⟨?_, ?_, ?_⟩ <;>
    [rw [topCuckerSmaleField_empirical K X V 0, Fin.sum_univ_three];
     rw [topCuckerSmaleField_empirical K X V 1, Fin.sum_univ_three];
     rw [topCuckerSmaleField_empirical K X V 2, Fin.sum_univ_three]] <;>
    simp only [topCommWeight_def, sub_self, smul_zero, zero_add, add_zero, Nat.cast_ofNat] <;>
    (change (3 : ℝ)⁻¹ • (K (rankMass (spatialMarginal μ) _ _) • _ +
      K (rankMass (spatialMarginal μ) _ _) • _) = _; rw [hρ])

/-- Evaluation of `topCuckerSmaleField` on 3 ordered agents in `ℝ` when `X₀ < X₁` and
`X₁ - X₀ < X₂ - X₁`. -/
theorem topCuckerSmaleField_fin3_left (K : ℝ → ℝ) (X V : Fin 3 → EuclideanSpace ℝ (Fin 1))
    (h01 : (X 0) 0 < (X 1) 0) (hdist : (X 1) 0 - (X 0) 0 < (X 2) 0 - (X 1) 0) :
    let μ := (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ (X j, V j) : Measure _)
    topCuckerSmaleField K (spatialMarginal μ) μ (X 0) (V 0) =
      (3 : ℝ)⁻¹ • (K (2 / 3) • (V 1 - V 0) + K 1 • (V 2 - V 0)) ∧
    topCuckerSmaleField K (spatialMarginal μ) μ (X 1) (V 1) =
      (3 : ℝ)⁻¹ • (K (2 / 3) • (V 0 - V 1) + K 1 • (V 2 - V 1)) ∧
    topCuckerSmaleField K (spatialMarginal μ) μ (X 2) (V 2) =
      (3 : ℝ)⁻¹ • (K (2 / 3) • (V 1 - V 2) + K 1 • (V 0 - V 2)) := by
  intro μ
  obtain ⟨_, h01r, h02r, h10r, h12r, h21r, h20r⟩ := rankMass_fin3_left X h01 hdist
  obtain ⟨e0, e1, e2⟩ := topCuckerSmaleField_fin3_eval K X V
  exact ⟨by rw [e0, h01r, h02r], by rw [e1, h10r, h12r], by rw [e2, h20r, h21r, add_comm]⟩

/-- Evaluation of `topCuckerSmaleField` on 3 ordered agents in `ℝ` when `X₁ < X₂` and
`X₂ - X₁ < X₁ - X₀`. -/
theorem topCuckerSmaleField_fin3_right (K : ℝ → ℝ) (X V : Fin 3 → EuclideanSpace ℝ (Fin 1))
    (h12 : (X 1) 0 < (X 2) 0) (hdist : (X 2) 0 - (X 1) 0 < (X 1) 0 - (X 0) 0) :
    let μ := (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ (X j, V j) : Measure _)
    topCuckerSmaleField K (spatialMarginal μ) μ (X 0) (V 0) =
      (3 : ℝ)⁻¹ • (K (2 / 3) • (V 1 - V 0) + K 1 • (V 2 - V 0)) ∧
    topCuckerSmaleField K (spatialMarginal μ) μ (X 1) (V 1) =
      (3 : ℝ)⁻¹ • (K (2 / 3) • (V 2 - V 1) + K 1 • (V 0 - V 1)) ∧
    topCuckerSmaleField K (spatialMarginal μ) μ (X 2) (V 2) =
      (3 : ℝ)⁻¹ • (K (2 / 3) • (V 1 - V 2) + K 1 • (V 0 - V 2)) := by
  intro μ
  obtain ⟨_, h01r, h02r, h12r, h10r, h21r, h20r⟩ := rankMass_fin3_right X h12 hdist
  obtain ⟨e0, e1, e2⟩ := topCuckerSmaleField_fin3_eval K X V
  exact ⟨by rw [e0, h01r, h02r], by rw [e1, h10r, h12r, add_comm],
    by rw [e2, h20r, h21r, add_comm]⟩

end Helpers1D

section ThreeAgentDiscontinuity

/-- Piecewise-linear nonnegative decreasing Lipschitz communication kernel $K(z) = \max(0, 9(1-z))$
for the three-agent discontinuity example, satisfying $K(1/3) = 6$, $K(2/3) = 3$, and $K(1) = 0$. -/
def threeAgentKernel (z : ℝ) : ℝ := max 0 (9 * (1 - z))

/-- Defining equation for `threeAgentKernel`. -/
theorem threeAgentKernel_def (z : ℝ) : threeAgentKernel z = max 0 (9 * (1 - z)) := rfl

/-- Evaluation of `threeAgentKernel` at `1 / 3`. -/
theorem threeAgentKernel_one_third : threeAgentKernel (1 / 3) = 6 := by
  rw [threeAgentKernel_def]; norm_num

@[simp, grind =]
theorem threeAgentKernel_two_thirds : threeAgentKernel (2 / 3) = 3 := by
  rw [threeAgentKernel_def]; norm_num

@[simp, grind =]
theorem threeAgentKernel_one : threeAgentKernel 1 = 0 := by
  rw [threeAgentKernel_def]; norm_num

/-- `threeAgentKernel` is nonnegative everywhere on `ℝ`. -/
theorem threeAgentKernel_nonneg (z : ℝ) : 0 ≤ threeAgentKernel z := le_max_left 0 _

/-- `threeAgentKernel` is monotone nonincreasing (`Antitone`) on `ℝ`. -/
theorem antitone_threeAgentKernel : Antitone threeAgentKernel := fun _ _ hxy ↦
  max_le_max le_rfl (by linarith)

/-- `threeAgentKernel` is globally Lipschitz with constant `9`. -/
theorem lipschitzWith_threeAgentKernel : LipschitzWith 9 threeAgentKernel := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [threeAgentKernel_def, NNReal.coe_ofNat]
  calc dist (max 0 (9 * (1 - x))) (max 0 (9 * (1 - y)))
      ≤ dist (9 * (1 - x)) (9 * (1 - y)) :=
        (LipschitzWith.id.const_max 0).dist_le_mul _ _ |>.trans (by simp)
    _ = 9 * dist x y := by
        simp only [Real.dist_eq]
        rw [show 9 * (1 - x) - 9 * (1 - y) = -9 * (x - y) by ring, abs_mul, abs_neg]
        norm_num

/-- Explicit closed-form velocity trajectories $V_i(t)$ of the three-agent system on
`EuclideanSpace ℝ (Fin 1)` with initial offset parameter `ε`. -/
def threeAgentVel (ε t : ℝ) (i : Fin 3) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 <|
    if ε < 0 then
      ![-(1 + Real.exp (-2 * t)) / 2, -(1 - Real.exp (-2 * t)) / 2,
        (-1 + 4 * Real.exp (-t) - Real.exp (-2 * t)) / 2] i
    else
      ![-(-1 + 4 * Real.exp (-t) - Real.exp (-2 * t)) / 2, (1 - Real.exp (-2 * t)) / 2,
        (1 + Real.exp (-2 * t)) / 2] i

/-- Defining equation for `threeAgentVel`. -/
theorem threeAgentVel_def (ε t : ℝ) (i : Fin 3) :
    threeAgentVel ε t i = EuclideanSpace.single 0 (if ε < 0 then
      ![-(1 + Real.exp (-2 * t)) / 2, -(1 - Real.exp (-2 * t)) / 2,
        (-1 + 4 * Real.exp (-t) - Real.exp (-2 * t)) / 2] i
    else
      ![-(-1 + 4 * Real.exp (-t) - Real.exp (-2 * t)) / 2, (1 - Real.exp (-2 * t)) / 2,
        (1 + Real.exp (-2 * t)) / 2] i) := rfl

/-- Explicit closed-form position trajectories $X_i(t) = X_i(0) + \int_0^t V_i(s)\,ds$ of the
three-agent system on `EuclideanSpace ℝ (Fin 1)`. -/
def threeAgentPos (ε t : ℝ) (i : Fin 3) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 <|
    if ε < 0 then
      ![-1 - t / 2 - (1 - Real.exp (-2 * t)) / 4, ε - t / 2 + (1 - Real.exp (-2 * t)) / 4,
        1 - t / 2 + 2 * (1 - Real.exp (-t)) - (1 - Real.exp (-2 * t)) / 4] i
    else
      ![-1 + t / 2 - 2 * (1 - Real.exp (-t)) + (1 - Real.exp (-2 * t)) / 4,
        ε + t / 2 - (1 - Real.exp (-2 * t)) / 4, 1 + t / 2 + (1 - Real.exp (-2 * t)) / 4] i

/-- Defining equation for `threeAgentPos`. -/
theorem threeAgentPos_def (ε t : ℝ) (i : Fin 3) :
    threeAgentPos ε t i = EuclideanSpace.single 0 (if ε < 0 then
      ![-1 - t / 2 - (1 - Real.exp (-2 * t)) / 4, ε - t / 2 + (1 - Real.exp (-2 * t)) / 4,
        1 - t / 2 + 2 * (1 - Real.exp (-t)) - (1 - Real.exp (-2 * t)) / 4] i
    else
      ![-1 + t / 2 - 2 * (1 - Real.exp (-t)) + (1 - Real.exp (-2 * t)) / 4,
        ε + t / 2 - (1 - Real.exp (-2 * t)) / 4, 1 + t / 2 + (1 - Real.exp (-2 * t)) / 4] i) := rfl

/-- At `t = 0`, `threeAgentPos` matches the initial positions `(-1, ε, 1)`. -/
@[simp]
theorem threeAgentPos_zero (ε : ℝ) :
    threeAgentPos ε 0 0 = EuclideanSpace.single 0 (-1) ∧
    threeAgentPos ε 0 1 = EuclideanSpace.single 0 ε ∧
    threeAgentPos ε 0 2 = EuclideanSpace.single 0 1 := by
  by_cases hε : ε < 0 <;>
    simp only [threeAgentPos_def, hε, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> norm_num

/-- At `t = 0`, `threeAgentVel` matches the initial velocities `(-1, 0, 1)`. -/
@[simp]
theorem threeAgentVel_zero (ε : ℝ) :
    threeAgentVel ε 0 0 = EuclideanSpace.single 0 (-1) ∧
    threeAgentVel ε 0 1 = EuclideanSpace.single 0 0 ∧
    threeAgentVel ε 0 2 = EuclideanSpace.single 0 1 := by
  by_cases hε : ε < 0 <;>
    simp only [threeAgentVel_def, hε, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> norm_num

/-- Empirical phase-space probability measure $\mu^3_t(\varepsilon)$ of the three-agent trajectory
at time `t`. -/
def threeAgentEmpirical (ε t : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  TauCeti.Probability.empiricalMeasureOfFintype fun i : Fin 3 ↦
    (threeAgentPos ε t i, threeAgentVel ε t i)

/-- Defining equation for `threeAgentEmpirical`. -/
theorem threeAgentEmpirical_def (ε t : ℝ) :
    threeAgentEmpirical ε t =
      TauCeti.Probability.empiricalMeasureOfFintype fun i : Fin 3 ↦
        (threeAgentPos ε t i, threeAgentVel ε t i) := rfl

/-- For `ε ∈ (-1, 0)` and all `t ≥ 0`, the agent positions stay strictly ordered and agent `2`
remains strictly closer to agent `1` than to agent `3`. -/
theorem threeAgentPos_strictMono_and_dist_neg {ε t : ℝ} (hε : ε ∈ Set.Ioo (-1) 0) (ht : 0 ≤ t) :
    (threeAgentPos ε t 0) 0 < (threeAgentPos ε t 1) 0 ∧
    (threeAgentPos ε t 1) 0 < (threeAgentPos ε t 2) 0 ∧
    dist (threeAgentPos ε t 1) (threeAgentPos ε t 0) <
      dist (threeAgentPos ε t 2) (threeAgentPos ε t 1) := by
  have hexp2 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsq : 0 ≤ (1 - Real.exp (-t)) ^ 2 := sq_nonneg _
  have hexp_ident : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h01 : (threeAgentPos ε t 0) 0 < (threeAgentPos ε t 1) 0 := by
    simp only [threeAgentPos_def, hε.2, ↓reduceIte, single0_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith [hε.1]
  have hgap : (threeAgentPos ε t 1) 0 - (threeAgentPos ε t 0) 0 <
      (threeAgentPos ε t 2) 0 - (threeAgentPos ε t 1) 0 := by
    simp only [threeAgentPos_def, hε.2, ↓reduceIte, single0_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hε.2, hsq, hexp_ident]
  refine ⟨h01, by linarith, ?_⟩
  rw [dist_fin1, dist_fin1, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  exact hgap

/-- For `ε ∈ (0, 1)` and all `t ≥ 0`, the agent positions stay strictly ordered and agent `2`
remains strictly closer to agent `3` than to agent `1`. -/
theorem threeAgentPos_strictMono_and_dist_pos {ε t : ℝ} (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    (threeAgentPos ε t 0) 0 < (threeAgentPos ε t 1) 0 ∧
    (threeAgentPos ε t 1) 0 < (threeAgentPos ε t 2) 0 ∧
    dist (threeAgentPos ε t 2) (threeAgentPos ε t 1) <
      dist (threeAgentPos ε t 1) (threeAgentPos ε t 0) := by
  have hnotneg : ¬ ε < 0 := not_lt.mpr hε.1.le
  have hexp2 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsq : 0 ≤ (1 - Real.exp (-t)) ^ 2 := sq_nonneg _
  have hexp_ident : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h12 : (threeAgentPos ε t 1) 0 < (threeAgentPos ε t 2) 0 := by
    simp only [threeAgentPos_def, hnotneg, ↓reduceIte, single0_apply, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith [hε.2]
  have hgap : (threeAgentPos ε t 2) 0 - (threeAgentPos ε t 1) 0 <
      (threeAgentPos ε t 1) 0 - (threeAgentPos ε t 0) 0 := by
    simp only [threeAgentPos_def, hnotneg, ↓reduceIte, single0_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hε.1, hsq, hexp_ident]
  refine ⟨by linarith, h12, ?_⟩
  rw [dist_fin1, dist_fin1, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  exact hgap

/-- For every `ε ∈ (-1, 1) \ {0}` and `t ≥ 0`, all pairwise rank masses $M[S\mu^3_t](X_i(t),
|X_i(t) - X_j(t)|)$ stay constant in time. -/
theorem rankMass_threeAgentEmpirical_eq_initial {ε t : ℝ}
    (hε : ε ∈ Set.Ioo (-1) 0 ∪ Set.Ioo 0 1) (ht : 0 ≤ t) (i j : Fin 3) :
    let ρt := spatialMarginal (threeAgentEmpirical ε t :
      Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    let ρ0 := spatialMarginal (threeAgentEmpirical ε 0 :
      Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    rankMass ρt (threeAgentPos ε t i) (dist (threeAgentPos ε t i) (threeAgentPos ε t j)) =
      rankMass ρ0 (threeAgentPos ε 0 i) (dist (threeAgentPos ε 0 i) (threeAgentPos ε 0 j)) := by
  intro ρt ρ0
  have hρ (s : ℝ) : spatialMarginal (threeAgentEmpirical ε s :
      Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) =
      (TauCeti.Probability.empiricalMeasureOfFintype (threeAgentPos ε s) : Measure _) := by
    rw [threeAgentEmpirical_def]; exact spatialMarginal_empiricalMeasureOfFintype _
  dsimp only [ρt, ρ0]
  rw [hρ t, hρ 0]
  rcases hε with hneg | hpos
  · obtain ⟨h01t, _, hdt⟩ := threeAgentPos_strictMono_and_dist_neg hneg ht
    obtain ⟨h010, _, hd0⟩ := threeAgentPos_strictMono_and_dist_neg hneg le_rfl
    rw [dist_fin1, dist_fin1, abs_of_pos (by linarith), abs_of_pos (by linarith [hdt])] at hdt
    rw [dist_fin1, dist_fin1, abs_of_pos (by linarith), abs_of_pos (by linarith [hd0])] at hd0
    obtain ⟨ht_d, ht01, ht02, ht10, ht12, ht21, ht20⟩ :=
      rankMass_fin3_left (threeAgentPos ε t) h01t hdt
    obtain ⟨h0_d, h001, h002, h010', h012, h021, h020⟩ :=
      rankMass_fin3_left (threeAgentPos ε 0) h010 hd0
    revert i j; simp only [fin3_forall]
    exact ⟨⟨by rw [ht_d, h0_d], by linarith, by linarith⟩,
      ⟨by linarith, by rw [ht_d, h0_d], by linarith⟩,
      ⟨by linarith, by linarith, by rw [ht_d, h0_d]⟩⟩
  · obtain ⟨_, h12t, hdt⟩ := threeAgentPos_strictMono_and_dist_pos hpos ht
    obtain ⟨_, h120, hd0⟩ := threeAgentPos_strictMono_and_dist_pos hpos le_rfl
    rw [dist_fin1, dist_fin1, abs_of_pos (by linarith), abs_of_pos (by linarith [hdt])] at hdt
    rw [dist_fin1, dist_fin1, abs_of_pos (by linarith), abs_of_pos (by linarith [hd0])] at hd0
    obtain ⟨ht_d, ht01, ht02, ht12, ht10, ht21, ht20⟩ :=
      rankMass_fin3_right (threeAgentPos ε t) h12t hdt
    obtain ⟨h0_d, h001, h002, h012, h010', h021, h020⟩ :=
      rankMass_fin3_right (threeAgentPos ε 0) h120 hd0
    revert i j; simp only [fin3_forall]
    exact ⟨⟨by rw [ht_d, h0_d], by linarith, by linarith⟩,
      ⟨by linarith, by rw [ht_d, h0_d], by linarith⟩,
      ⟨by linarith, by linarith, by rw [ht_d, h0_d]⟩⟩

/-- Time derivative of `threeAgentPos` equals `threeAgentVel` at every `t : ℝ`. -/
theorem hasDerivAt_threeAgentPos (ε t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s ↦ threeAgentPos ε s i) (threeAgentVel ε t i) t := by
  have hd1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).fun_neg.exp
  have hd2 : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2)).exp
  revert i; rw [fin3_forall]
  simp_rw [threeAgentVel_def, threeAgentPos_def]
  by_cases hε : ε < 0 <;> simp only [hε, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  · refine ⟨hasDerivAt_single0 ?_, hasDerivAt_single0 ?_, hasDerivAt_single0 ?_⟩
    · rw [show -(1 + Real.exp (-2 * t)) / 2 =
        0 - 1 / 2 - (0 - -2 * Real.exp (-2 * t)) / 4 by ring]
      exact (((hasDerivAt_const t (-1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const 2)).fun_sub
        (((hasDerivAt_const t (1 : ℝ)).fun_sub hd2).div_const 4))
    · rw [show -(1 - Real.exp (-2 * t)) / 2 =
        0 - 1 / 2 + (0 - -2 * Real.exp (-2 * t)) / 4 by ring]
      exact (((hasDerivAt_const t ε).fun_sub ((hasDerivAt_id t).div_const 2)).fun_add
        (((hasDerivAt_const t (1 : ℝ)).fun_sub hd2).div_const 4))
    · rw [show (-1 + 4 * Real.exp (-t) - Real.exp (-2 * t)) / 2 =
        0 - 1 / 2 + 2 * (0 - -Real.exp (-t)) - (0 - -2 * Real.exp (-2 * t)) / 4 by ring]
      exact ((((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const 2)).fun_add
        (((hasDerivAt_const t (1 : ℝ)).fun_sub hd1).const_mul 2)).fun_sub
        (((hasDerivAt_const t (1 : ℝ)).fun_sub hd2).div_const 4))
  · refine ⟨hasDerivAt_single0 ?_, hasDerivAt_single0 ?_, hasDerivAt_single0 ?_⟩
    · rw [show -(-1 + 4 * Real.exp (-t) - Real.exp (-2 * t)) / 2 =
        0 + 1 / 2 - 2 * (0 - -Real.exp (-t)) + (0 - -2 * Real.exp (-2 * t)) / 4 by ring]
      exact ((((hasDerivAt_const t (-1 : ℝ)).fun_add ((hasDerivAt_id t).div_const 2)).fun_sub
        (((hasDerivAt_const t (1 : ℝ)).fun_sub hd1).const_mul 2)).fun_add
        (((hasDerivAt_const t (1 : ℝ)).fun_sub hd2).div_const 4))
    · rw [show (1 - Real.exp (-2 * t)) / 2 =
        0 + 1 / 2 - (0 - -2 * Real.exp (-2 * t)) / 4 by ring]
      exact (((hasDerivAt_const t ε).fun_add ((hasDerivAt_id t).div_const 2)).fun_sub
        (((hasDerivAt_const t (1 : ℝ)).fun_sub hd2).div_const 4))
    · rw [show (1 + Real.exp (-2 * t)) / 2 =
        0 + 1 / 2 + (0 - -2 * Real.exp (-2 * t)) / 4 by ring]
      exact (((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).div_const 2)).fun_add
        (((hasDerivAt_const t (1 : ℝ)).fun_sub hd2).div_const 4))

/-- `threeAgentVel` satisfies the piecewise-linear three-agent velocity system at every `t : ℝ`. -/
theorem hasDerivAt_threeAgentVel_linear (ε t : ℝ) :
    HasDerivAt (fun s ↦ threeAgentVel ε s 0) (threeAgentVel ε t 1 - threeAgentVel ε t 0) t ∧
    HasDerivAt (fun s ↦ threeAgentVel ε s 1)
      (if ε < 0 then threeAgentVel ε t 0 - threeAgentVel ε t 1
        else threeAgentVel ε t 2 - threeAgentVel ε t 1) t ∧
    HasDerivAt (fun s ↦ threeAgentVel ε s 2) (threeAgentVel ε t 1 - threeAgentVel ε t 2) t := by
  have hd1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).fun_neg.exp
  have hd2 : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2)).exp
  simp_rw [threeAgentVel_def]
  by_cases hε : ε < 0 <;> simp only [hε, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ← PiLp.single_sub]
  · refine ⟨hasDerivAt_single0 ?_, hasDerivAt_single0 ?_, hasDerivAt_single0 ?_⟩
    · rw [show -(1 - Real.exp (-2 * t)) / 2 - -(1 + Real.exp (-2 * t)) / 2 =
        -(0 + -2 * Real.exp (-2 * t)) / 2 by ring]
      exact (((hasDerivAt_const t (1 : ℝ)).fun_add hd2).fun_neg.div_const 2)
    · rw [show -(1 + Real.exp (-2 * t)) / 2 - -(1 - Real.exp (-2 * t)) / 2 =
        -(0 - -2 * Real.exp (-2 * t)) / 2 by ring]
      exact (((hasDerivAt_const t (1 : ℝ)).fun_sub hd2).fun_neg.div_const 2)
    · rw [show -(1 - Real.exp (-2 * t)) / 2 - (-1 + 4 * Real.exp (-t) - Real.exp (-2 * t)) / 2 =
        (0 + 4 * -Real.exp (-t) - -2 * Real.exp (-2 * t)) / 2 by ring]
      exact ((((hasDerivAt_const t (-1 : ℝ)).fun_add (hd1.const_mul 4)).fun_sub hd2).div_const 2)
  · refine ⟨hasDerivAt_single0 ?_, hasDerivAt_single0 ?_, hasDerivAt_single0 ?_⟩
    · rw [show (1 - Real.exp (-2 * t)) / 2 - -(-1 + 4 * Real.exp (-t) - Real.exp (-2 * t)) / 2 =
        -(0 + 4 * -Real.exp (-t) - -2 * Real.exp (-2 * t)) / 2 by ring]
      exact ((((hasDerivAt_const t (-1 : ℝ)).fun_add
        (hd1.const_mul 4)).fun_sub hd2).fun_neg.div_const 2)
    · rw [show (1 + Real.exp (-2 * t)) / 2 - (1 - Real.exp (-2 * t)) / 2 =
        (0 - -2 * Real.exp (-2 * t)) / 2 by ring]
      exact (((hasDerivAt_const t (1 : ℝ)).fun_sub hd2).div_const 2)
    · rw [show (1 - Real.exp (-2 * t)) / 2 - (1 + Real.exp (-2 * t)) / 2 =
        (0 + -2 * Real.exp (-2 * t)) / 2 by ring]
      exact (((hasDerivAt_const t (1 : ℝ)).fun_add hd2).div_const 2)

/-- For `ε ∈ (-1, 1) \ {0}` and every `t ≥ 0`, `(threeAgentPos ε, threeAgentVel ε)` solves the
microscopic topological Cucker–Smale velocity equation driven by `threeAgentKernel`. -/
theorem hasDerivAt_threeAgentVel_topCuckerSmaleField {ε t : ℝ}
    (hε : ε ∈ Set.Ioo (-1) 0 ∪ Set.Ioo 0 1) (ht : 0 ≤ t) (i : Fin 3) :
    let μt := (threeAgentEmpirical ε t :
      Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    HasDerivAt (fun s ↦ threeAgentVel ε s i)
      (topCuckerSmaleField threeAgentKernel (spatialMarginal μt) μt
        (threeAgentPos ε t i) (threeAgentVel ε t i)) t := by
  intro μt
  obtain ⟨h0, h1, h2⟩ := hasDerivAt_threeAgentVel_linear ε t
  dsimp only [μt]; rw [threeAgentEmpirical_def]
  rcases hε with hneg | hpos
  · obtain ⟨h01, _, hd⟩ := threeAgentPos_strictMono_and_dist_neg hneg ht
    rw [dist_fin1, dist_fin1, abs_of_pos (by linarith), abs_of_pos (by linarith [hd])] at hd
    obtain ⟨hf0, hf1, hf2⟩ := topCuckerSmaleField_fin3_left threeAgentKernel
      (threeAgentPos ε t) (threeAgentVel ε t) h01 hd
    simp only [hneg.2, ↓reduceIte] at h1
    revert i; rw [fin3_forall]
    refine ⟨?_, ?_, ?_⟩
    · rw [hf0, threeAgentKernel_two_thirds, threeAgentKernel_one]; simpa [smul_smul] using h0
    · rw [hf1, threeAgentKernel_two_thirds, threeAgentKernel_one]; simpa [smul_smul] using h1
    · rw [hf2, threeAgentKernel_two_thirds, threeAgentKernel_one]; simpa [smul_smul] using h2
  · have hnotneg : ¬ ε < 0 := not_lt.mpr hpos.1.le
    obtain ⟨_, h12, hd⟩ := threeAgentPos_strictMono_and_dist_pos hpos ht
    rw [dist_fin1, dist_fin1, abs_of_pos (by linarith), abs_of_pos (by linarith [hd])] at hd
    obtain ⟨hf0, hf1, hf2⟩ := topCuckerSmaleField_fin3_right threeAgentKernel
      (threeAgentPos ε t) (threeAgentVel ε t) h12 hd
    simp only [hnotneg, ↓reduceIte] at h1
    revert i; rw [fin3_forall]
    refine ⟨?_, ?_, ?_⟩
    · rw [hf0, threeAgentKernel_two_thirds, threeAgentKernel_one]; simpa [smul_smul] using h0
    · rw [hf1, threeAgentKernel_two_thirds, threeAgentKernel_one]; simpa [smul_smul] using h1
    · rw [hf2, threeAgentKernel_two_thirds, threeAgentKernel_one]; simpa [smul_smul] using h2

/-- For every `ε ∈ (-1, 1) \ {0}` and `T : ℝ`, `threeAgentEmpirical ε` is a weak solution of the
topological Cucker–Smale equation on `[0, T]`. -/
theorem isWeakTopCuckerSmaleSol_threeAgentEmpirical {ε : ℝ}
    (hε : ε ∈ Set.Ioo (-1) 0 ∪ Set.Ioo 0 1) (T : ℝ) :
    IsWeakTopCuckerSmaleSol threeAgentKernel (threeAgentEmpirical ε 0)
      (threeAgentEmpirical ε) T := by
  have hX_diff : ∀ i, Differentiable ℝ (fun t ↦ threeAgentPos ε t i) :=
    fun i t ↦ (hasDerivAt_threeAgentPos ε t i).differentiableAt
  have hV_diff : ∀ i, Differentiable ℝ (fun t ↦ threeAgentVel ε t i) := by
    rw [fin3_forall]
    exact ⟨fun t ↦ (hasDerivAt_threeAgentVel_linear ε t).1.differentiableAt,
      fun t ↦ (hasDerivAt_threeAgentVel_linear ε t).2.1.differentiableAt,
      fun t ↦ (hasDerivAt_threeAgentVel_linear ε t).2.2.differentiableAt⟩
  have hinj : Function.Injective fun i : Fin 3 ↦ (threeAgentPos ε 0 i, threeAgentVel ε 0 i) := by
    obtain ⟨hv0, hv1, hv2⟩ := threeAgentVel_zero ε
    have hbad {i j : Fin 3} (h : (threeAgentPos ε 0 i, threeAgentVel ε 0 i) =
        (threeAgentPos ε 0 j, threeAgentVel ε 0 j)) :
        (threeAgentVel ε 0 i) 0 = (threeAgentVel ε 0 j) 0 := congrArg (fun p ↦ p.2 0) h
    intro i j; revert i j; simp only [fin3_forall]
    refine ⟨⟨fun _ ↦ trivial, fun h ↦ ?_, fun h ↦ ?_⟩,
      ⟨fun h ↦ ?_, fun _ ↦ trivial, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_, fun _ ↦ trivial⟩⟩ <;>
      (have hv := hbad h; simp only [hv0, hv1, hv2, single0_apply] at hv; norm_num at hv)
  have hemp : threeAgentEmpirical ε = fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype
      fun i : Fin 3 ↦ (threeAgentPos ε t i, threeAgentVel ε t i) := rfl
  rw [threeAgentEmpirical_def, hemp]
  exact empirical_isWeakTopCuckerSmaleSol_of_hasDerivAt threeAgentKernel
    (threeAgentPos ε) (threeAgentVel ε)
    (fun i ↦ (hX_diff i).continuous.continuousOn) (fun i ↦ (hV_diff i).continuous.continuousOn)
    (fun i t _ ↦ hasDerivAt_threeAgentPos ε t i)
    (fun i t ht ↦ hasDerivAt_threeAgentVel_topCuckerSmaleField hε ht.1.le i) hinj

/-- Quantitative jump of the middle agent's velocity across `ε = 0`: for any `ε_neg < 0 < ε_pos`
and `t > 0`, `‖V₂(ε_pos, t) - V₂(ε_neg, t)‖ = 1 - exp(-2t) > 0`. -/
theorem norm_threeAgentVel_pos_sub_neg {ε_neg ε_pos t : ℝ}
    (hε_neg : ε_neg < 0) (hε_pos : 0 < ε_pos) (ht : 0 < t) :
    ‖threeAgentVel ε_pos t 1 - threeAgentVel ε_neg t 1‖ = 1 - Real.exp (-2 * t) ∧
    0 < 1 - Real.exp (-2 * t) := by
  have hpos_gap : 0 < 1 - Real.exp (-2 * t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hnotneg : ¬ ε_pos < 0 := not_lt.mpr hε_pos.le
  refine ⟨?_, hpos_gap⟩
  simp only [threeAgentVel_def, hnotneg, hε_neg, ↓reduceIte, Matrix.cons_val_one,
    Matrix.cons_val_zero, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]
  rw [show (1 - Real.exp (-2 * t)) / 2 - -(1 - Real.exp (-2 * t)) / 2 =
    1 - Real.exp (-2 * t) by ring, abs_of_pos hpos_gap]

/-- Left and right limits of `threeAgentVel ε t 1` as `ε → 0⁻` and `ε → 0⁺`, and discontinuity at
`ε = 0` for every `t > 0`. -/
theorem tendsto_threeAgentVel_nhdsLT_and_nhdsGT_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε ↦ threeAgentVel ε t 1) (𝓝[<] 0)
      (𝓝 (EuclideanSpace.single 0 (-(1 - Real.exp (-2 * t)) / 2))) ∧
    Tendsto (fun ε ↦ threeAgentVel ε t 1) (𝓝[>] 0)
      (𝓝 (EuclideanSpace.single 0 ((1 - Real.exp (-2 * t)) / 2))) ∧
    ¬ ContinuousAt (fun ε ↦ threeAgentVel ε t) 0 := by
  have hlt : Tendsto (fun ε ↦ threeAgentVel ε t 1) (𝓝[<] 0)
      (𝓝 (EuclideanSpace.single 0 (-(1 - Real.exp (-2 * t)) / 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp [threeAgentVel_def, Set.mem_Iio.mp hε]
  have hgt : Tendsto (fun ε ↦ threeAgentVel ε t 1) (𝓝[>] 0)
      (𝓝 (EuclideanSpace.single 0 ((1 - Real.exp (-2 * t)) / 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hnotneg : ¬ ε < 0 := not_lt.mpr (Set.mem_Ioi.mp hε).le
    simp [threeAgentVel_def, hnotneg]
  refine ⟨hlt, hgt, fun hcont ↦ ?_⟩
  have hcont1 : Tendsto (fun ε ↦ threeAgentVel ε t 1) (𝓝 0) (𝓝 (threeAgentVel 0 t 1)) :=
    ((continuous_apply (A := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1)) 1).tendsto _).comp
      hcont.tendsto
  have heq := tendsto_nhds_unique (hcont1.mono_left nhdsWithin_le_nhds) hlt
  have heq' := tendsto_nhds_unique (hcont1.mono_left nhdsWithin_le_nhds) hgt
  have hsame : (EuclideanSpace.single (0 : Fin 1) (-(1 - Real.exp (-2 * t)) / 2)) 0 =
      (EuclideanSpace.single (0 : Fin 1) ((1 - Real.exp (-2 * t)) / 2)) 0 :=
    congrArg (fun v ↦ v 0) (heq.symm.trans heq')
  simp only [single0_apply] at hsame
  have hexp : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- Bounded continuous phase-space test function $\alpha(x, v) = \max(-1, \min(1, v_0))$ detecting
weak discontinuity of `threeAgentEmpirical` across `ε = 0`. -/
def threeAgentTestBCF :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ max (-1) (min 1 (p.2 0)),
      continuous_const.max
        (continuous_const.min ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))⟩
    2 (fun p q ↦ by
      simp only [ContinuousMap.coe_mk]
      have hp : -1 ≤ max (-1 : ℝ) (min 1 (p.2 0)) ∧ max (-1 : ℝ) (min 1 (p.2 0)) ≤ 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hq : -1 ≤ max (-1 : ℝ) (min 1 (q.2 0)) ∧ max (-1 : ℝ) (min 1 (q.2 0)) ≤ 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩)

@[simp, grind =]
theorem threeAgentTestBCF_apply (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    threeAgentTestBCF p = max (-1) (min 1 (p.2 0)) := rfl

/-- The initial empirical measure `ε ↦ threeAgentEmpirical ε 0` varies continuously in the weak
topology across all `ε : ℝ` (in particular at `ε = 0`). -/
theorem continuous_threeAgentEmpirical_zero :
    Continuous (fun ε ↦ threeAgentEmpirical ε 0) := by
  have hcfg : (fun ε : ℝ ↦ fun i : Fin 3 ↦ (threeAgentPos ε 0 i, threeAgentVel ε 0 i)) =
      fun ε i ↦ (![EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 ε,
          EuclideanSpace.single 0 1] i,
        ![EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 0,
          EuclideanSpace.single 0 1] i) := by
    ext ε i x
    · obtain ⟨hp0, hp1, hp2⟩ := threeAgentPos_zero ε
      revert i; rw [fin3_forall]; simp [hp0, hp1, hp2]
    · obtain ⟨hv0, hv1, hv2⟩ := threeAgentVel_zero ε
      revert i; rw [fin3_forall]; simp [hv0, hv1, hv2]
  have hlin : Continuous (fun ε : ℝ ↦ EuclideanSpace.single (0 : Fin 1) ε) := by
    have hfun : (fun ε : ℝ ↦ EuclideanSpace.single (0 : Fin 1) ε) =
        fun ε ↦ ε • EuclideanSpace.single (0 : Fin 1) 1 := by
      ext ε k; rw [Subsingleton.elim k 0]; simp
    rw [hfun]; exact continuous_id.smul continuous_const
  have hcont_cfg : Continuous (fun ε : ℝ ↦ fun i : Fin 3 ↦
      (threeAgentPos ε 0 i, threeAgentVel ε 0 i)) := by
    rw [hcfg]; refine continuous_pi ?_; rw [fin3_forall]
    exact ⟨continuous_const.prodMk continuous_const, hlin.prodMk continuous_const,
      continuous_const.prodMk continuous_const⟩
  exact TauCeti.Probability.continuous_empiricalMeasureOfFintype.comp hcont_cfg

private lemma integral_threeAgentTestBCF_eq {ε t : ℝ} (ht : 0 ≤ t) :
    ∫ p, threeAgentTestBCF p ∂(threeAgentEmpirical ε t : Measure _) =
      if ε < 0 then -(1 - Real.exp (-t)) * (3 - Real.exp (-t)) / 6
      else (1 - Real.exp (-t)) * (3 - Real.exp (-t)) / 6 := by
  rw [threeAgentEmpirical_def, TauCeti.Probability.integral_empiricalMeasureOfFintype
    threeAgentTestBCF.continuous.stronglyMeasurable, Fintype.card_fin, Fin.sum_univ_three]
  have hu_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hu_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hu2 : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have clamp_eq {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) : max (-1) (min 1 x) = x := by
    rw [min_eq_right hx2, max_eq_right hx1]
  simp only [threeAgentTestBCF_apply, threeAgentVel_def, single0_apply, Nat.cast_ofNat,
    smul_eq_mul]
  by_cases hε : ε < 0 <;> simp only [hε, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  · rw [clamp_eq (by nlinarith) (by nlinarith), clamp_eq (by nlinarith) (by nlinarith),
      clamp_eq (by nlinarith [sq_nonneg (Real.exp (-t) - 2)])
        (by nlinarith [sq_nonneg (Real.exp (-t) - 2)]), hu2]; ring
  · rw [clamp_eq (by nlinarith [sq_nonneg (Real.exp (-t) - 2)])
        (by nlinarith [sq_nonneg (Real.exp (-t) - 2)]),
      clamp_eq (by nlinarith) (by nlinarith), clamp_eq (by nlinarith) (by nlinarith), hu2]; ring

/-- For every `t > 0`, the integral of `threeAgentTestBCF` against `threeAgentEmpirical ε t`
converges as `ε → 0⁻` and `ε → 0⁺` to strictly opposite nonzero limits. -/
theorem threeAgentEmpirical_integral_limits_ne {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε ↦ ∫ p, threeAgentTestBCF p ∂(threeAgentEmpirical ε t : Measure _))
      (𝓝[<] 0) (𝓝 (-(1 - Real.exp (-t)) * (3 - Real.exp (-t)) / 6)) ∧
    Tendsto (fun ε ↦ ∫ p, threeAgentTestBCF p ∂(threeAgentEmpirical ε t : Measure _))
      (𝓝[>] 0) (𝓝 ((1 - Real.exp (-t)) * (3 - Real.exp (-t)) / 6)) ∧
    -(1 - Real.exp (-t)) * (3 - Real.exp (-t)) / 6 <
      (1 - Real.exp (-t)) * (3 - Real.exp (-t)) / 6 := by
  have hlt : Tendsto (fun ε ↦ ∫ p, threeAgentTestBCF p ∂(threeAgentEmpirical ε t : Measure _))
      (𝓝[<] 0) (𝓝 (-(1 - Real.exp (-t)) * (3 - Real.exp (-t)) / 6)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [integral_threeAgentTestBCF_eq ht.le]
    simp only [Set.mem_Iio.mp hε, ↓reduceIte]
  have hgt : Tendsto (fun ε ↦ ∫ p, threeAgentTestBCF p ∂(threeAgentEmpirical ε t : Measure _))
      (𝓝[>] 0) (𝓝 ((1 - Real.exp (-t)) * (3 - Real.exp (-t)) / 6)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hnotneg : ¬ ε < 0 := not_lt.mpr (Set.mem_Ioi.mp hε).le
    rw [integral_threeAgentTestBCF_eq ht.le]
    simp only [hnotneg, ↓reduceIte]
  have hexp : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < (1 - Real.exp (-t)) * (3 - Real.exp (-t)) / 6 := by nlinarith [Real.exp_pos (-t)]
  exact ⟨hlt, hgt, by linarith⟩

/-- Weak discontinuity of the empirical measure at every positive time `t > 0`: although
`ε ↦ threeAgentEmpirical ε 0` converges weakly as `ε → 0`, `threeAgentEmpirical ε t` has no weak
limit along `𝓝[≠] 0`. -/
theorem not_exists_tendsto_threeAgentEmpirical_nhdsNE_zero {t : ℝ} (ht : 0 < t) :
    ¬ ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      Tendsto (fun ε ↦ threeAgentEmpirical ε t) (𝓝[≠] 0) (𝓝 ν) := by
  rintro ⟨ν, hν⟩
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) threeAgentTestBCF
  obtain ⟨hlt, hgt, hne⟩ := threeAgentEmpirical_integral_limits_ne ht
  have hsub_lt : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (fun _ hx ↦ (Set.mem_Iio.mp hx).ne)
  have hsub_gt : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
  have h1 := tendsto_nhds_unique (hint.mono_left hsub_lt) hlt
  have h2 := tendsto_nhds_unique (hint.mono_left hsub_gt) hgt
  exact hne.ne (h1.symm.trans h2)

end ThreeAgentDiscontinuity

section PhaseSpacePartition

/-- Regular phase-space locus $\mathcal{R}$: for every triple of pairwise distinct agent indices
`i, j, k`, `dist (X i) (X k) ≠ dist (X j) (X k)`. -/
def isRegularAgentState {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (Fin N → EuclideanSpace ℝ (Fin d)) → Prop :=
  Function.const _
    (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → dist (X i) (X k) ≠ dist (X j) (X k))

/-- Defining equation for `isRegularAgentState`. -/
theorem isRegularAgentState_def {N d : ℕ} (X V : Fin N → EuclideanSpace ℝ (Fin d)) :
    isRegularAgentState X V =
      (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → dist (X i) (X k) ≠ dist (X j) (X k)) := rfl

@[simp, grind =]
theorem isRegularAgentState_iff {N d : ℕ} (X V : Fin N → EuclideanSpace ℝ (Fin d)) :
    isRegularAgentState X V ↔
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → dist (X i) (X k) ≠ dist (X j) (X k) := Iff.rfl

/-- Iso-rank phase-space locus $\mathcal{S}$: there exist pairwise distinct agent indices
`i, j, k` such that `dist (X i) (X k) = dist (X j) (X k)`. -/
def isIsoRankState {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (Fin N → EuclideanSpace ℝ (Fin d)) → Prop :=
  Function.const _
    (∃ i j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ dist (X i) (X k) = dist (X j) (X k))

/-- Defining equation for `isIsoRankState`. -/
theorem isIsoRankState_def {N d : ℕ} (X V : Fin N → EuclideanSpace ℝ (Fin d)) :
    isIsoRankState X V =
      (∃ i j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ dist (X i) (X k) = dist (X j) (X k)) := rfl

@[simp, grind =]
theorem isIsoRankState_iff {N d : ℕ} (X V : Fin N → EuclideanSpace ℝ (Fin d)) :
    isIsoRankState X V ↔
      ∃ i j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ dist (X i) (X k) = dist (X j) (X k) := Iff.rfl

/-- $\mathcal{R}$ and $\mathcal{S}$ form a complement partition of the $N$-agent phase space. -/
theorem isRegularAgentState_iff_not_isIsoRankState {N d : ℕ}
    (X V : Fin N → EuclideanSpace ℝ (Fin d)) :
    isRegularAgentState X V ↔ ¬ isIsoRankState X V := by
  simp only [isRegularAgentState_iff, isIsoRankState_iff]; push Not; rfl

/-- Literal iso-rank regular locus $\mathcal{S}_r$: $(X, V) \in \mathcal{S}$ and every iso-rank
triple $(i, j, k)$ satisfies $X_i \ne X_j$, $X_i \ne X_k$, $X_j \ne X_k$, and distinct radial
relative velocities $(V_i - V_k) \cdot \hat{n}_{ik} \ne (V_j - V_k) \cdot \hat{n}_{jk}$. -/
def isIsoRankRegularState {N d : ℕ} (X V : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  isIsoRankState X V ∧
    ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → dist (X i) (X k) = dist (X j) (X k) →
      X i ≠ X j ∧ X i ≠ X k ∧ X j ≠ X k ∧
        inner ℝ (V i - V k) ((dist (X i) (X k))⁻¹ • (X i - X k)) ≠
          inner ℝ (V j - V k) ((dist (X j) (X k))⁻¹ • (X j - X k))

/-- Defining equation for `isIsoRankRegularState`. -/
theorem isIsoRankRegularState_def {N d : ℕ} (X V : Fin N → EuclideanSpace ℝ (Fin d)) :
    isIsoRankRegularState X V = (isIsoRankState X V ∧
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → dist (X i) (X k) = dist (X j) (X k) →
        X i ≠ X j ∧ X i ≠ X k ∧ X j ≠ X k ∧
          inner ℝ (V i - V k) ((dist (X i) (X k))⁻¹ • (X i - X k)) ≠
            inner ℝ (V j - V k) ((dist (X j) (X k))⁻¹ • (X j - X k))) := rfl

theorem isIsoRankRegularState_iff {N d : ℕ} (X V : Fin N → EuclideanSpace ℝ (Fin d)) :
    isIsoRankRegularState X V ↔ isIsoRankState X V ∧
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → dist (X i) (X k) = dist (X j) (X k) →
        X i ≠ X j ∧ X i ≠ X k ∧ X j ≠ X k ∧
          inner ℝ (V i - V k) ((dist (X i) (X k))⁻¹ • (X i - X k)) ≠
            inner ℝ (V j - V k) ((dist (X j) (X k))⁻¹ • (X j - X k)) := Iff.rfl

/-- All-dimension extended iso-rank regular locus $\mathcal{S}_r^*$: $(X, V) \in \mathcal{S}$ and
every iso-rank triple $(i, j, k)$ satisfies $X_i \ne X_k$, $X_j \ne X_k$, and
$(V_i - V_k) \cdot \hat{n}_{ik} \ne (V_j - V_k) \cdot \hat{n}_{jk}$, allowing transverse
two-agent crossings $X_i = X_j \ne X_k$ with $V_i \ne V_j$ when $d = 1$. -/
def isIsoRankRegularStateExt {N d : ℕ} (X V : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  isIsoRankState X V ∧
    ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → dist (X i) (X k) = dist (X j) (X k) →
      X i ≠ X k ∧ X j ≠ X k ∧
        inner ℝ (V i - V k) ((dist (X i) (X k))⁻¹ • (X i - X k)) ≠
          inner ℝ (V j - V k) ((dist (X j) (X k))⁻¹ • (X j - X k))

/-- Defining equation for `isIsoRankRegularStateExt`. -/
theorem isIsoRankRegularStateExt_def {N d : ℕ} (X V : Fin N → EuclideanSpace ℝ (Fin d)) :
    isIsoRankRegularStateExt X V = (isIsoRankState X V ∧
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → dist (X i) (X k) = dist (X j) (X k) →
        X i ≠ X k ∧ X j ≠ X k ∧
          inner ℝ (V i - V k) ((dist (X i) (X k))⁻¹ • (X i - X k)) ≠
            inner ℝ (V j - V k) ((dist (X j) (X k))⁻¹ • (X j - X k))) := rfl

theorem isIsoRankRegularStateExt_iff {N d : ℕ} (X V : Fin N → EuclideanSpace ℝ (Fin d)) :
    isIsoRankRegularStateExt X V ↔ isIsoRankState X V ∧
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → dist (X i) (X k) = dist (X j) (X k) →
        X i ≠ X k ∧ X j ≠ X k ∧
          inner ℝ (V i - V k) ((dist (X i) (X k))⁻¹ • (X i - X k)) ≠
            inner ℝ (V j - V k) ((dist (X j) (X k))⁻¹ • (X j - X k)) := Iff.rfl

/-- Every state in $\mathcal{S}_r$ belongs to the extended iso-rank regular set
$\mathcal{S}_r^*$. -/
theorem isIsoRankRegularStateExt_of_isIsoRankRegularState {N d : ℕ}
    {X V : Fin N → EuclideanSpace ℝ (Fin d)} (h : isIsoRankRegularState X V) :
    isIsoRankRegularStateExt X V :=
  ⟨h.1, fun i j k hij hik hjk hd ↦ (h.2 i j k hij hik hjk hd).2⟩

/-- Exact relation between $\mathcal{S}_r$ and $\mathcal{S}_r^*$: $\mathcal{S}_r$ consists
precisely of the states in $\mathcal{S}_r^*$ where no iso-rank pair $(i, j)$ collides. -/
theorem isIsoRankRegularState_iff_ext_and_pairwise_ne {N d : ℕ}
    (X V : Fin N → EuclideanSpace ℝ (Fin d)) :
    isIsoRankRegularState X V ↔ isIsoRankRegularStateExt X V ∧
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → dist (X i) (X k) = dist (X j) (X k) →
        X i ≠ X j :=
  ⟨fun h ↦ ⟨isIsoRankRegularStateExt_of_isIsoRankRegularState h,
    fun i j k hij hik hjk hd ↦ (h.2 i j k hij hik hjk hd).1⟩,
   fun ⟨hext, hne⟩ ↦ ⟨hext.1, fun i j k hij hik hjk hd ↦
    ⟨hne i j k hij hik hjk hd, hext.2 i j k hij hik hjk hd⟩⟩⟩

/-- On pairwise-distinct spatial configurations (`Function.Injective X`), $\mathcal{S}_r$ and
$\mathcal{S}_r^*$ coincide identically. -/
theorem isIsoRankRegularState_iff_ext_of_injective {N d : ℕ}
    {X V : Fin N → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) :
    isIsoRankRegularState X V ↔ isIsoRankRegularStateExt X V := by
  rw [isIsoRankRegularState_iff_ext_and_pairwise_ne]
  exact and_iff_left (fun _ _ _ hij _ _ _ ↦ hX.ne hij)

end PhaseSpacePartition

end Papers.arxiv_2110_08099
