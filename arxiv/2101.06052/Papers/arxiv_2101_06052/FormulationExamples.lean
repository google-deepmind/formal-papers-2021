module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Mammarella, Victor Mirasierra,
   Matthias Lorenzen, Teodoro Alamo, Fabrizio Dabbene, "Chance constrained sets approximation: A
   probabilistic scaling approach -- EXTENDED VERSION", arXiv:2101.06052 (v2),
   https://arxiv.org/abs/2101.06052. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_06052.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Problem Formulation Examples, Nonconvexity, and Motivating Reductions

Analytical and structural results for joint versus individual chance constraints, the planar
unit-circle tangent-halfspace closed-form chance-constrained set, nonconvexity of the
three-dimensional uncertain linear inequality system, chance-constrained optimization
inner-approximation soundness, and exact reductions of stochastic model predictive control and
probabilistic set-membership estimation to `chanceConstrainedSet`, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2101_06052.exists_individualChanceSet_not_subset_chanceConstrainedSet`: strict
  separation between intersected individual chance constraints and the joint `ε`-CCS.
- `Papers.arxiv_2101_06052.circleTangent_robustSet_eq_unitBall`,
  `Papers.arxiv_2101_06052.circleTangent_violationProb_eq`,
  `Papers.arxiv_2101_06052.circleTangent_chanceConstrainedSet_eq`,
  `Papers.arxiv_2101_06052.circleTangent_robustSet_ssubset_chanceConstrainedSet`: uniform
  angular measure `TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)`, unit-disk robust set,
  analytical `1 / cos (π ε)` radius of the `ε`-CCS for `0 < ε < 1 / 2`, and strict expansion
  beyond the robust disk.
- `Papers.arxiv_2101_06052.illustrativeMatrix`, `Papers.arxiv_2101_06052.illustrativeRHS`,
  `Papers.arxiv_2101_06052.exists_nonconvex_illustrative_chanceConstrainedSet`: the `4 × 3`
  uncertain system and discrete probability-law nonconvexity witness for its joint
  chance-constrained set.
- `Papers.arxiv_2101_06052.cco_sInf_le_of_inner_approx`: optimal-value upper bound of inner
  approximations for chance-constrained optimization.
- `Papers.arxiv_2101_06052.smpcStackVec`, `Papers.arxiv_2101_06052.smpcConstraintMatrix`,
  `Papers.arxiv_2101_06052.smpcChanceSet`,
  `Papers.arxiv_2101_06052.mem_smpcChanceSet_iff_mem_chanceConstrainedSet`: stacked SMPC
  parameterization and exact equivalence with `chanceConstrainedSet`.
- `Papers.arxiv_2101_06052.deterministicFPS`, `Papers.arxiv_2101_06052.probabilisticFPS`,
  `Papers.arxiv_2101_06052.deterministicFPS_univ_eq_robustSet`,
  `Papers.arxiv_2101_06052.probabilisticFPS_eq_chanceConstrainedSet`: deterministic and
  probabilistic feasible parameter sets and their two-row reductions.

## Source correspondence

Anchored to `Prob_scaling_Automatica.tex` (`arXiv:2101.06052v2`):
Section 2 (`268-532`), specifically Remark 1 (`268-283`, ``), Example 1 and
Figure 1 (`286-324`, ``), Example 2 and Figure 2 (`331-372`,
``, `\eqref{Fg_ex}`, ``), Subsection 2.1 (`374-387`, `\eqref{CCO}`),
Subsection 2.2 (`389-484`, `\eqref{SMPC-Xe}`), Subsection 2.3 (`485-522`, `\eqref{equ:FPS}`),
and Subsection 2.4 (`523-532`, ``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06052

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Joint vs. Individual Chance Constraints -/

/-- Satisfying every individual chance constraint at risk level `1 / 2` does not imply
membership in the joint chance-constrained set at level `1 / 2`: there exist a probability
measure on `Bool`, measurable constraint maps `F` and `g`, and `θ ∈ ℝ²` lying in every
`individualChanceSet` while violating the joint constraint with probability `1`. -/
theorem exists_individualChanceSet_not_subset_chanceConstrainedSet :
    ∃ P : Measure Bool, IsProbabilityMeasure P ∧
      ∃ (F : Bool → Fin 2 → Fin 2 → ℝ) (g : Bool → Fin 2 → ℝ) (θ : Fin 2 → ℝ),
        (∀ ℓ j, Measurable fun w ↦ F w ℓ j) ∧ (∀ ℓ, Measurable fun w ↦ g w ℓ) ∧
        (∀ ℓ : Fin 2, θ ∈ individualChanceSet P Set.univ F g ℓ (1 / 2)) ∧
        θ ∉ chanceConstrainedSet P Set.univ F g (1 / 2) := by
  let P : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
  have hP : IsProbabilityMeasure P := by
    rw [isProbabilityMeasure_iff]; simp [P, ENNReal.inv_two_add_inv_two]
  let F : Bool → Fin 2 → Fin 2 → ℝ :=
    fun b ↦ if b then ![![0, 0], ![0, 1]] else ![![1, 0], ![0, 0]]
  let g : Bool → Fin 2 → ℝ := fun _ _ ↦ 0
  let θ : Fin 2 → ℝ := ![1, 1]
  refine ⟨P, hP, F, g, θ, fun _ _ ↦ measurable_of_countable _, fun _ ↦ measurable_const, ?_, ?_⟩
  · rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;> rw [mem_individualChanceSet_iff]
    · have hev : {w : Bool | dotProduct (F w 0) θ ≤ g w 0} = {true} := by
        ext w; cases w <;> simp [F, g, θ]
      rw [hev]; refine ⟨trivial, ?_⟩; simp [P, Measure.real, smul_apply, add_apply]; norm_num
    · have hev : {w : Bool | dotProduct (F w 1) θ ≤ g w 1} = {false} := by
        ext w; cases w <;> simp [F, g, θ]
      rw [hev]; refine ⟨trivial, ?_⟩; simp [P, Measure.real, smul_apply, add_apply]; norm_num
  · rw [mem_chanceConstrainedSet_iff, violationProb_def]
    have hev : {w : Bool | ¬ ∀ ℓ : Fin 2, dotProduct (F w ℓ) θ ≤ g w ℓ} = Set.univ := by
      ext w; cases w <;> simp only [mem_ofPred_eq, mem_univ, iff_true, not_forall, not_le]
      · exact ⟨0, by simp [F, g, θ]⟩
      · exact ⟨1, by simp [F, g, θ]⟩
    rw [hev, probReal_univ]; norm_num

/-! ### Planar Unit-Circle Tangent-Halfspace Closed Form -/

private lemma uniformMeasure_zero_two_pi_real_apply (s : Set ℝ) :
    (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).real s =
      volume.real (s ∩ Set.Ico 0 (2 * Real.pi)) / (2 * Real.pi) := by
  have h1 : s ∩ Set.Ioc 0 (2 * Real.pi) ⊆ (s ∩ Set.Ico 0 (2 * Real.pi)) ∪ {2 * Real.pi} := by
    rintro w ⟨hw, hw0, hw2⟩
    rcases eq_or_lt_of_le hw2 with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨hw, hw0.le, hlt⟩
  have h2 : s ∩ Set.Ico 0 (2 * Real.pi) ⊆ (s ∩ Set.Ioc 0 (2 * Real.pi)) ∪ {0} := by
    rintro w ⟨hw, hw0, hw2⟩
    rcases eq_or_lt_of_le hw0 with rfl | hgt
    · exact Or.inr rfl
    · exact Or.inl ⟨hw, hgt, hw2.le⟩
  have hvol_eq : volume (s ∩ Set.Ioc 0 (2 * Real.pi)) = volume (s ∩ Set.Ico 0 (2 * Real.pi)) :=
    le_antisymm ((measure_mono h1).trans ((measure_union_le _ _).trans_eq (by simp)))
      ((measure_mono h2).trans ((measure_union_le _ _).trans_eq (by simp)))
  rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, sub_zero, hvol_eq,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    ← Measure.real, div_eq_inv_mul]

/-- Unit-circle outward normal row map `w ↦ [cos w, sin w]` for `cos w · θ₀ + sin w · θ₁ ≤ 1`. -/
noncomputable def circleTangentF (w : ℝ) : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![Real.cos w, Real.sin w]
/-- Definitional expansion of `circleTangentF`. -/
theorem circleTangentF_def (w : ℝ) : circleTangentF w = fun _ ↦ ![Real.cos w, Real.sin w] := by
  rfl
/-- First coordinate of `circleTangentF`. -/
@[simp, grind =] theorem circleTangentF_apply_zero (w : ℝ) (ℓ : Fin 1) :
    circleTangentF w ℓ 0 = Real.cos w := by rfl
/-- Second coordinate of `circleTangentF`. -/
@[simp, grind =] theorem circleTangentF_apply_one (w : ℝ) (ℓ : Fin 1) :
    circleTangentF w ℓ 1 = Real.sin w := by rfl

/-- Unit constant right-hand side `w ↦ 1` for the planar tangent-halfspace system. -/
def circleTangentG (_w : ℝ) : Fin 1 → ℝ := fun _ ↦ 1
/-- Definitional expansion of `circleTangentG`. -/
theorem circleTangentG_def (w : ℝ) : circleTangentG w = fun _ ↦ 1 := by rfl
/-- Coordinate evaluation of `circleTangentG`. -/
@[simp, grind =] theorem circleTangentG_apply (w : ℝ) (ℓ : Fin 1) : circleTangentG w ℓ = 1 := by
  rfl

private lemma norm_toLp_two_fin2 (θ : Fin 2 → ℝ) : ‖WithLp.toLp 2 θ‖ = √(θ 0 ^ 2 + θ 1 ^ 2) := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal), Fin.sum_univ_two]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]

private lemma norm_toLp_two_fin2_sq (θ : Fin 2 → ℝ) : ‖WithLp.toLp 2 θ‖ ^ 2 = θ 0 ^ 2 + θ 1 ^ 2 :=
  norm_toLp_two_fin2 θ ▸ Real.sq_sqrt (by positivity)

private lemma circleTangent_dotProduct_le_norm (w : ℝ) (θ : Fin 2 → ℝ) :
    dotProduct (circleTangentF w 0) θ ≤ ‖WithLp.toLp 2 θ‖ := by
  have hsq : (Real.cos w * θ 0 + Real.sin w * θ 1) ^ 2 ≤ ‖WithLp.toLp 2 θ‖ ^ 2 := by
    rw [norm_toLp_two_fin2_sq]
    nlinarith [Real.cos_sq_add_sin_sq w, sq_nonneg (Real.cos w * θ 1 - Real.sin w * θ 0)]
  have hdot : dotProduct (circleTangentF w 0) θ = Real.cos w * θ 0 + Real.sin w * θ 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  exact hdot ▸ le_of_sq_le_sq hsq (norm_nonneg _)

private lemma exists_polar_angle_mem_Ico (θ : Fin 2 → ℝ) (hR : 0 < ‖WithLp.toLp 2 θ‖) :
    ∃ φ ∈ Set.Ico 0 (2 * Real.pi),
      θ 0 = ‖WithLp.toLp 2 θ‖ * Real.cos φ ∧ θ 1 = ‖WithLp.toLp 2 θ‖ * Real.sin φ := by
  set R := ‖WithLp.toLp 2 θ‖; let c := θ 0 / R; let s := θ 1 / R
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    rw [div_pow, div_pow, ← add_div, ← norm_toLp_two_fin2_sq θ, div_self (pow_ne_zero 2 hR.ne')]
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s, sq_nonneg (c + 1)]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
  have hsin : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, ⟨Real.arccos_nonneg c,
      (Real.arccos_le_pi c).trans_lt (by linarith [Real.pi_pos])⟩, ?_, ?_⟩
    · rw [Real.cos_arccos hc1 hc2]; dsimp only [c]; field_simp [hR.ne']
    · rw [hsin, abs_of_nonneg hs]; dsimp only [s]; field_simp [hR.ne']
  · push Not at hs
    have hpos : 0 < Real.arccos c := Real.arccos_pos.mpr (by nlinarith [sq_pos_of_neg hs])
    refine ⟨2 * Real.pi - Real.arccos c,
      ⟨by linarith [Real.arccos_le_pi c, Real.pi_pos], by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_two_pi_sub, Real.cos_arccos hc1 hc2]; dsimp only [c]; field_simp [hR.ne']
    · rw [Real.sin_two_pi_sub, hsin, abs_of_neg hs, neg_neg]; dsimp only [s]; field_simp [hR.ne']

/-- Over `[0, 2π)`, the intersection of all tangent-halfspace scenario sets equals the closed
Euclidean unit disk `lpUnitBall 2 2`. -/
theorem circleTangent_iInter_Ico_eq_unitBall :
    {θ : Fin 2 → ℝ | ∀ w ∈ Set.Ico 0 (2 * Real.pi),
      θ ∈ scenarioSet Set.univ circleTangentF circleTangentG w} = lpUnitBall 2 2 := by
  ext θ; simp only [mem_ofPred_eq, mem_scenarioSet_iff, mem_univ, true_and, Unique.forall_iff,
    Fin.default_eq_zero, circleTangentG_apply, mem_lpUnitBall_iff]
  refine ⟨fun h ↦ ?_, fun h w _ ↦ (circleTangent_dotProduct_le_norm w θ).trans h⟩
  by_contra hlt; push Not at hlt
  obtain ⟨φ, hφ_mem, hθ0, hθ1⟩ := exists_polar_angle_mem_Ico θ (zero_lt_one.trans hlt)
  have hval : dotProduct (circleTangentF φ 0) θ = ‖WithLp.toLp 2 θ‖ := by
    simp only [dotProduct, Fin.sum_univ_two, circleTangentF_apply_zero,
      circleTangentF_apply_one, hθ0, hθ1]
    linear_combination ‖WithLp.toLp 2 θ‖ * Real.cos_sq_add_sin_sq φ
  linarith [h φ hφ_mem]

/-- The worst-case robust feasible set for the planar unit-circle tangent-halfspace system
equals the closed Euclidean unit disk `lpUnitBall 2 2`. -/
theorem circleTangent_robustSet_eq_unitBall :
    robustSet Set.univ circleTangentF circleTangentG = lpUnitBall 2 2 := by
  ext θ; rw [← circleTangent_iInter_Ico_eq_unitBall]
  simp only [mem_robustSet_iff, mem_univ, true_and, Unique.forall_iff, Fin.default_eq_zero,
    circleTangentG_apply, mem_ofPred_eq, mem_scenarioSet_iff]
  refine ⟨fun h w _ ↦ h w, fun h ↦ ?_⟩
  have hnorm : ‖WithLp.toLp 2 θ‖ ≤ 1 := by
    rw [← mem_lpUnitBall_iff, ← circleTangent_iInter_Ico_eq_unitBall]
    simpa [Unique.forall_iff] using h
  exact fun w ↦ (circleTangent_dotProduct_le_norm w θ).trans hnorm

private lemma cos_gt_iff_abs_lt {u α : ℝ} (hu1 : -Real.pi ≤ u) (hu2 : u ≤ Real.pi)
    (hα0 : 0 < α) (hα1 : α < Real.pi / 2) : Real.cos α < Real.cos u ↔ -α < u ∧ u < α :=
  Real.cos_abs u ▸ (Real.strictAntiOn_cos.lt_iff_gt ⟨hα0.le, by linarith [Real.pi_pos]⟩
    ⟨abs_nonneg u, abs_le.mpr ⟨hu1, hu2⟩⟩).trans abs_lt

private lemma cos_gt_on_period {u α : ℝ} (hu1 : -2 * Real.pi < u) (hu2 : u < 2 * Real.pi)
    (hα0 : 0 < α) (hα1 : α < Real.pi / 2) :
    Real.cos α < Real.cos u ↔
      u < -2 * Real.pi + α ∨ (-α < u ∧ u < α) ∨ 2 * Real.pi - α < u := by
  by_cases hlo : u < -Real.pi
  · rw [← Real.cos_add_two_pi u, cos_gt_iff_abs_lt (by linarith) (by linarith) hα0 hα1]
    exact ⟨fun ⟨_, h⟩ ↦ Or.inl (by linarith),
      fun h ↦ by rcases h with h | ⟨h, _⟩ | h <;> exact ⟨by linarith, by linarith⟩⟩
  · by_cases hhi : Real.pi < u
    · rw [← Real.cos_sub_two_pi u, cos_gt_iff_abs_lt (by linarith) (by linarith) hα0 hα1]
      exact ⟨fun ⟨h, _⟩ ↦ Or.inr (Or.inr (by linarith)),
        fun h ↦ by rcases h with h | ⟨_, h⟩ | h <;> exact ⟨by linarith, by linarith⟩⟩
    · rw [cos_gt_iff_abs_lt (by linarith) (by linarith) hα0 hα1]
      exact ⟨fun h ↦ Or.inr (Or.inl h),
        fun h ↦ by rcases h with h | h | h <;> exact ⟨by linarith, by linarith⟩⟩

private lemma cos_sub_gt_measure_eq_two_mul {φ α : ℝ} (hφ : φ ∈ Set.Ico 0 (2 * Real.pi))
    (hα0 : 0 < α) (hα1 : α < Real.pi / 2) :
    volume.real ({w : ℝ | Real.cos α < Real.cos (w - φ)} ∩ Set.Ico 0 (2 * Real.pi)) = 2 * α := by
  rcases hφ with ⟨hφ0, hφ2pi⟩
  have hper : ∀ {w : ℝ}, 0 ≤ w → w < 2 * Real.pi → (Real.cos α < Real.cos (w - φ) ↔
      w - φ < -2 * Real.pi + α ∨ (-α < w - φ ∧ w - φ < α) ∨ 2 * Real.pi - α < w - φ) :=
    fun _ _ ↦ cos_gt_on_period (by linarith) (by linarith) hα0 hα1
  by_cases h1 : φ < α
  · have heq : {w : ℝ | Real.cos α < Real.cos (w - φ)} ∩ Set.Ico 0 (2 * Real.pi) =
        Set.Ico 0 (φ + α) ∪ Set.Ioo (φ + 2 * Real.pi - α) (2 * Real.pi) := by
      ext w; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_union, mem_Ioo]
      refine ⟨fun ⟨hc, hw0, hw2⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases (hper hw0 hw2).mp hc with h | ⟨_, h⟩ | h <;>
          [linarith; exact Or.inl ⟨hw0, by linarith⟩; exact Or.inr ⟨by linarith, hw2⟩]
      · rcases h with ⟨hw0, hwa⟩ | ⟨hwa, hw2⟩
        · exact ⟨(hper hw0 (by linarith)).mpr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)),
            hw0, by linarith⟩
        · exact ⟨(hper (by linarith) hw2).mpr (Or.inr (Or.inr (by linarith))), by linarith, hw2⟩
    have hdisj : Disjoint (Set.Ico 0 (φ + α)) (Set.Ioo (φ + 2 * Real.pi - α) (2 * Real.pi)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    rw [heq, measureReal_union hdisj measurableSet_Ioo (by simp [Real.volume_Ico])
      (by simp [Real.volume_Ioo]), Real.volume_real_Ico_of_le (by linarith),
      Real.volume_real_Ioo_of_le (by linarith)]; ring
  · by_cases h2 : φ ≤ 2 * Real.pi - α
    · have heq : {w : ℝ | Real.cos α < Real.cos (w - φ)} ∩ Set.Ico 0 (2 * Real.pi) =
          Set.Ioo (φ - α) (φ + α) := by
        ext w; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_Ioo]
        refine ⟨fun ⟨hc, hw0, hw2⟩ ↦ ?_, fun ⟨hw1, hw2⟩ ↦ ⟨(hper (by linarith) (by linarith)).mpr
          (Or.inr (Or.inl ⟨by linarith, by linarith⟩)), by linarith, by linarith⟩⟩
        rcases (hper hw0 hw2).mp hc with h | _ | h <;> exact ⟨by linarith, by linarith⟩
      rw [heq, Real.volume_real_Ioo_of_le (by linarith)]; ring
    · have heq : {w : ℝ | Real.cos α < Real.cos (w - φ)} ∩ Set.Ico 0 (2 * Real.pi) =
          Set.Ico 0 (φ - 2 * Real.pi + α) ∪ Set.Ioo (φ - α) (2 * Real.pi) := by
        ext w; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_union, mem_Ioo]
        refine ⟨fun ⟨hc, hw0, hw2⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases (hper hw0 hw2).mp hc with h | ⟨h, _⟩ | h <;>
            [exact Or.inl ⟨hw0, by linarith⟩; exact Or.inr ⟨by linarith, hw2⟩; linarith]
        · rcases h with ⟨hw0, hwa⟩ | ⟨hwa, hw2⟩
          · exact ⟨(hper hw0 (by linarith)).mpr (Or.inl (by linarith)), hw0, by linarith⟩
          · exact ⟨(hper (by linarith) hw2).mpr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)),
              by linarith, hw2⟩
      have hdisj : Disjoint (Set.Ico 0 (φ - 2 * Real.pi + α)) (Set.Ioo (φ - α) (2 * Real.pi)) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
      rw [heq, measureReal_union hdisj measurableSet_Ioo (by simp [Real.volume_Ico])
        (by simp [Real.volume_Ioo]), Real.volume_real_Ico_of_le (by linarith),
        Real.volume_real_Ioo_of_le (by linarith)]; ring

/-- Exact closed-form violation probability for the planar unit-circle tangent-halfspace system:
`0` inside the closed unit disk and `arccos (1 / ‖θ‖₂) / π` outside the closed unit disk. -/
theorem circleTangent_violationProb_eq (θ : Fin 2 → ℝ) :
    violationProb (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) circleTangentF
        circleTangentG θ =
      if ‖WithLp.toLp 2 θ‖ ≤ 1 then 0 else Real.arccos (1 / ‖WithLp.toLp 2 θ‖) / Real.pi := by
  set R := ‖WithLp.toLp 2 θ‖
  split_ifs with hR
  · rw [violationProb_def]
    have hemp : {w | ¬ ∀ ℓ, dotProduct (circleTangentF w ℓ) θ ≤ circleTangentG w ℓ} = ∅ := by
      ext w; simp only [mem_ofPred_eq, Unique.forall_iff, Fin.default_eq_zero,
        circleTangentG_apply, not_le, mem_empty_iff_false, iff_false, not_lt]
      exact (circleTangent_dotProduct_le_norm w θ).trans hR
    rw [hemp, measureReal_empty]
  · push Not at hR
    have hR_pos : 0 < R := zero_lt_one.trans hR
    obtain ⟨φ, hφ_mem, hθ0, hθ1⟩ := exists_polar_angle_mem_Ico θ hR_pos
    set α := Real.arccos (1 / R)
    have hinv_pos : 0 < 1 / R := one_div_pos.mpr hR_pos
    have hinv_lt : 1 / R < 1 := (div_lt_one hR_pos).mpr hR
    rw [violationProb_eq_exists_lt, uniformMeasure_zero_two_pi_real_apply]
    have hev : {w : ℝ | ∃ ℓ : Fin 1, circleTangentG w ℓ < dotProduct (circleTangentF w ℓ) θ} =
        {w : ℝ | Real.cos α < Real.cos (w - φ)} := by
      ext w; simp only [mem_ofPred_eq, Unique.exists_iff, circleTangentG_apply, dotProduct,
        Fin.sum_univ_two, circleTangentF_apply_zero, circleTangentF_apply_one, hθ0, hθ1]
      rw [show Real.cos w * (R * Real.cos φ) + Real.sin w * (R * Real.sin φ) =
          R * Real.cos (w - φ) by rw [Real.cos_sub]; ring,
        Real.cos_arccos (by linarith) hinv_lt.le, div_lt_iff₀ hR_pos, mul_comm]
    rw [hev, cos_sub_gt_measure_eq_two_mul (α := α) hφ_mem (Real.arccos_pos.mpr hinv_lt)
      (Real.arccos_lt_pi_div_two.mpr hinv_pos)]; field_simp [Real.pi_ne_zero]

/-- For `0 < ε < 1 / 2`, the planar unit-circle chance-constrained set equals the closed
Euclidean disk of radius `1 / cos (π ε)`. -/
theorem circleTangent_chanceConstrainedSet_eq {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    chanceConstrainedSet (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) Set.univ
        circleTangentF circleTangentG ε =
      {θ : Fin 2 → ℝ | ‖WithLp.toLp 2 θ‖ ≤ 1 / Real.cos (Real.pi * ε)} := by
  have hpiε_pos : 0 < Real.pi * ε := mul_pos Real.pi_pos hε₀
  have hcos_pos : 0 < Real.cos (Real.pi * ε) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  ext θ; rw [mem_chanceConstrainedSet_iff, circleTangent_violationProb_eq]
  simp only [mem_univ, true_and, mem_ofPred_eq]
  set R := ‖WithLp.toLp 2 θ‖
  split_ifs with hR
  · exact ⟨fun _ ↦ hR.trans ((one_le_div hcos_pos).mpr (Real.cos_le_one _)), fun _ ↦ hε₀.le⟩
  · push Not at hR
    have hR_pos : 0 < R := zero_lt_one.trans hR
    rw [div_le_iff₀ Real.pi_pos, mul_comm ε Real.pi, ← Real.strictAntiOn_cos.le_iff_ge
      ⟨hpiε_pos.le, by nlinarith [Real.pi_pos]⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,
      Real.cos_arccos (by linarith [one_div_pos.mpr hR_pos]) ((div_lt_one hR_pos).mpr hR).le,
      le_div_iff₀ hR_pos, mul_comm, ← le_div_iff₀ hcos_pos]

/-- For `0 < ε < 1 / 2`, the planar unit-circle chance-constrained set is an exact positive
radial scaling of the robust unit disk by `1 / cos (π ε)`. -/
theorem circleTangent_chanceConstrainedSet_eq_scalableSAS {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) :
    chanceConstrainedSet (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) Set.univ
        circleTangentF circleTangentG ε =
      scalableSAS 0 (robustSet Set.univ circleTangentF circleTangentG)
        (Real.toNNReal (1 / Real.cos (Real.pi * ε))) := by
  have hcos_pos : 0 < Real.cos (Real.pi * ε) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  set r : ℝ := 1 / Real.cos (Real.pi * ε)
  have hr_pos : 0 < r := one_div_pos.mpr hcos_pos
  rw [circleTangent_chanceConstrainedSet_eq hε₀ hε₁, circleTangent_robustSet_eq_unitBall]
  ext θ; rw [mem_ofPred_eq, mem_scalableSAS_iff]
  simp only [mem_lpUnitBall_iff, zero_add, Real.coe_toNNReal r hr_pos.le]
  refine ⟨fun hθ ↦ ⟨r⁻¹ • θ, ?_, smul_inv_smul₀ hr_pos.ne' θ⟩, ?_⟩
  · have hnorm : ‖WithLp.toLp 2 (r⁻¹ • θ)‖ = r⁻¹ * ‖WithLp.toLp 2 θ‖ := by
      change ‖r⁻¹ • WithLp.toLp 2 θ‖ = _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    rwa [hnorm, inv_mul_le_iff₀ hr_pos, mul_one]
  · rintro ⟨s, hs, rfl⟩
    have hnorm : ‖WithLp.toLp 2 (r • s)‖ = r * ‖WithLp.toLp 2 s‖ := by
      change ‖r • WithLp.toLp 2 s‖ = _; rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
    exact hnorm ▸ (mul_le_mul_of_nonneg_left hs hr_pos.le).trans_eq (mul_one r)

/-- For every `0 < ε < 1 / 2`, the planar unit-circle `ε`-CCS strictly contains the robust disk
(and in particular for `ε = 0.15`). -/
theorem circleTangent_robustSet_ssubset_chanceConstrainedSet {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) :
    robustSet Set.univ circleTangentF circleTangentG ⊂
      chanceConstrainedSet (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) Set.univ
        circleTangentF circleTangentG ε := by
  refine ssubset_iff_subset_not_subset.mpr ⟨robustSet_subset_chanceConstrainedSet
    (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) Set.univ circleTangentF circleTangentG
    hε₀.le, ?_⟩
  rw [circleTangent_robustSet_eq_unitBall, circleTangent_chanceConstrainedSet_eq hε₀ hε₁]
  have hcos_pos : 0 < Real.cos (Real.pi * ε) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_lt_one : Real.cos (Real.pi * ε) < 1 := Real.cos_zero ▸
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [Real.pi_pos])
      (mul_pos Real.pi_pos hε₀)
  have hrad_gt : 1 < 1 / Real.cos (Real.pi * ε) := (one_lt_div hcos_pos).mpr hcos_lt_one
  let θ₀ : Fin 2 → ℝ := ![1 / Real.cos (Real.pi * ε), 0]
  have hnorm_θ₀ : ‖WithLp.toLp 2 θ₀‖ = 1 / Real.cos (Real.pi * ε) := by
    rw [norm_toLp_two_fin2]
    simp only [θ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq (one_div_nonneg.mpr hcos_pos.le)
  exact fun hsub ↦ by linarith [mem_lpUnitBall_iff.mp (hsub (show θ₀ ∈ _ by simp [hnorm_θ₀]))]

/-! ### Three-Dimensional Uncertain System and Nonconvexity of the Chance-Constrained Set -/

/-- The `4 × 3` uncertain constraint matrix with rows `w₁`, `w₂`, `2 w₁ - w₂`, and elementwise
`w₁²` for `w = (w₁, w₂) ∈ ℝ³ × ℝ³`. -/
def illustrativeMatrix (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 4 → Fin 3 → ℝ :=
  ![w.1, w.2, (2 : ℝ) • w.1 - w.2, fun j ↦ (w.1 j) ^ 2]
/-- Definitional expansion of `illustrativeMatrix`. -/
theorem illustrativeMatrix_def (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    illustrativeMatrix w = ![w.1, w.2, (2 : ℝ) • w.1 - w.2, fun j ↦ (w.1 j) ^ 2] := by rfl
/-- Row `0` of `illustrativeMatrix` equals `w.1`. -/
@[simp, grind =] theorem illustrativeMatrix_zero (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    illustrativeMatrix w 0 = w.1 := by rfl
/-- Row `1` of `illustrativeMatrix` equals `w.2`. -/
@[simp, grind =] theorem illustrativeMatrix_one (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    illustrativeMatrix w 1 = w.2 := by rfl
/-- Row `2` of `illustrativeMatrix` equals `2 • w.1 - w.2`. -/
@[simp, grind =] theorem illustrativeMatrix_two (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    illustrativeMatrix w 2 = (2 : ℝ) • w.1 - w.2 := by rfl
/-- Row `3` of `illustrativeMatrix` equals the elementwise square `fun j ↦ (w.1 j) ^ 2`. -/
@[simp, grind =] theorem illustrativeMatrix_three (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    illustrativeMatrix w 3 = fun j ↦ (w.1 j) ^ 2 := by rfl

/-- Constant all-ones right-hand side `1₄` for the `4 × 3` uncertain inequality system. -/
def illustrativeRHS (_w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 4 → ℝ := fun _ ↦ 1
/-- Definitional expansion of `illustrativeRHS`. -/
theorem illustrativeRHS_def (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    illustrativeRHS w = fun _ ↦ 1 := by rfl
/-- Coordinate evaluation of `illustrativeRHS`. -/
@[simp, grind =] theorem illustrativeRHS_apply (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (ℓ : Fin 4) :
    illustrativeRHS w ℓ = 1 := by rfl
/-- Entrywise measurability of `illustrativeMatrix`. -/
theorem measurable_illustrativeMatrix (ℓ : Fin 4) (j : Fin 3) :
    Measurable fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ illustrativeMatrix w ℓ j := by
  have h1 : Measurable fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w.1 j :=
    (measurable_pi_apply j).comp measurable_fst
  have h2 : Measurable fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w.2 j :=
    (measurable_pi_apply j).comp measurable_snd
  fin_cases ℓ <;> [exact h1; exact h2; exact (h1.const_smul (2 : ℝ)).sub h2; exact h1.pow_const 2]
/-- Entrywise measurability of `illustrativeRHS`. -/
theorem measurable_illustrativeRHS (ℓ : Fin 4) :
    Measurable fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ illustrativeRHS w ℓ := measurable_const

private lemma smul_dirac_ne_top {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (c : ℝ) (w : α) (S : Set α) : (ENNReal.ofReal c • Measure.dirac w) S ≠ ∞ := by
  simp only [smul_apply, Measure.dirac_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : w ∈ S <;> simp [h])

private lemma smul_dirac_real_apply {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {c : ℝ} (hc : 0 ≤ c) (w : α) (S : Set α) [Decidable (w ∈ S)] :
    (ENNReal.ofReal c • Measure.dirac w).real S = if w ∈ S then c else 0 := by
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hc, Measure.dirac_real_apply]
  by_cases hw : w ∈ S <;> simp [hw]

/-- For every risk level `ε ∈ (0, 1)`, there exists a probability measure (realized explicitly
by a three-point Dirac law) on `ℝ³ × ℝ³` under which
`chanceConstrainedSet P Set.univ illustrativeMatrix illustrativeRHS ε` is nonconvex. (The
paper's Figure 2 illustrates nonconvexity empirically via Monte Carlo gridding under a
Gaussian-by-Uniform product law.) -/
theorem exists_nonconvex_illustrative_chanceConstrainedSet_of_Ioo {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) :
    ∃ P : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)), IsProbabilityMeasure P ∧
      ¬ Convex ℝ (chanceConstrainedSet P Set.univ illustrativeMatrix illustrativeRHS ε) := by
  classical
  let p : ℝ := min ε (1 / 2)
  have hp_pos : 0 < p := lt_min hε₀ (by norm_num)
  have hp_le_eps : p ≤ ε := min_le_left _ _
  have hq_nonneg : 0 ≤ 1 - 2 * p := by linarith [min_le_right ε (1 / 2)]
  have h2p_gt_eps : ε < 2 * p := by
    rcases le_or_gt ε (1 / 2) with h | h <;>
      [linarith [min_eq_left h]; linarith [min_eq_right h.le]]
  let wa : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![2, 0, 0], ![0, 0, 0])
  let wb : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![0, 2, 0], ![0, 0, 0])
  let wc : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![0, 0, 0], ![0, 0, 0])
  let ma := ENNReal.ofReal p • Measure.dirac wa; let mb := ENNReal.ofReal p • Measure.dirac wb
  let mc := ENNReal.ofReal (1 - 2 * p) • Measure.dirac wc
  let P : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := ma + mb + mc
  have hP : IsProbabilityMeasure P := by
    rw [isProbabilityMeasure_iff]; dsimp only [P, ma, mb, mc]
    simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add hp_pos.le hp_pos.le, ← ENNReal.ofReal_add (by positivity) hq_nonneg]
    ring_nf; exact ENNReal.ofReal_one
  have hP_eval : ∀ S : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)), P.real S =
      (if wa ∈ S then p else 0) + (if wb ∈ S then p else 0) + (if wc ∈ S then 1 - 2 * p else 0) :=
    fun S ↦ by
      have h12 : (ma + mb) S ≠ ∞ := (add_apply ma mb S).symm ▸
        ENNReal.add_ne_top.mpr ⟨smul_dirac_ne_top p wa S, smul_dirac_ne_top p wb S⟩
      rw [Measure.real, show P S = (ma + mb) S + mc S from rfl,
        ENNReal.toReal_add h12 (smul_dirac_ne_top _ wc S), add_apply,
        ENNReal.toReal_add (smul_dirac_ne_top p wa S) (smul_dirac_ne_top p wb S)]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (smul_dirac_real_apply hp_pos.le wa S) (smul_dirac_real_apply hp_pos.le wb S))
        (smul_dirac_real_apply hq_nonneg wc S)
  refine ⟨P, hP, fun hconv ↦ ?_⟩
  let Viol : (Fin 3 → ℝ) → Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    fun θ ↦ {w | ∃ ℓ : Fin 4, illustrativeRHS w ℓ < dotProduct (illustrativeMatrix w ℓ) θ}
  have hwc : ∀ θ, wc ∉ Viol θ := fun θ ⟨ℓ, hℓ⟩ ↦ by
    fin_cases ℓ <;> simp [wc, dotProduct, Fin.sum_univ_three] at hℓ <;> norm_num at hℓ
  let θa : Fin 3 → ℝ := ![1, 0, 0]; let θb : Fin 3 → ℝ := ![0, 1, 0]
  have hθa : θa ∈ chanceConstrainedSet P Set.univ illustrativeMatrix illustrativeRHS ε := by
    rw [mem_chanceConstrainedSet_iff_exists_lt, show {w | _} = Viol θa from rfl, hP_eval]
    have ha : wa ∈ Viol θa := ⟨3, by simp [wa, θa, dotProduct, Fin.sum_univ_three]⟩
    have hb : wb ∉ Viol θa := fun ⟨ℓ, hℓ⟩ ↦ by
      fin_cases ℓ <;> simp [wb, θa, dotProduct, Fin.sum_univ_three] at hℓ <;> norm_num at hℓ
    simp only [ha, ↓reduceIte, hb, hwc θa, add_zero]; exact ⟨trivial, hp_le_eps⟩
  have hθb : θb ∈ chanceConstrainedSet P Set.univ illustrativeMatrix illustrativeRHS ε := by
    rw [mem_chanceConstrainedSet_iff_exists_lt, show {w | _} = Viol θb from rfl, hP_eval]
    have ha : wa ∉ Viol θb := fun ⟨ℓ, hℓ⟩ ↦ by
      fin_cases ℓ <;> simp [wa, θb, dotProduct, Fin.sum_univ_three] at hℓ <;> norm_num at hℓ
    have hb : wb ∈ Viol θb := ⟨3, by simp [wb, θb, dotProduct, Fin.sum_univ_three]⟩
    simp only [ha, ↓reduceIte, hb, hwc θb, zero_add, add_zero]; exact ⟨trivial, hp_le_eps⟩
  let θm : Fin 3 → ℝ := (1 / 2 : ℝ) • θa + (1 / 2 : ℝ) • θb
  have hmid := (mem_chanceConstrainedSet_iff_exists_lt.mp (hconv hθa hθb
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))).2
  rw [show {w | _} = Viol θm from rfl, hP_eval] at hmid
  have hma : wa ∈ Viol θm :=
    ⟨3, by simp [wa, θm, θa, θb, dotProduct, Fin.sum_univ_three]; norm_num⟩
  have hmb : wb ∈ Viol θm :=
    ⟨3, by simp [wb, θm, θa, θb, dotProduct, Fin.sum_univ_three]; norm_num⟩
  simp only [hma, ↓reduceIte, hmb, hwc θm, add_zero] at hmid; linarith

/-- Specialization of `exists_nonconvex_illustrative_chanceConstrainedSet_of_Ioo` at `ε = 1 / 3`
exhibiting a discrete probability measure on `ℝ³ × ℝ³` for which the chance-constrained set of
`(illustrativeMatrix, illustrativeRHS)` is nonconvex. -/
theorem exists_nonconvex_illustrative_chanceConstrainedSet :
    ∃ P : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)), IsProbabilityMeasure P ∧
      ¬ Convex ℝ (chanceConstrainedSet P Set.univ illustrativeMatrix illustrativeRHS (1 / 3)) :=
  exists_nonconvex_illustrative_chanceConstrainedSet_of_Ioo (by norm_num) (by norm_num)

/-! ### Chance-Constrained Optimization and Inner-Approximation Soundness -/

/-- Every point of an inner approximation `S ⊆ chanceConstrainedSet P Θ F g ε` lies in `Θ` and
satisfies `violationProb P F g θ ≤ ε`. -/
theorem violationProb_le_of_mem_inner_approx {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (ε : ℝ) {S : Set (Fin nθ → ℝ)} (hsub : S ⊆ chanceConstrainedSet P Θ F g ε)
    {θ : Fin nθ → ℝ} (hθ : θ ∈ S) : θ ∈ Θ ∧ violationProb P F g θ ≤ ε :=
  mem_chanceConstrainedSet_iff.mp (hsub hθ)

/-- Minimizing a cost `J` over a nonempty inner approximation `S ⊆ chanceConstrainedSet P Θ F g ε`
upper-bounds the optimal value of the chance-constrained optimization problem. -/
theorem cco_sInf_le_of_inner_approx {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (ε : ℝ) (J : (Fin nθ → ℝ) → ℝ) {S : Set (Fin nθ → ℝ)}
    (hsub : S ⊆ chanceConstrainedSet P Θ F g ε) (hS : S.Nonempty)
    (hbdd : BddBelow (J '' chanceConstrainedSet P Θ F g ε)) :
    sInf (J '' chanceConstrainedSet P Θ F g ε) ≤ sInf (J '' S) :=
  csInf_le_csInf hbdd (hS.image J) (Set.image_mono hsub)

/-! ### Stochastic Model Predictive Control Reduction -/

/-- Stacked state-input decision vector `[x_k; v_k] ∈ ℝ^{n_x + n_u T}`. -/
def smpcStackVec {nx nu T : ℕ} (xk : Fin nx → ℝ) (vk : Fin (nu * T) → ℝ) :
    Fin (nx + nu * T) → ℝ := Fin.append xk vk
/-- Definitional expansion of `smpcStackVec`. -/
theorem smpcStackVec_def {nx nu T : ℕ} (xk : Fin nx → ℝ) (vk : Fin (nu * T) → ℝ) :
    smpcStackVec xk vk = Fin.append xk vk := by rfl
/-- Evaluation of `smpcStackVec` on the state block `Fin nx`. -/
@[simp, grind =] theorem smpcStackVec_left {nx nu T : ℕ} (xk : Fin nx → ℝ)
    (vk : Fin (nu * T) → ℝ) (i : Fin nx) :
    smpcStackVec xk vk (Fin.castAdd (nu * T) i) = xk i := by exact Fin.append_left xk vk i
/-- Evaluation of `smpcStackVec` on the stacked control-perturbation block `Fin (nu * T)`. -/
@[simp, grind =] theorem smpcStackVec_right {nx nu T : ℕ} (xk : Fin nx → ℝ)
    (vk : Fin (nu * T) → ℝ) (j : Fin (nu * T)) :
    smpcStackVec xk vk (Fin.natAdd nx j) = vk j := by exact Fin.append_right xk vk j

/-- Stacked row matrix `w ↦ ℓ ↦ [f_ℓ^x(w); f_ℓ^v(w)]` for the SMPC joint chance constraint. -/
def smpcConstraintMatrix {𝒲 : Type*} {nx nu T nℓ : ℕ} (fx : 𝒲 → Fin nℓ → Fin nx → ℝ)
    (fv : 𝒲 → Fin nℓ → Fin (nu * T) → ℝ) (w : 𝒲) (ℓ : Fin nℓ) : Fin (nx + nu * T) → ℝ :=
  Fin.append (fx w ℓ) (fv w ℓ)
/-- Definitional expansion of `smpcConstraintMatrix`. -/
theorem smpcConstraintMatrix_def {𝒲 : Type*} {nx nu T nℓ : ℕ} (fx : 𝒲 → Fin nℓ → Fin nx → ℝ)
    (fv : 𝒲 → Fin nℓ → Fin (nu * T) → ℝ) (w : 𝒲) (ℓ : Fin nℓ) :
    smpcConstraintMatrix fx fv w ℓ = Fin.append (fx w ℓ) (fv w ℓ) := by rfl
/-- Evaluation of `smpcConstraintMatrix` on the state block `Fin nx`. -/
@[simp, grind =] theorem smpcConstraintMatrix_left {𝒲 : Type*} {nx nu T nℓ : ℕ}
    (fx : 𝒲 → Fin nℓ → Fin nx → ℝ) (fv : 𝒲 → Fin nℓ → Fin (nu * T) → ℝ) (w : 𝒲) (ℓ : Fin nℓ)
    (i : Fin nx) : smpcConstraintMatrix fx fv w ℓ (Fin.castAdd (nu * T) i) = fx w ℓ i := by
  exact Fin.append_left (fx w ℓ) (fv w ℓ) i
/-- Evaluation of `smpcConstraintMatrix` on the control block `Fin (nu * T)`. -/
@[simp, grind =] theorem smpcConstraintMatrix_right {𝒲 : Type*} {nx nu T nℓ : ℕ}
    (fx : 𝒲 → Fin nℓ → Fin nx → ℝ) (fv : 𝒲 → Fin nℓ → Fin (nu * T) → ℝ) (w : 𝒲) (ℓ : Fin nℓ)
    (j : Fin (nu * T)) : smpcConstraintMatrix fx fv w ℓ (Fin.natAdd nx j) = fv w ℓ j := by
  exact Fin.append_right (fx w ℓ) (fv w ℓ) j

/-- Unit all-ones right-hand side `(w, ℓ) ↦ 1` for the stochastic MPC joint chance set. -/
def smpcRHS {𝒲 : Type*} {nℓ : ℕ} (_w : 𝒲) (_ℓ : Fin nℓ) : ℝ := 1
/-- Definitional expansion of `smpcRHS`. -/
theorem smpcRHS_def {𝒲 : Type*} {nℓ : ℕ} : smpcRHS (𝒲 := 𝒲) (nℓ := nℓ) = fun _ _ ↦ 1 := by rfl
/-- Coordinate evaluation of `smpcRHS`. -/
@[simp, grind =] theorem smpcRHS_apply {𝒲 : Type*} {nℓ : ℕ} (w : 𝒲) (ℓ : Fin nℓ) :
    smpcRHS (nℓ := nℓ) w ℓ = 1 := by rfl

/-- Stochastic MPC joint chance-constrained set in stacked coordinates `θ = [x_k; v_k]`. -/
def smpcChanceSet {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nx nu T nℓ : ℕ}
    (fx : 𝒲 → Fin nℓ → Fin nx → ℝ) (fv : 𝒲 → Fin nℓ → Fin (nu * T) → ℝ) (ε : ℝ) :
    Set (Fin (nx + nu * T) → ℝ) :=
  {θ : Fin (nx + nu * T) → ℝ | ∃ (xk : Fin nx → ℝ) (vk : Fin (nu * T) → ℝ),
    smpcStackVec xk vk = θ ∧
    1 - ε ≤ P.real {w : 𝒲 | ∀ ℓ : Fin nℓ, dotProduct (fx w ℓ) xk + dotProduct (fv w ℓ) vk ≤ 1}}
/-- Definitional expansion of `smpcChanceSet`. -/
theorem smpcChanceSet_def {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nx nu T nℓ : ℕ}
    (fx : 𝒲 → Fin nℓ → Fin nx → ℝ) (fv : 𝒲 → Fin nℓ → Fin (nu * T) → ℝ) (ε : ℝ) :
    smpcChanceSet P fx fv ε = {θ | ∃ (xk : Fin nx → ℝ) (vk : Fin (nu * T) → ℝ),
      smpcStackVec xk vk = θ ∧
      1 - ε ≤ P.real {w | ∀ ℓ, dotProduct (fx w ℓ) xk + dotProduct (fv w ℓ) vk ≤ 1}} := by rfl

private lemma dotProduct_smpcConstraintMatrix {𝒲 : Type*} {nx nu T nℓ : ℕ}
    (fx : 𝒲 → Fin nℓ → Fin nx → ℝ) (fv : 𝒲 → Fin nℓ → Fin (nu * T) → ℝ) (w : 𝒲) (ℓ : Fin nℓ)
    (xk : Fin nx → ℝ) (vk : Fin (nu * T) → ℝ) :
    dotProduct (smpcConstraintMatrix fx fv w ℓ) (smpcStackVec xk vk) =
      dotProduct (fx w ℓ) xk + dotProduct (fv w ℓ) vk := by
  simp only [dotProduct, Fin.sum_univ_add, smpcConstraintMatrix_left, smpcStackVec_left,
    smpcConstraintMatrix_right, smpcStackVec_right]

private lemma smpcStackVec_split {nx nu T : ℕ} (θ : Fin (nx + nu * T) → ℝ) :
    smpcStackVec (fun i ↦ θ (Fin.castAdd (nu * T) i)) (fun j ↦ θ (Fin.natAdd nx j)) = θ :=
  funext fun k ↦ Fin.addCases (fun i ↦ smpcStackVec_left _ _ i)
    (fun j ↦ smpcStackVec_right _ _ j) k

private lemma measurable_smpcConstraintMatrix {𝒲 : Type*} [MeasurableSpace 𝒲] {nx nu T nℓ : ℕ}
    {fx : 𝒲 → Fin nℓ → Fin nx → ℝ} (hfx : ∀ ℓ i, Measurable fun w ↦ fx w ℓ i)
    {fv : 𝒲 → Fin nℓ → Fin (nu * T) → ℝ} (hfv : ∀ ℓ j, Measurable fun w ↦ fv w ℓ j)
    (ℓ : Fin nℓ) (k : Fin (nx + nu * T)) : Measurable fun w ↦ smpcConstraintMatrix fx fv w ℓ k :=
  Fin.addCases (fun i ↦ by simpa only [smpcConstraintMatrix_left] using hfx ℓ i)
    (fun j ↦ by simpa only [smpcConstraintMatrix_right] using hfv ℓ j) k

/-- Membership characterization equating `smpcChanceSet` with `chanceConstrainedSet`. -/
theorem mem_smpcChanceSet_iff_mem_chanceConstrainedSet {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nx nu T nℓ : ℕ}
    {fx : 𝒲 → Fin nℓ → Fin nx → ℝ} (hfx : ∀ ℓ i, Measurable fun w ↦ fx w ℓ i)
    {fv : 𝒲 → Fin nℓ → Fin (nu * T) → ℝ} (hfv : ∀ ℓ j, Measurable fun w ↦ fv w ℓ j)
    (ε : ℝ) (θ : Fin (nx + nu * T) → ℝ) :
    θ ∈ smpcChanceSet P fx fv ε ↔
      θ ∈ chanceConstrainedSet P Set.univ (smpcConstraintMatrix fx fv) smpcRHS ε := by
  have hg : ∀ ℓ : Fin nℓ, Measurable fun w : 𝒲 ↦ smpcRHS w ℓ :=
    fun _ ↦ by simpa only [smpcRHS_apply] using measurable_const
  rw [mem_chanceConstrainedSet_iff_joint P (measurable_smpcConstraintMatrix hfx hfv) hg]
  simp only [smpcChanceSet_def, mem_ofPred_eq, mem_univ, true_and, smpcRHS_apply]
  refine ⟨fun ⟨xk, vk, hθ, hp⟩ ↦ hθ ▸ by simpa only [dotProduct_smpcConstraintMatrix] using hp,
    fun hprob ↦ ⟨fun i ↦ θ (Fin.castAdd (nu * T) i), fun j ↦ θ (Fin.natAdd nx j),
      smpcStackVec_split θ, ?_⟩⟩
  have hdot : ∀ w ℓ, dotProduct (fx w ℓ) (fun i ↦ θ (Fin.castAdd (nu * T) i)) +
      dotProduct (fv w ℓ) (fun j ↦ θ (Fin.natAdd nx j)) =
      dotProduct (smpcConstraintMatrix fx fv w ℓ) θ := fun w ℓ ↦ by
    conv_rhs => rw [← smpcStackVec_split θ]
    exact (dotProduct_smpcConstraintMatrix fx fv w ℓ _ _).symm
  simpa only [hdot] using hprob

/-- Set-level identity equating `smpcChanceSet` with `chanceConstrainedSet`. -/
theorem smpcChanceSet_eq_chanceConstrainedSet {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    [IsProbabilityMeasure P] {nx nu T nℓ : ℕ}
    {fx : 𝒲 → Fin nℓ → Fin nx → ℝ} (hfx : ∀ ℓ i, Measurable fun w ↦ fx w ℓ i)
    {fv : 𝒲 → Fin nℓ → Fin (nu * T) → ℝ} (hfv : ∀ ℓ j, Measurable fun w ↦ fv w ℓ j) (ε : ℝ) :
    smpcChanceSet P fx fv ε =
      chanceConstrainedSet P Set.univ (smpcConstraintMatrix fx fv) smpcRHS ε :=
  Set.ext (mem_smpcChanceSet_iff_mem_chanceConstrainedSet P hfx hfv ε)

/-! ### Probabilistic Set-Membership Estimation Reduction -/

/-- Deterministic feasible parameter set `{θ ∈ Θ : ∀ (x, y) ∈ Wset, |y - θᵀ φ(x)| ≤ ρ}`. -/
def deterministicFPS {nx nθ : ℕ} (Θ : Set (Fin nθ → ℝ)) (φ : (Fin nx → ℝ) → Fin nθ → ℝ)
    (ρ : ℝ) (Wset : Set ((Fin nx → ℝ) × ℝ)) : Set (Fin nθ → ℝ) :=
  {θ ∈ Θ | ∀ w ∈ Wset, |w.2 - dotProduct θ (φ w.1)| ≤ ρ}
/-- Definitional expansion of `deterministicFPS`. -/
theorem deterministicFPS_def {nx nθ : ℕ} (Θ : Set (Fin nθ → ℝ)) (φ : (Fin nx → ℝ) → Fin nθ → ℝ)
    (ρ : ℝ) (Wset : Set ((Fin nx → ℝ) × ℝ)) :
    deterministicFPS Θ φ ρ Wset = {θ ∈ Θ | ∀ w ∈ Wset, |w.2 - dotProduct θ (φ w.1)| ≤ ρ} := by rfl
/-- Membership characterization for `deterministicFPS`. -/
@[simp, grind =] theorem mem_deterministicFPS_iff {nx nθ : ℕ} {Θ : Set (Fin nθ → ℝ)}
    {φ : (Fin nx → ℝ) → Fin nθ → ℝ} {ρ : ℝ} {Wset : Set ((Fin nx → ℝ) × ℝ)} {θ : Fin nθ → ℝ} :
    θ ∈ deterministicFPS Θ φ ρ Wset ↔
      θ ∈ Θ ∧ ∀ w ∈ Wset, |w.2 - dotProduct θ (φ w.1)| ≤ ρ := by rfl

/-- Probabilistic feasible parameter set `{θ ∈ Θ : 1 - ε ≤ P{|y - θᵀ φ(x)| ≤ ρ}}`. -/
def probabilisticFPS {nx nθ : ℕ} (P : Measure ((Fin nx → ℝ) × ℝ)) (Θ : Set (Fin nθ → ℝ))
    (φ : (Fin nx → ℝ) → Fin nθ → ℝ) (ρ ε : ℝ) : Set (Fin nθ → ℝ) :=
  {θ ∈ Θ | 1 - ε ≤ P.real {w : (Fin nx → ℝ) × ℝ | |w.2 - dotProduct θ (φ w.1)| ≤ ρ}}
/-- Definitional expansion of `probabilisticFPS`. -/
theorem probabilisticFPS_def {nx nθ : ℕ} (P : Measure ((Fin nx → ℝ) × ℝ)) (Θ : Set (Fin nθ → ℝ))
    (φ : (Fin nx → ℝ) → Fin nθ → ℝ) (ρ ε : ℝ) : probabilisticFPS P Θ φ ρ ε =
      {θ ∈ Θ | 1 - ε ≤ P.real {w | |w.2 - dotProduct θ (φ w.1)| ≤ ρ}} := by rfl
/-- Membership characterization for `probabilisticFPS`. -/
@[simp, grind =] theorem mem_probabilisticFPS_iff {nx nθ : ℕ} {P : Measure ((Fin nx → ℝ) × ℝ)}
    {Θ : Set (Fin nθ → ℝ)} {φ : (Fin nx → ℝ) → Fin nθ → ℝ} {ρ ε : ℝ} {θ : Fin nθ → ℝ} :
    θ ∈ probabilisticFPS P Θ φ ρ ε ↔
      θ ∈ Θ ∧ 1 - ε ≤ P.real {w | |w.2 - dotProduct θ (φ w.1)| ≤ ρ} := by rfl

/-- Two-row uncertain constraint matrix `w ↦ [φ(x)ᵀ; -φ(x)ᵀ]` for set-membership estimation. -/
def fpsMatrix {nx nθ : ℕ} (φ : (Fin nx → ℝ) → Fin nθ → ℝ) (w : (Fin nx → ℝ) × ℝ) :
    Fin 2 → Fin nθ → ℝ := ![φ w.1, -φ w.1]
/-- Definitional expansion of `fpsMatrix`. -/
theorem fpsMatrix_def {nx nθ : ℕ} (φ : (Fin nx → ℝ) → Fin nθ → ℝ) (w : (Fin nx → ℝ) × ℝ) :
    fpsMatrix φ w = ![φ w.1, -φ w.1] := by rfl
/-- First row of `fpsMatrix` equals `φ w.1`. -/
@[simp, grind =] theorem fpsMatrix_zero {nx nθ : ℕ} (φ : (Fin nx → ℝ) → Fin nθ → ℝ)
    (w : (Fin nx → ℝ) × ℝ) : fpsMatrix φ w 0 = φ w.1 := by rfl
/-- Second row of `fpsMatrix` equals `-φ w.1`. -/
@[simp, grind =] theorem fpsMatrix_one {nx nθ : ℕ} (φ : (Fin nx → ℝ) → Fin nθ → ℝ)
    (w : (Fin nx → ℝ) × ℝ) : fpsMatrix φ w 1 = -φ w.1 := by rfl

/-- Two-row right-hand side `w ↦ [ρ + y, ρ - y]` for set-membership estimation. -/
def fpsRHS {nx : ℕ} (ρ : ℝ) (w : (Fin nx → ℝ) × ℝ) : Fin 2 → ℝ := ![ρ + w.2, ρ - w.2]
/-- Definitional expansion of `fpsRHS`. -/
theorem fpsRHS_def {nx : ℕ} (ρ : ℝ) (w : (Fin nx → ℝ) × ℝ) :
    fpsRHS ρ w = ![ρ + w.2, ρ - w.2] := by rfl
/-- First entry of `fpsRHS` equals `ρ + w.2`. -/
@[simp, grind =] theorem fpsRHS_zero {nx : ℕ} (ρ : ℝ) (w : (Fin nx → ℝ) × ℝ) :
    fpsRHS ρ w 0 = ρ + w.2 := by rfl
/-- Second entry of `fpsRHS` equals `ρ - w.2`. -/
@[simp, grind =] theorem fpsRHS_one {nx : ℕ} (ρ : ℝ) (w : (Fin nx → ℝ) × ℝ) :
    fpsRHS ρ w 1 = ρ - w.2 := by rfl

private lemma abs_sub_le_iff_fpsLinear {nx nθ : ℕ} (φ : (Fin nx → ℝ) → Fin nθ → ℝ) (ρ : ℝ)
    (w : (Fin nx → ℝ) × ℝ) (θ : Fin nθ → ℝ) :
    |w.2 - dotProduct θ (φ w.1)| ≤ ρ ↔
      ∀ ℓ : Fin 2, dotProduct (fpsMatrix φ w ℓ) θ ≤ fpsRHS ρ w ℓ := by
  rw [abs_le, Fin.forall_fin_two]
  simp only [fpsMatrix_zero, fpsMatrix_one, fpsRHS_zero, fpsRHS_one, neg_dotProduct,
    dotProduct_comm (φ w.1) θ]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For each measurement pair `w = (x, y)`, `{θ ∈ Θ : |y - θᵀ φ(x)| ≤ ρ}` equals
`scenarioSet Θ (fpsMatrix φ) (fpsRHS ρ) w`. -/
theorem fpsScenarioSet_eq_scenarioSet {nx nθ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (φ : (Fin nx → ℝ) → Fin nθ → ℝ) (ρ : ℝ) (w : (Fin nx → ℝ) × ℝ) :
    {θ ∈ Θ | |w.2 - dotProduct θ (φ w.1)| ≤ ρ} = scenarioSet Θ (fpsMatrix φ) (fpsRHS ρ) w := by
  ext θ; simp only [mem_ofPred_eq, mem_scenarioSet_iff, abs_sub_le_iff_fpsLinear]

/-- For an arbitrary `Wset ⊆ ℝ^{n_x} × ℝ`, `deterministicFPS Θ φ ρ Wset` equals the worst-case
`robustSet` indexed by the subtype `Wset`. -/
theorem deterministicFPS_eq_subtype_robustSet {nx nθ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (φ : (Fin nx → ℝ) → Fin nθ → ℝ) (ρ : ℝ) (Wset : Set ((Fin nx → ℝ) × ℝ)) :
    deterministicFPS Θ φ ρ Wset =
      robustSet Θ (fun w : Wset ↦ fpsMatrix φ w.1) (fun w : Wset ↦ fpsRHS ρ w.1) := by
  ext θ; simp only [mem_deterministicFPS_iff, mem_robustSet_iff, Subtype.forall,
    abs_sub_le_iff_fpsLinear]

/-- Over `Set.univ`, `deterministicFPS` equals `robustSet Θ (fpsMatrix φ) (fpsRHS ρ)`. -/
theorem deterministicFPS_univ_eq_robustSet {nx nθ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (φ : (Fin nx → ℝ) → Fin nθ → ℝ) (ρ : ℝ) :
    deterministicFPS Θ φ ρ Set.univ = robustSet Θ (fpsMatrix φ) (fpsRHS ρ) := by
  ext θ; simp only [mem_deterministicFPS_iff, mem_univ, forall_true_left, mem_robustSet_iff,
    abs_sub_le_iff_fpsLinear]

/-- Under a probability measure `P` and measurable regressor `φ`, `probabilisticFPS P Θ φ ρ ε`
coincides with `chanceConstrainedSet P Θ (fpsMatrix φ) (fpsRHS ρ) ε`. -/
theorem probabilisticFPS_eq_chanceConstrainedSet {nx nθ : ℕ} (P : Measure ((Fin nx → ℝ) × ℝ))
    [IsProbabilityMeasure P] (Θ : Set (Fin nθ → ℝ)) {φ : (Fin nx → ℝ) → Fin nθ → ℝ}
    (hφ : Measurable φ) (ρ ε : ℝ) :
    probabilisticFPS P Θ φ ρ ε = chanceConstrainedSet P Θ (fpsMatrix φ) (fpsRHS ρ) ε := by
  have hF (ℓ : Fin 2) (j : Fin nθ) : Measurable fun w : (Fin nx → ℝ) × ℝ ↦ fpsMatrix φ w ℓ j := by
    fin_cases ℓ <;> [exact (measurable_pi_apply j).comp (hφ.comp measurable_fst);
      exact ((measurable_pi_apply j).comp (hφ.comp measurable_fst)).neg]
  have hg (ℓ : Fin 2) : Measurable fun w : (Fin nx → ℝ) × ℝ ↦ fpsRHS ρ w ℓ := by
    fin_cases ℓ <;> [exact measurable_const.add measurable_snd;
      exact measurable_const.sub measurable_snd]
  ext θ; rw [mem_probabilisticFPS_iff, mem_chanceConstrainedSet_iff_joint P hF hg]
  simp only [abs_sub_le_iff_fpsLinear]

end Papers.arxiv_2101_06052
