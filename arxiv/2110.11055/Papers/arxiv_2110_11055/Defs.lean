module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Piotrowski, Renato L. G. Cavalcante,
   "The fixed point iteration of positive concave mappings converges geometrically if a fixed
   point exists: implications to wireless systems", arXiv:2110.11055 (v6),
   https://arxiv.org/abs/2110.11055, DOI: https://doi.org/10.1109/TSP.2022.3207291. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.OrthantMonotone
public import PaperLib.Optimization.MonotoneOperator.StandardInterference
public import PaperLib.Optimization.MonotoneOperator.ConditionalEigenvalue
public import PaperLib.Topology.MetricSpace.ThompsonCone
public import PaperLib.Geometry.Metric.HilbertMetric.Cone
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Preliminaries for Geometric Convergence of Positive Concave Mappings

Formalization of Section 2 and Appendix A of Piotrowski and Cavalcante
(`arXiv:2110.11055v6`, DOI `10.1109/TSP.2022.3207291`) under standard Lean axioms:

1. **Definite vector norms on `ι → ℝ`**: `IsVectorNorm`, `piNormSeminorm`, norm equivalence
   (`IsVectorNorm.exists_norm_equiv`), continuity (`IsVectorNorm.continuous`), and the induced
   metric space `vectorNormMetricSpace`.
2. **Normality constant and Lemmens–Nussbaum Lemma 2.5.1** (`Def nc`, `Fact L251`):
   `normalityConstant`, `one_le_normalityConstant`, `le_normalityConstant_mul`,
   `seminorm_sub_le_of_thompsonDist`, and `norm_sub_le_of_thompsonDist_bound`.
3. **Geometric and linear convergence** (`Def contr`, `eq.geom`, `eq.linear`):
   0-based definitions (`seq n` represents `x_{n+1}` for paper `n ≥ 1`) in both seminormed
   `ι → ℝ` and general metric spaces (`ConvergesGeometrically`, `ConvergesLinearly`,
   `ConvergesGeometricallyMetric`, `ConvergesLinearlyMetric`) together with the implication
   from linear to geometric convergence.
4. **Thompson metric space, log isometry, compactness, and contractions** (`Def tmetric`,
   `Rem isometric`/`isometric2`, `Cor isometric4`/`isometric3`, `Def conv1`/`conv2`,
   `Rem bfpt`, `Fact f1`, `Fact yates`): `thompsonMaxRatio`, `ThompsonPos`, `logIsometry`,
   compactness equivalences across `ThompsonPos`, `ι → ℝ`, and arbitrary definite vector norms,
   contraction predicates, Banach fixed-point convergence, and Yates's convergence theorem.
-/

public section

namespace PointedCone
export PaperLib.PointedCone (SamePart thompsonDist)
end PointedCone

open Filter Set Topology

namespace Papers.arxiv_2110_11055

/-! ### 1. Definite Vector Norms on `ι → ℝ` -/

section VectorNorms

/-- A real seminorm `norm : Seminorm ℝ (ι → ℝ)` is a (definite) vector norm if `norm x = 0`
implies `x = 0`. -/
def IsVectorNorm {ι : Type*} (norm : Seminorm ℝ (ι → ℝ)) : Prop :=
  ∀ x : ι → ℝ, norm x = 0 → x = 0

/-- Definitional expansion of `IsVectorNorm`. -/
theorem isVectorNorm_def {ι : Type*} (norm : Seminorm ℝ (ι → ℝ)) :
    IsVectorNorm norm = (∀ x : ι → ℝ, norm x = 0 → x = 0) := by rfl

/-- Characterization of `IsVectorNorm`. -/
@[simp, grind =]
theorem isVectorNorm_iff {ι : Type*} {norm : Seminorm ℝ (ι → ℝ)} :
    IsVectorNorm norm ↔ ∀ x : ι → ℝ, norm x = 0 → x = 0 := Iff.rfl

/-- Definiteness projection of `IsVectorNorm`. -/
theorem IsVectorNorm.eq_zero {ι : Type*} {norm : Seminorm ℝ (ι → ℝ)}
    (hn : IsVectorNorm norm) {x : ι → ℝ} (hx : norm x = 0) : x = 0 :=
  hn x hx

/-- Every nonzero vector has strictly positive norm under a definite vector norm. -/
theorem IsVectorNorm.pos_of_ne_zero {ι : Type*} {norm : Seminorm ℝ (ι → ℝ)}
    (hn : IsVectorNorm norm) {x : ι → ℝ} (hx : x ≠ 0) : 0 < norm x :=
  (apply_nonneg norm x).lt_of_ne' fun h0 ↦ hx (hn.eq_zero h0)

/-- The canonical supremum norm on `ι → ℝ` packaged as a `Seminorm ℝ (ι → ℝ)`. -/
noncomputable def piNormSeminorm (ι : Type*) [Fintype ι] : Seminorm ℝ (ι → ℝ) :=
  Seminorm.of (fun x : ι → ℝ ↦ ‖x‖) norm_add_le norm_smul

/-- Definitional expansion of `piNormSeminorm`. -/
theorem piNormSeminorm_def (ι : Type*) [Fintype ι] :
    (piNormSeminorm ι : (ι → ℝ) → ℝ) = fun x ↦ ‖x‖ := by
  rw [piNormSeminorm]; rfl

/-- Pointwise evaluation of `piNormSeminorm`. -/
@[simp, grind =]
theorem piNormSeminorm_apply (ι : Type*) [Fintype ι] (x : ι → ℝ) :
    piNormSeminorm ι x = ‖x‖ := by
  rw [piNormSeminorm]; rfl

/-- The supremum norm `piNormSeminorm ι` is a definite vector norm. -/
theorem isVectorNorm_piNormSeminorm (ι : Type*) [Fintype ι] :
    IsVectorNorm (piNormSeminorm ι) :=
  fun _ hx ↦ norm_eq_zero.mp hx

/-- Every definite vector norm on `ι → ℝ` (`[Fintype ι] [Nonempty ι]`) is equivalent to the
canonical `Pi` supremum norm. -/
theorem IsVectorNorm.exists_norm_equiv {ι : Type*} [Fintype ι] [Nonempty ι]
    {norm : Seminorm ℝ (ι → ℝ)} (hn : IsVectorNorm norm) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : ι → ℝ, c₁ * ‖x‖ ≤ norm x ∧ norm x ≤ c₂ * ‖x‖ := by
  classical
  have hsum_le : ∀ (s : Finset ι) (g : ι → (ι → ℝ)),
      norm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, norm (g i) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add norm _ _).trans (add_le_add_right ih _)
  let c₂ : ℝ := (∑ i : ι, norm (Pi.single i (1 : ℝ))) + 1
  have hc₂_pos : 0 < c₂ := by
    have hnn : 0 ≤ ∑ i : ι, norm (Pi.single i (1 : ℝ)) :=
      Finset.sum_nonneg fun i _ ↦ apply_nonneg norm _
    linarith
  have hupper : ∀ x : ι → ℝ, norm x ≤ c₂ * ‖x‖ := fun x ↦ by
    have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    have hle1 : norm x ≤ (∑ i : ι, norm (Pi.single i (1 : ℝ))) * ‖x‖ := by
      calc norm x = norm (∑ i : ι, x i • Pi.single i (1 : ℝ)) := by rw [← hx]
        _ ≤ ∑ i : ι, norm (x i • Pi.single i (1 : ℝ)) := hsum_le _ _
        _ = ∑ i : ι, ‖x i‖ * norm (Pi.single i (1 : ℝ)) :=
            Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul norm (x i) _
        _ ≤ ∑ i : ι, ‖x‖ * norm (Pi.single i (1 : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (apply_nonneg norm _)
        _ = (∑ i : ι, norm (Pi.single i (1 : ℝ))) * ‖x‖ := by
            rw [← Finset.mul_sum, mul_comm]
    exact hle1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
  have hS_compact : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcont : ContinuousOn norm (Metric.sphere (0 : ι → ℝ) 1) :=
    (Optimization.continuous_seminorm norm).continuousOn
  obtain ⟨u, huS, hu_min⟩ := hS_compact.exists_isMinOn hS_ne hcont
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using huS
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  have hc₁_pos : 0 < norm u := hn.pos_of_ne_zero hu_ne
  refine ⟨norm u, hc₁_pos, c₂, hc₂_pos, fun x ↦ ⟨?_, hupper x⟩⟩
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : ι → ℝ := (‖x‖⁻¹) • x
    have hyS : y ∈ Metric.sphere (0 : ι → ℝ) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, y, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hnx_pos.ne'
    have hmin_y : norm u ≤ norm y := hu_min hyS
    have hy_eq : norm y = ‖x‖⁻¹ * norm x := by
      dsimp [y]
      rw [map_smul_eq_mul, norm_inv, norm_norm]
    rw [hy_eq] at hmin_y
    have hmul := mul_le_mul_of_nonneg_left hmin_y hnx_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hnx_pos.ne', one_mul, mul_comm] at hmul

/-- Every real seminorm on `ι → ℝ` (`[Finite ι]`) is continuous in the product topology. -/
theorem IsVectorNorm.continuous {ι : Type*} [Finite ι] (norm : Seminorm ℝ (ι → ℝ)) :
    Continuous norm :=
  Optimization.continuous_seminorm norm

/-- The metric space on `ι → ℝ` induced by a definite vector norm `norm : Seminorm ℝ (ι → ℝ)`.
Defined as an uninstanced structure to avoid diamonds with `Pi.metricSpace`. -/
@[instance_reducible]
noncomputable def vectorNormMetricSpace {ι : Type*} {norm : Seminorm ℝ (ι → ℝ)}
    (hn : IsVectorNorm norm) : MetricSpace (ι → ℝ) where
  dist x y := norm (x - y)
  dist_self x := by simp
  dist_comm x y := by rw [← neg_sub, map_neg_eq_map]
  dist_triangle x y z := by
    have h : x - z = (x - y) + (y - z) := by abel
    rw [h]
    exact map_add_le_add norm _ _
  eq_of_dist_eq_zero h := sub_eq_zero.mp (hn.eq_zero h)

/-- Distance formula in `vectorNormMetricSpace`. -/
theorem vectorNormMetricSpace_dist {ι : Type*} {norm : Seminorm ℝ (ι → ℝ)}
    (hn : IsVectorNorm norm) (x y : ι → ℝ) :
    @dist (ι → ℝ) (vectorNormMetricSpace hn).toDist x y = norm (x - y) := by rfl

/-- On finite `ι`, any definite vector norm generates the same topology on `ι → ℝ` as the
canonical `Pi` topology. -/
theorem vectorNormMetricSpace_toTopologicalSpace_eq {ι : Type*} [Finite ι]
    {norm : Seminorm ℝ (ι → ℝ)} (hn : IsVectorNorm norm) :
    (vectorNormMetricSpace hn).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ι → ℝ)) := by
  classical
  have := Fintype.ofFinite ι
  by_cases hne : Nonempty ι
  · obtain ⟨c₁, hc₁, c₂, hc₂, heq⟩ := hn.exists_norm_equiv
    ext s
    rw [@Metric.isOpen_iff (ι → ℝ) (vectorNormMetricSpace hn).toPseudoMetricSpace,
      Metric.isOpen_iff]
    constructor
    · intro hs x hx
      obtain ⟨r, hr, hrsub⟩ := hs x hx
      refine ⟨r / c₂, div_pos hr hc₂, fun y hy ↦ hrsub ?_⟩
      change norm (y - x) < r
      have hy' : dist y x < r / c₂ := Metric.mem_ball.mp hy
      have hle : norm (y - x) ≤ c₂ * ‖y - x‖ := (heq (y - x)).2
      rw [← dist_eq_norm] at hle
      have hmul : c₂ * dist y x < r := (lt_div_iff₀' hc₂).mp hy'
      exact hle.trans_lt hmul
    · intro hs x hx
      obtain ⟨r, hr, hrsub⟩ := hs x hx
      refine ⟨c₁ * r, mul_pos hc₁ hr, fun y hy ↦ hrsub ?_⟩
      change dist y x < r
      have hy' : norm (y - x) < c₁ * r := hy
      have hle : c₁ * ‖y - x‖ ≤ norm (y - x) := (heq (y - x)).1
      rw [← dist_eq_norm] at hle
      exact lt_of_mul_lt_mul_left (hle.trans_lt hy') hc₁.le
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    ext s
    have hsub : ∀ x y : ι → ℝ, x = y := Subsingleton.elim
    rw [@Metric.isOpen_iff (ι → ℝ) (vectorNormMetricSpace hn).toPseudoMetricSpace,
      Metric.isOpen_iff]
    constructor
    · intro hs x hx
      obtain ⟨r, hr, hrsub⟩ := hs x hx
      refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
      rw [hsub y x]
      exact hrsub (by change norm (x - x) < r; simpa using hr)
    · intro hs x hx
      obtain ⟨r, hr, hrsub⟩ := hs x hx
      refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
      rw [hsub y x]
      exact hrsub (Metric.mem_ball_self hr)

/-- Compactness in `ι → ℝ` (`[Finite ι]`) with respect to any definite vector norm equals
compactness in the standard `Pi` topology. -/
theorem isCompact_vectorNorm_iff {ι : Type*} [Finite ι]
    {norm : Seminorm ℝ (ι → ℝ)} (hn : IsVectorNorm norm) {U : Set (ι → ℝ)} :
    @IsCompact (ι → ℝ) (vectorNormMetricSpace hn).toUniformSpace.toTopologicalSpace U ↔
      IsCompact U := by
  rw [vectorNormMetricSpace_toTopologicalSpace_eq hn]

end VectorNorms

/-! ### 2. Normality Constant and Lemmens–Nussbaum Lemma 2.5.1 -/

section NormalityConstant

/-- Normality constant of `OrthantMonotone.nonnegOrthant ι` with respect to `norm`
(`Def nc` in `p19.tex`, Appendix A). -/
noncomputable def normalityConstant {ι : Type*} (norm : Seminorm ℝ (ι → ℝ)) : ℝ :=
  sInf {q : ℝ | 0 ≤ q ∧
    ∀ x ∈ OrthantMonotone.nonnegOrthant ι, ∀ y ∈ OrthantMonotone.nonnegOrthant ι,
      x ≤ y → norm x ≤ q * norm y}

/-- Definitional expansion of `normalityConstant`. -/
theorem normalityConstant_def {ι : Type*} (norm : Seminorm ℝ (ι → ℝ)) :
    normalityConstant norm =
      sInf {q : ℝ | 0 ≤ q ∧
        ∀ x ∈ OrthantMonotone.nonnegOrthant ι, ∀ y ∈ OrthantMonotone.nonnegOrthant ι,
          x ≤ y → norm x ≤ q * norm y} := by rfl

private lemma normalityConstant_set_nonempty {ι : Type*} [Finite ι] [Nonempty ι]
    {norm : Seminorm ℝ (ι → ℝ)} (hn : IsVectorNorm norm) :
    {q : ℝ | 0 ≤ q ∧
      ∀ x ∈ OrthantMonotone.nonnegOrthant ι, ∀ y ∈ OrthantMonotone.nonnegOrthant ι,
        x ≤ y → norm x ≤ q * norm y}.Nonempty := by
  have := Fintype.ofFinite ι
  obtain ⟨c₁, hc₁, c₂, hc₂, heq⟩ := hn.exists_norm_equiv
  refine ⟨c₂ / c₁, div_nonneg hc₂.le hc₁.le, fun x hx y hy hxy ↦ ?_⟩
  have hpi : ‖x‖ ≤ ‖y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hx i)]
    exact (hxy i).trans ((Real.norm_of_nonneg (hy i)) ▸ norm_le_pi_norm y i)
  have h1 : norm x ≤ c₂ * ‖y‖ := (heq x).2.trans (mul_le_mul_of_nonneg_left hpi hc₂.le)
  have h2 : c₂ * ‖y‖ = (c₂ / c₁) * (c₁ * ‖y‖) := by
    field_simp [hc₁.ne']
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left (heq y).1 (div_nonneg hc₂.le hc₁.le))

/-- For any definite vector norm on `ι → ℝ` (`[Finite ι] [Nonempty ι]`), the normality
constant is at least `1`. -/
theorem one_le_normalityConstant {ι : Type*} [Finite ι] [Nonempty ι]
    {norm : Seminorm ℝ (ι → ℝ)} (hn : IsVectorNorm norm) :
    1 ≤ normalityConstant norm := by
  rw [normalityConstant_def]
  refine le_csInf (normalityConstant_set_nonempty hn) fun q hq ↦ ?_
  have h1_mem : (1 : ι → ℝ) ∈ OrthantMonotone.nonnegOrthant ι := fun _ ↦ zero_le_one
  have h1_ne : (1 : ι → ℝ) ≠ 0 := by
    intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have := congrFun h i₀
    simp at this
  have hpos : 0 < norm (1 : ι → ℝ) := hn.pos_of_ne_zero h1_ne
  have hle := hq.2 1 h1_mem 1 h1_mem le_rfl
  exact le_of_mul_le_mul_right (by simpa using hle) hpos

/-- Normality inequality `norm x ≤ normalityConstant norm * norm y` for `0 ≤ x ≤ y`. -/
theorem le_normalityConstant_mul {ι : Type*} [Finite ι] [Nonempty ι]
    {norm : Seminorm ℝ (ι → ℝ)} (hn : IsVectorNorm norm)
    {x y : ι → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant ι)
    (hy : y ∈ OrthantMonotone.nonnegOrthant ι) (hxy : x ≤ y) :
    norm x ≤ normalityConstant norm * norm y := by
  by_cases hy0 : norm y = 0
  · have hyeq : y = 0 := hn.eq_zero hy0
    have hxeq : x = 0 := funext fun i ↦ le_antisymm (by simpa [hyeq] using hxy i) (hx i)
    simp [hxeq, hy0]
  · have hy_pos : 0 < norm y := (apply_nonneg norm y).lt_of_ne' hy0
    have hdiv_le : norm x / norm y ≤ normalityConstant norm := by
      rw [normalityConstant_def]
      refine le_csInf (normalityConstant_set_nonempty hn) fun q hq ↦ ?_
      exact (div_le_iff₀ hy_pos).mpr (hq.2 x hx y hy hxy)
    exact (div_le_iff₀ hy_pos).mp hdiv_le

/-- Lemmens–Nussbaum Lemma 2.5.1 (`Fact L251` in `p19.tex`, Appendix A) for any definite vector
norm `norm : Seminorm ℝ (ι → ℝ)` on `Metric.PosOrthant ι`. -/
theorem seminorm_sub_le_of_thompsonDist {ι : Type*} [Finite ι] [Nonempty ι]
    {norm : Seminorm ℝ (ι → ℝ)} (hn : IsVectorNorm norm)
    {x y : ι → ℝ} (hx : x ∈ Metric.PosOrthant ι) (hy : y ∈ Metric.PosOrthant ι)
    {b : ℝ} (hxb : norm x ≤ b) (hyb : norm y ≤ b) :
    norm (x - y) ≤
      b * (1 + 2 * normalityConstant norm) * (Real.exp (Metric.thompsonDist x y) - 1) := by
  have hasym : ∀ (u v : ι → ℝ), u ∈ Metric.PosOrthant ι → v ∈ Metric.PosOrthant ι →
      norm (u - v) ≤ norm v * (1 + 2 * normalityConstant norm) *
        (Real.exp (Metric.thompsonDist u v) - 1) := by
    intro u v hu hv
    set r := Metric.thompsonDist u v
    have hr : 0 ≤ r := Metric.thompsonDist_nonneg hu hv
    have hexp_ge : 1 ≤ Real.exp r := Real.one_le_exp hr
    have hinv_le : Real.exp (-r) ≤ 1 := by
      rw [Real.exp_neg]
      exact inv_le_one_of_one_le₀ hexp_ge
    have hsand := (Metric.thompsonDist_le_iff_exp_mul hu hv hr).mp le_rfl
    have hlo_mem : u - Real.exp (-r) • v ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
      exact (hsand i).1
    have hhi_mem : (Real.exp r - Real.exp (-r)) • v ∈ OrthantMonotone.nonnegOrthant ι :=
      fun i ↦ mul_nonneg (by linarith) (hv i).le
    have hle_diff : u - Real.exp (-r) • v ≤ (Real.exp r - Real.exp (-r)) • v := fun i ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [(hsand i).2]
    have hnorm_lo : norm (u - Real.exp (-r) • v) ≤
        normalityConstant norm * (Real.exp r - Real.exp (-r)) * norm v := by
      have h1 := le_normalityConstant_mul hn hlo_mem hhi_mem hle_diff
      rw [map_smul_eq_mul, Real.norm_of_nonneg (by linarith), ← mul_assoc] at h1
      exact h1
    have hnorm_tri : norm (u - v) ≤
        norm (u - Real.exp (-r) • v) + (1 - Real.exp (-r)) * norm v := by
      have heq : u - v = (u - Real.exp (-r) • v) + (Real.exp (-r) - 1) • v := by
        rw [sub_smul, one_smul]
        abel
      rw [heq]
      calc norm ((u - Real.exp (-r) • v) + (Real.exp (-r) - 1) • v)
          ≤ norm (u - Real.exp (-r) • v) + norm ((Real.exp (-r) - 1) • v) :=
            map_add_le_add norm _ _
        _ = norm (u - Real.exp (-r) • v) + (1 - Real.exp (-r)) * norm v := by
            rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
    have h1_sub : 1 - Real.exp (-r) ≤ Real.exp r - 1 := by
      have hmul : Real.exp (-r) * Real.exp r = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith
    have hdiff_le : Real.exp r - Real.exp (-r) ≤ 2 * (Real.exp r - 1) := by linarith
    have hδ_nonneg : 0 ≤ normalityConstant norm :=
      le_trans zero_le_one (one_le_normalityConstant hn)
    have hδv : 0 ≤ normalityConstant norm * norm v := mul_nonneg hδ_nonneg (apply_nonneg norm v)
    have hterm1 : normalityConstant norm * (Real.exp r - Real.exp (-r)) * norm v ≤
        normalityConstant norm * (2 * (Real.exp r - 1)) * norm v := by
      have := mul_le_mul_of_nonneg_left hdiff_le hδv
      linarith
    have hterm2 : (1 - Real.exp (-r)) * norm v ≤ (Real.exp r - 1) * norm v :=
      mul_le_mul_of_nonneg_right h1_sub (apply_nonneg norm v)
    linarith
  have h_y := hasym x y hx hy
  have h_x := hasym y x hy hx
  rw [show norm (y - x) = norm (x - y) by rw [← neg_sub, map_neg_eq_map],
    Metric.thompsonDist_comm y x] at h_x
  have hr : 0 ≤ Metric.thompsonDist x y := Metric.thompsonDist_nonneg hx hy
  have hδ_nonneg : 0 ≤ normalityConstant norm :=
    le_trans zero_le_one (one_le_normalityConstant hn)
  have hcoeff : 0 ≤ (1 + 2 * normalityConstant norm) * (Real.exp (Metric.thompsonDist x y) - 1) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (Real.one_le_exp hr))
  have h1 : norm (x - y) ≤
      b * ((1 + 2 * normalityConstant norm) * (Real.exp (Metric.thompsonDist x y) - 1)) := by
    have havg : norm (x - y) ≤ ((norm x + norm y) / 2) *
        ((1 + 2 * normalityConstant norm) * (Real.exp (Metric.thompsonDist x y) - 1)) := by
      linarith [h_x, h_y]
    exact havg.trans (mul_le_mul_of_nonneg_right (by linarith [hxb, hyb]) hcoeff)
  linarith

/-- Lemmens–Nussbaum Lemma 2.5.1 (`Fact L251` in `p19.tex`, Appendix A) for an arbitrary closed
normal cone `K` in a real normed space `V`, wrapping `PointedCone.norm_sub_le_of_thompsonDist`.
-/
theorem norm_sub_le_of_thompsonDist_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : PointedCone ℝ V} (hK_closed : IsClosed (K : Set V)) {δ : ℝ} (hδ : 0 < δ)
    (hδ_norm : ∀ u ∈ K, ∀ v ∈ K, ‖u‖ ≤ δ * ‖u + v‖)
    {x y : V} (hxy : K.SamePart x y) {b : ℝ} (hxb : ‖x‖ ≤ b) (hyb : ‖y‖ ≤ b) :
    ‖x - y‖ ≤ b * (1 + 2 * δ) * (Real.exp (PointedCone.thompsonDist K x y) - 1) := by
  have hK_sal : (K : ConvexCone ℝ V).Salient :=
    PaperLib.PointedCone.IsNormalCone.salient ⟨δ, hδ, hδ_norm⟩
  by_cases hy0 : y = 0
  · have hx0 : x = 0 := by
      by_contra hxne
      exact (hxy.symm.left_ne_zero hK_sal hxne) hy0
    subst hx0; subst hy0
    simp [PaperLib.PointedCone.thompsonDist_zero_zero]
  · have hx0 : x ≠ 0 := hxy.left_ne_zero hK_sal hy0
    have hby := PaperLib.PointedCone.norm_sub_le_of_thompsonDist hK_closed hδ hδ_norm hxy hy0
    have hbx :=
      PaperLib.PointedCone.norm_sub_le_of_thompsonDist hK_closed hδ hδ_norm hxy.symm hx0
    rw [norm_sub_rev, PaperLib.PointedCone.thompsonDist_comm] at hbx
    have hr : 0 ≤ PaperLib.PointedCone.thompsonDist K x y :=
      PaperLib.PointedCone.thompsonDist_nonneg hK_closed hK_sal hxy
    have hcoeff : 0 ≤ (1 + 2 * δ) * (Real.exp (PointedCone.thompsonDist K x y) - 1) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr (Real.one_le_exp hr))
    have h1 : ‖x - y‖ ≤
        b * ((1 + 2 * δ) * (Real.exp (PointedCone.thompsonDist K x y) - 1)) := by
      have havg : ‖x - y‖ ≤ ((‖x‖ + ‖y‖) / 2) *
          ((1 + 2 * δ) * (Real.exp (PointedCone.thompsonDist K x y) - 1)) := by
        linarith [hbx, hby]
      exact havg.trans (mul_le_mul_of_nonneg_right (by linarith [hxb, hyb]) hcoeff)
    linarith

end NormalityConstant

/-! ### 3. Geometric and Linear Convergence -/

section ConvergenceRates

/-- A 0-based sequence `seq` (`seq n` represents `x_{n+1}` for paper `n ≥ 1`) converges
geometrically (`Def contr`, `eq.geom`) to `xStar` with factor `c ∈ [0, 1)` under `norm` if
there exists `γ > 0` such that `norm (seq n - xStar) ≤ γ * c ^ n` for all `n ≥ 1`. -/
def ConvergesGeometrically {ι : Type*} (norm : Seminorm ℝ (ι → ℝ))
    (seq : ℕ → ι → ℝ) (xStar : ι → ℝ) (c : ℝ) : Prop :=
  c ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ γ > 0, ∀ n : ℕ, 1 ≤ n → norm (seq n - xStar) ≤ γ * c ^ n

/-- Definitional expansion of `ConvergesGeometrically`. -/
theorem convergesGeometrically_def {ι : Type*} (norm : Seminorm ℝ (ι → ℝ))
    (seq : ℕ → ι → ℝ) (xStar : ι → ℝ) (c : ℝ) :
    ConvergesGeometrically norm seq xStar c =
      (c ∈ Set.Ico (0 : ℝ) 1 ∧
        ∃ γ > 0, ∀ n : ℕ, 1 ≤ n → norm (seq n - xStar) ≤ γ * c ^ n) := by rfl

/-- Characterization of `ConvergesGeometrically`. -/
@[simp, grind =]
theorem convergesGeometrically_iff {ι : Type*} {norm : Seminorm ℝ (ι → ℝ)}
    {seq : ℕ → ι → ℝ} {xStar : ι → ℝ} {c : ℝ} :
    ConvergesGeometrically norm seq xStar c ↔
      c ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ γ > 0, ∀ n : ℕ, 1 ≤ n → norm (seq n - xStar) ≤ γ * c ^ n :=
  Iff.rfl

/-- A 0-based sequence `seq` converges linearly (`Def contr`, `eq.linear`) to `xStar` with
factor `c ∈ [0, 1)` under `norm` if `norm (seq (n + 1) - xStar) ≤ c * norm (seq n - xStar)`
for all `n : ℕ`. -/
def ConvergesLinearly {ι : Type*} (norm : Seminorm ℝ (ι → ℝ))
    (seq : ℕ → ι → ℝ) (xStar : ι → ℝ) (c : ℝ) : Prop :=
  c ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ n : ℕ, norm (seq (n + 1) - xStar) ≤ c * norm (seq n - xStar)

/-- Definitional expansion of `ConvergesLinearly`. -/
theorem convergesLinearly_def {ι : Type*} (norm : Seminorm ℝ (ι → ℝ))
    (seq : ℕ → ι → ℝ) (xStar : ι → ℝ) (c : ℝ) :
    ConvergesLinearly norm seq xStar c =
      (c ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ n : ℕ, norm (seq (n + 1) - xStar) ≤ c * norm (seq n - xStar)) := by rfl

/-- Characterization of `ConvergesLinearly`. -/
@[simp, grind =]
theorem convergesLinearly_iff {ι : Type*} {norm : Seminorm ℝ (ι → ℝ)}
    {seq : ℕ → ι → ℝ} {xStar : ι → ℝ} {c : ℝ} :
    ConvergesLinearly norm seq xStar c ↔
      c ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ n : ℕ, norm (seq (n + 1) - xStar) ≤ c * norm (seq n - xStar) :=
  Iff.rfl

/-- Metric-space generalization of geometric convergence (`Def contr`). -/
def ConvergesGeometricallyMetric {X : Type*} [MetricSpace X]
    (seq : ℕ → X) (xStar : X) (c : ℝ) : Prop :=
  c ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ γ > 0, ∀ n : ℕ, 1 ≤ n → dist (seq n) xStar ≤ γ * c ^ n

/-- Definitional expansion of `ConvergesGeometricallyMetric`. -/
theorem convergesGeometricallyMetric_def {X : Type*} [MetricSpace X]
    (seq : ℕ → X) (xStar : X) (c : ℝ) :
    ConvergesGeometricallyMetric seq xStar c =
      (c ∈ Set.Ico (0 : ℝ) 1 ∧
        ∃ γ > 0, ∀ n : ℕ, 1 ≤ n → dist (seq n) xStar ≤ γ * c ^ n) := by rfl

/-- Characterization of `ConvergesGeometricallyMetric`. -/
@[simp, grind =]
theorem convergesGeometricallyMetric_iff {X : Type*} [MetricSpace X]
    {seq : ℕ → X} {xStar : X} {c : ℝ} :
    ConvergesGeometricallyMetric seq xStar c ↔
      c ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ γ > 0, ∀ n : ℕ, 1 ≤ n → dist (seq n) xStar ≤ γ * c ^ n :=
  Iff.rfl

/-- Metric-space generalization of linear convergence (`Def contr`). -/
def ConvergesLinearlyMetric {X : Type*} [MetricSpace X]
    (seq : ℕ → X) (xStar : X) (c : ℝ) : Prop :=
  c ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ n : ℕ, dist (seq (n + 1)) xStar ≤ c * dist (seq n) xStar

/-- Definitional expansion of `ConvergesLinearlyMetric`. -/
theorem convergesLinearlyMetric_def {X : Type*} [MetricSpace X]
    (seq : ℕ → X) (xStar : X) (c : ℝ) :
    ConvergesLinearlyMetric seq xStar c =
      (c ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ n : ℕ, dist (seq (n + 1)) xStar ≤ c * dist (seq n) xStar) := by
  rfl

/-- Characterization of `ConvergesLinearlyMetric`. -/
@[simp, grind =]
theorem convergesLinearlyMetric_iff {X : Type*} [MetricSpace X]
    {seq : ℕ → X} {xStar : X} {c : ℝ} :
    ConvergesLinearlyMetric seq xStar c ↔
      c ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ n : ℕ, dist (seq (n + 1)) xStar ≤ c * dist (seq n) xStar :=
  Iff.rfl

/-- Inductive power bound from linear convergence. -/
theorem ConvergesLinearly.norm_sub_le {ι : Type*} {norm : Seminorm ℝ (ι → ℝ)}
    {seq : ℕ → ι → ℝ} {xStar : ι → ℝ} {c : ℝ}
    (hlin : ConvergesLinearly norm seq xStar c) (n : ℕ) :
    norm (seq n - xStar) ≤ norm (seq 0 - xStar) * c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc norm (seq (n + 1) - xStar)
        ≤ c * norm (seq n - xStar) := hlin.2 n
      _ ≤ c * (norm (seq 0 - xStar) * c ^ n) :=
          mul_le_mul_of_nonneg_left ih hlin.1.1
      _ = norm (seq 0 - xStar) * c ^ (n + 1) := by ring

/-- Linear convergence implies geometric convergence with the same factor `c`. -/
theorem ConvergesLinearly.convergesGeometrically {ι : Type*} {norm : Seminorm ℝ (ι → ℝ)}
    {seq : ℕ → ι → ℝ} {xStar : ι → ℝ} {c : ℝ}
    (hlin : ConvergesLinearly norm seq xStar c) :
    ConvergesGeometrically norm seq xStar c := by
  refine ⟨hlin.1, max (norm (seq 0 - xStar)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun n _ ↦ ?_⟩
  have hpow : 0 ≤ c ^ n := pow_nonneg hlin.1.1 n
  exact (hlin.norm_sub_le n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)

/-- Linear convergence with `seq 0 ≠ xStar` under a definite vector norm gives geometric
convergence with the exact constant `γ = norm (seq 0 - xStar) > 0`. -/
theorem ConvergesLinearly.convergesGeometrically_of_ne {ι : Type*}
    {norm : Seminorm ℝ (ι → ℝ)} (hn : IsVectorNorm norm) {seq : ℕ → ι → ℝ}
    {xStar : ι → ℝ} {c : ℝ} (hlin : ConvergesLinearly norm seq xStar c)
    (hne : seq 0 ≠ xStar) :
    0 < norm (seq 0 - xStar) ∧
      ∀ n : ℕ, 1 ≤ n → norm (seq n - xStar) ≤ norm (seq 0 - xStar) * c ^ n :=
  ⟨hn.pos_of_ne_zero (sub_ne_zero.mpr hne), fun n _ ↦ hlin.norm_sub_le n⟩

/-- Inductive power bound from metric-space linear convergence. -/
theorem ConvergesLinearlyMetric.dist_le {X : Type*} [MetricSpace X]
    {seq : ℕ → X} {xStar : X} {c : ℝ}
    (hlin : ConvergesLinearlyMetric seq xStar c) (n : ℕ) :
    dist (seq n) xStar ≤ dist (seq 0) xStar * c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc dist (seq (n + 1)) xStar
        ≤ c * dist (seq n) xStar := hlin.2 n
      _ ≤ c * (dist (seq 0) xStar * c ^ n) :=
          mul_le_mul_of_nonneg_left ih hlin.1.1
      _ = dist (seq 0) xStar * c ^ (n + 1) := by ring

/-- Metric-space linear convergence implies metric-space geometric convergence with the same
factor `c`. -/
theorem ConvergesLinearlyMetric.convergesGeometricallyMetric {X : Type*} [MetricSpace X]
    {seq : ℕ → X} {xStar : X} {c : ℝ}
    (hlin : ConvergesLinearlyMetric seq xStar c) :
    ConvergesGeometricallyMetric seq xStar c := by
  refine ⟨hlin.1, max (dist (seq 0) xStar) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun n _ ↦ ?_⟩
  have hpow : 0 ≤ c ^ n := pow_nonneg hlin.1.1 n
  exact (hlin.dist_le n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)

/-- Metric-space linear convergence with `seq 0 ≠ xStar` gives geometric convergence with the
exact constant `γ = dist (seq 0) xStar > 0`. -/
theorem ConvergesLinearlyMetric.convergesGeometricallyMetric_of_ne {X : Type*} [MetricSpace X]
    {seq : ℕ → X} {xStar : X} {c : ℝ} (hlin : ConvergesLinearlyMetric seq xStar c)
    (hne : seq 0 ≠ xStar) :
    0 < dist (seq 0) xStar ∧
      ∀ n : ℕ, 1 ≤ n → dist (seq n) xStar ≤ dist (seq 0) xStar * c ^ n :=
  ⟨dist_pos.mpr hne, fun n _ ↦ hlin.dist_le n⟩

end ConvergenceRates

/-! ### 4. Thompson Metric Space, Log Isometry, Compactness, and Contractions -/

section ThompsonMetricSpace

/-- The extremal cone domination ratio `M(x, y) = inf {β > 0 | x ≤ β • y}` (`Def tmetric`). -/
noncomputable def thompsonMaxRatio {ι : Type*} (x y : ι → ℝ) : ℝ :=
  sInf {β : ℝ | 0 < β ∧ x ≤ β • y}

/-- Definitional expansion of `thompsonMaxRatio`. -/
theorem thompsonMaxRatio_def {ι : Type*} (x y : ι → ℝ) :
    thompsonMaxRatio x y = sInf {β : ℝ | 0 < β ∧ x ≤ β • y} := by rfl

private lemma thompsonMaxRatio_eq_supRatio {ι : Type*} [Finite ι] [Nonempty ι]
    {x y : ι → ℝ} (hx : x ∈ Metric.PosOrthant ι) (hy : y ∈ Metric.PosOrthant ι) :
    thompsonMaxRatio x y = Metric.supRatio x y Set.univ ∧ 0 < thompsonMaxRatio x y := by
  have := Fintype.ofFinite ι
  let S : Set ℝ := {β : ℝ | 0 < β ∧ x ≤ β • y}
  let M : ℝ := Metric.supRatio x y Set.univ
  have hbdd : BddAbove (Metric.ratioSet x y Set.univ) := (Set.finite_univ.image _).bddAbove
  have hM_pos : 0 < M := Metric.supRatio_pos Set.univ_nonempty (fun i _ ↦ hx i)
    (fun i _ ↦ hy i) hbdd
  have hM_mem : M ∈ S := by
    refine ⟨hM_pos, fun i ↦ ?_⟩
    have hdiv : x i / y i ≤ M := Metric.le_supRatio_of_mem (Set.mem_univ i) hbdd
    simpa [Pi.smul_apply, smul_eq_mul] using (div_le_iff₀ (hy i)).mp hdiv
  have hM_lb : ∀ β ∈ S, M ≤ β := fun β hβ ↦ by
    refine Metric.supRatio_le Set.univ_nonempty fun i _ ↦ ?_
    exact (div_le_iff₀ (hy i)).mpr (by simpa [Pi.smul_apply, smul_eq_mul] using hβ.2 i)
  have heq : thompsonMaxRatio x y = M := le_antisymm (csInf_le ⟨0, fun _ hβ ↦ hβ.1.le⟩ hM_mem)
    (le_csInf ⟨M, hM_mem⟩ hM_lb)
  exact ⟨heq, heq ▸ hM_pos⟩

/-- Agreement of `Metric.thompsonDist x y` with the paper's formula
`Real.log (max (thompsonMaxRatio x y) (thompsonMaxRatio y x))` (`Def tmetric`). -/
theorem thompsonDist_eq_log_max_ratio {ι : Type*} [Finite ι] [Nonempty ι]
    {x y : ι → ℝ} (hx : x ∈ Metric.PosOrthant ι) (hy : y ∈ Metric.PosOrthant ι) :
    Metric.thompsonDist x y = Real.log (max (thompsonMaxRatio x y) (thompsonMaxRatio y x)) := by
  obtain ⟨h1, hpos1⟩ := thompsonMaxRatio_eq_supRatio hx hy
  obtain ⟨h2, hpos2⟩ := thompsonMaxRatio_eq_supRatio hy hx
  rw [Metric.thompsonDist_def, Metric.symLogSupRatio_eq_max_logSupRatio,
    Metric.logSupRatio_def, Metric.logSupRatio_def, ← h1, ← h2]
  rcases le_total (thompsonMaxRatio x y) (thompsonMaxRatio y x) with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hpos1 h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hpos2 h)]

/-- Elements of the open positive orthant `{x : ι → ℝ | ∀ i, 0 < x i}` bundled as a type
equipped with Thompson's metric (`Rem isometric`). -/
@[ext]
structure ThompsonPos (ι : Type*) where
  /-- Underlying vector in `ι → ℝ`. -/
  val : ι → ℝ
  /-- Strict positivity of every coordinate. -/
  pos : ∀ i : ι, 0 < val i

/-- Every `x : ThompsonPos ι` lies in `Metric.PosOrthant ι`. -/
theorem ThompsonPos.val_mem {ι : Type*} (x : ThompsonPos ι) : x.val ∈ Metric.PosOrthant ι :=
  x.pos

/-- Thompson's metric space `(int(ℝ^k_+), d_T)` on `ThompsonPos ι` (`[Finite ι]`). -/
noncomputable instance instMetricSpaceThompsonPos {ι : Type*} [Finite ι] :
    MetricSpace (ThompsonPos ι) where
  dist x y := Metric.thompsonDist x.val y.val
  dist_self x := Metric.thompsonDist_self x.val_mem
  dist_comm x y := Metric.thompsonDist_comm x.val y.val
  dist_triangle x y z := Metric.thompsonDist_triangle x.val_mem y.val_mem z.val_mem
  eq_of_dist_eq_zero {x y} h :=
    ThompsonPos.ext ((Metric.thompsonDist_eq_zero_iff x.val_mem y.val_mem).mp h)

/-- Distance formula in `ThompsonPos ι`. -/
theorem ThompsonPos.dist_eq {ι : Type*} [Finite ι] (x y : ThompsonPos ι) :
    dist x y = Metric.thompsonDist x.val y.val := by rfl

/-- The componentwise logarithm isometry `L : ThompsonPos ι ≃ᵢ (ι → ℝ)` (`Rem isometric`). -/
noncomputable def logIsometry (ι : Type*) [Fintype ι] : ThompsonPos ι ≃ᵢ (ι → ℝ) where
  toFun x i := Real.log (x.val i)
  invFun y := ⟨fun i ↦ Real.exp (y i), fun i ↦ Real.exp_pos (y i)⟩
  left_inv x := ThompsonPos.ext (funext fun i ↦ Real.exp_log (x.pos i))
  right_inv y := funext fun i ↦ Real.log_exp (y i)
  isometry_toFun := Isometry.of_dist_eq fun x z ↦ by
    rw [ThompsonPos.dist_eq, Metric.thompsonDist_eq_dist_log x.val_mem z.val_mem]

/-- Definitional equation for `logIsometry`. -/
theorem logIsometry_def (ι : Type*) [Fintype ι] (x : ThompsonPos ι) :
    logIsometry ι x = fun i ↦ Real.log (x.val i) := by
  rw [logIsometry]; rfl

/-- Evaluation of `logIsometry` (`Rem isometric`). -/
@[simp]
theorem logIsometry_apply (ι : Type*) [Fintype ι] (x : ThompsonPos ι) :
    logIsometry ι x = fun i ↦ Real.log (x.val i) := by
  rw [logIsometry]; rfl

/-- Evaluation of `(logIsometry ι).symm` (`Rem isometric`). -/
@[simp]
theorem logIsometry_symm_apply (ι : Type*) [Fintype ι] (y : ι → ℝ) :
    (logIsometry ι).symm y = ⟨fun i ↦ Real.exp (y i), fun i ↦ Real.exp_pos (y i)⟩ := by
  rw [logIsometry]; rfl

/-- Completeness of the Thompson metric space `ThompsonPos ι` (`Rem isometric2`). -/
instance instCompleteSpaceThompsonPos {ι : Type*} [Finite ι] :
    CompleteSpace (ThompsonPos ι) := by
  have := Fintype.ofFinite ι
  exact (logIsometry ι).completeSpace_iff.mpr inferInstance

/-- Continuity of the inclusion `ThompsonPos.val : ThompsonPos ι → (ι → ℝ)`. -/
theorem continuous_thompsonPos_val {ι : Type*} [Finite ι] :
    Continuous (ThompsonPos.val : ThompsonPos ι → (ι → ℝ)) := by
  have := Fintype.ofFinite ι
  have hexp : Continuous (fun y : ι → ℝ ↦ fun i ↦ Real.exp (y i)) :=
    continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_apply i)
  have hEq : (ThompsonPos.val : ThompsonPos ι → (ι → ℝ)) =
      (fun y : ι → ℝ ↦ fun i ↦ Real.exp (y i)) ∘ logIsometry ι := by
    ext x i
    simp [Real.exp_log (x.pos i)]
  rw [hEq]
  exact hexp.comp (logIsometry ι).continuous

private lemma image_logIsometry_preimage_val {ι : Type*} [Fintype ι]
    {U : Set (ι → ℝ)} (hU : U ⊆ Metric.PosOrthant ι) :
    (logIsometry ι) '' (ThompsonPos.val ⁻¹' U) =
      (fun x : ι → ℝ ↦ fun i ↦ Real.log (x i)) '' U := by
  ext y
  constructor
  · rintro ⟨x, hxU, rfl⟩
    exact ⟨x.val, hxU, by simp⟩
  · rintro ⟨x, hxU, rfl⟩
    exact ⟨⟨x, hU hxU⟩, hxU, by simp⟩

/-- `Rem isometric2`: `ThompsonPos.val ⁻¹' U` is closed in `ThompsonPos ι` iff `L(U)` is
closed in `(ι → ℝ)`. -/
theorem isClosed_preimage_val_iff_isClosed_image_log {ι : Type*} [Finite ι]
    {U : Set (ι → ℝ)} (hU : U ⊆ Metric.PosOrthant ι) :
    IsClosed (ThompsonPos.val ⁻¹' U) ↔
      IsClosed ((fun x : ι → ℝ ↦ fun i ↦ Real.log (x i)) '' U) := by
  have := Fintype.ofFinite ι
  rw [← image_logIsometry_preimage_val hU]
  exact (logIsometry ι).toHomeomorph.isClosed_image.symm

/-- `Rem isometric2`: `ThompsonPos.val ⁻¹' U` is bounded in `ThompsonPos ι` iff `L(U)` is
bounded in `(ι → ℝ)`. -/
theorem isBounded_preimage_val_iff_isBounded_image_log {ι : Type*} [Finite ι]
    {U : Set (ι → ℝ)} (hU : U ⊆ Metric.PosOrthant ι) :
    Bornology.IsBounded (ThompsonPos.val ⁻¹' U) ↔
      Bornology.IsBounded ((fun x : ι → ℝ ↦ fun i ↦ Real.log (x i)) '' U) := by
  have := Fintype.ofFinite ι
  rw [← image_logIsometry_preimage_val hU]
  simp only [Metric.isBounded_iff, Set.forall_mem_image, (logIsometry ι).dist_eq]

/-- `Cor isometric4`: A subset `U ⊆ Metric.PosOrthant ι` is compact in the Thompson metric
space `ThompsonPos ι` if and only if it is compact in `(ι → ℝ)` with the canonical `Pi` norm. -/
theorem isCompact_preimage_val_iff_isCompact {ι : Type*} [Finite ι]
    {U : Set (ι → ℝ)} (hU : U ⊆ Metric.PosOrthant ι) :
    IsCompact (ThompsonPos.val ⁻¹' U) ↔ IsCompact U := by
  have := Fintype.ofFinite ι
  constructor
  · intro hcomp
    have himg : ThompsonPos.val '' (ThompsonPos.val ⁻¹' U) = U := by
      ext x
      exact ⟨fun ⟨_, hy, hEq⟩ ↦ hEq ▸ hy, fun hx ↦ ⟨⟨x, hU hx⟩, hx, rfl⟩⟩
    rw [← himg]
    exact hcomp.image continuous_thompsonPos_val
  · intro hcomp
    let logMap : (ι → ℝ) → (ι → ℝ) := fun x i ↦ Real.log (x i)
    have hlog_cont : ContinuousOn logMap U :=
      continuousOn_pi.mpr fun i ↦
        Real.continuousOn_log.comp (continuous_apply i).continuousOn fun x hx ↦ (hU hx i).ne'
    have hlog_comp : IsCompact (logMap '' U) := hcomp.image_of_continuousOn hlog_cont
    have hpre : ThompsonPos.val ⁻¹' U = (logIsometry ι).symm '' (logMap '' U) := by
      ext x
      constructor
      · intro hx
        refine ⟨logMap x.val, ⟨x.val, hx, rfl⟩, ThompsonPos.ext (funext fun i ↦ ?_)⟩
        simp [logMap, Real.exp_log (x.pos i)]
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have hz_eq : (fun i ↦ Real.exp (Real.log (z i))) = z :=
          funext fun i ↦ Real.exp_log (hU hz i)
        simpa [logMap, hz_eq] using hz
    rw [hpre]
    exact hlog_comp.image (logIsometry ι).symm.continuous

/-- `Cor isometric4` (arbitrary vector norm form): `U ⊆ Metric.PosOrthant ι` is compact in
`ThompsonPos ι` if and only if it is compact in `ι → ℝ` with respect to any definite vector
norm `norm : Seminorm ℝ (ι → ℝ)`. -/
theorem isCompact_preimage_val_iff_isCompact_vectorNorm {ι : Type*} [Finite ι]
    {norm : Seminorm ℝ (ι → ℝ)} (hn : IsVectorNorm norm)
    {U : Set (ι → ℝ)} (hU : U ⊆ Metric.PosOrthant ι) :
    IsCompact (ThompsonPos.val ⁻¹' U) ↔
      @IsCompact (ι → ℝ) (vectorNormMetricSpace hn).toUniformSpace.toTopologicalSpace U := by
  rw [isCompact_vectorNorm_iff hn, isCompact_preimage_val_iff_isCompact hU]

/-- `Cor isometric3`: A subset `U ⊆ Metric.PosOrthant ι` is compact in `ThompsonPos ι` if and
only if it is closed and bounded in `ThompsonPos ι`. -/
theorem isCompact_preimage_val_iff_isClosed_and_isBounded {ι : Type*} [Finite ι]
    {U : Set (ι → ℝ)} (hU : U ⊆ Metric.PosOrthant ι) :
    IsCompact (ThompsonPos.val ⁻¹' U) ↔
      IsClosed (ThompsonPos.val ⁻¹' U) ∧ Bornology.IsBounded (ThompsonPos.val ⁻¹' U) := by
  have := Fintype.ofFinite ι
  rw [isClosed_preimage_val_iff_isClosed_image_log hU,
    isBounded_preimage_val_iff_isBounded_image_log hU,
    ← Metric.isCompact_iff_isClosed_bounded, ← image_logIsometry_preimage_val hU,
    ← IsometryEquiv.coe_toHomeomorph (logIsometry ι), Homeomorph.isCompact_image]

/-- A mapping `f` is a para-contraction (strictly nonexpansive) w.r.t. Thompson's metric on
`Metric.PosOrthant ι` if `x ≠ y → d_T(f x, f y) < d_T(x, y)`. -/
def IsThompsonParaContraction {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ x ∈ Metric.PosOrthant ι, ∀ y ∈ Metric.PosOrthant ι,
    x ≠ y → Metric.thompsonDist (f x) (f y) < Metric.thompsonDist x y

/-- Definitional expansion of `IsThompsonParaContraction`. -/
theorem isThompsonParaContraction_def {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) :
    IsThompsonParaContraction f =
      (∀ x ∈ Metric.PosOrthant ι, ∀ y ∈ Metric.PosOrthant ι,
        x ≠ y → Metric.thompsonDist (f x) (f y) < Metric.thompsonDist x y) := by rfl

/-- Characterization of `IsThompsonParaContraction`. -/
@[simp, grind =]
theorem isThompsonParaContraction_iff {ι : Type*} {f : (ι → ℝ) → (ι → ℝ)} :
    IsThompsonParaContraction f ↔
      ∀ x ∈ Metric.PosOrthant ι, ∀ y ∈ Metric.PosOrthant ι,
        x ≠ y → Metric.thompsonDist (f x) (f y) < Metric.thompsonDist x y := Iff.rfl

/-- A mapping `f` is a `c`-Lipschitz contraction w.r.t. Thompson's metric on
`Metric.PosOrthant ι` (`Def conv1`). -/
def IsThompsonContraction {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) (c : ℝ) : Prop :=
  c ∈ Set.Ico (0 : ℝ) 1 ∧
    ∀ x ∈ Metric.PosOrthant ι, ∀ y ∈ Metric.PosOrthant ι,
      Metric.thompsonDist (f x) (f y) ≤ c * Metric.thompsonDist x y

/-- Definitional expansion of `IsThompsonContraction`. -/
theorem isThompsonContraction_def {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) (c : ℝ) :
    IsThompsonContraction f c =
      (c ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ x ∈ Metric.PosOrthant ι, ∀ y ∈ Metric.PosOrthant ι,
          Metric.thompsonDist (f x) (f y) ≤ c * Metric.thompsonDist x y) := by rfl

/-- Characterization of `IsThompsonContraction`. -/
@[simp, grind =]
theorem isThompsonContraction_iff {ι : Type*} {f : (ι → ℝ) → (ι → ℝ)} {c : ℝ} :
    IsThompsonContraction f c ↔
      c ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ x ∈ Metric.PosOrthant ι, ∀ y ∈ Metric.PosOrthant ι,
          Metric.thompsonDist (f x) (f y) ≤ c * Metric.thompsonDist x y := Iff.rfl

/-- A mapping `f` is a local `c`-Lipschitz contraction w.r.t. Thompson's metric on `U`
(`Def conv2`). -/
def IsLocalThompsonContraction {ι : Type*} (f : (ι → ℝ) → (ι → ℝ))
    (U : Set (ι → ℝ)) (c : ℝ) : Prop :=
  c ∈ Set.Ico (0 : ℝ) 1 ∧
    ∀ x ∈ U, ∀ y ∈ U, Metric.thompsonDist (f x) (f y) ≤ c * Metric.thompsonDist x y

/-- Definitional expansion of `IsLocalThompsonContraction`. -/
theorem isLocalThompsonContraction_def {ι : Type*} (f : (ι → ℝ) → (ι → ℝ))
    (U : Set (ι → ℝ)) (c : ℝ) :
    IsLocalThompsonContraction f U c =
      (c ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ x ∈ U, ∀ y ∈ U, Metric.thompsonDist (f x) (f y) ≤ c * Metric.thompsonDist x y) := by rfl

/-- Characterization of `IsLocalThompsonContraction`. -/
@[simp, grind =]
theorem isLocalThompsonContraction_iff {ι : Type*} {f : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} {c : ℝ} :
    IsLocalThompsonContraction f U c ↔
      c ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ x ∈ U, ∀ y ∈ U, Metric.thompsonDist (f x) (f y) ≤ c * Metric.thompsonDist x y :=
  Iff.rfl

/-- Iterates of a self-map of `Metric.PosOrthant ι` stay in `Metric.PosOrthant ι`. -/
theorem iterate_mem_posOrthant {ι : Type*} {f : (ι → ℝ) → (ι → ℝ)}
    (hf_maps : MapsTo f (Metric.PosOrthant ι) (Metric.PosOrthant ι))
    {x : ι → ℝ} (hx : x ∈ Metric.PosOrthant ι) (n : ℕ) :
    f^[n] x ∈ Metric.PosOrthant ι := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hf_maps ih

/-- Uniqueness and existence of the fixed point of a global Thompson contraction on
`Metric.PosOrthant ι` (`Rem bfpt`). -/
theorem IsThompsonContraction.existsUnique_fixedPoint {ι : Type*} [Finite ι]
    {f : (ι → ℝ) → (ι → ℝ)} {c : ℝ}
    (hf_maps : MapsTo f (Metric.PosOrthant ι) (Metric.PosOrthant ι))
    (hf : IsThompsonContraction f c) :
    ∃! xStar ∈ Metric.PosOrthant ι, f xStar = xStar :=
  Metric.existsUnique_isFixedPt_of_thompson_contraction_posOrthant hf_maps hf.1 hf.2

/-- Banach fixed-point theorem in `ThompsonPos ι` (`Rem bfpt`): a global Thompson contraction
`f : PosOrthant ι → PosOrthant ι` with factor `c ∈ [0, 1)` admits a unique fixed point
`xStar : ThompsonPos ι`, and from any `x₁ ∈ Metric.PosOrthant ι`, the fixed-point iteration
converges both linearly and geometrically in `ThompsonPos ι` with factor `c` and explicit
geometric constant `γ = d_T(f x₁, x₁) / (1 - c)` when `x₁ ≠ xStar.val`. -/
theorem IsThompsonContraction.banach_fixedPoint {ι : Type*} [Finite ι]
    {f : (ι → ℝ) → (ι → ℝ)} {c : ℝ}
    (hf_maps : MapsTo f (Metric.PosOrthant ι) (Metric.PosOrthant ι))
    (hf : IsThompsonContraction f c) :
    ∃ xStar : ThompsonPos ι,
      f xStar.val = xStar.val ∧
        (∀ y ∈ Metric.PosOrthant ι, f y = y → y = xStar.val) ∧
        ∀ (x₁ : ι → ℝ) (hx₁ : x₁ ∈ Metric.PosOrthant ι),
          let seq : ℕ → ThompsonPos ι :=
            fun n ↦ ⟨f^[n] x₁, iterate_mem_posOrthant hf_maps hx₁ n⟩
          ConvergesLinearlyMetric seq xStar c ∧
          ConvergesGeometricallyMetric seq xStar c ∧
          (∀ n : ℕ, Metric.thompsonDist (f^[n] x₁) xStar.val ≤
            c ^ n * Metric.thompsonDist x₁ xStar.val) ∧
          (∀ n : ℕ, Metric.thompsonDist (f^[n] x₁) xStar.val ≤
            (Metric.thompsonDist (f x₁) x₁ / (1 - c)) * c ^ n) ∧
          (x₁ ≠ xStar.val → 0 < Metric.thompsonDist (f x₁) x₁ / (1 - c)) := by
  obtain ⟨xStarVal, ⟨hxStar_mem, hxStar_fix⟩, hxStar_uniq⟩ := hf.existsUnique_fixedPoint hf_maps
  let xStar : ThompsonPos ι := ⟨xStarVal, hxStar_mem⟩
  have hxStar_val : f xStar.val = xStar.val := hxStar_fix
  refine ⟨xStar, hxStar_val, fun y hy hfy ↦ hxStar_uniq y ⟨hy, hfy⟩, fun x₁ hx₁ ↦ ?_⟩
  dsimp only
  let seq : ℕ → ThompsonPos ι := fun n ↦ ⟨f^[n] x₁, iterate_mem_posOrthant hf_maps hx₁ n⟩
  have hlin : ConvergesLinearlyMetric seq xStar c := by
    refine ⟨hf.1, fun n ↦ ?_⟩
    rw [ThompsonPos.dist_eq, ThompsonPos.dist_eq]
    have hstep : (seq (n + 1)).val = f (seq n).val := Function.iterate_succ_apply' f n x₁
    have hcontr := hf.2 (seq n).val (seq n).val_mem xStar.val xStar.val_mem
    rwa [← hstep, hxStar_val] at hcontr
  have hgeom : ConvergesGeometricallyMetric seq xStar c := hlin.convergesGeometricallyMetric
  have hpow_le : ∀ n : ℕ, Metric.thompsonDist (f^[n] x₁) xStar.val ≤
      c ^ n * Metric.thompsonDist x₁ xStar.val := fun n ↦ by
    have h := hlin.dist_le n
    rw [ThompsonPos.dist_eq, ThompsonPos.dist_eq] at h
    simpa [seq, mul_comm] using h
  have hc1 : 0 < 1 - c := sub_pos.mpr hf.1.2
  have htri : Metric.thompsonDist x₁ xStar.val ≤
      Metric.thompsonDist (f x₁) x₁ / (1 - c) := by
    have h1 : Metric.thompsonDist x₁ xStar.val ≤
        Metric.thompsonDist x₁ (f x₁) + Metric.thompsonDist (f x₁) xStar.val :=
      Metric.thompsonDist_triangle hx₁ (hf_maps hx₁) xStar.val_mem
    have h2 : Metric.thompsonDist (f x₁) xStar.val ≤ c * Metric.thompsonDist x₁ xStar.val := by
      have := hf.2 x₁ hx₁ xStar.val xStar.val_mem
      rwa [hxStar_val] at this
    rw [Metric.thompsonDist_comm x₁ (f x₁)] at h1
    have h3 : (1 - c) * Metric.thompsonDist x₁ xStar.val ≤ Metric.thompsonDist (f x₁) x₁ := by
      linarith
    exact (le_div_iff₀ hc1).mpr (by linarith)
  refine ⟨hlin, hgeom, hpow_le, fun n ↦ ?_, fun hne ↦ ?_⟩
  · have hcpow : 0 ≤ c ^ n := pow_nonneg hf.1.1 n
    calc Metric.thompsonDist (f^[n] x₁) xStar.val
        ≤ c ^ n * Metric.thompsonDist x₁ xStar.val := hpow_le n
      _ ≤ c ^ n * (Metric.thompsonDist (f x₁) x₁ / (1 - c)) :=
          mul_le_mul_of_nonneg_left htri hcpow
      _ = (Metric.thompsonDist (f x₁) x₁ / (1 - c)) * c ^ n := by ring
  · have hfx_ne : f x₁ ≠ x₁ := fun hfix ↦ hne (hxStar_uniq x₁ ⟨hx₁, hfix⟩)
    exact div_pos ((Metric.thompsonDist_pos_iff (hf_maps hx₁) hx₁).mpr hfx_ne) hc1

/-- `Fact f1` (Lemmens–Nussbaum, Lemma 2.1.7): every standard interference mapping restricts
to a para-contraction with respect to Thompson's metric on `Metric.PosOrthant ι`. -/
theorem IsStandardInterference.isThompsonParaContraction {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsStandardInterference f) :
    IsThompsonParaContraction f := by
  intro x hx y hy hne
  have hr_pos : 0 < Metric.thompsonDist x y := (Metric.thompsonDist_pos_iff hx hy).mpr hne
  set r := Metric.thompsonDist x y
  set lam := Real.exp r
  have hlam_gt : 1 < lam := Real.one_lt_exp_iff.mpr hr_pos
  have hsand_xy := (Metric.thompsonDist_le_iff_exp_mul hx hy hr_pos.le).mp le_rfl
  have hsand_yx :=
    (Metric.thompsonDist_le_iff_exp_mul hy hx hr_pos.le).mp
      (Metric.thompsonDist_comm x y ▸ le_rfl)
  have hx_le : x ≤ lam • y := fun i ↦ by
    simpa [Pi.smul_apply, smul_eq_mul] using (hsand_xy i).2
  have hy_le : y ≤ lam • x := fun i ↦ by
    simpa [Pi.smul_apply, smul_eq_mul] using (hsand_yx i).2
  have hfx_mem : f x ∈ Metric.PosOrthant ι := fun i ↦ hf.pos x (fun j ↦ (hx j).le) i
  have hfy_mem : f y ∈ Metric.PosOrthant ι := fun i ↦ hf.pos y (fun j ↦ (hy j).le) i
  refine (Metric.thompsonDist_lt_iff_exp_mul hfx_mem hfy_mem hr_pos).mpr fun i ↦ ⟨?_, ?_⟩
  · have hmono : f y i ≤ f (lam • x) i := hf.mono (lam • x) y (fun j ↦ (hy j).le) hy_le i
    have hscal : f (lam • x) i < lam * f x i := hf.scalable x lam (fun j ↦ (hx j).le) hlam_gt i
    have hlt : f y i < lam * f x i := hmono.trans_lt hscal
    have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-r))
    have hcancel : Real.exp (-r) * lam = 1 := by
      dsimp [lam]
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul' : Real.exp (-r) * f y i < (Real.exp (-r) * lam) * f x i := by
      linarith [show Real.exp (-r) * (lam * f x i) = (Real.exp (-r) * lam) * f x i by ring]
    rwa [hcancel, one_mul] at hmul'
  · have hmono : f x i ≤ f (lam • y) i := hf.mono (lam • y) x (fun j ↦ (hx j).le) hx_le i
    have hscal : f (lam • y) i < lam * f y i := hf.scalable y lam (fun j ↦ (hy j).le) hlam_gt i
    exact hmono.trans_lt hscal

/-- `Fact yates` (Yates, Theorem 2) for any seminorm / definite vector norm on `ι → ℝ`:
if `f` is a standard interference mapping admitting a nonnegative subinvariant vector
`f qBar ≤ qBar`, then from any `x₀ ∈ OrthantMonotone.nonnegOrthant ι`, `f^[n] x₀` converges
to the unique fixed point `xStar` with `norm (f^[n] x₀ - xStar) → 0`. -/
theorem iterate_tendsto_seminorm {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsStandardInterference f)
    (hfeas : ∃ qBar ∈ OrthantMonotone.nonnegOrthant ι, f qBar ≤ qBar)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ OrthantMonotone.nonnegOrthant ι)
    (norm : Seminorm ℝ (ι → ℝ)) :
    ∃ xStar ∈ Metric.PosOrthant ι, f xStar = xStar ∧
      (∀ y ∈ OrthantMonotone.nonnegOrthant ι, f y = y → y = xStar) ∧
      Filter.Tendsto (fun n ↦ norm (f^[n] x₀ - xStar)) Filter.atTop (nhds 0) := by
  obtain ⟨qBar, hqBar, hsub⟩ := hfeas
  obtain ⟨xStar, hxStar_pos, hxStar_fix, htend⟩ :=
    hf.iterate_tendsto ⟨qBar, hqBar, hsub⟩ hx₀
  have hcont : Continuous (fun x : ι → ℝ ↦ norm (x - xStar)) :=
    (IsVectorNorm.continuous norm).comp (continuous_id.sub continuous_const)
  have htend_norm : Filter.Tendsto (fun n ↦ norm (f^[n] x₀ - xStar)) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun n ↦ norm (f^[n] x₀ - xStar)) Filter.atTop
        (nhds (norm (xStar - xStar))) :=
      hcont.continuousAt.tendsto.comp htend
    simpa only [sub_self, map_zero] using ht
  refine ⟨xStar, hxStar_pos, hxStar_fix, fun y hy hfy ↦ ?_, htend_norm⟩
  exact hf.fixedPoint_unique hy (fun i ↦ (hxStar_pos i).le) hfy hxStar_fix

/-- Corollary of `iterate_tendsto_seminorm` when a fixed point `xStar` of a standard
interference mapping `f` is already known (`Prop p1` setup). -/
theorem iterate_tendsto_seminorm_of_isFixedPt {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsStandardInterference f)
    {xStar : ι → ℝ} (hxStar : xStar ∈ OrthantMonotone.nonnegOrthant ι) (hfix : f xStar = xStar)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ OrthantMonotone.nonnegOrthant ι)
    (norm : Seminorm ℝ (ι → ℝ)) :
    Filter.Tendsto (fun n ↦ norm (f^[n] x₀ - xStar)) Filter.atTop (nhds 0) := by
  obtain ⟨yStar, hyStar_pos, hyStar_fix, hyStar_uniq, htend⟩ :=
    iterate_tendsto_seminorm hf ⟨xStar, hxStar, hfix.le⟩ hx₀ norm
  have heq : xStar = yStar := hyStar_uniq xStar hxStar hfix
  rwa [heq]

end ThompsonMetricSpace

end Papers.arxiv_2110_11055
