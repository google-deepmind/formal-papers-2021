module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Moini,
   "Kinetic interaction Morawetz and concentration estimates",
   arXiv:2109.05004 (v1), https://arxiv.org/abs/2109.05004.
   Original paper copyright (c) 2021 Nima Moini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Blind Cone and Punctured Blind Cone Geometry

Euclidean velocity-cone geometry underlying two-particle kinetic interaction Morawetz and
time-averaged interaction concentration estimates on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `Papers.arxiv_2109_05004.blindCone`, `Papers.arxiv_2109_05004.measurable_angle_sub`,
  `Papers.arxiv_2109_05004.measurableSet_blindCone`,
  `Papers.arxiv_2109_05004.blindCone_add_left`,
  `Papers.arxiv_2109_05004.blindCone_smul_pos`,
  `Papers.arxiv_2109_05004.blindCone_eq_univ_of_pi_div_two_lt`,
  `Papers.arxiv_2109_05004.sin_sq_angle_ge_of_not_mem_blindCone`,
  `Papers.arxiv_2109_05004.hasDerivAt_inner_unit_add_smul`,
  `Papers.arxiv_2109_05004.ae_add_smul_ne_zero`:
  blind cones in velocity space, Borel measurability, spatial translation and scaling covariance,
  angular sine lower bound on the complement, radial unit-vector derivative along free transport
  characteristics, and Lebesgue nullity of collinear displacement lines in dimension at least `2`.
* `Papers.arxiv_2109_05004.morawetzObserver₁`, `Papers.arxiv_2109_05004.morawetzObserver₁_def`,
  `Papers.arxiv_2109_05004.morawetzObserver₂`, `Papers.arxiv_2109_05004.morawetzObserver₂_def`,
  `Papers.arxiv_2109_05004.morawetzObserver₃`, `Papers.arxiv_2109_05004.morawetzObserver₃_def`,
  `Papers.arxiv_2109_05004.morawetzApexAngle`, `Papers.arxiv_2109_05004.morawetzApexAngle_def`,
  `Papers.arxiv_2109_05004.ball_subset_inter_observer_balls`,
  `Papers.arxiv_2109_05004.blindCone_inter_three_observers_eq_empty`,
  `Papers.arxiv_2109_05004.one_le_sum_compl_blindCone_indicator`:
  three canonical observers on the sphere of radius `R` in dimension `n ≥ 2` whose blind cones of
  apex half-angle `1 / 20` have empty intersection throughout the open ball of radius `R`, yielding
  a pointwise indicator covering bound by their complements.
* `Papers.arxiv_2109_05004.puncturedBlindCone`,
  `Papers.arxiv_2109_05004.puncturedBlindConeBundle`,
  `Papers.arxiv_2109_05004.nearComplementSet`, `Papers.arxiv_2109_05004.farComplementSet`,
  `Papers.arxiv_2109_05004.puncturedBlindConeBundle_union_near_union_far`,
  `Papers.arxiv_2109_05004.norm_vel_sub_ge_of_mem_nearComplementSet`,
  `Papers.arxiv_2109_05004.one_sub_cos_pos`,
  `Papers.arxiv_2109_05004.farComplementSet_angular_lower_bound`,
  `Papers.arxiv_2109_05004.puncturedBlindCone_ne_univ`:
  punctured blind cones, their two-particle phase-space bundle, the measurable partition into
  bundle, near-complement, and far-complement regions, relative-velocity and relative-angular
  lower bounds, and non-tautology on Euclidean space of dimension at least `2`.

## Source correspondence

* `main.tex` (`arXiv:2109.05004v1`):
  - Section 2, Equation (2.3): `Papers.arxiv_2109_05004.blindCone`,
    `Papers.arxiv_2109_05004.sin_sq_angle_ge_of_not_mem_blindCone`,
    `Papers.arxiv_2109_05004.hasDerivAt_inner_unit_add_smul`,
    `Papers.arxiv_2109_05004.ae_add_smul_ne_zero`.
  - Section 2, Equation (2.5): `Papers.arxiv_2109_05004.morawetzObserver₁`,
    `Papers.arxiv_2109_05004.morawetzObserver₂`, `Papers.arxiv_2109_05004.morawetzObserver₃`,
    `Papers.arxiv_2109_05004.morawetzApexAngle`,
    `Papers.arxiv_2109_05004.ball_subset_inter_observer_balls`,
    `Papers.arxiv_2109_05004.blindCone_inter_three_observers_eq_empty`,
    `Papers.arxiv_2109_05004.one_le_sum_compl_blindCone_indicator`.
  - Section 4, Definition 4.1: `Papers.arxiv_2109_05004.puncturedBlindCone`,
    `Papers.arxiv_2109_05004.puncturedBlindCone_ne_univ`.
  - Section 4, Definition 4.2 and phase-space sets `M_R`, `N_R`:
    `Papers.arxiv_2109_05004.puncturedBlindConeBundle`,
    `Papers.arxiv_2109_05004.nearComplementSet`,
    `Papers.arxiv_2109_05004.farComplementSet`,
    `Papers.arxiv_2109_05004.puncturedBlindConeBundle_union_near_union_far`,
    `Papers.arxiv_2109_05004.norm_vel_sub_ge_of_mem_nearComplementSet`,
    `Papers.arxiv_2109_05004.farComplementSet_angular_lower_bound`.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2109_05004

/-! ### Blind cones and radial transport geometry -/

section BlindCone

/-- The blind cone with apex half-angle `c` at spatial position `x` relative to an observer at
`x₀` moving with velocity `ξ₀`, consisting of all velocities `ξ` whose relative velocity `ξ - ξ₀`
forms an unoriented angle outside `[c, π - c]` with the displacement `x - x₀`. -/
@[expose] noncomputable def blindCone {n : ℕ} (x₀ ξ₀ x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ : EuclideanSpace ℝ (Fin n) |
    InnerProductGeometry.angle (x - x₀) (ξ - ξ₀) ∉ Set.Icc c (Real.pi - c)}

/-- Unfolding identity for `blindCone`. -/
theorem blindCone_def {n : ℕ} (x₀ ξ₀ x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    blindCone x₀ ξ₀ x c =
      {ξ : EuclideanSpace ℝ (Fin n) |
        InnerProductGeometry.angle (x - x₀) (ξ - ξ₀) ∉ Set.Icc c (Real.pi - c)} :=
  rfl

@[simp, grind =]
theorem mem_blindCone {n : ℕ} {x₀ ξ₀ x ξ : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    ξ ∈ blindCone x₀ ξ₀ x c ↔
      InnerProductGeometry.angle (x - x₀) (ξ - ξ₀) ∉ Set.Icc c (Real.pi - c) :=
  Iff.rfl

/-- Complement membership characterization for `blindCone`. -/
theorem not_mem_blindCone {n : ℕ} {x₀ ξ₀ x ξ : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    ξ ∉ blindCone x₀ ξ₀ x c ↔
      InnerProductGeometry.angle (x - x₀) (ξ - ξ₀) ∈ Set.Icc c (Real.pi - c) :=
  not_not

private lemma measurable_angle_of_measurable {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f g : α → EuclideanSpace ℝ (Fin n)} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ InnerProductGeometry.angle (f a) (g a) := by
  have h_inner : Measurable fun a ↦ inner ℝ (f a) (g a) :=
    isBoundedBilinearMap_inner.continuous.measurable.comp (hf.prodMk hg)
  have h_denom : Measurable fun a ↦ ‖f a‖ * ‖g a‖ := hf.norm.mul hg.norm
  exact Real.continuous_arccos.measurable.comp (h_inner.div h_denom)

/-- Joint Borel measurability of the unoriented angle between relative displacement and relative
velocity on four-fold Euclidean space. -/
theorem measurable_angle_sub {n : ℕ} :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      InnerProductGeometry.angle (p.2.2.1 - p.1) (p.2.2.2 - p.2.1) :=
  measurable_angle_of_measurable
    (measurable_snd.snd.fst.sub measurable_fst)
    (measurable_snd.snd.snd.sub measurable_snd.fst)

/-- Every blind cone in Euclidean velocity space is Borel measurable. -/
theorem measurableSet_blindCone {n : ℕ} (x₀ ξ₀ x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    MeasurableSet (blindCone x₀ ξ₀ x c) := by
  have h_meas : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
      InnerProductGeometry.angle (x - x₀) (ξ - ξ₀) :=
    measurable_angle_of_measurable measurable_const (measurable_id.sub measurable_const)
  exact h_meas isClosed_Icc.measurableSet.compl

/-- Spatial translation covariance of the blind cone. -/
@[simp]
theorem blindCone_add_left {n : ℕ} (y x₀ ξ₀ x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    blindCone (y + x₀) ξ₀ (y + x) c = blindCone x₀ ξ₀ x c := by
  ext ξ
  simp only [mem_blindCone, add_sub_add_left_eq_sub]

/-- Positive spatial scaling invariance of the blind cone. -/
theorem blindCone_smul_pos {n : ℕ} (x₀ ξ₀ x : EuclideanSpace ℝ (Fin n)) (c : ℝ) {r : ℝ}
    (hr : 0 < r) :
    blindCone (r • x₀) ξ₀ (r • x) c = blindCone x₀ ξ₀ x c := by
  ext ξ
  simp only [mem_blindCone, ← smul_sub, InnerProductGeometry.angle_smul_left_of_pos _ _ hr]

/-- When the apex half-angle exceeds `π / 2`, the interval `[c, π - c]` is empty and the blind cone
is all of velocity space. -/
theorem blindCone_eq_univ_of_pi_div_two_lt {n : ℕ} (x₀ ξ₀ x : EuclideanSpace ℝ (Fin n)) {c : ℝ}
    (hc : Real.pi / 2 < c) :
    blindCone x₀ ξ₀ x c = Set.univ := by
  ext ξ
  simp only [mem_blindCone, Set.mem_Icc, Set.mem_univ, iff_true]
  rintro ⟨h₁, h₂⟩
  linarith

/-- Outside the blind cone of apex half-angle `c ∈ [0, π / 2]`, the squared sine of the angle
between relative displacement and relative velocity is bounded below by `sin² c`. -/
theorem sin_sq_angle_ge_of_not_mem_blindCone {n : ℕ} {x₀ ξ₀ x ξ : EuclideanSpace ℝ (Fin n)}
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ Real.pi / 2) (hξ : ξ ∉ blindCone x₀ ξ₀ x c) :
    Real.sin c ^ 2 ≤ Real.sin (InnerProductGeometry.angle (x - x₀) (ξ - ξ₀)) ^ 2 := by
  obtain ⟨h_lo, h_hi⟩ := (not_mem_blindCone.mp hξ)
  set θ := InnerProductGeometry.angle (x - x₀) (ξ - ξ₀)
  have h_sin_c_nonneg : 0 ≤ Real.sin c :=
    Real.sin_nonneg_of_nonneg_of_le_pi hc₀ (by linarith)
  have h_sin_le : Real.sin c ≤ Real.sin θ := by
    have h_mem_c : c ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hc₁⟩
    rcases le_total θ (Real.pi / 2) with hθ | hθ
    · exact Real.strictMonoOn_sin.monotoneOn h_mem_c ⟨by linarith, hθ⟩ h_lo
    · rw [← Real.sin_pi_sub θ]
      exact Real.strictMonoOn_sin.monotoneOn h_mem_c ⟨by linarith, by linarith⟩ (by linarith)
  exact pow_le_pow_left₀ h_sin_c_nonneg h_sin_le 2

/-- Directional derivative along a straight-line trajectory `s ↦ u + s • w` of the radial inner
product `⟪‖u + s • w‖⁻¹ • (u + s • w), w⟫` away from the origin. -/
theorem hasDerivAt_inner_unit_add_smul {n : ℕ} (u w : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (h : u + t • w ≠ 0) :
    HasDerivAt (fun s ↦ inner ℝ (‖u + s • w‖⁻¹ • (u + s • w)) w)
      (‖u + t • w‖⁻¹ * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle (u + t • w) w) ^ 2) t := by
  set g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ u + s • w
  have hg_ne : ‖g t‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hg_pos : 0 < ‖g t‖ := norm_pos_iff.mpr h
  have hg_deriv : HasDerivAt g w t := by
    simpa [g, one_smul] using ((hasDerivAt_id t).smul_const w).const_add u
  have h_norm_sq : HasDerivAt (fun s ↦ ‖g s‖ ^ 2) (2 * inner ℝ (g t) w) t :=
    hg_deriv.norm_sq
  have h_norm : HasDerivAt (fun s ↦ ‖g s‖) (inner ℝ (g t) w / ‖g t‖) t := by
    have h_sqrt := h_norm_sq.sqrt (pow_ne_zero 2 hg_ne)
    have h_eq : (fun s ↦ √(‖g s‖ ^ 2)) = fun s ↦ ‖g s‖ := by
      ext s
      exact Real.sqrt_sq (norm_nonneg _)
    rw [h_eq, Real.sqrt_sq hg_pos.le] at h_sqrt
    convert h_sqrt using 1
    field_simp [hg_ne]
  have h_inv : HasDerivAt (fun s ↦ ‖g s‖⁻¹) (-(inner ℝ (g t) w / ‖g t‖) / ‖g t‖ ^ 2) t :=
    h_norm.inv hg_ne
  have h_inn : HasDerivAt (fun s ↦ inner ℝ (g s) w) (‖w‖ ^ 2) t := by
    convert hg_deriv.inner ℝ (hasDerivAt_const t w) using 1
    simp
  have h_prod := h_inv.mul h_inn
  have h_fun_eq :
      ((fun s ↦ ‖g s‖⁻¹) * fun s ↦ inner ℝ (g s) w) = fun s ↦ inner ℝ (‖g s‖⁻¹ • g s) w := by
    ext s
    simp [real_inner_smul_left]
  rw [h_fun_eq] at h_prod
  change HasDerivAt (fun s ↦ inner ℝ (‖g s‖⁻¹ • g s) w)
    (‖g t‖⁻¹ * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle (g t) w) ^ 2) t
  convert h_prod using 1
  have h_sin := InnerProductGeometry.sin_angle_mul_norm_mul_norm (g t) w
  have h_cs : 0 ≤ inner ℝ (g t) (g t) * inner ℝ w w - inner ℝ (g t) w * inner ℝ (g t) w :=
    sub_nonneg.mpr (real_inner_mul_inner_self_le (g t) w)
  have h_sin_sq :
      (Real.sin (InnerProductGeometry.angle (g t) w) * (‖g t‖ * ‖w‖)) ^ 2 =
        ‖g t‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ (g t) w ^ 2 := by
    rw [h_sin, Real.sq_sqrt h_cs, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  calc
    ‖g t‖⁻¹ * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle (g t) w) ^ 2 =
        (Real.sin (InnerProductGeometry.angle (g t) w) * (‖g t‖ * ‖w‖)) ^ 2 / ‖g t‖ ^ 3 := by
      field_simp [hg_ne]
    _ = (‖g t‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ (g t) w ^ 2) / ‖g t‖ ^ 3 := by
      rw [h_sin_sq]
    _ = -(inner ℝ (g t) w / ‖g t‖) / ‖g t‖ ^ 2 * inner ℝ (g t) w + ‖g t‖⁻¹ * ‖w‖ ^ 2 := by
      field_simp [hg_ne]
      ring

/-- In Euclidean dimension `n ≥ 2`, for any base point `x₀` and nonzero direction `w`, Lebesgue
almost every `x` avoids `x₀` along the entire line `t ↦ (x - x₀) + t • w`. -/
theorem ae_add_smul_ne_zero {n : ℕ} (hn : 2 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, (x - x₀) + t • w ≠ 0 := by
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {w}
  have hL_ne_top : L ≠ ⊤ := by
    intro h_top
    have h_rank : Module.finrank ℝ L = 1 := finrank_span_singleton hw
    rw [h_top, finrank_top, finrank_euclideanSpace_fin] at h_rank
    omega
  have hL_zero : volume (L : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
    Measure.addHaar_submodule volume L hL_ne_top
  have h_trans_zero :
      volume ((fun x : EuclideanSpace ℝ (Fin n) ↦ x + -x₀) ⁻¹' (L : Set _)) = 0 := by
    rw [measure_preimage_add_right, hL_zero]
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) h_trans_zero
  push Not at hx
  obtain ⟨t, ht⟩ := hx
  simp only [Set.mem_preimage, SetLike.mem_coe, L, Submodule.mem_span_singleton]
  refine ⟨-t, ?_⟩
  rw [neg_smul, ← eq_neg_of_add_eq_zero_left ht, sub_eq_add_neg]

end BlindCone

/-! ### Three-observer blind-cone disjointness -/

section ThreeObservers

/-- First canonical Morawetz observer `R e₀` on the sphere of radius `R` in `ℝⁿ` (`n ≥ 2`). -/
@[expose]
noncomputable def morawetzObserver₁ {n : ℕ} (hn : 2 ≤ n) (R : ℝ) : EuclideanSpace ℝ (Fin n) :=
  R • EuclideanSpace.single ⟨0, by omega⟩ 1

/-- Second canonical Morawetz observer `-R e₀` on the sphere of radius `R` in `ℝⁿ` (`n ≥ 2`). -/
@[expose]
noncomputable def morawetzObserver₂ {n : ℕ} (hn : 2 ≤ n) (R : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (-R) • EuclideanSpace.single ⟨0, by omega⟩ 1

/-- Third canonical Morawetz observer `R e₁` on the sphere of radius `R` in `ℝⁿ` (`n ≥ 2`). -/
@[expose]
noncomputable def morawetzObserver₃ {n : ℕ} (hn : 2 ≤ n) (R : ℝ) : EuclideanSpace ℝ (Fin n) :=
  R • EuclideanSpace.single ⟨1, by omega⟩ 1

/-- Canonical small apex half-angle `1 / 20` ensuring disjointness of the three observer blind
cones. -/
@[expose] noncomputable def morawetzApexAngle : ℝ := 1 / 20

/-- Unfolding identity for `morawetzObserver₁`. -/
theorem morawetzObserver₁_def {n : ℕ} (hn : 2 ≤ n) (R : ℝ) :
    morawetzObserver₁ hn R = R • EuclideanSpace.single ⟨0, by omega⟩ 1 :=
  rfl

/-- Unfolding identity for `morawetzObserver₂`. -/
theorem morawetzObserver₂_def {n : ℕ} (hn : 2 ≤ n) (R : ℝ) :
    morawetzObserver₂ hn R = (-R) • EuclideanSpace.single ⟨0, by omega⟩ 1 :=
  rfl

/-- Unfolding identity for `morawetzObserver₃`. -/
theorem morawetzObserver₃_def {n : ℕ} (hn : 2 ≤ n) (R : ℝ) :
    morawetzObserver₃ hn R = R • EuclideanSpace.single ⟨1, by omega⟩ 1 :=
  rfl

/-- Unfolding identity for `morawetzApexAngle`. -/
theorem morawetzApexAngle_def : morawetzApexAngle = 1 / 20 :=
  rfl

/-- The canonical Morawetz apex half-angle is strictly positive. -/
theorem morawetzApexAngle_pos : 0 < morawetzApexAngle := by
  norm_num [morawetzApexAngle]

/-- The canonical Morawetz apex half-angle is strictly less than `π / 2`. -/
theorem morawetzApexAngle_lt_pi_div_two : morawetzApexAngle < Real.pi / 2 := by
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  rw [morawetzApexAngle]
  linarith

/-- The sine of the canonical Morawetz apex half-angle is strictly positive. -/
theorem sin_morawetzApexAngle_pos : 0 < Real.sin morawetzApexAngle :=
  Real.sin_pos_of_pos_of_lt_pi morawetzApexAngle_pos
    (morawetzApexAngle_lt_pi_div_two.trans (by linarith [Real.pi_pos]))

/-- For `R > 0`, the first Morawetz observer lies at norm `R`. -/
theorem norm_morawetzObserver₁ {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    ‖morawetzObserver₁ hn R‖ = R := by
  rw [morawetzObserver₁, norm_smul, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hR, norm_one,
    mul_one]

/-- For `R > 0`, the second Morawetz observer lies at norm `R`. -/
theorem norm_morawetzObserver₂ {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    ‖morawetzObserver₂ hn R‖ = R := by
  rw [morawetzObserver₂, norm_smul, PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_of_pos hR,
    norm_one, mul_one]

/-- For `R > 0`, the third Morawetz observer lies at norm `R`. -/
theorem norm_morawetzObserver₃ {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    ‖morawetzObserver₃ hn R‖ = R := by
  rw [morawetzObserver₃, norm_smul, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hR, norm_one,
    mul_one]

/-- Every open ball `B(x₀, R)` is contained in the intersection of the three doubled balls
`B(x₀ + Oᵢ, 2R)` centered at the shifted Morawetz observers. -/
theorem ball_subset_inter_observer_balls {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Metric.ball x₀ R ⊆
      Metric.ball (x₀ + morawetzObserver₁ hn R) (2 * R) ∩
        Metric.ball (x₀ + morawetzObserver₂ hn R) (2 * R) ∩
        Metric.ball (x₀ + morawetzObserver₃ hn R) (2 * R) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h_sub : ∀ o : EuclideanSpace ℝ (Fin n), ‖o‖ = R → x ∈ Metric.ball (x₀ + o) (2 * R) := by
    intro o ho
    rw [Metric.mem_ball, dist_eq_norm, show x - (x₀ + o) = (x - x₀) - o by abel]
    calc
      ‖(x - x₀) - o‖ ≤ ‖x - x₀‖ + ‖o‖ := norm_sub_le _ _
      _ < R + R := by linarith
      _ = 2 * R := by ring
  exact ⟨⟨h_sub _ (norm_morawetzObserver₁ hn hR), h_sub _ (norm_morawetzObserver₂ hn hR)⟩,
    h_sub _ (norm_morawetzObserver₃ hn hR)⟩

/-- Two-coordinate Cauchy-Schwarz lower bound: for distinct coordinates `i₀ ≠ i₁` on
`EuclideanSpace ℝ (Fin n)`, the squared 2D determinant `(a i₀ * b i₁ - a i₁ * b i₀) ^ 2` is at most
`‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2`. -/
private lemma two_coord_det_sq_le_norm_sq_mul_sub_inner_sq {n : ℕ}
    (a b : EuclideanSpace ℝ (Fin n)) {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁) :
    (a i₀ * b i₁ - a i₁ * b i₀) ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
  let a_rem : EuclideanSpace ℝ (Fin n) := a - a i₀ • e₀ - a i₁ • e₁
  let b_rem : EuclideanSpace ℝ (Fin n) := b - b i₀ • e₀ - b i₁ • e₁
  have he₀₀ : inner ℝ e₀ e₀ = 1 := by simp [e₀]
  have he₁₁ : inner ℝ e₁ e₁ = 1 := by simp [e₁]
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left, hi.symm]
  have he₁₀ : inner ℝ e₁ e₀ = 0 := by rw [real_inner_comm, he₀₁]
  have ha₀ : inner ℝ e₀ a_rem = 0 := by
    simp [a_rem, e₀, e₁, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_left,
      hi.symm]
  have ha₁ : inner ℝ e₁ a_rem = 0 := by
    simp [a_rem, e₀, e₁, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_left, hi]
  have hb₀ : inner ℝ e₀ b_rem = 0 := by
    simp [b_rem, e₀, e₁, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_left,
      hi.symm]
  have hb₁ : inner ℝ e₁ b_rem = 0 := by
    simp [b_rem, e₀, e₁, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_left, hi]
  have ha₀' : inner ℝ a_rem e₀ = 0 := by rw [real_inner_comm, ha₀]
  have ha₁' : inner ℝ a_rem e₁ = 0 := by rw [real_inner_comm, ha₁]
  have hb₀' : inner ℝ b_rem e₀ = 0 := by rw [real_inner_comm, hb₀]
  have hb₁' : inner ℝ b_rem e₁ = 0 := by rw [real_inner_comm, hb₁]
  have ha_eq : a = a i₀ • e₀ + a i₁ • e₁ + a_rem := by simp [a_rem]
  have hb_eq : b = b i₀ • e₀ + b i₁ • e₁ + b_rem := by simp [b_rem]
  have h_norm_a : ‖a‖ ^ 2 = a i₀ ^ 2 + a i₁ ^ 2 + ‖a_rem‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq a_rem]
    conv_lhs => rw [ha_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he₀₀, he₁₁, he₀₁, he₁₀, ha₀, ha₁, ha₀', ha₁']
    ring
  have h_norm_b : ‖b‖ ^ 2 = b i₀ ^ 2 + b i₁ ^ 2 + ‖b_rem‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq b_rem]
    conv_lhs => rw [hb_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he₀₀, he₁₁, he₀₁, he₁₀, hb₀, hb₁, hb₀', hb₁']
    ring
  have h_inner_ab : inner ℝ a b = a i₀ * b i₀ + a i₁ * b i₁ + inner ℝ a_rem b_rem := by
    conv_lhs => rw [ha_eq, hb_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he₀₀, he₁₁, he₀₁, he₁₀, hb₀, hb₁, ha₀', ha₁']
    ring
  obtain ⟨h_cs_lo, h_cs_hi⟩ := abs_le.mp (abs_real_inner_le_norm a_rem b_rem)
  have h_cs_sq : inner ℝ a_rem b_rem ^ 2 ≤ ‖a_rem‖ ^ 2 * ‖b_rem‖ ^ 2 := by
    have h_abs := abs_real_inner_le_norm a_rem b_rem
    nlinarith [sq_abs (inner ℝ a_rem b_rem), norm_nonneg a_rem, norm_nonneg b_rem]
  rw [h_norm_a, h_norm_b, h_inner_ab]
  rcases le_total 0 (a i₀ * b i₀ + a i₁ * b i₁) with h_sign | h_sign
  · nlinarith [sq_nonneg (a i₀ * ‖b_rem‖ - b i₀ * ‖a_rem‖),
      sq_nonneg (a i₁ * ‖b_rem‖ - b i₁ * ‖a_rem‖)]
  · nlinarith [sq_nonneg (a i₀ * ‖b_rem‖ + b i₀ * ‖a_rem‖),
      sq_nonneg (a i₁ * ‖b_rem‖ + b i₁ * ‖a_rem‖)]

/-- If `ξ` lies in the blind cones at `z` of two observers `p` and `q` with apex half-angle `c > 0`,
then the squared sine of the angle between `p - z` and `q - z` is strictly less than `4 c²`. -/
private lemma sin_sq_angle_lt_four_mul_sq_of_mem_blindCone {n : ℕ}
    {p q ξ₀ z ξ : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 < c)
    (hp : ξ ∈ blindCone p ξ₀ z c) (hq : ξ ∈ blindCone q ξ₀ z c) :
    Real.sin (InnerProductGeometry.angle (p - z) (q - z)) ^ 2 < 4 * c ^ 2 := by
  have h_dir : ∀ v : EuclideanSpace ℝ (Fin n),
      InnerProductGeometry.angle (z - v) (ξ - ξ₀) ∉ Set.Icc c (Real.pi - c) →
        ∃ v' : EuclideanSpace ℝ (Fin n),
          (v' = v - z ∨ v' = -(v - z)) ∧ InnerProductGeometry.angle v' (ξ - ξ₀) < c := by
    intro v hv
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with hv | hv
    · refine ⟨-(v - z), Or.inr rfl, ?_⟩
      simpa [neg_sub] using hv
    · refine ⟨v - z, Or.inl rfl, ?_⟩
      have h_neg : InnerProductGeometry.angle (z - v) (ξ - ξ₀) =
          Real.pi - InnerProductGeometry.angle (v - z) (ξ - ξ₀) := by
        rw [show z - v = -(v - z) by abel, InnerProductGeometry.angle_neg_left]
      linarith
  obtain ⟨a', ha'_eq, ha'_lt⟩ := h_dir p hp
  obtain ⟨b', hb'_eq, hb'_lt⟩ := h_dir q hq
  have h_ang_lt : InnerProductGeometry.angle a' b' < 2 * c := by
    calc
      InnerProductGeometry.angle a' b' ≤
          InnerProductGeometry.angle a' (ξ - ξ₀) + InnerProductGeometry.angle (ξ - ξ₀) b' :=
        InnerProductGeometry.angle_le_angle_add_angle _ _ _
      _ = InnerProductGeometry.angle a' (ξ - ξ₀) + InnerProductGeometry.angle b' (ξ - ξ₀) := by
        rw [InnerProductGeometry.angle_comm (ξ - ξ₀) b']
      _ < c + c := add_lt_add ha'_lt hb'_lt
      _ = 2 * c := by ring
  have h_sin_eq :
      Real.sin (InnerProductGeometry.angle (p - z) (q - z)) =
        Real.sin (InnerProductGeometry.angle a' b') := by
    rcases ha'_eq with rfl | rfl <;> rcases hb'_eq with rfl | rfl
    · rfl
    · rw [InnerProductGeometry.angle_neg_right, Real.sin_pi_sub]
    · rw [InnerProductGeometry.angle_neg_left, Real.sin_pi_sub]
    · rw [InnerProductGeometry.angle_neg_neg]
  have h_sin_lt : Real.sin (InnerProductGeometry.angle a' b') < 2 * c :=
    (Real.sin_le (InnerProductGeometry.angle_nonneg a' b')).trans_lt h_ang_lt
  have h_sin_nonneg : 0 ≤ Real.sin (InnerProductGeometry.angle a' b') :=
    InnerProductGeometry.sin_angle_nonneg a' b'
  rw [h_sin_eq]
  nlinarith

/-- For any spatial dimension `n ≥ 2`, positive radius `R`, center `x₀`, velocity `ξ₀`, and point
`x ∈ B(x₀, R)`, the blind cones of apex half-angle `morawetzApexAngle = 1 / 20` with respect to the
three shifted observers `x₀ + morawetzObserverᵢ hn R` have empty intersection. -/
theorem blindCone_inter_three_observers_eq_empty {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    (x₀ ξ₀ : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ R) :
    blindCone (x₀ + morawetzObserver₁ hn R) ξ₀ x morawetzApexAngle ∩
        blindCone (x₀ + morawetzObserver₂ hn R) ξ₀ x morawetzApexAngle ∩
        blindCone (x₀ + morawetzObserver₃ hn R) ξ₀ x morawetzApexAngle = ∅ := by
  ext ξ
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨h₁, h₂⟩, h₃⟩
  let z : EuclideanSpace ℝ (Fin n) := R⁻¹ • (x - x₀)
  have hz_norm : ‖z‖ < 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [ norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_lt_iff₀ hR).mpr (by linarith)
  have hx_eq : x = x₀ + R • z := by
    simp [z, smul_smul, mul_inv_cancel₀ hR.ne']
  have h_scale₁ : morawetzObserver₁ hn R = R • morawetzObserver₁ hn 1 := by
    simp [morawetzObserver₁, one_smul]
  have h_scale₂ : morawetzObserver₂ hn R = R • morawetzObserver₂ hn 1 := by
    simp [morawetzObserver₂]
  have h_scale₃ : morawetzObserver₃ hn R = R • morawetzObserver₃ hn 1 := by
    simp [morawetzObserver₃, one_smul]
  rw [hx_eq, h_scale₁, blindCone_add_left, blindCone_smul_pos _ _ _ _ hR] at h₁
  rw [hx_eq, h_scale₂, blindCone_add_left, blindCone_smul_pos _ _ _ _ hR] at h₂
  rw [hx_eq, h_scale₃, blindCone_add_left, blindCone_smul_pos _ _ _ _ hR] at h₃
  let o₁ := morawetzObserver₁ hn 1
  let o₂ := morawetzObserver₂ hn 1
  let o₃ := morawetzObserver₃ hn 1
  let v₁ := o₁ - z
  let v₂ := o₂ - z
  let v₃ := o₃ - z
  have hv_norm : ∀ o : EuclideanSpace ℝ (Fin n), ‖o‖ = 1 → ‖o - z‖ < 2 := by
    intro o ho
    calc
      ‖o - z‖ ≤ ‖o‖ + ‖z‖ := norm_sub_le o z
      _ < 1 + 1 := by linarith
      _ = 2 := by norm_num
  have hv₁_lt : ‖v₁‖ < 2 := hv_norm o₁ (norm_morawetzObserver₁ hn zero_lt_one)
  have hv₂_lt : ‖v₂‖ < 2 := hv_norm o₂ (norm_morawetzObserver₂ hn zero_lt_one)
  have hv₃_lt : ‖v₃‖ < 2 := hv_norm o₃ (norm_morawetzObserver₃ hn zero_lt_one)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h_eq
    exact Nat.zero_ne_one (congrArg Fin.val h_eq)
  let d₁₂ : ℝ := v₁ i₀ * v₂ i₁ - v₁ i₁ * v₂ i₀
  let d₂₃ : ℝ := v₂ i₀ * v₃ i₁ - v₂ i₁ * v₃ i₀
  let d₃₁ : ℝ := v₃ i₀ * v₁ i₁ - v₃ i₁ * v₁ i₀
  have hd_sum : d₁₂ + d₂₃ + d₃₁ = -2 := by
    have hv₁₀ : v₁ i₀ = 1 - z i₀ := by simp [v₁, o₁, morawetzObserver₁, i₀]
    have hv₁₁ : v₁ i₁ = -z i₁ := by simp [v₁, o₁, morawetzObserver₁, i₁]
    have hv₂₀ : v₂ i₀ = -1 - z i₀ := by simp [v₂, o₂, morawetzObserver₂, i₀]
    have hv₂₁ : v₂ i₁ = -z i₁ := by simp [v₂, o₂, morawetzObserver₂, i₁]
    have hv₃₀ : v₃ i₀ = -z i₀ := by simp [v₃, o₃, morawetzObserver₃, i₀]
    have hv₃₁ : v₃ i₁ = 1 - z i₁ := by simp [v₃, o₃, morawetzObserver₃, i₁]
    dsimp [d₁₂, d₂₃, d₃₁]
    rw [hv₁₀, hv₁₁, hv₂₀, hv₂₁, hv₃₀, hv₃₁]
    ring
  have h_pair_contra : ∀ a b : EuclideanSpace ℝ (Fin n),
      ‖a‖ < 2 → ‖b‖ < 2 →
      Real.sin (InnerProductGeometry.angle a b) ^ 2 < 4 * morawetzApexAngle ^ 2 →
      (a i₀ * b i₁ - a i₁ * b i₀) ^ 2 < 4 / 9 := by
    intro a b ha hb h_sin
    have h_det := two_coord_det_sq_le_norm_sq_mul_sub_inner_sq a b hi₀₁
    have h_sin_id := InnerProductGeometry.sin_angle_mul_norm_mul_norm a b
    have h_cs : 0 ≤ inner ℝ a a * inner ℝ b b - inner ℝ a b * inner ℝ a b := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have h_abs := abs_real_inner_le_norm a b
      nlinarith [sq_abs (inner ℝ a b)]
    have h_lag :
        (Real.sin (InnerProductGeometry.angle a b) * (‖a‖ * ‖b‖)) ^ 2 =
          ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2 := by
      rw [h_sin_id, Real.sq_sqrt h_cs, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have ha_sq : ‖a‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg a]
    have hb_sq : ‖b‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg b]
    have h_prod_le : ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤ 16 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
    have h_apex : 4 * morawetzApexAngle ^ 2 = 1 / 100 := by norm_num [morawetzApexAngle]
    rw [h_apex] at h_sin
    nlinarith [sq_nonneg (Real.sin (InnerProductGeometry.angle a b))]
  have hd₁₂_lt : d₁₂ ^ 2 < 4 / 9 :=
    h_pair_contra v₁ v₂ hv₁_lt hv₂_lt
      (sin_sq_angle_lt_four_mul_sq_of_mem_blindCone morawetzApexAngle_pos h₁ h₂)
  have hd₂₃_lt : d₂₃ ^ 2 < 4 / 9 :=
    h_pair_contra v₂ v₃ hv₂_lt hv₃_lt
      (sin_sq_angle_lt_four_mul_sq_of_mem_blindCone morawetzApexAngle_pos h₂ h₃)
  have hd₃₁_lt : d₃₁ ^ 2 < 4 / 9 :=
    h_pair_contra v₃ v₁ hv₃_lt hv₁_lt
      (sin_sq_angle_lt_four_mul_sq_of_mem_blindCone morawetzApexAngle_pos h₃ h₁)
  nlinarith [sq_nonneg (d₁₂ + 2 / 3), sq_nonneg (d₂₃ + 2 / 3), sq_nonneg (d₃₁ + 2 / 3)]

/-- Pointwise covering inequality by the indicator functions of the three observer blind-cone
complements for every spatial point `x ∈ B(x₀, R)` and every velocity `ξ`. -/
theorem one_le_sum_compl_blindCone_indicator {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball x₀ R)
    (ξ₀ ξ : EuclideanSpace ℝ (Fin n)) :
    (1 : ℝ) ≤
      (blindCone (x₀ + morawetzObserver₁ hn R) ξ₀ x morawetzApexAngle)ᶜ.indicator 1 ξ +
        (blindCone (x₀ + morawetzObserver₂ hn R) ξ₀ x morawetzApexAngle)ᶜ.indicator 1 ξ +
        (blindCone (x₀ + morawetzObserver₃ hn R) ξ₀ x morawetzApexAngle)ᶜ.indicator 1 ξ := by
  let c₁ := blindCone (x₀ + morawetzObserver₁ hn R) ξ₀ x morawetzApexAngle
  let c₂ := blindCone (x₀ + morawetzObserver₂ hn R) ξ₀ x morawetzApexAngle
  let c₃ := blindCone (x₀ + morawetzObserver₃ hn R) ξ₀ x morawetzApexAngle
  have h_empty : c₁ ∩ c₂ ∩ c₃ = ∅ :=
    blindCone_inter_three_observers_eq_empty hn hR x₀ ξ₀ hx
  have h_nonneg₁ : 0 ≤ c₁ᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) ξ :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ξ
  have h_nonneg₂ : 0 ≤ c₂ᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) ξ :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ξ
  have h_nonneg₃ : 0 ≤ c₃ᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) ξ :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ξ
  by_cases h₁ : ξ ∈ c₁
  · by_cases h₂ : ξ ∈ c₂
    · have h₃ : ξ ∈ c₃ᶜ := by
        intro h₃_in
        have h_mem : ξ ∈ c₁ ∩ c₂ ∩ c₃ := ⟨⟨h₁, h₂⟩, h₃_in⟩
        rw [h_empty] at h_mem
        exact h_mem
      have h_eq : c₃ᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) ξ = 1 :=
        Set.indicator_of_mem h₃ 1
      linarith
    · have h_eq : c₂ᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) ξ = 1 :=
        Set.indicator_of_mem h₂ 1
      linarith
  · have h_eq : c₁ᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) ξ = 1 :=
      Set.indicator_of_mem h₁ 1
    linarith

end ThreeObservers

/-! ### Punctured blind cones and two-particle phase-space partition -/

section PuncturedBlindCone

/-- The punctured blind cone at spatial point `x` relative to an observer at `x₀` moving with
velocity `ξ₀`, adjoining the open ball `B(ξ₀, v)` of nearby velocities to the blind cone of apex
half-angle `c`. -/
@[expose] noncomputable def puncturedBlindCone {n : ℕ} (x₀ ξ₀ x : EuclideanSpace ℝ (Fin n))
    (c v : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  blindCone x₀ ξ₀ x c ∪ Metric.ball ξ₀ v

/-- Unfolding identity for `puncturedBlindCone`. -/
theorem puncturedBlindCone_def {n : ℕ} (x₀ ξ₀ x : EuclideanSpace ℝ (Fin n)) (c v : ℝ) :
    puncturedBlindCone x₀ ξ₀ x c v = blindCone x₀ ξ₀ x c ∪ Metric.ball ξ₀ v :=
  rfl

@[simp, grind =]
theorem mem_puncturedBlindCone {n : ℕ} {x₀ ξ₀ x ξ : EuclideanSpace ℝ (Fin n)} {c v : ℝ} :
    ξ ∈ puncturedBlindCone x₀ ξ₀ x c v ↔
      ξ ∈ blindCone x₀ ξ₀ x c ∨ ξ ∈ Metric.ball ξ₀ v :=
  Iff.rfl

/-- Complement membership characterization for `puncturedBlindCone`. -/
theorem not_mem_puncturedBlindCone {n : ℕ} {x₀ ξ₀ x ξ : EuclideanSpace ℝ (Fin n)} {c v : ℝ} :
    ξ ∉ puncturedBlindCone x₀ ξ₀ x c v ↔
      ξ ∉ blindCone x₀ ξ₀ x c ∧ ξ ∉ Metric.ball ξ₀ v :=
  not_or

/-- Every punctured blind cone is Borel measurable. -/
theorem measurableSet_puncturedBlindCone {n : ℕ} (x₀ ξ₀ x : EuclideanSpace ℝ (Fin n)) (c v : ℝ) :
    MeasurableSet (puncturedBlindCone x₀ ξ₀ x c v) :=
  (measurableSet_blindCone x₀ ξ₀ x c).union Metric.isOpen_ball.measurableSet

/-- The two-particle phase-space bundle `Γ(c, v)` of pairs `((x₀, ξ₀), (x, ξ))` in which `ξ` lies
inside the punctured blind cone `K_{x₀, ξ₀}(x, c, v)`. -/
@[expose] noncomputable def puncturedBlindConeBundle {n : ℕ} (c v : ℝ) :
    Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {q | q.2.2 ∈ puncturedBlindCone q.1.1 q.1.2 q.2.1 c v}

/-- Unfolding identity for `puncturedBlindConeBundle`. -/
theorem puncturedBlindConeBundle_def {n : ℕ} (c v : ℝ) :
    puncturedBlindConeBundle (n := n) c v =
      {q | q.2.2 ∈ puncturedBlindCone q.1.1 q.1.2 q.2.1 c v} :=
  rfl

@[simp, grind =]
theorem mem_puncturedBlindConeBundle {n : ℕ} {c v : ℝ}
    {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    q ∈ puncturedBlindConeBundle c v ↔ q.2.2 ∈ puncturedBlindCone q.1.1 q.1.2 q.2.1 c v :=
  Iff.rfl

/-- The two-particle punctured blind cone bundle is Borel measurable. -/
theorem measurableSet_puncturedBlindConeBundle {n : ℕ} (c v : ℝ) :
    MeasurableSet (puncturedBlindConeBundle (n := n) c v) := by
  have h_cone : MeasurableSet
      {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
        InnerProductGeometry.angle (q.2.1 - q.1.1) (q.2.2 - q.1.2) ∉
          Set.Icc c (Real.pi - c)} := by
    have h_meas := measurable_angle_of_measurable
      (f := fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ q.2.1 - q.1.1)
      (g := fun q ↦ q.2.2 - q.1.2)
      (measurable_snd.fst.sub measurable_fst.fst)
      (measurable_snd.snd.sub measurable_fst.snd)
    exact h_meas isClosed_Icc.measurableSet.compl
  have h_ball : MeasurableSet
      {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
        q.2.2 ∈ Metric.ball q.1.2 v} := by
    simp only [Metric.mem_ball]
    exact (isOpen_lt (continuous_snd.snd.dist continuous_fst.snd) continuous_const).measurableSet
  exact h_cone.union h_ball

/-- The near-complement set `M_R(c, v)` of two-particle phase-space configurations outside the
punctured blind cone with spatial separation `‖x - x₀‖ ≤ R`. -/
@[expose] noncomputable def nearComplementSet {n : ℕ} (R c v : ℝ) :
    Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {q | q.2.2 ∉ puncturedBlindCone q.1.1 q.1.2 q.2.1 c v ∧ ‖q.2.1 - q.1.1‖ ≤ R}

/-- Unfolding identity for `nearComplementSet`. -/
theorem nearComplementSet_def {n : ℕ} (R c v : ℝ) :
    nearComplementSet (n := n) R c v =
      {q | q.2.2 ∉ puncturedBlindCone q.1.1 q.1.2 q.2.1 c v ∧ ‖q.2.1 - q.1.1‖ ≤ R} :=
  rfl

@[simp, grind =]
theorem mem_nearComplementSet {n : ℕ} {R c v : ℝ}
    {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    q ∈ nearComplementSet R c v ↔
      q.2.2 ∉ puncturedBlindCone q.1.1 q.1.2 q.2.1 c v ∧ ‖q.2.1 - q.1.1‖ ≤ R :=
  Iff.rfl

/-- The near-complement set `nearComplementSet` is Borel measurable. -/
theorem measurableSet_nearComplementSet {n : ℕ} (R c v : ℝ) :
    MeasurableSet (nearComplementSet (n := n) R c v) := by
  have h_le : MeasurableSet
      {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
        ‖q.2.1 - q.1.1‖ ≤ R} :=
    (isClosed_le (continuous_snd.fst.sub continuous_fst.fst).norm continuous_const).measurableSet
  exact (measurableSet_puncturedBlindConeBundle c v).compl.inter h_le

/-- The far-complement set `N_R(c, v)` of two-particle phase-space configurations outside the
punctured blind cone with spatial separation `R < ‖x - x₀‖`. -/
@[expose] noncomputable def farComplementSet {n : ℕ} (R c v : ℝ) :
    Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {q | q.2.2 ∉ puncturedBlindCone q.1.1 q.1.2 q.2.1 c v ∧ R < ‖q.2.1 - q.1.1‖}

/-- Unfolding identity for `farComplementSet`. -/
theorem farComplementSet_def {n : ℕ} (R c v : ℝ) :
    farComplementSet (n := n) R c v =
      {q | q.2.2 ∉ puncturedBlindCone q.1.1 q.1.2 q.2.1 c v ∧ R < ‖q.2.1 - q.1.1‖} :=
  rfl

@[simp, grind =]
theorem mem_farComplementSet {n : ℕ} {R c v : ℝ}
    {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    q ∈ farComplementSet R c v ↔
      q.2.2 ∉ puncturedBlindCone q.1.1 q.1.2 q.2.1 c v ∧ R < ‖q.2.1 - q.1.1‖ :=
  Iff.rfl

/-- The far-complement set `farComplementSet` is Borel measurable. -/
theorem measurableSet_farComplementSet {n : ℕ} (R c v : ℝ) :
    MeasurableSet (farComplementSet (n := n) R c v) := by
  have h_gt : MeasurableSet
      {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
        R < ‖q.2.1 - q.1.1‖} :=
    (isOpen_lt continuous_const (continuous_snd.fst.sub continuous_fst.fst).norm).measurableSet
  exact (measurableSet_puncturedBlindConeBundle c v).compl.inter h_gt

/-- The punctured blind cone bundle and the near-complement set are disjoint. -/
theorem disjoint_puncturedBlindConeBundle_nearComplementSet {n : ℕ} (R c v : ℝ) :
    Disjoint (puncturedBlindConeBundle (n := n) c v) (nearComplementSet R c v) := by
  rw [Set.disjoint_left]
  intro q h₁ h₂
  exact h₂.1 h₁

/-- The punctured blind cone bundle and the far-complement set are disjoint. -/
theorem disjoint_puncturedBlindConeBundle_farComplementSet {n : ℕ} (R c v : ℝ) :
    Disjoint (puncturedBlindConeBundle (n := n) c v) (farComplementSet R c v) := by
  rw [Set.disjoint_left]
  intro q h₁ h₂
  exact h₂.1 h₁

/-- The near-complement and far-complement sets are disjoint. -/
theorem disjoint_nearComplementSet_farComplementSet {n : ℕ} (R c v : ℝ) :
    Disjoint (nearComplementSet (n := n) R c v) (farComplementSet R c v) := by
  rw [Set.disjoint_left]
  intro q h₁ h₂
  exact not_lt_of_ge h₁.2 h₂.2

/-- The punctured blind cone bundle together with its near and far complements partitions the full
two-particle phase space. -/
theorem puncturedBlindConeBundle_union_near_union_far {n : ℕ} (R c v : ℝ) :
    puncturedBlindConeBundle (n := n) c v ∪ nearComplementSet R c v ∪ farComplementSet R c v =
      Set.univ := by
  ext q
  simp only [Set.mem_union, mem_puncturedBlindConeBundle, mem_nearComplementSet,
    mem_farComplementSet, Set.mem_univ, iff_true]
  by_cases hq : q.2.2 ∈ puncturedBlindCone q.1.1 q.1.2 q.2.1 c v
  · exact Or.inl (Or.inl hq)
  · rcases le_or_gt ‖q.2.1 - q.1.1‖ R with hR | hR
    · exact Or.inl (Or.inr ⟨hq, hR⟩)
    · exact Or.inr ⟨hq, hR⟩

/-- Every configuration in `nearComplementSet R c v` has relative velocity norm at least `v`. -/
theorem norm_vel_sub_ge_of_mem_nearComplementSet {n : ℕ} {R c v : ℝ}
    {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hq : q ∈ nearComplementSet R c v) :
    v ≤ ‖q.2.2 - q.1.2‖ := by
  have h_not_ball : q.2.2 ∉ Metric.ball q.1.2 v := (not_mem_puncturedBlindCone.mp hq.1).2
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at h_not_ball
  exact h_not_ball

/-- For `c ∈ (0, π / 2]`, `1 - cos c` is strictly positive. -/
theorem one_sub_cos_pos {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ Real.pi / 2) :
    0 < 1 - Real.cos c := by
  have h_lt : Real.cos c < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hc₀.le, by linarith⟩ hc₀
  rw [Real.cos_zero] at h_lt
  linarith

/-- On `farComplementSet R c v`, the relative angular integrand
`‖x - x₀‖ ‖ξ - ξ₀‖ - ⟪x - x₀, ξ - ξ₀⟫` is bounded below by `R v (1 - cos c)`. -/
theorem farComplementSet_angular_lower_bound {n : ℕ} {R c v : ℝ} (hc₀ : 0 < c)
    (hc₁ : c ≤ Real.pi / 2) (hv : 0 < v) (hR : 0 < R)
    {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hq : q ∈ farComplementSet R c v) :
    R * v * (1 - Real.cos c) ≤
      ‖q.2.1 - q.1.1‖ * ‖q.2.2 - q.1.2‖ - inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2) := by
  obtain ⟨h_not_pbc, hR_lt⟩ := hq
  obtain ⟨h_not_cone, h_not_ball⟩ := not_mem_puncturedBlindCone.mp h_not_pbc
  obtain ⟨h_ang_lo, _⟩ := not_mem_blindCone.mp h_not_cone
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at h_not_ball
  set u := q.2.1 - q.1.1
  set w := q.2.2 - q.1.2
  have h_cos_le : Real.cos (InnerProductGeometry.angle u w) ≤ Real.cos c :=
    Real.strictAntiOn_cos.antitoneOn ⟨hc₀.le, by linarith⟩
      ⟨InnerProductGeometry.angle_nonneg u w, InnerProductGeometry.angle_le_pi u w⟩ h_ang_lo
  have h_one_sub_pos : 0 ≤ 1 - Real.cos c := (one_sub_cos_pos hc₀ hc₁).le
  have h_prod_le : R * v ≤ ‖u‖ * ‖w‖ :=
    mul_le_mul hR_lt.le h_not_ball hv.le (hR.trans hR_lt).le
  have h_id :
      ‖u‖ * ‖w‖ - inner ℝ u w =
        ‖u‖ * ‖w‖ * (1 - Real.cos (InnerProductGeometry.angle u w)) := by
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm u w]
    ring
  rw [h_id]
  exact mul_le_mul h_prod_le (by linarith) h_one_sub_pos
    (mul_nonneg (norm_nonneg u) (norm_nonneg w))

/-- Non-vacuity and non-tautology benchmark: in dimension `n ≥ 2`, for `0 < c < π / 2` and `v > 0`,
the punctured blind cone at `e₀` relative to an idle observer at the origin is a strict subset of
velocity space. -/
theorem puncturedBlindCone_ne_univ {n : ℕ} (hn : 2 ≤ n) {c v : ℝ} (hc₀ : 0 < c)
    (hc₁ : c < Real.pi / 2) (hv : 0 < v) :
    puncturedBlindCone (0 : EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace.single ⟨0, by omega⟩ 1) c v ≠ Set.univ := by
  intro h_univ
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h_eq
    exact Nat.zero_ne_one (congrArg Fin.val h_eq)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
  let ξ : EuclideanSpace ℝ (Fin n) := (v * Real.cos c) • e₀ + (v * Real.sin c) • e₁
  have h_mem : ξ ∈ puncturedBlindCone 0 0 e₀ c v := by
    rw [h_univ]
    trivial
  have he₀₀ : inner ℝ e₀ e₀ = 1 := by simp [e₀]
  have he₁₁ : inner ℝ e₁ e₁ = 1 := by simp [e₁]
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left, hi₀₁.symm]
  have he₁₀ : inner ℝ e₁ e₀ = 0 := by rw [real_inner_comm, he₀₁]
  have hξ_sq : ‖ξ‖ ^ 2 = v ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [ξ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he₀₀, he₁₁, he₀₁, he₁₀]
    calc
      _ = v ^ 2 * (Real.cos c ^ 2 + Real.sin c ^ 2) := by ring
      _ = v ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hξ_norm : ‖ξ‖ = v := by
    have h_sqrt := congrArg Real.sqrt hξ_sq
    rwa [Real.sqrt_sq (norm_nonneg ξ), Real.sqrt_sq hv.le] at h_sqrt
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have h_inn : inner ℝ e₀ ξ = v * Real.cos c := by
    simp [ξ, inner_add_right, inner_smul_right, he₀₁, he₀_norm]
  have h_ang : InnerProductGeometry.angle (e₀ - 0) (ξ - 0) = c := by
    rw [sub_zero, sub_zero, InnerProductGeometry.angle, h_inn, he₀_norm, hξ_norm, one_mul,
      mul_div_cancel_left₀ _ hv.ne']
    exact Real.arccos_cos hc₀.le (by linarith)
  rcases h_mem with h_cone | h_ball
  · rw [mem_blindCone, h_ang, Set.mem_Icc] at h_cone
    exact h_cone ⟨le_refl c, by linarith⟩
  · rw [Metric.mem_ball, dist_zero_right, hξ_norm] at h_ball
    exact lt_irrefl v h_ball

end PuncturedBlindCone

end Papers.arxiv_2109_05004
