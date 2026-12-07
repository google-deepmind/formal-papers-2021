module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hermann Karcher, Ekkehard-H. Tjaden,
   "ccc-Autoevolutes", arXiv:2102.00832 (v2), https://arxiv.org/abs/2102.00832. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_00832.SymmetryClosure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Symmetry-Normal Concurrency and Dihedral Closure of ccc-Autoevolutes

This module formalizes the symmetry-normal line geometry, coplanarity equivalence, automatic
global concurrency, and dihedral rational-angle closure theorems from Hermann Karcher and
Ekkehard-H. Tjaden, *ccc-Autoevolutes*, `arXiv:2102.00832v2`, under standard Lean axioms:

1. **Symmetry-normal lines, coplanarity, and automatic global concurrency**: `symmetryNormalLine`
   defines the symmetry-normal lines $L_n = c(t_n^*) + \mathbb{R} N(t_n^*)$, proves equivariance
   $g(L_n) = L_{n+1}$ and $S_n(L_m) = L_{2n - m}$, characterizes global coplanarity of all $L_n$ by
   the scalar triple product of $L_0$ and $L_1$, and proves automatic global concurrency both for
   non-parallel coplanar neighbours (unique common intersection fixed by $g$ and $W_\pi$) and
   unconditionally for bounded (in particular periodic) curves with coplanar symmetry normals.
2. **Rational-angle closure and odd-$n$/even-$k$ `ccc`-autoevolutes**: from the dihedral rotation
   formula for pairs of $180^\circ$ line reflections, we deduce periodic closure for arbitrary
   rational angles between $L_0$ and $L_1$ and the headline odd-$n$/even-$k$ `ccc`-autoevolute
   theorem in both the quarter-symmetry form and the neighbouring symmetry-normal form.

## Main declarations

- `Papers.«arxiv-2102.00832».symmetryNormalLine`,
  `Papers.«arxiv-2102.00832».coplanar_symmetryNormalLine_iff_tripleProduct3_eq_zero`,
  `Papers.«arxiv-2102.00832».existsUnique_mem_symmetryNormalLine_of_coplanar`,
  `Papers.«arxiv-2102.00832».nonempty_iInter_symmetryNormalLine_of_isBounded`,
  `Papers.«arxiv-2102.00832».nonempty_iInter_symmetryNormalLine_of_periodic`: symmetry-normal
  lines, neighbouring-to-global coplanarity equivalence, and automatic global concurrency.
- `Papers.«arxiv-2102.00832».iterate_rotPiAround_comp_basis`,
  `Papers.«arxiv-2102.00832».periodic_modifiedFrenetCurve_of_rationalAngle`,
  `Papers.«arxiv-2102.00832».isCccAutoevolute_modifiedFrenetCurve_of_quarterSymmetry`,
  `Papers.«arxiv-2102.00832».isCccAutoevolute_modifiedFrenetCurve_of_symmetryNormalAngle`:
  rational-angle closure and odd-$n$/even-$k$ `ccc`-autoevolute theorems.

## Source correspondence

- `autoevolute3.tex`, lines 178–185 (problem a): `symmetryNormalLine`,
  `image_symmetryNormalRot_symmetryNormalLine`, `image_halfPeriodMap_symmetryNormalLine`,
  `coplanar_symmetryNormalLine_iff_tripleProduct3_eq_zero`,
  `existsUnique_mem_symmetryNormalLine_of_coplanar`,
  `nonempty_iInter_symmetryNormalLine_of_isBounded`,
  `nonempty_iInter_symmetryNormalLine_of_periodic`.
- `autoevolute3.tex`, lines 67–68, 186–188, 222–223 (problem b and Figure 1):
  `iterate_rotPiAround_comp_basis`, `periodic_modifiedFrenetCurve_of_rationalAngle`,
  `isCccAutoevolute_modifiedFrenetCurve_of_quarterSymmetry`,
  `isCccAutoevolute_modifiedFrenetCurve_of_symmetryNormalAngle`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function InnerProductGeometry Set Topology
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2102_00832

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 4: Symmetry-Normal Lines, Coplanarity, and Automatic Global Concurrency -/

/-- The $n$-th **symmetry-normal line** $L_n = \{c(t_n^*) + r N_c(t_n^*) \mid r \in \mathbb{R}\}$
of a space curve $c : \mathbb{R} \to \mathbb{R}^3$ ($n \in \mathbb{Z}$). -/
def symmetryNormalLine (c : ℝ → ℝ³) (n : ℤ) : Set ℝ³ :=
  {x | ∃ r : ℝ, x = c (symmetryParam n) + r • principalNormal c (symmetryParam n)}

/-- Definitional unfolding of `symmetryNormalLine`. -/
lemma symmetryNormalLine_def (c : ℝ → ℝ³) (n : ℤ) :
    symmetryNormalLine c n =
      {x | ∃ r : ℝ, x = c (symmetryParam n) + r • principalNormal c (symmetryParam n)} :=
  rfl

/-- Membership characterization for `symmetryNormalLine`. -/
@[simp, grind =]
lemma mem_symmetryNormalLine_iff (c : ℝ → ℝ³) (n : ℤ) (x : ℝ³) :
    x ∈ symmetryNormalLine c n ↔
      ∃ r : ℝ, x = c (symmetryParam n) + r • principalNormal c (symmetryParam n) :=
  Iff.rfl

/-- `c (symmetryParam n)` lies on `symmetryNormalLine c n`. -/
theorem self_mem_symmetryNormalLine (c : ℝ → ℝ³) (n : ℤ) :
    c (symmetryParam n) ∈ symmetryNormalLine c n :=
  ⟨0, by simp⟩

/-- Whenever $\kappa_c(t_n^*) = \kappa$, `midpointCurve c (symmetryParam n)` lies on
`symmetryNormalLine c n`. -/
theorem midpointCurve_mem_symmetryNormalLine {c : ℝ → ℝ³} {n : ℤ} {κ : ℝ}
    (hκ : frenetCurvature c (symmetryParam n) = κ) :
    midpointCurve c (symmetryParam n) ∈ symmetryNormalLine c n :=
  ⟨(2 * κ)⁻¹, midpointCurve_eq_add_smul_principalNormal hκ⟩

private lemma mem_symmetryNormalLine_iff_midpoint {c : ℝ → ℝ³} {n : ℤ} {κ : ℝ}
    (hκ : frenetCurvature c (symmetryParam n) = κ) (x : ℝ³) :
    x ∈ symmetryNormalLine c n ↔
      ∃ r : ℝ, x = midpointCurve c (symmetryParam n) + r • principalNormal c (symmetryParam n) := by
  rw [mem_symmetryNormalLine_iff, midpointCurve_eq_add_smul_principalNormal hκ]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r - (2 * κ)⁻¹, by rw [sub_smul]; abel⟩
  · rintro ⟨r, rfl⟩
    exact ⟨(2 * κ)⁻¹ + r, by rw [add_smul, add_assoc]⟩

private lemma symmetryNormalRot_eq_self_iff {p₀ u x : ℝ³} (hu : ‖u‖ = 1) :
    symmetryNormalRot p₀ u x = x ↔ ∃ r : ℝ, x = p₀ + r • u := by
  constructor
  · intro hfix
    rw [symmetryNormalRot_apply_of_norm_eq_one p₀ hu] at hfix
    refine ⟨⟪u, x - p₀⟫, ?_⟩
    have h1 : (2 * ⟪u, x - p₀⟫) • u - (x - p₀) = x - p₀ := by
      calc
        (2 * ⟪u, x - p₀⟫) • u - (x - p₀)
          = (p₀ + ((2 * ⟪u, x - p₀⟫) • u - (x - p₀))) - p₀ := by abel
        _ = x - p₀ := by rw [hfix]
    have htwo : (2 : ℝ) • (x - p₀) = (2 * ⟪u, x - p₀⟫) • u := by
      calc
        (2 : ℝ) • (x - p₀) = (x - p₀) + (x - p₀) := two_smul ℝ (x - p₀)
        _ = ((2 * ⟪u, x - p₀⟫) • u - (x - p₀)) + (x - p₀) := by nth_rw 1 [← h1]
        _ = (2 * ⟪u, x - p₀⟫) • u := sub_add_cancel _ _
    have hsmul : x - p₀ = ⟪u, x - p₀⟫ • u := by
      have hdiv := congrArg (fun z : ℝ³ ↦ (2 : ℝ)⁻¹ • z) htwo
      have hc : (2 : ℝ)⁻¹ * (2 * ⟪u, x - p₀⟫) = ⟪u, x - p₀⟫ := by ring
      simpa [smul_smul, hc] using hdiv
    rw [← hsmul, add_sub_cancel]
  · rintro ⟨r, rfl⟩
    exact symmetryNormalRot_axis_point p₀ u r

private lemma orthonormal_pair_frame {u v : ℝ³} (hu : ‖u‖ = 1) (_hv : ‖v‖ = 1)
    (hcr : cross3 u v ≠ 0) :
    let v₂ := ‖v - ⟪u, v⟫ • u‖⁻¹ • (v - ⟪u, v⟫ • u)
    v - ⟪u, v⟫ • u ≠ 0 ∧ ‖v₂‖ = 1 ∧ ⟪u, v₂⟫ = 0 ∧ IsRightHandedFrame3 u v₂ (cross3 u v₂) ∧
      cross3 u v₂ = ‖v - ⟪u, v⟫ • u‖⁻¹ • cross3 u v ∧
      v = ⟪u, v⟫ • u + ‖v - ⟪u, v⟫ • u‖ • v₂ := by
  intro v₂
  have hv2_ne : v - ⟪u, v⟫ • u ≠ 0 := by
    intro hz
    apply hcr
    rw [sub_eq_zero.mp hz, cross3_smul_right, cross3_self, smul_zero]
  have hv2_norm : ‖v₂‖ = 1 := by
    dsimp [v₂]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv2_ne)
  have huv2 : ⟪u, v₂⟫ = 0 := by
    dsimp [v₂]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu, one_pow, mul_one, sub_self, mul_zero]
  have hfr : IsRightHandedFrame3 u v₂ (cross3 u v₂) :=
    (isRightHandedFrame3_iff _ _ _).mpr ⟨hu, hv2_norm, huv2, rfl⟩
  have hcr_e : cross3 u v₂ = ‖v - ⟪u, v⟫ • u‖⁻¹ • cross3 u v := by
    dsimp [v₂]
    rw [cross3_smul_right, cross3_sub_right, cross3_smul_right, cross3_self, smul_zero, sub_zero]
  have hv_exp : v = ⟪u, v⟫ • u + ‖v - ⟪u, v⟫ • u‖ • v₂ := by
    have h1 : v - ⟪u, v⟫ • u = ‖v - ⟪u, v⟫ • u‖ • v₂ := by
      dsimp [v₂]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv2_ne), one_smul]
    rw [← h1]
    abel
  exact ⟨hv2_ne, hv2_norm, huv2, hfr, hcr_e, hv_exp⟩

private lemma exists_line_intersection_of_coplanar {m₀ m₁ u v : ℝ³} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hcopl : tripleProduct3 (m₁ - m₀) u v = 0) (hcr : cross3 u v ≠ 0) :
    ∃ s₀ s₁ : ℝ, m₀ + s₀ • u = m₁ + s₁ • v := by
  let v₂ := ‖v - ⟪u, v⟫ • u‖⁻¹ • (v - ⟪u, v⟫ • u)
  obtain ⟨hv2_ne, _, _, hfr, hcr_e, hv_exp⟩ := orthonormal_pair_frame hu hv hcr
  change v - ⟪u, v⟫ • u ≠ 0 at hv2_ne
  change cross3 u v₂ = ‖v - ⟪u, v⟫ • u‖⁻¹ • cross3 u v at hcr_e
  change v = ⟪u, v⟫ • u + ‖v - ⟪u, v⟫ • u‖ • v₂ at hv_exp
  have hdiff_orth : ⟪cross3 u v₂, m₁ - m₀⟫ = 0 := by
    have hcomm : ⟪cross3 u v, m₁ - m₀⟫ = ⟪m₁ - m₀, cross3 u v⟫ := real_inner_comm _ _
    rw [hcr_e, real_inner_smul_left, hcomm, ← tripleProduct3_def, hcopl, mul_zero]
  have hdiff_exp : m₁ - m₀ = ⟪u, m₁ - m₀⟫ • u + ⟪v₂, m₁ - m₀⟫ • v₂ := by
    have h := hfr.eq_inner_smul_add (m₁ - m₀)
    change m₁ - m₀ = ⟪u, m₁ - m₀⟫ • u + ⟪v₂, m₁ - m₀⟫ • v₂ +
      ⟪cross3 u v₂, m₁ - m₀⟫ • cross3 u v₂ at h
    rw [hdiff_orth, zero_smul, add_zero] at h
    exact h
  let s₁ := -⟪v₂, m₁ - m₀⟫ / ‖v - ⟪u, v⟫ • u‖
  let s₀ := ⟪u, m₁ - m₀⟫ + s₁ * ⟪u, v⟫
  refine ⟨s₀, s₁, ?_⟩
  have hm1_eq : m₁ = m₀ + (⟪u, m₁ - m₀⟫ • u + ⟪v₂, m₁ - m₀⟫ • v₂) := by
    rw [← hdiff_exp]; abel
  have hcancel : ⟪v₂, m₁ - m₀⟫ + s₁ * ‖v - ⟪u, v⟫ • u‖ = 0 := by
    dsimp [s₁]
    have hn : ‖v - ⟪u, v⟫ • u‖ ≠ 0 := norm_ne_zero_iff.mpr hv2_ne
    field_simp [hn]
    ring
  have hs1v : s₁ • v = (s₁ * ⟪u, v⟫) • u + (s₁ * ‖v - ⟪u, v⟫ • u‖) • v₂ := by
    nth_rw 1 [hv_exp]
    rw [smul_add, smul_smul, smul_smul]
  have hrhs : m₁ + s₁ • v = m₀ + s₀ • u + (⟪v₂, m₁ - m₀⟫ + s₁ * ‖v - ⟪u, v⟫ • u‖) • v₂ := by
    nth_rw 1 [hm1_eq]
    rw [hs1v]
    dsimp [s₀]
    rw [add_smul, add_smul]
    abel
  rw [hrhs, hcancel, zero_smul, add_zero]

private lemma symmetryNormalRot_add_vec {q u y z : ℝ³} :
    symmetryNormalRot q u (y + z) = symmetryNormalRot q u y + rotPiAround u z := by
  simp only [symmetryNormalRot_def]
  have hs : y + z - q = (y - q) + z := by abel
  rw [hs, map_add]
  abel

private lemma quarterSymmetryRot_add_vec {κ : ℝ} {v : ℝ → ℝ} {t₀ : ℝ} {c₀ : ℝ³} {X₀ : Fin 3 → ℝ³}
    {y z : ℝ³} :
    quarterSymmetryRot κ v t₀ c₀ X₀ (y + z) =
      quarterSymmetryRot κ v t₀ c₀ X₀ y + rotPiAround (quarterAxis κ v t₀ X₀) z := by
  rw [quarterSymmetryRot_def, quarterSymmetryRot_def]
  exact symmetryNormalRot_add_vec

/-- The $180^\circ$ symmetry-normal rotation $S_n$ maps `symmetryNormalLine c m` onto
`symmetryNormalLine c (2 * n - m)`. -/
theorem image_symmetryNormalRot_symmetryNormalLine {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (n m : ℤ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    symmetryNormalRot (c (symmetryParam n)) (principalNormal c (symmetryParam n)) ''
        symmetryNormalLine c m =
      symmetryNormalLine c (2 * n - m) := by
  intro c
  let Sn := symmetryNormalRot (c (symmetryParam n)) (principalNormal c (symmetryParam n))
  have hpoint : ∀ k : ℤ, ∀ r : ℝ,
      Sn (c (symmetryParam k) + r • principalNormal c (symmetryParam k)) =
        c (symmetryParam (2 * n - k)) + r • principalNormal c (symmetryParam (2 * n - k)) := by
    intro k r
    have hsym := symmetryNormalRot_modifiedFrenetCurve_add_smul_normal hκ hv.contDiff_one hv.pos
      (hv.even_at_symmetryParam n) t₀ c₀ hX₀ r (symmetryParam k - symmetryParam n)
    dsimp only at hsym
    have hadd : symmetryParam n + (symmetryParam k - symmetryParam n) = symmetryParam k := by ring
    have hsub : symmetryParam n - (symmetryParam k - symmetryParam n) =
        symmetryParam (2 * n - k) := by
      simp only [symmetryParam_def]
      push_cast
      ring
    rw [hadd, hsub] at hsym
    exact hsym
  ext y
  constructor
  · rintro ⟨x, ⟨r, rfl⟩, rfl⟩
    exact ⟨r, hpoint m r⟩
  · rintro ⟨r, rfl⟩
    refine ⟨c (symmetryParam m) + r • principalNormal c (symmetryParam m), ⟨r, rfl⟩, ?_⟩
    exact hpoint m r

/-- `halfPeriodMap` maps `symmetryNormalLine c n` onto `symmetryNormalLine c (n + 1)`. -/
theorem image_halfPeriodMap_symmetryNormalLine {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (n : ℤ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    halfPeriodMap κ hv.continuous (fun s ↦ (hpos s).ne') t₀ c₀ hX₀ '' symmetryNormalLine c n =
      symmetryNormalLine c (n + 1) := by
  intro c
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  let g := halfPeriodMap κ hv.continuous hne t₀ c₀ hX₀
  have hκ_eq : ∀ k : ℤ, frenetCurvature c (symmetryParam k) = κ :=
    fun k ↦ frenetCurvature_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ (symmetryParam k)
  have hρN : halfPeriodRot κ hv.continuous hne t₀ t₀ hX₀ (principalNormal c (symmetryParam n)) =
      -principalNormal c (symmetryParam (n + 1)) := by
    rw [symmetryParam_succ,
      principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ (symmetryParam n),
      principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ (symmetryParam n + Real.pi)]
    exact (halfPeriodRot_modifiedFrenetFrame κ hv.continuous hne hrecip t₀ t₀ hX₀
      (symmetryParam n)).2.1
  have hgm : g (midpointCurve c (symmetryParam n)) = midpointCurve c (symmetryParam (n + 1)) := by
    rw [symmetryParam_succ]
    exact halfPeriodMap_midpointCurve_modifiedFrenetCurve hκ hv hpos hrecip t₀ c₀ hX₀
      (symmetryParam n)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := (mem_symmetryNormalLine_iff_midpoint (hκ_eq n) x).mp hx
    rw [mem_symmetryNormalLine_iff_midpoint (hκ_eq (n + 1))]
    refine ⟨-r, ?_⟩
    dsimp [g] at hgm ⊢
    rw [halfPeriodMap_add_vec, hgm, map_smul, hρN, smul_neg, neg_smul]
  · intro hy
    obtain ⟨r, rfl⟩ := (mem_symmetryNormalLine_iff_midpoint (hκ_eq (n + 1)) y).mp hy
    refine ⟨midpointCurve c (symmetryParam n) + (-r) • principalNormal c (symmetryParam n),
      (mem_symmetryNormalLine_iff_midpoint (hκ_eq n) _).mpr ⟨-r, rfl⟩, ?_⟩
    dsimp [g] at hgm ⊢
    rw [halfPeriodMap_add_vec, hgm, map_smul, hρN, smul_neg, neg_smul, neg_neg]

private lemma symmetryNormalLines_subset_plane_of_zero_one {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) {p₀ k : ℝ³}
    (h0 : symmetryNormalLine (modifiedFrenetCurve κ v t₀ c₀ X₀) 0 ⊆ {x | ⟪x - p₀, k⟫ = 0})
    (h1 : symmetryNormalLine (modifiedFrenetCurve κ v t₀ c₀ X₀) 1 ⊆ {x | ⟪x - p₀, k⟫ = 0}) :
    ∀ n : ℤ, symmetryNormalLine (modifiedFrenetCurve κ v t₀ c₀ X₀) n ⊆ {x | ⟪x - p₀, k⟫ = 0} := by
  let c := modifiedFrenetCurve κ v t₀ c₀ X₀
  let P : Set ℝ³ := {x | ⟪x - p₀, k⟫ = 0}
  have hrot_plane : ∀ {q u : ℝ³}, ‖u‖ = 1 → q ∈ P → ⟪u, k⟫ = 0 →
      ∀ x ∈ P, symmetryNormalRot q u x ∈ P := by
    intro q u hu hq huk x hx
    change ⟪symmetryNormalRot q u x - p₀, k⟫ = 0
    change ⟪q - p₀, k⟫ = 0 at hq
    change ⟪x - p₀, k⟫ = 0 at hx
    rw [symmetryNormalRot_apply_of_norm_eq_one q hu]
    have hrew : q + ((2 * ⟪u, x - q⟫) • u - (x - q)) - p₀ =
        (2 : ℝ) • (q - p₀) + (2 * ⟪u, x - q⟫) • u - (x - p₀) := by
      rw [two_smul]; abel
    rw [hrew, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hq, huk, hx]
    ring
  have hN_norm : ∀ j : ℤ, ‖principalNormal c (symmetryParam j)‖ = 1 := fun j ↦ by
    rw [principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ (symmetryParam j)]
    exact (isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hv.ne_zero t₀ hX₀
      (symmetryParam j)).norm_n
  have hN_orth : ∀ {j : ℤ}, symmetryNormalLine c j ⊆ P →
      ⟪principalNormal c (symmetryParam j), k⟫ = 0 := by
    intro j hj
    have hp := hj (self_mem_symmetryNormalLine c j)
    have h1_mem : c (symmetryParam j) + principalNormal c (symmetryParam j) ∈
        symmetryNormalLine c j := ⟨1, by simp⟩
    have hp1 := hj h1_mem
    change ⟪c (symmetryParam j) - p₀, k⟫ = 0 at hp
    change ⟪c (symmetryParam j) + principalNormal c (symmetryParam j) - p₀, k⟫ = 0 at hp1
    have hdiff : principalNormal c (symmetryParam j) =
        (c (symmetryParam j) + principalNormal c (symmetryParam j) - p₀) -
          (c (symmetryParam j) - p₀) := by abel
    rw [hdiff, inner_sub_left, hp1, hp, sub_self]
  have href0 : ∀ m : ℤ, symmetryNormalLine c m ⊆ P → symmetryNormalLine c (-m) ⊆ P := by
    intro m hm y hy
    have himg := image_symmetryNormalRot_symmetryNormalLine hκ hv t₀ c₀ hX₀ 0 m
    dsimp only at himg
    have hidx : 2 * (0 : ℤ) - m = -m := by ring
    rw [hidx] at himg
    change y ∈ symmetryNormalLine c (-m) at hy
    rw [← himg] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hrot_plane (hN_norm 0) (h0 (self_mem_symmetryNormalLine c 0)) (hN_orth h0) x (hm hx)
  have href1 : ∀ m : ℤ, symmetryNormalLine c m ⊆ P → symmetryNormalLine c (2 - m) ⊆ P := by
    intro m hm y hy
    have himg := image_symmetryNormalRot_symmetryNormalLine hκ hv t₀ c₀ hX₀ 1 m
    dsimp only at himg
    have hidx : 2 * (1 : ℤ) - m = 2 - m := by ring
    rw [hidx] at himg
    change y ∈ symmetryNormalLine c (2 - m) at hy
    rw [← himg] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hrot_plane (hN_norm 1) (h1 (self_mem_symmetryNormalLine c 1)) (hN_orth h1) x (hm hx)
  have hnat : ∀ d : ℕ, symmetryNormalLine c d ⊆ P ∧ symmetryNormalLine c (-d) ⊆ P := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      rcases d with _ | _ | d
      · exact ⟨h0, by simpa using h0⟩
      · exact ⟨h1, by simpa using href0 1 h1⟩
      · have h_neg_d := (ih d (by omega)).2
        have h_pos_d2 : symmetryNormalLine c (d + 2 : ℕ) ⊆ P := by
          have h2 : ((d + 2 : ℕ) : ℤ) = 2 - -(d : ℤ) := by push_cast; ring
          rw [h2]
          exact href1 (-(d : ℤ)) h_neg_d
        exact ⟨h_pos_d2, href0 (d + 2 : ℕ) h_pos_d2⟩
  intro n
  cases n with
  | ofNat m => exact (hnat m).1
  | negSucc m =>
    have hneg : (Int.negSucc m) = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hneg]
    exact (hnat (m + 1)).2

private lemma norm_principalNormal_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    ‖principalNormal (modifiedFrenetCurve κ v t₀ c₀ X₀) t‖ = 1 := by
  rw [principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ t]
  exact (isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hv.ne_zero t₀ hX₀ t).norm_n

/-- **Neighbouring coplanarity $\iff$ global coplanarity**: all symmetry-normal lines
`symmetryNormalLine c n` ($n \in \mathbb{Z}$) lie in a common Euclidean plane if and only if the
neighbouring symmetry-normal lines $L_0$ and $L_1$ are coplanar:
$[m(t_1^*) - m(t_0^*), N(t_0^*), N(t_1^*)] = 0$. -/
theorem coplanar_symmetryNormalLine_iff_tripleProduct3_eq_zero {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    (∃ p₀ k : ℝ³, ‖k‖ = 1 ∧ ∀ n : ℤ, symmetryNormalLine c n ⊆ {x | ⟪x - p₀, k⟫ = 0}) ↔
      tripleProduct3 (midpointCurve c (symmetryParam 1) - midpointCurve c (symmetryParam 0))
        (principalNormal c (symmetryParam 0)) (principalNormal c (symmetryParam 1)) = 0 := by
  intro c
  have hκ_eq : ∀ j : ℤ, frenetCurvature c (symmetryParam j) = κ :=
    fun j ↦ frenetCurvature_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀
      (symmetryParam j)
  let m₀ := midpointCurve c (symmetryParam 0)
  let m₁ := midpointCurve c (symmetryParam 1)
  let N₀ := principalNormal c (symmetryParam 0)
  let N₁ := principalNormal c (symmetryParam 1)
  have hN0_norm : ‖N₀‖ = 1 := norm_principalNormal_modifiedFrenetCurve hκ hv t₀ c₀ hX₀ _
  have hN1_norm : ‖N₁‖ = 1 := norm_principalNormal_modifiedFrenetCurve hκ hv t₀ c₀ hX₀ _
  constructor
  · rintro ⟨p₀, k, hk, hsub⟩
    have hm0 := hsub 0 (midpointCurve_mem_symmetryNormalLine (hκ_eq 0))
    have hm1 := hsub 1 (midpointCurve_mem_symmetryNormalLine (hκ_eq 1))
    have hm0_n : m₀ + N₀ ∈ symmetryNormalLine c 0 :=
      (mem_symmetryNormalLine_iff_midpoint (hκ_eq 0) _).mpr ⟨1, by simp [m₀, N₀]⟩
    have hm1_n : m₁ + N₁ ∈ symmetryNormalLine c 1 :=
      (mem_symmetryNormalLine_iff_midpoint (hκ_eq 1) _).mpr ⟨1, by simp [m₁, N₁]⟩
    have h01 := hsub 0 hm0_n
    have h11 := hsub 1 hm1_n
    change ⟪m₀ - p₀, k⟫ = 0 at hm0
    change ⟪m₁ - p₀, k⟫ = 0 at hm1
    change ⟪m₀ + N₀ - p₀, k⟫ = 0 at h01
    change ⟪m₁ + N₁ - p₀, k⟫ = 0 at h11
    have hdk : ⟪m₁ - m₀, k⟫ = 0 := by
      have hs : m₁ - m₀ = (m₁ - p₀) - (m₀ - p₀) := by abel
      rw [hs, inner_sub_left, hm1, hm0, sub_self]
    have hN0k : ⟪N₀, k⟫ = 0 := by
      have hs : N₀ = (m₀ + N₀ - p₀) - (m₀ - p₀) := by abel
      rw [hs, inner_sub_left, h01, hm0, sub_self]
    have hN1k : ⟪N₁, k⟫ = 0 := by
      have hs : N₁ = (m₁ + N₁ - p₀) - (m₁ - p₀) := by abel
      rw [hs, inner_sub_left, h11, hm1, sub_self]
    by_cases hcr : cross3 N₀ N₁ = 0
    · change tripleProduct3 (m₁ - m₀) N₀ N₁ = 0
      rw [tripleProduct3_def, hcr, inner_zero_right]
    · obtain ⟨hv2_ne, _, _, hfr, hcr_e, _⟩ := orthonormal_pair_frame hN0_norm hN1_norm hcr
      let e₂ := ‖N₁ - ⟪N₀, N₁⟫ • N₀‖⁻¹ • (N₁ - ⟪N₀, N₁⟫ • N₀)
      have he2_k : ⟪e₂, k⟫ = 0 := by
        dsimp [e₂]
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hN1k, hN0k]
        ring
      have hk_exp : k = ⟪cross3 N₀ e₂, k⟫ • cross3 N₀ e₂ := by
        have h := hfr.eq_inner_smul_add k
        change k = ⟪N₀, k⟫ • N₀ + ⟪e₂, k⟫ • e₂ + ⟪cross3 N₀ e₂, k⟫ • cross3 N₀ e₂ at h
        rw [hN0k, he2_k, zero_smul, zero_smul, add_zero, zero_add] at h
        exact h
      have hk_eq : k = (‖N₁ - ⟪N₀, N₁⟫ • N₀‖⁻¹ * ⟪cross3 N₀ e₂, k⟫) • cross3 N₀ N₁ := by
        nth_rw 1 [hk_exp]
        rw [hcr_e, smul_smul, mul_comm]
      have hcoef_ne : ‖N₁ - ⟪N₀, N₁⟫ • N₀‖⁻¹ * ⟪cross3 N₀ e₂, k⟫ ≠ 0 := by
        intro hz
        rw [hz, zero_smul] at hk_eq
        rw [hk_eq, norm_zero] at hk
        exact one_ne_zero hk.symm
      change tripleProduct3 (m₁ - m₀) N₀ N₁ = 0
      have hcomm : ⟪cross3 N₀ N₁, m₁ - m₀⟫ = ⟪m₁ - m₀, cross3 N₀ N₁⟫ := real_inner_comm _ _
      rw [tripleProduct3_def, ← hcomm]
      have hin : (‖N₁ - ⟪N₀, N₁⟫ • N₀‖⁻¹ * ⟪cross3 N₀ e₂, k⟫) * ⟪cross3 N₀ N₁, m₁ - m₀⟫ = 0 := by
        have hcomm2 : ⟪cross3 N₀ N₁, m₁ - m₀⟫ = ⟪m₁ - m₀, cross3 N₀ N₁⟫ := real_inner_comm _ _
        have hcomm3 : ⟪k, m₁ - m₀⟫ = ⟪m₁ - m₀, k⟫ := real_inner_comm _ _
        rw [← real_inner_smul_left, ← hk_eq, hcomm3, hdk]
      exact (mul_eq_zero.mp hin).resolve_left hcoef_ne
  · intro htri
    by_cases hcr : cross3 N₀ N₁ = 0
    · have hN1 : N₁ = ⟪N₀, N₁⟫ • N₀ := by
        have hsq : ‖N₁ - ⟪N₀, N₁⟫ • N₀‖ ^ 2 = 0 := by
          have hcomm : ⟪N₁, N₀⟫ = ⟪N₀, N₁⟫ := real_inner_comm _ _
          rw [norm_sub_sq_real, hN1_norm, one_pow, real_inner_smul_right,
            hcomm, norm_smul, hN0_norm, mul_one, Real.norm_eq_abs, sq_abs]
          have hlag := norm_cross3_sq N₀ N₁
          rw [hcr, norm_zero, zero_pow two_ne_zero, hN0_norm, hN1_norm, one_pow, mul_one] at hlag
          linarith
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      let w := m₁ - m₀
      have hex_k : ∃ k : ℝ³, ‖k‖ = 1 ∧ ⟪N₀, k⟫ = 0 ∧ ⟪m₁ - m₀, k⟫ = 0 := by
        by_cases hcrw : cross3 N₀ w = 0
        · have hdim : Module.finrank ℝ (ℝ ∙ N₀)ᗮ = 2 := by
            have hd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ N₀)
            rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hN0_norm]; exact one_ne_zero)),
              finrank_euclideanSpace_fin] at hd
            omega
          have hnt : Nontrivial (ℝ ∙ N₀)ᗮ :=
            Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ (ℝ ∙ N₀)ᗮ)
          obtain ⟨⟨k₀, hk₀_mem⟩, hk₀_ne⟩ := exists_ne (0 : (ℝ ∙ N₀)ᗮ)
          have hk₀_ne0 : k₀ ≠ 0 := fun h ↦ hk₀_ne (Subtype.ext h)
          have hk₀_orth : ⟪N₀, k₀⟫ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp hk₀_mem
          let k := ‖k₀‖⁻¹ • k₀
          have hN0k : ⟪N₀, k⟫ = 0 := by
            dsimp [k]
            rw [real_inner_smul_right, hk₀_orth, mul_zero]
          refine ⟨k, ?_, hN0k, ?_⟩
          · dsimp [k]
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
            exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk₀_ne0)
          · have hw_eq : w = ⟪N₀, w⟫ • N₀ := by
              have hsq : ‖w - ⟪N₀, w⟫ • N₀‖ ^ 2 = 0 := by
                have hcomm : ⟪w, N₀⟫ = ⟪N₀, w⟫ := real_inner_comm _ _
                rw [norm_sub_sq_real, real_inner_smul_right, hcomm, norm_smul,
                  hN0_norm, mul_one, Real.norm_eq_abs, sq_abs]
                have hlag := norm_cross3_sq N₀ w
                rw [hcrw, norm_zero, zero_pow two_ne_zero, hN0_norm, one_pow, one_mul] at hlag
                linarith
              exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
            change ⟪w, k⟫ = 0
            rw [hw_eq, real_inner_smul_left, hN0k, mul_zero]
        · let k := ‖cross3 N₀ w‖⁻¹ • cross3 N₀ w
          refine ⟨k, ?_, ?_, ?_⟩
          · dsimp [k]
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
            exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hcrw)
          · dsimp [k]
            rw [real_inner_smul_right, inner_self_cross3, mul_zero]
          · dsimp [k]
            rw [real_inner_smul_right, inner_cross3_self, mul_zero]
      obtain ⟨k, hk, hN0k, hwk⟩ := hex_k
      refine ⟨m₀, k, hk, symmetryNormalLines_subset_plane_of_zero_one hκ hv t₀ c₀ hX₀ ?_ ?_⟩
      · intro x hx
        obtain ⟨r, rfl⟩ := (mem_symmetryNormalLine_iff_midpoint (hκ_eq 0) x).mp hx
        change ⟪m₀ + r • N₀ - m₀, k⟫ = 0
        rw [add_sub_cancel_left, real_inner_smul_left, hN0k, mul_zero]
      · intro x hx
        obtain ⟨r, rfl⟩ := (mem_symmetryNormalLine_iff_midpoint (hκ_eq 1) x).mp hx
        change ⟪m₁ + r • N₁ - m₀, k⟫ = 0
        have hrew : m₁ + r • N₁ - m₀ = (m₁ - m₀) + (r * ⟪N₀, N₁⟫) • N₀ := by
          nth_rw 1 [hN1]
          rw [smul_smul]
          abel
        rw [hrew, inner_add_left, real_inner_smul_left, hwk, hN0k]
        ring
    · let k := ‖cross3 N₀ N₁‖⁻¹ • cross3 N₀ N₁
      have hk : ‖k‖ = 1 := by
        dsimp [k]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hcr)
      refine ⟨m₀, k, hk, symmetryNormalLines_subset_plane_of_zero_one hκ hv t₀ c₀ hX₀ ?_ ?_⟩
      · intro x hx
        obtain ⟨r, rfl⟩ := (mem_symmetryNormalLine_iff_midpoint (hκ_eq 0) x).mp hx
        change ⟪m₀ + r • N₀ - m₀, k⟫ = 0
        dsimp [k]
        rw [add_sub_cancel_left, real_inner_smul_left, real_inner_smul_right, inner_self_cross3,
          mul_zero, mul_zero]
      · intro x hx
        obtain ⟨r, rfl⟩ := (mem_symmetryNormalLine_iff_midpoint (hκ_eq 1) x).mp hx
        change ⟪m₁ + r • N₁ - m₀, k⟫ = 0
        have hrew : m₁ + r • N₁ - m₀ = (m₁ - m₀) + r • N₁ := by abel
        rw [hrew, inner_add_left, real_inner_smul_left]
        dsimp [k]
        rw [real_inner_smul_right, real_inner_smul_right, ← tripleProduct3_def, htri,
          inner_cross3_self]
        ring

/-- **Automatic global concurrency (non-parallel coplanar case, `autoevolute3.tex` line 184)**:
if $L_0$ and $L_1$ are coplanar and non-parallel ($N(t_0^*) \times N(t_1^*) \neq 0$), then there
exists a **unique** point $P_0 \in \mathbb{R}^3$ lying on every symmetry-normal line
`symmetryNormalLine c n` ($n \in \mathbb{Z}$), and this $P_0$ is fixed by `halfPeriodMap` and
`quarterSymmetryRot`. -/
theorem existsUnique_mem_symmetryNormalLine_of_coplanar {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2))
    (hcopl :
      let c := modifiedFrenetCurve κ v t₀ c₀ X₀
      tripleProduct3 (midpointCurve c (symmetryParam 1) - midpointCurve c (symmetryParam 0))
        (principalNormal c (symmetryParam 0)) (principalNormal c (symmetryParam 1)) = 0)
    (hnonpar :
      let c := modifiedFrenetCurve κ v t₀ c₀ X₀
      cross3 (principalNormal c (symmetryParam 0)) (principalNormal c (symmetryParam 1)) ≠ 0) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    ∃! P₀ : ℝ³, (∀ n : ℤ, P₀ ∈ symmetryNormalLine c n) ∧
      halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀ P₀ = P₀ ∧
      quarterSymmetryRot κ v t₀ c₀ X₀ P₀ = P₀ := by
  intro c
  have hκ_eq : ∀ j : ℤ, frenetCurvature c (symmetryParam j) = κ :=
    fun j ↦ frenetCurvature_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀
      (symmetryParam j)
  let m₀ := midpointCurve c (symmetryParam 0)
  let m₁ := midpointCurve c (symmetryParam 1)
  let N₀ := principalNormal c (symmetryParam 0)
  let N₁ := principalNormal c (symmetryParam 1)
  let g := halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀
  let Wπ := quarterSymmetryRot κ v t₀ c₀ X₀
  have hN0_norm : ‖N₀‖ = 1 := norm_principalNormal_modifiedFrenetCurve hκ hv t₀ c₀ hX₀ _
  have hN1_norm : ‖N₁‖ = 1 := norm_principalNormal_modifiedFrenetCurve hκ hv t₀ c₀ hX₀ _
  obtain ⟨s₀, s₁, hP_inter⟩ := exists_line_intersection_of_coplanar hN0_norm hN1_norm hcopl hnonpar
  let P₀ := m₀ + s₀ • N₀
  have hP0_eq1 : P₀ = m₁ + s₁ • N₁ := hP_inter
  have hP0_0 : P₀ ∈ symmetryNormalLine c 0 :=
    (mem_symmetryNormalLine_iff_midpoint (hκ_eq 0) P₀).mpr ⟨s₀, rfl⟩
  have hP0_1 : P₀ ∈ symmetryNormalLine c 1 :=
    (mem_symmetryNormalLine_iff_midpoint (hκ_eq 1) P₀).mpr ⟨s₁, hP0_eq1⟩
  have hS0_fix : symmetryNormalRot (c (symmetryParam 0)) (principalNormal c (symmetryParam 0)) P₀ =
      P₀ :=
    (symmetryNormalRot_eq_self_iff hN0_norm).mpr hP0_0
  have hS1_fix : symmetryNormalRot (c (symmetryParam 1)) (principalNormal c (symmetryParam 1)) P₀ =
      P₀ :=
    (symmetryNormalRot_eq_self_iff hN1_norm).mpr hP0_1
  have hg_fix : g P₀ = P₀ := by
    have hS0 : symmetryNormalRot (c (symmetryParam 0)) (principalNormal c (symmetryParam 0))
        (g P₀) = g P₀ := by
      have heq := halfPeriodMap_symmetryNormalRot_eq hκ hv t₀ c₀ hX₀ (-1) P₀
      dsimp only at heq
      have hidx : (-1 : ℤ) + 1 = 0 := by ring
      rw [hidx] at heq
      have hm1 : P₀ ∈ symmetryNormalLine c (-1) := by
        have himg := image_symmetryNormalRot_symmetryNormalLine hκ hv t₀ c₀ hX₀ 0 1
        dsimp only at himg
        have hidx2 : 2 * (0 : ℤ) - 1 = -1 := by ring
        rw [hidx2] at himg
        change P₀ ∈ symmetryNormalLine c (-1)
        rw [← himg]
        exact ⟨P₀, hP0_1, hS0_fix⟩
      have hSm1 : symmetryNormalRot (c (symmetryParam (-1)))
          (principalNormal c (symmetryParam (-1))) P₀ = P₀ := by
        rw [symmetryNormalRot_eq_self_iff]
        · exact hm1
        · rw [principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀]
          exact (isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hv.ne_zero t₀ hX₀ _).norm_n
      rw [hSm1] at heq
      exact heq.symm
    have hP_0 : g P₀ ∈ symmetryNormalLine c 0 :=
      (symmetryNormalRot_eq_self_iff hN0_norm).mp hS0
    have hP_1 : g P₀ ∈ symmetryNormalLine c 1 := by
      have h1 := image_halfPeriodMap_symmetryNormalLine hκ hv.contDiff_one hv.pos hv.add_pi
        t₀ c₀ hX₀ 0
      have h01 : (0 : ℤ) + 1 = 1 := rfl
      rw [h01] at h1
      change g P₀ ∈ symmetryNormalLine c 1
      rw [← h1]
      exact ⟨P₀, hP0_0, rfl⟩
    obtain ⟨r₀, hr₀⟩ := (mem_symmetryNormalLine_iff_midpoint (hκ_eq 0) (g P₀)).mp hP_0
    obtain ⟨r₁, hr₁⟩ := (mem_symmetryNormalLine_iff_midpoint (hκ_eq 1) (g P₀)).mp hP_1
    have hgp_0 : g P₀ - P₀ = (r₀ - s₀) • N₀ := by
      rw [hr₀]; dsimp [P₀]; rw [sub_smul]; abel
    have hgp_1 : g P₀ - P₀ = (r₁ - s₁) • N₁ := by
      rw [hr₁, hP0_eq1, sub_smul]; abel
    have hdiff_N : (r₀ - s₀) • N₀ = (r₁ - s₁) • N₁ := by rw [← hgp_0, ← hgp_1]
    have hr0_eq : r₀ - s₀ = 0 := by
      have hcr0 := congrArg (fun z ↦ cross3 z N₁) hdiff_N
      rw [cross3_smul_left, cross3_smul_left, cross3_self, smul_zero] at hcr0
      exact (smul_eq_zero.mp hcr0).resolve_right hnonpar
    rw [hr0_eq, zero_smul] at hgp_0
    exact sub_eq_zero.mp hgp_0
  have hP0_all : ∀ n : ℤ, P₀ ∈ symmetryNormalLine c n := by
    have hnat : ∀ d : ℕ, P₀ ∈ symmetryNormalLine c d ∧ P₀ ∈ symmetryNormalLine c (-d) := by
      intro d
      induction d with
      | zero => exact ⟨hP0_0, hP0_0⟩
      | succ d ih =>
        have hpos_step : P₀ ∈ symmetryNormalLine c (d + 1 : ℕ) := by
          have himg := image_halfPeriodMap_symmetryNormalLine hκ hv.contDiff_one hv.pos hv.add_pi
            t₀ c₀ hX₀ (d : ℤ)
          have hd1 : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by push_cast; ring
          rw [hd1, ← himg]
          exact ⟨P₀, ih.1, hg_fix⟩
        have hneg_step : P₀ ∈ symmetryNormalLine c (-(d + 1 : ℕ)) := by
          have himg := image_halfPeriodMap_symmetryNormalLine hκ hv.contDiff_one hv.pos hv.add_pi
            t₀ c₀ hX₀ (-(d + 1 : ℕ) : ℤ)
          have hd1 : (-(d + 1 : ℕ) : ℤ) + 1 = -(d : ℤ) := by push_cast; ring
          rw [hd1] at himg
          have hmem : g P₀ ∈ g '' symmetryNormalLine c (-(d + 1 : ℕ) : ℤ) := by
            change g P₀ ∈ halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀ ''
              symmetryNormalLine c (-(d + 1 : ℕ) : ℤ)
            rw [himg, hg_fix]
            exact ih.2
          rcases hmem with ⟨q, hq, hgq⟩
          have hqp : q = P₀ :=
            halfPeriodMap_injective κ hv.continuous hv.ne_zero t₀ c₀ hX₀ hgq
          rwa [← hqp]
        exact ⟨hpos_step, hneg_step⟩
    intro n
    cases n with
    | ofNat m => exact (hnat m).1
    | negSucc m =>
      have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
      rw [hneg]
      exact (hnat (m + 1)).2
  have hW_fix : Wπ P₀ = P₀ := by
    have hfact := quarterSymmetryRot_comp_symmetryNormalRot_zero hκ hv t₀ c₀ hX₀ P₀
    dsimp only at hfact
    rw [hS0_fix] at hfact
    exact hfact.trans hg_fix
  refine ⟨P₀, ⟨hP0_all, hg_fix, hW_fix⟩, ?_⟩
  rintro Q ⟨hQ_all, -, -⟩
  obtain ⟨r₀, hr₀⟩ := (mem_symmetryNormalLine_iff_midpoint (hκ_eq 0) Q).mp (hQ_all 0)
  obtain ⟨r₁, hr₁⟩ := (mem_symmetryNormalLine_iff_midpoint (hκ_eq 1) Q).mp (hQ_all 1)
  have hQ_0 : Q - P₀ = (r₀ - s₀) • N₀ := by rw [hr₀]; dsimp [P₀]; rw [sub_smul]; abel
  have hQ_1 : Q - P₀ = (r₁ - s₁) • N₁ := by rw [hr₁, hP0_eq1, sub_smul]; abel
  have hdiff_N : (r₀ - s₀) • N₀ = (r₁ - s₁) • N₁ := by rw [← hQ_0, ← hQ_1]
  have hr0_eq : r₀ - s₀ = 0 := by
    have hcr0 := congrArg (fun z ↦ cross3 z N₁) hdiff_N
    rw [cross3_smul_left, cross3_smul_left, cross3_self, smul_zero] at hcr0
    exact (smul_eq_zero.mp hcr0).resolve_right hnonpar
  rw [hr0_eq, zero_smul] at hQ_0
  exact sub_eq_zero.mp hQ_0

private lemma bounded_iterate_translation_eq_zero {T : ℝ³ → ℝ³} {τ : ℝ³}
    (hT : ∀ x, T x = x + τ) (x₀ : ℝ³)
    (hbd : Bornology.IsBounded (Set.range fun m : ℕ ↦ T^[m] x₀)) : τ = 0 := by
  have hiter : ∀ m : ℕ, T^[m] x₀ = x₀ + (m : ℝ) • τ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hT, add_assoc]
      congr 1
      nth_rw 2 [← one_smul ℝ τ]
      rw [← add_smul]
      congr 1
      push_cast
      ring
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbd
  by_contra hτ
  have hnorm_τ : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  obtain ⟨m, hm⟩ := exists_nat_gt ((C + ‖x₀‖) / ‖τ‖)
  have hmC : ‖x₀ + (m : ℝ) • τ‖ ≤ C := by
    rw [← hiter m]
    exact hC _ ⟨m, rfl⟩
  have htri : (m : ℝ) * ‖τ‖ - ‖x₀‖ ≤ ‖x₀ + (m : ℝ) • τ‖ := by
    have h := norm_add_le (x₀ + (m : ℝ) • τ) (-x₀)
    have hrew : x₀ + (m : ℝ) • τ + -x₀ = (m : ℝ) • τ := by abel
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m), norm_neg] at h
    linarith
  have hm_lt : C + ‖x₀‖ < (m : ℝ) * ‖τ‖ := (div_lt_iff₀ hnorm_τ).mp hm
  linarith

/-- **Automatic global concurrency for bounded / periodic curves (`autoevolute3.tex` line 184)**:
if all symmetry-normal lines lie in a common plane and `Set.range c` is bounded (in particular, if
$c$ is periodic), then all symmetry-normal lines automatically intersect in a common point, even
when neighbouring symmetry normals are parallel. -/
theorem nonempty_iInter_symmetryNormalLine_of_isBounded {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2))
    (hcopl :
      let c := modifiedFrenetCurve κ v t₀ c₀ X₀
      tripleProduct3 (midpointCurve c (symmetryParam 1) - midpointCurve c (symmetryParam 0))
        (principalNormal c (symmetryParam 0)) (principalNormal c (symmetryParam 1)) = 0)
    (hbd : Bornology.IsBounded (Set.range (modifiedFrenetCurve κ v t₀ c₀ X₀))) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    (⋂ n : ℤ, symmetryNormalLine c n).Nonempty := by
  intro c
  by_cases hnonpar :
      cross3 (principalNormal c (symmetryParam 0)) (principalNormal c (symmetryParam 1)) ≠ 0
  · obtain ⟨P₀, ⟨hP₀, -, -⟩, -⟩ :=
      existsUnique_mem_symmetryNormalLine_of_coplanar hκ hv t₀ c₀ hX₀ hcopl hnonpar
    exact ⟨P₀, Set.mem_iInter.mpr hP₀⟩
  · push Not at hnonpar
    let N₀ := principalNormal c (symmetryParam 0)
    let N₁ := principalNormal c (symmetryParam 1)
    have hN0_norm : ‖N₀‖ = 1 := norm_principalNormal_modifiedFrenetCurve hκ hv t₀ c₀ hX₀ _
    have hN1_norm : ‖N₁‖ = 1 := norm_principalNormal_modifiedFrenetCurve hκ hv t₀ c₀ hX₀ _
    have hN1 : N₁ = ⟪N₀, N₁⟫ • N₀ := by
      have hsq : ‖N₁ - ⟪N₀, N₁⟫ • N₀‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hN1_norm, one_pow, real_inner_smul_right, real_inner_comm N₁ N₀,
          norm_smul, hN0_norm, mul_one, Real.norm_eq_abs, sq_abs]
        have hlag := norm_cross3_sq N₀ N₁
        rw [hnonpar, norm_zero, zero_pow two_ne_zero, hN0_norm, hN1_norm, one_pow, mul_one] at hlag
        rw [real_inner_comm N₀ N₁]
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hR_comp : ∀ z : ℝ³, rotPiAround N₁ (rotPiAround N₀ z) = z := fun z ↦ by
      have hspan : N₁ = N₀ ∨ N₁ = -N₀ := by
        have h1 : ⟪N₀, N₁⟫ ^ 2 = 1 := by
          have hsq := congrArg (fun x : ℝ³ ↦ ‖x‖ ^ 2) hN1
          rw [hN1_norm, one_pow, norm_smul, hN0_norm, mul_one, Real.norm_eq_abs, sq_abs] at hsq
          exact hsq.symm
        rcases sq_eq_one_iff.mp h1 with hpos1 | hneg1
        · left; rw [hN1, hpos1, one_smul]
        · right; rw [hN1, hneg1, neg_one_smul]
      rcases hspan with h | h
      · rw [h, rotPiAround_involutive]
      · rw [h, rotPiAround_neg, rotPiAround_involutive]
    let g := halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀
    let τ := g^[2] 0
    have hg2_trans : ∀ x : ℝ³, g^[2] x = x + τ := fun x ↦ by
      have hS := symmetryNormalRot_one_comp_zero_eq_iterate_two hκ hv t₀ c₀ hX₀ x
      have hS0 := symmetryNormalRot_one_comp_zero_eq_iterate_two hκ hv t₀ c₀ hX₀ 0
      dsimp only at hS hS0
      have hS_lin : ∀ y z : ℝ³,
          symmetryNormalRot (c (symmetryParam 1)) N₁
            (symmetryNormalRot (c (symmetryParam 0)) N₀ (y + z)) =
            symmetryNormalRot (c (symmetryParam 1)) N₁
              (symmetryNormalRot (c (symmetryParam 0)) N₀ y) + z := fun y z ↦ by
        simp only [symmetryNormalRot_def]
        have hs0 : y + z - c (symmetryParam 0) = (y - c (symmetryParam 0)) + z := by abel
        rw [hs0, map_add]
        have hs1 : c (symmetryParam 0) +
            (rotPiAround N₀ (y - c (symmetryParam 0)) + rotPiAround N₀ z) -
            c (symmetryParam 1) =
            (c (symmetryParam 0) + rotPiAround N₀ (y - c (symmetryParam 0)) -
              c (symmetryParam 1)) + rotPiAround N₀ z := by abel
        rw [hs1, map_add, hR_comp z]
        abel
      calc
        g^[2] x = symmetryNormalRot (c (symmetryParam 1)) N₁
            (symmetryNormalRot (c (symmetryParam 0)) N₀ (0 + x)) := by
            rw [← hS, zero_add]
        _ = symmetryNormalRot (c (symmetryParam 1)) N₁
              (symmetryNormalRot (c (symmetryParam 0)) N₀ 0) + x := hS_lin 0 x
        _ = τ + x := by rw [hS0]
        _ = x + τ := add_comm _ _
    have hτ : τ = 0 := by
      refine bounded_iterate_translation_eq_zero hg2_trans (c 0) ?_
      refine hbd.subset ?_
      rintro y ⟨m, rfl⟩
      refine ⟨2 * (m : ℝ) * Real.pi, ?_⟩
      change c (2 * (m : ℝ) * Real.pi) = (g^[2])^[m] (c 0)
      rw [← Function.iterate_mul]
      simpa using (iterate_even_halfPeriodMap_modifiedFrenetCurve hκ hv.contDiff_one hv.pos
        hv.add_pi t₀ c₀ hX₀ m 0).symm
    have hg2_id : ∀ x : ℝ³, g^[2] x = x := fun x ↦ by rw [hg2_trans x, hτ, add_zero]
    have hS1_eq_S0 : ∀ x : ℝ³,
        symmetryNormalRot (c (symmetryParam 1)) N₁ x =
          symmetryNormalRot (c (symmetryParam 0)) N₀ x := fun x ↦ by
      have hS := symmetryNormalRot_one_comp_zero_eq_iterate_two hκ hv t₀ c₀ hX₀
        (symmetryNormalRot (c (symmetryParam 0)) N₀ x)
      dsimp only at hS
      rw [symmetryNormalRot_involutive, hg2_id] at hS
      exact hS
    have hL1_eq_L0 : symmetryNormalLine c 1 = symmetryNormalLine c 0 := by
      ext x
      rw [mem_symmetryNormalLine_iff, mem_symmetryNormalLine_iff,
        ← symmetryNormalRot_eq_self_iff hN1_norm, ← symmetryNormalRot_eq_self_iff hN0_norm]
      exact Eq.congr (hS1_eq_S0 x) rfl
    have hLn_eq_L0 : ∀ n : ℤ, symmetryNormalLine c n = symmetryNormalLine c 0 := by
      have hg_img : ∀ k : ℤ, g '' symmetryNormalLine c k = symmetryNormalLine c (k + 1) :=
        fun k ↦ image_halfPeriodMap_symmetryNormalLine hκ hv.contDiff_one hv.pos hv.add_pi
          t₀ c₀ hX₀ k
      have hg_L0 : g '' symmetryNormalLine c 0 = symmetryNormalLine c 0 := by
        rw [hg_img 0, show (0 : ℤ) + 1 = 1 from rfl, hL1_eq_L0]
      have hg_inv_L0 : ∀ x, x ∈ symmetryNormalLine c 0 ↔ g x ∈ symmetryNormalLine c 0 := fun x ↦ by
        constructor
        · intro hx; rw [← hg_L0]; exact ⟨x, hx, rfl⟩
        · intro hgx
          rw [← hg_L0] at hgx
          rcases hgx with ⟨y, hy, hyx⟩
          have hy_eq : y = x := halfPeriodMap_injective _ _ _ _ _ _ hyx
          rwa [← hy_eq]
      have hnat : ∀ d : ℕ, symmetryNormalLine c d = symmetryNormalLine c 0 ∧
          symmetryNormalLine c (-d) = symmetryNormalLine c 0 := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have hpos_d : symmetryNormalLine c (d + 1 : ℕ) = symmetryNormalLine c 0 := by
            have hd1 : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by push_cast; ring
            rw [hd1, ← hg_img d, ih.1, hg_L0]
          have hneg_d : symmetryNormalLine c (-(d + 1 : ℕ)) = symmetryNormalLine c 0 := by
            have himg := hg_img (-(d + 1 : ℕ) : ℤ)
            have hd1 : (-(d + 1 : ℕ) : ℤ) + 1 = -(d : ℤ) := by push_cast; ring
            rw [hd1, ih.2] at himg
            ext w
            constructor
            · intro hw
              have hgw : g w ∈ symmetryNormalLine c 0 := by
                rw [← himg]; exact ⟨w, hw, rfl⟩
              exact (hg_inv_L0 w).mpr hgw
            · intro hw
              have hgw : g w ∈ symmetryNormalLine c 0 := (hg_inv_L0 w).mp hw
              rw [← himg] at hgw
              rcases hgw with ⟨y, hy, hyw⟩
              have hy_eq : y = w :=
                halfPeriodMap_injective κ hv.continuous hv.ne_zero t₀ c₀ hX₀ hyw
              rwa [← hy_eq]
          exact ⟨hpos_d, hneg_d⟩
      intro n
      cases n with
      | ofNat m => exact (hnat m).1
      | negSucc m =>
        have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
        rw [hneg]
        exact (hnat (m + 1)).2
    refine ⟨c (symmetryParam 0), Set.mem_iInter.mpr fun n ↦ ?_⟩
    rw [hLn_eq_L0 n]
    exact self_mem_symmetryNormalLine c 0

/-- Corollary of `nonempty_iInter_symmetryNormalLine_of_isBounded` for periodic curves. -/
theorem nonempty_iInter_symmetryNormalLine_of_periodic {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2))
    (hcopl :
      let c := modifiedFrenetCurve κ v t₀ c₀ X₀
      tripleProduct3 (midpointCurve c (symmetryParam 1) - midpointCurve c (symmetryParam 0))
        (principalNormal c (symmetryParam 0)) (principalNormal c (symmetryParam 1)) = 0)
    {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic (modifiedFrenetCurve κ v t₀ c₀ X₀) T) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    (⋂ n : ℤ, symmetryNormalLine c n).Nonempty := by
  let c := modifiedFrenetCurve κ v t₀ c₀ X₀
  have hcont : Continuous c :=
    (contDiff_modifiedFrenetCurve_succ (n := 0) κ (hv.contDiff_coe 0) hv.pos t₀ c₀ X₀).continuous
  have hcomp : IsCompact (Set.range c) := by
    have himg : Set.range c = c '' Set.Icc 0 T := by
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        let k : ℤ := Int.floor (t / T)
        refine ⟨t - k * T, ⟨?_, ?_⟩, ?_⟩
        · have hk := Int.floor_le (t / T)
          have := (le_div_iff₀ hT).mp hk
          linarith
        · have hk := Int.lt_floor_add_one (t / T)
          have h1 : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hk
          linarith
        · have hper_k := hper.int_mul (-k) t
          simpa [sub_eq_add_neg, neg_mul] using hper_k
      · rintro ⟨t, -, rfl⟩
        exact ⟨t, rfl⟩
    rw [himg]
    exact isCompact_Icc.image hcont
  exact nonempty_iInter_symmetryNormalLine_of_isBounded hκ hv t₀ c₀ hX₀ hcopl hcomp.isBounded

/-! ### Section 5: Rational-Angle Closure and `ccc`-Autoevolutes -/

/-- **2D/3D dihedral rotation lemma**: for two unit vectors $u_1, u_2 \in \mathbb{R}^3$ with
$\langle u_1, u_2 \rangle = \cos\alpha$ and $\sin\alpha \neq 0$, let $b_1 = u_1$,
$b_2 = (\sin\alpha)^{-1}(u_2 - \cos\alpha\, u_1)$, and $b_3 = b_1 \times b_2$. Then
$((R_{u_2} \circ R_{u_1}))^m$ fixes $b_3$ and rotates $(b_1, b_2)$ by angle $2 m \alpha$:
$b_1 \mapsto \cos(2 m \alpha) b_1 + \sin(2 m \alpha) b_2$ and
$b_2 \mapsto -\sin(2 m \alpha) b_1 + \cos(2 m \alpha) b_2$. -/
theorem iterate_rotPiAround_comp_basis {u₁ u₂ : ℝ³} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    {α : ℝ} (hcos : ⟪u₁, u₂⟫ = Real.cos α) (hsin : Real.sin α ≠ 0) :
    let b₁ := u₁
    let b₂ := (Real.sin α)⁻¹ • (u₂ - Real.cos α • u₁)
    let b₃ := cross3 b₁ b₂
    IsRightHandedFrame3 b₁ b₂ b₃ ∧
      ∀ m : ℕ,
        ((rotPiAround u₁).trans (rotPiAround u₂))^[m] b₁ =
            Real.cos (2 * m * α) • b₁ + Real.sin (2 * m * α) • b₂ ∧
          ((rotPiAround u₁).trans (rotPiAround u₂))^[m] b₂ =
            (-Real.sin (2 * m * α)) • b₁ + Real.cos (2 * m * α) • b₂ ∧
          ((rotPiAround u₁).trans (rotPiAround u₂))^[m] b₃ = b₃ := by
  intro b₁ b₂ b₃
  have hb2_norm : ‖b₂‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, ← real_inner_self_eq_norm_sq]
    dsimp [b₂]
    have hcomm : ⟪u₂, u₁⟫ = ⟪u₁, u₂⟫ := real_inner_comm _ _
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq u₂, real_inner_self_eq_norm_sq u₁, hu₁, hu₂, hcomm, hcos]
    have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    field_simp [hsin]
    linear_combination -htrig
  have hb12 : ⟪b₁, b₂⟫ = 0 := by
    dsimp [b₁, b₂]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one, hcos, sub_self, mul_zero]
  have hfr : IsRightHandedFrame3 b₁ b₂ b₃ :=
    (isRightHandedFrame3_iff _ _ _).mpr ⟨hu₁, hb2_norm, hb12, rfl⟩
  have hu2_exp : u₂ = Real.cos α • b₁ + Real.sin α • b₂ := by
    dsimp [b₁, b₂]
    rw [smul_smul, mul_inv_cancel₀ hsin, one_smul]
    abel
  have hRu1_b1 : rotPiAround u₁ b₁ = b₁ := rotPiAround_self u₁
  have hRu1_b2 : rotPiAround u₁ b₂ = -b₂ := rotPiAround_of_inner_eq_zero hb12
  have hRu1_b3 : rotPiAround u₁ b₃ = -b₃ := rotPiAround_of_inner_eq_zero hfr.inner_t_b
  have hRu2_b1 : rotPiAround u₂ b₁ = Real.cos (2 * α) • b₁ + Real.sin (2 * α) • b₂ := by
    have hb1u2 : ⟪u₂, b₁⟫ = Real.cos α := by
      have hcomm : ⟪u₂, b₁⟫ = ⟪b₁, u₂⟫ := real_inner_comm _ _
      rw [hcomm, hcos]
    rw [rotPiAround_apply hu₂, hb1u2, hu2_exp, Real.cos_two_mul, Real.sin_two_mul,
      smul_add, smul_smul, smul_smul]
    have hc1 : 2 * Real.cos α * Real.cos α - 1 = 2 * Real.cos α ^ 2 - 1 := by ring
    have hc2 : 2 * Real.cos α * Real.sin α = 2 * Real.sin α * Real.cos α := by ring
    rw [← hc1, ← hc2]
    module
  have hRu2_b2 : rotPiAround u₂ b₂ = Real.sin (2 * α) • b₁ + (-Real.cos (2 * α)) • b₂ := by
    have hu2_b2 : ⟪u₂, b₂⟫ = Real.sin α := by
      rw [hu2_exp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hb12, hfr.inner_n_n, mul_zero, zero_add, mul_one]
    rw [rotPiAround_apply hu₂, hu2_b2, hu2_exp, Real.cos_two_mul, Real.sin_two_mul,
      smul_add, smul_smul, smul_smul]
    have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have hc2 : -(2 * Real.cos α ^ 2 - 1) = 2 * Real.sin α * Real.sin α - 1 := by linarith
    rw [hc2]
    module
  have hRu2_b3 : rotPiAround u₂ b₃ = -b₃ := by
    refine rotPiAround_of_inner_eq_zero ?_
    rw [hu2_exp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hfr.inner_t_b, hfr.inner_n_b, mul_zero, mul_zero, add_zero]
  have hstep1 : ((rotPiAround u₁).trans (rotPiAround u₂)) b₁ =
      Real.cos (2 * α) • b₁ + Real.sin (2 * α) • b₂ := by
    change rotPiAround u₂ (rotPiAround u₁ b₁) = _
    rw [hRu1_b1, hRu2_b1]
  have hstep2 : ((rotPiAround u₁).trans (rotPiAround u₂)) b₂ =
      (-Real.sin (2 * α)) • b₁ + Real.cos (2 * α) • b₂ := by
    change rotPiAround u₂ (rotPiAround u₁ b₂) = _
    rw [hRu1_b2, map_neg, hRu2_b2, neg_add_rev, ← neg_smul, ← neg_smul, neg_neg, add_comm]
  have hstep3 : ((rotPiAround u₁).trans (rotPiAround u₂)) b₃ = b₃ := by
    change rotPiAround u₂ (rotPiAround u₁ b₃) = _
    rw [hRu1_b3, map_neg, hRu2_b3, neg_neg]
  refine ⟨hfr, fun m ↦ ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨ih1, ih2, ih3⟩
    have hcomp_apply : ∀ x : ℝ³,
        ((rotPiAround u₁).trans (rotPiAround u₂))^[m + 1] x =
          ((rotPiAround u₁).trans (rotPiAround u₂))
            (((rotPiAround u₁).trans (rotPiAround u₂))^[m] x) :=
      fun x ↦ Function.iterate_succ_apply' _ m x
    have hang : 2 * ((m + 1 : ℕ) : ℝ) * α = 2 * (m : ℝ) * α + 2 * α := by
      push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hcomp_apply b₁, ih1, map_add, map_smul, map_smul, hstep1, hstep2, hang,
        Real.cos_add, Real.sin_add]
      module
    · rw [hcomp_apply b₂, ih2, map_add, map_smul, map_smul, hstep1, hstep2, hang,
        Real.cos_add, Real.sin_add]
      module
    · rw [hcomp_apply b₃, ih3, hstep3]

private lemma eq_self_of_isRightHandedFrame3 {b₁ b₂ b₃ : ℝ³}
    (hfr : IsRightHandedFrame3 b₁ b₂ b₃) {f : ℝ³ → ℝ³}
    (hf_lin : ∀ a b : ℝ, ∀ u v : ℝ³, f (a • u + b • v) = a • f u + b • f v)
    (hf1 : f b₁ = b₁) (hf2 : f b₂ = b₂) (hf3 : f b₃ = b₃) (z : ℝ³) : f z = z := by
  have hf_add3 : ∀ a₁ a₂ a₃ : ℝ, f (a₁ • b₁ + a₂ • b₂ + a₃ • b₃) =
      a₁ • f b₁ + a₂ • f b₂ + a₃ • f b₃ := fun a₁ a₂ a₃ ↦ by
    have h1 := hf_lin 1 a₃ (a₁ • b₁ + a₂ • b₂) b₃
    rw [one_smul, one_smul] at h1
    rw [h1, hf_lin a₁ a₂ b₁ b₂]
  nth_rw 1 [hfr.eq_inner_smul_add z]
  rw [hf_add3, hf1, hf2, hf3, ← hfr.eq_inner_smul_add z]

private lemma linearIsometryEquiv_iterate_apply_lin (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (m : ℕ) (a b : ℝ)
    (u v : ℝ³) :
    (ρ : ℝ³ → ℝ³)^[m] (a • u + b • v) = a • (ρ : ℝ³ → ℝ³)^[m] u + b • (ρ : ℝ³ → ℝ³)^[m] v := by
  induction m generalizing a b u v with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_add, map_smul, map_smul]

/-- **General rational-angle closure theorem**: if the neighbouring symmetry-normal lines
$L_0$ and $L_1$ are coplanar and intersect at a rational angle $\alpha = p \pi / q$ ($0 < p < q$),
then `halfPeriodMap` has finite order dividing $2 q$ (`g^[2 * q] = id`) and the curve $c$ closes
periodically with period $2 q \pi$. -/
theorem periodic_modifiedFrenetCurve_of_rationalAngle {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2))
    (hcopl :
      let c := modifiedFrenetCurve κ v t₀ c₀ X₀
      tripleProduct3 (midpointCurve c (symmetryParam 1) - midpointCurve c (symmetryParam 0))
        (principalNormal c (symmetryParam 0)) (principalNormal c (symmetryParam 1)) = 0)
    {p q : ℕ} (hp_pos : 0 < p) (hpq : p < q)
    (hang :
      let c := modifiedFrenetCurve κ v t₀ c₀ X₀
      ⟪principalNormal c (symmetryParam 0), principalNormal c (symmetryParam 1)⟫ =
        Real.cos ((p : ℝ) * Real.pi / (q : ℝ))) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    let g := halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀
    (∀ x : ℝ³, g^[2 * q] x = x) ∧
      Function.Periodic c (2 * (q : ℝ) * Real.pi) := by
  intro c g
  let α : ℝ := (p : ℝ) * Real.pi / (q : ℝ)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := div_pos (mul_pos (Nat.cast_pos.mpr hp_pos) Real.pi_pos) hq_pos
  have hα_lt_pi : α < Real.pi := by
    dsimp [α]; rw [div_lt_iff₀ hq_pos]
    nlinarith [Real.pi_pos, (show (p : ℝ) < q from by exact_mod_cast hpq)]
  have hsin_ne : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi).ne'
  let N₀ := principalNormal c (symmetryParam 0)
  let N₁ := principalNormal c (symmetryParam 1)
  have hN0_norm : ‖N₀‖ = 1 := norm_principalNormal_modifiedFrenetCurve hκ hv t₀ c₀ hX₀ _
  have hN1_norm : ‖N₁‖ = 1 := norm_principalNormal_modifiedFrenetCurve hκ hv t₀ c₀ hX₀ _
  have hnonpar : cross3 N₀ N₁ ≠ 0 := by
    intro hcr
    have hlag := norm_cross3_sq N₀ N₁
    rw [hcr, norm_zero, zero_pow two_ne_zero, hN0_norm, hN1_norm, one_pow, mul_one, hang] at hlag
    have hsq : Real.sin α ^ 2 = 0 := by linarith [Real.cos_sq_add_sin_sq α]
    exact hsin_ne (sq_eq_zero_iff.mp hsq)
  obtain ⟨P₀, ⟨hP0_all, hg_fix, -⟩, -⟩ :=
    existsUnique_mem_symmetryNormalLine_of_coplanar hκ hv t₀ c₀ hX₀ hcopl hnonpar
  have hS0_fix : symmetryNormalRot (c (symmetryParam 0)) N₀ P₀ = P₀ :=
    (symmetryNormalRot_eq_self_iff hN0_norm).mpr (hP0_all 0)
  have hS1_fix : symmetryNormalRot (c (symmetryParam 1)) N₁ P₀ = P₀ :=
    (symmetryNormalRot_eq_self_iff hN1_norm).mpr (hP0_all 1)
  let R := (rotPiAround N₀).trans (rotPiAround N₁)
  have hg2_vec : ∀ z : ℝ³, g^[2] (P₀ + z) = P₀ + R z := fun z ↦ by
    have h := symmetryNormalRot_one_comp_zero_eq_iterate_two hκ hv t₀ c₀ hX₀ (P₀ + z)
    dsimp only at h; rw [← h]
    have hS0 : symmetryNormalRot (c (symmetryParam 0)) N₀ (P₀ + z) = P₀ + rotPiAround N₀ z := by
      rw [symmetryNormalRot_add_vec, hS0_fix]
    have hS1 : symmetryNormalRot (c (symmetryParam 1)) N₁ (P₀ + rotPiAround N₀ z) =
        P₀ + R z := by
      rw [symmetryNormalRot_add_vec, hS1_fix]; rfl
    exact (congrArg (symmetryNormalRot (c (symmetryParam 1)) N₁) hS0).trans hS1
  have hg_iter : ∀ m : ℕ, ∀ z : ℝ³, g^[2 * m] (P₀ + z) = P₀ + R^[m] z := fun m z ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, Function.iterate_add_apply, ih, hg2_vec,
        Function.iterate_succ_apply']
  obtain ⟨hfr, hrot⟩ := iterate_rotPiAround_comp_basis hN0_norm hN1_norm hang hsin_ne
  have hRq_id : ∀ z : ℝ³, R^[q] z = z := by
    have hq := hrot q
    have harg : 2 * (q : ℝ) * α = (2 * p : ℕ) * Real.pi := by
      dsimp [α]; push_cast; field_simp [hq_pos.ne']
    have hcos_q : Real.cos (2 * (q : ℝ) * α) = 1 := by
      rw [harg, Real.cos_nat_mul_pi]; simp [pow_mul]
    have hsin_q : Real.sin (2 * (q : ℝ) * α) = 0 := by rw [harg, Real.sin_nat_mul_pi]
    rw [hcos_q, hsin_q, neg_zero, zero_smul, one_smul] at hq
    have h1 : R^[q] N₀ = N₀ := by simpa only [add_zero] using hq.1
    have h2 : R^[q] ((Real.sin α)⁻¹ • (N₁ - Real.cos α • N₀)) =
        (Real.sin α)⁻¹ • (N₁ - Real.cos α • N₀) := by
      simpa only [zero_smul, one_smul, zero_add] using hq.2.1
    exact eq_self_of_isRightHandedFrame3 hfr
      (fun a b u v ↦ linearIsometryEquiv_iterate_apply_lin R q a b u v) h1 h2 hq.2.2
  have hg2q_id : ∀ x : ℝ³, g^[2 * q] x = x := fun x ↦ by
    have hx : x = P₀ + (x - P₀) := (add_sub_cancel P₀ x).symm
    nth_rw 1 [hx]; rw [hg_iter q (x - P₀), hRq_id (x - P₀), add_sub_cancel]
  refine ⟨hg2q_id, fun t ↦ ?_⟩
  have hiter := iterate_even_halfPeriodMap_modifiedFrenetCurve hκ hv.contDiff_one hv.pos
    hv.add_pi t₀ c₀ hX₀ q t
  exact (hiter.symm.trans (hg2q_id (c t)))

private lemma isCccAutoevolute_of_halfPeriod_shift {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2))
    {n : ℕ} (hn_odd : Odd n) (hn_pos : 0 < n)
    (hgn : ∀ x : ℝ³, (halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀)^[n] x = x) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    IsCccAutoevolute c κ ∧
      Function.Periodic c (2 * (n : ℝ) * Real.pi) ∧
      ∀ t : ℝ, curveEvolute c (t + (n : ℝ) * Real.pi) = c t := by
  intro c
  let g := halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀
  obtain ⟨m, rfl⟩ := hn_odd
  have hev_fn : ∀ t : ℝ, curveEvolute c (t + (2 * (m : ℝ) + 1) * Real.pi) = c t := fun t ↦ by
    have hodd := iterate_odd_halfPeriodMap_modifiedFrenetCurve hκ hv.contDiff_one hv.pos hv.add_pi
      t₀ c₀ hX₀ m t
    dsimp only at hodd; rw [← hodd]; exact hgn (c t)
  have hper : Function.Periodic c (2 * ((2 * m + 1 : ℕ) : ℝ) * Real.pi) := fun t ↦ by
    have heven := iterate_even_halfPeriodMap_modifiedFrenetCurve hκ hv.contDiff_one hv.pos
      hv.add_pi t₀ c₀ hX₀ (2 * m + 1) t
    have hiter : g^[2 * (2 * m + 1)] (c t) = c t := by
      have h2 : 2 * (2 * m + 1) = (2 * m + 1) + (2 * m + 1) := by ring
      rw [h2, Function.iterate_add_apply, hgn (g^[2 * m + 1] (c t)), hgn (c t)]
    exact heven.symm.trans hiter
  have hrange : Set.range (curveEvolute c) = Set.range c := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t - ((2 * m + 1 : ℕ) : ℝ) * Real.pi, ?_⟩
      have h := hev_fn (t - ((2 * m + 1 : ℕ) : ℝ) * Real.pi)
      have harg : t - ((2 * m + 1 : ℕ) : ℝ) * Real.pi + (2 * (m : ℝ) + 1) * Real.pi = t := by
        push_cast; ring
      rw [harg] at h; exact h.symm
    · rintro ⟨t, rfl⟩
      refine ⟨t + ((2 * m + 1 : ℕ) : ℝ) * Real.pi, ?_⟩
      push_cast; exact hev_fn t
  have hc3 : ContDiff ℝ 3 c :=
    contDiff_modifiedFrenetCurve_succ (n := 2) κ (hv.contDiff_coe 2) hv.pos t₀ c₀ X₀
  have hT_pos : 0 < 2 * ((2 * m + 1 : ℕ) : ℝ) * Real.pi := by
    have hn_r : (0 : ℝ) < (2 * m + 1 : ℕ) := Nat.cast_pos.mpr hn_pos
    positivity
  refine ⟨⟨hc3, hκ, fun t ↦ deriv_modifiedFrenetCurve_ne_zero κ hv.continuous hv.pos t₀ c₀ hX₀ t,
    fun t ↦ frenetCurvature_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ t,
    ⟨2 * ((2 * m + 1 : ℕ) : ℝ) * Real.pi, hT_pos, hper⟩, hrange⟩, hper, ?_⟩
  intro t; push_cast; exact hev_fn t

private lemma quarterSymmetry_commonPoint {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2))
    (hcopl :
      let c := modifiedFrenetCurve κ v t₀ c₀ X₀
      let X := modifiedFrenetFrame κ v t₀ X₀
      tripleProduct3 (midpointCurve c Real.pi - midpointCurve c (Real.pi / 2))
        (X (Real.pi / 2) 1) ((√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)) = 0)
    (hnonpar :
      let X := modifiedFrenetFrame κ v t₀ X₀
      cross3 (X (Real.pi / 2) 1) ((√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)) ≠ 0) :
    let X := modifiedFrenetFrame κ v t₀ X₀
    let N₀ := X (Real.pi / 2) 1
    let eπ := quarterAxis κ v t₀ X₀
    ∃ P₀ : ℝ³, ∀ z : ℝ³,
      halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀ (P₀ + z) =
        P₀ + ((rotPiAround N₀).trans (rotPiAround eπ)) z := by
  intro X N₀ eπ
  let c := modifiedFrenetCurve κ v t₀ c₀ X₀
  have hN0_eq : N₀ = principalNormal c (symmetryParam 0) := by
    dsimp [N₀, X, c]
    rw [symmetryParam_zero, principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀]
  have hN0_eq' : N₀ = principalNormal c (Real.pi / 2) := by
    rw [hN0_eq, symmetryParam_zero]
  have hN0_norm : ‖N₀‖ = 1 :=
    (isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hv.ne_zero t₀ hX₀ (Real.pi / 2)).norm_n
  have heπ_norm : ‖eπ‖ = 1 := norm_quarterAxis κ hv.continuous hv.ne_zero t₀ hX₀
  obtain ⟨s₀, sπ, hP_inter⟩ := exists_line_intersection_of_coplanar hN0_norm heπ_norm hcopl hnonpar
  let P₀ := midpointCurve c (Real.pi / 2) + s₀ • N₀
  have hκ0 : frenetCurvature c (symmetryParam 0) = κ :=
    frenetCurvature_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ (symmetryParam 0)
  have hP0_0 : P₀ ∈ symmetryNormalLine c 0 := by
    rw [mem_symmetryNormalLine_iff_midpoint hκ0]
    refine ⟨s₀, ?_⟩
    change midpointCurve c (Real.pi / 2) + s₀ • N₀ =
      midpointCurve c (symmetryParam 0) + s₀ • principalNormal c (symmetryParam 0)
    rw [symmetryParam_zero, hN0_eq']
  have hS0_fix : symmetryNormalRot (c (symmetryParam 0)) (principalNormal c (symmetryParam 0)) P₀ =
      P₀ :=
    (symmetryNormalRot_eq_self_iff (hN0_eq ▸ hN0_norm)).mpr hP0_0
  have hWπ_fix : quarterSymmetryRot κ v t₀ c₀ X₀ P₀ = P₀ := by
    rw [quarterSymmetryRot_def, symmetryNormalRot_eq_self_iff heπ_norm]
    exact ⟨sπ, hP_inter⟩
  refine ⟨P₀, fun z ↦ ?_⟩
  have h := quarterSymmetryRot_comp_symmetryNormalRot_zero hκ hv t₀ c₀ hX₀ (P₀ + z)
  dsimp only at h; rw [← h]
  have hS0 : symmetryNormalRot (c (symmetryParam 0)) (principalNormal c (symmetryParam 0))
      (P₀ + z) = P₀ + rotPiAround N₀ z := by
    rw [symmetryNormalRot_add_vec, hS0_fix, hN0_eq]
  have hW : quarterSymmetryRot κ v t₀ c₀ X₀ (P₀ + rotPiAround N₀ z) =
      P₀ + ((rotPiAround N₀).trans (rotPiAround eπ)) z := by
    rw [quarterSymmetryRot_add_vec, hWπ_fix]; rfl
  exact (congrArg (quarterSymmetryRot κ v t₀ c₀ X₀) hS0).trans hW

private lemma halfPeriod_quarterSymmetry_iterate_vec {v : ℝ → ℝ} (κ : ℝ)
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (P₀ : ℝ³)
    (hg_vec : ∀ z : ℝ³,
      halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀ (P₀ + z) =
        P₀ + ((rotPiAround (modifiedFrenetFrame κ v t₀ X₀ (Real.pi / 2) 1)).trans
          (rotPiAround (quarterAxis κ v t₀ X₀))) z)
    (m : ℕ) (z : ℝ³) :
    (halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀)^[m] (P₀ + z) =
      P₀ + ((rotPiAround (modifiedFrenetFrame κ v t₀ X₀ (Real.pi / 2) 1)).trans
        (rotPiAround (quarterAxis κ v t₀ X₀)))^[m] z := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg_vec]

private lemma odd_quarterSymmetry_rot_eq_id {n k : ℕ} (hk_even : Even k) (hk_pos : 0 < k)
    (hkn : k < n) {N₀ eπ : ℝ³} (hN₀ : ‖N₀‖ = 1) (heπ : ‖eπ‖ = 1)
    (hang : ⟪N₀, eπ⟫ = Real.cos ((k : ℝ) * Real.pi / (2 * (n : ℝ))) ∨
      ⟪N₀, eπ⟫ = -Real.cos ((k : ℝ) * Real.pi / (2 * (n : ℝ)))) (z : ℝ³) :
    ((rotPiAround N₀).trans (rotPiAround eπ))^[n] z = z := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let α : ℝ := (k : ℝ) * Real.pi / (2 * (n : ℝ))
  have hα_pos : 0 < α := div_pos (mul_pos (Nat.cast_pos.mpr hk_pos) Real.pi_pos) (by positivity)
  have hα_lt_pi2 : α < Real.pi / 2 := by
    dsimp [α]; rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hk_lt : (k : ℝ) < n := by exact_mod_cast hkn
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin α ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hα_pos (lt_trans hα_lt_pi2 (half_lt_self Real.pi_pos))).ne'
  let R := (rotPiAround N₀).trans (rotPiAround eπ)
  obtain ⟨j, hj⟩ := hk_even
  rcases hang with hpos | hneg
  · obtain ⟨hfr, hrot⟩ := iterate_rotPiAround_comp_basis hN₀ heπ hpos hsin_ne
    have hqn := hrot n
    have harg : 2 * (n : ℝ) * α = (2 * j : ℕ) * Real.pi := by
      dsimp [α]; rw [hj]; push_cast; field_simp [hn_pos.ne']; ring
    have hcos_n : Real.cos (2 * (n : ℝ) * α) = 1 := by
      rw [harg, Real.cos_nat_mul_pi]; simp [pow_mul]
    have hsin_n : Real.sin (2 * (n : ℝ) * α) = 0 := by rw [harg, Real.sin_nat_mul_pi]
    rw [hcos_n, hsin_n, neg_zero, zero_smul, one_smul] at hqn
    have h1 : R^[n] N₀ = N₀ := by simpa only [add_zero] using hqn.1
    have h2 : R^[n] ((Real.sin α)⁻¹ • (eπ - Real.cos α • N₀)) =
        (Real.sin α)⁻¹ • (eπ - Real.cos α • N₀) := by
      simpa only [zero_smul, one_smul, zero_add] using hqn.2.1
    exact eq_self_of_isRightHandedFrame3 hfr
      (fun a b u v ↦ linearIsometryEquiv_iterate_apply_lin R n a b u v) h1 h2 hqn.2.2 z
  · have hcos_supp : ⟪N₀, eπ⟫ = Real.cos (Real.pi - α) := by rw [Real.cos_pi_sub]; exact hneg
    have hsin_supp : Real.sin (Real.pi - α) ≠ 0 := by rw [Real.sin_pi_sub]; exact hsin_ne
    obtain ⟨hfr, hrot⟩ := iterate_rotPiAround_comp_basis hN₀ heπ hcos_supp hsin_supp
    have hqn := hrot n
    have hjn : j ≤ n := by omega
    have harg : 2 * (n : ℝ) * (Real.pi - α) = (2 * (n - j) : ℕ) * Real.pi := by
      have hk_r : (k : ℝ) = 2 * (j : ℝ) := by rw [hj]; push_cast; ring
      have hnj_r : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn
      dsimp [α]
      rw [hk_r]
      push_cast
      rw [hnj_r]
      field_simp [hn_pos.ne']
    have hcos_n : Real.cos (2 * (n : ℝ) * (Real.pi - α)) = 1 := by
      rw [harg, Real.cos_nat_mul_pi]; simp [pow_mul]
    have hsin_n : Real.sin (2 * (n : ℝ) * (Real.pi - α)) = 0 := by rw [harg, Real.sin_nat_mul_pi]
    rw [hcos_n, hsin_n, neg_zero, zero_smul, one_smul] at hqn
    have h1 : R^[n] N₀ = N₀ := by simpa only [add_zero] using hqn.1
    have h2 : R^[n] ((Real.sin (Real.pi - α))⁻¹ • (eπ - Real.cos (Real.pi - α) • N₀)) =
        (Real.sin (Real.pi - α))⁻¹ • (eπ - Real.cos (Real.pi - α) • N₀) := by
      simpa only [zero_smul, one_smul, zero_add] using hqn.2.1
    exact eq_self_of_isRightHandedFrame3 hfr
      (fun a b u v ↦ linearIsometryEquiv_iterate_apply_lin R n a b u v) h1 h2 hqn.2.2 z

/-- **Headline odd-$n$/even-$k$ `ccc`-autoevolute theorem (quarter-symmetry form,
`autoevolute3.tex` lines 186–188, 222–223)**: if the symmetry-normal line $L_0$ at $\pi / 2$ and
the quarter-symmetry axis $M_\pi$ at $\pi$ are coplanar and intersect at angle $k \pi / (2 n)$
with `Odd n`, `3 ≤ n`, `Even k`, `0 < k < n`, then `modifiedFrenetCurve κ v t₀ c₀ X₀` is a
genuine `IsCccAutoevolute` of period $2 n \pi$ satisfying $\tilde{c}(t + n \pi) = c(t)$ for all
$t \in \mathbb{R}$. -/
theorem isCccAutoevolute_modifiedFrenetCurve_of_quarterSymmetry
    {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v)
    {n k : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) (hk_even : Even k) (hk_pos : 0 < k) (hkn : k < n)
    (t₀ : ℝ) (c₀ : EuclideanSpace ℝ (Fin 3))
    {X₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2))
    (hcopl :
      let c := modifiedFrenetCurve κ v t₀ c₀ X₀
      let X := modifiedFrenetFrame κ v t₀ X₀
      tripleProduct3 (midpointCurve c Real.pi - midpointCurve c (Real.pi / 2))
        (X (Real.pi / 2) 1) ((√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)) = 0)
    (hang :
      let X := modifiedFrenetFrame κ v t₀ X₀
      ⟪X (Real.pi / 2) 1, (√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)⟫ =
        Real.cos ((k : ℝ) * Real.pi / (2 * (n : ℝ)))) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    IsCccAutoevolute c κ ∧
      Function.Periodic c (2 * (n : ℝ) * Real.pi) ∧
      ∀ t : ℝ, curveEvolute c (t + (n : ℝ) * Real.pi) = c t := by
  intro c
  let X := modifiedFrenetFrame κ v t₀ X₀
  let N₀ := X (Real.pi / 2) 1
  let eπ := quarterAxis κ v t₀ X₀
  let g := halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀
  have hN0_norm : ‖N₀‖ = 1 :=
    (isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hv.ne_zero t₀ hX₀ (Real.pi / 2)).norm_n
  have heπ_norm : ‖eπ‖ = 1 := norm_quarterAxis κ hv.continuous hv.ne_zero t₀ hX₀
  have hα_pos : 0 < (k : ℝ) * Real.pi / (2 * (n : ℝ)) :=
    div_pos (mul_pos (Nat.cast_pos.mpr hk_pos) Real.pi_pos) (by positivity)
  have hα_lt_pi2 : (k : ℝ) * Real.pi / (2 * (n : ℝ)) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hk_lt : (k : ℝ) < n := by exact_mod_cast hkn
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin ((k : ℝ) * Real.pi / (2 * (n : ℝ))) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hα_pos (lt_trans hα_lt_pi2 (half_lt_self Real.pi_pos))).ne'
  have hnonpar_eπ : cross3 N₀ eπ ≠ 0 := by
    intro hcr
    have hlag := norm_cross3_sq N₀ eπ
    rw [hcr, norm_zero, zero_pow two_ne_zero, hN0_norm, heπ_norm, one_pow, mul_one] at hlag
    change 0 = 1 - ⟪X (Real.pi / 2) 1, (√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)⟫ ^ 2 at hlag
    rw [hang] at hlag
    have hsq : Real.sin ((k : ℝ) * Real.pi / (2 * (n : ℝ))) ^ 2 = 0 := by
      linarith [Real.cos_sq_add_sin_sq ((k : ℝ) * Real.pi / (2 * (n : ℝ)))]
    exact hsin_ne (sq_eq_zero_iff.mp hsq)
  obtain ⟨P₀, hg_vec⟩ := quarterSymmetry_commonPoint hκ hv t₀ c₀ hX₀ hcopl hnonpar_eπ
  have hgn_id : ∀ x : ℝ³, g^[n] x = x := fun x ↦ by
    have hx : x = P₀ + (x - P₀) := (add_sub_cancel P₀ x).symm
    nth_rw 1 [hx]
    rw [halfPeriod_quarterSymmetry_iterate_vec κ hv t₀ c₀ hX₀ P₀ hg_vec n (x - P₀),
      odd_quarterSymmetry_rot_eq_id hk_even hk_pos hkn hN0_norm heπ_norm (Or.inl hang),
      add_sub_cancel]
  exact isCccAutoevolute_of_halfPeriod_shift hκ hv t₀ c₀ hX₀ hn_odd (by omega) hgn_id

/-- **Headline odd-$n$/even-$k$ `ccc`-autoevolute theorem (neighbouring symmetry-normals form,
`autoevolute3.tex` lines 186–188, 222–223)**: if the neighbouring symmetry-normal lines $L_0$ and
$L_1$ are coplanar and intersect at angle $(n - k) \pi / n$ with `Odd n`, `3 ≤ n`, `Even k`,
`0 < k < n`, then `modifiedFrenetCurve κ v t₀ c₀ X₀` is a genuine `IsCccAutoevolute` of period
$2 n \pi$ satisfying $\tilde{c}(t + n \pi) = c(t)$ for all $t \in \mathbb{R}$. -/
theorem isCccAutoevolute_modifiedFrenetCurve_of_symmetryNormalAngle
    {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v)
    {n k : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) (hk_even : Even k) (hk_pos : 0 < k) (hkn : k < n)
    (t₀ : ℝ) (c₀ : EuclideanSpace ℝ (Fin 3))
    {X₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2))
    (hcopl :
      let c := modifiedFrenetCurve κ v t₀ c₀ X₀
      tripleProduct3 (midpointCurve c (symmetryParam 1) - midpointCurve c (symmetryParam 0))
        (principalNormal c (symmetryParam 0)) (principalNormal c (symmetryParam 1)) = 0)
    (hang :
      let c := modifiedFrenetCurve κ v t₀ c₀ X₀
      ⟪principalNormal c (symmetryParam 0), principalNormal c (symmetryParam 1)⟫ =
        Real.cos (((n - k : ℕ) : ℝ) * Real.pi / (n : ℝ))) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    IsCccAutoevolute c κ ∧
      Function.Periodic c (2 * (n : ℝ) * Real.pi) ∧
      ∀ t : ℝ, curveEvolute c (t + (n : ℝ) * Real.pi) = c t := by
  intro c
  let X := modifiedFrenetFrame κ v t₀ X₀
  let N₀ := principalNormal c (symmetryParam 0)
  let N₁ := principalNormal c (symmetryParam 1)
  let eπ := quarterAxis κ v t₀ X₀
  let g := halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀
  have hN0_eq : N₀ = X (Real.pi / 2) 1 := by
    dsimp [N₀, X, c]
    rw [symmetryParam_zero, principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀]
  have hN0_norm : ‖N₀‖ = 1 := by
    rw [hN0_eq]
    exact (isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hv.ne_zero t₀ hX₀
      (Real.pi / 2)).norm_n
  have heπ_norm : ‖eπ‖ = 1 := norm_quarterAxis κ hv.continuous hv.ne_zero t₀ hX₀
  have hN1_norm : ‖N₁‖ = 1 := by
    dsimp [N₁]
    rw [principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ (symmetryParam 1)]
    exact (isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hv.ne_zero t₀ hX₀
      (symmetryParam 1)).norm_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let β : ℝ := ((n - k : ℕ) : ℝ) * Real.pi / (n : ℝ)
  have hβ_pos : 0 < β := div_pos
    (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)) Real.pi_pos) hn_pos
  have hβ_lt_pi : β < Real.pi := by
    dsimp [β]; rw [div_lt_iff₀ hn_pos]
    have hnk : ((n - k : ℕ) : ℝ) < n := by exact_mod_cast (by omega : n - k < n)
    nlinarith [Real.pi_pos]
  have hsin_β : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt_pi).ne'
  have hnonpar : cross3 N₀ N₁ ≠ 0 := by
    intro hcr
    have hlag := norm_cross3_sq N₀ N₁
    rw [hcr, norm_zero, zero_pow two_ne_zero, hN0_norm, hN1_norm, one_pow, mul_one, hang] at hlag
    have hsq : Real.sin β ^ 2 = 0 := by linarith [Real.cos_sq_add_sin_sq β]
    exact hsin_β (sq_eq_zero_iff.mp hsq)
  obtain ⟨P₀, ⟨hP0_all, _, hW_fix⟩, -⟩ :=
    existsUnique_mem_symmetryNormalLine_of_coplanar hκ hv t₀ c₀ hX₀ hcopl hnonpar
  have hS0_fix : symmetryNormalRot (c (symmetryParam 0)) N₀ P₀ = P₀ :=
    (symmetryNormalRot_eq_self_iff hN0_norm).mpr (hP0_all 0)
  have hRπ_N0 : rotPiAround eπ N₀ = -N₁ := by
    have h0 := rotPiAround_quarterAxis_comp_zero_eq_halfPeriodRot hκ hv t₀ c₀ hX₀ N₀
    dsimp only at h0; rw [rotPiAround_self] at h0
    have hρN0 : halfPeriodRot κ hv.continuous hv.ne_zero t₀ t₀ hX₀ N₀ = -N₁ := by
      dsimp [N₀, N₁]
      rw [symmetryParam_zero, show symmetryParam 1 = Real.pi / 2 + Real.pi by
          rw [symmetryParam_def]; push_cast; ring,
        principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ (Real.pi / 2),
        principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀
          (Real.pi / 2 + Real.pi)]
      exact (halfPeriodRot_modifiedFrenetFrame κ hv.continuous hv.ne_zero hv.add_pi t₀ t₀ hX₀
        (Real.pi / 2)).2.1
    exact h0.trans hρN0
  have hinner_N0_N1 : ⟪N₀, N₁⟫ = 1 - 2 * ⟪N₀, eπ⟫ ^ 2 := by
    have hR := congrArg (fun z : ℝ³ ↦ -⟪N₀, z⟫) hRπ_N0
    have hcomm : ⟪eπ, N₀⟫ = ⟪N₀, eπ⟫ := real_inner_comm _ _
    rw [rotPiAround_apply heπ_norm, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hN0_norm, one_pow, hcomm,
      inner_neg_right, neg_neg] at hR
    linarith
  let α₀ : ℝ := (k : ℝ) * Real.pi / (2 * (n : ℝ))
  have hcos_sq_eq : ⟪N₀, eπ⟫ ^ 2 = Real.cos α₀ ^ 2 := by
    have hcos_β : Real.cos β = -Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := by
      have harg : β = Real.pi - (k : ℝ) * Real.pi / (n : ℝ) := by
        dsimp [β]; rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']
      rw [harg, Real.cos_pi_sub]
    have hcos_dbl : Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) = 2 * Real.cos α₀ ^ 2 - 1 := by
      have harg : (k : ℝ) * Real.pi / (n : ℝ) = 2 * α₀ := by dsimp [α₀]; ring
      rw [harg, Real.cos_two_mul]
    rw [hang, hcos_β, hcos_dbl] at hinner_N0_N1
    linarith
  have hcos_or : ⟪X (Real.pi / 2) 1, eπ⟫ = Real.cos α₀ ∨
      ⟪X (Real.pi / 2) 1, eπ⟫ = -Real.cos α₀ := by
    rw [← hN0_eq]; exact sq_eq_sq_iff_eq_or_eq_neg.mp hcos_sq_eq
  let R := (rotPiAround (X (Real.pi / 2) 1)).trans (rotPiAround eπ)
  have hg_vec : ∀ z : ℝ³, g (P₀ + z) = P₀ + R z := fun z ↦ by
    have h := quarterSymmetryRot_comp_symmetryNormalRot_zero hκ hv t₀ c₀ hX₀ (P₀ + z)
    dsimp only at h
    rw [show halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀ (P₀ + z) = g (P₀ + z) from rfl] at h
    rw [← h]
    have hS0 : symmetryNormalRot (c (symmetryParam 0)) N₀ (P₀ + z) =
        P₀ + rotPiAround (X (Real.pi / 2) 1) z := by
      rw [symmetryNormalRot_add_vec, hS0_fix, hN0_eq]
    have hW : quarterSymmetryRot κ v t₀ c₀ X₀ (P₀ + rotPiAround (X (Real.pi / 2) 1) z) =
        P₀ + R z := by
      rw [quarterSymmetryRot_add_vec, hW_fix]; rfl
    exact (congrArg (quarterSymmetryRot κ v t₀ c₀ X₀) hS0).trans hW
  have hN0'_norm : ‖X (Real.pi / 2) 1‖ = 1 := hN0_eq ▸ hN0_norm
  have hgn_id : ∀ x : ℝ³, g^[n] x = x := fun x ↦ by
    have hx : x = P₀ + (x - P₀) := (add_sub_cancel P₀ x).symm
    nth_rw 1 [hx]
    rw [halfPeriod_quarterSymmetry_iterate_vec κ hv t₀ c₀ hX₀ P₀ hg_vec n (x - P₀),
      odd_quarterSymmetry_rot_eq_id hk_even hk_pos hkn hN0'_norm heπ_norm hcos_or,
      add_sub_cancel]
  exact isCccAutoevolute_of_halfPeriod_shift hκ hv t₀ c₀ hX₀ hn_odd (by omega) hgn_id

end Papers.arxiv_2102_00832
