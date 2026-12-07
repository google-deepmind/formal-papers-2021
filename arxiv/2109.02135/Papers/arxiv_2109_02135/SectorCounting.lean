module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhituo Wang, "On the sector counting
   lemma", arXiv:2109.02135 (v3), https://arxiv.org/abs/2109.02135, DOI:
   https://doi.org/10.1007/s11005-021-01463-5. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02135.FermiCurveDefs
public import Papers.arxiv_2109_02135.FermiCurveExamples
public import Papers.arxiv_2109_02135.PreimagePacking
public import Papers.arxiv_2109_02135.ParallelogramLemma

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Sector Counting Definitions, Existence, Packing Bound, and Single-Scale Counterexamples

Formalization of the sector vector-sum definition in Section 4.1 (`LMPrevised1.tex`, lines 401–404)
and the single-scale sector counting material in Section 4.2 (`LMPrevised1.tex`, lines 513–562) of
Zhituo Wang, *"On the sector counting lemma"* (`arXiv:2109.02135v3`), under standard Lean axioms.
Includes sector vector sums, rectangular sectors, `Mom_{2n-1}`, momentum-conserving sector
configurations, two-scale `Cons` definitions, existence of collar-sector sectorizations on arbitrary
Fermi curves, the sound box-packing bound for Example 4.1, and standard-Lean-axioms disproofs of
Proposition `\label{pro2a}` and Theorem `\label{pro2}` (two-scale `\label{pro3}` and Example 4.2 are
formalized in `Papers.arxiv_2109_02135.TwoScaleSectorCounting`).

## Main declarations

* `Papers.arxiv_2109_02135.sectorVectorSum`, `Papers.arxiv_2109_02135.sectorTupleSum`,
  `Papers.arxiv_2109_02135.rectSector`, `Papers.arxiv_2109_02135.momSet`,
  `Papers.arxiv_2109_02135.IsMomentumConserving`, `Papers.arxiv_2109_02135.consSectors`,
  `Papers.arxiv_2109_02135.consSectorsMulti`, `Papers.arxiv_2109_02135.setDist`.
* `Papers.arxiv_2109_02135.exists_collarSector_isSectorization`,
  `Papers.arxiv_2109_02135.circleFermiCurve_standing_hypotheses`,
  `Papers.arxiv_2109_02135.tripodFermiCurve_standing_hypotheses`.
* `Papers.arxiv_2109_02135.example4_1_box_bound`.
* `Papers.arxiv_2109_02135.not_pro2a`, `Papers.arxiv_2109_02135.not_pro2`.

## Source correspondence

* `LMPrevised1.tex`, Section 4.1 (lines 401–404) and Section 4.2
  (lines 513–562):
  - Vector sum of sectors (lines 401–404): `sectorVectorSum`, `sectorTupleSum`.
  - Rectangular sectors & `Mom_{2n-1}` (lines 513–518): `rectSector`, `momSet`.
  - Momentum-conserving configurations & `Cons` (lines 519–522, 558–562):
    `IsMomentumConserving`, `consSectors`, `consSectorsMulti`.
  - Proposition `\label{pro2a}` (lines 524–533): refuted in `not_pro2a`.
  - Example 4.1 (lines 536–542): sound packing bound in `example4_1_box_bound`.
  - Theorem `\label{pro2}` (lines 544–556): refuted in `not_pro2`.
-/

public section

namespace Papers.arxiv_2109_02135

open Filter Function MeasureTheory Measure Metric Module Set Topology EuclideanGeometry
open scoped Real InnerProductSpace EuclideanSpace ENNReal NNReal

/-! ### Section 1: Sector Vector Sums, Rectangular Sectors, Momentum Sets, and Set Distance -/

/-- Vector sum `s₁ + s₂ := {k₁ + k₂ | k₁ ∈ s₁, k₂ ∈ s₂}` of two sectors in `Plane`. -/
def sectorVectorSum (s₁ s₂ : Set Plane) : Set Plane :=
  {q : Plane | ∃ k₁ ∈ s₁, ∃ k₂ ∈ s₂, k₁ + k₂ = q}

/-- Definitional equality for `sectorVectorSum`. -/
theorem sectorVectorSum_def (s₁ s₂ : Set Plane) :
    sectorVectorSum s₁ s₂ = {q : Plane | ∃ k₁ ∈ s₁, ∃ k₂ ∈ s₂, k₁ + k₂ = q} := by rfl

/-- Membership characterization for `sectorVectorSum`. -/
@[simp, grind =]
theorem mem_sectorVectorSum {s₁ s₂ : Set Plane} {q : Plane} :
    q ∈ sectorVectorSum s₁ s₂ ↔ ∃ k₁ ∈ s₁, ∃ k₂ ∈ s₂, k₁ + k₂ = q := Iff.rfl

/-- `sectorVectorSum s₁ s₂` equals the `sumMap` image of `s₁ ×ˢ s₂` inside `ProdPlane`. -/
theorem sectorVectorSum_eq_image_sumMap (s₁ s₂ : Set Plane) :
    sectorVectorSum s₁ s₂ = sumMap '' ((WithLp.equiv 2 (Plane × Plane)) ⁻¹' (s₁ ×ˢ s₂)) := by
  ext q; constructor
  · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    exact ⟨WithLp.toLp 2 (k₁, k₂), ⟨hk₁, hk₂⟩, sumMap_apply _⟩
  · rintro ⟨z, ⟨hk₁, hk₂⟩, rfl⟩
    exact ⟨z.fst, hk₁, z.snd, hk₂, (sumMap_apply z).symm⟩

/-- Tuple vector sum `{∑ i, k i | ∀ i, k i ∈ s i}` of `n` sectors in `Plane`. -/
def sectorTupleSum {n : ℕ} (s : Fin n → Set Plane) : Set Plane :=
  {q : Plane | ∃ k : Fin n → Plane, (∀ i, k i ∈ s i) ∧ ∑ i, k i = q}

/-- Definitional equality for `sectorTupleSum`. -/
theorem sectorTupleSum_def {n : ℕ} (s : Fin n → Set Plane) :
    sectorTupleSum s = {q : Plane | ∃ k : Fin n → Plane, (∀ i, k i ∈ s i) ∧ ∑ i, k i = q} := by
  rfl

/-- Membership characterization for `sectorTupleSum`. -/
@[simp, grind =]
theorem mem_sectorTupleSum {n : ℕ} {s : Fin n → Set Plane} {q : Plane} :
    q ∈ sectorTupleSum s ↔ ∃ k : Fin n → Plane, (∀ i, k i ∈ s i) ∧ ∑ i, k i = q := Iff.rfl

/-- Rectangular sector `s_{Λ,l}(k)` of tangential length `l` and normal width `Λ` centered at
`k` with respect to the Fermi curve `F`. -/
def rectSector (F : FermiCurve) (Λ l : ℝ) (k : Plane) : Set Plane :=
  {x : Plane | |⟪x - k, F.unitTangent k⟫_ℝ| ≤ l / 2 ∧ |⟪x - k, F.inwardNormal k⟫_ℝ| ≤ Λ / 2}

/-- Unapplied definitional equality for `rectSector`. -/
theorem rectSector_def (F : FermiCurve) (Λ l : ℝ) :
    rectSector F Λ l = fun k ↦
      {x : Plane | |⟪x - k, F.unitTangent k⟫_ℝ| ≤ l / 2 ∧
        |⟪x - k, F.inwardNormal k⟫_ℝ| ≤ Λ / 2} := by rfl

/-- Membership characterization for `rectSector`. -/
@[simp, grind =]
theorem mem_rectSector {F : FermiCurve} {Λ l : ℝ} {k x : Plane} :
    x ∈ rectSector F Λ l k ↔
      |⟪x - k, F.unitTangent k⟫_ℝ| ≤ l / 2 ∧ |⟪x - k, F.inwardNormal k⟫_ℝ| ≤ Λ / 2 := Iff.rfl

/-- Every point `k` belongs to its own rectangular sector when `0 ≤ Λ` and `0 ≤ l`. -/
theorem mem_rectSector_self {F : FermiCurve} {Λ l : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 ≤ l) (k : Plane) :
    k ∈ rectSector F Λ l k := by
  simp only [mem_rectSector, sub_self, inner_zero_left, abs_zero]
  exact ⟨by linarith, by linarith⟩

/-- Momentum-conservation tuple set `Mom_{2n-1}(Γ, p)` for rectangular sectors `s_{Λ,l}`. -/
def momSet (F : FermiCurve) (Λ l : ℝ) (Γ : Set Plane) (p : Plane) (n : ℕ) :
    Set (Fin (2 * n - 1) → Plane) :=
  {k | (∀ i, k i ∈ Γ) ∧ ∃ x : Fin (2 * n - 1) → Plane,
    (∀ i, x i ∈ rectSector F Λ l (k i)) ∧ (∑ i, x i) ∈ rectSector F Λ l p}

/-- Definitional equality for `momSet`. -/
theorem momSet_def (F : FermiCurve) (Λ l : ℝ) (Γ : Set Plane) (p : Plane) (n : ℕ) :
    momSet F Λ l Γ p n =
      {k | (∀ i, k i ∈ Γ) ∧ ∃ x : Fin (2 * n - 1) → Plane,
        (∀ i, x i ∈ rectSector F Λ l (k i)) ∧ (∑ i, x i) ∈ rectSector F Λ l p} := by rfl

/-- Membership characterization for `momSet`. -/
@[simp, grind =]
theorem mem_momSet {F : FermiCurve} {Λ l : ℝ} {Γ : Set Plane} {p : Plane} {n : ℕ}
    {k : Fin (2 * n - 1) → Plane} :
    k ∈ momSet F Λ l Γ p n ↔
      (∀ i, k i ∈ Γ) ∧ ∃ x : Fin (2 * n - 1) → Plane,
        (∀ i, x i ∈ rectSector F Λ l (k i)) ∧ (∑ i, x i) ∈ rectSector F Λ l p := Iff.rfl

/-- A tuple of sectors `(s₁, ..., sₙ)` is consistent with momentum conservation if there exist
`k_i ∈ s_i` with `∑ i, k_i = 0`. -/
def IsMomentumConserving {n : ℕ} (s : Fin n → Set Plane) : Prop :=
  ∃ k : Fin n → Plane, (∀ i, k i ∈ s i) ∧ ∑ i, k i = 0

/-- Definitional equality for `IsMomentumConserving`. -/
theorem isMomentumConserving_def {n : ℕ} (s : Fin n → Set Plane) :
    IsMomentumConserving s = (∃ k : Fin n → Plane, (∀ i, k i ∈ s i) ∧ ∑ i, k i = 0) := by rfl

/-- Characterization of `IsMomentumConserving`. -/
@[simp, grind =]
theorem isMomentumConserving_iff {n : ℕ} {s : Fin n → Set Plane} :
    IsMomentumConserving s ↔ ∃ k : Fin n → Plane, (∀ i, k i ∈ s i) ∧ ∑ i, k i = 0 := Iff.rfl

/-- `0 ∈ sectorTupleSum s` if and only if `s` is consistent with momentum conservation. -/
theorem zero_mem_sectorTupleSum_iff {n : ℕ} {s : Fin n → Set Plane} :
    (0 : Plane) ∈ sectorTupleSum s ↔ IsMomentumConserving s := Iff.rfl

/-- Two-scale momentum-conserving sector set `Cons(s₁; s'₂, ..., s'_{m+1})`: all `m`-tuples
`s : Fin m → Set Plane` in `S_j` intersecting `s' r` coordinatewise such that `Fin.cons s₁ s` is
consistent with momentum conservation. -/
def consSectors {m : ℕ} (S_j : Set (Set Plane)) (s₁ : Set Plane) (s' : Fin m → Set Plane) :
    Set (Fin m → Set Plane) :=
  {s | (∀ r, s r ∈ S_j) ∧ (∀ r, (s r ∩ s' r).Nonempty) ∧ IsMomentumConserving (Fin.cons s₁ s)}

/-- Definitional equality for `consSectors`. -/
theorem consSectors_def {m : ℕ} (S_j : Set (Set Plane)) (s₁ : Set Plane) (s' : Fin m → Set Plane) :
    consSectors S_j s₁ s' =
      {s | (∀ r, s r ∈ S_j) ∧ (∀ r, (s r ∩ s' r).Nonempty) ∧
        IsMomentumConserving (Fin.cons s₁ s)} := by rfl

/-- Membership characterization for `consSectors`. -/
@[simp, grind =]
theorem mem_consSectors {m : ℕ} {S_j : Set (Set Plane)} {s₁ : Set Plane}
    {s' : Fin m → Set Plane} {s : Fin m → Set Plane} :
    s ∈ consSectors S_j s₁ s' ↔
      (∀ r, s r ∈ S_j) ∧ (∀ r, (s r ∩ s' r).Nonempty) ∧
        IsMomentumConserving (Fin.cons s₁ s) := Iff.rfl

/-- General two-scale momentum-conserving sector set `Cons(s₁, ..., sₘ; s'_{m+1}, ..., s'_{m+k})`:
all `k`-tuples `s_tail : Fin k → Set Plane` in `S_j` intersecting `s'` coordinatewise such that
`Fin.append s_head s_tail` is consistent with momentum conservation (`LMPrevised1.tex`, lines
558–562). -/
def consSectorsMulti {m k : ℕ} (S_j : Set (Set Plane)) (s_head : Fin m → Set Plane)
    (s' : Fin k → Set Plane) : Set (Fin k → Set Plane) :=
  {s_tail | (∀ r, s_tail r ∈ S_j) ∧ (∀ r, (s_tail r ∩ s' r).Nonempty) ∧
    IsMomentumConserving (Fin.append s_head s_tail)}

/-- Definitional equality for `consSectorsMulti`. -/
theorem consSectorsMulti_def {m k : ℕ} (S_j : Set (Set Plane)) (s_head : Fin m → Set Plane)
    (s' : Fin k → Set Plane) :
    consSectorsMulti S_j s_head s' =
      {s_tail | (∀ r, s_tail r ∈ S_j) ∧ (∀ r, (s_tail r ∩ s' r).Nonempty) ∧
        IsMomentumConserving (Fin.append s_head s_tail)} := by rfl

/-- Membership characterization for `consSectorsMulti`. -/
@[simp, grind =]
theorem mem_consSectorsMulti {m k : ℕ} {S_j : Set (Set Plane)} {s_head : Fin m → Set Plane}
    {s' s_tail : Fin k → Set Plane} :
    s_tail ∈ consSectorsMulti S_j s_head s' ↔
      (∀ r, s_tail r ∈ S_j) ∧ (∀ r, (s_tail r ∩ s' r).Nonempty) ∧
        IsMomentumConserving (Fin.append s_head s_tail) := Iff.rfl

/-- Euclidean distance between two sets in `Plane`. -/
noncomputable def setDist (A B : Set Plane) : ℝ :=
  sInf {d : ℝ | ∃ x ∈ A, ∃ y ∈ B, d = dist x y}

/-- Definitional equality for `setDist`. -/
theorem setDist_def (A B : Set Plane) :
    setDist A B = sInf {d : ℝ | ∃ x ∈ A, ∃ y ∈ B, d = dist x y} := by rfl

/-- `setDist A B` is always nonnegative. -/
theorem setDist_nonneg (A B : Set Plane) : 0 ≤ setDist A B := by
  rw [setDist_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, _, _, rfl⟩
  exact dist_nonneg

/-- Symmetry of `setDist`. -/
theorem setDist_comm (A B : Set Plane) : setDist A B = setDist B A := by
  rw [setDist_def, setDist_def]
  congr 1; ext d
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h.trans (dist_comm x y)⟩,
    fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, h.trans (dist_comm y x)⟩⟩

/-- Lower bound on `setDist A B` when `A` and `B` are nonempty. -/
theorem le_setDist_of_nonempty {A B : Set Plane} {c : ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ B, c ≤ dist x y) : c ≤ setDist A B := by
  rw [setDist_def]
  obtain ⟨x₀, hx₀⟩ := hA; obtain ⟨y₀, hy₀⟩ := hB
  refine le_csInf ⟨dist x₀ y₀, x₀, hx₀, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

/-- Upper bound `setDist A B ≤ dist x y` for any `x ∈ A` and `y ∈ B`. -/
theorem setDist_le_dist {A B : Set Plane} {x y : Plane} (hx : x ∈ A) (hy : y ∈ B) :
    setDist A B ≤ dist x y := by
  rw [setDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, y, hy, rfl⟩
  rintro _ ⟨_, _, _, _, rfl⟩
  exact dist_nonneg

/-! ### Section 2: Collar-Sector Sectorization Existence and Standing Non-Vacuity -/

private def collarArc (F : FermiCurve) (φ₀ step l : ℝ) {N : ℕ} (k : Fin N) : Set Plane :=
  F.param '' Icc (φ₀ + (k : ℝ) * step) (φ₀ + (k : ℝ) * step + l)

private noncomputable def collarSec (F : FermiCurve) (M : ℝ) (j : ℕ) (φ₀ step l : ℝ) {N : ℕ}
    (k : Fin N) : Set Plane :=
  F.collarSector F.dispersion 0 M j (collarArc F φ₀ step l k)

private lemma exists_collarSector_explicit (F : FermiCurve) {M : ℝ} (hM : 0 < M) (j : ℕ)
    (φ₀ : ℝ) {l : ℝ} (hl0 : 0 < l) (hl_le : l ≤ F.length / 15) :
    ∃ (N : ℕ) (step : ℝ), 16 ≤ N ∧ (7 / 8 : ℝ) * l ≤ step ∧ step < (15 / 16 : ℝ) * l ∧
      (N : ℝ) * step = F.length ∧
      F.IsSectorization l (Set.range (collarSec F M j φ₀ step l (N := N))) ∧
        (∀ k : Fin N, F.IsCurveArc (collarArc F φ₀ step l k) l ∧
          collarSec F M j φ₀ step l k ∩ (F : Set Plane) = collarArc F φ₀ step l k) ∧
        (∀ t : ℝ, ∃ k : Fin N,
          F.param '' Icc (t - l / 32) (t + l / 32) ⊆ collarArc F φ₀ step l k) := by
  classical
  have hL : 0 < F.length := F.length_pos
  have hratio : (15 : ℝ) ≤ F.length / l := (le_div_iff₀ hl0).mpr (by linarith)
  let N : ℕ := ⌊8 * F.length / (7 * l)⌋₊
  have hN_le : (N : ℝ) ≤ 8 * F.length / (7 * l) := Nat.floor_le (by positivity)
  have hN_gt_sub : 8 * F.length / (7 * l) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
  have hN_gt : (16 / 15 : ℝ) * (F.length / l) < (N : ℝ) := by
    have hdiff : (1 : ℝ) < (8 / 7 - 16 / 15 : ℝ) * (F.length / l) := by linarith
    have heq : 8 * F.length / (7 * l) = (8 / 7 : ℝ) * (F.length / l) := by ring
    linarith
  have hN_ge16 : 16 ≤ N := by
    have : (16 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let step : ℝ := F.length / (N : ℝ)
  have hstep_pos : 0 < step := div_pos hL hN_pos
  have hNstep : (N : ℝ) * step = F.length := mul_div_cancel₀ F.length hN_pos.ne'
  have hstep_ge : (7 / 8 : ℝ) * l ≤ step := by
    have h1 : (N : ℝ) * (7 * l) ≤ 8 * F.length := (le_div_iff₀ (by positivity)).mp hN_le
    rw [show step = F.length / (N : ℝ) from rfl, le_div_iff₀ hN_pos]
    linarith
  have hstep_lt : step < (15 / 16 : ℝ) * l := by
    have h1 : (16 / 15 : ℝ) * F.length < (N : ℝ) * l := by
      have := mul_lt_mul_of_pos_right hN_gt hl0
      rwa [mul_assoc, div_mul_cancel₀ _ hl0.ne'] at this
    rw [show step = F.length / (N : ℝ) from rfl, div_lt_iff₀ hN_pos]
    linarith
  have hl_lt_L : l < F.length := by linarith
  have hstep_add_l_lt : step + l < F.length := by linarith
  let arc : Fin N → Set Plane := collarArc F φ₀ step l
  let sec : Fin N → Set Plane := collarSec F M j φ₀ step l
  have harc_prop : ∀ k : Fin N, F.IsCurveArc (arc k) l ∧ sec k ∩ (F : Set Plane) = arc k := by
    intro k
    have ha : F.IsCurveArc (arc k) l :=
      F.isCurveArc_iff.mpr ⟨hl0, hl_lt_L, φ₀ + (k : ℝ) * step, rfl⟩
    exact ⟨ha, F.collarSector_inter_carrier hM j ha.subset_carrier⟩
  have harc_sub_sec : ∀ k : Fin N, arc k ⊆ sec k := fun k x hx ↦
    ((harc_prop k).2 ▸ hx : x ∈ sec k ∩ (F : Set Plane)).1
  have hcov_ball : ∀ t : ℝ, ∃ k : Fin N, F.param '' Icc (t - l / 32) (t + l / 32) ⊆ arc k := by
    intro t
    let ov : ℝ := l - step
    have hov : l / 16 < ov := by dsimp [ov]; linarith
    let shift : ℝ := t - (φ₀ + ov / 2)
    let m : ℤ := ⌊shift / F.length⌋
    let u : ℝ := shift - (m : ℝ) * F.length
    have hu0 : 0 ≤ u := by
      dsimp [u, m]; linarith [(le_div_iff₀ hL).mp (Int.floor_le (shift / F.length))]
    have huL : u < F.length := by
      dsimp [u, m]; linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (shift / F.length))]
    let q : ℕ := ⌊u / step⌋₊
    have hq_lt : q < N := by
      have h1 : (q : ℝ) < (N : ℝ) := by
        calc (q : ℝ) ≤ u / step := Nat.floor_le (div_nonneg hu0 hstep_pos.le)
          _ < F.length / step := div_lt_div_of_pos_right huL hstep_pos
          _ = (N : ℝ) := by rw [← hNstep, mul_div_cancel_right₀ _ hstep_pos.ne']
      exact_mod_cast h1
    refine ⟨⟨q, hq_lt⟩, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨τ - (m : ℝ) * F.length, ⟨?_, ?_⟩, ?_⟩
    · have h1 : (q : ℝ) * step ≤ u := (le_div_iff₀ hstep_pos).mp (Nat.floor_le
        (div_nonneg hu0 hstep_pos.le))
      dsimp [u, shift, ov] at h1 ⊢; linarith [hτ.1]
    · have h2 : u < ((q : ℝ) + 1) * step := (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
      dsimp [u, shift, ov] at h2 ⊢; linarith [hτ.2]
    · conv_rhs => rw [show τ = (τ - (m : ℝ) * F.length) + (m : ℝ) * F.length by ring]
      exact (F.periodic_param.int_mul m _).symm
  have hcov : (F : Set Plane) ⊆ ⋃₀ Set.range sec := by
    rw [← F.range_param]
    rintro _ ⟨t, rfl⟩
    obtain ⟨k, hk⟩ := hcov_ball t
    exact ⟨sec k, ⟨k, rfl⟩, harc_sub_sec k (hk ⟨t, ⟨by linarith, by linarith⟩, rfl⟩)⟩
  let nextIdx (k : Fin N) : Fin N := ⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
  let prevIdx (k : Fin N) : Fin N := ⟨(k.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have hstep_arc_inter : ∀ k : Fin N,
      arc k ∩ arc (nextIdx k) =
        F.param '' Icc (φ₀ + (k : ℝ) * step + step) (φ₀ + (k : ℝ) * step + l) := by
    intro k
    have hnext_arc : arc (nextIdx k) =
        F.param '' Icc (φ₀ + (k : ℝ) * step + step) (φ₀ + (k : ℝ) * step + step + l) := by
      by_cases hlt : k.1 + 1 < N
      · have hval : ((nextIdx k).1 : ℝ) = (k : ℝ) + 1 := by
          dsimp [nextIdx]; rw [Nat.mod_eq_of_lt hlt]; push_cast; rfl
        dsimp [arc, collarArc]; rw [hval]; congr 1; ext x; simp only [mem_Icc]
        constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · have hlast : k.1 + 1 = N := by omega
        have hval0 : ((nextIdx k).1 : ℝ) = 0 := by
          dsimp [nextIdx]; rw [hlast, Nat.mod_self]; exact Nat.cast_zero
        have hshift : φ₀ + (k : ℝ) * step + step = φ₀ + F.length := by
          have hkN : (k : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hlast
          calc φ₀ + (k : ℝ) * step + step = φ₀ + ((k : ℝ) + 1) * step := by ring
            _ = φ₀ + (N : ℝ) * step := by rw [hkN]
            _ = φ₀ + F.length := by rw [hNstep]
        dsimp [arc, collarArc]; rw [hval0, zero_mul, add_zero, hshift]
        ext y; constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s + F.length, ⟨by linarith [hs.1], by linarith [hs.2]⟩, F.periodic_param s⟩
        · rintro ⟨s, hs, rfl⟩
          refine ⟨s - F.length, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          conv_rhs => rw [show s = (s - F.length) + F.length by ring]
          exact (F.periodic_param _).symm
    rw [hnext_arc]
    have hinj : Set.InjOn F.param (Icc (φ₀ + (k : ℝ) * step) (φ₀ + (k : ℝ) * step + (step + l))) :=
      F.injOn_param_Icc_of_lt _ hstep_add_l_lt
    ext y; constructor
    · rintro ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, h2⟩⟩
      have heq : s₁ = s₂ := hinj ⟨hs₁.1, by linarith [hs₁.2]⟩ ⟨by linarith [hs₂.1],
        by linarith [hs₂.2]⟩ h2.symm
      subst heq
      exact ⟨s₁, ⟨hs₂.1, hs₁.2⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩, ⟨s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩⟩
  have hμ_next : ∀ k : Fin N, μHE[1] (arc k ∩ arc (nextIdx k)) = ENNReal.ofReal (l - step) := by
    intro k
    have hsub : Icc (φ₀ + (k : ℝ) * step + step) (φ₀ + (k : ℝ) * step + l) ⊆
        Icc (φ₀ + (k : ℝ) * step) (φ₀ + (k : ℝ) * step + l) :=
      fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    rw [hstep_arc_inter k, F.euclideanHausdorffMeasure_param_image measurableSet_Icc
      ((F.injOn_param_Icc_of_lt (φ₀ + (k : ℝ) * step) hl_lt_L).mono hsub), Real.volume_Icc]
    congr 1; ring
  have hprev_val : ∀ k : Fin N, (prevIdx k).1 = if k.1 = 0 then N - 1 else k.1 - 1 := fun k ↦ by
    dsimp [prevIdx]; split_ifs with h0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show k.1 + N - 1 = N + (k.1 - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
  have hnext_val : ∀ k : Fin N, (nextIdx k).1 = if k.1 + 1 = N then 0 else k.1 + 1 := fun k ↦ by
    dsimp [nextIdx]; split_ifs with hlast
    · rw [hlast, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hprev_next : ∀ k : Fin N, nextIdx (prevIdx k) = k := fun k ↦ by
    apply Fin.ext; rw [hnext_val, hprev_val]
    split_ifs <;> omega
  have hinter_iff : ∀ k₁ k₂ : Fin N,
      (sec k₁ ∩ sec k₂).Nonempty ↔ k₁ = k₂ ∨ k₂ = nextIdx k₁ ∨ k₂ = prevIdx k₁ := by
    intro k₁ k₂; constructor
    · rintro ⟨p, hp₁, hp₂⟩
      have hproj : nearestPointProj (F : Set Plane) p ∈ arc k₁ ∩ arc k₂ :=
        ⟨(FermiCurve.mem_collarSector.mp hp₁).2, (FermiCurve.mem_collarSector.mp hp₂).2⟩
      obtain ⟨⟨t₁, ht₁, hpt₁⟩, ⟨t₂, ht₂, hpt₂⟩⟩ := hproj
      obtain ⟨m, hm⟩ := F.param_eq_iff.mp (hpt₁.trans hpt₂.symm)
      set u₁ := t₁ - (φ₀ + (k₁ : ℝ) * step)
      set u₂ := t₂ - (φ₀ + (k₂ : ℝ) * step)
      have hu₁ : 0 ≤ u₁ ∧ u₁ ≤ l := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
      have hu₂ : 0 ≤ u₂ ∧ u₂ ≤ l := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
      let d : ℤ := (k₁.1 : ℤ) - (k₂.1 : ℤ) - m * (N : ℤ)
      have hd_eq : (d : ℝ) * step = u₂ - u₁ := by
        dsimp [d]; push_cast
        have h1 : t₁ - t₂ = (m : ℝ) * ((N : ℝ) * step) := by rwa [hNstep]
        linarith
      have hd_abs : |(d : ℝ)| < 2 := by
        have h1 : |(d : ℝ)| * step = |u₂ - u₁| := by
          rw [← abs_of_pos hstep_pos, ← abs_mul, hd_eq]
        have h2 : |u₂ - u₁| ≤ l := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith
      have hd_int : d = 0 ∨ d = 1 ∨ d = -1 := by
        have hlt : d < 2 := by exact_mod_cast (abs_lt.mp hd_abs).2
        have hgt : -2 < d := by exact_mod_cast (abs_lt.mp hd_abs).1
        omega
      have hk1_lt : (k₁.1 : ℤ) < (N : ℤ) := by exact_mod_cast k₁.2
      have hk2_lt : (k₂.1 : ℤ) < (N : ℤ) := by exact_mod_cast k₂.2
      have hN_ge : (16 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN_ge16
      rcases hd_int with h0 | h1 | hm1
      · left; apply Fin.ext
        have hmod : (k₁.1 : ℤ) - (k₂.1 : ℤ) = m * (N : ℤ) := by dsimp [d] at h0; omega
        have hm0 : m = 0 := by nlinarith
        subst hm0; omega
      · right; right; apply Fin.ext; rw [hprev_val]
        have hmod : (k₁.1 : ℤ) - (k₂.1 : ℤ) - 1 = m * (N : ℤ) := by dsimp [d] at h1; omega
        split_ifs with hk₁0
        · have hk1z : (k₁.1 : ℤ) = 0 := by exact_mod_cast hk₁0
          have hm1' : m = -1 := by nlinarith
          rw [hm1'] at hmod; omega
        · have hk1_pos : (1 : ℤ) ≤ (k₁.1 : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hk₁0
          have hm0 : m = 0 := by nlinarith
          subst hm0; omega
      · right; left; apply Fin.ext; rw [hnext_val]
        have hmod : (k₁.1 : ℤ) - (k₂.1 : ℤ) + 1 = m * (N : ℤ) := by dsimp [d] at hm1; omega
        split_ifs with hlast
        · have hk1z : (k₁.1 : ℤ) + 1 = (N : ℤ) := by exact_mod_cast hlast
          have hm1' : m = 1 := by nlinarith
          rw [hm1'] at hmod; omega
        · have hk1_le : (k₁.1 : ℤ) + 2 ≤ (N : ℤ) := by omega
          have hm0 : m = 0 := by nlinarith
          subst hm0; omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨F.param (φ₀ + (k₁ : ℝ) * step),
          harc_sub_sec k₁ ⟨_, left_mem_Icc.mpr (by linarith), rfl⟩,
          harc_sub_sec k₁ ⟨_, left_mem_Icc.mpr (by linarith), rfl⟩⟩
      · have hne : (arc k₁ ∩ arc (nextIdx k₁)).Nonempty := by
          rw [hstep_arc_inter k₁]
          exact ⟨F.param (φ₀ + (k₁ : ℝ) * step + step),
            ⟨_, left_mem_Icc.mpr (by linarith), rfl⟩⟩
        obtain ⟨x, hx₁, hx₂⟩ := hne
        exact ⟨x, harc_sub_sec k₁ hx₁, harc_sub_sec (nextIdx k₁) hx₂⟩
      · have hne : (arc (prevIdx k₁) ∩ arc k₁).Nonempty := by
          have h1 : (arc (prevIdx k₁) ∩ arc (nextIdx (prevIdx k₁))).Nonempty := by
            rw [hstep_arc_inter (prevIdx k₁)]
            exact ⟨F.param (φ₀ + ((prevIdx k₁) : ℝ) * step + step),
              ⟨_, left_mem_Icc.mpr (by linarith), rfl⟩⟩
          rwa [hprev_next k₁] at h1
        obtain ⟨x, hx₁, hx₂⟩ := hne
        exact ⟨x, harc_sub_sec k₁ hx₂, harc_sub_sec (prevIdx k₁) hx₁⟩
  have hsec_inj : Function.Injective sec := by
    intro k₁ k₂ heq
    by_contra hne
    have hne_inter : (sec k₁ ∩ sec k₂).Nonempty := by
      rw [heq, inter_self]
      exact ⟨F.param (φ₀ + (k₂ : ℝ) * step),
        harc_sub_sec k₂ ⟨_, left_mem_Icc.mpr (by linarith), rfl⟩⟩
    have harc_eq : arc k₁ = arc k₂ := by rw [← (harc_prop k₁).2, heq, (harc_prop k₂).2]
    have hμ_l : μHE[1] (arc k₁ ∩ arc k₂) = ENNReal.ofReal l := by
      rw [harc_eq, inter_self, (harc_prop k₂).1.euclideanHausdorffMeasure_eq]
    have hμ_ov : μHE[1] (arc k₁ ∩ arc k₂) = ENNReal.ofReal (l - step) := by
      rcases (hinter_iff k₁ k₂).mp hne_inter with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hμ_next k₁
      · rw [inter_comm]; have h1 := hμ_next (prevIdx k₁); rwa [hprev_next k₁] at h1
    rw [hμ_l] at hμ_ov
    have := (ENNReal.ofReal_eq_ofReal_iff hl0.le (by linarith)).mp hμ_ov
    linarith
  have hnb_distinct : ∀ k : Fin N,
      nextIdx k ≠ k ∧ prevIdx k ≠ k ∧ nextIdx k ≠ prevIdx k := fun k ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrArg Fin.val h; rw [hnext_val] at this; split_ifs at this <;> omega
    · have := congrArg Fin.val h; rw [hprev_val] at this; split_ifs at this <;> omega
    · have := congrArg Fin.val h; rw [hnext_val, hprev_val] at this; split_ifs at this <;> omega
  refine ⟨N, step, hN_ge16, hstep_ge, hstep_lt, hNstep, ?_, harc_prop, hcov_ball⟩
  rw [FermiCurve.isSectorization_iff]
  refine ⟨hl0, hcov, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩; rw [(harc_prop k).2]; exact (harc_prop k).1
  · rintro _ ⟨k, rfl⟩
    have heq_set : {s' ∈ Set.range sec | AreSectorNeighbors (sec k) s'} =
        {sec (nextIdx k), sec (prevIdx k)} := by
      ext s'; simp only [mem_ofPred_eq, mem_range, areSectorNeighbors_iff, mem_insert_iff,
        mem_singleton_iff]
      constructor
      · rintro ⟨⟨k', rfl⟩, hne, hnon⟩
        rcases (hinter_iff k k').mp hnon with rfl | rfl | rfl
        · exact (hne rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨nextIdx k, rfl⟩, fun h ↦ (hnb_distinct k).1 (hsec_inj h).symm,
            (hinter_iff k (nextIdx k)).mpr (Or.inr (Or.inl rfl))⟩
        · exact ⟨⟨prevIdx k, rfl⟩, fun h ↦ (hnb_distinct k).2.1 (hsec_inj h).symm,
            (hinter_iff k (prevIdx k)).mpr (Or.inr (Or.inr rfl))⟩
    rw [heq_set]
    refine ⟨toFinite _, Set.ncard_pair fun h ↦ (hnb_distinct k).2.2 (hsec_inj h)⟩
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hnb
    obtain ⟨hne, hnon⟩ := areSectorNeighbors_iff.mp hnb
    have hμ_eq : μHE[1] (sec k₁ ∩ sec k₂ ∩ (F : Set Plane)) = ENNReal.ofReal (l - step) := by
      rw [show sec k₁ ∩ sec k₂ ∩ (F : Set Plane) =
          (sec k₁ ∩ (F : Set Plane)) ∩ (sec k₂ ∩ (F : Set Plane)) by
            ext x; exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩, fun h ↦ ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩,
        (harc_prop k₁).2, (harc_prop k₂).2]
      rcases (hinter_iff k₁ k₂).mp hnon with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hμ_next k₁
      · rw [inter_comm]; have h1 := hμ_next (prevIdx k₁); rwa [hprev_next k₁] at h1
    rw [hμ_eq]
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- Every Fermi curve admits a collar-sector sectorization of length `l` at scale `j` whenever
`0 < l ≤ F.length / 15` and `0 < M`, with phase offset `φ₀` and guaranteed `l / 32`-margins around
every parameter `t`. -/
theorem exists_collarSector_isSectorization (F : FermiCurve) {M : ℝ} (hM : 0 < M) (j : ℕ)
    (φ₀ : ℝ) {l : ℝ} (hl0 : 0 < l) (hl_le : l ≤ F.length / 15) :
    ∃ S : Set (Set Plane), F.IsSectorization l S ∧
      (∀ s ∈ S, ∃ I : Set Plane, F.IsCurveArc I l ∧ s = F.collarSector F.dispersion 0 M j I) ∧
      (∀ t : ℝ, ∃ s ∈ S, F.param '' Icc (t - l / 32) (t + l / 32) ⊆ s ∩ (F : Set Plane)) := by
  obtain ⟨N, step, _, _, _, _, hsec, harc, hcov⟩ :=
    exists_collarSector_explicit F hM j φ₀ hl0 hl_le
  refine ⟨Set.range (collarSec F M j φ₀ step l (N := N)), hsec, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨collarArc F φ₀ step l k, (harc k).1, rfl⟩
  · intro t
    obtain ⟨k, hk⟩ := hcov t
    exact ⟨_, ⟨k, rfl⟩, by rwa [(harc k).2]⟩

/-- Standing-hypothesis non-vacuity for `circleFermiCurve c 1`: it is `C²`, strictly convex, and
admits collar-sector sectorizations for every `0 < l ≤ 2π / 15`. -/
theorem circleFermiCurve_standing_hypotheses (c : Plane) {M : ℝ} (hM : 0 < M) (j : ℕ) {l : ℝ}
    (hl0 : 0 < l) (hl_le : l ≤ 2 * Real.pi / 15) :
    let F := circleFermiCurve c 1 one_pos
    F.IsCr 2 ∧ F.IsStrictlyConvex ∧ ∃ S : Set (Set Plane), F.IsSectorization l S := by
  refine ⟨circleFermiCurve_isCr c 1 one_pos (by norm_num),
    circleFermiCurve_isStrictlyConvex c 1 one_pos, ?_⟩
  have hl' : l ≤ (circleFermiCurve c 1 one_pos).length / 15 := by
    simpa [circleFermiCurve_length] using hl_le
  obtain ⟨S, hS, _, _⟩ :=
    exists_collarSector_isSectorization (circleFermiCurve c 1 one_pos) hM j 0 hl0 hl'
  exact ⟨S, hS⟩

/-- Standing-hypothesis non-vacuity for `tripodFermiCurve`: it is `C²`, strictly convex,
quasi-symmetric, and admits collar-sector sectorizations for every
`0 < l ≤ tripodFermiCurve.length / 15`. -/
theorem tripodFermiCurve_standing_hypotheses {M : ℝ} (hM : 0 < M) (j : ℕ) {l : ℝ} (hl0 : 0 < l)
    (hl_le : l ≤ tripodFermiCurve.length / 15) :
    tripodFermiCurve.IsCr 2 ∧ tripodFermiCurve.IsStrictlyConvex ∧
      tripodFermiCurve.IsQuasiSymmetric 2 ∧
      ∃ S : Set (Set Plane), tripodFermiCurve.IsSectorization l S := by
  obtain ⟨S, hS, _, _⟩ :=
    exists_collarSector_isSectorization tripodFermiCurve hM j 0 hl0 hl_le
  exact ⟨tripodFermiCurve_isCr 2 (by norm_num), tripodFermiCurve_isStrictlyConvex,
    tripodFermiCurve_isQuasiSymmetric 2 (by norm_num), ⟨S, hS⟩⟩

/-! ### Section 3: Sound Positive Packing Bound for Example 4.1 -/

/-- Any weakly `l`-separated subset `Γ` intersects a curve arc `I` of length `δ ≤ C₀ * l` in a
finite set of cardinality at most `⌊C₀⌋₊ + 1`. -/
theorem finite_and_ncard_inter_isCurveArc_le (F : FermiCurve) {l δ C₀ : ℝ} {I Γ : Set Plane}
    (hl : 0 < l) (hδ : δ ≤ C₀ * l) (hI : F.IsCurveArc I δ) (hsep : IsWeaklySeparated l Γ) :
    (Γ ∩ I).Finite ∧ (Γ ∩ I).ncard ≤ ⌊C₀⌋₊ + 1 := by
  classical
  obtain ⟨_, _, s₀, rfl⟩ := F.isCurveArc_iff.mp hI
  let f : ↥(Γ ∩ (F.param '' Icc s₀ (s₀ + δ))) → Fin (⌊C₀⌋₊ + 1) := fun x ↦
    let t := x.2.2.choose
    have ht : t ∈ Icc s₀ (s₀ + δ) := x.2.2.choose_spec.1
    ⟨⌊(t - s₀) / l⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by
      rw [div_le_iff₀ hl]; linarith [ht.2]))⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hval : ⌊(x.2.2.choose - s₀) / l⌋₊ = ⌊(y.2.2.choose - s₀) / l⌋₊ :=
      congrArg Fin.val hxy
    set tx := x.2.2.choose
    set ty := y.2.2.choose
    have htx : tx ∈ Icc s₀ (s₀ + δ) := x.2.2.choose_spec.1
    have hty : ty ∈ Icc s₀ (s₀ + δ) := y.2.2.choose_spec.1
    have hpx : F.param tx = x.1 := x.2.2.choose_spec.2
    have hpy : F.param ty = y.1 := y.2.2.choose_spec.2
    have hx_ge : (⌊(tx - s₀) / l⌋₊ : ℝ) ≤ (tx - s₀) / l :=
      Nat.floor_le (div_nonneg (by linarith [htx.1]) hl.le)
    have hx_lt : (tx - s₀) / l < (⌊(tx - s₀) / l⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hy_ge : (⌊(ty - s₀) / l⌋₊ : ℝ) ≤ (ty - s₀) / l :=
      Nat.floor_le (div_nonneg (by linarith [hty.1]) hl.le)
    have hy_lt : (ty - s₀) / l < (⌊(ty - s₀) / l⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff_lt : |tx - ty| < l := by
      rw [hval] at hx_ge hx_lt
      have h1 : |(tx - s₀) / l - (ty - s₀) / l| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [show (tx - s₀) / l - (ty - s₀) / l = (tx - ty) / l by ring, abs_div,
        abs_of_pos hl, div_lt_one hl] at h1
      exact h1
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    have hdist_ge : l ≤ dist x.1 y.1 := isWeaklySeparated_iff.mp hsep x.1 x.2.1 y.1 y.2.1 hne'
    have hdist_le : dist x.1 y.1 ≤ |tx - ty| := by
      have h := F.lipschitzWith_param.dist_le_mul tx ty
      rwa [hpx, hpy, Real.dist_eq, NNReal.coe_one, one_mul] at h
    linarith
  have _ : Finite ↥(Γ ∩ (F.param '' Icc s₀ (s₀ + δ))) := Finite.of_injective f hfinj
  refine ⟨Set.toFinite _, ?_⟩
  rw [Set.ncard_def]
  exact (Nat.card_le_card_of_injective f hfinj).trans_eq (Nat.card_fin _)

/-- **Sound positive packing bound for Example 4.1 (`LMPrevised1.tex`, lines 536–542):** whenever
`0 < l`, `δ ≤ C₀ * l`, each `I r` is a curve arc of length `δ` on `F`, and `Γ` is weakly
`l`-separated, the boxed momentum set `momSet F Λ l Γ p n ∩ Set.pi univ I` is finite and has
cardinality at most `(⌊C₀⌋₊ + 1) ^ (2 * n - 1)`. -/
theorem example4_1_box_bound (F : FermiCurve) (n : ℕ) {Λ l δ C₀ : ℝ}
    {I : Fin (2 * n - 1) → Set Plane} {Γ : Set Plane} {p : Plane}
    (hl : 0 < l) (hδ : δ ≤ C₀ * l) (hI : ∀ r, F.IsCurveArc (I r) δ)
    (hsep : IsWeaklySeparated l Γ) :
    (momSet F Λ l Γ p n ∩ Set.pi Set.univ I).Finite ∧
      ((momSet F Λ l Γ p n ∩ Set.pi Set.univ I).ncard : ℝ) ≤
        ((⌊C₀⌋₊ + 1 : ℕ) : ℝ) ^ (2 * n - 1) := by
  classical
  have hbox : momSet F Λ l Γ p n ∩ Set.pi Set.univ I ⊆ Set.pi Set.univ (fun r ↦ Γ ∩ I r) :=
    fun _ hk r _ ↦ ⟨hk.1.1 r, hk.2 r (mem_univ r)⟩
  have hfin_r : ∀ r, (Γ ∩ I r).Finite :=
    fun r ↦ (finite_and_ncard_inter_isCurveArc_le F hl hδ (hI r) hsep).1
  have hcard_r : ∀ r, (Γ ∩ I r).ncard ≤ ⌊C₀⌋₊ + 1 :=
    fun r ↦ (finite_and_ncard_inter_isCurveArc_le F hl hδ (hI r) hsep).2
  let e : (Set.pi Set.univ (fun r ↦ Γ ∩ I r)) ≃ ∀ r : Fin (2 * n - 1), ↑(Γ ∩ I r) :=
    { toFun := fun f r ↦ ⟨f.1 r, f.2 r (mem_univ r)⟩
      invFun := fun g ↦ ⟨fun r ↦ (g r).1, fun r _ ↦ (g r).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : ∀ r, Finite ↑(Γ ∩ I r) := fun r ↦ (hfin_r r).to_subtype
  have _ : Finite (Set.pi Set.univ (fun r ↦ Γ ∩ I r)) := Finite.of_equiv _ e.symm
  have hfin_pi : (Set.pi Set.univ (fun r ↦ Γ ∩ I r)).Finite := Set.toFinite _
  have hfin : (momSet F Λ l Γ p n ∩ Set.pi Set.univ I).Finite := hfin_pi.subset hbox
  refine ⟨hfin, ?_⟩
  have hpi_card : (Set.pi Set.univ (fun r ↦ Γ ∩ I r)).ncard ≤ (⌊C₀⌋₊ + 1) ^ (2 * n - 1) := by
    calc (Set.pi Set.univ (fun r ↦ Γ ∩ I r)).ncard
        = Nat.card (Set.pi Set.univ (fun r ↦ Γ ∩ I r)) := Set.ncard_def _
      _ = Nat.card (∀ r : Fin (2 * n - 1), ↑(Γ ∩ I r)) := Nat.card_congr e
      _ = ∏ r : Fin (2 * n - 1), Nat.card ↑(Γ ∩ I r) := Nat.card_pi
      _ = ∏ r : Fin (2 * n - 1), (Γ ∩ I r).ncard := by
            refine Finset.prod_congr rfl fun r _ ↦ (Set.ncard_def _).symm
      _ ≤ ∏ _r : Fin (2 * n - 1), (⌊C₀⌋₊ + 1) := by gcongr with r; exact hcard_r r
      _ = (⌊C₀⌋₊ + 1) ^ (2 * n - 1) := by simp
  have hle : (momSet F Λ l Γ p n ∩ Set.pi Set.univ I).ncard ≤ (⌊C₀⌋₊ + 1) ^ (2 * n - 1) :=
    (Set.ncard_le_ncard hbox hfin_pi).trans hpi_card
  exact_mod_cast hle

/-! ### Section 4: Circle Geometry Helpers and Disproof of Proposition `\label{pro2a}` -/

/-- Quadratic upper bound `1 - cos x ≤ x² / 2` for all `x : ℝ`. -/
theorem one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - Real.cos y ≤ y ^ 2 / 2 := fun y hy ↦ by
    let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + Real.cos t - 1
    have hmono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop : Continuous g).continuousOn
        (by fun_prop : Differentiable ℝ g).differentiableOn fun t ht ↦ by
          have hd : HasDerivAt g (t - Real.sin t) t := by
            have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t :=
              ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
            exact ((h1.add (Real.hasDerivAt_cos t)).sub_const 1).congr_deriv (by ring)
          rw [hd.deriv]; linarith [Real.sin_le (interior_subset ht : 0 ≤ t)]
    have h0 := hmono (mem_Ici.mpr le_rfl) hy hy
    simp [g] at h0; linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · simpa [Real.cos_neg] using hnonneg (-x) (neg_nonneg.mpr hx)

/-- Cubic remainder bound `|sin x - x| ≤ |x|³ / 6` for all `x : ℝ`. -/
theorem abs_sin_sub_self_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y - Real.sin y ≤ y ^ 3 / 6 := fun y hy ↦ by
    let f : ℝ → ℝ := fun t ↦ t ^ 3 / 6 + Real.sin t - t
    have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop : Continuous f).continuousOn
        (by fun_prop : Differentiable ℝ f).differentiableOn fun t _ ↦ by
          have hd : HasDerivAt f (t ^ 2 / 2 + Real.cos t - 1) t := by
            have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (t ^ 2 / 2) t :=
              ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
            exact ((h1.add (Real.hasDerivAt_sin t)).sub (hasDerivAt_id t)).congr_deriv (by ring)
          rw [hd.deriv]; linarith [one_sub_cos_le_sq_div_two t]
    have h0 := hmono (mem_Ici.mpr le_rfl) hy hy
    simp [f] at h0; linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hx))]
    exact hnonneg x hx
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    rw [abs_of_nonpos hx, show Real.sin x - x = -x - Real.sin (-x) by rw [Real.sin_neg]; ring,
      abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hnx))]
    exact hnonneg (-x) hnx

/-- Linear lower bound `(3 / 4) * x ≤ sin x` on `[0, 1 / 2]`. -/
theorem sin_ge_of_nonneg_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (3 / 4 : ℝ) * x ≤ Real.sin x := by
  have h := abs_sin_sub_self_le x
  rw [abs_of_nonneg hx0] at h
  have h1 := (abs_le.mp h).1
  nlinarith [sq_nonneg x]

/-- Unit-speed parametrization formula for `circleFermiCurve c 1`. -/
theorem circleFermiCurve_param_one (c : Plane) (s : ℝ) :
    (circleFermiCurve c 1 one_pos).param s = c + WithLp.toLp 2 ![Real.cos s, Real.sin s] := by
  simp [circleFermiCurve_param]

/-- Unit tangent vector along `circleFermiCurve c 1`. -/
theorem circleFermiCurve_unitTangent_param (c : Plane) (s : ℝ) :
    (circleFermiCurve c 1 one_pos).unitTangent ((circleFermiCurve c 1 one_pos).param s) =
      WithLp.toLp 2 ![-Real.sin s, Real.cos s] := by
  rw [(circleFermiCurve c 1 one_pos).unitTangent_param]
  have hfun : (circleFermiCurve c 1 one_pos).param =
      fun t : ℝ ↦ c + planarRot t (WithLp.toLp 2 ![1, 0]) := by
    ext t i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one]
  rw [hfun, ((hasDerivAt_planarRot_apply s (WithLp.toLp 2 ![1, 0])).const_add c).deriv]
  ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, rot90_apply_zero, rot90_apply_one]

/-- Inward unit normal vector along `circleFermiCurve c 1`. -/
theorem circleFermiCurve_inwardNormal_param (c : Plane) (s : ℝ) :
    (circleFermiCurve c 1 one_pos).inwardNormal ((circleFermiCurve c 1 one_pos).param s) =
      WithLp.toLp 2 ![-Real.cos s, -Real.sin s] := by
  rw [FermiCurve.inwardNormal_apply, circleFermiCurve_unitTangent_param]
  ext i; fin_cases i <;> simp [rot90_apply_zero, rot90_apply_one]

/-- Chord-length formula on `circleFermiCurve c 1`. -/
theorem circleFermiCurve_dist_param (c : Plane) (α β : ℝ) :
    dist ((circleFermiCurve c 1 one_pos).param α) ((circleFermiCurve c 1 one_pos).param β) =
      2 * |Real.sin ((α - β) / 2)| := by
  rw [dist_eq_norm, circleFermiCurve_param_one, circleFermiCurve_param_one, add_sub_add_left_eq_sub]
  have hsq : ‖WithLp.toLp 2 ![Real.cos α, Real.sin α] -
      WithLp.toLp 2 ![Real.cos β, Real.sin β]‖ ^ 2 = (2 * |Real.sin ((α - β) / 2)|) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mul_pow, sq_abs]
    have hcos_sub : Real.cos (α - β) = Real.cos α * Real.cos β + Real.sin α * Real.sin β :=
      Real.cos_sub α β
    have hdouble : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
      have := Real.cos_two_mul' ((α - β) / 2)
      rw [show 2 * ((α - β) / 2) = α - β by ring] at this
      linarith [Real.sin_sq_add_cos_sq ((α - β) / 2)]
    linarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq β]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos α, Real.sin α] -
      WithLp.toLp 2 ![Real.cos β, Real.sin β]), abs_nonneg (Real.sin ((α - β) / 2))]

/-- Antipodal map on `circleFermiCurve c 1` at points on the circle. -/
theorem circleFermiCurve_antipodal_of_mem (c : Plane) {k : Plane}
    (hk : k ∈ circleFermiCurve c 1 one_pos) :
    (circleFermiCurve c 1 one_pos).antipodal k = (2 : ℝ) • c - k := by
  set F := circleFermiCurve c 1 one_pos
  have hconv : F.IsStrictlyConvex := circleFermiCurve_isStrictlyConvex c 1 one_pos
  set s := F.arcParam k
  have hps : F.param s = k := F.param_arcParam hk
  have hk_anti : (2 : ℝ) • c - k = F.param (s + Real.pi) := by
    rw [← hps, circleFermiCurve_param_one, circleFermiCurve_param_one, Real.cos_add_pi,
      Real.sin_add_pi]
    ext i; fin_cases i <;> simp <;> ring
  have hne : (2 : ℝ) • c - k ≠ k := fun h ↦ by
    have hk1 : ‖k - c‖ = 1 := mem_sphere_iff_norm.mp ((mem_circleFermiCurve one_pos).mp hk)
    have hkc : k = c := PiLp.ext fun i ↦ by
      have hi := congr_arg (fun v : Plane ↦ v i) h
      simp at hi; linarith
    rw [hkc, sub_self, norm_zero] at hk1; norm_num at hk1
  have htan : F.unitTangent ((2 : ℝ) • c - k) = (-1 : ℝ) • F.unitTangent k := by
    rw [hk_anti, ← hps, circleFermiCurve_unitTangent_param, circleFermiCurve_unitTangent_param,
      Real.sin_add_pi, Real.cos_add_pi]
    ext i; fin_cases i <;> simp
  exact (F.eq_antipodal_of_isAntipodal hconv
    (F.isAntipodal_iff.mpr ⟨hk, hk_anti ▸ F.param_mem _, hne, -1, by norm_num, htan⟩)).symm

/-- Antipodal map on `circleFermiCurve c 1` outside the circle. -/
theorem circleFermiCurve_antipodal_of_notMem (c : Plane) {k : Plane}
    (hk : k ∉ circleFermiCurve c 1 one_pos) :
    (circleFermiCurve c 1 one_pos).antipodal k = k := by
  have hno : ¬∃! k', (circleFermiCurve c 1 one_pos).IsAntipodal k k' := fun ⟨_, ha, _⟩ ↦
    hk ((circleFermiCurve c 1 one_pos).isAntipodal_iff.mp ha).1
  rw [FermiCurve.antipodal_def, dite_eq_right_of_eq_false (eq_false hno)]

private lemma pro2a_pair_witness {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 500) :
    let c₀ : Plane := WithLp.toLp 2 ![-(3 / 2 : ℝ), (1 / 2 : ℝ)]
    let F : FermiCurve := circleFermiCurve c₀ 1 one_pos
    let l : ℝ := 16 * θ ^ 2
    let Λ : ℝ := θ ^ 3
    let I₀ : Set Plane := F.param '' Icc (-3 * θ / 4) (-θ / 4)
    let I₂ : Set Plane := F.param '' Icc (3 * θ / 4) (5 * θ / 4)
    let I : Fin 3 → Set Plane := ![I₀, I₀, I₂]
    let M_g : ℕ := ⌊(θ / 2) / (2 * l)⌋₊
    let g₁ : ℕ → ℝ := fun m ↦ -3 * θ / 4 + (m : ℝ) * (2 * l)
    let g₂ : ℕ → ℝ := fun m ↦ 3 * θ / 4 + (m : ℝ) * (2 * l)
    let Γ : Set Plane :=
      ((fun m : Fin (M_g + 1) ↦ F.param (g₁ m)) '' Set.univ) ∪
        ((fun m : Fin (M_g + 1) ↦ F.param (g₂ m)) '' Set.univ)
    let p : Plane := F.param (Real.pi / 2)
    let B : Finset ℕ := Finset.Icc ⌈(θ / 8 + l) / (2 * l)⌉₊ ⌊(3 * θ / 8) / (2 * l)⌋₊
    ∀ m₁ ∈ B, ∀ m₂ ∈ B, ∃ k₃ : Plane, k₃ ∈ Γ ∩ I₂ ∧
      (![F.param (g₁ m₁), F.param (g₁ m₂), k₃] : Fin 3 → Plane) ∈
        momSet F Λ l Γ p 2 ∩ Set.pi Set.univ I := by
  classical
  intro c₀ F l Λ I₀ I₂ I M_g g₁ g₂ Γ p B m₁ hm₁ m₂ hm₂
  have hl_pos : 0 < l := by positivity
  have hΛ_pos : 0 < Λ := by positivity
  have h2l_pos : 0 < 2 * l := mul_pos two_pos hl_pos
  have hMg_le : (M_g : ℝ) * (2 * l) ≤ θ / 2 :=
    (le_div_iff₀ h2l_pos).mp (Nat.floor_le (div_nonneg (by positivity) h2l_pos.le))
  have hg₁_mem : ∀ m : Fin (M_g + 1), g₁ m ∈ Icc (-3 * θ / 4) (-θ / 4) := fun m ↦ by
    have hm : (m.1 : ℝ) ≤ (M_g : ℝ) := by exact_mod_cast Nat.le_of_lt_succ m.2
    exact ⟨by dsimp [g₁]; nlinarith, by dsimp [g₁]; nlinarith⟩
  have hg₂_mem : ∀ m : Fin (M_g + 1), g₂ m ∈ Icc (3 * θ / 4) (5 * θ / 4) := fun m ↦ by
    have hm : (m.1 : ℝ) ≤ (M_g : ℝ) := by exact_mod_cast Nat.le_of_lt_succ m.2
    exact ⟨by dsimp [g₂]; nlinarith, by dsimp [g₂]; nlinarith⟩
  have hp_tan : F.unitTangent p = WithLp.toLp 2 ![-(1 : ℝ), 0] := by
    dsimp [p]; rw [circleFermiCurve_unitTangent_param, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hp_norm : F.inwardNormal p = WithLp.toLp 2 ![0, -(1 : ℝ)] := by
    dsimp [p]; rw [circleFermiCurve_inwardNormal_param, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ext i; fin_cases i <;> simp
  have hp_eq : p = c₀ + WithLp.toLp 2 ![0, 1] := by
    dsimp [p]; rw [circleFermiCurve_param_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
  let m_lo : ℕ := ⌈(θ / 8 + l) / (2 * l)⌉₊
  let m_hi : ℕ := ⌊(3 * θ / 8) / (2 * l)⌋₊
  have hm_hi_le : m_hi ≤ M_g :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) h2l_pos.le)
  have hm₁_lo : (θ / 8 + l) / (2 * l) ≤ (m₁ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hm₁).1)
  have hm₁_hi : (m₁ : ℝ) ≤ (3 * θ / 8) / (2 * l) :=
    (by exact_mod_cast (Finset.mem_Icc.mp hm₁).2 : (m₁ : ℝ) ≤ (m_hi : ℝ)).trans
      (Nat.floor_le (div_nonneg (by linarith) h2l_pos.le))
  have hm₂_lo : (θ / 8 + l) / (2 * l) ≤ (m₂ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hm₂).1)
  have hm₂_hi : (m₂ : ℝ) ≤ (3 * θ / 8) / (2 * l) :=
    (by exact_mod_cast (Finset.mem_Icc.mp hm₂).2 : (m₂ : ℝ) ≤ (m_hi : ℝ)).trans
      (Nat.floor_le (div_nonneg (by linarith) h2l_pos.le))
  let α₁ : ℝ := g₁ m₁
  let α₂ : ℝ := g₁ m₂
  have hα₁_lo : -5 * θ / 8 + l ≤ α₁ := by
    have := (div_le_iff₀ h2l_pos).mp hm₁_lo
    dsimp [α₁, g₁]; linarith
  have hα₁_hi : α₁ ≤ -3 * θ / 8 := by
    have := (le_div_iff₀ h2l_pos).mp hm₁_hi
    dsimp [α₁, g₁]; linarith
  have hα₂_lo : -5 * θ / 8 + l ≤ α₂ := by
    have := (div_le_iff₀ h2l_pos).mp hm₂_lo
    dsimp [α₂, g₁]; linarith
  have hα₂_hi : α₂ ≤ -3 * θ / 8 := by
    have := (le_div_iff₀ h2l_pos).mp hm₂_hi
    dsimp [α₂, g₁]; linarith
  let α₃_star : ℝ := -(α₁ + α₂)
  have hstar_lo : 3 * θ / 4 ≤ α₃_star := by dsimp [α₃_star]; linarith
  have hstar_hi : α₃_star ≤ 5 * θ / 4 - 2 * l := by dsimp [α₃_star]; linarith
  let q : ℕ := ⌊(α₃_star - 3 * θ / 4) / (2 * l)⌋₊
  have hq_succ_le : q + 1 ≤ M_g := by
    rw [show M_g = ⌊(θ / 2) / (2 * l)⌋₊ from rfl,
      Nat.le_floor_iff (div_nonneg (by linarith) h2l_pos.le)]
    push_cast
    have hq_le : (q : ℝ) ≤ (α₃_star - 3 * θ / 4) / (2 * l) :=
      Nat.floor_le (div_nonneg (by linarith) h2l_pos.le)
    have hsub : (α₃_star - 3 * θ / 4) / (2 * l) + 1 ≤ (θ / 2) / (2 * l) := by
      rw [div_add_one h2l_pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) h2l_pos.le
    linarith
  have hq_le_star : g₂ q ≤ α₃_star := by
    have hfl : (q : ℝ) ≤ (α₃_star - 3 * θ / 4) / (2 * l) :=
      Nat.floor_le (div_nonneg (by linarith) h2l_pos.le)
    have hmul := (le_div_iff₀ h2l_pos).mp hfl
    dsimp [g₂]; linarith
  have hstar_lt_succ : α₃_star < g₂ (q + 1) := by
    have hfl : (α₃_star - 3 * θ / 4) / (2 * l) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul := (div_lt_iff₀ h2l_pos).mp hfl
    dsimp [g₂]; push_cast; linarith
  let m₃ : Fin (M_g + 1) :=
    if α₃_star - g₂ q ≤ l then ⟨q, by omega⟩ else ⟨q + 1, by omega⟩
  let α₃ : ℝ := g₂ m₃
  have hα₃_mem : α₃ ∈ Icc (3 * θ / 4) (5 * θ / 4) := hg₂_mem m₃
  have hα₃_close : |α₃_star - α₃| ≤ l := by
    dsimp [α₃, m₃]
    split_ifs with h
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have : g₂ (q + 1) = g₂ q + 2 * l := by dsimp [g₂]; push_cast; ring
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  let δ₁ : ℝ := (α₃_star - α₃) / 2
  have hδ₁_abs : |δ₁| ≤ l / 2 := by
    dsimp [δ₁]; simp only [abs_div, Nat.abs_ofNat]; linarith
  let x₀ : Plane := F.param α₁ + δ₁ • F.unitTangent (F.param α₁)
  let x₁ : Plane := F.param α₂
  let x₂ : Plane := F.param α₃ + δ₁ • F.unitTangent (F.param α₃)
  have hx₀_mem : x₀ ∈ rectSector F Λ l (F.param α₁) := by
    dsimp only [x₀]
    rw [mem_rectSector, add_sub_cancel_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      F.norm_unitTangent, one_pow, mul_one, F.inner_unitTangent_inwardNormal, mul_zero, abs_zero]
    exact ⟨hδ₁_abs, by positivity⟩
  have hx₁_mem : x₁ ∈ rectSector F Λ l (F.param α₂) :=
    mem_rectSector_self hΛ_pos.le hl_pos.le _
  have hx₂_mem : x₂ ∈ rectSector F Λ l (F.param α₃) := by
    dsimp only [x₂]
    rw [mem_rectSector, add_sub_cancel_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      F.norm_unitTangent, one_pow, mul_one, F.inner_unitTangent_inwardNormal, mul_zero, abs_zero]
    exact ⟨hδ₁_abs, by positivity⟩
  have hsum_mem : (x₀ + x₁ + x₂) ∈ rectSector F Λ l p := by
    rw [mem_rectSector]
    have hdiff0 : (x₀ + x₁ + x₂ - p) 0 =
        (Real.cos α₁ + Real.cos α₂ + Real.cos α₃ - 3) +
          δ₁ * (-Real.sin α₁ - Real.sin α₃) := by
      dsimp only [x₀, x₁, x₂]
      rw [circleFermiCurve_unitTangent_param, circleFermiCurve_unitTangent_param,
        circleFermiCurve_param_one, circleFermiCurve_param_one, circleFermiCurve_param_one, hp_eq]
      simp [c₀]; ring
    have hdiff1 : (x₀ + x₁ + x₂ - p) 1 =
        (Real.sin α₁ + Real.sin α₂ + Real.sin α₃) + δ₁ * (Real.cos α₁ + Real.cos α₃) := by
      dsimp only [x₀, x₁, x₂]
      rw [circleFermiCurve_unitTangent_param, circleFermiCurve_unitTangent_param,
        circleFermiCurve_param_one, circleFermiCurve_param_one, circleFermiCurve_param_one, hp_eq]
      simp [c₀]; ring
    have hinner_t : ⟪x₀ + x₁ + x₂ - p, F.unitTangent p⟫_ℝ = -(x₀ + x₁ + x₂ - p) 0 := by
      rw [hp_tan, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]
    have hinner_n : ⟪x₀ + x₁ + x₂ - p, F.inwardNormal p⟫_ℝ = -(x₀ + x₁ + x₂ - p) 1 := by
      rw [hp_norm, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]
    have hα₁_abs : |α₁| ≤ 5 * θ / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hα₂_abs : |α₂| ≤ 5 * θ / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hα₃_abs : |α₃| ≤ 5 * θ / 4 := abs_le.mpr ⟨by linarith [hα₃_mem.1], hα₃_mem.2⟩
    have hc_of {x b c : ℝ} (hb : 0 < b) (hx : |x| ≤ b) (hcb : b ^ 2 / 2 = c) :
        0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ c :=
      ⟨by linarith [Real.cos_le_one x], (one_sub_cos_le_sq_div_two x).trans
        (hcb ▸ div_le_div_of_nonneg_right (sq_le_sq.mpr (by rwa [abs_of_pos hb])) two_pos.le)⟩
    have hc1 := hc_of (by positivity) hα₁_abs (by ring : (5 * θ / 8) ^ 2 / 2 = 25 / 128 * θ ^ 2)
    have hc2 := hc_of (by positivity) hα₂_abs (by ring : (5 * θ / 8) ^ 2 / 2 = 25 / 128 * θ ^ 2)
    have hc3 := hc_of (by positivity) hα₃_abs (by ring : (5 * θ / 4) ^ 2 / 2 = 25 / 32 * θ ^ 2)
    constructor
    · rw [hinner_t, abs_neg, hdiff0]
      have hs1 : |Real.sin α₁| ≤ 5 * θ / 8 := Real.abs_sin_le_abs.trans hα₁_abs
      have hs3 : |Real.sin α₃| ≤ 5 * θ / 4 := Real.abs_sin_le_abs.trans hα₃_abs
      have hterm1 : |Real.cos α₁ + Real.cos α₂ + Real.cos α₃ - 3| ≤ 2 * θ ^ 2 := by
        rw [abs_le]; constructor <;> linarith [hc1.1, hc1.2, hc2.1, hc2.2, hc3.1, hc3.2]
      have htri := abs_add_le (Real.cos α₁ + Real.cos α₂ + Real.cos α₃ - 3)
        (δ₁ * (-Real.sin α₁ - Real.sin α₃))
      have hterm2' : |δ₁ * (-Real.sin α₁ - Real.sin α₃)| ≤ 2 * θ ^ 2 := by
        rw [abs_mul]
        have hsin_sum : |-Real.sin α₁ - Real.sin α₃| ≤ 2 * θ := by
          have := abs_add_le (-Real.sin α₁) (-Real.sin α₃); rw [abs_neg, abs_neg] at this
          rw [show -Real.sin α₁ - Real.sin α₃ = -Real.sin α₁ + -Real.sin α₃ by ring]; linarith
        have hmul := mul_le_mul hδ₁_abs hsin_sum (abs_nonneg _) (div_nonneg hl_pos.le two_pos.le)
        have h1 := mul_le_mul_of_nonneg_left hθ_le (by positivity : 0 ≤ 16 * θ ^ 2)
        dsimp [l] at hmul; linarith
      dsimp [l]; linarith [htri, hterm1, hterm2']
    · rw [hinner_n, abs_neg, hdiff1]
      have hcancel : α₁ + α₂ + α₃ + 2 * δ₁ = 0 := by dsimp [δ₁, α₃_star]; ring
      have hdecomp : (Real.sin α₁ + Real.sin α₂ + Real.sin α₃) +
          δ₁ * (Real.cos α₁ + Real.cos α₃) =
          ((Real.sin α₁ - α₁) + (Real.sin α₂ - α₂) + (Real.sin α₃ - α₃)) +
            δ₁ * ((Real.cos α₁ - 1) + (Real.cos α₃ - 1)) := by linarith
      rw [hdecomp]
      have hsin1 : |Real.sin α₁ - α₁| ≤ (5 * θ / 8) ^ 3 / 6 :=
        (abs_sin_sub_self_le α₁).trans (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hα₁_abs 3) (by norm_num))
      have hsin2 : |Real.sin α₂ - α₂| ≤ (5 * θ / 8) ^ 3 / 6 :=
        (abs_sin_sub_self_le α₂).trans (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hα₂_abs 3) (by norm_num))
      have hsin3 : |Real.sin α₃ - α₃| ≤ (5 * θ / 4) ^ 3 / 6 :=
        (abs_sin_sub_self_le α₃).trans (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hα₃_abs 3) (by norm_num))
      have hcos_err : |δ₁ * ((Real.cos α₁ - 1) + (Real.cos α₃ - 1))| ≤
          (l / 2) * (125 / 128 * θ ^ 2) := by
        rw [abs_mul]
        refine mul_le_mul hδ₁_abs ?_ (abs_nonneg _) (by positivity)
        rw [abs_le]; constructor <;> linarith [hc1.1, hc1.2, hc3.1, hc3.2]
      have hcos_err' : |δ₁ * ((Real.cos α₁ - 1) + (Real.cos α₃ - 1))| ≤ θ ^ 3 / 32 := by
        have h1 : (l / 2) * (125 / 128 * θ ^ 2) = (125 / 16 * θ ^ 3) * θ := by dsimp [l]; ring
        have h2 := mul_le_mul_of_nonneg_left hθ_le (by positivity : 0 ≤ 125 / 16 * θ ^ 3)
        linarith
      have htri1 := abs_add_le
        ((Real.sin α₁ - α₁) + (Real.sin α₂ - α₂) + (Real.sin α₃ - α₃))
        (δ₁ * ((Real.cos α₁ - 1) + (Real.cos α₃ - 1)))
      have htri2 := abs_add_le ((Real.sin α₁ - α₁) + (Real.sin α₂ - α₂)) (Real.sin α₃ - α₃)
      have htri3 := abs_add_le (Real.sin α₁ - α₁) (Real.sin α₂ - α₂)
      have hpow1 : (5 * θ / 8) ^ 3 / 6 = 125 / 3072 * θ ^ 3 := by ring
      have hpow3 : (5 * θ / 4) ^ 3 / 6 = 125 / 384 * θ ^ 3 := by ring
      dsimp [Λ]
      linarith
  have hm₁_lt : m₁ < M_g + 1 := Nat.lt_succ_of_le ((Finset.mem_Icc.mp hm₁).2.trans hm_hi_le)
  have hm₂_lt : m₂ < M_g + 1 := Nat.lt_succ_of_le ((Finset.mem_Icc.mp hm₂).2.trans hm_hi_le)
  refine ⟨F.param α₃, ⟨Or.inr ⟨m₃, mem_univ _, rfl⟩, ⟨α₃, hα₃_mem, rfl⟩⟩, ?_, ?_⟩
  · refine ⟨fun r ↦ ?_, ![x₀, x₁, x₂], fun r ↦ ?_, ?_⟩
    · fin_cases r
      · exact Or.inl ⟨⟨m₁, hm₁_lt⟩, mem_univ _, rfl⟩
      · exact Or.inl ⟨⟨m₂, hm₂_lt⟩, mem_univ _, rfl⟩
      · exact Or.inr ⟨m₃, mem_univ _, rfl⟩
    · fin_cases r
      · exact hx₀_mem
      · exact hx₁_mem
      · exact hx₂_mem
    · simpa [Fin.sum_univ_three, add_assoc] using hsum_mem
  · intro r _
    fin_cases r
    · exact ⟨α₁, hg₁_mem ⟨m₁, hm₁_lt⟩, rfl⟩
    · exact ⟨α₂, hg₁_mem ⟨m₂, hm₂_lt⟩, rfl⟩
    · exact ⟨α₃, hα₃_mem, rfl⟩

/-- **Disproof of Proposition `\label{pro2a}` (`LMPrevised1.tex`, lines 524–533):** on the
unit circle `F = circleFermiCurve !₂[-3/2, 1/2] 1` with `n = 2`, `δ = θ / 2`, `l = 16 θ²`,
`Λ = θ³`, `I₀ = I₁` around angle `-θ / 2`, `I₂` around angle `θ`, and `p = F.param (π / 2)`, all
hypotheses of Proposition `\label{pro2a}` hold (including the exact literal max-min separation
equation `ω / 3 = max_{i ≠ j} min(dist(I_i, I_j), dist(I_i, a(I_j))) > max(δ, 4 l)`), yet
`#(Mom₃(Γ, p) ∩ (I₀ × I₁ × I₂)) ≥ c / θ²` while the claimed RHS is `≤ 8 K / θ`. -/
theorem not_pro2a :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex →
      ∃ K > 0, ∀ (n : ℕ) (Λ l δ ω : ℝ) (I : Fin (2 * n - 1) → Set Plane) (Γ : Set Plane)
        (p : Plane),
        2 ≤ n → 0 < Λ → Λ ≤ l → l ^ 2 ≤ Λ → l ≤ δ →
        (∀ r, F.IsCurveArc (I r) δ) →
        (∀ i j, i ≠ j → min (setDist (I i) (I j)) (setDist (I i) (F.antipodal '' I j)) ≤ ω / 3) →
        (∃ i j, i ≠ j ∧ min (setDist (I i) (I j)) (setDist (I i) (F.antipodal '' I j)) = ω / 3) →
        max δ (4 * l) < ω / 3 →
        Γ ⊆ (F : Set Plane) → IsWeaklySeparated l Γ → p ∈ F →
        ((momSet F Λ l Γ p n ∩ Set.pi Set.univ I).ncard : ℝ) ≤
          K * (n : ℝ) ^ 2 * (δ / l + 1) ^ (2 * n - 3) * (1 + Λ / (l * ω)) := by
  classical
  intro H
  let c₀ : Plane := WithLp.toLp 2 ![-(3 / 2 : ℝ), (1 / 2 : ℝ)]
  let F : FermiCurve := circleFermiCurve c₀ 1 one_pos
  obtain ⟨K, hK_pos, hK⟩ := H F (circleFermiCurve_isCr c₀ 1 one_pos (by norm_num))
    (circleFermiCurve_isStrictlyConvex c₀ 1 one_pos)
  let θ : ℝ := min (1 / 500 : ℝ) (1 / (1000000 * K))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le : θ ≤ 1 / 500 := min_le_left _ _
  have hθ_K : θ ≤ 1 / (1000000 * K) := min_le_right _ _
  let δ : ℝ := θ / 2
  let l : ℝ := 16 * θ ^ 2
  let Λ : ℝ := θ ^ 3
  have hl_pos : 0 < l := by positivity
  have hΛ_pos : 0 < Λ := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hΛ_le_l : Λ ≤ l := by dsimp [Λ, l]; nlinarith
  have hl2_le_Λ : l ^ 2 ≤ Λ := by dsimp [Λ, l]; nlinarith
  have hl_le_δ : l ≤ δ := by dsimp [l, δ]; nlinarith
  have hδ_lt_L : δ < F.length := by
    rw [circleFermiCurve_length]; dsimp [δ]; linarith [Real.pi_gt_three]
  let I₀ : Set Plane := F.param '' Icc (-3 * θ / 4) (-θ / 4)
  let I₂ : Set Plane := F.param '' Icc (3 * θ / 4) (5 * θ / 4)
  have hI₀_arc : F.IsCurveArc I₀ δ :=
    F.isCurveArc_iff.mpr ⟨hδ_pos, hδ_lt_L, -3 * θ / 4, by
      dsimp only [I₀, δ]; congr 1; ext t; simp only [mem_Icc]
      constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hI₂_arc : F.IsCurveArc I₂ δ :=
    F.isCurveArc_iff.mpr ⟨hδ_pos, hδ_lt_L, 3 * θ / 4, by
      dsimp only [I₂, δ]; congr 1; ext t; simp only [mem_Icc]
      constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  let I : Fin (2 * 2 - 1) → Set Plane := ![I₀, I₀, I₂]
  have hI_arc : ∀ r : Fin 3, F.IsCurveArc (I r) δ := fun r ↦ by
    fin_cases r <;> dsimp [I] <;> first | exact hI₀_arc | exact hI₂_arc
  let d₀ : ℝ := 2 * Real.sin (θ / 2)
  let ω : ℝ := 3 * d₀
  have hd₀_ge : (3 / 4 : ℝ) * θ ≤ d₀ := by
    have := sin_ge_of_nonneg_le_half (x := θ / 2) (by linarith) (by linarith)
    dsimp [d₀]; linarith
  have hd₀_le : d₀ ≤ θ := by
    have := Real.sin_le (by linarith : (0 : ℝ) ≤ θ / 2)
    dsimp [d₀]; linarith
  have hdist_I₀_I₂ : setDist I₀ I₂ = d₀ := by
    refine le_antisymm ?_ ?_
    · have hx : F.param (-θ / 4) ∈ I₀ := ⟨-θ / 4, right_mem_Icc.mpr (by linarith), rfl⟩
      have hy : F.param (3 * θ / 4) ∈ I₂ := ⟨3 * θ / 4, left_mem_Icc.mpr (by linarith), rfl⟩
      calc setDist I₀ I₂ ≤ dist (F.param (-θ / 4)) (F.param (3 * θ / 4)) := setDist_le_dist hx hy
        _ = 2 * |Real.sin ((-θ / 4 - 3 * θ / 4) / 2)| := circleFermiCurve_dist_param c₀ _ _
        _ = d₀ := by
          rw [show (-θ / 4 - 3 * θ / 4) / 2 = -(θ / 2) by ring, Real.sin_neg, abs_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [Real.pi_gt_three]))]
    · refine le_setDist_of_nonempty ⟨_, -θ / 4, right_mem_Icc.mpr (by linarith), rfl⟩
        ⟨_, 3 * θ / 4, left_mem_Icc.mpr (by linarith), rfl⟩ ?_
      rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
      rw [circleFermiCurve_dist_param, show (α - β) / 2 = -((β - α) / 2) by ring,
        Real.sin_neg, abs_neg]
      have hba_ge : θ / 2 ≤ (β - α) / 2 := by linarith [hα.2, hβ.1]
      have hba_le : (β - α) / 2 ≤ Real.pi / 2 := by linarith [hα.1, hβ.2, Real.pi_gt_three]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [Real.pi_gt_three]))]
      have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_gt_three]) hba_le hba_ge
      dsimp [d₀]; linarith
  have hanti_dist : ∀ (A B : Set Plane), (A = I₀ ∨ A = I₂) → (B = I₀ ∨ B = I₂) →
      1 ≤ setDist A (F.antipodal '' B) := by
    intro A B hA hB
    have hmem_bound : ∀ (S : Set Plane), (S = I₀ ∨ S = I₂) →
        S.Nonempty ∧ ∀ x ∈ S, ∃ α : ℝ, |α| ≤ 5 * θ / 4 ∧ x = F.param α := fun S hS ↦ by
      rcases hS with rfl | rfl
      · refine ⟨⟨_, -θ / 4, right_mem_Icc.mpr (by linarith), rfl⟩, ?_⟩
        rintro _ ⟨α, hα, rfl⟩
        exact ⟨α, abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩, rfl⟩
      · refine ⟨⟨_, 3 * θ / 4, left_mem_Icc.mpr (by linarith), rfl⟩, ?_⟩
        rintro _ ⟨α, hα, rfl⟩
        exact ⟨α, abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩, rfl⟩
    obtain ⟨hAne, hAα⟩ := hmem_bound A hA
    obtain ⟨hBne, hBβ⟩ := hmem_bound B hB
    refine le_setDist_of_nonempty hAne (hBne.image _) ?_
    rintro x hx _ ⟨y, hy, rfl⟩
    obtain ⟨α, hα, rfl⟩ := hAα x hx
    obtain ⟨β, hβ, rfl⟩ := hBβ y hy
    rw [circleFermiCurve_antipodal_of_mem c₀ (F.param_mem β), dist_eq_norm,
      circleFermiCurve_param_one, circleFermiCurve_param_one]
    have hcoord0 : (c₀ + WithLp.toLp 2 ![Real.cos α, Real.sin α] -
        ((2 : ℝ) • c₀ - (c₀ + WithLp.toLp 2 ![Real.cos β, Real.sin β]))) 0 =
        Real.cos α + Real.cos β := by
      simp; ring
    have hcos_ge {x : ℝ} (hx : |x| ≤ 5 * θ / 4) : 1 / 2 ≤ Real.cos x := by
      have h1 := one_sub_cos_le_sq_div_two x
      have hx1 : |x| ≤ 1 / 2 := hx.trans (by linarith)
      have hsq : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx1 2
      linarith
    have hca : 1 / 2 ≤ Real.cos α := hcos_ge hα
    have hcb : 1 / 2 ≤ Real.cos β := hcos_ge hβ
    have hle := PiLp.norm_apply_le
      (c₀ + WithLp.toLp 2 ![Real.cos α, Real.sin α] -
        ((2 : ℝ) • c₀ - (c₀ + WithLp.toLp 2 ![Real.cos β, Real.sin β]))) 0
    rw [Real.norm_eq_abs, hcoord0] at hle
    exact (by linarith : (1 : ℝ) ≤ Real.cos α + Real.cos β).trans
      ((le_abs_self _).trans hle)
  have hmin_02 : min (setDist (I 0) (I 2)) (setDist (I 0) (F.antipodal '' I 2)) = ω / 3 := by
    have hω3 : ω / 3 = d₀ := by dsimp [ω]; ring
    rw [hω3]; change min (setDist I₀ I₂) (setDist I₀ (F.antipodal '' I₂)) = d₀
    rw [hdist_I₀_I₂, min_eq_left]
    exact hd₀_le.trans (by linarith [hanti_dist I₀ I₂ (Or.inl rfl) (Or.inr rfl)])
  have hmin_le : ∀ i j : Fin 3, i ≠ j →
      min (setDist (I i) (I j)) (setDist (I i) (F.antipodal '' I j)) ≤ ω / 3 := by
    intro i j hij
    have hω3 : ω / 3 = d₀ := by dsimp [ω]; ring
    rw [hω3]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change min (setDist I₀ I₀) _ ≤ d₀
      refine (min_le_left _ _).trans ?_
      have h0 : setDist I₀ I₀ ≤ 0 := by
        have hx : F.param (-θ / 4) ∈ I₀ := ⟨-θ / 4, right_mem_Icc.mpr (by linarith), rfl⟩
        simpa using setDist_le_dist hx hx
      linarith
    · change min (setDist I₀ I₂) _ ≤ d₀
      exact (min_le_left _ _).trans hdist_I₀_I₂.le
    · change min (setDist I₀ I₀) _ ≤ d₀
      refine (min_le_left _ _).trans ?_
      have hx : F.param (-θ / 4) ∈ I₀ := ⟨-θ / 4, right_mem_Icc.mpr (by linarith), rfl⟩
      linarith [show setDist I₀ I₀ ≤ 0 by simpa using setDist_le_dist hx hx]
    · exact (hij rfl).elim
    · change min (setDist I₀ I₂) _ ≤ d₀
      exact (min_le_left _ _).trans hdist_I₀_I₂.le
    · change min (setDist I₂ I₀) _ ≤ d₀
      rw [setDist_comm]; exact (min_le_left _ _).trans hdist_I₀_I₂.le
    · change min (setDist I₂ I₀) _ ≤ d₀
      rw [setDist_comm]; exact (min_le_left _ _).trans hdist_I₀_I₂.le
    · exact (hij rfl).elim
  have hmax_lt : max δ (4 * l) < ω / 3 := by
    have hω3 : ω / 3 = d₀ := by dsimp [ω]; ring
    have h4l : 4 * l ≤ (64 / 500) * θ := by
      have h1 := mul_le_mul_of_nonneg_left hθ_le (by positivity : 0 ≤ 64 * θ)
      dsimp [l]; linarith
    rw [hω3, max_lt_iff]
    exact ⟨by dsimp [δ]; linarith, by linarith⟩
  -- Build weakly `l`-separated finite circular grid `Γ = Γ₁ ∪ Γ₂`
  let M_g : ℕ := ⌊(θ / 2) / (2 * l)⌋₊
  let g₁ : ℕ → ℝ := fun m ↦ -3 * θ / 4 + (m : ℝ) * (2 * l)
  let g₂ : ℕ → ℝ := fun m ↦ 3 * θ / 4 + (m : ℝ) * (2 * l)
  let Γ₁ : Set Plane := (fun m : Fin (M_g + 1) ↦ F.param (g₁ m)) '' Set.univ
  let Γ₂ : Set Plane := (fun m : Fin (M_g + 1) ↦ F.param (g₂ m)) '' Set.univ
  let Γ : Set Plane := Γ₁ ∪ Γ₂
  have hMg_le : (M_g : ℝ) * (2 * l) ≤ θ / 2 := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity))
  have hg₁_mem : ∀ m : Fin (M_g + 1), g₁ m ∈ Icc (-3 * θ / 4) (-θ / 4) := fun m ↦ by
    have hm : (m.1 : ℝ) ≤ (M_g : ℝ) := by exact_mod_cast Nat.le_of_lt_succ m.2
    have hm0 : 0 ≤ (m.1 : ℝ) * (2 * l) := by positivity
    have hm1 : (m.1 : ℝ) * (2 * l) ≤ θ / 2 :=
      (mul_le_mul_of_nonneg_right hm (by positivity)).trans hMg_le
    exact ⟨by dsimp [g₁]; linarith, by dsimp [g₁]; linarith⟩
  have hg₂_mem : ∀ m : Fin (M_g + 1), g₂ m ∈ Icc (3 * θ / 4) (5 * θ / 4) := fun m ↦ by
    have hm : (m.1 : ℝ) ≤ (M_g : ℝ) := by exact_mod_cast Nat.le_of_lt_succ m.2
    have hm0 : 0 ≤ (m.1 : ℝ) * (2 * l) := by positivity
    have hm1 : (m.1 : ℝ) * (2 * l) ≤ θ / 2 :=
      (mul_le_mul_of_nonneg_right hm (by positivity)).trans hMg_le
    exact ⟨by dsimp [g₂]; linarith, by dsimp [g₂]; linarith⟩
  have hΓ_sub : Γ ⊆ (F : Set Plane) := by
    rintro _ (⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) <;> exact F.param_mem _
  have hsep_param : ∀ {α β : ℝ}, 2 * l ≤ |α - β| → |α - β| ≤ 2 * θ →
      l ≤ dist (F.param α) (F.param β) := fun {α β} hlo hhi ↦ by
    rw [circleFermiCurve_dist_param]
    have hsin : (3 / 4 : ℝ) * (|α - β| / 2) ≤ Real.sin (|α - β| / 2) :=
      sin_ge_of_nonneg_le_half (by positivity) (by linarith)
    have habs : |Real.sin ((α - β) / 2)| = Real.sin (|α - β| / 2) := by
      rcases le_total 0 (α - β) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [abs_of_nonneg h, Real.pi_gt_three]))]
      · rw [abs_of_nonpos h, show (α - β) / 2 = -(-(α - β) / 2) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            (by linarith [abs_of_nonpos h, Real.pi_gt_three]))]
    rw [habs]; linarith
  have hΓ_sep : IsWeaklySeparated l Γ := by
    rw [isWeaklySeparated_iff]
    intro x hx y hy hne
    rcases hx with ⟨m₁, _, rfl⟩ | ⟨m₁, _, rfl⟩ <;> rcases hy with ⟨m₂, _, rfl⟩ | ⟨m₂, _, rfl⟩
    · have hm : m₁.1 ≠ m₂.1 := fun h ↦ hne (by rw [Fin.ext h])
      have hdiff_ge : 2 * l ≤ |g₁ m₁ - g₁ m₂| := by
        have h1 : (1 : ℝ) ≤ |((m₁.1 : ℝ) - (m₂.1 : ℝ))| := by
          have : (1 : ℤ) ≤ |(m₁.1 : ℤ) - (m₂.1 : ℤ)| := Int.one_le_abs (by omega)
          exact_mod_cast this
        rw [show g₁ m₁ - g₁ m₂ = ((m₁.1 : ℝ) - (m₂.1 : ℝ)) * (2 * l) by dsimp [g₁]; ring,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * l)]
        simpa using mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * l)
      exact hsep_param hdiff_ge (abs_le.mpr
        ⟨by linarith [(hg₁_mem m₁).1, (hg₁_mem m₂).2],
         by linarith [(hg₁_mem m₁).2, (hg₁_mem m₂).1]⟩)
    · have h2l_le_θ : 2 * l ≤ θ := by dsimp [δ] at hl_le_δ; linarith
      exact hsep_param
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith [(hg₁_mem m₁).2, (hg₂_mem m₂).1])]
            linarith [(hg₁_mem m₁).2, (hg₂_mem m₂).1])
        (abs_le.mpr ⟨by linarith [(hg₁_mem m₁).1, (hg₂_mem m₂).2],
          by linarith [(hg₁_mem m₁).2, (hg₂_mem m₂).1]⟩)
    · have h2l_le_θ : 2 * l ≤ θ := by dsimp [δ] at hl_le_δ; linarith
      exact hsep_param
        (by rw [abs_of_nonneg (by linarith [(hg₁_mem m₂).2, (hg₂_mem m₁).1])]
            linarith [(hg₁_mem m₂).2, (hg₂_mem m₁).1])
        (abs_le.mpr ⟨by linarith [(hg₂_mem m₁).1, (hg₁_mem m₂).2],
          by linarith [(hg₂_mem m₁).2, (hg₁_mem m₂).1]⟩)
    · have hm : m₁.1 ≠ m₂.1 := fun h ↦ hne (by rw [Fin.ext h])
      have hdiff_ge : 2 * l ≤ |g₂ m₁ - g₂ m₂| := by
        have h1 : (1 : ℝ) ≤ |((m₁.1 : ℝ) - (m₂.1 : ℝ))| := by
          exact_mod_cast (Int.one_le_abs (by omega) : (1 : ℤ) ≤ |(m₁.1 : ℤ) - (m₂.1 : ℤ)|)
        rw [show g₂ m₁ - g₂ m₂ = ((m₁.1 : ℝ) - (m₂.1 : ℝ)) * (2 * l) by dsimp [g₂]; ring,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * l)]
        simpa using mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * l)
      exact hsep_param hdiff_ge (abs_le.mpr
        ⟨by linarith [(hg₂_mem m₁).1, (hg₂_mem m₂).2],
         by linarith [(hg₂_mem m₁).2, (hg₂_mem m₂).1]⟩)
  let p : Plane := F.param (Real.pi / 2)
  have hbound := hK 2 Λ l δ ω I Γ p le_rfl hΛ_pos hΛ_le_l hl2_le_Λ hl_le_δ hI_arc hmin_le
    ⟨0, 2, by decide, hmin_02⟩ hmax_lt hΓ_sub hΓ_sep (F.param_mem _)
  clear H hK
  have h2l_pos : 0 < 2 * l := mul_pos two_pos hl_pos
  let m_lo : ℕ := ⌈(θ / 8 + l) / (2 * l)⌉₊
  let m_hi : ℕ := ⌊(3 * θ / 8) / (2 * l)⌋₊
  let B : Finset ℕ := Finset.Icc m_lo m_hi
  have hm_hi_le : m_hi ≤ M_g := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith)
    h2l_pos.le)
  have hm_pair : ∀ m₁ ∈ B, ∀ m₂ ∈ B,
      ∃ k₃ : Plane, k₃ ∈ Γ ∩ I₂ ∧
        (![F.param (g₁ m₁), F.param (g₁ m₂), k₃] : Fin 3 → Plane) ∈
          momSet F Λ l Γ p 2 ∩ Set.pi Set.univ I :=
    pro2a_pair_witness hθ_pos hθ_le
  let S_lhs : Set (Fin 3 → Plane) := momSet F Λ l Γ p 2 ∩ Set.pi Set.univ I
  have hS_fin : S_lhs.Finite := by
    have hΓ_fin : Γ.Finite :=
      ((Set.finite_univ.image _).union (Set.finite_univ.image _))
    have hpi_fin : (Set.pi Set.univ fun _ : Fin 3 ↦ Γ).Finite := by
      let e : (Set.pi Set.univ fun _ : Fin 3 ↦ Γ) ≃ (Fin 3 → Γ) :=
        { toFun := fun f r ↦ ⟨f.1 r, f.2 r (mem_univ r)⟩
          invFun := fun g ↦ ⟨fun r ↦ (g r).1, fun r _ ↦ (g r).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have _ : Finite Γ := hΓ_fin.to_subtype
      have _ : Finite (Set.pi Set.univ fun _ : Fin 3 ↦ Γ) := Finite.of_equiv _ e.symm
      exact Set.toFinite _
    exact hpi_fin.subset fun k hk r _ ↦ hk.1.1 r
  choose k₃ hk₃_mem using fun p : ↥B × ↥B ↦ hm_pair p.1.1 p.1.2 p.2.1 p.2.2
  let φ : ↥B × ↥B → S_lhs := fun q ↦
    ⟨![F.param (g₁ q.1.1), F.param (g₁ q.2.1), k₃ q], (hk₃_mem q).2⟩
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hq
    have h0 : F.param (g₁ q₁.1.1) = F.param (g₁ q₂.1.1) := congrFun (congrArg Subtype.val hq) 0
    have h1 : F.param (g₁ q₁.2.1) = F.param (g₁ q₂.2.1) := congrFun (congrArg Subtype.val hq) 1
    have hsub_I : Icc (-3 * θ / 4) (-θ / 4) ⊆ Ico (-3 * θ / 4) (-3 * θ / 4 + F.length) :=
      fun t ht ↦ ⟨ht.1, by rw [circleFermiCurve_length]; linarith [ht.2, Real.pi_gt_three]⟩
    have hinj_I : Set.InjOn F.param (Icc (-3 * θ / 4) (-θ / 4)) :=
      (F.injOn_param_Ico_add (-3 * θ / 4)).mono hsub_I
    have hg_inj : ∀ {a b : ℕ}, a ∈ B → b ∈ B → F.param (g₁ a) = F.param (g₁ b) → a = b := by
      intro a b ha hb hab
      have ha' := hg₁_mem ⟨a, Nat.lt_succ_of_le ((Finset.mem_Icc.mp ha).2.trans hm_hi_le)⟩
      have hb' := hg₁_mem ⟨b, Nat.lt_succ_of_le ((Finset.mem_Icc.mp hb).2.trans hm_hi_le)⟩
      have heq : g₁ a = g₁ b := hinj_I ha' hb' hab
      have hcast : (a : ℝ) = (b : ℝ) :=
        mul_right_cancel₀ (mul_pos two_pos hl_pos).ne' (add_left_cancel heq)
      exact_mod_cast hcast
    exact Prod.ext (Subtype.ext (hg_inj q₁.1.2 q₂.1.2 h0)) (Subtype.ext (hg_inj q₁.2.2 q₂.2.2 h1))
  have _ : Finite S_lhs := hS_fin.to_subtype
  have hcard_ge : B.card * B.card ≤ S_lhs.ncard := by
    have h1 := Nat.card_le_card_of_injective φ hφ_inj
    rwa [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at h1
  have hB_ge : 1 / (256 * θ) ≤ (B.card : ℝ) := by
    have hlo_lt : (m_lo : ℝ) < (θ / 8 + l) / (2 * l) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhi_gt : (3 * θ / 8) / (2 * l) - 1 < (m_hi : ℝ) := Nat.sub_one_lt_floor _
    have hdiff : 1 / (256 * θ) ≤ (m_hi : ℝ) + 1 - (m_lo : ℝ) := by
      have hcalc : (3 * θ / 8) / (2 * l) - (θ / 8 + l) / (2 * l) =
          2 * (1 / (256 * θ)) - 1 / 2 := by
        dsimp [l]; field_simp [hθ_pos.ne']; ring
      have hsmall : (3 / 2 : ℝ) ≤ 1 / (256 * θ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hle_m : m_lo ≤ m_hi + 1 := by
      have : (m_lo : ℝ) ≤ (m_hi : ℝ) + 1 := by linarith [show (0 : ℝ) < 1 / (256 * θ) by positivity]
      exact_mod_cast this
    have hcard_eq : (B.card : ℝ) = (m_hi : ℝ) + 1 - (m_lo : ℝ) := by
      rw [show B.card = m_hi + 1 - m_lo from Nat.card_Icc m_lo m_hi, Nat.cast_sub hle_m]
      push_cast; ring
    linarith
  have hlhs_ge : 1 / (65536 * θ ^ 2) ≤ (S_lhs.ncard : ℝ) := by
    have h1 : (1 / (256 * θ)) ^ 2 ≤ ((B.card : ℝ) * (B.card : ℝ)) := by
      rw [sq]; exact mul_self_le_mul_self (by positivity) hB_ge
    have h2 : ((B.card : ℝ) * (B.card : ℝ)) ≤ (S_lhs.ncard : ℝ) := by exact_mod_cast hcard_ge
    calc 1 / (65536 * θ ^ 2) = (1 / (256 * θ)) ^ 2 := by ring
      _ ≤ (B.card : ℝ) * (B.card : ℝ) := h1
      _ ≤ (S_lhs.ncard : ℝ) := h2
  have hrhs_le : K * ((2 : ℕ) : ℝ) ^ 2 * (δ / l + 1) ^ (2 * 2 - 3) * (1 + Λ / (l * ω)) ≤
      8 * K / θ := by
    have hδl : δ / l + 1 ≤ 1 / θ := by
      have h1 : δ / l = 1 / (32 * θ) := by dsimp [δ, l]; field_simp [hθ_pos.ne']; ring
      rw [h1, le_div_iff₀ hθ_pos, add_mul, one_mul]
      have : 1 / (32 * θ) * θ = 1 / 32 := by field_simp [hθ_pos.ne']
      linarith
    have hω_ge : 2 * θ ≤ ω := by dsimp [ω]; linarith
    have hω_pos : 0 < ω := by linarith
    have hΛlω : Λ / (l * ω) ≤ 1 := by
      rw [div_le_one (mul_pos hl_pos hω_pos)]
      have hmul : l * (2 * θ) ≤ l * ω := mul_le_mul_of_nonneg_left hω_ge hl_pos.le
      have hid : l * (2 * θ) = 32 * Λ := by dsimp [l, Λ]; ring
      linarith [hΛ_pos]
    rw [show 2 * 2 - 3 = 1 by norm_num, pow_one, Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hstep1 : K * 4 * (δ / l + 1) ≤ K * 4 * (1 / θ) :=
      mul_le_mul_of_nonneg_left hδl (by positivity)
    have h1 : K * 4 * (δ / l + 1) * (1 + Λ / (l * ω)) ≤ K * 4 * (1 / θ) * 2 :=
      mul_le_mul hstep1 (by linarith)
        (add_nonneg zero_le_one (div_nonneg hΛ_pos.le (mul_pos hl_pos hω_pos).le))
        (by positivity)
    linarith [show K * 4 * (1 / θ) * 2 = 8 * K / θ by ring]
  have hcontra : 8 * K / θ < 1 / (65536 * θ ^ 2) := by
    have h1 : K * θ ≤ 1 / 1000000 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1000000 * K)).mp hθ_K
      linarith
    rw [div_lt_div_iff₀ hθ_pos (by positivity),
      show 8 * K * (65536 * θ ^ 2) = 524288 * (K * θ) * θ by ring]
    exact mul_lt_mul_of_pos_right (by linarith : 524288 * (K * θ) < 1) hθ_pos
  linarith

/-! ### Section 5: Disproof of Theorem `\label{pro2}` -/

/-- **Disproof of Theorem `\label{pro2}` (`LMPrevised1.tex`, lines 544–556):** for every
fixed `M ≥ 10`, on the `C^∞` strictly convex `D₃`-symmetric quasi-symmetric curve
`F = tripodFermiCurve` with `n = 2`, even `j = 2 * m`, `δ = M ^ (-j)`, and a collar-sector
sectorization `S_F` of length `M ^ (-j / 2)`, the symmetric `y`-axis points `(0, ±y₀) ∈ F` yield
at least one valid tuple in `\SS₃`, so `#\SS₃ ≥ 1 > K ^ 4 * M ^ (-j / 2)` for large `j`. -/
theorem not_pro2 (M : ℝ) (hM : 10 ≤ M) :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex →
      (F.IsQuasiAsymmetric 2 ∨ F.IsQuasiSymmetric 2) →
      ∃ K > 0, ∀ (j n : ℕ) (δ : ℝ) (S_F : Set (Set Plane)) (I : Fin (2 * n) → Set Plane)
        (s₁ : Set Plane),
        2 ≤ j → (hn : 2 ≤ n) → F.IsSectorization (M ^ (-(j : ℝ) / 2)) S_F →
        M ^ (-(j : ℤ)) ≤ δ → δ ≤ M ^ (-(j : ℝ) / 2) →
        (∀ r, F.IsCurveArc (I r) δ) → s₁ ∈ S_F →
        let S := {s : Fin (2 * n - 1) → Set Plane | (∀ r, s r ∈ S_F) ∧
          ∃ k : Fin (2 * n) → Plane,
            (∀ r : Fin (2 * n), nearestPointProj (F : Set Plane) (k r) ∈
              (if _hr : r.1 = 0 then s₁ else s ⟨r.1 - 1, by omega⟩) ∩ I r) ∧
            (∀ r, ‖k r - nearestPointProj (F : Set Plane) (k r)‖ ≤ K * M ^ (-(j : ℤ))) ∧
            ‖∑ r, k r‖ ≤ K * M ^ (-(j : ℤ))}
        (S.ncard : ℝ) ≤ K ^ (2 * n) * (δ / M ^ (-(j : ℝ) / 2)) ^ (2 * n - 3) := by
  classical
  intro H
  have hM_pos : 0 < M := by linarith
  obtain ⟨K, hK_pos, hK⟩ := H tripodFermiCurve (tripodFermiCurve_isCr 2 (by norm_num))
    tripodFermiCurve_isStrictlyConvex (Or.inr (tripodFermiCurve_isQuasiSymmetric 2 (by norm_num)))
  obtain ⟨y₀, _, hp_pos, hp_neg⟩ := exists_pos_mem_tripodFermiCurve_yAxis
  let p_pos : Plane := WithLp.toLp 2 ![0, y₀]
  let p_neg : Plane := WithLp.toLp 2 ![0, -y₀]
  -- Pick `m ≥ 1` large enough that `M ^ m > max (15 / F.length) (K ^ 4)`
  obtain ⟨m, hm_ge⟩ := exists_nat_gt (max (15 / tripodFermiCurve.length) (K ^ 4))
  let m' : ℕ := max m 1
  have hm'_ge1 : 1 ≤ m' := le_max_right m 1
  have hm'_gt : max (15 / tripodFermiCurve.length) (K ^ 4) < (m' : ℝ) :=
    hm_ge.trans_le (by exact_mod_cast le_max_left m 1)
  have hMm_ge : (m' : ℝ) ≤ M ^ m' := by
    have h1 : (m' : ℝ) ≤ (2 : ℝ) ^ m' := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m')).le
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (by linarith) m')
  let j : ℕ := 2 * m'
  have hj_ge2 : 2 ≤ j := by dsimp [j]; omega
  let l : ℝ := M ^ (-(m' : ℤ))
  have hl_eq : M ^ (-(j : ℝ) / 2) = l := by
    have hexp : -(j : ℝ) / 2 = (-(m' : ℤ) : ℤ) := by dsimp [j]; push_cast; ring
    rw [hexp, Real.rpow_intCast]
  have hl_pos : 0 < l := zpow_pos hM_pos _
  have hl_le : l ≤ tripodFermiCurve.length / 15 := by
    have h1 : 15 / tripodFermiCurve.length < M ^ m' :=
      (le_max_left _ _).trans_lt (hm'_gt.trans_le hMm_ge)
    have h2 : 15 < M ^ m' * tripodFermiCurve.length :=
      (div_lt_iff₀ tripodFermiCurve.length_pos).mp h1
    rw [show l = (M ^ m')⁻¹ by simp [l, zpow_neg, zpow_natCast], le_div_iff₀ (by norm_num),
      inv_mul_le_iff₀ (pow_pos hM_pos m')]
    linarith
  obtain ⟨S_F, hSF, _, _⟩ :=
    exists_collarSector_isSectorization tripodFermiCurve hM_pos j 0 hl_pos hl_le
  let δ : ℝ := M ^ (-(j : ℤ))
  have hδ_pos : 0 < δ := zpow_pos hM_pos _
  have hδ_le_l : δ ≤ l := by
    dsimp [δ, l, j]
    exact zpow_le_zpow_right₀ (by linarith : (1 : ℝ) ≤ M) (by omega)
  have hδ_lt_L : δ < tripodFermiCurve.length := by linarith [tripodFermiCurve.length_pos]
  let I_pos : Set Plane := tripodFermiCurve.param ''
    Icc (tripodFermiCurve.arcParam p_pos) (tripodFermiCurve.arcParam p_pos + δ)
  let I_neg : Set Plane := tripodFermiCurve.param ''
    Icc (tripodFermiCurve.arcParam p_neg) (tripodFermiCurve.arcParam p_neg + δ)
  have hI_pos_arc : tripodFermiCurve.IsCurveArc I_pos δ :=
    tripodFermiCurve.isCurveArc_iff.mpr ⟨hδ_pos, hδ_lt_L, _, rfl⟩
  have hI_neg_arc : tripodFermiCurve.IsCurveArc I_neg δ :=
    tripodFermiCurve.isCurveArc_iff.mpr ⟨hδ_pos, hδ_lt_L, _, rfl⟩
  have hp_pos_I : p_pos ∈ I_pos :=
    ⟨tripodFermiCurve.arcParam p_pos, left_mem_Icc.mpr (by linarith),
      tripodFermiCurve.param_arcParam hp_pos⟩
  have hp_neg_I : p_neg ∈ I_neg :=
    ⟨tripodFermiCurve.arcParam p_neg, left_mem_Icc.mpr (by linarith),
      tripodFermiCurve.param_arcParam hp_neg⟩
  let I : Fin (2 * 2) → Set Plane := ![I_pos, I_neg, I_pos, I_neg]
  have hI_arc : ∀ r : Fin 4, tripodFermiCurve.IsCurveArc (I r) δ := fun r ↦ by
    fin_cases r <;> dsimp [I] <;> first | exact hI_pos_arc | exact hI_neg_arc
  obtain ⟨s_pos, hs_pos_S, hp_pos_s⟩ :=
    Set.mem_sUnion.mp ((tripodFermiCurve.isSectorization_iff.mp hSF).2.1 hp_pos)
  obtain ⟨s_neg, hs_neg_S, hp_neg_s⟩ :=
    Set.mem_sUnion.mp ((tripodFermiCurve.isSectorization_iff.mp hSF).2.1 hp_neg)
  have hbound := hK j 2 δ S_F I s_pos hj_ge2 le_rfl (hl_eq.symm ▸ hSF) le_rfl
    (hl_eq.symm ▸ hδ_le_l) hI_arc hs_pos_S
  clear H hK
  dsimp only at hbound
  set S := {s : Fin 3 → Set Plane | (∀ r, s r ∈ S_F) ∧
    ∃ k : Fin 4 → Plane,
      (∀ r : Fin 4, nearestPointProj (tripodFermiCurve : Set Plane) (k r) ∈
        (if _hr : r.1 = 0 then s_pos else s ⟨r.1 - 1, by omega⟩) ∩ I r) ∧
      (∀ r, ‖k r - nearestPointProj (tripodFermiCurve : Set Plane) (k r)‖ ≤ K * M ^ (-(j : ℤ))) ∧
      ‖∑ r, k r‖ ≤ K * M ^ (-(j : ℤ))}
  have hS_fin : S.Finite := by
    have hSF_fin : S_F.Finite := hSF.finite
    let e : (Set.pi Set.univ fun _ : Fin 3 ↦ S_F) ≃ (Fin 3 → S_F) :=
      { toFun := fun f r ↦ ⟨f.1 r, f.2 r (mem_univ r)⟩
        invFun := fun g ↦ ⟨fun r ↦ (g r).1, fun r _ ↦ (g r).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have _ : Finite S_F := hSF_fin.to_subtype
    have _ : Finite (Set.pi Set.univ fun _ : Fin 3 ↦ S_F) := Finite.of_equiv _ e.symm
    exact (Set.toFinite (Set.pi Set.univ fun _ : Fin 3 ↦ S_F)).subset fun s hs r _ ↦ hs.1 r
  have hproj_pos : nearestPointProj (tripodFermiCurve : Set Plane) p_pos = p_pos :=
    nearestPointProj_of_mem hp_pos
  have hproj_neg : nearestPointProj (tripodFermiCurve : Set Plane) p_neg = p_neg :=
    nearestPointProj_of_mem hp_neg
  have hs_mem : (![s_neg, s_pos, s_neg] : Fin 3 → Set Plane) ∈ S := by
    refine ⟨fun r ↦ by fin_cases r <;> assumption, ![p_pos, p_neg, p_pos, p_neg], ?_, ?_, ?_⟩
    · intro r; fin_cases r
      · dsimp [I]; rw [hproj_pos]; exact ⟨hp_pos_s, hp_pos_I⟩
      · dsimp [I]; rw [hproj_neg]; exact ⟨hp_neg_s, hp_neg_I⟩
      · dsimp [I]; rw [hproj_pos]; exact ⟨hp_pos_s, hp_pos_I⟩
      · dsimp [I]; rw [hproj_neg]; exact ⟨hp_neg_s, hp_neg_I⟩
    · intro r; fin_cases r
      · dsimp; rw [hproj_pos, sub_self, norm_zero]; positivity
      · dsimp; rw [hproj_neg, sub_self, norm_zero]; positivity
      · dsimp; rw [hproj_pos, sub_self, norm_zero]; positivity
      · dsimp; rw [hproj_neg, sub_self, norm_zero]; positivity
    · have hsum0 : (∑ r : Fin 4, (![p_pos, p_neg, p_pos, p_neg] : Fin 4 → Plane) r) = 0 := by
        rw [Fin.sum_univ_four]
        ext i; fin_cases i <;> simp [p_pos, p_neg]
      rw [hsum0, norm_zero]; positivity
  have hncard_pos : 1 ≤ S.ncard := Nat.succ_le_of_lt ((Set.ncard_pos hS_fin).mpr ⟨_, hs_mem⟩)
  have hncard_ge1 : (1 : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hncard_pos
  have hrhs_lt1 : K ^ (2 * 2) * (δ / M ^ (-(j : ℝ) / 2)) ^ (2 * 2 - 3) < 1 := by
    rw [hl_eq, show 2 * 2 - 3 = 1 by norm_num, pow_one, show 2 * 2 = 4 by norm_num]
    have hdiv : δ / l = (M ^ m')⁻¹ := by
      dsimp [δ, l, j]
      rw [← zpow_sub₀ hM_pos.ne', show -(2 * (m' : ℤ)) - -(m' : ℤ) = -(m' : ℤ) by omega,
        zpow_neg, zpow_natCast]
    rw [hdiv, mul_inv_lt_iff₀ (pow_pos hM_pos m'), one_mul]
    exact (le_max_right _ _).trans_lt (hm'_gt.trans_le hMm_ge)
  linarith

end Papers.arxiv_2109_02135
