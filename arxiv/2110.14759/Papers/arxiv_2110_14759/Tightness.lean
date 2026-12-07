module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đ. Khuê Lê-Huu, Karteek Alahari,
   "Regularized Frank-Wolfe for Dense CRFs: Generalizing Mean Field and Beyond",
   arXiv:2110.14759 (v2), https://arxiv.org/abs/2110.14759. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2110_14759.Energy

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Relaxation Tightness and Rounding Bounds for Regularized Frank-Wolfe

Formalization of Section 4.2 and Appendix C.2 of Lê-Huu and Alahari (`arXiv:2110.14759v2`), proving
additive energy-tightness bounds for global minimizers of regularized continuous CRF objectives
under both nearest rounding and block coordinate descent (BCD) rounding, along with the five
explicit regularizer corollaries. All results hold under standard Lean axioms.

## Main declarations

- **Nearest rounding and energy variation**: `nearestRoundIndex`, `nearestRoundCRF`,
  `IsNearestRoundSimplex`, `IsNearestRoundCRF`, `norm_sub_sq_le_one_sub_inv_card`,
  `norm_sub_sq_le_card_mul_one_sub_inv_card`, `nearestRoundingConst`,
  `abs_continuousEnergy_sub_le_of_isNearestRoundCRF`.
- **BCD rounding**: `bcdNodeStep`, `bcdRoundCRF`, `IsBCDRoundCRF`,
  `bcdRoundCRF_mem_discreteSimplex`, `continuousEnergy_bcdRoundCRF_le`, `isBCDRoundCRF_bcdRoundCRF`.
- **Additive energy tightness bounds**: `exists_isMinOn_continuousEnergy_add`,
  `exists_isMinOn_continuousEnergy_discreteSimplex`, `continuousEnergy_bcd_le_add_gap`,
  `continuousEnergy_nearest_le_add_gap_add_const`.
- **Regularizer corollaries**: `continuousEnergy_bcd_eq_of_zero_reg`,
  `continuousEnergy_bcd_le_ravikumarLafferty`, `continuousEnergy_bcd_le_l2`,
  `continuousEnergy_bcd_le_entropy`, `half_one_sub_inv_lt_log_of_two_le`,
  `l2_tightness_gap_lt_entropy_of_five_le`.

## Source correspondence

- `arXiv:2110.14759v2`, Section 4.2 (`sec:tightness-analysis`, Theorem 2
  `theorem:energy-additive-bound`): nearest and BCD rounding procedures, additive energy-tightness
  bounds, and the zero, Ravikumar–Lafferty QP, `ℓ₂`, and entropic regularizer corollaries.
- `arXiv:2110.14759v2`, Appendix C.2 (`sec:tightness-full`, `eq:rounding-bound-C`, Lemma 4
  `eq:rounding-bound-d`, `eq:rounding-bound`): simplex nearest-vertex distance bound
  `1 - 1 / |S|` and continuous-energy variation constant `C`.
-/

public section

noncomputable section

open Filter Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2110_14759

/-! ### 1. Nearest rounding on the simplex and CRF energy variation bound -/

section NearestRounding

variable {V S : Type*}

/-- Canonical nearest-vertex index for a simplex point `z : EuclideanSpace ℝ S`, selecting an
index attaining the maximum coordinate. -/
@[expose]
def nearestRoundIndex [Fintype S] [Nonempty S] (z : EuclideanSpace ℝ S) : S :=
  (Finset.univ.exists_max_image (fun s : S ↦ z s) Finset.univ_nonempty).choose

/-- Definitional unfolding of `nearestRoundIndex`. -/
theorem nearestRoundIndex_def [Fintype S] [Nonempty S] (z : EuclideanSpace ℝ S) :
    nearestRoundIndex z =
      (Finset.univ.exists_max_image (fun s : S ↦ z s) Finset.univ_nonempty).choose := rfl

/-- Every coordinate of `z` is at most `z (nearestRoundIndex z)`. -/
theorem apply_le_apply_nearestRoundIndex [Fintype S] [Nonempty S]
    (z : EuclideanSpace ℝ S) (t : S) : z t ≤ z (nearestRoundIndex z) :=
  (Finset.univ.exists_max_image (fun s : S ↦ z s) Finset.univ_nonempty).choose_spec.2
    t (Finset.mem_univ t)

/-- Predicate asserting that `v` is a nearest-vertex rounding of `z` on `stdSimplex S`. -/
@[expose]
def IsNearestRoundSimplex [DecidableEq S] (z v : EuclideanSpace ℝ S) : Prop :=
  ∃ sStar : S, (∀ t : S, z t ≤ z sStar) ∧ v = EuclideanSpace.single sStar (1 : ℝ)

/-- Definitional unfolding of `IsNearestRoundSimplex`. -/
theorem isNearestRoundSimplex_def [DecidableEq S] (z v : EuclideanSpace ℝ S) :
    IsNearestRoundSimplex z v =
      (∃ sStar : S, (∀ t : S, z t ≤ z sStar) ∧ v = EuclideanSpace.single sStar (1 : ℝ)) := rfl

/-- Characterization of `IsNearestRoundSimplex`. -/
@[simp, grind =]
theorem isNearestRoundSimplex_iff [DecidableEq S] {z v : EuclideanSpace ℝ S} :
    IsNearestRoundSimplex z v ↔
      ∃ sStar : S, (∀ t : S, z t ≤ z sStar) ∧ v = EuclideanSpace.single sStar (1 : ℝ) := Iff.rfl

/-- Canonical nearest-rounding map `x ↦ oneHotAssign (fun i ↦ nearestRoundIndex (nodeSlice x i))`
from `crfSimplex V S` to `discreteSimplex V S`. -/
@[expose]
def nearestRoundCRF [Fintype S] [DecidableEq S] [Nonempty S]
    (x : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  oneHotAssign (fun i ↦ nearestRoundIndex (nodeSlice x i))

/-- Definitional unfolding of `nearestRoundCRF`. -/
theorem nearestRoundCRF_def [Fintype S] [DecidableEq S] [Nonempty S]
    (x : EuclideanSpace ℝ (V × S)) :
    nearestRoundCRF x = oneHotAssign (fun i ↦ nearestRoundIndex (nodeSlice x i)) := rfl

/-- `nearestRoundCRF x` belongs to `discreteSimplex V S`. -/
theorem nearestRoundCRF_mem_discreteSimplex [Fintype S] [DecidableEq S] [Nonempty S]
    (x : EuclideanSpace ℝ (V × S)) :
    nearestRoundCRF x ∈ discreteSimplex V S :=
  oneHotAssign_mem_discreteSimplex _

/-- Predicate asserting that `y` is obtained from `x` by coordinatewise nearest rounding across all
nodes. -/
@[expose]
def IsNearestRoundCRF [DecidableEq S] (x y : EuclideanSpace ℝ (V × S)) : Prop :=
  ∃ σ : V → S, (∀ i : V, ∀ t : S, x (i, t) ≤ x (i, σ i)) ∧ y = oneHotAssign σ

/-- Definitional unfolding of `IsNearestRoundCRF`. -/
theorem isNearestRoundCRF_def [DecidableEq S] (x y : EuclideanSpace ℝ (V × S)) :
    IsNearestRoundCRF x y =
      (∃ σ : V → S, (∀ i : V, ∀ t : S, x (i, t) ≤ x (i, σ i)) ∧ y = oneHotAssign σ) := rfl

/-- Characterization of `IsNearestRoundCRF`. -/
@[simp, grind =]
theorem isNearestRoundCRF_iff [DecidableEq S] {x y : EuclideanSpace ℝ (V × S)} :
    IsNearestRoundCRF x y ↔
      ∃ σ : V → S, (∀ i : V, ∀ t : S, x (i, t) ≤ x (i, σ i)) ∧ y = oneHotAssign σ := Iff.rfl

/-- Every `y` satisfying `IsNearestRoundCRF x y` lies in `discreteSimplex V S`. -/
theorem IsNearestRoundCRF.mem_discreteSimplex [Fintype S] [DecidableEq S]
    {x y : EuclideanSpace ℝ (V × S)} (hy : IsNearestRoundCRF x y) :
    y ∈ discreteSimplex V S := by
  obtain ⟨σ, _, rfl⟩ := hy
  exact oneHotAssign_mem_discreteSimplex σ

/-- The canonical `nearestRoundCRF x` satisfies `IsNearestRoundCRF x (nearestRoundCRF x)`. -/
theorem isNearestRoundCRF_nearestRoundCRF [Fintype S] [DecidableEq S] [Nonempty S]
    (x : EuclideanSpace ℝ (V × S)) :
    IsNearestRoundCRF x (nearestRoundCRF x) :=
  ⟨fun i ↦ nearestRoundIndex (nodeSlice x i),
    fun i t ↦ apply_le_apply_nearestRoundIndex (nodeSlice x i) t, rfl⟩

/-- If `IsNearestRoundCRF x y`, each node slice `nodeSlice y i` is a nearest rounding of
`nodeSlice x i` on `stdSimplex S`. -/
theorem IsNearestRoundCRF.nodeSlice [DecidableEq S] {x y : EuclideanSpace ℝ (V × S)}
    (hy : IsNearestRoundCRF x y) (i : V) :
    IsNearestRoundSimplex (nodeSlice x i) (nodeSlice y i) := by
  obtain ⟨σ, hσ, rfl⟩ := hy
  exact ⟨σ i, hσ i, nodeSlice_oneHotAssign σ i⟩

/-- Squared Euclidean distance bound on `Optimization.stdSimplex S`: for any `z ∈ stdSimplex S` and
nearest-vertex rounding `v` of `z`, `‖z - v‖ ^ 2 ≤ 1 - 1 / |S|`. -/
theorem norm_sub_sq_le_one_sub_inv_card [Fintype S] [DecidableEq S] [Nonempty S]
    {z v : EuclideanSpace ℝ S} (hz : z ∈ Optimization.stdSimplex S)
    (hv : IsNearestRoundSimplex z v) :
    ‖z - v‖ ^ 2 ≤ 1 - 1 / (Fintype.card S : ℝ) := by
  obtain ⟨sStar, hmax, rfl⟩ := hv
  let rem : Finset S := Finset.univ.erase sStar
  let Srem : ℝ := ∑ t ∈ rem, z t
  have hz_sum : z sStar + Srem = 1 := by
    rw [← hz.2, Finset.add_sum_erase Finset.univ z (Finset.mem_univ sStar)]
  have hnorm : ‖z - EuclideanSpace.single sStar (1 : ℝ)‖ ^ 2 =
      Srem ^ 2 + ∑ t ∈ rem, z t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sStar)]
    have hfirst : ((z - EuclideanSpace.single sStar (1 : ℝ)) sStar) ^ 2 = Srem ^ 2 := by
      simp only [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
      have hdiff : z sStar - 1 = -Srem := by linarith
      rw [hdiff, neg_sq]
    have hrest :
        ∑ t ∈ rem, ((z - EuclideanSpace.single sStar (1 : ℝ)) t) ^ 2 = ∑ t ∈ rem, z t ^ 2 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hne : t ≠ sStar := Finset.ne_of_mem_erase ht
      simp [PiLp.sub_apply, EuclideanSpace.single, hne]
    rw [hfirst, hrest]
  have htete : ∀ t ∈ rem, z t + Srem ≤ 1 := fun t _ ↦ by linarith [hmax t]
  have hcard_rem : (rem.card : ℝ) = (Fintype.card S : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ sStar), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have htutu : Srem ≤ 1 - 1 / (Fintype.card S : ℝ) := by
    have hsum_le : ∑ t ∈ rem, (z t + Srem) ≤ ∑ _t ∈ rem, (1 : ℝ) :=
      Finset.sum_le_sum fun t ht ↦ htete t ht
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcard_rem] at hsum_le
    have hsum_rem : ∑ t ∈ rem, z t = Srem := rfl
    have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hmul : (Fintype.card S : ℝ) * Srem ≤ (Fintype.card S : ℝ) - 1 := by linarith
    calc Srem ≤ ((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ) :=
          (le_div_iff₀ hcard_pos).2 (by linarith)
      _ = 1 - 1 / (Fintype.card S : ℝ) := by field_simp [hcard_pos.ne']
  have htutu2 : ∑ t ∈ rem, z t ^ 2 + Srem ^ 2 ≤ Srem := by
    have hsum_mul : ∑ t ∈ rem, z t * (z t + Srem) ≤ ∑ t ∈ rem, z t * 1 :=
      Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (htete t ht) (hz.1 t)
    have hrewrite :
        ∑ t ∈ rem, z t * (z t + Srem) = ∑ t ∈ rem, z t ^ 2 + Srem ^ 2 := by
      simp_rw [mul_add, ← sq, Finset.sum_add_distrib, ← Finset.sum_mul]
      change ∑ x ∈ rem, z x ^ 2 + Srem * Srem = ∑ x ∈ rem, z x ^ 2 + Srem ^ 2
      rw [sq]
    simpa only [hrewrite, mul_one] using hsum_mul
  linarith

/-- Product-simplex rounding distance bound: for `x ∈ crfSimplex V S` and nearest rounding `y` of
`x`, `‖x - y‖ ^ 2 ≤ |V| * (1 - 1 / |S|)`. -/
theorem norm_sub_sq_le_card_mul_one_sub_inv_card [Fintype V] [Fintype S] [DecidableEq S]
    [Nonempty S] {x y : EuclideanSpace ℝ (V × S)} (hx : x ∈ crfSimplex V S)
    (hy : IsNearestRoundCRF x y) :
    ‖x - y‖ ^ 2 ≤ (Fintype.card V : ℝ) * (1 - 1 / (Fintype.card S : ℝ)) := by
  rw [norm_sq_eq_sum_nodeSlice]
  calc ∑ i : V, ‖nodeSlice (x - y) i‖ ^ 2
      = ∑ i : V, ‖nodeSlice x i - nodeSlice y i‖ ^ 2 := by simp_rw [nodeSlice_sub]
    _ ≤ ∑ _i : V, (1 - 1 / (Fintype.card S : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ norm_sub_sq_le_one_sub_inv_card (hx i) (hy.nodeSlice i)
    _ = (Fintype.card V : ℝ) * (1 - 1 / (Fintype.card S : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Squared norm bound `‖x + y‖ ^ 2 ≤ 4 * |V|` for any `x, y ∈ crfSimplex V S`. -/
theorem norm_add_sq_le_four_mul_card_of_mem_crfSimplex [Fintype V] [Fintype S]
    {x y : EuclideanSpace ℝ (V × S)} (hx : x ∈ crfSimplex V S) (hy : y ∈ crfSimplex V S) :
    ‖x + y‖ ^ 2 ≤ 4 * (Fintype.card V : ℝ) := by
  rw [norm_sq_eq_sum_nodeSlice]
  have hslice (i : V) : ‖nodeSlice (x + y) i‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hnn : ∀ s : S, 0 ≤ nodeSlice (x + y) i s := fun s ↦ by
      rw [nodeSlice_add, PiLp.add_apply]
      exact add_nonneg ((hx i).1 s) ((hy i).1 s)
    have hsum : ∑ s : S, nodeSlice (x + y) i s = 2 := by
      simp_rw [nodeSlice_add, PiLp.add_apply, Finset.sum_add_distrib, (hx i).2, (hy i).2]
      norm_num
    have hsq : ∑ s : S, (nodeSlice (x + y) i s) ^ 2 ≤ (∑ s : S, nodeSlice (x + y) i s) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun s _ ↦ hnn s
    rw [hsum] at hsq
    norm_num at hsq ⊢
    exact hsq
  calc ∑ i : V, ‖nodeSlice (x + y) i‖ ^ 2 ≤ ∑ _i : V, (4 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hslice i
    _ = 4 * (Fintype.card V : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Nearest-rounding variation constant
`C = √(|V| * (1 - 1 / |S|)) * (‖u‖ + √|V| * ‖Matrix.toEuclideanCLM P‖)`. -/
@[expose]
def nearestRoundingConst (V S : Type*) [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
    (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) : ℝ :=
  Real.sqrt ((Fintype.card V : ℝ) * (1 - 1 / (Fintype.card S : ℝ))) *
    (‖u‖ + Real.sqrt (Fintype.card V : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖)

/-- Definitional unfolding of `nearestRoundingConst`. -/
theorem nearestRoundingConst_def [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
    (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) :
    nearestRoundingConst V S P u =
      Real.sqrt ((Fintype.card V : ℝ) * (1 - 1 / (Fintype.card S : ℝ))) *
        (‖u‖ + Real.sqrt (Fintype.card V : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖) := rfl

private lemma adjoint_toEuclideanCLM_self [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
    {P : Matrix (V × S) (V × S) ℝ} (hP : P.IsSymm) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) P).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) P := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hP.eq]

/-- Energy variation bound for nearest rounding: for symmetric `P`, `x ∈ crfSimplex V S`, and
nearest rounding `y` of `x`, `|E(x) - E(y)| ≤ nearestRoundingConst V S P u`. -/
theorem abs_continuousEnergy_sub_le_of_isNearestRoundCRF [Fintype V] [Fintype S]
    [DecidableEq V] [DecidableEq S] [Nonempty S]
    {P : Matrix (V × S) (V × S) ℝ} (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S))
    {x y : EuclideanSpace ℝ (V × S)} (hx : x ∈ crfSimplex V S) (hy : IsNearestRoundCRF x y) :
    |continuousEnergy P u x - continuousEnergy P u y| ≤ nearestRoundingConst V S P u := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) P
  have hadj : ⟪x, T y⟫ = ⟪y, T x⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_toEuclideanCLM_self hP, real_inner_comm]
  have hid : continuousEnergy P u x - continuousEnergy P u y =
      ⟪u, x - y⟫ + (1 / 2 : ℝ) * ⟪x - y, T (x + y)⟫ := by
    rw [continuousEnergy_def, continuousEnergy_def, inner_sub_right, inner_sub_left,
      map_add, inner_add_right, inner_add_right, hadj]
    ring
  have h1 : |⟪u, x - y⟫| ≤ ‖u‖ * ‖x - y‖ := abs_real_inner_le_norm u (x - y)
  have h2 : |⟪x - y, T (x + y)⟫| ≤ ‖x - y‖ * (‖T‖ * ‖x + y‖) :=
    (abs_real_inner_le_norm (x - y) (T (x + y))).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm (x + y)) (norm_nonneg _))
  have hxy_sub : ‖x - y‖ ≤ Real.sqrt ((Fintype.card V : ℝ) * (1 - 1 / (Fintype.card S : ℝ))) :=
    Real.le_sqrt_of_sq_le (norm_sub_sq_le_card_mul_one_sub_inv_card hx hy)
  have hxy_add : ‖x + y‖ ≤ 2 * Real.sqrt (Fintype.card V : ℝ) := by
    have h4 : ‖x + y‖ ≤ Real.sqrt (4 * (Fintype.card V : ℝ)) :=
      Real.le_sqrt_of_sq_le (norm_add_sq_le_four_mul_card_of_mem_crfSimplex hx
        hy.mem_discreteSimplex.1)
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rwa [Real.sqrt_mul zero_le_four, hsqrt4] at h4
  calc |continuousEnergy P u x - continuousEnergy P u y|
      = |⟪u, x - y⟫ + (1 / 2 : ℝ) * ⟪x - y, T (x + y)⟫| := by rw [hid]
    _ ≤ |⟪u, x - y⟫| + |(1 / 2 : ℝ) * ⟪x - y, T (x + y)⟫| := abs_add_le _ _
    _ = |⟪u, x - y⟫| + (1 / 2 : ℝ) * |⟪x - y, T (x + y)⟫| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ ‖u‖ * ‖x - y‖ + (1 / 2 : ℝ) * (‖x - y‖ * (‖T‖ * ‖x + y‖)) := by linarith
    _ ≤ ‖u‖ * Real.sqrt ((Fintype.card V : ℝ) * (1 - 1 / (Fintype.card S : ℝ))) +
          (1 / 2 : ℝ) * (Real.sqrt ((Fintype.card V : ℝ) * (1 - 1 / (Fintype.card S : ℝ))) *
            (‖T‖ * (2 * Real.sqrt (Fintype.card V : ℝ)))) := by
        have hmul1 : ‖u‖ * ‖x - y‖ ≤
            ‖u‖ * Real.sqrt ((Fintype.card V : ℝ) * (1 - 1 / (Fintype.card S : ℝ))) :=
          mul_le_mul_of_nonneg_left hxy_sub (norm_nonneg _)
        have hmul2 : ‖x - y‖ * (‖T‖ * ‖x + y‖) ≤
            Real.sqrt ((Fintype.card V : ℝ) * (1 - 1 / (Fintype.card S : ℝ))) *
              (‖T‖ * (2 * Real.sqrt (Fintype.card V : ℝ))) :=
          mul_le_mul hxy_sub (mul_le_mul_of_nonneg_left hxy_add (norm_nonneg _))
            (by positivity) (Real.sqrt_nonneg _)
        linarith
    _ = nearestRoundingConst V S P u := by
        rw [nearestRoundingConst_def]
        dsimp only [T]
        ring

end NearestRounding

/-! ### 2. Block coordinate descent (BCD) rounding -/

section BCDRounding

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Single-node BCD rounding step: keeps all slices `j ≠ i` fixed and updates `nodeSlice x i` to a
discrete vertex minimizing `z ↦ ⟪nodeSlice (energyGrad P u x) i, z⟫` over `stdSimplex S`. -/
@[expose]
def bcdNodeStep [Nonempty S] (P : Matrix (V × S) (V × S) ℝ) (u x : EuclideanSpace ℝ (V × S))
    (i : V) : EuclideanSpace ℝ (V × S) :=
  WithLp.toLp 2 (fun p ↦ if p.1 = i then simplexLMO (nodeSlice (energyGrad P u x) i) p.2 else x p)

/-- Definitional unfolding of `bcdNodeStep`. -/
theorem bcdNodeStep_def [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u x : EuclideanSpace ℝ (V × S)) (i : V) :
    bcdNodeStep P u x i =
      WithLp.toLp 2 (fun p ↦
        if p.1 = i then simplexLMO (nodeSlice (energyGrad P u x) i) p.2 else x p) := rfl

/-- Updated slice at node `i` after `bcdNodeStep P u x i`. -/
@[simp]
theorem nodeSlice_bcdNodeStep_self [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u x : EuclideanSpace ℝ (V × S)) (i : V) :
    nodeSlice (bcdNodeStep P u x i) i = simplexLMO (nodeSlice (energyGrad P u x) i) := by
  ext s
  simp [bcdNodeStep_def]

/-- Unchanged slices at nodes `j ≠ i` after `bcdNodeStep P u x i`. -/
@[simp]
theorem nodeSlice_bcdNodeStep_of_ne [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u x : EuclideanSpace ℝ (V × S)) {i j : V} (hij : j ≠ i) :
    nodeSlice (bcdNodeStep P u x i) j = nodeSlice x j := by
  ext s
  simp [bcdNodeStep_def, hij]

/-- `bcdNodeStep` preserves membership in `crfSimplex V S`. -/
theorem bcdNodeStep_mem_crfSimplex [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {x : EuclideanSpace ℝ (V × S)} (hx : x ∈ crfSimplex V S)
    (i : V) : bcdNodeStep P u x i ∈ crfSimplex V S := by
  intro j
  by_cases hj : j = i
  · subst hj
    rw [nodeSlice_bcdNodeStep_self]
    exact simplexLMO_mem_stdSimplex _
  · rw [nodeSlice_bcdNodeStep_of_ne P u x hj]
    exact hx j

/-- Exact single-node energy difference along `bcdNodeStep` when `P` is symmetric with zero
diagonal blocks `P (i, s) (i, t) = 0`. -/
theorem continuousEnergy_bcdNodeStep_sub [Nonempty S] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (hP_diag : ∀ i s t, P (i, s) (i, t) = 0)
    (u x : EuclideanSpace ℝ (V × S)) (i : V) :
    continuousEnergy P u (bcdNodeStep P u x i) - continuousEnergy P u x =
      ⟪nodeSlice (energyGrad P u x) i,
        nodeSlice (bcdNodeStep P u x i) i - nodeSlice x i⟫ := by
  let x' := bcdNodeStep P u x i
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) P
  have hadj : ⟪x', T x⟫ = ⟪x, T x'⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_toEuclideanCLM_self hP, real_inner_comm]
  have hdiff : continuousEnergy P u x' - continuousEnergy P u x =
      ⟪u, x' - x⟫ + (1 / 2 : ℝ) * ⟪x' - x, T (x' + x)⟫ := by
    rw [continuousEnergy_def, continuousEnergy_def, inner_sub_right, inner_sub_left,
      map_add, inner_add_right, inner_add_right, hadj]
    ring
  have hlin : ⟪u, x' - x⟫ = ⟪nodeSlice u i, nodeSlice x' i - nodeSlice x i⟫ := by
    rw [inner_eq_sum_nodeSlice, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, ⟪nodeSlice u j, nodeSlice (x' - x) j⟫ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [nodeSlice_sub, nodeSlice_bcdNodeStep_of_ne P u x (Finset.ne_of_mem_erase hj),
        sub_self, inner_zero_right]
    rw [hrest, add_zero, nodeSlice_sub]
  have hquad : (1 / 2 : ℝ) * ⟪x' - x, T (x' + x)⟫ =
      ⟪nodeSlice (T x) i, nodeSlice x' i - nodeSlice x i⟫ := by
    have hT_coord : ∀ p : V × S, T (x' + x) p = ∑ q : V × S, P p q * (x' q + x q) := fun p ↦ by
      have h := congrFun (Matrix.ofLp_toEuclideanCLM P (x' + x)) p
      change T (x' + x) p = _
      rw [h, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [PiLp.add_apply]
    have hTx_coord : ∀ p : V × S, T x p = ∑ q : V × S, P p q * x q := fun p ↦
      congrFun (Matrix.ofLp_toEuclideanCLM P x) p
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hT_coord, Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hzero_j : ∑ j ∈ Finset.univ.erase i, ∑ s : S,
        (∑ k : V, ∑ t : S, P (j, s) (k, t) * (x' (k, t) + x (k, t))) * (x' (j, s) - x (j, s)) =
        0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      have hne := Finset.ne_of_mem_erase hj
      have hsame : x' (j, s) = x (j, s) := by
        simpa [nodeSlice_apply] using congrFun (congrArg WithLp.ofLp
          (nodeSlice_bcdNodeStep_of_ne P u x hne)) s
      simp [hsame]
    rw [hzero_j, add_zero, Finset.mul_sum]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, nodeSlice_apply, hTx_coord,
      Fintype.sum_prod_type]
    have hsplit : (∑ k : V, ∑ t : S, P (i, s) (k, t) * (x' (k, t) + x (k, t))) =
        2 * ∑ k : V, ∑ t : S, P (i, s) (k, t) * x (k, t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = i
      · subst hk; simp [hP_diag]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hsame : x' (k, t) = x (k, t) := by
          simpa [nodeSlice_apply] using congrFun (congrArg WithLp.ofLp
            (nodeSlice_bcdNodeStep_of_ne P u x hk)) t
        rw [hsame]; ring
    rw [hsplit]
    ring
  rw [hdiff, hlin, hquad, ← inner_add_left]
  congr 1
  ext s
  simp [energyGrad_def, T, add_comm]

/-- `bcdNodeStep` never increases `continuousEnergy P u` when `x ∈ crfSimplex V S`, `P` is
symmetric, and `P` has zero diagonal blocks. -/
theorem continuousEnergy_bcdNodeStep_le [Nonempty S] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (hP_diag : ∀ i s t, P (i, s) (i, t) = 0)
    (u : EuclideanSpace ℝ (V × S)) {x : EuclideanSpace ℝ (V × S)} (hx : x ∈ crfSimplex V S)
    (i : V) : continuousEnergy P u (bcdNodeStep P u x i) ≤ continuousEnergy P u x := by
  have hdiff := continuousEnergy_bcdNodeStep_sub hP hP_diag u x i
  have hmin := isMinOn_iff.1
    (isMinOn_inner_stdSimplex_simplexLMO (nodeSlice (energyGrad P u x) i))
    (nodeSlice x i) (hx i)
  rw [← nodeSlice_bcdNodeStep_self P u x i] at hmin
  rw [inner_sub_right] at hdiff
  linarith

/-- Full sequential BCD rounding sweep over all nodes `Finset.univ.toList`. -/
@[expose]
def bcdRoundCRF [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u x : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  Finset.univ.toList.foldl (bcdNodeStep P u) x

/-- Definitional unfolding of `bcdRoundCRF`. -/
theorem bcdRoundCRF_def [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u x : EuclideanSpace ℝ (V × S)) :
    bcdRoundCRF P u x = Finset.univ.toList.foldl (bcdNodeStep P u) x := rfl

private lemma foldl_bcdNodeStep_mem_crfSimplex [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) (l : List V) {x : EuclideanSpace ℝ (V × S)}
    (hx : x ∈ crfSimplex V S) :
    l.foldl (bcdNodeStep P u) x ∈ crfSimplex V S := by
  induction l generalizing x with
  | nil => exact hx
  | cons i l ih => exact ih (bcdNodeStep_mem_crfSimplex P u hx i)

private lemma continuousEnergy_foldl_bcdNodeStep_le [Nonempty S]
    {P : Matrix (V × S) (V × S) ℝ} (hP : P.IsSymm) (hP_diag : ∀ i s t, P (i, s) (i, t) = 0)
    (u : EuclideanSpace ℝ (V × S)) (l : List V) {x : EuclideanSpace ℝ (V × S)}
    (hx : x ∈ crfSimplex V S) :
    continuousEnergy P u (l.foldl (bcdNodeStep P u) x) ≤ continuousEnergy P u x := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons i l ih =>
    exact (ih (bcdNodeStep_mem_crfSimplex P u hx i)).trans
      (continuousEnergy_bcdNodeStep_le hP hP_diag u hx i)

private lemma foldl_bcdNodeStep_nodeSlice_bin [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) (l : List V) (x : EuclideanSpace ℝ (V × S)) :
    ∀ i ∈ l, ∀ s : S,
      l.foldl (bcdNodeStep P u) x (i, s) = 0 ∨ l.foldl (bcdNodeStep P u) x (i, s) = 1 := by
  induction l generalizing x with
  | nil => intro i hi; simp at hi
  | cons j l ih =>
    intro i hi s
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hi with rfl | hil
    · by_cases hin : i ∈ l
      · exact ih (bcdNodeStep P u x i) i hin s
      · clear ih
        have hstep : bcdNodeStep P u x i (i, s) = 0 ∨ bcdNodeStep P u x i (i, s) = 1 := by
          change nodeSlice (bcdNodeStep P u x i) i s = 0 ∨
            nodeSlice (bcdNodeStep P u x i) i s = 1
          rw [nodeSlice_bcdNodeStep_self, simplexLMO_apply]
          split_ifs <;> simp
        have hpres : ∀ (l' : List V) (z : EuclideanSpace ℝ (V × S)), i ∉ l' →
            l'.foldl (bcdNodeStep P u) z (i, s) = z (i, s) := fun l' ↦ by
          induction l' with
          | nil => intro _ _; rfl
          | cons k l'' ihl' =>
            intro z hni
            have hki : i ≠ k := fun heq ↦ hni (heq ▸ List.mem_cons_self ..)
            have hni' : i ∉ l'' := fun hm ↦ hni (List.mem_cons_of_mem k hm)
            rw [List.foldl_cons, ihl' _ hni']
            simpa [nodeSlice_apply] using
              congrFun (congrArg WithLp.ofLp (nodeSlice_bcdNodeStep_of_ne P u z hki)) s
        rw [hpres l (bcdNodeStep P u x i) hin]
        exact hstep
    · exact ih (bcdNodeStep P u x j) i hil s

/-- `bcdRoundCRF P u x` is binary and lies in `discreteSimplex V S` for any `x ∈ crfSimplex V S`. -/
theorem bcdRoundCRF_mem_discreteSimplex [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {x : EuclideanSpace ℝ (V × S)} (hx : x ∈ crfSimplex V S) :
    bcdRoundCRF P u x ∈ discreteSimplex V S := by
  refine ⟨foldl_bcdNodeStep_mem_crfSimplex P u _ hx, fun ⟨i, s⟩ ↦ ?_⟩
  exact foldl_bcdNodeStep_nodeSlice_bin P u Finset.univ.toList x i
    (Finset.mem_toList.2 (Finset.mem_univ i)) s

/-- BCD rounding does not increase `continuousEnergy P u` when `P` is symmetric with zero diagonal
blocks. -/
theorem continuousEnergy_bcdRoundCRF_le [Nonempty S] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (hP_diag : ∀ i s t, P (i, s) (i, t) = 0)
    (u : EuclideanSpace ℝ (V × S)) {x : EuclideanSpace ℝ (V × S)} (hx : x ∈ crfSimplex V S) :
    continuousEnergy P u (bcdRoundCRF P u x) ≤ continuousEnergy P u x :=
  continuousEnergy_foldl_bcdNodeStep_le hP hP_diag u _ hx

/-- Predicate for a discrete rounded vector `y ∈ discreteSimplex V S` obtained from `x` with
non-increasing energy `E(y) ≤ E(x)`. -/
@[expose]
def IsBCDRoundCRF (P : Matrix (V × S) (V × S) ℝ)
    (u x y : EuclideanSpace ℝ (V × S)) : Prop :=
  y ∈ discreteSimplex V S ∧ continuousEnergy P u y ≤ continuousEnergy P u x

/-- Definitional unfolding of `IsBCDRoundCRF`. -/
theorem isBCDRoundCRF_def (P : Matrix (V × S) (V × S) ℝ) (u x y : EuclideanSpace ℝ (V × S)) :
    IsBCDRoundCRF P u x y =
      (y ∈ discreteSimplex V S ∧ continuousEnergy P u y ≤ continuousEnergy P u x) := rfl

/-- Characterization of `IsBCDRoundCRF`. -/
@[simp, grind =]
theorem isBCDRoundCRF_iff {P : Matrix (V × S) (V × S) ℝ}
    {u x y : EuclideanSpace ℝ (V × S)} :
    IsBCDRoundCRF P u x y ↔
      y ∈ discreteSimplex V S ∧ continuousEnergy P u y ≤ continuousEnergy P u x := Iff.rfl

/-- Canonical `bcdRoundCRF` satisfies `IsBCDRoundCRF` whenever `x ∈ crfSimplex V S`, `P` is
symmetric, and `P` has zero diagonal blocks. -/
theorem isBCDRoundCRF_bcdRoundCRF [Nonempty S] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (hP_diag : ∀ i s t, P (i, s) (i, t) = 0)
    (u : EuclideanSpace ℝ (V × S)) {x : EuclideanSpace ℝ (V × S)} (hx : x ∈ crfSimplex V S) :
    IsBCDRoundCRF P u x (bcdRoundCRF P u x) :=
  ⟨bcdRoundCRF_mem_discreteSimplex P u hx, continuousEnergy_bcdRoundCRF_le hP hP_diag u hx⟩

end BCDRounding

/-! ### 3. Theorem 2: Additive energy tightness bounds and corollaries -/

section TightnessTheorem

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

private lemma continuous_continuousEnergy (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) :
    Continuous (continuousEnergy P u) := by
  have heq : continuousEnergy P u =
      fun y ↦ (1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) P y⟫ + ⟪u, y⟫ := rfl
  rw [heq]
  refine Continuous.add (continuous_const.mul ?_) ?_
  · exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) P).continuous
  · exact (innerSL ℝ u).continuous

/-- Existence of a global minimum of `E + r` on `crfSimplex V S` when `r` is continuous on
`crfSimplex V S`. -/
theorem exists_isMinOn_continuousEnergy_add [Nonempty (V → S)]
    (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S))
    {r : EuclideanSpace ℝ (V × S) → ℝ} (hr : ContinuousOn r (crfSimplex V S)) :
    ∃ x ∈ crfSimplex V S, IsMinOn (fun y ↦ continuousEnergy P u y + r y) (crfSimplex V S) x :=
  isCompact_crfSimplex.exists_isMinOn crfSimplex_nonempty
    ((continuous_continuousEnergy P u).continuousOn.add hr)

/-- Existence of a global discrete minimum of `continuousEnergy P u` on `discreteSimplex V S`. -/
theorem exists_isMinOn_continuousEnergy_discreteSimplex [Nonempty (V → S)]
    (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) :
    ∃ xStar ∈ discreteSimplex V S, IsMinOn (continuousEnergy P u) (discreteSimplex V S) xStar := by
  have hne : (discreteSimplex V S).Nonempty :=
    ⟨oneHotAssign (Classical.arbitrary (V → S)), oneHotAssign_mem_discreteSimplex _⟩
  have hfin : (discreteSimplex V S).Finite := by
    refine (Set.finite_range (oneHotAssign (V := V) (S := S))).subset ?_
    intro x hx
    obtain ⟨σ, rfl⟩ := mem_discreteSimplex_iff_exists_oneHotAssign.1 hx
    exact ⟨σ, rfl⟩
  exact hfin.isCompact.exists_isMinOn hne (continuous_continuousEnergy P u).continuousOn

/-- Additive energy tightness bound under BCD rounding: for a global minimum `xr` of `E + r` on
`crfSimplex V S`, any BCD-rounded discrete vector `xBar` from `xr`, and any discrete minimum
`xStar`, `E(xStar) ≤ E(xBar) ≤ E(xStar) + M - m` whenever `m ≤ r ≤ M` on `crfSimplex V S`. -/
theorem continuousEnergy_bcd_le_add_gap (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {r : EuclideanSpace ℝ (V × S) → ℝ} {m M : ℝ}
    (hr : ∀ x ∈ crfSimplex V S, m ≤ r x ∧ r x ≤ M)
    {xr xBar xStar : EuclideanSpace ℝ (V × S)} (hxr_mem : xr ∈ crfSimplex V S)
    (hxr_min : IsMinOn (fun x ↦ continuousEnergy P u x + r x) (crfSimplex V S) xr)
    (hxBar : IsBCDRoundCRF P u xr xBar) (hxStar_mem : xStar ∈ discreteSimplex V S)
    (hxStar_min : IsMinOn (continuousEnergy P u) (discreteSimplex V S) xStar) :
    continuousEnergy P u xStar ≤ continuousEnergy P u xBar ∧
      continuousEnergy P u xBar ≤ continuousEnergy P u xStar + M - m := by
  have hlow : continuousEnergy P u xStar ≤ continuousEnergy P u xBar :=
    hxStar_min hxBar.1
  have hEr : continuousEnergy P u xr + r xr ≤ continuousEnergy P u xStar + r xStar :=
    hxr_min hxStar_mem.1
  have hup : continuousEnergy P u xBar ≤ continuousEnergy P u xStar + M - m := by
    linarith [hxBar.2, (hr xr hxr_mem).1, (hr xStar hxStar_mem.1).2]
  exact ⟨hlow, hup⟩

/-- Additive energy tightness bound under nearest rounding: for symmetric `P`, a global minimum `xr`
of `E + r` on `crfSimplex V S`, any nearest rounding `xBar` of `xr`, and any discrete minimum
`xStar`, `E(xStar) ≤ E(xBar) ≤ E(xStar) + M - m + nearestRoundingConst V S P u` whenever
`m ≤ r ≤ M` on `crfSimplex V S`. -/
theorem continuousEnergy_nearest_le_add_gap_add_const [Nonempty S]
    {P : Matrix (V × S) (V × S) ℝ} (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S))
    {r : EuclideanSpace ℝ (V × S) → ℝ} {m M : ℝ}
    (hr : ∀ x ∈ crfSimplex V S, m ≤ r x ∧ r x ≤ M)
    {xr xBar xStar : EuclideanSpace ℝ (V × S)} (hxr_mem : xr ∈ crfSimplex V S)
    (hxr_min : IsMinOn (fun x ↦ continuousEnergy P u x + r x) (crfSimplex V S) xr)
    (hxBar : IsNearestRoundCRF xr xBar) (hxStar_mem : xStar ∈ discreteSimplex V S)
    (hxStar_min : IsMinOn (continuousEnergy P u) (discreteSimplex V S) xStar) :
    continuousEnergy P u xStar ≤ continuousEnergy P u xBar ∧
      continuousEnergy P u xBar ≤
        continuousEnergy P u xStar + M - m + nearestRoundingConst V S P u := by
  have hlow : continuousEnergy P u xStar ≤ continuousEnergy P u xBar :=
    hxStar_min hxBar.mem_discreteSimplex
  have hvar := abs_continuousEnergy_sub_le_of_isNearestRoundCRF hP u hxr_mem hxBar
  have hEx : continuousEnergy P u xBar - continuousEnergy P u xr ≤ nearestRoundingConst V S P u :=
    (le_abs_self _).trans (abs_sub_comm (continuousEnergy P u xr) _ ▸ hvar)
  have hEr : continuousEnergy P u xr + r xr ≤ continuousEnergy P u xStar + r xStar :=
    hxr_min hxStar_mem.1
  have hup : continuousEnergy P u xBar ≤
      continuousEnergy P u xStar + M - m + nearestRoundingConst V S P u := by
    linarith [(hr xr hxr_mem).1, (hr xStar hxStar_mem.1).2]
  exact ⟨hlow, hup⟩

/-- Zero-regularizer tightness (`r = 0`): continuous relaxation with BCD rounding is exact
(`E(xBar) = E(xStar)`). -/
theorem continuousEnergy_bcd_eq_of_zero_reg (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {xr xBar xStar : EuclideanSpace ℝ (V × S)}
    (hxr_mem : xr ∈ crfSimplex V S)
    (hxr_min : IsMinOn (continuousEnergy P u) (crfSimplex V S) xr)
    (hxBar : IsBCDRoundCRF P u xr xBar) (hxStar_mem : xStar ∈ discreteSimplex V S)
    (hxStar_min : IsMinOn (continuousEnergy P u) (discreteSimplex V S) xStar) :
    continuousEnergy P u xBar = continuousEnergy P u xStar := by
  have h := continuousEnergy_bcd_le_add_gap P u (r := 0) (m := 0) (M := 0)
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hxr_mem
    (by simpa using hxr_min) hxBar hxStar_mem hxStar_min
  linarith

omit [DecidableEq V] [DecidableEq S] in
/-- Range bounds for the Ravikumar–Lafferty QP regularizer
`r(x) = -⟪c, x⟫ + ∑ p, c p * x p ^ 2` with `0 ≤ c p`: `-(1/4) ∑ c p ≤ r(x) ≤ 0` on
`crfSimplex V S`. -/
theorem ravikumarLafferty_reg_bounds {c : EuclideanSpace ℝ (V × S)} (hc : ∀ p, 0 ≤ c p)
    {x : EuclideanSpace ℝ (V × S)} (hx : x ∈ crfSimplex V S) :
    -(1 / 4 : ℝ) * ∑ p : V × S, c p ≤ -⟪c, x⟫ + ∑ p : V × S, c p * x p ^ 2 ∧
      -⟪c, x⟫ + ∑ p : V × S, c p * x p ^ 2 ≤ 0 := by
  have hid : -⟪c, x⟫ + ∑ p : V × S, c p * x p ^ 2 = ∑ p : V × S, c p * (x p ^ 2 - x p) := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hid]
  have hcoord : ∀ p : V × S, 0 ≤ x p ∧ x p ≤ 1 := fun ⟨i, s⟩ ↦ by
    have h0 := (hx i).1 s
    have h1 : nodeSlice x i s ≤ ∑ t : S, nodeSlice x i t :=
      Finset.single_le_sum (fun t _ ↦ (hx i).1 t) (Finset.mem_univ s)
    rw [(hx i).2] at h1
    exact ⟨h0, h1⟩
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hq : -(1 / 4 : ℝ) ≤ x p ^ 2 - x p := by nlinarith [sq_nonneg (x p - 1 / 2)]
    have hmul := mul_le_mul_of_nonneg_left hq (hc p)
    linarith
  · refine Finset.sum_nonpos fun p _ ↦ ?_
    have ⟨h0, h1⟩ := hcoord p
    exact mul_nonpos_of_nonneg_of_nonpos (hc p) (by nlinarith)

/-- Ravikumar–Lafferty convex QP tightness bound: BCD rounding of a global minimizer with
`r(x) = -⟪c, x⟫ + ∑ c_p x_p^2` (`c ≥ 0`) achieves `E(xBar) ≤ E(xStar) + (1 / 4) * ∑ c_p`. -/
theorem continuousEnergy_bcd_le_ravikumarLafferty (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {c : EuclideanSpace ℝ (V × S)} (hc : ∀ p, 0 ≤ c p)
    {xr xBar xStar : EuclideanSpace ℝ (V × S)} (hxr_mem : xr ∈ crfSimplex V S)
    (hxr_min : IsMinOn (fun x ↦ continuousEnergy P u x + (-⟪c, x⟫ + ∑ p : V × S, c p * x p ^ 2))
      (crfSimplex V S) xr)
    (hxBar : IsBCDRoundCRF P u xr xBar) (hxStar_mem : xStar ∈ discreteSimplex V S)
    (hxStar_min : IsMinOn (continuousEnergy P u) (discreteSimplex V S) xStar) :
    continuousEnergy P u xBar ≤ continuousEnergy P u xStar + (1 / 4 : ℝ) * ∑ p : V × S, c p := by
  have h := continuousEnergy_bcd_le_add_gap P u
    (r := fun x ↦ -⟪c, x⟫ + ∑ p : V × S, c p * x p ^ 2)
    (m := -(1 / 4 : ℝ) * ∑ p : V × S, c p) (M := 0)
    (fun x hx ↦ ravikumarLafferty_reg_bounds hc hx) hxr_mem hxr_min hxBar hxStar_mem hxStar_min
  linarith

omit [DecidableEq V] [DecidableEq S] in
/-- Range bounds for the `ℓ₂` regularizer `(λ / 2) * ‖x‖ ^ 2` on `crfSimplex V S` (`0 ≤ λ`,
`[Nonempty S]`): `(λ * n / (2 * d)) ≤ (λ / 2) * ‖x‖ ^ 2 ≤ λ * n / 2`. -/
theorem l2_reg_bounds [Nonempty S] {lam : ℝ} (hlam : 0 ≤ lam) {x : EuclideanSpace ℝ (V × S)}
    (hx : x ∈ crfSimplex V S) :
    lam * (Fintype.card V : ℝ) / (2 * (Fintype.card S : ℝ)) ≤ (lam / 2) * ‖x‖ ^ 2 ∧
      (lam / 2) * ‖x‖ ^ 2 ≤ lam * (Fintype.card V : ℝ) / 2 := by
  have hd_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hlow_slice : ∀ i : V, 1 / (Fintype.card S : ℝ) ≤ ‖nodeSlice x i‖ ^ 2 := fun i ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcs : (∑ s : S, nodeSlice x i s) ^ 2 ≤
        (Fintype.card S : ℝ) * ∑ s : S, nodeSlice x i s ^ 2 := by
      have hnn : 0 ≤ ∑ s : S, ∑ t : S, (nodeSlice x i s - nodeSlice x i t) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hid : ∑ s : S, ∑ t : S, (nodeSlice x i s - nodeSlice x i t) ^ 2 =
          2 * ((Fintype.card S : ℝ) * ∑ s : S, nodeSlice x i s ^ 2 -
            (∑ s : S, nodeSlice x i s) ^ 2) := by
        have hinner : ∀ s : S, ∑ t : S, (nodeSlice x i s - nodeSlice x i t) ^ 2 =
            (Fintype.card S : ℝ) * nodeSlice x i s ^ 2 -
              2 * nodeSlice x i s * ∑ t : S, nodeSlice x i t +
              ∑ t : S, nodeSlice x i t ^ 2 := fun s ↦ by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          have hm : ∑ t : S, 2 * nodeSlice x i s * nodeSlice x i t =
              2 * nodeSlice x i s * ∑ t : S, nodeSlice x i t := by
            rw [← Finset.mul_sum]
          rw [hm]
        simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have h1 : ∑ s : S, (Fintype.card S : ℝ) * nodeSlice x i s ^ 2 =
            (Fintype.card S : ℝ) * ∑ s : S, nodeSlice x i s ^ 2 := by rw [← Finset.mul_sum]
        have h2 : ∑ s : S, 2 * nodeSlice x i s * ∑ t : S, nodeSlice x i t =
            2 * (∑ s : S, nodeSlice x i s) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, sq]
        rw [h1, h2]
        ring
      linarith
    rw [(hx i).2, one_pow] at hcs
    exact (div_le_iff₀' hd_pos).2 hcs
  have hlow_norm : (Fintype.card V : ℝ) / (Fintype.card S : ℝ) ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_nodeSlice]
    calc (Fintype.card V : ℝ) / (Fintype.card S : ℝ)
        = ∑ _i : V, 1 / (Fintype.card S : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ i : V, ‖nodeSlice x i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hlow_slice i
  have hup_norm : ‖x‖ ^ 2 ≤ (Fintype.card V : ℝ) := norm_sq_le_card_of_mem_crfSimplex hx
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hlow_norm (div_nonneg hlam zero_le_two)
    linarith [show (lam / 2) * ((Fintype.card V : ℝ) / (Fintype.card S : ℝ)) =
      lam * (Fintype.card V : ℝ) / (2 * (Fintype.card S : ℝ)) by ring]
  · have hmul := mul_le_mul_of_nonneg_left hup_norm (div_nonneg hlam zero_le_two)
    linarith [show (lam / 2) * (Fintype.card V : ℝ) = lam * (Fintype.card V : ℝ) / 2 by ring]

/-- Quadratic `ℓ₂`-regularizer tightness bound: BCD rounding of a global minimizer of
`E(x) + (λ / 2) * ‖x‖ ^ 2` satisfies `E(xBar) ≤ E(xStar) + (λ * |V| / 2) * (1 - 1 / |S|)`. -/
theorem continuousEnergy_bcd_le_l2 [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {lam : ℝ} (hlam : 0 ≤ lam)
    {xr xBar xStar : EuclideanSpace ℝ (V × S)} (hxr_mem : xr ∈ crfSimplex V S)
    (hxr_min : IsMinOn (fun x ↦ continuousEnergy P u x + (lam / 2) * ‖x‖ ^ 2)
      (crfSimplex V S) xr)
    (hxBar : IsBCDRoundCRF P u xr xBar) (hxStar_mem : xStar ∈ discreteSimplex V S)
    (hxStar_min : IsMinOn (continuousEnergy P u) (discreteSimplex V S) xStar) :
    continuousEnergy P u xBar ≤
      continuousEnergy P u xStar +
        (lam * (Fintype.card V : ℝ) / 2) * (1 - 1 / (Fintype.card S : ℝ)) := by
  have h := continuousEnergy_bcd_le_add_gap P u
    (r := fun x ↦ (lam / 2) * ‖x‖ ^ 2)
    (m := lam * (Fintype.card V : ℝ) / (2 * (Fintype.card S : ℝ)))
    (M := lam * (Fintype.card V : ℝ) / 2)
    (fun x hx ↦ l2_reg_bounds hlam hx) hxr_mem hxr_min hxBar hxStar_mem hxStar_min
  have hd_ne : (Fintype.card S : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have hid : lam * (Fintype.card V : ℝ) / 2 -
      lam * (Fintype.card V : ℝ) / (2 * (Fintype.card S : ℝ)) =
      (lam * (Fintype.card V : ℝ) / 2) * (1 - 1 / (Fintype.card S : ℝ)) := by
    field_simp [hd_ne]
  linarith

omit [DecidableEq V] [DecidableEq S] in
/-- Range bounds for the negative-entropy regularizer `r(x) = λ * ∑ p, x p * log (x p)` on
`crfSimplex V S` (`0 ≤ λ`): `-λ * n * log d ≤ r(x) ≤ 0`. -/
theorem entropy_reg_bounds {lam : ℝ} (hlam : 0 ≤ lam) {x : EuclideanSpace ℝ (V × S)}
    (hx : x ∈ crfSimplex V S) :
    -(lam * (Fintype.card V : ℝ) * Real.log (Fintype.card S : ℝ)) ≤
        lam * ∑ p : V × S, x p * Real.log (x p) ∧
      lam * ∑ p : V × S, x p * Real.log (x p) ≤ 0 := by
  have hslice_low (i : V) : -Real.log (Fintype.card S : ℝ) ≤
      ∑ s : S, nodeSlice x i s * Real.log (nodeSlice x i s) := by
    have hsw : (Finset.univ : Finset S).IsSimplexWeightOn (fun s ↦ nodeSlice x i s) :=
      ⟨fun s _ ↦ (hx i).1 s, (hx i).2⟩
    have hsoft := Finset.softmin_le_sum_mul_add_inv_mul_sum_mul_log hsw zero_lt_one (fun _ : S ↦ 0)
    simp only [Finset.softmin_def, Finset.logSumExp_def, mul_zero, neg_zero, Real.exp_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_one, inv_one, one_mul,
      zero_add] at hsoft
    exact hsoft
  have hsum_low : -((Fintype.card V : ℝ) * Real.log (Fintype.card S : ℝ)) ≤
      ∑ p : V × S, x p * Real.log (x p) := by
    rw [Fintype.sum_prod_type]
    calc -((Fintype.card V : ℝ) * Real.log (Fintype.card S : ℝ))
        = ∑ _i : V, -Real.log (Fintype.card S : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : V, ∑ s : S, x (i, s) * Real.log (x (i, s)) :=
          Finset.sum_le_sum fun i _ ↦ hslice_low i
  have hsum_up : ∑ p : V × S, x p * Real.log (x p) ≤ 0 := by
    refine Finset.sum_nonpos fun ⟨i, s⟩ _ ↦ ?_
    have hx0 : 0 ≤ x (i, s) := (hx i).1 s
    have hx1 : x (i, s) ≤ 1 := by
      calc x (i, s) ≤ ∑ t : S, nodeSlice x i t :=
            Finset.single_le_sum (fun t _ ↦ (hx i).1 t) (Finset.mem_univ s)
        _ = 1 := (hx i).2
    exact mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hsum_low hlam
    linarith
  · exact mul_nonpos_of_nonneg_of_nonpos hlam hsum_up

/-- Entropic-regularizer tightness bound: BCD rounding of a global minimizer of
`E(x) + λ * ∑ x_p log x_p` satisfies `E(xBar) ≤ E(xStar) + λ * |V| * log |S|`. -/
theorem continuousEnergy_bcd_le_entropy (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {lam : ℝ} (hlam : 0 ≤ lam)
    {xr xBar xStar : EuclideanSpace ℝ (V × S)} (hxr_mem : xr ∈ crfSimplex V S)
    (hxr_min : IsMinOn (fun x ↦ continuousEnergy P u x + lam * ∑ p : V × S, x p * Real.log (x p))
      (crfSimplex V S) xr)
    (hxBar : IsBCDRoundCRF P u xr xBar) (hxStar_mem : xStar ∈ discreteSimplex V S)
    (hxStar_min : IsMinOn (continuousEnergy P u) (discreteSimplex V S) xStar) :
    continuousEnergy P u xBar ≤
      continuousEnergy P u xStar + lam * (Fintype.card V : ℝ) * Real.log (Fintype.card S : ℝ) := by
  have h := continuousEnergy_bcd_le_add_gap P u
    (r := fun x ↦ lam * ∑ p : V × S, x p * Real.log (x p))
    (m := -(lam * (Fintype.card V : ℝ) * Real.log (Fintype.card S : ℝ))) (M := 0)
    (fun x hx ↦ entropy_reg_bounds hlam hx) hxr_mem hxr_min hxBar hxStar_mem hxStar_min
  linarith

/-- For any `d ≥ 2`, the `ℓ₂` tightness constant `(1 / 2) * (1 - 1 / d)` is strictly smaller than
the entropic constant `Real.log d`. -/
theorem half_one_sub_inv_lt_log_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    (1 / 2 : ℝ) * (1 - 1 / (d : ℝ)) < Real.log (d : ℝ) := by
  have hlt : -(1 / 2 : ℝ) + 1 < Real.exp (-(1 / 2 : ℝ)) := Real.add_one_lt_exp (by norm_num)
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hlt
  have hhalf_log2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := by linarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h2
  have hlog2_le : Real.log 2 ≤ Real.log (d : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hd)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hleft : (1 / 2 : ℝ) * (1 - 1 / (d : ℝ)) < 1 / 2 := by
    nlinarith [one_div_pos.2 hd_pos]
  linarith

/-- Comparison of `ℓ₂` and entropic additive tightness constants for `d ≥ 5` (and in fact all
`d ≥ 2`), `λ > 0`, and `n > 0`: `(λ * n / 2) * (1 - 1 / d) < λ * n * log d`. -/
theorem l2_tightness_gap_lt_entropy_of_five_le {n d : ℕ} (hn : 0 < n) (hd : 5 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) :
    (lam * (n : ℝ) / 2) * (1 - 1 / (d : ℝ)) < lam * (n : ℝ) * Real.log (d : ℝ) := by
  have hc := half_one_sub_inv_lt_log_of_two_le (by omega : 2 ≤ d)
  have hln : 0 < lam * (n : ℝ) := mul_pos hlam (Nat.cast_pos.2 hn)
  calc (lam * (n : ℝ) / 2) * (1 - 1 / (d : ℝ))
      = (lam * (n : ℝ)) * ((1 / 2 : ℝ) * (1 - 1 / (d : ℝ))) := by ring
    _ < (lam * (n : ℝ)) * Real.log (d : ℝ) := mul_lt_mul_of_pos_left hc hln

end TightnessTheorem

end Papers.arxiv_2110_14759

end

end
