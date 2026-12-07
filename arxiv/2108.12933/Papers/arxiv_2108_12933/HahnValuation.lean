module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khodr Shamseddine, "On the analyticity of
   WLUD^\infty functions of one variable and WLUD^\infty functions of several variables in a
   complete non-Archimedean valued field", arXiv:2108.12933 (v2),
   https://arxiv.org/abs/2108.12933. Original paper copyright (c) 2021 Khodr Shamseddine,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.RingTheory.HahnSeries.Closure
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Basic.Real.Embedding
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Hahn Skeleton Group, Archimedean Hahn Valuation, and Canonical Real-Closed Hahn Fields

This module develops the non-Archimedean valuation-theoretic and topological foundations from
Section 1 and Section 3 of Khodr Shamseddine, *"On the analyticity of $\mathrm{WLUD}^\infty$
functions of one variable and $\mathrm{WLUD}^\infty$ functions of several variables in a complete
non-Archimedean valued field"* (`arXiv:2108.12933v2`), proved under standard Lean axioms:

1. **Hahn / skeleton group (`FiniteArchimedeanClass`)**: For any linearly ordered field `𝒩`,
   the set `FiniteArchimedeanClass 𝒩` of Archimedean equivalence classes of nonzero elements forms
   a linearly ordered additive commutative group under `[x] + [y] = [x * y]`, neutral element
   `0 = [1]`, and negation `-[x] = [x⁻¹]`, with `Nontrivial (FiniteArchimedeanClass 𝒩) ↔
   ¬ Archimedean 𝒩`.
2. **Archimedean Hahn valuation `λ` (`Nonarchimedean.hahnVal`)**: When the skeleton group
   `FiniteArchimedeanClass 𝒩` is Archimedean, Hölder's theorem embeds it as an ordered additive
   subgroup of `ℝ` (`Nonarchimedean.skeletonRealEmbedding`), inducing the `EReal`-valued Hahn
   valuation `Nonarchimedean.hahnVal : 𝒩 → EReal` with `hahnVal 0 = ⊤`, `hahnVal (x * y) =
   hahnVal x + hahnVal y`, strong ultrametricity `min (hahnVal x) (hahnVal y) ≤ hahnVal (x + y)`,
   vanishing on nonzero naturals, factorials, and nonzero real scalars, and infinitesimal
   witnesses when `FiniteArchimedeanClass 𝒩` is nontrivial.
3. **Ultrametric distance `Λ`, order-valuation topology coincidence, series, and contraction**:
   The ultrametric `Λ(x, y) = exp(-λ(x - y))` (`Nonarchimedean.ultrametricDist`) satisfies the
   strong triangle inequality and induces the exact order topology on `𝒩`; Cauchy completeness
   yields the `hahnVal → ⊤` series convergence criterion, equivalence of partial-sum convergence
   and unconditional `HasSum`, triangular double-series interchange, and an infinitesimal Banach
   contraction fixed-point theorem on `Fin n → 𝒩` and closed intervals.
4. **Canonical real-closed Hahn field `Lex ℝ⟦ℚ⟧` and Levi-Civita subfield**: Complete, real-closed,
   non-Archimedean ordered `ℝ`-algebra instances on `Lex (HahnSeries ℚ ℝ)` with skeleton group
   isomorphic to `ℚ`, plus the Levi-Civita subfield `HahnSeries.leviCivitaSubfield` of left-finite
   rational Hahn series and its strict containment in `HahnSeries ℚ ℝ`.

## Main declarations

* `FiniteArchimedeanClass.instAddCommGroup`, `FiniteArchimedeanClass.instIsOrderedAddMonoid`,
  `FiniteArchimedeanClass.zero_eq_mk_one`,
  `FiniteArchimedeanClass.mk_eq_mk_iff_exists_nsmul_gt`,
  `FiniteArchimedeanClass.mk_lt_mk_iff_forall_nsmul_lt`,
  `FiniteArchimedeanClass.nontrivial_iff_not_archimedean`
* `Nonarchimedean.algebraMap_real_strictMono`, `Nonarchimedean.skeletonRealEmbedding`,
  `Nonarchimedean.hahnVal`, `Nonarchimedean.exists_pos_hahnVal_gt`,
  `Nonarchimedean.exists_pos_infinitesimal`
* `Nonarchimedean.ultrametricDist`, `Nonarchimedean.ultrametricSpace`,
  `Nonarchimedean.ultrametricSpace_topology_eq`,
  `Nonarchimedean.tendsto_zero_iff_tendsto_hahnVal_top`,
  `Nonarchimedean.exists_hasSum_of_tendsto_hahnVal_top`,
  `Nonarchimedean.hasSum_iff_tendsto_range_of_tendsto_zero`,
  `Nonarchimedean.tendsto_triangular_double_sum`,
  `Nonarchimedean.exists_fixedPoint_of_infinitesimal_contraction_pi`,
  `Nonarchimedean.exists_fixedPoint_of_infinitesimal_contraction_Icc`
* `HahnSeries.instUniformSpaceLexHahnSeriesRatReal`,
  `HahnSeries.instCompleteSpaceLexHahnSeriesRatReal`,
  `HahnSeries.instIsRealClosedLexHahnSeriesRatReal`,
  `HahnSeries.finiteArchimedeanClassLexOrderAddEquiv`,
  `HahnSeries.exists_pos_hahnVal_lex_eq`, `HahnSeries.IsLeftFiniteSupport`,
  `HahnSeries.leviCivitaSubfield`, `HahnSeries.leviCivitaSubfield_lt_top`

## Source correspondence

* Abstract & Section 1 (``, lines 48–105 of `arXiv:2108.12933v2`):
  skeleton group $(S_{\mathcal{N}}, +, <)$, valuation $\lambda : \mathcal{N} \to \mathbb{R} \cup
  \{\infty\}$, ultrametric $\Lambda(x, y) = \exp(-\lambda(x - y))$ and coincidence with the order
  topology, Hahn series representation $\mathbb{R}\llbracket \mathbb{Q} \rrbracket$, and the
  Levi-Civita field $\mathcal{R}$.
* Section 3 (lines 285–366 & 425–512 of `arXiv:2108.12933v2`):
  ultrametric series convergence from $\lambda(a_j) \to \infty$, valuation lower bounds on infinite
  sums, and triangular double-series summation interchange.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology Uniformity

namespace Papers.arxiv_2108_12933

/-! ### 1. Hahn / Skeleton Group on `FiniteArchimedeanClass 𝒩` -/

namespace FiniteArchimedeanClass

open _root_.FiniteArchimedeanClass

section OrderedField

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]

/-- Monotonicity of class multiplication `[x₁ * y₁] ≤ [x₂ * y₂]` from `[x₁] ≤ [x₂]` and
`[y₁] ≤ [y₂]`. -/
theorem mk_mul_le_mk_mul {x₁ x₂ y₁ y₂ : 𝒩}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hx : mk x₁ hx₁ ≤ mk x₂ hx₂) (hy : mk y₁ hy₁ ≤ mk y₂ hy₂) :
    mk (x₁ * y₁) (mul_ne_zero hx₁ hy₁) ≤ mk (x₂ * y₂) (mul_ne_zero hx₂ hy₂) := by
  rw [mk_le_mk, ArchimedeanClass.mk_le_mk] at hx hy ⊢
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  refine ⟨m * n, ?_⟩
  rw [abs_mul, abs_mul, nsmul_eq_mul, Nat.cast_mul]
  calc |x₂| * |y₂|
      ≤ (m • |x₁|) * (n • |y₁|) :=
        mul_le_mul hm hn (abs_nonneg _) (nsmul_nonneg (abs_nonneg _) m)
    _ = (↑m * ↑n) * (|x₁| * |y₁|) := by
        rw [nsmul_eq_mul, nsmul_eq_mul]
        ring

/-- Antitonicity of class inversion `[x₂⁻¹] ≤ [x₁⁻¹]` from `[x₁] ≤ [x₂]`. -/
theorem mk_inv_le_mk_inv {x₁ x₂ : 𝒩} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hx : mk x₁ hx₁ ≤ mk x₂ hx₂) :
    mk x₂⁻¹ (inv_ne_zero hx₂) ≤ mk x₁⁻¹ (inv_ne_zero hx₁) := by
  rw [mk_le_mk, ArchimedeanClass.mk_le_mk] at hx ⊢
  obtain ⟨m, hm⟩ := hx
  refine ⟨m + 1, ?_⟩
  have h1 : 0 < |x₁| := abs_pos.mpr hx₁
  have h2 : 0 < |x₂| := abs_pos.mpr hx₂
  have hm' : |x₂| ≤ ((m + 1 : ℕ) : 𝒩) * |x₁| := by
    calc |x₂| ≤ m • |x₁| := hm
      _ ≤ (m + 1) • |x₁| := nsmul_le_nsmul_left (abs_nonneg _) (Nat.le_succ m)
      _ = ((m + 1 : ℕ) : 𝒩) * |x₁| := nsmul_eq_mul (m + 1) |x₁|
  rw [abs_inv, abs_inv, nsmul_eq_mul, inv_eq_one_div, div_le_iff₀ h1, mul_right_comm,
    ← div_eq_mul_inv, le_div_iff₀ h2, one_mul]
  exact hm'

/-- Zero element `0 = [1]` of the skeleton group `FiniteArchimedeanClass 𝒩`. -/
noncomputable scoped instance instZero : Zero (FiniteArchimedeanClass 𝒩) where
  zero := mk 1 one_ne_zero

/-- Addition `[x] + [y] = [x * y]` on the skeleton group `FiniteArchimedeanClass 𝒩`. -/
noncomputable scoped instance instAdd : Add (FiniteArchimedeanClass 𝒩) where
  add A B :=
    lift (fun a ↦ lift (fun b ↦ mk (a.val * b.val) (mul_ne_zero a.prop b.prop))
      (fun b₁ b₂ hb ↦ le_antisymm
        (mk_mul_le_mk_mul a.prop a.prop b₁.prop b₂.prop le_rfl hb.le)
        (mk_mul_le_mk_mul a.prop a.prop b₂.prop b₁.prop le_rfl hb.ge)) B)
      (fun a₁ a₂ ha ↦ by
        induction B using ind with | mk b hb =>
        simp only [lift_mk]
        exact le_antisymm
          (mk_mul_le_mk_mul a₁.prop a₂.prop hb hb ha.le le_rfl)
          (mk_mul_le_mk_mul a₂.prop a₁.prop hb hb ha.ge le_rfl)) A

/-- Negation `-[x] = [x⁻¹]` on the skeleton group `FiniteArchimedeanClass 𝒩`. -/
noncomputable scoped instance instNeg : Neg (FiniteArchimedeanClass 𝒩) where
  neg A :=
    lift (fun a ↦ mk a.val⁻¹ (inv_ne_zero a.prop))
      (fun a₁ a₂ ha ↦ le_antisymm
        (mk_inv_le_mk_inv a₂.prop a₁.prop ha.ge)
        (mk_inv_le_mk_inv a₁.prop a₂.prop ha.le)) A

/-- Sum of two Archimedean classes `[x] + [y] = [x * y]` in `FiniteArchimedeanClass 𝒩`. -/
@[scoped simp, scoped grind =] theorem mk_add_mk {x y : 𝒩} (hx : x ≠ 0) (hy : y ≠ 0) :
    mk x hx + mk y hy = mk (x * y) (mul_ne_zero hx hy) := by
  change lift _ _ (mk x hx) = _; simp

/-- The neutral element `0` of `FiniteArchimedeanClass 𝒩` is the class of `1`. -/
theorem zero_eq_mk_one : (0 : FiniteArchimedeanClass 𝒩) = mk 1 one_ne_zero := rfl

/-- The Archimedean class of `1` in `FiniteArchimedeanClass 𝒩` is `0`. -/
@[scoped simp, scoped grind =] theorem mk_one (h : (1 : 𝒩) ≠ 0) : mk (1 : 𝒩) h = 0 := rfl

/-- Negation of an Archimedean class `-[x] = [x⁻¹]` in `FiniteArchimedeanClass 𝒩`. -/
@[scoped simp, scoped grind =] theorem neg_mk {x : 𝒩} (hx : x ≠ 0) :
    -mk x hx = mk x⁻¹ (inv_ne_zero hx) := by
  change lift _ _ (mk x hx) = _; simp

/-- Additive commutative group structure on `FiniteArchimedeanClass 𝒩` with `[x] + [y] = [x * y]`,
`0 = [1]`, and `-[x] = [x⁻¹]`. -/
noncomputable scoped instance instAddCommGroup : AddCommGroup (FiniteArchimedeanClass 𝒩) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc A B C := by
    induction A using ind with | mk a ha =>
    induction B using ind with | mk b hb =>
    induction C using ind with | mk c hc =>
    rw [mk_add_mk, mk_add_mk, mk_add_mk, mk_add_mk]
    exact Subtype.ext (by simp [mul_assoc])
  zero_add A := by
    induction A using ind with | mk a ha =>
    rw [zero_eq_mk_one, mk_add_mk]; exact Subtype.ext (by simp)
  add_zero A := by
    induction A using ind with | mk a ha =>
    rw [zero_eq_mk_one, mk_add_mk]; exact Subtype.ext (by simp)
  neg_add_cancel A := by
    induction A using ind with | mk a ha =>
    rw [neg_mk, mk_add_mk, zero_eq_mk_one]; exact Subtype.ext (by simp [inv_mul_cancel₀ ha])
  add_comm A B := by
    induction A using ind with | mk a ha =>
    induction B using ind with | mk b hb =>
    rw [mk_add_mk, mk_add_mk]; exact Subtype.ext (by simp [mul_comm])

/-- Difference of two Archimedean classes `[x] - [y] = [x / y]` in `FiniteArchimedeanClass 𝒩`. -/
@[scoped simp, scoped grind =] theorem mk_sub_mk {x y : 𝒩} (hx : x ≠ 0) (hy : y ≠ 0) :
    mk x hx - mk y hy = mk (x / y) (div_ne_zero hx hy) := by
  rw [sub_eq_add_neg, neg_mk, mk_add_mk]; exact Subtype.ext (by simp [div_eq_mul_inv])

/-- Natural scalar multiple `n • [x] = [x ^ n]` in `FiniteArchimedeanClass 𝒩`. -/
@[scoped simp, scoped grind =] theorem nsmul_mk (n : ℕ) {x : 𝒩} (hx : x ≠ 0) :
    n • mk x hx = mk (x ^ n) (pow_ne_zero n hx) := by
  induction n with
  | zero => rw [zero_smul, zero_eq_mk_one]; exact Subtype.ext (by simp)
  | succ k ih => rw [succ_nsmul, ih, mk_add_mk]; exact Subtype.ext (by simp [pow_succ])

/-- Integer scalar multiple `z • [x] = [x ^ z]` in `FiniteArchimedeanClass 𝒩`. -/
@[scoped simp, scoped grind =] theorem zsmul_mk (z : ℤ) {x : 𝒩} (hx : x ≠ 0) :
    z • mk x hx = mk (x ^ z) (zpow_ne_zero z hx) := by
  cases z with
  | ofNat n =>
    change (n : ℤ) • mk x hx = _
    rw [natCast_zsmul, nsmul_mk]; exact Subtype.ext (by simp)
  | negSucc n =>
    rw [negSucc_zsmul, nsmul_mk, neg_mk]; exact Subtype.ext (by simp [zpow_negSucc])

/-- Compatibility of addition and order on the skeleton group `FiniteArchimedeanClass 𝒩`. -/
scoped instance instIsOrderedAddMonoid : IsOrderedAddMonoid (FiniteArchimedeanClass 𝒩) where
  add_le_add_left A B hAB C := by
    induction A using ind with | mk a ha =>
    induction B using ind with | mk b hb =>
    induction C using ind with | mk c hc =>
    rw [mk_add_mk, mk_add_mk]; exact mk_mul_le_mk_mul ha hb hc hc hAB le_rfl

/-- Two nonzero elements `x, y : 𝒩` lie in the same Archimedean class if and only if there exist
`n, m : ℕ` with `|y| < n • |x|` and `|x| < m • |y|`. -/
theorem mk_eq_mk_iff_exists_nsmul_gt {x y : 𝒩} (hx : x ≠ 0) (hy : y ≠ 0) :
    mk x hx = mk y hy ↔ (∃ n : ℕ, |y| < n • |x|) ∧ ∃ m : ℕ, |x| < m • |y| := by
  rw [le_antisymm_iff, mk_le_mk, mk_le_mk, ArchimedeanClass.mk_le_mk_iff_lt hx,
    ArchimedeanClass.mk_le_mk_iff_lt hy]

/-- Strict inequality `[x] < [y]` in the skeleton group `FiniteArchimedeanClass 𝒩` holds if and
only if `|y|` is infinitesimal relative to `|x|`, i.e. `n • |y| < |x|` for all `n : ℕ`. -/
theorem mk_lt_mk_iff_forall_nsmul_lt {x y : 𝒩} (hx : x ≠ 0) (hy : y ≠ 0) :
    mk x hx < mk y hy ↔ ∀ n : ℕ, n • |y| < |x| := Iff.rfl

/-- The skeleton group `FiniteArchimedeanClass 𝒩` is nontrivial if and only if `𝒩` is
non-Archimedean. -/
theorem nontrivial_iff_not_archimedean :
    Nontrivial (FiniteArchimedeanClass 𝒩) ↔ ¬ Archimedean 𝒩 := by
  refine ⟨fun hnt harch ↦ @false_of_nontrivial_of_subsingleton (FiniteArchimedeanClass 𝒩) hnt
    inferInstance, fun hna ↦ ?_⟩
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  refine hna (ArchimedeanClass.archimedean_of_mk_eq_mk fun a ha b hb ↦ ?_)
  exact congrArg Subtype.val (@Subsingleton.elim _ hnot (mk a ha) (mk b hb))

end OrderedField

end FiniteArchimedeanClass

/-! ### 2. Archimedean Hahn Valuation `λ` (`Nonarchimedean.hahnVal`) -/

namespace Nonarchimedean

open scoped _root_.Papers.arxiv_2108_12933.FiniteArchimedeanClass

section AlgebraReal

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]

/-- Every `ℝ`-algebra structure on a linearly ordered field `𝒩` embeds `ℝ` strictly monotonically
into `𝒩`. -/
theorem algebraMap_real_strictMono [Algebra ℝ 𝒩] : StrictMono (algebraMap ℝ 𝒩) :=
  (ringHom_monotone (fun _ ↦ Real.isSquare_iff.mpr) (algebraMap ℝ 𝒩)).strictMono_of_injective
    (algebraMap ℝ 𝒩).injective

/-- Monotonicity of `algebraMap ℝ 𝒩` into any linearly ordered field `𝒩`. -/
theorem algebraMap_real_monotone [Algebra ℝ 𝒩] : Monotone (algebraMap ℝ 𝒩) :=
  algebraMap_real_strictMono.monotone

private lemma abs_algebraMap_real [Algebra ℝ 𝒩] (r : ℝ) :
    |algebraMap ℝ 𝒩 r| = algebraMap ℝ 𝒩 |r| := by
  rcases le_total 0 r with hr | hr
  · have hr' : (0 : 𝒩) ≤ algebraMap ℝ 𝒩 r := by
      simpa using algebraMap_real_monotone (𝒩 := 𝒩) hr
    rw [abs_of_nonneg hr, abs_of_nonneg hr']
  · have hr' : algebraMap ℝ 𝒩 r ≤ 0 := by
      simpa using algebraMap_real_monotone (𝒩 := 𝒩) hr
    rw [abs_of_nonpos hr, map_neg, abs_of_nonpos hr']

end AlgebraReal

section HahnVal

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [Archimedean (FiniteArchimedeanClass 𝒩)]

variable (𝒩) in
/-- Chosen injective ordered additive group embedding `FiniteArchimedeanClass 𝒩 →+o ℝ` provided by
Hölder's theorem when the skeleton group `FiniteArchimedeanClass 𝒩` is Archimedean. -/
noncomputable def skeletonRealEmbedding : FiniteArchimedeanClass 𝒩 →+o ℝ :=
  (Archimedean.exists_orderAddMonoidHom_real_injective (FiniteArchimedeanClass 𝒩)).choose

/-- `skeletonRealEmbedding 𝒩` is injective. -/
theorem skeletonRealEmbedding_injective :
    Function.Injective (skeletonRealEmbedding 𝒩) :=
  (Archimedean.exists_orderAddMonoidHom_real_injective (FiniteArchimedeanClass 𝒩)).choose_spec

/-- `skeletonRealEmbedding 𝒩` is strictly monotone. -/
theorem skeletonRealEmbedding_strictMono :
    StrictMono (skeletonRealEmbedding 𝒩) :=
  (OrderHomClass.mono (skeletonRealEmbedding 𝒩)).strictMono_of_injective
    skeletonRealEmbedding_injective

/-- The `EReal`-valued Hahn valuation `λ : 𝒩 → EReal` induced by `skeletonRealEmbedding 𝒩`, sending
`0 ↦ ⊤` and a nonzero `x` to `(skeletonRealEmbedding 𝒩 [x] : EReal)`. -/
noncomputable def hahnVal (x : 𝒩) : EReal :=
  if hx : x = 0 then ⊤ else (skeletonRealEmbedding 𝒩 (FiniteArchimedeanClass.mk x hx) : EReal)

/-- Definitional unfolding of `hahnVal`. -/
theorem hahnVal_def (x : 𝒩) :
    hahnVal x =
      if hx : x = 0 then ⊤
      else (skeletonRealEmbedding 𝒩 (FiniteArchimedeanClass.mk x hx) : EReal) :=
  rfl

/-- Formula for `hahnVal x` on a nonzero element `x : 𝒩`. -/
theorem hahnVal_of_ne_zero {x : 𝒩} (hx : x ≠ 0) :
    hahnVal x = (skeletonRealEmbedding 𝒩 (FiniteArchimedeanClass.mk x hx) : EReal) := by
  simp [hahnVal, hx]

/-- `hahnVal 0 = ⊤`. -/
@[simp, grind =]
theorem hahnVal_zero : hahnVal (0 : 𝒩) = ⊤ := by
  simp [hahnVal]

/-- `hahnVal x = ⊤` if and only if `x = 0`. -/
@[simp, grind =]
theorem hahnVal_eq_top_iff {x : 𝒩} : hahnVal x = ⊤ ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [hahnVal_of_ne_zero hx, hx]

/-- Nonzero elements have `hahnVal x ≠ ⊤`. -/
theorem hahnVal_ne_top_of_ne_zero {x : 𝒩} (hx : x ≠ 0) : hahnVal x ≠ ⊤ :=
  hahnVal_eq_top_iff.not.mpr hx

/-- `hahnVal x` never takes the value `⊥`. -/
theorem hahnVal_ne_bot (x : 𝒩) : hahnVal x ≠ ⊥ := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [hahnVal_of_ne_zero hx]

/-- Every nonzero element `x : 𝒩` has a finite real Hahn valuation. -/
theorem exists_real_eq_hahnVal_of_ne_zero {x : 𝒩} (hx : x ≠ 0) :
    ∃ r : ℝ, (r : EReal) = hahnVal x :=
  ⟨skeletonRealEmbedding 𝒩 (FiniteArchimedeanClass.mk x hx), (hahnVal_of_ne_zero hx).symm⟩

/-- `hahnVal 1 = 0`. -/
@[simp, grind =]
theorem hahnVal_one : hahnVal (1 : 𝒩) = 0 := by
  rw [hahnVal_of_ne_zero one_ne_zero, FiniteArchimedeanClass.mk_one, map_zero, EReal.coe_zero]

/-- `hahnVal (-x) = hahnVal x`. -/
@[simp, grind =]
theorem hahnVal_neg (x : 𝒩) : hahnVal (-x) = hahnVal x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [hahnVal_of_ne_zero (neg_ne_zero.mpr hx), hahnVal_of_ne_zero hx]
    congr 2
    exact Subtype.ext (ArchimedeanClass.mk_neg x)

/-- `hahnVal |x| = hahnVal x`. -/
@[simp, grind =]
theorem hahnVal_abs (x : 𝒩) : hahnVal |x| = hahnVal x := by
  rcases abs_choice x with h | h <;> simp [h]

/-- `hahnVal` converts multiplication into addition: `hahnVal (x * y) = hahnVal x + hahnVal y`. -/
@[simp, grind =]
theorem hahnVal_mul (x y : 𝒩) : hahnVal (x * y) = hahnVal x + hahnVal y := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, hahnVal_zero, EReal.top_add_of_ne_bot (hahnVal_ne_bot y)]
  by_cases hy : y = 0
  · rw [hy, mul_zero, hahnVal_zero, EReal.add_top_of_ne_bot (hahnVal_ne_bot x)]
  rw [hahnVal_of_ne_zero (mul_ne_zero hx hy), hahnVal_of_ne_zero hx, hahnVal_of_ne_zero hy,
    ← FiniteArchimedeanClass.mk_add_mk hx hy, map_add, EReal.coe_add]

/-- For nonzero `x : 𝒩`, `hahnVal x⁻¹ = -hahnVal x`. -/
theorem hahnVal_inv {x : 𝒩} (hx : x ≠ 0) : hahnVal x⁻¹ = -hahnVal x := by
  rw [hahnVal_of_ne_zero (inv_ne_zero hx), hahnVal_of_ne_zero hx,
    ← FiniteArchimedeanClass.neg_mk hx, map_neg, EReal.coe_neg]

/-- For nonzero `y : 𝒩`, `hahnVal (x / y) = hahnVal x - hahnVal y`. -/
theorem hahnVal_div {x y : 𝒩} (hy : y ≠ 0) : hahnVal (x / y) = hahnVal x - hahnVal y := by
  rw [div_eq_mul_inv, hahnVal_mul, hahnVal_inv hy, sub_eq_add_neg]

/-- For every `x : 𝒩` and `k : ℕ`, `hahnVal (x ^ k) = (k : EReal) * hahnVal x`. -/
theorem hahnVal_pow (x : 𝒩) (k : ℕ) : hahnVal (x ^ k) = (k : EReal) * hahnVal x := by
  induction k with
  | zero => simp
  | succ n _ =>
    by_cases hx : x = 0
    · subst hx
      rw [zero_pow (Nat.succ_ne_zero n), hahnVal_zero, EReal.mul_top_of_pos]
      exact_mod_cast Nat.succ_pos n
    · rw [hahnVal_of_ne_zero (pow_ne_zero (n + 1) hx), hahnVal_of_ne_zero hx,
        ← FiniteArchimedeanClass.nsmul_mk (n + 1) hx, map_nsmul, nsmul_eq_mul, EReal.coe_mul,
        EReal.coe_natCast]

/-- Ultrametric inequality for `hahnVal` on sums: `min (hahnVal x) (hahnVal y) ≤ hahnVal (x + y)`.
-/
theorem min_hahnVal_le_hahnVal_add (x y : 𝒩) :
    min (hahnVal x) (hahnVal y) ≤ hahnVal (x + y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases hxy : x + y = 0
  · rw [hxy, hahnVal_zero]
    exact le_top
  rw [hahnVal_of_ne_zero hx, hahnVal_of_ne_zero hy, hahnVal_of_ne_zero hxy,
    ← EReal.coe_strictMono.monotone.map_min, EReal.coe_le_coe_iff,
    ← (OrderHomClass.mono (skeletonRealEmbedding 𝒩)).map_min]
  exact OrderHomClass.mono (skeletonRealEmbedding 𝒩)
    (FiniteArchimedeanClass.min_le_mk_add hx hy hxy)

/-- Ultrametric inequality for `hahnVal` on differences:
`min (hahnVal x) (hahnVal y) ≤ hahnVal (x - y)`. -/
theorem min_hahnVal_le_hahnVal_sub (x y : 𝒩) :
    min (hahnVal x) (hahnVal y) ≤ hahnVal (x - y) := by
  simpa [sub_eq_add_neg] using min_hahnVal_le_hahnVal_add x (-y)

/-- Isosceles / strict ultrametric equality: if `hahnVal x < hahnVal y`, then
`hahnVal (x + y) = hahnVal x`. -/
theorem hahnVal_add_eq_left_of_lt {x y : 𝒩} (h : hahnVal x < hahnVal y) :
    hahnVal (x + y) = hahnVal x := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hx : x ≠ 0 := hahnVal_eq_top_iff.not.mp h.ne_top
  rw [hahnVal_of_ne_zero hx, hahnVal_of_ne_zero hy, EReal.coe_lt_coe_iff,
    skeletonRealEmbedding_strictMono.lt_iff_lt, FiniteArchimedeanClass.mk_lt_mk] at h
  have hmk : ArchimedeanClass.mk (x + y) = ArchimedeanClass.mk x :=
    ArchimedeanClass.mk_add_eq_mk_left h
  have hxy : x + y ≠ 0 := fun h0 ↦ by
    rw [h0, ArchimedeanClass.mk_zero, ArchimedeanClass.top_eq_mk_iff] at hmk
    exact hx hmk
  rw [hahnVal_of_ne_zero hxy, hahnVal_of_ne_zero hx]
  congr 2
  exact Subtype.ext hmk

/-- Ultrametric lower bound for finite sums: if `b ≤ hahnVal (f i)` for all `i ∈ s`, then
`b ≤ hahnVal (∑ i ∈ s, f i)`. -/
theorem hahnVal_finset_sum_ge {ι : Type*} (s : Finset ι) (f : ι → 𝒩) {b : EReal}
    (hb : ∀ i ∈ s, b ≤ hahnVal (f i)) : b ≤ hahnVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (le_min (hb a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))).trans
      (min_hahnVal_le_hahnVal_add _ _)

/-- Every nonzero natural number `(n : 𝒩)` has Hahn valuation `0`. -/
theorem hahnVal_natCast_of_ne_zero {n : ℕ} (hn : n ≠ 0) : hahnVal (n : 𝒩) = 0 := by
  have hn' : (n : 𝒩) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hmk : FiniteArchimedeanClass.mk (n : 𝒩) hn' = FiniteArchimedeanClass.mk 1 one_ne_zero := by
    apply Subtype.ext
    rw [FiniteArchimedeanClass.val_mk, FiniteArchimedeanClass.val_mk, ArchimedeanClass.mk_eq_mk]
    refine ⟨⟨1, ?_⟩, ⟨n, ?_⟩⟩
    · rw [one_smul, abs_one, abs_of_nonneg (Nat.cast_nonneg n)]
      exact_mod_cast Nat.pos_of_ne_zero hn
    · rw [abs_one, nsmul_eq_mul, mul_one, abs_of_nonneg (Nat.cast_nonneg n)]
  rw [hahnVal_of_ne_zero hn', hmk, FiniteArchimedeanClass.mk_one, map_zero, EReal.coe_zero]

/-- Every factorial `(n.factorial : 𝒩)` has Hahn valuation `0`. -/
@[simp, grind =]
theorem hahnVal_factorial (n : ℕ) : hahnVal (n.factorial : 𝒩) = 0 :=
  hahnVal_natCast_of_ne_zero (Nat.factorial_ne_zero n)

/-- Every nonzero real scalar `algebraMap ℝ 𝒩 r` has Hahn valuation `0`. -/
theorem hahnVal_algebraMap_real_of_ne_zero [Algebra ℝ 𝒩] {r : ℝ} (hr : r ≠ 0) :
    hahnVal (algebraMap ℝ 𝒩 r) = 0 := by
  have hr' : algebraMap ℝ 𝒩 r ≠ 0 := (map_ne_zero (algebraMap ℝ 𝒩)).mpr hr
  have hmk : FiniteArchimedeanClass.mk (algebraMap ℝ 𝒩 r) hr' =
      FiniteArchimedeanClass.mk 1 one_ne_zero := by
    apply Subtype.ext
    rw [FiniteArchimedeanClass.val_mk, FiniteArchimedeanClass.val_mk, ArchimedeanClass.mk_eq_mk]
    obtain ⟨m, hm⟩ := Archimedean.arch (1 : ℝ) (abs_pos.mpr hr)
    obtain ⟨k, hk⟩ := exists_nat_ge |r|
    refine ⟨⟨m, ?_⟩, ⟨k, ?_⟩⟩
    · rw [abs_one, abs_algebraMap_real, ← map_nsmul, ← map_one (algebraMap ℝ 𝒩)]
      exact algebraMap_real_monotone hm
    · rw [abs_one, nsmul_eq_mul, mul_one, abs_algebraMap_real, ← map_natCast (algebraMap ℝ 𝒩)]
      exact algebraMap_real_monotone hk
  rw [hahnVal_of_ne_zero hr', hmk, FiniteArchimedeanClass.mk_one, map_zero, EReal.coe_zero]

/-- Strict valuation inequality `hahnVal x < hahnVal y` implies infinitesimal dominance
`n • |y| < |x|` for every `n : ℕ`. -/
theorem nsmul_abs_lt_abs_of_hahnVal_lt {x y : 𝒩} (h : hahnVal x < hahnVal y) (n : ℕ) :
    n • |y| < |x| := by
  have hx : x ≠ 0 := hahnVal_eq_top_iff.not.mp h.ne_top
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using abs_pos.mpr hx
  · rw [hahnVal_of_ne_zero hx, hahnVal_of_ne_zero hy, EReal.coe_lt_coe_iff,
      skeletonRealEmbedding_strictMono.lt_iff_lt,
      FiniteArchimedeanClass.mk_lt_mk_iff_forall_nsmul_lt] at h
    exact h n

/-- Strict valuation inequality `hahnVal x < hahnVal y` implies `|y| < |x|`. -/
theorem abs_lt_abs_of_hahnVal_lt {x y : 𝒩} (h : hahnVal x < hahnVal y) : |y| < |x| := by
  simpa using nsmul_abs_lt_abs_of_hahnVal_lt h 1

/-- Order-antitonicity of `hahnVal` with respect to absolute values: if `|y| ≤ |x|`, then
`hahnVal x ≤ hahnVal y`. -/
theorem hahnVal_le_of_abs_ge {x y : 𝒩} (h : |y| ≤ |x|) : hahnVal x ≤ hahnVal y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hx : x ≠ 0 := abs_pos.mp ((abs_pos.mpr hy).trans_le h)
  rw [hahnVal_of_ne_zero hx, hahnVal_of_ne_zero hy, EReal.coe_le_coe_iff]
  apply OrderHomClass.mono (skeletonRealEmbedding 𝒩)
  rw [FiniteArchimedeanClass.mk_le_mk]
  exact ArchimedeanClass.mk_le_mk_of_abs h

/-- In a non-Archimedean ordered field (`[Nontrivial (FiniteArchimedeanClass 𝒩)]`), for every
`B < ⊤` in `EReal` there exists a strictly positive element `δ > 0` with `B < hahnVal δ`. -/
theorem exists_pos_hahnVal_gt [Nontrivial (FiniteArchimedeanClass 𝒩)] {B : EReal} (hB : B < ⊤) :
    ∃ δ : 𝒩, 0 < δ ∧ B < hahnVal δ := by
  obtain ⟨g₀, hg₀⟩ := exists_ne (0 : FiniteArchimedeanClass 𝒩)
  have hg_pos : 0 < |g₀| := abs_pos.mpr hg₀
  revert hg_pos
  refine FiniteArchimedeanClass.ind (fun a ha hg_pos ↦ ?_) |g₀|
  have hc_pos : 0 < skeletonRealEmbedding 𝒩 (FiniteArchimedeanClass.mk a ha) := by
    simpa using skeletonRealEmbedding_strictMono hg_pos
  obtain ⟨n, hn⟩ := Archimedean.arch (B.toReal + 1) hc_pos
  refine ⟨|a| ^ (n + 1), pow_pos (abs_pos.mpr ha) (n + 1), ?_⟩
  have hval : hahnVal (|a| ^ (n + 1)) =
      ((((n + 1 : ℕ) : ℝ) * skeletonRealEmbedding 𝒩 (FiniteArchimedeanClass.mk a ha) : ℝ) :
        EReal) := by
    rw [hahnVal_pow, hahnVal_abs, hahnVal_of_ne_zero ha, ← EReal.coe_natCast, ← EReal.coe_mul]
  rw [hval]
  calc B ≤ (B.toReal : EReal) := EReal.le_coe_toReal hB.ne
    _ < ((B.toReal + 1 : ℝ) : EReal) := by exact_mod_cast lt_add_one B.toReal
    _ ≤ (((n + 1 : ℕ) * skeletonRealEmbedding 𝒩 (FiniteArchimedeanClass.mk a ha) : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff]
      calc B.toReal + 1 ≤ n • skeletonRealEmbedding 𝒩 (FiniteArchimedeanClass.mk a ha) := hn
        _ ≤ (n + 1) • skeletonRealEmbedding 𝒩 (FiniteArchimedeanClass.mk a ha) :=
          nsmul_le_nsmul_left hc_pos.le (Nat.le_succ n)
        _ = (n + 1 : ℕ) * skeletonRealEmbedding 𝒩 (FiniteArchimedeanClass.mk a ha) :=
          nsmul_eq_mul _ _

/-- Existence of a positive infinitesimal `η > 0` in `𝒩` satisfying `(0 : EReal) < hahnVal η` and
`η < 1 / 4`. -/
theorem exists_pos_infinitesimal [Nontrivial (FiniteArchimedeanClass 𝒩)] :
    ∃ η : 𝒩, 0 < η ∧ (0 : EReal) < hahnVal η ∧ η < 1 / 4 := by
  obtain ⟨η, hη_pos, hη_val⟩ := exists_pos_hahnVal_gt (𝒩 := 𝒩) (B := 0) (EReal.coe_lt_top 0)
  refine ⟨η, hη_pos, hη_val, ?_⟩
  have hquarter_pos : (0 : 𝒩) < 1 / 4 := by norm_num
  have hquarter_val : hahnVal (1 / 4 : 𝒩) = 0 := by
    rw [hahnVal_div (by norm_num), hahnVal_one,
      show (4 : 𝒩) = ((4 : ℕ) : 𝒩) by norm_num, hahnVal_natCast_of_ne_zero (by decide), sub_zero]
  have habs := abs_lt_abs_of_hahnVal_lt (hquarter_val.symm ▸ hη_val)
  rwa [abs_of_pos hη_pos, abs_of_pos hquarter_pos] at habs

end HahnVal

/-! ### 3. Ultrametric Topology `Λ`, Series Convergence, Double-Series Interchange & Contraction -/

section UltrametricDist

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [Archimedean (FiniteArchimedeanClass 𝒩)]

/-- The ultrametric distance `Λ(x, y) = exp(-λ(x - y))` on `𝒩`, with `Λ(x, x) = 0`. -/
noncomputable def ultrametricDist (x y : 𝒩) : ℝ :=
  if x = y then 0 else Real.exp (-(hahnVal (x - y)).toReal)

/-- Definitional unfolding of `ultrametricDist`. -/
theorem ultrametricDist_def (x y : 𝒩) :
    ultrametricDist x y = if x = y then 0 else Real.exp (-(hahnVal (x - y)).toReal) :=
  rfl

/-- `ultrametricDist x x = 0`. -/
@[simp, grind =]
theorem ultrametricDist_self (x : 𝒩) : ultrametricDist x x = 0 := by
  simp [ultrametricDist]

/-- Formula for `ultrametricDist x y` when `x ≠ y`. -/
theorem ultrametricDist_of_ne {x y : 𝒩} (h : x ≠ y) :
    ultrametricDist x y = Real.exp (-(hahnVal (x - y)).toReal) := by
  simp [ultrametricDist, h]

/-- Symmetry of `ultrametricDist`: `ultrametricDist x y = ultrametricDist y x`. -/
theorem ultrametricDist_comm (x y : 𝒩) : ultrametricDist x y = ultrametricDist y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [ultrametricDist_of_ne h, ultrametricDist_of_ne (Ne.symm h), ← neg_sub y x, hahnVal_neg]

/-- Non-negativity of `ultrametricDist`: `0 ≤ ultrametricDist x y`. -/
theorem ultrametricDist_nonneg (x y : 𝒩) : 0 ≤ ultrametricDist x y := by
  by_cases h : x = y <;> simp [ultrametricDist, h, Real.exp_nonneg]

/-- `ultrametricDist x y = 0` if and only if `x = y`. -/
@[simp, grind =]
theorem ultrametricDist_eq_zero_iff {x y : 𝒩} : ultrametricDist x y = 0 ↔ x = y := by
  by_cases h : x = y <;> simp [ultrametricDist, h, Real.exp_ne_zero]

/-- Strong ultrametric inequality for `ultrametricDist`:
`ultrametricDist x z ≤ max (ultrametricDist x y) (ultrametricDist y z)`. -/
theorem ultrametricDist_triangle_max (x y z : 𝒩) :
    ultrametricDist x z ≤ max (ultrametricDist x y) (ultrametricDist y z) := by
  rcases eq_or_ne x z with rfl | hxz
  · simp [ultrametricDist_nonneg]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rcases eq_or_ne y z with rfl | hyz
  · simp
  rw [ultrametricDist_of_ne hxz, ultrametricDist_of_ne hxy, ultrametricDist_of_ne hyz]
  have hmin : min (hahnVal (x - y)) (hahnVal (y - z)) ≤ hahnVal (x - z) := by
    simpa [sub_add_sub_cancel] using min_hahnVal_le_hahnVal_add (x - y) (y - z)
  have hxz_top : hahnVal (x - z) ≠ ⊤ := hahnVal_ne_top_of_ne_zero (sub_ne_zero.mpr hxz)
  rcases min_le_iff.mp hmin with h1 | h2
  · have ht : (hahnVal (x - y)).toReal ≤ (hahnVal (x - z)).toReal :=
      EReal.toReal_le_toReal h1 (hahnVal_ne_bot _) hxz_top
    exact (Real.exp_le_exp.mpr (neg_le_neg ht)).trans (le_max_left _ _)
  · have ht : (hahnVal (y - z)).toReal ≤ (hahnVal (x - z)).toReal :=
      EReal.toReal_le_toReal h2 (hahnVal_ne_bot _) hxz_top
    exact (Real.exp_le_exp.mpr (neg_le_neg ht)).trans (le_max_right _ _)

/-- Ordinary triangle inequality for `ultrametricDist`. -/
theorem ultrametricDist_triangle (x y z : 𝒩) :
    ultrametricDist x z ≤ ultrametricDist x y + ultrametricDist y z :=
  (ultrametricDist_triangle_max x y z).trans
    (max_le (le_add_of_nonneg_right (ultrametricDist_nonneg y z))
      (le_add_of_nonneg_left (ultrametricDist_nonneg x y)))

variable (𝒩) in
/-- The metric space structure on `𝒩` induced by `ultrametricDist`. -/
@[instance_reducible]
noncomputable def ultrametricSpace : MetricSpace 𝒩 where
  dist := ultrametricDist
  dist_self := ultrametricDist_self
  dist_comm := ultrametricDist_comm
  dist_triangle := ultrametricDist_triangle
  edist x y := ENNReal.ofReal (ultrametricDist x y)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero := ultrametricDist_eq_zero_iff.mp

/-- Distance evaluation for `ultrametricSpace 𝒩`. -/
@[simp, grind =] theorem ultrametricSpace_dist (x y : 𝒩) :
    (ultrametricSpace 𝒩).toDist.dist x y = ultrametricDist x y := rfl

/-- `ultrametricSpace 𝒩` satisfies `IsUltrametricDist`. -/
theorem isUltrametricDist_ultrametricSpace :
    @IsUltrametricDist 𝒩 (ultrametricSpace 𝒩).toDist :=
  @IsUltrametricDist.mk 𝒩 (ultrametricSpace 𝒩).toDist ultrametricDist_triangle_max

end UltrametricDist

section UltrametricOrderTopology

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [Archimedean (FiniteArchimedeanClass 𝒩)] [Nontrivial (FiniteArchimedeanClass 𝒩)]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

/-- In a non-Archimedean ordered field, the metric topology induced by `ultrametricDist` coincides
with the order topology on `𝒩`. -/
theorem ultrametricSpace_topology_eq :
    (ultrametricSpace 𝒩).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace 𝒩› := by
  let m' : MetricSpace 𝒩 :=
    MetricSpace.ofDistTopology ultrametricDist ultrametricDist_self ultrametricDist_comm
      ultrametricDist_triangle
      (fun s ↦ by
        rw [isOpen_iff_mem_nhds]
        refine forall₂_congr fun x _ ↦ ?_
        rw [(nhds_basis_abs_sub_lt x).mem_iff]
        refine ⟨fun ⟨δ, hδ, hs⟩ ↦ ?_, fun ⟨ε, hε, hs⟩ ↦ ?_⟩
        · let r : ℝ := (hahnVal δ).toReal
          refine ⟨Real.exp (-(r + 1)), Real.exp_pos _, fun y hy ↦ hs ?_⟩
          rcases eq_or_ne x y with rfl | hxy
          · simpa using hδ
          · rw [ultrametricDist_comm, ultrametricDist_of_ne (Ne.symm hxy),
              Real.exp_lt_exp, neg_lt_neg_iff] at hy
            have hδ0 : δ ≠ 0 := hδ.ne'
            have hyx0 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
            have hlt_val : hahnVal δ < hahnVal (y - x) := by
              rw [← EReal.coe_toReal (hahnVal_ne_top_of_ne_zero hδ0) (hahnVal_ne_bot δ),
                ← EReal.coe_toReal (hahnVal_ne_top_of_ne_zero hyx0) (hahnVal_ne_bot (y - x)),
                EReal.coe_lt_coe_iff]
              exact (lt_add_one r).trans hy
            simpa [abs_of_pos hδ] using abs_lt_abs_of_hahnVal_lt hlt_val
        · have hexp_lt : Real.exp (-ε⁻¹) < ε := by
            rw [Real.exp_neg]
            have h1 : ε⁻¹ < Real.exp ε⁻¹ :=
              (lt_one_add ε⁻¹).trans_le (by simpa [add_comm] using Real.add_one_le_exp ε⁻¹)
            exact inv_lt_of_inv_lt₀ hε h1
          obtain ⟨δ, hδ_pos, hδ_val⟩ :=
            exists_pos_hahnVal_gt (𝒩 := 𝒩) (B := Real.toEReal ε⁻¹) (EReal.coe_lt_top ε⁻¹)
          refine ⟨δ, hδ_pos, fun y hy ↦ hs y ?_⟩
          rcases eq_or_ne x y with rfl | hxy
          · simpa using hε
          · have hy' : |x - y| ≤ |δ| := by
              rw [abs_sub_comm, abs_of_pos hδ_pos]
              exact le_of_lt hy
            have hval_lt : Real.toEReal ε⁻¹ < hahnVal (x - y) :=
              hδ_val.trans_le (hahnVal_le_of_abs_ge hy')
            have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
            have hreal_lt : ε⁻¹ < (hahnVal (x - y)).toReal := by
              rw [← EReal.coe_toReal (hahnVal_ne_top_of_ne_zero hxy0) (hahnVal_ne_bot (x - y)),
                EReal.coe_lt_coe_iff] at hval_lt
              exact hval_lt
            rw [ultrametricDist_of_ne hxy]
            exact (Real.exp_lt_exp.mpr (neg_lt_neg hreal_lt)).trans hexp_lt)
      (fun _ _ ↦ ultrametricDist_eq_zero_iff.mp)
  have hm : ultrametricSpace 𝒩 = m' := MetricSpace.ext rfl
  exact congrArg (fun m : MetricSpace 𝒩 ↦ m.toUniformSpace.toTopologicalSpace) hm

/-- Every open valuation ball `{z : 𝒩 | (B : EReal) < hahnVal z}` is a neighborhood of `0` in `𝒩`.
-/
theorem hahnVal_gt_mem_nhds_zero (B : ℝ) :
    {z : 𝒩 | (B : EReal) < hahnVal z} ∈ 𝓝 (0 : 𝒩) := by
  obtain ⟨δ, hδ_pos, hδ_val⟩ := exists_pos_hahnVal_gt (𝒩 := 𝒩) (B := (B : EReal))
    (EReal.coe_lt_top B)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with z hz
  have hz_abs : |z| ≤ |δ| := (abs_lt.mpr hz).le.trans (le_abs_self δ)
  exact hδ_val.trans_le (hahnVal_le_of_abs_ge hz_abs)

/-- Open valuation balls `{z : 𝒩 | (B : EReal) < hahnVal z}` as open additive subgroups of `𝒩`. -/
noncomputable def hahnValOpenAddSubgroup (B : ℝ) : OpenAddSubgroup 𝒩 :=
  let H : AddSubgroup 𝒩 :=
    { carrier := {z : 𝒩 | (B : EReal) < hahnVal z}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ (lt_min hx hy).trans_le (min_hahnVal_le_hahnVal_add x y)
      neg_mem' := fun {x} hx ↦ by simpa using hx }
  { H with isOpen' := AddSubgroup.isOpen_of_mem_nhds H (hahnVal_gt_mem_nhds_zero B) }

/-- Carrier membership in `hahnValOpenAddSubgroup B`. -/
@[simp, grind =]
theorem mem_hahnValOpenAddSubgroup_iff {B : ℝ} {z : 𝒩} :
    z ∈ hahnValOpenAddSubgroup B ↔ (B : EReal) < hahnVal z :=
  Iff.rfl

/-- A non-Archimedean ordered field whose skeleton group is Archimedean is a `NonarchimedeanRing`
in its order topology. -/
scoped instance instNonarchimedeanRing : NonarchimedeanRing 𝒩 where
  is_nonarchimedean U hU := by
    obtain ⟨ε, hε, hεU⟩ := (nhds_basis_abs_sub_lt (0 : 𝒩)).mem_iff.mp hU
    refine ⟨hahnValOpenAddSubgroup (hahnVal ε).toReal, fun z hz ↦ hεU ?_⟩
    have hε0 : ε ≠ 0 := hε.ne'
    have hlt : hahnVal ε < hahnVal z := by
      rw [← EReal.coe_toReal (hahnVal_ne_top_of_ne_zero hε0) (hahnVal_ne_bot ε)]
      exact hz
    simpa [abs_of_pos hε] using abs_lt_abs_of_hahnVal_lt hlt

/-- Closedness of the non-strict valuation ball `{z : 𝒩 | b ≤ hahnVal z}` for every `b : EReal`. -/
theorem isClosed_hahnVal_ge (b : EReal) : IsClosed {z : 𝒩 | b ≤ hahnVal z} := by
  by_cases hb : b = ⊤
  · subst hb
    have heq : {z : 𝒩 | (⊤ : EReal) ≤ hahnVal z} = {(0 : 𝒩)} := by
      ext z
      simp [top_le_iff]
    rw [heq]
    exact isClosed_singleton
  · let H : AddSubgroup 𝒩 :=
      { carrier := {z : 𝒩 | b ≤ hahnVal z}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy ↦ (le_min hx hy).trans (min_hahnVal_le_hahnVal_add x y)
        neg_mem' := fun {x} hx ↦ by simpa using hx }
    have hnhds : (H : Set 𝒩) ∈ 𝓝 (0 : 𝒩) := by
      obtain ⟨δ, hδ_pos, hδ_val⟩ :=
        exists_pos_hahnVal_gt (𝒩 := 𝒩) (lt_top_iff_ne_top.mpr hb)
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with z hz
      have hz_abs : |z| ≤ |δ| := (abs_lt.mpr hz).le.trans (le_abs_self δ)
      exact hδ_val.le.trans (hahnVal_le_of_abs_ge hz_abs)
    exact AddSubgroup.isClosed_of_isOpen H (AddSubgroup.isOpen_of_mem_nhds H hnhds)

/-- Convergence `u → 0` along any filter `l` is equivalent to `hahnVal (u ·) → ⊤`. -/
theorem tendsto_zero_iff_tendsto_hahnVal_top {α : Type*} {l : Filter α} {u : α → 𝒩} :
    Tendsto u l (𝓝 (0 : 𝒩)) ↔ Tendsto (fun n ↦ hahnVal (u n)) l (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  refine ⟨fun hu B ↦ hu.eventually (hahnVal_gt_mem_nhds_zero B), fun hu ↦ ?_⟩
  rw [(nhds_basis_abs_sub_lt (0 : 𝒩)).tendsto_right_iff]
  intro ε hε
  have hε0 : ε ≠ 0 := hε.ne'
  filter_upwards [hu (hahnVal ε).toReal] with n hn
  have hlt : hahnVal ε < hahnVal (u n) := by
    rw [← EReal.coe_toReal (hahnVal_ne_top_of_ne_zero hε0) (hahnVal_ne_bot ε)]
    exact hn
  simpa [abs_of_pos hε] using abs_lt_abs_of_hahnVal_lt hlt

/-- If `(0 : EReal) < hahnVal z`, then `z ^ k → 0` as `k → ∞`. -/
theorem tendsto_pow_zero_of_hahnVal_pos {z : 𝒩} (hz : (0 : EReal) < hahnVal z) :
    Tendsto (fun k : ℕ ↦ z ^ k) atTop (𝓝 (0 : 𝒩)) := by
  rw [tendsto_zero_iff_tendsto_hahnVal_top, EReal.tendsto_nhds_top_iff_real]
  intro B
  rcases eq_or_ne z 0 with rfl | hz0
  · filter_upwards [eventually_ge_atTop 1] with k hk
    rw [zero_pow (Nat.pos_iff_ne_zero.mp hk), hahnVal_zero]
    exact EReal.coe_lt_top B
  · have hc_pos : 0 < (hahnVal z).toReal := by
      have heq := EReal.coe_toReal (hahnVal_ne_top_of_ne_zero hz0) (hahnVal_ne_bot z)
      have hz' : ((0 : ℝ) : EReal) < ((hahnVal z).toReal : EReal) := by
        simpa [heq] using hz
      exact EReal.coe_lt_coe_iff.mp hz'
    obtain ⟨N, hN⟩ := Archimedean.arch (B + 1) hc_pos
    filter_upwards [eventually_ge_atTop (N + 1)] with k hk
    rw [hahnVal_pow,
      ← EReal.coe_toReal (hahnVal_ne_top_of_ne_zero hz0) (hahnVal_ne_bot z),
      ← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
    calc B < B + 1 := lt_add_one B
      _ ≤ N • (hahnVal z).toReal := hN
      _ ≤ k • (hahnVal z).toReal := nsmul_le_nsmul_left hc_pos.le (Nat.le_of_succ_le hk)
      _ = (k : ℝ) * (hahnVal z).toReal := nsmul_eq_mul k _

/-- Ultrametric valuation lower bound for convergent infinite sums: if `HasSum a S` and
`b ≤ hahnVal (a j)` for every `j`, then `b ≤ hahnVal S`. -/
theorem hahnVal_hasSum_ge {ι : Type*} {a : ι → 𝒩} {S : 𝒩} {b : EReal}
    (hS : HasSum a S) (hb : ∀ j : ι, b ≤ hahnVal (a j)) : b ≤ hahnVal S :=
  (isClosed_hahnVal_ge b).mem_of_tendsto hS
    (Eventually.of_forall fun s ↦ hahnVal_finset_sum_ge s a fun j _ ↦ hb j)

end UltrametricOrderTopology

section CompleteNonarchimedean

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [Archimedean (FiniteArchimedeanClass 𝒩)] [Nontrivial (FiniteArchimedeanClass 𝒩)]
  [UniformSpace 𝒩] [OrderTopology 𝒩] [IsUniformAddGroup 𝒩] [CompleteSpace 𝒩]

/-- In a complete non-Archimedean ordered field, when `a → 0`, unconditional summability
`HasSum a S` is equivalent to convergence of the partial sums
`∑ j ∈ Finset.range (k + 1), a j → S`. -/
theorem hasSum_iff_tendsto_range_of_tendsto_zero {a : ℕ → 𝒩} {S : 𝒩}
    (ha : Tendsto a atTop (𝓝 (0 : 𝒩))) :
    HasSum a S ↔ Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), a j) atTop (𝓝 S) := by
  refine ⟨fun hS ↦ hS.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1), fun hs ↦ ?_⟩
  have hsum : Summable a :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Nat.cofinite_eq_atTop.symm ▸ ha)
  have hs' : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), a j) atTop (𝓝 (∑' j, a j)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [tendsto_nhds_unique hs hs']
  exact hsum.hasSum

/-- In a complete non-Archimedean ordered field, `HasSum a S` is unconditionally equivalent to
convergence of the partial sums `∑ j ∈ Finset.range (k + 1), a j → S`. -/
theorem hasSum_iff_tendsto_range_succ {a : ℕ → 𝒩} {S : 𝒩} :
    HasSum a S ↔ Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), a j) atTop (𝓝 S) := by
  refine ⟨fun hS ↦ hS.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1), fun hs ↦ ?_⟩
  have ha_succ : Tendsto (fun k : ℕ ↦ a (k + 1)) atTop (𝓝 (0 : 𝒩)) := by
    have hdiff : Tendsto (fun k : ℕ ↦
        (∑ j ∈ Finset.range (k + 2), a j) - (∑ j ∈ Finset.range (k + 1), a j))
        atTop (𝓝 (S - S)) :=
      (hs.comp (tendsto_add_atTop_nat 1)).sub hs
    simpa [Finset.sum_range_succ] using hdiff
  exact (hasSum_iff_tendsto_range_of_tendsto_zero ((tendsto_add_atTop_iff_nat 1).mp ha_succ)).mpr hs

/-- Ultrametric series convergence criterion: if `hahnVal (a j) → ⊤` as `j → ∞`, then `a` has a
convergent infinite sum `S` in `𝒩`, both unconditionally (`HasSum a S`) and as a limit of partial
sums. -/
theorem exists_hasSum_of_tendsto_hahnVal_top {a : ℕ → 𝒩}
    (ha : Tendsto (fun j : ℕ ↦ hahnVal (a j)) atTop (𝓝 ⊤)) :
    ∃ S : 𝒩, HasSum a S ∧
      Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), a j) atTop (𝓝 S) := by
  have ha0 : Tendsto a atTop (𝓝 (0 : 𝒩)) := tendsto_zero_iff_tendsto_hahnVal_top.mpr ha
  have hsum : Summable a :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Nat.cofinite_eq_atTop.symm ▸ ha0)
  exact ⟨∑' j, a j, hsum.hasSum, (hasSum_iff_tendsto_range_of_tendsto_zero ha0).mp hsum.hasSum⟩

/-- Ultrametric triangular double-series interchange: if `hahnVal (A l j) → ⊤` uniformly on `j ≤ l`
as `l → ∞` and `∑_{l=0}^∞ (∑_{j=0}^l A l j) = S`, then each column `∑_{l=j}^∞ A l j` converges to
some `rowSum j` and `∑_{j=0}^∞ rowSum j = S`. -/
theorem tendsto_triangular_double_sum {A : ℕ → ℕ → 𝒩} {S : 𝒩}
    (hA : ∀ B : ℝ, ∃ N : ℕ, ∀ l ≥ N, ∀ j ≤ l, (B : EReal) < hahnVal (A l j))
    (hS : HasSum (fun l : ℕ ↦ ∑ j ∈ Finset.range (l + 1), A l j) S) :
    ∃ rowSum : ℕ → 𝒩,
      (∀ j : ℕ, HasSum (fun m : ℕ ↦ A (j + m) j) (rowSum j)) ∧
      (∀ j : ℕ, Tendsto (fun L : ℕ ↦ ∑ l ∈ Finset.Icc j L, A l j) atTop (𝓝 (rowSum j))) ∧
      HasSum rowSum S ∧
      Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range (K + 1), rowSum j) atTop (𝓝 S) := by
  obtain ⟨T, hT_def⟩ : ∃ T : ℕ × ℕ → 𝒩,
      ∀ l j, T (l, j) = if j ≤ l then A l j else 0 :=
    ⟨fun p ↦ if p.2 ≤ p.1 then A p.1 p.2 else 0, fun _ _ ↦ rfl⟩
  have hT_zero : Tendsto T cofinite (𝓝 (0 : 𝒩)) := by
    rw [tendsto_zero_iff_tendsto_hahnVal_top, EReal.tendsto_nhds_top_iff_real]
    intro B
    obtain ⟨N, hN⟩ := hA B
    rw [eventually_cofinite]
    refine ((Finset.range N ×ˢ Finset.range N).finite_toSet).subset fun ⟨l, j⟩ hlj ↦ ?_
    rw [Set.mem_ofPred_eq, not_lt, hT_def] at hlj
    by_cases hle : j ≤ l
    · simp only [hle, ↓reduceIte] at hlj
      have hllt : l < N := by
        by_contra hge
        exact not_lt_of_ge hlj (hN l (Nat.le_of_not_lt hge) j hle)
      exact Finset.mem_coe.mpr
        (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hllt,
          Finset.mem_range.mpr (Nat.lt_of_le_of_lt hle hllt)⟩)
    · simp only [hle, ↓reduceIte, hahnVal_zero] at hlj
      exact (not_le_of_gt (EReal.coe_lt_top B) hlj).elim
  have hT_summable : Summable T :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hT_zero
  have hT_row_l : ∀ l : ℕ, HasSum (fun j : ℕ ↦ T (l, j)) (∑ j ∈ Finset.range (l + 1), A l j) := by
    intro l
    have hfin : ∀ j ∉ Finset.range (l + 1), T (l, j) = 0 := by
      intro j hj
      have hnot : ¬ j ≤ l := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
      rw [hT_def]; simp [hnot]
    have hsum_eq : ∑ j ∈ Finset.range (l + 1), T (l, j) = ∑ j ∈ Finset.range (l + 1), A l j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hle : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hT_def]; simp [hle]
    exact hsum_eq ▸ hasSum_sum_of_ne_finset_zero hfin
  have hT_S : HasSum T S := by
    have hT_hasSum : HasSum T (∑' p, T p) := hT_summable.hasSum
    have hfib : HasSum (fun l ↦ ∑ j ∈ Finset.range (l + 1), A l j) (∑' p, T p) :=
      hT_hasSum.prod_fiberwise hT_row_l
    rwa [hfib.unique hS] at hT_hasSum
  have hT_swap : HasSum (fun p : ℕ × ℕ ↦ T (p.2, p.1)) S :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hT_S
  have hcol_summable : ∀ j : ℕ, Summable (fun l : ℕ ↦ T (l, j)) := fun j ↦ by
    have hinj : Function.Injective (fun l : ℕ ↦ (l, j)) := fun _ _ h ↦ (Prod.mk.inj h).1
    exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (hT_zero.comp hinj.tendsto_cofinite)
  obtain ⟨rowSum, hcol⟩ : ∃ rowSum : ℕ → 𝒩, ∀ j : ℕ, HasSum (fun l : ℕ ↦ T (l, j)) (rowSum j) :=
    ⟨fun j ↦ ∑' l : ℕ, T (l, j), fun j ↦ (hcol_summable j).hasSum⟩
  have hrowSum_S : HasSum rowSum S := hT_swap.prod_fiberwise hcol
  refine ⟨rowSum, fun j ↦ ?_, fun j ↦ ?_, hrowSum_S,
    hasSum_iff_tendsto_range_succ.mp hrowSum_S⟩
  · have hinit : ∑ i ∈ Finset.range j, T (i, j) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hnot : ¬ j ≤ i := Nat.not_le_of_gt (Finset.mem_range.mp hi)
        rw [hT_def]; simp [hnot]
    have hcol_j : HasSum (fun l : ℕ ↦ T (l, j)) (rowSum j + ∑ i ∈ Finset.range j, T (i, j)) := by
      rw [hinit, add_zero]; exact hcol j
    have hshift : HasSum (fun m : ℕ ↦ T (m + j, j)) (rowSum j) :=
      (hasSum_nat_add_iff j).mpr hcol_j
    have hfun : (fun m : ℕ ↦ A (j + m) j) = (fun m : ℕ ↦ T (m + j, j)) := by
      ext m
      have hle : j ≤ m + j := Nat.le_add_left j m
      rw [hT_def]; simp [hle, Nat.add_comm j m]
    rwa [hfun]
  · have hIcc : (fun L : ℕ ↦ ∑ l ∈ Finset.Icc j L, A l j) =
        (fun L : ℕ ↦ ∑ l ∈ Finset.range (L + 1), T (l, j)) := by
      ext L
      have hsum_T : ∑ l ∈ Finset.range (L + 1), T (l, j) =
          ∑ l ∈ Finset.range (L + 1), (if j ≤ l then A l j else 0) :=
        Finset.sum_congr rfl fun l _ ↦ hT_def l j
      rw [hsum_T, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1; ext l; simp [Finset.mem_Icc, Finset.mem_range, and_comm]
    rw [hIcc]
    exact hasSum_iff_tendsto_range_succ.mp (hcol j)

/-- Infinitesimal Banach contraction theorem on closed `ℓ^∞` balls in `Fin n → 𝒩`: if `0 ≤ R`,
`0 ≤ η`, `(0 : EReal) < hahnVal η`, and `Φ` maps `S := {x | ∀ i, |x i - x₀ i| ≤ R}` into `S` with
contraction factor `η` in the `ℓ^∞` seminorm, then `Φ` has a unique fixed point in `S`. -/
theorem exists_fixedPoint_of_infinitesimal_contraction_pi {n : ℕ}
    (x₀ : Fin n → 𝒩) {R η : 𝒩} (hR : 0 ≤ R) (hη₀ : 0 ≤ η) (hη : (0 : EReal) < hahnVal η)
    (Φ : (Fin n → 𝒩) → (Fin n → 𝒩))
    (hΦ_maps : MapsTo Φ {x : Fin n → 𝒩 | ∀ i, |x i - x₀ i| ≤ R}
      {x : Fin n → 𝒩 | ∀ i, |x i - x₀ i| ≤ R})
    (hΦ_lip : ∀ x ∈ {z : Fin n → 𝒩 | ∀ i, |z i - x₀ i| ≤ R},
      ∀ y ∈ {z : Fin n → 𝒩 | ∀ i, |z i - x₀ i| ≤ R}, ∀ i : Fin n,
        |Φ y i - Φ x i| ≤ η * Finset.univ.fold max 0 (fun j ↦ |y j - x j|)) :
    ∃! xStar : Fin n → 𝒩,
      (∀ i, |xStar i - x₀ i| ≤ R) ∧ Φ xStar = xStar := by
  let S : Set (Fin n → 𝒩) := {x | ∀ i, |x i - x₀ i| ≤ R}
  let u : ℕ → Fin n → 𝒩 := fun k ↦ Φ^[k] x₀
  have hu_succ : ∀ k : ℕ, u (k + 1) = Φ (u k) := fun k ↦ Function.iterate_succ_apply' Φ k x₀
  have hu_mem : ∀ k : ℕ, u k ∈ S := by
    intro k
    induction k with
    | zero => intro i; simpa [u] using hR
    | succ k ih => rw [hu_succ]; exact hΦ_maps ih
  let C₀ : 𝒩 := Finset.univ.fold max 0 (fun j ↦ |u 1 j - u 0 j|)
  have hC₀ : 0 ≤ C₀ := (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
  have hu_step : ∀ k : ℕ,
      Finset.univ.fold max 0 (fun j ↦ |u (k + 1) j - u k j|) ≤ η ^ k * C₀ := by
    intro k
    induction k with
    | zero => simp [C₀]
    | succ k ih =>
      rw [Finset.fold_max_le]
      refine ⟨mul_nonneg (pow_nonneg hη₀ (k + 1)) hC₀, fun i _ ↦ ?_⟩
      have hlip := hΦ_lip (u k) (hu_mem k) (u (k + 1)) (hu_mem (k + 1)) i
      calc |u (k + 2) i - u (k + 1) i|
          = |Φ (u (k + 1)) i - Φ (u k) i| := by rw [hu_succ (k + 1), hu_succ k]
        _ ≤ η * Finset.univ.fold max 0 (fun j ↦ |u (k + 1) j - u k j|) := hlip
        _ ≤ η * (η ^ k * C₀) := mul_le_mul_of_nonneg_left ih hη₀
        _ = η ^ (k + 1) * C₀ := by rw [← mul_assoc, ← pow_succ']
  have hcauchy : ∀ i : Fin n, CauchySeq (fun k ↦ u k i) := by
    intro i
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hpow0 : Tendsto (fun k : ℕ ↦ η ^ k * C₀) atTop (𝓝 (0 : 𝒩)) := by
      simpa using (tendsto_pow_zero_of_hahnVal_pos hη).mul_const C₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
      (fun _ ↦ abs_nonneg _) fun k ↦ ?_
    exact ((Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)).trans (hu_step k)
  choose xStar hxStar using fun i : Fin n ↦ cauchySeq_tendsto_of_complete (hcauchy i)
  have hxStar_mem : xStar ∈ S := by
    intro i
    have hcont : Tendsto (fun k ↦ |u k i - x₀ i|) atTop (𝓝 |xStar i - x₀ i|) :=
      ((hxStar i).sub_const (x₀ i)).abs
    exact isClosed_Iic.mem_of_tendsto hcont (Eventually.of_forall fun k ↦ hu_mem k i)
  have hfold_tendsto :
      Tendsto (fun k ↦ Finset.univ.fold max 0 (fun j ↦ |xStar j - u k j|)) atTop (𝓝 (0 : 𝒩)) := by
    rw [(nhds_basis_abs_sub_lt (0 : 𝒩)).tendsto_right_iff]
    intro ε hε
    have hcoord : ∀ j : Fin n, ∀ᶠ k in atTop, |xStar j - u k j| ≤ ε / 2 := by
      intro j
      have h0 : Tendsto (fun k ↦ |xStar j - u k j|) atTop (𝓝 (0 : 𝒩)) := by
        simpa using ((tendsto_const_nhds (x := xStar j)).sub (hxStar j)).abs
      filter_upwards [h0.eventually (Iio_mem_nhds (half_pos hε))] with k hk
      exact le_of_lt hk
    filter_upwards [Filter.eventually_all.mpr hcoord] with k hk
    have hnn : 0 ≤ Finset.univ.fold max 0 (fun j ↦ |xStar j - u k j|) :=
      (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
    have hle : Finset.univ.fold max 0 (fun j ↦ |xStar j - u k j|) ≤ ε / 2 :=
      (Finset.fold_max_le (ε / 2)).mpr ⟨(half_pos hε).le, fun j _ ↦ hk j⟩
    simpa [abs_of_nonneg hnn] using hle.trans_lt (half_lt_self hε)
  have hΦ_eq : Φ xStar = xStar := by
    ext i
    have hdiff0 : Tendsto (fun k ↦ Φ xStar i - u (k + 1) i) atTop (𝓝 (0 : 𝒩)) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have hbound0 : Tendsto
          (fun k ↦ η * Finset.univ.fold max 0 (fun j ↦ |xStar j - u k j|)) atTop (𝓝 (0 : 𝒩)) := by
        simpa using hfold_tendsto.const_mul η
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound0
        (fun _ ↦ abs_nonneg _) fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hu_succ]
      exact hΦ_lip (u k) (hu_mem k) xStar hxStar_mem i
    have hlim1 : Tendsto (fun k ↦ u (k + 1) i) atTop (𝓝 (Φ xStar i)) := by
      have hsub := (tendsto_const_nhds (x := Φ xStar i)).sub hdiff0
      simpa [sub_sub_cancel] using hsub
    have hlim2 : Tendsto (fun k ↦ u (k + 1) i) atTop (𝓝 (xStar i)) :=
      (hxStar i).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hlim1 hlim2
  refine ⟨xStar, ⟨hxStar_mem, hΦ_eq⟩, ?_⟩
  rintro y ⟨hy_mem, hy_eq⟩
  let D : 𝒩 := Finset.univ.fold max 0 (fun j ↦ |y j - xStar j|)
  have hD_nonneg : 0 ≤ D := (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
  have hD_le : D ≤ η * D := by
    rw [Finset.fold_max_le]
    refine ⟨mul_nonneg hη₀ hD_nonneg, fun i _ ↦ ?_⟩
    simpa [hy_eq, hΦ_eq, D] using hΦ_lip xStar hxStar_mem y hy_mem i
  have hη_lt_one : η < 1 := by
    have hlt := abs_lt_abs_of_hahnVal_lt (show hahnVal (1 : 𝒩) < hahnVal η by simpa using hη)
    rwa [abs_of_nonneg hη₀, abs_one] at hlt
  have hD_nonpos : D ≤ 0 := by
    have hmul : (1 - η) * D ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hη_lt_one)
  ext i
  have hi : |y i - xStar i| ≤ 0 :=
    ((Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)).trans hD_nonpos
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)

/-- One-dimensional infinitesimal Banach contraction specialization on the closed interval
`Set.Icc (x₀ - R) (x₀ + R)`. -/
theorem exists_fixedPoint_of_infinitesimal_contraction_Icc
    (x₀ : 𝒩) {R η : 𝒩} (hR : 0 ≤ R) (hη₀ : 0 ≤ η) (hη : (0 : EReal) < hahnVal η)
    (φ : 𝒩 → 𝒩)
    (hφ_maps : MapsTo φ (Set.Icc (x₀ - R) (x₀ + R)) (Set.Icc (x₀ - R) (x₀ + R)))
    (hφ_lip : ∀ x ∈ Set.Icc (x₀ - R) (x₀ + R), ∀ y ∈ Set.Icc (x₀ - R) (x₀ + R),
      |φ y - φ x| ≤ η * |y - x|) :
    ∃! xStar : 𝒩, xStar ∈ Set.Icc (x₀ - R) (x₀ + R) ∧ φ xStar = xStar := by
  have hmem_iff : ∀ z : 𝒩, z ∈ Set.Icc (x₀ - R) (x₀ + R) ↔ |z - x₀| ≤ R := fun z ↦ by
    rw [Set.mem_Icc, abs_sub_le_iff]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  obtain ⟨vStar, ⟨hv_mem, hv_eq⟩, hv_uniq⟩ :=
    exists_fixedPoint_of_infinitesimal_contraction_pi (n := 1) (fun _ ↦ x₀) hR hη₀ hη
      (fun v _ ↦ φ (v 0))
      (fun v hv _ ↦ (hmem_iff _).mp (hφ_maps ((hmem_iff _).mpr (hv 0))))
      (fun x hx y hy _ ↦ by
        have hfold : Finset.univ.fold max 0 (fun j : Fin 1 ↦ |y j - x j|) = |y 0 - x 0| := by
          simp [Finset.univ_unique]
        rw [hfold]
        exact hφ_lip (x 0) ((hmem_iff _).mpr (hx 0)) (y 0) ((hmem_iff _).mpr (hy 0)))
  refine ⟨vStar 0, ⟨(hmem_iff _).mpr (hv_mem 0), congrFun hv_eq 0⟩, ?_⟩
  rintro y ⟨hy_mem, hy_eq⟩
  have hv' : (fun _ : Fin 1 ↦ y) = vStar :=
    hv_uniq (fun _ ↦ y) ⟨fun _ ↦ (hmem_iff y).mp hy_mem, funext fun _ ↦ hy_eq⟩
  exact congrFun hv' 0

end CompleteNonarchimedean

end Nonarchimedean

/-! ### 4. Canonical Real-Closed Hahn Field `Lex ℝ⟦ℚ⟧` & Levi-Civita Subfield -/

namespace HahnSeries

open _root_.HahnSeries
open scoped _root_.Papers.arxiv_2108_12933.FiniteArchimedeanClass Nonarchimedean

section LexRatReal

/-- `ℝ`-algebra structure on the lexicographically ordered Hahn series field
`Lex (HahnSeries ℚ ℝ)`. -/
noncomputable scoped instance instAlgebraRealLexHahnSeriesRatReal :
    Algebra ℝ (Lex (HahnSeries ℚ ℝ)) :=
  inferInstanceAs (Algebra ℝ (HahnSeries ℚ ℝ))

/-- Canonical ring isomorphism between `HahnSeries ℚ ℝ` and `Lex (HahnSeries ℚ ℝ)`. -/
def toLexRingEquiv : HahnSeries ℚ ℝ ≃+* Lex (HahnSeries ℚ ℝ) where
  toEquiv := toLex
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- `Lex (HahnSeries ℚ ℝ)` is a real closed field. -/
scoped instance instIsRealClosedLexHahnSeriesRatReal : IsRealClosed (Lex (HahnSeries ℚ ℝ)) :=
  let _ : IsRealClosed (HahnSeries ℚ ℝ) := isRealClosed_hahnSeries_rat_real
  RingEquiv.isRealClosed toLexRingEquiv

/-- Canonical ordered additive group isomorphism `FiniteArchimedeanClass (Lex ℝ⟦ℚ⟧) ≃+o ℚ` sending
`[x]` to `(ofLex x).order`. -/
noncomputable def finiteArchimedeanClassLexOrderAddEquiv :
    FiniteArchimedeanClass (Lex (HahnSeries ℚ ℝ)) ≃+o ℚ where
  toEquiv := (finiteArchimedeanClassOrderIso ℚ ℝ).toEquiv
  map_add' A B := by
    have happ : ∀ {z : Lex (HahnSeries ℚ ℝ)} (hz : z ≠ 0),
        finiteArchimedeanClassOrderIso ℚ ℝ (FiniteArchimedeanClass.mk z hz) =
          (ofLex z).order := fun {z} hz ↦
      WithTop.coe_injective <|
        (finiteArchimedeanClassOrderIso_apply (Γ := ℚ) (R := ℝ) hz).trans
          (order_eq_orderTop_of_ne_zero hz).symm
    induction A using FiniteArchimedeanClass.ind with | mk x hx =>
    induction B using FiniteArchimedeanClass.ind with | mk y hy =>
    rw [FiniteArchimedeanClass.mk_add_mk]
    change finiteArchimedeanClassOrderIso ℚ ℝ _ =
      finiteArchimedeanClassOrderIso ℚ ℝ _ + finiteArchimedeanClassOrderIso ℚ ℝ _
    rw [happ (mul_ne_zero hx hy), happ hx, happ hy]
    exact order_mul hx hy
  map_le_map_iff' := (finiteArchimedeanClassOrderIso ℚ ℝ).map_rel_iff

/-- Evaluation of `finiteArchimedeanClassLexOrderAddEquiv` on `[x]` for `x ≠ 0`. -/
@[simp, grind =]
theorem finiteArchimedeanClassLexOrderAddEquiv_mk {x : Lex (HahnSeries ℚ ℝ)} (hx : x ≠ 0) :
    finiteArchimedeanClassLexOrderAddEquiv (FiniteArchimedeanClass.mk x hx) =
      (ofLex x).order :=
  WithTop.coe_injective <|
    (finiteArchimedeanClassOrderIso_apply (Γ := ℚ) (R := ℝ) hx).trans
      (order_eq_orderTop_of_ne_zero hx).symm

/-- The skeleton group `FiniteArchimedeanClass (Lex ℝ⟦ℚ⟧)` is Archimedean. -/
scoped instance instArchimedeanFiniteArchimedeanClassLexRatReal :
    Archimedean (FiniteArchimedeanClass (Lex (HahnSeries ℚ ℝ))) where
  arch A B hB := by
    have hB' : 0 < finiteArchimedeanClassLexOrderAddEquiv B := by
      simpa using (map_lt_map_iff finiteArchimedeanClassLexOrderAddEquiv).mpr hB
    obtain ⟨n, hn⟩ := Archimedean.arch (finiteArchimedeanClassLexOrderAddEquiv A) hB'
    refine ⟨n, (map_le_map_iff finiteArchimedeanClassLexOrderAddEquiv).mp ?_⟩
    simpa [map_nsmul] using hn

/-- The skeleton group `FiniteArchimedeanClass (Lex ℝ⟦ℚ⟧)` is nontrivial. -/
scoped instance instNontrivialFiniteArchimedeanClassLexRatReal :
    Nontrivial (FiniteArchimedeanClass (Lex (HahnSeries ℚ ℝ))) :=
  finiteArchimedeanClassLexOrderAddEquiv.symm.injective.nontrivial

/-- Up to a strictly positive real scale factor `c > 0`, `Nonarchimedean.hahnVal` on nonzero
elements `x : Lex ℝ⟦ℚ⟧` equals `c * ((ofLex x).order : ℝ)`. -/
theorem exists_pos_hahnVal_lex_eq :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Lex (HahnSeries ℚ ℝ), x ≠ 0 →
      Nonarchimedean.hahnVal x = ((c * ((ofLex x).order : ℝ)) : EReal) := by
  let ψ : ℚ →+ ℝ :=
    (Nonarchimedean.skeletonRealEmbedding (Lex (HahnSeries ℚ ℝ))).toAddMonoidHom.comp
      finiteArchimedeanClassLexOrderAddEquiv.symm.toAddEquiv.toAddMonoidHom
  let c : ℝ := ψ 1
  have hc : 0 < c := by
    have h1 : (0 : FiniteArchimedeanClass (Lex (HahnSeries ℚ ℝ))) <
        finiteArchimedeanClassLexOrderAddEquiv.symm 1 := by
      rw [← map_zero finiteArchimedeanClassLexOrderAddEquiv.symm]
      exact (map_lt_map_iff finiteArchimedeanClassLexOrderAddEquiv.symm).mpr one_pos
    simpa [c, ψ] using Nonarchimedean.skeletonRealEmbedding_strictMono h1
  have hψ : ∀ q : ℚ, ψ q = c * (q : ℝ) := by
    intro q
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hmul : (q.den : ℕ) • q = (q.num : ℤ) • (1 : ℚ) := by
      rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm, Rat.mul_den_eq_num]
    have hmap := congrArg ψ hmul
    rw [map_nsmul, map_zsmul, nsmul_eq_mul, zsmul_eq_mul] at hmap
    change (q.den : ℝ) * ψ q = (q.num : ℝ) * c at hmap
    rw [mul_comm (q.den : ℝ)] at hmap
    rw [(eq_div_iff hden_ne).mpr hmap, mul_comm (q.num : ℝ) c, mul_div_assoc,
      ← Rat.cast_def]
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  rw [Nonarchimedean.hahnVal_of_ne_zero hx]
  have hsymm : finiteArchimedeanClassLexOrderAddEquiv.symm ((ofLex x).order) =
      FiniteArchimedeanClass.mk x hx := by
    apply finiteArchimedeanClassLexOrderAddEquiv.injective
    simp
  rw [← hsymm]
  exact congrArg Real.toEReal (hψ (ofLex x).order)

/-- Canonical `UniformSpace` structure on `Lex (HahnSeries ℚ ℝ)` induced as the right additive-group
uniformity of its order topology. -/
noncomputable scoped instance instUniformSpaceLexHahnSeriesRatReal :
    UniformSpace (Lex (HahnSeries ℚ ℝ)) :=
  let _ : TopologicalSpace (Lex (HahnSeries ℚ ℝ)) :=
    Preorder.topology (Lex (HahnSeries ℚ ℝ))
  have _ : OrderTopology (Lex (HahnSeries ℚ ℝ)) := ⟨rfl⟩
  IsTopologicalAddGroup.rightUniformSpace (Lex (HahnSeries ℚ ℝ))

/-- `Lex (HahnSeries ℚ ℝ)` carries the order topology. -/
scoped instance instOrderTopologyLexHahnSeriesRatReal :
    OrderTopology (Lex (HahnSeries ℚ ℝ)) :=
  ⟨rfl⟩

/-- `Lex (HahnSeries ℚ ℝ)` is a uniform additive group in its order uniformity. -/
scoped instance instIsUniformAddGroupLexHahnSeriesRatReal :
    IsUniformAddGroup (Lex (HahnSeries ℚ ℝ)) :=
  isUniformAddGroup_of_addCommGroup

/-- Cauchy completeness of `Lex (HahnSeries ℚ ℝ)` in its order uniformity via initial-segment
coefficient stabilization. -/
scoped instance instCompleteSpaceLexHahnSeriesRatReal :
    CompleteSpace (Lex (HahnSeries ℚ ℝ)) where
  complete {F} hF := by
    have hF_ne : F.NeBot := hF.1
    let U : ℚ → Set (Lex (HahnSeries ℚ ℝ)) :=
      fun q ↦ {x | ∀ r ≤ q, (ofLex x).coeff r = 0}
    have hU_nhds : ∀ q : ℚ, U q ∈ 𝓝 (0 : Lex (HahnSeries ℚ ℝ)) := by
      intro q
      let δ : Lex (HahnSeries ℚ ℝ) := toLex (single (q + 1) (1 : ℝ))
      have hδ_pos : 0 < δ := by
        rw [← leadingCoeff_pos_iff]
        simp [δ]
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with x hx r hr
      have hx_abs : |x| < |δ| := by
        rw [abs_of_pos hδ_pos]
        exact abs_lt.mpr hx
      by_contra hne
      have hord_x : (ofLex x).orderTop ≤ (r : WithTop ℚ) := orderTop_le_of_coeff_ne_zero hne
      have hord_lt : (ofLex x).orderTop < (ofLex δ).orderTop := by
        calc (ofLex x).orderTop ≤ (r : WithTop ℚ) := hord_x
          _ ≤ (q : WithTop ℚ) := WithTop.coe_le_coe.mpr hr
          _ < ((q + 1 : ℚ) : WithTop ℚ) := WithTop.coe_lt_coe.mpr (lt_add_one q)
          _ = (ofLex δ).orderTop := (orderTop_single one_ne_zero).symm
      exact not_lt_of_ge (abs_lt_abs_of_orderTop_ofLex hord_lt).le hx_abs
    have hS_ex : ∀ q : ℚ, ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, ∀ r ≤ q,
        (ofLex x).coeff r = (ofLex y).coeff r := by
      intro q
      have hent : {p : Lex (HahnSeries ℚ ℝ) × Lex (HahnSeries ℚ ℝ) | p.2 - p.1 ∈ U q} ∈
          𝓤 (Lex (HahnSeries ℚ ℝ)) := by
        rw [uniformity_eq_comap_nhds_zero']
        exact preimage_mem_comap (hU_nhds q)
      obtain ⟨S, hSF, hSS⟩ := Filter.mem_prod_self_iff.mp (hF.2 hent)
      refine ⟨S, hSF, fun x hx y hy r hr ↦ ?_⟩
      have hsub : (ofLex (y - x)).coeff r = 0 := hSS (mk_mem_prod hx hy) r hr
      rw [ofLex_sub, coeff_sub, sub_eq_zero] at hsub
      exact hsub.symm
    choose S hSF hS_eq using hS_ex
    let w : ℚ → Lex (HahnSeries ℚ ℝ) := fun q ↦ (hF_ne.nonempty_of_mem (hSF q)).some
    have hw : ∀ q : ℚ, w q ∈ S q := fun q ↦ (hF_ne.nonempty_of_mem (hSF q)).some_mem
    let c : ℚ → ℝ := fun q ↦ (ofLex (w q)).coeff q
    have hc_eq : ∀ q : ℚ, ∀ x ∈ S q, ∀ r ≤ q, (ofLex x).coeff r = c r := by
      intro q x hx r hr
      obtain ⟨z, hz_q, hz_r⟩ := hF_ne.nonempty_of_mem (Filter.inter_mem (hSF q) (hSF r))
      exact (hS_eq q x hx z hz_q r hr).trans (hS_eq r z hz_r (w r) (hw r) r le_rfl)
    have hc_pwo : {r : ℚ | c r ≠ 0}.IsPWO := by
      rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
      intro f hf hmem
      have hf_supp : ∀ n : ℕ, f n ∈ (ofLex (w (f 0))).support := by
        intro n
        rw [mem_support, hc_eq (f 0) (w (f 0)) (hw (f 0)) (f n) (hf.antitone (Nat.zero_le n))]
        exact hmem n
      exact Set.isWF_iff_no_descending_seq.mp (ofLex (w (f 0))).isPWO_support.isWF f hf hf_supp
    let L : Lex (HahnSeries ℚ ℝ) := toLex { coeff := c, isPWO_support' := hc_pwo }
    refine ⟨L, (nhds_basis_abs_sub_lt L).ge_iff.mpr ?_⟩
    intro ε hε
    have hε0 : ofLex ε ≠ 0 := by simpa using hε.ne'
    let q : ℚ := (ofLex ε).order
    filter_upwards [hSF q] with x hx
    have hzero : ∀ r ≤ q, (ofLex (x - L)).coeff r = 0 := by
      intro r hr
      change (ofLex x).coeff r - c r = 0
      rw [hc_eq q x hx r hr, sub_self]
    have hord_gt : (ofLex ε).orderTop < (ofLex (x - L)).orderTop := by
      rw [← order_eq_orderTop_of_ne_zero hε0]
      rcases eq_or_ne (ofLex (x - L)) 0 with h0 | hne
      · rw [h0, orderTop_zero]
        exact WithTop.coe_lt_top q
      · rw [← order_eq_orderTop_of_ne_zero hne, WithTop.coe_lt_coe]
        by_contra hle
        exact (coeff_order_eq_zero.not.mpr hne) (hzero _ (le_of_not_gt hle))
    simpa [abs_of_pos hε] using abs_lt_abs_of_orderTop_ofLex hord_gt

end LexRatReal

section LeviCivita

/-- Left-finiteness predicate defining the Levi-Civita field inside `HahnSeries ℚ ℝ`: below every
rational bound `r : ℚ`, `x.support` has only finitely many exponents. -/
def IsLeftFiniteSupport (x : HahnSeries ℚ ℝ) : Prop :=
  ∀ r : ℚ, (x.support ∩ Set.Iic r).Finite

/-- Definitional unfolding of `IsLeftFiniteSupport`. -/
theorem isLeftFiniteSupport_def (x : HahnSeries ℚ ℝ) :
    IsLeftFiniteSupport x = ∀ r : ℚ, (x.support ∩ Set.Iic r).Finite := rfl

/-- Equivalence unfolding of `IsLeftFiniteSupport`. -/
@[simp, grind =] theorem isLeftFiniteSupport_iff {x : HahnSeries ℚ ℝ} :
    IsLeftFiniteSupport x ↔ ∀ r : ℚ, (x.support ∩ Set.Iic r).Finite := Iff.rfl

/-- `0` has left-finite support. -/
theorem isLeftFiniteSupport_zero : IsLeftFiniteSupport (0 : HahnSeries ℚ ℝ) :=
  fun _ ↦ by simp

/-- Every monomial `single q a` has left-finite support. -/
theorem isLeftFiniteSupport_single (q : ℚ) (a : ℝ) :
    IsLeftFiniteSupport (single q a) :=
  fun _ ↦ (Set.finite_singleton q).subset fun _ hg ↦ support_single_subset hg.1

/-- `1` has left-finite support. -/
theorem isLeftFiniteSupport_one : IsLeftFiniteSupport (1 : HahnSeries ℚ ℝ) :=
  single_zero_one (Γ := ℚ) (R := ℝ) ▸ isLeftFiniteSupport_single 0 1

/-- Left-finite support is closed under addition. -/
theorem isLeftFiniteSupport_add {x y : HahnSeries ℚ ℝ}
    (hx : IsLeftFiniteSupport x) (hy : IsLeftFiniteSupport y) :
    IsLeftFiniteSupport (x + y) := fun r ↦
  ((hx r).union (hy r)).subset fun g ⟨hg, hr⟩ ↦ by
    rcases support_add_subset x y hg with hgx | hgy
    · exact Or.inl ⟨hgx, hr⟩
    · exact Or.inr ⟨hgy, hr⟩

/-- Left-finite support is closed under negation. -/
theorem isLeftFiniteSupport_neg {x : HahnSeries ℚ ℝ} (hx : IsLeftFiniteSupport x) :
    IsLeftFiniteSupport (-x) := fun r ↦ by simpa using hx r

/-- Left-finite support is closed under subtraction. -/
theorem isLeftFiniteSupport_sub {x y : HahnSeries ℚ ℝ}
    (hx : IsLeftFiniteSupport x) (hy : IsLeftFiniteSupport y) :
    IsLeftFiniteSupport (x - y) :=
  sub_eq_add_neg x y ▸ isLeftFiniteSupport_add hx (isLeftFiniteSupport_neg hy)

/-- Left-finite support is closed under multiplication. -/
theorem isLeftFiniteSupport_mul {x y : HahnSeries ℚ ℝ}
    (hx : IsLeftFiniteSupport x) (hy : IsLeftFiniteSupport y) :
    IsLeftFiniteSupport (x * y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  intro r
  refine ((hx (r - y.order)).image2 (· + ·) (hy (r - x.order))).subset ?_
  intro g ⟨hg, hgr⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset hg
  have hax : x.order ≤ a := order_le_of_coeff_ne_zero ((mem_support x a).mp ha)
  have hby : y.order ≤ b := order_le_of_coeff_ne_zero ((mem_support y b).mp hb)
  have hgr' : a + b ≤ r := hgr
  exact ⟨a, ⟨ha, Set.mem_Iic.mpr (by linarith)⟩, b, ⟨hb, Set.mem_Iic.mpr (by linarith)⟩, rfl⟩

/-- Left-finite support is closed under natural powers. -/
theorem isLeftFiniteSupport_pow {x : HahnSeries ℚ ℝ} (hx : IsLeftFiniteSupport x) (n : ℕ) :
    IsLeftFiniteSupport (x ^ n) := by
  induction n with
  | zero => simpa using isLeftFiniteSupport_one
  | succ k ih => simpa [pow_succ] using isLeftFiniteSupport_mul ih hx

/-- Neumann series `(SummableFamily.powers u).hsum` preserves `IsLeftFiniteSupport` whenever
`0 < u.orderTop`. -/
theorem isLeftFiniteSupport_hsum_powers {u : HahnSeries ℚ ℝ}
    (hu : IsLeftFiniteSupport u) (hu_pos : 0 < u.orderTop) :
    IsLeftFiniteSupport (SummableFamily.powers u).hsum := by
  rcases eq_or_ne u 0 with rfl | hu0
  · intro r
    refine (Set.finite_singleton (0 : ℚ)).subset fun g ⟨hg, _⟩ ↦ ?_
    simpa using hg
  have hq₀ : 0 < u.order := (zero_lt_orderTop_iff hu0).mp hu_pos
  intro r
  obtain ⟨N, hN⟩ := Archimedean.arch (r + 1) hq₀
  have hfin : (⋃ n ∈ Finset.range N, ((u ^ n).support ∩ Set.Iic r)).Finite :=
    (Finset.range N).finite_toSet.biUnion fun n _ ↦ isLeftFiniteSupport_pow hu n r
  refine hfin.subset fun g ⟨hg, hgr⟩ ↦ ?_
  have hmem := SummableFamily.support_hsum_subset hg
  rw [Set.mem_iUnion] at hmem
  obtain ⟨n, hn⟩ := hmem
  rw [SummableFamily.powers_of_orderTop_pos hu_pos] at hn
  have hng : n • u.order ≤ g := by
    have hle := order_le_of_coeff_ne_zero ((mem_support (u ^ n) g).mp hn)
    simpa [order_pow u n] using hle
  have hn_lt : n < N := by
    by_contra hge
    have h1 : r + 1 ≤ n • u.order :=
      hN.trans (nsmul_le_nsmul_left hq₀.le (Nat.le_of_not_lt hge))
    have hgr' : g ≤ r := hgr
    linarith
  exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn_lt, hn, hgr⟩

/-- Left-finite support is closed under multiplicative inversion in `HahnSeries ℚ ℝ`. -/
theorem isLeftFiniteSupport_inv {x : HahnSeries ℚ ℝ} (hx : IsLeftFiniteSupport x) :
    IsLeftFiniteSupport x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨δ, ⟨hδ_mem, hx_eq⟩, -⟩ := existsUnique_mem_posOrderIdeal_principal_decomp hx0
  have hlc : x.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hx0
  have hδ_eq : (δ : HahnSeries ℚ ℝ) = single (-x.order) x.leadingCoeff⁻¹ * x - 1 := by
    have h1 : 1 + (δ : HahnSeries ℚ ℝ) = single (-x.order) x.leadingCoeff⁻¹ * x := by
      calc 1 + (δ : HahnSeries ℚ ℝ)
          = single (-x.order) x.leadingCoeff⁻¹ *
              (single x.order x.leadingCoeff * (1 + (δ : HahnSeries ℚ ℝ))) := by
            rw [← mul_assoc, single_mul_single, neg_add_cancel, inv_mul_cancel₀ hlc,
              single_zero_one, one_mul]
        _ = single (-x.order) x.leadingCoeff⁻¹ * x := by rw [← hx_eq]
    exact eq_sub_of_add_eq' h1
  have hu_lf : IsLeftFiniteSupport (-(δ : HahnSeries ℚ ℝ)) := by
    rw [hδ_eq]
    exact isLeftFiniteSupport_neg
      (isLeftFiniteSupport_sub
        (isLeftFiniteSupport_mul (isLeftFiniteSupport_single (-x.order) x.leadingCoeff⁻¹) hx)
        isLeftFiniteSupport_one)
  have hu_pos : 0 < (-(δ : HahnSeries ℚ ℝ)).orderTop := by
    rw [orderTop_neg]
    exact mem_posOrderIdeal_iff_orderTop_pos.mp hδ_mem
  have hinv_one_add : (1 + (δ : HahnSeries ℚ ℝ))⁻¹ =
      (SummableFamily.powers (-(δ : HahnSeries ℚ ℝ))).hsum := by
    have hmul := SummableFamily.one_sub_self_mul_hsum_powers hu_pos
    rw [sub_neg_eq_add] at hmul
    exact inv_eq_of_mul_eq_one_right hmul
  have hx_inv : x⁻¹ = single (-x.order) x.leadingCoeff⁻¹ *
      (SummableFamily.powers (-(δ : HahnSeries ℚ ℝ))).hsum := by
    conv_lhs => rw [hx_eq]
    rw [mul_inv_rev, inv_single, hinv_one_add, mul_comm]
  rw [hx_inv]
  exact isLeftFiniteSupport_mul
    (isLeftFiniteSupport_single (-x.order) x.leadingCoeff⁻¹)
    (isLeftFiniteSupport_hsum_powers hu_lf hu_pos)

/-- The Levi-Civita subfield `ℛ ⊆ ℝ⟦ℚ⟧` consisting of Hahn series with left-finite rational
support. -/
noncomputable def leviCivitaSubfield : Subfield (HahnSeries ℚ ℝ) where
  carrier := {x : HahnSeries ℚ ℝ | IsLeftFiniteSupport x}
  zero_mem' := isLeftFiniteSupport_zero
  one_mem' := isLeftFiniteSupport_one
  add_mem' hx hy := isLeftFiniteSupport_add hx hy
  neg_mem' hx := isLeftFiniteSupport_neg hx
  mul_mem' hx hy := isLeftFiniteSupport_mul hx hy
  inv_mem' _ hx := isLeftFiniteSupport_inv hx

/-- Carrier-set unfolding of `leviCivitaSubfield`. -/
theorem leviCivitaSubfield_def :
    (leviCivitaSubfield : Set (HahnSeries ℚ ℝ)) = {x | IsLeftFiniteSupport x} := rfl

/-- Membership characterization for `leviCivitaSubfield`. -/
@[simp, grind =] theorem mem_leviCivitaSubfield_iff {x : HahnSeries ℚ ℝ} :
    x ∈ leviCivitaSubfield ↔ IsLeftFiniteSupport x := Iff.rfl

/-- Strict containment `ℛ < ⊤` of the Levi-Civita subfield inside `HahnSeries ℚ ℝ`, witnessed by
the series `∑_{n=0}^∞ d^{-1/(n+1)}` whose support `{-1/(n+1) : n ∈ ℕ}` is well-ordered but infinite
below `0`. -/
theorem leviCivitaSubfield_lt_top : leviCivitaSubfield < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  let f : ℕ ↪o ℚ :=
    OrderEmbedding.ofStrictMono (fun n : ℕ ↦ -(1 / ((n : ℚ) + 1))) fun m n hmn ↦ by
      have hm : (0 : ℚ) < (m : ℚ) + 1 := by positivity
      have hlt : (m : ℚ) + 1 < (n : ℚ) + 1 := by exact_mod_cast Nat.add_lt_add_right hmn 1
      exact neg_lt_neg (one_div_lt_one_div_of_lt hm hlt)
  let w₀ : HahnSeries ℕ ℝ :=
    { coeff := fun _ ↦ 1
      isPWO_support' := (Set.IsWF.of_wellFoundedLT _).isPWO }
  let w : HahnSeries ℚ ℝ := embDomain f w₀
  have hw_mem : w ∈ leviCivitaSubfield := htop ▸ Subfield.mem_top w
  rw [mem_leviCivitaSubfield_iff] at hw_mem
  have hrange_sub : Set.range f ⊆ w.support ∩ Set.Iic 0 := by
    rintro _ ⟨n, rfl⟩
    refine ⟨(mem_support w (f n)).mpr ?_, ?_⟩
    · rw [embDomain_coeff]
      exact one_ne_zero
    · change -(1 / ((n : ℚ) + 1)) ≤ 0
      exact neg_nonpos.mpr (by positivity)
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective f.injective
  exact hinf ((hw_mem 0).subset hrange_sub)

end LeviCivita

end HahnSeries

end Papers.arxiv_2108_12933
