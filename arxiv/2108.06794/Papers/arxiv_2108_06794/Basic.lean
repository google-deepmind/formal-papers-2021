module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Aleksandr A. Pypka,
   Igor Ya. Subbotin, "On the automorphism groups of some Leibniz algebras", arXiv:2108.06794,
   https://arxiv.org/abs/2108.06794. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Ideal
public import PaperLib.Algebra.NonAssociative.Leibniz.CentralSeries
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Endomorphisms, Automorphisms, Central Series Invariance, and Cyclic Leibniz Algebras

This module establishes the foundational algebraic setup for Kurdachenko, Pypka, and Subbotin's
study of automorphism groups of finite-dimensional cyclic left Leibniz algebras
(`arXiv:2108.06794`). It equips endomorphisms `LeibnizHom R L L` with a composition monoid
structure and automorphisms `LeibnizEquiv R L L` with a composition group structure, proves
invariance of the centers, derived ideal, lower central series, and upper central series, defines
cyclic Leibniz bases and their type (I)/(II)/(III) trichotomy alongside an explicit constructive
model, and proves the zero-square ideal theorem and leading-coefficient quotient theorem.

## Main declarations

- `Papers.arxiv_2108_06794.instMonoidLeibnizHom`,
  `Papers.arxiv_2108_06794.instGroupLeibnizEquiv`,
  `Papers.arxiv_2108_06794.autToEndHom`: composition monoid and group instances on endomorphisms
  and automorphisms of a left Leibniz algebra.
- `Papers.arxiv_2108_06794.aut_map_leftCenter`, `Papers.arxiv_2108_06794.aut_map_rightCenter`,
  `Papers.arxiv_2108_06794.aut_map_center`, `Papers.arxiv_2108_06794.aut_map_derivedIdeal`:
  invariance of left, right, and two-sided centers and the derived ideal under automorphisms.
- `Papers.arxiv_2108_06794.end_map_lowerCentralSeries_le`,
  `Papers.arxiv_2108_06794.aut_map_lowerCentralSeries`,
  `Papers.arxiv_2108_06794.aut_map_upperCentralSeries`,
  `Papers.arxiv_2108_06794.aut_map_upperHypercenter`,
  `Papers.arxiv_2108_06794.aut_map_lowerHypercenter`: transfinite invariance of lower and upper
  central series and hypercenters.
- `Papers.arxiv_2108_06794.IsCyclicLeibnizBasis`, `Papers.arxiv_2108_06794.IsTypeI`,
  `Papers.arxiv_2108_06794.IsTypeII`, `Papers.arxiv_2108_06794.IsTypeIII`,
  `Papers.arxiv_2108_06794.cyclicLeibniz_trichotomy`: cyclic Leibniz basis structure and
  type classification.
- `Papers.arxiv_2108_06794.CyclicLeibnizModel`: concrete cyclic left Leibniz algebra for any
  dimension `n ≥ 1` and parameter vector `α` with `α 0 = 0`.
- `Papers.arxiv_2108_06794.zeroSquareEndSet`,
  `Papers.arxiv_2108_06794.mem_zeroSquareEndSet_iff`,
  `Papers.arxiv_2108_06794.zeroSquareEndSet_mul_eq_zero`: zero-multiplication ideal of
  endomorphisms mapping into `[L, L]`.
- `Papers.arxiv_2108_06794.leadCoeffHom`, `Papers.arxiv_2108_06794.unitShiftSubgroup`,
  `Papers.arxiv_2108_06794.unitShiftQuotientEquivRange`: normal subgroup of unit-leading-term
  automorphisms and quotient embedding into `Fˣ`.

## Source correspondence

- `main.tex`, Section 2 (Lemma 2.1, `main.tex:131-133`):
  `aut_map_leftCenter`, `aut_map_rightCenter`, `aut_map_center`, `aut_map_derivedIdeal`.
- `main.tex`, Section 2 (Corollary 2.2, `main.tex:163-165`):
  `aut_map_upperCentralSeries`, `aut_map_lowerCentralSeries`, `aut_map_upperHypercenter`,
  `aut_map_lowerHypercenter`.
- `main.tex`, Section 2 (Lemma 2.3, `main.tex:169-171`):
  `end_map_lowerCentralSeries_le`, `end_map_lowerHypercenter_le`.
- `main.tex`, Section 2 (Lemma 2.4, `main.tex:180-182`):
  `zeroSquareEndSet`, `mem_zeroSquareEndSet_iff`, `zeroSquareEndSet_mul_left`,
  `zeroSquareEndSet_mul_right`, `zeroSquareEndSet_mul_eq_zero`.
- `main.tex`, Section 2 (Lemma 2.9, `main.tex:335-337`):
  `leadCoeffHom`, `unitShiftSubgroup`, `unitShiftSubgroup_eq_ker`,
  `unitShiftQuotientEquivRange`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06794

open LeftLeibnizAlgebra

universe u v

/-! ### Composition Monoid and Group Structures on Endomorphisms and Automorphisms -/

section MonoidGroup

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Composition monoid structure on endomorphisms `LeibnizHom R L L`, with `(f * g) x = f (g x)`. -/
scoped instance instMonoidLeibnizHom : Monoid (LeibnizHom R L L) where
  mul f g := f.comp g
  mul_assoc _ _ _ := rfl
  one := LeibnizHom.id
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem leibnizHom_mul_apply (f g : LeibnizHom R L L) (x : L) :
    (f * g) x = f (g x) := rfl

@[simp] theorem leibnizHom_one_apply (x : L) : (1 : LeibnizHom R L L) x = x := rfl

/-- Composition group structure on automorphisms `LeibnizEquiv R L L`, with
`(e₁ * e₂) x = e₁ (e₂ x)`. -/
scoped instance instGroupLeibnizEquiv : Group (LeibnizEquiv R L L) where
  mul e₁ e₂ := e₂.trans e₁
  mul_assoc _ _ _ := rfl
  one := LeibnizEquiv.refl
  one_mul _ := rfl
  mul_one _ := rfl
  inv e := e.symm
  inv_mul_cancel e := e.self_trans_symm

@[simp] theorem leibnizEquiv_mul_apply (e₁ e₂ : LeibnizEquiv R L L) (x : L) :
    (e₁ * e₂) x = e₁ (e₂ x) := rfl

@[simp] theorem leibnizEquiv_one_apply (x : L) : (1 : LeibnizEquiv R L L) x = x := rfl

@[simp] theorem leibnizEquiv_inv_apply (e : LeibnizEquiv R L L) (x : L) :
    (e⁻¹) x = e.symm x := rfl

/-- Canonical monoid homomorphism embedding automorphisms into the endomorphism monoid. -/
@[expose] def autToEndHom : LeibnizEquiv R L L →* LeibnizHom R L L where
  toFun e := e.toLeibnizHom
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem autToEndHom_apply (e : LeibnizEquiv R L L) (x : L) :
    autToEndHom e x = e x := rfl

/-- The embedding `autToEndHom` of automorphisms into endomorphisms is injective. -/
theorem autToEndHom_injective : Function.Injective (autToEndHom (R := R) (L := L)) :=
  fun _ _ h ↦ LeibnizEquiv.ext fun x ↦ DFunLike.congr_fun h x

end MonoidGroup

/-! ### Invariance of Characteristic Substructures (Lemma 2.1, Corollary 2.2, Lemma 2.3) -/

section CharacteristicInvariance

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- An automorphism maps the left center onto itself (Lemma 2.1). -/
theorem aut_mem_leftCenter_iff (e : LeibnizEquiv R L L) {x : L} :
    e x ∈ leftCenter R L ↔ x ∈ leftCenter R L := by
  simp only [mem_leftCenter_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have h1 := h (e y)
    rw [← e.map_lie] at h1
    exact e.injective (h1.trans (map_zero e).symm)
  · rw [← e.apply_symm_apply y, ← e.map_lie, h (e.symm y), map_zero]

/-- Forward image of `leftCenter R L` under an automorphism equals `leftCenter R L` (Lemma 2.1). -/
theorem aut_map_leftCenter (e : LeibnizEquiv R L L) :
    (leftCenter R L).map e.toLeibnizHom = leftCenter R L := by
  ext x
  rw [LeftLeibnizIdeal.mem_map_of_surjective e.surjective]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (aut_mem_leftCenter_iff e).mpr hy, fun hx ↦ ?_⟩
  exact ⟨e.symm x, (aut_mem_leftCenter_iff e).mp (by simpa using hx), e.apply_symm_apply x⟩

/-- An automorphism maps the right center onto itself (Lemma 2.1). -/
theorem aut_mem_rightCenter_iff (e : LeibnizEquiv R L L) {x : L} :
    e x ∈ rightCenter R L ↔ x ∈ rightCenter R L := by
  simp only [mem_rightCenter_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have h1 := h (e y)
    rw [← e.map_lie] at h1
    exact e.injective (h1.trans (map_zero e).symm)
  · rw [← e.apply_symm_apply y, ← e.map_lie, h (e.symm y), map_zero]

/-- Forward image of `rightCenter R L` under an automorphism equals `rightCenter R L`
(Lemma 2.1). -/
theorem aut_map_rightCenter (e : LeibnizEquiv R L L) :
    (rightCenter R L).map e.toLeibnizHom = rightCenter R L := by
  ext x
  rw [LeftLeibnizSubalgebra.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (aut_mem_rightCenter_iff e).mpr hy, fun hx ↦ ?_⟩
  exact ⟨e.symm x, (aut_mem_rightCenter_iff e).mp (by simpa using hx), e.apply_symm_apply x⟩

/-- An automorphism maps the two-sided center onto itself (Lemma 2.1). -/
theorem aut_mem_center_iff (e : LeibnizEquiv R L L) {x : L} :
    e x ∈ center R L ↔ x ∈ center R L := by
  simp only [mem_center_iff]
  exact and_congr (aut_mem_leftCenter_iff e) (aut_mem_rightCenter_iff e)

/-- Forward image of `center R L` under an automorphism equals `center R L` (Lemma 2.1). -/
theorem aut_map_center (e : LeibnizEquiv R L L) :
    (center R L).map e.toLeibnizHom = center R L := by
  ext x
  rw [LeftLeibnizIdeal.mem_map_of_surjective e.surjective]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (aut_mem_center_iff e).mpr hy, fun hx ↦ ?_⟩
  exact ⟨e.symm x, (aut_mem_center_iff e).mp (by simpa using hx), e.apply_symm_apply x⟩

/-- Every endomorphism maps the derived ideal into itself. -/
theorem end_map_derivedIdeal_le (f : LeibnizHom R L L) :
    (derivedIdeal R L).toSubmodule.map f.toLinearMap ≤ (derivedIdeal R L).toSubmodule := by
  rw [Submodule.map_le_iff_le_comap, derivedIdeal_toSubmodule, bracketSubmodule_le_iff]
  intro u _ v _
  change f ⁅u, v⁆ ∈ derivedIdeal R L
  rw [f.map_lie]
  exact lie_mem_derivedIdeal (f u) (f v)

/-- Every endomorphism sends elements of `derivedIdeal R L` into `derivedIdeal R L`. -/
theorem end_mem_derivedIdeal (f : LeibnizHom R L L) {x : L} (hx : x ∈ derivedIdeal R L) :
    f x ∈ derivedIdeal R L :=
  end_map_derivedIdeal_le f ⟨x, hx, rfl⟩

/-- An automorphism maps the derived ideal onto itself (Lemma 2.1). -/
theorem aut_mem_derivedIdeal_iff (e : LeibnizEquiv R L L) {x : L} :
    e x ∈ derivedIdeal R L ↔ x ∈ derivedIdeal R L := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ end_mem_derivedIdeal e.toLeibnizHom hx⟩
  simpa using end_mem_derivedIdeal e.symm.toLeibnizHom hx

/-- Forward image of `derivedIdeal R L` under an automorphism equals `derivedIdeal R L`
(Lemma 2.1). -/
theorem aut_map_derivedIdeal (e : LeibnizEquiv R L L) :
    (derivedIdeal R L).map e.toLeibnizHom = derivedIdeal R L := by
  ext x
  rw [LeftLeibnizIdeal.mem_map_of_surjective e.surjective]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (aut_mem_derivedIdeal_iff e).mpr hy, fun hx ↦ ?_⟩
  exact ⟨e.symm x, (aut_mem_derivedIdeal_iff e).mp (by simpa using hx), e.apply_symm_apply x⟩

/-- Every endomorphism maps every term of the lower central series into itself (Lemma 2.3). -/
theorem end_map_lowerCentralSeries_le (f : LeibnizHom R L L) (α : Ordinal.{v}) :
    (lowerCentralSeries R L α).map f.toLinearMap ≤ lowerCentralSeries R L α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [lowerCentralSeries_zero, Submodule.map_top]
    exact le_top
  | add_one β ih =>
    by_cases hβ0 : β = 0
    · subst hβ0
      rw [zero_add, lowerCentralSeries_one, Submodule.map_top]
      exact le_top
    · have hβ1 : 1 ≤ β := Order.one_le_iff_ne_zero.mpr hβ0
      rw [lowerCentralSeries_add_one hβ1, Submodule.map_le_iff_le_comap, bracketSubmodule_le_iff]
      intro u _ v hv
      change f ⁅u, v⁆ ∈ bracketSubmodule R L ⊤ (lowerCentralSeries R L β)
      rw [f.map_lie]
      exact lie_mem_bracketSubmodule Submodule.mem_top (ih ⟨v, hv, rfl⟩)
  | limit o ho ih =>
    rw [lowerCentralSeries_def, lowerDCentralSeries_limit L (adSubalgebra R L) ho,
      Submodule.map_le_iff_le_comap, Submodule.comap_iInf]
    refine @le_iInf (Submodule R L) _ _ _ _ fun μ ↦ ?_
    rw [← Submodule.map_le_iff_le_comap]
    have hle : (⨅ ν : Set.Iio o, lowerCentralSeries R L ν.1) ≤ lowerCentralSeries R L μ.1 :=
      iInf_le (fun ν : Set.Iio o ↦ lowerCentralSeries R L ν.1) μ
    exact (Submodule.map_mono hle).trans (ih μ.1 μ.2)

end CharacteristicInvariance

section Hypercenters

/-- The lower hypercenter `γ_∞(L) = ⋂_α γ_α(L)` of a left Leibniz algebra. -/
noncomputable def lowerHypercenter (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] : Submodule R L :=
  ⨅ α : Ordinal.{v}, lowerCentralSeries R L α

/-- Every endomorphism maps the lower hypercenter `γ_∞(L)` into itself (Lemma 2.3). -/
theorem end_map_lowerHypercenter_le {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (f : LeibnizHom R L L) :
    (lowerHypercenter R L).map f.toLinearMap ≤ lowerHypercenter R L := by
  rw [lowerHypercenter, Submodule.map_le_iff_le_comap, Submodule.comap_iInf]
  refine @le_iInf (Submodule R L) _ _ _ _ fun α ↦ ?_
  rw [← Submodule.map_le_iff_le_comap]
  have hle : lowerHypercenter R L ≤ lowerCentralSeries R L α :=
    iInf_le (fun ν : Ordinal.{v} ↦ lowerCentralSeries R L ν) α
  exact (Submodule.map_mono hle).trans (end_map_lowerCentralSeries_le f α)

/-- Every automorphism preserves every term of the lower central series (Corollary 2.2). -/
theorem aut_map_lowerCentralSeries {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (e : LeibnizEquiv R L L) (α : Ordinal.{v}) :
    (lowerCentralSeries R L α).map e.toLinearMap = lowerCentralSeries R L α := by
  refine le_antisymm (end_map_lowerCentralSeries_le e.toLeibnizHom α) fun x hx ↦ ?_
  refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  exact end_map_lowerCentralSeries_le e.symm.toLeibnizHom α ⟨x, hx, rfl⟩

/-- Every automorphism preserves the lower hypercenter `γ_∞(L)` (Corollary 2.2). -/
theorem aut_map_lowerHypercenter {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (e : LeibnizEquiv R L L) :
    (lowerHypercenter R L).map e.toLinearMap = lowerHypercenter R L := by
  refine le_antisymm (end_map_lowerHypercenter_le e.toLeibnizHom) fun x hx ↦ ?_
  refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  exact end_map_lowerHypercenter_le e.symm.toLeibnizHom ⟨x, hx, rfl⟩

/-- Every automorphism preserves every term of the upper central series (Corollary 2.2). -/
theorem aut_mem_upperCentralSeries_iff {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (e : LeibnizEquiv R L L) (α : Ordinal.{v}) {x : L} :
    e x ∈ upperCentralSeries R L α ↔ x ∈ upperCentralSeries R L α := by
  induction α using Ordinal.limitRecOn generalizing x with
  | zero =>
    simp only [upperCentralSeries_zero, LeftLeibnizIdeal.mem_bot]
    exact e.map_eq_zero_iff
  | add_one β ih =>
    simp only [mem_upperCentralSeries_add_one_iff]
    refine and_congr ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩ ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · have h1 := h (e y)
      rw [← e.map_lie, ih] at h1
      exact h1
    · rw [← e.apply_symm_apply y, ← e.map_lie, ih]
      exact h (e.symm y)
    · have h1 := h (e y)
      rw [← e.map_lie, ih] at h1
      exact h1
    · rw [← e.apply_symm_apply y, ← e.map_lie, ih]
      exact h (e.symm y)
  | limit o ho ih =>
    simp only [upperCentralSeries_def, ← LeftLeibnizIdeal.mem_toSubmodule,
      mem_upperDCentralSeries_limit_iff L (adSubalgebra R L) le_rfl ho]
    exact exists_congr fun μ ↦ and_congr_right fun hμ ↦ ih μ hμ

/-- Forward image of `upperCentralSeries R L α` under an automorphism equals
`upperCentralSeries R L α` (Corollary 2.2). -/
theorem aut_map_upperCentralSeries {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (e : LeibnizEquiv R L L) (α : Ordinal.{v}) :
    (upperCentralSeries R L α).map e.toLeibnizHom = upperCentralSeries R L α := by
  ext x
  rw [LeftLeibnizIdeal.mem_map_of_surjective e.surjective]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (aut_mem_upperCentralSeries_iff e α).mpr hy, fun hx ↦ ?_⟩
  exact ⟨e.symm x, (aut_mem_upperCentralSeries_iff e α).mp (by simpa using hx),
    e.apply_symm_apply x⟩

/-- The upper hypercenter `ζ_∞(L)` of a left Leibniz algebra. -/
noncomputable def upperHypercenter (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] : LeftLeibnizIdeal R L :=
  upperDHypercenter L (adSubalgebra R L) le_rfl

/-- Forward image of `upperHypercenter R L` under an automorphism equals `upperHypercenter R L`
(Corollary 2.2). -/
theorem aut_map_upperHypercenter {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (e : LeibnizEquiv R L L) :
    (upperHypercenter R L).map e.toLeibnizHom = upperHypercenter R L :=
  aut_map_upperCentralSeries e _

end Hypercenters

section SumBracket

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Finite sums distribute out of the left argument of a left Leibniz bracket. -/
theorem finset_sum_lie {ι : Type*} (s : Finset ι) (f : ι → L) (y : L) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, LeftLeibnizRing.add_lie, ih]

/-- Finite sums distribute out of the right argument of a left Leibniz bracket. -/
theorem lie_finset_sum {ι : Type*} (x : L) (s : Finset ι) (f : ι → L) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, LeftLeibnizRing.lie_add, ih]

end SumBracket

/-! ### Finite-Dimensional Cyclic Leibniz Algebras and Type Classification -/

section CyclicBasis

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- A finite-dimensional basis `b : Module.Basis (Fin n) F L` (`1 ≤ n`) is a *cyclic Leibniz basis*
with structure constants `α : Fin n → F` if `α 0 = 0`, `⁅b 0, b i⁆ = b (i + 1)` for `i + 1 < n`,
and `⁅b 0, b (n - 1)⁆ = ∑ j, α j • b j`. -/
structure IsCyclicLeibnizBasis {n : ℕ} (b : Module.Basis (Fin n) F L) (α : Fin n → F) : Prop where
  /-- Dimension `n` is at least `1`. -/
  hn : 1 ≤ n
  /-- Coefficient of the generator `b 0` in `⁅b 0, b (n - 1)⁆` vanishes. -/
  hα0 : α ⟨0, hn⟩ = 0
  /-- Iterative bracket generation `⁅b 0, b i⁆ = b (i + 1)` for `i + 1 < n`. -/
  step : ∀ (i : ℕ) (hi : i + 1 < n), ⁅b ⟨0, hn⟩, b ⟨i, Nat.lt_of_succ_lt hi⟩⁆ = b ⟨i + 1, hi⟩
  /-- Terminal bracket relation `⁅b 0, b (n - 1)⁆ = ∑ j, α j • b j`. -/
  last : ⁅b ⟨0, hn⟩, b ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩⁆ = ∑ j : Fin n, α j • b j

/-- A cyclic Leibniz basis is of **type (I)** when `⁅b 0, b (n - 1)⁆ = 0`, i.e., `α = 0`. -/
@[expose] def IsTypeI {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (_ : IsCyclicLeibnizBasis b α) : Prop :=
  ∀ j : Fin n, α j = 0

/-- A cyclic Leibniz basis is of **type (II)** when the coefficient `α 1` of `b 1 = ⁅b 0, b 0⁆`
in `⁅b 0, b (n - 1)⁆` is nonzero (in particular `2 ≤ n`). -/
@[expose] def IsTypeII {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (_ : IsCyclicLeibnizBasis b α) : Prop :=
  ∃ h2 : 1 < n, α ⟨1, h2⟩ ≠ 0

/-- A cyclic Leibniz basis is of **type (III)** when `α 1 = 0` and there is a minimal index
`t ≥ 2` (corresponding to `a_{t+1}` with `t + 1 ≥ 3`) such that `α t ≠ 0`. -/
@[expose] def IsTypeIII {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (_ : IsCyclicLeibnizBasis b α) : Prop :=
  ∃ t : Fin n, 2 ≤ (t : ℕ) ∧ (∀ j : Fin n, (j : ℕ) < t → α j = 0) ∧ α t ≠ 0

/-- Every finite-dimensional cyclic Leibniz algebra belongs to one of types (I), (II), or
(III). -/
theorem cyclicLeibniz_trichotomy {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (h : IsCyclicLeibnizBasis b α) :
    IsTypeI h ∨ IsTypeII h ∨ IsTypeIII h := by
  by_cases hI : ∀ j : Fin n, α j = 0
  · exact Or.inl hI
  · push Not at hI
    obtain ⟨j₀, hj₀⟩ := hI
    by_cases hlt : (j₀ : ℕ) < 1
    · have heq : j₀ = ⟨0, h.hn⟩ := Fin.ext (by dsimp; omega)
      exact absurd (heq ▸ h.hα0) hj₀
    · have hj₀_pos : 1 ≤ (j₀ : ℕ) := by omega
      have hn2 : 1 < n := lt_of_le_of_lt hj₀_pos j₀.2
      by_cases hII : α ⟨1, hn2⟩ ≠ 0
      · exact Or.inr (Or.inl ⟨hn2, hII⟩)
      · push Not at hII
        classical
        let P : ℕ → Prop := fun k ↦ ∃ hk : k < n, α ⟨k, hk⟩ ≠ 0
        have hex : ∃ k, P k := ⟨j₀.1, j₀.2, hj₀⟩
        let t := Nat.find hex
        have ht_spec : P t := Nat.find_spec hex
        obtain ⟨ht_lt, ht_ne⟩ := ht_spec
        have ht_ge2 : 2 ≤ t := by
          by_contra hlt2
          rcases Nat.lt_succ_iff.mp (Nat.not_le.mp hlt2) with ht1
          rcases Nat.eq_zero_or_pos t with ht0 | htpos
          · exact ht_ne ((Fin.ext ht0 : (⟨t, ht_lt⟩ : Fin n) = ⟨0, h.hn⟩) ▸ h.hα0)
          · have ht_eq1 : t = 1 := le_antisymm ht1 htpos
            exact ht_ne ((Fin.ext ht_eq1 : (⟨t, ht_lt⟩ : Fin n) = ⟨1, hn2⟩) ▸ hII)
        refine Or.inr (Or.inr ⟨⟨t, ht_lt⟩, ht_ge2, fun j hj ↦ ?_, ht_ne⟩)
        by_contra hja
        exact Nat.find_min hex hj ⟨j.2, hja⟩

namespace IsCyclicLeibnizBasis

variable {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}

/-- For every `i ≥ 1`, the basis vector `b i` lies in `derivedIdeal F L`. -/
theorem basis_mem_derivedIdeal (h : IsCyclicLeibnizBasis b α) {i : Fin n} (hi : 0 < (i : ℕ)) :
    b i ∈ derivedIdeal F L := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi
  have hk_lt : k + 1 < n := by omega
  have heq : i = ⟨k + 1, hk_lt⟩ := Fin.ext (by omega)
  rw [heq, ← h.step k hk_lt]
  exact lie_mem_derivedIdeal _ _

private lemma basis_succ_lie_eq_zero (h : IsCyclicLeibnizBasis b α) :
    ∀ (k : ℕ) (hk : k + 1 < n) (y : L), ⁅b ⟨k + 1, hk⟩, y⁆ = 0
  | 0, hk, y => by
    rw [← h.step 0 hk]
    exact LeftLeibnizRing.lie_self_lie (b ⟨0, h.hn⟩) y
  | k + 1, hk, y => by
    have ih1 := basis_succ_lie_eq_zero h k (Nat.lt_of_succ_lt hk) y
    have ih2 := basis_succ_lie_eq_zero h k (Nat.lt_of_succ_lt hk) ⁅b ⟨0, h.hn⟩, y⁆
    have hleib := leibniz_lie (b ⟨0, h.hn⟩) (b ⟨k + 1, Nat.lt_of_succ_lt hk⟩) y
    rw [← h.step (k + 1) hk]
    exact add_right_cancel (b := ⁅b ⟨k + 1, Nat.lt_of_succ_lt hk⟩, ⁅b ⟨0, h.hn⟩, y⁆⁆)
      (by rw [zero_add, ← hleib, ih1, LeftLeibnizRing.lie_zero, ih2])

/-- Left multiplication by any `b i` with `0 < i` vanishes identically on `L`. -/
theorem basis_lie_eq_zero (h : IsCyclicLeibnizBasis b α) {i : Fin n} (hi : 0 < (i : ℕ)) (y : L) :
    ⁅b i, y⁆ = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi
  have hk_lt : k + 1 < n := by omega
  have heq : i = ⟨k + 1, hk_lt⟩ := Fin.ext (by omega)
  rw [heq]
  exact basis_succ_lie_eq_zero h k hk_lt y

/-- Every basis vector `b i` with `0 < i` lies in `leftCenter F L`. -/
theorem basis_mem_leftCenter (h : IsCyclicLeibnizBasis b α) {i : Fin n} (hi : 0 < (i : ℕ)) :
    b i ∈ leftCenter F L :=
  fun y ↦ basis_lie_eq_zero h hi y

/-- The derived ideal `[L, L]` equals the linear span of `{b i | 0 < (i : ℕ)}`. -/
theorem derivedIdeal_eq_span (h : IsCyclicLeibnizBasis b α) :
    (derivedIdeal F L).toSubmodule =
      Submodule.span F {x : L | ∃ i : Fin n, 0 < (i : ℕ) ∧ b i = x} := by
  refine le_antisymm ?_ ?_
  · rw [derivedIdeal_toSubmodule, bracketSubmodule_le_iff]
    intro x _ y _
    rw [← b.sum_repr x, ← b.sum_repr y, finset_sum_lie]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [LeftLeibnizAlgebra.smul_lie, lie_finset_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
    rw [LeftLeibnizAlgebra.lie_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
      rw [hi_eq]
      by_cases hj_last : (j : ℕ) + 1 < n
      · have hj_eq : j = ⟨j.1, Nat.lt_of_succ_lt hj_last⟩ := Fin.ext rfl
        rw [hj_eq, h.step j.1 hj_last]
        exact Submodule.subset_span ⟨⟨j.1 + 1, hj_last⟩, Nat.succ_pos _, rfl⟩
      · have hj_eq : j = ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ :=
          Fin.ext (by dsimp; have := j.2; omega)
        rw [hj_eq, h.last]
        refine Submodule.sum_mem _ fun k _ ↦ ?_
        by_cases hk0 : (k : ℕ) = 0
        · have hk_eq : k = ⟨0, h.hn⟩ := Fin.ext hk0
          rw [hk_eq, h.hα0, zero_smul]
          exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨k, Nat.pos_of_ne_zero hk0, rfl⟩)
    · rw [basis_lie_eq_zero h (Nat.pos_of_ne_zero hi0)]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact basis_mem_derivedIdeal h hi

/-- Left multiplication by any element of `derivedIdeal F L` vanishes identically on `L`. -/
theorem derivedIdeal_lie_eq_zero (h : IsCyclicLeibnizBasis b α)
    {u : L} (hu : u ∈ derivedIdeal F L) (y : L) :
    ⁅u, y⁆ = 0 := by
  rw [← LeftLeibnizIdeal.mem_toSubmodule, derivedIdeal_eq_span h] at hu
  induction hu using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨i, hi, rfl⟩ := hmem
    exact basis_lie_eq_zero h hi y
  | zero => simp
  | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie, ha, hb, add_zero]
  | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie, ha, smul_zero]

/-- An element `x : L` belongs to `derivedIdeal F L` iff its `0`-th coordinate in basis `b`
is `0`. -/
theorem mem_derivedIdeal_iff (h : IsCyclicLeibnizBasis b α) {x : L} :
    x ∈ derivedIdeal F L ↔ b.repr x ⟨0, h.hn⟩ = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx0 ↦ ?_⟩
  · rw [← LeftLeibnizIdeal.mem_toSubmodule, derivedIdeal_eq_span h] at hx
    induction hx using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨i, hi, rfl⟩ := hmem
      rw [Module.Basis.repr_self]
      have hne : (⟨0, h.hn⟩ : Fin n) ≠ i :=
        Fin.ne_of_val_ne (show (0 : ℕ) ≠ (i : ℕ) by omega)
      exact Finsupp.single_eq_of_ne hne
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  · rw [← b.sum_repr x, ← LeftLeibnizIdeal.mem_toSubmodule, derivedIdeal_eq_span h]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
      rw [hi_eq, hx0, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, Nat.pos_of_ne_zero hi0, rfl⟩)

/-- Every element `x : L` decomposes uniquely as `γ • b 0 + u` with `γ = b.repr x 0` and
`u ∈ derivedIdeal F L`. -/
theorem eq_smul_fst_add_derived (h : IsCyclicLeibnizBasis b α) (x : L) :
    ∃ u ∈ derivedIdeal F L, x = b.repr x ⟨0, h.hn⟩ • b ⟨0, h.hn⟩ + u := by
  refine ⟨x - b.repr x ⟨0, h.hn⟩ • b ⟨0, h.hn⟩, ?_, (add_sub_cancel _ _).symm⟩
  rw [mem_derivedIdeal_iff h, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_self]

/-- Uniqueness of the decomposition `x = γ • b 0 + u` with `u ∈ derivedIdeal F L`. -/
theorem unique_fst_add_derived (h : IsCyclicLeibnizBasis b α) {γ₁ γ₂ : F} {u₁ u₂ : L}
    (hu₁ : u₁ ∈ derivedIdeal F L) (hu₂ : u₂ ∈ derivedIdeal F L)
    (heq : γ₁ • b ⟨0, h.hn⟩ + u₁ = γ₂ • b ⟨0, h.hn⟩ + u₂) :
    γ₁ = γ₂ ∧ u₁ = u₂ := by
  have hdiff : (γ₁ - γ₂) • b ⟨0, h.hn⟩ = u₂ - u₁ := by
    calc (γ₁ - γ₂) • b ⟨0, h.hn⟩ = γ₁ • b ⟨0, h.hn⟩ - γ₂ • b ⟨0, h.hn⟩ := sub_smul _ _ _
      _ = u₂ - u₁ := sub_eq_sub_iff_add_eq_add.mpr (by
        calc γ₁ • b ⟨0, h.hn⟩ + u₁ = γ₂ • b ⟨0, h.hn⟩ + u₂ := heq
          _ = u₂ + γ₂ • b ⟨0, h.hn⟩ := add_comm _ _)
  have hmem : (γ₁ - γ₂) • b ⟨0, h.hn⟩ ∈ derivedIdeal F L := by
    rw [hdiff]; exact Submodule.sub_mem _ hu₂ hu₁
  rw [mem_derivedIdeal_iff h, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at hmem
  subst hmem
  simp only [sub_self, zero_smul] at hdiff
  exact ⟨rfl, (sub_eq_zero.mp hdiff.symm).symm⟩

/-- Any `F`-linear map `f : L →ₗ[F] L` satisfying `f ⁅b 0, b i⁆ = ⁅f (b 0), f (b i)⁆` for all
`i : Fin n` and `f (b i) ∈ derivedIdeal F L` for all `i > 0` is a `LeibnizHom F L L`. -/
@[expose] def mkLeibnizHomOfBasis (h : IsCyclicLeibnizBasis b α) (f : L →ₗ[F] L)
    (h_tail : ∀ i : Fin n, 0 < (i : ℕ) → f (b i) ∈ derivedIdeal F L)
    (h_gen : ∀ i : Fin n, f ⁅b ⟨0, h.hn⟩, b i⁆ = ⁅f (b ⟨0, h.hn⟩), f (b i)⁆) :
    LeibnizHom F L L where
  toLinearMap := f
  map_lie' x y := by
    change f ⁅x, y⁆ = ⁅f x, f y⁆
    rw [← b.sum_repr x, ← b.sum_repr y, finset_sum_lie, map_sum, map_sum, finset_sum_lie]
    refine Finset.sum_congr (ι := Fin n) (M := L) rfl fun i _ ↦ ?_
    rw [LeftLeibnizAlgebra.smul_lie, map_smul, map_smul, LeftLeibnizAlgebra.smul_lie,
      lie_finset_sum, map_sum, map_sum, lie_finset_sum]
    refine congrArg (b.repr x i • ·) (Finset.sum_congr (ι := Fin n) (M := L) rfl fun j _ ↦ ?_)
    rw [LeftLeibnizAlgebra.lie_smul, map_smul, map_smul, LeftLeibnizAlgebra.lie_smul]
    refine congrArg (b.repr y j • ·) ?_
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
      rw [hi_eq, h_gen j]
    · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
      rw [basis_lie_eq_zero h hi_pos, map_zero, derivedIdeal_lie_eq_zero h (h_tail i hi_pos)]

end IsCyclicLeibnizBasis

end CyclicBasis

/-! ### Concrete Model of Cyclic Left Leibniz Algebras (Non-Vacuity) -/

section ConcreteModel

/-- Carrier type `Fin n → F` for the concrete cyclic left Leibniz algebra model of dimension `n`. -/
abbrev CyclicLeibnizModel (F : Type u) (n : ℕ) (_ : 1 ≤ n) (_ : Fin n → F) : Type u :=
  Fin n → F

namespace CyclicLeibnizModel

variable {F : Type u} [Field F] {n : ℕ} {hn : 1 ≤ n} {α : Fin n → F}

/-- Left multiplication of `e_0` on the `i`-th basis vector in `CyclicLeibnizModel`. -/
@[expose] def stepVec (n : ℕ) (α : Fin n → F) (i : Fin n) : Fin n → F :=
  if hi : (i : ℕ) + 1 < n then Pi.single ⟨i + 1, hi⟩ 1 else α

private lemma stepVec_zero (hα0 : α ⟨0, hn⟩ = 0) (i : Fin n) :
    stepVec n α i ⟨0, hn⟩ = 0 := by
  unfold stepVec
  split_ifs with hi
  · exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp)) 1
  · exact hα0

/-- Bracket on `CyclicLeibnizModel F n hn α` defined by
`⁅x, y⁆ = x 0 • ∑ i, y i • stepVec n α i`. -/
@[expose] def bracketAux (x y : CyclicLeibnizModel F n hn α) : CyclicLeibnizModel F n hn α :=
  (x ⟨0, hn⟩) • ∑ i : Fin n, (y i) • stepVec n α i

/-- Bracket instance on `CyclicLeibnizModel F n hn α`. -/
scoped instance instBracket :
    Bracket (CyclicLeibnizModel F n hn α) (CyclicLeibnizModel F n hn α) :=
  ⟨bracketAux⟩

private lemma bracket_apply_zero (hα0 : α ⟨0, hn⟩ = 0) (x y : CyclicLeibnizModel F n hn α) :
    (⁅x, y⁆ : CyclicLeibnizModel F n hn α) ⟨0, hn⟩ = 0 := by
  change (bracketAux x y) ⟨0, hn⟩ = 0
  simp [bracketAux, stepVec_zero hα0]

/-- `CyclicLeibnizModel F n hn α` is a left Leibniz ring whenever `α 0 = 0`. -/
@[expose, instance_reducible]
def toLeftLeibnizRing (hα0 : α ⟨0, hn⟩ = 0) : LeftLeibnizRing (CyclicLeibnizModel F n hn α) where
  toAddCommGroup := Pi.addCommGroup
  toBracket := instBracket
  add_lie x y z := by
    change bracketAux (x + y) z = bracketAux x z + bracketAux y z
    simp [bracketAux, add_smul]
  lie_add x y z := by
    change bracketAux x (y + z) = bracketAux x y + bracketAux x z
    simp [bracketAux, add_smul, Finset.sum_add_distrib, smul_add]
  leibniz_lie x y z := by
    have hxy0 : (⁅x, y⁆ : CyclicLeibnizModel F n hn α) ⟨0, hn⟩ = 0 :=
      bracket_apply_zero hα0 x y
    have h1 : ⁅⁅x, y⁆, z⁆ = (0 : CyclicLeibnizModel F n hn α) := by
      change bracketAux ⁅x, y⁆ z = 0
      simp [bracketAux, hxy0]
    rw [h1, zero_add]
    change bracketAux x (bracketAux y z) = bracketAux y (bracketAux x z)
    ext k
    simp only [bracketAux, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- `CyclicLeibnizModel F n hn α` is a left Leibniz `F`-algebra whenever `α 0 = 0`. -/
@[expose, instance_reducible]
def toLeftLeibnizAlgebra (hα0 : α ⟨0, hn⟩ = 0) :
    @LeftLeibnizAlgebra F (CyclicLeibnizModel F n hn α) _
      (@CyclicLeibnizModel.toLeftLeibnizRing F _ n hn α hα0) := by
  let : LeftLeibnizRing (CyclicLeibnizModel F n hn α) :=
    CyclicLeibnizModel.toLeftLeibnizRing hα0
  exact
    { toModule := Pi.Function.module (Fin n) F F
      smul_lie := fun r x y ↦ by
        change bracketAux (r • x) y = r • bracketAux x y
        simp [bracketAux, smul_smul]
      lie_smul := fun r x y ↦ by
        change bracketAux x (r • y) = r • bracketAux x y
        simp only [bracketAux, Pi.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, smul_comm (x ⟨0, hn⟩) r] }

/-- The standard basis `Pi.basisFun F (Fin n)` of `CyclicLeibnizModel F n hn α` is a cyclic
Leibniz basis with parameter vector `α`. -/
theorem standardBasis_isCyclicLeibnizBasis (hα0 : α ⟨0, hn⟩ = 0) :
    let := @CyclicLeibnizModel.toLeftLeibnizRing F _ n hn α hα0
    let := @CyclicLeibnizModel.toLeftLeibnizAlgebra F _ n hn α hα0
    IsCyclicLeibnizBasis
      (Pi.basisFun F (Fin n) :
        Module.Basis (Fin n) F (CyclicLeibnizModel F n hn α)) α := by
  let := @CyclicLeibnizModel.toLeftLeibnizRing F _ n hn α hα0
  let := @CyclicLeibnizModel.toLeftLeibnizAlgebra F _ n hn α hα0
  refine ⟨hn, hα0, fun i hi ↦ ?_, ?_⟩
  · rw [Pi.basisFun_apply, Pi.basisFun_apply, Pi.basisFun_apply]
    change bracketAux (Pi.single ⟨0, hn⟩ (1 : F))
      (Pi.single ⟨i, Nat.lt_of_succ_lt hi⟩ (1 : F)) = Pi.single ⟨i + 1, hi⟩ (1 : F)
    simp only [bracketAux, Pi.single_eq_same, one_smul]
    rw [Finset.sum_eq_single ⟨i, Nat.lt_of_succ_lt hi⟩]
    · simp [stepVec, hi]
    · intro c _ hc
      simp [Pi.single_eq_of_ne hc]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [Pi.basisFun_apply]
    change bracketAux (Pi.single ⟨0, hn⟩ (1 : F))
      (Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (1 : F)) =
      ∑ j : Fin n, α j • Pi.single j (1 : F)
    have hnot : ¬ ((n - 1 : ℕ) + 1 < n) := by omega
    ext k
    simp only [bracketAux, Pi.single_eq_same, one_smul, Finset.sum_apply]
    rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
    · simp [stepVec, hnot, Pi.single_apply]
    · intro c _ hc
      simp [Pi.single_eq_of_ne hc]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

end CyclicLeibnizModel

end ConcreteModel

/-! ### Zero-Square Ideal of Endomorphisms (Lemma 2.4) -/

/-- The subset `S` of endomorphisms `f : LeibnizHom F L L` whose image lies in
`derivedIdeal F L`. -/
@[expose] def zeroSquareEndSet (F : Type u) (L : Type v) [Field F] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra F L] : Set (LeibnizHom F L L) :=
  {f : LeibnizHom F L L | ∀ x : L, f x ∈ derivedIdeal F L}

section ZeroSquareIdeal

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
variable {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}

/-- An endomorphism maps all of `L` into `derivedIdeal F L` iff `f ^ 2 = 0` (Lemma 2.4). -/
theorem mem_zeroSquareEndSet_iff (h : IsCyclicLeibnizBasis b α) {f : LeibnizHom F L L} :
    f ∈ zeroSquareEndSet F L ↔ f ^ 2 = 0 := by
  constructor
  · intro hf
    have h_on_derived : ∀ y ∈ derivedIdeal F L, f y = 0 := by
      intro y hy
      rw [← LeftLeibnizIdeal.mem_toSubmodule, IsCyclicLeibnizBasis.derivedIdeal_eq_span h] at hy
      induction hy using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨i, hi, rfl⟩ := hmem
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi
        have hk_lt : k + 1 < n := by omega
        have heq : i = ⟨k + 1, hk_lt⟩ := Fin.ext (by omega)
        rw [heq, ← h.step k hk_lt, f.map_lie]
        exact IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h (hf _) _
      | zero => exact map_zero f
      | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul r _ _ ha => rw [map_smul, ha, smul_zero]
    ext x
    rw [sq, leibnizHom_mul_apply, LeibnizHom.zero_apply]
    exact h_on_derived (f x) (hf x)
  · intro hf2
    obtain ⟨u, hu, hfa0⟩ := IsCyclicLeibnizBasis.eq_smul_fst_add_derived h (f (b ⟨0, h.hn⟩))
    set γ := b.repr (f (b ⟨0, h.hn⟩)) ⟨0, h.hn⟩
    have h0 : f (f (b ⟨0, h.hn⟩)) = 0 := by
      have := DFunLike.congr_fun hf2 (b ⟨0, h.hn⟩)
      simpa [sq] using this
    rw [hfa0, map_add, map_smul, hfa0, smul_add, smul_smul, add_assoc] at h0
    have hmem_der : γ • u + f u ∈ derivedIdeal F L :=
      Submodule.add_mem _ (Submodule.smul_mem _ γ hu) (end_mem_derivedIdeal f hu)
    have h0' : (γ * γ) • b ⟨0, h.hn⟩ + (γ • u + f u) = (0 : F) • b ⟨0, h.hn⟩ + 0 := by
      simpa using h0
    have huniq := IsCyclicLeibnizBasis.unique_fst_add_derived h hmem_der
      (zero_mem (derivedIdeal F L)) h0'
    have hγ0 : γ = 0 := mul_self_eq_zero.mp huniq.1
    intro x
    rw [← b.sum_repr x, map_sum, ← LeftLeibnizIdeal.mem_toSubmodule]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
      rw [hi_eq, hfa0, hγ0, zero_smul, zero_add]
      exact hu
    · exact end_mem_derivedIdeal f
        (IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (Nat.pos_of_ne_zero hi0))

/-- `zeroSquareEndSet F L` is closed under left multiplication by any endomorphism (Lemma 2.4). -/
theorem zeroSquareEndSet_mul_left {f : LeibnizHom F L L} (hf : f ∈ zeroSquareEndSet F L)
    (g : LeibnizHom F L L) : g * f ∈ zeroSquareEndSet F L :=
  fun x ↦ end_mem_derivedIdeal g (hf x)

/-- `zeroSquareEndSet F L` is closed under right multiplication by any endomorphism (Lemma 2.4). -/
theorem zeroSquareEndSet_mul_right {f : LeibnizHom F L L} (hf : f ∈ zeroSquareEndSet F L)
    (g : LeibnizHom F L L) : f * g ∈ zeroSquareEndSet F L :=
  fun x ↦ hf (g x)

/-- Any two elements of `zeroSquareEndSet F L` have zero product (Lemma 2.4). -/
theorem zeroSquareEndSet_mul_eq_zero (h : IsCyclicLeibnizBasis b α) {f g : LeibnizHom F L L}
    (hf : f ∈ zeroSquareEndSet F L) (hg : g ∈ zeroSquareEndSet F L) :
    f * g = 0 := by
  ext x
  have h_on_der : ∀ y ∈ derivedIdeal F L, f y = 0 := by
    intro y hy
    rw [← LeftLeibnizIdeal.mem_toSubmodule, IsCyclicLeibnizBasis.derivedIdeal_eq_span h] at hy
    induction hy using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨i, hi, rfl⟩ := hmem
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi
      have hk_lt : k + 1 < n := by omega
      have heq : i = ⟨k + 1, hk_lt⟩ := Fin.ext (by omega)
      rw [heq, ← h.step k hk_lt, f.map_lie]
      exact IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h (hf _) _
    | zero => exact map_zero f
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r _ _ ha => rw [map_smul, ha, smul_zero]
  exact h_on_der (g x) (hg x)

end ZeroSquareIdeal

/-! ### Normal Subgroup of Unit-Shift Automorphisms (Lemma 2.9) -/

section UnitShiftSubgroup

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
variable {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F} (h : IsCyclicLeibnizBasis b α)

/-- Leading coordinate `b.repr (f (b 0)) 0` of any automorphism `f` is nonzero (Lemma 2.9). -/
theorem aut_leadCoeff_ne_zero (f : LeibnizEquiv F L L) :
    b.repr (f (b ⟨0, h.hn⟩)) ⟨0, h.hn⟩ ≠ 0 := by
  intro h0
  have hf_in : f.toLeibnizHom ∈ zeroSquareEndSet F L := by
    intro x
    rw [← b.sum_repr x, map_sum, ← LeftLeibnizIdeal.mem_toSubmodule]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
      rw [hi_eq]
      exact (IsCyclicLeibnizBasis.mem_derivedIdeal_iff h).mpr h0
    · exact end_mem_derivedIdeal f.toLeibnizHom
        (IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (Nat.pos_of_ne_zero hi0))
  have hf2 : f.toLeibnizHom ^ 2 = 0 := (mem_zeroSquareEndSet_iff h).mp hf_in
  have h1 : f (f (b ⟨0, h.hn⟩)) = 0 := by
    have := DFunLike.congr_fun hf2 (b ⟨0, h.hn⟩)
    simpa [sq] using this
  have hb0 : b ⟨0, h.hn⟩ = 0 := f.injective (f.injective (by simpa using h1))
  exact b.ne_zero ⟨0, h.hn⟩ hb0

/-- Multiplicative homomorphism `ϑ : Aut(L) →* Fˣ` extracting the leading coefficient of `f (b 0)`
(Lemma 2.9). -/
@[expose] noncomputable def leadCoeffHom : LeibnizEquiv F L L →* Fˣ where
  toFun f := Units.mk0 (b.repr (f (b ⟨0, h.hn⟩)) ⟨0, h.hn⟩) (aut_leadCoeff_ne_zero h f)
  map_one' := by
    ext
    simp
  map_mul' f g := by
    ext
    simp only [Units.val_mk0, Units.val_mul, leibnizEquiv_mul_apply]
    obtain ⟨u, hu, hgu⟩ := IsCyclicLeibnizBasis.eq_smul_fst_add_derived h (g (b ⟨0, h.hn⟩))
    have hu0 : b.repr u ⟨0, h.hn⟩ = 0 := (IsCyclicLeibnizBasis.mem_derivedIdeal_iff h).mp hu
    have hfu : b.repr (f u) ⟨0, h.hn⟩ = 0 :=
      (IsCyclicLeibnizBasis.mem_derivedIdeal_iff h).mp (end_mem_derivedIdeal f.toLeibnizHom hu)
    rw [hgu]
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, hu0,
      hfu, add_zero]
    ring

@[simp] theorem leadCoeffHom_apply_val (f : LeibnizEquiv F L L) :
    ((leadCoeffHom h f : Fˣ) : F) = b.repr (f (b ⟨0, h.hn⟩)) ⟨0, h.hn⟩ := rfl

/-- The subgroup `U` of automorphisms `f` satisfying `f (b 0) - b 0 ∈ [L, L]` (Lemma 2.9). -/
@[expose] def unitShiftSubgroup : Subgroup (LeibnizEquiv F L L) where
  carrier := {f : LeibnizEquiv F L L | f (b ⟨0, h.hn⟩) - b ⟨0, h.hn⟩ ∈ derivedIdeal F L}
  one_mem' := by simp
  mul_mem' {f g} hf hg := by
    change f (g (b ⟨0, h.hn⟩)) - b ⟨0, h.hn⟩ ∈ derivedIdeal F L
    have h1 : f (g (b ⟨0, h.hn⟩)) - b ⟨0, h.hn⟩ =
        f (g (b ⟨0, h.hn⟩) - b ⟨0, h.hn⟩) + (f (b ⟨0, h.hn⟩) - b ⟨0, h.hn⟩) := by
      rw [map_sub]; abel
    rw [h1]
    exact Submodule.add_mem _ (end_mem_derivedIdeal f.toLeibnizHom hg) hf
  inv_mem' {f} hf := by
    change f.symm (b ⟨0, h.hn⟩) - b ⟨0, h.hn⟩ ∈ derivedIdeal F L
    have h1 : f (f.symm (b ⟨0, h.hn⟩) - b ⟨0, h.hn⟩) = -(f (b ⟨0, h.hn⟩) - b ⟨0, h.hn⟩) := by
      rw [map_sub, f.apply_symm_apply]; abel
    rw [← aut_mem_derivedIdeal_iff f, h1]
    exact Submodule.neg_mem _ hf

/-- `unitShiftSubgroup h` is the kernel of `leadCoeffHom h` (Lemma 2.9). -/
theorem unitShiftSubgroup_eq_ker : unitShiftSubgroup h = (leadCoeffHom h).ker := by
  ext f
  rw [MonoidHom.mem_ker, Units.ext_iff, leadCoeffHom_apply_val, Units.val_one]
  change f (b ⟨0, h.hn⟩) - b ⟨0, h.hn⟩ ∈ derivedIdeal F L ↔
    (b.repr (f (b ⟨0, h.hn⟩))) ⟨0, h.hn⟩ = 1
  rw [IsCyclicLeibnizBasis.mem_derivedIdeal_iff h, map_sub, Finsupp.sub_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, sub_eq_zero]

/-- `unitShiftSubgroup h` is a normal subgroup of `LeibnizEquiv F L L` (Lemma 2.9). -/
scoped instance unitShiftSubgroup_normal : (unitShiftSubgroup h).Normal := by
  rw [unitShiftSubgroup_eq_ker h]
  exact MonoidHom.normal_ker _

/-- The quotient `Aut(L) ⧸ U` is isomorphic to the image subgroup `(leadCoeffHom h).range ≤ Fˣ`
(Lemma 2.9). -/
noncomputable def unitShiftQuotientEquivRange :
    (LeibnizEquiv F L L ⧸ unitShiftSubgroup h) ≃* (leadCoeffHom h).range :=
  (QuotientGroup.quotientMulEquivOfEq (unitShiftSubgroup_eq_ker h)).trans
    (QuotientGroup.quotientKerEquivRange (leadCoeffHom h))

end UnitShiftSubgroup

end Papers.arxiv_2108_06794
