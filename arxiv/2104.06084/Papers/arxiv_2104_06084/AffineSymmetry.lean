module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Ivanov, Rüdiger Urbanke, "On the
   efficiency of polar-like decoding for symmetric codes", arXiv:2104.06084 (v4),
   https://arxiv.org/abs/2104.06084. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.LocallyRepairableCode.CyclicBCH
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2104_06084.FullySymmetric
public import TauCeti.InformationTheory.Coding.ParityExtension

import PaperLib.InformationTheory.Coding.CyclicEvaluation
import Mathlib.FieldTheory.Finite.Basic

/-!
# Affine-Invariant and Extended BCH Code Symmetry

This module formalizes the permutation-equivalence and affine-invariance results of Section III-D
("Symmetry of RM and eBCH codes") of Kirill Ivanov and Rüdiger Urbanke, *"On the efficiency of
polar-like decoding for symmetric codes"*, `arXiv:2104.06084v4`:

1. Permutation equivalence of directional derivative codes under affine-intertwining code
   automorphisms (`isPermutationEquivalent_dirDerivCode`,
   `isPermutationEquivalent_dirDerivCode_of_mem_aut`).
2. Full symmetry of all affine-invariant binary linear codes on $\mathbb{F}_{2^m}$
   (`IsAffineInvariantFieldCode`, `isFullySymmetric_of_isAffineInvariant`).
3. Extended binary narrow-sense BCH codes on `GaloisField 2 m`, their identification with the
   parity extension of primitive narrow-sense cyclic BCH codes (`ebchFieldCode`, `bchFieldCode`,
   `bchGenPoly`, `ebchFieldCode_eq_parityExtension_bch`), their affine invariance
   (`isAffineInvariantFieldCode_ebchFieldCode`), and their full symmetry
   (`isFullySymmetric_ebchCode`).

## Main declarations

* `isPermutationEquivalent_dirDerivCode`, `isPermutationEquivalent_dirDerivCode_of_mem_aut`.
* `IsAffineInvariantFieldCode`, `isAffineInvariantFieldCode_def`,
  `isAffineInvariantFieldCode_iff`, `isFullySymmetric_of_isAffineInvariant`.
* `ebchFieldCode`, `ebchFieldCode_def`, `mem_ebchFieldCode_iff`, `bchFieldCode`,
  `bchFieldCode_def`, `mem_bchFieldCode_iff`, `galoisFieldUnitsOptionEquiv`,
  `galoisFieldUnitsOptionEquiv_none`, `galoisFieldUnitsOptionEquiv_some`,
  `galoisFieldUnitsPowEquiv`, `coe_galoisFieldUnitsPowEquiv_apply`, `bchGenPoly`,
  `bchGenPoly_def`, `exists_isPrimitiveRoot_galoisField`, `ebchFieldCode_eq_parityExtension_bch`,
  `isAffineInvariantFieldCode_ebchFieldCode`, `ebchCode`, `ebchCode_def`, `mem_ebchCode_iff`,
  `isFullySymmetric_ebchCode`, `le_hammingMinDist_bchFieldCode`, `exists_linearEquiv_galoisField`,
  `exists_nondegenerate_ebchCode_three`.

## Source correspondence

* `fulsim.tex` (Section III-D: Lemma 1 ``,
  Proposition 5 ``, and Corollary 1).
* `background.tex` (Section II-B: "Extended BCH codes").

## Formalization notes

For extended narrow-sense BCH codes, `ebchFieldCode` enforces the zero-sum overall parity check
together with the nonzero-exponent BCH checks $1 \le j < \delta$ on $\mathbb{F}_{2^m}^*$, matching
the corrected parity-check index range documented in `Papers/arxiv_2104_06084/README.md`.
-/

@[expose] public section

noncomputable section

open Finset Submodule
open scoped BigOperators

namespace Papers.arxiv_2104_06084

section AffineAndEBCH

private lemma zmod_two_cases_aff (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma sub_mem_span_singleton_zmod_two {m : ℕ} {b x y : Fin m → ZMod 2} :
    x - y ∈ Submodule.span (ZMod 2) {b} ↔ x = y ∨ x = y + b := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rcases zmod_two_cases_aff c with rfl | rfl
    · left; rw [zero_smul] at hc; exact sub_eq_zero.mp hc.symm
    · right; rw [one_smul] at hc; rw [hc, add_sub_cancel]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private def dirQuotientLiftMap {m : ℕ} {b bTilde : Fin m → ZMod 2}
    (π : Equiv.Perm (Fin m → ZMod 2))
    (hπ : ∀ x : Fin m → ZMod 2, π (x + bTilde) = π x + b) :
    dirQuotient bTilde → dirQuotient b :=
  fun q ↦ Quotient.liftOn' q (fun x ↦ (Submodule.Quotient.mk (π x) : dirQuotient b))
    fun x y hxy ↦ (Submodule.Quotient.eq (p := Submodule.span (ZMod 2) {b})).mpr <|
      sub_mem_span_singleton_zmod_two.mpr <| by
        rcases sub_mem_span_singleton_zmod_two.mp
          ((Submodule.quotientRel_def (Submodule.span (ZMod 2) {bTilde})).mp hxy) with
          rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (hπ y)

/-- Permutation equivalence of directional derivative codes: if a permutation $\pi$ of
$\mathbb{F}_2^m$ preserves $\mathcal{C}$ (i.e., $f \circ \pi \in \mathcal{C}$ for all $f \in
\mathcal{C}$) and satisfies $\pi(\mathbf{x} + \tilde{\mathbf{b}}) = \pi(\mathbf{x}) +
\mathbf{b}$ for all $\mathbf{x} \in \mathbb{F}_2^m$, then the directional derivative codes
$\mathcal{C}^{(\mathbf{b})}$ and $\mathcal{C}^{(\tilde{\mathbf{b}})}$ are permutation
equivalent. -/
theorem isPermutationEquivalent_dirDerivCode {m : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)}
    {b bTilde : Fin m → ZMod 2} (π : Equiv.Perm (Fin m → ZMod 2))
    (hC : ∀ f ∈ C, (f ∘ π) ∈ C)
    (hπ : ∀ x : Fin m → ZMod 2, π (x + bTilde) = π x + b) :
    TauCeti.IsPermutationEquivalent (dirDerivCode b C) (dirDerivCode bTilde C) := by
  have hπ_symm : ∀ y : Fin m → ZMod 2, π.symm (y + b) = π.symm y + bTilde := fun y ↦ by
    apply π.injective; rw [π.apply_symm_apply, hπ, π.apply_symm_apply]
  let πQuot : dirQuotient bTilde ≃ dirQuotient b :=
    { toFun := dirQuotientLiftMap π hπ, invFun := dirQuotientLiftMap π.symm hπ_symm
      left_inv := fun q ↦ Submodule.Quotient.induction_on
        (p := Submodule.span (ZMod 2) {bTilde}) q fun x ↦ by
        change (Submodule.Quotient.mk (π.symm (π x)) : dirQuotient bTilde) =
          Submodule.Quotient.mk x
        rw [π.symm_apply_apply]
      right_inv := fun q ↦ Submodule.Quotient.induction_on
        (p := Submodule.span (ZMod 2) {b}) q fun y ↦ by
        change (Submodule.Quotient.mk (π (π.symm y)) : dirQuotient b) = Submodule.Quotient.mk y
        rw [π.apply_symm_apply] }
  let L : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) :=
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π).toLinearMap
  have hC_map : C.map L = C := Submodule.eq_of_le_of_finrank_eq
    (Submodule.map_le_iff_le_comap.mpr fun f hf ↦ hC f hf)
    (Submodule.equivMapOfInjective L
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π).injective C).finrank_eq.symm
  have hcomp : ∀ f : (Fin m → ZMod 2) → ZMod 2,
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) πQuot (dirDerivLift b f) =
        dirDerivLift bTilde (L f) := fun f ↦ by
    ext q
    refine Submodule.Quotient.induction_on (p := Submodule.span (ZMod 2) {bTilde}) q fun x ↦ ?_
    change dirDerivLift b f (Submodule.Quotient.mk (π x)) =
      dirDerivLift bTilde (f ∘ π) (Submodule.Quotient.mk x)
    simp [dirDerivLift_apply, dirDeriv_apply, hπ x]
  rw [TauCeti.isPermutationEquivalent_iff]
  refine ⟨πQuot.symm, ?_⟩
  rw [Equiv.symm_symm, dirDerivCode_def, dirDerivCode_def, ← Submodule.map_comp]
  ext g; simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨f, hfC, rfl⟩; exact ⟨L f, hC f hfC, (hcomp f).symm⟩
  · rintro ⟨f, hfC, rfl⟩
    obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.mp (hC_map.symm ▸ hfC); exact ⟨f₀, hf₀, hcomp f₀⟩

/-- `permutationAut`-based variant of `isPermutationEquivalent_dirDerivCode`. -/
theorem isPermutationEquivalent_dirDerivCode_of_mem_aut {m : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)}
    {b bTilde : Fin m → ZMod 2} (π : Equiv.Perm (Fin m → ZMod 2))
    (hC : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm ∈ TauCeti.permutationAut C)
    (hπ : ∀ x : Fin m → ZMod 2, π (x + bTilde) = π x + b) :
    TauCeti.IsPermutationEquivalent (dirDerivCode b C) (dirDerivCode bTilde C) :=
  isPermutationEquivalent_dirDerivCode π (fun _ hf ↦
    TauCeti.apply_mem_of_mem_permutationAut ((TauCeti.permutationAut C).inv_mem hC) hf) hπ

/-- A binary linear code $\mathcal{C} \subseteq \mathbb{F}_2^{\mathbb{F}_{2^m}}$ indexed by
`GaloisField 2 m` is **affine-invariant** if it is closed under precomposition by every affine
transformation $x \mapsto a x + b$ with $a \in \mathbb{F}_{2^m}^*$ and $b \in \mathbb{F}_{2^m}$. -/
def IsAffineInvariantFieldCode (m : ℕ)
    (C : TauCeti.LinearCode (ZMod 2) (GaloisField 2 m)) : Prop :=
  ∀ (a : (GaloisField 2 m)ˣ) (b : GaloisField 2 m) {f : GaloisField 2 m → ZMod 2},
    f ∈ C → (fun x ↦ f (a * x + b)) ∈ C

/-- Definitional characterization of `IsAffineInvariantFieldCode`. -/
theorem isAffineInvariantFieldCode_def (m : ℕ)
    (C : TauCeti.LinearCode (ZMod 2) (GaloisField 2 m)) :
    IsAffineInvariantFieldCode m C ↔
      ∀ (a : (GaloisField 2 m)ˣ) (b : GaloisField 2 m) {f : GaloisField 2 m → ZMod 2},
        f ∈ C → (fun x ↦ f (a * x + b)) ∈ C :=
  Iff.rfl

/-- Unfolding equivalence for `IsAffineInvariantFieldCode`. -/
@[simp, grind =]
theorem isAffineInvariantFieldCode_iff {m : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (GaloisField 2 m)} :
    IsAffineInvariantFieldCode m C ↔
      ∀ (a : (GaloisField 2 m)ˣ) (b : GaloisField 2 m) {f : GaloisField 2 m → ZMod 2},
        f ∈ C → (fun x ↦ f (a * x + b)) ∈ C :=
  Iff.rfl

/-- Every affine-invariant binary linear code on $\mathbb{F}_{2^m}$, transported to
$\mathbb{F}_2^m$ along any $\mathbb{F}_2$-linear equivalence
$(\mathrm{Fin}\, m \to \mathbb{F}_2) \simeq_{\mathbb{F}_2} \mathbb{F}_{2^m}$, is fully
symmetric. -/
theorem isFullySymmetric_of_isAffineInvariant {m : ℕ}
    (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 m)
    {C : TauCeti.LinearCode (ZMod 2) (GaloisField 2 m)}
    (haff : IsAffineInvariantFieldCode m C) :
    IsFullySymmetric (TauCeti.reindex C e.toEquiv) := by
  cases m with
  | zero => exact ⟨0, fun i ↦ Fin.elim0 i⟩
  | succ m' =>
    let C' := TauCeti.reindex C e.toEquiv
    refine ⟨Module.finrank (ZMod 2) (partialDerivCode (0 : Fin (m' + 1)) C'), fun i ↦ ?_⟩
    have hbasis_ne : ∀ k : Fin (m' + 1), e (Pi.single k 1) ≠ 0 := fun k h0 ↦ by
      have hk := congrFun (e.injective (h0.trans (map_zero e).symm)) k; simp at hk
    let a : (GaloisField 2 (m' + 1))ˣ := Units.mk0
      (e (Pi.single 0 1) * (e (Pi.single i 1))⁻¹)
      (mul_ne_zero (hbasis_ne 0) (inv_ne_zero (hbasis_ne i)))
    let π : Equiv.Perm (Fin (m' + 1) → ZMod 2) :=
      { toFun := fun x ↦ e.symm (a.1 * e x), invFun := fun y ↦ e.symm (a⁻¹.1 * e y)
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by simp }
    have hCπ : ∀ f ∈ C', (f ∘ π) ∈ C' := fun f hf ↦ by
      rcases TauCeti.mem_reindex.mp hf with ⟨g, hgC, hgf⟩
      rw [TauCeti.mem_reindex]
      refine ⟨fun z ↦ g (a.1 * z + 0), haff a 0 hgC, fun x ↦ ?_⟩
      change g (a.1 * e x + 0) = f (π x); rw [add_zero, ← hgf (π x)]; simp [π]
    have hπ_add : ∀ x : Fin (m' + 1) → ZMod 2,
        π (x + Pi.single i 1) = π x + Pi.single 0 1 := fun x ↦ by
      have ha_mul : a.1 * e (Pi.single i 1) = e (Pi.single 0 1) := by
        simp only [a, Units.val_mk0, mul_assoc, inv_mul_cancel₀ (hbasis_ne i), mul_one]
      change e.symm (a.1 * e (x + Pi.single i 1)) = e.symm (a.1 * e x) + Pi.single 0 1
      rw [map_add, mul_add, ha_mul, map_add, LinearEquiv.symm_apply_apply]
    rw [finrank_partialDerivCode_eq_finrank_dirDerivCode,
      finrank_partialDerivCode_eq_finrank_dirDerivCode]
    exact (isPermutationEquivalent_dirDerivCode π hCπ hπ_add).finrank_eq.symm

/-- Extended binary narrow-sense BCH code `ebchFieldCode m δ` on `GaloisField 2 m`, defined as
all words `w : GaloisField 2 m → ZMod 2` satisfying the parity-check equations
`∑ x, algebraMap (ZMod 2) (GaloisField 2 m) (w x) * x ^ j = 0` for `0 ≤ j < δ`. -/
def ebchFieldCode (m δ : ℕ) : TauCeti.LinearCode (ZMod 2) (GaloisField 2 m) :=
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  LinearMap.ker
    ({ toFun := fun w (j : Fin δ) ↦
        ∑ x : GaloisField 2 m, algebraMap (ZMod 2) (GaloisField 2 m) (w x) * x ^ j.1
       map_add' := fun _ _ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
       map_smul' := fun _ _ ↦ by ext j; simp [Algebra.smul_def, mul_assoc, Finset.mul_sum] } :
      (GaloisField 2 m → ZMod 2) →ₗ[ZMod 2] (Fin δ → GaloisField 2 m))

/-- Definitional characterization of `ebchFieldCode`. -/
theorem ebchFieldCode_def (m δ : ℕ) [inst : Fintype (GaloisField 2 m)] :
    (ebchFieldCode m δ : Set (GaloisField 2 m → ZMod 2)) =
      {w : GaloisField 2 m → ZMod 2 |
        ∀ j : Fin δ, ∑ x : GaloisField 2 m,
          algebraMap (ZMod 2) (GaloisField 2 m) (w x) * x ^ j.1 = 0} := by
  ext w
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, ebchFieldCode, LinearMap.mem_ker, funext_iff,
    Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Subsingleton.elim (Fintype.ofFinite (GaloisField 2 m)) inst]

/-- Membership criterion for `ebchFieldCode`. -/
@[simp, grind =]
theorem mem_ebchFieldCode_iff (m δ : ℕ) [Fintype (GaloisField 2 m)]
    {w : GaloisField 2 m → ZMod 2} :
    w ∈ ebchFieldCode m δ ↔
      ∀ j : Fin δ, ∑ x : GaloisField 2 m,
        algebraMap (ZMod 2) (GaloisField 2 m) (w x) * x ^ j.1 = 0 := by
  rw [← SetLike.mem_coe, ebchFieldCode_def, Set.mem_ofPred_eq]

/-- Unextended binary narrow-sense BCH code on `(GaloisField 2 m)ˣ` of design distance `δ`,
defined by the parity checks `∑ u, algebraMap (v u) * u ^ (j + 1) = 0` for `0 ≤ j < δ - 1`. -/
def bchFieldCode (m δ : ℕ) : TauCeti.LinearCode (ZMod 2) (GaloisField 2 m)ˣ :=
  let _ : Fintype (GaloisField 2 m)ˣ := Fintype.ofFinite (GaloisField 2 m)ˣ
  LinearMap.ker
    ({ toFun := fun v (j : Fin (δ - 1)) ↦
        ∑ u : (GaloisField 2 m)ˣ,
          algebraMap (ZMod 2) (GaloisField 2 m) (v u) * (u : GaloisField 2 m) ^ (j.1 + 1)
       map_add' := fun _ _ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
       map_smul' := fun _ _ ↦ by ext j; simp [Algebra.smul_def, mul_assoc, Finset.mul_sum] } :
      ((GaloisField 2 m)ˣ → ZMod 2) →ₗ[ZMod 2] (Fin (δ - 1) → GaloisField 2 m))

/-- Definitional characterization of `bchFieldCode`. -/
theorem bchFieldCode_def (m δ : ℕ) [inst : Fintype (GaloisField 2 m)ˣ] :
    (bchFieldCode m δ : Set ((GaloisField 2 m)ˣ → ZMod 2)) =
      {v : (GaloisField 2 m)ˣ → ZMod 2 |
        ∀ j : Fin (δ - 1), ∑ u : (GaloisField 2 m)ˣ,
          algebraMap (ZMod 2) (GaloisField 2 m) (v u) * (u : GaloisField 2 m) ^ (j.1 + 1) = 0} := by
  ext v
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, bchFieldCode, LinearMap.mem_ker, funext_iff,
    Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Subsingleton.elim (Fintype.ofFinite (GaloisField 2 m)ˣ) inst]

/-- Membership criterion for `bchFieldCode`. -/
@[simp, grind =]
theorem mem_bchFieldCode_iff (m δ : ℕ) [Fintype (GaloisField 2 m)ˣ]
    {v : (GaloisField 2 m)ˣ → ZMod 2} :
    v ∈ bchFieldCode m δ ↔
      ∀ j : Fin (δ - 1), ∑ u : (GaloisField 2 m)ˣ,
        algebraMap (ZMod 2) (GaloisField 2 m) (v u) * (u : GaloisField 2 m) ^ (j.1 + 1) = 0 := by
  rw [← SetLike.mem_coe, bchFieldCode_def, Set.mem_ofPred_eq]

/-- Canonical bijection `Option (GaloisField 2 m)ˣ ≃ GaloisField 2 m` sending `none` to `0` and
`some u` to `u.1`. -/
def galoisFieldUnitsOptionEquiv (m : ℕ) : Option (GaloisField 2 m)ˣ ≃ GaloisField 2 m where
  toFun o := o.elim 0 Units.val
  invFun x := by classical exact if hx : x = 0 then none else some (Units.mk0 x hx)
  left_inv o := by classical cases o <;> simp [Units.ne_zero]
  right_inv x := by classical by_cases hx : x = 0 <;> simp [hx]

/-- Evaluation of `galoisFieldUnitsOptionEquiv m` at `none`. -/
@[simp, grind =]
theorem galoisFieldUnitsOptionEquiv_none (m : ℕ) : galoisFieldUnitsOptionEquiv m none = 0 := rfl

/-- Evaluation of `galoisFieldUnitsOptionEquiv m` at `some u`. -/
@[simp, grind =]
theorem galoisFieldUnitsOptionEquiv_some (m : ℕ) (u : (GaloisField 2 m)ˣ) :
    galoisFieldUnitsOptionEquiv m (some u) = u.1 := rfl

/-- Cyclic coordinate equivalence `Fin (2 ^ m - 1) ≃ (GaloisField 2 m)ˣ` sending `i` to `α ^ i`
for a primitive `(2 ^ m - 1)`-th root of unity `α` in `GaloisField 2 m`. -/
def galoisFieldUnitsPowEquiv {m : ℕ} (hm : 1 ≤ m) {α : GaloisField 2 m}
    (hα : IsPrimitiveRoot α (2 ^ m - 1)) : Fin (2 ^ m - 1) ≃ (GaloisField 2 m)ˣ :=
  let _ : Fintype (GaloisField 2 m)ˣ := Fintype.ofFinite (GaloisField 2 m)ˣ
  have hn0 : 2 ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := (pow_one 2).symm ▸ Nat.pow_le_pow_right (by decide) hm; omega
  let f : Fin (2 ^ m - 1) → (GaloisField 2 m)ˣ :=
    fun i ↦ Units.mk0 (α ^ i.1) (pow_ne_zero _ (hα.ne_zero hn0))
  have hinj : Function.Injective f := fun i j hij ↦ Fin.ext
    (hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2)) (congrArg Units.val hij))
  have hcard : Fintype.card (Fin (2 ^ m - 1)) = Fintype.card (GaloisField 2 m)ˣ := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_units,
      GaloisField.card 2 m (by omega)]
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

/-- Evaluation of `galoisFieldUnitsPowEquiv` as a field element equals `α ^ i.1`. -/
@[simp, grind =]
theorem coe_galoisFieldUnitsPowEquiv_apply {m : ℕ} (hm : 1 ≤ m) {α : GaloisField 2 m}
    (hα : IsPrimitiveRoot α (2 ^ m - 1)) (i : Fin (2 ^ m - 1)) :
    ((galoisFieldUnitsPowEquiv hm hα i : (GaloisField 2 m)ˣ) : GaloisField 2 m) = α ^ i.1 :=
  rfl

/-- Generator polynomial of the unextended primitive narrow-sense binary BCH code of design
distance `δ` with respect to `α : GaloisField 2 m`: the least common multiple of the minimal
polynomials of `α ^ 1, ..., α ^ (δ - 1)` over `ZMod 2`. -/
def bchGenPoly {m : ℕ} (δ : ℕ) (α : GaloisField 2 m) : Polynomial (ZMod 2) :=
  Finset.univ.lcm fun j : Fin (δ - 1) ↦ minpoly (ZMod 2) (α ^ (j.1 + 1))

/-- Definitional formula for `bchGenPoly`. -/
theorem bchGenPoly_def {m : ℕ} (δ : ℕ) (α : GaloisField 2 m) :
    bchGenPoly δ α = Finset.univ.lcm fun j : Fin (δ - 1) ↦ minpoly (ZMod 2) (α ^ (j.1 + 1)) :=
  rfl

/-- Every `GaloisField 2 m` with `1 ≤ m` admits a primitive `(2 ^ m - 1)`-th root of unity. -/
theorem exists_isPrimitiveRoot_galoisField {m : ℕ} (hm : 1 ≤ m) :
    ∃ α : GaloisField 2 m, IsPrimitiveRoot α (2 ^ m - 1) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 m)ˣ)
  have hord : orderOf g = 2 ^ m - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, GaloisField.card 2 m (by omega)]
  refine ⟨(g : GaloisField 2 m), (IsPrimitiveRoot.iff_def (g : GaloisField 2 m) (2 ^ m - 1)).mpr
    ⟨congrArg Units.val (show g ^ (2 ^ m - 1) = 1 by rw [← hord, pow_orderOf_eq_one]),
      fun l hl ↦ ?_⟩⟩
  rw [← hord]; exact orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hl))

/-- Connection between `ebchFieldCode`, `TauCeti.parityExtension` of `bchFieldCode`, and
`TauCeti.cyclicCodeOfGenPoly` for a primitive `(2 ^ m - 1)`-th root of unity `α`. -/
theorem ebchFieldCode_eq_parityExtension_bch (m δ : ℕ) [Fintype (GaloisField 2 m)ˣ]
    (hm : 1 ≤ m) (hδ : 1 ≤ δ) {α : GaloisField 2 m} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    ebchFieldCode m δ =
      TauCeti.reindex (TauCeti.parityExtension (bchFieldCode m δ))
        (galoisFieldUnitsOptionEquiv m).symm ∧
    bchFieldCode m δ =
      TauCeti.reindex (TauCeti.cyclicCodeOfGenPoly (2 ^ m - 1) (bchGenPoly δ α))
        (galoisFieldUnitsPowEquiv hm hα).symm ∧
    ebchFieldCode m δ =
      TauCeti.reindex
        (TauCeti.parityExtension (TauCeti.cyclicCodeOfGenPoly (2 ^ m - 1) (bchGenPoly δ α)))
        ((galoisFieldUnitsOptionEquiv m).symm.trans
          (galoisFieldUnitsPowEquiv hm hα).symm.optionCongr) ∧
    bchGenPoly δ α ∣ Polynomial.X ^ (2 ^ m - 1) - 1 := by
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  have h1 : ebchFieldCode m δ =
      TauCeti.reindex (TauCeti.parityExtension (bchFieldCode m δ))
        (galoisFieldUnitsOptionEquiv m).symm := by
    ext w; rw [mem_ebchFieldCode_iff, TauCeti.mem_reindex]
    have hsum_units : ∀ (w' : GaloisField 2 m → ZMod 2) (k : ℕ),
        (∑ x : GaloisField 2 m, algebraMap (ZMod 2) (GaloisField 2 m) (w' x) * x ^ (k + 1)) =
          ∑ u : (GaloisField 2 m)ˣ,
            algebraMap (ZMod 2) (GaloisField 2 m) (w' u.1) * (u : GaloisField 2 m) ^ (k + 1) :=
      fun w' k ↦ by
        rw [← Equiv.sum_comp (galoisFieldUnitsOptionEquiv m)
          (fun x ↦ algebraMap (ZMod 2) (GaloisField 2 m) (w' x) * x ^ (k + 1)),
          Fintype.sum_option, galoisFieldUnitsOptionEquiv_none, zero_pow (Nat.succ_ne_zero k),
          mul_zero, zero_add]; simp
    constructor
    · intro hw
      refine ⟨fun o ↦ w (galoisFieldUnitsOptionEquiv m o), TauCeti.mem_parityExtension.mpr ⟨?_, ?_⟩,
        fun _ ↦ by simp⟩
      · rw [mem_bchFieldCode_iff]; intro j
        dsimp only [Function.comp_apply, galoisFieldUnitsOptionEquiv_some]
        rw [← hsum_units w j.1]; exact hw ⟨j.1 + 1, by omega⟩
      · rw [Equiv.sum_comp (galoisFieldUnitsOptionEquiv m) w]
        have h0 := hw ⟨0, hδ⟩; simp only [pow_zero, mul_one, ← map_sum] at h0
        exact (algebraMap (ZMod 2) (GaloisField 2 m)).injective (by simpa using h0)
    · rintro ⟨y, hy, hyw⟩
      have hy_eq : ∀ o, y o = w (galoisFieldUnitsOptionEquiv m o) :=
        fun o ↦ by simpa using hyw (galoisFieldUnitsOptionEquiv m o)
      obtain ⟨hyC, hysum⟩ := TauCeti.mem_parityExtension.mp hy
      rw [show (y ∘ some) = fun u : (GaloisField 2 m)ˣ ↦ w u.1 from funext fun u ↦ hy_eq (some u),
        mem_bchFieldCode_iff] at hyC
      have hw_sum : ∑ x : GaloisField 2 m, w x = 0 := by
        rw [← Equiv.sum_comp (galoisFieldUnitsOptionEquiv m) w]; simpa [hy_eq] using hysum
      intro ⟨jval, hj⟩; cases jval with
      | zero => simp only [pow_zero, mul_one, ← map_sum, hw_sum, map_zero]
      | succ k => rw [hsum_units w k]; exact hyC ⟨k, by omega⟩
  have h2 : bchFieldCode m δ =
      TauCeti.reindex (TauCeti.cyclicCodeOfGenPoly (2 ^ m - 1) (bchGenPoly δ α))
        (galoisFieldUnitsPowEquiv hm hα).symm := by
    let e := galoisFieldUnitsPowEquiv hm hα
    ext v; rw [mem_bchFieldCode_iff, TauCeti.mem_reindex]
    have hiff : ∀ u : Fin (2 ^ m - 1) → ZMod 2,
        u ∈ TauCeti.cyclicCodeOfGenPoly (2 ^ m - 1) (bchGenPoly δ α) ↔
          ∀ j : Fin (δ - 1), ∑ i : Fin (2 ^ m - 1),
            algebraMap (ZMod 2) (GaloisField 2 m) (u i) *
              ((e i : (GaloisField 2 m)ˣ) : GaloisField 2 m) ^ (j.1 + 1) = 0 := fun u ↦ by
      rw [TauCeti.mem_cyclicCodeOfGenPoly, bchGenPoly_def, Finset.lcm_dvd_iff]
      simp only [Finset.mem_univ, forall_true_left]
      refine forall_congr' fun j ↦ ?_
      have hmin : minpoly (ZMod 2) (α ^ (j.1 + 1)) ∣ TauCeti.codewordToPoly u ↔
          Polynomial.aeval (α ^ (j.1 + 1)) (TauCeti.codewordToPoly u) = 0 :=
        ⟨fun ⟨q, hq⟩ ↦ by rw [hq, map_mul, minpoly.aeval, zero_mul], minpoly.dvd _ _⟩
      rw [hmin, TauCeti.aeval_codewordToPoly]
      have hsum_eq :
          (∑ i : Fin (2 ^ m - 1),
              algebraMap (ZMod 2) (GaloisField 2 m) (u i) * (α ^ (j.1 + 1)) ^ i.1) =
            ∑ i : Fin (2 ^ m - 1),
              algebraMap (ZMod 2) (GaloisField 2 m) (u i) *
                ((e i : (GaloisField 2 m)ˣ) : GaloisField 2 m) ^ (j.1 + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [e]; rw [coe_galoisFieldUnitsPowEquiv_apply, pow_right_comm]
      rw [hsum_eq]
    constructor
    · intro hv; refine ⟨fun i ↦ v (e i), (hiff _).mpr fun j ↦ ?_, fun _ ↦ by dsimp only [e]; simp⟩
      rw [Equiv.sum_comp e (fun u' ↦
        algebraMap (ZMod 2) (GaloisField 2 m) (v u') * (u' : GaloisField 2 m) ^ (j.1 + 1))]
      exact hv j
    · rintro ⟨u, hu, huv⟩ j
      have hu_eq : ∀ i, u i = v (e i) := fun i ↦ by simpa [e] using huv (e i)
      rw [← Equiv.sum_comp e (fun u' ↦
        algebraMap (ZMod 2) (GaloisField 2 m) (v u') * (u' : GaloisField 2 m) ^ (j.1 + 1))]
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [hu_eq i]).trans ((hiff u).mp hu j)
  refine ⟨h1, h2, by rw [h1, h2, TauCeti.parityExtension_reindex, TauCeti.reindex_reindex], ?_⟩
  rw [bchGenPoly_def]
  refine Finset.lcm_dvd fun j _ ↦ minpoly.dvd (ZMod 2) (α ^ (j.1 + 1)) ?_
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one, pow_right_comm, hα.pow_eq_one, one_pow,
    sub_self]

/-- Extended narrow-sense BCH codes `ebchFieldCode m δ` are affine-invariant under the full
1-dimensional general affine group $x \mapsto a x + b$ ($a \in \mathbb{F}_{2^m}^*$, $b \in
\mathbb{F}_{2^m}$). -/
theorem isAffineInvariantFieldCode_ebchFieldCode (m δ : ℕ) :
    IsAffineInvariantFieldCode m (ebchFieldCode m δ) := by
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  intro a b w hw; rw [mem_ebchFieldCode_iff] at hw ⊢
  let σ : GaloisField 2 m ≃ GaloisField 2 m :=
    (Equiv.mulLeft₀ a.1 a.ne_zero).trans (Equiv.addRight b)
  intro j
  have hre :
      (∑ x : GaloisField 2 m,
        algebraMap (ZMod 2) (GaloisField 2 m) (w (a * x + b)) * x ^ j.1) =
      ∑ y : GaloisField 2 m,
        algebraMap (ZMod 2) (GaloisField 2 m) (w y) * (a⁻¹.1 * (y - b)) ^ j.1 := by
    rw [← Equiv.sum_comp σ
      (fun y ↦ algebraMap (ZMod 2) (GaloisField 2 m) (w y) * (a⁻¹.1 * (y - b)) ^ j.1)]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [σ]
  have hexpand : ∀ y : GaloisField 2 m,
      algebraMap (ZMod 2) (GaloisField 2 m) (w y) * (a⁻¹.1 * (y - b)) ^ j.1 =
        ∑ k ∈ Finset.range (j.1 + 1),
          (a⁻¹.1 ^ j.1 * (-b) ^ (j.1 - k) * (Nat.choose j.1 k : GaloisField 2 m)) *
            (algebraMap (ZMod 2) (GaloisField 2 m) (w y) * y ^ k) := fun y ↦ by
    rw [mul_pow, sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hre]; simp_rw [hexpand]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [← Finset.mul_sum, hw ⟨k, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) j.2⟩,
    mul_zero]

/-- Extended binary narrow-sense BCH code transported to `Fin m → ZMod 2` along an
$\mathbb{F}_2$-linear equivalence `e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 m`. -/
def ebchCode (m δ : ℕ) (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 m) :
    TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  TauCeti.reindex (ebchFieldCode m δ) e.toEquiv

/-- Definitional formula for `ebchCode`. -/
theorem ebchCode_def (m δ : ℕ) (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 m) :
    ebchCode m δ e = TauCeti.reindex (ebchFieldCode m δ) e.toEquiv :=
  rfl

/-- Membership criterion for `ebchCode`. -/
@[simp, grind =]
theorem mem_ebchCode_iff {m δ : ℕ} (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 m)
    {f : (Fin m → ZMod 2) → ZMod 2} :
    f ∈ ebchCode m δ e ↔ ∃ w ∈ ebchFieldCode m δ, ∀ x, w (e x) = f x :=
  TauCeti.mem_reindex

/-- Every extended binary narrow-sense BCH code is fully symmetric. -/
theorem isFullySymmetric_ebchCode (m δ : ℕ)
    (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 m) :
    IsFullySymmetric (ebchCode m δ e) :=
  isFullySymmetric_of_isAffineInvariant e (isAffineInvariantFieldCode_ebchFieldCode m δ)

/-- **BCH minimum-distance bound** (`background.tex`, Section II-B): whenever `1 ≤ m`, `1 ≤ δ`,
and `bchFieldCode m δ ≠ ⊥`, the primitive narrow-sense binary BCH code of design distance `δ`
has minimum Hamming distance at least `δ`. -/
theorem le_hammingMinDist_bchFieldCode (m δ : ℕ) [Fintype (GaloisField 2 m)ˣ]
    (hm : 1 ≤ m) (hδ : 1 ≤ δ) (hne : bchFieldCode m δ ≠ ⊥) :
    δ ≤ Set.hammingMinDist (bchFieldCode m δ : Set ((GaloisField 2 m)ˣ → ZMod 2)) := by
  classical
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_galoisField hm
  have hm_pos : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := (pow_one 2).symm ▸ Nat.pow_le_pow_right (by decide) hm
    omega
  have : NeZero (2 ^ m - 1) := ⟨Nat.ne_of_gt hm_pos⟩
  have h2 := (ebchFieldCode_eq_parityExtension_bch m δ hm hδ hα).2.1
  let C := TauCeti.cyclicCodeOfGenPoly (2 ^ m - 1) (bchGenPoly δ α)
  let σ := (galoisFieldUnitsPowEquiv hm hα).symm
  have hC_ne : C ≠ ⊥ := by
    intro hC
    change C = ⊥ at hC
    rw [h2] at hne
    change TauCeti.reindex C σ ≠ ⊥ at hne
    rw [hC, TauCeti.reindex_bot] at hne
    exact hne rfl
  have hroots : ∀ j : ℕ, j < δ - 1 →
      Polynomial.aeval (α ^ ((1 : ℤ) + (j : ℤ))) (bchGenPoly δ α) = 0 := by
    intro j hj
    have hdvd : minpoly (ZMod 2) (α ^ (j + 1)) ∣ bchGenPoly δ α := by
      rw [bchGenPoly_def]
      exact Finset.dvd_lcm (Finset.mem_univ (⟨j, hj⟩ : Fin (δ - 1)))
    obtain ⟨q, hq⟩ := hdvd
    have hexp : (1 : ℤ) + (j : ℤ) = ((j + 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast, hq, map_mul, minpoly.aeval, zero_mul]
  have hd : δ ≤ Set.hammingMinDist (C : Set (Fin (2 ^ m - 1) → ZMod 2)) :=
    TauCeti.bch_le_hammingMinDist_cyclicCodeOfGenPoly hC_ne hα 1 hδ hroots
  rw [h2]
  exact (TauCeti.hammingMinDist_reindex C σ).trans_ge hd

/-- For every `m ≥ 1`, there exists an $\mathbb{F}_2$-linear equivalence
`(Fin m → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 m`, ensuring non-vacuity of the transport
constructors `ebchCode` and `isFullySymmetric_of_isAffineInvariant`. -/
theorem exists_linearEquiv_galoisField {m : ℕ} (hm : 1 ≤ m) :
    Nonempty ((Fin m → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 m) := by
  have hcard : Nat.card (GaloisField 2 m) = 2 ^ m := GaloisField.card 2 m (by omega)
  have hpow : Nat.card (GaloisField 2 m) =
      Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) (GaloisField 2 m) :=
    Module.natCard_eq_pow_finrank (K := ZMod 2)
  rw [Nat.card_zmod, hcard] at hpow
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 m) = m :=
    (Nat.pow_right_injective (by decide : 2 ≤ 2) hpow).symm
  exact ⟨LinearEquiv.ofFinrankEq (Fin m → ZMod 2) (GaloisField 2 m)
    ((Module.finrank_fin_fun (ZMod 2) (n := m)).trans hfin.symm)⟩

/-- Concrete non-degenerate witness for Corollary 1 (`isFullySymmetric_ebchCode`): for `m = 3`
and design distance `δ = 3`, there exists an $\mathbb{F}_2$-linear equivalence `e` such that
`ebchCode 3 3 e` is a strictly proper nontrivial code (`⊥ < ebchCode 3 3 e < ⊤`) and is
fully symmetric. -/
theorem exists_nondegenerate_ebchCode_three :
    ∃ e : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 3,
      ebchCode 3 3 e ≠ ⊥ ∧ ebchCode 3 3 e ≠ ⊤ ∧ IsFullySymmetric (ebchCode 3 3 e) := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  classical
  obtain ⟨e⟩ := exists_linearEquiv_galoisField (m := 3) (by decide)
  refine ⟨e, ?_, ?_, isFullySymmetric_ebchCode 3 3 e⟩
  · have hcard : Fintype.card (GaloisField 2 3) = 8 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
      norm_num
    have hw_mem : (fun _ : GaloisField 2 3 ↦ (1 : ZMod 2)) ∈ ebchFieldCode 3 3 := by
      rw [mem_ebchFieldCode_iff]
      intro j
      simp only [map_one, one_mul]
      exact FiniteField.sum_pow_lt_card_sub_one (GaloisField 2 3) j.1 (by omega)
    intro hbot
    have hmem : (fun _ : Fin 3 → ZMod 2 ↦ (1 : ZMod 2)) ∈ ebchCode 3 3 e :=
      (mem_ebchCode_iff e).mpr ⟨fun _ ↦ 1, hw_mem, fun _ ↦ rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0)
  · intro htop
    have hmem : Pi.single (0 : Fin 3 → ZMod 2) (1 : ZMod 2) ∈ ebchCode 3 3 e := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨w, hw, hwe⟩ := (mem_ebchCode_iff e).mp hmem
    have hw0 := (mem_ebchFieldCode_iff 3 3).mp hw ⟨0, by decide⟩
    simp only [pow_zero, mul_one, ← map_sum] at hw0
    have hw_sum : ∑ x : GaloisField 2 3, w x = 0 :=
      (algebraMap (ZMod 2) (GaloisField 2 3)).injective (by simpa using hw0)
    have he_sum : ∑ x : GaloisField 2 3, w x = ∑ v : Fin 3 → ZMod 2, w (e v) :=
      (Equiv.sum_comp e.toEquiv w).symm
    rw [he_sum] at hw_sum
    have hsingle : (∑ v : Fin 3 → ZMod 2, w (e v)) =
        ∑ v : Fin 3 → ZMod 2, Pi.single (0 : Fin 3 → ZMod 2) (1 : ZMod 2) v :=
      Finset.sum_congr rfl fun v _ ↦ hwe v
    rw [hsingle, Finset.sum_pi_single'] at hw_sum
    simp at hw_sum

end AffineAndEBCH

end Papers.arxiv_2104_06084
