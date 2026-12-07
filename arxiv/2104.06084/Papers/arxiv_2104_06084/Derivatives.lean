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

public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Directional and Partial Derivatives of Binary Linear Codes

This module formalizes directional and partial derivatives of Boolean functions on
$\mathbb{F}_2^m$, the induced derivative codes on quotient spaces and coordinate hyperplanes,
their permutation equivalence and dimension formulas, the binary Plotkin decomposition, the
halving bound $\dim D_{\mathbf{b}}\mathcal{C} \le \frac{1}{2}\dim\mathcal{C}$ for
translation-invariant codes, and the row-echelon pivot lower bound on partial-derivative
dimensions for arbitrary binary linear codes.

## Main declarations

* `dirDeriv`, `dirDeriv_def`, `dirDeriv_apply`, `dirDeriv_apply_zmod_two`, `dirDeriv_add_self`,
  `dirDeriv_add_smul`, `dirDeriv_dirDeriv`, `dirDeriv_zero`, `dirDeriv_monomialFun`.
* `partialDeriv`, `partialDeriv_def`, `partialDeriv_apply`, `partialDeriv_apply_zmod_two`,
  `partialDeriv_add_self`, `partialDeriv_partialDeriv`, `partialDeriv_monomial_of_eq_zero`,
  `partialDeriv_monomial_of_eq_one`, `partialDeriv_monomialFun_of_eq_zero`,
  `partialDeriv_monomialFun_of_eq_one`.
* `dirQuotient`, `dirQuotient_def`, `card_dirQuotient`, `dirDerivLift`, `dirDerivLift_def`,
  `dirDerivLift_apply`, `dirDerivLift_comp_mk`, `dirDerivCode`, `dirDerivCode_def`,
  `mem_dirDerivCode_iff`, `finrank_dirDerivCode_eq_finrank_map`.
* `HyperplaneCoord`, `hyperplaneCoord_def`, `card_hyperplaneCoord`, `partialDerivRestrict`,
  `partialDerivRestrict_def`, `partialDerivRestrict_apply`, `partialDerivCode`,
  `partialDerivCode_def`, `mem_partialDerivCode_iff`,
  `isPermutationEquivalent_partialDerivCode_dirDerivCode`,
  `finrank_partialDerivCode_eq_finrank_dirDerivCode`, `partialDerivCode_eq_map_dirDeriv`.
* `plotkin_decomp`, `rmSplit₀_add_rmSplit₁`, `dirDeriv_subcode_of_translation_closed`,
  `dirDeriv_subcode_of_translation_mem_aut`, `two_mul_finrank_dirDerivCode_le_of_subcode`,
  `two_mul_finrank_dirDerivCode_le`, `two_mul_finrank_partialDerivCode_le`.
* `finrank_partialDerivCode_span_boolMonomial`,
  `exists_pivot_finset_card_le_finrank_partialDeriv`.

## Source correspondence

* `background.tex` (Section II-C: directional and partial
  derivatives, projected derivative codes, Plotkin decomposition, and translation automorphisms).
* `fulsim.tex` (Section III-A, Section III-B, and Section III-C:
  monomial derivative counts, Gaussian-elimination pivot bound, and Legeay's dimension bound).
* `subcodes.tex` (Section IV-A: weighted monomial order extension
  of the pivot bound).
-/

@[expose] public section

noncomputable section

open Finset Submodule
open scoped BigOperators

namespace Papers.arxiv_2104_06084

/-! ### 1. Directional and partial derivatives of Boolean functions -/

section BooleanDerivatives

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma zmod_two_neg_eq (a : ZMod 2) : -a = a := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> rfl

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> rfl

/-- Directional derivative $(D_{\mathbf{b}} f)(\mathbf{x}) = f(\mathbf{x} + \mathbf{b}) -
f(\mathbf{x})$ of a Boolean function $f : \mathbb{F}_2^m \to \mathbb{F}_2$ in direction
$\mathbf{b} \in \mathbb{F}_2^m$, packaged as an $\mathbb{F}_2$-linear endomorphism. -/
def dirDeriv {m : ℕ} (b : Fin m → ZMod 2) :
    ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) where
  toFun f x := f (x + b) - f x
  map_add' f g := by ext x; dsimp; ring
  map_smul' c f := by ext x; dsimp; ring

/-- Definitional formula for `dirDeriv`. -/
theorem dirDeriv_def {m : ℕ} (b : Fin m → ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2) :
    dirDeriv b f = fun x ↦ f (x + b) - f x :=
  (rfl)

/-- Pointwise evaluation formula for `dirDeriv`. -/
@[simp, grind =]
theorem dirDeriv_apply {m : ℕ} (b : Fin m → ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) :
    dirDeriv b f x = f (x + b) - f x :=
  (rfl)

/-- Over $\mathbb{F}_2$, subtraction coincides with addition in `dirDeriv`. -/
theorem dirDeriv_apply_zmod_two {m : ℕ} (b : Fin m → ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) :
    dirDeriv b f x = f (x + b) + f x := by
  rw [dirDeriv_apply, sub_eq_add_neg, zmod_two_neg_eq]

/-- Translating the evaluation point by $\mathbf{b}$ leaves $D_{\mathbf{b}} f$ unchanged. -/
theorem dirDeriv_add_self {m : ℕ} (b : Fin m → ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) :
    dirDeriv b f (x + b) = dirDeriv b f x := by
  have hb2 : x + b + b = x := by
    ext i
    simp [add_assoc, zmod_two_add_self]
  rw [dirDeriv_apply_zmod_two, dirDeriv_apply_zmod_two, hb2, add_comm]

/-- Translating the evaluation point by any scalar multiple $c \cdot \mathbf{b}$ leaves
$D_{\mathbf{b}} f$ unchanged. -/
theorem dirDeriv_add_smul {m : ℕ} (b : Fin m → ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) (c : ZMod 2) :
    dirDeriv b f (x + c • b) = dirDeriv b f x := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl
  · simp only [zero_smul, add_zero]
  · simp only [one_smul]
    exact dirDeriv_add_self b f x

/-- Applying `dirDeriv b` twice annihilates every Boolean function. -/
@[simp]
theorem dirDeriv_dirDeriv {m : ℕ} (b : Fin m → ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2) :
    dirDeriv b (dirDeriv b f) = 0 := by
  ext x
  rw [dirDeriv_apply, dirDeriv_add_self, sub_self, Pi.zero_apply]

/-- The directional derivative in direction $\mathbf{0}$ is the zero operator. -/
@[simp]
theorem dirDeriv_zero {m : ℕ} :
    dirDeriv (0 : Fin m → ZMod 2) = 0 := by
  ext f x
  simp

/-- Action of `dirDeriv b` on a Boolean monomial `TauCeti.monomialFun`. -/
theorem dirDeriv_monomialFun {m : ℕ} (b v x : Fin m → ZMod 2) :
    (dirDeriv b (TauCeti.monomialFun (ZMod 2) (fun i ↦ (v i).val))) x =
      (∏ i : Fin m, (x i + b i) ^ (v i).val) - ∏ i : Fin m, x i ^ (v i).val := by
  rw [dirDeriv_apply, TauCeti.monomialFun_apply, TauCeti.monomialFun_apply]
  rfl

/-- Partial derivative $\frac{\partial f}{\partial x_i} = D_{\mathbf{e}_i} f$ along the $i$-th
standard basis vector $\mathbf{e}_i$. -/
def partialDeriv {m : ℕ} (i : Fin m) :
    ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) :=
  dirDeriv (Pi.single i 1)

/-- Definitional formula for `partialDeriv`. -/
theorem partialDeriv_def {m : ℕ} (i : Fin m) :
    partialDeriv i = dirDeriv (Pi.single i 1) :=
  (rfl)

/-- Pointwise evaluation formula for `partialDeriv`. -/
@[simp, grind =]
theorem partialDeriv_apply {m : ℕ} (i : Fin m) (f : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) :
    partialDeriv i f x = f (x + Pi.single i 1) - f x :=
  (rfl)

/-- Over $\mathbb{F}_2$, subtraction coincides with addition in `partialDeriv`. -/
theorem partialDeriv_apply_zmod_two {m : ℕ} (i : Fin m) (f : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) :
    partialDeriv i f x = f (x + Pi.single i 1) + f x :=
  dirDeriv_apply_zmod_two (Pi.single i 1) f x

/-- Shifting the $i$-th coordinate by $1$ leaves $\frac{\partial f}{\partial x_i}$ unchanged. -/
theorem partialDeriv_add_self {m : ℕ} (i : Fin m) (f : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) :
    partialDeriv i f (x + Pi.single i 1) = partialDeriv i f x :=
  dirDeriv_add_self (Pi.single i 1) f x

/-- Applying `partialDeriv i` twice annihilates every Boolean function. -/
@[simp]
theorem partialDeriv_partialDeriv {m : ℕ} (i : Fin m) (f : (Fin m → ZMod 2) → ZMod 2) :
    partialDeriv i (partialDeriv i f) = 0 :=
  dirDeriv_dirDeriv (Pi.single i 1) f

/-- A Boolean monomial not containing $x_i$ (i.e., $v_i = 0$) has zero $i$-th partial
derivative. -/
theorem partialDeriv_monomial_of_eq_zero {m : ℕ} {i : Fin m} {v : Fin m → ZMod 2}
    (hv : v i = 0) :
    partialDeriv i (fun x ↦ ∏ j, x j ^ (v j).val) = 0 := by
  ext x
  rw [partialDeriv_apply, Pi.zero_apply]
  let ei : Fin m → ZMod 2 := Pi.single i 1
  change (∏ j : Fin m, (x + ei) j ^ (v j).val) - ∏ j : Fin m, x j ^ (v j).val = 0
  have hprod : (∏ j : Fin m, (x + ei) j ^ (v j).val) = ∏ j : Fin m, x j ^ (v j).val := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Pi.add_apply]
    by_cases hji : j = i
    · subst hji; simp [hv]
    · simp [ei, Pi.single_eq_of_ne hji]
  rw [hprod, sub_self]

/-- A Boolean monomial containing $x_i$ (i.e., $v_i = 1$) differentiates with respect to $x_i$ to
the monomial obtained by setting $v_i$ to $0$. -/
theorem partialDeriv_monomial_of_eq_one {m : ℕ} {i : Fin m} {v : Fin m → ZMod 2}
    (hv : v i = 1) :
    partialDeriv i (fun x ↦ ∏ j, x j ^ (v j).val) =
      fun x ↦ ∏ j, x j ^ (Function.update v i 0 j).val := by
  ext x
  rw [partialDeriv_apply]
  let ei : Fin m → ZMod 2 := Pi.single i 1
  change (∏ j : Fin m, (x + ei) j ^ (v j).val) - ∏ j : Fin m, x j ^ (v j).val =
    ∏ j : Fin m, x j ^ (Function.update v i 0 j).val
  have herase :
      (∏ j ∈ Finset.univ.erase i, (x + ei) j ^ (v j).val) =
        ∏ j ∈ Finset.univ.erase i, x j ^ (v j).val := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Pi.add_apply]
    simp [ei, Pi.single_eq_of_ne hji]
  have herase_upd :
      (∏ j ∈ Finset.univ.erase i, x j ^ (Function.update v i 0 j).val) =
        ∏ j ∈ Finset.univ.erase i, x j ^ (v j).val := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hji]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (x + ei) j ^ (v j).val) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ x j ^ (v j).val) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ x j ^ (Function.update v i 0 j).val)
      (Finset.mem_univ i)]
  rw [herase, herase_upd, Function.update_self]
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  simp only [ei, hv, hval1, Pi.add_apply, Pi.single_eq_same, pow_one, ZMod.val_zero, pow_zero,
    one_mul]
  ring

/-- Variant of `partialDeriv_monomial_of_eq_zero` expressed in terms of `TauCeti.monomialFun`. -/
theorem partialDeriv_monomialFun_of_eq_zero {m : ℕ} {i : Fin m} {v : Fin m → ZMod 2}
    (hv : v i = 0) :
    partialDeriv i (TauCeti.monomialFun (ZMod 2) (fun j ↦ (v j).val)) = 0 := by
  have heq : TauCeti.monomialFun (ZMod 2) (fun j ↦ (v j).val) =
      fun x ↦ ∏ j, x j ^ (v j).val := by
    ext x; rw [TauCeti.monomialFun_apply]
  rw [heq]
  exact partialDeriv_monomial_of_eq_zero hv

/-- Variant of `partialDeriv_monomial_of_eq_one` expressed in terms of `TauCeti.monomialFun`. -/
theorem partialDeriv_monomialFun_of_eq_one {m : ℕ} {i : Fin m} {v : Fin m → ZMod 2}
    (hv : v i = 1) :
    partialDeriv i (TauCeti.monomialFun (ZMod 2) (fun j ↦ (v j).val)) =
      TauCeti.monomialFun (ZMod 2) (fun j ↦ (Function.update v i 0 j).val) := by
  have heq₁ : TauCeti.monomialFun (ZMod 2) (fun j ↦ (v j).val) =
      fun x ↦ ∏ j, x j ^ (v j).val := by
    ext x; rw [TauCeti.monomialFun_apply]
  have heq₂ : TauCeti.monomialFun (ZMod 2) (fun j ↦ (Function.update v i 0 j).val) =
      fun x ↦ ∏ j, x j ^ (Function.update v i 0 j).val := by
    ext x; rw [TauCeti.monomialFun_apply]
  rw [heq₁, heq₂]
  exact partialDeriv_monomial_of_eq_one hv

end BooleanDerivatives

/-! ### 2. Quotient derivative codes and hyperplane partial-derivative codes -/

section DerivativeCodes

/-- Quotient coordinate space $\mathbb{F}_2^m / \langle \mathbf{b} \rangle$ obtained by
identifying pairs $\{\mathbf{x}, \mathbf{x} + \mathbf{b}\}$. -/
def dirQuotient {m : ℕ} (b : Fin m → ZMod 2) : Type :=
  (Fin m → ZMod 2) ⧸ Submodule.span (ZMod 2) {b}

/-- Definitional formula for `dirQuotient`. -/
theorem dirQuotient_def {m : ℕ} (b : Fin m → ZMod 2) :
    dirQuotient b = ((Fin m → ZMod 2) ⧸ Submodule.span (ZMod 2) {b}) :=
  (rfl)

instance instAddCommGroupDirQuotient {m : ℕ} (b : Fin m → ZMod 2) :
    AddCommGroup (dirQuotient b) :=
  Submodule.Quotient.addCommGroup _

instance instModuleDirQuotient {m : ℕ} (b : Fin m → ZMod 2) :
    Module (ZMod 2) (dirQuotient b) :=
  Submodule.Quotient.module _

instance instFintypeDirQuotient {m : ℕ} (b : Fin m → ZMod 2) :
    Fintype (dirQuotient b) :=
  @Fintype.ofFinite (dirQuotient b)
    (Finite.of_surjective _ (Submodule.Quotient.mk_surjective (p := Submodule.span (ZMod 2) {b})))

private noncomputable def spanSingletonEquivZMod {m : ℕ} {b : Fin m → ZMod 2} (hb : b ≠ 0) :
    ZMod 2 ≃ₗ[ZMod 2] Submodule.span (ZMod 2) {b} where
  toFun c := ⟨c • b, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩
  map_add' c₁ c₂ := Subtype.ext (add_smul c₁ c₂ b)
  map_smul' r c := Subtype.ext (mul_smul r c b)
  invFun y := if (y : Fin m → ZMod 2) = 0 then 0 else 1
  left_inv c := by
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · simp
    · simp [hb]
  right_inv y := by
    rcases Submodule.mem_span_singleton.mp y.2 with ⟨c, hc⟩
    apply Subtype.ext
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · simp [← hc]
    · simp [← hc, hb]

/-- For any nonzero direction $\mathbf{b} \in \mathbb{F}_2^m$, the quotient space
`dirQuotient b` has cardinality $2^{m - 1}$. -/
theorem card_dirQuotient {m : ℕ} {b : Fin m → ZMod 2} (hb : b ≠ 0) :
    Fintype.card (dirQuotient b) = 2 ^ (m - 1) := by
  have hm : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    subst hm0
    exact hb (Subsingleton.elim b 0)
  have hspan_dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {b}) = 1 := by
    rw [← (spanSingletonEquivZMod hb).finrank_eq, Module.finrank_self]
  have hquot_dim : Module.finrank (ZMod 2) (dirQuotient b) = m - 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank (Submodule.span (ZMod 2) {b})
    change Module.finrank (ZMod 2) (dirQuotient b) +
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {b}) =
      Module.finrank (ZMod 2) (Fin m → ZMod 2) at hsum
    rw [hspan_dim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
    omega
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod 2), hquot_dim,
    Nat.card_zmod]

/-- Linear map descending `dirDeriv b f` from $\mathbb{F}_2^m$ to the quotient space
`dirQuotient b`. -/
def dirDerivLift {m : ℕ} (b : Fin m → ZMod 2) :
    ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] (dirQuotient b → ZMod 2) where
  toFun f q := Quotient.liftOn' q (dirDeriv b f) fun x y hxy ↦ by
    have hsub : x - y ∈ Submodule.span (ZMod 2) {b} :=
      (Submodule.quotientRel_def (Submodule.span (ZMod 2) {b})).mp hxy
    rcases Submodule.mem_span_singleton.mp hsub with ⟨c, hc⟩
    have hx : x = y + c • b := by
      rw [hc, add_sub_cancel]
    rw [hx, dirDeriv_add_smul]
  map_add' f g := by
    ext q
    refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
    change dirDeriv b (f + g) x = dirDeriv b f x + dirDeriv b g x
    rw [map_add]
    rfl
  map_smul' c f := by
    ext q
    refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
    change dirDeriv b (c • f) x = c • dirDeriv b f x
    rw [map_smul]
    rfl

/-- Definitional formula for `dirDerivLift` on coset representatives. -/
theorem dirDerivLift_def {m : ℕ} (b : Fin m → ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) :
    dirDerivLift b f (Submodule.Quotient.mk x) = dirDeriv b f x :=
  (rfl)

/-- Evaluation of `dirDerivLift` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem dirDerivLift_apply {m : ℕ} (b : Fin m → ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) :
    dirDerivLift b f (Submodule.Quotient.mk x) = dirDeriv b f x :=
  (rfl)

/-- Precomposing `dirDerivLift b f` with the quotient projection recovers `dirDeriv b f`. -/
theorem dirDerivLift_comp_mk {m : ℕ} (b : Fin m → ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2) :
    (fun x ↦ dirDerivLift b f (Submodule.Quotient.mk x)) = dirDeriv b f :=
  (rfl)

/-- Directional derivative code $\mathcal{C}^{(\mathbf{b})}$ of length $2^{m - 1}$ obtained by
projecting $D_{\mathbf{b}}(\mathcal{C})$ onto `dirQuotient b`. -/
def dirDerivCode {m : ℕ} (b : Fin m → ZMod 2)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) (dirQuotient b) :=
  C.map (dirDerivLift b)

/-- Definitional formula for `dirDerivCode`. -/
theorem dirDerivCode_def {m : ℕ} (b : Fin m → ZMod 2)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) :
    dirDerivCode b C = C.map (dirDerivLift b) :=
  (rfl)

/-- Membership criterion for `dirDerivCode`. -/
@[simp, grind =]
theorem mem_dirDerivCode_iff {m : ℕ} {b : Fin m → ZMod 2}
    {C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)} {g : dirQuotient b → ZMod 2} :
    g ∈ dirDerivCode b C ↔ ∃ f ∈ C, dirDerivLift b f = g :=
  Submodule.mem_map

/-- The quotient derivative code `dirDerivCode b C` has the same dimension as the unprojected
image `C.map (dirDeriv b)`. -/
theorem finrank_dirDerivCode_eq_finrank_map {m : ℕ} (b : Fin m → ZMod 2)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) :
    Module.finrank (ZMod 2) (dirDerivCode b C) =
      Module.finrank (ZMod 2) (C.map (dirDeriv b)) := by
  let pull : (dirQuotient b → ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) :=
    { toFun := fun g x ↦ g (Submodule.Quotient.mk x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpull_inj : Function.Injective pull := by
    intro g₁ g₂ h
    ext q
    refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
    exact congrFun h x
  have hcomp : pull.comp (dirDerivLift b) = dirDeriv b := by
    ext f x
    rfl
  have hmap : (dirDerivCode b C).map pull = C.map (dirDeriv b) := by
    rw [dirDerivCode_def, ← Submodule.map_comp, hcomp]
  rw [← hmap]
  exact (Submodule.equivMapOfInjective pull hpull_inj (dirDerivCode b C)).finrank_eq

/-- Coordinate hyperplane $\{ \mathbf{x} \in \mathbb{F}_2^m \mid x_i = 0 \}$ indexing the
shortened partial-derivative code $\mathcal{C}^{(\mathbf{e}_i)}$. -/
def HyperplaneCoord {m : ℕ} (i : Fin m) : Type :=
  {x : Fin m → ZMod 2 // x i = 0}

/-- Definitional formula for `HyperplaneCoord`. -/
theorem hyperplaneCoord_def {m : ℕ} (i : Fin m) :
    HyperplaneCoord i = {x : Fin m → ZMod 2 // x i = 0} :=
  (rfl)

instance instFintypeHyperplaneCoord {m : ℕ} (i : Fin m) :
    Fintype (HyperplaneCoord i) :=
  Subtype.fintype _

/-- The coordinate hyperplane `HyperplaneCoord i` has cardinality $2^{m - 1}$. -/
@[simp]
theorem card_hyperplaneCoord {m : ℕ} (i : Fin m) :
    Fintype.card (HyperplaneCoord i) = 2 ^ (m - 1) := by
  let e : HyperplaneCoord i ≃ ({j : Fin m // j ≠ i} → ZMod 2) :=
    { toFun := fun x j ↦ x.1 j.1
      invFun := fun g ↦ ⟨fun j ↦ if hj : j = i then 0 else g ⟨j, hj⟩, by simp⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [x.2]
        · simp [hj]
      right_inv := fun g ↦ funext fun j ↦ by simp [j.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- Linear map taking a Boolean function $f$ to the restriction of $\frac{\partial f}{\partial x_i}$
to the hyperplane $\{x_i = 0\}$. -/
def partialDerivRestrict {m : ℕ} (i : Fin m) :
    ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] (HyperplaneCoord i → ZMod 2) where
  toFun f x := partialDeriv i f x.1
  map_add' f g := by ext x; dsimp; rw [map_add]; rfl
  map_smul' c f := by ext x; dsimp; rw [map_smul]; rfl

/-- Definitional formula for `partialDerivRestrict`. -/
theorem partialDerivRestrict_def {m : ℕ} (i : Fin m) (f : (Fin m → ZMod 2) → ZMod 2) :
    partialDerivRestrict i f = fun x ↦ partialDeriv i f x.1 :=
  (rfl)

/-- Pointwise evaluation formula for `partialDerivRestrict`. -/
@[simp, grind =]
theorem partialDerivRestrict_apply {m : ℕ} (i : Fin m) (f : (Fin m → ZMod 2) → ZMod 2)
    (x : HyperplaneCoord i) :
    partialDerivRestrict i f x = partialDeriv i f x.1 :=
  (rfl)

/-- Partial-derivative code $\mathcal{C}^{(\mathbf{e}_i)}$ obtained by restricting
$\frac{\partial f}{\partial x_i}$ ($f \in \mathcal{C}$) to the hyperplane $\{x_i = 0\}$. -/
def partialDerivCode {m : ℕ} (i : Fin m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) (HyperplaneCoord i) :=
  C.map (partialDerivRestrict i)

/-- Definitional formula for `partialDerivCode`. -/
theorem partialDerivCode_def {m : ℕ} (i : Fin m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) :
    partialDerivCode i C = C.map (partialDerivRestrict i) :=
  (rfl)

/-- Membership criterion for `partialDerivCode`. -/
@[simp, grind =]
theorem mem_partialDerivCode_iff {m : ℕ} {i : Fin m}
    {C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)} {g : HyperplaneCoord i → ZMod 2} :
    g ∈ partialDerivCode i C ↔ ∃ f ∈ C, partialDerivRestrict i f = g :=
  Submodule.mem_map

private def hyperplaneEquivDirQuotient {m : ℕ} (i : Fin m) :
    HyperplaneCoord i ≃ dirQuotient (Pi.single i 1) where
  toFun x := Submodule.Quotient.mk x.1
  invFun q := Quotient.liftOn' q
    (fun x ↦ (⟨x - x i • Pi.single i 1, by simp⟩ : HyperplaneCoord i))
    fun x y hxy ↦ by
      have hsub : x - y ∈ Submodule.span (ZMod 2) {Pi.single i 1} :=
        (Submodule.quotientRel_def (Submodule.span (ZMod 2) {Pi.single i 1})).mp hxy
      rcases Submodule.mem_span_singleton.mp hsub with ⟨c, hc⟩
      apply Subtype.ext
      ext j
      have hj := congrFun hc j
      have hi := congrFun hc i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hi
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      by_cases hji : j = i
      · subst hji; simp
      · simp only [Pi.single_eq_of_ne hji, mul_zero, sub_zero] at hj ⊢
        exact sub_eq_zero.mp hj.symm
  left_inv x := by
    apply Subtype.ext
    change x.1 - x.1 i • Pi.single i 1 = x.1
    simp [x.2]
  right_inv q := by
    refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
    change (Submodule.Quotient.mk (x - x i • Pi.single i 1) :
      dirQuotient (Pi.single i 1)) = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    have hdiff : (x - x i • Pi.single i 1) - x = (-x i) • Pi.single i 1 := by
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    exact Submodule.mem_span_singleton.mpr ⟨-x i, rfl⟩

private lemma hyperplaneEquivDirQuotient_symm_mk {m : ℕ} (i : Fin m) (x : Fin m → ZMod 2) :
    ((hyperplaneEquivDirQuotient i).symm (Submodule.Quotient.mk x)).1 =
      x - x i • Pi.single i 1 :=
  rfl

/-- The hyperplane partial-derivative code `partialDerivCode i C` and the quotient directional
derivative code `dirDerivCode (Pi.single i 1) C` are permutation equivalent. -/
theorem isPermutationEquivalent_partialDerivCode_dirDerivCode {m : ℕ} (i : Fin m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) :
    TauCeti.IsPermutationEquivalent (partialDerivCode i C) (dirDerivCode (Pi.single i 1) C) := by
  rw [TauCeti.isPermutationEquivalent_iff]
  refine ⟨hyperplaneEquivDirQuotient i, ?_⟩
  rw [partialDerivCode_def, dirDerivCode_def, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun f ↦ funext fun q ↦ ?_
  refine Submodule.Quotient.induction_on (p := Submodule.span (ZMod 2) {Pi.single i 1}) q
    fun x ↦ ?_
  change partialDerivRestrict i f
      ((hyperplaneEquivDirQuotient i).symm (Submodule.Quotient.mk x)) =
    dirDerivLift (Pi.single i 1) f (Submodule.Quotient.mk x)
  rw [partialDerivRestrict_apply, hyperplaneEquivDirQuotient_symm_mk, dirDerivLift_apply,
    partialDeriv_def]
  conv_rhs => rw [← sub_add_cancel x (x i • Pi.single i 1), dirDeriv_add_smul]

/-- Dimension equality between `partialDerivCode i C` and `dirDerivCode (Pi.single i 1) C`. -/
theorem finrank_partialDerivCode_eq_finrank_dirDerivCode {m : ℕ} (i : Fin m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) :
    Module.finrank (ZMod 2) (partialDerivCode i C) =
      Module.finrank (ZMod 2) (dirDerivCode (Pi.single i 1) C) :=
  (isPermutationEquivalent_partialDerivCode_dirDerivCode i C).finrank_eq

/-- The dimension of `partialDerivCode i C` equals the dimension of `C.map (partialDeriv i)`. -/
theorem partialDerivCode_eq_map_dirDeriv {m : ℕ} (i : Fin m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) :
    Module.finrank (ZMod 2) (partialDerivCode i C) =
      Module.finrank (ZMod 2) (C.map (partialDeriv i)) := by
  rw [finrank_partialDerivCode_eq_finrank_dirDerivCode, finrank_dirDerivCode_eq_finrank_map,
    partialDeriv_def]

end DerivativeCodes

/-! ### 3. Plotkin decomposition and translation-automorphism dimension bound -/

section PlotkinAndAutomorphisms

/-- Binary Plotkin decomposition $f(x_0, \dots, x_m) = g(x_1, \dots, x_m) + x_0 h(x_1, \dots, x_m)$
with $g = \mathrm{rmSplit}_0(f)$ and $h = \mathrm{rmSplit}_0(f) + \mathrm{rmSplit}_1(f)$. -/
theorem plotkin_decomp {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (x : Fin (m + 1) → ZMod 2) :
    f x = TauCeti.rmSplit₀ f (Fin.tail x) +
      x 0 * (TauCeti.rmSplit₀ f (Fin.tail x) + TauCeti.rmSplit₁ f (Fin.tail x)) := by
  have hx := Fin.cons_self_tail x
  rcases zmod_two_eq_zero_or_one (x 0) with h0 | h1
  · conv_lhs => rw [← hx, h0]
    simp [h0]
  · conv_lhs => rw [← hx, h1]
    simp only [h1, one_mul, TauCeti.rmSplit₀_apply, TauCeti.rmSplit₁_apply]
    rw [← add_assoc, zmod_two_add_self, zero_add]

/-- The Plotkin sum $\mathrm{rmSplit}_0(f) + \mathrm{rmSplit}_1(f)$ equals the $0$-th partial
derivative evaluated at $x_0 = 0$. -/
theorem rmSplit₀_add_rmSplit₁ {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    TauCeti.rmSplit₀ f + TauCeti.rmSplit₁ f = fun y ↦ partialDeriv 0 f (Fin.cons 0 y) := by
  ext y
  rw [Pi.add_apply, TauCeti.rmSplit₀_apply, TauCeti.rmSplit₁_apply, partialDeriv_apply_zmod_two]
  have hcons :
      (Fin.cons (0 : ZMod 2) y : Fin (m + 1) → ZMod 2) + Pi.single 0 (1 : ZMod 2) =
        (Fin.cons (1 : ZMod 2) y : Fin (m + 1) → ZMod 2) := by
    ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp
    · simp
  rw [hcons, add_comm]

/-- If $\mathcal{C}$ is invariant under translation $\mathbf{x} \mapsto \mathbf{x} + \mathbf{b}$,
then $D_{\mathbf{b}}(\mathcal{C})$ is a subcode of $\mathcal{C}$. -/
theorem dirDeriv_subcode_of_translation_closed {m : ℕ} (b : Fin m → ZMod 2)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (htrans : ∀ f ∈ C, (fun x ↦ f (x + b)) ∈ C) :
    C.map (dirDeriv b) ≤ C := by
  rintro _ ⟨f, hf, rfl⟩
  have heq : dirDeriv b f = (fun x ↦ f (x + b)) - f := rfl
  rw [heq]
  exact C.sub_mem (htrans f hf) hf

/-- If the translation permutation $\mathbf{x} \mapsto \mathbf{x} + \mathbf{b}$ belongs to
$\mathrm{Aut}(\mathcal{C})$, then $D_{\mathbf{b}}(\mathcal{C})$ is a subcode of $\mathcal{C}$. -/
theorem dirDeriv_subcode_of_translation_mem_aut {m : ℕ} (b : Fin m → ZMod 2)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (haut : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.addRight b) ∈
      TauCeti.permutationAut C) :
    C.map (dirDeriv b) ≤ C := by
  refine dirDeriv_subcode_of_translation_closed b C fun f hf ↦ ?_
  exact TauCeti.apply_mem_of_mem_permutationAut haut hf

/-- Whenever $D_{\mathbf{b}}(\mathcal{C}) \le \mathcal{C}$, the directional derivative code
satisfies $2 \dim \mathcal{C}^{(\mathbf{b})} \le \dim \mathcal{C}$. -/
theorem two_mul_finrank_dirDerivCode_le_of_subcode {m : ℕ} (b : Fin m → ZMod 2)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (hsub : C.map (dirDeriv b) ≤ C) :
    2 * Module.finrank (ZMod 2) (dirDerivCode b C) ≤ Module.finrank (ZMod 2) C := by
  let T : C →ₗ[ZMod 2] C :=
    { toFun := fun f ↦ ⟨dirDeriv b f.1, hsub (Submodule.mem_map_of_mem f.2)⟩
      map_add' := fun f g ↦ Subtype.ext (map_add (dirDeriv b) f.1 g.1)
      map_smul' := fun c f ↦ Subtype.ext (map_smul (dirDeriv b) c f.1) }
  have hrange_le_ker : LinearMap.range T ≤ LinearMap.ker T := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    exact Subtype.ext (dirDeriv_dirDeriv b f.1)
  have hrange_map : (LinearMap.range T).map C.subtype = C.map (dirDeriv b) := by
    ext g
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype]
    constructor
    · rintro ⟨_, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨T ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
  have hdim_range : Module.finrank (ZMod 2) (LinearMap.range T) =
      Module.finrank (ZMod 2) (dirDerivCode b C) := by
    rw [finrank_dirDerivCode_eq_finrank_map, ← hrange_map]
    exact (Submodule.equivMapOfInjective C.subtype Subtype.val_injective
      (LinearMap.range T)).finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  have hle := Submodule.finrank_mono hrange_le_ker
  omega

/-- Legeay's dimension bound for directional derivatives: if $\mathbf{x} \mapsto \mathbf{x} +
\mathbf{b}$ lies in $\mathrm{Aut}(\mathcal{C})$, then
$2 \dim \mathcal{C}^{(\mathbf{b})} \le \dim \mathcal{C}$. -/
theorem two_mul_finrank_dirDerivCode_le {m : ℕ} (b : Fin m → ZMod 2)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (haut : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.addRight b) ∈
      TauCeti.permutationAut C) :
    2 * Module.finrank (ZMod 2) (dirDerivCode b C) ≤ Module.finrank (ZMod 2) C :=
  two_mul_finrank_dirDerivCode_le_of_subcode b C
    (dirDeriv_subcode_of_translation_mem_aut b C haut)

/-- Legeay's dimension bound for partial derivatives: if $\mathbf{x} \mapsto \mathbf{x} +
\mathbf{e}_i$ lies in $\mathrm{Aut}(\mathcal{C})$, then
$2 \dim \mathcal{C}^{(\mathbf{e}_i)} \le \dim \mathcal{C}$. -/
theorem two_mul_finrank_partialDerivCode_le {m : ℕ} (i : Fin m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (haut : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.addRight (Pi.single i 1)) ∈
      TauCeti.permutationAut C) :
    2 * Module.finrank (ZMod 2) (partialDerivCode i C) ≤ Module.finrank (ZMod 2) C := by
  rw [finrank_partialDerivCode_eq_finrank_dirDerivCode]
  exact two_mul_finrank_dirDerivCode_le (Pi.single i 1) C haut

end PlotkinAndAutomorphisms

/-! ### 4. Monomial derivative dimension and general RREF pivot bound -/

section PivotBound

private def natExp {m : ℕ} (v : Fin m → ZMod 2) : Fin m → ℕ :=
  fun j ↦ (v j).val

private lemma natExp_mem_reducedExponents {m : ℕ} (v : Fin m → ZMod 2) :
    natExp v ∈ TauCeti.reducedExponents (Fintype.card (ZMod 2)) m := by
  rw [TauCeti.mem_reducedExponents_iff, ZMod.card]
  intro j
  exact ZMod.val_lt (v j)

private def boolMonomial {m : ℕ} (v : Fin m → ZMod 2) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x ↦ ∏ j, x j ^ (v j).val

private lemma boolMonomial_eq_monomialFun {m : ℕ} (v : Fin m → ZMod 2) :
    boolMonomial v = TauCeti.monomialFun (ZMod 2) (natExp v) := by
  ext x
  rw [boolMonomial, TauCeti.monomialFun_apply]
  rfl

private lemma partialDeriv_boolMonomial_of_eq_zero {m : ℕ} {i : Fin m} {v : Fin m → ZMod 2}
    (hv : v i = 0) :
    partialDeriv i (boolMonomial v) = 0 :=
  partialDeriv_monomial_of_eq_zero hv

private lemma partialDeriv_boolMonomial_of_eq_one {m : ℕ} {i : Fin m} {v : Fin m → ZMod 2}
    (hv : v i = 1) :
    partialDeriv i (boolMonomial v) = boolMonomial (Function.update v i 0) :=
  partialDeriv_monomial_of_eq_one hv

private def reducedExpEquiv {m : ℕ} :
    (Fin m → ZMod 2) ≃ {i // i ∈ TauCeti.reducedExponents (Fintype.card (ZMod 2)) m} where
  toFun v := ⟨natExp v, natExp_mem_reducedExponents v⟩
  invFun i j := (i.1 j : ZMod 2)
  left_inv v := by
    ext j
    simp [natExp]
  right_inv i := by
    apply Subtype.ext
    ext j
    have hj : i.1 j < 2 := by
      simpa [ZMod.card] using TauCeti.mem_reducedExponents_iff.mp i.2 j
    simp [natExp, ZMod.val_natCast, Nat.mod_eq_of_lt hj]

private lemma linearIndependent_boolMonomial (m : ℕ) :
    LinearIndependent (ZMod 2) (@boolMonomial m) := by
  have heq : (@boolMonomial m) =
      (TauCeti.monomialFunBasis (ZMod 2) m) ∘ reducedExpEquiv := by
    ext v x
    rw [Function.comp_apply, TauCeti.monomialFunBasis_apply, boolMonomial_eq_monomialFun]
    rfl
  rw [heq]
  exact (TauCeti.monomialFunBasis (ZMod 2) m).linearIndependent.comp
    reducedExpEquiv reducedExpEquiv.injective

private lemma injOn_update_zero {m : ℕ} (i : Fin m) :
    Set.InjOn (fun v : Fin m → ZMod 2 ↦ Function.update v i 0) {v | v i = 1} := by
  intro u hu v hv h
  ext j
  by_cases hji : j = i
  · subst hji; exact hu.trans hv.symm
  · have hj := congrFun h j
    dsimp only at hj
    rw [Function.update_of_ne hji, Function.update_of_ne hji] at hj
    exact hj

/-- For a monomial code spanned by `{x^v | v ∈ M}`, the dimension of its $i$-th partial
derivative code equals the number of generators `v ∈ M` with `v i = 1`. -/
theorem finrank_partialDerivCode_span_boolMonomial {m : ℕ} (i : Fin m)
    (M : Finset (Fin m → ZMod 2)) :
    Module.finrank (ZMod 2)
      (partialDerivCode i
        (Submodule.span (ZMod 2)
          ((fun v x ↦ ∏ j, x j ^ (v j).val) '' (M : Set (Fin m → ZMod 2))))) =
      (M.filter fun v ↦ v i = 1).card := by
  rw [partialDerivCode_eq_map_dirDeriv]
  change Module.finrank (ZMod 2)
    ((Submodule.span (ZMod 2) (boolMonomial '' (M : Set (Fin m → ZMod 2)))).map
      (partialDeriv i)) = (M.filter fun v ↦ v i = 1).card
  let M₁ := M.filter (fun v ↦ v i = 1)
  let N := M₁.image (fun v ↦ Function.update v i 0)
  have hspan_eq :
      (Submodule.span (ZMod 2) (boolMonomial '' (M : Set (Fin m → ZMod 2)))).map
        (partialDeriv i) =
      Submodule.span (ZMod 2) (boolMonomial '' (N : Set (Fin m → ZMod 2))) := by
    rw [Submodule.map_span]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rcases zmod_two_eq_zero_or_one (v i) with hv0 | hv1
      · rw [partialDeriv_boolMonomial_of_eq_zero hv0]
        exact Submodule.zero_mem _
      · rw [partialDeriv_boolMonomial_of_eq_one hv1]
        refine Submodule.subset_span ⟨Function.update v i 0, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv1⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image] at hw
      rcases hw with ⟨v, hv₁, rfl⟩
      rcases Finset.mem_filter.mp hv₁ with ⟨hvM, hv1⟩
      refine Submodule.subset_span ⟨boolMonomial v, ⟨v, hvM, rfl⟩, ?_⟩
      exact partialDeriv_boolMonomial_of_eq_one hv1
  rw [hspan_eq]
  have hlin : LinearIndependent (ZMod 2) (fun w : N ↦ boolMonomial w.1) :=
    (linearIndependent_boolMonomial m).comp Subtype.val Subtype.val_injective
  have himg_eq : boolMonomial '' (N : Set (Fin m → ZMod 2)) =
      Set.range (fun w : N ↦ boolMonomial w.1) := by
    ext g
    simp
  rw [himg_eq, finrank_span_eq_card hlin, Fintype.card_coe]
  refine Finset.card_image_of_injOn ?_
  intro u hu v hv h
  exact injOn_update_zero i (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 h

private def binVal {m : ℕ} (u : Fin m → ZMod 2) : ℕ :=
  ∑ j : Fin m, (u j).val * 2 ^ j.1

private lemma binVal_lt_two_pow : ∀ {m : ℕ} (u : Fin m → ZMod 2), binVal u < 2 ^ m
  | 0, u => by simp [binVal]
  | m + 1, u => by
    have hsplit : binVal u = (u 0).val + 2 * binVal (Fin.tail u) := by
      simp only [binVal, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
        pow_succ, Fin.tail]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hu0 : (u 0).val < 2 := ZMod.val_lt (u 0)
    have htail : binVal (Fin.tail u) < 2 ^ m := binVal_lt_two_pow (Fin.tail u)
    rw [hsplit, pow_succ]
    omega

private lemma binVal_injective : ∀ {m : ℕ}, Function.Injective (@binVal m)
  | 0, u, v, _ => Subsingleton.elim u v
  | m + 1, u, v, h => by
    have hsplit : ∀ w : Fin (m + 1) → ZMod 2, binVal w = (w 0).val + 2 * binVal (Fin.tail w) := by
      intro w
      simp only [binVal, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
        pow_succ, Fin.tail]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit u, hsplit v] at h
    have hu0 : (u 0).val < 2 := ZMod.val_lt (u 0)
    have hv0 : (v 0).val < 2 := ZMod.val_lt (v 0)
    have h0 : (u 0).val = (v 0).val := by omega
    have htail : binVal (Fin.tail u) = binVal (Fin.tail v) := by omega
    have htail_eq := binVal_injective htail
    ext j
    refine Fin.cases (ZMod.val_injective 2 h0) (fun k ↦ congrFun htail_eq k) j

private lemma binVal_eq_two_pow_add_update {m : ℕ} {i : Fin m} {u : Fin m → ZMod 2}
    (hu : u i = 1) :
    binVal u = 2 ^ i.1 + binVal (Function.update u i 0) := by
  simp only [binVal]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ (Function.update u i 0 j).val * 2 ^ j.1)
      (Finset.mem_univ i)]
  rw [hu, Function.update_self]
  simp only [ZMod.val_one, one_mul, ZMod.val_zero, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  rw [Function.update_of_ne hji]

private lemma mul_add_lt_mul_add_iff {B a r c s : ℕ} (hr : r < B) (hs : s < B) :
    a * B + r < c * B + s ↔ a < c ∨ (a = c ∧ r < s) := by
  rcases lt_trichotomy a c with hlt | rfl | hgt
  · refine ⟨fun _ ↦ Or.inl hlt, fun _ ↦ ?_⟩
    calc a * B + r < (a + 1) * B := by rw [add_mul, one_mul]; omega
      _ ≤ c * B := Nat.mul_le_mul_right B hlt
      _ ≤ c * B + s := Nat.le_add_right _ _
  · simp
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim ?_⟩
    · have hge : c * B + s < a * B + r := by
        calc c * B + s < (c + 1) * B := by rw [add_mul, one_mul]; omega
          _ ≤ a * B := Nat.mul_le_mul_right B hgt
          _ ≤ a * B + r := Nat.le_add_right _ _
      omega
    · rcases h with hlt | ⟨heq, _⟩ <;> omega

private lemma mul_add_eq_mul_add_iff {B a r c s : ℕ} (hr : r < B) (hs : s < B) :
    a * B + r = c * B + s ↔ a = c ∧ r = s := by
  rcases lt_trichotomy a c with hlt | rfl | hgt
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (by omega)⟩
    have hlt' : a * B + r < c * B + s :=
      (mul_add_lt_mul_add_iff hr hs).mpr (Or.inl hlt)
    omega
  · simp
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (by omega)⟩
    have hgt' : c * B + s < a * B + r :=
      (mul_add_lt_mul_add_iff hs hr).mpr (Or.inl hgt)
    omega

private def rankNat {m : ℕ} (w : (Fin m → ZMod 2) → ℕ) (u : Fin m → ZMod 2) : ℕ :=
  w u * 2 ^ m + binVal u

private lemma rankNat_injective {m : ℕ} (w : (Fin m → ZMod 2) → ℕ) :
    Function.Injective (rankNat w) := by
  intro u v h
  simp only [rankNat] at h
  have hbin := ((mul_add_eq_mul_add_iff (binVal_lt_two_pow u) (binVal_lt_two_pow v)).mp h).2
  exact binVal_injective hbin

private lemma rankNat_update_lt {m : ℕ} {w : (Fin m → ZMod 2) → ℕ} {i : Fin m}
    (h_lt : ∀ u v : Fin m → ZMod 2, u i = 1 → v i = 1 →
      w u < w v → w (Function.update u i 0) < w (Function.update v i 0))
    (h_eq : ∀ u v : Fin m → ZMod 2, u i = 1 → v i = 1 →
      w u = w v → w (Function.update u i 0) = w (Function.update v i 0))
    {u v : Fin m → ZMod 2} (hu : u i = 1) (hv : v i = 1) (huv : rankNat w u < rankNat w v) :
    rankNat w (Function.update u i 0) < rankNat w (Function.update v i 0) := by
  simp only [rankNat] at huv ⊢
  rw [mul_add_lt_mul_add_iff (binVal_lt_two_pow _) (binVal_lt_two_pow _)] at huv ⊢
  rcases huv with hw | ⟨hw_eq, hbin⟩
  · exact Or.inl (h_lt u v hu hv hw)
  · refine Or.inr ⟨h_eq u v hu hv hw_eq, ?_⟩
    have heq_u := binVal_eq_two_pow_add_update hu
    have heq_v := binVal_eq_two_pow_add_update hv
    omega

private def anfCoeff {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) (v : Fin m → ZMod 2) : ZMod 2 :=
  (TauCeti.monomialFunBasis (ZMod 2) m).repr f (reducedExpEquiv v)

private lemma anfCoeff_zero {m : ℕ} (v : Fin m → ZMod 2) :
    anfCoeff (0 : (Fin m → ZMod 2) → ZMod 2) v = 0 := by
  simp [anfCoeff]

private lemma anfCoeff_add {m : ℕ} (f g : (Fin m → ZMod 2) → ZMod 2) (v : Fin m → ZMod 2) :
    anfCoeff (f + g) v = anfCoeff f v + anfCoeff g v := by
  simp [anfCoeff]

private lemma anfCoeff_smul {m : ℕ} (c : ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2)
    (v : Fin m → ZMod 2) :
    anfCoeff (c • f) v = c * anfCoeff f v := by
  simp [anfCoeff]

private lemma anfCoeff_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → (Fin m → ZMod 2) → ZMod 2) (v : Fin m → ZMod 2) :
    anfCoeff (∑ a ∈ s, g a) v = ∑ a ∈ s, anfCoeff (g a) v := by
  simp [anfCoeff]

private lemma anfCoeff_boolMonomial {m : ℕ} (u v : Fin m → ZMod 2) :
    anfCoeff (boolMonomial u) v = if u = v then 1 else 0 := by
  have heq : boolMonomial u = TauCeti.monomialFunBasis (ZMod 2) m (reducedExpEquiv u) := by
    rw [TauCeti.monomialFunBasis_apply, boolMonomial_eq_monomialFun]
    rfl
  rw [anfCoeff, heq, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : reducedExpEquiv u ≠ reducedExpEquiv v := fun h ↦ huv (reducedExpEquiv.injective h)
    rw [ite_eq_right hne, ite_eq_right huv]

private lemma sum_anfCoeff_boolMonomial {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) :
    ∑ u : Fin m → ZMod 2, anfCoeff f u • boolMonomial u = f := by
  have hbasis := (TauCeti.monomialFunBasis (ZMod 2) m).sum_repr f
  have hsum : (∑ u : Fin m → ZMod 2, anfCoeff f u • boolMonomial u) =
      ∑ idx, (TauCeti.monomialFunBasis (ZMod 2) m).repr f idx •
        TauCeti.monomialFunBasis (ZMod 2) m idx := by
    refine Fintype.sum_equiv reducedExpEquiv _ _ fun u ↦ ?_
    rw [TauCeti.monomialFunBasis_apply, boolMonomial_eq_monomialFun]
    rfl
  exact hsum.trans hbasis

private lemma eq_zero_of_forall_anfCoeff_eq_zero {m : ℕ} {f : (Fin m → ZMod 2) → ZMod 2}
    (h : ∀ v : Fin m → ZMod 2, anfCoeff f v = 0) : f = 0 := by
  rw [← sum_anfCoeff_boolMonomial f]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [h u, zero_smul]

private lemma anfCoeff_partialDeriv_of_eq_one {m : ℕ} (i : Fin m)
    (f : (Fin m → ZMod 2) → ZMod 2) {v : Fin m → ZMod 2} (hv : v i = 1) :
    anfCoeff (partialDeriv i f) v = 0 := by
  conv_lhs => rw [← sum_anfCoeff_boolMonomial f]
  rw [map_sum, anfCoeff_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [map_smul, anfCoeff_smul]
  rcases zmod_two_eq_zero_or_one (u i) with hu0 | hu1
  · rw [partialDeriv_boolMonomial_of_eq_zero hu0, anfCoeff_zero, mul_zero]
  · have hne : Function.update u i 0 ≠ v := by
      intro heq
      have hi := congrFun heq i
      simp [hv] at hi
    rw [partialDeriv_boolMonomial_of_eq_one hu1, anfCoeff_boolMonomial, ite_eq_right hne, mul_zero]

private lemma anfCoeff_partialDeriv_of_eq_zero {m : ℕ} (i : Fin m)
    (f : (Fin m → ZMod 2) → ZMod 2) {v : Fin m → ZMod 2} (hv : v i = 0) :
    anfCoeff (partialDeriv i f) v = anfCoeff f (Function.update v i 1) := by
  conv_lhs => rw [← sum_anfCoeff_boolMonomial f]
  rw [map_sum, anfCoeff_sum]
  rw [Fintype.sum_eq_single (Function.update v i 1)]
  · rw [map_smul, anfCoeff_smul]
    have hu1 : Function.update v i 1 i = 1 := Function.update_self i 1 v
    have hupd : Function.update (Function.update v i 1) i 0 = v := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [hv]
      · simp [hji]
    rw [partialDeriv_boolMonomial_of_eq_one hu1, hupd, anfCoeff_boolMonomial, ite_eq_left rfl,
      mul_one]
  · intro u hne
    rw [map_smul, anfCoeff_smul]
    rcases zmod_two_eq_zero_or_one (u i) with hu0 | hu1
    · rw [partialDeriv_boolMonomial_of_eq_zero hu0, anfCoeff_zero, mul_zero]
    · have hne' : Function.update u i 0 ≠ v := by
        intro heq
        apply hne
        ext j
        by_cases hji : j = i
        · subst hji; simp [hu1]
        · have hj := congrFun heq j
          rw [Function.update_of_ne hji] at hj
          rw [Function.update_of_ne hji]
          exact hj
      rw [partialDeriv_boolMonomial_of_eq_one hu1, anfCoeff_boolMonomial, ite_eq_right hne',
        mul_zero]

private def anfSupp {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter (fun v ↦ anfCoeff f v ≠ 0)

private lemma anfSupp_nonempty {m : ℕ} {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ≠ 0) :
    (anfSupp f).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hf
  exact eq_zero_of_forall_anfCoeff_eq_zero fun v ↦ by
    by_contra hv
    have hmem : v ∈ anfSupp f := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty v hmem

private def leadExp {m : ℕ} (w : (Fin m → ZMod 2) → ℕ)
    (f : (Fin m → ZMod 2) → ZMod 2) : Fin m → ZMod 2 :=
  if hf : (anfSupp f).Nonempty then
    Classical.choose (Finset.exists_max_image (anfSupp f) (rankNat w) hf)
  else
    0

private lemma anfCoeff_leadExp_ne_zero {m : ℕ} (w : (Fin m → ZMod 2) → ℕ)
    {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ≠ 0) :
    anfCoeff f (leadExp w f) ≠ 0 := by
  have hne := anfSupp_nonempty hf
  have hspec := (Classical.choose_spec (Finset.exists_max_image (anfSupp f) (rankNat w) hne)).1
  have hdef : leadExp w f =
      Classical.choose (Finset.exists_max_image (anfSupp f) (rankNat w) hne) :=
    dite_eq_left hne
  rw [hdef]
  exact (Finset.mem_filter.mp hspec).2

private lemma rankNat_le_leadExp {m : ℕ} (w : (Fin m → ZMod 2) → ℕ)
    {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ≠ 0) {v : Fin m → ZMod 2}
    (hv : anfCoeff f v ≠ 0) :
    rankNat w v ≤ rankNat w (leadExp w f) := by
  have hne := anfSupp_nonempty hf
  have hspec := (Classical.choose_spec (Finset.exists_max_image (anfSupp f) (rankNat w) hne)).2
  have hdef : leadExp w f =
      Classical.choose (Finset.exists_max_image (anfSupp f) (rankNat w) hne) :=
    dite_eq_left hne
  rw [hdef]
  exact hspec v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)

private lemma eq_leadExp_of_max {m : ℕ} (w : (Fin m → ZMod 2) → ℕ)
    {f : (Fin m → ZMod 2) → ZMod 2} {p : Fin m → ZMod 2}
    (hp : anfCoeff f p ≠ 0)
    (hmax : ∀ v : Fin m → ZMod 2, anfCoeff f v ≠ 0 → rankNat w v ≤ rankNat w p) :
    leadExp w f = p := by
  have hf : f ≠ 0 := fun h0 ↦ hp (by rw [h0]; exact anfCoeff_zero p)
  have h1 := rankNat_le_leadExp w hf hp
  have h2 := hmax (leadExp w f) (anfCoeff_leadExp_ne_zero w hf)
  exact rankNat_injective w (le_antisymm h2 h1)

private lemma card_le_finrank_of_leadExp_witnesses {m : ℕ} (w : (Fin m → ZMod 2) → ℕ)
    (D : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (Q : Finset (Fin m → ZMod 2))
    (hwit : ∀ q ∈ Q, ∃ g ∈ D, g ≠ 0 ∧ leadExp w g = q) :
    Q.card ≤ Module.finrank (ZMod 2) D := by
  choose g hgD hg0 hglead using fun q : Q ↦ hwit q.1 q.2
  have hlin : LinearIndependent (ZMod 2) (fun q : Q ↦ (⟨g q, hgD q⟩ : D)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne_c
    push Not at hne_c
    let S : Finset Q := Finset.univ.filter (fun q : Q ↦ c q ≠ 0)
    have hSne : S.Nonempty := by
      rcases hne_c with ⟨q₀, hq₀⟩
      exact ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
    obtain ⟨qmax, hqmax_mem, hqmax_le⟩ := Finset.exists_max_image S (fun q : Q ↦ rankNat w q.1) hSne
    have hcqmax : c qmax ≠ 0 := (Finset.mem_filter.mp hqmax_mem).2
    have hsum_val : ∑ q : Q, c q • g q = 0 := by
      have h := congrArg Subtype.val hc
      simpa using h
    have hcoeff0 : anfCoeff (∑ q : Q, c q • g q) qmax.1 = 0 := by
      rw [hsum_val]
      exact anfCoeff_zero qmax.1
    rw [anfCoeff_sum] at hcoeff0
    rw [Finset.sum_eq_single qmax] at hcoeff0
    · rw [anfCoeff_smul] at hcoeff0
      have hlead_coeff : anfCoeff (g qmax) qmax.1 ≠ 0 := by
        rw [← hglead qmax]
        exact anfCoeff_leadExp_ne_zero w (hg0 qmax)
      rcases mul_eq_zero.mp hcoeff0 with hc0 | hcoeff_zero
      · exact hcqmax hc0
      · exact hlead_coeff hcoeff_zero
    · intro q _ hq_ne
      rw [anfCoeff_smul]
      by_cases hcq : c q = 0
      · rw [hcq, zero_mul]
      · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hcq⟩
        have hle := hqmax_le q hqS
        have hlt : rankNat w q.1 < rankNat w qmax.1 := by
          have hne_rank : rankNat w q.1 ≠ rankNat w qmax.1 := fun heq ↦
            hq_ne (Subtype.ext (rankNat_injective w heq))
          omega
        have hzero : anfCoeff (g q) qmax.1 = 0 := by
          by_contra hnz
          have hle_lead := rankNat_le_leadExp w (hg0 q) hnz
          rw [hglead q] at hle_lead
          omega
        rw [hzero, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ qmax))
  simpa using hlin.fintype_card_le_finrank

/-- **Row-echelon pivot lower bound**: for any weight function $w : \mathbb{F}_2^m \to
\mathbb{N}$ and any binary linear code $\mathcal{C} \subseteq \mathbb{F}_2^m$, there exists a
pivot exponent set $P \subseteq \mathbb{F}_2^m$ of size $\#P = \dim \mathcal{C}$ such that for
every coordinate $i \in \mathrm{Fin}\, m$ where setting $u_i \leftarrow 0$ preserves strict and
equal $w$-order on $\{u_i = 1\}$, we have
$\#\{v \in P \mid v_i = 1\} \le \dim \mathcal{C}^{(\mathbf{e}_i)}$. -/
theorem exists_pivot_finset_card_le_finrank_partialDeriv {m : ℕ}
    (w : (Fin m → ZMod 2) → ℕ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) :
    ∃ P : Finset (Fin m → ZMod 2),
      P.card = Module.finrank (ZMod 2) C ∧
      ∀ i : Fin m,
        ((∀ u v : Fin m → ZMod 2, u i = 1 → v i = 1 →
            w u < w v → w (Function.update u i 0) < w (Function.update v i 0)) ∧
          (∀ u v : Fin m → ZMod 2, u i = 1 → v i = 1 →
            w u = w v → w (Function.update u i 0) = w (Function.update v i 0))) →
        (P.filter fun v ↦ v i = 1).card ≤ Module.finrank (ZMod 2) (partialDerivCode i C) := by
  classical
  let P : Finset (Fin m → ZMod 2) :=
    Finset.univ.filter (fun p ↦ ∃ f ∈ C, f ≠ 0 ∧ leadExp w f = p)
  refine ⟨P, ?_, ?_⟩
  · have hle : P.card ≤ Module.finrank (ZMod 2) C :=
      card_le_finrank_of_leadExp_witnesses w C P fun p hp ↦ (Finset.mem_filter.mp hp).2
    let proj : C →ₗ[ZMod 2] (P → ZMod 2) :=
      { toFun := fun f p ↦ anfCoeff f.1 p.1
        map_add' := fun f g ↦ by ext p; exact anfCoeff_add f.1 g.1 p.1
        map_smul' := fun c f ↦ by ext p; exact anfCoeff_smul c f.1 p.1 }
    have hproj_inj : Function.Injective proj := by
      intro f g hfg
      apply Subtype.ext
      rw [← sub_eq_zero]
      by_contra hne
      let d := f.1 - g.1
      have hdC : d ∈ C := C.sub_mem f.2 g.2
      let p₀ := leadExp w d
      have hp₀P : p₀ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, d, hdC, hne, rfl⟩
      have hzero : anfCoeff d p₀ = 0 := by
        have h := congrFun hfg ⟨p₀, hp₀P⟩
        have hsub : f.1 - g.1 = f.1 + (-1 : ZMod 2) • g.1 := by
          ext x
          simp [sub_eq_add_neg]
        change anfCoeff (f.1 - g.1) p₀ = 0
        rw [hsub, anfCoeff_add, anfCoeff_smul]
        have hf_eq : anfCoeff f.1 p₀ = anfCoeff g.1 p₀ := h
        rw [hf_eq]
        rcases zmod_two_eq_zero_or_one (anfCoeff g.1 p₀) with h0 | h1
        · rw [h0]; rfl
        · rw [h1]; rfl
      exact anfCoeff_leadExp_ne_zero w hne hzero
    have hge : Module.finrank (ZMod 2) C ≤ P.card := by
      have h := LinearMap.finrank_le_finrank_of_injective hproj_inj
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    exact le_antisymm hle hge
  · intro i ⟨h_lt, h_eq⟩
    rw [partialDerivCode_eq_map_dirDeriv]
    let Pi := P.filter (fun p ↦ p i = 1)
    let Qi := Pi.image (fun p ↦ Function.update p i 0)
    have hcard_eq : Pi.card = Qi.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro u hu v hv h
      exact injOn_update_zero i (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 h
    rw [hcard_eq]
    refine card_le_finrank_of_leadExp_witnesses w (C.map (partialDeriv i)) Qi ?_
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp_mem, rfl⟩
    rcases Finset.mem_filter.mp hp_mem with ⟨hpP, hpi⟩
    rcases (Finset.mem_filter.mp hpP).2 with ⟨f, hfC, hf0, hflead⟩
    let p₀ := Function.update p i 0
    have hp₀_zero : p₀ i = 0 := Function.update_self i 0 p
    have hp₀_upd : Function.update p₀ i 1 = p := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [p₀, hpi]
      · simp [p₀, hji]
    have hcoeff_p₀ : anfCoeff (partialDeriv i f) p₀ ≠ 0 := by
      rw [anfCoeff_partialDeriv_of_eq_zero i f hp₀_zero, hp₀_upd, ← hflead]
      exact anfCoeff_leadExp_ne_zero w hf0
    have hlead_deriv : leadExp w (partialDeriv i f) = p₀ := by
      refine eq_leadExp_of_max w hcoeff_p₀ fun v hv ↦ ?_
      have hvi_ne1 : v i ≠ 1 := fun hv1 ↦ hv (anfCoeff_partialDeriv_of_eq_one i f hv1)
      have hvi0 : v i = 0 := by
        rcases zmod_two_eq_zero_or_one (v i) with h0 | h1
        · exact h0
        · exact False.elim (hvi_ne1 h1)
      rw [anfCoeff_partialDeriv_of_eq_zero i f hvi0] at hv
      have hle_p : rankNat w (Function.update v i 1) ≤ rankNat w p := by
        rw [← hflead]
        exact rankNat_le_leadExp w hf0 hv
      by_cases heq_upd : Function.update v i 1 = p
      · have hv_eq : v = p₀ := by
          ext j
          by_cases hji : j = i
          · subst hji; rw [hvi0, hp₀_zero]
          · have hj := congrFun heq_upd j
            rw [Function.update_of_ne hji] at hj
            dsimp only [p₀]
            rw [Function.update_of_ne hji]
            exact hj
        rw [hv_eq]
      · have hlt_p : rankNat w (Function.update v i 1) < rankNat w p := by
          have hne_r : rankNat w (Function.update v i 1) ≠ rankNat w p := fun heq ↦
            heq_upd (rankNat_injective w heq)
          omega
        have hlt_p₀ := rankNat_update_lt h_lt h_eq (Function.update_self i 1 v) hpi hlt_p
        have hupd_v : Function.update (Function.update v i 1) i 0 = v := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [hvi0]
          · simp [hji]
        rw [hupd_v] at hlt_p₀
        exact le_of_lt hlt_p₀
    have hg0 : partialDeriv i f ≠ 0 := fun h0 ↦ hcoeff_p₀ (by rw [h0]; exact anfCoeff_zero p₀)
    exact ⟨partialDeriv i f, Submodule.mem_map_of_mem hfC, hg0, hlead_deriv⟩

end PivotBound

end Papers.arxiv_2104_06084
