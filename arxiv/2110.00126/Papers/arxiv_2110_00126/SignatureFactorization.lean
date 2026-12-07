module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Legat, Julien M. Hendrickx,
   "Path-Based Conditions for Local Network Identifiability -- Full Version", arXiv:2110.00126,
   https://arxiv.org/abs/2110.00126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Balanced Assignations, Fiberwise Sign Factorization, and Determinant Grouping

This module develops the combinatorial permutation and determinant identities needed for the
path-based conditions of Legat and Hendrickx (*Path-Based Conditions for Local Network
Identifiability -- Full Version*, `arXiv:2110.00126v1`, 2021-09-30):

1. **Balanced assignations**: `Papers.arxiv_2110_00126.IsBalancedFirst` (each excitation `b : B`
   receives `Fintype.card C` unknown edges) and `Papers.arxiv_2110_00126.IsBalancedSecond`
   (each measurement `c : C` receives `Fintype.card B` unknown edges).
2. **Fiberwise sign decomposition (`Appendix Lemma B.1`)**:
   Given a fixed reference bijection `σ₀ : E ≃ B × C` and an arbitrary bijection `σ : E ≃ B × C`
   with first projection `σB := Prod.fst ∘ σ` and second projection `σC := Prod.snd ∘ σ`, the
   permutation `σ₀.trans σ.symm` factors via the canonical `σB`-adapted bijection
   `refEquivOfBalancedFirst σB` into a `σB`-dependent sign and the product of fiberwise
   measurement permutations (`sign_trans_symm_eq_prod_fiberMeas`). The dual factorization along
   `σC` holds identically (`sign_trans_symm_eq_prod_fiberExc`).
3. **Determinant grouping over arbitrary commutative rings (`Eq. (15)`)**:
   For matrices `A' : Matrix E B R` and `A : Matrix C E R` and a bijection `σ₀ : E ≃ B × C`, the
   determinant of `M (b, c) α = A' α b * A c α` expands as both a sum over balanced excitation
   assignations `σB` weighted by `∏ b, det (A_{C, σB⁻¹(b)})` (`det_entryMul_eq_sum_balancedFirst`)
   and a sum over balanced measurement assignations `σC` weighted by `∏ c, det (A'_{σC⁻¹(c), B})`
   (`det_entryMul_eq_sum_balancedSecond`).
4. **Sharpness counterexample to the literal global ordering claim in Appendix Lemma B.1**:
   Using a fixed global ordering on `E` for the fiberwise sub-assignations `σ_{C, b}` and
   `σ_{B, c}` without accounting for the permutation aligning `σB` (and `σC`) to the grid
   violates `sgn(σ) = (∏ c, sgn(σ_{B, c})) * (∏ b, sgn(σ_{C, b}))` on `B = C = Fin 2`
   (`sign_fiberwise_naive_counterexample`).

## Main declarations

- `Papers.arxiv_2110_00126.IsBalancedFirst`, `Papers.arxiv_2110_00126.IsBalancedSecond`,
  `Papers.arxiv_2110_00126.card_eq_mul_of_isBalancedFirst`,
  `Papers.arxiv_2110_00126.card_eq_mul_of_isBalancedSecond`.
- `Papers.arxiv_2110_00126.equivProdEquivSigmaFiberMeas`,
  `Papers.arxiv_2110_00126.equivProdEquivSigmaFiberExc`.
- `Papers.arxiv_2110_00126.sign_trans_symm_eq_prod_fiberMeas`,
  `Papers.arxiv_2110_00126.sign_trans_symm_eq_prod_fiberExc`.
- `Papers.arxiv_2110_00126.det_entryMul_eq_sum_balancedFirst`,
  `Papers.arxiv_2110_00126.det_entryMul_eq_sum_balancedSecond`.
- `Papers.arxiv_2110_00126.sign_fiberwise_naive_counterexample`.

## Source correspondence

- `7-appendix.tex`: Lemma B.1, equations `(12)`–`(15)`, and the squared-determinant grouping
  in the proof of Theorem IV.1.

## Implementation notes

- Appendix Lemma B.1 (`7-appendix.tex`)
  asserts `sgn(σ) = (∏ c, sgn(σ_{B, c})) * (∏ b, sgn(σ_{C, b}))` with `σ_{C, b}` and `σ_{B, c}`
  defined on the subsets `σB⁻¹(b)` and `σC⁻¹(c)`. On `B = C = Fin 2`, choosing `σ` to swap
  `(0, 1)` and `(1, 0)` while fixing `(0, 0)` and `(1, 1)` gives `sgn(σ) = -1` whereas both
  fiberwise products have sign `+1` (`sign_fiberwise_naive_counterexample`). The proof of Lemma IV.2
  only needs the one-sided factorization `sgn(σ) = sgn(σ_ref(σB)) * ∏ b, sgn(σ_{C, b})`, where
  `σ_ref(σB)` depends solely on `σB`, which holds unconditionally
  (`sign_trans_symm_eq_prod_fiberMeas`).
-/

public section

namespace Papers.arxiv_2110_00126

section BalancedAssignations

/-- An excitation assignation `σB : E → B` is balanced (assigning `|C|` edges to each `b : B`)
if every fiber `σB ⁻¹' {b}` has cardinality `Fintype.card C`. -/
def IsBalancedFirst {E B C : Type*} [Fintype E] [Fintype C] [DecidableEq B] (σB : E → B) : Prop :=
  ∀ b : B, (Finset.univ.filter fun e : E ↦ σB e = b).card = Fintype.card C

lemma isBalancedFirst_def {E B C : Type*} [Fintype E] [Fintype C] [DecidableEq B] (σB : E → B) :
    IsBalancedFirst (C := C) σB ↔
      ∀ b : B, (Finset.univ.filter fun e : E ↦ σB e = b).card = Fintype.card C := Iff.rfl

instance instDecidablePredIsBalancedFirst {E B C : Type*} [Fintype E] [Fintype B] [Fintype C]
    [DecidableEq B] : DecidablePred (IsBalancedFirst (E := E) (B := B) (C := C)) :=
  fun _ ↦ decidable_of_iff' _ (isBalancedFirst_def _)

/-- A measurement assignation `σC : E → C` is balanced (assigning `|B|` edges to each `c : C`)
if every fiber `σC ⁻¹' {c}` has cardinality `Fintype.card B`. -/
def IsBalancedSecond {E B C : Type*} [Fintype E] [Fintype B] [DecidableEq C] (σC : E → C) : Prop :=
  ∀ c : C, (Finset.univ.filter fun e : E ↦ σC e = c).card = Fintype.card B

lemma isBalancedSecond_def {E B C : Type*} [Fintype E] [Fintype B] [DecidableEq C] (σC : E → C) :
    IsBalancedSecond (B := B) σC ↔
      ∀ c : C, (Finset.univ.filter fun e : E ↦ σC e = c).card = Fintype.card B := Iff.rfl

instance instDecidablePredIsBalancedSecond {E B C : Type*} [Fintype E] [Fintype B] [Fintype C]
    [DecidableEq C] : DecidablePred (IsBalancedSecond (E := E) (B := B) (C := C)) :=
  fun _ ↦ decidable_of_iff' _ (isBalancedSecond_def _)

/-- Any bijection `σ : E ≃ B × C` induces a balanced first assignation `Prod.fst ∘ σ`. -/
theorem isBalancedFirst_fst_of_equiv {E B C : Type*} [Fintype E] [Fintype C]
    [DecidableEq B] (σ : E ≃ B × C) :
    IsBalancedFirst (C := C) (fun e ↦ (σ e).1) := by
  classical
  let _ : Fintype (B × C) := Fintype.ofEquiv E σ
  intro b
  have hcard : (Finset.univ.filter fun e : E ↦ (σ e).1 = b).card =
      (Finset.univ.filter fun p : B × C ↦ p.1 = b).card := by
    refine Finset.card_bij (fun e _ ↦ σ e) (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ σ.injective h)
      (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨σ.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp]⟩, by simp⟩
  rw [hcard]
  have heq : (Finset.univ.filter fun p : B × C ↦ p.1 = b) = ({b} : Finset B) ×ˢ Finset.univ := by
    ext ⟨b', c'⟩; simp [eq_comm]
  rw [heq, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ]

/-- Any bijection `σ : E ≃ B × C` induces a balanced second assignation `Prod.snd ∘ σ`. -/
theorem isBalancedSecond_snd_of_equiv {E B C : Type*} [Fintype E] [Fintype B]
    [DecidableEq C] (σ : E ≃ B × C) :
    IsBalancedSecond (B := B) (fun e ↦ (σ e).2) := by
  classical
  let _ : Fintype (B × C) := Fintype.ofEquiv E σ
  intro c
  have hcard : (Finset.univ.filter fun e : E ↦ (σ e).2 = c).card =
      (Finset.univ.filter fun p : B × C ↦ p.2 = c).card := by
    refine Finset.card_bij (fun e _ ↦ σ e) (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ σ.injective h)
      (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨σ.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp]⟩, by simp⟩
  rw [hcard]
  have heq : (Finset.univ.filter fun p : B × C ↦ p.2 = c) = Finset.univ ×ˢ ({c} : Finset C) := by
    ext ⟨b', c'⟩; simp [eq_comm]
  rw [heq, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_univ]

/-- If `E → B` admits a balanced first assignation, then `|E| = |B| * |C|`. -/
theorem card_eq_mul_of_isBalancedFirst {E B C : Type*} [Fintype E] [Fintype B] [Fintype C]
    [DecidableEq B] {σB : E → B} (h : IsBalancedFirst (C := C) σB) :
    Fintype.card E = Fintype.card B * Fintype.card C := by
  have hsum := Finset.card_eq_sum_card_fiberwise (f := σB) (s := Finset.univ) (t := Finset.univ)
    (fun e _ ↦ Finset.mem_univ (σB e))
  rw [Finset.card_univ] at hsum
  rw [hsum]
  simp only [Finset.sum_congr rfl (fun b _ ↦ h b), Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- If `E → C` admits a balanced second assignation, then `|E| = |B| * |C|`. -/
theorem card_eq_mul_of_isBalancedSecond {E B C : Type*} [Fintype E] [Fintype B] [Fintype C]
    [DecidableEq C] {σC : E → C} (h : IsBalancedSecond (B := B) σC) :
    Fintype.card E = Fintype.card B * Fintype.card C := by
  have hsum := Finset.card_eq_sum_card_fiberwise (f := σC) (s := Finset.univ) (t := Finset.univ)
    (fun e _ ↦ Finset.mem_univ (σC e))
  rw [Finset.card_univ] at hsum
  rw [hsum]
  simp only [Finset.sum_congr rfl (fun c _ ↦ h c), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

end BalancedAssignations

section FiberDecompositions

/-- The subtype of elements in `E` assigned to `b : B` by `σB : E → B`. -/
abbrev FiberFirst {E B : Type*} (σB : E → B) (b : B) := {e : E // σB e = b}

/-- The subtype of elements in `E` assigned to `c : C` by `σC : E → C`. -/
abbrev FiberSecond {E C : Type*} (σC : E → C) (c : C) := {e : E // σC e = c}

private lemma dep_fiberFirst_apply {E B C : Type*} {σB : E → B}
    (f : ∀ b : B, FiberFirst σB b ≃ C) {b : B} (x : FiberFirst σB b) :
    f (σB x.1) ⟨x.1, rfl⟩ = f b x := by
  cases x with | mk e he => subst he; rfl

private lemma dep_fiberSecond_apply {E B C : Type*} {σC : E → C}
    (f : ∀ c : C, FiberSecond σC c ≃ B) {c : C} (x : FiberSecond σC c) :
    f (σC x.1) ⟨x.1, rfl⟩ = f c x := by
  cases x with | mk e he => subst he; rfl

/-- Canonical equivalence `E ≃ Σ b, FiberFirst σB b`. -/
@[expose] def sigmaFiberFirstEquiv {E B : Type*} (σB : E → B) :
    E ≃ Σ b : B, FiberFirst σB b where
  toFun e := ⟨σB e, ⟨e, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := fun ⟨_, _, rfl⟩ ↦ rfl

/-- Canonical equivalence `E ≃ Σ c, FiberSecond σC c`. -/
@[expose] def sigmaFiberSecondEquiv {E C : Type*} (σC : E → C) :
    E ≃ Σ c : C, FiberSecond σC c where
  toFun e := ⟨σC e, ⟨e, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := fun ⟨_, _, rfl⟩ ↦ rfl

/-- Canonical reference bijection `E ≃ B × C` associated purely with a balanced excitation
assignation `σB : E → B`, having first projection `σB`. -/
noncomputable def refEquivOfBalancedFirst {E B C : Type*} [Fintype E] [Fintype C]
    [DecidableEq B] {σB : E → B} (hB : IsBalancedFirst (C := C) σB) : E ≃ B × C := by
  classical
  let φ : ∀ b : B, FiberFirst σB b ≃ C := fun b ↦
    Fintype.equivOfCardEq (by
      change Fintype.card {e : E // σB e = b} = Fintype.card C
      rw [Fintype.card_subtype]
      exact hB b)
  exact
    { toFun e := (σB e, φ (σB e) ⟨e, rfl⟩)
      invFun p := ((φ p.1).symm p.2).1
      left_inv e := congrArg Subtype.val ((φ (σB e)).symm_apply_apply ⟨e, rfl⟩)
      right_inv := fun ⟨b, c⟩ ↦ by
        dsimp
        set x : FiberFirst σB b := (φ b).symm c
        ext
        · exact x.2
        · dsimp; rw [dep_fiberFirst_apply φ x]; exact (φ b).apply_symm_apply c }

@[simp] theorem refEquivOfBalancedFirst_fst {E B C : Type*} [Fintype E] [Fintype C]
    [DecidableEq B] {σB : E → B} (hB : IsBalancedFirst (C := C) σB) (e : E) :
    (refEquivOfBalancedFirst hB e).1 = σB e := by
  dsimp [refEquivOfBalancedFirst]

/-- Canonical reference bijection `E ≃ B × C` associated purely with a balanced measurement
assignation `σC : E → C`, having second projection `σC`. -/
noncomputable def refEquivOfBalancedSecond {E B C : Type*} [Fintype E] [Fintype B]
    [DecidableEq C] {σC : E → C} (hC : IsBalancedSecond (B := B) σC) : E ≃ B × C := by
  classical
  let φ : ∀ c : C, FiberSecond σC c ≃ B := fun c ↦
    Fintype.equivOfCardEq (by
      change Fintype.card {e : E // σC e = c} = Fintype.card B
      rw [Fintype.card_subtype]
      exact hC c)
  exact
    { toFun e := (φ (σC e) ⟨e, rfl⟩, σC e)
      invFun p := ((φ p.2).symm p.1).1
      left_inv e := congrArg Subtype.val ((φ (σC e)).symm_apply_apply ⟨e, rfl⟩)
      right_inv := fun ⟨b, c⟩ ↦ by
        dsimp
        set x : FiberSecond σC c := (φ c).symm b
        ext
        · dsimp; rw [dep_fiberSecond_apply φ x]; exact (φ c).apply_symm_apply b
        · exact x.2 }

@[simp] theorem refEquivOfBalancedSecond_snd {E B C : Type*} [Fintype E] [Fintype B]
    [DecidableEq C] {σC : E → C} (hC : IsBalancedSecond (B := B) σC) (e : E) :
    (refEquivOfBalancedSecond hC e).2 = σC e := by
  dsimp [refEquivOfBalancedSecond]

/-- Given a bijection `σ : E ≃ B × C` with first projection `σB`, the induced fiberwise bijection
from `FiberFirst σB b` to `C`. -/
@[expose] def fiberMeasEquiv {E B C : Type*} {σB : E → B} (σ : E ≃ B × C)
    (hσ : ∀ e, (σ e).1 = σB e) (b : B) : FiberFirst σB b ≃ C where
  toFun x := (σ x.1).2
  invFun c := ⟨σ.symm (b, c), by rw [← hσ, σ.apply_symm_apply]⟩
  left_inv x := by
    ext
    have hpair : (b, (σ x.1).2) = σ x.1 := Prod.ext ((hσ x.1).trans x.2).symm rfl
    dsimp; rw [hpair, σ.symm_apply_apply]
  right_inv c := by dsimp; rw [σ.apply_symm_apply]

@[simp] theorem fiberMeasEquiv_apply {E B C : Type*} {σB : E → B} (σ : E ≃ B × C)
    (hσ : ∀ e, (σ e).1 = σB e) (b : B) (x : FiberFirst σB b) :
    fiberMeasEquiv σ hσ b x = (σ x.1).2 := rfl

/-- Given a bijection `σ : E ≃ B × C` with second projection `σC`, the induced fiberwise bijection
from `FiberSecond σC c` to `B`. -/
@[expose] def fiberExcEquiv {E B C : Type*} {σC : E → C} (σ : E ≃ B × C)
    (hσ : ∀ e, (σ e).2 = σC e) (c : C) : FiberSecond σC c ≃ B where
  toFun x := (σ x.1).1
  invFun b := ⟨σ.symm (b, c), by rw [← hσ, σ.apply_symm_apply]⟩
  left_inv x := by
    ext
    have hpair : ((σ x.1).1, c) = σ x.1 := Prod.ext rfl ((hσ x.1).trans x.2).symm
    dsimp; rw [hpair, σ.symm_apply_apply]
  right_inv b := by dsimp; rw [σ.apply_symm_apply]

@[simp] theorem fiberExcEquiv_apply {E B C : Type*} {σC : E → C} (σ : E ≃ B × C)
    (hσ : ∀ e, (σ e).2 = σC e) (c : C) (x : FiberSecond σC c) :
    fiberExcEquiv σ hσ c x = (σ x.1).1 := rfl

/-- Equivalence between bijections `σ : E ≃ B × C` with first projection `σB` and families of
fiberwise bijections `∀ b, FiberFirst σB b ≃ C`. -/
def equivProdEquivSigmaFiberMeas {E B C : Type*} (σB : E → B) :
    {σ : E ≃ B × C // ∀ e, (σ e).1 = σB e} ≃ (∀ b : B, FiberFirst σB b ≃ C) where
  toFun σ := fiberMeasEquiv σ.1 σ.2
  invFun τ :=
    ⟨{ toFun e := (σB e, τ (σB e) ⟨e, rfl⟩)
       invFun p := ((τ p.1).symm p.2).1
       left_inv e := by
         dsimp
         exact congrArg Subtype.val ((τ (σB e)).symm_apply_apply ⟨e, rfl⟩)
       right_inv := fun ⟨b, c⟩ ↦ by
         dsimp
         set x : FiberFirst σB b := (τ b).symm c
         ext
         · exact x.2
         · dsimp; rw [dep_fiberFirst_apply τ x]; exact (τ b).apply_symm_apply c },
     fun _ ↦ rfl⟩
  left_inv := fun ⟨σ, hσ⟩ ↦ by
    ext e
    · exact (hσ e).symm
    · rfl
  right_inv τ := by
    ext b x
    dsimp [fiberMeasEquiv]
    cases x with | mk e he => subst he; rfl

/-- Equivalence between bijections `σ : E ≃ B × C` with second projection `σC` and families of
fiberwise bijections `∀ c, FiberSecond σC c ≃ B`. -/
def equivProdEquivSigmaFiberExc {E B C : Type*} (σC : E → C) :
    {σ : E ≃ B × C // ∀ e, (σ e).2 = σC e} ≃ (∀ c : C, FiberSecond σC c ≃ B) where
  toFun σ := fiberExcEquiv σ.1 σ.2
  invFun τ :=
    ⟨{ toFun e := (τ (σC e) ⟨e, rfl⟩, σC e)
       invFun p := ((τ p.2).symm p.1).1
       left_inv e := by
         dsimp
         exact congrArg Subtype.val ((τ (σC e)).symm_apply_apply ⟨e, rfl⟩)
       right_inv := fun ⟨b, c⟩ ↦ by
         dsimp
         set x : FiberSecond σC c := (τ c).symm b
         ext
         · dsimp; rw [dep_fiberSecond_apply τ x]; exact (τ c).apply_symm_apply b
         · exact x.2 },
     fun _ ↦ rfl⟩
  left_inv := fun ⟨σ, hσ⟩ ↦ by
    ext e
    · rfl
    · exact (hσ e).symm
  right_inv τ := by
    ext c x
    dsimp [fiberExcEquiv]
    cases x with | mk e he => subst he; rfl

end FiberDecompositions

section SignFactorization

variable {E B C : Type*} [Fintype E] [Fintype B] [Fintype C] [DecidableEq E] [DecidableEq B]
  [DecidableEq C]

private def blockPermLeft {α β : Type*} (π : α → Equiv.Perm β) : Equiv.Perm (α × β) where
  toFun p := (p.1, π p.1 p.2)
  invFun p := (p.1, (π p.1).symm p.2)
  left_inv := fun ⟨a, b⟩ ↦ by simp
  right_inv := fun ⟨a, b⟩ ↦ by simp

private def blockPermRight {α β : Type*} (π : β → Equiv.Perm α) : Equiv.Perm (α × β) where
  toFun p := (π p.2 p.1, p.2)
  invFun p := ((π p.2).symm p.1, p.2)
  left_inv := fun ⟨a, b⟩ ↦ by simp
  right_inv := fun ⟨a, b⟩ ↦ by simp

private lemma sign_trans_trans_symm {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (σ : X ≃ Y) (τ : Equiv.Perm Y) :
    Equiv.Perm.sign ((σ.trans τ).trans σ.symm) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : (σ.trans (1 : Equiv.Perm Y)).trans σ.symm = 1 := by ext x; simp
    rw [h1, map_one, map_one]
  | swap_mul ρ a b hab ih =>
    have hmul : (σ.trans (Equiv.swap a b * ρ)).trans σ.symm =
        ((σ.trans (Equiv.swap a b)).trans σ.symm) * ((σ.trans ρ).trans σ.symm) := by
      ext x
      simp only [Equiv.trans_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
    have hswap : (σ.trans (Equiv.swap a b)).trans σ.symm = Equiv.swap (σ.symm a) (σ.symm b) := by
      ext x
      simp only [Equiv.trans_apply, Equiv.swap_apply_def]
      by_cases h1 : σ x = a
      · have hxa : x = σ.symm a := σ.injective (by simp [h1])
        simp [hxa]
      · by_cases h2 : σ x = b
        · have hxb : x = σ.symm b := σ.injective (by simp [h2])
          simp [hxb, hab.symm]
        · have hxne1 : ¬x = σ.symm a := fun h ↦ h1 (σ.eq_symm_apply.mp h)
          have hxne2 : ¬x = σ.symm b := fun h ↦ h2 (σ.eq_symm_apply.mp h)
          simp [h1, h2, hxne1, hxne2]
    rw [hmul, map_mul, hswap, Equiv.Perm.sign_swap (σ.symm.injective.ne hab), map_mul,
      Equiv.Perm.sign_swap hab, ih]

private lemma blockPermLeft_single {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] (a₀ : α) (τ : Equiv.Perm β) :
    Equiv.Perm.sign (blockPermLeft (Function.update (fun _ ↦ 1) a₀ τ)) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : blockPermLeft (Function.update (fun _ : α ↦ (1 : Equiv.Perm β)) a₀ 1) = 1 := by
      ext ⟨a, b⟩ <;> simp [blockPermLeft, Function.update_apply]
    rw [h1, map_one, map_one]
  | swap_mul ρ b₁ b₂ hb ih =>
    have hmul : blockPermLeft (Function.update (fun _ ↦ 1) a₀ (Equiv.swap b₁ b₂ * ρ)) =
        Equiv.swap (a₀, b₁) (a₀, b₂) * blockPermLeft (Function.update (fun _ ↦ 1) a₀ ρ) := by
      ext ⟨a, b⟩
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPermLeft, Equiv.coe_fn_mk,
          Equiv.swap_apply_def, Prod.mk.injEq]
        split_ifs with h1 h2
        · exact h1.1
        · exact h2.1
        · rfl
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPermLeft, Equiv.coe_fn_mk,
          Function.update_apply, Equiv.swap_apply_def, Prod.mk.injEq]
        by_cases ha : a = a₀
        · subst ha
          simp only [↓reduceIte, true_and, Equiv.Perm.mul_apply]
          split_ifs with h1 h2
          · rw [h1, Equiv.swap_apply_left]
          · rw [h2, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        · simp [ha]
    have hne : (a₀, b₁) ≠ (a₀, b₂) := fun h ↦ hb (Prod.ext_iff.mp h).2
    rw [hmul, map_mul, Equiv.Perm.sign_swap hne, map_mul, Equiv.Perm.sign_swap hb, ih]

private lemma sign_blockPermLeft {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (π : α → Equiv.Perm β) :
    Equiv.Perm.sign (blockPermLeft π) = ∏ a : α, Equiv.Perm.sign (π a) := by
  classical
  have hfac : ∀ s : Finset α,
      Equiv.Perm.sign (blockPermLeft (fun a ↦ if a ∈ s then π a else 1)) =
        ∏ a ∈ s, Equiv.Perm.sign (π a) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have hid : blockPermLeft (fun _ : α ↦ (1 : Equiv.Perm β)) = 1 := by
        ext ⟨a, b⟩ <;> rfl
      simp [hid]
    | @insert a₀ s ha₀ ih =>
      rw [Finset.prod_insert ha₀, ← ih]
      have hmul : blockPermLeft (fun a ↦ if a ∈ insert a₀ s then π a else 1) =
          blockPermLeft (Function.update (fun _ ↦ 1) a₀ (π a₀)) *
            blockPermLeft (fun a ↦ if a ∈ s then π a else 1) := by
        ext ⟨a, b⟩
        · rfl
        · dsimp [blockPermLeft]
          by_cases ha : a = a₀
          · subst ha; simp [ha₀]
          · simp [ha]
      rw [hmul, map_mul, blockPermLeft_single]
  simpa using hfac Finset.univ

private lemma sign_blockPermRight {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (π : β → Equiv.Perm α) :
    Equiv.Perm.sign (blockPermRight π) = ∏ b : β, Equiv.Perm.sign (π b) := by
  have hconj : blockPermRight π =
      ((Equiv.prodComm α β).trans (blockPermLeft π)).trans (Equiv.prodComm α β).symm := by
    ext ⟨a, b⟩ <;> rfl
  rw [hconj, sign_trans_trans_symm, sign_blockPermLeft]

/-- **One-sided fiberwise sign decomposition along `σB` (repaired Appendix Lemma B.1)**:
For any reference bijection `σ₀ : E ≃ B × C` and any bijection `σ : E ≃ B × C` with first
projection `σB`, `sign (σ₀.trans σ.symm)` factors as
`sign (σ₀.trans (refEquivOfBalancedFirst hB).symm)` times the product over `b : B` of
`sign ((fiberMeasEquiv σ ... b).symm.trans (fiberMeasEquiv (refEquivOfBalancedFirst hB) ... b))`. -/
theorem sign_trans_symm_eq_prod_fiberMeas (σ₀ σ : E ≃ B × C) :
    let σB : E → B := fun e ↦ (σ e).1
    let hB : IsBalancedFirst (C := C) σB := isBalancedFirst_fst_of_equiv σ
    let σ_ref : E ≃ B × C := refEquivOfBalancedFirst hB
    Equiv.Perm.sign (σ₀.trans σ.symm) =
      Equiv.Perm.sign (σ₀.trans σ_ref.symm) *
        ∏ b : B, Equiv.Perm.sign
          ((fiberMeasEquiv (σB := σB) σ (fun _ ↦ rfl) b).symm.trans
            (fiberMeasEquiv (σB := σB) σ_ref (refEquivOfBalancedFirst_fst hB) b)) := by
  intro σB hB σ_ref
  let π : B → Equiv.Perm C := fun b ↦
    (fiberMeasEquiv (σB := σB) σ (fun _ ↦ rfl) b).symm.trans
      (fiberMeasEquiv (σB := σB) σ_ref (refEquivOfBalancedFirst_fst hB) b)
  have h_ref : σ.trans (blockPermLeft π) = σ_ref := by
    ext e
    · exact (refEquivOfBalancedFirst_fst hB e).symm
    · change (fiberMeasEquiv (σB := σB) σ_ref (refEquivOfBalancedFirst_fst hB) (σ e).1)
        ((fiberMeasEquiv (σB := σB) σ (fun _ ↦ rfl) (σ e).1).symm (σ e).2) = (σ_ref e).2
      have h1 : (fiberMeasEquiv (σB := σB) σ (fun _ ↦ rfl) (σ e).1).symm (σ e).2 = ⟨e, rfl⟩ := by
        apply (fiberMeasEquiv (σB := σB) σ (fun _ ↦ rfl) (σ e).1).injective
        simp
      rw [h1]
      rfl
  have h_decomp : σ₀.trans σ.symm =
      ((σ.trans (blockPermLeft π)).trans σ.symm) * (σ₀.trans σ_ref.symm) := by
    ext e
    simp only [Equiv.trans_apply, Equiv.Perm.mul_apply]
    have hinv : σ (σ_ref.symm (σ₀ e)) = (blockPermLeft π).symm (σ₀ e) := by
      have hsymm : σ_ref.symm = (blockPermLeft π).symm.trans σ.symm := by
        rw [← h_ref]; ext p; simp
      rw [hsymm, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hinv, Equiv.apply_symm_apply]
  rw [h_decomp, map_mul, sign_trans_trans_symm, sign_blockPermLeft, mul_comm]

/-- **One-sided fiberwise sign decomposition along `σC` (dual Appendix Lemma B.1)**:
For any reference bijection `σ₀ : E ≃ B × C` and any bijection `σ : E ≃ B × C` with second
projection `σC`, `sign (σ₀.trans σ.symm)` factors as
`sign (σ₀.trans (refEquivOfBalancedSecond hC).symm)` times the product over `c : C` of
`sign ((fiberExcEquiv σ ... c).symm.trans (fiberExcEquiv (refEquivOfBalancedSecond hC) ... c))`. -/
theorem sign_trans_symm_eq_prod_fiberExc (σ₀ σ : E ≃ B × C) :
    let σC : E → C := fun e ↦ (σ e).2
    let hC : IsBalancedSecond (B := B) σC := isBalancedSecond_snd_of_equiv σ
    let σ_ref : E ≃ B × C := refEquivOfBalancedSecond hC
    Equiv.Perm.sign (σ₀.trans σ.symm) =
      Equiv.Perm.sign (σ₀.trans σ_ref.symm) *
        ∏ c : C, Equiv.Perm.sign
          ((fiberExcEquiv (σC := σC) σ (fun _ ↦ rfl) c).symm.trans
            (fiberExcEquiv (σC := σC) σ_ref (refEquivOfBalancedSecond_snd hC) c)) := by
  intro σC hC σ_ref
  let π : C → Equiv.Perm B := fun c ↦
    (fiberExcEquiv (σC := σC) σ (fun _ ↦ rfl) c).symm.trans
      (fiberExcEquiv (σC := σC) σ_ref (refEquivOfBalancedSecond_snd hC) c)
  have h_ref : σ.trans (blockPermRight π) = σ_ref := by
    ext e
    · change (fiberExcEquiv (σC := σC) σ_ref (refEquivOfBalancedSecond_snd hC) (σ e).2)
        ((fiberExcEquiv (σC := σC) σ (fun _ ↦ rfl) (σ e).2).symm (σ e).1) = (σ_ref e).1
      have h1 : (fiberExcEquiv (σC := σC) σ (fun _ ↦ rfl) (σ e).2).symm (σ e).1 = ⟨e, rfl⟩ := by
        apply (fiberExcEquiv (σC := σC) σ (fun _ ↦ rfl) (σ e).2).injective
        simp
      rw [h1]
      rfl
    · exact (refEquivOfBalancedSecond_snd hC e).symm
  have h_decomp : σ₀.trans σ.symm =
      ((σ.trans (blockPermRight π)).trans σ.symm) * (σ₀.trans σ_ref.symm) := by
    ext e
    simp only [Equiv.trans_apply, Equiv.Perm.mul_apply]
    have hinv : σ (σ_ref.symm (σ₀ e)) = (blockPermRight π).symm (σ₀ e) := by
      have hsymm : σ_ref.symm = (blockPermRight π).symm.trans σ.symm := by
        rw [← h_ref]; ext p; simp
      rw [hsymm, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hinv, Equiv.apply_symm_apply]
  rw [h_decomp, map_mul, sign_trans_trans_symm, sign_blockPermRight, mul_comm]

end SignFactorization

section DeterminantGrouping

variable {E B C R : Type*} [Fintype E] [Fintype B] [Fintype C] [DecidableEq E] [DecidableEq B]
  [DecidableEq C] [CommRing R]

private lemma sign_fiberMeas_congr (σ₀ σ : E ≃ B × C) {σB : E → B}
    (hB : IsBalancedFirst (C := C) σB) (hσ : ∀ e, (σ e).1 = σB e)
    (τ : ∀ b : B, FiberFirst σB b ≃ C)
    (hτ : ∀ b (x : FiberFirst σB b), (σ x.1).2 = τ b x) :
    Equiv.Perm.sign (σ₀.trans σ.symm) =
      Equiv.Perm.sign (σ₀.trans (refEquivOfBalancedFirst hB).symm) *
        ∏ b : B, Equiv.Perm.sign ((τ b).symm.trans
          (fiberMeasEquiv (σB := σB) (refEquivOfBalancedFirst hB)
            (refEquivOfBalancedFirst_fst hB) b)) := by
  have hfun : (fun e ↦ (σ e).1) = σB := funext hσ
  subst hfun
  have h2 := sign_trans_symm_eq_prod_fiberMeas σ₀ σ
  dsimp only at h2
  have hfib' : ∀ b, fiberMeasEquiv (σB := fun e ↦ (σ e).1) σ (fun _ ↦ rfl) b = τ b :=
    fun b ↦ by ext x; exact hτ b x
  have hpf_eq : isBalancedFirst_fst_of_equiv σ = hB := Subsingleton.elim _ _
  have hpf2 : (fun _ : E ↦ rfl) = refEquivOfBalancedFirst_fst hB := Subsingleton.elim _ _
  rw [hpf_eq] at h2
  simpa [hfib', hpf2] using h2

private lemma sign_fiberExc_congr (σ₀ σ : E ≃ B × C) {σC : E → C}
    (hC : IsBalancedSecond (B := B) σC) (hσ : ∀ e, (σ e).2 = σC e)
    (τ : ∀ c : C, FiberSecond σC c ≃ B)
    (hτ : ∀ c (x : FiberSecond σC c), (σ x.1).1 = τ c x) :
    Equiv.Perm.sign (σ₀.trans σ.symm) =
      Equiv.Perm.sign (σ₀.trans (refEquivOfBalancedSecond hC).symm) *
        ∏ c : C, Equiv.Perm.sign ((τ c).symm.trans
          (fiberExcEquiv (σC := σC) (refEquivOfBalancedSecond hC)
            (refEquivOfBalancedSecond_snd hC) c)) := by
  have hfun : (fun e ↦ (σ e).2) = σC := funext hσ
  subst hfun
  have h2 := sign_trans_symm_eq_prod_fiberExc σ₀ σ
  dsimp only at h2
  have hfib' : ∀ c, fiberExcEquiv (σC := fun e ↦ (σ e).2) σ (fun _ ↦ rfl) c = τ c :=
    fun c ↦ by ext x; exact hτ c x
  have hpf_eq : isBalancedSecond_snd_of_equiv σ = hC := Subsingleton.elim _ _
  have hpf2 : (fun _ : E ↦ rfl) = refEquivOfBalancedSecond_snd hC := Subsingleton.elim _ _
  rw [hpf_eq] at h2
  simpa [hfib', hpf2] using h2

/-- **Determinant grouping by balanced excitation assignations `σB` (`Eq. (15)`)**:
For `A' : Matrix E B R`, `A : Matrix C E R`, and `σ₀ : E ≃ B × C`, the determinant of the
reindexed entrywise-product matrix `(A' α (σ₀ e).1 * A (σ₀ e).2 α)` equals the sum over balanced
excitation assignations `σB` (`hB : IsBalancedFirst σB`) of
`sign (σ₀.trans (refEquivOfBalancedFirst hB).symm) * (∏ α, A' α (σB α))` times
`∏ b, det A_{C, σB⁻¹(b)}`. -/
theorem det_entryMul_eq_sum_balancedFirst (σ₀ : E ≃ B × C)
    (A' : Matrix E B R) (A : Matrix C E R) :
    (Matrix.of fun e α : E ↦ A' α (σ₀ e).1 * A (σ₀ e).2 α).det =
      ∑ s : {σB : E → B // IsBalancedFirst (C := C) σB},
        (Equiv.Perm.sign (σ₀.trans (refEquivOfBalancedFirst s.2).symm) : R) *
          (∏ α : E, A' α (s.1 α)) *
          ∏ b : B, ((Matrix.of fun c (x : FiberFirst s.1 b) ↦ A c x.1).submatrix
            id (fiberMeasEquiv (σB := s.1) (refEquivOfBalancedFirst s.2)
              (refEquivOfBalancedFirst_fst s.2) b).symm).det := by
  classical
  rw [Matrix.det_apply']
  let ePerm : (E ≃ B × C) ≃ Equiv.Perm E :=
    { toFun σ := σ.trans σ₀.symm
      invFun τ := τ.trans σ₀
      left_inv σ := by ext e : 1; simp
      right_inv τ := by ext e; simp }
  rw [← Equiv.sum_comp ePerm]
  have hterm : ∀ σ : E ≃ B × C,
      (Equiv.Perm.sign (ePerm σ) : R) *
          ∏ α : E, (Matrix.of fun e α' : E ↦ A' α' (σ₀ e).1 * A (σ₀ e).2 α') (ePerm σ α) α =
        (Equiv.Perm.sign (σ₀.trans σ.symm) : R) *
          (∏ α : E, A' α (σ α).1) * ∏ α : E, A (σ α).2 α := by
    intro σ
    have hsign : Equiv.Perm.sign (ePerm σ) = Equiv.Perm.sign (σ₀.trans σ.symm) := by
      have hsymm : (ePerm σ).symm = σ₀.trans σ.symm := by
        ext e; simp [ePerm]
      rw [← hsymm, Equiv.Perm.sign_symm]
    rw [hsign]
    simp only [ePerm, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.apply_symm_apply, Matrix.of_apply,
      Finset.prod_mul_distrib, mul_assoc]
  simp_rw [hterm]
  let eSigma : (Σ s : {σB : E → B // IsBalancedFirst (C := C) σB},
      {σ : E ≃ B × C // ∀ e, (σ e).1 = s.1 e}) ≃ (E ≃ B × C) :=
    { toFun p := p.2.1
      invFun σ := ⟨⟨fun e ↦ (σ e).1, isBalancedFirst_fst_of_equiv σ⟩, ⟨σ, fun _ ↦ rfl⟩⟩
      left_inv := fun ⟨⟨σB, hB⟩, ⟨σ, hσ⟩⟩ ↦ by
        have hfun : (fun e ↦ (σ e).1) = σB := funext hσ
        subst hfun
        rfl
      right_inv _ := rfl }
  rw [← Equiv.sum_comp eSigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Equiv.sum_comp (equivProdEquivSigmaFiberMeas s.1).symm]
  dsimp only [eSigma]
  let σ_ref : E ≃ B × C := refEquivOfBalancedFirst s.2
  have hinner : ∀ τ : ∀ b : B, FiberFirst s.1 b ≃ C,
      (Equiv.Perm.sign (σ₀.trans ((equivProdEquivSigmaFiberMeas s.1).symm τ).1.symm) : R) *
          (∏ α : E, A' α (((equivProdEquivSigmaFiberMeas s.1).symm τ).1 α).1) *
          ∏ α : E, A (((equivProdEquivSigmaFiberMeas s.1).symm τ).1 α).2 α =
        (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A' α (s.1 α)) *
          ∏ b : B, (Equiv.Perm.sign ((τ b).symm.trans
            (fiberMeasEquiv (σB := s.1) σ_ref (refEquivOfBalancedFirst_fst s.2) b)) : R) *
              ∏ x : FiberFirst s.1 b, A (τ b x) x.1 := by
    intro τ
    set σ := ((equivProdEquivSigmaFiberMeas s.1).symm τ).1
    have hσ1 : ∀ e, (σ e).1 = s.1 e := ((equivProdEquivSigmaFiberMeas s.1).symm τ).2
    have hσ2 : ∀ b (x : FiberFirst s.1 b), (σ x.1).2 = τ b x := fun b x ↦
      DFunLike.congr_fun
        (congrFun ((equivProdEquivSigmaFiberMeas s.1).apply_symm_apply τ) b) x
    have hsign_int := sign_fiberMeas_congr σ₀ σ s.2 hσ1 τ hσ2
    have hsign_R : (Equiv.Perm.sign (σ₀.trans σ.symm) : R) =
        (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) *
          ∏ b : B, (Equiv.Perm.sign ((τ b).symm.trans
            (fiberMeasEquiv (σB := s.1) σ_ref (refEquivOfBalancedFirst_fst s.2) b)) : R) := by
      rw [hsign_int]
      push_cast
      rfl
    have hprodA' : (∏ α : E, A' α (σ α).1) = ∏ α : E, A' α (s.1 α) :=
      Finset.prod_congr rfl fun α _ ↦ by rw [hσ1 α]
    have hprodA : (∏ α : E, A (σ α).2 α) =
        ∏ b : B, ∏ x : FiberFirst s.1 b, A (τ b x) x.1 := by
      rw [← Equiv.prod_comp (sigmaFiberFirstEquiv s.1).symm, Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
      dsimp [sigmaFiberFirstEquiv]
      rw [hσ2 b x]
    rw [hsign_R, hprodA', hprodA]
    calc ((Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) *
            ∏ b : B, (Equiv.Perm.sign ((τ b).symm.trans
              (fiberMeasEquiv (σB := s.1) σ_ref (refEquivOfBalancedFirst_fst s.2) b)) : R)) *
          (∏ α : E, A' α (s.1 α)) * ∏ b : B, ∏ x : FiberFirst s.1 b, A (τ b x) x.1
        = (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A' α (s.1 α)) *
            ((∏ b : B, (Equiv.Perm.sign ((τ b).symm.trans
              (fiberMeasEquiv (σB := s.1) σ_ref (refEquivOfBalancedFirst_fst s.2) b)) : R)) *
            ∏ b : B, ∏ x : FiberFirst s.1 b, A (τ b x) x.1) := by ring
      _ = (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A' α (s.1 α)) *
            ∏ b : B, (Equiv.Perm.sign ((τ b).symm.trans
              (fiberMeasEquiv (σB := s.1) σ_ref (refEquivOfBalancedFirst_fst s.2) b)) : R) *
              ∏ x : FiberFirst s.1 b, A (τ b x) x.1 := by
            rw [← Finset.prod_mul_distrib]
  have hsum_eq : (∑ τ : ∀ b : B, FiberFirst s.1 b ≃ C,
        (Equiv.Perm.sign (σ₀.trans ((equivProdEquivSigmaFiberMeas s.1).symm τ).1.symm) : R) *
          (∏ α : E, A' α (((equivProdEquivSigmaFiberMeas s.1).symm τ).1 α).1) *
          ∏ α : E, A (((equivProdEquivSigmaFiberMeas s.1).symm τ).1 α).2 α) =
      (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A' α (s.1 α)) *
        ∏ b : B, ∑ τb : FiberFirst s.1 b ≃ C,
          (Equiv.Perm.sign (τb.symm.trans
            (fiberMeasEquiv (σB := s.1) σ_ref (refEquivOfBalancedFirst_fst s.2) b)) : R) *
            ∏ x : FiberFirst s.1 b, A (τb x) x.1 := by
    calc (∑ τ : ∀ b : B, FiberFirst s.1 b ≃ C,
          (Equiv.Perm.sign (σ₀.trans ((equivProdEquivSigmaFiberMeas s.1).symm τ).1.symm) : R) *
            (∏ α : E, A' α (((equivProdEquivSigmaFiberMeas s.1).symm τ).1 α).1) *
            ∏ α : E, A (((equivProdEquivSigmaFiberMeas s.1).symm τ).1 α).2 α)
        = ∑ τ : ∀ b : B, FiberFirst s.1 b ≃ C,
            (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A' α (s.1 α)) *
              ∏ b : B, (Equiv.Perm.sign ((τ b).symm.trans
                (fiberMeasEquiv (σB := s.1) σ_ref (refEquivOfBalancedFirst_fst s.2) b)) : R) *
                  ∏ x : FiberFirst s.1 b, A (τ b x) x.1 :=
          Finset.sum_congr rfl fun τ _ ↦ hinner τ
      _ = (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A' α (s.1 α)) *
            ∑ τ : ∀ b : B, FiberFirst s.1 b ≃ C,
              ∏ b : B, (Equiv.Perm.sign ((τ b).symm.trans
                (fiberMeasEquiv (σB := s.1) σ_ref (refEquivOfBalancedFirst_fst s.2) b)) : R) *
                  ∏ x : FiberFirst s.1 b, A (τ b x) x.1 := by
          rw [← Finset.mul_sum]
      _ = (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A' α (s.1 α)) *
            ∏ b : B, ∑ τb : FiberFirst s.1 b ≃ C,
              (Equiv.Perm.sign (τb.symm.trans
                (fiberMeasEquiv (σB := s.1) σ_ref (refEquivOfBalancedFirst_fst s.2) b)) : R) *
                ∏ x : FiberFirst s.1 b, A (τb x) x.1 := by
          rw [Fintype.prod_sum]
  refine hsum_eq.trans ?_
  congr 1
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  let ρ : FiberFirst s.1 b ≃ C :=
    fiberMeasEquiv (σB := s.1) σ_ref (refEquivOfBalancedFirst_fst s.2) b
  let eFib : Equiv.Perm C ≃ (FiberFirst s.1 b ≃ C) :=
    { toFun π := ρ.trans π
      invFun τ := ρ.symm.trans τ
      left_inv π := by ext c; simp
      right_inv τ := by ext x; simp }
  rw [← Equiv.sum_comp eFib, Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hsign_π : Equiv.Perm.sign ((eFib π).symm.trans ρ) = Equiv.Perm.sign π := by
    have hsymm : ((eFib π).symm.trans ρ).symm = π := by
      ext c; simp [eFib]
    calc Equiv.Perm.sign ((eFib π).symm.trans ρ)
        = Equiv.Perm.sign (((eFib π).symm.trans ρ).symm) := (Equiv.Perm.sign_symm _).symm
      _ = Equiv.Perm.sign π := congrArg Equiv.Perm.sign hsymm
  rw [hsign_π]
  congr 1
  rw [← Equiv.prod_comp ρ]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp only [eFib, Equiv.coe_fn_mk, Equiv.trans_apply, Matrix.submatrix_apply, Matrix.of_apply,
    id_eq]
  change A (π (ρ x)) x.1 = A (π (ρ x)) (ρ.symm (ρ x)).1
  rw [Equiv.symm_apply_apply]

/-- **Determinant grouping by balanced measurement assignations `σC` (dual `Eq. (15)`)**:
For `A' : Matrix E B R`, `A : Matrix C E R`, and `σ₀ : E ≃ B × C`, the determinant of the
reindexed entrywise-product matrix `(A' α (σ₀ e).1 * A (σ₀ e).2 α)` equals the sum over balanced
measurement assignations `σC` (`hC : IsBalancedSecond σC`) of
`sign (σ₀.trans (refEquivOfBalancedSecond hC).symm) * (∏ α, A (σC α) α)` times
`∏ c, det A'_{σC⁻¹(c), B}`. -/
theorem det_entryMul_eq_sum_balancedSecond (σ₀ : E ≃ B × C)
    (A' : Matrix E B R) (A : Matrix C E R) :
    (Matrix.of fun e α : E ↦ A' α (σ₀ e).1 * A (σ₀ e).2 α).det =
      ∑ s : {σC : E → C // IsBalancedSecond (B := B) σC},
        (Equiv.Perm.sign (σ₀.trans (refEquivOfBalancedSecond s.2).symm) : R) *
          (∏ α : E, A (s.1 α) α) *
          ∏ c : C, ((Matrix.of fun (x : FiberSecond s.1 c) b ↦ A' x.1 b).submatrix
            (fiberExcEquiv (σC := s.1) (refEquivOfBalancedSecond s.2)
              (refEquivOfBalancedSecond_snd s.2) c).symm id).det := by
  classical
  rw [Matrix.det_apply']
  let ePerm : (E ≃ B × C) ≃ Equiv.Perm E :=
    { toFun σ := σ.trans σ₀.symm
      invFun τ := τ.trans σ₀
      left_inv σ := by ext e : 1; simp
      right_inv τ := by ext e; simp }
  rw [← Equiv.sum_comp ePerm]
  have hterm : ∀ σ : E ≃ B × C,
      (Equiv.Perm.sign (ePerm σ) : R) *
          ∏ α : E, (Matrix.of fun e α' : E ↦ A' α' (σ₀ e).1 * A (σ₀ e).2 α') (ePerm σ α) α =
        (Equiv.Perm.sign (σ₀.trans σ.symm) : R) *
          (∏ α : E, A (σ α).2 α) * ∏ α : E, A' α (σ α).1 := by
    intro σ
    have hsign : Equiv.Perm.sign (ePerm σ) = Equiv.Perm.sign (σ₀.trans σ.symm) := by
      have hsymm : (ePerm σ).symm = σ₀.trans σ.symm := by
        ext e; simp [ePerm]
      rw [← hsymm, Equiv.Perm.sign_symm]
    rw [hsign]
    simp only [ePerm, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.apply_symm_apply, Matrix.of_apply,
      Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  let eSigma : (Σ s : {σC : E → C // IsBalancedSecond (B := B) σC},
      {σ : E ≃ B × C // ∀ e, (σ e).2 = s.1 e}) ≃ (E ≃ B × C) :=
    { toFun p := p.2.1
      invFun σ := ⟨⟨fun e ↦ (σ e).2, isBalancedSecond_snd_of_equiv σ⟩, ⟨σ, fun _ ↦ rfl⟩⟩
      left_inv := fun ⟨⟨σC, hC⟩, ⟨σ, hσ⟩⟩ ↦ by
        have hfun : (fun e ↦ (σ e).2) = σC := funext hσ
        subst hfun
        rfl
      right_inv _ := rfl }
  rw [← Equiv.sum_comp eSigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Equiv.sum_comp (equivProdEquivSigmaFiberExc s.1).symm]
  dsimp only [eSigma]
  let σ_ref : E ≃ B × C := refEquivOfBalancedSecond s.2
  have hinner : ∀ τ : ∀ c : C, FiberSecond s.1 c ≃ B,
      (Equiv.Perm.sign (σ₀.trans ((equivProdEquivSigmaFiberExc s.1).symm τ).1.symm) : R) *
          (∏ α : E, A (((equivProdEquivSigmaFiberExc s.1).symm τ).1 α).2 α) *
          ∏ α : E, A' α (((equivProdEquivSigmaFiberExc s.1).symm τ).1 α).1 =
        (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A (s.1 α) α) *
          ∏ c : C, (Equiv.Perm.sign ((τ c).symm.trans
            (fiberExcEquiv (σC := s.1) σ_ref (refEquivOfBalancedSecond_snd s.2) c)) : R) *
              ∏ x : FiberSecond s.1 c, A' x.1 (τ c x) := by
    intro τ
    set σ := ((equivProdEquivSigmaFiberExc s.1).symm τ).1
    have hσ2 : ∀ e, (σ e).2 = s.1 e := ((equivProdEquivSigmaFiberExc s.1).symm τ).2
    have hσ1 : ∀ c (x : FiberSecond s.1 c), (σ x.1).1 = τ c x := fun c x ↦
      DFunLike.congr_fun
        (congrFun ((equivProdEquivSigmaFiberExc s.1).apply_symm_apply τ) c) x
    have hsign_int := sign_fiberExc_congr σ₀ σ s.2 hσ2 τ hσ1
    have hsign_R : (Equiv.Perm.sign (σ₀.trans σ.symm) : R) =
        (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) *
          ∏ c : C, (Equiv.Perm.sign ((τ c).symm.trans
            (fiberExcEquiv (σC := s.1) σ_ref (refEquivOfBalancedSecond_snd s.2) c)) : R) := by
      rw [hsign_int]
      push_cast
      rfl
    have hprodA : (∏ α : E, A (σ α).2 α) = ∏ α : E, A (s.1 α) α :=
      Finset.prod_congr rfl fun α _ ↦ by rw [hσ2 α]
    have hprodA' : (∏ α : E, A' α (σ α).1) =
        ∏ c : C, ∏ x : FiberSecond s.1 c, A' x.1 (τ c x) := by
      rw [← Equiv.prod_comp (sigmaFiberSecondEquiv s.1).symm, Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun c _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
      dsimp [sigmaFiberSecondEquiv]
      rw [hσ1 c x]
    rw [hsign_R, hprodA, hprodA']
    calc ((Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) *
            ∏ c : C, (Equiv.Perm.sign ((τ c).symm.trans
              (fiberExcEquiv (σC := s.1) σ_ref (refEquivOfBalancedSecond_snd s.2) c)) : R)) *
          (∏ α : E, A (s.1 α) α) * ∏ c : C, ∏ x : FiberSecond s.1 c, A' x.1 (τ c x)
        = (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A (s.1 α) α) *
            ((∏ c : C, (Equiv.Perm.sign ((τ c).symm.trans
              (fiberExcEquiv (σC := s.1) σ_ref (refEquivOfBalancedSecond_snd s.2) c)) : R)) *
            ∏ c : C, ∏ x : FiberSecond s.1 c, A' x.1 (τ c x)) := by ring
      _ = (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A (s.1 α) α) *
            ∏ c : C, (Equiv.Perm.sign ((τ c).symm.trans
              (fiberExcEquiv (σC := s.1) σ_ref (refEquivOfBalancedSecond_snd s.2) c)) : R) *
              ∏ x : FiberSecond s.1 c, A' x.1 (τ c x) := by
            rw [← Finset.prod_mul_distrib]
  have hsum_eq : (∑ τ : ∀ c : C, FiberSecond s.1 c ≃ B,
        (Equiv.Perm.sign (σ₀.trans ((equivProdEquivSigmaFiberExc s.1).symm τ).1.symm) : R) *
          (∏ α : E, A (((equivProdEquivSigmaFiberExc s.1).symm τ).1 α).2 α) *
          ∏ α : E, A' α (((equivProdEquivSigmaFiberExc s.1).symm τ).1 α).1) =
      (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A (s.1 α) α) *
        ∏ c : C, ∑ τc : FiberSecond s.1 c ≃ B,
          (Equiv.Perm.sign (τc.symm.trans
            (fiberExcEquiv (σC := s.1) σ_ref (refEquivOfBalancedSecond_snd s.2) c)) : R) *
            ∏ x : FiberSecond s.1 c, A' x.1 (τc x) := by
    calc (∑ τ : ∀ c : C, FiberSecond s.1 c ≃ B,
          (Equiv.Perm.sign (σ₀.trans ((equivProdEquivSigmaFiberExc s.1).symm τ).1.symm) : R) *
            (∏ α : E, A (((equivProdEquivSigmaFiberExc s.1).symm τ).1 α).2 α) *
            ∏ α : E, A' α (((equivProdEquivSigmaFiberExc s.1).symm τ).1 α).1)
        = ∑ τ : ∀ c : C, FiberSecond s.1 c ≃ B,
            (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A (s.1 α) α) *
              ∏ c : C, (Equiv.Perm.sign ((τ c).symm.trans
                (fiberExcEquiv (σC := s.1) σ_ref (refEquivOfBalancedSecond_snd s.2) c)) : R) *
                  ∏ x : FiberSecond s.1 c, A' x.1 (τ c x) :=
          Finset.sum_congr rfl fun τ _ ↦ hinner τ
      _ = (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A (s.1 α) α) *
            ∑ τ : ∀ c : C, FiberSecond s.1 c ≃ B,
              ∏ c : C, (Equiv.Perm.sign ((τ c).symm.trans
                (fiberExcEquiv (σC := s.1) σ_ref (refEquivOfBalancedSecond_snd s.2) c)) : R) *
                  ∏ x : FiberSecond s.1 c, A' x.1 (τ c x) := by
          rw [← Finset.mul_sum]
      _ = (Equiv.Perm.sign (σ₀.trans σ_ref.symm) : R) * (∏ α : E, A (s.1 α) α) *
            ∏ c : C, ∑ τc : FiberSecond s.1 c ≃ B,
              (Equiv.Perm.sign (τc.symm.trans
                (fiberExcEquiv (σC := s.1) σ_ref (refEquivOfBalancedSecond_snd s.2) c)) : R) *
                ∏ x : FiberSecond s.1 c, A' x.1 (τc x) := by
          rw [Fintype.prod_sum]
  refine hsum_eq.trans ?_
  congr 1
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  let ρ : FiberSecond s.1 c ≃ B :=
    fiberExcEquiv (σC := s.1) σ_ref (refEquivOfBalancedSecond_snd s.2) c
  let eFib : Equiv.Perm B ≃ (FiberSecond s.1 c ≃ B) :=
    { toFun π := ρ.trans π
      invFun τ := ρ.symm.trans τ
      left_inv π := by ext b; simp
      right_inv τ := by ext x; simp }
  rw [← Equiv.sum_comp eFib, Matrix.det_apply', ← Equiv.sum_comp (Equiv.inv (Equiv.Perm B))]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hfib_eq : (eFib (Equiv.inv (Equiv.Perm B) π)).symm.trans ρ = π := by
    have hinv : Equiv.inv (Equiv.Perm B) π = π.symm := rfl
    rw [hinv]
    ext b
    simp [eFib]
  rw [hfib_eq]
  congr 1
  rw [← Equiv.prod_comp (ρ.trans π⁻¹)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp only [eFib, Equiv.coe_fn_mk, Equiv.trans_apply, Matrix.submatrix_apply, Matrix.of_apply,
    id_eq]
  change A' x.1 (π⁻¹ (ρ x)) = A' (ρ.symm (π (π⁻¹ (ρ x)))).1 (π⁻¹ (ρ x))
  have hpp : π (π⁻¹ (ρ x)) = ρ x := by
    change (π * π⁻¹) (ρ x) = ρ x
    rw [mul_inv_cancel, Equiv.Perm.one_apply]
  rw [hpp, Equiv.symm_apply_apply]

end DeterminantGrouping

section ErrataCounterexample

/-- **Sharpness counterexample to the literal global ordering claim in Appendix Lemma B.1**:
On `E = Fin 2 × Fin 2` with `B = Fin 2` and `C = Fin 2`, the transposition swapping
`(0, 1)` and `(1, 0)` (while fixing `(0, 0)` and `(1, 1)`) has sign `-1`, while on every fiber
`σB⁻¹(b)` and `σC⁻¹(c)` the induced map preserves the product order on `Fin 2 × Fin 2` (hence
has fiber sign `+1`), violating `sgn(σ) = (∏ c, sgn(σ_{B, c})) * (∏ b, sgn(σ_{C, b}))`. -/
theorem sign_fiberwise_naive_counterexample :
    ∃ σ : Equiv.Perm (Fin 2 × Fin 2),
      Equiv.Perm.sign σ = -1 ∧
      (∀ b : Fin 2, ∀ x y : {p : Fin 2 × Fin 2 // (σ p).1 = b},
        x.1 < y.1 → (σ x.1).2 < (σ y.1).2) ∧
      (∀ c : Fin 2, ∀ x y : {p : Fin 2 × Fin 2 // (σ p).2 = c},
        x.1 < y.1 → (σ x.1).1 < (σ y.1).1) := by
  let σ : Equiv.Perm (Fin 2 × Fin 2) := Equiv.swap (0, 1) (1, 0)
  refine ⟨σ, by decide, ?_, ?_⟩
  · intro b ⟨⟨x1, x2⟩, hx⟩ ⟨⟨y1, y2⟩, hy⟩ hlt
    fin_cases b <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
      (simp only [σ, Equiv.swap_apply_def, Prod.lt_iff] at hx hy hlt ⊢; revert hx hy hlt; decide)
  · intro c ⟨⟨x1, x2⟩, hx⟩ ⟨⟨y1, y2⟩, hy⟩ hlt
    fin_cases c <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
      (simp only [σ, Equiv.swap_apply_def, Prod.lt_iff] at hx hy hlt ⊢; revert hx hy hlt; decide)

end ErrataCounterexample

end Papers.arxiv_2110_00126
