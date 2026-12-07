module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Mundici, "De Finetti for
   mathematics undergraduates", arXiv:2107.00250, https://arxiv.org/abs/2107.00250. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Topology.UnitInterval
public import PaperLib.Order.BooleanAlgebra.Atomic
public import PaperLib.Order.BooleanAlgebra.FreeAtomless
public import Papers.arxiv_2107_00250.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Product States and Exchangeable States on Free Boolean Algebras

This module formalizes Section 3.1 (*Product states and exchangeable states*) of Daniele
Mundici's *"De Finetti for mathematics undergraduates"* (`arXiv:2107.00250v2`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2107_00250.embedFin`, `embedLe`, `exists_finset_subset_range_embedFin`:
  canonical embeddings `F_m → F_ω` and `F_n → F_N`.
- `Papers.arxiv_2107_00250.mintermFin`, `omegaMiniterm`, `omegaMiniterm_inj`, `posCount`,
  `negCount`: miniterms in `F_m` and `F_ω` and literal counts.
- `Papers.arxiv_2107_00250.productStateFin`, `productState`,
  `eq_productState_of_eval_omegaMiniterm`: product states `π_p` on `F_m` and `F_ω`.
- `Papers.arxiv_2107_00250.IsExchangeable`, `IsExchangeableFin`, `isExchangeable_productState`,
  `isExchangeable_convexHull_productState`: exchangeable states and convex hull of product states.

## Source correspondence

- `main.tex` (`arXiv:2107.00250v2`):
  - ``, ``, ``,
    ``: `omegaMiniterm`, `posCount`, `negCount`, `productState`,
    `IsExchangeable`.
  - `` (i)–(ii): `isExchangeable_productState`,
    `convexHull_productStateRange_subset_exchangeableStateSpace`,
    `isExchangeable_convexHull_productState`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00250

open scoped BigOperators

section Embeddings

/-- Canonical inclusion `F_m → F_ω` mapping generator `i : Fin m` to generator `i.val : ℕ`. -/
noncomputable def embedFin (m : ℕ) :
    BoundedLatticeHom (FreeBooleanAlgebra (Fin m)) (FreeBooleanAlgebra ℕ) :=
  FreeBooleanAlgebra.map Fin.val
lemma embedFin_def (m : ℕ) : embedFin m = FreeBooleanAlgebra.map Fin.val := by rfl
@[simp, grind =] lemma embedFin_of {m : ℕ} (i : Fin m) :
    embedFin m (FreeBooleanAlgebra.of i) = FreeBooleanAlgebra.of i.1 := by simp [embedFin]
@[simp, grind =] lemma eval_embedFin {m : ℕ} (σ : ℕ → Bool) (x : FreeBooleanAlgebra (Fin m)) :
    FreeBooleanAlgebra.eval σ (embedFin m x) =
      FreeBooleanAlgebra.eval (fun i : Fin m ↦ σ i.1) x :=
  FreeBooleanAlgebra.eval_map Fin.val σ x
/-- Canonical inclusion `F_n → F_N` for `n ≤ N` mapping generator `i` to `Fin.castLE h i`. -/
noncomputable def embedLe {n N : ℕ} (h : n ≤ N) :
    BoundedLatticeHom (FreeBooleanAlgebra (Fin n)) (FreeBooleanAlgebra (Fin N)) :=
  FreeBooleanAlgebra.map (Fin.castLE h)
lemma embedLe_def {n N : ℕ} (h : n ≤ N) :
    embedLe h = FreeBooleanAlgebra.map (Fin.castLE h) := by rfl
@[simp, grind =] lemma embedLe_of {n N : ℕ} (h : n ≤ N) (i : Fin n) :
    embedLe h (FreeBooleanAlgebra.of i) = FreeBooleanAlgebra.of (Fin.castLE h i) := by
  simp [embedLe]
@[simp, grind =] lemma eval_embedLe {n N : ℕ} (h : n ≤ N) (σ : Fin N → Bool)
    (x : FreeBooleanAlgebra (Fin n)) :
    FreeBooleanAlgebra.eval σ (embedLe h x) =
      FreeBooleanAlgebra.eval (fun i : Fin n ↦ σ (Fin.castLE h i)) x :=
  FreeBooleanAlgebra.eval_map (Fin.castLE h) σ x
private def extendValFalse {m : ℕ} (σ : Fin m → Bool) (k : ℕ) : Bool :=
  if hk : k < m then σ ⟨k, hk⟩ else false
private lemma extendValFalse_coe {m : ℕ} (σ : Fin m → Bool) (i : Fin m) :
    extendValFalse σ i.1 = σ i := by simp [extendValFalse, i.2]
/-- The canonical embedding `embedFin m : F_m → F_ω` is injective. -/
theorem embedFin_injective (m : ℕ) : Function.Injective (embedFin m) := fun _ _ hxy ↦ by
  ext σ; have hev := congrArg (FreeBooleanAlgebra.eval (extendValFalse σ)) hxy
  rw [eval_embedFin, eval_embedFin] at hev
  rwa [show (fun i : Fin m ↦ extendValFalse σ i.1) = σ from funext (extendValFalse_coe σ)] at hev
@[grind =] theorem embedFin_le_iff {m : ℕ} {x y : FreeBooleanAlgebra (Fin m)} :
    embedFin m x ≤ embedFin m y ↔ x ≤ y :=
  ⟨fun h ↦ inf_eq_left.mp <| embedFin_injective m <|
    ((embedFin m).map_inf' x y).trans (inf_eq_left.mpr h), fun h ↦ OrderHomClass.mono _ h⟩
/-- Functorial compatibility `(embedFin N).comp (embedLe h) = embedFin n`. -/
@[simp, grind =] theorem embedFin_comp_embedLe {n N : ℕ} (h : n ≤ N) :
    (embedFin N).comp (embedLe h) = embedFin n := FreeBooleanAlgebra.hom_ext fun _ ↦ rfl
@[simp, grind =] theorem embedFin_embedLe {n N : ℕ} (h : n ≤ N) (x : FreeBooleanAlgebra (Fin n)) :
    embedFin N (embedLe h x) = embedFin n x := DFunLike.congr_fun (embedFin_comp_embedLe h) x
/-- The step inclusion `embedLe h : F_n → F_N` is injective. -/
theorem embedLe_injective {n N : ℕ} (h : n ≤ N) : Function.Injective (embedLe h) := fun x y hxy ↦
  embedFin_injective n (by rw [← embedFin_embedLe h x, ← embedFin_embedLe h y, hxy])
@[grind =] theorem embedLe_le_iff {n N : ℕ} (h : n ≤ N) {x y : FreeBooleanAlgebra (Fin n)} :
    embedLe h x ≤ embedLe h y ↔ x ≤ y :=
  ⟨fun hxy ↦ inf_eq_left.mp <| embedLe_injective h <|
    ((embedLe h).map_inf' x y).trans (inf_eq_left.mpr hxy), fun hxy ↦ OrderHomClass.mono _ hxy⟩
@[simp, grind =] theorem embedLe_comp_embedLe {m n N : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ N) :
    (embedLe h₂).comp (embedLe h₁) = embedLe (h₁.trans h₂) :=
  FreeBooleanAlgebra.hom_ext fun _ ↦ rfl
@[simp, grind =] theorem embedLe_refl (n : ℕ) :
    embedLe (le_refl n) = BoundedLatticeHom.id (FreeBooleanAlgebra (Fin n)) :=
  FreeBooleanAlgebra.hom_ext fun _ ↦ by simp
private def restrictTerm : ∀ (t : FreeBooleanAlgebra.Term ℕ) {n : ℕ},
    (∀ k ∈ t.vars, k < n) → FreeBooleanAlgebra.Term (Fin n)
  | .var k, _, hk => .var ⟨k, hk k (by simp)⟩ | .bot, _, _ => .bot | .top, _, _ => .top
  | .inf t₁ t₂, _, hk => .inf
      (restrictTerm t₁ fun k hk₁ ↦ hk k (FreeBooleanAlgebra.Term.mem_vars_inf.mpr (.inl hk₁)))
      (restrictTerm t₂ fun k hk₂ ↦ hk k (FreeBooleanAlgebra.Term.mem_vars_inf.mpr (.inr hk₂)))
  | .sup t₁ t₂, _, hk => .sup
      (restrictTerm t₁ fun k hk₁ ↦ hk k (FreeBooleanAlgebra.Term.mem_vars_sup.mpr (.inl hk₁)))
      (restrictTerm t₂ fun k hk₂ ↦ hk k (FreeBooleanAlgebra.Term.mem_vars_sup.mpr (.inr hk₂)))
  | .compl t, _, hk => .compl (restrictTerm t fun k hkt ↦ hk k (by simpa using hkt))
private lemma embedFin_mk_restrictTerm (t : FreeBooleanAlgebra.Term ℕ) {n : ℕ}
    (hk : ∀ k ∈ t.vars, k < n) :
    embedFin n (FreeBooleanAlgebra.mk (restrictTerm t hk)) = FreeBooleanAlgebra.mk t := by
  induction t with
  | var k => simp [restrictTerm, ← FreeBooleanAlgebra.of_def]
  | bot | top => simp [restrictTerm]
  | inf _ _ ih₁ ih₂ => exact ((embedFin n).map_inf' _ _).trans (congrArg₂ (· ⊓ ·) (ih₁ _) (ih₂ _))
  | sup _ _ ih₁ ih₂ => exact ((embedFin n).map_sup' _ _).trans (congrArg₂ (· ⊔ ·) (ih₁ _) (ih₂ _))
  | compl _ ih => simp only [restrictTerm, FreeBooleanAlgebra.mk_compl, map_compl']; rw [ih]
/-- Every finite subset `S` of `FreeBooleanAlgebra ℕ` lies in `Set.range (embedFin n)` for some
`n : ℕ`. -/
theorem exists_finset_subset_range_embedFin (S : Finset (FreeBooleanAlgebra ℕ)) :
    ∃ n : ℕ, (S : Set (FreeBooleanAlgebra ℕ)) ⊆ Set.range (embedFin n) := by
  classical
  choose rep hrep using fun a : S ↦ FreeBooleanAlgebra.mk_surjective a.1
  let V : Finset ℕ := S.attach.biUnion fun a ↦ (rep a).vars
  refine ⟨V.sup id + 1, fun a ha ↦ ⟨FreeBooleanAlgebra.mk (restrictTerm (rep ⟨a, ha⟩) fun k hk ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_biUnion.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, hk⟩))),
    (embedFin_mk_restrictTerm _ _).trans (hrep ⟨a, ha⟩)⟩⟩
/-- Every element of `FreeBooleanAlgebra ℕ` belongs to `Set.range (embedFin n)` for some `n`. -/
theorem exists_eq_embedFin (a : FreeBooleanAlgebra ℕ) :
    ∃ (n : ℕ) (b : FreeBooleanAlgebra (Fin n)), embedFin n b = a := by
  obtain ⟨n, hn⟩ := exists_finset_subset_range_embedFin ({a} : Finset (FreeBooleanAlgebra ℕ))
  obtain ⟨b, hb⟩ := hn (a := a) (by simp); exact ⟨n, b, hb⟩

end Embeddings

section Miniterms

/-- Finite-level miniterm `X_0^{τ 0} ⊓ ⋯ ⊓ X_{m-1}^{τ (m-1)}` in `FreeBooleanAlgebra (Fin m)`. -/
noncomputable def mintermFin {m : ℕ} (τ : Fin m → Bool) : FreeBooleanAlgebra (Fin m) :=
  BooleanAlgebra.minterm FreeBooleanAlgebra.of τ
lemma mintermFin_def {m : ℕ} :
    mintermFin (m := m) = BooleanAlgebra.minterm FreeBooleanAlgebra.of := by rfl
/-- Miniterm `X_0^{τ 0} ⊓ ⋯ ⊓ X_{m-1}^{τ (m-1)}` in `FreeBooleanAlgebra ℕ`. -/
noncomputable def omegaMiniterm {m : ℕ} (τ : Fin m → Bool) : FreeBooleanAlgebra ℕ :=
  embedFin m (mintermFin τ)
lemma omegaMiniterm_def {m : ℕ} :
    omegaMiniterm (m := m) = fun τ : Fin m → Bool ↦ embedFin m (mintermFin τ) := by rfl
@[simp, grind =] lemma embedFin_mintermFin {m : ℕ} (τ : Fin m → Bool) :
    embedFin m (mintermFin τ) = omegaMiniterm τ := by rfl
/-- Explicit expression of `omegaMiniterm τ` as a `BooleanAlgebra.minterm` in `F_ω`. -/
theorem omegaMiniterm_eq_minterm {m : ℕ} (τ : Fin m → Bool) :
    omegaMiniterm τ = BooleanAlgebra.minterm (fun i : Fin m ↦ FreeBooleanAlgebra.of i.1) τ := by
  rw [omegaMiniterm, mintermFin, BooleanAlgebra.map_minterm]; rfl
@[simp] lemma mintermFin_zero (τ : Fin 0 → Bool) : mintermFin τ = ⊤ :=
  BooleanAlgebra.minterm_zero FreeBooleanAlgebra.of τ
@[simp] lemma omegaMiniterm_zero (τ : Fin 0 → Bool) : omegaMiniterm τ = ⊤ := by
  simp [omegaMiniterm]
/-- Truth-table evaluation of `mintermFin τ` at `σ : Fin m → Bool` equals `true` iff `σ = τ`. -/
theorem eval_mintermFin_eq_true_iff {m : ℕ} {σ τ : Fin m → Bool} :
    FreeBooleanAlgebra.eval σ (mintermFin τ) = true ↔ σ = τ := by
  rw [mintermFin, ← FreeBooleanAlgebra.lift_bool_apply, BooleanAlgebra.map_minterm,
    show FreeBooleanAlgebra.lift σ ∘ FreeBooleanAlgebra.of = σ from funext fun _ ↦ by simp,
    BooleanAlgebra.minterm_def]
  change (Finset.univ.inf fun i : Fin m ↦ BooleanAlgebra.polarize (σ i) (τ i)) = (⊤ : Bool) ↔ _
  rw [Finset.inf_eq_top_iff]; refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    cases hσ : σ i <;> cases hτ : τ i <;>
      simp_all [BooleanAlgebra.polarize_true, BooleanAlgebra.polarize_false]
  · subst h; cases σ i <;> simp [BooleanAlgebra.polarize_true, BooleanAlgebra.polarize_false]
/-- Truth-table evaluation of `omegaMiniterm τ` at `σ : ℕ → Bool` equals `true` iff `σ` agrees
with `τ` on `{0, ..., m - 1}`. -/
theorem eval_omegaMiniterm_eq_true_iff {m : ℕ} {σ : ℕ → Bool} {τ : Fin m → Bool} :
    FreeBooleanAlgebra.eval σ (omegaMiniterm τ) = true ↔ ∀ i : Fin m, σ i.1 = τ i := by
  rw [omegaMiniterm, eval_embedFin, eval_mintermFin_eq_true_iff, funext_iff]
/-- Every finite-level miniterm `mintermFin τ` is nonzero (`≠ ⊥`). -/
theorem mintermFin_ne_bot {m : ℕ} (τ : Fin m → Bool) : mintermFin τ ≠ ⊥ :=
  BooleanAlgebra.isIndepFamily_fin_iff.mp (FreeBooleanAlgebra.isIndepFamily_of (Fin m)) τ
/-- Every miniterm `omegaMiniterm τ` in `FreeBooleanAlgebra ℕ` is nonzero (`≠ ⊥`). -/
theorem omegaMiniterm_ne_bot {m : ℕ} (τ : Fin m → Bool) : omegaMiniterm τ ≠ ⊥ := fun h ↦
  mintermFin_ne_bot τ (embedFin_injective m (by rw [embedFin_mintermFin, h, map_bot]))
/-- Distinct bit tuples of length `m` give disjoint miniterms in `F_m`. -/
theorem disjoint_mintermFin_of_ne {m : ℕ} {τ₁ τ₂ : Fin m → Bool} (h : τ₁ ≠ τ₂) :
    Disjoint (mintermFin τ₁) (mintermFin τ₂) :=
  BooleanAlgebra.disjoint_minterm_of_ne FreeBooleanAlgebra.of h
/-- Distinct bit tuples of length `m` give disjoint miniterms in `F_ω`. -/
theorem disjoint_omegaMiniterm_of_ne {m : ℕ} {τ₁ τ₂ : Fin m → Bool} (h : τ₁ ≠ τ₂) :
    Disjoint (omegaMiniterm τ₁) (omegaMiniterm τ₂) := by
  rw [omegaMiniterm_eq_minterm, omegaMiniterm_eq_minterm]
  exact BooleanAlgebra.disjoint_minterm_of_ne _ h
/-- The join of all `2 ^ m` miniterms in `F_m` is `⊤`. -/
@[simp] theorem sup_univ_mintermFin (m : ℕ) :
    (Finset.univ : Finset (Fin m → Bool)).sup mintermFin = ⊤ :=
  BooleanAlgebra.sup_univ_minterm FreeBooleanAlgebra.of
theorem mintermFin_le_iff_eval {m : ℕ} {τ : Fin m → Bool} {x : FreeBooleanAlgebra (Fin m)} :
    mintermFin τ ≤ x ↔ FreeBooleanAlgebra.eval τ x = true := by
  rw [FreeBooleanAlgebra.le_iff_forall_eval]; refine ⟨fun h ↦ ?_, fun hx σ ↦ ?_⟩
  · have hτ := h τ; rw [eval_mintermFin_eq_true_iff.mpr rfl] at hτ; exact eq_top_iff.mpr hτ
  · by_cases hστ : σ = τ
    · subst hστ; rw [hx]; exact le_top
    · rw [Bool.eq_false_iff.mpr (mt eval_mintermFin_eq_true_iff.mp hστ)]; exact bot_le
/-- Every `mintermFin τ` is an atom of `FreeBooleanAlgebra (Fin m)`. -/
theorem isAtom_mintermFin {m : ℕ} (τ : Fin m → Bool) : IsAtom (mintermFin τ) := by
  refine ⟨mintermFin_ne_bot τ, fun b hb ↦ ?_⟩; by_contra hb_ne
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin m → Bool, FreeBooleanAlgebra.eval σ b = true := by
    by_contra hall; push Not at hall
    exact hb_ne (FreeBooleanAlgebra.ext fun σ ↦ Bool.eq_false_iff.mpr (hall σ))
  have hleσ := FreeBooleanAlgebra.le_iff_forall_eval.mp hb.le σ; rw [hσ] at hleσ
  obtain rfl : σ = τ := eval_mintermFin_eq_true_iff.mp (eq_top_iff.mpr hleσ)
  exact hb.not_ge (mintermFin_le_iff_eval.mpr hσ)
/-- Every element of `FreeBooleanAlgebra (Fin m)` is the supremum of the miniterms below it. -/
theorem sup_filter_mintermFin_eq {m : ℕ} (x : FreeBooleanAlgebra (Fin m)) :
    (Finset.univ.filter fun τ : Fin m → Bool ↦ FreeBooleanAlgebra.eval τ x = true).sup
      mintermFin = x := by
  refine le_antisymm (Finset.sup_le fun τ hτ ↦ mintermFin_le_iff_eval.mpr
    (Finset.mem_filter.mp hτ).2) (FreeBooleanAlgebra.le_iff_forall_eval.mpr fun σ ↦ ?_)
  cases hσ : FreeBooleanAlgebra.eval σ x; · exact bot_le
  have hle := FreeBooleanAlgebra.le_iff_forall_eval.mp
    (Finset.le_sup (s := Finset.univ.filter fun τ ↦ FreeBooleanAlgebra.eval τ x = true)
      (f := mintermFin) (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩)) σ
  rwa [eval_mintermFin_eq_true_iff.mpr rfl] at hle
/-- Decomposition of `embedLe h (mintermFin τ)` into `N`-variable miniterms extending `τ`. -/
theorem embedLe_mintermFin_eq_sup {n N : ℕ} (h : n ≤ N) (τ : Fin n → Bool) :
    embedLe h (mintermFin τ) = (Finset.univ.filter fun τ' : Fin N → Bool ↦
      (fun i : Fin n ↦ τ' (Fin.castLE h i)) = τ).sup mintermFin := by
  conv_lhs => rw [← sup_filter_mintermFin_eq (embedLe h (mintermFin τ))]
  congr 1; ext τ'; simp [eval_embedLe, eval_mintermFin_eq_true_iff]
/-- Full uniqueness of `omegaMiniterm`: if `omegaMiniterm τ₁ = omegaMiniterm τ₂`, then both the
arities `m₁ = m₂` and the bit tuples `τ₁, τ₂` coincide. -/
theorem omegaMiniterm_inj {m₁ m₂ : ℕ} {τ₁ : Fin m₁ → Bool} {τ₂ : Fin m₂ → Bool}
    (h : omegaMiniterm τ₁ = omegaMiniterm τ₂) : m₁ = m₂ ∧ HEq τ₁ τ₂ := by
  have hnot_lt : ∀ {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool),
      omegaMiniterm u = omegaMiniterm v → ¬ a < b := fun {a b} u v huv hlt ↦ by
    let σ : ℕ → Bool := fun k ↦
      if hk : k < a then u ⟨k, hk⟩ else if k = a then !(v ⟨a, hlt⟩) else false
    have hev : FreeBooleanAlgebra.eval σ (omegaMiniterm u) = true :=
      eval_omegaMiniterm_eq_true_iff.mpr fun i ↦ by simp [σ, i.2]
    have hcoord := (eval_omegaMiniterm_eq_true_iff.mp (huv ▸ hev)) ⟨a, hlt⟩
    rw [show σ a = !(v ⟨a, hlt⟩) by simp [σ]] at hcoord; cases v ⟨a, hlt⟩ <;> simp at hcoord
  obtain rfl : m₁ = m₂ := le_antisymm (not_lt.mp (hnot_lt τ₂ τ₁ h.symm))
    (not_lt.mp (hnot_lt τ₁ τ₂ h))
  refine ⟨rfl, heq_of_eq (funext fun i ↦ ?_)⟩
  have hev₁ : FreeBooleanAlgebra.eval (extendValFalse τ₁) (omegaMiniterm τ₁) = true :=
    eval_omegaMiniterm_eq_true_iff.mpr (extendValFalse_coe τ₁)
  exact (extendValFalse_coe τ₁ i).symm.trans (eval_omegaMiniterm_eq_true_iff.mp (h ▸ hev₁) i)
theorem omegaMiniterm_injective (m : ℕ) :
    Function.Injective (omegaMiniterm (m := m)) := fun _ _ h ↦ eq_of_heq (omegaMiniterm_inj h).2
theorem mintermFin_injective (m : ℕ) :
    Function.Injective (mintermFin (m := m)) := fun _ _ h ↦
  omegaMiniterm_injective m (congrArg (embedFin m) h)
/-- Number `pos(t)` of non-negated (`true`) conjuncts in a bit tuple `τ : Fin m → Bool`. -/
def posCount {m : ℕ} (τ : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ τ i = true).card
lemma posCount_def {m : ℕ} :
    posCount (m := m) = fun τ ↦ (Finset.univ.filter fun i ↦ τ i = true).card := by rfl
@[grind =] lemma posCount_apply {m : ℕ} (τ : Fin m → Bool) :
    posCount τ = (Finset.univ.filter fun i : Fin m ↦ τ i = true).card := by rfl
/-- Number `neg(t)` of negated (`false`) conjuncts in a bit tuple `τ : Fin m → Bool`. -/
def negCount {m : ℕ} (τ : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ τ i = false).card
lemma negCount_def {m : ℕ} :
    negCount (m := m) = fun τ ↦ (Finset.univ.filter fun i ↦ τ i = false).card := by rfl
@[grind =] lemma negCount_apply {m : ℕ} (τ : Fin m → Bool) :
    negCount τ = (Finset.univ.filter fun i : Fin m ↦ τ i = false).card := by rfl
/-- Summation formula `pos(t) = ∑_{i=0}^{m-1} β_i`. -/
theorem posCount_eq_sum {m : ℕ} (τ : Fin m → Bool) :
    posCount τ = ∑ i : Fin m, if τ i = true then 1 else 0 := by simp [posCount]
theorem negCount_eq_sum {m : ℕ} (τ : Fin m → Bool) :
    negCount τ = ∑ i : Fin m, if τ i = false then 1 else 0 := by simp [negCount]
/-- Partition identity `pos(t) + neg(t) = m`. -/
@[simp, grind =] theorem posCount_add_negCount {m : ℕ} (τ : Fin m → Bool) :
    posCount τ + negCount τ = m := by
  simpa [posCount, negCount] using Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (p := fun i : Fin m ↦ τ i = true)
@[simp] lemma posCount_finCons {m : ℕ} (b : Bool) (τ : Fin m → Bool) :
    posCount (Fin.cons b τ) = (if b then 1 else 0) + posCount τ := by
  rw [posCount_eq_sum, posCount_eq_sum, Fin.sum_univ_succ]; simp
@[simp] lemma negCount_finCons {m : ℕ} (b : Bool) (τ : Fin m → Bool) :
    negCount (Fin.cons b τ) = (if b then 0 else 1) + negCount τ := by
  rw [negCount_eq_sum, negCount_eq_sum, Fin.sum_univ_succ]; cases b <;> simp
@[simp] lemma posCount_finSnoc {m : ℕ} (τ : Fin m → Bool) (b : Bool) :
    posCount (Fin.snoc τ b) = posCount τ + if b then 1 else 0 := by
  rw [posCount_eq_sum, posCount_eq_sum, Fin.sum_univ_castSucc]; simp
@[simp] lemma negCount_finSnoc {m : ℕ} (τ : Fin m → Bool) (b : Bool) :
    negCount (Fin.snoc τ b) = negCount τ + if b then 0 else 1 := by
  rw [negCount_eq_sum, negCount_eq_sum, Fin.sum_univ_castSucc]; cases b <;> simp
/-- Well-definedness of `(pos(t), neg(t))` as a function of the miniterm element `t ∈ F_ω`. -/
theorem posCount_negCount_eq_of_omegaMiniterm_eq {m₁ m₂ : ℕ}
    {τ₁ : Fin m₁ → Bool} {τ₂ : Fin m₂ → Bool} (h : omegaMiniterm τ₁ = omegaMiniterm τ₂) :
    posCount τ₁ = posCount τ₂ ∧ negCount τ₁ = negCount τ₂ := by
  obtain ⟨rfl, hτ⟩ := omegaMiniterm_inj h; obtain rfl := eq_of_heq hτ; exact ⟨rfl, rfl⟩

end Miniterms

section ProductState

/-- Bernoulli weight `f_p(t) = p ^ pos(t) * (1 - p) ^ neg(t)` assigned to a miniterm `τ`. -/
def productWeight (p : ℝ) {m : ℕ} (τ : Fin m → Bool) : ℝ :=
  p ^ posCount τ * (1 - p) ^ negCount τ
lemma productWeight_def (p : ℝ) {m : ℕ} :
    productWeight p (m := m) = fun τ ↦ p ^ posCount τ * (1 - p) ^ negCount τ := by rfl
@[grind =] lemma productWeight_apply (p : ℝ) {m : ℕ} (τ : Fin m → Bool) :
    productWeight p τ = p ^ posCount τ * (1 - p) ^ negCount τ := by rfl
theorem productWeight_one {m : ℕ} (τ : Fin m → Bool) :
    productWeight 1 τ = if negCount τ = 0 then 1 else 0 := by
  split_ifs with h; · rw [productWeight, h, pow_zero, one_pow, mul_one]
  rw [productWeight, sub_self, zero_pow h, mul_zero]
theorem productWeight_zero {m : ℕ} (τ : Fin m → Bool) :
    productWeight 0 τ = if posCount τ = 0 then 1 else 0 := by
  split_ifs with h; · rw [productWeight, h, pow_zero, sub_zero, one_pow, one_mul]
  rw [productWeight, zero_pow h, zero_mul]
lemma productWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (τ : Fin m → Bool) :
    0 ≤ productWeight p τ :=
  mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)
private lemma productWeight_finCons (p : ℝ) {m : ℕ} (b : Bool) (τ : Fin m → Bool) :
    productWeight p (Fin.cons b τ) = (if b then p else 1 - p) * productWeight p τ := by
  rw [productWeight, productWeight, posCount_finCons, negCount_finCons]
  cases b <;> simp [pow_add] <;> ring
/-- Total mass identity `∑_{τ ∈ {0,1}^m} p^{pos(τ)} (1 - p)^{neg(τ)} = 1`. -/
@[simp] theorem sum_productWeight (p : ℝ) (m : ℕ) :
    ∑ τ : Fin m → Bool, productWeight p τ = 1 := by
  induction m with
  | zero => simp [productWeight, posCount, negCount]
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Bool))]
    simp only [Fin.consEquiv_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      productWeight_finCons, ↓reduceIte, Bool.false_eq_true]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih]; ring
/-- The product state `π_p ↾ F_m` on `FreeBooleanAlgebra (Fin m)`. -/
noncomputable def productStateFin (p : unitInterval) (m : ℕ) :
    State (FreeBooleanAlgebra (Fin m)) where
  toFun x := ∑ τ ∈ Finset.univ.filter (fun τ : Fin m → Bool ↦ FreeBooleanAlgebra.eval τ x = true),
    productWeight (p : ℝ) τ
  nonneg' _ := Finset.sum_nonneg fun τ _ ↦ productWeight_nonneg p.2 τ
  le_one' _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun τ _ _ ↦ productWeight_nonneg p.2 τ).trans_eq (sum_productWeight (p : ℝ) m)
  map_top' := by
    rw [show Finset.univ.filter (fun τ : Fin m → Bool ↦
      FreeBooleanAlgebra.eval τ (⊤ : FreeBooleanAlgebra (Fin m)) = true) = Finset.univ by
        ext; simp [FreeBooleanAlgebra.eval_top], sum_productWeight]
  map_sup_of_disjoint' {x y} hxy := by
    let S := fun z : FreeBooleanAlgebra (Fin m) ↦
      Finset.univ.filter fun τ : Fin m → Bool ↦ FreeBooleanAlgebra.eval τ z = true
    have hdisj : Disjoint (S x) (S y) := Finset.disjoint_filter.mpr fun τ _ hx hy ↦
      mintermFin_ne_bot τ
        (le_bot_iff.mp (hxy (mintermFin_le_iff_eval.mpr hx) (mintermFin_le_iff_eval.mpr hy)))
    change ∑ τ ∈ S (x ⊔ y), productWeight (p : ℝ) τ =
      ∑ τ ∈ S x, productWeight (p : ℝ) τ + ∑ τ ∈ S y, productWeight (p : ℝ) τ
    rw [show S (x ⊔ y) = S x ∪ S y by ext; simp [S, FreeBooleanAlgebra.eval_sup, Bool.or_eq_true],
      Finset.sum_union hdisj]
lemma productStateFin_apply (p : unitInterval) (m : ℕ) (x : FreeBooleanAlgebra (Fin m)) :
    productStateFin p m x =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin m → Bool ↦ FreeBooleanAlgebra.eval τ x = true),
        productWeight (p : ℝ) τ := by rfl
/-- `productStateFin p m` evaluates on each miniterm `mintermFin τ` to `productWeight p τ`. -/
@[simp, grind =] theorem productStateFin_mintermFin (p : unitInterval) {m : ℕ}
    (τ : Fin m → Bool) : productStateFin p m (mintermFin τ) = productWeight (p : ℝ) τ := by
  rw [productStateFin_apply, show Finset.univ.filter
    (fun σ : Fin m → Bool ↦ FreeBooleanAlgebra.eval σ (mintermFin τ) = true) = {τ} by
      ext; simp [eval_mintermFin_eq_true_iff], Finset.sum_singleton]
private lemma filter_castLE_succ_eq_pair {k : ℕ} (τ : Fin k → Bool) :
    (Finset.univ.filter fun τ' : Fin (k + 1) → Bool ↦
      (fun i : Fin k ↦ τ' (Fin.castLE (Nat.le_succ k) i)) = τ) =
    {Fin.snoc τ true, Fin.snoc τ false} := by
  ext τ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  have hcast : ∀ i : Fin k, Fin.castLE (Nat.le_succ k) i = i.castSucc := fun _ ↦ rfl
  refine ⟨fun hτ' ↦ ?_, ?_⟩
  · cases hlast : τ' (Fin.last k)
    · exact Or.inr (funext (Fin.lastCases (by simp [hlast]) fun i ↦ by
        rw [Fin.snoc_castSucc, ← hcast i]; exact congrFun hτ' i))
    · exact Or.inl (funext (Fin.lastCases (by simp [hlast]) fun i ↦ by
        rw [Fin.snoc_castSucc, ← hcast i]; exact congrFun hτ' i))
  · rintro (rfl | rfl) <;> exact funext fun i ↦ by rw [hcast i, Fin.snoc_castSucc]
private lemma state_map_embedLe_succ_mintermFin {k : ℕ}
    (ψ : State (FreeBooleanAlgebra (Fin (k + 1)))) (τ : Fin k → Bool) :
    ψ (embedLe (Nat.le_succ k) (mintermFin τ)) =
      ψ (mintermFin (Fin.snoc τ true)) + ψ (mintermFin (Fin.snoc τ false)) := by
  rw [embedLe_mintermFin_eq_sup, filter_castLE_succ_eq_pair]
  have hsup : ({Fin.snoc τ true, Fin.snoc τ false} : Finset (Fin (k + 1) → Bool)).SupIndep
      mintermFin := by rw [mintermFin_def]; exact BooleanAlgebra.supIndep_minterm _ _
  have hne : (Fin.snoc τ true : Fin (k + 1) → Bool) ≠ Fin.snoc τ false := fun heq ↦ by
    have := congrFun heq (Fin.last k); simp at this
  rw [ψ.map_finset_sup _ hsup, Finset.sum_pair hne]
private lemma comp_embedLe_induction {P : ∀ ⦃m : ℕ⦄, State (FreeBooleanAlgebra (Fin m)) → Prop}
    (hstep : ∀ {k : ℕ} {ψ : State (FreeBooleanAlgebra (Fin (k + 1)))},
      P ψ → P (ψ.comp (embedLe (Nat.le_succ k))))
    {n N : ℕ} (h : n ≤ N) {σ : State (FreeBooleanAlgebra (Fin N))} (hσ : P σ) :
    P (σ.comp (embedLe h)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    rwa [show σ.comp (embedLe h) = σ from DFunLike.ext _ _ fun x ↦ by
      rw [State.comp_apply, show embedLe h = embedLe (le_refl n) from rfl,
        embedLe_refl, BoundedLatticeHom.id_apply]]
  | succ d ih =>
    have h₁ := Nat.le_add_right n d; have h₂ := Nat.le_succ (n + d)
    rw [show σ.comp (embedLe h) = (σ.comp (embedLe h₂)).comp (embedLe h₁) from
      DFunLike.ext _ _ fun x ↦ by
        rw [State.comp_apply, DFunLike.congr_fun (embedLe_comp_embedLe h₁ h₂).symm x,
          BoundedLatticeHom.comp_apply, State.comp_apply, State.comp_apply]]
    exact ih h₁ (hstep hσ)
/-- Compatibility `(productStateFin p N).comp (embedLe h) = productStateFin p n`. -/
@[simp, grind =] theorem productStateFin_comp_embedLe (p : unitInterval) {n N : ℕ} (h : n ≤ N) :
    (productStateFin p N).comp (embedLe h) = productStateFin p n := by
  refine comp_embedLe_induction (P := fun m ψ ↦ ψ = productStateFin p m) ?_ h rfl
  rintro k _ rfl; apply DFunLike.ext; intro x; rw [State.comp_apply]
  let S := Finset.univ.filter fun τ : Fin k → Bool ↦ FreeBooleanAlgebra.eval τ x = true
  have hx : S.sup mintermFin = x := sup_filter_mintermFin_eq x
  have hsup : S.SupIndep (⇑(embedLe (Nat.le_succ k)) ∘ mintermFin) := fun U _ τ _ hτ ↦
    Finset.disjoint_sup_right.mpr fun τ' hτ'U ↦ disjoint_iff.mpr <|
      ((embedLe (Nat.le_succ k)).map_inf' _ _).symm.trans <|
        (congrArg (embedLe (Nat.le_succ k)) (disjoint_mintermFin_of_ne
          (τ₁ := τ) (τ₂ := τ') (fun heq ↦ hτ (heq ▸ hτ'U))).eq_bot).trans (map_bot _)
  rw [← hx, map_finset_sup, (productStateFin p (k + 1)).map_finset_sup S hsup, hx,
    productStateFin_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Function.comp_def, state_map_embedLe_succ_mintermFin, productStateFin_mintermFin,
    productWeight, posCount_finSnoc, negCount_finSnoc, ↓reduceIte, Bool.false_eq_true, add_zero]
  ring
@[simp, grind =] theorem productStateFin_embedLe (p : unitInterval) {n N : ℕ} (h : n ≤ N)
    (x : FreeBooleanAlgebra (Fin n)) :
    productStateFin p N (embedLe h x) = productStateFin p n x := by
  have hc := DFunLike.congr_fun (productStateFin_comp_embedLe p h) x; rwa [State.comp_apply] at hc
private lemma productStateFin_wellDef (p : unitInterval) {m₁ m₂ : ℕ}
    {x₁ : FreeBooleanAlgebra (Fin m₁)} {x₂ : FreeBooleanAlgebra (Fin m₂)}
    (h : embedFin m₁ x₁ = embedFin m₂ x₂) :
    productStateFin p m₁ x₁ = productStateFin p m₂ x₂ := by
  have hm₁ := le_max_left m₁ m₂; have hm₂ := le_max_right m₁ m₂
  have heq : embedLe hm₁ x₁ = embedLe hm₂ x₂ :=
    embedFin_injective (max m₁ m₂) (by rw [embedFin_embedLe, embedFin_embedLe, h])
  rw [← productStateFin_embedLe p hm₁ x₁, ← productStateFin_embedLe p hm₂ x₂, heq]
private noncomputable def productStateFun (p : unitInterval) (a : FreeBooleanAlgebra ℕ) : ℝ :=
  productStateFin p (exists_eq_embedFin a).choose (exists_eq_embedFin a).choose_spec.choose
private lemma productStateFun_eq (p : unitInterval) {a : FreeBooleanAlgebra ℕ} {m : ℕ}
    {b : FreeBooleanAlgebra (Fin m)} (hb : embedFin m b = a) :
    productStateFun p a = productStateFin p m b :=
  productStateFin_wellDef p ((exists_eq_embedFin a).choose_spec.choose_spec.trans hb.symm)
/-- The **product state** `π_p` on `FreeBooleanAlgebra ℕ` for `p ∈ [0, 1]`. -/
noncomputable def productState (p : unitInterval) : State (FreeBooleanAlgebra ℕ) where
  toFun := productStateFun p
  nonneg' _ := (productStateFin p _).nonneg _
  le_one' _ := (productStateFin p _).le_one _
  map_top' := (productStateFun_eq p (map_top (embedFin 0))).trans (productStateFin p 0).map_top
  map_sup_of_disjoint' {x y} hxy := by
    classical
    obtain ⟨n, hn⟩ :=
      exists_finset_subset_range_embedFin ({x, y} : Finset (FreeBooleanAlgebra ℕ))
    obtain ⟨bx, rfl⟩ := hn (a := x) (by simp); obtain ⟨by_, rfl⟩ := hn (a := y) (by simp)
    have hdisj : Disjoint bx by_ := disjoint_iff.mpr <| embedFin_injective n <|
      ((embedFin n).map_inf' bx by_).trans (hxy.eq_bot.trans (map_bot (embedFin n)).symm)
    exact (productStateFun_eq p ((embedFin n).map_sup' bx by_)).trans <|
      ((productStateFin p n).map_sup_of_disjoint hdisj).trans <|
        congrArg₂ (· + ·) (productStateFun_eq p rfl).symm (productStateFun_eq p rfl).symm
/-- Restriction of `productState p` along `embedFin m` recovers `productStateFin p m`. -/
@[simp, grind =] theorem productState_comp_embedFin (p : unitInterval) (m : ℕ) :
    (productState p).comp (embedFin m) = productStateFin p m :=
  DFunLike.ext _ _ fun _ ↦ (State.comp_apply _ _ _).trans (productStateFun_eq p rfl)
@[simp, grind =] theorem productState_embedFin (p : unitInterval) (m : ℕ)
    (x : FreeBooleanAlgebra (Fin m)) :
    productState p (embedFin m x) = productStateFin p m x := by
  have hc := DFunLike.congr_fun (productState_comp_embedFin p m) x; rwa [State.comp_apply] at hc
/-- `productState p` evaluates on every miniterm `omegaMiniterm τ` to
`p ^ posCount τ * (1 - p) ^ negCount τ`. -/
@[simp, grind =] theorem productState_omegaMiniterm (p : unitInterval) {m : ℕ}
    (τ : Fin m → Bool) :
    productState p (omegaMiniterm τ) = (p : ℝ) ^ posCount τ * (1 - (p : ℝ)) ^ negCount τ := by
  rw [omegaMiniterm, productState_embedFin, productStateFin_mintermFin, productWeight_apply]
/-- Uniqueness: `productState p` is the unique state of `FreeBooleanAlgebra ℕ` assigning
`productWeight p τ` to every miniterm `omegaMiniterm τ`. -/
theorem eq_productState_of_eval_omegaMiniterm (p : unitInterval)
    (σ : State (FreeBooleanAlgebra ℕ))
    (hσ : ∀ {m : ℕ} (τ : Fin m → Bool),
      σ (omegaMiniterm τ) = (p : ℝ) ^ posCount τ * (1 - (p : ℝ)) ^ negCount τ) :
    σ = productState p := by
  apply DFunLike.ext; intro a; obtain ⟨m, b, rfl⟩ := exists_eq_embedFin a
  rw [productState_embedFin]
  let S := Finset.univ.filter fun τ : Fin m → Bool ↦ FreeBooleanAlgebra.eval τ b = true
  have hb : S.sup mintermFin = b := sup_filter_mintermFin_eq b
  have hsup : S.SupIndep (⇑(embedFin m) ∘ mintermFin) := fun U _ τ _ hτ ↦ by
    simp only [Function.comp_def, embedFin_mintermFin]
    exact Finset.disjoint_sup_right.mpr fun τ' hτ'U ↦
      disjoint_omegaMiniterm_of_ne (fun heq ↦ hτ (heq ▸ hτ'U))
  rw [← hb, map_finset_sup, σ.map_finset_sup S hsup, hb, productStateFin_apply]
  exact Finset.sum_congr rfl fun τ _ ↦ by
    simp only [Function.comp_def, embedFin_mintermFin, hσ τ, productWeight_apply]
/-- Three-generator example:
`π_p((X_0 ⊓ X_1 ⊓ X_2) ⊔ (X_0 ⊓ X_1 ⊓ X_2ᶜ)) = p ^ 2 = π_p(X_0 ⊓ X_1)`. -/
theorem productState_example_three (p : unitInterval) :
    let X : ℕ → FreeBooleanAlgebra ℕ := FreeBooleanAlgebra.of
    productState p ((X 0 ⊓ X 1 ⊓ X 2) ⊔ (X 0 ⊓ X 1 ⊓ (X 2)ᶜ)) = (p : ℝ) ^ 2 ∧
      productState p (X 0 ⊓ X 1) = (p : ℝ) ^ 2 := by
  intro X
  have hid : (X 0 ⊓ X 1 ⊓ X 2) ⊔ (X 0 ⊓ X 1 ⊓ (X 2)ᶜ) = X 0 ⊓ X 1 := by
    ext σ; simp only [FreeBooleanAlgebra.eval_sup, FreeBooleanAlgebra.eval_inf,
      FreeBooleanAlgebra.eval_compl]
    cases FreeBooleanAlgebra.eval σ (X 0) <;> cases FreeBooleanAlgebra.eval σ (X 1) <;>
      cases FreeBooleanAlgebra.eval σ (X 2) <;> rfl
  have hX01 : X 0 ⊓ X 1 = omegaMiniterm (m := 2) (fun _ ↦ true) := by
    ext σ; rw [FreeBooleanAlgebra.eval_inf, Bool.eq_iff_iff, Bool.and_eq_true,
      eval_omegaMiniterm_eq_true_iff]; simp [X, Fin.forall_fin_two]
  have hval : productState p (X 0 ⊓ X 1) = (p : ℝ) ^ 2 := by
    rw [hX01, productState_omegaMiniterm, show posCount (m := 2) (fun _ ↦ true) = 2 by decide,
      show negCount (m := 2) (fun _ ↦ true) = 0 by decide]; ring
  exact ⟨congrArg (productState p) hid ▸ hval, hval⟩

end ProductState

section Exchangeable

/-- A state `σ` on `FreeBooleanAlgebra ℕ` is **exchangeable** if for every miniterm
`t = omegaMiniterm τ`, the value `σ t` depends only on `(posCount τ, negCount τ)`. -/
def IsExchangeable (σ : State (FreeBooleanAlgebra ℕ)) : Prop :=
  ∀ ⦃m₁ m₂ : ℕ⦄ (τ₁ : Fin m₁ → Bool) (τ₂ : Fin m₂ → Bool),
    posCount τ₁ = posCount τ₂ → negCount τ₁ = negCount τ₂ →
      σ (omegaMiniterm τ₁) = σ (omegaMiniterm τ₂)
@[simp, grind =] lemma isExchangeable_iff {σ : State (FreeBooleanAlgebra ℕ)} :
    IsExchangeable σ ↔ ∀ ⦃m₁ m₂ : ℕ⦄ (τ₁ : Fin m₁ → Bool) (τ₂ : Fin m₂ → Bool),
      posCount τ₁ = posCount τ₂ → negCount τ₁ = negCount τ₂ →
        σ (omegaMiniterm τ₁) = σ (omegaMiniterm τ₂) := Iff.rfl
theorem isExchangeable_iff_same_arity {σ : State (FreeBooleanAlgebra ℕ)} :
    IsExchangeable σ ↔ ∀ {m : ℕ} (τ₁ τ₂ : Fin m → Bool), posCount τ₁ = posCount τ₂ →
      σ (omegaMiniterm τ₁) = σ (omegaMiniterm τ₂) := by
  refine ⟨fun h m τ₁ τ₂ hpos ↦ h τ₁ τ₂ hpos ?_, fun h m₁ m₂ τ₁ τ₂ hpos hneg ↦ ?_⟩
  · have h₁ := posCount_add_negCount τ₁; have h₂ := posCount_add_negCount τ₂; omega
  · obtain rfl : m₁ = m₂ := by
      have h₁ := posCount_add_negCount τ₁; have h₂ := posCount_add_negCount τ₂; omega
    exact h τ₁ τ₂ hpos
/-- Finite-level exchangeability on `FreeBooleanAlgebra (Fin N)`: `σ (mintermFin τ)` depends only
on `posCount τ` (equivalently `(posCount τ, negCount τ)`). -/
def IsExchangeableFin {N : ℕ} (σ : State (FreeBooleanAlgebra (Fin N))) : Prop :=
  ∀ τ₁ τ₂ : Fin N → Bool, posCount τ₁ = posCount τ₂ → σ (mintermFin τ₁) = σ (mintermFin τ₂)
@[simp, grind =] lemma isExchangeableFin_iff {N : ℕ} {σ : State (FreeBooleanAlgebra (Fin N))} :
    IsExchangeableFin σ ↔ ∀ τ₁ τ₂ : Fin N → Bool, posCount τ₁ = posCount τ₂ →
      σ (mintermFin τ₁) = σ (mintermFin τ₂) := Iff.rfl
/-- Restricting an exchangeable state of `F_ω` to `F_N` via `embedFin N` yields an exchangeable
state of `F_N`. -/
theorem IsExchangeable.comp_embedFin {σ : State (FreeBooleanAlgebra ℕ)}
    (hσ : IsExchangeable σ) (N : ℕ) : IsExchangeableFin (σ.comp (embedFin N)) :=
  fun τ₁ τ₂ hpos ↦ by
    rw [State.comp_apply, State.comp_apply, embedFin_mintermFin, embedFin_mintermFin]
    exact isExchangeable_iff_same_arity.mp hσ τ₁ τ₂ hpos
/-- Restricting an exchangeable state of `F_N` along `embedLe h : F_n → F_N` yields an
exchangeable state of `F_n`. -/
theorem IsExchangeableFin.comp_embedLe {n N : ℕ} (h : n ≤ N)
    {σ : State (FreeBooleanAlgebra (Fin N))} (hσ : IsExchangeableFin σ) :
    IsExchangeableFin (σ.comp (embedLe h)) := by
  refine comp_embedLe_induction (P := fun _ ψ ↦ IsExchangeableFin ψ) ?_ h hσ
  intro k ψ hψ τ₁ τ₂ hpos; simp only [State.comp_apply, state_map_embedLe_succ_mintermFin]
  rw [hψ (Fin.snoc τ₁ true) (Fin.snoc τ₂ true) (by rw [posCount_finSnoc, posCount_finSnoc, hpos]),
    hψ (Fin.snoc τ₁ false) (Fin.snoc τ₂ false) (by rw [posCount_finSnoc, posCount_finSnoc, hpos])]
/-- Set of functions `FreeBooleanAlgebra ℕ → ℝ` realized by product states `π_p`. -/
noncomputable def productStateRange : Set (FreeBooleanAlgebra ℕ → ℝ) :=
  Set.range fun p : unitInterval ↦ (productState p : FreeBooleanAlgebra ℕ → ℝ)
lemma productStateRange_def : productStateRange =
    Set.range (fun p : unitInterval ↦ (productState p : FreeBooleanAlgebra ℕ → ℝ)) := by rfl
@[simp, grind =] lemma mem_productStateRange_iff {f : FreeBooleanAlgebra ℕ → ℝ} :
    f ∈ productStateRange ↔
      ∃ p : unitInterval, (productState p : FreeBooleanAlgebra ℕ → ℝ) = f := Iff.rfl
/-- Set of functions `FreeBooleanAlgebra ℕ → ℝ` realized by exchangeable states of `F_ω`. -/
def exchangeableStateSpace : Set (FreeBooleanAlgebra ℕ → ℝ) :=
  {f : FreeBooleanAlgebra ℕ → ℝ | ∃ σ : State (FreeBooleanAlgebra ℕ), IsExchangeable σ ∧ ⇑σ = f}
lemma exchangeableStateSpace_def :
    exchangeableStateSpace = {f : FreeBooleanAlgebra ℕ → ℝ |
      ∃ σ : State (FreeBooleanAlgebra ℕ), IsExchangeable σ ∧ ⇑σ = f} := by rfl
@[simp, grind =] lemma mem_exchangeableStateSpace_iff {f : FreeBooleanAlgebra ℕ → ℝ} :
    f ∈ exchangeableStateSpace ↔
      ∃ σ : State (FreeBooleanAlgebra ℕ), IsExchangeable σ ∧ ⇑σ = f := Iff.rfl
theorem mem_exchangeableStateSpace_iff_stateSpace {f : FreeBooleanAlgebra ℕ → ℝ} :
    f ∈ exchangeableStateSpace ↔ f ∈ stateSpace (FreeBooleanAlgebra ℕ) ∧
      ∀ ⦃m₁ m₂ : ℕ⦄ (τ₁ : Fin m₁ → Bool) (τ₂ : Fin m₂ → Bool),
        posCount τ₁ = posCount τ₂ → negCount τ₁ = negCount τ₂ →
          f (omegaMiniterm τ₁) = f (omegaMiniterm τ₂) := by
  refine ⟨fun ⟨σ, hσ, hcoe⟩ ↦ ?_, fun ⟨hf, hex⟩ ↦ ?_⟩
  · subst hcoe; have hmem := (stateEquivStateSpace (FreeBooleanAlgebra ℕ) σ).2
    rw [coe_stateEquivStateSpace_apply] at hmem; exact ⟨hmem, hσ⟩
  · let σ := (stateEquivStateSpace (FreeBooleanAlgebra ℕ)).symm ⟨f, hf⟩
    have hcoe : (σ : FreeBooleanAlgebra ℕ → ℝ) = f :=
      funext fun x ↦ stateEquivStateSpace_symm_apply ⟨f, hf⟩ x
    exact ⟨σ, fun m₁ m₂ τ₁ τ₂ hp hn ↦ by
      rw [congrFun hcoe _, congrFun hcoe _, hex τ₁ τ₂ hp hn], hcoe⟩
/-- `exchangeableStateSpace` is a convex subset of `FreeBooleanAlgebra ℕ → ℝ`. -/
theorem convex_exchangeableStateSpace : Convex ℝ exchangeableStateSpace := by
  intro f hf g hg a b ha hb hab
  rw [mem_exchangeableStateSpace_iff_stateSpace] at hf hg ⊢
  refine ⟨convex_stateSpace (FreeBooleanAlgebra ℕ) hf.1 hg.1 ha hb hab,
    fun m₁ m₂ τ₁ τ₂ hp hn ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.2 τ₁ τ₂ hp hn, hg.2 τ₁ τ₂ hp hn]
/-- For every `p ∈ [0, 1]`, the product state `productState p` is an exchangeable state of
`FreeBooleanAlgebra ℕ`. -/
theorem isExchangeable_productState (p : unitInterval) :
    IsExchangeable (productState p) := fun _ _ τ₁ τ₂ hpos hneg ↦ by
  rw [productState_omegaMiniterm, productState_omegaMiniterm, hpos, hneg]
theorem isExchangeableFin_productStateFin (p : unitInterval) (m : ℕ) :
    IsExchangeableFin (productStateFin p m) := by
  rw [← productState_comp_embedFin]; exact (isExchangeable_productState p).comp_embedFin m
theorem productStateRange_subset_exchangeableStateSpace :
    productStateRange ⊆ exchangeableStateSpace := by
  rintro _ ⟨p, rfl⟩; exact ⟨productState p, isExchangeable_productState p, rfl⟩
/-- Every convex combination of product states of `FreeBooleanAlgebra ℕ` in
`FreeBooleanAlgebra ℕ → ℝ` belongs to `exchangeableStateSpace`. -/
theorem convexHull_productStateRange_subset_exchangeableStateSpace :
    convexHull ℝ productStateRange ⊆ exchangeableStateSpace :=
  convexHull_min productStateRange_subset_exchangeableStateSpace convex_exchangeableStateSpace
/-- Every function in the convex hull of product states belongs to
`stateSpace (FreeBooleanAlgebra ℕ)` and realizes an exchangeable state of `F_ω`. -/
theorem isExchangeable_convexHull_productState {f : FreeBooleanAlgebra ℕ → ℝ}
    (hf : f ∈ convexHull ℝ (Set.range fun p : unitInterval ↦
      (productState p : FreeBooleanAlgebra ℕ → ℝ))) :
    f ∈ stateSpace (FreeBooleanAlgebra ℕ) ∧
      ∃ σ : State (FreeBooleanAlgebra ℕ),
        IsExchangeable σ ∧ (σ : FreeBooleanAlgebra ℕ → ℝ) = f := by
  have hex := convexHull_productStateRange_subset_exchangeableStateSpace hf
  exact ⟨(mem_exchangeableStateSpace_iff_stateSpace.mp hex).1, hex⟩

end Exchangeable

end Papers.arxiv_2107_00250
