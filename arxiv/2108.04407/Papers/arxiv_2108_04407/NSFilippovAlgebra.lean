module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Hou, Yunhe Sheng, "Reynolds $n$-Lie
   algebras and NS-$n$-Lie algebras", arXiv:2108.04407 (v2), https://arxiv.org/abs/2108.04407,
   DOI: https://doi.org/10.1080/00927872.2022.2113403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.FilippovAlgebra.Representation
public import Mathlib.Algebra.NonAssoc.PreLie.Basic
public import Papers.arxiv_2108_04407.ReynoldsOperator

/-!
# NS-$n$-Lie Algebras, $n$-Pre-Lie Algebras, and Reynolds NS-$n$-Lie Algebras

Formalization of Section 3.1 (`main.tex`, lines 736–868) of
Shuai Hou and Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*,
`arXiv:2108.04407v2`, under standard Lean axioms.

Over a commutative ring `K`, we define NS-$n$-Lie algebras (`NSFilippovAlgebra K n A`) equipped
with `leftBracket : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A`, `skewBracket : A [⋀^Fin n]→ₗ[K] A`,
and sub-adjacent bracket `nsSubAdjacentBracket`. We establish specializations to Filippov
algebras, $n$-pre-Lie algebras (`IsFilippovPreLie`, bridged at `n = 2` to Mathlib's
`LeftPreLieAlgebra`), and binary NS-Lie algebras (`n = 2`), prove that
`SubAdjacentFilippov K n A` is a Filippov algebra acting on `A` via `nsLeftRepresentation`,
construct NS-$n$-Lie algebras from Reynolds operators (`ReynoldsNSFilippov`), and prove concrete
non-degeneracy witnesses with both `leftBracket ≠ 0` and `skewBracket ≠ 0`.

## Main declarations
- `Papers.arxiv_2108_04407.nsSnoc`, `Papers.arxiv_2108_04407.nsSubAdjacentBracket`,
  `Papers.arxiv_2108_04407.NSFilippovAlgebra`, `Papers.arxiv_2108_04407.subAdjacentBracket`
- `Papers.arxiv_2108_04407.NSFilippovAlgebra.toFilippovAlgebraOfLeftZero`,
  `Papers.arxiv_2108_04407.NSFilippovAlgebra.ofFilippovAlgebra`,
  `Papers.arxiv_2108_04407.IsFilippovPreLie`,
  `Papers.arxiv_2108_04407.preLieLeftBracket`,
  `Papers.arxiv_2108_04407.isFilippovPreLie_of_leftPreLieAlgebra`,
  `Papers.arxiv_2108_04407.isFilippovPreLie_two_iff`,
  `Papers.arxiv_2108_04407.ToLeftPreLieAlgebra`,
  `Papers.arxiv_2108_04407.nsFilippovAlgebra_two_axioms`
- `Papers.arxiv_2108_04407.subAdjacentBracket_filippov`,
  `Papers.arxiv_2108_04407.SubAdjacentFilippov`,
  `Papers.arxiv_2108_04407.nsLeftRepresentation`
- `Papers.arxiv_2108_04407.nsFilippovAlgebraOfAdjointComp`,
  `Papers.arxiv_2108_04407.reynoldsNSLeftBracket`,
  `Papers.arxiv_2108_04407.reynoldsNSSkewBracket`,
  `Papers.arxiv_2108_04407.reynoldsNSFilippovAlgebra`,
  `Papers.arxiv_2108_04407.ReynoldsNSFilippov`
- `Papers.arxiv_2108_04407.det3ReynoldsNSFilippov_leftBracket_ne_zero`,
  `Papers.arxiv_2108_04407.exists_det3ReynoldsNSFilippov_nondegenerate`

## Source correspondence
- Definition 3.1 (``, ``–``,
  `main.tex` L743–758): `nsSubAdjacentBracket`, `NSFilippovAlgebra`, `subAdjacentBracket`,
  `NSFilippovAlgebra.ns_one_succ`, `NSFilippovAlgebra.ns_two_cons`,
  `NSFilippovAlgebra.ns_three_succ`.
- Remark 3.2 (`main.tex` L760–765): `NSFilippovAlgebra.toFilippovAlgebraOfLeftZero`,
  `NSFilippovAlgebra.ofFilippovAlgebra`, `IsFilippovPreLie`,
  `NSFilippovAlgebra.isFilippovPreLie_of_skewZero`, `NSFilippovAlgebra.ofFilippovPreLie`,
  `isFilippovPreLie_of_leftPreLieAlgebra`, `isFilippovPreLie_two_iff`, `ToLeftPreLieAlgebra`,
  `nsFilippovAlgebra_two_axioms`.
- Theorem 3.3 (`main.tex` L767–812): `subAdjacentBracket_filippov`, `SubAdjacentFilippov`,
  `SubAdjacentFilippov.instFilippovAlgebra`, `nsLeftRepresentation`.
- Theorem 3.4 (``, `main.tex` L814–847): `reynoldsNSLeftBracket`,
  `reynoldsNSSkewBracket`, `reynoldsNS_subAdjacentBracket`, `reynoldsNSFilippovAlgebra`,
  `ReynoldsNSFilippov`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2108_04407
open Algebra
open scoped TensorProduct

/-! ### 1. Tuple Helpers, Sub-Adjacent Bracket, and NS-$n$-Lie Algebras -/

/-- Append a final entry `w` to `x : Fin (n - 1) → α` to produce an `n`-tuple when `1 ≤ n`. -/
def nsSnoc {n : ℕ} {α : Type*} (hn : 1 ≤ n) (x : Fin (n - 1) → α) (w : α) : Fin n → α :=
  Fin.snoc x w ∘ Fin.cast (Nat.sub_add_cancel hn).symm

/-- Definitional unfolding of `nsSnoc`. -/
theorem nsSnoc_def {n : ℕ} {α : Type*} (hn : 1 ≤ n) (x : Fin (n - 1) → α) (w : α) :
    nsSnoc hn x w = Fin.snoc x w ∘ Fin.cast (Nat.sub_add_cancel hn).symm := by rfl

@[simp, grind =] theorem nsSnoc_succ {m : ℕ} {α : Type*} (x : Fin m → α) (w : α) :
    nsSnoc (Nat.succ_pos m) x w = Fin.snoc x w := by rfl

/-- Composition with `nsSnoc` commutes with `f : α → β`. -/
theorem comp_nsSnoc {n : ℕ} {α β : Type*} (hn : 1 ≤ n) (f : α → β)
    (x : Fin (n - 1) → α) (w : α) : f ∘ nsSnoc hn x w = nsSnoc hn (f ∘ x) (f w) := by
  rcases n with _ | m; · omega
  ext i; exact Fin.lastCases (by simp [nsSnoc_succ]) (fun j ↦ by simp [nsSnoc_succ]) i

/-- Compatibility of `FilippovAlgebra.snocRemoveNth` with `nsSnoc` and `removeNth`. -/
theorem snocRemoveNth_eq_nsSnoc_removeNth {n : ℕ} {α : Type*} (hn : 1 ≤ n)
    (i : Fin n) (y : Fin n → α) (w : α) :
    FilippovAlgebra.snocRemoveNth i y w = nsSnoc hn (FilippovAlgebra.removeNth i y) w := by rfl

private theorem castSucc_removeNth_snoc {q : ℕ} {α : Type*} (r : Fin (q + 1))
    (x : Fin (q + 1) → α) (z : α) :
    r.castSucc.removeNth (Fin.snoc (α := fun _ ↦ α) x z) =
      Fin.snoc (α := fun _ ↦ α) (r.removeNth x) z := by
  ext t; refine Fin.lastCases ?_ (fun p ↦ ?_) t
  · simp [Fin.removeNth, Fin.succAbove_of_le_castSucc _ _
      (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r))]
  · rcases lt_or_ge p.castSucc r with hlt | hge
    · simp [Fin.removeNth, Fin.succAbove_of_castSucc_lt _ _ hlt,
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
    · rw [Fin.snoc_castSucc]; simp only [Fin.removeNth, Fin.succAbove_of_le_castSucc _ _ hge,
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hge),
        ← Fin.castSucc_succ, Fin.snoc_castSucc]

private theorem removeNth_update_succAbove {q : ℕ} {α : Type*} (j : Fin (q + 1))
    (t : Fin q) (y : Fin (q + 1) → α) (v : α) :
    j.removeNth (Function.update y (j.succAbove t) v) = Function.update (j.removeNth y) t v := by
  ext s; rcases eq_or_ne s t with rfl | hst
  · simp [Fin.removeNth]
  · simp [Fin.removeNth, hst, (Fin.succAbove_right_injective).ne hst]

private theorem update_snoc_castSucc {m : ℕ} {α : Type*} (x : Fin m → α) (w : α)
    (i : Fin m) (v : α) :
    Function.update (Fin.snoc (α := fun _ ↦ α) x w) i.castSucc v =
      Fin.snoc (α := fun _ ↦ α) (Function.update x i v) w := by
  ext j; refine Fin.lastCases (by simp [(Fin.castSucc_lt_last i).ne.symm]) (fun k ↦ ?_) j
  rcases eq_or_ne k i with rfl | hki <;> simp [*]

private theorem comp_update {α β γ : Type*} [DecidableEq α] (f : β → γ)
    (u : α → β) (i : α) (v : β) :
    f ∘ Function.update u i v = Function.update (f ∘ u) i (f v) := by
  ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]

private theorem removeNth_comp {n : ℕ} {α β : Type*} (i : Fin n) (f : α → β) (u : Fin n → α) :
    FilippovAlgebra.removeNth i (f ∘ u) = f ∘ FilippovAlgebra.removeNth i u := by
  rcases n with _ | m; · exact i.elim0
  ext j; rfl

section SubAdjacentDef
variable {K : Type*} {n : ℕ} {A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

private def nsLeftUncurry {m : ℕ} (leftBracket : A [⋀^Fin m]→ₗ[K] Module.End K A) :
    A →ₗ[K] A [⋀^Fin m]→ₗ[K] A where
  toFun z := (LinearMap.applyₗ z).compAlternatingMap leftBracket
  map_add' z₁ z₂ := by ext x; simp
  map_smul' c z := by ext x; simp

/-- Antisymmetrization of `leftBracket : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A` into an
alternating `n`-ary bracket `y ↦ ∑ i, (-1)^(n - 1 - i) • leftBracket (removeNth i y) (y i)`. -/
def nsAntisymBracket : {n : ℕ} → (A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A) → A [⋀^Fin n]→ₗ[K] A
  | 0, _ => 0
  | m + 1, leftBracket =>
    (-1 : K) ^ m • AlternatingMap.alternatizeUncurryFin (nsLeftUncurry leftBracket)

@[simp, grind =] theorem nsAntisymBracket_apply
    (leftBracket : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A) (y : Fin n → A) :
    nsAntisymBracket leftBracket y = ∑ i : Fin n,
      (-1 : K) ^ (n - 1 - i.val) • leftBracket (FilippovAlgebra.removeNth i y) (y i) := by
  rcases n with _ | m; · simp [nsAntisymBracket]
  change ((-1 : K) ^ m • AlternatingMap.alternatizeUncurryFin (nsLeftUncurry leftBracket)) y = _
  rw [smul_apply, AlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (-1 : K) ^ m • ((-1 : ℤ) ^ (i : ℕ) • leftBracket (i.removeNth y) (y i)) =
    (-1 : K) ^ (m - i.val) • leftBracket (i.removeNth y) (y i)
  have h1 : ((-1 : ℤ) ^ (i : ℕ)) • leftBracket (i.removeNth y) (y i) =
      ((-1 : K) ^ (i : ℕ)) • leftBracket (i.removeNth y) (y i) := by
    rw [← Int.cast_smul_eq_zsmul K]; push_cast; rfl
  have hexp : m + (i : ℕ) = 2 * i.val + (m - i.val) := by omega
  rw [h1, smul_smul, ← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Sub-adjacent alternating `n`-ary bracket associated to `leftBracket` and `skewBracket`. -/
def nsSubAdjacentBracket (leftBracket : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A)
    (skewBracket : A [⋀^Fin n]→ₗ[K] A) : A [⋀^Fin n]→ₗ[K] A :=
  nsAntisymBracket leftBracket + skewBracket

/-- Definitional unfolding of `nsSubAdjacentBracket`. -/
theorem nsSubAdjacentBracket_def (leftBracket : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A)
    (skewBracket : A [⋀^Fin n]→ₗ[K] A) :
    nsSubAdjacentBracket leftBracket skewBracket =
      nsAntisymBracket leftBracket + skewBracket := by rfl

@[simp, grind =] theorem nsSubAdjacentBracket_apply
    (leftBracket : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A) (skewBracket : A [⋀^Fin n]→ₗ[K] A)
    (y : Fin n → A) : nsSubAdjacentBracket leftBracket skewBracket y =
      (∑ i : Fin n, (-1 : K) ^ (n - 1 - i.val) •
        leftBracket (FilippovAlgebra.removeNth i y) (y i)) + skewBracket y := by
  rw [nsSubAdjacentBracket_def, add_apply, nsAntisymBracket_apply]

variable (K) in
/-- Universal tensor-product lift `⋀[K]^(n - 1) A ⊗[K] A →ₗ[K] A` of `leftBracket`. -/
noncomputable def nsLeftExteriorTensor (leftBracket : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A) :
    (⋀[K]^(n - 1) A ⊗[K] A) →ₗ[K] A :=
  TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv leftBracket)

@[simp, grind =] theorem nsLeftExteriorTensor_tmul_ιMulti
    (leftBracket : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A) (x : Fin (n - 1) → A) (z : A) :
    nsLeftExteriorTensor K leftBracket (exteriorPower.ιMulti K (n - 1) x ⊗ₜ[K] z) =
      leftBracket x z := by simp [nsLeftExteriorTensor]
end SubAdjacentDef

/-- An NS-$n$-Lie algebra over `K` is a `K`-module `A` equipped with `leftBracket` and
`skewBracket` satisfying the three NS-$n$-Lie identities via `nsSubAdjacentBracket`. -/
class NSFilippovAlgebra (K : Type*) (n : ℕ) (A : Type*)
    [CommRing K] [AddCommGroup A] [Module K A] where
  /-- Alternating `(n - 1)`-multilinear left operation `{x₁, …, x_{n-1}, z}` on `A`. -/
  leftBracket (K n) {A} : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A
  /-- Alternating `n`-ary skew bracket `[x₁, …, xₙ]` on `A`. -/
  skewBracket (K) {n A} : A [⋀^Fin n]→ₗ[K] A
  /-- First NS-$n$-Lie identity: commutator of left multiplications. -/
  ns_one (hn : 1 ≤ n) (x y : Fin (n - 1) → A) (z : A) :
    leftBracket x (leftBracket y z) = leftBracket y (leftBracket x z) +
      ∑ j : Fin (n - 1), leftBracket
        (Function.update y j (nsSubAdjacentBracket leftBracket skewBracket (nsSnoc hn x (y j)))) z
  /-- Second NS-$n$-Lie identity: inserting the sub-adjacent bracket in slot `k : Fin (n - 1)`. -/
  ns_two (u : Fin (n - 1) → A) (k : Fin (n - 1)) (y : Fin n → A) (z : A) :
    leftBracket (Function.update u k (nsSubAdjacentBracket leftBracket skewBracket y)) z =
      ∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) •
        leftBracket (FilippovAlgebra.removeNth j y) (leftBracket (Function.update u k (y j)) z)
  /-- Third NS-$n$-Lie identity: compatibility of `skewBracket` and `leftBracket`. -/
  ns_three (hn : 1 ≤ n) (x : Fin (n - 1) → A) (y : Fin n → A) :
    skewBracket (nsSnoc hn x (nsSubAdjacentBracket leftBracket skewBracket y)) =
      (∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) • skewBracket (FilippovAlgebra.snocRemoveNth j y
        (nsSubAdjacentBracket leftBracket skewBracket (nsSnoc hn x (y j))))) -
      leftBracket x (skewBracket y) + ∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) •
        leftBracket (FilippovAlgebra.removeNth j y) (skewBracket (nsSnoc hn x (y j)))

/-- Sub-adjacent alternating `n`-ary bracket `⟦y₁, …, yₙ⟧` of an `NSFilippovAlgebra K n A`. -/
def subAdjacentBracket (K : Type*) {n : ℕ} {A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    [NSFilippovAlgebra K n A] : A [⋀^Fin n]→ₗ[K] A :=
  nsSubAdjacentBracket (NSFilippovAlgebra.leftBracket K n) (NSFilippovAlgebra.skewBracket K)

/-- Definitional unfolding of `subAdjacentBracket`. -/
theorem subAdjacentBracket_def (K : Type*) {n : ℕ} {A : Type*} [CommRing K] [AddCommGroup A]
    [Module K A] [NSFilippovAlgebra K n A] : subAdjacentBracket K (n := n) (A := A) =
      nsSubAdjacentBracket (NSFilippovAlgebra.leftBracket K n)
        (NSFilippovAlgebra.skewBracket K) := by rfl

@[simp, grind =] theorem subAdjacentBracket_apply (K : Type*) {n : ℕ} {A : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [NSFilippovAlgebra K n A] (y : Fin n → A) :
    subAdjacentBracket K y = (∑ i : Fin n, (-1 : K) ^ (n - 1 - i.val) •
      NSFilippovAlgebra.leftBracket K n (FilippovAlgebra.removeNth i y) (y i)) +
      NSFilippovAlgebra.skewBracket K y := by
  rw [subAdjacentBracket_def, nsSubAdjacentBracket_apply]

namespace NSFilippovAlgebra
section BasicAPI
variable (K : Type*) {n : ℕ} {A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [NSFilippovAlgebra K n A]

/-- First NS-$n$-Lie identity stated with `subAdjacentBracket K`. -/
theorem leftBracket_leftBracket (hn : 1 ≤ n) (x y : Fin (n - 1) → A) (z : A) :
    leftBracket K n x (leftBracket K n y z) = leftBracket K n y (leftBracket K n x z) +
      ∑ j : Fin (n - 1),
        leftBracket K n (Function.update y j (subAdjacentBracket K (nsSnoc hn x (y j)))) z :=
  ns_one hn x y z

/-- Second NS-$n$-Lie identity stated with `subAdjacentBracket K` in slot `k : Fin (n - 1)`. -/
theorem leftBracket_update_subAdjacent (u : Fin (n - 1) → A) (k : Fin (n - 1))
    (y : Fin n → A) (z : A) :
    leftBracket K n (Function.update u k (subAdjacentBracket K y)) z =
      ∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) • leftBracket K n (FilippovAlgebra.removeNth j y)
        (leftBracket K n (Function.update u k (y j)) z) :=
  ns_two u k y z

/-- Third NS-$n$-Lie identity stated with `subAdjacentBracket K`. -/
theorem skewBracket_nsSnoc_subAdjacent (hn : 1 ≤ n) (x : Fin (n - 1) → A) (y : Fin n → A) :
    skewBracket K (nsSnoc hn x (subAdjacentBracket K y)) =
      (∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) • skewBracket K
        (FilippovAlgebra.snocRemoveNth j y (subAdjacentBracket K (nsSnoc hn x (y j))))) -
      leftBracket K n x (skewBracket K y) + ∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) •
        leftBracket K n (FilippovAlgebra.removeNth j y) (skewBracket K (nsSnoc hn x (y j))) :=
  ns_three hn x y

/-- `Function.update` reformulation of the third NS-$n$-Lie identity. -/
theorem skewBracket_nsSnoc_subAdjacent_update (hn : 1 ≤ n) (x : Fin (n - 1) → A)
    (y : Fin n → A) :
    skewBracket K (nsSnoc hn x (subAdjacentBracket K y)) =
      (∑ j : Fin n,
        skewBracket K (Function.update y j (subAdjacentBracket K (nsSnoc hn x (y j))))) -
      leftBracket K n x (skewBracket K y) + ∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) •
        leftBracket K n (FilippovAlgebra.removeNth j y) (skewBracket K (nsSnoc hn x (y j))) := by
  rw [skewBracket_nsSnoc_subAdjacent K hn x y]; congr 2
  exact Finset.sum_congr rfl fun j _ ↦ (skewBracket K).smul_map_snocRemoveNth j y _
end BasicAPI

section SuccAPI
variable (K : Type*) {m : ℕ} {A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

/-- First NS-$(m + 1)$-Lie identity in `Fin.snoc` form. -/
theorem ns_one_succ [NSFilippovAlgebra K (m + 1) A] (x y : Fin m → A) (z : A) :
    leftBracket K (m + 1) x (leftBracket K (m + 1) y z) =
      leftBracket K (m + 1) y (leftBracket K (m + 1) x z) + ∑ j : Fin m,
        leftBracket K (m + 1) (Function.update y j (subAdjacentBracket K (Fin.snoc x (y j)))) z :=
  ns_one (Nat.succ_pos m) x y z

/-- Second NS-$(m + 2)$-Lie identity in leading-slot `Fin.cons` form. -/
theorem ns_two_cons [NSFilippovAlgebra K (m + 2) A] (x : Fin m → A) (y : Fin (m + 2) → A)
    (z : A) :
    leftBracket K (m + 2) (Fin.cons (subAdjacentBracket K y) x) z =
      ∑ j : Fin (m + 2), (-1 : K) ^ (m + 1 - j.val) •
        leftBracket K (m + 2) (j.removeNth y) (leftBracket K (m + 2) (Fin.cons (y j) x) z) := by
  let u0 : Fin (m + 1) → A := Fin.cons 0 x
  have h := leftBracket_update_subAdjacent K u0 (0 : Fin (m + 1)) y z
  have hcons (a : A) : Function.update u0 (0 : Fin (m + 1)) a = Fin.cons a x := by
    ext i; refine Fin.cases (by simp [u0]) (fun j ↦ by simp [u0]) i
  have hm : m + 2 - 1 = m + 1 := rfl
  simp only [hm, hcons, FilippovAlgebra.removeNth_succ] at h; exact h

/-- Third NS-$(m + 1)$-Lie identity in `Fin.snoc` form. -/
theorem ns_three_succ [NSFilippovAlgebra K (m + 1) A] (x : Fin m → A) (y : Fin (m + 1) → A) :
    skewBracket K (Fin.snoc x (subAdjacentBracket K y)) =
      (∑ j : Fin (m + 1), (-1 : K) ^ (m - j.val) •
        skewBracket K (Fin.snoc (j.removeNth y) (subAdjacentBracket K (Fin.snoc x (y j))))) -
      leftBracket K (m + 1) x (skewBracket K y) + ∑ j : Fin (m + 1), (-1 : K) ^ (m - j.val) •
        leftBracket K (m + 1) (j.removeNth y) (skewBracket K (Fin.snoc x (y j))) :=
  ns_three (Nat.succ_pos m) x y
end SuccAPI

section Transport
variable {K : Type*} {n : ℕ} {A B : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [NSFilippovAlgebra K n A]

private def conjEnd (e : A ≃ₗ[K] B) : Module.End K A →ₗ[K] Module.End K B where
  toFun f := e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap
  map_add' _ _ := by ext b; simp
  map_smul' _ _ := by ext b; simp

/-- Transport an `NSFilippovAlgebra K n` structure across `e : A ≃ₗ[K] B`. -/
@[instance_reducible]
def ofLinearEquiv (e : A ≃ₗ[K] B) : NSFilippovAlgebra K n B :=
  let eL : B [⋀^Fin (n - 1)]→ₗ[K] Module.End K B :=
    ((conjEnd e).compAlternatingMap (leftBracket K n (A := A))).compLinearMap e.symm.toLinearMap
  let eB : B [⋀^Fin n]→ₗ[K] B :=
    e.toLinearMap.compAlternatingMap ((skewBracket K (A := A)).compLinearMap e.symm.toLinearMap)
  have heL (x : Fin (n - 1) → B) (z : B) :
      e.symm (eL x z) = leftBracket K n (e.symm ∘ x) (e.symm z) := e.symm_apply_apply _
  have heB (y : Fin n → B) : e.symm (eB y) = skewBracket K (e.symm ∘ y) := e.symm_apply_apply _
  have hsub (y : Fin n → B) :
      e.symm (nsSubAdjacentBracket eL eB y) = subAdjacentBracket K (e.symm ∘ y) := by
    rw [nsSubAdjacentBracket_apply, subAdjacentBracket_apply, map_add, map_sum, heB]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, heL, removeNth_comp]; rfl
  { leftBracket := eL, skewBracket := eB
    ns_one hn x y z := by
      apply e.symm.injective; rw [map_add, map_sum, heL, heL, heL, heL,
        leftBracket_leftBracket K hn (e.symm ∘ x) (e.symm ∘ y) (e.symm z)]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heL, comp_update, hsub, comp_nsSnoc]; rfl
    ns_two u k y z := by
      apply e.symm.injective; rw [map_sum, heL, comp_update, hsub,
        leftBracket_update_subAdjacent K (e.symm ∘ u) k (e.symm ∘ y) (e.symm z)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, heL, heL, removeNth_comp, comp_update]; rfl
    ns_three hn x y := by
      apply e.symm.injective; rw [map_add, map_sub, map_sum, map_sum, heB, comp_nsSnoc, hsub,
        skewBracket_nsSnoc_subAdjacent K hn (e.symm ∘ x) (e.symm ∘ y), heL, heB]
      have hs1 : (∑ j : Fin n, e.symm ((-1 : K) ^ (n - 1 - j.val) • eB
          (FilippovAlgebra.snocRemoveNth j y (nsSubAdjacentBracket eL eB (nsSnoc hn x (y j)))))) =
          ∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) • skewBracket K
            (FilippovAlgebra.snocRemoveNth j (e.symm ∘ y)
              (subAdjacentBracket K (nsSnoc hn (e.symm ∘ x) ((e.symm ∘ y) j)))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, heB, snocRemoveNth_eq_nsSnoc_removeNth hn, comp_nsSnoc, ← removeNth_comp,
          hsub, comp_nsSnoc, ← snocRemoveNth_eq_nsSnoc_removeNth hn]; rfl
      have hs2 : (∑ j : Fin n, e.symm ((-1 : K) ^ (n - 1 - j.val) •
          eL (FilippovAlgebra.removeNth j y) (eB (nsSnoc hn x (y j))))) =
          ∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) • leftBracket K n
            (FilippovAlgebra.removeNth j (e.symm ∘ y))
            (skewBracket K (nsSnoc hn (e.symm ∘ x) ((e.symm ∘ y) j))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, heL, heB, removeNth_comp, comp_nsSnoc]; rfl
      rw [hs1, hs2] }

/-- Transported `leftBracket` of `NSFilippovAlgebra.ofLinearEquiv e`. -/
theorem ofLinearEquiv_leftBracket (e : A ≃ₗ[K] B) (x : Fin (n - 1) → B) (z : B) :
    @leftBracket K n B _ _ _ (ofLinearEquiv e) x z =
      e (leftBracket K n (e.symm ∘ x) (e.symm z)) := by rfl

/-- Transported `skewBracket` of `NSFilippovAlgebra.ofLinearEquiv e`. -/
theorem ofLinearEquiv_skewBracket (e : A ≃ₗ[K] B) (y : Fin n → B) :
    @skewBracket K n B _ _ _ (ofLinearEquiv e) y =
      e (skewBracket K (e.symm ∘ y)) := by rfl
end Transport

/-! ### 2. Specializations: Filippov Algebras, $n$-Pre-Lie Algebras, and Binary NS-Lie Algebras -/

section Specializations
variable {K : Type*} {n : ℕ} {A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

/-- If `leftBracket K n = 0` on an `NSFilippovAlgebra K n A`, then `skewBracket K` equips `A`
with a `FilippovAlgebra K n A` structure. -/
@[instance_reducible]
def toFilippovAlgebraOfLeftZero [NSFilippovAlgebra K n A]
    (hleft : leftBracket K n (A := A) = 0) : FilippovAlgebra K n A where
  bracket := skewBracket K
  filippov_top x y k := by
    rcases n with _ | m; · exact k.elim0
    have hsub : subAdjacentBracket K (n := m + 1) (A := A) = skewBracket K := by
      ext v; simp [subAdjacentBracket_apply, hleft]
    have h3 := skewBracket_nsSnoc_subAdjacent_update K (Nat.succ_pos m) (k.removeNth x) y
    simp only [hleft, zero_apply, LinearMap.zero_apply, sub_zero, smul_zero,
      Finset.sum_const_zero, add_zero, hsub, nsSnoc_succ] at h3
    rw [← (skewBracket K).smul_map_snoc_removeNth k x (skewBracket K y), h3, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← (skewBracket K).map_update_smul, (skewBracket K).smul_map_snoc_removeNth]

/-- Every `FilippovAlgebra K n A` is an `NSFilippovAlgebra K n A` with `leftBracket = 0` and
`skewBracket = FilippovAlgebra.bracket K`. -/
@[instance_reducible]
def ofFilippovAlgebra [FilippovAlgebra K n A] : NSFilippovAlgebra K n A where
  leftBracket := 0
  skewBracket := FilippovAlgebra.bracket K
  ns_one _ _ _ _ := by simp
  ns_two _ _ _ _ := by simp
  ns_three hn x y := by
    have hsub : nsSubAdjacentBracket (0 : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A)
        (FilippovAlgebra.bracket K) = FilippovAlgebra.bracket K := by ext v; simp
    rw [hsub]; simp only [zero_apply, LinearMap.zero_apply, sub_zero, smul_zero,
      Finset.sum_const_zero, add_zero]
    rcases n with _ | m; · omega
    rw [nsSnoc_succ, FilippovAlgebra.bracket_snoc_bracket]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [FilippovAlgebra.snocRemoveNth_succ, nsSnoc_succ,
      FilippovAlgebra.smul_bracket_snoc_removeNth]

@[simp] theorem ofFilippovAlgebra_leftBracket [FilippovAlgebra K n A] :
    @leftBracket K n A _ _ _ ofFilippovAlgebra = 0 := by rfl
@[simp] theorem ofFilippovAlgebra_skewBracket [FilippovAlgebra K n A] :
    @skewBracket K n A _ _ _ ofFilippovAlgebra = FilippovAlgebra.bracket K := by rfl
end Specializations
end NSFilippovAlgebra

/-- An $n$-pre-Lie algebra structure on a `K`-module `A` given by an alternating
`(n - 1)`-multilinear left operation `leftBracket` satisfying the two $n$-pre-Lie identities. -/
def IsFilippovPreLie (K : Type*) (n : ℕ) {A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (leftBracket : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A) : Prop :=
  (∀ (hn : 1 ≤ n) (x y : Fin (n - 1) → A) (z : A),
    leftBracket x (leftBracket y z) = leftBracket y (leftBracket x z) + ∑ j : Fin (n - 1),
      leftBracket (Function.update y j (nsAntisymBracket leftBracket (nsSnoc hn x (y j)))) z) ∧
  (∀ (u : Fin (n - 1) → A) (k : Fin (n - 1)) (y : Fin n → A) (z : A),
    leftBracket (Function.update u k (nsAntisymBracket leftBracket y)) z =
      ∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) •
        leftBracket (FilippovAlgebra.removeNth j y) (leftBracket (Function.update u k (y j)) z))

/-- Definitional unfolding of `IsFilippovPreLie`. -/
theorem isFilippovPreLie_def (K : Type*) (n : ℕ) {A : Type*} [CommRing K] [AddCommGroup A]
    [Module K A] (leftBracket : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A) :
    IsFilippovPreLie K n leftBracket = ((∀ (hn : 1 ≤ n) (x y : Fin (n - 1) → A) (z : A),
      leftBracket x (leftBracket y z) = leftBracket y (leftBracket x z) + ∑ j : Fin (n - 1),
        leftBracket (Function.update y j (nsAntisymBracket leftBracket (nsSnoc hn x (y j)))) z) ∧
      (∀ (u : Fin (n - 1) → A) (k : Fin (n - 1)) (y : Fin n → A) (z : A),
        leftBracket (Function.update u k (nsAntisymBracket leftBracket y)) z =
          ∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) • leftBracket (FilippovAlgebra.removeNth j y)
            (leftBracket (Function.update u k (y j)) z))) := by rfl

@[simp, grind =] theorem isFilippovPreLie_iff {K : Type*} {n : ℕ} {A : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] {leftBracket : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A} :
    IsFilippovPreLie K n leftBracket ↔ (∀ (hn : 1 ≤ n) (x y : Fin (n - 1) → A) (z : A),
      leftBracket x (leftBracket y z) = leftBracket y (leftBracket x z) + ∑ j : Fin (n - 1),
        leftBracket (Function.update y j (nsAntisymBracket leftBracket (nsSnoc hn x (y j)))) z) ∧
      (∀ (u : Fin (n - 1) → A) (k : Fin (n - 1)) (y : Fin n → A) (z : A),
        leftBracket (Function.update u k (nsAntisymBracket leftBracket y)) z =
          ∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) • leftBracket (FilippovAlgebra.removeNth j y)
            (leftBracket (Function.update u k (y j)) z)) := Iff.rfl

namespace NSFilippovAlgebra
/-- If `skewBracket = 0` on an `NSFilippovAlgebra K n A`, then `leftBracket` defines an
$n$-pre-Lie algebra structure on `A`. -/
theorem isFilippovPreLie_of_skewZero {K : Type*} {n : ℕ} {A : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [NSFilippovAlgebra K n A]
    (hskew : skewBracket K (n := n) (A := A) = 0) :
    IsFilippovPreLie K n (leftBracket K n (A := A)) := by
  have hsub : nsSubAdjacentBracket (leftBracket K n (A := A)) (skewBracket K) =
      nsAntisymBracket (leftBracket K n) := by rw [nsSubAdjacentBracket_def, hskew, add_zero]
  exact ⟨fun hn x y z ↦ by simpa only [hsub] using ns_one (K := K) (A := A) hn x y z,
    fun u k y z ↦ by simpa only [hsub] using ns_two (K := K) (A := A) u k y z⟩

/-- Every $n$-pre-Lie algebra gives an `NSFilippovAlgebra K n A` with `skewBracket = 0`. -/
@[instance_reducible]
def ofFilippovPreLie {K : Type*} {n : ℕ} {A : Type*} [CommRing K] [AddCommGroup A]
    [Module K A] (leftBracket : A [⋀^Fin (n - 1)]→ₗ[K] Module.End K A)
    (hpre : IsFilippovPreLie K n leftBracket) : NSFilippovAlgebra K n A where
  leftBracket := leftBracket
  skewBracket := 0
  ns_one hn x y z := by simpa only [nsSubAdjacentBracket_def, add_zero] using hpre.1 hn x y z
  ns_two u k y z := by simpa only [nsSubAdjacentBracket_def, add_zero] using hpre.2 u k y z
  ns_three _ _ _ := by simp
end NSFilippovAlgebra

section LeftPreLieBridge

private def preLieMulLeftLinear (K A : Type*) [CommRing K]
    [LeftPreLieRing A] [LeftPreLieAlgebra K A] : A →ₗ[K] Module.End K A where
  toFun x :=
    { toFun := fun y ↦ x * y
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun c y ↦ by simp [mul_smul_comm] }
  map_add' _ _ := by ext y; simp [add_mul]
  map_smul' _ _ := by ext y; simp [smul_mul_assoc]

/-- Alternating `1`-ary left multiplication map associated to a `LeftPreLieAlgebra K A`. -/
def preLieLeftBracket (K A : Type*) [CommRing K]
    [LeftPreLieRing A] [LeftPreLieAlgebra K A] :
    A [⋀^Fin (2 - 1)]→ₗ[K] Module.End K A :=
  AlternatingMap.ofSubsingleton K A (Module.End K A) (0 : Fin 1) (preLieMulLeftLinear K A)

@[simp, grind =] theorem preLieLeftBracket_apply {K A : Type*} [CommRing K]
    [LeftPreLieRing A] [LeftPreLieAlgebra K A]
    (x : Fin (2 - 1) → A) (z : A) : preLieLeftBracket K A x z = x 0 * z := by rfl

/-- Every `LeftPreLieAlgebra K A` defines a binary `2`-pre-Lie algebra `IsFilippovPreLie K 2`. -/
theorem isFilippovPreLie_of_leftPreLieAlgebra (K A : Type*) [CommRing K]
    [LeftPreLieRing A] [LeftPreLieAlgebra K A] :
    IsFilippovPreLie K 2 (preLieLeftBracket K A) := by
  have hassoc (a b c : A) : a * (b * c) = b * (a * c) + (a * b - b * a) * c := by
    have hs := LeftPreLieRing.assoc_symm a b c
    rw [associator_apply, associator_apply] at hs
    rw [sub_mul]
    rw [sub_eq_iff_eq_add] at hs
    rw [← sub_eq_iff_eq_add'] at hs
    calc
      a * (b * c) = (a * b) * c - ((b * a) * c - b * (a * c)) := hs.symm
      _ = b * (a * c) + (a * b * c - b * a * c) := by abel
  have hrem0 (a b : A) : FilippovAlgebra.removeNth (0 : Fin 2) ![a, b] = ![b] := by
    ext i; fin_cases i; rfl
  have hrem1 (a b : A) : FilippovAlgebra.removeNth (1 : Fin 2) ![a, b] = ![a] := by
    ext i; fin_cases i; rfl
  have hpl (u : Fin (2 - 1) → A) (v : A) : preLieLeftBracket K A u v = u 0 * v := rfl
  have hanti (a b : A) : nsAntisymBracket (preLieLeftBracket K A) ![a, b] = a * b - b * a := by
    rw [nsAntisymBracket_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceSub, pow_one, pow_zero, one_smul,
      neg_one_smul, hrem0, hrem1, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [hpl, hpl]
    simp only [Matrix.cons_val_zero]
    rw [sub_eq_add_neg, add_comm]
  refine ⟨fun hn x y z ↦ ?_, fun u k y z ↦ ?_⟩
  · rw [Fin.sum_univ_one]
    have hsn : nsSnoc hn x (y 0) = ![x 0, y 0] := by
      ext i; fin_cases i <;> rfl
    have hupd : Function.update y 0 (nsAntisymBracket (preLieLeftBracket K A) ![x 0, y 0]) =
        ![x 0 * y 0 - y 0 * x 0] := by
      ext i; fin_cases i; simp [hanti]
    rw [hsn, hupd, hpl, hpl, hpl, hpl, hpl]
    simp only [Matrix.cons_val_zero]
    exact hassoc (x 0) (y 0) z
  · have hy : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
    have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
    subst hk
    have hupd0 : ∀ w : A, Function.update u 0 w = ![w] := by
      intro w; ext i; fin_cases i; rfl
    rw [Fin.sum_univ_two, hupd0, hupd0, hupd0, hy, hanti]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceSub, pow_one, pow_zero, one_smul,
      neg_one_smul, hrem0, hrem1, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [hpl, hpl, hpl, hpl, hpl]
    simp only [Matrix.cons_val_zero]
    rw [hassoc (y 0) (y 1) z]
    abel

/-- Every `LeftPreLieAlgebra K A` yields a binary `NSFilippovAlgebra K 2 A` with
`skewBracket = 0`. -/
@[instance_reducible]
def NSFilippovAlgebra.ofLeftPreLieAlgebra (K A : Type*) [CommRing K]
    [LeftPreLieRing A] [LeftPreLieAlgebra K A] :
    NSFilippovAlgebra K 2 A :=
  NSFilippovAlgebra.ofFilippovPreLie (preLieLeftBracket K A)
    (isFilippovPreLie_of_leftPreLieAlgebra K A)

/-- Characterization of `IsFilippovPreLie K 2 leftBracket` via the left pre-Lie associator
symmetry identity `(x * y) * z - x * (y * z) = (y * x) * z - y * (x * z)` for
`x * y := leftBracket ![x] y`. -/
theorem isFilippovPreLie_two_iff {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (leftBracket : A [⋀^Fin (2 - 1)]→ₗ[K] Module.End K A) :
    IsFilippovPreLie K 2 leftBracket ↔
      ∀ x y z : A,
        leftBracket ![leftBracket ![x] y] z - leftBracket ![x] (leftBracket ![y] z) =
          leftBracket ![leftBracket ![y] x] z - leftBracket ![y] (leftBracket ![x] z) := by
  have hrem0 (a b : A) : FilippovAlgebra.removeNth (0 : Fin 2) ![a, b] = ![b] := by
    ext i; fin_cases i; rfl
  have hrem1 (a b : A) : FilippovAlgebra.removeNth (1 : Fin 2) ![a, b] = ![a] := by
    ext i; fin_cases i; rfl
  have hanti (a b : A) :
      nsAntisymBracket leftBracket ![a, b] = leftBracket ![a] b - leftBracket ![b] a := by
    rw [nsAntisymBracket_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceSub, pow_one, pow_zero, one_smul,
      neg_one_smul, hrem0, hrem1, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    abel
  have hsub (a b z : A) :
      leftBracket ![leftBracket ![a] b - leftBracket ![b] a] z =
        leftBracket ![leftBracket ![a] b] z - leftBracket ![leftBracket ![b] a] z := by
    have hs := leftBracket.map_update_sub ![leftBracket ![a] b] 0
      (leftBracket ![a] b) (leftBracket ![b] a)
    have hs1 : Function.update ![leftBracket ![a] b] 0
        (leftBracket ![a] b - leftBracket ![b] a) =
        ![leftBracket ![a] b - leftBracket ![b] a] := by ext i; fin_cases i; rfl
    have hs2 : Function.update ![leftBracket ![a] b] 0 (leftBracket ![a] b) =
        ![leftBracket ![a] b] := by ext i; fin_cases i; rfl
    have hs3 : Function.update ![leftBracket ![a] b] 0 (leftBracket ![b] a) =
        ![leftBracket ![b] a] := by ext i; fin_cases i; rfl
    rw [hs1, hs2, hs3] at hs
    exact congrArg (fun f : Module.End K A ↦ f z) hs
  constructor
  · intro h x y z
    have h1 := h.1 (by decide) ![x] ![y] z
    rw [Fin.sum_univ_one] at h1
    have hsn : nsSnoc (by decide : 1 ≤ 2) ![x] (![y] 0) = ![x, y] := by
      ext i; fin_cases i <;> rfl
    have hupd : Function.update ![y] 0 (nsAntisymBracket leftBracket ![x, y]) =
        ![leftBracket ![x] y - leftBracket ![y] x] := by
      ext i; fin_cases i; simp [hanti]
    rw [hsn, hupd, hsub] at h1
    rw [sub_eq_sub_iff_add_eq_add, h1]
    abel
  · intro h
    refine ⟨fun hn x y z ↦ ?_, fun u k y z ↦ ?_⟩
    · have hx : x = ![x 0] := by ext i; fin_cases i; rfl
      have hy : y = ![y 0] := by ext i; fin_cases i; rfl
      rw [Fin.sum_univ_one, hx, hy]
      have hsn : nsSnoc hn ![x 0] (![y 0] 0) = ![x 0, y 0] := by
        ext i; fin_cases i <;> rfl
      have hupd : Function.update ![y 0] 0 (nsAntisymBracket leftBracket ![x 0, y 0]) =
          ![leftBracket ![x 0] (y 0) - leftBracket ![y 0] (x 0)] := by
        ext i; fin_cases i; simp [hanti]
      rw [hsn, hupd, hsub]
      have hh := h (x 0) (y 0) z
      rw [sub_eq_sub_iff_add_eq_add] at hh
      calc
        leftBracket ![x 0] (leftBracket ![y 0] z)
          = (leftBracket ![leftBracket ![y 0] (x 0)] z +
              leftBracket ![x 0] (leftBracket ![y 0] z)) -
              leftBracket ![leftBracket ![y 0] (x 0)] z := by abel
        _ = (leftBracket ![leftBracket ![x 0] (y 0)] z +
              leftBracket ![y 0] (leftBracket ![x 0] z)) -
              leftBracket ![leftBracket ![y 0] (x 0)] z := by rw [← hh]
        _ = leftBracket ![y 0] (leftBracket ![x 0] z) +
              (leftBracket ![leftBracket ![x 0] (y 0)] z -
                leftBracket ![leftBracket ![y 0] (x 0)] z) := by abel
    · have hy : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
      have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
      subst hk
      have hupd0 : ∀ w : A, Function.update u 0 w = ![w] := by
        intro w; ext i; fin_cases i; rfl
      rw [Fin.sum_univ_two, hupd0, hupd0, hupd0, hy, hanti, hsub]
      simp only [Fin.val_zero, Fin.val_one, Nat.reduceSub, pow_one, pow_zero, one_smul,
        neg_one_smul, hrem0, hrem1, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      have hh := h (y 0) (y 1) z
      rw [sub_eq_iff_eq_add] at hh
      rw [hh]
      abel

/-- Nominal wrapper equipping a module `A` and `leftBracket : A [⋀^Fin (2 - 1)]→ₗ[K] End K A`
with multiplication `x * y := leftBracket ![x] y`, becoming a Mathlib `LeftPreLieRing` and
`LeftPreLieAlgebra K` whenever `IsFilippovPreLie K 2 leftBracket` holds. -/
structure ToLeftPreLieAlgebra (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    (leftBracket : A [⋀^Fin (2 - 1)]→ₗ[K] Module.End K A) where
  /-- Wrap an element of `A` in `ToLeftPreLieAlgebra K A leftBracket`. -/
  ofPreLie ::
  /-- Underlying element of `A`. -/
  val : A

namespace ToLeftPreLieAlgebra
section Structure
variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  {leftBracket : A [⋀^Fin (2 - 1)]→ₗ[K] Module.End K A}

@[ext] theorem ext {a b : ToLeftPreLieAlgebra K A leftBracket} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h

/-- Non-unital non-associative ring structure on `ToLeftPreLieAlgebra K A leftBracket` with
`x * y := ⟨leftBracket ![x.val] y.val⟩`. -/
instance instNonUnitalNonAssocRing :
    NonUnitalNonAssocRing (ToLeftPreLieAlgebra K A leftBracket) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul k a := ⟨k • a.val⟩
  zsmul k a := ⟨k • a.val⟩
  mul a b := ⟨leftBracket ![a.val] b.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_smul ℕ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul ℤ _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  add_comm _ _ := ext (add_comm _ _)
  left_distrib a b c := ext (map_add (leftBracket ![a.val]) b.val c.val)
  right_distrib a b c := ext <| by
    have h := leftBracket.map_update_add ![a.val] 0 a.val b.val
    have h1 : Function.update ![a.val] 0 (a.val + b.val) = ![a.val + b.val] := by
      ext i; fin_cases i; rfl
    have h2 : Function.update ![a.val] 0 a.val = ![a.val] := by ext i; fin_cases i; rfl
    have h3 : Function.update ![a.val] 0 b.val = ![b.val] := by ext i; fin_cases i; rfl
    rw [h1, h2, h3] at h
    exact congrArg (fun f : Module.End K A ↦ f c.val) h
  zero_mul b := ext <| by
    have h := leftBracket.map_update_zero ![0] 0
    have h1 : Function.update ![0] 0 (0 : A) = ![0] := by ext i; fin_cases i; rfl
    rw [h1] at h
    exact congrArg (fun f : Module.End K A ↦ f b.val) h
  mul_zero a := ext (map_zero (leftBracket ![a.val]))

/-- `K`-module structure on `ToLeftPreLieAlgebra K A leftBracket`. -/
instance instModule : Module K (ToLeftPreLieAlgebra K A leftBracket) :=
  { smul c a := ⟨c • a.val⟩
    one_smul _ := ext (one_smul K _)
    mul_smul _ _ _ := ext (mul_smul _ _ _)
    smul_zero _ := ext (smul_zero _)
    smul_add _ _ _ := ext (smul_add _ _ _)
    add_smul _ _ _ := ext (add_smul _ _ _)
    zero_smul _ := ext (zero_smul K _) }

@[simp] theorem val_zero : (0 : ToLeftPreLieAlgebra K A leftBracket).val = 0 := by rfl
@[simp] theorem val_add (a b : ToLeftPreLieAlgebra K A leftBracket) :
    (a + b).val = a.val + b.val := by rfl
@[simp] theorem val_neg (a : ToLeftPreLieAlgebra K A leftBracket) : (-a).val = -a.val := by rfl
@[simp] theorem val_sub (a b : ToLeftPreLieAlgebra K A leftBracket) :
    (a - b).val = a.val - b.val := by rfl
@[simp] theorem val_smul (c : K) (a : ToLeftPreLieAlgebra K A leftBracket) :
    (c • a).val = c • a.val := by rfl
@[simp, grind =] theorem val_mul (a b : ToLeftPreLieAlgebra K A leftBracket) :
    (a * b).val = leftBracket ![a.val] b.val := by rfl

variable (K A leftBracket) in
/-- Canonical `K`-linear equivalence identifying `A` with `ToLeftPreLieAlgebra K A leftBracket`. -/
def linearEquiv : A ≃ₗ[K] ToLeftPreLieAlgebra K A leftBracket :=
  { toFun := ofPreLie, invFun := val, left_inv _ := rfl, right_inv _ := rfl,
    map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- Left-multiplication scalar compatibility for `ToLeftPreLieAlgebra K A leftBracket`. -/
instance instIsScalarTower :
    IsScalarTower K (ToLeftPreLieAlgebra K A leftBracket) (ToLeftPreLieAlgebra K A leftBracket) :=
  ⟨fun c a b ↦ ext <| by
    have h := leftBracket.map_update_smul ![a.val] 0 c a.val
    have h1 : Function.update ![a.val] 0 (c • a.val) = ![c • a.val] := by
      ext i; fin_cases i; rfl
    have h2 : Function.update ![a.val] 0 a.val = ![a.val] := by ext i; fin_cases i; rfl
    rw [h1, h2] at h
    exact congrArg (fun f : Module.End K A ↦ f b.val) h⟩

/-- Right-multiplication scalar compatibility for `ToLeftPreLieAlgebra K A leftBracket`. -/
instance instSMulCommClass :
    SMulCommClass K (ToLeftPreLieAlgebra K A leftBracket) (ToLeftPreLieAlgebra K A leftBracket) :=
  ⟨fun c a b ↦ ext (map_smul (leftBracket ![a.val]) c b.val).symm⟩

variable (K A leftBracket) in
/-- `LeftPreLieRing` instance on `ToLeftPreLieAlgebra K A leftBracket` when
`IsFilippovPreLie K 2 leftBracket` holds. -/
instance instLeftPreLieRing [hpre : Fact (IsFilippovPreLie K 2 leftBracket)] :
    LeftPreLieRing (ToLeftPreLieAlgebra K A leftBracket) where
  assoc_symm' x y z := ext <| by
    simp only [associator_apply, val_sub, val_mul]
    exact (isFilippovPreLie_two_iff leftBracket).mp hpre.out x.val y.val z.val

variable (K A leftBracket) in
/-- `LeftPreLieAlgebra K` instance on `ToLeftPreLieAlgebra K A leftBracket` when
`IsFilippovPreLie K 2 leftBracket` holds. -/
instance instLeftPreLieAlgebra [Fact (IsFilippovPreLie K 2 leftBracket)] :
    LeftPreLieAlgebra K (ToLeftPreLieAlgebra K A leftBracket) where

end Structure
end ToLeftPreLieAlgebra

end LeftPreLieBridge

/-- At binary arity `n = 2`, an `NSFilippovAlgebra K 2 A` recovers the binary NS-Lie algebra
axioms with `x ▹ y := leftBracket K 2 ![x] y`, `[x, y] := skewBracket K ![x, y]`, and
`⟦x, y⟧ = x ▹ y - y ▹ x + [x, y]`. -/
theorem nsFilippovAlgebra_two_axioms {K : Type*} {A : Type*} [CommRing K] [AddCommGroup A]
    [Module K A] [NSFilippovAlgebra K 2 A] (x y z : A) :
    let act (a b : A) : A := NSFilippovAlgebra.leftBracket K 2 ![a] b
    let br (a b : A) : A := NSFilippovAlgebra.skewBracket K ![a, b]
    let sub (a b : A) : A := subAdjacentBracket K ![a, b]
    sub x y = act x y - act y x + br x y ∧
      act x (act y z) - act y (act x z) = act (sub x y) z ∧
      br x (sub y z) = br (sub x y) z + br y (sub x z) - act x (br y z) -
        act z (br x y) + act y (br x z) := by
  intro act br sub
  have hsnoc2 (a b : A) : Fin.snoc ![a] b = ![a, b] := by ext i; fin_cases i <;> rfl
  have hrem0 (a b : A) : (0 : Fin 2).removeNth ![a, b] = ![b] := by ext i; fin_cases i; rfl
  have hrem1 (a b : A) : (1 : Fin 2).removeNth ![a, b] = ![a] := by ext i; fin_cases i; rfl
  have hsub : sub x y = act x y - act y x + br x y := by
    simp only [sub, act, br, subAdjacentBracket_apply, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, FilippovAlgebra.removeNth_succ, hrem0, hrem1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num; abel
  have h1 : act x (act y z) - act y (act x z) = act (sub x y) z := by
    have hns1 := NSFilippovAlgebra.ns_one_succ K (m := 1) ![x] ![y] z
    rw [Fin.sum_univ_one] at hns1; simp only [Matrix.cons_val_zero, hsnoc2] at hns1
    have hupd : Function.update ![y] 0 (subAdjacentBracket K ![x, y]) = ![sub x y] := by
      ext i; fin_cases i; simp [sub]
    rw [hupd] at hns1; exact sub_eq_of_eq_add' hns1
  have h3 : br x (sub y z) = br (sub x y) z + br y (sub x z) - act x (br y z) -
      act z (br x y) + act y (br x z) := by
    have hns3 := NSFilippovAlgebra.skewBracket_nsSnoc_subAdjacent K (n := 2) (by decide)
      ![x] ![y, z]
    simp only [nsSnoc_succ, FilippovAlgebra.snocRemoveNth_succ, FilippovAlgebra.removeNth_succ,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hrem0, hrem1, hsnoc2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hns3
    have hswap : NSFilippovAlgebra.skewBracket K ![z, sub x y] = -br (sub x y) z := by
      have hs := (NSFilippovAlgebra.skewBracket K).map_swap ![sub x y, z]
        (show (0 : Fin 2) ≠ 1 by decide)
      have hcomp : ![sub x y, z] ∘ Equiv.swap (0 : Fin 2) 1 = ![z, sub x y] := by
        ext i; fin_cases i <;> simp
      rwa [hcomp] at hs
    change br x (sub y z) =
      ((-1 : K) ^ (2 - 1 - 0) • NSFilippovAlgebra.skewBracket K ![z, sub x y] +
        (-1 : K) ^ (2 - 1 - 1) • br y (sub x z)) - act x (br y z) +
      ((-1 : K) ^ (2 - 1 - 0) • act z (br x y) + (-1 : K) ^ (2 - 1 - 1) • act y (br x z)) at hns3
    rw [hswap] at hns3; norm_num at hns3; rw [hns3]; abel
  exact ⟨hsub, h1, h3⟩

/-! ### 3. Sub-Adjacent Filippov Algebra and Left Representation -/

private theorem nsSubAdjacent_snoc_filippov_iff {K : Type*} {m : ℕ} {A : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] (Lbr : A [⋀^Fin m]→ₗ[K] Module.End K A)
    (Bbr : A [⋀^Fin (m + 1)]→ₗ[K] A)
    (h1 : ∀ (x y : Fin m → A) (z : A), Lbr x (Lbr y z) = Lbr y (Lbr x z) + ∑ j : Fin m,
      Lbr (Function.update y j (nsSubAdjacentBracket (n := m + 1) Lbr Bbr (Fin.snoc x (y j)))) z)
    (h2 : ∀ (u : Fin m → A) (k : Fin m) (y : Fin (m + 1) → A) (z : A),
      Lbr (Function.update u k (nsSubAdjacentBracket (n := m + 1) Lbr Bbr y)) z =
        ∑ j : Fin (m + 1), (-1 : K) ^ (m - j.val) •
          Lbr (j.removeNth y) (Lbr (Function.update u k (y j)) z))
    (x : Fin m → A) (y : Fin (m + 1) → A) :
    let Cbr := nsSubAdjacentBracket (n := m + 1) Lbr Bbr
    (Cbr (Fin.snoc x (Cbr y)) =
      ∑ i : Fin (m + 1), Cbr (Function.update y i (Cbr (Fin.snoc x (y i))))) ↔
    (Lbr x (Bbr y) + Bbr (Fin.snoc x (Cbr y)) =
      (∑ j : Fin (m + 1), (-1 : K) ^ (m - j.val) • Lbr (j.removeNth y) (Bbr (Fin.snoc x (y j)))) +
      ∑ i : Fin (m + 1), Bbr (Function.update y i (Cbr (Fin.snoc x (y i))))) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · intro Cbr; dsimp only [Cbr]
    obtain ⟨y0, rfl⟩ : ∃ y0 : A, y = ![y0] := ⟨y 0, by ext i; fin_cases i; rfl⟩
    have hL0 (u : Fin 0 → A) : Lbr u = Lbr x := congrArg Lbr (funext fun i ↦ i.elim0)
    have hsnoc0 (w : A) : Fin.snoc (α := fun _ ↦ A) x w = ![w] := by ext i; fin_cases i; rfl
    have hupd (w : A) : Function.update ![y0] 0 w = ![w] := by ext i; fin_cases i; rfl
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.sub_self, pow_zero, one_smul, Matrix.cons_val_zero,
      hsnoc0, hupd, hL0]
  · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    intro Cbr
    have hC_snoc (w : A) : Cbr (Fin.snoc x w) =
        (∑ r : Fin (q + 1), (-1 : K) ^ (q + 1 - r.val) • Lbr (Fin.snoc (r.removeNth x) w) (x r)) +
        Lbr x w + Bbr (Fin.snoc x w) := by
      dsimp only [Cbr]; rw [nsSubAdjacentBracket_apply, Fin.sum_univ_castSucc]
      simp only [FilippovAlgebra.removeNth_succ, Fin.val_castSucc, Fin.snoc_castSucc,
        Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul, Fin.removeNth_last,
        Fin.snoc_last, Fin.init_snoc, castSucc_removeNth_snoc]
    have hlhs : Cbr (Fin.snoc x (Cbr y)) =
        (∑ r : Fin (q + 1), (-1 : K) ^ (q + 1 - r.val) • Lbr (Fin.snoc (r.removeNth x) (Cbr y))
          (x r)) + (∑ j : Fin (q + 1 + 1), (-1 : K) ^ (q + 1 - j.val) •
          Lbr x (Lbr (j.removeNth y) (y j))) + Lbr x (Bbr y) + Bbr (Fin.snoc x (Cbr y)) := by
      rw [hC_snoc (Cbr y)]
      have hLx : Lbr x (Cbr y) = (∑ j : Fin (q + 1 + 1), (-1 : K) ^ (q + 1 - j.val) •
          Lbr x (Lbr (j.removeNth y) (y j))) + Lbr x (Bbr y) := by
        dsimp only [Cbr]; rw [nsSubAdjacentBracket_apply, map_add, map_sum]
        simp_rw [map_smul, FilippovAlgebra.removeNth_succ, Nat.add_sub_cancel]
      rw [hLx]; abel
    have hrhs : ∑ i : Fin (q + 1 + 1), Cbr (Function.update y i (Cbr (Fin.snoc x (y i)))) =
        (∑ r : Fin (q + 1), (-1 : K) ^ (q + 1 - r.val) • ∑ j : Fin (q + 1 + 1),
          (-1 : K) ^ (q + 1 - j.val) • Lbr (j.removeNth y)
            (Lbr (Fin.snoc (r.removeNth x) (y j)) (x r))) +
        (∑ j : Fin (q + 1 + 1), (-1 : K) ^ (q + 1 - j.val) • (Lbr (j.removeNth y) (Lbr x (y j)) +
          ∑ t : Fin (q + 1), Lbr (Function.update (j.removeNth y) t
            (Cbr (Fin.snoc x ((j.removeNth y) t)))) (y j))) +
        (∑ j : Fin (q + 1 + 1), (-1 : K) ^ (q + 1 - j.val) •
          Lbr (j.removeNth y) (Bbr (Fin.snoc x (y j)))) +
        ∑ i : Fin (q + 1 + 1), Bbr (Function.update y i (Cbr (Fin.snoc x (y i)))) := by
      have hsplit : ∑ i : Fin (q + 1 + 1), Cbr (Function.update y i (Cbr (Fin.snoc x (y i)))) =
          (∑ i : Fin (q + 1 + 1), ∑ j : Fin (q + 1 + 1), (-1 : K) ^ (q + 1 - j.val) •
            Lbr (j.removeNth (Function.update y i (Cbr (Fin.snoc x (y i)))))
              (Function.update y i (Cbr (Fin.snoc x (y i))) j)) +
          ∑ i : Fin (q + 1 + 1), Bbr (Function.update y i (Cbr (Fin.snoc x (y i)))) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Cbr]; rw [nsSubAdjacentBracket_apply]
        simp_rw [FilippovAlgebra.removeNth_succ, Nat.add_sub_cancel]
      rw [hsplit, Finset.sum_comm]
      have hinner (j : Fin (q + 1 + 1)) :
          (∑ i : Fin (q + 1 + 1), (-1 : K) ^ (q + 1 - j.val) •
            Lbr (j.removeNth (Function.update y i (Cbr (Fin.snoc x (y i)))))
              (Function.update y i (Cbr (Fin.snoc x (y i))) j)) =
          ((-1 : K) ^ (q + 1 - j.val) • ∑ r : Fin (q + 1), (-1 : K) ^ (q + 1 - r.val) •
            Lbr (j.removeNth y) (Lbr (Fin.snoc (r.removeNth x) (y j)) (x r))) +
          ((-1 : K) ^ (q + 1 - j.val) • (Lbr (j.removeNth y) (Lbr x (y j)) +
            ∑ t : Fin (q + 1), Lbr (Function.update (j.removeNth y) t
              (Cbr (Fin.snoc x ((j.removeNth y) t)))) (y j))) +
          ((-1 : K) ^ (q + 1 - j.val) • Lbr (j.removeNth y) (Bbr (Fin.snoc x (y j)))) := by
        rw [← Finset.smul_sum, Fin.sum_univ_succAbove _ j]
        have hrem_self : j.removeNth (Function.update y j (Cbr (Fin.snoc x (y j)))) =
            j.removeNth y := by ext t; simp [Fin.removeNth, Fin.succAbove_ne]
        have hoff : (∑ t : Fin (q + 1), Lbr (j.removeNth (Function.update y (j.succAbove t)
              (Cbr (Fin.snoc x (y (j.succAbove t))))))
            (Function.update y (j.succAbove t) (Cbr (Fin.snoc x (y (j.succAbove t)))) j)) =
            ∑ t : Fin (q + 1), Lbr (Function.update (j.removeNth y) t
              (Cbr (Fin.snoc x ((j.removeNth y) t)))) (y j) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Function.update_of_ne (Fin.succAbove_ne j t).symm, removeNth_update_succAbove]; rfl
        rw [hrem_self, Function.update_self, hoff, hC_snoc (y j), map_add, map_add, map_sum]
        simp_rw [map_smul, smul_add]; abel
      simp_rw [hinner, Finset.sum_add_distrib]
      have hswap_sum : (∑ j : Fin (q + 1 + 1), (-1 : K) ^ (q + 1 - j.val) • ∑ r : Fin (q + 1),
            (-1 : K) ^ (q + 1 - r.val) • Lbr (j.removeNth y)
              (Lbr (Fin.snoc (r.removeNth x) (y j)) (x r))) =
          ∑ r : Fin (q + 1), (-1 : K) ^ (q + 1 - r.val) • ∑ j : Fin (q + 1 + 1),
            (-1 : K) ^ (q + 1 - j.val) • Lbr (j.removeNth y)
              (Lbr (Fin.snoc (r.removeNth x) (y j)) (x r)) := by
        simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
      rw [hswap_sum]
    have h1_sum : (∑ j : Fin (q + 1 + 1), (-1 : K) ^ (q + 1 - j.val) •
          Lbr x (Lbr (j.removeNth y) (y j))) =
        ∑ j : Fin (q + 1 + 1), (-1 : K) ^ (q + 1 - j.val) • (Lbr (j.removeNth y) (Lbr x (y j)) +
          ∑ t : Fin (q + 1), Lbr (Function.update (j.removeNth y) t
            (Cbr (Fin.snoc x ((j.removeNth y) t)))) (y j)) :=
      Finset.sum_congr rfl fun j _ ↦ congrArg _ (h1 x (j.removeNth y) (y j))
    have h2_sum : (∑ r : Fin (q + 1), (-1 : K) ^ (q + 1 - r.val) •
          Lbr (Fin.snoc (r.removeNth x) (Cbr y)) (x r)) =
        ∑ r : Fin (q + 1), (-1 : K) ^ (q + 1 - r.val) • ∑ j : Fin (q + 1 + 1),
          (-1 : K) ^ (q + 1 - j.val) • Lbr (j.removeNth y)
            (Lbr (Fin.snoc (r.removeNth x) (y j)) (x r)) :=
      Finset.sum_congr rfl fun r _ ↦ congrArg _ <| by
        simpa only [Fin.update_snoc_last] using
          h2 (Fin.snoc (r.removeNth x) 0) (Fin.last q) y (x r)
    rw [hlhs, hrhs, h1_sum, h2_sum]
    set S := (∑ r : Fin (q + 1), (-1 : K) ^ (q + 1 - r.val) • ∑ j : Fin (q + 1 + 1),
        (-1 : K) ^ (q + 1 - j.val) • Lbr (j.removeNth y)
          (Lbr (Fin.snoc (r.removeNth x) (y j)) (x r))) +
      ∑ j : Fin (q + 1 + 1), (-1 : K) ^ (q + 1 - j.val) • (Lbr (j.removeNth y) (Lbr x (y j)) +
        ∑ t : Fin (q + 1), Lbr (Function.update (j.removeNth y) t
          (Cbr (Fin.snoc x ((j.removeNth y) t)))) (y j))
    exact ⟨fun h ↦ add_left_cancel (by simpa only [add_assoc] using h),
      fun h ↦ by simpa only [add_assoc] using congrArg (S + ·) h⟩

/-- The sub-adjacent `n`-ary bracket `subAdjacentBracket K` of any `NSFilippovAlgebra K n A`
satisfies the fundamental `n`-ary Filippov identity in every slot `k : Fin n`. -/
theorem subAdjacentBracket_filippov {K : Type*} {n : ℕ} {A : Type*} [CommRing K] [AddCommGroup A]
    [Module K A] [NSFilippovAlgebra K n A] (x y : Fin n → A) (k : Fin n) :
    subAdjacentBracket K (Function.update x k (subAdjacentBracket K y)) =
      ∑ i : Fin n, subAdjacentBracket K
        (Function.update y i (subAdjacentBracket K (Function.update x k (y i)))) := by
  rcases n with _ | m; · exact k.elim0
  have h2' (u : Fin m → A) (r : Fin m) (w : Fin (m + 1) → A) (z : A) :
      NSFilippovAlgebra.leftBracket K (m + 1) (Function.update u r (nsSubAdjacentBracket
        (NSFilippovAlgebra.leftBracket K (m + 1)) (NSFilippovAlgebra.skewBracket K) w)) z =
        ∑ j : Fin (m + 1), (-1 : K) ^ (m - j.val) • NSFilippovAlgebra.leftBracket K (m + 1)
          (j.removeNth w)
          (NSFilippovAlgebra.leftBracket K (m + 1) (Function.update u r (w j)) z) :=
    NSFilippovAlgebra.ns_two (K := K) (n := m + 1) u r w z
  have hsnoc : subAdjacentBracket K (Fin.snoc (k.removeNth x) (subAdjacentBracket K y)) =
      ∑ i : Fin (m + 1), subAdjacentBracket K
        (Function.update y i (subAdjacentBracket K (Fin.snoc (k.removeNth x) (y i)))) := by
    refine (nsSubAdjacent_snoc_filippov_iff (NSFilippovAlgebra.leftBracket K (m + 1) (A := A))
      (NSFilippovAlgebra.skewBracket K (n := m + 1) (A := A))
      (NSFilippovAlgebra.ns_one_succ K (m := m) (A := A)) h2' (k.removeNth x) y).mpr ?_
    have h3 := NSFilippovAlgebra.ns_three_succ K (m := m) (k.removeNth x) y
    have hsnoc_skew : (∑ j : Fin (m + 1), (-1 : K) ^ (m - j.val) • NSFilippovAlgebra.skewBracket K
          (Fin.snoc (j.removeNth y) (subAdjacentBracket K (Fin.snoc (k.removeNth x) (y j))))) =
        ∑ j : Fin (m + 1), NSFilippovAlgebra.skewBracket K
          (Function.update y j (subAdjacentBracket K (Fin.snoc (k.removeNth x) (y j)))) :=
      Finset.sum_congr rfl fun j _ ↦
        (NSFilippovAlgebra.skewBracket K).smul_map_snoc_removeNth j y _
    rw [hsnoc_skew] at h3; simp only [subAdjacentBracket_def] at h3
    rw [h3]; exact (fun a b c : A ↦ by abel : ∀ a b c : A, a + (b - a + c) = c + b) _ _ _
  rw [← (subAdjacentBracket K).smul_map_snoc_removeNth k x (subAdjacentBracket K y), hsnoc,
    Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (subAdjacentBracket K).map_update_smul,
    (subAdjacentBracket K).smul_map_snoc_removeNth k x (y i)]

/-- Type wrapper equipping an `NSFilippovAlgebra K n A` with its sub-adjacent `n`-ary Filippov
algebra structure (`A^c`). -/
structure SubAdjacentFilippov (K : Type*) (n : ℕ) (A : Type*)
    [CommRing K] [AddCommGroup A] [Module K A] [NSFilippovAlgebra K n A] where
  /-- Wrap an element of `A` in `SubAdjacentFilippov K n A`. -/
  ofNS ::
  /-- Underlying element of `A`. -/
  val : A

namespace SubAdjacentFilippov
section Structure
variable {K : Type*} {n : ℕ} {A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [NSFilippovAlgebra K n A]

@[ext] theorem ext {a b : SubAdjacentFilippov K n A} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h

/-- Additive commutative group structure on `SubAdjacentFilippov K n A`. -/
instance : AddCommGroup (SubAdjacentFilippov K n A) :=
  { add a b := ⟨a.val + b.val⟩, zero := ⟨0⟩, neg a := ⟨-a.val⟩, sub a b := ⟨a.val - b.val⟩,
    nsmul k a := ⟨k • a.val⟩, zsmul k a := ⟨k • a.val⟩, add_assoc _ _ _ := ext (add_assoc _ _ _),
    zero_add _ := ext (zero_add _), add_zero _ := ext (add_zero _),
    nsmul_zero _ := ext (zero_smul ℕ _), nsmul_succ _ _ := ext (succ_nsmul _ _),
    zsmul_zero' _ := ext (zero_smul ℤ _), zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel _ := ext (neg_add_cancel _), sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _),
    add_comm _ _ := ext (add_comm _ _) }

/-- `K`-module structure on `SubAdjacentFilippov K n A`. -/
instance : Module K (SubAdjacentFilippov K n A) :=
  { smul c a := ⟨c • a.val⟩, one_smul _ := ext (one_smul K _),
    mul_smul _ _ _ := ext (mul_smul _ _ _), smul_zero _ := ext (smul_zero _),
    smul_add _ _ _ := ext (smul_add _ _ _), add_smul _ _ _ := ext (add_smul _ _ _),
    zero_smul _ := ext (zero_smul K _) }

@[simp] theorem val_zero : (0 : SubAdjacentFilippov K n A).val = 0 := by rfl
@[simp] theorem val_add (a b : SubAdjacentFilippov K n A) : (a + b).val = a.val + b.val := by rfl
@[simp] theorem val_neg (a : SubAdjacentFilippov K n A) : (-a).val = -a.val := by rfl
@[simp] theorem val_sub (a b : SubAdjacentFilippov K n A) : (a - b).val = a.val - b.val := by rfl
@[simp] theorem val_smul (c : K) (a : SubAdjacentFilippov K n A) :
    (c • a).val = c • a.val := by rfl

variable (K n A) in
/-- Canonical `K`-linear equivalence identifying `A` with `SubAdjacentFilippov K n A`. -/
def linearEquiv : A ≃ₗ[K] SubAdjacentFilippov K n A :=
  { toFun := ofNS, invFun := val, left_inv _ := rfl, right_inv _ := rfl,
    map_add' _ _ := rfl, map_smul' _ _ := rfl }

@[simp] theorem linearEquiv_apply (x : A) : linearEquiv K n A x = ⟨x⟩ := by rfl
@[simp] theorem linearEquiv_symm_apply (x : SubAdjacentFilippov K n A) :
    (linearEquiv K n A).symm x = x.val := by rfl

/-- Canonical `FilippovAlgebra` instance on `SubAdjacentFilippov K n A` given by
`subAdjacentBracket K`. -/
instance instFilippovAlgebra : FilippovAlgebra K n (SubAdjacentFilippov K n A) :=
  let _ : FilippovAlgebra K n A :=
    { bracket := subAdjacentBracket K, filippov_top := subAdjacentBracket_filippov }
  FilippovAlgebra.ofLinearEquiv (linearEquiv K n A)

@[simp, grind =] theorem val_bracket (x : Fin n → SubAdjacentFilippov K n A) :
    (FilippovAlgebra.bracket K x).val = subAdjacentBracket K (val ∘ x) := by rfl
@[simp, grind =] theorem bracket_ofNS (x : Fin n → A) :
    FilippovAlgebra.bracket K (ofNS (K := K) (n := n) ∘ x) = ⟨subAdjacentBracket K x⟩ := by rfl
end Structure
end SubAdjacentFilippov

private theorem nsLeftRep_comm_succ (K : Type*) {m : ℕ} (A : Type*) [CommRing K] [AddCommGroup A]
    [Module K A] [NSFilippovAlgebra K (m + 1) A]
    (x y : Fin m → SubAdjacentFilippov K (m + 1) A) :
    let ρ := (NSFilippovAlgebra.leftBracket K (m + 1)).compLinearMap
      (SubAdjacentFilippov.linearEquiv K (m + 1) A).symm.toLinearMap
    ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x = ∑ i : Fin m,
      ρ (Function.update y i
        (FilippovAlgebra.adAlternating K (m + 1) (SubAdjacentFilippov K (m + 1) A) x (y i))) := by
  intro ρ; ext z; dsimp only [ρ]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlternatingMap.compLinearMap_apply,
    LinearMap.sum_apply, LinearEquiv.coe_toLinearMap, SubAdjacentFilippov.linearEquiv_symm_apply]
  have h1 := NSFilippovAlgebra.ns_one_succ K (m := m) (SubAdjacentFilippov.val ∘ x)
    (SubAdjacentFilippov.val ∘ y) z
  rw [sub_eq_iff_eq_add']; refine Eq.trans h1 ?_; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply congrArg (NSFilippovAlgebra.leftBracket K (m + 1) · z); ext k
  rcases eq_or_ne k i with rfl | hki
  · rw [Function.update_self, Function.update_self, FilippovAlgebra.adAlternating_apply,
      SubAdjacentFilippov.val_bracket]
    congr 1; ext j; exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
  · simp [hki]

/-- Left multiplication `L(x₁, …, x_{n-1})(z) = {x₁, …, x_{n-1}, z}` defines a Kasymov
representation of the sub-adjacent Filippov algebra `SubAdjacentFilippov K n A` on `A`. -/
def nsLeftRepresentation (K : Type*) (n : ℕ) (A : Type*) [CommRing K] [AddCommGroup A]
    [Module K A] [NSFilippovAlgebra K n A] :
    FilippovRepresentation K n (SubAdjacentFilippov K n A) A where
  toAlternatingMap := (NSFilippovAlgebra.leftBracket K n).compLinearMap
    (SubAdjacentFilippov.linearEquiv K n A).symm.toLinearMap
  commutator_eq' x y := by
    rcases n with _ | m
    · ext z
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlternatingMap.compLinearMap_apply,
        LinearMap.sum_apply, LinearEquiv.coe_toLinearMap,
        SubAdjacentFilippov.linearEquiv_symm_apply]
      have hxy : (fun i : Fin 0 ↦ (x i).val) = fun i ↦ (y i).val := funext fun i ↦ i.elim0
      rw [hxy, sub_self]; simp
    · exact nsLeftRep_comm_succ K (m := m) A x y
  map_update_bracket' x k y := by
    ext z
    simp only [AlternatingMap.compLinearMap_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      SubAdjacentFilippov.linearEquiv_symm_apply]
    have h2 := NSFilippovAlgebra.leftBracket_update_subAdjacent K
      (SubAdjacentFilippov.val ∘ x) k (SubAdjacentFilippov.val ∘ y) z
    have hupd0 : (fun i ↦ (Function.update x k (FilippovAlgebra.bracket K y) i).val) =
        Function.update (SubAdjacentFilippov.val ∘ x) k
          (subAdjacentBracket K (SubAdjacentFilippov.val ∘ y)) := by
      ext i; rcases eq_or_ne i k with rfl | hik <;> simp [*]
    rw [hupd0, h2]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hupd1 : (fun i ↦ (Function.update x k (y j) i).val) =
        Function.update (SubAdjacentFilippov.val ∘ x) k ((SubAdjacentFilippov.val ∘ y) j) := by
      ext i; rcases eq_or_ne i k with rfl | hik <;> simp [*]
    rw [show (fun i ↦ (FilippovAlgebra.removeNth j y i).val) =
      FilippovAlgebra.removeNth j (SubAdjacentFilippov.val ∘ y) from
      (removeNth_comp j SubAdjacentFilippov.val y).symm, hupd1]

@[simp, grind =] theorem nsLeftRepresentation_apply (K : Type*) {n : ℕ} {A : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [NSFilippovAlgebra K n A]
    (x : Fin (n - 1) → SubAdjacentFilippov K n A) (z : A) :
    (nsLeftRepresentation K n A).toAlternatingMap x z =
      NSFilippovAlgebra.leftBracket K n (SubAdjacentFilippov.val ∘ x) z := by rfl

/-! ### 4. Adjoint-Pullback Builder and Reynolds NS-$n$-Lie Algebras -/

section AdjointPullbackBuilder
variable {K : Type*} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]

private theorem adjointComp_ns_one_succ {m : ℕ} [FilippovAlgebra K (m + 1) L] (T : L →ₗ[K] L)
    (C : L [⋀^Fin (m + 1)]→ₗ[K] L)
    (hintertwine : ∀ y : Fin (m + 1) → L, FilippovAlgebra.bracket K (T ∘ y) = T (C y))
    (x y : Fin m → L) (z : L) :
    let Lbr : L [⋀^Fin m]→ₗ[K] Module.End K L :=
      (FilippovAlgebra.adAlternating K (m + 1) L).compLinearMap T
    Lbr x (Lbr y z) = Lbr y (Lbr x z) +
      ∑ j : Fin m, Lbr (Function.update y j (C (Fin.snoc x (y j)))) z := by
  intro Lbr
  have hLbr (a : Fin m → L) (w : L) :
      Lbr a w = FilippovAlgebra.bracket K (Fin.snoc (T ∘ a) w) := by
    dsimp only [Lbr]; rw [AlternatingMap.compLinearMap_apply]
    exact FilippovAlgebra.adAlternating_apply K (m := m) L (T ∘ a) w
  simp_rw [hLbr]
  have hfil := FilippovAlgebra.bracket_snoc_bracket K (m := m) (T ∘ x) (Fin.snoc (T ∘ y) z)
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.update_snoc_last] at hfil
  rw [hfil, add_comm]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.snoc_castSucc, update_snoc_castSucc, comp_update, ← hintertwine (Fin.snoc x (y j))]
  have hc : Fin.snoc (⇑T ∘ x) ((⇑T ∘ y) j) = ⇑T ∘ Fin.snoc x (y j) := by
    ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  rw [hc]

private theorem adjointComp_ns_one {n : ℕ} [FilippovAlgebra K n L] (T : L →ₗ[K] L)
    (C : L [⋀^Fin n]→ₗ[K] L)
    (hintertwine : ∀ y : Fin n → L, FilippovAlgebra.bracket K (T ∘ y) = T (C y))
    (hn : 1 ≤ n) (x y : Fin (n - 1) → L) (z : L) :
    let Lbr := (FilippovAlgebra.adAlternating K n L).compLinearMap T
    Lbr x (Lbr y z) = Lbr y (Lbr x z) +
      ∑ j : Fin (n - 1), Lbr (Function.update y j (C (nsSnoc hn x (y j)))) z := by
  rcases n with _ | m; · omega
  exact adjointComp_ns_one_succ (m := m) T C hintertwine x y z

private theorem adjointComp_ns_two_succ {m : ℕ} [FilippovAlgebra K (m + 1) L] (T : L →ₗ[K] L)
    (C : L [⋀^Fin (m + 1)]→ₗ[K] L)
    (hintertwine : ∀ y : Fin (m + 1) → L, FilippovAlgebra.bracket K (T ∘ y) = T (C y))
    (u : Fin m → L) (k : Fin m) (y : Fin (m + 1) → L) (z : L) :
    let Lbr : L [⋀^Fin m]→ₗ[K] Module.End K L :=
      (FilippovAlgebra.adAlternating K (m + 1) L).compLinearMap T
    Lbr (Function.update u k (C y)) z = ∑ j : Fin (m + 1), (-1 : K) ^ (m - j.val) •
      Lbr (j.removeNth y) (Lbr (Function.update u k (y j)) z) := by
  intro Lbr
  have hLbr (a : Fin m → L) (w : L) :
      Lbr a w = FilippovAlgebra.bracket K (Fin.snoc (T ∘ a) w) := by
    dsimp only [Lbr]; rw [AlternatingMap.compLinearMap_apply]
    exact FilippovAlgebra.adAlternating_apply K (m := m) L (T ∘ a) w
  simp_rw [hLbr]
  rw [comp_update, ← hintertwine y, ← update_snoc_castSucc, FilippovAlgebra.filippov]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← FilippovAlgebra.smul_bracket_snoc_removeNth K j (⇑T ∘ y), comp_update,
    update_snoc_castSucc]; rfl

private theorem adjointComp_ns_two {n : ℕ} [FilippovAlgebra K n L] (T : L →ₗ[K] L)
    (C : L [⋀^Fin n]→ₗ[K] L)
    (hintertwine : ∀ y : Fin n → L, FilippovAlgebra.bracket K (T ∘ y) = T (C y))
    (u : Fin (n - 1) → L) (k : Fin (n - 1)) (y : Fin n → L) (z : L) :
    let Lbr := (FilippovAlgebra.adAlternating K n L).compLinearMap T
    Lbr (Function.update u k (C y)) z = ∑ j : Fin n, (-1 : K) ^ (n - 1 - j.val) •
      Lbr (FilippovAlgebra.removeNth j y) (Lbr (Function.update u k (y j)) z) := by
  rcases n with _ | m; · exact k.elim0
  exact adjointComp_ns_two_succ (m := m) T C hintertwine u k y z

/-- General builder constructing an `NSFilippovAlgebra K n L` from an endomorphism `T` whose
composition with `adAlternating` yields `leftBracket`, a skew bracket `B`, and a Filippov
sub-adjacent bracket `C` intertwined by `T`. -/
@[instance_reducible]
def nsFilippovAlgebraOfAdjointComp {n : ℕ} [FilippovAlgebra K n L] (T : L →ₗ[K] L)
    (B C : L [⋀^Fin n]→ₗ[K] L)
    (hsub : nsSubAdjacentBracket ((FilippovAlgebra.adAlternating K n L).compLinearMap T) B = C)
    (hintertwine : ∀ y : Fin n → L, FilippovAlgebra.bracket K (T ∘ y) = T (C y))
    (hfil : ∀ (x y : Fin n → L) (k : Fin n), C (Function.update x k (C y)) =
      ∑ i : Fin n, C (Function.update y i (C (Function.update x k (y i))))) :
    NSFilippovAlgebra K n L where
  leftBracket := (FilippovAlgebra.adAlternating K n L).compLinearMap T
  skewBracket := B
  ns_one hn x y z := by rw [hsub]; exact adjointComp_ns_one T C hintertwine hn x y z
  ns_two u k y z := by rw [hsub]; exact adjointComp_ns_two T C hintertwine u k y z
  ns_three hn x y := by
    rcases n with _ | m; · omega
    change Fin m → L at x
    let Lbr : L [⋀^Fin m]→ₗ[K] Module.End K L :=
      (FilippovAlgebra.adAlternating K (m + 1) L).compLinearMap T
    have hsub' : nsSubAdjacentBracket (n := m + 1) Lbr B = C := hsub
    have h1_s (a b : Fin m → L) (w : L) : Lbr a (Lbr b w) = Lbr b (Lbr a w) + ∑ j : Fin m,
        Lbr (Function.update b j
          (nsSubAdjacentBracket (n := m + 1) Lbr B (Fin.snoc a (b j)))) w := by
      rw [hsub']; exact adjointComp_ns_one_succ T C hintertwine a b w
    have h2_s (u : Fin m → L) (k : Fin m) (v : Fin (m + 1) → L) (w : L) :
        Lbr (Function.update u k (nsSubAdjacentBracket (n := m + 1) Lbr B v)) w =
          ∑ j : Fin (m + 1), (-1 : K) ^ (m - j.val) •
            Lbr (j.removeNth v) (Lbr (Function.update u k (v j)) w) := by
      rw [hsub']; exact adjointComp_ns_two_succ T C hintertwine u k v w
    have hfil_s : nsSubAdjacentBracket (n := m + 1) Lbr B
          (Fin.snoc x (nsSubAdjacentBracket (n := m + 1) Lbr B y)) =
        ∑ i : Fin (m + 1), nsSubAdjacentBracket (n := m + 1) Lbr B
          (Function.update y i (nsSubAdjacentBracket (n := m + 1) Lbr B (Fin.snoc x (y i)))) := by
      rw [hsub']; simpa only [Fin.update_snoc_last] using hfil (Fin.snoc x 0) y (Fin.last m)
    have heq := (nsSubAdjacent_snoc_filippov_iff Lbr B h1_s h2_s x y).mp hfil_s
    rw [hsub'] at heq ⊢; dsimp only [Lbr] at heq
    have hsnoc_B : (∑ j : Fin (m + 1), (-1 : K) ^ (m - j.val) •
          B (Fin.snoc (j.removeNth y) (C (Fin.snoc x (y j))))) =
        ∑ j : Fin (m + 1), B (Function.update y j (C (Fin.snoc x (y j)))) :=
      Finset.sum_congr rfl fun j _ ↦ B.smul_map_snoc_removeNth j y _
    simp only [nsSnoc_succ, FilippovAlgebra.snocRemoveNth_succ, FilippovAlgebra.removeNth_succ,
      Nat.add_sub_cancel]
    rw [hsnoc_B, eq_sub_of_add_eq' heq]; abel

/-- Left bracket of `nsFilippovAlgebraOfAdjointComp`. -/
theorem nsFilippovAlgebraOfAdjointComp_leftBracket {n : ℕ} [FilippovAlgebra K n L]
    (T : L →ₗ[K] L) (B C : L [⋀^Fin n]→ₗ[K] L)
    (hsub : nsSubAdjacentBracket ((FilippovAlgebra.adAlternating K n L).compLinearMap T) B = C)
    (hintertwine : ∀ y : Fin n → L, FilippovAlgebra.bracket K (T ∘ y) = T (C y))
    (hfil : ∀ (x y : Fin n → L) (k : Fin n), C (Function.update x k (C y)) =
      ∑ i : Fin n, C (Function.update y i (C (Function.update x k (y i))))) :
    @NSFilippovAlgebra.leftBracket K n L _ _ _
        (nsFilippovAlgebraOfAdjointComp T B C hsub hintertwine hfil) =
      (FilippovAlgebra.adAlternating K n L).compLinearMap T := by rfl

/-- Skew bracket of `nsFilippovAlgebraOfAdjointComp`. -/
theorem nsFilippovAlgebraOfAdjointComp_skewBracket {n : ℕ} [FilippovAlgebra K n L]
    (T : L →ₗ[K] L) (B C : L [⋀^Fin n]→ₗ[K] L)
    (hsub : nsSubAdjacentBracket ((FilippovAlgebra.adAlternating K n L).compLinearMap T) B = C)
    (hintertwine : ∀ y : Fin n → L, FilippovAlgebra.bracket K (T ∘ y) = T (C y))
    (hfil : ∀ (x y : Fin n → L) (k : Fin n), C (Function.update x k (C y)) =
      ∑ i : Fin n, C (Function.update y i (C (Function.update x k (y i))))) :
    @NSFilippovAlgebra.skewBracket K n L _ _ _
        (nsFilippovAlgebraOfAdjointComp T B C hsub hintertwine hfil) = B := by rfl
end AdjointPullbackBuilder

section ReynoldsNS
variable (K : Type*) (n : ℕ) {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

/-- Left NS-$n$-Lie operation `{x₁, …, x_{n-1}, z} = [R x₁, …, R x_{n-1}, z]_g`. -/
def reynoldsNSLeftBracket (R : L →ₗ[K] L) : L [⋀^Fin (n - 1)]→ₗ[K] Module.End K L :=
  (FilippovAlgebra.adAlternating K n L).compLinearMap R

/-- Definitional unfolding of `reynoldsNSLeftBracket`. -/
theorem reynoldsNSLeftBracket_def (R : L →ₗ[K] L) :
    reynoldsNSLeftBracket K n R = (FilippovAlgebra.adAlternating K n L).compLinearMap R := by rfl

@[simp, grind =] theorem reynoldsNSLeftBracket_apply (R : L →ₗ[K] L) (x : Fin (n - 1) → L)
    (z : L) :
    reynoldsNSLeftBracket K n R x z = FilippovAlgebra.adAlternating K n L (R ∘ x) z := by rfl

variable {n} in
/-- Evaluation of `reynoldsNSLeftBracket` for positive arity `1 ≤ n`. -/
theorem reynoldsNSLeftBracket_apply_of_one_le (hn : 1 ≤ n) (R : L →ₗ[K] L)
    (x : Fin (n - 1) → L) (z : L) :
    reynoldsNSLeftBracket K n R x z = FilippovAlgebra.bracket K (nsSnoc hn (R ∘ x) z) := by
  rw [reynoldsNSLeftBracket_apply, FilippovAlgebra.adAlternating_apply_of_one_le K hn]; rfl

/-- Skew NS-$n$-Lie bracket `[x₁, …, xₙ] = -[R x₁, …, R xₙ]_g` associated to `R : L →ₗ[K] L`. -/
def reynoldsNSSkewBracket (R : L →ₗ[K] L) : L [⋀^Fin n]→ₗ[K] L :=
  -((FilippovAlgebra.bracket K).compLinearMap R)

/-- Definitional unfolding of `reynoldsNSSkewBracket`. -/
theorem reynoldsNSSkewBracket_def (R : L →ₗ[K] L) :
    reynoldsNSSkewBracket K n R = -((FilippovAlgebra.bracket K).compLinearMap R) := by rfl

@[simp, grind =] theorem reynoldsNSSkewBracket_apply (R : L →ₗ[K] L) (x : Fin n → L) :
    reynoldsNSSkewBracket K n R x = -FilippovAlgebra.bracket K (R ∘ x) := by rfl

/-- The sub-adjacent bracket of `(reynoldsNSLeftBracket K n R, reynoldsNSSkewBracket K n R)`
agrees with `reynoldsInducedBracket K R`. -/
theorem reynoldsNS_subAdjacentBracket (R : L →ₗ[K] L) :
    nsSubAdjacentBracket (reynoldsNSLeftBracket K n R) (reynoldsNSSkewBracket K n R) =
      reynoldsInducedBracket K R := by
  ext y
  rw [nsSubAdjacentBracket_apply, reynoldsInducedBracket_apply, reynoldsNSSkewBracket_apply,
    sub_eq_add_neg]; congr 1
  rcases n with _ | m; · simp
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [reynoldsNSLeftBracket_apply_of_one_le K (Nat.succ_pos m),
    snocRemoveNth_eq_nsSnoc_removeNth (Nat.succ_pos m), removeNth_comp]

variable {K n} in
/-- A Reynolds operator `R` on an `n`-ary Filippov algebra `L` induces an
`NSFilippovAlgebra K n L` structure. -/
@[instance_reducible]
def reynoldsNSFilippovAlgebra {R : L →ₗ[K] L} (hR : IsReynoldsOperator K n R) :
    NSFilippovAlgebra K n L :=
  nsFilippovAlgebraOfAdjointComp R (reynoldsNSSkewBracket K n R) (reynoldsInducedBracket K R)
    (reynoldsNS_subAdjacentBracket K n R) (bracket_comp_eq_map_reynoldsInducedBracket hR)
    (reynoldsInducedBracket_filippov hR)
end ReynoldsNS

/-- Type wrapper equipping an `n`-ary Filippov algebra `L` with the NS-$n$-Lie algebra structure
induced by a bundled `ReynoldsOperator K n L`. -/
structure ReynoldsNSFilippov {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L]
    [Module K L] [FilippovAlgebra K n L] (R : ReynoldsOperator K n L) where
  /-- Wrap an element of `L` in `ReynoldsNSFilippov R`. -/
  ofOrig ::
  /-- Underlying element of `L`. -/
  val : L

namespace ReynoldsNSFilippov
section Structure
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L] {R : ReynoldsOperator K n L}

@[ext] theorem ext {a b : ReynoldsNSFilippov R} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h

/-- Additive commutative group structure on `ReynoldsNSFilippov R`. -/
instance : AddCommGroup (ReynoldsNSFilippov R) :=
  { add a b := ⟨a.val + b.val⟩, zero := ⟨0⟩, neg a := ⟨-a.val⟩, sub a b := ⟨a.val - b.val⟩,
    nsmul k a := ⟨k • a.val⟩, zsmul k a := ⟨k • a.val⟩, add_assoc _ _ _ := ext (add_assoc _ _ _),
    zero_add _ := ext (zero_add _), add_zero _ := ext (add_zero _),
    nsmul_zero _ := ext (zero_smul ℕ _), nsmul_succ _ _ := ext (succ_nsmul _ _),
    zsmul_zero' _ := ext (zero_smul ℤ _), zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel _ := ext (neg_add_cancel _), sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _),
    add_comm _ _ := ext (add_comm _ _) }

/-- `K`-module structure on `ReynoldsNSFilippov R`. -/
instance : Module K (ReynoldsNSFilippov R) :=
  { smul c a := ⟨c • a.val⟩, one_smul _ := ext (one_smul K _),
    mul_smul _ _ _ := ext (mul_smul _ _ _), smul_zero _ := ext (smul_zero _),
    smul_add _ _ _ := ext (smul_add _ _ _), add_smul _ _ _ := ext (add_smul _ _ _),
    zero_smul _ := ext (zero_smul K _) }

@[simp] theorem val_zero : (0 : ReynoldsNSFilippov R).val = 0 := by rfl
@[simp] theorem val_add (a b : ReynoldsNSFilippov R) : (a + b).val = a.val + b.val := by rfl
@[simp] theorem val_neg (a : ReynoldsNSFilippov R) : (-a).val = -a.val := by rfl
@[simp] theorem val_sub (a b : ReynoldsNSFilippov R) : (a - b).val = a.val - b.val := by rfl
@[simp] theorem val_smul (c : K) (a : ReynoldsNSFilippov R) : (c • a).val = c • a.val := by rfl

variable (R) in
/-- Canonical `K`-linear equivalence identifying `L` with `ReynoldsNSFilippov R`. -/
def linearEquiv : L ≃ₗ[K] ReynoldsNSFilippov R :=
  { toFun := ofOrig, invFun := val, left_inv _ := rfl, right_inv _ := rfl,
    map_add' _ _ := rfl, map_smul' _ _ := rfl }

@[simp] theorem linearEquiv_apply (x : L) : linearEquiv R x = ⟨x⟩ := by rfl
@[simp] theorem linearEquiv_symm_apply (a : ReynoldsNSFilippov R) :
    (linearEquiv R).symm a = a.val := by rfl

/-- Canonical `NSFilippovAlgebra` instance on `ReynoldsNSFilippov R`. -/
instance instNSFilippovAlgebra : NSFilippovAlgebra K n (ReynoldsNSFilippov R) :=
  let _ : NSFilippovAlgebra K n L := reynoldsNSFilippovAlgebra R.isReynolds
  NSFilippovAlgebra.ofLinearEquiv (linearEquiv R)

@[simp, grind =] theorem val_leftBracket (x : Fin (n - 1) → ReynoldsNSFilippov R)
    (z : ReynoldsNSFilippov R) : (NSFilippovAlgebra.leftBracket K n x z).val =
      reynoldsNSLeftBracket K n R.toLinearMap (val ∘ x) z.val := by rfl

@[simp, grind =] theorem val_skewBracket (x : Fin n → ReynoldsNSFilippov R) :
    (NSFilippovAlgebra.skewBracket K x).val =
      reynoldsNSSkewBracket K n R.toLinearMap (val ∘ x) := by rfl
/-- The sub-adjacent bracket on `ReynoldsNSFilippov R` coincides with `reynoldsInducedBracket`. -/
@[grind =] theorem val_subAdjacentBracket (x : Fin n → ReynoldsNSFilippov R) :
    (subAdjacentBracket K x).val = reynoldsInducedBracket K R.toLinearMap (val ∘ x) := by
  change (linearEquiv R).symm (subAdjacentBracket K x) = _
  rw [subAdjacentBracket_apply, map_add, map_sum, ← reynoldsNS_subAdjacentBracket K n,
    nsSubAdjacentBracket_apply]; rfl
end Structure
end ReynoldsNSFilippov

/-! ### 5. Non-Degenerate Intended-Domain Witnesses -/

/-- On `ReynoldsNSFilippov det3ReynoldsOperator`, both `subAdjacentBracket` and `leftBracket` are
non-zero. -/
theorem det3ReynoldsNSFilippov_leftBracket_ne_zero :
    (∃ (x : Fin 2 → ReynoldsNSFilippov det3ReynoldsOperator)
        (z : ReynoldsNSFilippov det3ReynoldsOperator),
      NSFilippovAlgebra.leftBracket ℝ 3 x z ≠ 0) ∧
    (∃ y : Fin 3 → ReynoldsNSFilippov det3ReynoldsOperator, subAdjacentBracket ℝ y ≠ 0) := by
  obtain ⟨u, hu⟩ := det3ReynoldsInduced_exists_bracket_ne_zero
  let y : Fin 3 → ReynoldsNSFilippov det3ReynoldsOperator := fun i ↦ ⟨(u i).val⟩
  have hyu : ReynoldsNSFilippov.val ∘ y = ReynoldsInduced.val ∘ u := rfl
  have hsub : subAdjacentBracket ℝ y ≠ 0 := fun h ↦ hu <| ReynoldsInduced.ext det3ReynoldsOperator
    (by simpa only [ReynoldsInduced.val_bracket, ReynoldsInduced.val_zero,
          ReynoldsNSFilippov.val_subAdjacentBracket, ReynoldsNSFilippov.val_zero, hyu] using
          congrArg ReynoldsNSFilippov.val h)
  refine ⟨?_, ⟨y, hsub⟩⟩
  by_contra! hzero
  apply hsub; apply ReynoldsNSFilippov.ext
  rw [ReynoldsNSFilippov.val_zero, subAdjacentBracket_apply, ReynoldsNSFilippov.val_add]
  have hanti : (∑ i : Fin 3, (-1 : ℝ) ^ (3 - 1 - i.val) •
      NSFilippovAlgebra.leftBracket ℝ 3 (FilippovAlgebra.removeNth i y) (y i)).val = 0 := by
    simp [hzero]
  have hskew : (NSFilippovAlgebra.skewBracket ℝ y).val = 0 := by
    have hz := congrArg ReynoldsNSFilippov.val
      (hzero (fun i : Fin 2 ↦ y i.castSucc) ⟨det3ReynoldsOperator (y 2).val⟩)
    simp only [ReynoldsNSFilippov.val_leftBracket, ReynoldsNSFilippov.val_zero,
      reynoldsNSLeftBracket_apply, FilippovAlgebra.adAlternating_apply] at hz
    have hsnoc : Fin.snoc (⇑det3ReynoldsOperator.toLinearMap ∘ ReynoldsNSFilippov.val ∘
        fun i : Fin 2 ↦ y i.castSucc) (det3ReynoldsOperator (y 2).val) =
        ⇑det3ReynoldsOperator.toLinearMap ∘ ReynoldsNSFilippov.val ∘ y := by
      ext i; exact Fin.lastCases (Fin.snoc_last _ _) (fun j ↦ Fin.snoc_castSucc _ _ j) i
    rw [hsnoc] at hz
    rw [ReynoldsNSFilippov.val_skewBracket, reynoldsNSSkewBracket_apply, hz, neg_zero]
  rw [hanti, hskew, add_zero]

/-- Any surjective bundled `ReynoldsOperator K n L` (`1 ≤ n`) on a non-abelian `n`-ary Filippov
algebra `L` induces a `ReynoldsNSFilippov` with both `leftBracket ≠ 0` and `skewBracket ≠ 0`. -/
theorem reynoldsNSFilippov_nondegenerate_of_surjective {K : Type*} {n : ℕ} {L : Type*}
    [CommRing K] [AddCommGroup L] [Module K L] [FilippovAlgebra K n L] (hn : 1 ≤ n)
    (R : ReynoldsOperator K n L) (hsurj : Function.Surjective R)
    (hbr : ∃ u : Fin n → L, FilippovAlgebra.bracket K u ≠ 0) :
    (∃ (x : Fin (n - 1) → ReynoldsNSFilippov R) (z : ReynoldsNSFilippov R),
      NSFilippovAlgebra.leftBracket K n x z ≠ 0) ∧
    (∃ y : Fin n → ReynoldsNSFilippov R, NSFilippovAlgebra.skewBracket K y ≠ 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u, hu⟩ := hbr
  choose pre hpre using fun i : Fin (m + 1) ↦ hsurj (u i)
  refine ⟨⟨fun i : Fin m ↦ ⟨pre i.castSucc⟩, ⟨u (Fin.last m)⟩, fun h ↦ hu ?_⟩,
    ⟨fun i ↦ ⟨pre i⟩, fun h ↦ hu ?_⟩⟩
  · have hval := congrArg ReynoldsNSFilippov.val h
    simp only [ReynoldsNSFilippov.val_leftBracket, ReynoldsNSFilippov.val_zero,
      reynoldsNSLeftBracket_apply, FilippovAlgebra.adAlternating_apply] at hval
    have harg : Fin.snoc (⇑R.toLinearMap ∘ ReynoldsNSFilippov.val ∘
        fun i : Fin m ↦ (⟨pre i.castSucc⟩ : ReynoldsNSFilippov R)) (u (Fin.last m)) = u := by
      ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [hpre]) i
    rwa [harg] at hval
  · have hval := congrArg ReynoldsNSFilippov.val h
    simp only [ReynoldsNSFilippov.val_skewBracket, ReynoldsNSFilippov.val_zero,
      reynoldsNSSkewBracket_apply, neg_eq_zero] at hval
    have harg : (⇑R.toLinearMap ∘ ReynoldsNSFilippov.val ∘
        fun i ↦ (⟨pre i⟩ : ReynoldsNSFilippov R)) = u := funext hpre
    rwa [harg] at hval

/-- There exists a non-scalar invertible `R : ReynoldsOperator ℝ 3 (DetFilippov ℝ 3)` whose
induced NS-$3$-Lie algebra `ReynoldsNSFilippov R` has both `leftBracket ≠ 0` and
`skewBracket ≠ 0`. -/
theorem exists_det3ReynoldsNSFilippov_nondegenerate :
    ∃ R : ReynoldsOperator ℝ 3 (DetFilippov ℝ 3), (∀ c : ℝ, R.toLinearMap ≠ c • LinearMap.id) ∧
      (∃ (x : Fin 2 → ReynoldsNSFilippov R) (z : ReynoldsNSFilippov R),
        NSFilippovAlgebra.leftBracket ℝ 3 x z ≠ 0) ∧
      (∃ y : Fin 3 → ReynoldsNSFilippov R, NSFilippovAlgebra.skewBracket ℝ y ≠ 0) := by
  let Dcoord : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun v := ![v 1, -v 0, v 3, -v 2]
      map_add' u v := by ext i; fin_cases i <;> simp [add_comm, neg_add_rev]
      map_smul' c v := by ext i; fin_cases i <;> simp [mul_neg] }
  let D := (DetFilippov.ofPi ℝ 3).toLinearMap ∘ₗ Dcoord ∘ₗ (DetFilippov.toPi ℝ 3).toLinearMap
  have hD : FilippovAlgebra.IsDerivation ℝ 3 D := by
    rw [FilippovAlgebra.isDerivation_iff]; intro x; apply (DetFilippov.toPi ℝ 3).injective; ext k
    simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, DetFilippov.toPi_ofPi,
      DetFilippov.toPi_bracket, map_sum, Finset.sum_apply]
    fin_cases k <;>
      simp [FilippovAlgebra.detBracket_apply, Matrix.det_fin_three, Fin.sum_univ_three,
        Fin.succAbove, Dcoord] <;> ring
  let P : DetFilippov ℝ 3 →ₗ[ℝ] DetFilippov ℝ 3 := D + ((3 : ℝ) - 1)⁻¹ • LinearMap.id
  let Q : DetFilippov ℝ 3 →ₗ[ℝ] DetFilippov ℝ 3 := (4 / 5 : ℝ) • ((1 / 2 : ℝ) • LinearMap.id - D)
  let e : DetFilippov ℝ 3 ≃ₗ[ℝ] DetFilippov ℝ 3 := LinearEquiv.ofLinearMap P Q
    (by ext v : 1; apply (DetFilippov.toPi ℝ 3).injective; ext i
        fin_cases i <;> simp [P, Q, D, Dcoord, Matrix.vecHead, Matrix.vecTail] <;> ring)
    (by ext v : 1; apply (DetFilippov.toPi ℝ 3).injective; ext i
        fin_cases i <;> simp [P, Q, D, Dcoord, Matrix.vecHead, Matrix.vecTail] <;> ring)
  let R : ReynoldsOperator ℝ 3 (DetFilippov ℝ 3) :=
    ⟨e.symm.toLinearMap, isReynoldsOperator_symm_of_eq_add_inv_smul_id (by omega) hD e rfl⟩
  refine ⟨R, fun c h ↦ ?_, reynoldsNSFilippov_nondegenerate_of_surjective (by omega) R
    e.symm.surjective (DetFilippov.exists_bracket_ne_zero ℝ 3)⟩
  have hv := congrArg (fun f : DetFilippov ℝ 3 →ₗ[ℝ] DetFilippov ℝ 3 ↦
    DetFilippov.toPi ℝ 3 (f (DetFilippov.ofPi ℝ 3 ![1, 0, 0, 0])) 1) h
  have hL : DetFilippov.toPi ℝ 3 (Q (DetFilippov.ofPi ℝ 3 ![1, 0, 0, 0])) 1 = 4 / 5 := by
    simp [Q, D, Dcoord]
  have hR : DetFilippov.toPi ℝ 3 ((c • (LinearMap.id : DetFilippov ℝ 3 →ₗ[ℝ] DetFilippov ℝ 3))
      (DetFilippov.ofPi ℝ 3 ![1, 0, 0, 0])) 1 = 0 := by simp
  change DetFilippov.toPi ℝ 3 (Q _) 1 = _ at hv; linarith

end Papers.arxiv_2108_04407
