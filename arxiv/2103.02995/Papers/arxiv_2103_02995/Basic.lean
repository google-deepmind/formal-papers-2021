module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. Gray, Nik Ruškuc, "ON GROUPS OF
   UNITS OF SPECIAL AND ONE-RELATOR INVERSE MONOIDS", arXiv:2103.02995v2,
   https://arxiv.org/abs/2103.02995, DOI: https://doi.org/10.1017/s1474748023000439. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.OneRelator.Defs
public import PaperLib.GroupTheory.Semigroup.AdjanMakanin
public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import PaperLib.GroupTheory.Semigroup.SpecialInverseUnits
public import PaperLib.GroupTheory.Semigroup.SpecialMonoid

import PaperLib.GroupTheory.Semigroup.AdjanMinimalPieces

/-!
# Sections 1 & 2: Invertible Pieces, Minimal Factorisations, and Cancellation

Formalizes Sections 1 and 2 together with the
opening motivating example of Section 3 (L685–718) of Gray and Ruškuc,
*On groups of units of special and one-relator inverse monoids* (`arXiv:2103.02995v2`):

- **Section 1 classical theorems**:
  - `adjan_oneRelator_specialMonoid_units` (Theorem 1.1, L386–392);
  - `makanin_specialMonoid_units` (Theorem 1.2, L404–409);
  - `imm_units_generated_by_minimal_pieces` (Theorem 1.3, L437–445).
- **Section 2 definitions and cancellation lemmas**:
  - `signedSubst`, `IsInvertiblePieceSet`, `PieceFactorisation`, `relatorMinPieceList`,
    `relatorMinimalPieces`, `minimalPieceFactorisation` (Definition 2.1, L635–655);
  - `mul_mul_star_eq_of_mem_rightUnits`, `mul_mul_star_mul_eq_of_mem_rightUnits`,
    `evalSigned_redWord_eq_of_mem_rightUnits`, `mk_redWord_eq_of_mem_rightUnits`,
    `mk_redWord_eq_of_isUnit` (Lemma 2.2 `(i)`–`(iii)`, L660–672).
- **Section 3 motivating example** (L685–718):
  `M = Inv⟨a, b, c | a b c² b⁻¹ a b c³ b⁻¹ a b c² b⁻¹ a = 1⟩`, proving its exact decomposition into
  minimal invertible pieces `[a, bc²b⁻¹, a, bc³b⁻¹, a, bc²b⁻¹, a]`, non-invertibility of `b, bc,
  bc², bc³` via a homomorphism onto `Semigroup.BicyclicMonoid`, the relation
  `bcb⁻¹ = (bc³b⁻¹)(bc²b⁻¹)⁻¹`, and failure of `{a, bc²b⁻¹, bc³b⁻¹}` to be freely independent in
  `FreeGroup (Fin 3)`.
-/

public section

namespace Papers.arxiv_2103_02995

open PaperLib

universe u v

/-! ## 1. Signed Word Substitution and Piece Factorisations (Section 2, L631–655) -/

/-- Substitution `w(p_1, …, p_k)` of signed words `p : β → FreeMonoid (α × Bool)` into a signed
word `w : FreeMonoid (β × Bool)`, mapping `(x, true) ↦ p x` and `(x, false) ↦ wordInv (p x)`
(Section 2, L631). -/
def signedSubst {β : Type v} {α : Type u} (p : β → FreeMonoid (α × Bool)) :
    FreeMonoid (β × Bool) →* FreeMonoid (α × Bool) :=
  FreeMonoid.lift fun xb ↦ cond xb.2 (p xb.1) (FreeMonoid.wordInv (p xb.1))

/-- Definitional unfolding of `signedSubst`. -/
theorem signedSubst_def {β : Type v} {α : Type u} (p : β → FreeMonoid (α × Bool)) :
    signedSubst p = FreeMonoid.lift fun xb ↦ cond xb.2 (p xb.1) (FreeMonoid.wordInv (p xb.1)) := by
  rfl

@[simp] theorem signedSubst_of_true {β : Type v} {α : Type u} (p : β → FreeMonoid (α × Bool))
    (x : β) : signedSubst p (FreeMonoid.of (x, true)) = p x := by
  rfl

@[simp] theorem signedSubst_of_false {β : Type v} {α : Type u} (p : β → FreeMonoid (α × Bool))
    (x : β) : signedSubst p (FreeMonoid.of (x, false)) = FreeMonoid.wordInv (p x) := by
  rfl

@[simp] theorem signedSubst_wordInv {β : Type v} {α : Type u} (p : β → FreeMonoid (α × Bool))
    (w : FreeMonoid (β × Bool)) :
    signedSubst p (FreeMonoid.wordInv w) = FreeMonoid.wordInv (signedSubst p w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul xb u ih =>
    rcases xb with ⟨x, b⟩
    cases b <;> simp [FreeMonoid.wordInv_mul, ih]

/-- Free-group evaluation commutes with `signedSubst`: `red_A(w(p)) = w(red_A ∘ p)`. -/
theorem toFreeGroup_signedSubst {β : Type v} {α : Type u} (p : β → FreeMonoid (α × Bool))
    (w : FreeMonoid (β × Bool)) :
    FreeMonoid.toFreeGroup (signedSubst p w) =
      FreeGroup.lift (fun x ↦ FreeMonoid.toFreeGroup (p x)) (FreeMonoid.toFreeGroup w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul xb u ih =>
    rcases xb with ⟨x, b⟩
    cases b <;> simp [ih]

/-- Evaluating `signedSubst p w` in any inverse monoid `M` via `evalSignedWord f` agrees with
evaluating `w` on `x ↦ evalSignedWord f (p x)`. -/
theorem evalSigned_signedSubst {β : Type v} {α : Type u} {M : Type*} [InverseMonoid M]
    (f : α → M) (p : β → FreeMonoid (α × Bool)) (w : FreeMonoid (β × Bool)) :
    FreeInverseMonoid.evalSignedWord f (signedSubst p w) =
      FreeInverseMonoid.evalSignedWord (fun x ↦ FreeInverseMonoid.evalSignedWord f (p x)) w := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul xb u ih =>
    rcases xb with ⟨x, b⟩
    cases b <;> simp [FreeInverseMonoid.evalSignedWord_wordInv, ih]

/-- Free-reduction word map `red_A : FreeGroup α → FreeMonoid (α × Bool)` viewing a reduced free
group element as its canonical reduced word in `FreeMonoid (α × Bool)`. -/
def freeGroupToWord {α : Type u} [DecidableEq α] (g : FreeGroup α) : FreeMonoid (α × Bool) :=
  FreeMonoid.ofList g.toWord

/-- Definitional unfolding of `freeGroupToWord`. -/
theorem freeGroupToWord_def {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    freeGroupToWord g = FreeMonoid.ofList g.toWord := by
  rfl

@[simp] theorem toList_freeGroupToWord {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    (freeGroupToWord g).toList = g.toWord := by
  rw [freeGroupToWord_def, FreeMonoid.toList_ofList]

@[simp] theorem toFreeGroup_freeGroupToWord {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    FreeMonoid.toFreeGroup (freeGroupToWord g) = g := by
  rw [freeGroupToWord_def, FreeMonoid.toFreeGroup_ofList, FreeGroup.mk_toWord]

@[simp] theorem freeGroupToWord_one {α : Type u} [DecidableEq α] :
    freeGroupToWord (1 : FreeGroup α) = 1 := by
  simp [freeGroupToWord_def]

/-- Free reduction `red(w)` of a signed word `w ∈ FreeMonoid (α × Bool)` (Section 2, L588–590). -/
def redWord {α : Type u} [DecidableEq α] (w : FreeMonoid (α × Bool)) : FreeMonoid (α × Bool) :=
  freeGroupToWord (FreeMonoid.toFreeGroup w)

/-- Definitional unfolding of `redWord`. -/
theorem redWord_def {α : Type u} [DecidableEq α] (w : FreeMonoid (α × Bool)) :
    redWord w = freeGroupToWord (FreeMonoid.toFreeGroup w) := by
  rfl

@[simp] theorem toFreeGroup_redWord {α : Type u} [DecidableEq α] (w : FreeMonoid (α × Bool)) :
    FreeMonoid.toFreeGroup (redWord w) = FreeMonoid.toFreeGroup w := by
  rw [redWord_def, toFreeGroup_freeGroupToWord]

@[simp] theorem redWord_eq_self_of_isReduced {α : Type u} [DecidableEq α]
    {w : FreeMonoid (α × Bool)} (hw : FreeGroup.IsReduced w.toList) :
    redWord w = w := by
  apply FreeMonoid.ext
  rw [redWord_def, toList_freeGroupToWord, ← FreeMonoid.ofList_toList w,
    FreeMonoid.toFreeGroup_ofList, FreeMonoid.toList_ofList, FreeGroup.toWord_mk]
  exact hw.reduce_eq

/-- Definition L635–641: A set `P ⊆ FreeMonoid (α × Bool)` is a **set of invertible pieces** for
`SpecialInverseMonoid Q` if every `p ∈ P` represents a unit in `SpecialInverseMonoid Q` and every
relator `r ∈ Q` lies in `Submonoid.closure P`. -/
def IsInvertiblePieceSet {α : Type u} (Q P : Set (FreeMonoid (α × Bool))) : Prop :=
  (∀ p ∈ P, IsUnit (SpecialInverseMonoid.mkWord Q p)) ∧ Q ⊆ (Submonoid.closure P : Set _)

/-- Definitional unfolding of `IsInvertiblePieceSet`. -/
theorem isInvertiblePieceSet_def {α : Type u} (Q P : Set (FreeMonoid (α × Bool))) :
    IsInvertiblePieceSet Q P =
      ((∀ p ∈ P, IsUnit (SpecialInverseMonoid.mkWord Q p)) ∧
        Q ⊆ (Submonoid.closure P : Set _)) := by
  rfl

theorem isInvertiblePieceSet_iff {α : Type u} {Q P : Set (FreeMonoid (α × Bool))} :
    IsInvertiblePieceSet Q P ↔
      (∀ p ∈ P, IsUnit (SpecialInverseMonoid.mkWord Q p)) ∧ Q ⊆ (Submonoid.closure P : Set _) := by
  rfl

/-- Indexed **factorisation into invertible pieces** `r_i ≡ r_{i,1} ⋯ r_{i,k_i}` (`i : ι`) of the
defining relators of a special inverse monoid `SpecialInverseMonoid (Set.range r)` (Definition
L635–647, Theorem 3.1 L488–496). -/
structure PieceFactorisation (α : Type u) (ι : Type v) where
  /-- Indexed family of defining relators `r_i ∈ FreeMonoid (α × Bool)`. -/
  rel : ι → FreeMonoid (α × Bool)
  /-- Explicit list `r_{i,1}, …, r_{i,k_i}` of pieces factoring `rel i`. -/
  pieces : ι → List (FreeMonoid (α × Bool))
  /-- Word equality `r_{i,1} ⋯ r_{i,k_i} ≡ r_i` in `FreeMonoid (α × Bool)`. -/
  prod_eq : ∀ i : ι, (pieces i).prod = rel i
  /-- Every piece `p ∈ pieces i` maps to a unit in `SpecialInverseMonoid (Set.range rel)`. -/
  isUnit_piece : ∀ (i : ι) {p : FreeMonoid (α × Bool)}, p ∈ pieces i →
    IsUnit (SpecialInverseMonoid.mkWord (Set.range rel) p)

namespace PieceFactorisation

/-- Relator set `Q = {r_i | i : ι}` of `F`. -/
@[expose] def relSet {α : Type u} {ι : Type v} (F : PieceFactorisation α ι) :
    Set (FreeMonoid (α × Bool)) :=
  Set.range F.rel

/-- Definitional unfolding of `PieceFactorisation.relSet`. -/
theorem relSet_def {α : Type u} {ι : Type v} (F : PieceFactorisation α ι) :
    F.relSet = Set.range F.rel := rfl

theorem mem_relSet_iff {α : Type u} {ι : Type v} (F : PieceFactorisation α ι)
    {w : FreeMonoid (α × Bool)} : w ∈ F.relSet ↔ ∃ i : ι, F.rel i = w := by
  rfl

/-- Set `{r_{i,j} | i : ι, p ∈ pieces i}` of all pieces appearing in `F`. -/
def pieceSet {α : Type u} {ι : Type v} (F : PieceFactorisation α ι) :
    Set (FreeMonoid (α × Bool)) :=
  {p : FreeMonoid (α × Bool) | ∃ i : ι, p ∈ F.pieces i}

theorem mem_pieceSet_iff {α : Type u} {ι : Type v} (F : PieceFactorisation α ι)
    {p : FreeMonoid (α × Bool)} : p ∈ F.pieceSet ↔ ∃ i : ι, p ∈ F.pieces i := by
  rfl

/-- Every `PieceFactorisation` yields an `IsInvertiblePieceSet`. -/
theorem isInvertiblePieceSet {α : Type u} {ι : Type v} (F : PieceFactorisation α ι) :
    IsInvertiblePieceSet F.relSet F.pieceSet := by
  rw [isInvertiblePieceSet_iff]
  refine ⟨?_, ?_⟩
  · rintro p ⟨i, hp⟩
    exact F.isUnit_piece i hp
  · rintro _ ⟨i, rfl⟩
    rw [← F.prod_eq i]
    have hmem : ∀ L : List (FreeMonoid (α × Bool)),
        (∀ p ∈ L, p ∈ F.pieceSet) → L.prod ∈ Submonoid.closure F.pieceSet := by
      intro L hL
      induction L with
      | nil => simp
      | cons u us ih =>
        rw [List.prod_cons]
        exact Submonoid.mul_mem _ (Submonoid.subset_closure (hL u List.mem_cons_self))
          (ih fun v hv ↦ hL v (List.mem_cons_of_mem _ hv))
    exact hmem (F.pieces i) fun p hp ↦ ⟨i, hp⟩

/-- Subgroup `H = Gp⟨red(r_{i,j})⟩ ≤ FreeGroup α` generated by the free reductions of all pieces
(Theorem 3.1, L493–496, L798). -/
def freeSubgroup {α : Type u} {ι : Type v} (F : PieceFactorisation α ι) : Subgroup (FreeGroup α) :=
  Subgroup.closure (FreeMonoid.toFreeGroup '' F.pieceSet)

/-- Definitional unfolding of `PieceFactorisation.freeSubgroup`. -/
theorem freeSubgroup_def {α : Type u} {ι : Type v} (F : PieceFactorisation α ι) :
    F.freeSubgroup = Subgroup.closure (FreeMonoid.toFreeGroup '' F.pieceSet) := by
  rfl

/-- Unit of `SpecialInverseMonoid F.relSet` corresponding to a piece `p ∈ F.pieceSet`. -/
noncomputable def pieceUnit {α : Type u} {ι : Type v} (F : PieceFactorisation α ι)
    {p : FreeMonoid (α × Bool)} (hp : p ∈ F.pieceSet) : (SpecialInverseMonoid F.relSet)ˣ :=
  (show IsUnit (SpecialInverseMonoid.mkWord F.relSet p) by
    rcases hp with ⟨i, hi⟩
    exact F.isUnit_piece i hi).unit

@[simp] theorem val_pieceUnit {α : Type u} {ι : Type v} (F : PieceFactorisation α ι)
    {p : FreeMonoid (α × Bool)} (hp : p ∈ F.pieceSet) :
    ((F.pieceUnit hp : (SpecialInverseMonoid F.relSet)ˣ) : SpecialInverseMonoid F.relSet) =
      SpecialInverseMonoid.mkWord F.relSet p :=
  IsUnit.unit_spec _

/-- Subgroup of `(SpecialInverseMonoid F.relSet)ˣ` generated by all piece units `π_M(r_{i,j})`
(Theorem 3.1 conclusion, L507–508). -/
noncomputable def pieceUnitSubgroup {α : Type u} {ι : Type v} (F : PieceFactorisation α ι) :
    Subgroup (SpecialInverseMonoid F.relSet)ˣ :=
  Subgroup.closure {u : (SpecialInverseMonoid F.relSet)ˣ |
    ∃ p : FreeMonoid (α × Bool), ∃ hp : p ∈ F.pieceSet, u = F.pieceUnit hp}

/-- Definitional unfolding of `PieceFactorisation.pieceUnitSubgroup`. -/
theorem pieceUnitSubgroup_def {α : Type u} {ι : Type v} (F : PieceFactorisation α ι) :
    F.pieceUnitSubgroup =
      Subgroup.closure {u : (SpecialInverseMonoid F.relSet)ˣ |
        ∃ p : FreeMonoid (α × Bool), ∃ hp : p ∈ F.pieceSet, u = F.pieceUnit hp} := by
  rfl

theorem mem_pieceUnitSubgroup_of_mem {α : Type u} {ι : Type v} (F : PieceFactorisation α ι)
    {p : FreeMonoid (α × Bool)} (hp : p ∈ F.pieceSet) :
    F.pieceUnit hp ∈ F.pieceUnitSubgroup :=
  Subgroup.subset_closure ⟨p, hp, rfl⟩

end PieceFactorisation

/-- Unique decomposition `r ≡ r_{i,1} ⋯ r_{i,k_i}` of a relator `r ∈ Q` into minimal invertible
pieces in `SpecialInverseMonoid Q` (Definition L650–655). -/
noncomputable def relatorMinPieceList {α : Type u} (Q : Set (FreeMonoid (α × Bool)))
    (r : FreeMonoid (α × Bool)) (hr : r ∈ Q) : List (FreeMonoid (α × Bool)) :=
  FreeMonoid.minInvertiblePieces (SpecialInverseMonoid.mkWord Q) r
    (by rw [SpecialInverseMonoid.mkWord_eq_one_of_mem Q hr]; exact isUnit_one)

/-- Definitional unfolding of `relatorMinPieceList`. -/
theorem relatorMinPieceList_def {α : Type u} (Q : Set (FreeMonoid (α × Bool)))
    (r : FreeMonoid (α × Bool)) (hr : r ∈ Q) :
    relatorMinPieceList Q r hr =
      FreeMonoid.minInvertiblePieces (SpecialInverseMonoid.mkWord Q) r
        (by rw [SpecialInverseMonoid.mkWord_eq_one_of_mem Q hr]; exact isUnit_one) := by
  rfl

@[simp] theorem relatorMinPieceList_prod {α : Type u} (Q : Set (FreeMonoid (α × Bool)))
    (r : FreeMonoid (α × Bool)) (hr : r ∈ Q) :
    (relatorMinPieceList Q r hr).prod = r :=
  FreeMonoid.minInvertiblePieces_prod _

theorem isMinimalInvertible_of_mem_relatorMinPieceList {α : Type u}
    {Q : Set (FreeMonoid (α × Bool))} {r : FreeMonoid (α × Bool)} (hr : r ∈ Q)
    {p : FreeMonoid (α × Bool)} (hp : p ∈ relatorMinPieceList Q r hr) :
    FreeMonoid.IsMinimalInvertible (SpecialInverseMonoid.mkWord Q) p :=
  FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces _ hp

/-- Uniqueness of the decomposition into minimal invertible pieces (Definition L650–655). -/
theorem relatorMinPieceList_unique {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {r : FreeMonoid (α × Bool)} (hr : r ∈ Q) {L : List (FreeMonoid (α × Bool))}
    (hL : ∀ u ∈ L, FreeMonoid.IsMinimalInvertible (SpecialInverseMonoid.mkWord Q) u)
    (hprod : L.prod = r) :
    L = relatorMinPieceList Q r hr :=
  FreeMonoid.minInvertiblePieces_unique _ hL hprod

/-- Set `{r_{i,j} | r_i ∈ Q, r_{i,j} ∈ relatorMinPieceList Q r_i}` of all minimal invertible
pieces of a special inverse monoid presentation `SpecialInverseMonoid Q`. -/
def relatorMinimalPieces {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    Set (FreeMonoid (α × Bool)) :=
  {p : FreeMonoid (α × Bool) | ∃ r : FreeMonoid (α × Bool), ∃ hr : r ∈ Q,
    p ∈ relatorMinPieceList Q r hr}

theorem mem_relatorMinimalPieces_iff {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {p : FreeMonoid (α × Bool)} :
    p ∈ relatorMinimalPieces Q ↔
      ∃ r : FreeMonoid (α × Bool), ∃ hr : r ∈ Q, p ∈ relatorMinPieceList Q r hr := by
  rfl

/-- Canonical `PieceFactorisation` into minimal invertible pieces for an indexed family of relators
`r : ι → FreeMonoid (α × Bool)`. -/
@[expose] noncomputable def minimalPieceFactorisation {α : Type u} {ι : Type v}
    (r : ι → FreeMonoid (α × Bool)) : PieceFactorisation α ι where
  rel := r
  pieces i := relatorMinPieceList (Set.range r) (r i) (Set.mem_range_self i)
  prod_eq i := relatorMinPieceList_prod (Set.range r) (r i) (Set.mem_range_self i)
  isUnit_piece i {_} hp :=
    (isMinimalInvertible_of_mem_relatorMinPieceList (Q := Set.range r) (Set.mem_range_self i)
      hp).2.1

@[simp] theorem minimalPieceFactorisation_relSet {α : Type u} {ι : Type v}
    (r : ι → FreeMonoid (α × Bool)) :
    (minimalPieceFactorisation r).relSet = Set.range r := rfl

theorem minimalPieceFactorisation_pieceSet {α : Type u} {ι : Type v}
    (r : ι → FreeMonoid (α × Bool)) :
    (minimalPieceFactorisation r).pieceSet = relatorMinimalPieces (Set.range r) := by
  ext p
  simp only [PieceFactorisation.mem_pieceSet_iff, mem_relatorMinimalPieces_iff,
    minimalPieceFactorisation]
  constructor
  · rintro ⟨i, hp⟩
    exact ⟨r i, ⟨i, rfl⟩, hp⟩
  · rintro ⟨w, ⟨i, rfl⟩, hp⟩
    exact ⟨i, hp⟩

/-! ## 2. Lemma 2.2 and Section 1 Classical Generation Theorems -/

/-- **Lemma 2.2(i)** (L664–665): in any inverse monoid `M`, if
`s * x` is right-invertible then `s * x * x⁻¹ = s`. -/
theorem mul_mul_star_eq_of_mem_rightUnits {M : Type u} [InverseMonoid M] {s x : M}
    (h : s * x ∈ Monoid.rightUnitSubmonoid M) :
    s * x * star x = s :=
  InverseMonoid.mul_mul_star_eq_of_mem_rightUnitSubmonoid h

/-- **Lemma 2.2(ii)** (L666–667): in any inverse monoid `M`, if
`s * x * x⁻¹ * t` is right-invertible then `s * x * x⁻¹ * t = s * t`. -/
theorem mul_mul_star_mul_eq_of_mem_rightUnits {M : Type u} [InverseMonoid M] {s t x : M}
    (h : s * x * star x * t ∈ Monoid.rightUnitSubmonoid M) :
    s * x * star x * t = s * t :=
  InverseMonoid.mul_mul_star_mul_eq_of_mem_rightUnitSubmonoid h

/-- **Lemma 2.2(iii)** (L668–670): if `M` is an inverse monoid
with generating map `f : α → M` and `w ∈ FreeMonoid (α × Bool)` represents a right-invertible
element in `M`, then `w = red(w)` in `M`. -/
theorem evalSigned_redWord_eq_of_mem_rightUnits {α : Type u} [DecidableEq α] {M : Type v}
    [InverseMonoid M] (f : α → M) {w : FreeMonoid (α × Bool)}
    (hw : FreeInverseMonoid.evalSignedWord f w ∈ Monoid.rightUnitSubmonoid M) :
    FreeInverseMonoid.evalSignedWord f (redWord w) = FreeInverseMonoid.evalSignedWord f w := by
  rw [redWord_def, freeGroupToWord_def]
  exact InverseMonoid.evalSignedWord_toWord_eq_of_mem_rightUnitSubmonoid f hw

/-- Specialisation of Lemma 2.2(iii) to `SpecialInverseMonoid Q` on `rightUnitSubmonoid`. -/
theorem mk_redWord_eq_of_mem_rightUnits {α : Type u} [DecidableEq α]
    {Q : Set (FreeMonoid (α × Bool))} {w : FreeMonoid (α × Bool)}
    (hw : SpecialInverseMonoid.mkWord Q w ∈ Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q)) :
    SpecialInverseMonoid.mkWord Q (redWord w) = SpecialInverseMonoid.mkWord Q w := by
  rw [← SpecialInverseMonoid.evalSignedWord_of Q] at hw
  rw [← SpecialInverseMonoid.evalSignedWord_of Q, ← SpecialInverseMonoid.evalSignedWord_of Q]
  exact evalSigned_redWord_eq_of_mem_rightUnits (SpecialInverseMonoid.of Q) hw

/-- Specialisation of Lemma 2.2(iii) to two-sided units in `SpecialInverseMonoid Q`. -/
theorem mk_redWord_eq_of_isUnit {α : Type u} [DecidableEq α]
    {Q : Set (FreeMonoid (α × Bool))} {w : FreeMonoid (α × Bool)}
    (hw : IsUnit (SpecialInverseMonoid.mkWord Q w)) :
    SpecialInverseMonoid.mkWord Q (redWord w) = SpecialInverseMonoid.mkWord Q w := by
  rw [← SpecialInverseMonoid.evalSignedWord_of Q] at hw
  rw [← SpecialInverseMonoid.evalSignedWord_of Q, ← SpecialInverseMonoid.evalSignedWord_of Q,
    redWord_def, freeGroupToWord_def]
  exact InverseMonoid.evalSignedWord_toWord_eq_of_isUnit (SpecialInverseMonoid.of Q) hw

/-- **Theorem 1.1** (Adjan 1966, L386–392): for a one-relator
special monoid `M = Mon⟨A | r = 1⟩`, the minimal invertible pieces of `r` generate the group of
units of `M`, map injectively into `M` (giving a one-to-one correspondence with
`relatorMinimalPieces {r}`), and the unquotiented one-relator presentation
`SpecialMonoid.AdjanOneRelatorGroup r` defines `(SpecialMonoid {r})ˣ` via
`SpecialMonoid.adjanOneRelatorHom r`. -/
theorem adjan_oneRelator_specialMonoid_units {α : Type u} (r : FreeMonoid α) :
    IsUnit.submonoid (SpecialMonoid ({r} : Set (FreeMonoid α))) =
        Submonoid.closure
          (SpecialMonoid.mk ({r} : Set (FreeMonoid α)) ''
            SpecialMonoid.relatorMinimalPieces ({r} : Set (FreeMonoid α))) ∧
      (SpecialMonoid.relatorMinimalPieces ({r} : Set (FreeMonoid α))).InjOn
        (SpecialMonoid.mk ({r} : Set (FreeMonoid α))) ∧
      Function.Bijective (SpecialMonoid.adjanOneRelatorHom r) ∧
      Group.IsOneRelatorGroup (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ :=
  ⟨SpecialMonoid.units_eq_closure_minimal_pieces ({r} : Set (FreeMonoid α)),
    PaperLib.GroupTheory.Semigroup.injOn_mk_relatorMinimalPieces_singleton r,
    SpecialMonoid.bijective_adjanOneRelatorHom r,
    SpecialMonoid.isOneRelatorGroup_units_of_singleton r⟩

/-- **Theorem 1.2** (Makanin 1966, L404–409): for any
special monoid `M = Mon⟨A | r_i = 1 (i ∈ I)⟩`, the minimal invertible pieces generate the
unit submonoid of `M`, and `MakaninGroup R` is canonically isomorphic to `(SpecialMonoid R)ˣ`. -/
theorem makanin_specialMonoid_units {α : Type u} (R : Set (FreeMonoid α)) :
    IsUnit.submonoid (SpecialMonoid R) =
        Submonoid.closure (SpecialMonoid.mk R '' SpecialMonoid.relatorMinimalPieces R) ∧
      Function.Bijective (SpecialMonoid.makaninGroupHom R) :=
  ⟨SpecialMonoid.units_eq_closure_minimal_pieces R, SpecialMonoid.bijective_makaninGroupHom R⟩

/-- **Theorem 1.3** (Ivanov–Margolis–Meakin 2001 Proposition 4.2, L437–445):
for *every* special inverse monoid `M = Inv⟨A | r_i = 1 (i ∈ I)⟩` (without requiring the relators
`r_i` to be cyclically reduced), the minimal invertible pieces `{r_{i,j}}` of the relators generate
the entire group of units `(SpecialInverseMonoid Q)ˣ` as an inverse submonoid (subgroup). -/
theorem imm_units_generated_by_minimal_pieces {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    Subgroup.closure
        {u : (SpecialInverseMonoid Q)ˣ |
          (u : SpecialInverseMonoid Q) ∈ SpecialInverseMonoid.mkWord Q '' relatorMinimalPieces Q} =
      ⊤ := by
  let S : Set (SpecialInverseMonoid Q)ˣ :=
    {u : (SpecialInverseMonoid Q)ˣ |
      (u : SpecialInverseMonoid Q) ∈ SpecialInverseMonoid.mkWord Q '' relatorMinimalPieces Q}
  rw [eq_top_iff, ← SpecialInverseMonoid.units_eq_closure_unit_prefixes Q, Subgroup.closure_le]
  intro u hu
  rw [SpecialInverseMonoid.mem_unitPrefixImages_iff,
    SpecialInverseMonoid.mem_prefixImages_iff] at hu
  rcases hu with ⟨r, hr, p, hpr, hp_eq⟩
  rcases hpr with ⟨q_list, hq_list⟩
  have hr_eq : r = p * FreeMonoid.ofList q_list :=
    FreeMonoid.ext (by simpa [FreeMonoid.toList_mul] using hq_list.symm)
  have hr_unit : IsUnit (SpecialInverseMonoid.mkWord Q r) := by
    rw [SpecialInverseMonoid.mkWord_eq_one_of_mem Q hr]; exact isUnit_one
  have hp_unit : IsUnit (SpecialInverseMonoid.mkWord Q p) := by
    rw [hp_eq]; exact u.isUnit
  obtain ⟨L₁, L₂, hsplit, hL₁_prod, _⟩ :=
    (FreeMonoid.minInvertiblePieces_prefix_isUnit_iff hr_unit hr_eq).mp hp_unit
  have hL₁_min : ∀ v ∈ L₁, v ∈ relatorMinimalPieces Q := fun v hv ↦ by
    refine ⟨r, hr, ?_⟩
    rw [relatorMinPieceList_def, hsplit]
    exact List.mem_append_left L₂ hv
  have hprod_in : ∀ (L : List (FreeMonoid (α × Bool)))
      (hL : ∀ v ∈ L, v ∈ relatorMinimalPieces Q),
      ∃ g ∈ Subgroup.closure S,
        ((g : (SpecialInverseMonoid Q)ˣ) : SpecialInverseMonoid Q) =
          SpecialInverseMonoid.mkWord Q L.prod := by
    intro L hL
    induction L with
    | nil =>
      exact ⟨1, Subgroup.one_mem _, by simp⟩
    | cons v vs ih =>
      have hv_mem : v ∈ relatorMinimalPieces Q := hL v List.mem_cons_self
      rcases hv_mem with ⟨r₀, hr₀, hv₀⟩
      have hv_unit : IsUnit (SpecialInverseMonoid.mkWord Q v) :=
        (isMinimalInvertible_of_mem_relatorMinPieceList hr₀ hv₀).2.1
      have hv_S : hv_unit.unit ∈ S := ⟨v, ⟨r₀, hr₀, hv₀⟩, (IsUnit.unit_spec hv_unit).symm⟩
      obtain ⟨g_vs, hg_vs_mem, hg_vs_val⟩ := ih fun w hw ↦ hL w (List.mem_cons_of_mem _ hw)
      refine ⟨hv_unit.unit * g_vs,
        Subgroup.mul_mem _ (Subgroup.subset_closure hv_S) hg_vs_mem, ?_⟩
      rw [Units.val_mul, IsUnit.unit_spec, hg_vs_val, List.prod_cons, map_mul]
  obtain ⟨g, hg_mem, hg_val⟩ := hprod_in L₁ hL₁_min
  have hug : u = g := Units.ext (by rw [← hp_eq, ← hL₁_prod, hg_val])
  exact hug ▸ hg_mem

/-- Indexed corollary of Theorem 1.3: for `minimalPieceFactorisation r`,
`pieceUnitSubgroup` equals the entire group of units `⊤`. -/
theorem minimalPieceFactorisation_pieceUnitSubgroup_eq_top {α : Type u} {ι : Type v}
    (r : ι → FreeMonoid (α × Bool)) :
    (minimalPieceFactorisation r).pieceUnitSubgroup = ⊤ := by
  let F := minimalPieceFactorisation r
  rw [eq_top_iff]
  have htop : Subgroup.closure
      {u : (SpecialInverseMonoid F.relSet)ˣ |
        (u : SpecialInverseMonoid F.relSet) ∈
          SpecialInverseMonoid.mkWord F.relSet '' relatorMinimalPieces F.relSet} = ⊤ :=
    imm_units_generated_by_minimal_pieces F.relSet
  rw [← htop, Subgroup.closure_le]
  rintro u ⟨p, hp, hu_eq⟩
  have hp' : p ∈ F.pieceSet := by
    rwa [minimalPieceFactorisation_pieceSet]
  have hu' : u = F.pieceUnit hp' :=
    Units.ext (by rw [PieceFactorisation.val_pieceUnit, hu_eq])
  rw [hu']
  exact F.mem_pieceUnitSubgroup_of_mem hp'

/-! ## 3. Section 3 Motivating Example (L685–718)

`M = Inv⟨a, b, c | a b c² b⁻¹ a b c³ b⁻¹ a b c² b⁻¹ a = 1⟩`:
minimal invertible pieces `a`, `bc²b⁻¹`, `bc³b⁻¹`, non-invertibility of `b, bc, bc², bc³`, and
non-freeness of `{a, bc²b⁻¹, bc³b⁻¹}` in `FreeGroup (Fin 3)`. -/

/-- Local decidable equality on `FreeMonoid` for finite word reductions in concrete examples. -/
private local instance instDecidableEqFreeMonoidBasic {β : Type*} [DecidableEq β] :
    DecidableEq (FreeMonoid β) :=
  FreeMonoid.toListEquiv.decidableEq

/-- Generator `a` (`0 : Fin 3`) in the Section 3 motivating example (L687). -/
@[expose] def sec3ExA : FreeMonoid (Fin 3 × Bool) := FreeMonoid.of (0, true)

/-- Generator `b` (`1 : Fin 3`) in the Section 3 motivating example (L687). -/
@[expose] def sec3ExB : FreeMonoid (Fin 3 × Bool) := FreeMonoid.of (1, true)

/-- Inverse generator `b⁻¹` in the Section 3 motivating example (L687). -/
@[expose] def sec3ExBInv : FreeMonoid (Fin 3 × Bool) := FreeMonoid.of (1, false)

/-- Generator `c` (`2 : Fin 3`) in the Section 3 motivating example (L687). -/
@[expose] def sec3ExC : FreeMonoid (Fin 3 × Bool) := FreeMonoid.of (2, true)

/-- Piece `bc²b⁻¹` in the Section 3 motivating example (L689). -/
@[expose] def sec3PieceBC2 : FreeMonoid (Fin 3 × Bool) :=
  sec3ExB * sec3ExC * sec3ExC * sec3ExBInv

/-- Piece `bc³b⁻¹` in the Section 3 motivating example (L689). -/
@[expose] def sec3PieceBC3 : FreeMonoid (Fin 3 × Bool) :=
  sec3ExB * sec3ExC * sec3ExC * sec3ExC * sec3ExBInv

/-- Defining relator `a (bc²b⁻¹) a (bc³b⁻¹) a (bc²b⁻¹) a` of L687. -/
@[expose] def sec3MotivatingRel : FreeMonoid (Fin 3 × Bool) :=
  sec3ExA * sec3PieceBC2 * sec3ExA * sec3PieceBC3 * sec3ExA * sec3PieceBC2 * sec3ExA

/-- Defining relator singleton `{sec3MotivatingRel}` of L687. -/
@[expose] def sec3MotivatingRelSet : Set (FreeMonoid (Fin 3 × Bool)) := {sec3MotivatingRel}

/-- Homomorphism `M →* BicyclicMonoid` sending `a, c ↦ 1` and `b ↦ p` (L694–697). -/
def sec3ToBicyclic :
    SpecialInverseMonoid sec3MotivatingRelSet →* Semigroup.BicyclicMonoid :=
  SpecialInverseMonoid.lift sec3MotivatingRelSet
    (f := fun i : Fin 3 ↦ match i with
      | 0 => 1
      | 1 => Semigroup.BicyclicMonoid.p
      | 2 => 1)
    fun r hr ↦ by
      change r ∈ {sec3MotivatingRel} at hr
      rw [Set.mem_singleton_iff] at hr
      subst hr
      simp [sec3MotivatingRel, sec3ExA, sec3ExB, sec3ExBInv, sec3ExC,
        sec3PieceBC2, sec3PieceBC3, Semigroup.BicyclicMonoid.star_p,
        Semigroup.BicyclicMonoid.p_mul_q]

@[simp] theorem sec3ToBicyclic_of (i : Fin 3) :
    sec3ToBicyclic (SpecialInverseMonoid.of sec3MotivatingRelSet i) =
      match i with
      | 0 => 1
      | 1 => Semigroup.BicyclicMonoid.p
      | 2 => 1 :=
  SpecialInverseMonoid.lift_of sec3MotivatingRelSet _ i

private lemma not_isUnit_bicyclic_p : ¬ IsUnit Semigroup.BicyclicMonoid.p := by
  rintro ⟨u, hup⟩
  have hmul : (↑u⁻¹ : Semigroup.BicyclicMonoid) * Semigroup.BicyclicMonoid.p = 1 := by
    rw [← hup]; exact u.inv_mul
  have h1 := congrArg Semigroup.BicyclicMonoid.left hmul
  have h2 := congrArg Semigroup.BicyclicMonoid.right hmul
  simp only [Semigroup.BicyclicMonoid.mul_left, Semigroup.BicyclicMonoid.mul_right,
    Semigroup.BicyclicMonoid.p_left, Semigroup.BicyclicMonoid.p_right,
    Semigroup.BicyclicMonoid.one_left, Semigroup.BicyclicMonoid.one_right] at h1 h2
  omega

/-- None of the proper prefixes `b, bc, bc², bc³` are invertible in `M` (L694–700). -/
theorem sec3Motivating_prefixes_not_isUnit :
    ¬ IsUnit (SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3ExB) ∧
      ¬ IsUnit (SpecialInverseMonoid.mkWord sec3MotivatingRelSet (sec3ExB * sec3ExC)) ∧
      ¬ IsUnit (SpecialInverseMonoid.mkWord sec3MotivatingRelSet (sec3ExB * sec3ExC * sec3ExC)) ∧
      ¬ IsUnit (SpecialInverseMonoid.mkWord sec3MotivatingRelSet
        (sec3ExB * sec3ExC * sec3ExC * sec3ExC)) := by
  have hcheck : ∀ w : FreeMonoid (Fin 3 × Bool),
      sec3ToBicyclic (SpecialInverseMonoid.mkWord sec3MotivatingRelSet w) =
        Semigroup.BicyclicMonoid.p →
      ¬ IsUnit (SpecialInverseMonoid.mkWord sec3MotivatingRelSet w) := by
    intro w hw hu
    exact not_isUnit_bicyclic_p (hw ▸ hu.map sec3ToBicyclic)
  refine ⟨hcheck _ ?_, hcheck _ ?_, hcheck _ ?_, hcheck _ ?_⟩ <;>
    simp [sec3ExB, sec3ExC]

private lemma isUnit_of_right_and_left_inv {M : Type*} [Monoid M] {x r l : M}
    (hr : x * r = 1) (hl : l * x = 1) : IsUnit x := by
  have hlr : l = r := by
    calc l = l * (x * r) := by rw [hr, mul_one]
      _ = (l * x) * r := (mul_assoc l x r).symm
      _ = r := by rw [hl, one_mul]
  exact ⟨⟨x, r, hr, hlr ▸ hl⟩, rfl⟩

/-- Each of the pieces `a`, `bc²b⁻¹`, and `bc³b⁻¹` is invertible in
`SpecialInverseMonoid sec3MotivatingRelSet` (L689–693). -/
theorem sec3Motivating_isUnit_pieces :
    IsUnit (SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3ExA) ∧
      IsUnit (SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3PieceBC2) ∧
      IsUnit (SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3PieceBC3) := by
  let M := SpecialInverseMonoid sec3MotivatingRelSet
  let xa : M := SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3ExA
  let xy : M := SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3PieceBC2
  let xz : M := SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3PieceBC3
  have hrel0 : SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3MotivatingRel = 1 :=
    SpecialInverseMonoid.mkWord_eq_one_of_mem _ (Set.mem_singleton sec3MotivatingRel)
  have hrel : xa * xy * xa * xz * xa * xy * xa = 1 := by
    simpa only [xa, xy, xz, sec3MotivatingRel, map_mul] using hrel0
  have ha : IsUnit xa :=
    isUnit_of_right_and_left_inv
      (r := xy * xa * xz * xa * xy * xa) (l := xa * xy * xa * xz * xa * xy)
      (by simpa only [mul_assoc] using hrel) hrel
  obtain ⟨ua, hua⟩ := ha
  have hrel_ua : (ua : M) * xy * ua * xz * ua * xy * ua = 1 := by
    simpa only [hua] using hrel
  have hconj1 : xy * ua * xz * ua * xy = ↑(ua⁻¹ * ua⁻¹) := by
    have h1 := congrArg (fun m : M ↦ (↑ua⁻¹ : M) * m * ↑ua⁻¹) hrel_ua
    simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv,
      one_mul, mul_one, Units.val_mul] using h1
  have hy_unit : IsUnit xy := by
    obtain ⟨w, hw⟩ := (Units.isUnit (ua⁻¹ * ua⁻¹)).exists_right_inv
    obtain ⟨v, hv⟩ := (Units.isUnit (ua⁻¹ * ua⁻¹)).exists_left_inv
    rw [← hconj1] at hw hv
    exact isUnit_of_right_and_left_inv
      (r := ua * xz * ua * xy * w) (l := v * xy * ua * xz * ua)
      (by simpa only [mul_assoc] using hw) (by simpa only [mul_assoc] using hv)
  obtain ⟨uy, huy⟩ := hy_unit
  have hconj2 : (uy : M) * ua * xz * ua * uy = ↑(ua⁻¹ * ua⁻¹) := by
    simpa only [huy] using hconj1
  have hz_eq : xz = ↑(ua⁻¹ * uy⁻¹ * ua⁻¹ * ua⁻¹ * uy⁻¹ * ua⁻¹) := by
    have h2 := congrArg
      (fun m : M ↦ (↑ua⁻¹ : M) * (↑uy⁻¹ : M) * m * (↑uy⁻¹ : M) * (↑ua⁻¹ : M)) hconj2
    simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_right,
      Units.mul_inv, mul_one, Units.val_mul] using h2
  have ha_out : IsUnit (SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3ExA) := by
    change IsUnit xa; rw [← hua]; exact Units.isUnit ua
  have hy_out : IsUnit (SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3PieceBC2) := by
    change IsUnit xy; rw [← huy]; exact Units.isUnit uy
  have hz_out : IsUnit (SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3PieceBC3) := by
    change IsUnit xz; rw [hz_eq]; exact Units.isUnit _
  exact ⟨ha_out, hy_out, hz_out⟩

private lemma isMinimalInvertible_of_toList_eq_check {α M : Type*} [Monoid M]
    (π : FreeMonoid α →* M) {w : FreeMonoid α} (hw_unit : IsUnit (π w)) (hw_ne : w ≠ 1)
    (hpref : ∀ k : ℕ, 0 < k → k < w.toList.length →
      ¬ IsUnit (π (FreeMonoid.ofList (w.toList.take k)))) :
    FreeMonoid.IsMinimalInvertible π w := by
  refine ⟨hw_ne, hw_unit, fun p q hpq hp1 hq1 hp_unit ↦ ?_⟩
  have hlen_w : w.toList.length = p.toList.length + q.toList.length := by
    rw [hpq, FreeMonoid.toList_mul, List.length_append]
  have hp_pos : 0 < p.toList.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hp1 (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
  have hq_pos : 0 < q.toList.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hq1 (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
  have htake : FreeMonoid.ofList (w.toList.take p.toList.length) = p := by
    rw [hpq, FreeMonoid.toList_mul, List.take_left, FreeMonoid.ofList_toList]
  have hp_unit' : IsUnit (π (FreeMonoid.ofList (w.toList.take p.toList.length))) := by
    rw [htake]; exact hp_unit
  exact hpref p.toList.length hp_pos (by omega) hp_unit'

/-- Exact minimal invertible piece decomposition `[a, bc²b⁻¹, a, bc³b⁻¹, a, bc²b⁻¹, a]` of the
Section 3 motivating relator `a b c² b⁻¹ a b c³ b⁻¹ a b c² b⁻¹ a` (L687–700). -/
theorem sec3Motivating_minPieces :
    relatorMinPieceList sec3MotivatingRelSet sec3MotivatingRel
        (Set.mem_singleton sec3MotivatingRel) =
      [sec3ExA, sec3PieceBC2, sec3ExA, sec3PieceBC3, sec3ExA, sec3PieceBC2, sec3ExA] := by
  symm
  refine relatorMinPieceList_unique (Set.mem_singleton sec3MotivatingRel) ?_ ?_
  · obtain ⟨ha, hy, hz⟩ := sec3Motivating_isUnit_pieces
    obtain ⟨hb, hbc, hbc2, hbc3⟩ := sec3Motivating_prefixes_not_isUnit
    have hmin_a : FreeMonoid.IsMinimalInvertible
        (SpecialInverseMonoid.mkWord sec3MotivatingRelSet) sec3ExA := by
      refine isMinimalInvertible_of_toList_eq_check _ ha (by decide) fun k hk0 hklt ↦ ?_
      simp [sec3ExA] at hklt
      omega
    have hmin_y : FreeMonoid.IsMinimalInvertible
        (SpecialInverseMonoid.mkWord sec3MotivatingRelSet) sec3PieceBC2 := by
      refine isMinimalInvertible_of_toList_eq_check _ hy (by decide) fun k hk0 hklt ↦ ?_
      simp [sec3PieceBC2, sec3ExB, sec3ExC, sec3ExBInv] at hklt
      interval_cases k
      · exact hb
      · exact hbc
      · exact hbc2
    have hmin_z : FreeMonoid.IsMinimalInvertible
        (SpecialInverseMonoid.mkWord sec3MotivatingRelSet) sec3PieceBC3 := by
      refine isMinimalInvertible_of_toList_eq_check _ hz (by decide) fun k hk0 hklt ↦ ?_
      simp [sec3PieceBC3, sec3ExB, sec3ExC, sec3ExBInv] at hklt
      interval_cases k
      · exact hb
      · exact hbc
      · exact hbc2
      · exact hbc3
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmin_a
    · exact hmin_y
    · exact hmin_a
    · exact hmin_z
    · exact hmin_a
    · exact hmin_y
    · exact hmin_a
  · simp [sec3MotivatingRel, mul_assoc]

private lemma isUnit_star_of_isUnit {M : Type*} [InverseMonoid M] {x : M} (hx : IsUnit x) :
    IsUnit (star x) := by
  rcases hx with ⟨u, rfl⟩
  have hstar_inv : star (↑u⁻¹ : M) = (u : M) :=
    InverseMonoid.star_eq_of_mul_eq_one u.mul_inv
  refine ⟨⟨star (u : M), (u : M), ?_, ?_⟩, rfl⟩
  · have h := congrArg star u.inv_mul
    rwa [star_mul, hstar_inv, star_one] at h
  · have h := congrArg star u.mul_inv
    rwa [star_mul, hstar_inv, star_one] at h

/-- Identity `b c b⁻¹ = (bc³b⁻¹)(bc²b⁻¹)⁻¹` in `SpecialInverseMonoid sec3MotivatingRelSet`
(Section 3, L706–709). -/
theorem sec3Motivating_bcbInv_eq :
    SpecialInverseMonoid.mkWord sec3MotivatingRelSet (sec3ExB * sec3ExC * sec3ExBInv) =
      SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3PieceBC3 *
        star (SpecialInverseMonoid.mkWord sec3MotivatingRelSet sec3PieceBC2) := by
  have hy_unit := sec3Motivating_isUnit_pieces.2.1
  have hz_unit := sec3Motivating_isUnit_pieces.2.2
  have hprod_unit : IsUnit
      (SpecialInverseMonoid.mkWord sec3MotivatingRelSet
        (sec3PieceBC3 * FreeMonoid.wordInv sec3PieceBC2)) := by
    rw [map_mul, SpecialInverseMonoid.mkWord_wordInv]
    exact hz_unit.mul (isUnit_star_of_isUnit hy_unit)
  have hred : redWord (sec3PieceBC3 * FreeMonoid.wordInv sec3PieceBC2) =
      sec3ExB * sec3ExC * sec3ExBInv := by
    apply FreeMonoid.ext
    rw [redWord_def, toList_freeGroupToWord]
    decide
  rw [← SpecialInverseMonoid.mkWord_wordInv, ← map_mul, ← mk_redWord_eq_of_isUnit hprod_unit, hred]

/-- In `FreeGroup (Fin 3)`, the three minimal pieces `x = a`, `y = bc²b⁻¹`, `z = bc³b⁻¹` satisfy
the nontrivial relation `y³ = z²` (`y³ z⁻² = 1`), so `{a, bc²b⁻¹, bc³b⁻¹}` is *not* a free basis
in `FreeGroup (Fin 3)` (Section 3, L716–717). -/
theorem sec3Motivating_pieces_not_free_basis :
    let map3 : Fin 3 → FreeGroup (Fin 3)
      | 0 => FreeMonoid.toFreeGroup sec3ExA
      | 1 => FreeMonoid.toFreeGroup sec3PieceBC2
      | 2 => FreeMonoid.toFreeGroup sec3PieceBC3
    ¬ Function.Injective (FreeGroup.lift map3) := by
  intro map3 hinj
  let w : FreeGroup (Fin 3) := FreeGroup.of 1 ^ 3 * (FreeGroup.of 2 ^ 2)⁻¹
  have hw_map : FreeGroup.lift map3 w = 1 := by
    have hpow : FreeMonoid.toFreeGroup sec3PieceBC2 ^ 3 =
        FreeMonoid.toFreeGroup sec3PieceBC3 ^ 2 := by
      apply FreeGroup.toWord_injective
      decide
    simp [w, map3, hpow]
  have hw_ne : w ≠ 1 := by
    intro h
    have hw_word := congrArg FreeGroup.toWord h
    revert hw_word
    decide
  exact hw_ne (hinj (by rw [hw_map, map_one]))

end Papers.arxiv_2103_02995
end
