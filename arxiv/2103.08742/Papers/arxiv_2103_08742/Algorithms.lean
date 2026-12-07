module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Charles Johnson, "The
   Complexity of Checking Partial Total Positivity", arXiv:2103.08742 (v2),
   https://arxiv.org/abs/2103.08742. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08742.Defs
public import Mathlib.Data.Finset.Order
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 4: Algorithms for Checking Partial Total Positivity

Formalizes Section 4 (*Algorithms for Checking Partial TP*) of Daniel Carter and Charles Johnson,
*The Complexity of Checking Partial Total Positivity* (`arXiv:2103.08742v2`, lines 106–143):

1. **Row deletion $M_i$, column deletion $M^j$, and order-embedding factorization**:
   `deleteRow M i`, `deleteCol M j`, `factorOrderEmb`, `factorAvoidingOrderEmb`, and
   `existsUnique_trans_succAboveOrderEmb`.
2. **Theorem 2 (`isPartialTP_iff_deleteRow_and_deleteCol`) and single unspecified entry**:
   If `M i j = none`, then `IsPartialTP M` holds iff both `deleteRow M i` and `deleteCol M j` are
   partial TP, specializing to `isPartialTP_iff_single_unspecified`.
3. **Generalization to hereditary matrix properties, partial SSR, partial WSR, and partial TN**:
   `IsHereditaryMatrixProperty`, `IsPartialProperty`,
   `isPartialProperty_iff_deleteRow_and_deleteCol`, `isPartialSSR_iff_deleteRow_and_deleteCol`,
   `isPartialWSR_iff_deleteRow_and_deleteCol`, and `isPartialTN_iff_deleteRow_and_deleteCol`.
4. **Recursive splitting bounds, $O(2^x n^3)$ logarithmic bound, and Chu–Vandermonde minor count**:
   `numUnspecified`, `maxLeafSubproblems`, `two_pow_le_pow_of_le_mul_log`,
   `two_pow_mul_cube_le_pow_add_three`, `card_specifiedMinorSubsetsOfOrder_le`,
   `sum_choose_mul_choose_Icc_min`, and `choose_add_sub_one_le_two_pow`.
5. **Maximal bicliques, Theorem 3 (`isPartialTP_iff_forall_isMaximalBiclique`), and vertex
   deletion**:
   `IsMaximalBiclique`, `exists_isMaximalBiclique_superset`, `bicliqueSubmatrix`, Theorem 3,
   vertex-deletion decomposition, and the $3 \times 2$ sharpness counterexample
   `maxBicliqueUnionCounterexample`.
-/

public section

namespace Papers.arxiv_2103_08742

open Matrix Finset

/-! ### 1. Row Deletion $M_i$, Column Deletion $M^j$, and Order-Embedding Factorization -/

section RowColDeletion

variable {m n k : ℕ} {R : Type*}

/-- The partial matrix $M_i$ formed by removing row $i$ from `M`. -/
def deleteRow (M : PartialMatrix (m + 1) n R) (i : Fin (m + 1)) : PartialMatrix m n R :=
  M.submatrix i.succAbove id

@[simp]
theorem deleteRow_apply (M : PartialMatrix (m + 1) n R) (i : Fin (m + 1)) (a : Fin m) (b : Fin n) :
    deleteRow M i a b = M (i.succAbove a) b := by rfl

/-- The partial matrix $M^j$ formed by removing column $j$ from `M`. -/
def deleteCol (M : PartialMatrix m (n + 1) R) (j : Fin (n + 1)) : PartialMatrix m n R :=
  M.submatrix id j.succAbove

@[simp]
theorem deleteCol_apply (M : PartialMatrix m (n + 1) R) (j : Fin (n + 1)) (a : Fin m) (b : Fin n) :
    deleteCol M j a b = M a (j.succAbove b) := by rfl

/-- Any order embedding `r : Fin k ↪o Fin m` whose values all lie in the range of an order
embedding `e : Fin m' ↪o Fin m` factors through `e` as `r = r'.trans e`. -/
noncomputable def factorOrderEmb {m' : ℕ} (e : Fin m' ↪o Fin m) (r : Fin k ↪o Fin m)
    (hr : ∀ a : Fin k, ∃ x : Fin m', e x = r a) : Fin k ↪o Fin m' where
  toFun a := Classical.choose (hr a)
  inj' a b hab := by
    dsimp at hab; apply r.injective
    rw [← Classical.choose_spec (hr a), ← Classical.choose_spec (hr b), hab]
  map_rel_iff' {a b} := by
    change Classical.choose (hr a) ≤ Classical.choose (hr b) ↔ a ≤ b
    rw [← e.map_rel_iff, Classical.choose_spec (hr a), Classical.choose_spec (hr b), r.map_rel_iff]

@[simp]
theorem factorOrderEmb_apply_eq {m' : ℕ} (e : Fin m' ↪o Fin m) (r : Fin k ↪o Fin m)
    (hr : ∀ a : Fin k, ∃ x : Fin m', e x = r a) (a : Fin k) :
    e (factorOrderEmb e r hr a) = r a := Classical.choose_spec (hr a)

@[simp]
theorem factorOrderEmb_trans {m' : ℕ} (e : Fin m' ↪o Fin m) (r : Fin k ↪o Fin m)
    (hr : ∀ a : Fin k, ∃ x : Fin m', e x = r a) :
    (factorOrderEmb e r hr).trans e = r := by
  ext a; exact congrArg Fin.val (factorOrderEmb_apply_eq e r hr a)

/-- Uniqueness of the factorization `r = r'.trans e` through an order embedding `e`. -/
theorem factorOrderEmb_unique {m' : ℕ} (e : Fin m' ↪o Fin m) (r : Fin k ↪o Fin m)
    (hr : ∀ a : Fin k, ∃ x : Fin m', e x = r a) (r' : Fin k ↪o Fin m') (hr' : r'.trans e = r) :
    r' = factorOrderEmb e r hr := by
  ext a; apply congrArg Fin.val; apply e.injective
  have h1 : e (r' a) = r a := by rw [← hr']; rfl
  rw [h1, factorOrderEmb_apply_eq]

/-- If `r : Fin k ↪o Fin (m + 1)` avoids `i`, then `r` factors uniquely through
`Fin.succAboveOrderEmb i : Fin m ↪o Fin (m + 1)`. -/
noncomputable def factorAvoidingOrderEmb (i : Fin (m + 1)) (r : Fin k ↪o Fin (m + 1))
    (hi : ∀ a : Fin k, r a ≠ i) : Fin k ↪o Fin m :=
  factorOrderEmb (Fin.succAboveOrderEmb i) r (fun a ↦ Fin.exists_succAbove_eq (hi a))

@[simp]
theorem succAbove_factorAvoidingOrderEmb (i : Fin (m + 1)) (r : Fin k ↪o Fin (m + 1))
    (hi : ∀ a : Fin k, r a ≠ i) (a : Fin k) :
    i.succAbove (factorAvoidingOrderEmb i r hi a) = r a :=
  factorOrderEmb_apply_eq (Fin.succAboveOrderEmb i) r _ a

@[simp]
theorem factorAvoidingOrderEmb_trans (i : Fin (m + 1)) (r : Fin k ↪o Fin (m + 1))
    (hi : ∀ a : Fin k, r a ≠ i) :
    (factorAvoidingOrderEmb i r hi).trans (Fin.succAboveOrderEmb i) = r :=
  factorOrderEmb_trans (Fin.succAboveOrderEmb i) r _

/-- Existence and uniqueness of `r' : Fin k ↪o Fin m` with
`r'.trans (Fin.succAboveOrderEmb i) = r` when `i ∉ Set.range r`. -/
theorem existsUnique_trans_succAboveOrderEmb (i : Fin (m + 1)) (r : Fin k ↪o Fin (m + 1))
    (hi : i ∉ Set.range r) :
    ∃! r' : Fin k ↪o Fin m, r'.trans (Fin.succAboveOrderEmb i) = r := by
  have hne : ∀ a : Fin k, r a ≠ i := fun a ha ↦ hi ⟨a, ha⟩
  refine ⟨factorAvoidingOrderEmb i r hne, factorAvoidingOrderEmb_trans i r hne, fun r' hr' ↦ ?_⟩
  exact factorOrderEmb_unique (Fin.succAboveOrderEmb i) r _ r' hr'

@[simp]
theorem isSpecifiedSubmatrix_deleteRow_iff {k' : ℕ} (M : PartialMatrix (m + 1) n R)
    (i : Fin (m + 1)) (r : Fin k ↪o Fin m) (c : Fin k' ↪o Fin n) :
    IsSpecifiedSubmatrix (deleteRow M i) r c ↔
      IsSpecifiedSubmatrix M (r.trans (Fin.succAboveOrderEmb i)) c := Iff.rfl

@[simp]
theorem isSpecifiedSubmatrix_deleteCol_iff {k' : ℕ} (M : PartialMatrix m (n + 1) R)
    (j : Fin (n + 1)) (r : Fin k ↪o Fin m) (c : Fin k' ↪o Fin n) :
    IsSpecifiedSubmatrix (deleteCol M j) r c ↔
      IsSpecifiedSubmatrix M r (c.trans (Fin.succAboveOrderEmb j)) := Iff.rfl

@[simp]
theorem extractSpecifiedSubmatrix_deleteRow [Zero R] {k' : ℕ} (M : PartialMatrix (m + 1) n R)
    (i : Fin (m + 1)) (r : Fin k ↪o Fin m) (c : Fin k' ↪o Fin n) :
    extractSpecifiedSubmatrix (deleteRow M i) r c =
      extractSpecifiedSubmatrix M (r.trans (Fin.succAboveOrderEmb i)) c := by rfl

@[simp]
theorem extractSpecifiedSubmatrix_deleteCol [Zero R] {k' : ℕ} (M : PartialMatrix m (n + 1) R)
    (j : Fin (n + 1)) (r : Fin k ↪o Fin m) (c : Fin k' ↪o Fin n) :
    extractSpecifiedSubmatrix (deleteCol M j) r c =
      extractSpecifiedSubmatrix M r (c.trans (Fin.succAboveOrderEmb j)) := by rfl

@[simp]
theorem specifiedMinor_deleteRow [CommRing R] (M : PartialMatrix (m + 1) n R)
    (i : Fin (m + 1)) (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n) :
    specifiedMinor (deleteRow M i) r c =
      specifiedMinor M (r.trans (Fin.succAboveOrderEmb i)) c := by rfl

@[simp]
theorem specifiedMinor_deleteCol [CommRing R] (M : PartialMatrix m (n + 1) R)
    (j : Fin (n + 1)) (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n) :
    specifiedMinor (deleteCol M j) r c =
      specifiedMinor M r (c.trans (Fin.succAboveOrderEmb j)) := by rfl

@[simp]
theorem submatrix_extractSpecifiedSubmatrix [Zero R] {m' n' k' : ℕ}
    (M : PartialMatrix m n R) (e₁ : Fin m' ↪o Fin m) (e₂ : Fin n' ↪o Fin n)
    (r : Fin k ↪o Fin m') (c : Fin k' ↪o Fin n') :
    (extractSpecifiedSubmatrix M e₁ e₂).submatrix r c =
      extractSpecifiedSubmatrix M (r.trans e₁) (c.trans e₂) := by rfl

@[simp]
theorem minor_extractSpecifiedSubmatrix [CommRing R] {m' n' : ℕ}
    (M : PartialMatrix m n R) (e₁ : Fin m' ↪o Fin m) (e₂ : Fin n' ↪o Fin n)
    (r : Fin k ↪o Fin m') (c : Fin k ↪o Fin n') :
    minor (extractSpecifiedSubmatrix M e₁ e₂) r c =
      specifiedMinor M (r.trans e₁) (c.trans e₂) := by rfl

end RowColDeletion

/-! ### 2. Hereditary Matrix Properties, Theorem 2, Partial SSR/WSR/TN, and Single Unspecified -/

section HereditaryAndTheorem2

variable {m n : ℕ} {R : Type*}

/-- A square-submatrix property `P : ∀ {k : ℕ}, Matrix (Fin k) (Fin k) R → Prop` induces a
*partial matrix property* `IsPartialProperty P M` holding when every fully specified $k \times k$
submatrix ($k \ge 1$) of `M` satisfies `P`. -/
def IsPartialProperty [Zero R] (P : ∀ ⦃k : ℕ⦄, Matrix (Fin k) (Fin k) R → Prop)
    (M : PartialMatrix m n R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
    IsSpecifiedSubmatrix M r c → P (extractSpecifiedSubmatrix M r c)

/-- Definitional characterization of `IsPartialProperty`. -/
theorem isPartialProperty_def [Zero R] (P : ∀ ⦃k : ℕ⦄, Matrix (Fin k) (Fin k) R → Prop)
    (M : PartialMatrix m n R) :
    IsPartialProperty P M ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
        IsSpecifiedSubmatrix M r c → P (extractSpecifiedSubmatrix M r c) :=
  Iff.rfl

/-- A matrix property `Q : ∀ ⦃m n : ℕ⦄, Matrix (Fin m) (Fin n) R → Prop` is *hereditary* if it is
inherited by all order-embedded submatrices. -/
def IsHereditaryMatrixProperty (Q : ∀ ⦃m n : ℕ⦄, Matrix (Fin m) (Fin n) R → Prop) : Prop :=
  ∀ ⦃m n m' n' : ℕ⦄ (A : Matrix (Fin m) (Fin n) R)
    (r : Fin m' ↪o Fin m) (c : Fin n' ↪o Fin n), Q A → Q (A.submatrix r c)

/-- Definitional characterization of `IsHereditaryMatrixProperty`. -/
theorem isHereditaryMatrixProperty_def (Q : ∀ ⦃m n : ℕ⦄, Matrix (Fin m) (Fin n) R → Prop) :
    IsHereditaryMatrixProperty Q ↔
      ∀ ⦃m n m' n' : ℕ⦄ (A : Matrix (Fin m) (Fin n) R)
        (r : Fin m' ↪o Fin m) (c : Fin n' ↪o Fin n), Q A → Q (A.submatrix r c) :=
  Iff.rfl

/-- If entry `(i, j)` of `M` is unspecified (`M i j = none`), then any fully specified submatrix
`(r, c)` of `M` avoids either row `i` or column `j`. -/
theorem avoid_row_or_col_of_isSpecifiedSubmatrix {k k' : ℕ}
    {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hunspec : M i j = none) {r : Fin k ↪o Fin (m + 1)} {c : Fin k' ↪o Fin (n + 1)}
    (hspec : IsSpecifiedSubmatrix M r c) :
    (∀ a : Fin k, r a ≠ i) ∨ (∀ b : Fin k', c b ≠ j) := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hs := hspec a b; rw [ha, hb, hunspec] at hs; contradiction

/-- **General Hereditary Row/Column Deletion Theorem** (`arXiv:2103.08742v2`, Section 4, line 128):
If `M i j = none`, then `M` satisfies `IsPartialProperty P` if and only if both `deleteRow M i`
($M_i$) and `deleteCol M j` ($M^j$) satisfy `IsPartialProperty P`. -/
theorem isPartialProperty_iff_deleteRow_and_deleteCol [Zero R]
    (P : ∀ ⦃k : ℕ⦄, Matrix (Fin k) (Fin k) R → Prop)
    {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hunspec : M i j = none) :
    IsPartialProperty P M ↔
      IsPartialProperty P (deleteRow M i) ∧ IsPartialProperty P (deleteCol M j) := by
  refine ⟨fun hM ↦ ⟨fun k hk r c hspec ↦ hM hk (r.trans (Fin.succAboveOrderEmb i)) c hspec,
    fun k hk r c hspec ↦ hM hk r (c.trans (Fin.succAboveOrderEmb j)) hspec⟩,
    fun ⟨hrow, hcol⟩ k hk r c hspec ↦ ?_⟩
  rcases avoid_row_or_col_of_isSpecifiedSubmatrix hunspec hspec with hr | hc
  · let r' := factorAvoidingOrderEmb i r hr
    have htrans : r'.trans (Fin.succAboveOrderEmb i) = r := factorAvoidingOrderEmb_trans i r hr
    have hP := hrow hk r' c (by rw [isSpecifiedSubmatrix_deleteRow_iff, htrans]; exact hspec)
    rwa [extractSpecifiedSubmatrix_deleteRow, htrans] at hP
  · let c' := factorAvoidingOrderEmb j c hc
    have htrans : c'.trans (Fin.succAboveOrderEmb j) = c := factorAvoidingOrderEmb_trans j c hc
    have hP := hcol hk r c' (by rw [isSpecifiedSubmatrix_deleteCol_iff, htrans]; exact hspec)
    rwa [extractSpecifiedSubmatrix_deleteCol, htrans] at hP

/-- A hereditary rectangular matrix property `Q` induces a partial matrix property holding when
every fully specified rectangular submatrix (with at least one row and one column) satisfies `Q`. -/
def IsPartialHereditaryProperty [Zero R]
    (Q : ∀ ⦃m n : ℕ⦄, Matrix (Fin m) (Fin n) R → Prop) (M : PartialMatrix m n R) : Prop :=
  ∀ ⦃k k' : ℕ⦄, 1 ≤ k → 1 ≤ k' → ∀ (r : Fin k ↪o Fin m) (c : Fin k' ↪o Fin n),
    IsSpecifiedSubmatrix M r c → Q (extractSpecifiedSubmatrix M r c)

/-- Definitional characterization of `IsPartialHereditaryProperty`. -/
theorem isPartialHereditaryProperty_def [Zero R]
    (Q : ∀ ⦃m n : ℕ⦄, Matrix (Fin m) (Fin n) R → Prop) (M : PartialMatrix m n R) :
    IsPartialHereditaryProperty Q M ↔
      ∀ ⦃k k' : ℕ⦄, 1 ≤ k → 1 ≤ k' → ∀ (r : Fin k ↪o Fin m) (c : Fin k' ↪o Fin n),
        IsSpecifiedSubmatrix M r c → Q (extractSpecifiedSubmatrix M r c) :=
  Iff.rfl

/-- For any hereditary matrix property `Q`, `M` satisfies `IsPartialHereditaryProperty Q` if and
only if both `deleteRow M i` and `deleteCol M j` do whenever `M i j = none`. -/
theorem isPartialHereditaryProperty_iff_deleteRow_and_deleteCol [Zero R]
    (Q : ∀ ⦃m n : ℕ⦄, Matrix (Fin m) (Fin n) R → Prop)
    {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hunspec : M i j = none) :
    IsPartialHereditaryProperty Q M ↔
      IsPartialHereditaryProperty Q (deleteRow M i) ∧
        IsPartialHereditaryProperty Q (deleteCol M j) := by
  refine ⟨fun hM ↦
    ⟨fun k k' hk hk' r c hspec ↦ hM hk hk' (r.trans (Fin.succAboveOrderEmb i)) c hspec,
     fun k k' hk hk' r c hspec ↦ hM hk hk' r (c.trans (Fin.succAboveOrderEmb j)) hspec⟩,
    fun ⟨hrow, hcol⟩ k k' hk hk' r c hspec ↦ ?_⟩
  rcases avoid_row_or_col_of_isSpecifiedSubmatrix hunspec hspec with hr | hc
  · let r' := factorAvoidingOrderEmb i r hr
    have htrans : r'.trans (Fin.succAboveOrderEmb i) = r := factorAvoidingOrderEmb_trans i r hr
    have hQ := hrow hk hk' r' c (by rw [isSpecifiedSubmatrix_deleteRow_iff, htrans]; exact hspec)
    rwa [extractSpecifiedSubmatrix_deleteRow, htrans] at hQ
  · let c' := factorAvoidingOrderEmb j c hc
    have htrans : c'.trans (Fin.succAboveOrderEmb j) = c := factorAvoidingOrderEmb_trans j c hc
    have hQ := hcol hk hk' r c' (by rw [isSpecifiedSubmatrix_deleteCol_iff, htrans]; exact hspec)
    rwa [extractSpecifiedSubmatrix_deleteCol, htrans] at hQ

/-- For any hereditary matrix property `Q`, admitting a `Q`-completion `A` implies that every fully
specified rectangular submatrix of `M` satisfies `Q`. -/
theorem IsHereditaryMatrixProperty.isPartialHereditaryProperty_of_isCompletion [Zero R]
    {Q : ∀ ⦃m n : ℕ⦄, Matrix (Fin m) (Fin n) R → Prop}
    (hQ : IsHereditaryMatrixProperty Q) {M : PartialMatrix m n R} {A : Matrix (Fin m) (Fin n) R}
    (hcomp : IsCompletion M A) (hA : Q A) :
    IsPartialHereditaryProperty Q M := by
  intro k k' _ _ r c hspec
  rw [hcomp.extractSpecifiedSubmatrix_eq hspec]
  exact hQ A r c hA

/-- For any hereditary matrix property `Q`, admitting a `Q`-completion `A` implies that `M`
satisfies the square-submatrix partial property `IsPartialProperty (fun ⦃k⦄ B ↦ Q B) M`. -/
theorem IsHereditaryMatrixProperty.isPartialProperty_of_isCompletion [Zero R]
    {Q : ∀ ⦃m n : ℕ⦄, Matrix (Fin m) (Fin n) R → Prop}
    (hQ : IsHereditaryMatrixProperty Q) {M : PartialMatrix m n R} {A : Matrix (Fin m) (Fin n) R}
    (hcomp : IsCompletion M A) (hA : Q A) :
    IsPartialProperty (fun ⦃_⦄ B ↦ Q B) M :=
  fun _ hk r c hspec ↦ hQ.isPartialHereditaryProperty_of_isCompletion hcomp hA hk hk r c hspec

/-- Total positivity is a hereditary matrix property. -/
theorem isHereditaryMatrixProperty_isTotallyPositive [CommRing R] [PartialOrder R] :
    IsHereditaryMatrixProperty (fun ⦃_ _⦄ (A : Matrix _ _ R) ↦ IsTotallyPositive A) :=
  fun _ _ _ _ _ r c hA ↦ hA.submatrix r c

/-- Total nonnegativity is a hereditary matrix property. -/
theorem isHereditaryMatrixProperty_isTotallyNonnegative [CommRing R] [PartialOrder R] :
    IsHereditaryMatrixProperty (fun ⦃_ _⦄ (A : Matrix _ _ R) ↦ IsTotallyNonnegative A) :=
  fun _ _ _ _ _ r c hA ↦ hA.submatrix r c

/-- A partial matrix is partial TP iff every fully specified rectangular submatrix is TP. -/
theorem isPartialTP_iff_isPartialHereditaryProperty [CommRing R] [PartialOrder R]
    (M : PartialMatrix m n R) :
    IsPartialTP M ↔
      IsPartialHereditaryProperty (fun ⦃_ _⦄ (A : Matrix _ _ R) ↦ IsTotallyPositive A) M := by
  refine ⟨fun hM k k' _ _ r c hspec j hj r' c' ↦ ?_,
    fun hM k hk r c hspec ↦ ?_⟩
  · have hsub := hM hj (r'.trans r) (c'.trans c) (fun a b ↦ hspec (r' a) (c' b))
    rw [← minor_extractSpecifiedSubmatrix M r c r' c'] at hsub
    exact hsub
  · have htp := hM hk hk r c hspec
    simpa [minor_def, specifiedMinor_def] using
      htp hk (OrderIso.refl (Fin k)).toOrderEmbedding (OrderIso.refl (Fin k)).toOrderEmbedding

/-- **Theorem 2** (`arXiv:2103.08742v2`, Section 4, lines 113–118):
If a partial matrix `M` has an unspecified entry at the `(i, j)` position (`M i j = none`), then
`M` is partial TP if and only if the two partial matrices `deleteRow M i` ($M_i$) and
`deleteCol M j` ($M^j$) are partial TP. -/
theorem isPartialTP_iff_deleteRow_and_deleteCol [CommRing R] [PartialOrder R]
    {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hunspec : M i j = none) :
    IsPartialTP M ↔ IsPartialTP (deleteRow M i) ∧ IsPartialTP (deleteCol M j) :=
  isPartialProperty_iff_deleteRow_and_deleteCol (fun _ A ↦ 0 < A.det) hunspec

/-- **Partial TN Row/Column Deletion Theorem** (`arXiv:2103.08742v2`, Section 4, line 128):
If `M i j = none`, then `M` is partial TN if and only if both `deleteRow M i` and `deleteCol M j`
are partial TN. -/
theorem isPartialTN_iff_deleteRow_and_deleteCol [CommRing R] [PartialOrder R]
    {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hunspec : M i j = none) :
    IsPartialTN M ↔ IsPartialTN (deleteRow M i) ∧ IsPartialTN (deleteCol M j) :=
  isPartialProperty_iff_deleteRow_and_deleteCol (fun _ A ↦ 0 ≤ A.det) hunspec

/-- **Partial SSR Row/Column Deletion Theorem** (`arXiv:2103.08742v2`, Section 4, line 128):
For any sign signature `e : ℕ → ℤ`, if `M i j = none`, then `M` is partial SSR with signature `e`
if and only if both `deleteRow M i` and `deleteCol M j` are partial SSR with signature `e`. -/
theorem isPartialSSR_iff_deleteRow_and_deleteCol [CommRing R] [PartialOrder R]
    (e : ℕ → ℤ) {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hunspec : M i j = none) :
    IsPartialSSR e M ↔ IsPartialSSR e (deleteRow M i) ∧ IsPartialSSR e (deleteCol M j) :=
  isPartialProperty_iff_deleteRow_and_deleteCol (fun k A ↦ 0 < (e k : R) * A.det) hunspec

/-- **Partial WSR Row/Column Deletion Theorem** (`arXiv:2103.08742v2`, Section 4, line 128):
For any sign signature `e : ℕ → ℤ`, if `M i j = none`, then `M` is partial WSR with signature `e`
if and only if both `deleteRow M i` and `deleteCol M j` are partial WSR with signature `e`. -/
theorem isPartialWSR_iff_deleteRow_and_deleteCol [CommRing R] [PartialOrder R]
    (e : ℕ → ℤ) {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hunspec : M i j = none) :
    IsPartialWSR e M ↔ IsPartialWSR e (deleteRow M i) ∧ IsPartialWSR e (deleteCol M j) :=
  isPartialProperty_iff_deleteRow_and_deleteCol (fun k A ↦ 0 ≤ (e k : R) * A.det) hunspec

/-- Conventional matrix extracted from `deleteRow M i` by unwrapping specified entries. -/
def extractDeletedRow [Zero R] (M : PartialMatrix (m + 1) n R) (i : Fin (m + 1)) :
    Matrix (Fin m) (Fin n) R := Matrix.of fun a b ↦ (deleteRow M i a b).getD 0

/-- Conventional matrix extracted from `deleteCol M j` by unwrapping specified entries. -/
def extractDeletedCol [Zero R] (M : PartialMatrix m (n + 1) R) (j : Fin (n + 1)) :
    Matrix (Fin m) (Fin n) R := Matrix.of fun a b ↦ (deleteCol M j a b).getD 0

/-- If `(i, j)` is the only possibly unspecified entry of `M`, then every entry of `deleteRow M i`
is specified, so `deleteRow M i = toPartialMatrix (extractDeletedRow M i)`. -/
theorem deleteRow_eq_toPartialMatrix_of_unique_unspecified [Zero R]
    {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hother : ∀ i' j', (i', j') ≠ (i, j) → (M i' j').isSome = true) :
    deleteRow M i = toPartialMatrix (extractDeletedRow M i) := by
  ext a b
  have hs := hother (i.succAbove a) b (fun h ↦ Fin.succAbove_ne i a (Prod.mk.inj h).1)
  rcases hM : M (i.succAbove a) b with _ | x <;> simp_all [extractDeletedRow, deleteRow]

/-- If `(i, j)` is the only possibly unspecified entry of `M`, then every entry of `deleteCol M j`
is specified, so `deleteCol M j = toPartialMatrix (extractDeletedCol M j)`. -/
theorem deleteCol_eq_toPartialMatrix_of_unique_unspecified [Zero R]
    {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hother : ∀ i' j', (i', j') ≠ (i, j) → (M i' j').isSome = true) :
    deleteCol M j = toPartialMatrix (extractDeletedCol M j) := by
  ext a b
  have hs := hother a (j.succAbove b) (fun h ↦ Fin.succAbove_ne j b (Prod.mk.inj h).2)
  rcases hM : M a (j.succAbove b) with _ | x <;> simp_all [extractDeletedCol, deleteCol]

/-- **Single-Unspecified-Entry Partial TP Criterion** (`arXiv:2103.08742v2`, Section 4,
lines 109–110): If `M` has a unique unspecified entry at `(i, j)`, then `M` is partial TP if and
only if the two conventional matrices `extractDeletedRow M i` ($M_i$) and
`extractDeletedCol M j` ($M^j$) are totally positive. -/
theorem isPartialTP_iff_single_unspecified [CommRing R] [PartialOrder R]
    {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hunspec : M i j = none) (hother : ∀ i' j', (i', j') ≠ (i, j) → (M i' j').isSome = true) :
    IsPartialTP M ↔
      IsTotallyPositive (extractDeletedRow M i) ∧ IsTotallyPositive (extractDeletedCol M j) := by
  rw [isPartialTP_iff_deleteRow_and_deleteCol hunspec,
    deleteRow_eq_toPartialMatrix_of_unique_unspecified hother,
    deleteCol_eq_toPartialMatrix_of_unique_unspecified hother,
    isPartialTP_toPartialMatrix_iff, isPartialTP_toPartialMatrix_iff]

end HereditaryAndTheorem2

/-! ### 3. Recursive Algorithm Complexity, $O(2^x n^3)$ Bound, and Chu–Vandermonde Minor Count -/

section ComplexityAndMinorCount

variable {m n : ℕ} {R : Type*}

/-- The Finset of unspecified entry coordinates `(i, j)` of a partial matrix `M`. -/
def unspecifiedEntries (M : PartialMatrix m n R) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p ↦ (M p.1 p.2).isNone

/-- The number $x$ of unspecified entries in a partial matrix `M`. -/
def numUnspecified (M : PartialMatrix m n R) : ℕ := #(unspecifiedEntries M)

@[simp]
theorem mem_unspecifiedEntries_iff (M : PartialMatrix m n R) (p : Fin m × Fin n) :
    p ∈ unspecifiedEntries M ↔ (M p.1 p.2).isNone = true := by simp [unspecifiedEntries]

/-- Definitional card-of-filter formula for `numUnspecified`. -/
theorem numUnspecified_eq_card_filter (M : PartialMatrix m n R) :
    numUnspecified M = #(Finset.univ.filter fun p : Fin m × Fin n ↦ (M p.1 p.2).isNone) := by
  rw [numUnspecified, unspecifiedEntries]

/-- A partial matrix `M` has `numUnspecified M = 0` iff every entry of `M` is specified. -/
theorem numUnspecified_eq_zero_iff (M : PartialMatrix m n R) :
    numUnspecified M = 0 ↔ ∀ i j, (M i j).isSome = true := by
  rw [numUnspecified, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h i j ↦ ?_, fun h p hp ↦ ?_⟩
  · have hp := h (i, j); rw [mem_unspecifiedEntries_iff] at hp; rcases hM : M i j <;> simp_all
  · rw [mem_unspecifiedEntries_iff] at hp; have := h p.1 p.2; rcases hM : M p.1 p.2 <;> simp_all

/-- Deleting row `i` at an unspecified entry `M i j = none` reduces the number of unspecified
entries by at least `1`. -/
theorem numUnspecified_deleteRow_add_one_le
    {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hunspec : M i j = none) :
    numUnspecified (deleteRow M i) + 1 ≤ numUnspecified M := by
  let emb : Fin m × Fin (n + 1) ↪ Fin (m + 1) × Fin (n + 1) :=
    ⟨fun p ↦ (i.succAbove p.1, p.2), fun p q hpq ↦
      Prod.ext (Fin.succAbove_right_injective (Prod.mk.inj hpq).1) (Prod.mk.inj hpq).2⟩
  have hnotmem : (i, j) ∉ (unspecifiedEntries (deleteRow M i)).map emb := by
    simp only [Finset.mem_map, not_exists, not_and]
    exact fun p _ hp ↦ Fin.succAbove_ne i p.1 (Prod.mk.inj hp).1
  have hsub : insert (i, j) ((unspecifiedEntries (deleteRow M i)).map emb) ⊆
      unspecifiedEntries M := by
    intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq
    · simp [hunspec]
    · rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
      rw [mem_unspecifiedEntries_iff] at hp ⊢; exact hp
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hnotmem, Finset.card_map] at hcard

/-- Deleting column `j` at an unspecified entry `M i j = none` reduces the number of unspecified
entries by at least `1`. -/
theorem numUnspecified_deleteCol_add_one_le
    {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hunspec : M i j = none) :
    numUnspecified (deleteCol M j) + 1 ≤ numUnspecified M := by
  let emb : Fin (m + 1) × Fin n ↪ Fin (m + 1) × Fin (n + 1) :=
    ⟨fun p ↦ (p.1, j.succAbove p.2), fun p q hpq ↦
      Prod.ext (Prod.mk.inj hpq).1 (Fin.succAbove_right_injective (Prod.mk.inj hpq).2)⟩
  have hnotmem : (i, j) ∉ (unspecifiedEntries (deleteCol M j)).map emb := by
    simp only [Finset.mem_map, not_exists, not_and]
    exact fun p _ hp ↦ Fin.succAbove_ne j p.2 (Prod.mk.inj hp).2
  have hsub : insert (i, j) ((unspecifiedEntries (deleteCol M j)).map emb) ⊆
      unspecifiedEntries M := by
    intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq
    · simp [hunspec]
    · rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
      rw [mem_unspecifiedEntries_iff] at hp ⊢; exact hp
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hnotmem, Finset.card_map] at hcard

/-- Worst-case upper bound $2^x$ on the number of leaf subproblems generated by the recursive
partial-TP checking algorithm on a partial matrix with at most $x$ unspecified entries. -/
def maxLeafSubproblems (x : ℕ) : ℕ := 2 ^ x

/-- Each recursive split into two subproblems with $x_1 < x$ and $x_2 < x$ unspecified entries
respectively generates at most $2^{x_1} + 2^{x_2} \le 2^x$ leaf subproblems. -/
theorem maxLeafSubproblems_split_le {x x₁ x₂ : ℕ} (hx₁ : x₁ < x) (hx₂ : x₂ < x) :
    maxLeafSubproblems x₁ + maxLeafSubproblems x₂ ≤ maxLeafSubproblems x := by
  dsimp [maxLeafSubproblems]
  rcases x with _ | x
  · omega
  · have h1 : 2 ^ x₁ ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ x₂ ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ]; omega

/-- Concrete recursive step bound for a partial matrix `M` with `numUnspecified M ≤ x` split at
`M i j = none`. -/
theorem maxLeafSubproblems_deleteRow_add_deleteCol_le
    {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hunspec : M i j = none) {x : ℕ} (hx : numUnspecified M ≤ x) :
    maxLeafSubproblems (numUnspecified (deleteRow M i)) +
      maxLeafSubproblems (numUnspecified (deleteCol M j)) ≤ maxLeafSubproblems x := by
  have h1 := numUnspecified_deleteRow_add_one_le hunspec
  have h2 := numUnspecified_deleteCol_add_one_le hunspec
  exact maxLeafSubproblems_split_le (by omega) (by omega)

/-- **Logarithmic Unspecified-Entry Polynomial Subproblem Bound** (`arXiv:2103.08742v2`, Section 4,
line 126): If $x \le c \lfloor \log_2 n \rfloor$ with $1 \le n$, then $2^x \le n^c$ and
$2^x n^3 \le n^{c + 3}$. -/
theorem two_pow_le_pow_of_le_mul_log {x c n : ℕ} (hn : 1 ≤ n) (hx : x ≤ c * Nat.log 2 n) :
    2 ^ x ≤ n ^ c := by
  calc
    2 ^ x ≤ 2 ^ (c * Nat.log 2 n) := Nat.pow_le_pow_right (by decide) hx
    _ = (2 ^ Nat.log 2 n) ^ c := by rw [mul_comm, pow_mul]
    _ ≤ n ^ c := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) c

theorem two_pow_mul_cube_le_pow_add_three {x c n : ℕ} (hn : 1 ≤ n) (hx : x ≤ c * Nat.log 2 n) :
    2 ^ x * n ^ 3 ≤ n ^ (c + 3) := by
  rw [pow_add]; exact Nat.mul_le_mul_right (n ^ 3) (two_pow_le_pow_of_le_mul_log hn hx)

/-- The Finset of fully specified $k \times k$ minor index pairs `(I, J)` of `M`, represented as
pairs of $k$-element subsets `I : Finset (Fin m)` and `J : Finset (Fin n)` forming a biclique in
`patternGraph M`. -/
def specifiedMinorSubsetsOfOrder (M : PartialMatrix m n R) (k : ℕ) :
    Finset (Finset (Fin m) × Finset (Fin n)) :=
  (Finset.univ.powersetCard k ×ˢ Finset.univ.powersetCard k).filter fun p ↦
    ∀ i ∈ p.1, ∀ j ∈ p.2, (M i j).isSome = true

private lemma isBiclique_def (G : BipartiteGraph m n) (I : Finset (Fin m)) (J : Finset (Fin n)) :
    IsBiclique G I J ↔ ∀ i ∈ I, ∀ j ∈ J, G i j = true := Iff.rfl

@[simp]
theorem mem_specifiedMinorSubsetsOfOrder_iff (M : PartialMatrix m n R) (k : ℕ)
    (p : Finset (Fin m) × Finset (Fin n)) :
    p ∈ specifiedMinorSubsetsOfOrder M k ↔
      #p.1 = k ∧ #p.2 = k ∧ IsBiclique (patternGraph M) p.1 p.2 := by
  rw [isBiclique_def]
  simp [specifiedMinorSubsetsOfOrder, and_assoc]

/-- For each minor order $k$, an $m \times n$ partial matrix `M` has at most
$\binom{m}{k}\binom{n}{k}$ specified $k \times k$ minors. -/
theorem card_specifiedMinorSubsetsOfOrder_le (M : PartialMatrix m n R) (k : ℕ) :
    #(specifiedMinorSubsetsOfOrder M k) ≤ m.choose k * n.choose k := by
  calc
    #(specifiedMinorSubsetsOfOrder M k)
      ≤ #(Finset.univ.powersetCard k ×ˢ (Finset.univ : Finset (Fin n)).powersetCard k) :=
      Finset.card_filter_le _ _
    _ = m.choose k * n.choose k := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_fin, Finset.card_fin]

/-- **Chu–Vandermonde Minor-Count Identity** (`arXiv:2103.08742v2`, Section 4, line 126):
$\sum_{k=1}^{\min(m,n)} \binom{m}{k}\binom{n}{k} = \binom{m+n}{n} - 1$. -/
theorem sum_choose_mul_choose_Icc_min (m n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (min m n), m.choose k * n.choose k = (m + n).choose n - 1 := by
  have hvan : (m + n).choose n =
      ∑ p ∈ Finset.antidiagonal n, m.choose p.1 * n.choose p.2 := Nat.add_choose_eq m n n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ m.choose i * n.choose j) n] at hvan
  have hsymm : ∀ k ∈ Finset.range (n + 1),
      m.choose k * n.choose (n - k) = m.choose k * n.choose k := by
    intro k hk; rw [Finset.mem_range, Nat.lt_succ_iff] at hk; rw [Nat.choose_symm hk]
  rw [Finset.sum_congr rfl hsymm] at hvan
  have hmin : ∑ k ∈ Finset.range (n + 1), m.choose k * n.choose k =
      ∑ k ∈ Finset.range (min m n + 1), m.choose k * n.choose k := by
    symm; refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
    · rw [Finset.mem_range] at hk ⊢; omega
    · rw [Finset.mem_range] at hk hnot; simp [Nat.choose_eq_zero_of_lt (by omega : m < k)]
  rw [hmin] at hvan
  have hsplit : ∑ k ∈ Finset.range (min m n + 1), m.choose k * n.choose k =
      m.choose 0 * n.choose 0 + ∑ k ∈ Finset.Icc 1 (min m n), m.choose k * n.choose k := by
    have heq : Finset.range (min m n + 1) = insert 0 (Finset.Icc 1 (min m n)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [heq, Finset.sum_insert]; simp
  rw [hsplit, Nat.choose_zero_right, Nat.choose_zero_right, mul_one] at hvan; omega

/-- The total number of specified square minors of `M` across all orders $1 \le k \le \min(m, n)$ is
at most $\binom{m+n}{n} - 1 \le 2^{m+n}$ (`arXiv:2103.08742v2`, Section 4, line 126). -/
theorem sum_card_specifiedMinorSubsetsOfOrder_le (M : PartialMatrix m n R) :
    ∑ k ∈ Finset.Icc 1 (min m n), #(specifiedMinorSubsetsOfOrder M k) ≤ (m + n).choose n - 1 := by
  rw [← sum_choose_mul_choose_Icc_min m n]
  exact Finset.sum_le_sum fun k _ ↦ card_specifiedMinorSubsetsOfOrder_le M k

theorem choose_add_sub_one_le_two_pow (m n : ℕ) :
    (m + n).choose n - 1 ≤ 2 ^ (m + n) :=
  le_trans (Nat.sub_le _ 1) (Nat.choose_le_two_pow (m + n) n)

end ComplexityAndMinorCount

/-! ### 4. Maximal Bicliques, Theorem 3, and Vertex-Deletion Biclique Decomposition -/

section MaximalBicliquesAndTheorem3

variable {m n : ℕ} {R : Type*}

/-- A biclique `(I, J)` of a bipartite graph `G : BipartiteGraph m n` is a *maximal biclique* if it
is not a proper subgraph of any larger biclique `(I', J')` of `G` (`arXiv:2103.08742v2`, Section 4,
line 130). -/
def IsMaximalBiclique (G : BipartiteGraph m n) (I : Finset (Fin m)) (J : Finset (Fin n)) : Prop :=
  IsBiclique G I J ∧
    ∀ (I' : Finset (Fin m)) (J' : Finset (Fin n)),
      IsBiclique G I' J' → I ⊆ I' → J ⊆ J' → I = I' ∧ J = J'

private lemma exists_isMaximalBiclique_superset_aux (G : BipartiteGraph m n) :
    ∀ (d : ℕ) (I₀ : Finset (Fin m)) (J₀ : Finset (Fin n)),
      IsBiclique G I₀ J₀ → (m + n) - (#I₀ + #J₀) ≤ d →
      ∃ I J, IsMaximalBiclique G I J ∧ I₀ ⊆ I ∧ J₀ ⊆ J
  | 0, I₀, J₀, h₀, hd => by
    refine ⟨I₀, J₀, ⟨h₀, fun I' J' _ hI hJ ↦ ?_⟩, Subset.rfl, Subset.rfl⟩
    have hcardI : #I' ≤ m := by simpa using Finset.card_le_univ I'
    have hcardJ : #J' ≤ n := by simpa using Finset.card_le_univ J'
    have hleI : #I₀ ≤ #I' := Finset.card_le_card hI
    have hleJ : #J₀ ≤ #J' := Finset.card_le_card hJ
    exact ⟨Finset.eq_of_subset_of_card_le hI (by omega),
      Finset.eq_of_subset_of_card_le hJ (by omega)⟩
  | d + 1, I₀, J₀, h₀, hd => by
    by_cases hmax : IsMaximalBiclique G I₀ J₀
    · exact ⟨I₀, J₀, hmax, Subset.rfl, Subset.rfl⟩
    · simp only [IsMaximalBiclique, h₀, true_and, not_forall, not_and] at hmax
      rcases hmax with ⟨I', J', hbic', hsubI, hsubJ, hne⟩
      have _hcardI : #I' ≤ m := by simpa using Finset.card_le_univ I'
      have _hcardJ : #J' ≤ n := by simpa using Finset.card_le_univ J'
      have hleI : #I₀ ≤ #I' := Finset.card_le_card hsubI
      have hleJ : #J₀ ≤ #J' := Finset.card_le_card hsubJ
      have hlt : #I₀ + #J₀ < #I' + #J' := by
        by_contra hnot
        exact hne (Finset.eq_of_subset_of_card_le hsubI (by omega))
          (Finset.eq_of_subset_of_card_le hsubJ (by omega))
      rcases exists_isMaximalBiclique_superset_aux G d I' J' hbic' (by omega) with
        ⟨I, J, hmaxIJ, hI'I, hJ'J⟩
      exact ⟨I, J, hmaxIJ, Subset.trans hsubI hI'I, Subset.trans hsubJ hJ'J⟩

/-- Every biclique `(I₀, J₀)` of a finite bipartite graph `G : BipartiteGraph m n` is contained in
some maximal biclique `(I, J)` of `G`. -/
theorem exists_isMaximalBiclique_superset {G : BipartiteGraph m n}
    {I₀ : Finset (Fin m)} {J₀ : Finset (Fin n)} (h₀ : IsBiclique G I₀ J₀) :
    ∃ I J, IsMaximalBiclique G I J ∧ I₀ ⊆ I ∧ J₀ ⊆ J :=
  exists_isMaximalBiclique_superset_aux G ((m + n) - (#I₀ + #J₀)) I₀ J₀ h₀ le_rfl

/-- The `#I × #J` conventional submatrix of a partial matrix `M` corresponding to a vertex subset
pair `(I, J)` via their canonical strictly increasing enumerations `I.orderEmbOfFin rfl` and
`J.orderEmbOfFin rfl`. -/
def bicliqueSubmatrix [Zero R] (M : PartialMatrix m n R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : Matrix (Fin #I) (Fin #J) R :=
  extractSpecifiedSubmatrix M (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)

/-- A pair `(I, J)` is a biclique of `patternGraph M` if and only if the submatrix of `M` on
`(I.orderEmbOfFin rfl, J.orderEmbOfFin rfl)` is fully specified. -/
theorem isBiclique_patternGraph_iff_isSpecifiedSubmatrix (M : PartialMatrix m n R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    IsBiclique (patternGraph M) I J ↔
      IsSpecifiedSubmatrix M (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl) := by
  refine ⟨fun h a b ↦ h _ (Finset.orderEmbOfFin_mem I rfl a) _ (Finset.orderEmbOfFin_mem J rfl b),
    fun h i hi j hj ↦ ?_⟩
  have hi' : i ∈ Set.range (I.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
  have hj' : j ∈ Set.range (J.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hj
  rcases hi' with ⟨a, rfl⟩; rcases hj' with ⟨b, rfl⟩; exact h a b

/-- Every order embedding `r : Fin k ↪o Fin m` whose values all belong to `I : Finset (Fin m)`
factors through `I.orderEmbOfFin rfl : Fin #I ↪o Fin m`. -/
noncomputable def factorThroughFinset {k : ℕ} (I : Finset (Fin m)) (r : Fin k ↪o Fin m)
    (hr : ∀ a : Fin k, r a ∈ I) : Fin k ↪o Fin #I :=
  factorOrderEmb (I.orderEmbOfFin rfl) r fun a ↦ by
    have hmem : r a ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hr a
    exact hmem

@[simp]
theorem factorThroughFinset_trans {k : ℕ} (I : Finset (Fin m)) (r : Fin k ↪o Fin m)
    (hr : ∀ a : Fin k, r a ∈ I) :
    (factorThroughFinset I r hr).trans (I.orderEmbOfFin rfl) = r :=
  factorOrderEmb_trans (I.orderEmbOfFin rfl) r _

/-- **Theorem 3** (`arXiv:2103.08742v2`, Section 4, lines 132–138):
Let $G = \mathrm{patternGraph}\;M$ be the bipartite graph corresponding to a partial matrix $M$.
Then $M$ is partial TP if and only if each of the submatrices `bicliqueSubmatrix M I J`
corresponding to the maximal bicliques `(I, J)` of $G$ is totally positive. -/
theorem isPartialTP_iff_forall_isMaximalBiclique [CommRing R] [PartialOrder R]
    (M : PartialMatrix m n R) :
    IsPartialTP M ↔
      ∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
        IsMaximalBiclique (patternGraph M) I J → IsTotallyPositive (bicliqueSubmatrix M I J) := by
  refine ⟨fun hM I J hmax k hk r c ↦ ?_, fun hmax k hk r c hspec ↦ ?_⟩
  · rw [bicliqueSubmatrix, minor_extractSpecifiedSubmatrix]
    have hspecIJ := (isBiclique_patternGraph_iff_isSpecifiedSubmatrix M I J).mp hmax.1
    exact hM hk (r.trans (I.orderEmbOfFin rfl)) (c.trans (J.orderEmbOfFin rfl))
      fun a b ↦ hspecIJ (r a) (c b)
  · let I₀ : Finset (Fin m) := Finset.univ.image r
    let J₀ : Finset (Fin n) := Finset.univ.image c
    have hbic₀ : IsBiclique (patternGraph M) I₀ J₀ := by
      intro i hi j hj
      rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hj with ⟨b, _, rfl⟩
      exact hspec a b
    rcases exists_isMaximalBiclique_superset hbic₀ with ⟨I, J, hmaxIJ, hI₀I, hJ₀J⟩
    have hrI : ∀ a : Fin k, r a ∈ I := fun a ↦
      hI₀I (Finset.mem_image_of_mem r (Finset.mem_univ a))
    have hcJ : ∀ b : Fin k, c b ∈ J := fun b ↦
      hJ₀J (Finset.mem_image_of_mem c (Finset.mem_univ b))
    have hTP := hmax I J hmaxIJ hk (factorThroughFinset I r hrI) (factorThroughFinset J c hcJ)
    rwa [bicliqueSubmatrix, minor_extractSpecifiedSubmatrix,
      factorThroughFinset_trans, factorThroughFinset_trans] at hTP

/-- The bipartite graph $G - a_i$ formed by removing left vertex $i \in \mathrm{Fin}\;(m+1)$. -/
def deleteLeft (G : BipartiteGraph (m + 1) n) (i : Fin (m + 1)) : BipartiteGraph m n :=
  G.submatrix i.succAbove id

/-- The bipartite graph $G - b_j$ formed by removing right vertex $j \in \mathrm{Fin}\;(n+1)$. -/
def deleteRight (G : BipartiteGraph m (n + 1)) (j : Fin (n + 1)) : BipartiteGraph m n :=
  G.submatrix id j.succAbove

@[simp]
theorem patternGraph_deleteRow (M : PartialMatrix (m + 1) n R) (i : Fin (m + 1)) :
    patternGraph (deleteRow M i) = deleteLeft (patternGraph M) i := by rfl

@[simp]
theorem patternGraph_deleteCol (M : PartialMatrix m (n + 1) R) (j : Fin (n + 1)) :
    patternGraph (deleteCol M j) = deleteRight (patternGraph M) j := by rfl

/-- Embedding a subset `I₀ : Finset (Fin m)` into `Finset (Fin (m + 1))` via `i.succAbove`. -/
def liftSuccAbove (i : Fin (m + 1)) (I₀ : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  I₀.map ⟨i.succAbove, Fin.succAbove_right_injective⟩

/-- Preimage of `I : Finset (Fin (m + 1))` under `i.succAbove`. -/
def unliftSuccAbove (i : Fin (m + 1)) (I : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun a ↦ i.succAbove a ∈ I

@[simp]
theorem mem_liftSuccAbove_iff (i : Fin (m + 1)) (I₀ : Finset (Fin m)) (x : Fin (m + 1)) :
    x ∈ liftSuccAbove i I₀ ↔ ∃ a ∈ I₀, i.succAbove a = x := by simp [liftSuccAbove]

@[simp]
theorem mem_unliftSuccAbove_iff (i : Fin (m + 1)) (I : Finset (Fin (m + 1))) (a : Fin m) :
    a ∈ unliftSuccAbove i I ↔ i.succAbove a ∈ I := by simp [unliftSuccAbove]

@[simp]
theorem unliftSuccAbove_liftSuccAbove (i : Fin (m + 1)) (I₀ : Finset (Fin m)) :
    unliftSuccAbove i (liftSuccAbove i I₀) = I₀ := by
  ext a; simp [Fin.succAbove_right_injective.eq_iff]

theorem liftSuccAbove_unliftSuccAbove_of_not_mem {i : Fin (m + 1)} {I : Finset (Fin (m + 1))}
    (hi : i ∉ I) : liftSuccAbove i (unliftSuccAbove i I) = I := by
  ext x; simp only [mem_liftSuccAbove_iff, mem_unliftSuccAbove_iff]
  refine ⟨fun ⟨_a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩
  have hne : x ≠ i := fun h ↦ hi (h ▸ hx)
  rcases Fin.exists_succAbove_eq hne with ⟨a, rfl⟩; exact ⟨a, hx, rfl⟩

@[simp]
theorem isBiclique_deleteLeft_iff (G : BipartiteGraph (m + 1) n) (i : Fin (m + 1))
    (I₀ : Finset (Fin m)) (J : Finset (Fin n)) :
    IsBiclique (deleteLeft G i) I₀ J ↔ IsBiclique G (liftSuccAbove i I₀) J := by
  rw [isBiclique_def, isBiclique_def]
  simp [deleteLeft]

@[simp]
theorem isBiclique_deleteRight_iff (G : BipartiteGraph m (n + 1)) (j : Fin (n + 1))
    (I : Finset (Fin m)) (J₀ : Finset (Fin n)) :
    IsBiclique (deleteRight G j) I J₀ ↔ IsBiclique G I (liftSuccAbove j J₀) := by
  rw [isBiclique_def, isBiclique_def]
  simp [deleteRight]

/-- If vertices `i` and `j` do not have an edge in `G` (`G i j = false`), then every maximal
biclique `(I, J)` of `G` projects to a maximal biclique of `deleteLeft G i` ($G - a_i$) or
`deleteRight G j` ($G - b_j$) (`arXiv:2103.08742v2`, Section 4, line 142). -/
theorem isMaximalBiclique_deleteLeft_or_deleteRight_of_isMaximalBiclique
    {G : BipartiteGraph (m + 1) (n + 1)} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hnoedge : G i j = false) {I : Finset (Fin (m + 1))} {J : Finset (Fin (n + 1))}
    (hmax : IsMaximalBiclique G I J) :
    (i ∉ I ∧ IsMaximalBiclique (deleteLeft G i) (unliftSuccAbove i I) J) ∨
      (j ∉ J ∧ IsMaximalBiclique (deleteRight G j) I (unliftSuccAbove j J)) := by
  by_cases hi : i ∉ I
  · left
    refine ⟨hi, ?_, fun I' J' hbic' hsubI hsubJ ↦ ?_⟩
    · rw [isBiclique_deleteLeft_iff, liftSuccAbove_unliftSuccAbove_of_not_mem hi]; exact hmax.1
    · rw [isBiclique_deleteLeft_iff] at hbic'
      have hsubI' : I ⊆ liftSuccAbove i I' := by
        rw [← liftSuccAbove_unliftSuccAbove_of_not_mem hi]; exact Finset.map_subset_map.mpr hsubI
      rcases hmax.2 (liftSuccAbove i I') J' hbic' hsubI' hsubJ with ⟨h1, h2⟩
      exact ⟨by rw [← unliftSuccAbove_liftSuccAbove i I', ← h1], h2⟩
  · right; push Not at hi
    have hj : j ∉ J := fun hj ↦ by have := hmax.1 i hi j hj; rw [hnoedge] at this; contradiction
    refine ⟨hj, ?_, fun I' J' hbic' hsubI hsubJ ↦ ?_⟩
    · rw [isBiclique_deleteRight_iff, liftSuccAbove_unliftSuccAbove_of_not_mem hj]; exact hmax.1
    · rw [isBiclique_deleteRight_iff] at hbic'
      have hsubJ' : J ⊆ liftSuccAbove j J' := by
        rw [← liftSuccAbove_unliftSuccAbove_of_not_mem hj]; exact Finset.map_subset_map.mpr hsubJ
      rcases hmax.2 I' (liftSuccAbove j J') hbic' hsubI hsubJ' with ⟨h1, h2⟩
      exact ⟨h1, by rw [← unliftSuccAbove_liftSuccAbove j J', ← h2]⟩

/-- Every maximal biclique of `deleteLeft G i` ($G - a_i$) lifts via `liftSuccAbove i` to a
biclique of `G`, and is therefore contained in some maximal biclique of `G`. -/
theorem exists_isMaximalBiclique_superset_of_deleteLeft
    {G : BipartiteGraph (m + 1) (n + 1)} {i : Fin (m + 1)}
    {I₀ : Finset (Fin m)} {J : Finset (Fin (n + 1))}
    (hmax : IsMaximalBiclique (deleteLeft G i) I₀ J) :
    ∃ I' J', IsMaximalBiclique G I' J' ∧ liftSuccAbove i I₀ ⊆ I' ∧ J ⊆ J' :=
  exists_isMaximalBiclique_superset ((isBiclique_deleteLeft_iff G i I₀ J).mp hmax.1)

/-- Every maximal biclique of `deleteRight G j` ($G - b_j$) lifts via `liftSuccAbove j` to a
biclique of `G`, and is therefore contained in some maximal biclique of `G`. -/
theorem exists_isMaximalBiclique_superset_of_deleteRight
    {G : BipartiteGraph (m + 1) (n + 1)} {j : Fin (n + 1)}
    {I : Finset (Fin (m + 1))} {J₀ : Finset (Fin n)}
    (hmax : IsMaximalBiclique (deleteRight G j) I J₀) :
    ∃ I' J', IsMaximalBiclique G I' J' ∧ I ⊆ I' ∧ liftSuccAbove j J₀ ⊆ J' :=
  exists_isMaximalBiclique_superset ((isBiclique_deleteRight_iff G j I J₀).mp hmax.1)

/-- **Recovery of Theorem 2 from Theorem 3 via Maximal Biclique Decomposition**
(`arXiv:2103.08742v2`, Section 4, line 142). -/
theorem forall_isMaximalBiclique_isTotallyPositive_iff_deleteRow_and_deleteCol
    [CommRing R] [PartialOrder R]
    {M : PartialMatrix (m + 1) (n + 1) R} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hunspec : M i j = none) :
    (∀ I J, IsMaximalBiclique (patternGraph M) I J →
        IsTotallyPositive (bicliqueSubmatrix M I J)) ↔
      (∀ I₀ J, IsMaximalBiclique (deleteLeft (patternGraph M) i) I₀ J →
        IsTotallyPositive (bicliqueSubmatrix (deleteRow M i) I₀ J)) ∧
      (∀ I J₀, IsMaximalBiclique (deleteRight (patternGraph M) j) I J₀ →
        IsTotallyPositive (bicliqueSubmatrix (deleteCol M j) I J₀)) := by
  rw [← isPartialTP_iff_forall_isMaximalBiclique M,
    ← patternGraph_deleteRow, ← isPartialTP_iff_forall_isMaximalBiclique (deleteRow M i),
    ← patternGraph_deleteCol, ← isPartialTP_iff_forall_isMaximalBiclique (deleteCol M j),
    isPartialTP_iff_deleteRow_and_deleteCol hunspec]

/-- Concrete $3 \times 2$ bipartite graph counterexample (`arXiv:2103.08742v2`, Section 4,
line 142) with no isolated vertices and non-edge $(a_0, b_0)$:
`G = [[0, 1], [0, 1], [1, 0]]`. -/
def maxBicliqueUnionCounterexample : BipartiteGraph 3 2 :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => false
    | 0, 1 => true
    | 1, 0 => false
    | 1, 1 => true
    | 2, 0 => true
    | _, _ => false

@[simp]
theorem maxBicliqueUnionCounterexample_zero_zero :
    maxBicliqueUnionCounterexample 0 0 = false := by rfl

/-- The biclique `({0}, {1})` in `deleteLeft maxBicliqueUnionCounterexample 0` is a maximal
biclique of $G - a_0$, yet its lifted vertex pair `({1}, {1})` in $G$ is strictly contained in the
larger biclique `({0, 1}, {1})` of $G$ and is therefore not a maximal biclique of $G$. -/
theorem isMaximalBiclique_deleteLeft_counterexample_not_maximal_in_full :
    IsMaximalBiclique (deleteLeft maxBicliqueUnionCounterexample 0) {0} {1} ∧
      liftSuccAbove 0 ({0} : Finset (Fin 2)) = ({1} : Finset (Fin 3)) ∧
      IsBiclique maxBicliqueUnionCounterexample {0, 1} {1} ∧
      ¬ IsMaximalBiclique maxBicliqueUnionCounterexample {1} {1} := by
  refine ⟨⟨?_, ?_⟩, by decide, ?_, ?_⟩
  · intro a ha b hb; fin_cases a <;> fin_cases b <;> revert ha hb <;> decide
  · intro I' J' hbic hI hJ
    have h0 : (0 : Fin 2) ∈ I' := hI (by simp)
    have h1 : (1 : Fin 2) ∈ J' := hJ (by simp)
    have hnot1 : (1 : Fin 2) ∉ I' := fun h ↦ by have := hbic 1 h 1 h1; revert this; decide
    have hnot0 : (0 : Fin 2) ∉ J' := fun h ↦ by have := hbic 0 h0 0 h; revert this; decide
    exact ⟨by ext x; fin_cases x <;> simp_all, by ext y; fin_cases y <;> simp_all⟩
  · intro a ha b hb; fin_cases a <;> fin_cases b <;> revert ha hb <;> decide
  · intro hmax
    have hbic : IsBiclique maxBicliqueUnionCounterexample {0, 1} {1} := by
      intro a ha b hb; fin_cases a <;> fin_cases b <;> revert ha hb <;> decide
    have heq := (hmax.2 {0, 1} {1} hbic (by decide) Subset.rfl).1
    revert heq; decide

/-- Membership of `(I, J)` in the union of lifted maximal bicliques of `deleteLeft G i` and
`deleteRight G j`. -/
def InDeletedMaximalBicliqueUnion (G : BipartiteGraph (m + 1) (n + 1))
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (I : Finset (Fin (m + 1))) (J : Finset (Fin (n + 1))) : Prop :=
  (∃ I₀, liftSuccAbove i I₀ = I ∧ IsMaximalBiclique (deleteLeft G i) I₀ J) ∨
    (∃ J₀, liftSuccAbove j J₀ = J ∧ IsMaximalBiclique (deleteRight G j) I J₀)

/-- Definitional unfolding of `InDeletedMaximalBicliqueUnion`. -/
theorem inDeletedMaximalBicliqueUnion_iff (G : BipartiteGraph (m + 1) (n + 1))
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (I : Finset (Fin (m + 1))) (J : Finset (Fin (n + 1))) :
    InDeletedMaximalBicliqueUnion G i j I J ↔
      (∃ I₀, liftSuccAbove i I₀ = I ∧ IsMaximalBiclique (deleteLeft G i) I₀ J) ∨
        (∃ J₀, liftSuccAbove j J₀ = J ∧ IsMaximalBiclique (deleteRight G j) I J₀) :=
  Iff.rfl

/-- **Sharp Maximal-Biclique Decomposition** (`arXiv:2103.08742v2`, Section 4, line 142):
When `G i j = false`, the maximal bicliques of `G` coincide precisely with the inclusion-maximal
elements of the union of lifted maximal bicliques of `G - a_i` and `G - b_j`. -/
theorem isMaximalBiclique_iff_maximal_in_deletedUnion
    {G : BipartiteGraph (m + 1) (n + 1)} {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hnoedge : G i j = false) (I : Finset (Fin (m + 1))) (J : Finset (Fin (n + 1))) :
    IsMaximalBiclique G I J ↔
      InDeletedMaximalBicliqueUnion G i j I J ∧
        ∀ I' J', InDeletedMaximalBicliqueUnion G i j I' J' →
          I ⊆ I' → J ⊆ J' → I = I' ∧ J = J' := by
  have hbic_union : ∀ A B, InDeletedMaximalBicliqueUnion G i j A B → IsBiclique G A B := by
    rintro A B (⟨I₀, rfl, h⟩ | ⟨J₀, rfl, h⟩)
    · exact (isBiclique_deleteLeft_iff G i I₀ B).mp h.1
    · exact (isBiclique_deleteRight_iff G j A J₀).mp h.1
  constructor
  · intro hmax
    have hin : InDeletedMaximalBicliqueUnion G i j I J := by
      rcases isMaximalBiclique_deleteLeft_or_deleteRight_of_isMaximalBiclique hnoedge hmax with
        ⟨hi, hL⟩ | ⟨hj, hR⟩
      · exact Or.inl ⟨unliftSuccAbove i I, liftSuccAbove_unliftSuccAbove_of_not_mem hi, hL⟩
      · exact Or.inr ⟨unliftSuccAbove j J, liftSuccAbove_unliftSuccAbove_of_not_mem hj, hR⟩
    exact ⟨hin, fun I' J' hU hI hJ ↦ hmax.2 I' J' (hbic_union I' J' hU) hI hJ⟩
  · rintro ⟨hin, hmaxU⟩
    refine ⟨hbic_union I J hin, fun I' J' hbic' hI hJ ↦ ?_⟩
    rcases exists_isMaximalBiclique_superset hbic' with ⟨I'', J'', hmax'', hI'', hJ''⟩
    have hin'' : InDeletedMaximalBicliqueUnion G i j I'' J'' := by
      rcases isMaximalBiclique_deleteLeft_or_deleteRight_of_isMaximalBiclique hnoedge hmax'' with
        ⟨hi'', hL''⟩ | ⟨hj'', hR''⟩
      · exact Or.inl ⟨unliftSuccAbove i I'', liftSuccAbove_unliftSuccAbove_of_not_mem hi'', hL''⟩
      · exact Or.inr ⟨unliftSuccAbove j J'', liftSuccAbove_unliftSuccAbove_of_not_mem hj'', hR''⟩
    rcases hmaxU I'' J'' hin'' (hI.trans hI'') (hJ.trans hJ'') with ⟨rfl, rfl⟩
    exact ⟨Subset.antisymm hI hI'', Subset.antisymm hJ hJ''⟩

/-- Direct refutation of the literal set equality remarked at `main.tex` line 142: a maximal
biclique of `G - a_i` need not lift to a maximal biclique of `G`. -/
theorem not_forall_isMaximalBiclique_deleteLeft_lifts_to_isMaximalBiclique :
    ¬ ∀ {m n : ℕ} (G : BipartiteGraph (m + 1) (n + 1)) (i : Fin (m + 1)) (j : Fin (n + 1)),
        G i j = false →
        ∀ I₀ J, IsMaximalBiclique (deleteLeft G i) I₀ J →
          IsMaximalBiclique G (liftSuccAbove i I₀) J := by
  intro h
  rcases isMaximalBiclique_deleteLeft_counterexample_not_maximal_in_full with
    ⟨hmaxL, hlift, _, hnotmax⟩
  have hmaxG := h maxBicliqueUnionCounterexample 0 0 maxBicliqueUnionCounterexample_zero_zero
    {0} {1} hmaxL
  rw [hlift] at hmaxG
  exact hnotmax hmaxG

end MaximalBicliquesAndTheorem3

end Papers.arxiv_2103_08742
