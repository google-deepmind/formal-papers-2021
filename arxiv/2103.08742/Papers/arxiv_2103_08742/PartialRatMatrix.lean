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

public import PaperLib.Computability.Complexity.BinaryArith.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import PaperLib.Computability.Complexity.RatPoly.Encoding
public import Papers.arxiv_2103_08742.Defs

import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2103_08742.SignRegular

/-!
# Partial Rational Matrix Instances, Encodings, Languages, and Extractors

Defines the canonical complexity-theoretic carrier `PartialRatMatrixInstance`, its injective
framed binary encoding `encodePartialRatMatrix`, the decision languages for partial $(e_i)$-SSR,
partial $(e_i)$-WSR, partial TP, and partial TN, concrete non-degenerate YES/NO witnesses, and
polynomial-time dimension and entry extractors under standard Lean axioms.

## Main definitions

- `PartialRatMatrixInstance`, `encodePartialRatMatrix`: canonical carrier and injective framed
  binary rational encoding for partial rational matrices.
- `partialSSRLanguage`, `partialWSRLanguage`, `partialTPLanguage`, `partialTNLanguage`: decision
  languages for partial $(e_i)$-SSR, partial $(e_i)$-WSR, partial TP, and partial TN.
- `yesWitnessPartialTP`, `noWitnessPartialTP`, `yesWitnessPartialTN`, `noWitnessPartialTN`:
  non-degenerate partial-matrix YES/NO witnesses containing both specified and unspecified entries.

## Main results

- `length_encodePartialRatMatrix`, `encodePartialRatMatrix_injective`: exact encoding length and
  injectivity.
- `partialSSRLanguage_allOnes_eq`, `partialWSRLanguage_allOnes_eq`: identification of all-ones
  partial SSR/WSR with partial TP/TN.
- `computableInPolyTime_numRows_prm`, `computableInPolyTime_numCols_prm`,
  `computableInPolyTime_isSome_prm`, `computableInPolyTime_entryBits_prm`: polynomial-time field
  and entry extractors.
-/

public section

namespace Papers.arxiv_2103_08742

open Computability Finset

/-! ### Private Polynomial-Time Combinators and List Helpers -/

section LocalHelpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma to_raw {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x)) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := M.outputsFun }⟩
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma plen {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))
private lemma pfcons {f : α → List Bool} {g : α → List (List Bool)}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea encodeFramedBoolLists g) :
    ComputableInPolyTime ea encodeFramedBoolLists (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_framedBoolLists_cons

private lemma computableInPolyTime_framed3 [Finite αΓ] {f₀ f₁ f₂ : α → List Bool}
    (h₀ : ComputableInPolyTime ea (id : List Bool → List Bool) f₀)
    (h₁ : ComputableInPolyTime ea (id : List Bool → List Bool) f₁)
    (h₂ : ComputableInPolyTime ea (id : List Bool → List Bool) f₂) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeFramedBoolLists [f₀ x, f₁ x, f₂ x]) :=
  to_raw (pfcons h₀ (pfcons h₁ (pfcons h₂ (pconst []))))

private def framedGetD (L : List Bool) (idx : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun p ↦
    if L.getD (2 * p) false && decide (framedDelimCount L p = idx) then
      [L.getD (2 * p + 1) false]
    else []

private lemma framedGetD_encodeFramedBoolLists_eq (ls : List (List Bool)) (idx : ℕ) :
    framedGetD (encodeFramedBoolLists ls) idx = ls.getD idx [] :=
  framedGetD_encodeFramedBoolLists ls idx

private lemma computableInPolyTime_framedGetD :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p : List Bool × ℕ ↦ framedGetD p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let enc1 := encodeProdList enc unaryUnit
  have hL0 : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
  have hL1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := pfst.comp hL0
  have hidx1 : ComputableInPolyTime enc1 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hp1 : ComputableInPolyTime enc1 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ q.2) := psnd
  have hdelim : ComputableInPolyTime enc1 unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ framedDelimCount q.1.1 q.2) :=
    (hp1.count_lt (pgetD (pfst.comp hL1) (pmul (pconst 2) psnd)).not).of_eq fun q ↦ by
      dsimp only [Function.comp_apply]; rw [← framedDelimCount_def]
  have hcond := (pgetD hL1 (pmul (pconst 2) hp1)).and (peq hdelim hidx1)
  have hbit := (pgetD hL1 (padd (pmul (pconst 2) hp1) (pconst 1))).comp
    computableInPolyTime_list_encodeBool_to_list
  exact ((pdiv_two_aux hL0).build_flatMap_bool
    (ComputableInPolyTime.ite hcond hbit (pconst []))).of_eq fun ⟨_, _⟩ ↦ rfl
where
  pdiv_two_aux (hL0 : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) Prod.fst) :
      ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
        unaryUnit (fun p : List Bool × ℕ ↦ p.1.length / 2) :=
    ((plen hL0).prodMk (pconst 2)).comp computableInPolyTime_div_unary

private lemma getElem?_flatMap_const {ι γ : Type*} {f : ι → List γ} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List ι) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma length_flatMap_const {ι γ : Type*} {f : ι → List γ} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ L : List ι, (L.flatMap f).length = L.length * m
  | [] => by simp
  | a :: as => by
    rw [List.flatMap_cons, List.length_append, hf a, length_flatMap_const hf as,
      List.length_cons, Nat.add_one_mul, add_comm]

private lemma flatMap_ratTriple_getElem (qs : List ℚ) (idx : ℕ) (h : idx < qs.length) :
    (qs.flatMap ratTriple).getD (3 * idx) 0 = cond (decide (qs[idx] < 0)) 1 0 ∧
    (qs.flatMap ratTriple).getD (3 * idx + 1) 0 = (qs[idx]).num.natAbs ∧
    (qs.flatMap ratTriple).getD (3 * idx + 2) 0 = (qs[idx]).den := by
  induction qs generalizing idx with
  | nil => simp at h
  | cons q tl ih =>
    cases idx with
    | zero => simp [ratTriple_def]
    | succ idx =>
      have hih := ih idx (by simpa using h)
      have hcons : (q :: tl).flatMap ratTriple =
          cond (decide (q < 0)) 1 0 :: q.num.natAbs :: q.den :: tl.flatMap ratTriple := by
        simp [ratTriple_def]
      rw [hcons, show 3 * (idx + 1) + 1 = (3 * idx + 1) + 3 by omega,
        show 3 * (idx + 1) + 2 = (3 * idx + 2) + 3 by omega,
        show 3 * (idx + 1) = 3 * idx + 3 by omega]
      exact ⟨by simpa using hih.1, by simpa using hih.2.1, by simpa using hih.2.2⟩

end LocalHelpers

/-! ### Carrier, Encoding, Languages, Witnesses, and Poly-Time Extractors -/

/-- An instance of the partial rational matrix decision problems (`Partial SSR`, `Partial WSR`,
`Partial TP`, and `Partial TN`). -/
@[ext]
structure PartialRatMatrixInstance where
  /-- Number of rows of the partial matrix. -/
  numRows : ℕ
  /-- Number of columns of the partial matrix. -/
  numCols : ℕ
  /-- Partial rational matrix entries (`some q` when specified, `none` when unspecified). -/
  mat : PartialMatrix numRows numCols ℚ

private def prmFields (M : PartialRatMatrixInstance) : List (List Bool) :=
  [ List.replicate M.numRows true, List.replicate M.numCols true,
    (List.finRange M.numRows).flatMap fun i ↦ (List.finRange M.numCols).map fun j ↦
      (M.mat i j).isSome,
    encodeBinaryRatList ((List.finRange M.numRows).flatMap fun i ↦
      (List.finRange M.numCols).map fun j ↦ (M.mat i j).getD 0) ]

/-- Canonical framed binary encoding of a `PartialRatMatrixInstance`. -/
def encodePartialRatMatrix (M : PartialRatMatrixInstance) : List Bool :=
  encodeFramedBoolLists (prmFields M)

/-- Definitional expansion of `encodePartialRatMatrix M`. -/
theorem encodePartialRatMatrix_eq (M : PartialRatMatrixInstance) :
    encodePartialRatMatrix M =
      encodeFramedBoolLists
        [ List.replicate M.numRows true, List.replicate M.numCols true,
          (List.finRange M.numRows).flatMap fun i ↦ (List.finRange M.numCols).map fun j ↦
            (M.mat i j).isSome,
          encodeBinaryRatList ((List.finRange M.numRows).flatMap fun i ↦
            (List.finRange M.numCols).map fun j ↦ (M.mat i j).getD 0) ] := by rfl

/-- Exact bit-length of `encodePartialRatMatrix M`. -/
theorem length_encodePartialRatMatrix (M : PartialRatMatrixInstance) :
    (encodePartialRatMatrix M).length =
      2 * (M.numRows + M.numCols + M.numRows * M.numCols +
        (encodeBinaryRatList
          ((List.finRange M.numRows).flatMap fun i ↦
            (List.finRange M.numCols).map fun j ↦ (M.mat i j).getD 0)).length) + 8 := by
  change (encodeFramedBoolLists (prmFields M)).length = _
  rw [length_encodeFramedBoolLists]
  have hflat : ((List.finRange M.numRows).flatMap fun i ↦
      (List.finRange M.numCols).map fun j ↦ (M.mat i j).isSome).length =
      M.numRows * M.numCols := by
    rw [length_flatMap_const (m := M.numCols) (fun _ ↦ by simp), List.length_finRange]
  simp only [prmFields, List.map_cons, List.map_nil, List.length_replicate, List.sum_cons,
    List.sum_nil, add_zero, List.length_cons, List.length_nil, hflat]; ring

/-- The sum `M.numRows + M.numCols` is bounded by `(encodePartialRatMatrix M).length`. -/
theorem numRows_add_numCols_le_length_encodePartialRatMatrix (M : PartialRatMatrixInstance) :
    M.numRows + M.numCols ≤ (encodePartialRatMatrix M).length := by
  rw [length_encodePartialRatMatrix M]; omega

private lemma flatMap_prm_isSome_getD (M : PartialRatMatrixInstance) (i : Fin M.numRows)
    (j : Fin M.numCols) :
    ((List.finRange M.numRows).flatMap fun a ↦
      (List.finRange M.numCols).map fun b ↦ (M.mat a b).isSome).getD
      (i.1 * M.numCols + j.1) false = (M.mat i j).isSome := by
  rw [List.getD_eq_getElem?_getD,
    getElem?_flatMap_const (m := M.numCols) (fun _ ↦ by simp) _ i.1 j.1 j.2]; simp [i.2, j.2]

private lemma flatMap_prm_getD_getD (M : PartialRatMatrixInstance) (i : Fin M.numRows)
    (j : Fin M.numCols) :
    ((List.finRange M.numRows).flatMap fun a ↦
      (List.finRange M.numCols).map fun b ↦ (M.mat a b).getD 0).getD
      (i.1 * M.numCols + j.1) 0 = (M.mat i j).getD 0 := by
  rw [List.getD_eq_getElem?_getD,
    getElem?_flatMap_const (m := M.numCols) (fun _ ↦ by simp) _ i.1 j.1 j.2]; simp [i.2, j.2]

/-- `encodePartialRatMatrix` is injective on `PartialRatMatrixInstance`. -/
theorem encodePartialRatMatrix_injective : Function.Injective encodePartialRatMatrix := by
  rintro ⟨m₁, n₁, A₁⟩ ⟨m₂, n₂, A₂⟩ h
  have hlist := encodeFramedBoolLists_injective h
  simp only [prmFields, List.cons.injEq, and_true] at hlist
  rcases hlist with ⟨hm_rep, hn_rep, hspec_bits, hrat_bits⟩
  have hm : m₁ = m₂ := by simpa using congrArg List.length hm_rep
  have hn : n₁ = n₂ := by simpa using congrArg List.length hn_rep
  subst hm hn
  have hrat := encodeBinaryRatList_injective hrat_bits
  congr 1; ext i j
  have hs := (flatMap_prm_isSome_getD ⟨m₁, n₁, A₁⟩ i j).symm.trans
    ((congrArg (fun l : List Bool ↦ l.getD (i.1 * n₁ + j.1) false) hspec_bits).trans
      (flatMap_prm_isSome_getD ⟨m₁, n₁, A₂⟩ i j))
  have hg := (flatMap_prm_getD_getD ⟨m₁, n₁, A₁⟩ i j).symm.trans
    ((congrArg (fun l : List ℚ ↦ l.getD (i.1 * n₁ + j.1) 0) hrat).trans
      (flatMap_prm_getD_getD ⟨m₁, n₁, A₂⟩ i j))
  dsimp only at hs hg
  rcases hA1 : A₁ i j with _ | x <;> rcases hA2 : A₂ i j with _ | y <;> simp_all

/-- Decision language for **PARTIAL $(e_i)$-SSR** over `PartialRatMatrixInstance`. -/
def partialSSRLanguage (e : ℕ → ℤ) : Set PartialRatMatrixInstance :=
  { M : PartialRatMatrixInstance | IsPartialSSR e M.mat }

/-- Decision language for **PARTIAL $(e_i)$-WSR** over `PartialRatMatrixInstance`. -/
def partialWSRLanguage (e : ℕ → ℤ) : Set PartialRatMatrixInstance :=
  { M : PartialRatMatrixInstance | IsPartialWSR e M.mat }

/-- Decision language for **PARTIAL TP** over `PartialRatMatrixInstance`. -/
def partialTPLanguage : Set PartialRatMatrixInstance :=
  { M : PartialRatMatrixInstance | IsPartialTP M.mat }

/-- Decision language for **PARTIAL TN** over `PartialRatMatrixInstance`. -/
def partialTNLanguage : Set PartialRatMatrixInstance :=
  { M : PartialRatMatrixInstance | IsPartialTN M.mat }

@[simp, grind =] theorem mem_partialSSRLanguage_iff (e : ℕ → ℤ) (M : PartialRatMatrixInstance) :
    M ∈ partialSSRLanguage e ↔ IsPartialSSR e M.mat := Iff.rfl
@[simp, grind =] theorem mem_partialWSRLanguage_iff (e : ℕ → ℤ) (M : PartialRatMatrixInstance) :
    M ∈ partialWSRLanguage e ↔ IsPartialWSR e M.mat := Iff.rfl
@[simp, grind =] theorem mem_partialTPLanguage_iff (M : PartialRatMatrixInstance) :
    M ∈ partialTPLanguage ↔ IsPartialTP M.mat := Iff.rfl
@[simp, grind =] theorem mem_partialTNLanguage_iff (M : PartialRatMatrixInstance) :
    M ∈ partialTNLanguage ↔ IsPartialTN M.mat := Iff.rfl

/-- Partial SSR with the all-ones signature coincides with `partialTPLanguage`. -/
theorem partialSSRLanguage_allOnes_eq :
    partialSSRLanguage allOnesSignature = partialTPLanguage := by
  ext M; exact isPartialSSR_allOnes_iff

/-- Partial WSR with the all-ones signature coincides with `partialTNLanguage`. -/
theorem partialWSRLanguage_allOnes_eq :
    partialWSRLanguage allOnesSignature = partialTNLanguage := by
  ext M; exact isPartialWSR_allOnes_iff

/-- `k ↦ decide (allOnesSignature k = 1)` is computable in unary polynomial time. -/
theorem computableInPolyTime_allOnes :
    ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (allOnesSignature k = 1)) :=
  (computableInPolyTime_const unaryUnit encodeBool true).of_eq fun _ ↦ rfl

/-- Concrete non-degenerate positive $3 \times 3$ witness for `partialTPLanguage`. -/
def yesWitnessPartialTP : PartialRatMatrixInstance where
  numRows := 3; numCols := 3; mat := uncompletablePartialTPMatrix

/-- Concrete non-degenerate negative $2 \times 3$ witness for `partialTPLanguage`. -/
def noWitnessPartialTP : PartialRatMatrixInstance where
  numRows := 2; numCols := 3
  mat := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => some 1 | 0, 1 => some 1 | 0, 2 => none
    | 1, 0 => some 1 | 1, 1 => some 1 | 1, 2 => some 2
    | _, _ => none

/-- Concrete non-degenerate positive $2 \times 2$ witness for `partialTNLanguage`. -/
def yesWitnessPartialTN : PartialRatMatrixInstance where
  numRows := 2; numCols := 2
  mat := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => some 1 | 0, 1 => none
    | 1, 0 => some 0 | 1, 1 => some 1
    | _, _ => none

/-- Concrete non-degenerate negative $2 \times 3$ witness for `partialTNLanguage`. -/
def noWitnessPartialTN : PartialRatMatrixInstance where
  numRows := 2; numCols := 3
  mat := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => some 1 | 0, 1 => some 2 | 0, 2 => none
    | 1, 0 => some 2 | 1, 1 => some 1 | 1, 2 => some 3
    | _, _ => none

/-- `yesWitnessPartialTP` belongs to `partialTPLanguage`. -/
theorem yesWitnessPartialTP_mem : yesWitnessPartialTP ∈ partialTPLanguage :=
  isPartialTP_uncompletablePartialTPMatrix

/-- `noWitnessPartialTP` does not belong to `partialTPLanguage`. -/
theorem noWitnessPartialTP_not_mem : noWitnessPartialTP ∉ partialTPLanguage := by
  intro h
  let r : Fin 2 ↪o Fin 2 := (OrderIso.refl (Fin 2)).toOrderEmbedding
  let c : Fin 2 ↪o Fin 3 := contiguousEmb 2 0 (by decide)
  have hpos := h (by decide : 1 ≤ 2) r c fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl
  dsimp only [noWitnessPartialTP] at hpos
  rw [specifiedMinor_def, Matrix.det_fin_two] at hpos
  dsimp [r, c] at hpos; norm_num at hpos

/-- `yesWitnessPartialTN` belongs to `partialTNLanguage`. -/
theorem yesWitnessPartialTN_mem : yesWitnessPartialTN ∈ partialTNLanguage := by
  intro k hk r c hspec
  have hk_le : k ≤ 2 := by
    have hc := Fintype.card_le_of_injective r r.injective
    simp only [Fintype.card_fin] at hc; exact hc
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · rw [specifiedMinor_def, Matrix.det_unique]
    have _hs := hspec 0 0
    rcases hr : r 0 with ⟨i, hi⟩; rcases hc : c 0 with ⟨j, hj⟩
    have hi' : i < 2 := hi; have hj' : j < 2 := hj
    interval_cases i <;> interval_cases j <;> simp_all [yesWitnessPartialTN]
  · have hr01 : (r 0).1 < (r 1).1 := r.strictMono (by decide : (0 : Fin 2) < 1)
    have hc01 : (c 0).1 < (c 1).1 := c.strictMono (by decide : (0 : Fin 2) < 1)
    have hr1_lt : (r 1).1 < 2 := (r 1).2; have hc1_lt : (c 1).1 < 2 := (c 1).2
    have hi0 : (r 0).1 = 0 := by omega
    have hj1 : (c 1).1 = 1 := by omega
    have hs := hspec 0 1
    rw [show r 0 = ⟨0, hi0 ▸ (r 0).2⟩ from Fin.ext hi0,
      show c 1 = ⟨1, hj1 ▸ (c 1).2⟩ from Fin.ext hj1] at hs
    exact Bool.noConfusion hs

/-- `noWitnessPartialTN` does not belong to `partialTNLanguage`. -/
theorem noWitnessPartialTN_not_mem : noWitnessPartialTN ∉ partialTNLanguage := by
  intro h
  let r : Fin 2 ↪o Fin 2 := (OrderIso.refl (Fin 2)).toOrderEmbedding
  let c : Fin 2 ↪o Fin 3 := contiguousEmb 2 0 (by decide)
  have hnn := h (by decide : 1 ≤ 2) r c fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl
  dsimp only [noWitnessPartialTN] at hnn
  rw [specifiedMinor_def, Matrix.det_fin_two] at hnn
  dsimp [r, c] at hnn; norm_num at hnn

private lemma computableInPolyTime_prmFields :
    ComputableInPolyTime encodePartialRatMatrix encodeFramedBoolLists prmFields :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_prmSlot (k : ℕ) :
    ComputableInPolyTime encodePartialRatMatrix (id : List Bool → List Bool)
      (fun M ↦ (prmFields M).getD k []) :=
  (computableInPolyTime_prmFields.prodMk (pconst k)).comp computableInPolyTime_framedBoolLists_getD

/-- Extracting `M.numRows` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numRows_prm :
    ComputableInPolyTime encodePartialRatMatrix unaryUnit PartialRatMatrixInstance.numRows :=
  (plen (computableInPolyTime_prmSlot 0)).of_eq fun M ↦ by simp [prmFields]

/-- Extracting `M.numCols` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numCols_prm :
    ComputableInPolyTime encodePartialRatMatrix unaryUnit PartialRatMatrixInstance.numCols :=
  (plen (computableInPolyTime_prmSlot 1)).of_eq fun M ↦ by simp [prmFields]

private lemma prmFst :
    ComputableInPolyTime
      (encodeProdList encodePartialRatMatrix (encodeProdList unaryUnit unaryUnit))
      encodePartialRatMatrix Prod.fst := pfst

private lemma computableInPolyTime_prmInBounds :
    ComputableInPolyTime
      (encodeProdList encodePartialRatMatrix (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p : PartialRatMatrixInstance × (ℕ × ℕ) ↦
        decide (p.2.1 < p.1.numRows) && decide (p.2.2 < p.1.numCols)) :=
  (plt (psnd.comp pfst) (prmFst.comp computableInPolyTime_numRows_prm)).and
    (plt (psnd.comp psnd) (prmFst.comp computableInPolyTime_numCols_prm))

private lemma computableInPolyTime_prmFlatIdx :
    ComputableInPolyTime
      (encodeProdList encodePartialRatMatrix (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun p : PartialRatMatrixInstance × (ℕ × ℕ) ↦ p.2.1 * p.1.numCols + p.2.2) :=
  padd (pmul (psnd.comp pfst) (prmFst.comp computableInPolyTime_numCols_prm)) (psnd.comp psnd)

/-- Evaluating `(M.mat i j).isSome` (defaulting to `false` out of bounds) is poly-time. -/
theorem computableInPolyTime_isSome_prm :
    ComputableInPolyTime
      (encodeProdList encodePartialRatMatrix (encodeProdList unaryUnit unaryUnit))
      encodeBool
      (fun p : PartialRatMatrixInstance × (ℕ × ℕ) ↦
        if h : p.2.1 < p.1.numRows ∧ p.2.2 < p.1.numCols then
          (p.1.mat ⟨p.2.1, h.1⟩ ⟨p.2.2, h.2⟩).isSome
        else false) := by
  have hval := pgetD (prmFst.comp (computableInPolyTime_prmSlot 2)) computableInPolyTime_prmFlatIdx
  refine (ComputableInPolyTime.ite computableInPolyTime_prmInBounds hval (pconst false)).of_eq
    fun ⟨M, i, j⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases h : i < M.numRows ∧ j < M.numCols
  · have hslot : (prmFields M).getD 2 [] =
        (List.finRange M.numRows).flatMap fun a ↦
          (List.finRange M.numCols).map fun b ↦ (M.mat a b).isSome := by simp [prmFields]
    simp only [h, decide_true, Bool.and_self, ↓reduceIte, hslot]
    exact flatMap_prm_isSome_getD M ⟨i, h.1⟩ ⟨j, h.2⟩
  · simp [h]

private lemma encodeBinaryRat_eq_framed_getD (M : PartialRatMatrixInstance)
    (i : Fin M.numRows) (j : Fin M.numCols) :
    let slot3 := (prmFields M).getD 3 []; let idx := i.1 * M.numCols + j.1
    encodeFramedBoolLists
      [framedGetD slot3 (3 * idx), framedGetD slot3 (3 * idx + 1),
        framedGetD slot3 (3 * idx + 2)] =
      encodeBinaryRat ((M.mat i j).getD 0) := by
  let qs : List ℚ := (List.finRange M.numRows).flatMap fun a ↦
    (List.finRange M.numCols).map fun b ↦ (M.mat a b).getD 0
  have hslot3 : (prmFields M).getD 3 [] =
      encodeFramedBoolLists ((qs.flatMap ratTriple).map encodeBinaryNat) := by
    simp only [prmFields, List.getD_cons_succ, List.getD_cons_zero, encodeBinaryRatList_def,
      encodeBinaryNatList_eq_encodeFramedBoolLists, qs]
  have hqs_len : qs.length = M.numRows * M.numCols := by
    rw [length_flatMap_const (m := M.numCols) (fun _ ↦ by simp), List.length_finRange]
  have hidx_lt : i.1 * M.numCols + j.1 < qs.length := by
    have h1 : (i.1 + 1) * M.numCols ≤ M.numRows * M.numCols := Nat.mul_le_mul_right _ i.2
    rw [Nat.add_one_mul] at h1; omega
  have hq_elem : qs[i.1 * M.numCols + j.1]'hidx_lt = (M.mat i j).getD 0 := by
    have := flatMap_prm_getD_getD M i j; rwa [List.getD_eq_getElem _ _ hidx_lt] at this
  have hlen3 : (qs.flatMap ratTriple).length = 3 * qs.length := by
    rw [List.length_flatMap, show qs.map (fun q ↦ (ratTriple q).length) =
        List.replicate qs.length 3 from
      List.map_eq_replicate_iff.mpr fun q _ ↦ length_ratTriple q,
      List.sum_replicate, smul_eq_mul, mul_comm]
  have hget : ∀ t < (qs.flatMap ratTriple).length,
      framedGetD ((prmFields M).getD 3 []) t =
        encodeBinaryNat ((qs.flatMap ratTriple).getD t 0) := fun t ht ↦ by
    rw [hslot3, framedGetD_encodeFramedBoolLists_eq,
      List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, List.getD_eq_getElem _ _ ht]
  have htri := flatMap_ratTriple_getElem qs (i.1 * M.numCols + j.1) hidx_lt
  rw [hq_elem] at htri; dsimp only
  rw [hget _ (by omega), hget _ (by omega), hget _ (by omega), htri.1, htri.2.1, htri.2.2,
    encodeBinaryRat_def, encodeBinaryNatList_eq_encodeFramedBoolLists, ratTriple_def]
  simp

/-- Extracting `encodeBinaryRat ((M.mat i j).getD 0)` (defaulting to `encodeBinaryRat 0` out of
bounds) is computable in polynomial time. -/
theorem computableInPolyTime_entryBits_prm :
    ComputableInPolyTime
      (encodeProdList encodePartialRatMatrix (encodeProdList unaryUnit unaryUnit))
      (id : List Bool → List Bool)
      (fun p : PartialRatMatrixInstance × (ℕ × ℕ) ↦
        encodeBinaryRat
          (if h : p.2.1 < p.1.numRows ∧ p.2.2 < p.1.numCols then
            (p.1.mat ⟨p.2.1, h.1⟩ ⟨p.2.2, h.2⟩).getD 0
          else 0)) := by
  have hslot3 := prmFst.comp (computableInPolyTime_prmSlot 3)
  have h3idx := pmul (pconst 3) computableInPolyTime_prmFlatIdx
  have hin := computableInPolyTime_framed3
    ((hslot3.prodMk h3idx).comp computableInPolyTime_framedGetD)
    ((hslot3.prodMk (padd h3idx (pconst 1))).comp computableInPolyTime_framedGetD)
    ((hslot3.prodMk (padd h3idx (pconst 2))).comp computableInPolyTime_framedGetD)
  refine (ComputableInPolyTime.ite computableInPolyTime_prmInBounds hin
    (pconst (encodeBinaryRat 0))).of_eq fun ⟨M, i, j⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases h : i < M.numRows ∧ j < M.numCols
  · simp only [h, decide_true, Bool.and_self, ↓reduceIte]
    exact encodeBinaryRat_eq_framed_getD M ⟨i, h.1⟩ ⟨j, h.2⟩
  · simp [h]

end Papers.arxiv_2103_08742
