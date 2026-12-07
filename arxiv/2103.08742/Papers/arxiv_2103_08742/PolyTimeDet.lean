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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import PaperLib.Computability.Complexity.BinaryArith.Basic
public import PaperLib.Computability.Complexity.RatPoly.Encoding

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.LinearAlgebra.Determinant.Condensation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Exact Integer Determinant and Rational Determinant Sign

Implements exact polynomial-time integer matrix determinant computation via Bareiss fraction-free
Gaussian elimination with row pivoting (using `Matrix.det_borderedMinor` from
`PaperLib.LinearAlgebra.Determinant.Condensation`), and polynomial-time sign decision for
rational matrix determinants via row-wise denominator clearing.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2103_08742

open Computability

/-! ### Section 1: Matrix Carriers, Encodings, and Denominator Clearing -/

/-- A square integer matrix bundled with its dimension. -/
@[ext]
structure IntSquareMatrix where
  /-- Dimension of the square integer matrix. -/
  dim : ℕ
  /-- Integer entries of the square matrix. -/
  mat : Matrix (Fin dim) (Fin dim) ℤ

private def flatMatrix {R : Type*} {k : ℕ} (M : Matrix (Fin k) (Fin k) R) : List R :=
  (List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦ M i j

private lemma length_flatMatrix {R : Type*} {k : ℕ} (M : Matrix (Fin k) (Fin k) R) :
    (flatMatrix M).length = k * k := by
  simp [flatMatrix, List.length_flatMap]

private lemma getD_flatMatrix {R : Type*} {k : ℕ} (M : Matrix (Fin k) (Fin k) R)
    (i j : Fin k) (d : R) : (flatMatrix M).getD (i.1 * k + j.1) d = M i j := by
  have h1 : ∀ (n : ℕ) (f : Fin n → List R), (∀ a, (f a).length = k) → ∀ (a : Fin n) (b : Fin k),
      ((List.finRange n).flatMap f).getD (a.1 * k + b.1) d = (f a).getD b.1 d := by
    intro n
    induction n with
    | zero => intro _ _ a; exact a.elim0
    | succ n ih =>
      intro f hl a b
      rw [List.finRange_succ, List.flatMap_cons]
      refine Fin.cases ?_ ?_ a
      · simp only [Fin.val_zero, zero_mul, zero_add, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by rw [hl]; exact b.2)]
      · intro a'
        have hlen0 : (f 0).length = k := hl 0
        have hge : (f 0).length ≤ a'.succ.1 * k + b.1 := by
          rw [hlen0, Fin.val_succ, Nat.add_one_mul]; omega
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right hge]
        have hsub : a'.succ.1 * k + b.1 - (f 0).length = a'.1 * k + b.1 := by
          rw [hlen0, Fin.val_succ, Nat.add_one_mul]; omega
        rw [hsub, List.flatMap_map]
        simpa [List.getD_eq_getElem?_getD] using ih (fun x ↦ f x.succ) (fun x ↦ hl x.succ) a' b
  have hmain := h1 k (fun r ↦ (List.finRange k).map fun c ↦ M r c) (fun _ ↦ by simp) i j
  rw [flatMatrix, hmain, List.getD_eq_getElem _ _ (by simp)]
  simp

private lemma getElem_flatMatrix {R : Type*} {k : ℕ} (M : Matrix (Fin k) (Fin k) R)
    (i j : Fin k) (h : i.1 * k + j.1 < (flatMatrix M).length) :
    (flatMatrix M)[i.1 * k + j.1] = M i j := by
  have := getD_flatMatrix M i j (M i j)
  rwa [List.getD_eq_getElem _ _ h] at this

private lemma flatMatrix_injective {R : Type*} {k : ℕ} :
    Function.Injective (flatMatrix (R := R) (k := k)) := by
  intro A B h; ext i j
  rw [← getD_flatMatrix A i j (A i j), h, getD_flatMatrix]

/-- Binary framed encoding of a square integer matrix (unary dimension + framed binary entry
list). -/
def encodeIntSquareMatrix (A : IntSquareMatrix) : List Bool :=
  Computability.encodeFramedBoolLists
    [ List.replicate A.dim true,
      Computability.encodeBinaryIntList
        ((List.finRange A.dim).flatMap fun i ↦ (List.finRange A.dim).map fun j ↦ A.mat i j) ]

/-- Definitional expansion of `encodeIntSquareMatrix`. -/
theorem encodeIntSquareMatrix_def (A : IntSquareMatrix) :
    encodeIntSquareMatrix A =
      Computability.encodeFramedBoolLists
        [ List.replicate A.dim true,
          Computability.encodeBinaryIntList
            ((List.finRange A.dim).flatMap fun i ↦
              (List.finRange A.dim).map fun j ↦ A.mat i j) ] := by rfl

/-- `encodeIntSquareMatrix` is injective. -/
theorem encodeIntSquareMatrix_injective : Function.Injective encodeIntSquareMatrix := by
  intro ⟨k₁, A₁⟩ ⟨k₂, A₂⟩ h
  have hls := encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at hls
  have hk : k₁ = k₂ := by simpa using congrArg List.length hls.1
  subst hk
  have hmat : A₁ = A₂ := flatMatrix_injective (encodeBinaryIntList_injective hls.2)
  subst hmat; rfl

/-- A square rational matrix bundled with its dimension. -/
@[ext]
structure RatSquareMatrix where
  /-- Dimension of the square rational matrix. -/
  dim : ℕ
  /-- Rational entries of the square matrix. -/
  mat : Matrix (Fin dim) (Fin dim) ℚ

/-- Binary framed encoding of a square rational matrix (unary dimension + framed binary rational
entry list). -/
def encodeRatSquareMatrix (Q : RatSquareMatrix) : List Bool :=
  Computability.encodeFramedBoolLists
    [ List.replicate Q.dim true,
      Computability.encodeBinaryRatList
        ((List.finRange Q.dim).flatMap fun i ↦ (List.finRange Q.dim).map fun j ↦ Q.mat i j) ]

/-- Definitional expansion of `encodeRatSquareMatrix`. -/
theorem encodeRatSquareMatrix_def (Q : RatSquareMatrix) :
    encodeRatSquareMatrix Q =
      Computability.encodeFramedBoolLists
        [ List.replicate Q.dim true,
          Computability.encodeBinaryRatList
            ((List.finRange Q.dim).flatMap fun i ↦
              (List.finRange Q.dim).map fun j ↦ Q.mat i j) ] := by rfl

/-- `encodeRatSquareMatrix` is injective. -/
theorem encodeRatSquareMatrix_injective : Function.Injective encodeRatSquareMatrix := by
  intro ⟨k₁, Q₁⟩ ⟨k₂, Q₂⟩ h
  have hls := encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at hls
  have hk : k₁ = k₂ := by simpa using congrArg List.length hls.1
  subst hk
  have hmat : Q₁ = Q₂ := flatMatrix_injective (encodeBinaryRatList_injective hls.2)
  subst hmat; rfl

/-- Row-wise denominator clearing: multiplies each row `i` of `Q` by the positive integer
`∏ j', (Q.mat i j').den`, producing an integer matrix with the same determinant sign. -/
def clearRowDenominators (Q : RatSquareMatrix) : IntSquareMatrix where
  dim := Q.dim
  mat := Matrix.of fun i j ↦
    (Q.mat i j).num * ∏ j' ∈ Finset.univ.erase j, ((Q.mat i j').den : ℤ)

private lemma clearRowDenominators_cast_det (Q : RatSquareMatrix) :
    ((clearRowDenominators Q).mat.det : ℚ) =
      (∏ i : Fin Q.dim, ∏ j' : Fin Q.dim, ((Q.mat i j').den : ℚ)) * Q.mat.det := by
  rcases Q with ⟨k, M⟩
  unfold clearRowDenominators
  dsimp only
  let c : Fin k → ℚ := fun i ↦ ∏ j' : Fin k, ((M i j').den : ℚ)
  have hmap : (Matrix.of fun i j : Fin k ↦
      (M i j).num * ∏ j' ∈ Finset.univ.erase j, ((M i j').den : ℤ)).map (Int.castRingHom ℚ) =
      Matrix.diagonal c * M := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, Matrix.of_apply,
      Matrix.diagonal_mul, Int.cast_mul, Int.cast_prod, Int.cast_natCast, c]
    have hsplit : ∏ j' : Fin k, ((M i j').den : ℚ) =
        ((M i j).den : ℚ) * ∏ j' ∈ Finset.univ.erase j, ((M i j').den : ℚ) :=
      (Finset.mul_prod_erase Finset.univ (fun j' ↦ ((M i j').den : ℚ)) (Finset.mem_univ j)).symm
    have hq : ((M i j).num : ℚ) = ((M i j).den : ℚ) * M i j := by
      rw [mul_comm, Rat.mul_den_eq_num]
    rw [hsplit, hq]; ring
  have hdet : ((Matrix.of fun i j : Fin k ↦
      (M i j).num * ∏ j' ∈ Finset.univ.erase j, ((M i j').den : ℤ)).det : ℚ) =
      ((Matrix.of fun i j : Fin k ↦
        (M i j).num * ∏ j' ∈ Finset.univ.erase j, ((M i j').den : ℤ)).map
          (Int.castRingHom ℚ)).det :=
    (Int.castRingHom ℚ).map_det _
  rw [hdet, hmap, Matrix.det_mul, Matrix.det_diagonal]

private lemma prod_pos_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 0 < f i) :
    0 < ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_pos (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma clearRowDenominators_factor_pos (Q : RatSquareMatrix) :
    (0 : ℚ) < ∏ i : Fin Q.dim, ∏ j' : Fin Q.dim, ((Q.mat i j').den : ℚ) :=
  prod_pos_rat _ _ fun i _ ↦ prod_pos_rat _ _ fun j' _ ↦ Nat.cast_pos.mpr (Q.mat i j').den_pos

/-- Row-wise denominator clearing preserves strict positivity of the determinant. -/
theorem det_clearRowDenominators_pos_iff (Q : RatSquareMatrix) :
    0 < (clearRowDenominators Q).mat.det ↔ 0 < Q.mat.det := by
  have hf := clearRowDenominators_factor_pos Q; have hc := clearRowDenominators_cast_det Q
  have hi : (0 : ℤ) < (clearRowDenominators Q).mat.det ↔
      (0 : ℚ) < ((clearRowDenominators Q).mat.det : ℚ) := by exact_mod_cast Iff.rfl
  rw [hi, hc]; constructor <;> intro h <;> nlinarith

/-- Row-wise denominator clearing preserves nonnegativity of the determinant. -/
theorem det_clearRowDenominators_nonneg_iff (Q : RatSquareMatrix) :
    0 ≤ (clearRowDenominators Q).mat.det ↔ 0 ≤ Q.mat.det := by
  have hf := clearRowDenominators_factor_pos Q; have hc := clearRowDenominators_cast_det Q
  have hi : (0 : ℤ) ≤ (clearRowDenominators Q).mat.det ↔
      (0 : ℚ) ≤ ((clearRowDenominators Q).mat.det : ℚ) := by exact_mod_cast Iff.rfl
  rw [hi, hc]; constructor <;> intro h <;> nlinarith

/-- Row-wise denominator clearing preserves strict negativity of the determinant. -/
theorem det_clearRowDenominators_lt_zero_iff (Q : RatSquareMatrix) :
    (clearRowDenominators Q).mat.det < 0 ↔ Q.mat.det < 0 := by
  have hf := clearRowDenominators_factor_pos Q; have hc := clearRowDenominators_cast_det Q
  have hi : (clearRowDenominators Q).mat.det < (0 : ℤ) ↔
      ((clearRowDenominators Q).mat.det : ℚ) < (0 : ℚ) := by exact_mod_cast Iff.rfl
  rw [hi, hc]; constructor <;> intro h <;> nlinarith

/-- Row-wise denominator clearing preserves nonpositivity of the determinant. -/
theorem det_clearRowDenominators_le_zero_iff (Q : RatSquareMatrix) :
    (clearRowDenominators Q).mat.det ≤ 0 ↔ Q.mat.det ≤ 0 := by
  have hf := clearRowDenominators_factor_pos Q; have hc := clearRowDenominators_cast_det Q
  have hi : (clearRowDenominators Q).mat.det ≤ (0 : ℤ) ↔
      ((clearRowDenominators Q).mat.det : ℚ) ≤ (0 : ℚ) := by exact_mod_cast Iff.rfl
  rw [hi, hc]; constructor <;> intro h <;> nlinarith

/-! ### Section 2: Polynomial-Time Combinator Helpers -/

section PolyHelpers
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
private lemma of_raw {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := M.outputsFun }⟩
private lemma plen {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))
private lemma pbit {f : α → Bool} (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ [f x]) :=
  hf.comp computableInPolyTime_list_encodeBool_to_list
private lemma pgetD {L : α → List Bool} {i : α → ℕ}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (L x).getD (i x) false) :=
  (hL.prodMk hi).comp computableInPolyTime_list_getD
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end PolyHelpers

/-- Raw framed element extraction on an arbitrary bitstring `L`. -/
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
  have hchunk := ComputableInPolyTime.ite hcond
    (pbit (pgetD hL1 (padd (pmul (pconst 2) hp1) (pconst 1)))) (pconst [])
  exact ((pdiv (plen hL0) (pconst 2)).build_flatMap_bool hchunk).of_eq fun ⟨_, _⟩ ↦ rfl

private lemma computableInPolyTime_evalBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat evalBits := by
  let step : (List Bool × ℕ) × List Bool → List Bool :=
    fun p ↦ if p.1.1.getD p.1.2 false then List.replicate (p.1.2 + 1) true else p.2
  have hinv : ∀ L k, iterUnary step (fun _ ↦ []) L k = List.replicate (effBitLenAux L k) true := by
    intro L k; induction k with
    | zero => simp [effBitLenAux_zero]
    | succ k ih => rw [iterUnary_succ, ih]; simp only [step, effBitLenAux_succ]; split_ifs <;> rfl
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite (pgetD (pfst.comp pfst) (pfst.comp psnd))
      (((padd (pfst.comp psnd) (pconst 1)).prodMk (pconst true)).comp
        computableInPolyTime_list_replicate) psnd
  have heff : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ effBitLenAux L L.length) := by
    have hiter := (plen (computableInPolyTime_id (id : List Bool → List Bool))).iterate_unary
      (pconst []) hstep Polynomial.X fun L j hj ↦ by
        rw [hinv, List.length_replicate, Polynomial.eval_X]; exact (effBitLenAux_le L j).trans hj
    exact (plen hiter).of_eq fun L ↦ by simp [hinv]
  exact of_raw (((heff.build_bool_list (pgetD pfst psnd)).of_eq fun L ↦
    (trimTrailingFalse_def L).symm).of_eq fun L ↦ trimTrailingFalse_eq_encodeBinaryNat L)

private lemma computableInPolyTime_evalIntBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryInt evalIntBits := by
  have hmag : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryInt
      (fun Z ↦ (evalBits Z.tail : ℤ)) :=
    (computableInPolyTime_list_tail.comp computableInPolyTime_evalBits).comp
      computableInPolyTime_int_ofNat
  exact (ComputableInPolyTime.ite computableInPolyTime_list_headD
    (hmag.comp computableInPolyTime_binaryInt_neg) hmag).of_eq fun Z ↦ (evalIntBits_def Z).symm

private lemma computableInPolyTime_binaryInt_to_signed :
    ComputableInPolyTime encodeBinaryInt encodeSignedBinaryInt id := by
  have hzero := ((computableInPolyTime_id encodeBinaryInt).prodMk (pconst (0 : ℤ))).comp
    computableInPolyTime_binaryInt_eq
  exact of_raw ((ComputableInPolyTime.ite hzero (pconst [])
    (to_raw (computableInPolyTime_id encodeBinaryInt))).of_eq fun z ↦ by
      rw [encodeSignedBinaryInt_def, encodeBinaryInt_def]; by_cases hz : z = 0 <;> simp [hz])

private lemma computableInPolyTime_signed_to_binaryInt :
    ComputableInPolyTime encodeSignedBinaryInt encodeBinaryInt id := by
  have hraw0 := to_raw (computableInPolyTime_id encodeSignedBinaryInt)
  exact of_raw ((ComputableInPolyTime.ite (peq (plen hraw0) (pconst 0)) (pconst [false])
    hraw0).of_eq fun z ↦ by
      rw [encodeSignedBinaryInt_def, encodeBinaryInt_def]
      by_cases hz : z = 0
      · subst hz; simp
      · simp [hz])

private lemma computableInPolyTime_binaryInt_ediv :
    ComputableInPolyTime (encodeProdList encodeBinaryInt encodeBinaryInt) encodeBinaryInt
      (fun p : ℤ × ℤ ↦ p.1 / p.2) :=
  (((pfst.comp computableInPolyTime_binaryInt_to_signed).prodMk
    (psnd.comp computableInPolyTime_binaryInt_to_signed)).comp
    computableInPolyTime_ediv_int).comp computableInPolyTime_signed_to_binaryInt

/-- The least index `r < n` with `P r = true`, or `n` if no such index exists. -/
private def firstTrue (n : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range n).filter fun j ↦ !((List.range (j + 1)).any P)).length

private lemma firstTrue_le (n : ℕ) (P : ℕ → Bool) : firstTrue n P ≤ n := by
  simpa [firstTrue] using
    List.length_filter_le (fun j ↦ !((List.range (j + 1)).any P)) (List.range n)

private lemma firstTrue_eq_of_forall_false (n : ℕ) (P : ℕ → Bool)
    (h : ∀ i < n, P i = false) : firstTrue n P = n := by
  unfold firstTrue
  have hf : (List.range n).filter (fun j ↦ !((List.range (j + 1)).any P)) = List.range n := by
    rw [List.filter_eq_self]; intro j hj; rw [List.mem_range] at hj
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range]
    intro i hi; simp [h i (by omega)]
  rw [hf, List.length_range]

private lemma firstTrue_eq_of_least {n r : ℕ} {P : ℕ → Bool}
    (hr : r < n) (hPr : P r = true) (hmin : ∀ i < r, P i = false) : firstTrue n P = r := by
  unfold firstTrue
  have hsplit : List.range n = List.range r ++ (List.range (n - r)).map (r + ·) := by
    have := @List.range_add r (n - r); rwa [Nat.add_sub_of_le (Nat.le_of_lt hr)] at this
  rw [hsplit, List.filter_append]
  have h1 : (List.range r).filter (fun j ↦ !((List.range (j + 1)).any P)) = List.range r := by
    rw [List.filter_eq_self]; intro j hj; rw [List.mem_range] at hj
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range]
    intro i hi; simp [hmin i (by omega)]
  have h2 : ((List.range (n - r)).map (r + ·)).filter
      (fun j ↦ !((List.range (j + 1)).any P)) = [] := by
    rw [List.filter_eq_nil_iff]; intro j hj; rw [List.mem_map] at hj
    rcases hj with ⟨t, _, rfl⟩
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, List.mem_range]
    exact ⟨r, by omega, hPr⟩
  rw [h1, h2, List.append_nil, List.length_range]

private lemma firstTrue_eq_find {n : ℕ} {P : ℕ → Bool} (hex : ∃ r < n, P r = true) :
    firstTrue n P = Nat.find hex := by
  have hr := Nat.find_spec hex
  refine firstTrue_eq_of_least hr.1 hr.2 fun i hi ↦ ?_
  cases hPi : P i
  · rfl
  · exact (Nat.find_min hex hi ⟨by omega, hPi⟩).elim

private lemma firstTrue_lt_spec {n : ℕ} {P : ℕ → Bool} (h : firstTrue n P < n) :
    P (firstTrue n P) = true := by
  by_cases hex : ∃ r < n, P r = true
  · rw [firstTrue_eq_find hex]; exact (Nat.find_spec hex).2
  · exfalso
    have := firstTrue_eq_of_forall_false n P fun i hi ↦ by
      cases hPi : P i
      · rfl
      · exact (hex ⟨i, hi, hPi⟩).elim
    omega

private lemma firstTrue_eq_bound_implies {n : ℕ} {P : ℕ → Bool} (h : firstTrue n P = n) :
    ∀ i < n, P i = false := fun i hi ↦ by
  cases hPi : P i
  · rfl
  · exfalso
    have hex : ∃ r < n, P r = true := ⟨i, hi, hPi⟩
    have := firstTrue_eq_find hex; have := (Nat.find_spec hex).1; omega

private lemma computableInPolyTime_firstTrue {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrue (bound x) (fun i ↦ P (x, i))) := by
  let enc := encodeProdList ea unaryUnit
  have hsucc : ComputableInPolyTime enc unaryUnit (fun p : α × ℕ ↦ p.2 + 1) :=
    psnd.comp computableInPolyTime_succ_unary
  have hP' : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q : (α × ℕ) × ℕ ↦ P (q.1.1, q.2)) := ((pfst.comp pfst).prodMk psnd).comp hP
  exact (hbound.count_lt (hsucc.exists_lt hP').not).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_framed2 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f₀ f₁ : α → List Bool}
    (h₀ : ComputableInPolyTime ea (id : List Bool → List Bool) f₀)
    (h₁ : ComputableInPolyTime ea (id : List Bool → List Bool) f₁) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeFramedBoolLists [f₀ x, f₁ x]) :=
  to_raw ((h₀.prodMk ((h₁.prodMk (pconst ([] : List (List Bool)))).comp
    computableInPolyTime_framedBoolLists_cons)).comp computableInPolyTime_framedBoolLists_cons)

private lemma computableInPolyTime_framed4 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f₀ f₁ f₂ f₃ : α → List Bool}
    (h₀ : ComputableInPolyTime ea (id : List Bool → List Bool) f₀)
    (h₁ : ComputableInPolyTime ea (id : List Bool → List Bool) f₁)
    (h₂ : ComputableInPolyTime ea (id : List Bool → List Bool) f₂)
    (h₃ : ComputableInPolyTime ea (id : List Bool → List Bool) f₃) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeFramedBoolLists [f₀ x, f₁ x, f₂ x, f₃ x]) := by
  have hc3 := (h₃.prodMk (pconst ([] : List (List Bool)))).comp
    computableInPolyTime_framedBoolLists_cons
  have hc2 := (h₂.prodMk hc3).comp computableInPolyTime_framedBoolLists_cons
  have hc1 := (h₁.prodMk hc2).comp computableInPolyTime_framedBoolLists_cons
  exact to_raw ((h₀.prodMk hc1).comp computableInPolyTime_framedBoolLists_cons)

/-! ### Section 3: Algebraic Correctness of Bareiss Fraction-Free Elimination -/

private def leadingMinor {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (p : ℕ) (hp : p ≤ k) : ℤ :=
  (A.submatrix (Fin.castLE hp) (Fin.castLE hp)).det

private def borderedEntry {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (p : ℕ) (hp : p ≤ k)
    (i j : Fin k) : ℤ :=
  (Matrix.fromBlocks
    (A.submatrix (Fin.castLE hp) (Fin.castLE hp))
    (Matrix.of fun (r : Fin p) (_ : Fin 1) ↦ A (Fin.castLE hp r) j)
    (Matrix.of fun (_ : Fin 1) (c : Fin p) ↦ A i (Fin.castLE hp c))
    (Matrix.of fun (_ _ : Fin 1) ↦ A i j)).det

private lemma leadingMinor_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) :
    leadingMinor A 0 (Nat.zero_le k) = 1 := by simp [leadingMinor]

private lemma leadingMinor_full {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) :
    leadingMinor A k (le_refl k) = A.det := by simp [leadingMinor]

private lemma borderedEntry_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) :
    borderedEntry A 0 (Nat.zero_le k) i j = A i j := by
  unfold borderedEntry
  have h := congrFun (congrFun (Matrix.borderedMinor_zero
    (A.submatrix (Fin.castLE (Nat.zero_le k)) (Fin.castLE (Nat.zero_le k)))
    (Matrix.of fun (r : Fin 0) (_ : Fin 1) ↦ A (Fin.castLE (Nat.zero_le k) r) j)
    (Matrix.of fun (_ : Fin 1) (c : Fin 0) ↦ A i (Fin.castLE (Nat.zero_le k) c))
    (Matrix.of fun (_ _ : Fin 1) ↦ A i j)) 0) 0
  rw [Matrix.borderedMinor_apply] at h; simpa using h

private lemma borderedEntry_diag {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (p : ℕ) (hp : p < k) :
    borderedEntry A p (Nat.le_of_lt hp) ⟨p, hp⟩ ⟨p, hp⟩ = leadingMinor A (p + 1) hp := by
  unfold borderedEntry leadingMinor
  have hre : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks
        (A.submatrix (Fin.castLE (Nat.le_of_lt hp)) (Fin.castLE (Nat.le_of_lt hp)))
        (Matrix.of fun (r : Fin p) (_ : Fin 1) ↦ A (Fin.castLE (Nat.le_of_lt hp) r) ⟨p, hp⟩)
        (Matrix.of fun (_ : Fin 1) (c : Fin p) ↦ A ⟨p, hp⟩ (Fin.castLE (Nat.le_of_lt hp) c))
        (Matrix.of fun (_ _ : Fin 1) ↦ A ⟨p, hp⟩ ⟨p, hp⟩)) =
      A.submatrix (Fin.castLE hp) (Fin.castLE hp) := by
    ext x y
    obtain ⟨x', rfl⟩ := finSumFinEquiv.surjective x; obtain ⟨y', rfl⟩ := finSumFinEquiv.surjective y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases x' with r | r <;> rcases y' with c | c
    · simp [finSumFinEquiv]; congr 1
    · fin_cases c; simp [finSumFinEquiv]; congr 1
    · fin_cases r; simp [finSumFinEquiv]; congr 1
    · fin_cases r; fin_cases c; simp [finSumFinEquiv]; congr 1
  rw [← hre, Matrix.det_reindex_self]

private lemma swap_castLE_eq {k p : ℕ} (hp : p < k) (r : Fin k) (hr : p ≤ r.1) (a : Fin p) :
    Equiv.swap (⟨p, hp⟩ : Fin k) r (Fin.castLE (Nat.le_of_lt hp) a) =
      Fin.castLE (Nat.le_of_lt hp) a :=
  Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)

private lemma leadingMinor_swap_rows {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (p : ℕ) (hp : p < k) (r : Fin k) (hr : p ≤ r.1) :
    leadingMinor (A.submatrix (Equiv.swap ⟨p, hp⟩ r) id) p (Nat.le_of_lt hp) =
      leadingMinor A p (Nat.le_of_lt hp) := by
  unfold leadingMinor; congr 1; ext a b
  simp [Matrix.submatrix_apply, swap_castLE_eq hp r hr]

private lemma borderedEntry_swap_rows {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (p : ℕ) (hp : p < k) (r : Fin k) (hr : p ≤ r.1) (i j : Fin k) :
    borderedEntry (A.submatrix (Equiv.swap ⟨p, hp⟩ r) id) p (Nat.le_of_lt hp) i j =
      borderedEntry A p (Nat.le_of_lt hp) (Equiv.swap ⟨p, hp⟩ r i) j := by
  unfold borderedEntry; congr 1; ext x y
  cases x with
  | inl a => cases y <;> simp [Matrix.submatrix_apply, swap_castLE_eq hp r hr]
  | inr _ => cases y <;> simp [Matrix.submatrix_apply]

/-- Bareiss exact condensation identity (`q = 2` instance of `Matrix.det_borderedMinor`). -/
private lemma bareiss_step_identity {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (p : ℕ) (hp : p < k) (i j : Fin k) :
    borderedEntry A p (Nat.le_of_lt hp) ⟨p, hp⟩ ⟨p, hp⟩ *
        borderedEntry A p (Nat.le_of_lt hp) i j -
      borderedEntry A p (Nat.le_of_lt hp) i ⟨p, hp⟩ *
        borderedEntry A p (Nat.le_of_lt hp) ⟨p, hp⟩ j =
      leadingMinor A p (Nat.le_of_lt hp) * borderedEntry A (p + 1) hp i j := by
  let row2 : Fin 2 → Fin k := ![⟨p, hp⟩, i]; let col2 : Fin 2 → Fin k := ![⟨p, hp⟩, j]
  let A₀ := A.submatrix (Fin.castLE (Nat.le_of_lt hp)) (Fin.castLE (Nat.le_of_lt hp))
  let B : Matrix (Fin p) (Fin 2) ℤ :=
    Matrix.of fun r c ↦ A (Fin.castLE (Nat.le_of_lt hp) r) (col2 c)
  let C : Matrix (Fin 2) (Fin p) ℤ :=
    Matrix.of fun r c ↦ A (row2 r) (Fin.castLE (Nat.le_of_lt hp) c)
  let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun r c ↦ A (row2 r) (col2 c)
  have hcond := Matrix.det_borderedMinor A₀ B C D (by norm_num : 1 ≤ 2)
  have hbm : ∀ a b : Fin 2, Matrix.borderedMinor A₀ B C D a b =
      borderedEntry A p (Nat.le_of_lt hp) (row2 a) (col2 b) := fun a b ↦ by
    rw [Matrix.borderedMinor_apply]; rfl
  have hlhs : (Matrix.borderedMinor A₀ B C D).det =
      borderedEntry A p (Nat.le_of_lt hp) ⟨p, hp⟩ ⟨p, hp⟩ *
        borderedEntry A p (Nat.le_of_lt hp) i j -
      borderedEntry A p (Nat.le_of_lt hp) i ⟨p, hp⟩ *
        borderedEntry A p (Nat.le_of_lt hp) ⟨p, hp⟩ j := by
    rw [Matrix.det_fin_two, hbm 0 0, hbm 1 1, hbm 0 1, hbm 1 0]
    simp only [row2, col2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  let e : Fin p ⊕ Fin 2 ≃ Fin (p + 1) ⊕ Fin 1 :=
    { toFun := fun | .inl t => .inl t.castSucc | .inr 0 => .inl (Fin.last p) | .inr 1 => .inr 0
      invFun := fun | .inl t => Fin.lastCases (.inr 0) .inl t | .inr _ => .inr 1
      left_inv := fun
        | .inl t => by simp [Fin.lastCases_castSucc]
        | .inr 0 => by simp [Fin.lastCases_last]
        | .inr 1 => rfl
      right_inv := fun
        | .inl t => Fin.lastCases (by simp [Fin.lastCases_last])
            (fun s ↦ by simp [Fin.lastCases_castSucc]) t
        | .inr a => by fin_cases a; rfl }
  have hre : Matrix.reindex e e (Matrix.fromBlocks A₀ B C D) =
      Matrix.fromBlocks (A.submatrix (Fin.castLE hp) (Fin.castLE hp))
        (Matrix.of fun (r : Fin (p + 1)) (_ : Fin 1) ↦ A (Fin.castLE hp r) j)
        (Matrix.of fun (_ : Fin 1) (c : Fin (p + 1)) ↦ A i (Fin.castLE hp c))
        (Matrix.of fun (_ _ : Fin 1) ↦ A i j) := by
    ext x y; obtain ⟨x', rfl⟩ := e.surjective x; obtain ⟨y', rfl⟩ := e.surjective y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases x' with r | r <;> rcases y' with c | c
    · simp [e, A₀]
    · fin_cases c
      · simp [e, B, col2]; congr 1
      · simp [e, B, col2]
    · fin_cases r
      · simp [e, C, row2]; congr 1
      · simp [e, C, row2]
    · fin_cases r <;> fin_cases c
      · simp [e, D, row2, col2]; congr 1
      · simp [e, D, row2, col2]; congr 1
      · simp [e, D, row2, col2]; congr 1
      · simp [e, D, row2, col2]
  have hdet_eq : (Matrix.fromBlocks A₀ B C D).det = borderedEntry A (p + 1) hp i j := by
    unfold borderedEntry; rw [← hre, Matrix.det_reindex_self]
  rw [← hlhs, hcond, pow_one, hdet_eq]; rfl

private lemma borderedEntry_eq_zero_of_lt {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (p : ℕ) (hp : p ≤ k) (i j : Fin k) (hi : i.1 < p) : borderedEntry A p hp i j = 0 := by
  unfold borderedEntry
  apply Matrix.det_zero_of_row_eq (i := Sum.inl ⟨i.1, hi⟩) (j := Sum.inr 0) (by simp)
  ext y; cases y <;> simp

/-- If the leading `p × p` principal minor is nonzero and every `(p + 1) × (p + 1)` bordered minor
in column `p` for rows `r ≥ p` vanishes, then `A.det = 0`. -/
private lemma det_eq_zero_of_borderedEntry_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (p : ℕ) (hp : p < k) (hlead : leadingMinor A p (Nat.le_of_lt hp) ≠ 0)
    (hcol : ∀ r : Fin k, p ≤ r.1 → borderedEntry A p (Nat.le_of_lt hp) r ⟨p, hp⟩ = 0) :
    A.det = 0 := by
  let A₀ := A.submatrix (Fin.castLE (Nat.le_of_lt hp)) (Fin.castLE (Nat.le_of_lt hp))
  let b : Matrix (Fin p) (Fin 1) ℤ :=
    Matrix.of fun r _ ↦ A (Fin.castLE (Nat.le_of_lt hp) r) ⟨p, hp⟩
  let w : Fin p → ℤ := fun t ↦ (A₀.adjugate * b) t 0
  have hrel : ∀ r : Fin k, A₀.det * A r ⟨p, hp⟩ =
      ∑ t : Fin p, w t * A r (Fin.castLE (Nat.le_of_lt hp) t) := by
    intro r
    let c : Matrix (Fin 1) (Fin p) ℤ :=
      Matrix.of fun _ t ↦ A r (Fin.castLE (Nat.le_of_lt hp) t)
    let D : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ A r ⟨p, hp⟩
    have hbm := congrFun (congrFun (Matrix.borderedMinor_eq_smul_sub_mul_adjugate_mul A₀ b c D) 0) 0
    have hzero : Matrix.borderedMinor A₀ b c D 0 0 = 0 := by
      rw [Matrix.borderedMinor_apply]
      change borderedEntry A p (Nat.le_of_lt hp) r ⟨p, hp⟩ = 0
      by_cases hr : r.1 < p
      · exact borderedEntry_eq_zero_of_lt A p (Nat.le_of_lt hp) r ⟨p, hp⟩ hr
      · exact hcol r (Nat.le_of_not_lt hr)
    rw [hzero] at hbm
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc,
      Matrix.mul_apply, c, D, Matrix.of_apply] at hbm
    rw [sub_eq_zero.mp hbm.symm]
    exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  have hscale : (A.updateCol ⟨p, hp⟩ (A₀.det • fun r ↦ A r ⟨p, hp⟩)).det = A₀.det * A.det := by
    rw [Matrix.det_updateCol_smul]; simp [Matrix.updateCol_eq_self]
  let M : Matrix (Fin k) (Fin k) ℤ := A.updateCol ⟨p, hp⟩ (A₀.det • fun r ↦ A r ⟨p, hp⟩)
  have hstep : ∀ s : Finset (Fin p),
      (M.updateCol ⟨p, hp⟩
        (fun r ↦ M r ⟨p, hp⟩ - ∑ t ∈ s, w t * A r (Fin.castLE (Nat.le_of_lt hp) t))).det =
      M.det := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [Matrix.updateCol_eq_self]
    | insert a s ha ih =>
      let M₁ := M.updateCol ⟨p, hp⟩
        (fun r ↦ M r ⟨p, hp⟩ - ∑ t ∈ s, w t * A r (Fin.castLE (Nat.le_of_lt hp) t))
      have hne : (⟨p, hp⟩ : Fin k) ≠ Fin.castLE (Nat.le_of_lt hp) a := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hcol_a : ∀ r, M₁ r (Fin.castLE (Nat.le_of_lt hp) a) =
          A r (Fin.castLE (Nat.le_of_lt hp) a) := fun r ↦ by
        simp [M₁, M, Matrix.updateCol_ne hne.symm]
      have hsub : M.updateCol ⟨p, hp⟩
          (fun r ↦ M r ⟨p, hp⟩ - ∑ t ∈ insert a s, w t * A r (Fin.castLE (Nat.le_of_lt hp) t)) =
          M₁.updateCol ⟨p, hp⟩
            (fun r ↦ M₁ r ⟨p, hp⟩ + (-w a) * M₁ r (Fin.castLE (Nat.le_of_lt hp) a)) := by
        ext r j
        by_cases hj : j = ⟨p, hp⟩
        · subst hj; simp only [Matrix.updateCol_self, Finset.sum_insert ha, hcol_a, M₁]; ring
        · simp [M₁, Matrix.updateCol_ne hj]
      rw [hsub]
      have hdet := Matrix.det_updateCol_add_smul_self M₁ hne (-w a)
      simp only [smul_eq_mul] at hdet
      rw [hdet]; exact ih
  have hzero_mat : M.updateCol ⟨p, hp⟩
      (fun r ↦ M r ⟨p, hp⟩ - ∑ t ∈ Finset.univ, w t * A r (Fin.castLE (Nat.le_of_lt hp) t)) =
      M.updateCol ⟨p, hp⟩ 0 := by
    ext r j; by_cases hj : j = ⟨p, hp⟩
    · subst hj
      simp only [Matrix.updateCol_self, M, Pi.smul_apply, smul_eq_mul, hrel r, sub_self,
        Pi.zero_apply]
    · simp [Matrix.updateCol_ne hj]
  have hMd : M.det = 0 := by
    have := hstep Finset.univ; rw [hzero_mat] at this; rw [← this]
    exact Matrix.det_eq_zero_of_column_eq_zero ⟨p, hp⟩ fun r ↦ by simp
  rw [hscale] at hMd; exact (mul_eq_zero.mp hMd).resolve_left hlead

private lemma natAbs_sum_le_sum_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma natAbs_det_le_two_pow {m L : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ i j, (B i j).natAbs ≤ 2 ^ L) : B.det.natAbs ≤ 2 ^ (m * m + L * m) := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ • ∏ i : Fin m, B (σ i) i).natAbs ≤ (2 ^ L) ^ m := by
    intro σ
    have h1 : (Equiv.Perm.sign σ • ∏ i : Fin m, B (σ i) i).natAbs =
        ∏ i : Fin m, (B (σ i) i).natAbs := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Int.natAbs_prod]
    rw [h1]
    calc ∏ i : Fin m, (B (σ i) i).natAbs ≤ ∏ _i : Fin m, 2 ^ L :=
          Finset.prod_le_prod fun i _ ↦ hB (σ i) i
      _ = (2 ^ L) ^ m := by simp
  have hcard : Fintype.card (Equiv.Perm (Fin m)) = m.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  calc (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, B (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ • ∏ i : Fin m, B (σ i) i).natAbs :=
        natAbs_sum_le_sum_natAbs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), (2 ^ L) ^ m := Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = m.factorial * (2 ^ L) ^ m := by simp [hcard]
    _ ≤ m ^ m * (2 ^ L) ^ m := Nat.mul_le_mul_right _ (Nat.factorial_le_pow m)
    _ ≤ (2 ^ m) ^ m * (2 ^ L) ^ m :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) m)
    _ = 2 ^ (m * m + L * m) := by rw [← pow_mul, ← pow_mul, ← pow_add]

private lemma entry_natAbs_le_two_pow (A : IntSquareMatrix) (i j : Fin A.dim) :
    (A.mat i j).natAbs ≤ 2 ^ (encodeIntSquareMatrix A).length := by
  have hlt : i.1 * A.dim + j.1 < (flatMatrix A.mat).length := by
    rw [length_flatMatrix]
    have h1 : (i.1 + 1) * A.dim ≤ A.dim * A.dim := Nat.mul_le_mul_right A.dim i.2
    rw [Nat.add_one_mul] at h1; omega
  have hmem : A.mat i j ∈ flatMatrix A.mat := by
    rw [← getElem_flatMatrix A.mat i j hlt]; exact List.getElem_mem hlt
  have hlen : (encodeBinaryIntList (flatMatrix A.mat)).length ≤
      (encodeIntSquareMatrix A).length := by
    unfold encodeIntSquareMatrix; rw [length_encodeFramedBoolLists]
    simp only [flatMatrix, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil]; omega
  exact ((List.le_sum_of_mem (List.mem_map_of_mem hmem)).trans
    (Nat.le_of_lt (intList_abs_sum_lt_two_pow (flatMatrix A.mat)))).trans
    (Nat.pow_le_pow_right (by norm_num) hlen)

private lemma dim_le_length_encodeIntSquareMatrix (A : IntSquareMatrix) :
    A.dim ≤ (encodeIntSquareMatrix A).length := by
  unfold encodeIntSquareMatrix; rw [length_encodeFramedBoolLists]
  simp only [List.map_cons, List.map_nil, List.length_replicate, List.sum_cons, List.sum_nil,
    add_zero, List.length_cons, List.length_nil]; omega

private lemma natAbs_minor_le (A : IntSquareMatrix) {m : ℕ} (hm : m ≤ A.dim)
    (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ r c, (B r c).natAbs ≤ 2 ^ (encodeIntSquareMatrix A).length) :
    B.det.natAbs ≤ 2 ^ (2 * (encodeIntSquareMatrix A).length ^ 2) := by
  have hmL : m ≤ (encodeIntSquareMatrix A).length :=
    hm.trans (dim_le_length_encodeIntSquareMatrix A)
  exact (natAbs_det_le_two_pow B hB).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

private lemma natAbs_leadingMinor_le (A : IntSquareMatrix) (π : Equiv.Perm (Fin A.dim))
    (p : ℕ) (hp : p ≤ A.dim) :
    (leadingMinor (A.mat.submatrix π id) p hp).natAbs ≤
      2 ^ (2 * (encodeIntSquareMatrix A).length ^ 2) :=
  natAbs_minor_le A hp _ fun r c ↦ entry_natAbs_le_two_pow A (π (Fin.castLE hp r)) (Fin.castLE hp c)

private lemma natAbs_borderedEntry_le (A : IntSquareMatrix) (π : Equiv.Perm (Fin A.dim))
    (p : ℕ) (hp : p < A.dim) (i j : Fin A.dim) :
    (borderedEntry (A.mat.submatrix π id) p (Nat.le_of_lt hp) i j).natAbs ≤
      2 ^ (2 * (encodeIntSquareMatrix A).length ^ 2) := by
  let M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks
        ((A.mat.submatrix π id).submatrix (Fin.castLE (Nat.le_of_lt hp))
          (Fin.castLE (Nat.le_of_lt hp)))
        (Matrix.of fun (r : Fin p) (_ : Fin 1) ↦ A.mat (π (Fin.castLE (Nat.le_of_lt hp) r)) j)
        (Matrix.of fun (_ : Fin 1) (c : Fin p) ↦ A.mat (π i) (Fin.castLE (Nat.le_of_lt hp) c))
        (Matrix.of fun (_ _ : Fin 1) ↦ A.mat (π i) j))
  have hdet : borderedEntry (A.mat.submatrix π id) p (Nat.le_of_lt hp) i j = M.det := by
    unfold borderedEntry; simp [M]
  rw [hdet]
  refine natAbs_minor_le A (m := p + 1) hp M fun a b ↦ ?_
  obtain ⟨a', rfl⟩ := finSumFinEquiv.surjective a; obtain ⟨b', rfl⟩ := finSumFinEquiv.surjective b
  simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases a' with
  | inl r =>
    cases b' with
    | inl c =>
      exact entry_natAbs_le_two_pow A (π (Fin.castLE (Nat.le_of_lt hp) r))
        (Fin.castLE (Nat.le_of_lt hp) c)
    | inr _ => exact entry_natAbs_le_two_pow A (π (Fin.castLE (Nat.le_of_lt hp) r)) j
  | inr _ =>
    cases b' with
    | inl c => exact entry_natAbs_le_two_pow A (π i) (Fin.castLE (Nat.le_of_lt hp) c)
    | inr _ => exact entry_natAbs_le_two_pow A (π i) j

/-! ### Section 4: Polynomial-Time Bareiss Algorithm for Integer Determinants -/

private def encodeBareissState (entries : List ℤ) (prevPivot : ℤ) (swapOdd isZero : Bool) :
    List Bool :=
  encodeFramedBoolLists
    [encodeBinaryIntList entries, encodeBinaryInt prevPivot, [swapOdd], [isZero]]

private def stEntry (st : List Bool) (idx : ℕ) : ℤ :=
  evalIntBits (framedGetD (framedGetD st 0) idx)

private def stPrevPivot (st : List Bool) : ℤ := evalIntBits (framedGetD st 1)
private def stSwapOdd (st : List Bool) : Bool := (framedGetD st 2).headD false
private def stIsZero (st : List Bool) : Bool := (framedGetD st 3).headD false

private lemma stEntry_encode (entries : List ℤ) (prev : ℤ) (sw iz : Bool) (idx : ℕ) :
    stEntry (encodeBareissState entries prev sw iz) idx = entries.getD idx 0 := by
  unfold stEntry encodeBareissState
  rw [framedGetD_encodeFramedBoolLists_eq]
  simp only [List.getD_cons_zero, encodeBinaryIntList_def, framedGetD_encodeFramedBoolLists_eq]
  by_cases h : idx < entries.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
      evalIntBits_encodeBinaryInt, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    simp [evalIntBits_def]

private lemma stPrevPivot_encode (entries : List ℤ) (prev : ℤ) (sw iz : Bool) :
    stPrevPivot (encodeBareissState entries prev sw iz) = prev := by
  unfold stPrevPivot encodeBareissState
  rw [framedGetD_encodeFramedBoolLists_eq]; simp [evalIntBits_encodeBinaryInt]

private lemma stSwapOdd_encode (entries : List ℤ) (prev : ℤ) (sw iz : Bool) :
    stSwapOdd (encodeBareissState entries prev sw iz) = sw := by
  unfold stSwapOdd encodeBareissState; rw [framedGetD_encodeFramedBoolLists_eq]; simp

private lemma stIsZero_encode (entries : List ℤ) (prev : ℤ) (sw iz : Bool) :
    stIsZero (encodeBareissState entries prev sw iz) = iz := by
  unfold stIsZero encodeBareissState; rw [framedGetD_encodeFramedBoolLists_eq]; simp

private def swapRowIdx (p r i : ℕ) : ℕ := if i = p then r else if i = r then p else i

private def bareissInit (A : IntSquareMatrix) : List Bool :=
  encodeBareissState (flatMatrix A.mat) 1 false false

private def bareissPivotRow (k p : ℕ) (st : List Bool) : ℕ :=
  firstTrue k fun r ↦ decide (p ≤ r) && !(decide (stEntry st (r * k + p) = 0))

private def bareissNewEntry (k p r : ℕ) (st : List Bool) (idx : ℕ) : ℤ :=
  let i := idx / k
  let j := idx % k
  if decide (p < i) && decide (p < j) then
    (stEntry st (r * k + p) * stEntry st (swapRowIdx p r i * k + j) -
      stEntry st (swapRowIdx p r i * k + p) * stEntry st (swapRowIdx p r p * k + j)) /
      stPrevPivot st
  else 0

private def bareissStep (arg : (IntSquareMatrix × ℕ) × List Bool) : List Bool :=
  let k := arg.1.1.dim
  let p := arg.1.2
  let st := arg.2
  if stIsZero st then st
  else
    let r := bareissPivotRow k p st
    if decide (r = k) then
      encodeBareissState [] (stPrevPivot st) (stSwapOdd st) true
    else
      let piv := stEntry st (r * k + p)
      let sw := if decide (r = p) then stSwapOdd st else !(stSwapOdd st)
      let newEntries := (List.range (k * k)).map (bareissNewEntry k p r st)
      encodeBareissState newEntries piv sw false

private def bareissExtract (st : List Bool) : ℤ :=
  if stIsZero st then 0 else if stSwapOdd st then -(stPrevPivot st) else stPrevPivot st

/-- Loop invariant for `iterUnary bareissStep bareissInit A p` at step `p ≤ A.dim`. -/
private def BareissInv (A : IntSquareMatrix) (p : ℕ) (hp : p ≤ A.dim) (st : List Bool) : Prop :=
  ∃ (entries : List ℤ) (prev : ℤ) (sw iz : Bool),
    st = encodeBareissState entries prev sw iz ∧
    prev.natAbs ≤ 2 ^ (2 * (encodeIntSquareMatrix A).length ^ 2) ∧
    (∀ z ∈ entries, z.natAbs ≤ 2 ^ (2 * (encodeIntSquareMatrix A).length ^ 2)) ∧
    entries.length ≤ A.dim * A.dim ∧
    (if iz then A.mat.det = 0
     else ∃ π : Equiv.Perm (Fin A.dim),
       sw = decide (Equiv.Perm.sign π = -1) ∧
       prev = leadingMinor (A.mat.submatrix π id) p hp ∧
       prev ≠ 0 ∧
       entries.length = A.dim * A.dim ∧
       ∀ i j : Fin A.dim, p ≤ i.1 → p ≤ j.1 →
         entries.getD (i.1 * A.dim + j.1) 0 =
           borderedEntry (A.mat.submatrix π id) p hp i j)

private lemma bareissInv_zero (A : IntSquareMatrix) :
    BareissInv A 0 (Nat.zero_le A.dim) (iterUnary bareissStep bareissInit A 0) := by
  refine ⟨flatMatrix A.mat, 1, false, false, ?_, Nat.one_le_two_pow, ?_, ?_, ?_⟩
  · simp [iterUnary_zero, bareissInit]
  · intro z hz
    have hlen : (encodeBinaryIntList (flatMatrix A.mat)).length ≤
        (encodeIntSquareMatrix A).length := by
      unfold encodeIntSquareMatrix; rw [length_encodeFramedBoolLists]
      simp only [flatMatrix, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil]; omega
    have h1 : 1 ≤ (encodeIntSquareMatrix A).length := by
      unfold encodeIntSquareMatrix; rw [length_encodeFramedBoolLists]; simp
    exact ((List.le_sum_of_mem (List.mem_map_of_mem hz)).trans
      (Nat.le_of_lt (intList_abs_sum_lt_two_pow (flatMatrix A.mat)))).trans
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  · rw [length_flatMatrix]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨1, by simp, by simp [leadingMinor_zero], by simp, length_flatMatrix A.mat, ?_⟩
    intro i j _ _; rw [getD_flatMatrix, borderedEntry_zero]; rfl

private lemma swapRowIdx_eq_swap {k : ℕ} (p : ℕ) (hp : p < k) (r i : Fin k) :
    swapRowIdx p r.1 i.1 = (Equiv.swap (⟨p, hp⟩ : Fin k) r i).1 := by
  unfold swapRowIdx
  by_cases h1 : i = ⟨p, hp⟩
  · subst h1; simp
  · have h1' : i.1 ≠ p := fun h ↦ h1 (Fin.ext h)
    by_cases h2 : i = r
    · subst h2; simp [h1']
    · have h2' : i.1 ≠ r.1 := fun h ↦ h2 (Fin.ext h)
      simp [h1', h2', Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma bareissInv_step (A : IntSquareMatrix) (p : ℕ) (hp : p < A.dim)
    (hinv : BareissInv A p (Nat.le_of_lt hp) (iterUnary bareissStep bareissInit A p)) :
    BareissInv A (p + 1) hp (iterUnary bareissStep bareissInit A (p + 1)) := by
  rw [iterUnary_succ]
  rcases hinv with ⟨entries, prev, sw, iz, hst, hprev_bd, hent_bd, hlen_le, hcore⟩
  rw [hst]
  cases iz with
  | true =>
    simp only [↓reduceIte] at hcore
    refine ⟨entries, prev, sw, true, ?_, hprev_bd, hent_bd, hlen_le, by simpa using hcore⟩
    simp [bareissStep, stIsZero_encode]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcore
    rcases hcore with ⟨π, hsw, hprev, hprev_ne, _, hent⟩
    let k := A.dim
    let st := encodeBareissState entries prev sw false
    let r := bareissPivotRow k p st
    have hr_le : r ≤ k := firstTrue_le k _
    by_cases hrk : r = k
    · have hcol_zero : ∀ row : Fin k, p ≤ row.1 →
          borderedEntry (A.mat.submatrix π id) p (Nat.le_of_lt hp) row ⟨p, hp⟩ = 0 := by
        intro row hrow
        have hfalse := firstTrue_eq_bound_implies hrk row.1 row.2
        simp only [decide_eq_true hrow, Bool.true_and, Bool.not_eq_false',
          decide_eq_true_eq] at hfalse
        dsimp only [st] at hfalse; rw [stEntry_encode] at hfalse
        rw [← hent row ⟨p, hp⟩ hrow (le_refl p)]; exact hfalse
      have hdet_sub : (A.mat.submatrix π id).det = 0 :=
        det_eq_zero_of_borderedEntry_zero (A.mat.submatrix π id) p hp (hprev ▸ hprev_ne) hcol_zero
      have hdetA : A.mat.det = 0 := by
        rw [Matrix.det_permute] at hdet_sub
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;>
          simpa [h1] using hdet_sub
      refine ⟨[], prev, sw, true, ?_, hprev_bd, by simp, Nat.zero_le _, by simpa using hdetA⟩
      simp [bareissStep, stIsZero_encode, stPrevPivot_encode, stSwapOdd_encode, r, hrk, st, k]
    · have hr_lt : r < k := lt_of_le_of_ne hr_le hrk
      have hspec := firstTrue_lt_spec hr_lt
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hspec
      rcases hspec with ⟨hp_le_r, hpiv_ne⟩
      have hp_le_r' : p ≤ r := hp_le_r
      have hpiv_ne' : stEntry st (r * k + p) ≠ 0 := hpiv_ne
      let rFin : Fin k := ⟨r, hr_lt⟩
      let pFin : Fin k := ⟨p, hp⟩
      let σ : Equiv.Perm (Fin k) := Equiv.swap pFin rFin
      let π' : Equiv.Perm (Fin k) := π * σ
      let A' : Matrix (Fin k) (Fin k) ℤ := A.mat.submatrix π id
      let A'' : Matrix (Fin k) (Fin k) ℤ := A.mat.submatrix π' id
      have hA'' : A'' = A'.submatrix σ id := by
        ext i j; simp [A'', A', π', Matrix.submatrix_apply]
      have hlead_eq : leadingMinor A'' p (Nat.le_of_lt hp) = prev := by
        rw [hA'', leadingMinor_swap_rows A' p hp rFin hp_le_r', ← hprev]
      have hswap_entry : ∀ i j : Fin k, p ≤ i.1 → p ≤ j.1 →
          stEntry st (swapRowIdx p r i.1 * k + j.1) =
            borderedEntry A'' p (Nat.le_of_lt hp) i j := by
        intro i j hi hj
        dsimp only [st]; rw [stEntry_encode, swapRowIdx_eq_swap p hp rFin i]
        have hsi : p ≤ (σ i).1 := by
          by_cases h1 : i = pFin
          · subst h1; simpa [σ] using hp_le_r'
          · by_cases h2 : i = rFin
            · subst h2; simp [σ, pFin]
            · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, hi]
        rw [hent (σ i) j hsi hj, hA'', borderedEntry_swap_rows A' p hp rFin hp_le_r' i j]
      have hpiv_eq : stEntry st (r * k + p) = leadingMinor A'' (p + 1) hp := by
        have h1 := hswap_entry pFin pFin (le_refl p) (le_refl p)
        have hsr : swapRowIdx p r p = r := by simp [swapRowIdx]
        rw [hsr] at h1; rw [h1, borderedEntry_diag A'' p hp]
      let newEntries : List ℤ := (List.range (k * k)).map (bareissNewEntry k p r st)
      let newSw : Bool := if decide (r = p) then sw else !sw
      have hst_next : bareissStep ((A, p), st) =
          encodeBareissState newEntries (stEntry st (r * k + p)) newSw false := by
        simp [bareissStep, stIsZero_encode, stSwapOdd_encode, r, hrk, st, k, newEntries, newSw]
      have hnew_get : ∀ i j : Fin k, p < i.1 → p < j.1 →
          newEntries.getD (i.1 * k + j.1) 0 = borderedEntry A'' (p + 1) hp i j := by
        intro i j hi hj
        have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le p) hp
        have hidx_lt : i.1 * k + j.1 < k * k := by
          have h1 : (i.1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k i.2
          rw [Nat.add_one_mul] at h1; omega
        have hdiv : (i.1 * k + j.1) / k = i.1 := by
          rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt j.2, add_zero]
        have hmod : (i.1 * k + j.1) % k = j.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        rw [List.getD_eq_getElem _ _ (by simp [newEntries, hidx_lt])]
        simp only [newEntries, bareissNewEntry, List.getElem_map, List.getElem_range, hdiv, hmod,
          decide_eq_true hi, decide_eq_true hj, Bool.and_self, ↓reduceIte]
        have h1 := hswap_entry pFin pFin (le_refl p) (le_refl p)
        rw [show swapRowIdx p r p = r by simp [swapRowIdx]] at h1
        have h2 := hswap_entry i j (Nat.le_of_lt hi) (Nat.le_of_lt hj)
        have h3 := hswap_entry i pFin (Nat.le_of_lt hi) (le_refl p)
        have h4 := hswap_entry pFin j (le_refl p) (Nat.le_of_lt hj)
        rw [h1, h2, h3, h4, stPrevPivot_encode entries prev sw false,
          bareiss_step_identity A'' p hp i j, hlead_eq]
        exact Int.mul_ediv_cancel_left _ hprev_ne
      have hnew_bd : ∀ z ∈ newEntries,
          z.natAbs ≤ 2 ^ (2 * (encodeIntSquareMatrix A).length ^ 2) := by
        intro z hz; simp only [newEntries, List.mem_map, List.mem_range] at hz
        rcases hz with ⟨idx, hidx, rfl⟩
        by_cases hcond : p < idx / k ∧ p < idx % k
        · have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le p) hp
          let iFin : Fin k := ⟨idx / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
          let jFin : Fin k := ⟨idx % k, Nat.mod_lt idx hkpos⟩
          have hidx_eq : iFin.1 * k + jFin.1 = idx := by
            dsimp [iFin, jFin]; rw [mul_comm, Nat.div_add_mod]
          have hval := hnew_get iFin jFin hcond.1 hcond.2
          rw [hidx_eq, List.getD_eq_getElem _ _ (by simp [newEntries, hidx])] at hval
          simp only [newEntries, List.getElem_map, List.getElem_range] at hval
          rw [hval]
          exact natAbs_borderedEntry_le A π' (p + 1) (lt_of_le_of_lt hcond.1 iFin.2) iFin jFin
        · have hcf : (decide (p < idx / k) && decide (p < idx % k)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          simp [bareissNewEntry, hcf]
      have hsw' : newSw = decide (Equiv.Perm.sign π' = -1) := by
        have hmul : Equiv.Perm.sign π' = Equiv.Perm.sign π * Equiv.Perm.sign σ :=
          map_mul Equiv.Perm.sign π σ
        by_cases hrp : r = p
        · have hsig : Equiv.Perm.sign σ = 1 := by simp [σ, show pFin = rFin from Fin.ext hrp.symm]
          simp [newSw, hrp, hmul, hsig, hsw]
        · have hsig : Equiv.Perm.sign σ = -1 :=
            Equiv.Perm.sign_swap (fun h ↦ hrp (congrArg Fin.val h).symm)
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;>
            simp [newSw, hrp, hmul, hsig, hsw, h1]
      refine ⟨newEntries, stEntry st (r * k + p), newSw, false, hst_next, ?_, hnew_bd,
        by simp [newEntries, k], ?_⟩
      · rw [hpiv_eq]; exact natAbs_leadingMinor_le A π' (p + 1) hp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨π', hsw', hpiv_eq, hpiv_ne', by simp [newEntries, k], hnew_get⟩

private lemma bareissInv_all (A : IntSquareMatrix) (p : ℕ) (hp : p ≤ A.dim) :
    BareissInv A p hp (iterUnary bareissStep bareissInit A p) := by
  induction p with
  | zero => exact bareissInv_zero A
  | succ p ih => exact bareissInv_step A p hp (ih (Nat.le_of_lt hp))

private lemma bareissExtract_correct (A : IntSquareMatrix) :
    bareissExtract (iterUnary bareissStep bareissInit A A.dim) = A.mat.det := by
  rcases bareissInv_all A A.dim (le_refl A.dim) with ⟨entries, prev, sw, iz, hst, _, _, _, hcore⟩
  rw [hst]; unfold bareissExtract; rw [stIsZero_encode, stSwapOdd_encode, stPrevPivot_encode]
  cases iz with
  | true => simpa using hcore.symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcore ⊢
    rcases hcore with ⟨π, hsw, hprev, _, _, _⟩
    rw [leadingMinor_full, Matrix.det_permute] at hprev
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [hsw, hprev, h1]

private lemma bareiss_state_length_bound (A : IntSquareMatrix) (p : ℕ) (hp : p ≤ A.dim) :
    (iterUnary bareissStep bareissInit A p).length ≤
      (Polynomial.C 8 * Polynomial.X ^ 4 + Polynomial.C 16 * Polynomial.X ^ 2 +
        Polynomial.C 24).eval (encodeIntSquareMatrix A).length := by
  rcases bareissInv_all A p hp with ⟨entries, prev, sw, iz, hst, hprev_bd, hent_bd, hlen_le, _⟩
  rw [hst]; let L := (encodeIntSquareMatrix A).length
  have hdim : A.dim ≤ L := dim_le_length_encodeIntSquareMatrix A
  have hbit_le : ∀ z : ℤ, z.natAbs ≤ 2 ^ (2 * L ^ 2) →
      (encodeBinaryInt z).length ≤ 2 * L ^ 2 + 2 := fun z hz ↦ by
    have h1 := length_encodeBinaryInt_le z
    have h2 : Nat.log 2 z.natAbs ≤ Nat.log 2 (2 ^ (2 * L ^ 2)) := Nat.log_mono_right hz
    rw [Nat.log_pow (by norm_num)] at h2; omega
  have hprev_len : (encodeBinaryInt prev).length ≤ 2 * L ^ 2 + 2 := hbit_le prev hprev_bd
  have hsum_ent : (entries.map fun z ↦ (encodeBinaryInt z).length).sum ≤
      entries.length * (2 * L ^ 2 + 2) := by
    let B := 2 * L ^ 2 + 2
    have : ∀ ls : List ℤ, (∀ z ∈ ls, (encodeBinaryInt z).length ≤ B) →
        (ls.map fun z ↦ (encodeBinaryInt z).length).sum ≤ ls.length * B := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a tl ih =>
        intro ha; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
        have := ha a List.mem_cons_self
        have := ih fun z hz ↦ ha z (List.mem_cons_of_mem a hz); omega
    exact this entries fun z hz ↦ hbit_le z (hent_bd z hz)
  have hlenL : entries.length ≤ L ^ 2 := by
    calc entries.length ≤ A.dim * A.dim := hlen_le
      _ ≤ L * L := Nat.mul_le_mul hdim hdim
      _ = L ^ 2 := (sq L).symm
  have hent_len : (encodeBinaryIntList entries).length ≤ 4 * L ^ 4 + 6 * L ^ 2 := by
    rw [encodeBinaryIntList_def, length_encodeFramedBoolLists, List.map_map, List.length_map]
    have := Nat.mul_le_mul_right (2 * L ^ 2 + 2) hlenL
    have : 2 * (L ^ 2 * (2 * L ^ 2 + 2)) + 2 * L ^ 2 = 4 * L ^ 4 + 6 * L ^ 2 := by ring
    change 2 * (entries.map fun z ↦ (encodeBinaryInt z).length).sum + 2 * entries.length ≤ _
    omega
  unfold encodeBareissState; rw [length_encodeFramedBoolLists]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, add_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  change 2 * ((encodeBinaryIntList entries).length + ((encodeBinaryInt prev).length + 2)) + 8 ≤
    8 * L ^ 4 + 16 * L ^ 2 + 24
  omega

private lemma computableInPolyTime_intMat_dim :
    ComputableInPolyTime encodeIntSquareMatrix unaryUnit IntSquareMatrix.dim := by
  have hraw := to_raw (computableInPolyTime_id encodeIntSquareMatrix)
  exact (plen ((hraw.prodMk (pconst 0)).comp computableInPolyTime_framedGetD)).of_eq fun A ↦ by
    dsimp only [Function.comp_apply]; unfold encodeIntSquareMatrix
    rw [framedGetD_encodeFramedBoolLists_eq]; simp

private lemma computableInPolyTime_bareissInit :
    ComputableInPolyTime encodeIntSquareMatrix (id : List Bool → List Bool) bareissInit := by
  have hraw := to_raw (computableInPolyTime_id encodeIntSquareMatrix)
  have hslot1 : ComputableInPolyTime encodeIntSquareMatrix (id : List Bool → List Bool)
      (fun A ↦ encodeBinaryIntList (flatMatrix A.mat)) :=
    ((hraw.prodMk (pconst 1)).comp computableInPolyTime_framedGetD).of_eq fun A ↦ by
      dsimp only [Function.comp_apply]; unfold encodeIntSquareMatrix
      rw [framedGetD_encodeFramedBoolLists_eq]; rfl
  exact computableInPolyTime_framed4 hslot1 (pconst (encodeBinaryInt 1))
    (pconst [false]) (pconst [false])

section StateHelpers
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}

private lemma computableInPolyTime_stEntry {st : α → List Bool} {idx : α → ℕ}
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) st)
    (hidx : ComputableInPolyTime ea unaryUnit idx) :
    ComputableInPolyTime ea encodeBinaryInt (fun x ↦ stEntry (st x) (idx x)) :=
  ((((hst.prodMk (pconst 0)).comp computableInPolyTime_framedGetD).prodMk hidx).comp
    computableInPolyTime_framedGetD).comp computableInPolyTime_evalIntBits
private lemma computableInPolyTime_stPrevPivot {st : α → List Bool}
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) st) :
    ComputableInPolyTime ea encodeBinaryInt (fun x ↦ stPrevPivot (st x)) :=
  ((hst.prodMk (pconst 1)).comp computableInPolyTime_framedGetD).comp
    computableInPolyTime_evalIntBits
private lemma computableInPolyTime_stSwapOdd {st : α → List Bool}
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) st) :
    ComputableInPolyTime ea encodeBool (fun x ↦ stSwapOdd (st x)) :=
  ((hst.prodMk (pconst 2)).comp computableInPolyTime_framedGetD).comp
    computableInPolyTime_list_headD
private lemma computableInPolyTime_stIsZero {st : α → List Bool}
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) st) :
    ComputableInPolyTime ea encodeBool (fun x ↦ stIsZero (st x)) :=
  ((hst.prodMk (pconst 3)).comp computableInPolyTime_framedGetD).comp
    computableInPolyTime_list_headD
omit [Finite αΓ] in
private lemma computableInPolyTime_swapRowIdx {p r i : α → ℕ}
    (hp : ComputableInPolyTime ea unaryUnit p) (hr : ComputableInPolyTime ea unaryUnit r)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ swapRowIdx (p x) (r x) (i x)) :=
  (ComputableInPolyTime.ite (peq hi hp) hr (ComputableInPolyTime.ite (peq hi hr) hp hi)).of_eq
    fun x ↦ by simp [swapRowIdx]
end StateHelpers

private lemma computableInPolyTime_bareissStep :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIntSquareMatrix unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) bareissStep := by
  let enc := encodeProdList (encodeProdList encodeIntSquareMatrix unaryUnit)
    (id : List Bool → List Bool)
  have hA : ComputableInPolyTime enc encodeIntSquareMatrix
      (fun arg : (IntSquareMatrix × ℕ) × List Bool ↦ arg.1.1) := pfst.comp pfst
  have hk : ComputableInPolyTime enc unaryUnit
      (fun arg : (IntSquareMatrix × ℕ) × List Bool ↦ arg.1.1.dim) :=
    hA.comp computableInPolyTime_intMat_dim
  have hp : ComputableInPolyTime enc unaryUnit
      (fun arg : (IntSquareMatrix × ℕ) × List Bool ↦ arg.1.2) := pfst.comp psnd
  have hst : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun arg : (IntSquareMatrix × ℕ) × List Bool ↦ arg.2) := psnd
  have hiz := computableInPolyTime_stIsZero hst
  have hprev := computableInPolyTime_stPrevPivot hst
  have hsw := computableInPolyTime_stSwapOdd hst
  have hPred : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q : ((IntSquareMatrix × ℕ) × List Bool) × ℕ ↦
        decide (q.1.1.2 ≤ q.2) &&
          !(decide (stEntry q.1.2 (q.2 * q.1.1.1.dim + q.1.1.2) = 0))) := by
    have hent := computableInPolyTime_stEntry (pfst.comp hst)
      (padd (pmul psnd (pfst.comp hk)) (pfst.comp hp))
    have hnz := ((hent.prodMk (pconst (0 : ℤ))).comp computableInPolyTime_binaryInt_eq).not
    exact (ple (pfst.comp hp) psnd).and hnz
  have hr : ComputableInPolyTime enc unaryUnit
      (fun arg : (IntSquareMatrix × ℕ) × List Bool ↦ bareissPivotRow arg.1.1.dim arg.1.2 arg.2) :=
    computableInPolyTime_firstTrue hk hPred
  have hzeroBranch := computableInPolyTime_framed4
    (pconst (ea := enc) (eb := (id : List Bool → List Bool)) ([] : List Bool))
    (to_raw hprev) (pbit hsw)
    (pconst (ea := enc) (eb := (id : List Bool → List Bool)) [true])
  have hpiv := computableInPolyTime_stEntry hst (padd (pmul hr hk) hp)
  have hnewSw := ComputableInPolyTime.ite (peq hr hp) hsw hsw.not
  have hEntryFn : ComputableInPolyTime (encodeProdList enc unaryUnit)
      (id : List Bool → List Bool)
      (fun q : ((IntSquareMatrix × ℕ) × List Bool) × ℕ ↦
        encodeBinaryInt (bareissNewEntry q.1.1.1.dim q.1.1.2
          (bareissPivotRow q.1.1.1.dim q.1.1.2 q.1.2) q.1.2 q.2)) := by
    have hf1 : ComputableInPolyTime (encodeProdList enc unaryUnit) enc Prod.fst := pfst
    have hs1 : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit Prod.snd := psnd
    have hk' := hf1.comp hk; have hp' := hf1.comp hp
    have hst' := hf1.comp hst; have hr' := hf1.comp hr
    have hi := pdiv hs1 hk'; have hj := pmod hs1 hk'
    have hsi := computableInPolyTime_swapRowIdx hp' hr' hi
    have hsp := computableInPolyTime_swapRowIdx hp' hr' hp'
    have hmij := computableInPolyTime_stEntry hst' (padd (pmul hsi hk') hj)
    have hmip := computableInPolyTime_stEntry hst' (padd (pmul hsi hk') hp')
    have hmpj := computableInPolyTime_stEntry hst' (padd (pmul hsp hk') hj)
    have hprod1 := ((hf1.comp hpiv).prodMk hmij).comp computableInPolyTime_binaryInt_mul
    have hprod2 := (hmip.prodMk hmpj).comp computableInPolyTime_binaryInt_mul
    have hdiff := (hprod1.prodMk hprod2).comp computableInPolyTime_binaryInt_sub
    have hquot := (hdiff.prodMk (hf1.comp hprev)).comp computableInPolyTime_binaryInt_ediv
    exact to_raw (ComputableInPolyTime.ite ((plt hp' hi).and (plt hp' hj)) hquot
      (pconst (ea := encodeProdList enc unaryUnit) (0 : ℤ)))
  have hnewEntries : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun arg ↦ encodeBinaryIntList ((List.range (arg.1.1.dim * arg.1.1.dim)).map
        (bareissNewEntry arg.1.1.dim arg.1.2
          (bareissPivotRow arg.1.1.dim arg.1.2 arg.2) arg.2))) :=
    (computableInPolyTime_framedBoolLists_build (pmul hk hk) hEntryFn).of_eq fun _ ↦ by
      rw [encodeBinaryIntList_def, List.map_map]; rfl
  have hnzBranch := computableInPolyTime_framed4 hnewEntries (to_raw hpiv) (pbit hnewSw)
    (pconst (ea := enc) (eb := (id : List Bool → List Bool)) [false])
  exact (ComputableInPolyTime.ite hiz hst
    (ComputableInPolyTime.ite (peq hr hk) hzeroBranch hnzBranch)).of_eq fun arg ↦ by
      simp only [bareissStep, encodeBareissState, encodeBinaryIntList_nil]

/-- Exact determinant of a square integer matrix is computable in polynomial time via Bareiss
fraction-free Gaussian elimination with row pivoting. -/
theorem computableInPolyTime_det_intSquareMatrix :
    Computability.ComputableInPolyTime encodeIntSquareMatrix Computability.encodeBinaryInt
      (fun A ↦ A.mat.det) := by
  have hiter := computableInPolyTime_intMat_dim.iterate_unary
    computableInPolyTime_bareissInit computableInPolyTime_bareissStep
    (Polynomial.C 8 * Polynomial.X ^ 4 + Polynomial.C 16 * Polynomial.X ^ 2 + Polynomial.C 24)
    bareiss_state_length_bound
  have hid := computableInPolyTime_id (id : List Bool → List Bool)
  have hextract : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryInt
      bareissExtract :=
    ComputableInPolyTime.ite (computableInPolyTime_stIsZero hid) (pconst (0 : ℤ))
      (ComputableInPolyTime.ite (computableInPolyTime_stSwapOdd hid)
        ((computableInPolyTime_stPrevPivot hid).comp computableInPolyTime_binaryInt_neg)
        (computableInPolyTime_stPrevPivot hid))
  exact (hiter.comp hextract).of_eq fun A ↦ bareissExtract_correct A

/-! ### Section 5: Polynomial-Time Denominator Clearing and Rational Determinant Sign -/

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
      rw [hcons]
      have ha : 3 * (idx + 1) = 3 * idx + 3 := by omega
      have hb : 3 * (idx + 1) + 1 = (3 * idx + 1) + 3 := by omega
      have hc : 3 * (idx + 1) + 2 = (3 * idx + 2) + 3 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [ha]; simpa only [List.getD_cons_succ, List.getElem_cons_succ] using hih.1
      · rw [hb]; simpa only [List.getD_cons_succ, List.getElem_cons_succ] using hih.2.1
      · rw [hc]; simpa only [List.getD_cons_succ, List.getElem_cons_succ] using hih.2.2

private lemma rat_framedGetD_num_den (Q : RatSquareMatrix) (i j : Fin Q.dim) :
    evalBits (framedGetD (framedGetD (encodeRatSquareMatrix Q) 1)
      (3 * (i.1 * Q.dim + j.1))) = cond (decide (Q.mat i j < 0)) 1 0 ∧
    evalBits (framedGetD (framedGetD (encodeRatSquareMatrix Q) 1)
      (3 * (i.1 * Q.dim + j.1) + 1)) = (Q.mat i j).num.natAbs ∧
    evalBits (framedGetD (framedGetD (encodeRatSquareMatrix Q) 1)
      (3 * (i.1 * Q.dim + j.1) + 2)) = (Q.mat i j).den := by
  have hslot1 : framedGetD (encodeRatSquareMatrix Q) 1 =
      encodeBinaryRatList (flatMatrix Q.mat) := by
    unfold encodeRatSquareMatrix; rw [framedGetD_encodeFramedBoolLists_eq]; rfl
  rw [hslot1, encodeBinaryRatList_def, encodeBinaryNatList_eq_encodeFramedBoolLists]
  have hlt : i.1 * Q.dim + j.1 < (flatMatrix Q.mat).length := by
    rw [length_flatMatrix]
    have h1 : (i.1 + 1) * Q.dim ≤ Q.dim * Q.dim := Nat.mul_le_mul_right Q.dim i.2
    rw [Nat.add_one_mul] at h1; omega
  have hlen3 : ((flatMatrix Q.mat).flatMap ratTriple).length = 3 * (flatMatrix Q.mat).length := by
    rw [List.length_flatMap]
    have : ((flatMatrix Q.mat).map (fun q ↦ (ratTriple q).length)) =
        List.replicate (flatMatrix Q.mat).length 3 := by
      rw [List.map_eq_replicate_iff]; intro q _; exact length_ratTriple q
    rw [this, List.sum_replicate, smul_eq_mul, mul_comm]
  have hget : ∀ t < ((flatMatrix Q.mat).flatMap ratTriple).length,
      evalBits (framedGetD
        (encodeFramedBoolLists (((flatMatrix Q.mat).flatMap ratTriple).map encodeBinaryNat)) t) =
      ((flatMatrix Q.mat).flatMap ratTriple).getD t 0 := by
    intro t ht
    rw [framedGetD_encodeFramedBoolLists_eq, List.getD_eq_getElem _ _ (by simpa using ht),
      List.getElem_map, evalBits_encodeBinaryNat, List.getD_eq_getElem _ _ ht]
  have htri := flatMap_ratTriple_getElem (flatMatrix Q.mat) (i.1 * Q.dim + j.1) hlt
  rw [getElem_flatMatrix Q.mat i j hlt] at htri
  exact ⟨by rw [hget _ (by omega)]; exact htri.1,
    by rw [hget _ (by omega)]; exact htri.2.1,
    by rw [hget _ (by omega)]; exact htri.2.2⟩

private lemma rat_num_of_sign_natAbs (q : ℚ) :
    (if decide (cond (decide (q < 0)) 1 0 = 1) then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ)) =
      q.num := by
  by_cases h : q < 0
  · have hnum : q.num < 0 := Rat.num_neg.mpr h
    simp only [decide_eq_true h, Bool.cond_true, decide_true, ↓reduceIte]; omega
  · have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr (not_lt.mp h)
    simp only [decide_eq_false h, Bool.cond_false, Nat.zero_ne_one, decide_false,
      Bool.false_eq_true, ↓reduceIte]; omega

private def ratRawNat (Q : RatSquareMatrix) (t : ℕ) : ℕ :=
  evalBits (framedGetD (framedGetD (encodeRatSquareMatrix Q) 1) t)

private def ratRawNum (Q : RatSquareMatrix) (idx : ℕ) : ℤ :=
  if decide (ratRawNat Q (3 * idx) = 1) then -(ratRawNat Q (3 * idx + 1) : ℤ)
  else (ratRawNat Q (3 * idx + 1) : ℤ)

private def ratRowDenProd (Q : RatSquareMatrix) (idx : ℕ) : ℤ :=
  ((List.range Q.dim).map fun j' ↦
    if decide (j' = idx % Q.dim) then (1 : ℤ)
    else (ratRawNat Q (3 * (idx / Q.dim * Q.dim + j') + 2) : ℤ)).prod

/-- Row-wise denominator clearing `Q ↦ clearRowDenominators Q` is computable in polynomial time. -/
theorem computableInPolyTime_clearRowDenominators :
    Computability.ComputableInPolyTime encodeRatSquareMatrix encodeIntSquareMatrix
      clearRowDenominators := by
  have hrawQ := to_raw (computableInPolyTime_id encodeRatSquareMatrix)
  have hslot0 : ComputableInPolyTime encodeRatSquareMatrix (id : List Bool → List Bool)
      (fun Q ↦ List.replicate Q.dim true) :=
    ((hrawQ.prodMk (pconst 0)).comp computableInPolyTime_framedGetD).of_eq fun Q ↦ by
      dsimp only [Function.comp_apply]; unfold encodeRatSquareMatrix
      rw [framedGetD_encodeFramedBoolLists_eq]; simp
  have hdim : ComputableInPolyTime encodeRatSquareMatrix unaryUnit RatSquareMatrix.dim :=
    (plen hslot0).of_eq fun Q ↦ by simp
  have hslot1 := (hrawQ.prodMk (pconst 1)).comp computableInPolyTime_framedGetD
  let encQI := encodeProdList encodeRatSquareMatrix unaryUnit
  have hnatAt : ∀ {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {fQ : α → RatSquareMatrix} {ft : α → ℕ},
      ComputableInPolyTime ea encodeRatSquareMatrix fQ →
      ComputableInPolyTime ea unaryUnit ft →
      ComputableInPolyTime ea encodeBinaryNat (fun x ↦ ratRawNat (fQ x) (ft x)) := by
    intro α αΓ _ ea fQ ft hfQ hft
    exact (((hfQ.comp hslot1).prodMk hft).comp computableInPolyTime_framedGetD).comp
      computableInPolyTime_evalBits
  have hnum : ComputableInPolyTime encQI encodeBinaryInt (fun p ↦ ratRawNum p.1 p.2) := by
    have hs := hnatAt (ea := encQI) pfst (pmul (pconst 3) psnd)
    have hm := (hnatAt (ea := encQI) pfst (padd (pmul (pconst 3) psnd) (pconst 1))).comp
      computableInPolyTime_int_ofNat
    have hs1 := (hs.prodMk (pconst (1 : ℕ))).comp computableInPolyTime_binaryNat_eq
    exact ComputableInPolyTime.ite hs1 (hm.comp computableInPolyTime_binaryInt_neg) hm
  have hdenListItem : ComputableInPolyTime (encodeProdList encQI unaryUnit)
      (id : List Bool → List Bool)
      (fun q : (RatSquareMatrix × ℕ) × ℕ ↦
        encodeBinaryInt (if decide (q.2 = q.1.2 % q.1.1.dim) then (1 : ℤ)
          else (ratRawNat q.1.1 (3 * (q.1.2 / q.1.1.dim * q.1.1.dim + q.2) + 2) : ℤ))) := by
    have hQ : ComputableInPolyTime (encodeProdList encQI unaryUnit) encodeRatSquareMatrix
        (fun q : (RatSquareMatrix × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
    have hk := hQ.comp hdim
    have hidx : ComputableInPolyTime (encodeProdList encQI unaryUnit) unaryUnit
        (fun q : (RatSquareMatrix × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
    have hdenZ := (hnatAt hQ (padd (pmul (pconst 3) (padd (pmul (pdiv hidx hk) hk) psnd))
      (pconst 2))).comp computableInPolyTime_int_ofNat
    exact to_raw (ComputableInPolyTime.ite (peq psnd (pmod hidx hk)) (pconst (1 : ℤ)) hdenZ)
  have hdenProd : ComputableInPolyTime encQI encodeBinaryInt (fun p ↦ ratRowDenProd p.1 p.2) :=
    (of_raw ((computableInPolyTime_framedBoolLists_build (pfst.comp hdim) hdenListItem).of_eq
      fun _ ↦ by rw [encodeBinaryIntList_def, List.map_map]; rfl) :
      ComputableInPolyTime encQI encodeBinaryIntList _).comp computableInPolyTime_binaryIntList_prod
  have hentryBits := to_raw ((hnum.prodMk hdenProd).comp computableInPolyTime_binaryInt_mul)
  have hfull := computableInPolyTime_framed2 hslot0
    (computableInPolyTime_framedBoolLists_build (pmul hdim hdim) hentryBits)
  refine of_raw (hfull.of_eq fun Q ↦ ?_)
  unfold encodeIntSquareMatrix clearRowDenominators
  dsimp only
  congr 1
  simp only [List.cons.injEq, true_and, and_true]
  rw [encodeBinaryIntList_def]; congr 1
  let M_clr : Matrix (Fin Q.dim) (Fin Q.dim) ℤ := Matrix.of fun i j ↦
    (Q.mat i j).num * ∏ j' ∈ Finset.univ.erase j, ((Q.mat i j').den : ℤ)
  change (List.range (Q.dim * Q.dim)).map (fun idx ↦ encodeBinaryInt (ratRawNum Q idx *
      ratRowDenProd Q idx)) = (flatMatrix M_clr).map encodeBinaryInt
  apply List.ext_getElem
  · simp [length_flatMatrix]
  · intro idx h1 h2
    have hidx : idx < Q.dim * Q.dim := by simpa using h1
    have hkpos : 0 < Q.dim := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hidx
    let iFin : Fin Q.dim := ⟨idx / Q.dim, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let jFin : Fin Q.dim := ⟨idx % Q.dim, Nat.mod_lt idx hkpos⟩
    have hidx_eq : iFin.1 * Q.dim + jFin.1 = idx := by
      dsimp [iFin, jFin]; rw [mul_comm, Nat.div_add_mod]
    simp only [List.getElem_map, List.getElem_range]
    have hget : (flatMatrix M_clr)[idx]'(by simpa using h2) = M_clr iFin jFin := by
      have hlt' : iFin.1 * Q.dim + jFin.1 < (flatMatrix M_clr).length := by
        simpa [hidx_eq] using h2
      have := getElem_flatMatrix M_clr iFin jFin hlt'
      simpa only [hidx_eq] using this
    rw [hget]; congr 1
    have htri := rat_framedGetD_num_den Q iFin jFin
    have hnum_eq : ratRawNum Q idx = (Q.mat iFin jFin).num := by
      rw [← hidx_eq]; unfold ratRawNum ratRawNat
      rw [htri.1, htri.2.1, rat_num_of_sign_natAbs]
    have hdiv : idx / Q.dim = iFin.1 := rfl
    have hmod : idx % Q.dim = jFin.1 := rfl
    have hprod_fin : ratRowDenProd Q idx =
        ∏ j' : Fin Q.dim, if j' = jFin then (1 : ℤ) else ((Q.mat iFin j').den : ℤ) := by
      unfold ratRowDenProd
      have hrange : (List.finRange Q.dim).map Fin.val = List.range Q.dim :=
        List.ext_getElem (by simp) fun t h1 h2 ↦ by simp
      rw [Fin.prod_univ_def, ← hrange, List.map_map]
      congr 1; apply List.map_congr_left; intro j' _
      simp only [Function.comp_apply, hdiv, hmod, ratRawNat]
      rw [(rat_framedGetD_num_den Q iFin j').2.2]
      by_cases hj : j' = jFin
      · subst hj; simp
      · simp [hj, show j'.1 ≠ jFin.1 from fun h ↦ hj (Fin.ext h)]
    have hprod_erase : ∏ j' : Fin Q.dim,
        (if j' = jFin then (1 : ℤ) else ((Q.mat iFin j').den : ℤ)) =
        ∏ j' ∈ Finset.univ.erase jFin, ((Q.mat iFin j').den : ℤ) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j' : Fin Q.dim ↦ if j' = jFin then (1 : ℤ) else ((Q.mat iFin j').den : ℤ))
        (Finset.mem_univ jFin)]
      simp only [↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun j' hj' ↦ by simp [Finset.ne_of_mem_erase hj']
    rw [hnum_eq, hprod_fin, hprod_erase]; rfl

/-- Deciding `0 < Q.mat.det` for a square rational matrix is computable in polynomial time. -/
theorem computableInPolyTime_det_pos_ratSquareMatrix :
    Computability.ComputableInPolyTime encodeRatSquareMatrix Computability.encodeBool
      (fun Q ↦ decide (0 < Q.mat.det)) :=
  (((pconst (0 : ℤ)).prodMk
    (computableInPolyTime_clearRowDenominators.comp computableInPolyTime_det_intSquareMatrix)).comp
    computableInPolyTime_binaryInt_lt).of_eq fun Q ↦ by simp [det_clearRowDenominators_pos_iff]

/-- Deciding `0 ≤ Q.mat.det` for a square rational matrix is computable in polynomial time. -/
theorem computableInPolyTime_det_nonneg_ratSquareMatrix :
    Computability.ComputableInPolyTime encodeRatSquareMatrix Computability.encodeBool
      (fun Q ↦ decide (0 ≤ Q.mat.det)) :=
  (((pconst (0 : ℤ)).prodMk
    (computableInPolyTime_clearRowDenominators.comp computableInPolyTime_det_intSquareMatrix)).comp
    computableInPolyTime_binaryInt_le).of_eq fun Q ↦ by simp [det_clearRowDenominators_nonneg_iff]

/-- Deciding `Q.mat.det < 0` for a square rational matrix is computable in polynomial time. -/
theorem computableInPolyTime_det_lt_zero_ratSquareMatrix :
    Computability.ComputableInPolyTime encodeRatSquareMatrix Computability.encodeBool
      (fun Q ↦ decide (Q.mat.det < 0)) :=
  (((computableInPolyTime_clearRowDenominators.comp computableInPolyTime_det_intSquareMatrix).prodMk
    (pconst (0 : ℤ))).comp computableInPolyTime_binaryInt_lt).of_eq fun Q ↦ by
      simp [det_clearRowDenominators_lt_zero_iff]

/-- Deciding `Q.mat.det ≤ 0` for a square rational matrix is computable in polynomial time. -/
theorem computableInPolyTime_det_le_zero_ratSquareMatrix :
    Computability.ComputableInPolyTime encodeRatSquareMatrix Computability.encodeBool
      (fun Q ↦ decide (Q.mat.det ≤ 0)) :=
  (((computableInPolyTime_clearRowDenominators.comp computableInPolyTime_det_intSquareMatrix).prodMk
    (pconst (0 : ℤ))).comp computableInPolyTime_binaryInt_le).of_eq fun Q ↦ by
      simp [det_clearRowDenominators_le_zero_iff]

end Papers.arxiv_2103_08742
