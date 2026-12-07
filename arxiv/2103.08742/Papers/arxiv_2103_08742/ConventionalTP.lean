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

public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import Papers.arxiv_2103_08742.Defs
public import Papers.arxiv_2103_08742.PartialRatMatrix
public import Papers.arxiv_2103_08742.PolyTimeDet

import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.RatPoly.Encoding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2103_08742.Dodgson

/-!
# Polynomial-Time Decision of Conventional Total Positivity (Sections 1–2)

Formalizes the polynomial-time Turing-machine (`Computability.InP`) membership of checking total
positivity for conventional rational matrices (`arXiv:2103.08742v2`, lines 28 and 33) via Fekete's
Theorem (`Dodgson.lean`) and polynomial-time rational determinant sign (`PolyTimeDet.lean`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `conventionalTPLanguage_inP`: checking total positivity on completely specified
  `PartialRatMatrixInstance` instances belongs to `InP encodePartialRatMatrix`.
- `ratSquareMatrixTP_inP`: checking total positivity on `RatSquareMatrix` instances belongs to
  `InP encodeRatSquareMatrix`.
- `yesWitnessConventionalTP`, `yesWitnessConventionalTP_mem`,
  `noWitnessPartialTP_not_mem_conventional`: non-degenerate positive and negative witnesses.
-/

public section

namespace Papers.arxiv_2103_08742

open Computability Finset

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
private lemma of_raw {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := M.outputsFun }⟩
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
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
private lemma prepl {n : α → ℕ} {b : α → Bool} (hn : ComputableInPolyTime ea unaryUnit n)
    (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate
private lemma pfcons {f : α → List Bool} {g : α → List (List Bool)}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea encodeFramedBoolLists g) :
    ComputableInPolyTime ea encodeFramedBoolLists (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_framedBoolLists_cons

private lemma pmin {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (f x) (g x)) :=
  ((ple hf hg).ite hf hg).of_eq fun x ↦ by by_cases h : f x ≤ g x <;> simp [h, le_of_not_ge]

private lemma computableInPolyTime_framed2 [Finite αΓ] {f₀ f₁ : α → List Bool}
    (h₀ : ComputableInPolyTime ea (id : List Bool → List Bool) f₀)
    (h₁ : ComputableInPolyTime ea (id : List Bool → List Bool) f₁) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeFramedBoolLists [f₀ x, f₁ x]) :=
  to_raw (pfcons h₀ (pfcons h₁ (pconst [])))

private lemma computableInPolyTime_framed4 [Finite αΓ] {f₀ f₁ f₂ f₃ : α → List Bool}
    (h₀ : ComputableInPolyTime ea (id : List Bool → List Bool) f₀)
    (h₁ : ComputableInPolyTime ea (id : List Bool → List Bool) f₁)
    (h₂ : ComputableInPolyTime ea (id : List Bool → List Bool) f₂)
    (h₃ : ComputableInPolyTime ea (id : List Bool → List Bool) f₃) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeFramedBoolLists [f₀ x, f₁ x, f₂ x, f₃ x]) :=
  to_raw (pfcons h₀ (pfcons h₁ (pfcons h₂ (pfcons h₃ (pconst [])))))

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
  exact ((pdiv (plen hL0) (pconst 2)).build_flatMap_bool
    (ComputableInPolyTime.ite hcond hbit (pconst []))).of_eq fun ⟨_, _⟩ ↦ rfl

private lemma getElem?_flatMap_const {ι γ : Type*} {f : ι → List γ} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List ι) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: as, 0, j, hj => by
    simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero,
      Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    simp only [List.flatMap_cons, List.getElem?_cons_succ]
    have hidx : (f a).length ≤ (k + 1) * m + j := by
      rw [hf a, Nat.succ_mul]; exact Nat.le_add_right_of_le (Nat.le_add_left m (k * m))
    rw [List.getElem?_append_right hidx, hf a]
    have hsub : (k + 1) * m + j - m = k * m + j := by rw [Nat.succ_mul]; omega
    rw [hsub]
    exact getElem?_flatMap_const hf as k j hj

private lemma length_flatMap_const {ι γ : Type*} {f : ι → List γ} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ L : List ι, (L.flatMap f).length = L.length * m
  | [] => by simp
  | a :: as => by
    simp [List.flatMap_cons, List.length_append, hf a, length_flatMap_const hf as, Nat.succ_mul,
      Nat.add_comm]

private lemma encodeBinaryRatList_eq_flatMap (qs : List ℚ) :
    encodeBinaryRatList qs = qs.flatMap encodeBinaryRat := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp [encodeBinaryRatList_cons, ih]

end LocalHelpers

/-! ### Decision Languages and Polynomial-Time Total Positivity Verification -/

/-- Decision language of completely specified totally positive rational matrices. -/
def conventionalTPLanguage : Set PartialRatMatrixInstance :=
  { M : PartialRatMatrixInstance | (∀ i j, (M.mat i j).isSome = true) ∧ IsPartialTP M.mat }

/-- Decision language of totally positive square rational matrices. -/
def ratSquareMatrixTPLanguage : Set RatSquareMatrix :=
  { Q : RatSquareMatrix | IsTotallyPositive Q.mat }

@[simp, grind =]
theorem mem_conventionalTPLanguage_iff (M : PartialRatMatrixInstance) :
    M ∈ conventionalTPLanguage ↔
      (∀ i j, (M.mat i j).isSome = true) ∧ IsPartialTP M.mat := by rfl

@[simp, grind =]
theorem mem_ratSquareMatrixTPLanguage_iff (Q : RatSquareMatrix) :
    Q ∈ ratSquareMatrixTPLanguage ↔ IsTotallyPositive Q.mat := by rfl

private def contigRatSquareMatrix (M : PartialRatMatrixInstance) (k i₀ j₀ : ℕ) :
    RatSquareMatrix where
  dim := k
  mat := Matrix.of fun a b ↦
    if h : i₀ + a.1 < M.numRows ∧ j₀ + b.1 < M.numCols then
      (M.mat ⟨i₀ + a.1, h.1⟩ ⟨j₀ + b.1, h.2⟩).getD 0
    else 0

private lemma computableInPolyTime_contigRatSquareMatrix :
    ComputableInPolyTime
      (encodeProdList encodePartialRatMatrix
        (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)))
      encodeRatSquareMatrix
      (fun q ↦ contigRatSquareMatrix q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let enc := encodeProdList encodePartialRatMatrix
    (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))
  let enc' := encodeProdList enc unaryUnit
  have hM : ComputableInPolyTime enc encodePartialRatMatrix Prod.fst := pfst
  have hk : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1) := psnd.comp pfst
  have hi₀ : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.2.1) := psnd.comp (psnd.comp pfst)
  have hj₀ : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.2.2) := psnd.comp (psnd.comp psnd)
  have hfield0 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ List.replicate q.2.1 true) := prepl hk (pconst true)
  have hkk : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1 * q.2.1) := pmul hk hk
  have hentry : ComputableInPolyTime enc' (id : List Bool → List Bool)
      (fun r ↦
        let q := r.1; let idx := r.2
        let row := q.2.2.1 + idx / q.2.1
        let col := q.2.2.2 + idx % q.2.1
        encodeBinaryRat
          (if h : row < q.1.numRows ∧ col < q.1.numCols then
            (q.1.mat ⟨row, h.1⟩ ⟨col, h.2⟩).getD 0
          else 0)) := by
    have hrow : ComputableInPolyTime enc' unaryUnit (fun r ↦ r.1.2.2.1 + r.2 / r.1.2.1) :=
      padd (pfst.comp hi₀) (pdiv psnd (pfst.comp hk))
    have hcol : ComputableInPolyTime enc' unaryUnit (fun r ↦ r.1.2.2.2 + r.2 % r.1.2.1) :=
      padd (pfst.comp hj₀) (pmod psnd (pfst.comp hk))
    exact (((pfst.comp hM).prodMk (hrow.prodMk hcol)).comp computableInPolyTime_entryBits_prm)
  have hfield1 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦
        (List.range (q.2.1 * q.2.1)).flatMap fun idx ↦
          encodeBinaryRat
            (if h : q.2.2.1 + idx / q.2.1 < q.1.numRows ∧
                q.2.2.2 + idx % q.2.1 < q.1.numCols then
              (q.1.mat ⟨q.2.2.1 + idx / q.2.1, h.1⟩ ⟨q.2.2.2 + idx % q.2.1, h.2⟩).getD 0
            else 0)) :=
    hkk.build_flatMap_bool hentry
  refine of_raw ((computableInPolyTime_framed2 hfield0 hfield1).of_eq fun q ↦ ?_)
  rw [encodeRatSquareMatrix_def]
  congr 1; congr 1; congr 1
  rw [encodeBinaryRatList_eq_flatMap, ← List.flatMap_map]
  congr 1
  dsimp only [contigRatSquareMatrix]
  exact listRange_map_eq_flatMap_finRange q.2.1 q.2.1
    (fun r c ↦
      if h : q.2.2.1 + r < q.1.numRows ∧ q.2.2.2 + c < q.1.numCols then
        (q.1.mat ⟨q.2.2.1 + r, h.1⟩ ⟨q.2.2.2 + c, h.2⟩).getD 0
      else 0)
where
  listRange_map_eq_flatMap_finRange {γ : Type} (R C : ℕ) (f : ℕ → ℕ → γ) :
      (List.range (R * C)).map (fun idx ↦ f (idx / C) (idx % C)) =
        (List.finRange R).flatMap fun a ↦ (List.finRange C).map fun b ↦ f a.1 b.1 := by
    refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    have hCpos : 0 < C := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h1)
    let a : Fin R := ⟨idx / C, Nat.div_lt_of_lt_mul (Nat.mul_comm R C ▸ h1)⟩
    let b : Fin C := ⟨idx % C, Nat.mod_lt idx hCpos⟩
    have hget := getElem?_flatMap_const (L := List.finRange R)
      (f := fun r ↦ (List.finRange C).map fun c ↦ f r.1 c.1) (m := C) (fun _ ↦ by simp)
      a.1 b.1 b.2
    have hdiv : a.1 * C + b.1 = idx := by
      dsimp [a, b]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx C
    have h1' : (List.finRange R)[a.1]? = some a := by
      rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]; rfl
    have h2' : ((List.finRange C).map fun c ↦ f a.1 c.1)[b.1]? = some (f a.1 b.1) := by
      rw [List.getElem?_eq_getElem (by simp), List.getElem_map, List.getElem_finRange]; rfl
    rw [hdiv, h1', Option.bind_some, h2'] at hget
    simp only [List.getElem_map, List.getElem_range]
    exact Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans hget) |>.symm

/-- Polynomial-time decider checking positivity of all contiguous minors of a completely
specified partial rational matrix. -/
def allContigPosDecider (M : PartialRatMatrixInstance) : Bool :=
  (List.range (min M.numRows M.numCols)).all fun t ↦
    let k := t + 1
    (List.range (M.numRows + 1 - k)).all fun i₀ ↦
      (List.range (M.numCols + 1 - k)).all fun j₀ ↦
        decide (0 < (contigRatSquareMatrix M k i₀ j₀).mat.det)

private def conventionalTPDecider (M : PartialRatMatrixInstance) : Bool :=
  (List.range (M.numRows * M.numCols)).all (fun idx ↦
    if h : idx / M.numCols < M.numRows ∧ idx % M.numCols < M.numCols then
      (M.mat ⟨idx / M.numCols, h.1⟩ ⟨idx % M.numCols, h.2⟩).isSome
    else false) && allContigPosDecider M

/-- `allContigPosDecider` is computable in polynomial time. -/
theorem computableInPolyTime_allContigPosDecider :
    ComputableInPolyTime encodePartialRatMatrix encodeBool allContigPosDecider := by
  have hm := computableInPolyTime_numRows_prm
  have hn := computableInPolyTime_numCols_prm
  let enc1 := encodeProdList encodePartialRatMatrix unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hk : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.2 + 1) := padd psnd (pconst 1)
  have hbi : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.numRows + 1 - (p.2 + 1)) :=
    psub (padd (pfst.comp hm) (pconst 1)) hk
  have hbj : ComputableInPolyTime enc2 unaryUnit (fun p ↦ p.1.1.numCols + 1 - (p.1.2 + 1)) :=
    psub (padd ((pfst.comp pfst).comp hn) (pconst 1)) (pfst.comp hk)
  have hdet : ComputableInPolyTime enc3 encodeBool
      (fun r ↦ decide (0 < (contigRatSquareMatrix r.1.1.1 (r.1.1.2 + 1) r.1.2 r.2).mat.det)) := by
    have hM : ComputableInPolyTime enc3 encodePartialRatMatrix (fun r ↦ r.1.1.1) :=
      pfst.comp (pfst.comp pfst)
    have hk' : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.1.2 + 1) :=
      padd ((pfst.comp pfst).comp psnd) (pconst 1)
    have hi₀ : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
    have hj₀ : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.2) := psnd
    exact ((hM.prodMk (hk'.prodMk (hi₀.prodMk hj₀))).comp
      computableInPolyTime_contigRatSquareMatrix).comp computableInPolyTime_det_pos_ratSquareMatrix
  exact ((pmin hm hn).forall_lt (hbi.forall_lt (hbj.forall_lt hdet))).of_eq fun _ ↦ rfl

private lemma det_contigRatSquareMatrix_eq (M : PartialRatMatrixInstance) (k i₀ j₀ : ℕ)
    (hi : i₀ + k ≤ M.numRows) (hj : j₀ + k ≤ M.numCols) :
    (contigRatSquareMatrix M k i₀ j₀).mat.det =
      contiguousMinor (Matrix.of fun i j ↦ (M.mat i j).getD 0) k i₀ j₀ hi hj := by
  rw [contiguousMinor_def]
  dsimp only [contigRatSquareMatrix]
  congr 1
  ext a b
  have ha : a.1 < k := a.2; have hb : b.1 < k := b.2
  rw [Matrix.of_apply, contiguousSubmatrix_apply, Matrix.of_apply]
  split_ifs with h
  · rfl
  · exact absurd ⟨by omega, by omega⟩ h

/-- Correctness of `allContigPosDecider` for total positivity via Fekete's Theorem. -/
theorem allContigPosDecider_iff_isTotallyPositive (M : PartialRatMatrixInstance)
    (_hspec : ∀ i j, (M.mat i j).isSome = true) :
    allContigPosDecider M = true ↔
      IsTotallyPositive (Matrix.of fun i j ↦ (M.mat i j).getD 0) := by
  let A : Matrix (Fin M.numRows) (Fin M.numCols) ℚ := Matrix.of fun i j ↦ (M.mat i j).getD 0
  rw [isTotallyPositive_iff_isContiguouslyPositive A]
  unfold allContigPosDecider
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h k i₀ j₀ hk hi hj
    have hklt : k - 1 < min M.numRows M.numCols := by omega
    have hilt : i₀ < M.numRows + 1 - (k - 1 + 1) := by omega
    have hjlt : j₀ < M.numCols + 1 - (k - 1 + 1) := by omega
    have hdet := h (k - 1) hklt i₀ hilt j₀ hjlt
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, det_contigRatSquareMatrix_eq M k i₀ j₀ hi hj] at hdet
    exact hdet
  · intro h t ht i₀ hi₀ j₀ hj₀
    have hi : i₀ + (t + 1) ≤ M.numRows := by omega
    have hj : j₀ + (t + 1) ≤ M.numCols := by omega
    rw [det_contigRatSquareMatrix_eq M (t + 1) i₀ j₀ hi hj]
    exact h (Nat.succ_pos t) hi hj

/-- Checking conventional total positivity on `PartialRatMatrixInstance` belongs to `InP`. -/
theorem conventionalTPLanguage_inP : InP encodePartialRatMatrix conventionalTPLanguage := by
  rw [inP_iff]
  refine ⟨conventionalTPDecider, fun M ↦ ?_, ?_⟩
  · have hallSpec :
        ((List.range (M.numRows * M.numCols)).all fun idx ↦
          if h : idx / M.numCols < M.numRows ∧ idx % M.numCols < M.numCols then
            (M.mat ⟨idx / M.numCols, h.1⟩ ⟨idx % M.numCols, h.2⟩).isSome
          else false) = true ↔ ∀ i j, (M.mat i j).isSome = true := by
      simp only [List.all_eq_true, List.mem_range]
      constructor
      · intro h i j
        have hidx : i.1 * M.numCols + j.1 < M.numRows * M.numCols := by
          have : i.1 * M.numCols + j.1 < (i.1 + 1) * M.numCols := by
            rw [Nat.add_one_mul]; exact Nat.add_lt_add_left j.2 _
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right M.numCols i.2)
        have hq := h (i.1 * M.numCols + j.1) hidx
        have hd : (i.1 * M.numCols + j.1) / M.numCols = i.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div j.pos, Nat.div_eq_of_lt j.2, Nat.add_zero]
        have hm : (i.1 * M.numCols + j.1) % M.numCols = j.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        have hb : (i.1 * M.numCols + j.1) / M.numCols < M.numRows ∧
            (i.1 * M.numCols + j.1) % M.numCols < M.numCols := by rw [hd, hm]; exact ⟨i.2, j.2⟩
        simp only [hb] at hq
        simpa [Fin.ext_iff, hd, hm] using hq
      · intro h idx hidx
        have hn : 0 < M.numCols := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hidx)
        have hb : idx / M.numCols < M.numRows ∧ idx % M.numCols < M.numCols :=
          ⟨Nat.div_lt_of_lt_mul (Nat.mul_comm M.numRows M.numCols ▸ hidx), Nat.mod_lt idx hn⟩
        simp only [hb]
        exact h _ _
    simp only [mem_conventionalTPLanguage_iff, conventionalTPDecider, Bool.and_eq_true, hallSpec]
    constructor
    · rintro ⟨hs, htp⟩
      refine ⟨hs, (allContigPosDecider_iff_isTotallyPositive M hs).mpr ?_⟩
      have hMeq : M.mat = toPartialMatrix (Matrix.of fun i j ↦ (M.mat i j).getD 0) := by
        ext i j
        rcases Option.isSome_iff_exists.mp (hs i j) with ⟨v, hv⟩
        rw [toPartialMatrix_apply, Matrix.of_apply, hv]; rfl
      rwa [hMeq, isPartialTP_toPartialMatrix_iff] at htp
    · rintro ⟨hs, hpos⟩
      refine ⟨hs, ?_⟩
      have hA := (allContigPosDecider_iff_isTotallyPositive M hs).mp hpos
      have hMeq : M.mat = toPartialMatrix (Matrix.of fun i j ↦ (M.mat i j).getD 0) := by
        ext i j
        rcases Option.isSome_iff_exists.mp (hs i j) with ⟨v, hv⟩
        rw [toPartialMatrix_apply, Matrix.of_apply, hv]; rfl
      rw [hMeq, isPartialTP_toPartialMatrix_iff]
      exact hA
  · have hmn : ComputableInPolyTime encodePartialRatMatrix unaryUnit
        (fun M ↦ M.numRows * M.numCols) :=
      pmul computableInPolyTime_numRows_prm computableInPolyTime_numCols_prm
    have his : ComputableInPolyTime (encodeProdList encodePartialRatMatrix unaryUnit) encodeBool
        (fun p ↦ if h : p.2 / p.1.numCols < p.1.numRows ∧ p.2 % p.1.numCols < p.1.numCols then
          (p.1.mat ⟨p.2 / p.1.numCols, h.1⟩ ⟨p.2 % p.1.numCols, h.2⟩).isSome
        else false) :=
      (pfst.prodMk
        ((pdiv psnd (pfst.comp computableInPolyTime_numCols_prm)).prodMk
          (pmod psnd (pfst.comp computableInPolyTime_numCols_prm)))).comp
        computableInPolyTime_isSome_prm
    exact (hmn.forall_lt his).and computableInPolyTime_allContigPosDecider

/-- Checking total positivity of a square rational matrix `Q : RatSquareMatrix` belongs to `InP`. -/
theorem ratSquareMatrixTP_inP : InP encodeRatSquareMatrix ratSquareMatrixTPLanguage := by
  let toPRM : RatSquareMatrix → PartialRatMatrixInstance :=
    fun Q ↦ ⟨Q.dim, Q.dim, toPartialMatrix Q.mat⟩
  have hred : PolyTimeManyOneReducible encodeRatSquareMatrix encodePartialRatMatrix
      ratSquareMatrixTPLanguage conventionalTPLanguage := by
    rw [polyTimeManyOneReducible_iff]
    refine ⟨toPRM, ?_, fun Q ↦ ?_⟩
    · have hdim : ComputableInPolyTime encodeRatSquareMatrix unaryUnit RatSquareMatrix.dim := by
        have hslots : ComputableInPolyTime encodeRatSquareMatrix (id : List Bool → List Bool)
            (fun Q ↦ framedGetD (encodeRatSquareMatrix Q) 0) :=
          ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl).prodMk
            (pconst 0) |>.comp computableInPolyTime_framedGetD
        exact (plen hslots).of_eq fun Q ↦ by
          rw [encodeRatSquareMatrix_def, framedGetD_encodeFramedBoolLists_eq]; simp
      have hf2 : ComputableInPolyTime encodeRatSquareMatrix (id : List Bool → List Bool)
          (fun Q ↦ List.replicate (Q.dim * Q.dim) true) :=
        prepl (pmul hdim hdim) (pconst true)
      have hf3 : ComputableInPolyTime encodeRatSquareMatrix (id : List Bool → List Bool)
          (fun Q ↦ framedGetD (encodeRatSquareMatrix Q) 1) :=
        (((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl).prodMk
          (pconst 1)).comp computableInPolyTime_framedGetD
      refine of_raw ((computableInPolyTime_framed4 (prepl hdim (pconst true))
        (prepl hdim (pconst true)) hf2 hf3).of_eq fun Q ↦ ?_)
      rw [encodePartialRatMatrix_eq]
      congr 1; congr 1
      have hflat : ((List.finRange Q.dim).flatMap fun i ↦
          (List.finRange Q.dim).map fun j ↦ ((toPRM Q).mat i j).isSome) =
          List.replicate (Q.dim * Q.dim) true := by
        refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ ?_⟩
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx
        rcases hx with ⟨i, j, rfl⟩
        rfl
      have hslot1 : framedGetD (encodeRatSquareMatrix Q) 1 =
          encodeBinaryRatList ((List.finRange Q.dim).flatMap fun i ↦
            (List.finRange Q.dim).map fun j ↦ ((toPRM Q).mat i j).getD 0) := by
        rw [encodeRatSquareMatrix_def, framedGetD_encodeFramedBoolLists_eq]
        rfl
      rw [hflat, hslot1]
    · simp [ratSquareMatrixTPLanguage, conventionalTPLanguage, toPRM]
  exact conventionalTPLanguage_inP.of_manyOneReducible hred

/-- Concrete completely specified $2 \times 2$ totally positive witness for `conventionalTPLanguage`
and `logPartialTPLanguage 0`. -/
@[expose]
def yesWitnessConventionalTP : PartialRatMatrixInstance where
  numRows := 2
  numCols := 2
  mat := toPartialMatrix (Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | _, _ => 1)

/-- `yesWitnessConventionalTP` belongs to `conventionalTPLanguage`. -/
theorem yesWitnessConventionalTP_mem : yesWitnessConventionalTP ∈ conventionalTPLanguage := by
  refine ⟨fun _ _ ↦ rfl, ?_⟩
  dsimp only [yesWitnessConventionalTP]
  rw [isPartialTP_toPartialMatrix_iff, isTotallyPositive_iff_isContiguouslyPositive]
  intro k i₀ j₀ hk hi hj
  have hk2 : k ≤ 2 := by omega
  interval_cases k
  · have hi1 : i₀ ≤ 1 := by omega
    have hj1 : j₀ ≤ 1 := by omega
    interval_cases i₀ <;> interval_cases j₀ <;>
      simp [contiguousMinor_def, contiguousSubmatrix_apply, Matrix.det_unique]
  · have hi0 : i₀ = 0 := by omega
    have hj0 : j₀ = 0 := by omega
    subst hi0 hj0
    rw [contiguousMinor_def]
    simp [contiguousSubmatrix_apply, Matrix.det_fin_two]

/-- `noWitnessPartialTP` does not belong to `conventionalTPLanguage`. -/
theorem noWitnessPartialTP_not_mem_conventional : noWitnessPartialTP ∉ conventionalTPLanguage :=
  fun h ↦ noWitnessPartialTP_not_mem ((mem_partialTPLanguage_iff noWitnessPartialTP).mpr h.2)

end Papers.arxiv_2103_08742
