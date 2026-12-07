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

public import PaperLib.Computability.Complexity.CoNP
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import Papers.arxiv_2103_08742.Defs
public import Papers.arxiv_2103_08742.PartialRatMatrix

import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.RatPoly.Encoding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2103_08742.PolyTimeDet

/-!
# Membership of Partial SSR, WSR, TP, and TN in `coNP`

Formalizes the $\mathrm{coNP}$ membership upper-bound part of Theorem 1 and Corollary 1 in
Section 3 of Daniel Carter and Charles Johnson, *The Complexity of Checking Partial Total
Positivity* (`arXiv:2103.08742v2`), via minor-mask verification and exact polynomial-time rational
determinant sign decision (`PolyTimeDet`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `partialSSRLanguage_inCoNP`, `partialWSRLanguage_inCoNP`: membership in $\mathrm{coNP}$ for
  `partialSSRLanguage e` and `partialWSRLanguage e` whenever `k ↦ decide (e k = 1)` is computable
  in unary polynomial time.
- `partialTPLanguage_inCoNP`, `partialTNLanguage_inCoNP`: unconditional membership in
  $\mathrm{coNP}$ for `partialTPLanguage` and `partialTNLanguage`.
-/

public section

namespace Papers.arxiv_2103_08742

open Computability Finset

/-! ### Private Polynomial-Time Combinators, Selection Helpers, and List Lemmas -/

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

private lemma computableInPolyTime_framed2 [Finite αΓ] {f₀ f₁ : α → List Bool}
    (h₀ : ComputableInPolyTime ea (id : List Bool → List Bool) f₀)
    (h₁ : ComputableInPolyTime ea (id : List Bool → List Bool) f₁) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeFramedBoolLists [f₀ x, f₁ x]) :=
  to_raw (pfcons h₀ (pfcons h₁ (pconst [])))

private def firstTrue (n : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range n).filter fun j ↦ !((List.range (j + 1)).any P)).length

private lemma firstTrue_eq_of_least {n r : ℕ} {P : ℕ → Bool}
    (hr : r < n) (hPr : P r = true) (hmin : ∀ i < r, P i = false) : firstTrue n P = r := by
  unfold firstTrue
  have hsplit : List.range n = List.range r ++ (List.range (n - r)).map (r + ·) := by
    have := @List.range_add r (n - r); rwa [Nat.add_sub_of_le (Nat.le_of_lt hr)] at this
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
  rw [hsplit, List.filter_append, h1, h2, List.append_nil, List.length_range]

private lemma computableInPolyTime_firstTrue [Finite αΓ]
    {bound : α → ℕ} {P : α × ℕ → Bool} (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrue (bound x) (fun i ↦ P (x, i))) := by
  have hsucc : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
      (fun p : α × ℕ ↦ p.2 + 1) := psnd.comp computableInPolyTime_succ_unary
  have hP' : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool (fun q : (α × ℕ) × ℕ ↦ P (q.1.1, q.2)) := ((pfst.comp pfst).prodMk psnd).comp hP
  exact (hbound.count_lt (hsucc.exists_lt hP').not).of_eq fun _ ↦ rfl

private def nthTrue (n : ℕ) (P : ℕ → Bool) (t : ℕ) : ℕ :=
  firstTrue n fun i ↦ P i && decide (((List.range i).filter P).length = t)

private lemma computableInPolyTime_nthTrue [Finite αΓ]
    {bound idx : α → ℕ} {P : α × ℕ → Bool} (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hidx : ComputableInPolyTime ea unaryUnit idx)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ nthTrue (bound x) (fun i ↦ P (x, i)) (idx x)) := by
  have hP' : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool (fun q : (α × ℕ) × ℕ ↦ P (q.1.1, q.2)) := ((pfst.comp pfst).prodMk psnd).comp hP
  exact (computableInPolyTime_firstTrue hbound
    (hP.and (peq (psnd.count_lt hP') (pfst.comp hidx)))).of_eq fun _ ↦ rfl

private lemma length_filter_range_eq_card_filter_lt {n r : ℕ} (hr : r ≤ n) (P : ℕ → Bool) :
    ((List.range r).filter P).length =
      ((Finset.univ.filter fun i : Fin n ↦ P i.1 = true).filter
        fun i : Fin n ↦ i.1 < r).card := by
  have hfr : List.range r = (List.finRange r).map Fin.val :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hlen : ((List.range r).filter P).length =
      (Finset.univ.filter fun i : Fin r ↦ P i.1 = true).card := by
    rw [hfr, List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
    congr 1; ext x; simp
  rw [hlen]
  refine Finset.card_bij (fun i _ ↦ Fin.castLE hr i)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨hi, i.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, hj.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, rfl⟩)

private lemma nthTrue_eq_orderEmbOfFin {n : ℕ} (P : ℕ → Bool)
    {k : ℕ} (hk : (Finset.univ.filter fun i : Fin n ↦ P i.1 = true).card = k) (t : Fin k) :
    nthTrue n P t.1 =
      ((Finset.univ.filter fun i : Fin n ↦ P i.1 = true).orderEmbOfFin hk t).1 := by
  let S := Finset.univ.filter fun i : Fin n ↦ P i.1 = true
  let emb := S.orderEmbOfFin hk
  have hcnt_emb : ∀ u : Fin k, ((List.range (emb u).1).filter P).length = u.1 := fun u ↦ by
    rw [length_filter_range_eq_card_filter_lt (le_of_lt (emb u).2) P]
    symm; rw [← Finset.card_fin u.1]
    refine Finset.card_bij (fun a _ ↦ emb ⟨a.1, Nat.lt_trans a.2 u.2⟩)
      (fun a _ ↦ Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem S hk _, emb.strictMono a.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (emb.injective h)))
      (fun x hx ↦ ?_)
    rcases Finset.mem_filter.mp hx with ⟨hxS, hxlt⟩
    obtain ⟨a, rfl⟩ := (Finset.range_orderEmbOfFin S hk ▸ hxS : x ∈ Set.range emb)
    exact ⟨⟨a.1, emb.lt_iff_lt.mp hxlt⟩, Finset.mem_univ _, rfl⟩
  refine firstTrue_eq_of_least (emb t).2 ?_ fun j hj ↦ ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hk t)).2, hcnt_emb t⟩
  · cases hPj : P j
    · rfl
    · have hjS : (⟨j, Nat.lt_trans hj (emb t).2⟩ : Fin n) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPj⟩
      obtain ⟨u, hu⟩ := (Finset.range_orderEmbOfFin S hk ▸ hjS :
        (⟨j, Nat.lt_trans hj (emb t).2⟩ : Fin n) ∈ Set.range emb)
      have hut : u < t := emb.lt_iff_lt.mp (by rw [hu]; exact hj)
      have hcnt_j : ((List.range j).filter P).length = u.1 := by
        have := hcnt_emb u; rwa [hu] at this
      simp [hcnt_j, Nat.ne_of_lt hut]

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

private lemma flatMap_finRange_eq_map_range {β : Type*} (m n : ℕ) (f : Fin m → Fin n → β)
    (g : ℕ → β) (hg : ∀ idx : ℕ, (h : idx / n < m ∧ idx % n < n) →
      g idx = f ⟨idx / n, h.1⟩ ⟨idx % n, h.2⟩) :
    ((List.finRange m).flatMap fun i ↦ (List.finRange n).map fun j ↦ f i j) =
      (List.range (m * n)).map g := by
  apply List.ext_getElem
  · rw [length_flatMap_const (m := n) (fun _ ↦ by simp), List.length_finRange,
      List.length_map, List.length_range]
  · intro idx h1 h2
    have hidx : idx < m * n := by simpa using h2
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hidx
    let i : Fin m := ⟨idx / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let j : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
    have hidx_eq : i.1 * n + j.1 = idx := by dsimp [i, j]; rw [mul_comm, Nat.div_add_mod]
    have hget := getElem?_flatMap_const (m := n) (L := List.finRange m)
      (f := fun a ↦ (List.finRange n).map fun b ↦ f a b) (fun _ ↦ by simp) i.1 j.1 j.2
    rw [hidx_eq, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (by simp [i.2]),
      List.getElem_finRange, Option.bind_some, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [j.2]), List.getElem_finRange,
      Option.map_some, Option.some.injEq] at hget
    rw [hget, List.getElem_map, List.getElem_range, hg idx ⟨i.2, j.2⟩]; rfl

private lemma dite_pair_congr {m n : ℕ} {γ : Type*} {r r' c c' : ℕ} (hr : r = r')
    (hc : c = c') (f : Fin m → Fin n → γ) (d : γ) :
    (if h : r < m ∧ c < n then f ⟨r, h.1⟩ ⟨c, h.2⟩ else d) =
      if h' : r' < m ∧ c' < n then f ⟨r', h'.1⟩ ⟨c', h'.2⟩ else d := by
  subst hr hc; rfl

private lemma count_range_getD_offset (n offset : ℕ) (w : List Bool) :
    ((List.range n).filter (fun u ↦ w.getD (offset + u) false)).length =
      ((Finset.univ : Finset (Fin n)).filter
        (fun v : Fin n ↦ w.getD (offset + v.1) false = true)).card := by
  let p : Fin n → Bool := fun v ↦ w.getD (offset + v.1) false
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]; congr 1; ext x; simp
  rw [← hlen, show List.range n = (List.finRange n).map Fin.val from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.filter_map, List.length_map]; congr 1

private lemma encodeBinaryRatList_eq_flatMap (qs : List ℚ) :
    encodeBinaryRatList qs = qs.flatMap encodeBinaryRat := by
  induction qs with
  | nil => simp
  | cons q qs ih => rw [encodeBinaryRatList_cons, ih, List.flatMap_cons]

end LocalHelpers

/-! ### Membership in `coNP` via `PolyTimeDet` -/

private def maskRowCount (M : PartialRatMatrixInstance) (w : List Bool) : ℕ :=
  ((List.range M.numRows).filter fun i ↦ w.getD i false).length

private def maskColCount (M : PartialRatMatrixInstance) (w : List Bool) : ℕ :=
  ((List.range M.numCols).filter fun j ↦ w.getD (M.numRows + j) false).length

private def maskRowIdx (M : PartialRatMatrixInstance) (w : List Bool) (a : ℕ) : ℕ :=
  nthTrue M.numRows (fun i ↦ w.getD i false) a

private def maskColIdx (M : PartialRatMatrixInstance) (w : List Bool) (b : ℕ) : ℕ :=
  nthTrue M.numCols (fun j ↦ w.getD (M.numRows + j) false) b

private def extractRatSubmatrix (M : PartialRatMatrixInstance) (w : List Bool) :
    RatSquareMatrix where
  dim := maskRowCount M w
  mat := Matrix.of fun a b ↦
    let r := maskRowIdx M w a.1; let c := maskColIdx M w b.1
    if h : r < M.numRows ∧ c < M.numCols then (M.mat ⟨r, h.1⟩ ⟨c, h.2⟩).getD 0 else 0

private def submatrixAllSpec (M : PartialRatMatrixInstance) (w : List Bool) : Bool :=
  (List.range (maskRowCount M w)).all fun a ↦
    (List.range (maskRowCount M w)).all fun b ↦
      let r := maskRowIdx M w a; let c := maskColIdx M w b
      if h : r < M.numRows ∧ c < M.numCols then (M.mat ⟨r, h.1⟩ ⟨c, h.2⟩).isSome else false

private def minorSignVerifier (e : ℕ → ℤ) (strict : Bool)
    (p : PartialRatMatrixInstance × List Bool) : Bool :=
  let M := p.1; let w := p.2; let cR := maskRowCount M w; let cC := maskColCount M w
  let ok := decide (1 ≤ cR) && decide (cR = cC) && submatrixAllSpec M w
  let Q := extractRatSubmatrix M w
  let sgnOk :=
    if strict then if decide (e cR = 1) then decide (0 < Q.mat.det) else decide (Q.mat.det < 0)
    else if decide (e cR = 1) then decide (0 ≤ Q.mat.det) else decide (Q.mat.det ≤ 0)
  !ok || sgnOk

private lemma computableInPolyTime_maskCounts :
    ComputableInPolyTime (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
      unaryUnit (fun p ↦ maskRowCount p.1 p.2) ∧
    ComputableInPolyTime (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
      unaryUnit (fun p ↦ maskColCount p.1 p.2) := by
  let enc := encodeProdList encodePartialRatMatrix (id : List Bool → List Bool)
  have hM : ComputableInPolyTime enc encodePartialRatMatrix Prod.fst := pfst
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hm := hM.comp computableInPolyTime_numRows_prm
  have hn := hM.comp computableInPolyTime_numCols_prm
  exact ⟨(hm.count_lt (pgetD (pfst.comp hw) psnd)).of_eq fun ⟨_, _⟩ ↦ rfl,
    (hn.count_lt (pgetD (pfst.comp hw) (padd (pfst.comp hm) psnd))).of_eq fun ⟨_, _⟩ ↦ rfl⟩

private lemma computableInPolyTime_maskIndices :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
        unaryUnit) unaryUnit (fun q ↦ maskRowIdx q.1.1 q.1.2 q.2) ∧
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
        unaryUnit) unaryUnit (fun q ↦ maskColIdx q.1.1 q.1.2 q.2) := by
  let enc1 := encodeProdList (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
    unaryUnit
  have hM1 : ComputableInPolyTime enc1 encodePartialRatMatrix (fun q ↦ q.1.1) := pfst.comp pfst
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp psnd
  have hm1 := hM1.comp computableInPolyTime_numRows_prm
  have hn1 := hM1.comp computableInPolyTime_numCols_prm
  exact ⟨(computableInPolyTime_nthTrue hm1 psnd (pgetD (pfst.comp hw1) psnd)).of_eq
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
    (computableInPolyTime_nthTrue hn1 psnd
      (pgetD (pfst.comp hw1) (padd (pfst.comp hm1) psnd))).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

private lemma computableInPolyTime_submatrixAllSpec :
    ComputableInPolyTime (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
      encodeBool (fun p ↦ submatrixAllSpec p.1 p.2) := by
  let enc2 := encodeProdList (encodeProdList (encodeProdList encodePartialRatMatrix
    (id : List Bool → List Bool)) unaryUnit) unaryUnit
  have hcR := computableInPolyTime_maskCounts.1
  have hM2 : ComputableInPolyTime enc2 encodePartialRatMatrix (fun q ↦ q.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hr2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ maskRowIdx q.1.1.1 q.1.1.2 q.1.2) :=
    pfst.comp computableInPolyTime_maskIndices.1
  have hc2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ maskColIdx q.1.1.1 q.1.1.2 q.2) :=
    ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_maskIndices.2
  exact (hcR.forall_lt ((pfst.comp hcR).forall_lt
    ((hM2.prodMk (hr2.prodMk hc2)).comp computableInPolyTime_isSome_prm))).of_eq fun ⟨_, _⟩ ↦ rfl

private lemma computableInPolyTime_extractRatSubmatrix :
    ComputableInPolyTime (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
      encodeRatSquareMatrix (fun p ↦ extractRatSubmatrix p.1 p.2) := by
  let enc1 := encodeProdList (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
    unaryUnit
  have hcR := computableInPolyTime_maskCounts.1
  have hM1 : ComputableInPolyTime enc1 encodePartialRatMatrix (fun q ↦ q.1.1) := pfst.comp pfst
  have hk1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ maskRowCount q.1.1 q.1.2) :=
    pfst.comp hcR
  have hr1 := (pfst.prodMk (pdiv psnd hk1)).comp computableInPolyTime_maskIndices.1
  have hc1 := (pfst.prodMk (pmod psnd hk1)).comp computableInPolyTime_maskIndices.2
  have hflat := (pmul hcR hcR).build_flatMap_bool
    ((hM1.prodMk (hr1.prodMk hc1)).comp computableInPolyTime_entryBits_prm)
  refine of_raw ((computableInPolyTime_framed2 (prepl hcR (pconst true)) hflat).of_eq
    fun ⟨M, w⟩ ↦ ?_)
  rw [encodeRatSquareMatrix_def]
  dsimp only [Function.comp_apply, extractRatSubmatrix]
  congr 1; simp only [List.cons.injEq, true_and, and_true, Matrix.of_apply]
  rw [encodeBinaryRatList_eq_flatMap,
    flatMap_finRange_eq_map_range (maskRowCount M w) (maskRowCount M w)
      (fun a b ↦ if h : maskRowIdx M w a.1 < M.numRows ∧ maskColIdx M w b.1 < M.numCols then
        (M.mat ⟨maskRowIdx M w a.1, h.1⟩ ⟨maskColIdx M w b.1, h.2⟩).getD 0 else 0)
      (fun idx ↦ if h : maskRowIdx M w (idx / maskRowCount M w) < M.numRows ∧
          maskColIdx M w (idx % maskRowCount M w) < M.numCols then
        (M.mat ⟨maskRowIdx M w (idx / maskRowCount M w), h.1⟩
          ⟨maskColIdx M w (idx % maskRowCount M w), h.2⟩).getD 0 else 0)
      (fun _ _ ↦ rfl), List.flatMap_map]

private lemma computableInPolyTime_minorSignVerifier (e : ℕ → ℤ) (strict : Bool)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    ComputableInPolyTime (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
      encodeBool (minorSignVerifier e strict) := by
  have hcR := computableInPolyTime_maskCounts.1
  have hok := ((ple (pconst 1) hcR).and (peq hcR computableInPolyTime_maskCounts.2)).and
    computableInPolyTime_submatrixAllSpec
  have hQ := computableInPolyTime_extractRatSubmatrix; have hec := hcR.comp he_poly
  have hsgn : ComputableInPolyTime
      (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool)) encodeBool
      (fun p ↦ if strict then if decide (e (maskRowCount p.1 p.2) = 1) then
          decide (0 < (extractRatSubmatrix p.1 p.2).mat.det)
        else decide ((extractRatSubmatrix p.1 p.2).mat.det < 0)
        else if decide (e (maskRowCount p.1 p.2) = 1) then
          decide (0 ≤ (extractRatSubmatrix p.1 p.2).mat.det)
        else decide ((extractRatSubmatrix p.1 p.2).mat.det ≤ 0)) := by
    cases strict
    · exact (ComputableInPolyTime.ite hec
        (hQ.comp computableInPolyTime_det_nonneg_ratSquareMatrix)
        (hQ.comp computableInPolyTime_det_le_zero_ratSquareMatrix)).of_eq fun _ ↦ rfl
    · exact (ComputableInPolyTime.ite hec
        (hQ.comp computableInPolyTime_det_pos_ratSquareMatrix)
        (hQ.comp computableInPolyTime_det_lt_zero_ratSquareMatrix)).of_eq fun _ ↦ rfl
  exact (hok.not.or hsgn).of_eq fun ⟨_, _⟩ ↦ rfl

private lemma extractRatSubmatrix_det_eq_of_eq (M : PartialRatMatrixInstance) (w : List Bool)
    (heq : maskRowCount M w = maskColCount M w) :
    ∃ (r : Fin (maskRowCount M w) ↪o Fin M.numRows)
      (c : Fin (maskRowCount M w) ↪o Fin M.numCols),
      (submatrixAllSpec M w = true ↔ IsSpecifiedSubmatrix M.mat r c) ∧
      (extractRatSubmatrix M w).mat.det = specifiedMinor M.mat r c := by
  let I : Finset (Fin M.numRows) := Finset.univ.filter fun i ↦ w.getD i.1 false = true
  let J : Finset (Fin M.numCols) := Finset.univ.filter fun j ↦ w.getD (M.numRows + j.1) false = true
  have hcR : maskRowCount M w = #I := by
    simpa only [maskRowCount, zero_add] using count_range_getD_offset M.numRows 0 w
  have hcC : maskColCount M w = #J := count_range_getD_offset M.numCols M.numRows w
  have hIcard : #I = maskRowCount M w := hcR.symm
  have hJcard : #J = maskRowCount M w := hcC.symm.trans heq.symm
  let r := I.orderEmbOfFin hIcard; let c := J.orderEmbOfFin hJcard
  have hr_eq : ∀ a : Fin (maskRowCount M w), maskRowIdx M w a.1 = (r a).1 := fun a ↦ by
    simpa only [maskRowIdx] using nthTrue_eq_orderEmbOfFin (fun i ↦ w.getD i false) hIcard a
  have hc_eq : ∀ b : Fin (maskRowCount M w), maskColIdx M w b.1 = (c b).1 := fun b ↦ by
    simpa only [maskColIdx] using
      nthTrue_eq_orderEmbOfFin (fun j ↦ w.getD (M.numRows + j) false) hJcard b
  refine ⟨r, c, ?_, ?_⟩
  · simp only [submatrixAllSpec, List.all_eq_true, List.mem_range, isSpecifiedSubmatrix_def]
    refine ⟨fun hall a b ↦ ?_, fun hspec a ha b hb ↦ ?_⟩
    · have h := hall a.1 a.2 b.1 b.2
      rw [dite_pair_congr (hr_eq a) (hc_eq b) (fun i j ↦ (M.mat i j).isSome) false] at h
      simpa [(r a).2, (c b).2] using h
    · rw [dite_pair_congr (hr_eq ⟨a, ha⟩) (hc_eq ⟨b, hb⟩) (fun i j ↦ (M.mat i j).isSome) false]
      simpa [(r ⟨a, ha⟩).2, (c ⟨b, hb⟩).2] using hspec ⟨a, ha⟩ ⟨b, hb⟩
  · rw [specifiedMinor_def]; congr 1; ext a b
    change (if h : maskRowIdx M w a.1 < M.numRows ∧ maskColIdx M w b.1 < M.numCols then
      (M.mat ⟨maskRowIdx M w a.1, h.1⟩ ⟨maskColIdx M w b.1, h.2⟩).getD 0 else 0) =
      (M.mat (r a) (c b)).getD 0
    rw [dite_pair_congr (hr_eq a) (hc_eq b) (fun i j ↦ (M.mat i j).getD 0) 0]
    simp [(r a).2, (c b).2]

private lemma mask_from_embeddings (M : PartialRatMatrixInstance) {k : ℕ}
    (r : Fin k ↪o Fin M.numRows) (c : Fin k ↪o Fin M.numCols) :
    ∃ w : List Bool, w.length ≤ (encodePartialRatMatrix M).length ∧
      maskRowCount M w = k ∧ maskColCount M w = k ∧
      (1 ≤ k → (submatrixAllSpec M w = true ↔ IsSpecifiedSubmatrix M.mat r c)) ∧
      (extractRatSubmatrix M w).mat.det = specifiedMinor M.mat r c := by
  let I := Finset.univ.image r; let J := Finset.univ.image c
  have hIcard : #I = k := by rw [Finset.card_image_of_injective _ r.injective, Finset.card_fin]
  have hJcard : #J = k := by rw [Finset.card_image_of_injective _ c.injective, Finset.card_fin]
  let wR := (List.finRange M.numRows).map fun i ↦ decide (i ∈ I)
  let wC := (List.finRange M.numCols).map fun j ↦ decide (j ∈ J)
  let w := wR ++ wC
  have hwR_len : wR.length = M.numRows := by simp [wR]
  have hw_len : w.length ≤ (encodePartialRatMatrix M).length := by
    have hle := numRows_add_numCols_le_length_encodePartialRatMatrix M
    simp only [w, wR, wC, List.length_append, List.length_map, List.length_finRange]; omega
  have hw_row : ∀ i : Fin M.numRows, w.getD i.1 false = decide (i ∈ I) := fun i ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hwR_len]; exact i.2)]
    simp [wR, i.2]
  have hw_col : ∀ j : Fin M.numCols, w.getD (M.numRows + j.1) false = decide (j ∈ J) := fun j ↦ by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hwR_len]; exact Nat.le_add_right _ _)]
    simp [wC, hwR_len, j.2]
  let I' := Finset.univ.filter fun i : Fin M.numRows ↦ w.getD i.1 false = true
  let J' := Finset.univ.filter fun j : Fin M.numCols ↦ w.getD (M.numRows + j.1) false = true
  have hI' : I' = I := by
    ext i; simp only [I', Finset.mem_filter, Finset.mem_univ, true_and, hw_row, decide_eq_true_eq]
  have hJ' : J' = J := by
    ext j; simp only [J', Finset.mem_filter, Finset.mem_univ, true_and, hw_col, decide_eq_true_eq]
  have hcR : maskRowCount M w = k := by
    have := count_range_getD_offset M.numRows 0 w; simp only [zero_add] at this
    change ((List.range M.numRows).filter fun u ↦ w.getD u false).length = #I' at this
    rw [hI', hIcard] at this; exact this
  have hcC : maskColCount M w = k := by
    have := count_range_getD_offset M.numCols M.numRows w
    change ((List.range M.numCols).filter fun u ↦ w.getD (M.numRows + u) false).length =
      #J' at this
    rw [hJ', hJcard] at this; exact this
  have hI'card : #I' = maskRowCount M w := by rw [hI', hIcard, hcR]
  have hJ'card : #J' = maskRowCount M w := by rw [hJ', hJcard, hcR]
  have hr_eq : I'.orderEmbOfFin hI'card = (Fin.castOrderIso hcR).toOrderEmbedding.trans r := by
    symm; refine Finset.orderEmbOfFin_unique' hI'card fun x ↦ ?_
    rw [hI']; exact Finset.mem_image_of_mem r (Finset.mem_univ _)
  have hc_eq : J'.orderEmbOfFin hJ'card = (Fin.castOrderIso hcR).toOrderEmbedding.trans c := by
    symm; refine Finset.orderEmbOfFin_unique' hJ'card fun x ↦ ?_
    rw [hJ']; exact Finset.mem_image_of_mem c (Finset.mem_univ _)
  have hrow_idx : ∀ a : Fin (maskRowCount M w), maskRowIdx M w a.1 = (r ⟨a.1, by omega⟩).1 :=
    fun a ↦ by
      rw [show maskRowIdx M w a.1 = (I'.orderEmbOfFin hI'card a).1 from
        nthTrue_eq_orderEmbOfFin (fun i ↦ w.getD i false) hI'card a, hr_eq]; rfl
  have hcol_idx : ∀ b : Fin (maskRowCount M w), maskColIdx M w b.1 = (c ⟨b.1, by omega⟩).1 :=
    fun b ↦ by
      rw [show maskColIdx M w b.1 = (J'.orderEmbOfFin hJ'card b).1 from
        nthTrue_eq_orderEmbOfFin (fun j ↦ w.getD (M.numRows + j) false) hJ'card b, hc_eq]; rfl
  refine ⟨w, hw_len, hcR, hcC, fun _ ↦ ?_, ?_⟩
  · simp only [submatrixAllSpec, List.all_eq_true, List.mem_range, isSpecifiedSubmatrix_def]
    refine ⟨fun hall a b ↦ ?_, fun hspec a ha b hb ↦ ?_⟩
    · have h := hall a.1 (by omega) b.1 (by omega)
      rw [dite_pair_congr (hrow_idx ⟨a.1, by omega⟩) (hcol_idx ⟨b.1, by omega⟩)
        (fun i j ↦ (M.mat i j).isSome) false] at h
      simpa [(r a).2, (c b).2] using h
    · rw [dite_pair_congr (hrow_idx ⟨a, ha⟩) (hcol_idx ⟨b, hb⟩)
        (fun i j ↦ (M.mat i j).isSome) false]
      simpa [(r ⟨a, by omega⟩).2, (c ⟨b, by omega⟩).2] using hspec ⟨a, by omega⟩ ⟨b, by omega⟩
  · rw [specifiedMinor_def]
    let Q' : Matrix (Fin (maskRowCount M w)) (Fin (maskRowCount M w)) ℚ :=
      Matrix.of fun a b ↦
        let r := maskRowIdx M w a.1; let c := maskColIdx M w b.1
        if h : r < M.numRows ∧ c < M.numCols then (M.mat ⟨r, h.1⟩ ⟨c, h.2⟩).getD 0 else 0
    have hdet_eq : (extractRatSubmatrix M w).mat.det = Q'.det := rfl
    have hmat_eq : Q' =
        (extractSpecifiedSubmatrix M.mat r c).reindex
          (finCongr hcR.symm) (finCongr hcR.symm) := by
      ext a b
      dsimp only [Q', Matrix.of_apply, Matrix.reindex_apply, finCongr_apply,
        extractSpecifiedSubmatrix_apply]
      rw [dite_pair_congr (hrow_idx a) (hcol_idx b) (fun i j ↦ (M.mat i j).getD 0) 0]
      simp [(r ⟨a.1, by omega⟩).2, (c ⟨b.1, by omega⟩).2]; rfl
    rw [hdet_eq, hmat_eq, Matrix.det_reindex_self]

private lemma inCoNP_minorSign_aux (e : ℕ → ℤ) (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1)))
    (strict : Bool) (L : Set PartialRatMatrixInstance)
    (hL : ∀ M, M ∈ L ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin M.numRows) (c : Fin k ↪o Fin M.numCols),
        IsSpecifiedSubmatrix M.mat r c →
          if strict then 0 < (e k : ℚ) * specifiedMinor M.mat r c
          else 0 ≤ (e k : ℚ) * specifiedMinor M.mat r c) :
    InCoNP encodePartialRatMatrix L := by
  refine inCoNP_iff.mpr ⟨Polynomial.X, minorSignVerifier e strict,
    computableInPolyTime_minorSignVerifier e strict he_poly, fun M ↦ ?_⟩
  rw [hL M, Polynomial.eval_X]
  constructor
  · intro hM w _; dsimp only [minorSignVerifier]
    by_cases hok : (decide (1 ≤ maskRowCount M w) &&
        decide (maskRowCount M w = maskColCount M w) && submatrixAllSpec M w) = true
    · rcases (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hok) with ⟨⟨h1, heq⟩, hall⟩
      obtain ⟨r, c, hspec_iff, hdet⟩ := extractRatSubmatrix_det_eq_of_eq M w heq
      have hsign := hM h1 r c (hspec_iff.mp hall); rw [← hdet] at hsign
      rw [hok, Bool.not_true, Bool.false_or]
      cases strict <;> rcases he h1 with he1 | he1 <;> simp [he1] at hsign ⊢ <;> linarith
    · simp [hok]
  · intro hall k hk r c hspec
    obtain ⟨w, hw_len, hcR, hcC, hallSpec, hdet⟩ := mask_from_embeddings M r c
    have hw := hall w hw_len; dsimp only [minorSignVerifier] at hw
    have hok : (decide (1 ≤ maskRowCount M w) &&
        decide (maskRowCount M w = maskColCount M w) && submatrixAllSpec M w) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hcR ▸ hk, hcR.trans hcC.symm⟩, (hallSpec hk).mpr hspec⟩
    rw [hok, Bool.not_true, Bool.false_or, hcR, hdet] at hw
    cases strict <;> rcases he hk with he1 | he1 <;>
      simp [he1, show ((-1 : ℤ) = 1) ↔ False by decide] at hw ⊢ <;> linarith

/-- **Theorem 1 ($\mathrm{coNP}$ membership for Partial SSR)**: `partialSSRLanguage e` lies in
`InCoNP` for any unary poly-time sign signature `e`. -/
theorem partialSSRLanguage_inCoNP (e : ℕ → ℤ) (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    InCoNP encodePartialRatMatrix (partialSSRLanguage e) :=
  inCoNP_minorSign_aux e he he_poly true (partialSSRLanguage e) fun _ ↦ by
    simp [isPartialSSR_def]

/-- **Theorem 1 ($\mathrm{coNP}$ membership for Partial WSR)**: `partialWSRLanguage e` lies in
`InCoNP` for any unary poly-time sign signature `e`. -/
theorem partialWSRLanguage_inCoNP (e : ℕ → ℤ) (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    InCoNP encodePartialRatMatrix (partialWSRLanguage e) :=
  inCoNP_minorSign_aux e he he_poly false (partialWSRLanguage e) fun _ ↦ by
    simp [isPartialWSR_def]

/-- **Corollary 1 ($\mathrm{coNP}$ membership for Partial TP)**: `partialTPLanguage` is in
`InCoNP`. -/
theorem partialTPLanguage_inCoNP : InCoNP encodePartialRatMatrix partialTPLanguage := by
  rw [← partialSSRLanguage_allOnes_eq]
  exact partialSSRLanguage_inCoNP allOnesSignature isSignSignature_allOnesSignature
    computableInPolyTime_allOnes

/-- **Corollary 1 ($\mathrm{coNP}$ membership for Partial TN)**: `partialTNLanguage` is in
`InCoNP`. -/
theorem partialTNLanguage_inCoNP : InCoNP encodePartialRatMatrix partialTNLanguage := by
  rw [← partialWSRLanguage_allOnes_eq]
  exact partialWSRLanguage_inCoNP allOnesSignature isSignSignature_allOnesSignature
    computableInPolyTime_allOnes

end Papers.arxiv_2103_08742
