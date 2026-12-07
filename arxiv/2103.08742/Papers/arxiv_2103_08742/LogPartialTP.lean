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
public import Papers.arxiv_2103_08742.Algorithms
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
import Papers.arxiv_2103_08742.ConventionalTP

/-!
# Polynomial-Time Recursive Algorithm for $O(\log n)$-Unspecified Partial TP (Section 4)

Formalizes the polynomial-time Turing-machine (`Computability.InP`) claims of Section 4 of Daniel
Carter and Charles Johnson, *The Complexity of Checking Partial Total Positivity*
(`arXiv:2103.08742v2`, lines 28, 37, and 120–128) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `logPartialHereditary_inP`, `logPartialProperty_inP`: Section 4's recursive splitting algorithm
  (lines 120–128) decides any hereditary partial matrix property (including partial SSR/WSR/TN) in
  `InP` when $x \le c \lfloor \log_2 \max(m, n) \rfloor$, given a polynomial-time decider on
  conventional matrices.
- `logPartialTPLanguage_inP`, `exists_polyTime_decider_isPartialTP_of_le_mul_log`: unconditional
  `InP` membership and polynomial-time promise decider for checking partial TP with at most
  $c \lfloor \log_2 \max(m, n) \rfloor$ unspecified entries for any fixed $c : \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2103_08742

open Computability Finset

/-! ### Private Polynomial-Time Combinators and Mask Helpers -/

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
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pset {f : α → List Bool} {i : α → ℕ} {b : α → Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hi : ComputableInPolyTime ea unaryUnit i)
    (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (f x).set (i x) (b x)) :=
  ((hf.prodMk hi).prodMk hb).comp computableInPolyTime_list_set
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

private lemma pmax {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ max (f x) (g x)) :=
  ((ple hf hg).ite hg hf).of_eq fun x ↦ by by_cases h : f x ≤ g x <;> simp [h, le_of_not_ge]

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

private def firstTrue (n : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range n).filter fun j ↦ !((List.range (j + 1)).any P)).length

private lemma firstTrue_eq_of_least {n r : ℕ} {P : ℕ → Bool}
    (hr : r < n) (hPr : P r = true) (hmin : ∀ i < r, P i = false) : firstTrue n P = r := by
  have hpred : ∀ j ∈ List.range n,
      (!((List.range (j + 1)).any P)) = decide (j < r) := by
    intro j hj
    rw [List.mem_range] at hj
    by_cases hjr : j < r
    · have hfalse : (List.range (j + 1)).any P = false := by
        rw [List.any_eq_false]
        intro i hi
        rw [List.mem_range] at hi
        simp [hmin i (by omega)]
      simp [hjr, hfalse]
    · have htrue : (List.range (j + 1)).any P = true := by
        rw [List.any_eq_true]
        exact ⟨r, List.mem_range.mpr (by omega), hPr⟩
      simp [hjr, htrue]
  unfold firstTrue
  rw [List.filter_congr fun j hj ↦ hpred j hj]
  have hlen : ((List.range n).filter fun j ↦ decide (j < r)).length = r := by
    have hsplit : List.range n = List.range r ++ (List.range (n - r)).map (r + ·) := by
      have : n = r + (n - r) := by omega
      conv_lhs => rw [this, List.range_add]
    rw [hsplit, List.filter_append, List.length_append]
    have h1 : (List.range r).filter (fun j ↦ decide (j < r)) = List.range r := by
      rw [List.filter_eq_self]
      intro j hj
      simp [List.mem_range.mp hj]
    have h2 : ((List.range (n - r)).map (r + ·)).filter (fun j ↦ decide (j < r)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      rw [List.mem_map] at hj
      rcases hj with ⟨t, _, rfl⟩
      simp
    rw [h1, h2]
    simp
  exact hlen

private lemma computableInPolyTime_firstTrue [Finite αΓ]
    {bound : α → ℕ} {P : α × ℕ → Bool} (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrue (bound x) (fun i ↦ P (x, i))) := by
  have hJ : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun q ↦ q.2 + 1) :=
    padd psnd (pconst 1)
  have hP' : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool (fun r ↦ P (r.1.1, r.2)) :=
    ((pfst.comp pfst).prodMk psnd).comp hP
  exact (hbound.count_lt (hJ.exists_lt hP').not).of_eq fun _ ↦ rfl

private def nthTrue (n : ℕ) (P : ℕ → Bool) (t : ℕ) : ℕ :=
  firstTrue n fun i ↦ P i && decide (((List.range i).filter P).length = t)

private lemma computableInPolyTime_nthTrue [Finite αΓ]
    {bound idx : α → ℕ} {P : α × ℕ → Bool} (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hidx : ComputableInPolyTime ea unaryUnit idx)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ nthTrue (bound x) (fun i ↦ P (x, i)) (idx x)) := by
  have h1 : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P := hP
  have hcnt : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
      (fun q ↦ ((List.range q.2).filter fun i ↦ P (q.1, i)).length) :=
    psnd.count_lt (((pfst.comp pfst).prodMk psnd).comp hP)
  exact (computableInPolyTime_firstTrue hbound (h1.and (peq hcnt (pfst.comp hidx)))).of_eq
    fun _ ↦ rfl

private lemma length_filter_eq_sum_range (r : ℕ) (P : ℕ → Bool) :
    ((List.range r).filter P).length = ∑ x ∈ Finset.range r, if P x = true then 1 else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ih]
    cases hPr : P r <;> simp [hPr]

private lemma card_fin_filter_lt {k : ℕ} (t : Fin k) :
    (Finset.univ.filter (· < t)).card = t.1 := by
  rw [← Finset.card_range t.1]
  refine Finset.card_bij' (fun u _ ↦ u.1)
    (fun j hj ↦ ⟨j, (Finset.mem_range.mp hj).trans t.2⟩)
    (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
    (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl)

private lemma length_filter_range_eq_card_filter_lt {n r : ℕ} (hr : r ≤ n) (P : ℕ → Bool) :
    ((List.range r).filter P).length =
      ((Finset.univ.filter fun i : Fin n ↦ P i.1 = true).filter
        fun i : Fin n ↦ i.1 < r).card := by
  have hcard : ((List.range r).filter P).length =
      ((Finset.range r).filter fun x ↦ P x = true).card := by
    rw [length_filter_eq_sum_range, Finset.card_filter]
  rw [hcard]
  refine Finset.card_bij'
    (fun x hx ↦ ⟨x, (Finset.mem_range.mp (Finset.mem_filter.mp hx).1).trans_le hr⟩)
    (fun x _ ↦ x.1)
    (fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxr, hPx⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPx⟩, Finset.mem_range.mp hxr⟩)
    (fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxP, hxr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxr, (Finset.mem_filter.mp hxP).2⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ Fin.ext rfl)

private lemma nthTrue_eq_orderEmbOfFin {n : ℕ} (P : ℕ → Bool)
    {k : ℕ} (hk : (Finset.univ.filter fun i : Fin n ↦ P i.1 = true).card = k) (t : Fin k) :
    nthTrue n P t.1 =
      ((Finset.univ.filter fun i : Fin n ↦ P i.1 = true).orderEmbOfFin hk t).1 := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ P i.1 = true
  let e := S.orderEmbOfFin hk
  let r : ℕ := (e t).1
  have hrn : r < n := (e t).2
  have hPr : P r = true := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hk t)).2
  have hcnt : ((List.range r).filter P).length = t.1 := by
    rw [length_filter_range_eq_card_filter_lt (le_of_lt hrn) P]
    have hset : S.filter (fun i : Fin n ↦ i.1 < r) =
        Finset.image e (Finset.univ.filter (· < t)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨hiS, hir⟩
        have hie : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hiS
        rcases hie with ⟨s, rfl⟩
        exact ⟨s, e.lt_iff_lt.mp hir, rfl⟩
      · rintro ⟨s, hst, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem S hk s, e.lt_iff_lt.mpr hst⟩
    change (S.filter (fun i : Fin n ↦ i.1 < r)).card = t.1
    rw [hset, Finset.card_image_of_injective _ e.injective, card_fin_filter_lt]
  have hmin : ∀ i < r, (P i && decide (((List.range i).filter P).length = t.1)) = false := by
    intro i hi
    by_cases hPi : P i = true
    · have hiS : (⟨i, hi.trans hrn⟩ : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩
      have hie : (⟨i, hi.trans hrn⟩ : Fin n) ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hiS
      rcases hie with ⟨s, hs⟩
      have hst : s < t := e.lt_iff_lt.mp (by change (e s).1 < (e t).1; rw [hs]; exact hi)
      have hcnt_i : ((List.range i).filter P).length = s.1 := by
        rw [length_filter_range_eq_card_filter_lt (le_of_lt (hi.trans hrn)) P]
        have hset : S.filter (fun x : Fin n ↦ x.1 < i) =
            Finset.image e (Finset.univ.filter (· < s)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro ⟨hxS, hxi⟩
            have hxe : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxS
            rcases hxe with ⟨u, rfl⟩
            exact ⟨u, e.lt_iff_lt.mp (by change (e u).1 < (e s).1; rw [hs]; exact hxi), rfl⟩
          · rintro ⟨u, hus, rfl⟩
            refine ⟨Finset.orderEmbOfFin_mem S hk u, ?_⟩
            have : e u < e s := e.lt_iff_lt.mpr hus
            change (e u).1 < i
            rw [← Fin.val_mk (hi.trans hrn), ← hs]
            exact this
        change (S.filter (fun x : Fin n ↦ x.1 < i)).card = s.1
        rw [hset, Finset.card_image_of_injective _ e.injective, card_fin_filter_lt]
      have hne : s.1 ≠ t.1 := Nat.ne_of_lt hst
      simp [hPi, hcnt_i, hne]
    · simp [Bool.eq_false_iff.mpr hPi]
  exact firstTrue_eq_of_least hrn ((Bool.and_eq_true _ _).mpr ⟨hPr, decide_eq_true hcnt⟩) hmin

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

private lemma encodeBinaryRatList_eq_flatMap (qs : List ℚ) :
    encodeBinaryRatList qs = qs.flatMap encodeBinaryRat := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp [encodeBinaryRatList_cons, ih]

private lemma maskRowCount_eq_card (M : PartialRatMatrixInstance) (w : List Bool) :
    ((List.range M.numRows).filter fun i ↦ w.getD i false).length =
      (Finset.univ.filter fun i : Fin M.numRows ↦ w.getD i.1 false = true).card := by
  simpa using length_filter_range_eq_card_filter_lt (le_refl M.numRows) (fun i ↦ w.getD i false)

private lemma maskColCount_eq_card (M : PartialRatMatrixInstance) (w : List Bool) :
    ((List.range M.numCols).filter fun j ↦ w.getD (M.numRows + j) false).length =
      (Finset.univ.filter fun j : Fin M.numCols ↦ w.getD (M.numRows + j.1) false = true).card := by
  simpa using length_filter_range_eq_card_filter_lt (le_refl M.numCols)
    (fun j ↦ w.getD (M.numRows + j) false)

private def maskRowCount (M : PartialRatMatrixInstance) (w : List Bool) : ℕ :=
  ((List.range M.numRows).filter fun i ↦ w.getD i false).length

private def maskColCount (M : PartialRatMatrixInstance) (w : List Bool) : ℕ :=
  ((List.range M.numCols).filter fun j ↦ w.getD (M.numRows + j) false).length

private def maskRowIdx (M : PartialRatMatrixInstance) (w : List Bool) (a : ℕ) : ℕ :=
  nthTrue M.numRows (fun i ↦ w.getD i false) a

private def maskColIdx (M : PartialRatMatrixInstance) (w : List Bool) (b : ℕ) : ℕ :=
  nthTrue M.numCols (fun j ↦ w.getD (M.numRows + j) false) b

private lemma computableInPolyTime_maskCounts :
    ComputableInPolyTime (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
      unaryUnit (fun p ↦ maskRowCount p.1 p.2) ∧
    ComputableInPolyTime (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
      unaryUnit (fun p ↦ maskColCount p.1 p.2) := by
  let enc := encodeProdList encodePartialRatMatrix (id : List Bool → List Bool)
  have hm : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.numRows) :=
    pfst.comp computableInPolyTime_numRows_prm
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.numCols) :=
    pfst.comp computableInPolyTime_numCols_prm
  refine ⟨(hm.count_lt (pgetD (pfst.comp psnd) psnd)).of_eq fun _ ↦ rfl,
    (hn.count_lt (pgetD (pfst.comp psnd) (padd (pfst.comp hm) psnd))).of_eq fun _ ↦ rfl⟩

private lemma computableInPolyTime_maskIndices :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
        unaryUnit) unaryUnit (fun q ↦ maskRowIdx q.1.1 q.1.2 q.2) ∧
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
        unaryUnit) unaryUnit (fun q ↦ maskColIdx q.1.1 q.1.2 q.2) := by
  have hM : ComputableInPolyTime
      (encodeProdList (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
        unaryUnit) encodePartialRatMatrix (fun q ↦ q.1.1) := pfst.comp pfst
  have hm := hM.comp computableInPolyTime_numRows_prm
  have hn := hM.comp computableInPolyTime_numCols_prm
  refine ⟨(computableInPolyTime_nthTrue hm psnd
    (pgetD (pfst.comp (pfst.comp psnd)) psnd)).of_eq fun _ ↦ rfl,
    (computableInPolyTime_nthTrue hn psnd
      (pgetD (pfst.comp (pfst.comp psnd)) (padd (pfst.comp hm) psnd))).of_eq fun _ ↦ rfl⟩

end LocalHelpers

/-! ### Recursive Splitting Leaf Mask and Logarithmic Unspecified Bound -/

section RecursiveSplittingInP

private def isUnspecFlat (M : PartialRatMatrixInstance) (u : ℕ) : Bool :=
  if h : u / M.numCols < M.numRows ∧ u % M.numCols < M.numCols then
    !(M.mat ⟨u / M.numCols, h.1⟩ ⟨u % M.numCols, h.2⟩).isSome
  else false

private def numUnspecifiedPRM (M : PartialRatMatrixInstance) : ℕ :=
  ((List.range (M.numRows * M.numCols)).filter (isUnspecFlat M)).length

private lemma numUnspecifiedPRM_eq (M : PartialRatMatrixInstance) :
    numUnspecifiedPRM M = numUnspecified M.mat := by
  rw [numUnspecified_eq_card_filter]
  unfold numUnspecifiedPRM
  rw [Finset.card_filter, length_filter_eq_sum_range]
  refine Finset.sum_bij'
    (fun u hu ↦
      have hu' : u < M.numRows * M.numCols := Finset.mem_range.mp hu
      have hn : 0 < M.numCols := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hu')
      (⟨u / M.numCols, Nat.div_lt_of_lt_mul (Nat.mul_comm M.numRows M.numCols ▸ hu')⟩,
        ⟨u % M.numCols, Nat.mod_lt u hn⟩))
    (fun p _ ↦ p.1.1 * M.numCols + p.2.1)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p _ ↦ Finset.mem_range.mpr <| lt_of_lt_of_le
      (by rw [Nat.add_one_mul]; exact Nat.add_lt_add_left p.2.2 _)
      (Nat.mul_le_mul_right M.numCols p.1.2))
    (fun _ _ ↦ by dsimp only; rw [Nat.mul_comm, Nat.div_add_mod])
    (fun p _ ↦ by
      ext
      · simp [Nat.mul_comm p.1.1 M.numCols, Nat.mul_add_div p.2.pos, Nat.div_eq_of_lt p.2.2]
      · simp [Nat.mul_comm p.1.1 M.numCols, Nat.mod_eq_of_lt p.2.2])
    (fun u hu ↦ by
      have hu' : u < M.numRows * M.numCols := Finset.mem_range.mp hu
      have hb : u / M.numCols < M.numRows ∧ u % M.numCols < M.numCols :=
        ⟨Nat.div_lt_of_lt_mul (Nat.mul_comm M.numRows M.numCols ▸ hu'),
          Nat.mod_lt u (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hu'))⟩
      simp [isUnspecFlat, hb, Option.isNone_iff_eq_none])

private lemma computableInPolyTime_numUnspecifiedPRM :
    ComputableInPolyTime encodePartialRatMatrix unaryUnit numUnspecifiedPRM := by
  have hm : ComputableInPolyTime (encodeProdList encodePartialRatMatrix unaryUnit) unaryUnit
      (fun p ↦ p.1.numRows) := pfst.comp computableInPolyTime_numRows_prm
  have hn : ComputableInPolyTime (encodeProdList encodePartialRatMatrix unaryUnit) unaryUnit
      (fun p ↦ p.1.numCols) := pfst.comp computableInPolyTime_numCols_prm
  have hi := pdiv psnd hn
  have hj := pmod psnd hn
  have his := (pfst.prodMk (hi.prodMk hj)).comp computableInPolyTime_isSome_prm
  have hflat : ComputableInPolyTime (encodeProdList encodePartialRatMatrix unaryUnit) encodeBool
      (fun p ↦ isUnspecFlat p.1 p.2) :=
    (((ple hm hi).not.and (ple hn hj).not).and his.not).of_eq fun p ↦ by
      dsimp only [isUnspecFlat]
      split_ifs with h1
      · simp [h1]
      · simp [h1]; omega
  exact ((pmul computableInPolyTime_numRows_prm computableInPolyTime_numCols_prm).count_lt
    hflat).of_eq fun _ ↦ rfl

private def natLog2Step (n : ℕ) (st : List Bool) : List Bool :=
  let k := (framedGetD st 0).length
  let p := (framedGetD st 1).length
  if decide (2 * p ≤ n) then
    encodeFramedBoolLists [List.replicate (k + 1) true, List.replicate (2 * p) true]
  else st

private lemma natLog2Step_inv (n : ℕ) : ∀ t ≤ n,
    ∃ k p,
      iterUnary (fun q : (ℕ × ℕ) × List Bool ↦ natLog2Step q.1.1 q.2)
        (fun _ ↦ encodeFramedBoolLists [[], [true]])
        n t = encodeFramedBoolLists [List.replicate k true, List.replicate p true] ∧
      p = 2 ^ k ∧ p ≤ max n 1 ∧ k ≤ n ∧ (2 * p ≤ n → k = t)
  | 0, _ => by
    rw [iterUnary_zero]
    exact ⟨0, 1, rfl, rfl, le_max_right n 1, Nat.zero_le n, fun _ ↦ rfl⟩
  | t + 1, ht => by
    rcases natLog2Step_inv n t (Nat.le_of_lt ht) with ⟨k, p, hst, hpk, hpn, hkn, hkt⟩
    rw [iterUnary_succ, hst]
    dsimp only [natLog2Step]
    rw [framedGetD_encodeFramedBoolLists_eq, framedGetD_encodeFramedBoolLists_eq]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_replicate]
    by_cases h2p : 2 * p ≤ n
    · have hk1 : k + 1 ≤ n := by have hkn' : k = t := hkt h2p; omega
      refine ⟨k + 1, 2 * p, by simp [h2p], ?_, le_trans h2p (le_max_left n 1), hk1, ?_⟩
      · rw [hpk, pow_succ']
      · intro _; exact congrArg (· + 1) (hkt (le_trans (by omega) h2p))
    · refine ⟨k, p, by simp [h2p], hpk, hpn, hkn, fun hle ↦ absurd hle h2p⟩

private lemma natLog2_eq_iterUnary (n : ℕ) :
    (framedGetD
      (iterUnary (fun q : (ℕ × ℕ) × List Bool ↦ natLog2Step q.1.1 q.2)
        (fun _ ↦ encodeFramedBoolLists [[], [true]]) n n) 0).length = Nat.log 2 n := by
  rcases natLog2Step_inv n n le_rfl with ⟨k, p, hst, hpk, hpn, _, hkt⟩
  rw [hst, framedGetD_encodeFramedBoolLists_eq]
  simp only [List.getD_cons_zero, List.length_replicate]
  by_cases hn0 : n = 0
  · subst hn0
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hmax0 : max 0 1 = 1 := by decide
    have hp1 : p = 1 := by omega
    have hk0 : k = 0 := (Nat.pow_eq_one.mp (hpk ▸ hp1)).resolve_left (by decide)
    simp [hk0]
  · have hpn' : 2 ^ k ≤ n := by rw [← hpk]; omega
    have hgt : n < 2 ^ (k + 1) := by
      by_contra hle
      have hk_eq : k = n := hkt (by rw [hpk, ← pow_succ']; exact Nat.le_of_not_gt hle)
      have hpow : k < 2 ^ k := Nat.lt_pow_self (by decide)
      omega
    exact ((Nat.log_eq_iff (Or.inr ⟨by decide, hn0⟩)).mpr ⟨hpn', hgt⟩).symm

private lemma computableInPolyTime_natLog2 :
    ComputableInPolyTime unaryUnit unaryUnit (Nat.log 2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦ natLog2Step q.1.1 q.2
  have hstep : ComputableInPolyTime enc (id : List Bool → List Bool) step := by
    have hn : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × List Bool ↦ q.1.1) :=
      pfst.comp pfst
    have hst : ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun q : (ℕ × ℕ) × List Bool ↦ q.2) := psnd
    have hk : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × List Bool ↦
        (framedGetD q.2 0).length) :=
      plen ((hst.prodMk (pconst 0)).comp computableInPolyTime_framedGetD)
    have hp : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × List Bool ↦
        (framedGetD q.2 1).length) :=
      plen ((hst.prodMk (pconst 1)).comp computableInPolyTime_framedGetD)
    have hcond : ComputableInPolyTime enc encodeBool (fun q : (ℕ × ℕ) × List Bool ↦
        decide (2 * (framedGetD q.2 1).length ≤ q.1.1)) :=
      ple (pmul (pconst 2) hp) hn
    have hthen : ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun q : (ℕ × ℕ) × List Bool ↦
          encodeFramedBoolLists
            [List.replicate ((framedGetD q.2 0).length + 1) true,
             List.replicate (2 * (framedGetD q.2 1).length) true]) :=
      computableInPolyTime_framed2
        (prepl (padd hk (pconst 1)) (pconst true))
        (prepl (pmul (pconst 2) hp) (pconst true))
    exact (hcond.ite hthen hst).of_eq fun _ ↦ rfl
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (pconst (encodeFramedBoolLists [[], [true]])) hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 6) fun n j hj ↦ by
      rcases natLog2Step_inv n j hj with ⟨k, p, hst, _, hpn, hkn, _⟩
      rw [hst, length_encodeFramedBoolLists]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_replicate,
        List.length_cons, List.length_nil, length_unaryUnit, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact (plen ((hiter.prodMk (pconst 0)).comp computableInPolyTime_framedGetD)).of_eq
    natLog2_eq_iterUnary

private lemma computableInPolyTime_logBound (c : ℕ) :
    ComputableInPolyTime encodePartialRatMatrix unaryUnit
      (fun M ↦
        if numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols) then
          2 ^ numUnspecified M.mat
        else 0) := by
  have hx : ComputableInPolyTime encodePartialRatMatrix unaryUnit (fun M ↦ numUnspecified M.mat) :=
    computableInPolyTime_numUnspecifiedPRM.of_eq numUnspecifiedPRM_eq
  have hmax : ComputableInPolyTime encodePartialRatMatrix unaryUnit
      (fun M ↦ max M.numRows M.numCols) :=
    pmax computableInPolyTime_numRows_prm computableInPolyTime_numCols_prm
  have hok : ComputableInPolyTime encodePartialRatMatrix encodeBool
      (fun M ↦ decide (numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols))) :=
    ple hx (pmul (pconst c) (hmax.comp computableInPolyTime_natLog2))
  let init : PartialRatMatrixInstance → List Bool := fun M ↦
    if decide (numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols)) then [true] else []
  have hinit : ComputableInPolyTime encodePartialRatMatrix (id : List Bool → List Bool) init :=
    hok.ite (pconst [true]) (pconst [])
  let step : (PartialRatMatrixInstance × ℕ) × List Bool → List Bool := fun q ↦ q.2 ++ q.2
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encodePartialRatMatrix unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (psnd.prodMk psnd).comp computableInPolyTime_list_append
  have hinv : ∀ M j, j ≤ numUnspecified M.mat →
      (iterUnary step init M j).length =
        if numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols) then 2 ^ j else 0 := by
    intro M j hj
    induction j with
    | zero =>
      simp only [iterUnary_zero, init, pow_zero]
      by_cases h : numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols) <;> simp [h]
    | succ j ih =>
      rw [iterUnary_succ]
      change (iterUnary step init M j ++ iterUnary step init M j).length = _
      rw [List.length_append, ih (Nat.le_of_succ_le hj)]
      by_cases h : numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols)
      · simp [h, pow_succ']
        omega
      · simp [h]
  have hiter := hx.iterate_unary hinit hstep (Polynomial.X ^ c + Polynomial.C 1) fun M j hj ↦ by
    rw [hinv M j hj]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    by_cases h : numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols)
    · simp only [h, ↓reduceIte]
      by_cases hmax0 : max M.numRows M.numCols = 0
      · have h0 : M.numRows = 0 ∧ M.numCols = 0 := by omega
        have hx0 : numUnspecified M.mat = 0 := by
          rw [numUnspecified_eq_zero_iff]; intro i; exact Fin.elim0 (h0.1 ▸ i)
        have hj0 : j = 0 := by omega
        subst hj0; simp
      · have h1 : 1 ≤ max M.numRows M.numCols := Nat.one_le_iff_ne_zero.mpr hmax0
        have hpoly : 2 ^ j ≤ 2 ^ numUnspecified M.mat := Nat.pow_le_pow_right (by decide) hj
        have hpoly' := two_pow_le_pow_of_le_mul_log h1 h
        have hlen : max M.numRows M.numCols ≤ (encodePartialRatMatrix M).length := by
          have := numRows_add_numCols_le_length_encodePartialRatMatrix M; omega
        exact le_trans (le_trans hpoly hpoly')
          (le_trans (Nat.pow_le_pow_left hlen c) (Nat.le_add_right _ 1))
    · simp [h]
  exact (plen hiter).of_eq fun M ↦ hinv M (numUnspecified M.mat) le_rfl

private def leafInit (p : PartialRatMatrixInstance × ℕ) : List Bool :=
  encodeFramedBoolLists [List.replicate (p.1.numRows + p.1.numCols) true, List.replicate p.2 true]

private def leafStep (M : PartialRatMatrixInstance) (idx : ℕ) (st : List Bool) : List Bool :=
  let mask := framedGetD st 0
  let q := (framedGetD st 1).length
  if isUnspecFlat M idx then
    let i := idx / M.numCols
    let j := idx % M.numCols
    let newMask :=
      if mask.getD i false && mask.getD (M.numRows + j) false then
        if decide (q % 2 = 0) then mask.set i false else mask.set (M.numRows + j) false
      else mask
    encodeFramedBoolLists [newMask, List.replicate (q / 2) true]
  else st

private def leafMask (M : PartialRatMatrixInstance) (b : ℕ) : List Bool :=
  framedGetD (iterUnary (fun q ↦ leafStep q.1.1.1 q.1.2 q.2) leafInit (M, b)
    (M.numRows * M.numCols)) 0

private lemma computableInPolyTime_leafMask :
    ComputableInPolyTime (encodeProdList encodePartialRatMatrix unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ leafMask p.1 p.2) := by
  have hbound : ComputableInPolyTime (encodeProdList encodePartialRatMatrix unaryUnit) unaryUnit
      (fun p ↦ p.1.numRows * p.1.numCols) :=
    pmul (pfst.comp computableInPolyTime_numRows_prm)
      (pfst.comp computableInPolyTime_numCols_prm)
  have hinit : ComputableInPolyTime (encodeProdList encodePartialRatMatrix unaryUnit)
      (id : List Bool → List Bool) leafInit :=
    computableInPolyTime_framed2
      (prepl (padd (pfst.comp computableInPolyTime_numRows_prm)
        (pfst.comp computableInPolyTime_numCols_prm)) (pconst true))
      (prepl psnd (pconst true))
  let encQ := encodeProdList
    (encodeProdList (encodeProdList encodePartialRatMatrix unaryUnit) unaryUnit)
    (id : List Bool → List Bool)
  have hstep : ComputableInPolyTime encQ (id : List Bool → List Bool)
      (fun q ↦ leafStep q.1.1.1 q.1.2 q.2) := by
    have hM : ComputableInPolyTime encQ encodePartialRatMatrix
        (fun q : ((PartialRatMatrixInstance × ℕ) × ℕ) × List Bool ↦ q.1.1.1) :=
      pfst.comp (pfst.comp pfst)
    have hidx : ComputableInPolyTime encQ unaryUnit
        (fun q : ((PartialRatMatrixInstance × ℕ) × ℕ) × List Bool ↦ q.1.2) :=
      pfst.comp psnd
    have hst : ComputableInPolyTime encQ (id : List Bool → List Bool)
        (fun q : ((PartialRatMatrixInstance × ℕ) × ℕ) × List Bool ↦ q.2) := psnd
    have hmask := (hst.prodMk (pconst 0)).comp computableInPolyTime_framedGetD
    have hq := plen ((hst.prodMk (pconst 1)).comp computableInPolyTime_framedGetD)
    have hm := hM.comp computableInPolyTime_numRows_prm
    have hn := hM.comp computableInPolyTime_numCols_prm
    have hi := pdiv hidx hn
    have hj := pmod hidx hn
    have hisUnspec : ComputableInPolyTime encQ encodeBool
        (fun q : ((PartialRatMatrixInstance × ℕ) × ℕ) × List Bool ↦
          isUnspecFlat q.1.1.1 q.1.2) := by
      have his := (hM.prodMk (hi.prodMk hj)).comp computableInPolyTime_isSome_prm
      refine (((ple hm hi).not.and (ple hn hj).not).and his.not).of_eq fun q ↦ ?_
      dsimp only [isUnspecFlat]
      split_ifs with h1
      · simp [h1]
      · simp [h1]; omega
    have hboth : ComputableInPolyTime encQ encodeBool
        (fun q : ((PartialRatMatrixInstance × ℕ) × ℕ) × List Bool ↦
          (framedGetD q.2 0).getD (q.1.2 / q.1.1.1.numCols) false &&
            (framedGetD q.2 0).getD (q.1.1.1.numRows + q.1.2 % q.1.1.1.numCols) false) :=
      (pgetD hmask hi).and (pgetD hmask (padd hm hj))
    have hnewMask := hboth.ite
      ((peq (pmod hq (pconst 2)) (pconst 0)).ite
        (pset hmask hi (pconst false))
        (pset hmask (padd hm hj) (pconst false)))
      hmask
    have hthen := computableInPolyTime_framed2 hnewMask (prepl (pdiv hq (pconst 2)) (pconst true))
    exact (hisUnspec.ite hthen hst).of_eq fun _ ↦ rfl
  have hinv : ∀ (p : PartialRatMatrixInstance × ℕ) (s : ℕ),
      ∃ mask q,
        iterUnary (fun r ↦ leafStep r.1.1.1 r.1.2 r.2) leafInit p s =
          encodeFramedBoolLists [mask, List.replicate q true] ∧
        mask.length = p.1.numRows + p.1.numCols ∧ q ≤ p.2 := by
    intro p s
    induction s with
    | zero =>
      rw [iterUnary_zero]
      exact ⟨List.replicate (p.1.numRows + p.1.numCols) true, p.2, rfl, by simp, le_rfl⟩
    | succ s ih =>
      rcases ih with ⟨mask, q, hst, hlen, hqp⟩
      rw [iterUnary_succ, hst]
      dsimp only [leafStep]
      rw [framedGetD_encodeFramedBoolLists_eq, framedGetD_encodeFramedBoolLists_eq]
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_replicate]
      by_cases hu : isUnspecFlat p.1 s = true
      · refine ⟨if mask.getD (s / p.1.numCols) false &&
            mask.getD (p.1.numRows + s % p.1.numCols) false then
            if decide (q % 2 = 0) then mask.set (s / p.1.numCols) false
            else mask.set (p.1.numRows + s % p.1.numCols) false else mask,
          q / 2, by simp only [hu, ↓reduceIte], ?_, le_trans (Nat.div_le_self q 2) hqp⟩
        split_ifs <;> simp [hlen]
      · refine ⟨mask, q, by simp [hu], hlen, hqp⟩
  have hiter := hbound.iterate_unary hinit hstep (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
    fun p s _ ↦ by
      rcases hinv p s with ⟨mask, q, hst, hlen, hqp⟩
      rw [hst, length_encodeFramedBoolLists]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_replicate,
        List.length_cons, List.length_nil, length_encodeProdList, length_unaryUnit,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hmn := numRows_add_numCols_le_length_encodePartialRatMatrix p.1
      omega
  exact ((hiter.prodMk (pconst 0)).comp computableInPolyTime_framedGetD).of_eq fun _ ↦ rfl

private def leafEvalStep (M : PartialRatMatrixInstance) (idx : ℕ) (st : List Bool × ℕ) :
    List Bool × ℕ :=
  if isUnspecFlat M idx then
    let i := idx / M.numCols
    let j := idx % M.numCols
    let newMask :=
      if st.1.getD i false && st.1.getD (M.numRows + j) false then
        if decide (st.2 % 2 = 0) then st.1.set i false
        else st.1.set (M.numRows + j) false
      else st.1
    (newMask, st.2 / 2)
  else st

private def leafEvalState (M : PartialRatMatrixInstance) (b s : ℕ) :
    List Bool × ℕ :=
  Nat.rec (List.replicate (M.numRows + M.numCols) true, b) (leafEvalStep M) s

@[simp]
private lemma leafEvalState_zero (M : PartialRatMatrixInstance) (b : ℕ) :
    leafEvalState M b 0 = (List.replicate (M.numRows + M.numCols) true, b) := rfl

@[simp]
private lemma leafEvalState_succ (M : PartialRatMatrixInstance) (b s : ℕ) :
    leafEvalState M b (s + 1) = leafEvalStep M s (leafEvalState M b s) := rfl

private lemma iterUnary_leafStep_eq (M : PartialRatMatrixInstance) (b s : ℕ) :
    iterUnary (fun q ↦ leafStep q.1.1.1 q.1.2 q.2) leafInit (M, b) s =
      encodeFramedBoolLists
        [(leafEvalState M b s).1, List.replicate (leafEvalState M b s).2 true] := by
  induction s with
  | zero => rw [iterUnary_zero]; rfl
  | succ s ih =>
    rw [iterUnary_succ, ih, leafEvalState_succ]
    dsimp only [leafStep, leafEvalStep]
    rw [framedGetD_encodeFramedBoolLists_eq, framedGetD_encodeFramedBoolLists_eq]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_replicate]
    by_cases hu : isUnspecFlat M s = true <;> simp [hu]

private lemma leafEvalState_length (M : PartialRatMatrixInstance) (b s : ℕ) :
    (leafEvalState M b s).1.length = M.numRows + M.numCols := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [leafEvalState_succ]
    dsimp only [leafEvalStep]
    split_ifs <;> simp [ih]

private lemma getD_set_eq_false {l : List Bool} {m k : ℕ} (hk : l.getD k false = false) :
    (l.set m false).getD k false = false := by
  by_cases hkm : k = m
  · subst hkm
    by_cases hlt : k < l.length
    · simp [List.getD_eq_getElem?_getD, hlt]
    · have hlen : (l.set k false).length ≤ k := by simp; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hkm),
      ← List.getD_eq_getElem?_getD]
    exact hk

private lemma getD_set_eq_true {l : List Bool} {m k : ℕ} (hkm : k ≠ m)
    (hk : l.getD k false = true) : (l.set m false).getD k false = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hkm.symm, ← List.getD_eq_getElem?_getD]
  exact hk

private lemma leafEvalState_mono_false (M : PartialRatMatrixInstance) (b s k : ℕ)
    (hfalse : (leafEvalState M b s).1.getD k false = false) :
    (leafEvalState M b (s + 1)).1.getD k false = false := by
  rw [leafEvalState_succ]; dsimp only [leafEvalStep]
  split_ifs <;> first | exact getD_set_eq_false hfalse | exact hfalse

private lemma leafEvalState_mono_false_le (M : PartialRatMatrixInstance) (b : ℕ) {s t k : ℕ}
    (hst : s ≤ t) (hfalse : (leafEvalState M b s).1.getD k false = false) :
    (leafEvalState M b t).1.getD k false = false := by
  induction hst with
  | refl => exact hfalse
  | step _ ih => exact leafEvalState_mono_false M b _ k ih

private lemma leafMask_allSpec (M : PartialRatMatrixInstance) (b : ℕ)
    (i : Fin M.numRows) (j : Fin M.numCols)
    (hi : (leafMask M b).getD i.1 false = true)
    (hj : (leafMask M b).getD (M.numRows + j.1) false = true) :
    (M.mat i j).isSome = true := by
  by_contra hnone
  have hmask : leafMask M b = (leafEvalState M b (M.numRows * M.numCols)).1 := by
    unfold leafMask
    rw [iterUnary_leafStep_eq, framedGetD_encodeFramedBoolLists_eq]
    rfl
  rw [hmask] at hi hj
  let u := i.1 * M.numCols + j.1
  have hu : u < M.numRows * M.numCols := by
    have h1 : i.1 * M.numCols + j.1 < (i.1 + 1) * M.numCols := by
      rw [Nat.add_one_mul]; exact Nat.add_lt_add_left j.2 _
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right M.numCols i.2)
  have hdiv : u / M.numCols = i.1 := by
    dsimp [u]; rw [Nat.mul_comm, Nat.mul_add_div j.pos, Nat.div_eq_of_lt j.2, Nat.add_zero]
  have hmod : u % M.numCols = j.1 := by
    dsimp [u]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have his : isUnspecFlat M u = true := by
    unfold isUnspecFlat
    split_ifs with hb
    · have hfin : (⟨u / M.numCols, hb.1⟩ : Fin M.numRows) = i := Fin.ext hdiv
      have hfin' : (⟨u % M.numCols, hb.2⟩ : Fin M.numCols) = j := Fin.ext hmod
      rw [hfin, hfin']
      simp [hnone]
    · exact absurd ⟨hdiv ▸ i.2, hmod ▸ j.2⟩ hb
  have hstep_false : (leafEvalState M b (u + 1)).1.getD i.1 false = false ∨
      (leafEvalState M b (u + 1)).1.getD (M.numRows + j.1) false = false := by
    rw [leafEvalState_succ]
    dsimp only [leafEvalStep]
    simp only [his, ↓reduceIte, hdiv, hmod]
    by_cases hboth : ((leafEvalState M b u).1.getD i.1 false &&
        (leafEvalState M b u).1.getD (M.numRows + j.1) false) = true
    · simp only [hboth, ↓reduceIte]
      by_cases hmod2 : (leafEvalState M b u).2 % 2 = 0
      · left
        have hlt : i.1 < (leafEvalState M b u).1.length := by
          rw [leafEvalState_length]; exact Nat.lt_add_right M.numCols i.2
        simp [hmod2, List.getD_eq_getElem?_getD, hlt]
      · right
        have hlt : M.numRows + j.1 < (leafEvalState M b u).1.length := by
          rw [leafEvalState_length]; exact Nat.add_lt_add_left j.2 M.numRows
        simp [hmod2, List.getD_eq_getElem?_getD, hlt]
    · simp only [hboth]
      simp only [Bool.and_eq_true, not_and] at hboth
      by_cases hi0 : (leafEvalState M b u).1.getD i.1 false = true
      · right; exact Bool.eq_false_iff.mpr (hboth hi0)
      · left; exact Bool.eq_false_iff.mpr hi0
  rcases hstep_false with h1 | h2
  · have := leafEvalState_mono_false_le M b (Nat.succ_le_of_lt hu) h1
    rw [hi] at this; contradiction
  · have := leafEvalState_mono_false_le M b (Nat.succ_le_of_lt hu) h2
    rw [hj] at this; contradiction

private def bitsFrom (M : PartialRatMatrixInstance) (Rset : Finset (Fin M.numRows)) (s : ℕ) :
    List Bool :=
  ((List.range (M.numRows * M.numCols)).drop s).filterMap fun u ↦
    if h : u / M.numCols < M.numRows ∧ u % M.numCols < M.numCols then
      if (M.mat ⟨u / M.numCols, h.1⟩ ⟨u % M.numCols, h.2⟩).isSome then none
      else some (decide (⟨u / M.numCols, h.1⟩ ∈ Rset))
    else none

private lemma length_bitsFrom_zero (M : PartialRatMatrixInstance) (Rset : Finset (Fin M.numRows)) :
    (bitsFrom M Rset 0).length = numUnspecified M.mat := by
  rw [← numUnspecifiedPRM_eq]
  unfold bitsFrom numUnspecifiedPRM
  simp only [List.drop_zero]
  induction List.range (M.numRows * M.numCols) with
  | nil => simp
  | cons u us ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases hb : u / M.numCols < M.numRows ∧ u % M.numCols < M.numCols
    · by_cases hs : (M.mat ⟨u / M.numCols, hb.1⟩ ⟨u % M.numCols, hb.2⟩).isSome
      · simp [isUnspecFlat, hb, hs, ih]
      · simp [isUnspecFlat, hb, hs, ih]
    · simp [isUnspecFlat, hb, ih]

private lemma bitsFrom_drop_succ (M : PartialRatMatrixInstance) (Rset : Finset (Fin M.numRows))
    {s : ℕ} (hs : s < M.numRows * M.numCols) :
    bitsFrom M Rset s =
      if h : s / M.numCols < M.numRows ∧ s % M.numCols < M.numCols then
        if (M.mat ⟨s / M.numCols, h.1⟩ ⟨s % M.numCols, h.2⟩).isSome then
          bitsFrom M Rset (s + 1)
        else decide (⟨s / M.numCols, h.1⟩ ∈ Rset) :: bitsFrom M Rset (s + 1)
      else bitsFrom M Rset (s + 1) := by
  unfold bitsFrom
  have hdrop : (List.range (M.numRows * M.numCols)).drop s =
      s :: (List.range (M.numRows * M.numCols)).drop (s + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hs])]
    simp
  rw [hdrop, List.filterMap_cons]
  split_ifs <;> rfl

private lemma exists_leafMask_contains (M : PartialRatMatrixInstance)
    (Rset : Finset (Fin M.numRows)) (Cset : Finset (Fin M.numCols))
    (hspec : ∀ i ∈ Rset, ∀ j ∈ Cset, (M.mat i j).isSome = true) :
    ∃ b < 2 ^ numUnspecified M.mat,
      (∀ i ∈ Rset, (leafMask M b).getD i.1 false = true) ∧
      (∀ j ∈ Cset, (leafMask M b).getD (M.numRows + j.1) false = true) := by
  let b := evalBits (bitsFrom M Rset 0)
  have hblt : b < 2 ^ numUnspecified M.mat := by
    rw [← length_bitsFrom_zero M Rset]
    exact evalBits_lt_two_pow _
  refine ⟨b, hblt, ?_⟩
  have hinv : ∀ s ≤ M.numRows * M.numCols,
      (leafEvalState M b s).2 = evalBits (bitsFrom M Rset s) ∧
      (∀ i ∈ Rset, (leafEvalState M b s).1.getD i.1 false = true) ∧
      (∀ j ∈ Cset, (leafEvalState M b s).1.getD (M.numRows + j.1) false = true) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨rfl, ?_, ?_⟩
      · intro i _
        simp [List.getD_eq_getElem?_getD, Nat.lt_add_right M.numCols i.2]
      · intro j _
        simp [List.getD_eq_getElem?_getD, Nat.add_lt_add_left j.2 M.numRows]
    | succ s ih =>
      rcases ih (Nat.le_of_lt hs) with ⟨hq, hR, hC⟩
      have hn : 0 < M.numCols := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hs)
      have hb : s / M.numCols < M.numRows ∧ s % M.numCols < M.numCols :=
        ⟨Nat.div_lt_of_lt_mul (Nat.mul_comm M.numRows M.numCols ▸ hs), Nat.mod_lt s hn⟩
      let i₀ : Fin M.numRows := ⟨s / M.numCols, hb.1⟩
      let j₀ : Fin M.numCols := ⟨s % M.numCols, hb.2⟩
      rw [leafEvalState_succ]
      dsimp only [leafEvalStep]
      by_cases hu : isUnspecFlat M s = true
      · have hnot : (M.mat i₀ j₀).isSome = false := by
          simpa [isUnspecFlat, hb, i₀, j₀] using hu
        have hbits : bitsFrom M Rset s = decide (i₀ ∈ Rset) :: bitsFrom M Rset (s + 1) := by
          rw [bitsFrom_drop_succ M Rset hs]
          simp only [hb]
          have hnot' : (M.mat ⟨s / M.numCols, hb.1⟩ ⟨s % M.numCols, hb.2⟩).isSome = false := hnot
          simp [hnot', i₀]
        have hqeq : (leafEvalState M b s).2 =
            (if decide (i₀ ∈ Rset) then 1 else 0) + 2 * evalBits (bitsFrom M Rset (s + 1)) := by
          rw [hq, hbits, evalBits_cons]
        have hdiv2 : (leafEvalState M b s).2 / 2 = evalBits (bitsFrom M Rset (s + 1)) := by
          rw [hqeq]
          by_cases hiR : i₀ ∈ Rset
          · simp [hiR]; omega
          · simp [hiR]
        simp only [hu, ↓reduceIte]
        refine ⟨hdiv2, ?_, ?_⟩
        · intro i hi
          by_cases hboth : ((leafEvalState M b s).1.getD (s / M.numCols) false &&
              (leafEvalState M b s).1.getD (M.numRows + s % M.numCols) false) = true
          · simp only [hboth, ↓reduceIte]
            by_cases hmod : (leafEvalState M b s).2 % 2 = 0
            · have hi₀_not : i₀ ∉ Rset := by
                intro hiR; rw [hqeq] at hmod; simp [hiR] at hmod
              have hne : i.1 ≠ s / M.numCols := fun heq ↦
                hi₀_not (by convert hi using 1; exact Fin.ext heq.symm)
              simp only [hmod, decide_true, ↓reduceIte]
              exact getD_set_eq_true hne (hR i hi)
            · have hne : i.1 ≠ M.numRows + s % M.numCols := by have := i.2; omega
              simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact getD_set_eq_true hne (hR i hi)
          · simp only [hboth]; exact hR i hi
        · intro j hj
          by_cases hboth : ((leafEvalState M b s).1.getD (s / M.numCols) false &&
              (leafEvalState M b s).1.getD (M.numRows + s % M.numCols) false) = true
          · simp only [hboth, ↓reduceIte]
            by_cases hmod : (leafEvalState M b s).2 % 2 = 0
            · have hne : M.numRows + j.1 ≠ s / M.numCols := by have := hb.1; omega
              simp only [hmod, decide_true, ↓reduceIte]
              exact getD_set_eq_true hne (hC j hj)
            · have hiR : i₀ ∈ Rset := by
                by_contra hnotR; rw [hqeq] at hmod; simp [hnotR] at hmod
              have hj₀_not : j₀ ∉ Cset := fun hjC ↦ by
                have := hspec i₀ hiR j₀ hjC; rw [this] at hnot; contradiction
              have hne : M.numRows + j.1 ≠ M.numRows + s % M.numCols := fun heq ↦
                hj₀_not (by convert hj using 1; exact Fin.ext (Nat.add_left_cancel heq).symm)
              simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact getD_set_eq_true hne (hC j hj)
          · simp only [hboth]; exact hC j hj
      · have hsome : (M.mat i₀ j₀).isSome = true := by
          by_contra hnot
          have hfalse : (M.mat i₀ j₀).isSome = false := Bool.eq_false_iff.mpr hnot
          exact hu (by simp [isUnspecFlat, hb, i₀, j₀, hfalse])
        have hq' : (leafEvalState M b s).2 = evalBits (bitsFrom M Rset (s + 1)) := by
          rw [hq, bitsFrom_drop_succ M Rset hs]
          simp only [hb]
          have hsome' : (M.mat ⟨s / M.numCols, hb.1⟩ ⟨s % M.numCols, hb.2⟩).isSome = true := hsome
          simp [hsome']
        simp only [hu]
        exact ⟨hq', hR, hC⟩
  have hmask : leafMask M b = (leafEvalState M b (M.numRows * M.numCols)).1 := by
    unfold leafMask
    rw [iterUnary_leafStep_eq, framedGetD_encodeFramedBoolLists_eq]
    rfl
  rw [hmask]
  exact (hinv (M.numRows * M.numCols) le_rfl).2

private def extractMaskedPartialMatrix (M : PartialRatMatrixInstance) (mask : List Bool) :
    PartialRatMatrixInstance where
  numRows := maskRowCount M mask
  numCols := maskColCount M mask
  mat := Matrix.of fun a b ↦
    let r := maskRowIdx M mask a.1
    let c := maskColIdx M mask b.1
    if h : r < M.numRows ∧ c < M.numCols then M.mat ⟨r, h.1⟩ ⟨c, h.2⟩ else none

private lemma computableInPolyTime_extractMaskedPartialMatrix :
    ComputableInPolyTime
      (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
      encodePartialRatMatrix (fun p ↦ extractMaskedPartialMatrix p.1 p.2) := by
  have hcR := computableInPolyTime_maskCounts.1
  have hcC := computableInPolyTime_maskCounts.2
  have hrIdx := computableInPolyTime_maskIndices.1
  have hcIdx := computableInPolyTime_maskIndices.2
  have hcRcC := pmul hcR hcC
  have hrow : ComputableInPolyTime
      (encodeProdList (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
        unaryUnit) unaryUnit
      (fun q ↦ maskRowIdx q.1.1 q.1.2 (q.2 / maskColCount q.1.1 q.1.2)) :=
    (pfst.prodMk (pdiv psnd (pfst.comp hcC))).comp hrIdx
  have hcol : ComputableInPolyTime
      (encodeProdList (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
        unaryUnit) unaryUnit
      (fun q ↦ maskColIdx q.1.1 q.1.2 (q.2 % maskColCount q.1.1 q.1.2)) :=
    (pfst.prodMk (pmod psnd (pfst.comp hcC))).comp hcIdx
  have hisSome : ComputableInPolyTime
      (encodeProdList (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
        unaryUnit) encodeBool
      (fun q ↦
        let M := q.1.1; let mask := q.1.2; let idx := q.2
        let r := maskRowIdx M mask (idx / maskColCount M mask)
        let c := maskColIdx M mask (idx % maskColCount M mask)
        if h : r < M.numRows ∧ c < M.numCols then (M.mat ⟨r, h.1⟩ ⟨c, h.2⟩).isSome else false) :=
    ((pfst.comp pfst).prodMk (hrow.prodMk hcol)).comp computableInPolyTime_isSome_prm
  have hentryBits : ComputableInPolyTime
      (encodeProdList (encodeProdList encodePartialRatMatrix (id : List Bool → List Bool))
        unaryUnit) (id : List Bool → List Bool)
      (fun q ↦
        let M := q.1.1; let mask := q.1.2; let idx := q.2
        let r := maskRowIdx M mask (idx / maskColCount M mask)
        let c := maskColIdx M mask (idx % maskColCount M mask)
        encodeBinaryRat
          (if h : r < M.numRows ∧ c < M.numCols then (M.mat ⟨r, h.1⟩ ⟨c, h.2⟩).getD 0 else 0)) :=
    ((pfst.comp pfst).prodMk (hrow.prodMk hcol)).comp computableInPolyTime_entryBits_prm
  have hf0 := prepl hcR (pconst true)
  have hf1 := prepl hcC (pconst true)
  have hf2 := hcRcC.build_bool_list hisSome
  have hf3 := hcRcC.build_flatMap_bool hentryBits
  refine of_raw ((computableInPolyTime_framed4 hf0 hf1 hf2 hf3).of_eq fun p ↦ ?_)
  rw [encodePartialRatMatrix_eq]
  congr 1; congr 1
  dsimp only [extractMaskedPartialMatrix]
  have hslot2 :
      ((List.range (maskRowCount p.1 p.2 * maskColCount p.1 p.2)).map fun idx ↦
        if h : maskRowIdx p.1 p.2 (idx / maskColCount p.1 p.2) < p.1.numRows ∧
            maskColIdx p.1 p.2 (idx % maskColCount p.1 p.2) < p.1.numCols then
          (p.1.mat ⟨maskRowIdx p.1 p.2 (idx / maskColCount p.1 p.2), h.1⟩
            ⟨maskColIdx p.1 p.2 (idx % maskColCount p.1 p.2), h.2⟩).isSome
        else false) =
      ((List.finRange (maskRowCount p.1 p.2)).flatMap fun a ↦
        (List.finRange (maskColCount p.1 p.2)).map fun b ↦
          (if h : maskRowIdx p.1 p.2 a.1 < p.1.numRows ∧
              maskColIdx p.1 p.2 b.1 < p.1.numCols then
            p.1.mat ⟨maskRowIdx p.1 p.2 a.1, h.1⟩ ⟨maskColIdx p.1 p.2 b.1, h.2⟩
          else none).isSome) := by
    rw [listRange_map_eq_flatMap_finRange (maskRowCount p.1 p.2) (maskColCount p.1 p.2)
      (fun r c ↦ if h : maskRowIdx p.1 p.2 r < p.1.numRows ∧
          maskColIdx p.1 p.2 c < p.1.numCols then
        (p.1.mat ⟨maskRowIdx p.1 p.2 r, h.1⟩ ⟨maskColIdx p.1 p.2 c, h.2⟩).isSome else false)]
    congr 1; funext a; congr 1; funext b; split_ifs <;> rfl
  have hslot3 :
      ((List.range (maskRowCount p.1 p.2 * maskColCount p.1 p.2)).flatMap fun idx ↦
        encodeBinaryRat
          (if h : maskRowIdx p.1 p.2 (idx / maskColCount p.1 p.2) < p.1.numRows ∧
              maskColIdx p.1 p.2 (idx % maskColCount p.1 p.2) < p.1.numCols then
            (p.1.mat ⟨maskRowIdx p.1 p.2 (idx / maskColCount p.1 p.2), h.1⟩
              ⟨maskColIdx p.1 p.2 (idx % maskColCount p.1 p.2), h.2⟩).getD 0
          else 0)) =
      encodeBinaryRatList
        ((List.finRange (maskRowCount p.1 p.2)).flatMap fun a ↦
          (List.finRange (maskColCount p.1 p.2)).map fun b ↦
            (if h : maskRowIdx p.1 p.2 a.1 < p.1.numRows ∧
                maskColIdx p.1 p.2 b.1 < p.1.numCols then
              p.1.mat ⟨maskRowIdx p.1 p.2 a.1, h.1⟩ ⟨maskColIdx p.1 p.2 b.1, h.2⟩
            else none).getD 0) := by
    rw [encodeBinaryRatList_eq_flatMap, ← List.flatMap_map]
    congr 1
    rw [listRange_map_eq_flatMap_finRange (maskRowCount p.1 p.2) (maskColCount p.1 p.2)
      (fun r c ↦ if h : maskRowIdx p.1 p.2 r < p.1.numRows ∧
          maskColIdx p.1 p.2 c < p.1.numCols then
        (p.1.mat ⟨maskRowIdx p.1 p.2 r, h.1⟩ ⟨maskColIdx p.1 p.2 c, h.2⟩).getD 0 else 0)]
    congr 1; funext a; congr 1; funext b; split_ifs <;> rfl
  simp only [hslot2, hslot3]
  rfl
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
      (f := fun a ↦ (List.finRange C).map fun b ↦ f a.1 b.1) (m := C) (fun _ ↦ by simp) a.1 b.1 b.2
    have hdiv : a.1 * C + b.1 = idx := by
      dsimp [a, b]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx C
    have h1' : (List.finRange R)[a.1]? = some a := by
      rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]; rfl
    have h2' : ((List.finRange C).map fun b ↦ f a.1 b.1)[b.1]? = some (f a.1 b.1) := by
      rw [List.getElem?_eq_getElem (by simp), List.getElem_map, List.getElem_finRange]; rfl
    rw [hdiv, h1', Option.bind_some, h2'] at hget
    simp only [List.getElem_map, List.getElem_range]
    exact Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans hget) |>.symm

private lemma extractMaskedPartialMatrix_leafMask_emb (M : PartialRatMatrixInstance) (b : ℕ) :
    let N := extractMaskedPartialMatrix M (leafMask M b)
    ∃ (r₀ : Fin N.numRows ↪o Fin M.numRows) (c₀ : Fin N.numCols ↪o Fin M.numCols),
      IsSpecifiedSubmatrix M.mat r₀ c₀ ∧
      (∀ i j, (N.mat i j).isSome = true) ∧
      (Matrix.of fun i j ↦ (N.mat i j).getD 0) = extractSpecifiedSubmatrix M.mat r₀ c₀ ∧
      (∀ i : Fin M.numRows, (leafMask M b).getD i.1 false = true → i ∈ Set.range r₀) ∧
      (∀ j : Fin M.numCols,
        (leafMask M b).getD (M.numRows + j.1) false = true → j ∈ Set.range c₀) := by
  let w := leafMask M b
  let S_R := Finset.univ.filter fun i : Fin M.numRows ↦ w.getD i.1 false = true
  let S_C := Finset.univ.filter fun j : Fin M.numCols ↦ w.getD (M.numRows + j.1) false = true
  have hR : S_R.card = maskRowCount M w := (maskRowCount_eq_card M w).symm
  have hC : S_C.card = maskColCount M w := (maskColCount_eq_card M w).symm
  let r₀ : Fin (maskRowCount M w) ↪o Fin M.numRows := S_R.orderEmbOfFin hR
  let c₀ : Fin (maskColCount M w) ↪o Fin M.numCols := S_C.orderEmbOfFin hC
  have hr_eq : ∀ a : Fin (maskRowCount M w), maskRowIdx M w a.1 = (r₀ a).1 := fun a ↦
    nthTrue_eq_orderEmbOfFin (fun i ↦ w.getD i false) hR a
  have hc_eq : ∀ a : Fin (maskColCount M w), maskColIdx M w a.1 = (c₀ a).1 := fun a ↦
    nthTrue_eq_orderEmbOfFin (fun j ↦ w.getD (M.numRows + j) false) hC a
  have hspec : IsSpecifiedSubmatrix M.mat r₀ c₀ := by
    intro a b'
    have ha := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S_R hR a)).2
    have hb := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S_C hC b')).2
    exact leafMask_allSpec M b (r₀ a) (c₀ b') ha hb
  have hbounds : ∀ (a : Fin (maskRowCount M w)) (b' : Fin (maskColCount M w)),
      maskRowIdx M w a.1 < M.numRows ∧ maskColIdx M w b'.1 < M.numCols := fun a b' ↦ by
    rw [hr_eq a, hc_eq b']; exact ⟨(r₀ a).2, (c₀ b').2⟩
  refine ⟨r₀, c₀, hspec, fun a b' ↦ ?_, ?_, ?_, ?_⟩
  · change (if h : maskRowIdx M w a.1 < M.numRows ∧ maskColIdx M w b'.1 < M.numCols then
      M.mat ⟨maskRowIdx M w a.1, h.1⟩ ⟨maskColIdx M w b'.1, h.2⟩ else none).isSome = true
    split_ifs with h
    · have ha' : (⟨maskRowIdx M w a.1, h.1⟩ : Fin M.numRows) = r₀ a := Fin.ext (hr_eq a)
      have hb' : (⟨maskColIdx M w b'.1, h.2⟩ : Fin M.numCols) = c₀ b' := Fin.ext (hc_eq b')
      rw [ha', hb']; exact hspec a b'
    · exact absurd (hbounds a b') h
  · ext a b'
    rw [extractSpecifiedSubmatrix_apply]
    change (if h : maskRowIdx M w a.1 < M.numRows ∧ maskColIdx M w b'.1 < M.numCols then
      M.mat ⟨maskRowIdx M w a.1, h.1⟩ ⟨maskColIdx M w b'.1, h.2⟩ else none).getD 0 =
      (M.mat (r₀ a) (c₀ b')).getD 0
    split_ifs with h
    · have ha' : (⟨maskRowIdx M w a.1, h.1⟩ : Fin M.numRows) = r₀ a := Fin.ext (hr_eq a)
      have hb' : (⟨maskColIdx M w b'.1, h.2⟩ : Fin M.numCols) = c₀ b' := Fin.ext (hc_eq b')
      rw [ha', hb']
    · exact absurd (hbounds a b') h
  · intro i hi
    change i ∈ Set.range (S_R.orderEmbOfFin hR)
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  · intro j hj
    change j ∈ Set.range (S_C.orderEmbOfFin hC)
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩

/-- Sublanguage of partial rational matrices with $x \le c \lfloor \log_2 \max(m, n) \rfloor$
unspecified entries that satisfy a hereditary matrix property `Q`. -/
def logPartialHereditaryLanguage
    (Q : ∀ ⦃m n : ℕ⦄, Matrix (Fin m) (Fin n) ℚ → Prop) (c : ℕ) :
    Set PartialRatMatrixInstance :=
  { M : PartialRatMatrixInstance |
    numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols) ∧
      IsPartialHereditaryProperty Q M.mat }

/-- Sublanguage of partial rational matrices with $x \le c \lfloor \log_2 \max(m, n) \rfloor$
unspecified entries that are partial totally positive (`IsPartialTP`). -/
def logPartialTPLanguage (c : ℕ) : Set PartialRatMatrixInstance :=
  { M : PartialRatMatrixInstance |
    numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols) ∧ IsPartialTP M.mat }

/-- Sublanguage of partial rational matrices with $x \le c \lfloor \log_2 \max(m, n) \rfloor$
unspecified entries that satisfy a square-submatrix partial property `IsPartialProperty P`. -/
def logPartialPropertyLanguage
    (P : ∀ ⦃k : ℕ⦄, Matrix (Fin k) (Fin k) ℚ → Prop) (c : ℕ) :
    Set PartialRatMatrixInstance :=
  { M : PartialRatMatrixInstance |
    numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols) ∧
      IsPartialProperty P M.mat }

@[simp, grind =]
theorem mem_logPartialHereditaryLanguage_iff
    (Q : ∀ ⦃m n : ℕ⦄, Matrix (Fin m) (Fin n) ℚ → Prop) (c : ℕ) (M : PartialRatMatrixInstance) :
    M ∈ logPartialHereditaryLanguage Q c ↔
      numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols) ∧
        IsPartialHereditaryProperty Q M.mat := by rfl

@[simp, grind =]
theorem mem_logPartialPropertyLanguage_iff
    (P : ∀ ⦃k : ℕ⦄, Matrix (Fin k) (Fin k) ℚ → Prop) (c : ℕ) (M : PartialRatMatrixInstance) :
    M ∈ logPartialPropertyLanguage P c ↔
      numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols) ∧
        IsPartialProperty P M.mat := by rfl

@[simp, grind =]
theorem mem_logPartialTPLanguage_iff (c : ℕ) (M : PartialRatMatrixInstance) :
    M ∈ logPartialTPLanguage c ↔
      numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols) ∧ IsPartialTP M.mat := by rfl

/-- **Section 4 General Hereditary Polynomial-Time Theorem** (`arXiv:2103.08742v2`, Section 4,
lines 126–128): For any hereditary matrix property `Q` decidable in polynomial time on conventional
matrices (`decQ`), checking `IsPartialHereditaryProperty Q` on partial matrices with at most
$c \lfloor \log_2 \max(m, n) \rfloor$ unspecified entries belongs to `InP`. -/
theorem logPartialHereditary_inP
    (Q : ∀ ⦃m n : ℕ⦄, Matrix (Fin m) (Fin n) ℚ → Prop)
    (hQ : IsHereditaryMatrixProperty Q)
    (decQ : PartialRatMatrixInstance → Bool)
    (hdecQ_poly : ComputableInPolyTime encodePartialRatMatrix encodeBool decQ)
    (hdecQ_spec : ∀ M : PartialRatMatrixInstance,
      (∀ i j, (M.mat i j).isSome = true) →
      (decQ M = true ↔ Q (Matrix.of fun i j ↦ (M.mat i j).getD 0)))
    (c : ℕ) :
    InP encodePartialRatMatrix (logPartialHereditaryLanguage Q c) := by
  let bound : PartialRatMatrixInstance → ℕ := fun M ↦
    if numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols) then
      2 ^ numUnspecified M.mat
    else 0
  let d : PartialRatMatrixInstance → Bool := fun M ↦
    decide (numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols)) &&
      (List.range (bound M)).all fun b ↦
        let N := extractMaskedPartialMatrix M (leafMask M b)
        !(decide (1 ≤ N.numRows) && decide (1 ≤ N.numCols)) || decQ N
  rw [inP_iff]
  refine ⟨d, fun M ↦ ?_, ?_⟩
  · simp only [mem_logPartialHereditaryLanguage_iff, isPartialHereditaryProperty_def, d,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
    constructor
    · rintro ⟨hlog, hM⟩
      refine ⟨hlog, fun b _ ↦ ?_⟩
      by_cases hR1 : 1 ≤ (extractMaskedPartialMatrix M (leafMask M b)).numRows
      · by_cases hC1 : 1 ≤ (extractMaskedPartialMatrix M (leafMask M b)).numCols
        · right
          rcases extractMaskedPartialMatrix_leafMask_emb M b with
            ⟨r₀, c₀, hspec, hNspec, hNeq, _, _⟩
          rw [hdecQ_spec _ hNspec, hNeq]
          exact hM hR1 hC1 r₀ c₀ hspec
        · left; right; exact Nat.lt_of_not_ge hC1
      · left; left; exact Nat.lt_of_not_ge hR1
    · intro ⟨hlog, hall⟩
      refine ⟨hlog, fun k k' hk hk' r c' hspec ↦ ?_⟩
      let Rset : Finset (Fin M.numRows) := Finset.univ.image r
      let Cset : Finset (Fin M.numCols) := Finset.univ.image c'
      have hRC : ∀ i ∈ Rset, ∀ j ∈ Cset, (M.mat i j).isSome = true := by
        intro i hi j hj
        rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hj with ⟨b', _, rfl⟩
        exact hspec a b'
      rcases exists_leafMask_contains M Rset Cset hRC with ⟨b, hb, hRb, hCb⟩
      have hbranch := hall b (by simpa [bound, hlog] using hb)
      rcases extractMaskedPartialMatrix_leafMask_emb M b with
        ⟨r₀, c₀, _, hNspec, hNeq, hRrange, hCrange⟩
      let w := leafMask M b
      let S_R := Finset.univ.filter fun i : Fin M.numRows ↦ w.getD i.1 false = true
      let S_C := Finset.univ.filter fun j : Fin M.numCols ↦ w.getD (M.numRows + j.1) false = true
      have hr_in : ∀ a : Fin k, r a ∈ S_R := fun a ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hRb (r a) (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩
      have hc_in : ∀ b' : Fin k', c' b' ∈ S_C := fun b' ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hCb (c' b') (Finset.mem_image_of_mem _ (Finset.mem_univ b'))⟩
      have hR1 : 1 ≤ (extractMaskedPartialMatrix M w).numRows := by
        have hpos : 0 < S_R.card := Finset.card_pos.mpr ⟨r ⟨0, hk⟩, hr_in ⟨0, hk⟩⟩
        change 1 ≤ maskRowCount M w
        unfold maskRowCount; rw [maskRowCount_eq_card]; exact hpos
      have hC1 : 1 ≤ (extractMaskedPartialMatrix M w).numCols := by
        have hpos : 0 < S_C.card := Finset.card_pos.mpr ⟨c' ⟨0, hk'⟩, hc_in ⟨0, hk'⟩⟩
        change 1 ≤ maskColCount M w
        unfold maskColCount; rw [maskColCount_eq_card]; exact hpos
      have hdec : decQ (extractMaskedPartialMatrix M w) = true := by
        rcases hbranch with (hbad | hbad) | hok
        · exact absurd hR1 (Nat.not_le_of_lt hbad)
        · exact absurd hC1 (Nat.not_le_of_lt hbad)
        · exact hok
      have hQN : Q (Matrix.of fun i j ↦
          ((extractMaskedPartialMatrix M w).mat i j).getD 0) :=
        (hdecQ_spec _ hNspec).mp hdec
      rw [hNeq] at hQN
      let r' : Fin k ↪o Fin (extractMaskedPartialMatrix M (leafMask M b)).numRows :=
        factorOrderEmb r₀ r fun a ↦
          hRrange (r a) (hRb (r a) (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      let c'' : Fin k' ↪o Fin (extractMaskedPartialMatrix M (leafMask M b)).numCols :=
        factorOrderEmb c₀ c' fun b' ↦
          hCrange (c' b') (hCb (c' b') (Finset.mem_image_of_mem _ (Finset.mem_univ b')))
      have hsub : extractSpecifiedSubmatrix M.mat r c' =
          (extractSpecifiedSubmatrix M.mat r₀ c₀).submatrix r' c'' := by
        ext a b'
        dsimp only [Matrix.submatrix_apply]
        rw [extractSpecifiedSubmatrix_apply, extractSpecifiedSubmatrix_apply]
        have hr1 : r₀ (r' a) = r a := factorOrderEmb_apply_eq r₀ r _ a
        have hc1 : c₀ (c'' b') = c' b' := factorOrderEmb_apply_eq c₀ c' _ b'
        exact congrArg (Option.getD · 0) (congrArg₂ (fun i j ↦ M.mat i j) hr1.symm hc1.symm)
      rw [hsub]
      rw [isHereditaryMatrixProperty_def] at hQ
      exact hQ _ r' c'' hQN
  · have hx : ComputableInPolyTime encodePartialRatMatrix unaryUnit
        (fun M ↦ numUnspecified M.mat) :=
      computableInPolyTime_numUnspecifiedPRM.of_eq numUnspecifiedPRM_eq
    have hmax : ComputableInPolyTime encodePartialRatMatrix unaryUnit
        (fun M ↦ max M.numRows M.numCols) :=
      pmax computableInPolyTime_numRows_prm computableInPolyTime_numCols_prm
    have hok : ComputableInPolyTime encodePartialRatMatrix encodeBool
        (fun M ↦ decide (numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols))) :=
      ple hx (pmul (pconst c) (hmax.comp computableInPolyTime_natLog2))
    have hbound : ComputableInPolyTime encodePartialRatMatrix unaryUnit bound :=
      computableInPolyTime_logBound c
    have hleaf : ComputableInPolyTime (encodeProdList encodePartialRatMatrix unaryUnit)
        encodePartialRatMatrix (fun p ↦ extractMaskedPartialMatrix p.1 (leafMask p.1 p.2)) :=
      (pfst.prodMk computableInPolyTime_leafMask).comp
        computableInPolyTime_extractMaskedPartialMatrix
    have hR : ComputableInPolyTime (encodeProdList encodePartialRatMatrix unaryUnit) encodeBool
        (fun p ↦ decide (1 ≤ (extractMaskedPartialMatrix p.1 (leafMask p.1 p.2)).numRows)) :=
      ple (pconst 1) (hleaf.comp computableInPolyTime_numRows_prm)
    have hC : ComputableInPolyTime (encodeProdList encodePartialRatMatrix unaryUnit) encodeBool
        (fun p ↦ decide (1 ≤ (extractMaskedPartialMatrix p.1 (leafMask p.1 p.2)).numCols)) :=
      ple (pconst 1) (hleaf.comp computableInPolyTime_numCols_prm)
    have hleafPred : ComputableInPolyTime (encodeProdList encodePartialRatMatrix unaryUnit)
        encodeBool (fun p ↦
          let N := extractMaskedPartialMatrix p.1 (leafMask p.1 p.2)
          !(decide (1 ≤ N.numRows) && decide (1 ≤ N.numCols)) || decQ N) :=
      ((hR.and hC).not.or (hleaf.comp hdecQ_poly)).of_eq fun _ ↦ rfl
    exact hok.and ((hbound.forall_lt hleafPred).of_eq fun _ ↦ rfl)

/-- **Section 4 Square-Submatrix Hereditary Polynomial-Time Theorem** (`arXiv:2103.08742v2`,
Section 4, lines 126–128): For any hereditary matrix property `Q` on rectangular rational
matrices decidable in polynomial time on conventional matrices (`decQ`), checking
`IsPartialProperty (fun ⦃k⦄ B ↦ Q B) M.mat` on partial matrices with at most
$c \lfloor \log_2 \max(m, n) \rfloor$ unspecified entries belongs to `InP`. -/
theorem logPartialProperty_inP
    (Q : ∀ ⦃m n : ℕ⦄, Matrix (Fin m) (Fin n) ℚ → Prop)
    (hQ : IsHereditaryMatrixProperty Q)
    (hRect : ∀ ⦃m n : ℕ⦄ (A : Matrix (Fin m) (Fin n) ℚ), 1 ≤ m → 1 ≤ n →
      (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), Q (A.submatrix r c)) → Q A)
    (decQ : PartialRatMatrixInstance → Bool)
    (hdecQ_poly : ComputableInPolyTime encodePartialRatMatrix encodeBool decQ)
    (hdecQ_spec : ∀ M : PartialRatMatrixInstance,
      (∀ i j, (M.mat i j).isSome = true) →
      (decQ M = true ↔ Q (Matrix.of fun i j ↦ (M.mat i j).getD 0)))
    (c : ℕ) :
    InP encodePartialRatMatrix (logPartialPropertyLanguage (fun ⦃_⦄ B ↦ Q B) c) := by
  have heq : logPartialPropertyLanguage (fun ⦃_⦄ B ↦ Q B) c =
      logPartialHereditaryLanguage Q c := by
    ext M
    simp only [mem_logPartialPropertyLanguage_iff, mem_logPartialHereditaryLanguage_iff,
      isPartialProperty_def, isPartialHereditaryProperty_def]
    constructor
    · rintro ⟨hlog, hP⟩
      refine ⟨hlog, fun k k' hk hk' r c' hspec ↦ hRect _ hk hk' fun s hs rs cs ↦ ?_⟩
      have hspec' : IsSpecifiedSubmatrix M.mat (rs.trans r) (cs.trans c') := fun a b ↦
        hspec (rs a) (cs b)
      have hsub : (extractSpecifiedSubmatrix M.mat r c').submatrix rs cs =
          extractSpecifiedSubmatrix M.mat (rs.trans r) (cs.trans c') := by
        ext a b; rfl
      rw [hsub]
      exact hP hs (rs.trans r) (cs.trans c') hspec'
    · rintro ⟨hlog, hH⟩
      exact ⟨hlog, fun k hk r c' hspec ↦ hH hk hk r c' hspec⟩
  rw [heq]
  exact logPartialHereditary_inP Q hQ decQ hdecQ_poly hdecQ_spec c

/-- **Section 4 Main Polynomial-Time Algorithm Theorem** (`arXiv:2103.08742v2`, lines 28 and
120–126): For any fixed $c : \mathbb{N}$, checking partial total positivity on partial rational
matrices with at most $c \lfloor \log_2 \max(m, n) \rfloor$ unspecified entries belongs to
`InP encodePartialRatMatrix`. -/
theorem logPartialTPLanguage_inP (c : ℕ) :
    InP encodePartialRatMatrix (logPartialTPLanguage c) := by
  have heq : logPartialTPLanguage c =
      logPartialHereditaryLanguage (fun ⦃_ _⦄ A ↦ IsTotallyPositive A) c := by
    ext M
    simp only [mem_logPartialTPLanguage_iff, mem_logPartialHereditaryLanguage_iff,
      isPartialTP_iff_isPartialHereditaryProperty]
  rw [heq]
  refine logPartialHereditary_inP (fun ⦃_ _⦄ A ↦ IsTotallyPositive A)
    isHereditaryMatrixProperty_isTotallyPositive allContigPosDecider
    computableInPolyTime_allContigPosDecider (fun M hspec ↦ ?_) c
  exact allContigPosDecider_iff_isTotallyPositive M hspec

/-- **Section 4 Promise-Decider Form** (`arXiv:2103.08742v2`, lines 28 and 120–126): For any fixed
$c : \mathbb{N}$, there exists a polynomial-time computable decider `d` that correctly decides
`IsPartialTP M.mat` for every partial rational matrix `M` satisfying
`numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols)`. -/
theorem exists_polyTime_decider_isPartialTP_of_le_mul_log (c : ℕ) :
    ∃ d : PartialRatMatrixInstance → Bool,
      ComputableInPolyTime encodePartialRatMatrix encodeBool d ∧
      ∀ M : PartialRatMatrixInstance,
        numUnspecified M.mat ≤ c * Nat.log 2 (max M.numRows M.numCols) →
        (d M = true ↔ IsPartialTP M.mat) := by
  rcases inP_iff.mp (logPartialTPLanguage_inP c) with ⟨d, hd_spec, hd_poly⟩
  refine ⟨d, hd_poly, fun M hlog ↦ ?_⟩
  simpa [mem_logPartialTPLanguage_iff, hlog] using (hd_spec M).symm

private def yesWitnessLogPartialTP : PartialRatMatrixInstance where
  numRows := 2
  numCols := 2
  mat := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => some 2 | 0, 1 => none
    | 1, 0 => some 1 | 1, 1 => some 1
    | _, _ => none

private def noWitnessLogPartialTP : PartialRatMatrixInstance where
  numRows := 2
  numCols := 2
  mat := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => some 1 | 0, 1 => none
    | 1, 0 => some 1 | 1, 1 => some 0
    | _, _ => none

/-- Non-vacuity witness for `logPartialTPLanguage c`: for every $c : \mathbb{N}$, there exist both
a positive instance in `logPartialTPLanguage c` and a negative instance outside it. -/
theorem exists_logPartialTPLanguage_witness (c : ℕ) :
    ∃ Myes Mno : PartialRatMatrixInstance,
      Myes ∈ logPartialTPLanguage c ∧ Mno ∉ logPartialTPLanguage c := by
  by_cases hc : c = 0
  · subst hc
    have hconv := (mem_conventionalTPLanguage_iff yesWitnessConventionalTP).mp
      yesWitnessConventionalTP_mem
    refine ⟨yesWitnessConventionalTP, noWitnessPartialTP, ?_, ?_⟩
    · refine ⟨?_, hconv.2⟩
      have h0 : numUnspecified yesWitnessConventionalTP.mat = 0 :=
        (numUnspecified_eq_zero_iff _).mpr hconv.1
      omega
    · intro h
      exact noWitnessPartialTP_not_mem ((mem_partialTPLanguage_iff noWitnessPartialTP).mpr h.2)
  · refine ⟨yesWitnessLogPartialTP, noWitnessLogPartialTP, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have hu : numUnspecified yesWitnessLogPartialTP.mat = 1 := by
          rw [numUnspecified_eq_card_filter]; decide
        have hlog : Nat.log 2 (max 2 2) = 1 := by decide
        change _ ≤ c * Nat.log 2 (max 2 2); rw [hu, hlog]; omega
      · intro k hk r c' hspec
        have hk2 : k ≤ 2 := by
          have h := Fintype.card_le_of_injective r r.injective; rwa [Fintype.card_fin] at h
        interval_cases k
        · have h1 := hspec 0 0
          rw [specifiedMinor_def, Matrix.det_unique, extractSpecifiedSubmatrix_apply]
          rcases hr0 : r 0 with ⟨i, hi⟩; rcases hc0 : c' 0 with ⟨j, hj⟩
          rw [hr0, hc0] at h1
          have hi1 : i ≤ 1 := by change i < 2 at hi; omega
          have hj1 : j ≤ 1 := by change j < 2 at hj; omega
          interval_cases i <;> interval_cases j <;> simp [yesWitnessLogPartialTP] at h1 ⊢
        · have hrlt : (r 0).1 < (r 1).1 := r.strictMono (by decide : (0 : Fin 2) < 1)
          have hclt : (c' 0).1 < (c' 1).1 := c'.strictMono (by decide : (0 : Fin 2) < 1)
          have hr0 : r 0 = ⟨0, by decide⟩ := Fin.ext (show (r 0).1 = 0 by
            have := (r 0).2; have := (r 1).2; change _ < 2 at this; omega)
          have hc1 : c' 1 = ⟨1, by decide⟩ := Fin.ext (show (c' 1).1 = 1 by
            have := (c' 0).2; have := (c' 1).2; change _ < 2 at this; omega)
          have h01 := hspec 0 1; rw [hr0, hc1] at h01
          simp [yesWitnessLogPartialTP] at h01
    · intro ⟨_, htp⟩
      let i1 : Fin noWitnessLogPartialTP.numRows := ⟨1, by decide⟩
      let j1 : Fin noWitnessLogPartialTP.numCols := ⟨1, by decide⟩
      have h := htp le_rfl (singleOrderEmb i1) (singleOrderEmb j1) (fun _ _ ↦ by
        rw [singleOrderEmb_apply, singleOrderEmb_apply]; rfl)
      rw [specifiedMinor_def, Matrix.det_unique, extractSpecifiedSubmatrix_apply,
        singleOrderEmb_apply, singleOrderEmb_apply] at h
      simp [noWitnessLogPartialTP, i1, j1] at h

end RecursiveSplittingInP

end Papers.arxiv_2103_08742
