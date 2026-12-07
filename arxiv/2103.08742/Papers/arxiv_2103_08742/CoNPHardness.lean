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
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import PaperLib.Computability.Complexity.ThreeSAT
public import Papers.arxiv_2103_08742.BalancedBiclique
public import Papers.arxiv_2103_08742.Defs
public import Papers.arxiv_2103_08742.PartialRatMatrix

import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.KarpReduction.Simulation
import PaperLib.Computability.Complexity.PolynomialHierarchy
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.RatPoly.Encoding
import PaperLib.Computability.Halting.Completeness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2103_08742.PolyTimeSSR
import Papers.arxiv_2103_08742.SignRegular

/-!
# Co-NP-Hardness of Partial SSR, WSR, TP, and TN and Signature Computability

Formalizes the polynomial-time many-one reduction from **BALANCED BICLIQUE** and **3SAT**,
the unconditional $\mathrm{coNP}$-hardness of partial $(e_i)$-SSR, partial $(e_i)$-WSR,
partial TP, and partial TN (Theorem 1 and Corollary 1 in Section 3), the alternating sign
signature, and the diagonal-halting counterexample showing the necessity of signature
computability for Theorem 1 (Section 3) of Daniel Carter and Charles Johnson, *The Complexity of
Checking Partial Total Positivity* (`arXiv:2103.08742v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `balancedBicliqueToPartialRatMatrix`: polynomial-time many-one reduction from **BALANCED
  BICLIQUE** to the complements of `partialSSRLanguage e` and `partialWSRLanguage e`.
- `alternatingSignature`: concrete alternating sign signature $e_k = (-1)^k$.
- `diagHaltingSignature`: uncomputable sign signature encoding `Nat.Partrec.diagonalHaltingSet`.

## Main results

- `balancedBicliqueToPartialRatMatrix_mem_compl_ssr_iff`,
  `balancedBicliqueToPartialRatMatrix_mem_compl_wsr_iff`,
  `computableInPolyTime_balancedBicliqueToPartialRatMatrix`: faithfulness and polynomial-time
  computability of the reduction.
- `partialSSRLanguage_isCoNPHard`, `partialWSRLanguage_isCoNPHard`,
  `partialTPLanguage_isCoNPHard`, `partialTNLanguage_isCoNPHard`: unconditional
  $\mathrm{coNP}$-hardness for polynomial-time sign signatures and for partial TP/TN.
- `not_inCoNP_partialSSRLanguage_diagHalting`, `not_inCoNP_partialWSRLanguage_diagHalting`,
  `exists_isSignSignature_not_inCoNP_partialSSR_and_partialWSR`,
  `not_forall_isSignSignature_inCoNP_partialSSR`,
  `not_forall_isSignSignature_inCoNP_partialWSR`: counterexample showing that computability of the
  sign signature `e` is necessary for membership in $\mathrm{coNP}$.
-/

public section

namespace Papers.arxiv_2103_08742

open Computability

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
private lemma of_raw {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := M.outputsFun }⟩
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
  (ComputableInPolyTime.ite (ple hf hg) hf hg).of_eq fun x ↦ by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, Nat.min_eq_right (le_of_not_ge h)]

private lemma computableInPolyTime_framed4 [Finite αΓ] {f₀ f₁ f₂ f₃ : α → List Bool}
    (h₀ : ComputableInPolyTime ea (id : List Bool → List Bool) f₀)
    (h₁ : ComputableInPolyTime ea (id : List Bool → List Bool) f₁)
    (h₂ : ComputableInPolyTime ea (id : List Bool → List Bool) f₂)
    (h₃ : ComputableInPolyTime ea (id : List Bool → List Bool) f₃) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeFramedBoolLists [f₀ x, f₁ x, f₂ x, f₃ x]) :=
  to_raw (pfcons h₀ (pfcons h₁ (pfcons h₂ (pfcons h₃ (pconst [])))))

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

private lemma encodeBinaryRatList_eq_flatMap (qs : List ℚ) :
    encodeBinaryRatList qs = qs.flatMap encodeBinaryRat := by
  induction qs with
  | nil => simp
  | cons q qs ih => rw [encodeBinaryRatList_cons, ih, List.flatMap_cons]

private lemma flatMap_singleton_eq_map {α β : Type*} (L : List α) (f : α → β) :
    L.flatMap (fun x ↦ [f x]) = L.map f := by
  induction L <;> simp [*]

end LocalHelpers

/-! ### Section 3: Reduction, Co-NP-Hardness, and Alternating Signature -/

private def flippedSignList (e : ℕ → ℤ) (m n k : ℕ) : List Bool :=
  (List.range (min m n)).map fun t ↦ decide (flipSignatureFrom e k (t + 1) = 1)

private lemma flippedSignList_spec (e : ℕ → ℤ) (m n k : ℕ) :
    ∀ j, 1 ≤ j → j ≤ min m n →
      (flippedSignList e m n k).getD (j - 1) true = decide (flipSignatureFrom e k j = 1) := by
  intro j hj1 hjm
  have hlt : j - 1 < (flippedSignList e m n k).length := by
    simp only [flippedSignList, List.length_map, List.length_range]; omega
  rw [List.getD_eq_getElem _ _ hlt]; simp [flippedSignList, Nat.sub_add_cancel hj1]

/-- Polynomial-time many-one reduction from **BALANCED BICLIQUE** to the complement of partial
$(e_i)$-SSR / $(e_i)$-WSR. -/
def balancedBicliqueToPartialRatMatrix (e : ℕ → ℤ) (G : BalancedBicliqueInstance) :
    PartialRatMatrixInstance :=
  if 1 ≤ G.target then
    ⟨G.numLeft, G.numRight, bipartiteReductionMatrix G.graph
      (polySSRMatrixRat G.numLeft G.numRight (flippedSignList e G.numLeft G.numRight G.target))⟩
  else ⟨0, 0, Matrix.of fun i _ ↦ i.elim0⟩

private lemma isStrictlySignRegular_flipped (e : ℕ → ℤ) (he : IsSignSignature e)
    (G : BalancedBicliqueInstance) :
    IsStrictlySignRegular (flipSignatureFrom e G.target)
      (polySSRMatrixRat G.numLeft G.numRight (flippedSignList e G.numLeft G.numRight G.target)) :=
  isStrictlySignRegular_polySSRMatrixRat G.numLeft G.numRight (flipSignatureFrom e G.target)
    (isSignSignature_flipSignatureFrom he G.target) _ (flippedSignList_spec e _ _ _)

private lemma isPartialSSR_zero_rows (e : ℕ → ℤ) (M : PartialMatrix 0 0 ℚ) :
    IsPartialSSR e M := fun _ hk r _ _ ↦ by
  have := Fintype.card_le_of_injective r r.injective; simp only [Fintype.card_fin] at this; omega

/-- Faithfulness of `balancedBicliqueToPartialRatMatrix` for `partialSSRLanguage`. -/
theorem balancedBicliqueToPartialRatMatrix_mem_compl_ssr_iff (e : ℕ → ℤ)
    (he : IsSignSignature e) (G : BalancedBicliqueInstance) :
    G ∈ balancedBicliqueLanguage ↔
      balancedBicliqueToPartialRatMatrix e G ∈ (partialSSRLanguage e)ᶜ := by
  dsimp only [balancedBicliqueToPartialRatMatrix]
  by_cases h1 : 1 ≤ G.target <;> simp only [h1, ↓reduceIte, mem_balancedBicliqueLanguage_iff,
    true_and, false_and, Set.mem_compl_iff, mem_partialSSRLanguage_iff]
  · exact hasBalancedBiclique_iff_not_isPartialSSR G.graph h1 e
      (isStrictlySignRegular_flipped e he G)
  · simp [isPartialSSR_zero_rows]

/-- Faithfulness of `balancedBicliqueToPartialRatMatrix` for `partialWSRLanguage`. -/
theorem balancedBicliqueToPartialRatMatrix_mem_compl_wsr_iff (e : ℕ → ℤ)
    (he : IsSignSignature e) (G : BalancedBicliqueInstance) :
    G ∈ balancedBicliqueLanguage ↔
      balancedBicliqueToPartialRatMatrix e G ∈ (partialWSRLanguage e)ᶜ := by
  dsimp only [balancedBicliqueToPartialRatMatrix]
  by_cases h1 : 1 ≤ G.target <;> simp only [h1, ↓reduceIte, mem_balancedBicliqueLanguage_iff,
    true_and, false_and, Set.mem_compl_iff, mem_partialWSRLanguage_iff]
  · exact hasBalancedBiclique_iff_not_isPartialWSR G.graph h1 e
      (isStrictlySignRegular_flipped e he G)
  · simp [(isPartialSSR_zero_rows e _).isPartialWSR]

private lemma computableInPolyTime_flippedSignList (e : ℕ → ℤ) (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    ComputableInPolyTime encodeBalancedBiclique (id : List Bool → List Bool)
      (fun G ↦ flippedSignList e G.numLeft G.numRight G.target) := by
  let enc := encodeProdList encodeBalancedBiclique unaryUnit
  have hr := pmin computableInPolyTime_numLeft_bb computableInPolyTime_numRight_bb
  have hk1 : ComputableInPolyTime enc unaryUnit (fun q : BalancedBicliqueInstance × ℕ ↦ q.2 + 1) :=
    psnd.comp computableInPolyTime_succ_unary
  have ht1 : ComputableInPolyTime enc unaryUnit
      (fun q : BalancedBicliqueInstance × ℕ ↦ q.1.target) :=
    pfst.comp computableInPolyTime_target_bb
  have he1 : ComputableInPolyTime enc encodeBool
      (fun q : BalancedBicliqueInstance × ℕ ↦ decide (e (q.2 + 1) = 1)) := hk1.comp he_poly
  refine (hr.build_bool_list (ComputableInPolyTime.ite (plt hk1 ht1) he1 he1.not)).of_eq
    fun G ↦ List.map_congr_left fun t _ ↦ ?_
  by_cases hlt : t + 1 < G.target
  · simp [hlt]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
      flipSignatureFrom_of_le e (Nat.le_of_not_lt hlt)]
    rcases he (Nat.succ_pos t) with h | h <;> simp [h]

/-- `balancedBicliqueToPartialRatMatrix e` is computable in polynomial time whenever `e` is a
sign signature with `k ↦ decide (e k = 1)` computable in unary polynomial time. -/
theorem computableInPolyTime_balancedBicliqueToPartialRatMatrix (e : ℕ → ℤ)
    (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    ComputableInPolyTime encodeBalancedBiclique encodePartialRatMatrix
      (balancedBicliqueToPartialRatMatrix e) := by
  let enc := encodeProdList encodeBalancedBiclique unaryUnit
  have hm := computableInPolyTime_numLeft_bb; have hn := computableInPolyTime_numRight_bb
  have hm1 : ComputableInPolyTime enc unaryUnit
      (fun q : BalancedBicliqueInstance × ℕ ↦ q.1.numLeft) := pfst.comp hm
  have hn1 : ComputableInPolyTime enc unaryUnit
      (fun q : BalancedBicliqueInstance × ℕ ↦ q.1.numRight) := pfst.comp hn
  have hi1 := pdiv psnd hn1; have hj1 := pmod psnd hn1
  have hedge1 := ((pfst : ComputableInPolyTime enc encodeBalancedBiclique Prod.fst).prodMk
    (hi1.prodMk hj1)).comp computableInPolyTime_edge_bb
  have hspecSlot := (pmul hm hn).build_flatMap_bool
    (hedge1.comp computableInPolyTime_list_encodeBool_to_list)
  have hssrQ := ((((hm1.prodMk hn1).prodMk
    (pfst.comp (computableInPolyTime_flippedSignList e he he_poly))).prodMk
    (hi1.prodMk hj1)).comp computableInPolyTime_polySSREntryRat)
  have hratSlot := (pmul hm hn).build_flatMap_bool
    (to_raw (ComputableInPolyTime.ite hedge1 hssrQ (pconst (0 : ℚ))))
  have hmain_eq : ComputableInPolyTime encodeBalancedBiclique encodePartialRatMatrix
      (fun G ↦ ⟨G.numLeft, G.numRight, bipartiteReductionMatrix G.graph (polySSRMatrixRat
        G.numLeft G.numRight (flippedSignList e G.numLeft G.numRight G.target))⟩) := by
    refine of_raw ((computableInPolyTime_framed4 (prepl hm (pconst true))
      (prepl hn (pconst true)) hspecSlot hratSlot).of_eq fun G ↦ ?_)
    dsimp only [Function.comp_apply]; rw [encodePartialRatMatrix_eq]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor
    · rw [flatMap_singleton_eq_map, flatMap_finRange_eq_map_range G.numLeft G.numRight
        (fun i j ↦ (bipartiteReductionMatrix G.graph (polySSRMatrixRat G.numLeft G.numRight
          (flippedSignList e G.numLeft G.numRight G.target)) i j).isSome)
        (fun idx ↦ if h : idx / G.numRight < G.numLeft ∧ idx % G.numRight < G.numRight then
          G.graph ⟨idx / G.numRight, h.1⟩ ⟨idx % G.numRight, h.2⟩ else false)
        (fun idx h ↦ by
          simp only [h.1, h.2, and_self, ↓reduceDIte, bipartiteReductionMatrix_apply]
          cases G.graph ⟨idx / G.numRight, h.1⟩ ⟨idx % G.numRight, h.2⟩ <;> rfl)]
    · rw [encodeBinaryRatList_eq_flatMap,
        flatMap_finRange_eq_map_range G.numLeft G.numRight
          (fun i j ↦ (bipartiteReductionMatrix G.graph (polySSRMatrixRat G.numLeft G.numRight
            (flippedSignList e G.numLeft G.numRight G.target)) i j).getD 0)
          (fun idx ↦ if h : idx / G.numRight < G.numLeft ∧ idx % G.numRight < G.numRight then
            if G.graph ⟨idx / G.numRight, h.1⟩ ⟨idx % G.numRight, h.2⟩ then
              polySSRMatrixRat G.numLeft G.numRight (flippedSignList e G.numLeft G.numRight
                G.target) ⟨idx / G.numRight, h.1⟩ ⟨idx % G.numRight, h.2⟩
            else 0 else 0)
          (fun idx h ↦ by
            simp only [h.1, h.2, and_self, ↓reduceDIte, bipartiteReductionMatrix_apply]
            cases G.graph ⟨idx / G.numRight, h.1⟩ ⟨idx % G.numRight, h.2⟩ <;> rfl),
        List.flatMap_map]
      refine List.flatMap_congr fun idx _ ↦ ?_
      congr 1
      by_cases h : idx / G.numRight < G.numLeft ∧ idx % G.numRight < G.numRight
      · by_cases hG : G.graph ⟨idx / G.numRight, h.1⟩ ⟨idx % G.numRight, h.2⟩ = true <;>
          simp [h, hG]
      · simp [h]
  exact (ComputableInPolyTime.ite (ple (pconst 1) computableInPolyTime_target_bb) hmain_eq
    (pconst ⟨0, 0, Matrix.of fun i _ ↦ i.elim0⟩)).of_eq fun G ↦ by
      dsimp only [balancedBicliqueToPartialRatMatrix]; by_cases h1 : 1 ≤ G.target <;> simp [h1]

/-- Polynomial-time reduction from `balancedBicliqueLanguage` to `(partialSSRLanguage e)ᶜ`. -/
theorem polyTimeManyOneReducible_balancedBiclique_compl_partialSSRLanguage (e : ℕ → ℤ)
    (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    PolyTimeManyOneReducible encodeBalancedBiclique encodePartialRatMatrix
      balancedBicliqueLanguage (partialSSRLanguage e)ᶜ :=
  polyTimeManyOneReducible_iff.mpr ⟨balancedBicliqueToPartialRatMatrix e,
    computableInPolyTime_balancedBicliqueToPartialRatMatrix e he he_poly,
    balancedBicliqueToPartialRatMatrix_mem_compl_ssr_iff e he⟩

/-- Polynomial-time reduction from `balancedBicliqueLanguage` to `(partialWSRLanguage e)ᶜ`. -/
theorem polyTimeManyOneReducible_balancedBiclique_compl_partialWSRLanguage (e : ℕ → ℤ)
    (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    PolyTimeManyOneReducible encodeBalancedBiclique encodePartialRatMatrix
      balancedBicliqueLanguage (partialWSRLanguage e)ᶜ :=
  polyTimeManyOneReducible_iff.mpr ⟨balancedBicliqueToPartialRatMatrix e,
    computableInPolyTime_balancedBicliqueToPartialRatMatrix e he he_poly,
    balancedBicliqueToPartialRatMatrix_mem_compl_wsr_iff e he⟩

/-- Polynomial-time reduction from `threeSATLanguage` to `(partialSSRLanguage e)ᶜ`. -/
theorem polyTimeManyOneReducible_threeSAT_compl_partialSSRLanguage (e : ℕ → ℤ)
    (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    PolyTimeManyOneReducible encodeThreeSAT encodePartialRatMatrix
      threeSATLanguage (partialSSRLanguage e)ᶜ :=
  polyTimeManyOneReducible_threeSAT_balancedBiclique.trans
    (polyTimeManyOneReducible_balancedBiclique_compl_partialSSRLanguage e he he_poly)

/-- Polynomial-time reduction from `threeSATLanguage` to `(partialWSRLanguage e)ᶜ`. -/
theorem polyTimeManyOneReducible_threeSAT_compl_partialWSRLanguage (e : ℕ → ℤ)
    (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    PolyTimeManyOneReducible encodeThreeSAT encodePartialRatMatrix
      threeSATLanguage (partialWSRLanguage e)ᶜ :=
  polyTimeManyOneReducible_threeSAT_balancedBiclique.trans
    (polyTimeManyOneReducible_balancedBiclique_compl_partialWSRLanguage e he he_poly)

/-- `partialSSRLanguage e` is $\mathrm{coNP}$-hard for poly-time `e`. -/
theorem partialSSRLanguage_isCoNPHard (e : ℕ → ℤ) (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    IsCoNPHard encodePartialRatMatrix (partialSSRLanguage e) :=
  IsCoNPHard.of_compl_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_compl_partialSSRLanguage e he he_poly)

/-- `partialWSRLanguage e` is $\mathrm{coNP}$-hard for poly-time `e`. -/
theorem partialWSRLanguage_isCoNPHard (e : ℕ → ℤ) (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    IsCoNPHard encodePartialRatMatrix (partialWSRLanguage e) :=
  IsCoNPHard.of_compl_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_compl_partialWSRLanguage e he he_poly)

/-- `partialTPLanguage` is unconditionally $\mathrm{coNP}$-hard. -/
theorem partialTPLanguage_isCoNPHard : IsCoNPHard encodePartialRatMatrix partialTPLanguage := by
  rw [← partialSSRLanguage_allOnes_eq]
  exact partialSSRLanguage_isCoNPHard allOnesSignature isSignSignature_allOnesSignature
    computableInPolyTime_allOnes

/-- `partialTNLanguage` is unconditionally $\mathrm{coNP}$-hard. -/
theorem partialTNLanguage_isCoNPHard : IsCoNPHard encodePartialRatMatrix partialTNLanguage := by
  rw [← partialWSRLanguage_allOnes_eq]
  exact partialWSRLanguage_isCoNPHard allOnesSignature isSignSignature_allOnesSignature
    computableInPolyTime_allOnes

/-- The alternating sign signature $e_k = (-1)^k$ (`1` when `k` is even, `-1` when `k` is odd). -/
def alternatingSignature (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

/-- `alternatingSignature` is a valid sign signature. -/
theorem isSignSignature_alternatingSignature : IsSignSignature alternatingSignature := by
  intro k _; dsimp only [alternatingSignature]; split_ifs <;> simp

/-- `k ↦ decide (alternatingSignature k = 1)` is computable in unary polynomial time. -/
theorem computableInPolyTime_alternatingSignature :
    ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (alternatingSignature k = 1)) := by
  refine (peq (pmod (computableInPolyTime_id unaryUnit) (pconst 2)) (pconst 0)).of_eq fun k ↦ ?_
  dsimp only [alternatingSignature]; by_cases h : k % 2 = 0 <;> simp [h]

/-! ### Section 4: Necessity of Signature Computability (Counterexample) -/

/-- Uncomputable sign signature encoding membership in `Nat.Partrec.diagonalHaltingSet`:
`diagHaltingSignature (k + 1) = -1` if `k ∈ Nat.Partrec.diagonalHaltingSet`, and `1` otherwise. -/
noncomputable def diagHaltingSignature (k : ℕ) : ℤ :=
  let _ := Classical.propDecidable ((k - 1) ∈ Nat.Partrec.diagonalHaltingSet)
  if k = 0 then 1 else if (k - 1) ∈ Nat.Partrec.diagonalHaltingSet then -1 else 1

/-- `diagHaltingSignature` is a valid sign signature. -/
theorem isSignSignature_diagHaltingSignature : IsSignSignature diagHaltingSignature := by
  classical
  intro k _; dsimp only [diagHaltingSignature]; split_ifs <;> simp

private lemma diagHaltingSignature_succ_eq_neg_one_iff (k : ℕ) :
    diagHaltingSignature (k + 1) = -1 ↔ k ∈ Nat.Partrec.diagonalHaltingSet := by
  classical
  simp only [diagHaltingSignature, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  split_ifs with h <;> simp [h]

private lemma diagHaltingSignature_succ_eq_one_iff (k : ℕ) :
    diagHaltingSignature (k + 1) = 1 ↔ k ∉ Nat.Partrec.diagonalHaltingSet := by
  classical
  simp only [diagHaltingSignature, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  split_ifs with h <;> simp [h]

private def mkSSRPartialMatrix (k : ℕ) (signs : List Bool) : PartialRatMatrixInstance where
  numRows := k; numCols := k; mat := toPartialMatrix (polySSRMatrixRat k k signs)

private lemma computableInPolyTime_mkSSRPartialMatrix :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      encodePartialRatMatrix (fun p : ℕ × List Bool ↦ mkSSRPartialMatrix p.1 p.2) := by
  let enc := encodeProdList unaryUnit (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  have hk : ComputableInPolyTime enc unaryUnit (fun p : ℕ × List Bool ↦ p.1) := pfst
  have hk1 : ComputableInPolyTime enc1 unaryUnit (fun q : (ℕ × List Bool) × ℕ ↦ q.1.1) :=
    pfst.comp hk
  have hs1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (ℕ × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hssr := ((((hk1.prodMk hk1).prodMk hs1).prodMk
    ((pdiv psnd hk1).prodMk (pmod psnd hk1))).comp computableInPolyTime_polySSREntryRat)
  have hratSlot := (pmul hk hk).build_flatMap_bool (to_raw hssr)
  refine of_raw ((computableInPolyTime_framed4 (prepl hk (pconst true)) (prepl hk (pconst true))
    (prepl (pmul hk hk) (pconst true)) hratSlot).of_eq fun ⟨k, signs⟩ ↦ ?_)
  dsimp only [Function.comp_apply]; rw [encodePartialRatMatrix_eq]
  dsimp only [mkSSRPartialMatrix]
  congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor
  · symm; refine List.eq_replicate_iff.mpr
      ⟨by rw [length_flatMap_const (m := k) (fun _ ↦ by simp), List.length_finRange],
        fun b hb ↦ by
          simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hb
          rcases hb with ⟨_, _, _, rfl⟩; rfl⟩
  · rw [encodeBinaryRatList_eq_flatMap,
      flatMap_finRange_eq_map_range k k
        (fun i j ↦ (toPartialMatrix (polySSRMatrixRat k k signs) i j).getD 0)
        (fun idx ↦ if h : idx / k < k ∧ idx % k < k then
          polySSRMatrixRat k k signs ⟨idx / k, h.1⟩ ⟨idx % k, h.2⟩ else 0)
        (fun idx h ↦ by simp [h]), List.flatMap_map]

private lemma computable_encodeProdUnitBool :
    _root_.Computable (encodeProdList unaryUnit (id : List Bool → List Bool)) := by
  have hrep : Primrec unaryUnit :=
    (Primrec.list_map Primrec.list_range (Primrec.const ()).to₂).of_eq fun n ↦ by
      simp [unaryUnit_def]
  exact ((Primrec.list_append.comp
      (Primrec.list_map (hrep.comp Primrec.fst) (Primrec.sumInl.comp Primrec.snd).to₂)
      (Primrec.list_map Primrec.snd (Primrec.sumInr.comp Primrec.snd).to₂)).of_eq
    fun ⟨_, _⟩ ↦ by rw [encodeProdList_def]; rfl).to_comp

private lemma mkSSRPartialMatrix_mem_ssr_and_wsr {k : ℕ} {signs : List Bool}
    (hlen : signs.length = k)
    (hpref : ∀ j, 1 ≤ j → j ≤ k →
      signs.getD (j - 1) true = decide (diagHaltingSignature j = 1)) :
    (k ∉ Nat.Partrec.diagonalHaltingSet →
      IsPartialSSR diagHaltingSignature (mkSSRPartialMatrix (k + 1) (signs ++ [true])).mat ∧
      IsPartialWSR diagHaltingSignature (mkSSRPartialMatrix (k + 1) (signs ++ [true])).mat) ∧
    (k ∈ Nat.Partrec.diagonalHaltingSet →
      ¬ IsPartialSSR diagHaltingSignature (mkSSRPartialMatrix (k + 1) (signs ++ [true])).mat ∧
      ¬ IsPartialWSR diagHaltingSignature (mkSSRPartialMatrix (k + 1) (signs ++ [true])).mat) := by
  let signs' := signs ++ [true]
  let e' : ℕ → ℤ := fun j ↦ if signs'.getD (j - 1) true then 1 else -1
  have he' : IsSignSignature e' := fun j _ ↦ by dsimp [e']; split_ifs <;> simp
  have hsigns' : ∀ j, 1 ≤ j → j ≤ min (k + 1) (k + 1) →
      signs'.getD (j - 1) true = decide (e' j = 1) := fun j _ _ ↦ by
    dsimp [e']; exact (by decide : ∀ b : Bool, b = decide ((if b then (1 : ℤ) else -1) = 1)) _
  have hSSR' := isStrictlySignRegular_polySSRMatrixRat (k + 1) (k + 1) e' he' signs' hsigns'
  have hmatch_pref : ∀ j, 1 ≤ j → j ≤ k →
      signs'.getD (j - 1) true = decide (diagHaltingSignature j = 1) := fun j hj1 hjk ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
    exact hpref j hj1 hjk
  have hlast_true : signs'.getD k true = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  constructor
  · intro hk_not
    have hmatch_all : ∀ j, 1 ≤ j → j ≤ min (k + 1) (k + 1) →
        signs'.getD (j - 1) true = decide (diagHaltingSignature j = 1) := fun j hj1 hjk ↦ by
      rcases lt_or_eq_of_le (by simpa using hjk : j ≤ k + 1) with hlt | rfl
      · exact hmatch_pref j hj1 (by omega)
      · rw [Nat.add_sub_cancel, hlast_true]
        exact (decide_eq_true ((diagHaltingSignature_succ_eq_one_iff k).mpr hk_not)).symm
    have hPSSR : IsPartialSSR diagHaltingSignature (mkSSRPartialMatrix (k + 1) signs').mat :=
      isPartialSSR_toPartialMatrix_iff.mpr
        (isStrictlySignRegular_polySSRMatrixRat (k + 1) (k + 1) diagHaltingSignature
          isSignSignature_diagHaltingSignature signs' hmatch_all)
    exact ⟨hPSSR, hPSSR.isPartialWSR⟩
  · intro hk_in
    let r : Fin (k + 1) ↪o Fin (k + 1) := (OrderIso.refl (Fin (k + 1))).toOrderEmbedding
    have hpos : (0 : ℚ) < (e' (k + 1) : ℚ) *
        minor (polySSRMatrixRat (k + 1) (k + 1) signs') r r := hSSR' (Nat.succ_pos k) r r
    have he'k1 : e' (k + 1) = 1 := by simp only [e', Nat.add_sub_cancel, hlast_true, ↓reduceIte]
    rw [he'k1, Int.cast_one, one_mul] at hpos
    have hdiag := (diagHaltingSignature_succ_eq_neg_one_iff k).mpr hk_in
    have hspec : IsSpecifiedSubmatrix (mkSSRPartialMatrix (k + 1) signs').mat r r :=
      isSpecifiedSubmatrix_toPartialMatrix _ r r
    have hneg_minor : (diagHaltingSignature (k + 1) : ℚ) *
        specifiedMinor (mkSSRPartialMatrix (k + 1) signs').mat r r < 0 := by
      dsimp only [mkSSRPartialMatrix]
      rw [specifiedMinor_toPartialMatrix, hdiag, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      linarith
    exact ⟨fun hPSSR ↦ absurd (hPSSR (Nat.succ_pos k) r r hspec) (not_lt.mpr (le_of_lt hneg_minor)),
      fun hPWSR ↦ absurd (hPWSR (Nat.succ_pos k) r r hspec) (not_le.mpr hneg_minor)⟩

private lemma not_inCoNP_diagHalting_of_spec (L : Set PartialRatMatrixInstance)
    (hspec_ok : ∀ {k : ℕ} {signs : List Bool}, signs.length = k →
      (∀ j, 1 ≤ j → j ≤ k →
        signs.getD (j - 1) true = decide (diagHaltingSignature j = 1)) →
      (k ∉ Nat.Partrec.diagonalHaltingSet →
        mkSSRPartialMatrix (k + 1) (signs ++ [true]) ∈ L) ∧
      (k ∈ Nat.Partrec.diagonalHaltingSet →
        mkSSRPartialMatrix (k + 1) (signs ++ [true]) ∉ L)) :
    ¬ InCoNP encodePartialRatMatrix L := by
  intro hCoNP
  rcases inPSPACE_iff.mp hCoNP.inPSPACE with ⟨d, hd_iff, hdS⟩
  have hcompS := computableInPolyTime_mkSSRPartialMatrix.computableInPolySpace.comp hdS
  have hd_comp : _root_.Computable (fun p : ℕ × List Bool ↦ d (mkSSRPartialMatrix p.1 p.2)) := by
    classical
    rcases computableInPolySpace_iff.mp hcompS with ⟨_, hsp⟩
    rcases computableInSpace_iff.mp hsp with ⟨tm, e₁, e₂, hout⟩
    let hM : Turing.TM2Computable (encodeProdList unaryUnit (id : List Bool → List Bool))
        encodeBool (fun p : ℕ × List Bool ↦ d (mkSSRPartialMatrix p.1 p.2)) :=
      ⟨⟨tm, e₁, e₂⟩, fun p ↦
        let h := Turing.tm2OutputsInSpace_iff.mp (hout p)
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩⟩
    exact hM.computable_of_encoding computable_encodeProdUnitBool Primrec.list_headI.to_comp
      (fun _ ↦ rfl)
  let prefixSignList : ℕ → List Bool :=
    Nat.rec ([] : List Bool) fun k ih ↦ ih ++ [d (mkSSRPartialMatrix (k + 1) (ih ++ [true]))]
  have hstep_comp : Computable₂ (fun (_ : ℕ) (p : ℕ × List Bool) ↦
      p.2 ++ [d (mkSSRPartialMatrix (p.1 + 1) (p.2 ++ [true]))]) := by
    have hp1 : _root_.Computable (fun q : ℕ × (ℕ × List Bool) ↦ q.2.1 + 1) :=
      Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)
    have hp2 : _root_.Computable (fun q : ℕ × (ℕ × List Bool) ↦ q.2.2) :=
      Computable.snd.comp Computable.snd
    exact (Primrec.list_concat.to_comp.comp hp2 (hd_comp.comp
      (Computable.pair hp1 (Primrec.list_concat.to_comp.comp hp2 (Computable.const true))))).to₂
  have hpref_comp := Computable.nat_rec Computable.id (Computable.const ([] : List Bool)) hstep_comp
  have hdec_comp : _root_.Computable
      (fun k : ℕ ↦ !(d (mkSSRPartialMatrix (k + 1) (prefixSignList k ++ [true])))) :=
    Primrec.not.to_comp.comp (hd_comp.comp (Computable.pair Primrec.succ.to_comp
      (Primrec.list_concat.to_comp.comp hpref_comp (Computable.const true))))
  have hpref_spec : ∀ k : ℕ, (prefixSignList k).length = k ∧ ∀ j, 1 ≤ j → j ≤ k →
      (prefixSignList k).getD (j - 1) true = decide (diagHaltingSignature j = 1) := by
    intro k; induction k with
    | zero => exact ⟨rfl, fun _ hj1 hj0 ↦ by omega⟩
    | succ k ih =>
      rcases ih with ⟨hlen, hpref⟩; have hmem := hspec_ok hlen hpref
      let b := d (mkSSRPartialMatrix (k + 1) (prefixSignList k ++ [true]))
      have hb_eq : b = decide (diagHaltingSignature (k + 1) = 1) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, diagHaltingSignature_succ_eq_one_iff]
        exact ⟨fun hbd hkin ↦ (hmem.2 hkin) ((hd_iff _).mpr hbd),
          fun hknot ↦ (hd_iff _).mp (hmem.1 hknot)⟩
      refine ⟨by change (prefixSignList k ++ [b]).length = k + 1; simp [hlen], fun j hj1 hjk ↦ ?_⟩
      change (prefixSignList k ++ [b]).getD (j - 1) true = decide (diagHaltingSignature j = 1)
      rcases lt_or_eq_of_le hjk with hlt | rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]; exact hpref j hj1 (by omega)
      · have hget : (prefixSignList k ++ [b])[k]? = some b := by
          rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
        rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, hget]; exact hb_eq
  have hhalt_eq : (fun k ↦ k ∈ Nat.Partrec.diagonalHaltingSet) =
      fun k ↦ (!(d (mkSSRPartialMatrix (k + 1) (prefixSignList k ++ [true]))) : Prop) := by
    funext k; apply propext
    rcases hpref_spec k with ⟨hlen, hpref⟩; have hmem := hspec_ok hlen hpref
    simp only [Bool.not_eq_true']
    refine ⟨fun hkin ↦ Bool.eq_false_iff.mpr fun hbd ↦ (hmem.2 hkin) ((hd_iff _).mpr hbd),
      fun hbf ↦ ?_⟩
    by_contra hknot; exact Bool.noConfusion (hbf.symm.trans ((hd_iff _).mp (hmem.1 hknot)))
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
    (ComputablePred.computable_iff.mpr ⟨_, hdec_comp, hhalt_eq⟩)

/-- `partialSSRLanguage diagHaltingSignature` does not belong to `InCoNP encodePartialRatMatrix`. -/
theorem not_inCoNP_partialSSRLanguage_diagHalting :
    ¬ InCoNP encodePartialRatMatrix (partialSSRLanguage diagHaltingSignature) :=
  not_inCoNP_diagHalting_of_spec (partialSSRLanguage diagHaltingSignature)
    fun hlen hpref ↦
      ⟨fun hnot ↦ (mem_partialSSRLanguage_iff _ _).mpr
          ((mkSSRPartialMatrix_mem_ssr_and_wsr hlen hpref).1 hnot).1,
        fun hin hmem ↦ ((mkSSRPartialMatrix_mem_ssr_and_wsr hlen hpref).2 hin).1
          ((mem_partialSSRLanguage_iff _ _).mp hmem)⟩

/-- `partialWSRLanguage diagHaltingSignature` does not belong to `InCoNP encodePartialRatMatrix`. -/
theorem not_inCoNP_partialWSRLanguage_diagHalting :
    ¬ InCoNP encodePartialRatMatrix (partialWSRLanguage diagHaltingSignature) :=
  not_inCoNP_diagHalting_of_spec (partialWSRLanguage diagHaltingSignature)
    fun hlen hpref ↦
      ⟨fun hnot ↦ (mem_partialWSRLanguage_iff _ _).mpr
          ((mkSSRPartialMatrix_mem_ssr_and_wsr hlen hpref).1 hnot).2,
        fun hin hmem ↦ ((mkSSRPartialMatrix_mem_ssr_and_wsr hlen hpref).2 hin).2
          ((mem_partialWSRLanguage_iff _ _).mp hmem)⟩

/-- An arbitrary uncomputable sign signature need not yield a language in `InCoNP`. -/
theorem exists_isSignSignature_not_inCoNP_partialSSR_and_partialWSR :
    ∃ e : ℕ → ℤ, IsSignSignature e ∧
      ¬ InCoNP encodePartialRatMatrix (partialSSRLanguage e) ∧
      ¬ InCoNP encodePartialRatMatrix (partialWSRLanguage e) :=
  ⟨diagHaltingSignature, isSignSignature_diagHaltingSignature,
    not_inCoNP_partialSSRLanguage_diagHalting, not_inCoNP_partialWSRLanguage_diagHalting⟩

/-- Partial $(e_i)$-SSR does not lie in `InCoNP` uniformly over all sign signatures `e`. -/
theorem not_forall_isSignSignature_inCoNP_partialSSR :
    ¬ ∀ e : ℕ → ℤ, IsSignSignature e →
      InCoNP encodePartialRatMatrix (partialSSRLanguage e) :=
  fun h ↦ not_inCoNP_partialSSRLanguage_diagHalting (h _ isSignSignature_diagHaltingSignature)

/-- Partial $(e_i)$-WSR does not lie in `InCoNP` uniformly over all sign signatures `e`. -/
theorem not_forall_isSignSignature_inCoNP_partialWSR :
    ¬ ∀ e : ℕ → ℤ, IsSignSignature e →
      InCoNP encodePartialRatMatrix (partialWSRLanguage e) :=
  fun h ↦ not_inCoNP_partialWSRLanguage_diagHalting (h _ isSignSignature_diagHaltingSignature)

end Papers.arxiv_2103_08742
