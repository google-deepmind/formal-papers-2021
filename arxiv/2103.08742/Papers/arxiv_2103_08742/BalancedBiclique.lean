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
public import PaperLib.Computability.Complexity.Clique
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.ThreeSAT
public import Papers.arxiv_2103_08742.Defs

import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.IndependentSet
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity of Balanced Biclique (`[Joh87]`, Section 3)

Formalizes the **BALANCED BICLIQUE** decision problem referenced in Section 3 (`main.tex`, line 71)
of Daniel Carter and Charles Johnson, *The Complexity of Checking Partial Total Positivity*
(`arXiv:2103.08742v2`), establishing its unconditional $\mathrm{NP}$-completeness under standard
Lean axioms via Johnson's polynomial-time many-one reduction from `Computability.cliqueLanguage`
(and hence from `Computability.threeSATLanguage`).

## Main definitions

- `BalancedBicliqueInstance`, `encodeBalancedBiclique`, `balancedBicliqueLanguage`: canonical
  instance carrier, injective framed bitstring encoding, and decision language for
  **BALANCED BICLIQUE**.
- `yesWitnessBalancedBiclique`, `noWitnessBalancedBiclique`: concrete non-degenerate positive and
  negative instances.
- `cliqueToBalancedBiclique`: polynomial-time many-one reduction from
  `Computability.CliqueInstance` to `BalancedBicliqueInstance`.

## Main results

- `encodeBalancedBiclique_injective`, `length_encodeBalancedBiclique`,
  `mem_balancedBicliqueLanguage_iff`: basic encoding and language properties.
- `computableInPolyTime_numLeft_bb`, `computableInPolyTime_numRight_bb`,
  `computableInPolyTime_target_bb`, `computableInPolyTime_edge_bb`: polynomial-time field
  extractors for `BalancedBicliqueInstance`.
- `yesWitnessBalancedBiclique_mem`, `noWitnessBalancedBiclique_not_mem`: witness separation.
- `balancedBicliqueLanguage_inNP`: membership of **BALANCED BICLIQUE** in $\mathrm{NP}$.
- `cliqueToBalancedBiclique_mem_iff`, `computableInPolyTime_cliqueToBalancedBiclique`,
  `polyTimeManyOneReducible_clique_balancedBiclique`,
  `polyTimeManyOneReducible_threeSAT_balancedBiclique`: polynomial-time reductions.
- `balancedBicliqueLanguage_isNPHard`, `balancedBicliqueLanguage_isNPComplete`: unconditional
  $\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness of **BALANCED BICLIQUE**.

## References

- D. S. Johnson, *The NP-completeness column: An ongoing guide*, J. Algorithms **8** (1987),
  438–448 (`[Joh87]`).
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

private lemma flatMap_finRange_eq_range {γ : Type*} (n : ℕ) (f : Fin n → List γ) (g : ℕ → List γ)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  rw [← show (List.finRange n).map Fin.val = List.range n from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {γ : Type*} (n : ℕ) (f : Fin n → γ) (g : ℕ → γ)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  rw [← show (List.finRange n).map Fin.val = List.range n from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

private lemma count_range_getD_offset (n offset : ℕ) (w : List Bool) :
    ((List.range n).filter (fun u ↦ w.getD (offset + u) false)).length =
      ((Finset.univ : Finset (Fin n)).filter
        (fun v : Fin n ↦ w.getD (offset + v.1) false = true)).card := by
  let p : Fin n → Bool := fun v ↦ w.getD (offset + v.1) false
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
    congr 1; ext x; simp
  rw [← hlen, show List.range n = (List.finRange n).map Fin.val from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.filter_map, List.length_map]
  congr 1

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma flatMap_graph_getD {m n : ℕ} (g : BipartiteGraph m n) (i : Fin m) (j : Fin n) :
    ((List.finRange m).flatMap fun a ↦ (List.finRange n).map fun b ↦ g a b).getD
      (i.1 * n + j.1) false = g i j := by
  rw [List.getD_eq_getElem?_getD,
    getElem?_flatMap_const (m := n) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

end LocalHelpers

/-! ### Section 1: Carrier, Encoding, Decision Language, and Witnesses -/

/-- An instance of the **BALANCED BICLIQUE** decision problem: a bipartite graph on `Fin numLeft`
and `Fin numRight` together with a target balanced-biclique half-size `target`. -/
@[ext]
structure BalancedBicliqueInstance where
  /-- Number of vertices on the left side of the bipartition. -/
  numLeft : ℕ
  /-- Number of vertices on the right side of the bipartition. -/
  numRight : ℕ
  /-- Boolean biadjacency matrix of the bipartite graph. -/
  graph : BipartiteGraph numLeft numRight
  /-- Target balanced-biclique half-size $k$. -/
  target : ℕ

private def bbFields (G : BalancedBicliqueInstance) : List (List Bool) :=
  [ List.replicate G.numLeft true,
    List.replicate G.numRight true,
    List.replicate G.target true,
    (List.finRange G.numLeft).flatMap fun i ↦
      (List.finRange G.numRight).map fun j ↦ G.graph i j ]

/-- Canonical framed bitstring encoding of a `BalancedBicliqueInstance`, storing unary blocks for
`numLeft`, `numRight`, and `target` followed by the row-major biadjacency bit vector. -/
def encodeBalancedBiclique (G : BalancedBicliqueInstance) : List Bool :=
  Computability.encodeFramedBoolLists
    [ List.replicate G.numLeft true,
      List.replicate G.numRight true,
      List.replicate G.target true,
      (List.finRange G.numLeft).flatMap fun i ↦
        (List.finRange G.numRight).map fun j ↦ G.graph i j ]

/-- Exact bit-length of `encodeBalancedBiclique G`. -/
theorem length_encodeBalancedBiclique (G : BalancedBicliqueInstance) :
    (encodeBalancedBiclique G).length =
      2 * (G.numLeft + G.numRight + G.target + G.numLeft * G.numRight) + 8 := by
  change (encodeFramedBoolLists (bbFields G)).length = _
  rw [length_encodeFramedBoolLists]
  have hflat : ((List.finRange G.numLeft).flatMap fun i ↦
      (List.finRange G.numRight).map fun j ↦ G.graph i j).length = G.numLeft * G.numRight := by
    rw [length_flatMap_const (m := G.numRight) (fun _ ↦ by simp), List.length_finRange]
  simp only [bbFields, List.map_cons, List.map_nil, List.length_replicate, List.sum_cons,
    List.sum_nil, add_zero, List.length_cons, List.length_nil, hflat]
  ring

/-- `encodeBalancedBiclique` is injective on `BalancedBicliqueInstance`. -/
theorem encodeBalancedBiclique_injective : Function.Injective encodeBalancedBiclique := by
  rintro ⟨m₁, n₁, g₁, t₁⟩ ⟨m₂, n₂, g₂, t₂⟩ h
  have hlist := encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at hlist
  rcases hlist with ⟨hm_rep, hn_rep, ht_rep, hbits⟩
  have hm : m₁ = m₂ := by simpa using congrArg List.length hm_rep
  have hn : n₁ = n₂ := by simpa using congrArg List.length hn_rep
  have ht : t₁ = t₂ := by simpa using congrArg List.length ht_rep
  subst hm hn ht
  congr 1; ext i j
  have hget := congrArg (fun l : List Bool ↦ l.getD (i.1 * n₁ + j.1) false) hbits
  exact (flatMap_graph_getD g₁ i j).symm.trans (hget.trans (flatMap_graph_getD g₂ i j))

/-- The **BALANCED BICLIQUE** decision language: bipartite graph instances `(m, n, G, k)` with
`1 ≤ k` containing a balanced biclique of half-size at least `k`. -/
def balancedBicliqueLanguage : Set BalancedBicliqueInstance :=
  { G : BalancedBicliqueInstance | 1 ≤ G.target ∧ HasBalancedBiclique G.graph G.target }

/-- Membership characterization for `balancedBicliqueLanguage`. -/
theorem mem_balancedBicliqueLanguage_iff {G : BalancedBicliqueInstance} :
    G ∈ balancedBicliqueLanguage ↔ 1 ≤ G.target ∧ HasBalancedBiclique G.graph G.target :=
  Iff.rfl

/-- Concrete positive witness for **BALANCED BICLIQUE**: the complete bipartite graph $K_{2,2}$
with target half-size $k = 2$. -/
def yesWitnessBalancedBiclique : BalancedBicliqueInstance where
  numLeft := 2
  numRight := 2
  graph := Matrix.of fun _ _ ↦ true
  target := 2

/-- Concrete negative witness for **BALANCED BICLIQUE**: the 2-edge matching on $2 + 2$ vertices
with target half-size $k = 2$. -/
def noWitnessBalancedBiclique : BalancedBicliqueInstance where
  numLeft := 2
  numRight := 2
  graph := Matrix.of fun i j ↦ decide (i = j)
  target := 2

/-- `yesWitnessBalancedBiclique` belongs to `balancedBicliqueLanguage`. -/
theorem yesWitnessBalancedBiclique_mem :
    yesWitnessBalancedBiclique ∈ balancedBicliqueLanguage := by
  refine ⟨by decide, (Finset.univ : Finset (Fin 2)), (Finset.univ : Finset (Fin 2)),
    ⟨fun _ _ _ _ ↦ rfl, rfl⟩, ?_⟩
  change 2 ≤ #(Finset.univ : Finset (Fin 2))
  simp

/-- `noWitnessBalancedBiclique` does not belong to `balancedBicliqueLanguage`. -/
theorem noWitnessBalancedBiclique_not_mem :
    noWitnessBalancedBiclique ∉ balancedBicliqueLanguage := by
  rintro ⟨_, (I : Finset (Fin 2)), (J : Finset (Fin 2)), ⟨hbic, hbal⟩, hcard⟩
  change 2 ≤ #I at hcard
  change #I = #J at hbal
  have hI : I = Finset.univ := Finset.eq_univ_of_card I (by
    rw [Fintype.card_fin]
    have hle := (Finset.card_le_univ I).trans_eq (Fintype.card_fin 2)
    omega)
  have hJ : J = Finset.univ := Finset.eq_univ_of_card J (by
    rw [Fintype.card_fin]
    have hle := (Finset.card_le_univ J).trans_eq (Fintype.card_fin 2)
    omega)
  have h01 := hbic (0 : Fin 2) (by rw [hI]; exact Finset.mem_univ _)
    (1 : Fin 2) (by rw [hJ]; exact Finset.mem_univ _)
  change decide ((0 : Fin 2) = (1 : Fin 2)) = true at h01
  exact Bool.noConfusion h01

/-! ### Section 2: Polynomial-Time Field Extractors -/

private lemma computableInPolyTime_bbFields :
    ComputableInPolyTime encodeBalancedBiclique encodeFramedBoolLists bbFields :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_bbSlot (k : ℕ) :
    ComputableInPolyTime encodeBalancedBiclique (id : List Bool → List Bool)
      (fun G ↦ (bbFields G).getD k []) :=
  (computableInPolyTime_bbFields.prodMk (pconst k)).comp computableInPolyTime_framedBoolLists_getD

/-- Extracting `G.numLeft` (in unary) from `G : BalancedBicliqueInstance` is computable in
polynomial time. -/
theorem computableInPolyTime_numLeft_bb :
    ComputableInPolyTime encodeBalancedBiclique unaryUnit (fun G ↦ G.numLeft) :=
  (plen (computableInPolyTime_bbSlot 0)).of_eq fun G ↦ by simp [bbFields]

/-- Extracting `G.numRight` (in unary) from `G : BalancedBicliqueInstance` is computable in
polynomial time. -/
theorem computableInPolyTime_numRight_bb :
    ComputableInPolyTime encodeBalancedBiclique unaryUnit (fun G ↦ G.numRight) :=
  (plen (computableInPolyTime_bbSlot 1)).of_eq fun G ↦ by simp [bbFields]

/-- Extracting `G.target` (in unary) from `G : BalancedBicliqueInstance` is computable in
polynomial time. -/
theorem computableInPolyTime_target_bb :
    ComputableInPolyTime encodeBalancedBiclique unaryUnit (fun G ↦ G.target) :=
  (plen (computableInPolyTime_bbSlot 2)).of_eq fun G ↦ by simp [bbFields]

/-- Evaluating the biadjacency bit `G.graph i j` (defaulting to `false` out of bounds) from
`(G, (i, j))` is computable in polynomial time. -/
theorem computableInPolyTime_edge_bb :
    ComputableInPolyTime
      (encodeProdList encodeBalancedBiclique (encodeProdList unaryUnit unaryUnit))
      encodeBool
      (fun p : BalancedBicliqueInstance × (ℕ × ℕ) ↦
        if h : p.2.1 < p.1.numLeft ∧ p.2.2 < p.1.numRight then
          p.1.graph ⟨p.2.1, h.1⟩ ⟨p.2.2, h.2⟩
        else false) := by
  let enc := encodeProdList encodeBalancedBiclique (encodeProdList unaryUnit unaryUnit)
  have hG : ComputableInPolyTime enc encodeBalancedBiclique Prod.fst := pfst
  have hi : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.1) := psnd.comp pfst
  have hj : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.2) := psnd.comp psnd
  have hm := hG.comp computableInPolyTime_numLeft_bb
  have hn := hG.comp computableInPolyTime_numRight_bb
  have hbits := hG.comp (computableInPolyTime_bbSlot 3)
  have hcond := (plt hi hm).and (plt hj hn)
  have hval := pgetD hbits (padd (pmul hi hn) hj)
  refine (ComputableInPolyTime.ite hcond hval (pconst false)).of_eq fun ⟨G, i, j⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases h : i < G.numLeft ∧ j < G.numRight
  · have hslot : (bbFields G).getD 3 [] =
        (List.finRange G.numLeft).flatMap fun a ↦
          (List.finRange G.numRight).map fun b ↦ G.graph a b := by simp [bbFields]
    rw [dite_eq_left h, ite_eq_left (by simp [h.1, h.2]), hslot]
    exact flatMap_graph_getD G.graph ⟨i, h.1⟩ ⟨j, h.2⟩
  · have hf : (decide (i < G.numLeft) && decide (j < G.numRight)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; tauto
    rw [dite_eq_right h, ite_eq_right (by rw [hf]; exact Bool.false_ne_true)]

/-! ### Section 3: Membership of **BALANCED BICLIQUE** in $\mathrm{NP}$ -/

private def bbMaskVerifier (p : BalancedBicliqueInstance × List Bool) : Bool :=
  let G := p.1; let w := p.2
  let cL := ((List.range G.numLeft).filter fun i ↦ w.getD i false).length
  let cR := ((List.range G.numRight).filter fun j ↦ w.getD (G.numLeft + j) false).length
  decide (1 ≤ G.target) && decide (cL = cR) && decide (G.target ≤ cL) &&
    (List.range G.numLeft).all fun i ↦
      (List.range G.numRight).all fun j ↦
        !(w.getD i false) || !(w.getD (G.numLeft + j) false) ||
          if h : i < G.numLeft ∧ j < G.numRight then G.graph ⟨i, h.1⟩ ⟨j, h.2⟩ else false

private lemma computableInPolyTime_bbMaskVerifier :
    ComputableInPolyTime
      (encodeProdList encodeBalancedBiclique (id : List Bool → List Bool))
      encodeBool bbMaskVerifier := by
  let enc := encodeProdList encodeBalancedBiclique (id : List Bool → List Bool)
  let enc2 := encodeProdList (encodeProdList enc unaryUnit) unaryUnit
  have hG : ComputableInPolyTime enc encodeBalancedBiclique Prod.fst := pfst
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hm := hG.comp computableInPolyTime_numLeft_bb
  have hn := hG.comp computableInPolyTime_numRight_bb
  have ht := hG.comp computableInPolyTime_target_bb
  have hcL := hm.count_lt (pgetD (pfst.comp hw) psnd)
  have hcR := hn.count_lt (pgetD (pfst.comp hw) (padd (pfst.comp hm) psnd))
  have hG2 : ComputableInPolyTime enc2 encodeBalancedBiclique (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp hG
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp hw
  have hm2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.numLeft) :=
    (pfst.comp pfst).comp hm
  have hi2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
  have hedge2 := (hG2.prodMk (hi2.prodMk hj2)).comp computableInPolyTime_edge_bb
  have hpair2 := ((pgetD hw2 hi2).not.or (pgetD hw2 (padd hm2 hj2)).not).or hedge2
  have hbic := hm.forall_lt ((pfst.comp hn).forall_lt hpair2)
  exact ((((ple (pconst 1) ht).and (peq hcL hcR)).and (ple ht hcL)).and hbic).of_eq fun ⟨_, _⟩ ↦ rfl

/-- **BALANCED BICLIQUE** belongs to $\mathrm{NP}$ under `encodeBalancedBiclique`. -/
theorem balancedBicliqueLanguage_inNP :
    InNP encodeBalancedBiclique balancedBicliqueLanguage := by
  refine inNP_iff.mpr ⟨Polynomial.X, bbMaskVerifier, computableInPolyTime_bbMaskVerifier,
    fun G ↦ ?_⟩
  rw [mem_balancedBicliqueLanguage_iff, Polynomial.eval_X]
  constructor
  · rintro ⟨ht1, I, J, ⟨hbic, hbal⟩, hcard⟩
    let wL : List Bool := (List.finRange G.numLeft).map fun i ↦ decide (i ∈ I)
    let wR : List Bool := (List.finRange G.numRight).map fun j ↦ decide (j ∈ J)
    let w : List Bool := wL ++ wR
    have hwL_len : wL.length = G.numLeft := by simp [wL]
    have hw_len : w.length ≤ (encodeBalancedBiclique G).length := by
      rw [length_encodeBalancedBiclique]
      simp only [w, wL, wR, List.length_append, List.length_map, List.length_finRange]; omega
    have hw_left : ∀ i : Fin G.numLeft, w.getD i.1 false = decide (i ∈ I) := fun i ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hwL_len]; exact i.2)]
      simp [wL, i.2]
    have hw_right : ∀ j : Fin G.numRight, w.getD (G.numLeft + j.1) false = decide (j ∈ J) :=
      fun j ↦ by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [hwL_len]; exact Nat.le_add_right _ _)]
        simp [wR, hwL_len, j.2]
    have hI_eq : (Finset.univ.filter fun i : Fin G.numLeft ↦ w.getD i.1 false = true) = I := by
      ext i; rw [Finset.mem_filter, hw_left i, decide_eq_true_eq, and_iff_right (Finset.mem_univ _)]
    have hJ_eq :
        (Finset.univ.filter fun j : Fin G.numRight ↦ w.getD (G.numLeft + j.1) false = true) = J :=
      by ext j; rw [Finset.mem_filter, hw_right j, decide_eq_true_eq,
        and_iff_right (Finset.mem_univ _)]
    refine ⟨w, hw_len, ?_⟩
    simp only [bbMaskVerifier, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    have hcL : ((List.range G.numLeft).filter fun i ↦ w.getD i false).length = #I := by
      simpa only [zero_add, hI_eq] using count_range_getD_offset G.numLeft 0 w
    have hcR :
        ((List.range G.numRight).filter fun j ↦ w.getD (G.numLeft + j) false).length = #J := by
      simpa only [hJ_eq] using count_range_getD_offset G.numRight G.numLeft w
    refine ⟨⟨⟨ht1, hcL.trans (hbal.trans hcR.symm)⟩, hcL ▸ hcard⟩, fun i hi j hj ↦ ?_⟩
    by_cases hwi : w.getD i false = true
    · by_cases hwj : w.getD (G.numLeft + j) false = true
      · right
        have hiI : ⟨i, hi⟩ ∈ I := by
          simpa only [hw_left ⟨i, hi⟩, decide_eq_true_eq] using hwi
        have hjJ : ⟨j, hj⟩ ∈ J := by
          simpa only [hw_right ⟨j, hj⟩, decide_eq_true_eq] using hwj
        simpa [hi, hj] using hbic ⟨i, hi⟩ hiI ⟨j, hj⟩ hjJ
      · left; right; exact Bool.eq_false_iff.mpr hwj
    · left; left; exact Bool.eq_false_iff.mpr hwi
  · rintro ⟨w, _, hok⟩
    simp only [bbMaskVerifier, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨ht1, heq⟩, hge⟩, hall⟩
    let I : Finset (Fin G.numLeft) := Finset.univ.filter fun i ↦ w.getD i.1 false = true
    let J : Finset (Fin G.numRight) :=
      Finset.univ.filter fun j ↦ w.getD (G.numLeft + j.1) false = true
    have hcL : ((List.range G.numLeft).filter fun i ↦ w.getD i false).length = #I := by
      simpa only [zero_add] using count_range_getD_offset G.numLeft 0 w
    have hcR :
        ((List.range G.numRight).filter fun j ↦ w.getD (G.numLeft + j) false).length = #J :=
      count_range_getD_offset G.numRight G.numLeft w
    refine ⟨ht1, I, J, ⟨fun i hi j hj ↦ ?_, hcL.symm.trans (heq.trans hcR)⟩, hcL ▸ hge⟩
    simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rcases hall i.1 i.2 j.1 j.2 with (h | h) | h
    · exact Bool.noConfusion (h.symm.trans hi)
    · exact Bool.noConfusion (h.symm.trans hj)
    · simpa [i.2, j.2] using h

/-! ### Section 4: Reduction from `Clique` (`[Joh87]`) and $\mathrm{NP}$-Completeness -/

private noncomputable def cliqueToBalancedBicliqueCore (I : CliqueInstance) :
    BalancedBicliqueInstance where
  numLeft := I.1.1 + I.2.choose 2
  numRight := I.1.1 * I.1.1 + (I.1.1 - I.2)
  graph := Matrix.of fun i j ↦
    if hj : j.1 < I.1.1 * I.1.1 then
      let v := I.1.1
      have hv : 0 < v := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
      let u : Fin v := ⟨j.1 / v, Nat.div_lt_of_lt_mul hj⟩
      let w : Fin v := ⟨j.1 % v, Nat.mod_lt j.1 hv⟩
      let _ := Classical.decRel I.1.2.Adj
      if decide (u.1 < w.1) && decide (I.1.2.Adj u w) then
        if i.1 < v then decide (i.1 ≠ u.1) && decide (i.1 ≠ w.1) else true
      else false
    else true
  target := (I.1.1 - I.2) + I.2.choose 2

private lemma cliqueToBalancedBicliqueCore_graph (I : CliqueInstance)
    (i : Fin (cliqueToBalancedBicliqueCore I).numLeft)
    (j : Fin (cliqueToBalancedBicliqueCore I).numRight) :
    (cliqueToBalancedBicliqueCore I).graph i j =
      if hj : j.1 < I.1.1 * I.1.1 then
        let v := I.1.1
        have hv : 0 < v := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
        let u : Fin v := ⟨j.1 / v, Nat.div_lt_of_lt_mul hj⟩
        let w : Fin v := ⟨j.1 % v, Nat.mod_lt j.1 hv⟩
        let _ := Classical.decRel I.1.2.Adj
        if decide (u.1 < w.1) && decide (I.1.2.Adj u w) then
          if i.1 < v then decide (i.1 ≠ u.1) && decide (i.1 ≠ w.1) else true
        else false
      else true := rfl

/-- Johnson's polynomial-time many-one reduction from `CliqueInstance` to
`BalancedBicliqueInstance` (`[Joh87]`, Section 3, line 71): trivial cases `k ≤ 1 ∧ k ≤ v` and
`v < k` map to concrete YES/NO witnesses, while `2 ≤ k ≤ v` maps to the non-incidence padded
bipartite graph on `(v + k.choose 2)` left vertices and `(v * v + (v - k))` right vertices with
target `(v - k) + k.choose 2`. -/
noncomputable def cliqueToBalancedBiclique (I : CliqueInstance) : BalancedBicliqueInstance :=
  if decide (I.2 ≤ 1) && decide (I.2 ≤ I.1.1) then yesWitnessBalancedBiclique
  else if decide (I.1.1 < I.2) then noWitnessBalancedBiclique
  else cliqueToBalancedBicliqueCore I

private lemma card_ordered_pairs {v : ℕ} (s : Finset (Fin v)) :
    #((s ×ˢ s).filter fun p ↦ p.1 < p.2) = (#s).choose 2 := by
  let P := (s ×ˢ s).filter fun p ↦ p.1 < p.2
  let Q := P.image Prod.swap
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hp hq
    rcases Finset.mem_image.mp hq with ⟨q, hqP, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp hqP
    exact lt_asymm hp.2 hqP.2
  have hunion : s.offDiag = P ∪ Q := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, P, Q, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨b, a, ⟨⟨hb, ha⟩, hgt⟩, rfl, rfl⟩
    · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨x, y, ⟨⟨hx, hy⟩, hlt⟩, rfl, rfl⟩)
      · exact ⟨ha, hb, ne_of_lt hlt⟩
      · exact ⟨hy, hx, ne_of_gt hlt⟩
  have hoff : #s.offDiag = 2 * #P := by
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective P Prod.swap_injective, two_mul]
  have hchoose : 2 * (#s).choose 2 = #s * (#s - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self #s).two_dvd
  have hoff2 : #s.offDiag = #s * (#s - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]
  exact Nat.mul_left_cancel (by decide : 0 < 2) (hoff.symm.trans (hoff2.trans hchoose.symm))

private lemma card_adj_pairs_le_and_eq_iff {v : ℕ} (Γ : SimpleGraph (Fin v))
    [DecidableRel Γ.Adj] (s : Finset (Fin v)) :
    #((s ×ˢ s).filter fun p ↦ p.1 < p.2 ∧ Γ.Adj p.1 p.2) ≤ (#s).choose 2 ∧
      (#((s ×ˢ s).filter fun p ↦ p.1 < p.2 ∧ Γ.Adj p.1 p.2) = (#s).choose 2 ↔
        Γ.IsClique (s : Set (Fin v))) := by
  let P := (s ×ˢ s).filter fun p ↦ p.1 < p.2
  let A := (s ×ˢ s).filter fun p ↦ p.1 < p.2 ∧ Γ.Adj p.1 p.2
  have hsub : A ⊆ P := fun p hp ↦ by
    simp only [A, P, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
  have hP : #P = (#s).choose 2 := card_ordered_pairs s
  refine ⟨hP ▸ Finset.card_le_card hsub, ?_⟩
  rw [← hP]
  constructor
  · intro hcard u hu v' hv' hne
    have heq : A = P := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : ∀ x y : Fin v, x ∈ s → y ∈ s → x < y → Γ.Adj x y := fun x y hx hy hxy ↦ by
      have hp : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
      rw [← heq] at hp
      exact (Finset.mem_filter.mp hp).2.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmem u v' hu hv' hlt
    · exact Γ.adj_symm (hmem v' u hv' hu hgt)
  · intro hcl
    have heq : A = P := by
      ext ⟨u, v'⟩; simp only [A, P, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨⟨hu, hv'⟩, hlt⟩ ↦
        ⟨⟨hu, hv'⟩, hlt, hcl hu hv' (ne_of_lt hlt)⟩⟩
    change #A = #P
    rw [heq]

private lemma card_fin_split_le {a b : ℕ} (S : Finset (Fin (a + b))) :
    #S ≤ #(S.filter fun x ↦ x.1 < a) + b := by
  let R : Finset (Fin b) := Finset.univ.filter fun p ↦ ⟨a + p.1, by omega⟩ ∈ S
  have hsub : S ⊆ (S.filter fun x ↦ x.1 < a) ∪
      R.map ⟨fun p ↦ ⟨a + p.1, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)⟩ := by
    intro x hx
    by_cases hxa : x.1 < a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxa⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨⟨x.1 - a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          convert hx using 1; ext; dsimp; omega⟩,
          by ext; change a + (x.1 - a) = x.1; omega⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_map] at hle
  have hR : #R ≤ b := (Finset.card_le_univ R).trans (by simp)
  omega

private lemma clique_of_core_mem {v k : ℕ} {Γ : SimpleGraph (Fin v)}
    (hk2 : 2 ≤ k) (hkv : k ≤ v)
    (hmem : cliqueToBalancedBicliqueCore (⟨v, Γ⟩, k) ∈ balancedBicliqueLanguage) :
    (⟨v, Γ⟩, k) ∈ cliqueLanguage := by
  classical
  let G := cliqueToBalancedBicliqueCore (⟨v, Γ⟩, k)
  have hv_pos : 0 < v := by omega
  have hchoose_pos : 1 ≤ k.choose 2 := by
    have hk1 : 1 ≤ k - 1 := by omega
    have h1 : 2 ≤ k * (k - 1) := by nlinarith
    rw [Nat.choose_two_right]; omega
  rcases hmem with ⟨_, (I₀ : Finset (Fin (v + k.choose 2))),
    (J₀ : Finset (Fin (v * v + (v - k)))), ⟨hbic, hbal⟩, hcard⟩
  change (v - k) + k.choose 2 ≤ #I₀ at hcard
  change #I₀ = #J₀ at hbal
  rcases Finset.card_pos.mp (by omega : 0 < #I₀) with ⟨i₀, hi₀⟩
  let A : Finset (Fin v) := Finset.univ.filter fun x ↦ ⟨x.1, by omega⟩ ∈ I₀
  have hI_le : #I₀ ≤ #A + k.choose 2 := by
    have hsp := card_fin_split_le (a := v) (b := k.choose 2) I₀
    have hA_eq : #(I₀.filter fun x ↦ x.1 < v) = #A := by
      refine Finset.card_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hx).1⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun x hx ↦ ⟨⟨x.1, by omega⟩,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩, rfl⟩)
    omega
  let J_edge := J₀.filter fun j ↦ j.1 < v * v
  have hJ_le : #J₀ ≤ #J_edge + (v - k) := card_fin_split_le (a := v * v) (b := v - k) J₀
  let s : Finset (Fin v) := Aᶜ
  have hsA : #s + #A = v := by simp [s, add_comm]
  let adjS := (s ×ˢ s).filter fun p ↦ p.1 < p.2 ∧ Γ.Adj p.1 p.2
  let decodeSlot : Fin (v * v + (v - k)) → Fin v × Fin v := fun j ↦
    (⟨(j.1 / v) % v, Nat.mod_lt _ hv_pos⟩, ⟨j.1 % v, Nat.mod_lt _ hv_pos⟩)
  have hJ_inj : Set.InjOn decodeSlot (J_edge : Set (Fin (v * v + (v - k)))) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hd1 : j₁.1 / v < v := Nat.div_lt_of_lt_mul (Finset.mem_filter.mp hj₁).2
    have hd2 : j₂.1 / v < v := Nat.div_lt_of_lt_mul (Finset.mem_filter.mp hj₂).2
    have hq : j₁.1 / v = j₂.1 / v := by
      have h1 := congrArg (fun p : Fin v × Fin v ↦ p.1.1) heq
      dsimp [decodeSlot] at h1; rwa [Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at h1
    have hr : j₁.1 % v = j₂.1 % v := by
      simpa [decodeSlot] using congrArg (fun p : Fin v × Fin v ↦ p.2.1) heq
    exact Fin.ext (by rw [← Nat.div_add_mod j₁.1 v, ← Nat.div_add_mod j₂.1 v, hq, hr])
  have hJ_maps : Set.MapsTo decodeSlot (J_edge : Set (Fin (v * v + (v - k)))) (adjS : Set _) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjJ, hjv⟩
    have hd : j.1 / v < v := Nat.div_lt_of_lt_mul hjv
    let u : Fin v := ⟨j.1 / v, hd⟩; let w : Fin v := ⟨j.1 % v, Nat.mod_lt j.1 hv_pos⟩
    have h0 : G.graph i₀ j = true := hbic i₀ hi₀ j hjJ
    have hvalid : u.1 < w.1 ∧ Γ.Adj u w := by
      simp only [G, cliqueToBalancedBicliqueCore, Matrix.of_apply, hjv, ↓reduceDIte] at h0
      by_cases hcond : (decide (u.1 < w.1) && decide (Γ.Adj u w)) = true
      · simpa only [Bool.and_eq_true, decide_eq_true_eq] using hcond
      · change (if (decide (u.1 < w.1) && decide (Γ.Adj u w)) = true then
          (if i₀.1 < v then decide (i₀.1 ≠ u.1) && decide (i₀.1 ≠ w.1) else true) else false) =
            true at h0
        rw [ite_eq_right hcond] at h0
        exact Bool.noConfusion h0
    have hmem_s : ∀ x : Fin v, (x = u ∨ x = w) → x ∈ s := fun x hx ↦ by
      rw [Finset.mem_compl]; intro hxA
      have hx_lt : x.1 < G.numLeft := by dsimp [G, cliqueToBalancedBicliqueCore]; omega
      have hx_edge : G.graph ⟨x.1, hx_lt⟩ j = true :=
        hbic ⟨x.1, hx_lt⟩ (Finset.mem_filter.mp hxA).2 j hjJ
      simp only [G, cliqueToBalancedBicliqueCore, Matrix.of_apply, hjv, ↓reduceDIte] at hx_edge
      split_ifs at hx_edge with hcond hlt
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hx_edge
        rcases hx with rfl | rfl
        · exact hx_edge.1 rfl
        · exact hx_edge.2 rfl
      · exact (hlt x.2).elim
    have hdec : decodeSlot j = (u, w) := by
      ext <;> simp [decodeSlot, u, w, Nat.mod_eq_of_lt hd]
    rw [Finset.mem_coe, hdec]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hmem_s u (Or.inl rfl), hmem_s w (Or.inr rfl)⟩, hvalid.1, hvalid.2⟩
  have hJ_le_adj : #J_edge ≤ #adjS := Finset.card_le_card_of_injOn decodeSlot hJ_maps hJ_inj
  have hadj_le : #adjS ≤ (#s).choose 2 := (card_adj_pairs_le_and_eq_iff Γ s).1
  have hk_le_adj : k.choose 2 ≤ #adjS := by omega
  have hs_le_k : #s ≤ k := by omega
  have hs_eq_k : #s = k := by
    by_contra hne
    have h1 : (#s).choose 2 ≤ (k - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    have h2 : (k - 1).choose 2 + (k - 1) = k.choose 2 := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k), add_comm] using
        (Nat.choose_succ_succ' (k - 1) 1).symm
    omega
  have hadj_eq : #adjS = (#s).choose 2 := by rw [hs_eq_k] at hadj_le ⊢; omega
  exact ⟨s, (card_adj_pairs_le_and_eq_iff Γ s).2.mp hadj_eq, hs_eq_k⟩

private lemma core_mem_of_clique {v k : ℕ} {Γ : SimpleGraph (Fin v)}
    (hk2 : 2 ≤ k) (hkv : k ≤ v) (hcl : (⟨v, Γ⟩, k) ∈ cliqueLanguage) :
    cliqueToBalancedBicliqueCore (⟨v, Γ⟩, k) ∈ balancedBicliqueLanguage := by
  classical
  let G := cliqueToBalancedBicliqueCore (⟨v, Γ⟩, k)
  have hv_pos : 0 < v := by omega
  have hchoose_pos : 1 ≤ k.choose 2 := by
    have hk1 : 1 ≤ k - 1 := by omega
    have h1 : 2 ≤ k * (k - 1) := by nlinarith
    rw [Nat.choose_two_right]; omega
  rcases hcl with ⟨s, hs⟩
  refine ⟨by change 1 ≤ (v - k) + k.choose 2; omega, ?_⟩
  let A : Finset (Fin v) := sᶜ
  have hAcard : #A = v - k := by rw [Finset.card_compl, Fintype.card_fin, hs.card_eq]
  let adjS := (s ×ˢ s).filter fun p ↦ p.1 < p.2 ∧ Γ.Adj p.1 p.2
  have hadj_card : #adjS = k.choose 2 := by
    rw [(card_adj_pairs_le_and_eq_iff Γ s).2.mpr hs.isClique, hs.card_eq]
  let fL1 : Fin v ↪ Fin G.numLeft :=
    ⟨fun x ↦ ⟨x.1, by dsimp [G, cliqueToBalancedBicliqueCore]; omega⟩,
      fun _ _ h ↦ Fin.ext (by simpa using h)⟩
  let fL2 : Fin (k.choose 2) ↪ Fin G.numLeft :=
    ⟨fun p ↦ ⟨v + p.1, by dsimp [G, cliqueToBalancedBicliqueCore]; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let fR1 : Fin v × Fin v ↪ Fin G.numRight :=
    ⟨fun p ↦ ⟨p.1.1 * v + p.2.1, by
      dsimp [G, cliqueToBalancedBicliqueCore]
      have hlt : p.1.1 * v + p.2.1 < v * v := by nlinarith [p.1.2, p.2.2]
      omega⟩,
      fun a b h ↦ by
        have hval : a.1.1 * v + a.2.1 = b.1.1 * v + b.2.1 := congrArg Fin.val h
        have hq := congrArg (· / v) hval; have hr := congrArg (· % v) hval
        rw [mul_comm a.1.1 v, mul_comm b.1.1 v, Nat.mul_add_div hv_pos, Nat.mul_add_div hv_pos,
          Nat.div_eq_of_lt a.2.2, Nat.div_eq_of_lt b.2.2, add_zero, add_zero] at hq
        rw [mul_comm a.1.1 v, mul_comm b.1.1 v, Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt a.2.2, Nat.mod_eq_of_lt b.2.2] at hr
        exact Prod.ext (Fin.ext hq) (Fin.ext hr)⟩
  let fR2 : Fin (v - k) ↪ Fin G.numRight :=
    ⟨fun p ↦ ⟨v * v + p.1, by dsimp [G, cliqueToBalancedBicliqueCore]; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have fL1_val : ∀ x, (fL1 x).1 = x.1 := fun _ ↦ rfl
  have fL2_val : ∀ p, (fL2 p).1 = v + p.1 := fun _ ↦ rfl
  have fR1_val : ∀ p, (fR1 p).1 = p.1.1 * v + p.2.1 := fun _ ↦ rfl
  have fR2_val : ∀ q, (fR2 q).1 = v * v + q.1 := fun _ ↦ rfl
  let I₀ : Finset (Fin G.numLeft) := A.map fL1 ∪ Finset.univ.map fL2
  let J₀ : Finset (Fin G.numRight) := adjS.map fR1 ∪ Finset.univ.map fR2
  have hI_disj : Disjoint (A.map fL1) (Finset.univ.map fL2) := by
    rw [Finset.disjoint_left]; intro _ hi1 hi2
    rcases Finset.mem_map.mp hi1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hi2 with ⟨_, _, h⟩
    have := congrArg Fin.val h
    rw [fL1_val, fL2_val] at this; omega
  have hJ_disj : Disjoint (adjS.map fR1) (Finset.univ.map fR2) := by
    rw [Finset.disjoint_left]; intro _ hj1 hj2
    rcases Finset.mem_map.mp hj1 with ⟨p, _, rfl⟩
    rcases Finset.mem_map.mp hj2 with ⟨_, _, h⟩
    have := congrArg Fin.val h
    rw [fR1_val, fR2_val] at this
    nlinarith [p.1.2, p.2.2]
  have hIcard : #I₀ = (v - k) + k.choose 2 := by
    rw [Finset.card_union_of_disjoint hI_disj, Finset.card_map, Finset.card_map,
      hAcard, Finset.card_univ, Fintype.card_fin]
  have hJcard : #J₀ = (v - k) + k.choose 2 := by
    rw [Finset.card_union_of_disjoint hJ_disj, Finset.card_map, Finset.card_map,
      hadj_card, Finset.card_univ, Fintype.card_fin, add_comm]
  refine ⟨I₀, J₀, ⟨fun i hi j hj ↦ ?_, hIcard.trans hJcard.symm⟩, le_of_eq hIcard.symm⟩
  rcases Finset.mem_union.mp hj with hj1 | hj2
  · rcases Finset.mem_map.mp hj1 with ⟨⟨u, w⟩, huw, rfl⟩
    rcases Finset.mem_filter.mp huw with ⟨hprod, hlt, hadj⟩
    rcases Finset.mem_product.mp hprod with ⟨hu, hw⟩
    have hjv : (fR1 (u, w)).1 < v * v := by rw [fR1_val]; nlinarith [u.2, w.2]
    have hdiv : (fR1 (u, w)).1 / v = u.1 := by
      rw [fR1_val, mul_comm u.1 v, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt w.2, add_zero]
    have hmod : (fR1 (u, w)).1 % v = w.1 := by
      rw [fR1_val, mul_comm u.1 v, Nat.mul_add_mod, Nat.mod_eq_of_lt w.2]
    have hu_eq : (⟨(fR1 (u, w)).1 / v, Nat.div_lt_of_lt_mul hjv⟩ : Fin v) = u := Fin.ext hdiv
    have hw_eq : (⟨(fR1 (u, w)).1 % v, Nat.mod_lt _ hv_pos⟩ : Fin v) = w := Fin.ext hmod
    rw [cliqueToBalancedBicliqueCore_graph, dite_eq_left hjv]
    dsimp only
    split_ifs with hcond hlt_i
    · rcases Finset.mem_union.mp hi with hi1 | hi2
      · rcases Finset.mem_map.mp hi1 with ⟨x, hxA, rfl⟩
        have hxs : x ∉ s := Finset.mem_compl.mp hxA
        have hxu : x.1 ≠ (fR1 (u, w)).1 / v := by
          rw [hdiv]; exact fun h ↦ hxs (Fin.ext h ▸ hu)
        have hxw : x.1 ≠ (fR1 (u, w)).1 % v := by
          rw [hmod]; exact fun h ↦ hxs (Fin.ext h ▸ hw)
        rw [fL1_val, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨hxu, hxw⟩
      · rcases Finset.mem_map.mp hi2 with ⟨p, _, rfl⟩
        rw [fL2_val] at hlt_i; omega
    · rfl
    · exfalso; apply hcond
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hu_eq, hw_eq, hdiv, hmod]
      exact ⟨hlt, hadj⟩
  · rcases Finset.mem_map.mp hj2 with ⟨q, _, rfl⟩
    have hnot : ¬ (fR2 q).1 < v * v := by rw [fR2_val]; omega
    rw [cliqueToBalancedBicliqueCore_graph, dite_eq_right hnot]

/-- Faithfulness of Johnson's reduction: `cliqueToBalancedBiclique I ∈ balancedBicliqueLanguage`
if and only if `I ∈ Computability.cliqueLanguage`. -/
theorem cliqueToBalancedBiclique_mem_iff (I : CliqueInstance) :
    cliqueToBalancedBiclique I ∈ balancedBicliqueLanguage ↔ I ∈ cliqueLanguage := by
  dsimp only [cliqueToBalancedBiclique]
  by_cases h1 : I.2 ≤ 1 ∧ I.2 ≤ I.1.1
  · simp only [h1.1, h1.2, decide_true, Bool.and_self, ↓reduceIte]
    refine ⟨fun _ ↦ ?_, fun _ ↦ yesWitnessBalancedBiclique_mem⟩
    rcases (by omega : I.2 = 0 ∨ I.2 = 1) with hk0 | hk1
    · rcases I with ⟨G, k⟩; dsimp only at hk0; subst hk0; exact zero_mem_cliqueLanguage G
    · rw [mem_cliqueLanguage_iff]; exact ⟨{⟨0, by omega⟩}, by simp [hk1]⟩
  · have hb1 : (decide (I.2 ≤ 1) && decide (I.2 ≤ I.1.1)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; tauto
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : I.1.1 < I.2
    · simp only [h2, decide_true, ↓reduceIte]
      refine ⟨fun h ↦ (noWitnessBalancedBiclique_not_mem h).elim, fun h ↦ ?_⟩
      rcases h with ⟨s, hs⟩
      have hle : #s ≤ I.1.1 := (Finset.card_le_univ s).trans (by simp)
      have := hs.card_eq; omega
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases I with ⟨⟨v, Γ⟩, k⟩
      dsimp only at h1 h2
      exact ⟨clique_of_core_mem (by omega) (by omega), core_mem_of_clique (by omega) (by omega)⟩

private lemma computableInPolyTime_cliqueToBalancedBicliqueCore :
    ComputableInPolyTime encodeClique encodeBalancedBiclique cliqueToBalancedBicliqueCore := by
  let enc := encodeClique
  let enc2 := encodeProdList (encodeProdList enc unaryUnit) unaryUnit
  have hv := computableInPolyTime_numVertices_clique
  have hk := computableInPolyTime_target_clique
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun I : CliqueInstance ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_clique.comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hch : ComputableInPolyTime enc unaryUnit (fun I : CliqueInstance ↦ I.2.choose 2) :=
    (pdiv (pmul hk (psub hk (pconst 1))) (pconst 2)).of_eq fun I ↦ (Nat.choose_two_right I.2).symm
  have hm := padd hv hch
  have hn := padd (pmul hv hv) (psub hv hk)
  have ht := padd (psub hv hk) hch
  have hv2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.1) := (pfst.comp pfst).comp hv
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1) := (pfst.comp pfst).comp hbits
  have hi2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
  have hu2 := pdiv hj2 hv2
  have hw2 := pmod hj2 hv2
  have hvalid2 := (plt hu2 hw2).and (pgetD hbits2 (padd (pmul hu2 hv2) hw2))
  have hinc2 := ComputableInPolyTime.ite (plt hi2 hv2)
    ((peq hi2 hu2).not.and (peq hi2 hw2).not) (pconst true)
  have hentry2 := ComputableInPolyTime.ite (plt hj2 (pmul hv2 hv2))
    (ComputableInPolyTime.ite hvalid2 hinc2 (pconst false)) (pconst true)
  have hflat := hm.build_flatMap_bool ((pfst.comp hn).build_bool_list hentry2)
  have hflat_eq : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun I ↦ (List.finRange (cliqueToBalancedBicliqueCore I).numLeft).flatMap fun i ↦
        (List.finRange (cliqueToBalancedBicliqueCore I).numRight).map fun j ↦
          (cliqueToBalancedBicliqueCore I).graph i j) := by
    refine hflat.of_eq fun I ↦ ?_
    symm
    refine flatMap_finRange_eq_range _ _ _ fun i ↦ map_finRange_eq_range _ _ _ fun j ↦ ?_
    rw [cliqueToBalancedBicliqueCore_graph]
    by_cases hjv : j.1 < I.1.1 * I.1.1
    · have hv_pos : 0 < I.1.1 := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hjv)
      let u : Fin I.1.1 := ⟨j.1 / I.1.1, Nat.div_lt_of_lt_mul hjv⟩
      let w : Fin I.1.1 := ⟨j.1 % I.1.1, Nat.mod_lt j.1 hv_pos⟩
      have hbit := encodeFinGraph_getD_entry I.1 u w
      change (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + w.1) false = _ at hbit
      rw [dite_eq_left hjv]
      simp only [hjv, decide_true, ↓reduceIte, u, w] at hbit ⊢
      rw [hbit]
      simp only [decide_eq_true_eq, decide_not]
    · rw [dite_eq_right hjv]
      simp [hjv]
  have hframed : ComputableInPolyTime enc encodeFramedBoolLists
      (fun I ↦ bbFields (cliqueToBalancedBicliqueCore I)) :=
    pfcons (prepl hm (pconst true))
      (pfcons (prepl hn (pconst true))
        (pfcons (prepl ht (pconst true))
          (pfcons hflat_eq (pconst []))))
  rcases computableInPolyTime_iff.mp hframed with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

/-- `cliqueToBalancedBiclique` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToBalancedBiclique :
    ComputableInPolyTime encodeClique encodeBalancedBiclique cliqueToBalancedBiclique := by
  have hv := computableInPolyTime_numVertices_clique
  have hk := computableInPolyTime_target_clique
  exact ComputableInPolyTime.ite ((ple hk (pconst 1)).and (ple hk hv))
    (pconst yesWitnessBalancedBiclique)
    (ComputableInPolyTime.ite (plt hv hk) (pconst noWitnessBalancedBiclique)
      computableInPolyTime_cliqueToBalancedBicliqueCore)

/-- Polynomial-time many-one reduction from `Computability.cliqueLanguage` to
`balancedBicliqueLanguage` (`[Joh87]`, Section 3, line 71). -/
theorem polyTimeManyOneReducible_clique_balancedBiclique :
    PolyTimeManyOneReducible encodeClique encodeBalancedBiclique
      cliqueLanguage balancedBicliqueLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨cliqueToBalancedBiclique, computableInPolyTime_cliqueToBalancedBiclique,
      fun I ↦ (cliqueToBalancedBiclique_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `Computability.threeSATLanguage` to
`balancedBicliqueLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_balancedBiclique :
    PolyTimeManyOneReducible encodeThreeSAT encodeBalancedBiclique
      threeSATLanguage balancedBicliqueLanguage :=
  (polyTimeManyOneReducible_threeSAT_independentSet.trans
    polyTimeManyOneReducible_independentSet_clique).trans
      polyTimeManyOneReducible_clique_balancedBiclique

/-- **BALANCED BICLIQUE** is unconditionally $\mathrm{NP}$-hard (`[Joh87]`, Section 3, line 71). -/
theorem balancedBicliqueLanguage_isNPHard :
    IsNPHard encodeBalancedBiclique balancedBicliqueLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_balancedBiclique

/-- **BALANCED BICLIQUE** is unconditionally $\mathrm{NP}$-complete
(`[Joh87]`, Section 3, line 71). -/
theorem balancedBicliqueLanguage_isNPComplete :
    IsNPComplete encodeBalancedBiclique balancedBicliqueLanguage :=
  IsNPComplete.of_threeSAT_reducible balancedBicliqueLanguage_inNP
    polyTimeManyOneReducible_threeSAT_balancedBiclique

end Papers.arxiv_2103_08742
