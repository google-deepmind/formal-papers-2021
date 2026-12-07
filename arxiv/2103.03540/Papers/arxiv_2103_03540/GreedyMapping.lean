module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seong-Joon Park, Yongwoo Lee, Jong-Seon No,
   "Iterative DNA Coding Scheme With GC Balance and Run-Length Constraints Using a Greedy
   Algorithm", arXiv:2103.03540 (v3), https://arxiv.org/abs/2103.03540, DOI:
   https://doi.org/10.23919/JCN.2022.000008. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03540.Preliminaries
public import PaperLib.Combinatorics.Words.GrayCode
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy 48-ary Gray-Code Mapping, High-Density & Block Mappings, and Information Density

This module formalizes the greedy 48-ary mapping table, 6-bit Gray code, both $M$-ary mapping
methods, and the information density analysis of Seong-Joon Park, Yongwoo Lee, and Jong-Seon No,
*"Iterative DNA Coding Scheme With GC Balance and Run-Length Constraints Using a Greedy Algorithm"*
(`arXiv:2103.03540v3`), covering Section III-B.1 (Tables 2 and 3), Section III-B.2 (Equation (1)),
Section III-B.3, Section III-C (base balance of Table 3), and Section IV-B (Table 5):

1. **Table 3 greedy 48-ary mapping and 11-bit block encoding (Section III-B.1 and III-B.3)**:
   - The explicit 48-ary symbol-to-trinucleotide bijection `greedyDNAMap : Symbol48 → (Fin 3 →
     Nucleotide)` from Table 3 onto $\mathbf{X}_2$ (`runLengthBlockSet 3 1`).
   - The 11-bit block-to-symbol-pair map `block11ToSymbolPair : Fin 2048 → Symbol48 × Symbol48`
     (mapping $0, \dots, 2047$ to $(0, 0), \dots, (42, 31)$) and the induced 6-nt block map
     `block11ToDNA6 : Fin 2048 → (Fin 6 → Nucleotide)`, together with injectivity and maximum
     run-length $m = 3$ preservation across arbitrary block sequences.
2. **6-bit Gray code of 48-ary symbols (Section III-B.1, Table 2)**:
   - The 6-bit binary encoding `symbolToBits : Symbol48 → (Fin 6 → Bool)` and the 48-ary Gray code
     sequence `grayCodeOrder : Fin 48 → Symbol48` from Table 2, proved bijective on `Symbol48`,
     with adjacent and cyclic Hamming distance $1$, and certified directly via the canonical
     `PaperLib.Combinatorics.Words.GrayCode` carrier `List.IsCyclicGrayCode`.
3. **Exact quaternary base balance of Table 3 (Section III-B.1 and Section III-C)**:
   - Across all $48$ trinucleotide blocks in `greedyDNAMap`, each of $A, C, G, T$ occurs exactly
     $36$ times (`sum_count_nucleotide_greedyDNAMap`), the total GC count is $72 / 144$, and the
     concatenation of all $48$ blocks has exact GC balance ratio $1 / 2$.
4. **First mapping method (high information density, Section III-B.2) and Equation (1)**:
   - Base-$M$ conversion (`natToBaseM`, `baseMToNat`) for $M = 3 \cdot 4^{m-1}$, whole-sequence
     $M$-ary DNA encoding into $\mathbf{X}_i$ blocks (`encodeWholeBaseM`, `decodeWholeBaseM`),
     preserving maximum run-length $m$ and exact round-trip decoding.
   - **Equation (1)** (`idealInfoDensity_eq`):
     $$\frac{\log_2(3 \cdot 4^{m-1})}{m} = 2 - \frac{1}{m}(2 - \log_2 3),$$
     strict monotonicity in $m$, convergence to $2$ bits/nt as $m \to \infty$
     (`tendsto_idealInfoDensity_atTop`), verified numerical values $1.8617$ bits/nt ($m = 3$),
     $1.8962$ bits/nt ($m = 4$), and $94\%$ coding efficiency relative to capacity $1.9824$ bits/nt,
     comparison with `practicalBlockInfoDensity = 11 / 6`, and the Table 5 text benchmark densities
     $4.48$ and $4.39$ bits/nt.

## Main declarations

- `Papers.arxiv_2103_03540.Symbol48`, `Papers.arxiv_2103_03540.greedyDNAMap`,
  `Papers.arxiv_2103_03540.image_greedyDNAMap_eq_runLengthBlockSet`,
  `Papers.arxiv_2103_03540.block11ToSymbolPair`, `Papers.arxiv_2103_03540.block11ToDNA6`,
  `Papers.arxiv_2103_03540.satisfiesMaxRunLength_three_block11ToDNA6`
- `Papers.arxiv_2103_03540.symbolToBits`, `Papers.arxiv_2103_03540.grayCodeOrder`,
  `Papers.arxiv_2103_03540.grayCodeOrder_bijective`,
  `Papers.arxiv_2103_03540.hammingDist_grayCodeOrder_adjacent`,
  `Papers.arxiv_2103_03540.grayCodeOrder_isCyclicGrayCode`
- `Papers.arxiv_2103_03540.sum_count_nucleotide_greedyDNAMap`,
  `Papers.arxiv_2103_03540.sum_tupleGCCount_greedyDNAMap`,
  `Papers.arxiv_2103_03540.gcBalanceRatio_concatBlocks_allSymbol48`
- `Papers.arxiv_2103_03540.mArySize`, `Papers.arxiv_2103_03540.natToBaseM`,
  `Papers.arxiv_2103_03540.baseMToNat`, `Papers.arxiv_2103_03540.baseMToNat_natToBaseM`,
  `Papers.arxiv_2103_03540.idealInfoDensity`, `Papers.arxiv_2103_03540.idealInfoDensity_eq`,
  `Papers.arxiv_2103_03540.tendsto_idealInfoDensity_atTop`,
  `Papers.arxiv_2103_03540.abs_idealInfoDensity_three_sub`,
  `Papers.arxiv_2103_03540.abs_idealInfoDensity_four_sub`,
  `Papers.arxiv_2103_03540.seededIdealInfoDensity200`,
  `Papers.arxiv_2103_03540.abs_seededIdealInfoDensity200_sub`,
  `Papers.arxiv_2103_03540.practicalBlockInfoDensity`,
  `Papers.arxiv_2103_03540.practicalBlockInfoDensity_lt_idealInfoDensity_three`

## Source correspondence

- `arXiv:2103.03540v3`, Abstract (`main.tex:513`) and Section I — `seededIdealInfoDensity200`,
  `abs_seededIdealInfoDensity200_sub`.
- `arXiv:2103.03540v3`, Section III-B.1, Table 3 (`main.tex:744–769`) and
  Section III-B.3 (`main.tex:807`) — `Symbol48`, `greedyDNAMap`,
  `greedyDNAMap_injective`, `image_greedyDNAMap_eq_runLengthBlockSet`,
  `satisfiesMaxRunLength_three_map_greedyDNAMap`, `block11ToSymbolPair`, `block11ToDNA6`,
  `satisfiesMaxRunLength_three_block11ToDNA6`.
- `arXiv:2103.03540v3`, Section III-B.1 (`main.tex:672–738`), Table 2 (`main.tex:712–738`),
  and `main.tex:774` — `symbolToBits`, `grayCodeOrder`, `grayCodeOrder_bijective`,
  `hammingDist_grayCodeOrder_adjacent`, `hammingDist_grayCodeOrder_cyclic`,
  `grayCodeOrder_isCyclicGrayCode`.
- `arXiv:2103.03540v3`, Section III-C (`main.tex:852`) —
  `sum_count_nucleotide_greedyDNAMap`, `sum_tupleGCCount_greedyDNAMap`,
  `gcBalanceRatio_concatBlocks_allSymbol48`, `isGCBalanced_concatBlocks_allSymbol48`.
- `arXiv:2103.03540v3`, Section III-B.2 (`main.tex:794–804`) and Equation (1) (`main.tex:800`) —
  `mArySize`, `natToBaseM`, `baseMToNat`, `baseMToNat_natToBaseM`,
  `idealInfoDensity`, `idealInfoDensity_eq`, `idealInfoDensity_lt_two`,
  `idealInfoDensity_strictMonoOn`, `tendsto_idealInfoDensity_atTop`,
  `abs_idealInfoDensity_three_sub`, `abs_idealInfoDensity_four_sub`,
  `abs_codingEfficiency_three_sub`.
- `arXiv:2103.03540v3`, Section III-B.3 (`main.tex:805–808`) and
  Section IV-B (`main.tex:1001` and Table 5 `main.tex:927–940`) — `practicalBlockInfoDensity`,
  `practicalBlockInfoDensity_lt_idealInfoDensity_three`, `textFileMethod1InfoDensity`,
  `textFileMethod1InfoDensity_eq`, `textFileMethod2InfoDensity`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_03540

open scoped BigOperators Matrix

/-! ## Section III-B.1 & III-B.3: Table 3 Greedy 48-ary Mapping and 11-Bit Block Encoding -/

/-- The 48-ary symbol alphabet $\{0, 1, \dots, 47\}$. -/
abbrev Symbol48 : Type := Fin 48

/-- The greedy 48-ary symbol-to-trinucleotide mapping ($A = 0, C = 1, G = 2, T = 3$) from
Table 3 (`main.tex:744–769`). -/
@[expose] def greedyDNAMap (s : Symbol48) : Fin 3 → Nucleotide :=
  match s.val with
  | 0  => ![0, 0, 1] -- AAC
  | 1  => ![0, 0, 3] -- AAT
  | 2  => ![3, 0, 3] -- TAT
  | 3  => ![2, 0, 3] -- GAT
  | 4  => ![0, 2, 1] -- AGC
  | 5  => ![0, 2, 3] -- AGT
  | 6  => ![3, 2, 3] -- TGT
  | 7  => ![1, 2, 3] -- CGT
  | 8  => ![2, 0, 2] -- GAG
  | 9  => ![0, 1, 3] -- ACT
  | 10 => ![0, 1, 0] -- ACA
  | 11 => ![0, 1, 2] -- ACG
  | 12 => ![0, 3, 1] -- ATC
  | 13 => ![0, 3, 0] -- ATA
  | 14 => ![2, 1, 0] -- GCA
  | 15 => ![2, 3, 0] -- GTA
  | 16 => ![3, 0, 2] -- TAG
  | 17 => ![3, 1, 2] -- TCG
  | 18 => ![3, 3, 0] -- TTA
  | 19 => ![3, 1, 0] -- TCA
  | 20 => ![1, 0, 1] -- CAC
  | 21 => ![3, 0, 1] -- TAC
  | 22 => ![3, 3, 1] -- TTC
  | 23 => ![3, 2, 1] -- TGC
  | 24 => ![0, 0, 2] -- AAG
  | 25 => ![2, 1, 3] -- GCT
  | 26 => ![1, 1, 3] -- CCT
  | 27 => ![3, 1, 3] -- TCT
  | 28 => ![1, 0, 3] -- CAT
  | 29 => ![1, 0, 2] -- CAG
  | 30 => ![1, 1, 0] -- CCA
  | 31 => ![1, 1, 2] -- CCG
  | 32 => ![2, 1, 2] -- GCG
  | 33 => ![2, 2, 3] -- GGT
  | 34 => ![2, 0, 1] -- GAC
  | 35 => ![2, 2, 1] -- GGC
  | 36 => ![3, 2, 0] -- TGA
  | 37 => ![1, 2, 1] -- CGC
  | 38 => ![2, 3, 1] -- GTC
  | 39 => ![1, 3, 1] -- CTC
  | 40 => ![2, 3, 2] -- GTG
  | 41 => ![1, 3, 2] -- CTG
  | 42 => ![0, 3, 2] -- ATG
  | 43 => ![3, 3, 2] -- TTG
  | 44 => ![2, 2, 0] -- GGA
  | 45 => ![1, 3, 0] -- CTA
  | 46 => ![0, 2, 0] -- AGA
  | _  => ![1, 2, 0] -- CGA (47)

/-- Every 3-nt block in the image of `greedyDNAMap` belongs to `runLengthBlockSet 3 1` (its last
two nucleotides are distinct). -/
lemma greedyDNAMap_mem_runLengthBlockSet (s : Symbol48) :
    greedyDNAMap s ∈ runLengthBlockSet 3 1 := by
  revert s; decide

/-- The greedy 48-ary mapping `greedyDNAMap` is injective on `Symbol48`. -/
lemma greedyDNAMap_injective : Function.Injective greedyDNAMap := by
  decide

/-- The image of `greedyDNAMap` is the entire 48-element constrained block set
`runLengthBlockSet 3 1`. -/
theorem image_greedyDNAMap_eq_runLengthBlockSet :
    Finset.univ.image greedyDNAMap = runLengthBlockSet 3 1 := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · exact Finset.image_subset_iff.mpr fun s _ ↦ greedyDNAMap_mem_runLengthBlockSet s
  · rw [Finset.card_image_of_injective _ greedyDNAMap_injective,
      card_runLengthBlockSet (by decide : 1 + 1 < 3)]
    decide

/-- Any sequence of 48-ary symbols mapped through `greedyDNAMap` and concatenated satisfies the
maximum run-length constraint $m = 3$. -/
theorem satisfiesMaxRunLength_three_map_greedyDNAMap (syms : List Symbol48) :
    SatisfiesMaxRunLength 3 (concatBlocks (syms.map greedyDNAMap)) := by
  refine satisfiesMaxRunLength_concatBlocks_of_mem_runLengthBlockSet (i := 1) ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
  exact greedyDNAMap_mem_runLengthBlockSet s

/-- Conversion of an 11-bit block value `v : Fin 2048` into a pair of 48-ary symbols
$(q, r) \in \{0, \dots, 47\}^2$ via base-48 division and remainder ($v = 48 q + r$). -/
@[expose] def block11ToSymbolPair (v : Fin 2048) : Symbol48 × Symbol48 :=
  (⟨v.val / 48, by omega⟩, ⟨v.val % 48, by omega⟩)

lemma block11ToSymbolPair_def (v : Fin 2048) :
    block11ToSymbolPair v = (⟨v.val / 48, by omega⟩, ⟨v.val % 48, by omega⟩) := rfl

/-- The minimum 11-bit value $0$ maps to symbol pair $(0, 0)$. -/
@[simp, grind =] lemma block11ToSymbolPair_zero :
    block11ToSymbolPair 0 = (0, 0) := rfl

/-- The maximum 11-bit value $2047 = 42 \cdot 48 + 31$ maps to symbol pair $(42, 31)$. -/
lemma block11ToSymbolPair_last :
    block11ToSymbolPair ⟨2047, by decide⟩ = (⟨42, by decide⟩, ⟨31, by decide⟩) := rfl

/-- Base-48 reconstruction identity for `block11ToSymbolPair`. -/
lemma block11ToSymbolPair_reconstruct (v : Fin 2048) :
    48 * (block11ToSymbolPair v).1.val + (block11ToSymbolPair v).2.val = v.val :=
  Nat.div_add_mod v.val 48

/-- The 11-bit block-to-symbol-pair conversion `block11ToSymbolPair` is injective. -/
lemma block11ToSymbolPair_injective : Function.Injective block11ToSymbolPair := by
  intro u v h
  have h₁ : (block11ToSymbolPair u).1.val = (block11ToSymbolPair v).1.val := by rw [h]
  have h₂ : (block11ToSymbolPair u).2.val = (block11ToSymbolPair v).2.val := by rw [h]
  ext
  rw [← block11ToSymbolPair_reconstruct u, ← block11ToSymbolPair_reconstruct v, h₁, h₂]

/-- The 6-nt DNA sequence assigned to an 11-bit block `v : Fin 2048` by mapping its two 48-ary
symbols through `greedyDNAMap` and concatenating the two 3-nt blocks. -/
@[expose] def block11ToDNA6 (v : Fin 2048) : Fin 6 → Nucleotide :=
  fun j ↦
    if h : j.val < 3 then
      greedyDNAMap (block11ToSymbolPair v).1 ⟨j.val, h⟩
    else
      greedyDNAMap (block11ToSymbolPair v).2 ⟨j.val - 3, by omega⟩

lemma block11ToDNA6_def (v : Fin 2048) (j : Fin 6) :
    block11ToDNA6 v j =
      if h : j.val < 3 then
        greedyDNAMap (block11ToSymbolPair v).1 ⟨j.val, h⟩
      else
        greedyDNAMap (block11ToSymbolPair v).2 ⟨j.val - 3, by omega⟩ := rfl

/-- Converting `block11ToDNA6 v` to a list equals the concatenation of the two 3-nt lists produced
by `greedyDNAMap` on the two 48-ary symbols of `v`. -/
lemma listOfFn_block11ToDNA6 (v : Fin 2048) :
    List.ofFn (block11ToDNA6 v) =
      List.ofFn (greedyDNAMap (block11ToSymbolPair v).1) ++
        List.ofFn (greedyDNAMap (block11ToSymbolPair v).2) := by
  rfl

/-- The 11-bit block-to-6-nt DNA mapping `block11ToDNA6` is injective. -/
lemma block11ToDNA6_injective : Function.Injective block11ToDNA6 := by
  intro u v h
  have h1 : (block11ToSymbolPair u).1 = (block11ToSymbolPair v).1 := by
    apply greedyDNAMap_injective
    funext ⟨j, hj⟩
    have hj6 := congrFun h ⟨j, by omega⟩
    dsimp [block11ToDNA6] at hj6
    simpa [hj] using hj6
  have h2 : (block11ToSymbolPair u).2 = (block11ToSymbolPair v).2 := by
    apply greedyDNAMap_injective
    funext ⟨j, hj⟩
    have hj6 := congrFun h ⟨j + 3, by omega⟩
    dsimp [block11ToDNA6] at hj6
    have hnot : ¬ (j + 3 < 3) := by omega
    simpa [hnot] using hj6
  exact block11ToSymbolPair_injective (Prod.ext h1 h2)

/-- Concatenating 6-nt blocks from `vs.map block11ToDNA6` coincides with concatenating the 3-nt
blocks of the flattened pair list mapped through `greedyDNAMap`. -/
lemma concatBlocks_map_block11ToDNA6 (vs : List (Fin 2048)) :
    concatBlocks (vs.map block11ToDNA6) =
      concatBlocks
        ((vs.flatMap fun v ↦ [(block11ToSymbolPair v).1, (block11ToSymbolPair v).2]).map
          greedyDNAMap) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, concatBlocks_cons, List.flatMap_cons, List.cons_append,
      List.nil_append]
    rw [listOfFn_block11ToDNA6, ih, List.append_assoc]

/-- Any DNA strand obtained by partitioning a binary sequence into 11-bit blocks, mapping each
block to two 48-ary symbols and then to 6 nucleotides via `greedyDNAMap`, satisfies the maximum
run-length constraint $m = 3$. -/
theorem satisfiesMaxRunLength_three_block11ToDNA6 (vs : List (Fin 2048)) :
    SatisfiesMaxRunLength 3 (concatBlocks (vs.map block11ToDNA6)) := by
  rw [concatBlocks_map_block11ToDNA6]
  exact satisfiesMaxRunLength_three_map_greedyDNAMap _

/-! ## Section III-B.1: 6-Bit Binary Representation and Gray Code of 48-ary Symbols (Table 2) -/

/-- The 6-bit binary representation of a 48-ary symbol `s : Symbol48` (from `000000` for `0` to
`101111` for `47`), ordered from most-significant bit `i = 0` ($2^5$) to least-significant bit
`i = 5` ($2^0$). -/
@[expose] def symbolToBits (s : Symbol48) : Fin 6 → Bool :=
  fun i ↦ s.val.testBit (5 - i.val)

lemma symbolToBits_def (s : Symbol48) :
    symbolToBits s = fun i ↦ s.val.testBit (5 - i.val) := rfl

@[simp, grind =] lemma symbolToBits_apply (s : Symbol48) (i : Fin 6) :
    symbolToBits s i = s.val.testBit (5 - i.val) := rfl

/-- Symbol `0` has 6-bit binary representation `000000`. -/
@[simp, grind =] lemma symbolToBits_zero :
    symbolToBits 0 = ![false, false, false, false, false, false] := by
  decide

/-- Symbol `47` has 6-bit binary representation `101111`. -/
lemma symbolToBits_last :
    symbolToBits ⟨47, by decide⟩ = ![true, false, true, true, true, true] := by
  decide

/-- The 6-bit binary representation `symbolToBits` is injective on `Symbol48`. -/
lemma symbolToBits_injective : Function.Injective symbolToBits := by
  decide

@[simp, grind =] lemma symbolToBits_eq_iff {s₁ s₂ : Symbol48} :
    symbolToBits s₁ = symbolToBits s₂ ↔ s₁ = s₂ :=
  symbolToBits_injective.eq_iff

/-- Two 48-ary symbols have zero 6-bit Hamming distance if and only if they are equal. -/
lemma hammingDist_symbolToBits_eq_zero_iff {s₁ s₂ : Symbol48} :
    hammingDist (symbolToBits s₁) (symbolToBits s₂) = 0 ↔ s₁ = s₂ := by
  simp

/-- The 48-ary Gray code ordering of symbols $0, \dots, 47$ from Table 2 (`main.tex:712–738`),
listing the three 16-row columns in order. -/
@[expose] def grayCodeOrder : Fin 48 → Symbol48 :=
  ![0, 1, 3, 2, 6, 7, 5, 4, 12, 13, 15, 14, 10, 11, 9, 25,
    27, 26, 30, 31, 29, 28, 20, 21, 23, 22, 18, 19, 17, 16, 24, 8,
    40, 42, 43, 41, 45, 47, 46, 44, 36, 37, 39, 38, 34, 35, 33, 32]

@[simp, grind =] lemma grayCodeOrder_zero : grayCodeOrder 0 = 0 := rfl

@[simp, grind =] lemma grayCodeOrder_last :
    grayCodeOrder ⟨47, by decide⟩ = ⟨32, by decide⟩ := rfl

/-- The 48-ary Gray code ordering `grayCodeOrder` is injective. -/
lemma grayCodeOrder_injective : Function.Injective grayCodeOrder := by
  decide

/-- The 48-ary Gray code ordering `grayCodeOrder` is surjective onto `Symbol48`. -/
lemma grayCodeOrder_surjective : Function.Surjective grayCodeOrder :=
  Finite.surjective_of_injective grayCodeOrder_injective

/-- The 48-ary Gray code ordering `grayCodeOrder` is a bijection on `Symbol48`. -/
theorem grayCodeOrder_bijective : Function.Bijective grayCodeOrder :=
  ⟨grayCodeOrder_injective, grayCodeOrder_surjective⟩

/-- Every adjacent pair of 48-ary symbols in the Gray code sequence `grayCodeOrder` differs in
exactly one bit of its 6-bit binary representation. -/
theorem hammingDist_grayCodeOrder_adjacent (k : Fin 47) :
    hammingDist (symbolToBits (grayCodeOrder k.castSucc))
      (symbolToBits (grayCodeOrder k.succ)) = 1 := by
  revert k; decide

/-- The last symbol (`32`, binary `100000`) and the first symbol (`0`, binary `000000`) of
`grayCodeOrder` also differ in exactly one bit, so `grayCodeOrder` forms a cyclic 6-bit Gray code
on the 48 symbols. -/
theorem hammingDist_grayCodeOrder_cyclic :
    hammingDist (symbolToBits (grayCodeOrder ⟨47, by decide⟩))
      (symbolToBits (grayCodeOrder 0)) = 1 := by
  decide

/-- The 48-word list of 6-bit binary codewords in Table 2 order. -/
def grayCodeBitList : List (List Bool) :=
  List.ofFn fun k : Fin 48 ↦ List.ofFn (symbolToBits (grayCodeOrder k))

/-- Table 2 (`grayCodeBitList`) is a cyclic Gray code in the canonical sense of
`PaperLib.Combinatorics.Words.GrayCode` (`PaperLib.List.IsCyclicGrayCode`). -/
theorem grayCodeOrder_isCyclicGrayCode : PaperLib.List.IsCyclicGrayCode grayCodeBitList := by
  decide

/-- Table 2 (`grayCodeBitList`) is a Gray code (`PaperLib.List.IsGrayCode`). -/
theorem grayCodeOrder_isGrayCode : PaperLib.List.IsGrayCode grayCodeBitList :=
  grayCodeOrder_isCyclicGrayCode.isGrayCode

/-- The greedy sequence of 48 trinucleotide blocks in the Gray code table order (starting from
`AAC` at index `0` and ending at `GCG` at index `47`). -/
def greedyDNAOrder (k : Fin 48) : Fin 3 → Nucleotide :=
  greedyDNAMap (grayCodeOrder k)

lemma greedyDNAOrder_def (k : Fin 48) :
    greedyDNAOrder k = greedyDNAMap (grayCodeOrder k) := by rfl

@[simp, grind =] lemma greedyDNAOrder_zero :
    greedyDNAOrder 0 = ![nucleotideA, nucleotideA, nucleotideC] := by rfl

@[simp, grind =] lemma greedyDNAOrder_one :
    greedyDNAOrder 1 = ![nucleotideA, nucleotideA, nucleotideT] := by rfl

/-- The ordered sequence `greedyDNAOrder` is injective on `Fin 48`. -/
lemma greedyDNAOrder_injective : Function.Injective greedyDNAOrder := by
  exact greedyDNAMap_injective.comp grayCodeOrder_injective

/-! ## Section III-B.1 & III-C: Quaternary Base Balance of the Greedy 48-ary Mapping Table -/

/-- Across all 48 trinucleotide blocks in `greedyDNAMap`, each of the four nucleotides
$A, C, G, T$ occurs exactly $36$ times ($36 \times 4 = 144 = 48 \times 3$). -/
theorem sum_count_nucleotide_greedyDNAMap (b : Nucleotide) :
    ∑ s : Symbol48, (List.ofFn (greedyDNAMap s)).count b = 36 := by
  revert b; decide

/-- Across all 48 trinucleotide blocks in `greedyDNAMap`, the total number of $G$ and $C$
nucleotides is $36 + 36 = 72$. -/
theorem sum_tupleGCCount_greedyDNAMap :
    ∑ s : Symbol48, tupleGCCount (greedyDNAMap s) = 72 := by
  decide

/-- The concatenation of all 48 trinucleotide blocks in `greedyDNAMap` has total length $144$. -/
@[grind =] lemma length_concatBlocks_allSymbol48 :
    (concatBlocks ((List.finRange 48).map greedyDNAMap)).length = 144 := by
  rw [length_concatBlocks, List.length_map, List.length_finRange]

/-- The GC count of a concatenation of length-$m$ blocks equals the sum of their individual
tuple GC counts. -/
lemma gcCount_concatBlocks {m : ℕ} (xs : List (Fin m → Nucleotide)) :
    gcCount (concatBlocks xs) = (xs.map tupleGCCount).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [concatBlocks_cons, gcCount_append, tupleGCCount_def, ih]

/-- The concatenation of all 48 trinucleotide blocks in `greedyDNAMap` has exact GC count $72$. -/
@[simp, grind =] lemma gcCount_concatBlocks_allSymbol48 :
    gcCount (concatBlocks ((List.finRange 48).map greedyDNAMap)) = 72 := by
  rw [gcCount_concatBlocks, List.map_map]
  exact sum_tupleGCCount_greedyDNAMap

/-- The concatenation of all 48 trinucleotide blocks in `greedyDNAMap` has exact GC balance ratio
$72 / 144 = 1 / 2$. -/
theorem gcBalanceRatio_concatBlocks_allSymbol48 :
    gcBalanceRatio (concatBlocks ((List.finRange 48).map greedyDNAMap)) = 1 / 2 := by
  rw [gcBalanceRatio_def, gcCount_concatBlocks_allSymbol48, length_concatBlocks_allSymbol48]
  norm_num

/-- The concatenation of all 48 trinucleotide blocks in `greedyDNAMap` satisfies the
$\alpha$-GC-balance constraint for every tolerance $\alpha \ge 0$. -/
theorem isGCBalanced_concatBlocks_allSymbol48 {α : ℝ} (hα : 0 ≤ α) :
    IsGCBalanced α (concatBlocks ((List.finRange 48).map greedyDNAMap)) := by
  rw [isGCBalanced_def, gcBalanceRatio_concatBlocks_allSymbol48]
  exact ⟨by linarith, by linarith⟩

/-- Under a uniform distribution over the 48 symbols in `Symbol48`, the expected trinucleotide
GC balance ratio is exactly $1 / 2$. -/
theorem avg_tupleGCBalanceRatio_greedyDNAMap :
    (∑ s : Symbol48, tupleGCBalanceRatio (greedyDNAMap s)) / 48 = 1 / 2 := by
  have hsum : (∑ s : Symbol48, (tupleGCCount (greedyDNAMap s) : ℝ)) = 72 := by
    exact_mod_cast sum_tupleGCCount_greedyDNAMap
  have hdiv :
      (∑ s : Symbol48, tupleGCBalanceRatio (greedyDNAMap s)) =
        (∑ s : Symbol48, (tupleGCCount (greedyDNAMap s) : ℝ)) * (3 : ℝ)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [tupleGCBalanceRatio_def, div_eq_mul_inv]
  rw [hdiv, hsum]
  norm_num

/-! ## Section III-B.2: First Mapping Method (Whole-Sequence $M$-ary Conversion) & Equation (1) -/

/-- The $M$-ary symbol alphabet size $M = 3 \cdot 4^{m-1}$ for maximum run-length constraint $m$. -/
@[expose] def mArySize (m : ℕ) : ℕ :=
  3 * 4 ^ (m - 1)

lemma mArySize_def (m : ℕ) : mArySize m = 3 * 4 ^ (m - 1) := rfl

lemma mArySize_pos (m : ℕ) : 0 < mArySize m := by
  unfold mArySize
  positivity

/-- For $m = 3$, the $M$-ary alphabet size is $M = 3 \cdot 4^2 = 48$. -/
@[simp, grind =] lemma mArySize_three : mArySize 3 = 48 := rfl

/-- For $m = 4$, the $M$-ary alphabet size is $M = 3 \cdot 4^3 = 192$. -/
@[simp, grind =] lemma mArySize_four : mArySize 4 = 192 := rfl

/-- For any transition index `i` with `i + 1 < m`, the cardinality of the run-length constrained
block set `runLengthBlockSet m i` equals `mArySize m`. -/
lemma card_runLengthBlockSet_eq_mArySize {m i : ℕ} (hi : i + 1 < m) :
    (runLengthBlockSet m i).card = mArySize m :=
  card_runLengthBlockSet hi

/-- Base-$M$ fixed-length encoding of a natural number `n` into `len` least-significant-first
$M$-ary digits (`Fin M`), implementing the whole-sequence base conversion of Section III-B.2. -/
@[expose] def natToBaseM (M : ℕ) (hM : 0 < M) : ℕ → ℕ → List (Fin M)
  | 0, _ => []
  | len + 1, n => ⟨n % M, Nat.mod_lt n hM⟩ :: natToBaseM M hM len (n / M)

/-- Reconstruction of a natural number from its least-significant-first base-$M$ digits. -/
@[expose] def baseMToNat (M : ℕ) : List (Fin M) → ℕ
  | [] => 0
  | d :: ds => d.val + M * baseMToNat M ds

@[simp, grind =] lemma length_natToBaseM (M : ℕ) (hM : 0 < M) (len n : ℕ) :
    (natToBaseM M hM len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih => simp [natToBaseM, ih]

/-- Exact round-trip inversion for Section III-B.2 whole-sequence base-$M$ conversion whenever
`n < M ^ len`. -/
theorem baseMToNat_natToBaseM (M : ℕ) (hM : 0 < M) (len n : ℕ) (hn : n < M ^ len) :
    baseMToNat M (natToBaseM M hM len n) = n := by
  induction len generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | succ len ih =>
    have hdiv : n / M < M ^ len := by
      rw [pow_succ'] at hn
      exact Nat.div_lt_of_lt_mul hn
    simp only [natToBaseM, baseMToNat, ih (n / M) hdiv]
    have hmod := Nat.div_add_mod n M
    omega

/-- Whole-sequence encoding of a natural number `n` (representing a binary message) via `len`
$M$-ary symbols ($M = 3 \cdot 4^{m-1}$) mapped into length-$m$ blocks by `blockMap`. -/
@[expose] def encodeWholeBaseM {m : ℕ} (blockMap : Fin (mArySize m) → (Fin m → Nucleotide))
    (len n : ℕ) : List Nucleotide :=
  concatBlocks ((natToBaseM (mArySize m) (mArySize_pos m) len n).map blockMap)

lemma encodeWholeBaseM_def {m : ℕ} (blockMap : Fin (mArySize m) → (Fin m → Nucleotide))
    (len n : ℕ) :
    encodeWholeBaseM blockMap len n =
      concatBlocks ((natToBaseM (mArySize m) (mArySize_pos m) len n).map blockMap) := rfl

/-- Any strand produced by the first mapping method (`encodeWholeBaseM`) using a block table valued
in `runLengthBlockSet m i` satisfies the maximum run-length constraint $m$. -/
theorem satisfiesMaxRunLength_encodeWholeBaseM {m i : ℕ}
    {blockMap : Fin (mArySize m) → (Fin m → Nucleotide)}
    (hmem : ∀ s, blockMap s ∈ runLengthBlockSet m i) (len n : ℕ) :
    SatisfiesMaxRunLength m (encodeWholeBaseM blockMap len n) := by
  refine satisfiesMaxRunLength_concatBlocks_of_mem_runLengthBlockSet (i := i) ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
  exact hmem s

/-- The information density (in bits/nt) of the high-density $M$-ary mapping method for maximum
run-length parameter $m$: $\log_2(3 \cdot 4^{m-1}) / m$. -/
noncomputable def idealInfoDensity (m : ℕ) : ℝ :=
  Real.logb 2 (3 * (4 : ℝ) ^ (m - 1)) / (m : ℝ)

lemma idealInfoDensity_def (m : ℕ) :
    idealInfoDensity m = Real.logb 2 (3 * (4 : ℝ) ^ (m - 1)) / (m : ℝ) := by rfl

private lemma logb_two_four_pow (k : ℕ) :
    Real.logb 2 ((4 : ℝ) ^ k) = 2 * (k : ℝ) := by
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  ring

/-- Equation (1) (`main.tex:798–801`): for every maximum run-length limit $m \ge 1$,
$$\frac{\log_2(3 \cdot 4^{m-1})}{m} = 2 - \frac{1}{m}(2 - \log_2 3).$$ -/
theorem idealInfoDensity_eq {m : ℕ} (hm : 1 ≤ m) :
    idealInfoDensity m = 2 - (1 / (m : ℝ)) * (2 - Real.logb 2 3) := by
  rw [idealInfoDensity_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have h4_ne : (4 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  rw [Real.logb_mul (by norm_num) h4_ne, logb_two_four_pow (m - 1), Nat.cast_sub hm,
    Nat.cast_one]
  field_simp [hm_ne]
  ring

/-- Tight rational enclosure of $\log_2 3$: $84 / 53 < \log_2 3 < 149 / 94$
(since $2^{84} < 3^{53}$ and $3^{94} < 2^{149}$). -/
lemma logb_two_three_bounds :
    (84 : ℝ) / 53 < Real.logb 2 3 ∧ Real.logb 2 3 < 149 / 94 := by
  constructor
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 53)]
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (84 : ℕ))
      (by norm_num : (2 : ℝ) ^ (84 : ℕ) < (3 : ℝ) ^ (53 : ℕ))
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    norm_num at hlog
    linarith
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 94)]
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < (3 : ℝ) ^ (94 : ℕ))
      (by norm_num : (3 : ℝ) ^ (94 : ℕ) < (2 : ℝ) ^ (149 : ℕ))
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    norm_num at hlog
    linarith

/-- Exact bounds on $\log_2 3$: $3 / 2 < \log_2 3 < 2$. -/
lemma three_div_two_lt_logb_two_three_and_lt_two :
    (3 : ℝ) / 2 < Real.logb 2 3 ∧ Real.logb 2 3 < 2 :=
  ⟨by linarith [logb_two_three_bounds.1], by linarith [logb_two_three_bounds.2]⟩

private lemma two_sub_logb_two_three_pos : 0 < 2 - Real.logb 2 3 := by
  linarith [three_div_two_lt_logb_two_three_and_lt_two.2]

private lemma two_sub_logb_two_three_lt_half : 2 - Real.logb 2 3 < 1 / 2 := by
  linarith [three_div_two_lt_logb_two_three_and_lt_two.1]

/-- For every $m \ge 1$, the mapping information density `idealInfoDensity m` is strictly bounded
above by the ideal quaternary limit of $2$ bits/nt. -/
theorem idealInfoDensity_lt_two {m : ℕ} (hm : 1 ≤ m) :
    idealInfoDensity m < 2 := by
  rw [idealInfoDensity_eq hm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (1 / (m : ℝ)) * (2 - Real.logb 2 3) :=
    mul_pos (one_div_pos.mpr hm_pos) two_sub_logb_two_three_pos
  linarith

/-- The mapping information density `idealInfoDensity m` is strictly increasing with respect to the
maximum run-length parameter $m \ge 1$. -/
theorem idealInfoDensity_strictMonoOn {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ < m₂) :
    idealInfoDensity m₁ < idealInfoDensity m₂ := by
  have hm₂ : 1 ≤ m₂ := by omega
  rw [idealInfoDensity_eq hm₁, idealInfoDensity_eq hm₂]
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr h
  have hdiv : 1 / (m₂ : ℝ) < 1 / (m₁ : ℝ) := one_div_lt_one_div_of_lt hm₁_pos hcast
  have hmul : (1 / (m₂ : ℝ)) * (2 - Real.logb 2 3) < (1 / (m₁ : ℝ)) * (2 - Real.logb 2 3) :=
    mul_lt_mul_of_pos_right hdiv two_sub_logb_two_three_pos
  linarith

/-- In particular, the mapping information density for $m = 3$ ($\approx 1.8617$ bits/nt) is
strictly less than that for $m = 4$ ($\approx 1.8962$ bits/nt). -/
lemma idealInfoDensity_three_lt_four :
    idealInfoDensity 3 < idealInfoDensity 4 :=
  idealInfoDensity_strictMonoOn (by decide) (by decide)

/-- Section III-B.2 (`main.tex:804`): for $m = 3$, the information density `idealInfoDensity 3`
matches $1.8617$ bits/nt to within $10^{-4}$. -/
theorem abs_idealInfoDensity_three_sub :
    |idealInfoDensity 3 - 18617 / 10000| < 1 / 10000 := by
  rw [idealInfoDensity_eq (by decide), abs_sub_lt_iff]
  have ⟨hlo, hhi⟩ := logb_two_three_bounds
  push_cast
  constructor <;> linarith

/-- Section III-B.2 (`main.tex:804`): for $m = 4$, the information density `idealInfoDensity 4`
matches $1.8962$ bits/nt to within $10^{-4}$. -/
theorem abs_idealInfoDensity_four_sub :
    |idealInfoDensity 4 - 18962 / 10000| < 1 / 10000 := by
  rw [idealInfoDensity_eq (by decide), abs_sub_lt_iff]
  have ⟨hlo, hhi⟩ := logb_two_three_bounds
  push_cast
  constructor <;> linarith

/-- Section III-B.2 (`main.tex:804`): for $m = 3$, dividing `idealInfoDensity 3` by the cited
run-length-3 capacity $1.9824$ bits/nt yields coding efficiency matching $94\%$ to within
$0.1\%$. -/
theorem abs_codingEfficiency_three_sub :
    |idealInfoDensity 3 / (19824 / 10000) - 94 / 100| < 1 / 1000 := by
  rw [idealInfoDensity_eq (by decide), abs_sub_lt_iff]
  have ⟨hlo, hhi⟩ := logb_two_three_bounds
  push_cast
  constructor <;> linarith

/-- Section I / Abstract (`main.tex:513`): information density for $m = 3$ and $\alpha = 0.05$ with
1-nt seed redundancy in a 200-nt strand, equal to $(199 / 200) \cdot \log_2(48) / 3 \approx 1.8523$
bits/nt. -/
noncomputable def seededIdealInfoDensity200 : ℝ :=
  (199 : ℝ) / 200 * idealInfoDensity 3

lemma seededIdealInfoDensity200_def :
    seededIdealInfoDensity200 = (199 : ℝ) / 200 * idealInfoDensity 3 := by
  rfl

/-- Section I / Abstract (`main.tex:513`): for $m = 3$ and $\alpha = 0.05$ with 1-nt seed
redundancy in a 200-nt strand, `seededIdealInfoDensity200` matches $1.8523$ bits/nt to within
$10^{-4}$. -/
theorem abs_seededIdealInfoDensity200_sub :
    |seededIdealInfoDensity200 - 18523 / 10000| < 1 / 10000 := by
  rw [seededIdealInfoDensity200_def, idealInfoDensity_eq (by decide), abs_sub_lt_iff]
  have ⟨hlo, hhi⟩ := logb_two_three_bounds
  push_cast
  constructor <;> linarith

/-- As the maximum run-length limit $m \to \infty$, the mapping information density
`idealInfoDensity m` converges to the ideal upper bound of $2$ bits/nt. -/
theorem tendsto_idealInfoDensity_atTop :
    Filter.Tendsto idealInfoDensity Filter.atTop (nhds 2) := by
  have h_inv : Filter.Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h_rhs :
      Filter.Tendsto (fun m : ℕ ↦ 2 - (1 / (m : ℝ)) * (2 - Real.logb 2 3))
        Filter.atTop (nhds 2) := by
    have h0 : (2 : ℝ) = 2 - 0 * (2 - Real.logb 2 3) := by ring
    conv in nhds 2 => rw [h0]
    exact tendsto_const_nhds.sub (h_inv.mul tendsto_const_nhds)
  refine h_rhs.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact (idealInfoDensity_eq hm).symm

/-- The information density (in bits/nt) of the error-propagation-robust 11-bit block mapping
method for $m = 3$, which maps 11 bits to two 48-ary symbols ($6$ nucleotides): $11 / 6 \approx
1.8333$ bits/nt. -/
def practicalBlockInfoDensity : ℚ :=
  11 / 6

lemma practicalBlockInfoDensity_def : practicalBlockInfoDensity = 11 / 6 := by rfl

/-- The 11-bit block mapping information density $11 / 6 \approx 1.8333$ bits/nt matches $1.8333$
to within $10^{-4}$. -/
lemma abs_practicalBlockInfoDensity_sub :
    |practicalBlockInfoDensity - 18333 / 10000| < 1 / 10000 := by
  rw [practicalBlockInfoDensity_def]
  norm_num

/-- The 11-bit block mapping information density $11 / 6$ bits/nt is strictly lower than the
high-density mapping information density `idealInfoDensity 3` for $m = 3$. -/
theorem practicalBlockInfoDensity_lt_idealInfoDensity_three :
    (practicalBlockInfoDensity : ℝ) < idealInfoDensity 3 := by
  rw [practicalBlockInfoDensity_def, idealInfoDensity_eq (by decide)]
  push_cast
  have h := two_sub_logb_two_three_lt_half
  linarith

/-- Raw bit length of the benchmark text file (*Where the Mind is Without Fear* by Rabindranath
Tagore, $490$ characters $\times 8$ bits $= 3920$ bits). -/
def textFileRawBits : ℕ := 3920

/-- Huffman-compressed bit length ($k = 16$) of the benchmark text file ($1618$ bits). -/
def textFileCompressedBits : ℕ := 1618

/-- Total nucleotide count of the encoded benchmark text file under the first mapping method with
redundancy indicator $r$ ($875 = 290 \cdot 3 + 5$ nucleotides). -/
def textFileMethod1Nucleotides : ℕ := 875

/-- End-to-end information density (in bits/nt) achieved on the 3920-bit benchmark text file by the
proposed encoding algorithm with $k = 16$ Huffman source coding and the first mapping method. -/
def textFileMethod1InfoDensity : ℚ :=
  (textFileRawBits : ℚ) / (textFileMethod1Nucleotides : ℚ)

/-- The end-to-end information density on the 3920-bit benchmark text file is
$3920 / 875 = 448 / 100 = 4.48$ bits/nt (Table 5, line 1001). -/
theorem textFileMethod1InfoDensity_eq :
    textFileMethod1InfoDensity = 448 / 100 := by
  unfold textFileMethod1InfoDensity textFileRawBits textFileMethod1Nucleotides
  norm_num

/-- Total nucleotide count of the encoded benchmark text file under the second mapping method
($296 \cdot 3 + 5 = 893$ nucleotides), giving $3920 / 893 \approx 4.39$ bits/nt (Table 5). -/
def textFileMethod2InfoDensity : ℚ :=
  (textFileRawBits : ℚ) / (893 : ℚ)

/-- The second mapping method's text benchmark information density matches $4.39$ bits/nt to
within $10^{-3}$. -/
theorem abs_textFileMethod2InfoDensity_sub :
    |textFileMethod2InfoDensity - 439 / 100| < 1 / 1000 := by
  unfold textFileMethod2InfoDensity textFileRawBits
  norm_num

end Papers.arxiv_2103_03540
