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

public import Papers.arxiv_2103_03540.GreedyMapping

import Mathlib.Data.List.Infix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Randomization, Verification, Iterative DNA Encoding (Algorithm 1), and Unique Decoding

This module formalizes the randomization step, verification predicate, iterative encoding
algorithm, and five-step unique decoding algorithm of Seong-Joon Park, Yongwoo Lee, and
Jong-Seon No, *"Iterative DNA Coding Scheme With GC Balance and Run-Length Constraints Using a
Greedy Algorithm"* (`arXiv:2103.03540v3`), covering Section III-A, Section III-C (Definition 3
and Algorithm 1), and Section III-D:

1. **Verification and biochemical/pattern constraints (Section III-C, Definition 3)**:
   - The verification decision procedure `verifyDNA` checking whether a candidate DNA strand
     satisfies a given constraint predicate $U$.
   - Pattern/primer avoidance `AvoidsPrimerPattern` and the joint GC-balance and run-length
     constraint `SatisfiesBiochemicalConstraints`.
2. **Bitwise XOR randomization, quaternary seed encoding, and Algorithm 1 (Section III-A and
   Section III-C)**:
   - Bit-list XOR randomization `xorBitList` and block-partitioned cyclic XOR `xorBitListCyclic`
     (handling inputs longer than the hash output $h(r)$, Section III-A), plus 11-bit block XOR
     randomization `xorBlock11` and `randomizeBlocks11`, proved involutive and bijective.
   - Seeded 11-bit block encoding `encodeWithSeed11` prepending the quaternary seed nucleotide
     $r \in \{0, 1, 2, 3\} \leftrightarrow \{A, C, G, T\}$ to the 6-nt block concatenation, proved
     to satisfy the maximum run-length constraint $m = 3$ on the **entire** strand (including the
     prepended seed nucleotide, `satisfiesMaxRunLength_three_encodeWithSeed11`).
   - General bounded-iteration Algorithm 1 (`iterativeEncodeWithBound`) and the 4-seed concrete
     search (`iterativeEncode11`), together with verification soundness, completeness, seed
     minimality, and a concrete joint non-vacuity witness satisfying GC balance, run-length,
     primer avoidance, and unique decodability simultaneously.
3. **Unique decoding algorithm (Section III-D)**:
   - Inverse block decoders `decodeDNA3ToSymbol`, `decodeDNA6ToBlock11`, 6-nt strand chunking
     `chunkDNA6`, full seeded strand decoder `decodeSeededDNA11` (and
     `decodeSeededDNA11WithSource`), proving exact left-invertibility on all encoded strands, plus
     Section III-B.2 whole-sequence $M$-ary decoding (`chunkDNA`, `decodeWholeBaseM`).

## Main declarations

- `Papers.arxiv_2103_03540.verifyDNA`, `Papers.arxiv_2103_03540.AvoidsPrimerPattern`,
  `Papers.arxiv_2103_03540.SatisfiesBiochemicalConstraints`
- `Papers.arxiv_2103_03540.xorBitList`, `Papers.arxiv_2103_03540.xorBitListCyclic`,
  `Papers.arxiv_2103_03540.xorBlock11`, `Papers.arxiv_2103_03540.randomizeBlocks11`
- `Papers.arxiv_2103_03540.encodeWithSeed11`,
  `Papers.arxiv_2103_03540.satisfiesMaxRunLength_three_encodeWithSeed11`,
  `Papers.arxiv_2103_03540.iterativeEncodeWithBound`,
  `Papers.arxiv_2103_03540.iterativeEncodeWithBound_seed_minimal`,
  `Papers.arxiv_2103_03540.iterativeEncodeUnbounded`,
  `Papers.arxiv_2103_03540.iterativeEncodeWithBound_eq_some_iterativeEncodeUnbounded`,
  `Papers.arxiv_2103_03540.iterativeEncode11`,
  `Papers.arxiv_2103_03540.iterativeEncode11_satisfies_constraint`,
  `Papers.arxiv_2103_03540.iterativeEncode11_seed_minimal`
- `Papers.arxiv_2103_03540.decodeDNA3ToSymbol`, `Papers.arxiv_2103_03540.decodeDNA6ToBlock11`,
  `Papers.arxiv_2103_03540.chunkDNA6`, `Papers.arxiv_2103_03540.decodeSeededDNA11`,
  `Papers.arxiv_2103_03540.decodeSeededDNA11_encodeWithSeed11`,
  `Papers.arxiv_2103_03540.decodeSeededDNA11_iterativeEncode11`,
  `Papers.arxiv_2103_03540.decodeWholeBaseM_encodeWholeBaseM`

## Source correspondence

- `arXiv:2103.03540v3`, Section III-A (`main.tex:656–659`) — `xorBitList`,
  `xorBitList_self_inverse`, `xorBitListCyclic`, `xorBitListCyclic_self_inverse`, `xorBlock11`,
  `xorBlock11_self_inverse`, `randomizeBlocks11`, `randomizeBlocks11_self_inverse`.
- `arXiv:2103.03540v3`, Section III-C (`main.tex:824–905`), Definition 3 (`main.tex:828–830`),
  Algorithm 1 (`main.tex:832–849`), and `main.tex:898–904` — `verifyDNA`,
  `AvoidsPrimerPattern`, `SatisfiesBiochemicalConstraints`, `encodeWithSeed11`,
  `satisfiesMaxRunLength_three_encodeWithSeed11`, `iterativeEncodeWithBound`,
  `iterativeEncodeWithBound_seed_minimal`, `iterativeEncodeUnbounded`,
  `iterativeEncodeWithBound_eq_some_iterativeEncodeUnbounded`, `iterativeEncode11`,
  `iterativeEncode11_satisfies_constraint`, `iterativeEncode11_seed_minimal`,
  `exists_iterativeEncode11_biochemical_and_primer`.
- `arXiv:2103.03540v3`, Section III-D (`main.tex:909–923`) — `decodeDNA3ToSymbol`,
  `decodeDNA6ToBlock11`, `chunkDNA6`, `decodeSeededDNA11`,
  `decodeSeededDNA11_encodeWithSeed11`, `decodeSeededDNA11_iterativeEncode11`,
  `decodeSeededDNA11WithSource_encodeWithSeed11`, `decodeWholeBaseM_encodeWholeBaseM`.

## Formalization notes

In Algorithm 1 (`main.tex:832–849`, `arXiv:2103.03540v3`), the paper writes an unbounded
`while true` loop incrementing `r ← r + 1` until `Verification(U, (F_partitioned | r))` succeeds,
while its probabilistic analysis and single-nucleotide seed encoding fix a finite iteration cap `I`
(specifically `I = 4` in `main.tex:853, 898`). `iterativeEncodeWithBound` models the computable
`I`-bounded search, `iterativeEncode11` models the practical `I = 4` single-nucleotide seed
search, and `iterativeEncodeUnbounded` captures terminating runs of the unbounded `while true` loop
via `Nat.find` (`iterativeEncodeWithBound_eq_some_iterativeEncodeUnbounded`).
-/

public section

namespace Papers.arxiv_2103_03540

open scoped BigOperators Matrix

/-! ## Section III-C: Verification (Definition 3) and Biochemical/Pattern Constraints -/

/-- Definition 3 (`main.tex:828–830`): verification function checking whether a DNA strand `v`
satisfies a decidable constraint predicate `U`. -/
def verifyDNA (U : List Nucleotide → Prop) [DecidablePred U] (v : List Nucleotide) : Bool :=
  decide (U v)

lemma verifyDNA_def (U : List Nucleotide → Prop) [DecidablePred U] (v : List Nucleotide) :
    verifyDNA U v = decide (U v) := by rfl

@[simp, grind =] lemma verifyDNA_eq_true_iff (U : List Nucleotide → Prop) [DecidablePred U]
    (v : List Nucleotide) :
    verifyDNA U v = true ↔ U v := by
  exact decide_eq_true_iff

@[simp, grind =] lemma verifyDNA_eq_false_iff (U : List Nucleotide → Prop) [DecidablePred U]
    (v : List Nucleotide) :
    verifyDNA U v = false ↔ ¬ U v := by
  exact decide_eq_false_iff_not

/-- Predicate asserting that a DNA payload strand avoids an undesired primer or subpattern
`primer` as a contiguous infix (Section III-C, lines 903–904). -/
def AvoidsPrimerPattern (primer payload : List Nucleotide) : Prop :=
  ¬ primer <:+: payload

lemma avoidsPrimerPattern_def (primer payload : List Nucleotide) :
    AvoidsPrimerPattern primer payload ↔ ¬ primer <:+: payload := by
  exact Iff.rfl

/-- Decidability of `AvoidsPrimerPattern`. -/
instance instDecidableAvoidsPrimerPattern (primer payload : List Nucleotide) :
    Decidable (AvoidsPrimerPattern primer payload) :=
  inferInstanceAs (Decidable (¬ primer <:+: payload))

/-- Joint biochemical constraint requiring both $\alpha$-GC-balance and maximum run-length $m$. -/
def SatisfiesBiochemicalConstraints (α : ℝ) (m : ℕ) (v : List Nucleotide) : Prop :=
  IsGCBalanced α v ∧ SatisfiesMaxRunLength m v

lemma satisfiesBiochemicalConstraints_def (α : ℝ) (m : ℕ) (v : List Nucleotide) :
    SatisfiesBiochemicalConstraints α m v ↔
      IsGCBalanced α v ∧ SatisfiesMaxRunLength m v := by
  exact Iff.rfl

/-! ## Section III-A: Bitwise XOR Randomization -/

/-- Bitwise XOR of a binary data sequence `data` with a binary pseudo-random mask `mask`. -/
def xorBitList (data mask : List Bool) : List Bool :=
  List.zipWith Bool.xor data mask

lemma xorBitList_def (data mask : List Bool) :
    xorBitList data mask = List.zipWith Bool.xor data mask := by rfl

@[simp, grind =] lemma length_xorBitList (data mask : List Bool) :
    (xorBitList data mask).length = min data.length mask.length := by
  exact List.length_zipWith

/-- Bitwise XOR with a mask of length at least `data.length` is its own inverse. -/
theorem xorBitList_self_inverse {data mask : List Bool} (h : data.length ≤ mask.length) :
    xorBitList (xorBitList data mask) mask = data := by
  induction data generalizing mask with
  | nil => rfl
  | cons b bs ih =>
    cases mask with
    | nil => simp at h
    | cons m ms =>
      have hbm : Bool.xor (Bool.xor b m) m = b := by
        cases b <;> cases m <;> rfl
      change Bool.xor (Bool.xor b m) m :: xorBitList (xorBitList bs ms) ms = b :: bs
      rw [hbm, ih (Nat.le_of_succ_le_succ h)]

/-- Block-partitioned bitwise XOR of an arbitrarily long binary sequence `data` with a fixed-length
nonempty hash mask `mask` (`h(r)`), repeating `mask` across consecutive blocks of length
`mask.length` (Section III-A, line 658). -/
def xorBitListCyclic (data mask : List Bool) (hmask : mask ≠ []) : List Bool :=
  List.ofFn fun i : Fin data.length ↦
    Bool.xor data[i.val] (mask[i.val % mask.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hmask)))

@[simp, grind =] lemma length_xorBitListCyclic (data mask : List Bool) (hmask : mask ≠ []) :
    (xorBitListCyclic data mask hmask).length = data.length := by
  simp [xorBitListCyclic]

/-- Block-partitioned cyclic XOR randomization is self-inverse for arbitrary data length. -/
theorem xorBitListCyclic_self_inverse (data mask : List Bool) (hmask : mask ≠ []) :
    xorBitListCyclic (xorBitListCyclic data mask hmask) mask hmask = data := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [xorBitListCyclic, List.getElem_ofFn]
    cases data[i] <;> cases mask[i % mask.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hmask)) <;>
      rfl

/-- Bitwise XOR randomization on 11-bit blocks (`Fin 2048`). -/
def xorBlock11 (v mask : Fin 2048) : Fin 2048 :=
  ⟨v.val ^^^ mask.val, Nat.xor_lt_two_pow (n := 11) v.isLt mask.isLt⟩

lemma xorBlock11_def (v mask : Fin 2048) :
    xorBlock11 v mask = ⟨v.val ^^^ mask.val, Nat.xor_lt_two_pow (n := 11) v.isLt mask.isLt⟩ := by
  rfl

@[simp, grind =] lemma val_xorBlock11 (v mask : Fin 2048) :
    (xorBlock11 v mask).val = v.val ^^^ mask.val := by rfl

/-- Bitwise XOR on 11-bit blocks is an involution for every fixed mask. -/
@[simp, grind =] lemma xorBlock11_self_inverse (v mask : Fin 2048) :
    xorBlock11 (xorBlock11 v mask) mask = v := by
  ext
  simp [xorBlock11, Nat.xor_assoc]

/-- For any fixed 11-bit mask `mask`, `fun v ↦ xorBlock11 v mask` is a bijection on `Fin 2048`
(preserving uniform distribution over $\{0, \dots, 2047\}$). -/
lemma xorBlock11_bijective (mask : Fin 2048) :
    Function.Bijective (fun v ↦ xorBlock11 v mask) := by
  exact Function.Involutive.bijective (fun v ↦ xorBlock11_self_inverse v mask)

/-- Blockwise XOR randomization of a sequence of 11-bit blocks against a mask sequence. -/
def randomizeBlocks11 (blocks masks : List (Fin 2048)) : List (Fin 2048) :=
  List.zipWith xorBlock11 blocks masks

lemma randomizeBlocks11_def (blocks masks : List (Fin 2048)) :
    randomizeBlocks11 blocks masks = List.zipWith xorBlock11 blocks masks := by rfl

@[simp, grind =] lemma length_randomizeBlocks11 (blocks masks : List (Fin 2048)) :
    (randomizeBlocks11 blocks masks).length = min blocks.length masks.length := by
  exact List.length_zipWith

/-- Blockwise 11-bit XOR randomization is self-inverse whenever `blocks.length ≤ masks.length`. -/
theorem randomizeBlocks11_self_inverse {blocks masks : List (Fin 2048)}
    (h : blocks.length ≤ masks.length) :
    randomizeBlocks11 (randomizeBlocks11 blocks masks) masks = blocks := by
  induction blocks generalizing masks with
  | nil => rfl
  | cons b bs ih =>
    cases masks with
    | nil => simp at h
    | cons m ms =>
      change xorBlock11 (xorBlock11 b m) m :: randomizeBlocks11 (randomizeBlocks11 bs ms) ms =
        b :: bs
      rw [xorBlock11_self_inverse, ih (Nat.le_of_succ_le_succ h)]

/-! ## Section III-C: Seed Prepending and Algorithm 1 (Iterative Encoding) -/

/-- Prepending any single seed nucleotide `r` to a concatenation of blocks in
`runLengthBlockSet 3 1` (where $x_1 \neq x_2$ in every 3-nt block) preserves the maximum
run-length constraint $m = 3$ on the entire strand. -/
theorem satisfiesMaxRunLength_three_cons_of_mem_runLengthBlockSet (r : Nucleotide)
    {xs : List (Fin 3 → Nucleotide)} (hxs : ∀ x ∈ xs, x ∈ runLengthBlockSet 3 1) :
    SatisfiesMaxRunLength 3 (r :: concatBlocks xs) := by
  rw [satisfiesMaxRunLength_iff_forall_getElem]
  intro j hj
  cases j with
  | zero =>
    cases xs with
    | nil => simp at hj
    | cons x xs' =>
      have hx : x ∈ runLengthBlockSet 3 1 := hxs x (by simp)
      have hne : x ⟨1, by decide⟩ ≠ x ⟨2, by decide⟩ :=
        (mem_runLengthBlockSet_of_lt (by decide : 1 + 1 < 3)).mp hx
      have hget2 : (r :: concatBlocks (x :: xs'))[2]'(by simp) = x ⟨1, by decide⟩ := by
        simp [concatBlocks_cons]
      have hget3 : (r :: concatBlocks (x :: xs'))[3]'(by simp) = x ⟨2, by decide⟩ := by
        simp [concatBlocks_cons]
      by_cases h2 : (r :: concatBlocks (x :: xs'))[2]'(by simp) = r
      · refine ⟨3, le_refl _, ?_⟩
        intro h3
        apply hne
        rw [← hget2, ← hget3, h2]
        exact h3.symm
      · exact ⟨2, by decide, h2⟩
  | succ j =>
    have htail := satisfiesMaxRunLength_concatBlocks_of_mem_runLengthBlockSet hxs
    rw [satisfiesMaxRunLength_iff_forall_getElem] at htail
    have hj' : j + 3 < (concatBlocks xs).length := by
      simp only [List.length_cons] at hj
      omega
    obtain ⟨k, hk, hne⟩ := htail j hj'
    refine ⟨k, hk, ?_⟩
    simpa [Nat.succ_add] using hne

/-- Encoding a list of 11-bit blocks with quaternary seed $r \in \{0, 1, 2, 3\}$: the blocks are
randomized with `masks r`, mapped to 6-nt DNA blocks via `block11ToDNA6`, concatenated, and
prefixed with the seed nucleotide `r` ($0 \mapsto A, 1 \mapsto C, 2 \mapsto G, 3 \mapsto T$). -/
def encodeWithSeed11 (masks : Fin 4 → List (Fin 2048)) (blocks : List (Fin 2048))
    (r : Fin 4) : List Nucleotide :=
  r :: concatBlocks ((randomizeBlocks11 blocks (masks r)).map block11ToDNA6)

lemma encodeWithSeed11_def (masks : Fin 4 → List (Fin 2048)) (blocks : List (Fin 2048))
    (r : Fin 4) :
    encodeWithSeed11 masks blocks r =
      r :: concatBlocks ((randomizeBlocks11 blocks (masks r)).map block11ToDNA6) := by rfl

@[simp, grind =] lemma head_encodeWithSeed11 (masks : Fin 4 → List (Fin 2048))
    (blocks : List (Fin 2048)) (r : Fin 4) :
    (encodeWithSeed11 masks blocks r).head (by simp [encodeWithSeed11]) = r := by rfl

@[simp, grind =] lemma tail_encodeWithSeed11 (masks : Fin 4 → List (Fin 2048))
    (blocks : List (Fin 2048)) (r : Fin 4) :
    (encodeWithSeed11 masks blocks r).tail =
      concatBlocks ((randomizeBlocks11 blocks (masks r)).map block11ToDNA6) := by rfl

@[simp, grind =] lemma length_encodeWithSeed11 (masks : Fin 4 → List (Fin 2048))
    (blocks : List (Fin 2048)) (r : Fin 4) :
    (encodeWithSeed11 masks blocks r).length = 1 + min blocks.length (masks r).length * 6 := by
  simp [encodeWithSeed11, Nat.add_comm]

/-- The **entire** seeded strand `encodeWithSeed11 masks blocks r` (including the prepended seed
nucleotide `r`) satisfies the maximum run-length constraint $m = 3$. -/
theorem satisfiesMaxRunLength_three_encodeWithSeed11 (masks : Fin 4 → List (Fin 2048))
    (blocks : List (Fin 2048)) (r : Fin 4) :
    SatisfiesMaxRunLength 3 (encodeWithSeed11 masks blocks r) := by
  rw [encodeWithSeed11_def, concatBlocks_map_block11ToDNA6]
  refine satisfiesMaxRunLength_three_cons_of_mem_runLengthBlockSet r ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
  exact greedyDNAMap_mem_runLengthBlockSet s

/-- The payload portion `(encodeWithSeed11 masks blocks r).tail` satisfies the maximum run-length
constraint $m = 3$. -/
theorem satisfiesMaxRunLength_three_tail_encodeWithSeed11 (masks : Fin 4 → List (Fin 2048))
    (blocks : List (Fin 2048)) (r : Fin 4) :
    SatisfiesMaxRunLength 3 (encodeWithSeed11 masks blocks r).tail := by
  rw [tail_encodeWithSeed11]
  exact satisfiesMaxRunLength_three_block11ToDNA6 _

/-- Algorithm 1 (`main.tex:832–849`), bounded-iteration form: starting from $r = 0$, test
candidate strands `encodeSeed r` for $r = 0, 1, \dots, I - 1$ using `verifyDNA U` and return the
first `(r, dna)` satisfying `U`. -/
def iterativeEncodeWithBound (U : List Nucleotide → Prop) [DecidablePred U]
    (encodeSeed : ℕ → List Nucleotide) (I : ℕ) : Option (ℕ × List Nucleotide) :=
  (List.range I).findSome? fun r ↦
    let dna := encodeSeed r
    if verifyDNA U dna then some (r, dna) else none

/-- Soundness of bounded Algorithm 1 (`iterativeEncodeWithBound`): any returned pair `(r, dna)`
satisfies `r < I`, `dna = encodeSeed r`, and `U dna`. -/
theorem iterativeEncodeWithBound_sound {U : List Nucleotide → Prop} [DecidablePred U]
    {encodeSeed : ℕ → List Nucleotide} {I r : ℕ} {dna : List Nucleotide}
    (h : iterativeEncodeWithBound U encodeSeed I = some (r, dna)) :
    r < I ∧ dna = encodeSeed r ∧ U dna := by
  unfold iterativeEncodeWithBound at h
  obtain ⟨r', hr'_mem, hr'⟩ := List.exists_of_findSome?_eq_some h
  dsimp at hr'
  split_ifs at hr' with hver
  injection hr' with hpair
  injection hpair with hr_eq hdna_eq
  subst hr_eq
  subst hdna_eq
  exact ⟨List.mem_range.mp hr'_mem, rfl, (verifyDNA_eq_true_iff U _).mp hver⟩

private lemma findSome?_eq_some_minimal {α β : Type*} {f : α → Option β} {l : List α} {b : β}
    (h : l.findSome? f = some b) :
    ∃ i, ∃ hi : i < l.length, f l[i] = some b ∧ ∀ j (hj : j < i), f l[j] = none := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    rw [List.findSome?_cons] at h
    cases ha : f a with
    | some b' =>
      rw [ha] at h
      injection h with hb
      subst hb
      exact ⟨0, by simp, ha, fun j hj ↦ by omega⟩
    | none =>
      rw [ha] at h
      obtain ⟨i, hi, hfi, hprev⟩ := ih h
      refine ⟨i + 1, by simp [hi], hfi, fun j hj ↦ ?_⟩
      cases j with
      | zero => exact ha
      | succ j' => exact hprev j' (by omega)

/-- Completeness of bounded Algorithm 1 (`iterativeEncodeWithBound`): it returns `none` if and
only if no seed $r < I$ satisfies `U (encodeSeed r)`. -/
theorem iterativeEncodeWithBound_eq_none_iff (U : List Nucleotide → Prop) [DecidablePred U]
    (encodeSeed : ℕ → List Nucleotide) (I : ℕ) :
    iterativeEncodeWithBound U encodeSeed I = none ↔
      ∀ r < I, ¬ U (encodeSeed r) := by
  unfold iterativeEncodeWithBound
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h r hr
    have hmem := h r (List.mem_range.mpr hr)
    dsimp at hmem
    split_ifs at hmem with hver
    exact (verifyDNA_eq_true_iff U _).not.mp hver
  · intro h r hr
    have hf : verifyDNA U (encodeSeed r) = false :=
      (verifyDNA_eq_false_iff U _).mpr (h r (List.mem_range.mp hr))
    simp [hf]

/-- Minimality of the returned seed in bounded Algorithm 1 (`iterativeEncodeWithBound`): because
Algorithm 1 starts at $r = 0$ and increments $r \leftarrow r + 1$, every strictly smaller seed
$r' < r$ fails verification `U (encodeSeed r')`. -/
theorem iterativeEncodeWithBound_seed_minimal {U : List Nucleotide → Prop} [DecidablePred U]
    {encodeSeed : ℕ → List Nucleotide} {I r : ℕ} {dna : List Nucleotide}
    (h : iterativeEncodeWithBound U encodeSeed I = some (r, dna)) :
    ∀ r' < r, ¬ U (encodeSeed r') := by
  unfold iterativeEncodeWithBound at h
  obtain ⟨i, hi, hfi, hprev⟩ := findSome?_eq_some_minimal h
  have hi_eq : (List.range I)[i]'hi = i := List.getElem_range hi
  rw [hi_eq] at hfi
  dsimp at hfi
  split_ifs at hfi with hver
  injection hfi with hpair
  injection hpair with hr_eq _
  subst hr_eq
  intro r' hr'
  have hnone := hprev r' hr'
  have hr'_lt : r' < (List.range I).length := by omega
  have hr'_eq : (List.range I)[r']'hr'_lt = r' := List.getElem_range hr'_lt
  rw [hr'_eq] at hnone
  dsimp at hnone
  split_ifs at hnone with hU
  exact (verifyDNA_eq_true_iff U _).not.mp hU

/-- Unbounded `while true` specification of Algorithm 1 (`main.tex:832–849`): for any
terminating input witnessing `h : ∃ r : ℕ, U (encodeSeed r)`, returns the first valid seed
`r = Nat.find h` and its DNA strand `encodeSeed r`. -/
noncomputable def iterativeEncodeUnbounded (U : List Nucleotide → Prop) [DecidablePred U]
    (encodeSeed : ℕ → List Nucleotide) (h : ∃ r : ℕ, U (encodeSeed r)) :
    ℕ × List Nucleotide :=
  let r := Nat.find h
  (r, encodeSeed r)

/-- Soundness of the unbounded Algorithm 1 specification (`iterativeEncodeUnbounded`). -/
theorem iterativeEncodeUnbounded_sound {U : List Nucleotide → Prop} [DecidablePred U]
    {encodeSeed : ℕ → List Nucleotide} (h : ∃ r : ℕ, U (encodeSeed r)) :
    (iterativeEncodeUnbounded U encodeSeed h).2 =
        encodeSeed (iterativeEncodeUnbounded U encodeSeed h).1 ∧
      U (iterativeEncodeUnbounded U encodeSeed h).2 := by
  exact ⟨rfl, Nat.find_spec h⟩

/-- Seed minimality of the unbounded Algorithm 1 specification (`iterativeEncodeUnbounded`). -/
theorem iterativeEncodeUnbounded_seed_minimal {U : List Nucleotide → Prop} [DecidablePred U]
    {encodeSeed : ℕ → List Nucleotide} (h : ∃ r : ℕ, U (encodeSeed r)) :
    ∀ r' < (iterativeEncodeUnbounded U encodeSeed h).1, ¬ U (encodeSeed r') := by
  exact fun _ hr' ↦ Nat.find_min h hr'

/-- Exact agreement between `iterativeEncodeWithBound` and the unbounded `while true` loop
`iterativeEncodeUnbounded`: for every terminating input `h : ∃ r, U (encodeSeed r)` and every
iteration cap `I` exceeding the minimal valid seed, `iterativeEncodeWithBound` returns
`some (iterativeEncodeUnbounded U encodeSeed h)`. -/
theorem iterativeEncodeWithBound_eq_some_iterativeEncodeUnbounded
    {U : List Nucleotide → Prop} [DecidablePred U]
    {encodeSeed : ℕ → List Nucleotide} (h : ∃ r : ℕ, U (encodeSeed r))
    {I : ℕ} (hI : (iterativeEncodeUnbounded U encodeSeed h).1 < I) :
    iterativeEncodeWithBound U encodeSeed I =
      some (iterativeEncodeUnbounded U encodeSeed h) := by
  have hnotnone : iterativeEncodeWithBound U encodeSeed I ≠ none := by
    rw [ne_eq, iterativeEncodeWithBound_eq_none_iff]
    push Not
    exact ⟨_, hI, (iterativeEncodeUnbounded_sound h).2⟩
  cases hres : iterativeEncodeWithBound U encodeSeed I with
  | none => exact absurd hres hnotnone
  | some p =>
    rcases p with ⟨r, dna⟩
    obtain ⟨_, rfl, hU⟩ := iterativeEncodeWithBound_sound hres
    have hmin1 := iterativeEncodeWithBound_seed_minimal hres
    have hmin2 := iterativeEncodeUnbounded_seed_minimal h
    have hr_eq : r = (iterativeEncodeUnbounded U encodeSeed h).1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin2 r hlt hU
      · exact hmin1 _ hgt (iterativeEncodeUnbounded_sound h).2
    simp [iterativeEncodeUnbounded, hr_eq]

/-- Iterative encoding search over the four single-nucleotide seeds $r \in \{0, 1, 2, 3\}$
(Algorithm 1, `main.tex:832–849`, with $I = 4$ as in `main.tex:853, 898`), returning the first
seed and encoded DNA strand that passes `verifyDNA U`. -/
def iterativeEncode11 (U : List Nucleotide → Prop) [DecidablePred U]
    (masks : Fin 4 → List (Fin 2048)) (blocks : List (Fin 2048)) :
    Option (Fin 4 × List Nucleotide) :=
  (List.finRange 4).findSome? fun r ↦
    let dna := encodeWithSeed11 masks blocks r
    if verifyDNA U dna then some (r, dna) else none

lemma iterativeEncode11_def (U : List Nucleotide → Prop) [DecidablePred U]
    (masks : Fin 4 → List (Fin 2048)) (blocks : List (Fin 2048)) :
    iterativeEncode11 U masks blocks =
      (List.finRange 4).findSome? fun r ↦
        let dna := encodeWithSeed11 masks blocks r
        if verifyDNA U dna then some (r, dna) else none := by rfl

/-- Soundness of Algorithm 1 (`iterativeEncode11`): whenever `iterativeEncode11` returns
`some (r, dna)`, `dna` is the encoding of `blocks` under seed `r`, satisfies the target constraint
`U dna`, and satisfies maximum run-length $m = 3$ on the entire strand (including the seed base). -/
theorem iterativeEncode11_satisfies_constraint {U : List Nucleotide → Prop} [DecidablePred U]
    {masks : Fin 4 → List (Fin 2048)} {blocks : List (Fin 2048)} {r : Fin 4}
    {dna : List Nucleotide} (h : iterativeEncode11 U masks blocks = some (r, dna)) :
    dna = encodeWithSeed11 masks blocks r ∧ U dna ∧ SatisfiesMaxRunLength 3 dna := by
  unfold iterativeEncode11 at h
  obtain ⟨r', _, hr'⟩ := List.exists_of_findSome?_eq_some h
  dsimp at hr'
  split_ifs at hr' with hver
  injection hr' with hpair
  injection hpair with hr_eq hdna_eq
  subst hr_eq
  subst hdna_eq
  exact ⟨rfl, (verifyDNA_eq_true_iff U _).mp hver,
    satisfiesMaxRunLength_three_encodeWithSeed11 masks blocks r'⟩

/-- Completeness of `iterativeEncode11` over 4 seeds: `iterativeEncode11` returns `none` if and
only if none of the four seeded candidate strands satisfies `U`. -/
theorem iterativeEncode11_eq_none_iff (U : List Nucleotide → Prop) [DecidablePred U]
    (masks : Fin 4 → List (Fin 2048)) (blocks : List (Fin 2048)) :
    iterativeEncode11 U masks blocks = none ↔
      ∀ r : Fin 4, ¬ U (encodeWithSeed11 masks blocks r) := by
  unfold iterativeEncode11
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h r
    have hr := h r (List.mem_finRange r)
    dsimp at hr
    split_ifs at hr with hver
    exact (verifyDNA_eq_true_iff U _).not.mp hver
  · intro h r _
    have hr : verifyDNA U (encodeWithSeed11 masks blocks r) = false :=
      (verifyDNA_eq_false_iff U _).mpr (h r)
    simp [hr]

/-- Minimality of the returned seed in `iterativeEncode11` (Algorithm 1 with $I = 4$): every
strictly smaller seed $r' < r$ fails verification `U (encodeWithSeed11 masks blocks r')`. -/
theorem iterativeEncode11_seed_minimal {U : List Nucleotide → Prop} [DecidablePred U]
    {masks : Fin 4 → List (Fin 2048)} {blocks : List (Fin 2048)} {r : Fin 4}
    {dna : List Nucleotide} (h : iterativeEncode11 U masks blocks = some (r, dna)) :
    ∀ r' : Fin 4, r' < r → ¬ U (encodeWithSeed11 masks blocks r') := by
  unfold iterativeEncode11 at h
  obtain ⟨i, hi, hfi, hprev⟩ := findSome?_eq_some_minimal h
  have hi4 : i < 4 := by simpa using hi
  have hi_eq : (List.finRange 4)[i]'hi = ⟨i, hi4⟩ := by simp
  rw [hi_eq] at hfi
  dsimp at hfi
  split_ifs at hfi with hver
  injection hfi with hpair
  injection hpair with hr_eq _
  subst hr_eq
  intro r' hr'
  have hlt : r'.val < i := hr'
  have hnone := hprev r'.val hlt
  have hr'_len : r'.val < (List.finRange 4).length := by simp
  have hr'_eq : (List.finRange 4)[r'.val]'hr'_len = r' := by simp
  rw [hr'_eq] at hnone
  dsimp at hnone
  split_ifs at hnone with hU
  exact (verifyDNA_eq_true_iff U _).not.mp hU

/-! ## Section III-D: Unique Decoding Algorithm -/

private lemma find?_eq_some_of_injective {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {l : List α} (hl : l.Nodup) {v : α} (hv : v ∈ l) :
    l.find? (fun u ↦ decide (f u = f v)) = some v := by
  induction l with
  | nil => cases hv
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hv with rfl | hmem
    · simp
    · have hne : f a ≠ f v := fun h ↦ hl.1 (hf h ▸ hmem)
      simp [hne, ih hl.2 hmem]

/-- Inverse lookup decoding a 3-nt block `w : Fin 3 → Nucleotide` back to its 48-ary symbol
`Symbol48` under `greedyDNAMap`. -/
def decodeDNA3ToSymbol (w : Fin 3 → Nucleotide) : Option Symbol48 :=
  (List.finRange 48).find? (fun s ↦ decide (greedyDNAMap s = w))

lemma decodeDNA3ToSymbol_def (w : Fin 3 → Nucleotide) :
    decodeDNA3ToSymbol w = (List.finRange 48).find? (fun s ↦ decide (greedyDNAMap s = w)) := by rfl

/-- `decodeDNA3ToSymbol` is a left inverse of `greedyDNAMap`. -/
@[simp, grind =] lemma decodeDNA3ToSymbol_greedyDNAMap (s : Symbol48) :
    decodeDNA3ToSymbol (greedyDNAMap s) = some s := by
  exact find?_eq_some_of_injective greedyDNAMap_injective (List.nodup_finRange 48)
    (List.mem_finRange s)

/-- Inverse lookup decoding a 6-nt block `w : Fin 6 → Nucleotide` back to its 11-bit block value
`Fin 2048` under `block11ToDNA6`. -/
def decodeDNA6ToBlock11 (w : Fin 6 → Nucleotide) : Option (Fin 2048) :=
  (List.finRange 2048).find? (fun v ↦ decide (block11ToDNA6 v = w))

lemma decodeDNA6ToBlock11_def (w : Fin 6 → Nucleotide) :
    decodeDNA6ToBlock11 w =
      (List.finRange 2048).find? (fun v ↦ decide (block11ToDNA6 v = w)) := by rfl

/-- `decodeDNA6ToBlock11` is a left inverse of `block11ToDNA6`. -/
@[simp, grind =] lemma decodeDNA6ToBlock11_block11ToDNA6 (v : Fin 2048) :
    decodeDNA6ToBlock11 (block11ToDNA6 v) = some v := by
  exact find?_eq_some_of_injective block11ToDNA6_injective
    (List.nodup_finRange 2048) (List.mem_finRange v)

/-- Partitioning a DNA strand into 6-nucleotide blocks `Fin 6 → Nucleotide` (returning `none` if
the strand length is not a multiple of $6$). -/
def chunkDNA6 : List Nucleotide → Option (List (Fin 6 → Nucleotide))
  | [] => some []
  | b₀ :: b₁ :: b₂ :: b₃ :: b₄ :: b₅ :: rest =>
    (chunkDNA6 rest).map (fun ws ↦ ![b₀, b₁, b₂, b₃, b₄, b₅] :: ws)
  | _ => none

@[simp, grind =] lemma chunkDNA6_nil : chunkDNA6 [] = some [] := by rfl

@[simp, grind =] lemma chunkDNA6_cons6 (b₀ b₁ b₂ b₃ b₄ b₅ : Nucleotide)
    (rest : List Nucleotide) :
    chunkDNA6 (b₀ :: b₁ :: b₂ :: b₃ :: b₄ :: b₅ :: rest) =
      (chunkDNA6 rest).map (fun ws ↦ ![b₀, b₁, b₂, b₃, b₄, b₅] :: ws) := by rfl

/-- `chunkDNA6` recovers the original list of 6-nt blocks from `concatBlocks ws`. -/
@[simp, grind =] theorem chunkDNA6_concatBlocks (ws : List (Fin 6 → Nucleotide)) :
    chunkDNA6 (concatBlocks ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : List.ofFn w = [w 0, w 1, w 2, w 3, w 4, w 5] := by rfl
    have htuple : ![w 0, w 1, w 2, w 3, w 4, w 5] = w := by
      ext i
      fin_cases i <;> rfl
    rw [concatBlocks_cons, hw]
    simp [chunkDNA6_cons6, ih, htuple]

private lemma mapM_decodeDNA6ToBlock11_map (vs : List (Fin 2048)) :
    (vs.map block11ToDNA6).mapM decodeDNA6ToBlock11 = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp [List.mapM_cons, decodeDNA6ToBlock11_block11ToDNA6, ih]

/-- Full Section III-D decoding algorithm (Steps 1–4):
1. Separate the leading seed nucleotide $r$ from $F_{\mathrm{dna}}$.
2. Partition the payload into 6-nt blocks.
3. Map each 6-nt block back to its randomized 11-bit block in $F_{\mathrm{rand}}$.
4. Bitwise-XOR with the seed's mask sequence `masks r` to recover $F_{\mathrm{comp}}$. -/
def decodeSeededDNA11 (masks : Fin 4 → List (Fin 2048)) (dna : List Nucleotide) :
    Option (List (Fin 2048)) :=
  match dna with
  | [] => none
  | r :: payload =>
    (chunkDNA6 payload).bind fun chunks ↦
      (chunks.mapM decodeDNA6ToBlock11).map fun randBlocks ↦
        randomizeBlocks11 randBlocks (masks r)

lemma decodeSeededDNA11_def (masks : Fin 4 → List (Fin 2048)) (dna : List Nucleotide) :
    decodeSeededDNA11 masks dna =
      match dna with
      | [] => none
      | r :: payload =>
        (chunkDNA6 payload).bind fun chunks ↦
          (chunks.mapM decodeDNA6ToBlock11).map fun randBlocks ↦
            randomizeBlocks11 randBlocks (masks r) := by rfl

@[simp, grind =] lemma decodeSeededDNA11_nil (masks : Fin 4 → List (Fin 2048)) :
    decodeSeededDNA11 masks [] = none := by rfl

/-- Unique decodability of `encodeWithSeed11` (Section III-D, Steps 1–4): whenever the mask
sequence `masks r` has length at least `blocks.length`, `decodeSeededDNA11` uniquely recovers
`some blocks`. -/
@[simp, grind =] theorem decodeSeededDNA11_encodeWithSeed11 (masks : Fin 4 → List (Fin 2048))
    (blocks : List (Fin 2048)) (r : Fin 4) (hlen : blocks.length ≤ (masks r).length) :
    decodeSeededDNA11 masks (encodeWithSeed11 masks blocks r) = some blocks := by
  unfold encodeWithSeed11 decodeSeededDNA11
  dsimp
  rw [chunkDNA6_concatBlocks, Option.bind_some, mapM_decodeDNA6ToBlock11_map, Option.map_some,
    randomizeBlocks11_self_inverse hlen]

/-- Unique decodability of any strand output by `iterativeEncode11` (Algorithm 1 followed by
Section III-D decoding). -/
theorem decodeSeededDNA11_iterativeEncode11 {U : List Nucleotide → Prop} [DecidablePred U]
    {masks : Fin 4 → List (Fin 2048)} {blocks : List (Fin 2048)} {r : Fin 4}
    {dna : List Nucleotide} (henc : iterativeEncode11 U masks blocks = some (r, dna))
    (hlen : blocks.length ≤ (masks r).length) :
    decodeSeededDNA11 masks dna = some blocks := by
  obtain ⟨rfl, _, _⟩ := iterativeEncode11_satisfies_constraint henc
  exact decodeSeededDNA11_encodeWithSeed11 masks blocks r hlen

/-- Full 5-step decoding pipeline of Section III-D composing `decodeSeededDNA11` (Steps 1–4) with
source decoding `sourceDecode` (Step 5). -/
def decodeSeededDNA11WithSource {α : Type*} (sourceDecode : List (Fin 2048) → Option α)
    (masks : Fin 4 → List (Fin 2048)) (dna : List Nucleotide) : Option α :=
  (decodeSeededDNA11 masks dna).bind sourceDecode

/-- End-to-end unique decodability (Section III-D, Steps 1–5): if `sourceDecode` is a left inverse
of `sourceEncode`, then `decodeSeededDNA11WithSource` uniquely recovers the raw input file `x`. -/
theorem decodeSeededDNA11WithSource_encodeWithSeed11 {α : Type*}
    (sourceEncode : α → List (Fin 2048)) (sourceDecode : List (Fin 2048) → Option α)
    (hsource : ∀ x, sourceDecode (sourceEncode x) = some x)
    (masks : Fin 4 → List (Fin 2048)) (x : α) (r : Fin 4)
    (hlen : (sourceEncode x).length ≤ (masks r).length) :
    decodeSeededDNA11WithSource sourceDecode masks
      (encodeWithSeed11 masks (sourceEncode x) r) = some x := by
  simp [decodeSeededDNA11WithSource, decodeSeededDNA11_encodeWithSeed11 masks _ r hlen, hsource x]

/-- Chunking a DNA strand into fixed-length `m`-nt blocks (for `m > 0`) to decode the first
mapping method (`encodeWholeBaseM`, Section III-B.2 & III-D). -/
def chunkDNA (m : ℕ) (hm : 0 < m) : List Nucleotide → Option (List (Fin m → Nucleotide))
  | [] => some []
  | l =>
    if hlen : m ≤ l.length then
      have hlt : (l.drop m).length < l.length := by
        simp only [List.length_drop]
        omega
      (chunkDNA m hm (l.drop m)).map fun ws ↦
        (fun i : Fin m ↦ l[i.val]'(Nat.lt_of_lt_of_le i.isLt hlen)) :: ws
    else
      none
termination_by l => l.length

/-- `chunkDNA` recovers the exact list of length-`m` blocks from `concatBlocks ws`. -/
theorem chunkDNA_concatBlocks {m : ℕ} (hm : 0 < m) (ws : List (Fin m → Nucleotide)) :
    chunkDNA m hm (concatBlocks ws) = some ws := by
  induction ws with
  | nil =>
    rw [concatBlocks_nil]
    unfold chunkDNA
    rfl
  | cons w ws ih =>
    rw [concatBlocks_cons]
    have hne : List.ofFn w ++ concatBlocks ws ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp at hlen
      omega
    cases hlist : List.ofFn w ++ concatBlocks ws with
    | nil => exact absurd hlist hne
    | cons a as =>
      conv_lhs => unfold chunkDNA
      have hlen_ge : m ≤ (a :: as).length := by
        rw [← hlist, List.length_append, List.length_ofFn]
        omega
      have hdrop : (a :: as).drop m = concatBlocks ws := by
        rw [← hlist, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
          List.nil_append]
      have hblock :
          (fun i : Fin m ↦ (a :: as)[i.val]'(Nat.lt_of_lt_of_le i.isLt hlen_ge)) = w := by
        funext i
        have hidx : i.val < (List.ofFn w ++ concatBlocks ws).length := by
          rw [hlist]; exact Nat.lt_of_lt_of_le i.isLt hlen_ge
        have heq : (a :: as)[i.val]'(Nat.lt_of_lt_of_le i.isLt hlen_ge) =
            (List.ofFn w ++ concatBlocks ws)[i.val]'hidx := by
          simp [hlist]
        rw [heq, List.getElem_append_left (by simp)]
        simp
      simp only [hlen_ge, ↓reduceDIte, hdrop, ih, Option.map_some, hblock]

/-- Unique decoder for the first mapping method (`encodeWholeBaseM`, Section III-B.2 & III-D) given
any injective block table `blockMap : Fin (mArySize m) → (Fin m → Nucleotide)`. -/
def decodeWholeBaseM {m : ℕ} (hm : 0 < m) (blockMap : Fin (mArySize m) → (Fin m → Nucleotide))
    (dna : List Nucleotide) : Option ℕ :=
  (chunkDNA m hm dna).bind fun chunks ↦
    (chunks.mapM fun w ↦
      (List.finRange (mArySize m)).find? fun s ↦ decide (blockMap s = w)).map
      (baseMToNat (mArySize m))

/-- End-to-end unique decodability of the first mapping method (`encodeWholeBaseM`) for any
injective block table `blockMap` whenever `n < (mArySize m) ^ len`. -/
theorem decodeWholeBaseM_encodeWholeBaseM {m : ℕ} (hm : 0 < m)
    {blockMap : Fin (mArySize m) → (Fin m → Nucleotide)} (hinj : Function.Injective blockMap)
    (len n : ℕ) (hn : n < (mArySize m) ^ len) :
    decodeWholeBaseM hm blockMap (encodeWholeBaseM blockMap len n) = some n := by
  unfold decodeWholeBaseM
  rw [encodeWholeBaseM_def, chunkDNA_concatBlocks hm, Option.bind_some]
  have hmapM :
      ∀ syms : List (Fin (mArySize m)),
        (syms.map blockMap).mapM
            (fun w ↦ (List.finRange (mArySize m)).find? fun s ↦ decide (blockMap s = w)) =
          some syms := by
    intro syms
    induction syms with
    | nil => rfl
    | cons s syms ih =>
      simp [List.mapM_cons,
        find?_eq_some_of_injective hinj (List.nodup_finRange _) (List.mem_finRange s), ih]
  rw [hmapM, Option.map_some, baseMToNat_natToBaseM _ (mArySize_pos m) len n hn]

/-- Joint non-vacuity witness for Algorithm 1 (`iterativeEncode11`), biochemical constraints
(`SatisfiesBiochemicalConstraints`), primer avoidance (`AvoidsPrimerPattern`), and Section III-D
unique decoding (`decodeSeededDNA11`): on a concrete 11-bit block sequence and mask family,
`iterativeEncode11` produces a strand simultaneously satisfying $\alpha = 0.05$ GC-balance,
maximum run-length $m = 3$, avoidance of primer `[C, C, C]`, and exact round-trip decoding. -/
theorem exists_iterativeEncode11_biochemical_and_primer :
    let primer : List Nucleotide := [nucleotideC, nucleotideC, nucleotideC]
    let blocks : List (Fin 2048) := [⟨0, by decide⟩, ⟨1000, by decide⟩, ⟨2047, by decide⟩]
    let masks : Fin 4 → List (Fin 2048) := fun r ↦
      match r.val with
      | 0 => [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
      | 1 => [⟨512, by decide⟩, ⟨1024, by decide⟩, ⟨256, by decide⟩]
      | 2 => [⟨17, by decide⟩, ⟨42, by decide⟩, ⟨99, by decide⟩]
      | _ => [⟨123, by decide⟩, ⟨456, by decide⟩, ⟨789, by decide⟩]
    let U : List Nucleotide → Prop := fun v ↦
      (9 : ℕ) * v.length ≤ 20 * gcCount v ∧ 20 * gcCount v ≤ 11 * v.length ∧
        SatisfiesMaxRunLength 3 v ∧ AvoidsPrimerPattern primer v
    ∃ r dna,
      iterativeEncode11 U masks blocks = some (r, dna) ∧
        SatisfiesBiochemicalConstraints (1 / 20) 3 dna ∧
        AvoidsPrimerPattern primer dna ∧
        decodeSeededDNA11 masks dna = some blocks := by
  intro primer blocks masks U
  have h0 : U (encodeWithSeed11 masks blocks 0) := by
    have hgc : gcCount (encodeWithSeed11 masks blocks 0) = 10 := by decide
    have hlen : (encodeWithSeed11 masks blocks 0).length = 19 := by decide
    have hrun : SatisfiesMaxRunLength 3 (encodeWithSeed11 masks blocks 0) :=
      satisfiesMaxRunLength_three_encodeWithSeed11 masks blocks 0
    have hprim : AvoidsPrimerPattern primer (encodeWithSeed11 masks blocks 0) := by decide
    exact ⟨by omega, by omega, hrun, hprim⟩
  have henc : iterativeEncode11 U masks blocks = some (0, encodeWithSeed11 masks blocks 0) := by
    unfold iterativeEncode11
    have hfin : List.finRange 4 = [0, 1, 2, 3] := rfl
    rw [hfin, List.findSome?_cons]
    have hver : verifyDNA U (encodeWithSeed11 masks blocks 0) = true :=
      (verifyDNA_eq_true_iff U _).mpr h0
    simp [hver]
  refine ⟨0, encodeWithSeed11 masks blocks 0, henc, ⟨?_, h0.2.2.1⟩, h0.2.2.2, ?_⟩
  · have hne : encodeWithSeed11 masks blocks 0 ≠ [] := by simp [encodeWithSeed11]
    rw [isGCBalanced_iff_gcCount_bounds (1 / 20) hne]
    have h1 : (9 : ℝ) * ((encodeWithSeed11 masks blocks 0).length : ℝ) ≤
        20 * (gcCount (encodeWithSeed11 masks blocks 0) : ℝ) := by exact_mod_cast h0.1
    have h2 : 20 * (gcCount (encodeWithSeed11 masks blocks 0) : ℝ) ≤
        11 * ((encodeWithSeed11 masks blocks 0).length : ℝ) := by exact_mod_cast h0.2.1
    constructor <;> linarith
  · exact decodeSeededDNA11_iterativeEncode11 henc (by decide)

end Papers.arxiv_2103_03540
