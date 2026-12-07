module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14197.TernaryQueue

import Mathlib.Data.Finset.Interval

/-!
# Bitmask Trie DP and SWAR Popcount for Ternary Twin Counting

Evaluable bitmask-vectorized queue-trie dynamic programming (`MaskTrie`, `stepMT`, `stepRevMT`,
`collectPairs`, `dcCountTree`, `pop256`, `evalRightChunk`, `evalAllChunks`) and exactness of
the SWAR popcount (`pop256_eq`, `pop243_eq`) used for Table 3 and
Theorem 1.1 of Dudek–Grytczuk–Ruciński, *Long twins in random words*
(`arXiv:2112.14197v3`).
-/

public section

namespace Papers.arxiv_2112_14197

/-! ### 1. Evaluable `MaskTrie` and SWAR Popcount Definitions -/

/-- Strict evaluation helper forcing a triple of natural numbers before applying `k`. -/
@[expose] def forceNat3 {α : Type} (p : ℕ × ℕ × ℕ) (k : ℕ → ℕ → ℕ → α) : α :=
  match p with
  | (a, b, c) =>
    forceNat a fun a' ↦ forceNat b fun b' ↦ forceNat c fun c' ↦ k a' b' c'

@[simp]
lemma forceNat3_eq {α : Type} (p : ℕ × ℕ × ℕ) (k : ℕ → ℕ → ℕ → α) :
    forceNat3 p k = k p.1 p.2.1 p.2.2 := by
  rcases p with ⟨a, b, c⟩
  simp [forceNat3]

/-- Bitmask-packed queue-state trie storing 4 cumulative threshold masks `(b0, b1, b2, b3)`
for `m ≥ 0, 1, 2, 3`. -/
inductive MaskTrie where
  | empty
  | node (b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie)

/-- Threshold-0 bitmask at the root of a `MaskTrie`. -/
@[expose] def mtB0 : MaskTrie → ℕ | .empty => 0 | .node b0 _ _ _ _ _ _ => b0
/-- Threshold-1 bitmask at the root of a `MaskTrie`. -/
@[expose] def mtB1 : MaskTrie → ℕ | .empty => 0 | .node _ b1 _ _ _ _ _ => b1
/-- Threshold-2 bitmask at the root of a `MaskTrie`. -/
@[expose] def mtB2 : MaskTrie → ℕ | .empty => 0 | .node _ _ b2 _ _ _ _ => b2
/-- Threshold-3 bitmask at the root of a `MaskTrie`. -/
@[expose] def mtB3 : MaskTrie → ℕ | .empty => 0 | .node _ _ _ b3 _ _ _ => b3
/-- Child `0` subtree of a `MaskTrie`. -/
@[expose] def mtC0 : MaskTrie → MaskTrie | .empty => .empty | .node _ _ _ _ c0 _ _ => c0
/-- Child `1` subtree of a `MaskTrie`. -/
@[expose] def mtC1 : MaskTrie → MaskTrie | .empty => .empty | .node _ _ _ _ _ c1 _ => c1
/-- Child `2` subtree of a `MaskTrie`. -/
@[expose] def mtC2 : MaskTrie → MaskTrie | .empty => .empty | .node _ _ _ _ _ _ c2 => c2

/-- Return `true` iff a `MaskTrie` is `.empty`. -/
@[expose] def isMtEmpty : MaskTrie → Bool
  | .empty => true
  | .node _ _ _ _ _ _ _ => false

/-- Bitmask-vectorized queue-pop step across masks `(m0, m1, m2)` for symbols `0, 1, 2`. -/
@[expose] def popStepMT (m0 m1 m2 : ℕ) : MaskTrie → MaskTrie
  | .empty => .empty
  | .node b0 b1 b2 b3 c0 c1 c2 =>
    forceNat (b3 ||| (mtB2 c0 &&& m0) ||| (mtB2 c1 &&& m1) ||| (mtB2 c2 &&& m2)) fun nb3 ↦
    forceNat (b2 ||| (mtB1 c0 &&& m0) ||| (mtB1 c1 &&& m1) ||| (mtB1 c2 &&& m2) ||| nb3)
      fun nb2 ↦
    forceNat (b1 ||| (mtB0 c0 &&& m0) ||| (mtB0 c1 &&& m1) ||| (mtB0 c2 &&& m2) ||| nb2)
      fun nb1 ↦
    MaskTrie.node (b0 ||| nb1) nb1 nb2 nb3
      (popStepMT m0 m1 m2 c0)
      (popStepMT m0 m1 m2 c1)
      (popStepMT m0 m1 m2 c2)

/-- Merge `src` masked by `m` via bitwise OR into `dst`. -/
@[expose] def orFilterMT (m : ℕ) : MaskTrie → MaskTrie → MaskTrie
  | .empty, dst => dst
  | .node a0 a1 a2 a3 ac0 ac1 ac2, .empty =>
    forceNat (a0 &&& m) fun b0 ↦
    match Nat.beq b0 0 with
    | true =>
      let nc0 := orFilterMT m ac0 .empty
      let nc1 := orFilterMT m ac1 .empty
      let nc2 := orFilterMT m ac2 .empty
      if isMtEmpty nc0 && isMtEmpty nc1 && isMtEmpty nc2 then .empty
      else MaskTrie.node 0 0 0 0 nc0 nc1 nc2
    | false =>
      forceNat (a1 &&& m) fun b1 ↦
      forceNat (a2 &&& m) fun b2 ↦
      forceNat (a3 &&& m) fun b3 ↦
      MaskTrie.node b0 b1 b2 b3
        (orFilterMT m ac0 .empty)
        (orFilterMT m ac1 .empty)
        (orFilterMT m ac2 .empty)
  | .node a0 a1 a2 a3 ac0 ac1 ac2, .node d0 d1 d2 d3 dc0 dc1 dc2 =>
    forceNat (d0 ||| (a0 &&& m)) fun b0 ↦
    forceNat (d1 ||| (a1 &&& m)) fun b1 ↦
    forceNat (d2 ||| (a2 &&& m)) fun b2 ↦
    forceNat (d3 ||| (a3 &&& m)) fun b3 ↦
    MaskTrie.node b0 b1 b2 b3
      (orFilterMT m ac0 dc0)
      (orFilterMT m ac1 dc1)
      (orFilterMT m ac2 dc2)

/-- Bitmask-vectorized reverse queue-trie transition under symbol masks `(m0, m1, m2)`. -/
@[expose] def stepRevMT (m0 m1 m2 : ℕ) (mt : MaskTrie) : MaskTrie :=
  match popStepMT m0 m1 m2 mt with
  | .empty => .empty
  | .node b0 b1 b2 b3 c0 c1 c2 =>
    MaskTrie.node b0 b1 b2 b3
      (orFilterMT m0 mt c0)
      (orFilterMT m1 mt c1)
      (orFilterMT m2 mt c2)

/-- Recursive 4-way bitmask-vectorized forward queue-trie step up to depth `d`. -/
@[expose] def stepMaskTrie4 (m0 m1 m2 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → MaskTrie → MaskTrie → MaskTrie → MaskTrie → MaskTrie
  | 0, _, _, _, _, _, _, _, _ => .empty
  | _, p0, p1, p2, p3, .empty, .empty, .empty, .empty =>
    match Nat.beq p0 0 with
    | true => .empty
    | false => MaskTrie.node p0 p1 p2 p3 .empty .empty .empty
  | d + 1, p0, p1, p2, p3, mt, n0, n1, n2 =>
    let b0 := mtB0 mt
    let b1 := mtB1 mt
    let b2 := mtB2 mt
    let b3 := mtB3 mt
    forceNat (b3 ||| p3 ||| (mtB2 n0 &&& m0) ||| (mtB2 n1 &&& m1) ||| (mtB2 n2 &&& m2)) fun nb3 ↦
    forceNat (b2 ||| p2 ||| (mtB1 n0 &&& m0) ||| (mtB1 n1 &&& m1) ||| (mtB1 n2 &&& m2) ||| nb3)
      fun nb2 ↦
    forceNat (b1 ||| p1 ||| (mtB0 n0 &&& m0) ||| (mtB0 n1 &&& m1) ||| (mtB0 n2 &&& m2) ||| nb2)
      fun nb1 ↦
    forceNat (b0 ||| p0 ||| nb1) fun nb0 ↦
    let nc0 := stepMaskTrie4 m0 m1 m2 d (b0 &&& m0) (b1 &&& m0) (b2 &&& m0) (b3 &&& m0)
      (mtC0 mt) (mtC0 n0) (mtC0 n1) (mtC0 n2)
    let nc1 := stepMaskTrie4 m0 m1 m2 d (b0 &&& m1) (b1 &&& m1) (b2 &&& m1) (b3 &&& m1)
      (mtC1 mt) (mtC1 n0) (mtC1 n1) (mtC1 n2)
    let nc2 := stepMaskTrie4 m0 m1 m2 d (b0 &&& m2) (b1 &&& m2) (b2 &&& m2) (b3 &&& m2)
      (mtC2 mt) (mtC2 n0) (mtC2 n1) (mtC2 n2)
    if Nat.beq nb0 0 && isMtEmpty nc0 && isMtEmpty nc1 && isMtEmpty nc2 then
      .empty
    else
      MaskTrie.node nb0 nb1 nb2 nb3 nc0 nc1 nc2

/-- Bitmask-vectorized forward queue-trie step of depth bound `d` for masks `(m0, m1, m2)`. -/
@[expose] def stepMT (d m0 m1 m2 : ℕ) (mt : MaskTrie) : MaskTrie :=
  match mt with
  | .empty => .empty
  | .node _ _ _ _ c0 c1 c2 => stepMaskTrie4 m0 m1 m2 d 0 0 0 0 mt c0 c1 c2

/-- Auxiliary tripling loop constructing periodic positional bitmasks. -/
@[expose] def buildPosMasksAux (sz : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, m0, m1, m2 => (m0, m1, m2)
  | len + 1, m0, m1, m2 =>
    forceNat (m0 <<< sz) fun m0s1 ↦
    forceNat (m0s1 <<< sz) fun m0s2 ↦
    forceNat (m0 ||| m0s1 ||| m0s2) fun nm0 ↦
    forceNat (m1 <<< sz) fun m1s1 ↦
    forceNat (m1s1 <<< sz) fun m1s2 ↦
    forceNat (m1 ||| m1s1 ||| m1s2) fun nm1 ↦
    forceNat (m2 <<< sz) fun m2s1 ↦
    forceNat (m2s1 <<< sz) fun m2s2 ↦
    forceNat (m2 ||| m2s1 ||| m2s2) fun nm2 ↦
      buildPosMasksAux (3 * sz) len nm0 nm1 nm2

/-- Bitmasks `(m0, m1, m2)` indicating which length-`R` ternary words have symbol `0, 1, 2`
at position `k`. -/
@[expose] def posMasks (R k : ℕ) : ℕ × ℕ × ℕ :=
  forceNat (3 ^ k) fun block ↦
  forceNat (2 ^ block - 1) fun b0 ↦
  forceNat (b0 <<< block) fun b1 ↦
  forceNat (b1 <<< block) fun b2 ↦
  buildPosMasksAux (3 * block) (R - k - 1) b0 b1 b2

/-- Initial `MaskTrie` with mask `allOnes` at the empty queue key. -/
@[expose] def initMaskTrie (allOnes : ℕ) : MaskTrie :=
  .node allOnes 0 0 0 .empty .empty .empty

/-- Apply one reverse queue-trie transition for fixed symbol `c` across `allOnes` words. -/
@[expose] def stepRevSingle (allOnes : ℕ) (c : ℕ) (mt : MaskTrie) : MaskTrie :=
  match c with
  | 0 => stepRevMT allOnes 0 0 mt
  | 1 => stepRevMT 0 allOnes 0 mt
  | _ => stepRevMT 0 0 allOnes mt

/-- Iterate `stepRevMT` over the remaining `k` suffix positions for length-`K` words. -/
@[expose] def buildRightChunkAux (K : ℕ) : ℕ → MaskTrie → MaskTrie
  | 0, mt => mt
  | k + 1, mt =>
    forceNat3 (posMasks K k) fun m0 m1 m2 ↦
    buildRightChunkAux K k (stepRevMT m0 m1 m2 mt)

/-- Apply `n` reverse single-symbol transitions determined by the base-3 digits of `q`. -/
@[expose] def stepRevPref (allOnes : ℕ) : ℕ → ℕ → MaskTrie → MaskTrie
  | 0, _, mt => mt
  | n + 1, q, mt => stepRevSingle allOnes (q % 3) (stepRevPref allOnes n (q / 3) mt)

/-- Build the right-half `MaskTrie` for length `R` and right-chunk index `c`. -/
@[expose] def buildRightChunkTrie (R c : ℕ) : MaskTrie :=
  if R ≤ 5 then
    forceNat (2 ^ (3 ^ R) - 1) fun allOnes ↦
    buildRightChunkAux R R (initMaskTrie allOnes)
  else
    let prefLen := R - 5
    forceNat (2 ^ 243 - 1) fun allOnes ↦
    buildRightChunkAux 5 5 (stepRevPref allOnes prefLen c (initMaskTrie allOnes))

/-- Compute symbol bitmasks `(m0, m1, m2)` at index `pos` across a batch of left words. -/
@[expose] def buildLeftMasksStep : List (List (Fin 3) × ℕ) → ℕ → ℕ × ℕ × ℕ
  | [], _ => (0, 0, 0)
  | (w, _) :: ws, pos =>
    forceNat3 (buildLeftMasksStep ws pos) fun nm0 nm1 nm2 ↦
    match (w.getD pos 0).val with
    | 0 => (1 + 2 * nm0, 2 * nm1, 2 * nm2)
    | 1 => (2 * nm0, 1 + 2 * nm1, 2 * nm2)
    | _ => (2 * nm0, 2 * nm1, 1 + 2 * nm2)

/-- Auxiliary loop advancing the left-half `MaskTrie` across `rem` remaining positions. -/
@[expose] def buildLeftMaskTrieAux (words : List (List (Fin 3) × ℕ)) (L : ℕ) :
    ℕ → MaskTrie → MaskTrie
  | 0, mt => mt
  | rem + 1, mt =>
    forceNat (L - (rem + 1)) fun pos ↦
    forceNat3 (buildLeftMasksStep words pos) fun m0 m1 m2 ↦
    buildLeftMaskTrieAux words L rem (stepMT (L + 2) m0 m1 m2 mt)

/-- Build the forward `MaskTrie` for a list of weighted length-`L` left words. -/
@[expose] def buildLeftMaskTrie (words : List (List (Fin 3) × ℕ)) (L : ℕ) : MaskTrie :=
  forceNat (2 ^ words.length - 1) fun allOnes ↦
  buildLeftMaskTrieAux words L L (initMaskTrie allOnes)

/-- Select cumulative bitmask `b0, b1, b2, b3` by required excess `req`. -/
@[expose] def selCum (req b0 b1 b2 b3 : ℕ) : ℕ :=
  match req with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => 0

/-- Select exact-layer bitmask `e0, e1, e2, e3` by required excess `req`. -/
@[expose] def selExact (req e0 e1 e2 e3 : ℕ) : ℕ :=
  match req with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | _ => 0

/-- Push matching `(leftMask, rightMask)` pairs for thresholds `base, base - 1, base - 2, base - 3`
onto the 4 accumulator lists `qs`. -/
@[expose] def pushPair4 (base rb0 rb1 rb2 rb3 re0 re1 re2 : ℕ)
    (lm haveLen : ℕ)
    (qs : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) :
    List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) :=
  match Nat.beq lm 0 with
  | true => qs
  | false =>
    let (q0, q1, q2, q3) := qs
    forceNat (if Nat.ble base haveLen then rb0 else selCum (base - haveLen) rb0 rb1 rb2 rb3)
      fun r0 ↦
    let q0' := if Nat.beq r0 0 then q0 else (lm, r0) :: q0
    forceNat (if Nat.ble haveLen (base - 1) then selExact (base - 1 - haveLen) re0 re1 re2 rb3
      else 0) fun r1 ↦
    let q1' := if Nat.beq r1 0 then q1 else (lm, r1) :: q1
    forceNat (if Nat.ble haveLen (base - 2) then selExact (base - 2 - haveLen) re0 re1 re2 rb3
      else 0) fun r2 ↦
    let q2' := if Nat.beq r2 0 then q2 else (lm, r2) :: q2
    forceNat (if Nat.ble haveLen (base - 3) then selExact (base - 3 - haveLen) re0 re1 re2 rb3
      else 0) fun r3 ↦
    let q3' := if Nat.beq r3 0 then q3 else (lm, r3) :: q3
    (q0', q1', q2', q3')

/-- Traverse aligned left and right `MaskTrie`s to collect `(leftMask, rightMask)` pairs for
thresholds `base, base - 1, base - 2, base - 3`. -/
@[expose] def collectPairs (base : ℕ) : ℕ → MaskTrie → MaskTrie →
    List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) →
    List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)
  | _, .empty, _, acc => acc
  | _, _, .empty, acc => acc
  | len, .node lb0 lb1 lb2 lb3 lc0 lc1 lc2, .node rb0 rb1 rb2 rb3 rc0 rc1 rc2, acc =>
    let acc2 := collectPairs base (len + 1) lc2 rc2 acc
    let acc1 := collectPairs base (len + 1) lc1 rc1 acc2
    let acc0 := collectPairs base (len + 1) lc0 rc0 acc1
    forceNat (lb2 ^^^ lb3) fun le2 ↦
    forceNat (lb1 ^^^ lb2) fun le1 ↦
    forceNat (lb0 ^^^ lb1) fun le0 ↦
    forceNat (rb2 ^^^ rb3) fun re2 ↦
    forceNat (rb1 ^^^ rb2) fun re1 ↦
    forceNat (rb0 ^^^ rb1) fun re0 ↦
    let qs3 := pushPair4 base rb0 rb1 rb2 rb3 re0 re1 re2 lb3 (len + 3) acc0
    let qs2 := pushPair4 base rb0 rb1 rb2 rb3 re0 re1 re2 le2 (len + 2) qs3
    let qs1 := pushPair4 base rb0 rb1 rb2 rb3 re0 re1 re2 le1 (len + 1) qs2
    pushPair4 base rb0 rb1 rb2 rb3 re0 re1 re2 le0 len qs1

/-- 256-bit SWAR mask `0x5555...` selecting alternating bits. -/
@[expose] def swarM1 : ℕ := 0x5555555555555555555555555555555555555555555555555555555555555555
/-- 256-bit SWAR mask `0x3333...` selecting alternating 2-bit pairs. -/
@[expose] def swarM2 : ℕ := 0x3333333333333333333333333333333333333333333333333333333333333333
/-- 256-bit SWAR mask `0x0f0f...` selecting alternating 4-bit nibbles. -/
@[expose] def swarM4 : ℕ := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
/-- 256-bit SWAR mask `0x00ff...` selecting alternating bytes. -/
@[expose] def swarM8 : ℕ := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
/-- 256-bit SWAR mask `0x0000ffff...` selecting alternating 16-bit halfwords. -/
@[expose] def swarM16 : ℕ := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
/-- 256-bit SWAR mask `0x00000000ffffffff...` selecting alternating 32-bit words. -/
@[expose] def swarM32 : ℕ := 0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
/-- 256-bit SWAR mask `0x0000000000000000ffffffffffffffff...` selecting alternating 64-bit limbs. -/
@[expose] def swarM64 : ℕ := 0x0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff

/-- Branch-free SWAR population count for 256-bit natural numbers. -/
@[expose] def pop256 (x : ℕ) : ℕ :=
  forceNat ((x &&& swarM1) + ((x / 2) &&& swarM1)) fun x1 ↦
  forceNat ((x1 &&& swarM2) + ((x1 / 4) &&& swarM2)) fun x2 ↦
  forceNat ((x2 + (x2 / 16)) &&& swarM4) fun x3 ↦
  forceNat ((x3 + (x3 / 256)) &&& swarM8) fun x4 ↦
  forceNat ((x4 + (x4 / 0x10000)) &&& swarM16) fun x5 ↦
  forceNat ((x5 + (x5 / 0x100000000)) &&& swarM32) fun x6 ↦
  forceNat ((x6 + (x6 / 0x10000000000000000)) &&& swarM64) fun x7 ↦
  (x7 % 0x100000000000000000000000000000000) +
    (x7 / 0x100000000000000000000000000000000)

/-- Fast-path population count for `sz`-bit masks (`full = 2 ^ sz - 1`, `sz ≤ 243`). -/
@[expose] def pop243 (full sz x : ℕ) : ℕ :=
  if Nat.beq x 0 then 0 else if Nat.beq x full then sz else pop256 x

/-- Partition `(leftMask, rightMask)` pairs across left/right subtrees and accumulate full-subtree
masks into `acc`. -/
@[expose] def splitPairsTail (loMask width allOnes : ℕ) :
    List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) →
    ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)
  | [], acc, ls, rs => (acc, ls, rs)
  | (lm, rm) :: rest, acc, ls, rs =>
    match Nat.beq lm allOnes with
    | true =>
      forceNat (acc ||| rm) fun acc' ↦
      splitPairsTail loMask width allOnes rest acc' ls rs
    | false =>
      forceNat (lm &&& loMask) fun l1 ↦
      forceNat (lm >>> width) fun l2 ↦
      let ls' := if Nat.beq l1 0 then ls else (l1, rm) :: ls
      let rs' := if Nat.beq l2 0 then rs else (l2, rm) :: rs
      splitPairsTail loMask width allOnes rest acc ls' rs'

/-- Bitwise OR all right-hand masks in a list of `(leftMask, rightMask)` pairs onto `acc`. -/
@[expose] def orPairs : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (_, rm) :: rest, acc =>
    forceNat (acc ||| rm) fun acc' ↦ orPairs rest acc'

/-- Binary weight tree indexing the left canonical word batch for divide-and-conquer counting. -/
inductive WtTree where
  | leaf (wt : ℕ)
  | node (len sumWt allOnes loMask : ℕ) (l r : WtTree)

/-- Sum of a list of natural numbers. -/
@[expose] def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + listSum xs

/-- Build a balanced binary `WtTree` of depth at most `depth` from leaf weights `wts`. -/
@[expose] def buildWtTree : ℕ → List ℕ → WtTree
  | _, [] => .leaf 0
  | _, [wt] => .leaf wt
  | 0, wt :: _ => .leaf wt
  | depth + 1, wts =>
    let n := wts.length
    let mid := n / 2
    let l := buildWtTree depth (wts.take mid)
    let r := buildWtTree depth (wts.drop mid)
    .node mid (listSum wts) (2 ^ n - 1) (2 ^ mid - 1) l r

/-- Divide-and-conquer weighted union-popcount evaluator over `WtTree` for 4 thresholds. -/
@[expose] def dcCountTree (full sz : ℕ) :
    WtTree →
    List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) →
    ℕ → ℕ → ℕ → ℕ →
    ℕ × ℕ × ℕ × ℕ
  | .leaf wt, p0, p1, p2, p3, a0, a1, a2, a3 =>
    forceNat (orPairs p0 a0) fun m0 ↦
    forceNat (if Nat.beq m0 full then full else m0 ||| orPairs p1 a1) fun m1 ↦
    forceNat (if Nat.beq m1 full then full else m1 ||| orPairs p2 a2) fun m2 ↦
    forceNat (if Nat.beq m2 full then full else m2 ||| orPairs p3 a3) fun m3 ↦
    forceNat (pop243 full sz m0) fun c0 ↦
    forceNat (if Nat.beq m1 m0 then c0 else pop243 full sz m1) fun c1 ↦
    forceNat (if Nat.beq m2 m1 then c1 else pop243 full sz m2) fun c2 ↦
    forceNat (if Nat.beq m3 m2 then c2 else pop243 full sz m3) fun c3 ↦
      (wt * c0, wt * c1, wt * c2, wt * c3)
  | .node mid sumWt allOnes loMask wL wR, p0, p1, p2, p3, a0, a1, a2, a3 =>
    let (na0, l0, r0) := splitPairsTail loMask mid allOnes p0 a0 [] []
    match Nat.beq na0 full with
    | true =>
      forceNat (sumWt * sz) fun tot ↦ (tot, tot, tot, tot)
    | false =>
      let (na1, l1, r1) := splitPairsTail loMask mid allOnes p1 a1 [] []
      let (na2, l2, r2) := splitPairsTail loMask mid allOnes p2 a2 [] []
      let (na3, l3, r3) := splitPairsTail loMask mid allOnes p3 a3 [] []
      match dcCountTree full sz wL l0 l1 l2 l3 na0 na1 na2 na3 with
      | (x0, x1, x2, x3) =>
        match dcCountTree full sz wR r0 r1 r2 r3 na0 na1 na2 na3 with
        | (y0, y1, y2, y3) =>
          forceNat (x0 + y0) fun z0 ↦
          forceNat (x1 + y1) fun z1 ↦
          forceNat (x2 + y2) fun z2 ↦
          forceNat (x3 + y3) fun z3 ↦ (z0, z1, z2, z3)

/-- Split a list into chunks of size at most `k` (bounded by recursion fuel). -/
@[expose] def chunksOf {α : Type} : ℕ → ℕ → List α → List (List α)
  | _, _, [] => []
  | 0, _, xs => [xs]
  | fuel + 1, k, xs => xs.take k :: chunksOf fuel k (xs.drop k)

/-- Evaluate the 4 cumulative twin counts for one batch `words` of left canonical words against
right-half trie `rt`. -/
@[expose] def evalSliceWithRT (L base sz full : ℕ) (rt : MaskTrie)
    (words : List (List (Fin 3) × ℕ)) : ℕ × ℕ × ℕ × ℕ :=
  let wtTree := buildWtTree 10 (words.map Prod.snd)
  let lt := buildLeftMaskTrie words L
  let (p0, p1, p2, p3) := collectPairs base 0 lt rt ([], [], [], [])
  dcCountTree full sz wtTree p0 p1 p2 p3 0 0 0 0

/-- Sum `evalSliceWithRT` across a list of left canonical word batches. -/
@[expose] def evalSlicesWithRT (L base sz full : ℕ) (rt : MaskTrie) :
    List (List (List (Fin 3) × ℕ)) → ℕ × ℕ × ℕ × ℕ
  | [] => (0, 0, 0, 0)
  | ws :: rest =>
    match evalSliceWithRT L base sz full rt ws with
    | (a0, a1, a2, a3) =>
      match evalSlicesWithRT L base sz full rt rest with
      | (b0, b1, b2, b3) =>
        forceNat (a0 + b0) fun z0 ↦
        forceNat (a1 + b1) fun z1 ↦
        forceNat (a2 + b2) fun z2 ↦
        forceNat (a3 + b3) fun z3 ↦ (z0, z1, z2, z3)

/-- Strict evaluation helper forcing a `MaskTrie` before passing it to `k`. -/
@[expose] def forceMTTree {α : Type} : MaskTrie → (MaskTrie → α) → α
  | .empty, k => k .empty
  | .node b0 b1 b2 b3 c0 c1 c2, k =>
    forceMTTree c0 fun c0' ↦
    forceMTTree c1 fun c1' ↦
    forceMTTree c2 fun c2' ↦
      k (.node b0 b1 b2 b3 c0' c1' c2')

/-- Evaluate the 4 cumulative twin counts for right-half chunk `c` at word length `s`. -/
@[expose] def evalRightChunk (s base chunkSz c : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let L := s / 2
  let R := s - L
  forceNat (if R ≤ 5 then 3 ^ R else 243) fun sz ↦
  forceNat (2 ^ sz - 1) fun full ↦
  forceMTTree (buildRightChunkTrie R c) fun rt ↦
  evalSlicesWithRT L base sz full rt (chunksOf 20 chunkSz (canonWords L))

/-- Componentwise addition on 4-tuples of natural numbers. -/
@[expose] def add4 (a b : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

/-- Sum `evalRightChunk` over chunks `0, 1, ..., n - 1`. -/
@[expose] def sumRightChunks (s base chunkSz : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | c + 1 => add4 (sumRightChunks s base chunkSz c) (evalRightChunk s base chunkSz c)

/-- Evaluate the 4 cumulative twin counts across all right-half chunks for length `s`. -/
@[expose] def evalAllChunks (s base chunkSz : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let R := s - s / 2
  let numChunks := if R ≤ 5 then 1 else 3 ^ (R - 5)
  sumRightChunks s base chunkSz numChunks

section MaskTrieAPI

@[simp] lemma mtB0_empty : mtB0 .empty = 0 := rfl
@[simp] lemma mtB1_empty : mtB1 .empty = 0 := rfl
@[simp] lemma mtB2_empty : mtB2 .empty = 0 := rfl
@[simp] lemma mtB3_empty : mtB3 .empty = 0 := rfl
@[simp] lemma mtC0_empty : mtC0 .empty = .empty := rfl
@[simp] lemma mtC1_empty : mtC1 .empty = .empty := rfl
@[simp] lemma mtC2_empty : mtC2 .empty = .empty := rfl

@[simp] lemma mtB0_node (b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) :
    mtB0 (.node b0 b1 b2 b3 c0 c1 c2) = b0 := rfl
@[simp] lemma mtB1_node (b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) :
    mtB1 (.node b0 b1 b2 b3 c0 c1 c2) = b1 := rfl
@[simp] lemma mtB2_node (b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) :
    mtB2 (.node b0 b1 b2 b3 c0 c1 c2) = b2 := rfl
@[simp] lemma mtB3_node (b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) :
    mtB3 (.node b0 b1 b2 b3 c0 c1 c2) = b3 := rfl
@[simp] lemma mtC0_node (b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) :
    mtC0 (.node b0 b1 b2 b3 c0 c1 c2) = c0 := rfl
@[simp] lemma mtC1_node (b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) :
    mtC1 (.node b0 b1 b2 b3 c0 c1 c2) = c1 := rfl
@[simp] lemma mtC2_node (b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) :
    mtC2 (.node b0 b1 b2 b3 c0 c1 c2) = c2 := rfl

@[simp] lemma isMtEmpty_empty : isMtEmpty .empty = true := rfl
@[simp] lemma isMtEmpty_node (b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) :
    isMtEmpty (.node b0 b1 b2 b3 c0 c1 c2) = false := rfl

lemma initMaskTrie_def (allOnes : ℕ) :
    initMaskTrie allOnes = .node allOnes 0 0 0 .empty .empty .empty := rfl

@[simp] lemma popStepMT_empty (m0 m1 m2 : ℕ) : popStepMT m0 m1 m2 .empty = .empty := rfl

lemma popStepMT_node (m0 m1 m2 b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) :
    popStepMT m0 m1 m2 (.node b0 b1 b2 b3 c0 c1 c2) =
      MaskTrie.node
        (b0 ||| (b1 ||| (mtB0 c0 &&& m0) ||| (mtB0 c1 &&& m1) ||| (mtB0 c2 &&& m2) |||
          (b2 ||| (mtB1 c0 &&& m0) ||| (mtB1 c1 &&& m1) ||| (mtB1 c2 &&& m2) |||
            (b3 ||| (mtB2 c0 &&& m0) ||| (mtB2 c1 &&& m1) ||| (mtB2 c2 &&& m2)))))
        (b1 ||| (mtB0 c0 &&& m0) ||| (mtB0 c1 &&& m1) ||| (mtB0 c2 &&& m2) |||
          (b2 ||| (mtB1 c0 &&& m0) ||| (mtB1 c1 &&& m1) ||| (mtB1 c2 &&& m2) |||
            (b3 ||| (mtB2 c0 &&& m0) ||| (mtB2 c1 &&& m1) ||| (mtB2 c2 &&& m2))))
        (b2 ||| (mtB1 c0 &&& m0) ||| (mtB1 c1 &&& m1) ||| (mtB1 c2 &&& m2) |||
          (b3 ||| (mtB2 c0 &&& m0) ||| (mtB2 c1 &&& m1) ||| (mtB2 c2 &&& m2)))
        (b3 ||| (mtB2 c0 &&& m0) ||| (mtB2 c1 &&& m1) ||| (mtB2 c2 &&& m2))
        (popStepMT m0 m1 m2 c0) (popStepMT m0 m1 m2 c1) (popStepMT m0 m1 m2 c2) := by
  dsimp only [popStepMT]
  simp only [forceNat_eq]

@[simp] lemma orFilterMT_empty (m : ℕ) (dst : MaskTrie) :
    orFilterMT m .empty dst = dst := rfl

lemma orFilterMT_node_empty (m a0 a1 a2 a3 : ℕ) (ac0 ac1 ac2 : MaskTrie) :
    orFilterMT m (.node a0 a1 a2 a3 ac0 ac1 ac2) .empty =
      match Nat.beq (a0 &&& m) 0 with
      | true =>
        let nc0 := orFilterMT m ac0 .empty
        let nc1 := orFilterMT m ac1 .empty
        let nc2 := orFilterMT m ac2 .empty
        if isMtEmpty nc0 && isMtEmpty nc1 && isMtEmpty nc2 then .empty
        else MaskTrie.node 0 0 0 0 nc0 nc1 nc2
      | false =>
        MaskTrie.node (a0 &&& m) (a1 &&& m) (a2 &&& m) (a3 &&& m)
          (orFilterMT m ac0 .empty) (orFilterMT m ac1 .empty) (orFilterMT m ac2 .empty) := by
  dsimp only [orFilterMT]
  simp only [forceNat_eq]

lemma orFilterMT_node_node (m a0 a1 a2 a3 : ℕ) (ac0 ac1 ac2 : MaskTrie)
    (d0 d1 d2 d3 : ℕ) (dc0 dc1 dc2 : MaskTrie) :
    orFilterMT m (.node a0 a1 a2 a3 ac0 ac1 ac2) (.node d0 d1 d2 d3 dc0 dc1 dc2) =
      MaskTrie.node (d0 ||| (a0 &&& m)) (d1 ||| (a1 &&& m))
        (d2 ||| (a2 &&& m)) (d3 ||| (a3 &&& m))
        (orFilterMT m ac0 dc0) (orFilterMT m ac1 dc1) (orFilterMT m ac2 dc2) := by
  dsimp only [orFilterMT]
  simp only [forceNat_eq]

@[simp] lemma stepRevMT_empty (m0 m1 m2 : ℕ) : stepRevMT m0 m1 m2 .empty = .empty := rfl

lemma stepRevMT_node (m0 m1 m2 b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) :
    stepRevMT m0 m1 m2 (.node b0 b1 b2 b3 c0 c1 c2) =
      MaskTrie.node
        (mtB0 (popStepMT m0 m1 m2 (.node b0 b1 b2 b3 c0 c1 c2)))
        (mtB1 (popStepMT m0 m1 m2 (.node b0 b1 b2 b3 c0 c1 c2)))
        (mtB2 (popStepMT m0 m1 m2 (.node b0 b1 b2 b3 c0 c1 c2)))
        (mtB3 (popStepMT m0 m1 m2 (.node b0 b1 b2 b3 c0 c1 c2)))
        (orFilterMT m0 (.node b0 b1 b2 b3 c0 c1 c2) (popStepMT m0 m1 m2 c0))
        (orFilterMT m1 (.node b0 b1 b2 b3 c0 c1 c2) (popStepMT m0 m1 m2 c1))
        (orFilterMT m2 (.node b0 b1 b2 b3 c0 c1 c2) (popStepMT m0 m1 m2 c2)) := by
  dsimp only [stepRevMT]
  rw [popStepMT_node]
  rfl

@[simp] lemma stepMaskTrie4_zero (m0 m1 m2 p0 p1 p2 p3 : ℕ) (mt n0 n1 n2 : MaskTrie) :
    stepMaskTrie4 m0 m1 m2 0 p0 p1 p2 p3 mt n0 n1 n2 = .empty := rfl

lemma stepMaskTrie4_empty_succ (m0 m1 m2 d p0 p1 p2 p3 : ℕ) :
    stepMaskTrie4 m0 m1 m2 (d + 1) p0 p1 p2 p3 .empty .empty .empty .empty =
      match Nat.beq p0 0 with
      | true => .empty
      | false => MaskTrie.node p0 p1 p2 p3 .empty .empty .empty := rfl

lemma stepMaskTrie4_succ (m0 m1 m2 d p0 p1 p2 p3 : ℕ) (mt n0 n1 n2 : MaskTrie)
    (hne : ¬ (mt = .empty ∧ n0 = .empty ∧ n1 = .empty ∧ n2 = .empty)) :
    stepMaskTrie4 m0 m1 m2 (d + 1) p0 p1 p2 p3 mt n0 n1 n2 =
      let b0 := mtB0 mt
      let b1 := mtB1 mt
      let b2 := mtB2 mt
      let b3 := mtB3 mt
      let nb3 := b3 ||| p3 ||| (mtB2 n0 &&& m0) ||| (mtB2 n1 &&& m1) ||| (mtB2 n2 &&& m2)
      let nb2 := b2 ||| p2 ||| (mtB1 n0 &&& m0) ||| (mtB1 n1 &&& m1) ||| (mtB1 n2 &&& m2) ||| nb3
      let nb1 := b1 ||| p1 ||| (mtB0 n0 &&& m0) ||| (mtB0 n1 &&& m1) ||| (mtB0 n2 &&& m2) ||| nb2
      let nb0 := b0 ||| p0 ||| nb1
      let nc0 := stepMaskTrie4 m0 m1 m2 d (b0 &&& m0) (b1 &&& m0) (b2 &&& m0) (b3 &&& m0)
        (mtC0 mt) (mtC0 n0) (mtC0 n1) (mtC0 n2)
      let nc1 := stepMaskTrie4 m0 m1 m2 d (b0 &&& m1) (b1 &&& m1) (b2 &&& m1) (b3 &&& m1)
        (mtC1 mt) (mtC1 n0) (mtC1 n1) (mtC1 n2)
      let nc2 := stepMaskTrie4 m0 m1 m2 d (b0 &&& m2) (b1 &&& m2) (b2 &&& m2) (b3 &&& m2)
        (mtC2 mt) (mtC2 n0) (mtC2 n1) (mtC2 n2)
      if Nat.beq nb0 0 && isMtEmpty nc0 && isMtEmpty nc1 && isMtEmpty nc2 then
        .empty
      else
        MaskTrie.node nb0 nb1 nb2 nb3 nc0 nc1 nc2 := by
  cases mt <;> cases n0 <;> cases n1 <;> cases n2 <;>
    first | exact absurd ⟨rfl, rfl, rfl, rfl⟩ hne |
      (dsimp only [stepMaskTrie4]; simp only [forceNat_eq])

@[simp] lemma stepMT_empty (d m0 m1 m2 : ℕ) : stepMT d m0 m1 m2 .empty = .empty := rfl

lemma stepMT_node (d m0 m1 m2 b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) :
    stepMT d m0 m1 m2 (.node b0 b1 b2 b3 c0 c1 c2) =
      stepMaskTrie4 m0 m1 m2 d 0 0 0 0 (.node b0 b1 b2 b3 c0 c1 c2) c0 c1 c2 := rfl

@[simp] lemma buildPosMasksAux_zero (sz b0 b1 b2 : ℕ) :
    buildPosMasksAux sz 0 b0 b1 b2 = (b0, b1, b2) := rfl

lemma buildPosMasksAux_succ (sz len b0 b1 b2 : ℕ) :
    buildPosMasksAux sz (len + 1) b0 b1 b2 =
      buildPosMasksAux (3 * sz) len
        (b0 ||| (b0 <<< sz) ||| ((b0 <<< sz) <<< sz))
        (b1 ||| (b1 <<< sz) ||| ((b1 <<< sz) <<< sz))
        (b2 ||| (b2 <<< sz) ||| ((b2 <<< sz) <<< sz)) := by
  dsimp only [buildPosMasksAux]
  simp only [forceNat_eq]

lemma posMasks_def (R k : ℕ) :
    posMasks R k =
      buildPosMasksAux (3 * 3 ^ k) (R - k - 1)
        (2 ^ 3 ^ k - 1) ((2 ^ 3 ^ k - 1) <<< 3 ^ k)
        (((2 ^ 3 ^ k - 1) <<< 3 ^ k) <<< 3 ^ k) := by
  dsimp only [posMasks]
  simp only [forceNat_eq]

@[simp] lemma stepRevSingle_zero (allOnes : ℕ) (mt : MaskTrie) :
    stepRevSingle allOnes 0 mt = stepRevMT allOnes 0 0 mt := rfl

@[simp] lemma stepRevSingle_one (allOnes : ℕ) (mt : MaskTrie) :
    stepRevSingle allOnes 1 mt = stepRevMT 0 allOnes 0 mt := rfl

@[simp] lemma stepRevSingle_two (allOnes : ℕ) (mt : MaskTrie) :
    stepRevSingle allOnes 2 mt = stepRevMT 0 0 allOnes mt := rfl

@[simp] lemma buildRightChunkAux_zero (K : ℕ) (mt : MaskTrie) :
    buildRightChunkAux K 0 mt = mt := rfl

lemma buildRightChunkAux_succ (K k : ℕ) (mt : MaskTrie) :
    buildRightChunkAux K (k + 1) mt =
      buildRightChunkAux K k
        (stepRevMT (posMasks K k).1 (posMasks K k).2.1 (posMasks K k).2.2 mt) := by
  dsimp only [buildRightChunkAux]
  simp only [forceNat3_eq]

@[simp] lemma stepRevPref_zero (allOnes q : ℕ) (mt : MaskTrie) :
    stepRevPref allOnes 0 q mt = mt := rfl

lemma stepRevPref_succ (allOnes n q : ℕ) (mt : MaskTrie) :
    stepRevPref allOnes (n + 1) q mt =
      stepRevSingle allOnes (q % 3) (stepRevPref allOnes n (q / 3) mt) := rfl

lemma buildRightChunkTrie_le {R c : ℕ} (h : R ≤ 5) :
    buildRightChunkTrie R c =
      buildRightChunkAux R R (initMaskTrie (2 ^ (3 ^ R) - 1)) := by
  dsimp only [buildRightChunkTrie]
  simp only [h, ↓reduceIte, forceNat_eq]

lemma buildRightChunkTrie_gt {R c : ℕ} (h : ¬ R ≤ 5) :
    buildRightChunkTrie R c =
      buildRightChunkAux 5 5
        (stepRevPref (2 ^ 243 - 1) (R - 5) c (initMaskTrie (2 ^ 243 - 1))) := by
  dsimp only [buildRightChunkTrie]
  simp only [h, ↓reduceIte, forceNat_eq]

@[simp] lemma buildLeftMasksStep_nil (pos : ℕ) :
    buildLeftMasksStep [] pos = (0, 0, 0) := rfl

lemma buildLeftMasksStep_cons (w : List (Fin 3)) (wt : ℕ)
    (ws : List (List (Fin 3) × ℕ)) (pos : ℕ) :
    buildLeftMasksStep ((w, wt) :: ws) pos =
      let nm := buildLeftMasksStep ws pos
      match (w.getD pos 0).val with
      | 0 => (1 + 2 * nm.1, 2 * nm.2.1, 2 * nm.2.2)
      | 1 => (2 * nm.1, 1 + 2 * nm.2.1, 2 * nm.2.2)
      | _ => (2 * nm.1, 2 * nm.2.1, 1 + 2 * nm.2.2) := by
  dsimp only [buildLeftMasksStep]
  simp only [forceNat3_eq]

@[simp] lemma buildLeftMaskTrieAux_zero (ws : List (List (Fin 3) × ℕ)) (L : ℕ)
    (mt : MaskTrie) : buildLeftMaskTrieAux ws L 0 mt = mt := rfl

lemma buildLeftMaskTrieAux_succ (ws : List (List (Fin 3) × ℕ)) (L rem : ℕ)
    (mt : MaskTrie) :
    buildLeftMaskTrieAux ws L (rem + 1) mt =
      let pos := L - (rem + 1)
      let m := buildLeftMasksStep ws pos
      buildLeftMaskTrieAux ws L rem (stepMT (L + 2) m.1 m.2.1 m.2.2 mt) := by
  dsimp only [buildLeftMaskTrieAux]
  simp only [forceNat_eq, forceNat3_eq]

lemma buildLeftMaskTrie_def (ws : List (List (Fin 3) × ℕ)) (L : ℕ) :
    buildLeftMaskTrie ws L =
      buildLeftMaskTrieAux ws L L (initMaskTrie (2 ^ ws.length - 1)) := by
  dsimp only [buildLeftMaskTrie]
  simp only [forceNat_eq]

@[simp] lemma selCum_zero (b0 b1 b2 b3 : ℕ) : selCum 0 b0 b1 b2 b3 = b0 := rfl
@[simp] lemma selCum_one (b0 b1 b2 b3 : ℕ) : selCum 1 b0 b1 b2 b3 = b1 := rfl
@[simp] lemma selCum_two (b0 b1 b2 b3 : ℕ) : selCum 2 b0 b1 b2 b3 = b2 := rfl
@[simp] lemma selCum_three (b0 b1 b2 b3 : ℕ) : selCum 3 b0 b1 b2 b3 = b3 := rfl

@[simp] lemma selExact_zero (e0 e1 e2 e3 : ℕ) : selExact 0 e0 e1 e2 e3 = e0 := rfl
@[simp] lemma selExact_one (e0 e1 e2 e3 : ℕ) : selExact 1 e0 e1 e2 e3 = e1 := rfl
@[simp] lemma selExact_two (e0 e1 e2 e3 : ℕ) : selExact 2 e0 e1 e2 e3 = e2 := rfl
@[simp] lemma selExact_three (e0 e1 e2 e3 : ℕ) : selExact 3 e0 e1 e2 e3 = e3 := rfl

@[simp] lemma pushPair4_zero (base rb0 rb1 rb2 rb3 re0 re1 re2 haveLen : ℕ)
    (qs : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) :
    pushPair4 base rb0 rb1 rb2 rb3 re0 re1 re2 0 haveLen qs = qs := rfl

lemma pushPair4_eq_of_ne_zero (base rb0 rb1 rb2 rb3 re0 re1 re2 lm haveLen : ℕ)
    (hlm : lm ≠ 0) (qs : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) :
    pushPair4 base rb0 rb1 rb2 rb3 re0 re1 re2 lm haveLen qs =
      let (q0, q1, q2, q3) := qs
      let r0 := if Nat.ble base haveLen then rb0 else selCum (base - haveLen) rb0 rb1 rb2 rb3
      let r1 := if Nat.ble haveLen (base - 1) then selExact (base - 1 - haveLen) re0 re1 re2 rb3
        else 0
      let r2 := if Nat.ble haveLen (base - 2) then selExact (base - 2 - haveLen) re0 re1 re2 rb3
        else 0
      let r3 := if Nat.ble haveLen (base - 3) then selExact (base - 3 - haveLen) re0 re1 re2 rb3
        else 0
      (if Nat.beq r0 0 then q0 else (lm, r0) :: q0,
       if Nat.beq r1 0 then q1 else (lm, r1) :: q1,
       if Nat.beq r2 0 then q2 else (lm, r2) :: q2,
       if Nat.beq r3 0 then q3 else (lm, r3) :: q3) := by
  cases lm with
  | zero => exact absurd rfl hlm
  | succ m =>
    dsimp only [pushPair4, Nat.beq]
    simp only [forceNat_eq]

@[simp] lemma collectPairs_empty_left (base len : ℕ) (rt : MaskTrie)
    (acc : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) :
    collectPairs base len .empty rt acc = acc := rfl

@[simp] lemma collectPairs_empty_right (base len : ℕ) (lt : MaskTrie)
    (acc : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) :
    collectPairs base len lt .empty acc = acc := by
  cases lt <;> rfl

lemma collectPairs_node (base len lb0 lb1 lb2 lb3 : ℕ) (lc0 lc1 lc2 : MaskTrie)
    (rb0 rb1 rb2 rb3 : ℕ) (rc0 rc1 rc2 : MaskTrie)
    (acc : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) :
    collectPairs base len (.node lb0 lb1 lb2 lb3 lc0 lc1 lc2)
        (.node rb0 rb1 rb2 rb3 rc0 rc1 rc2) acc =
      let acc2 := collectPairs base (len + 1) lc2 rc2 acc
      let acc1 := collectPairs base (len + 1) lc1 rc1 acc2
      let acc0 := collectPairs base (len + 1) lc0 rc0 acc1
      let re2 := rb2 ^^^ rb3
      let re1 := rb1 ^^^ rb2
      let re0 := rb0 ^^^ rb1
      let qs3 := pushPair4 base rb0 rb1 rb2 rb3 re0 re1 re2 lb3 (len + 3) acc0
      let qs2 := pushPair4 base rb0 rb1 rb2 rb3 re0 re1 re2 (lb2 ^^^ lb3) (len + 2) qs3
      let qs1 := pushPair4 base rb0 rb1 rb2 rb3 re0 re1 re2 (lb1 ^^^ lb2) (len + 1) qs2
      pushPair4 base rb0 rb1 rb2 rb3 re0 re1 re2 (lb0 ^^^ lb1) len qs1 := by
  dsimp only [collectPairs]
  simp only [forceNat_eq]

@[simp] lemma splitPairsTail_nil (loMask width allOnes acc : ℕ) (ls rs : List (ℕ × ℕ)) :
    splitPairsTail loMask width allOnes [] acc ls rs = (acc, ls, rs) := rfl

lemma splitPairsTail_cons (loMask width allOnes lm rm : ℕ) (rest : List (ℕ × ℕ))
    (acc : ℕ) (ls rs : List (ℕ × ℕ)) :
    splitPairsTail loMask width allOnes ((lm, rm) :: rest) acc ls rs =
      match Nat.beq lm allOnes with
      | true => splitPairsTail loMask width allOnes rest (acc ||| rm) ls rs
      | false =>
        let l1 := lm &&& loMask
        let l2 := lm >>> width
        let ls' := if Nat.beq l1 0 then ls else (l1, rm) :: ls
        let rs' := if Nat.beq l2 0 then rs else (l2, rm) :: rs
        splitPairsTail loMask width allOnes rest acc ls' rs' := by
  dsimp only [splitPairsTail]
  simp only [forceNat_eq]

@[simp] lemma orPairs_nil (acc : ℕ) : orPairs [] acc = acc := rfl

@[simp] lemma orPairs_cons (lm rm : ℕ) (rest : List (ℕ × ℕ)) (acc : ℕ) :
    orPairs ((lm, rm) :: rest) acc = orPairs rest (acc ||| rm) := by
  dsimp only [orPairs]
  simp only [forceNat_eq]

@[simp] lemma listSum_nil : listSum [] = 0 := rfl
@[simp] lemma listSum_cons (x : ℕ) (xs : List ℕ) : listSum (x :: xs) = x + listSum xs := rfl

@[simp] lemma buildWtTree_nil (d : ℕ) : buildWtTree d [] = .leaf 0 := by cases d <;> rfl
@[simp] lemma buildWtTree_singleton (d wt : ℕ) : buildWtTree d [wt] = .leaf wt := by cases d <;> rfl
@[simp] lemma buildWtTree_zero_cons (wt : ℕ) (wts : List ℕ) :
    buildWtTree 0 (wt :: wts) = .leaf wt := by
  cases wts <;> rfl

lemma buildWtTree_succ_cons_cons (depth a b : ℕ) (wts : List ℕ) :
    let xs := a :: b :: wts
    let n := xs.length
    let mid := n / 2
    buildWtTree (depth + 1) xs =
      .node mid (listSum xs) (2 ^ n - 1) (2 ^ mid - 1)
        (buildWtTree depth (xs.take mid)) (buildWtTree depth (xs.drop mid)) := rfl

lemma dcCountTree_leaf (full sz wt : ℕ) (p0 p1 p2 p3 : List (ℕ × ℕ)) (a0 a1 a2 a3 : ℕ) :
    dcCountTree full sz (.leaf wt) p0 p1 p2 p3 a0 a1 a2 a3 =
      let m0 := orPairs p0 a0
      let m1 := if Nat.beq m0 full then full else m0 ||| orPairs p1 a1
      let m2 := if Nat.beq m1 full then full else m1 ||| orPairs p2 a2
      let m3 := if Nat.beq m2 full then full else m2 ||| orPairs p3 a3
      let c0 := pop243 full sz m0
      let c1 := if Nat.beq m1 m0 then c0 else pop243 full sz m1
      let c2 := if Nat.beq m2 m1 then c1 else pop243 full sz m2
      let c3 := if Nat.beq m3 m2 then c2 else pop243 full sz m3
      (wt * c0, wt * c1, wt * c2, wt * c3) := by
  dsimp only [dcCountTree]
  simp only [forceNat_eq]

lemma dcCountTree_node (full sz mid sumWt allOnes loMask : ℕ) (wL wR : WtTree)
    (p0 p1 p2 p3 : List (ℕ × ℕ)) (a0 a1 a2 a3 : ℕ) :
    dcCountTree full sz (.node mid sumWt allOnes loMask wL wR) p0 p1 p2 p3 a0 a1 a2 a3 =
      let (na0, l0, r0) := splitPairsTail loMask mid allOnes p0 a0 [] []
      match Nat.beq na0 full with
      | true => (sumWt * sz, sumWt * sz, sumWt * sz, sumWt * sz)
      | false =>
        let (na1, l1, r1) := splitPairsTail loMask mid allOnes p1 a1 [] []
        let (na2, l2, r2) := splitPairsTail loMask mid allOnes p2 a2 [] []
        let (na3, l3, r3) := splitPairsTail loMask mid allOnes p3 a3 [] []
        let (x0, x1, x2, x3) := dcCountTree full sz wL l0 l1 l2 l3 na0 na1 na2 na3
        let (y0, y1, y2, y3) := dcCountTree full sz wR r0 r1 r2 r3 na0 na1 na2 na3
        (x0 + y0, x1 + y1, x2 + y2, x3 + y3) := by
  dsimp only [dcCountTree]
  simp only [forceNat_eq]

@[simp] lemma chunksOf_nil {α : Type} (fuel k : ℕ) : chunksOf (α := α) fuel k [] = [] := by
  cases fuel <;> rfl

lemma chunksOf_zero_cons {α : Type} (k : ℕ) (x : α) (xs : List α) :
    chunksOf 0 k (x :: xs) = [x :: xs] := rfl

lemma chunksOf_succ_cons {α : Type} (fuel k : ℕ) (x : α) (xs : List α) :
    chunksOf (fuel + 1) k (x :: xs) =
      (x :: xs).take k :: chunksOf fuel k ((x :: xs).drop k) := rfl

lemma evalSliceWithRT_def (L base sz full : ℕ) (rt : MaskTrie)
    (words : List (List (Fin 3) × ℕ)) :
    evalSliceWithRT L base sz full rt words =
      let wtTree := buildWtTree 10 (words.map Prod.snd)
      let lt := buildLeftMaskTrie words L
      let (p0, p1, p2, p3) := collectPairs base 0 lt rt ([], [], [], [])
      dcCountTree full sz wtTree p0 p1 p2 p3 0 0 0 0 := rfl

@[simp] lemma evalSlicesWithRT_nil (L base sz full : ℕ) (rt : MaskTrie) :
    evalSlicesWithRT L base sz full rt [] = (0, 0, 0, 0) := rfl

lemma evalSlicesWithRT_cons (L base sz full : ℕ) (rt : MaskTrie)
    (ws : List (List (Fin 3) × ℕ)) (rest : List (List (List (Fin 3) × ℕ))) :
    evalSlicesWithRT L base sz full rt (ws :: rest) =
      let a := evalSliceWithRT L base sz full rt ws
      let b := evalSlicesWithRT L base sz full rt rest
      (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2) := by
  dsimp only [evalSlicesWithRT]
  simp only [forceNat_eq]

@[simp] lemma forceMTTree_eq {α : Type} (mt : MaskTrie) (k : MaskTrie → α) :
    forceMTTree mt k = k mt := by
  induction mt generalizing k with
  | empty => rfl
  | node b0 b1 b2 b3 c0 c1 c2 ih0 ih1 ih2 =>
    dsimp only [forceMTTree]
    rw [ih0, ih1, ih2]

lemma evalRightChunk_def (s base chunkSz c : ℕ) :
    evalRightChunk s base chunkSz c =
      let L := s / 2
      let R := s - L
      let sz := if R ≤ 5 then 3 ^ R else 243
      evalSlicesWithRT L base sz (2 ^ sz - 1) (buildRightChunkTrie R c)
        (chunksOf 20 chunkSz (canonWords L)) := by
  dsimp only [evalRightChunk]
  simp only [forceNat_eq, forceMTTree_eq]

@[simp] lemma add4_apply (a b : ℕ × ℕ × ℕ × ℕ) :
    add4 a b = (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2) := rfl

@[simp] lemma sumRightChunks_zero (s base chunkSz : ℕ) :
    sumRightChunks s base chunkSz 0 = (0, 0, 0, 0) := rfl

@[simp] lemma sumRightChunks_succ (s base chunkSz c : ℕ) :
    sumRightChunks s base chunkSz (c + 1) =
      add4 (sumRightChunks s base chunkSz c) (evalRightChunk s base chunkSz c) := rfl

lemma evalAllChunks_def (s base chunkSz : ℕ) :
    evalAllChunks s base chunkSz =
      let R := s - s / 2
      let numChunks := if R ≤ 5 then 1 else 3 ^ (R - 5)
      sumRightChunks s base chunkSz numChunks := rfl

end MaskTrieAPI

/-! ### 2. SWAR Popcount Correctness (`pop256_eq`, `pop243_eq`) -/

/-- Exact bit-sum popcount on `n` bits. -/
def bitPopcount (n x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if x.testBit i then 1 else 0

lemma bitPopcount_def (n x : ℕ) :
    bitPopcount n x = ∑ i ∈ Finset.range n, if x.testBit i then 1 else 0 := by
  rfl

private def laneMask (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 ^ w - 1) + 2 ^ (2 * w) * laneMask w n

private def laneSum (w x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (x % 2 ^ w) + laneSum w (x / 2 ^ w) n

private lemma swarM1_eq : swarM1 = laneMask 1 128 := by decide +kernel
private lemma swarM2_eq : swarM2 = laneMask 2 64 := by decide +kernel
private lemma swarM4_eq : swarM4 = laneMask 4 32 := by decide +kernel
private lemma swarM8_eq : swarM8 = laneMask 8 16 := by decide +kernel
private lemma swarM16_eq : swarM16 = laneMask 16 8 := by decide +kernel
private lemma swarM32_eq : swarM32 = laneMask 32 4 := by decide +kernel
private lemma swarM64_eq : swarM64 = laneMask 64 2 := by decide +kernel

private lemma bitPopcount_eq_laneSum1 (x n : ℕ) :
    bitPopcount n x = laneSum 1 x n := by
  induction n generalizing x with
  | zero => simp [bitPopcount, laneSum]
  | succ n ih =>
    simp only [bitPopcount, Finset.sum_range_succ', Nat.testBit_zero, Nat.testBit_succ,
      laneSum, pow_one]
    have h0 : (if decide (x % 2 = 1) = true then 1 else 0) = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [h0, add_comm]
    congr 1
    simpa [bitPopcount] using ih (x / 2)

private def LanesBounded (w c : ℕ) : ℕ → ℕ → Prop
  | x, 0 => x = 0
  | x, n + 1 => x % 2 ^ w ≤ c ∧ LanesBounded w c (x / 2 ^ w) n

private lemma lanesBounded_of_lt {x n : ℕ} (hx : x < 2 ^ n) :
    LanesBounded 1 1 x n := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    exact Nat.lt_one_iff.mp hx
  | succ n ih =>
    simp only [LanesBounded, pow_one]
    refine ⟨by omega, ih ?_⟩
    rw [pow_succ'] at hx
    exact Nat.div_lt_of_lt_mul hx

private lemma testBit_two_pow_sub_one' {w i : ℕ} :
    (2 ^ w - 1).testBit i = decide (i < w) := by
  simp [Nat.testBit_two_pow_sub_one]

private lemma testBit_two_mul_add_lt2 (c n i : ℕ) (hc : c < 2) :
    (2 * n + c).testBit i = match i with | 0 => decide (c = 1) | k + 1 => n.testBit k := by
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp
  | succ k =>
    simp [Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt hc]

private lemma add_eq_or_of_testBit_disjoint :
    ∀ n a b : ℕ, a + b ≤ n →
      (∀ i, ¬ (a.testBit i = true ∧ b.testBit i = true)) → a + b = a ||| b := by
  intro n
  induction n with
  | zero =>
    intro a b hab _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; rfl
  | succ n ih =>
    intro a b hab hdisj
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; rfl
    · have ha0 : a % 2 + b % 2 < 2 := by
        have h := hdisj 0
        simp only [Nat.testBit_zero, decide_eq_true_eq] at h
        omega
      have hsub : a / 2 + b / 2 ≤ n := by omega
      have hdisj' : ∀ i, ¬ ((a / 2).testBit i = true ∧ (b / 2).testBit i = true) := by
        intro i
        simpa [Nat.testBit_succ] using hdisj (i + 1)
      have hrec := ih (a / 2) (b / 2) hsub hdisj'
      have hsum : a + b = 2 * (a / 2 + b / 2) + (a % 2 + b % 2) := by omega
      have hor : a ||| b = 2 * ((a / 2) ||| (b / 2)) + (a % 2 + b % 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [testBit_two_mul_add_lt2 _ _ _ ha0]
        cases i with
        | zero =>
          rw [Nat.testBit_or]
          simp only [Nat.testBit_zero]
          have h := hdisj 0
          simp only [Nat.testBit_zero, decide_eq_true_eq] at h
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all
        | succ k =>
          dsimp only
          rw [Nat.testBit_or, Nat.testBit_or]
          simp only [Nat.testBit_succ]
      rw [hsum, hor, hrec]

private lemma and_laneMask_step (w x m : ℕ) :
    (x &&& ((2 ^ w - 1) + 2 ^ (2 * w) * m)) =
      (x % 2 ^ w) + 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& m) := by
  have hL : (2 ^ w - 1) + 2 ^ (2 * w) * m = (2 ^ w - 1) ||| (m <<< (2 * w)) := by
    rw [mul_comm (2 ^ (2 * w)) m, ← Nat.shiftLeft_eq]
    refine add_eq_or_of_testBit_disjoint _ _ _ le_rfl fun i ↦ ?_
    simp only [testBit_two_pow_sub_one', Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  have hR : (x % 2 ^ w) + 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& m) =
      (x % 2 ^ w) ||| (((x / 2 ^ (2 * w)) &&& m) <<< (2 * w)) := by
    rw [mul_comm (2 ^ (2 * w)) _, ← Nat.shiftLeft_eq]
    refine add_eq_or_of_testBit_disjoint _ _ _ le_rfl fun i ↦ ?_
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  rw [hL, hR]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_two_pow_sub_one']
  by_cases hi1 : i < w
  · have hi2 : ¬ (2 * w ≤ i) := by omega
    simp [hi1, hi2, Nat.testBit_mod_two_pow]
  · by_cases hi2 : 2 * w ≤ i
    · have hmod : (x % 2 ^ w).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
          (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hi1)))
      simp [hi1, hi2, hmod, Nat.testBit_div_two_pow]
    · have hmod : (x % 2 ^ w).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
          (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hi1)))
      simp [hi1, hi2, hmod]

private lemma stageAddMask {w c n x : ℕ} (hbw : LanesBounded w c x (2 * n))
    (hc : 2 * c < 2 ^ (2 * w)) :
    let y := (x &&& laneMask w n) + ((x / 2 ^ w) &&& laneMask w n)
    LanesBounded (2 * w) (2 * c) y n ∧ laneSum (2 * w) y n = laneSum w x (2 * n) := by
  induction n generalizing x with
  | zero =>
    simp only [laneMask, Nat.and_zero, add_zero, LanesBounded, laneSum] at hbw ⊢
    exact ⟨trivial, trivial⟩
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega] at hbw ⊢
    rcases hbw with ⟨hu0, hbw1⟩
    rcases hbw1 with ⟨hu1, hbw2⟩
    have hw2 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by
      rw [← pow_add, two_mul]
    have hdiv2 : (x / 2 ^ w) / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [hw2, Nat.div_div_eq_div_mul]
    have hdiv3 : (x / 2 ^ w) / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) / 2 ^ w := by
      rw [Nat.div_div_eq_div_mul, mul_comm (2 ^ w), ← Nat.div_div_eq_div_mul]
    rw [hdiv2] at hbw2
    simp only [laneMask, and_laneMask_step, hdiv3]
    set x2 := x / 2 ^ (2 * w)
    set y' := (x2 &&& laneMask w n) + ((x2 / 2 ^ w) &&& laneMask w n)
    have hsum : x % 2 ^ w + (x / 2 ^ w) % 2 ^ w < 2 ^ (2 * w) := by omega
    have hy_eq :
        x % 2 ^ w + 2 ^ (2 * w) * (x2 &&& laneMask w n) +
          ((x / 2 ^ w) % 2 ^ w + 2 ^ (2 * w) * ((x2 / 2 ^ w) &&& laneMask w n)) =
          (x % 2 ^ w + (x / 2 ^ w) % 2 ^ w) + 2 ^ (2 * w) * y' := by
      dsimp [y']; ring
    have ih' := ih hbw2
    dsimp only at ih'
    rw [hy_eq]
    simp only [LanesBounded, laneSum]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hsum, zero_add]
    refine ⟨⟨by omega, ih'.1⟩, ?_⟩
    rw [ih'.2, hdiv2]
    ring

private lemma stageShiftMask {w c n x : ℕ} (hbw : LanesBounded w c x (2 * n))
    (hc : 2 * c < 2 ^ w) :
    let y := (x + x / 2 ^ w) &&& laneMask w n
    LanesBounded (2 * w) (2 * c) y n ∧ laneSum (2 * w) y n = laneSum w x (2 * n) := by
  induction n generalizing x with
  | zero =>
    simp only [laneMask, Nat.and_zero, LanesBounded, laneSum] at hbw ⊢
    exact ⟨trivial, trivial⟩
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega] at hbw ⊢
    rcases hbw with ⟨hu0, hbw1⟩
    rcases hbw1 with ⟨hu1, hbw2⟩
    have hw2 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by
      rw [← pow_add, two_mul]
    have hdiv2 : (x / 2 ^ w) / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [hw2, Nat.div_div_eq_div_mul]
    rw [hdiv2] at hbw2
    set x2 := x / 2 ^ (2 * w)
    have hu2 : x2 % 2 ^ w ≤ c := by
      cases n with
      | zero =>
        simp only [LanesBounded] at hbw2
        simp [hbw2]
      | succ m =>
        exact hbw2.1
    have hsplit : x + x / 2 ^ w =
        (x % 2 ^ w + (x / 2 ^ w) % 2 ^ w) +
          2 ^ w * ((x / 2 ^ w) % 2 ^ w + x2 % 2 ^ w) +
          2 ^ (2 * w) * (x2 + x2 / 2 ^ w) := by
      have hx : x = x % 2 ^ w + 2 ^ w * (x / 2 ^ w) := (Nat.mod_add_div x (2 ^ w)).symm
      have hx1 : x / 2 ^ w = (x / 2 ^ w) % 2 ^ w + 2 ^ w * x2 := by
        rw [← hdiv2]
        exact (Nat.mod_add_div (x / 2 ^ w) (2 ^ w)).symm
      have hx2 : x2 = x2 % 2 ^ w + 2 ^ w * (x2 / 2 ^ w) := (Nat.mod_add_div x2 (2 ^ w)).symm
      have hlhs : x = x % 2 ^ w + 2 ^ w * ((x / 2 ^ w) % 2 ^ w + 2 ^ w * x2) :=
        hx.trans (congrArg (fun z ↦ x % 2 ^ w + 2 ^ w * z) hx1)
      have hrhs : x / 2 ^ w =
          (x / 2 ^ w) % 2 ^ w + 2 ^ w * (x2 % 2 ^ w + 2 ^ w * (x2 / 2 ^ w)) :=
        hx1.trans (congrArg (fun z ↦ (x / 2 ^ w) % 2 ^ w + 2 ^ w * z) hx2)
      calc x + x / 2 ^ w
        _ = (x % 2 ^ w + 2 ^ w * ((x / 2 ^ w) % 2 ^ w + 2 ^ w * x2)) +
              ((x / 2 ^ w) % 2 ^ w + 2 ^ w * (x2 % 2 ^ w + 2 ^ w * (x2 / 2 ^ w))) :=
            congrArg₂ (· + ·) hlhs hrhs
        _ = (x % 2 ^ w + (x / 2 ^ w) % 2 ^ w) +
              2 ^ w * ((x / 2 ^ w) % 2 ^ w + x2 % 2 ^ w) +
              (2 ^ w * 2 ^ w) * (x2 + x2 / 2 ^ w) := by ring
        _ = _ := by rw [← hw2]
    have hlt0 : x % 2 ^ w + (x / 2 ^ w) % 2 ^ w < 2 ^ w := by omega
    have hlt1 : (x / 2 ^ w) % 2 ^ w + x2 % 2 ^ w < 2 ^ w := by omega
    have hlt01 : (x % 2 ^ w + (x / 2 ^ w) % 2 ^ w) +
        2 ^ w * ((x / 2 ^ w) % 2 ^ w + x2 % 2 ^ w) < 2 ^ (2 * w) := by
      rw [hw2]
      nlinarith
    have hmod_w : (x + x / 2 ^ w) % 2 ^ w = x % 2 ^ w + (x / 2 ^ w) % 2 ^ w := by
      rw [hsplit, hw2]
      have : (x % 2 ^ w + (x / 2 ^ w) % 2 ^ w) +
          2 ^ w * ((x / 2 ^ w) % 2 ^ w + x2 % 2 ^ w) +
          2 ^ w * 2 ^ w * (x2 + x2 / 2 ^ w) =
          (x % 2 ^ w + (x / 2 ^ w) % 2 ^ w) +
          2 ^ w * (((x / 2 ^ w) % 2 ^ w + x2 % 2 ^ w) + 2 ^ w * (x2 + x2 / 2 ^ w)) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt0]
    have hdiv_2w : (x + x / 2 ^ w) / 2 ^ (2 * w) = x2 + x2 / 2 ^ w := by
      rw [hsplit]
      have hassoc :
          (x % 2 ^ w + (x / 2 ^ w) % 2 ^ w) +
            2 ^ w * ((x / 2 ^ w) % 2 ^ w + x2 % 2 ^ w) +
            2 ^ (2 * w) * (x2 + x2 / 2 ^ w) =
            ((x % 2 ^ w + (x / 2 ^ w) % 2 ^ w) +
              2 ^ w * ((x / 2 ^ w) % 2 ^ w + x2 % 2 ^ w)) +
              2 ^ (2 * w) * (x2 + x2 / 2 ^ w) := by ring
      rw [hassoc, Nat.add_mul_div_left _ _ (pow_pos (by decide) _),
        Nat.div_eq_of_lt hlt01, zero_add]
    simp only [laneMask, and_laneMask_step, hmod_w, hdiv_2w]
    set y' := (x2 + x2 / 2 ^ w) &&& laneMask w n
    have hsum_2w : x % 2 ^ w + (x / 2 ^ w) % 2 ^ w < 2 ^ (2 * w) :=
      lt_of_lt_of_le hlt0 (Nat.pow_le_pow_right (by decide) (by omega))
    have ih' := ih hbw2
    dsimp only at ih'
    simp only [LanesBounded, laneSum]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum_2w,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hsum_2w, zero_add]
    refine ⟨⟨by omega, ih'.1⟩, ?_⟩
    rw [ih'.2, hdiv2]
    ring

/-- Exactness of `pop256` for all `256`-bit natural numbers `x < 2 ^ 256`. -/
theorem pop256_eq {x : ℕ} (hx : x < 2 ^ 256) : pop256 x = bitPopcount 256 x := by
  set x1 := (x &&& swarM1) + ((x / 2) &&& swarM1)
  set x2 := (x1 &&& swarM2) + ((x1 / 4) &&& swarM2)
  set x3 := (x2 + (x2 / 16)) &&& swarM4
  set x4 := (x3 + (x3 / 256)) &&& swarM8
  set x5 := (x4 + (x4 / 0x10000)) &&& swarM16
  set x6 := (x5 + (x5 / 0x100000000)) &&& swarM32
  set x7 := (x6 + (x6 / 0x10000000000000000)) &&& swarM64
  have hb0 : LanesBounded 1 1 x (2 * 128) := lanesBounded_of_lt hx
  have s1 := stageAddMask hb0 (by decide : 2 * 1 < 2 ^ (2 * 1))
  rw [← swarM1_eq] at s1
  have hb1 : LanesBounded 2 2 x1 (2 * 64) := by simpa [x1] using s1.1
  have hs1 : laneSum 2 x1 (2 * 64) = laneSum 1 x 256 := by simpa [x1] using s1.2
  have s2 := stageAddMask hb1 (by decide : 2 * 2 < 2 ^ (2 * 2))
  rw [← swarM2_eq] at s2
  have hb2 : LanesBounded 4 4 x2 (2 * 32) := by
    simpa [x2, show (2 : ℕ) ^ 2 = 4 by norm_num] using s2.1
  have hs2 : laneSum 4 x2 (2 * 32) = laneSum 2 x1 128 := by
    simpa [x2, show (2 : ℕ) ^ 2 = 4 by norm_num] using s2.2
  have s3 := stageShiftMask hb2 (by decide : 2 * 4 < 2 ^ 4)
  rw [← swarM4_eq] at s3
  have hb3 : LanesBounded 8 8 x3 (2 * 16) := by
    simpa [x3, show (2 : ℕ) ^ 4 = 16 by norm_num] using s3.1
  have hs3 : laneSum 8 x3 (2 * 16) = laneSum 4 x2 64 := by
    simpa [x3, show (2 : ℕ) ^ 4 = 16 by norm_num] using s3.2
  have s4 := stageShiftMask hb3 (by decide : 2 * 8 < 2 ^ 8)
  rw [← swarM8_eq] at s4
  have hb4 : LanesBounded 16 16 x4 (2 * 8) := by
    simpa [x4, show (2 : ℕ) ^ 8 = 256 by norm_num] using s4.1
  have hs4 : laneSum 16 x4 (2 * 8) = laneSum 8 x3 32 := by
    simpa [x4, show (2 : ℕ) ^ 8 = 256 by norm_num] using s4.2
  have s5 := stageShiftMask hb4 (by decide : 2 * 16 < 2 ^ 16)
  rw [← swarM16_eq] at s5
  have hb5 : LanesBounded 32 32 x5 (2 * 4) := by
    simpa [x5, show (2 : ℕ) ^ 16 = 0x10000 by norm_num] using s5.1
  have hs5 : laneSum 32 x5 (2 * 4) = laneSum 16 x4 16 := by
    simpa [x5, show (2 : ℕ) ^ 16 = 0x10000 by norm_num] using s5.2
  have s6 := stageShiftMask hb5 (by decide : 2 * 32 < 2 ^ 32)
  rw [← swarM32_eq] at s6
  have hb6 : LanesBounded 64 64 x6 (2 * 2) := by
    simpa [x6, show (2 : ℕ) ^ 32 = 0x100000000 by norm_num] using s6.1
  have hs6 : laneSum 64 x6 (2 * 2) = laneSum 32 x5 8 := by
    simpa [x6, show (2 : ℕ) ^ 32 = 0x100000000 by norm_num] using s6.2
  have s7 := stageShiftMask hb6 (by decide : 2 * 64 < 2 ^ 64)
  rw [← swarM64_eq] at s7
  have hb7 : LanesBounded 128 128 x7 2 := by
    simpa [x7, show (2 : ℕ) ^ 64 = 0x10000000000000000 by norm_num] using s7.1
  have hs7 : laneSum 128 x7 2 = laneSum 64 x6 4 := by
    simpa [x7, show (2 : ℕ) ^ 64 = 0x10000000000000000 by norm_num] using s7.2
  have h128 : (0x100000000000000000000000000000000 : ℕ) = 2 ^ 128 := by norm_num
  rcases hb7 with ⟨_, _, h7zero⟩
  simp only [LanesBounded] at h7zero
  have hdiv_lt : x7 / 2 ^ 128 < 2 ^ 128 := (Nat.div_eq_zero_iff_lt (by positivity)).mp h7zero
  have hpop : pop256 x = (x7 % 2 ^ 128) + (x7 / 2 ^ 128) := by
    simp only [pop256, forceNat_eq]
    rw [h128]
  have hsum7 : laneSum 128 x7 2 = (x7 % 2 ^ 128) + (x7 / 2 ^ 128) := by
    dsimp only [laneSum]
    rw [Nat.mod_eq_of_lt hdiv_lt]
    simp
  rw [hpop, ← hsum7, hs7, hs6, hs5, hs4, hs3, hs2, hs1, bitPopcount_eq_laneSum1]

/-- Exactness of `pop243` for any `sz ≤ 256` and `x < 2 ^ sz`. -/
theorem pop243_eq {sz x : ℕ} (hsz : sz ≤ 256) (hx : x < 2 ^ sz) :
    pop243 (2 ^ sz - 1) sz x = bitPopcount sz x := by
  dsimp only [pop243]
  split_ifs with h1 h2
  · have hx0 : x = 0 := Nat.beq_eq.mp h1
    subst hx0
    simp [bitPopcount]
  · have hxf : x = 2 ^ sz - 1 := Nat.beq_eq.mp h2
    subst hxf
    simp only [bitPopcount]
    have hbit : ∀ i ∈ Finset.range sz,
        (if (2 ^ sz - 1).testBit i = true then 1 else 0) = 1 := fun i hi ↦ by
      have hlt : i < sz := Finset.mem_range.mp hi
      simp [hlt]
    rw [Finset.sum_congr rfl hbit, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  · have hx256 : x < 2 ^ 256 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hsz)
    rw [pop256_eq hx256, bitPopcount, bitPopcount]
    have hsplit : Finset.range 256 = Finset.range sz ∪ Finset.Ico sz 256 := by
      ext i
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range sz) (Finset.Ico sz 256) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ i ∈ Finset.Ico sz 256, (if x.testBit i = true then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hge : sz ≤ i := (Finset.mem_Ico.mp hi).1
      have hf : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge))
      simp [hf]
    rw [hzero, add_zero]

end Papers.arxiv_2112_14197
