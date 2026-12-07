module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iztok Banič, Andrej Taranenko, "Span of a
   Graph: Keeping the Safety Distance", arXiv:2111.08980, https://arxiv.org/abs/2111.08980, DOI:
   https://doi.org/10.46298/dmtcs.9859. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08980.AlgorithmCore
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import Mathlib.Tactic.Ring

/-!
# Multi-Tape Turing Machine Polynomial-Time Certificates (`arXiv:2111.08980`)

This module proves machine-verified `Turing.MultiTapeTM.ComputableInPolyTime` certificates for
Section 5 of Banič and Taranenko, *Span of a Graph: Keeping the Safety Distance*
(`arXiv:2111.08980v5`, DMTCS 25:1, 2023), showing that `existsSafeWalkAtGivenDistance`
(Theorem `thm:algD`) and `computeSpan` (Theorem `thm:algComputeSpan`) are computable in
polynomial time on multi-tape binary Turing machines over adjacency-matrix graph encodings
`encFinGraph`.

## Main declarations

- **Graph and parameter encodings**: `FinGraph`, `adjBits`, `encFinGraph`, `encMoveRule`,
  `encSpanGoal`.
- **Theorem `thm:algD` in polynomial time**:
  - `existsSafeWalkAtGivenDistance_polyTime` (uniform in `(I, D, R, goal)` with binary `D`).
  - `existsSafeWalkAtGivenDistance_unary_polyTime` (uniform with unary `D`).
  - `existsSafeWalkAtGivenDistance_polyTime_fixed` (for each fixed `R` and `goal`).
- **Theorem `thm:algComputeSpan` in polynomial time**:
  - `computeRadius_polyTime`.
  - `computeSpan_polyTime`, `computeSpan_binary_polyTime` (uniform in `(I, R, goal)`).
  - `computeSpan_polyTime_fixed` (for each fixed `R` and `goal`).

## Source correspondence

Corresponds to `dmtcs-final.tex` (`arXiv:2111.08980v5`):
- Section 5 (`dmtcs-final.tex`, lines 715–791): polynomial-time Turing-machine computability for
  Theorem `thm:algD` (lines 756–764) and Theorem `thm:algComputeSpan` (lines 784–790).

## Formalization Notes

`FinGraph` encodes an `n`-vertex simple graph `(n, H)` via unary vertex count `n` paired with its
`n × n` adjacency bit string `adjBits` (`encFinGraph`). Note that unary `n` and raw `n²` adjacency
bits are polynomially equivalent up to quadratic blowup (linear in graph matrix size `Θ(n²)`).
-/

public section

namespace Papers.arxiv_2111_08980

open SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Graph, Movement-Rule, and Goal Encodings -/

section Encodings

/-- Finite vertex-labeled graph on `Fin n` with explicit vertex count `n`. -/
abbrev FinGraph := Σ n : ℕ, SimpleGraph (Fin n)

/-- Flattened `n × n` row-major adjacency bit list of a finite graph `(n, H)`. -/
@[expose] noncomputable def adjBits (I : FinGraph) : List Bool :=
  (List.range (I.1 * I.1)).map fun k ↦
    if h : I.1 = 0 then false
    else @decide (I.2.Adj ⟨(k / I.1) % I.1, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
      ⟨k % I.1, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩) (Classical.propDecidable _)

private lemma adjBits_length (I : FinGraph) : (adjBits I).length = I.1 * I.1 := by
  simp [adjBits]

private lemma idx_lt_mul {n : ℕ} (u v : Fin n) : u.1 * n + v.1 < n * n := by
  have hu : u.1 + 1 ≤ n := u.2
  calc u.1 * n + v.1 < u.1 * n + n := Nat.add_lt_add_left v.2 _
    _ = (u.1 + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n hu

private lemma idx_div {n : ℕ} (u v : Fin n) : (u.1 * n + v.1) / n = u.1 := by
  have hn : 0 < n := Nat.zero_lt_of_lt u.2
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt v.2, Nat.zero_add]

private lemma idx_mod {n : ℕ} (u v : Fin n) : (u.1 * n + v.1) % n = v.1 := by
  rw [Nat.mul_comm u.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]

private lemma idx_inj {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (h : u₁.1 * n + v₁.1 = u₂.1 * n + v₂.1) : u₁ = u₂ ∧ v₁ = v₂ := by
  have h1 := congrArg (· / n) h
  have h2 := congrArg (· % n) h
  rw [idx_div, idx_div] at h1
  rw [idx_mod, idx_mod] at h2
  exact ⟨Fin.ext h1, Fin.ext h2⟩

private lemma map_range_getD {m : ℕ} (f : ℕ → Bool) {i : ℕ} (hi : i < m) :
    ((List.range m).map f).getD i false = f i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

private lemma adjBits_getD (I : FinGraph) [DecidableRel I.2.Adj] (u v : Fin I.1) :
    (adjBits I).getD (u.1 * I.1 + v.1) false = decide (I.2.Adj u v) := by
  have hn : I.1 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt u.2)
  rw [adjBits, map_range_getD _ (idx_lt_mul u v)]
  simp only [hn, ↓reduceDIte]
  have h1 : (⟨((u.1 * I.1 + v.1) / I.1) % I.1,
      Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ : Fin I.1) = u :=
    Fin.ext (by dsimp only; rw [idx_div, Nat.mod_eq_of_lt u.2])
  have h2 : (⟨(u.1 * I.1 + v.1) % I.1,
      Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ : Fin I.1) = v :=
    Fin.ext (by dsimp only; exact idx_mod u v)
  rw [h1, h2]
  congr 1

private lemma adjBits_inj {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (h : adjBits ⟨n, G₁⟩ = adjBits ⟨n, G₂⟩) : G₁ = G₂ := by
  classical
  ext u v
  have hget := congrArg (fun l : List Bool ↦ l.getD (u.1 * n + v.1) false) h
  rw [adjBits_getD ⟨n, G₁⟩ u v, adjBits_getD ⟨n, G₂⟩ u v] at hget
  simpa using congrArg (· = true) hget

/-- Adjacency-matrix encoding of `FinGraph`: unary vertex count `n` paired with its `n × n`
row-major adjacency bit list. -/
@[expose] noncomputable def encFinGraph : FinGraph ↪ List Bool :=
  ⟨fun I ↦ encPair encUnary encBits (I.1, adjBits I), by
    intro ⟨n₁, G₁⟩ ⟨n₂, G₂⟩ h
    have hp := (encPair encUnary encBits).injective h
    obtain ⟨rfl, hadj⟩ := Prod.ext_iff.mp hp
    dsimp only at hadj
    cases adjBits_inj hadj
    rfl⟩

/-- Binary encoding of `MoveRule`. -/
@[expose] def encMoveRule : MoveRule ↪ List Bool :=
  ⟨fun r ↦ match r with
    | .traditional => [false, false]
    | .active => [false, true]
    | .lazy => [true, false], by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

/-- Binary encoding of `SpanGoal`. -/
@[expose] def encSpanGoal : SpanGoal ↪ List Bool :=
  ⟨fun g ↦ match g with
    | .vertex => [false]
    | .edge => [true], by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

private instance : Finite MoveRule :=
  Finite.of_injective
    (fun r ↦ match r with | .traditional => (0 : Fin 3) | .active => 1 | .lazy => 2)
    (by rintro ⟨⟩ ⟨⟩ h <;> cases h <;> rfl)

private instance : Finite SpanGoal :=
  Finite.of_injective
    (fun g ↦ match g with | .vertex => (0 : Fin 2) | .edge => 1)
    (by rintro ⟨⟩ ⟨⟩ h <;> cases h <;> rfl)

end Encodings

/-! ### 2. Bit-Matrix Primitives and Polynomial-Time Certificates -/

section BitMatrixPrimitives

private lemma poly_finGraph_pair :
    ComputableInPolyTime (fun I : FinGraph ↦ (I.1, adjBits I))
      encFinGraph (encPair encUnary encBits) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private lemma poly_finGraph_n :
    ComputableInPolyTime (fun I : FinGraph ↦ I.1) encFinGraph encUnary :=
  poly_finGraph_pair.fst'

private lemma poly_finGraph_adj :
    ComputableInPolyTime adjBits encFinGraph encBits :=
  poly_finGraph_pair.snd'

private def matGet (n : ℕ) (M : List Bool) (i j : ℕ) : Bool :=
  M.getD (i * n + j) false

private lemma poly_matGet {γ : Type} {enc : γ ↪ List Bool}
    {fn fi fj : γ → ℕ} {fM : γ → List Bool}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hM : ComputableInPolyTime fM enc encBits)
    (hi : ComputableInPolyTime fi enc encUnary)
    (hj : ComputableInPolyTime fj enc encUnary) :
    ComputableInPolyTime (fun x ↦ matGet (fn x) (fM x) (fi x) (fj x)) enc encBool :=
  bitsGetDWithInput hM (unary_add' (unary_mul' hi hn) hj) false

private lemma poly_bool_and {γ : Type} {enc : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f enc encBool)
    (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) enc encBool :=
  bool_and.comp (hf.prod hg)

private lemma poly_bool_or {γ : Type} {enc : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f enc encBool)
    (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x || g x) enc encBool :=
  bool_or.comp (hf.prod hg)

private lemma poly_bool_not {γ : Type} {enc : γ ↪ List Bool} {f : γ → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x ↦ !(f x)) enc encBool :=
  bool_not.comp hf

private lemma poly_range {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x ↦ List.range (f x)) enc (encList encUnary) :=
  range.comp hf

end BitMatrixPrimitives

/-! ### 3. Polynomial-Time BFS Reachability Matrix -/

section ReachMatrix

private def reachInit (n : ℕ) : List Bool :=
  (List.range (n * n)).map fun idx ↦ decide (idx / n = idx % n)

private def reachStep (par : ℕ × List Bool) (R : List Bool) : List Bool :=
  let n := par.1
  let A := par.2
  (List.range (n * n)).map fun idx ↦
    let u := idx / n
    let v := idx % n
    R.getD idx false ||
      (List.range n).any fun x ↦ matGet n R u x && matGet n A x v

private def reachMatrix (n : ℕ) (A : List Bool) (k : ℕ) : List Bool :=
  (reachStep (n, A))^[k] (reachInit n)

private lemma reachInit_length (n : ℕ) : (reachInit n).length = n * n := by
  simp [reachInit]

private lemma reachStep_length (par : ℕ × List Bool) (R : List Bool) :
    (reachStep par R).length = par.1 * par.1 := by
  simp [reachStep]

private lemma poly_reachInit {γ : Type} {enc : γ ↪ List Bool} {fn : γ → ℕ}
    (hn : ComputableInPolyTime fn enc encUnary) :
    ComputableInPolyTime (fun x ↦ reachInit (fn x)) enc encBits := by
  refine mapToBitsWithInput (poly_range (unary_mul' hn hn)) ?_
  have h1 := fst enc encUnary
  have h2 := snd enc encUnary
  have hn' := hn.comp h1
  exact unary_beq (unary_div' h2 hn') (unary_mod' h2 hn')

private lemma poly_reachStep_raw :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ reachStep p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  let encS := encPair (encPair encUnary encBits) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.1) encS encUnary :=
    (fst encUnary encBits).comp (fst _ encBits)
  have hA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.2) encS encBits :=
    (snd encUnary encBits).comp (fst _ encBits)
  have hR : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.2) encS encBits :=
    snd _ encBits
  refine mapToBitsWithInput (poly_range (unary_mul' hn hn)) ?_
  let encP := encPair encS encUnary
  have hp1 := fst encS encUnary
  have hp2 := snd encS encUnary
  have hn1 := hn.comp hp1
  have hA1 := hA.comp hp1
  have hR1 := hR.comp hp1
  have hget := bitsGetDWithInput hR1 hp2 false
  have hany : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦
      (List.range q.1.1.1).any fun x ↦
        matGet q.1.1.1 q.1.2 (q.2 / q.1.1.1) x && matGet q.1.1.1 q.1.1.2 x (q.2 % q.1.1.1))
      encP encBool := by
    refine anyWithInput (poly_range hn1) ?_
    have hq1 := fst encP encUnary
    have hq2 := snd encP encUnary
    have hn2 := hn1.comp hq1
    have hA2 := hA1.comp hq1
    have hR2 := hR1.comp hq1
    have hidx := hp2.comp hq1
    exact poly_bool_and
      (poly_matGet hn2 hR2 (unary_div' hidx hn2) hq2)
      (poly_matGet hn2 hA2 hq2 (unary_mod' hidx hn2))
  exact poly_bool_or hget hany

private lemma poly_reachMatrix {γ : Type} {enc : γ ↪ List Bool}
    {fn fk : γ → ℕ} {fA : γ → List Bool}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hA : ComputableInPolyTime fA enc encBits)
    (hk : ComputableInPolyTime fk enc encUnary) :
    ComputableInPolyTime (fun x ↦ reachMatrix (fn x) (fA x) (fk x)) enc encBits := by
  let inv : γ → ℕ → List Bool → Prop := fun x _ st ↦ st.length = fn x * fn x
  have hsize : PolyBounded (fun x ↦ (enc x).length) (fun x ↦ fn x * fn x) :=
    hn.polyBounded.mul hn.polyBounded
  refine (iterateWith_spec (par := fun x ↦ (fn x, fA x)) (count := fk)
    (init := fun x ↦ reachInit (fn x)) (step := reachStep)
    (hn.prod hA) hk (poly_reachInit hn) poly_reachStep_raw inv
    (fun x ↦ reachInit_length (fn x))
    (fun x _ _ _ _ ↦ reachStep_length _ _)
    hsize
    (fun x _ st _ hst ↦ by simpa using hst.le)).1

private lemma reachMatrix_spec (I : FinGraph) [DecidableRel I.2.Adj] (k : ℕ) :
    (reachMatrix I.1 (adjBits I) k).length = I.1 * I.1 ∧
      ∀ u v : Fin I.1,
        matGet I.1 (reachMatrix I.1 (adjBits I) k) u.1 v.1 = decide (v ∈ bfsBall I.2 u k) := by
  induction k with
  | zero =>
    refine ⟨reachInit_length I.1, fun u v ↦ ?_⟩
    rw [reachMatrix, Function.iterate_zero, id_eq, matGet, reachInit,
      map_range_getD _ (idx_lt_mul u v), idx_div, idx_mod, bfsBall_zero,
      Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Finset.mem_singleton]
    exact ⟨fun h ↦ (Fin.ext h).symm, fun h ↦ by cases h; rfl⟩
  | succ k ih =>
    rcases ih with ⟨hlen, hget⟩
    rw [reachMatrix, Function.iterate_succ_apply']
    refine ⟨reachStep_length _ _, fun u v ↦ ?_⟩
    rw [matGet, reachStep, map_range_getD _ (idx_lt_mul u v), idx_div, idx_mod]
    have hleft : ((reachStep (I.1, adjBits I))^[k] (reachInit I.1)).getD (u.1 * I.1 + v.1) false =
        decide (v ∈ bfsBall I.2 u k) := hget u v
    have hright : ((List.range I.1).any fun x ↦
          matGet I.1 (reachMatrix I.1 (adjBits I) k) u.1 x &&
          matGet I.1 (adjBits I) x v.1) =
        decide (∃ x ∈ bfsBall I.2 u k, I.2.Adj x v) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hx' : x < I.1 := List.mem_range.mp hx
        rw [Bool.and_eq_true] at hxy
        refine ⟨⟨x, hx'⟩, ?_, ?_⟩
        · have hx1 := hget u ⟨x, hx'⟩
          rw [hxy.1] at hx1
          exact decide_eq_true_eq.mp hx1.symm
        · have hx2 := adjBits_getD I ⟨x, hx'⟩ v
          change matGet I.1 (adjBits I) x v.1 = _ at hx2
          rw [hxy.2] at hx2
          exact decide_eq_true_eq.mp hx2.symm
      · rintro ⟨x, hx, hxv⟩
        refine ⟨x.1, List.mem_range.mpr x.2, ?_⟩
        rw [Bool.and_eq_true, hget u x]
        refine ⟨decide_eq_true hx, ?_⟩
        change (adjBits I).getD (x.1 * I.1 + v.1) false = true
        rw [adjBits_getD I x v]
        exact decide_eq_true hxv
    dsimp only
    rw [Bool.eq_iff_iff, decide_eq_true_eq, bfsBall_succ, mem_bfsStep_iff, hleft]
    rw [show (reachStep (I.1, adjBits I))^[k] (reachInit I.1) =
      reachMatrix I.1 (adjBits I) k from rfl, hright, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]

end ReachMatrix

/-! ### 4. Safe Distance Mask and Component Reachability -/

section SafeMaskAndComponent

private def safeMask (n : ℕ) (A : List Bool) (D : ℕ) : List Bool :=
  if D = 0 then List.replicate (n * n) true
  else
    let Rn := reachMatrix n A n
    let Rk := reachMatrix n A (min n (D - 1))
    Rn.zipWith (fun r k ↦ r && !k) Rk

private lemma reachMatrix_length (n : ℕ) (A : List Bool) (k : ℕ) :
    (reachMatrix n A k).length = n * n := by
  cases k with
  | zero => simp [reachMatrix, reachInit_length]
  | succ k =>
    rw [reachMatrix, Function.iterate_succ_apply']
    exact reachStep_length _ _

private lemma safeMask_length (n : ℕ) (A : List Bool) (D : ℕ) :
    (safeMask n A D).length = n * n := by
  by_cases hD : D = 0 <;> simp [safeMask, hD, reachMatrix_length]

private lemma poly_safeMask_binary {γ : Type} {enc : γ ↪ List Bool}
    {fn fD : γ → ℕ} {fA : γ → List Bool}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hA : ComputableInPolyTime fA enc encBits)
    (hD : ComputableInPolyTime fD enc encNat) :
    ComputableInPolyTime (fun x ↦ safeMask (fn x) (fA x) (fD x)) enc encBits := by
  have hDzero : ComputableInPolyTime (fun x ↦ decide (fD x = 0)) enc encBool := by
    have hpos : ComputableInPolyTime (fun x ↦ decide (0 < fD x)) enc encBool :=
      binary_pos.comp hD
    have heq : (fun x ↦ decide (fD x = 0)) = (fun x ↦ !(decide (0 < fD x))) := by
      funext x
      cases fD x <;> simp
    exact heq ▸ poly_bool_not hpos
  have hrep : ComputableInPolyTime (fun x ↦ List.replicate (fn x * fn x) true) enc encBits :=
    (bitsReplicate true).comp (unary_mul' hn hn)
  have hRn : ComputableInPolyTime (fun x ↦ reachMatrix (fn x) (fA x) (fn x)) enc encBits :=
    poly_reachMatrix hn hA hn
  have hcap : ComputableInPolyTime (fun x ↦ min (fn x) (fD x - 1)) enc encUnary :=
    binary_min_unary' hn (binary_sub' hD (const 1))
  have hRk : ComputableInPolyTime (fun x ↦ reachMatrix (fn x) (fA x) (min (fn x) (fD x - 1)))
      enc encBits := poly_reachMatrix hn hA hcap
  have hzip : ComputableInPolyTime (fun x ↦
      (reachMatrix (fn x) (fA x) (fn x)).zipWith (fun r k ↦ r && !k)
        (reachMatrix (fn x) (fA x) (min (fn x) (fD x - 1)))) enc encBits :=
    bitsZipWithInput (fun r k ↦ r && !k) hRn hRk
  simpa only [safeMask] using ite_decide hDzero hrep hzip

private lemma zipWith_getD {l₁ l₂ : List Bool} {g : Bool → Bool → Bool} {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    (l₁.zipWith g l₂).getD i false = g (l₁.getD i false) (l₂.getD i false) := by
  induction l₁ generalizing l₂ i with
  | nil => simp at h₁
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h₂
    | cons b l₂ =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ]
        exact ih (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

private lemma safeMask_getD (I : FinGraph) [DecidableRel I.2.Adj] (D : ℕ) (u v : Fin I.1) :
    (safeMask I.1 (adjBits I) D).getD (u.1 * I.1 + v.1) false =
      decide ((u, v) ∈ safeVerts I.2 D) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_safeVerts_iff]
  by_cases hD : D = 0
  · subst hD
    simp [safeMask, idx_lt_mul u v]
  · simp only [safeMask, hD, ↓reduceIte]
    have hRn := reachMatrix_spec I I.1
    have hRk := reachMatrix_spec I (min I.1 (D - 1))
    have hlt := idx_lt_mul u v
    rw [zipWith_getD (hRn.1 ▸ hlt) (hRk.1 ▸ hlt)]
    change (matGet I.1 (reachMatrix I.1 (adjBits I) I.1) u.1 v.1 &&
        !(matGet I.1 (reachMatrix I.1 (adjBits I) (min I.1 (D - 1))) u.1 v.1)) = true ↔
      D ≤ computeDist I.2 u v
    rw [hRn.2 u v, hRk.2 u v, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    have hcard : Fintype.card (Fin I.1) = I.1 := Fintype.card_fin I.1
    by_cases hDn : I.1 < D
    · have hmin : min I.1 (D - 1) = I.1 := min_eq_left (by omega)
      rw [hmin]
      have hle := computeDist_le_card I.2 u v
      rw [hcard] at hle
      constructor
      · rintro ⟨h1, h2⟩; exact absurd h1 h2
      · intro hge; omega
    · have hmin : min I.1 (D - 1) = D - 1 := min_eq_right (by omega)
      rw [hmin]
      constructor
      · rintro ⟨hball, hnot⟩
        have hed : I.2.edist u v ≤ (I.1 : ℕ∞) := (mem_bfsBall_iff_edist_le I.2 u v I.1).mp hball
        have hreach : I.2.Reachable u v :=
          SimpleGraph.edist_ne_top_iff_reachable.mp
            (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
        have hcd : computeDist I.2 u v = I.2.dist u v :=
          computeDist_eq_dist_of_reachable I.2 hreach
        rw [hcd]
        by_contra hlt'
        have hle : I.2.dist u v ≤ D - 1 := by omega
        have hed' : I.2.edist u v ≤ ((D - 1 : ℕ) : ℕ∞) := by
          rw [← hreach.coe_dist_eq_edist]
          exact_mod_cast hle
        exact hnot ((mem_bfsBall_iff_edist_le I.2 u v (D - 1)).mpr hed')
      · intro hge
        have hnz : computeDist I.2 u v ≠ 0 := by omega
        have hball : v ∈ bfsBall I.2 u I.1 := by
          by_contra hnb
          have hnb' : v ∉ bfsBall I.2 u (Fintype.card (Fin I.1)) := by rwa [hcard]
          exact hnz (computeDist_eq_zero_of_not_mem_bfsBall I.2 u v hnb')
        have hed : I.2.edist u v ≤ (I.1 : ℕ∞) := (mem_bfsBall_iff_edist_le I.2 u v I.1).mp hball
        have hreach : I.2.Reachable u v :=
          SimpleGraph.edist_ne_top_iff_reachable.mp
            (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
        have hcd : computeDist I.2 u v = I.2.dist u v :=
          computeDist_eq_dist_of_reachable I.2 hreach
        refine ⟨hball, fun hmem ↦ ?_⟩
        have hed' := (mem_bfsBall_iff_edist_le I.2 u v (D - 1)).mp hmem
        rw [← hreach.coe_dist_eq_edist] at hed'
        have hle : I.2.dist u v ≤ D - 1 := by exact_mod_cast hed'
        omega

private def ruleAdjIdx (n : ℕ) (A : List Bool) (R : MoveRule) (p q : ℕ) : Bool :=
  let p1 := p / n
  let p2 := p % n
  let q1 := q / n
  let q2 := q % n
  match R with
  | .traditional =>
      (p != q) && (matGet n A p1 q1 || (p1 == q1)) && (matGet n A p2 q2 || (p2 == q2))
  | .active => matGet n A p1 q1 && matGet n A p2 q2
  | .lazy => (matGet n A p1 q1 && (p2 == q2)) || (matGet n A p2 q2 && (p1 == q1))

private lemma poly_ruleAdjIdx {γ : Type} {enc : γ ↪ List Bool}
    {fn fp fq : γ → ℕ} {fA : γ → List Bool} {fR : γ → MoveRule}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hA : ComputableInPolyTime fA enc encBits)
    (hR : ComputableInPolyTime fR enc encMoveRule)
    (hp : ComputableInPolyTime fp enc encUnary)
    (hq : ComputableInPolyTime fq enc encUnary) :
    ComputableInPolyTime (fun x ↦ ruleAdjIdx (fn x) (fA x) (fR x) (fp x) (fq x)) enc encBool := by
  refine finite_cases (branch := fun R x ↦ ruleAdjIdx (fn x) (fA x) R (fp x) (fq x))
    (tagEncoding := encMoveRule) hR fun R ↦ ?_
  have hp1 := unary_div' hp hn
  have hp2 := unary_mod' hp hn
  have hq1 := unary_div' hq hn
  have hq2 := unary_mod' hq hn
  have ha1 := poly_matGet hn hA hp1 hq1
  have ha2 := poly_matGet hn hA hp2 hq2
  cases R with
  | traditional =>
    simpa only [ruleAdjIdx] using
      poly_bool_and
        (poly_bool_and (bne hp hq) (poly_bool_or ha1 (unary_beq hp1 hq1)))
        (poly_bool_or ha2 (unary_beq hp2 hq2))
  | active =>
    simpa only [ruleAdjIdx] using poly_bool_and ha1 ha2
  | lazy =>
    simpa only [ruleAdjIdx] using
      poly_bool_or (poly_bool_and ha1 (unary_beq hp2 hq2))
        (poly_bool_and ha2 (unary_beq hp1 hq1))

private lemma ruleAdjIdx_eq_ruleAdj (I : FinGraph) [DecidableRel I.2.Adj] (R : MoveRule)
    (p₁ p₂ q₁ q₂ : Fin I.1) :
    ruleAdjIdx I.1 (adjBits I) R (p₁.1 * I.1 + p₂.1) (q₁.1 * I.1 + q₂.1) =
      ruleAdj I.2 R (p₁, p₂) (q₁, q₂) := by
  dsimp [ruleAdjIdx]
  rw [ruleAdj_def, idx_div, idx_mod, idx_div, idx_mod]
  have ha1 : matGet I.1 (adjBits I) p₁.1 q₁.1 = decide (I.2.Adj p₁ q₁) := adjBits_getD I p₁ q₁
  have ha2 : matGet I.1 (adjBits I) p₂.1 q₂.1 = decide (I.2.Adj p₂ q₂) := adjBits_getD I p₂ q₂
  have hne : (p₁.1 * I.1 + p₂.1 != q₁.1 * I.1 + q₂.1) = ((p₁, p₂) != (q₁, q₂)) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, not_iff_not]
    exact ⟨fun h ↦ Prod.ext (idx_inj h).1 (idx_inj h).2, fun h ↦ by cases h; rfl⟩
  have he1 : (p₁.1 == q₁.1) = (p₁ == q₁) := by simp [Fin.ext_iff]
  have he2 : (p₂.1 == q₂.1) = (p₂ == q₂) := by simp [Fin.ext_iff]
  cases R <;> simp [ha1, ha2, hne, he1, he2]

private def compInit (n p₀ : ℕ) : List Bool :=
  (List.range (n * n)).map fun q ↦ decide (q = p₀)

private def compStep (par : (ℕ × List Bool) × (MoveRule × List Bool)) (C : List Bool) : List Bool :=
  let n := par.1.1
  let A := par.1.2
  let R := par.2.1
  let S := par.2.2
  (List.range (n * n)).map fun q ↦
    C.getD q false ||
      (S.getD q false &&
        (List.range (n * n)).any fun p ↦ C.getD p false && ruleAdjIdx n A R p q)

private def compReach (n : ℕ) (A : List Bool) (R : MoveRule) (S : List Bool) (p₀ : ℕ) : List Bool :=
  (compStep ((n, A), (R, S)))^[n * n] (compInit n p₀)

private lemma compInit_length (n p₀ : ℕ) : (compInit n p₀).length = n * n := by
  simp [compInit]

private lemma compStep_length (par : (ℕ × List Bool) × (MoveRule × List Bool)) (C : List Bool) :
    (compStep par C).length = par.1.1 * par.1.1 := by
  simp [compStep]

private lemma poly_compInit {γ : Type} {enc : γ ↪ List Bool} {fn fp : γ → ℕ}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hp : ComputableInPolyTime fp enc encUnary) :
    ComputableInPolyTime (fun x ↦ compInit (fn x) (fp x)) enc encBits := by
  refine mapToBitsWithInput (poly_range (unary_mul' hn hn)) ?_
  exact unary_beq (snd enc encUnary) (hp.comp (fst enc encUnary))

private lemma poly_compStep_raw :
    ComputableInPolyTime (fun p : ((ℕ × List Bool) × (MoveRule × List Bool)) × List Bool ↦
        compStep p.1 p.2)
      (encPair (encPair (encPair encUnary encBits) (encPair encMoveRule encBits)) encBits)
      encBits := by
  let encPar := encPair (encPair encUnary encBits) (encPair encMoveRule encBits)
  let encT := encPair encPar encBits
  have hpar := fst encPar encBits
  have h1 := (fst _ _).comp hpar
  have h2 := (snd _ _).comp hpar
  have hn := (fst encUnary encBits).comp h1
  have hA := (snd encUnary encBits).comp h1
  have hR := (fst encMoveRule encBits).comp h2
  have hS := (snd encMoveRule encBits).comp h2
  have hC := snd encPar encBits
  refine mapToBitsWithInput (poly_range (unary_mul' hn hn)) ?_
  let encQ := encPair encT encUnary
  have ht := fst encT encBits
  have hq := snd encT encUnary
  have ht' := fst encT encUnary
  have hn1 := hn.comp ht'
  have hA1 := hA.comp ht'
  have hR1 := hR.comp ht'
  have hS1 := hS.comp ht'
  have hC1 := hC.comp ht'
  have hCq := bitsGetDWithInput hC1 hq false
  have hSq := bitsGetDWithInput hS1 hq false
  have hany : ComputableInPolyTime (fun z : (((ℕ × List Bool) × (MoveRule × List Bool)) ×
        List Bool) × ℕ ↦
      (List.range (z.1.1.1.1 * z.1.1.1.1)).any fun p ↦
        z.1.2.getD p false && ruleAdjIdx z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 p z.2) encQ encBool := by
    refine anyWithInput (poly_range (unary_mul' hn1 hn1)) ?_
    have hz := fst encQ encUnary
    have hp := snd encQ encUnary
    have hCp := bitsGetDWithInput (hC1.comp hz) hp false
    have hadj := poly_ruleAdjIdx (hn1.comp hz) (hA1.comp hz) (hR1.comp hz) hp (hq.comp hz)
    exact poly_bool_and hCp hadj
  exact poly_bool_or hCq (poly_bool_and hSq hany)

private lemma poly_compReach {γ : Type} {enc : γ ↪ List Bool}
    {fn fp₀ : γ → ℕ} {fA fS : γ → List Bool} {fR : γ → MoveRule}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hA : ComputableInPolyTime fA enc encBits)
    (hR : ComputableInPolyTime fR enc encMoveRule)
    (hS : ComputableInPolyTime fS enc encBits)
    (hp₀ : ComputableInPolyTime fp₀ enc encUnary) :
    ComputableInPolyTime (fun x ↦ compReach (fn x) (fA x) (fR x) (fS x) (fp₀ x)) enc encBits := by
  let inv : γ → ℕ → List Bool → Prop := fun x _ st ↦ st.length = fn x * fn x
  have hsize : PolyBounded (fun x ↦ (enc x).length) (fun x ↦ fn x * fn x) :=
    hn.polyBounded.mul hn.polyBounded
  refine (iterateWith_spec (par := fun x ↦ ((fn x, fA x), (fR x, fS x)))
    (count := fun x ↦ fn x * fn x) (init := fun x ↦ compInit (fn x) (fp₀ x))
    (step := compStep)
    ((hn.prod hA).prod (hR.prod hS)) (unary_mul' hn hn) (poly_compInit hn hp₀)
    poly_compStep_raw inv
    (fun x ↦ compInit_length (fn x) (fp₀ x))
    (fun x _ _ _ _ ↦ compStep_length _ _)
    hsize
    (fun x _ st _ hst ↦ by simpa using hst.le)).1

private lemma compReach_spec (I : FinGraph) [DecidableRel I.2.Adj] (D : ℕ) (R : MoveRule)
    {u₀ v₀ : Fin I.1} (hp : (u₀, v₀) ∈ safeVerts I.2 D) :
    (compReach I.1 (adjBits I) R (safeMask I.1 (adjBits I) D) (u₀.1 * I.1 + v₀.1)).length =
        I.1 * I.1 ∧
      ∀ u v : Fin I.1,
        (compReach I.1 (adjBits I) R (safeMask I.1 (adjBits I) D) (u₀.1 * I.1 + v₀.1)).getD
            (u.1 * I.1 + v.1) false =
          decide ((u, v) ∈ safeComponentIn I.2 R (safeVerts I.2 D) (u₀, v₀)) := by
  let S := safeMask I.1 (adjBits I) D
  let verts := safeVerts I.2 D
  have hiter : ∀ k : ℕ,
      ((compStep ((I.1, adjBits I), (R, S)))^[k] (compInit I.1 (u₀.1 * I.1 + v₀.1))).length =
          I.1 * I.1 ∧
        ∀ u v : Fin I.1,
          ((compStep ((I.1, adjBits I), (R, S)))^[k] (compInit I.1 (u₀.1 * I.1 + v₀.1))).getD
              (u.1 * I.1 + v.1) false =
            decide ((u, v) ∈ (safeStep I.2 R verts)^[k] {(u₀, v₀)}) := by
    intro k
    induction k with
    | zero =>
      refine ⟨compInit_length _ _, fun u v ↦ ?_⟩
      rw [Function.iterate_zero, id_eq, Function.iterate_zero, id_eq, compInit,
        map_range_getD _ (idx_lt_mul u v),
        Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Finset.mem_singleton]
      exact ⟨fun h ↦ Prod.ext (idx_inj h).1 (idx_inj h).2, fun h ↦ by cases h; rfl⟩
    | succ k ih =>
      rcases ih with ⟨hlen, hget⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨compStep_length _ _, fun u v ↦ ?_⟩
      rw [compStep, map_range_getD _ (idx_lt_mul u v), Bool.eq_iff_iff, decide_eq_true_eq,
        mem_safeStep_iff]
      have hleft := hget u v
      have hS := safeMask_getD I D u v
      change S.getD (u.1 * I.1 + v.1) false = decide ((u, v) ∈ verts) at hS
      have hany : ((List.range (I.1 * I.1)).any fun p ↦
            ((compStep ((I.1, adjBits I), (R, S)))^[k]
              (compInit I.1 (u₀.1 * I.1 + v₀.1))).getD p false &&
            ruleAdjIdx I.1 (adjBits I) R p (u.1 * I.1 + v.1)) = true ↔
          ∃ p ∈ (safeStep I.2 R verts)^[k] {(u₀, v₀)},
            (ruleProduct I.2 R).Adj p (u, v) := by
        rw [List.any_eq_true]
        have hn : 0 < I.1 := Nat.zero_lt_of_lt u.2
        constructor
        · rintro ⟨p, hp', hpa⟩
          have hplt : p < I.1 * I.1 := List.mem_range.mp hp'
          let p' : Fin I.1 × Fin I.1 :=
            (⟨p / I.1, Nat.div_lt_of_lt_mul hplt⟩, ⟨p % I.1, Nat.mod_lt _ hn⟩)
          have hpeq : p'.1.1 * I.1 + p'.2.1 = p := by
            dsimp [p']
            rw [Nat.mul_comm, Nat.div_add_mod]
          rw [Bool.and_eq_true] at hpa
          refine ⟨p', ?_, ?_⟩
          · have hg := hget p'.1 p'.2
            rw [hpeq, hpa.1] at hg
            exact decide_eq_true_eq.mp hg.symm
          · have hadj := ruleAdjIdx_eq_ruleAdj I R p'.1 p'.2 u v
            rw [hpeq, hpa.2] at hadj
            exact (ruleAdj_eq_true_iff I.2 R p' (u, v)).mp hadj.symm
        · rintro ⟨⟨p₁, p₂⟩, hp', hadj⟩
          refine ⟨p₁.1 * I.1 + p₂.1, List.mem_range.mpr (idx_lt_mul p₁ p₂), ?_⟩
          rw [Bool.and_eq_true, hget p₁ p₂, ruleAdjIdx_eq_ruleAdj I R p₁ p₂ u v]
          exact ⟨decide_eq_true hp', (ruleAdj_eq_true_iff I.2 R (p₁, p₂) (u, v)).mpr hadj⟩
      dsimp only
      rw [Bool.or_eq_true, Bool.and_eq_true, hleft, hS, hany,
        decide_eq_true_eq, decide_eq_true_eq]
  have hk := hiter (I.1 * I.1)
  refine ⟨hk.1, fun u v ↦ ?_⟩
  rw [compReach, hk.2 u v]
  have hcard : verts.card ≤ I.1 * I.1 := by
    calc verts.card ≤ (Finset.univ : Finset (Fin I.1 × Fin I.1)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = I.1 * I.1 := by simp
  have hadd : I.1 * I.1 = (I.1 * I.1 - verts.card) + verts.card := (Nat.sub_add_cancel hcard).symm
  have hfix : safeStep I.2 R verts (safeComponentIn I.2 R verts (u₀, v₀)) =
      safeComponentIn I.2 R verts (u₀, v₀) := by
    ext q
    rw [mem_safeStep_iff]
    refine ⟨fun hq ↦ ?_, Or.inl⟩
    rcases hq with hq | ⟨hqv, p, hpC, hpq⟩
    · exact hq
    · exact safeStep_safeComponentIn_subset I.2 R verts hp Finset.Subset.rfl
        ((mem_safeStep_iff I.2 R verts _ q).mpr (Or.inr ⟨hqv, p, hpC, hpq⟩))
  rw [hadd, Function.iterate_add_apply, ← safeComponentIn_eq_iterate,
    iterate_safeStep_eq_of_fix I.2 R verts _ hfix]

end SafeMaskAndComponent

/-! ### 5. Component Spanning Checks and `existsSafeWalkAtGivenDistance` (`thm:algD`) -/

section PolyTimeAlgD

private def vertsSpanBool (n : ℕ) (C : List Bool) : Bool :=
  (List.range n).all fun v ↦
    (List.range n).any (fun j ↦ matGet n C v j) &&
      (List.range n).any fun i ↦ matGet n C i v

private def edgesSpanBool (n : ℕ) (A : List Bool) (R : MoveRule) (C : List Bool) : Bool :=
  vertsSpanBool n C &&
    (List.range (n * n)).all fun uv ↦
      let u := uv / n
      let v := uv % n
      !(matGet n A u v) ||
        ((List.range n).any (fun p2 ↦ (List.range n).any fun q2 ↦
          matGet n C u p2 && matGet n C v q2 &&
            ruleAdjIdx n A R (u * n + p2) (v * n + q2)) &&
         (List.range n).any fun p1 ↦ (List.range n).any fun q1 ↦
          matGet n C p1 u && matGet n C q1 v &&
            ruleAdjIdx n A R (p1 * n + u) (q1 * n + v))

private def compSpansBool (n : ℕ) (A : List Bool) (R : MoveRule) (goal : SpanGoal)
    (C : List Bool) : Bool :=
  match goal with
  | .vertex => vertsSpanBool n C
  | .edge => edgesSpanBool n A R C

private def existsSafeWalkList (n : ℕ) (A : List Bool) (D : ℕ) (R : MoveRule)
    (goal : SpanGoal) : Bool :=
  let S := safeMask n A D
  (List.range (n * n)).any fun p₀ ↦
    S.getD p₀ false && compSpansBool n A R goal (compReach n A R S p₀)

private lemma poly_vertsSpanBool {γ : Type} {enc : γ ↪ List Bool}
    {fn : γ → ℕ} {fC : γ → List Bool}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hC : ComputableInPolyTime fC enc encBits) :
    ComputableInPolyTime (fun x ↦ vertsSpanBool (fn x) (fC x)) enc encBool := by
  refine allWithInput (poly_range hn) ?_
  have hx := fst enc encUnary
  have hv := snd enc encUnary
  have hn1 := hn.comp hx
  have hC1 := hC.comp hx
  have h1 : ComputableInPolyTime (fun p : γ × ℕ ↦
      (List.range (fn p.1)).any fun j ↦ matGet (fn p.1) (fC p.1) p.2 j)
      (encPair enc encUnary) encBool := by
    refine anyWithInput (poly_range hn1) ?_
    have hp := fst (encPair enc encUnary) encUnary
    have hj := snd (encPair enc encUnary) encUnary
    exact poly_matGet (hn1.comp hp) (hC1.comp hp) (hv.comp hp) hj
  have h2 : ComputableInPolyTime (fun p : γ × ℕ ↦
      (List.range (fn p.1)).any fun i ↦ matGet (fn p.1) (fC p.1) i p.2)
      (encPair enc encUnary) encBool := by
    refine anyWithInput (poly_range hn1) ?_
    have hp := fst (encPair enc encUnary) encUnary
    have hi := snd (encPair enc encUnary) encUnary
    exact poly_matGet (hn1.comp hp) (hC1.comp hp) hi (hv.comp hp)
  exact poly_bool_and h1 h2

private lemma poly_edgesSpanBool {γ : Type} {enc : γ ↪ List Bool}
    {fn : γ → ℕ} {fA fC : γ → List Bool} {fR : γ → MoveRule}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hA : ComputableInPolyTime fA enc encBits)
    (hR : ComputableInPolyTime fR enc encMoveRule)
    (hC : ComputableInPolyTime fC enc encBits) :
    ComputableInPolyTime (fun x ↦ edgesSpanBool (fn x) (fA x) (fR x) (fC x)) enc encBool := by
  have hv := poly_vertsSpanBool hn hC
  have he : ComputableInPolyTime (fun x ↦
      (List.range (fn x * fn x)).all fun uv ↦
        let u := uv / fn x
        let v := uv % fn x
        !(matGet (fn x) (fA x) u v) ||
          ((List.range (fn x)).any (fun p2 ↦ (List.range (fn x)).any fun q2 ↦
            matGet (fn x) (fC x) u p2 && matGet (fn x) (fC x) v q2 &&
              ruleAdjIdx (fn x) (fA x) (fR x) (u * fn x + p2) (v * fn x + q2)) &&
           (List.range (fn x)).any (fun p1 ↦ (List.range (fn x)).any fun q1 ↦
            matGet (fn x) (fC x) p1 u && matGet (fn x) (fC x) q1 v &&
              ruleAdjIdx (fn x) (fA x) (fR x) (p1 * fn x + u) (q1 * fn x + v)))) enc encBool := by
    refine allWithInput (poly_range (unary_mul' hn hn)) ?_
    let enc1 := encPair enc encUnary
    have hx := fst enc encUnary
    have huv := snd enc encUnary
    have hn1 := hn.comp hx
    have hA1 := hA.comp hx
    have hR1 := hR.comp hx
    have hC1 := hC.comp hx
    have hu := unary_div' huv hn1
    have hv' := unary_mod' huv hn1
    have hnotAdj := poly_bool_not (poly_matGet hn1 hA1 hu hv')
    have hfstEdge : ComputableInPolyTime (fun a : γ × ℕ ↦
        (List.range (fn a.1)).any fun p2 ↦ (List.range (fn a.1)).any fun q2 ↦
          matGet (fn a.1) (fC a.1) (a.2 / fn a.1) p2 &&
            matGet (fn a.1) (fC a.1) (a.2 % fn a.1) q2 &&
            ruleAdjIdx (fn a.1) (fA a.1) (fR a.1)
              (a.2 / fn a.1 * fn a.1 + p2) (a.2 % fn a.1 * fn a.1 + q2)) enc1 encBool := by
      refine anyWithInput (poly_range hn1) ?_
      let enc2 := encPair enc1 encUnary
      have ha1 := fst enc1 encUnary
      have hp2 := snd enc1 encUnary
      have hn2 := hn1.comp ha1
      refine anyWithInput (poly_range hn2) ?_
      have ha2 := fst enc2 encUnary
      have hq2 := snd enc2 encUnary
      have hn3 := hn2.comp ha2
      have hA3 := (hA1.comp ha1).comp ha2
      have hR3 := (hR1.comp ha1).comp ha2
      have hC3 := (hC1.comp ha1).comp ha2
      have hu3 := (hu.comp ha1).comp ha2
      have hv3 := (hv'.comp ha1).comp ha2
      have hp2' := hp2.comp ha2
      have hidx1 := unary_add' (unary_mul' hu3 hn3) hp2'
      have hidx2 := unary_add' (unary_mul' hv3 hn3) hq2
      exact poly_bool_and
        (poly_bool_and (poly_matGet hn3 hC3 hu3 hp2') (poly_matGet hn3 hC3 hv3 hq2))
        (poly_ruleAdjIdx hn3 hA3 hR3 hidx1 hidx2)
    have hsndEdge : ComputableInPolyTime (fun a : γ × ℕ ↦
        (List.range (fn a.1)).any fun p1 ↦ (List.range (fn a.1)).any fun q1 ↦
          matGet (fn a.1) (fC a.1) p1 (a.2 / fn a.1) &&
            matGet (fn a.1) (fC a.1) q1 (a.2 % fn a.1) &&
            ruleAdjIdx (fn a.1) (fA a.1) (fR a.1)
              (p1 * fn a.1 + a.2 / fn a.1) (q1 * fn a.1 + a.2 % fn a.1)) enc1 encBool := by
      refine anyWithInput (poly_range hn1) ?_
      let enc2 := encPair enc1 encUnary
      have ha1 := fst enc1 encUnary
      have hp1 := snd enc1 encUnary
      have hn2 := hn1.comp ha1
      refine anyWithInput (poly_range hn2) ?_
      have ha2 := fst enc2 encUnary
      have hq1 := snd enc2 encUnary
      have hn3 := hn2.comp ha2
      have hA3 := (hA1.comp ha1).comp ha2
      have hR3 := (hR1.comp ha1).comp ha2
      have hC3 := (hC1.comp ha1).comp ha2
      have hu3 := (hu.comp ha1).comp ha2
      have hv3 := (hv'.comp ha1).comp ha2
      have hp1' := hp1.comp ha2
      have hidx1 := unary_add' (unary_mul' hp1' hn3) hu3
      have hidx2 := unary_add' (unary_mul' hq1 hn3) hv3
      exact poly_bool_and
        (poly_bool_and (poly_matGet hn3 hC3 hp1' hu3) (poly_matGet hn3 hC3 hq1 hv3))
        (poly_ruleAdjIdx hn3 hA3 hR3 hidx1 hidx2)
    exact poly_bool_or hnotAdj (poly_bool_and hfstEdge hsndEdge)
  exact poly_bool_and hv he

private lemma poly_compSpansBool {γ : Type} {enc : γ ↪ List Bool}
    {fn : γ → ℕ} {fA fC : γ → List Bool} {fR : γ → MoveRule} {fG : γ → SpanGoal}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hA : ComputableInPolyTime fA enc encBits)
    (hR : ComputableInPolyTime fR enc encMoveRule)
    (hG : ComputableInPolyTime fG enc encSpanGoal)
    (hC : ComputableInPolyTime fC enc encBits) :
    ComputableInPolyTime (fun x ↦ compSpansBool (fn x) (fA x) (fR x) (fG x) (fC x))
      enc encBool := by
  refine finite_cases
    (branch := fun goal x ↦ compSpansBool (fn x) (fA x) (fR x) goal (fC x))
    (tagEncoding := encSpanGoal) hG fun goal ↦ ?_
  cases goal with
  | vertex => simpa only [compSpansBool] using poly_vertsSpanBool hn hC
  | edge => simpa only [compSpansBool] using poly_edgesSpanBool hn hA hR hC

private lemma poly_existsSafeWalkList_binary {γ : Type} {enc : γ ↪ List Bool}
    {fn fD : γ → ℕ} {fA : γ → List Bool} {fR : γ → MoveRule} {fG : γ → SpanGoal}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hA : ComputableInPolyTime fA enc encBits)
    (hD : ComputableInPolyTime fD enc encNat)
    (hR : ComputableInPolyTime fR enc encMoveRule)
    (hG : ComputableInPolyTime fG enc encSpanGoal) :
    ComputableInPolyTime (fun x ↦ existsSafeWalkList (fn x) (fA x) (fD x) (fR x) (fG x))
      enc encBool := by
  refine anyWithInput (poly_range (unary_mul' hn hn)) ?_
  have hx := fst enc encUnary
  have hp₀ := snd enc encUnary
  have hn1 := hn.comp hx
  have hA1 := hA.comp hx
  have hR1 := hR.comp hx
  have hG1 := hG.comp hx
  have hS1 : ComputableInPolyTime (fun p : γ × ℕ ↦ safeMask (fn p.1) (fA p.1) (fD p.1))
      (encPair enc encUnary) encBits := poly_safeMask_binary hn1 hA1 (hD.comp hx)
  have hSp := bitsGetDWithInput hS1 hp₀ false
  have hC := poly_compReach hn1 hA1 hR1 hS1 hp₀
  have hsp := poly_compSpansBool hn1 hA1 hR1 hG1 hC
  exact poly_bool_and hSp hsp

private lemma vertsSpanBool_eq (I : FinGraph) {C : List Bool} {Cfin : Finset (Fin I.1 × Fin I.1)}
    (hC : ∀ u v : Fin I.1, matGet I.1 C u.1 v.1 = decide ((u, v) ∈ Cfin)) :
    vertsSpanBool I.1 C = componentSpansVerts Cfin := by
  rw [vertsSpanBool, componentSpansVerts_def, Bool.eq_iff_iff, List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro hall v
    have hand := hall v.1 (List.mem_range.mpr v.2)
    rw [Bool.and_eq_true] at hand
    rcases hand with ⟨h1, h2⟩
    rw [List.any_eq_true] at h1 h2
    obtain ⟨j, hj, h1'⟩ := h1
    obtain ⟨i, hi, h2'⟩ := h2
    have h1'' := hC v ⟨j, List.mem_range.mp hj⟩
    have h2'' := hC ⟨i, List.mem_range.mp hi⟩ v
    rw [h1'] at h1''
    rw [h2'] at h2''
    exact ⟨⟨(v, ⟨j, List.mem_range.mp hj⟩), decide_eq_true_eq.mp h1''.symm, rfl⟩,
      ⟨(⟨i, List.mem_range.mp hi⟩, v), decide_eq_true_eq.mp h2''.symm, rfl⟩⟩
  · intro hall v hv
    obtain ⟨⟨⟨p1, p2⟩, hp, hp1⟩, ⟨⟨q1, q2⟩, hq, hq2⟩⟩ := hall ⟨v, List.mem_range.mp hv⟩
    dsimp only at hp1 hq2
    subst hp1; subst hq2
    rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
    refine ⟨⟨p2.1, List.mem_range.mpr p2.2, ?_⟩, ⟨q1.1, List.mem_range.mpr q1.2, ?_⟩⟩
    · rw [hC ⟨v, List.mem_range.mp hv⟩ p2]; exact decide_eq_true hp
    · rw [hC q1 ⟨v, List.mem_range.mp hv⟩]; exact decide_eq_true hq

private lemma edgesSpanBool_eq (I : FinGraph) [DecidableRel I.2.Adj] (R : MoveRule) {C : List Bool}
    {Cfin : Finset (Fin I.1 × Fin I.1)}
    (hC : ∀ u v : Fin I.1, matGet I.1 C u.1 v.1 = decide ((u, v) ∈ Cfin)) :
    edgesSpanBool I.1 (adjBits I) R C = componentSpansEdges I.2 R Cfin := by
  rw [edgesSpanBool, componentSpansEdges_def, vertsSpanBool_eq I hC]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro hall u v huv
    have h := hall (u.1 * I.1 + v.1) (List.mem_range.mpr (idx_lt_mul u v))
    rw [idx_div, idx_mod, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hadj := adjBits_getD I u v
    change matGet I.1 (adjBits I) u.1 v.1 = decide (I.2.Adj u v) at hadj
    rw [decide_eq_true huv] at hadj
    rcases h with hfalse | hboth
    · rw [hadj] at hfalse; cases hfalse
    · rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at hboth
      rcases hboth with ⟨⟨p2, hp2, hq2⟩, ⟨p1, hp1, hq1⟩⟩
      rw [List.any_eq_true] at hq2 hq1
      rcases hq2 with ⟨q2, hq2', hpq2⟩
      rcases hq1 with ⟨q1, hq1', hpq1⟩
      rw [Bool.and_eq_true, Bool.and_eq_true] at hpq2 hpq1
      let p2' : Fin I.1 := ⟨p2, List.mem_range.mp hp2⟩
      let q2' : Fin I.1 := ⟨q2, List.mem_range.mp hq2'⟩
      let p1' : Fin I.1 := ⟨p1, List.mem_range.mp hp1⟩
      let q1' : Fin I.1 := ⟨q1, List.mem_range.mp hq1'⟩
      have hpC2 : (u, p2') ∈ Cfin := decide_eq_true_eq.mp (by rw [← hC u p2', hpq2.1.1])
      have hqC2 : (v, q2') ∈ Cfin := decide_eq_true_eq.mp (by rw [← hC v q2', hpq2.1.2])
      have hadj2 : ruleAdj I.2 R (u, p2') (v, q2') = true := by
        rw [← ruleAdjIdx_eq_ruleAdj I R u p2' v q2']; exact hpq2.2
      have hpC1 : (p1', u) ∈ Cfin := decide_eq_true_eq.mp (by rw [← hC p1' u, hpq1.1.1])
      have hqC1 : (q1', v) ∈ Cfin := decide_eq_true_eq.mp (by rw [← hC q1' v, hpq1.1.2])
      have hadj1 : ruleAdj I.2 R (p1', u) (q1', v) = true := by
        rw [← ruleAdjIdx_eq_ruleAdj I R p1' u q1' v]; exact hpq1.2
      exact ⟨⟨(u, p2'), hpC2, (v, q2'), hqC2, hadj2, rfl, rfl⟩,
        ⟨(p1', u), hpC1, (q1', v), hqC1, hadj1, rfl, rfl⟩⟩
  · intro hall uv huv
    have hn : 0 < I.1 := Nat.pos_of_ne_zero (by rintro h0; simp [h0] at huv)
    let u : Fin I.1 := ⟨uv / I.1, Nat.div_lt_of_lt_mul (List.mem_range.mp huv)⟩
    let v : Fin I.1 := ⟨uv % I.1, Nat.mod_lt _ hn⟩
    rw [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hadj : I.2.Adj u v
    · right
      obtain ⟨⟨p, hpC, q, hqC, hpq, hp1, hq1⟩,
        ⟨p', hpC', q', hqC', hpq', hp2, hq2⟩⟩ := hall u v hadj
      rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
      refine ⟨⟨p.2.1, List.mem_range.mpr p.2.2, List.any_eq_true.mpr
          ⟨q.2.1, List.mem_range.mpr q.2.2, ?_⟩⟩,
        ⟨p'.1.1, List.mem_range.mpr p'.1.2, List.any_eq_true.mpr
          ⟨q'.1.1, List.mem_range.mpr q'.1.2, ?_⟩⟩⟩
      · rw [Bool.and_eq_true, Bool.and_eq_true]
        have hp' : (u, p.2) ∈ Cfin := by rw [← hp1]; exact hpC
        have hq' : (v, q.2) ∈ Cfin := by rw [← hq1]; exact hqC
        have hadj' : ruleAdj I.2 R (u, p.2) (v, q.2) = true := by
          rw [← hp1, ← hq1]; exact hpq
        refine ⟨⟨(hC u p.2).trans (decide_eq_true hp'),
          (hC v q.2).trans (decide_eq_true hq')⟩, ?_⟩
        rw [ruleAdjIdx_eq_ruleAdj I R u p.2 v q.2]
        exact hadj'
      · rw [Bool.and_eq_true, Bool.and_eq_true]
        have hp'' : (p'.1, u) ∈ Cfin := by rw [← hp2]; exact hpC'
        have hq'' : (q'.1, v) ∈ Cfin := by rw [← hq2]; exact hqC'
        have hadj'' : ruleAdj I.2 R (p'.1, u) (q'.1, v) = true := by
          rw [← hp2, ← hq2]; exact hpq'
        refine ⟨⟨(hC p'.1 u).trans (decide_eq_true hp''),
          (hC q'.1 v).trans (decide_eq_true hq'')⟩, ?_⟩
        rw [ruleAdjIdx_eq_ruleAdj I R p'.1 u q'.1 v]
        exact hadj''
    · left
      have hbad := adjBits_getD I u v
      change matGet I.1 (adjBits I) u.1 v.1 = decide (I.2.Adj u v) at hbad
      rw [hbad]
      exact decide_eq_false hadj

private lemma compSpansBool_eq (I : FinGraph) [DecidableRel I.2.Adj] (R : MoveRule)
    (goal : SpanGoal) {C : List Bool} {Cfin : Finset (Fin I.1 × Fin I.1)}
    (hC : ∀ u v : Fin I.1, matGet I.1 C u.1 v.1 = decide ((u, v) ∈ Cfin)) :
    compSpansBool I.1 (adjBits I) R goal C = componentSpans I.2 R goal Cfin := by
  cases goal with
  | vertex =>
    dsimp [compSpansBool]
    rw [componentSpans_def]
    exact vertsSpanBool_eq I hC
  | edge =>
    dsimp [compSpansBool]
    rw [componentSpans_def]
    exact edgesSpanBool_eq I R hC

private lemma existsSafeWalkList_eq (I : FinGraph) [DecidableRel I.2.Adj] (D : ℕ)
    (R : MoveRule) (goal : SpanGoal) :
    existsSafeWalkList I.1 (adjBits I) D R goal =
      existsSafeWalkAtGivenDistance I.2 D R goal := by
  rw [existsSafeWalkList, existsSafeWalkAtGivenDistance_def, Bool.eq_iff_iff,
    List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p₀, hp₀, hand⟩
    have hlt : p₀ < I.1 * I.1 := List.mem_range.mp hp₀
    have hn : 0 < I.1 := Nat.pos_of_ne_zero (by rintro h0; simp [h0] at hlt)
    let u₀ : Fin I.1 := ⟨p₀ / I.1, Nat.div_lt_of_lt_mul hlt⟩
    let v₀ : Fin I.1 := ⟨p₀ % I.1, Nat.mod_lt _ hn⟩
    have hpeq : u₀.1 * I.1 + v₀.1 = p₀ := by dsimp [u₀, v₀]; rw [Nat.mul_comm, Nat.div_add_mod]
    rw [Bool.and_eq_true] at hand
    have hS : (u₀, v₀) ∈ safeVerts I.2 D := by
      have hg := safeMask_getD I D u₀ v₀
      rw [hpeq, hand.1] at hg
      exact decide_eq_true_eq.mp hg.symm
    have hC := (compReach_spec I D R hS).2
    have hsp := compSpansBool_eq I R goal (Cfin := safeComponentIn I.2 R (safeVerts I.2 D) (u₀, v₀))
      (fun u v ↦ hC u v)
    rw [← hpeq, hsp] at hand
    exact ⟨safeComponentIn I.2 R (safeVerts I.2 D) (u₀, v₀),
      by rw [safeComponents_def, Finset.mem_image]; exact ⟨(u₀, v₀), hS, rfl⟩, hand.2⟩
  · rintro ⟨C, hC, hspan⟩
    rw [safeComponents_def, Finset.mem_image] at hC
    obtain ⟨⟨u₀, v₀⟩, hp, rfl⟩ := hC
    refine ⟨u₀.1 * I.1 + v₀.1, List.mem_range.mpr (idx_lt_mul u₀ v₀), ?_⟩
    rw [Bool.and_eq_true, safeMask_getD I D u₀ v₀]
    refine ⟨decide_eq_true hp, ?_⟩
    have hC' := (compReach_spec I D R hp).2
    rw [compSpansBool_eq I R goal (Cfin := safeComponentIn I.2 R (safeVerts I.2 D) (u₀, v₀)) hC']
    exact hspan

/-- **Theorem 5.1 (`thm:algD`) in Turing-machine polynomial time**:
`existsSafeWalkAtGivenDistance` is uniformly computable in polynomial time over
`(I, D, R, goal)` with `I : FinGraph` encoded by `encFinGraph` and `D` in binary (`encNat`). -/
theorem existsSafeWalkAtGivenDistance_polyTime (dec : ∀ I : FinGraph, DecidableRel I.2.Adj) :
    ComputableInPolyTime
      (fun p : (FinGraph × ℕ) × (MoveRule × SpanGoal) ↦
        @existsSafeWalkAtGivenDistance _ _ _ p.1.1.2 (dec p.1.1) p.1.2 p.2.1 p.2.2)
      (encPair (encPair encFinGraph encNat) (encPair encMoveRule encSpanGoal)) encBool := by
  let encIn := encPair (encPair encFinGraph encNat) (encPair encMoveRule encSpanGoal)
  have h1 := fst (encPair encFinGraph encNat) (encPair encMoveRule encSpanGoal)
  have h2 := snd (encPair encFinGraph encNat) (encPair encMoveRule encSpanGoal)
  have hI : ComputableInPolyTime (fun p : (FinGraph × ℕ) × (MoveRule × SpanGoal) ↦ p.1.1)
      encIn encFinGraph := (fst encFinGraph encNat).comp h1
  have hD : ComputableInPolyTime (fun p : (FinGraph × ℕ) × (MoveRule × SpanGoal) ↦ p.1.2)
      encIn encNat := (snd encFinGraph encNat).comp h1
  have hR : ComputableInPolyTime (fun p : (FinGraph × ℕ) × (MoveRule × SpanGoal) ↦ p.2.1)
      encIn encMoveRule := (fst encMoveRule encSpanGoal).comp h2
  have hG : ComputableInPolyTime (fun p : (FinGraph × ℕ) × (MoveRule × SpanGoal) ↦ p.2.2)
      encIn encSpanGoal := (snd encMoveRule encSpanGoal).comp h2
  have hn := poly_finGraph_n.comp hI
  have hA := poly_finGraph_adj.comp hI
  simpa only [Function.comp_def, @existsSafeWalkList_eq _ (dec _)] using
    poly_existsSafeWalkList_binary hn hA hD hR hG

/-- **Theorem 5.1 (`thm:algD`) with unary distance parameter**:
`existsSafeWalkAtGivenDistance` is uniformly computable in polynomial time when `D` is encoded
in unary (`encUnary`). -/
theorem existsSafeWalkAtGivenDistance_unary_polyTime (dec : ∀ I : FinGraph, DecidableRel I.2.Adj) :
    ComputableInPolyTime
      (fun p : (FinGraph × ℕ) × (MoveRule × SpanGoal) ↦
        @existsSafeWalkAtGivenDistance _ _ _ p.1.1.2 (dec p.1.1) p.1.2 p.2.1 p.2.2)
      (encPair (encPair encFinGraph encUnary) (encPair encMoveRule encSpanGoal)) encBool := by
  let encU := encPair (encPair encFinGraph encUnary) (encPair encMoveRule encSpanGoal)
  have hconv : ComputableInPolyTime (fun p : (FinGraph × ℕ) × (MoveRule × SpanGoal) ↦ p)
      encU (encPair (encPair encFinGraph encNat) (encPair encMoveRule encSpanGoal)) := by
    have h1 := fst (encPair encFinGraph encUnary) (encPair encMoveRule encSpanGoal)
    have h2 := snd (encPair encFinGraph encUnary) (encPair encMoveRule encSpanGoal)
    have hI := (fst encFinGraph encUnary).comp h1
    have hD := unary_to_binary.comp ((snd encFinGraph encUnary).comp h1)
    exact (hI.prod hD).prod h2
  exact (existsSafeWalkAtGivenDistance_polyTime dec).comp hconv

/-- **Theorem 5.1 (`thm:algD`) for each fixed `(R, goal)`**. -/
theorem existsSafeWalkAtGivenDistance_polyTime_fixed
    (dec : ∀ I : FinGraph, DecidableRel I.2.Adj) (R : MoveRule) (goal : SpanGoal) :
    ComputableInPolyTime
      (fun p : FinGraph × ℕ ↦
        @existsSafeWalkAtGivenDistance _ _ _ p.1.2 (dec p.1) p.2 R goal)
      (encPair encFinGraph encNat) encBool :=
  (existsSafeWalkAtGivenDistance_polyTime dec).comp (id'.prod (const (R, goal)))

end PolyTimeAlgD

/-! ### 6. Polynomial-Time Radius and `computeSpan` (`thm:algComputeSpan`) -/

section PolyTimeSpan

private def eccLeBool (n : ℕ) (Rn Rk : List Bool) (u : ℕ) : Bool :=
  (List.range n).all fun v ↦ !(matGet n Rn u v) || matGet n Rk u v

private def radStep (par : (ℕ × List Bool) × List Bool) (acc k : ℕ) : ℕ :=
  let n := par.1.1
  let A := par.1.2
  let Rn := par.2
  let Rk := reachMatrix n A k
  if (List.range n).any (fun u ↦ eccLeBool n Rn Rk u) then min acc k else acc

private def computeRadiusList (n : ℕ) (A : List Bool) : ℕ :=
  if n = 0 then 0
  else
    let Rn := reachMatrix n A n
    (List.range n).foldl (radStep ((n, A), Rn)) n

private def spanStep (par : (ℕ × List Bool) × (MoveRule × SpanGoal)) (acc d : ℕ) : ℕ :=
  if existsSafeWalkList par.1.1 par.1.2 d par.2.1 par.2.2 then d else acc

private def computeSpanList (n : ℕ) (A : List Bool) (R : MoveRule) (goal : SpanGoal) : ℕ :=
  let r := computeRadiusList n A
  (List.range (r + 1)).foldl (spanStep ((n, A), (R, goal))) 0

private lemma poly_eccLeBool {γ : Type} {enc : γ ↪ List Bool}
    {fn fu : γ → ℕ} {fRn fRk : γ → List Bool}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hRn : ComputableInPolyTime fRn enc encBits)
    (hRk : ComputableInPolyTime fRk enc encBits)
    (hu : ComputableInPolyTime fu enc encUnary) :
    ComputableInPolyTime (fun x ↦ eccLeBool (fn x) (fRn x) (fRk x) (fu x)) enc encBool := by
  refine allWithInput (poly_range hn) ?_
  have hx := fst enc encUnary
  have hv := snd enc encUnary
  exact poly_bool_or
    (poly_bool_not (poly_matGet (hn.comp hx) (hRn.comp hx) (hu.comp hx) hv))
    (poly_matGet (hn.comp hx) (hRk.comp hx) (hu.comp hx) hv)

private lemma poly_radStep_raw :
    ComputableInPolyTime (fun p : (((ℕ × List Bool) × List Bool) × ℕ) × ℕ ↦
        radStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encBits) encBits) encUnary) encUnary)
      encUnary := by
  let encPar := encPair (encPair encUnary encBits) encBits
  let encA := encPair encPar encUnary
  let encT := encPair encA encUnary
  have h1 := fst encA encUnary
  have hpar := (fst encPar encUnary).comp h1
  have hacc := (snd encPar encUnary).comp h1
  have hk := snd encA encUnary
  have h11 := (fst (encPair encUnary encBits) encBits).comp hpar
  have hn := (fst encUnary encBits).comp h11
  have hA := (snd encUnary encBits).comp h11
  have hRn := (snd (encPair encUnary encBits) encBits).comp hpar
  have hRk := poly_reachMatrix hn hA hk
  have hcond : ComputableInPolyTime (fun p : (((ℕ × List Bool) × List Bool) × ℕ) × ℕ ↦
      (List.range p.1.1.1.1).any fun u ↦
        eccLeBool p.1.1.1.1 p.1.1.2 (reachMatrix p.1.1.1.1 p.1.1.1.2 p.2) u)
      encT encBool := by
    refine anyWithInput (poly_range hn) ?_
    have hp := fst encT encUnary
    have hu := snd encT encUnary
    exact poly_eccLeBool (hn.comp hp) (hRn.comp hp) (hRk.comp hp) hu
  have hmin : ComputableInPolyTime (fun p : (((ℕ × List Bool) × List Bool) × ℕ) × ℕ ↦
      min p.1.2 p.2) encT encUnary :=
    unary_min.comp (hacc.prod hk)
  exact ite hcond hmin hacc

private lemma poly_computeRadiusList {γ : Type} {enc : γ ↪ List Bool}
    {fn : γ → ℕ} {fA : γ → List Bool}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hA : ComputableInPolyTime fA enc encBits) :
    ComputableInPolyTime (fun x ↦ computeRadiusList (fn x) (fA x)) enc encUnary := by
  have hzero : ComputableInPolyTime (fun x ↦ decide (fn x = 0)) enc encBool :=
    unary_beq hn (const 0)
  have hfold : ComputableInPolyTime (fun x ↦
      (List.range (fn x)).foldl (radStep ((fn x, fA x), reachMatrix (fn x) (fA x) (fn x))) (fn x))
      enc encUnary := by
    have hRn := poly_reachMatrix hn hA hn
    let inv : γ → List ℕ → ℕ → Prop := fun x _ acc ↦ acc ≤ fn x
    have hpres : ∀ x consumed state value, consumed ++ [value] <+: List.range (fn x) →
        inv x consumed state →
        inv x (consumed ++ [value])
          (radStep ((fn x, fA x), reachMatrix (fn x) (fA x) (fn x)) state value) := by
      intro x _ state value _ hst
      dsimp [inv, radStep] at hst ⊢
      split_ifs
      · exact (Nat.min_le_left _ _).trans hst
      · exact hst
    refine (foldlWith_spec (par := fun x ↦ ((fn x, fA x), reachMatrix (fn x) (fA x) (fn x)))
      (list := fun x ↦ List.range (fn x)) (init := fn) (step := radStep)
      ((hn.prod hA).prod hRn) (poly_range hn) hn poly_radStep_raw inv
      (fun _ ↦ le_rfl) hpres hn.polyBounded
      (fun x _ state _ hst ↦ by simpa using hst)).1
  simpa only [computeRadiusList] using ite_decide hzero (const 0) hfold

private lemma computeRadiusList_le (n : ℕ) (A : List Bool) :
    computeRadiusList n A ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp [computeRadiusList]
  · simp only [computeRadiusList, hn, ↓reduceIte]
    have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ n →
        l.foldl (radStep ((n, A), reachMatrix n A n)) acc ≤ n := by
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons k rest ih =>
        intro acc hacc
        rw [List.foldl_cons]
        apply ih
        dsimp [radStep]
        split_ifs
        · exact (Nat.min_le_left _ _).trans hacc
        · exact hacc
    exact hfold (List.range n) n le_rfl

private lemma computeRadiusList_eq (I : FinGraph) [DecidableRel I.2.Adj] :
    computeRadiusList I.1 (adjBits I) = computeRadius I.2 := by
  rw [computeRadius_def]
  have hcard : Fintype.card (Fin I.1) = I.1 := Fintype.card_fin I.1
  by_cases hn0 : I.1 = 0
  · have hemp : ¬(Finset.univ : Finset (Fin I.1)).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty, ← Finset.card_eq_zero, Finset.card_univ, hcard]
      exact hn0
    simp only [computeRadiusList, hn0, ↓reduceIte, hemp, ↓reduceDIte]
  · have hpos : 0 < I.1 := Nat.pos_of_ne_zero hn0
    have hne : (Finset.univ : Finset (Fin I.1)).Nonempty :=
      ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    simp only [computeRadiusList, hn0, ↓reduceIte, hne, ↓reduceDIte]
    set rad := (Finset.univ : Finset (Fin I.1)).inf' hne (computeEccent I.2)
    have hrad_le : rad ≤ I.1 := by
      have h0 := (Finset.inf'_le (computeEccent I.2) (Finset.mem_univ (⟨0, hpos⟩ : Fin I.1))).trans
        (computeEccent_le_card I.2 ⟨0, hpos⟩)
      rwa [hcard] at h0
    have hecc_spec : ∀ k ≤ I.1, ∀ u : Fin I.1,
        eccLeBool I.1 (reachMatrix I.1 (adjBits I) I.1) (reachMatrix I.1 (adjBits I) k) u.1 =
          decide (computeEccent I.2 u ≤ k) := by
      intro k hk u
      have hRn := reachMatrix_spec I I.1
      have hRk := reachMatrix_spec I k
      rw [eccLeBool, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro hall
        rw [computeEccent_def, Finset.sup_le_iff]
        intro v _
        have hv := hall v.1 (List.mem_range.mpr v.2)
        rw [Bool.or_eq_true, Bool.not_eq_true', hRn.2 u v, hRk.2 u v] at hv
        by_cases hreach : v ∈ bfsBall I.2 u I.1
        · have hv' : v ∈ bfsBall I.2 u k := by
            rcases hv with hfalse | htrue
            · rw [decide_eq_true hreach] at hfalse; cases hfalse
            · exact decide_eq_true_eq.mp htrue
          have hed := (mem_bfsBall_iff_edist_le I.2 u v k).mp hv'
          have hre : I.2.Reachable u v :=
            SimpleGraph.edist_ne_top_iff_reachable.mp
              (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
          rw [computeDist_eq_dist_of_reachable I.2 hre]
          rw [← hre.coe_dist_eq_edist] at hed
          exact_mod_cast hed
        · have hreach' : v ∉ bfsBall I.2 u (Fintype.card (Fin I.1)) := by rwa [hcard]
          rw [computeDist_eq_zero_of_not_mem_bfsBall I.2 u v hreach']
          exact Nat.zero_le k
      · intro hle v hv
        let v' : Fin I.1 := ⟨v, List.mem_range.mp hv⟩
        rw [Bool.or_eq_true, Bool.not_eq_true', hRn.2 u v', hRk.2 u v']
        by_cases hreach : v' ∈ bfsBall I.2 u I.1
        · right
          have hed := (mem_bfsBall_iff_edist_le I.2 u v' I.1).mp hreach
          have hre : I.2.Reachable u v' :=
            SimpleGraph.edist_ne_top_iff_reachable.mp
              (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
          have hcd : computeDist I.2 u v' ≤ k := by
            calc computeDist I.2 u v' ≤ computeEccent I.2 u := by
                  rw [computeEccent_def]
                  exact Finset.le_sup (Finset.mem_univ v')
              _ ≤ k := hle
          rw [computeDist_eq_dist_of_reachable I.2 hre] at hcd
          have hed' : I.2.edist u v' ≤ (k : ℕ∞) := by
            rw [← hre.coe_dist_eq_edist]
            exact_mod_cast hcd
          exact decide_eq_true ((mem_bfsBall_iff_edist_le I.2 u v' k).mpr hed')
        · left
          exact decide_eq_false hreach
    have hany_spec : ∀ k ≤ I.1,
        ((List.range I.1).any fun u ↦ eccLeBool I.1 (reachMatrix I.1 (adjBits I) I.1)
          (reachMatrix I.1 (adjBits I) k) u) = decide (rad ≤ k) := by
      intro k hk
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨u, hu, hecc⟩
        let u' : Fin I.1 := ⟨u, List.mem_range.mp hu⟩
        have he := hecc_spec k hk u'
        rw [hecc] at he
        exact (Finset.inf'_le (computeEccent I.2) (Finset.mem_univ u')).trans
          (decide_eq_true_eq.mp he.symm)
      · intro hle
        obtain ⟨u', _, hu'⟩ := Finset.exists_mem_eq_inf' hne (computeEccent I.2)
        refine ⟨u'.1, List.mem_range.mpr u'.2, ?_⟩
        rw [hecc_spec k hk u']
        exact decide_eq_true (hu'.symm ▸ hle)
    have hfold_gen : ∀ m ≤ I.1,
        (List.range m).foldl (radStep ((I.1, adjBits I), reachMatrix I.1 (adjBits I) I.1)) I.1 =
          if m ≤ rad then I.1 else rad := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hm)]
        dsimp [radStep]
        rw [hany_spec m (Nat.le_of_succ_le hm)]
        by_cases hmr : rad ≤ m
        · by_cases hlt : m ≤ rad
          · have heq : m = rad := Nat.le_antisymm hlt hmr
            subst heq
            simp [hrad_le]
          · have hm1 : ¬(m + 1 ≤ rad) := by omega
            simp [hmr, hlt, hm1]
        · have hm1 : m + 1 ≤ rad := Nat.succ_le_of_lt (Nat.lt_of_not_le hmr)
          have hm0 : m ≤ rad := Nat.le_of_succ_le hm1
          simp [hm0, hm1, hmr]
    have hfin := hfold_gen I.1 le_rfl
    rw [hfin]
    by_cases hle : I.1 ≤ rad
    · rw [Nat.le_antisymm hrad_le hle]
      simp
    · simp [hle]

/-- Computability of `computeRadius` in Turing-machine polynomial time. -/
theorem computeRadius_polyTime (dec : ∀ I : FinGraph, DecidableRel I.2.Adj) :
    ComputableInPolyTime (fun I : FinGraph ↦ @computeRadius _ _ _ I.2 (dec I))
      encFinGraph encUnary := by
  simpa only [@computeRadiusList_eq _ (dec _)] using
    poly_computeRadiusList poly_finGraph_n poly_finGraph_adj

private lemma poly_spanStep_raw :
    ComputableInPolyTime (fun p : (((ℕ × List Bool) × (MoveRule × SpanGoal)) × ℕ) × ℕ ↦
        spanStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encBits) (encPair encMoveRule encSpanGoal))
        encUnary) encUnary)
      encUnary := by
  let encPar := encPair (encPair encUnary encBits) (encPair encMoveRule encSpanGoal)
  let encA := encPair encPar encUnary
  let encT := encPair encA encUnary
  have h1 := fst encA encUnary
  have hpar := (fst encPar encUnary).comp h1
  have hacc := (snd encPar encUnary).comp h1
  have hd := snd encA encUnary
  have h11 := (fst (encPair encUnary encBits) (encPair encMoveRule encSpanGoal)).comp hpar
  have h12 := (snd (encPair encUnary encBits) (encPair encMoveRule encSpanGoal)).comp hpar
  have hn := (fst encUnary encBits).comp h11
  have hA := (snd encUnary encBits).comp h11
  have hR := (fst encMoveRule encSpanGoal).comp h12
  have hG := (snd encMoveRule encSpanGoal).comp h12
  have hcond := poly_existsSafeWalkList_binary hn hA (unary_to_binary.comp hd) hR hG
  exact ite hcond hd hacc

private lemma poly_computeSpanList {γ : Type} {enc : γ ↪ List Bool}
    {fn : γ → ℕ} {fA : γ → List Bool} {fR : γ → MoveRule} {fG : γ → SpanGoal}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hA : ComputableInPolyTime fA enc encBits)
    (hR : ComputableInPolyTime fR enc encMoveRule)
    (hG : ComputableInPolyTime fG enc encSpanGoal) :
    ComputableInPolyTime (fun x ↦ computeSpanList (fn x) (fA x) (fR x) (fG x)) enc encUnary := by
  have hr := poly_computeRadiusList hn hA
  have hlist : ComputableInPolyTime (fun x ↦ List.range (computeRadiusList (fn x) (fA x) + 1))
      enc (encList encUnary) := poly_range (unary_add' hr (const 1))
  let inv : γ → List ℕ → ℕ → Prop := fun x _ acc ↦ acc ≤ fn x
  have hpres : ∀ x consumed state value,
      consumed ++ [value] <+: List.range (computeRadiusList (fn x) (fA x) + 1) →
      inv x consumed state →
      inv x (consumed ++ [value])
        (spanStep ((fn x, fA x), (fR x, fG x)) state value) := by
    intro x consumed state value hpre hst
    have hmem : value ∈ List.range (computeRadiusList (fn x) (fA x) + 1) :=
      hpre.subset (by simp)
    have hlt : value < computeRadiusList (fn x) (fA x) + 1 := List.mem_range.mp hmem
    have hval : value ≤ fn x :=
      (Nat.lt_succ_iff.mp hlt).trans (computeRadiusList_le (fn x) (fA x))
    dsimp [inv, spanStep] at hst ⊢
    split_ifs
    · exact hval
    · exact hst
  refine (foldlWith_spec (par := fun x ↦ ((fn x, fA x), (fR x, fG x)))
    (list := fun x ↦ List.range (computeRadiusList (fn x) (fA x) + 1))
    (init := fun _ ↦ 0) (step := spanStep)
    ((hn.prod hA).prod (hR.prod hG)) hlist (const 0) poly_spanStep_raw inv
    (fun _ ↦ Nat.zero_le _) hpres hn.polyBounded
    (fun x _ state _ hst ↦ by simpa using hst)).1

private lemma computeSpanList_eq (I : FinGraph) [DecidableRel I.2.Adj]
    (R : MoveRule) (goal : SpanGoal) :
    computeSpanList I.1 (adjBits I) R goal = computeSpan I.2 R goal := by
  rw [computeSpanList, computeSpan_def, computeRadiusList_eq]
  have hfold : ∀ k : ℕ,
      (List.range (k + 1)).foldl (spanStep ((I.1, adjBits I), (R, goal))) 0 =
        computeSpanAux I.2 R goal k := by
    intro k
    induction k with
    | zero =>
      rw [computeSpanAux_zero, List.range_succ, List.range_zero, List.nil_append,
        List.foldl_cons, List.foldl_nil]
      dsimp [spanStep]
      split_ifs <;> rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        computeSpanAux_succ]
      dsimp [spanStep]
      rw [existsSafeWalkList_eq]
  exact hfold (computeRadius I.2)

/-- **Theorem 5.2 (`thm:algComputeSpan`) in Turing-machine polynomial time**:
`computeSpan` is uniformly computable in polynomial time over `(I, R, goal)` with `I : FinGraph`
encoded by `encFinGraph` and output in unary (`encUnary`). -/
theorem computeSpan_polyTime (dec : ∀ I : FinGraph, DecidableRel I.2.Adj) :
    ComputableInPolyTime
      (fun p : FinGraph × (MoveRule × SpanGoal) ↦
        @computeSpan _ _ _ p.1.2 (dec p.1) p.2.1 p.2.2)
      (encPair encFinGraph (encPair encMoveRule encSpanGoal)) encUnary := by
  let encIn := encPair encFinGraph (encPair encMoveRule encSpanGoal)
  have hI := fst encFinGraph (encPair encMoveRule encSpanGoal)
  have h2 := snd encFinGraph (encPair encMoveRule encSpanGoal)
  have hR := (fst encMoveRule encSpanGoal).comp h2
  have hG := (snd encMoveRule encSpanGoal).comp h2
  simpa only [Function.comp_def, @computeSpanList_eq _ (dec _)] using
    poly_computeSpanList (poly_finGraph_n.comp hI) (poly_finGraph_adj.comp hI) hR hG

/-- **Theorem 5.2 (`thm:algComputeSpan`) with binary output encoding (`encNat`)**. -/
theorem computeSpan_binary_polyTime (dec : ∀ I : FinGraph, DecidableRel I.2.Adj) :
    ComputableInPolyTime
      (fun p : FinGraph × (MoveRule × SpanGoal) ↦
        @computeSpan _ _ _ p.1.2 (dec p.1) p.2.1 p.2.2)
      (encPair encFinGraph (encPair encMoveRule encSpanGoal)) encNat :=
  unary_to_binary.comp (computeSpan_polyTime dec)

/-- **Theorem 5.2 (`thm:algComputeSpan`) for each fixed `(R, goal)`**. -/
theorem computeSpan_polyTime_fixed
    (dec : ∀ I : FinGraph, DecidableRel I.2.Adj) (R : MoveRule) (goal : SpanGoal) :
    ComputableInPolyTime
      (fun I : FinGraph ↦ @computeSpan _ _ _ I.2 (dec I) R goal)
      encFinGraph encUnary :=
  (computeSpan_polyTime dec).comp (id'.prod (const (R, goal)))

end PolyTimeSpan

end Papers.arxiv_2111_08980


