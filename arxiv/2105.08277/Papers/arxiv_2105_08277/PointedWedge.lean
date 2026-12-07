module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takao Komatsu, "Asymmetric Circular Graph
   with Hosoya Index and Negative Continued Fractions", arXiv:2105.08277,
   https://arxiv.org/abs/2105.08277. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_08277.CaterpillarBond

import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Delete

/-!
# Branched Continued Fractions, Pointed Wedges, and Radial Amalgamations

Formalization of unreduced branched and multidimensional continued fractions together with
pointed-wedge, bond-bundle prepending, and `m`-fold radial multigraph amalgamations on canonical
`Graph` carriers for Section 4 of Komatsu (`arXiv:2105.08277v2`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2105_08277.evalBranchedCFPair`,
  `Papers.arxiv_2105_08277.iterUnreducedAdd`,
  `Papers.arxiv_2105_08277.evalMultiDimCFPair`:
  unreduced numerator-denominator evaluation of branched and multidimensional continued fractions.
- `Papers.arxiv_2105_08277.iceCrystalASeq`,
  `Papers.arxiv_2105_08277.iceCrystalBSeq`,
  `Papers.arxiv_2105_08277.evalMultiDimCFPair_iceCrystal`,
  `Papers.arxiv_2105_08277.periodic2DCFPair`:
  closed-form and recursive continued-fraction pairs for the ice-crystal and periodic
  two-dimensional radial families.
- `Papers.arxiv_2105_08277.pointedWedge`,
  `Papers.arxiv_2105_08277.hosoyaIndex_pointedWedge`,
  `Papers.arxiv_2105_08277.hosoyaIndex_deleteVerts_pointedWedge`,
  `Papers.arxiv_2105_08277.satHosoyaIndex_pointedWedge`:
  amalgamation of two multigraphs at a distinguished vertex and its Hosoya identities.
- `Papers.arxiv_2105_08277.prependBondBundle`,
  `Papers.arxiv_2105_08277.mFoldRadialGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_mFoldRadialGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_mFoldRadialGraph_of_pos`:
  parallel bond-bundle prepending and `m`-fold radial multigraph wedges with their Hosoya formulas.

## Source correspondence

- Unreduced fraction addition convention (Section 3 Remark (1), lines 334–343 of
  `main.tex`).
- Branched continued fraction and multidimensional continued fraction definitions and closed forms
  (Section 4, lines 441–595).
- Pointed-wedge and `m`-fold radial amalgamation formulas underlying Lemma 3
  (``, lines 441–456) and Theorem 2 (``, lines 542–564).

## Formalization Notes

None for the continued-fraction evaluations and multigraph amalgamation identities in this module;
see `Papers/arxiv_2105_08277/RadialGraph.lean` for the branched caterpillar-bond counterexamples.
-/

public section

open Set
open scoped Graph Finset

namespace Papers.arxiv_2105_08277

/-! ### Unreduced Branched and Multidimensional Continued Fractions -/

section BranchedContinuedFractions

/-- Unreduced fraction addition is associative over any semiring. -/
theorem unreducedAdd_assoc {K : Type*} [Semiring K] (x y z : K × K) :
    unreducedAdd (unreducedAdd x y) z = unreducedAdd x (unreducedAdd y z) := by
  ext <;> simp [add_mul, mul_add, mul_assoc, add_assoc]

/-- Bottom-up unreduced evaluation of a branched continued fraction
`A 0 + b 1 / (A 1 + b 2 / (A 2 + ... + b n / A n))` where each partial denominator `A k` is
represented as an unreduced numerator-denominator pair `(P_k, Q_k)`. -/
def evalBranchedCFPair {K : Type*} [Semiring K] (A : ℕ → K × K) (b : ℕ → K) : ℕ → K × K
  | 0 => A 0
  | n + 1 =>
    let tail := evalBranchedCFPair (fun k ↦ A (k + 1)) (fun k ↦ b (k + 1)) n
    unreducedAdd (A 0) (b 1 * tail.2, tail.1)

@[simp]
theorem evalBranchedCFPair_zero {K : Type*} [Semiring K] (A : ℕ → K × K) (b : ℕ → K) :
    evalBranchedCFPair A b 0 = A 0 := by rfl

@[simp]
theorem evalBranchedCFPair_succ {K : Type*} [Semiring K] (A : ℕ → K × K) (b : ℕ → K) (n : ℕ) :
    evalBranchedCFPair A b (n + 1) =
      let tail := evalBranchedCFPair (fun k ↦ A (k + 1)) (fun k ↦ b (k + 1)) n
      unreducedAdd (A 0) (b 1 * tail.2, tail.1) := by rfl

/-- `evalBranchedCFPair A b n` depends only on `A k` (`0 ≤ k ≤ n`) and `b k` (`1 ≤ k ≤ n`). -/
theorem evalBranchedCFPair_congr {K : Type*} [Semiring K] {A₁ A₂ : ℕ → K × K} {b₁ b₂ : ℕ → K}
    {n : ℕ} (hA : ∀ k ≤ n, A₁ k = A₂ k) (hb : ∀ k, 1 ≤ k → k ≤ n → b₁ k = b₂ k) :
    evalBranchedCFPair A₁ b₁ n = evalBranchedCFPair A₂ b₂ n := by
  induction n generalizing A₁ A₂ b₁ b₂ with
  | zero => simp [hA 0 le_rfl]
  | succ m ih =>
    have htail := ih (fun k hk ↦ hA (k + 1) (by omega))
      (fun k h1 hk ↦ hb (k + 1) (by omega) (by omega))
    simp only [evalBranchedCFPair_succ, htail, hA 0 (Nat.zero_le _), hb 1 le_rfl (by omega)]

/-- When every partial-denominator pair has unit denominator `(a k, 1)`, `evalBranchedCFPair`
coincides with `evalGenCFPair`. -/
theorem evalBranchedCFPair_eq_evalGenCFPair {K : Type*} [Semiring K] (a b : ℕ → K) (n : ℕ) :
    evalBranchedCFPair (fun k ↦ (a k, 1)) b n = evalGenCFPair a b n := by
  induction n generalizing a b with
  | zero => simp
  | succ m ih =>
    simp only [evalBranchedCFPair_succ, evalGenCFPair_succ,
      ih (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))]

/-- Over a commutative semiring, `evalBranchedCFPair` on unit-denominator pairs `(a k, 1)` equals
`(continuantNum a b n, continuantDen a b n)`. -/
theorem evalBranchedCFPair_eq_continuant {K : Type*} [CommSemiring K] (a b : ℕ → K) (n : ℕ) :
    evalBranchedCFPair (fun k ↦ (a k, 1)) b n = (continuantNum a b n, continuantDen a b n) := by
  rw [evalBranchedCFPair_eq_evalGenCFPair, evalGenCFPair_eq_continuant]

/-- Updating a single position `idx ≤ n` in `(fun h ↦ (a h, 1))` by an arbitrary pair `(P, Q)`
produces numerator and denominator entries that are homogeneous linear in `(P, Q)`. -/
theorem evalBranchedCFPair_update_linear {K : Type*} [CommSemiring K] (a b : ℕ → K)
    {n idx : ℕ} (hidx : idx ≤ n) (P Q : K) :
    let u := evalBranchedCFPair (Function.update (fun h ↦ (a h, (1 : K))) idx (1, 0)) b n
    let v := evalBranchedCFPair (Function.update (fun h ↦ (a h, (1 : K))) idx (0, 1)) b n
    evalBranchedCFPair (Function.update (fun h ↦ (a h, (1 : K))) idx (P, Q)) b n =
      (P * u.1 + Q * v.1, P * u.2 + Q * v.2) := by
  induction n generalizing a b idx with
  | zero =>
    have h0 : idx = 0 := Nat.eq_zero_of_le_zero hidx
    subst h0
    ext <;> simp
  | succ m ih =>
    rcases idx with _ | j
    · have hshift : ∀ x : K × K,
          (fun k ↦ Function.update (fun h ↦ (a h, (1 : K))) 0 x (k + 1)) =
            fun k ↦ (a (k + 1), (1 : K)) := by
        intro x; ext k <;> simp
      simp only [evalBranchedCFPair_succ, hshift, Function.update_self]
      ext <;> simp
    · have hj : j ≤ m := Nat.le_of_succ_le_succ hidx
      have hshift : ∀ x : K × K,
          (fun k ↦ Function.update (fun h ↦ (a h, (1 : K))) (j + 1) x (k + 1)) =
            Function.update (fun h ↦ (a (h + 1), (1 : K))) j x := by
        intro x; ext k <;> by_cases hk : k = j <;> simp [hk]
      have ih' := ih (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) hj
      dsimp only at ih' ⊢
      simp only [evalBranchedCFPair_succ, hshift, ih']
      ext
      · simp; ring
      · simp

/-- Over a field, replacing the head entry `a 0` by a pair `(P, Q)` with `Q ≠ 0` scales the scalar
continuant `continuantNum` evaluated at `P / Q` by the factor `Q`. -/
theorem evalBranchedCFPair_head_eq_mul_continuantNum {K : Type*} [Field K] (a b : ℕ → K)
    (P Q : K) (hQ : Q ≠ 0) (n : ℕ) :
    (evalBranchedCFPair (Function.update (fun h ↦ (a h, (1 : K))) 0 (P, Q)) b n).1 =
      Q * continuantNum (Function.update a 0 (P / Q)) b n := by
  rcases n with _ | m
  · simp [mul_div_cancel₀ _ hQ]
  · have hshift1 :
        (fun k ↦ Function.update (fun h ↦ (a h, (1 : K))) 0 (P, Q) (k + 1)) =
          fun k ↦ (a (k + 1), (1 : K)) := by ext k <;> simp
    have hshift2 : (fun k ↦ Function.update a 0 (P / Q) (k + 1)) = fun k ↦ a (k + 1) := by
      ext k; simp
    rw [evalBranchedCFPair_succ, hshift1, evalBranchedCFPair_eq_continuant,
      continuantNum_succ_eq_shift, hshift2]
    simp only [Function.update_self, unreducedAdd_fst]
    calc
      P * continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m +
          Q * (b 1 * continuantDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m)
        = Q * (P / Q) * continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m +
            Q * (b 1 * continuantDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m) := by
          rw [mul_div_cancel₀ _ hQ]
      _ = Q * (P / Q * continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m +
            b 1 * continuantDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m) := by ring

/-- Repeated unreduced addition of `m` copies of `term` onto `base`. -/
def iterUnreducedAdd {K : Type*} [Semiring K] (base term : K × K) : ℕ → K × K
  | 0 => base
  | m + 1 => unreducedAdd (iterUnreducedAdd base term m) term

@[simp]
theorem iterUnreducedAdd_zero {K : Type*} [Semiring K] (base term : K × K) :
    iterUnreducedAdd base term 0 = base := by rfl

@[simp]
theorem iterUnreducedAdd_succ {K : Type*} [Semiring K] (base term : K × K) (m : ℕ) :
    iterUnreducedAdd base term (m + 1) =
      unreducedAdd (iterUnreducedAdd base term m) term := by rfl

/-- Closed form for `iterUnreducedAdd (h, 1) (u, v) m` when `1 ≤ m` over a commutative semiring. -/
theorem iterUnreducedAdd_eq_of_pos {K : Type*} [CommSemiring K] (h u v : K) {m : ℕ}
    (hm : 1 ≤ m) :
    iterUnreducedAdd (h, 1) (u, v) m = ((h * v + (m : K) * u) * v ^ (m - 1), v ^ m) := by
  rcases m with _ | k
  · omega
  · clear hm
    induction k with
    | zero => ext <;> simp
    | succ j ih =>
      rw [iterUnreducedAdd_succ, ih]
      ext
      · simp only [unreducedAdd_fst, Nat.add_sub_cancel_right, pow_succ, Nat.cast_add,
          Nat.cast_one]
        ring
      · simp [pow_succ]

/-- Unreduced evaluation of the multidimensional continued fraction
`m * (a₀ - 1) + 1 + (b 1 / (A 1 + ... + b n / A n)) + ... + (b 1 / (A 1 + ... + b n / A n))`
with `m` identical `n`-step branched arms. -/
def evalMultiDimCFPair (a₀ m : ℕ) (A : ℕ → ℕ × ℕ) (b : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (m * (a₀ - 1) + 1, 1)
  | n + 1 =>
    let tail := evalBranchedCFPair (fun k ↦ A (k + 1)) (fun k ↦ b (k + 1)) n
    iterUnreducedAdd (m * (a₀ - 1) + 1, 1) (b 1 * tail.2, tail.1) m

@[simp]
theorem evalMultiDimCFPair_zero (a₀ m : ℕ) (A : ℕ → ℕ × ℕ) (b : ℕ → ℕ) :
    evalMultiDimCFPair a₀ m A b 0 = (m * (a₀ - 1) + 1, 1) := by rfl

@[simp]
theorem evalMultiDimCFPair_succ (a₀ m : ℕ) (A : ℕ → ℕ × ℕ) (b : ℕ → ℕ) (n : ℕ) :
    evalMultiDimCFPair a₀ m A b (n + 1) =
      let tail := evalBranchedCFPair (fun k ↦ A (k + 1)) (fun k ↦ b (k + 1)) n
      iterUnreducedAdd (m * (a₀ - 1) + 1, 1) (b 1 * tail.2, tail.1) m := by rfl

/-- Closed form for `evalMultiDimCFPair a₀ m A b (n + 1)` when `1 ≤ m`. -/
theorem evalMultiDimCFPair_succ_eq_of_pos (a₀ : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (A : ℕ → ℕ × ℕ) (b : ℕ → ℕ) (n : ℕ) :
    let tail := evalBranchedCFPair (fun k ↦ A (k + 1)) (fun k ↦ b (k + 1)) n
    evalMultiDimCFPair a₀ m A b (n + 1) =
      (((m * (a₀ - 1) + 1) * tail.1 + m * (b 1 * tail.2)) * tail.1 ^ (m - 1), tail.1 ^ m) := by
  dsimp only
  rw [evalMultiDimCFPair_succ, iterUnreducedAdd_eq_of_pos _ _ _ hm]
  simp

/-- When `m = 1` and `1 ≤ a₀`, the `1`-fold multidimensional continued fraction reduces to the
single-arm branched continued fraction with head `(a₀, 1)`. -/
theorem evalMultiDimCFPair_one_eq_evalBranchedCFPair {a₀ : ℕ} (ha₀ : 1 ≤ a₀)
    (A : ℕ → ℕ × ℕ) (b : ℕ → ℕ) (n : ℕ) :
    evalMultiDimCFPair a₀ 1 A b n =
      evalBranchedCFPair (Function.update A 0 (a₀, 1)) b n := by
  have ha : a₀ - 1 + 1 = a₀ := by omega
  rcases n with _ | k
  · simp only [evalMultiDimCFPair_zero, one_mul, ha, evalBranchedCFPair_zero,
      Function.update_self]
  · have hshift : (fun i ↦ Function.update A 0 (a₀, 1) (i + 1)) = fun i ↦ A (i + 1) := by
      ext i <;> simp
    simp only [evalMultiDimCFPair_succ, one_mul, ha, iterUnreducedAdd_succ,
      iterUnreducedAdd_zero, evalBranchedCFPair_succ, Function.update_self, hshift]

/-- Spine leaf-count sequence `(2, 3, 3, ...)` for the ice-crystal radial arm
`D_3(2, 3, 3; 2, 3)`. -/
def iceCrystalASeq : ℕ → ℕ
  | 0 => 2
  | _ => 3

/-- Unapplied characterization of `iceCrystalASeq`. -/
theorem iceCrystalASeq_def :
    iceCrystalASeq = fun | 0 => 2 | _ => 3 := by rfl

@[simp]
theorem iceCrystalASeq_zero : iceCrystalASeq 0 = 2 := by rfl

@[simp]
theorem iceCrystalASeq_succ (k : ℕ) : iceCrystalASeq (k + 1) = 3 := by rfl

/-- Every entry of `iceCrystalASeq` is at least `1`. -/
theorem iceCrystalASeq_pos (k : ℕ) : 1 ≤ iceCrystalASeq k := by
  rcases k with _ | _ <;> simp

/-- Bond-multiplicity sequence `b_1 = 2, b_2 = 3` for the ice-crystal radial arm
`D_3(2, 3, 3; 2, 3)`. -/
def iceCrystalBSeq : ℕ → ℕ
  | 1 => 2
  | _ => 3

/-- Unapplied characterization of `iceCrystalBSeq`. -/
theorem iceCrystalBSeq_def :
    iceCrystalBSeq = fun | 1 => 2 | _ => 3 := by rfl

@[simp]
theorem iceCrystalBSeq_zero : iceCrystalBSeq 0 = 3 := by rfl

@[simp]
theorem iceCrystalBSeq_one : iceCrystalBSeq 1 = 2 := by rfl

@[simp]
theorem iceCrystalBSeq_succ_succ (k : ℕ) : iceCrystalBSeq (k + 2) = 3 := by rfl

/-- Closed-form unreduced evaluation of `m + 1 + (2 / (3 + 3/3)) + ... + (2 / (3 + 3/3))`
(`m` radial parts, `m ≥ 1`), yielding `((18 * m + 12) * 12 ^ (m - 1), 12 ^ m)`. -/
theorem evalMultiDimCFPair_iceCrystal {m : ℕ} (hm : 1 ≤ m) :
    evalMultiDimCFPair 2 m (fun _ ↦ (3, 1)) iceCrystalBSeq 2 =
      ((18 * m + 12) * 12 ^ (m - 1), 12 ^ m) := by
  rw [evalMultiDimCFPair_succ_eq_of_pos 2 hm]
  have htail :
      evalBranchedCFPair (fun _ ↦ ((3, 1) : ℕ × ℕ)) (fun k ↦ iceCrystalBSeq (k + 1)) 1 =
        (12, 3) := by rfl
  have hb1 : iceCrystalBSeq 1 = 2 := by rfl
  rw [htail, hb1]
  ext
  · dsimp only
    ring
  · rfl

/-- Three-fold unreduced sum `4 + 6/12 + 6/12 + 6/12 = (9504, 1728)`, whereas head `3` gives
`(7776, 1728)`. -/
theorem iterUnreducedAdd_four_six_twelve :
    iterUnreducedAdd (4, 1) (6, 12) 3 = (9504, 1728) ∧
      iterUnreducedAdd (3, 1) (6, 12) 3 = (7776, 1728) := by
  exact ⟨by rfl, by rfl⟩

/-- Unreduced convergent sequence of the period-`1` two-dimensional continued fraction with
parameters `(a₀, b)` and head `m' = 2 * (a₀ - 1) + 1`. -/
def periodic2DCFPair (a₀ b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2 * (a₀ - 1) + 1, 1)
  | d + 1 =>
    let prev := periodic2DCFPair a₀ b d
    iterUnreducedAdd (2 * (a₀ - 1) + 1, 1) (b * prev.2, prev.1) 2

@[simp]
theorem periodic2DCFPair_zero (a₀ b : ℕ) :
    periodic2DCFPair a₀ b 0 = (2 * (a₀ - 1) + 1, 1) := by rfl

@[simp]
theorem periodic2DCFPair_succ (a₀ b d : ℕ) :
    periodic2DCFPair a₀ b (d + 1) =
      let prev := periodic2DCFPair a₀ b d
      iterUnreducedAdd (2 * (a₀ - 1) + 1, 1) (b * prev.2, prev.1) 2 := by rfl

/-- At `a₀ = 2` and `b = 2`, the depth-`3` convergent of the periodic two-dimensional continued
fraction evaluates to `(143118495, 35605089)`. -/
theorem periodic2DCFPair_two_two_three :
    periodic2DCFPair 2 2 3 = (143118495, 35605089) := by rfl

end BranchedContinuedFractions

/-! ### Pointed Wedge, Bond Prepending, and `m`-Fold Radial Multigraphs -/

section PointedWedgeAndRadial

/-- Any multigraph isomorphism preserves single-vertex-deleted Hosoya indices. -/
theorem iso_deleteVerts_hosoyaIndex_eq {α β α' β' : Type*} {G : Graph α β}
    {H : Graph α' β'} [Finite E(G)] (φ : G.Iso H) (v : V(G)) :
    (G.deleteVerts {v.1}).hosoyaIndex = (H.deleteVerts {(φ.vertexEquiv v).1}).hosoyaIndex := by
  have hfinH : Finite E(H) := Finite.of_equiv E(G) φ.edgeEquiv
  have hG := Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex G v.1
  have hH := Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex H (φ.vertexEquiv v).1
  have hZ := φ.hosoyaIndex_eq
  have hS := φ.satHosoyaIndex_eq v
  omega

private def embedGraph {V E W F : Type*} (fV : V ↪ W) (fE : E ↪ F) (G : Graph V E) :
    Graph W F where
  vertexSet := fV '' V(G)
  edgeSet := fE '' E(G)
  IsLink e w₁ w₂ := ∃ e₀ x y, G.IsLink e₀ x y ∧ fE e₀ = e ∧ fV x = w₁ ∧ fV y = w₂
  isLink_symm _ _ := ⟨by
    rintro w₁ w₂ ⟨e₀, x, y, hxy, rfl, rfl, rfl⟩
    exact ⟨e₀, y, x, hxy.symm, rfl, rfl, rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ ⟨e₀, x, y, hxy, rfl, rfl, rfl⟩ ⟨e₁, x', y', hxy', he, rfl, rfl⟩
    cases fE.injective he
    exact (hxy.left_eq_or_eq hxy').imp (congrArg fV) (congrArg fV)
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun ⟨e₀, he₀, he⟩ ↦ ?_, fun ⟨_, _, e₀, _, _, hxy, he⟩ ↦ ⟨e₀, hxy.edge_mem, he.1⟩⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he₀
    exact ⟨fV x, fV y, e₀, x, y, hxy, he, rfl, rfl⟩
  left_mem_of_isLink := by
    rintro _ _ _ ⟨e₀, x, y, hxy, rfl, rfl, rfl⟩
    exact ⟨x, hxy.left_mem, rfl⟩

private noncomputable def embedGraphIso {V E W F : Type*} (fV : V ↪ W) (fE : E ↪ F)
    (G : Graph V E) : G.Iso (embedGraph fV fE G) where
  vertexEquiv := Equiv.ofBijective (fun x : V(G) ↦ ⟨fV x.1, x.1, x.2, rfl⟩)
    ⟨fun _ _ h ↦ Subtype.ext (fV.injective (congrArg Subtype.val h)),
      fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  edgeEquiv := Equiv.ofBijective (fun e : E(G) ↦ ⟨fE e.1, e.1, e.2, rfl⟩)
    ⟨fun _ _ h ↦ Subtype.ext (fE.injective (congrArg Subtype.val h)),
      fun ⟨_, e, he, rfl⟩ ↦ ⟨⟨e, he⟩, rfl⟩⟩
  map_isLink_iff e x y := by
    simp only [embedGraph]
    refine ⟨fun ⟨e₀, x₀, y₀, hlink, he, hx, hy⟩ ↦ ?_, fun h ↦ ⟨e.1, x.1, y.1, h, rfl, rfl, rfl⟩⟩
    cases fE.injective he
    cases fV.injective hx
    cases fV.injective hy
    exact hlink

private lemma embedGraph_loopless {V E W F : Type*} (fV : V ↪ W) (fE : E ↪ F)
    (G : Graph V E) [G.Loopless] : (embedGraph fV fE G).Loopless where
  not_isLoopAt e w hloop := by
    rcases hloop with ⟨e₀, x, y, hxy, rfl, rfl, hvy⟩
    cases fV.injective hvy
    exact G.not_isLoopAt e₀ x hxy

/-- Ambient vertex type of the pointed wedge of `(G₁, r₁)` and `(G₂, r₂)`, identifying `r₂` with
`.inl r₁`. -/
abbrev PointedWedgeVert (V₁ V₂ : Type*) (r₂ : V₂) : Type _ :=
  V₁ ⊕ {v : V₂ // v ≠ r₂}

/-- Right-hand vertex embedding `V₂ ↪ PointedWedgeVert V₁ V₂ r₂` sending `r₂` to `.inl r₁` and
each `v ≠ r₂` to `.inr ⟨v, hv⟩`. -/
noncomputable def pointedWedgeRightEmb {V₁ V₂ : Type*} (r₁ : V₁) (r₂ : V₂) :
    V₂ ↪ PointedWedgeVert V₁ V₂ r₂ where
  toFun v := @dite _ (v = r₂) (Classical.dec _) (fun _ ↦ .inl r₁) (fun hv ↦ .inr ⟨v, hv⟩)
  inj' u v huv := by
    by_cases hu : u = r₂ <;> by_cases hv : v = r₂ <;> simp_all

@[simp]
theorem pointedWedgeRightEmb_self {V₁ V₂ : Type*} (r₁ : V₁) (r₂ : V₂) :
    pointedWedgeRightEmb r₁ r₂ r₂ = .inl r₁ := by
  change @dite (PointedWedgeVert V₁ V₂ r₂) (r₂ = r₂) (Classical.dec _)
    (fun _ ↦ .inl r₁) (fun hv ↦ .inr ⟨r₂, hv⟩) = .inl r₁
  simp

@[simp]
theorem pointedWedgeRightEmb_of_ne {V₁ V₂ : Type*} (r₁ : V₁) {r₂ v : V₂} (hv : v ≠ r₂) :
    pointedWedgeRightEmb r₁ r₂ v = .inr ⟨v, hv⟩ := by
  change @dite (PointedWedgeVert V₁ V₂ r₂) (v = r₂) (Classical.dec _)
    (fun _ ↦ .inl r₁) (fun hv' ↦ .inr ⟨v, hv'⟩) = .inr ⟨v, hv⟩
  simp [hv]

private lemma pointedWedge_compatible {V₁ E₁ V₂ E₂ : Type*} (G₁ : Graph V₁ E₁) (r₁ : V₁)
    (G₂ : Graph V₂ E₂) (r₂ : V₂) :
    (embedGraph Function.Embedding.inl Function.Embedding.inl G₁ :
      Graph (PointedWedgeVert V₁ V₂ r₂) (E₁ ⊕ E₂)).Compatible
      (embedGraph (pointedWedgeRightEmb r₁ r₂) Function.Embedding.inr G₂) := by
  refine Graph.Compatible.of_disjoint_edgeSet ?_
  rw [Set.disjoint_left]
  rintro _ ⟨e₁, _, rfl⟩ ⟨e₂, _, h⟩
  simp at h

/-- The **pointed wedge** of two multigraphs `G₁` and `G₂` amalgamated by identifying `r₂ : V₂`
with `r₁ : V₁` at the distinguished vertex `.inl r₁`. -/
noncomputable def pointedWedge {V₁ E₁ V₂ E₂ : Type*} (G₁ : Graph V₁ E₁) (r₁ : V₁)
    (G₂ : Graph V₂ E₂) (r₂ : V₂) :
    Graph (PointedWedgeVert V₁ V₂ r₂) (E₁ ⊕ E₂) :=
  (pointedWedge_compatible G₁ r₁ G₂ r₂).union

/-- Every vertex `v₁ ∈ V(G₁)` embeds into `V(pointedWedge G₁ r₁ G₂ r₂)` as `.inl v₁`. -/
theorem mem_vertexSet_pointedWedge_inl_of_mem {V₁ E₁ V₂ E₂ : Type*} {G₁ : Graph V₁ E₁}
    (r₁ : V₁) {v₁ : V₁} (hv₁ : v₁ ∈ V(G₁)) (G₂ : Graph V₂ E₂) (r₂ : V₂) :
    (.inl v₁ : PointedWedgeVert V₁ V₂ r₂) ∈ V(pointedWedge G₁ r₁ G₂ r₂) := by
  rw [pointedWedge, Graph.Compatible.vertexSet_union]
  exact Or.inl ⟨v₁, hv₁, rfl⟩

/-- The distinguished amalgamation vertex `.inl r₁` lies in `V(pointedWedge G₁ r₁ G₂ r₂)` whenever
`r₁ ∈ V(G₁)`. -/
theorem mem_vertexSet_pointedWedge_left {V₁ E₁ V₂ E₂ : Type*} {G₁ : Graph V₁ E₁} {r₁ : V₁}
    (hr₁ : r₁ ∈ V(G₁)) (G₂ : Graph V₂ E₂) (r₂ : V₂) :
    (.inl r₁ : PointedWedgeVert V₁ V₂ r₂) ∈ V(pointedWedge G₁ r₁ G₂ r₂) :=
  mem_vertexSet_pointedWedge_inl_of_mem r₁ hr₁ G₂ r₂

@[simp]
theorem inr_mem_vertexSet_pointedWedge_iff {V₁ E₁ V₂ E₂ : Type*} (G₁ : Graph V₁ E₁) (r₁ : V₁)
    (G₂ : Graph V₂ E₂) (r₂ : V₂) (v : {x : V₂ // x ≠ r₂}) :
    (.inr v : PointedWedgeVert V₁ V₂ r₂) ∈ V(pointedWedge G₁ r₁ G₂ r₂) ↔ v.1 ∈ V(G₂) := by
  rw [pointedWedge, Graph.Compatible.vertexSet_union]
  simp only [embedGraph, mem_union, mem_image, Function.Embedding.inl_apply, reduceCtorEq,
    and_false, exists_false, false_or]
  refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun hv ↦ ⟨v.1, hv, by simp [v.2]⟩⟩
  by_cases hyr : y = r₂
  · simp [hyr] at h
  · simp only [pointedWedgeRightEmb_of_ne r₁ hyr, Sum.inr.injEq] at h
    exact congrArg Subtype.val h ▸ hy

@[simp]
theorem mem_edgeSet_pointedWedge_inl {V₁ E₁ V₂ E₂ : Type*} (G₁ : Graph V₁ E₁) (r₁ : V₁)
    (G₂ : Graph V₂ E₂) (r₂ : V₂) (e₁ : E₁) :
    (.inl e₁ : E₁ ⊕ E₂) ∈ E(pointedWedge G₁ r₁ G₂ r₂) ↔ e₁ ∈ E(G₁) := by
  rw [pointedWedge, Graph.Compatible.edgeSet_union]
  simp [embedGraph]

@[simp]
theorem mem_edgeSet_pointedWedge_inr {V₁ E₁ V₂ E₂ : Type*} (G₁ : Graph V₁ E₁) (r₁ : V₁)
    (G₂ : Graph V₂ E₂) (r₂ : V₂) (e₂ : E₂) :
    (.inr e₂ : E₁ ⊕ E₂) ∈ E(pointedWedge G₁ r₁ G₂ r₂) ↔ e₂ ∈ E(G₂) := by
  rw [pointedWedge, Graph.Compatible.edgeSet_union]
  simp [embedGraph]

@[simp]
theorem isLink_pointedWedge_inl {V₁ E₁ V₂ E₂ : Type*} (G₁ : Graph V₁ E₁) (r₁ : V₁)
    (G₂ : Graph V₂ E₂) (r₂ : V₂) (e₁ : E₁) (w₁ w₂ : PointedWedgeVert V₁ V₂ r₂) :
    (pointedWedge G₁ r₁ G₂ r₂).IsLink (.inl e₁) w₁ w₂ ↔
      ∃ x y, G₁.IsLink e₁ x y ∧ .inl x = w₁ ∧ .inl y = w₂ := by
  rw [pointedWedge, Graph.Compatible.union_isLink]
  simp only [embedGraph, Function.Embedding.inl_apply, Function.Embedding.inr_apply, Sum.inl.injEq,
    reduceCtorEq, false_and, and_false, exists_false, or_false]
  exact ⟨fun ⟨_, x, y, hxy, rfl, hx, hy⟩ ↦ ⟨x, y, hxy, hx, hy⟩,
    fun ⟨x, y, hxy, hx, hy⟩ ↦ ⟨e₁, x, y, hxy, rfl, hx, hy⟩⟩

@[simp]
theorem isLink_pointedWedge_inr {V₁ E₁ V₂ E₂ : Type*} (G₁ : Graph V₁ E₁) (r₁ : V₁)
    (G₂ : Graph V₂ E₂) (r₂ : V₂) (e₂ : E₂) (w₁ w₂ : PointedWedgeVert V₁ V₂ r₂) :
    (pointedWedge G₁ r₁ G₂ r₂).IsLink (.inr e₂) w₁ w₂ ↔
      ∃ x y, G₂.IsLink e₂ x y ∧
        pointedWedgeRightEmb r₁ r₂ x = w₁ ∧ pointedWedgeRightEmb r₁ r₂ y = w₂ := by
  rw [pointedWedge, Graph.Compatible.union_isLink]
  simp only [embedGraph, Function.Embedding.inl_apply, Function.Embedding.inr_apply, reduceCtorEq,
    false_and, and_false, exists_false, false_or, Sum.inr.injEq]
  exact ⟨fun ⟨_, x, y, hxy, rfl, hx, hy⟩ ↦ ⟨x, y, hxy, hx, hy⟩,
    fun ⟨x, y, hxy, hx, hy⟩ ↦ ⟨e₂, x, y, hxy, rfl, hx, hy⟩⟩

instance instFiniteEdgeSetPointedWedge {V₁ E₁ V₂ E₂ : Type*} (G₁ : Graph V₁ E₁) (r₁ : V₁)
    (G₂ : Graph V₂ E₂) (r₂ : V₂) [Finite E(G₁)] [Finite E(G₂)] :
    Finite E(pointedWedge G₁ r₁ G₂ r₂) := by
  rw [pointedWedge, Graph.Compatible.edgeSet_union]
  exact (((Set.finite_coe_iff.mp ‹Finite E(G₁)›).image _).union
    ((Set.finite_coe_iff.mp ‹Finite E(G₂)›).image _)).to_subtype

instance instLooplessPointedWedge {V₁ E₁ V₂ E₂ : Type*} (G₁ : Graph V₁ E₁) (r₁ : V₁)
    (G₂ : Graph V₂ E₂) (r₂ : V₂) [G₁.Loopless] [G₂.Loopless] :
    (pointedWedge G₁ r₁ G₂ r₂).Loopless where
  not_isLoopAt e w hloop := by
    rw [pointedWedge, Graph.Compatible.union_isLoopAt_iff] at hloop
    have hL₁ := embedGraph_loopless
      (Function.Embedding.inl : V₁ ↪ PointedWedgeVert V₁ V₂ r₂)
      (Function.Embedding.inl : E₁ ↪ E₁ ⊕ E₂) G₁
    have hL₂ := embedGraph_loopless (pointedWedgeRightEmb r₁ r₂)
      (Function.Embedding.inr : E₂ ↪ E₁ ⊕ E₂) G₂
    exact hloop.elim (hL₁.not_isLoopAt e w) (hL₂.not_isLoopAt e w)

private lemma pointedWedge_inter_subset {V₁ E₁ V₂ E₂ : Type*} (G₁ : Graph V₁ E₁) (r₁ : V₁)
    (G₂ : Graph V₂ E₂) (r₂ : V₂) :
    V(embedGraph (Function.Embedding.inl : V₁ ↪ PointedWedgeVert V₁ V₂ r₂)
        (Function.Embedding.inl : E₁ ↪ E₁ ⊕ E₂) G₁) ∩
      V(embedGraph (pointedWedgeRightEmb r₁ r₂)
        (Function.Embedding.inr : E₂ ↪ E₁ ⊕ E₂) G₂) ⊆ {.inl r₁} := by
  rintro w ⟨⟨v₁, _, rfl⟩, ⟨v₂, _, hv₂⟩⟩
  by_cases h : v₂ = r₂ <;> simp [h] at hv₂
  simp [hv₂]

/-- Deleting a left-hand vertex `v₁ ≠ r₁` from `pointedWedge G₁ r₁ G₂ r₂` commutes with forming
the pointed wedge. -/
theorem deleteVerts_pointedWedge_left_of_ne {V₁ E₁ V₂ E₂ : Type*} (G₁ : Graph V₁ E₁) (r₁ : V₁)
    (G₂ : Graph V₂ E₂) (r₂ : V₂) {v₁ : V₁} (hne : v₁ ≠ r₁) :
    (pointedWedge G₁ r₁ G₂ r₂).deleteVerts {.inl v₁} =
      pointedWedge (G₁.deleteVerts {v₁}) r₁ G₂ r₂ := by
  have hv₂_ne : ∀ y : V₂, pointedWedgeRightEmb r₁ r₂ y ≠ .inl v₁ := by
    intro y; by_cases hy : y = r₂ <;> simp [hy, hne.symm]
  apply Graph.ext
  · ext w
    simp only [pointedWedge, Graph.vertexSet_deleteVerts, Graph.Compatible.vertexSet_union,
      embedGraph, mem_sdiff, mem_union, mem_image, mem_singleton_iff,
      Function.Embedding.inl_apply]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩, hwne⟩
      · exact Or.inl ⟨x, ⟨hx, fun hxv ↦ hwne (congrArg Sum.inl hxv)⟩, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
    · rintro (⟨x, ⟨hx, hxv⟩, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨Or.inl ⟨x, hx, rfl⟩, fun h ↦ hxv (Sum.inl.inj h)⟩
      · exact ⟨Or.inr ⟨y, hy, rfl⟩, hv₂_ne y⟩
  · intro e w₁ w₂
    simp only [pointedWedge, Graph.deleteVerts_isLink, Graph.Compatible.union_isLink,
      embedGraph, mem_singleton_iff, Function.Embedding.inl_apply, Function.Embedding.inr_apply]
    constructor
    · rintro ⟨⟨e₀, x, y, hxy, rfl, rfl, rfl⟩ | ⟨e₀, x, y, hxy, rfl, rfl, rfl⟩, hxne, hyne⟩
      · exact Or.inl ⟨e₀, x, y, ⟨hxy, fun h ↦ hxne (congrArg Sum.inl h),
          fun h ↦ hyne (congrArg Sum.inl h)⟩, rfl, rfl, rfl⟩
      · exact Or.inr ⟨e₀, x, y, hxy, rfl, rfl, rfl⟩
    · rintro (⟨e₀, x, y, ⟨hxy, hxne, hyne⟩, rfl, rfl, rfl⟩ |
        ⟨e₀, x, y, hxy, rfl, rfl, rfl⟩)
      · exact ⟨Or.inl ⟨e₀, x, y, hxy, rfl, rfl, rfl⟩,
          fun h ↦ hxne (Sum.inl.inj h), fun h ↦ hyne (Sum.inl.inj h)⟩
      · exact ⟨Or.inr ⟨e₀, x, y, hxy, rfl, rfl, rfl⟩, hv₂_ne x, hv₂_ne y⟩

/-- Deleting the amalgamation vertex `.inl r₁` from `pointedWedge G₁ r₁ G₂ r₂` multiplies the
root-deleted Hosoya indices of `G₁` and `G₂`. -/
theorem hosoyaIndex_deleteVerts_pointedWedge {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : Graph V₁ E₁) {r₁ : V₁} (hr₁ : r₁ ∈ V(G₁))
    (G₂ : Graph V₂ E₂) {r₂ : V₂} (hr₂ : r₂ ∈ V(G₂))
    [Finite E(G₁)] [Finite E(G₂)] :
    ((pointedWedge G₁ r₁ G₂ r₂).deleteVerts {.inl r₁}).hosoyaIndex =
      (G₁.deleteVerts {r₁}).hosoyaIndex * (G₂.deleteVerts {r₂}).hosoyaIndex := by
  let φ₁ := embedGraphIso (Function.Embedding.inl : V₁ ↪ PointedWedgeVert V₁ V₂ r₂)
    (Function.Embedding.inl : E₁ ↪ E₁ ⊕ E₂) G₁
  let φ₂ := embedGraphIso (pointedWedgeRightEmb r₁ r₂)
    (Function.Embedding.inr : E₂ ↪ E₁ ⊕ E₂) G₂
  have hdel₁ : (G₁.deleteVerts {r₁}).hosoyaIndex =
      ((embedGraph (Function.Embedding.inl : V₁ ↪ PointedWedgeVert V₁ V₂ r₂)
        (Function.Embedding.inl : E₁ ↪ E₁ ⊕ E₂) G₁).deleteVerts {.inl r₁}).hosoyaIndex :=
    iso_deleteVerts_hosoyaIndex_eq φ₁ ⟨r₁, hr₁⟩
  have hdel₂ := iso_deleteVerts_hosoyaIndex_eq φ₂ ⟨r₂, hr₂⟩
  have hr₂_img : (φ₂.vertexEquiv ⟨r₂, hr₂⟩).1 = .inl r₁ :=
    pointedWedgeRightEmb_self r₁ r₂
  rw [hr₂_img] at hdel₂
  rw [pointedWedge, (pointedWedge_compatible G₁ r₁ G₂ r₂
    ).deleteVerts_singleton_union_of_inter_subset_singleton (.inl r₁)
      (pointedWedge_inter_subset G₁ r₁ G₂ r₂), ← hdel₁, ← hdel₂]

/-- Vertex-saturated Hosoya count at `.inl r₁` in `pointedWedge G₁ r₁ G₂ r₂`. -/
theorem satHosoyaIndex_pointedWedge {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : Graph V₁ E₁) {r₁ : V₁} (hr₁ : r₁ ∈ V(G₁))
    (G₂ : Graph V₂ E₂) {r₂ : V₂} (hr₂ : r₂ ∈ V(G₂))
    [Finite E(G₁)] [Finite E(G₂)] :
    (pointedWedge G₁ r₁ G₂ r₂).satHosoyaIndex (.inl r₁) =
      G₁.satHosoyaIndex r₁ * (G₂.deleteVerts {r₂}).hosoyaIndex +
        (G₁.deleteVerts {r₁}).hosoyaIndex * G₂.satHosoyaIndex r₂ := by
  let G₁' := embedGraph (Function.Embedding.inl : V₁ ↪ PointedWedgeVert V₁ V₂ r₂)
    (Function.Embedding.inl : E₁ ↪ E₁ ⊕ E₂) G₁
  let G₂' := embedGraph (pointedWedgeRightEmb r₁ r₂)
    (Function.Embedding.inr : E₂ ↪ E₁ ⊕ E₂) G₂
  let φ₁ := embedGraphIso (Function.Embedding.inl : V₁ ↪ PointedWedgeVert V₁ V₂ r₂)
    (Function.Embedding.inl : E₁ ↪ E₁ ⊕ E₂) G₁
  let φ₂ := embedGraphIso (pointedWedgeRightEmb r₁ r₂)
    (Function.Embedding.inr : E₂ ↪ E₁ ⊕ E₂) G₂
  have hfin₁ : Finite E(G₁') := Finite.of_equiv E(G₁) φ₁.edgeEquiv
  have hfin₂ : Finite E(G₂') := Finite.of_equiv E(G₂) φ₂.edgeEquiv
  have hE : Disjoint E(G₁') E(G₂') := by
    rw [Set.disjoint_left]
    rintro _ ⟨e₁, _, rfl⟩ ⟨e₂, _, h⟩
    simp at h
  have hdel₁ : (G₁.deleteVerts {r₁}).hosoyaIndex = (G₁'.deleteVerts {.inl r₁}).hosoyaIndex :=
    iso_deleteVerts_hosoyaIndex_eq φ₁ ⟨r₁, hr₁⟩
  have hdel₂ := iso_deleteVerts_hosoyaIndex_eq φ₂ ⟨r₂, hr₂⟩
  have hsat₁ : G₁.satHosoyaIndex r₁ = G₁'.satHosoyaIndex (.inl r₁) :=
    φ₁.satHosoyaIndex_eq ⟨r₁, hr₁⟩
  have hsat₂ := φ₂.satHosoyaIndex_eq ⟨r₂, hr₂⟩
  have hr₂_img : (φ₂.vertexEquiv ⟨r₂, hr₂⟩).1 = .inl r₁ :=
    pointedWedgeRightEmb_self r₁ r₂
  rw [hr₂_img] at hdel₂ hsat₂
  change (pointedWedge_compatible G₁ r₁ G₂ r₂).union.satHosoyaIndex (.inl r₁) = _
  rw [(pointedWedge_compatible G₁ r₁ G₂ r₂).satHosoyaIndex_union_of_inter_subset_singleton
    (.inl r₁) (pointedWedge_inter_subset G₁ r₁ G₂ r₂) hE, ← hsat₁, ← hdel₂, ← hdel₁, ← hsat₂]

/-- Hosoya index of the pointed wedge `pointedWedge G₁ r₁ G₂ r₂`. -/
theorem hosoyaIndex_pointedWedge {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : Graph V₁ E₁) {r₁ : V₁} (hr₁ : r₁ ∈ V(G₁))
    (G₂ : Graph V₂ E₂) {r₂ : V₂} (hr₂ : r₂ ∈ V(G₂))
    [Finite E(G₁)] [Finite E(G₂)] :
    (pointedWedge G₁ r₁ G₂ r₂).hosoyaIndex =
      G₁.hosoyaIndex * (G₂.deleteVerts {r₂}).hosoyaIndex +
        (G₁.deleteVerts {r₁}).hosoyaIndex * G₂.satHosoyaIndex r₂ := by
  rw [Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex (pointedWedge G₁ r₁ G₂ r₂) (.inl r₁),
    hosoyaIndex_deleteVerts_pointedWedge G₁ hr₁ G₂ hr₂,
    satHosoyaIndex_pointedWedge G₁ hr₁ G₂ hr₂,
    Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex G₁ r₁]
  ring

/-- Prepend a new head root vertex `.inl false` connected by `mult` parallel bond edges to the
distinguished vertex `r` of `G`. -/
noncomputable def prependBondBundle {V E : Type*} (mult : ℕ) (G : Graph V E) (r : V) :
    Graph (PointedWedgeVert Bool V r) (Fin mult ⊕ E) :=
  pointedWedge (Graph.banana false true (Set.univ : Set (Fin mult))) true G r

/-- Unfolding characterization of `prependBondBundle`. -/
theorem prependBondBundle_def {V E : Type*} (mult : ℕ) (G : Graph V E) (r : V) :
    prependBondBundle mult G r =
      pointedWedge (Graph.banana false true (Set.univ : Set (Fin mult))) true G r := by rfl

/-- The new head vertex `.inl false` belongs to `V(prependBondBundle mult G r)`. -/
theorem mem_vertexSet_prependBondBundle {V E : Type*} (mult : ℕ) (G : Graph V E) (r : V) :
    (.inl false : PointedWedgeVert Bool V r) ∈ V(prependBondBundle mult G r) := by
  rw [prependBondBundle_def]
  exact mem_vertexSet_pointedWedge_inl_of_mem true (by simp [Graph.banana]) G r

instance instFiniteEdgeSetPrependBondBundle {V E : Type*} (mult : ℕ) (G : Graph V E) (r : V)
    [Finite E(G)] : Finite E(prependBondBundle mult G r) := by
  have hB : Finite E(Graph.banana false true (Set.univ : Set (Fin mult))) := by
    rw [Graph.edgeSet_banana]; infer_instance
  exact instFiniteEdgeSetPointedWedge _ true G r

instance instLooplessPrependBondBundle {V E : Type*} (mult : ℕ) (G : Graph V E) (r : V)
    [G.Loopless] : (prependBondBundle mult G r).Loopless := by
  have hB : (Graph.banana false true (Set.univ : Set (Fin mult))).Loopless :=
    ⟨fun _ _ h ↦ Bool.false_ne_true (Graph.banana_isLoopAt.mp h).2.2⟩
  exact instLooplessPointedWedge _ true G r

/-- Hosoya index of `prependBondBundle mult G r`: `Z(G) + mult * Z(G - {r})`. -/
theorem hosoyaIndex_prependBondBundle {V E : Type*} (mult : ℕ) (G : Graph V E) {r : V}
    (hr : r ∈ V(G)) [Finite E(G)] :
    (prependBondBundle mult G r).hosoyaIndex =
      G.hosoyaIndex + mult * (G.deleteVerts {r}).hosoyaIndex := by
  let B := Graph.banana false true (Set.univ : Set (Fin mult))
  have hfinB : Finite E(B) := by rw [Graph.edgeSet_banana]; infer_instance
  have htrue : true ∈ V(B) := by simp [B, Graph.banana]
  have hncard : (Set.univ : Set (Fin mult)).ncard = mult := by simp
  have hZB : B.hosoyaIndex = 1 + mult := by
    rw [Graph.hosoyaIndex_banana Bool.false_ne_true, hncard]
  have hSB : B.satHosoyaIndex true = mult := by
    rw [Graph.satHosoyaIndex_banana_right Bool.false_ne_true, hncard]
  have hdelB : (B.deleteVerts {true}).hosoyaIndex = 1 := by
    have hsplit := Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex B true
    omega
  rw [prependBondBundle_def, hosoyaIndex_pointedWedge B htrue G hr, hZB, hdelB,
    Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex G r]
  ring

/-- Deleting the new head root `.inl false` from `prependBondBundle mult G r` recovers `Z(G)`. -/
theorem hosoyaIndex_deleteVerts_prependBondBundle {V E : Type*} (mult : ℕ) (G : Graph V E)
    {r : V} (hr : r ∈ V(G)) [Finite E(G)] :
    ((prependBondBundle mult G r).deleteVerts {.inl false}).hosoyaIndex = G.hosoyaIndex := by
  let B := Graph.banana false true (Set.univ : Set (Fin mult))
  have hBdel : B.deleteVerts {false} = Graph.noEdge {true} (Fin mult) := by
    apply Graph.ext
    · ext x; cases x <;> simp [B]
    · intro e x y
      simp only [B, Graph.deleteVerts_isLink, Graph.banana_isLink, Graph.noEdge_isLink,
        mem_singleton_iff, iff_false, not_and]
      rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ h₁ h₂ <;> simp at h₁ h₂
  rw [prependBondBundle_def, deleteVerts_pointedWedge_left_of_ne B true G r Bool.false_ne_true,
    hBdel, hosoyaIndex_pointedWedge (Graph.noEdge {true} (Fin mult)) (by simp) G hr]
  have hno : ((Graph.noEdge ({true} : Set Bool) (Fin mult)).deleteVerts {true}).hosoyaIndex = 1 :=
    by
      have heq : (Graph.noEdge ({true} : Set Bool) (Fin mult)).deleteVerts {true} =
          Graph.noEdge (({true} : Set Bool) \ {true}) (Fin mult) := by
        apply Graph.ext <;> simp
      rw [heq, Graph.hosoyaIndex_noEdge]
  rw [Graph.hosoyaIndex_noEdge, hno, one_mul, one_mul,
    ← Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex G r]

/-- Vertex-saturated Hosoya count at `.inl false` in `prependBondBundle mult G r`. -/
theorem satHosoyaIndex_prependBondBundle {V E : Type*} (mult : ℕ) (G : Graph V E) {r : V}
    (hr : r ∈ V(G)) [Finite E(G)] :
    (prependBondBundle mult G r).satHosoyaIndex (.inl false) =
      mult * (G.deleteVerts {r}).hosoyaIndex := by
  have hsplit :=
    Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex (prependBondBundle mult G r) (.inl false)
  rw [hosoyaIndex_prependBondBundle mult G hr,
    hosoyaIndex_deleteVerts_prependBondBundle mult G hr] at hsplit
  omega

/-- Ambient vertex type of the `m`-fold radial graph of `(G, r)`, with central vertex `.inl ()`
and `m` copies of `V \ {r}`. -/
abbrev RadialVert (m : ℕ) (V : Type*) (r : V) : Type _ :=
  Unit ⊕ (Fin m × {v : V // v ≠ r})

private noncomputable def radialArmV {m : ℕ} {V : Type*} (r : V) (j : Fin m) :
    V ↪ RadialVert m V r where
  toFun v := @dite _ (v = r) (Classical.dec _) (fun _ ↦ .inl ()) (fun hv ↦ .inr (j, ⟨v, hv⟩))
  inj' u v huv := by
    by_cases hu : u = r <;> by_cases hv : v = r <;> simp_all

@[simp]
private lemma radialArmV_self {m : ℕ} {V : Type*} (r : V) (j : Fin m) :
    radialArmV r j r = .inl () := by
  change @dite (RadialVert m V r) (r = r) (Classical.dec _)
    (fun _ ↦ .inl ()) (fun hv ↦ .inr (j, ⟨r, hv⟩)) = .inl ()
  simp

@[simp]
private lemma radialArmV_of_ne {m : ℕ} {V : Type*} {r v : V} (j : Fin m) (hv : v ≠ r) :
    radialArmV r j v = .inr (j, ⟨v, hv⟩) := by
  change @dite (RadialVert m V r) (v = r) (Classical.dec _)
    (fun _ ↦ .inl ()) (fun hv' ↦ .inr (j, ⟨v, hv'⟩)) = .inr (j, ⟨v, hv⟩)
  simp [hv]

/-- The **`m`-fold radial graph** formed by amalgamating `m` copies of `(G, r)` at the single
central vertex `.inl ()` (corresponding to the white-circle vertex in radial crystal diagrams). -/
noncomputable def mFoldRadialGraph {V E : Type*} (m : ℕ) (G : Graph V E) (r : V) :
    Graph (RadialVert m V r) (Fin m × E) where
  vertexSet := {.inl ()} ∪ ⋃ j : Fin m, radialArmV r j '' V(G)
  edgeSet := {p : Fin m × E | p.2 ∈ E(G)}
  IsLink p w₁ w₂ := ∃ x y, G.IsLink p.2 x y ∧ radialArmV r p.1 x = w₁ ∧ radialArmV r p.1 y = w₂
  isLink_symm _ _ := ⟨by
    rintro w₁ w₂ ⟨x, y, hxy, rfl, rfl⟩
    exact ⟨y, x, hxy.symm, rfl, rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro p _ _ _ _ ⟨x, y, hxy, rfl, rfl⟩ ⟨x', y', hxy', rfl, rfl⟩
    exact (hxy.left_eq_or_eq hxy').imp (congrArg _) (congrArg _)
  edge_mem_iff_exists_isLink p := by
    refine ⟨fun hp ↦ ?_, fun ⟨_, _, _, _, hxy, _⟩ ↦ hxy.edge_mem⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet hp
    exact ⟨_, _, x, y, hxy, rfl, rfl⟩
  left_mem_of_isLink := by
    rintro p _ _ ⟨x, y, hxy, rfl, rfl⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨p.1, x, hxy.left_mem, rfl⟩)

@[simp]
private lemma isLink_mFoldRadialGraph {V E : Type*} (m : ℕ) (G : Graph V E) (r : V)
    (p : Fin m × E) (w₁ w₂ : RadialVert m V r) :
    (mFoldRadialGraph m G r).IsLink p w₁ w₂ ↔
      ∃ x y, G.IsLink p.2 x y ∧ radialArmV r p.1 x = w₁ ∧ radialArmV r p.1 y = w₂ := Iff.rfl

/-- The central white-circle vertex `.inl ()` always belongs to `V(mFoldRadialGraph m G r)`. -/
@[simp]
theorem center_mem_mFoldRadialGraph {V E : Type*} (m : ℕ) (G : Graph V E) (r : V) :
    (.inl () : RadialVert m V r) ∈ V(mFoldRadialGraph m G r) := by
  exact Or.inl rfl

private lemma inr_mem_mFoldRadialGraph_iff {V E : Type*} (m : ℕ) (G : Graph V E) (r : V)
    (j : Fin m) (v : {x : V // x ≠ r}) :
    (.inr (j, v) : RadialVert m V r) ∈ V(mFoldRadialGraph m G r) ↔ v.1 ∈ V(G) := by
  simp only [mFoldRadialGraph, mem_union, mem_singleton_iff, reduceCtorEq, false_or, mem_iUnion,
    mem_image]
  refine ⟨fun ⟨i, x, hx, h⟩ ↦ ?_, fun hv ↦ ⟨j, v.1, hv, by simp [v.2]⟩⟩
  by_cases hxr : x = r
  · simp [hxr] at h
  · simp only [radialArmV_of_ne i hxr, Sum.inr.injEq, Prod.mk.injEq] at h
    exact congrArg Subtype.val h.2 ▸ hx

instance instFiniteEdgeSetMFoldRadialGraph {V E : Type*} (m : ℕ) (G : Graph V E) (r : V)
    [Finite E(G)] : Finite E(mFoldRadialGraph m G r) := by
  let f : E(mFoldRadialGraph m G r) → Fin m × E(G) := fun p ↦ (p.1.1, ⟨p.1.2, p.2⟩)
  refine Finite.of_injective f ?_
  rintro ⟨⟨j₁, e₁⟩, hp₁⟩ ⟨⟨j₂, e₂⟩, hp₂⟩ h
  exact Subtype.ext (Prod.ext (Prod.mk.inj h).1 (congrArg Subtype.val (Prod.mk.inj h).2))

instance instLooplessMFoldRadialGraph {V E : Type*} (m : ℕ) (G : Graph V E) (r : V)
    [G.Loopless] : (mFoldRadialGraph m G r).Loopless where
  not_isLoopAt p w hloop := by
    rcases hloop with ⟨x, y, hxy, rfl, hvy⟩
    cases (radialArmV r p.1).injective hvy
    exact G.not_isLoopAt p.2 x hxy

private noncomputable def mFoldRadialSuccIso {V E : Type*} (m : ℕ) (G : Graph V E) {r : V}
    (_hr : r ∈ V(G)) :
    (mFoldRadialGraph (m + 1) G r).Iso
      (pointedWedge (mFoldRadialGraph m G r) (.inl ()) G r) := by
  classical
  let ambV : RadialVert (m + 1) V r ≃ PointedWedgeVert (RadialVert m V r) V r :=
    { toFun := fun
        | .inl () => .inl (.inl ())
        | .inr (j, v) =>
          if hj : j.val < m then .inl (.inr (⟨j.val, hj⟩, v)) else .inr v
      invFun := fun
        | .inl (.inl ()) => .inl ()
        | .inl (.inr (j, v)) => .inr (j.castSucc, v)
        | .inr v => .inr (Fin.last m, v)
      left_inv := by
        rintro (⟨⟩ | ⟨j, v⟩)
        · rfl
        · by_cases hj : j.val < m
          · simp [hj]
          · have hjl : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
            subst hjl; simp
      right_inv := by
        rintro ((⟨⟩ | ⟨j, v⟩) | v)
        · rfl
        · simp [j.isLt]
        · simp }
  let ambE : Fin (m + 1) × E ≃ (Fin m × E) ⊕ E :=
    { toFun := fun p ↦ if hj : p.1.val < m then .inl (⟨p.1.val, hj⟩, p.2) else .inr p.2
      invFun := fun
        | .inl (j, e) => (j.castSucc, e)
        | .inr e => (Fin.last m, e)
      left_inv := fun ⟨j, e⟩ ↦ by
        by_cases hj : j.val < m
        · simp [hj]
        · have hjl : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
          subst hjl; simp
      right_inv := by
        rintro (⟨j, e⟩ | e)
        · simp [j.isLt]
        · simp }
  have hambV_arm : ∀ (j : Fin (m + 1)) (x : V),
      ambV (radialArmV r j x) =
        if hj : j.val < m then .inl (radialArmV r ⟨j.val, hj⟩ x)
        else pointedWedgeRightEmb (.inl ()) r x := by
    intro j x
    by_cases hx : x = r <;> by_cases hj : j.val < m <;> simp [ambV, hx, hj]
  have hv_iff : ∀ w : RadialVert (m + 1) V r,
      w ∈ V(mFoldRadialGraph (m + 1) G r) ↔
        ambV w ∈ V(pointedWedge (mFoldRadialGraph m G r) (.inl ()) G r) := by
    intro w
    rcases w with ⟨⟩ | ⟨j, v⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ center_mem_mFoldRadialGraph (m + 1) G r⟩
      dsimp [ambV]
      exact mem_vertexSet_pointedWedge_left (center_mem_mFoldRadialGraph m G r) G r
    · by_cases hj : j.val < m
      · rw [inr_mem_mFoldRadialGraph_iff]
        simp only [ambV, hj, ↓reduceDIte, Equiv.coe_fn_mk, pointedWedge,
          Graph.Compatible.vertexSet_union, embedGraph, mem_union, mem_image,
          Function.Embedding.inl_apply, Sum.inl.injEq]
        refine ⟨fun hv ↦ Or.inl ⟨_, (inr_mem_mFoldRadialGraph_iff m G r ⟨j.val, hj⟩ v).mpr hv,
          rfl⟩, ?_⟩
        rintro (⟨_, hw, rfl⟩ | ⟨y, _, hy⟩)
        · exact (inr_mem_mFoldRadialGraph_iff m G r ⟨j.val, hj⟩ v).mp hw
        · by_cases hyr : y = r <;> simp [hyr] at hy
      · simp only [inr_mem_mFoldRadialGraph_iff, ambV, hj, ↓reduceDIte, Equiv.coe_fn_mk,
          inr_mem_vertexSet_pointedWedge_iff]
  have he_iff : ∀ p : Fin (m + 1) × E,
      p ∈ E(mFoldRadialGraph (m + 1) G r) ↔
        ambE p ∈ E(pointedWedge (mFoldRadialGraph m G r) (.inl ()) G r) := by
    rintro ⟨j, e⟩
    by_cases hj : j.val < m <;>
      simp [mFoldRadialGraph, ambE, hj]
  refine
    { vertexEquiv :=
        { toFun := fun w ↦ ⟨ambV w.1, (hv_iff w.1).mp w.2⟩
          invFun := fun w ↦ ⟨ambV.symm w.1, (hv_iff (ambV.symm w.1)).mpr (by simp [w.2])⟩
          left_inv := fun w ↦ Subtype.ext (ambV.symm_apply_apply w.1)
          right_inv := fun w ↦ Subtype.ext (ambV.apply_symm_apply w.1) }
      edgeEquiv :=
        { toFun := fun p ↦ ⟨ambE p.1, (he_iff p.1).mp p.2⟩
          invFun := fun p ↦ ⟨ambE.symm p.1, (he_iff (ambE.symm p.1)).mpr (by simp [p.2])⟩
          left_inv := fun p ↦ Subtype.ext (ambE.symm_apply_apply p.1)
          right_inv := fun p ↦ Subtype.ext (ambE.apply_symm_apply p.1) }
      map_isLink_iff := ?_ }
  rintro ⟨⟨j, e⟩, _⟩ ⟨w₁, _⟩ ⟨w₂, _⟩
  change (pointedWedge (mFoldRadialGraph m G r) (.inl ()) G r).IsLink
      (ambE (j, e)) (ambV w₁) (ambV w₂) ↔ (mFoldRadialGraph (m + 1) G r).IsLink (j, e) w₁ w₂
  by_cases hj : j.val < m
  · have he_eq : ambE (j, e) = .inl (⟨j.val, hj⟩, e) := by simp [ambE, hj]
    rw [he_eq, isLink_pointedWedge_inl, isLink_mFoldRadialGraph]
    simp only [isLink_mFoldRadialGraph]
    constructor
    · rintro ⟨_, _, ⟨x, y, hxy, rfl, rfl⟩, hw₁Eq, hw₂Eq⟩
      exact ⟨x, y, hxy, ambV.injective (by simpa [hambV_arm, hj] using hw₁Eq),
        ambV.injective (by simpa [hambV_arm, hj] using hw₂Eq)⟩
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      exact ⟨_, _, ⟨x, y, hxy, rfl, rfl⟩, by simp [hambV_arm, hj], by simp [hambV_arm, hj]⟩
  · have he_eq : ambE (j, e) = .inr e := by simp [ambE, hj]
    rw [he_eq, isLink_pointedWedge_inr, isLink_mFoldRadialGraph]
    constructor
    · rintro ⟨x, y, hxy, hw₁Eq, hw₂Eq⟩
      exact ⟨x, y, hxy, ambV.injective (by simpa [hambV_arm, hj] using hw₁Eq),
        ambV.injective (by simpa [hambV_arm, hj] using hw₂Eq)⟩
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      exact ⟨x, y, hxy, by simp [hambV_arm, hj], by simp [hambV_arm, hj]⟩

/-- Deleting the central vertex `.inl ()` from `mFoldRadialGraph m G r` yields `Z(G - {r}) ^ m`. -/
theorem hosoyaIndex_deleteVerts_center_mFoldRadialGraph {V E : Type*} (m : ℕ)
    (G : Graph V E) {r : V} (hr : r ∈ V(G)) [Finite E(G)] :
    ((mFoldRadialGraph m G r).deleteVerts {.inl ()}).hosoyaIndex =
      (G.deleteVerts {r}).hosoyaIndex ^ m := by
  induction m with
  | zero =>
    have hno : (mFoldRadialGraph 0 G r).deleteVerts {.inl ()} =
        Graph.noEdge (V(mFoldRadialGraph 0 G r) \ {.inl ()}) (Fin 0 × E) := by
      apply Graph.ext
      · simp
      · intro p _ _; exact Fin.elim0 p.1
    rw [hno, Graph.hosoyaIndex_noEdge, pow_zero]
  | succ k ih =>
    let φ := mFoldRadialSuccIso k G hr
    have hdel := iso_deleteVerts_hosoyaIndex_eq φ ⟨.inl (), center_mem_mFoldRadialGraph _ G r⟩
    have hcenter : (φ.vertexEquiv ⟨.inl (), center_mem_mFoldRadialGraph _ G r⟩).1 =
        .inl (.inl ()) := rfl
    rw [hdel, hcenter,
      hosoyaIndex_deleteVerts_pointedWedge (mFoldRadialGraph k G r)
        (center_mem_mFoldRadialGraph k G r) G hr,
      ih, pow_succ]

/-- Vertex-saturated Hosoya count at `.inl ()` in `mFoldRadialGraph m G r`. -/
theorem satHosoyaIndex_center_mFoldRadialGraph {V E : Type*} (m : ℕ)
    (G : Graph V E) {r : V} (hr : r ∈ V(G)) [Finite E(G)] :
    (mFoldRadialGraph m G r).satHosoyaIndex (.inl ()) =
      m * G.satHosoyaIndex r * (G.deleteVerts {r}).hosoyaIndex ^ (m - 1) := by
  induction m with
  | zero =>
    have hno : mFoldRadialGraph 0 G r = Graph.noEdge {.inl ()} (Fin 0 × E) := by
      apply Graph.ext
      · ext w; simp [mFoldRadialGraph]
      · intro p _ _; exact Fin.elim0 p.1
    have hZ := Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex
      (Graph.noEdge ({.inl ()} : Set (RadialVert 0 V r)) (Fin 0 × E)) (.inl ())
    have hno_del : (Graph.noEdge ({.inl ()} : Set (RadialVert 0 V r)) (Fin 0 × E)).deleteVerts
        {.inl ()} = Graph.noEdge (({.inl ()} : Set (RadialVert 0 V r)) \ {.inl ()}) (Fin 0 × E) :=
      by apply Graph.ext <;> simp
    rw [hno_del, Graph.hosoyaIndex_noEdge, Graph.hosoyaIndex_noEdge] at hZ
    rw [hno]
    omega
  | succ k ih =>
    let φ := mFoldRadialSuccIso k G hr
    have hsat := φ.satHosoyaIndex_eq ⟨.inl (), center_mem_mFoldRadialGraph _ G r⟩
    have hcenter : (φ.vertexEquiv ⟨.inl (), center_mem_mFoldRadialGraph _ G r⟩).1 =
        .inl (.inl ()) := rfl
    rw [hsat, hcenter,
      satHosoyaIndex_pointedWedge (mFoldRadialGraph k G r)
        (center_mem_mFoldRadialGraph k G r) G hr,
      hosoyaIndex_deleteVerts_center_mFoldRadialGraph k G hr, ih]
    rcases k with _ | j
    · simp [mul_comm]
    · simp only [Nat.add_sub_cancel_right, pow_succ]
      ring

/-- Hosoya index of `mFoldRadialGraph m G r` for arbitrary `m : ℕ`. -/
theorem hosoyaIndex_mFoldRadialGraph {V E : Type*} (m : ℕ) (G : Graph V E) {r : V}
    (hr : r ∈ V(G)) [Finite E(G)] :
    (mFoldRadialGraph m G r).hosoyaIndex =
      (G.deleteVerts {r}).hosoyaIndex ^ m +
        m * G.satHosoyaIndex r * (G.deleteVerts {r}).hosoyaIndex ^ (m - 1) := by
  rw [Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex (mFoldRadialGraph m G r) (.inl ()),
    hosoyaIndex_deleteVerts_center_mFoldRadialGraph m G hr,
    satHosoyaIndex_center_mFoldRadialGraph m G hr]

/-- Factored Hosoya index of `mFoldRadialGraph m G r` when `1 ≤ m`. -/
theorem hosoyaIndex_mFoldRadialGraph_of_pos {V E : Type*} {m : ℕ} (hm : 1 ≤ m)
    (G : Graph V E) {r : V} (hr : r ∈ V(G)) [Finite E(G)] :
    (mFoldRadialGraph m G r).hosoyaIndex =
      ((G.deleteVerts {r}).hosoyaIndex + m * G.satHosoyaIndex r) *
        (G.deleteVerts {r}).hosoyaIndex ^ (m - 1) := by
  rw [hosoyaIndex_mFoldRadialGraph m G hr]
  rcases m with _ | k
  · omega
  · simp only [Nat.add_sub_cancel_right, pow_succ]
    ring

end PointedWedgeAndRadial

end Papers.arxiv_2105_08277
