module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhang, Victor M. Zavala,
   "Remunerating Space-Time, Load-Shifting Flexibility from Data Centers in Electricity
   Markets", arXiv:2105.11416 (v1), https://arxiv.org/abs/2105.11416. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11416.Lagrangian

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Strong Linear Programming Duality for Space-Time Market Clearing

Unconditional strong LP duality for the space-time electricity market clearing formulation
`\eqref{opt:st}` and its partial Lagrangian dual `\eqref{opt:dual}` from Section 3.1 of Zhang and
Zavala (`arXiv:2105.11416v3`), proved by encoding the primal constraints in
`LinearProgramming.IsUnrestrictedIneqPrimalOptimal` and lifting LP dual multipliers to
`STDualSol`.

## Main declarations

- `Papers.arxiv_2105_11416.exists_isSTDualOptimal_of_isSTPrimalOptimal`:
  existence of a zero-gap dual optimal price/multiplier vector from any primal optimal allocation.
- `Papers.arxiv_2105_11416.exists_isSTPrimalOptimal_of_isSTDualOptimal`:
  existence of a zero-gap primal optimal allocation from any dual optimal price/multiplier vector.
- `Papers.arxiv_2105_11416.exists_isSTPrimalOptimal_and_isSTDualOptimal`:
  joint primal-dual attainment and zero duality gap for any nonnegative space-time market and
  nonnegative virtual-link capacities.

## Source correspondence

- Strong linear programming duality between `\eqref{opt:st}` and `\eqref{opt:dual}` invoked in the
  proof of Theorem `thm:st_comp_eq` and Section 3.2 sensitivity proofs (Sections 3.1–3.2):
  `exists_isSTDualOptimal_of_isSTPrimalOptimal`, `exists_isSTPrimalOptimal_of_isSTDualOptimal`,
  `exists_isSTPrimalOptimal_and_isSTDualOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_11416

open scoped Matrix

section StrongDualityLP

private abbrev STLPCol (N T S D L V : Type*) :=
  (D × T) ⊕ (S × T) ⊕ (STDirEdge L × T) ⊕ (N × T) ⊕ V

private abbrev STLPRow₁ (N T : Type*) :=
  (N × T) ⊕ (N × T) ⊕ (N × T) ⊕ (N × T)

private abbrev STLPRow₂ (T S D L V : Type*) :=
  (L × T) ⊕ (L × T) ⊕ (D × T) ⊕ (D × T) ⊕ (S × T) ⊕ (S × T) ⊕
  (L × T) ⊕ (L × T) ⊕ V ⊕ V ⊕ (STDirEdge L × T)

private def packCol {N T S D L V : Type*}
    (d : D → T → ℝ) (p : S → T → ℝ) (f : STDirEdge L → T → ℝ)
    (θ : N → T → ℝ) (δ : V → ℝ) : STLPCol N T S D L V → ℝ
  | .inl (j, t) => d j t
  | .inr (.inl (i, t)) => p i t
  | .inr (.inr (.inl (k, t))) => f k t
  | .inr (.inr (.inr (.inl (n, t)))) => θ n t
  | .inr (.inr (.inr (.inr v))) => δ v

private def unpackSol {N T S D L V : Type*} (z : STLPCol N T S D L V → ℝ) :
    STPrimalSol N T S D L V :=
  ⟨fun j t => z (.inl (j, t)), fun i t => z (.inr (.inl (i, t))),
   fun k t => z (.inr (.inr (.inl (k, t)))), fun n t => z (.inr (.inr (.inr (.inl (n, t))))),
   fun v => z (.inr (.inr (.inr (.inr v))))⟩

private lemma packCol_unpackSol {N T S D L V : Type*} (z : STLPCol N T S D L V → ℝ) :
    packCol (unpackSol z).d (unpackSol z).p (unpackSol z).f
      (unpackSol z).θ (unpackSol z).δ = z := by
  ext c
  rcases c with ⟨j, t⟩ | ⟨i, t⟩ | ⟨k, t⟩ | ⟨n, t⟩ | v <;> rfl

private lemma packCol_dotProduct_packCol {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (ud vd : D → T → ℝ) (up vp : S → T → ℝ) (uf vf : STDirEdge L → T → ℝ)
    (uθ vθ : N → T → ℝ) (uδ vδ : V → ℝ) :
    packCol ud up uf uθ uδ ⬝ᵥ packCol vd vp vf vθ vδ =
      (∑ j, ∑ t, ud j t * vd j t) + (∑ i, ∑ t, up i t * vp i t) +
      (∑ k, ∑ t, uf k t * vf k t) + (∑ n, ∑ t, uθ n t * vθ n t) +
      (∑ v, uδ v * vδ v) := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, packCol]
  ring

private def stLPCost {N T S D L V : Type*}
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) :
    STLPCol N T S D L V → ℝ :=
  packCol (fun j t => -M.bidPriceD j t) (fun i t => M.bidPriceP i t)
    (fun k t => stDirBidPrice M k t) (fun _ _ => 0) (fun v => (links v).bidPrice)

private lemma stLPCost_dotProduct {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) :
    stLPCost M links ⬝ᵥ packCol x.d x.p x.f x.θ x.δ = stPrimalObj M links x := by
  rw [stLPCost, packCol_dotProduct_packCol, stPrimalObj_def]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j t => M.bidPriceD j t * x.d j t),
    Finset.sum_comm (f := fun i t => M.bidPriceP i t * x.p i t),
    Finset.sum_comm (f := fun k t => stDirBidPrice M k t * x.f k t)]
  ring

private def balRow {N T S D L V : Type*} [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (n : N) (t : T) : STLPCol N T S D L V → ℝ :=
  packCol
    (fun j t' => if M.consumerNode j = n ∧ t' = t then -1 else 0)
    (fun i t' => if M.supplierNode i = n ∧ t' = t then 1 else 0)
    (fun k t' => if t' = t then
      (if stDirRec M k = n then 1 else 0) - (if stDirSnd M k = n then 1 else 0) else 0)
    (fun _ _ => 0)
    (fun v => (if (links v).snd = (n, t) then 1 else 0) -
      (if (links v).recv = (n, t) then 1 else 0))

private def withdrawnRow {N T S D L V : Type*} [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (n : N) (t : T) : STLPCol N T S D L V → ℝ :=
  packCol
    (fun j t' => if M.consumerNode j = n ∧ t' = t then 1 else 0)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun v => (if (links v).recv = (n, t) then 1 else 0) -
      (if (links v).snd = (n, t) then 1 else 0))

private def stLPMatrix₁ {N T S D L V : Type*} [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) :
    Matrix (STLPRow₁ N T) (STLPCol N T S D L V) ℝ :=
  Matrix.of fun r => match r with
    | .inl (n, t) => balRow M links n t
    | .inr (.inl (n, t)) => -balRow M links n t
    | .inr (.inr (.inl (n, t))) => -withdrawnRow M links n t
    | .inr (.inr (.inr (n, t))) => withdrawnRow M links n t

private def stLPRhs₁ {N T S D L : Type*} (M : SpaceTimeMarket N T S D L) :
    STLPRow₁ N T → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (n, t))) => -M.compCap n t
  | .inr (.inr (.inr _)) => 0

private def kvlRow {N T S D L V : Type*} [DecidableEq N] [DecidableEq T] [DecidableEq L]
    (M : SpaceTimeMarket N T S D L) (l : L) (t : T) : STLPCol N T S D L V → ℝ :=
  packCol (fun _ _ => 0) (fun _ _ => 0)
    (fun k t' => if t' = t then
      (if k = (l, true) then 1 else 0) - (if k = (l, false) then 1 else 0) else 0)
    (fun n t' => if t' = t then
      M.susceptance l * ((if n = M.recv l then 1 else 0) -
        (if n = M.snd l then 1 else 0)) else 0)
    (fun _ => 0)

private def angRow {N T S D L V : Type*} [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (l : L) (t : T) : STLPCol N T S D L V → ℝ :=
  packCol (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun n t' => if t' = t then
      (if n = M.recv l then 1 else 0) - (if n = M.snd l then 1 else 0) else 0)
    (fun _ => 0)

private def dRow {N T S D L V : Type*} [DecidableEq D] [DecidableEq T]
    (j : D) (t : T) : STLPCol N T S D L V → ℝ :=
  packCol (fun j' t' => if j' = j ∧ t' = t then 1 else 0)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)

private def pRow {N T S D L V : Type*} [DecidableEq S] [DecidableEq T]
    (i : S) (t : T) : STLPCol N T S D L V → ℝ :=
  packCol (fun _ _ => 0) (fun i' t' => if i' = i ∧ t' = t then 1 else 0)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)

private def δRow {N T S D L V : Type*} [DecidableEq V]
    (v : V) : STLPCol N T S D L V → ℝ :=
  packCol (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun v' => if v' = v then 1 else 0)

private def fRow {N T S D L V : Type*} [DecidableEq L] [DecidableEq T]
    (k : STDirEdge L) (t : T) : STLPCol N T S D L V → ℝ :=
  packCol (fun _ _ => 0) (fun _ _ => 0)
    (fun k' t' => if k' = k ∧ t' = t then 1 else 0) (fun _ _ => 0) (fun _ => 0)

private def stLPMatrix₂ {N T S D L V : Type*}
    [DecidableEq N] [DecidableEq T] [DecidableEq S] [DecidableEq D]
    [DecidableEq L] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) :
    Matrix (STLPRow₂ T S D L V) (STLPCol N T S D L V) ℝ :=
  Matrix.of fun r => match r with
    | .inl (l, t) => kvlRow M l t
    | .inr (.inl (l, t)) => -kvlRow M l t
    | .inr (.inr (.inl (j, t))) => dRow j t
    | .inr (.inr (.inr (.inl (j, t)))) => -dRow j t
    | .inr (.inr (.inr (.inr (.inl (i, t))))) => pRow i t
    | .inr (.inr (.inr (.inr (.inr (.inl (i, t)))))) => -pRow i t
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (l, t))))))) => angRow M l t
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (l, t)))))))) => -angRow M l t
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v)))))))) => δRow v
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v))))))))) => -δRow v
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (k, t)))))))))) => fRow k t

private def stLPRhs₂ {N T S D L V : Type*}
    (M : SpaceTimeMarket N T S D L) (δbar : V → ℝ) :
    STLPRow₂ T S D L V → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl (j, t)))) => -M.capD j t
  | .inr (.inr (.inr (.inr (.inl _)))) => 0
  | .inr (.inr (.inr (.inr (.inr (.inl (i, t)))))) => -M.capP i t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (l, t))))))) => -M.angleLimit l t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (l, t)))))))) => -M.angleLimit l t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))) => 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v))))))))) => -δbar v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))))) => 0

private lemma matrixOf_mulVec_apply {m n : Type*} [Fintype n]
    (f : m → n → ℝ) (z : n → ℝ) (r : m) :
    (Matrix.of f *ᵥ z) r = f r ⬝ᵥ z := by
  rfl

private lemma sumElim_dotProduct_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (u₁ v₁ : α → ℝ) (u₂ v₂ : β → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma sumElim_sub_sumElim {α β : Type*}
    (u₁ v₁ : α → ℝ) (u₂ v₂ : β → ℝ) :
    Sum.elim u₁ u₂ - Sum.elim v₁ v₂ = Sum.elim (u₁ - v₁) (u₂ - v₂) := by
  ext s
  cases s <;> rfl

private lemma balRow_dotProduct {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) (n : N) (t : T) :
    balRow M links n t ⬝ᵥ packCol x.d x.p x.f x.θ x.δ =
      ((∑ k with stDirRec M k = n, x.f k t) + (∑ i with M.supplierNode i = n, x.p i t) +
        (∑ v with (links v).snd = (n, t), x.δ v)) -
      ((∑ k with stDirSnd M k = n, x.f k t) + (∑ j with M.consumerNode j = n, x.d j t) +
        (∑ v with (links v).recv = (n, t), x.δ v)) := by
  rw [balRow, packCol_dotProduct_packCol]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_filter]
  have hD : (∑ j, ∑ t', if M.consumerNode j = n ∧ t' = t then -x.d j t' else 0) =
      -∑ j, if M.consumerNode j = n then x.d j t else 0 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by by_cases hj : M.consumerNode j = n <;> simp [hj]
  have hS : (∑ i, ∑ t', if M.supplierNode i = n ∧ t' = t then x.p i t' else 0) =
      ∑ i, if M.supplierNode i = n then x.p i t else 0 :=
    Finset.sum_congr rfl fun i _ => by by_cases hi : M.supplierNode i = n <;> simp [hi]
  have hK : (∑ k, ∑ t', if t' = t then
      (if stDirRec M k = n then x.f k t' else 0) -
        (if stDirSnd M k = n then x.f k t' else 0) else 0) =
      (∑ k, if stDirRec M k = n then x.f k t else 0) -
        (∑ k, if stDirSnd M k = n then x.f k t else 0) := by
    simp [Finset.sum_sub_distrib]
  rw [hD, hS, hK]
  ring

private lemma withdrawnRow_dotProduct {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) (n : N) (t : T) :
    withdrawnRow M links n t ⬝ᵥ packCol x.d x.p x.f x.θ x.δ =
      withdrawnLoad M links x n t := by
  rw [withdrawnRow, packCol_dotProduct_packCol, withdrawnLoad_def]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, ite_mul, one_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_filter]
  have hD : (∑ j, ∑ t', if M.consumerNode j = n ∧ t' = t then x.d j t' else 0) =
      ∑ j, if M.consumerNode j = n then x.d j t else 0 :=
    Finset.sum_congr rfl fun j _ => by by_cases hj : M.consumerNode j = n <;> simp [hj]
  rw [hD]
  ring

private lemma kvlRow_dotProduct {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq L]
    (M : SpaceTimeMarket N T S D L) (x : STPrimalSol N T S D L V) (l : L) (t : T) :
    kvlRow M l t ⬝ᵥ packCol x.d x.p x.f x.θ x.δ =
      x.f (l, true) t - x.f (l, false) t -
        M.susceptance l * (x.θ (M.snd l) t - x.θ (M.recv l) t) := by
  rw [kvlRow, packCol_dotProduct_packCol]
  simp [ite_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma angRow_dotProduct {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (x : STPrimalSol N T S D L V) (l : L) (t : T) :
    angRow M l t ⬝ᵥ packCol x.d x.p x.f x.θ x.δ =
      x.θ (M.recv l) t - x.θ (M.snd l) t := by
  rw [angRow, packCol_dotProduct_packCol]
  simp [ite_mul, sub_mul, Finset.sum_sub_distrib]

private lemma dRow_dotProduct {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq D] [DecidableEq T]
    (x : STPrimalSol N T S D L V) (j : D) (t : T) :
    dRow j t ⬝ᵥ packCol x.d x.p x.f x.θ x.δ = x.d j t := by
  rw [dRow, packCol_dotProduct_packCol]
  have h : (∑ j', ∑ t', (if j' = j ∧ t' = t then (1 : ℝ) else 0) * x.d j' t') = x.d j t := by
    trans ∑ j', if j' = j then x.d j' t else 0
    · refine Finset.sum_congr rfl fun j' _ => ?_
      by_cases hj : j' = j <;> simp [hj]
    · simp
  simp only [zero_mul, Finset.sum_const_zero, add_zero, h]

private lemma pRow_dotProduct {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq S] [DecidableEq T]
    (x : STPrimalSol N T S D L V) (i : S) (t : T) :
    pRow i t ⬝ᵥ packCol x.d x.p x.f x.θ x.δ = x.p i t := by
  rw [pRow, packCol_dotProduct_packCol]
  have h : (∑ i', ∑ t', (if i' = i ∧ t' = t then (1 : ℝ) else 0) * x.p i' t') = x.p i t := by
    trans ∑ i', if i' = i then x.p i' t else 0
    · refine Finset.sum_congr rfl fun i' _ => ?_
      by_cases hi : i' = i <;> simp [hi]
    · simp
  simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add, h]

private lemma δRow_dotProduct {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq V]
    (x : STPrimalSol N T S D L V) (v : V) :
    δRow v ⬝ᵥ packCol x.d x.p x.f x.θ x.δ = x.δ v := by
  rw [δRow, packCol_dotProduct_packCol]
  simp

private lemma fRow_dotProduct {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq L] [DecidableEq T]
    (x : STPrimalSol N T S D L V) (k : STDirEdge L) (t : T) :
    fRow k t ⬝ᵥ packCol x.d x.p x.f x.θ x.δ = x.f k t := by
  rw [fRow, packCol_dotProduct_packCol]
  have h : (∑ k', ∑ t', (if k' = k ∧ t' = t then (1 : ℝ) else 0) * x.f k' t') = x.f k t := by
    trans ∑ k', if k' = k then x.f k' t else 0
    · refine Finset.sum_congr rfl fun k' _ => ?_
      by_cases hk : k' = k <;> simp [hk]
    · simp
  simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add, h]

private lemma isSTInnerFeasible_iff_lp {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq S] [DecidableEq D]
    [DecidableEq L] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (δbar : V → ℝ) (x : STPrimalSol N T S D L V) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (stLPMatrix₂ M) (stLPRhs₂ M δbar) (packCol x.d x.p x.f x.θ x.δ) ↔
      IsSTInnerFeasible M δbar x := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isSTInnerFeasible_iff]
  simp only [Sum.forall, Prod.forall, stLPMatrix₂, matrixOf_mulVec_apply, stLPRhs₂,
    neg_dotProduct, kvlRow_dotProduct, angRow_dotProduct, dRow_dotProduct, pRow_dotProduct,
    δRow_dotProduct, fRow_dotProduct]
  constructor
  · rintro ⟨hkvl1, hkvl2, hd1, hd2, hp1, hp2, ha1, ha2, hδ1, hδ2, hf⟩
    exact ⟨fun l t => le_antisymm (by linarith [hkvl2 l t]) (by linarith [hkvl1 l t]),
      fun j t => ⟨hd1 j t, by linarith [hd2 j t]⟩, fun i t => ⟨hp1 i t, by linarith [hp2 i t]⟩,
      fun l t => ⟨ha1 l t, by linarith [ha2 l t]⟩, fun v => ⟨hδ1 v, by linarith [hδ2 v]⟩, hf⟩
  · rintro ⟨hkvl, hd, hp, ha, hδ, hf⟩
    exact ⟨fun l t => by rw [hkvl l t]; ring_nf; rfl,
      fun l t => by rw [hkvl l t]; ring_nf; rfl,
      fun j t => (hd j t).1, fun j t => neg_le_neg (hd j t).2,
      fun i t => (hp i t).1, fun i t => neg_le_neg (hp i t).2,
      fun l t => (ha l t).1, fun l t => neg_le_neg (ha l t).2,
      fun v => (hδ v).1, fun v => neg_le_neg (hδ v).2, hf⟩

private lemma isSTPrimalFeasible_iff_lp {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq S] [DecidableEq D]
    [DecidableEq L] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (x : STPrimalSol N T S D L V) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (Matrix.fromRows (stLPMatrix₁ M links) (stLPMatrix₂ M))
      (Sum.elim (stLPRhs₁ M) (stLPRhs₂ M δbar))
      (packCol x.d x.p x.f x.θ x.δ) ↔
      IsSTPrimalFeasible M links δbar x := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    isSTInnerFeasible_iff_lp, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
    isSTPrimalFeasible_iff, isSTInnerFeasible_iff]
  simp only [Sum.forall, Prod.forall, stLPMatrix₁, matrixOf_mulVec_apply, stLPRhs₁,
    neg_dotProduct, balRow_dotProduct, withdrawnRow_dotProduct]
  constructor
  · rintro ⟨⟨hb1, hb2, hcu, hcl⟩, ⟨hkvl, hd, hp, ha, hδ, hf⟩⟩
    exact ⟨fun n t => eq_of_sub_eq_zero (le_antisymm (by linarith [hb2 n t]) (hb1 n t)),
      hkvl, fun n t => ⟨hcl n t, by linarith [hcu n t]⟩, hd, hp, ha, hδ, hf⟩
  · rintro ⟨hbal, hkvl, hcomp, hd, hp, ha, hδ, hf⟩
    exact ⟨⟨fun n t => by rw [hbal n t, sub_self],
        fun n t => by rw [hbal n t, sub_self, neg_zero],
        fun n t => neg_le_neg (hcomp n t).2, fun n t => (hcomp n t).1⟩,
      ⟨hkvl, hd, hp, ha, hδ, hf⟩⟩

private lemma isSTPrimalOptimal_iff_lp {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq S] [DecidableEq D]
    [DecidableEq L] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (x : STPrimalSol N T S D L V) :
    LinearProgramming.IsUnrestrictedIneqPrimalOptimal
      (Matrix.fromRows (stLPMatrix₁ M links) (stLPMatrix₂ M))
      (Sum.elim (stLPRhs₁ M) (stLPRhs₂ M δbar))
      (stLPCost M links)
      (packCol x.d x.p x.f x.θ x.δ) ↔
      IsSTPrimalOptimal M links δbar x := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff, isSTPrimalOptimal_iff,
    isSTPrimalFeasible_iff_lp]
  refine and_congr_right' ⟨fun h x' hx' => ?_, fun h z' hz' => ?_⟩
  · have hle := h (packCol x'.d x'.p x'.f x'.θ x'.δ)
      ((isSTPrimalFeasible_iff_lp M links δbar x').mpr hx')
    simpa [stLPCost_dotProduct] using hle
  · have hz'' : packCol (unpackSol z').d (unpackSol z').p (unpackSol z').f
        (unpackSol z').θ (unpackSol z').δ = z' := packCol_unpackSol z'
    rw [← hz''] at hz' ⊢
    have hle := h (unpackSol z') ((isSTPrimalFeasible_iff_lp M links δbar (unpackSol z')).mp hz')
    simpa [stLPCost_dotProduct] using hle

private def dualSolOfRow₁ {N T : Type*} (y₁ : STLPRow₁ N T → ℝ) : STDualSol N T :=
  ⟨fun n t => y₁ (.inl (n, t)) - y₁ (.inr (.inl (n, t))),
   fun n t => y₁ (.inr (.inr (.inl (n, t)))),
   fun n t => y₁ (.inr (.inr (.inr (n, t))))⟩

private lemma dualSolOfRow₁_isSTDualFeasible {N T : Type*} {y₁ : STLPRow₁ N T → ℝ}
    (hy₁ : ∀ r, 0 ≤ y₁ r) : IsSTDualFeasible (dualSolOfRow₁ y₁) := by
  rw [isSTDualFeasible_iff]
  exact ⟨fun n t => hy₁ (.inr (.inr (.inl (n, t)))),
    fun n t => hy₁ (.inr (.inr (.inr (n, t))))⟩

private lemma stLagrangian_eq_lp {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) (y₁ : STLPRow₁ N T → ℝ) :
    stPrimalObj M links x -
      (stLPMatrix₁ M links *ᵥ packCol x.d x.p x.f x.θ x.δ - stLPRhs₁ M) ⬝ᵥ y₁ =
      stLagrangian M links x (dualSolOfRow₁ y₁) := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Pi.sub_apply, stLPMatrix₁, matrixOf_mulVec_apply, stLPRhs₁,
    neg_dotProduct, balRow_dotProduct, withdrawnRow_dotProduct, sub_zero, sub_neg_eq_add,
    Fintype.sum_prod_type]
  rw [stLagrangian_def]
  simp only [dualSolOfRow₁]
  set res : N → T → ℝ := fun n t =>
    (∑ k with stDirRec M k = n, x.f k t) + (∑ i with M.supplierNode i = n, x.p i t) +
      (∑ v with (links v).snd = (n, t), x.δ v) - (∑ k with stDirSnd M k = n, x.f k t) -
      (∑ j with M.consumerNode j = n, x.d j t) - (∑ v with (links v).recv = (n, t), x.δ v)
  have hres : ∀ n t,
      ((∑ k with stDirRec M k = n, x.f k t) + (∑ i with M.supplierNode i = n, x.p i t) +
        (∑ v with (links v).snd = (n, t), x.δ v)) -
      ((∑ k with stDirSnd M k = n, x.f k t) + (∑ j with M.consumerNode j = n, x.d j t) +
        (∑ v with (links v).recv = (n, t), x.δ v)) = res n t :=
    fun n t => by dsimp [res]; ring
  simp_rw [hres]
  have hswap1 : (∑ n, ∑ t, res n t * y₁ (.inl (n, t))) =
      ∑ t, ∑ n, y₁ (.inl (n, t)) * res n t := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun n _ => mul_comm _ _
  have hswap2 : (∑ n, ∑ t, -res n t * y₁ (.inr (.inl (n, t)))) =
      -∑ t, ∑ n, y₁ (.inr (.inl (n, t))) * res n t := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun n _ => mul_comm _ _)
  have h3 : (∑ n, ∑ t, (-withdrawnLoad M links x n t + M.compCap n t) *
      y₁ (.inr (.inr (.inl (n, t))))) =
      -∑ n, ∑ t, y₁ (.inr (.inr (.inl (n, t)))) *
        (withdrawnLoad M links x n t - M.compCap n t) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h4 : (∑ n, ∑ t, withdrawnLoad M links x n t * y₁ (.inr (.inr (.inr (n, t))))) =
      ∑ n, ∑ t, y₁ (.inr (.inr (.inr (n, t)))) * withdrawnLoad M links x n t :=
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun t _ => mul_comm _ _
  rw [hswap1, hswap2, h3, h4]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  ring

private lemma lp_dualFeasible_le_stDualFun {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq S] [DecidableEq D]
    [DecidableEq L] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (hcapD : ∀ j t, 0 ≤ M.capD j t) (hcapP : ∀ i t, 0 ≤ M.capP i t)
    (hang : ∀ l t, 0 ≤ M.angleLimit l t) (hδ : ∀ v, 0 ≤ δbar v)
    {w : STLPRow₁ N T ⊕ STLPRow₂ T S D L V → ℝ}
    (hw : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (Matrix.fromRows (stLPMatrix₁ M links) (stLPMatrix₂ M))
      (stLPCost M links) w) :
    Sum.elim (stLPRhs₁ M) (stLPRhs₂ M δbar) ⬝ᵥ w ≤
      stDualFun M links δbar (dualSolOfRow₁ (w ∘ Sum.inl)) := by
  let y₁ : STLPRow₁ N T → ℝ := w ∘ Sum.inl
  let μ : STLPRow₂ T S D L V → ℝ := w ∘ Sum.inr
  have hw_eq : w = Sum.elim y₁ μ := (Sum.elim_comp_inl_inr w).symm
  change Sum.elim (stLPRhs₁ M) (stLPRhs₂ M δbar) ⬝ᵥ w ≤
    stDualFun M links δbar (dualSolOfRow₁ y₁)
  rw [hw_eq, sumElim_dotProduct_sumElim]
  apply le_stDualFun_of_forall_le_stLagrangian M links δbar hcapD hcapP hang hδ
  intro x hx
  have hgap := hw.primalObj_sub_dualObj_eq
    (Sum.elim (stLPRhs₁ M) (stLPRhs₂ M δbar)) (packCol x.d x.p x.f x.θ x.δ)
  rw [stLPCost_dotProduct, hw_eq, sumElim_dotProduct_sumElim,
    Matrix.fromRows_mulVec, sumElim_sub_sumElim, sumElim_dotProduct_sumElim] at hgap
  have hμ_term : 0 ≤ (stLPMatrix₂ M *ᵥ packCol x.d x.p x.f x.θ x.δ - stLPRhs₂ M δbar) ⬝ᵥ μ :=
    Finset.sum_nonneg fun r _ => mul_nonneg
      (sub_nonneg.mpr ((isSTInnerFeasible_iff_lp M δbar x).mpr hx r)) (hw.nonneg (.inr r))
  have hlag := stLagrangian_eq_lp M links x y₁
  linarith

end StrongDualityLP

/-- **Strong LP duality (primal optimal to dual optimal)**: if `x` is primal optimal for the
space-time market clearing problem and transmission bid prices are nonnegative, there exists a
dual optimal solution `y` attaining `stDualFun M links \delta bar y = stPrimalObj M links x`. -/
theorem exists_isSTDualOptimal_of_isSTPrimalOptimal {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t)
    {x : STPrimalSol N T S D L V} (hx : IsSTPrimalOptimal M links δbar x) :
    ∃ y : STDualSol N T,
      IsSTDualOptimal M links δbar y ∧ stDualFun M links δbar y = stPrimalObj M links x := by
  classical
  have hxFeas0 : IsSTPrimalFeasible M links δbar x :=
    ((isSTPrimalOptimal_iff M links δbar x).mp hx).1
  have hxFeas := hxFeas0
  rw [isSTPrimalFeasible_iff] at hxFeas
  rcases hxFeas with ⟨_, _, _, hd, hp, ha, hδx, _⟩
  have hcapD : ∀ j t, 0 ≤ M.capD j t := fun j t => (hd j t).1.trans (hd j t).2
  have hcapP : ∀ i t, 0 ≤ M.capP i t := fun i t => (hp i t).1.trans (hp i t).2
  have hang : ∀ l t, 0 ≤ M.angleLimit l t :=
    fun l t => by linarith [(ha l t).1, (ha l t).2]
  have hδ : ∀ v, 0 ≤ δbar v := fun v => (hδx v).1.trans (hδx v).2
  obtain ⟨w, hwOpt, hwEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal
      ((isSTPrimalOptimal_iff_lp M links δbar x).mpr hx)
  rw [stLPCost_dotProduct] at hwEq
  let y : STDualSol N T := dualSolOfRow₁ (w ∘ Sum.inl)
  have hyFeas : IsSTDualFeasible y :=
    dualSolOfRow₁_isSTDualFeasible fun r => hwOpt.1.nonneg (.inl r)
  have hle1 : stPrimalObj M links x ≤ stDualFun M links δbar y :=
    hwEq ▸ lp_dualFeasible_le_stDualFun M links δbar hcapD hcapP hang hδ hwOpt.1
  have hEq : stDualFun M links δbar y = stPrimalObj M links x :=
    le_antisymm (stWeakDuality M links δbar hbpF hxFeas0 hyFeas) hle1
  refine ⟨y, ?_, hEq⟩
  rw [isSTDualOptimal_iff]
  exact ⟨hyFeas, fun y' hy' => (stWeakDuality M links δbar hbpF hxFeas0 hy').trans_eq hEq.symm⟩

/-- **Joint primal-dual attainment and strong LP duality**: for any nonnegative space-time market
and nonnegative virtual-link capacities, there exist primal optimal `x` and dual optimal `y` with
zero duality gap `stPrimalObj M links x = stDualFun M links \delta bar y`. -/
theorem exists_isSTPrimalOptimal_and_isSTDualOptimal {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (hM : M.Nonneg) (hδ : ∀ v, 0 ≤ δbar v) :
    ∃ (x : STPrimalSol N T S D L V) (y : STDualSol N T),
      IsSTPrimalOptimal M links δbar x ∧ IsSTDualOptimal M links δbar y ∧
      stPrimalObj M links x = stDualFun M links δbar y := by
  classical
  have hM' := hM
  rw [SpaceTimeMarket.nonneg_iff] at hM'
  rcases hM' with ⟨_, _, _, _, _, hbpF, _, _⟩
  have hP0 : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (Matrix.fromRows (stLPMatrix₁ M links) (stLPMatrix₂ M))
      (Sum.elim (stLPRhs₁ M) (stLPRhs₂ M δbar))
      (packCol (STPrimalSol.zero : STPrimalSol N T S D L V).d
        STPrimalSol.zero.p STPrimalSol.zero.f STPrimalSol.zero.θ STPrimalSol.zero.δ) :=
    (isSTPrimalFeasible_iff_lp M links δbar STPrimalSol.zero).mpr
      (zero_isSTPrimalFeasible M links δbar hM hδ)
  obtain ⟨lb, hlb⟩ := bddBelow_stPrimalObj M links δbar hM
  have hbddLP : BddBelow ((stLPCost M links ⬝ᵥ ·) ''
      {z | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (Matrix.fromRows (stLPMatrix₁ M links) (stLPMatrix₂ M))
        (Sum.elim (stLPRhs₁ M) (stLPRhs₂ M δbar)) z}) := by
    refine ⟨lb, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change LinearProgramming.IsUnrestrictedIneqPrimalFeasible _ _ z at hz
    have hz' : packCol (unpackSol z).d (unpackSol z).p (unpackSol z).f
        (unpackSol z).θ (unpackSol z).δ = z := packCol_unpackSol z
    rw [← hz'] at hz ⊢
    dsimp only
    rw [stLPCost_dotProduct]
    exact hlb ⟨unpackSol z, (isSTPrimalFeasible_iff_lp M links δbar (unpackSol z)).mp hz, rfl⟩
  obtain ⟨zStar, _wStar, hzOpt, _, _⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      ⟨_, hP0⟩ hbddLP
  let xStar : STPrimalSol N T S D L V := unpackSol zStar
  have hxStar_pack : packCol xStar.d xStar.p xStar.f xStar.θ xStar.δ = zStar :=
    packCol_unpackSol zStar
  rw [← hxStar_pack] at hzOpt
  have hxOpt : IsSTPrimalOptimal M links δbar xStar :=
    (isSTPrimalOptimal_iff_lp M links δbar xStar).mp hzOpt
  obtain ⟨yStar, hyOpt, hEq⟩ :=
    exists_isSTDualOptimal_of_isSTPrimalOptimal M links δbar hbpF hxOpt
  exact ⟨xStar, yStar, hxOpt, hyOpt, hEq.symm⟩

/-- **Strong LP duality (dual optimal to primal optimal)**: for a nonnegative space-time market
and nonnegative virtual-link capacities, if `y` is dual optimal, there exists a primal optimal
solution `x` attaining `stPrimalObj M links x = stDualFun M links \delta bar y`. -/
theorem exists_isSTPrimalOptimal_of_isSTDualOptimal {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (hM : M.Nonneg) (hδ : ∀ v, 0 ≤ δbar v)
    {y : STDualSol N T} (hy : IsSTDualOptimal M links δbar y) :
    ∃ x : STPrimalSol N T S D L V,
      IsSTPrimalOptimal M links δbar x ∧ stPrimalObj M links x = stDualFun M links δbar y := by
  have hM' := hM
  rw [SpaceTimeMarket.nonneg_iff] at hM'
  rcases hM' with ⟨_, _, _, _, _, hbpF, _, _⟩
  obtain ⟨xStar, yStar, hxOpt, hyStarOpt, hEq⟩ :=
    exists_isSTPrimalOptimal_and_isSTDualOptimal M links δbar hM hδ
  have hxFeas : IsSTPrimalFeasible M links δbar xStar :=
    ((isSTPrimalOptimal_iff M links δbar xStar).mp hxOpt).1
  rw [isSTDualOptimal_iff] at hy hyStarOpt
  have hle1 : stDualFun M links δbar yStar ≤ stDualFun M links δbar y := hy.2 yStar hyStarOpt.1
  have hle2 : stDualFun M links δbar y ≤ stPrimalObj M links xStar :=
    stWeakDuality M links δbar hbpF hxFeas hy.1
  exact ⟨xStar, hxOpt, by linarith⟩

end Papers.arxiv_2105_11416
