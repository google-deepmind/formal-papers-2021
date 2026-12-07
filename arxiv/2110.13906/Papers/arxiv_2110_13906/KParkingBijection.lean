module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Irving, Amarpreet Rattan,
   "$k$-Factorizations of the full cycle and generalized Mahonian statistics on $k$-forests",
   arXiv:2110.13906 (v2), https://arxiv.org/abs/2110.13906, DOI:
   https://doi.org/10.1016/j.aam.2023.102566. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.ForestHookFormula
public import PaperLib.Combinatorics.ParkingFunction.FussCatalan
public import Papers.arxiv_2110_13906.MainBijection

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Inverse Cycle-Span Identities, Stanley–Biane Reduction, and Bijective `k`-Parking Displacement

This module completes Section 1.4 (`kparking.tex:516–613`) of `arXiv:2110.13906v2`:
1. The inverse endpoint-span sum over minimal transposition factorizations (`k = 1`,
   `kparking.tex:529`) and the general unlabelled Corollary (`kparking.tex:535–545`) evaluating
   `∑ f ∈ minKFactorizations k n, ∏ i, (a_i^k - a_i^0)⁻¹` via `\phi = jcdalEquiv` and the
   rising-factorial forest hook-length formula at `z = 1 / k`.
2. The Stanley–Biane bijection `stanleyBianeEquiv` at `k = 1` and the block-expansion / lower
   decomposition proof of Proposition 1.6: `L : f ↦ (a_1^0, ..., a_n^0)`
   maps `minKFactorizations k n` bijectively onto `Combinatorics.kParkingFunctions k n` with
   `area_k(f) = k · disp_k(L(f))`.
3. The resulting explicit bijection `kForestToKParkingEquiv = L ∘ \hat{\phi}⁻¹` between
   `RootedKForest k n` and `Combinatorics.kParkingFunctions k n` sending `inv_k(F)` to `disp_k(p)`,
   yielding the bijective proof of Yan's Theorem 1.5.

All results are proved under standard Lean axioms.

## Main declarations

* `sum_minFactorizations_prod_inv_diff`, `cor_hook_diff_sum_range`, `cor_hook_diff_sum`:
  inverse cycle-span sum identities (`kparking.tex:529` and unlabelled Corollary at
  `kparking.tex:535–545`).
* `leftTupleOne`, `leftTuple`, `stanleyBianeEquiv`, `factToParkEquiv`, `prop_factstopark`:
  left-endpoint maps, Stanley–Biane `k = 1` bijection, and Proposition 1.6.
* `kForestToKParkingEquiv`, `kParkingDisp_kForestToKParkingEquiv`, `thm_kparkinv`,
  `sum_kParkingFunctions_disp_eq_sum_invK`:
  explicit bijection `\mathcal{R}_n^k \simeq \mathcal{P}_n^k` and Theorem 1.5.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`):
  display `kparking.tex:529`, unlabelled Corollary (`kparking.tex:535–545`), Theorem 1.5, and
  Proposition 1.6 (`\label{thm:factstopark}`, `kparking.tex:581–609`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_13906

/-! ### 1. Inverse Cycle-Span Identities (`kparking.tex:529, 535–545`) -/

private noncomputable def rootedKForestSigmaEquiv (k n : ℕ) :
    RootedKForest k n ≃
      Σ F : SimpleGraph.RootedForest (Fin n), ({v : Fin n // v ∉ F.1.2} → Fin k) where
  toFun D := ⟨⟨(D.graph, D.roots), D.isRootedForest⟩, fun v ↦ edgeColor D v.1 v.2⟩
  invFun p :=
    { graph := p.1.1.1
      roots := p.1.1.2
      isRootedForest := p.1.2
      edgeLabel := fun e ↦ p.2 (p.1.2.edgeEquivNonRoot e)
      rootLabel := fun _ ↦ () }
  left_inv D := by
    cases D; dsimp only; congr
    · funext e
      rw [edgeColor_def, Subtype.eta, Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨⟨⟨G, R⟩, hF⟩, c⟩
    dsimp only; congr; funext v
    rw [edgeColor_def]; dsimp only
    rw [Subtype.eta, Equiv.apply_symm_apply]

private lemma card_nonRoot_eq_sub_numComponents {n : ℕ} (F : SimpleGraph.RootedForest (Fin n))
    [DecidablePred (· ∈ F.1.2)] :
    F.numComponents ≤ n ∧ Fintype.card {v : Fin n // v ∉ F.1.2} = n - F.numComponents := by
  rw [F.numComponents_def, Fintype.card_subtype_compl, Fintype.card_fin]
  have hcard : Fintype.card {v : Fin n // v ∈ F.1.2} =
      (Finset.univ.filter (· ∈ F.1.2)).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  have hle : (Finset.univ.filter (· ∈ F.1.2)).card ≤ n := by
    simpa using Finset.card_le_univ (Finset.univ.filter (· ∈ F.1.2))
  rw [hcard]
  exact ⟨hle, rfl⟩

private lemma sum_rootedKForest_of_base {R : Type*} [CommSemiring R] (k n : ℕ)
    (w : SimpleGraph.RootedForest (Fin n) → R) :
    ∑ D : RootedKForest k n, w ⟨(D.graph, D.roots), D.isRootedForest⟩ =
      ∑ F : SimpleGraph.RootedForest (Fin n),
        (k : R) ^ (n - F.numComponents) * w F := by
  classical
  have hcomp : ∑ D : RootedKForest k n, w ⟨(D.graph, D.roots), D.isRootedForest⟩ =
      ∑ p : Σ F : SimpleGraph.RootedForest (Fin n), ({v : Fin n // v ∉ F.1.2} → Fin k),
        w p.1 :=
    (rootedKForestSigmaEquiv k n).sum_comp (fun p ↦ w p.1)
  have hsig : ∑ p : Σ F : SimpleGraph.RootedForest (Fin n), ({v : Fin n // v ∉ F.1.2} → Fin k),
        w p.1 =
      ∑ F : SimpleGraph.RootedForest (Fin n),
        (k : R) ^ (n - F.numComponents) * w F := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, (card_nonRoot_eq_sub_numComponents F).2, nsmul_eq_mul, Nat.cast_pow]
  exact hcomp.trans hsig

/-- Inverse endpoint-difference sum at `k = 1` (`kparking.tex:529`): over any characteristic-zero
field `K`, summing `∏ i, (b_i - a_i)⁻¹` over all minimal transposition factorizations
`f ∈ minFactorizations n` equals `n!`. -/
theorem sum_minFactorizations_prod_inv_diff {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ f ∈ minFactorizations n,
      ∏ i : Fin n, (((rightEnd (f i)).1 : K) - ((leftEnd (f i)).1 : K))⁻¹ =
    (n.factorial : K) := by
  rw [← Finset.sum_coe_sort (minFactorizations n)]
  have heq : ∀ f : {f // f ∈ minFactorizations n},
      ∏ i : Fin n, (((rightEnd (f.1 i)).1 : K) - ((leftEnd (f.1 i)).1 : K))⁻¹ =
        ∏ i : Fin n, (((cdaEquiv n f).2.hookLength i : K))⁻¹ := fun f ↦ by
    obtain ⟨_, _, _, hh⟩ := thm_kone f
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : (((cdaEquiv n f).2.hookLength i : ℤ) : K) =
        ((((rightEnd (f.1 i)).1 : ℤ) - ((leftEnd (f.1 i)).1 : ℤ) : ℤ) : K) :=
      congrArg Int.cast (hh i)
    push_cast at hi
    rw [← hi]
  simp_rw [heq]
  rw [(cdaEquiv n).sum_comp (fun F : RootedForestN n ↦ ∏ i : Fin n, (F.2.hookLength i : K)⁻¹)]
  exact (SimpleGraph.sum_rootedForest_prod_inv_hookLength (V := Fin n) (K := K)).trans
    (by rw [Fintype.card_fin])

/-- **Unlabelled Corollary (`Finset.range n` form)** (`kparking.tex:535–545`): For `1 ≤ k` and any
`n : ℕ` over a characteristic-zero field `K`,
`∑ f ∈ minKFactorizations k n, ∏ i, (a_i^k - a_i^0)⁻¹ = (∏ j ∈ range n, (j * k + 1)) / k ^ n`. -/
theorem cor_hook_diff_sum_range {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ f ∈ minKFactorizations k n,
      ∏ i : Fin n,
        (((cycleEntry k (f i) (Fin.last k)).1 : K) - ((cycleEntry k (f i) 0).1 : K))⁻¹ =
    (∏ j ∈ Finset.range n, ((j : K) * (k : K) + 1)) / (k : K) ^ n := by
  have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.sum_coe_sort (minKFactorizations k n)]
  have hterm : ∀ f : {f // f ∈ minKFactorizations k n},
      ∏ i : Fin n,
        (((cycleEntry k (f.1 i) (Fin.last k)).1 : K) - ((cycleEntry k (f.1 i) 0).1 : K))⁻¹ =
      ((k : K)⁻¹) ^ n *
        ∏ i : Fin n, (((jcdalEquiv hk f).isRootedForest.hookLength i : K))⁻¹ := fun f ↦ by
    obtain ⟨_, _, _, _, hh⟩ := thm_maintheorem hk f
    have hprod : ∀ i : Fin n,
        (((cycleEntry k (f.1 i) (Fin.last k)).1 : K) - ((cycleEntry k (f.1 i) 0).1 : K))⁻¹ =
          (k : K)⁻¹ * (((jcdalEquiv hk f).isRootedForest.hookLength i : K))⁻¹ := fun i ↦ by
      have hi : ((((cycleEntry k (f.1 i) (Fin.last k)).1 : ℤ) -
          ((cycleEntry k (f.1 i) 0).1 : ℤ) : ℤ) : K) =
          (((k : ℤ) * ((jcdalEquiv hk f).isRootedForest.hookLength i : ℤ) : ℤ) : K) :=
        congrArg Int.cast (hh i)
      push_cast at hi
      rw [hi, mul_inv]
    simp_rw [hprod]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hterm]
  rw [← Finset.mul_sum, (jcdalEquiv hk).sum_comp (fun D : RootedKForest k n ↦
    ∏ i : Fin n, (D.isRootedForest.hookLength i : K)⁻¹)]
  have hbase := sum_rootedKForest_of_base (R := K) k n
    (fun F ↦ ∏ i : Fin n, (F.2.hookLength i : K)⁻¹)
  change ((k : K)⁻¹) ^ n *
      ∑ D : RootedKForest k n,
        (fun F : SimpleGraph.RootedForest (Fin n) ↦
          ∏ i : Fin n, (F.2.hookLength i : K)⁻¹) ⟨(D.graph, D.roots), D.isRootedForest⟩ = _
  rw [hbase, Finset.mul_sum]
  have hpow : ∀ F : SimpleGraph.RootedForest (Fin n),
      ((k : K)⁻¹) ^ n * ((k : K) ^ (n - F.numComponents) *
        ∏ i : Fin n, (F.2.hookLength i : K)⁻¹) =
      ((k : K)⁻¹) ^ F.numComponents * ∏ i : Fin n, (F.2.hookLength i : K)⁻¹ := fun F ↦ by
    classical
    have hle : F.numComponents ≤ n := (card_nonRoot_eq_sub_numComponents F).1
    have hkn : ((k : K)⁻¹) ^ n =
        ((k : K)⁻¹) ^ (n - F.numComponents) * ((k : K)⁻¹) ^ F.numComponents := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hkn, ← mul_assoc, mul_assoc (((k : K)⁻¹) ^ (n - F.numComponents)),
      mul_comm (((k : K)⁻¹) ^ F.numComponents), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hk0,
      one_pow, one_mul]
  have hsum_eq :
      ∑ F : SimpleGraph.RootedForest (Fin n),
        ((k : K)⁻¹) ^ n * ((k : K) ^ (n - F.numComponents) *
          ∏ i : Fin n, (F.2.hookLength i : K)⁻¹) =
      ∑ F : SimpleGraph.RootedForest (Fin n),
        ((k : K)⁻¹) ^ F.numComponents * ∏ i : Fin n, (F.2.hookLength i : K)⁻¹ :=
    Finset.sum_congr rfl fun F _ ↦ hpow F
  rw [hsum_eq,
    SimpleGraph.sum_rootedForest_pow_numComponents_prod_inv_hookLength (V := Fin n) ((k : K)⁻¹),
    Fintype.card_fin]
  have hmul : (k : K) ^ n * ∏ j ∈ Finset.range n, ((k : K)⁻¹ + (j : K)) =
      ∏ j ∈ Finset.range n, ((j : K) * (k : K) + 1) := by
    have hkn : (k : K) ^ n = ∏ _j ∈ Finset.range n, (k : K) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hkn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_add, mul_inv_cancel₀ hk0]
    ring
  rw [eq_div_iff (pow_ne_zero n hk0), mul_comm, hmul]

/-- **Unlabelled Corollary** (`kparking.tex:535–545`): For `1 ≤ k` and `1 ≤ n` over a
characteristic-zero field `K`,
`∑ f ∈ minKFactorizations k n, ∏ i, (a_i^k - a_i^0)⁻¹ =
  (∏ j ∈ Ico 1 n, (j * k + 1)) / k ^ n`. -/
theorem cor_hook_diff_sum {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    ∑ f ∈ minKFactorizations k n,
      ∏ i : Fin n,
        (((cycleEntry k (f i) (Fin.last k)).1 : K) - ((cycleEntry k (f i) 0).1 : K))⁻¹ =
    (∏ j ∈ Finset.Ico 1 n, ((j : K) * (k : K) + 1)) / (k : K) ^ n := by
  rw [cor_hook_diff_sum_range hk n]
  congr 1
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.prod_insert (by simp)]
  simp

/-! ### 2. Stanley–Biane Bijection (`k = 1`) and Proposition 1.6 -/

/-- Left-endpoint tuple `(a_1, ..., a_n)` of a transposition sequence on `Fin (n + 1)`. -/
def leftTupleOne {n : ℕ} (f : Fin n → Equiv.Perm (Fin (n + 1))) : Fin n → ℕ :=
  fun j ↦ (leftEnd (f j)).1

/-- Definitional unfolding of `leftTupleOne`. -/
theorem leftTupleOne_def {n : ℕ} (f : Fin n → Equiv.Perm (Fin (n + 1))) :
    leftTupleOne f = fun j ↦ (leftEnd (f j)).1 := by rfl

/-- Coordinate evaluation of `leftTupleOne`. -/
@[simp, grind =]
theorem leftTupleOne_apply {n : ℕ} (f : Fin n → Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    leftTupleOne f j = (leftEnd (f j)).1 := by rfl

/-- Least-entry tuple `L(f) = (a_1^0, ..., a_n^0)` of a `(k + 1)`-cycle sequence on
`Fin (k * n + 1)` (`kparking.tex:582–585`). -/
def leftTuple (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) : Fin n → ℕ :=
  fun j ↦ (cycleEntry k (f j) 0).1

/-- Definitional unfolding of `leftTuple`. -/
theorem leftTuple_def (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) :
    leftTuple k f = fun j ↦ (cycleEntry k (f j) 0).1 := by rfl

/-- Coordinate evaluation of `leftTuple`. -/
@[simp, grind =]
theorem leftTuple_apply (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) (j : Fin n) :
    leftTuple k f j = (cycleEntry k (f j) 0).1 := by rfl

private lemma outerEmb_val_eq {N : ℕ} {a b : Fin (N + 1)} (hab : a < b)
    (k : Fin (N - (b.1 - a.1) + 1)) :
    (outerEmb a b hab k).1 = if k.1 < a.1 then k.1 else k.1 + (b.1 - a.1) := by
  let g : Fin (N - (b.1 - a.1) + 1) → Fin (N + 1) := fun j ↦
    if hj : j.1 < a.1 then ⟨j.1, by have := a.2; omega⟩
    else ⟨j.1 + (b.1 - a.1), by have := Fin.lt_def.mp hab; have := b.2; have := j.2; omega⟩
  have hg_sm : StrictMono g := fun i j hij ↦ by
    have hij' := Fin.lt_def.mp hij
    have hab' := Fin.lt_def.mp hab
    rw [Fin.lt_def]
    dsimp only [g]
    split_ifs with hi hj hj <;> dsimp <;> omega
  have hrange : Set.range (outerEmb a b hab) = Set.range g := by
    ext x
    rw [mem_range_outerEmb hab x, Set.mem_range]
    have hab' := Fin.lt_def.mp hab
    have hbN := b.2
    constructor
    · intro hnot
      rcases lt_or_ge x a with hxa | hax
      · have hxa' := Fin.lt_def.mp hxa
        refine ⟨⟨x.1, by omega⟩, Fin.ext ?_⟩
        simp only [g, hxa', ↓reduceDIte]
      · have hbx' := Fin.le_def.mp (not_lt.mp fun hxb ↦ hnot ⟨hax, hxb⟩)
        have hxN := x.2
        have hnot_lt : ¬ x.1 - (b.1 - a.1) < a.1 := by omega
        refine ⟨⟨x.1 - (b.1 - a.1), by omega⟩, Fin.ext ?_⟩
        simp only [g, hnot_lt, ↓reduceDIte]
        omega
    · rintro ⟨j, rfl⟩
      dsimp [g]; split_ifs with hj <;> simp only [Fin.le_def, Fin.lt_def] <;> omega
  have hmem₁ : ∀ j, g j ∈ Set.range (outerEmb a b hab) := fun j ↦ hrange.symm ▸ ⟨j, rfl⟩
  have hmem₂ : ∀ j, outerEmb a b hab j ∈ Set.range g := fun j ↦ hrange ▸ ⟨j, rfl⟩
  let φ : Fin (N - (b.1 - a.1) + 1) → Fin (N - (b.1 - a.1) + 1) := fun j ↦ (hmem₁ j).choose
  let ψ : Fin (N - (b.1 - a.1) + 1) → Fin (N - (b.1 - a.1) + 1) := fun j ↦ (hmem₂ j).choose
  have hφ : ∀ j, outerEmb a b hab (φ j) = g j := fun j ↦ (hmem₁ j).choose_spec
  have hψ : ∀ j, g (ψ j) = outerEmb a b hab j := fun j ↦ (hmem₂ j).choose_spec
  have hφ_sm : StrictMono φ := fun i j hij ↦
    (outerEmb_strictMono hab).lt_iff_lt.mp (by rw [hφ, hφ]; exact hg_sm hij)
  have hψ_sm : StrictMono ψ := fun i j hij ↦
    hg_sm.lt_iff_lt.mp (by rw [hψ, hψ]; exact outerEmb_strictMono hab hij)
  have hid_le : ∀ (f : Fin (N - (b.1 - a.1) + 1) → Fin (N - (b.1 - a.1) + 1)),
      StrictMono f → ∀ v, v ≤ f v := by
    intro f hf v
    rw [Fin.le_def]
    induction v using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ v ih =>
      have hlt := Fin.lt_def.mp (hf (Fin.castSucc_lt_succ (i := v)))
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢; omega
  have hψφ : ψ (φ k) = k := hg_sm.injective ((hψ (φ k)).trans (hφ k))
  have hφk : φ k = k := le_antisymm
    (by have h := hid_le ψ hψ_sm (φ k); rwa [hψφ] at h) (hid_le φ hφ_sm k)
  have heq_k : outerEmb a b hab k = g k := by rw [← hφ k, hφk]
  rw [heq_k]
  by_cases hk : k.1 < a.1 <;> simp only [g, hk, ↓reduceDIte, ↓reduceIte]

private lemma orderIso_fin_subtype_unique {d m : ℕ} {r : Fin m → Prop}
    (e₁ e₂ : Fin d ≃o {i : Fin m // r i}) : e₁ = e₂ := by
  let ψ : Fin d ≃o Fin d := e₁.trans e₂.symm
  have hle : ∀ (t : ℕ) (ht : t < d), t ≤ (ψ ⟨t, ht⟩).1 := by
    intro t; induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have hlt := Fin.lt_def.mp (ψ.strictMono
        (show (⟨t, Nat.lt_of_succ_lt ht⟩ : Fin d) < ⟨t + 1, ht⟩ from
          Fin.mk_lt_mk.mpr (Nat.lt_succ_self t)))
      have ih' := ih (Nat.lt_of_succ_lt ht)
      omega
  have hsum := Equiv.sum_comp ψ.toEquiv (fun v : Fin d ↦ v.1)
  refine DFunLike.ext e₁ e₂ fun k ↦ ?_
  have hk : ψ k = k := Fin.ext
    ((Finset.sum_eq_sum_iff_of_le (fun v _ ↦ hle v.1 v.2)).mp hsum.symm k
      (Finset.mem_univ k)).symm
  have hk' := congrArg e₂ hk
  simpa [ψ] using hk'

private lemma exists_minFactSplit {m : ℕ} (f : {f // f ∈ minFactorizations (m + 1)}) :
    ∃ (a b : Fin (m + 2)) (hab : a < b) (P : Fin m → Bool)
      (iso_in : Fin (b.1 - a.1 - 1) ≃o {i : Fin m // P i = true})
      (iso_out : Fin ((m + 1) - (b.1 - a.1)) ≃o {i : Fin m // P i = false})
      (g_in : {g // g ∈ minFactorizations (b.1 - a.1 - 1)})
      (g_out : {g // g ∈ minFactorizations ((m + 1) - (b.1 - a.1))}),
      a = leftEnd (f.1 (Fin.last m)) ∧
      b = rightEnd (f.1 (Fin.last m)) ∧
      f.1 (Fin.last m) = Equiv.swap a b ∧
      (∀ i : Fin m,
        P i = decide (a ≤ leftEnd (f.1 i.castSucc) ∧ leftEnd (f.1 i.castSucc) < b)) ∧
      (∀ k, innerEmb a b hab (leftEnd (g_in.1 k)) = leftEnd (f.1 (iso_in k).1.castSucc)) ∧
      (∀ k, outerEmb a b hab (leftEnd (g_out.1 k)) = leftEnd (f.1 (iso_out k).1.castSucc)) ∧
      (∀ k, liftPerm (innerEmb a b hab) (innerEmb_strictMono hab).injective (g_in.1 k) =
        f.1 (iso_in k).1.castSucc) ∧
      (∀ k, liftPerm (outerEmb a b hab) (outerEmb_strictMono hab).injective (g_out.1 k) =
        f.1 (iso_out k).1.castSucc) := by
  classical
  have hf' := isMinFactorization_iff.mp (mem_minFactorizations.mp f.2)
  let last := Fin.last m
  let a := leftEnd (f.1 last)
  let b := rightEnd (f.1 last)
  have hab : a < b := (hf'.1 last).leftEnd_lt_rightEnd
  have hlast_swap : f.1 last = Equiv.swap a b := ((hf'.1 last).swap_leftEnd_rightEnd).symm
  let g : Fin m → Equiv.Perm (Fin (m + 2)) := fun i ↦ f.1 i.castSucc
  have hg_prod : permProdLR g = Equiv.swap a b * fullCycle (m + 1) := by
    have hp := hf'.2
    rw [permProdLR_succ_right, hlast_swap] at hp
    calc
      permProdLR g = Equiv.swap a b * (Equiv.swap a b * permProdLR g) := by
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      _ = Equiv.swap a b * fullCycle (m + 1) := by rw [hp]
  let U : Set (Fin (m + 2)) := {x | a ≤ x ∧ x < b}
  let d₁ := b.1 - a.1 - 1
  let d₂ := (m + 1) - (b.1 - a.1)
  let emb₁ := innerEmb a b hab
  let emb₂ := outerEmb a b hab
  have hemb₁ := (innerEmb_strictMono hab).injective
  have hemb₂ := (outerEmb_strictMono hab).injective
  have horb_g : TauCeti.orbitCount (permProdLR g) + m = m + 2 := by
    rw [hg_prod]
    have hsc_rot : (fullCycle (m + 1)).SameCycle a b := by
      refine ⟨((b.1 - a.1 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast]
      have hiter : ∀ (t : ℕ) (ht : a.1 + t < m + 2),
          ((fullCycle (m + 1)) ^ t) a = ⟨a.1 + t, ht⟩ := by
        intro t; induction t with
        | zero => intro _; exact Fin.ext (by simp)
        | succ t iht =>
          intro ht
          rw [pow_succ', Equiv.Perm.mul_apply, iht (by omega),
            fullCycle_apply_lt _ (by dsimp; omega)]
          exact Fin.ext (by dsimp; omega)
      have hb_eq : (⟨a.1 + (b.1 - a.1), by have := b.2; omega⟩ : Fin (m + 2)) = b :=
        Fin.ext (by have := Fin.lt_def.mp hab; dsimp; omega)
      exact (hiter (b.1 - a.1) (by have := b.2; omega)).trans hb_eq
    rw [TauCeti.orbitCount_swap_mul_of_sameCycle hab.ne hsc_rot, fullCycle_def,
      TauCeti.orbitCount_finRotate (m + 2)]
    simp [Nat.add_comm]
  have hU_inv : ∀ z : Fin (m + 2), permProdLR g z ∈ U ↔ z ∈ U := by
    intro z
    rw [hg_prod, swap_mul_fullCycle_eq_liftPerm hab, Equiv.Perm.mul_apply]
    by_cases hz : z ∈ U
    · obtain ⟨k, rfl⟩ := (mem_range_innerEmb hab z).mpr hz
      have hnot : emb₁ k ∉ Set.range emb₂ := fun hk ↦ (mem_range_outerEmb hab _).mp hk hz
      rw [liftPerm_apply_of_notMem hemb₂ _ hnot, liftPerm_apply_emb hemb₁]
      exact iff_of_true ((mem_range_innerEmb hab _).mp ⟨_, rfl⟩) hz
    · obtain ⟨k, rfl⟩ := (mem_range_outerEmb hab z).mpr hz
      have hnot : ∀ j, emb₂ j ∉ Set.range emb₁ := fun j hj ↦
        (mem_range_outerEmb hab _).mp ⟨j, rfl⟩ ((mem_range_innerEmb hab _).mp hj)
      rw [liftPerm_apply_emb hemb₂, liftPerm_apply_of_notMem hemb₁ _ (hnot _)]
      exact iff_of_false ((mem_range_outerEmb hab _).mp ⟨_, rfl⟩) hz
  let L := (List.ofFn g).reverse
  have hL_prod : L.prod = permProdLR g := (permProdLR_def g).symm
  have hL_swap : ∀ τ ∈ L, τ.IsSwap := by
    intro τ hτ; rw [List.mem_reverse, List.mem_ofFn] at hτ; rcases hτ with ⟨i, rfl⟩
    exact isKPlusOneCycle_one_iff_isSwap.mp (hf'.1 i.castSucc)
  have hL_min : TauCeti.orbitCount L.prod + L.length = Nat.card (Fin (m + 2)) := by
    rw [hL_prod]; simp [L, horb_g]
  have hsame_side : ∀ i : Fin m, leftEnd (g i) ∈ U ↔ rightEnd (g i) ∈ U := by
    intro i
    have hgi_mem : g i ∈ L := by rw [List.mem_reverse, List.mem_ofFn]; exact ⟨i, rfl⟩
    have hU_inv' : ∀ z : Fin (m + 2), L.prod z ∈ U ↔ z ∈ U := by
      intro z; rw [hL_prod]; exact hU_inv z
    have hpres := isSwap_preserves_set_of_minimal_prod hL_swap hL_min hU_inv' (g i) hgi_mem
      (leftEnd (g i))
    have hgi_eq : g i (leftEnd (g i)) = rightEnd (g i) := by rw [leftEnd_def, rightEnd_def]
    rw [hgi_eq] at hpres
    exact hpres.symm
  let P : Fin m → Bool := fun i ↦
    decide (a ≤ leftEnd (f.1 i.castSucc) ∧ leftEnd (f.1 i.castSucc) < b)
  let l₁ : {i : Fin m // P i = true} → Fin (d₁ + 1) := fun i ↦
    ((mem_range_innerEmb hab _).mpr (of_decide_eq_true i.2)).choose
  let r₁ : {i : Fin m // P i = true} → Fin (d₁ + 1) := fun i ↦
    ((mem_range_innerEmb hab _).mpr ((hsame_side i.1).mp (of_decide_eq_true i.2))).choose
  have hl₁_spec : ∀ i, innerEmb a b hab (l₁ i) = leftEnd (g i.1) := fun i ↦
    ((mem_range_innerEmb hab _).mpr (of_decide_eq_true i.2)).choose_spec
  have hr₁_spec : ∀ i, innerEmb a b hab (r₁ i) = rightEnd (g i.1) := fun i ↦
    ((mem_range_innerEmb hab _).mpr ((hsame_side i.1).mp (of_decide_eq_true i.2))).choose_spec
  let l₂ : {i : Fin m // P i = false} → Fin (d₂ + 1) := fun i ↦
    ((mem_range_outerEmb hab _).mpr (of_decide_eq_false i.2)).choose
  let r₂ : {i : Fin m // P i = false} → Fin (d₂ + 1) := fun i ↦
    ((mem_range_outerEmb hab _).mpr (mt (hsame_side i.1).mpr (of_decide_eq_false i.2))).choose
  have hl₂_spec : ∀ i, outerEmb a b hab (l₂ i) = leftEnd (g i.1) := fun i ↦
    ((mem_range_outerEmb hab _).mpr (of_decide_eq_false i.2)).choose_spec
  have hr₂_spec : ∀ i, outerEmb a b hab (r₂ i) = rightEnd (g i.1) := fun i ↦
    ((mem_range_outerEmb hab _).mpr
      (mt (hsame_side i.1).mpr (of_decide_eq_false i.2))).choose_spec
  let g₁ : {i : Fin m // P i = true} → Equiv.Perm (Fin (d₁ + 1)) :=
    fun x ↦ Equiv.swap (l₁ x) (r₁ x)
  let g₂ : {i : Fin m // P i = false} → Equiv.Perm (Fin (d₂ + 1)) :=
    fun x ↦ Equiv.swap (l₂ x) (r₂ x)
  let m₁ := Fintype.card {i : Fin m // P i = true}
  let m₂ := Fintype.card {i : Fin m // P i = false}
  let iso₁₀ : Fin m₁ ≃o {i : Fin m // P i = true} := Fintype.orderIsoFinOfCardEq _ rfl
  let iso₂₀ : Fin m₂ ≃o {i : Fin m // P i = false} := Fintype.orderIsoFinOfCardEq _ rfl
  have hdisj : ∀ x y, emb₁ x ≠ emb₂ y := fun x y h ↦
    (mem_range_outerEmb hab (emb₁ x)).mp ⟨y, h.symm⟩
      ((mem_range_innerEmb hab _).mp ⟨x, rfl⟩)
  have hlift₁_raw : ∀ i (hi : P i = true),
      liftPerm emb₁ hemb₁ (g₁ ⟨i, hi⟩) = g i := fun i hi ↦ by
    dsimp [g₁]
    rw [liftPerm_swap hemb₁, hl₁_spec ⟨i, hi⟩, hr₁_spec ⟨i, hi⟩,
      (hf'.1 i.castSucc).swap_leftEnd_rightEnd]
  have hlift₂_raw : ∀ i (hi : P i = false),
      liftPerm emb₂ hemb₂ (g₂ ⟨i, hi⟩) = g i := fun i hi ↦ by
    dsimp [g₂]
    rw [liftPerm_swap hemb₂, hl₂_spec ⟨i, hi⟩, hr₂_spec ⟨i, hi⟩,
      (hf'.1 i.castSucc).swap_leftEnd_rightEnd]
  have hsplit := permProdLR_split_subtypes hemb₁ hemb₂ hdisj P g g₁ g₂
    (fun i hi ↦ (hlift₁_raw i hi).symm) (fun i hi ↦ (hlift₂_raw i hi).symm) iso₁₀ iso₂₀
  have hprod_eq : liftPerm (innerEmb a b hab) hemb₁ (permProdLR (g₁ ∘ iso₁₀)) *
      liftPerm (outerEmb a b hab) hemb₂ (permProdLR (g₂ ∘ iso₂₀)) =
      liftPerm (innerEmb a b hab) hemb₁ (fullCycle d₁) *
        liftPerm (outerEmb a b hab) hemb₂ (fullCycle d₂) := by
    rw [← hsplit, hg_prod, swap_mul_fullCycle_eq_liftPerm hab]
  have hprod₁ : permProdLR (g₁ ∘ iso₁₀) = fullCycle d₁ := by
    refine Equiv.Perm.ext fun k ↦ ?_
    have hk_not : innerEmb a b hab k ∉ Set.range (outerEmb a b hab) := fun hk ↦
      (mem_range_outerEmb hab _).mp hk ((mem_range_innerEmb hab _).mp ⟨k, rfl⟩)
    have h1 := congrArg (fun π : Equiv.Perm (Fin (m + 2)) ↦ π (innerEmb a b hab k)) hprod_eq
    simp only [Equiv.Perm.mul_apply, liftPerm_apply_of_notMem hemb₂ _ hk_not,
      liftPerm_apply_emb hemb₁] at h1
    exact hemb₁ h1
  have hprod₂ : permProdLR (g₂ ∘ iso₂₀) = fullCycle d₂ := by
    refine Equiv.Perm.ext fun k ↦ ?_
    have hnot₁ : ∀ j, outerEmb a b hab j ∉ Set.range (innerEmb a b hab) := fun j hj ↦
      (mem_range_outerEmb hab _).mp ⟨j, rfl⟩ ((mem_range_innerEmb hab _).mp hj)
    have h1 := congrArg (fun π : Equiv.Perm (Fin (m + 2)) ↦ π (outerEmb a b hab k)) hprod_eq
    simp only [Equiv.Perm.mul_apply, liftPerm_apply_emb hemb₂,
      liftPerm_apply_of_notMem hemb₁ _ (hnot₁ _)] at h1
    exact hemb₂ h1
  have hlt_l₁ : ∀ x, l₁ x < r₁ x := fun x ↦ (innerEmb_strictMono hab).lt_iff_lt.mp <| by
    rw [hl₁_spec, hr₁_spec]; exact (hf'.1 x.1.castSucc).leftEnd_lt_rightEnd
  have hlt_l₂ : ∀ x, l₂ x < r₂ x := fun x ↦ (outerEmb_strictMono hab).lt_iff_lt.mp <| by
    rw [hl₂_spec, hr₂_spec]; exact (hf'.1 x.1.castSucc).leftEnd_lt_rightEnd
  have hd₁_le : d₁ ≤ m₁ := by
    let L₁ : List (Equiv.Perm (Fin (d₁ + 1))) := (List.ofFn (g₁ ∘ iso₁₀)).reverse
    have hsw₁ : ∀ σ ∈ L₁, σ.IsSwap := by
      intro σ hσ; rw [List.mem_reverse, List.mem_ofFn] at hσ; rcases hσ with ⟨j, rfl⟩
      exact ⟨_, _, (hlt_l₁ (iso₁₀ j)).ne, rfl⟩
    have hb := TauCeti.card_le_orbitCount_add_length hsw₁
    have hpr : L₁.prod = fullCycle d₁ := (permProdLR_def (g₁ ∘ iso₁₀)).symm.trans hprod₁
    rw [hpr, fullCycle_def, TauCeti.orbitCount_finRotate (d₁ + 1)] at hb
    have hc : Nat.card (Fin (d₁ + 1)) = d₁ + 1 := Nat.card_fin (d₁ + 1)
    have hl : L₁.length = m₁ := by simp [L₁]
    have hne : d₁ + 1 ≠ 0 := Nat.succ_ne_zero d₁
    simp only [hc, hl, hne, ↓reduceIte] at hb; omega
  have hd₂_le : d₂ ≤ m₂ := by
    let L₂ : List (Equiv.Perm (Fin (d₂ + 1))) := (List.ofFn (g₂ ∘ iso₂₀)).reverse
    have hsw₂ : ∀ σ ∈ L₂, σ.IsSwap := by
      intro σ hσ; rw [List.mem_reverse, List.mem_ofFn] at hσ; rcases hσ with ⟨j, rfl⟩
      exact ⟨_, _, (hlt_l₂ (iso₂₀ j)).ne, rfl⟩
    have hb := TauCeti.card_le_orbitCount_add_length hsw₂
    have hpr : L₂.prod = fullCycle d₂ := (permProdLR_def (g₂ ∘ iso₂₀)).symm.trans hprod₂
    rw [hpr, fullCycle_def, TauCeti.orbitCount_finRotate (d₂ + 1)] at hb
    have hc : Nat.card (Fin (d₂ + 1)) = d₂ + 1 := Nat.card_fin (d₂ + 1)
    have hl : L₂.length = m₂ := by simp [L₂]
    have hne : d₂ + 1 ≠ 0 := Nat.succ_ne_zero d₂
    simp only [hc, hl, hne, ↓reduceIte] at hb; omega
  have hsum_m : m₁ + m₂ = m := by
    have := Fintype.card_congr (Equiv.sumCompl (fun i : Fin m ↦ P i = true))
    simp only [Fintype.card_sum, Fintype.card_fin, Bool.not_eq_true] at this
    exact this
  have hsum_d : d₁ + d₂ = m := by
    have := Fin.lt_def.mp hab; have := b.2; dsimp [d₁, d₂]; omega
  have hm₁_eq : m₁ = d₁ := by omega
  have hm₂_eq : m₂ = d₂ := by omega
  let iso₁ : Fin d₁ ≃o {i : Fin m // P i = true} := Fintype.orderIsoFinOfCardEq _ hm₁_eq
  let iso₂ : Fin d₂ ≃o {i : Fin m // P i = false} := Fintype.orderIsoFinOfCardEq _ hm₂_eq
  have hiso₁_eq : iso₁ = (Fin.castOrderIso hm₁_eq.symm).trans iso₁₀ :=
    orderIso_fin_subtype_unique _ _
  have hiso₂_eq : iso₂ = (Fin.castOrderIso hm₂_eq.symm).trans iso₂₀ :=
    orderIso_fin_subtype_unique _ _
  have hcast_prod : ∀ {α : Type} {p q : ℕ} (hpq : p = q) (h : Fin q → Equiv.Perm α),
      permProdLR (h ∘ Fin.castOrderIso hpq) = permProdLR h := by
    rintro α p _ rfl _; rfl
  have hmin₁ : IsMinFactorization d₁ (g₁ ∘ iso₁) := isMinFactorization_iff.mpr <| by
    refine ⟨fun j ↦ isKPlusOneCycle_one_swap (hlt_l₁ (iso₁ j)), ?_⟩
    rw [hiso₁_eq]
    exact (hcast_prod hm₁_eq.symm (g₁ ∘ iso₁₀)).trans hprod₁
  have hmin₂ : IsMinFactorization d₂ (g₂ ∘ iso₂) := isMinFactorization_iff.mpr <| by
    refine ⟨fun j ↦ isKPlusOneCycle_one_swap (hlt_l₂ (iso₂ j)), ?_⟩
    rw [hiso₂_eq]
    exact (hcast_prod hm₂_eq.symm (g₂ ∘ iso₂₀)).trans hprod₂
  exact ⟨a, b, hab, P, iso₁, iso₂,
    ⟨g₁ ∘ iso₁, mem_minFactorizations.mpr hmin₁⟩,
    ⟨g₂ ∘ iso₂, mem_minFactorizations.mpr hmin₂⟩,
    rfl, rfl, hlast_swap, fun _ ↦ rfl,
    fun k ↦ by
      dsimp only [Function.comp_apply, g₁]
      rw [leftEnd_swap_of_lt (hlt_l₁ (iso₁ k)), hl₁_spec],
    fun k ↦ by
      dsimp only [Function.comp_apply, g₂]
      rw [leftEnd_swap_of_lt (hlt_l₂ (iso₂ k)), hl₂_spec],
    fun k ↦ hlift₁_raw (iso₁ k).1 (iso₁ k).2,
    fun k ↦ hlift₂_raw (iso₂ k).1 (iso₂ k).2⟩

private lemma card_filter_minFactSplit {m : ℕ} (f : {f // f ∈ minFactorizations (m + 1)})
    {a b : Fin (m + 2)} (hab : a < b) (ha_eq : a = leftEnd (f.1 (Fin.last m)))
    {P : Fin m → Bool} (iso_in : Fin (b.1 - a.1 - 1) ≃o {i : Fin m // P i = true})
    (iso_out : Fin ((m + 1) - (b.1 - a.1)) ≃o {i : Fin m // P i = false})
    (g_in : {g // g ∈ minFactorizations (b.1 - a.1 - 1)})
    (g_out : {g // g ∈ minFactorizations ((m + 1) - (b.1 - a.1))})
    (hle_in : ∀ k, innerEmb a b hab (leftEnd (g_in.1 k)) = leftEnd (f.1 (iso_in k).1.castSucc))
    (hle_out : ∀ k, outerEmb a b hab (leftEnd (g_out.1 k)) = leftEnd (f.1 (iso_out k).1.castSucc))
    (q : ℕ → Prop) [DecidablePred q] :
    (Finset.univ.filter fun j : Fin (m + 1) ↦ q (leftTupleOne f.1 j)).card =
      (if q a.1 then 1 else 0) +
        (Finset.univ.filter fun k : Fin (b.1 - a.1 - 1) ↦
          q (a.1 + leftTupleOne g_in.1 k)).card +
        (Finset.univ.filter fun k : Fin ((m + 1) - (b.1 - a.1)) ↦
          q (outerEmb a b hab (leftEnd (g_out.1 k))).1).card := by
  let φ : Fin (m + 1) → ℕ := fun j ↦ if q (leftTupleOne f.1 j) then 1 else 0
  have hcard_eq : ∀ {α : Type} [Fintype α] (r : α → Prop) (inst : DecidablePred r),
      (@Finset.filter α r inst Finset.univ).card = ∑ x : α, @ite _ (r x) (inst x) 1 0 := by
    intro α _ r inst
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  rw [hcard_eq, hcard_eq, hcard_eq]
  change ∑ j : Fin (m + 1), φ j = _
  rw [Fin.sum_univ_castSucc]
  have hlast : φ (Fin.last m) = if q a.1 then 1 else 0 := by
    dsimp [φ]; rw [leftTupleOne_apply, ← ha_eq]
  have hearly : ∑ i : Fin m, φ i.castSucc =
      (∑ x : {i : Fin m // P i = true}, φ x.1.castSucc) +
        (∑ x : {i : Fin m // P i = false}, φ x.1.castSucc) := by
    classical
    let e_compl : {i : Fin m // P i = true} ⊕ {i : Fin m // P i = false} ≃ Fin m :=
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.subtypeEquivRight fun i ↦ iff_of_eq (Bool.not_eq_true (P i)).symm)).trans
        (Equiv.sumCompl (fun i : Fin m ↦ P i = true))
    have := e_compl.sum_comp (fun i : Fin m ↦ φ i.castSucc)
    simpa [Fintype.sum_sum_type, e_compl] using this.symm
  have hinner : ∑ x : {i : Fin m // P i = true}, φ x.1.castSucc =
      ∑ k : Fin (b.1 - a.1 - 1),
        (if q (a.1 + leftTupleOne g_in.1 k) then 1 else 0) := by
    rw [← iso_in.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [φ]
    have hlk := congrArg Fin.val (hle_in k)
    rw [innerEmb_val] at hlk
    change (if q (leftEnd (f.1 (iso_in k).1.castSucc)).1 then 1 else 0) = _
    rw [← hlk, leftTupleOne_apply]
  have houter : ∑ x : {i : Fin m // P i = false}, φ x.1.castSucc =
      ∑ k : Fin ((m + 1) - (b.1 - a.1)),
        (if q (outerEmb a b hab (leftEnd (g_out.1 k))).1 then 1 else 0) := by
    rw [← iso_out.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [φ]
    have hlk := congrArg Fin.val (hle_out k)
    change (if q (leftEnd (f.1 (iso_out k).1.castSucc)).1 then 1 else 0) = _
    rw [← hlk]
  rw [hlast, hearly, hinner, houter]
  omega

private lemma stanley_biane_ind : ∀ n : ℕ,
    (∀ f : {f // f ∈ minFactorizations n},
      Combinatorics.IsKParkingFunction 1 (leftTupleOne f.1)) ∧
      Function.Injective (fun f : {f // f ∈ minFactorizations n} ↦ leftTupleOne f.1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      exact ⟨fun _ ↦ Combinatorics.isKParkingFunction_iff.mpr fun i ↦ i.elim0,
        fun _ _ _ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
    | succ m =>
      have hpf_step : ∀ f : {f // f ∈ minFactorizations (m + 1)},
          Combinatorics.IsKParkingFunction 1 (leftTupleOne f.1) := fun f ↦ by
        obtain ⟨a, b, hab, P, iso_in, iso_out, g_in, g_out, ha_eq, _, _, _,
          hle_in, hle_out, _, _⟩ := exists_minFactSplit f
        have hd₁_lt : b.1 - a.1 - 1 < m + 1 := by have := b.2; omega
        have hd₂_lt : (m + 1) - (b.1 - a.1) < m + 1 := by have := Fin.lt_def.mp hab; omega
        have hpf₁ := (Combinatorics.isKParkingFunction_iff_mul_card_lt Nat.one_pos _).mp
          ((ih _ hd₁_lt).1 g_in)
        have hpf₂ := (Combinatorics.isKParkingFunction_iff_mul_card_lt Nat.one_pos _).mp
          ((ih _ hd₂_lt).1 g_out)
        rw [Combinatorics.isKParkingFunction_iff_mul_card_lt Nat.one_pos]
        intro t ht1 htm
        rw [one_mul] at htm ⊢
        rw [card_filter_minFactSplit f hab ha_eq iso_in iso_out g_in g_out hle_in hle_out (· < t)]
        have hab_val := Fin.lt_def.mp hab
        have hb_bound := b.2
        have ha_le_d₂ : a.1 ≤ (m + 1) - (b.1 - a.1) := by omega
        have hinner_lt_b : ∀ k : Fin (b.1 - a.1 - 1),
            a.1 + leftTupleOne g_in.1 k < b.1 := fun k ↦ by
          have hmem : innerEmb a b hab (leftEnd (g_in.1 k)) ∈
              Set.range (innerEmb a b hab) := ⟨_, rfl⟩
          have hlt := ((mem_range_innerEmb hab _).mp hmem).2
          simpa [innerEmb_val, leftTupleOne_apply] using Fin.lt_def.mp hlt
        rcases le_or_gt t a.1 with hta | hat
        · -- Case 1: `1 ≤ t ≤ a.1`
          have hc₂ : t ≤ (Finset.univ.filter fun k : Fin ((m + 1) - (b.1 - a.1)) ↦
              (outerEmb a b hab (leftEnd (g_out.1 k))).1 < t).card := by
            have h1 := hpf₂ t ht1 (by omega)
            rw [one_mul] at h1
            refine h1.trans (Finset.card_le_card fun k hk ↦ ?_)
            have hkt : leftTupleOne g_out.1 k < t := (Finset.mem_filter.mp hk).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [outerEmb_val_eq hab, ← leftTupleOne_apply,
              ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le hkt hta) h]
            exact hkt
          omega
        · -- Now `a.1 < t`, so the `last` term contributes `1` and `g_out` contributes `≥ a.1`
          have hlast_one : (if a.1 < t then 1 else 0) = 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd hat h
          have hc₂_a : a.1 ≤ (Finset.univ.filter fun k : Fin ((m + 1) - (b.1 - a.1)) ↦
              (outerEmb a b hab (leftEnd (g_out.1 k))).1 < t).card := by
            rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos
            · omega
            · have h1 := hpf₂ a.1 hapos (by omega)
              rw [one_mul] at h1
              refine h1.trans (Finset.card_le_card fun k hk ↦ ?_)
              have hka : leftTupleOne g_out.1 k < a.1 := (Finset.mem_filter.mp hk).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [outerEmb_val_eq hab, ← leftTupleOne_apply,
                ite_eq_left_iff.mpr fun h ↦ absurd hka h]
              exact lt_trans hka hat
          rcases lt_trichotomy t b.1 with htb | rfl | hbt
          · -- Case 2a: `a.1 < t < b.1`
            have h1 := hpf₁ (t - a.1) (by omega) (by omega)
            rw [one_mul] at h1
            have hc₁ : t - a.1 ≤ (Finset.univ.filter fun k : Fin (b.1 - a.1 - 1) ↦
                a.1 + leftTupleOne g_in.1 k < t).card :=
              h1.trans (Finset.card_le_card fun k hk ↦ by
                have hks := (Finset.mem_filter.mp hk).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
            omega
          · -- Case 2b: `t = b.1`
            have hc₁_all : (Finset.univ.filter fun k : Fin (b.1 - a.1 - 1) ↦
                a.1 + leftTupleOne g_in.1 k < b.1).card = b.1 - a.1 - 1 := by
              have huniv : (Finset.univ.filter fun k : Fin (b.1 - a.1 - 1) ↦
                  a.1 + leftTupleOne g_in.1 k < b.1) = Finset.univ :=
                Finset.eq_univ_iff_forall.mpr fun k ↦
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinner_lt_b k⟩
              rw [huniv, Finset.card_univ, Fintype.card_fin]
            omega
          · -- Case 3: `b.1 < t ≤ m + 1`
            have hc₁_all : (Finset.univ.filter fun k : Fin (b.1 - a.1 - 1) ↦
                a.1 + leftTupleOne g_in.1 k < t).card = b.1 - a.1 - 1 := by
              have huniv : (Finset.univ.filter fun k : Fin (b.1 - a.1 - 1) ↦
                  a.1 + leftTupleOne g_in.1 k < t) = Finset.univ :=
                Finset.eq_univ_iff_forall.mpr fun k ↦
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (hinner_lt_b k) hbt⟩
              rw [huniv, Finset.card_univ, Fintype.card_fin]
            have h1 := hpf₂ (t - (b.1 - a.1)) (by omega) (by omega)
            rw [one_mul] at h1
            have hc₂_s : t - (b.1 - a.1) ≤
                (Finset.univ.filter fun k : Fin ((m + 1) - (b.1 - a.1)) ↦
                  (outerEmb a b hab (leftEnd (g_out.1 k))).1 < t).card :=
              h1.trans (Finset.card_le_card fun k hk ↦ by
                have hks : leftTupleOne g_out.1 k < t - (b.1 - a.1) :=
                  (Finset.mem_filter.mp hk).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [outerEmb_val_eq hab]
                change (if leftTupleOne g_out.1 k < a.1 then leftTupleOne g_out.1 k
                  else leftTupleOne g_out.1 k + (b.1 - a.1)) < t
                split_ifs <;> omega)
            omega
      refine ⟨hpf_step, fun f₁ f₂ heq ↦ ?_⟩
      dsimp only at heq
      -- Auxiliary count of early entries in `[a, c)` for `a < c ≤ b`
      have hearly_count : ∀ (f : {f // f ∈ minFactorizations (m + 1)}) (c : ℕ),
          (leftEnd (f.1 (Fin.last m))).1 < c → c ≤ (rightEnd (f.1 (Fin.last m))).1 →
          (c < (rightEnd (f.1 (Fin.last m))).1 →
            c - (leftEnd (f.1 (Fin.last m))).1 ≤ (Finset.univ.filter fun i : Fin m ↦
              (leftEnd (f.1 (Fin.last m))).1 ≤ leftTupleOne f.1 i.castSucc ∧
                leftTupleOne f.1 i.castSucc < c).card) ∧
          (c = (rightEnd (f.1 (Fin.last m))).1 →
            (Finset.univ.filter fun i : Fin m ↦
              (leftEnd (f.1 (Fin.last m))).1 ≤ leftTupleOne f.1 i.castSucc ∧
                leftTupleOne f.1 i.castSucc < c).card =
              (rightEnd (f.1 (Fin.last m))).1 - (leftEnd (f.1 (Fin.last m))).1 - 1) := by
        intro f c hac hcb
        obtain ⟨a, b, hab, P, iso_in, iso_out, g_in, g_out, ha_eq, hb_eq, _, _,
          hle_in, hle_out, _, _⟩ := exists_minFactSplit f
        rw [← ha_eq] at hac ⊢
        rw [← hb_eq] at hcb ⊢
        have htot := card_filter_minFactSplit f hab ha_eq iso_in iso_out g_in g_out
          hle_in hle_out (fun v ↦ a.1 ≤ v ∧ v < c)
        have hlast_one : (if a.1 ≤ a.1 ∧ a.1 < c then 1 else 0) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, hac⟩ h
        have hout_zero : (Finset.univ.filter fun k : Fin ((m + 1) - (b.1 - a.1)) ↦
            a.1 ≤ (outerEmb a b hab (leftEnd (g_out.1 k))).1 ∧
              (outerEmb a b hab (leftEnd (g_out.1 k))).1 < c).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _ ⟨h1, h2⟩
          have hnot := (mem_range_outerEmb hab
            (outerEmb a b hab (leftEnd (g_out.1 k)))).mp ⟨_, rfl⟩
          exact hnot ⟨Fin.le_def.mpr h1, Fin.lt_def.mpr (lt_of_lt_of_le h2 hcb)⟩
        have hcast_split : (Finset.univ.filter fun j : Fin (m + 1) ↦
              a.1 ≤ leftTupleOne f.1 j ∧ leftTupleOne f.1 j < c).card =
            (Finset.univ.filter fun i : Fin m ↦
              a.1 ≤ leftTupleOne f.1 i.castSucc ∧ leftTupleOne f.1 i.castSucc < c).card + 1 := by
          have h1 : ∀ {α : Type} [Fintype α] (r : α → Prop) (inst : DecidablePred r),
              (@Finset.filter α r inst Finset.univ).card =
                ∑ x : α, @ite _ (r x) (inst x) 1 0 := by
            intro α _ r inst
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          rw [h1, h1, Fin.sum_univ_castSucc]
          have hl : (if a.1 ≤ leftTupleOne f.1 (Fin.last m) ∧
              leftTupleOne f.1 (Fin.last m) < c then 1 else 0) = 1 := by
            rw [leftTupleOne_apply, ← ha_eq]; exact hlast_one
          rw [hl]
        rw [hcast_split, hlast_one, hout_zero, add_zero] at htot
        have hearly_eq : (Finset.univ.filter fun i : Fin m ↦
              a.1 ≤ leftTupleOne f.1 i.castSucc ∧ leftTupleOne f.1 i.castSucc < c).card =
            (Finset.univ.filter fun k : Fin (b.1 - a.1 - 1) ↦
              a.1 ≤ a.1 + leftTupleOne g_in.1 k ∧
                a.1 + leftTupleOne g_in.1 k < c).card := by omega
        rw [hearly_eq]
        have hd₁_lt : b.1 - a.1 - 1 < m + 1 := by have := b.2; omega
        have hpf₁ := (Combinatorics.isKParkingFunction_iff_mul_card_lt Nat.one_pos _).mp
          ((ih _ hd₁_lt).1 g_in)
        refine ⟨fun hlt_cb ↦ ?_, fun heq_cb ↦ ?_⟩
        · have h1 := hpf₁ (c - a.1) (by omega) (by omega)
          rw [one_mul] at h1
          exact h1.trans (Finset.card_le_card fun k hk ↦ by
            have hks := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        · subst heq_cb
          have huniv : (Finset.univ.filter fun k : Fin (b.1 - a.1 - 1) ↦
              a.1 ≤ a.1 + leftTupleOne g_in.1 k ∧
                a.1 + leftTupleOne g_in.1 k < b.1) = Finset.univ :=
            Finset.eq_univ_iff_forall.mpr fun k ↦ by
              have hmem : innerEmb a b hab (leftEnd (g_in.1 k)) ∈
                  Set.range (innerEmb a b hab) := ⟨_, rfl⟩
              have hlt := Fin.lt_def.mp ((mem_range_innerEmb hab _).mp hmem).2
              rw [innerEmb_val, ← leftTupleOne_apply] at hlt
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, hlt⟩
          rw [huniv, Finset.card_univ, Fintype.card_fin]
      obtain ⟨a, b, hab₁, P₁, iso_in₁, iso_out₁, g_in₁, g_out₁, ha₁, hb₁, hlast₁, hP₁,
        hle_in₁, hle_out₁, hlift_in₁, hlift_out₁⟩ := exists_minFactSplit f₁
      obtain ⟨a₂, b₂, hab₂, P₂, iso_in₂, iso_out₂, g_in₂, g_out₂, ha₂, hb₂, hlast₂, hP₂,
        hle_in₂, hle_out₂, hlift_in₂, hlift_out₂⟩ := exists_minFactSplit f₂
      have ha_eq : a = a₂ := Fin.ext <| by
        rw [ha₁, ha₂, ← leftTupleOne_apply, ← leftTupleOne_apply, heq]
      subst ha_eq
      have hb_eq : b = b₂ := by
        rcases lt_trichotomy b b₂ with hlt | heq_b | hgt
        · exfalso
          have h1 := (hearly_count f₁ b.1 (ha₁ ▸ Fin.lt_def.mp hab₁)
            (hb₁ ▸ le_rfl)).2 (congrArg Fin.val hb₁)
          have h2 := (hearly_count f₂ b.1 (ha₂ ▸ Fin.lt_def.mp hab₁)
            (hb₂ ▸ (Fin.lt_def.mp hlt).le)).1 (hb₂ ▸ Fin.lt_def.mp hlt)
          rw [← ha₁, ← hb₁] at h1
          rw [← ha₂, ← heq] at h2
          have := Fin.lt_def.mp hab₁
          omega
        · exact heq_b
        · exfalso
          have h1 := (hearly_count f₂ b₂.1 (ha₂ ▸ Fin.lt_def.mp hab₂)
            (hb₂ ▸ le_rfl)).2 (congrArg Fin.val hb₂)
          have h2 := (hearly_count f₁ b₂.1 (ha₁ ▸ Fin.lt_def.mp hab₂)
            (hb₁ ▸ (Fin.lt_def.mp hgt).le)).1 (hb₁ ▸ Fin.lt_def.mp hgt)
          rw [← ha₂, ← hb₂] at h1
          rw [← ha₁, heq] at h2
          have := Fin.lt_def.mp hab₂
          omega
      subst hb_eq
      have hP_eq : P₁ = P₂ := funext fun i ↦ by
        rw [hP₁, hP₂]
        have hi := congrFun heq i.castSucc
        simp only [leftTupleOne_apply] at hi
        have hl_eq : leftEnd (f₁.1 i.castSucc) = leftEnd (f₂.1 i.castSucc) := Fin.ext hi
        rw [hl_eq]
      subst hP_eq
      have hiso_in_eq : iso_in₁ = iso_in₂ := orderIso_fin_subtype_unique _ _
      have hiso_out_eq : iso_out₁ = iso_out₂ := orderIso_fin_subtype_unique _ _
      subst hiso_in_eq hiso_out_eq
      have hd₁_lt : b.1 - a.1 - 1 < m + 1 := by have := b.2; omega
      have hd₂_lt : (m + 1) - (b.1 - a.1) < m + 1 := by have := Fin.lt_def.mp hab₁; omega
      have hgin_eq : g_in₁ = g_in₂ := (ih _ hd₁_lt).2 <| funext fun k ↦ by
        have h1 := hle_in₁ k
        have h2 := hle_in₂ k
        have hi : leftEnd (f₁.1 (iso_in₁ k).1.castSucc) = leftEnd (f₂.1 (iso_in₁ k).1.castSucc) :=
          Fin.ext (congrFun heq (iso_in₁ k).1.castSucc)
        rw [hi] at h1
        exact congrArg Fin.val ((innerEmb_strictMono hab₁).injective (h1.trans h2.symm))
      have hgout_eq : g_out₁ = g_out₂ := (ih _ hd₂_lt).2 <| funext fun k ↦ by
        have h1 := hle_out₁ k
        have h2 := hle_out₂ k
        have hi : leftEnd (f₁.1 (iso_out₁ k).1.castSucc) =
            leftEnd (f₂.1 (iso_out₁ k).1.castSucc) :=
          Fin.ext (congrFun heq (iso_out₁ k).1.castSucc)
        rw [hi] at h1
        exact congrArg Fin.val ((outerEmb_strictMono hab₁).injective (h1.trans h2.symm))
      subst hgin_eq hgout_eq
      refine Subtype.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => exact hlast₁.trans hlast₂.symm
      | cast i =>
        cases hPi : P₁ i with
        | true =>
          let k := iso_in₁.symm ⟨i, hPi⟩
          have hk : (iso_in₁ k).1 = i := congrArg Subtype.val (iso_in₁.apply_symm_apply ⟨i, hPi⟩)
          rw [← hk, ← hlift_in₁ k, ← hlift_in₂ k]
        | false =>
          let k := iso_out₁.symm ⟨i, hPi⟩
          have hk : (iso_out₁ k).1 = i := congrArg Subtype.val (iso_out₁.apply_symm_apply ⟨i, hPi⟩)
          rw [← hk, ← hlift_out₁ k, ← hlift_out₂ k]

/-- For every `f ∈ minFactorizations n`, `leftTupleOne f.1` is a `1`-parking function. -/
theorem isKParkingFunction_one_leftTupleOne {n : ℕ} (f : {f // f ∈ minFactorizations n}) :
    Combinatorics.IsKParkingFunction 1 (leftTupleOne f.1) :=
  (stanley_biane_ind n).1 f

/-- `leftTupleOne` is injective on `minFactorizations n`. -/
theorem leftTupleOne_injective (n : ℕ) :
    Function.Injective (fun f : {f // f ∈ minFactorizations n} ↦ leftTupleOne f.1) :=
  (stanley_biane_ind n).2

/-- **Stanley–Biane bijection** (`\mathsc{sb} : \mathcal{F}_n \simeq \mathcal{P}_n`,
`kparking.tex:595–597`): sending a minimal transposition factorization `f ∈ minFactorizations n` to
its tuple of smaller transposed entries `leftTupleOne f.1` is a bijection onto
`Combinatorics.kParkingFunctions 1 n`. -/
noncomputable def stanleyBianeEquiv (n : ℕ) :
    {f // f ∈ minFactorizations n} ≃ {p // p ∈ Combinatorics.kParkingFunctions 1 n} := by
  let toP : {f // f ∈ minFactorizations n} → {p // p ∈ Combinatorics.kParkingFunctions 1 n} :=
    fun f ↦ ⟨leftTupleOne f.1, Combinatorics.mem_kParkingFunctions.mpr
      (isKParkingFunction_one_leftTupleOne f)⟩
  have hinj : Function.Injective toP := fun f₁ f₂ h ↦
    leftTupleOne_injective n (congrArg Subtype.val h)
  have hcard : Fintype.card {f // f ∈ minFactorizations n} =
      Fintype.card {p // p ∈ Combinatorics.kParkingFunctions 1 n} := by
    rw [Fintype.card_coe, Fintype.card_coe]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [card_minFactorizations_zero, Combinatorics.card_kParkingFunctions_zero]
    · have _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
      rw [card_minFactorizations n hn, Combinatorics.card_kParkingFunctions 1 n, one_mul]
  exact Equiv.ofBijective toP ((Fintype.bijective_iff_injective_and_card toP).mpr ⟨hinj, hcard⟩)

/-- Forward evaluation of `stanleyBianeEquiv n`. -/
@[simp, grind =]
theorem stanleyBianeEquiv_apply_coe {n : ℕ} (f : {f // f ∈ minFactorizations n}) :
    (stanleyBianeEquiv n f).1 = leftTupleOne f.1 := by
  unfold stanleyBianeEquiv
  rfl

/-- Compatibility of `lowerDecomp` and `Combinatorics.expandKParking` (`kparking.tex:600–608`):
`\mathsc{sb}(\brkmap(f)) = \expfuncmap(L(f))`. -/
theorem leftTupleOne_lowerDecomp {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) :
    leftTupleOne (lowerDecomp k f.1) = Combinatorics.expandKParking k (leftTuple k f.1) := by
  funext idx
  let x := ofLex ((blockVertex k n).symm idx)
  have hidx : blockVertex k n (toLex (x.1, x.2)) = idx := by
    change blockVertex k n (toLex (ofLex ((blockVertex k n).symm idx))) = idx
    simp
  conv_lhs => rw [← hidx, leftTupleOne_apply, leftEnd_lowerDecomp_blockVertex]
  rw [Combinatorics.expandKParking_apply, leftTuple_apply]
  exact congrArg (fun j ↦ (cycleEntry k (f.1 j) 0).1) (Fin.ext (blockVertex_symm_fst k n idx))

/-- For `1 ≤ k` and every `f ∈ minKFactorizations k n`, `leftTuple k f.1` is a Fuss–Catalan
`k`-parking function (`kparking.tex:607–608`). -/
theorem isKParkingFunction_leftTuple {k n : ℕ} (hk : 1 ≤ k)
    (f : {f // f ∈ minKFactorizations k n}) :
    Combinatorics.IsKParkingFunction k (leftTuple k f.1) := by
  rw [← Combinatorics.isKParkingFunction_one_expandKParking_iff hk, ← leftTupleOne_lowerDecomp f,
    ← lowerDecompFact_coe]
  exact isKParkingFunction_one_leftTupleOne (lowerDecompFact f)

/-- `leftTuple k` is injective on `minKFactorizations k n` for `1 ≤ k` (`kparking.tex:607–608`). -/
theorem leftTuple_injective {k n : ℕ} (_hk : 1 ≤ k) :
    Function.Injective (fun f : {f // f ∈ minKFactorizations k n} ↦ leftTuple k f.1) := by
  intro f₁ f₂ heq
  dsimp only at heq
  have hlow : leftTupleOne (lowerDecompFact f₁).1 = leftTupleOne (lowerDecompFact f₂).1 := by
    rw [lowerDecompFact_coe, lowerDecompFact_coe, leftTupleOne_lowerDecomp,
      leftTupleOne_lowerDecomp, heq]
  have hf_eq : lowerDecompFact f₁ = lowerDecompFact f₂ := leftTupleOne_injective (k * n) hlow
  have hld : lowerDecomp k f₁.1 = lowerDecomp k f₂.1 := by
    rw [← lowerDecompFact_coe, ← lowerDecompFact_coe, hf_eq]
  exact lowerDecomp_injective k n hld

/-- **Proposition 1.6 (bijection)** (`\label{thm:factstopark}`, `kparking.tex:581–588`): For `1 ≤ k`
and any `n : ℕ`, `L(f) = leftTuple k f.1` defines an explicit bijection from
`minKFactorizations k n` onto `Combinatorics.kParkingFunctions k n`. -/
noncomputable def factToParkEquiv {k n : ℕ} (hk : 1 ≤ k) :
    {f // f ∈ minKFactorizations k n} ≃ {p // p ∈ Combinatorics.kParkingFunctions k n} := by
  let toP : {f // f ∈ minKFactorizations k n} → {p // p ∈ Combinatorics.kParkingFunctions k n} :=
    fun f ↦ ⟨leftTuple k f.1, Combinatorics.mem_kParkingFunctions.mpr
      (isKParkingFunction_leftTuple hk f)⟩
  have hinj : Function.Injective toP := fun f₁ f₂ h ↦
    leftTuple_injective hk (congrArg Subtype.val h)
  have hcard : Fintype.card {f // f ∈ minKFactorizations k n} =
      Fintype.card {p // p ∈ Combinatorics.kParkingFunctions k n} := by
    rw [Fintype.card_coe, Fintype.card_coe]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨f₀, hf₀⟩ := minKFactorizations_nonempty k 0 hk
      have hmin0 : minKFactorizations k 0 = {f₀} := by
        ext g
        exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim g f₀),
          fun hg ↦ Finset.mem_singleton.mp hg ▸ hf₀⟩
      rw [hmin0, Finset.card_singleton, Combinatorics.card_kParkingFunctions_zero]
    · have _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
      rw [card_minKFactorizations k n hk hn, Combinatorics.card_kParkingFunctions k n]
  exact Equiv.ofBijective toP ((Fintype.bijective_iff_injective_and_card toP).mpr ⟨hinj, hcard⟩)

/-- Forward evaluation of `factToParkEquiv hk`. -/
@[simp, grind =]
theorem factToParkEquiv_apply_coe {k n : ℕ} (hk : 1 ≤ k)
    (f : {f // f ∈ minKFactorizations k n}) :
    (factToParkEquiv hk f).1 = leftTuple k f.1 := by
  unfold factToParkEquiv
  rfl

/-- **Proposition 1.6** (`\label{thm:factstopark}`, `kparking.tex:581–588`): For `1 ≤ k` and every
`f ∈ minKFactorizations k n`, `factToParkEquiv hk f` equals `(a_1^0, ..., a_n^0)` in
`Combinatorics.kParkingFunctions k n` and satisfies `area_k(f) = k · disp_k(L(f))`. -/
theorem prop_factstopark {k n : ℕ} (hk : 1 ≤ k) (f : {f // f ∈ minKFactorizations k n}) :
    (factToParkEquiv hk f).1 = leftTuple k f.1 ∧
      areaK k f.1 = (k : ℤ) * Combinatorics.kParkingDisp k (factToParkEquiv hk f).1 := by
  refine ⟨rfl, ?_⟩
  rw [factToParkEquiv_apply_coe, leftTuple_def]
  exact areaK_eq_mul_kParkingDisp k f.1

/-! ### 3. Bijective Proof of Yan's Theorem 1.5 -/

/-- Explicit bijection `L ∘ \hat{\phi}⁻¹ : RootedKForest k n ≃
{p // p ∈ Combinatorics.kParkingFunctions k n}` (`kparking.tex:591`). -/
noncomputable def kForestToKParkingEquiv {k n : ℕ} (hk : 1 ≤ k) :
    RootedKForest k n ≃ {p // p ∈ Combinatorics.kParkingFunctions k n} :=
  (phiHatEquiv hk).symm.trans (factToParkEquiv hk)

/-- Forward evaluation of `kForestToKParkingEquiv hk`. -/
@[simp, grind =]
theorem kForestToKParkingEquiv_apply {k n : ℕ} (hk : 1 ≤ k) (F : RootedKForest k n) :
    kForestToKParkingEquiv hk F = factToParkEquiv hk ((phiHatEquiv hk).symm F) := by
  rfl

/-- Pointwise identity `disp_k(L(\hat{\phi}⁻¹(F))) = inv_k(F)` (`kparking.tex:591`). -/
theorem kParkingDisp_kForestToKParkingEquiv {k n : ℕ} (hk : 1 ≤ k) (F : RootedKForest k n) :
    Combinatorics.kParkingDisp k (kForestToKParkingEquiv hk F).1 = (invK F : ℤ) := by
  let f := (phiHatEquiv hk).symm F
  have hf_img : phiHatEquiv hk f = F := (phiHatEquiv hk).apply_symm_apply F
  have hcor := congrArg Prod.fst (cor_maincor hk f).1
  dsimp only at hcor
  rw [hf_img] at hcor
  have hprop := (prop_factstopark hk f).2
  have hmul : (k : ℤ) * Combinatorics.kParkingDisp k (kForestToKParkingEquiv hk F).1 =
      (k : ℤ) * (invK F : ℤ) := by
    rw [kForestToKParkingEquiv_apply, ← hprop, hcor]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) hmul

/-- **Theorem 1.5 (`zpow` generating-function form)** (`\label{thm:kparkinv}`,
`kparking.tex:567–575`):
For `1 ≤ k`, any `n : ℕ`, and any `q` in a semifield `K`,
`∑ p ∈ kParkingFunctions k n, q ^ disp_k(p) = ∑ F : RootedKForest k n, q ^ inv_k(F)`. -/
theorem thm_kparkinv {K : Type*} [Semifield K] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (q : K) :
    ∑ p ∈ Combinatorics.kParkingFunctions k n, q ^ Combinatorics.kParkingDisp k p =
      ∑ F : RootedKForest k n, q ^ invK F := by
  rw [← Finset.sum_coe_sort (Combinatorics.kParkingFunctions k n),
    ← (kForestToKParkingEquiv hk).sum_comp (fun p ↦ q ^ Combinatorics.kParkingDisp k p.1)]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [kParkingDisp_kForestToKParkingEquiv hk F, zpow_natCast]

/-- **Theorem 1.5 (general weight / polynomial form)**: For `1 ≤ k`, any
`n : ℕ`, and any weight `g : ℤ → M` into an additive commutative monoid `M`, summing
`g (disp_k p)` over `Combinatorics.kParkingFunctions k n` equals summing `g (invK F)` over
`RootedKForest k n`. -/
theorem sum_kParkingFunctions_disp_eq_sum_invK {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (g : ℤ → M) :
    ∑ p ∈ Combinatorics.kParkingFunctions k n, g (Combinatorics.kParkingDisp k p) =
      ∑ F : RootedKForest k n, g (invK F : ℤ) := by
  rw [← Finset.sum_coe_sort (Combinatorics.kParkingFunctions k n),
    ← (kForestToKParkingEquiv hk).sum_comp (fun p ↦ g (Combinatorics.kParkingDisp k p.1))]
  exact Finset.sum_congr rfl fun F _ ↦ by rw [kParkingDisp_kForestToKParkingEquiv hk F]

end Papers.arxiv_2110_13906
