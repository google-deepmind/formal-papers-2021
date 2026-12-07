module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Paulusch, Sebastian Schlütter,
   "Taylor Expansion of homogeneous functions", arXiv:2107.06526 (v4),
   https://arxiv.org/abs/2107.06526. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2107_06526.EulerSymmetry

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Taylor Expansion of Homogeneous Functions

This module completes the formalization of Joachim Paulusch and Sebastian Schlütter,
"Taylor Expansion of homogeneous functions" (`arXiv:2107.06526v4`):

1. **Symmetric multilinear binomial expansion** (`symmetric_multilinear_padRight_sub`,
   corresponding to displays (8)–(9) in `main.tex`): expanding the first `k` slots `(b - a)` of
   a symmetric `m`-multilinear form `M(b - a, ..., b - a, a, ..., a)` into signed binomial
   combinations of `M(b, ..., b, a, ..., a)`.
2. **Alternating binomial sum collapse** (`alternating_choose_double_sum_eq`, corresponding to
   displays (10)–(11) in `main.tex`):
   `∑_{k=0}^m ∑_{p=0}^k (-1)^p (m choose k) (k choose p) c_{k - p} = c_m`.
3. **Main Theorem** (`taylorThm_normed` and `taylorThm`, generalizing Theorem 1 /
   `` in `main.tex`): if `U ⊆ ℝ^n` is open, `f : ℝ^n → ℝ` is positively
   homogeneous of degree `m` on `U` and `C^m` on `U`, and `a ∈ U`, then for every `b ∈ ℝ^n`,
   `T^{(m)} f(a; b - a) = (1 / m!) d^m f(a; b)`.
4. **Corollary** (`taylorCor`, generalizing Corollary 2 / `` in `main.tex`):
   if `f` is positively homogeneous of degree `1` and `C^ℓ` on `U`, then for all `m ≤ ℓ`,
   `a ∈ U`, and `b ∈ ℝ^n`, `T^{(m)} f^m(a; b - a) = (1 / m!) d^m f^m(a; b)`.
5. **Positive-semidefinite quadratic square-root example** (`psdQuadraticSqrt`,
   `taylorCor_psdQuadraticSqrt`, and `nonvacuous_unitNorm2D_taylorCor`, corresponding to Remark 3
   in `main.tex`): `f(x) = √(xᵀ R x)` for a positive semidefinite matrix `R` on `{x | 0 < xᵀ R x}`.

## Main declarations

* `Papers.arxiv_2107_06526.twoPointTuple`
* `Papers.arxiv_2107_06526.symmetric_multilinear_padRight_sub`
* `Papers.arxiv_2107_06526.alternating_choose_double_sum_eq`
* `Papers.arxiv_2107_06526.taylorThm_normed`
* `Papers.arxiv_2107_06526.taylorThm`
* `Papers.arxiv_2107_06526.taylorCor`
* `Papers.arxiv_2107_06526.psdQuadraticForm`
* `Papers.arxiv_2107_06526.psdQuadraticSqrt`
* `Papers.arxiv_2107_06526.psdQuadraticPosSet`
* `Papers.arxiv_2107_06526.taylorCor_psdQuadraticSqrt`
* `Papers.arxiv_2107_06526.nonvacuous_unitNorm2D_taylorCor`

## Source correspondence

* `main.tex` (arXiv:2107.06526v4), Theorem 1 (``),
  Corollary 2 (``), Remark 3, and displays (8)–(11).
-/

public section

open scoped Nat

namespace Papers.arxiv_2107_06526

section TwoPointTuple

variable {E : Type*}

/-- Tuple of length `m` whose first `q` entries equal `b` and remaining entries equal `a`. -/
@[expose] def twoPointTuple (m q : ℕ) (b a : E) : Fin m → E :=
  padRight q m (fun _ : Fin q ↦ b) a

@[simp]
theorem twoPointTuple_apply (m q : ℕ) (b a : E) (i : Fin m) :
    twoPointTuple m q b a i = if (i : ℕ) < q then b else a :=
  padRight_apply q m (fun _ : Fin q ↦ b) a i

@[simp]
theorem twoPointTuple_zero (m : ℕ) (b a : E) :
    twoPointTuple m 0 b a = fun _ : Fin m ↦ a := by
  ext i
  simp

@[simp]
theorem twoPointTuple_self (m : ℕ) (b a : E) :
    twoPointTuple m m b a = fun _ : Fin m ↦ b := by
  ext i
  simp [i.isLt]

end TwoPointTuple

section BinomialMultilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma padRight_sub_update_sub {m k : ℕ} (hkm : k < m) (a b : E) :
    padRight (k + 1) m (fun _ : Fin (k + 1) ↦ b - a) a =
      Function.update (padRight k m (fun _ : Fin k ↦ b - a) a) ⟨k, hkm⟩ (b - a) := by
  ext i
  rcases i with ⟨i, hi⟩
  simp only [padRight_apply, Function.update]
  by_cases hik : i = k
  · subst hik
    simp
  · have hne : (⟨i, hi⟩ : Fin m) ≠ ⟨k, hkm⟩ := by
      intro h
      exact hik (congrArg Fin.val h)
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hne]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl

omit [NormedSpace ℝ E] in
private lemma padRight_sub_update_right {m k : ℕ} (hkm : k < m) (a b : E) :
    Function.update (padRight k m (fun _ : Fin k ↦ b - a) a) ⟨k, hkm⟩ a =
      padRight k m (fun _ : Fin k ↦ b - a) a := by
  ext i
  rcases i with ⟨i, hi⟩
  simp only [padRight_apply, Function.update]
  by_cases hik : i = k
  · subst hik
    simp
  · have hne : (⟨i, hi⟩ : Fin m) ≠ ⟨k, hkm⟩ := by
      intro h
      exact hik (congrArg Fin.val h)
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hne]

omit [NormedSpace ℝ E] in
private lemma update_left_comp_swap_zero {k n : ℕ} (hkn : k < n + 1) (a b : E) :
    (Function.update (padRight k (n + 1) (fun _ : Fin k ↦ b - a) a) ⟨k, hkn⟩ b) ∘
        Equiv.swap (0 : Fin (n + 1)) ⟨k, hkn⟩ =
      Fin.cons b (padRight k n (fun _ : Fin k ↦ b - a) a) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [Function.update]
  · simp only [Function.comp_apply, Fin.cons_succ]
    have hj0 : j.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero j
    by_cases hjk : j.succ = ⟨k, hkn⟩
    · have hk0 : (0 : Fin (n + 1)) ≠ ⟨k, hkn⟩ := hjk ▸ hj0.symm
      rw [hjk, Equiv.swap_apply_right, Function.update_of_ne hk0]
      have hjk_eq : (j : ℕ) + 1 = k := by
        have := congrArg Fin.val hjk
        rwa [Fin.val_succ] at this
      have hk_pos : 0 < k := by omega
      have hjk_lt : (j : ℕ) < k := by omega
      simp [hk_pos, hjk_lt]
    · have hjk_val : (j : ℕ) + 1 ≠ k := fun h ↦ hjk (Fin.ext (by simp [h]))
      rw [Equiv.swap_apply_of_ne_of_ne hj0 hjk, Function.update_of_ne hjk]
      rcases j with ⟨j, hj⟩
      simp only [padRight_apply, Fin.val_succ] at hjk_val ⊢
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma twoPointTuple_succ_eq_cons_swap {q n : ℕ} (hqn : q < n + 1) (a b : E) :
    (Fin.cons b (twoPointTuple n q b a)) ∘ Equiv.swap (0 : Fin (n + 1)) ⟨q, hqn⟩ =
      twoPointTuple (n + 1) (q + 1) b a := by
  ext i
  rcases i with ⟨i, hi⟩
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : (⟨0, hi⟩ : Fin (n + 1)) = 0 := rfl
    rw [Function.comp_apply, h0, Equiv.swap_apply_left]
    by_cases hq0 : q = 0
    · subst hq0
      simp
    · have hq_lt : (⟨q, hqn⟩ : Fin (n + 1)) = Fin.succ ⟨q - 1, by omega⟩ := by
        ext; rw [Fin.val_succ]; dsimp; omega
      rw [hq_lt, Fin.cons_succ]
      simp [hq0]
  · by_cases hiq : i = q
    · subst hiq
      have hq_eq : (⟨i, hi⟩ : Fin (n + 1)) = ⟨i, hqn⟩ := rfl
      rw [Function.comp_apply, hq_eq, Equiv.swap_apply_right, Fin.cons_zero]
      simp
    · have hne0 : (⟨i, hi⟩ : Fin (n + 1)) ≠ 0 := by
        intro h; exact hi0 (congrArg Fin.val h)
      have hneq : (⟨i, hi⟩ : Fin (n + 1)) ≠ ⟨q, hqn⟩ := by
        intro h; exact hiq (congrArg Fin.val h)
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hneq]
      have hsucc : (⟨i, hi⟩ : Fin (n + 1)) = Fin.succ ⟨i - 1, by omega⟩ := by
        ext; rw [Fin.val_succ]; dsimp; omega
      rw [hsucc, Fin.cons_succ]
      simp only [twoPointTuple_apply, Fin.val_succ]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl

private def consFirstCLM {n : ℕ} (M : E [×(n + 1)]→L[ℝ] ℝ) (b : E) : E [×n]→L[ℝ] ℝ where
  toFun u := M (Fin.cons b u)
  map_update_add' := by
    intro inst u i x y
    cases Subsingleton.elim inst (instDecidableEqFin n)
    have h := M.map_update_add (Fin.cons b u) i.succ x y
    rw [← Fin.cons_update, ← Fin.cons_update, ← Fin.cons_update] at h
    exact h
  map_update_smul' := by
    intro inst u i c x
    cases Subsingleton.elim inst (instDecidableEqFin n)
    have h := M.map_update_smul (Fin.cons b u) i.succ c x
    rw [← Fin.cons_update, ← Fin.cons_update] at h
    exact h
  cont := by
    refine M.cont.comp (continuous_pi fun i ↦ ?_)
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact continuous_const
    · exact continuous_apply j

/-- Binomial expansion of `M(b - a, ..., b - a, a, ..., a)` (with `k` copies of `b - a` and
`m - k` copies of `a`) for any symmetric continuous `m`-multilinear map `M`. -/
theorem symmetric_multilinear_padRight_sub :
    ∀ {k m : ℕ}, k ≤ m → ∀ (M : E [×m]→L[ℝ] ℝ),
      (∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E), M (v ∘ σ) = M v) →
      ∀ (a b : E),
        M (padRight k m (fun _ : Fin k ↦ b - a) a) =
          ∑ p ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ p * (k.choose p : ℝ) * M (twoPointTuple m (k - p) b a)
  | 0, m, _, M, _, a, b => by
    rw [Finset.sum_range_one]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    congr 1
  | k + 1, m, hkm, M, hM, a, b => by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hk_lt : k < n + 1 := Nat.lt_of_succ_le hkm
    let idx : Fin (n + 1) := ⟨k, hk_lt⟩
    let w : Fin (n + 1) → E := padRight k (n + 1) (fun _ : Fin k ↦ b - a) a
    have hsplit : M (padRight (k + 1) (n + 1) (fun _ : Fin (k + 1) ↦ b - a) a) =
        M (Function.update w idx b) - M w := by
      rw [padRight_sub_update_sub hk_lt a b, M.map_update_sub, padRight_sub_update_right hk_lt a b]
    have hM' : ∀ (τ : Equiv.Perm (Fin n)) (u : Fin n → E),
        consFirstCLM M b (u ∘ τ) = consFirstCLM M b u := by
      intro τ u
      change M (Fin.cons b (u ∘ τ)) = M (Fin.cons b u)
      let τ' : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (0, τ)
      have hcomp : Fin.cons b (u ∘ τ) = (Fin.cons b u) ∘ τ' := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [τ']
        · simp [τ']
      rw [hcomp, hM]
    have hwb : M (Function.update w idx b) =
        ∑ p ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ p * (k.choose p : ℝ) * M (twoPointTuple (n + 1) (k + 1 - p) b a) := by
      rw [← hM (Equiv.swap (0 : Fin (n + 1)) idx) (Function.update w idx b),
        update_left_comp_swap_zero hk_lt a b]
      change consFirstCLM M b (padRight k n (fun _ : Fin k ↦ b - a) a) = _
      rw [symmetric_multilinear_padRight_sub (Nat.le_of_lt_succ hk_lt) (consFirstCLM M b) hM' a b]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_le : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hqp_lt : k - p < n + 1 := by omega
      have hsub_eq : k + 1 - p = (k - p) + 1 := by omega
      change (-1 : ℝ) ^ p * (k.choose p : ℝ) *
        M (Fin.cons b (twoPointTuple n (k - p) b a)) = _
      rw [← hM (Equiv.swap (0 : Fin (n + 1)) ⟨k - p, hqp_lt⟩)
          (Fin.cons b (twoPointTuple n (k - p) b a)),
        twoPointTuple_succ_eq_cons_swap hqp_lt a b, hsub_eq]
    have hw : M w =
        ∑ p ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ p * (k.choose p : ℝ) * M (twoPointTuple (n + 1) (k - p) b a) :=
      symmetric_multilinear_padRight_sub hk_lt.le M hM a b
    rw [hsplit, hwb, hw, Finset.sum_range_succ', Finset.sum_range_succ]
    have hgroup :
        (∑ i ∈ Finset.range k,
            (-1 : ℝ) ^ (i + 1) * (k.choose (i + 1) : ℝ) *
              M (twoPointTuple (n + 1) (k + 1 - (i + 1)) b a) +
          (-1 : ℝ) ^ 0 * (k.choose 0 : ℝ) * M (twoPointTuple (n + 1) (k + 1 - 0) b a)) -
        (∑ i ∈ Finset.range k,
            (-1 : ℝ) ^ i * (k.choose i : ℝ) * M (twoPointTuple (n + 1) (k - i) b a) +
          (-1 : ℝ) ^ k * (k.choose k : ℝ) * M (twoPointTuple (n + 1) (k - k) b a)) =
        (∑ i ∈ Finset.range k,
            ((-1 : ℝ) ^ (i + 1) * (k.choose (i + 1) : ℝ) *
                M (twoPointTuple (n + 1) (k + 1 - (i + 1)) b a) -
              (-1 : ℝ) ^ i * (k.choose i : ℝ) * M (twoPointTuple (n + 1) (k - i) b a))) +
          ((-1 : ℝ) ^ 0 * (k.choose 0 : ℝ) * M (twoPointTuple (n + 1) (k + 1 - 0) b a) -
            (-1 : ℝ) ^ k * (k.choose k : ℝ) * M (twoPointTuple (n + 1) (k - k) b a)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hgroup, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul,
      Nat.sub_zero, Nat.sub_self, mul_one]
    have hmid : ∑ i ∈ Finset.range k,
        ((-1 : ℝ) ^ (i + 1) * (k.choose (i + 1) : ℝ) *
            M (twoPointTuple (n + 1) (k + 1 - (i + 1)) b a) -
          (-1 : ℝ) ^ i * (k.choose i : ℝ) * M (twoPointTuple (n + 1) (k - i) b a)) =
        ∑ i ∈ Finset.range k,
          (-1 : ℝ) ^ (i + 1) * ((k + 1).choose (i + 1) : ℝ) *
            M (twoPointTuple (n + 1) (k + 1 - (i + 1)) b a) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : k + 1 - (i + 1) = k - i := Nat.succ_sub_succ k i
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    rw [hmid, pow_succ]
    ring

end BinomialMultilinear

section CombinatorialSum

private lemma alternating_choose_sum_eq_ite (r : ℕ) :
    (∑ p ∈ Finset.range (r + 1), (-1 : ℝ) ^ p * (r.choose p : ℝ)) = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hbin := add_pow (-1 : ℝ) (1 : ℝ) (r + 1)
    simpa [mul_comm] using hbin.symm

/-- Alternating binomial coefficient double-sum identity (displays (10)–(11) in `main.tex`):
`∑_{k=0}^m ∑_{p=0}^k (-1)^p (m choose k) (k choose p) c (k - p) = c m`. -/
theorem alternating_choose_double_sum_eq (m : ℕ) (c : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m + 1), ∑ p ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ p * (m.choose k : ℝ) * (k.choose p : ℝ) * c (k - p)) = c m := by
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (m + 1)).sigma fun k ↦ Finset.range (k + 1)
  let T : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (m + 1)).sigma fun q ↦ Finset.range (m - q + 1)
  have hsumS : (∑ k ∈ Finset.range (m + 1), ∑ p ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ p * (m.choose k : ℝ) * (k.choose p : ℝ) * c (k - p)) =
      ∑ x ∈ S, (-1 : ℝ) ^ x.2 * (m.choose x.1 : ℝ) * (x.1.choose x.2 : ℝ) * c (x.1 - x.2) := by
    rw [Finset.sum_sigma']
  have hbij : ∑ x ∈ T,
      (-1 : ℝ) ^ x.2 * (m.choose (x.1 + x.2) : ℝ) * ((x.1 + x.2).choose x.2 : ℝ) *
        c (x.1 + x.2 - x.2) =
      ∑ x ∈ S, (-1 : ℝ) ^ x.2 * (m.choose x.1 : ℝ) * (x.1.choose x.2 : ℝ) * c (x.1 - x.2) := by
    refine Finset.sum_nbij' (fun x ↦ ⟨x.1 + x.2, x.2⟩) (fun x ↦ ⟨x.1 - x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨q, p⟩ hx
      obtain ⟨hq, hp⟩ := Finset.mem_sigma.mp hx
      rw [Finset.mem_range] at hq hp
      dsimp only at hq hp
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp only; omega),
         Finset.mem_range.mpr (by dsimp only; omega)⟩
    · rintro ⟨k, p⟩ hx
      obtain ⟨hk, hp⟩ := Finset.mem_sigma.mp hx
      rw [Finset.mem_range] at hk hp
      dsimp only at hk hp
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp only; omega),
         Finset.mem_range.mpr (by dsimp only; omega)⟩
    · rintro ⟨q, p⟩ _
      refine Sigma.ext ?_ (heq_of_eq ?_) <;> dsimp
      omega
    · rintro ⟨k, p⟩ hx
      obtain ⟨_, hp⟩ := Finset.mem_sigma.mp hx
      rw [Finset.mem_range] at hp
      dsimp only at hp
      refine Sigma.ext ?_ (heq_of_eq ?_) <;> dsimp
      omega
    · intro _ _
      rfl
  have hsumT : (∑ x ∈ T,
      (-1 : ℝ) ^ x.2 * (m.choose (x.1 + x.2) : ℝ) * ((x.1 + x.2).choose x.2 : ℝ) *
        c (x.1 + x.2 - x.2)) =
      ∑ q ∈ Finset.range (m + 1), (c q * (m.choose q : ℝ)) *
        ∑ p ∈ Finset.range (m - q + 1), (-1 : ℝ) ^ p * ((m - q).choose p : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqm : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_le : p ≤ m - q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hsymm : (q + p).choose p = (q + p).choose q := by
      rw [Nat.add_comm q p]
      exact Nat.choose_symm_add
    have hchoose : (m.choose (q + p) : ℝ) * ((q + p).choose p : ℝ) =
        (m.choose q : ℝ) * ((m - q).choose p : ℝ) := by
      rw [hsymm]
      have hmul : m.choose (q + p) * (q + p).choose q =
          m.choose q * (m - q).choose (q + p - q) :=
        Nat.choose_mul (n := m) (k := q + p) (s := q) (Nat.le_add_right q p)
      rw [Nat.add_sub_cancel_left] at hmul
      exact_mod_cast hmul
    rw [Nat.add_sub_cancel]
    calc
      (-1 : ℝ) ^ p * (m.choose (q + p) : ℝ) * ((q + p).choose p : ℝ) * c q
          = (-1 : ℝ) ^ p * ((m.choose (q + p) : ℝ) * ((q + p).choose p : ℝ)) * c q := by ring
      _ = (-1 : ℝ) ^ p * ((m.choose q : ℝ) * ((m - q).choose p : ℝ)) * c q := by rw [hchoose]
      _ = c q * (m.choose q : ℝ) * ((-1 : ℝ) ^ p * ((m - q).choose p : ℝ)) := by ring
  rw [hsumS, ← hbij, hsumT]
  simp_rw [alternating_choose_sum_eq_ite]
  rw [Finset.sum_eq_single m]
  · simp
  · intro q hq hqm
    have hqm_le : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hsub_ne : m - q ≠ 0 := by omega
    simp [hsub_ne]
  · intro hm
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

end CombinatorialSum

section MainTheorems

/-- **Main Theorem (normed-space generality).** If `U ⊆ E` is open, `f : E → ℝ` is positively
homogeneous of degree `m` on `U` and `C^m` on `U`, and `a ∈ U`, then for every `b : E` the `m`-th
order Taylor polynomial of `f` at `a` evaluated at `b` equals `(1 / m!) d^m f(a; b)`. -/
theorem taylorThm_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {m : ℕ} {f : E → ℝ}
    (hhom : PosHomogeneousOn m f U) (hf : ContDiffOn ℝ m f U)
    {a : E} (ha : a ∈ U) (b : E) :
    taylorPoly m f a b = (m ! : ℝ)⁻¹ * directionalDiff m f a b := by
  have hfa : ContDiffAt ℝ m f a := hf.contDiffAt (hU.mem_nhds ha)
  have hsymm : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E),
      iteratedFDeriv ℝ m f a (v ∘ σ) = iteratedFDeriv ℝ m f a v :=
    iteratedFDeriv_comp_perm le_rfl hfa
  rw [taylorPoly_eq_sum_range]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (k ! : ℝ)⁻¹ * directionalDiff k f a (b - a) =
        (m ! : ℝ)⁻¹ * ∑ p ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ p * (m.choose k : ℝ) * (k.choose p : ℝ) *
            iteratedFDeriv ℝ m f a (twoPointTuple m (k - p) b a) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [directionalDiff_def, euler_iteratedFDeriv_padRight hU hkm hf hhom ha,
      symmetric_multilinear_padRight_sub hkm (iteratedFDeriv ℝ m f a) hsymm a b,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hchoose : (k ! : ℝ)⁻¹ * ((m - k)! : ℝ)⁻¹ = (m ! : ℝ)⁻¹ * (m.choose k : ℝ) := by
      have hfac : ((m.choose k * k ! * (m - k)! : ℕ) : ℝ) = (m ! : ℝ) :=
        congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial hkm)
      push_cast at hfac
      have hk0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmk0 : ((m - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hlast : (m.choose k : ℝ) * ((m - k)! : ℝ) =
          (m ! : ℝ) * (((m - k)! : ℝ) * ((m ! : ℝ)⁻¹ * (m.choose k : ℝ))) := by
        calc
          (m.choose k : ℝ) * ((m - k)! : ℝ)
              = ((m ! : ℝ) * (m ! : ℝ)⁻¹) * ((m.choose k : ℝ) * ((m - k)! : ℝ)) := by
                rw [mul_inv_cancel₀ hm0, one_mul]
          _ = (m ! : ℝ) * (((m - k)! : ℝ) * ((m ! : ℝ)⁻¹ * (m.choose k : ℝ))) := by ring
      apply mul_left_cancel₀ hmk0
      apply mul_left_cancel₀ hm0
      calc
        (m ! : ℝ) * (((m - k)! : ℝ) * ((k ! : ℝ)⁻¹ * ((m - k)! : ℝ)⁻¹))
            = (m ! : ℝ) * ((k ! : ℝ)⁻¹ * (((m - k)! : ℝ) * ((m - k)! : ℝ)⁻¹)) := by ring
        _ = (m ! : ℝ) * (k ! : ℝ)⁻¹ := by rw [mul_inv_cancel₀ hmk0, mul_one]
        _ = ((m.choose k : ℝ) * (k ! : ℝ) * ((m - k)! : ℝ)) * (k ! : ℝ)⁻¹ := by rw [hfac]
        _ = ((m.choose k : ℝ) * ((m - k)! : ℝ)) * ((k ! : ℝ) * (k ! : ℝ)⁻¹) := by ring
        _ = (m.choose k : ℝ) * ((m - k)! : ℝ) := by rw [mul_inv_cancel₀ hk0, mul_one]
        _ = (m ! : ℝ) * (((m - k)! : ℝ) * ((m ! : ℝ)⁻¹ * (m.choose k : ℝ))) := hlast
    apply Finset.sum_congr rfl
    intro p _
    calc
      (k ! : ℝ)⁻¹ * (((m - k)! : ℝ)⁻¹ *
          ((-1 : ℝ) ^ p * (k.choose p : ℝ) *
            iteratedFDeriv ℝ m f a (twoPointTuple m (k - p) b a)))
          = ((k ! : ℝ)⁻¹ * ((m - k)! : ℝ)⁻¹) *
              ((-1 : ℝ) ^ p * (k.choose p : ℝ) *
                iteratedFDeriv ℝ m f a (twoPointTuple m (k - p) b a)) := by ring
      _ = ((m ! : ℝ)⁻¹ * (m.choose k : ℝ)) *
            ((-1 : ℝ) ^ p * (k.choose p : ℝ) *
              iteratedFDeriv ℝ m f a (twoPointTuple m (k - p) b a)) := by rw [hchoose]
      _ = (m ! : ℝ)⁻¹ * ((-1 : ℝ) ^ p * (m.choose k : ℝ) * (k.choose p : ℝ) *
            iteratedFDeriv ℝ m f a (twoPointTuple m (k - p) b a)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    alternating_choose_double_sum_eq m
      (fun q ↦ iteratedFDeriv ℝ m f a (twoPointTuple m q b a)),
    twoPointTuple_self, directionalDiff_def]

/-- **Theorem 1 (``).** Let `U ⊆ ℝ^n` be open and `f : U → ℝ` be positively
homogeneous of degree `m` and have continuous partial derivatives of order `m` in `U`. In
`main.tex`, Theorem 1 also assumes `b ∈ U` and `segment ℝ a b ⊆ U` (needed for Taylor
approximation of `f(b)`), whereas the polynomial identity
`T^{(m)} f(a; b - a) = (1 / m!) d^m f(a; b)` holds for every `a ∈ U` and every `b ∈ ℝ^n`. -/
theorem taylorThm {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hhom : PosHomogeneousOn m f U) (hf : ContDiffOn ℝ m f U)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) (b : EuclideanSpace ℝ (Fin n)) :
    taylorPoly m f a b = (m ! : ℝ)⁻¹ * directionalDiff m f a b :=
  taylorThm_normed hU hhom hf ha b

/-- **Corollary 2 (``).** Let `U ⊆ ℝ^n` be open and `f : U → ℝ` be positively
homogeneous of degree `1` and have continuous partial derivatives of order `l` in `U`. In
`main.tex`, Corollary 2 assumes `1 ≤ m ≤ l`, `b ∈ U`, and `segment ℝ a b ⊆ U`; the polynomial
identity `T^{(m)} f^m(a; b - a) = (1 / m!) d^m f^m(a; b)` holds for all `m ≤ l`, `a ∈ U`, and
`b ∈ ℝ^n`. -/
theorem taylorCor {n l m : ℕ} (hml : m ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hhom : PosHomogeneousOn 1 f U) (hf : ContDiffOn ℝ l f U)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) (b : EuclideanSpace ℝ (Fin n)) :
    taylorPoly m (fun x ↦ f x ^ m) a b =
      (m ! : ℝ)⁻¹ * directionalDiff m (fun x ↦ f x ^ m) a b := by
  have hfm_cont : ContDiffOn ℝ m (fun x ↦ f x ^ m) U :=
    (hf.of_le (by exact_mod_cast hml)).pow m
  exact taylorThm hU (hhom.pow m) hfm_cont ha b

end MainTheorems

section RemarkExample

/-- The quadratic form `xᵀ R x` associated to a real `n × n` matrix `R` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def psdQuadraticForm {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  star x.ofLp ⬝ᵥ Matrix.mulVec R x.ofLp

/-- The homogeneous degree-`1` function `f(x) = √(xᵀ R x)` of Remark 3 in `main.tex`. -/
@[expose] noncomputable def psdQuadraticSqrt {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (psdQuadraticForm R x)

/-- The open domain `U_R = {x ∈ ℝ^n | 0 < xᵀ R x}` on which `f(x) = √(xᵀ R x)` is smooth. -/
@[expose] def psdQuadraticPosSet {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < psdQuadraticForm R x}

/-- The quadratic form `x ↦ xᵀ R x` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_psdQuadraticForm {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (psdQuadraticForm R) := by
  have heq : psdQuadraticForm R = fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, ∑ j : Fin n, x i * (R i j * x j) := by
    ext x
    simp only [psdQuadraticForm, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [heq]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  have hcoord (k : Fin n) : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).contDiff
  exact (hcoord i).mul (contDiff_const.mul (hcoord j))

/-- The positivity locus `U_R = {x | 0 < xᵀ R x}` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_psdQuadraticPosSet {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    IsOpen (psdQuadraticPosSet R) :=
  isOpen_lt continuous_const (contDiff_psdQuadraticForm R).continuous

/-- `f(x) = √(xᵀ R x)` is positively homogeneous of degree `1` on `U_R`. -/
theorem posHomogeneousOn_psdQuadraticSqrt {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    PosHomogeneousOn 1 (psdQuadraticSqrt R) (psdQuadraticPosSet R) := by
  rw [posHomogeneousOn_iff]
  intro x _ r hr _
  have hq : psdQuadraticForm R (r • x) = r ^ 2 * psdQuadraticForm R x := by
    simp only [psdQuadraticForm, WithLp.ofLp_smul, star_trivial, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  simp only [psdQuadraticSqrt, hq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, pow_one]

/-- `f(x) = √(xᵀ R x)` is `C^l` on `U_R = {x | 0 < xᵀ R x}` for every `l : ℕ`. -/
theorem contDiffOn_psdQuadraticSqrt {n l : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    ContDiffOn ℝ l (psdQuadraticSqrt R) (psdQuadraticPosSet R) :=
  ((contDiff_psdQuadraticForm R).of_le le_top).contDiffOn.sqrt fun _ hx ↦ hx.ne'

/-- **Remark 3 specialization.** For any matrix `R` (in particular, any positive semidefinite
matrix `R` as in Remark 3 of `main.tex`, where `{x | 0 < xᵀ R x} = {x | xᵀ R x ≠ 0}`), any `m`,
and any `a ∈ U_R = {x | 0 < xᵀ R x}` and `b ∈ ℝ^n`, Corollary 2 applies to `f(x) = √(xᵀ R x)`
(even though `0 ∉ U_R` so `f` is not a polynomial on `ℝ^n`). -/
theorem taylorCor_psdQuadraticSqrt {n m : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ psdQuadraticPosSet R)
    (b : EuclideanSpace ℝ (Fin n)) :
    taylorPoly m (fun x ↦ psdQuadraticSqrt R x ^ m) a b =
      (m ! : ℝ)⁻¹ * directionalDiff m (fun x ↦ psdQuadraticSqrt R x ^ m) a b :=
  taylorCor le_rfl (isOpen_psdQuadraticPosSet R)
    (posHomogeneousOn_psdQuadraticSqrt R) (contDiffOn_psdQuadraticSqrt R) ha b

/-- Concrete intended-domain inhabitation check for Remark 3 and Corollary 2: on `ℝ^2` with
`R = 1` (`f(x) = ‖x‖`), `a = e₀`, `b = e₁`, and `m = 2`, every hypothesis of Remark 3 and
Corollary 2 (`R.PosSemidef`, `a ∈ U_R`, `b ∈ U_R`, `segment ℝ a b ⊆ U_R`) holds and
`T^{(2)} f^2(a; b - a) = (1 / 2!) d^2 f^2(a; b)`. -/
theorem nonvacuous_unitNorm2D_taylorCor :
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
    R.PosSemidef ∧
      a ∈ psdQuadraticPosSet R ∧
      b ∈ psdQuadraticPosSet R ∧
      segment ℝ a b ⊆ psdQuadraticPosSet R ∧
      taylorPoly 2 (fun x ↦ psdQuadraticSqrt R x ^ 2) a b =
        ((2 : ℕ)! : ℝ)⁻¹ * directionalDiff 2 (fun x ↦ psdQuadraticSqrt R x ^ 2) a b := by
  intro R a b
  have hR : R.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun x ↦ ?_⟩
    simp only [R, Matrix.one_mulVec, star_trivial, dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hform (x : EuclideanSpace ℝ (Fin 2)) :
      psdQuadraticForm R x = x 0 ^ 2 + x 1 ^ 2 := by
    simp only [R, psdQuadraticForm, Matrix.one_mulVec, star_trivial, dotProduct,
      Fin.sum_univ_two, sq]
  have ha0 : a 0 = 1 := by simp [a, EuclideanSpace.basisFun_apply]
  have ha1 : a 1 = 0 := by simp [a, EuclideanSpace.basisFun_apply]
  have hb0 : b 0 = 0 := by simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = 1 := by simp [b, EuclideanSpace.basisFun_apply]
  have ha : a ∈ psdQuadraticPosSet R := by
    simp only [psdQuadraticPosSet, Set.mem_ofPred_eq, hform, ha0, ha1]
    norm_num
  have hb : b ∈ psdQuadraticPosSet R := by
    simp only [psdQuadraticPosSet, Set.mem_ofPred_eq, hform, hb0, hb1]
    norm_num
  have hab : segment ℝ a b ⊆ psdQuadraticPosSet R := by
    rintro x ⟨s, t, _, _, hst, rfl⟩
    simp only [psdQuadraticPosSet, Set.mem_ofPred_eq, hform, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ha0, ha1, hb0, hb1, mul_one, mul_zero, add_zero, zero_add]
    nlinarith [sq_nonneg (s - t)]
  exact ⟨hR, ha, hb, hab, taylorCor_psdQuadraticSqrt R ha b⟩

end RemarkExample

end Papers.arxiv_2107_06526
