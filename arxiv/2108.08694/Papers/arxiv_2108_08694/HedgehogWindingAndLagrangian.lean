module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.PolysphericalCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2108_08694.HedgehogAnsatz
public import Papers.arxiv_2108_08694.SkyrmeModel

import PaperLib.Analysis.Matrix.CauchyBinetMinors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import TauCeti.RingTheory.MvPolynomial.Symmetric.Sum

/-!
# Winding-Number Polynomials and Effective Hedgehog Skyrme Lagrangian

This module formalizes the combinatorial invariants and effective Lagrangian reduction of
Section 2.2 (eq. (192), (198)–(208)) of `arXiv:2108.08694v3` (Fadhilla–Gunara–Atmaja):
* winding-number symmetric invariants `windingK d n w`, Vandermonde positivity/sharpness bounds,
  Pascal identities, and top/sub-top reductions `windingK_top_eq_zero`, `windingK_pred_eq_prod_sq`;
* splitting of elementary symmetric polynomials on the even and odd hedgehog strain eigenvalues and
  the effective static Skyrme Lagrangian `generalizedSkyrmeLagrangian_hedgehog{Even,Odd}_of_inv`.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2108_08694

open Geometry.Polyspherical

/-! ### 1. Winding-Number Symmetric Invariants and Vandermonde Bounds -/

/-- Winding-number symmetric invariant `{}_d K_n(w_1, ..., w_N)` with `N = d / 2`, combining the
polar-coordinate binomial weights (`C(N - 1, n - i)` for even `d` and `C(N, n - i)` for odd `d`)
with elementary symmetric polynomials in `w_k^2`. -/
def windingK (d n : ℕ) (w : Fin (d / 2) → ℤ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    (Nat.choose (if Even d then d / 2 - 1 else d / 2) (n - i) : ℝ) *
      (MvPolynomial.esymm (Fin (d / 2)) ℝ i).eval (fun k ↦ (w k : ℝ) ^ 2)

/-- Definitional unfolding of `windingK`. -/
theorem windingK_def (d n : ℕ) (w : Fin (d / 2) → ℤ) :
    windingK d n w =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose (if Even d then d / 2 - 1 else d / 2) (n - i) : ℝ) *
          (MvPolynomial.esymm (Fin (d / 2)) ℝ i).eval (fun k ↦ (w k : ℝ) ^ 2) := by rfl

/-- Expansion formula for `windingK`. -/
@[simp]
theorem windingK_apply (d n : ℕ) (w : Fin (d / 2) → ℤ) :
    windingK d n w =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose (if Even d then d / 2 - 1 else d / 2) (n - i) : ℝ) *
          (MvPolynomial.esymm (Fin (d / 2)) ℝ i).eval (fun k ↦ (w k : ℝ) ^ 2) := by rfl

/-- Unfolding of `windingK` for even spatial dimension `d`. -/
theorem windingK_even {d n : ℕ} (hd : Even d) (w : Fin (d / 2) → ℤ) :
    windingK d n w =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose (d / 2 - 1) (n - i) : ℝ) *
          (MvPolynomial.esymm (Fin (d / 2)) ℝ i).eval (fun k ↦ (w k : ℝ) ^ 2) := by
  simp only [windingK_apply, hd, ↓reduceIte]

/-- Unfolding of `windingK` for odd spatial dimension `d`. -/
theorem windingK_odd {d n : ℕ} (hd : Odd d) (w : Fin (d / 2) → ℤ) :
    windingK d n w =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose (d / 2) (n - i) : ℝ) *
          (MvPolynomial.esymm (Fin (d / 2)) ℝ i).eval (fun k ↦ (w k : ℝ) ^ 2) := by
  simp only [windingK_apply, Nat.not_even_iff_odd.mpr hd, ↓reduceIte]

private lemma esymm_eval_eq_sum (m i : ℕ) (x : Fin m → ℝ) :
    (MvPolynomial.esymm (Fin m) ℝ i).eval x =
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard i, ∏ k ∈ t, x k := by
  simp [MvPolynomial.esymm]

private lemma esymm_eval_ones (m i : ℕ) :
    (MvPolynomial.esymm (Fin m) ℝ i).eval (fun _ ↦ (1 : ℝ)) = (Nat.choose m i : ℝ) := by
  simp [esymm_eval_eq_sum]

private lemma esymm_fin_eval_of_lt {m i : ℕ} (hi : m < i) (x : Fin m → ℝ) :
    (MvPolynomial.esymm (Fin m) ℝ i).eval x = 0 := by
  rw [esymm_eval_eq_sum, Finset.powersetCard_eq_empty.mpr (by simpa using hi), Finset.sum_empty]

private lemma esymm_fin_eval_self (m : ℕ) (x : Fin m → ℝ) :
    (MvPolynomial.esymm (Fin m) ℝ m).eval x = ∏ k : Fin m, x k := by
  rw [esymm_eval_eq_sum]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    congrArg (∑ t ∈ ·, ∏ k ∈ t, x k) (Finset.powersetCard_self (Finset.univ : Finset (Fin m)))
    |>.trans (Finset.sum_singleton _ _)

private lemma finset_one_le_prod_sq {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ k, f k ≠ 0) : (1 : ℝ) ≤ ∏ k ∈ s, (f k : ℝ) ^ 2 :=
  Finset.prod_induction _ (fun x ↦ (1 : ℝ) ≤ x)
    (fun _ _ hx hy ↦ one_le_mul_of_one_le_of_one_le hx hy) le_rfl fun k _ ↦ by
      exact_mod_cast (by have := sq_pos_of_ne_zero (hf k); omega : (1 : ℤ) ≤ f k ^ 2)

private lemma esymm_eval_sq_ge_choose {m i : ℕ} {w : Fin m → ℤ} (hw : ∀ k, w k ≠ 0) :
    (Nat.choose m i : ℝ) ≤ (MvPolynomial.esymm (Fin m) ℝ i).eval (fun k ↦ (w k : ℝ) ^ 2) := by
  rw [← esymm_eval_ones m i, esymm_eval_eq_sum, esymm_eval_eq_sum]
  exact Finset.sum_le_sum fun t _ ↦ by simpa using finset_one_le_prod_sq t w hw

private lemma esymm_eval_sq_strictMono_of_gt {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m)
    {w : Fin m → ℤ} (hw : ∀ k, w k ≠ 0) (hw_gt : ∃ k₀, 1 < (w k₀ : ℝ) ^ 2) :
    (Nat.choose m i : ℝ) < (MvPolynomial.esymm (Fin m) ℝ i).eval (fun k ↦ (w k : ℝ) ^ 2) := by
  obtain ⟨k₀, hk₀⟩ := hw_gt
  rw [← esymm_eval_ones m i, esymm_eval_eq_sum, esymm_eval_eq_sum]
  obtain ⟨t₀, ht₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)).erase k₀)
    (n := i - 1) (by rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
      Fintype.card_fin]; omega)
  have hnot : k₀ ∉ t₀ := fun h ↦ (Finset.mem_erase.mp (ht₀.1 h)).1 rfl
  refine Finset.sum_lt_sum (fun t _ ↦ by simpa using finset_one_le_prod_sq t w hw)
    ⟨insert k₀ t₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_insert_of_notMem hnot, ht₀.2, Nat.sub_add_cancel hi]⟩, ?_⟩
  simp only [Finset.prod_const_one]
  have hrest := finset_one_le_prod_sq ((insert k₀ t₀).erase k₀) w hw
  rw [← Finset.mul_prod_erase (insert k₀ t₀) _ (Finset.mem_insert_self _ _)]; nlinarith

private lemma windingK_base_add_div_two {d : ℕ} (hd : 1 ≤ d) :
    (if Even d then d / 2 - 1 else d / 2) + d / 2 = d - 1 := by
  rcases Nat.even_or_odd d with he | ho
  · have := Nat.even_iff.mp he; simp [he]; omega
  · have := Nat.odd_iff.mp ho; simp [Nat.not_even_iff_odd.mpr ho]; omega

/-- When every winding number satisfies `w_k^2 = 1`, `windingK d n w` equals `C(d - 1, n)`. -/
theorem windingK_of_sq_eq_one {d n : ℕ} (hd : 1 ≤ d) {w : Fin (d / 2) → ℤ}
    (hw : ∀ k, w k ^ 2 = 1) :
    windingK d n w = (Nat.choose (d - 1) n : ℝ) := by
  have hv := Nat.add_choose_eq (if Even d then d / 2 - 1 else d / 2) (d / 2) n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  have hcast : (Nat.choose ((if Even d then d / 2 - 1 else d / 2) + d / 2) n : ℝ) =
      ∑ i ∈ Finset.range (n + 1), (Nat.choose (if Even d then d / 2 - 1 else d / 2) i : ℝ) *
        (Nat.choose (d / 2) (n - i) : ℝ) := by exact_mod_cast hv
  rw [windingK_def, show (fun k : Fin (d / 2) ↦ (w k : ℝ) ^ 2) = fun _ ↦ (1 : ℝ) from
    funext fun k ↦ by exact_mod_cast hw k]
  simp_rw [esymm_eval_ones]
  rw [← windingK_base_add_div_two hd, hcast, ← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hi)]

/-- Vandermonde lower bound `{}_d K_n(w) ≥ C(d - 1, n)` whenever all winding numbers are nonzero;
for `1 ≤ n ≤ d - 1`, `C(d - 1, n) = C(d, n) - C(d - 1, n - 1)`. Note that `arXiv:2108.08694v3`
line 210 states equality holds only when `n₁ = ... = n_N = 1`, which actually requires `w_k^2 = 1`
(allowing sign flips) and `1 ≤ n ≤ d - 1` (since `{}_d K_0(w) = 1` and `{}_d K_d(w) = 0` for all
`w`). -/
theorem windingK_ge_choose {d n : ℕ} (hd : 1 ≤ d) {w : Fin (d / 2) → ℤ} (hw : ∀ k, w k ≠ 0) :
    (Nat.choose (d - 1) n : ℝ) ≤ windingK d n w := by
  rw [← windingK_of_sq_eq_one (n := n) hd (w := fun _ ↦ (1 : ℤ)) (fun _ ↦ by norm_num),
    windingK_def, windingK_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show (fun _ : Fin (d / 2) ↦ ((1 : ℤ) : ℝ) ^ 2) = fun _ ↦ (1 : ℝ) by funext _; norm_num,
    esymm_eval_ones]
  exact mul_le_mul_of_nonneg_left (esymm_eval_sq_ge_choose hw) (Nat.cast_nonneg _)

/-- Positivity of `{}_d K_n(w)` for nonzero winding numbers when `n ≤ d - 1`. -/
theorem windingK_pos {d n : ℕ} (hd : 1 ≤ d) (hn : n ≤ d - 1) {w : Fin (d / 2) → ℤ}
    (hw : ∀ k, w k ≠ 0) : 0 < windingK d n w :=
  lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.choose_pos hn)) (windingK_ge_choose hd hw)

/-- Equality characterization in the Vandermonde bound for `2 ≤ d` and `1 ≤ n ≤ d - 1`:
`{}_d K_n(w) = C(d - 1, n)` iff `∀ k, w k ^ 2 = 1`. In `arXiv:2108.08694v3` line 210
(`n₁ = ... = n_N = 1`), both the sign condition `w_k^2 = 1` and the degree range `1 ≤ n ≤ d - 1`
are needed (as `{}_d K_0(w) = 1` and `{}_d K_d(w) = 0` hold identically). -/
theorem windingK_eq_choose_iff {d n : ℕ} (hd : 2 ≤ d) (hn1 : 1 ≤ n) (hnd : n ≤ d - 1)
    {w : Fin (d / 2) → ℤ} (hw : ∀ k, w k ≠ 0) :
    windingK d n w = (Nat.choose (d - 1) n : ℝ) ↔ ∀ k, w k ^ 2 = 1 := by
  refine ⟨fun heq ↦ ?_, fun h1 ↦ windingK_of_sq_eq_one (by omega) h1⟩
  by_contra hnot; push Not at hnot; obtain ⟨k₀, hk₀_ne⟩ := hnot
  have hk₀_gt : (1 : ℝ) < (w k₀ : ℝ) ^ 2 := by
    have := sq_pos_of_ne_zero (hw k₀); exact_mod_cast (by omega : 1 < w k₀ ^ 2)
  have h1 : (fun _ : Fin (d / 2) ↦ ((1 : ℤ) : ℝ) ^ 2) = fun _ ↦ (1 : ℝ) := by funext _; norm_num
  have hlt : (Nat.choose (d - 1) n : ℝ) < windingK d n w := by
    rw [← windingK_of_sq_eq_one (n := n) (by omega) (w := fun _ ↦ (1 : ℤ)) (fun _ ↦ by norm_num),
      windingK_def, windingK_def]
    rcases le_or_gt n (d / 2) with hle | hgt
    · refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩
      · rw [h1, esymm_eval_ones]
        exact mul_le_mul_of_nonneg_left (esymm_eval_sq_ge_choose hw) (Nat.cast_nonneg _)
      · rw [h1, esymm_eval_ones, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
          one_mul]
        exact esymm_eval_sq_strictMono_of_gt hn1 hle hw ⟨k₀, hk₀_gt⟩
    · refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨d / 2, Finset.mem_range.mpr (by omega), ?_⟩
      · rw [h1, esymm_eval_ones]
        exact mul_le_mul_of_nonneg_left (esymm_eval_sq_ge_choose hw) (Nat.cast_nonneg _)
      · have hbase := windingK_base_add_div_two (by omega : 1 ≤ d)
        have hch : (0 : ℝ) <
            (Nat.choose (if Even d then d / 2 - 1 else d / 2) (n - d / 2) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        rw [h1, esymm_eval_ones]
        exact mul_lt_mul_of_pos_left
          (esymm_eval_sq_strictMono_of_gt (by omega) le_rfl hw ⟨k₀, hk₀_gt⟩) hch
  linarith

/-- Pascal identity form matching eq. (208) of `arXiv:2108.08694v3`:
`C(d - 1, n) = C(d, n) - C(d - 1, n - 1)` for `1 ≤ n ≤ d`. -/
theorem choose_pred_eq_sub {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) :
    (Nat.choose (d - 1) n : ℤ) = Nat.choose d n - Nat.choose (d - 1) (n - 1) := by
  have hp := Nat.choose_succ_succ (d - 1) (n - 1)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),
    Nat.sub_add_cancel hn] at hp
  linarith [(by exact_mod_cast hp :
    (Nat.choose d n : ℤ) = Nat.choose (d - 1) (n - 1) + Nat.choose (d - 1) n)]

/-- Top-order winding polynomial vanishes: `windingK d d w = 0` for `1 ≤ d`. -/
theorem windingK_top_eq_zero {d : ℕ} (hd : 1 ≤ d) (w : Fin (d / 2) → ℤ) : windingK d d w = 0 := by
  rw [windingK_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have := windingK_base_add_div_two hd
  by_cases hi : i ≤ d / 2 <;> [rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul];
    rw [esymm_fin_eval_of_lt (by omega), mul_zero]]

/-- Sub-top winding polynomial equals squared topological charge `B² = ∏ k, w_k²`:
`windingK d (d - 1) w = ∏ k : Fin (d / 2), (w k : ℝ) ^ 2` for `1 ≤ d`. -/
theorem windingK_pred_eq_prod_sq {d : ℕ} (hd : 1 ≤ d) (w : Fin (d / 2) → ℤ) :
    windingK d (d - 1) w = ∏ k : Fin (d / 2), (w k : ℝ) ^ 2 := by
  have := windingK_base_add_div_two hd
  rw [windingK_def, Finset.sum_eq_single (d / 2)
    (fun i _ hne ↦ by
      rcases lt_or_gt_of_ne hne with hi | hi
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      · rw [esymm_fin_eval_of_lt hi, mul_zero])
    (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim),
    show d - 1 - d / 2 = if Even d then d / 2 - 1 else d / 2 by omega,
    Nat.choose_self, Nat.cast_one, one_mul, esymm_fin_eval_self]

/-! ### 2. Symmetric Polynomial Splitting and Effective Skyrme Lagrangian Reduction (eq. (192)) -/

private lemma esymm_eval_smul {m k : ℕ} (s : ℝ) (u : Fin m → ℝ) :
    (MvPolynomial.esymm (Fin m) ℝ k).eval (fun j ↦ s * u j) =
      s ^ k * (MvPolynomial.esymm (Fin m) ℝ k).eval u := by
  simp only [esymm_eval_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]

/-- Splitting formula for `MvPolynomial.esymm (Fin (m + 1)) ℝ n` evaluated on
`Fin.cons x₀ (fun j ↦ s * u j)` for `1 ≤ n`:
`e_n(x₀, s u₁, ..., s u_m) = x₀ * s ^ (n - 1) * e_{n-1}(u) + s ^ n * e_n(u)`. -/
theorem esymm_finCons_mul {m n : ℕ} (hn : 1 ≤ n) (x₀ s : ℝ) (u : Fin m → ℝ) :
    (MvPolynomial.esymm (Fin (m + 1)) ℝ n).eval
        (Fin.cons (α := fun _ ↦ ℝ) x₀ (fun j ↦ s * u j)) =
      x₀ * s ^ (n - 1) * (MvPolynomial.esymm (Fin m) ℝ (n - 1)).eval u +
        s ^ n * (MvPolynomial.esymm (Fin m) ℝ n).eval u := by
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ, invFun := Fin.cases (Sum.inl 0) Sum.inr
      left_inv := fun x ↦ by rcases x with a | b <;> [simp [Fin.eq_zero a]; simp]
      right_inv := Fin.cases (by simp) (fun _ ↦ by simp) }
  rw [← MvPolynomial.rename_esymm _ ℝ n e, MvPolynomial.eval_rename, TauCeti.esymm_sum_type,
    map_sum]
  have hl : ∀ a : ℕ, (MvPolynomial.esymm (Fin 1) ℝ a).eval (fun _ ↦ x₀) =
      if a = 0 then 1 else if a = 1 then x₀ else 0 := fun a ↦ by
    rcases a with _ | _ | k <;> [simp [MvPolynomial.esymm_zero]; simp [MvPolynomial.esymm_one];
      simpa using esymm_fin_eval_of_lt (by omega : 1 < k + 2) (fun _ : Fin 1 ↦ x₀)]
  simp only [map_mul, MvPolynomial.eval_rename,
    show ((Fin.cons (α := fun _ ↦ ℝ) x₀ (fun j ↦ s * u j)) ∘ ⇑e) ∘ Sum.inl = fun _ ↦ x₀ by
      ext _; simp [e],
    show ((Fin.cons (α := fun _ ↦ ℝ) x₀ (fun j ↦ s * u j)) ∘ ⇑e) ∘ Sum.inr = fun j ↦ s * u j by
      ext _; simp [e],
    hl, esymm_eval_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.sub_zero, ↓reduceIte, one_ne_zero, zero_add]
  rw [Finset.sum_eq_zero fun i _ ↦ by simp]; ring

private lemma esymm_finSum_ones_sq (p q k : ℕ) (w : Fin q → ℤ) :
    (MvPolynomial.esymm (Fin (p + q)) ℝ k).eval
        (fun j ↦ Sum.elim (fun _ : Fin p ↦ (1 : ℝ)) (fun i : Fin q ↦ (w i : ℝ) ^ 2)
          (finSumFinEquiv.symm j)) =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.choose p (k - i) : ℝ) *
          (MvPolynomial.esymm (Fin q) ℝ i).eval (fun r ↦ (w r : ℝ) ^ 2) := by
  rw [← MvPolynomial.rename_esymm _ ℝ k finSumFinEquiv, MvPolynomial.eval_rename,
    TauCeti.esymm_sum_type, map_sum]
  simp only [map_mul, MvPolynomial.eval_rename,
    show ((fun j ↦ Sum.elim (fun _ : Fin p ↦ (1 : ℝ)) (fun i : Fin q ↦ (w i : ℝ) ^ 2)
        (finSumFinEquiv.symm j)) ∘ ⇑finSumFinEquiv) ∘ Sum.inl = fun _ ↦ (1 : ℝ) by ext _; simp,
    show ((fun j ↦ Sum.elim (fun _ : Fin p ↦ (1 : ℝ)) (fun i : Fin q ↦ (w i : ℝ) ^ 2)
        (finSumFinEquiv.symm j)) ∘ ⇑finSumFinEquiv) ∘ Sum.inr = fun r ↦ (w r : ℝ) ^ 2 by
      ext _; simp,
    esymm_eval_ones, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_range_reflect (fun i ↦ (Nat.choose p i : ℝ) *
    (MvPolynomial.esymm (Fin q) ℝ (k - i)).eval (fun r ↦ (w r : ℝ) ^ 2)) (k + 1)]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hi)]

private lemma windingK_cast {d m : ℕ} (h : m = d / 2) (n : ℕ) (w : Fin m → ℤ) :
    windingK d n (w ∘ Fin.cast h.symm) =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose (if Even d then d / 2 - 1 else d / 2) (n - i) : ℝ) *
          (MvPolynomial.esymm (Fin m) ℝ i).eval (fun k ↦ (w k : ℝ) ^ 2) := by
  subst h; rfl

private lemma esymm_hedgehogEigen_aux {d p N n : ℕ} (hn : 1 ≤ n) (hd : p + N + 1 = d)
    (hdiv : N = d / 2) (hpar : (if Even d then d / 2 - 1 else d / 2) = p)
    (lam : Fin d → ℝ) (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ)
    (hlam : ∀ k : Fin d, lam k = if h0 : k.val = 0 then xiDeriv ^ 2
      else if h : k.val < p + 1 then sinDivR ^ 2
      else have := k.isLt; (w ⟨k.val - (p + 1), by omega⟩ : ℝ) ^ 2 * sinDivR ^ 2) :
    (MvPolynomial.esymm (Fin d) ℝ n).eval lam =
      xiDeriv ^ 2 * sinDivR ^ (2 * (n - 1)) * windingK d (n - 1) (w ∘ Fin.cast hdiv.symm) +
        sinDivR ^ (2 * n) * windingK d n (w ∘ Fin.cast hdiv.symm) := by
  let e : Fin ((p + N) + 1) ≃ Fin d := finCongr hd
  let u : Fin (p + N) → ℝ := fun j ↦
    Sum.elim (fun _ : Fin p ↦ (1 : ℝ)) (fun i : Fin N ↦ (w i : ℝ) ^ 2) (finSumFinEquiv.symm j)
  have hvec : lam ∘ ⇑e = Fin.cons (α := fun _ ↦ ℝ) (xiDeriv ^ 2) (fun j ↦ sinDivR ^ 2 * u j) := by
    ext k; refine Fin.cases (by simp [e, hlam]) (fun j ↦ ?_) k
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j; rcases x with a | i
    · have := a.isLt
      simp only [Function.comp_apply, Fin.cons_succ, u, finSumFinEquiv_apply_left,
        finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, mul_one, e, finCongr_apply,
        hlam, Fin.val_cast, Fin.val_succ, Fin.val_castAdd]
      split_ifs <;> first | contradiction | omega | rfl
    · have := i.isLt
      simp only [Function.comp_apply, Fin.cons_succ, u, finSumFinEquiv_apply_right,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, e, finCongr_apply,
        hlam, Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
      split_ifs <;> try first | contradiction | omega
      rw [show (⟨p + i.val + 1 - (p + 1), by omega⟩ : Fin N) = i from Fin.ext (by dsimp; omega),
        mul_comm]
  rw [← MvPolynomial.rename_esymm _ ℝ n e, MvPolynomial.eval_rename, hvec, esymm_finCons_mul hn]
  simp_rw [u, esymm_finSum_ones_sq, ← pow_mul, windingK_cast hdiv, hpar]

/-- Splitting of `e_n` on `hedgehogStrainEigenvaluesEven` for `1 ≤ N` and `1 ≤ n`:
`e_n(ξ'², sin² ξ / r², ..., w_k² sin² ξ / r²) =
  (ξ')² (sin ξ / r)^{2(n-1)} {}_{2N}K_{n-1}(w) + (sin ξ / r)^{2n} {}_{2N}K_n(w)`. -/
theorem esymm_hedgehogStrainEigenvaluesEven {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) :
    (MvPolynomial.esymm (Fin (2 * N)) ℝ n).eval
        (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR) =
      xiDeriv ^ 2 * sinDivR ^ (2 * (n - 1)) *
          windingK (2 * N) (n - 1) (w ∘ Fin.cast (by omega)) +
        sinDivR ^ (2 * n) * windingK (2 * N) n (w ∘ Fin.cast (by omega)) :=
  esymm_hedgehogEigen_aux hn (p := N - 1) (by omega) (by omega)
    (by simp [even_two_mul N, show (2 * N) / 2 = N by omega]) _ w xiDeriv sinDivR fun k ↦ by
      simp only [hedgehogStrainEigenvaluesEven_apply, Nat.sub_add_cancel hN]

/-- Splitting of `e_n` on `hedgehogStrainEigenvaluesOdd` for `1 ≤ n`:
`e_n(ξ'², sin² ξ / r², ..., w_k² sin² ξ / r²) =
  (ξ')² (sin ξ / r)^{2(n-1)} {}_{2N+1}K_{n-1}(w) + (sin ξ / r)^{2n} {}_{2N+1}K_n(w)`. -/
theorem esymm_hedgehogStrainEigenvaluesOdd {N n : ℕ} (hn : 1 ≤ n)
    (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) :
    (MvPolynomial.esymm (Fin (2 * N + 1)) ℝ n).eval
        (hedgehogStrainEigenvaluesOdd N w xiDeriv sinDivR) =
      xiDeriv ^ 2 * sinDivR ^ (2 * (n - 1)) *
          windingK (2 * N + 1) (n - 1) (w ∘ Fin.cast (by omega)) +
        sinDivR ^ (2 * n) * windingK (2 * N + 1) n (w ∘ Fin.cast (by omega)) :=
  esymm_hedgehogEigen_aux hn (p := N) (by omega) (by omega)
    (by simp [Nat.not_even_iff_odd.mpr ⟨N, rfl⟩, show (2 * N + 1) / 2 = N by omega])
    _ w xiDeriv sinDivR fun k ↦ by simp only [hedgehogStrainEigenvaluesOdd_apply]

private lemma generalizedSkyrmeLagrangian_hedgehog_aux {d : ℕ} (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (gInv : Fin d → ℝ) (xiDeriv sinDivR : ℝ)
    (w : Fin (d / 2) → ℤ)
    (heig : ∀ n ∈ Finset.Icc 1 d,
      (MvPolynomial.esymm (Fin d) ℝ n).eval
          (Matrix.isHermitian_rightCauchyGreen (weightedJacobian J gInv)).eigenvalues =
        xiDeriv ^ 2 * sinDivR ^ (2 * (n - 1)) * windingK d (n - 1) w +
          sinDivR ^ (2 * n) * windingK d n w) :
    generalizedSkyrmeLagrangian d γ₀ γ V (weightedJacobian J gInv) =
      -(xiDeriv ^ 2 * ∑ n ∈ Finset.Icc 1 d,
          γ n * sinDivR ^ (2 * (n - 1)) * windingK d (n - 1) w +
        γ₀ * V +
        ∑ n ∈ Finset.Icc 1 d, γ n * sinDivR ^ (2 * n) * windingK d n w) := by
  rw [generalizedSkyrmeLagrangian_eq_esymm, show (∑ n ∈ Finset.Icc 1 d, γ n *
    (MvPolynomial.esymm (Fin d) ℝ n).eval
      (Matrix.isHermitian_rightCauchyGreen (weightedJacobian J gInv)).eigenvalues) =
    xiDeriv ^ 2 * ∑ n ∈ Finset.Icc 1 d, γ n * sinDivR ^ (2 * (n - 1)) * windingK d (n - 1) w +
      ∑ n ∈ Finset.Icc 1 d, γ n * sinDivR ^ (2 * n) * windingK d n w by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [heig n hn]; ring]; ring

/-- Effective static Skyrme Lagrangian (eq. (192) of `arXiv:2108.08694v3`) for the
even-dimensional hedgehog ansatz on the regular locus under any inverse diagonal metric matching
`g^{kk}`. -/
theorem generalizedSkyrmeLagrangian_hedgehogEven_of_inv {N : ℕ} (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    {ξ : ℝ → ℝ} {w : Fin N → ℤ} {r : ℝ} {θ : Fin (N - 1) → ℝ} (φ : Fin N → ℝ)
    {gInv : Fin (2 * N) → ℝ}
    (hg : ∀ k : Fin (2 * N), gInv k =
      (if h0 : k.val = 0 then 1
       else if h : k.val < N then
         r ^ 2 * ∏ c : Fin (N - 1) with c.val < k.val - 1, Real.sin (θ c) ^ 2
       else
         have := k.isLt; r ^ 2 * polysphericalCosineEven N θ ⟨k.val - N, by omega⟩ ^ 2)⁻¹)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) :
    generalizedSkyrmeLagrangian (2 * N) γ₀ γ V
        (weightedJacobian (hedgehogJacobianEven N ξ w r θ φ) gInv) =
      -(deriv ξ r ^ 2 * ∑ n ∈ Finset.Icc 1 (2 * N),
          γ n * (Real.sin (ξ r) / r) ^ (2 * (n - 1)) *
            windingK (2 * N) (n - 1) (w ∘ Fin.cast (by omega)) +
        γ₀ * V +
        ∑ n ∈ Finset.Icc 1 (2 * N),
          γ n * (Real.sin (ξ r) / r) ^ (2 * n) *
            windingK (2 * N) n (w ∘ Fin.cast (by omega))) := by
  refine generalizedSkyrmeLagrangian_hedgehog_aux γ₀ γ V (hedgehogJacobianEven N ξ w r θ φ) gInv
    (deriv ξ r) (Real.sin (ξ r) / r) (w ∘ Fin.cast (by omega)) fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  rw [esymm_eigenvalues_hedgehogEven_of_inv hn.2 φ hg hr hsin hcos hξ,
    esymm_hedgehogStrainEigenvaluesEven (by omega) hn.1]

/-- Effective static Skyrme Lagrangian (eq. (192) of `arXiv:2108.08694v3`) for the
odd-dimensional hedgehog ansatz on the regular locus under any inverse diagonal metric matching
`g^{kk}`. -/
theorem generalizedSkyrmeLagrangian_hedgehogOdd_of_inv {N : ℕ} (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    {ξ : ℝ → ℝ} {w : Fin N → ℤ} {r : ℝ} {θ : Fin N → ℝ} (φ : Fin N → ℝ)
    {gInv : Fin (2 * N + 1) → ℝ}
    (hg : ∀ k : Fin (2 * N + 1), gInv k =
      (if h0 : k.val = 0 then 1
       else if h : k.val < N + 1 then
         r ^ 2 * ∏ c : Fin N with c.val < k.val - 1, Real.sin (θ c) ^ 2
       else
         have := k.isLt
         r ^ 2 * polysphericalCosineOdd N θ ⟨k.val - (N + 1) + 1, by omega⟩ ^ 2)⁻¹)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) :
    generalizedSkyrmeLagrangian (2 * N + 1) γ₀ γ V
        (weightedJacobian (hedgehogJacobianOdd N ξ w r θ φ) gInv) =
      -(deriv ξ r ^ 2 * ∑ n ∈ Finset.Icc 1 (2 * N + 1),
          γ n * (Real.sin (ξ r) / r) ^ (2 * (n - 1)) *
            windingK (2 * N + 1) (n - 1) (w ∘ Fin.cast (by omega)) +
        γ₀ * V +
        ∑ n ∈ Finset.Icc 1 (2 * N + 1),
          γ n * (Real.sin (ξ r) / r) ^ (2 * n) *
            windingK (2 * N + 1) n (w ∘ Fin.cast (by omega))) := by
  refine generalizedSkyrmeLagrangian_hedgehog_aux γ₀ γ V (hedgehogJacobianOdd N ξ w r θ φ) gInv
    (deriv ξ r) (Real.sin (ξ r) / r) (w ∘ Fin.cast (by omega)) fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  rw [esymm_eigenvalues_hedgehogOdd_of_inv hn.2 φ hg hr hsin hcos hξ,
    esymm_hedgehogStrainEigenvaluesOdd hn.1]

end Papers.arxiv_2108_08694
