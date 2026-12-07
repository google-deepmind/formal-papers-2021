module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Marinov, "Exponentially sized
   pointsets with angles less than 61 degrees", arXiv:2110.02415 (v2),
   https://arxiv.org/abs/2110.02415. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02415.Defs
public import Papers.arxiv_2110_02415.UpperBound

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card

/-!
# Small-$c$ Upper Bound and Disproof of Theorem 1.1 and the Linear Asymptotic Claim

This module proves an elementary Alon–Welch tensor-rank upper bound on $g_{\pi / 3 + c}(d)$ for
small $c > 0$ and uses it to refute the small-$c$ linear exponential growth claims of Miroslav
Marinov, *Exponentially sized pointsets with angles less than 61 degrees* (`arXiv:2110.02415v2`),
even under arbitrarily small $c > 0$ and bounded $\delta \in (0, 0.0094)$.

## Main declarations

- `Papers.arxiv_2110_02415.card_le_two_mul_choose_of_abs_inner_le`: Alon–Welch tensor-lift
  Cauchy–Schwarz cardinality bound $|T| \le 2 \binom{d + m - 1}{m}$ for nearly orthogonal unit
  vectors in $\mathbb{R}^d$ satisfying $\binom{d + m - 1}{m} \varepsilon^{2 m} \le 1 / 2$.
- `Papers.arxiv_2110_02415.choose_add_sub_one_le_three_mul_div_pow`: elementary binomial upper
  bound $\binom{d + m - 1}{m} \le (3 (d + m) / m)^m$ for all $d \in \mathbb{N}$ and $m \ge 1$.
- `Papers.arxiv_2110_02415.exists_unit_finset_abs_inner_le_of_isMaxAngleLe`: Jung-enclosure and
  radial-shell pigeonhole reduction of any finite $(\pi / 3 + c)$-angle-bounded set ($c \in
  (0, 1 / 100)$) to either a constant-size shell or a dense spherical shell of unit vectors with
  pairwise inner products bounded in magnitude by $\varepsilon = 10 c / (1 - 10 c)$.
- `Papers.arxiv_2110_02415.eventually_maxAngleCard_le_small_c`,
  `Papers.arxiv_2110_02415.eventually_strictMaxAngleCard_le_small_c`: high-dimensional small-$c$
  upper bounds showing $f_{\pi / 3 + c}(d) \le g_{\pi / 3 + c}(d) \le 2 \lceil 1 / (2 c) \rceil
  (3 / (8 \varepsilon^2))^{\lceil 10 \varepsilon^2 d \rceil}$ for $c \in (0, 1 / 100)$.
- `Papers.arxiv_2110_02415.exists_small_c_maxAngleCard_lt_one_add_mul`,
  `Papers.arxiv_2110_02415.eventually_maxAngleCard_lt_linear_at_witness`: for every $\kappa > 0$
  and $\varepsilon_0 > 0$, there exists $c \in (0, \varepsilon_0)$ with
  $g_{\pi / 3 + c}(d) < (1 + \kappa c)^d$ for all sufficiently large $d$ (explicitly witnessed at
  $c = 1 / (10 (10^{12} + 1))$ and $\delta = 10^{-4}$).
- `Papers.arxiv_2110_02415.not_eventually_linear_growth_small_c`,
  `Papers.arxiv_2110_02415.not_eventually_strict_linear_growth_small_c`,
  `Papers.arxiv_2110_02415.not_eventually_strictMaxAngleCard_gt_small_c_and_small_delta`,
  `Papers.arxiv_2110_02415.not_theorem_exp_bounds_strict`,
  `Papers.arxiv_2110_02415.not_theorem_exp_bounds_weak`: formal refutations of the abstract and
  introduction asymptotic $f_{\pi / 3 + c}(d) = (1 + \Theta(c))^d$ (`main.tex:180, 194`) and of
  `\label{theorem:exp-bounds}` (`main.tex:195–202`) under all standing hypotheses ($d \ge 2$,
  $c \in (0, 1)$, $\delta > 0$), including when restricted to $c \in (0, \varepsilon_0)$ and
  $\delta \in (0, 0.0094)$.
- `Papers.arxiv_2110_02415.standing_hypotheses_nonvacuous`: simultaneous non-vacuity witness
  inhabiting all standing and local hypotheses of the paper on canonical carriers alongside the
  eventual violation of `\label{theorem:exp-bounds}`.

## Source correspondence

- `main.tex` (`arXiv:2110.02415v2`):
  - Abstract (`main.tex:180`) and Section 1 inline claim (`main.tex:194`):
    $f_{\pi / 3 + c}(d) = (1 + \Theta(c))^d$ for sufficiently small $c > 0$
    (`not_eventually_linear_growth_small_c`, `not_eventually_strict_linear_growth_small_c`).
  - Section 1, `\label{theorem:exp-bounds}` (`main.tex:195–202`):
    `not_eventually_strictMaxAngleCard_gt_small_c_and_small_delta`, `not_theorem_exp_bounds_strict`,
    `not_theorem_exp_bounds_weak`, `eventually_maxAngleCard_lt_linear_at_witness`.

## Formalization Notes

See `README.md#formalization-notes` (Item 4): the Alon–Welch tensor-rank upper bound
`eventually_maxAngleCard_le_small_c` proves
$g_{\pi / 3 + c}(d) \le (1 + O(c^2 \log(1 / c)))^d$ for small $c > 0$, showing that
`\label{theorem:exp-bounds}` (`main.tex:195–202`) and the small-$c$ linear asymptotic
$f_{\pi / 3 + c}(d) = (1 + \Theta(c))^d$ (`main.tex:180, 194`) are false as $c \to 0^+$, even
when $\delta \in (0, 0.0094)$ is bounded (`not_theorem_exp_bounds_strict`,
`not_theorem_exp_bounds_weak`,
`not_eventually_strictMaxAngleCard_gt_small_c_and_small_delta`,
`not_eventually_linear_growth_small_c`, `not_eventually_strict_linear_growth_small_c`),
jointly witnessed non-vacuously by `standing_hypotheses_nonvacuous`.
-/

public section

namespace Papers.arxiv_2110_02415

open Filter Metric Set
open scoped Finset RealInnerProductSpace

/-! ### Alon–Welch Tensor-Rank Bound via Symmetric Power Trace -/

private lemma multiset_prod_map_mul {α : Type*} (s : Multiset α) (f g : α → ℝ) :
    (s.map fun i ↦ f i * g i).prod = (s.map f).prod * (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]; ring

private lemma sum_vLift_mul_eq_inner_pow {d m : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Sym (Fin d) m,
      (Real.sqrt (k.1.countPerms : ℝ) * (k.1.map u.ofLp).prod) *
        (Real.sqrt (k.1.countPerms : ℝ) * (k.1.map v.ofLp).prod) =
      ⟪u, v⟫ ^ m := by
  have hinner : ∑ i : Fin d, u.ofLp i * v.ofLp i = ⟪u, v⟫ := by
    rw [real_inner_comm, PiLp.inner_apply]
    simp [RCLike.inner_apply]
  rw [← hinner, Finset.sum_pow, Finset.sym_univ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc (Real.sqrt (k.1.countPerms : ℝ) * (k.1.map u.ofLp).prod) *
        (Real.sqrt (k.1.countPerms : ℝ) * (k.1.map v.ofLp).prod)
      = (Real.sqrt (k.1.countPerms : ℝ) * Real.sqrt (k.1.countPerms : ℝ)) *
          ((k.1.map u.ofLp).prod * (k.1.map v.ofLp).prod) := by ring
    _ = (k.1.countPerms : ℝ) * (k.1.map fun i ↦ u.ofLp i * v.ofLp i).prod := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _), multiset_prod_map_mul]

/-- **Alon–Welch Tensor-Lift Bound**: if $T \subseteq \mathbb{R}^d$ is a finite set of unit
vectors with $|\langle u, v \rangle| \le \varepsilon$ for all distinct $u, v \in T$, and
$\binom{d + m - 1}{m} \varepsilon^{2 m} \le 1 / 2$, then $|T| \le 2 \binom{d + m - 1}{m}$. -/
theorem card_le_two_mul_choose_of_abs_inner_le {d m : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hnorm : ∀ u ∈ T, ‖u‖ = 1)
    (hinner : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → |⟪u, v⟫| ≤ ε)
    (hεm : ((d + m - 1).choose m : ℝ) * ε ^ (2 * m) ≤ 1 / 2) :
    #T ≤ 2 * (d + m - 1).choose m := by
  classical
  by_cases hT1 : #T ≤ 1
  · rcases Nat.eq_zero_or_pos #T with h0 | hpos
    · omega
    · have hT_eq1 : #T = 1 := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      have hd1 : 1 ≤ d := by
        by_contra hd0
        have hd_eq : d = 0 := by omega
        subst hd_eq
        have hu0 : u = 0 := Subsingleton.elim u 0
        have h1 := hnorm u hu
        rw [hu0, norm_zero] at h1
        norm_num at h1
      have hch_pos : 1 ≤ (d + m - 1).choose m := Nat.choose_pos (by omega)
      omega
  have hT_pos : (0 : ℝ) < (#T : ℝ) := by exact_mod_cast (by omega : 0 < #T)
  let V : EuclideanSpace ℝ (Fin d) → Sym (Fin d) m → ℝ := fun u k ↦
    Real.sqrt (k.1.countPerms : ℝ) * (k.1.map u.ofLp).prod
  let G : Sym (Fin d) m → Sym (Fin d) m → ℝ := fun k l ↦ ∑ u ∈ T, V u k * V u l
  have hdiag_u : ∀ u ∈ T, ∑ k : Sym (Fin d) m, V u k * V u k = 1 := fun u hu ↦ by
    rw [sum_vLift_mul_eq_inner_pow, real_inner_self_eq_norm_sq, hnorm u hu, one_pow, one_pow]
  have htrace : ∑ k : Sym (Fin d) m, G k k = (#T : ℝ) := by
    calc ∑ k : Sym (Fin d) m, ∑ u ∈ T, V u k * V u k
        = ∑ u ∈ T, ∑ k : Sym (Fin d) m, V u k * V u k := Finset.sum_comm
      _ = ∑ _u ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun u hu ↦ hdiag_u u hu
      _ = (#T : ℝ) := by simp
  have hcard_sym : Fintype.card (Sym (Fin d) m) = (d + m - 1).choose m := by
    simpa [Fintype.card_fin] using Sym.card_sym_eq_choose (α := Fin d) m
  have hcs : (#T : ℝ) ^ 2 ≤ ((d + m - 1).choose m : ℝ) * ∑ k : Sym (Fin d) m, G k k ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Sym (Fin d) m)))
      (f := fun k ↦ G k k)
    rw [Finset.card_univ, hcard_sym, htrace] at hsq
    exact hsq
  have hdiag_le_frob :
      ∑ k : Sym (Fin d) m, G k k ^ 2 ≤ ∑ k : Sym (Fin d) m, ∑ l : Sym (Fin d) m, G k l ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact Finset.single_le_sum (f := fun l ↦ G k l ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)
  have hfrob_eq :
      ∑ k : Sym (Fin d) m, ∑ l : Sym (Fin d) m, G k l ^ 2 =
        ∑ u ∈ T, ∑ v ∈ T, ⟪u, v⟫ ^ (2 * m) := by
    have hstep : ∀ k l : Sym (Fin d) m,
        G k l ^ 2 = ∑ u ∈ T, ∑ v ∈ T, (V u k * V v k) * (V u l * V v l) := fun k l ↦ by
      dsimp [G]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    calc ∑ k : Sym (Fin d) m, ∑ l : Sym (Fin d) m, G k l ^ 2
        = ∑ k : Sym (Fin d) m, ∑ l : Sym (Fin d) m,
            ∑ u ∈ T, ∑ v ∈ T, (V u k * V v k) * (V u l * V v l) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hstep k l
      _ = ∑ k : Sym (Fin d) m, ∑ u ∈ T, ∑ v ∈ T, ∑ l : Sym (Fin d) m,
            (V u k * V v k) * (V u l * V v l) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ u ∈ T, ∑ v ∈ T, ∑ k : Sym (Fin d) m, ∑ l : Sym (Fin d) m,
            (V u k * V v k) * (V u l * V v l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ u ∈ T, ∑ v ∈ T, ⟪u, v⟫ ^ (2 * m) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          have hprod :
              ∑ k : Sym (Fin d) m, ∑ l : Sym (Fin d) m, (V u k * V v k) * (V u l * V v l) =
                (∑ k : Sym (Fin d) m, V u k * V v k) *
                  (∑ l : Sym (Fin d) m, V u l * V v l) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
          rw [hprod, sum_vLift_mul_eq_inner_pow, ← sq, ← pow_mul, mul_comm m 2]
  have hinner_sum_le :
      ∑ u ∈ T, ∑ v ∈ T, ⟪u, v⟫ ^ (2 * m) ≤ (#T : ℝ) + (#T : ℝ) ^ 2 * ε ^ (2 * m) := by
    have hdiag_split :
        ∑ u ∈ T, ∑ v ∈ T, ⟪u, v⟫ ^ (2 * m) =
          (#T : ℝ) + ∑ u ∈ T, ∑ v ∈ T.erase u, ⟪u, v⟫ ^ (2 * m) := by
      have h1 : ∀ u ∈ T, ∑ v ∈ T, ⟪u, v⟫ ^ (2 * m) =
          1 + ∑ v ∈ T.erase u, ⟪u, v⟫ ^ (2 * m) := fun u hu ↦ by
        rw [← Finset.add_sum_erase _ _ hu, real_inner_self_eq_norm_sq, hnorm u hu, one_pow,
          one_pow]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hdiag_split]
    have hoff_le : ∑ u ∈ T, ∑ v ∈ T.erase u, ⟪u, v⟫ ^ (2 * m) ≤
        (#T : ℝ) ^ 2 * ε ^ (2 * m) := by
      have hterm : ∀ u ∈ T, ∀ v ∈ T.erase u, ⟪u, v⟫ ^ (2 * m) ≤ ε ^ (2 * m) := fun u hu v hv ↦ by
        have hvT : v ∈ T := Finset.mem_of_mem_erase hv
        have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
        have habs : |⟪u, v⟫| ≤ ε := hinner u hu v hvT huv
        have hsq : ⟪u, v⟫ ^ (2 * m) = |⟪u, v⟫| ^ (2 * m) := by
          rw [pow_mul, pow_mul, sq_abs]
        rw [hsq]
        exact pow_le_pow_left₀ (abs_nonneg _) habs (2 * m)
      have hsum1 : ∑ u ∈ T, ∑ v ∈ T.erase u, ⟪u, v⟫ ^ (2 * m) ≤
          ∑ u ∈ T, ∑ _v ∈ T.erase u, ε ^ (2 * m) :=
        Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hterm u hu v hv
      have hsum2 : ∑ u ∈ T, ∑ _v ∈ T.erase u, ε ^ (2 * m) ≤
          (#T : ℝ) ^ 2 * ε ^ (2 * m) := by
        have hε2m_nn : 0 ≤ ε ^ (2 * m) := by rw [pow_mul]; positivity
        calc ∑ u ∈ T, ∑ _v ∈ T.erase u, ε ^ (2 * m)
            = ∑ u ∈ T, ((#T - 1 : ℕ) : ℝ) * ε ^ (2 * m) := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              rw [Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul]
          _ = (#T : ℝ) * ((#T - 1 : ℕ) : ℝ) * ε ^ (2 * m) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (#T : ℝ) * (#T : ℝ) * ε ^ (2 * m) := by
              have hle : ((#T - 1 : ℕ) : ℝ) ≤ (#T : ℝ) := by exact_mod_cast Nat.sub_le #T 1
              gcongr
          _ = (#T : ℝ) ^ 2 * ε ^ (2 * m) := by ring
      exact hsum1.trans hsum2
    linarith
  have hmain : (#T : ℝ) ^ 2 ≤
      ((d + m - 1).choose m : ℝ) * ((#T : ℝ) + (#T : ℝ) ^ 2 * ε ^ (2 * m)) := by
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact hdiag_le_frob.trans (hfrob_eq ▸ hinner_sum_le)
  have hT_real : (#T : ℝ) ≤ 2 * ((d + m - 1).choose m : ℝ) := by
    have hmul : (((d + m - 1).choose m : ℝ) * ε ^ (2 * m)) * (#T : ℝ) ^ 2 ≤
        (1 / 2 : ℝ) * (#T : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hεm (sq_nonneg _)
    have hhalf : (#T : ℝ) ^ 2 / 2 ≤ ((d + m - 1).choose m : ℝ) * (#T : ℝ) := by
      linarith
    have hcancel : (#T : ℝ) * ((#T : ℝ) / 2 - ((d + m - 1).choose m : ℝ)) ≤ 0 := by linarith
    have hle_zero : (#T : ℝ) / 2 - ((d + m - 1).choose m : ℝ) ≤ 0 :=
      nonpos_of_mul_nonpos_right hcancel hT_pos
    linarith
  exact_mod_cast hT_real

/-- Elementary upper bound $\binom{d + m - 1}{m} \le \left(\frac{3 (d + m)}{m}\right)^m$ for all
$d \in \mathbb{N}$ and $m \ge 1$. -/
theorem choose_add_sub_one_le_three_mul_div_pow {d m : ℕ} (hm : 1 ≤ m) :
    ((d + m - 1).choose m : ℝ) ≤ (3 * ((d : ℝ) + m) / m) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hch : ((d + m - 1).choose m : ℝ) ≤ ((d + m - 1 : ℕ) : ℝ) ^ m / (m.factorial : ℝ) :=
    Nat.choose_le_pow_div m (d + m - 1)
  have hdm : ((d + m - 1 : ℕ) : ℝ) ≤ (d : ℝ) + (m : ℝ) := by
    have hnat : d + m - 1 ≤ d + m := Nat.sub_le _ 1
    exact_mod_cast hnat
  have hpow_num : ((d + m - 1 : ℕ) : ℝ) ^ m ≤ ((d : ℝ) + m) ^ m :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdm m
  have hexp_le : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ 3 ^ m := by
    have h1 := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
    have h2 : Real.exp (m : ℝ) ≤ 3 ^ m := by
      have hmul : (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
      rw [hmul, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) m
    exact h1.trans h2
  have hinv_fact : 1 / (m.factorial : ℝ) ≤ (3 / (m : ℝ)) ^ m := by
    have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ m := pow_pos hm_pos m
    rw [div_pow, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)) hm_pow_pos]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hexp_le
    linarith [mul_comm (1 : ℝ) ((m : ℝ) ^ m)]
  calc ((d + m - 1).choose m : ℝ)
      ≤ ((d + m - 1 : ℕ) : ℝ) ^ m / (m.factorial : ℝ) := hch
    _ = ((d + m - 1 : ℕ) : ℝ) ^ m * (1 / (m.factorial : ℝ)) := div_eq_mul_one_div _ _
    _ ≤ ((d : ℝ) + m) ^ m * (3 / (m : ℝ)) ^ m :=
        mul_le_mul hpow_num hinv_fact (by positivity) (by positivity)
    _ = (3 * ((d : ℝ) + m) / m) ^ m := by rw [← mul_pow]; ring_nf

/-! ### Jung Enclosure and Radial-Shell Pigeonhole Reduction -/

private lemma diam_finset_image_smul_pos' {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) {r : ℝ}
    (hr : 0 < r) :
    diam ((r • ·) '' (S : Set (EuclideanSpace ℝ (Fin d)))) =
      r * diam (S : Set (EuclideanSpace ℝ (Fin d))) := by
  have hbdd : Bornology.IsBounded (S : Set (EuclideanSpace ℝ (Fin d))) := S.finite_toSet.isBounded
  have hbdd_img : Bornology.IsBounded ((r • ·) '' (S : Set (EuclideanSpace ℝ (Fin d)))) :=
    (S.finite_toSet.image _).isBounded
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (mul_nonneg hr.le diam_nonneg) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hbdd hx hy) hr.le
  · rw [← le_div_iff₀' hr]
    refine diam_le_of_forall_dist_le (div_nonneg diam_nonneg hr.le) fun x hx y hy ↦ ?_
    rw [le_div_iff₀' hr]
    have hle := dist_le_diam_of_mem hbdd_img (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    rwa [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ← dist_eq_norm] at hle

/-- **Jung Enclosure and Shell Pigeonhole Reduction**: for $c \in (0, 1 / 100)$, any finite
pointset $S \subseteq \mathbb{R}^d$ with all angles at most $\pi / 3 + c$ satisfies either
$|S| \le \lceil 1 / (2 c) \rceil (\lceil 2 / c \rceil + 1)$ or $|S| \le \lceil 1 / (2 c) \rceil |T|$
for a finite set $T$ of unit vectors with $|\langle u, v \rangle| \le 10 c / (1 - 10 c)$ for all
distinct $u, v \in T$. -/
theorem exists_unit_finset_abs_inner_le_of_isMaxAngleLe {d : ℕ} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) (1 / 100)) {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : IsMaxAngleLe (Real.pi / 3 + c) (S : Set (EuclideanSpace ℝ (Fin d)))) :
    #S ≤ ⌈1 / (2 * c)⌉₊ * (⌈2 / c⌉₊ + 1) ∨
      ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
        #S ≤ ⌈1 / (2 * c)⌉₊ * #T ∧
        (∀ u ∈ T, ‖u‖ = 1) ∧
        (∀ u ∈ T, ∀ v ∈ T, u ≠ v → |⟪u, v⟫| ≤ 10 * c / (1 - 10 * c)) := by
  classical
  have hc₀ : 0 < c := hc.1
  have hc₁ : c < 1 / 100 := hc.2
  let K : ℕ := ⌈1 / (2 * c)⌉₊
  have hK_pos : 1 ≤ K := Nat.ceil_pos.mpr (by positivity)
  by_cases hcard1 : #S ≤ 1
  · left
    have h1 : 1 ≤ K * (⌈2 / c⌉₊ + 1) := Nat.mul_pos hK_pos (Nat.succ_pos _)
    exact hcard1.trans h1
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
  set D : ℝ := diam (S : Set (EuclideanSpace ℝ (Fin d)))
  have hD_pos : 0 < D :=
    (dist_pos.mpr huv₀).trans_le (dist_le_diam_of_mem S.finite_toSet.isBounded hu₀ hv₀)
  let S₁ : Finset (EuclideanSpace ℝ (Fin d)) := S.image (fun x ↦ D⁻¹ • x)
  have hcard_S₁ : #S₁ = #S :=
    Finset.card_image_of_injective S (smul_right_injective _ (inv_pos.mpr hD_pos).ne')
  have hcoe_S₁ : (S₁ : Set (EuclideanSpace ℝ (Fin d))) =
      (D⁻¹ • ·) '' (S : Set (EuclideanSpace ℝ (Fin d))) := Finset.coe_image
  have hS₁_angle : IsMaxAngleLe (Real.pi / 3 + c) (S₁ : Set (EuclideanSpace ℝ (Fin d))) := by
    rwa [hcoe_S₁, isMaxAngleLe_image_smul _ _ (inv_pos.mpr hD_pos).ne']
  have hS₁_diam : diam (S₁ : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
    rw [hcoe_S₁, diam_finset_image_smul_pos' S (inv_pos.mpr hD_pos), inv_mul_cancel₀ hD_pos.ne']
  obtain ⟨O, hO_ball⟩ := exists_closedBall_jung hS₁_diam
  let S₂ : Finset (EuclideanSpace ℝ (Fin d)) := S₁.image (fun x ↦ x + (-O))
  have hcard_S₂ : #S₂ = #S := by
    rw [← hcard_S₁]
    exact Finset.card_image_of_injective S₁ (add_left_injective (-O))
  have hS₂_norm_sq : ∀ x ∈ S₂, ‖x‖ ^ 2 < 1 / 2 := fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hdist_le : dist p O ≤ Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) + 1))) :=
      mem_closedBall.mp (hO_ball hp)
    have hsq_le : ‖p + (-O)‖ ^ 2 ≤ (d : ℝ) / (2 * ((d : ℝ) + 1)) := by
      calc ‖p + (-O)‖ ^ 2 = dist p O ^ 2 := by rw [dist_eq_norm, sub_eq_add_neg]
        _ ≤ Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) + 1))) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg hdist_le 2
        _ = (d : ℝ) / (2 * ((d : ℝ) + 1)) := Real.sq_sqrt (by positivity)
    have hlt_half : (d : ℝ) / (2 * ((d : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      linarith
    exact hsq_le.trans_lt hlt_half
  have hS₂_dist_le : ∀ x ∈ S₂, ∀ y ∈ S₂, ‖x - y‖ ^ 2 ≤ 1 := fun x hx y hy ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hdpq : dist p q ≤ 1 := by
      simpa [hS₁_diam] using dist_le_diam_of_mem S₁.finite_toSet.isBounded hp hq
    have heq : ‖p + (-O) - (q + (-O))‖ = dist p q := by
      rw [dist_eq_norm]; congr 1; abel
    rw [heq]
    nlinarith [dist_nonneg (x := p) (y := q)]
  have hS₂_dist_gt : ∀ x ∈ S₂, ∀ y ∈ S₂, x ≠ y → 1 - 7 * c < ‖x - y‖ ^ 2 := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p ≠ q := fun h ↦ hxy (by rw [h])
    have hc024 : c ∈ Ioo (0 : ℝ) 0.024 := ⟨hc₀, by linarith⟩
    have hmin := dist_ge_sq_of_isMaxAngleLe_of_diam_eq_one hc024 hS₁_angle hS₁_diam hp hq hpq
    have hdist_gt : 1 - 3.488 * c < dist p q := hmin.2.1.trans_le hmin.2.2
    have hpos : 0 < 1 - 3.488 * c := by linarith
    have hsq_gt : (1 - 3.488 * c) ^ 2 < dist p q ^ 2 :=
      pow_lt_pow_left₀ hdist_gt hpos.le (by norm_num)
    have hsub_gt : 1 - 7 * c < (1 - 3.488 * c) ^ 2 := by
      have hid : (1 - 3.488 * c) ^ 2 - (1 - 7 * c) = 0.024 * c + (3.488 * c) ^ 2 := by ring
      have hpos2 : 0 < 0.024 * c + (3.488 * c) ^ 2 := by positivity
      linarith
    have heq : ‖p + (-O) - (q + (-O))‖ = dist p q := by
      rw [dist_eq_norm]; congr 1; abel
    rw [heq]
    exact hsub_gt.trans hsq_gt
  let bucket : EuclideanSpace ℝ (Fin d) → ℕ := fun x ↦ ⌊‖x‖ ^ 2 / c⌋₊
  have hmaps : (S₂ : Set (EuclideanSpace ℝ (Fin d))).MapsTo bucket (Finset.range K) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_range]
    have hlt : ‖x‖ ^ 2 / c < 1 / (2 * c) := by
      rw [div_lt_div_iff₀ hc₀ (by positivity)]
      nlinarith [hS₂_norm_sq x hx]
    exact Nat.floor_lt_ceil_of_lt_of_pos hlt (by positivity)
  have hpig : ∃ i ∈ Finset.range K, #S₂ ≤ K * #{x ∈ S₂ | bucket x = i} := by
    by_contra hnone
    push Not at hnone
    have hsum_lt :
        ∑ i ∈ Finset.range K, K * #{x ∈ S₂ | bucket x = i} < ∑ _i ∈ Finset.range K, #S₂ :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hK_pos⟩ fun i hi ↦ hnone i hi
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [← Finset.mul_sum, ← hfib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt
    exact (lt_self_iff_false (K * #S₂)).mp hsum_lt
  obtain ⟨i₀, _, hi₀_card⟩ := hpig
  let S₀ : Finset (EuclideanSpace ℝ (Fin d)) := {x ∈ S₂ | bucket x = i₀}
  have hS_le_S₀ : #S ≤ K * #S₀ := by rw [← hcard_S₂]; exact hi₀_card
  have hS₀_nonempty : S₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, mul_zero] at hS_le_S₀
    omega
  let r₀ : ℝ := (i₀ : ℝ) * c
  have hS₀_bounds : ∀ x ∈ S₀, r₀ ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < r₀ + c := fun x hx ↦ by
    have hmem := Finset.mem_filter.mp hx
    have hfl : ⌊‖x‖ ^ 2 / c⌋₊ = i₀ := hmem.2
    have h1 : (i₀ : ℝ) ≤ ‖x‖ ^ 2 / c := by
      rw [← hfl]
      exact Nat.floor_le (by positivity)
    have h2 : ‖x‖ ^ 2 / c < (i₀ : ℝ) + 1 := by
      rw [← hfl]
      exact Nat.lt_floor_add_one (‖x‖ ^ 2 / c)
    rw [le_div_iff₀ hc₀] at h1
    rw [div_lt_iff₀ hc₀] at h2
    exact ⟨h1, by linarith⟩
  have hr₀_lt_half : r₀ < 1 / 2 := by
    obtain ⟨x₀, hx₀⟩ := hS₀_nonempty
    exact (hS₀_bounds x₀ hx₀).1.trans_lt (hS₂_norm_sq x₀ (Finset.mem_filter.mp hx₀).1)
  by_cases hr₀_low : 2 * r₀ < 1 - 10 * c
  · left
    suffices hS₀_small : #S₀ ≤ ⌈2 / c⌉₊ + 1 by
      exact hS_le_S₀.trans (Nat.mul_le_mul_left K hS₀_small)
    by_contra hlarge
    have hm1 : ⌈2 / c⌉₊ + 1 ≤ #S₀ - 1 := by omega
    have hmc_gt : (2 : ℝ) < ((#S₀ - 1 : ℕ) : ℝ) * c := by
      have hceil : (2 / c : ℝ) ≤ (⌈2 / c⌉₊ : ℝ) := Nat.le_ceil _
      have hm1_r : (⌈2 / c⌉₊ : ℝ) + 1 ≤ ((#S₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
      have hlt : 2 / c < ((#S₀ - 1 : ℕ) : ℝ) := by linarith
      rwa [div_lt_iff₀ hc₀] at hlt
    have hgram_nn : (0 : ℝ) ≤ 2 * ‖∑ x ∈ S₀, x‖ ^ 2 := by positivity
    have hgram_eq : 2 * ‖∑ x ∈ S₀, x‖ ^ 2 =
        ∑ x ∈ S₀, (2 * ‖x‖ ^ 2 + ∑ y ∈ S₀.erase x, 2 * ⟪x, y⟫) := by
      rw [← real_inner_self_eq_norm_sq, inner_sum]
      simp only [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Finset.add_sum_erase _ _ hx, real_inner_self_eq_norm_sq]
      simp only [real_inner_comm]
    have hterm_neg : ∀ x ∈ S₀, 2 * ‖x‖ ^ 2 + ∑ y ∈ S₀.erase x, 2 * ⟪x, y⟫ < 0 := by
      intro x hx
      have hxx : 2 * ‖x‖ ^ 2 < 2 := by
        linarith [(hS₀_bounds x hx).2]
      have hxy_le : ∀ y ∈ S₀.erase x, 2 * ⟪x, y⟫ < -c := fun y hy ↦ by
        have hxS₂ : x ∈ S₂ := (Finset.mem_filter.mp hx).1
        have hyS₀ : y ∈ S₀ := Finset.mem_of_mem_erase hy
        have hyS₂ : y ∈ S₂ := (Finset.mem_filter.mp hyS₀).1
        have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        have hdist := hS₂_dist_gt x hxS₂ y hyS₂ hne
        have hnorm_sub := norm_sub_sq_real x y
        linarith [(hS₀_bounds x hx).2, (hS₀_bounds y hyS₀).2]
      have hsum_xy : ∑ y ∈ S₀.erase x, 2 * ⟪x, y⟫ ≤ -(((#S₀ - 1 : ℕ) : ℝ) * c) := by
        calc ∑ y ∈ S₀.erase x, 2 * ⟪x, y⟫
            ≤ ∑ _y ∈ S₀.erase x, (-c) := Finset.sum_le_sum fun y hy ↦ (hxy_le y hy).le
          _ = -(((#S₀ - 1 : ℕ) : ℝ) * c) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hx, nsmul_eq_mul]; ring
      linarith
    have hgram_neg : ∑ x ∈ S₀, (2 * ‖x‖ ^ 2 + ∑ y ∈ S₀.erase x, 2 * ⟪x, y⟫) < 0 :=
      Finset.sum_neg hterm_neg hS₀_nonempty
    linarith
  · push Not at hr₀_low
    right
    have hnorm_sq_lb : ∀ x ∈ S₀, (1 - 10 * c) / 2 ≤ ‖x‖ ^ 2 := fun x hx ↦ by
      linarith [(hS₀_bounds x hx).1]
    have hnorm_pos : ∀ x ∈ S₀, 0 < ‖x‖ := fun x hx ↦ by
      have h10 : 0 < (1 - 10 * c) / 2 := by linarith
      have hsq : 0 < ‖x‖ ^ 2 := h10.trans_le (hnorm_sq_lb x hx)
      exact norm_pos_iff.mpr (fun hx0 ↦ by simp [hx0] at hsq)
    let u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ‖x‖⁻¹ • x
    have hu_norm : ∀ x ∈ S₀, ‖u x‖ = 1 := fun x hx ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (hnorm_pos x hx).ne']
    have hu_inner : ∀ x ∈ S₀, ∀ y ∈ S₀, x ≠ y → |⟪u x, u y⟫| ≤ 10 * c / (1 - 10 * c) := by
      intro x hx y hy hne
      have hxS₂ : x ∈ S₂ := (Finset.mem_filter.mp hx).1
      have hyS₂ : y ∈ S₂ := (Finset.mem_filter.mp hy).1
      have hdist_le : ‖x - y‖ ^ 2 ≤ 1 := hS₂_dist_le x hxS₂ y hyS₂
      have hdist_gt : 1 - 7 * c < ‖x - y‖ ^ 2 := hS₂_dist_gt x hxS₂ y hyS₂ hne
      have hnorm_sub := norm_sub_sq_real x y
      have h2_ub : 2 * ⟪x, y⟫ < 10 * c := by
        linarith [(hS₀_bounds x hx).2, (hS₀_bounds y hy).2]
      have h2_lb : -(10 * c) ≤ 2 * ⟪x, y⟫ := by
        linarith [(hS₀_bounds x hx).1, (hS₀_bounds y hy).1]
      have habs_xy : |⟪x, y⟫| ≤ 5 * c := abs_le.mpr ⟨by linarith, by linarith⟩
      have hprod_lb : (1 - 10 * c) / 2 ≤ ‖x‖ * ‖y‖ := by
        have h10 : 0 ≤ (1 - 10 * c) / 2 := by linarith
        rw [← sq_le_sq₀ h10 (mul_nonneg (norm_nonneg x) (norm_nonneg y)), mul_pow, sq]
        exact mul_le_mul (hnorm_sq_lb x hx) (hnorm_sq_lb y hy) h10 (by positivity)
      have hu_eq : ⟪u x, u y⟫ = ⟪x, y⟫ / (‖x‖ * ‖y‖) := by
        simp only [u, real_inner_smul_left, real_inner_smul_right]
        rw [div_eq_mul_inv, mul_inv]
        ring
      rw [hu_eq, abs_div, abs_of_pos (mul_pos (hnorm_pos x hx) (hnorm_pos y hy))]
      have hdiv1 : |⟪x, y⟫| / (‖x‖ * ‖y‖) ≤ (5 * c) / (‖x‖ * ‖y‖) :=
        div_le_div_of_nonneg_right habs_xy (mul_pos (hnorm_pos x hx) (hnorm_pos y hy)).le
      have hdiv2 : (5 * c) / (‖x‖ * ‖y‖) ≤ (5 * c) / ((1 - 10 * c) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hprod_lb
      have hid : (5 * c) / ((1 - 10 * c) / 2) = 10 * c / (1 - 10 * c) := by
        field_simp
        ring
      exact hdiv1.trans (hdiv2.trans hid.le)
    have hu_inj : Set.InjOn u (S₀ : Set (EuclideanSpace ℝ (Fin d))) := by
      intro x hx y hy heq
      by_contra hne
      have h1 : 1 ≤ 10 * c / (1 - 10 * c) := by
        have hle := hu_inner x hx y hy hne
        rw [heq, real_inner_self_eq_norm_sq, hu_norm y hy, one_pow, abs_one] at hle
        exact hle
      rw [le_div_iff₀ (by linarith)] at h1
      linarith
    refine ⟨S₀.image u, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hu_inj]
      exact hS_le_S₀
    · intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      exact hu_norm x hx
    · intro w₁ hw₁ w₂ hw₂ hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw₂
      exact hu_inner x hx y hy fun h ↦ hne (congrArg u h)

/-! ### High-Dimensional Small-$c$ Upper Bound and Linear-Exponent Disproofs -/

/-- High-dimensional upper bound for $g_{\pi / 3 + c}(d)$ at small $c \in (0, 1 / 100)$: setting
$\varepsilon = 10 c / (1 - 10 c)$, eventually
$g_{\pi / 3 + c}(d) \le 2 \lceil 1 / (2 c) \rceil
(3 / (8 \varepsilon^2))^{\lceil 10 \varepsilon^2 d \rceil}$. -/
theorem eventually_maxAngleCard_le_small_c {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 100)) :
    let ε : ℝ := 10 * c / (1 - 10 * c)
    ∀ᶠ d : ℕ in Filter.atTop,
      (maxAngleCard (Real.pi / 3 + c) d : ℝ) ≤
        2 * (⌈1 / (2 * c)⌉₊ : ℝ) * (3 / (8 * ε ^ 2)) ^ ⌈10 * ε ^ 2 * (d : ℝ)⌉₊ := by
  dsimp only
  set ε : ℝ := 10 * c / (1 - 10 * c)
  have hc₀ : 0 < c := hc.1
  have hc₁ : c < 1 / 100 := hc.2
  have h1m_pos : 0 < 1 - 10 * c := by linarith
  have hε_pos : 0 < ε := div_pos (by positivity) h1m_pos
  have hε_lt : ε < 1 / 9 := by
    dsimp [ε]
    rw [div_lt_iff₀ h1m_pos]
    linarith
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have h10ε2_lt : 10 * ε ^ 2 < 1 / 4 := by nlinarith
  have hbase_gt : 1 < 3 / (8 * ε ^ 2) := by
    rw [one_lt_div (by positivity)]
    nlinarith
  let r : ℝ := 3 / (8 * ε ^ 2) - 1
  have hr_pos : 0 < r := sub_pos.mpr hbase_gt
  let N₀ : ℕ :=
    ⌈max (1 / (10 * ε ^ 2))
      (max (1 / (1 / 4 - 10 * ε ^ 2))
        (((⌈2 / c⌉₊ : ℝ) + 1) / (10 * ε ^ 2 * r)))⌉₊ + 1
  filter_upwards [eventually_ge_atTop N₀] with d hdN
  have hd_ge_N : (N₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdN
  have hceil_N₀ :
      max (1 / (10 * ε ^ 2))
        (max (1 / (1 / 4 - 10 * ε ^ 2))
          (((⌈2 / c⌉₊ : ℝ) + 1) / (10 * ε ^ 2 * r))) ≤ (N₀ : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    dsimp [N₀]
    push_cast
    linarith
  have h1_le_10ε2d : 1 ≤ 10 * ε ^ 2 * (d : ℝ) := by
    have h1 : 1 / (10 * ε ^ 2) ≤ (d : ℝ) :=
      ((le_max_left _ _).trans hceil_N₀).trans hd_ge_N
    rwa [div_le_iff₀' (by positivity)] at h1
  have h1_le_gap : 1 ≤ (1 / 4 - 10 * ε ^ 2) * (d : ℝ) := by
    have h1 : 1 / (1 / 4 - 10 * ε ^ 2) ≤ (d : ℝ) :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans hceil_N₀).trans hd_ge_N
    rwa [div_le_iff₀' (sub_pos.mpr h10ε2_lt)] at h1
  have hshell_le : (⌈2 / c⌉₊ : ℝ) + 1 ≤ 10 * ε ^ 2 * (d : ℝ) * r := by
    have h1 : ((⌈2 / c⌉₊ : ℝ) + 1) / (10 * ε ^ 2 * r) ≤ (d : ℝ) :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans hceil_N₀).trans hd_ge_N
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  let m : ℕ := ⌈10 * ε ^ 2 * (d : ℝ)⌉₊
  have hm_ge1 : 1 ≤ m := by
    exact_mod_cast h1_le_10ε2d.trans (Nat.le_ceil _)
  have hm_ge_10 : 10 * ε ^ 2 * (d : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le_d4 : (m : ℝ) ≤ (d : ℝ) / 4 := by
    have hceil_lt : (m : ℝ) < 10 * ε ^ 2 * (d : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hpi : Real.pi / 3 + c < Real.pi := by linarith [hc₁, Real.two_le_pi]
  obtain ⟨S, hS, hcard_S⟩ := exists_finset_card_eq_maxAngleCard hpi d
  rw [← hcard_S]
  rcases exists_unit_finset_abs_inner_le_of_isMaxAngleLe hc hS with hsmall | ⟨T, hST, hTn, hTi⟩
  · have hpow_ge : (⌈2 / c⌉₊ : ℝ) + 1 ≤ (3 / (8 * ε ^ 2)) ^ m := by
      have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r) m
      have h1r : 1 + r = 3 / (8 * ε ^ 2) := by dsimp [r]; ring
      rw [h1r] at hbern
      have hmr : (⌈2 / c⌉₊ : ℝ) + 1 ≤ 1 + (m : ℝ) * r := by
        have h1 : (10 * ε ^ 2 * (d : ℝ)) * r ≤ (m : ℝ) * r :=
          mul_le_mul_of_nonneg_right hm_ge_10 hr_pos.le
        linarith
      exact hmr.trans hbern
    have hcast : (#S : ℝ) ≤ (⌈1 / (2 * c)⌉₊ : ℝ) * ((⌈2 / c⌉₊ : ℝ) + 1) := by
      exact_mod_cast hsmall
    have h2 : (⌈1 / (2 * c)⌉₊ : ℝ) * ((⌈2 / c⌉₊ : ℝ) + 1) ≤
        2 * (⌈1 / (2 * c)⌉₊ : ℝ) * (3 / (8 * ε ^ 2)) ^ m := by
      nlinarith [show (0 : ℝ) ≤ (⌈1 / (2 * c)⌉₊ : ℝ) from Nat.cast_nonneg _]
    exact hcast.trans h2
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
    have hratio_le : 3 * ((d : ℝ) + m) / m ≤ 3 / (8 * ε ^ 2) := by
      rw [div_le_div_iff₀ hm_pos (by positivity)]
      nlinarith [hm_le_d4, hm_ge_10, hε2_pos]
    have hch_bound : ((d + m - 1).choose m : ℝ) ≤ (3 / (8 * ε ^ 2)) ^ m := by
      refine (choose_add_sub_one_le_three_mul_div_pow hm_ge1).trans ?_
      exact pow_le_pow_left₀ (by positivity) hratio_le m
    have hεm : ((d + m - 1).choose m : ℝ) * ε ^ (2 * m) ≤ 1 / 2 := by
      have h1 : ((d + m - 1).choose m : ℝ) * ε ^ (2 * m) ≤
          (3 / (8 * ε ^ 2)) ^ m * (ε ^ 2) ^ m := by
        rw [pow_mul]
        exact mul_le_mul_of_nonneg_right hch_bound (by positivity)
      have h2 : (3 / (8 * ε ^ 2)) ^ m * (ε ^ 2) ^ m = (3 / 8 : ℝ) ^ m := by
        rw [← mul_pow]
        congr 1
        have := hε2_pos.ne'
        field_simp
      have h3 : (3 / 8 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) m
      have h4 : (1 / 2 : ℝ) ^ m ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      exact h1.trans (h2.le.trans (h3.trans h4))
    have hT_le : #T ≤ 2 * (d + m - 1).choose m :=
      card_le_two_mul_choose_of_abs_inner_le hTn hTi hεm
    have hS_nat : #S ≤ 2 * ⌈1 / (2 * c)⌉₊ * (d + m - 1).choose m := by
      calc #S ≤ ⌈1 / (2 * c)⌉₊ * #T := hST
        _ ≤ ⌈1 / (2 * c)⌉₊ * (2 * (d + m - 1).choose m) := Nat.mul_le_mul_left _ hT_le
        _ = 2 * ⌈1 / (2 * c)⌉₊ * (d + m - 1).choose m := by ring
    have hS_real : (#S : ℝ) ≤ 2 * (⌈1 / (2 * c)⌉₊ : ℝ) * ((d + m - 1).choose m : ℝ) := by
      exact_mod_cast hS_nat
    exact hS_real.trans (mul_le_mul_of_nonneg_left hch_bound (by positivity))

/-- Strict-angle small-$c$ upper bound for $f_{\pi / 3 + c}(d)$ at $c \in (0, 1 / 100)$. -/
theorem eventually_strictMaxAngleCard_le_small_c {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 100)) :
    let ε : ℝ := 10 * c / (1 - 10 * c)
    ∀ᶠ d : ℕ in Filter.atTop,
      (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) ≤
        2 * (⌈1 / (2 * c)⌉₊ : ℝ) * (3 / (8 * ε ^ 2)) ^ ⌈10 * ε ^ 2 * (d : ℝ)⌉₊ := by
  have hpi : Real.pi / 3 + c < Real.pi := by linarith [hc.2, Real.two_le_pi]
  filter_upwards [eventually_maxAngleCard_le_small_c hc] with d hd
  have hfg : (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) ≤
      (maxAngleCard (Real.pi / 3 + c) d : ℝ) := by
    exact_mod_cast strictMaxAngleCard_le_maxAngleCard hpi d
  exact hfg.trans hd

private lemma eventually_maxAngleCard_lt_one_add_mul_of_nat {κ : ℝ} (hκ : 0 < κ) {k : ℕ}
    (hk2 : 2 ≤ k) (hk100 : 100 < 10 * (k ^ 2 + 1)) (hkκ : κ ≤ 10 * ((k : ℝ) ^ 2 + 1))
    (hk1800 : 1800 < κ * (k : ℝ)) :
    let c : ℝ := 1 / (10 * ((k : ℝ) ^ 2 + 1))
    ∀ᶠ d : ℕ in Filter.atTop,
      (maxAngleCard (Real.pi / 3 + c) d : ℝ) < (1 + κ * c) ^ d := by
  dsimp only
  set c : ℝ := 1 / (10 * ((k : ℝ) ^ 2 + 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 + 1 := by positivity
  have hc₀ : 0 < c := by dsimp [c]; positivity
  have hc₁ : c < 1 / 100 := by
    dsimp [c]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) < 10 * ((k : ℝ) ^ 2 + 1) := by exact_mod_cast hk100
    linarith
  have hε_eq : 10 * c / (1 - 10 * c) = 1 / (k : ℝ) ^ 2 := by
    dsimp [c]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hk2_ne : (k : ℝ) ^ 2 + 1 ≠ 0 := hk2_pos.ne'
    field_simp
    ring
  set ε : ℝ := 10 * c / (1 - 10 * c)
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hbase_eq : 3 / (8 * ε ^ 2) = 3 / 8 * (k : ℝ) ^ 4 := by
    rw [hε_eq]; field_simp
  have hbase_gt1 : 1 < 3 / (8 * ε ^ 2) := by
    rw [hbase_eq]
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hpow4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hk_ge2 4
      linarith
    linarith
  have hbase_le_k4 : 3 / (8 * ε ^ 2) ≤ (k : ℝ) ^ 4 := by
    rw [hbase_eq]; linarith [show (0 : ℝ) ≤ (k : ℝ) ^ 4 by positivity]
  have hlog_base_le : Real.log (3 / (8 * ε ^ 2)) ≤ 4 * (k : ℝ) := by
    have h1 : Real.log (3 / (8 * ε ^ 2)) ≤ Real.log ((k : ℝ) ^ 4) :=
      Real.log_le_log (zero_lt_one.trans hbase_gt1) hbase_le_k4
    have h2 : Real.log ((k : ℝ) ^ 4) = 4 * Real.log (k : ℝ) := by
      rw [Real.log_pow]; norm_num
    have h3 : Real.log (k : ℝ) ≤ (k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hk_pos]
    linarith
  have hlog_base_nn : 0 ≤ Real.log (3 / (8 * ε ^ 2)) := Real.log_nonneg hbase_gt1.le
  have hlog1p_lb : 45 / (k : ℝ) ^ 3 < Real.log (1 + κ * c) := by
    have hκc_pos : 0 < κ * c := mul_pos hκ hc₀
    have hκc_le1 : κ * c ≤ 1 := by
      dsimp [c]
      rw [mul_one_div, div_le_one (by positivity)]
      exact hkκ
    have hinv : Real.log ((1 + κ * c)⁻¹) ≤ (1 + κ * c)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
    rw [Real.log_inv] at hinv
    have hlog_ge : κ * c / (1 + κ * c) ≤ Real.log (1 + κ * c) := by
      have heq : 1 - (1 + κ * c)⁻¹ = κ * c / (1 + κ * c) := by
        have hne : 1 + κ * c ≠ 0 := by linarith
        field_simp
        ring
      linarith
    have hhalf : κ * c / 2 ≤ κ * c / (1 + κ * c) :=
      div_le_div_of_nonneg_left hκc_pos.le (by linarith) (by linarith)
    have hk_sq : (k : ℝ) ^ 2 + 1 ≤ 2 * (k : ℝ) ^ 2 := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    have hc_lb : 1 / (20 * (k : ℝ) ^ 2) ≤ c := by
      dsimp [c]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hκ_step : κ / (40 * (k : ℝ) ^ 2) ≤ κ * c / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hc_lb hκ.le
      calc κ / (40 * (k : ℝ) ^ 2) = κ * (1 / (20 * (k : ℝ) ^ 2)) / 2 := by ring
        _ ≤ κ * c / 2 := by linarith
    have h45 : 45 / (k : ℝ) ^ 3 < κ / (40 * (k : ℝ) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : 1800 * (k : ℝ) ^ 2 < κ * (k : ℝ) ^ 3 := by
        calc 1800 * (k : ℝ) ^ 2 < (κ * (k : ℝ)) * (k : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_right hk1800 (by positivity)
          _ = κ * (k : ℝ) ^ 3 := by ring
      linarith
    linarith
  set C : ℝ := 2 * (⌈1 / (2 * c)⌉₊ : ℝ)
  have hC_pos : 0 < C := by
    have hceil : (1 : ℝ) ≤ (⌈1 / (2 * c)⌉₊ : ℝ) := by
      exact_mod_cast Nat.ceil_pos.mpr (by positivity : 0 < 1 / (2 * c))
    dsimp [C]; linarith
  let N₁ : ℕ := ⌈max (1 / ε ^ 2) (Real.log C * (k : ℝ) ^ 3)⌉₊ + 1
  have hpi : Real.pi / 3 + c < Real.pi := by linarith [hc₁, Real.two_le_pi]
  filter_upwards [eventually_maxAngleCard_le_small_c ⟨hc₀, hc₁⟩,
    eventually_ge_atTop N₁] with d hd_bound hdN
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge_N : (N₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdN
  have hceil_N₁ : max (1 / ε ^ 2) (Real.log C * (k : ℝ) ^ 3) ≤ (N₁ : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    dsimp [N₁]
    push_cast
    linarith
  have h1_le_ε2d : 1 ≤ ε ^ 2 * (d : ℝ) := by
    have h1 : 1 / ε ^ 2 ≤ (d : ℝ) := (le_max_left _ _).trans (hceil_N₁.trans hd_ge_N)
    rwa [div_le_iff₀' (sq_pos_of_pos hε_pos)] at h1
  have hlogC_le : Real.log C ≤ (1 / (k : ℝ) ^ 3) * (d : ℝ) := by
    have h1 : Real.log C * (k : ℝ) ^ 3 ≤ (d : ℝ) :=
      (le_max_right _ _).trans (hceil_N₁.trans hd_ge_N)
    calc Real.log C = (Real.log C * (k : ℝ) ^ 3) / (k : ℝ) ^ 3 := by
          have hk3 : (k : ℝ) ^ 3 ≠ 0 := by positivity
          field_simp
      _ ≤ (d : ℝ) / (k : ℝ) ^ 3 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = (1 / (k : ℝ) ^ 3) * (d : ℝ) := by ring
  have hm_lt : (⌈10 * ε ^ 2 * (d : ℝ)⌉₊ : ℝ) ≤ 11 * ε ^ 2 * (d : ℝ) := by
    have hceil_lt : (⌈10 * ε ^ 2 * (d : ℝ)⌉₊ : ℝ) < 10 * ε ^ 2 * (d : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hm_mul_log_le :
      (⌈10 * ε ^ 2 * (d : ℝ)⌉₊ : ℝ) * Real.log (3 / (8 * ε ^ 2)) ≤
        (44 / (k : ℝ) ^ 3) * (d : ℝ) := by
    calc (⌈10 * ε ^ 2 * (d : ℝ)⌉₊ : ℝ) * Real.log (3 / (8 * ε ^ 2))
        ≤ (11 * ε ^ 2 * (d : ℝ)) * (4 * (k : ℝ)) :=
          mul_le_mul hm_lt hlog_base_le hlog_base_nn (by positivity)
      _ = (44 * (k : ℝ) * ε ^ 2) * (d : ℝ) := by ring
      _ = (44 / (k : ℝ) ^ 3) * (d : ℝ) := by
          rw [hε_eq]
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          field_simp
  have hmax_pos : (0 : ℝ) < (maxAngleCard (Real.pi / 3 + c) d : ℝ) := by
    have h2 : 2 ≤ maxAngleCard (Real.pi / 3 + c) d := two_le_maxAngleCard hpi (by omega)
    exact_mod_cast (by omega : 0 < maxAngleCard (Real.pi / 3 + c) d)
  have hlog_ub :
      Real.log (maxAngleCard (Real.pi / 3 + c) d : ℝ) ≤ (45 / (k : ℝ) ^ 3) * (d : ℝ) := by
    have hle1 : Real.log (maxAngleCard (Real.pi / 3 + c) d : ℝ) ≤
        Real.log (C * (3 / (8 * ε ^ 2)) ^ ⌈10 * ε ^ 2 * (d : ℝ)⌉₊) :=
      Real.log_le_log hmax_pos hd_bound
    rw [Real.log_mul hC_pos.ne' (pow_pos (zero_lt_one.trans hbase_gt1) _).ne',
      Real.log_pow] at hle1
    have hsum : (1 / (k : ℝ) ^ 3) * (d : ℝ) + (44 / (k : ℝ) ^ 3) * (d : ℝ) =
        (45 / (k : ℝ) ^ 3) * (d : ℝ) := by ring
    linarith
  have hlog_strict :
      Real.log (maxAngleCard (Real.pi / 3 + c) d : ℝ) < Real.log ((1 + κ * c) ^ d) := by
    rw [Real.log_pow]
    have hd_strict : (45 / (k : ℝ) ^ 3) * (d : ℝ) < (d : ℝ) * Real.log (1 + κ * c) := by
      have hm := mul_lt_mul_of_pos_right hlog1p_lb hd_pos
      linarith
    exact hlog_ub.trans_lt hd_strict
  have h1κc_pos : 0 < 1 + κ * c := by positivity
  exact (Real.log_lt_log_iff hmax_pos (pow_pos h1κc_pos d)).mp hlog_strict

/-- For every $\kappa > 0$ and every $\varepsilon_0 > 0$, there exists $c \in (0, \varepsilon_0)$
such that $g_{\pi / 3 + c}(d) < (1 + \kappa c)^d$ for all sufficiently large $d$. Consequently,
no linear-in-$c$ lower bound $(1 + \Theta(c))^d$ can hold as $c \to 0^+$. -/
theorem exists_small_c_maxAngleCard_lt_one_add_mul {κ ε₀ : ℝ} (hκ : 0 < κ) (hε₀ : 0 < ε₀) :
    ∃ c ∈ Ioo (0 : ℝ) ε₀, ∀ᶠ d : ℕ in Filter.atTop,
      (maxAngleCard (Real.pi / 3 + c) d : ℝ) < (1 + κ * c) ^ d := by
  obtain ⟨k, hk⟩ :=
    exists_nat_gt (max (4 : ℝ) (max (1 / ε₀) (max κ (1800 / κ))))
  have hk4 : (4 : ℝ) < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hkε : 1 / ε₀ < (k : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hk
  have hkκ : κ < (k : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hk
  have hk1800 : 1800 / κ < (k : ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hk
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hk100 : 100 < 10 * (k ^ 2 + 1) := by
    have : 4 ≤ k := by
      have : (4 : ℝ) ≤ (k : ℝ) := hk4.le
      exact_mod_cast this
    nlinarith
  have hkκ_le : κ ≤ 10 * ((k : ℝ) ^ 2 + 1) := by nlinarith
  have hk1800_mul : 1800 < κ * (k : ℝ) := (div_lt_iff₀' hκ).mp hk1800
  let c : ℝ := 1 / (10 * ((k : ℝ) ^ 2 + 1))
  have hc₀ : 0 < c := by dsimp [c]; positivity
  have hc_lt : c < ε₀ := by
    dsimp [c]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
    have h1 : 1 / ε₀ < 10 * ((k : ℝ) ^ 2 + 1) := by nlinarith
    rwa [one_div_lt (by positivity) hε₀]
  exact ⟨c, ⟨hc₀, hc_lt⟩, eventually_maxAngleCard_lt_one_add_mul_of_nat hκ hk2 hk100 hkκ_le
    hk1800_mul⟩

/-- Explicit small-$c$ counterexample witness: at $c = 1 / (10 (10^{12} + 1)) \in (0, 0.02)$ and
$\delta = 10^{-4} \in (0, 0.0094)$, $g_{\pi / 3 + c}(d) < (1 + (0.0094 - \delta) c)^d$ holds for
all sufficiently large $d$. -/
theorem eventually_maxAngleCard_lt_linear_at_witness :
    let c : ℝ := 1 / (10 * ((10 ^ 6 : ℝ) ^ 2 + 1))
    let δ : ℝ := 1 / 10000
    c ∈ Ioo (0 : ℝ) 0.02 ∧ δ ∈ Ioo (0 : ℝ) 0.0094 ∧
      ∀ᶠ d : ℕ in Filter.atTop,
        (maxAngleCard (Real.pi / 3 + c) d : ℝ) < (1 + (0.0094 - δ) * c) ^ d := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h := eventually_maxAngleCard_lt_one_add_mul_of_nat (κ := (0.0094 - 1 / 10000 : ℝ))
    (by norm_num) (k := 10 ^ 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h <;> norm_num

/-- Refutation of linear-in-$c$ exponential growth for $g_{\pi / 3 + c}(d)$ as $c \to 0^+$:
there exist no $\kappa > 0$ and $\varepsilon_0 > 0$ such that
$g_{\pi / 3 + c}(d) \ge (1 + \kappa c)^d$ holds eventually for all $c \in (0, \varepsilon_0)$. -/
theorem not_eventually_linear_growth_small_c :
    ¬ ∃ κ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ c ∈ Ioo (0 : ℝ) ε₀,
      ∀ᶠ d : ℕ in Filter.atTop,
        (1 + κ * c) ^ d ≤ (maxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  rintro ⟨κ, hκ, ε₀, hε₀, h⟩
  obtain ⟨c, hc, hlt⟩ := exists_small_c_maxAngleCard_lt_one_add_mul hκ hε₀
  obtain ⟨d, hge, hd_lt⟩ := ((h c hc).and hlt).exists
  linarith

/-- Strict-angle counterpart of `not_eventually_linear_growth_small_c`, showing that no
linear-in-$c$ lower bound $(1 + \kappa c)^d \le f_{\pi / 3 + c}(d)$ holds for small $c > 0$. -/
theorem not_eventually_strict_linear_growth_small_c :
    ¬ ∃ κ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ c ∈ Ioo (0 : ℝ) ε₀,
      ∀ᶠ d : ℕ in Filter.atTop,
        (1 + κ * c) ^ d ≤ (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  rintro ⟨κ, hκ, ε₀, hε₀, h⟩
  obtain ⟨c, hc, hlt⟩ := exists_small_c_maxAngleCard_lt_one_add_mul hκ (lt_min hε₀ one_pos)
  have hcε : c ∈ Ioo (0 : ℝ) ε₀ := ⟨hc.1, hc.2.trans_le (min_le_left _ _)⟩
  have hpi : Real.pi / 3 + c < Real.pi := by
    have : c < 1 := hc.2.trans_le (min_le_right _ _)
    linarith [Real.two_le_pi]
  obtain ⟨d, hge, hd_lt⟩ := ((h c hcε).and hlt).exists
  have hfg : (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) ≤
      (maxAngleCard (Real.pi / 3 + c) d : ℝ) := by
    exact_mod_cast strictMaxAngleCard_le_maxAngleCard hpi d
  linarith

/-- Even when restricting both to arbitrarily small $c \in (0, \varepsilon_0)$ and to bounded
$\delta \in (0, 0.0094)$, the strict linear lower bound $(1 + (0.0094 - \delta) c)^d <
f_{\pi / 3 + c}(d)$ fails eventually in $d$. -/
theorem not_eventually_strictMaxAngleCard_gt_small_c_and_small_delta {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ¬ ∀ c ∈ Ioo (0 : ℝ) ε₀, ∀ δ ∈ Ioo (0 : ℝ) 0.0094, ∀ᶠ d : ℕ in Filter.atTop,
      (1 + (0.0094 - δ) * c) ^ d < (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  intro h
  obtain ⟨c, hc, hlt⟩ :=
    exists_small_c_maxAngleCard_lt_one_add_mul (κ := (0.0094 - 1 / 10000 : ℝ))
      (by norm_num) (lt_min hε₀ one_pos)
  have hcε : c ∈ Ioo (0 : ℝ) ε₀ := ⟨hc.1, hc.2.trans_le (min_le_left _ _)⟩
  have hpi : Real.pi / 3 + c < Real.pi := by
    have : c < 1 := hc.2.trans_le (min_le_right _ _)
    linarith [Real.two_le_pi]
  obtain ⟨d, hgt, hd_lt⟩ := ((h c hcε (1 / 10000) (by norm_num)).and hlt).exists
  have hfg : (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) ≤
      (maxAngleCard (Real.pi / 3 + c) d : ℝ) := by
    exact_mod_cast strictMaxAngleCard_le_maxAngleCard hpi d
  linarith

/-- Refutation of the universal linear lower bound across $c \in (0, 1)$ and $\delta > 0$: it
is false that for all $c \in (0, 1)$ and $\delta > 0$ one has
$(1 + (0.0094 - \delta) c)^d < f_{\pi / 3 + c}(d)$ for all sufficiently large $d \ge 2$ (even at
$\delta = 10^{-4} \in (0, 0.0094)$ and $c = 1 / (10 (10^{12} + 1)) \in (0, 0.02)$). -/
theorem not_theorem_exp_bounds_strict :
    ¬ ∀ c ∈ Ioo (0 : ℝ) 1, ∀ δ > (0 : ℝ), ∃ D ≥ (2 : ℕ), ∀ d ≥ D,
      (1 + (0.0094 - δ) * c) ^ d < (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  intro h
  set c : ℝ := 1 / (10 * ((10 ^ 6 : ℝ) ^ 2 + 1))
  set δ : ℝ := 1 / 10000
  obtain ⟨hc, hδ, hlt⟩ := eventually_maxAngleCard_lt_linear_at_witness
  have hc1 : c ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, by dsimp [c]; linarith [hc.2]⟩
  obtain ⟨D, _, hD⟩ := h c hc1 δ hδ.1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlt
  let d : ℕ := max D N
  have hgt := hD d (le_max_left _ _)
  have hd_lt := hN d (le_max_right _ _)
  have hpi : Real.pi / 3 + c < Real.pi := by linarith [hc.2, Real.two_le_pi]
  have hfg : (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) ≤
      (maxAngleCard (Real.pi / 3 + c) d : ℝ) := by
    exact_mod_cast strictMaxAngleCard_le_maxAngleCard hpi d
  linarith

/-- Weak-angle counterpart of `not_theorem_exp_bounds_strict` for $g_{\pi / 3 + c}(d)$. -/
theorem not_theorem_exp_bounds_weak :
    ¬ ∀ c ∈ Ioo (0 : ℝ) 1, ∀ δ > (0 : ℝ), ∃ D ≥ (2 : ℕ), ∀ d ≥ D,
      (1 + (0.0094 - δ) * c) ^ d < (maxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  intro h
  set c : ℝ := 1 / (10 * ((10 ^ 6 : ℝ) ^ 2 + 1))
  set δ : ℝ := 1 / 10000
  obtain ⟨hc, hδ, hlt⟩ := eventually_maxAngleCard_lt_linear_at_witness
  have hc1 : c ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, by dsimp [c]; linarith [hc.2]⟩
  obtain ⟨D, _, hD⟩ := h c hc1 δ hδ.1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlt
  let d : ℕ := max D N
  linarith [hD d (le_max_left _ _), hN d (le_max_right _ _)]

/-- Standing-hypothesis non-vacuity theorem: jointly witnesses $d \ge 2$, $\alpha = \pi / 3 + c \in
(0, \pi)$, $c \in (0, 0.02) \subseteq (0, 1)$, $\delta \in (0, 0.0094)$ with positive linear base
$1 < 1 + (0.0094 - \delta) c$, a concrete non-degenerate $3$-point equilateral simplex in
$\mathbb{R}^2$ satisfying `IsMaxAngleLt α S`, uniform finiteness via `exists_card_bound_of_lt_pi`,
and the eventual refutation $g_\alpha(d') < (1 + (0.0094 - \delta) c)^{d'}$. -/
theorem standing_hypotheses_nonvacuous :
    let d : ℕ := 2
    let c : ℝ := 1 / (10 * ((10 ^ 6 : ℝ) ^ 2 + 1))
    let δ : ℝ := 1 / 10000
    let α : ℝ := Real.pi / 3 + c
    2 ≤ d ∧
      c ∈ Ioo (0 : ℝ) 0.02 ∧
      c ∈ Ioo (0 : ℝ) 1 ∧
      δ ∈ Ioo (0 : ℝ) 0.0094 ∧
      α ∈ Ioo (0 : ℝ) Real.pi ∧
      1 < 1 + (0.0094 - δ) * c ∧
      (∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        #S = 3 ∧ IsMaxAngleLt α (S : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∃ B : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
        IsMaxAngleLe α (S : Set (EuclideanSpace ℝ (Fin d))) → #S ≤ B) ∧
      ∀ᶠ d' : ℕ in Filter.atTop,
        (maxAngleCard α d' : ℝ) < (1 + (0.0094 - δ) * c) ^ d' := by
  dsimp only
  obtain ⟨hc, hδ, hlt⟩ := eventually_maxAngleCard_lt_linear_at_witness
  have hc1 : 1 / (10 * ((10 ^ 6 : ℝ) ^ 2 + 1)) ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, by linarith [hc.2]⟩
  have hα : Real.pi / 3 + 1 / (10 * ((10 ^ 6 : ℝ) ^ 2 + 1)) ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos, hc.1], by linarith [Real.two_le_pi, hc.2]⟩
  have hbase : 1 < 1 + (0.0094 - (1 / 10000 : ℝ)) * (1 / (10 * ((10 ^ 6 : ℝ) ^ 2 + 1))) := by
    have : 0 < (0.0094 - (1 / 10000 : ℝ)) * (1 / (10 * ((10 ^ 6 : ℝ) ^ 2 + 1))) :=
      mul_pos (by linarith [hδ.2]) hc.1
    linarith
  obtain ⟨S, hScard, hSdist⟩ := exists_equilateral_finset_card_succ 2
  have hSle : IsMaxAngleLe (Real.pi / 3) (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    isMaxAngleLe_pi_div_three_iff_equilateral.mpr ⟨1, zero_le_one, hSdist⟩
  have hSlt : IsMaxAngleLt (Real.pi / 3 + 1 / (10 * ((10 ^ 6 : ℝ) ^ 2 + 1)))
      (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    hSle.isMaxAngleLt_of_lt (by linarith [hc.1])
  exact ⟨le_rfl, hc, hc1, hδ, hα, hbase, ⟨S, hScard, hSlt⟩,
    exists_card_bound_of_lt_pi hα.2 2, hlt⟩

end Papers.arxiv_2110_02415
