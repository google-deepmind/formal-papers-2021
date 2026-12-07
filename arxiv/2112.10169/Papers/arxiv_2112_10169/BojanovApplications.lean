module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "On the weighted Bojanov-Chebyshev Problem and the sum of translates method of
   Fenton", arXiv:2112.10169, https://arxiv.org/abs/2112.10169, DOI:
   https://doi.org/10.4213/sm9714e. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10169.IntervalPoly

import Papers.arxiv_2112_10169.Equioscillation
import Papers.arxiv_2112_10169.Intertwining

/-!
# Weighted Bojanov–Chebyshev Theorems and GAP Intertwining on `[a, b]`

Weighted Bojanov–Chebyshev extremal theory for generalized algebraic polynomials (GAPs) and
classical signed algebraic polynomials on compact intervals $[a, b]$, obtained via the affine and
exponential-logarithmic bridge from `Papers.arxiv_2112_10169.IntervalPoly` and the
sum-of-translates minimax, equioscillation, and intertwining theorems for `arXiv:2112.10169v3`.

## Main declarations

- `Papers.arxiv_2112_10169.bojanov_more_general`: full weighted Bojanov–Chebyshev theorem for GAPs
  on
  $[a, b]$ under $2 n < \mathrm{weightedPosCount}(a, b, w)$: equality $C_{\mathbf{r}}^w[a, b] =
  R_{\mathbf{r}}^w[a, b]$, real interior root property for complex extremizers, existence and
  uniqueness of the extremal node tuple $\mathbf{x}^* \in S_n(a, b)$, interlacing
  $(n + 1)$-point equioscillation characterization, and un-interlaced $(n + 1)$-point
  norm-attainment characterization for log-concave weights.
- `Papers.arxiv_2112_10169.gap_weighted_intertwining`: strict interval-maximum intertwining
  between any
  two distinct regular node systems on $[a, b]$ and strict two-sided bounds on
  $C_{\mathbf{r}}^w[a, b]$ for every $\mathbf{x} \ne \mathbf{x}^*$.
- `Papers.arxiv_2112_10169.bojanov_general`: model weighted GAP theorem assuming at least $n$
  interior
  positivity points in $(a, b)$ and at least $n + 1$ positivity points in $[a, b]$.
- `Papers.arxiv_2112_10169.bojanovPoly`, `Papers.arxiv_2112_10169.supNormIcc`,
  `Papers.arxiv_2112_10169.bojanov_polynomial`: classical signed Bojanov theorem for
  $\prod_{i=0}^{n-1} (t - x_i)^{\nu_i}$ with prescribed positive integer multiplicities $\nu_i$.

## Source correspondence

Anchored to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`):

- `\label{thm:Bojanov}` (Section 1, lines 169–184): `Papers.arxiv_2112_10169.bojanovPoly`,
  `Papers.arxiv_2112_10169.supNormIcc`, `Papers.arxiv_2112_10169.bojanov_polynomial`.
- `\label{thm:BojanovGeneral}` (Section 1, lines 241–256):
  `Papers.arxiv_2112_10169.bojanov_general`.
- `\label{sec:applicationsI}`,
  `\eqref{Chebyshev-Bojanov-poly}`, `\eqref{eq:osc}` (Section 6.1, lines 1346–1428):
  `Papers.arxiv_2112_10169.bojanov_more_general`,
  `Papers.arxiv_2112_10169.gap_weighted_intertwining` (formalizing
  the right-hand strict upper bound $\max_k M_k(\mathbf{x})$ matching line 1425, where the display
  on line 1428 writes $\min_k M_k(\mathbf{x})$ by a typographical slip).

## Formalization Notes

- In `arXiv:2112.10169v3`, Section 6.1 (line 1428), the displayed lower-and-upper sandwich
  inequality prints
  `min_{i=0,...,n} M_i(x) < C_r^w[a, b] < min_{k=0,...,n} M_k(x)`,
  repeating $\min$ instead of $\max$ on the right-hand side;
  line 1425 immediately above and the Sandwich Property require
  $\max_{k=0,\ldots,n} M_k(\mathbf{x})$ (`Papers.arxiv_2112_10169.gap_weighted_intertwining`,
  `Papers.arxiv_2112_10169.gap_sandwich_display_min_counterexample`). See also
  `Papers.arxiv_2112_10169.UnionOfIntervals` for Section 6.2.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2112_10169

private lemma strictMono_fin_eq_id {n : ℕ} {φ : Fin n → Fin n} (hφ : StrictMono φ) :
    ∀ k : Fin n, φ k = k := by
  have hge : ∀ m : ℕ, (hm : m < n) → m ≤ (φ ⟨m, hm⟩).1 := fun m ↦ by
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hlt : (φ ⟨m, hm'⟩).1 < (φ ⟨m + 1, hm⟩).1 :=
        hφ (show (⟨m, hm'⟩ : Fin n) < ⟨m + 1, hm⟩ by change m < m + 1; omega)
      have h1 := ih hm'
      omega
  have hle : ∀ d : ℕ, ∀ m : ℕ, n - 1 - m = d → (hm : m < n) → (φ ⟨m, hm⟩).1 ≤ m := fun d ↦ by
    induction d with
    | zero =>
      intro m _ hm
      exact Nat.le_of_lt_succ ((φ ⟨m, hm⟩).2.trans_le (by omega))
    | succ d ih =>
      intro m hd hm
      have hm1 : m + 1 < n := by omega
      have hlt : (φ ⟨m, hm⟩).1 < (φ ⟨m + 1, hm1⟩).1 :=
        hφ (show (⟨m, hm⟩ : Fin n) < ⟨m + 1, hm1⟩ by change m < m + 1; omega)
      have h2 := ih (m + 1) (by omega) hm1
      omega
  intro k
  exact Fin.ext (le_antisymm (hle (n - 1 - k.1) k.1 rfl k.2) (hge k.1 k.2))

private lemma exists_node_between_of_logConcave {n : ℕ} (hn : 0 < n) {r x : Fin n → ℝ}
    (hr : ∀ j : Fin n, 0 < r j) {a b : ℝ} {w : ℝ → ℝ}
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t) (hw_lc : IsLogConcaveWeightOn a b w)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) (ht : t₁ < t₂)
    (hM_pos : 0 < weightedSupNorm (Set.Icc a b) w (genAlgPoly r x))
    (h₁ : genAlgPoly r x t₁ * w t₁ = weightedSupNorm (Set.Icc a b) w (genAlgPoly r x))
    (h₂ : genAlgPoly r x t₂ * w t₂ = weightedSupNorm (Set.Icc a b) w (genAlgPoly r x)) :
    ∃ j : Fin n, t₁ < x j ∧ x j < t₂ := by
  by_contra hno
  push Not at hno
  set M := weightedSupNorm (Set.Icc a b) w (genAlgPoly r x)
  have hP₁_pos : 0 < genAlgPoly r x t₁ := by
    by_contra hle
    have h0 : genAlgPoly r x t₁ = 0 := le_antisymm (not_lt.mp hle) (genAlgPoly_nonneg r x t₁)
    rw [h0, zero_mul] at h₁
    exact hM_pos.ne h₁
  have hP₂_pos : 0 < genAlgPoly r x t₂ := by
    by_contra hle
    have h0 : genAlgPoly r x t₂ = 0 := le_antisymm (not_lt.mp hle) (genAlgPoly_nonneg r x t₂)
    rw [h0, zero_mul] at h₂
    exact hM_pos.ne h₂
  have hw₁_pos : 0 < w t₁ := by
    by_contra hle
    have h0 : w t₁ = 0 := le_antisymm (not_lt.mp hle) (hw_nonneg t₁ ht₁)
    rw [h0, mul_zero] at h₁
    exact hM_pos.ne h₁
  have hw₂_pos : 0 < w t₂ := by
    by_contra hle
    have h0 : w t₂ = 0 := le_antisymm (not_lt.mp hle) (hw_nonneg t₂ ht₂)
    rw [h0, mul_zero] at h₂
    exact hM_pos.ne h₂
  have hne₁ : ∀ j : Fin n, t₁ ≠ x j := fun j heq ↦ hP₁_pos.ne' <| by
    rw [genAlgPoly_def]
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [heq, sub_self, abs_zero, Real.zero_rpow (hr j).ne'])
  have hne₂ : ∀ j : Fin n, t₂ ≠ x j := fun j heq ↦ hP₂_pos.ne' <| by
    rw [genAlgPoly_def]
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [heq, sub_self, abs_zero, Real.zero_rpow (hr j).ne'])
  set m : ℝ := (1 / 2 : ℝ) * t₁ + (1 / 2 : ℝ) * t₂
  have hm_mem : m ∈ Set.Icc a b :=
    ⟨by dsimp only [m]; linarith [ht₁.1, ht₂.1], by dsimp only [m]; linarith [ht₁.2, ht₂.2]⟩
  have hne_m : ∀ j : Fin n, m ≠ x j := fun j heq ↦ by
    have hlt1 : t₁ < x j := by
      rw [← heq]; dsimp only [m]; linarith [ht]
    have hlt2 : x j < t₂ := by
      rw [← heq]; dsimp only [m]; linarith [ht]
    exact not_lt_of_ge (hno j hlt1) hlt2
  have hmid_abs : ∀ j : Fin n, |m - x j| = (|t₁ - x j| + |t₂ - x j|) / 2 := fun j ↦ by
    rcases lt_or_gt_of_ne (hne₁ j) with hx_gt | hx_lt
    · have hx_gt2 : t₂ < x j := lt_of_le_of_ne (hno j hx_gt) (hne₂ j)
      rw [abs_of_neg (by dsimp [m]; linarith), abs_of_neg (by linarith),
        abs_of_neg (by linarith)]
      dsimp [m]; ring
    · rw [abs_of_pos (by dsimp [m]; linarith), abs_of_pos (by linarith),
        abs_of_pos (by linarith)]
      dsimp [m]; ring
  have hlog_lt : ∀ j : Fin n,
      r j * ((Real.log |t₁ - x j| + Real.log |t₂ - x j|) / 2) < r j * Real.log |m - x j| :=
    fun j ↦ by
      set u := |t₁ - x j|
      set v := |t₂ - x j|
      have hu : 0 < u := abs_pos.mpr (sub_ne_zero.mpr (hne₁ j))
      have hv : 0 < v := abs_pos.mpr (sub_ne_zero.mpr (hne₂ j))
      have huv_ne : u ≠ v := by
        rcases lt_or_gt_of_ne (hne₁ j) with hx_gt | hx_lt
        · have hx_gt2 : t₂ < x j := lt_of_le_of_ne (hno j hx_gt) (hne₂ j)
          dsimp [u, v]
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
          linarith
        · dsimp [u, v]
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
          linarith
      have hsq_pos : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv_ne)
      have hamgm : u * v < ((u + v) / 2) ^ 2 := by nlinarith
      have hlog : Real.log (u * v) < Real.log (((u + v) / 2) ^ 2) :=
        Real.log_lt_log (mul_pos hu hv) hamgm
      rw [Real.log_mul hu.ne' hv.ne', Real.log_pow] at hlog
      have hlog' : (Real.log u + Real.log v) / 2 < Real.log ((u + v) / 2) := by
        push_cast at hlog; linarith
      rw [hmid_abs j]
      exact mul_lt_mul_of_pos_left hlog' (hr j)
  have hsum_lt :
      ∑ j : Fin n, r j * ((Real.log |t₁ - x j| + Real.log |t₂ - x j|) / 2) <
        ∑ j : Fin n, r j * Real.log |m - x j| :=
    Finset.sum_lt_sum (fun j _ ↦ (hlog_lt j).le) ⟨⟨0, hn⟩, Finset.mem_univ _, hlog_lt ⟨0, hn⟩⟩
  have hgap_log : ∀ s : ℝ, (∀ j : Fin n, s ≠ x j) →
      Real.exp (∑ j : Fin n, r j * Real.log |s - x j|) = genAlgPoly r x s := fun s hs_ne ↦ by
    rw [Real.exp_sum, genAlgPoly_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_def_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hs_ne j))), mul_comm]
  have hP_mid : (genAlgPoly r x t₁) ^ (1 / 2 : ℝ) * (genAlgPoly r x t₂) ^ (1 / 2 : ℝ) <
      genAlgPoly r x m := by
    rw [← hgap_log t₁ hne₁, ← hgap_log t₂ hne₂, ← hgap_log m hne_m,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_lt_exp]
    have hlin :
        (∑ j : Fin n, r j * Real.log |t₁ - x j|) * (1 / 2 : ℝ) +
          (∑ j : Fin n, r j * Real.log |t₂ - x j|) * (1 / 2 : ℝ) =
        ∑ j : Fin n, r j * ((Real.log |t₁ - x j| + Real.log |t₂ - x j|) / 2) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hlin]
  have hw_mid : (w t₁) ^ (1 / 2 : ℝ) * (w t₂) ^ (1 / 2 : ℝ) ≤ w m :=
    hw_lc.ineq ht₁ ht₂ (by norm_num) (by norm_num) (by norm_num)
  have hw_pow_pos : 0 < (w t₁) ^ (1 / 2 : ℝ) * (w t₂) ^ (1 / 2 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hw₁_pos _) (Real.rpow_pos_of_pos hw₂_pos _)
  have hM_eq : M = ((genAlgPoly r x t₁) ^ (1 / 2 : ℝ) * (genAlgPoly r x t₂) ^ (1 / 2 : ℝ)) *
      ((w t₁) ^ (1 / 2 : ℝ) * (w t₂) ^ (1 / 2 : ℝ)) := by
    have hM_split : M = M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hM_pos]
      norm_num
    calc
      M = M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := hM_split
      _ = (genAlgPoly r x t₁ * w t₁) ^ (1 / 2 : ℝ) *
            (genAlgPoly r x t₂ * w t₂) ^ (1 / 2 : ℝ) := by rw [h₁, h₂]
      _ = ((genAlgPoly r x t₁) ^ (1 / 2 : ℝ) * (w t₁) ^ (1 / 2 : ℝ)) *
            ((genAlgPoly r x t₂) ^ (1 / 2 : ℝ) * (w t₂) ^ (1 / 2 : ℝ)) := by
        rw [Real.mul_rpow hP₁_pos.le hw₁_pos.le, Real.mul_rpow hP₂_pos.le hw₂_pos.le]
      _ = ((genAlgPoly r x t₁) ^ (1 / 2 : ℝ) * (genAlgPoly r x t₂) ^ (1 / 2 : ℝ)) *
            ((w t₁) ^ (1 / 2 : ℝ) * (w t₂) ^ (1 / 2 : ℝ)) := by ring
  have hbdd := bddAbove_weightedSupNorm_image isCompact_Icc
    (continuous_genAlgPoly (fun j ↦ (hr j).le) x).continuousOn hw_usc hw_nonneg
  have hm_le : genAlgPoly r x m * w m ≤ M := by
    simpa only [abs_of_nonneg (genAlgPoly_nonneg r x m)] using le_weightedSupNorm hm_mem hbdd
  have hlt_M : M < genAlgPoly r x m * w m := by
    rw [hM_eq]
    calc
      ((genAlgPoly r x t₁) ^ (1 / 2 : ℝ) * (genAlgPoly r x t₂) ^ (1 / 2 : ℝ)) *
          ((w t₁) ^ (1 / 2 : ℝ) * (w t₂) ^ (1 / 2 : ℝ))
        < genAlgPoly r x m * ((w t₁) ^ (1 / 2 : ℝ) * (w t₂) ^ (1 / 2 : ℝ)) :=
        mul_lt_mul_of_pos_right hP_mid hw_pow_pos
      _ ≤ genAlgPoly r x m * w m :=
        mul_le_mul_of_nonneg_left hw_mid (genAlgPoly_nonneg r x m)
  exact lt_irrefl M (hlt_M.trans_le hm_le)

/-- **Weighted Bojanov–Chebyshev Theorem for Generalized Algebraic Polynomials**:
for any $a < b$, positive exponents $r_j > 0$, and upper semicontinuous weight $w \ge 0$ on $[a, b]$
whose endpoint-weighted positivity count exceeds $n$:
1. $C_{\mathbf{r}}^w[a, b] = R_{\mathbf{r}}^w[a, b]$, and every complex root tuple $\mathbf{z}$ with
   monotone real parts achieving $C_{\mathbf{r}}^w[a, b]$ has purely real roots strictly inside
   $(a, b)$;
2. There exists a unique extremal node tuple $\mathbf{x}^* \in \overline{S}_n[a, b]$ achieving
   $R_{\mathbf{r}}^w[a, b]$, which satisfies $a < x_0^* < \dots < x_{n-1}^* < b$ and uniquely
   determines the extremal GAP $\prod_j |t - x_j^*|^{r_j}$;
3. $\mathbf{x} \in \overline{S}_n[a, b]$ equals $\mathbf{x}^*$ if and only if
   $\mathbf{x} \in S_n(a, b)$ and there exist $n + 1$ norm-attaining points $t_0, \dots, t_n$ in
   $[a, b]$ strictly interlacing $\mathbf{x}$;
4. When $w$ is additionally log-concave on $[a, b]$, $\mathbf{x} \in \overline{S}_n[a, b]$ equals
   $\mathbf{x}^*$ if and only if there exist $n + 1$ strictly increasing norm-attaining points
   $a \le t_0 < \dots < t_n \le b$. -/
theorem bojanov_more_general {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j)
    {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_pos : 2 * (n : ℕ∞) < weightedPosCount a b w) :
    (unrestrictedBojanovConst r w (Set.Icc a b) = restrictedBojanovConst r w (Set.Icc a b) ∧
      ∀ z : Fin n → ℂ, Monotone (fun j ↦ (z j).re) →
        weightedSupNorm (Set.Icc a b) w (complexGenAlgPoly r z) =
          unrestrictedBojanovConst r w (Set.Icc a b) →
        ∀ j : Fin n, (z j).im = 0 ∧ (z j).re ∈ Set.Ioo a b) ∧
    ∃ x_star ∈ closedIntervalSimplex n a b,
      x_star ∈ openIntervalSimplex n a b ∧
      weightedSupNorm (Set.Icc a b) w (genAlgPoly r x_star) =
        restrictedBojanovConst r w (Set.Icc a b) ∧
      (∀ x ∈ closedIntervalSimplex n a b,
        weightedSupNorm (Set.Icc a b) w (genAlgPoly r x) =
          restrictedBojanovConst r w (Set.Icc a b) ↔ x = x_star) ∧
      (∀ P : ℝ → ℝ, (∃ x ∈ closedIntervalSimplex n a b, P = genAlgPoly r x) →
        weightedSupNorm (Set.Icc a b) w P = restrictedBojanovConst r w (Set.Icc a b) →
        P = genAlgPoly r x_star) ∧
      (∀ x ∈ closedIntervalSimplex n a b,
        x = x_star ↔
          x ∈ openIntervalSimplex n a b ∧
            ∃ t : Fin (n + 1) → ℝ, a ≤ t 0 ∧ t (Fin.last n) ≤ b ∧
              (∀ j : Fin n, t j.castSucc < x j ∧ x j < t j.succ) ∧
              ∀ k : Fin (n + 1),
                genAlgPoly r x (t k) * w (t k) =
                  weightedSupNorm (Set.Icc a b) w (genAlgPoly r x)) ∧
      (IsLogConcaveWeightOn a b w →
        ∀ x ∈ closedIntervalSimplex n a b,
          x = x_star ↔
            ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ (∀ k, t k ∈ Set.Icc a b) ∧
              ∀ k : Fin (n + 1),
                genAlgPoly r x (t k) * w (t k) =
                  weightedSupNorm (Set.Icc a b) w (genAlgPoly r x)) := by
  let w₀ : ℝ → ℝ := fun s ↦ w (affineMapIcc a b s)
  let J : ℝ → WithBot ℝ := weightField w₀
  have hr0 : ∀ j : Fin n, 0 ≤ r j := fun j ↦ (hr j).le
  have hw₀_usc : UpperSemicontinuousOn w₀ (Set.Icc (0 : ℝ) 1) :=
    hw_usc.comp (affineMapIcc_continuous a b).continuousOn
      fun _ hs ↦ affineMapIcc_mem_Icc hab.le hs
  have hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1) :=
    upperSemicontinuousOn_weightField hw₀_usc
  have hJ : IsFieldFunction n J := isFieldFunction_of_upperSemicontinuousOn hJ_usc
    ((weightedPointCount_finitenessSet_eq_weightedPosCount hab w).symm ▸ hw_pos)
  obtain ⟨_, y_star, hy_reg, hy_open, hy_eq, hy_eq_iff, hy_min_iff, _⟩ :=
    existsUnique_equioscillation_minimax_maximin isSingularKernel_logKernel
      isStrictlyConcaveKernel_logKernel isStrictlyMonotoneKernel_logKernel hJ hJ_usc hr
  obtain ⟨_, hMS_cl, _, _, _⟩ := minimax_eq_maximin_strict isSingularKernel_logKernel
    isStrictlyConcaveKernel_logKernel isStrictlyMonotoneKernel_logKernel hJ hJ_usc hr
  set x_star : Fin n → ℝ := fromUnitNodes a b y_star
  have hx_star_to : toUnitNodes a b x_star = y_star := toUnitNodes_fromUnitNodes hab y_star
  have hx_star_open : x_star ∈ openIntervalSimplex n a b :=
    (mem_openIntervalSimplex_iff_toUnitNodes hab).mpr (hx_star_to ▸ hy_open)
  have hx_star_cl : x_star ∈ closedIntervalSimplex n a b :=
    openIntervalSimplex_subset_closedIntervalSimplex n a b hx_star_open
  have hy_star_cl : y_star ∈ closedSimplex n := openSimplex_subset_closedSimplex n hy_open
  have hy_min_val : maxIntervalMax logKernel J r y_star =
      minimaxVal logKernel J r (closedSimplex n) :=
    hMS_cl.trans ((hy_min_iff y_star hy_star_cl).mpr rfl).symm |>.symm
  have hmin_le : ∀ x ∈ closedIntervalSimplex n a b,
      weightedSupNorm (Set.Icc a b) w (genAlgPoly r x_star) ≤
        weightedSupNorm (Set.Icc a b) w (genAlgPoly r x) := fun x hx ↦ by
    have hy : toUnitNodes a b x ∈ closedSimplex n :=
      (mem_closedIntervalSimplex_iff_toUnitNodes hab).mp hx
    have hle_wb : maxIntervalMax logKernel J r y_star ≤
        maxIntervalMax logKernel J r (toUnitNodes a b x) :=
      ((isMinOn_maxIntervalMax_closedSimplex_iff hy_star_cl).mpr hy_min_val) hy
    rw [weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax hab hr hw_usc hw_nonneg hx_star_cl,
      weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax hab hr hw_usc hw_nonneg hx,
      hx_star_to]
    exact mul_le_mul_of_nonneg_left (expWithBot_strictMono.monotone hle_wb)
      (scaleFactor_pos hab r).le
  have hx_star_R : weightedSupNorm (Set.Icc a b) w (genAlgPoly r x_star) =
      restrictedBojanovConst r w (Set.Icc a b) := by
    rw [restrictedBojanovConst_Icc_eq]
    refine le_antisymm ?_ ?_
    · refine le_csInf (Set.Nonempty.image _ ⟨x_star, hx_star_cl⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hmin_le x hx
    · refine csInf_le ⟨(0 : ℝ), ?_⟩ (Set.mem_image_of_mem _ hx_star_cl)
      rintro _ ⟨x, _, rfl⟩
      exact weightedSupNorm_nonneg (Set.nonempty_Icc.mpr hab.le) hw_nonneg
  have hR_pos : 0 < restrictedBojanovConst r w (Set.Icc a b) := by
    rw [← hx_star_R,
      weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax hab hr hw_usc hw_nonneg hx_star_cl,
      hx_star_to]
    exact mul_pos (scaleFactor_pos hab r)
      (expWithBot_pos_iff.mpr (maxIntervalMax_ne_bot isKernelFunction_logKernel hJ hr0 hy_star_cl))
  have hx_uniq_iff : ∀ x ∈ closedIntervalSimplex n a b,
      weightedSupNorm (Set.Icc a b) w (genAlgPoly r x) =
        restrictedBojanovConst r w (Set.Icc a b) ↔ x = x_star := fun x hx ↦ by
    refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ hx_star_R⟩
    have hy : toUnitNodes a b x ∈ closedSimplex n :=
      (mem_closedIntervalSimplex_iff_toUnitNodes hab).mp hx
    rw [← hx_star_R,
      weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax hab hr hw_usc hw_nonneg hx,
      weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax hab hr hw_usc hw_nonneg hx_star_cl,
      hx_star_to] at heq
    have hexp_eq := mul_left_cancel₀ (scaleFactor_pos hab r).ne' heq
    have hwb_eq := expWithBot_strictMono.injective hexp_eq
    have hy_eq_star := (hy_min_iff (toUnitNodes a b x) hy).mp
      (hwb_eq.trans ((hy_min_iff y_star hy_star_cl).mpr rfl))
    exact toUnitNodes_injective hab (hy_eq_star.trans hx_star_to.symm)
  have hCR_eq : unrestrictedBojanovConst r w (Set.Icc a b) =
      restrictedBojanovConst r w (Set.Icc a b) := by
    refine le_antisymm
      (unrestricted_le_restricted_of_nonempty (Set.nonempty_Icc.mpr hab.le) hw_nonneg) ?_
    rw [unrestrictedBojanovConst_def]
    have hunres_ne : ({z : Fin n → ℂ | Monotone (fun j ↦ (z j).re)}).Nonempty :=
      ⟨fun _ ↦ 0, monotone_const⟩
    refine le_csInf (hunres_ne.image _) ?_
    rintro _ ⟨z, hz_mono, rfl⟩
    have hproj_mem := projIccRoots_mem_closedIntervalSimplex hab.le hz_mono
    have hbdd_z := bddAbove_weightedSupNorm_image isCompact_Icc
      (continuous_complexGenAlgPoly hr0 z).continuousOn hw_usc hw_nonneg
    calc
      restrictedBojanovConst r w (Set.Icc a b)
        = weightedSupNorm (Set.Icc a b) w (genAlgPoly r x_star) := hx_star_R.symm
      _ ≤ weightedSupNorm (Set.Icc a b) w (genAlgPoly r (projIccRoots a b z)) :=
        hmin_le _ hproj_mem
      _ ≤ weightedSupNorm (Set.Icc a b) w (complexGenAlgPoly r z) := by
        rw [weightedSupNorm_def]
        refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have hle_t : |genAlgPoly r (projIccRoots a b z) t| * w t ≤
            |complexGenAlgPoly r z t| * w t := by
          rw [abs_of_nonneg (genAlgPoly_nonneg _ _ _),
            abs_of_nonneg (complexGenAlgPoly_nonneg _ _ _)]
          exact mul_le_mul_of_nonneg_right (genAlgPoly_projIccRoots_le hab.le ht hr0 z)
            (hw_nonneg t ht)
        exact hle_t.trans (le_weightedSupNorm ht hbdd_z)
  have hcomplex_ext : ∀ z : Fin n → ℂ, Monotone (fun j ↦ (z j).re) →
      weightedSupNorm (Set.Icc a b) w (complexGenAlgPoly r z) =
        unrestrictedBojanovConst r w (Set.Icc a b) →
      ∀ j : Fin n, (z j).im = 0 ∧ (z j).re ∈ Set.Ioo a b := fun z hz_mono hz_eq ↦ by
    have hproj_mem := projIccRoots_mem_closedIntervalSimplex hab.le hz_mono
    obtain ⟨t₀, ht₀, _, ht₀_eq⟩ := exists_isMaxOn_weightedSupNorm isCompact_Icc
      (Set.nonempty_Icc.mpr hab.le)
      (continuous_genAlgPoly hr0 (projIccRoots a b z)).continuousOn hw_usc hw_nonneg
    have hR_le_proj : restrictedBojanovConst r w (Set.Icc a b) ≤
        weightedSupNorm (Set.Icc a b) w (genAlgPoly r (projIccRoots a b z)) :=
      hx_star_R ▸ hmin_le _ hproj_mem
    have ht₀_pos : 0 < genAlgPoly r (projIccRoots a b z) t₀ * w t₀ := by
      have hpos' : 0 < |genAlgPoly r (projIccRoots a b z) t₀| * w t₀ := by
        rw [ht₀_eq]; exact hR_pos.trans_le hR_le_proj
      rwa [abs_of_nonneg (genAlgPoly_nonneg _ _ _)] at hpos'
    have hP_pos : 0 < genAlgPoly r (projIccRoots a b z) t₀ := by
      by_contra hle
      have h0 := le_antisymm (not_lt.mp hle) (genAlgPoly_nonneg _ _ _)
      rw [h0, zero_mul] at ht₀_pos
      exact lt_irrefl 0 ht₀_pos
    have hw_t₀_pos : 0 < w t₀ := by
      by_contra hle
      have h0 := le_antisymm (not_lt.mp hle) (hw_nonneg t₀ ht₀)
      rw [h0, mul_zero] at ht₀_pos
      exact lt_irrefl 0 ht₀_pos
    have hbdd_z := bddAbove_weightedSupNorm_image isCompact_Icc
      (continuous_complexGenAlgPoly hr0 z).continuousOn hw_usc hw_nonneg
    have hreal_in : ∀ j : Fin n, (z j).im = 0 ∧ (z j).re ∈ Set.Icc a b := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      have hj₀' : (z j₀).im ≠ 0 ∨ (z j₀).re ∉ Set.Icc a b := by
        by_cases him : (z j₀).im = 0
        · exact Or.inr (hj₀ him)
        · exact Or.inl him
      have hstrict := genAlgPoly_projIccRoots_lt hab.le ht₀ hr hP_pos ⟨j₀, hj₀'⟩
      have hlt_norm : restrictedBojanovConst r w (Set.Icc a b) <
          weightedSupNorm (Set.Icc a b) w (complexGenAlgPoly r z) := by
        calc
          restrictedBojanovConst r w (Set.Icc a b)
            ≤ |genAlgPoly r (projIccRoots a b z) t₀| * w t₀ := ht₀_eq ▸ hR_le_proj
          _ = genAlgPoly r (projIccRoots a b z) t₀ * w t₀ := by
            rw [abs_of_nonneg (genAlgPoly_nonneg _ _ _)]
          _ < complexGenAlgPoly r z t₀ * w t₀ := mul_lt_mul_of_pos_right hstrict hw_t₀_pos
          _ = |complexGenAlgPoly r z t₀| * w t₀ := by
            rw [abs_of_nonneg (complexGenAlgPoly_nonneg _ _ _)]
          _ ≤ weightedSupNorm (Set.Icc a b) w (complexGenAlgPoly r z) :=
            le_weightedSupNorm ht₀ hbdd_z
      rw [hz_eq, hCR_eq] at hlt_norm
      exact lt_irrefl _ hlt_norm
    have hz_ofReal : z = fun j ↦ (((z j).re : ℝ) : ℂ) := funext fun j ↦ by
      apply Complex.ext
      · simp
      · simpa using (hreal_in j).1
    let x_re : Fin n → ℝ := fun j ↦ (z j).re
    have hx_re_cl : x_re ∈ closedIntervalSimplex n a b :=
      (mem_closedIntervalSimplex_iff).mpr ⟨fun j ↦ (hreal_in j).2, hz_mono⟩
    have hx_re_eq_star : x_re = x_star := by
      apply (hx_uniq_iff x_re hx_re_cl).mp
      rw [← complexGenAlgPoly_ofReal r x_re, ← hz_ofReal, hz_eq, hCR_eq]
    intro j
    exact ⟨(hreal_in j).1, by
      change x_re j ∈ Set.Ioo a b
      rw [hx_re_eq_star]
      exact openIntervalSimplex.mem_Ioo hx_star_open j⟩
  have hinterlacing_iff : ∀ x ∈ closedIntervalSimplex n a b,
      x = x_star ↔
        x ∈ openIntervalSimplex n a b ∧
          ∃ t : Fin (n + 1) → ℝ, a ≤ t 0 ∧ t (Fin.last n) ≤ b ∧
            (∀ j : Fin n, t j.castSucc < x j ∧ x j < t j.succ) ∧
            ∀ k : Fin (n + 1),
              genAlgPoly r x (t k) * w (t k) =
                weightedSupNorm (Set.Icc a b) w (genAlgPoly r x) := fun x hx ↦ by
    constructor
    · rintro rfl
      refine ⟨hx_star_open, ?_⟩
      have heq_sub : ∀ k : Fin (n + 1),
          weightedSupNorm (intervalNodeSubinterval a b x_star k) w (genAlgPoly r x_star) =
            weightedSupNorm (Set.Icc a b) w (genAlgPoly r x_star) := fun k ↦ by
        rw [weightedSupNorm_subinterval_eq_scale_expWithBot hab hr hw_usc hw_nonneg hx_star_cl k,
          weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax hab hr hw_usc hw_nonneg hx_star_cl,
          hx_star_to, (isEquioscillationPoint_iff_eq_maxIntervalMax.mp hy_eq) k]
      have hex_k : ∀ k : Fin (n + 1), ∃ tk ∈ intervalNodeSubinterval a b x_star k,
          genAlgPoly r x_star tk * w tk =
            weightedSupNorm (Set.Icc a b) w (genAlgPoly r x_star) := fun k ↦ by
        have hsub_k : intervalNodeSubinterval a b x_star k ⊆ Set.Icc a b := by
          rw [intervalNodeSubinterval_eq_image hab, ← affineMapIcc_image_Icc hab]
          exact Set.image_mono (nodeInterval_subset_Icc (hx_star_to ▸ hy_star_cl) k)
        have hne_k : (intervalNodeSubinterval a b x_star k).Nonempty := by
          rw [intervalNodeSubinterval_eq_image hab]
          exact (nonempty_nodeInterval_of_mem_closedSimplex (hx_star_to ▸ hy_star_cl) k).image _
        obtain ⟨tk, htk, _, htk_eq⟩ := exists_isMaxOn_weightedSupNorm
          (isCompact_intervalNodeSubinterval a b x_star k) hne_k
          (continuous_genAlgPoly hr0 x_star).continuousOn (hw_usc.mono hsub_k)
          (fun s hs ↦ hw_nonneg s (hsub_k hs))
        rw [abs_of_nonneg (genAlgPoly_nonneg _ _ _), heq_sub k] at htk_eq
        exact ⟨tk, htk, htk_eq⟩
      choose t ht_mem ht_val using hex_k
      have ht_ne_node : ∀ k : Fin (n + 1), ∀ j : Fin n, t k ≠ x_star j := fun k j htkj ↦ by
        have hpos_val : 0 < genAlgPoly r x_star (t k) * w (t k) := by
          rw [ht_val k, hx_star_R]; exact hR_pos
        have hzero : genAlgPoly r x_star (t k) = 0 := by
          rw [genAlgPoly_def]
          exact Finset.prod_eq_zero (Finset.mem_univ j)
            (by rw [htkj, sub_self, abs_zero, Real.zero_rpow (hr j).ne'])
        rw [hzero, zero_mul] at hpos_val
        exact lt_irrefl 0 hpos_val
      refine ⟨t, ?_, ?_, fun j ↦ ⟨?_, ?_⟩, ht_val⟩
      · simpa using ((mem_intervalNodeSubinterval_iff).mp (ht_mem 0)).1
      · simpa [Fin.succ_last] using ((mem_intervalNodeSubinterval_iff).mp (ht_mem (Fin.last n))).2
      · have hle : t j.castSucc ≤ x_star j := by
          simpa using ((mem_intervalNodeSubinterval_iff).mp (ht_mem j.castSucc)).2
        exact lt_of_le_of_ne hle (ht_ne_node j.castSucc j)
      · have hle : x_star j ≤ t j.succ := by
          simpa [extIntervalNode_succ_castSucc] using
            ((mem_intervalNodeSubinterval_iff).mp (ht_mem j.succ)).1
        exact lt_of_le_of_ne hle (Ne.symm (ht_ne_node j.succ j))
    · rintro ⟨_, t, ht0, htn, hlt, ht_val⟩
      have ht_sub : ∀ k : Fin (n + 1), t k ∈ intervalNodeSubinterval a b x k := fun k ↦ by
        rw [mem_intervalNodeSubinterval_iff]
        refine ⟨?_, ?_⟩
        · refine Fin.cases ?_ (fun j ↦ ?_) k
          · simpa using ht0
          · simpa [extIntervalNode_succ_castSucc] using (hlt j).2.le
        · refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · simpa [Fin.succ_last] using htn
          · simpa using (hlt j).1.le
      have hy : toUnitNodes a b x ∈ closedSimplex n :=
        (mem_closedIntervalSimplex_iff_toUnitNodes hab).mp hx
      have hsub_eq : ∀ k : Fin (n + 1),
          weightedSupNorm (intervalNodeSubinterval a b x k) w (genAlgPoly r x) =
            weightedSupNorm (Set.Icc a b) w (genAlgPoly r x) := fun k ↦ by
        have hsub_Icc : intervalNodeSubinterval a b x k ⊆ Set.Icc a b := by
          rw [intervalNodeSubinterval_eq_image hab, ← affineMapIcc_image_Icc hab]
          exact Set.image_mono (nodeInterval_subset_Icc hy k)
        have hbdd_k := bddAbove_weightedSupNorm_image (isCompact_intervalNodeSubinterval a b x k)
          (continuous_genAlgPoly hr0 x).continuousOn (hw_usc.mono hsub_Icc)
          (fun s hs ↦ hw_nonneg s (hsub_Icc hs))
        refine le_antisymm ?_ ?_
        · rw [weightedSupNorm_Icc_eq_sup'_subintervals hab hr0 hw_usc hw_nonneg hx]
          exact Finset.le_sup' (fun m : Fin (n + 1) ↦
            weightedSupNorm (intervalNodeSubinterval a b x m) w (genAlgPoly r x))
            (Finset.mem_univ k)
        · rw [← ht_val k, ← abs_of_nonneg (genAlgPoly_nonneg r x (t k))]
          exact le_weightedSupNorm (ht_sub k) hbdd_k
      have hy_equi : IsEquioscillationPoint logKernel J r (toUnitNodes a b x) := by
        rw [isEquioscillationPoint_def]
        intro i k
        have hi := weightedSupNorm_subinterval_eq_scale_expWithBot hab hr hw_usc hw_nonneg hx i
        have hk := weightedSupNorm_subinterval_eq_scale_expWithBot hab hr hw_usc hw_nonneg hx k
        rw [hsub_eq i] at hi
        rw [hsub_eq k] at hk
        exact expWithBot_strictMono.injective
          (mul_left_cancel₀ (scaleFactor_pos hab r).ne' (hi.symm.trans hk))
      exact toUnitNodes_injective hab (((hy_eq_iff (toUnitNodes a b x) hy).mp hy_equi).trans
        hx_star_to.symm)
  have hlc_iff : IsLogConcaveWeightOn a b w → ∀ x ∈ closedIntervalSimplex n a b,
      x = x_star ↔
        ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ (∀ k, t k ∈ Set.Icc a b) ∧
          ∀ k : Fin (n + 1),
            genAlgPoly r x (t k) * w (t k) =
              weightedSupNorm (Set.Icc a b) w (genAlgPoly r x) := fun hw_lc x hx ↦ by
    constructor
    · intro hxeq
      obtain ⟨_, t, ht0, htn, hlt, ht_val⟩ := (hinterlacing_iff x hx).mp hxeq
      have ht_mono : StrictMono t :=
        Fin.strictMono_iff_lt_succ.mpr fun j ↦ (hlt j).1.trans (hlt j).2
      refine ⟨t, ht_mono, fun k ↦ ⟨?_, ?_⟩, ht_val⟩
      · exact ht0.trans (ht_mono.monotone (Fin.zero_le k))
      · exact (ht_mono.monotone (Fin.le_last k)).trans htn
    · rintro ⟨t, ht_mono, ht_Icc, ht_val⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Subsingleton.elim x x_star
      · have hM_pos : 0 < weightedSupNorm (Set.Icc a b) w (genAlgPoly r x) :=
          hR_pos.trans_le (hx_star_R ▸ hmin_le x hx)
        have hex_j : ∀ k : Fin n, ∃ j : Fin n, t k.castSucc < x j ∧ x j < t k.succ := fun k ↦
          exists_node_between_of_logConcave hn hr hw_usc hw_nonneg hw_lc
            (ht_Icc k.castSucc) (ht_Icc k.succ) (ht_mono Fin.castSucc_lt_succ) hM_pos
            (ht_val k.castSucc) (ht_val k.succ)
        choose φ hφ using hex_j
        have hxφ_mono : StrictMono (fun k : Fin n ↦ x (φ k)) := fun k₁ k₂ hk ↦ by
          have hsucc : k₁.succ ≤ k₂.castSucc := by change k₁.1 + 1 ≤ k₂.1; exact hk
          exact ((hφ k₁).2.trans_le (ht_mono.monotone hsucc)).trans (hφ k₂).1
        have hφ_mono : StrictMono φ := fun k₁ k₂ hk ↦ by
          by_contra hnot
          push Not at hnot
          exact not_le_of_gt (hxφ_mono hk) ((closedIntervalSimplex.monotone hx) hnot)
        have hφ_id := strictMono_fin_eq_id hφ_mono
        have hlt_x : ∀ j : Fin n, t j.castSucc < x j ∧ x j < t j.succ := fun j ↦ by
          simpa only [hφ_id j] using hφ j
        have hx_open : x ∈ openIntervalSimplex n a b := by
          rw [mem_openIntervalSimplex_iff]
          refine ⟨fun j ↦ ⟨(ht_Icc j.castSucc).1.trans_lt (hlt_x j).1,
            (hlt_x j).2.trans_le (ht_Icc j.succ).2⟩, ?_⟩
          intro i₁ i₂ hi
          have hsucc : i₁.succ ≤ i₂.castSucc := by change i₁.1 + 1 ≤ i₂.1; exact hi
          exact ((hlt_x i₁).2.trans_le (ht_mono.monotone hsucc)).trans (hlt_x i₂).1
        exact (hinterlacing_iff x hx).mpr
          ⟨hx_open, t, (ht_Icc 0).1, (ht_Icc (Fin.last n)).2, hlt_x, ht_val⟩
  refine ⟨⟨hCR_eq, hcomplex_ext⟩, x_star, hx_star_cl, hx_star_open, hx_star_R, hx_uniq_iff,
    ?_, hinterlacing_iff, hlc_iff⟩
  rintro P ⟨x, hx, rfl⟩ hP_eq
  rw [(hx_uniq_iff x hx).mp hP_eq]

/-- **Weighted GAP Interval-Maximum Intertwining and Strict Chebyshev Constant Sandwich**:
for any $a < b$, positive exponents $r_j > 0$, and upper semicontinuous weight $w \ge 0$ on $[a, b]$
whose endpoint-weighted positivity count exceeds $n$:
1. Any two distinct regular node systems $\mathbf{x}, \mathbf{y} \in \mathrm{regularIntervalNodes}$
   strictly intertwine on two distinct subintervals: $M_i(\mathbf{x}) < M_i(\mathbf{y})$ and
   $M_k(\mathbf{y}) < M_k(\mathbf{x})$;
2. For the unique extremal node tuple $\mathbf{x}^* \in S_n(a, b)$ and every node system
   $\mathbf{x} \in \overline{S}_n[a, b]$ with $\mathbf{x} \ne \mathbf{x}^*$, the interval maxima
   strictly bracket the Chebyshev constant:
   $\min_i M_i(\mathbf{x}) < C_{\mathbf{r}}^w[a, b] < \max_k M_k(\mathbf{x})$. -/
theorem gap_weighted_intertwining {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j)
    {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_pos : 2 * (n : ℕ∞) < weightedPosCount a b w) :
    (∀ x ∈ regularIntervalNodes a b r w, ∀ y ∈ regularIntervalNodes a b r w, x ≠ y →
      ∃ i k : Fin (n + 1), i ≠ k ∧
        weightedSupNorm (intervalNodeSubinterval a b x i) w (genAlgPoly r x) <
          weightedSupNorm (intervalNodeSubinterval a b y i) w (genAlgPoly r y) ∧
        weightedSupNorm (intervalNodeSubinterval a b y k) w (genAlgPoly r y) <
          weightedSupNorm (intervalNodeSubinterval a b x k) w (genAlgPoly r x)) ∧
    ∃ x_star ∈ openIntervalSimplex n a b,
      weightedSupNorm (Set.Icc a b) w (genAlgPoly r x_star) =
        unrestrictedBojanovConst r w (Set.Icc a b) ∧
      ∀ x ∈ closedIntervalSimplex n a b, x ≠ x_star →
        Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (n + 1) ↦
            weightedSupNorm (intervalNodeSubinterval a b x i) w (genAlgPoly r x)) <
          unrestrictedBojanovConst r w (Set.Icc a b) ∧
        unrestrictedBojanovConst r w (Set.Icc a b) <
          Finset.univ.sup' Finset.univ_nonempty
            (fun k : Fin (n + 1) ↦
              weightedSupNorm (intervalNodeSubinterval a b x k) w (genAlgPoly r x)) := by
  let w₀ : ℝ → ℝ := fun s ↦ w (affineMapIcc a b s)
  let J : ℝ → WithBot ℝ := weightField w₀
  have hr0 : ∀ j : Fin n, 0 ≤ r j := fun j ↦ (hr j).le
  have hw₀_usc : UpperSemicontinuousOn w₀ (Set.Icc (0 : ℝ) 1) :=
    hw_usc.comp (affineMapIcc_continuous a b).continuousOn
      fun _ hs ↦ affineMapIcc_mem_Icc hab.le hs
  have hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1) :=
    upperSemicontinuousOn_weightField hw₀_usc
  have hJ : IsFieldFunction n J := isFieldFunction_of_upperSemicontinuousOn hJ_usc
    ((weightedPointCount_finitenessSet_eq_weightedPosCount hab w).symm ▸ hw_pos)
  refine ⟨fun x hx y hy hne ↦ ?_, ?_⟩
  · have hx_reg : toUnitNodes a b x ∈ regularitySet logKernel J r :=
      (mem_regularIntervalNodes_iff_regularitySet hab hr hw_usc hw_nonneg).mp hx
    have hy_reg : toUnitNodes a b y ∈ regularitySet logKernel J r :=
      (mem_regularIntervalNodes_iff_regularitySet hab hr hw_usc hw_nonneg).mp hy
    have hne_u : toUnitNodes a b x ≠ toUnitNodes a b y :=
      fun heq ↦ hne (toUnitNodes_injective hab heq)
    obtain ⟨k, i, hi_lt, hk_lt⟩ := intertwining_intervalMax isSingularKernel_logKernel
      isStrictlyConcaveKernel_logKernel isStrictlyMonotoneKernel_logKernel hJ hJ_usc hr
      hx_reg hy_reg hne_u
    have hx_cl := openIntervalSimplex_subset_closedIntervalSimplex n a b
      (regularIntervalNodes.mem_openIntervalSimplex hx)
    have hy_cl := openIntervalSimplex_subset_closedIntervalSimplex n a b
      (regularIntervalNodes.mem_openIntervalSimplex hy)
    have hc_pos := scaleFactor_pos hab r
    have hi_norm : weightedSupNorm (intervalNodeSubinterval a b x i) w (genAlgPoly r x) <
        weightedSupNorm (intervalNodeSubinterval a b y i) w (genAlgPoly r y) := by
      rw [weightedSupNorm_subinterval_eq_scale_expWithBot hab hr hw_usc hw_nonneg hx_cl i,
        weightedSupNorm_subinterval_eq_scale_expWithBot hab hr hw_usc hw_nonneg hy_cl i]
      exact mul_lt_mul_of_pos_left (expWithBot_strictMono hi_lt) hc_pos
    have hk_norm : weightedSupNorm (intervalNodeSubinterval a b y k) w (genAlgPoly r y) <
        weightedSupNorm (intervalNodeSubinterval a b x k) w (genAlgPoly r x) := by
      rw [weightedSupNorm_subinterval_eq_scale_expWithBot hab hr hw_usc hw_nonneg hy_cl k,
        weightedSupNorm_subinterval_eq_scale_expWithBot hab hr hw_usc hw_nonneg hx_cl k]
      exact mul_lt_mul_of_pos_left (expWithBot_strictMono hk_lt) hc_pos
    exact ⟨i, k, fun hik ↦ lt_asymm hi_norm (hik ▸ hk_norm), hi_norm, hk_norm⟩
  · obtain ⟨⟨hCR_eq, _⟩, x_star, hx_star_cl, hx_star_open, hx_star_R, hx_uniq_iff, _, _, _⟩ :=
      bojanov_more_general hr hab hw_usc hw_nonneg hw_pos
    obtain ⟨_, y_star, _, hy_open, _, _, hy_min_iff, hy_max_iff⟩ :=
      existsUnique_equioscillation_minimax_maximin isSingularKernel_logKernel
        isStrictlyConcaveKernel_logKernel isStrictlyMonotoneKernel_logKernel hJ hJ_usc hr
    obtain ⟨hMm, _, _, _, _⟩ := minimax_eq_maximin_strict isSingularKernel_logKernel
      isStrictlyConcaveKernel_logKernel isStrictlyMonotoneKernel_logKernel hJ hJ_usc hr
    obtain ⟨_, hsand_cl⟩ := sandwich_property_strict isSingularKernel_logKernel
      isStrictlyConcaveKernel_logKernel isStrictlyMonotoneKernel_logKernel hJ hJ_usc hr
    have hy_star_cl : y_star ∈ closedSimplex n := openSimplex_subset_closedSimplex n hy_open
    have hx_star_eq_y : toUnitNodes a b x_star = y_star := by
      have hfy_cl : fromUnitNodes a b y_star ∈ closedIntervalSimplex n a b :=
        (mem_closedIntervalSimplex_iff_toUnitNodes hab).mpr
          (by rw [toUnitNodes_fromUnitNodes hab]; exact hy_star_cl)
      have hfy_R : weightedSupNorm (Set.Icc a b) w (genAlgPoly r (fromUnitNodes a b y_star)) =
          restrictedBojanovConst r w (Set.Icc a b) := by
        refine le_antisymm ?_ ?_
        · have hfy_min : ∀ z ∈ closedIntervalSimplex n a b,
              weightedSupNorm (Set.Icc a b) w (genAlgPoly r (fromUnitNodes a b y_star)) ≤
                weightedSupNorm (Set.Icc a b) w (genAlgPoly r z) := fun z hz ↦ by
            have hz_u := (mem_closedIntervalSimplex_iff_toUnitNodes hab).mp hz
            rw [weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax
                hab hr hw_usc hw_nonneg hfy_cl,
              weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax hab hr hw_usc hw_nonneg hz,
              toUnitNodes_fromUnitNodes hab, (hy_min_iff y_star hy_star_cl).mpr rfl, hMm]
            exact mul_le_mul_of_nonneg_left
              (expWithBot_strictMono.monotone (hsand_cl _ hz_u).2) (scaleFactor_pos hab r).le
          rw [← hx_star_R]
          exact hfy_min x_star hx_star_cl
        · rw [restrictedBojanovConst_Icc_eq]
          refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hfy_cl)
          rintro _ ⟨z, _, rfl⟩
          exact weightedSupNorm_nonneg (Set.nonempty_Icc.mpr hab.le) hw_nonneg
      have hx_star_fy := (hx_uniq_iff (fromUnitNodes a b y_star) hfy_cl).mp hfy_R
      rw [← hx_star_fy, toUnitNodes_fromUnitNodes hab]
    refine ⟨x_star, hx_star_open, hx_star_R.trans hCR_eq.symm, fun x hx hne ↦ ?_⟩
    have hy : toUnitNodes a b x ∈ closedSimplex n :=
      (mem_closedIntervalSimplex_iff_toUnitNodes hab).mp hx
    have hy_ne : toUnitNodes a b x ≠ y_star := fun heq ↦
      hne (toUnitNodes_injective hab (heq.trans hx_star_eq_y.symm))
    have hmin_lt_wb : minIntervalMax logKernel J r (toUnitNodes a b x) <
        maxIntervalMax logKernel J r y_star := by
      have hle := (hsand_cl _ hy).1.trans_eq ((hy_min_iff y_star hy_star_cl).mpr rfl).symm
      refine lt_of_le_of_ne hle fun heq_wb ↦ hy_ne ((hy_max_iff _ hy).mp ?_)
      rw [← hMm, ← (hy_min_iff y_star hy_star_cl).mpr rfl]
      exact heq_wb
    have hmax_gt_wb : maxIntervalMax logKernel J r y_star <
        maxIntervalMax logKernel J r (toUnitNodes a b x) := by
      have hle := ((hy_min_iff y_star hy_star_cl).mpr rfl).trans_le
        (hMm.trans_le (hsand_cl _ hy).2)
      refine lt_of_le_of_ne hle fun heq_wb ↦ hy_ne ((hy_min_iff _ hy).mp ?_)
      rw [← (hy_min_iff y_star hy_star_cl).mpr rfl]
      exact heq_wb.symm
    have hC_eq : unrestrictedBojanovConst r w (Set.Icc a b) =
        scaleFactor a b r * expWithBot (maxIntervalMax logKernel J r y_star) := by
      rw [hCR_eq, ← hx_star_R,
        weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax hab hr hw_usc hw_nonneg hx_star_cl,
        hx_star_eq_y]
    refine ⟨?_, ?_⟩
    · rw [inf'_weightedSupNorm_subinterval_eq_scale_expWithBot_minIntervalMax
        hab hr hw_usc hw_nonneg hx, hC_eq]
      exact mul_lt_mul_of_pos_left (expWithBot_strictMono hmin_lt_wb) (scaleFactor_pos hab r)
    · rw [← weightedSupNorm_Icc_eq_sup'_subintervals hab hr0 hw_usc hw_nonneg hx,
        weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax hab hr hw_usc hw_nonneg hx, hC_eq]
      exact mul_lt_mul_of_pos_left (expWithBot_strictMono hmax_gt_wb) (scaleFactor_pos hab r)

/-- Concrete witness ($n = 1$, $[a, b] = [0, 1]$, $\mathbf{r} = (1)$, $w \equiv 1$) confirming
that for a non-extremal interior node $\mathbf{x} \in S_1(0, 1)$ with $\mathbf{x} \ne \mathbf{x}^*$,
$\min_k M_k(\mathbf{x}) < C_{\mathbf{r}}^w[0, 1]$ holds and hence the repeated-$\min$ inequality
$C_{\mathbf{r}}^w[0, 1] < \min_k M_k(\mathbf{x})$ does not hold, whereas
$C_{\mathbf{r}}^w[0, 1] < \max_k M_k(\mathbf{x})$ holds. -/
theorem gap_sandwich_display_min_counterexample :
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let w : ℝ → ℝ := fun _ ↦ 1
    UpperSemicontinuousOn w (Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t) ∧
      2 * ((1 : ℕ) : ℕ∞) < weightedPosCount 0 1 w ∧
      ∃ x_star ∈ openIntervalSimplex 1 0 1,
        weightedSupNorm (Set.Icc (0 : ℝ) 1) w (genAlgPoly r x_star) =
          unrestrictedBojanovConst r w (Set.Icc (0 : ℝ) 1) ∧
        ∃ x ∈ openIntervalSimplex 1 0 1, x ≠ x_star ∧
          ¬ (unrestrictedBojanovConst r w (Set.Icc (0 : ℝ) 1) <
            Finset.univ.inf' Finset.univ_nonempty
              (fun k : Fin 2 ↦
                weightedSupNorm (intervalNodeSubinterval 0 1 x k) w (genAlgPoly r x))) ∧
          unrestrictedBojanovConst r w (Set.Icc (0 : ℝ) 1) <
            Finset.univ.sup' Finset.univ_nonempty
              (fun k : Fin 2 ↦
                weightedSupNorm (intervalNodeSubinterval 0 1 x k) w (genAlgPoly r x)) := by
  dsimp only
  let r : Fin 1 → ℝ := fun _ ↦ 1
  let w : ℝ → ℝ := fun _ ↦ 1
  have hw_usc : UpperSemicontinuousOn w (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.upperSemicontinuousOn
  have hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t := fun _ _ ↦ zero_le_one
  have hw_pos : 2 * ((1 : ℕ) : ℕ∞) < weightedPosCount 0 1 w := by
    have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
    have hset : {t ∈ Set.Ioo (0 : ℝ) 1 | 0 < w t} = Set.Ioo (0 : ℝ) 1 := by
      ext t; simp [w]
    rw [weightedPosCount_def, hset, hinf.encard_eq, ENat.mul_top (OfNat.ofNat_ne_zero 2), add_top]
    exact ENat.natCast_lt_top 2
  obtain ⟨_, x_star, hx_star_open, hx_star_C, hsand⟩ :=
    gap_weighted_intertwining (fun _ ↦ zero_lt_one) zero_lt_one hw_usc hw_nonneg hw_pos
  let x₁ : Fin 1 → ℝ := ![1 / 4]
  let x₂ : Fin 1 → ℝ := ![3 / 4]
  have hx₁_open : x₁ ∈ openIntervalSimplex 1 0 1 := by
    rw [mem_openIntervalSimplex_iff]
    exact ⟨fun i ↦ by fin_cases i; simp [x₁]; norm_num, Subsingleton.strictMono x₁⟩
  have hx₂_open : x₂ ∈ openIntervalSimplex 1 0 1 := by
    rw [mem_openIntervalSimplex_iff]
    exact ⟨fun i ↦ by fin_cases i; simp [x₂]; norm_num, Subsingleton.strictMono x₂⟩
  have hne12 : x₁ ≠ x₂ := fun h ↦ by
    have h0 := congr_fun h 0; dsimp [x₁, x₂] at h0; norm_num at h0
  obtain ⟨x, hx_open, hx_ne⟩ : ∃ x ∈ openIntervalSimplex 1 0 1, x ≠ x_star := by
    by_cases h1 : x₁ = x_star
    · exact ⟨x₂, hx₂_open, fun h2 ↦ hne12 (h1.trans h2.symm)⟩
    · exact ⟨x₁, hx₁_open, h1⟩
  have hb := hsand x (openIntervalSimplex_subset_closedIntervalSimplex 1 0 1 hx_open) hx_ne
  exact ⟨hw_usc, hw_nonneg, hw_pos, x_star, hx_star_open, hx_star_C,
    x, hx_open, hx_ne, hb.1.not_gt, hb.2⟩

/-- **Weighted Bojanov Theorem (Interior + One Extra Point Form)**:
if $w \ge 0$ is upper semicontinuous on $[a, b]$ ($a < b$), is nonzero at least at $n$ interior
points of $(a, b)$, and is nonzero at least at $n + 1$ points of $[a, b]$, then for any positive
exponents $r_i > 0$ there exists a unique extremal node tuple
$\mathbf{x}^* \in \overline{S}_n[a, b]$ minimizing
$\|w \prod_i |\cdot - x_i|^{r_i}\|_{C([a, b])}$; moreover $\mathbf{x}^* \in S_n(a, b)$ and
$\mathbf{x}^*$ is uniquely characterized by interlacing $(n + 1)$-point norm attainment. -/
theorem bojanov_general {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i)
    {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_int : (n : ℕ∞) ≤ Set.encard {t ∈ Set.Ioo a b | w t ≠ 0})
    (hw_total : (n : ℕ∞) + 1 ≤ Set.encard {t ∈ Set.Icc a b | w t ≠ 0}) :
    (∃! x_star, x_star ∈ closedIntervalSimplex n a b ∧
      weightedSupNorm (Set.Icc a b) w (genAlgPoly r x_star) =
        restrictedBojanovConst r w (Set.Icc a b)) ∧
    ∃ x_star ∈ closedIntervalSimplex n a b,
      x_star ∈ openIntervalSimplex n a b ∧
      weightedSupNorm (Set.Icc a b) w (genAlgPoly r x_star) =
        restrictedBojanovConst r w (Set.Icc a b) ∧
      ∀ x ∈ closedIntervalSimplex n a b,
        x = x_star ↔
          x ∈ openIntervalSimplex n a b ∧
            ∃ t : Fin (n + 1) → ℝ, a ≤ t 0 ∧ t (Fin.last n) ≤ b ∧
              (∀ i : Fin n, t i.castSucc < x i ∧ x i < t i.succ) ∧
              ∀ k : Fin (n + 1),
                w (t k) * genAlgPoly r x (t k) =
                  weightedSupNorm (Set.Icc a b) w (genAlgPoly r x) := by
  have hw_pos : 2 * (n : ℕ∞) < weightedPosCount a b w :=
    (two_mul_lt_weightedPosCount_iff_encard hab hw_nonneg).mpr ⟨hw_int, hw_total⟩
  obtain ⟨_, x_star, hx_cl, hx_open, hx_R, hx_uniq, _, hinterlacing, _⟩ :=
    bojanov_more_general hr hab hw_usc hw_nonneg hw_pos
  refine ⟨⟨x_star, ⟨hx_cl, hx_R⟩, fun x ⟨hx, hR⟩ ↦ (hx_uniq x hx).mp hR⟩,
    x_star, hx_cl, hx_open, hx_R, fun x hx ↦ ?_⟩
  rw [hinterlacing x hx]
  refine and_congr_right fun _ ↦ exists_congr fun t ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [mul_comm (w (t k))]

/-- Classical monic algebraic polynomial $\prod_{i=0}^{n-1} (t - x_i)^{\nu_i}$ with prescribed
integer root multiplicities $\nu_i \in \mathbb{N}$. -/
def bojanovPoly {n : ℕ} (ν : Fin n → ℕ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∏ i : Fin n, (t - x i) ^ (ν i)

theorem bojanovPoly_def {n : ℕ} (ν : Fin n → ℕ) (x : Fin n → ℝ) (t : ℝ) :
    bojanovPoly ν x t = ∏ i : Fin n, (t - x i) ^ (ν i) := by rfl

@[simp, grind =]
theorem bojanovPoly_apply {n : ℕ} (ν : Fin n → ℕ) (x : Fin n → ℝ) (t : ℝ) :
    bojanovPoly ν x t = ∏ i : Fin n, (t - x i) ^ (ν i) := by rfl

/-- The absolute value of `bojanovPoly ν x` agrees with `genAlgPoly (fun i ↦ (ν i : ℝ)) x`. -/
theorem abs_bojanovPoly_eq_genAlgPoly {n : ℕ} (ν : Fin n → ℕ) (x : Fin n → ℝ) (t : ℝ) :
    |bojanovPoly ν x t| = genAlgPoly (fun i ↦ (ν i : ℝ)) x t := by
  rw [bojanovPoly_def, genAlgPoly_def, Finset.abs_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_pow, Real.rpow_natCast]

/-- Unweighted uniform supremum norm $\|f\|_{C([a, b])} = \sup_{t \in [a, b]} |f(t)|$ on $[a, b]$.
-/
noncomputable def supNormIcc (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |f t|) '' Set.Icc a b)

theorem supNormIcc_def (a b : ℝ) (f : ℝ → ℝ) :
    supNormIcc a b f = sSup ((fun t ↦ |f t|) '' Set.Icc a b) := by rfl

/-- `supNormIcc a b` agrees with `weightedSupNorm (Set.Icc a b) (fun _ ↦ 1)`. -/
theorem supNormIcc_eq_weightedSupNorm_one (a b : ℝ) (f : ℝ → ℝ) :
    supNormIcc a b f = weightedSupNorm (Set.Icc a b) (fun _ ↦ 1) f := by
  rw [supNormIcc_def, weightedSupNorm_def]
  simp only [mul_one]

/-- **Bojanov's Polynomial Theorem**:
for $n \ge 1$, positive integer multiplicities $\nu_0, \dots, \nu_{n-1} > 0$, and $a < b$, there
exists a unique node tuple $\mathbf{x}^* \in \overline{S}_n[a, b]$ minimizing the uniform norm of
$T(t) = \prod_{i=0}^{n-1} (t - x_i)^{\nu_i}$ over $[a, b]$; moreover $\mathbf{x}^* \in S_n(a, b)$,
and $\mathbf{x} \in \overline{S}_n[a, b]$ equals $\mathbf{x}^*$ if and only if there exist strictly
increasing points $a = t_0 < t_1 < \dots < t_n = b$ satisfying the signed equioscillation identity
$T(t_k) = (-1)^{\sum_{i \ge k} \nu_i} \|T\|_{C([a, b])}$ for every $k \in \mathrm{Fin}(n + 1)$. -/
theorem bojanov_polynomial {n : ℕ} (hn : 0 < n) {ν : Fin n → ℕ} (hν : ∀ i : Fin n, 0 < ν i)
    {a b : ℝ} (hab : a < b) :
    (∃! x_star, x_star ∈ closedIntervalSimplex n a b ∧
      supNormIcc a b (bojanovPoly ν x_star) =
        sInf ((fun x ↦ supNormIcc a b (bojanovPoly ν x)) '' closedIntervalSimplex n a b)) ∧
    ∃ x_star ∈ closedIntervalSimplex n a b,
      x_star ∈ openIntervalSimplex n a b ∧
      supNormIcc a b (bojanovPoly ν x_star) =
        sInf ((fun x ↦ supNormIcc a b (bojanovPoly ν x)) '' closedIntervalSimplex n a b) ∧
      ∀ x ∈ closedIntervalSimplex n a b,
        x = x_star ↔
          ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
            ∀ k : Fin (n + 1),
              bojanovPoly ν x (t k) =
                (-1 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k.1 ≤ i.1), ν i) *
                  supNormIcc a b (bojanovPoly ν x) := by
  let r : Fin n → ℝ := fun i ↦ (ν i : ℝ)
  let w₁ : ℝ → ℝ := fun _ ↦ 1
  have hr : ∀ i : Fin n, 0 < r i := fun i ↦ Nat.cast_pos.mpr (hν i)
  have hw₁_usc : UpperSemicontinuousOn w₁ (Set.Icc a b) := continuousOn_const.upperSemicontinuousOn
  have hw₁_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w₁ t := fun _ _ ↦ zero_le_one
  have hw₁_lc : IsLogConcaveWeightOn a b w₁ :=
    (isLogConcaveWeightOn_def a b w₁).mpr fun _ _ _ _ p q _ _ _ ↦ by
      simp only [w₁, Real.one_rpow, mul_one, le_rfl]
  have hw₁_pos : 2 * (n : ℕ∞) < weightedPosCount a b w₁ := by
    have hinf : (Set.Ioo a b).Infinite := by
      refine Set.infinite_of_injective_forall_mem
        (f := fun k : ℕ ↦ a + (b - a) / ((k : ℝ) + 2)) (fun k₁ k₂ heq ↦ ?_) (fun k ↦ ?_)
      · have hdiv := (div_eq_div_iff (by positivity : (k₁ : ℝ) + 2 ≠ 0) (by positivity)).mp
          (add_left_cancel heq)
        exact Nat.cast_injective
          (by linarith [mul_left_cancel₀ (sub_pos.mpr hab).ne' hdiv] : (k₁ : ℝ) = (k₂ : ℝ))
      · have hpos : 0 < b - a := sub_pos.mpr hab
        have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact ⟨by linarith [div_pos hpos (zero_lt_one.trans hk)], by linarith [div_lt_self hpos hk]⟩
    have hset : {t ∈ Set.Ioo a b | 0 < w₁ t} = Set.Ioo a b := by
      ext t; simp [w₁]
    rw [weightedPosCount_def, hset, hinf.encard_eq, ENat.mul_top (OfNat.ofNat_ne_zero 2), add_top]
    exact ENat.natCast_lt_top (2 * n)
  have hnorm_eq : ∀ x : Fin n → ℝ,
      supNormIcc a b (bojanovPoly ν x) = weightedSupNorm (Set.Icc a b) w₁ (genAlgPoly r x) :=
    fun x ↦ by
      rw [supNormIcc_eq_weightedSupNorm_one, weightedSupNorm_def, weightedSupNorm_def]
      congr 1
      ext v
      simp only [Set.mem_image]
      refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
      rw [abs_bojanovPoly_eq_genAlgPoly, abs_of_nonneg (genAlgPoly_nonneg r x t)]
  have hinf_eq :
      sInf ((fun x ↦ supNormIcc a b (bojanovPoly ν x)) '' closedIntervalSimplex n a b) =
        restrictedBojanovConst r w₁ (Set.Icc a b) := by
    rw [restrictedBojanovConst_Icc_eq]
    congr 1
    ext v
    simp only [Set.mem_image, hnorm_eq]
  obtain ⟨_, x_star, hx_cl, hx_open, hx_R, hx_uniq, _, hinterlacing, hlc_iff⟩ :=
    bojanov_more_general hr hab hw₁_usc hw₁_nonneg hw₁_pos
  have hx_sup : supNormIcc a b (bojanovPoly ν x_star) =
      sInf ((fun x ↦ supNormIcc a b (bojanovPoly ν x)) '' closedIntervalSimplex n a b) := by
    rw [hnorm_eq, hinf_eq, hx_R]
  refine ⟨⟨x_star, ⟨hx_cl, hx_sup⟩, fun x ⟨hx, hsup⟩ ↦ ?_⟩,
    x_star, hx_cl, hx_open, hx_sup, fun x hx ↦ ?_⟩
  · rw [hnorm_eq, hinf_eq] at hsup
    exact (hx_uniq x hx).mp hsup
  · constructor
    · intro hxeq
      rw [hxeq]
      obtain ⟨_, t, ht0_le, htn_le, hlt, ht_val⟩ := (hinterlacing x_star hx_cl).mp rfl
      have ht_mono : StrictMono t :=
        Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hlt i).1.trans (hlt i).2
      have hbdd := bddAbove_weightedSupNorm_image isCompact_Icc
        (continuous_genAlgPoly (fun i ↦ (hr i).le) x_star).continuousOn hw₁_usc hw₁_nonneg
      have ht0_eq : t 0 = a := by
        refine le_antisymm ?_ ht0_le
        by_contra ha_lt
        push Not at ha_lt
        have hlt_prod : genAlgPoly r x_star (t 0) < genAlgPoly r x_star a := by
          have ht0_lt_x : ∀ i : Fin n, t 0 < x_star i := fun i ↦ by
            have h0 : t 0 < x_star ⟨0, hn⟩ := by simpa using (hlt ⟨0, hn⟩).1
            exact h0.trans_le
              ((openIntervalSimplex.strictMono hx_open).monotone
                (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.1))
          have hf_pos : ∀ i : Fin n, 0 < |t 0 - x_star i| ^ (r i) := fun i ↦
            Real.rpow_pos_of_pos (abs_pos.mpr (by linarith [ht0_lt_x i])) (r i)
          have hf_lt : ∀ i : Fin n, |t 0 - x_star i| ^ (r i) < |a - x_star i| ^ (r i) :=
            fun i ↦ by
              have habs_lt : |t 0 - x_star i| < |a - x_star i| := by
                rw [abs_of_neg (by linarith [ht0_lt_x i]), abs_of_neg (by linarith [ht0_lt_x i])]
                linarith
              exact Real.rpow_lt_rpow (abs_nonneg _) habs_lt (hr i)
          rw [genAlgPoly_def, genAlgPoly_def]
          exact finset_prod_lt_prod_of_one_lt (fun i _ ↦ hf_pos i) (fun i _ ↦ (hf_lt i).le)
            ⟨⟨0, hn⟩, Finset.mem_univ _, hf_lt ⟨0, hn⟩⟩
        have h1 := ht_val 0
        simp only [w₁, mul_one] at h1
        have h2 : genAlgPoly r x_star a ≤
            weightedSupNorm (Set.Icc a b) w₁ (genAlgPoly r x_star) := by
          have hle := le_weightedSupNorm (⟨le_rfl, hab.le⟩ : a ∈ Set.Icc a b) hbdd
          rwa [abs_of_nonneg (genAlgPoly_nonneg _ _ _), mul_one] at hle
        linarith
      have htn_eq : t (Fin.last n) = b := by
        refine le_antisymm htn_le ?_
        by_contra hb_gt
        push Not at hb_gt
        have hlt_prod : genAlgPoly r x_star (t (Fin.last n)) < genAlgPoly r x_star b := by
          let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
          have hsucc_last : ilast.succ = Fin.last n := by
            ext; simp only [Fin.val_succ, Fin.val_last, ilast]; omega
          have hx_lt_tn : ∀ i : Fin n, x_star i < t (Fin.last n) := fun i ↦ by
            have hle : x_star i ≤ x_star ilast :=
              (openIntervalSimplex.strictMono hx_open).monotone (show i.1 ≤ n - 1 by omega)
            exact hle.trans_lt (hsucc_last ▸ (hlt ilast).2)
          have hf_pos : ∀ i : Fin n, 0 < |t (Fin.last n) - x_star i| ^ (r i) := fun i ↦
            Real.rpow_pos_of_pos (abs_pos.mpr (by linarith [hx_lt_tn i])) (r i)
          have hf_lt : ∀ i : Fin n,
              |t (Fin.last n) - x_star i| ^ (r i) < |b - x_star i| ^ (r i) := fun i ↦ by
            have habs_lt : |t (Fin.last n) - x_star i| < |b - x_star i| := by
              rw [abs_of_pos (by linarith [hx_lt_tn i]), abs_of_pos (by linarith [hx_lt_tn i])]
              linarith
            exact Real.rpow_lt_rpow (abs_nonneg _) habs_lt (hr i)
          rw [genAlgPoly_def, genAlgPoly_def]
          exact finset_prod_lt_prod_of_one_lt (fun i _ ↦ hf_pos i) (fun i _ ↦ (hf_lt i).le)
            ⟨⟨0, hn⟩, Finset.mem_univ _, hf_lt ⟨0, hn⟩⟩
        have h1 := ht_val (Fin.last n)
        simp only [w₁, mul_one] at h1
        have h2 : genAlgPoly r x_star b ≤
            weightedSupNorm (Set.Icc a b) w₁ (genAlgPoly r x_star) := by
          have hle := le_weightedSupNorm (⟨hab.le, le_rfl⟩ : b ∈ Set.Icc a b) hbdd
          rwa [abs_of_nonneg (genAlgPoly_nonneg _ _ _), mul_one] at hle
        linarith
      refine ⟨t, ht_mono, ht0_eq, htn_eq, fun k ↦ ?_⟩
      have hfactor : ∀ i : Fin n,
          (t k - x_star i) ^ (ν i) =
            (if k.1 ≤ i.1 then (-1 : ℝ) ^ (ν i) else 1) * |t k - x_star i| ^ (r i) := fun i ↦ by
        rw [Real.rpow_natCast]
        by_cases hki : k.1 ≤ i.1
        · have hk_le : k ≤ i.castSucc := hki
          have hneg : t k - x_star i < 0 := by
            linarith [ht_mono.monotone hk_le, (hlt i).1]
          rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hki),
            abs_of_neg hneg, ← mul_pow]
          congr 1; ring
        · have hi_lt : i.succ ≤ k := by change i.1 + 1 ≤ k.1; omega
          have hpos : 0 < t k - x_star i := by
            linarith [(hlt i).2, ht_mono.monotone hi_lt]
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hki h), one_mul, abs_of_pos hpos]
      have hsign_prod :
          (∏ i : Fin n, (if k.1 ≤ i.1 then (-1 : ℝ) ^ (ν i) else 1)) =
            (-1 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k.1 ≤ i.1), ν i) := by
        rw [← Finset.prod_filter, Finset.prod_pow_eq_pow_sum]
      rw [bojanovPoly_def, Finset.prod_congr rfl fun i _ ↦ hfactor i, Finset.prod_mul_distrib,
        hsign_prod, ← genAlgPoly_def, hnorm_eq]
      have htk := ht_val k
      simp only [w₁, mul_one] at htk
      rw [htk]
    · rintro ⟨t, ht_mono, ht0, htn, ht_signed⟩
      apply (hlc_iff hw₁_lc x hx).mpr
      refine ⟨t, ht_mono, fun k ↦ ⟨?_, ?_⟩, fun k ↦ ?_⟩
      · rw [← ht0]; exact ht_mono.monotone (Fin.zero_le k)
      · rw [← htn]; exact ht_mono.monotone (Fin.le_last k)
      · have hnorm_nonneg : 0 ≤ supNormIcc a b (bojanovPoly ν x) := by
          rw [hnorm_eq]
          exact weightedSupNorm_nonneg (Set.nonempty_Icc.mpr hab.le) hw₁_nonneg
        have habs := congr_arg abs (ht_signed k)
        rw [abs_bojanovPoly_eq_genAlgPoly, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg hnorm_nonneg, hnorm_eq] at habs
        dsimp only [w₁, r] at habs ⊢
        simpa using habs

end Papers.arxiv_2112_10169
