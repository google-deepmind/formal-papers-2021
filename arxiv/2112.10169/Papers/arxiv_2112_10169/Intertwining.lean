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

public import Papers.arxiv_2112_10169.SumOfTranslates

import Papers.arxiv_2112_10169.DifferenceHomeomorphism
import Papers.arxiv_2112_10169.Equioscillation
import Papers.arxiv_2112_10169.GeneralPerturbation

/-!
# Minimax-Maximin Equality, Sandwich Property, and Intertwining of Interval Maxima

This module establishes the minimax-maximin duality, unique equioscillation characterizations,
the Sandwich Property, and the Intertwining and Non-Majorization theorems for weighted sums of
translates $F(\mathbf{y}, t) = J(t) + \sum_{j=0}^{n-1} r_j K(t - y_j)$ on $[0, 1]$ for
`arXiv:2112.10169v3`:

1. **Strict minimax-maximin equality and unique equioscillation**:
   `Papers.arxiv_2112_10169.existsUnique_equioscillation_of_strictlyMonotone` shows that for any
   singular,
   strictly monotone kernel $K$ and $n$-field $J$, there is a unique equioscillation node system in
   $\overline{S}_n$. When $K$ is also strictly concave and $J$ is upper semicontinuous on $[0, 1]$,
   `Papers.arxiv_2112_10169.existsUnique_equioscillation_minimax_maximin`,
   `Papers.arxiv_2112_10169.minimax_eq_maximin_strict`, and
   `Papers.arxiv_2112_10169.sandwich_property_strict`
   prove that this unique equioscillation point lies in $Y \subseteq S_n$, is simultaneously the
   unique minimax point and the unique maximin point in $\overline{S}_n$, satisfies
   $M(Y) = M(S_n) = M(\overline{S}_n) = m(\overline{S}_n) = m(S_n) = m(Y)$, and yields the Sandwich
   Property $\underline{m}(\mathbf{x}) \le M(S_n) = m(S_n) \le \overline{m}(\mathbf{x})$.
2. **Monotone minimax-maximin equality via square-root kernel perturbation**:
   For any singular, monotone kernel $K$ and upper semicontinuous $n$-field $J$, passing to
   $K^{(\eta)}(t) = K(t) + \eta \sqrt{|t|}$ as $\eta = 1 / (k + 1) \downarrow 0$ and extracting a
   convergent subsequence in $\overline{S}_n$ yields
   `Papers.arxiv_2112_10169.exists_equioscillation_minimax_maximin_monotone`,
   `Papers.arxiv_2112_10169.minimax_eq_maximin_monotone`,
   `Papers.arxiv_2112_10169.sandwich_property_monotone`, and
   `Papers.arxiv_2112_10169.unique_equioscillation_value_monotone`.
3. **Intertwining and non-majorization of interval maxima**:
   `Papers.arxiv_2112_10169.eq_of_intervalMax_le` and
   `Papers.arxiv_2112_10169.intertwining_intervalMax` prove that
   for a singular, strictly concave, strictly monotone kernel $K$ and upper semicontinuous $n$-field
   $J$, distinct regular node systems $\mathbf{x}, \mathbf{y} \in Y$ cannot satisfy coordinatewise
   majorization $\mathbf{m}(\mathbf{x}) \le \mathbf{m}(\mathbf{y})$ and therefore strictly
   intertwine on two distinct intervals. Consequences include classical Chebyshev polynomial
   intertwining (`Papers.arxiv_2112_10169.chebyshev_intertwining`), strict non-majorization for
   monotone
   kernels (`Papers.arxiv_2112_10169.not_forall_intervalMax_lt_monotone`), coincidence of an
   interval
   maximum between maximin and minimax points
   (`Papers.arxiv_2112_10169.exists_intervalMax_eq_of_maximin_minimax`), and a concrete weighted
   witness
   (`Papers.arxiv_2112_10169.exists_weighted_intertwining_witness`).

## Main declarations

- `Papers.arxiv_2112_10169.existsUnique_equioscillation_of_strictlyMonotone`: uniqueness of the
  equioscillation node system in $\overline{S}_n$ under a singular strictly monotone kernel.
- `Papers.arxiv_2112_10169.existsUnique_equioscillation_minimax_maximin`,
  `Papers.arxiv_2112_10169.minimax_eq_maximin_strict`,
  `Papers.arxiv_2112_10169.sandwich_property_strict`: unique
  minimax/maximin equioscillation, $M = m$, and the Sandwich Property under strict concavity and
  strict monotonicity.
- `Papers.arxiv_2112_10169.exists_equioscillation_minimax_maximin_monotone`,
  `Papers.arxiv_2112_10169.minimax_eq_maximin_monotone`,
  `Papers.arxiv_2112_10169.sandwich_property_monotone`,
  `Papers.arxiv_2112_10169.unique_equioscillation_value_monotone`: minimax-maximin equality,
  equioscillation
  attainment, Sandwich Property, and unique equioscillation value for monotone singular kernels.
- `Papers.arxiv_2112_10169.eq_of_intervalMax_le`,
  `Papers.arxiv_2112_10169.intertwining_intervalMax`: coordinatewise
  non-majorization and strict intertwining of interval maxima on the regularity set $Y$.
- `Papers.arxiv_2112_10169.chebyshev_intertwining`: strict interval-maximum intertwining for monic
  polynomials $\prod_{k=0}^{n-1} (t - x_k)$ on $S_n$.
- `Papers.arxiv_2112_10169.not_forall_intervalMax_lt_monotone`,
  `Papers.arxiv_2112_10169.exists_intervalMax_eq_of_maximin_minimax`: strict non-majorization and
  shared
  extremal interval maximum under singular monotone kernels.
- `Papers.arxiv_2112_10169.exists_weighted_intertwining_witness`: concrete $n = 2$ non-vacuity
  witness with
  distinct positive weights $r = (1, 2)$, $K = \log |\cdot|$, and non-constant field $J(t) = t$.

## Source correspondence

Anchored to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`):

- `\label{cor:minimaxmaximin-spec}` (lines 722–742):
  `Papers.arxiv_2112_10169.existsUnique_equioscillation_minimax_maximin`,
  `Papers.arxiv_2112_10169.minimax_eq_maximin_strict`,
  `Papers.arxiv_2112_10169.sandwich_property_strict`.
- `\label{cor:minimaxmaximin-infty}` (lines 745–783):
  `Papers.arxiv_2112_10169.exists_equioscillation_minimax_maximin_monotone`,
  `Papers.arxiv_2112_10169.minimax_eq_maximin_monotone`,
  `Papers.arxiv_2112_10169.sandwich_property_monotone`,
  `Papers.arxiv_2112_10169.unique_equioscillation_value_monotone`,
  `Papers.arxiv_2112_10169.existsUnique_equioscillation_of_strictlyMonotone`.
- `\label{sec:inter}`, `\label{thm:Intertwining}` (lines 789–792, 926–983):
  `Papers.arxiv_2112_10169.eq_of_intervalMax_le`,
  `Papers.arxiv_2112_10169.intertwining_intervalMax`.
- `\label{cor:Chebyshev}` (lines 1003–1026):
  `Papers.arxiv_2112_10169.chebyshev_intertwining`.
- `\label{cor:non-majorization0}` (lines 1049–1058):
  `Papers.arxiv_2112_10169.not_forall_intervalMax_lt_monotone`.
- Unlabelled corollary after `\label{cor:non-majorization0}` (lines 1060–1071):
  `Papers.arxiv_2112_10169.exists_intervalMax_eq_of_maximin_minimax`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2112_10169

/-! ### 1. Strict Minimax-Maximin Equality and Unique Equioscillation -/

/-- For any singular, strictly monotone kernel $K$, $n$-field function $J$, and positive weights
$r_i > 0$, there exists a unique equioscillation node system $\mathbf{w} \in \overline{S}_n$. -/
theorem existsUnique_equioscillation_of_strictlyMonotone {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i : Fin n, 0 < r i) :
    ∃! w, w ∈ closedSimplex n ∧ IsEquioscillationPoint K J r w := by
  have hr0 : ∀ i : Fin n, 0 ≤ r i := fun i ↦ (hr i).le
  obtain ⟨w, ⟨hwY, hw0⟩, hw_uniq⟩ :=
    existsUnique_mem_regularitySet_diffMap_eq hK_sing hK_sm hJ hr 0
  have hw_cl : w ∈ closedSimplex n :=
    openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp hwY).1
  refine ⟨w, ⟨hw_cl, (diffMap_eq_zero_iff hwY).mp hw0⟩, fun z ⟨hz_cl, hz_eq⟩ ↦ ?_⟩
  exact hw_uniq z ((mem_regularitySet_and_diffMap_eq_zero_iff hK_sing hJ hr0 hz_cl).mpr hz_eq)

/-- Under a singular, strictly concave, strictly monotone kernel $K$, an upper semicontinuous
$n$-field $J$, and positive weights $r_i > 0$, there exists a unique equioscillation point
$\mathbf{w} \in \overline{S}_n$; furthermore, $\mathbf{w} \in Y \subseteq S_n$, and $\mathbf{w}$ is
simultaneously the unique minimax point and the unique maximin point in $\overline{S}_n$. -/
theorem existsUnique_equioscillation_minimax_maximin {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ i : Fin n, 0 < r i) :
    (∃! w, w ∈ closedSimplex n ∧ IsEquioscillationPoint K J r w) ∧
      ∃ w ∈ regularitySet K J r,
        w ∈ openSimplex n ∧
        IsEquioscillationPoint K J r w ∧
        (∀ z ∈ closedSimplex n, IsEquioscillationPoint K J r z ↔ z = w) ∧
        (∀ z ∈ closedSimplex n,
          maxIntervalMax K J r z = minimaxVal K J r (openSimplex n) ↔ z = w) ∧
        (∀ z ∈ closedSimplex n,
          minIntervalMax K J r z = maximinVal K J r (openSimplex n) ↔ z = w) := by
  have hr0 : ∀ i : Fin n, 0 ≤ r i := fun i ↦ (hr i).le
  have hexu := existsUnique_equioscillation_of_strictlyMonotone hK_sing hK_sm hJ hr
  obtain ⟨w, ⟨hw_cl, hw_eq⟩, hw_uniq⟩ := hexu
  have hwY : w ∈ regularitySet K J r :=
    mem_regularitySet_of_isEquioscillationPoint hK_sing hJ hr0 hw_cl hw_eq
  have hw_open : w ∈ openSimplex n := (mem_regularitySet_iff.mp hwY).1
  have hM_open_cl := minimaxVal_openSimplex_eq_closedSimplex hK_sing hJ hr
  have hm_open_cl := maximinVal_openSimplex_eq_closedSimplex hK_sing hJ hr0
  obtain ⟨w₁, hw₁_cl, _, hw₁_min⟩ := exists_minimax_closedSimplex hK_sing hJ hr
  have hw₁_eq_w : w₁ = w := hw_uniq w₁ ⟨hw₁_cl,
    (isEquioscillationPoint_of_maxIntervalMax_eq_minimaxVal hK_sing hK_sc hK_sm hJ hJ_usc hr
      hw₁_cl hw₁_min).1⟩
  have hw_min : maxIntervalMax K J r w = minimaxVal K J r (openSimplex n) := by
    rw [hM_open_cl, ← hw₁_eq_w, hw₁_min]
  obtain ⟨w₂, hw₂_cl, _, hw₂_max⟩ := exists_maximin_closedSimplex hK_sing hJ hr
  have hw₂_eq_w : w₂ = w := hw_uniq w₂ ⟨hw₂_cl,
    (isEquioscillationPoint_of_minIntervalMax_eq_maximinVal hK_sing hK_sc hK_sm hJ hJ_usc hr
      hw₂_cl hw₂_max).2⟩
  have hw_max : minIntervalMax K J r w = maximinVal K J r (openSimplex n) := by
    rw [hm_open_cl, ← hw₂_eq_w, hw₂_max]
  refine ⟨existsUnique_equioscillation_of_strictlyMonotone hK_sing hK_sm hJ hr,
    w, hwY, hw_open, hw_eq,
    fun z hz ↦ ⟨fun h ↦ hw_uniq z ⟨hz, h⟩, fun h ↦ h ▸ hw_eq⟩,
    fun z hz ↦ ⟨fun hz_min ↦ hw_uniq z ⟨hz,
      (isEquioscillationPoint_of_maxIntervalMax_eq_minimaxVal hK_sing hK_sc hK_sm hJ hJ_usc hr hz
        (hM_open_cl ▸ hz_min)).1⟩, fun h ↦ h ▸ hw_min⟩,
    fun z hz ↦ ⟨fun hz_max ↦ hw_uniq z ⟨hz,
      (isEquioscillationPoint_of_minIntervalMax_eq_maximinVal hK_sing hK_sc hK_sm hJ hJ_usc hr hz
        (hm_open_cl ▸ hz_max)).2⟩, fun h ↦ h ▸ hw_max⟩⟩

/-- Under a singular, strictly concave, strictly monotone kernel $K$, an upper semicontinuous
$n$-field $J$, and positive weights $r_i > 0$, the minimax and maximin values coincide across $Y$,
$S_n$, and $\overline{S}_n$: $M(Y) = M(S_n) = M(\overline{S}_n) = m(\overline{S}_n) = m(S_n) =
m(Y)$. -/
theorem minimax_eq_maximin_strict {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ i : Fin n, 0 < r i) :
    minimaxVal K J r (openSimplex n) = maximinVal K J r (openSimplex n) ∧
      minimaxVal K J r (closedSimplex n) = minimaxVal K J r (openSimplex n) ∧
      minimaxVal K J r (regularitySet K J r) = minimaxVal K J r (openSimplex n) ∧
      maximinVal K J r (closedSimplex n) = maximinVal K J r (openSimplex n) ∧
      maximinVal K J r (regularitySet K J r) = maximinVal K J r (openSimplex n) := by
  have hr0 : ∀ i : Fin n, 0 ≤ r i := fun i ↦ (hr i).le
  obtain ⟨_, w, _, hw_open, hw_eq, _, hw_min_iff, hw_max_iff⟩ :=
    existsUnique_equioscillation_minimax_maximin hK_sing hK_sc hK_sm hJ hJ_usc hr
  have hw_cl := openSimplex_subset_closedSimplex n hw_open
  have hw_min := (hw_min_iff w hw_cl).mpr rfl
  have hw_max := (hw_max_iff w hw_cl).mpr rfl
  have hMm : minimaxVal K J r (openSimplex n) = maximinVal K J r (openSimplex n) :=
    hw_min.symm.trans ((isEquioscillationPoint_iff_min_eq_max.mp hw_eq).symm.trans hw_max)
  obtain ⟨hMY, hMS⟩ :=
    minimaxVal_regularitySet_eq_openSimplex_of_strict hK_sing hK_sc hK_sm hJ hJ_usc hr
  exact ⟨hMm, hMS.symm, hMY, (maximinVal_openSimplex_eq_closedSimplex hK_sing hJ hr0).symm,
    maximinVal_regularitySet_eq_openSimplex hK_sing.toIsKernelFunction hJ hr0⟩

/-- **Sandwich Property (Strict Kernel Form)**: under a singular, strictly concave, strictly
monotone kernel $K$, upper semicontinuous $n$-field $J$, and positive weights $r_i > 0$, every node
system $\mathbf{x}$ in $S_n$ (and in $\overline{S}_n$) satisfies
$\underline{m}(\mathbf{x}) \le M(S_n)$ and $m(S_n) \le \overline{m}(\mathbf{x})$. -/
theorem sandwich_property_strict {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ i : Fin n, 0 < r i) :
    (∀ x ∈ openSimplex n,
      minIntervalMax K J r x ≤ minimaxVal K J r (openSimplex n) ∧
        maximinVal K J r (openSimplex n) ≤ maxIntervalMax K J r x) ∧
    (∀ x ∈ closedSimplex n,
      minIntervalMax K J r x ≤ minimaxVal K J r (openSimplex n) ∧
        maximinVal K J r (openSimplex n) ≤ maxIntervalMax K J r x) := by
  have hr0 : ∀ i : Fin n, 0 ≤ r i := fun i ↦ (hr i).le
  obtain ⟨hMm, hMS, _, hmS, _⟩ :=
    minimax_eq_maximin_strict hK_sing hK_sc hK_sm hJ hJ_usc hr
  obtain ⟨x_min, hx_min_cl, hx_min_on, hx_min_eq⟩ := exists_minimax_closedSimplex hK_sing hJ hr
  obtain ⟨y_max, hy_max_cl, hy_max_on, hy_max_eq⟩ := exists_maximin_closedSimplex hK_sing hJ hr
  have hcl : ∀ x ∈ closedSimplex n,
      minIntervalMax K J r x ≤ minimaxVal K J r (openSimplex n) ∧
        maximinVal K J r (openSimplex n) ≤ maxIntervalMax K J r x := fun x hx ↦ by
    refine ⟨?_, ?_⟩
    · calc
        minIntervalMax K J r x ≤ minIntervalMax K J r y_max := hy_max_on hx
        _ = maximinVal K J r (closedSimplex n) := hy_max_eq
        _ = maximinVal K J r (openSimplex n) := hmS
        _ = minimaxVal K J r (openSimplex n) := hMm.symm
    · calc
        maximinVal K J r (openSimplex n) = minimaxVal K J r (openSimplex n) := hMm.symm
        _ = minimaxVal K J r (closedSimplex n) := hMS.symm
        _ = maxIntervalMax K J r x_min := hx_min_eq.symm
        _ ≤ maxIntervalMax K J r x := hx_min_on hx
  exact ⟨fun x hx ↦ hcl x (openSimplex_subset_closedSimplex n hx), hcl⟩

/-! ### 2. Monotone Minimax-Maximin Equality via Square-Root Perturbation -/

private lemma tendsto_coe_mul_zero_only_withBot {α : Type*} {l : Filter α} {δ : α → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (R : ℝ) :
    Tendsto (fun a ↦ ((δ a * R : ℝ) : WithBot ℝ)) l (𝓝 (0 : WithBot ℝ)) := by
  have h0 : Tendsto (fun a ↦ δ a * R) l (𝓝 0) := by
    simpa only [zero_mul] using hδ.mul_const R
  exact ((WithBot.continuous_coe.tendsto 0).comp h0).congr fun _ ↦ rfl

private lemma tendsto_coe_mul_zero_withBot {α : Type*} {l : Filter α} {δ : α → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (R : ℝ) (v : WithBot ℝ) :
    Tendsto (fun a ↦ v + ((δ a * R : ℝ) : WithBot ℝ)) l (𝓝 v) := by
  simpa only [add_zero] using
    tendsto_const_nhds.add (tendsto_coe_mul_zero_only_withBot hδ R)

/-- Under a singular, monotone kernel $K$, an upper semicontinuous $n$-field $J$, and positive
weights $r_i > 0$, there exists a node system $\mathbf{w} \in \overline{S}_n$ belonging to $Y$ that
is an equioscillation point and satisfies
$\underline{m}(\mathbf{w}) = m(S_n) = M(S_n) = \overline{m}(\mathbf{w})$. -/
theorem exists_equioscillation_minimax_maximin_monotone {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hK_mon : IsMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hr : ∀ i : Fin n, 0 < r i) :
    ∃ w ∈ closedSimplex n,
      w ∈ regularitySet K J r ∧
        IsEquioscillationPoint K J r w ∧
        minIntervalMax K J r w = maximinVal K J r (openSimplex n) ∧
        maximinVal K J r (openSimplex n) = minimaxVal K J r (openSimplex n) ∧
        minimaxVal K J r (openSimplex n) = maxIntervalMax K J r w := by
  have hr0 : ∀ i : Fin n, 0 ≤ r i := fun i ↦ (hr i).le
  let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k ↦ by dsimp [η]; positivity
  have hpert : ∀ k : ℕ, ∃ w_k ∈ closedSimplex n,
      IsEquioscillationPoint (sqrtPerturbKernel K (η k)) J r w_k ∧
      maxIntervalMax (sqrtPerturbKernel K (η k)) J r w_k =
        minimaxVal (sqrtPerturbKernel K (η k)) J r (openSimplex n) ∧
      minIntervalMax (sqrtPerturbKernel K (η k)) J r w_k =
        maximinVal (sqrtPerturbKernel K (η k)) J r (openSimplex n) ∧
      minimaxVal (sqrtPerturbKernel K (η k)) J r (openSimplex n) =
        maximinVal (sqrtPerturbKernel K (η k)) J r (openSimplex n) := fun k ↦ by
    have hk_sing := isSingularKernel_sqrtPerturbKernel hK_sing (hη_pos k).le
    have hk_sc := isStrictlyConcaveKernel_sqrtPerturbKernel hK_sing.toIsKernelFunction (hη_pos k)
    have hk_sm := isStrictlyMonotoneKernel_sqrtPerturbKernel hK_mon (hη_pos k)
    obtain ⟨_, wk, _, hwk_open, hwk_eq, _, hwk_min, hwk_max⟩ :=
      existsUnique_equioscillation_minimax_maximin hk_sing hk_sc hk_sm hJ hJ_usc hr
    have hwk_cl := openSimplex_subset_closedSimplex n hwk_open
    have hMm := (minimax_eq_maximin_strict hk_sing hk_sc hk_sm hJ hJ_usc hr).1
    exact ⟨wk, hwk_cl, hwk_eq, (hwk_min wk hwk_cl).mpr rfl, (hwk_max wk hwk_cl).mpr rfl, hMm⟩
  choose wk hwk_cl hwk_eq hwk_mol hwk_mul hMm_k using hpert
  obtain ⟨w, hw_cl, φ, hφ_mono, hw_lim⟩ :=
    (isCompact_closedSimplex n).isSeqCompact hwk_cl
  let δ : ℕ → ℝ := fun l ↦ η (φ l)
  have hδ_pos : ∀ l : ℕ, 0 < δ l := fun l ↦ hη_pos (φ l)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  let R : ℝ := ∑ i : Fin n, r i
  have hm_tendsto : ∀ j : Fin (n + 1),
      Tendsto (fun l ↦ intervalMax (sqrtPerturbKernel K (δ l)) J r (wk (φ l)) j)
        atTop (𝓝 (intervalMax K J r w j)) := fun j ↦ by
    have hcont_j : Tendsto (fun l ↦ intervalMax K J r (wk (φ l)) j)
        atTop (𝓝 (intervalMax K J r w j)) :=
      (continuousOn_intervalMax hK_sing hJ hr j w hw_cl).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hw_lim, Eventually.of_forall fun l ↦ hwk_cl (φ l)⟩)
    have hup_j : Tendsto (fun l ↦ intervalMax K J r (wk (φ l)) j + ((δ l * R : ℝ) : WithBot ℝ))
        atTop (𝓝 (intervalMax K J r w j)) := by
      simpa only [add_zero] using
        hcont_j.add (tendsto_coe_mul_zero_only_withBot hδ_tendsto R)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hcont_j hup_j
      (fun l ↦ le_intervalMax_sqrtPerturbKernel hK_sing.toIsKernelFunction hJ hr0
        (hδ_pos l).le (hwk_cl (φ l)) j)
      (fun l ↦ intervalMax_sqrtPerturbKernel_le hK_sing.toIsKernelFunction hJ hr0
        (hδ_pos l).le (hwk_cl (φ l)) j)
  have hw_eq : IsEquioscillationPoint K J r w :=
    (isEquioscillationPoint_def K J r w).mpr fun i j ↦
      tendsto_nhds_unique (hm_tendsto i) <| (hm_tendsto j).congr fun l ↦
        ((isEquioscillationPoint_def _ J r _).mp (hwk_eq (φ l)) i j).symm
  have hwY : w ∈ regularitySet K J r :=
    mem_regularitySet_of_isEquioscillationPoint hK_sing hJ hr0 hw_cl hw_eq
  obtain ⟨x₀, hx₀_cl, hx₀_min, hx₀_eq⟩ := exists_minimax_closedSimplex hK_sing hJ hr
  have hM_open_cl := minimaxVal_openSimplex_eq_closedSimplex hK_sing hJ hr
  have hM_tendsto : Tendsto (fun l ↦ minimaxVal (sqrtPerturbKernel K (δ l)) J r (openSimplex n))
      atTop (𝓝 (minimaxVal K J r (openSimplex n))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_coe_mul_zero_withBot hδ_tendsto R (minimaxVal K J r (openSimplex n)))
      (fun l ↦ ?_) (fun l ↦ ?_)
    · calc
        minimaxVal K J r (openSimplex n)
          = maxIntervalMax K J r x₀ := hM_open_cl.trans hx₀_eq.symm
        _ ≤ maxIntervalMax K J r (wk (φ l)) := hx₀_min (hwk_cl (φ l))
        _ ≤ maxIntervalMax (sqrtPerturbKernel K (δ l)) J r (wk (φ l)) :=
            le_maxIntervalMax_sqrtPerturbKernel hK_sing.toIsKernelFunction hJ hr0
              (hδ_pos l).le (hwk_cl (φ l))
        _ = minimaxVal (sqrtPerturbKernel K (δ l)) J r (openSimplex n) := hwk_mol (φ l)
    · have hl_sing := isSingularKernel_sqrtPerturbKernel hK_sing (hδ_pos l).le
      have hle_inf : minimaxVal (sqrtPerturbKernel K (δ l)) J r (closedSimplex n) ≤
          maxIntervalMax (sqrtPerturbKernel K (δ l)) J r x₀ := by
        rw [minimaxVal_def]
        exact csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hx₀_cl)
      calc
        minimaxVal (sqrtPerturbKernel K (δ l)) J r (openSimplex n)
          = minimaxVal (sqrtPerturbKernel K (δ l)) J r (closedSimplex n) :=
            minimaxVal_openSimplex_eq_closedSimplex hl_sing hJ hr
        _ ≤ maxIntervalMax (sqrtPerturbKernel K (δ l)) J r x₀ := hle_inf
        _ ≤ maxIntervalMax K J r x₀ + ((δ l * R : ℝ) : WithBot ℝ) :=
            maxIntervalMax_sqrtPerturbKernel_le hK_sing.toIsKernelFunction hJ hr0
              (hδ_pos l).le hx₀_cl
        _ = minimaxVal K J r (openSimplex n) + ((δ l * R : ℝ) : WithBot ℝ) := by
            rw [hx₀_eq, hM_open_cl]
  have hM_eq_w : minimaxVal K J r (openSimplex n) = maxIntervalMax K J r w := by
    have h0_tendsto : Tendsto (fun l ↦ minimaxVal (sqrtPerturbKernel K (δ l)) J r (openSimplex n))
        atTop (𝓝 (maxIntervalMax K J r w)) := by
      rw [← isEquioscillationPoint_iff_eq_maxIntervalMax.mp hw_eq 0]
      refine (hm_tendsto 0).congr fun l ↦ ?_
      rw [isEquioscillationPoint_iff_eq_maxIntervalMax.mp (hwk_eq (φ l)) 0, hwk_mol (φ l)]
    exact tendsto_nhds_unique hM_tendsto h0_tendsto
  obtain ⟨y₀, hy₀_cl, hy₀_max, hy₀_eq⟩ := exists_maximin_closedSimplex hK_sing hJ hr
  have hm_open_cl := maximinVal_openSimplex_eq_closedSimplex hK_sing hJ hr0
  have hm_le_M : maximinVal K J r (openSimplex n) ≤ minimaxVal K J r (openSimplex n) := by
    refine ge_of_tendsto hM_tendsto (Eventually.of_forall fun l ↦ ?_)
    have hl_sing := isSingularKernel_sqrtPerturbKernel hK_sing (hδ_pos l).le
    obtain ⟨yl, hyl_cl, hyl_max, hyl_eq⟩ := exists_maximin_closedSimplex hl_sing hJ hr
    calc
      maximinVal K J r (openSimplex n)
        = minIntervalMax K J r y₀ := hm_open_cl.trans hy₀_eq.symm
      _ ≤ minIntervalMax (sqrtPerturbKernel K (δ l)) J r y₀ :=
          le_minIntervalMax_sqrtPerturbKernel hK_sing.toIsKernelFunction hJ hr0
            (hδ_pos l).le hy₀_cl
      _ ≤ minIntervalMax (sqrtPerturbKernel K (δ l)) J r yl := hyl_max hy₀_cl
      _ = maximinVal (sqrtPerturbKernel K (δ l)) J r (closedSimplex n) := hyl_eq
      _ = maximinVal (sqrtPerturbKernel K (δ l)) J r (openSimplex n) :=
          (maximinVal_openSimplex_eq_closedSimplex hl_sing hJ hr0).symm
      _ = minimaxVal (sqrtPerturbKernel K (δ l)) J r (openSimplex n) := (hMm_k (φ l)).symm
  have hw_min_eq_max := isEquioscillationPoint_iff_min_eq_max.mp hw_eq
  have hM_le_m : minimaxVal K J r (openSimplex n) ≤ maximinVal K J r (openSimplex n) := by
    calc
      minimaxVal K J r (openSimplex n) = maxIntervalMax K J r w := hM_eq_w
      _ = minIntervalMax K J r w := hw_min_eq_max.symm
      _ ≤ minIntervalMax K J r y₀ := hy₀_max hw_cl
      _ = maximinVal K J r (openSimplex n) := hy₀_eq.trans hm_open_cl.symm
  have hm_eq_M : maximinVal K J r (openSimplex n) = minimaxVal K J r (openSimplex n) :=
    le_antisymm hm_le_M hM_le_m
  have hw_mul : minIntervalMax K J r w = maximinVal K J r (openSimplex n) :=
    hw_min_eq_max.trans (hM_eq_w.symm.trans hm_eq_M.symm)
  exact ⟨w, hw_cl, hwY, hw_eq, hw_mul, hm_eq_M, hM_eq_w⟩

/-- Under a singular, monotone kernel $K$, an upper semicontinuous $n$-field $J$, and positive
weights $r_i > 0$, the minimax and maximin values coincide across $Y$, $S_n$, and
$\overline{S}_n$: $M(Y) = M(S_n) = M(\overline{S}_n) = m(\overline{S}_n) = m(S_n) = m(Y)$. -/
theorem minimax_eq_maximin_monotone {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_mon : IsMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hr : ∀ i : Fin n, 0 < r i) :
    minimaxVal K J r (openSimplex n) = maximinVal K J r (openSimplex n) ∧
      minimaxVal K J r (closedSimplex n) = minimaxVal K J r (openSimplex n) ∧
      minimaxVal K J r (regularitySet K J r) = minimaxVal K J r (openSimplex n) ∧
      maximinVal K J r (closedSimplex n) = maximinVal K J r (openSimplex n) ∧
      maximinVal K J r (regularitySet K J r) = maximinVal K J r (openSimplex n) := by
  have hr0 : ∀ i : Fin n, 0 ≤ r i := fun i ↦ (hr i).le
  obtain ⟨w, _, hwY, _, _, hm_eq_M, hM_eq_w⟩ :=
    exists_equioscillation_minimax_maximin_monotone hK_sing hK_mon hJ hJ_usc hr
  have hMS := minimaxVal_openSimplex_eq_closedSimplex hK_sing hJ hr
  have hMY := minimaxVal_regularitySet_eq_openSimplex hK_sing hJ hr
    ⟨w, hwY, hM_eq_w.symm.trans hMS⟩
  exact ⟨hm_eq_M.symm, hMS.symm, hMY,
    (maximinVal_openSimplex_eq_closedSimplex hK_sing hJ hr0).symm,
    maximinVal_regularitySet_eq_openSimplex hK_sing.toIsKernelFunction hJ hr0⟩

/-- **Sandwich Property (Monotone Kernel Form)**: under a singular, monotone kernel $K$, an upper
semicontinuous $n$-field $J$, and positive weights $r_i > 0$, every node system $\mathbf{x}$ in
$S_n$ (and in $\overline{S}_n$) satisfies $\underline{m}(\mathbf{x}) \le M(S_n)$ and
$m(S_n) \le \overline{m}(\mathbf{x})$. -/
theorem sandwich_property_monotone {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_mon : IsMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hr : ∀ i : Fin n, 0 < r i) :
    (∀ x ∈ openSimplex n,
      minIntervalMax K J r x ≤ minimaxVal K J r (openSimplex n) ∧
        maximinVal K J r (openSimplex n) ≤ maxIntervalMax K J r x) ∧
    (∀ x ∈ closedSimplex n,
      minIntervalMax K J r x ≤ minimaxVal K J r (openSimplex n) ∧
        maximinVal K J r (openSimplex n) ≤ maxIntervalMax K J r x) := by
  obtain ⟨hMm, hMS, _, hmS, _⟩ := minimax_eq_maximin_monotone hK_sing hK_mon hJ hJ_usc hr
  obtain ⟨x₀, _, hx₀_min, hx₀_eq⟩ := exists_minimax_closedSimplex hK_sing hJ hr
  obtain ⟨y₀, _, hy₀_max, hy₀_eq⟩ := exists_maximin_closedSimplex hK_sing hJ hr
  have hcl : ∀ x ∈ closedSimplex n,
      minIntervalMax K J r x ≤ minimaxVal K J r (openSimplex n) ∧
        maximinVal K J r (openSimplex n) ≤ maxIntervalMax K J r x := fun x hx ↦
    ⟨(hy₀_max hx).trans_eq (hy₀_eq.trans (hmS.trans hMm.symm)),
      (hMm.symm.trans (hMS.symm.trans hx₀_eq.symm)).trans_le (hx₀_min hx)⟩
  exact ⟨fun x hx ↦ hcl x (openSimplex_subset_closedSimplex n hx), hcl⟩

/-- Under a singular, monotone kernel $K$, an upper semicontinuous $n$-field $J$, and positive
weights $r_i > 0$, $M(S_n) = m(S_n)$ is the unique equioscillation value on $\overline{S}_n$:
every equioscillation point $\mathbf{z} \in \overline{S}_n$ satisfies
$\overline{m}(\mathbf{z}) = M(S_n)$. -/
theorem unique_equioscillation_value_monotone {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_mon : IsMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hr : ∀ i : Fin n, 0 < r i) :
    ∀ z ∈ closedSimplex n, IsEquioscillationPoint K J r z →
      maxIntervalMax K J r z = minimaxVal K J r (openSimplex n) := by
  intro z hz hz_eq
  have hMm := (minimax_eq_maximin_monotone hK_sing hK_mon hJ hJ_usc hr).1
  obtain ⟨hle, hge⟩ := (sandwich_property_monotone hK_sing hK_mon hJ hJ_usc hr).2 z hz
  rw [← isEquioscillationPoint_iff_min_eq_max.mp hz_eq] at hge ⊢
  exact le_antisymm hle (hMm ▸ hge)

/-! ### 3. Intertwining Theorem on the Regularity Set -/

private lemma continuousOn_finset_inf'_real {α ι : Type*} [TopologicalSpace α] {A : Set α}
    (s : Finset ι) (hs : s.Nonempty) {g : ι → α → ℝ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) A) :
    ContinuousOn (fun x ↦ s.inf' hs (fun i ↦ g i x)) A := by
  induction s using Finset.cons_induction with
  | empty => exact absurd rfl hs.ne_empty
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hg a (Finset.mem_cons_self a ∅)
    · exact ((hg a (Finset.mem_cons_self a t)).inf
        (ih ht fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))).congr
        fun x _ ↦ Finset.inf'_cons ht (fun i ↦ g i x)

private lemma eq_of_isMaxOn_minDist {n : ℕ} {K J : ℝ → WithBot ℝ} {r y z₀ : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ i : Fin n, 0 < r i)
    (hy : y ∈ regularitySet K J r) {d₀ : ℝ}
    (hz₀_Z : z₀ ∈ {z ∈ closedSimplex n |
      (∀ j : Fin (n + 1), intervalMax K J r z j ≤ intervalMax K J r y j) ∧
      (∀ j : Fin (n + 1),
        ((realVal (intervalMax K J r y j) - d₀ : ℝ) : WithBot ℝ) ≤ intervalMax K J r z j)})
    (hZY : {z ∈ closedSimplex n |
      (∀ j : Fin (n + 1), intervalMax K J r z j ≤ intervalMax K J r y j) ∧
      (∀ j : Fin (n + 1),
        ((realVal (intervalMax K J r y j) - d₀ : ℝ) : WithBot ℝ) ≤ intervalMax K J r z j)} ⊆
      regularitySet K J r)
    (hmax : IsMaxOn (fun z ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin (n + 1) ↦ realVal (intervalMax K J r y j) - realVal (intervalMax K J r z j)))
      {z ∈ closedSimplex n |
        (∀ j : Fin (n + 1), intervalMax K J r z j ≤ intervalMax K J r y j) ∧
        (∀ j : Fin (n + 1),
          ((realVal (intervalMax K J r y j) - d₀ : ℝ) : WithBot ℝ) ≤ intervalMax K J r z j)} z₀) :
    z₀ = y := by
  have hr0 : ∀ i : Fin n, 0 ≤ r i := fun i ↦ (hr i).le
  let Z : Set (Fin n → ℝ) := {z ∈ closedSimplex n |
    (∀ j : Fin (n + 1), intervalMax K J r z j ≤ intervalMax K J r y j) ∧
    (∀ j : Fin (n + 1),
      ((realVal (intervalMax K J r y j) - d₀ : ℝ) : WithBot ℝ) ≤ intervalMax K J r z j)}
  let ρ : (Fin n → ℝ) → ℝ := fun z ↦ Finset.univ.inf' Finset.univ_nonempty
    (fun j : Fin (n + 1) ↦ realVal (intervalMax K J r y j) - realVal (intervalMax K J r z j))
  let ρ₀ : ℝ := ρ z₀
  have hz₀_reg : z₀ ∈ regularitySet K J r := hZY hz₀_Z
  obtain ⟨hz₀_open, hz₀_ne⟩ := mem_regularitySet_iff.mp hz₀_reg
  have hy_ne := (mem_regularitySet_iff.mp hy).2
  have hρ₀_nonneg : 0 ≤ ρ₀ := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ sub_nonneg.mpr ?_
    have hle := hz₀_Z.2.1 j
    rwa [← coe_realVal_of_ne_bot (hz₀_ne j), ← coe_realVal_of_ne_bot (hy_ne j),
      WithBot.coe_le_coe] at hle
  have hconst : ∀ j : Fin (n + 1),
      realVal (intervalMax K J r y j) - realVal (intervalMax K J r z₀ j) = ρ₀ := by
    by_contra hnot_const
    push Not at hnot_const
    obtain ⟨j₁, hj₁_ne⟩ := hnot_const
    obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin (n + 1) ↦ realVal (intervalMax K J r y j) - realVal (intervalMax K J r z₀ j))
    have hρ₀_le : ∀ j : Fin (n + 1),
        ρ₀ ≤ realVal (intervalMax K J r y j) - realVal (intervalMax K J r z₀ j) :=
      fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
    have hlt_j₁ : ρ₀ < realVal (intervalMax K J r y j₁) - realVal (intervalMax K J r z₀ j₁) :=
      lt_of_le_of_ne (hρ₀_le j₁) hj₁_ne.symm
    have hd₀_ge : ∀ j : Fin (n + 1),
        realVal (intervalMax K J r y j) - realVal (intervalMax K J r z₀ j) ≤ d₀ := fun j ↦ by
      have hge := hz₀_Z.2.2 j
      rw [← coe_realVal_of_ne_bot (hz₀_ne j), WithBot.coe_le_coe] at hge
      linarith
    have hρ₀_lt_d₀ : ρ₀ < d₀ := hlt_j₁.trans_le (hd₀_ge j₁)
    let I_set : Set (Fin (n + 1)) :=
      {i | realVal (intervalMax K J r z₀ i) = realVal (intervalMax K J r y i) - ρ₀}
    let J_set : Set (Fin (n + 1)) := I_setᶜ
    have hI_ne : I_set.Nonempty := ⟨i₀, by dsimp [I_set, ρ₀, ρ]; linarith⟩
    have hJ_ne : J_set.Nonempty := ⟨j₁, fun hj₁I ↦ by dsimp [I_set] at hj₁I; linarith⟩
    have hcont_z₀ : ∀ k : Fin (n + 1), ContinuousAt (fun z ↦ intervalMax K J r z k) z₀ :=
      fun k ↦ (continuousOn_intervalMax hK_sing hJ hr k).continuousAt
        (Filter.mem_of_superset ((isOpen_openSimplex n).mem_nhds hz₀_open)
          (openSimplex_subset_closedSimplex n))
    have hev_reg : ∀ᶠ w in 𝓝 z₀, w ∈ regularitySet K J r :=
      (isOpen_regularitySet hK_sing hJ hr0).mem_nhds hz₀_reg
    have hev_J : ∀ᶠ w in 𝓝 z₀, ∀ j ∈ J_set,
        intervalMax K J r w j < ((realVal (intervalMax K J r y j) - ρ₀ : ℝ) : WithBot ℝ) := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : j ∈ J_set
      · have hj_lt : intervalMax K J r z₀ j <
            ((realVal (intervalMax K J r y j) - ρ₀ : ℝ) : WithBot ℝ) := by
          rw [← coe_realVal_of_ne_bot (hz₀_ne j), WithBot.coe_lt_coe]
          have hle := hρ₀_le j
          have hne : realVal (intervalMax K J r z₀ j) ≠
              realVal (intervalMax K J r y j) - ρ₀ := hj
          exact lt_of_le_of_ne (by linarith) hne
        exact ((hcont_z₀ j).eventually (Iio_mem_nhds hj_lt)).mono fun _ hw _ ↦ hw
      · exact Eventually.of_forall fun _ hmem ↦ absurd hmem hj
    have hev_I : ∀ᶠ w in 𝓝 z₀, ∀ i ∈ I_set,
        ((realVal (intervalMax K J r y i) - d₀ : ℝ) : WithBot ℝ) < intervalMax K J r w i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : i ∈ I_set
      · have hi_gt : ((realVal (intervalMax K J r y i) - d₀ : ℝ) : WithBot ℝ) <
            intervalMax K J r z₀ i := by
          rw [← coe_realVal_of_ne_bot (hz₀_ne i), WithBot.coe_lt_coe]
          have hi_eq : realVal (intervalMax K J r z₀ i) =
              realVal (intervalMax K J r y i) - ρ₀ := hi
          linarith
        exact ((hcont_z₀ i).eventually (Ioi_mem_nhds hi_gt)).mono fun _ hw _ ↦ hw
      · exact Eventually.of_forall fun _ hmem ↦ absurd hmem hi
    obtain ⟨ε, hε, hball⟩ :=
      Metric.eventually_nhds_iff.mp (hev_reg.and (hev_J.and hev_I))
    obtain ⟨w, hw_open, _, hnorm, _, _, _, hmI, hmJ⟩ :=
      gen_max_perturbation_regularitySet hK_sm.isMonotoneKernel hK_sc hJ hJ_usc hr hz₀_reg
        hI_ne hJ_ne disjoint_compl_right (Set.union_compl_self I_set) hε
    obtain ⟨hw_reg, hw_J_lt, hw_I_gt⟩ := hball (y := w) (by rwa [dist_eq_norm])
    have hw_cl := openSimplex_subset_closedSimplex n hw_open
    have hw_ne := (mem_regularitySet_iff.mp hw_reg).2
    have hw_upper_strict : ∀ k : Fin (n + 1),
        intervalMax K J r w k < ((realVal (intervalMax K J r y k) - ρ₀ : ℝ) : WithBot ℝ) := by
      intro k
      by_cases hk : k ∈ I_set
      · refine (hmI k hk).trans_le ?_
        rw [← coe_realVal_of_ne_bot (hz₀_ne k), WithBot.coe_le_coe]
        have hk_eq : realVal (intervalMax K J r z₀ k) =
            realVal (intervalMax K J r y k) - ρ₀ := hk
        linarith
      · exact hw_J_lt k hk
    have hw_Z : w ∈ Z := by
      refine ⟨hw_cl, fun k ↦ ?_, fun k ↦ ?_⟩
      · refine (hw_upper_strict k).le.trans ?_
        nth_rw 2 [← coe_realVal_of_ne_bot (hy_ne k)]
        rw [WithBot.coe_le_coe]
        linarith
      · by_cases hk : k ∈ I_set
        · exact (hw_I_gt k hk).le
        · exact (hz₀_Z.2.2 k).trans (hmJ k hk).le
    have hρ_gt : ρ₀ < ρ w := by
      rw [Finset.lt_inf'_iff]
      intro k _
      have hlt := hw_upper_strict k
      rw [← coe_realVal_of_ne_bot (hw_ne k), WithBot.coe_lt_coe] at hlt
      linarith
    exact hρ_gt.not_ge (hmax hw_Z)
  have hdiff_eq : diffMap K J r z₀ = diffMap K J r y := by
    refine (diffMap_eq_iff_exists_const_shift hz₀_reg hy).mpr ⟨-ρ₀, fun j ↦ ?_⟩
    rw [← coe_realVal_of_ne_bot (hz₀_ne j), ← coe_realVal_of_ne_bot (hy_ne j),
      ← WithBot.coe_add]
    congr 1
    linarith [hconst j]
  exact injOn_diffMap_regularitySet hK_sing hK_sm hJ hr hz₀_reg hy hdiff_eq

/-- **Intertwining Theorem (Non-Majorization Form)**: for any singular, strictly concave, strictly
monotone kernel $K$, upper semicontinuous $n$-field $J$, positive weights $r_i > 0$, and regular
node systems $\mathbf{x}, \mathbf{y} \in Y$, coordinatewise majorization
$m_j(\mathbf{x}) \le m_j(\mathbf{y})$ for all $j \in \mathrm{Fin}(n + 1)$ implies
$\mathbf{x} = \mathbf{y}$. -/
theorem eq_of_intervalMax_le {n : ℕ} {K J : ℝ → WithBot ℝ} {r x y : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ i : Fin n, 0 < r i)
    (hx : x ∈ regularitySet K J r) (hy : y ∈ regularitySet K J r)
    (hle : ∀ j : Fin (n + 1), intervalMax K J r x j ≤ intervalMax K J r y j) :
    x = y := by
  obtain ⟨hx_open, hx_ne⟩ := mem_regularitySet_iff.mp hx
  obtain ⟨hy_open, hy_ne⟩ := mem_regularitySet_iff.mp hy
  let d₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin (n + 1) ↦ realVal (intervalMax K J r y j) - realVal (intervalMax K J r x j))
  let Z : Set (Fin n → ℝ) := {z ∈ closedSimplex n |
    (∀ j : Fin (n + 1), intervalMax K J r z j ≤ intervalMax K J r y j) ∧
    (∀ j : Fin (n + 1),
      ((realVal (intervalMax K J r y j) - d₀ : ℝ) : WithBot ℝ) ≤ intervalMax K J r z j)}
  have hZ_cl : Z ⊆ closedSimplex n := fun _ hz ↦ hz.1
  have hxZ : x ∈ Z := by
    refine ⟨openSimplex_subset_closedSimplex n hx_open, hle, fun j ↦ ?_⟩
    rw [← coe_realVal_of_ne_bot (hx_ne j), WithBot.coe_le_coe]
    have hsup : realVal (intervalMax K J r y j) - realVal (intervalMax K J r x j) ≤ d₀ :=
      Finset.le_sup'
        (fun k : Fin (n + 1) ↦ realVal (intervalMax K J r y k) - realVal (intervalMax K J r x k))
        (Finset.mem_univ j)
    linarith
  have hZY : Z ⊆ regularitySet K J r := by
    intro z hz
    have hz_ne : ∀ j : Fin (n + 1), intervalMax K J r z j ≠ ⊥ :=
      fun j ↦ ne_bot_of_le_ne_bot WithBot.coe_ne_bot (hz.2.2 j)
    have hz_open : z ∈ openSimplex n := by
      by_contra hnot
      obtain ⟨j, hj⟩ := hK_sing.exists_intervalMax_eq_bot_of_mem_degenerateSimplex J r
        (mem_degenerateSimplex_iff.mpr ⟨hz.1, hnot⟩)
      exact hz_ne j hj
    exact mem_regularitySet_iff.mpr ⟨hz_open, hz_ne⟩
  have hZ_compact : IsCompact Z := by
    refine (isCompact_closedSimplex n).of_isClosed_subset
      (closure_subset_iff_isClosed.mp fun z₀ hz₀ ↦ ?_) hZ_cl
    have hz₀_cl := closure_minimal hZ_cl (isClosed_closedSimplex n) hz₀
    have hne_nhds : (𝓝[Z] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz₀
    refine ⟨hz₀_cl, fun j ↦ ?_, fun j ↦ ?_⟩
    · exact le_of_tendsto (((continuousOn_intervalMax hK_sing hJ hr j) z₀ hz₀_cl).mono hZ_cl)
        (eventually_mem_nhdsWithin.mono fun z hz ↦ hz.2.1 j)
    · exact ge_of_tendsto (((continuousOn_intervalMax hK_sing hJ hr j) z₀ hz₀_cl).mono hZ_cl)
        (eventually_mem_nhdsWithin.mono fun z hz ↦ hz.2.2 j)
  let ρ : (Fin n → ℝ) → ℝ := fun z ↦ Finset.univ.inf' Finset.univ_nonempty
    (fun j : Fin (n + 1) ↦ realVal (intervalMax K J r y j) - realVal (intervalMax K J r z j))
  have hρ_cont : ContinuousOn ρ Z := by
    refine continuousOn_finset_inf'_real Finset.univ Finset.univ_nonempty fun j _ ↦ ?_
    refine continuousOn_const.sub fun z hz ↦ ?_
    exact (WithBot.tendsto_unbotD 0 ((mem_regularitySet_iff.mp (hZY hz)).2 j)).comp
      ((continuousOn_intervalMax hK_sing hJ hr j).mono hZ_cl z hz)
  obtain ⟨z₀, hz₀_Z, hz₀_max⟩ := hZ_compact.exists_isMaxOn ⟨x, hxZ⟩ hρ_cont
  have hz₀_eq_y : z₀ = y :=
    eq_of_isMaxOn_minDist hK_sing hK_sc hK_sm hJ hJ_usc hr hy hz₀_Z hZY hz₀_max
  have hρ_z₀_zero : ρ z₀ = 0 := by
    subst hz₀_eq_y
    dsimp only [ρ]
    simp only [sub_self, Finset.inf'_const]
  have hρ_x_nonneg : 0 ≤ ρ x := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ sub_nonneg.mpr ?_
    have hj := hle j
    rwa [← coe_realVal_of_ne_bot (hx_ne j), ← coe_realVal_of_ne_bot (hy_ne j),
      WithBot.coe_le_coe] at hj
  have hρ_x_zero : ρ x = 0 := le_antisymm ((hz₀_max hxZ).trans_eq hρ_z₀_zero) hρ_x_nonneg
  have hx_max : IsMaxOn ρ Z x := fun z hz ↦
    (hz₀_max hz).trans_eq (hρ_z₀_zero.trans hρ_x_zero.symm)
  exact eq_of_isMaxOn_minDist hK_sing hK_sc hK_sm hJ hJ_usc hr hy hxZ hZY hx_max

/-- **Intertwining Theorem (Strict Intertwining Form)**: for any singular, strictly concave,
strictly monotone kernel $K$, upper semicontinuous $n$-field $J$, positive weights $r_i > 0$, and
distinct regular node systems $\mathbf{x}, \mathbf{y} \in Y$, there exist indices
$i, j \in \mathrm{Fin}(n + 1)$ such that $m_j(\mathbf{x}) < m_j(\mathbf{y})$ and
$m_i(\mathbf{y}) < m_i(\mathbf{x})$. -/
theorem intertwining_intervalMax {n : ℕ} {K J : ℝ → WithBot ℝ} {r x y : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ i : Fin n, 0 < r i)
    (hx : x ∈ regularitySet K J r) (hy : y ∈ regularitySet K J r) (hne : x ≠ y) :
    ∃ i j : Fin (n + 1),
      intervalMax K J r x j < intervalMax K J r y j ∧
        intervalMax K J r y i < intervalMax K J r x i := by
  have hex_j : ∃ j : Fin (n + 1), intervalMax K J r x j < intervalMax K J r y j := by
    by_contra hno
    push Not at hno
    exact hne.symm (eq_of_intervalMax_le hK_sing hK_sc hK_sm hJ hJ_usc hr hy hx hno)
  have hex_i : ∃ i : Fin (n + 1), intervalMax K J r y i < intervalMax K J r x i := by
    by_contra hno
    push Not at hno
    exact hne (eq_of_intervalMax_le hK_sing hK_sc hK_sm hJ hJ_usc hr hx hy hno)
  obtain ⟨j, hj⟩ := hex_j
  obtain ⟨i, hi⟩ := hex_i
  exact ⟨i, j, hj, hi⟩

/-! ### 4. Chebyshev Intertwining, Monotone Non-Majorization, and Concrete Witness -/

private lemma regularitySet_eq_openSimplex_of_interior_singularitySet_eq_empty {n : ℕ}
    {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ} (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i : Fin n, 0 ≤ r i) (hInt : interior (singularitySet J) = ∅) :
    regularitySet K J r = openSimplex n := by
  rw [regularitySet_eq_interlacingSet hK hJ hr, finitenessSet_eq_diff]
  exact interlacingSet_Icc_diff_eq_openSimplex_of_interior_eq_empty hInt

private lemma sumOfTranslates_logKernel_zeroField_unit {n : ℕ} (z : Fin n → ℝ) {t : ℝ}
    (hne : ∀ k : Fin n, t ≠ z k) :
    sumOfTranslates logKernel zeroField (fun _ ↦ 1) z t =
      (Real.log |∏ k : Fin n, (t - z k)| : WithBot ℝ) := by
  rw [sumOfTranslates_def, zeroField_apply, zero_add, pureSumOfTranslates_def]
  have hterm : ∀ k : Fin n, posMulWithBot 1 (logKernel (t - z k)) =
      (Real.log |t - z k| : WithBot ℝ) := fun k ↦ by
    rw [posMulWithBot_one, logKernel_of_ne_zero (sub_ne_zero.mpr (hne k))]
  have hsum_coe : (∑ k : Fin n, (Real.log |t - z k| : WithBot ℝ)) =
      ((∑ k : Fin n, Real.log |t - z k| : ℝ) : WithBot ℝ) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp only [Finset.sum_insert ha, ih, WithBot.coe_add]
  simp only [hterm]
  rw [hsum_coe, ← Real.log_prod fun k _ ↦ abs_ne_zero.mpr (sub_ne_zero.mpr (hne k)),
    Finset.abs_prod]

private lemma intervalMax_logKernel_zeroField_eq_log_sSup {n : ℕ} {z : Fin n → ℝ}
    (hz : z ∈ openSimplex n) (l : Fin (n + 1)) :
    0 < sSup ((fun t ↦ |∏ k : Fin n, (t - z k)|) '' nodeInterval z l) ∧
      intervalMax logKernel zeroField (fun _ ↦ 1) z l =
        (Real.log (sSup ((fun t ↦ |∏ k : Fin n, (t - z k)|) '' nodeInterval z l)) :
          WithBot ℝ) := by
  let P : ℝ → ℝ := fun t ↦ |∏ k : Fin n, (t - z k)|
  have hz_cl := openSimplex_subset_closedSimplex n hz
  have hP_cont : Continuous P := by fun_prop
  obtain ⟨t₁, ht₁, ht₁_max⟩ := (isCompact_nodeInterval z l).exists_isMaxOn
    (nonempty_nodeInterval_of_mem_closedSimplex hz_cl l) hP_cont.continuousOn
  have hsSup_eq : sSup (P '' nodeInterval z l) = P t₁ :=
    le_antisymm (csSup_le ((nonempty_nodeInterval_of_mem_closedSimplex hz_cl l).image P)
      (by rintro _ ⟨t, ht, rfl⟩; exact ht₁_max ht))
      (le_csSup ⟨P t₁, by rintro _ ⟨t, ht, rfl⟩; exact ht₁_max ht⟩ (Set.mem_image_of_mem P ht₁))
  have hsing_empty : interior (singularitySet zeroField) = ∅ := by
    have heq : singularitySet zeroField = ∅ := by
      ext t
      rw [mem_singularitySet_iff, zeroField_apply]
      exact ⟨fun ⟨_, hb⟩ ↦ absurd hb WithBot.zero_ne_bot, False.elim⟩
    rw [heq, interior_empty]
  have hz_reg : z ∈ regularitySet logKernel zeroField (fun _ ↦ 1) := by
    rw [regularitySet_eq_openSimplex_of_interior_singularitySet_eq_empty
      isSingularKernel_logKernel (isFieldFunction_zeroField n) (fun _ ↦ zero_le_one) hsing_empty]
    exact hz
  have hm_ne_bot : intervalMax logKernel zeroField (fun _ ↦ 1) z l ≠ ⊥ :=
    (mem_regularitySet_iff.mp hz_reg).2 l
  obtain ⟨t₀, ht₀, _, ht₀_eq⟩ := exists_isMaxOn_nodeInterval isKernelFunction_logKernel
    (fun _ ↦ zero_lt_one) (upperSemicontinuous_zeroField.upperSemicontinuousOn _) hz_cl l
  have ht₀_ne : ∀ k : Fin n, t₀ ≠ z k := fun k htk ↦ hm_ne_bot <| by
    rw [← ht₀_eq]
    exact sumOfTranslates_eq_bot_iff.mpr (Or.inr ⟨k, by rw [htk, sub_self, logKernel_zero]⟩)
  have hPt₀_pos : 0 < P t₀ :=
    abs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (ht₀_ne k))
  have hPt₁_pos : 0 < P t₁ := hPt₀_pos.trans_le (ht₁_max ht₀)
  have ht₁_ne : ∀ k : Fin n, t₁ ≠ z k := fun k htk ↦ hPt₁_pos.ne' <| by
    dsimp only [P]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (sub_eq_zero.mpr htk), abs_zero]
  refine ⟨hsSup_eq ▸ hPt₁_pos, hsSup_eq ▸ le_antisymm ?_ ?_⟩
  · rw [← ht₀_eq, sumOfTranslates_logKernel_zeroField_unit z ht₀_ne, WithBot.coe_le_coe]
    exact Real.log_le_log hPt₀_pos (ht₁_max ht₀)
  · rw [← sumOfTranslates_logKernel_zeroField_unit z ht₁_ne]
    exact le_intervalMax isKernelFunction_logKernel (isFieldFunction_zeroField n)
      (fun _ ↦ zero_le_one) hz_cl ht₁

/-- **Classical Chebyshev Intertwining**: for any two distinct node systems
$\mathbf{x}, \mathbf{y} \in S_n$, there exist distinct interval indices
$i \ne j$ in $\mathrm{Fin}(n + 1)$ such that
$\sup_{t \in I_i(\mathbf{x})} |\prod_k (t - x_k)| <
 \sup_{t \in I_i(\mathbf{y})} |\prod_k (t - y_k)|$ and
$\sup_{t \in I_j(\mathbf{y})} |\prod_k (t - y_k)| <
 \sup_{t \in I_j(\mathbf{x})} |\prod_k (t - x_k)|$. -/
theorem chebyshev_intertwining {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ openSimplex n) (hy : y ∈ openSimplex n) (hne : x ≠ y) :
    ∃ i j : Fin (n + 1), i ≠ j ∧
      sSup ((fun t ↦ |∏ k : Fin n, (t - x k)|) '' nodeInterval x i) <
        sSup ((fun t ↦ |∏ k : Fin n, (t - y k)|) '' nodeInterval y i) ∧
      sSup ((fun t ↦ |∏ k : Fin n, (t - y k)|) '' nodeInterval y j) <
        sSup ((fun t ↦ |∏ k : Fin n, (t - x k)|) '' nodeInterval x j) := by
  have hsing_empty : interior (singularitySet zeroField) = ∅ := by
    have heq : singularitySet zeroField = ∅ := by
      ext t
      rw [mem_singularitySet_iff, zeroField_apply]
      exact ⟨fun ⟨_, hb⟩ ↦ absurd hb WithBot.zero_ne_bot, False.elim⟩
    rw [heq, interior_empty]
  have hreg_eq := regularitySet_eq_openSimplex_of_interior_singularitySet_eq_empty
    (r := fun _ : Fin n ↦ (1 : ℝ)) isSingularKernel_logKernel (isFieldFunction_zeroField n)
    (fun _ ↦ zero_le_one) hsing_empty
  obtain ⟨j, i, hi_lt, hj_lt⟩ := intertwining_intervalMax isSingularKernel_logKernel
    isStrictlyConcaveKernel_logKernel isStrictlyMonotoneKernel_logKernel
    (isFieldFunction_zeroField n) (upperSemicontinuous_zeroField.upperSemicontinuousOn _)
    (fun _ ↦ zero_lt_one) (hreg_eq.symm ▸ hx) (hreg_eq.symm ▸ hy) hne
  obtain ⟨hxi_pos, hxi_eq⟩ := intervalMax_logKernel_zeroField_eq_log_sSup hx i
  obtain ⟨hyi_pos, hyi_eq⟩ := intervalMax_logKernel_zeroField_eq_log_sSup hy i
  obtain ⟨hxj_pos, hxj_eq⟩ := intervalMax_logKernel_zeroField_eq_log_sSup hx j
  obtain ⟨hyj_pos, hyj_eq⟩ := intervalMax_logKernel_zeroField_eq_log_sSup hy j
  have hi_sSup :
      sSup ((fun t ↦ |∏ k : Fin n, (t - x k)|) '' nodeInterval x i) <
        sSup ((fun t ↦ |∏ k : Fin n, (t - y k)|) '' nodeInterval y i) := by
    rw [hxi_eq, hyi_eq, WithBot.coe_lt_coe] at hi_lt
    exact (Real.log_lt_log_iff hxi_pos hyi_pos).mp hi_lt
  have hj_sSup :
      sSup ((fun t ↦ |∏ k : Fin n, (t - y k)|) '' nodeInterval y j) <
        sSup ((fun t ↦ |∏ k : Fin n, (t - x k)|) '' nodeInterval x j) := by
    rw [hyj_eq, hxj_eq, WithBot.coe_lt_coe] at hj_lt
    exact (Real.log_lt_log_iff hyj_pos hxj_pos).mp hj_lt
  refine ⟨i, j, fun hij ↦ ?_, hi_sSup, hj_sSup⟩
  subst hij
  exact lt_asymm hi_sSup hj_sSup

/-- **Non-Majorization Theorem**: under a singular, monotone kernel $K$, an upper semicontinuous
$n$-field $J$, and positive weights $r_i > 0$, strict coordinatewise majorization
$m_j(\mathbf{y}) < m_j(\mathbf{x})$ for every $j \in \mathrm{Fin}(n + 1)$ cannot hold between any
two regular node systems $\mathbf{x}, \mathbf{y} \in Y$. -/
theorem not_forall_intervalMax_lt_monotone {n : ℕ} {K J : ℝ → WithBot ℝ} {r x y : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_mon : IsMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hr : ∀ i : Fin n, 0 < r i)
    (hx : x ∈ regularitySet K J r) (hy : y ∈ regularitySet K J r) :
    ¬ ∀ j : Fin (n + 1), intervalMax K J r y j < intervalMax K J r x j := by
  intro hlt
  have hr0 : ∀ i : Fin n, 0 ≤ r i := fun i ↦ (hr i).le
  have hne : y ≠ x := fun heq ↦ lt_irrefl _ (heq ▸ hlt 0)
  obtain ⟨hx_open, hx_ne⟩ := mem_regularitySet_iff.mp hx
  obtain ⟨hy_open, hy_ne⟩ := mem_regularitySet_iff.mp hy
  have hx_cl := openSimplex_subset_closedSimplex n hx_open
  have hy_cl := openSimplex_subset_closedSimplex n hy_open
  have hev_lt : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ j : Fin (n + 1),
        intervalMax (sqrtPerturbKernel K η) J r y j <
          intervalMax (sqrtPerturbKernel K η) J r x j := by
    rw [Filter.eventually_all]
    intro j
    let mid : ℝ := (realVal (intervalMax K J r y j) + realVal (intervalMax K J r x j)) / 2
    have hlt_j := hlt j
    rw [← coe_realVal_of_ne_bot (hy_ne j), ← coe_realVal_of_ne_bot (hx_ne j),
      WithBot.coe_lt_coe] at hlt_j
    have hy_mid : intervalMax K J r y j < (mid : WithBot ℝ) := by
      rw [← coe_realVal_of_ne_bot (hy_ne j), WithBot.coe_lt_coe]
      dsimp [mid]; linarith
    have hx_mid : (mid : WithBot ℝ) < intervalMax K J r x j := by
      rw [← coe_realVal_of_ne_bot (hx_ne j), WithBot.coe_lt_coe]
      dsimp [mid]; linarith
    have hty := (tendsto_intervalMax_sqrtPerturbKernel hK_sing.toIsKernelFunction hJ hr0
      hy_cl j).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have htx := (tendsto_intervalMax_sqrtPerturbKernel hK_sing.toIsKernelFunction hJ hr0
      hx_cl j).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    filter_upwards [hty.eventually (Iio_mem_nhds hy_mid),
      htx.eventually (Ioi_mem_nhds hx_mid)] with η hηy hηx
    exact hηy.trans hηx
  have hev_all : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      0 < η ∧ ∀ j : Fin (n + 1),
        intervalMax (sqrtPerturbKernel K η) J r y j <
          intervalMax (sqrtPerturbKernel K η) J r x j := by
    filter_upwards [self_mem_nhdsWithin, hev_lt] with η hη hlt_η
    exact ⟨hη, hlt_η⟩
  obtain ⟨η, hη_pos, hη_lt⟩ := hev_all.exists
  have hx_reg_η : x ∈ regularitySet (sqrtPerturbKernel K η) J r :=
    mem_regularitySet_iff.mpr ⟨hx_open, fun j ↦ ne_bot_of_le_ne_bot (hx_ne j)
      (le_intervalMax_sqrtPerturbKernel hK_sing.toIsKernelFunction hJ hr0 hη_pos.le hx_cl j)⟩
  have hy_reg_η : y ∈ regularitySet (sqrtPerturbKernel K η) J r :=
    mem_regularitySet_iff.mpr ⟨hy_open, fun j ↦ ne_bot_of_le_ne_bot (hy_ne j)
      (le_intervalMax_sqrtPerturbKernel hK_sing.toIsKernelFunction hJ hr0 hη_pos.le hy_cl j)⟩
  exact hne (eq_of_intervalMax_le (isSingularKernel_sqrtPerturbKernel hK_sing hη_pos.le)
    (isStrictlyConcaveKernel_sqrtPerturbKernel hK_sing.toIsKernelFunction hη_pos)
    (isStrictlyMonotoneKernel_sqrtPerturbKernel hK_mon hη_pos) hJ hJ_usc hr hy_reg_η hx_reg_η
    fun j ↦ (hη_lt j).le)

/-- Under a singular, monotone kernel $K$, an upper semicontinuous $n$-field $J$, and positive
weights $r_i > 0$, if $\mathbf{x}, \mathbf{y} \in Y$ attain the maximin and minimax values
$\underline{m}(\mathbf{x}) = m(S_n)$ and $\overline{m}(\mathbf{y}) = M(S_n)$, then there exists an
interval index $j \in \mathrm{Fin}(n + 1)$ such that
$m_j(\mathbf{x}) = m(S_n) = M(S_n) = m_j(\mathbf{y})$. -/
theorem exists_intervalMax_eq_of_maximin_minimax {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r x y : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hK_mon : IsMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hr : ∀ i : Fin n, 0 < r i)
    (hx : x ∈ regularitySet K J r) (hy : y ∈ regularitySet K J r)
    (hx_max : minIntervalMax K J r x = maximinVal K J r (openSimplex n))
    (hy_min : maxIntervalMax K J r y = minimaxVal K J r (openSimplex n)) :
    ∃ j : Fin (n + 1),
      intervalMax K J r x j = maximinVal K J r (openSimplex n) ∧
        maximinVal K J r (openSimplex n) = minimaxVal K J r (openSimplex n) ∧
        minimaxVal K J r (openSimplex n) = intervalMax K J r y j := by
  have hMm := (minimax_eq_maximin_monotone hK_sing hK_mon hJ hJ_usc hr).1
  by_contra hnone
  push Not at hnone
  refine not_forall_intervalMax_lt_monotone hK_sing hK_mon hJ hJ_usc hr hx hy fun j ↦ ?_
  have hy_le : intervalMax K J r y j ≤ minimaxVal K J r (openSimplex n) :=
    (intervalMax_le_maxIntervalMax K J r y j).trans_eq hy_min
  have hx_ge : maximinVal K J r (openSimplex n) ≤ intervalMax K J r x j :=
    hx_max.symm.trans_le (minIntervalMax_le_intervalMax K J r x j)
  by_cases hxj : intervalMax K J r x j = maximinVal K J r (openSimplex n)
  · have hyj_ne : minimaxVal K J r (openSimplex n) ≠ intervalMax K J r y j :=
      hnone j hxj hMm.symm
    exact (lt_of_le_of_ne hy_le hyj_ne.symm).trans_le (hMm ▸ hx_ge)
  · exact (hy_le.trans_eq hMm).trans_lt (lt_of_le_of_ne hx_ge (Ne.symm hxj))

private lemma infinite_Ioo_zero_one : (Set.Ioo (0 : ℝ) 1).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) (fun k₁ k₂ heq ↦ ?_) (fun k ↦ ?_)
  · have hdiv := (div_eq_div_iff (by positivity : (k₁ : ℝ) + 2 ≠ 0) (by positivity)).mp heq
    exact Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  · have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by positivity, div_lt_one (by positivity) |>.mpr hk⟩

/-- Concrete intended-domain joint non-vacuity witness for $n = 2$ with distinct positive weights
$r = (1, 2)$, logarithmic kernel $K = \log |\cdot|$, and non-constant upper semicontinuous
$2$-field $J(t) = t$ on $[0, 1]$, simultaneously satisfying every hypothesis of the difference-map
homeomorphism, strict minimax-maximin equioscillation, and intertwining theorems, with explicit
distinct regular node systems $\mathbf{x} = (1/4, 1/2)$ and $\mathbf{y} = (1/3, 2/3)$ exhibiting
strict interval-maximum intertwining. -/
theorem exists_weighted_intertwining_witness :
    let r : Fin 2 → ℝ := ![1, 2]
    let J : ℝ → WithBot ℝ := fun t ↦ (t : WithBot ℝ)
    let x : Fin 2 → ℝ := ![1 / 4, 1 / 2]
    let y : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    r 0 ≠ r 1 ∧
      (∀ i : Fin 2, 0 < r i) ∧
      IsSingularKernel logKernel ∧
      IsStrictlyConcaveKernel logKernel ∧
      IsMonotoneKernel logKernel ∧
      IsStrictlyMonotoneKernel logKernel ∧
      IsFieldFunction 2 J ∧
      UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1) ∧
      J 0 ≠ J 1 ∧
      x ∈ regularitySet logKernel J r ∧
      y ∈ regularitySet logKernel J r ∧
      x ≠ y ∧
      (∃! w, w ∈ closedSimplex 2 ∧ IsEquioscillationPoint logKernel J r w) ∧
      minimaxVal logKernel J r (openSimplex 2) = maximinVal logKernel J r (openSimplex 2) ∧
      ∃ i j : Fin 3,
        intervalMax logKernel J r x j < intervalMax logKernel J r y j ∧
          intervalMax logKernel J r y i < intervalMax logKernel J r x i := by
  intro r J x y
  have hr_ne : r 0 ≠ r 1 := by norm_num [r]
  have hr_pos : ∀ i : Fin 2, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1) :=
    WithBot.continuous_coe.upperSemicontinuous.upperSemicontinuousOn _
  have hJ_field : IsFieldFunction 2 J := by
    refine isFieldFunction_of_upperSemicontinuousOn hJ_usc
      (two_mul_lt_weightedPointCount_iff.mpr (Or.inl ?_))
    have heq : finitenessSet J ∩ Set.Ioo 0 1 = Set.Ioo (0 : ℝ) 1 := by
      ext t
      exact ⟨fun h ↦ h.2, fun ht ↦
        ⟨mem_finitenessSet_iff.mpr ⟨Set.Ioo_subset_Icc_self ht, WithBot.coe_ne_bot⟩, ht⟩⟩
    rw [heq, infinite_Ioo_zero_one.encard_eq]
    exact ENat.natCast_lt_top 2
  have hJ_nonconst : J 0 ≠ J 1 := by
    dsimp only [J]
    exact fun h ↦ zero_ne_one (WithBot.coe_inj.mp h)
  have hsing_empty : interior (singularitySet J) = ∅ := by
    have heq : singularitySet J = ∅ := by
      ext t
      rw [mem_singularitySet_iff]
      exact ⟨fun ⟨_, hb⟩ ↦ absurd hb WithBot.coe_ne_bot, False.elim⟩
    rw [heq, interior_empty]
  have hreg_eq : regularitySet logKernel J r = openSimplex 2 :=
    (regularitySet_eq_openSimplex_iff (by norm_num : 2 ≤ 2) isSingularKernel_logKernel
      hJ_field (fun i ↦ (hr_pos i).le)).mpr hsing_empty
  have hx_open : x ∈ openSimplex 2 := by
    rw [mem_openSimplex_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> norm_num [x]
    · fin_cases i <;> fin_cases j <;> simp_all [x]; norm_num
  have hy_open : y ∈ openSimplex 2 := by
    rw [mem_openSimplex_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> norm_num [y]
    · fin_cases i <;> fin_cases j <;> simp_all [y]; norm_num
  have hx_reg : x ∈ regularitySet logKernel J r := hreg_eq.symm ▸ hx_open
  have hy_reg : y ∈ regularitySet logKernel J r := hreg_eq.symm ▸ hy_open
  have hxy_ne : x ≠ y := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num [x, y] at h0
  exact ⟨hr_ne, hr_pos, isSingularKernel_logKernel, isStrictlyConcaveKernel_logKernel,
    isMonotoneKernel_logKernel, isStrictlyMonotoneKernel_logKernel, hJ_field, hJ_usc, hJ_nonconst,
    hx_reg, hy_reg, hxy_ne,
    existsUnique_equioscillation_of_strictlyMonotone isSingularKernel_logKernel
      isStrictlyMonotoneKernel_logKernel hJ_field hr_pos,
    (minimax_eq_maximin_strict isSingularKernel_logKernel isStrictlyConcaveKernel_logKernel
      isStrictlyMonotoneKernel_logKernel hJ_field hJ_usc hr_pos).1,
    intertwining_intervalMax isSingularKernel_logKernel isStrictlyConcaveKernel_logKernel
      isStrictlyMonotoneKernel_logKernel hJ_field hJ_usc hr_pos hx_reg hy_reg hxy_ne⟩

end Papers.arxiv_2112_10169

end
