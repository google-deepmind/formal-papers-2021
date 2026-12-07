module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir García-Morales, "A constructive
   theory of shape", arXiv:2106.13709, https://arxiv.org/abs/2106.13709, DOI:
   https://doi.org/10.1016/j.chaos.2021.111426. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13709.ShapeEmbedding

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Smoothness, Asymptotic Limits, Landmark Recovery, and Non-Oscillatory Interpolation

This module establishes under standard Lean axioms the analytic regularity, small- and
large-smoothing asymptotic limits, exact landmark and scene recovery formulas, non-degenerate
$M = 2$ convex-hull counterexample for the unedited printed periodic scene formula, and
two-landmark strict monotonicity properties of constructive shape and scene embeddings.

## Main declarations

* **Infinite differentiability ($C^\infty$ smoothness)**:
  `Papers.arxiv_2106_13709.contDiff_openWeight`,
  `Papers.arxiv_2106_13709.contDiffOn_openWeight_joint`,
  `Papers.arxiv_2106_13709.contDiff_openShape`,
  `Papers.arxiv_2106_13709.contDiffOn_openShape_joint`,
  `Papers.arxiv_2106_13709.contDiff_closedWeight`,
  `Papers.arxiv_2106_13709.contDiffOn_closedWeight_joint`,
  `Papers.arxiv_2106_13709.contDiff_closedShape`,
  `Papers.arxiv_2106_13709.contDiffOn_closedShape_joint`,
  `Papers.arxiv_2106_13709.contDiff_openScene_right`,
  `Papers.arxiv_2106_13709.contDiff_closedScene_right`.
* **Zero-smoothing limits ($\kappa \to 0^+$, $\eta \to 0^+$) and landmark/scene recovery**:
  `Papers.arxiv_2106_13709.tendsto_openWeight_natCast_nhdsGT_zero`,
  `Papers.arxiv_2106_13709.tendsto_closedWeight_natCast_nhdsGT_zero`,
  `Papers.arxiv_2106_13709.tendsto_openShape_nhdsGT_zero`,
  `Papers.arxiv_2106_13709.tendsto_openShape_nhdsGT_zero_of_mem_Icc`,
  `Papers.arxiv_2106_13709.tendsto_openShape_add_nhdsGT_zero`,
  `Papers.arxiv_2106_13709.tendsto_openShape_natCast_nhdsGT_zero`,
  `Papers.arxiv_2106_13709.tendsto_closedShape_natCast_nhdsGT_zero`,
  `Papers.arxiv_2106_13709.tendsto_openScene_natCast_nhdsGT_zero`,
  `Papers.arxiv_2106_13709.tendsto_closedScene_natCast_nhdsGT_zero`,
  `Papers.arxiv_2106_13709.tendsto_closedScenePrinted_natCast_nhdsGT_zero`.
* **Large-smoothing limits ($\kappa \to \infty$, $\eta \to \infty$) and centroid collapse**:
  `Papers.arxiv_2106_13709.tendsto_openWeight_atTop`,
  `Papers.arxiv_2106_13709.tendsto_closedWeight_atTop`,
  `Papers.arxiv_2106_13709.tendsto_openShape_atTop`,
  `Papers.arxiv_2106_13709.tendsto_closedShape_atTop`,
  `Papers.arxiv_2106_13709.tendsto_openScene_atTop`,
  `Papers.arxiv_2106_13709.tendsto_closedScene_atTop`,
  `Papers.arxiv_2106_13709.tendsto_closedScenePrinted_atTop`.
* **Non-degenerate $M = 2$ convex-hull counterexample for `closedScenePrinted`**:
  `Papers.arxiv_2106_13709.disjoint_range_openShape_two_horizontal`,
  `Papers.arxiv_2106_13709.closedScenePrinted_two_notMem_convexHull`.
* **Non-oscillatory two-landmark strict monotonicity**:
  `Papers.arxiv_2106_13709.strictMono_openWeight_two_one`,
  `Papers.arxiv_2106_13709.strictAnti_openWeight_two_zero`,
  `Papers.arxiv_2106_13709.strictMono_openShape_two_of_lt`,
  `Papers.arxiv_2106_13709.strictAnti_openShape_two_of_gt`.

## Source correspondence

Formalizes the analytic regularity, asymptotic, recovery, and monotonicity results of Vladimir
García-Morales, *A constructive theory of shape*
(`shapetheory.tex`, `arXiv:2106.13709v2`):

* Section I (line 100) and Section V.A (lines 346, 351): $C^\infty$ smoothness in $t$ and joint
  $C^\infty$ smoothness on $\{(\kappa, t) \in \mathbb{R}^2 \mid 0 < \kappa\}$ for open and closed
  weights, shapes, and scenes, together with non-oscillatory two-landmark strict monotonicity.
* Section II (lines 149–158, Eqs. (10)–(11)): convergence of open $\kappa$-shapes as
  $\kappa \to 0^+$ to the step contour `stepShape` on $[-1/2, N - 1/2]$ and $[0, N - 1]$, local
  cell recovery at $t = n + \delta$ ($|\delta| < 1/2$), and collapse to `landmarkCentroid` as
  $\kappa \to \infty$.
* Section II (lines 184–198, Eqs. (18)–(19)): collapse of closed $\kappa$-shapes to
  `landmarkCentroid` as $\kappa \to \infty$, and exact recovery of every landmark $r_n$ at integer
  node $t = n$ as $\kappa \to 0^+$ for both open and closed $\kappa$-shapes.
* Section II (lines 213–221, Eqs. (20)–(23)): collapse of type-I and type-II $\eta$-scenes to the
  average shape as $\eta \to \infty$, and recovery of the $n$-th component shape at integer scene
  parameter $q = n$ as $\eta \to 0^+$.

## Formalization notes

* **Section II, line 211 (`arXiv:2106.13709v2`, Eq. (21))**:
  In the type-II $\eta$-family scene formula
  $\mathbf{S}_\eta(t, q) = \frac{\sum_{j=0}^{M-1} \mathbf{r}_{\kappa_j}(t, j)
  \Pi_\eta(q - j, 1/2; M)}{\sum_{j=0}^{M-1} \Pi_\eta(t - j, 1/2; M)}$, the printed denominator
  evaluates $\Pi_\eta$ at $t - j$ rather than $q - j$. Because $\sum_{j=0}^{M-1} \mathcal{B}(\sin
  (\pi(t - j)/M), \sin(\pi/(2M))) = 1$ for all $M \ge 2$ and $t \in \mathbb{R}$
  (`sum_bFunction_sin_sub_half_eq_one`) and $\eta \Pi_\eta(x, 1/2; M) \to \sin(\pi/(2M))$
  independently of $x$ (`tendsto_mul_piKappa_atTop`), this statement discrepancy does not alter
  either the $\eta \to \infty$ average-shape limit (`tendsto_closedScenePrinted_atTop`) or the
  $\eta \to 0^+$ integer-node recovery limit for $M \ge 2$
  (`tendsto_closedScenePrinted_natCast_nhdsGT_zero`). However, at finite $\eta > 0$ off the
  diagonal $q = t$, `closedScenePrinted` fails to stay inside the convex hull of the component
  shapes: `closedScenePrinted_two_notMem_convexHull` exhibits two disjoint non-constant planar open
  shapes (`disjoint_range_openShape_two_horizontal`) whose printed scene value at $\eta = 1/10$,
  $t = 1/2$, $q = 0$ escapes the convex hull of $\{s_0(1/2), s_1(1/2)\}$, whereas the
  $q$-normalized scene `closedScene` always remains inside that convex hull
  (`closedScene_mem_convexHull`).
-/

@[expose] public section

namespace Papers.arxiv_2106_13709

/-! ### 1. Infinite Differentiability ($C^\infty$ Smoothness) -/

/-- Jointly shifting the second coordinate by $-c$ preserves the open half-plane
$\{(\kappa, t) \in \mathbb{R}^2 \mid 0 < \kappa\}$ smoothly. -/
private lemma contDiffOn_shift_snd (c : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ (p.1, p.2 - c)) {p : ℝ × ℝ | 0 < p.1} :=
  (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn

private lemma mapsTo_shift_snd (c : ℝ) :
    Set.MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2 - c)) {p : ℝ × ℝ | 0 < p.1} {p : ℝ × ℝ | 0 < p.1} :=
  fun _ hp ↦ hp

private lemma contDiffOn_bKappa_sub_snd (c y : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ bKappa p.1 (p.2 - c) y) {p : ℝ × ℝ | 0 < p.1} := by
  have heq : (fun p : ℝ × ℝ ↦ bKappa p.1 (p.2 - c) y) =
      (fun q : ℝ × ℝ ↦ bKappa q.1 q.2 y) ∘ (fun p : ℝ × ℝ ↦ (p.1, p.2 - c)) := rfl
  rw [heq]
  exact (contDiffOn_bKappa_joint y).comp (contDiffOn_shift_snd c) (mapsTo_shift_snd c)

private lemma contDiffOn_piKappa_sub_snd (c y T : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ piKappa p.1 (p.2 - c) y T) {p : ℝ × ℝ | 0 < p.1} := by
  have heq : (fun p : ℝ × ℝ ↦ piKappa p.1 (p.2 - c) y T) =
      (fun q : ℝ × ℝ ↦ piKappa q.1 q.2 y T) ∘ (fun p : ℝ × ℝ ↦ (p.1, p.2 - c)) := rfl
  rw [heq]
  exact (contDiffOn_piKappa_joint y T).comp (contDiffOn_shift_snd c) (mapsTo_shift_snd c)

section ScalarSmoothness

/-- For $N \neq 0$ and $\kappa > 0$, each open-shape weight $t \mapsto
\mathrm{openWeight}(N, \kappa, t, j)$ is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_openWeight (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun t ↦ openWeight N κ t j) := by
  simp_rw [openWeight_apply]
  have hNpos : (0 : ℝ) < (N : ℝ) / 2 := by
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    linarith
  have hnum : ContDiff ℝ ⊤ (fun t ↦ bKappa κ (t - j) (1 / 2)) := by
    have heq : (fun t : ℝ ↦ bKappa κ (t - j) (1 / 2)) =
        (fun x ↦ bKappa κ x (1 / 2)) ∘ (fun t ↦ t - j) := rfl
    rw [heq]
    exact (contDiff_bKappa_left hκ.ne' (1 / 2)).comp (contDiff_id.sub contDiff_const)
  have hden : ContDiff ℝ ⊤ (fun t ↦ bKappa κ (t - ((N : ℝ) - 1) / 2) ((N : ℝ) / 2)) := by
    have heq : (fun t : ℝ ↦ bKappa κ (t - ((N : ℝ) - 1) / 2) ((N : ℝ) / 2)) =
        (fun x ↦ bKappa κ x ((N : ℝ) / 2)) ∘ (fun t ↦ t - ((N : ℝ) - 1) / 2) := rfl
    rw [heq]
    exact (contDiff_bKappa_left hκ.ne' ((N : ℝ) / 2)).comp (contDiff_id.sub contDiff_const)
  exact hnum.div hden fun t ↦ (bKappa_pos hκ hNpos _).ne'

/-- For $N \neq 0$, each open-shape weight $(\kappa, t) \mapsto
\mathrm{openWeight}(N, \kappa, t, j)$ is jointly $C^\infty$ on
$\{(\kappa, t) \in \mathbb{R}^2 \mid 0 < \kappa\}$. -/
theorem contDiffOn_openWeight_joint (N : ℕ) [NeZero N] (j : Fin N) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ openWeight N p.1 p.2 j) {p : ℝ × ℝ | 0 < p.1} := by
  simp_rw [openWeight_apply]
  have hNpos : (0 : ℝ) < (N : ℝ) / 2 := by
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    linarith
  exact (contDiffOn_bKappa_sub_snd j (1 / 2)).div
    (contDiffOn_bKappa_sub_snd (((N : ℝ) - 1) / 2) ((N : ℝ) / 2))
    fun _ hp ↦ (bKappa_pos hp hNpos _).ne'

/-- For $N \neq 0$ and $\kappa > 0$, each closed-shape weight $t \mapsto
\mathrm{closedWeight}(N, \kappa, t, j)$ is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_closedWeight (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun t ↦ closedWeight N κ t j) := by
  simp_rw [closedWeight_apply]
  have hterm (i : Fin N) : ContDiff ℝ ⊤ (fun t ↦ piKappa κ (t - i) (1 / 2) N) := by
    have heq : (fun t : ℝ ↦ piKappa κ (t - i) (1 / 2) N) =
        (fun x ↦ piKappa κ x (1 / 2) N) ∘ (fun t ↦ t - i) := rfl
    rw [heq]
    exact (contDiff_piKappa_left hκ.ne' (1 / 2) N).comp (contDiff_id.sub contDiff_const)
  exact (hterm j).div (ContDiff.sum fun i _ ↦ hterm i) fun t ↦ (sum_piKappa_half_pos N hκ t).ne'

/-- For $N \neq 0$, each closed-shape weight $(\kappa, t) \mapsto
\mathrm{closedWeight}(N, \kappa, t, j)$ is jointly $C^\infty$ on
$\{(\kappa, t) \in \mathbb{R}^2 \mid 0 < \kappa\}$. -/
theorem contDiffOn_closedWeight_joint (N : ℕ) [NeZero N] (j : Fin N) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ closedWeight N p.1 p.2 j) {p : ℝ × ℝ | 0 < p.1} := by
  simp_rw [closedWeight_apply]
  exact (contDiffOn_piKappa_sub_snd j (1 / 2) N).div
    (ContDiffOn.sum fun i _ ↦ contDiffOn_piKappa_sub_snd i (1 / 2) N)
    fun p hp ↦ (sum_piKappa_half_pos N hp p.2).ne'

end ScalarSmoothness

section VectorSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For $N \neq 0$ and $\kappa > 0$, the open $\kappa$-shape $t \mapsto \mathbf{r}_\kappa(t)$ in a
real normed space $E$ is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_openShape (N : ℕ) [NeZero N] (r : Fin N → E) {κ : ℝ} (hκ : 0 < κ) :
    ContDiff ℝ ⊤ (openShape N r κ) := by
  rw [show openShape N r κ = fun t ↦ ∑ j : Fin N, openWeight N κ t j • r j from
    funext (openShape_apply N r κ)]
  exact ContDiff.sum fun j _ ↦ (contDiff_openWeight N hκ j).smul contDiff_const

/-- For $N \neq 0$, the open $\kappa$-shape $(\kappa, t) \mapsto \mathbf{r}_\kappa(t)$ in a real
normed space $E$ is jointly $C^\infty$ on $\{(\kappa, t) \in \mathbb{R}^2 \mid 0 < \kappa\}$. -/
theorem contDiffOn_openShape_joint (N : ℕ) [NeZero N] (r : Fin N → E) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ openShape N r p.1 p.2) {p : ℝ × ℝ | 0 < p.1} := by
  simp_rw [openShape_apply]
  exact ContDiffOn.sum fun j _ ↦ (contDiffOn_openWeight_joint N j).smul contDiffOn_const

/-- For $N \neq 0$ and $\kappa > 0$, the closed $\kappa$-shape $t \mapsto \mathbf{r}_\kappa(t)$ in
a real normed space $E$ is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_closedShape (N : ℕ) [NeZero N] (r : Fin N → E) {κ : ℝ} (hκ : 0 < κ) :
    ContDiff ℝ ⊤ (closedShape N r κ) := by
  rw [show closedShape N r κ = fun t ↦ ∑ j : Fin N, closedWeight N κ t j • r j from
    funext (closedShape_apply N r κ)]
  exact ContDiff.sum fun j _ ↦ (contDiff_closedWeight N hκ j).smul contDiff_const

/-- For $N \neq 0$, the closed $\kappa$-shape $(\kappa, t) \mapsto \mathbf{r}_\kappa(t)$ in a real
normed space $E$ is jointly $C^\infty$ on $\{(\kappa, t) \in \mathbb{R}^2 \mid 0 < \kappa\}$. -/
theorem contDiffOn_closedShape_joint (N : ℕ) [NeZero N] (r : Fin N → E) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ closedShape N r p.1 p.2) {p : ℝ × ℝ | 0 < p.1} := by
  simp_rw [closedShape_apply]
  exact ContDiffOn.sum fun j _ ↦ (contDiffOn_closedWeight_joint N j).smul contDiffOn_const

/-- For $M \neq 0$ and $\eta > 0$, a type-I open $\eta$-scene is $C^\infty$ in its scene parameter
$q \in \mathbb{R}$ at every fixed $t \in \mathbb{R}$. -/
theorem contDiff_openScene_right (M : ℕ) [NeZero M] (shapes : Fin M → ℝ → E) {η : ℝ} (hη : 0 < η)
    (t : ℝ) : ContDiff ℝ ⊤ (fun q ↦ openScene M shapes η t q) := by
  simp_rw [openScene_apply]
  exact contDiff_openShape M (fun j ↦ shapes j t) hη

/-- For $M \neq 0$ and $\eta > 0$, a type-II closed $\eta$-scene is $C^\infty$ in its scene
parameter $q \in \mathbb{R}$ at every fixed $t \in \mathbb{R}$. -/
theorem contDiff_closedScene_right (M : ℕ) [NeZero M] (shapes : Fin M → ℝ → E) {η : ℝ}
    (hη : 0 < η) (t : ℝ) : ContDiff ℝ ⊤ (fun q ↦ closedScene M shapes η t q) := by
  simp_rw [closedScene_apply]
  exact contDiff_closedShape M (fun j ↦ shapes j t) hη

end VectorSmoothness

/-! ### 2. Small-$\kappa$ Limits and Landmark/Scene Recovery -/

section ScalarSmallKappa

/-- As $\kappa \to 0^+$, the open-shape weight $\mathrm{openWeight}(N, \kappa, n, j)$ at landmark
node $n \in \mathrm{Fin}\,N$ converges to $1$ when $n = j$ and $0$ otherwise. -/
theorem tendsto_openWeight_natCast_nhdsGT_zero {N : ℕ} (n j : Fin N) :
    Filter.Tendsto (fun κ ↦ openWeight N κ n j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if n = j then 1 else 0)) := by
  simp_rw [openWeight_eq_div_sum_bKappa]
  have hterm (i : Fin N) :
      Filter.Tendsto (fun κ ↦ bKappa κ ((n : ℝ) - i) (1 / 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (if n = i then 1 else 0)) := by
    have hb : bFunction ((n : ℝ) - i) (1 / 2) = if n = i then 1 else 0 := by
      simpa only [add_zero, Fin.val_inj] using
        bFunction_sub_nat_add_of_abs_lt_half (n := n) (j := i) (δ := 0) (by norm_num)
    rw [← hb]
    exact tendsto_bKappa_nhdsGT_zero ((n : ℝ) - i) (1 / 2)
  have hden_eq : ∑ i : Fin N, (if n = i then (1 : ℝ) else 0) = 1 := by simp
  have hden := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦ hterm i
  rw [hden_eq] at hden
  simpa only [div_one, Pi.div_def] using (hterm j).div hden one_ne_zero

/-- As $\kappa \to 0^+$, the closed-shape weight $\mathrm{closedWeight}(N, \kappa, n, j)$ at
landmark node $n \in \mathrm{Fin}\,N$ converges to $1$ when $n = j$ and $0$ otherwise. -/
theorem tendsto_closedWeight_natCast_nhdsGT_zero {N : ℕ} [NeZero N] (n j : Fin N) :
    Filter.Tendsto (fun κ ↦ closedWeight N κ n j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if n = j then 1 else 0)) := by
  simp_rw [closedWeight_apply]
  have hden_eq : ∑ i : Fin N, (if n = i then (1 : ℝ) else 0) = 1 := by simp
  have hden := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦
    tendsto_piKappa_sub_nat_nhdsGT_zero n i
  rw [hden_eq] at hden
  simpa only [div_one, Pi.div_def] using (tendsto_piKappa_sub_nat_nhdsGT_zero n j).div hden
    one_ne_zero

end ScalarSmallKappa

section VectorSmallKappa

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On $[-1/2, N - 1/2]$ ($N \neq 0$), the open $\kappa$-shape $\mathbf{r}_\kappa(t)$ converges as
$\kappa \to 0^+$ to the unsmoothed step contour `stepShape N r t`. -/
theorem tendsto_openShape_nhdsGT_zero {N : ℕ} [NeZero N] (r : Fin N → E) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2) ((N : ℝ) - 1 / 2)) :
    Filter.Tendsto (fun κ ↦ openShape N r κ t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (stepShape N r t)) := by
  simp_rw [openShape_eq_div_sum_bKappa, stepShape_apply]
  have hden_lim : Filter.Tendsto (fun κ ↦ ∑ j : Fin N, bKappa κ (t - j) (1 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ j : Fin N, bFunction (t - j) (1 / 2))) :=
    tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦
      tendsto_bKappa_nhdsGT_zero (t - j) (1 / 2)
  have hnum_lim : Filter.Tendsto (fun κ ↦ ∑ j : Fin N, bKappa κ (t - j) (1 / 2) • r j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ j : Fin N, bFunction (t - j) (1 / 2) • r j)) :=
    tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦
      (tendsto_bKappa_nhdsGT_zero (t - j) (1 / 2)).smul_const (r j)
  exact (hden_lim.inv₀ (sum_bFunction_pos_of_mem_Icc ht).ne').smul hnum_lim

/-- On the landmark parameter interval $[0, N - 1]$ ($N \neq 0$), the open $\kappa$-shape
$\mathbf{r}_\kappa(t)$ converges as $\kappa \to 0^+$ to `stepShape N r t`. -/
theorem tendsto_openShape_nhdsGT_zero_of_mem_Icc {N : ℕ} [NeZero N] (r : Fin N → E) {t : ℝ}
    (ht : t ∈ Set.Icc 0 ((N : ℝ) - 1)) :
    Filter.Tendsto (fun κ ↦ openShape N r κ t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (stepShape N r t)) :=
  tendsto_openShape_nhdsGT_zero r ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- On the open unit cell $|\delta| < 1/2$ around landmark node $n \in \mathrm{Fin}\,N$, the open
$\kappa$-shape $\mathbf{r}_\kappa(n + \delta)$ converges as $\kappa \to 0^+$ to the $n$-th landmark
$r_n$. -/
theorem tendsto_openShape_add_nhdsGT_zero {N : ℕ} [NeZero N] (r : Fin N → E) (n : Fin N)
    {δ : ℝ} (hδ : |δ| < 1 / 2) :
    Filter.Tendsto (fun κ ↦ openShape N r κ ((n : ℝ) + δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (r n)) := by
  have hδ' := abs_lt.mp hδ
  have hn0 : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg _
  have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast n.isLt
  rw [← stepShape_add_of_abs_lt_half r n hδ]
  exact tendsto_openShape_nhdsGT_zero r ⟨by linarith, by linarith⟩

/-- Landmark recovery for open $\kappa$-shapes: evaluating at integer node $t = n$ ($n \in
\mathrm{Fin}\,N$) and letting $\kappa \to 0^+$ recovers the $n$-th landmark $r_n$. -/
theorem tendsto_openShape_natCast_nhdsGT_zero {N : ℕ} [NeZero N] (r : Fin N → E) (n : Fin N) :
    Filter.Tendsto (fun κ ↦ openShape N r κ n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (r n)) := by
  simpa only [add_zero] using tendsto_openShape_add_nhdsGT_zero r n (δ := 0) (by norm_num)

private lemma sum_ite_eq_smul {K : ℕ} (v : Fin K → E) (n : Fin K) :
    ∑ j : Fin K, (if n = j then (1 : ℝ) else 0) • v j = v n := by
  have hterm (j : Fin K) :
      (if n = j then (1 : ℝ) else 0) • v j = if j = n then v n else 0 := by
    by_cases h : j = n
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  simp

/-- Landmark recovery for closed $\kappa$-shapes: evaluating at integer node $t = n$ ($n \in
\mathrm{Fin}\,N$) and letting $\kappa \to 0^+$ recovers the $n$-th landmark $r_n$. -/
theorem tendsto_closedShape_natCast_nhdsGT_zero {N : ℕ} [NeZero N] (r : Fin N → E) (n : Fin N) :
    Filter.Tendsto (fun κ ↦ closedShape N r κ n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (r n)) := by
  simp_rw [closedShape_apply]
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦
    (tendsto_closedWeight_natCast_nhdsGT_zero n j).smul_const (r j)
  rwa [sum_ite_eq_smul r n] at hlim

/-- Scene recovery for type-I open $\eta$-scenes: evaluating at integer scene index $q = n$ ($n \in
\mathrm{Fin}\,M$) and letting $\eta \to 0^+$ recovers the $n$-th component shape at $t$. -/
theorem tendsto_openScene_natCast_nhdsGT_zero {M : ℕ} [NeZero M] (shapes : Fin M → ℝ → E)
    (t : ℝ) (n : Fin M) :
    Filter.Tendsto (fun η ↦ openScene M shapes η t n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (shapes n t)) := by
  simp_rw [openScene_apply]
  exact tendsto_openShape_natCast_nhdsGT_zero (fun j ↦ shapes j t) n

/-- Scene recovery for type-II closed $\eta$-scenes: evaluating at integer scene index $q = n$
($n \in \mathrm{Fin}\,M$) and letting $\eta \to 0^+$ recovers the $n$-th component shape at $t$. -/
theorem tendsto_closedScene_natCast_nhdsGT_zero {M : ℕ} [NeZero M] (shapes : Fin M → ℝ → E)
    (t : ℝ) (n : Fin M) :
    Filter.Tendsto (fun η ↦ closedScene M shapes η t n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (shapes n t)) := by
  simp_rw [closedScene_apply]
  exact tendsto_closedShape_natCast_nhdsGT_zero (fun j ↦ shapes j t) n

/-- Scene recovery for the printed type-II scene formula `closedScenePrinted`: for $M \ge 2$,
evaluating at integer scene index $q = n$ ($n \in \mathrm{Fin}\,M$) and letting $\eta \to 0^+$
recovers `shapes n t` for every $t \in \mathbb{R}$, because the unsmoothed periodic denominator
sums identically to $1$ when $M \ge 2$. -/
theorem tendsto_closedScenePrinted_natCast_nhdsGT_zero {M : ℕ} (hM : 2 ≤ M)
    (shapes : Fin M → ℝ → E) (t : ℝ) (n : Fin M) :
    Filter.Tendsto (fun η ↦ closedScenePrinted M shapes η t n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (shapes n t)) := by
  have : NeZero M := ⟨by omega⟩
  simp_rw [closedScenePrinted_apply]
  have hden : Filter.Tendsto (fun η ↦ ∑ j : Fin M, piKappa η (t - j) (1 / 2) M)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin M)) fun j _ ↦
      tendsto_piKappa_nhdsGT_zero (t - j) (1 / 2) M
    rwa [sum_bFunction_sin_sub_half_eq_one hM t] at hlim
  have hnum : Filter.Tendsto (fun η ↦ ∑ j : Fin M, piKappa η ((n : ℝ) - j) (1 / 2) M • shapes j t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (shapes n t)) := by
    have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin M)) fun j _ ↦
      (tendsto_piKappa_sub_nat_nhdsGT_zero n j).smul_const (shapes j t)
    rwa [sum_ite_eq_smul (fun j ↦ shapes j t) n] at hlim
  simpa only [inv_one, one_smul] using (hden.inv₀ one_ne_zero).smul hnum

end VectorSmallKappa

/-! ### 3. Large-$\kappa$ Centroid and Average-Shape Collapse -/

section ScalarLargeKappa

/-- As $\kappa \to +\infty$, every open-shape weight $\mathrm{openWeight}(N, \kappa, t, j)$
($N \neq 0$) converges to the uniform weight $1 / N$. -/
theorem tendsto_openWeight_atTop {N : ℕ} [NeZero N] (t : ℝ) (j : Fin N) :
    Filter.Tendsto (fun κ ↦ openWeight N κ t j) Filter.atTop (nhds ((N : ℝ)⁻¹)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hden0 : (N : ℝ) / 2 ≠ 0 := div_ne_zero hN0 two_ne_zero
  have hquot := (tendsto_mul_bKappa_atTop (t - j) (1 / 2)).div
    (tendsto_mul_bKappa_atTop (t - ((N : ℝ) - 1) / 2) ((N : ℝ) / 2)) hden0
  have hval : (1 / 2 : ℝ) / ((N : ℝ) / 2) = (N : ℝ)⁻¹ := by field_simp [hN0]
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κ hκ
  dsimp only [Pi.div_apply]
  rw [openWeight_apply, mul_div_mul_left _ _ hκ.ne']

/-- As $\kappa \to +\infty$, every closed-shape weight $\mathrm{closedWeight}(N, \kappa, t, j)$
($N \neq 0$) converges to the uniform weight $1 / N$. -/
theorem tendsto_closedWeight_atTop {N : ℕ} [NeZero N] (t : ℝ) (j : Fin N) :
    Filter.Tendsto (fun κ ↦ closedWeight N κ t j) Filter.atTop (nhds ((N : ℝ)⁻¹)) := by
  set s : ℝ := Real.sin (Real.pi * (1 / 2) / N)
  have hs : 0 < s := sin_pi_div_two_nat_pos N
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hden_lim : Filter.Tendsto (fun κ ↦ ∑ i : Fin N, κ * piKappa κ (t - i) (1 / 2) N)
      Filter.atTop (nhds ((N : ℝ) * s)) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦
      tendsto_mul_piKappa_atTop (t - i) (1 / 2) N
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  have hquot := (tendsto_mul_piKappa_atTop (t - j) (1 / 2) N).div hden_lim
    (mul_ne_zero hN0 hs.ne')
  have hval : s / ((N : ℝ) * s) = (N : ℝ)⁻¹ := by field_simp [hN0, hs.ne']
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κ hκ
  dsimp only [Pi.div_apply]
  rw [closedWeight_apply, ← Finset.mul_sum, mul_div_mul_left _ _ hκ.ne']

end ScalarLargeKappa

section VectorLargeKappa

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Centroid collapse for open $\kappa$-shapes: for $N \neq 0$ and every $t \in \mathbb{R}$,
$\mathbf{r}_\kappa(t)$ converges as $\kappa \to +\infty$ to the landmark centroid
`landmarkCentroid N r`. -/
theorem tendsto_openShape_atTop {N : ℕ} [NeZero N] (r : Fin N → E) (t : ℝ) :
    Filter.Tendsto (fun κ ↦ openShape N r κ t) Filter.atTop (nhds (landmarkCentroid N r)) := by
  simp_rw [openShape_apply]
  rw [landmarkCentroid_apply, Finset.smul_sum]
  exact tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦
    (tendsto_openWeight_atTop t j).smul_const (r j)

/-- Centroid collapse for closed $\kappa$-shapes: for $N \neq 0$ and every $t \in \mathbb{R}$,
$\mathbf{r}_\kappa(t)$ converges as $\kappa \to +\infty$ to the landmark centroid
`landmarkCentroid N r`. -/
theorem tendsto_closedShape_atTop {N : ℕ} [NeZero N] (r : Fin N → E) (t : ℝ) :
    Filter.Tendsto (fun κ ↦ closedShape N r κ t) Filter.atTop (nhds (landmarkCentroid N r)) := by
  simp_rw [closedShape_apply]
  rw [landmarkCentroid_apply, Finset.smul_sum]
  exact tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦
    (tendsto_closedWeight_atTop t j).smul_const (r j)

/-- Average-shape collapse for type-I open $\eta$-scenes: for $M \neq 0$ and all $t, q \in
\mathbb{R}$, `openScene M shapes η t q` converges as $\eta \to +\infty$ to the arithmetic mean
`landmarkCentroid M (fun j ↦ shapes j t)` of the component shapes at time $t$. -/
theorem tendsto_openScene_atTop {M : ℕ} [NeZero M] (shapes : Fin M → ℝ → E) (t q : ℝ) :
    Filter.Tendsto (fun η ↦ openScene M shapes η t q)
      Filter.atTop (nhds (landmarkCentroid M (fun j ↦ shapes j t))) := by
  simp_rw [openScene_apply]
  exact tendsto_openShape_atTop (fun j ↦ shapes j t) q

/-- Average-shape collapse for type-II closed $\eta$-scenes: for $M \neq 0$ and all $t, q \in
\mathbb{R}$, `closedScene M shapes η t q` converges as $\eta \to +\infty$ to
`landmarkCentroid M (fun j ↦ shapes j t)`. -/
theorem tendsto_closedScene_atTop {M : ℕ} [NeZero M] (shapes : Fin M → ℝ → E) (t q : ℝ) :
    Filter.Tendsto (fun η ↦ closedScene M shapes η t q)
      Filter.atTop (nhds (landmarkCentroid M (fun j ↦ shapes j t))) := by
  simp_rw [closedScene_apply]
  exact tendsto_closedShape_atTop (fun j ↦ shapes j t) q

/-- Average-shape collapse for the printed type-II scene formula `closedScenePrinted`: for
$M \neq 0$ and all $t, q \in \mathbb{R}$, `closedScenePrinted M shapes η t q` also converges as
$\eta \to +\infty$ to `landmarkCentroid M (fun j ↦ shapes j t)`. -/
theorem tendsto_closedScenePrinted_atTop {M : ℕ} [NeZero M] (shapes : Fin M → ℝ → E) (t q : ℝ) :
    Filter.Tendsto (fun η ↦ closedScenePrinted M shapes η t q)
      Filter.atTop (nhds (landmarkCentroid M (fun j ↦ shapes j t))) := by
  set s : ℝ := Real.sin (Real.pi * (1 / 2) / M)
  have hs : 0 < s := sin_pi_div_two_nat_pos M
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hden_lim : Filter.Tendsto (fun η ↦ ∑ j : Fin M, η * piKappa η (t - j) (1 / 2) M)
      Filter.atTop (nhds ((M : ℝ) * s)) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin M)) fun j _ ↦
      tendsto_mul_piKappa_atTop (t - j) (1 / 2) M
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  have hnum_lim :
      Filter.Tendsto (fun η ↦ ∑ j : Fin M, (η * piKappa η (q - j) (1 / 2) M) • shapes j t)
        Filter.atTop (nhds (∑ j : Fin M, s • shapes j t)) :=
    tendsto_finsetSum (Finset.univ : Finset (Fin M)) fun j _ ↦
      (tendsto_mul_piKappa_atTop (q - j) (1 / 2) M).smul_const (shapes j t)
  have hprod := (hden_lim.inv₀ (mul_ne_zero hM0 hs.ne')).smul hnum_lim
  have htarget : ((M : ℝ) * s)⁻¹ • ∑ j : Fin M, s • shapes j t =
      landmarkCentroid M (fun j ↦ shapes j t) := by
    rw [← Finset.smul_sum, smul_smul, landmarkCentroid_apply]
    congr 1
    field_simp [hM0, hs.ne']
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with η hη
  rw [closedScenePrinted_apply, ← Finset.mul_sum]
  have hpull : ∑ j : Fin M, (η * piKappa η (q - j) (1 / 2) M) • shapes j t =
      η • ∑ j : Fin M, piKappa η (q - j) (1 / 2) M • shapes j t := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_smul η (piKappa η (q - j) (1 / 2) M) (shapes j t)
  rw [hpull, smul_smul]
  congr 1
  field_simp [hη.ne']

end VectorLargeKappa

/-! ### 4. Non-Degenerate $M = 2$ Convex-Hull Disproof for `closedScenePrinted` -/

private lemma tanh_eq_one_sub_two_div (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  have hx : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h : 1 - Real.tanh x = 2 / (Real.exp (2 * x) + 1) := by
    rw [Real.one_sub_tanh, Real.cosh_eq, Real.exp_neg, show 2 * x = x + x by ring, Real.exp_add]
    field_simp [hx]
  linarith

/-- The two horizontal two-landmark open shapes joining $(2, 0)$ to $(3, 0)$ and $(2, 1)$ to
$(3, 1)$ at smoothing parameter $\kappa = 1$ have disjoint ranges in $\mathbb{R}^2$. -/
theorem disjoint_range_openShape_two_horizontal :
    Disjoint (Set.range (openShape 2 ![euclid2 2 0, euclid2 3 0] 1))
      (Set.range (openShape 2 ![euclid2 2 1, euclid2 3 1] 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t₀, rfl⟩ ⟨t₁, heq⟩
  have hy0 : openShape 2 ![euclid2 2 0, euclid2 3 0] 1 t₀ 1 = 0 := by
    rw [openShape_euclid_apply]
    have hc : (fun j : Fin 2 ↦ (![euclid2 2 0, euclid2 3 0] j) 1) = fun _ ↦ (0 : ℝ) := by
      ext j; fin_cases j <;> simp
    rw [hc, openShape_const 2 (0 : ℝ) zero_lt_one t₀]
  have hy1 : openShape 2 ![euclid2 2 1, euclid2 3 1] 1 t₁ 1 = 1 := by
    rw [openShape_euclid_apply]
    have hc : (fun j : Fin 2 ↦ (![euclid2 2 1, euclid2 3 1] j) 1) = fun _ ↦ (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    rw [hc, openShape_const 2 (1 : ℝ) zero_lt_one t₁]
  have hcongr := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
  linarith

/-- Non-degenerate $M = 2$ disproof of convex-hull confinement for the unedited printed scene
formula `closedScenePrinted`: for the two disjoint horizontal open $\kappa$-shapes $s_0 =
\mathrm{openShape}(2, ((2, 0), (3, 0)), 1)$ and $s_1 = \mathrm{openShape}(2, ((2, 1), (3, 1)), 1)$
in $\mathbb{R}^2$, at $\eta = 1/10 > 0$, $t = 1/2$, and $q = 0$, the printed scene value escapes
the convex hull of $\{s_0(1/2), s_1(1/2)\}$. -/
theorem closedScenePrinted_two_notMem_convexHull :
    closedScenePrinted 2
        ![openShape 2 ![euclid2 2 0, euclid2 3 0] 1,
          openShape 2 ![euclid2 2 1, euclid2 3 1] 1]
        (1 / 10) (1 / 2) 0 ∉
      convexHull ℝ (Set.range fun j : Fin 2 ↦
        (![openShape 2 ![euclid2 2 0, euclid2 3 0] 1,
          openShape 2 ![euclid2 2 1, euclid2 3 1] 1] :
            Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)) j (1 / 2)) := by
  set s₀ : ℝ → EuclideanSpace ℝ (Fin 2) := openShape 2 ![euclid2 2 0, euclid2 3 0] 1
  set s₁ : ℝ → EuclideanSpace ℝ (Fin 2) := openShape 2 ![euclid2 2 1, euclid2 3 1] 1
  intro hmem
  have hw0 : openWeight 2 1 (1 / 2) 0 = 1 / 2 := by
    rw [openWeight_two_zero zero_lt_one, sub_self, zero_div, Real.tanh_zero, mul_zero]; norm_num
  have hw1 : openWeight 2 1 (1 / 2) 1 = 1 / 2 := by
    rw [openWeight_two_one zero_lt_one, sub_self, zero_div, Real.tanh_zero, mul_zero]; norm_num
  have hs₀ : s₀ (1 / 2) 0 = 5 / 2 := by
    change openShape 2 ![euclid2 2 0, euclid2 3 0] 1 (1 / 2) 0 = 5 / 2
    rw [openShape_euclid_apply, openShape_apply, Fin.sum_univ_two, hw0, hw1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      euclid2_apply_zero, smul_eq_mul]
    norm_num
  have hs₁ : s₁ (1 / 2) 0 = 5 / 2 := by
    change openShape 2 ![euclid2 2 1, euclid2 3 1] 1 (1 / 2) 0 = 5 / 2
    rw [openShape_euclid_apply, openShape_apply, Fin.sum_univ_two, hw0, hw1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      euclid2_apply_zero, smul_eq_mul]
    norm_num
  have hH_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | p 0 = 5 / 2} := by
    intro p hp q hq a b _ _ hab
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    rw [hp, hq]
    linarith
  have hsub :
      Set.range (fun j : Fin 2 ↦ (![s₀, s₁] : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)) j (1 / 2)) ⊆
        {p : EuclideanSpace ℝ (Fin 2) | p 0 = 5 / 2} := by
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hs₀
    · exact hs₁
  have hx_eq : closedScenePrinted 2 ![s₀, s₁] (1 / 10) (1 / 2) 0 0 = 5 / 2 :=
    convexHull_min hsub hH_conv hmem
  set num : ℝ := piKappa (1 / 10) (0 - (0 : ℕ)) (1 / 2) (2 : ℕ) +
    piKappa (1 / 10) (0 - (1 : ℕ)) (1 / 2) (2 : ℕ)
  set den : ℝ := piKappa (1 / 10) (1 / 2 - (0 : ℕ)) (1 / 2) (2 : ℕ) +
    piKappa (1 / 10) (1 / 2 - (1 : ℕ)) (1 / 2) (2 : ℕ)
  have hx_scene : closedScenePrinted 2 ![s₀, s₁] (1 / 10) (1 / 2) 0 0 =
      (5 / 2) * (num / den) := by
    rw [closedScenePrinted_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hs₀, hs₁]
    dsimp only [num, den]
    ring
  set y : ℝ := Real.sin (Real.pi / 4)
  have hy_val : y = √2 / 2 := by simp only [y, Real.sin_pi_div_four]
  have hsqrt_gt : (7 / 5 : ℝ) < √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hy_gt : (7 / 10 : ℝ) < y := by linarith
  have harg_q : Real.pi * (1 / 2) / ((2 : ℕ) : ℝ) = Real.pi / 4 := by push_cast; ring
  have hden_pos : 0 < den := by
    dsimp only [den]
    exact add_pos (piKappa_half_pos 2 (by norm_num) _) (piKappa_half_pos 2 (by norm_num) _)
  have hden_lt_one : den < 1 := by
    dsimp only [den]
    rw [piKappa_apply, piKappa_apply, harg_q]
    have ha0 : Real.pi * (1 / 2 - (0 : ℕ)) / ((2 : ℕ) : ℝ) = Real.pi / 4 := by push_cast; ring
    have ha1 : Real.pi * (1 / 2 - (1 : ℕ)) / ((2 : ℕ) : ℝ) = -(Real.pi / 4) := by push_cast; ring
    rw [ha0, ha1, Real.sin_neg, bKappa_neg_left, show Real.sin (Real.pi / 4) = y from rfl,
      bKappa_apply, sub_self, zero_div, Real.tanh_zero, sub_zero]
    have hsum_eq : Real.tanh ((y + y) / (1 / 10)) / 2 + Real.tanh ((y + y) / (1 / 10)) / 2 =
        Real.tanh ((y + y) / (1 / 10)) := by ring
    rw [hsum_eq]
    exact Real.tanh_lt_one _
  have hnum_gt_one : 1 < num := by
    dsimp only [num]
    rw [piKappa_apply, piKappa_apply, harg_q]
    have hq0 : Real.pi * (0 - (0 : ℕ)) / ((2 : ℕ) : ℝ) = 0 := by push_cast; ring
    have hq1 : Real.pi * (0 - (1 : ℕ)) / ((2 : ℕ) : ℝ) = -(Real.pi / 2) := by push_cast; ring
    rw [hq0, hq1, Real.sin_zero, Real.sin_neg, Real.sin_pi_div_two, bKappa_neg_left,
      show Real.sin (Real.pi / 4) = y from rfl, bKappa_zero_left, bKappa_apply]
    have hd1 : y / (1 / 10 : ℝ) = 10 * y := by ring
    have hd2 : (1 + y) / (1 / 10 : ℝ) = 10 * (1 + y) := by ring
    have hd3 : (1 - y) / (1 / 10 : ℝ) = 10 * (1 - y) := by ring
    rw [hd1, hd2, hd3]
    have hrew :
        Real.tanh (10 * y) + (Real.tanh (10 * (1 + y)) - Real.tanh (10 * (1 - y))) / 2 - 1 =
          1 / (Real.exp (20 * (1 - y)) + 1) - 1 / (Real.exp (20 * (1 + y)) + 1) -
            2 / (Real.exp (20 * y) + 1) := by
      rw [tanh_eq_one_sub_two_div (10 * y), tanh_eq_one_sub_two_div (10 * (1 + y)),
        tanh_eq_one_sub_two_div (10 * (1 - y)),
        show 2 * (10 * y) = 20 * y by ring,
        show 2 * (10 * (1 + y)) = 20 * (1 + y) by ring,
        show 2 * (10 * (1 - y)) = 20 * (1 - y) by ring]
      ring
    have hexp6_gt1 : 1 < Real.exp 6 := Real.one_lt_exp_iff.mpr (by norm_num)
    have hexp8_gt9 : 9 < Real.exp 8 := by
      linarith [Real.add_one_lt_exp (by norm_num : (8 : ℝ) ≠ 0)]
    have hexp14_gt : 4 * (Real.exp 6 + 1) < Real.exp 14 + 1 := by
      have h14 : Real.exp 14 = Real.exp 8 * Real.exp 6 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hb1 : 1 / (Real.exp 6 + 1) < 1 / (Real.exp (20 * (1 - y)) + 1) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      linarith [Real.exp_strictMono (by linarith : 20 * (1 - y) < 6)]
    have hb2 : 1 / (Real.exp (20 * (1 + y)) + 1) < 1 / (4 * (Real.exp 6 + 1)) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      have hlt : Real.exp 14 + 1 < Real.exp (20 * (1 + y)) + 1 := by
        linarith [Real.exp_strictMono (by linarith : (14 : ℝ) < 20 * (1 + y))]
      linarith
    have hb3 : 2 / (Real.exp (20 * y) + 1) < 2 / (4 * (Real.exp 6 + 1)) := by
      have hlt : 4 * (Real.exp 6 + 1) < Real.exp (20 * y) + 1 := by
        have h14y : Real.exp 14 + 1 < Real.exp (20 * y) + 1 := by
          linarith [Real.exp_strictMono (by linarith : (14 : ℝ) < 20 * y)]
        linarith
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) hlt
    have hcomb : 1 / (Real.exp 6 + 1) - 1 / (4 * (Real.exp 6 + 1)) -
        2 / (4 * (Real.exp 6 + 1)) = 1 / (4 * (Real.exp 6 + 1)) := by
      have hpos : Real.exp 6 + 1 ≠ 0 := by positivity
      field_simp [hpos]
      ring
    have hpos4 : 0 < 1 / (4 * (Real.exp 6 + 1)) := by positivity
    linarith
  have hquot_gt : 1 < num / den := (one_lt_div hden_pos).mpr (hden_lt_one.trans hnum_gt_one)
  rw [hx_scene] at hx_eq
  linarith

/-! ### 5. Non-Oscillatory Two-Landmark Strict Monotonicity -/

/-- For $\kappa > 0$, the second two-landmark open weight $t \mapsto
\mathrm{openWeight}(2, \kappa, t, 1)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_openWeight_two_one {κ : ℝ} (hκ : 0 < κ) :
    StrictMono (fun t ↦ openWeight 2 κ t 1) := by
  intro t₁ t₂ ht
  dsimp only
  rw [openWeight_two_one hκ, openWeight_two_one hκ]
  have hc : 0 < Real.tanh (1 / κ) := by
    simpa only [Real.tanh_zero] using Real.tanh_strictMono (one_div_pos.mpr hκ)
  have hlt : Real.tanh ((t₁ - 1 / 2) / κ) < Real.tanh ((t₂ - 1 / 2) / κ) :=
    Real.tanh_strictMono (div_lt_div_of_pos_right (by linarith) hκ)
  linarith [mul_lt_mul_of_pos_left hlt hc]

/-- For $\kappa > 0$, the first two-landmark open weight $t \mapsto
\mathrm{openWeight}(2, \kappa, t, 0)$ is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_openWeight_two_zero {κ : ℝ} (hκ : 0 < κ) :
    StrictAnti (fun t ↦ openWeight 2 κ t 0) := by
  intro t₁ t₂ ht
  dsimp only
  have hs₁ := sum_openWeight_eq_one 2 hκ t₁
  have hs₂ := sum_openWeight_eq_one 2 hκ t₂
  rw [Fin.sum_univ_two] at hs₁ hs₂
  linarith [strictMono_openWeight_two_one hκ ht]

/-- Non-oscillatory scalar two-landmark interpolation: when $r_0 < r_1$ and $\kappa > 0$, the
two-landmark open $\kappa$-shape `openShape 2 r κ` is strictly increasing on all of
$\mathbb{R}$. -/
theorem strictMono_openShape_two_of_lt {r : Fin 2 → ℝ} (hr : r 0 < r 1) {κ : ℝ} (hκ : 0 < κ) :
    StrictMono (openShape 2 r κ) := by
  intro t₁ t₂ ht
  have hexpr (t : ℝ) : openShape 2 r κ t = r 0 + openWeight 2 κ t 1 * (r 1 - r 0) := by
    have hs := sum_openWeight_eq_one 2 hκ t
    rw [Fin.sum_univ_two] at hs
    have hw0 : openWeight 2 κ t 0 = 1 - openWeight 2 κ t 1 := by linarith
    rw [openShape_apply, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul, hw0]
    ring
  rw [hexpr t₁, hexpr t₂]
  linarith [mul_lt_mul_of_pos_right (strictMono_openWeight_two_one hκ ht) (sub_pos.mpr hr)]

/-- Non-oscillatory scalar two-landmark interpolation: when $r_1 < r_0$ and $\kappa > 0$, the
two-landmark open $\kappa$-shape `openShape 2 r κ` is strictly decreasing on all of
$\mathbb{R}$. -/
theorem strictAnti_openShape_two_of_gt {r : Fin 2 → ℝ} (hr : r 1 < r 0) {κ : ℝ} (hκ : 0 < κ) :
    StrictAnti (openShape 2 r κ) := by
  intro t₁ t₂ ht
  have hexpr (t : ℝ) : openShape 2 r κ t = r 1 + openWeight 2 κ t 0 * (r 0 - r 1) := by
    have hs := sum_openWeight_eq_one 2 hκ t
    rw [Fin.sum_univ_two] at hs
    have hw1 : openWeight 2 κ t 1 = 1 - openWeight 2 κ t 0 := by linarith
    rw [openShape_apply, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul, hw1]
    ring
  rw [hexpr t₁, hexpr t₂]
  linarith [mul_lt_mul_of_pos_right (strictAnti_openWeight_two_zero hκ ht) (sub_pos.mpr hr)]

end Papers.arxiv_2106_13709
