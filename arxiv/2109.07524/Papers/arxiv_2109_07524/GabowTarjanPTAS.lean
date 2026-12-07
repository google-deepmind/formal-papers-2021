module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Anil Maheshwari,
   Michiel Smid, "Exact and Approximation Algorithms for Many-To-Many Point Matching in the
   Plane", arXiv:2109.07524, https://arxiv.org/abs/2109.07524. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07524.GabowTarjanScaling
public import Papers.arxiv_2109_07524.GridBicliqueBuild
public import Papers.arxiv_2109_07524.ExactHungarian
public import Papers.arxiv_2109_07524.ExactHungarianDS
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `(1 + ε)`-Approximation Algorithm (PTAS) for Planar Many-to-Many Matching (`arXiv:2109.07524`, §5)

Combines the dyadic-grid bi-clique instance `gridBicliqueInstance` (`AspectRatioAndBiclique`),
the `MATCH` (`MatchDS`) and Hungarian Search (`HungarianSearchDS`) data structures, and
Gabow–Tarjan bit-scaling (`GabowTarjanScaling`) to prove:

* **Lemma (`main.tex:715-717`)** (`lemma_gt_on_bounded_instance`, `gtBoundedWorkBound_isBigO`):
  on the bounded-aspect-ratio bi-clique instance `I₁`, Gabow–Tarjan bit-scaling computes an exact
  minimum-cost bipartite perfect matching in `O(q² · n^{3/2} · (log(q n))³)` tree visits
  (for fixed `q`, `O(n^{3/2} · (log n)³)`).
* **Theorem 3 (`thm:ptas-perfect`, `main.tex:603-606`)** (`ptasPerfectMatching`,
  `ptasManyToMany`, `thm_ptas_perfect`): for every `ε > 0` and nonempty planar point sets `S, T`,
  computes a `(1 + ε)`-approximate bipartite perfect matching for `I` and a `(1 + ε)`-approximate
  many-to-many matching for `(S, T)` in `O((1/ε)² · n^{3/2} · (log n)³)` total work
  (`c = 2`, explicitly verified both non-asymptotically and via `Asymptotics.IsBigO Filter.atTop`).
* **Non-degenerate planar witnesses** (`planar_nonvacuity_witness`): joint non-vacuity witness on
  a concrete non-collinear 5-point planar instance (`|S| = 2, |T| = 3`) exercising the exact,
  2-approximation, and PTAS algorithms together.
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow

section BoundedInstanceWork

/-- Grid precision parameter `q = max 1 ⌈2 / ε⌉` ensuring `2 / q ≤ ε`. -/
noncomputable def ptasQ (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (2 / ε))

theorem ptasQ_pos (ε : ℝ) : 1 ≤ ptasQ ε :=
  le_max_left 1 _

theorem two_div_ptasQ_le {ε : ℝ} (hε : 0 < ε) : 2 / (ptasQ ε : ℝ) ≤ ε := by
  have hq_ge : 2 / ε ≤ (ptasQ ε : ℝ) := by
    calc 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
      _ ≤ (ptasQ ε : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil (2 / ε))
  have hq_pos : (0 : ℝ) < (ptasQ ε : ℝ) := by
    have := ptasQ_pos ε; positivity
  rw [div_le_iff₀ hq_pos]
  rw [div_le_iff₀ hε] at hq_ge
  linarith

theorem ptasQ_le_of_le_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (ptasQ ε : ℝ) ≤ 3 / ε := by
  have hceil : (Nat.ceil (2 / ε) : ℝ) ≤ 2 / ε + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hmax : (ptasQ ε : ℝ) = max (1 : ℝ) (Nat.ceil (2 / ε) : ℝ) := by
    simp [ptasQ, Nat.cast_max]
  rw [hmax]
  refine max_le ?_ ?_
  · rw [le_div_iff₀ hε]; linarith
  · have hsum : 2 / ε + 1 / ε = 3 / ε := by field_simp [hε.ne']; ring
    linarith

/-- Explicit deterministic upper bound on Gabow–Tarjan bit-scaling tree visits on
`gridBicliqueInstance` as a function of precision `q` and total points `n = nS + nT`. -/
def gtBoundedWorkBound (q n : ℕ) : ℕ :=
  let coverCap := (24 * q + 1) ^ 2 * n * (Nat.log 2 (4 * q * n) + 2)
  let wCap := 52 * q * n + 2
  (Nat.log 2 ((n + 1) * wCap) + 2) *
    (4 * Nat.sqrt n + 5) *
    ((17 * coverCap + 31 * n + 3) * (2 * Nat.log 2 (coverCap + n + 3) + 2))

theorem gtBoundedWorkBound_mono (q : ℕ) : Monotone (gtBoundedWorkBound q) := by
  intro a b hab
  dsimp only [gtBoundedWorkBound]
  have hlog1 : Nat.log 2 (4 * q * a) ≤ Nat.log 2 (4 * q * b) :=
    Nat.log_mono_right (Nat.mul_le_mul_left _ hab)
  have hcov : (24 * q + 1) ^ 2 * a * (Nat.log 2 (4 * q * a) + 2) ≤
      (24 * q + 1) ^ 2 * b * (Nat.log 2 (4 * q * b) + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) (by omega)
  have hw : (a + 1) * (52 * q * a + 2) ≤ (b + 1) * (52 * q * b + 2) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hab) 2)
  have hlogW : Nat.log 2 ((a + 1) * (52 * q * a + 2)) ≤
      Nat.log 2 ((b + 1) * (52 * q * b + 2)) := Nat.log_mono_right hw
  have hsqrt : Nat.sqrt a ≤ Nat.sqrt b := Nat.sqrt_le_sqrt hab
  have hlogC : Nat.log 2 ((24 * q + 1) ^ 2 * a * (Nat.log 2 (4 * q * a) + 2) + a + 3) ≤
      Nat.log 2 ((24 * q + 1) ^ 2 * b * (Nat.log 2 (4 * q * b) + 2) + b + 3) :=
    Nat.log_mono_right (by omega)
  refine Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
    (Nat.mul_le_mul (by omega) (by omega))

private theorem natLog2_mul_le (a b : ℕ) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have hmul : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt h1 h2
      _ = 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by ring_nf
  have hlt := Nat.log_lt_of_lt_pow (Nat.mul_ne_zero ha hb) hmul
  omega

private theorem natLog2_pow_mul_le (k m : ℕ) (hm : 0 < m) :
    Nat.log 2 (2 ^ k * m) ≤ k + Nat.log 2 m := by
  have h1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have h2 : 2 ^ k * m < 2 ^ (k + Nat.log 2 m + 1) := by
    calc 2 ^ k * m < 2 ^ k * 2 ^ (Nat.log 2 m + 1) := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 2 ^ (k + (Nat.log 2 m + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ (k + Nat.log 2 m + 1) := by ring_nf
  have hne : 2 ^ k * m ≠ 0 := by positivity
  have hlt := Nat.log_lt_of_lt_pow hne h2
  omega

/-- Explicit deterministic upper bound on `AVLTree` visits during `gridBicliqueInstanceAVL`
construction as a function of precision `q` and total points `n = nS + nT`. -/
def gridBuildWorkBound (q n : ℕ) : ℕ :=
  ((24 * q + 1) ^ 2 + 6) * n * (2 * Nat.log 2 (n + 1) + 1) * (Nat.log 2 (4 * q * n) + 2)

theorem gridBuildWorkBound_mono (q : ℕ) : Monotone (gridBuildWorkBound q) := by
  intro a b hab
  dsimp only [gridBuildWorkBound]
  have hlog1 : Nat.log 2 (a + 1) ≤ Nat.log 2 (b + 1) := Nat.log_mono_right (by omega)
  have hlog2 : Nat.log 2 (4 * q * a) ≤ Nat.log 2 (4 * q * b) :=
    Nat.log_mono_right (Nat.mul_le_mul_left _ hab)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) (by omega)) (by omega)

private theorem gtBoundedWorkBound_uniform_tight {q n : ℕ} (hq : 1 ≤ q) (hn : 2 ≤ n) :
    gtBoundedWorkBound q n ≤
      14377500 * q ^ 2 * (n * Nat.sqrt n) * (Nat.log 2 (q * n) + 2) ^ 3 := by
  dsimp only [gtBoundedWorkBound]
  set m := q * n
  have hm_ge2 : 2 ≤ m := by
    calc 2 ≤ 1 * n := by omega
      _ ≤ q * n := Nat.mul_le_mul_right n hq
  set L := Nat.log 2 m + 2
  have hL_ge2 : 2 ≤ L := by omega
  have hq2_ge1 : 1 ≤ q ^ 2 := by nlinarith
  have hsqrt_ge1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  -- Factor 1: log₂(4 q n) + 2 ≤ 2 * L.
  have hlog4 : Nat.log 2 (4 * q * n) + 2 ≤ 2 * L := by
    have heq : 4 * q * n = 2 ^ 2 * m := by dsimp only [m]; ring
    rw [heq]
    have h1 := natLog2_pow_mul_le 2 m (by omega)
    omega
  -- Bound coverCap ≤ 1250 * q^2 * n * L.
  set coverCap := (24 * q + 1) ^ 2 * n * (Nat.log 2 (4 * q * n) + 2)
  have h25 : (24 * q + 1) ^ 2 ≤ 625 * q ^ 2 := by
    have : 24 * q + 1 ≤ 25 * q := by omega
    nlinarith
  have hcov_le : coverCap ≤ 1250 * q ^ 2 * n * L := by
    calc coverCap
        ≤ (625 * q ^ 2) * n * (2 * L) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right n h25) hlog4
      _ = 1250 * q ^ 2 * n * L := by ring
  -- Factor 3a: 17 * coverCap + 31 * n + 3 ≤ 21300 * q^2 * n * L.
  have h3a : 17 * coverCap + 31 * n + 3 ≤ 21300 * q ^ 2 * n * L := by
    have hqL : n ≤ q ^ 2 * n * L := by
      have h1L : 1 ≤ L := by omega
      have hq2L : 1 ≤ q ^ 2 * L := Nat.mul_le_mul hq2_ge1 h1L
      have hmul : n * 1 ≤ n * (q ^ 2 * L) := Nat.mul_le_mul_left n hq2L
      linarith
    nlinarith
  -- Factor 1 (scales): Nat.log 2 ((n + 1) * (52 * q * n + 2)) + 2 ≤ 5 * L.
  have h1_scales : Nat.log 2 ((n + 1) * (52 * q * n + 2)) + 2 ≤ 5 * L := by
    have hle_m2 : (n + 1) * (52 * q * n + 2) ≤ 2 ^ 7 * (m * m) := by
      have h1 : n + 1 ≤ 2 * n := by omega
      have h52 : 52 * q * n = 52 * m := by dsimp only [m]; ring
      have h2 : 52 * q * n + 2 ≤ 54 * m := by omega
      have h3 : 2 * n ≤ 2 * m := by
        have : n ≤ m := Nat.le_mul_of_pos_left n (by omega)
        omega
      calc (n + 1) * (52 * q * n + 2)
          ≤ (2 * n) * (54 * m) := Nat.mul_le_mul h1 h2
        _ ≤ (2 * m) * (54 * m) := Nat.mul_le_mul_right _ h3
        _ = 108 * (m * m) := by ring
        _ ≤ 2 ^ 7 * (m * m) := Nat.mul_le_mul_right _ (by norm_num)
    have hlogA : Nat.log 2 ((n + 1) * (52 * q * n + 2)) ≤ Nat.log 2 (2 ^ 7 * (m * m)) :=
      Nat.log_mono_right hle_m2
    have hlogB := natLog2_pow_mul_le 7 (m * m) (by positivity)
    have hlogC := natLog2_mul_le m m
    omega
  -- Factor 2 (phases): 4 * Nat.sqrt n + 5 ≤ 9 * Nat.sqrt n.
  have h2_phases : 4 * Nat.sqrt n + 5 ≤ 9 * Nat.sqrt n := by omega
  -- Factor 3b (inner log): 2 * Nat.log 2 (coverCap + n + 3) + 2 ≤ 15 * L.
  have h3b : 2 * Nat.log 2 (coverCap + n + 3) + 2 ≤ 15 * L := by
    have hlog_le_m : Nat.log 2 (4 * q * n) + 2 ≤ 5 * m := by
      have hle : Nat.log 2 (4 * q * n) ≤ 4 * q * n := Nat.log_le_self 2 _
      have h4m : 4 * q * n = 4 * m := by dsimp only [m]; ring
      omega
    have hcov_m3 : coverCap ≤ 3125 * (m * (m * m)) := by
      have hq2n : q ^ 2 * n ≤ m * m := by
        dsimp only [m]
        have : q ^ 2 * n = (q * n) * q := by ring
        rw [this]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right q (by omega))
      calc coverCap
          ≤ (625 * q ^ 2) * n * (5 * m) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right n h25) hlog_le_m
        _ = 3125 * ((q ^ 2 * n) * m) := by ring
        _ ≤ 3125 * ((m * m) * m) := Nat.mul_le_mul_left 3125 (Nat.mul_le_mul_right m hq2n)
        _ = 3125 * (m * (m * m)) := by ring
    have hsum_le : coverCap + n + 3 ≤ 2 ^ 12 * (m * (m * m)) := by
      have hn3 : n + 3 ≤ 3 * (m * (m * m)) := by
        have h1 : n ≤ m := Nat.le_mul_of_pos_left n (by omega)
        have h2 : m ≤ m * m := Nat.le_mul_of_pos_right m (by omega)
        have h3 : m * m ≤ m * (m * m) := Nat.le_mul_of_pos_left (m * m) (by omega)
        omega
      calc coverCap + n + 3 ≤ 3125 * (m * (m * m)) + 3 * (m * (m * m)) := by omega
        _ = 3128 * (m * (m * m)) := by ring
        _ ≤ 2 ^ 12 * (m * (m * m)) := Nat.mul_le_mul_right _ (by norm_num)
    have hlogA : Nat.log 2 (coverCap + n + 3) ≤ Nat.log 2 (2 ^ 12 * (m * (m * m))) :=
      Nat.log_mono_right hsum_le
    have hlogB := natLog2_pow_mul_le 12 (m * (m * m)) (by positivity)
    have hlogC := natLog2_mul_le m (m * m)
    have hlogD := natLog2_mul_le m m
    omega
  calc (Nat.log 2 ((n + 1) * (52 * q * n + 2)) + 2) * (4 * Nat.sqrt n + 5) *
        ((17 * coverCap + 31 * n + 3) * (2 * Nat.log 2 (coverCap + n + 3) + 2))
      ≤ (5 * L) * (9 * Nat.sqrt n) * ((21300 * q ^ 2 * n * L) * (15 * L)) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1_scales h2_phases) (Nat.mul_le_mul h3a h3b)
    _ = 14377500 * q ^ 2 * (n * Nat.sqrt n) * L ^ 3 := by ring

private theorem gridBuildWorkBound_uniform_nat {q n : ℕ} (hq : 1 ≤ q) (hn : 2 ≤ n) :
    gridBuildWorkBound q n ≤
      2524 * q ^ 2 * (n * Nat.sqrt n) * (Nat.log 2 (q * n) + 2) ^ 3 := by
  dsimp only [gridBuildWorkBound]
  set m := q * n
  have hm_ge2 : 2 ≤ m := by
    calc 2 ≤ 1 * n := by omega
      _ ≤ q * n := Nat.mul_le_mul_right n hq
  set L := Nat.log 2 m + 2
  have hL_ge2 : 2 ≤ L := by omega
  have hq2_ge1 : 1 ≤ q ^ 2 := by nlinarith
  have hsqrt_ge1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hn_le_nsqrt : n ≤ n * Nat.sqrt n := Nat.le_mul_of_pos_right n hsqrt_ge1
  have hcoeff : (24 * q + 1) ^ 2 + 6 ≤ 631 * q ^ 2 := by
    have : 24 * q + 1 ≤ 25 * q := by omega
    nlinarith
  have hlog_n1 : 2 * Nat.log 2 (n + 1) + 1 ≤ 2 * L := by
    have hn1_le : n + 1 ≤ 2 * m := by
      have : n ≤ m := Nat.le_mul_of_pos_left n (by omega)
      omega
    have h1 : Nat.log 2 (n + 1) ≤ Nat.log 2 (2 * m) := Nat.log_mono_right hn1_le
    have h2 := natLog2_pow_mul_le 1 m (by omega)
    rw [pow_one] at h2
    omega
  have hlog_4m : Nat.log 2 (4 * q * n) + 2 ≤ 2 * L := by
    have heq : 4 * q * n = 2 ^ 2 * m := by dsimp only [m]; ring
    rw [heq]
    have h1 := natLog2_pow_mul_le 2 m (by omega)
    omega
  have h1_le_L : 1 ≤ L := by omega
  calc ((24 * q + 1) ^ 2 + 6) * n * (2 * Nat.log 2 (n + 1) + 1) * (Nat.log 2 (4 * q * n) + 2)
      ≤ (631 * q ^ 2) * (n * Nat.sqrt n) * (2 * L) * (2 * L) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hcoeff hn_le_nsqrt) hlog_n1) hlog_4m
    _ = 2524 * q ^ 2 * (n * Nat.sqrt n) * (L * L * 1) := by ring
    _ ≤ 2524 * q ^ 2 * (n * Nat.sqrt n) * (L * L * L) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1_le_L)
    _ = 2524 * q ^ 2 * (n * Nat.sqrt n) * L ^ 3 := by ring

/-- Pure-`ℕ` uniform closed-form upper bound on `gtBoundedWorkBound q n` for all `q ≥ 1`, `n ≥ 2`:
`gtBoundedWorkBound q n ≤ 15000000 * q² * (n * ⌊√n⌋) * (⌊log₂(q n)⌋ + 2)³`. -/
theorem gtBoundedWorkBound_uniform_nat {q n : ℕ} (hq : 1 ≤ q) (hn : 2 ≤ n) :
    gtBoundedWorkBound q n ≤
      15000000 * q ^ 2 * (n * Nat.sqrt n) * (Nat.log 2 (q * n) + 2) ^ 3 := by
  have h := gtBoundedWorkBound_uniform_tight hq hn
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by norm_num))))

private theorem totalPTASWorkBound_uniform_nat {q n : ℕ} (hq : 1 ≤ q) (hn : 2 ≤ n) :
    gridBuildWorkBound q n + gtBoundedWorkBound q n ≤
      15000000 * q ^ 2 * (n * Nat.sqrt n) * (Nat.log 2 (q * n) + 2) ^ 3 := by
  have h1 := gridBuildWorkBound_uniform_nat hq hn
  have h2 := gtBoundedWorkBound_uniform_tight hq hn
  have hsum : gridBuildWorkBound q n + gtBoundedWorkBound q n ≤
      14380024 * q ^ 2 * (n * Nat.sqrt n) * (Nat.log 2 (q * n) + 2) ^ 3 := by
    linarith
  exact hsum.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by norm_num))))

private theorem natSqrt_le_rpow_half (n : ℕ) :
    (Nat.sqrt n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow]
  have h1 : ((Nat.sqrt n : ℝ)) ^ 2 ≤ (n : ℝ) := by
    have := Nat.sqrt_le n
    have hnat : Nat.sqrt n * Nat.sqrt n ≤ n := this
    have hcast : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    simpa [sq, Nat.cast_mul] using hcast
  calc (Nat.sqrt n : ℝ) = Real.sqrt ((Nat.sqrt n : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h1

private theorem mul_natSqrt_le_rpow_three_halves (n : ℕ) :
    ((n * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  · have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsplit : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
      rw [this, Real.rpow_add hnp, Real.rpow_one]
    rw [hsplit, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (natSqrt_le_rpow_half n) hnp.le

private theorem natLog2_le_two_mul_realLog {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog : Real.log ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

/-- **Asymptotic `O(n^{3/2} (log n)³)` bound** for `gtBoundedWorkBound q n` (in `Real.log`),
with explicit constant `9.6 × 10⁸ · q²` (`c = 2` in `1/ε`!). -/
theorem gtBoundedWorkBound_isBigO {q : ℕ} (hq : 1 ≤ q) :
    (fun n : ℕ => (gtBoundedWorkBound q n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (n : ℝ)) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (15000000 * 64 * (q : ℝ) ^ 2 * 8) ?_
  filter_upwards [Filter.eventually_ge_atTop (max 4 q)] with n hn
  have hn4 : 4 ≤ n := le_trans (le_max_left 4 q) hn
  have hqn : q ≤ n := le_trans (le_max_right 4 q) hn
  have hnat := gtBoundedWorkBound_uniform_nat hq (by omega : 2 ≤ n)
  have hlog_qn : Nat.log 2 (q * n) + 2 ≤ 4 * Nat.log 2 n := by
    have h1 : q * n ≤ n * n := Nat.mul_le_mul_right n hqn
    have h2 : Nat.log 2 (q * n) ≤ Nat.log 2 (n * n) := Nat.log_mono_right h1
    have h3 := natLog2_mul_le n n
    have h4 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hnat' : gtBoundedWorkBound q n ≤
      15000000 * q ^ 2 * (n * Nat.sqrt n) * (4 * Nat.log 2 n) ^ 3 :=
    hnat.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog_qn 3))
  have hreal : (gtBoundedWorkBound q n : ℝ) ≤
      15000000 * (q : ℝ) ^ 2 * ((n * Nat.sqrt n : ℕ) : ℝ) * (4 * (Nat.log 2 n : ℝ)) ^ 3 := by
    have hcast : (gtBoundedWorkBound q n : ℝ) ≤
        ((15000000 * q ^ 2 * (n * Nat.sqrt n) * (4 * Nat.log 2 n) ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hnat'
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  have hsqrt := mul_natSqrt_le_rpow_three_halves n
  have hlogR : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := natLog2_le_two_mul_realLog (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpow3 : (4 * (Nat.log 2 n : ℝ)) ^ 3 ≤ 64 * 8 * (Real.log (n : ℝ)) ^ 3 := by
    have h1 : 4 * (Nat.log 2 n : ℝ) ≤ 8 * Real.log (n : ℝ) := by linarith
    have h2 : (4 * (Nat.log 2 n : ℝ)) ^ 3 ≤ (8 * Real.log (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    calc (4 * (Nat.log 2 n : ℝ)) ^ 3 ≤ (8 * Real.log (n : ℝ)) ^ 3 := h2
      _ = 64 * 8 * (Real.log (n : ℝ)) ^ 3 := by ring
  rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hstep1 : 15000000 * (q : ℝ) ^ 2 * ((n * Nat.sqrt n : ℕ) : ℝ) *
      (4 * (Nat.log 2 n : ℝ)) ^ 3 ≤
      15000000 * (q : ℝ) ^ 2 * ((n : ℝ) ^ ((3 : ℝ) / 2)) *
        (64 * 8 * (Real.log (n : ℝ)) ^ 3) := by
    have ha : 15000000 * (q : ℝ) ^ 2 * ((n * Nat.sqrt n : ℕ) : ℝ) ≤
        15000000 * (q : ℝ) ^ 2 * ((n : ℝ) ^ ((3 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    exact mul_le_mul ha hpow3 (by positivity) (by positivity)
  calc (gtBoundedWorkBound q n : ℝ)
      ≤ 15000000 * (q : ℝ) ^ 2 * ((n : ℝ) ^ ((3 : ℝ) / 2)) *
          (64 * 8 * (Real.log (n : ℝ)) ^ 3) := hreal.trans hstep1
    _ = 15000000 * 64 * (q : ℝ) ^ 2 * 8 * ((n : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (n : ℝ)) ^ 3) := by
        ring

private lemma gtScaling_bounded_work_aux {nS nT : ℕ} (q : ℕ)
    (inst : BicliqueInstance nS nT)
    (hcov : inst.coverSize ≤
      (24 * q + 1) ^ 2 * (nS + nT) * (Nat.log 2 (4 * q * (nS + nT)) + 2))
    (hwmax : inst.wMax = 52 * q * (nS + nT) + 2) :
    let res := gtScaling inst
    IsMinCostPerfectMatching inst.graph inst.cost res.M ∧
      res.visits ≤ gtBoundedWorkBound q (nS + nT) := by
  intro res
  have hspec := gtScaling_spec inst
  refine ⟨hspec.1, ?_⟩
  have hlogC : Nat.log 2 (inst.coverSize + nS + nT + 3) ≤
      Nat.log 2 ((24 * q + 1) ^ 2 * (nS + nT) * (Nat.log 2 (4 * q * (nS + nT)) + 2) +
        (nS + nT) + 3) :=
    Nat.log_mono_right (by omega)
  have h2 := hspec.2
  rw [hwmax] at h2
  dsimp only [gtBoundedWorkBound]
  refine h2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))

/-- **Lemma (`main.tex:715-717`)**: using the `MATCH` and Hungarian Search data structures,
Gabow–Tarjan bit-scaling (`gtScaling`) computes an exact minimum-cost bipartite perfect matching
of the bounded-aspect-ratio bi-clique instance `I₁ = gridBicliqueInstance` in at most
`gtBoundedWorkBound q (nS + nT) = O(q² · n^{3/2} · (log(q n))³)` tree visits. -/
theorem lemma_gt_on_bounded_instance {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) :
    let inst := gridBicliqueInstance hnS hnT s t q hq hC
    let res := gtScaling inst
    IsMinCostPerfectMatching inst.graph inst.cost res.M ∧
      res.visits ≤ gtBoundedWorkBound q (nS + nT) :=
  gtScaling_bounded_work_aux q _
    (gridBicliqueInstance_coverSize_le hnS hnT s t q hq hC)
    (gridBicliqueInstance_wMax hnS hnT s t q hq hC)

theorem lemma_gt_on_bounded_instanceAVLOf {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ) :
    let inst := gridBicliqueInstanceAVLOf hnS hnT s t q hq C hC e2w e3w
    let res := gtScaling inst
    IsMinCostPerfectMatching inst.graph inst.cost res.M ∧
      res.visits ≤ gtBoundedWorkBound q (nS + nT) :=
  gtScaling_bounded_work_aux q _
    (gridBicliqueInstanceAVLOf_coverSize_le hnS hnT s t q hq C hC e2w e3w)
    (gridBicliqueInstanceAVLOf_wMax hnS hnT s t q hq C hC e2w e3w)

theorem lemma_gt_on_bounded_instanceAVL {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) :
    let inst := gridBicliqueInstanceAVL hnS hnT s t q hq hC
    let res := gtScaling inst
    IsMinCostPerfectMatching inst.graph inst.cost res.M ∧
      res.visits ≤ gtBoundedWorkBound q (nS + nT) :=
  gtScaling_bounded_work_aux q _
    (gridBicliqueInstanceAVL_coverSize_le hnS hnT s t q hq hC)
    (gridBicliqueInstanceAVL_wMax hnS hnT s t q hq hC)

end BoundedInstanceWork

section PTASAlgorithm

variable {nS nT : ℕ}

/-- Executed Theorem 2 preprocessing for the PTAS (`nnS`, `nnT`): computes the 2-approximate
many-to-many matching `M₂`, nearest-neighbor distances `e2w, e3w`, and executed operation
counter `nnCost`. -/
structure PTASPrepResult (nS nT : ℕ) where
  /-- 2-approximate many-to-many matching `M₂` returned by the Theorem 2 preprocessing step. -/
  approxM : Finset (Fin nS × Fin nT)
  /-- Nearest-neighbor distances `d(s_u, T)` computed via `nnT.query` (`E₂` edge weights). -/
  e2w : Fin nS → ℝ
  /-- Nearest-neighbor distances `d(S, t_v)` computed via `nnS.query` (`E₃` edge weights). -/
  e3w : Fin nT → ℝ
  /-- Total executed build + query operations on `nnS` and `nnT`. -/
  nnCost : ℕ

/-- Run `nnT.build`, `nnS.build`, and one nearest-neighbor query per point in `S ∪ T` to
produce `(M₂, e2w, e3w, nnCost)`. -/
noncomputable def ptasPrepWithNN {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) : PTASPrepResult nS nT :=
  let bT := nnT.build
  let bS := nnS.build
  let qT := fun u : Fin nS => nnT.query bT.1 (s u)
  let qS := fun v : Fin nT => nnS.query bS.1 (t v)
  let M₂ := (Finset.univ.image fun u : Fin nS => (u, (qT u).1)) ∪
    (Finset.univ.image fun v : Fin nT => ((qS v).1, v))
  let cost := bT.2 + (∑ u : Fin nS, (qT u).2) + bS.2 + (∑ v : Fin nT, (qS v).2) + (nS + nT)
  { approxM := M₂
    e2w := fun u => dist (s u) (t (qT u).1)
    e3w := fun v => dist (s (qS v).1) (t v)
    nnCost := cost }

private theorem m2mIdxCost_union_le_ptas {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (A B : Finset (Fin nS × Fin nT)) :
    m2mIdxCost s t (A ∪ B) ≤ m2mIdxCost s t A + m2mIdxCost s t B := by
  have hdisj : A ∪ B = A ∪ (B \ A) := by simp
  rw [m2mIdxCost_eq_sum, hdisj, Finset.sum_union Finset.disjoint_sdiff]
  have hsub : ∑ e ∈ B \ A, dist (s e.1) (t e.2) ≤ ∑ e ∈ B, dist (s e.1) (t e.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => dist_nonneg)
  linarith [m2mIdxCost_eq_sum s t A, m2mIdxCost_eq_sum s t B]

private theorem ptasPrepWithNN_isManyToMany {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) :
    IsManyToManyIdx (ptasPrepWithNN nnS nnT).approxM := by
  refine isManyToManyIdx_iff.mpr
    ⟨fun u => ⟨(nnT.query nnT.build.1 (s u)).1, ?_⟩,
     fun v => ⟨(nnS.query nnS.build.1 (t v)).1, ?_⟩⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)

private theorem ptasPrepWithNN_e2w {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (u : Fin nS) :
    (ptasPrepWithNN nnS nnT).e2w u = nnIdxDist hnT t (s u) :=
  nnT.dist_query_eq_nnIdxDist (s u)

private theorem ptasPrepWithNN_e3w {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (v : Fin nT) :
    (ptasPrepWithNN nnS nnT).e3w v = nnIdxDist hnS s (t v) := by
  dsimp only [ptasPrepWithNN]
  rw [dist_comm]
  exact nnS.dist_query_eq_nnIdxDist (t v)

private theorem ptasPrepWithNN_opt_bounds {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) :
    m2mIdxOptCost hnS hnT s t ≤ m2mIdxCost s t (ptasPrepWithNN nnS nnT).approxM ∧
      m2mIdxCost s t (ptasPrepWithNN nnS nnT).approxM ≤ 2 * m2mIdxOptCost hnS hnT s t := by
  refine ⟨m2mIdxOptCost_le hnS hnT s t (ptasPrepWithNN_isManyToMany nnS nnT), ?_⟩
  obtain ⟨Mstar, hMstar, hcost⟩ := exists_m2mIdx_eq_optCost hnS hnT s t
  rw [← hcost]
  obtain ⟨hMstarL, hMstarR⟩ := isManyToManyIdx_iff.mp hMstar
  let qT := fun u : Fin nS => nnT.query nnT.build.1 (s u)
  let qS := fun v : Fin nT => nnS.query nnS.build.1 (t v)
  have h1 : m2mIdxCost s t (ptasPrepWithNN nnS nnT).approxM ≤
      (∑ u : Fin nS, nnIdxDist hnT t (s u)) + ∑ v : Fin nT, nnIdxDist hnS s (t v) := by
    have hu := m2mIdxCost_union_le_ptas (s := s) (t := t)
      (Finset.univ.image fun u : Fin nS => (u, (qT u).1))
      (Finset.univ.image fun v : Fin nT => ((qS v).1, v))
    have hL : m2mIdxCost s t (Finset.univ.image fun u : Fin nS => (u, (qT u).1)) =
        ∑ u : Fin nS, nnIdxDist hnT t (s u) := by
      rw [m2mIdxCost_eq_sum, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      exact Finset.sum_congr rfl fun u _ => nnT.dist_query_eq_nnIdxDist (s u)
    have hR : m2mIdxCost s t (Finset.univ.image fun v : Fin nT => ((qS v).1, v)) =
        ∑ v : Fin nT, nnIdxDist hnS s (t v) := by
      rw [m2mIdxCost_eq_sum, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [dist_comm]
      exact nnS.dist_query_eq_nnIdxDist (t v)
    change m2mIdxCost s t (_ ∪ _) ≤ _
    linarith
  let fL : Fin nS → Fin nT := fun u => (hMstarL u).choose
  have hfL : ∀ u, (u, fL u) ∈ Mstar := fun u => (hMstarL u).choose_spec
  let fR : Fin nT → Fin nS := fun v => (hMstarR v).choose
  have hfR : ∀ v, (fR v, v) ∈ Mstar := fun v => (hMstarR v).choose_spec
  have hS_le : ∑ u : Fin nS, nnIdxDist hnT t (s u) ≤ m2mIdxCost s t Mstar := by
    calc ∑ u : Fin nS, nnIdxDist hnT t (s u)
        ≤ ∑ u : Fin nS, dist (s u) (t (fL u)) :=
          Finset.sum_le_sum fun u _ => nnIdxDist_le_dist hnT t (s u) (fL u)
      _ = ∑ e ∈ Finset.univ.image (fun u : Fin nS => (u, fL u)), dist (s e.1) (t e.2) := by
          rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      _ ≤ m2mIdxCost s t Mstar := by
          rw [m2mIdxCost_eq_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => dist_nonneg)
          intro e he
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
          exact hfL u
  have hT_le : ∑ v : Fin nT, nnIdxDist hnS s (t v) ≤ m2mIdxCost s t Mstar := by
    calc ∑ v : Fin nT, nnIdxDist hnS s (t v)
        ≤ ∑ v : Fin nT, dist (s (fR v)) (t v) :=
          Finset.sum_le_sum fun v _ => by
            simpa only [dist_comm] using nnIdxDist_le_dist hnS s (t v) (fR v)
      _ = ∑ e ∈ Finset.univ.image (fun v : Fin nT => (fR v, v)), dist (s e.1) (t e.2) := by
          rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
      _ ≤ m2mIdxCost s t Mstar := by
          rw [m2mIdxCost_eq_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => dist_nonneg)
          intro e he
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
          exact hfR v
  linarith

private theorem ptasPrepWithNN_nnCost_le {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t)
    {prepCost queryCost : ℕ → ℕ}
    (hS : nnS.HasCostBounds prepCost queryCost)
    (hT : nnT.HasCostBounds prepCost queryCost) :
    (ptasPrepWithNN nnS nnT).nnCost ≤ nnChargeTotal prepCost queryCost nS nT := by
  have hsumT : ∑ u : Fin nS, (nnT.query nnT.build.1 (s u)).2 ≤ nS * queryCost nT := by
    calc ∑ u : Fin nS, (nnT.query nnT.build.1 (s u)).2
        ≤ ∑ _u : Fin nS, queryCost nT := Finset.sum_le_sum fun u _ => hT.query_le (s u)
      _ = nS * queryCost nT := by simp
  have hsumS : ∑ v : Fin nT, (nnS.query nnS.build.1 (t v)).2 ≤ nT * queryCost nS := by
    calc ∑ v : Fin nT, (nnS.query nnS.build.1 (t v)).2
        ≤ ∑ _v : Fin nT, queryCost nS := Finset.sum_le_sum fun v _ => hS.query_le (t v)
      _ = nT * queryCost nS := by simp
  dsimp only [ptasPrepWithNN]
  rw [nnChargeTotal_eq]
  linarith [hS.build_le, hT.build_le, hsumT, hsumS]

/-- Single-pass `PlanarNN`-wired PTAS execution (`thm:ptas-perfect`, `main.tex:604-606`):
returns `(M, nnCost, gridBuildVisits, gtScalingVisits)`. -/
noncomputable def ptasRunWithNN {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (ε : ℝ) :
    Finset (LeftV nS nT × RightV nS nT) × ℕ × ℕ × ℕ :=
  let prep := ptasPrepWithNN nnS nnT
  let C := m2mIdxCost s t prep.approxM
  if hC : 0 < C then
    let q := ptasQ ε
    let inst := gridBicliqueInstanceAVLOf hnS hnT s t q (ptasQ_pos ε) C hC prep.e2w prep.e3w
    let buildVis := gridBuildVisitsOf nS nT s t q C
    let res := gtScaling inst
    (res.M, prep.nnCost, buildVis, res.visits)
  else
    (copyPerfectMatching nS nT, prep.nnCost, 0, 0)

/-- Executed `PlanarNN`-wired PTAS bipartite perfect matching on `I`. -/
noncomputable def ptasPerfectMatchingWithNN {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (ε : ℝ) :
    Finset (LeftV nS nT × RightV nS nT) :=
  (ptasRunWithNN nnS nnT ε).1

/-- Executed `PlanarNN` preprocessing + query operation count inside `ptasRunWithNN`. -/
noncomputable def ptasNNVisitsWithNN {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (ε : ℝ) : ℕ :=
  (ptasRunWithNN nnS nnT ε).2.1

/-- Executed `AVLTree` dyadic-grid bi-clique construction visits inside `ptasRunWithNN`. -/
noncomputable def ptasBuildVisitsWithNN {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (ε : ℝ) : ℕ :=
  (ptasRunWithNN nnS nnT ε).2.2.1

/-- Executed Gabow–Tarjan scaling tree visits inside `ptasRunWithNN`. -/
noncomputable def ptasScalingVisitsWithNN {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (ε : ℝ) : ℕ :=
  (ptasRunWithNN nnS nnT ε).2.2.2

/-- Total executed work charge of `ptasRunWithNN`: `nnCost + gridBuildVisits + gtScalingVisits`. -/
noncomputable def ptasChargeTotalWithNN {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (ε : ℝ) : ℕ :=
  ptasNNVisitsWithNN nnS nnT ε + ptasBuildVisitsWithNN nnS nnT ε +
    ptasScalingVisitsWithNN nnS nnT ε

/-- Indexed `(1 + ε)`-approximate many-to-many matching extracted from
`ptasPerfectMatchingWithNN`. -/
noncomputable def ptasManyToManyIdxWithNN {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (ε : ℝ) : Finset (Fin nS × Fin nT) :=
  perfectToManyToManyIdx hnS hnT s t (ptasPerfectMatchingWithNN nnS nnT ε)

/-- `Finset Point2D` `(1 + ε)`-approximate many-to-many matching driven by `PlanarNN`. -/
noncomputable def ptasManyToManyWithNN (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
    (nnS : PlanarNN hS.card_pos (finsetPoints S))
    (nnT : PlanarNN hT.card_pos (finsetPoints T)) (ε : ℝ) : Finset (Point2D × Point2D) :=
  idxToFinsetMatching S T (ptasManyToManyIdxWithNN nnS nnT ε)

/-- **PTAS for bipartite perfect matching on the reduction instance `I`** (`thm:ptas-perfect`,
`main.tex:604-606`): if the 2-approximation cost is `0`, `copyPerfectMatching` already has exact
cost `0`; otherwise runs Gabow–Tarjan bit-scaling on the `AVLTree`-constructed
`gridBicliqueInstanceAVL` with `q = ptasQ ε`. -/
noncomputable def ptasPerfectMatching (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (ε : ℝ) :
    Finset (LeftV nS nT × RightV nS nT) :=
  if hC : 0 < twoApproxCost hnS hnT s t then
    (gtScaling (gridBicliqueInstanceAVL hnS hnT s t (ptasQ ε) (ptasQ_pos ε) hC)).M
  else
    copyPerfectMatching nS nT

/-- Exact `AVLTree` visit count of `gridBicliqueInstanceAVL` construction (zero in cost-0 case). -/
noncomputable def ptasBuildVisits (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (ε : ℝ) : ℕ :=
  if _hC : 0 < twoApproxCost hnS hnT s t then
    gridBuildVisits hnS hnT s t (ptasQ ε)
  else
    0

/-- Exact tree-visit count of `ptasPerfectMatching` scaling (zero in the cost-0 branch). -/
noncomputable def ptasScalingVisits (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (ε : ℝ) : ℕ :=
  if hC : 0 < twoApproxCost hnS hnT s t then
    (gtScaling (gridBicliqueInstanceAVL hnS hnT s t (ptasQ ε) (ptasQ_pos ε) hC)).visits
  else
    0

/-- Indexed `(1 + ε)`-approximate many-to-many matching extracted from `ptasPerfectMatching`. -/
noncomputable def ptasManyToManyIdx (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (ε : ℝ) : Finset (Fin nS × Fin nT) :=
  perfectToManyToManyIdx hnS hnT s t (ptasPerfectMatching hnS hnT s t ε)

/-- `Finset Point2D` `(1 + ε)`-approximate many-to-many matching (`thm:ptas-perfect`). -/
noncomputable def ptasManyToMany (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
    (ε : ℝ) : Finset (Point2D × Point2D) :=
  idxToFinsetMatching S T
    (ptasManyToManyIdx hS.card_pos hT.card_pos (finsetPoints S) (finsetPoints T) ε)

/-- Total work charge of the PTAS: initial 2-approximation nearest-neighbor cost (`nnChargeTotal`),
algorithmic `AVLTree` dyadic-grid bi-clique construction (`ptasBuildVisits`), and Gabow–Tarjan
bit-scaling tree visits (`ptasScalingVisits`). -/
noncomputable def ptasChargeTotal (prepCost queryCost : ℕ → ℕ)
    (hnS : 0 < nS) (hnT : 0 < nT) (s : Fin nS → Point2D) (t : Fin nT → Point2D) (ε : ℝ) : ℕ :=
  nnChargeTotal prepCost queryCost nS nT +
    ptasBuildVisits hnS hnT s t ε + ptasScalingVisits hnS hnT s t ε

private theorem copyPerfectMatching_cost_eq_zero_of_m2m_le_zero
    (hnS : 0 < nS) (hnT : 0 < nT) (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    {M : Finset (Fin nS × Fin nT)} (hM : IsManyToManyIdx M) (hC0 : m2mIdxCost s t M ≤ 0) :
    matchingCost (reductionCost hnS hnT s t) (copyPerfectMatching nS nT) = 0 := by
  obtain ⟨hML, hMR⟩ := isManyToManyIdx_iff.mp hM
  have hnnS : ∀ u : Fin nS, nnIdxDist hnT t (s u) = 0 := by
    intro u
    have hnn := nnIdxDist_nonneg hnT t (s u)
    obtain ⟨v, huv⟩ := hML u
    have hsingle : dist (s u) (t v) ≤ m2mIdxCost s t M := by
      rw [m2mIdxCost_eq_sum]
      simpa using Finset.single_le_sum
        (f := fun e : Fin nS × Fin nT => dist (s e.1) (t e.2)) (fun _ _ => dist_nonneg) huv
    have hle := (nnIdxDist_le_dist hnT t (s u) v).trans hsingle
    linarith
  have hnnT : ∀ v : Fin nT, nnIdxDist hnS s (t v) = 0 := by
    intro v
    have hnn := nnIdxDist_nonneg hnS s (t v)
    obtain ⟨u, huv⟩ := hMR v
    have hsingle : dist (s u) (t v) ≤ m2mIdxCost s t M := by
      rw [m2mIdxCost_eq_sum]
      simpa using Finset.single_le_sum
        (f := fun e : Fin nS × Fin nT => dist (s e.1) (t e.2)) (fun _ _ => dist_nonneg) huv
    rw [dist_comm] at hsingle
    have hle := (nnIdxDist_le_dist hnS s (t v) u).trans hsingle
    linarith
  rw [matchingCost_copyPerfectMatching]
  simp [hnnS, hnnT]

theorem ptasPerfectMatchingWithNN_approx {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) {ε : ℝ} (hε : 0 < ε) :
    IsPerfectMatching (reductionGraph nS nT) (ptasPerfectMatchingWithNN nnS nnT ε) ∧
      matchingCost (reductionCost hnS hnT s t) (ptasPerfectMatchingWithNN nnS nnT ε) ≤
        (1 + ε) * reductionOptCost hnS hnT s t := by
  unfold ptasPerfectMatchingWithNN ptasRunWithNN
  set prep := ptasPrepWithNN nnS nnT
  set C := m2mIdxCost s t prep.approxM
  have hbounds := ptasPrepWithNN_opt_bounds nnS nnT
  rw [m2mIdxOptCost_eq_reductionOptCost] at hbounds
  by_cases hC : 0 < m2mIdxCost s t prep.approxM
  · simp only [hC, ↓reduceDIte]
    have hC' : 0 < C := hC
    have hmin := (lemma_gt_on_bounded_instanceAVLOf hnS hnT s t (ptasQ ε) (ptasQ_pos ε)
      C hC' prep.e2w prep.e3w).1
    have happrox := (gridBicliqueInstanceAVLOf_approx_opt hnS hnT s t (ptasQ ε) (ptasQ_pos ε)
      C hC' prep.e2w prep.e3w hbounds.1 hbounds.2 (ptasPrepWithNN_e2w nnS nnT)
      (ptasPrepWithNN_e3w nnS nnT)).2 _ hmin
    refine ⟨happrox.1, ?_⟩
    have hq_le := two_div_ptasQ_le hε
    have hopt_nn : 0 ≤ reductionOptCost hnS hnT s t := by
      obtain ⟨Mstar, _, hcost⟩ := exists_perfectMatching_eq_reductionOptCost hnS hnT s t
      rw [← hcost, matchingCost]
      exact Finset.sum_nonneg fun e _ => reductionCost_nonneg hnS hnT s t e
    have hmul : (1 + 2 / (ptasQ ε : ℝ)) * reductionOptCost hnS hnT s t ≤
        (1 + ε) * reductionOptCost hnS hnT s t :=
      mul_le_mul_of_nonneg_right (by linarith) hopt_nn
    exact happrox.2.trans hmul
  · simp only [hC, ↓reduceDIte]
    refine ⟨isPerfectMatching_copyPerfectMatching nS nT, ?_⟩
    rw [copyPerfectMatching_cost_eq_zero_of_m2m_le_zero hnS hnT s t
      (ptasPrepWithNN_isManyToMany nnS nnT) (not_lt.mp hC)]
    have hopt_nn : 0 ≤ reductionOptCost hnS hnT s t := by
      obtain ⟨Mstar, _, hcost⟩ := exists_perfectMatching_eq_reductionOptCost hnS hnT s t
      rw [← hcost, matchingCost]
      exact Finset.sum_nonneg fun e _ => reductionCost_nonneg hnS hnT s t e
    nlinarith

theorem ptasManyToManyIdxWithNN_approx {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) {ε : ℝ} (hε : 0 < ε) :
    IsManyToManyIdx (ptasManyToManyIdxWithNN nnS nnT ε) ∧
      m2mIdxCost s t (ptasManyToManyIdxWithNN nnS nnT ε) ≤
        (1 + ε) * m2mIdxOptCost hnS hnT s t := by
  have ⟨hperf, hcost⟩ := ptasPerfectMatchingWithNN_approx nnS nnT hε
  refine ⟨isManyToManyIdx_perfectToManyToManyIdx hnS hnT s t hperf, ?_⟩
  rw [m2mIdxOptCost_eq_reductionOptCost hnS hnT s t]
  exact (perfectToManyToManyIdx_cost_le hnS hnT s t _).trans hcost

theorem ptasManyToManyWithNN_approx (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
    (nnS : PlanarNN hS.card_pos (finsetPoints S))
    (nnT : PlanarNN hT.card_pos (finsetPoints T)) {ε : ℝ} (hε : 0 < ε) :
    IsManyToManyMatching S T (ptasManyToManyWithNN S T hS hT nnS nnT ε) ∧
      m2mCost (ptasManyToManyWithNN S T hS hT nnS nnT ε) ≤
        (1 + ε) * m2mOptCost S T hS hT := by
  have ⟨hval, hcost⟩ := ptasManyToManyIdxWithNN_approx nnS nnT hε
  refine ⟨isManyToManyMatching_idxToFinsetMatching hval, ?_⟩
  rw [ptasManyToManyWithNN, m2mCost_idxToFinsetMatching, m2mOptCost_eq_m2mIdxOptCost]
  exact hcost

theorem ptasNNVisitsWithNN_le {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (ε : ℝ)
    {prepCost queryCost : ℕ → ℕ}
    (hS : nnS.HasCostBounds prepCost queryCost)
    (hT : nnT.HasCostBounds prepCost queryCost) :
    ptasNNVisitsWithNN nnS nnT ε ≤ nnChargeTotal prepCost queryCost nS nT := by
  unfold ptasNNVisitsWithNN ptasRunWithNN
  dsimp only
  by_cases hC : 0 < m2mIdxCost s t (ptasPrepWithNN nnS nnT).approxM
  · simp only [hC, ↓reduceDIte]
    exact ptasPrepWithNN_nnCost_le nnS nnT hS hT
  · simp only [hC, ↓reduceDIte]
    exact ptasPrepWithNN_nnCost_le nnS nnT hS hT

theorem ptasBuildVisitsWithNN_le {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (ε : ℝ) :
    ptasBuildVisitsWithNN nnS nnT ε ≤ gridBuildWorkBound (ptasQ ε) (nS + nT) := by
  unfold ptasBuildVisitsWithNN ptasRunWithNN
  dsimp only
  by_cases hC : 0 < m2mIdxCost s t (ptasPrepWithNN nnS nnT).approxM
  · simp only [hC, ↓reduceDIte]
    exact gridBuildVisitsOf_le hnS hnT s t (ptasQ ε) _
  · simp only [hC, ↓reduceDIte]
    exact Nat.zero_le _

theorem ptasScalingVisitsWithNN_le {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (ε : ℝ) :
    ptasScalingVisitsWithNN nnS nnT ε ≤ gtBoundedWorkBound (ptasQ ε) (nS + nT) := by
  unfold ptasScalingVisitsWithNN ptasRunWithNN
  dsimp only
  by_cases hC : 0 < m2mIdxCost s t (ptasPrepWithNN nnS nnT).approxM
  · simp only [hC, ↓reduceDIte]
    exact (lemma_gt_on_bounded_instanceAVLOf hnS hnT s t (ptasQ ε) (ptasQ_pos ε)
      _ hC _ _).2
  · simp only [hC, ↓reduceDIte]
    exact Nat.zero_le _

/-- **Approximation guarantee on `I`** (`thm:ptas-perfect`): for all nonempty `(s, t)` and all
`ε > 0`, `ptasPerfectMatching` produces a perfect matching of `reductionGraph nS nT` whose cost
is at most `(1 + ε) · reductionOptCost`. -/
theorem ptasPerfectMatching_approx (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) {ε : ℝ} (hε : 0 < ε) :
    IsPerfectMatching (reductionGraph nS nT) (ptasPerfectMatching hnS hnT s t ε) ∧
      matchingCost (reductionCost hnS hnT s t) (ptasPerfectMatching hnS hnT s t ε) ≤
        (1 + ε) * reductionOptCost hnS hnT s t := by
  unfold ptasPerfectMatching
  split_ifs with hC
  · have hmin := (lemma_gt_on_bounded_instanceAVL hnS hnT s t (ptasQ ε) (ptasQ_pos ε) hC).1
    have happrox :=
      (gridBicliqueInstanceAVL_approx_opt hnS hnT s t (ptasQ ε) (ptasQ_pos ε) hC).2 _ hmin
    refine ⟨happrox.1, ?_⟩
    have hq_le := two_div_ptasQ_le hε
    have hopt_nn : 0 ≤ reductionOptCost hnS hnT s t := by
      obtain ⟨Mstar, _, hcost⟩ := exists_perfectMatching_eq_reductionOptCost hnS hnT s t
      rw [← hcost, matchingCost]
      exact Finset.sum_nonneg fun e _ => reductionCost_nonneg hnS hnT s t e
    have hmul : (1 + 2 / (ptasQ ε : ℝ)) * reductionOptCost hnS hnT s t ≤
        (1 + ε) * reductionOptCost hnS hnT s t :=
      mul_le_mul_of_nonneg_right (by linarith) hopt_nn
    exact happrox.2.trans hmul
  · refine ⟨isPerfectMatching_copyPerfectMatching nS nT, ?_⟩
    have hC0 : m2mIdxCost s t (twoApproxMatchingIdx hnS hnT s t) ≤ 0 := by
      have hdef := twoApproxCost_eq hnS hnT s t
      linarith
    rw [copyPerfectMatching_cost_eq_zero_of_m2m_le_zero hnS hnT s t
      (isManyToManyIdx_twoApproxMatchingIdx hnS hnT s t) hC0]
    have hopt_nn : 0 ≤ reductionOptCost hnS hnT s t := by
      obtain ⟨Mstar, _, hcost⟩ := exists_perfectMatching_eq_reductionOptCost hnS hnT s t
      rw [← hcost, matchingCost]
      exact Finset.sum_nonneg fun e _ => reductionCost_nonneg hnS hnT s t e
    nlinarith

/-- **Approximation guarantee for indexed many-to-many matching** (`thm:ptas-perfect`). -/
theorem ptasManyToManyIdx_approx (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) {ε : ℝ} (hε : 0 < ε) :
    IsManyToManyIdx (ptasManyToManyIdx hnS hnT s t ε) ∧
      m2mIdxCost s t (ptasManyToManyIdx hnS hnT s t ε) ≤
        (1 + ε) * m2mIdxOptCost hnS hnT s t := by
  have ⟨hperf, hcost⟩ := ptasPerfectMatching_approx hnS hnT s t hε
  refine ⟨isManyToManyIdx_perfectToManyToManyIdx hnS hnT s t hperf, ?_⟩
  rw [m2mIdxOptCost_eq_reductionOptCost hnS hnT s t]
  exact (perfectToManyToManyIdx_cost_le hnS hnT s t _).trans hcost

/-- **Approximation guarantee for planar `Finset Point2D` many-to-many matching**
(`thm:ptas-perfect`). -/
theorem ptasManyToMany_approx (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    IsManyToManyMatching S T (ptasManyToMany S T hS hT ε) ∧
      m2mCost (ptasManyToMany S T hS hT ε) ≤ (1 + ε) * m2mOptCost S T hS hT := by
  have ⟨hval, hcost⟩ :=
    ptasManyToManyIdx_approx hS.card_pos hT.card_pos (finsetPoints S) (finsetPoints T) hε
  refine ⟨isManyToManyMatching_idxToFinsetMatching hval, ?_⟩
  rw [ptasManyToMany, m2mCost_idxToFinsetMatching, m2mOptCost_eq_m2mIdxOptCost]
  exact hcost

/-- Tree-visit bound for `ptasBuildVisits` valid for all nonempty instances and all `ε`. -/
theorem ptasBuildVisits_le (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (ε : ℝ) :
    ptasBuildVisits hnS hnT s t ε ≤ gridBuildWorkBound (ptasQ ε) (nS + nT) := by
  unfold ptasBuildVisits
  split_ifs with hC
  · exact gridBuildVisits_le hnS hnT s t (ptasQ ε)
  · exact Nat.zero_le _

/-- Tree-visit bound for `ptasScalingVisits` valid for all nonempty instances and all `ε`. -/
theorem ptasScalingVisits_le (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (ε : ℝ) :
    ptasScalingVisits hnS hnT s t ε ≤ gtBoundedWorkBound (ptasQ ε) (nS + nT) := by
  unfold ptasScalingVisits
  split_ifs with hC
  · exact (lemma_gt_on_bounded_instanceAVL hnS hnT s t (ptasQ ε) (ptasQ_pos ε) hC).2
  · exact Nat.zero_le _

/-- **Theorem 3 (`thm:ptas-perfect`, `main.tex:603-606`)**:
For every `ε > 0` and nearest-neighbor cost constant `C`:
1. `ptasPerfectMatchingWithNN` (and `ptasPerfectMatching`) compute a `(1 + ε)`-approximate
   bipartite perfect matching for `I`, and `ptasManyToManyWithNN` (and `ptasManyToMany`) compute a
   `(1 + ε)`-approximate many-to-many matching for `(S, T)`.
2. There is a monotone total-work bound `f_ε(n)` dominating the executed `ptasChargeTotalWithNN`
   (including executed `PlanarNN` Voronoi/point-location operations, `AVLTree` grid construction,
   and Gabow–Tarjan bit-scaling) on every planar instance with `n = |S| + |T|` points such that
   `f_ε(n) = O(n^{3/2} · (log n)³)` as `n → ∞`, with explicit `O((1/ε)² · n^{3/2} · (log n)³)`
   bound for `0 < ε ≤ 1`. -/
theorem thm_ptas_perfect (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (∀ {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
      (s : Fin nS → Point2D) (t : Fin nT → Point2D)
      (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t),
      IsPerfectMatching (reductionGraph nS nT) (ptasPerfectMatchingWithNN nnS nnT ε) ∧
        matchingCost (reductionCost hnS hnT s t) (ptasPerfectMatchingWithNN nnS nnT ε) ≤
          (1 + ε) * reductionOptCost hnS hnT s t ∧
      IsPerfectMatching (reductionGraph nS nT) (ptasPerfectMatching hnS hnT s t ε) ∧
        matchingCost (reductionCost hnS hnT s t) (ptasPerfectMatching hnS hnT s t ε) ≤
          (1 + ε) * reductionOptCost hnS hnT s t) ∧
    (∀ (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
      (nnS : PlanarNN hS.card_pos (finsetPoints S))
      (nnT : PlanarNN hT.card_pos (finsetPoints T)),
      IsManyToManyMatching S T (ptasManyToManyWithNN S T hS hT nnS nnT ε) ∧
        m2mCost (ptasManyToManyWithNN S T hS hT nnS nnT ε) ≤ (1 + ε) * m2mOptCost S T hS hT ∧
      IsManyToManyMatching S T (ptasManyToMany S T hS hT ε) ∧
        m2mCost (ptasManyToMany S T hS hT ε) ≤ (1 + ε) * m2mOptCost S T hS hT) ∧
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (n : ℝ)) ^ 3) ∧
      (ε ≤ 1 → ∀ n : ℕ, max 4 (ptasQ ε) ≤ n →
        (f n : ℝ) ≤ ((2 * C + 1 : ℝ) * 16 + 15000000 * 64 * 8 * (9 / ε ^ 2)) *
          ((n : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (n : ℝ)) ^ 3)) ∧
      ∀ (prepCost queryCost : ℕ → ℕ),
        (∀ k, prepCost k ≤ C * k * (Nat.log 2 k + 1)) →
        (∀ k, queryCost k ≤ C * (Nat.log 2 k + 1)) →
        ∀ {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
          (s : Fin nS → Point2D) (t : Fin nT → Point2D)
          (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t),
          nnS.HasCostBounds prepCost queryCost →
          nnT.HasCostBounds prepCost queryCost →
          ptasChargeTotalWithNN nnS nnT ε ≤ f (nS + nT) := by
  let f : ℕ → ℕ := fun n =>
    (2 * C + 1) * n * (Nat.log 2 n + 1) +
      (gridBuildWorkBound (ptasQ ε) n + gtBoundedWorkBound (ptasQ ε) n)
  have hmono : Monotone f := by
    intro a b hab
    have hlog : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right hab
    have h1 : (2 * C + 1) * a * (Nat.log 2 a + 1) ≤ (2 * C + 1) * b * (Nat.log 2 b + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) (by omega)
    exact Nat.add_le_add h1
      (Nat.add_le_add (gridBuildWorkBound_mono (ptasQ ε) hab)
        (gtBoundedWorkBound_mono (ptasQ ε) hab))
  have hnn_le_rpow : ∀ n : ℕ, 4 ≤ n →
      (((2 * C + 1) * n * (Nat.log 2 n + 1) : ℕ) : ℝ) ≤
        ((2 * C + 1 : ℝ) * 16) * ((n : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (n : ℝ)) ^ 3) := by
    intro n hn4
    have hlog2 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h1 : Real.log 4 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn4)
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    have hlogR : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) :=
      natLog2_le_two_mul_realLog (by omega)
    have hsqrt_ge1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have h1 : (n : ℝ) ≤ ((n * Nat.sqrt n : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right n (by omega)
      exact h1.trans (mul_natSqrt_le_rpow_three_halves n)
    have hpow3 : (Nat.log 2 n + 1 : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 3 := by
      have h1 : (Nat.log 2 n + 1 : ℝ) ≤ 4 * Real.log (n : ℝ) := by linarith
      have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have h2 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
        calc Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := hsq
          _ = (Real.log (n : ℝ)) ^ 2 * 1 := by ring
          _ ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
          _ = (Real.log (n : ℝ)) ^ 3 := by ring
      linarith
    push_cast
    have hmul : (n : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤
        (n : ℝ) ^ ((3 : ℝ) / 2) * (16 * (Real.log (n : ℝ)) ^ 3) :=
      mul_le_mul hn_le hpow3 (by positivity) (by positivity)
    have hCnn : (0 : ℝ) ≤ 2 * (C : ℝ) + 1 := by positivity
    calc (2 * (C : ℝ) + 1) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 1)
        = (2 * (C : ℝ) + 1) * ((n : ℝ) * ((Nat.log 2 n : ℝ) + 1)) := by ring
      _ ≤ (2 * (C : ℝ) + 1) * ((n : ℝ) ^ ((3 : ℝ) / 2) * (16 * (Real.log (n : ℝ)) ^ 3)) :=
          mul_le_mul_of_nonneg_left hmul hCnn
      _ = ((2 * (C : ℝ) + 1) * 16) * ((n : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (n : ℝ)) ^ 3) := by
          ring
  have hgt_bound : ∀ n : ℕ, max 4 (ptasQ ε) ≤ n →
      ((gridBuildWorkBound (ptasQ ε) n + gtBoundedWorkBound (ptasQ ε) n : ℕ) : ℝ) ≤
        15000000 * 64 * (ptasQ ε : ℝ) ^ 2 * 8 *
          ((n : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (n : ℝ)) ^ 3) := by
    intro n hn
    have hn4 : 4 ≤ n := le_trans (le_max_left 4 _) hn
    have hqn : ptasQ ε ≤ n := le_trans (le_max_right 4 _) hn
    have hnat := totalPTASWorkBound_uniform_nat (ptasQ_pos ε) (by omega : 2 ≤ n)
    have hlog_qn : Nat.log 2 (ptasQ ε * n) + 2 ≤ 4 * Nat.log 2 n := by
      have h1 : ptasQ ε * n ≤ n * n := Nat.mul_le_mul_right n hqn
      have h2 : Nat.log 2 (ptasQ ε * n) ≤ Nat.log 2 (n * n) := Nat.log_mono_right h1
      have h3 := natLog2_mul_le n n
      have h4 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
      omega
    have hnat' := hnat.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog_qn 3))
    have hreal : ((gridBuildWorkBound (ptasQ ε) n + gtBoundedWorkBound (ptasQ ε) n : ℕ) : ℝ) ≤
        15000000 * (ptasQ ε : ℝ) ^ 2 * ((n * Nat.sqrt n : ℕ) : ℝ) *
          (4 * (Nat.log 2 n : ℝ)) ^ 3 := by
      have hcast : ((gridBuildWorkBound (ptasQ ε) n +
            gtBoundedWorkBound (ptasQ ε) n : ℕ) : ℝ) ≤
          ((15000000 * (ptasQ ε) ^ 2 * (n * Nat.sqrt n) * (4 * Nat.log 2 n) ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hnat'
      simpa [Nat.cast_mul, Nat.cast_pow] using hcast
    have hsqrt := mul_natSqrt_le_rpow_three_halves n
    have hlogR := natLog2_le_two_mul_realLog (by omega : 1 ≤ n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hpow3 : (4 * (Nat.log 2 n : ℝ)) ^ 3 ≤ 64 * 8 * (Real.log (n : ℝ)) ^ 3 := by
      have h1 : 4 * (Nat.log 2 n : ℝ) ≤ 8 * Real.log (n : ℝ) := by linarith
      have h2 : (4 * (Nat.log 2 n : ℝ)) ^ 3 ≤ (8 * Real.log (n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      calc (4 * (Nat.log 2 n : ℝ)) ^ 3 ≤ (8 * Real.log (n : ℝ)) ^ 3 := h2
        _ = 64 * 8 * (Real.log (n : ℝ)) ^ 3 := by ring
    have hstep1 : 15000000 * (ptasQ ε : ℝ) ^ 2 * ((n * Nat.sqrt n : ℕ) : ℝ) *
        (4 * (Nat.log 2 n : ℝ)) ^ 3 ≤
        15000000 * (ptasQ ε : ℝ) ^ 2 * ((n : ℝ) ^ ((3 : ℝ) / 2)) *
          (64 * 8 * (Real.log (n : ℝ)) ^ 3) := by
      have ha : 15000000 * (ptasQ ε : ℝ) ^ 2 * ((n * Nat.sqrt n : ℕ) : ℝ) ≤
          15000000 * (ptasQ ε : ℝ) ^ 2 * ((n : ℝ) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      exact mul_le_mul ha hpow3 (by positivity) (by positivity)
    calc ((gridBuildWorkBound (ptasQ ε) n + gtBoundedWorkBound (ptasQ ε) n : ℕ) : ℝ)
        ≤ 15000000 * (ptasQ ε : ℝ) ^ 2 * ((n : ℝ) ^ ((3 : ℝ) / 2)) *
            (64 * 8 * (Real.log (n : ℝ)) ^ 3) := hreal.trans hstep1
      _ = 15000000 * 64 * (ptasQ ε : ℝ) ^ 2 * 8 *
            ((n : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (n : ℝ)) ^ 3) := by ring
  refine ⟨fun hnS hnT s t nnS nnT =>
      ⟨(ptasPerfectMatchingWithNN_approx nnS nnT hε).1,
       (ptasPerfectMatchingWithNN_approx nnS nnT hε).2,
       (ptasPerfectMatching_approx hnS hnT s t hε).1,
       (ptasPerfectMatching_approx hnS hnT s t hε).2⟩,
    fun S T hS hT nnS nnT =>
      ⟨(ptasManyToManyWithNN_approx S T hS hT nnS nnT hε).1,
       (ptasManyToManyWithNN_approx S T hS hT nnS nnT hε).2,
       (ptasManyToMany_approx S T hS hT hε).1,
       (ptasManyToMany_approx S T hS hT hε).2⟩,
    f, hmono, ?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound
      ((2 * C + 1 : ℝ) * 16 + 15000000 * 64 * (ptasQ ε : ℝ) ^ 2 * 8) ?_
    filter_upwards [Filter.eventually_ge_atTop (max 4 (ptasQ ε))] with n hn
    have hn4 : 4 ≤ n := le_trans (le_max_left 4 _) hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := hnn_le_rpow n hn4
    have h2 := hgt_bound n hn
    have hcast : (f n : ℝ) = (((2 * C + 1) * n * (Nat.log 2 n + 1) : ℕ) : ℝ) +
        ((gridBuildWorkBound (ptasQ ε) n + gtBoundedWorkBound (ptasQ ε) n : ℕ) : ℝ) := by
      simp [f]
    rw [hcast]
    linarith
  · intro hε1 n hn
    have hn4 : 4 ≤ n := le_trans (le_max_left 4 _) hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h1 := hnn_le_rpow n hn4
    have h2 := hgt_bound n hn
    have hq_le := ptasQ_le_of_le_one hε hε1
    have hq2 : (ptasQ ε : ℝ) ^ 2 ≤ 9 / ε ^ 2 := by
      have hsq : (ptasQ ε : ℝ) ^ 2 ≤ (3 / ε) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq_le 2
      have h3 : (3 / ε) ^ 2 = 9 / ε ^ 2 := by ring
      linarith
    have h2' : ((gridBuildWorkBound (ptasQ ε) n + gtBoundedWorkBound (ptasQ ε) n : ℕ) : ℝ) ≤
        15000000 * 64 * 8 * (9 / ε ^ 2) *
          ((n : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (n : ℝ)) ^ 3) := by
      have hnonneg : 0 ≤ 15000000 * 64 * 8 * ((n : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (n : ℝ)) ^ 3) :=
        by positivity
      have hmul := mul_le_mul_of_nonneg_right hq2 hnonneg
      linarith
    have hcast : (f n : ℝ) = (((2 * C + 1) * n * (Nat.log 2 n + 1) : ℕ) : ℝ) +
        ((gridBuildWorkBound (ptasQ ε) n + gtBoundedWorkBound (ptasQ ε) n : ℕ) : ℝ) := by
      simp [f]
    rw [hcast]
    linarith
  · intro prepCost queryCost hprep hquery nS nT hnS hnT s t nnS nnT hSn hTn
    have hlogS : Nat.log 2 nS ≤ Nat.log 2 (nS + nT) := Nat.log_mono_right (Nat.le_add_right _ _)
    have hlogT : Nat.log 2 nT ≤ Nat.log 2 (nS + nT) := Nat.log_mono_right (Nat.le_add_left _ _)
    have hpS := (hprep nS).trans (Nat.mul_le_mul_left (C * nS) (Nat.add_le_add_right hlogS 1))
    have hpT := (hprep nT).trans (Nat.mul_le_mul_left (C * nT) (Nat.add_le_add_right hlogT 1))
    have hqS := Nat.mul_le_mul_left nT
      ((hquery nS).trans (Nat.mul_le_mul_left C (Nat.add_le_add_right hlogS 1)))
    have hqT := Nat.mul_le_mul_left nS
      ((hquery nT).trans (Nat.mul_le_mul_left C (Nat.add_le_add_right hlogT 1)))
    have hnn_exec := ptasNNVisitsWithNN_le nnS nnT ε hSn hTn
    have hnn : ptasNNVisitsWithNN nnS nnT ε ≤
        (2 * C + 1) * (nS + nT) * (Nat.log 2 (nS + nT) + 1) := by
      rw [nnChargeTotal_eq] at hnn_exec
      have hlin : nS + nT ≤ (nS + nT) * (Nat.log 2 (nS + nT) + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      nlinarith
    have hbd := ptasBuildVisitsWithNN_le nnS nnT ε
    have hsc := ptasScalingVisitsWithNN_le nnS nnT ε
    change ptasNNVisitsWithNN nnS nnT ε + ptasBuildVisitsWithNN nnS nnT ε +
        ptasScalingVisitsWithNN nnS nnT ε ≤
      (2 * C + 1) * (nS + nT) * (Nat.log 2 (nS + nT) + 1) +
        (gridBuildWorkBound (ptasQ ε) (nS + nT) + gtBoundedWorkBound (ptasQ ε) (nS + nT))
    omega

end PTASAlgorithm

section PlanarNonVacuityWitness

private noncomputable def witnessPt (x y : ℝ) : Point2D :=
  WithLp.toLp 2 ![x, y]

/-- **Joint non-vacuity witness on a concrete non-degenerate planar configuration**:
`S = {(0, 0), (4, 0)}` (`|S| = 2`), `T = {(0, 1), (2, 0), (4, 1)}` (`|T| = 3`), disjoint and
non-collinear with strictly positive optimal cost (`m2mOptCost > 0`, `twoApproxCost > 0`),
simultaneously inhabiting `exactDSManyToManyWithNN`, `twoApproxWithNN`, and `ptasManyToManyWithNN`
at `ε = 1 / 2` via `PlanarNN.canonical` and `DynamicBCP.canonical`. -/
theorem planar_nonvacuity_witness :
    ∃ (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty),
      let nnS := PlanarNN.canonical hS.card_pos (finsetPoints S)
      let nnT := PlanarNN.canonical hT.card_pos (finsetPoints T)
      let d1 := DynamicBCP.canonical S.card T.card (finsetPoints S) (finsetPoints T)
      S.card = 2 ∧ T.card = 3 ∧ Disjoint S T ∧
      0 < m2mOptCost S T hS hT ∧
      IsMinCostManyToManyMatching S T (exactDSManyToManyWithNN S T hS hT nnS nnT d1) ∧
      IsManyToManyMatching S T (twoApproxWithNN S T hS hT nnS nnT).1 ∧
      m2mCost (twoApproxWithNN S T hS hT nnS nnT).1 ≤ 2 * m2mOptCost S T hS hT ∧
      IsManyToManyMatching S T (ptasManyToManyWithNN S T hS hT nnS nnT (1 / 2)) ∧
      m2mCost (ptasManyToManyWithNN S T hS hT nnS nnT (1 / 2)) ≤ (3 / 2) * m2mOptCost S T hS hT ∧
      IsMinCostManyToManyMatching S T (exactManyToMany S T hS hT) ∧
      IsManyToManyMatching S T (twoApproxMatching S T hS hT) ∧
      m2mCost (twoApproxMatching S T hS hT) ≤ 2 * m2mOptCost S T hS hT ∧
      IsManyToManyMatching S T (ptasManyToMany S T hS hT (1 / 2)) ∧
      m2mCost (ptasManyToMany S T hS hT (1 / 2)) ≤ (3 / 2) * m2mOptCost S T hS hT := by
  classical
  let p0 : Point2D := witnessPt 0 0
  let p1 : Point2D := witnessPt 4 0
  let q0 : Point2D := witnessPt 0 1
  let q1 : Point2D := witnessPt 2 0
  let q2 : Point2D := witnessPt 4 1
  let S : Finset Point2D := {p0, p1}
  let T : Finset Point2D := {q0, q1, q2}
  have hp01 : p0 ≠ p1 := fun h => by
    have h0 : p0 0 = p1 0 := congrArg (fun p : Point2D => p 0) h
    simp [p0, p1, witnessPt] at h0
  have hq01 : q0 ≠ q1 := fun h => by
    have h0 : q0 0 = q1 0 := congrArg (fun p : Point2D => p 0) h
    simp [q0, q1, witnessPt] at h0
  have hq02 : q0 ≠ q2 := fun h => by
    have h0 : q0 0 = q2 0 := congrArg (fun p : Point2D => p 0) h
    simp [q0, q2, witnessPt] at h0
  have hq12 : q1 ≠ q2 := fun h => by
    have h0 : q1 0 = q2 0 := congrArg (fun p : Point2D => p 0) h
    simp [q1, q2, witnessPt] at h0
  have hS : S.Nonempty := ⟨p0, by simp [S]⟩
  have hT : T.Nonempty := ⟨q0, by simp [T]⟩
  have hScard : S.card = 2 := by simp [S, hp01]
  have hTcard : T.card = 3 := by simp [T, hq01, hq02, hq12]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hxS hxT
    rcases hxS with rfl | rfl <;> rcases hxT with h | h | h
    · have := congrArg (fun p : Point2D => p 1) h; simp [p0, q0, witnessPt] at this
    · have := congrArg (fun p : Point2D => p 0) h; simp [p0, q1, witnessPt] at this
    · have := congrArg (fun p : Point2D => p 0) h; simp [p0, q2, witnessPt] at this
    · have := congrArg (fun p : Point2D => p 0) h; simp [p1, q0, witnessPt] at this
    · have := congrArg (fun p : Point2D => p 0) h; simp [p1, q1, witnessPt] at this
    · have := congrArg (fun p : Point2D => p 1) h; simp [p1, q2, witnessPt] at this
  have hopt_pos : 0 < m2mOptCost S T hS hT := by
    obtain ⟨Mstar, hMstar, hcost⟩ := exists_m2m_eq_optCost S T hS hT
    rw [← hcost]
    obtain ⟨_, hL, _⟩ := isManyToManyMatching_iff.mp hMstar
    obtain ⟨v, hvT, hp0v⟩ := hL p0 (by simp [S])
    have hne : p0 ≠ v := fun h =>
      Finset.disjoint_left.mp hdisj (by simp [S]) (h ▸ hvT)
    have hpos : 0 < dist p0 v := dist_pos.mpr hne
    have hle : dist p0 v ≤ m2mCost Mstar := by
      rw [m2mCost_eq_sum]
      have hsub : {(p0, v)} ⊆ Mstar := Finset.singleton_subset_iff.mpr hp0v
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun e : Point2D × Point2D => dist e.1 e.2) (fun _ _ _ => dist_nonneg)
      simpa using hs
    linarith
  have h2 := (thm_twoApprox 1).1 S T hS hT
  have h2nn := twoApproxWithNN_spec S T hS hT
    (PlanarNN.canonical hS.card_pos (finsetPoints S))
    (PlanarNN.canonical hT.card_pos (finsetPoints T))
  have h1nn := exactDSManyToManyWithNN_correct S T hS hT
    (PlanarNN.canonical hS.card_pos (finsetPoints S))
    (PlanarNN.canonical hT.card_pos (finsetPoints T))
    (DynamicBCP.canonical S.card T.card (finsetPoints S) (finsetPoints T))
    (DynamicBCP.canonical_hasAmortizedCostBounds _ _ _ _)
  have hptasNN := ptasManyToManyWithNN_approx S T hS hT
    (PlanarNN.canonical hS.card_pos (finsetPoints S))
    (PlanarNN.canonical hT.card_pos (finsetPoints T)) (ε := 1 / 2) (by norm_num)
  have hptas := ptasManyToMany_approx S T hS hT (ε := 1 / 2) (by norm_num)
  have heq : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  refine ⟨S, T, hS, hT, hScard, hTcard, hdisj, hopt_pos, h1nn, h2nn.1, h2nn.2,
    hptasNN.1, by simpa only [heq] using hptasNN.2,
    exactManyToMany_correct S T hS hT, h2.1, h2.2, hptas.1,
    by simpa only [heq] using hptas.2⟩

end PlanarNonVacuityWitness

end Papers.arxiv_2109_07524
