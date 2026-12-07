module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Lattimore, Botao Hao, "Bandit Phase
   Retrieval", arXiv:2106.01660 (v2), https://arxiv.org/abs/2106.01660. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01660.Defs
public import Papers.arxiv_2106_01660.LeastSquares
public import Papers.arxiv_2106_01660.SphericalMoments
import Papers.arxiv_2106_01660.SubspaceConcentration
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Bandit Phase Retrieval: Warm-Start Actions, Invariants, and Step 1–5 Lemmas

This module formalizes the warm-start phase parameters, action design, pairwise-orthogonal
invariant, and Steps 1–5 correctness, concentration, and subspace anti-concentration lemmas from
Section 5 (``, ``, ``) of *Bandit Phase
Retrieval* (`arXiv:2106.01660v2`) under standard Lean axioms.

## Main declarations

- `warmTau`, `warmFirstBatchSize`, `warmBeta`, `warmIterBatchSize`, `warmSumVec`,
  `warmNormalizedVec`, `warmPlusAction`, `warmMinusAction`, `warmBatchDesign`:
  warm-start algorithm parameters, normalized direction, and 3-action batch design.
- `IsWarmValidSet`, `step1_warm_correctness`: inductive invariants (a) and (b) and Step 1
  correctness guarantee $\langle \widehat{A}_w, \theta_\star \rangle^2 \ge r^2 / 64$.
- `step2_eq_warm0`, `step2_eq_warm1`: Step 2 empirical mean and phase-retrieval least-squares
  concentration bounds (`` and ``).
- `step3_warm_base_case`, `step4_eq_warm`, `step4_warm_inductive_step`:
  Step 3 base case and Step 4 inductive step (``).
- `step5_proj_norm_sq_ge`, `step5_sample_antiConc`, `step5_halt_of_good_sample`:
  Step 5 orthogonal projection and subspace anti-concentration bounds.

## Source correspondence

- `rank-1.tex`, Section 5 (lines 428–606).
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_01660

/-! ### 1. Warm-Start Parameters and Action Construction -/

/-- Warm-start threshold parameter $\tau = r / \sqrt{d}$. -/
noncomputable def warmTau (r : ℝ) (d : ℕ) : ℝ := r / Real.sqrt (d : ℝ)

/-- Definitional equality for `warmTau`. -/
lemma warmTau_def (r : ℝ) (d : ℕ) : warmTau r d = r / Real.sqrt (d : ℝ) := rfl

/-- Positivity of `warmTau r d` for $r > 0$ and $d > 0$. -/
lemma warmTau_pos {r : ℝ} {d : ℕ} (hr : 0 < r) (hd : 0 < d) : 0 < warmTau r d :=
  div_pos hr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))

/-- Formula $\tau^2 = r^2 / d$. -/
lemma warmTau_sq (r : ℝ) (d : ℕ) : warmTau r d ^ 2 = r ^ 2 / (d : ℝ) := by
  rw [warmTau_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- Formula $\tau^4 = r^4 / d^2$. -/
lemma warmTau_pow_four (r : ℝ) (d : ℕ) : warmTau r d ^ 4 = r ^ 4 / (d : ℝ) ^ 2 := by
  calc warmTau r d ^ 4 = (warmTau r d ^ 2) ^ 2 := by ring
    _ = r ^ 4 / (d : ℝ) ^ 2 := by rw [warmTau_sq r d]; ring

/-- Identity $d \tau^2 = r^2$ for $d > 0$. -/
lemma mul_warmTau_sq (r : ℝ) {d : ℕ} (hd : 0 < d) : (d : ℝ) * warmTau r d ^ 2 = r ^ 2 := by
  rw [warmTau_sq r d, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]

/-- First-iteration batch size $m = \lceil (8 / \tau^4) \log(2n^2) \rceil$. -/
noncomputable def warmFirstBatchSize (r : ℝ) (d n : ℕ) : ℕ :=
  Nat.ceil ((8 / warmTau r d ^ 4) * Real.log (2 * (n : ℝ) ^ 2))

/-- Definitional equality for `warmFirstBatchSize`. -/
lemma warmFirstBatchSize_def (r : ℝ) (d n : ℕ) :
    warmFirstBatchSize r d n = Nat.ceil ((8 / warmTau r d ^ 4) * Real.log (2 * (n : ℝ) ^ 2)) := rfl

/-- Lower bound on `(warmFirstBatchSize r d n : ℝ)` from ceiling rounding. -/
lemma le_warmFirstBatchSize (r : ℝ) (d n : ℕ) :
    (8 / warmTau r d ^ 4) * Real.log (2 * (n : ℝ) ^ 2) ≤ (warmFirstBatchSize r d n : ℝ) :=
  Nat.le_ceil _

/-- Positivity of `warmFirstBatchSize` for $r > 0$, $d > 0$, and $n \ge 1$. -/
lemma warmFirstBatchSize_pos {r : ℝ} {d n : ℕ} (hr : 0 < r) (hd : 0 < d) (hn : 1 ≤ n) :
    0 < warmFirstBatchSize r d n := by
  rw [warmFirstBatchSize_def, Nat.ceil_pos]
  have := warmTau_pos hr hd
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have : 0 < Real.log (2 * (n : ℝ) ^ 2) := Real.log_pos (by nlinarith)
  positivity

/-- Confidence parameter $\beta = 9(\log 98 + 4 \log n)$. -/
noncomputable def warmBeta (n : ℕ) : ℝ := 9 * (Real.log 98 + 4 * Real.log (n : ℝ))

/-- Definitional equality for `warmBeta`. -/
lemma warmBeta_def (n : ℕ) : warmBeta n = 9 * (Real.log 98 + 4 * Real.log (n : ℝ)) := rfl

/-- Positivity of `warmBeta n` for $n \ge 1$. -/
lemma warmBeta_pos {n : ℕ} (hn : 1 ≤ n) : 0 < warmBeta n := by
  rw [warmBeta_def]
  linarith [four_le_log_ninety_eight, Real.log_nonneg (Nat.one_le_cast.mpr hn)]

/-- Inner-loop batch size $m = \lceil 64 d^2 \beta / (k r^4) \rceil$. -/
noncomputable def warmIterBatchSize (r : ℝ) (d n k : ℕ) : ℕ :=
  Nat.ceil (64 * (d : ℝ) ^ 2 * warmBeta n / ((k : ℝ) * r ^ 4))

/-- Definitional equality for `warmIterBatchSize`. -/
lemma warmIterBatchSize_def (r : ℝ) (d n k : ℕ) :
    warmIterBatchSize r d n k = Nat.ceil (64 * (d : ℝ) ^ 2 * warmBeta n / ((k : ℝ) * r ^ 4)) := rfl

/-- Lower bound on `(warmIterBatchSize r d n k : ℝ)` from ceiling rounding. -/
lemma le_warmIterBatchSize (r : ℝ) (d n k : ℕ) :
    64 * (d : ℝ) ^ 2 * warmBeta n / ((k : ℝ) * r ^ 4) ≤ (warmIterBatchSize r d n k : ℝ) :=
  Nat.le_ceil _

/-- Positivity of `warmIterBatchSize` for $r > 0$, $d > 0$, $n \ge 1$, and $k > 0$. -/
lemma warmIterBatchSize_pos {r : ℝ} {d n k : ℕ} (hr : 0 < r) (hd : 0 < d) (hn : 1 ≤ n)
    (hk : 0 < k) : 0 < warmIterBatchSize r d n k := by
  rw [warmIterBatchSize_def, Nat.ceil_pos]
  have := warmBeta_pos hn
  have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  positivity

/-- The unnormalized sum $\sum_{w \in \mathcal{E}} w$ of vectors in $\mathcal{E}$. -/
noncomputable def warmSumVec {d : ℕ} (E : Finset (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) := ∑ w ∈ E, w

/-- Definitional equality for `warmSumVec`. -/
lemma warmSumVec_def {d : ℕ} (E : Finset (EuclideanSpace ℝ (Fin d))) :
    warmSumVec E = ∑ w ∈ E, w := rfl

/-- Unit-normalized sum vector $u = \sum_{w \in \mathcal{E}} w / \|\sum_{w \in \mathcal{E}} w\|$. -/
noncomputable def warmNormalizedVec {d : ℕ} (E : Finset (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) := sphereProj d 1 (warmSumVec E)

/-- Definitional equality for `warmNormalizedVec`. -/
lemma warmNormalizedVec_def {d : ℕ} (E : Finset (EuclideanSpace ℝ (Fin d))) :
    warmNormalizedVec E = sphereProj d 1 (warmSumVec E) := rfl

/-- `warmNormalizedVec E` lies on $\mathbb{S}^{d-1}_1$ whenever `warmSumVec E ≠ 0`. -/
lemma warmNormalizedVec_mem_euclideanSphere {d : ℕ} {E : Finset (EuclideanSpace ℝ (Fin d))}
    (h : warmSumVec E ≠ 0) : warmNormalizedVec E ∈ euclideanSphere d 1 := by
  rw [warmNormalizedVec_def]
  exact sphereProj_mem_euclideanSphere_of_ne_zero zero_le_one h

/-- Warm-start plus action $(u + v) / \sqrt{2}$. -/
noncomputable def warmPlusAction {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (1 / Real.sqrt 2) • (u + v)

/-- Definitional equality for `warmPlusAction`. -/
lemma warmPlusAction_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    warmPlusAction u v = (1 / Real.sqrt 2) • (u + v) := rfl

/-- Warm-start minus action $(u - v) / \sqrt{2}$. -/
noncomputable def warmMinusAction {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (1 / Real.sqrt 2) • (u - v)

/-- Definitional equality for `warmMinusAction`. -/
lemma warmMinusAction_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    warmMinusAction u v = (1 / Real.sqrt 2) • (u - v) := rfl

/-- Inner product identity for `warmPlusAction`. -/
lemma inner_warmPlusAction_left {d : ℕ} (u v x : EuclideanSpace ℝ (Fin d)) :
    ⟪warmPlusAction u v, x⟫_ℝ = (1 / Real.sqrt 2) * (⟪u, x⟫_ℝ + ⟪v, x⟫_ℝ) := by
  rw [warmPlusAction_def, real_inner_smul_left, inner_add_left]

/-- Inner product identity for `warmMinusAction`. -/
lemma inner_warmMinusAction_left {d : ℕ} (u v x : EuclideanSpace ℝ (Fin d)) :
    ⟪warmMinusAction u v, x⟫_ℝ = (1 / Real.sqrt 2) * (⟪u, x⟫_ℝ - ⟪v, x⟫_ℝ) := by
  rw [warmMinusAction_def, real_inner_smul_left, inner_sub_left]

private theorem norm_warmPlusAction_sq_of_orthogonal {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (huv : ⟪u, v⟫_ℝ = 0) : ‖warmPlusAction u v‖ ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  rw [warmPlusAction_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt zero_le_two, norm_add_sq_real, huv]
  ring

private theorem norm_warmMinusAction_sq_of_orthogonal {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (huv : ⟪u, v⟫_ℝ = 0) : ‖warmMinusAction u v‖ ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  rw [warmMinusAction_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt zero_le_two, norm_sub_sq_real, huv]
  ring

private lemma warmPlusAction_mem_euclideanBall_of_mem_ball {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ euclideanBall d 1) (hv : v ∈ euclideanBall d 1) (huv : ⟪u, v⟫_ℝ = 0) :
    warmPlusAction u v ∈ euclideanBall d 1 := by
  rw [mem_euclideanBall_iff] at hu hv ⊢
  have : ‖warmPlusAction u v‖ ^ 2 ≤ 1 := by
    rw [norm_warmPlusAction_sq_of_orthogonal huv]
    nlinarith [norm_nonneg u, norm_nonneg v]
  nlinarith [norm_nonneg (warmPlusAction u v)]

private lemma warmMinusAction_mem_euclideanBall_of_mem_ball {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ euclideanBall d 1) (hv : v ∈ euclideanBall d 1) (huv : ⟪u, v⟫_ℝ = 0) :
    warmMinusAction u v ∈ euclideanBall d 1 := by
  rw [mem_euclideanBall_iff] at hu hv ⊢
  have : ‖warmMinusAction u v‖ ^ 2 ≤ 1 := by
    rw [norm_warmMinusAction_sq_of_orthogonal huv]
    nlinarith [norm_nonneg u, norm_nonneg v]
  nlinarith [norm_nonneg (warmMinusAction u v)]

/-- Design schedule of length $3m$ playing $(u + v)/\sqrt{2}$, $(u - v)/\sqrt{2}$, and $v$ for $m$
rounds each. -/
noncomputable def warmBatchDesign {d : ℕ} (m : ℕ) (u v : EuclideanSpace ℝ (Fin d))
    (t : Fin (3 * m)) : EuclideanSpace ℝ (Fin d) :=
  if t.val < m then warmPlusAction u v else if t.val < 2 * m then warmMinusAction u v else v

/-- Definitional equality for `warmBatchDesign`. -/
lemma warmBatchDesign_def {d : ℕ} (m : ℕ) (u v : EuclideanSpace ℝ (Fin d)) (t : Fin (3 * m)) :
    warmBatchDesign m u v t = if t.val < m then warmPlusAction u v
      else if t.val < 2 * m then warmMinusAction u v else v := rfl

/-- Every action in `warmBatchDesign m u v` belongs to $\mathbb{B}^d_1$ whenever $u, v \in
\mathbb{B}^d_1$ are orthogonal. -/
theorem warmBatchDesign_mem_euclideanBall {d : ℕ} (m : ℕ) {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ euclideanBall d 1) (hv : v ∈ euclideanBall d 1) (huv : ⟪u, v⟫_ℝ = 0)
    (t : Fin (3 * m)) : warmBatchDesign m u v t ∈ euclideanBall d 1 := by
  rw [warmBatchDesign_def]
  split_ifs
  · exact warmPlusAction_mem_euclideanBall_of_mem_ball hu hv huv
  · exact warmMinusAction_mem_euclideanBall_of_mem_ball hu hv huv
  · exact hv

private theorem finrank_span_range_warmBatchDesign_le_two {d : ℕ} (m : ℕ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (warmBatchDesign m u v))) ≤ 2 := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin d)) := {u, v}
  have hsub : Submodule.span ℝ (Set.range (warmBatchDesign m u v)) ≤
      Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    have hu_mem : u ∈ Submodule.span ℝ (S : Set _) := Submodule.subset_span (by simp [S])
    have hv_mem : v ∈ Submodule.span ℝ (S : Set _) := Submodule.subset_span (by simp [S])
    rw [warmBatchDesign_def]
    split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.add_mem _ hu_mem hv_mem)
    · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hu_mem hv_mem)
    · exact hv_mem
  exact (Submodule.finrank_mono hsub).trans
    ((finrank_span_finset_le_card (R := ℝ) S).trans Finset.card_le_two)

private lemma sum_warmBatchDesign_apply {d : ℕ} (m : ℕ) (u v : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑ t : Fin (3 * m), f (warmBatchDesign m u v t)) =
      (m : ℝ) * (f (warmPlusAction u v) + f (warmMinusAction u v) + f v) := by
  let g : ℕ → ℝ := fun i ↦ if i < m then f (warmPlusAction u v)
    else if i < 2 * m then f (warmMinusAction u v) else f v
  have hfin : (∑ t : Fin (3 * m), f (warmBatchDesign m u v t)) =
      ∑ i ∈ Finset.range (3 * m), g i := by
    rw [← Fin.sum_univ_eq_sum_range g (3 * m)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [warmBatchDesign_def, g]
    split_ifs <;> rfl
  rw [hfin, show 3 * m = m + m + m by omega, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : (∑ i ∈ Finset.range m, g i) = (m : ℝ) * f (warmPlusAction u v) := by
    calc (∑ i ∈ Finset.range m, g i)
      _ = ∑ _i ∈ Finset.range m, f (warmPlusAction u v) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        dsimp only [g]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hi').elim]
      _ = (m : ℝ) * f (warmPlusAction u v) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : (∑ i ∈ Finset.range m, g (m + i)) = (m : ℝ) * f (warmMinusAction u v) := by
    calc (∑ i ∈ Finset.range m, g (m + i))
      _ = ∑ _i ∈ Finset.range m, f (warmMinusAction u v) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ by omega]
      _ = (m : ℝ) * f (warmMinusAction u v) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 : (∑ i ∈ Finset.range m, g (m + m + i)) = (m : ℝ) * f v := by
    calc (∑ i ∈ Finset.range m, g (m + m + i))
      _ = ∑ _i ∈ Finset.range m, f v := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
      _ = (m : ℝ) * f v := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h1, h2, h3]
  ring

private theorem phaseRetrievalError_warmBatchDesign {d : ℕ} (m : ℕ)
    (u v θ_star θ_hat : EuclideanSpace ℝ (Fin d)) :
    phaseRetrievalError (warmBatchDesign m u v) θ_star θ_hat = (m : ℝ) *
      (⟪warmPlusAction u v, θ_hat - θ_star⟫_ℝ ^ 2 * ⟪warmPlusAction u v, θ_hat + θ_star⟫_ℝ ^ 2 +
      ⟪warmMinusAction u v, θ_hat - θ_star⟫_ℝ ^ 2 * ⟪warmMinusAction u v, θ_hat + θ_star⟫_ℝ ^ 2 +
      ⟪v, θ_hat - θ_star⟫_ℝ ^ 2 * ⟪v, θ_hat + θ_star⟫_ℝ ^ 2) := by
  rw [phaseRetrievalError_def]
  exact sum_warmBatchDesign_apply m u v
    (fun a ↦ ⟪a, θ_hat - θ_star⟫_ℝ ^ 2 * ⟪a, θ_hat + θ_star⟫_ℝ ^ 2)

/-! ### 2. Inductive Invariants (a) and (b) and Step 1: Correctness -/

/-- Validity invariant for a finite orthogonal set $\mathcal{E} \subseteq \mathbb{R}^d$. -/
def IsWarmValidSet {d : ℕ} (E : Finset (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (s : ℝ) : Prop :=
  (s = 1 ∨ s = -1) ∧ (∀ w₁ ∈ E, ∀ w₂ ∈ E, w₁ ≠ w₂ → ⟪w₁, w₂⟫_ℝ = 0) ∧
  (∀ w ∈ E, τ ^ 2 ≤ ‖w‖ ^ 2) ∧
  (∀ w ∈ E, (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ s * ⟪w, θ_star⟫_ℝ ∧ s * ⟪w, θ_star⟫_ℝ ≤ 2 * ‖w‖ ^ 2)

/-- Simp/grind logical equivalence for `IsWarmValidSet`. -/
@[simp, grind =] lemma isWarmValidSet_iff {d : ℕ} {E : Finset (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)} {s : ℝ} :
    IsWarmValidSet E τ θ_star s ↔
      (s = 1 ∨ s = -1) ∧ (∀ w₁ ∈ E, ∀ w₂ ∈ E, w₁ ≠ w₂ → ⟪w₁, w₂⟫_ℝ = 0) ∧
      (∀ w ∈ E, τ ^ 2 ≤ ‖w‖ ^ 2) ∧ (∀ w ∈ E,
        (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ s * ⟪w, θ_star⟫_ℝ ∧ s * ⟪w, θ_star⟫_ℝ ≤ 2 * ‖w‖ ^ 2) :=
  Iff.rfl

/-- Sign square identity for $s \in \{\pm 1\}$. -/
lemma sq_eq_one_of_sign {s : ℝ} (hs : s = 1 ∨ s = -1) : s ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

private theorem norm_sum_sq_of_pairwise_orthogonal {d : ℕ} (E : Finset (EuclideanSpace ℝ (Fin d)))
    (horth : ∀ w₁ ∈ E, ∀ w₂ ∈ E, w₁ ≠ w₂ → ⟪w₁, w₂⟫_ℝ = 0) :
    ‖∑ w ∈ E, w‖ ^ 2 = ∑ w ∈ E, ‖w‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun w₁ hw₁ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single w₁ (fun w₂ hw₂ hne ↦ horth w₁ hw₁ w₂ hw₂ hne.symm)
      (fun hnot ↦ (hnot hw₁).elim), real_inner_self_eq_norm_sq]

private theorem norm_warmSumVec_sq_of_isWarmValidSet {d : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin d))} {τ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hE : IsWarmValidSet E τ θ_star s) : ‖warmSumVec E‖ ^ 2 = ∑ w ∈ E, ‖w‖ ^ 2 := by
  rw [warmSumVec_def]
  exact norm_sum_sq_of_pairwise_orthogonal E (isWarmValidSet_iff.mp hE).2.1

private theorem norm_warmSumVec_of_isWarmValidSet {d : ℕ} {E : Finset (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)} {s : ℝ} (hE : IsWarmValidSet E τ θ_star s) :
    ‖warmSumVec E‖ = Real.sqrt (∑ w ∈ E, ‖w‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (warmSumVec E)), norm_warmSumVec_sq_of_isWarmValidSet hE]

/-- Lower bound $|\mathcal{E}| \tau^2 \le \sum_{w \in \mathcal{E}} \|w\|^2$ for a valid set. -/
theorem card_mul_tau_sq_le_sum_norm_sq_of_isWarmValidSet {d : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin d))} {τ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hE : IsWarmValidSet E τ θ_star s) : (E.card : ℝ) * τ ^ 2 ≤ ∑ w ∈ E, ‖w‖ ^ 2 := by
  calc (E.card : ℝ) * τ ^ 2 = ∑ _w ∈ E, τ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ E, ‖w‖ ^ 2 := Finset.sum_le_sum (isWarmValidSet_iff.mp hE).2.2.1

/-- Non-vanishing of `warmSumVec E` whenever $\sum_{w \in \mathcal{E}} \|w\|^2 > 0$. -/
lemma warmSumVec_ne_zero_of_sum_norm_sq_pos {d : ℕ} {E : Finset (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hE : IsWarmValidSet E τ θ_star s) (hpos : 0 < ∑ w ∈ E, ‖w‖ ^ 2) : warmSumVec E ≠ 0 := by
  intro h0
  have hsq := norm_warmSumVec_sq_of_isWarmValidSet hE
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith

/-- Signed lower bound on
$\langle \mathrm{warmNormalizedVec}(\mathcal{E}), \theta_\star \rangle$. -/
theorem step1_signed_inner_warmNormalizedVec_ge {d : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin d))} {τ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hE : IsWarmValidSet E τ θ_star s) (hpos : 0 < ∑ w ∈ E, ‖w‖ ^ 2) :
    (1 / 2 : ℝ) * Real.sqrt (∑ w ∈ E, ‖w‖ ^ 2) ≤ s * ⟪warmNormalizedVec E, θ_star⟫_ℝ := by
  let S : ℝ := ∑ w ∈ E, ‖w‖ ^ 2
  have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hpos
  have hnorm : ‖warmSumVec E‖ = Real.sqrt S := norm_warmSumVec_of_isWarmValidSet hE
  have hsum_ge : (1 / 2 : ℝ) * S ≤ ∑ w ∈ E, s * ⟪w, θ_star⟫_ℝ := by
    dsimp only [S]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w hw ↦ ((isWarmValidSet_iff.mp hE).2.2.2 w hw).1
  rw [warmNormalizedVec_def, sphereProj_def, hnorm, real_inner_smul_left, ← mul_assoc,
    mul_comm s (1 / Real.sqrt S), mul_assoc, warmSumVec_def, sum_inner, Finset.mul_sum]
  calc (1 / 2 : ℝ) * Real.sqrt S
    _ = (1 / Real.sqrt S) * ((1 / 2 : ℝ) * S) := by
      have := Real.mul_self_sqrt hpos.le
      field_simp [hsqrt_pos.ne']
      linarith
    _ ≤ (1 / Real.sqrt S) * ∑ w ∈ E, s * ⟪w, θ_star⟫_ℝ :=
      mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- Squared alignment bound $\frac{1}{4} \sum_{w \in \mathcal{E}} \|w\|^2 \le
\langle \mathrm{warmNormalizedVec}(\mathcal{E}), \theta_\star \rangle^2$. -/
theorem step1_inner_warmNormalizedVec_sq_ge {d : ℕ} {E : Finset (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hE : IsWarmValidSet E τ θ_star s) (hpos : 0 < ∑ w ∈ E, ‖w‖ ^ 2) :
    (1 / 4 : ℝ) * (∑ w ∈ E, ‖w‖ ^ 2) ≤ ⟪warmNormalizedVec E, θ_star⟫_ℝ ^ 2 := by
  have hsigned := step1_signed_inner_warmNormalizedVec_ge hE hpos
  calc (1 / 4 : ℝ) * (∑ w ∈ E, ‖w‖ ^ 2)
    _ = ((1 / 2 : ℝ) * Real.sqrt (∑ w ∈ E, ‖w‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpos.le]; ring
    _ ≤ (s * ⟪warmNormalizedVec E, θ_star⟫_ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hsigned 2
    _ = s ^ 2 * ⟪warmNormalizedVec E, θ_star⟫_ℝ ^ 2 := by ring
    _ = ⟪warmNormalizedVec E, θ_star⟫_ℝ ^ 2 := by
      rw [sq_eq_one_of_sign (isWarmValidSet_iff.mp hE).1, one_mul]

/-- Warm-start termination correctness guarantee: under `IsWarmValidSet E (warmTau r d) θ_star s`
and $\sum_{w \in \mathcal{E}} \|w\|^2 \ge r^2 / 16$ or $|\mathcal{E}| = d$,
$\widehat{A}_w = \mathrm{warmNormalizedVec}(\mathcal{E}) \in \mathbb{S}^{d-1}_1$ and
$\langle \widehat{A}_w, \theta_\star \rangle^2 \ge r^2 / 64$. -/
theorem step1_warm_correctness {d : ℕ} {r : ℝ} (hr : 0 < r) (hd : 0 < d)
    {E : Finset (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hE : IsWarmValidSet E (warmTau r d) θ_star s)
    (hstop : r ^ 2 / 16 ≤ (∑ w ∈ E, ‖w‖ ^ 2) ∨ E.card = d) :
    warmNormalizedVec E ∈ euclideanSphere d 1 ∧
      r ^ 2 / 64 ≤ ⟪warmNormalizedVec E, θ_star⟫_ℝ ^ 2 := by
  have hsum_ge : r ^ 2 / 16 ≤ ∑ w ∈ E, ‖w‖ ^ 2 := by
    rcases hstop with hge | hcard
    · exact hge
    · have hcard_ge := card_mul_tau_sq_le_sum_norm_sq_of_isWarmValidSet hE
      rw [hcard, mul_warmTau_sq r hd] at hcard_ge
      linarith [sq_pos_of_pos hr]
  have hpos : 0 < ∑ w ∈ E, ‖w‖ ^ 2 := by linarith [show 0 < r ^ 2 / 16 by positivity]
  exact ⟨warmNormalizedVec_mem_euclideanSphere (warmSumVec_ne_zero_of_sum_norm_sq_pos hE hpos),
    by linarith [step1_inner_warmNormalizedVec_sq_ge hE hpos]⟩

/-! ### 3. Step 2: Failure Events (`` and ``) -/

private theorem warmFirstBatchSize_sqrt_le {r : ℝ} {d n : ℕ} (hr : 0 < r) (hd : 0 < d)
    (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.log (2 * (n : ℝ) ^ 2) / (warmFirstBatchSize r d n : ℝ)) ≤
      warmTau r d ^ 2 / 2 := by
  let τ : ℝ := warmTau r d
  let m : ℕ := warmFirstBatchSize r d n
  have hτ : 0 < τ := warmTau_pos hr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (warmFirstBatchSize_pos hr hd hn)
  have hm_ge : (8 / τ ^ 4) * Real.log (2 * (n : ℝ) ^ 2) ≤ (m : ℝ) := le_warmFirstBatchSize r d n
  have hdiv : 2 * Real.log (2 * (n : ℝ) ^ 2) / (m : ℝ) ≤ (τ ^ 2 / 2) ^ 2 := by
    rw [div_le_iff₀ hm_pos]
    calc 2 * Real.log (2 * (n : ℝ) ^ 2)
      _ = (τ ^ 2 / 2) ^ 2 * ((8 / τ ^ 4) * Real.log (2 * (n : ℝ) ^ 2)) := by
        field_simp [hτ.ne']; ring
      _ ≤ (τ ^ 2 / 2) ^ 2 * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge (by positivity)
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))

private lemma empirical_mean_reward_sub_eq {d m : ℕ} (hm : 0 < m)
    (v θ_star : EuclideanSpace ℝ (Fin d)) (η : Fin m → ℝ) :
    (1 / (m : ℝ)) * (∑ t : Fin m, (⟪v, θ_star⟫_ℝ ^ 2 + η t)) - ⟪v, θ_star⟫_ℝ ^ 2 =
      (1 / (m : ℝ)) * ∑ t : Fin m, η t := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_ne]
  ring

/-- First-iteration empirical mean reward concentration bound under `warmFirstBatchSize`. -/
theorem step2_eq_warm0 {r : ℝ} {d n : ℕ} (hr : 0 < r) (hd : 0 < d) (hn : 1 ≤ n)
    (v θ_star : EuclideanSpace ℝ (Fin d)) :
    let m : ℕ := warmFirstBatchSize r d n
    Real.sqrt (2 * Real.log (2 * (n : ℝ) ^ 2) / (m : ℝ)) ≤ warmTau r d ^ 2 / 2 ∧
    (stdGaussianSeqMeasure m).real {η : Fin m → ℝ |
        Real.sqrt (2 * Real.log (2 * (n : ℝ) ^ 2) / (m : ℝ)) ≤
          |(1 / (m : ℝ)) * (∑ t : Fin m, (⟪v, θ_star⟫_ℝ ^ 2 + η t)) - ⟪v, θ_star⟫_ℝ ^ 2|} ≤
      1 / (n : ℝ) ^ 2 ∧
    (stdGaussianSeqMeasure m).real {η : Fin m → ℝ | warmTau r d ^ 2 / 2 <
        |(1 / (m : ℝ)) * (∑ t : Fin m, (⟪v, θ_star⟫_ℝ ^ 2 + η t)) - ⟪v, θ_star⟫_ℝ ^ 2|} ≤
      1 / (n : ℝ) ^ 2 := by
  intro m
  have hm : 0 < m := warmFirstBatchSize_pos hr hd hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt := warmFirstBatchSize_sqrt_le hr hd hn
  have hprob := lem_gaussian_empirical_mean hm (show 0 < 1 / (n : ℝ) ^ 2 by positivity)
  rw [show 2 / (1 / (n : ℝ) ^ 2) = 2 * (n : ℝ) ^ 2 by field_simp [hn_pos.ne']] at hprob
  refine ⟨hsqrt, (measureReal_mono (fun η hη ↦ ?_) (measure_ne_top _ _)).trans hprob,
    (measureReal_mono (fun η hη ↦ ?_) (measure_ne_top _ _)).trans hprob⟩
  · simp only [Set.mem_ofPred_eq] at hη ⊢
    rwa [empirical_mean_reward_sub_eq hm v θ_star η] at hη
  · simp only [Set.mem_ofPred_eq] at hη ⊢
    rw [empirical_mean_reward_sub_eq hm v θ_star η] at hη
    exact hsqrt.trans hη.le

/-- Inner-loop least-squares phase retrieval concentration bound under `warmBatchDesign`. -/
theorem step2_eq_warm1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d m : ℕ} (hm : 0 < m)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Θ ⊆ euclideanBall d 1)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ euclideanSphere d 1)
    (hv : v ∈ euclideanSphere d 1) (huv : ⟪u, v⟫_ℝ = 0)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ_star : θ_star ∈ Θ)
    {η X : Ω → Fin (3 * m) → ℝ} (hη : IsIndepSubgaussianNoise μ (3 * m) η)
    (hX : ∀ ω t, X ω t = ⟪warmBatchDesign m u v t, θ_star⟫_ℝ ^ 2 + η ω t)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin d)}
    (hLS : ∀ ω, IsLeastSquaresEstimator Θ (warmBatchDesign m u v) (X ω) (θ_hat ω))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : μ.real {ω |
      9 * (Real.log (1 / δ) + 2 * Real.log (98 * (3 * (m : ℝ)))) ≤ (m : ℝ) *
        (⟪warmPlusAction u v, θ_hat ω - θ_star⟫_ℝ ^ 2 *
          ⟪warmPlusAction u v, θ_hat ω + θ_star⟫_ℝ ^ 2 +
        ⟪warmMinusAction u v, θ_hat ω - θ_star⟫_ℝ ^ 2 *
          ⟪warmMinusAction u v, θ_hat ω + θ_star⟫_ℝ ^ 2 +
        ⟪v, θ_hat ω - θ_star⟫_ℝ ^ 2 * ⟪v, θ_hat ω + θ_star⟫_ℝ ^ 2)} ≤ δ := by
  have hA := warmBatchDesign_mem_euclideanBall m (euclideanSphere_subset_euclideanBall d 1 hu)
    (euclideanSphere_subset_euclideanBall d 1 hv) huv
  have hcor := cor_conc_a hΘ hA hθ_star hη hX hLS hδ0 hδ1
  dsimp only at hcor
  have hk_le :
      (Module.finrank ℝ (Submodule.span ℝ (Set.range (warmBatchDesign m u v))) : ℝ) ≤ 2 := by
    exact_mod_cast finrank_span_range_warmBatchDesign_le_two m u v
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hlog_nonneg : 0 ≤ Real.log (98 * (3 * (m : ℝ))) := Real.log_nonneg (by linarith)
  have hfin : IsFiniteMeasure μ := (hη.1 ⟨0, by omega⟩).isFiniteMeasure
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)).trans hcor
  simp only [Set.mem_ofPred_eq, phaseRetrievalError_warmBatchDesign] at hω ⊢
  rw [show ((3 * m : ℕ) : ℝ) = 3 * (m : ℝ) by push_cast; ring]
  nlinarith

/-! ### 4. Step 3: Base Case and Step 4: Inductive Step (``) -/

/-- Base-case validity of the singleton set $\{\sqrt{\bar{X}} \cdot v\}$ when
$v \in \mathbb{S}^{d-1}_1$, $\bar{X} \ge \tau^2$, and
$|\bar{X} - \langle v, \theta_\star \rangle^2| \le \tau^2 / 2$. -/
theorem step3_warm_base_case {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ euclideanSphere d 1) {τ X_bar : ℝ} (hstop : τ ^ 2 ≤ X_bar)
    (θ_star : EuclideanSpace ℝ (Fin d)) (hconc : |X_bar - ⟪v, θ_star⟫_ℝ ^ 2| ≤ τ ^ 2 / 2) :
    let w : EuclideanSpace ℝ (Fin d) := Real.sqrt X_bar • v
    let s : ℝ := if 0 ≤ ⟪v, θ_star⟫_ℝ then 1 else -1
    IsWarmValidSet {w} τ θ_star s := by
  intro w s
  have hv_norm : ‖v‖ = 1 := mem_euclideanSphere_iff.mp hv
  have hX_nonneg : 0 ≤ X_bar := (sq_nonneg τ).trans hstop
  have hw_norm_sq : ‖w‖ ^ 2 = X_bar := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg X_bar), hv_norm, mul_one,
      Real.sq_sqrt hX_nonneg]
  have hs_sign : s = 1 ∨ s = -1 := by
    dsimp only [s]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hs_mul : s * ⟪v, θ_star⟫_ℝ = |⟪v, θ_star⟫_ℝ| := by
    dsimp only [s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  have hw_inner : s * ⟪w, θ_star⟫_ℝ = Real.sqrt X_bar * |⟪v, θ_star⟫_ℝ| := by
    dsimp only [w]
    rw [real_inner_smul_left, ← mul_assoc, mul_comm s (Real.sqrt X_bar), mul_assoc, hs_mul]
  have hconc' := abs_le.mp hconc
  have h_abs_lo : Real.sqrt X_bar / 2 ≤ |⟪v, θ_star⟫_ℝ| :=
    (abs_le_of_sq_le_sq' (by rw [sq_abs, div_pow, Real.sq_sqrt hX_nonneg]; linarith)
      (abs_nonneg _)).2
  have h_abs_hi : |⟪v, θ_star⟫_ℝ| ≤ 2 * Real.sqrt X_bar :=
    (abs_le_of_sq_le_sq' (by rw [sq_abs, mul_pow, Real.sq_sqrt hX_nonneg]; linarith)
      (by positivity)).2
  refine ⟨hs_sign, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_, fun w' hw' ↦ ?_, fun w' hw' ↦ ?_⟩
  · rw [Finset.mem_singleton] at hw₁ hw₂
    exact (hne (hw₁.trans hw₂.symm)).elim
  · rw [Finset.mem_singleton] at hw'
    rwa [hw', hw_norm_sq]
  · rw [Finset.mem_singleton] at hw'
    rw [hw', hw_norm_sq, hw_inner]
    have := Real.mul_self_sqrt hX_nonneg
    have := Real.sqrt_nonneg X_bar
    exact ⟨by nlinarith, by nlinarith⟩

private theorem step4_case1_bound {d : ℕ} (u v Δ S_vec : EuclideanSpace ℝ (Fin d))
    (hcase1 : 2 * |⟪v, S_vec⟫_ℝ| ≤ ⟪u, S_vec⟫_ℝ) :
    (1 / 8 : ℝ) * ⟪v, Δ⟫_ℝ ^ 2 * ⟪u, S_vec⟫_ℝ ^ 2 ≤
      ⟪warmPlusAction u v, Δ⟫_ℝ ^ 2 * ⟪warmPlusAction u v, S_vec⟫_ℝ ^ 2 +
        ⟪warmMinusAction u v, Δ⟫_ℝ ^ 2 * ⟪warmMinusAction u v, S_vec⟫_ℝ ^ 2 := by
  have hu_nonneg : 0 ≤ ⟪u, S_vec⟫_ℝ := by linarith [abs_nonneg ⟪v, S_vec⟫_ℝ]
  have habs := abs_le.mp (show |⟪v, S_vec⟫_ℝ| ≤ (1 / 2 : ℝ) * ⟪u, S_vec⟫_ℝ by linarith)
  have hplus_sq : (1 / 4 : ℝ) * ⟪u, S_vec⟫_ℝ ^ 2 ≤ (⟪u, S_vec⟫_ℝ + ⟪v, S_vec⟫_ℝ) ^ 2 := by
    calc (1 / 4 : ℝ) * ⟪u, S_vec⟫_ℝ ^ 2 = ((1 / 2 : ℝ) * ⟪u, S_vec⟫_ℝ) ^ 2 := by ring
      _ ≤ (⟪u, S_vec⟫_ℝ + ⟪v, S_vec⟫_ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hminus_sq : (1 / 4 : ℝ) * ⟪u, S_vec⟫_ℝ ^ 2 ≤ (⟪u, S_vec⟫_ℝ - ⟪v, S_vec⟫_ℝ) ^ 2 := by
    calc (1 / 4 : ℝ) * ⟪u, S_vec⟫_ℝ ^ 2 = ((1 / 2 : ℝ) * ⟪u, S_vec⟫_ℝ) ^ 2 := by ring
      _ ≤ (⟪u, S_vec⟫_ℝ - ⟪v, S_vec⟫_ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  simp only [inner_warmPlusAction_left, inner_warmMinusAction_left, mul_pow, div_pow, one_pow,
    Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg ⟪u, Δ⟫_ℝ, sq_nonneg (⟪u, Δ⟫_ℝ + ⟪v, Δ⟫_ℝ), sq_nonneg (⟪u, Δ⟫_ℝ - ⟪v, Δ⟫_ℝ),
    sq_nonneg ⟪u, S_vec⟫_ℝ]

private theorem step4_case2_bound {d : ℕ} (u v Δ S_vec : EuclideanSpace ℝ (Fin d))
    (hu_nonneg : 0 ≤ ⟪u, S_vec⟫_ℝ) (hcase2 : ⟪u, S_vec⟫_ℝ ≤ 2 * |⟪v, S_vec⟫_ℝ|) :
    (1 / 4 : ℝ) * ⟪v, Δ⟫_ℝ ^ 2 * ⟪u, S_vec⟫_ℝ ^ 2 ≤ ⟪v, Δ⟫_ℝ ^ 2 * ⟪v, S_vec⟫_ℝ ^ 2 := by
  have hv_sq : (1 / 4 : ℝ) * ⟪u, S_vec⟫_ℝ ^ 2 ≤ ⟪v, S_vec⟫_ℝ ^ 2 := by
    calc (1 / 4 : ℝ) * ⟪u, S_vec⟫_ℝ ^ 2 = ((1 / 2 : ℝ) * ⟪u, S_vec⟫_ℝ) ^ 2 := by ring
      _ ≤ |⟪v, S_vec⟫_ℝ| ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = ⟪v, S_vec⟫_ℝ ^ 2 := sq_abs _
  nlinarith [sq_nonneg ⟪v, Δ⟫_ℝ]

private theorem step4_combined_bound {d : ℕ} (u v Δ S_vec : EuclideanSpace ℝ (Fin d))
    (hu_nonneg : 0 ≤ ⟪u, S_vec⟫_ℝ) :
    (1 / 8 : ℝ) * ⟪v, Δ⟫_ℝ ^ 2 * ⟪u, S_vec⟫_ℝ ^ 2 ≤
      ⟪warmPlusAction u v, Δ⟫_ℝ ^ 2 * ⟪warmPlusAction u v, S_vec⟫_ℝ ^ 2 +
        ⟪warmMinusAction u v, Δ⟫_ℝ ^ 2 * ⟪warmMinusAction u v, S_vec⟫_ℝ ^ 2 +
        ⟪v, Δ⟫_ℝ ^ 2 * ⟪v, S_vec⟫_ℝ ^ 2 := by
  rcases le_total (2 * |⟪v, S_vec⟫_ℝ|) ⟪u, S_vec⟫_ℝ with hcase1 | hcase2
  · linarith [step4_case1_bound u v Δ S_vec hcase1,
      show 0 ≤ ⟪v, Δ⟫_ℝ ^ 2 * ⟪v, S_vec⟫_ℝ ^ 2 by positivity]
  · have h2 := step4_case2_bound u v Δ S_vec hu_nonneg hcase2
    have hnonneg : 0 ≤ ⟪warmPlusAction u v, Δ⟫_ℝ ^ 2 * ⟪warmPlusAction u v, S_vec⟫_ℝ ^ 2 +
        ⟪warmMinusAction u v, Δ⟫_ℝ ^ 2 * ⟪warmMinusAction u v, S_vec⟫_ℝ ^ 2 := by positivity
    nlinarith [sq_nonneg ⟪v, Δ⟫_ℝ, sq_nonneg ⟪u, S_vec⟫_ℝ]

/-- Estimation accuracy bound $|\langle v, \hat{\theta} - s \theta_\star \rangle| \le \tau / 2$. -/
theorem step4_eq_warm {d k : ℕ} {r β_err m_real : ℝ} (hr : 0 < r) (hd : 0 < d) (hk : 0 < k)
    (hm : 0 < m_real) (u v θ_star θ_hat : EuclideanSpace ℝ (Fin d)) {s : ℝ}
    (hu_star : warmTau r d * Real.sqrt (k : ℝ) / 2 ≤ s * ⟪u, θ_star⟫_ℝ) (hu_hat : 0 ≤ ⟪u, θ_hat⟫_ℝ)
    (herr : ⟪warmPlusAction u v, s • θ_star - θ_hat⟫_ℝ ^ 2 *
        ⟪warmPlusAction u v, s • θ_star + θ_hat⟫_ℝ ^ 2 +
      ⟪warmMinusAction u v, s • θ_star - θ_hat⟫_ℝ ^ 2 *
        ⟪warmMinusAction u v, s • θ_star + θ_hat⟫_ℝ ^ 2 +
      ⟪v, s • θ_star - θ_hat⟫_ℝ ^ 2 * ⟪v, s • θ_star + θ_hat⟫_ℝ ^ 2 ≤ β_err / m_real) :
    ((k : ℝ) * r ^ 2 / (32 * (d : ℝ))) * ⟪v, s • θ_star - θ_hat⟫_ℝ ^ 2 ≤ β_err / m_real ∧
    (128 * (d : ℝ) ^ 2 * β_err / ((k : ℝ) * r ^ 4) ≤ m_real →
      ⟪v, s • θ_star - θ_hat⟫_ℝ ^ 2 ≤ warmTau r d ^ 2 / 4) := by
  let Δ : EuclideanSpace ℝ (Fin d) := s • θ_star - θ_hat
  let S_vec : EuclideanSpace ℝ (Fin d) := s • θ_star + θ_hat
  have hτ : 0 < warmTau r d := warmTau_pos hr hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hu_S_ge : warmTau r d * Real.sqrt (k : ℝ) / 2 ≤ ⟪u, S_vec⟫_ℝ := by
    dsimp only [S_vec]
    rw [inner_add_right, real_inner_smul_right]
    linarith
  have hu_S_nonneg : 0 ≤ ⟪u, S_vec⟫_ℝ :=
    (by positivity : 0 ≤ warmTau r d * Real.sqrt k / 2).trans hu_S_ge
  have hu_S_sq : (k : ℝ) * r ^ 2 / (4 * (d : ℝ)) ≤ ⟪u, S_vec⟫_ℝ ^ 2 := by
    calc (k : ℝ) * r ^ 2 / (4 * (d : ℝ))
      _ = (warmTau r d * Real.sqrt (k : ℝ) / 2) ^ 2 := by
        rw [div_pow, mul_pow, warmTau_sq r d, Real.sq_sqrt hk_pos.le]; ring
      _ ≤ ⟪u, S_vec⟫_ℝ ^ 2 := pow_le_pow_left₀ (by positivity) hu_S_ge 2
  have h1 : ((k : ℝ) * r ^ 2 / (32 * (d : ℝ))) * ⟪v, Δ⟫_ℝ ^ 2 ≤ β_err / m_real := by
    calc ((k : ℝ) * r ^ 2 / (32 * (d : ℝ))) * ⟪v, Δ⟫_ℝ ^ 2
      _ = (1 / 8 : ℝ) * ⟪v, Δ⟫_ℝ ^ 2 * ((k : ℝ) * r ^ 2 / (4 * (d : ℝ))) := by ring
      _ ≤ (1 / 8 : ℝ) * ⟪v, Δ⟫_ℝ ^ 2 * ⟪u, S_vec⟫_ℝ ^ 2 :=
        mul_le_mul_of_nonneg_left hu_S_sq (by positivity)
      _ ≤ β_err / m_real := (step4_combined_bound u v Δ S_vec hu_S_nonneg).trans herr
  refine ⟨h1, fun hm_ge ↦ ?_⟩
  have hdiv_le : β_err / m_real ≤ ((k : ℝ) * r ^ 2 / (32 * (d : ℝ))) * (warmTau r d ^ 2 / 4) := by
    rw [div_le_iff₀ hm, warmTau_sq r d]
    calc β_err
      _ = (((k : ℝ) * r ^ 2 / (32 * (d : ℝ))) * (r ^ 2 / (d : ℝ) / 4)) *
            (128 * (d : ℝ) ^ 2 * β_err / ((k : ℝ) * r ^ 4)) := by
        field_simp [hr.ne', hd_pos.ne', hk_pos.ne']; ring
      _ ≤ (((k : ℝ) * r ^ 2 / (32 * (d : ℝ))) * (r ^ 2 / (d : ℝ) / 4)) * m_real :=
        mul_le_mul_of_nonneg_left hm_ge (by positivity)
  exact le_of_mul_le_mul_left (h1.trans hdiv_le) (by positivity)

/-- Preservation of `IsWarmValidSet` upon adjoining $\langle v, \hat{\theta} \rangle v$. -/
theorem step4_warm_inductive_step {d : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {E : Finset (EuclideanSpace ℝ (Fin d))} {τ : ℝ}
    {θ_star θ_hat v : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hE : IsWarmValidSet E τ θ_star s) (hv : v ∈ euclideanSphere d 1)
    (hv_orth : ∀ w ∈ E, ⟪w, v⟫_ℝ = 0) (hstop : τ ≤ |⟪v, θ_hat⟫_ℝ|)
    (herr : |⟪v, s • θ_star - θ_hat⟫_ℝ| ≤ τ / 2) :
    let w_new : EuclideanSpace ℝ (Fin d) := ⟪v, θ_hat⟫_ℝ • v
    IsWarmValidSet (insert w_new E) τ θ_star s := by
  intro w_new
  rw [isWarmValidSet_iff] at hE ⊢
  have hv_norm : ‖v‖ = 1 := mem_euclideanSphere_iff.mp hv
  have hτ_nonneg : 0 ≤ τ := by linarith [abs_nonneg ⟪v, s • θ_star - θ_hat⟫_ℝ]
  have hw_norm_sq : ‖w_new‖ ^ 2 = ⟪v, θ_hat⟫_ℝ ^ 2 := by
    dsimp only [w_new]
    rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one, sq_abs]
  have hw_ge_tau : τ ^ 2 ≤ ‖w_new‖ ^ 2 := by
    rw [hw_norm_sq, ← sq_abs ⟪v, θ_hat⟫_ℝ]
    exact pow_le_pow_left₀ hτ_nonneg hstop 2
  have hw_inner_decomp : s * ⟪w_new, θ_star⟫_ℝ =
      ⟪v, θ_hat⟫_ℝ ^ 2 + ⟪v, θ_hat⟫_ℝ * ⟪v, s • θ_star - θ_hat⟫_ℝ := by
    dsimp only [w_new]
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right]
    ring
  have hprod_abs :
      |⟪v, θ_hat⟫_ℝ * ⟪v, s • θ_star - θ_hat⟫_ℝ| ≤ (1 / 2 : ℝ) * ⟪v, θ_hat⟫_ℝ ^ 2 := by
    calc |⟪v, θ_hat⟫_ℝ * ⟪v, s • θ_star - θ_hat⟫_ℝ|
      _ = |⟪v, θ_hat⟫_ℝ| * |⟪v, s • θ_star - θ_hat⟫_ℝ| := abs_mul _ _
      _ ≤ |⟪v, θ_hat⟫_ℝ| * (|⟪v, θ_hat⟫_ℝ| / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = (1 / 2 : ℝ) * ⟪v, θ_hat⟫_ℝ ^ 2 := by rw [← sq_abs]; ring
  have hprod_bounds := abs_le.mp hprod_abs
  have hw_b : (1 / 2 : ℝ) * ‖w_new‖ ^ 2 ≤ s * ⟪w_new, θ_star⟫_ℝ ∧
      s * ⟪w_new, θ_star⟫_ℝ ≤ 2 * ‖w_new‖ ^ 2 := by
    rw [hw_norm_sq, hw_inner_decomp]
    constructor <;> linarith [sq_nonneg ⟪v, θ_hat⟫_ℝ]
  refine ⟨hE.1, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rcases Finset.mem_insert.mp hw₁ with rfl | hw₁E <;>
      rcases Finset.mem_insert.mp hw₂ with rfl | hw₂E
    · exact (hne rfl).elim
    · dsimp only [w_new]
      rw [real_inner_smul_left, real_inner_comm w₂ v, hv_orth w₂ hw₂E, mul_zero]
    · dsimp only [w_new]
      rw [real_inner_smul_right, hv_orth w₁ hw₁E, mul_zero]
    · exact hE.2.1 w₁ hw₁E w₂ hw₂E hne
  · rcases Finset.mem_insert.mp hw with rfl | hwE <;> [exact hw_ge_tau; exact hE.2.2.1 w hwE]
  · rcases Finset.mem_insert.mp hw with rfl | hwE <;> [exact hw_b; exact hE.2.2.2 w hwE]

/-! ### 5. Step 5: Orthogonal Projection Bound and Subspace Anti-Concentration -/

/-- Explicit orthogonal projection formula onto $\mathrm{span}(\mathcal{E})^\perp$ for a
pairwise orthogonal finite set $\mathcal{E}$ of nonzero vectors. -/
theorem starProjection_orthogonal_span_eq_sub_sum {d : ℕ}
    (E : Finset (EuclideanSpace ℝ (Fin d)))
    (horth : ∀ w₁ ∈ E, ∀ w₂ ∈ E, w₁ ≠ w₂ → ⟪w₁, w₂⟫_ℝ = 0)
    (hne : ∀ w ∈ E, w ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      (Submodule.span ℝ (E : Set (EuclideanSpace ℝ (Fin d))))ᗮ
    let p : EuclideanSpace ℝ (Fin d) := ∑ w ∈ E, (⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w
    V.starProjection x = x - p ∧
      ‖V.starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ∑ w ∈ E, ⟪w, x⟫_ℝ ^ 2 / ‖w‖ ^ 2 := by
  classical
  intro V p
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (E : Set (EuclideanSpace ℝ (Fin d)))
  have hp_mem_W : p ∈ W := Submodule.sum_mem W fun w hw ↦
      Submodule.smul_mem W _ (Submodule.subset_span (Finset.mem_coe.mpr hw))
  have h_inner_p : ∀ w₀ ∈ E, ⟪w₀, p⟫_ℝ = ⟪w₀, x⟫_ℝ := fun w₀ hw₀ ↦ by
    dsimp only [p]
    rw [inner_sum, Finset.sum_eq_single w₀ (fun w hw hne_w ↦ by
          rw [real_inner_smul_right, horth w₀ hw₀ w hw hne_w.symm, mul_zero])
        (fun hnot ↦ (hnot hw₀).elim), real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne w₀ hw₀))).ne']
  have h_sub_mem_V : x - p ∈ V := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, x - p⟫_ℝ = 0) ?_ (by simp) ?_ ?_ hu
    · intro w hw; rw [inner_sub_right, h_inner_p w (Finset.mem_coe.mp hw), sub_self]
    · intro y₁ y₂ _ _ hy₁ hy₂; rw [inner_add_left, hy₁, hy₂, add_zero]
    · intro c y _ hy; rw [real_inner_smul_left, hy, mul_zero]
  have hp_mem_Vorth : p ∈ Vᗮ := Submodule.le_orthogonal_orthogonal W hp_mem_W
  have hproj_eq : V.starProjection x = x - p :=
    V.eq_starProjection_of_mem_orthogonal' h_sub_mem_V hp_mem_Vorth (sub_add_cancel x p).symm
  have h_orth_p_sub : ⟪x - p, p⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal V p).mp hp_mem_Vorth (x - p) h_sub_mem_V
  have hp_norm_sq : ‖p‖ ^ 2 = ∑ w ∈ E, ⟪w, x⟫_ℝ ^ 2 / ‖w‖ ^ 2 := by
    dsimp only [p]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun w₁ hw₁ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single w₁ (fun w₂ hw₂ hne_w ↦ by
          rw [real_inner_smul_left, real_inner_smul_right,
            horth w₁ hw₁ w₂ hw₂ hne_w.symm, mul_zero, mul_zero]) (fun hnot ↦ (hnot hw₁).elim),
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_pos : 0 < ‖w₁‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne w₁ hw₁))
    field_simp [hnorm_pos.ne']
  have hx_pyth : ‖x‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p‖ ^ 2 := by
    calc ‖x‖ ^ 2 = ‖(x - p) + p‖ ^ 2 := by rw [sub_add_cancel]
      _ = ‖x - p‖ ^ 2 + 2 * ⟪x - p, p⟫_ℝ + ‖p‖ ^ 2 := norm_add_sq_real (x - p) p
      _ = ‖x - p‖ ^ 2 + ‖p‖ ^ 2 := by rw [h_orth_p_sub]; ring
  exact ⟨hproj_eq, by rw [hproj_eq, hx_pyth, hp_norm_sq]; ring⟩

private theorem step5_proj_norm_sq_ge_three_quarters {d : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin d))} {τ r : ℝ} (hτ : 0 < τ)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ : θ_star ∈ euclideanSphere d r) {s : ℝ}
    (hE : IsWarmValidSet E τ θ_star s) (hsum : ∑ w ∈ E, ‖w‖ ^ 2 ≤ r ^ 2 / 16) :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      (Submodule.span ℝ (E : Set (EuclideanSpace ℝ (Fin d))))ᗮ
    3 * r ^ 2 / 4 ≤ ‖V.starProjection θ_star‖ ^ 2 := by
  intro V
  rw [isWarmValidSet_iff] at hE
  have hne : ∀ w ∈ E, w ≠ 0 := fun w hw h0 ↦ by
    have hge := hE.2.2.1 w hw
    rw [h0, norm_zero, zero_pow two_ne_zero] at hge
    linarith [sq_pos_of_pos hτ]
  have hproj := (starProjection_orthogonal_span_eq_sub_sum E hE.2.1 hne θ_star).2
  have hθ_norm : ‖θ_star‖ = r := mem_euclideanSphere_iff.mp hθ
  have hs_sq : s ^ 2 = 1 := sq_eq_one_of_sign hE.1
  have hterm_le : ∀ w ∈ E, ⟪w, θ_star⟫_ℝ ^ 2 / ‖w‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 := fun w hw ↦ by
    have hb := hE.2.2.2 w hw
    have hpos : 0 < ‖w‖ ^ 2 := (sq_pos_of_pos hτ).trans_le (hE.2.2.1 w hw)
    have hsq_le : ⟪w, θ_star⟫_ℝ ^ 2 ≤ (2 * ‖w‖ ^ 2) ^ 2 := by
      calc ⟪w, θ_star⟫_ℝ ^ 2 = s ^ 2 * ⟪w, θ_star⟫_ℝ ^ 2 := by rw [hs_sq, one_mul]
        _ = (s * ⟪w, θ_star⟫_ℝ) ^ 2 := by ring
        _ ≤ (2 * ‖w‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hb.2 2
    rw [div_le_iff₀ hpos]
    linarith
  have hsum_le : (∑ w ∈ E, ⟪w, θ_star⟫_ℝ ^ 2 / ‖w‖ ^ 2) ≤ 4 * ∑ w ∈ E, ‖w‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  change 3 * r ^ 2 / 4 ≤ ‖V.starProjection θ_star‖ ^ 2
  rw [hproj, hθ_norm]
  linarith

/-- Lower bound $\|P_V \theta_\star\|^2 \ge r^2 / 2$ on the orthogonal projection of $\theta_\star$
onto $V = \mathrm{span}(\mathcal{E})^\perp$. -/
theorem step5_proj_norm_sq_ge {d : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin d))} {τ r : ℝ} (hτ : 0 < τ)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ : θ_star ∈ euclideanSphere d r) {s : ℝ}
    (hE : IsWarmValidSet E τ θ_star s) (hsum : ∑ w ∈ E, ‖w‖ ^ 2 ≤ r ^ 2 / 16) :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      (Submodule.span ℝ (E : Set (EuclideanSpace ℝ (Fin d))))ᗮ
    r ^ 2 / 2 ≤ ‖V.starProjection θ_star‖ ^ 2 := by
  intro V
  have h34 := step5_proj_norm_sq_ge_three_quarters hτ hθ hE hsum
  dsimp only at h34
  linarith [sq_nonneg r]

private theorem step5_finrank_orthogonal_ge_four {d : ℕ} {r : ℝ} (hr : 0 < r) (hd : 0 < d)
    {E : Finset (EuclideanSpace ℝ (Fin d))} (hE_ne : E.Nonempty)
    (hE_norm : ∀ w ∈ E, r ^ 2 / (2 * (d : ℝ)) ≤ ‖w‖ ^ 2) (hsum : ∑ w ∈ E, ‖w‖ ^ 2 ≤ r ^ 2 / 16) :
    8 * E.card ≤ d ∧
      4 ≤ Module.finrank ℝ (Submodule.span ℝ (E : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcard_pos : 1 ≤ E.card := hE_ne.card_pos
  have hcard_mul : (E.card : ℝ) * (r ^ 2 / (2 * (d : ℝ))) ≤ ∑ w ∈ E, ‖w‖ ^ 2 := by
    calc (E.card : ℝ) * (r ^ 2 / (2 * (d : ℝ)))
      _ = ∑ _w ∈ E, (r ^ 2 / (2 * (d : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ E, ‖w‖ ^ 2 := Finset.sum_le_sum hE_norm
  have h8 : 8 * (E.card : ℝ) ≤ (d : ℝ) := by
    have h1 : (E.card : ℝ) * (r ^ 2 / (2 * (d : ℝ))) ≤ r ^ 2 / 16 := hcard_mul.trans hsum
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h1
    nlinarith [sq_pos_of_pos hr]
  have h8_nat : 8 * E.card ≤ d := by exact_mod_cast h8
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (E : Set (EuclideanSpace ℝ (Fin d)))
  have hW_le : Module.finrank ℝ W ≤ E.card := finrank_span_finset_le_card (R := ℝ) E
  have hsum_dim : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = d := by
    rw [W.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  exact ⟨h8_nat, by change 4 ≤ Module.finrank ℝ Wᗮ; omega⟩

/-- Anti-concentration lower bound under the $\tau / \sqrt{2}$ invariant threshold, showing
$\mathbb{P}_{v \sim \mathrm{Unif}(V \cap \mathbb{S}^{d-1}_1)}(\langle v, \theta_\star
\rangle^2 \ge \frac{9}{4} \tau^2) \ge c_{\mathrm{sphere}}$. -/
theorem step5_sample_antiConc_eff {d : ℕ} {r : ℝ} (hr : 0 < r) (hd : 0 < d)
    {E : Finset (EuclideanSpace ℝ (Fin d))} (hE_ne : E.Nonempty)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ : θ_star ∈ euclideanSphere d r) {s : ℝ}
    (hE : IsWarmValidSet E (warmTau (r / Real.sqrt 2) d) θ_star s)
    (hsum : ∑ w ∈ E, ‖w‖ ^ 2 ≤ r ^ 2 / 16) :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      (Submodule.span ℝ (E : Set (EuclideanSpace ℝ (Fin d))))ᗮ
    sphereAntiConcConst ≤ (uniformSubspaceSphereMeasure d V).real
      {v : EuclideanSpace ℝ (Fin d) | (9 / 4 : ℝ) * warmTau r d ^ 2 ≤ ⟪v, θ_star⟫_ℝ ^ 2} := by
  intro V
  have hτ : 0 < warmTau (r / Real.sqrt 2) d :=
    warmTau_pos (div_pos hr (Real.sqrt_pos.mpr zero_lt_two)) hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hE_norm : ∀ w ∈ E, r ^ 2 / (2 * (d : ℝ)) ≤ ‖w‖ ^ 2 := fun w hw ↦ by
    have h1 := (isWarmValidSet_iff.mp hE).2.2.1 w hw
    rwa [warmTau_sq, div_pow, Real.sq_sqrt zero_le_two, div_div] at h1
  have hdim : 4 ≤ Module.finrank ℝ V :=
    (step5_finrank_orthogonal_ge_four hr hd hE_ne hE_norm hsum).2
  have hproj34 := step5_proj_norm_sq_ge_three_quarters hτ hθ hE hsum
  dsimp only at hproj34
  let φ : EuclideanSpace ℝ (Fin d) := V.starProjection θ_star
  have hφ : φ ∈ V := (V.orthogonalProjectionOnto θ_star).2
  have hm_le_d : Module.finrank ℝ V ≤ d :=
    (Submodule.finrank_le V).trans_eq finrank_euclideanSpace_fin
  have hm_pos : (0 : ℝ) < Module.finrank ℝ V := Nat.cast_pos.mpr (by omega)
  have hthresh94 :
      (9 / 4 : ℝ) * warmTau r d ^ 2 ≤ 3 * ‖φ‖ ^ 2 / (Module.finrank ℝ V : ℝ) := by
    rw [warmTau_sq r d]
    calc (9 / 4 : ℝ) * (r ^ 2 / (d : ℝ)) = 3 * (3 * r ^ 2 / 4) / (d : ℝ) := by ring
      _ ≤ 3 * ‖φ‖ ^ 2 / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) hd_pos.le
      _ ≤ 3 * ‖φ‖ ^ 2 / (Module.finrank ℝ V : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hm_pos (Nat.cast_le.mpr hm_le_d)
  have hmeas_sub : Measurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ sphereProj d 1 (V.starProjection x)) :=
    (measurable_sphereProj d 1).comp V.starProjection.continuous.measurable
  have hmap_eq : Measure.map (fun X : EuclideanSpace ℝ (Fin d) ↦ ⟪X, θ_star⟫_ℝ ^ 2)
        (uniformSubspaceSphereMeasure d V) =
      Measure.map (fun X : EuclideanSpace ℝ (Fin d) ↦ ⟪X, φ⟫_ℝ ^ 2)
        (uniformSubspaceSphereMeasure d V) := by
    rw [uniformSubspaceSphereMeasure_def, Measure.map_map (by fun_prop) hmeas_sub,
      Measure.map_map (by fun_prop) hmeas_sub]
    congr 1
    funext x
    simp only [Function.comp_apply]
    have hxV : sphereProj d 1 (V.starProjection x) ∈ V :=
      V.smul_mem _ (V.orthogonalProjectionOnto x).2
    rw [← V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr hxV]
  have hmeas94 : MeasurableSet (Set.Ici ((9 / 4 : ℝ) * warmTau r d ^ 2)) := measurableSet_Ici
  have hprob94 : (uniformSubspaceSphereMeasure d V).real
      {v : EuclideanSpace ℝ (Fin d) | (9 / 4 : ℝ) * warmTau r d ^ 2 ≤ ⟪v, θ_star⟫_ℝ ^ 2} =
      (uniformSubspaceSphereMeasure d V).real
        {v : EuclideanSpace ℝ (Fin d) | (9 / 4 : ℝ) * warmTau r d ^ 2 ≤ ⟪v, φ⟫_ℝ ^ 2} := by
    change (uniformSubspaceSphereMeasure d V).real
        ((fun X : EuclideanSpace ℝ (Fin d) ↦ ⟪X, θ_star⟫_ℝ ^ 2) ⁻¹'
          Set.Ici ((9 / 4 : ℝ) * warmTau r d ^ 2)) = _
    rw [← map_measureReal_apply (by fun_prop) hmeas94, hmap_eq,
      map_measureReal_apply (by fun_prop) hmeas94]
    rfl
  rw [hprob94]
  exact (lem_sphere_three_mul V hdim hφ).trans
    (measureReal_mono (fun X hX ↦ hthresh94.trans hX) (measure_ne_top _ _))

/-- Anti-concentration lower bound for a uniform sample on $V \cap \mathbb{S}^{d-1}_1$. -/
theorem step5_sample_antiConc {d : ℕ} {r : ℝ} (hr : 0 < r) (hd : 0 < d)
    {E : Finset (EuclideanSpace ℝ (Fin d))} (hE_ne : E.Nonempty)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ : θ_star ∈ euclideanSphere d r) {s : ℝ}
    (hE : IsWarmValidSet E (warmTau r d) θ_star s) (hsum : ∑ w ∈ E, ‖w‖ ^ 2 ≤ r ^ 2 / 16) :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      (Submodule.span ℝ (E : Set (EuclideanSpace ℝ (Fin d))))ᗮ
    sphereAntiConcConst ≤
      (uniformSubspaceSphereMeasure d V).real
        {v : EuclideanSpace ℝ (Fin d) | (3 / 2 : ℝ) * warmTau r d ^ 2 ≤ ⟪v, θ_star⟫_ℝ ^ 2} ∧
    sphereAntiConcConst ≤ (uniformSubspaceSphereMeasure d V).real
      {v : EuclideanSpace ℝ (Fin d) | (9 / 4 : ℝ) * warmTau r d ^ 2 ≤ ⟪v, θ_star⟫_ℝ ^ 2} := by
  intro V
  rw [isWarmValidSet_iff] at hE
  have hE_le : warmTau (r / Real.sqrt 2) d ^ 2 ≤ warmTau r d ^ 2 := by
    rw [warmTau_sq, warmTau_sq, div_pow, Real.sq_sqrt zero_le_two, div_div]
    exact div_le_div_of_nonneg_left (sq_nonneg r) (Nat.cast_pos.mpr hd) (by linarith)
  have hE' : IsWarmValidSet E (warmTau (r / Real.sqrt 2) d) θ_star s :=
    ⟨hE.1, hE.2.1, fun w hw ↦ hE_le.trans (hE.2.2.1 w hw), hE.2.2.2⟩
  have h94 := step5_sample_antiConc_eff hr hd hE_ne hθ hE' hsum
  refine ⟨h94.trans (measureReal_mono (fun v hv ↦ ?_) (measure_ne_top _ _)), h94⟩
  simp only [Set.mem_ofPred_eq] at hv ⊢
  nlinarith [sq_nonneg (warmTau r d)]

/-- Halting threshold lower bound $|\langle v, \hat{\theta} \rangle| \ge \tau$ on a well-aligned
subspace sample. -/
theorem step5_halt_of_good_sample {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {v θ_star θ_hat : EuclideanSpace ℝ (Fin d)} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hsample : (9 / 4 : ℝ) * τ ^ 2 ≤ ⟪v, θ_star⟫_ℝ ^ 2)
    (herr : |⟪v, s • θ_star - θ_hat⟫_ℝ| ≤ τ / 2) :
    τ ≤ |⟪v, θ_hat⟫_ℝ| ∧ τ ^ 2 ≤ ⟪v, θ_hat⟫_ℝ ^ 2 := by
  have hs_sq : s ^ 2 = 1 := sq_eq_one_of_sign hs
  have h_s_sq : ((3 / 2 : ℝ) * τ) ^ 2 ≤ |⟪v, s • θ_star⟫_ℝ| ^ 2 := by
    rw [sq_abs, real_inner_smul_right]
    calc ((3 / 2 : ℝ) * τ) ^ 2 = (9 / 4 : ℝ) * τ ^ 2 := by ring
      _ ≤ ⟪v, θ_star⟫_ℝ ^ 2 := hsample
      _ = s ^ 2 * ⟪v, θ_star⟫_ℝ ^ 2 := by rw [hs_sq, one_mul]
      _ = (s * ⟪v, θ_star⟫_ℝ) ^ 2 := by ring
  have h_s_abs : (3 / 2 : ℝ) * τ ≤ |⟪v, s • θ_star⟫_ℝ| :=
    (abs_le_of_sq_le_sq' h_s_sq (abs_nonneg _)).2
  have h_tri : |⟪v, s • θ_star⟫_ℝ| ≤ |⟪v, θ_hat⟫_ℝ| + |⟪v, s • θ_star - θ_hat⟫_ℝ| := by
    rw [show ⟪v, s • θ_star⟫_ℝ = ⟪v, θ_hat⟫_ℝ + ⟪v, s • θ_star - θ_hat⟫_ℝ by
      rw [inner_sub_right]; ring]
    exact abs_add_le _ _
  have h1 : τ ≤ |⟪v, θ_hat⟫_ℝ| := by linarith
  exact ⟨h1, by rw [← sq_abs ⟪v, θ_hat⟫_ℝ]; exact pow_le_pow_left₀ hτ h1 2⟩

end Papers.arxiv_2106_01660
