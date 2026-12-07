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
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Subspace Concentration for Phase-Retrieval Least Squares

This module formalizes the continuous covering-number concentration inequality
(``) and subspace-dimension concentration bounds (``) from
Appendix B (``, `rank-1.tex` lines 791–851) of *Bandit Phase Retrieval*
(`arXiv:2106.01660v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_01660.union_bound_budget_le_ninety_eight_mul_pow`,
  `Papers.arxiv_2106_01660.four_le_log_ninety_eight`: volumetric covering-number and
  logarithm bounds used in Appendix B and Section 5.
- `Papers.arxiv_2106_01660.thm_conc`: repaired continuous constrained least-squares concentration
  inequality on $\Theta \subseteq \mathbb{B}^d_1$ using `Metric.externalCoveringNumber`.
- `Papers.arxiv_2106_01660.cor_conc_a`,
  `Papers.arxiv_2106_01660.cor_conc_b`,
  `Papers.arxiv_2106_01660.cor_conc`,
  `Papers.arxiv_2106_01660.cor_conc_b_ambient_dim`: unconditional subspace-dimension
  concentration inequalities in probability and expectation (``), plus the ambient
  dimension specialization used in Section 4.

## Source correspondence

Corresponds to `rank-1.tex`:
- Appendix B (``, lines 791–840): `thm_conc`.
- Appendix B (``, lines 845–851): `cor_conc_a`, `cor_conc_b`, `cor_conc`,
  `cor_conc_b_ambient_dim`.

## Formalization Notes

- In Appendix B (``, lines 791–840), line 818 replaces $\hat{\theta}$ by the
  nearest $\varepsilon$-net point $\alpha \in \mathcal{C}$ inside the stochastic cross term
  without bounding the remainder on the ball of radius $\varepsilon = 1 / (32n)$. Theorem
  `thm_conc` proves the repaired continuous concentration inequality with additive $2 k^2$
  subspace-pair budget and $+4$ constant using `Metric.externalCoveringNumber`, while `cor_conc_a`,
  `cor_conc_b`, and `cor_conc` prove Corollary 11 unconditionally via an $\varepsilon = 1 / (32m)$
  net on $\mathrm{span}(A_1, \dots, A_m)$ and Parseval's identity.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_01660

/-- Stronger self-bounding quadratic inequality with an additive $\frac{1}{5}\sqrt{L}$ remainder
term: if $L \ge 4$ and $S \le \sqrt{(8 + 8 S) L} + \frac{1}{5}\sqrt{L}$, then $S < 9 L$. -/
lemma lt_nine_mul_of_le_sqrt_eight_add_eight_mul_add {S L : ℝ} (hL : 4 ≤ L)
    (h : S ≤ Real.sqrt ((8 + 8 * S) * L) + (1 / 5 : ℝ) * Real.sqrt L) :
    S < 9 * L := by
  by_contra! hge
  have hL_pos : 0 < L := by linarith
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsqrtL_ge_two : 2 ≤ Real.sqrt L := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h4]; exact Real.sqrt_le_sqrt hL
  have hS_pos : 0 < S := by linarith
  have h_sub : S - (1 / 5 : ℝ) * Real.sqrt L ≤ Real.sqrt ((8 + 8 * S) * L) := by linarith
  have h2_sqrt : (2 : ℝ) * Real.sqrt L ≤ L :=
    (mul_le_mul_of_nonneg_right hsqrtL_ge_two hsqrtL_pos.le).trans_eq (Real.mul_self_sqrt hL_pos.le)
  have h_lhs_pos : 0 < S - (1 / 5 : ℝ) * Real.sqrt L := by linarith
  have hsq : (S - (1 / 5 : ℝ) * Real.sqrt L) ^ 2 ≤ (8 + 8 * S) * L :=
    (pow_le_pow_left₀ h_lhs_pos.le h_sub 2).trans_eq (Real.sq_sqrt (by positivity))
  have h_S_sqrt : 2 * (1 / 5 : ℝ) * S * Real.sqrt L ≤ (1 / 5 : ℝ) * S * L := by nlinarith
  have h_expand : (S - (1 / 5 : ℝ) * Real.sqrt L) ^ 2 =
      S ^ 2 - 2 * (1 / 5 : ℝ) * S * Real.sqrt L + (1 / 25 : ℝ) * L := by
    calc (S - (1 / 5 : ℝ) * Real.sqrt L) ^ 2
      _ = S ^ 2 - 2 * (1 / 5 : ℝ) * S * Real.sqrt L + (1 / 25 : ℝ) * (Real.sqrt L) ^ 2 := by ring
      _ = S ^ 2 - 2 * (1 / 5 : ℝ) * S * Real.sqrt L + (1 / 25 : ℝ) * L := by
        rw [Real.sq_sqrt hL_pos.le]
  have hS2 : (9 * L) * S ≤ S ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hge hS_pos.le
  nlinarith

/-! ### 4. Subspace-Dimension Concentration: Corollary 11 (`cor:conc`) -/

/-- Orthogonal projection invariance of inner products with vectors in a subspace
$V \subseteq \mathbb{R}^d$: for $a \in V$ and $\theta \in \mathbb{R}^d$,
$\langle a, P_V \theta \rangle = \langle a, \theta \rangle$. -/
lemma inner_starProjection_of_mem {d : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ V) (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪a, V.starProjection θ⟫_ℝ = ⟪a, θ⟫_ℝ := by
  have horth : θ - V.starProjection θ ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal θ
  have h0 : ⟪a, θ - V.starProjection θ⟫_ℝ = 0 := (Submodule.mem_orthogonal V _).mp horth a ha
  rw [inner_sub_right, sub_eq_zero] at h0; exact h0.symm

/-- Orthogonal projection onto a subspace $V \subseteq \mathbb{R}^d$ is norm non-expanding:
$\|P_V \theta\| \le \|\theta\|$. -/
lemma norm_starProjection_le {d : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖V.starProjection θ‖ ≤ ‖θ‖ := by
  by_cases h0 : V.starProjection θ = 0
  · simp [h0]
  · have hpos : 0 < ‖V.starProjection θ‖ := norm_pos_iff.mpr h0
    have h_inner : ⟪V.starProjection θ, V.starProjection θ⟫_ℝ = ⟪V.starProjection θ, θ⟫_ℝ :=
      inner_starProjection_of_mem (V.starProjection_apply_mem θ) θ
    have hsq : ‖V.starProjection θ‖ ^ 2 ≤ ‖V.starProjection θ‖ * ‖θ‖ := by
      calc ‖V.starProjection θ‖ ^ 2
        _ = ⟪V.starProjection θ, V.starProjection θ⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪V.starProjection θ, θ⟫_ℝ := h_inner
        _ ≤ ‖V.starProjection θ‖ * ‖θ‖ := real_inner_le_norm _ _
    rw [sq] at hsq; exact le_of_mul_le_mul_left hsq hpos

/-- For any subspace $V \subseteq \mathbb{R}^d$ containing the range of $A$, projecting the second
argument onto $V$ preserves `phaseRetrievalError`. -/
lemma phaseRetrievalError_starProjection_right {d m : ℕ}
    (A : Fin m → EuclideanSpace ℝ (Fin d))
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hV : ∀ t, A t ∈ V)
    (θ_star θ : EuclideanSpace ℝ (Fin d)) :
    phaseRetrievalError A θ_star (V.starProjection θ) = phaseRetrievalError A θ_star θ := by
  simp only [phaseRetrievalError_eq_sum_sq_sub]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [inner_starProjection_of_mem (hV t) θ]

/-- When $\mathrm{finrank}\, \mathbb{R}\, (\mathrm{span}(\mathrm{range}\, A)) = 0$, every vector
$A_t$ vanishes, so `phaseRetrievalError A θ_star θ = 0`. -/
lemma phaseRetrievalError_eq_zero_of_finrank_span_eq_zero {d m : ℕ}
    (A : Fin m → EuclideanSpace ℝ (Fin d))
    (hk0 : Module.finrank ℝ (Submodule.span ℝ (Set.range A)) = 0)
    (θ_star θ : EuclideanSpace ℝ (Fin d)) :
    phaseRetrievalError A θ_star θ = 0 := by
  have hbot : Submodule.span ℝ (Set.range A) = ⊥ := Submodule.finrank_eq_zero.mp hk0
  have hA0 : ∀ t : Fin m, A t = 0 := fun t ↦ by
    have hmem : A t ∈ Submodule.span ℝ (Set.range A) :=
      Submodule.subset_span (Set.mem_range_self t)
    rwa [hbot, Submodule.mem_bot] at hmem
  simp [phaseRetrievalError_def, hA0]

private lemma two_mul_sq_le_pow_thirty_three : ∀ k : ℕ, 2 * k ^ 2 ≤ 33 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := two_mul_sq_le_pow_thirty_three (k + 1)
    have hstep : 2 * (k + 2) ^ 2 ≤ 4 * (2 * (k + 1) ^ 2) := by
      calc 2 * (k + 2) ^ 2 = 2 * (k * k) + 8 * k + 8 := by ring
        _ ≤ 8 * (k * k) + 16 * k + 8 := by omega
        _ = 4 * (2 * (k + 1) ^ 2) := by ring
    calc 2 * (k + 2) ^ 2 ≤ 4 * (2 * (k + 1) ^ 2) := hstep
      _ ≤ 33 * 33 ^ (k + 1) := by omega
      _ = 33 ^ (k + 2) := by ring

private lemma pow_sixty_five_add_pow_thirty_three_le_pow_ninety_eight :
    ∀ {k : ℕ}, 0 < k → (65 : ℝ) ^ k + (33 : ℝ) ^ k ≤ (98 : ℝ) ^ k
  | 0, hk => (Nat.lt_irrefl 0 hk).elim
  | 1, _ => by norm_num
  | k + 2, _ => by
    have ih := pow_sixty_five_add_pow_thirty_three_le_pow_ninety_eight (Nat.succ_pos k)
    calc (65 : ℝ) ^ (k + 2) + (33 : ℝ) ^ (k + 2)
      _ = 65 * (65 : ℝ) ^ (k + 1) + 33 * (33 : ℝ) ^ (k + 1) := by ring
      _ ≤ 98 * (65 : ℝ) ^ (k + 1) + 98 * (33 : ℝ) ^ (k + 1) := by
        linarith [show (0 : ℝ) ≤ (65 : ℝ) ^ (k + 1) by positivity,
          show (0 : ℝ) ≤ (33 : ℝ) ^ (k + 1) by positivity]
      _ = 98 * ((65 : ℝ) ^ (k + 1) + (33 : ℝ) ^ (k + 1)) := by ring
      _ ≤ 98 * (98 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (98 : ℝ) ^ (k + 2) := by ring

/-- Volumetric union-bound budget inequality: for all $m \ge 1$ and $k \ge 1$,
$(1 + 64 m)^k + 2 k^2 \le (98 m)^k$. -/
lemma union_bound_budget_le_ninety_eight_mul_pow {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (1 + 64 * (m : ℝ)) ^ k + 2 * (k : ℝ) ^ 2 ≤ (98 * (m : ℝ)) ^ k := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h1 : (1 + 64 * (m : ℝ)) ^ k ≤ (65 * (m : ℝ)) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  have h2_nat : (2 * (k : ℝ) ^ 2) ≤ (33 : ℝ) ^ k := by
    exact_mod_cast two_mul_sq_le_pow_thirty_three k
  have h33 : (33 : ℝ) ^ k ≤ (33 : ℝ) ^ k * (m : ℝ) ^ k :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm1)
  calc (1 + 64 * (m : ℝ)) ^ k + 2 * (k : ℝ) ^ 2
    _ ≤ (65 * (m : ℝ)) ^ k + (33 : ℝ) ^ k * (m : ℝ) ^ k := add_le_add h1 (h2_nat.trans h33)
    _ = ((65 : ℝ) ^ k + (33 : ℝ) ^ k) * (m : ℝ) ^ k := by rw [mul_pow]; ring
    _ ≤ (98 : ℝ) ^ k * (m : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (pow_sixty_five_add_pow_thirty_three_le_pow_ninety_eight hk)
        (by positivity)
    _ = (98 * (m : ℝ)) ^ k := by rw [mul_pow]

/-- Lower bound $\log 98 \ge 4$. -/
lemma four_le_log_ninety_eight : (4 : ℝ) ≤ Real.log 98 := by
  have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hexp4 : Real.exp 4 ≤ 98 := by
    rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 4).trans (by norm_num)
  exact (Real.log_exp 4).symm.trans_le (Real.log_le_log (Real.exp_pos 4) hexp4)

/-- Orthonormal basis Parseval and Cauchy–Schwarz discretization bound on a $k$-dimensional
subspace $V \subseteq \mathbb{R}^d$ containing $(A_t)_{t=1}^m$: if $(e_i)_{i=1}^k$ is an
orthonormal basis of $V$, $A_t \in V \cap \mathbb{B}^d_1$, $u, \alpha \in V$ satisfy
$\|u\| \le 1$, $\|\alpha\| \le 1$, and $\|u - \alpha\| \le \varepsilon$, and the basis-pair noise
sums $Z_{i, j} = \sum_{t=1}^m \eta_t \langle A_t, e_i \rangle \langle A_t, e_j \rangle$ satisfy
$|Z_{i, j}| \le \sqrt{2 \sigma_{i, j}^2 L}$ where
$\sigma_{i, j}^2 = \sum_{t=1}^m \langle A_t, e_i \rangle^2 \langle A_t, e_j \rangle^2$, then
$$\left|\sum_{t=1}^m \eta_t \left(\langle A_t, u \rangle^2 - \langle A_t, \alpha
\rangle^2\right)\right| \le 2 \varepsilon \sqrt{2 m L}.$$ -/
lemma abs_sum_noise_sub_sq_le_of_orthonormalBasis {d m k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (e : OrthonormalBasis (Fin k) ℝ V)
    {A : Fin m → EuclideanSpace ℝ (Fin d)} (hAV : ∀ t, A t ∈ V)
    (hA : ∀ t, A t ∈ euclideanBall d 1) (η : Fin m → ℝ)
    {u α : V} (hu : ‖u‖ ≤ 1) (hα : ‖α‖ ≤ 1) {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hdist : ‖u - α‖ ≤ ε)
    (hZ : ∀ p : Fin k × Fin k,
      |∑ t : Fin m, η t * (⟪(⟨A t, hAV t⟩ : V), e p.1⟫_ℝ * ⟪(⟨A t, hAV t⟩ : V), e p.2⟫_ℝ)| ≤
        Real.sqrt (2 * (∑ t : Fin m,
          (⟪(⟨A t, hAV t⟩ : V), e p.1⟫_ℝ * ⟪(⟨A t, hAV t⟩ : V), e p.2⟫_ℝ) ^ 2) * L)) :
    |∑ t : Fin m, η t * (⟪A t, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 -
        ⟪A t, (α : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2)| ≤
      2 * ε * Real.sqrt (2 * (m : ℝ) * L) := by
  let aV : Fin m → V := fun t ↦ ⟨A t, hAV t⟩
  let d_u : V := u - α
  let s_u : V := u + α
  let c_vec : Fin k × Fin k → ℝ := fun p ↦ ⟪e p.1, d_u⟫_ℝ * ⟪e p.2, s_u⟫_ℝ
  let Z_vec : Fin k × Fin k → ℝ :=
    fun p ↦ ∑ t : Fin m, η t * (⟪aV t, e p.1⟫_ℝ * ⟪aV t, e p.2⟫_ℝ)
  have h_parseval_x : ∀ x : V, ∑ i : Fin k, ⟪e i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := fun x ↦ by
    have h := e.sum_inner_mul_inner x x
    rw [real_inner_self_eq_norm_sq] at h
    rw [← h]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_comm x (e i), sq]
  have h_parseval_a : ∀ t : Fin m, ∑ i : Fin k, ⟪aV t, e i⟫_ℝ ^ 2 ≤ 1 := fun t ↦ by
    have h := e.sum_inner_mul_inner (aV t) (aV t)
    have hsq : ∑ i : Fin k, ⟪aV t, e i⟫_ℝ ^ 2 = ‖A t‖ ^ 2 := by
      rw [← show ‖aV t‖ ^ 2 = ‖A t‖ ^ 2 from rfl, ← real_inner_self_eq_norm_sq, ← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_comm (e i) (aV t), sq]
    rw [hsq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (mem_euclideanBall_iff.mp (hA t)) 2).trans_eq
      (one_pow 2)
  have h_bilinear :
      (∑ t : Fin m, η t * (⟪A t, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 -
        ⟪A t, (α : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2)) =
        ∑ p : Fin k × Fin k, c_vec p * Z_vec p := by
    have hterm : ∀ t : Fin m,
        η t * (⟪A t, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 -
          ⟪A t, (α : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) =
          ∑ p : Fin k × Fin k, c_vec p * (η t * (⟪aV t, e p.1⟫_ℝ * ⟪aV t, e p.2⟫_ℝ)) := fun t ↦ by
      have hdiff : ⟪A t, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 -
          ⟪A t, (α : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 = ⟪aV t, d_u⟫_ℝ * ⟪aV t, s_u⟫_ℝ := by
        change ⟪aV t, u⟫_ℝ ^ 2 - ⟪aV t, α⟫_ℝ ^ 2 = ⟪aV t, u - α⟫_ℝ * ⟪aV t, u + α⟫_ℝ
        rw [inner_sub_right, inner_add_right]; ring
      rw [hdiff, ← e.sum_inner_mul_inner (aV t) d_u, ← e.sum_inner_mul_inner (aV t) s_u,
        Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [c_vec]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.mul_sum]
  have h_c_sq : ∑ p : Fin k × Fin k, c_vec p ^ 2 ≤ 4 * ε ^ 2 := by
    have hprod : (∑ p : Fin k × Fin k, c_vec p ^ 2) =
        (∑ i : Fin k, ⟪e i, d_u⟫_ℝ ^ 2) * (∑ j : Fin k, ⟪e j, s_u⟫_ℝ ^ 2) := by
      dsimp only [c_vec]; simp_rw [mul_pow]; rw [Fintype.sum_prod_type]; dsimp only
      rw [← Finset.sum_mul_sum]
    rw [hprod, h_parseval_x d_u, h_parseval_x s_u]
    have hdu : ‖d_u‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hsu_norm : ‖s_u‖ ≤ 2 :=
      (norm_add_le u α).trans ((add_le_add hu hα).trans_eq (by ring))
    have hsu : ‖s_u‖ ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) hsu_norm 2).trans_eq (by norm_num)
    nlinarith [sq_nonneg ‖d_u‖, sq_nonneg ‖s_u‖]
  have h_Z_sq : ∑ p : Fin k × Fin k, Z_vec p ^ 2 ≤ 2 * (m : ℝ) * L := by
    have h_p : ∀ p : Fin k × Fin k,
        Z_vec p ^ 2 ≤ 2 * (∑ t : Fin m, (⟪aV t, e p.1⟫_ℝ * ⟪aV t, e p.2⟫_ℝ) ^ 2) * L := fun p ↦ by
      calc Z_vec p ^ 2 = |Z_vec p| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (2 * (∑ t : Fin m, (⟪aV t, e p.1⟫_ℝ * ⟪aV t, e p.2⟫_ℝ) ^ 2) * L)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hZ p) 2
        _ = 2 * (∑ t : Fin m, (⟪aV t, e p.1⟫_ℝ * ⟪aV t, e p.2⟫_ℝ) ^ 2) * L :=
          Real.sq_sqrt (by positivity)
    have h_sum_sigma :
        (∑ p : Fin k × Fin k, ∑ t : Fin m, (⟪aV t, e p.1⟫_ℝ * ⟪aV t, e p.2⟫_ℝ) ^ 2) ≤ m := by
      rw [Finset.sum_comm]
      calc (∑ t : Fin m, ∑ p : Fin k × Fin k, (⟪aV t, e p.1⟫_ℝ * ⟪aV t, e p.2⟫_ℝ) ^ 2)
        _ = ∑ t : Fin m, (∑ i : Fin k, ⟪aV t, e i⟫_ℝ ^ 2) * (∑ j : Fin k, ⟪aV t, e j⟫_ℝ ^ 2) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp_rw [mul_pow]; rw [Fintype.sum_prod_type]; dsimp only; rw [← Finset.sum_mul_sum]
        _ ≤ ∑ _t : Fin m, (1 : ℝ) * 1 :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul (h_parseval_a t) (h_parseval_a t)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
        _ = (m : ℝ) := by simp
    calc ∑ p : Fin k × Fin k, Z_vec p ^ 2
      _ ≤ ∑ p : Fin k × Fin k,
            (2 * (∑ t : Fin m, (⟪aV t, e p.1⟫_ℝ * ⟪aV t, e p.2⟫_ℝ) ^ 2) * L) :=
        Finset.sum_le_sum fun p _ ↦ h_p p
      _ = 2 * (∑ p : Fin k × Fin k,
            ∑ t : Fin m, (⟪aV t, e p.1⟫_ℝ * ⟪aV t, e p.2⟫_ℝ) ^ 2) * L := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 2 * (m : ℝ) * L := by nlinarith
  have h_cs : (∑ p : Fin k × Fin k, c_vec p * Z_vec p) ^ 2 ≤
      (2 * ε * Real.sqrt (2 * (m : ℝ) * L)) ^ 2 := by
    calc (∑ p : Fin k × Fin k, c_vec p * Z_vec p) ^ 2
      _ ≤ (∑ p : Fin k × Fin k, c_vec p ^ 2) * (∑ p : Fin k × Fin k, Z_vec p ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c_vec Z_vec
      _ ≤ (4 * ε ^ 2) * (2 * (m : ℝ) * L) :=
        mul_le_mul h_c_sq h_Z_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (2 * ε * Real.sqrt (2 * (m : ℝ) * L)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [h_bilinear]
  exact abs_le.mpr (abs_le_of_sq_le_sq' h_cs (by positivity))

private lemma exists_set_encard_eq_externalCoveringNumber {X : Type*} [PseudoEMetricSpace X]
    {ε : ℝ≥0} {A : Set X} (h : Metric.externalCoveringNumber ε A ≠ ⊤) :
    ∃ C : Set X, C.Finite ∧ Metric.IsCover ε A C ∧
      C.encard = Metric.externalCoveringNumber ε A := by
  simp only [Metric.externalCoveringNumber, ne_eq, iInf_eq_top, Set.encard_eq_top_iff,
    not_forall, Set.not_infinite] at h
  obtain ⟨C', hC'_cover, hC'_fin⟩ := h
  have : Nonempty {s : Set X // Metric.IsCover ε A s} := ⟨C', hC'_cover⟩
  obtain ⟨C, hC⟩ :=
    ENat.exists_eq_iInf (fun C : {s : Set X // Metric.IsCover ε A s} ↦ (C : Set X).encard)
  refine ⟨C, ?_, C.2, ?_⟩
  · refine Set.encard_lt_top_iff.mp ?_
    simp only [hC, iInf_lt_top, Set.encard_lt_top_iff, Subtype.exists, exists_prop]
    exact ⟨C', hC'_cover, hC'_fin⟩
  · rw [hC]; simp_rw [iInf_subtype]; rfl

private noncomputable def ballProj {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖y‖ ≤ 1 then y else ‖y‖⁻¹ • y

private lemma ballProj_mem_euclideanBall {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ballProj y ∈ euclideanBall d 1 := by
  rw [mem_euclideanBall_iff, ballProj]
  split_ifs with hy
  · exact hy
  · have hy_pos : 0 < ‖y‖ := by linarith
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hy_pos.le, inv_mul_cancel₀ hy_pos.ne']

private lemma norm_sub_ballProj_le {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclideanBall d 1) :
    ‖x - ballProj y‖ ≤ ‖x - y‖ := by
  rw [ballProj]
  split_ifs with hy
  · exact le_rfl
  · push Not at hy
    have hy_pos : 0 < ‖y‖ := by linarith
    let u : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hy_pos.le, inv_mul_cancel₀ hy_pos.ne']
    have hx_norm : ‖x‖ ≤ 1 := mem_euclideanBall_iff.mp hx
    have h_inner_xu : ⟪x, u⟫_ℝ ≤ 1 :=
      (le_abs_self _).trans
        ((abs_real_inner_le_norm x u).trans (by rw [hu_norm, mul_one]; exact hx_norm))
    have h_inner_xy : ⟪x, y⟫_ℝ = ‖y‖ * ⟪x, u⟫_ℝ := by
      rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
    have hsq_le : ‖x - u‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, hu_norm, one_pow, h_inner_xy]
      have hfactor : (‖x‖ ^ 2 - 2 * (‖y‖ * ⟪x, u⟫_ℝ) + ‖y‖ ^ 2) -
          (‖x‖ ^ 2 - 2 * ⟪x, u⟫_ℝ + 1) =
          (‖y‖ - 1) * (‖y‖ + 1 - 2 * ⟪x, u⟫_ℝ) := by ring
      have hpos1 : 0 < ‖y‖ - 1 := sub_pos.mpr hy
      have hpos2 : 0 ≤ ‖y‖ + 1 - 2 * ⟪x, u⟫_ℝ := by linarith
      linarith [mul_nonneg hpos1.le hpos2]
    exact (abs_le_of_sq_le_sq' hsq_le (norm_nonneg (x - y))).2

private theorem phaseRetrievalError_union_bound_core {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d m : ℕ} (hm : 0 < m)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Θ ⊆ euclideanBall d 1)
    {A : Fin m → EuclideanSpace ℝ (Fin d)} (hA : ∀ t, A t ∈ euclideanBall d 1)
    (_hk : 0 < Module.finrank ℝ (Submodule.span ℝ (Set.range A)))
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ_star : θ_star ∈ Θ)
    {η X : Ω → Fin m → ℝ} (hη : IsIndepSubgaussianNoise μ m η)
    (hX : ∀ ω t, X ω t = ⟪A t, θ_star⟫_ℝ ^ 2 + η ω t)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin d)}
    (hLS : ∀ ω, IsLeastSquaresEstimator Θ A (X ω) (θ_hat ω))
    {C : Finset (EuclideanSpace ℝ (Fin d))}
    (hC_ball : ∀ α ∈ C, α ∈ euclideanBall d 1)
    (hC_cover : ∀ θ ∈ Θ, ∃ α ∈ C,
      ‖(Submodule.span ℝ (Set.range A)).starProjection θ -
        (Submodule.span ℝ (Set.range A)).starProjection α‖ ≤ 1 / (32 * (m : ℝ)))
    {L δ : ℝ} (hL4 : 4 ≤ L)
    (hbudget :
      ((C.card : ℝ) +
          2 * (Module.finrank ℝ (Submodule.span ℝ (Set.range A)) : ℝ) ^ 2) *
        Real.exp (-L) ≤ δ) :
    μ.real {ω | 9 * L ≤ phaseRetrievalError A θ_star (θ_hat ω)} ≤ δ := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range A)
  let k : ℕ := Module.finrank ℝ V
  have hfin : IsFiniteMeasure μ := (hη.1 ⟨0, hm⟩).isFiniteMeasure
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  let δ₀ : ℝ := Real.exp (-L)
  have hδ₀_pos : 0 < δ₀ := Real.exp_pos (-L)
  have hAV : ∀ t : Fin m, A t ∈ V := fun t ↦ Submodule.subset_span (Set.mem_range_self t)
  let e : OrthonormalBasis (Fin k) ℝ V := stdOrthonormalBasis ℝ V
  let aV : Fin m → V := fun t ↦ ⟨A t, hAV t⟩
  let w_net : EuclideanSpace ℝ (Fin d) → Fin m → ℝ := fun α t ↦
    ⟪A t, α - θ_star⟫_ℝ * ⟪A t, α + θ_star⟫_ℝ
  let w_pair : Fin k × Fin k → Fin m → ℝ := fun p t ↦ ⟪aV t, e p.1⟫_ℝ * ⟪aV t, e p.2⟫_ℝ
  let σ_sq : Fin k × Fin k → ℝ := fun p ↦ ∑ t : Fin m, (w_pair p t) ^ 2
  let Bad₁ : EuclideanSpace ℝ (Fin d) → Set Ω := fun α ↦
    {ω | Real.sqrt (2 * phaseRetrievalError A θ_star α * L) < ∑ t : Fin m, w_net α t * η ω t}
  let Bad₂ : Fin k × Fin k → Set Ω := fun p ↦
    {ω | Real.sqrt (2 * σ_sq p * L) < |∑ t : Fin m, w_pair p t * η ω t|}
  have hsub : {ω | 9 * L ≤ phaseRetrievalError A θ_star (θ_hat ω)} ⊆
      (⋃ α ∈ C, Bad₁ α) ∪ (⋃ p ∈ (Finset.univ : Finset (Fin k × Fin k)), Bad₂ p) := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and,
      not_or, not_exists, not_and, Bad₁, Bad₂, Set.mem_ofPred_eq, not_lt] at hnot
    obtain ⟨hgood₁, hgood₂⟩ := hnot
    obtain ⟨α, hα_mem, hα_dist⟩ := hC_cover (θ_hat ω) (hLS ω).1
    let u_hat : V := ⟨V.starProjection (θ_hat ω), V.starProjection_apply_mem (θ_hat ω)⟩
    let αV : V := ⟨V.starProjection α, V.starProjection_apply_mem α⟩
    have hu_hat_norm : ‖u_hat‖ ≤ 1 :=
      (norm_starProjection_le V (θ_hat ω)).trans (mem_euclideanBall_iff.mp (hΘ (hLS ω).1))
    have hαV_norm : ‖αV‖ ≤ 1 :=
      (norm_starProjection_le V α).trans (mem_euclideanBall_iff.mp (hC_ball α hα_mem))
    have hu_hat_ball : (u_hat : EuclideanSpace ℝ (Fin d)) ∈ euclideanBall d 1 :=
      mem_euclideanBall_iff.mpr hu_hat_norm
    have hdist_V : ‖u_hat - αV‖ ≤ 1 / (32 * (m : ℝ)) := hα_dist
    have hdist_coe : ‖(αV : EuclideanSpace ℝ (Fin d)) - (u_hat : EuclideanSpace ℝ (Fin d))‖ ≤
        1 / (32 * (m : ℝ)) := by
      change ‖αV - u_hat‖ ≤ 1 / (32 * (m : ℝ)); rw [norm_sub_rev]; exact hdist_V
    have h_err_eq : phaseRetrievalError A θ_star (θ_hat ω) =
        phaseRetrievalError A θ_star (u_hat : EuclideanSpace ℝ (Fin d)) :=
      (phaseRetrievalError_starProjection_right A hAV θ_star (θ_hat ω)).symm
    have h_err_α_eq : phaseRetrievalError A θ_star α =
        phaseRetrievalError A θ_star (αV : EuclideanSpace ℝ (Fin d)) :=
      (phaseRetrievalError_starProjection_right A hAV θ_star α).symm
    have h_basic : phaseRetrievalError A θ_star (θ_hat ω) ≤
        2 * ∑ t : Fin m, w_net α t * η ω t + 2 * ∑ t : Fin m, η ω t *
          (⟪A t, (u_hat : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 -
            ⟪A t, (αV : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) := by
      have hb := phaseRetrievalError_le_two_mul_sum_noise (hLS ω) hθ_star (hX ω)
      have h_rhs :
          (∑ t : Fin m, η ω t * (⟪A t, θ_hat ω - θ_star⟫_ℝ * ⟪A t, θ_hat ω + θ_star⟫_ℝ)) =
            (∑ t : Fin m, w_net α t * η ω t) + ∑ t : Fin m, η ω t *
              (⟪A t, (u_hat : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 -
                ⟪A t, (αV : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hproj₁ : ⟪A t, (u_hat : EuclideanSpace ℝ (Fin d))⟫_ℝ = ⟪A t, θ_hat ω⟫_ℝ :=
          inner_starProjection_of_mem (hAV t) (θ_hat ω)
        have hproj₂ : ⟪A t, (αV : EuclideanSpace ℝ (Fin d))⟫_ℝ = ⟪A t, α⟫_ℝ :=
          inner_starProjection_of_mem (hAV t) α
        dsimp only [w_net]
        rw [inner_sub_right, inner_add_right, inner_sub_right, inner_add_right, hproj₁, hproj₂]
        ring
      linarith
    have hpert : phaseRetrievalError A θ_star α ≤
        phaseRetrievalError A θ_star (θ_hat ω) + 1 := by
      rw [h_err_α_eq, h_err_eq]
      exact thm_conc_net_perturbation_sum hm hA (hΘ hθ_star) hu_hat_ball hdist_coe
    have h2_eq : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h_term1 : 2 * ∑ t : Fin m, w_net α t * η ω t ≤
        Real.sqrt ((8 + 8 * phaseRetrievalError A θ_star (θ_hat ω)) * L) := by
      calc 2 * ∑ t : Fin m, w_net α t * η ω t
        _ ≤ 2 * Real.sqrt (2 * phaseRetrievalError A θ_star α * L) :=
          mul_le_mul_of_nonneg_left (hgood₁ α hα_mem) zero_le_two
        _ = Real.sqrt (4 * (2 * phaseRetrievalError A θ_star α * L)) := by
          rw [h2_eq, ← Real.sqrt_mul (by norm_num)]
        _ ≤ Real.sqrt ((8 + 8 * phaseRetrievalError A θ_star (θ_hat ω)) * L) := by
          apply Real.sqrt_le_sqrt; nlinarith
    have h_term2_abs := abs_sum_noise_sub_sq_le_of_orthonormalBasis e hAV hA (η ω)
      (u := u_hat) (α := αV) (ε := 1 / (32 * (m : ℝ))) (L := L)
      hu_hat_norm hαV_norm (by positivity) (by linarith) hdist_V
      (fun p ↦ by simpa only [w_pair, σ_sq, mul_comm (η ω _)] using hgood₂ p)
    have h_term2 : 2 * ∑ t : Fin m, η ω t *
          (⟪A t, (u_hat : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 -
            ⟪A t, (αV : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) ≤ (1 / 5 : ℝ) * Real.sqrt L := by
      have h_le_abs := le_abs_self (∑ t : Fin m, η ω t *
        (⟪A t, (u_hat : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 -
          ⟪A t, (αV : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2))
      have hsq_le : (4 * (1 / (32 * (m : ℝ))) * Real.sqrt (2 * (m : ℝ) * L)) ^ 2 ≤
          ((1 / 5 : ℝ) * Real.sqrt L) ^ 2 := by
        calc (4 * (1 / (32 * (m : ℝ))) * Real.sqrt (2 * (m : ℝ) * L)) ^ 2
          _ = (1 / (64 * (m : ℝ) ^ 2)) * (2 * (m : ℝ) * L) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne']; ring
          _ = L / (32 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring
          _ ≤ L / 32 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
          _ ≤ (1 / 5 : ℝ) ^ 2 * (Real.sqrt L) ^ 2 := by
            rw [Real.sq_sqrt (by linarith)]; linarith
          _ = ((1 / 5 : ℝ) * Real.sqrt L) ^ 2 := by ring
      have h_coeff := (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
      linarith
    have h_S_le : phaseRetrievalError A θ_star (θ_hat ω) ≤
        Real.sqrt ((8 + 8 * phaseRetrievalError A θ_star (θ_hat ω)) * L) +
          (1 / 5 : ℝ) * Real.sqrt L := by linarith
    linarith [lt_nine_mul_of_le_sqrt_eight_add_eight_mul_add hL4 h_S_le]
  have hbound₁ : ∀ α ∈ C, μ.real (Bad₁ α) ≤ δ₀ := fun α _ ↦ by
    let c : ℝ≥0 := ∑ t : Fin m, NNReal.mk (w_net α t ^ 2) (sq_nonneg (w_net α t))
    have hc_coe : (c : ℝ) = phaseRetrievalError A θ_star α := by
      simp only [c, w_net, phaseRetrievalError_def, NNReal.coe_sum, NNReal.coe_mk, mul_pow]
    have hsubG := hη.hasSubgaussianMGF_weighted_sum (w_net α)
    rcases eq_zero_or_pos c with hc0 | hc_pos
    · have hS0 : phaseRetrievalError A θ_star α = 0 := by rw [← hc_coe, hc0, NNReal.coe_zero]
      have hnull : μ (Bad₁ α) = 0 := by
        have h0 : HasSubgaussianMGF (fun ω ↦ ∑ t : Fin m, w_net α t * η ω t) 0 μ := hc0 ▸ hsubG
        refine measure_mono_null (fun ω hω ↦ ?_) h0.measure_abs_pos_eq_zero_of_zero
        simp only [Bad₁, hS0, mul_zero, zero_mul, Real.sqrt_zero, Set.mem_ofPred_eq] at hω ⊢
        exact hω.trans_le (le_abs_self _)
      simp only [Measure.real, hnull, ENNReal.toReal_zero]; exact hδ₀_pos.le
    · have hS_pos : 0 < phaseRetrievalError A θ_star α := by rw [← hc_coe]; exact_mod_cast hc_pos
      have hsub_le : Bad₁ α ⊆
          {ω | Real.sqrt (2 * phaseRetrievalError A θ_star α * L) ≤
            ∑ t : Fin m, w_net α t * η ω t} := fun _ (hω : _ < _) ↦ hω.le
      calc μ.real (Bad₁ α)
        _ ≤ μ.real {ω |
              Real.sqrt (2 * phaseRetrievalError A θ_star α * L) ≤
                ∑ t : Fin m, w_net α t * η ω t} :=
          measureReal_mono hsub_le (measure_ne_top μ _)
        _ ≤ Real.exp (-(Real.sqrt (2 * phaseRetrievalError A θ_star α * L)) ^ 2 /
              (2 * (c : ℝ))) := hsubG.measure_ge_le_of_pos hc_pos (Real.sqrt_nonneg _)
        _ = δ₀ := by
          dsimp only [δ₀]; congr 1
          rw [Real.sq_sqrt (by positivity), hc_coe]; field_simp [hS_pos.ne']
  have hbound₂ : ∀ p ∈ (Finset.univ : Finset (Fin k × Fin k)),
      μ.real (Bad₂ p) ≤ 2 * δ₀ := fun p _ ↦ by
    let c : ℝ≥0 := ∑ t : Fin m, NNReal.mk (w_pair p t ^ 2) (sq_nonneg (w_pair p t))
    have hc_coe : (c : ℝ) = σ_sq p := by simp only [c, σ_sq, NNReal.coe_sum, NNReal.coe_mk]
    have hsubG := hη.hasSubgaussianMGF_weighted_sum (w_pair p)
    rcases eq_zero_or_pos c with hc0 | hc_pos
    · have hσ0 : σ_sq p = 0 := by rw [← hc_coe, hc0, NNReal.coe_zero]
      have hnull : μ (Bad₂ p) = 0 := by
        have h0 : HasSubgaussianMGF (fun ω ↦ ∑ t : Fin m, w_pair p t * η ω t) 0 μ := hc0 ▸ hsubG
        refine measure_mono_null (fun ω hω ↦ ?_) h0.measure_abs_pos_eq_zero_of_zero
        simp only [Bad₂, hσ0, mul_zero, zero_mul, Real.sqrt_zero, Set.mem_ofPred_eq] at hω ⊢
        exact hω
      simp only [Measure.real, hnull, ENNReal.toReal_zero]; positivity
    · have hσ_pos : 0 < σ_sq p := by rw [← hc_coe]; exact_mod_cast hc_pos
      have hsub_le : Bad₂ p ⊆
          {ω | Real.sqrt (2 * σ_sq p * L) ≤ |∑ t : Fin m, w_pair p t * η ω t|} :=
        fun _ (hω : _ < _) ↦ hω.le
      calc μ.real (Bad₂ p)
        _ ≤ μ.real {ω | Real.sqrt (2 * σ_sq p * L) ≤ |∑ t : Fin m, w_pair p t * η ω t|} :=
          measureReal_mono hsub_le (measure_ne_top μ _)
        _ ≤ 2 * Real.exp (-(Real.sqrt (2 * σ_sq p * L)) ^ 2 / (2 * (c : ℝ))) :=
          hsubG.measure_abs_ge_le hc_pos (Real.sqrt_nonneg _)
        _ = 2 * δ₀ := by
          dsimp only [δ₀]; congr 2
          rw [Real.sq_sqrt (by positivity), hc_coe]; field_simp [hσ_pos.ne']
  calc μ.real {ω | 9 * L ≤ phaseRetrievalError A θ_star (θ_hat ω)}
    _ ≤ μ.real ((⋃ α ∈ C, Bad₁ α) ∪ (⋃ p ∈ (Finset.univ : Finset (Fin k × Fin k)), Bad₂ p)) :=
      measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real (⋃ α ∈ C, Bad₁ α) +
          μ.real (⋃ p ∈ (Finset.univ : Finset (Fin k × Fin k)), Bad₂ p) :=
      measureReal_union_le _ _
    _ ≤ (∑ α ∈ C, μ.real (Bad₁ α)) +
          (∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)), μ.real (Bad₂ p)) :=
      add_le_add (measureReal_biUnion_finset_le C Bad₁)
        (measureReal_biUnion_finset_le Finset.univ Bad₂)
    _ ≤ (∑ _α ∈ C, δ₀) + (∑ _p ∈ (Finset.univ : Finset (Fin k × Fin k)), (2 * δ₀)) :=
      add_le_add (Finset.sum_le_sum hbound₁) (Finset.sum_le_sum hbound₂)
    _ = ((C.card : ℝ) + 2 * (k : ℝ) ^ 2) * Real.exp (-L) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, δ₀]; ring
    _ ≤ δ := hbudget

/-- Repaired continuous least-squares concentration bound (``, `rank-1.tex`
lines 791–840): for any constrained least-squares estimator
$\hat{\theta}(\omega) \in \arg\min_{\theta \in \Theta} \mathcal{L}(\theta)$ over
$\Theta \subseteq \mathbb{B}^d_1$ with $\theta_\star \in \Theta$, $m \ge 1$, design vectors
$A_t \in \mathbb{B}^d_1$, independent $1$-sub-Gaussian noise $\eta_t$, observations
$X_t = \langle A_t, \theta_\star \rangle^2 + \eta_t$,
$k = \dim(\mathrm{span}(A_1, \dots, A_m))$, and external covering number
$N = N_{1/(32m)}(\Theta)$, for every $\delta \in (0, 1)$,
$$\mu^{\mathrm{real}}\left\{\omega \;\middle|\;
9 \left(4 + \log\left(\frac{N + 2 k^2}{\delta}\right)\right) \le
\mathcal{E}(A; \theta_\star, \hat{\theta}(\omega))\right\} \le \delta.$$ -/
theorem thm_conc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d m : ℕ} (hm : 0 < m)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Θ ⊆ euclideanBall d 1)
    {A : Fin m → EuclideanSpace ℝ (Fin d)} (hA : ∀ t, A t ∈ euclideanBall d 1)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ_star : θ_star ∈ Θ)
    {η X : Ω → Fin m → ℝ} (hη : IsIndepSubgaussianNoise μ m η)
    (hX : ∀ ω t, X ω t = ⟪A t, θ_star⟫_ℝ ^ 2 + η ω t)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin d)}
    (hLS : ∀ ω, IsLeastSquaresEstimator Θ A (X ω) (θ_hat ω))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let k : ℕ := Module.finrank ℝ (Submodule.span ℝ (Set.range A))
    let N : ℕ :=
      (Metric.externalCoveringNumber ⟨1 / (32 * (m : ℝ)), by positivity⟩ Θ).toNat
    μ.real {ω | 9 * (4 + Real.log (((N : ℝ) + 2 * (k : ℝ) ^ 2) / δ)) ≤
      phaseRetrievalError A θ_star (θ_hat ω)} ≤ δ := by
  intro k N
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range A)
  let ε_nn : ℝ≥0 := ⟨1 / (32 * (m : ℝ)), by positivity⟩
  have hε_pos : (0 : ℝ) < (ε_nn : ℝ) := by change (0 : ℝ) < 1 / (32 * (m : ℝ)); positivity
  have hε_ne : ε_nn ≠ 0 := ne_of_gt (by exact_mod_cast hε_pos)
  have htb : TotallyBounded Θ := (isCompact_euclideanBall d 1).totallyBounded.subset hΘ
  obtain ⟨C₀_pre, _, hC₀_pre_fin, hC₀_pre_cov⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded hε_ne htb
  have h_cov_ne_top : Metric.externalCoveringNumber ε_nn Θ ≠ ⊤ :=
    (hC₀_pre_cov.externalCoveringNumber_le_encard.trans_lt
      (Set.encard_lt_top_iff.mpr hC₀_pre_fin)).ne
  obtain ⟨C₀, hC₀_fin, hC₀_cov, hC₀_card⟩ :=
    exists_set_encard_eq_externalCoveringNumber h_cov_ne_top
  let C₀fin : Finset (EuclideanSpace ℝ (Fin d)) := hC₀_fin.toFinset
  have hC₀_encard : (C₀fin.card : ℕ∞) = Metric.externalCoveringNumber ε_nn Θ := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hC₀_card]
  have hC₀_eq_N : C₀fin.card = N := by
    dsimp only [N]
    change C₀fin.card = (Metric.externalCoveringNumber ε_nn Θ).toNat
    rw [← hC₀_encard, ENat.toNat_natCast]
  have hN_pos_enat : 0 < Metric.externalCoveringNumber ε_nn Θ :=
    Metric.externalCoveringNumber_pos_iff.mpr ⟨θ_star, hθ_star⟩
  have hN_pos : 0 < N := by
    rw [← hC₀_eq_N]
    exact_mod_cast hC₀_encard.symm ▸ hN_pos_enat
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_pos
  let L : ℝ := 4 + Real.log (((N : ℝ) + 2 * (k : ℝ) ^ 2) / δ)
  have hratio_gt_one : 1 < ((N : ℝ) + 2 * (k : ℝ) ^ 2) / δ :=
    (one_lt_div hδ0).mpr (by nlinarith [sq_nonneg (k : ℝ)])
  have hlog_pos : 0 < Real.log (((N : ℝ) + 2 * (k : ℝ) ^ 2) / δ) := Real.log_pos hratio_gt_one
  have hL4 : 4 ≤ L := by dsimp only [L]; linarith
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · have hempty : {ω : Ω | 9 * L ≤ phaseRetrievalError A θ_star (θ_hat ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        phaseRetrievalError_eq_zero_of_finrank_span_eq_zero A hk0]
      linarith
    change μ.real {ω : Ω | 9 * L ≤ phaseRetrievalError A θ_star (θ_hat ω)} ≤ δ
    rw [hempty, measureReal_empty]
    exact hδ0.le
  · let C : Finset (EuclideanSpace ℝ (Fin d)) := C₀fin.image ballProj
    have hC_ball : ∀ α ∈ C, α ∈ euclideanBall d 1 := fun α hα ↦ by
      rw [Finset.mem_image] at hα
      obtain ⟨y, _, rfl⟩ := hα
      exact ballProj_mem_euclideanBall y
    have hC_cover : ∀ θ ∈ Θ, ∃ α ∈ C,
        ‖V.starProjection θ - V.starProjection α‖ ≤ 1 / (32 * (m : ℝ)) := fun θ hθ ↦ by
      obtain ⟨y, hy_mem, hy_dist⟩ := Metric.IsCover.exists_norm_sub_le hC₀_cov hθ
      have hy_fin : y ∈ C₀fin := (Set.Finite.mem_toFinset hC₀_fin).mpr hy_mem
      refine ⟨ballProj y, Finset.mem_image_of_mem ballProj hy_fin, ?_⟩
      calc ‖V.starProjection θ - V.starProjection (ballProj y)‖
        _ = ‖V.starProjection (θ - ballProj y)‖ := by rw [map_sub]
        _ ≤ ‖θ - ballProj y‖ := norm_starProjection_le V _
        _ ≤ ‖θ - y‖ := norm_sub_ballProj_le (hΘ hθ)
        _ ≤ (ε_nn : ℝ) := hy_dist
    have hC_card_le : (C.card : ℝ) ≤ (N : ℝ) := by
      have h1 : C.card ≤ C₀fin.card := Finset.card_image_le
      rw [hC₀_eq_N] at h1
      exact_mod_cast h1
    have hden_pos : 0 < (N : ℝ) + 2 * (k : ℝ) ^ 2 := by positivity
    have h_exp_L : Real.exp (-L) ≤ δ / ((N : ℝ) + 2 * (k : ℝ) ^ 2) := by
      dsimp only [L]
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _),
        Real.exp_log (div_pos hden_pos hδ0), inv_div]
      have hexp_le : Real.exp (-4 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      calc Real.exp (-4 : ℝ) * (δ / ((N : ℝ) + 2 * (k : ℝ) ^ 2))
        _ ≤ 1 * (δ / ((N : ℝ) + 2 * (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hexp_le (div_nonneg hδ0.le hden_pos.le)
        _ = δ / ((N : ℝ) + 2 * (k : ℝ) ^ 2) := one_mul _
    have hbudget : ((C.card : ℝ) + 2 * (k : ℝ) ^ 2) * Real.exp (-L) ≤ δ := by
      calc ((C.card : ℝ) + 2 * (k : ℝ) ^ 2) * Real.exp (-L)
        _ ≤ ((N : ℝ) + 2 * (k : ℝ) ^ 2) * (δ / ((N : ℝ) + 2 * (k : ℝ) ^ 2)) :=
          mul_le_mul (by linarith) h_exp_L (Real.exp_pos _).le hden_pos.le
        _ = δ := mul_div_cancel₀ δ hden_pos.ne'
    exact phaseRetrievalError_union_bound_core hm hΘ hA hk hθ_star hη hX hLS
      hC_ball hC_cover hL4 hbudget

/-- High-probability subspace-dimension concentration bound (`` part (a),
`rank-1.tex` line 848): for any constrained least-squares estimator
$\hat{\theta}(\omega) \in \arg\min_{\theta \in \Theta} \mathcal{L}(\theta)$ over
$\Theta \subseteq \mathbb{B}^d_1$ with $\theta_\star \in \Theta$, design vectors
$A_t \in \mathbb{B}^d_1$, independent $1$-sub-Gaussian noise $\eta_t$, observations
$X_t = \langle A_t, \theta_\star \rangle^2 + \eta_t$, and
$k = \dim(\mathrm{span}(A_1, \dots, A_m))$, for every $\delta \in (0, 1)$,
$$\mu^{\mathrm{real}}\left\{\omega \;\middle|\;
9 \left(\log(1/\delta) + k \log(98 m)\right) \le
\mathcal{E}(A; \theta_\star, \hat{\theta}(\omega))\right\} \le \delta.$$ -/
theorem cor_conc_a {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d m : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Θ ⊆ euclideanBall d 1)
    {A : Fin m → EuclideanSpace ℝ (Fin d)} (hA : ∀ t, A t ∈ euclideanBall d 1)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ_star : θ_star ∈ Θ)
    {η X : Ω → Fin m → ℝ} (hη : IsIndepSubgaussianNoise μ m η)
    (hX : ∀ ω t, X ω t = ⟪A t, θ_star⟫_ℝ ^ 2 + η ω t)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin d)}
    (hLS : ∀ ω, IsLeastSquaresEstimator Θ A (X ω) (θ_hat ω))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let k : ℕ := Module.finrank ℝ (Submodule.span ℝ (Set.range A))
    μ.real {ω | 9 * (Real.log (1 / δ) + (k : ℝ) * Real.log (98 * (m : ℝ))) ≤
      phaseRetrievalError A θ_star (θ_hat ω)} ≤ δ := by
  intro k
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range A)
  have hlog_inv_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hk0 : k = 0 := by
      dsimp only [k]; rw [Set.range_eq_empty A, Submodule.span_empty, finrank_bot]
    have hempty : {ω : Ω | 9 * (Real.log (1 / δ) + (k : ℝ) * Real.log (98 * ((0 : ℕ) : ℝ))) ≤
        phaseRetrievalError A θ_star (θ_hat ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hk0,
        Nat.cast_zero, zero_mul, add_zero, phaseRetrievalError_def, Finset.univ_eq_empty,
        Finset.sum_empty]
      positivity
    rw [hempty, measureReal_empty]; exact hδ0.le
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · have hempty : {ω : Ω | 9 * (Real.log (1 / δ) + (k : ℝ) * Real.log (98 * (m : ℝ))) ≤
        phaseRetrievalError A θ_star (θ_hat ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hk0,
        Nat.cast_zero, zero_mul, add_zero,
        phaseRetrievalError_eq_zero_of_finrank_span_eq_zero A hk0]
      positivity
    rw [hempty, measureReal_empty]; exact hδ0.le
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    let L : ℝ := Real.log (1 / δ) + (k : ℝ) * Real.log (98 * (m : ℝ))
    let δ₀ : ℝ := δ / (98 * (m : ℝ)) ^ k
    have h98m_pos : 0 < 98 * (m : ℝ) := by positivity
    have hδ₀_pos : 0 < δ₀ := div_pos hδ0 (pow_pos h98m_pos k)
    have h_exp_neg_L : Real.exp (-L) = δ₀ := by
      dsimp only [L, δ₀]
      rw [neg_add, Real.exp_add, ← Real.log_pow, Real.exp_neg, Real.exp_neg,
        Real.exp_log (one_div_pos.mpr hδ0), Real.exp_log (pow_pos h98m_pos k),
        one_div, inv_inv, div_eq_mul_inv]
    have hL_ge_four : 4 ≤ L := by
      have hlog98 : (4 : ℝ) ≤ Real.log (98 * (m : ℝ)) :=
        four_le_log_ninety_eight.trans (Real.log_le_log (by norm_num) (by linarith))
      dsimp only [L]; nlinarith
    let ε_nn : ℝ≥0 := ⟨1 / (32 * (m : ℝ)), by positivity⟩
    have hε_pos : (0 : ℝ) < (ε_nn : ℝ) := by change (0 : ℝ) < 1 / (32 * (m : ℝ)); positivity
    have hε_ne : ε_nn ≠ 0 := ne_of_gt (by exact_mod_cast hε_pos)
    obtain ⟨N, hNsub, hNcover, hNcard⟩ :=
      TauCeti.exists_finset_isCover_of_subset_closedBall
        (E := V) (x := (0 : V)) (r := 1) hε_ne subset_rfl
    have hN_card_le : (N.card : ℝ) ≤ (1 + 64 * (m : ℝ)) ^ k := by
      have h_ratio : (1 + 2 * (1 : ℝ≥0) / (ε_nn : ℝ)) = 1 + 64 * (m : ℝ) := by
        change 1 + 2 * (1 : ℝ) / (1 / (32 * (m : ℝ))) = 1 + 64 * (m : ℝ)
        field_simp [hm_pos.ne']; ring
      simpa only [h_ratio] using hNcard
    let C : Finset (EuclideanSpace ℝ (Fin d)) := N.image Subtype.val
    have hC_ball : ∀ α ∈ C, α ∈ euclideanBall d 1 := fun α hα ↦ by
      rw [Finset.mem_image] at hα
      obtain ⟨u, hu, rfl⟩ := hα
      rw [mem_euclideanBall_iff]
      simpa [Metric.mem_closedBall, dist_zero_right] using hNsub (Finset.mem_coe.mpr hu)
    have hC_cover : ∀ θ ∈ Θ, ∃ α ∈ C,
        ‖V.starProjection θ - V.starProjection α‖ ≤ 1 / (32 * (m : ℝ)) := fun θ hθ ↦ by
      let u : V := ⟨V.starProjection θ, V.starProjection_apply_mem θ⟩
      have hu_mem : u ∈ Metric.closedBall (0 : V) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_starProjection_le V θ).trans (mem_euclideanBall_iff.mp (hΘ hθ))
      obtain ⟨αV, hαV_mem_set, hαV_dist⟩ := Metric.IsCover.exists_norm_sub_le hNcover hu_mem
      have hαV_mem : αV ∈ N := Finset.mem_coe.mp hαV_mem_set
      refine ⟨(αV : EuclideanSpace ℝ (Fin d)), Finset.mem_image_of_mem Subtype.val hαV_mem, ?_⟩
      have hproj_α :
          V.starProjection (αV : EuclideanSpace ℝ (Fin d)) = (αV : EuclideanSpace ℝ (Fin d)) :=
        Submodule.starProjection_eq_self_iff.mpr αV.2
      rw [hproj_α]
      change ‖u - αV‖ ≤ (ε_nn : ℝ)
      exact hαV_dist
    have hC_card_le : (C.card : ℝ) ≤ (1 + 64 * (m : ℝ)) ^ k :=
      (by exact_mod_cast (Finset.card_image_le : C.card ≤ N.card) :
        (C.card : ℝ) ≤ N.card).trans hN_card_le
    have hbudget : ((C.card : ℝ) + 2 * (k : ℝ) ^ 2) * Real.exp (-L) ≤ δ := by
      have h98 := union_bound_budget_le_ninety_eight_mul_pow hm hk
      calc ((C.card : ℝ) + 2 * (k : ℝ) ^ 2) * Real.exp (-L)
        _ ≤ ((1 + 64 * (m : ℝ)) ^ k + 2 * (k : ℝ) ^ 2) * δ₀ := by
          rw [h_exp_neg_L]
          exact mul_le_mul_of_nonneg_right (by linarith) hδ₀_pos.le
        _ ≤ (98 * (m : ℝ)) ^ k * δ₀ := mul_le_mul_of_nonneg_right h98 hδ₀_pos.le
        _ = δ := mul_div_cancel₀ δ (pow_ne_zero k h98m_pos.ne')
    exact phaseRetrievalError_union_bound_core hm hΘ hA hk hθ_star hη hX hLS
      hC_ball hC_cover hL_ge_four hbudget

private lemma le_step_indicator_sum {h : ℝ} (hh : 0 < h) :
    ∀ (M : ℕ) {y : ℝ}, 0 ≤ y → y ≤ (M : ℝ) * h →
      y ≤ h + h * ∑ j ∈ Finset.range M, (if ((j + 1 : ℕ) : ℝ) * h ≤ y then (1 : ℝ) else 0)
  | 0, y, hy0, hyM => by
    simp only [Nat.cast_zero, zero_mul] at hyM
    simp [le_antisymm hyM hy0, hh.le]
  | M + 1, y, hy0, hyM => by
    rw [Finset.sum_range_succ, mul_add]
    by_cases hle : y ≤ (M : ℝ) * h
    · have ih := le_step_indicator_sum hh M hy0 hle
      have hlast : 0 ≤ h * (if ((M + 1 : ℕ) : ℝ) * h ≤ y then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      linarith
    · push Not at hle
      have h_all : ∀ j ∈ Finset.range M,
          (if ((j + 1 : ℕ) : ℝ) * h ≤ y then (1 : ℝ) else 0) = 1 := fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have hjM : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
        have hjh : ((j + 1 : ℕ) : ℝ) * h ≤ y :=
          (mul_le_mul_of_nonneg_right hjM hh.le).trans hle.le
        split_ifs; rfl
      rw [Finset.sum_congr rfl h_all, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hlast : 0 ≤ h * (if ((M + 1 : ℕ) : ℝ) * h ≤ y then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      push_cast at hyM; linarith

private lemma mul_sum_exp_neg_le_one (h : ℝ) (M : ℕ) :
    h * (∑ j ∈ Finset.range M, Real.exp (-(((j + 1 : ℕ) : ℝ) * h))) ≤ 1 := by
  have h_one_sub : h * Real.exp (-h) ≤ 1 - Real.exp (-h) := by
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp h) (Real.exp_pos (-h)).le
    rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
  have h_term : ∀ j : ℕ,
      h * Real.exp (-(((j + 1 : ℕ) : ℝ) * h)) ≤
        Real.exp (-((j : ℝ) * h)) - Real.exp (-(((j + 1 : ℕ) : ℝ) * h)) := fun j ↦ by
    calc h * Real.exp (-(((j + 1 : ℕ) : ℝ) * h))
      _ = Real.exp (-((j : ℝ) * h)) * (h * Real.exp (-h)) := by
        rw [show -(((j + 1 : ℕ) : ℝ) * h) = -((j : ℝ) * h) + (-h) by push_cast; ring,
          Real.exp_add]; ring
      _ ≤ Real.exp (-((j : ℝ) * h)) * (1 - Real.exp (-h)) :=
        mul_le_mul_of_nonneg_left h_one_sub (Real.exp_pos _).le
      _ = Real.exp (-((j : ℝ) * h)) - Real.exp (-(((j + 1 : ℕ) : ℝ) * h)) := by
        rw [show -(((j + 1 : ℕ) : ℝ) * h) = -((j : ℝ) * h) + (-h) by push_cast; ring,
          Real.exp_add]; ring
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range M, h * Real.exp (-(((j + 1 : ℕ) : ℝ) * h))
    _ ≤ ∑ j ∈ Finset.range M,
          (Real.exp (-((j : ℝ) * h)) - Real.exp (-(((j + 1 : ℕ) : ℝ) * h))) :=
      Finset.sum_le_sum fun j _ ↦ h_term j
    _ = Real.exp (-(((0 : ℕ) : ℝ) * h)) - Real.exp (-((M : ℝ) * h)) :=
      Finset.sum_range_sub' (fun j : ℕ ↦ Real.exp (-((j : ℝ) * h))) M
    _ = 1 - Real.exp (-((M : ℝ) * h)) := by simp
    _ ≤ 1 := by linarith [Real.exp_pos (-((M : ℝ) * h))]

/-- Bounded exponential-tail expectation lemma: if $Y : \Omega \to \mathbb{R}$ is an
almost-everywhere measurable random variable on a probability space satisfying $0 \le Y(\omega) \le
B$ everywhere (with $B : \mathbb{N}$) and $\mu^{\mathrm{real}}\{u \le Y\} \le \exp(-u)$ for every
$u > 0$, then $\mathbb{E}[Y] \le 1$. -/
lemma integral_le_one_of_le_nat_of_measureReal_ge_le_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_meas : AEMeasurable Y μ)
    (B : ℕ) (hY_nonneg : ∀ ω, 0 ≤ Y ω) (hY_le : ∀ ω, Y ω ≤ (B : ℝ))
    (htail : ∀ u : ℝ, 0 < u → μ.real {ω | u ≤ Y ω} ≤ Real.exp (-u)) :
    ∫ ω, Y ω ∂μ ≤ 1 := by
  have hY_int : Integrable Y μ := by
    refine Integrable.mono' (integrable_const (B : ℝ)) hY_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hY_nonneg ω)]; exact hY_le ω
  have h_approx : ∀ K : ℕ, ∫ ω, Y ω ∂μ ≤ 1 + 1 / ((K + 1 : ℕ) : ℝ) := fun K ↦ by
    let h : ℝ := 1 / ((K + 1 : ℕ) : ℝ)
    have hh : 0 < h := by dsimp only [h]; positivity
    let M : ℕ := B * (K + 1)
    have hMh : (M : ℝ) * h = (B : ℝ) := by dsimp only [M, h]; push_cast; field_simp
    let ind : ℕ → Ω → ℝ := fun j ω ↦ if ((j + 1 : ℕ) : ℝ) * h ≤ Y ω then (1 : ℝ) else 0
    have hind_int : ∀ j : ℕ, Integrable (ind j) μ := fun j ↦ by
      have hset : NullMeasurableSet {ω | ((j + 1 : ℕ) : ℝ) * h ≤ Y ω} μ :=
        hY_meas.nullMeasurable measurableSet_Ici
      have heq : ind j = Set.indicator {ω | ((j + 1 : ℕ) : ℝ) * h ≤ Y ω} (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [ind, Set.indicator]
      rw [heq]; exact (integrable_const (1 : ℝ)).indicator₀ hset
    have hind_integral : ∀ j : ℕ,
        ∫ ω, ind j ω ∂μ = μ.real {ω | ((j + 1 : ℕ) : ℝ) * h ≤ Y ω} := fun j ↦ by
      have hset : NullMeasurableSet {ω | ((j + 1 : ℕ) : ℝ) * h ≤ Y ω} μ :=
        hY_meas.nullMeasurable measurableSet_Ici
      have heq : ind j = Set.indicator {ω | ((j + 1 : ℕ) : ℝ) * h ≤ Y ω} (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [ind, Set.indicator]
      rw [heq, integral_indicator₀ hset, setIntegral_const, smul_eq_mul, mul_one]
    have hpt : ∀ ω, Y ω ≤ h + h * ∑ j ∈ Finset.range M, ind j ω := fun ω ↦
      le_step_indicator_sum hh M (hY_nonneg ω) (hMh.symm ▸ hY_le ω)
    have hrhs_int : Integrable (fun ω ↦ h + h * ∑ j ∈ Finset.range M, ind j ω) μ :=
      (integrable_const h).add
        ((integrable_finsetSum (Finset.range M) fun j _ ↦ hind_int j).const_mul h)
    calc ∫ ω, Y ω ∂μ
      _ ≤ ∫ ω, (h + h * ∑ j ∈ Finset.range M, ind j ω) ∂μ := integral_mono hY_int hrhs_int hpt
      _ = h + h * ∑ j ∈ Finset.range M, μ.real {ω | ((j + 1 : ℕ) : ℝ) * h ≤ Y ω} := by
        rw [integral_add (integrable_const h)
          ((integrable_finsetSum (Finset.range M) fun j _ ↦ hind_int j).const_mul h),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
          integral_finsetSum (Finset.range M) fun j _ ↦ hind_int j]
        simp_rw [hind_integral]
      _ ≤ h + h * ∑ j ∈ Finset.range M, Real.exp (-(((j + 1 : ℕ) : ℝ) * h)) := by
        gcongr with j _; exact htail (((j + 1 : ℕ) : ℝ) * h) (by positivity)
      _ ≤ h + 1 := add_le_add_right (mul_sum_exp_neg_le_one h M) h
      _ = 1 + 1 / ((K + 1 : ℕ) : ℝ) := by dsimp only [h]; ring
  by_contra! hgt
  let ε : ℝ := (∫ ω, Y ω ∂μ) - 1
  have hε : 0 < ε := sub_pos.mpr hgt
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hK1 : 1 / ε < ((K + 1 : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_succ_self K)
  have h_inv_lt : 1 / ((K + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity), mul_comm]; exact (div_lt_iff₀ hε).mp hK1
  linarith [h_approx K]

/-- Expectation subspace-dimension concentration bound (`` part (b), `rank-1.tex`
line 849): under the hypotheses of `cor_conc_a` on a probability space, for any almost-everywhere
measurable constrained least-squares estimator $\hat{\theta} : \Omega \to \mathbb{R}^d$,
$$\mathbb{E}\left[\sum_{t=1}^m \langle A_t, \hat{\theta} - \theta_\star \rangle^2
\langle A_t, \hat{\theta} + \theta_\star \rangle^2\right] \le
9 \left(1 + k \log(98 m)\right).$$ -/
theorem cor_conc_b {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Θ ⊆ euclideanBall d 1)
    {A : Fin m → EuclideanSpace ℝ (Fin d)} (hA : ∀ t, A t ∈ euclideanBall d 1)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ_star : θ_star ∈ Θ)
    {η X : Ω → Fin m → ℝ} (hη : IsIndepSubgaussianNoise μ m η)
    (hX : ∀ ω t, X ω t = ⟪A t, θ_star⟫_ℝ ^ 2 + η ω t)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin d)} (hθ_hat_meas : AEMeasurable θ_hat μ)
    (hLS : ∀ ω, IsLeastSquaresEstimator Θ A (X ω) (θ_hat ω)) :
    let k : ℕ := Module.finrank ℝ (Submodule.span ℝ (Set.range A))
    ∫ ω, phaseRetrievalError A θ_star (θ_hat ω) ∂μ ≤
      9 * (1 + (k : ℝ) * Real.log (98 * (m : ℝ))) := by
  intro k
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hk0 : k = 0 := by
      dsimp only [k]; rw [Set.range_eq_empty A, Submodule.span_empty, finrank_bot]
    simp [hk0, phaseRetrievalError_def]
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  let c₀ : ℝ := (k : ℝ) * Real.log (98 * (m : ℝ))
  let S : Ω → ℝ := fun ω ↦ phaseRetrievalError A θ_star (θ_hat ω)
  have hS_meas : AEMeasurable S μ := by
    refine Finset.aemeasurable_fun_sum Finset.univ fun t _ ↦ ?_
    have h1 : Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪A t, θ - θ_star⟫_ℝ ^ 2) :=
      ((continuous_const.inner (continuous_id.sub continuous_const)).pow 2).measurable
    have h2 : Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪A t, θ + θ_star⟫_ℝ ^ 2) :=
      ((continuous_const.inner (continuous_id.add continuous_const)).pow 2).measurable
    exact (h1.comp_aemeasurable hθ_hat_meas).mul (h2.comp_aemeasurable hθ_hat_meas)
  have hS_nonneg : ∀ ω, 0 ≤ S ω := fun ω ↦ phaseRetrievalError_nonneg A θ_star (θ_hat ω)
  have hS_le_m : ∀ ω, S ω ≤ (m : ℝ) := fun ω ↦
    phaseRetrievalError_le_card_of_mem_euclideanBall hA (hΘ hθ_star) (hΘ (hLS ω).1)
  let Y : Ω → ℝ := fun ω ↦ max 0 ((S ω - 9 * c₀) / 9)
  have hY_meas : AEMeasurable Y μ :=
    aemeasurable_const.sup ((hS_meas.sub_const (9 * c₀)).div_const 9)
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := fun _ ↦ le_max_left 0 _
  have hY_le_m : ∀ ω, Y ω ≤ (m : ℝ) := fun ω ↦ by
    have hlog98m_nonneg : 0 ≤ c₀ := mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by linarith))
    have h1 := hS_le_m ω
    exact max_le (Nat.cast_nonneg m) (by linarith)
  have hY_tail : ∀ u : ℝ, 0 < u → μ.real {ω | u ≤ Y ω} ≤ Real.exp (-u) := fun u hu ↦ by
    let δ : ℝ := Real.exp (-u)
    have hδ0 : 0 < δ := Real.exp_pos (-u)
    have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlog_inv : Real.log (1 / δ) = u := by
      dsimp only [δ]; rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
    have hsub : {ω | u ≤ Y ω} ⊆ {ω | 9 * (Real.log (1 / δ) + c₀) ≤ S ω} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Y] at hω ⊢
      rcases le_max_iff.mp hω with hu0 | hu_div <;> [linarith; (rw [hlog_inv]; linarith)]
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      (cor_conc_a hΘ hA hθ_star hη hX hLS hδ0 hδ1)
  have hY_int_le : ∫ ω, Y ω ∂μ ≤ 1 :=
    integral_le_one_of_le_nat_of_measureReal_ge_le_exp hY_meas m hY_nonneg hY_le_m hY_tail
  have hY_int : Integrable Y μ :=
    Integrable.mono' (integrable_const (m : ℝ)) hY_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (hY_nonneg ω)).trans_le (hY_le_m ω))
  have hS_int : Integrable S μ :=
    Integrable.mono' (integrable_const (m : ℝ)) hS_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (hS_nonneg ω)).trans_le (hS_le_m ω))
  have hS_le_Y : ∀ ω, S ω ≤ 9 * c₀ + 9 * Y ω := fun ω ↦ by
    have hle : (S ω - 9 * c₀) / 9 ≤ Y ω := le_max_right 0 _
    linarith
  calc ∫ ω, S ω ∂μ
    _ ≤ ∫ ω, (9 * c₀ + 9 * Y ω) ∂μ :=
      integral_mono hS_int ((integrable_const (9 * c₀)).add (hY_int.const_mul 9)) hS_le_Y
    _ = 9 * c₀ + 9 * ∫ ω, Y ω ∂μ := by
      rw [integral_add (integrable_const _) (hY_int.const_mul 9), integral_const,
        probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    _ ≤ 9 * c₀ + 9 * 1 := by gcongr
    _ = 9 * (1 + c₀) := by ring

/-- Combined subspace-dimension concentration bound (``, `rank-1.tex` lines
845–851): packages both the high-probability tail bound (a) and the expectation bound (b) for any
almost-everywhere measurable constrained least-squares estimator $\hat{\theta}$ over
$\Theta \subseteq \mathbb{B}^d_1$. -/
theorem cor_conc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Θ ⊆ euclideanBall d 1)
    {A : Fin m → EuclideanSpace ℝ (Fin d)} (hA : ∀ t, A t ∈ euclideanBall d 1)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ_star : θ_star ∈ Θ)
    {η X : Ω → Fin m → ℝ} (hη : IsIndepSubgaussianNoise μ m η)
    (hX : ∀ ω t, X ω t = ⟪A t, θ_star⟫_ℝ ^ 2 + η ω t)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin d)} (hθ_hat_meas : AEMeasurable θ_hat μ)
    (hLS : ∀ ω, IsLeastSquaresEstimator Θ A (X ω) (θ_hat ω)) :
    let k : ℕ := Module.finrank ℝ (Submodule.span ℝ (Set.range A))
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      μ.real {ω | 9 * (Real.log (1 / δ) + (k : ℝ) * Real.log (98 * (m : ℝ))) ≤
        phaseRetrievalError A θ_star (θ_hat ω)} ≤ δ) ∧
    ∫ ω, phaseRetrievalError A θ_star (θ_hat ω) ∂μ ≤
      9 * (1 + (k : ℝ) * Real.log (98 * (m : ℝ))) :=
  ⟨fun _ hδ ↦ cor_conc_a hΘ hA hθ_star hη hX hLS hδ.1 hδ.2,
    cor_conc_b hΘ hA hθ_star hη hX hθ_hat_meas hLS⟩

/-- Ambient-dimension specialization of `cor_conc_b` (used in Section 4, line 389, above
``): since $k = \dim(\mathrm{span}(A_1, \dots, A_m)) \le d$, for $m \ge 1$,
$$\mathbb{E}\left[\sum_{t=1}^m \langle A_t, \hat{\theta} - \theta_\star \rangle^2
\langle A_t, \hat{\theta} + \theta_\star \rangle^2\right] \le
9 \left(1 + d \log(98 m)\right).$$ -/
theorem cor_conc_b_ambient_dim {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Θ ⊆ euclideanBall d 1)
    {A : Fin m → EuclideanSpace ℝ (Fin d)} (hA : ∀ t, A t ∈ euclideanBall d 1)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ_star : θ_star ∈ Θ)
    {η X : Ω → Fin m → ℝ} (hη : IsIndepSubgaussianNoise μ m η)
    (hX : ∀ ω t, X ω t = ⟪A t, θ_star⟫_ℝ ^ 2 + η ω t)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin d)} (hθ_hat_meas : AEMeasurable θ_hat μ)
    (hLS : ∀ ω, IsLeastSquaresEstimator Θ A (X ω) (θ_hat ω)) :
    ∫ ω, phaseRetrievalError A θ_star (θ_hat ω) ∂μ ≤
      9 * (1 + (d : ℝ) * Real.log (98 * (m : ℝ))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [phaseRetrievalError_def]
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hk_le_d : (Module.finrank ℝ (Submodule.span ℝ (Set.range A)) : ℝ) ≤ (d : ℝ) := by
      have h1 := Submodule.finrank_le (Submodule.span ℝ (Set.range A))
      rw [finrank_euclideanSpace_fin] at h1; exact_mod_cast h1
    have hlog_nonneg : 0 ≤ Real.log (98 * (m : ℝ)) := Real.log_nonneg (by linarith)
    calc ∫ ω, phaseRetrievalError A θ_star (θ_hat ω) ∂μ
      _ ≤ 9 * (1 + (Module.finrank ℝ (Submodule.span ℝ (Set.range A)) : ℝ) *
            Real.log (98 * (m : ℝ))) :=
        cor_conc_b hΘ hA hθ_star hη hX hθ_hat_meas hLS
      _ ≤ 9 * (1 + (d : ℝ) * Real.log (98 * (m : ℝ))) := by gcongr

end Papers.arxiv_2106_01660
