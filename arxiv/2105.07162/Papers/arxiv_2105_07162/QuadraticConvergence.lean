module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Dachao Lin, Zhihua Zhang,
   Xiangyu Chang, "Explicit Superlinear Convergence Rates of The SR1 Algorithm",
   arXiv:2105.07162, https://arxiv.org/abs/2105.07162. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07162.QuadraticAlgorithm

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Section 3 (Part 2): Quadratic SR1 Superlinear Rates, Finite Termination, and Witnesses

Formalization of Theorems 1 and 3 and Corollary 2 of Haishan Ye, Dachao Lin, Zhihua Zhang, and
Xiangyu Chang, *Explicit Superlinear Convergence Rates of The SR1 Algorithm* (`arXiv:2105.07162v3`),
in Lean with standard axioms:

1. **Superlinear trace/conditioning bounds, zero-denominator termination, and finite-step
   termination (Theorem 1 & Corollary 2)**: repaired `1 ≤ k` superlinear bounds, `(k + 1)`-th
   iterate bounds, immediate minimizer termination when `u_kᵀ (G_k - A) u_k = 0`, sharp
   `(G₀ - A).rank + 1` termination, and `n`-step termination when `(G₀ - A).rank < n`.
2. **Log-determinant superlinear convergence rate (Theorem 3)**: explicit
   `O((exp((n/k) ln(L/μ)) - 1)^(k/2))` convergence bound.
3. **Non-diagonal `Fin 2` witnesses and boundary counterexamples**: intended-domain witness and
   concrete `Fin 2` counterexamples for the `k = 0` trace-factor boundary and full-rank `n`-step
   termination.

## Main declarations

- `Papers.arxiv_2105_07162.isMinOn_quadSR1IterFrom_succ_of_dotProduct_eq_zero`,
  `Papers.arxiv_2105_07162.quadGradNorm_quadSR1IterFrom_le_prod_trace`,
  `Papers.arxiv_2105_07162.quadGradNorm_quadSR1IterFrom_le_prod_cond`,
  `Papers.arxiv_2105_07162.exists_le_rank_add_one_isMinOn_quadSR1IterFrom`,
  `Papers.arxiv_2105_07162.exists_le_card_add_one_isMinOn_quadSR1IterFrom`,
  `Papers.arxiv_2105_07162.exists_le_card_add_one_isMinOn_quadSR1Iter`,
  `Papers.arxiv_2105_07162.exists_le_card_isMinOn_quadSR1Iter_tight`.
- `Papers.arxiv_2105_07162.quadGradNorm_quadSR1Iter_le_superlinear`,
  `Papers.arxiv_2105_07162.quadGradNorm_quadSR1Iter_le_superlinear_all`.
- `Papers.arxiv_2105_07162.quadSR1_nonDiag_fin_two_witness`,
  `Papers.arxiv_2105_07162.quadSR1_thm1_k_zero_counterexample`,
  `Papers.arxiv_2105_07162.quadSR1_cor2_n_step_counterexample`.

## Source correspondence

Read against `sr1.tex` (`arXiv:2105.07162v3`):

- Theorem 1 (``, ``, ``):
  `quadGradNorm_quadSR1IterFrom_le_prod_trace`, `quadGradNorm_quadSR1IterFrom_le_prod_cond`,
  `quadGradNorm_quadSR1IterFrom_succ_le_prod_trace`,
  `isMinOn_quadSR1IterFrom_succ_of_dotProduct_eq_zero`.
- Corollary 2 (``): `exists_le_rank_add_one_isMinOn_quadSR1IterFrom`,
  `exists_le_card_add_one_isMinOn_quadSR1IterFrom`,
  `exists_le_card_add_one_isMinOn_quadSR1Iter`,
  `exists_le_card_isMinOn_quadSR1IterFrom_of_rank_lt`,
  `exists_le_card_isMinOn_quadSR1Iter_tight`.
- Theorem 3 (``): `quadGradNorm_quadSR1Iter_le_superlinear`,
  `quadGradNorm_quadSR1Iter_le_superlinear_all`.

## Formalization notes

- In Theorem 1 (``, `sr1.tex` lines 631–643 of `arXiv:2105.07162v3`), equations
  `` and `` are stated for all `k ≥ 0`, whereas at `k = 0` the
  empty product evaluates to `1` and the bound reduces to
  `λ_f(x₀) ≤ (tr(G₀ - A) / μ) * λ_f(x₀)`, which fails whenever `0 < tr(G₀ - A) < μ` (including
  under Algorithm 1's initialization `G₀ = L • 1`; see `quadSR1_thm1_k_zero_counterexample`). The
  bounds hold verbatim for all `1 ≤ k` (`quadGradNorm_quadSR1IterFrom_le_prod_trace`,
  `quadGradNorm_quadSR1IterFrom_le_prod_cond`), and also hold for `λ_f(x_{k+1})` for all `k ≥ 0`
  (`quadGradNorm_quadSR1IterFrom_succ_le_prod_trace`). Also, the zero-denominator minimizer
  conclusion holds for all `k ≥ 0` (including `k = 0` and `k = 1`, without needing `k > 1` or
  minimality of `k`).
- In Corollary 2 (``, `sr1.tex` lines 706–722 of `arXiv:2105.07162v3`), when
  `G₀ - A` has full rank `n` (for example under Algorithm 1 with `G₀ = L • 1` and `L > λ_max(A)`),
  Algorithm 1 can take `n` positive-denominator steps so `G_n = A` and `x_{n+1}` is the minimizer
  while `x_n` is not (`quadSR1_cor2_n_step_counterexample`). The sharp worst-case bound is at most
  `(G₀ - A).rank + 1 ≤ n + 1` steps (`exists_le_rank_add_one_isMinOn_quadSR1IterFrom`), and at
  most `n` steps whenever `(G₀ - A).rank < n` (such as `L = λ_max(A)`).
-/

@[expose] public section

namespace Papers.arxiv_2105_07162

open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

private lemma posDef_one {ι : Type*} [Finite ι] [DecidableEq ι] : (1 : Matrix ι ι ℝ).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  rw [star_trivial, Matrix.one_mulVec]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma le_and_posDef_of_sandwich {ι : Type*} [Finite ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} {μ L : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAL : A ≤ L • (1 : Matrix ι ι ℝ)) :
    μ ≤ L ∧ 0 < L ∧ A.PosDef ∧ L • (1 : Matrix ι ι ℝ) ≤ conditionNumber μ L • A := by
  cases nonempty_fintype ι
  have hA : A.PosDef := posDef_of_le (posDef_one.smul hμ) hμA
  let i₀ : ι := Classical.arbitrary ι
  let e₀ : ι → ℝ := Pi.single i₀ 1
  have he₀ : e₀ ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ e₀) = 1 := by
    simp [e₀]
  have hμL : μ ≤ L := by
    have hq := Matrix.dotProduct_mulVec_le_of_loewner (hμA.trans hAL) e₀
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, he₀, mul_one] at hq
    exact hq
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hupper : L • (1 : Matrix ι ι ℝ) ≤ conditionNumber μ L • A := by
    have hscaled := smul_le_smul_of_nonneg_left hμA (div_nonneg hL.le hμ.le)
    rwa [smul_smul, div_mul_cancel₀ L hμ.ne', ← conditionNumber_def] at hscaled
  exact ⟨hμL, hL, hA, hupper⟩

/-! ### 5. Trace-Potential Superlinear Convergence and Finite-Step Termination -/

section TraceSuperlinearAndFiniteStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Immediate global minimizer termination upon a zero SR1 denominator: for any `k : ℕ`, if
`A.PosDef`, `A ≤ G₀`, and `u_kᵀ (G_k - A) u_k = 0`, then `x_{k+1}` minimizes `quadraticObj A b`
on `Set.univ`. -/
theorem isMinOn_quadSR1IterFrom_succ_of_dotProduct_eq_zero {A G₀ : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAG₀ : A ≤ G₀) {b x₀ : EuclideanSpace ℝ ι} {k : ℕ}
    (hz : (quadSR1DirFrom A b x₀ G₀ k).ofLp ⬝ᵥ
      ((quadSR1MatFrom A b x₀ G₀ k - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ k).ofLp) = 0) :
    IsMinOn (quadraticObj A b) Set.univ (quadSR1IterFrom A b x₀ G₀ (k + 1)) := by
  have h0 : (quadSR1MatFrom A b x₀ G₀ k - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ k).ofLp = 0 :=
    (dotProduct_sub_mulVec_eq_zero_iff (le_quadSR1MatFrom hAG₀ b x₀ k) _).mp hz
  rw [quadSR1MatFrom_sub_mulVec_dir hA hAG₀ b x₀ k, neg_eq_zero] at h0
  rw [isMinOn_quadraticObj_iff_gradient_eq_zero hA]
  exact WithLp.ofLp_injective 2 h0

/-- Specialization of `isMinOn_quadSR1IterFrom_succ_of_dotProduct_eq_zero` to `quadSR1Iter` under
`A ≤ L • 1`. -/
theorem isMinOn_quadSR1Iter_succ_of_dotProduct_eq_zero {A : Matrix ι ι ℝ} {L : ℝ}
    (hA : A.PosDef) (hAL : A ≤ L • (1 : Matrix ι ι ℝ)) {b x₀ : EuclideanSpace ℝ ι} {k : ℕ}
    (hz : (quadSR1Dir A b L x₀ k).ofLp ⬝ᵥ
      ((quadSR1Mat A b L x₀ k - A) *ᵥ (quadSR1Dir A b L x₀ k).ofLp) = 0) :
    IsMinOn (quadraticObj A b) Set.univ (quadSR1Iter A b L x₀ (k + 1)) :=
  isMinOn_quadSR1IterFrom_succ_of_dotProduct_eq_zero hA hAL hz

/-- Exact residual rank reduction along `m` active quadratic SR1 steps:
`(G_m - A).rank + m = (G₀ - A).rank`. -/
theorem rank_quadSR1MatFrom_sub_add {A G₀ : Matrix ι ι ℝ} (hAG₀ : A ≤ G₀)
    {b x₀ : EuclideanSpace ℝ ι} {m : ℕ}
    (hpos : ∀ i < m, 0 < (quadSR1DirFrom A b x₀ G₀ i).ofLp ⬝ᵥ
      ((quadSR1MatFrom A b x₀ G₀ i - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp)) :
    (quadSR1MatFrom A b x₀ G₀ m - A).rank + m = (G₀ - A).rank := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ihm := ih (fun i hi ↦ hpos i (Nat.lt_succ_of_lt hi))
    have hstep := rank_sub_eq_rank_sr1Update_sub_add_one
      (le_quadSR1MatFrom hAG₀ b x₀ m) (hpos m (Nat.lt_succ_self m))
    rw [← quadSR1MatFrom_succ] at hstep
    omega

/-- Dimension-relative residual rank bound `(G_m - A).rank ≤ Fintype.card ι - m` along `m` active
quadratic SR1 steps. -/
theorem rank_quadSR1MatFrom_sub_le_card_sub {A G₀ : Matrix ι ι ℝ} (hAG₀ : A ≤ G₀)
    {b x₀ : EuclideanSpace ℝ ι} {m : ℕ}
    (hpos : ∀ i < m, 0 < (quadSR1DirFrom A b x₀ G₀ i).ofLp ⬝ᵥ
      ((quadSR1MatFrom A b x₀ G₀ i - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp)) :
    (quadSR1MatFrom A b x₀ G₀ m - A).rank ≤ Fintype.card ι - m := by
  have hrank := rank_quadSR1MatFrom_sub_add hAG₀ hpos
  have hle := posSemidef_rank_le_card (Matrix.le_iff.mp hAG₀)
  omega

private lemma posSemidefCondNumber_congr {R₁ R₂ : Matrix ι ι ℝ} (h : R₁ = R₂)
    (hR₁ : R₁.PosSemidef) (hR₂ : R₂.PosSemidef) :
    posSemidefCondNumber R₁ hR₁ = posSemidefCondNumber R₂ hR₂ := by
  subst h; rfl

/-- Monotonicity of the nonzero spectral condition number along `quadSR1MatFrom`:
`κ(G_m - A) ≤ κ(G₀ - A)` for all `m : ℕ`. -/
theorem posSemidefCondNumber_quadSR1MatFrom_sub_le {A G₀ : Matrix ι ι ℝ} (hAG₀ : A ≤ G₀)
    (b x₀ : EuclideanSpace ℝ ι) (m : ℕ) :
    posSemidefCondNumber (quadSR1MatFrom A b x₀ G₀ m - A)
        (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ m)) ≤
      posSemidefCondNumber (G₀ - A) (Matrix.le_iff.mp hAG₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := posSemidefCondNumber_sr1Update_sub_le (le_quadSR1MatFrom hAG₀ b x₀ m)
      (quadSR1DirFrom A b x₀ G₀ m).ofLp
    have hcongr := posSemidefCondNumber_congr
      (congrArg (· - A) (quadSR1MatFrom_succ A b x₀ G₀ m))
      (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ (m + 1)))
      (Matrix.le_iff.mp (le_sr1Update (le_quadSR1MatFrom hAG₀ b x₀ m) _))
    exact (hcongr.trans_le hstep).trans ih

private lemma posSemidef_le_posSemidefMaxEig_smul_one {R : Matrix ι ι ℝ} (hR : R.PosSemidef) :
    R ≤ posSemidefMaxEig R hR • (1 : Matrix ι ι ℝ) := by
  let U : Matrix ι ι ℝ := hR.isHermitian.eigenvectorUnitary
  let d : ι → ℝ := hR.isHermitian.eigenvalues
  let c : ℝ := posSemidefMaxEig R hR
  have hUT : Uᵀ = star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU_starU : U * star U = 1 := Unitary.coe_mul_star_self hR.isHermitian.eigenvectorUnitary
  have hR_eq : U * Matrix.diagonal d * Uᵀ = R := by
    rw [hUT]
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      U, d] using hR.isHermitian.spectral_theorem.symm
  have hsmul_one : c • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hrhs_eq : U * Matrix.diagonal (fun _ ↦ c) * Uᵀ = c • (1 : Matrix ι ι ℝ) := by
    rw [← hsmul_one, hUT, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_starU]
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hdiag_le : Matrix.diagonal d ≤ Matrix.diagonal (fun _ ↦ c) := by
    rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro j
    have hdj : d j = hR.isHermitian.eigenvalues₀ (e.symm j) := by
      rw [← hR.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm j)]
      change hR.isHermitian.eigenvalues j = hR.isHermitian.eigenvalues (e (e.symm j))
      rw [Equiv.apply_symm_apply]
    rw [hdj, sub_nonneg]
    exact eigenvalues₀_le_posSemidefMaxEig hR (e.symm j)
  have hconj := Matrix.transpose_mul_mul_le_of_le hdiag_le Uᵀ
  rwa [Matrix.transpose_transpose, hR_eq, hrhs_eq] at hconj

private lemma le_one_add_posSemidefMaxEig_div_smul {A G : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAG : A ≤ G) :
    G ≤ (1 + posSemidefMaxEig (G - A) (Matrix.le_iff.mp hAG) / μ) • A := by
  let hR : (G - A).PosSemidef := Matrix.le_iff.mp hAG
  let c : ℝ := posSemidefMaxEig (G - A) hR
  have hc_nn : 0 ≤ c := posSemidefMaxEig_nonneg (G - A) hR
  have hR_le : G - A ≤ c • (1 : Matrix ι ι ℝ) := posSemidef_le_posSemidefMaxEig_smul_one hR
  have hcA : c • (1 : Matrix ι ι ℝ) ≤ (c / μ) • A := by
    have hscaled := smul_le_smul_of_nonneg_left hμA (div_nonneg hc_nn hμ.le)
    rwa [smul_smul, div_mul_cancel₀ c hμ.ne'] at hscaled
  have hGA : G - A ≤ (c / μ) • A := hR_le.trans hcA
  have hG_eq : G = A + (G - A) := by abel
  conv_lhs => rw [hG_eq]
  rw [add_smul, one_smul]
  exact add_le_add_right hGA A

private lemma posSemidefMaxEig_add_posSemidefMinNonzeroEig_le_trace {R : Matrix ι ι ℝ}
    (hR : R.PosSemidef) (hr : 2 ≤ R.rank) :
    posSemidefMaxEig R hR + posSemidefMinNonzeroEig R hR ≤ R.trace := by
  have hle_card : R.rank ≤ Fintype.card ι := posSemidef_rank_le_card hR
  have hcard : 0 < Fintype.card ι := lt_of_lt_of_le (by omega : 0 < R.rank) hle_card
  let f : Fin R.rank → ℝ := fun i ↦ hR.isHermitian.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 hle_card⟩
  let i₀ : Fin R.rank := ⟨0, by omega⟩
  let i₁ : Fin R.rank := ⟨R.rank - 1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have hval : (0 : ℕ) = R.rank - 1 := congrArg Fin.val h
    omega
  have hpair_le : f i₀ + f i₁ ≤ ∑ i : Fin R.rank, f i := by
    rw [← Finset.sum_pair hi₀₁]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ hR.eigenvalues₀_nonneg _
  have hmax : posSemidefMaxEig R hR = f i₀ := posSemidefMaxEig_eq_eigenvalues₀_zero hR hcard
  have hmin : posSemidefMinNonzeroEig R hR ≤ f i₁ :=
    posSemidefMinNonzeroEig_le_eigenvalues₀ hR ⟨R.rank - 1, lt_of_lt_of_le (by omega) hle_card⟩
      (by dsimp only; omega)
  rw [trace_eq_sum_rank_eigenvalues₀ R hR]
  linarith

private lemma trace_quadSR1MatFrom_sub_le_prod {A G₀ : Matrix ι ι ℝ} (hAG₀ : A ≤ G₀)
    {b x₀ : EuclideanSpace ℝ ι} {m : ℕ}
    (hpos : ∀ i < m, 0 < (quadSR1DirFrom A b x₀ G₀ i).ofLp ⬝ᵥ
      ((quadSR1MatFrom A b x₀ G₀ i - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp)) :
    (quadSR1MatFrom A b x₀ G₀ m - A).trace ≤
      (∏ j ∈ Finset.range m,
        (1 - posSemidefMinNonzeroEig (quadSR1MatFrom A b x₀ G₀ j - A)
            (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)) /
          ∑ i : Fin (Fintype.card ι - j),
            (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)).isHermitian.eigenvalues₀
              ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)) *
        (G₀ - A).trace := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ihm := ih (fun i hi ↦ hpos i (Nat.lt_succ_of_lt hi))
    have hAG_m := le_quadSR1MatFrom hAG₀ b x₀ m
    let hR_m : (quadSR1MatFrom A b x₀ G₀ m - A).PosSemidef := Matrix.le_iff.mp hAG_m
    have hm_pos := hpos m (Nat.lt_succ_self m)
    have hrank_le : (quadSR1MatFrom A b x₀ G₀ m - A).rank ≤ Fintype.card ι - m :=
      rank_quadSR1MatFrom_sub_le_card_sub hAG₀ (fun i hi ↦ hpos i (Nat.lt_succ_of_lt hi))
    have hsum_eq :
        (∑ i : Fin (Fintype.card ι - m),
          hR_m.isHermitian.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) =
        ∑ i : Fin (quadSR1MatFrom A b x₀ G₀ m - A).rank,
          hR_m.isHermitian.eigenvalues₀
            ⟨i.1, lt_of_lt_of_le i.2 (posSemidef_rank_le_card hR_m)⟩ := by
      rw [← trace_eq_sum_eigenvalues₀_of_rank_le hR_m hrank_le (Nat.sub_le _ _),
        trace_eq_sum_rank_eigenvalues₀ _ hR_m]
    have hstep := tracePotential_sr1Update_le hAG_m hm_pos
    rw [tracePotential_def, tracePotential_def, ← quadSR1MatFrom_succ, ← hsum_eq] at hstep
    have hr_pos : 0 < (quadSR1MatFrom A b x₀ G₀ m - A).rank :=
      rank_sub_pos_of_dotProduct_pos hm_pos
    have htr_pos : 0 < (quadSR1MatFrom A b x₀ G₀ m - A).trace :=
      lt_of_lt_of_le (posSemidefMinNonzeroEig_pos hR_m hr_pos)
        (posSemidefMinNonzeroEig_le_trace hR_m hr_pos)
    have hfac_nn : 0 ≤ 1 - posSemidefMinNonzeroEig (quadSR1MatFrom A b x₀ G₀ m - A) hR_m /
        ∑ i : Fin (Fintype.card ι - m),
          hR_m.isHermitian.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ := by
      rw [← trace_eq_sum_eigenvalues₀_of_rank_le hR_m hrank_le (Nat.sub_le _ _), sub_nonneg]
      exact (div_le_one htr_pos).mpr (posSemidefMinNonzeroEig_le_trace hR_m hr_pos)
    rw [Finset.prod_range_succ, mul_assoc, mul_left_comm]
    exact hstep.trans (mul_le_mul_of_nonneg_left ihm hfac_nn)

/-- Superlinear trace-potential bound for `x_{k+1}` valid for all `k : ℕ` (including `k = 0`) when
`0 < u_iᵀ (G_i - A) u_i` holds for all `i < k`. -/
theorem quadGradNorm_quadSR1IterFrom_succ_le_prod_trace {A G₀ : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAG₀ : A ≤ G₀)
    {b x₀ : EuclideanSpace ℝ ι} {k : ℕ}
    (hpos : ∀ i < k, 0 < (quadSR1DirFrom A b x₀ G₀ i).ofLp ⬝ᵥ
      ((quadSR1MatFrom A b x₀ G₀ i - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp)) :
    quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ (k + 1)) ≤
      (∏ j ∈ Finset.range k,
        (1 - posSemidefMinNonzeroEig (quadSR1MatFrom A b x₀ G₀ j - A)
            (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)) /
          ∑ i : Fin (Fintype.card ι - j),
            (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)).isHermitian.eigenvalues₀
              ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)) *
        ((G₀ - A).trace / μ) * quadGradNorm A b x₀ := by
  have hA : A.PosDef := posDef_of_le (posDef_one.smul hμ) hμA
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard0 | hcard
  · let _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    have hz : ∀ x : EuclideanSpace ℝ ι, quadGradNorm A b x = 0 := fun x ↦ by
      rw [quadGradNorm_def, Subsingleton.elim (gradient (quadraticObj A b) x).ofLp 0,
        matrixNorm_zero]
    simp [hz]
  · have hAG_k := le_quadSR1MatFrom hAG₀ b x₀ k
    let hR_k : (quadSR1MatFrom A b x₀ G₀ k - A).PosSemidef := Matrix.le_iff.mp hAG_k
    have hGk_upper := le_one_add_posSemidefMaxEig_div_smul hμ hμA hAG_k
    have hη : 1 ≤ 1 + posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ k - A) hR_k / μ :=
      le_add_of_nonneg_right (div_nonneg (posSemidefMaxEig_nonneg _ hR_k) hμ.le)
    have hstep := quadGradNorm_quadSR1IterFrom_succ_le_sub_one hA hAG₀ hGk_upper hη
    rw [add_sub_cancel_left] at hstep
    have hmax_le_tr : posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ k - A) hR_k ≤
        (quadSR1MatFrom A b x₀ G₀ k - A).trace := by
      rw [posSemidefMaxEig_eq_eigenvalues₀_zero hR_k hcard,
        trace_eq_sum_eigenvalues₀ _ hR_k]
      exact Finset.single_le_sum (fun i _ ↦ hR_k.eigenvalues₀_nonneg i)
        (Finset.mem_univ (⟨0, hcard⟩ : Fin (Fintype.card ι)))
    have htr_prod := trace_quadSR1MatFrom_sub_le_prod hAG₀ hpos
    have hx_le := quadGradNorm_quadSR1IterFrom_le_zero hA hAG₀ b x₀ k
    have hmax_div_le :
        posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ k - A) hR_k / μ ≤
          (∏ j ∈ Finset.range k,
            (1 - posSemidefMinNonzeroEig (quadSR1MatFrom A b x₀ G₀ j - A)
                (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)) /
              ∑ i : Fin (Fintype.card ι - j),
                (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)).isHermitian.eigenvalues₀
                  ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)) *
            ((G₀ - A).trace / μ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hmax_le_tr.trans htr_prod) hμ.le
    calc
      quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ (k + 1))
        ≤ (posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ k - A) hR_k / μ) *
            quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ k) := hstep
      _ ≤ (posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ k - A) hR_k / μ) *
            quadGradNorm A b x₀ :=
          mul_le_mul_of_nonneg_left hx_le (div_nonneg (posSemidefMaxEig_nonneg _ hR_k) hμ.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hmax_div_le (quadGradNorm_nonneg A b x₀)

/-- Explicit superlinear trace-potential convergence rate for `1 ≤ k` when
`0 < u_iᵀ (G_i - A) u_i` holds for `i = 0, …, k`. -/
theorem quadGradNorm_quadSR1IterFrom_le_prod_trace {A G₀ : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAG₀ : A ≤ G₀)
    {b x₀ : EuclideanSpace ℝ ι} {k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ i : Fin (k + 1),
      0 < (quadSR1DirFrom A b x₀ G₀ i).ofLp ⬝ᵥ
        ((quadSR1MatFrom A b x₀ G₀ i - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp)) :
    quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ k) ≤
      (∏ j ∈ Finset.range k,
        (1 - posSemidefMinNonzeroEig (quadSR1MatFrom A b x₀ G₀ j - A)
            (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)) /
          ∑ i : Fin (Fintype.card ι - j),
            (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)).isHermitian.eigenvalues₀
              ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)) *
        ((G₀ - A).trace / μ) * quadGradNorm A b x₀ := by
  have hA : A.PosDef := posDef_of_le (posDef_one.smul hμ) hμA
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hAG_m := le_quadSR1MatFrom hAG₀ b x₀ m
  let hR_m : (quadSR1MatFrom A b x₀ G₀ m - A).PosSemidef := Matrix.le_iff.mp hAG_m
  have hm_pos : 0 < (quadSR1DirFrom A b x₀ G₀ m).ofLp ⬝ᵥ
      ((quadSR1MatFrom A b x₀ G₀ m - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ m).ofLp) :=
    hpos ⟨m, by omega⟩
  have hm1_pos : 0 < (quadSR1DirFrom A b x₀ G₀ (m + 1)).ofLp ⬝ᵥ
      ((quadSR1MatFrom A b x₀ G₀ (m + 1) - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ (m + 1)).ofLp) :=
    hpos ⟨m + 1, by omega⟩
  have hr_m1 : 0 < (quadSR1MatFrom A b x₀ G₀ (m + 1) - A).rank :=
    rank_sub_pos_of_dotProduct_pos hm1_pos
  have hr_m_eq : (quadSR1MatFrom A b x₀ G₀ m - A).rank =
      (quadSR1MatFrom A b x₀ G₀ (m + 1) - A).rank + 1 := by
    simpa only [← quadSR1MatFrom_succ] using rank_sub_eq_rank_sr1Update_sub_add_one hAG_m hm_pos
  have hr_m_two : 2 ≤ (quadSR1MatFrom A b x₀ G₀ m - A).rank := by omega
  have hrank_le : (quadSR1MatFrom A b x₀ G₀ m - A).rank ≤ Fintype.card ι - m :=
    rank_quadSR1MatFrom_sub_le_card_sub hAG₀ (fun i hi ↦ hpos ⟨i, by omega⟩)
  have htr_eq : (quadSR1MatFrom A b x₀ G₀ m - A).trace =
      ∑ i : Fin (Fintype.card ι - m),
        hR_m.isHermitian.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ :=
    trace_eq_sum_eigenvalues₀_of_rank_le hR_m hrank_le (Nat.sub_le _ _)
  have htr_pos : 0 < (quadSR1MatFrom A b x₀ G₀ m - A).trace :=
    lt_of_lt_of_le (posSemidefMinNonzeroEig_pos hR_m (by omega))
      (posSemidefMinNonzeroEig_le_trace hR_m (by omega))
  have hmax_add_min := posSemidefMaxEig_add_posSemidefMinNonzeroEig_le_trace hR_m hr_m_two
  have hmax_le_fac :
      posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ m - A) hR_m ≤
        (1 - posSemidefMinNonzeroEig (quadSR1MatFrom A b x₀ G₀ m - A) hR_m /
          ∑ i : Fin (Fintype.card ι - m),
            hR_m.isHermitian.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) *
          (quadSR1MatFrom A b x₀ G₀ m - A).trace := by
    rw [← htr_eq, sub_mul, one_mul, div_mul_cancel₀ _ htr_pos.ne']
    linarith
  have hfac_nn : 0 ≤ 1 - posSemidefMinNonzeroEig (quadSR1MatFrom A b x₀ G₀ m - A) hR_m /
      ∑ i : Fin (Fintype.card ι - m),
        hR_m.isHermitian.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ := by
    rw [← htr_eq, sub_nonneg]
    exact (div_le_one htr_pos).mpr (posSemidefMinNonzeroEig_le_trace hR_m (by omega))
  have htr_prod := trace_quadSR1MatFrom_sub_le_prod hAG₀
    (m := m) (fun i hi ↦ hpos ⟨i, by omega⟩)
  have hmax_prod :
      posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ m - A) hR_m ≤
        (∏ j ∈ Finset.range (m + 1),
          (1 - posSemidefMinNonzeroEig (quadSR1MatFrom A b x₀ G₀ j - A)
              (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)) /
            ∑ i : Fin (Fintype.card ι - j),
              (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)).isHermitian.eigenvalues₀
                ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)) *
          (G₀ - A).trace := by
    rw [Finset.prod_range_succ, mul_assoc, mul_left_comm]
    exact hmax_le_fac.trans (mul_le_mul_of_nonneg_left htr_prod hfac_nn)
  have hGm_upper := le_one_add_posSemidefMaxEig_div_smul hμ hμA hAG_m
  have hη : 1 ≤ 1 + posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ m - A) hR_m / μ :=
    le_add_of_nonneg_right (div_nonneg (posSemidefMaxEig_nonneg _ hR_m) hμ.le)
  have hstep := quadGradNorm_quadSR1IterFrom_succ_le_sub_one hA hAG₀ hGm_upper hη
  rw [add_sub_cancel_left] at hstep
  have hx_le := quadGradNorm_quadSR1IterFrom_le_zero hA hAG₀ b x₀ m
  have hmax_div_le :
      posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ m - A) hR_m / μ ≤
        (∏ j ∈ Finset.range (m + 1),
          (1 - posSemidefMinNonzeroEig (quadSR1MatFrom A b x₀ G₀ j - A)
              (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)) /
            ∑ i : Fin (Fintype.card ι - j),
              (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)).isHermitian.eigenvalues₀
                ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)) *
          ((G₀ - A).trace / μ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmax_prod hμ.le
  calc
    quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ (m + 1))
      ≤ (posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ m - A) hR_m / μ) *
          quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ m) := hstep
    _ ≤ (posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ m - A) hR_m / μ) *
          quadGradNorm A b x₀ :=
        mul_le_mul_of_nonneg_left hx_le (div_nonneg (posSemidefMaxEig_nonneg _ hR_m) hμ.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right hmax_div_le (quadGradNorm_nonneg A b x₀)

private lemma finset_range_prod_le_prod {k : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ j < k, 0 ≤ f j) (hfg : ∀ j < k, f j ≤ g j) :
    (∏ j ∈ Finset.range k, f j) ≤ ∏ j ∈ Finset.range k, g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range k, f j :=
      Finset.prod_nonneg fun j hj ↦ hf j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    have hfk_nn : 0 ≤ f k := hf k (Nat.lt_succ_self k)
    exact (mul_le_mul_of_nonneg_right
      (ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hfg j (Nat.lt_succ_of_lt hj)))
      hfk_nn).trans
      (mul_le_mul_of_nonneg_left (hfg k (Nat.lt_succ_self k))
        (hprod_nn.trans (ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
          (fun j hj ↦ hfg j (Nat.lt_succ_of_lt hj)))))

private lemma prod_trace_factor_le_prod_cond {A G₀ : Matrix ι ι ℝ} (hAG₀ : A ≤ G₀)
    (b x₀ : EuclideanSpace ℝ ι) {k : ℕ} (hk : k ≤ Fintype.card ι)
    (hpos : ∀ i < k, 0 < (quadSR1DirFrom A b x₀ G₀ i).ofLp ⬝ᵥ
      ((quadSR1MatFrom A b x₀ G₀ i - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp)) :
    (∏ j ∈ Finset.range k,
      (1 - posSemidefMinNonzeroEig (quadSR1MatFrom A b x₀ G₀ j - A)
          (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)) /
        ∑ i : Fin (Fintype.card ι - j),
          (Matrix.le_iff.mp (le_quadSR1MatFrom hAG₀ b x₀ j)).isHermitian.eigenvalues₀
            ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)) ≤
    ∏ j ∈ Finset.range k,
      (1 - 1 / (((Fintype.card ι : ℝ) - (j : ℝ)) *
        posSemidefCondNumber (G₀ - A) (Matrix.le_iff.mp hAG₀))) := by
  let hR₀ : (G₀ - A).PosSemidef := Matrix.le_iff.mp hAG₀
  refine finset_range_prod_le_prod (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have hAG_j := le_quadSR1MatFrom hAG₀ b x₀ j
    let hR_j : (quadSR1MatFrom A b x₀ G₀ j - A).PosSemidef := Matrix.le_iff.mp hAG_j
    have hrank_le : (quadSR1MatFrom A b x₀ G₀ j - A).rank ≤ Fintype.card ι - j :=
      rank_quadSR1MatFrom_sub_le_card_sub hAG₀ (fun i hi ↦ hpos i (lt_trans hi hj))
    have hr_pos : 0 < (quadSR1MatFrom A b x₀ G₀ j - A).rank :=
      rank_sub_pos_of_dotProduct_pos (hpos j hj)
    have htr_pos : 0 < (quadSR1MatFrom A b x₀ G₀ j - A).trace :=
      lt_of_lt_of_le (posSemidefMinNonzeroEig_pos hR_j hr_pos)
        (posSemidefMinNonzeroEig_le_trace hR_j hr_pos)
    rw [← trace_eq_sum_eigenvalues₀_of_rank_le hR_j hrank_le (Nat.sub_le _ _), sub_nonneg]
    exact (div_le_one htr_pos).mpr (posSemidefMinNonzeroEig_le_trace hR_j hr_pos)
  · have hAG_j := le_quadSR1MatFrom hAG₀ b x₀ j
    let hR_j : (quadSR1MatFrom A b x₀ G₀ j - A).PosSemidef := Matrix.le_iff.mp hAG_j
    have hrank_le : (quadSR1MatFrom A b x₀ G₀ j - A).rank ≤ Fintype.card ι - j :=
      rank_quadSR1MatFrom_sub_le_card_sub hAG₀ (fun i hi ↦ hpos i (lt_trans hi hj))
    have hr_pos : 0 < (quadSR1MatFrom A b x₀ G₀ j - A).rank :=
      rank_sub_pos_of_dotProduct_pos (hpos j hj)
    have hj_le_card : j ≤ Fintype.card ι := by omega
    have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - (j : ℝ) := by
      rw [← Nat.cast_sub hj_le_card]
      exact Nat.cast_pos.mpr (by omega)
    have hmin_pos : 0 < posSemidefMinNonzeroEig (quadSR1MatFrom A b x₀ G₀ j - A) hR_j :=
      posSemidefMinNonzeroEig_pos hR_j hr_pos
    have hmax_pos : 0 < posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ j - A) hR_j :=
      lt_of_lt_of_le hmin_pos (posSemidefMinNonzeroEig_le_posSemidefMaxEig _ hR_j)
    have htr_pos : 0 < (quadSR1MatFrom A b x₀ G₀ j - A).trace :=
      lt_of_lt_of_le hmin_pos (posSemidefMinNonzeroEig_le_trace hR_j hr_pos)
    have htr_le : (quadSR1MatFrom A b x₀ G₀ j - A).trace ≤
        ((Fintype.card ι : ℝ) - (j : ℝ)) *
          posSemidefMaxEig (quadSR1MatFrom A b x₀ G₀ j - A) hR_j := by
      rw [← Nat.cast_sub hj_le_card]
      exact (trace_le_rank_mul_posSemidefMaxEig _ hR_j).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrank_le) hmax_pos.le)
    have hcond_pos : 0 < posSemidefCondNumber (quadSR1MatFrom A b x₀ G₀ j - A) hR_j :=
      lt_of_lt_of_le zero_lt_one (one_le_posSemidefCondNumber hR_j hr_pos)
    have hcond_le := posSemidefCondNumber_quadSR1MatFrom_sub_le hAG₀ b x₀ j
    have hdiv1 :
        1 / (((Fintype.card ι : ℝ) - (j : ℝ)) * posSemidefCondNumber (G₀ - A) hR₀) ≤
          1 / (((Fintype.card ι : ℝ) - (j : ℝ)) *
            posSemidefCondNumber (quadSR1MatFrom A b x₀ G₀ j - A) hR_j) :=
      one_div_le_one_div_of_le (mul_pos hd_pos hcond_pos)
        (mul_le_mul_of_nonneg_left hcond_le hd_pos.le)
    have hdiv2 :
        1 / (((Fintype.card ι : ℝ) - (j : ℝ)) *
            posSemidefCondNumber (quadSR1MatFrom A b x₀ G₀ j - A) hR_j) ≤
          posSemidefMinNonzeroEig (quadSR1MatFrom A b x₀ G₀ j - A) hR_j /
            (quadSR1MatFrom A b x₀ G₀ j - A).trace := by
      rw [posSemidefCondNumber_def, ← mul_div_assoc, one_div_div]
      exact div_le_div_of_nonneg_left hmin_pos.le htr_pos htr_le
    rw [← trace_eq_sum_eigenvalues₀_of_rank_le hR_j hrank_le (Nat.sub_le _ _)]
    linarith

/-- Explicit superlinear condition-number product bound for `x_{k+1}` valid for all
`k ≤ Fintype.card ι` (including `k = 0`) when `0 < u_iᵀ (G_i - A) u_i` holds for all `i < k`. -/
theorem quadGradNorm_quadSR1IterFrom_succ_le_prod_cond {A G₀ : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAG₀ : A ≤ G₀)
    {b x₀ : EuclideanSpace ℝ ι} {k : ℕ} (hk : k ≤ Fintype.card ι)
    (hpos : ∀ i < k, 0 < (quadSR1DirFrom A b x₀ G₀ i).ofLp ⬝ᵥ
      ((quadSR1MatFrom A b x₀ G₀ i - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp)) :
    quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ (k + 1)) ≤
      (∏ j ∈ Finset.range k,
        (1 - 1 / (((Fintype.card ι : ℝ) - (j : ℝ)) *
          posSemidefCondNumber (G₀ - A) (Matrix.le_iff.mp hAG₀)))) *
        ((G₀ - A).trace / μ) * quadGradNorm A b x₀ := by
  have hbase := quadGradNorm_quadSR1IterFrom_succ_le_prod_trace hμ hμA hAG₀ hpos
  let hR₀ : (G₀ - A).PosSemidef := Matrix.le_iff.mp hAG₀
  have hprod_le := prod_trace_factor_le_prod_cond hAG₀ b x₀ hk hpos
  have htr0_nn : 0 ≤ (G₀ - A).trace / μ := div_nonneg hR₀.trace_nonneg hμ.le
  refine hbase.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hprod_le (mul_nonneg htr0_nn (quadGradNorm_nonneg A b x₀))

/-- Explicit superlinear condition-number product bound for `1 ≤ k` when
`0 < u_iᵀ (G_i - A) u_i` holds for `i = 0, …, k`. -/
theorem quadGradNorm_quadSR1IterFrom_le_prod_cond {A G₀ : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAG₀ : A ≤ G₀)
    {b x₀ : EuclideanSpace ℝ ι} {k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ i : Fin (k + 1),
      0 < (quadSR1DirFrom A b x₀ G₀ i).ofLp ⬝ᵥ
        ((quadSR1MatFrom A b x₀ G₀ i - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp)) :
    quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ k) ≤
      (∏ j ∈ Finset.range k,
        (1 - 1 / (((Fintype.card ι : ℝ) - (j : ℝ)) *
          posSemidefCondNumber (G₀ - A) (Matrix.le_iff.mp hAG₀)))) *
        ((G₀ - A).trace / μ) * quadGradNorm A b x₀ := by
  have hbase := quadGradNorm_quadSR1IterFrom_le_prod_trace hμ hμA hAG₀ hk hpos
  let hR₀ : (G₀ - A).PosSemidef := Matrix.le_iff.mp hAG₀
  have hk_le_card : k ≤ Fintype.card ι := by
    have hrank_le : (quadSR1MatFrom A b x₀ G₀ k - A).rank ≤ Fintype.card ι - k :=
      rank_quadSR1MatFrom_sub_le_card_sub hAG₀ (fun i hi ↦ hpos ⟨i, by omega⟩)
    have hrk : 0 < (quadSR1MatFrom A b x₀ G₀ k - A).rank :=
      rank_sub_pos_of_dotProduct_pos (hpos ⟨k, by omega⟩)
    omega
  have hprod_le :=
    prod_trace_factor_le_prod_cond hAG₀ b x₀ hk_le_card (fun i hi ↦ hpos ⟨i, by omega⟩)
  have htr0_nn : 0 ≤ (G₀ - A).trace / μ := div_nonneg hR₀.trace_nonneg hμ.le
  refine hbase.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hprod_le (mul_nonneg htr0_nn (quadGradNorm_nonneg A b x₀))

/-- Specialization of `quadGradNorm_quadSR1IterFrom_le_prod_trace` to `quadSR1Iter` under
`A ≤ L • 1`. -/
theorem quadGradNorm_quadSR1Iter_le_prod_trace {A : Matrix ι ι ℝ} {μ L : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAL : A ≤ L • (1 : Matrix ι ι ℝ))
    {b x₀ : EuclideanSpace ℝ ι} {k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ i : Fin (k + 1),
      0 < (quadSR1Dir A b L x₀ i).ofLp ⬝ᵥ
        ((quadSR1Mat A b L x₀ i - A) *ᵥ (quadSR1Dir A b L x₀ i).ofLp)) :
    quadGradNorm A b (quadSR1Iter A b L x₀ k) ≤
      (∏ j ∈ Finset.range k,
        (1 - posSemidefMinNonzeroEig (quadSR1Mat A b L x₀ j - A)
            (Matrix.le_iff.mp (le_quadSR1MatFrom hAL b x₀ j)) /
          ∑ i : Fin (Fintype.card ι - j),
            (Matrix.le_iff.mp (le_quadSR1MatFrom hAL b x₀ j)).isHermitian.eigenvalues₀
              ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)) *
        ((L • (1 : Matrix ι ι ℝ) - A).trace / μ) * quadGradNorm A b x₀ :=
  quadGradNorm_quadSR1IterFrom_le_prod_trace hμ hμA hAL hk hpos

/-- Specialization of `quadGradNorm_quadSR1IterFrom_le_prod_cond` to `quadSR1Iter` under
`A ≤ L • 1`. -/
theorem quadGradNorm_quadSR1Iter_le_prod_cond {A : Matrix ι ι ℝ} {μ L : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAL : A ≤ L • (1 : Matrix ι ι ℝ))
    {b x₀ : EuclideanSpace ℝ ι} {k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ i : Fin (k + 1),
      0 < (quadSR1Dir A b L x₀ i).ofLp ⬝ᵥ
        ((quadSR1Mat A b L x₀ i - A) *ᵥ (quadSR1Dir A b L x₀ i).ofLp)) :
    quadGradNorm A b (quadSR1Iter A b L x₀ k) ≤
      (∏ j ∈ Finset.range k,
        (1 - 1 / (((Fintype.card ι : ℝ) - (j : ℝ)) *
          posSemidefCondNumber (L • (1 : Matrix ι ι ℝ) - A) (Matrix.le_iff.mp hAL)))) *
        ((L • (1 : Matrix ι ι ℝ) - A).trace / μ) * quadGradNorm A b x₀ :=
  quadGradNorm_quadSR1IterFrom_le_prod_cond hμ hμA hAL hk hpos

/-- Sharp finite-step termination in at most `(G₀ - A).rank + 1` steps: for any `A.PosDef` and
`A ≤ G₀`, `quadSR1IterFrom` reaches the global minimizer of `quadraticObj A b` within
`(G₀ - A).rank + 1` steps. -/
theorem exists_le_rank_add_one_isMinOn_quadSR1IterFrom {A G₀ : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAG₀ : A ≤ G₀) (b x₀ : EuclideanSpace ℝ ι) :
    ∃ k ≤ (G₀ - A).rank + 1,
      IsMinOn (quadraticObj A b) Set.univ (quadSR1IterFrom A b x₀ G₀ k) := by
  classical
  let r : ℕ := (G₀ - A).rank
  by_cases hall : ∀ j < r, 0 < (quadSR1DirFrom A b x₀ G₀ j).ofLp ⬝ᵥ
      ((quadSR1MatFrom A b x₀ G₀ j - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ j).ofLp)
  · have hr_zero : (quadSR1MatFrom A b x₀ G₀ r - A).rank = 0 := by
      have h := rank_quadSR1MatFrom_sub_add hAG₀ hall
      omega
    have hz : (quadSR1DirFrom A b x₀ G₀ r).ofLp ⬝ᵥ
        ((quadSR1MatFrom A b x₀ G₀ r - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ r).ofLp) = 0 := by
      have hAG_r := le_quadSR1MatFrom hAG₀ b x₀ r
      have hnn : 0 ≤ (quadSR1DirFrom A b x₀ G₀ r).ofLp ⬝ᵥ
          ((quadSR1MatFrom A b x₀ G₀ r - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ r).ofLp) :=
        (Matrix.le_iff.mp hAG_r).dotProduct_mulVec_nonneg _
      refine le_antisymm ?_ hnn
      by_contra! hpos_r
      have hr_pos := rank_sub_pos_of_dotProduct_pos hpos_r
      omega
    exact ⟨r + 1, le_rfl, isMinOn_quadSR1IterFrom_succ_of_dotProduct_eq_zero hA hAG₀ hz⟩
  · push Not at hall
    obtain ⟨j, hj_lt, hj_le⟩ := hall
    have hAG_j := le_quadSR1MatFrom hAG₀ b x₀ j
    have hnn : 0 ≤ (quadSR1DirFrom A b x₀ G₀ j).ofLp ⬝ᵥ
        ((quadSR1MatFrom A b x₀ G₀ j - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ j).ofLp) :=
      (Matrix.le_iff.mp hAG_j).dotProduct_mulVec_nonneg _
    have hz := le_antisymm hj_le hnn
    exact ⟨j + 1, by omega, isMinOn_quadSR1IterFrom_succ_of_dotProduct_eq_zero hA hAG₀ hz⟩

/-- Dimension-based worst-case finite termination (repaired Corollary 2): for any `A.PosDef` and
`A ≤ G₀`, `quadSR1IterFrom` reaches the global minimizer in at most `Fintype.card ι + 1` steps. -/
theorem exists_le_card_add_one_isMinOn_quadSR1IterFrom {A G₀ : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAG₀ : A ≤ G₀) (b x₀ : EuclideanSpace ℝ ι) :
    ∃ k ≤ Fintype.card ι + 1,
      IsMinOn (quadraticObj A b) Set.univ (quadSR1IterFrom A b x₀ G₀ k) := by
  obtain ⟨k, hk, hmin⟩ := exists_le_rank_add_one_isMinOn_quadSR1IterFrom hA hAG₀ b x₀
  exact ⟨k, hk.trans (Nat.add_le_add_right (posSemidef_rank_le_card (Matrix.le_iff.mp hAG₀)) 1),
    hmin⟩

/-- Algorithm 1 (`G₀ = L • 1`) worst-case finite termination (repaired Corollary 2): when
`A.PosDef` and `A ≤ L • 1`, `quadSR1Iter` reaches the global minimizer in at most
`Fintype.card ι + 1` steps. -/
theorem exists_le_card_add_one_isMinOn_quadSR1Iter {A : Matrix ι ι ℝ} {L : ℝ}
    (hA : A.PosDef) (hAL : A ≤ L • (1 : Matrix ι ι ℝ)) (b x₀ : EuclideanSpace ℝ ι) :
    ∃ k ≤ Fintype.card ι + 1,
      IsMinOn (quadraticObj A b) Set.univ (quadSR1Iter A b L x₀ k) :=
  exists_le_card_add_one_isMinOn_quadSR1IterFrom hA hAL b x₀

/-- When `(G₀ - A).rank < Fintype.card ι`, `quadSR1IterFrom` reaches the global minimizer in at
most `Fintype.card ι` steps. -/
theorem exists_le_card_isMinOn_quadSR1IterFrom_of_rank_lt {A G₀ : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAG₀ : A ≤ G₀) (hrank : (G₀ - A).rank < Fintype.card ι)
    (b x₀ : EuclideanSpace ℝ ι) :
    ∃ k ≤ Fintype.card ι,
      IsMinOn (quadraticObj A b) Set.univ (quadSR1IterFrom A b x₀ G₀ k) := by
  obtain ⟨k, hk, hmin⟩ := exists_le_rank_add_one_isMinOn_quadSR1IterFrom hA hAG₀ b x₀
  exact ⟨k, hk.trans hrank, hmin⟩

/-- Under tight smoothness `L = posSemidefMaxEig A hA.posSemidef` on `[Nonempty ι]`, `A ≤ L • 1`,
`(L • 1 - A).rank < Fintype.card ι`, and `quadSR1Iter` finds the global minimizer in at most
`Fintype.card ι` steps. -/
theorem exists_le_card_isMinOn_quadSR1Iter_tight [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ ι) :
    let L : ℝ := posSemidefMaxEig A hA.posSemidef
    A ≤ L • (1 : Matrix ι ι ℝ) ∧
      (L • (1 : Matrix ι ι ℝ) - A).rank < Fintype.card ι ∧
      ∃ k ≤ Fintype.card ι, IsMinOn (quadraticObj A b) Set.univ (quadSR1Iter A b L x₀ k) := by
  intro L
  have hAL : A ≤ L • (1 : Matrix ι ι ℝ) := posSemidef_le_posSemidefMaxEig_smul_one hA.posSemidef
  have hrank : (L • (1 : Matrix ι ι ℝ) - A).rank < Fintype.card ι := by
    let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
    let d : ι → ℝ := hA.isHermitian.eigenvalues
    have hstarU_U : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    have hU_starU : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    have hA_eq : A = U * Matrix.diagonal d * star U := by
      simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
        U, d] using hA.isHermitian.spectral_theorem
    let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let j₀ : ι := e ⟨0, Fintype.card_pos⟩
    have hdj₀ : d j₀ = L := by
      dsimp only [L, d, j₀]
      rw [posSemidefMaxEig_eq_eigenvalues₀_zero hA.posSemidef Fintype.card_pos]
      exact hA.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩
    let v : ι → ℝ := U *ᵥ Pi.single j₀ 1
    have hv_ne : v ≠ 0 := by
      intro hv0
      dsimp only [v] at hv0
      have h1 : (star U * U) *ᵥ (Pi.single j₀ (1 : ℝ)) = 0 := by
        rw [← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
      rw [hstarU_U, Matrix.one_mulVec] at h1
      simpa using congrFun h1 j₀
    have hv_ker : v ∈ LinearMap.ker (L • (1 : Matrix ι ι ℝ) - A).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      have hAv : A *ᵥ v = L • v := by
        dsimp only [v]
        rw [hA_eq, ← Matrix.mulVec_mulVec (U *ᵥ Pi.single j₀ 1) (U * Matrix.diagonal d) (star U),
          Matrix.mulVec_mulVec (Pi.single j₀ 1) (star U) U, hstarU_U, Matrix.one_mulVec,
          ← Matrix.mulVec_mulVec (Pi.single j₀ 1) U (Matrix.diagonal d)]
        have hdiag : Matrix.diagonal d *ᵥ Pi.single j₀ (1 : ℝ) = L • Pi.single j₀ 1 := by
          ext i; rw [Matrix.mulVec_diagonal]; by_cases hij : i = j₀
          · subst hij; simp [hdj₀]
          · simp [hij]
        rw [hdiag, Matrix.mulVec_smul]
      rw [hAv, sub_self]
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (L • (1 : Matrix ι ι ℝ) - A).mulVecLin) :=
      Module.finrank_pos_iff.mpr
        ⟨⟨0, Submodule.zero_mem _⟩, ⟨v, hv_ker⟩, by simpa [Subtype.ext_iff] using hv_ne.symm⟩
    have hdim := LinearMap.finrank_range_add_finrank_ker (L • (1 : Matrix ι ι ℝ) - A).mulVecLin
    rw [Module.finrank_pi] at hdim
    change Module.finrank ℝ (LinearMap.range (L • (1 : Matrix ι ι ℝ) - A).mulVecLin) <
      Fintype.card ι
    omega
  exact ⟨hAL, hrank, exists_le_card_isMinOn_quadSR1IterFrom_of_rank_lt hA hAL hrank b x₀⟩

end TraceSuperlinearAndFiniteStep

/-! ### 6. Log-Determinant Superlinear Convergence Rate -/

section LogDetSuperlinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Initial condition-number scaling bound at `k = 0`:
`quadGradNorm A b (quadSR1Iter A b L x₀ 0) ≤ √(L / μ) * quadGradNorm A b x₀`. -/
theorem quadGradNorm_quadSR1Iter_zero_le_sqrt_cond [Nonempty ι] {A : Matrix ι ι ℝ} {μ L : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAL : A ≤ L • (1 : Matrix ι ι ℝ))
    (b x₀ : EuclideanSpace ℝ ι) :
    quadGradNorm A b (quadSR1Iter A b L x₀ 0) ≤
      Real.sqrt (conditionNumber μ L) * quadGradNorm A b x₀ := by
  obtain ⟨hμL, _, _, _⟩ := le_and_posDef_of_sandwich hμ hμA hAL
  have h1 : 1 ≤ Real.sqrt (conditionNumber μ L) :=
    Real.one_le_sqrt.mpr (one_le_conditionNumber hμ hμL)
  simpa [quadSR1Iter_def] using
    mul_le_mul_of_nonneg_right h1 (quadGradNorm_nonneg A b x₀)

/-- Explicit log-determinant superlinear convergence bound for `1 ≤ k`:
`quadGradNorm A b x_k ≤ (exp((n / k) * ln(L / μ)) - 1) ^ (k / 2) * √(L / μ) * quadGradNorm A b x₀`.
-/
theorem quadGradNorm_quadSR1Iter_le_superlinear [Nonempty ι] {A : Matrix ι ι ℝ} {μ L : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAL : A ≤ L • (1 : Matrix ι ι ℝ))
    (b x₀ : EuclideanSpace ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    quadGradNorm A b (quadSR1Iter A b L x₀ k) ≤
      (Real.exp ((Fintype.card ι : ℝ) / (k : ℝ) * Real.log (conditionNumber μ L)) - 1) ^
          ((k : ℝ) / 2) *
        Real.sqrt (conditionNumber μ L) * quadGradNorm A b x₀ := by
  obtain ⟨hμL, hL, hA, hG₀_upper⟩ := le_and_posDef_of_sandwich hμ hμA hAL
  have hκ_pos : 0 < conditionNumber μ L := conditionNumber_pos hμ hL
  let g : ℕ → ℝ := fun i ↦ matrixNorm (quadSR1Mat A b L x₀ i)⁻¹
    (gradient (quadraticObj A b) (quadSR1Iter A b L x₀ i)).ofLp
  have hAG_i : ∀ i : ℕ, A ≤ quadSR1Mat A b L x₀ i := fun i ↦ le_quadSR1MatFrom hAL b x₀ i
  have hG_i : ∀ i : ℕ, (quadSR1Mat A b L x₀ i).PosDef := fun i ↦ posDef_of_le hA (hAG_i i)
  have hg_nn : ∀ i ≤ k, 0 ≤ g i := fun i _ ↦ matrixNorm_nonneg _ _
  have hg_zero : ∀ i < k, g i = 0 → g (i + 1) = 0 := by
    intro i _ hgi0
    have hgrad0 : (gradient (quadraticObj A b) (quadSR1Iter A b L x₀ i)).ofLp = 0 :=
      (matrixNorm_eq_zero_iff (hG_i i).inv _).mp hgi0
    have hx_eq : quadSR1Iter A b L x₀ (i + 1) = quadSR1Iter A b L x₀ i := by
      rw [quadSR1Iter_def, quadSR1IterFrom_succ A b x₀ (L • 1) i, ← quadSR1Iter_def, hgrad0,
        Matrix.mulVec_zero, WithLp.toLp_zero, sub_zero]
    dsimp only [g]
    rw [hx_eq, hgrad0, matrixNorm_zero]
  have hstep_log : ∀ i : ℕ,
      Real.log (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2)) ≤
        logDetPotential A (quadSR1Mat A b L x₀ i) -
          logDetPotential A (quadSR1Mat A b L x₀ (i + 1)) := by
    intro i
    let Gi : Matrix ι ι ℝ := quadSR1Mat A b L x₀ i
    let ui : ι → ℝ := (quadSR1Dir A b L x₀ i).ofLp
    have hGi_succ : quadSR1Mat A b L x₀ (i + 1) = sr1Update A Gi ui := by
      simp [quadSR1Mat_def, quadSR1Dir_def, Gi, ui]
    have hgi_sq : g i ^ 2 = ui ⬝ᵥ (Gi *ᵥ ui) := by
      dsimp only [g]
      rw [sq_matrixNorm (hG_i i).inv.posSemidef]
      have hGu : Gi *ᵥ ui = -(gradient (quadraticObj A b) (quadSR1Iter A b L x₀ i)).ofLp :=
        quadSR1MatFrom_mulVec_dir hA hAL b x₀ i
      have hui : ui = -(Gi⁻¹ *ᵥ (gradient (quadraticObj A b) (quadSR1Iter A b L x₀ i)).ofLp) := by
        simp [ui, quadSR1Dir_def, quadSR1Iter_def, Gi, quadSR1Mat_def]
      rw [hGu, hui, neg_dotProduct_neg, dotProduct_comm]
    have hgi1_sq : g (i + 1) ^ 2 = ui ⬝ᵥ (((Gi - A) * (sr1Update A Gi ui)⁻¹ * (Gi - A)) *ᵥ ui) := by
      dsimp only [g]
      rw [sq_matrixNorm (hG_i (i + 1)).inv.posSemidef, hGi_succ]
      have hsub : (Gi - A) *ᵥ ui =
          -(gradient (quadraticObj A b) (quadSR1Iter A b L x₀ (i + 1))).ofLp :=
        quadSR1MatFrom_sub_mulVec_dir hA hAL b x₀ i
      have hgrad1 : (gradient (quadraticObj A b) (quadSR1Iter A b L x₀ (i + 1))).ofLp =
          -((Gi - A) *ᵥ ui) := by rw [hsub, neg_neg]
      have hR_symm : (Gi - A).IsSymm :=
        Matrix.isHermitian_iff_isSymm.mp (Matrix.le_iff.mp (hAG_i i)).isHermitian
      rw [hgrad1, Matrix.mulVec_neg, neg_dotProduct_neg, dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hR_symm.eq, dotProduct_comm, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    have hratio : 1 * (g (i + 1) ^ 2 / g i ^ 2) ≤ sr1Measure A Gi ui ^ 2 := by
      rw [one_mul, hgi1_sq, hgi_sq]
      exact div_le_sq_sr1Measure hA (hAG_i i) ui
    have hpos_arg : 0 < 1 + 1 * (g (i + 1) ^ 2 / g i ^ 2) := by positivity
    rw [hGi_succ, logDetPotential_sub_sr1Update hA (hAG_i i) ui]
    exact Real.log_le_log hpos_arg (by linarith)
  let B : ℝ := (Fintype.card ι : ℝ) * Real.log (conditionNumber μ L)
  have hsum : ∑ i ∈ Finset.range k, Real.log (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2)) ≤ B := by
    calc
      ∑ i ∈ Finset.range k, Real.log (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2))
        ≤ ∑ i ∈ Finset.range k,
            (logDetPotential A (quadSR1Mat A b L x₀ i) -
              logDetPotential A (quadSR1Mat A b L x₀ (i + 1))) :=
          Finset.sum_le_sum fun i _ ↦ hstep_log i
      _ = logDetPotential A (quadSR1Mat A b L x₀ 0) -
            logDetPotential A (quadSR1Mat A b L x₀ k) :=
          Finset.sum_range_sub' (fun i ↦ logDetPotential A (quadSR1Mat A b L x₀ i)) k
      _ ≤ logDetPotential A (quadSR1Mat A b L x₀ 0) :=
          sub_le_self _ (logDetPotential_nonneg hA (hAG_i k))
      _ ≤ B := logDetPotential_le_card_mul_log hA (hG_i 0) hκ_pos hG₀_upper
  have htele := telescoping_ratio_bound_of_one_le hg_nn hg_zero le_rfl hsum
  have hB_div : B / (k : ℝ) = (Fintype.card ι : ℝ) / (k : ℝ) * Real.log (conditionNumber μ L) :=
    mul_div_right_comm _ _ _
  rw [hB_div] at htele
  have hGk_upper : quadSR1Mat A b L x₀ k ≤ conditionNumber μ L • A :=
    (quadSR1Mat_sandwich_and_quadGradNorm_le hμ hμA hAL b x₀ k).2.1
  have hgk_rel : quadGradNorm A b (quadSR1Iter A b L x₀ k) ≤
      Real.sqrt (conditionNumber μ L) * g k :=
    matrixNorm_inv_le_of_le_smul (hG_i k) hκ_pos hGk_upper _
  have hG₀_inv_le : (L • (1 : Matrix ι ι ℝ))⁻¹ ≤ A⁻¹ := by
    have h1 := (inv_le_smul_inv_of_le_smul hA zero_lt_one (by simpa using hAL)).2
    rwa [one_smul] at h1
  have hg0_rel : g 0 ≤ quadGradNorm A b x₀ :=
    matrixNorm_le_matrixNorm_of_le hG₀_inv_le _
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp_nn : 0 ≤
      (Real.exp ((Fintype.card ι : ℝ) / (k : ℝ) * Real.log (conditionNumber μ L)) - 1) ^
        ((k : ℝ) / 2) := by
    have hlog_nn : 0 ≤ Real.log (conditionNumber μ L) :=
      Real.log_nonneg (one_le_conditionNumber hμ hμL)
    have harg_nn : 0 ≤ (Fintype.card ι : ℝ) / (k : ℝ) * Real.log (conditionNumber μ L) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hk_pos.le) hlog_nn
    exact Real.rpow_nonneg (sub_nonneg.mpr (Real.one_le_exp harg_nn)) _
  calc
    quadGradNorm A b (quadSR1Iter A b L x₀ k)
      ≤ Real.sqrt (conditionNumber μ L) * g k := hgk_rel
    _ ≤ Real.sqrt (conditionNumber μ L) *
          ((Real.exp ((Fintype.card ι : ℝ) / (k : ℝ) * Real.log (conditionNumber μ L)) - 1) ^
            ((k : ℝ) / 2) * g 0) :=
        mul_le_mul_of_nonneg_left htele (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (conditionNumber μ L) *
          ((Real.exp ((Fintype.card ι : ℝ) / (k : ℝ) * Real.log (conditionNumber μ L)) - 1) ^
            ((k : ℝ) / 2) * quadGradNorm A b x₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg0_rel hexp_nn) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Explicit log-determinant superlinear convergence bound (Theorem 3) valid for all `k : ℕ`,
combining `k = 0` (`quadGradNorm_quadSR1Iter_zero_le_sqrt_cond`) and `1 ≤ k`
(`quadGradNorm_quadSR1Iter_le_superlinear`). -/
theorem quadGradNorm_quadSR1Iter_le_superlinear_all [Nonempty ι] {A : Matrix ι ι ℝ} {μ L : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAL : A ≤ L • (1 : Matrix ι ι ℝ))
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    quadGradNorm A b (quadSR1Iter A b L x₀ k) ≤
      (Real.exp ((Fintype.card ι : ℝ) / (k : ℝ) * Real.log (conditionNumber μ L)) - 1) ^
          ((k : ℝ) / 2) *
        Real.sqrt (conditionNumber μ L) * quadGradNorm A b x₀ := by
  cases k with
  | zero =>
    simpa using quadGradNorm_quadSR1Iter_zero_le_sqrt_cond hμ hμA hAL b x₀
  | succ m =>
    exact quadGradNorm_quadSR1Iter_le_superlinear hμ hμA hAL b x₀ (Nat.succ_pos m)

end LogDetSuperlinear

/-! ### 7. Non-Diagonal `Fin 2` Witness and Boundary Counterexamples -/

section WitnessesAndCounterexamples

private lemma dotProduct_mulVec_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = x 0 * (M 0 0 * x 0 + M 0 1 * x 1) + x 1 * (M 1 0 * x 0 + M 1 1 * x 1) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private lemma inv_diag_fin_two {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (Matrix.of ![![c, 0], ![0, d]] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      Matrix.of ![![c⁻¹, 0], ![0, d⁻¹]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hd]

/-- Non-diagonal `2 × 2` quadratic SR1 benchmark witness `A = [[2, 1], [1, 2]]` with tight
smoothness `L = 3` and strong convexity `μ = 1`: `A` is non-diagonal and positive definite with
`1 • 1 ≤ A ≤ 3 • 1`, `0 < quadGradNorm A 0 x₀`, and `quadSR1Iter` reaches the exact global
minimizer within `2 = Fintype.card (Fin 2)` steps. -/
theorem quadSR1_nonDiag_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    A 0 1 ≠ 0 ∧ A.PosDef ∧
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A ∧
      A ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      0 < quadGradNorm A b x₀ ∧
      ∃ k ≤ Fintype.card (Fin 2), IsMinOn (quadraticObj A b) Set.univ (quadSR1Iter A b 3 x₀ k) := by
  intro A b x₀
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hμA : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A := by
    rw [(Matrix.isSymm_one.smul 1).le_iff_dotProduct_mulVec hA_symm]; intro x
    have hdiff : x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) =
        (x 0 + x 1) ^ 2 := by
      rw [dotProduct_mulVec_fin_two, dotProduct_mulVec_fin_two]
      norm_num [A]; ring
    linarith [sq_nonneg (x 0 + x 1)]
  have hAL : A ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hA_symm.le_iff_dotProduct_mulVec (Matrix.isSymm_one.smul 3)]; intro x
    have hdiff : x ⬝ᵥ (((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) - x ⬝ᵥ (A *ᵥ x) =
        (x 0 - x 1) ^ 2 := by
      rw [dotProduct_mulVec_fin_two, dotProduct_mulVec_fin_two]
      norm_num [A]; ring
    linarith [sq_nonneg (x 0 - x 1)]
  have hA : A.PosDef := posDef_of_le (posDef_one.smul zero_lt_one) hμA
  have hgrad_ne : gradient (quadraticObj A b) x₀ ≠ 0 := by
    intro h0
    have hvec := congrFun (congrArg WithLp.ofLp h0) 0
    rw [gradient_quadraticObj_ofLp hA_symm] at hvec
    norm_num [A, b, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hvec
  have hnorm_pos : 0 < quadGradNorm A b x₀ :=
    lt_of_le_of_ne (quadGradNorm_nonneg A b x₀)
      (fun hz ↦ hgrad_ne ((quadGradNorm_eq_zero_iff hA b x₀).mp hz.symm))
  have hrank : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).rank < Fintype.card (Fin 2) := by
    let v : Fin 2 → ℝ := ![1, 1]
    have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
    have hv_ker : v ∈ LinearMap.ker ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i; fin_cases i <;>
        · simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
          norm_num
    have hker_pos : 0 < Module.finrank ℝ
        (LinearMap.ker ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).mulVecLin) :=
      Module.finrank_pos_iff.mpr
        ⟨⟨0, Submodule.zero_mem _⟩, ⟨v, hv_ker⟩, by simpa [Subtype.ext_iff] using hv_ne.symm⟩
    have hdim := LinearMap.finrank_range_add_finrank_ker
      ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).mulVecLin
    rw [Module.finrank_pi] at hdim
    change Module.finrank ℝ
      (LinearMap.range ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).mulVecLin) <
        Fintype.card (Fin 2)
    omega
  exact ⟨by simp [A], hA, hμA, hAL, hnorm_pos,
    exists_le_card_isMinOn_quadSR1IterFrom_of_rank_lt hA hAL hrank b x₀⟩

/-- Non-diagonal `Fin 2` counterexample to the `k = 0` boundary of the trace-potential product
bounds: for `A = [[6/5, 1/10], [1/10, 6/5]]`, `μ = 1`, `L = 7/5`, `G₀ = L • 1`, `b = 0`, and
`x₀ = ![1, 0]`, all standing and local hypotheses hold (`0 < μ`, `μ • 1 ≤ A ≤ L • 1`, `A.PosDef`,
`A ≤ G₀`, and `0 < u₀ᵀ (G₀ - A) u₀`), yet `((G₀ - A).trace / μ) * quadGradNorm A b x₀ <
quadGradNorm A b (quadSR1Iter A b L x₀ 0)`. -/
theorem quadSR1_thm1_k_zero_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(6 / 5 : ℝ), 1 / 10], ![1 / 10, 6 / 5]]
    let μ : ℝ := 1
    let L : ℝ := 7 / 5
    let G₀ : Matrix (Fin 2) (Fin 2) ℝ := L • 1
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    A 0 1 ≠ 0 ∧ 0 < μ ∧ μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A ∧
      A ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ A.PosDef ∧ A ≤ G₀ ∧
      0 < (quadSR1Dir A b L x₀ 0).ofLp ⬝ᵥ
        ((quadSR1Mat A b L x₀ 0 - A) *ᵥ (quadSR1Dir A b L x₀ 0).ofLp) ∧
      ((G₀ - A).trace / μ) * quadGradNorm A b x₀ <
        quadGradNorm A b (quadSR1Iter A b L x₀ 0) := by
  intro A μ L G₀ b x₀
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hμA : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A := by
    rw [(Matrix.isSymm_one.smul μ).le_iff_dotProduct_mulVec hA_symm]; intro x
    have hdiff : x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ ((μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) =
        (1 / 10 : ℝ) * (x 0 + x 1) ^ 2 + (1 / 10 : ℝ) * x 0 ^ 2 + (1 / 10 : ℝ) * x 1 ^ 2 := by
      rw [dotProduct_mulVec_fin_two, dotProduct_mulVec_fin_two]
      norm_num [A, μ]; ring
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hAL : A ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hA_symm.le_iff_dotProduct_mulVec (Matrix.isSymm_one.smul L)]; intro x
    have hdiff : x ⬝ᵥ ((L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) - x ⬝ᵥ (A *ᵥ x) =
        (1 / 10 : ℝ) * (x 0 - x 1) ^ 2 + (1 / 10 : ℝ) * x 0 ^ 2 + (1 / 10 : ℝ) * x 1 ^ 2 := by
      rw [dotProduct_mulVec_fin_two, dotProduct_mulVec_fin_two]
      norm_num [A, L]; ring
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hA : A.PosDef := posDef_of_le (posDef_one.smul zero_lt_one) hμA
  have hG₀_eq : G₀ = Matrix.of ![![(7 / 5 : ℝ), 0], ![0, 7 / 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G₀, L]
  have hG₀_inv : G₀⁻¹ = Matrix.of ![![(5 / 7 : ℝ), 0], ![0, 5 / 7]] := by
    rw [hG₀_eq, inv_diag_fin_two (by norm_num) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hu₀_eq : (quadSR1Dir A b L x₀ 0).ofLp = ![-6 / 7, -1 / 14] := by
    simp only [quadSR1Dir_def, quadSR1DirFrom_eq_neg_inv_mulVec, quadSR1MatFrom_zero,
      quadSR1IterFrom_zero, gradient_quadraticObj_ofLp hA_symm]
    change -(G₀⁻¹ *ᵥ (A *ᵥ x₀.ofLp - b.ofLp)) = _
    rw [hG₀_inv]
    ext i; fin_cases i <;> norm_num [A, b, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hu₀_pos : 0 < (quadSR1Dir A b L x₀ 0).ofLp ⬝ᵥ
      ((quadSR1Mat A b L x₀ 0 - A) *ᵥ (quadSR1Dir A b L x₀ 0).ofLp) := by
    rw [hu₀_eq]
    change 0 < (![-6 / 7, -1 / 14] : Fin 2 → ℝ) ⬝ᵥ ((G₀ - A) *ᵥ ![-6 / 7, -1 / 14])
    rw [hG₀_eq]
    norm_num [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hgrad_ne : gradient (quadraticObj A b) x₀ ≠ 0 := by
    intro h0
    have hvec := congrFun (congrArg WithLp.ofLp h0) 0
    rw [gradient_quadraticObj_ofLp hA_symm] at hvec
    norm_num [A, b, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hvec
  have hnorm_pos : 0 < quadGradNorm A b x₀ :=
    lt_of_le_of_ne (quadGradNorm_nonneg A b x₀)
      (fun hz ↦ hgrad_ne ((quadGradNorm_eq_zero_iff hA b x₀).mp hz.symm))
  have htr : (G₀ - A).trace / μ = 2 / 5 := by
    rw [hG₀_eq]; norm_num [A, μ, Matrix.trace, Fin.sum_univ_two]
  refine ⟨by norm_num [A], by norm_num [μ], hμA, hAL, hA, hAL, hu₀_pos, ?_⟩
  rw [htr, quadSR1Iter_def, quadSR1IterFrom_zero]
  linarith

/-- Non-diagonal `Fin 2` counterexample to full-rank `n`-step termination: for
`A = [[2, 1], [1, 2]]`, `μ = 1`, `L = 4`, `G₀ = L • 1`, `b = 0`, and `x₀ = ![1, 0]`, all standing
assumptions hold (`0 < μ`, `μ • 1 ≤ A ≤ L • 1`, `A.PosDef`, `A ≤ G₀`), yet none of `x₀, x₁, x₂`
(`k ≤ Fintype.card (Fin 2)`) minimizes `quadraticObj A b`, while `x₃` is the exact global
minimizer. -/
theorem quadSR1_cor2_n_step_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let μ : ℝ := 1
    let L : ℝ := 4
    let G₀ : Matrix (Fin 2) (Fin 2) ℝ := L • 1
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    A 0 1 ≠ 0 ∧ 0 < μ ∧ μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A ∧
      A ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ A.PosDef ∧ A ≤ G₀ ∧
      (∀ k ≤ Fintype.card (Fin 2),
        ¬ IsMinOn (quadraticObj A b) Set.univ (quadSR1Iter A b L x₀ k)) ∧
      IsMinOn (quadraticObj A b) Set.univ (quadSR1Iter A b L x₀ 3) := by
  intro A μ L G₀ b x₀
  obtain ⟨hA01, hA, hμA, hA3, _, _⟩ := quadSR1_nonDiag_fin_two_witness
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have h34 : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hdiff : (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [Matrix.le_iff]
    change ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef
    rw [hdiff]
    exact posDef_one.posSemidef
  have hAL : A ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ) := hA3.trans h34
  have hG₀_eq : G₀ = Matrix.of ![![4, 0], ![0, 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G₀, L]
  have hG₀_inv : G₀⁻¹ = Matrix.of ![![(1 / 4 : ℝ), 0], ![0, 1 / 4]] := by
    rw [hG₀_eq, inv_diag_fin_two (by norm_num) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hu₀_eq : (quadSR1Dir A b L x₀ 0).ofLp = ![-1 / 2, -1 / 4] := by
    simp only [quadSR1Dir_def, quadSR1DirFrom_eq_neg_inv_mulVec, quadSR1MatFrom_zero,
      quadSR1IterFrom_zero, gradient_quadraticObj_ofLp hA_symm]
    change -(G₀⁻¹ *ᵥ (A *ᵥ x₀.ofLp - b.ofLp)) = _
    rw [hG₀_inv]
    ext i; fin_cases i <;> norm_num [A, b, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx₁_eq : (quadSR1Iter A b L x₀ 1).ofLp = ![1 / 2, -1 / 4] := by
    have hstep : quadSR1Iter A b L x₀ 1 = x₀ + quadSR1Dir A b L x₀ 0 := by
      simp only [quadSR1Dir_def, quadSR1Iter_def, quadSR1IterFrom_succ, quadSR1IterFrom_zero,
        quadSR1DirFrom_eq_neg_inv_mulVec, sub_eq_add_neg]
    rw [hstep, WithLp.ofLp_add, hu₀_eq]
    ext i; fin_cases i <;> norm_num [x₀]
  have hu₀_pos : 0 < (quadSR1Dir A b L x₀ 0).ofLp ⬝ᵥ
      ((quadSR1Mat A b L x₀ 0 - A) *ᵥ (quadSR1Dir A b L x₀ 0).ofLp) := by
    rw [hu₀_eq]
    change 0 < (![-1 / 2, -1 / 4] : Fin 2 → ℝ) ⬝ᵥ ((G₀ - A) *ᵥ ![-1 / 2, -1 / 4])
    rw [hG₀_eq]
    norm_num [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hne₀ : (G₀ - A) *ᵥ ![-1 / 2, -1 / 4] ≠ 0 := by
    have hp := hu₀_pos
    rw [hu₀_eq] at hp
    exact (dotProduct_sub_mulVec_pos_iff hAL ![-1 / 2, -1 / 4]).mp hp
  have hG₁_eq : quadSR1Mat A b L x₀ 1 = Matrix.of ![![(5 / 2 : ℝ), 0], ![0, 4]] := by
    rw [quadSR1Mat_def, quadSR1MatFrom_succ, quadSR1MatFrom_zero, ← quadSR1Dir_def, hu₀_eq]
    change sr1Update A G₀ ![-1 / 2, -1 / 4] = _
    rw [sr1Update_of_sub_mulVec_ne_zero hne₀, hG₀_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  have hG₁_inv : (quadSR1Mat A b L x₀ 1)⁻¹ = Matrix.of ![![(2 / 5 : ℝ), 0], ![0, 1 / 4]] := by
    rw [hG₁_eq, inv_diag_fin_two (by norm_num) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hu₁_eq : (quadSR1Dir A b L x₀ 1).ofLp = ![-3 / 10, 0] := by
    simp only [quadSR1Dir_def, quadSR1DirFrom_eq_neg_inv_mulVec, ← quadSR1Mat_def,
      ← quadSR1Iter_def, gradient_quadraticObj_ofLp hA_symm]
    rw [WithLp.ofLp_neg, WithLp.ofLp_toLp, hG₁_inv, hx₁_eq]
    ext i; fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx₂_eq : (quadSR1Iter A b L x₀ 2).ofLp = ![1 / 5, -1 / 4] := by
    have hstep : quadSR1Iter A b L x₀ 2 = quadSR1Iter A b L x₀ 1 + quadSR1Dir A b L x₀ 1 := by
      simp only [quadSR1Dir_def, quadSR1Iter_def, quadSR1IterFrom_succ,
        quadSR1DirFrom_eq_neg_inv_mulVec, sub_eq_add_neg]
    rw [hstep, WithLp.ofLp_add, hx₁_eq, hu₁_eq]
    ext i; fin_cases i <;> norm_num
  have hu₁_pos : 0 < (quadSR1Dir A b L x₀ 1).ofLp ⬝ᵥ
      ((quadSR1Mat A b L x₀ 1 - A) *ᵥ (quadSR1Dir A b L x₀ 1).ofLp) := by
    rw [hu₁_eq, hG₁_eq]
    norm_num [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hnot_min : ∀ k ≤ Fintype.card (Fin 2),
      ¬ IsMinOn (quadraticObj A b) Set.univ (quadSR1Iter A b L x₀ k) := by
    have hmin_iff : ∀ y : EuclideanSpace ℝ (Fin 2),
        IsMinOn (quadraticObj A b) Set.univ y ↔ y.ofLp = 0 := by
      intro y
      rw [isMinOn_quadraticObj_iff hA]
      simp [b, WithLp.ofLp_eq_zero]
    intro k hk
    rw [Fintype.card_fin] at hk
    rw [hmin_iff]
    interval_cases k
    · intro h0; simpa [quadSR1Iter_def, x₀] using congrFun h0 0
    · rw [hx₁_eq]; intro h0; simpa using congrFun h0 0
    · rw [hx₂_eq]; intro h0; simpa using congrFun h0 0
  have hmin3 : IsMinOn (quadraticObj A b) Set.univ (quadSR1Iter A b L x₀ 3) := by
    have hrank2 : (quadSR1Mat A b L x₀ 2 - A).rank ≤ 0 := by
      simpa [quadSR1Mat_def] using
        (rank_quadSR1MatFrom_sub_le_card_sub hAL (m := 2) fun i hi ↦ by
          interval_cases i
          · exact hu₀_pos
          · exact hu₁_pos)
    have hAG₂ : A ≤ quadSR1Mat A b L x₀ 2 := by
      simpa [quadSR1Mat_def] using le_quadSR1MatFrom hAL b x₀ 2
    have hnn : 0 ≤ (quadSR1Dir A b L x₀ 2).ofLp ⬝ᵥ
        ((quadSR1Mat A b L x₀ 2 - A) *ᵥ (quadSR1Dir A b L x₀ 2).ofLp) :=
      (Matrix.le_iff.mp hAG₂).dotProduct_mulVec_nonneg _
    have hz : (quadSR1Dir A b L x₀ 2).ofLp ⬝ᵥ
        ((quadSR1Mat A b L x₀ 2 - A) *ᵥ (quadSR1Dir A b L x₀ 2).ofLp) = 0 := by
      refine le_antisymm ?_ hnn
      by_contra! hp2
      have hr2 := rank_sub_pos_of_dotProduct_pos hp2
      omega
    exact isMinOn_quadSR1Iter_succ_of_dotProduct_eq_zero hA hAL hz
  exact ⟨hA01, by norm_num [μ], hμA, hAL, hA, hAL, hnot_min, hmin3⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2105_07162
