module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candan Güdücü, Jörg Liesen, Volker
   Mehrmann, Daniel B. Szyld, "On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems
   Arising from Dissipative Hamiltonian DAEs", arXiv:2111.05616,
   https://arxiv.org/abs/2111.05616, DOI: https://doi.org/10.1137/21m1458594. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05616.RapoportSolver

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Freund--Ruscheweyh Polynomial Theorem and Rapoport Convergence Bound

Formalizes the Freund--Ruscheweyh minimax polynomial theorem (`[FreRus86, Thm. 2]`) on
$1 + i[-\lambda, \lambda]$ and Rapoport's $H^{-1}$-residual convergence bound (5.6)
in Section 5.2 (lines 805--820) of Candan Güdücü, Jörg Liesen, Volker Mehrmann, and
Daniel B. Szyld, *On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems Arising from
Dissipative Hamiltonian DAEs* (`arXiv:2111.05616v3`), proved completely under standard Lean
axioms:

1. **Freund--Ruscheweyh polynomial theorem (`[FreRus86, Thm. 2]`)**:
   Self-contained Chebyshev--Joukowsky proof of `exists_freund_ruscheweyh_poly` on
   $1 + i[-\lambda, \lambda]$ producing a real residual polynomial $p \in \mathbb{R}[X]$ with
   $p(0) = 1$, $\deg(p) \le k$, and
   $\max_{\omega \in [-\lambda, \lambda]} |p(1 + i\omega)| \le
   2 (\lambda / (\sqrt{1 + \lambda^2} + 1))^k$, plus its `[RCLike 𝕜]` scalar-mapped corollary.
2. **Rapoport convergence bound (5.6) over $\mathbb{C}$ and $\mathbb{R}$**:
   $H$-unitary spectral polynomial bound `energyNorm_sub_rapoportIterate_le_mul_sSup`, and the
   explicit geometric rate bound
   $\|b - (H + S) x_k^R\|_{H^{-1}} \le 2 (\lambda / (\sqrt{1 + \lambda^2} + 1))^k
   \|b\|_{H^{-1}}$ over both $\mathbb{C}$ and $\mathbb{R}$.

## Main declarations

- **Freund--Ruscheweyh polynomial theorem**: `exists_freund_ruscheweyh_poly`,
  `exists_freund_ruscheweyh_poly_rcLike`.
- **Spectral and Rapoport bounds**: `energyNorm_sub_rapoportIterate_le_mul_sSup`,
  `energyNorm_sub_rapoportIterate_le`, `energyNorm_sub_rapoportIterate_real_le`.

## Source correspondence

- `glms.tex`:
  - Section 5.2, lines 805--820 (`[FreRus86]` minimax polynomial problem on
    $1 + i[-\lambda, \lambda]$ and equation (5.6), citing `[SzyWid93, Thm. 4.3]`).

## Formalization Notes

None.
-/

public section

open Matrix Polynomial
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_05616

section FreundRuscheweyhAndBound

private lemma inv_toEuclideanLin_cancel {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {M : Matrix I I 𝕜} (hM : IsUnit M) (v : EuclideanSpace 𝕜 I) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v ∧
      M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hd : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul M hd, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv M hd, toLpLin_one, LinearMap.id_apply]⟩

private lemma isUnit_cfcSqrt_of_posDef {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {H : Matrix I I 𝕜} (hH : H.PosDef) : IsUnit (CFC.sqrt H) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hH.posSemidef.det_sqrt,
    RCLike.sqrt_of_nonneg hH.posSemidef.det_nonneg]
  exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (RCLike.pos_iff.mp hH.det_pos).1).ne'

private lemma aeval_inv_mul_mul_inv {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (H A : Matrix I I 𝕜) (p : 𝕜[X]) :
    aeval (H⁻¹ * A) p * H⁻¹ = H⁻¹ * aeval (A * H⁻¹) p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, ih₁, ih₂]
  | monomial n c =>
    have hpow : ∀ m : ℕ, (H⁻¹ * A) ^ m * H⁻¹ = H⁻¹ * (A * H⁻¹) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        calc (H⁻¹ * A) ^ (m + 1) * H⁻¹
            = ((H⁻¹ * A) ^ m * H⁻¹) * (A * H⁻¹) := by
              rw [pow_succ]; simp only [Matrix.mul_assoc]
          _ = H⁻¹ * (A * H⁻¹) ^ (m + 1) := by rw [ihm, Matrix.mul_assoc, ← pow_succ]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, hpow n]

private lemma aeval_one_add_precondSkew_precondRhs_eq {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] {H : Matrix I I 𝕜} (hH : IsUnit H) (S : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I)
    (p : 𝕜[X]) :
    (aeval (1 + precondSkew H S).toEuclideanLin p) (precondRhs H b) =
      H⁻¹.toEuclideanLin ((aeval ((H + S) * H⁻¹).toEuclideanLin p) b) := by
  rw [← inv_mul_add_eq_one_add_precondSkew hH S, Matrix.aeval_toEuclideanLin_eq,
    Matrix.aeval_toEuclideanLin_eq, precondRhs_def]
  simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using
    congr_arg (fun M : Matrix I I 𝕜 ↦ M.toEuclideanLin b) (aeval_inv_mul_mul_inv H (H + S) p)

private lemma energyNorm_inv_eq_energyNorm_toEuclideanLin {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] {H : Matrix I I 𝕜} (hH_herm : H.IsHermitian) (hH_unit : IsUnit H)
    (v : EuclideanSpace 𝕜 I) :
    H⁻¹.energyNorm v = H.energyNorm (H⁻¹.toEuclideanLin v) := by
  have hHinv_herm : H⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_nonsing_inv, hH_herm.eq]
  have hinter : ⟪H⁻¹.toEuclideanLin v, H.toEuclideanLin (H⁻¹.toEuclideanLin v)⟫_𝕜 =
      ⟪v, H⁻¹.toEuclideanLin v⟫_𝕜 := by
    rw [(inv_toEuclideanLin_cancel hH_unit v).2, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_conjTranspose_eq_adjoint, hHinv_herm.eq]
  rw [Matrix.energyNorm_def, Matrix.energyNorm_def, hinter]

private lemma chebyshev_T_complex_joukowsky :
    ∀ (n : ℕ) {w : ℂ}, w ≠ 0 →
      (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((w + w⁻¹) / 2) = (w ^ n + (w⁻¹) ^ n) / 2
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | n + 2, w, hw => by
    have ih1 := chebyshev_T_complex_joukowsky (n + 1) hw
    have ih0 := chebyshev_T_complex_joukowsky n hw
    have hrec : Polynomial.Chebyshev.T ℂ ((n + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.T ℂ ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℂ (n : ℤ) := by
      simp
    rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X, ih1, ih0]
    have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
    have hww' : w⁻¹ * w = 1 := inv_mul_cancel₀ hw
    calc 2 * ((w + w⁻¹) / 2) * ((w ^ (n + 1) + (w⁻¹) ^ (n + 1)) / 2) -
          (w ^ n + (w⁻¹) ^ n) / 2
        = ((w ^ n * w * w + w ^ n * (w * w⁻¹) + (w⁻¹) ^ n * (w⁻¹ * w) +
            (w⁻¹) ^ n * w⁻¹ * w⁻¹) - (w ^ n + (w⁻¹) ^ n)) / 2 := by
          simp only [pow_succ]; ring
      _ = (w ^ (n + 2) + (w⁻¹) ^ (n + 2)) / 2 := by
          rw [hww, hww']; simp only [pow_succ]; ring

private lemma chebyshev_T_complex_eval_real_cos (n : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((Real.cos θ : ℝ) : ℂ) =
      ((Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) := by
  rw [← Polynomial.Chebyshev.map_T (algebraMap ℝ ℂ) (n : ℤ)]
  change Polynomial.eval (algebraMap ℝ ℂ (Real.cos θ))
      (Polynomial.map (algebraMap ℝ ℂ) (Polynomial.Chebyshev.T ℝ (n : ℤ))) = _
  rw [Polynomial.eval_map_apply, Polynomial.Chebyshev.T_real_cos]
  simp

private lemma natDegree_chebyshev_T_complex_le (n k : ℕ) (hnk : n ≤ k) :
    (Polynomial.Chebyshev.T ℂ (n : ℤ)).natDegree ≤ k := by
  rw [Polynomial.Chebyshev.natDegree_T]
  simpa using hnk

private lemma real_part_poly_mem_and_eval {k : ℕ} {q : ℂ[X]}
    (hq : q ∈ Polynomial.residualPolySet ℂ k) :
    let p : ℝ[X] := ∑ j ∈ Finset.range (k + 1), Polynomial.monomial j (q.coeff j).re
    p ∈ Polynomial.residualPolySet ℝ k ∧
      ∀ ω : ℝ, (p.map (algebraMap ℝ ℂ)).eval (1 + Complex.I * (ω : ℂ)) =
        (q.eval (1 + Complex.I * (ω : ℂ)) +
          star (q.eval (1 + Complex.I * ((-ω : ℝ) : ℂ)))) / 2 := by
  intro p
  obtain ⟨hq_deg, hq_zero⟩ := Polynomial.mem_residualPolySet_iff.mp hq
  have hq_nat : q.natDegree ≤ k :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hq_deg)
  have hp_deg : p ∈ Polynomial.degreeLE ℝ k := by
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [Polynomial.mem_degreeLE]
    exact Polynomial.degree_monomial_le _ _ |>.trans
      (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hp_eval : ∀ x : ℝ, p.eval x = ∑ j ∈ Finset.range (k + 1), (q.coeff j).re * x ^ j :=
    fun x ↦ by
      dsimp only [p]
      simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial] using
        map_sum (Polynomial.evalRingHom x)
          (fun j ↦ Polynomial.monomial j (q.coeff j).re) (Finset.range (k + 1))
  have hp_zero : p.eval 0 = 1 := by
    rw [hp_eval 0]
    have hsum : (∑ j ∈ Finset.range (k + 1), (q.coeff j).re * (0 : ℝ) ^ j) = (q.coeff 0).re := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0; rw [zero_pow hj0, mul_zero]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos k)))
    rw [hsum, Polynomial.coeff_zero_eq_eval_zero, hq_zero, Complex.one_re]
  refine ⟨Polynomial.mem_residualPolySet_iff.mpr ⟨hp_deg, hp_zero⟩, fun ω ↦ ?_⟩
  let z : ℂ := 1 + Complex.I * (ω : ℂ)
  have hstar_z : star z = 1 + Complex.I * ((-ω : ℝ) : ℂ) := by
    dsimp only [z]; apply Complex.ext <;> simp
  have hq_sum : q = ∑ j ∈ Finset.range (k + 1), Polynomial.monomial j (q.coeff j) :=
    Polynomial.as_sum_range' q (k + 1) (Nat.lt_succ_of_le hq_nat)
  have hq_eval : ∀ w : ℂ, q.eval w = ∑ j ∈ Finset.range (k + 1), q.coeff j * w ^ j := fun w ↦ by
    conv_lhs => rw [hq_sum]
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial] using
      map_sum (Polynomial.evalRingHom w)
        (fun j ↦ Polynomial.monomial j (q.coeff j)) (Finset.range (k + 1))
  have hp_map_eval : (p.map (algebraMap ℝ ℂ)).eval z =
      ∑ j ∈ Finset.range (k + 1), ((q.coeff j).re : ℂ) * z ^ j := by
    have hmap : p.map (algebraMap ℝ ℂ) =
        ∑ j ∈ Finset.range (k + 1), Polynomial.monomial j ((q.coeff j).re : ℂ) := by
      dsimp only [p]; simp [Polynomial.map_sum]
    rw [hmap]
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial] using
      map_sum (Polynomial.evalRingHom z)
        (fun j ↦ Polynomial.monomial j ((q.coeff j).re : ℂ)) (Finset.range (k + 1))
  rw [← hstar_z, hq_eval z, hq_eval (star z), star_sum,
    show (p.map (algebraMap ℝ ℂ)).eval (1 + Complex.I * (ω : ℂ)) =
      (p.map (algebraMap ℝ ℂ)).eval z from rfl,
    hp_map_eval, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : star (q.coeff j * (star z) ^ j) = star (q.coeff j) * z ^ j := by
    rw [star_mul, star_pow, star_star, mul_comm]
  rw [hpow]
  have hre : ((q.coeff j).re : ℂ) = (q.coeff j + star (q.coeff j)) / 2 := by
    apply Complex.ext <;> simp
  rw [hre]; ring

/-- **Freund--Ruscheweyh polynomial theorem (`[FreRus86, Thm. 2]`)**: for every $\lambda > 0$ and
$k \in \mathbb{N}$, there exists a real residual polynomial $p \in \mathbb{R}[X]$ with $p(0) = 1$
and $\deg(p) \le k$ satisfying
$$|p(1 + i \omega)| \le 2 \left(\frac{\lambda}{\sqrt{1 + \lambda^2} + 1}\right)^k
\quad \text{for all } \omega \in [-\lambda, \lambda].$$ -/
theorem exists_freund_ruscheweyh_poly {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    ∃ p ∈ Polynomial.residualPolySet ℝ k,
      ∀ ω ∈ Set.Icc (-lam) lam,
        ‖Polynomial.eval (1 + Complex.I * (ω : ℂ)) (p.map (algebraMap ℝ ℂ))‖ ≤
          2 * (lam / (Real.sqrt (1 + lam ^ 2) + 1)) ^ k := by
  rcases k with _ | _ | m
  · refine ⟨1, Polynomial.one_mem_residualPolySet 0, fun _ _ ↦ ?_⟩
    simp
  · let a : ℝ := 1 / (1 + lam ^ 2)
    let p : ℝ[X] := 1 - C a * X
    have hp_mem : p ∈ Polynomial.residualPolySet ℝ 1 := by
      rw [Polynomial.mem_residualPolySet_iff_exists_degreeLT]
      refine ⟨C a, Polynomial.mem_degreeLT.mpr ?_, by dsimp only [p]; ring⟩
      exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)
    refine ⟨p, hp_mem, fun ω hω ↦ ?_⟩
    have hden_pos : 0 < 1 + lam ^ 2 := by positivity
    have hsqrt_ge_one : 1 ≤ Real.sqrt (1 + lam ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg lam])
    have ha_id : 1 - a = lam ^ 2 / (1 + lam ^ 2) := by
      dsimp only [a]; field_simp [hden_pos.ne']; ring
    have heval : (p.map (algebraMap ℝ ℂ)).eval (1 + Complex.I * (ω : ℂ)) =
        (((1 - a : ℝ) : ℂ) + ((-a * ω : ℝ) : ℂ) * Complex.I) := by
      dsimp only [p]
      simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, eval_sub, eval_one, eval_mul, eval_C, eval_X]
      change (1 : ℂ) - (a : ℂ) * (1 + Complex.I * (ω : ℂ)) = _
      push_cast; ring
    have hω_sq : ω ^ 2 ≤ lam ^ 2 := sq_le_sq.mpr (by
      rw [abs_le, abs_of_pos hlam]; exact ⟨hω.1, hω.2⟩)
    have hnorm_sq : ‖(p.map (algebraMap ℝ ℂ)).eval (1 + Complex.I * (ω : ℂ))‖ ^ 2 ≤
        (lam / Real.sqrt (1 + lam ^ 2)) ^ 2 := by
      rw [heval, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, ha_id]
      have hnsq : (lam ^ 2 / (1 + lam ^ 2)) ^ 2 + (-a * ω) ^ 2 =
          (lam ^ 4 + ω ^ 2) / (1 + lam ^ 2) ^ 2 := by
        dsimp only [a]; field_simp [hden_pos.ne']
      rw [hnsq, div_pow, Real.sq_sqrt hden_pos.le]
      have h1 : lam ^ 4 + ω ^ 2 ≤ lam ^ 2 * (1 + lam ^ 2) := by nlinarith
      calc (lam ^ 4 + ω ^ 2) / (1 + lam ^ 2) ^ 2
          ≤ (lam ^ 2 * (1 + lam ^ 2)) / (1 + lam ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right h1 (sq_nonneg _)
        _ = lam ^ 2 / (1 + lam ^ 2) := by field_simp [hden_pos.ne']
    have hquot_nn : 0 ≤ lam / Real.sqrt (1 + lam ^ 2) := by positivity
    have hnorm_le : ‖(p.map (algebraMap ℝ ℂ)).eval (1 + Complex.I * (ω : ℂ))‖ ≤
        lam / Real.sqrt (1 + lam ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hquot_nn]
      exact Real.sqrt_le_sqrt hnorm_sq
    refine hnorm_le.trans ?_
    rw [pow_one]
    have hsqrt_pos : 0 < Real.sqrt (1 + lam ^ 2) := by positivity
    have hsum_pos : 0 < Real.sqrt (1 + lam ^ 2) + 1 := by positivity
    rw [show 2 * (lam / (Real.sqrt (1 + lam ^ 2) + 1)) =
      (2 * lam) / (Real.sqrt (1 + lam ^ 2) + 1) by ring, div_le_div_iff₀ hsqrt_pos hsum_pos]
    nlinarith
  · set S_lam : ℝ := Real.sqrt (1 + lam ^ 2)
    have hden_pos : 0 < 1 + lam ^ 2 := by positivity
    have hS_pos : 0 < S_lam := Real.sqrt_pos.mpr hden_pos
    have hS_sq : S_lam ^ 2 = 1 + lam ^ 2 := Real.sq_sqrt hden_pos.le
    let c : ℝ := 1 / S_lam
    let s : ℝ := lam / S_lam
    let r : ℝ := (S_lam + 1) / lam
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]; field_simp [hS_pos.ne']; linarith [hS_sq]
    have hsr : s * r = 1 + c := by
      dsimp only [s, r, c]; field_simp [hS_pos.ne', hlam.ne']
    have h1cr : (1 - c) * r = s := by
      dsimp only [c, r, s]; field_simp [hS_pos.ne', hlam.ne']; nlinarith [hS_sq]
    have h1cr2 : (1 - c) * r ^ 2 = 1 + c := by
      calc (1 - c) * r ^ 2 = ((1 - c) * r) * r := by ring
        _ = 1 + c := by rw [h1cr, hsr]
    have hr_diff : r - r⁻¹ = 2 / lam := by
      have hr_inv : r⁻¹ = (S_lam - 1) / lam := by
        have hprod : ((S_lam + 1) / lam) * ((S_lam - 1) / lam) = 1 := by
          field_simp [hlam.ne']; nlinarith [hS_sq]
        exact inv_eq_of_mul_eq_one_right hprod
      rw [hr_inv]; dsimp only [r]; ring
    let Q : ℂ[X] :=
      C (((1 + c) / 2 : ℝ) : ℂ) * Polynomial.Chebyshev.T ℂ ((m + 2 : ℕ) : ℤ) +
        C (Complex.I * (s : ℂ)) * Polynomial.Chebyshev.T ℂ ((m + 1 : ℕ) : ℤ) -
        C (((1 - c) / 2 : ℝ) : ℂ) * Polynomial.Chebyshev.T ℂ (m : ℤ)
    have hQ_nat : Q.natDegree ≤ m + 2 := by
      refine (natDegree_sub_le _ _).trans
        (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact (natDegree_C_mul_le _ _).trans
          (natDegree_chebyshev_T_complex_le (m + 2) (m + 2) le_rfl)
      · exact (natDegree_C_mul_le _ _).trans
          (natDegree_chebyshev_T_complex_le (m + 1) (m + 2) (by omega))
      · exact (natDegree_C_mul_le _ _).trans
          (natDegree_chebyshev_T_complex_le m (m + 2) (by omega))
    have hQ_unit : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖Q.eval (u : ℂ)‖ ≤ 1 := fun u hu ↦ by
      let θ : ℝ := Real.arccos u
      have hcosθ : Real.cos θ = u := Real.cos_arccos hu.1 hu.2
      let α : ℝ := ((m + 1 : ℕ) : ℝ) * θ
      have hcos_m2 : Real.cos (((m + 2 : ℕ) : ℝ) * θ) =
          Real.cos α * Real.cos θ - Real.sin α * Real.sin θ := by
        rw [show ((m + 2 : ℕ) : ℝ) * θ = α + θ by dsimp only [α]; push_cast; ring, Real.cos_add]
      have hcos_m0 : Real.cos ((m : ℝ) * θ) =
          Real.cos α * Real.cos θ + Real.sin α * Real.sin θ := by
        rw [show (m : ℝ) * θ = α - θ by dsimp only [α]; push_cast; ring, Real.cos_sub]
      let x_re : ℝ := c * Real.cos α * Real.cos θ - Real.sin α * Real.sin θ
      let y_im : ℝ := s * Real.cos α
      have hQ_eval : Q.eval (u : ℂ) = (x_re : ℂ) + Complex.I * (y_im : ℂ) := by
        rw [← hcosθ]; dsimp only [Q, x_re, y_im]
        simp only [eval_sub, eval_add, eval_mul, eval_C, chebyshev_T_complex_eval_real_cos]
        rw [hcos_m2, hcos_m0, show ((m + 1 : ℕ) : ℝ) * θ = α from rfl]
        push_cast; ring
      have hsq_id : x_re ^ 2 + y_im ^ 2 +
          (c * Real.cos α * Real.sin θ + Real.sin α * Real.cos θ) ^ 2 = 1 := by
        dsimp only [x_re, y_im]
        calc (c * Real.cos α * Real.cos θ - Real.sin α * Real.sin θ) ^ 2 +
              (s * Real.cos α) ^ 2 +
              (c * Real.cos α * Real.sin θ + Real.sin α * Real.cos θ) ^ 2
            = c ^ 2 * Real.cos α ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
                s ^ 2 * Real.cos α ^ 2 +
                Real.sin α ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = (c ^ 2 + s ^ 2) * Real.cos α ^ 2 + Real.sin α ^ 2 := by
                rw [Real.cos_sq_add_sin_sq θ]; ring
          _ = 1 := by rw [hcs_sq, one_mul, Real.cos_sq_add_sin_sq α]
      have hnorm_sq : ‖Q.eval (u : ℂ)‖ ^ 2 ≤ 1 := by
        rw [hQ_eval, ← Complex.normSq_eq_norm_sq,
          show (x_re : ℂ) + Complex.I * (y_im : ℂ) = (x_re : ℂ) + (y_im : ℂ) * Complex.I by ring,
          Complex.normSq_add_mul_I]
        linarith [hsq_id, sq_nonneg (c * Real.cos α * Real.sin θ + Real.sin α * Real.cos θ)]
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hnorm_sq
    let u₀ : ℂ := Complex.I / (lam : ℂ)
    let w : ℂ := Complex.I * (r : ℂ)
    have hw_ne : w ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hw_inv : w⁻¹ = -Complex.I * ((r⁻¹ : ℝ) : ℂ) := by
      dsimp only [w]; rw [_root_.mul_inv_rev, Complex.inv_I, Complex.ofReal_inv]; ring
    have hjouk : (w + w⁻¹) / 2 = u₀ := by
      rw [hw_inv]; dsimp only [w, u₀]
      have hsub : ((r : ℂ) - ((r⁻¹ : ℝ) : ℂ)) = ((2 / lam : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sub, hr_diff]
      calc (Complex.I * (r : ℂ) + -Complex.I * ((r⁻¹ : ℝ) : ℂ)) / 2
          = Complex.I * ((r : ℂ) - ((r⁻¹ : ℝ) : ℂ)) / 2 := by ring
        _ = Complex.I / (lam : ℂ) := by rw [hsub, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
    have hQ_u0 : Q.eval u₀ =
        Complex.I ^ (m + 2) * (((r ^ (m + 2) + r ^ m) / 2 : ℝ) : ℂ) := by
      rw [← hjouk]; dsimp only [Q]
      simp only [eval_sub, eval_add, eval_mul, eval_C, chebyshev_T_complex_joukowsky _ hw_ne]
      let cc : ℂ := (c : ℂ)
      let sc : ℂ := (s : ℂ)
      let rc : ℂ := (r : ℂ)
      have hrc_ne : rc ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hsr_c : sc * rc = 1 + cc := by
        dsimp only [cc, sc, rc]; exact_mod_cast hsr
      have h1cr2_c : (1 - cc) * rc ^ 2 = 1 + cc := by
        dsimp only [cc, rc]; exact_mod_cast h1cr2
      have hw_eq : w = Complex.I * rc := rfl
      have hwinv_eq : w⁻¹ = -Complex.I * rc⁻¹ := by
        rw [hw_inv, Complex.ofReal_inv]
      have hrinv1 : (rc⁻¹) ^ (m + 1) = (rc⁻¹) ^ (m + 2) * rc := by
        rw [pow_succ _ (m + 1), mul_assoc, inv_mul_cancel₀ hrc_ne, mul_one]
      have hrinv0 : (rc⁻¹) ^ m = (rc⁻¹) ^ (m + 2) * rc ^ 2 := by
        calc (rc⁻¹) ^ m = (rc⁻¹) ^ (m + 1) * rc := by
              rw [pow_succ _ m, mul_assoc, inv_mul_cancel₀ hrc_ne, mul_one]
          _ = (rc⁻¹) ^ (m + 2) * rc ^ 2 := by rw [hrinv1]; ring
      rw [hw_eq, hwinv_eq]
      simp only [mul_pow, hrinv1, hrinv0]
      push_cast
      change ((1 + cc) / 2) * ((Complex.I ^ (m + 2) * rc ^ (m + 2) +
          (-Complex.I) ^ (m + 2) * (rc⁻¹ ^ (m + 2))) / 2) +
          (Complex.I * sc) * ((Complex.I ^ (m + 1) * rc ^ (m + 1) +
            (-Complex.I) ^ (m + 1) * (rc⁻¹ ^ (m + 2) * rc)) / 2) -
          ((1 - cc) / 2) * ((Complex.I ^ m * rc ^ m +
            (-Complex.I) ^ m * (rc⁻¹ ^ (m + 2) * rc ^ 2)) / 2) =
        Complex.I ^ (m + 2) * ((rc ^ (m + 2) + rc ^ m) / 2)
      have hI1 : Complex.I ^ (m + 1) = Complex.I ^ m * Complex.I := pow_succ _ _
      have hI2 : Complex.I ^ (m + 2) = -Complex.I ^ m := by
        rw [pow_add, Complex.I_sq, mul_neg_one]
      have hnI1 : (-Complex.I) ^ (m + 1) = -((-Complex.I) ^ m * Complex.I) := by
        rw [pow_succ]; ring
      have hnI2 : (-Complex.I) ^ (m + 2) = -((-Complex.I) ^ m) := by rw [pow_add]; simp
      have hrc1 : rc ^ (m + 1) = rc ^ m * rc := pow_succ _ _
      have hrc2 : rc ^ (m + 2) = rc ^ m * rc ^ 2 := pow_add _ _ _
      rw [hI1, hI2, hnI1, hnI2, hrc1, hrc2]
      have h1pr2_c : (1 + cc) * rc ^ 2 = 2 * rc ^ 2 - (1 + cc) := by
        linear_combination -h1cr2_c
      calc ((1 + cc) / 2) * ((-Complex.I ^ m * (rc ^ m * rc ^ 2) +
              -(-Complex.I) ^ m * rc⁻¹ ^ (m + 2)) / 2) +
            (Complex.I * sc) * ((Complex.I ^ m * Complex.I * (rc ^ m * rc) +
              -((-Complex.I) ^ m * Complex.I) * (rc⁻¹ ^ (m + 2) * rc)) / 2) -
            ((1 - cc) / 2) * ((Complex.I ^ m * rc ^ m +
              (-Complex.I) ^ m * (rc⁻¹ ^ (m + 2) * rc ^ 2)) / 2)
          = -Complex.I ^ m * rc ^ m / 4 *
              ((1 + cc) * rc ^ 2 - 2 * Complex.I ^ 2 * (sc * rc) + (1 - cc)) +
            -(-Complex.I) ^ m * rc⁻¹ ^ (m + 2) / 4 *
              ((1 + cc) + 2 * Complex.I ^ 2 * (sc * rc) + ((1 - cc) * rc ^ 2)) := by ring
        _ = -Complex.I ^ m * ((rc ^ m * rc ^ 2 + rc ^ m) / 2) := by
            rw [Complex.I_sq, hsr_c, h1pr2_c, h1cr2_c]; ring
    have hQ_u0_norm : ‖Q.eval u₀‖ = (r ^ (m + 2) + r ^ m) / 2 := by
      rw [hQ_u0, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hQ_u0_gt : r ^ (m + 2) / 2 < ‖Q.eval u₀‖ := by
      rw [hQ_u0_norm]; have : 0 < r ^ m := pow_pos hr_pos m; linarith
    have hQ_u0_ne : Q.eval u₀ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hQ_u0_gt; linarith [pow_pos hr_pos (m + 2)]
    let U : ℂ[X] := C (-Complex.I / (lam : ℂ)) * (X - 1)
    have hU_nat : U.natDegree ≤ 1 := by
      refine (natDegree_C_mul_le _ _).trans ?_
      exact (natDegree_sub_le X 1).trans (max_le natDegree_X_le (by simp))
    have hU_zero : U.eval 0 = u₀ := by dsimp only [U, u₀]; simp; ring
    have hU_im : ∀ ω : ℝ, U.eval (1 + Complex.I * (ω : ℂ)) = ((ω / lam : ℝ) : ℂ) := fun ω ↦ by
      dsimp only [U]
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one, Complex.ofReal_div]
      calc (-Complex.I / (lam : ℂ)) * (1 + Complex.I * (ω : ℂ) - 1)
          = (-Complex.I * Complex.I) * (ω : ℂ) / (lam : ℂ) := by ring
        _ = (ω : ℂ) / (lam : ℂ) := by simp
    let q_c : ℂ[X] := C (Q.eval u₀)⁻¹ * Q.comp U
    have hq_c_mem : q_c ∈ Polynomial.residualPolySet ℂ (m + 2) := by
      rw [Polynomial.mem_residualPolySet_iff]
      refine ⟨Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le ?_), ?_⟩
      · refine (natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_comp]
        exact (Nat.mul_le_mul hQ_nat hU_nat).trans (Nat.mul_one _).le
      · dsimp only [q_c]
        rw [eval_mul, eval_C, eval_comp, hU_zero, inv_mul_cancel₀ hQ_u0_ne]
    have hq_c_bound : ∀ ω ∈ Set.Icc (-lam) lam,
        ‖q_c.eval (1 + Complex.I * (ω : ℂ))‖ ≤
          2 * (lam / (S_lam + 1)) ^ (m + 2) := fun ω hω ↦ by
      have hu_mem : ω / lam ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨(le_div_iff₀ hlam).mpr (by linarith [hω.1]),
          (div_le_iff₀ hlam).mpr (by linarith [hω.2])⟩
      dsimp only [q_c]
      rw [eval_mul, eval_C, eval_comp, hU_im, norm_mul, norm_inv]
      have h1 := hQ_unit (ω / lam) hu_mem
      have hr_pos_pow : 0 < r ^ (m + 2) / 2 := by positivity
      calc ‖Q.eval u₀‖⁻¹ * ‖Q.eval ((ω / lam : ℝ) : ℂ)‖
          ≤ ‖Q.eval u₀‖⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (norm_nonneg _))
        _ ≤ (r ^ (m + 2) / 2)⁻¹ * 1 := by
            rw [mul_one, mul_one]
            exact inv_anti₀ hr_pos_pow hQ_u0_gt.le
        _ = 2 * (lam / (S_lam + 1)) ^ (m + 2) := by
            dsimp only [r]
            rw [mul_one, inv_div, div_pow, div_div_eq_mul_div, mul_comm, div_pow]; ring
    have hreal := real_part_poly_mem_and_eval hq_c_mem
    refine ⟨_, hreal.1, fun ω hω ↦ ?_⟩
    rw [hreal.2 ω]
    have hneg_mem : -ω ∈ Set.Icc (-lam) lam := ⟨by linarith [hω.2], by linarith [hω.1]⟩
    have hb1 := hq_c_bound ω hω
    have hb2 : ‖star (q_c.eval (1 + Complex.I * ((-ω : ℝ) : ℂ)))‖ ≤
        2 * (lam / (S_lam + 1)) ^ (m + 2) := by
      rw [norm_star]; exact hq_c_bound (-ω) hneg_mem
    rw [norm_div, Complex.norm_ofNat]
    calc ‖q_c.eval (1 + Complex.I * (ω : ℂ)) +
          star (q_c.eval (1 + Complex.I * ((-ω : ℝ) : ℂ)))‖ / 2
        ≤ (‖q_c.eval (1 + Complex.I * (ω : ℂ))‖ +
            ‖star (q_c.eval (1 + Complex.I * ((-ω : ℝ) : ℂ)))‖) / 2 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
      _ ≤ 2 * (lam / (S_lam + 1)) ^ (m + 2) := by linarith

/-- Scalar-mapped `[RCLike 𝕜]` corollary of `exists_freund_ruscheweyh_poly`. -/
theorem exists_freund_ruscheweyh_poly_rcLike (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ}
    (hlam : 0 < lam) (k : ℕ) :
    ∃ p : ℝ[X], p.map (algebraMap ℝ 𝕜) ∈ Polynomial.residualPolySet 𝕜 k ∧
      ∀ ω ∈ Set.Icc (-lam) lam,
        ‖Polynomial.eval (1 + Complex.I * (ω : ℂ)) (p.map (algebraMap ℝ ℂ))‖ ≤
          2 * (lam / (Real.sqrt (1 + lam ^ 2) + 1)) ^ k := by
  obtain ⟨p, hp, hbd⟩ := exists_freund_ruscheweyh_poly hlam k
  obtain ⟨hp_deg, hp_zero⟩ := Polynomial.mem_residualPolySet_iff.mp hp
  refine ⟨p, Polynomial.mem_residualPolySet_iff.mpr ⟨?_, ?_⟩, hbd⟩
  · exact Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_map_le.trans (Polynomial.mem_degreeLE.mp hp_deg))
  · rw [← map_zero (algebraMap ℝ 𝕜), Polynomial.eval_map_apply, hp_zero, map_one]

section SpectralAndRapoportBound
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma norm_unitary_toEuclideanLin {𝕜 : Type*} [RCLike 𝕜] {U : Matrix I I 𝕜}
    (hU : U ∈ unitaryGroup I 𝕜) (v : EuclideanSpace 𝕜 I) :
    ‖U.toEuclideanLin v‖ = ‖v‖ := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  rw [← Matrix.energyNorm_conjTranspose_mul_self hUU.symm, Matrix.energyNorm_one]

private lemma norm_diagonal_toEuclideanLin_le {𝕜 : Type*} [RCLike 𝕜] (d : I → 𝕜) {M : ℝ}
    (hM : 0 ≤ M) (hd : ∀ i : I, ‖d i‖ ≤ M) (v : EuclideanSpace 𝕜 I) :
    ‖(diagonal d).toEuclideanLin v‖ ≤ M * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hM (norm_nonneg v))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hentry : ((diagonal d).toEuclideanLin v).ofLp i = d i * v.ofLp i := by
    simp [toEuclideanLin, toLpLin_apply, mulVec_diagonal]
  rw [hentry, norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM]; exact hd i)

private lemma diag_mem_spectrum_conj {Y : Matrix I I ℂ} (hY : IsUnit Y) (d : I → ℂ) (i : I) :
    d i ∈ spectrum ℂ (Y * diagonal d * Y⁻¹) := by
  have hdY : IsUnit Y.det := Y.isUnit_iff_isUnit_det.mp hY
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  have hfac : algebraMap ℂ (Matrix I I ℂ) (d i) - Y * diagonal d * Y⁻¹ =
      Y * diagonal (fun j ↦ d i - d j) * Y⁻¹ := by
    have hsub : algebraMap ℂ (Matrix I I ℂ) (d i) - diagonal d =
        diagonal (fun j ↦ d i - d j) := by
      ext r s; by_cases hrs : r = s <;> simp [Algebra.algebraMap_eq_smul_one, hrs]
    rw [← hsub, Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, mul_nonsing_inv Y hdY]
  rw [hfac, det_mul, det_mul, mul_right_comm, ← det_mul, mul_nonsing_inv Y hdY, det_one, one_mul,
    det_diagonal, isUnit_iff_ne_zero]
  push Not
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

private lemma energyNorm_aeval_one_add_precondSkew_le {H S : Matrix I I ℂ} (hH : H.PosDef)
    (hS : S = -Sᴴ) (b : EuclideanSpace ℂ I) {p : ℂ[X]} {M : ℝ} (hM : 0 ≤ M)
    (hp_spec : ∀ μ ∈ spectrum ℂ (precondSkew H S), ‖p.eval (1 + μ)‖ ≤ M) :
    H.energyNorm ((aeval (1 + precondSkew H S).toEuclideanLin p) (precondRhs H b)) ≤
      M * H⁻¹.energyNorm b := by
  obtain ⟨Y, ω, hY_unit, -, hUY, hK_diag, h1K_diag, -, -⟩ :=
    exists_hUnitary_diagonalization_precondSkew hH hS
  let R := CFC.sqrt H
  let U := R * Y
  have hR_unit : IsUnit R := isUnit_cfcSqrt_of_posDef hH
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR_unit
  have hRh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hRR : Rᴴ * R = H := by rw [hRh.eq, CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  have hRinv_gram : (R⁻¹)ᴴ * R⁻¹ = H⁻¹ := by
    rw [conjTranspose_nonsing_inv, hRh.eq, ← Matrix.mul_inv_rev,
      CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  have hUUstar : U * Uᴴ = 1 := by
    simpa only [U, R, Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hUY
  have hUstar_mem : Uᴴ ∈ unitaryGroup I ℂ := by
    rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact hUUstar
  have hYinv_Hinv : Y⁻¹ * H⁻¹ = Uᴴ * R⁻¹ := by
    have hY_eq : Y = R⁻¹ * U := by
      dsimp only [U]; rw [← Matrix.mul_assoc, nonsing_inv_mul R hdetR, Matrix.one_mul]
    have hY_inv : Y⁻¹ = Uᴴ * R := by
      apply Matrix.inv_eq_right_inv
      rw [hY_eq]
      calc R⁻¹ * U * (Uᴴ * R) = R⁻¹ * (U * Uᴴ) * R := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUUstar, Matrix.mul_one, nonsing_inv_mul R hdetR]
    rw [hY_inv]
    calc Uᴴ * R * H⁻¹ = Uᴴ * R * (R⁻¹ * R⁻¹) := by
          rw [← CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg, Matrix.mul_inv_rev]
      _ = Uᴴ * (R * R⁻¹) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * R⁻¹ := by rw [mul_nonsing_inv R hdetR, Matrix.mul_one]
  rw [Matrix.energyNorm_conjTranspose_mul_self hRR.symm, Matrix.aeval_toEuclideanLin_eq,
    Matrix.aeval_conj_diagonal hY_unit _ h1K_diag p, precondRhs_def]
  have hvec : R.toEuclideanLin
      ((Y * diagonal (fun i ↦ p.eval (1 + Complex.I * (ω i : ℂ))) * Y⁻¹).toEuclideanLin
        (H⁻¹.toEuclideanLin b)) =
      U.toEuclideanLin ((diagonal (fun i ↦ p.eval (1 + Complex.I * (ω i : ℂ)))).toEuclideanLin
        (Uᴴ.toEuclideanLin (R⁻¹.toEuclideanLin b))) := by
    have hmat : R * (Y * diagonal (fun i ↦ p.eval (1 + Complex.I * (ω i : ℂ))) * Y⁻¹ * H⁻¹) =
        U * (diagonal (fun i ↦ p.eval (1 + Complex.I * (ω i : ℂ))) * (Uᴴ * R⁻¹)) := by
      calc R * (Y * diagonal (fun i ↦ p.eval (1 + Complex.I * (ω i : ℂ))) * Y⁻¹ * H⁻¹)
          = (R * Y) * (diagonal (fun i ↦ p.eval (1 + Complex.I * (ω i : ℂ))) * (Y⁻¹ * H⁻¹)) := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i ↦ p.eval (1 + Complex.I * (ω i : ℂ))) * (Uᴴ * R⁻¹)) := by
            rw [hYinv_Hinv]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    congr 2
  rw [hvec, norm_unitary_toEuclideanLin hUY]
  have hd_le : ∀ i : I, ‖p.eval (1 + Complex.I * (ω i : ℂ))‖ ≤ M := fun i ↦
    hp_spec _ (hK_diag ▸ diag_mem_spectrum_conj hY_unit (fun j ↦ Complex.I * (ω j : ℂ)) i)
  refine (norm_diagonal_toEuclideanLin_le _ hM hd_le _).trans ?_
  rw [norm_unitary_toEuclideanLin hUstar_mem,
    Matrix.energyNorm_conjTranspose_mul_self hRinv_gram.symm]

/-- **$H$-unitary spectral polynomial bound for Rapoport's method**: over $\mathbb{C}$, for any
residual polynomial $p \in \mathcal{P}_k$ with $p(0) = 1$,
$$\|b - (H + S) x_k^R\|_{H^{-1}} \le \Bigl(\sup_{\mu \in \sigma(K)} |p(1 + \mu)|\Bigr)
\|b\|_{H^{-1}}.$$ -/
theorem energyNorm_sub_rapoportIterate_le_mul_sSup [Nonempty I] {H S : Matrix I I ℂ}
    (hH : H.PosDef) (hS : S = -Sᴴ) (b : EuclideanSpace ℂ I) (k : ℕ) {p : ℂ[X]}
    (hp : p ∈ Polynomial.residualPolySet ℂ k) :
    H⁻¹.energyNorm (b - (H + S).toEuclideanLin (rapoportIterate H S b k)) ≤
      sSup ((fun μ : ℂ ↦ ‖p.eval (1 + μ)‖) '' spectrum ℂ (precondSkew H S)) *
        H⁻¹.energyNorm b := by
  obtain ⟨Y, ω, hY_unit, -, -, hK_diag, -, -, hspec_mem⟩ :=
    exists_hUnitary_diagonalization_precondSkew hH hS
  let S_vals := (fun μ : ℂ ↦ ‖p.eval (1 + μ)‖) '' spectrum ℂ (precondSkew H S)
  have hspec_sub : spectrum ℂ (precondSkew H S) ⊆
      Set.range (fun i : I ↦ Complex.I * (ω i : ℂ)) := fun μ hμ ↦ by
    obtain ⟨_, i, rfl⟩ := hspec_mem μ hμ; exact ⟨i, rfl⟩
  have hfin : S_vals.Finite := ((Set.finite_range _).subset hspec_sub).image _
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hi₀ : Complex.I * (ω i₀ : ℂ) ∈ spectrum ℂ (precondSkew H S) :=
    hK_diag ▸ diag_mem_spectrum_conj hY_unit (fun j ↦ Complex.I * (ω j : ℂ)) i₀
  have hM_nn : 0 ≤ sSup S_vals :=
    (norm_nonneg _).trans (le_csSup hfin.bddAbove ⟨_, hi₀, rfl⟩)
  have hmin : H⁻¹.energyNorm (b - (H + S).toEuclideanLin (rapoportIterate H S b k)) ≤
      H.energyNorm ((aeval (1 + precondSkew H S).toEuclideanLin p) (precondRhs H b)) := by
    refine ((isLeast_residualPolySet_rapoportIterate hH hS b k).2 ⟨p, hp, rfl⟩).trans_eq ?_
    rw [energyNorm_inv_eq_energyNorm_toEuclideanLin hH.isHermitian hH.isUnit,
      aeval_one_add_precondSkew_precondRhs_eq hH.isUnit S b p]
  exact hmin.trans (energyNorm_aeval_one_add_precondSkew_le hH hS b hM_nn
    fun μ hμ ↦ le_csSup hfin.bddAbove ⟨μ, hμ, rfl⟩)

/-- **Rapoport convergence bound (5.6) over $\mathbb{C}$** (`[FreRus86]`;
`[SzyWid93, Thm. 4.3]`): when $H > 0$, $S = -S^*$, $\lambda > 0$, and every eigenvalue
$\mu \in \sigma(K)$ satisfies $|\mathrm{Im}(\mu)| \le \lambda$,
$$\|b - (H + S) x_k^R\|_{H^{-1}} \le
2 \left(\frac{\lambda}{\sqrt{1 + \lambda^2} + 1}\right)^k \|b\|_{H^{-1}}.$$ -/
theorem energyNorm_sub_rapoportIterate_le {H S : Matrix I I ℂ} (hH : H.PosDef) (hS : S = -Sᴴ)
    {lam : ℝ} (hlam : 0 < lam)
    (hspec : ∀ μ ∈ spectrum ℂ (precondSkew H S), |μ.im| ≤ lam)
    (b : EuclideanSpace ℂ I) (k : ℕ) :
    H⁻¹.energyNorm (b - (H + S).toEuclideanLin (rapoportIterate H S b k)) ≤
      2 * (lam / (Real.sqrt (1 + lam ^ 2) + 1)) ^ k * H⁻¹.energyNorm b := by
  obtain ⟨p, hp, hp_bd⟩ := exists_freund_ruscheweyh_poly_rcLike ℂ hlam k
  let p_c := p.map (algebraMap ℝ ℂ)
  have hmin : H⁻¹.energyNorm (b - (H + S).toEuclideanLin (rapoportIterate H S b k)) ≤
      H.energyNorm ((aeval (1 + precondSkew H S).toEuclideanLin p_c) (precondRhs H b)) := by
    refine ((isLeast_residualPolySet_rapoportIterate hH hS b k).2 ⟨p_c, hp, rfl⟩).trans_eq ?_
    rw [energyNorm_inv_eq_energyNorm_toEuclideanLin hH.isHermitian hH.isUnit,
      aeval_one_add_precondSkew_precondRhs_eq hH.isUnit S b p_c]
  obtain ⟨_, _, -, -, -, -, -, -, hspec_re⟩ := exists_hUnitary_diagonalization_precondSkew hH hS
  refine hmin.trans (energyNorm_aeval_one_add_precondSkew_le hH hS b (by positivity) fun μ hμ ↦ ?_)
  have hre0 : μ.re = 0 := (hspec_re μ hμ).1
  have hμ_eq : 1 + μ = 1 + Complex.I * (μ.im : ℂ) := by apply Complex.ext <;> simp [hre0]
  rw [hμ_eq]
  exact hp_bd μ.im (abs_le.mp (hspec μ hμ))

/-- **Rapoport convergence bound (5.6) over $\mathbb{R}$**: when $H > 0$,
$S = -S^T$, $\lambda > 0$, and every complex eigenvalue $\mu$ of $K = H^{-1} S$ satisfies
$|\mathrm{Im}(\mu)| \le \lambda$,
$$\|b - (H + S) x_k^R\|_{H^{-1}} \le
2 \left(\frac{\lambda}{\sqrt{1 + \lambda^2} + 1}\right)^k \|b\|_{H^{-1}}.$$ -/
theorem energyNorm_sub_rapoportIterate_real_le {H S : Matrix I I ℝ} (hH : H.PosDef)
    (hS : S = -Sᵀ) {lam : ℝ} (hlam : 0 < lam)
    (hspec : ∀ μ ∈ spectrum ℂ ((precondSkew H S).map (algebraMap ℝ ℂ)), |μ.im| ≤ lam)
    (b : EuclideanSpace ℝ I) (k : ℕ) :
    H⁻¹.energyNorm (b - (H + S).toEuclideanLin (rapoportIterate H S b k)) ≤
      2 * (lam / (Real.sqrt (1 + lam ^ 2) + 1)) ^ k * H⁻¹.energyNorm b := by
  have hS' : S = -Sᴴ := by rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  obtain ⟨p, hp, hp_bd⟩ := exists_freund_ruscheweyh_poly hlam k
  have hmin : H⁻¹.energyNorm (b - (H + S).toEuclideanLin (rapoportIterate H S b k)) ≤
      H.energyNorm ((aeval (1 + precondSkew H S).toEuclideanLin p) (precondRhs H b)) := by
    refine ((isLeast_residualPolySet_rapoportIterate hH hS' b k).2 ⟨p, hp, rfl⟩).trans_eq ?_
    rw [energyNorm_inv_eq_energyNorm_toEuclideanLin hH.isHermitian hH.isUnit,
      aeval_one_add_precondSkew_precondRhs_eq hH.isUnit S b p]
  let R := CFC.sqrt H
  let J := symmetrizedSkew H S
  let JC : Matrix I I ℂ := J.map (algebraMap ℝ ℂ)
  have hR_unit : IsUnit R := isUnit_cfcSqrt_of_posDef hH
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR_unit
  have hRh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hRR : Rᴴ * R = H := by rw [hRh.eq, CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  have hRinv_gram : (R⁻¹)ᴴ * R⁻¹ = H⁻¹ := by
    rw [conjTranspose_nonsing_inv, hRh.eq, ← Matrix.mul_inv_rev,
      CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  have h1J_conj : 1 + precondSkew H S = R⁻¹ * (1 + J) * R := by
    rw [precondSkew_eq_inv_cfcSqrt_mul_symmetrizedSkew_mul hH S]
    change 1 + R⁻¹ * J * R = R⁻¹ * (1 + J) * R
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, nonsing_inv_mul R hdetR]
  have hpoly_conj : R * aeval (1 + precondSkew H S) p * H⁻¹ = aeval (1 + J) p * R⁻¹ := by
    have haeval : ∀ q : ℝ[X], aeval (1 + precondSkew H S) q = R⁻¹ * aeval (1 + J) q * R :=
      fun q ↦ by
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          rw [map_add, map_add, ih₁, ih₂, Matrix.mul_add, Matrix.add_mul]
        | monomial n c =>
          have hpow : ∀ m : ℕ, (1 + precondSkew H S) ^ m = R⁻¹ * (1 + J) ^ m * R := fun m ↦ by
            induction m with
            | zero => simp [nonsing_inv_mul R hdetR]
            | succ m ihm =>
              rw [pow_succ, ihm, h1J_conj]
              calc R⁻¹ * (1 + J) ^ m * R * (R⁻¹ * (1 + J) * R)
                  = R⁻¹ * (1 + J) ^ m * (R * R⁻¹) * (1 + J) * R := by
                    simp only [Matrix.mul_assoc]
                _ = R⁻¹ * (1 + J) ^ (m + 1) * R := by
                    rw [mul_nonsing_inv R hdetR, Matrix.mul_one, pow_succ]
                    simp only [Matrix.mul_assoc]
          simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul, hpow n]
    rw [haeval p, show H⁻¹ = R⁻¹ * R⁻¹ by
      rw [← CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg, Matrix.mul_inv_rev]]
    calc R * (R⁻¹ * aeval (1 + J) p * R) * (R⁻¹ * R⁻¹)
        = (R * R⁻¹) * aeval (1 + J) p * (R * R⁻¹) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = aeval (1 + J) p * R⁻¹ := by
          rw [mul_nonsing_inv R hdetR, Matrix.one_mul, Matrix.mul_one]
  let v : EuclideanSpace ℝ I := R⁻¹.toEuclideanLin b
  let vC : EuclideanSpace ℂ I := WithLp.toLp 2 fun i ↦ (v.ofLp i : ℂ)
  have hv_norm : ‖vC‖ = H⁻¹.energyNorm b := by
    rw [Matrix.energyNorm_conjTranspose_mul_self hRinv_gram.symm,
      show R⁻¹.toEuclideanLin b = v from rfl, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [vC]
  have hlhs_norm : H.energyNorm ((aeval (1 + precondSkew H S).toEuclideanLin p) (precondRhs H b)) =
      ‖(aeval (1 + JC).toEuclideanLin (p.map (algebraMap ℝ ℂ))) vC‖ := by
    rw [Matrix.energyNorm_conjTranspose_mul_self hRR.symm, Matrix.aeval_toEuclideanLin_eq,
      precondRhs_def, Matrix.aeval_toEuclideanLin_eq]
    have hvec_r : R.toEuclideanLin
        ((aeval (1 + precondSkew H S) p).toEuclideanLin (H⁻¹.toEuclideanLin b)) =
        (aeval (1 + J) p).toEuclideanLin v := by
      dsimp only [v]
      simpa only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
        using congr_arg (fun M : Matrix I I ℝ ↦ M.toEuclideanLin b) hpoly_conj
    rw [hvec_r, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    have hmap_poly : (aeval (1 + J) p).map (algebraMap ℝ ℂ) =
        aeval (1 + JC) (p.map (algebraMap ℝ ℂ)) := by
      let φ : Matrix I I ℝ →+* Matrix I I ℂ := (algebraMap ℝ ℂ).mapMatrix
      have hφ1J : φ (1 + J) = 1 + JC := by rw [map_add, map_one]; rfl
      change φ (p.eval₂ (algebraMap ℝ (Matrix I I ℝ)) (1 + J)) =
        (p.map (algebraMap ℝ ℂ)).eval₂ (algebraMap ℂ (Matrix I I ℂ)) (1 + JC)
      rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, hφ1J]
      congr 1; ext r i j; by_cases hij : i = j <;> simp [φ, Algebra.algebraMap_eq_smul_one, hij]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hentry : ((aeval (1 + JC) (p.map (algebraMap ℝ ℂ))).toEuclideanLin vC).ofLp i =
        (((aeval (1 + J) p).toEuclideanLin v).ofLp i : ℂ) := by
      rw [← hmap_poly]
      simp [vC, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
    rw [hentry, Complex.norm_real]
  have hJC_skew : JC = -JCᴴ := by
    have hJt : Jᵀ = -J := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact conjTranspose_symmetrizedSkew H hS'
    ext i j
    have hij : J i j = -J j i := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hJt j) i
    simp [JC, hij]
  have hspec_JC : spectrum ℂ JC = spectrum ℂ ((precondSkew H S).map (algebraMap ℝ ℂ)) := by
    let φ : Matrix I I ℝ →+* Matrix I I ℂ := (algebraMap ℝ ℂ).mapMatrix
    have hRinvR : φ R⁻¹ * φ R = 1 := by rw [← map_mul, nonsing_inv_mul R hdetR, map_one]
    have hK_map : (precondSkew H S).map (algebraMap ℝ ℂ) = φ R⁻¹ * JC * φ R := by
      change φ (precondSkew H S) = _
      rw [precondSkew_eq_inv_cfcSqrt_mul_symmetrizedSkew_mul hH S, map_mul, map_mul]; rfl
    rw [hK_map]
    ext μ; simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
    have hfac : algebraMap ℂ (Matrix I I ℂ) μ - φ R⁻¹ * JC * φ R =
        φ R⁻¹ * (algebraMap ℂ (Matrix I I ℂ) μ - JC) * φ R := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hRinvR]
    have hdet1 : (φ R⁻¹).det * (φ R).det = 1 := by rw [← det_mul, hRinvR, det_one]
    rw [hfac, det_mul, det_mul, mul_right_comm, hdet1, one_mul]
  have hc_bd := energyNorm_aeval_one_add_precondSkew_le (H := (1 : Matrix I I ℂ)) (S := JC)
    Matrix.PosDef.one hJC_skew vC (M := 2 * (lam / (Real.sqrt (1 + lam ^ 2) + 1)) ^ k)
    (by positivity) (fun μ hμ ↦ by
      rw [precondSkew_one_left] at hμ
      obtain ⟨_, _, -, -, -, -, -, -, hre⟩ :=
        exists_hUnitary_diagonalization_precondSkew Matrix.PosDef.one hJC_skew
      have hre0 : μ.re = 0 := (hre μ (by rwa [precondSkew_one_left])).1
      have hμ_eq : 1 + μ = 1 + Complex.I * (μ.im : ℂ) := by apply Complex.ext <;> simp [hre0]
      rw [hμ_eq]
      exact hp_bd μ.im (abs_le.mp (hspec μ (hspec_JC ▸ hμ))))
  rw [precondSkew_one_left, precondRhs_one, Matrix.energyNorm_one, inv_one,
    Matrix.energyNorm_one, hv_norm] at hc_bd
  exact hmin.trans (hlhs_norm.le.trans hc_bd)

end SpectralAndRapoportBound
end FreundRuscheweyhAndBound

end Papers.arxiv_2111_05616
