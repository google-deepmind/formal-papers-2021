module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2109_10136.LaurentRemainder
public import Papers.arxiv_2109_10136.PropGene

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Basic
import Papers.arxiv_2109_10136.SiegelLemma

/-!
# Construction of the Non-Explicit Rational Function via Mixed Siegel's Lemma

Formalization of Sections 3.1 and 3.5 (Theorem 4 and the mixed Siegel's lemma construction,
lines 625–660 and 1055–1135) of Stéphane Fischler, *Linear independence of odd zeta values using
Siegel's lemma* (`arXiv:2109.10136v3`, `siegel_arxiv_v3.tex`). All results in this module are
proved under standard Lean axioms.

Given `a : ℕ` and `ω, Ω, r : ℚ` with `1 ≤ ω ≤ Ω < a` and `1 ≤ r`, we construct for every
admissible `n : ℕ` (`r n, ω n, Ω n ∈ ℕ`) a nonzero integer table `c_{i, j}` via mixed Siegel's
lemma, translating vanishing of the first `ω n - 1` Laurent coefficients into homogeneous integer
equations via `P_{k, 1}(1) = R_n^{(k-1)}(1)` and bounding Laurent coefficients up to `Ω n - 1`.

## Main declarations
- `Papers.arxiv_2109_10136.iteratedDeriv_logRemFn_one`,
  `Papers.arxiv_2109_10136.fischler_rivoal_vanishing_tfae`.
- `Papers.arxiv_2109_10136.chiConst`, `Papers.arxiv_2109_10136.ratScaleNat`,
  `Papers.arxiv_2109_10136.IsAdmissibleStep`,
  `Papers.arxiv_2109_10136.admissibleStepSet_infinite`.
- `Papers.arxiv_2109_10136.siegelCoeff`, `Papers.arxiv_2109_10136.theorem_four_siegel`.

## Source correspondence
- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Sections 3.1 and 3.5, Theorem 4 and the
  derivative/linear-system equations, lines 625–660 and 1055–1135).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2109_10136

open Asymptotics Filter Topology

/-! ## Part 1: Five-Way Vanishing Equivalence and Homogeneous Integer Linear System -/

private lemma eval_initPoly_ratCast_eq_eval_polyP (n : ℕ) (c : ℕ → ℕ → ℤ) (i : ℕ) (w : ℂ) :
    ((initPoly n (fun i' j' ↦ (c i' j' : ℚ)) i).map (Rat.castHom ℂ)).eval w =
      ((polyP n c i).map (Int.castRingHom ℂ)).eval w := by
  rw [eval_map_polyP, initPoly_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_monomial, Polynomial.eval_monomial]; simp

/-- Identity `(logRemFn a n c)^{(k - 1)}(1) = evalDiffPos a n c k 1 1` for `1 ≤ k`. -/
theorem iteratedDeriv_logRemFn_one (a n : ℕ) (c : ℕ → ℕ → ℤ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv (k - 1) (logRemFn a n c) 1 =
      evalDiffPos a n (fun i j ↦ (c i j : ℚ)) k 1 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hfn : logRemFn 0 n c = fun _ ↦ 0 := by funext w; simp [logRemFn_def]
    rw [hfn, iteratedDeriv_const, evalDiffPos_def,
      clearedPolyPos_eq_zero_of_gt 0 n _ k Nat.zero_lt_one]
    simp only [Polynomial.map_zero, Polynomial.eval_zero, zero_div]; split_ifs <;> rfl
  · have hfn : logRemFn a n c = fun w ↦ ∑ i ∈ Finset.Icc 1 a,
        ((initPoly n (fun i' j' ↦ (c i' j' : ℚ)) i).map (Rat.castHom ℂ)).eval w *
          (-1 : ℂ) ^ (i - 1) * (Complex.log w) ^ (i - 1) / ((i - 1).factorial : ℂ) := by
      funext w; rw [logRemFn_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [eval_initPoly_ratCast_eq_eval_polyP]
    rw [hfn, iteratedDeriv_logRem_one a n (fun i' j' ↦ (c i' j' : ℚ)) ha hk, evalDiffPos_def]
    simp

/-- Equivalence of `evalDiffPos a n c k 1 1 = 0` (`1 ≤ k`) and the cleared integer equation. -/
theorem evalDiffPos_one_eq_zero_iff_sum_thetaIntCoeff_eq_zero (a n : ℕ) (c : ℕ → ℕ → ℤ)
    {k : ℕ} (hk : 1 ≤ k) :
    evalDiffPos a n (fun i j ↦ (c i j : ℚ)) k 1 1 = 0 ↔
      ∑ i' ∈ Finset.Icc 1 a, ∑ j' ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n + 1), thetaIntCoeff a n 0 0 k 1 j i' j') * c i' j' = 0 := by
  let cQ : ℕ → ℕ → ℚ := fun i j ↦ (c i j : ℚ)
  have heval : evalDiffPos a n cQ k 1 1 =
      (((∑ j ∈ Finset.range (n + 1), (clearedPolyPos a n cQ k 1).coeff j : ℚ) : ℂ)) := by
    rw [evalDiffPos_def, one_pow, div_one, eval_clearedPolyPos_one_eq_sum]; push_cast; rfl
  rw [heval, Rat.cast_eq_zero]
  let S_int : ℤ := ∑ i' ∈ Finset.Icc 1 a, ∑ j' ∈ Finset.range (n + 1),
    (∑ j ∈ Finset.range (n + 1), thetaIntCoeff a n 0 0 k 1 j i' j') * c i' j'
  let D : ℚ := (deltaDenom a n k : ℚ) / ((k - 1).factorial : ℚ)
  have hD_pos : 0 < D := div_pos (by exact_mod_cast deltaDenom_pos a n k)
    (by exact_mod_cast Nat.factorial_pos (k - 1))
  have hident : D * ∑ j ∈ Finset.range (n + 1), (clearedPolyPos a n cQ k 1).coeff j =
      (S_int : ℚ) := by
    have hcoeff : ∀ j ∈ Finset.range (n + 1), D * (clearedPolyPos a n cQ k 1).coeff j =
        ∑ i' ∈ Finset.Icc 1 a, ∑ j' ∈ Finset.range (n + 1),
          (thetaIntCoeff a n 0 0 k 1 j i' j' : ℚ) * (c i' j' : ℚ) := fun j _ ↦ by
      rw [clearedPolyPos_coeff_eq_sum_thetaCoeff a n 0 0 cQ k le_rfl j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by
        rw [← mul_assoc, ← cast_thetaIntCoeff a n 0 0 hk 1 j i' j']
    rw [Finset.mul_sum, Finset.sum_congr rfl hcoeff, Finset.sum_comm]
    simp only [S_int, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun i' _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm)
  refine ⟨fun h0 ↦ Int.cast_eq_zero.mp (by rw [← hident, h0, mul_zero]), fun hS0 ↦ ?_⟩
  exact (mul_eq_zero.mp (hident.trans (by exact_mod_cast hS0))).resolve_left hD_pos.ne'

/-- Five-way equivalence relating decay of `ratFn` at infinity, vanishing of `laurentCoeff`,
decay of `logRemFn` at `1`, vanishing of its derivatives at `1`, and `evalDiffPos` at `1`. -/
theorem fischler_rivoal_vanishing_tfae (a n M : ℕ) (c : ℕ → ℕ → ℤ) (hM : 1 ≤ M) :
    List.TFAE
      [(fun t : ℂ ↦ ratFn a n c t) =O[Bornology.cobounded ℂ] (fun t : ℂ ↦ t ^ (-(M : ℤ))),
       ∀ d, 1 ≤ d → d < M → laurentCoeff a n c d = 0,
       (fun z : ℂ ↦ logRemFn a n c z) =O[𝓝 1] (fun z : ℂ ↦ (z - 1) ^ (M - 1)),
       ∀ k, 1 ≤ k → k < M → iteratedDeriv (k - 1) (logRemFn a n c) 1 = 0,
       ∀ k, 1 ≤ k → k < M → evalDiffPos a n (fun i j ↦ (c i j : ℚ)) k 1 1 = 0] := by
  have h23 := laurentCoeff_eq_zero_iff_logRemFn_isBigO a n M c hM
  have h45 : (∀ k, 1 ≤ k → k < M → iteratedDeriv (k - 1) (logRemFn a n c) 1 = 0) ↔
      (∀ k, 1 ≤ k → k < M → evalDiffPos a n (fun i j ↦ (c i j : ℚ)) k 1 1 = 0) :=
    forall_congr' fun k ↦ imp_congr_right fun hk1 ↦ imp_congr_right fun _ ↦ by
      rw [iteratedDeriv_logRemFn_one a n c hk1]
  rw [List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨(ratFn_isBigO_cobounded_iff_laurentCoeff_eq_zero a n M c hM).symm, h23,
    h23.symm.trans (laurentCoeff_eq_zero_iff_iteratedDeriv_logRemFn_eq_zero a n M c hM),
    h45, List.tfae_singleton _⟩

/-- Equivalence of `laurentCoeff` vanishing (`1 ≤ d < M`) and the integer linear system. -/
theorem laurentCoeff_eq_zero_iff_sum_thetaIntCoeff_eq_zero (a n M : ℕ) (c : ℕ → ℕ → ℤ)
    (hM : 1 ≤ M) :
    (∀ d, 1 ≤ d → d < M → laurentCoeff a n c d = 0) ↔
      ∀ k, 1 ≤ k → k < M →
        ∑ i' ∈ Finset.Icc 1 a, ∑ j' ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (n + 1), thetaIntCoeff a n 0 0 k 1 j i' j') * c i' j' = 0 := by
  rw [laurentCoeff_eq_zero_iff_iteratedDeriv_logRemFn_eq_zero a n M c hM]
  refine forall_congr' fun k ↦ imp_congr_right fun hk1 ↦ imp_congr_right fun _ ↦ ?_
  rw [iteratedDeriv_logRemFn_one a n c hk1,
    evalDiffPos_one_eq_zero_iff_sum_thetaIntCoeff_eq_zero a n c hk1]

private lemma ratFn_isBigO_cobounded_zero (a n : ℕ) (c : ℕ → ℕ → ℤ) :
    (fun t : ℂ ↦ ratFn a n c t) =O[Bornology.cobounded ℂ] (fun t : ℂ ↦ t ^ (-(0 : ℤ))) := by
  have h1 : (fun t : ℂ ↦ ratFn a n c t) =O[Bornology.cobounded ℂ]
      (fun t : ℂ ↦ t ^ (-(1 : ℤ))) :=
    (ratFn_isBigO_cobounded_iff_laurentCoeff_eq_zero a n 1 c le_rfl).mp fun _ hd1 hdlt ↦ by omega
  refine h1.trans ?_; rw [← comap_norm_atTop, isBigO_iff]; refine ⟨1, eventually_comap.mpr ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr t ht
  subst ht; simp only [neg_zero, zpow_zero, norm_one, one_mul, zpow_neg, zpow_one, norm_inv]
  exact inv_le_one_of_one_le₀ hr

/-! ## Part 2: Growth Base Constant `chiConst` and Admissible Step Indices -/

/-- Growth base constant
`\exp((\omega \log 2 + 3 \omega^2 + \omega^2 \log(a + 1) + \frac{1}{2} \Omega^2 \log r) /
(a - \omega))` governing the coefficient and Laurent-remainder bounds. -/
noncomputable def chiConst (a : ℕ) (ω Ω r : ℝ) : ℝ :=
  Real.exp (((ω * Real.log 2 + 3 * ω ^ 2 + ω ^ 2 * Real.log ((a : ℝ) + 1) +
    (1 / 2 : ℝ) * Ω ^ 2 * Real.log r) / ((a : ℝ) - ω)))

/-- Unfolding equation for `Papers.arxiv_2109_10136.chiConst`. -/
theorem chiConst_def (a : ℕ) (ω Ω r : ℝ) :
    chiConst a ω Ω r =
      Real.exp (((ω * Real.log 2 + 3 * ω ^ 2 + ω ^ 2 * Real.log ((a : ℝ) + 1) +
        (1 / 2 : ℝ) * Ω ^ 2 * Real.log r) / ((a : ℝ) - ω))) := by rfl

/-- Strict positivity of `Papers.arxiv_2109_10136.chiConst`. -/
theorem chiConst_pos (a : ℕ) (ω Ω r : ℝ) : 0 < chiConst a ω Ω r := Real.exp_pos _

/-- Logarithm of `Papers.arxiv_2109_10136.chiConst`. -/
@[simp]
theorem log_chiConst (a : ℕ) (ω Ω r : ℝ) :
    Real.log (chiConst a ω Ω r) =
      (ω * Real.log 2 + 3 * ω ^ 2 + ω ^ 2 * Real.log ((a : ℝ) + 1) +
        (1 / 2 : ℝ) * Ω ^ 2 * Real.log r) / ((a : ℝ) - ω) := by
  rw [chiConst_def, Real.log_exp]

/-- When `1 ≤ ω < a` and `1 ≤ r`, the growth constant `chiConst a ω Ω r` strictly exceeds `1`. -/
theorem one_lt_chiConst {a : ℕ} {ω Ω r : ℝ} (hω : 1 ≤ ω) (hωa : ω < (a : ℝ)) (hr : 1 ≤ r) :
    1 < chiConst a ω Ω r := by
  rw [chiConst_def, Real.one_lt_exp_iff]
  have h1 : 0 ≤ ω * Real.log 2 :=
    mul_nonneg (zero_le_one.trans hω) (Real.log_nonneg (by norm_num))
  have h2 : 0 < 3 * ω ^ 2 := by have : 0 < ω := zero_lt_one.trans_le hω; positivity
  have h3 : 0 ≤ ω ^ 2 * Real.log ((a : ℝ) + 1) :=
    mul_nonneg (sq_nonneg ω) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) a]))
  have h4 : 0 ≤ (1 / 2 : ℝ) * Ω ^ 2 * Real.log r :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Ω)) (Real.log_nonneg hr)
  exact div_pos (by linarith) (sub_pos.mpr hωa)

/-- Natural-number value `(q * n).num.toNat` of `q * n` for `q : ℚ` and `n : ℕ`. -/
def ratScaleNat (q : ℚ) (n : ℕ) : ℕ := (q * (n : ℚ)).num.toNat

/-- Unfolding equation for `Papers.arxiv_2109_10136.ratScaleNat`. -/
theorem ratScaleNat_def (q : ℚ) (n : ℕ) : ratScaleNat q n = (q * (n : ℚ)).num.toNat := by rfl

/-- Evaluation of `Papers.arxiv_2109_10136.ratScaleNat` at `0`. -/
@[simp]
theorem ratScaleNat_zero (q : ℚ) : ratScaleNat q 0 = 0 := by simp [ratScaleNat_def]

/-- Coercion of `ratScaleNat q n` to `ℤ` when `0 ≤ q`. -/
theorem cast_ratScaleNat_int {q : ℚ} (hq : 0 ≤ q) (n : ℕ) :
    (ratScaleNat q n : ℤ) = (q * (n : ℚ)).num :=
  Int.toNat_of_nonneg (Rat.num_nonneg.mpr (mul_nonneg hq (Nat.cast_nonneg n)))

/-- Coercion of `ratScaleNat q n` to `ℚ` when `0 ≤ q` and `(q * n).den = 1`. -/
theorem cast_ratScaleNat_rat {q : ℚ} {n : ℕ} (hq : 0 ≤ q) (hden : (q * (n : ℚ)).den = 1) :
    (ratScaleNat q n : ℚ) = q * (n : ℚ) := by
  rw [← Int.cast_natCast, cast_ratScaleNat_int hq n]
  simpa [hden] using Rat.num_div_den (q * (n : ℚ))

/-- Coercion of `ratScaleNat q n` to `ℝ` when `0 ≤ q` and `(q * n).den = 1`. -/
theorem cast_ratScaleNat_real {q : ℚ} {n : ℕ} (hq : 0 ≤ q) (hden : (q * (n : ℚ)).den = 1) :
    (ratScaleNat q n : ℝ) = (q : ℝ) * (n : ℝ) := by
  simpa using congrArg (fun x : ℚ ↦ (x : ℝ)) (cast_ratScaleNat_rat hq hden)

/-- Admissibility condition requiring `r * n`, `ω * n`, and `Ω * n` to have denominator `1`. -/
def IsAdmissibleStep (ω Ω r : ℚ) (n : ℕ) : Prop :=
  (r * (n : ℚ)).den = 1 ∧ (ω * (n : ℚ)).den = 1 ∧ (Ω * (n : ℚ)).den = 1

/-- Unfolding equation for `Papers.arxiv_2109_10136.IsAdmissibleStep`. -/
theorem isAdmissibleStep_def (ω Ω r : ℚ) (n : ℕ) :
    IsAdmissibleStep ω Ω r n =
      ((r * (n : ℚ)).den = 1 ∧ (ω * (n : ℚ)).den = 1 ∧ (Ω * (n : ℚ)).den = 1) := by rfl

/-- Characterization of `Papers.arxiv_2109_10136.IsAdmissibleStep` via denominators in `ℚ`. -/
@[simp]
theorem isAdmissibleStep_iff {ω Ω r : ℚ} {n : ℕ} :
    IsAdmissibleStep ω Ω r n ↔
      (r * (n : ℚ)).den = 1 ∧ (ω * (n : ℚ)).den = 1 ∧ (Ω * (n : ℚ)).den = 1 := Iff.rfl

/-- Admissibility of `0` under `Papers.arxiv_2109_10136.IsAdmissibleStep`. -/
theorem isAdmissibleStep_zero (ω Ω r : ℚ) : IsAdmissibleStep ω Ω r 0 := by simp

/-- Equivalence between `IsAdmissibleStep ω Ω r n` and `r n, ω n, Ω n ∈ ℕ` when `r, ω, Ω ≥ 0`. -/
theorem isAdmissibleStep_iff_exists_nat {ω Ω r : ℚ} (hω : 0 ≤ ω) (hΩ : 0 ≤ Ω) (hr : 0 ≤ r)
    (n : ℕ) :
    IsAdmissibleStep ω Ω r n ↔
      ∃ rn ωn Ωn : ℕ, (r : ℝ) * (n : ℝ) = (rn : ℝ) ∧ (ω : ℝ) * (n : ℝ) = (ωn : ℝ) ∧
        (Ω : ℝ) * (n : ℝ) = (Ωn : ℝ) := by
  refine ⟨fun ⟨hdr, hdω, hdΩ⟩ ↦ ⟨ratScaleNat r n, ratScaleNat ω n, ratScaleNat Ω n,
    (cast_ratScaleNat_real hr hdr).symm, (cast_ratScaleNat_real hω hdω).symm,
    (cast_ratScaleNat_real hΩ hdΩ).symm⟩, fun ⟨rn, ωn, Ωn, hrn, hωn, hΩn⟩ ↦ ?_⟩
  have h_of_eq : ∀ (q : ℚ) (m : ℕ), (q : ℝ) * (n : ℝ) = (m : ℝ) → (q * (n : ℚ)).den = 1 := by
    intro q m hm
    rw [show q * (n : ℚ) = ((m : ℤ) : ℚ) from Rat.cast_injective (α := ℝ) (by simpa using hm)]
    rfl
  exact ⟨h_of_eq r rn hrn, h_of_eq ω ωn hωn, h_of_eq Ω Ωn hΩn⟩

private lemma mul_natCast_den_eq_one_of_dvd (q : ℚ) {m : ℕ} (hdvd : q.den ∣ m) :
    (q * (m : ℚ)).den = 1 := by
  rcases hdvd with ⟨k, rfl⟩
  rw [show q * ((q.den * k : ℕ) : ℚ) = ((q.num * (k : ℤ) : ℤ) : ℚ) by
    rw [Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]]; rfl

/-- Every multiple of `lcm (lcm r.den ω.den) Ω.den` satisfies `IsAdmissibleStep ω Ω r`. -/
theorem isAdmissibleStep_lcm_mul (ω Ω r : ℚ) (k : ℕ) :
    IsAdmissibleStep ω Ω r (Nat.lcm (Nat.lcm r.den ω.den) Ω.den * k) :=
  ⟨mul_natCast_den_eq_one_of_dvd r (((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)).trans
      (Nat.dvd_mul_right _ k)),
    mul_natCast_den_eq_one_of_dvd ω (((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans
      (Nat.dvd_mul_right _ k)),
    mul_natCast_den_eq_one_of_dvd Ω ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_mul_right _ k))⟩

/-- Infinitude of the set of admissible step indices `{n : ℕ | IsAdmissibleStep ω Ω r n}`. -/
theorem admissibleStepSet_infinite (ω Ω r : ℚ) :
    {n : ℕ | IsAdmissibleStep ω Ω r n}.Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro m
  exact ⟨_, isAdmissibleStep_lcm_mul ω Ω r (m + 1), (by omega : m < 1 * (m + 1)).trans_le
    (Nat.mul_le_mul_right (m + 1) (Nat.lcm_pos (Nat.lcm_pos r.den_pos ω.den_pos) Ω.den_pos))⟩

/-- Non-triviality (`NeBot`) of the filter `atTop ⊓ 𝓟 {n | IsAdmissibleStep ω Ω r n}`. -/
theorem admissibleStepFilter_neBot (ω Ω r : ℚ) :
    (Filter.atTop ⊓ Filter.principal {n : ℕ | IsAdmissibleStep ω Ω r n}).NeBot := by
  refine Filter.inf_principal_neBot_iff.mpr fun U hU ↦ ?_
  rcases Filter.mem_atTop_sets.mp hU with ⟨m, hm⟩
  exact ⟨_, hm _ ((one_mul m).symm.trans_le
    (Nat.mul_le_mul_right m (Nat.lcm_pos (Nat.lcm_pos r.den_pos ω.den_pos) Ω.den_pos))),
    isAdmissibleStep_lcm_mul ω Ω r m⟩

/-! ## Part 3: Application of Mixed Siegel's Lemma and Asymptotic Growth Bounds -/

private lemma two_le_of_params {a : ℕ} {ω Ω : ℚ} (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω) (hΩa : Ω < a) :
    2 ≤ a := by
  have : 1 < a := by exact_mod_cast hω1.trans_lt (hωΩ.trans_lt hΩa)
  omega

private lemma one_lt_chiConst_rat {a : ℕ} {ω Ω r : ℚ} (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω)
    (hΩa : Ω < a) (hr1 : 1 ≤ r) : 1 < chiConst a ω Ω r :=
  one_lt_chiConst (by exact_mod_cast hω1) (by exact_mod_cast hωΩ.trans_lt hΩa)
    (by exact_mod_cast hr1)

private lemma choose_le_succ_pow (m k : ℕ) : m.choose k ≤ (m + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact ((Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans_eq
      (Nat.choose_succ_right_eq m k)).trans
      ((Nat.mul_le_mul ih (by omega)).trans_eq (pow_succ (m + 1) k).symm)

private lemma two_mul_sum_range_sub (K : ℕ) :
    2 * ∑ j ∈ Finset.range K, (K - j) = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; linarith

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  calc Real.log x = Real.log ((Real.sqrt x) ^ 2) := by rw [Real.sq_sqrt hx.le]
    _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; ring
    _ ≤ 2 * (Real.sqrt x - 1) := by linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]
    _ ≤ 2 * Real.sqrt x := by linarith

private lemma sum_finProd_eq_sum_Icc_range {β : Type*} [AddCommMonoid β] (a n : ℕ)
    (f : ℕ → ℕ → β) :
    ∑ p : Fin (a * (n + 1)),
        f ((finProdFinEquiv.symm p).1.val + 1) (finProdFinEquiv.symm p).2.val =
      ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1), f i j := by
  rw [Equiv.sum_comp finProdFinEquiv.symm
      (fun uv : Fin a × Fin (n + 1) ↦ f (uv.1.val + 1) uv.2.val), Fintype.sum_prod_type,
    Fin.sum_univ_eq_sum_range (fun u ↦ ∑ v : Fin (n + 1), f (u + 1) v.val) a,
    Finset.sum_congr rfl fun u _ ↦ Fin.sum_univ_eq_sum_range (fun j ↦ f (u + 1) j) (n + 1)]
  refine Finset.sum_bij (fun u _ ↦ u + 1)
    (fun u hu ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hu; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
      by have := Finset.mem_Icc.mp hi; omega⟩) (fun _ _ ↦ rfl)

private def unpackCoeff (a n : ℕ) (x : Fin (a * (n + 1)) → ℤ) (i j : ℕ) : ℤ :=
  if h : 1 ≤ i ∧ i ≤ a ∧ j ≤ n then
    x (finProdFinEquiv (⟨i - 1, by omega⟩, ⟨j, by omega⟩))
  else 0

private lemma unpackCoeff_apply_in {a n : ℕ} (x : Fin (a * (n + 1)) → ℤ) (p : Fin (a * (n + 1))) :
    unpackCoeff a n x ((finProdFinEquiv.symm p).1.val + 1) (finProdFinEquiv.symm p).2.val =
      x p := by
  dsimp only [unpackCoeff]; split_ifs with h
  · congr 1; rw [← finProdFinEquiv.eq_symm_apply]; ext <;> simp
  · exfalso; exact h ⟨by omega, by omega, by omega⟩

private noncomputable def homogRowCoeff (a n k i' j' : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), thetaIntCoeff a n 0 0 k 1 j i' j'

private lemma abs_homogRowCoeff_le (a n : ℕ) {k : ℕ} (hk : 1 ≤ k) (i' j' : ℕ) :
    |(homogRowCoeff a n k i' j' : ℝ)| ≤
      (((n + 1) * k ^ a * 2 ^ n * deltaDenom a n k : ℕ) : ℝ) := by
  have hq : |(homogRowCoeff a n k i' j' : ℚ)| ≤
      (((n + 1) * k ^ a * 2 ^ n * deltaDenom a n k : ℕ) : ℚ) := by
    simp only [homogRowCoeff, Int.cast_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1), |(thetaIntCoeff a n 0 0 k 1 j i' j' : ℚ)| ≤
        ((k ^ a * 2 ^ n * deltaDenom a n k : ℕ) : ℚ) := fun j _ ↦ by
      rw [cast_thetaIntCoeff a n 0 0 hk 1 j i' j']
      exact abs_thetaCoeff_pos_le a n 0 0 hk le_rfl j i' j'
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring_nf; exact le_rfl
  have hz : |homogRowCoeff a n k i' j'| ≤
      (((n + 1) * k ^ a * 2 ^ n * deltaDenom a n k : ℕ) : ℤ) :=
    Int.cast_le (R := ℚ).mp (by simpa only [Int.cast_abs, Int.cast_natCast] using hq)
  simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℝ).mpr hz)

private def laurentRowCoeff (d i' j' : ℕ) : ℤ :=
  if i' ≤ d then
    (-1 : ℤ) ^ d * (-1 : ℤ) ^ i' * ((d - 1).choose (i' - 1) : ℤ) * (j' : ℤ) ^ (d - i')
  else 0

private lemma sum_laurentRowCoeff_eq (a n d : ℕ) (c : ℕ → ℕ → ℤ) :
    ∑ i' ∈ Finset.Icc 1 a, ∑ j' ∈ Finset.range (n + 1), laurentRowCoeff d i' j' * c i' j' =
      laurentCoeff a n c d := by
  rw [laurentCoeff_def, Finset.mul_sum]
  have hsplit : ∑ i' ∈ Finset.Icc 1 a,
        ∑ j' ∈ Finset.range (n + 1), laurentRowCoeff d i' j' * c i' j' =
      ∑ i' ∈ (Finset.Icc 1 a).filter (fun i' ↦ i' ≤ d),
        ∑ j' ∈ Finset.range (n + 1), laurentRowCoeff d i' j' * c i' j' := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i' hi' hnot ↦ ?_).symm
    have hgt : ¬ i' ≤ d := fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hi', hle⟩)
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [laurentRowCoeff, hgt]
  have hfilter : (Finset.Icc 1 a).filter (fun i' ↦ i' ≤ d) = Finset.Icc 1 (min a d) := by
    ext i'; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; tauto
  rw [hsplit, hfilter]
  refine Finset.sum_congr rfl fun i' hi' ↦ ?_
  have hle : i' ≤ d := (le_min_iff.mp (Finset.mem_Icc.mp hi').2).2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [laurentRowCoeff, hle, ↓reduceIte]; ring

private lemma abs_laurentRowCoeff_le {a n d i' j' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hia : i' ≤ a) (hj : j' ≤ n) :
    |(laurentRowCoeff d i' j' : ℝ)| ≤ ((d ^ a * n ^ d : ℕ) : ℝ) := by
  have hz : |laurentRowCoeff d i' j'| ≤ ((d ^ a * n ^ d : ℕ) : ℤ) := by
    dsimp only [laurentRowCoeff]; split_ifs with hle
    · rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, ← Int.natCast_pow,
        abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _),
        ← Int.natCast_mul]
      apply Int.ofNat_le.mpr
      have hch := choose_le_succ_pow (d - 1) (i' - 1)
      rw [Nat.sub_add_cancel hd] at hch
      exact Nat.mul_le_mul (hch.trans (Nat.pow_le_pow_right hd (by omega)))
        ((Nat.pow_le_pow_left hj (d - i')).trans (Nat.pow_le_pow_right hn (Nat.sub_le d i')))
    · rw [abs_zero]; exact Int.natCast_nonneg _
  simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℝ).mpr hz)

private def IsActiveSiegelInput (a : ℕ) (ω Ω r : ℚ) (n : ℕ) : Prop :=
  1 ≤ ω ∧ ω ≤ Ω ∧ Ω < (a : ℚ) ∧ 1 ≤ r ∧ 1 ≤ n ∧ IsAdmissibleStep ω Ω r n

private lemma active_param_bounds {a : ℕ} {ω Ω r : ℚ} {n : ℕ}
    (hact : IsActiveSiegelInput a ω Ω r n) :
    2 ≤ a ∧ 1 ≤ ratScaleNat ω n ∧ n ≤ ratScaleNat ω n ∧
      ratScaleNat ω n ≤ ratScaleNat Ω n ∧ ratScaleNat Ω n < a * n := by
  rcases hact with ⟨hω1, hωΩ, hΩa, _, hn1, _, hdω, hdΩ⟩
  have hω0 : 0 ≤ ω := zero_le_one.trans hω1
  have hΩ0 : 0 ≤ Ω := hω0.trans hωΩ
  have hn_le_ωn : n ≤ ratScaleNat ω n := Nat.cast_le (α := ℚ).mp <| by
    rw [cast_ratScaleNat_rat hω0 hdω]; exact le_mul_of_one_le_left (Nat.cast_nonneg n) hω1
  have hωn_le_Ωn : ratScaleNat ω n ≤ ratScaleNat Ω n := Nat.cast_le (α := ℚ).mp <| by
    rw [cast_ratScaleNat_rat hω0 hdω, cast_ratScaleNat_rat hΩ0 hdΩ]
    exact mul_le_mul_of_nonneg_right hωΩ (Nat.cast_nonneg n)
  have hΩn_lt : ratScaleNat Ω n < a * n := Nat.cast_lt (α := ℚ).mp <| by
    rw [cast_ratScaleNat_rat hΩ0 hdΩ, Nat.cast_mul]
    exact mul_lt_mul_of_pos_right hΩa (Nat.cast_pos.mpr (by omega))
  exact ⟨two_le_of_params hω1 hωΩ hΩa, by omega, hn_le_ωn, hωn_le_Ωn, hΩn_lt⟩

private noncomputable def siegelRowH {Ω : ℚ} (a : ℕ) (ω : ℚ) (n : ℕ)
    (m : Fin (ratScaleNat Ω n - 1)) : ℝ :=
  if m.val < ratScaleNat ω n - 1 then
    Real.sqrt ((a * (n + 1) : ℕ) : ℝ) *
      (((n + 1) * (m.val + 1) ^ a * 2 ^ n * deltaDenom a n (m.val + 1) : ℕ) : ℝ)
  else Real.sqrt ((a * (n + 1) : ℕ) : ℝ) * (((m.val + 1) ^ a * n ^ (m.val + 1) : ℕ) : ℝ)

private noncomputable def siegelRowG (Ω r : ℚ) (n : ℕ) (m : Fin (ratScaleNat Ω n - 1)) : ℝ :=
  (r : ℝ) ^ (ratScaleNat Ω n - (m.val + 1))

private noncomputable def siegelBoundX (a : ℕ) (ω Ω r : ℚ) (n : ℕ) : ℝ :=
  Real.sqrt ((a * (n + 1) : ℕ) : ℝ) *
    ((∏ m : Fin (ratScaleNat Ω n - 1) with m.val < ratScaleNat ω n - 1,
        siegelRowH (Ω := Ω) a ω n m) *
      (∏ m : Fin (ratScaleNat Ω n - 1) with ratScaleNat ω n - 1 ≤ m.val,
        siegelRowG Ω r n m)) ^
      ((1 : ℝ) / ((a * (n + 1) - (ratScaleNat ω n - 1) : ℕ) : ℝ))

private lemma siegelRowH_one_le {a : ℕ} {ω Ω r : ℚ} {n : ℕ}
    (hact : IsActiveSiegelInput a ω Ω r n) (m : Fin (ratScaleNat Ω n - 1)) :
    1 ≤ siegelRowH (Ω := Ω) a ω n m := by
  obtain ⟨ha2, _, _, _, _⟩ := active_param_bounds hact
  have hn1 : 1 ≤ n := hact.2.2.2.2.1
  have hsqrtN : 1 ≤ Real.sqrt ((a * (n + 1) : ℕ) : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Nat.mul_pos (by omega : 0 < a) (Nat.succ_pos n))
  dsimp only [siegelRowH]; split_ifs
  · have hpos : 1 ≤ (n + 1) * (m.val + 1) ^ a * 2 ^ n * deltaDenom a n (m.val + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) (Nat.pow_pos (Nat.succ_pos m.val)))
        (Nat.pow_pos (by norm_num))) (deltaDenom_pos a n (m.val + 1))
    exact one_le_mul_of_one_le_of_one_le hsqrtN (by exact_mod_cast hpos)
  · have hpos : 1 ≤ (m.val + 1) ^ a * n ^ (m.val + 1) :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos m.val)) (Nat.pow_pos (by omega))
    exact one_le_mul_of_one_le_of_one_le hsqrtN (by exact_mod_cast hpos)

private lemma siegelBoundX_ge_one {a : ℕ} {ω Ω r : ℚ} {n : ℕ}
    (hact : IsActiveSiegelInput a ω Ω r n) :
    1 ≤ siegelBoundX a ω Ω r n := by
  obtain ⟨ha2, _, _, _, _⟩ := active_param_bounds hact
  have hr1 : 1 ≤ r := hact.2.2.2.1
  have hsqrtN : 1 ≤ Real.sqrt ((a * (n + 1) : ℕ) : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Nat.mul_pos (by omega : 0 < a) (Nat.succ_pos n))
  have hPH : 1 ≤ ∏ m : Fin (ratScaleNat Ω n - 1) with m.val < ratScaleNat ω n - 1,
      siegelRowH (Ω := Ω) a ω n m := Finset.one_le_prod₀ fun m _ ↦ siegelRowH_one_le hact m
  have hPG : 1 ≤ ∏ m : Fin (ratScaleNat Ω n - 1) with ratScaleNat ω n - 1 ≤ m.val,
      siegelRowG Ω r n m := Finset.one_le_prod₀ fun _ _ ↦
    one_le_pow₀ (by exact_mod_cast hr1)
  exact one_le_mul_of_one_le_of_one_le hsqrtN
    (Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hPH hPG) (by positivity))

private lemma row_sqrt_sum_sq_le {N : ℕ} (v : Fin N → ℤ) {B : ℝ} (hB0 : 0 ≤ B)
    (hv : ∀ p : Fin N, |(v p : ℝ)| ≤ B) :
    Real.sqrt (∑ p : Fin N, (v p : ℝ) ^ 2) ≤ Real.sqrt (N : ℝ) * B := by
  have hsum : ∑ p : Fin N, (v p : ℝ) ^ 2 ≤ (N : ℝ) * B ^ 2 := by
    have hterm : ∀ p ∈ (Finset.univ : Finset (Fin N)), (v p : ℝ) ^ 2 ≤ B ^ 2 := fun p _ ↦ by
      rw [← sq_abs (v p : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hv p) 2
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum hterm
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hB0])

private lemma exists_active_siegel_vec {a : ℕ} {ω Ω r : ℚ} {n : ℕ}
    (hact : IsActiveSiegelInput a ω Ω r n) :
    ∃ c : ℕ → ℕ → ℤ,
      (∀ i j, ¬ (1 ≤ i ∧ i ≤ a ∧ j ≤ n) → c i j = 0) ∧
      (∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c i j ≠ 0) ∧
      (∀ d, 1 ≤ d → d < ratScaleNat ω n → laurentCoeff a n c d = 0) ∧
      (∀ i j, |(c i j : ℝ)| ≤ siegelBoundX a ω Ω r n) ∧
      (∀ d, d < ratScaleNat Ω n →
        |(laurentCoeff a n c d : ℝ)| ≤
          (r : ℝ) ^ ((d : ℤ) - (ratScaleNat Ω n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a *
            (Real.sqrt ((a * (n + 1) : ℕ) : ℝ) * siegelBoundX a ω Ω r n)) := by
  obtain ⟨ha2, hωn1, _, hωnΩn, hΩnan⟩ := active_param_bounds hact
  have hX_ge_one := siegelBoundX_ge_one hact
  have hr1 : 1 ≤ r := hact.2.2.2.1
  have hn1 : 1 ≤ n := hact.2.2.2.2.1
  have hMN : ratScaleNat Ω n - 1 < a * (n + 1) := by
    have : a * n < a * (n + 1) := by nlinarith
    omega
  have hM₀M : ratScaleNat ω n - 1 ≤ ratScaleNat Ω n - 1 := by omega
  let lam : Fin (ratScaleNat Ω n - 1) → Fin (a * (n + 1)) → ℤ := fun m p ↦
    if m.val < ratScaleNat ω n - 1 then
      homogRowCoeff a n (m.val + 1) ((finProdFinEquiv.symm p).1.val + 1)
        (finProdFinEquiv.symm p).2.val
    else
      laurentRowCoeff (m.val + 1) ((finProdFinEquiv.symm p).1.val + 1)
        (finProdFinEquiv.symm p).2.val
  have hH_norm : ∀ m : Fin (ratScaleNat Ω n - 1),
      Real.sqrt (∑ p : Fin (a * (n + 1)), (lam m p : ℝ) ^ 2) ≤ siegelRowH (Ω := Ω) a ω n m := by
    intro m; by_cases hm : m.val < ratScaleNat ω n - 1
    · simp only [siegelRowH, hm, ↓reduceIte]
      refine row_sqrt_sum_sq_le (lam m) (Nat.cast_nonneg _) fun p ↦ ?_
      simp only [lam, hm, ↓reduceIte]; exact abs_homogRowCoeff_le a n (by omega) _ _
    · simp only [siegelRowH, hm, ↓reduceIte]
      refine row_sqrt_sum_sq_le (lam m) (Nat.cast_nonneg _) fun p ↦ ?_
      simp only [lam, hm, ↓reduceIte]
      let uv := finProdFinEquiv.symm p
      exact abs_laurentRowCoeff_le hn1 (by omega) (by omega : uv.1.val + 1 ≤ a)
        (Nat.lt_succ_iff.mp uv.2.isLt)
  obtain ⟨x, hx0, hhomog, hinhomog, hbox⟩ :=
    siegel_lemma_mixed_abs hMN hM₀M lam (siegelRowH (Ω := Ω) a ω n) (siegelRowG Ω r n)
      (siegelRowH_one_le hact) hH_norm (fun _ _ ↦ one_le_pow₀ (by exact_mod_cast hr1))
  let c : ℕ → ℕ → ℤ := unpackCoeff a n x
  have hc_nz : ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c i j ≠ 0 := by
    rcases Function.ne_iff.mp hx0 with ⟨p, hp⟩
    let uv := finProdFinEquiv.symm p
    refine ⟨uv.1.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      uv.2.val, Finset.mem_range.mpr uv.2.isLt, ?_⟩
    simpa only [c, uv, unpackCoeff_apply_in, Pi.zero_apply] using hp
  have hc_vanish : ∀ d, 1 ≤ d → d < ratScaleNat ω n → laurentCoeff a n c d = 0 := by
    rw [laurentCoeff_eq_zero_iff_sum_thetaIntCoeff_eq_zero a n (ratScaleNat ω n) c hωn1]
    intro k hk1 hklt
    have hm_lt : k - 1 < ratScaleNat ω n - 1 := by omega
    let m : Fin (ratScaleNat Ω n - 1) := ⟨k - 1, hm_lt.trans_le hM₀M⟩
    have hm0 := hhomog m hm_lt
    have hk_eq : m.val + 1 = k := by dsimp [m]; omega
    have h1 : ∀ p : Fin (a * (n + 1)), lam m p * x p =
        homogRowCoeff a n k ((finProdFinEquiv.symm p).1.val + 1) (finProdFinEquiv.symm p).2.val *
        c ((finProdFinEquiv.symm p).1.val + 1) (finProdFinEquiv.symm p).2.val := fun p ↦ by
      simp only [lam, show m.val < ratScaleNat ω n - 1 from hm_lt, ↓reduceIte, hk_eq, c,
        unpackCoeff_apply_in]
    simp_rw [h1] at hm0
    rw [sum_finProd_eq_sum_Icc_range a n
      (fun i' j' ↦ homogRowCoeff a n k i' j' * c i' j')] at hm0
    simpa [homogRowCoeff] using hm0
  have hc_box : ∀ i j, |(c i j : ℝ)| ≤ siegelBoundX a ω Ω r n := fun i j ↦ by
    dsimp only [c, unpackCoeff]; split_ifs
    · exact hbox _
    · simp only [Int.cast_zero, abs_zero]; exact zero_le_one.trans hX_ge_one
  have hc_laurent : ∀ d, d < ratScaleNat Ω n →
      |(laurentCoeff a n c d : ℝ)| ≤
        (r : ℝ) ^ ((d : ℤ) - (ratScaleNat Ω n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a *
          (Real.sqrt ((a * (n + 1) : ℕ) : ℝ) * siegelBoundX a ω Ω r n) := by
    intro d hdΩ
    have hr_pos : 0 < (r : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hr1)
    rcases Nat.eq_zero_or_pos d with rfl | hd1
    · rw [laurentCoeff_zero, Int.cast_zero, abs_zero]; positivity
    · by_cases hdω : d < ratScaleNat ω n
      · rw [hc_vanish d hd1 hdω, Int.cast_zero, abs_zero]; positivity
      · have hm_ge : ratScaleNat ω n - 1 ≤ d - 1 := by omega
        let m : Fin (ratScaleNat Ω n - 1) := ⟨d - 1, by omega⟩
        have hbd : |∑ i : Fin (a * (n + 1)), (lam m i : ℝ) * (x i : ℝ)| ≤
            siegelRowH (Ω := Ω) a ω n m * siegelBoundX a ω Ω r n / siegelRowG Ω r n m :=
          hinhomog m hm_ge
        have hd_eq : m.val + 1 = d := by dsimp [m]; omega
        have hnot_lt : ¬ m.val < ratScaleNat ω n - 1 := not_lt.mpr hm_ge
        have hsum_int : ∑ p : Fin (a * (n + 1)), lam m p * x p = laurentCoeff a n c d := by
          have h1 : ∀ p : Fin (a * (n + 1)), lam m p * x p =
              laurentRowCoeff d ((finProdFinEquiv.symm p).1.val + 1)
                (finProdFinEquiv.symm p).2.val *
              c ((finProdFinEquiv.symm p).1.val + 1) (finProdFinEquiv.symm p).2.val := fun p ↦ by
            simp only [lam, hnot_lt, ↓reduceIte, hd_eq, c, unpackCoeff_apply_in]
          simp_rw [h1]
          rw [sum_finProd_eq_sum_Icc_range a n
            (fun i' j' ↦ laurentRowCoeff d i' j' * c i' j')]
          exact sum_laurentRowCoeff_eq a n d c
        have hsum_laur : ∑ p : Fin (a * (n + 1)), (lam m p : ℝ) * (x p : ℝ) =
            (laurentCoeff a n c d : ℝ) := by exact_mod_cast hsum_int
        have hH_eq : siegelRowH (Ω := Ω) a ω n m =
            Real.sqrt ((a * (n + 1) : ℕ) : ℝ) * ((d : ℝ) ^ a * (n : ℝ) ^ d) := by
          simp only [siegelRowH, hnot_lt, ↓reduceIte, hd_eq]; push_cast; ring
        have hG_eq : (siegelRowG Ω r n m)⁻¹ = (r : ℝ) ^ ((d : ℤ) - (ratScaleNat Ω n : ℤ)) := by
          have hexp : (d : ℤ) - (ratScaleNat Ω n : ℤ) = -((ratScaleNat Ω n - d : ℕ) : ℤ) := by
            omega
          simp only [siegelRowG, hd_eq, hexp, zpow_neg, zpow_natCast]
        rw [hsum_laur, hH_eq, div_eq_mul_inv, hG_eq] at hbd
        exact hbd.trans_eq (by ring)
  exact ⟨c, fun i j hout ↦ by simp [c, unpackCoeff, hout], hc_nz, hc_vanish, hc_box, hc_laurent⟩

/-- Non-explicit integer coefficient table `c_{n, i, j}` constructed via the mixed Siegel lemma
when `1 ≤ ω ≤ Ω < a`, `1 ≤ r`, `1 ≤ n`, and `IsAdmissibleStep ω Ω r n`. -/
noncomputable def siegelCoeff (a : ℕ) (ω Ω r : ℚ) (n : ℕ) : ℕ → ℕ → ℤ := by
  classical
  exact if hact : IsActiveSiegelInput a ω Ω r n then
    Classical.choose (exists_active_siegel_vec hact)
  else fun i j ↦ if 1 ≤ a ∧ i = 1 ∧ j = 0 then 1 else 0

/-- Support property of `siegelCoeff`: coefficients vanish outside `1 ≤ i ≤ a` and `0 ≤ j ≤ n`. -/
theorem siegelCoeff_zero_of_out (a : ℕ) (ω Ω r : ℚ) (n : ℕ) {i j : ℕ}
    (hout : ¬ (1 ≤ i ∧ i ≤ a ∧ j ≤ n)) :
    siegelCoeff a ω Ω r n i j = 0 := by
  classical
  by_cases hact : IsActiveSiegelInput a ω Ω r n
  · simp only [siegelCoeff, hact, ↓reduceDIte]
    exact (Classical.choose_spec (exists_active_siegel_vec hact)).1 i j hout
  · simp only [siegelCoeff, hact, ↓reduceDIte]; split_ifs with h1
    · rcases h1 with ⟨ha1, rfl, rfl⟩; exfalso; exact hout ⟨le_rfl, ha1, Nat.zero_le n⟩
    · rfl

/-- Non-vanishing of `siegelCoeff` on `1 ≤ i ≤ a`, `0 ≤ j ≤ n` for every admissible `n : ℕ`. -/
theorem siegelCoeff_not_all_zero {a : ℕ} {ω Ω r : ℚ} (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω)
    (hΩa : Ω < a) (hr1 : 1 ≤ r) {n : ℕ} (hadm : IsAdmissibleStep ω Ω r n) :
    ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), siegelCoeff a ω Ω r n i j ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have ha1 : 1 ≤ a := (by omega : 1 ≤ 2).trans (two_le_of_params hω1 hωΩ hΩa)
    have hnot : ¬ IsActiveSiegelInput a ω Ω r 0 := fun h ↦ by have := h.2.2.2.2.1; omega
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ha1⟩, 0, Finset.mem_range.mpr Nat.zero_lt_one, ?_⟩
    simp [siegelCoeff, hnot, ha1]
  · have hact : IsActiveSiegelInput a ω Ω r n := ⟨hω1, hωΩ, hΩa, hr1, hn1, hadm⟩
    simp only [siegelCoeff, hact, ↓reduceDIte]
    exact (Classical.choose_spec (exists_active_siegel_vec hact)).2.1

/-- Vanishing of `laurentCoeff` for `1 ≤ d < ratScaleNat ω n` on `siegelCoeff`. -/
theorem siegelCoeff_laurentCoeff_eq_zero {a : ℕ} {ω Ω r : ℚ} (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω)
    (hΩa : Ω < a) (hr1 : 1 ≤ r) {n : ℕ} (hadm : IsAdmissibleStep ω Ω r n) :
    ∀ d, 1 ≤ d → d < ratScaleNat ω n → laurentCoeff a n (siegelCoeff a ω Ω r n) d = 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · intro d _ hdlt; rw [ratScaleNat_zero] at hdlt; omega
  · have hact : IsActiveSiegelInput a ω Ω r n := ⟨hω1, hωΩ, hΩa, hr1, hn1, hadm⟩
    simp only [siegelCoeff, hact, ↓reduceDIte]
    exact (Classical.choose_spec (exists_active_siegel_vec hact)).2.2.1

/-- Asymptotic decay `ratFn a n (siegelCoeff a ω Ω r n) t = O(t^{-ω n})` as `‖t‖ → ∞`. -/
theorem siegelCoeff_ratFn_isBigO {a : ℕ} {ω Ω r : ℚ} (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω)
    (hΩa : Ω < a) (hr1 : 1 ≤ r) {n : ℕ} (hadm : IsAdmissibleStep ω Ω r n) :
    (fun t : ℂ ↦ ratFn a n (siegelCoeff a ω Ω r n) t) =O[Bornology.cobounded ℂ]
      (fun t : ℂ ↦ t ^ (-(ratScaleNat ω n : ℤ))) := by
  rcases Nat.eq_zero_or_pos (ratScaleNat ω n) with h0 | hpos
  · rw [h0]; exact ratFn_isBigO_cobounded_zero a n (siegelCoeff a ω Ω r n)
  · exact (ratFn_isBigO_cobounded_iff_laurentCoeff_eq_zero a n (ratScaleNat ω n)
      (siegelCoeff a ω Ω r n) hpos).mp
      (siegelCoeff_laurentCoeff_eq_zero hω1 hωΩ hΩa hr1 hadm)

private noncomputable def siegelErrorConst (a : ℕ) (ω : ℚ) : ℝ :=
  4 * Real.sqrt (2 * (a : ℝ)) +
    ((ω : ℝ) * (((a + 2 : ℕ) : ℝ) * (2 * Real.sqrt (2 * (a : ℝ))))) / ((a : ℝ) - (ω : ℝ))

private lemma siegelErrorConst_nonneg {a : ℕ} {ω Ω : ℚ} (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω)
    (hΩa : Ω < a) : 0 ≤ siegelErrorConst a ω := by
  have : (0 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast zero_le_one.trans hω1
  have : 0 < (a : ℝ) - (ω : ℝ) := sub_pos.mpr (by exact_mod_cast hωΩ.trans_lt hΩa)
  dsimp only [siegelErrorConst]; positivity

private lemma log_sqrt_mul_siegelBoundX_le {a : ℕ} {ω Ω r : ℚ} {n : ℕ}
    (hact : IsActiveSiegelInput a ω Ω r n)
    (hdelta : ∀ k : ℕ, 1 ≤ k →
      ((deltaDenom a n k : ℕ) : ℝ) ≤ (Real.exp 3 * ((a : ℝ) + 1)) ^ max n k) :
    Real.log (Real.sqrt ((a * (n + 1) : ℕ) : ℝ) * siegelBoundX a ω Ω r n) ≤
      (n : ℝ) * Real.log (chiConst a ω Ω r) + siegelErrorConst a ω * Real.sqrt (n : ℝ) := by
  obtain ⟨ha2, hωn1, hn_ωn, hωnΩn, hΩnan⟩ := active_param_bounds hact
  have hX_ge_one := siegelBoundX_ge_one hact
  rcases hact with ⟨hω1, hωΩ, hΩa, hr1, hn1, hdr, hdω, hdΩ⟩
  have hact' : IsActiveSiegelInput a ω Ω r n := ⟨hω1, hωΩ, hΩa, hr1, hn1, hdr, hdω, hdΩ⟩
  have hω0 : 0 ≤ ω := zero_le_one.trans hω1
  have hΩ0 : 0 ≤ Ω := hω0.trans hωΩ
  have hωn_real : (ratScaleNat ω n : ℝ) = (ω : ℝ) * (n : ℝ) := cast_ratScaleNat_real hω0 hdω
  have hΩn_real : (ratScaleNat Ω n : ℝ) = (Ω : ℝ) * (n : ℝ) := cast_ratScaleNat_real hΩ0 hdΩ
  have hN1 : 1 ≤ a * (n + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n)
  set U : ℝ := 2 * (a : ℝ) * (n : ℝ)
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have haR1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  have hU_ge1 : 1 ≤ U := by dsimp only [U]; nlinarith
  have hU_pos : 0 < U := zero_lt_one.trans_le hU_ge1
  have hlog_U : Real.log U ≤ (2 * Real.sqrt (2 * (a : ℝ))) * Real.sqrt (n : ℝ) :=
    (log_le_two_mul_sqrt hU_pos).trans_eq
      (by dsimp only [U]; rw [Real.sqrt_mul (by positivity)]; ring)
  have hsqrtN_le : Real.sqrt ((a * (n + 1) : ℕ) : ℝ) ≤ U :=
    Real.sqrt_le_iff.mpr ⟨hU_pos.le, by
      have hnat : a * (n + 1) ≤ (2 * a * n) ^ 2 := by nlinarith
      exact (Nat.cast_le (α := ℝ).mpr hnat).trans_eq (by dsimp only [U]; push_cast; ring)⟩
  set B₁ : ℝ := U ^ (a + 2) * (2 : ℝ) ^ n * (Real.exp 3 * ((a : ℝ) + 1)) ^ ratScaleNat ω n
  have hbase_exp : 1 ≤ Real.exp 3 * ((a : ℝ) + 1) := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (by norm_num)) (by linarith [Nat.cast_nonneg (α := ℝ) a])
  have hB₁_ge : 1 ≤ B₁ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU_ge1) (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ hbase_exp)
  have hprod_H : (∏ m : Fin (ratScaleNat Ω n - 1) with m.val < ratScaleNat ω n - 1,
      siegelRowH (Ω := Ω) a ω n m) ≤ B₁ ^ ratScaleNat ω n := by
    let sH := Finset.univ.filter
      (fun m : Fin (ratScaleNat Ω n - 1) ↦ m.val < ratScaleNat ω n - 1)
    have hterm : ∀ m ∈ sH, siegelRowH (Ω := Ω) a ω n m ≤ B₁ := fun m hm ↦ by
      have hmlt : m.val < ratScaleNat ω n - 1 := (Finset.mem_filter.mp hm).2
      have hk_le : m.val + 1 ≤ ratScaleNat ω n := by omega
      simp only [siegelRowH, hmlt, ↓reduceIte]
      have hdel := (hdelta (m.val + 1) (Nat.succ_pos m.val)).trans
        (pow_le_pow_right₀ hbase_exp (max_le hn_ωn hk_le))
      have hpoly_nat : (n + 1) * (m.val + 1) ^ a ≤ (2 * a * n) ^ (a + 1) :=
        (Nat.mul_le_mul (by nlinarith : n + 1 ≤ 2 * a * n)
          (Nat.pow_le_pow_left (by nlinarith : m.val + 1 ≤ 2 * a * n) a)).trans_eq (by ring)
      have hpoly_R : (((n + 1) * (m.val + 1) ^ a : ℕ) : ℝ) ≤ U ^ (a + 1) :=
        (Nat.cast_le (α := ℝ).mpr hpoly_nat).trans_eq (by dsimp only [U]; push_cast; ring)
      have hcast_lhs : (((n + 1) * (m.val + 1) ^ a * 2 ^ n *
          deltaDenom a n (m.val + 1) : ℕ) : ℝ) =
          (((n + 1) * (m.val + 1) ^ a : ℕ) : ℝ) * (2 : ℝ) ^ n *
            ((deltaDenom a n (m.val + 1) : ℕ) : ℝ) := by push_cast; ring
      rw [hcast_lhs]
      exact (by gcongr : Real.sqrt ((a * (n + 1) : ℕ) : ℝ) *
        ((((n + 1) * (m.val + 1) ^ a : ℕ) : ℝ) * (2 : ℝ) ^ n *
          ((deltaDenom a n (m.val + 1) : ℕ) : ℝ)) ≤
        U * (U ^ (a + 1) * (2 : ℝ) ^ n *
          (Real.exp 3 * ((a : ℝ) + 1)) ^ ratScaleNat ω n)).trans_eq (by ring)
    have hcard_le : sH.card ≤ ratScaleNat ω n := by
      have himg : sH.image Fin.val ⊆ Finset.range (ratScaleNat ω n) := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hm).2; omega)
      simpa [Finset.card_image_of_injective sH Fin.val_injective] using Finset.card_le_card himg
    exact (Finset.prod_le_prod₀ (fun m _ ↦ zero_le_one.trans (siegelRowH_one_le hact' m))
      hterm).trans ((Finset.prod_const B₁).trans_le (pow_le_pow_right₀ hB₁_ge hcard_le))
  set M : ℕ := ratScaleNat Ω n - 1
  set S_exp : ℕ := ∑ j ∈ Finset.range M, (M - j)
  have hr_pos : 0 < (r : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hr1)
  have hprod_G : (∏ m : Fin M with ratScaleNat ω n - 1 ≤ m.val,
      siegelRowG Ω r n m) ≤ (r : ℝ) ^ S_exp := by
    have hr_le : (∏ m : Fin M with ratScaleNat ω n - 1 ≤ m.val, siegelRowG Ω r n m) ≤
        ∏ m : Fin M, siegelRowG Ω r n m :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
        (fun _ _ ↦ pow_nonneg hr_pos.le _) (fun _ _ _ ↦ one_le_pow₀ (by exact_mod_cast hr1))
    have hr_all : ∏ m : Fin M, siegelRowG Ω r n m = (r : ℝ) ^ S_exp := by
      have h1 : ∀ m : Fin M, siegelRowG Ω r n m = (r : ℝ) ^ (M - m.val) := fun m ↦ by
        dsimp only [siegelRowG]; congr 1; omega
      simp_rw [h1]
      rw [Fin.prod_univ_eq_prod_range (fun j ↦ (r : ℝ) ^ (M - j)) M, Finset.prod_pow_eq_pow_sum]
    exact hr_le.trans_eq hr_all
  have hS_le : (S_exp : ℝ) ≤ (1 / 2 : ℝ) * (Ω : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
    have h2S : 2 * S_exp ≤ (ratScaleNat Ω n) ^ 2 :=
      pow_two (ratScaleNat Ω n) ▸
        (two_mul_sum_range_sub M).trans_le (Nat.mul_le_mul (by omega) (by omega))
    have h2SR : (2 : ℝ) * (S_exp : ℝ) ≤ (ratScaleNat Ω n : ℝ) ^ 2 := by exact_mod_cast h2S
    rw [hΩn_real] at h2SR; linarith
  set P_H := ∏ m : Fin M with m.val < ratScaleNat ω n - 1, siegelRowH (Ω := Ω) a ω n m
  set P_G := ∏ m : Fin M with ratScaleNat ω n - 1 ≤ m.val, siegelRowG Ω r n m
  have hPH_pos : 0 < P_H :=
    Finset.prod_pos fun m _ ↦ zero_lt_one.trans_le (siegelRowH_one_le hact' m)
  have hPG_pos : 0 < P_G := Finset.prod_pos fun _ _ ↦ pow_pos hr_pos _
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr1)
  set C_chi : ℝ := (ω : ℝ) * Real.log 2 + 3 * (ω : ℝ) ^ 2 +
    (ω : ℝ) ^ 2 * Real.log ((a : ℝ) + 1) + (1 / 2 : ℝ) * (Ω : ℝ) ^ 2 * Real.log (r : ℝ)
  set C_err : ℝ := (ω : ℝ) * (((a + 2 : ℕ) : ℝ) * (2 * Real.sqrt (2 * (a : ℝ))))
  have hlog_prod : Real.log (P_H * P_G) ≤
      C_chi * (n : ℝ) ^ 2 + C_err * Real.sqrt (n : ℝ) * (n : ℝ) := by
    have hlog_le := Real.log_le_log (mul_pos hPH_pos hPG_pos)
      (mul_le_mul hprod_H hprod_G hPG_pos.le (zero_le_one.trans (one_le_pow₀ hB₁_ge)))
    have hB₁_pos : 0 < B₁ := zero_lt_one.trans_le hB₁_ge
    have ha_pos : 0 < (a : ℝ) + 1 := by positivity
    have hlog_B₁ : Real.log B₁ = ((a + 2 : ℕ) : ℝ) * Real.log U + (n : ℝ) * Real.log 2 +
        (ratScaleNat ω n : ℝ) * (3 + Real.log ((a : ℝ) + 1)) := by
      have hB₁_def : B₁ =
          U ^ (a + 2) * (2 : ℝ) ^ n * (Real.exp 3 * ((a : ℝ) + 1)) ^ ratScaleNat ω n := rfl
      rw [hB₁_def, Real.log_mul (mul_pos (pow_pos hU_pos _) (by positivity)).ne' (by positivity),
        Real.log_mul (pow_pos hU_pos _).ne' (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow, Real.log_mul (Real.exp_pos 3).ne' ha_pos.ne', Real.log_exp]
    rw [Real.log_mul (pow_pos hB₁_pos _).ne' (pow_pos hr_pos S_exp).ne',
      Real.log_pow, Real.log_pow, hlog_B₁, hωn_real] at hlog_le
    have hSr := (mul_le_mul_of_nonneg_right hS_le hlogr_nn).trans_eq
      (by ring : (1 / 2 : ℝ) * (Ω : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (r : ℝ) =
        (1 / 2 : ℝ) * (Ω : ℝ) ^ 2 * Real.log (r : ℝ) * (n : ℝ) ^ 2)
    have hU_term : (ω : ℝ) * (n : ℝ) * (((a + 2 : ℕ) : ℝ) * Real.log U) ≤
        (ω : ℝ) * (((a + 2 : ℕ) : ℝ) * (2 * Real.sqrt (2 * (a : ℝ)))) *
          Real.sqrt (n : ℝ) * (n : ℝ) := by
      have hωR : (0 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω0
      exact (by gcongr : (ω : ℝ) * (n : ℝ) * (((a + 2 : ℕ) : ℝ) * Real.log U) ≤
        (ω : ℝ) * (n : ℝ) * (((a + 2 : ℕ) : ℝ) *
          ((2 * Real.sqrt (2 * (a : ℝ))) * Real.sqrt (n : ℝ)))).trans_eq (by ring)
    dsimp only [C_chi, C_err]; linarith
  have hden_pos : 0 < ((a : ℝ) - (ω : ℝ)) * (n : ℝ) :=
    mul_pos (sub_pos.mpr (by exact_mod_cast hωΩ.trans_lt hΩa))
      (by exact_mod_cast (by omega : 0 < n))
  have hden_le : ((a : ℝ) - (ω : ℝ)) * (n : ℝ) ≤
      ((a * (n + 1) - (ratScaleNat ω n - 1) : ℕ) : ℝ) := by
    have hnat : a * n - ratScaleNat ω n ≤ a * (n + 1) - (ratScaleNat ω n - 1) := by
      have : a * n ≤ a * (n + 1) := Nat.mul_le_mul_left a (Nat.le_succ n); omega
    have hsub_eq : ((a * n - ratScaleNat ω n : ℕ) : ℝ) = ((a : ℝ) - (ω : ℝ)) * (n : ℝ) := by
      rw [Nat.cast_sub (hωnΩn.trans hΩnan.le), Nat.cast_mul, hωn_real]; ring
    exact hsub_eq ▸ Nat.cast_le.mpr hnat
  have hnum_nn : 0 ≤ C_chi * (n : ℝ) ^ 2 + C_err * Real.sqrt (n : ℝ) * (n : ℝ) := by
    have : (0 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω0
    have : (0 : ℝ) ≤ (Ω : ℝ) := by exact_mod_cast hΩ0
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) a] : (1 : ℝ) ≤ a + 1)
    dsimp only [C_chi, C_err]; positivity
  have hspN : 0 < Real.sqrt ((a * (n + 1) : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hN1)
  have hlog_sqrtN := (Real.log_le_log hspN hsqrtN_le).trans hlog_U
  have hpow_pos : 0 < (P_H * P_G) ^
      ((1 : ℝ) / ((a * (n + 1) - (ratScaleNat ω n - 1) : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos (mul_pos hPH_pos hPG_pos) _
  have hlog_pow : Real.log ((P_H * P_G) ^
      ((1 : ℝ) / ((a * (n + 1) - (ratScaleNat ω n - 1) : ℕ) : ℝ))) ≤
      (n : ℝ) * Real.log (chiConst a ω Ω r) +
        (C_err / ((a : ℝ) - (ω : ℝ))) * Real.sqrt (n : ℝ) := by
    rw [Real.log_rpow (mul_pos hPH_pos hPG_pos), one_div_mul_eq_div]
    refine (div_le_div_of_nonneg_right hlog_prod (hden_pos.trans_le hden_le).le).trans
      ((div_le_div_of_nonneg_left hnum_nn hden_pos hden_le).trans_eq ?_)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hsub_ne : (a : ℝ) - (ω : ℝ) ≠ 0 :=
      (sub_pos.mpr (by exact_mod_cast hωΩ.trans_lt hΩa)).ne'
    rw [log_chiConst]; dsimp only [C_chi]; field_simp [hn_ne, hsub_ne]
  have hlogX : Real.log (siegelBoundX a ω Ω r n) ≤
      (n : ℝ) * Real.log (chiConst a ω Ω r) +
        (2 * Real.sqrt (2 * (a : ℝ)) + C_err / ((a : ℝ) - (ω : ℝ))) * Real.sqrt (n : ℝ) := by
    rw [show siegelBoundX a ω Ω r n = Real.sqrt ((a * (n + 1) : ℕ) : ℝ) *
        (P_H * P_G) ^ ((1 : ℝ) / ((a * (n + 1) - (ratScaleNat ω n - 1) : ℕ) : ℝ)) from rfl,
      Real.log_mul hspN.ne' hpow_pos.ne']
    linarith
  rw [Real.log_mul hspN.ne' (zero_lt_one.trans_le hX_ge_one).ne']
  dsimp only [siegelErrorConst, C_err] at hlogX ⊢; linarith

private noncomputable def siegelDelta (a : ℕ) (ω Ω r : ℚ) (n : ℕ) : ℝ := by
  classical
  exact if IsActiveSiegelInput a ω Ω r n then
    max 0 (Real.log (Real.sqrt ((a * (n + 1) : ℕ) : ℝ) * siegelBoundX a ω Ω r n) /
      ((n : ℝ) * Real.log (chiConst a ω Ω r)) - 1)
  else 0

private lemma sqrt_mul_siegelBoundX_le_chiConst_rpow {a : ℕ} {ω Ω r : ℚ} {n : ℕ}
    (hact : IsActiveSiegelInput a ω Ω r n) :
    Real.sqrt ((a * (n + 1) : ℕ) : ℝ) * siegelBoundX a ω Ω r n ≤
      (chiConst a ω Ω r) ^ ((n : ℝ) * (1 + siegelDelta a ω Ω r n)) := by
  classical
  obtain ⟨ha2, _, _, _, _⟩ := active_param_bounds hact
  have hn1 : 1 ≤ n := hact.2.2.2.2.1
  set Y : ℝ := Real.sqrt ((a * (n + 1) : ℕ) : ℝ) * siegelBoundX a ω Ω r n
  have hY_pos : 0 < Y := mul_pos
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos (by omega : 0 < a) (Nat.succ_pos n)))
    (zero_lt_one.trans_le (siegelBoundX_ge_one hact))
  have hnL_pos : 0 < (n : ℝ) * Real.log (chiConst a ω Ω r) := mul_pos
    (by exact_mod_cast (by omega : 0 < n))
    (Real.log_pos (one_lt_chiConst_rat hact.1 hact.2.1 hact.2.2.1 hact.2.2.2.1))
  have hdel_ge : Real.log Y / ((n : ℝ) * Real.log (chiConst a ω Ω r)) - 1 ≤
      siegelDelta a ω Ω r n := by
    simp only [siegelDelta, hact, ↓reduceIte]; exact le_max_right 0 _
  have hmul := (div_le_iff₀ hnL_pos).mp
    (by linarith : Real.log Y / ((n : ℝ) * Real.log (chiConst a ω Ω r)) ≤
      1 + siegelDelta a ω Ω r n)
  rw [Real.rpow_def_of_pos (chiConst_pos a ω Ω r), ← Real.exp_log hY_pos]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma tendsto_siegelDelta {a : ℕ} {ω Ω r : ℚ} (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω)
    (hΩa : Ω < a) (hr1 : 1 ≤ r) :
    Tendsto (siegelDelta a ω Ω r) Filter.atTop (𝓝 0) := by
  classical
  have ha1 : 1 ≤ a := (by omega : 1 ≤ 2).trans (two_le_of_params hω1 hωΩ hΩa)
  have hL_pos : 0 < Real.log (chiConst a ω Ω r) :=
    Real.log_pos (one_lt_chiConst_rat hω1 hωΩ hΩa hr1)
  let K : ℝ := siegelErrorConst a ω / Real.log (chiConst a ω Ω r)
  have hK_nn : 0 ≤ K := div_nonneg (siegelErrorConst_nonneg hω1 hωΩ hΩa) hL_pos.le
  have hupper_tendsto : Tendsto (fun n : ℕ ↦ K / Real.sqrt (n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hnn : ∀ n : ℕ, 0 ≤ siegelDelta a ω Ω r n := fun n ↦ by
    dsimp only [siegelDelta]; split_ifs <;> positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
    (Filter.Eventually.of_forall hnn) ?_
  filter_upwards [Filter.eventually_ge_atTop 1, deltaDenom_eventually_le ha1] with n hn1 hdel
  dsimp only [siegelDelta]; split_ifs with hact
  · refine max_le (div_nonneg hK_nn (Real.sqrt_nonneg _)) ?_
    have hlog := log_sqrt_mul_siegelBoundX_le hact hdel
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hdiv := (div_le_div_iff_of_pos_right (mul_pos hn_pos hL_pos)).mpr hlog
    have hdiv_sq : Real.sqrt (n : ℝ) / (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
      rw [div_eq_div_iff hn_pos.ne' hsq_pos.ne', one_mul, ← sq, Real.sq_sqrt hn_pos.le]
    refine (sub_le_sub_right hdiv 1).trans_eq ?_
    have h1 : ((n : ℝ) * Real.log (chiConst a ω Ω r) +
        siegelErrorConst a ω * Real.sqrt (n : ℝ)) /
        ((n : ℝ) * Real.log (chiConst a ω Ω r)) - 1 = K * (Real.sqrt (n : ℝ) / (n : ℝ)) := by
      dsimp only [K]; field_simp [hn_pos.ne', hL_pos.ne']; ring
    rw [h1, hdiv_sq, mul_one_div]
  · exact div_nonneg hK_nn (Real.sqrt_nonneg _)

private lemma siegelCoeff_abs_le_delta {a : ℕ} {ω Ω r : ℚ} (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω)
    (hΩa : Ω < a) (hr1 : 1 ≤ r) {n : ℕ} (hadm : IsAdmissibleStep ω Ω r n) (i j : ℕ) :
    |(siegelCoeff a ω Ω r n i j : ℝ)| ≤
      (chiConst a ω Ω r) ^ ((n : ℝ) * (1 + siegelDelta a ω Ω r n)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hnot : ¬ IsActiveSiegelInput a ω Ω r 0 := fun h ↦ by have := h.2.2.2.2.1; omega
    simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, siegelCoeff, hnot, ↓reduceDIte]
    split_ifs <;> norm_num
  · have hact : IsActiveSiegelInput a ω Ω r n := ⟨hω1, hωΩ, hΩa, hr1, hn1, hadm⟩
    have hc_box : |(siegelCoeff a ω Ω r n i j : ℝ)| ≤ siegelBoundX a ω Ω r n := by
      simp only [siegelCoeff, hact, ↓reduceDIte]
      exact (Classical.choose_spec (exists_active_siegel_vec hact)).2.2.2.1 i j
    obtain ⟨ha2, _, _, _, _⟩ := active_param_bounds hact
    have hsqrtN : 1 ≤ Real.sqrt ((a * (n + 1) : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.mul_pos (by omega : 0 < a) (Nat.succ_pos n))
    exact hc_box.trans ((le_mul_of_one_le_left (zero_le_one.trans (siegelBoundX_ge_one hact))
      hsqrtN).trans (sqrt_mul_siegelBoundX_le_chiConst_rpow hact))

private lemma siegelCoeff_laurentCoeff_le_delta {a : ℕ} {ω Ω r : ℚ} (hω1 : 1 ≤ ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a) (hr1 : 1 ≤ r) {n : ℕ} (hadm : IsAdmissibleStep ω Ω r n)
    {d : ℕ} (hd : d < ratScaleNat Ω n) :
    |(laurentCoeff a n (siegelCoeff a ω Ω r n) d : ℝ)| ≤
      (r : ℝ) ^ ((d : ℤ) - (ratScaleNat Ω n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a *
        (chiConst a ω Ω r) ^ ((n : ℝ) * (1 + siegelDelta a ω Ω r n)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · rw [ratScaleNat_zero] at hd; omega
  · have hact : IsActiveSiegelInput a ω Ω r n := ⟨hω1, hωΩ, hΩa, hr1, hn1, hadm⟩
    have hc_laur : |(laurentCoeff a n (siegelCoeff a ω Ω r n) d : ℝ)| ≤
        (r : ℝ) ^ ((d : ℤ) - (ratScaleNat Ω n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a *
          (Real.sqrt ((a * (n + 1) : ℕ) : ℝ) * siegelBoundX a ω Ω r n) := by
      simp only [siegelCoeff, hact, ↓reduceDIte]
      exact (Classical.choose_spec (exists_active_siegel_vec hact)).2.2.2.2 d hd
    have hr_pos : 0 < (r : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hr1)
    exact hc_laur.trans (mul_le_mul_of_nonneg_left
      (sqrt_mul_siegelBoundX_le_chiConst_rpow hact) (by positivity))

private lemma eventually_siegelDelta_lt {a : ℕ} {ω Ω r : ℚ} (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω)
    (hΩa : Ω < a) (hr1 : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal {n : ℕ | IsAdmissibleStep ω Ω r n},
      siegelDelta a ω Ω r n < ε ∧ IsAdmissibleStep ω Ω r n :=
  (((tendsto_siegelDelta hω1 hωΩ hΩa hr1).eventually (gt_mem_nhds hε)).filter_mono
    inf_le_left).and (Filter.mem_inf_of_right (Filter.mem_principal_self _))

/-- Asymptotic archimedean upper bound on `siegelCoeff` along admissible `n`. -/
theorem siegelCoeff_abs_eventually_le {a : ℕ} {ω Ω r : ℚ} (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω)
    (hΩa : Ω < a) (hr1 : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal {n : ℕ | IsAdmissibleStep ω Ω r n},
      ∀ i ∈ Finset.Icc 1 a, ∀ j ∈ Finset.range (n + 1),
        |(siegelCoeff a ω Ω r n i j : ℝ)| ≤ (chiConst a ω Ω r) ^ ((1 + ε) * (n : ℝ)) := by
  have hchi1 := (one_lt_chiConst_rat hω1 hωΩ hΩa hr1).le
  filter_upwards [eventually_siegelDelta_lt hω1 hωΩ hΩa hr1 hε] with n ⟨hdel_lt, hadm⟩ i _ j _
  exact (siegelCoeff_abs_le_delta hω1 hωΩ hΩa hr1 hadm i j).trans
    (Real.rpow_le_rpow_of_exponent_le hchi1
      (by linarith [mul_le_mul_of_nonneg_right hdel_lt.le (Nat.cast_nonneg (α := ℝ) n)]))

/-- Asymptotic upper bound on `laurentCoeff` for `siegelCoeff` along admissible `n`. -/
theorem siegelCoeff_laurentCoeff_eventually_le {a : ℕ} {ω Ω r : ℚ} (hω1 : 1 ≤ ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a) (hr1 : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal {n : ℕ | IsAdmissibleStep ω Ω r n},
      ∀ d : ℕ, d < ratScaleNat Ω n →
        |(laurentCoeff a n (siegelCoeff a ω Ω r n) d : ℝ)| ≤
          (r : ℝ) ^ ((d : ℤ) - (ratScaleNat Ω n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a *
            (chiConst a ω Ω r) ^ ((1 + ε) * (n : ℝ)) := by
  have hchi1 := (one_lt_chiConst_rat hω1 hωΩ hΩa hr1).le
  have hr_pos : 0 < (r : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hr1)
  filter_upwards [eventually_siegelDelta_lt hω1 hωΩ hΩa hr1 hε] with n ⟨hdel_lt, hadm⟩ d hd
  exact (siegelCoeff_laurentCoeff_le_delta hω1 hωΩ hΩa hr1 hadm hd).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hchi1
      (by linarith [mul_le_mul_of_nonneg_right hdel_lt.le (Nat.cast_nonneg (α := ℝ) n)]))
      (by positivity))

/-- Existence of nonzero integer coefficients `c_{n, i, j}` (`1 ≤ i ≤ a`, `0 ≤ j ≤ n`) for every
admissible `n : ℕ` (`1 ≤ ω ≤ Ω < a`, `1 ≤ r`) satisfying `ratFn a n (c n) t = O(t^{-ω n})`,
`|c_{n, i, j}| ≤ χ^{n (1 + δ_n)}`, and `|laurentCoeff a n (c n) d| ≤ r^{d - Ω n} n^d d^a
χ^{n (1 + δ_n)}` (`d < Ω n`), with `δ_n → 0` independently of `i, j, d`. -/
theorem theorem_four_siegel {a : ℕ} {ω Ω r : ℚ} (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω)
    (hΩa : Ω < a) (hr1 : 1 ≤ r) :
    ∃ (c : ℕ → ℕ → ℕ → ℤ) (δ : ℕ → ℝ),
      Tendsto δ (Filter.atTop ⊓ Filter.principal {n : ℕ | IsAdmissibleStep ω Ω r n}) (𝓝 0) ∧
      ∀ n : ℕ, IsAdmissibleStep ω Ω r n →
        (∀ i j, ¬ (1 ≤ i ∧ i ≤ a ∧ j ≤ n) → c n i j = 0) ∧
        (∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c n i j ≠ 0) ∧
        ((fun t : ℂ ↦ ratFn a n (c n) t) =O[Bornology.cobounded ℂ]
          (fun t : ℂ ↦ t ^ (-(ratScaleNat ω n : ℤ)))) ∧
        (∀ i j : ℕ, |(c n i j : ℝ)| ≤ (chiConst a ω Ω r) ^ ((n : ℝ) * (1 + δ n))) ∧
        (∀ d : ℕ, d < ratScaleNat Ω n →
          |(laurentCoeff a n (c n) d : ℝ)| ≤
            (r : ℝ) ^ ((d : ℤ) - (ratScaleNat Ω n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a *
              (chiConst a ω Ω r) ^ ((n : ℝ) * (1 + δ n))) :=
  ⟨siegelCoeff a ω Ω r, siegelDelta a ω Ω r,
    (tendsto_siegelDelta hω1 hωΩ hΩa hr1).mono_left inf_le_left, fun n hadm ↦
    ⟨fun _ _ hout ↦ siegelCoeff_zero_of_out a ω Ω r n hout,
      siegelCoeff_not_all_zero hω1 hωΩ hΩa hr1 hadm,
      siegelCoeff_ratFn_isBigO hω1 hωΩ hΩa hr1 hadm,
      fun i j ↦ siegelCoeff_abs_le_delta hω1 hωΩ hΩa hr1 hadm i j,
      fun _ hd ↦ siegelCoeff_laurentCoeff_le_delta hω1 hωΩ hΩa hr1 hadm hd⟩⟩

end Papers.arxiv_2109_10136
