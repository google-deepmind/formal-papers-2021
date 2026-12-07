module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Jun Liu, "Under-Approximate
   Reachability Analysis for a Class of Linear Systems with Inputs", arXiv:2112.13503 (v5),
   https://arxiv.org/abs/2112.13503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2112_13503.Preliminaries

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Matrix.Normed

/-!
# Matrix Exponential Taylor Approximations and Integral Invertibility

Formalization of the truncated Taylor approximations $\mathcal{L}(t, k)$ (`taylorExp`) and
$\mathcal{T}(t, k)$ (`taylorExpIntegral`), remainder function $\theta(r, p)$
(`expRemainderTheta`), arbitrary induced-norm bounds, the Ostrowski average-integral bound
(`inducedMatrixNorm_avg_integral_exp_sub_exp_le`), the minimum order $k_{\min}(t)$ (`kMin`,
Lemma 7 `Lem:Kmin`), and the spectral invertibility characterization for
$\int_0^t \exp(sA)\,\mathrm{d}s$ (`isUnit_integral_exp_iff` Lemma 9,
`mem_invertibleIntegralTimes_of_lt_tMaxInvertible` Lemma 10) from Mohamed Serry and Jun Liu,
*"Under-Approximate Reachability Analysis for a Class of Linear Systems with Inputs"*
(`arXiv:2112.13503v5`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2112_13503

open Filter MeasureTheory Topology
open scoped Matrix Matrix.Norms.Operator

noncomputable section

/-! ### Truncated Taylor approximations and remainder function -/

section TaylorApproximations

/-- Truncated $(k-1)$th-order Taylor expansion $\mathcal{L}(t, k) = \sum_{j=0}^{k-1}
\frac{(tA)^j}{j!}$ of $\exp(tA)$. -/
def taylorExp {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (t : ℝ) (k : ℕ) :
    Matrix n n ℝ :=
  ∑ j ∈ Finset.range k, ((j.factorial : ℝ)⁻¹) • (t • A) ^ j

/-- Definitional unfolding of `taylorExp`. -/
theorem taylorExp_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (t : ℝ)
    (k : ℕ) :
    taylorExp A t k = ∑ j ∈ Finset.range k, ((j.factorial : ℝ)⁻¹) • (t • A) ^ j := by rfl

/-- Zero-order truncated Taylor expansion vanishes: `taylorExp A t 0 = 0`. -/
@[simp, grind =]
theorem taylorExp_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (t : ℝ) :
    taylorExp A t 0 = 0 := by simp [taylorExp_def]

/-- Recurrence step for `taylorExp`. -/
theorem taylorExp_succ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (t : ℝ)
    (k : ℕ) :
    taylorExp A t (k + 1) = taylorExp A t k + ((k.factorial : ℝ)⁻¹) • (t • A) ^ k := by
  simp [taylorExp_def, Finset.sum_range_succ]

/-- Continuity of `t ↦ taylorExp A t k`. -/
theorem continuous_taylorExp {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (k : ℕ) : Continuous (fun t : ℝ ↦ taylorExp A t k) := by
  simp only [taylorExp_def]
  exact continuous_finsetSum _ fun j _ ↦
    ((continuous_id.smul continuous_const).pow j).const_smul ((j.factorial : ℝ)⁻¹)

/-- Remainder identity $\exp(tA) - \mathcal{L}(t, k) = \mathrm{expTail}_k(tA)$. -/
theorem exp_sub_taylorExp_eq_expTail {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) (k : ℕ) :
    NormedSpace.exp (t • A) - taylorExp A t k = NormedSpace.expTail k (t • A) := by
  rw [NormedSpace.expTail_eq_sub_sum ℝ k (t • A), taylorExp_def]

/-- Definite integral $\mathcal{T}(t, k) = \sum_{j=0}^{k-1} \frac{t^{j+1}}{(j+1)!} A^j$ of the
truncated matrix exponential Taylor series. -/
def taylorExpIntegral {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (t : ℝ)
    (k : ℕ) : Matrix n n ℝ :=
  ∑ j ∈ Finset.range k, (t ^ (j + 1) / ((j + 1).factorial : ℝ)) • A ^ j

/-- Definitional unfolding of `taylorExpIntegral`. -/
theorem taylorExpIntegral_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (t : ℝ) (k : ℕ) :
    taylorExpIntegral A t k =
      ∑ j ∈ Finset.range k, (t ^ (j + 1) / ((j + 1).factorial : ℝ)) • A ^ j := by rfl

/-- Zero-order integrated Taylor expansion vanishes: `taylorExpIntegral A t 0 = 0`. -/
@[simp, grind =]
theorem taylorExpIntegral_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (t : ℝ) : taylorExpIntegral A t 0 = 0 := by simp [taylorExpIntegral_def]

/-- Recurrence step for `taylorExpIntegral`. -/
theorem taylorExpIntegral_succ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (t : ℝ) (k : ℕ) :
    taylorExpIntegral A t (k + 1) =
      taylorExpIntegral A t k + (t ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ k := by
  simp [taylorExpIntegral_def, Finset.sum_range_succ]

/-- Exact integral identity $\int_0^t \mathcal{L}(s, k)\,\mathrm{d}s = \mathcal{T}(t, k)$. -/
theorem integral_taylorExp_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (t : ℝ) (k : ℕ) :
    (∫ s in (0 : ℝ)..t, taylorExp A s k) = taylorExpIntegral A t k := by
  have hfun : (fun s : ℝ ↦ taylorExp A s k) =
      fun s ↦ ∑ j ∈ Finset.range k, (((j.factorial : ℝ)⁻¹ * s ^ j) • A ^ j) := by
    funext s; simp_rw [taylorExp_def, smul_pow, smul_smul]
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [taylorExpIntegral_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero j), sub_zero]
    congr 1; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp
  · intro j _
    have hc : Continuous (fun s : ℝ ↦ (((j.factorial : ℝ)⁻¹ * s ^ j) • A ^ j)) :=
      (continuous_const.mul (continuous_pow j)).smul continuous_const
    exact Continuous.intervalIntegrable (E := Matrix n n ℝ) (by convert hc; rfl) 0 t

/-- Exponential Taylor remainder function $\theta(r, p) = \mathrm{e}^r -
\sum_{j=0}^{p-1} \frac{r^j}{j!}$. -/
def expRemainderTheta (r : ℝ) (p : ℕ) : ℝ :=
  Real.exp r - ∑ j ∈ Finset.range p, r ^ j / (j.factorial : ℝ)

/-- Definitional unfolding of `expRemainderTheta`. -/
theorem expRemainderTheta_def (r : ℝ) (p : ℕ) :
    expRemainderTheta r p =
      Real.exp r - ∑ j ∈ Finset.range p, r ^ j / (j.factorial : ℝ) := by rfl

/-- At `p = 0`, `expRemainderTheta r 0 = Real.exp r`. -/
@[simp, grind =]
theorem expRemainderTheta_zero (r : ℝ) : expRemainderTheta r 0 = Real.exp r := by
  simp [expRemainderTheta_def]

/-- Step-down recurrence for `expRemainderTheta`. -/
theorem expRemainderTheta_succ (r : ℝ) (p : ℕ) :
    expRemainderTheta r (p + 1) = expRemainderTheta r p - r ^ p / (p.factorial : ℝ) := by
  simp [expRemainderTheta_def, Finset.sum_range_succ, sub_add_eq_sub_sub]

/-- Bridge between `expRemainderTheta` and `NormedSpace.expTail`. -/
theorem expRemainderTheta_eq_expTail (r : ℝ) (p : ℕ) :
    expRemainderTheta r p = NormedSpace.expTail p r := by
  rw [NormedSpace.expTail_eq_sub_sum ℝ p r, ← Real.exp_eq_exp_ℝ, expRemainderTheta_def]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, inv_mul_eq_div]

/-- Shifted series representation $\theta(r, p) = \sum_{j=0}^\infty \frac{r^{j+p}}{(j+p)!}$. -/
theorem expRemainderTheta_eq_tsum (r : ℝ) (p : ℕ) :
    expRemainderTheta r p = ∑' j : ℕ, r ^ (j + p) / ((j + p).factorial : ℝ) := by
  rw [expRemainderTheta_eq_expTail, NormedSpace.expTail_eq_tsum_of_algebra ℝ p r]
  exact tsum_congr fun j ↦ by rw [smul_eq_mul, inv_mul_eq_div]

/-- Nonnegativity of `expRemainderTheta r p` for `0 ≤ r`. -/
theorem expRemainderTheta_nonneg {r : ℝ} (hr : 0 ≤ r) (p : ℕ) : 0 ≤ expRemainderTheta r p := by
  rw [expRemainderTheta_eq_tsum]
  exact tsum_nonneg fun j ↦ div_nonneg (pow_nonneg hr _) (Nat.cast_nonneg _)

/-- Upper bound $\theta(r, p) \le \frac{r^p}{p!} \mathrm{e}^r$ for `0 ≤ r`. -/
theorem expRemainderTheta_le {r : ℝ} (hr : 0 ≤ r) (p : ℕ) :
    expRemainderTheta r p ≤ (r ^ p / (p.factorial : ℝ)) * Real.exp r := by
  rw [expRemainderTheta_eq_tsum, mul_comm]; exact Real.tsum_pow_div_factorial_ge_le hr p

/-- Monotonicity of `r ↦ expRemainderTheta r p` on `[0, ∞)`. -/
theorem expRemainderTheta_le_of_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) (p : ℕ) :
    expRemainderTheta r₁ p ≤ expRemainderTheta r₂ p := by
  rw [expRemainderTheta_eq_tsum, expRemainderTheta_eq_tsum]
  exact (Real.summable_pow_div_factorial_add r₁ p).tsum_le_tsum
    (fun j ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁ hle _) (Nat.cast_nonneg _))
    (Real.summable_pow_div_factorial_add r₂ p)

/-- `expRemainderTheta · p` is monotone on `Set.Ici 0`. -/
theorem monotoneOn_expRemainderTheta (p : ℕ) :
    MonotoneOn (fun r : ℝ ↦ expRemainderTheta r p) (Set.Ici 0) :=
  fun _ hr₁ _ _ hle ↦ expRemainderTheta_le_of_le hr₁ hle p

/-- Antitonicity of `p ↦ expRemainderTheta r p` for `0 ≤ r`. -/
theorem expRemainderTheta_antitone {r : ℝ} (hr : 0 ≤ r) : Antitone (expRemainderTheta r) :=
  antitone_nat_of_succ_le fun p ↦ by
    rw [expRemainderTheta_succ]
    exact sub_le_self _ (div_nonneg (pow_nonneg hr p) (Nat.cast_nonneg _))

/-- Continuity of `r ↦ expRemainderTheta r p`. -/
theorem continuous_expRemainderTheta (p : ℕ) :
    Continuous (fun r : ℝ ↦ expRemainderTheta r p) := by
  simp only [expRemainderTheta_def]
  exact Real.continuous_exp.sub (continuous_finsetSum _ fun j _ ↦ (continuous_pow j).div_const _)

/-- Convergence $\lim_{p \to \infty} \theta(r, p) = 0$ for every `r : ℝ`. -/
theorem tendsto_expRemainderTheta_atTop (r : ℝ) :
    Tendsto (fun p : ℕ ↦ expRemainderTheta r p) atTop (𝓝 0) := by
  have hsum : HasSum (fun j : ℕ ↦ r ^ j / (j.factorial : ℝ)) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial r).hasSum
  simpa [expRemainderTheta_def, sub_self] using
    (tendsto_const_nhds (x := Real.exp r)).sub hsum.tendsto_sum_nat

end TaylorApproximations

/-! ### Arbitrary induced-norm estimates and Ostrowski average bound -/

section InducedNormEstimates

private theorem inducedMatrixNorm_sum_le {n m ι : Type*} [Finite n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite) (s : Finset ι)
    (f : ι → Matrix n m ℝ) :
    inducedMatrixNorm νn νm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, inducedMatrixNorm νn νm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (inducedMatrixNorm_add_le νn hνm _ _).trans (add_le_add le_rfl ih)

private theorem continuous_inducedMatrixNorm {n m : Type*} [Finite n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite) :
    Continuous (fun M : Matrix n m ℝ ↦ inducedMatrixNorm νn νm M) := by
  obtain ⟨_⟩ := nonempty_fintype n
  obtain ⟨cm, _, hcm, _, hm_le⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ (m → ℝ)) hνm
  obtain ⟨Cn, hCn, hn_le⟩ := seminorm_le_const_mul_norm νn
  let K : ℝ := Cn * cm⁻¹
  have hK : 0 ≤ K := mul_nonneg hCn (inv_nonneg.mpr hcm.le)
  have hbd (M : Matrix n m ℝ) : inducedMatrixNorm νn νm M ≤ K * ‖M‖ := by
    refine inducedMatrixNorm_le_of_mulVec_le νn νm M (mul_nonneg hK (norm_nonneg M)) fun x ↦ ?_
    have hx : ‖x‖ ≤ cm⁻¹ * νm x := by
      have h := mul_le_mul_of_nonneg_left (hm_le x).1 (inv_nonneg.mpr hcm.le)
      simpa [← mul_assoc, hcm.ne'] using h
    calc νn (M *ᵥ x) ≤ Cn * ‖M *ᵥ x‖ := hn_le _
      _ ≤ Cn * (‖M‖ * (cm⁻¹ * νm x)) :=
          mul_le_mul_of_nonneg_left
            ((Matrix.linfty_opNorm_mulVec M x).trans
              (mul_le_mul_of_nonneg_left hx (norm_nonneg M))) hCn
      _ = (K * ‖M‖) * νm x := by dsimp [K]; ring
  have hlip : LipschitzWith ⟨K, hK⟩ (inducedMatrixNorm νn νm) :=
    LipschitzWith.of_dist_le_mul fun N M ↦ by
      have hsub (A B : Matrix n m ℝ) : inducedMatrixNorm νn νm A - inducedMatrixNorm νn νm B ≤
          inducedMatrixNorm νn νm (A - B) := by
        have h := inducedMatrixNorm_add_le νn hνm B (A - B); rw [add_sub_cancel] at h; linarith
      have hNM : inducedMatrixNorm νn νm (N - M) ≤ K * dist N M := by
        rw [dist_eq_norm]; exact hbd (N - M)
      have hMN : inducedMatrixNorm νn νm (M - N) ≤ K * dist N M := by
        rw [← neg_sub N M, inducedMatrixNorm_neg, dist_eq_norm]; exact hbd (N - M)
      change |inducedMatrixNorm νn νm N - inducedMatrixNorm νn νm M| ≤ K * dist N M
      rw [abs_le]; exact ⟨by linarith [hsub M N], by linarith [hsub N M]⟩
  convert hlip.continuous; rfl

private theorem inducedMatrixNorm_le_tsum_of_hasSum {n m : Type*} [Finite n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite)
    {f : ℕ → Matrix n m ℝ} {S : Matrix n m ℝ} (hf : HasSum f S) {g : ℕ → ℝ}
    (hg : Summable g) (hbd : ∀ j, inducedMatrixNorm νn νm (f j) ≤ g j) :
    inducedMatrixNorm νn νm S ≤ ∑' j : ℕ, g j := by
  obtain ⟨_⟩ := nonempty_fintype n
  exact le_of_tendsto_of_tendsto'
    ((continuous_inducedMatrixNorm νn hνm).continuousAt.tendsto.comp hf.tendsto_sum_nat)
    hg.hasSum.tendsto_sum_nat fun N ↦
      (inducedMatrixNorm_sum_le νn hνm _ _).trans (Finset.sum_le_sum fun j _ ↦ hbd j)

/-- General induced-norm exponential bound $\|\exp(B)\| \le \mathrm{e}^{\|B\|}$. -/
theorem inducedMatrixNorm_exp_le_exp {n : Type*} [Fintype n] [DecidableEq n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (B : Matrix n n ℝ) :
    inducedMatrixNorm ν ν (NormedSpace.exp B) ≤ Real.exp (inducedMatrixNorm ν ν B) := by
  let r : ℝ := inducedMatrixNorm ν ν B
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine inducedMatrixNorm_le_tsum_of_hasSum ν hν (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
    (Real.summable_pow_div_factorial r) fun j ↦ ?_
  rw [inducedMatrixNorm_smul, abs_of_nonneg (by positivity), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (inducedMatrixNorm_pow_le hν B j) (Nat.cast_nonneg _)

/-- Induced-norm bound (2a): for `0 ≤ t`, $\|\exp(tA)\| \le \mathrm{e}^{t\|A\|}$. -/
theorem inducedMatrixNorm_exp_le {n : Type*} [Fintype n] [DecidableEq n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    inducedMatrixNorm ν ν (NormedSpace.exp (t • A)) ≤
      Real.exp (t * inducedMatrixNorm ν ν A) := by
  simpa [inducedMatrixNorm_smul, abs_of_nonneg ht] using inducedMatrixNorm_exp_le_exp hν (t • A)

/-- Induced-norm bound for negative time: for `0 ≤ t`, $\|\exp(-tA)\| \le \mathrm{e}^{t\|A\|}$. -/
theorem inducedMatrixNorm_exp_neg_le {n : Type*} [Fintype n] [DecidableEq n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    inducedMatrixNorm ν ν (NormedSpace.exp (-(t • A))) ≤
      Real.exp (t * inducedMatrixNorm ν ν A) := by
  simpa [inducedMatrixNorm_neg, inducedMatrixNorm_smul, abs_of_nonneg ht] using
    inducedMatrixNorm_exp_le_exp hν (-(t • A))

/-- Induced-norm bound (2b): for `0 ≤ t`, $\|\mathcal{L}(t, k)\| \le \mathrm{e}^{t\|A\|}$. -/
theorem inducedMatrixNorm_taylorExp_le {n : Type*} [Fintype n] [DecidableEq n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t)
    (k : ℕ) :
    inducedMatrixNorm ν ν (taylorExp A t k) ≤ Real.exp (t * inducedMatrixNorm ν ν A) := by
  let r : ℝ := t * inducedMatrixNorm ν ν A
  rw [taylorExp_def]
  refine (inducedMatrixNorm_sum_le ν hν _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ ?_).trans
      (Real.sum_le_exp_of_nonneg (mul_nonneg ht (inducedMatrixNorm_nonneg ν ν A)) k))
  rw [inducedMatrixNorm_smul, abs_of_nonneg (by positivity), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simpa [r, inducedMatrixNorm_smul, abs_of_nonneg ht] using inducedMatrixNorm_pow_le hν (t • A) j

/-- Induced-norm bound (3): for `0 ≤ t`,
$\|\exp(tA) - \mathcal{L}(t, k)\| \le \theta(t\|A\|, k)$. -/
theorem inducedMatrixNorm_exp_sub_taylorExp_le {n : Type*} [Fintype n] [DecidableEq n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t)
    (k : ℕ) :
    inducedMatrixNorm ν ν (NormedSpace.exp (t • A) - taylorExp A t k) ≤
      expRemainderTheta (t * inducedMatrixNorm ν ν A) k := by
  let r : ℝ := t * inducedMatrixNorm ν ν A
  have hsum : HasSum (fun j : ℕ ↦ (((j + k).factorial : ℝ)⁻¹) • (t • A) ^ (j + k))
      (NormedSpace.exp (t • A) - taylorExp A t k) := by
    rw [exp_sub_taylorExp_eq_expTail]
    exact (NormedSpace.hasSum_expTail k (t • A)).congr_fun fun j ↦
      inv_natCast_smul_eq ℝ ℚ (j + k).factorial ((t • A) ^ (j + k))
  rw [expRemainderTheta_eq_tsum]
  refine inducedMatrixNorm_le_tsum_of_hasSum ν hν hsum (Real.summable_pow_div_factorial_add r k)
    fun j ↦ ?_
  rw [inducedMatrixNorm_smul, abs_of_nonneg (by positivity), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simpa [r, inducedMatrixNorm_smul, abs_of_nonneg ht] using
    inducedMatrixNorm_pow_le hν (t • A) (j + k)

/-- First-order remainder bound: for `0 ≤ t`,
$\|\exp(tA) - I\| \le t\|A\|\mathrm{e}^{t\|A\|}$. -/
theorem inducedMatrixNorm_exp_sub_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    inducedMatrixNorm ν ν (NormedSpace.exp (t • A) - 1) ≤
      t * inducedMatrixNorm ν ν A * Real.exp (t * inducedMatrixNorm ν ν A) := by
  rw [← show taylorExp A t 1 = 1 by simp [taylorExp_def]]
  simpa using (inducedMatrixNorm_exp_sub_taylorExp_le hν A ht 1).trans
    (expRemainderTheta_le (mul_nonneg ht (inducedMatrixNorm_nonneg ν ν A)) 1)

private theorem continuous_exp_smul_matrix {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*}
    [RCLike 𝕜] (A : Matrix n n 𝕜) : Continuous (fun s : ℝ ↦ NormedSpace.exp ((s : 𝕜) • A)) := by
  have hexp : Continuous (NormedSpace.exp : Matrix n n 𝕜 → Matrix n n 𝕜) := by
    convert @NormedSpace.exp_continuous (Matrix n n 𝕜) Matrix.linftyOpNormedRing _ _ <;> rfl
  exact hexp.comp
    ((RCLike.continuous_ofReal (K := 𝕜)).smul (continuous_const : Continuous fun _ : ℝ ↦ A))

private theorem continuous_exp_smul_real_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A)) := by
  simpa using continuous_exp_smul_matrix (𝕜 := ℝ) A

private theorem matrix_intervalIntegral_comp_comm {n : Type*} [Fintype n] {𝕜 F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : Matrix n n 𝕜 →ₗ[ℝ] F) {f : ℝ → Matrix n n 𝕜} {a b : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b)) :
    L (∫ s in a..b, f s) = ∫ s in a..b, L (f s) :=
  (ContinuousLinearMap.intervalIntegral_comp_comm (E := Matrix n n 𝕜) (F := F)
    ⟨L, by convert L.continuous_of_finiteDimensional; rfl⟩
    (ContinuousOn.intervalIntegrable (E := Matrix n n 𝕜) (by convert hf; rfl))).symm

/-- Convergence of the integrated truncated Taylor series:
$\lim_{k \to \infty} \mathcal{T}(t, k) = \int_0^t \exp(sA)\,\mathrm{d}s$. -/
theorem tendsto_taylorExpIntegral {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    Tendsto (fun k : ℕ ↦ taylorExpIntegral A t k) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A))) := by
  let r : ℝ := |t| * ‖A‖
  have hlim : Tendsto (fun k : ℕ ↦ (Real.exp r * (r ^ k / (k.factorial : ℝ))) * |t|)
      atTop (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds.mul (FloorSemiring.tendsto_pow_div_factorial_atTop r)).mul_const |t|)
  have ht : Tendsto (fun k : ℕ ↦
      ‖taylorExpIntegral A t k - ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hc1 := continuous_taylorExp A (m + 1)
    have hc2 := continuous_exp_smul_real_matrix A
    rw [← integral_taylorExp_eq A t (m + 1), ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (E := Matrix n n ℝ) (by convert hc1; rfl) 0 t)
      (Continuous.intervalIntegrable (E := Matrix n n ℝ) (by convert hc2; rfl) 0 t)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
      (by rw [sub_zero])
    have hs_abs : |s| ≤ |t| := by
      rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs) with ⟨h0, hst⟩ | ⟨hst, h0⟩
      · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hst)]; exact hst
      · rw [abs_of_nonpos h0, abs_of_nonpos (hst.trans h0)]; linarith
    have hsn : ‖s • A‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hs_abs (norm_nonneg A)
    rw [norm_sub_rev, exp_sub_taylorExp_eq_expTail]
    exact (NormedSpace.norm_expTail_succ_le m (s • A)).trans (mul_le_mul
      (Real.exp_le_exp.mpr hsn) (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hsn _) (Nat.cast_nonneg _))
      (div_nonneg (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)) (Real.exp_pos r).le)
  convert tendsto_iff_norm_sub_tendsto_zero.mpr ht; rfl

private theorem seminorm_intervalIntegral_le {n : Type*} [Fintype n]
    (ν : Seminorm ℝ (n → ℝ)) {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    {g : ℝ → (n → ℝ)} (hg : ContinuousOn g (Set.Icc a b))
    (hbd : ∀ s ∈ Set.Icc a b, ν (g s) ≤ M) :
    ν (∫ s in a..b, g s) ≤ (b - a) * M := by
  let y : n → ℝ := ∫ s in a..b, g s
  by_cases hy : y = 0
  · change ν y ≤ (b - a) * M; rw [hy, map_zero]; exact mul_nonneg (sub_nonneg.mpr hab) hM
  · let L : ℝ →ₗ[ℝ] (n → ℝ) := LinearMap.toSpanSingleton ℝ (n → ℝ) y
    have hLinj : Function.Injective L := fun r₁ r₂ h ↦ sub_eq_zero.mp
      ((smul_eq_zero.mp (by simpa [L, sub_smul] using sub_eq_zero.mpr h)).resolve_right hy)
    let e := LinearEquiv.ofInjective L hLinj
    let f : Module.Dual ℝ (LinearMap.range L) :=
      { toFun := fun z ↦ e.symm z * ν y
        map_add' := fun z₁ z₂ ↦ by rw [map_add, add_mul]
        map_smul' := fun r z ↦ by simp [mul_assoc] }
    have hfp : ∀ z : LinearMap.range L, f z ≤ ν z := fun z ↦ by
      have hz : (e.symm z) • y = (z : n → ℝ) := congrArg Subtype.val (e.apply_symm_apply z)
      calc f z = e.symm z * ν y := rfl
        _ ≤ |e.symm z| * ν y := mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg ν y)
        _ = ν (z : n → ℝ) := by rw [← hz, map_smul_eq_mul, Real.norm_eq_abs]
    obtain ⟨φ, hφ_ext, hφ_le⟩ := Module.Dual.exists_extension_of_le_seminorm_real _ f hfp
    let φL : (n → ℝ) →L[ℝ] ℝ := φ.toContinuousLinearMap
    have hφy : φL y = ν y := by
      have h1 : (e 1 : n → ℝ) = y := by simp [e, L]
      calc φL y = φ (e 1 : LinearMap.range L) := by rw [h1]; rfl
        _ = f (e 1) := hφ_ext (e 1)
        _ = ν y := by simp [f]
    calc ν y = φL y := hφy.symm
      _ = ∫ s in a..b, φL (g s) :=
          (φL.intervalIntegral_comp_comm (hg.intervalIntegrable_of_Icc hab)).symm
      _ ≤ ∫ _s in a..b, M := intervalIntegral.integral_mono_on hab
          ((φL.continuous.comp_continuousOn hg).intervalIntegrable_of_Icc hab)
          intervalIntegrable_const fun s hs ↦
            (le_abs_self _).trans ((hφ_le (g s)).trans (hbd s hs))
      _ = (b - a) * M := by simp [intervalIntegral.integral_const, smul_eq_mul]

private theorem inducedMatrixNorm_intervalIntegral_le {n : Type*} [Fintype n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    {f : ℝ → Matrix n n ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hbd : ∀ s ∈ Set.Icc a b, inducedMatrixNorm ν ν (f s) ≤ C) :
    inducedMatrixNorm ν ν (∫ s in a..b, f s) ≤ (b - a) * C := by
  refine inducedMatrixNorm_le_of_mulVec_le ν ν _ (mul_nonneg (sub_nonneg.mpr hab) hC) fun x ↦ ?_
  let L : Matrix n n ℝ →ₗ[ℝ] (n → ℝ) :=
    { toFun := (· *ᵥ x), map_add' := (Matrix.add_mulVec · · x),
      map_smul' := (Matrix.smul_mulVec · · x) }
  have hcomm : (∫ s in a..b, f s) *ᵥ x = ∫ s in a..b, (f s *ᵥ x) :=
    matrix_intervalIntegral_comp_comm L (Set.uIcc_of_le hab ▸ hf)
  rw [hcomm, mul_assoc]
  exact seminorm_intervalIntegral_le ν hab (mul_nonneg hC (apply_nonneg ν x))
    (L.continuous_of_finiteDimensional.comp_continuousOn hf) fun s hs ↦
      (apply_mulVec_le_inducedMatrixNorm ν hν (f s) x).trans
        (mul_le_mul_of_nonneg_right (hbd s hs) (apply_nonneg ν x))

/-- Induced-norm error bound for $\mathcal{T}(t, k)$: for `0 ≤ t`,
$\|\int_0^t \exp(sA)\,\mathrm{d}s - \mathcal{T}(t, k)\| \le t\,\theta(t\|A\|, k)$. -/
theorem inducedMatrixNorm_integral_exp_sub_taylorExpIntegral_le {n : Type*} [Fintype n]
    [DecidableEq n] {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    inducedMatrixNorm ν ν ((∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A)) -
        taylorExpIntegral A t k) ≤
      t * expRemainderTheta (t * inducedMatrixNorm ν ν A) k := by
  have hc1 := continuous_exp_smul_real_matrix A
  have hc2 := continuous_taylorExp A k
  rw [← integral_taylorExp_eq A t k, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (E := Matrix n n ℝ) (by convert hc1; rfl) 0 t)
    (Continuous.intervalIntegrable (E := Matrix n n ℝ) (by convert hc2; rfl) 0 t)]
  simpa only [sub_zero, Pi.sub_apply] using inducedMatrixNorm_intervalIntegral_le hν ht
    (expRemainderTheta_nonneg (mul_nonneg ht (inducedMatrixNorm_nonneg ν ν A)) k)
    (hc1.sub hc2).continuousOn fun s hs ↦
      (inducedMatrixNorm_exp_sub_taylorExp_le hν A hs.1 k).trans
        (expRemainderTheta_le_of_le (mul_nonneg hs.1 (inducedMatrixNorm_nonneg ν ν A))
          (mul_le_mul_of_nonneg_right hs.2 (inducedMatrixNorm_nonneg ν ν A)) k)

/-- Induced-norm bound (4): for `0 ≤ t`, $\|\mathcal{T}(t, k)\| \le t\,\mathrm{e}^{t\|A\|}$. -/
theorem inducedMatrixNorm_taylorExpIntegral_le {n : Type*} [Fintype n] [DecidableEq n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t)
    (k : ℕ) :
    inducedMatrixNorm ν ν (taylorExpIntegral A t k) ≤
      t * Real.exp (t * inducedMatrixNorm ν ν A) := by
  let r : ℝ := t * inducedMatrixNorm ν ν A
  have hr : 0 ≤ r := mul_nonneg ht (inducedMatrixNorm_nonneg ν ν A)
  rw [taylorExpIntegral_def]
  refine (inducedMatrixNorm_sum_le ν hν _ _).trans ?_
  calc
    ∑ j ∈ Finset.range k,
        inducedMatrixNorm ν ν ((t ^ (j + 1) / ((j + 1).factorial : ℝ)) • A ^ j)
      ≤ ∑ j ∈ Finset.range k, t * (r ^ j / (j.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hnn : 0 ≤ t ^ (j + 1) / ((j + 1).factorial : ℝ) :=
          div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _)
        rw [inducedMatrixNorm_smul, abs_of_nonneg hnn]
        calc
          t ^ (j + 1) / ((j + 1).factorial : ℝ) * inducedMatrixNorm ν ν (A ^ j)
            ≤ t ^ (j + 1) / ((j + 1).factorial : ℝ) * inducedMatrixNorm ν ν A ^ j :=
              mul_le_mul_of_nonneg_left (inducedMatrixNorm_pow_le hν A j) hnn
          _ = t * (r ^ j / ((j + 1).factorial : ℝ)) := by
              dsimp [r]; rw [pow_succ', mul_pow]; ring
          _ ≤ t * (r ^ j / (j.factorial : ℝ)) := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (pow_nonneg hr j) (by positivity)
                (by exact_mod_cast Nat.factorial_le (Nat.le_succ j))) ht
    _ ≤ t * Real.exp r := by
        have hsum := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hr k) ht
        simpa [Finset.mul_sum] using hsum

/-- Ostrowski / FTC integral-average bound: for `0 < t` and `s ∈ [0, t]`,
$\|t^{-1}\int_0^t \exp(uA)\,\mathrm{d}u - \exp(sA)\| \le t\|A\|\mathrm{e}^{t\|A\|}$. -/
theorem inducedMatrixNorm_avg_integral_exp_sub_exp_le {n : Type*} [Fintype n] [DecidableEq n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t s : ℝ} (ht : 0 < t)
    (hs : s ∈ Set.Icc 0 t) :
    inducedMatrixNorm ν ν (t⁻¹ • (∫ u in (0 : ℝ)..t, NormedSpace.exp (u • A)) -
        NormedSpace.exp (s • A)) ≤
      t * inducedMatrixNorm ν ν A * Real.exp (t * inducedMatrixNorm ν ν A) := by
  have hc := continuous_exp_smul_real_matrix A
  have hconst : NormedSpace.exp (s • A) = t⁻¹ • ∫ _u in (0 : ℝ)..t, NormedSpace.exp (s • A) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hrew : t⁻¹ • (∫ u in (0 : ℝ)..t, NormedSpace.exp (u • A)) - NormedSpace.exp (s • A) =
      t⁻¹ • ∫ u in (0 : ℝ)..t, (NormedSpace.exp (u • A) - NormedSpace.exp (s • A)) := by
    nth_rw 1 [hconst]
    rw [← smul_sub, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (E := Matrix n n ℝ) (by convert hc; rfl) 0 t)
      (intervalIntegrable_const (E := Matrix n n ℝ))]
  let B : ℝ := t * inducedMatrixNorm ν ν A * Real.exp (t * inducedMatrixNorm ν ν A)
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg ht.le (inducedMatrixNorm_nonneg ν ν A)) (Real.exp_pos _).le
  have hbound (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      inducedMatrixNorm ν ν (NormedSpace.exp (b • A) - NormedSpace.exp (a • A)) ≤ B := by
    have hfac : NormedSpace.exp (b • A) - NormedSpace.exp (a • A) =
        NormedSpace.exp (a • A) * (NormedSpace.exp ((b - a) • A) - 1) := by
      rw [mul_sub, mul_one, ← Matrix.exp_add_of_commute (a • A) ((b - a) • A)
        (((Commute.refl A).smul_left a).smul_right (b - a)), ← add_smul, add_sub_cancel]
    calc inducedMatrixNorm ν ν (NormedSpace.exp (b • A) - NormedSpace.exp (a • A))
        ≤ inducedMatrixNorm ν ν (NormedSpace.exp (a • A)) *
            inducedMatrixNorm ν ν (NormedSpace.exp ((b - a) • A) - 1) := by
          rw [hfac]; exact inducedMatrixNorm_mul_le ν hν hν _ _
      _ ≤ Real.exp (a * inducedMatrixNorm ν ν A) *
            ((b - a) * inducedMatrixNorm ν ν A *
              Real.exp ((b - a) * inducedMatrixNorm ν ν A)) :=
          mul_le_mul (inducedMatrixNorm_exp_le hν A ha)
            (inducedMatrixNorm_exp_sub_one_le hν A (sub_nonneg.mpr hab))
            (inducedMatrixNorm_nonneg ν ν _) (Real.exp_pos _).le
      _ = (b - a) * inducedMatrixNorm ν ν A * Real.exp (b * inducedMatrixNorm ν ν A) := by
          rw [mul_left_comm (Real.exp _), ← Real.exp_add]; congr 2; ring
      _ ≤ B := mul_le_mul
          (mul_le_mul_of_nonneg_right (by linarith) (inducedMatrixNorm_nonneg ν ν A))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (inducedMatrixNorm_nonneg ν ν A)))
          (Real.exp_pos _).le (mul_nonneg ht.le (inducedMatrixNorm_nonneg ν ν A))
  have hint := inducedMatrixNorm_intervalIntegral_le hν ht.le hB
    (hc.sub continuous_const).continuousOn fun u hu ↦ by
      rcases le_total s u with hsu | hus
      · exact hbound s u hs.1 hsu hu.2
      · rw [← inducedMatrixNorm_neg]; dsimp; rw [neg_sub]; exact hbound u s hu.1 hus hs.2
  rw [sub_zero] at hint
  rw [hrew, inducedMatrixNorm_smul, abs_of_nonneg (inv_nonneg.mpr ht.le)]
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr ht.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul])

end InducedNormEstimates

/-! ### Minimum Taylor order `kMin` and Lemma 7 (`Lem:Kmin`) -/

section KMinSection

/-- Minimum positive Taylor order $k_{\min}(t)$ guaranteeing invertibility of $\mathcal{L}(t, k)$
via $\theta(t\rho(A), k)\,\mathrm{e}^{t\rho(A)} < 1$. -/
def kMin {n : Type*} [Fintype n] (A : Matrix n n ℝ) (t : ℝ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧
    expRemainderTheta (t * A.realSpectralRadius) k * Real.exp (t * A.realSpectralRadius) < 1}

/-- Definitional unfolding of `kMin`. -/
theorem kMin_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (t : ℝ) :
    kMin A t = sInf {k : ℕ | 0 < k ∧
      expRemainderTheta (t * A.realSpectralRadius) k *
        Real.exp (t * A.realSpectralRadius) < 1} := by rfl

private theorem nonempty_kMin_set {n : Type*} [Fintype n] (A : Matrix n n ℝ) (t : ℝ) :
    {k : ℕ | 0 < k ∧
      expRemainderTheta (t * A.realSpectralRadius) k *
        Real.exp (t * A.realSpectralRadius) < 1}.Nonempty := by
  let r : ℝ := t * A.realSpectralRadius
  have hlim : Tendsto (fun k : ℕ ↦ expRemainderTheta r k * Real.exp r) atTop (𝓝 0) := by
    simpa using (tendsto_expRemainderTheta_atTop r).mul_const (Real.exp r)
  exact ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds zero_lt_one))).exists

/-- `kMin A t` is strictly positive for all `t : ℝ`. -/
theorem kMin_pos {n : Type*} [Fintype n] (A : Matrix n n ℝ) (t : ℝ) : 0 < kMin A t :=
  (Nat.sInf_mem (nonempty_kMin_set A t)).1

/-- For `0 ≤ t` and `kMin A t ≤ k`, the spectral-radius error product is strictly below `1`. -/
theorem expRemainderTheta_mul_exp_lt_one_of_kMin_le {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : kMin A t ≤ k) :
    expRemainderTheta (t * A.realSpectralRadius) k * Real.exp (t * A.realSpectralRadius) < 1 :=
  (mul_le_mul_of_nonneg_right
    (expRemainderTheta_antitone (mul_nonneg ht A.realSpectralRadius_nonneg) hk)
    (Real.exp_pos _).le).trans_lt (Nat.sInf_mem (nonempty_kMin_set A t)).2

/-- **Lemma 7 (`Lem:Kmin`)**: for `0 ≤ t` and `kMin A t ≤ k`, the truncated matrix exponential
$\mathcal{L}(t, k)$ is invertible. -/
theorem isUnit_taylorExp_of_kMin_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : kMin A t ≤ k) :
    IsUnit (taylorExp A t k) := by
  let f : ℝ → ℝ := fun r ↦ expRemainderTheta (t * r) k * Real.exp (t * r)
  have hf_cont : Continuous f :=
    ((continuous_expRemainderTheta k).comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hf_lt : f A.realSpectralRadius < 1 :=
    expRemainderTheta_mul_exp_lt_one_of_kMin_le A ht hk
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp
    (hf_cont.continuousAt (x := A.realSpectralRadius))
    (1 - f A.realSpectralRadius) (sub_pos.mpr hf_lt)
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ_pos
  have hf_eps : f (A.realSpectralRadius + ε) < 1 := by
    have hlt := hδ_lt (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
      exact half_lt_self hδ_pos)
    rw [Real.dist_eq, abs_lt] at hlt; linarith [hlt.2]
  obtain ⟨ν, hν, hAν⟩ := exists_inducedMatrixNorm_le_realSpectralRadius_add A hε
  have hnorm_le : t * inducedMatrixNorm ν ν A ≤ t * (A.realSpectralRadius + ε) :=
    mul_le_mul_of_nonneg_left hAν ht
  have hprod : expRemainderTheta (t * inducedMatrixNorm ν ν A) k *
      Real.exp (t * inducedMatrixNorm ν ν A) < 1 :=
    (mul_le_mul
      (expRemainderTheta_le_of_le (mul_nonneg ht (inducedMatrixNorm_nonneg ν ν A)) hnorm_le k)
      (Real.exp_le_exp.mpr hnorm_le) (Real.exp_pos _).le
      (expRemainderTheta_nonneg (mul_nonneg ht (add_nonneg A.realSpectralRadius_nonneg hε.le))
        k)).trans_lt hf_eps
  refine isUnit_of_inducedMatrixNorm_sub_mul_lt_one hν (Matrix.isUnit_exp (t • A)) ?_
  rw [← Matrix.exp_neg (t • A)]
  exact (mul_le_mul (inducedMatrixNorm_exp_sub_taylorExp_le hν A ht k)
    (inducedMatrixNorm_exp_neg_le hν A ht) (inducedMatrixNorm_nonneg ν ν _)
    (expRemainderTheta_nonneg (mul_nonneg ht (inducedMatrixNorm_nonneg ν ν A)) k)).trans_lt hprod

end KMinSection

/-! ### Invertibility of $\int_0^t \exp(sA)\,\mathrm{d}s$ (Lemmas 9 and 10) -/

section IntegralInvertibility

/-- The set $\mathbb{I}$ of nonnegative times $t$ for which $\int_0^t \exp(sA)\,\mathrm{d}s$
is invertible. -/
def invertibleIntegralTimes {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ IsUnit (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A))}

/-- Definitional unfolding of `invertibleIntegralTimes`. -/
theorem invertibleIntegralTimes_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    invertibleIntegralTimes A =
      {t : ℝ | 0 ≤ t ∧ IsUnit (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A))} := by rfl

/-- Membership characterization for `invertibleIntegralTimes`. -/
@[simp, grind =]
theorem mem_invertibleIntegralTimes_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    t ∈ invertibleIntegralTimes A ↔
      0 ≤ t ∧ IsUnit (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A)) := by rfl

private theorem integral_exp_smul_complex_eq_zero_iff {t : ℝ} (ht : 0 < t) (μ : ℂ) :
    (∫ s in (0 : ℝ)..t, Complex.exp ((s : ℂ) * μ)) = 0 ↔
      ∃ z : ℤ, z ≠ 0 ∧ μ = ((2 * Real.pi * z / t : ℝ) : ℂ) * Complex.I := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [mul_zero, Complex.exp_zero, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, mul_one, Complex.ofReal_eq_zero, ht.ne', false_iff, not_exists, not_and]
    intro z hz hEq
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hz)) ht.ne'))
      Complex.I_ne_zero) hEq.symm
  · have hderiv : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun x : ℝ ↦ μ⁻¹ * Complex.exp ((x : ℂ) * μ))
          (Complex.exp ((s : ℂ) * μ)) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * μ) μ s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const μ
      refine (hlin.cexp.const_mul μ⁻¹).congr_deriv ?_
      calc μ⁻¹ * (Complex.exp ((s : ℂ) * μ) * μ)
          = Complex.exp ((s : ℂ) * μ) * (μ⁻¹ * μ) := by ring
        _ = Complex.exp ((s : ℂ) * μ) := by rw [inv_mul_cancel₀ hμ, mul_one]
    have hint : IntervalIntegrable (fun s : ℝ ↦ Complex.exp ((s : ℂ) * μ)) volume 0 t :=
      (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, ← mul_sub_one, mul_eq_zero, or_iff_right (inv_ne_zero hμ),
      sub_eq_zero, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨z, hz⟩
      have htℂ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      refine ⟨z, fun h ↦ by simp [h, ht.ne', hμ] at hz, ?_⟩
      rw [show ((2 * Real.pi * z / t : ℝ) : ℂ) * Complex.I =
          (2 * Real.pi * z * Complex.I) / (t : ℂ) by push_cast; ring, eq_div_iff htℂ,
        mul_comm μ, hz]
      ring
    · rintro ⟨z, _, rfl⟩
      have htℂ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      exact ⟨z, by push_cast; field_simp [htℂ]⟩

private theorem map_ofRealHom_intervalIntegral_exp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A)).map Complex.ofRealHom =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s : ℂ) • A.map Complex.ofRealHom) := by
  let φ : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := (·.map Complex.ofRealHom),
      map_add' := fun M₁ M₂ ↦ by ext i j; simp
      map_smul' := fun c M ↦ by ext i j; simp }
  change φ (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A)) = _
  rw [matrix_intervalIntegral_comp_comm φ (continuous_exp_smul_real_matrix A).continuousOn]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  let φRing : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have hmap : φRing (NormedSpace.exp (s • A)) = NormedSpace.exp (φRing (s • A)) := by
    convert NormedSpace.map_exp φRing
      (by convert φ.continuous_of_finiteDimensional <;> rfl) (s • A) <;> rfl
  change φRing (NormedSpace.exp (s • A)) = _; rw [hmap]
  congr 1; ext i j; simp [φRing]

private theorem exp_smul_complex_mulVec_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) {μ : ℂ} {v : n → ℂ} (hv : B *ᵥ v = μ • v) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • B) *ᵥ v = Complex.exp ((s : ℂ) * μ) • v := by
  let mulVecCLM : Matrix n n ℂ →L[ℂ] (n → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := (· *ᵥ v), map_add' := (Matrix.add_mulVec · · v),
      map_smul' := (Matrix.smul_mulVec · · v) }
  have hpow (k : ℕ) : (((s : ℂ) • B) ^ k) *ᵥ v = ((s : ℂ) * μ) ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec, hv,
        smul_smul, smul_smul, pow_succ']; congr 1; ring
  have hsumB := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((s : ℂ) • B)).map mulVecCLM
    mulVecCLM.continuous
  have hsumC : HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • ((s : ℂ) * μ) ^ k) • v)
      (Complex.exp ((s : ℂ) * μ) • v) := by
    have h0 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((s : ℂ) * μ)
    rw [← Complex.exp_eq_exp_ℂ] at h0; exact h0.smul_const v
  rw [show (⇑mulVecCLM ∘ fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • ((s : ℂ) • B) ^ k) =
      fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • ((s : ℂ) * μ) ^ k) • v from funext fun k ↦ by
    change (((k.factorial : ℂ)⁻¹) • ((s : ℂ) • B) ^ k) *ᵥ v = _
    rw [Matrix.smul_mulVec, hpow k, smul_smul, smul_eq_mul]] at hsumB
  exact hsumB.unique hsumC

/-- **Lemma 9 (`lem:IntegralInvertible`)**: for `0 < t`, $\int_0^t \exp(sA)\,\mathrm{d}s$ is
invertible if and only if $2\pi z \mathbf{i} / t$ is not an eigenvalue of $A$ for any nonzero
integer $z \in \mathbb{Z} \setminus \{0\}$. -/
theorem isUnit_integral_exp_iff {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {t : ℝ} (ht : 0 < t) :
    IsUnit (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A)) ↔
      ∀ z : ℤ, z ≠ 0 → ((2 * Real.pi * z / t : ℝ) * Complex.I) ∉
        spectrum ℂ (A.map Complex.ofRealHom) := by
  let M : Matrix n n ℝ := ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A)
  let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
  let Mℂ : Matrix n n ℂ := M.map Complex.ofRealHom
  have hMℂ_eq : Mℂ = ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s : ℂ) • Aℂ) :=
    map_ofRealHom_intervalIntegral_exp A t
  have hunit_iff : IsUnit M ↔ IsUnit Mℂ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      isUnit_iff_ne_zero, show Mℂ.det = (M.det : ℂ) by
        simpa [Mℂ, RingHom.mapMatrix_apply] using (RingHom.map_det Complex.ofRealHom M).symm,
      Complex.ofReal_ne_zero]
  have hmulVec_eig (μ : ℂ) (v : n → ℂ) (hv : Aℂ *ᵥ v = μ • v) :
      Mℂ *ᵥ v = (∫ s in (0 : ℝ)..t, Complex.exp ((s : ℂ) * μ)) • v := by
    let mvLM : Matrix n n ℂ →ₗ[ℝ] (n → ℂ) :=
      { toFun := (· *ᵥ v), map_add' := (Matrix.add_mulVec · · v),
        map_smul' := fun r B ↦ by simp [Matrix.smul_mulVec] }
    let smulCLM : ℂ →L[ℝ] (n → ℂ) := LinearMap.toContinuousLinearMap
      { toFun := (· • v), map_add' := (add_smul · · v),
        map_smul' := fun r c ↦ by rw [← smul_assoc, Complex.real_smul]; rfl }
    have hint_e : IntervalIntegrable (fun s : ℝ ↦ Complex.exp ((s : ℂ) * μ)) volume 0 t :=
      (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable 0 t
    calc Mℂ *ᵥ v = mvLM (∫ s in (0 : ℝ)..t, NormedSpace.exp ((s : ℂ) • Aℂ)) := by rw [hMℂ_eq]; rfl
      _ = ∫ s in (0 : ℝ)..t, mvLM (NormedSpace.exp ((s : ℂ) • Aℂ)) :=
          matrix_intervalIntegral_comp_comm mvLM
            (continuous_exp_smul_matrix (𝕜 := ℂ) Aℂ).continuousOn
      _ = ∫ s in (0 : ℝ)..t, smulCLM (Complex.exp ((s : ℂ) * μ)) :=
          intervalIntegral.integral_congr fun s _ ↦ exp_smul_complex_mulVec_of_eigenvector Aℂ hv s
      _ = smulCLM (∫ s in (0 : ℝ)..t, Complex.exp ((s : ℂ) * μ)) :=
          smulCLM.intervalIntegral_comp_comm hint_e
  rw [hunit_iff, ← not_iff_not]; push Not
  constructor
  · intro hnot
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnot
    obtain ⟨v₀, hv₀_ne, hv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hnot
    let K : Submodule ℂ (n → ℂ) := LinearMap.ker Mℂ.mulVecLin
    have hK_nontriv : Nontrivial K := ⟨⟨⟨v₀, hv₀⟩, 0, fun h ↦ hv₀_ne (congrArg Subtype.val h)⟩⟩
    have hcomm : Aℂ * Mℂ = Mℂ * Aℂ := by
      let leftLM : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
        { toFun := (Aℂ * ·), map_add' := (Matrix.mul_add Aℂ · ·),
          map_smul' := fun r B ↦ by simp [Algebra.mul_smul_comm] }
      let rightLM : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
        { toFun := (· * Aℂ), map_add' := (Matrix.add_mul · · Aℂ),
          map_smul' := fun r B ↦ by simp [Algebra.smul_mul_assoc] }
      have hcont := (continuous_exp_smul_matrix (𝕜 := ℂ) Aℂ).continuousOn (s := Set.uIcc 0 t)
      rw [hMℂ_eq]
      calc leftLM (∫ s in (0 : ℝ)..t, NormedSpace.exp ((s : ℂ) • Aℂ))
          = ∫ s in (0 : ℝ)..t, leftLM (NormedSpace.exp ((s : ℂ) • Aℂ)) :=
            matrix_intervalIntegral_comp_comm leftLM hcont
        _ = ∫ s in (0 : ℝ)..t, rightLM (NormedSpace.exp ((s : ℂ) • Aℂ)) :=
            intervalIntegral.integral_congr fun s _ ↦
              (Commute.exp_right ((Commute.refl Aℂ).smul_right (s : ℂ))).eq
        _ = rightLM (∫ s in (0 : ℝ)..t, NormedSpace.exp ((s : ℂ) • Aℂ)) :=
            (matrix_intervalIntegral_comp_comm rightLM hcont).symm
    have hK_inv : ∀ x ∈ K, Aℂ.mulVecLin x ∈ K := fun x hx ↦ by
      change Mℂ *ᵥ (Aℂ *ᵥ x) = 0
      rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec,
        show Mℂ *ᵥ x = 0 from hx, Matrix.mulVec_zero]
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Aℂ.mulVecLin.restrict hK_inv)
    obtain ⟨w, hw_mem, hw_ne⟩ := hμ.exists_hasEigenvector
    let v : n → ℂ := w.1
    have hv_ne : v ≠ 0 := fun h ↦ hw_ne (Subtype.ext h)
    have hAv : Aℂ *ᵥ v = μ • v := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw_mem)
    have hI0 : (∫ s in (0 : ℝ)..t, Complex.exp ((s : ℂ) * μ)) = 0 :=
      (smul_eq_zero.mp (by rw [← hmulVec_eig μ v hAv, show Mℂ *ᵥ v = 0 from w.2])).resolve_right
        hv_ne
    obtain ⟨z, hz0, rfl⟩ := (integral_exp_smul_complex_eq_zero_iff ht μ).mp hI0
    exact ⟨z, hz0, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hAv⟩⟩
  · rintro ⟨z, hz0, hspec⟩
    obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hspec
    have hMv : Mℂ *ᵥ v = 0 := by
      rw [hmulVec_eig _ v hAv, (integral_exp_smul_complex_eq_zero_iff ht _).mpr ⟨z, hz0, rfl⟩,
        zero_smul]
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hMv⟩

section InvertibilityInterval

/-- The set $E$ of norms of nonzero purely imaginary eigenvalues of $A$ (fixing the missing
$v \neq 0$ condition in the paper's definition). -/
def pureImaginaryEigenvalueModuli {n : Type*} [Fintype n] (A : Matrix n n ℝ) : Set ℝ :=
  {m : ℝ | 0 < m ∧ ∃ μ : ℂ, μ.re = 0 ∧ ‖μ‖ = m ∧
    ∃ v : n → ℂ, v ≠ 0 ∧ (A.map Complex.ofRealHom) *ᵥ v = μ • v}

/-- Definitional unfolding of `pureImaginaryEigenvalueModuli`. -/
theorem pureImaginaryEigenvalueModuli_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    pureImaginaryEigenvalueModuli A =
      {m : ℝ | 0 < m ∧ ∃ μ : ℂ, μ.re = 0 ∧ ‖μ‖ = m ∧
        ∃ v : n → ℂ, v ≠ 0 ∧ (A.map Complex.ofRealHom) *ᵥ v = μ • v} := by rfl

private theorem bddAbove_pureImaginaryEigenvalueModuli {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) : BddAbove (pureImaginaryEigenvalueModuli A) := by
  classical
  refine ⟨A.realSpectralRadius, ?_⟩
  rintro m ⟨_, μ, _, rfl, v, hv_ne, hv⟩
  exact norm_le_realSpectralRadius_of_mem_spectrum A
    (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hv⟩)

/-- Upper endpoint $t_{\max} \in (0, \infty]$ of the invertibility interval $(0, t_{\max})$ in
Lemma 10 (`lem:InvertibilityInterval`). -/
def tMaxInvertible {n : Type*} [Fintype n] (A : Matrix n n ℝ) : WithTop ℝ := by
  classical
  exact if (pureImaginaryEigenvalueModuli A).Nonempty then
    ((2 * Real.pi / sSup (pureImaginaryEigenvalueModuli A) : ℝ) : WithTop ℝ)
  else ⊤

/-- Definitional unfolding of `tMaxInvertible`. -/
theorem tMaxInvertible_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    tMaxInvertible A =
      @ite _ (pureImaginaryEigenvalueModuli A).Nonempty (Classical.propDecidable _)
        ((2 * Real.pi / sSup (pureImaginaryEigenvalueModuli A) : ℝ) : WithTop ℝ) ⊤ := by rfl

/-- Value of `tMaxInvertible A` when `A` has a nonzero purely imaginary eigenvalue. -/
theorem tMaxInvertible_eq_of_nonempty {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (hne : (pureImaginaryEigenvalueModuli A).Nonempty) :
    tMaxInvertible A =
      ((2 * Real.pi / sSup (pureImaginaryEigenvalueModuli A) : ℝ) : WithTop ℝ) := by
  classical
  rw [tMaxInvertible_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hne h

/-- Value of `tMaxInvertible A` when `A` has no nonzero purely imaginary eigenvalues. -/
theorem tMaxInvertible_eq_top {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (he : ¬(pureImaginaryEigenvalueModuli A).Nonempty) :
    tMaxInvertible A = ⊤ := by
  classical
  rw [tMaxInvertible_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h he

private theorem sSup_pureImaginaryEigenvalueModuli_pos {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (hne : (pureImaginaryEigenvalueModuli A).Nonempty) :
    0 < sSup (pureImaginaryEigenvalueModuli A) := by
  obtain ⟨m₀, hm₀⟩ := hne
  exact lt_of_lt_of_le hm₀.1 (le_csSup (bddAbove_pureImaginaryEigenvalueModuli A) hm₀)

/-- `tMaxInvertible A` is strictly positive for every square matrix `A`. -/
theorem tMaxInvertible_pos {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    0 < tMaxInvertible A := by
  by_cases hne : (pureImaginaryEigenvalueModuli A).Nonempty
  · rw [tMaxInvertible_eq_of_nonempty A hne]
    exact WithTop.coe_pos.mpr
      (div_pos (mul_pos two_pos Real.pi_pos) (sSup_pureImaginaryEigenvalueModuli_pos A hne))
  · rw [tMaxInvertible_eq_top A hne]; exact WithTop.coe_lt_top (0 : ℝ)

/-- **Lemma 10 (`lem:InvertibilityInterval`)**: $\int_0^t \exp(sA)\,\mathrm{d}s$ is invertible
for every $t \in (0, t_{\max})$. -/
theorem mem_invertibleIntegralTimes_of_lt_tMaxInvertible {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {t : ℝ} (ht : 0 < t) (hlt : (t : WithTop ℝ) < tMaxInvertible A) :
    t ∈ invertibleIntegralTimes A := by
  refine ⟨ht.le, (isUnit_integral_exp_iff A ht).mpr fun z hz0 hmem ↦ ?_⟩
  obtain ⟨v, hv_ne, hv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
  let μ : ℂ := ((2 * Real.pi * z / t : ℝ) : ℂ) * Complex.I
  have hμ_norm : ‖μ‖ = 2 * Real.pi * |(z : ℝ)| / t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_div, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos), abs_of_pos ht]
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
  have hμ_ge : 2 * Real.pi / t ≤ ‖μ‖ := by
    rw [hμ_norm]
    exact div_le_div_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left hz_abs (mul_pos two_pos Real.pi_pos).le) ht.le
  have hmem_E : ‖μ‖ ∈ pureImaginaryEigenvalueModuli A :=
    ⟨lt_of_lt_of_le (div_pos (mul_pos two_pos Real.pi_pos) ht) hμ_ge,
      μ, by simp [μ], rfl, v, hv_ne, hv⟩
  have hne : (pureImaginaryEigenvalueModuli A).Nonempty := ⟨‖μ‖, hmem_E⟩
  rw [tMaxInvertible_eq_of_nonempty A hne] at hlt
  have hsSup_pos := sSup_pureImaginaryEigenvalueModuli_pos A hne
  have ht_lt := WithTop.coe_lt_coe.mp hlt
  have hsSup_lt : sSup (pureImaginaryEigenvalueModuli A) < 2 * Real.pi / t :=
    (lt_div_iff₀ ht).mpr (by rwa [lt_div_iff₀ hsSup_pos, mul_comm] at ht_lt)
  linarith [le_csSup (bddAbove_pureImaginaryEigenvalueModuli A) hmem_E]

/-- Existence of a nondegenerate open interval `(0, δ) ⊆ invertibleIntegralTimes A`. -/
theorem exists_pos_mem_invertibleIntegralTimes {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ Set.Ioo 0 δ ⊆ invertibleIntegralTimes A := by
  by_cases hne : (pureImaginaryEigenvalueModuli A).Nonempty
  · refine ⟨2 * Real.pi / sSup (pureImaginaryEigenvalueModuli A),
      div_pos (mul_pos two_pos Real.pi_pos) (sSup_pureImaginaryEigenvalueModuli_pos A hne),
      fun t ht ↦ mem_invertibleIntegralTimes_of_lt_tMaxInvertible A ht.1 ?_⟩
    rw [tMaxInvertible_eq_of_nonempty A hne]; exact WithTop.coe_lt_coe.mpr ht.2
  · refine ⟨1, one_pos, fun t ht ↦ mem_invertibleIntegralTimes_of_lt_tMaxInvertible A ht.1 ?_⟩
    rw [tMaxInvertible_eq_top A hne]; exact WithTop.coe_lt_top t

end InvertibilityInterval

/-- For any $t \in \mathbb{I}$, there exists a positive Taylor order $k$ such that
$\mathcal{T}(t, k)$ is invertible (`subsec:InvertibilityOfIntegral`). -/
theorem exists_invertible_taylorExpIntegral {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {t : ℝ} (ht : t ∈ invertibleIntegralTimes A) :
    ∃ k : ℕ, 0 < k ∧ IsUnit (taylorExpIntegral A t k) := by
  let P : Matrix n n ℝ := ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A)
  have hlim : Tendsto (fun k : ℕ ↦ ‖P - taylorExpIntegral A t k‖ * ‖P⁻¹‖) atTop (𝓝 0) := by
    convert ((tendsto_const_nhds (x := P).sub (tendsto_taylorExpIntegral A t)).norm.mul_const
      ‖P⁻¹‖) using 2
    simp [P]
  obtain ⟨k, hk1, hlt⟩ :=
    ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨k, hk1, isUnit_of_norm_sub_mul_lt_one ht.2 hlt⟩

end IntegralInvertibility

end

end Papers.arxiv_2112_13503
