module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. R. Parthasarathy,
"A pedagogical note on the computation of relative entropy of two n-mode gaussian states",
arXiv:2102.06708 (v2), https://arxiv.org/abs/2102.06708. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.arxiv_2102_06708.PhaseSpace
public import Papers.arxiv_2102_06708.SymplecticMetaplectic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Thermal Eigenvalue Distributions, Symplectic Parametrization, and Density Operators

This module formalizes the single-mode and $n$-mode thermal Fock distributions, Bernoulli
particle-detection probabilities, scalar von Neumann entropy formulas, `cothHalf` bijection with
Williamson symplectic eigenvalues, structure-theorem Gaussian state parametrizations, symplectic and
disentangling symmetries, 1-mode marginals, and the general Hilbert-space `IsDensityOp` predicate
for Sections 4–6 of K. R. Parthasarathy, *"A pedagogical note on the computation of relative entropy
of two $n$-mode gaussian states"*, `arXiv:2102.06708v2`.

## Main declarations

* `Papers.«arxiv-2102.06708».hasSum_thermalFockProb`,
  `Papers.«arxiv-2102.06708».thermalFockProb_zero`,
  `Papers.«arxiv-2102.06708».tsum_thermalFockProb_succ`:
  normalization and Bernoulli particle-detection trial probabilities $1 - e^{-s}$ and $e^{-s}$ for
  single-mode thermal states (Section 4, Eq. 4.1, lines 238–240; Section 5, Remark 3).
* `Papers.«arxiv-2102.06708».extendedThermalFockProb`,
  `Papers.«arxiv-2102.06708».prodThermalFockProb`:
  extended single-mode and $n$-mode Fock eigenvalue distributions for $0 < s_k \le \infty$.
* `Papers.«arxiv-2102.06708».thermalVonNeumannEntropy_eq`,
  `Papers.«arxiv-2102.06708».tendsto_thermalVonNeumannEntropy_atTop`:
  von Neumann entropy $S(\rho(s)) = \frac{H(e^{-s})}{1 - e^{-s}}$ and zero-temperature limit
  (Section 4, Eq. 4.2, lines 242–250).
* `Papers.«arxiv-2102.06708».existsUnique_thermalParam_of_symplecticEigenvalue`,
  `Papers.«arxiv-2102.06708».existsUnique_extendedThermalParam_of_symplecticEigenvalue`:
  bijection between Williamson symplectic eigenvalues $\nu \ge 1/2$ and extended inverse
  temperatures $0 < s \le \infty$ (Section 4, lines 251–261).
* `Papers.«arxiv-2102.06708».standardGaussianState`,
  `Papers.«arxiv-2102.06708».extendedStandardGaussianState`,
  `Papers.«arxiv-2102.06708».symplecticConj`,
  `Papers.«arxiv-2102.06708».disentangleGaussian`,
  `Papers.«arxiv-2102.06708».marginalGaussianState`:
  Gaussian structure-theorem parametrization, symplectic/disentangling symmetries (Eq. 4.3–4.5,
  5.11–5.14, 6.2–6.8), and 1-mode marginal Gaussian states (Observation 1).
* `Papers.«arxiv-2102.06708».IsDensityOp`: trace-class positive unit-trace density operators on an
  arbitrary complex Hilbert space.

## Source correspondence

* Section 4, Eq. (4.1)–(4.6), lines 234–267: all thermal distribution, entropy, and `cothHalf` /
  `thermalDiag` / `extendedThermalDiag` theorems.
* Section 5, Eq. (5.11)–(5.14) & Observation 1, lines 350–404: `symplecticConj`,
  `disentangleGaussian`, `marginalGaussianState`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Topology Matrix Complex
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder ENNReal

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

/-! ### 1. Single-mode and $n$-mode thermal Fock distributions and Bernoulli trials -/

/-- Equivalent exponential form $p_s(m) = (1 - e^{-s}) e^{-m s}$ of `thermalFockProb`. -/
theorem thermalFockProb_eq_exp (s : ℝ) (m : ℕ) :
    thermalFockProb s m = (1 - Real.exp (-s)) * Real.exp (-(m : ℝ) * s) := by
  rw [thermalFockProb_def, ← Real.exp_nat_mul]
  ring_nf

private theorem exp_neg_lt_one_of_pos {s : ℝ} (hs : 0 < s) : Real.exp (-s) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)

theorem one_sub_exp_neg_pos {s : ℝ} (hs : 0 < s) : 0 < 1 - Real.exp (-s) :=
  sub_pos.mpr (exp_neg_lt_one_of_pos hs)

/-- Every Fock-basis eigenvalue $p_s(m)$ of $\rho(s)$ is strictly positive for $s > 0$. -/
theorem thermalFockProb_pos {s : ℝ} (hs : 0 < s) (m : ℕ) : 0 < thermalFockProb s m := by
  rw [thermalFockProb_def]
  exact mul_pos (one_sub_exp_neg_pos hs) (pow_pos (Real.exp_pos (-s)) m)

theorem thermalFockProb_nonneg {s : ℝ} (hs : 0 < s) (m : ℕ) : 0 ≤ thermalFockProb s m :=
  (thermalFockProb_pos hs m).le

/-- **No-particle detection probability** (Section 4, line 240; Section 5, Remark 3, line 497):
the probability of detecting zero particles in the thermal state $\rho(s)$ is $1 - e^{-s}$. -/
@[simp]
theorem thermalFockProb_zero (s : ℝ) : thermalFockProb s 0 = 1 - Real.exp (-s) := by
  simp [thermalFockProb_def]

theorem thermalFockProb_succ (s : ℝ) (m : ℕ) :
    thermalFockProb s (m + 1) = Real.exp (-s) * thermalFockProb s m := by
  simp only [thermalFockProb_def, pow_succ]
  ring

/-- The Fock-basis eigenvalues of $\rho(s)$ sum to $1$ ($\mathrm{Tr}\,\rho(s) = 1$) for $s > 0$. -/
theorem hasSum_thermalFockProb {s : ℝ} (hs : 0 < s) :
    HasSum (thermalFockProb s) 1 := by
  have hgeom : HasSum (fun m : ℕ ↦ (Real.exp (-s)) ^ m) (1 - Real.exp (-s))⁻¹ :=
    hasSum_geometric_of_lt_one (Real.exp_pos (-s)).le (exp_neg_lt_one_of_pos hs)
  have hne : 1 - Real.exp (-s) ≠ 0 := (one_sub_exp_neg_pos hs).ne'
  have h := hgeom.mul_left (1 - Real.exp (-s))
  rw [mul_inv_cancel₀ hne] at h
  exact h.congr_fun fun m ↦ thermalFockProb_def s m

@[simp]
theorem tsum_thermalFockProb {s : ℝ} (hs : 0 < s) :
    ∑' m : ℕ, thermalFockProb s m = 1 :=
  (hasSum_thermalFockProb hs).tsum_eq

/-- **Bernoulli particle-detection probability** (Section 4, lines 238–240; Section 5, Remark 3,
lines 491–496): $\Pr(\#\text{particles} \ge 1) = \sum_{m=0}^\infty p_s(m + 1) = e^{-s}$. -/
theorem hasSum_thermalFockProb_succ {s : ℝ} (hs : 0 < s) :
    HasSum (fun m : ℕ ↦ thermalFockProb s (m + 1)) (Real.exp (-s)) := by
  have h := (hasSum_thermalFockProb hs).mul_left (Real.exp (-s))
  simpa [thermalFockProb_succ] using h

@[simp]
theorem tsum_thermalFockProb_succ {s : ℝ} (hs : 0 < s) :
    ∑' m : ℕ, thermalFockProb s (m + 1) = Real.exp (-s) :=
  (hasSum_thermalFockProb_succ hs).tsum_eq

/-- Mean particle number $\langle a^\dagger a \rangle_{\rho(s)} = \sum_{m=0}^\infty m\,p_s(m) =
\frac{e^{-s}}{1 - e^{-s}}$ in the thermal state $\rho(s)$ for $s > 0$. -/
theorem hasSum_mul_thermalFockProb {s : ℝ} (hs : 0 < s) :
    HasSum (fun m : ℕ ↦ (m : ℝ) * thermalFockProb s m)
      (Real.exp (-s) / (1 - Real.exp (-s))) := by
  have hnorm : ‖Real.exp (-s)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos (-s)).le]
    exact exp_neg_lt_one_of_pos hs
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (1 - Real.exp (-s))
  have hne : 1 - Real.exp (-s) ≠ 0 := (one_sub_exp_neg_pos hs).ne'
  have hval :
      (1 - Real.exp (-s)) * (Real.exp (-s) / (1 - Real.exp (-s)) ^ 2) =
        Real.exp (-s) / (1 - Real.exp (-s)) := by
    rw [sq, ← div_div, mul_div_cancel₀ _ hne]
  have hfun :
      (fun m : ℕ ↦ (1 - Real.exp (-s)) * ((m : ℝ) * (Real.exp (-s)) ^ m)) =
        fun m : ℕ ↦ (m : ℝ) * thermalFockProb s m := by
    ext m
    simp only [thermalFockProb_def]
    ring
  rwa [hfun, hval] at h1

@[simp]
theorem tsum_mul_thermalFockProb {s : ℝ} (hs : 0 < s) :
    ∑' m : ℕ, (m : ℝ) * thermalFockProb s m = Real.exp (-s) / (1 - Real.exp (-s)) :=
  (hasSum_mul_thermalFockProb hs).tsum_eq

/-- Zero-temperature limit $\lim_{s \to \infty} p_s(m) = p_\infty(m) = \delta_{m,0}$
(Section 4, line 248). -/
theorem tendsto_thermalFockProb_atTop (m : ℕ) :
    Tendsto (fun s : ℝ ↦ thermalFockProb s m) atTop (𝓝 (vacuumFockProb m)) := by
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h1 : Tendsto (fun s : ℝ ↦ 1 - Real.exp (-s)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp
  rcases eq_or_ne m 0 with rfl | hm
  · simpa [thermalFockProb_def, vacuumFockProb_def] using h1
  · have hpow : Tendsto (fun s : ℝ ↦ (Real.exp (-s)) ^ m) atTop (𝓝 0) := by
      simpa [zero_pow hm] using hexp.pow m
    simpa [thermalFockProb_def, vacuumFockProb_ne_zero hm] using h1.mul hpow

/-- Extended single-mode Fock eigenvalue distribution for $0 < s \le \infty$:
equals `vacuumFockProb` when $s = \infty$ (`⊤ : EReal`) and `thermalFockProb s.toReal` otherwise. -/
def extendedThermalFockProb (s : EReal) (m : ℕ) : ℝ :=
  if s = ⊤ then vacuumFockProb m else thermalFockProb s.toReal m

theorem extendedThermalFockProb_def (s : EReal) (m : ℕ) :
    extendedThermalFockProb s m =
      if s = ⊤ then vacuumFockProb m else thermalFockProb s.toReal m := by rfl

@[simp]
theorem extendedThermalFockProb_top (m : ℕ) :
    extendedThermalFockProb ⊤ m = vacuumFockProb m := ite_eq_left rfl

@[simp]
theorem extendedThermalFockProb_coe (s : ℝ) (m : ℕ) :
    extendedThermalFockProb (s : EReal) m = thermalFockProb s m := by
  simp [extendedThermalFockProb]

theorem extendedThermalFockProb_nonneg {s : EReal} (hs : (0 : EReal) < s) (m : ℕ) :
    0 ≤ extendedThermalFockProb s m := by
  by_cases htop : s = ⊤
  · subst htop
    rcases eq_or_ne m 0 with rfl | hm
    · simp [vacuumFockProb_def]
    · simp [vacuumFockProb_def, hm]
  · rw [extendedThermalFockProb_def, ite_eq_right htop]
    exact thermalFockProb_nonneg (EReal.toReal_pos hs htop) m

theorem hasSum_vacuumFockProb : HasSum vacuumFockProb 1 :=
  (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun m ↦ vacuumFockProb_def m

theorem hasSum_extendedThermalFockProb {s : EReal} (hs : (0 : EReal) < s) :
    HasSum (extendedThermalFockProb s) 1 := by
  by_cases htop : s = ⊤
  · subst htop
    exact hasSum_vacuumFockProb.congr_fun fun m ↦ extendedThermalFockProb_top m
  · have hpos : 0 < s.toReal := EReal.toReal_pos hs htop
    exact (hasSum_thermalFockProb hpos).congr_fun fun m ↦ by
      rw [extendedThermalFockProb_def, ite_eq_right htop]

/-- Product Fock-basis eigenvalue distribution $\prod_{k=1}^n p_{s_k}(m_k)$ of the $n$-mode
thermal product state $\rho(s_1) \otimes \dots \otimes \rho(s_n)$ for $0 < s_k \le \infty$. -/
def prodThermalFockProb (s : Fin n → EReal) (m : Fin n → ℕ) : ℝ :=
  ∏ k : Fin n, extendedThermalFockProb (s k) (m k)

theorem prodThermalFockProb_def (s : Fin n → EReal) (m : Fin n → ℕ) :
    prodThermalFockProb s m = ∏ k : Fin n, extendedThermalFockProb (s k) (m k) := by rfl

theorem prodThermalFockProb_nonneg {s : Fin n → EReal} (hs : ∀ k, (0 : EReal) < s k)
    (m : Fin n → ℕ) : 0 ≤ prodThermalFockProb s m :=
  Finset.prod_nonneg fun k _ ↦ extendedThermalFockProb_nonneg (hs k) (m k)

theorem hasSum_prodThermalFockProb :
    ∀ {n : ℕ} {s : Fin n → EReal}, (∀ k : Fin n, (0 : EReal) < s k) →
      HasSum (prodThermalFockProb s) 1
  | 0, s, _ => by
      have huniq : Unique (Fin 0 → ℕ) := Pi.uniqueOfIsEmpty _
      have h0 : prodThermalFockProb s default = 1 := by simp [prodThermalFockProb_def]
      rw [← h0]
      exact hasSum_unique (prodThermalFockProb s)
  | n + 1, s, hs => by
      have hs0 : HasSum (extendedThermalFockProb (s 0)) 1 :=
        hasSum_extendedThermalFockProb (hs 0)
      have hst : HasSum (prodThermalFockProb (fun j : Fin n ↦ s j.succ)) 1 :=
        hasSum_prodThermalFockProb (fun j ↦ hs j.succ)
      have hsum_prod : Summable (fun p : ℕ × (Fin n → ℕ) ↦
          extendedThermalFockProb (s 0) p.1 *
            prodThermalFockProb (fun j : Fin n ↦ s j.succ) p.2) :=
        Summable.mul_of_nonneg hs0.summable hst.summable
          (extendedThermalFockProb_nonneg (hs 0))
          (prodThermalFockProb_nonneg (fun j ↦ hs j.succ))
      have hprod := hsum_prod.hasSum
      have htsum :
          (∑' p : ℕ × (Fin n → ℕ),
            extendedThermalFockProb (s 0) p.1 *
              prodThermalFockProb (fun j : Fin n ↦ s j.succ) p.2) = 1 := by
        rw [← tsum_mul_tsum_of_summable_norm
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun m ↦ le_of_eq (Real.norm_of_nonneg
              (extendedThermalFockProb_nonneg (hs 0) m))) hs0.summable)
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun m ↦ le_of_eq (Real.norm_of_nonneg
              (prodThermalFockProb_nonneg (fun j ↦ hs j.succ) m))) hst.summable),
          hs0.tsum_eq, hst.tsum_eq, mul_one]
      rw [htsum] at hprod
      let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
        Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
      rw [← e.hasSum_iff]
      refine hprod.congr_fun fun p ↦ ?_
      dsimp only [Function.comp_apply, e, Fin.consEquiv_apply]
      rw [prodThermalFockProb_def, Fin.prod_univ_succ, prodThermalFockProb_def]
      simp

/-! ### 2. Scalar von Neumann entropy of single-mode and $n$-mode thermal states (Eq. 4.2, 4.6) -/

theorem negMulLog_thermalFockProb {s : ℝ} (hs : 0 < s) (m : ℕ) :
    Real.negMulLog (thermalFockProb s m) =
      -Real.log (1 - Real.exp (-s)) * thermalFockProb s m +
        s * ((m : ℝ) * thermalFockProb s m) := by
  have h1 : 0 < 1 - Real.exp (-s) := one_sub_exp_neg_pos hs
  have h2 : 0 < (Real.exp (-s)) ^ m := pow_pos (Real.exp_pos (-s)) m
  rw [Real.negMulLog, thermalFockProb_def, Real.log_mul h1.ne' h2.ne', Real.log_pow,
    Real.log_exp]
  ring

/-- **Convergent Fock-series proof of Eq. (4.2)**: for $0 < s < \infty$,
$\sum_{m=0}^\infty -p_s(m)\log p_s(m) = \frac{H(e^{-s})}{1 - e^{-s}}$. -/
theorem hasSum_negMulLog_thermalFockProb {s : ℝ} (hs : 0 < s) :
    HasSum (fun m : ℕ ↦ Real.negMulLog (thermalFockProb s m))
      (Real.binEntropy (Real.exp (-s)) / (1 - Real.exp (-s))) := by
  have h1 := (hasSum_thermalFockProb hs).mul_left (-Real.log (1 - Real.exp (-s)))
  have h2 := (hasSum_mul_thermalFockProb hs).mul_left s
  have hsum := h1.add h2
  have hfun :
      (fun m : ℕ ↦
        -Real.log (1 - Real.exp (-s)) * thermalFockProb s m +
          s * ((m : ℝ) * thermalFockProb s m)) =
        fun m : ℕ ↦ Real.negMulLog (thermalFockProb s m) :=
    funext fun m ↦ (negMulLog_thermalFockProb hs m).symm
  have hne : 1 - Real.exp (-s) ≠ 0 := (one_sub_exp_neg_pos hs).ne'
  have hval :
      -Real.log (1 - Real.exp (-s)) * 1 + s * (Real.exp (-s) / (1 - Real.exp (-s))) =
        Real.binEntropy (Real.exp (-s)) / (1 - Real.exp (-s)) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      Real.log_exp]
    field_simp [hne]
    ring
  rwa [hfun, hval] at hsum

/-- **Equation (4.2)**: the von Neumann entropy of the single-mode thermal state $\rho(s)$
($0 < s < \infty$) is $S(\rho(s)) = \frac{H(e^{-s})}{1 - e^{-s}}$. -/
theorem thermalVonNeumannEntropy_eq {s : ℝ} (hs : 0 < s) :
    thermalVonNeumannEntropy s =
      Real.binEntropy (Real.exp (-s)) / (1 - Real.exp (-s)) := by
  rw [thermalVonNeumannEntropy_def]
  exact (hasSum_negMulLog_thermalFockProb hs).tsum_eq

/-- The vacuum state $\rho(\infty) = \vert\Omega\rangle\langle\Omega\vert$ has von Neumann entropy
$S(\rho(\infty)) = 0$ (Section 4, line 249). -/
theorem vacuumVonNeumannEntropy_eq_zero :
    ∑' m : ℕ, Real.negMulLog (vacuumFockProb m) = 0 := by
  have hzero : (fun m : ℕ ↦ Real.negMulLog (vacuumFockProb m)) = fun _ ↦ 0 := by
    ext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [vacuumFockProb_def]
    · simp [vacuumFockProb_def, hm]
  rw [hzero, tsum_zero]

/-- Zero-temperature entropy limit $\lim_{s \to \infty} S(\rho(s)) = S(\rho(\infty)) = 0$
(Section 4, lines 248–250). -/
theorem tendsto_thermalVonNeumannEntropy_atTop :
    Tendsto thermalVonNeumannEntropy atTop (𝓝 0) := by
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hbin : Tendsto (fun s : ℝ ↦ Real.binEntropy (Real.exp (-s))) atTop (𝓝 0) := by
    have h1 := (Real.binEntropy_continuous.tendsto 0).comp hexp
    rw [Real.binEntropy_zero] at h1
    exact h1
  have hden : Tendsto (fun s : ℝ ↦ 1 - Real.exp (-s)) atTop (𝓝 1) := by
    have h1 := hexp.const_sub (1 : ℝ)
    rw [sub_zero] at h1
    exact h1
  have hquot :
      Tendsto (fun s : ℝ ↦ Real.binEntropy (Real.exp (-s)) / (1 - Real.exp (-s)))
        atTop (𝓝 0) := by
    have h1 := hbin.div hden one_ne_zero
    rw [zero_div] at h1
    exact h1
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (thermalVonNeumannEntropy_eq hs).symm

theorem gaussianVonNeumannEntropy_eq_sum_thermal {s : Fin n → ℝ}
    (hs : ∀ k : Fin n, 0 < s k) :
    gaussianVonNeumannEntropy s = ∑ k : Fin n, thermalVonNeumannEntropy (s k) := by
  rw [gaussianVonNeumannEntropy_def]
  exact Finset.sum_congr rfl fun k _ ↦ (thermalVonNeumannEntropy_eq (hs k)).symm

/-! ### 3. Symplectic eigenvalues, `cothHalf` bijection, and Gaussian state symmetries -/

theorem cothHalf_eq_cosh_div_sinh (s : ℝ) :
    cothHalf s = (1 / 2) * (Real.cosh (s / 2) / Real.sinh (s / 2)) := by
  rw [cothHalf_def, Real.cosh_eq, Real.sinh_eq]
  have hpos : Real.exp (s / 2) ≠ 0 := (Real.exp_pos (s / 2)).ne'
  have hexp : Real.exp (-s) = Real.exp (-(s / 2)) / Real.exp (s / 2) := by
    rw [← Real.exp_sub]
    ring_nf
  rw [hexp]
  field_simp [hpos]

theorem cothHalf_eq_one_add_two_div {s : ℝ} (hs : s ≠ 0) :
    cothHalf s = (1 / 2) * (1 + 2 * Real.exp (-s) / (1 - Real.exp (-s))) := by
  have hne : 1 - Real.exp (-s) ≠ 0 := by
    intro h
    have h1 : Real.exp (-s) = 1 := by linarith
    rw [Real.exp_eq_one_iff, neg_eq_zero] at h1
    exact hs h1
  rw [cothHalf_def]
  field_simp [hne]
  ring

theorem cothHalf_eq_one_add_exp_div (s : ℝ) :
    cothHalf s = (1 / 2) * ((1 + Real.exp s) / (Real.exp s - 1)) := by
  rw [cothHalf_def, Real.exp_neg]
  have hpos : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  field_simp [hpos]
  ring

theorem one_half_lt_cothHalf {s : ℝ} (hs : 0 < s) : 1 / 2 < cothHalf s := by
  rw [cothHalf_eq_one_add_two_div hs.ne']
  have hpos : 0 < 2 * Real.exp (-s) / (1 - Real.exp (-s)) :=
    div_pos (mul_pos two_pos (Real.exp_pos (-s))) (one_sub_exp_neg_pos hs)
  linarith

theorem one_half_le_cothHalf {s : ℝ} (hs : 0 < s) : 1 / 2 ≤ cothHalf s :=
  (one_half_lt_cothHalf hs).le

theorem cothHalf_strictAntiOn : StrictAntiOn cothHalf (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [Set.mem_Ioi] at hs₁ hs₂
  rw [cothHalf_eq_one_add_two_div hs₁.ne', cothHalf_eq_one_add_two_div hs₂.ne']
  have hexp : Real.exp (-s₂) < Real.exp (-s₁) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hlt)
  have hd₁ : 0 < 1 - Real.exp (-s₁) := one_sub_exp_neg_pos hs₁
  have hd₂ : 0 < 1 - Real.exp (-s₂) := one_sub_exp_neg_pos hs₂
  have hfrac :
      2 * Real.exp (-s₂) / (1 - Real.exp (-s₂)) <
        2 * Real.exp (-s₁) / (1 - Real.exp (-s₁)) := by
    rw [div_lt_div_iff₀ hd₂ hd₁]
    linarith
  linarith

/-- For every symplectic eigenvalue $\nu > 1/2$, there exists a unique finite inverse temperature
$s > 0$ such that $\frac{1}{2}\coth\left(\frac{s}{2}\right) = \nu$ (Section 4, lines 251–261). -/
theorem existsUnique_thermalParam_of_symplecticEigenvalue {ν : ℝ} (hν : 1 / 2 < ν) :
    ∃! s : ℝ, 0 < s ∧ cothHalf s = ν := by
  let s₀ : ℝ := Real.log ((2 * ν + 1) / (2 * ν - 1))
  have hden : 0 < 2 * ν - 1 := by linarith
  have hgt : 1 < (2 * ν + 1) / (2 * ν - 1) := (one_lt_div hden).mpr (by linarith)
  have hs₀ : 0 < s₀ := Real.log_pos hgt
  have hexp_s₀ : Real.exp (-s₀) = (2 * ν - 1) / (2 * ν + 1) := by
    have hnum : 0 < 2 * ν + 1 := by linarith
    rw [Real.exp_neg, Real.exp_log (div_pos hnum hden), inv_div]
  have hs₀_eq : cothHalf s₀ = ν := by
    rw [cothHalf_def, hexp_s₀]
    have hnum : 2 * ν + 1 ≠ 0 := by linarith
    field_simp [hnum, hden.ne']
    ring
  refine ⟨s₀, ⟨hs₀, hs₀_eq⟩, ?_⟩
  rintro s ⟨hs, hc⟩
  exact cothHalf_strictAntiOn.injOn hs hs₀ (hc.trans hs₀_eq.symm)

theorem one_half_le_extendedCothHalf {s : EReal} (hs : (0 : EReal) < s) :
    1 / 2 ≤ extendedCothHalf s := by
  by_cases htop : s = ⊤
  · simp [htop]
  · rw [extendedCothHalf_def, ite_eq_right htop]
    exact one_half_le_cothHalf (EReal.toReal_pos hs htop)

theorem extendedCothHalf_strictAntiOn : StrictAntiOn extendedCothHalf (Set.Ioi (0 : EReal)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [Set.mem_Ioi] at hs₁ hs₂
  by_cases h₂ : s₂ = ⊤
  · subst h₂
    have h₁ : s₁ ≠ ⊤ := hlt.ne_top
    rw [extendedCothHalf_top, extendedCothHalf_def, ite_eq_right h₁]
    exact one_half_lt_cothHalf (EReal.toReal_pos hs₁ h₁)
  · have h₁ : s₁ ≠ ⊤ := fun h ↦ h₂ (top_unique (h ▸ hlt.le))
    rw [extendedCothHalf_def, ite_eq_right h₂, extendedCothHalf_def, ite_eq_right h₁]
    have hbot₁ : s₁ ≠ ⊥ := ne_bot_of_gt hs₁
    have hbot₂ : s₂ ≠ ⊥ := ne_bot_of_gt hs₂
    have hlt_real : s₁.toReal < s₂.toReal := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal h₁ hbot₁, EReal.coe_toReal h₂ hbot₂]
      exact hlt
    exact cothHalf_strictAntiOn (EReal.toReal_pos hs₁ h₁) (EReal.toReal_pos hs₂ h₂) hlt_real

/-- Extended inverse temperature $s(\nu) \in (0, \infty]$ associated to a symplectic eigenvalue
$\nu \ge 1/2$, sending $\nu = 1/2$ to $\infty$ and $\nu > 1/2$ to
$\log\frac{2\nu + 1}{2\nu - 1}$. -/
def symplecticEigenvalueToThermal (ν : ℝ) : EReal :=
  if ν ≤ 1 / 2 then ⊤ else ((Real.log ((2 * ν + 1) / (2 * ν - 1)) : ℝ) : EReal)

theorem symplecticEigenvalueToThermal_def (ν : ℝ) :
    symplecticEigenvalueToThermal ν =
      if ν ≤ 1 / 2 then ⊤ else ((Real.log ((2 * ν + 1) / (2 * ν - 1)) : ℝ) : EReal) := by rfl

theorem symplecticEigenvalueToThermal_pos (ν : ℝ) :
    (0 : EReal) < symplecticEigenvalueToThermal ν := by
  by_cases hle : ν ≤ 1 / 2
  · rw [symplecticEigenvalueToThermal_def, ite_eq_left hle]
    exact EReal.zero_lt_top
  · have hgt : 1 / 2 < ν := lt_of_not_ge hle
    have hden : 0 < 2 * ν - 1 := by linarith
    have hlog : 0 < Real.log ((2 * ν + 1) / (2 * ν - 1)) :=
      Real.log_pos ((one_lt_div hden).mpr (by linarith))
    rw [symplecticEigenvalueToThermal_def, ite_eq_right hle]
    exact EReal.coe_pos.mpr hlog

theorem extendedCothHalf_symplecticEigenvalueToThermal {ν : ℝ} (hν : 1 / 2 ≤ ν) :
    extendedCothHalf (symplecticEigenvalueToThermal ν) = ν := by
  rcases eq_or_lt_of_le hν with rfl | hgt
  · simp [symplecticEigenvalueToThermal_def]
  · have hnot : ¬ν ≤ 1 / 2 := not_le.mpr hgt
    rw [symplecticEigenvalueToThermal_def, ite_eq_right hnot, extendedCothHalf_coe]
    have hden : 0 < 2 * ν - 1 := by linarith
    have hnum : 0 < 2 * ν + 1 := by linarith
    have hexp :
        Real.exp (-Real.log ((2 * ν + 1) / (2 * ν - 1))) = (2 * ν - 1) / (2 * ν + 1) := by
      rw [Real.exp_neg, Real.exp_log (div_pos hnum hden), inv_div]
    rw [cothHalf_def, hexp]
    field_simp [hnum.ne', hden.ne']
    ring

theorem symplecticEigenvalueToThermal_antitoneOn :
    AntitoneOn symplecticEigenvalueToThermal (Set.Ici (1 / 2 : ℝ)) := by
  intro ν₁ hν₁ ν₂ hν₂ hle
  by_contra! hlt
  have hs₁ := symplecticEigenvalueToThermal_pos ν₁
  have hs₂ := symplecticEigenvalueToThermal_pos ν₂
  have hc := extendedCothHalf_strictAntiOn hs₁ hs₂ hlt
  rw [extendedCothHalf_symplecticEigenvalueToThermal hν₂,
    extendedCothHalf_symplecticEigenvalueToThermal hν₁] at hc
  linarith

/-- For every symplectic eigenvalue $\nu \ge 1/2$, there exists a unique extended inverse
temperature $s \in (0, \infty]$ with `extendedCothHalf s = ν` (Section 4, lines 251–261). -/
theorem existsUnique_extendedThermalParam_of_symplecticEigenvalue {ν : ℝ} (hν : 1 / 2 ≤ ν) :
    ∃! s : EReal, (0 : EReal) < s ∧ extendedCothHalf s = ν := by
  refine ⟨symplecticEigenvalueToThermal ν,
    ⟨symplecticEigenvalueToThermal_pos ν,
      extendedCothHalf_symplecticEigenvalueToThermal hν⟩, ?_⟩
  rintro s ⟨hs, hc⟩
  exact extendedCothHalf_strictAntiOn.injOn hs (symplecticEigenvalueToThermal_pos ν)
    (hc.trans (extendedCothHalf_symplecticEigenvalueToThermal hν).symm)

theorem thermalDiag_eq_williamsonDiag (s : Fin n → ℝ) :
    thermalDiag s = Matrix.williamsonDiag (fun k ↦ cothHalf (s k)) := by
  rw [thermalDiag_def, thermalDiag0_def, Matrix.williamsonDiag_def]

@[simp]
theorem thermalDiag_eq_diagonal (s : Fin n → ℝ) :
    thermalDiag s =
      Matrix.diagonal (Sum.elim (fun k ↦ cothHalf (s k)) (fun k ↦ cothHalf (s k))) := by
  rw [thermalDiag_eq_williamsonDiag, Matrix.williamsonDiag_eq_diagonal_sumElim]

theorem transpose_thermalDiag (s : Fin n → ℝ) :
    (thermalDiag s)ᵀ = thermalDiag s := by
  rw [thermalDiag_eq_diagonal, Matrix.diagonal_transpose]

theorem isGaussianCovariance_thermalDiag {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) :
    IsGaussianCovariance (thermalDiag s) := by
  rw [thermalDiag_eq_williamsonDiag, isGaussianCovariance_williamsonDiag_iff]
  exact fun k ↦ one_half_le_cothHalf (hs k)

theorem isGaussianCovariance_extendedThermalDiag {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    IsGaussianCovariance (extendedThermalDiag s) := by
  rw [extendedThermalDiag_def, isGaussianCovariance_williamsonDiag_iff]
  exact fun k ↦ one_half_le_extendedCothHalf (hs k)

/-- The $n$-mode Gaussian state $\rho(\mathbf{m}, C)$ in the structure-theorem parametrization of
Eq. (4.3)–(4.5), with mean $\mathbf{m} \in \mathbb{C}^n$ and covariance
$C = (L^{-1})^T D(\mathbf{s}) L^{-1}$ ($0 < s_k < \infty$). -/
def standardGaussianState (m : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ)
    (s : Fin n → ℝ) (hs : ∀ k : Fin n, 0 < s k) : GaussianState n where
  mean := m
  cov := (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * thermalDiag s *
    (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1
  cov_isGaussian := (isGaussianCovariance_thermalDiag hs).symplectic_conj (L⁻¹).2

@[simp]
theorem standardGaussianState_mean (m : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ)
    (s : Fin n → ℝ) (hs : ∀ k : Fin n, 0 < s k) :
    (standardGaussianState m L s hs).mean = m := by rfl

@[simp]
theorem standardGaussianState_cov (m : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ)
    (s : Fin n → ℝ) (hs : ∀ k : Fin n, 0 < s k) :
    (standardGaussianState m L s hs).cov =
      (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * thermalDiag s *
        (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 := by rfl

/-- Extended-parameter structure-theorem Gaussian state for $0 < s_k \le \infty$ (Eq. 4.3–4.5). -/
def extendedStandardGaussianState (m : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ)
    (s : Fin n → EReal) (hs : ∀ k : Fin n, (0 : EReal) < s k) : GaussianState n where
  mean := m
  cov := (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * extendedThermalDiag s *
    (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1
  cov_isGaussian := (isGaussianCovariance_extendedThermalDiag hs).symplectic_conj (L⁻¹).2

@[simp]
theorem extendedStandardGaussianState_mean (m : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ)
    (s : Fin n → EReal) (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    (extendedStandardGaussianState m L s hs).mean = m := by rfl

@[simp]
theorem extendedStandardGaussianState_cov (m : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ)
    (s : Fin n → EReal) (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    (extendedStandardGaussianState m L s hs).cov =
      (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * extendedThermalDiag s *
        (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 := by rfl

/-- Symplectic transformation $\Gamma(M)^{-1} \rho(\mathbf{m}, C) \Gamma(M) =
\rho(M^{-1} \circ \mathbf{m}, M^T C M)$ of an $n$-mode Gaussian state (Section 5, line 385). -/
def symplecticConj (M : Matrix.symplecticGroup (Fin n) ℝ) (ρ : GaussianState n) :
    GaussianState n where
  mean := symplecticAction ((M⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) ρ.mean
  cov := M.1ᵀ * ρ.cov * M.1
  cov_isGaussian := ρ.cov_isGaussian.symplectic_conj M.2

@[simp]
theorem symplecticConj_mean (M : Matrix.symplecticGroup (Fin n) ℝ) (ρ : GaussianState n) :
    (symplecticConj M ρ).mean =
      symplecticAction ((M⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) ρ.mean := by rfl

@[simp]
theorem symplecticConj_cov (M : Matrix.symplecticGroup (Fin n) ℝ) (ρ : GaussianState n) :
    (symplecticConj M ρ).cov = M.1ᵀ * ρ.cov * M.1 := by rfl

/-- The disentangled Gaussian state $\rho'(\mathbf{m}', C') =
(W(\pmb{\ell})\Gamma(L))^{-1}\rho(\mathbf{m}, C)W(\pmb{\ell})\Gamma(L)$ of **Lemma 4**
(Eq. 5.11–5.14). -/
def disentangleGaussian (ℓ : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ)
    (ρ : GaussianState n) : GaussianState n :=
  symplecticConj L (weylShift (-ℓ) ρ)

theorem disentangleGaussian_def (ℓ : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ)
    (ρ : GaussianState n) :
    disentangleGaussian ℓ L ρ = symplecticConj L (weylShift (-ℓ) ρ) := by rfl

@[simp]
theorem disentangleGaussian_mean (ℓ : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ)
    (ρ : GaussianState n) :
    (disentangleGaussian ℓ L ρ).mean =
      symplecticAction ((L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) (ρ.mean - ℓ) := by
  simp [disentangleGaussian_def, sub_eq_add_neg]

@[simp]
theorem disentangleGaussian_cov (ℓ : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ)
    (ρ : GaussianState n) :
    (disentangleGaussian ℓ L ρ).cov = L.1ᵀ * ρ.cov * L.1 := by
  simp [disentangleGaussian_def]

theorem disentangleGaussian_standardForm (ℓ : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ)
    (t : Fin n → ℝ) (ht : ∀ k : Fin n, 0 < t k) :
    disentangleGaussian ℓ L (standardGaussianState ℓ L t ht) =
      ⟨0, thermalDiag t, isGaussianCovariance_thermalDiag ht⟩ := by
  have hLinvL : (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 * L.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel L)
  have hL_TP : L.1ᵀ * (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ = 1 := by
    rw [← transpose_mul, hLinvL, transpose_one]
  refine GaussianState.ext (by ext k; simp) ?_
  simp only [disentangleGaussian_cov, standardGaussianState_cov]
  calc
    L.1ᵀ *
        ((L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * thermalDiag t *
          (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) * L.1
      = (L.1ᵀ * (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ) * thermalDiag t *
          ((L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 * L.1) := by
        simp [Matrix.mul_assoc]
    _ = thermalDiag t := by rw [hL_TP, hLinvL, Matrix.one_mul, Matrix.mul_one]

theorem disentangleGaussian_extendedStandardForm (ℓ : Fin n → ℂ)
    (L : Matrix.symplecticGroup (Fin n) ℝ) (t : Fin n → EReal)
    (ht : ∀ k : Fin n, (0 : EReal) < t k) :
    disentangleGaussian ℓ L (extendedStandardGaussianState ℓ L t ht) =
      ⟨0, extendedThermalDiag t, isGaussianCovariance_extendedThermalDiag ht⟩ := by
  have hLinvL : (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 * L.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel L)
  have hL_TP : L.1ᵀ * (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ = 1 := by
    rw [← transpose_mul, hLinvL, transpose_one]
  refine GaussianState.ext (by ext k; simp) ?_
  simp only [disentangleGaussian_cov, extendedStandardGaussianState_cov]
  calc
    L.1ᵀ *
        ((L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * extendedThermalDiag t *
          (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) * L.1
      = (L.1ᵀ * (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ) * extendedThermalDiag t *
          ((L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 * L.1) := by
        simp [Matrix.mul_assoc]
    _ = extendedThermalDiag t := by rw [hL_TP, hLinvL, Matrix.one_mul, Matrix.mul_one]

theorem modeEmbed_injective (k : Fin n) : Function.Injective (modeEmbed k) := by
  rintro (i | i) (j | j) h
  · simp [Fin.eq_zero i, Fin.eq_zero j]
  · rw [modeEmbed_def] at h; nomatch h
  · rw [modeEmbed_def] at h; nomatch h
  · simp [Fin.eq_zero i, Fin.eq_zero j]

@[simp]
theorem trace_marginalCov (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (k : Fin n) :
    (marginalCov C' k).trace = C' (Sum.inl k) (Sum.inl k) + C' (Sum.inr k) (Sum.inr k) := by
  simp [marginalCov_def, modeEmbed_def, Matrix.trace, Fintype.sum_sum_type]

theorem IsGaussianCovariance.marginalCov {C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hC' : IsGaussianCovariance C') (k : Fin n) :
    IsGaussianCovariance (Papers.arxiv_2102_06708.marginalCov C' k) := by
  refine ⟨by rw [marginalCov_def]; exact hC'.posDef.submatrix (modeEmbed_injective k), ?_⟩
  have hU :
      uncertaintyMatrix (Papers.arxiv_2102_06708.marginalCov C' k) =
        (uncertaintyMatrix C').submatrix (modeEmbed k) (modeEmbed k) := by
    ext (i | i) (j | j) <;>
      simp [uncertaintyMatrix_def, marginalCov_def, modeEmbed_def, Matrix.symplecticJ_def,
        Fin.eq_zero i, Fin.eq_zero j]
  rw [hU]
  exact hC'.uncertainty_posSemidef.submatrix (modeEmbed k)

/-- **Observation 1 (lines 402–404)**: the $k$-th 1-mode marginal $\rho((m_\rho)_k, T_k)$ of an
$n$-mode Gaussian state $\rho'(\mathbf{m}', C')$. -/
def marginalGaussianState (ρ' : GaussianState n) (k : Fin n) : GaussianState 1 where
  mean := fun _ ↦ ρ'.mean k
  cov := marginalCov ρ'.cov k
  cov_isGaussian := ρ'.cov_isGaussian.marginalCov k

@[simp]
theorem marginalGaussianState_mean (ρ' : GaussianState n) (k : Fin n) :
    (marginalGaussianState ρ' k).mean = fun _ ↦ ρ'.mean k := by rfl

@[simp]
theorem marginalGaussianState_cov (ρ' : GaussianState n) (k : Fin n) :
    (marginalGaussianState ρ' k).cov = marginalCov ρ'.cov k := by rfl

theorem charFun_marginalGaussianState (ρ' : GaussianState n) (k : Fin n) (u : Fin 1 → ℂ) :
    charFun (marginalGaussianState ρ' k) u = charFun ρ' (Pi.single k (u 0)) := by
  let uk : Fin n → ℂ := Pi.single k (u 0)
  have hω :
      symplecticForm u (marginalGaussianState ρ' k).mean =
        symplecticForm uk ρ'.mean := by
    rw [symplecticForm_eq_sum, symplecticForm_eq_sum, Fin.sum_univ_one,
      Finset.sum_eq_single k]
    · simp [uk]
    · intro j _ hjk
      simp [uk, Pi.single_eq_of_ne hjk]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hq :
      quadVar (marginalGaussianState ρ' k).cov u =
        quadVar ρ'.cov uk := by
    simp only [quadVar_def, marginalGaussianState_cov, marginalCov_def, modeEmbed_def, dotProduct,
      mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, toRealPhase_inl, toRealPhase_inr,
      submatrix_apply, Sum.map_inl, Sum.map_inr]
    have hsum_inl (j : Fin n) :
        (∑ j' : Fin n, ρ'.cov (Sum.inl j) (Sum.inl j') * (uk j').re +
            ∑ j' : Fin n, ρ'.cov (Sum.inl j) (Sum.inr j') * (uk j').im) =
          ρ'.cov (Sum.inl j) (Sum.inl k) * (u 0).re +
            ρ'.cov (Sum.inl j) (Sum.inr k) * (u 0).im := by
      rw [Finset.sum_eq_single k (fun j' _ hj' ↦ by simp [uk, Pi.single_eq_of_ne hj'])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim),
        Finset.sum_eq_single k (fun j' _ hj' ↦ by simp [uk, Pi.single_eq_of_ne hj'])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp [uk]
    have hsum_inr (j : Fin n) :
        (∑ j' : Fin n, ρ'.cov (Sum.inr j) (Sum.inl j') * (uk j').re +
            ∑ j' : Fin n, ρ'.cov (Sum.inr j) (Sum.inr j') * (uk j').im) =
          ρ'.cov (Sum.inr j) (Sum.inl k) * (u 0).re +
            ρ'.cov (Sum.inr j) (Sum.inr k) * (u 0).im := by
      rw [Finset.sum_eq_single k (fun j' _ hj' ↦ by simp [uk, Pi.single_eq_of_ne hj'])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim),
        Finset.sum_eq_single k (fun j' _ hj' ↦ by simp [uk, Pi.single_eq_of_ne hj'])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp [uk]
    simp_rw [hsum_inl, hsum_inr]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [uk, Pi.single_eq_of_ne hj])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim),
      Finset.sum_eq_single k (fun j _ hj ↦ by simp [uk, Pi.single_eq_of_ne hj])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp [uk]
  simp only [charFun_def, charExponent_def, hω, hq, uk]

/-! ### 4. Trace-class quantum density operators on an arbitrary complex Hilbert space -/

/-- A bounded operator $\rho : H \to_L[\mathbb{C}] H$ on a complex Hilbert space $H$ is a quantum
density operator (state) if it is positive (`ρ.IsPositive`), trace-class, and has unit operator
trace $\mathrm{Tr}\,\rho = 1$. -/
def IsDensityOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : H →L[ℂ] H) : Prop :=
  ρ.IsPositive ∧
    ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ∧
    ρ.operatorTrace = 1

theorem isDensityOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : H →L[ℂ] H) :
    IsDensityOp ρ =
      (ρ.IsPositive ∧
        ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ∧
        ρ.operatorTrace = 1) := by rfl

theorem IsDensityOp.isPositive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) : ρ.IsPositive := hρ.1

theorem IsDensityOp.isSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) : IsSelfAdjoint ρ :=
  hρ.1.isSelfAdjoint

theorem IsDensityOp.mem_traceClass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) :
    ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  hρ.2.1

theorem IsDensityOp.operatorTrace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) : ρ.operatorTrace = 1 :=
  hρ.2.2

theorem isDensityOp_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ψ : H} (hψ : ‖ψ‖ = 1) :
    IsDensityOp (InnerProductSpace.rankOne ℂ ψ ψ) := by
  refine ⟨?_, ContinuousLinearMap.rankOne_mem_traceClass ψ ψ, ?_⟩
  · rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
    · rw [InnerProductSpace.rankOne_apply, inner_smul_left]
      have h := star_mul_self_nonneg ⟪ψ, x⟫_ℂ
      rwa [RCLike.star_def] at h
  · rw [ContinuousLinearMap.operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, hψ]
    simp

end Papers.arxiv_2102_06708
