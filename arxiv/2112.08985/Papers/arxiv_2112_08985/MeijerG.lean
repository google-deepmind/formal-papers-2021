module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty",
arXiv:2112.08985 (v2), https://arxiv.org/abs/2112.08985. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.FoxWright.MeijerGIdentities

import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# Meijer $G$-Functions $G_{0,2}^{2,0}$ and $G_{1,1}^{1,1}$, Fox $H_{1,1}^{1,1}$, and Mellin Kernels

Paper-parameter specializations of the canonical `PaperLib.Analysis.FoxWright` Meijer $G$- and
Fox $H$-functions (`Real.sectorialMeijerG`, `Real.sectorialFoxH`, `Complex.meijerGKernelReal`) used
  in
`ER_RIS_WCNC.tex` (`arXiv:2112.08985v2`).

## Main declarations

* `Papers.arxiv_2112_08985.meijerGMellinKernel`: real-part Mellin–Barnes Gamma kernel
  $\mathcal{K}_{p,q}^{m,n}(s \mid \mathbf{a}; \mathbf{b})$ from `Complex.meijerGKernelReal`.
* `Papers.arxiv_2112_08985.meijerG0220`,
  `Papers.arxiv_2112_08985.rpow_sqrt_mul_besselK_eq_meijerG0220`,
  `Papers.arxiv_2112_08985.integrableOn_rpow_mul_meijerG0220`,
  `Papers.arxiv_2112_08985.mellin_meijerG0220`,
  `Papers.arxiv_2112_08985.mellin_meijerG0220_eq_kernel`,
  `Papers.arxiv_2112_08985.tendsto_meijerG0220_nhdsGT_zero`,
  `Papers.arxiv_2112_08985.antitoneOn_meijerG0220_zero`,
  `Papers.arxiv_2112_08985.meijerG0220_zero_le_Gamma`: canonical
  `Real.sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] z`, its Gradshteyn–Ryzhik Eq. (9.34.3)
    Bessel-$K$
  reduction, Mellin transform, and small-argument asymptotics.
* `Papers.arxiv_2112_08985.meijerG1111`, `Papers.arxiv_2112_08985.foxH1111`,
  `Papers.arxiv_2112_08985.foxH1111_eq_meijerG1111`,
  `Papers.arxiv_2112_08985.one_add_rpow_neg_eq_meijerG1111`,
  `Papers.arxiv_2112_08985.one_add_rpow_neg_eq_foxH1111`,
  `Papers.arxiv_2112_08985.mellin_meijerG1111`,
  `Papers.arxiv_2112_08985.mellin_meijerG1111_eq_kernel`: canonical
  `Real.sectorialMeijerG 1 1 1 1 ![1 - A] ![0] z` and
    `Real.sectorialFoxH 1 1 1 1 ![1 - A] ![1] ![0] ![1] z`.

## Source correspondence

* `ER_RIS_WCNC.tex`:
  - Section I, *Mathematical Functions and Notations* (line 82):
    `Papers.arxiv_2112_08985.meijerGMellinKernel`.
  - Section II, Proof of Proposition 1, Eq. (5) (lines 134–141):
    `Papers.arxiv_2112_08985.meijerG0220`,
    `Papers.arxiv_2112_08985.rpow_sqrt_mul_besselK_eq_meijerG0220`.
  - Section III, Proof of Proposition 2, Eq. (11) (lines 186–195):
    `Papers.arxiv_2112_08985.meijerG1111`, `Papers.arxiv_2112_08985.foxH1111`,
    `Papers.arxiv_2112_08985.one_add_rpow_neg_eq_meijerG1111`,
    `Papers.arxiv_2112_08985.one_add_rpow_neg_eq_foxH1111`.
  - Section III, Proof of Remark 2, Eq. (15) (lines 235–245):
    `Papers.arxiv_2112_08985.tendsto_meijerG0220_nhdsGT_zero`,
    `Papers.arxiv_2112_08985.meijerG0220_zero_le_Gamma`.

## Formalization Notes

None (see `README.md#formalization-notes` for Remark 2).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Real

namespace Papers.arxiv_2112_08985

/-! ### 1. General Meijer-$G$ Mellin–Barnes Gamma Kernel -/

/-- Real-slice Mellin–Barnes Gamma kernel
$\mathcal{K}_{p,q}^{m,n}(s \mid \mathbf{a}; \mathbf{b}) = \mathrm{Re}(\mathcal{K}_{p,q}^{m,n}(s))$
inherited from `Complex.meijerGKernelReal`. -/
def meijerGMellinKernel (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (s : ℝ) : ℝ :=
  (Complex.meijerGKernelReal m n p q a b (s : ℂ)).re

/-- Definitional unfolding of `meijerGMellinKernel`. -/
theorem meijerGMellinKernel_def (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (s : ℝ) :
    meijerGMellinKernel m n p q a b s = (Complex.meijerGKernelReal m n p q a b (s : ℂ)).re := by
  rfl

private lemma mellin_sectorialMeijerG_real_eq_paper {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : Complex.MeijerGValid m n p q a b) {s : ℝ}
    (hs : Complex.InMeijerGStrip m n p q a b s) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * Real.sectorialMeijerG m n p q a b x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.sectorialMeijerG m n p q a b x =
        meijerGMellinKernel m n p q a b s := by
  have hm := Real.hasMellin_sectorialMeijerG hvalid (z := (s : ℂ)) (by simpa using hs)
  have hintR : IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * Real.sectorialMeijerG m n p q a b x) (Ioi 0)
    := by
    have hre : IntegrableOn (fun x : ℝ ↦
        ((x : ℂ) ^ ((s : ℂ) - 1) • (Real.sectorialMeijerG m n p q a b x : ℂ)).re) (Ioi 0) :=
      Complex.reCLM.integrable_comp hm.1
    refine IntegrableOn.congr_fun hre (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    have hp : (x : ℂ) ^ ((s : ℂ) - 1) = ((x ^ (s - 1) : ℝ) : ℂ) := by
      rw [show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hx.le]
    rw [smul_eq_mul, hp, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨hintR, ?_⟩
  have hre_int := Complex.reCLM.integral_comp_comm hm.1
  have h1 := congrArg Complex.re hm.2
  rw [mellin, ← Complex.reCLM_apply, ← hre_int] at h1
  rw [meijerGMellinKernel_def, ← h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have hp : (x : ℂ) ^ ((s : ℂ) - 1) = ((x ^ (s - 1) : ℝ) : ℂ) := by
    rw [show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hx.le]
  rw [Complex.reCLM_apply, smul_eq_mul, hp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### 2. Meijer's $G_{0,2}^{2,0}(z \mid - ; b_1, b_2)$ -/

/-- Canonical Meijer $G$-function $G_{0,2}^{2,0}(z \mid - ; b_1, b_2)$ defined via
`Real.sectorialMeijerG`. -/
def meijerG0220 (b₁ b₂ z : ℝ) : ℝ :=
  Real.sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] z

/-- Definitional unfolding of `meijerG0220`. -/
theorem meijerG0220_def (b₁ b₂ z : ℝ) :
    meijerG0220 b₁ b₂ z = Real.sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂] z := by rfl

@[simp, grind =]
theorem meijerG0220_of_pos {b₁ b₂ z : ℝ} (hz : 0 < z) :
    meijerG0220 b₁ b₂ z =
      2 * z ^ ((b₁ + b₂) / 2) * Real.besselK (b₁ - b₂) (2 * Real.sqrt z) :=
  Real.sectorialMeijerG_zero_two_two_zero_eq_besselK b₁ b₂ hz

@[simp, grind =]
theorem meijerG0220_of_nonpos {b₁ b₂ z : ℝ} (hz : z ≤ 0) :
    meijerG0220 b₁ b₂ z = 0 :=
  Real.sectorialMeijerG_of_nonpos _ _ _ _ _ _ hz

@[grind =]
theorem meijerG0220_zero (b₁ b₂ : ℝ) : meijerG0220 b₁ b₂ 0 = 0 :=
  meijerG0220_of_nonpos le_rfl

/-- Symmetry of $G_{0,2}^{2,0}(z \mid - ; b_1, b_2)$ in its lower parameters $b_1, b_2$. -/
theorem meijerG0220_comm (b₁ b₂ z : ℝ) :
    meijerG0220 b₁ b₂ z = meijerG0220 b₂ b₁ z := by
  by_cases hz : 0 < z
  · rw [meijerG0220_of_pos hz, meijerG0220_of_pos hz, add_comm b₁ b₂,
      show b₂ - b₁ = -(b₁ - b₂) by ring, Real.besselK_neg_left]
  · rw [meijerG0220_of_nonpos (not_lt.mp hz), meijerG0220_of_nonpos (not_lt.mp hz)]

/-- Strict positivity of $G_{0,2}^{2,0}(z \mid - ; b_1, b_2)$ for $z > 0$. -/
theorem meijerG0220_pos {b₁ b₂ z : ℝ} (hz : 0 < z) :
    0 < meijerG0220 b₁ b₂ z :=
  Real.sectorialMeijerG_zero_two_two_zero_pos b₁ b₂ hz

/-- Nonnegativity of $G_{0,2}^{2,0}(z \mid - ; b_1, b_2)$ for all $z \in \mathbb{R}$. -/
theorem meijerG0220_nonneg (b₁ b₂ z : ℝ) :
    0 ≤ meijerG0220 b₁ b₂ z :=
  Real.sectorialMeijerG_zero_two_two_zero_nonneg b₁ b₂ z

/-- Measurability of `meijerG0220 b₁ b₂`. -/
@[fun_prop]
theorem measurable_meijerG0220 (b₁ b₂ : ℝ) : Measurable (meijerG0220 b₁ b₂) :=
  Real.measurable_sectorialMeijerG 2 0 0 2 Fin.elim0 ![b₁, b₂]

/-- Bessel-$K$ representation of $G_{0,2}^{2,0}(x/4 \mid - ; L-1, 0)$ for $x > 0$:
$$\frac{1}{2^L \Gamma(L)} (\sqrt{x})^{L-1} K_{L-1}(\sqrt{x}) =
  \frac{1}{4 \Gamma(L)} G_{0,2}^{2,0}\left(\frac{x}{4} \,\middle|\,
  \begin{smallmatrix}-\\ L-1, 0\end{smallmatrix}\right).$$ -/
theorem rpow_sqrt_mul_besselK_eq_meijerG0220 {L x : ℝ} (hx : 0 < x) :
    (1 / ((2 : ℝ) ^ L * Real.Gamma L)) * (Real.sqrt x) ^ (L - 1) *
        Real.besselK (L - 1) (Real.sqrt x) =
      (1 / (4 * Real.Gamma L)) * meijerG0220 (L - 1) 0 (x / 4) := by
  have hx4 : 0 < x / 4 := div_pos hx (by norm_num)
  rw [meijerG0220_of_pos hx4, add_zero, sub_zero]
  have hsqrt : 2 * Real.sqrt (x / 4) = Real.sqrt x := by
    rw [Real.sqrt_div hx.le, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    ring
  have hrpow : (x / 4) ^ ((L - 1) / 2) = (Real.sqrt x) ^ (L - 1) * (2 : ℝ) ^ (1 - L) := by
    have h1 : x / 4 = (Real.sqrt x) ^ (2 : ℝ) * ((2 : ℝ) ^ (-2 : ℝ)) := by
      rw [Real.rpow_two, Real.sq_sqrt hx.le,
        show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
      ring
    rw [h1, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (Real.sqrt_nonneg x), ← Real.rpow_mul zero_le_two]
    congr 1 <;> [congr 1; congr 1] <;> ring
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (1 - L) = 4 * ((2 : ℝ) ^ L)⁻¹ := by
    have h2a := (Real.rpow_add two_pos 1 (1 - L)).symm
    rw [Real.rpow_one] at h2a
    rw [h2a, ← Real.rpow_neg zero_le_two]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h4, ← Real.rpow_add two_pos]
    congr 1; ring
  rw [hsqrt, hrpow]
  linear_combination (Real.Gamma L)⁻¹ * (Real.sqrt x) ^ (L - 1) *
    Real.besselK (L - 1) (Real.sqrt x) * (-h2pow) / 4

/-- Small-argument limit of $G_{0,2}^{2,0}(z \mid \nu, 0)$ as $z \to 0^+$ for $\nu > 0$. -/
theorem tendsto_meijerG0220_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (meijerG0220 ν 0) (𝓝[>] 0) (𝓝 (Real.Gamma ν)) :=
  Real.tendsto_sectorialMeijerG_zero_two_two_zero_nhdsGT_zero hν

/-- Antitonicity of $z \mapsto G_{0,2}^{2,0}(z \mid \nu, 0)$ on $(0, \infty)$ for all
$\nu \in \mathbb{R}$. -/
theorem antitoneOn_meijerG0220_zero (ν : ℝ) :
    AntitoneOn (meijerG0220 ν 0) (Ioi 0) :=
  Real.antitoneOn_sectorialMeijerG_zero_two_two_zero ν

/-- Global upper bound $G_{0,2}^{2,0}(z \mid \nu, 0) \le \Gamma(\nu)$ for $\nu > 0$ and all
$z \in \mathbb{R}$. -/
theorem meijerG0220_zero_le_Gamma {ν : ℝ} (hν : 0 < ν) (z : ℝ) :
    meijerG0220 ν 0 z ≤ Real.Gamma ν :=
  Real.sectorialMeijerG_zero_two_two_zero_le_Gamma hν z

/-- Integrability of the Mellin integrand `z ↦ z^(s - 1) * meijerG0220 b₁ b₂ z` on `(0, ∞)`
for `-b₁ < s` and `-b₂ < s`. -/
theorem integrableOn_rpow_mul_meijerG0220 {b₁ b₂ s : ℝ} (h₁ : -b₁ < s) (h₂ : -b₂ < s) :
    IntegrableOn (fun z : ℝ ↦ z ^ (s - 1) * meijerG0220 b₁ b₂ z) (Ioi 0) :=
  (mellin_sectorialMeijerG_real_eq_paper (Complex.meijerGValid_zero_two_two_zero b₁ b₂)
    ((Complex.inMeijerGStrip_zero_two_two_zero_iff b₁ b₂ s).mpr ⟨h₁, h₂⟩)).1

/-- The Mellin transform of $G_{0,2}^{2,0}(z \mid - ; b_1, b_2)$ coincides with the general
Mellin–Barnes Gamma kernel $\mathcal{K}_{0,2}^{2,0}(s \mid - ; b_1, b_2)$. -/
theorem mellin_meijerG0220_eq_kernel {b₁ b₂ s : ℝ} (h₁ : -b₁ < s) (h₂ : -b₂ < s) :
    ∫ z in Ioi (0 : ℝ), z ^ (s - 1) * meijerG0220 b₁ b₂ z =
      meijerGMellinKernel 2 0 0 2 Fin.elim0 ![b₁, b₂] s :=
  (mellin_sectorialMeijerG_real_eq_paper (Complex.meijerGValid_zero_two_two_zero b₁ b₂)
    ((Complex.inMeijerGStrip_zero_two_two_zero_iff b₁ b₂ s).mpr ⟨h₁, h₂⟩)).2

/-- Mellin transform of $G_{0,2}^{2,0}(z \mid - ; b_1, b_2)$: for $-b_1 < s$ and $-b_2 < s$,
$$\int_0^\infty z^{s-1} G_{0,2}^{2,0}\left(z \,\middle|\,
  \begin{smallmatrix}-\\ b_1, b_2\end{smallmatrix}\right) dz
  = \Gamma(b_1 + s) \Gamma(b_2 + s).$$ -/
theorem mellin_meijerG0220 {b₁ b₂ s : ℝ} (h₁ : -b₁ < s) (h₂ : -b₂ < s) :
    ∫ z in Ioi (0 : ℝ), z ^ (s - 1) * meijerG0220 b₁ b₂ z =
      Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) := by
  rw [mellin_meijerG0220_eq_kernel h₁ h₂, meijerGMellinKernel_def, Complex.meijerGKernelReal_apply,
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_zero, Fin.prod_univ_zero]
  change ((Complex.Gamma ((b₁ : ℂ) + s) * Complex.Gamma ((b₂ : ℂ) + s) * 1) /
    ((1 * 1) * 1)).re = _
  simp only [mul_one, div_one]
  rw [← Complex.ofReal_add, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### 3. Meijer's $G_{1,1}^{1,1}(z \mid 1-A ; 0)$ and Fox's $H_{1,1}^{1,1}$ -/

/-- Canonical Meijer $G$-function $G_{1,1}^{1,1}(z \mid 1-A ; 0)$ defined via
`Real.sectorialMeijerG`. -/
def meijerG1111 (A z : ℝ) : ℝ :=
  Real.sectorialMeijerG 1 1 1 1 ![1 - A] ![0] z

/-- Definitional unfolding of `meijerG1111`. -/
theorem meijerG1111_def (A z : ℝ) :
    meijerG1111 A z = Real.sectorialMeijerG 1 1 1 1 ![1 - A] ![0] z := by rfl

/-- Canonical Fox $H$-function $H_{1,1}^{1,1}(z \mid (1-A, 1) ; (0, 1))$ defined via
`Real.sectorialFoxH`. -/
def foxH1111 (A z : ℝ) : ℝ :=
  Real.sectorialFoxH 1 1 1 1 ![1 - A] ![1] ![0] ![1] z

/-- Definitional unfolding of `foxH1111`. -/
theorem foxH1111_def (A z : ℝ) :
    foxH1111 A z = Real.sectorialFoxH 1 1 1 1 ![1 - A] ![1] ![0] ![1] z := by rfl

/-- Reduction of Fox's $H_{1,1}^{1,1}(z \mid (1-A,1); (0,1))$ with unit scaling parameters to
Meijer's $G_{1,1}^{1,1}(z \mid 1-A; 0)$ (Prudnikov Vol. 3 Eq. (8.3.2.21)). -/
@[simp, grind =]
theorem foxH1111_eq_meijerG1111 (A z : ℝ) : foxH1111 A z = meijerG1111 A z :=
  Real.sectorialFoxH_one_one_one_one_eq_sectorialMeijerG A z

@[simp, grind =]
theorem meijerG1111_of_pos {A z : ℝ} (hA : 0 < A) (hz : 0 < z) :
    meijerG1111 A z = Real.Gamma A * (1 + z) ^ (-A) :=
  Real.sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg hA hz

@[simp, grind =]
theorem meijerG1111_of_nonpos {A z : ℝ} (hz : z ≤ 0) :
    meijerG1111 A z = 0 :=
  Real.sectorialMeijerG_of_nonpos _ _ _ _ _ _ hz

@[grind =]
theorem meijerG1111_zero (A : ℝ) : meijerG1111 A 0 = 0 :=
  meijerG1111_of_nonpos le_rfl

/-- Strict positivity of $G_{1,1}^{1,1}(z \mid 1-A ; 0)$ for $A > 0$ and $z > 0$. -/
theorem meijerG1111_pos {A z : ℝ} (hA : 0 < A) (hz : 0 < z) :
    0 < meijerG1111 A z := by
  rw [meijerG1111_of_pos hA hz]
  exact mul_pos (Real.Gamma_pos_of_pos hA) (Real.rpow_pos_of_pos (by linarith) _)

/-- Nonnegativity of $G_{1,1}^{1,1}(z \mid 1-A ; 0)$ for all $A, z \in \mathbb{R}$. -/
theorem meijerG1111_nonneg (A z : ℝ) :
    0 ≤ meijerG1111 A z := by
  by_cases hA : 0 < A
  · by_cases hz : 0 < z
    · exact (meijerG1111_pos hA hz).le
    · rw [meijerG1111_of_nonpos (not_lt.mp hz)]
  · rw [meijerG1111_def, Real.sectorialMeijerG_of_not_valid]
    intro hv
    have hS := (Complex.inMeijerGStrip_one_one_one_one_iff A _).mp
      (Complex.meijerGAbscissa_mem_inMeijerGStrip hv.2.2.2)
    exact hA (hS.1.trans hS.2)

/-- Measurability of `meijerG1111 A`. -/
@[fun_prop]
theorem measurable_meijerG1111 (A : ℝ) : Measurable (meijerG1111 A) :=
  Real.measurable_sectorialMeijerG 1 1 1 1 ![1 - A] ![0]

/-- Measurability of `foxH1111 A`. -/
@[fun_prop]
theorem measurable_foxH1111 (A : ℝ) : Measurable (foxH1111 A) :=
  Real.measurable_sectorialFoxH 1 1 1 1 ![1 - A] ![1] ![0] ![1]

/-- Representation of $(1 + \gamma)^{-A}$ in terms of Meijer's
$G_{1,1}^{1,1}(\gamma \mid 1-A ; 0)$ for $A > 0$ and $\gamma > 0$. -/
theorem one_add_rpow_neg_eq_meijerG1111 {A γ : ℝ} (hA : 0 < A) (hγ : 0 < γ) :
    (1 + γ) ^ (-A) = (1 / Real.Gamma A) * meijerG1111 A γ :=
  Real.one_add_rpow_neg_eq_sectorialMeijerG hA hγ

/-- Representation of $(1 + \gamma)^{-A}$ in terms of Fox's
$H_{1,1}^{1,1}(\gamma \mid (1-A,1) ; (0,1))$ for $A > 0$ and $\gamma > 0$. -/
theorem one_add_rpow_neg_eq_foxH1111 {A γ : ℝ} (hA : 0 < A) (hγ : 0 < γ) :
    (1 + γ) ^ (-A) = (1 / Real.Gamma A) * foxH1111 A γ :=
  Real.one_add_rpow_neg_eq_sectorialFoxH hA hγ

/-- Integrability of the Mellin integrand `z ↦ z^(s - 1) * meijerG1111 A z` on `(0, ∞)`
for `0 < s < A`. -/
theorem integrableOn_rpow_mul_meijerG1111 {A s : ℝ} (hs : 0 < s) (hsA : s < A) :
    IntegrableOn (fun z : ℝ ↦ z ^ (s - 1) * meijerG1111 A z) (Ioi 0) :=
  (mellin_sectorialMeijerG_real_eq_paper (Complex.meijerGValid_one_one_one_one (hs.trans hsA))
    ((Complex.inMeijerGStrip_one_one_one_one_iff A s).mpr ⟨hs, hsA⟩)).1

/-- The Mellin transform of $G_{1,1}^{1,1}(z \mid 1-A ; 0)$ coincides with the general
Mellin–Barnes Gamma kernel $\mathcal{K}_{1,1}^{1,1}(s \mid 1-A ; 0)$. -/
theorem mellin_meijerG1111_eq_kernel {A s : ℝ} (hs : 0 < s) (hsA : s < A) :
    ∫ z in Ioi (0 : ℝ), z ^ (s - 1) * meijerG1111 A z =
      meijerGMellinKernel 1 1 1 1 ![1 - A] ![0] s :=
  (mellin_sectorialMeijerG_real_eq_paper (Complex.meijerGValid_one_one_one_one (hs.trans hsA))
    ((Complex.inMeijerGStrip_one_one_one_one_iff A s).mpr ⟨hs, hsA⟩)).2

/-- Mellin transform of $G_{1,1}^{1,1}(z \mid 1-A ; 0)$: for $0 < s < A$,
$\int_0^\infty z^{s-1} G_{1,1}^{1,1}(z \mid 1-A ; 0) dz = \Gamma(s) \Gamma(A - s)$. -/
theorem mellin_meijerG1111 {A s : ℝ} (hs : 0 < s) (hsA : s < A) :
    ∫ z in Ioi (0 : ℝ), z ^ (s - 1) * meijerG1111 A z =
      Real.Gamma s * Real.Gamma (A - s) := by
  rw [mellin_meijerG1111_eq_kernel hs hsA, meijerGMellinKernel_def, Complex.meijerGKernelReal_apply,
    Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
  change ((Complex.Gamma ((0 : ℂ) + s) * Complex.Gamma (1 - ((1 - A : ℝ) : ℂ) - s)) /
    (1 * 1)).re = _
  simp only [zero_add, mul_one, div_one]
  rw [show (1 : ℂ) - ((1 - A : ℝ) : ℂ) - (s : ℂ) = ((A - s : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Integrability of `meijerG1111 A` on `(0, ∞)` for `1 < A`. -/
theorem integrableOn_meijerG1111 {A : ℝ} (hA : 1 < A) :
    IntegrableOn (meijerG1111 A) (Ioi 0) := by
  have hint := integrableOn_rpow_mul_meijerG1111 zero_lt_one hA
  refine hint.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [sub_self, Real.rpow_zero, one_mul]

/-- Exact integral of $G_{1,1}^{1,1}(z \mid 1-A ; 0)$ over $(0, \infty)$ for $1 < A$:
$\int_0^\infty G_{1,1}^{1,1}(z \mid 1-A ; 0) dz = \Gamma(A - 1)$. -/
theorem integral_meijerG1111 {A : ℝ} (hA : 1 < A) :
    ∫ z in Ioi (0 : ℝ), meijerG1111 A z = Real.Gamma (A - 1) := by
  have h := mellin_meijerG1111 zero_lt_one hA
  rw [Real.Gamma_one, one_mul] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [sub_self, Real.rpow_zero, one_mul]

end Papers.arxiv_2112_08985

end
