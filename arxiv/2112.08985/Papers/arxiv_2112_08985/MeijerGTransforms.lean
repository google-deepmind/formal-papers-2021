module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty",
arXiv:2112.08985 (v2), https://arxiv.org/abs/2112.08985. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.FoxWright.MeijerGConvolutions
public import Papers.arxiv_2112_08985.MeijerG

import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# Meijer $G$-Function Transforms $G_{1,3}^{2,1}$, $G_{1,3}^{3,1}$, and $G_{2,4}^{3,2}$

Paper-parameter specializations of the canonical `PaperLib.Analysis.FoxWright` Meijer
$G$-function transforms (`Real.sectorialMeijerG`, Prudnikov Vol. 3 Eqs. (1.16.4.1) and (2.25.1.1))
  used in
`ER_RIS_WCNC.tex` (`arXiv:2112.08985v2`).

## Main declarations

* `Papers.arxiv_2112_08985.meijerG1321`,
  `Papers.arxiv_2112_08985.integral_Ioc_rpow_mul_meijerG0220`,
  `Papers.arxiv_2112_08985.integral_Icc_rpow_mul_meijerG0220`,
  `Papers.arxiv_2112_08985.mellin_meijerG1321`,
  `Papers.arxiv_2112_08985.mellin_meijerG1321_eq_kernel`,
  `Papers.arxiv_2112_08985.tendsto_meijerG1321_nhdsGT_zero`,
  `Papers.arxiv_2112_08985.antitoneOn_meijerG1321_zero`,
  `Papers.arxiv_2112_08985.meijerG1321_zero_le`: canonical
  `Real.sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] z`, Prudnikov Vol. 3 Eq. (1.16.4.1) on
    `(0, B]`
  and `[B₁, B₂]` (`0 ≤ B₁ ≤ B₂`), Mellin transform, and small-argument limit.
* `Papers.arxiv_2112_08985.meijerG1331`, `Papers.arxiv_2112_08985.meijerG2432`,
  `Papers.arxiv_2112_08985.integral_one_add_rpow_mul_meijerG0220`,
  `Papers.arxiv_2112_08985.integral_one_add_rpow_mul_meijerG1321`,
  `Papers.arxiv_2112_08985.mellin_meijerG1331`,
  `Papers.arxiv_2112_08985.mellin_meijerG1331_eq_kernel`,
  `Papers.arxiv_2112_08985.mellin_meijerG2432`,
  `Papers.arxiv_2112_08985.mellin_meijerG2432_eq_kernel`,
  `Papers.arxiv_2112_08985.tendsto_meijerG2432_nhdsGT_zero`,
  `Papers.arxiv_2112_08985.antitoneOn_meijerG2432_zero`,
  `Papers.arxiv_2112_08985.meijerG2432_zero_le`: canonical
  `Real.sectorialMeijerG 3 1 1 3 ![0] ![b₁, b₂, A - 1] w` and
  `Real.sectorialMeijerG 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α] w`, Prudnikov Vol. 3 Eq.
    (2.25.1.1)
  convolutions, Mellin transforms, and small-argument asymptotics.

## Source correspondence

* `ER_RIS_WCNC.tex`:
  - Section II, Proposition 1, Eq. (3) & Prudnikov Vol. 3 Eq. (1.16.4.1) (lines 116–124,
    151–156): `Papers.arxiv_2112_08985.meijerG1321`,
    `Papers.arxiv_2112_08985.integral_Ioc_rpow_mul_meijerG0220`,
    `Papers.arxiv_2112_08985.integral_Icc_rpow_mul_meijerG0220`.
  - Section III, Proposition 2, Eq. (10) & Eq. (12) (, lines 169–211) and Remark 1, Eq. (13)
    (lines 215–228): `meijerG2432`,
    `Papers.arxiv_2112_08985.meijerG1331`,
    `Papers.arxiv_2112_08985.integral_one_add_rpow_mul_meijerG1321`,
    `Papers.arxiv_2112_08985.integral_one_add_rpow_mul_meijerG0220`.
  - Section III, Remark 2, Eq. (15) (lines 235–245):
    `Papers.arxiv_2112_08985.tendsto_meijerG1321_nhdsGT_zero`,
    `Papers.arxiv_2112_08985.tendsto_meijerG2432_nhdsGT_zero`,
    `Papers.arxiv_2112_08985.meijerG2432_zero_le`.

## Formalization Notes

None (see `README.md#formalization-notes` for Remark 2).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Real

namespace Papers.arxiv_2112_08985

private lemma mellin_sectorialMeijerG_real_eq_transforms {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q →
    ℝ}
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

/-! ### 1. Meijer's $G_{1,3}^{2,1}(z \mid 1-\alpha ; b_1, b_2, -\alpha)$ -/

/-- Canonical Meijer $G$-function $G_{1,3}^{2,1}(z \mid 1-\alpha ; b_1, b_2, -\alpha)$ defined via
`Real.sectorialMeijerG`. -/
def meijerG1321 (α b₁ b₂ z : ℝ) : ℝ :=
  Real.sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] z

/-- Definitional unfolding of `meijerG1321`. -/
theorem meijerG1321_def (α b₁ b₂ z : ℝ) :
    meijerG1321 α b₁ b₂ z = Real.sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α] z := by rfl

/-- Exact Eq. (3) parameter specialization `meijerG1321 (1 + 2 / δ) (L - 1) 0 z`. -/
theorem meijerG1321_snrParams (L δ z : ℝ) :
    meijerG1321 (1 + 2 / δ) (L - 1) 0 z =
      Real.sectorialMeijerG 2 1 1 3 ![-(2 / δ)] ![L - 1, 0, -1 - 2 / δ] z := by
  rw [meijerG1321_def]
  have h1 : ![(1 : ℝ) - (1 + 2 / δ)] = ![-(2 / δ)] := by
    ext i; fin_cases i; simp
  have h2 : ![L - 1, 0, -(1 + 2 / δ)] = ![L - 1, 0, -1 - 2 / δ] := by
    ext i; fin_cases i <;> simp; ring
  rw [h1, h2]

@[simp, grind =]
theorem meijerG1321_of_pos {α b₁ b₂ z : ℝ} (h₁ : -b₁ < α) (h₂ : -b₂ < α) (hz : 0 < z) :
    meijerG1321 α b₁ b₂ z =
      ∫ u in Ioc (0 : ℝ) 1, u ^ (α - 1) * meijerG0220 b₁ b₂ (z * u) := by
  rw [meijerG1321_def, Real.sectorialMeijerG_one_three_two_one_eq_integral h₁ h₂ hz]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  rw [meijerG0220_def]

@[simp, grind =]
theorem meijerG1321_of_nonpos {α b₁ b₂ z : ℝ} (hz : z ≤ 0) :
    meijerG1321 α b₁ b₂ z = 0 :=
  Real.sectorialMeijerG_of_nonpos _ _ _ _ _ _ hz

@[grind =]
theorem meijerG1321_zero (α b₁ b₂ : ℝ) : meijerG1321 α b₁ b₂ 0 = 0 :=
  meijerG1321_of_nonpos le_rfl

/-- Measurability of `meijerG1321 α b₁ b₂`. -/
@[fun_prop]
theorem measurable_meijerG1321 (α b₁ b₂ : ℝ) : Measurable (meijerG1321 α b₁ b₂) :=
  Real.measurable_sectorialMeijerG 2 1 1 3 ![1 - α] ![b₁, b₂, -α]

/-- Strict positivity of $G_{1,3}^{2,1}(z \mid 1-\alpha ; b_1, b_2, -\alpha)$ for $-b_1 < \alpha$,
$-b_2 < \alpha$, and $z > 0$. -/
theorem meijerG1321_pos {α b₁ b₂ z : ℝ} (h₁ : -b₁ < α) (h₂ : -b₂ < α) (hz : 0 < z) :
    0 < meijerG1321 α b₁ b₂ z :=
  Real.sectorialMeijerG_one_three_two_one_pos h₁ h₂ hz

/-- Nonnegativity of $G_{1,3}^{2,1}(z \mid 1-\alpha ; b_1, b_2, -\alpha)$ for all
$z \in \mathbb{R}$. -/
theorem meijerG1321_nonneg (α b₁ b₂ z : ℝ) : 0 ≤ meijerG1321 α b₁ b₂ z :=
  Real.sectorialMeijerG_one_three_two_one_nonneg α b₁ b₂ z

/-- Prudnikov Vol. 3 Eq. (1.16.4.1) on $(0, B]$ for $-b_1 < \alpha$, $-b_2 < \alpha$,
$0 < c$, and $0 < B$. -/
theorem integral_Ioc_rpow_mul_meijerG0220 {α b₁ b₂ c B : ℝ} (h₁ : -b₁ < α) (h₂ : -b₂ < α)
    (hc : 0 < c) (hB : 0 < B) :
    ∫ y in Ioc 0 B, y ^ (α - 1) * meijerG0220 b₁ b₂ (c * y) =
      B ^ α * meijerG1321 α b₁ b₂ (c * B) := by
  simpa only [meijerG0220_def, meijerG1321_def] using
    Real.integral_Ioc_rpow_mul_sectorialMeijerG_zero_two_two_zero h₁ h₂ hc hB

/-- Prudnikov Vol. 3 Eq. (1.16.4.1) on $[B_1, B_2]$ for $-b_1 < \alpha$, $-b_2 < \alpha$,
$0 < \alpha$, $0 < c$, and $0 \le B_1 \le B_2$. -/
theorem integral_Icc_rpow_mul_meijerG0220 {α b₁ b₂ c B₁ B₂ : ℝ} (h₁ : -b₁ < α) (h₂ : -b₂ < α)
    (hα : 0 < α) (hc : 0 < c) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    ∫ y in Icc B₁ B₂, y ^ (α - 1) * meijerG0220 b₁ b₂ (c * y) =
      B₂ ^ α * meijerG1321 α b₁ b₂ (c * B₂) - B₁ ^ α * meijerG1321 α b₁ b₂ (c * B₁) := by
  simpa only [meijerG0220_def, meijerG1321_def] using
    Real.integral_Icc_rpow_mul_sectorialMeijerG_zero_two_two_zero h₁ h₂ hα hc hB₁ hB

/-- Integrability of the Mellin integrand `z ↦ z^(s - 1) * meijerG1321 α b₁ b₂ z` on `(0, ∞)`
for `-b₁ < s`, `-b₂ < s`, and `s < α`. -/
theorem integrableOn_rpow_mul_meijerG1321 {α b₁ b₂ s : ℝ} (h₁ : -b₁ < s) (h₂ : -b₂ < s)
    (hsα : s < α) :
    IntegrableOn (fun z : ℝ ↦ z ^ (s - 1) * meijerG1321 α b₁ b₂ z) (Ioi 0) :=
  (mellin_sectorialMeijerG_real_eq_transforms
    (Complex.meijerGValid_one_three_two_one (h₁.trans hsα) (h₂.trans hsα))
    ((Complex.inMeijerGStrip_one_three_two_one_iff α b₁ b₂ s).mpr ⟨h₁, h₂, hsα⟩)).1

/-- The Mellin transform of $G_{1,3}^{2,1}(z \mid 1-\alpha ; b_1, b_2, -\alpha)$ coincides with
the general Mellin–Barnes Gamma kernel
$\mathcal{K}_{1,3}^{2,1}(s \mid 1-\alpha ; b_1, b_2, -\alpha)$. -/
theorem mellin_meijerG1321_eq_kernel {α b₁ b₂ s : ℝ} (h₁ : -b₁ < s) (h₂ : -b₂ < s)
    (hsα : s < α) :
    ∫ z in Ioi (0 : ℝ), z ^ (s - 1) * meijerG1321 α b₁ b₂ z =
      meijerGMellinKernel 2 1 1 3 ![1 - α] ![b₁, b₂, -α] s :=
  (mellin_sectorialMeijerG_real_eq_transforms
    (Complex.meijerGValid_one_three_two_one (h₁.trans hsα) (h₂.trans hsα))
    ((Complex.inMeijerGStrip_one_three_two_one_iff α b₁ b₂ s).mpr ⟨h₁, h₂, hsα⟩)).2

/-- Mellin transform of $G_{1,3}^{2,1}(z \mid 1-\alpha ; b_1, b_2, -\alpha)$: for $-b_1 < s$,
$-b_2 < s$, and $s < \alpha$,
$\int_0^\infty z^{s-1} G_{1,3}^{2,1}(z \mid 1-\alpha ; b_1, b_2, -\alpha) dz
= \Gamma(b_1 + s) \Gamma(b_2 + s) / (\alpha - s)$. -/
theorem mellin_meijerG1321 {α b₁ b₂ s : ℝ} (h₁ : -b₁ < s) (h₂ : -b₂ < s) (hsα : s < α) :
    ∫ z in Ioi (0 : ℝ), z ^ (s - 1) * meijerG1321 α b₁ b₂ z =
      Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) / (α - s) := by
  have hαs : 0 < α - s := sub_pos.mpr hsα
  have hG : (Real.Gamma (α - s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hαs).ne'
  have hαc : ((α - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαs.ne'
  rw [mellin_meijerG1321_eq_kernel h₁ h₂ hsα, meijerGMellinKernel_def,
    Complex.meijerGKernelReal_apply,
    Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_one, Fin.prod_univ_one]
  change (((Complex.Gamma ((b₁ : ℂ) + s) * Complex.Gamma ((b₂ : ℂ) + s) * 1) *
      Complex.Gamma (1 - ((1 - α : ℝ) : ℂ) - s)) /
    ((1 * 1 * Complex.Gamma (1 - ((-α : ℝ) : ℂ) - s)) * 1)).re = _
  have hG1 : (1 : ℂ) - ((1 - α : ℝ) : ℂ) - (s : ℂ) = ((α - s : ℝ) : ℂ) := by push_cast; ring
  have hGa : Complex.Gamma (1 - ((-α : ℝ) : ℂ) - (s : ℂ)) =
      (((α - s) * Real.Gamma (α - s) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - ((-α : ℝ) : ℂ) - (s : ℂ) = ((α - s + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Real.Gamma_add_one hαs.ne', Complex.ofReal_mul]
  rw [mul_one, mul_one, one_mul, one_mul, hG1, hGa, ← Complex.ofReal_add, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  field_simp [hαs.ne', (Real.Gamma_pos_of_pos hαs).ne']

/-- Antitonicity of $z \mapsto G_{1,3}^{2,1}(z \mid 1-\alpha ; \nu, 0, -\alpha)$ on $(0, \infty)$
for `-ν < α` and `0 < α`. -/
theorem antitoneOn_meijerG1321_zero {α ν : ℝ} (h₁ : -ν < α) (h₂ : 0 < α) :
    AntitoneOn (meijerG1321 α ν 0) (Ioi 0) :=
  Real.antitoneOn_sectorialMeijerG_one_three_two_one h₁ h₂

/-- Small-argument limit of $G_{1,3}^{2,1}(z \mid 1-\alpha ; \nu, 0, -\alpha)$ as $z \to 0^+$ for
$\nu > 0$ and $\alpha > 0$. -/
theorem tendsto_meijerG1321_nhdsGT_zero {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    Tendsto (meijerG1321 α ν 0) (𝓝[>] 0) (𝓝 (Real.Gamma ν / α)) :=
  Real.tendsto_sectorialMeijerG_one_three_two_one_nhdsGT_zero hα hν

/-- Global upper bound $G_{1,3}^{2,1}(z \mid 1-\alpha ; \nu, 0, -\alpha) \le \Gamma(\nu)/\alpha$
for $\alpha > 0$, $\nu > 0$, and all $z \in \mathbb{R}$. -/
theorem meijerG1321_zero_le {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (z : ℝ) :
    meijerG1321 α ν 0 z ≤ Real.Gamma ν / α :=
  Real.sectorialMeijerG_one_three_two_one_le hα hν z

/-! ### 2. Meijer's $G_{1,3}^{3,1}(w \mid 0 ; b_1, b_2, A-1)$ and $G_{2,4}^{3,2}$ -/

/-- Canonical Meijer $G$-function $G_{1,3}^{3,1}(w \mid 0 ; b_1, b_2, A-1)$ defined via
`Real.sectorialMeijerG`. -/
def meijerG1331 (A b₁ b₂ w : ℝ) : ℝ :=
  Real.sectorialMeijerG 3 1 1 3 ![0] ![b₁, b₂, A - 1] w

/-- Definitional unfolding of `meijerG1331`. -/
theorem meijerG1331_def (A b₁ b₂ w : ℝ) :
    meijerG1331 A b₁ b₂ w = Real.sectorialMeijerG 3 1 1 3 ![0] ![b₁, b₂, A - 1] w := by rfl

/-- Canonical Meijer $G$-function $G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; b_1, b_2, A-1, -\alpha)$
defined via `Real.sectorialMeijerG`. -/
def meijerG2432 (α A b₁ b₂ w : ℝ) : ℝ :=
  Real.sectorialMeijerG 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α] w

/-- Definitional unfolding of `meijerG2432`. -/
theorem meijerG2432_def (α A b₁ b₂ w : ℝ) :
    meijerG2432 α A b₁ b₂ w = Real.sectorialMeijerG 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α] w := by
      rfl

/-- Exact Eq. (10) parameter specialization `meijerG2432 (1 + 2 / δ) A (L - 1) 0 w`. -/
theorem meijerG2432_erParams (A L δ w : ℝ) :
    meijerG2432 (1 + 2 / δ) A (L - 1) 0 w =
      Real.sectorialMeijerG 3 2 2 4 ![-(2 / δ), 0] ![L - 1, 0, A - 1, -1 - 2 / δ] w := by
  rw [meijerG2432_def]
  have h1 : ![1 - (1 + 2 / δ), (0 : ℝ)] = ![-(2 / δ), 0] := by
    ext i; fin_cases i <;> simp
  have h2 : ![L - 1, 0, A - 1, -(1 + 2 / δ)] = ![L - 1, 0, A - 1, -1 - 2 / δ] := by
    ext i; fin_cases i <;> simp; ring
  rw [h1, h2]

@[simp, grind =]
theorem meijerG1331_of_pos {A b₁ b₂ w : ℝ} (hA : 0 < A) (h₁ : -b₁ < 1) (h₂ : -b₂ < 1)
    (hw : 0 < w) :
    meijerG1331 A b₁ b₂ w =
      ∫ γ in Ioi (0 : ℝ), meijerG1111 A γ * meijerG0220 b₁ b₂ (w * γ) := by
  rw [meijerG1331_def, Real.sectorialMeijerG_one_three_three_one_eq_integral hA h₁ h₂ hw]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
  rw [meijerG1111_def, meijerG0220_def]

@[simp, grind =]
theorem meijerG1331_of_nonpos {A b₁ b₂ w : ℝ} (hw : w ≤ 0) :
    meijerG1331 A b₁ b₂ w = 0 :=
  Real.sectorialMeijerG_of_nonpos _ _ _ _ _ _ hw

@[simp, grind =]
theorem meijerG2432_of_pos {α A b₁ b₂ w : ℝ} (hA : 0 < A) (h₁ : -b₁ < min α 1)
    (h₂ : -b₂ < min α 1) (hAα : 1 - A < α) (hw : 0 < w) :
    meijerG2432 α A b₁ b₂ w =
      ∫ γ in Ioi (0 : ℝ), meijerG1111 A γ * meijerG1321 α b₁ b₂ (w * γ) := by
  rw [meijerG2432_def, Real.sectorialMeijerG_two_four_three_two_eq_integral hA h₁ h₂ hAα hw]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
  rw [meijerG1111_def, meijerG1321_def]

@[simp, grind =]
theorem meijerG2432_of_nonpos {α A b₁ b₂ w : ℝ} (hw : w ≤ 0) :
    meijerG2432 α A b₁ b₂ w = 0 :=
  Real.sectorialMeijerG_of_nonpos _ _ _ _ _ _ hw

/-- Measurability of `meijerG1331 A b₁ b₂`. -/
@[fun_prop]
theorem measurable_meijerG1331 (A b₁ b₂ : ℝ) : Measurable (meijerG1331 A b₁ b₂) :=
  Real.measurable_sectorialMeijerG 3 1 1 3 ![0] ![b₁, b₂, A - 1]

/-- Measurability of `meijerG2432 α A b₁ b₂`. -/
@[fun_prop]
theorem measurable_meijerG2432 (α A b₁ b₂ : ℝ) : Measurable (meijerG2432 α A b₁ b₂) :=
  Real.measurable_sectorialMeijerG 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α]

/-- Strict positivity of $G_{1,3}^{3,1}(w \mid 0 ; b_1, b_2, A-1)$. -/
theorem meijerG1331_pos {A b₁ b₂ w : ℝ} (hA : 0 < A) (h₁ : -b₁ < 1) (h₂ : -b₂ < 1)
    (hw : 0 < w) :
    0 < meijerG1331 A b₁ b₂ w :=
  Real.sectorialMeijerG_one_three_three_one_pos hA h₁ h₂ hw

/-- Nonnegativity of $G_{1,3}^{3,1}(w \mid 0 ; b_1, b_2, A-1)$ for all $w \in \mathbb{R}$. -/
theorem meijerG1331_nonneg (A b₁ b₂ w : ℝ) : 0 ≤ meijerG1331 A b₁ b₂ w :=
  Real.sectorialMeijerG_one_three_three_one_nonneg A b₁ b₂ w

/-- Strict positivity of $G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; b_1, b_2, A-1, -\alpha)$. -/
theorem meijerG2432_pos {α A b₁ b₂ w : ℝ} (hA : 0 < A) (h₁ : -b₁ < min α 1) (h₂ : -b₂ < min α 1)
    (hAα : 1 - A < α) (hw : 0 < w) :
    0 < meijerG2432 α A b₁ b₂ w :=
  Real.sectorialMeijerG_two_four_three_two_pos hA h₁ h₂ hAα hw

/-- Nonnegativity of $G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; b_1, b_2, A-1, -\alpha)$ for all
$w \in \mathbb{R}$. -/
theorem meijerG2432_nonneg (α A b₁ b₂ w : ℝ) : 0 ≤ meijerG2432 α A b₁ b₂ w :=
  Real.sectorialMeijerG_two_four_three_two_nonneg α A b₁ b₂ w

/-- Prudnikov Vol. 3 Eq. (2.25.1.1) Mellin convolution for $G_{0,2}^{2,0}$. -/
theorem integral_one_add_rpow_mul_meijerG0220 {A b₁ b₂ w : ℝ} (hA : 0 < A) (h₁ : -b₁ < 1)
    (h₂ : -b₂ < 1) (hw : 0 < w) :
    ∫ γ in Ioi (0 : ℝ), (1 + γ) ^ (-A) * meijerG0220 b₁ b₂ (w * γ) =
      (1 / Real.Gamma A) * meijerG1331 A b₁ b₂ w := by
  simpa only [meijerG0220_def, meijerG1331_def] using
    Real.integral_one_add_rpow_mul_sectorialMeijerG_zero_two_two_zero hA h₁ h₂ hw

/-- Prudnikov Vol. 3 Eq. (2.25.1.1) Mellin convolution for $G_{1,3}^{2,1}$. -/
theorem integral_one_add_rpow_mul_meijerG1321 {α A b₁ b₂ w : ℝ} (hA : 0 < A)
    (h₁ : -b₁ < min α 1) (h₂ : -b₂ < min α 1) (hAα : 1 - A < α) (hw : 0 < w) :
    ∫ γ in Ioi (0 : ℝ), (1 + γ) ^ (-A) * meijerG1321 α b₁ b₂ (w * γ) =
      (1 / Real.Gamma A) * meijerG2432 α A b₁ b₂ w := by
  simpa only [meijerG1321_def, meijerG2432_def] using
    Real.integral_one_add_rpow_mul_sectorialMeijerG_one_three_two_one hA h₁ h₂ hAα hw

/-- The Mellin transform of $G_{1,3}^{3,1}(w \mid 0 ; b_1, b_2, A-1)$ coincides with the general
Mellin–Barnes Gamma kernel $\mathcal{K}_{1,3}^{3,1}(s \mid 0 ; b_1, b_2, A-1)$. -/
theorem mellin_meijerG1331_eq_kernel {A b₁ b₂ s : ℝ} (h₁ : -b₁ < s) (h₂ : -b₂ < s)
    (hA : -(A - 1) < s) (hs1 : s < 1) :
    ∫ w in Ioi (0 : ℝ), w ^ (s - 1) * meijerG1331 A b₁ b₂ w =
      meijerGMellinKernel 3 1 1 3 ![0] ![b₁, b₂, A - 1] s :=
  (mellin_sectorialMeijerG_real_eq_transforms
    (Complex.meijerGValid_one_three_three_one (by linarith) (h₁.trans hs1) (h₂.trans hs1))
    ((Complex.inMeijerGStrip_one_three_three_one_iff A b₁ b₂ s).mpr
      ⟨h₁, h₂, hA, hs1⟩)).2

/-- Mellin transform of $G_{1,3}^{3,1}(w \mid 0 ; b_1, b_2, A-1)$ for $-b_1 < s$, $-b_2 < s$,
$-(A - 1) < s$, and $s < 1$. -/
theorem mellin_meijerG1331 {A b₁ b₂ s : ℝ} (h₁ : -b₁ < s) (h₂ : -b₂ < s) (hA : -(A - 1) < s)
    (hs1 : s < 1) :
    ∫ w in Ioi (0 : ℝ), w ^ (s - 1) * meijerG1331 A b₁ b₂ w =
      Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) * Real.Gamma (A - 1 + s) * Real.Gamma (1 - s) := by
  rw [mellin_meijerG1331_eq_kernel h₁ h₂ hA hs1, meijerGMellinKernel_def,
    Complex.meijerGKernelReal_apply, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_one,
    Fin.prod_univ_one]
  change (((Complex.Gamma ((b₁ : ℂ) + s) * Complex.Gamma ((b₂ : ℂ) + s) *
      Complex.Gamma (((A - 1 : ℝ) : ℂ) + s)) * Complex.Gamma (1 - (0 : ℂ) - s)) /
    ((1 * 1 * 1) * 1)).re = _
  simp only [mul_one, div_one, sub_zero]
  rw [← Complex.ofReal_add, ← Complex.ofReal_add,
    show ((A - 1 : ℝ) : ℂ) + (s : ℂ) = ((A - 1 + s : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The Mellin transform of $G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; b_1, b_2, A-1, -\alpha)$ coincides
with $\mathcal{K}_{2,4}^{3,2}(s \mid 1-\alpha, 0 ; b_1, b_2, A-1, -\alpha)$. -/
theorem mellin_meijerG2432_eq_kernel {α A b₁ b₂ s : ℝ} (h₁ : -b₁ < s) (h₂ : -b₂ < s)
    (hA : -(A - 1) < s) (hs1 : s < 1) (hsα : s < α) :
    ∫ w in Ioi (0 : ℝ), w ^ (s - 1) * meijerG2432 α A b₁ b₂ w =
      meijerGMellinKernel 3 2 2 4 ![1 - α, 0] ![b₁, b₂, A - 1, -α] s :=
  (mellin_sectorialMeijerG_real_eq_transforms
    (Complex.meijerGValid_two_four_three_two (by linarith)
      (lt_min (h₁.trans hsα) (h₁.trans hs1))
      (lt_min (h₂.trans hsα) (h₂.trans hs1)) (by linarith))
    ((Complex.inMeijerGStrip_two_four_three_two_iff α A b₁ b₂ s).mpr
      ⟨h₁, h₂, hA, hsα, hs1⟩)).2

/-- Mellin transform of $G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; b_1, b_2, A-1, -\alpha)$ for
$-b_1 < s$, $-b_2 < s$, $-(A - 1) < s$, $s < 1$, and $s < \alpha$. -/
theorem mellin_meijerG2432 {α A b₁ b₂ s : ℝ} (h₁ : -b₁ < s) (h₂ : -b₂ < s) (hA : -(A - 1) < s)
    (hs1 : s < 1) (hsα : s < α) :
    ∫ w in Ioi (0 : ℝ), w ^ (s - 1) * meijerG2432 α A b₁ b₂ w =
      Real.Gamma (b₁ + s) * Real.Gamma (b₂ + s) * Real.Gamma (A - 1 + s) *
        Real.Gamma (1 - s) / (α - s) := by
  have hαs : 0 < α - s := sub_pos.mpr hsα
  rw [mellin_meijerG2432_eq_kernel h₁ h₂ hA hs1 hsα, meijerGMellinKernel_def,
    Complex.meijerGKernelReal_apply, Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_two,
    Fin.prod_univ_two]
  change (((Complex.Gamma ((b₁ : ℂ) + s) * Complex.Gamma ((b₂ : ℂ) + s) *
      Complex.Gamma (((A - 1 : ℝ) : ℂ) + s) * 1) *
      (Complex.Gamma (1 - ((1 - α : ℝ) : ℂ) - s) * Complex.Gamma (1 - (0 : ℂ) - s))) /
    ((1 * 1 * 1 * Complex.Gamma (1 - ((-α : ℝ) : ℂ) - s)) * (1 * 1))).re = _
  have hGa : Complex.Gamma (1 - ((-α : ℝ) : ℂ) - (s : ℂ)) =
      (((α - s) * Real.Gamma (α - s) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - ((-α : ℝ) : ℂ) - (s : ℂ) = ((α - s + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Real.Gamma_add_one hαs.ne', Complex.ofReal_mul]
  have hG1 : (1 : ℂ) - ((1 - α : ℝ) : ℂ) - (s : ℂ) = ((α - s : ℝ) : ℂ) := by push_cast; ring
  have hG0 : (1 : ℂ) - (0 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
  simp only [mul_one, one_mul]
  rw [hGa, hG1, hG0, ← Complex.ofReal_add, ← Complex.ofReal_add,
    show ((A - 1 : ℝ) : ℂ) + (s : ℂ) = ((A - 1 + s : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  field_simp [hαs.ne', (Real.Gamma_pos_of_pos hαs).ne']

/-- Antitonicity of $w \mapsto G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; \nu, 0, A-1, -\alpha)$ on
$(0, \infty)$ for $A > 0$, $-\nu < 1$, and $1 < \alpha$. -/
theorem antitoneOn_meijerG2432_zero {α A ν : ℝ} (hA : 0 < A) (hν : -ν < 1) (hα : 1 < α) :
    AntitoneOn (meijerG2432 α A ν 0) (Ioi 0) :=
  Real.antitoneOn_sectorialMeijerG_two_four_three_two hA hν hα

/-- Small-argument limit of $G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; \nu, 0, A-1, -\alpha)$ as
$w \to 0^+$ for $\alpha > 0$, $A > 1$, and $\nu > 0$. -/
theorem tendsto_meijerG2432_nhdsGT_zero {α A ν : ℝ} (hα : 0 < α) (hA : 1 < A) (hν : 0 < ν) :
    Tendsto (meijerG2432 α A ν 0) (𝓝[>] 0) (𝓝 (Real.Gamma ν * Real.Gamma (A - 1) / α)) :=
  Real.tendsto_sectorialMeijerG_two_four_three_two_nhdsGT_zero hα hA hν

/-- Global upper bound
$G_{2,4}^{3,2}(w \mid 1-\alpha, 0 ; \nu, 0, A-1, -\alpha) \le \Gamma(\nu)\Gamma(A-1)/\alpha$
for $\alpha > 0$, $A > 1$, $\nu > 0$, and all $w \in \mathbb{R}$. -/
theorem meijerG2432_zero_le {α A ν : ℝ} (hα : 0 < α) (hA : 1 < A) (hν : 0 < ν) (w : ℝ) :
    meijerG2432 α A ν 0 w ≤ Real.Gamma ν * Real.Gamma (A - 1) / α :=
  Real.sectorialMeijerG_two_four_three_two_le hα hA hν w

end Papers.arxiv_2112_08985

end
