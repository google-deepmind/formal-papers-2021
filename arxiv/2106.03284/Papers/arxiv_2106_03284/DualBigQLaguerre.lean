module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable discrete time
   birth and death processes", arXiv:2106.03284, https://arxiv.org/abs/2106.03284, DOI:
   https://doi.org/10.1063/5.0079228. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.BasicHypergeometricDifference
public import Papers.arxiv_2106_03284.TwoComponentBD

import PaperLib.Analysis.QCalculus.JacksonQBeta
import PaperLib.Analysis.QCalculus.QGauss

/-!
# The Dual Big $q$-Laguerre Two-Component Birth-and-Death Process

Formalization under standard Lean axioms of Section 5.4 (`dual big q-Laguerre`) of Ryu Sasaki,
*Exactly solvable discrete time birth and death processes*, `arXiv:2106.03284v1`
(`main.tex`, lines 1380–1444), on `ℕ` (`ℤ_{≥ 0}`):

1. **Rates, ground states, and intertwining (`0 < q < 1`, `0 < a < q⁻¹`, `b < 0`)**:
   birth/death rates `(B, D)` and `(B^{(-)}, D^{(-)})`, polynomials `dualBigQLaguerreP` and
   `dualBigQLaguerrePMinus`, normalizations `dualBigQLaguerreDNorm` and
   `dualBigQLaguerreDMinusNorm`, signed involution `a ↔ b` (`α = 1`, `β = q * (a - b)`), uniform
   rate bounds `B(x) + D(x) ≤ q * (a - b)`, and the compiled ground-state formula at
   `main.tex:1408–1410` via the confluent $q$-Gauss summation `QCalculus.tsum_confluent_qGauss`.
2. **Orthogonality, completeness, and Theorems 5.1–5.4**: `\ell^2(\mathbb N)` membership, mutual
   and cross-orthogonality, three-term recurrence norm ratios, completeness
   `\sum_n d_n^2 + \sum_n (d_n^{(-)})^2 = 1` via Jackson's three-parameter `q`-beta two-series
   identity (`QCalculus.tsum_jackson_qBeta_two_series` at `b = 0`), continuous-time and
   discrete-time initial value problems (`\label{theo51}`–`\label{theo53}`), spectral
   representations, and a concrete rational witness at `q = 1 / 2`, `a = 1`,
   `b = -1`, `t_S = 1 / 2`.

## Main declarations

* `Papers.arxiv_2106_03284.dualBigQLaguerreEta`,
  `Papers.arxiv_2106_03284.dualBigQLaguerreB`,
  `Papers.arxiv_2106_03284.dualBigQLaguerreD`,
  `Papers.arxiv_2106_03284.dualBigQLaguerreBMinus`,
  `Papers.arxiv_2106_03284.dualBigQLaguerreDMinus`,
  `Papers.arxiv_2106_03284.dualBigQLaguerreE`,
  `Papers.arxiv_2106_03284.dualBigQLaguerreEPrime`,
  `Papers.arxiv_2106_03284.dualBigQLaguerreEMinus`,
  `Papers.arxiv_2106_03284.dualBigQLaguerreEPlusPrime`,
  `Papers.arxiv_2106_03284.dualBigQLaguerreP`,
  `Papers.arxiv_2106_03284.dualBigQLaguerrePMinus`,
  `Papers.arxiv_2106_03284.dualBigQLaguerreDNorm`,
  `Papers.arxiv_2106_03284.dualBigQLaguerreDMinusNorm`.
* `Papers.arxiv_2106_03284.dualBigQLaguerre_intertwine`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_isNatContBDRates`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_natPhi0_sq`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_tsum_natPhi0_sq`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_orthogonality`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_dNorm_completeness`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_contBD_ivp`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_contBD_ivp_of_support_finite`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_discreteBD_ivp`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_discreteBD_ivp_of_support_finite`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_spectral_representations`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_minus_discreteBD_ivp`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_minus_contBD_ivp`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_witness`,
  `Papers.arxiv_2106_03284.dualBigQLaguerre_involution_counterexample`.

## Source correspondence

`main.tex`, Section 5.4 (`\label{dbql}`, lines 1380–1444):
`\eqref{dbqlB+}`–`\eqref{pmpol2}` (`lines 1388–1426`), involution `a ↔ b` (`lines 1428–1429`),
and Theorem 5.1–5.4 counterparts (`lines 1432–1443`).

## Formalization Notes

1. Under the involution `a ↔ b` (`main.tex:1428–1429`), `\phi_0^2`, `\check P_n`, and `d_n^2`
   interchange with their `(-)` counterparts while `(B, D, \mathcal E, \mathcal E')` negate to
   `(-B^{(-)}, -D^{(-)}, -\mathcal E^{(-)}, -\mathcal E^{(+)\prime})`.
2. As in Theorems 5.1–5.4, expanding a general `p₀` requires
   `Memℓp (fun y ↦ p₀ y / \hat\phi_0(y)) 2`.
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset TauCeti
open scoped BigOperators ENNReal InnerProductSpace Topology lp

/-! ### 1. Definitions and involution symmetries -/

section Definitions

/-- Dual big $q$-Laguerre sinusoidal coordinate `\eta(x) = q^{-x} - 1` (`\eqref{dbqlQx+}`). -/
noncomputable def dualBigQLaguerreEta (q : ℝ) (x : ℕ) : ℝ := (q ^ x)⁻¹ - 1
lemma dualBigQLaguerreEta_def (q : ℝ) : dualBigQLaguerreEta q = fun x ↦ (q ^ x)⁻¹ - 1 := by rfl
@[simp, grind =] lemma dualBigQLaguerreEta_apply (q : ℝ) (x : ℕ) :
    dualBigQLaguerreEta q x = (q ^ x)⁻¹ - 1 := by rfl

/-- Primary dual big $q$-Laguerre birth rate `B(x) = -b q^{x+1} (1 - a q^{x+1})`
(`\eqref{dbqlB+}`). -/
def dualBigQLaguerreB (q a b : ℝ) (x : ℕ) : ℝ := -b * q ^ (x + 1) * (1 - a * q ^ (x + 1))
lemma dualBigQLaguerreB_def (q a b : ℝ) :
    dualBigQLaguerreB q a b = fun x ↦ -b * q ^ (x + 1) * (1 - a * q ^ (x + 1)) := by rfl
@[simp, grind =] lemma dualBigQLaguerreB_apply (q a b : ℝ) (x : ℕ) :
    dualBigQLaguerreB q a b x = -b * q ^ (x + 1) * (1 - a * q ^ (x + 1)) := by rfl

/-- Primary dual big $q$-Laguerre death rate `D(x) = a q (1 - q^x)(1 - b q^x)`
(`\eqref{dbqlB+}`). -/
def dualBigQLaguerreD (q a b : ℝ) (x : ℕ) : ℝ := a * q * (1 - q ^ x) * (1 - b * q ^ x)
lemma dualBigQLaguerreD_def (q a b : ℝ) :
    dualBigQLaguerreD q a b = fun x ↦ a * q * (1 - q ^ x) * (1 - b * q ^ x) := by rfl
@[simp, grind =] lemma dualBigQLaguerreD_apply (q a b : ℝ) (x : ℕ) :
    dualBigQLaguerreD q a b x = a * q * (1 - q ^ x) * (1 - b * q ^ x) := by rfl

/-- Partner dual big $q$-Laguerre birth rate `B^{(-)}(x) = a q^{x+1} (1 - b q^{x+1})`
(`\eqref{dbqlB-}`). -/
def dualBigQLaguerreBMinus (q a b : ℝ) (x : ℕ) : ℝ := a * q ^ (x + 1) * (1 - b * q ^ (x + 1))
lemma dualBigQLaguerreBMinus_def (q a b : ℝ) :
    dualBigQLaguerreBMinus q a b = fun x ↦ a * q ^ (x + 1) * (1 - b * q ^ (x + 1)) := by rfl
@[simp, grind =] lemma dualBigQLaguerreBMinus_apply (q a b : ℝ) (x : ℕ) :
    dualBigQLaguerreBMinus q a b x = a * q ^ (x + 1) * (1 - b * q ^ (x + 1)) := by rfl

/-- Partner dual big $q$-Laguerre death rate `D^{(-)}(x) = -b q (1 - q^x)(1 - a q^x)`
(`\eqref{dbqlB-}`). -/
def dualBigQLaguerreDMinus (q a b : ℝ) (x : ℕ) : ℝ := -b * q * (1 - q ^ x) * (1 - a * q ^ x)
lemma dualBigQLaguerreDMinus_def (q a b : ℝ) :
    dualBigQLaguerreDMinus q a b = fun x ↦ -b * q * (1 - q ^ x) * (1 - a * q ^ x) := by rfl
@[simp, grind =] lemma dualBigQLaguerreDMinus_apply (q a b : ℝ) (x : ℕ) :
    dualBigQLaguerreDMinus q a b x = -b * q * (1 - q ^ x) * (1 - a * q ^ x) := by rfl

/-- Primary dual big $q$-Laguerre eigenvalue `\mathcal E(n) = a q (1 - q^n)`. -/
def dualBigQLaguerreE (q a : ℝ) (n : ℕ) : ℝ := a * q * (1 - q ^ n)
lemma dualBigQLaguerreE_def (q a : ℝ) :
    dualBigQLaguerreE q a = fun n ↦ a * q * (1 - q ^ n) := by rfl
@[simp, grind =] lemma dualBigQLaguerreE_apply (q a : ℝ) (n : ℕ) :
    dualBigQLaguerreE q a n = a * q * (1 - q ^ n) := by rfl

/-- Partner dual big $q$-Laguerre eigenvalue `\mathcal E'(n) = q (a - b q^n)`. -/
def dualBigQLaguerreEPrime (q a b : ℝ) (n : ℕ) : ℝ := q * (a - b * q ^ n)
lemma dualBigQLaguerreEPrime_def (q a b : ℝ) :
    dualBigQLaguerreEPrime q a b = fun n ↦ q * (a - b * q ^ n) := by rfl
@[simp, grind =] lemma dualBigQLaguerreEPrime_apply (q a b : ℝ) (n : ℕ) :
    dualBigQLaguerreEPrime q a b n = q * (a - b * q ^ n) := by rfl

/-- Partner-system main eigenvalue `\mathcal E^{(-)}(n) = -b q (1 - q^n)`. -/
def dualBigQLaguerreEMinus (q b : ℝ) (n : ℕ) : ℝ := -b * q * (1 - q ^ n)
lemma dualBigQLaguerreEMinus_def (q b : ℝ) :
    dualBigQLaguerreEMinus q b = fun n ↦ -b * q * (1 - q ^ n) := by rfl
@[simp, grind =] lemma dualBigQLaguerreEMinus_apply (q b : ℝ) (n : ℕ) :
    dualBigQLaguerreEMinus q b n = -b * q * (1 - q ^ n) := by rfl

/-- Dual-partner eigenvalue `\mathcal E^{(+)\prime}(n) = q (-b + a q^n)`. -/
def dualBigQLaguerreEPlusPrime (q a b : ℝ) (n : ℕ) : ℝ := q * (-b + a * q ^ n)
lemma dualBigQLaguerreEPlusPrime_def (q a b : ℝ) :
    dualBigQLaguerreEPlusPrime q a b = fun n ↦ q * (-b + a * q ^ n) := by rfl
@[simp, grind =] lemma dualBigQLaguerreEPlusPrime_apply (q a b : ℝ) (n : ℕ) :
    dualBigQLaguerreEPlusPrime q a b n = q * (-b + a * q ^ n) := by rfl

/-- Primary dual big $q$-Laguerre polynomial `\check P_n(x)` (`\eqref{dbqlQx+}`). -/
noncomputable def dualBigQLaguerreP (q a b : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (a * q) q (a * b⁻¹ * q ^ (n + 1))
lemma dualBigQLaguerreP_def (q a b : ℝ) : dualBigQLaguerreP q a b = fun n x ↦
    QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (a * q) q (a * b⁻¹ * q ^ (n + 1)) := by rfl
@[simp, grind =] lemma dualBigQLaguerreP_apply (q a b : ℝ) (n x : ℕ) :
    dualBigQLaguerreP q a b n x =
      QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (a * q) q (a * b⁻¹ * q ^ (n + 1)) := by rfl

/-- Partner dual big $q$-Laguerre polynomial `\check P_n^{(-)}(x)` (`\eqref{bqlQx-}`). -/
noncomputable def dualBigQLaguerrePMinus (q a b : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (b * q) q (a⁻¹ * b * q ^ (n + 1))
lemma dualBigQLaguerrePMinus_def (q a b : ℝ) : dualBigQLaguerrePMinus q a b = fun n x ↦
    QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (b * q) q (a⁻¹ * b * q ^ (n + 1)) := by rfl
@[simp, grind =] lemma dualBigQLaguerrePMinus_apply (q a b : ℝ) (n x : ℕ) :
    dualBigQLaguerrePMinus q a b n x =
      QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (b * q) q (a⁻¹ * b * q ^ (n + 1)) := by rfl

/-- Primary dual big $q$-Laguerre normalization constant `d_n` (`main.tex:1417–1419`). -/
noncomputable def dualBigQLaguerreDNorm (q a b : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (q ^ n * qPochhammer (a * q) q n /
    (qPochhammer q q n * qPochhammer (a * b⁻¹ * q) q n) *
    (qPochhammerInf (b * q) q / qPochhammerInf (a⁻¹ * b) q))
lemma dualBigQLaguerreDNorm_def (q a b : ℝ) : dualBigQLaguerreDNorm q a b = fun n ↦
    Real.sqrt (q ^ n * qPochhammer (a * q) q n /
      (qPochhammer q q n * qPochhammer (a * b⁻¹ * q) q n) *
      (qPochhammerInf (b * q) q / qPochhammerInf (a⁻¹ * b) q)) := by rfl
@[simp, grind =] lemma dualBigQLaguerreDNorm_apply (q a b : ℝ) (n : ℕ) :
    dualBigQLaguerreDNorm q a b n = Real.sqrt (q ^ n * qPochhammer (a * q) q n /
      (qPochhammer q q n * qPochhammer (a * b⁻¹ * q) q n) *
      (qPochhammerInf (b * q) q / qPochhammerInf (a⁻¹ * b) q)) := by rfl

/-- Partner dual big $q$-Laguerre normalization constant `d_n^{(-)}` (`main.tex:1421–1423`). -/
noncomputable def dualBigQLaguerreDMinusNorm (q a b : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (q ^ n * qPochhammer (b * q) q n /
    (qPochhammer q q n * qPochhammer (a⁻¹ * b * q) q n) *
    (qPochhammerInf (a * q) q / qPochhammerInf (a * b⁻¹) q))
lemma dualBigQLaguerreDMinusNorm_def (q a b : ℝ) : dualBigQLaguerreDMinusNorm q a b = fun n ↦
    Real.sqrt (q ^ n * qPochhammer (b * q) q n /
      (qPochhammer q q n * qPochhammer (a⁻¹ * b * q) q n) *
      (qPochhammerInf (a * q) q / qPochhammerInf (a * b⁻¹) q)) := by rfl
@[simp, grind =] lemma dualBigQLaguerreDMinusNorm_apply (q a b : ℝ) (n : ℕ) :
    dualBigQLaguerreDMinusNorm q a b n = Real.sqrt (q ^ n * qPochhammer (b * q) q n /
      (qPochhammer q q n * qPochhammer (a⁻¹ * b * q) q n) *
      (qPochhammerInf (a * q) q / qPochhammerInf (a * b⁻¹) q)) := by rfl

lemma dualBigQLaguerreBMinus_eq (q a b : ℝ) :
    dualBigQLaguerreBMinus q a b = fun x ↦ -dualBigQLaguerreB q b a x := by
  ext x; simp only [dualBigQLaguerreBMinus_apply, dualBigQLaguerreB_apply]; ring

lemma dualBigQLaguerreDMinus_eq (q a b : ℝ) :
    dualBigQLaguerreDMinus q a b = fun x ↦ -dualBigQLaguerreD q b a x := by
  ext x; simp only [dualBigQLaguerreDMinus_apply, dualBigQLaguerreD_apply]; ring

lemma dualBigQLaguerrePMinus_eq (q a b : ℝ) :
    dualBigQLaguerrePMinus q a b = dualBigQLaguerreP q b a := by
  ext n x; simp only [dualBigQLaguerrePMinus_apply, dualBigQLaguerreP_apply, mul_comm a⁻¹ b]

lemma dualBigQLaguerreDMinusNorm_eq (q a b : ℝ) :
    dualBigQLaguerreDMinusNorm q a b = dualBigQLaguerreDNorm q b a := by
  ext n
  simp only [dualBigQLaguerreDMinusNorm_apply, dualBigQLaguerreDNorm_apply, mul_comm a⁻¹ b,
    mul_comm b⁻¹ a]

private lemma dualBigQLaguerre_intertwine_prod (q a b : ℝ) (x : ℕ) :
    dualBigQLaguerreB q a b x * dualBigQLaguerreD q a b (x + 1) =
      1 ^ 2 * (dualBigQLaguerreBMinus q a b x * dualBigQLaguerreDMinus q a b (x + 1)) := by
  simp only [dualBigQLaguerreB_apply, dualBigQLaguerreD_apply, dualBigQLaguerreBMinus_apply,
    dualBigQLaguerreDMinus_apply]
  ring

private lemma dualBigQLaguerre_intertwine_sum (q a b : ℝ) (x : ℕ) :
    dualBigQLaguerreB q a b x + dualBigQLaguerreD q a b x +
        1 * (dualBigQLaguerreBMinus q a b x + dualBigQLaguerreDMinus q a b x) =
      q * (a - b) := by
  simp only [dualBigQLaguerreB_apply, dualBigQLaguerreD_apply, dualBigQLaguerreBMinus_apply,
    dualBigQLaguerreDMinus_apply, pow_succ q x]
  ring

/-- Two-component Jacobi intertwining (`\alpha = 1`, `\beta = q (a - b)`) for dual big
$q$-Laguerre: `B(x) D(x + 1) = B^{(-)}(x) D^{(-)}(x + 1)` and
`B(x) + D(x) + B^{(-)}(x) + D^{(-)}(x) = q (a - b)`. -/
theorem dualBigQLaguerre_intertwine (q a b : ℝ) (x : ℕ) :
    dualBigQLaguerreB q a b x * dualBigQLaguerreD q a b (x + 1) =
        1 ^ 2 * (dualBigQLaguerreBMinus q a b x * dualBigQLaguerreDMinus q a b (x + 1)) ∧
      dualBigQLaguerreB q a b x + dualBigQLaguerreD q a b x +
        1 * (dualBigQLaguerreBMinus q a b x + dualBigQLaguerreDMinus q a b x) = q * (a - b) :=
  ⟨dualBigQLaguerre_intertwine_prod q a b x, dualBigQLaguerre_intertwine_sum q a b x⟩

end Definitions

/-! ### 2. Signed involution-invariant dual big $q$-Laguerre spectral core -/

section GeneralizedCore

private lemma dbql_mul_q_lt_one {u q : ℝ} (hu : u < q⁻¹) (hq0 : 0 < q) : u * q < 1 :=
  (mul_lt_mul_of_pos_right hu hq0).trans_eq (inv_mul_cancel₀ hq0.ne')

private lemma dbql_one_sub_mul_pow_succ_pos {u q : ℝ} (hu : u < q⁻¹) (hq0 : 0 < q) (hq1 : q < 1)
    (x : ℕ) : 0 < 1 - u * q ^ (x + 1) := by
  rcases le_or_gt u 0 with hu0 | hu0
  · linarith [mul_nonpos_of_nonpos_of_nonneg hu0 (pow_nonneg hq0.le (x + 1))]
  · have h2 : u * q ^ (x + 1) ≤ u * q := by
      rw [pow_succ', ← mul_assoc]
      exact mul_le_of_le_one_right (mul_pos hu0 hq0).le (pow_le_one₀ hq0.le hq1.le)
    linarith [dbql_mul_q_lt_one hu hq0]

private lemma dbql_qPochhammerInf_pos_of_lt_one {u q : ℝ} (hu : u < 1) (hq0 : 0 < q)
    (hq1 : q < 1) : 0 < qPochhammerInf u q := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hne : qPochhammerInf u q ≠ 0 := qPochhammerInf_ne_zero hq fun k _ ↦ by
    rcases le_or_gt u 0 with hu0 | hu0
    · linarith [mul_nonpos_of_nonpos_of_nonneg hu0 (pow_nonneg hq0.le k)]
    · linarith [mul_le_of_le_one_right hu0.le (pow_le_one₀ hq0.le hq1.le : q ^ k ≤ 1)]
  exact lt_of_le_of_ne (ge_of_tendsto (tendsto_qPochhammer hq u)
    (Filter.Eventually.of_forall fun m ↦ (qPochhammer_pos hu hq0.le hq1.le m).le)) hne.symm

private lemma dbql_tri_succ (x : ℕ) : (x + 1) * x / 2 = x * (x - 1) / 2 + x := by
  rcases x with _ | k <;> [simp; rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) =
    (k + 1) * k + 2 * (k + 1) by ring, Nat.add_mul_div_left _ _ two_pos]]

private lemma dbql_summable_pow_mul_pow_tri {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 ≤ r) :
    Summable fun x : ℕ ↦ r ^ x * q ^ (x * (x - 1) / 2) := by
  have hlim : Tendsto (fun k : ℕ ↦ r * q ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul r
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  rw [← summable_nat_add_iff (2 * K + 1)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      (add_right_injective (2 * K + 1)))
  have hle_tri : K * (n + (2 * K + 1)) ≤ (n + (2 * K + 1)) * (n + (2 * K + 1) - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos, show n + (2 * K + 1) - 1 = n + 2 * K by omega]; nlinarith
  calc r ^ (n + (2 * K + 1)) * q ^ ((n + (2 * K + 1)) * (n + (2 * K + 1) - 1) / 2)
      ≤ r ^ (n + (2 * K + 1)) * q ^ (K * (n + (2 * K + 1))) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hle_tri) (pow_nonneg hr _)
    _ = (r * q ^ K) ^ (n + (2 * K + 1)) := by rw [mul_pow, pow_mul]
    _ ≤ ((fun m ↦ (1 / 2 : ℝ) ^ m) ∘ fun x ↦ 2 * K + 1 + x) n := by
        simpa [Function.comp_def, add_comm] using
          pow_le_pow_left₀ (mul_nonneg hr (pow_nonneg hq0.le K)) (hK K le_rfl).le
            (n + (2 * K + 1))

private structure DBQLCore (s q a b : ℝ) : Prop where
  hq0 : 0 < q
  hq1 : q < 1
  ha0 : a ≠ 0
  hb0 : b ≠ 0
  haq : a < q⁻¹
  hbq : b < q⁻¹
  hs : s = 1 ∨ s = -1
  hsa : 0 < s * a
  hsb : s * b < 0

private lemma DBQLCore.inv {s q a b : ℝ} (h : DBQLCore s q a b) : DBQLCore (-s) q b a where
  hq0 := h.hq0; hq1 := h.hq1; ha0 := h.hb0; hb0 := h.ha0; haq := h.hbq; hbq := h.haq
  hs := h.hs.elim (fun h1 ↦ Or.inr (by simp [h1])) (fun h1 ↦ Or.inl (by simp [h1]))
  hsa := by rw [neg_mul]; exact neg_pos.mpr h.hsb
  hsb := by rw [neg_mul]; exact neg_lt_zero.mpr h.hsa

private lemma DBQLCore.ab_neg {s q a b : ℝ} (h : DBQLCore s q a b) : a * b < 0 := by
  have hmul := mul_neg_of_pos_of_neg h.hsa h.hsb
  rcases h.hs with rfl | rfl <;> linarith

private lemma DBQLCore.neg_a_binv_pos {s q a b : ℝ} (h : DBQLCore s q a b) : 0 < -a * b⁻¹ := by
  have hdiv := div_neg_of_neg_of_pos h.ab_neg (sq_pos_of_ne_zero h.hb0)
  rw [show a * b / b ^ 2 = a * b⁻¹ by field_simp [h.hb0]] at hdiv; linarith

private lemma DBQLCore.a_binv_neg {s q a b : ℝ} (h : DBQLCore s q a b) : a * b⁻¹ < 0 := by
  linarith [h.neg_a_binv_pos]

private lemma DBQLCore.ainv_b_neg {s q a b : ℝ} (h : DBQLCore s q a b) : a⁻¹ * b < 0 := by
  have hinv := inv_pos.mpr h.neg_a_binv_pos
  rw [show (-a * b⁻¹)⁻¹ = -(a⁻¹ * b) by field_simp [h.ha0, h.hb0]] at hinv; linarith

private lemma DBQLCore.s_ne {s q a b : ℝ} (h : DBQLCore s q a b) : s ≠ 0 :=
  h.hs.elim (fun h1 ↦ by simp [h1]) (fun h1 ↦ by simp [h1])

private lemma DBQLCore.isNatContBDRates {s q a b : ℝ} (h : DBQLCore s q a b) :
    IsNatContBDRates (fun x ↦ s * dualBigQLaguerreB q a b x)
      (fun x ↦ s * dualBigQLaguerreD q a b x) := by
  refine isNatContBDRates_iff.mpr ⟨by simp, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [dualBigQLaguerreB_apply]
    rw [show s * (-b * q ^ (x + 1) * (1 - a * q ^ (x + 1))) =
        -(s * b) * q ^ (x + 1) * (1 - a * q ^ (x + 1)) by ring]
    exact mul_pos (mul_pos (neg_pos.mpr h.hsb) (pow_pos h.hq0 _))
      (dbql_one_sub_mul_pow_succ_pos h.haq h.hq0 h.hq1 x)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx
    simp only [dualBigQLaguerreD_apply]
    rw [show s * (a * q * (1 - q ^ (k + 1)) * (1 - b * q ^ (k + 1))) =
        (s * a) * q * (1 - q ^ (k + 1)) * (1 - b * q ^ (k + 1)) by ring]
    exact mul_pos (mul_pos (mul_pos h.hsa h.hq0)
      (sub_pos.mpr (pow_lt_one₀ h.hq0.le h.hq1 (Nat.succ_ne_zero k))))
      (dbql_one_sub_mul_pow_succ_pos h.hbq h.hq0 h.hq1 k)

private lemma DBQLCore.natPhi0_sq {s q a b : ℝ} (h : DBQLCore s q a b) (x : ℕ) :
    (natPhi0 (fun z ↦ s * dualBigQLaguerreB q a b z)
        (fun z ↦ s * dualBigQLaguerreD q a b z) x) ^ 2 =
      (q ^ (x * (x - 1) / 2) / (-a * b⁻¹) ^ x) *
        (qPochhammer (a * q) q x / (qPochhammer q q x * qPochhammer (b * q) q x)) := by
  rw [h.isNatContBDRates.natPhi0_sq x]
  induction x with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, dualBigQLaguerreB_apply, dualBigQLaguerreD_apply,
      qPochhammer_succ (a * q) q k, qPochhammer_succ q q k, qPochhammer_succ (b * q) q k,
      Nat.add_sub_cancel, dbql_tri_succ k, pow_add q (k * (k - 1) / 2) k, pow_succ (-a * b⁻¹) k]
    have hq_k := (qPochhammer_pos h.hq1 h.hq0.le h.hq1.le k).ne'
    have hbq_k := (qPochhammer_pos (dbql_mul_q_lt_one h.hbq h.hq0) h.hq0.le h.hq1.le k).ne'
    have h1q : 1 - q * q ^ k ≠ 0 := by
      rw [← pow_succ']; exact (sub_pos.mpr (pow_lt_one₀ h.hq0.le h.hq1 (Nat.succ_ne_zero k))).ne'
    have h1bq : 1 - b * q * q ^ k ≠ 0 := by
      rw [show 1 - b * q * q ^ k = 1 - b * q ^ (k + 1) by rw [pow_succ']; ring]
      exact (dbql_one_sub_mul_pow_succ_pos h.hbq h.hq0 h.hq1 k).ne'
    have hpow := pow_succ' q k
    rw [show a * q * q ^ k = a * q ^ (k + 1) by rw [hpow]; ring,
      show 1 - q ^ (k + 1) = 1 - q * q ^ k by rw [hpow],
      show 1 - b * q ^ (k + 1) = 1 - b * q * q ^ k by rw [hpow]; ring]
    field_simp [h.hq0.ne', h.ha0, h.hb0, h.s_ne, hq_k, hbq_k, h1q, h1bq, pow_ne_zero k h.hq0.ne']
    ring

private lemma DBQLCore.tsum_natPhi0_sq {s q a b : ℝ} (h : DBQLCore s q a b) :
    ∑' x, (natPhi0 (fun z ↦ s * dualBigQLaguerreB q a b z)
        (fun z ↦ s * dualBigQLaguerreD q a b z) x) ^ 2 =
      qPochhammerInf (a⁻¹ * b) q / qPochhammerInf (b * q) q := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg h.hq0.le]; exact h.hq1
  have hbq : a * q * (a⁻¹ * b) = b * q := by field_simp [h.ha0]
  have hcg := QCalculus.tsum_confluent_qGauss (a * q) (a⁻¹ * b) hq
    (by rw [hbq]
        exact (dbql_qPochhammerInf_pos_of_lt_one (dbql_mul_q_lt_one h.hbq h.hq0) h.hq0 h.hq1).ne')
  rw [hbq] at hcg; rw [← hcg]
  refine tsum_congr fun x ↦ ?_
  rw [h.natPhi0_sq x, Nat.choose_two_right]
  have hpow : (-1 : ℝ) ^ x * (a⁻¹ * b) ^ x = ((-a * b⁻¹) ^ x)⁻¹ := by
    rw [← mul_pow, ← inv_pow]; congr 1; field_simp [h.ha0, h.hb0]
  rw [show q ^ (x * (x - 1) / 2) / (-a * b⁻¹) ^ x =
    q ^ (x * (x - 1) / 2) * ((-a * b⁻¹) ^ x)⁻¹ from div_eq_mul_inv _ _, ← hpow]; ring

private lemma DBQLCore.diff_eq {s q a b : ℝ} (h : DBQLCore s q a b) (n x : ℕ) :
    natDiffOp (fun z ↦ s * dualBigQLaguerreB q a b z)
        (fun z ↦ s * dualBigQLaguerreD q a b z) (dualBigQLaguerreP q a b n) x =
      (s * dualBigQLaguerreE q a n) * dualBigQLaguerreP q a b n x := by
  have hd := QCalculus.phi21_dualBigQLaguerre_diff_eq (a := a) (b := b) (q := q) h.hq0.ne' h.hb0
    (qPochhammer_pos h.hq1 h.hq0.le h.hq1.le n).ne'
    (qPochhammer_pos (dbql_mul_q_lt_one h.haq h.hq0) h.hq0.le h.hq1.le n).ne' x
  simp only [natDiffOp_apply, dualBigQLaguerreB_apply, dualBigQLaguerreD_apply,
    dualBigQLaguerreP_apply, dualBigQLaguerreE_apply]
  dsimp only at hd; linear_combination s * hd

private lemma DBQLCore.memℓp {s q a b : ℝ} (h : DBQLCore s q a b) (n : ℕ) :
    Memℓp (fun x ↦ natPhi0 (fun z ↦ s * dualBigQLaguerreB q a b z)
      (fun z ↦ s * dualBigQLaguerreD q a b z) x * dualBigQLaguerreP q a b n x) 2 := by
  rw [memℓp_two_iff_summable_sq]
  have hq_norm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg h.hq0.le]; exact h.hq1
  have hden_lim := (tendsto_qPochhammer hq_norm (a * q)).div
    ((tendsto_qPochhammer hq_norm q).mul (tendsto_qPochhammer hq_norm (b * q)))
    (mul_ne_zero (dbql_qPochhammerInf_pos_of_lt_one h.hq1 h.hq0 h.hq1).ne'
      (dbql_qPochhammerInf_pos_of_lt_one (dbql_mul_q_lt_one h.hbq h.hq0) h.hq0 h.hq1).ne')
  obtain ⟨M, hM⟩ := hden_lim.bddAbove_range
  have hM_nn : 0 ≤ M := by
    have h0 := hM ⟨0, rfl⟩; simp only [Pi.div_apply, qPochhammer_zero, mul_one, div_one] at h0
    linarith
  have hpoch_le : ∀ x k : ℕ, k ≤ n →
      |qPochhammer ((q ^ x)⁻¹) q k| ≤ 2 ^ n * ((q⁻¹) ^ n) ^ x := fun x k hkn ↦ by
    have hqinv : (1 : ℝ) ≤ (q ^ x)⁻¹ :=
      (one_le_inv₀ (pow_pos h.hq0 x)).mpr (pow_le_one₀ h.hq0.le h.hq1.le)
    have hpk : |qPochhammer ((q ^ x)⁻¹) q k| ≤ (2 * (q ^ x)⁻¹) ^ k := by
      induction k with
      | zero => simp
      | succ j ih =>
        rw [qPochhammer_succ, abs_mul, pow_succ]
        refine mul_le_mul (ih (by omega)) ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
        rw [abs_one, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg h.hq0.le x)),
          abs_of_nonneg (pow_nonneg h.hq0.le j)]
        linarith [mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg h.hq0.le x))
          (pow_le_one₀ h.hq0.le h.hq1.le (n := j))]
    calc |qPochhammer ((q ^ x)⁻¹) q k| ≤ (2 * (q ^ x)⁻¹) ^ k := hpk
      _ ≤ (2 * (q ^ x)⁻¹) ^ n := pow_le_pow_right₀ (by linarith) hkn
      _ = 2 ^ n * ((q⁻¹) ^ n) ^ x := by simp only [mul_pow, inv_pow, ← pow_mul, mul_comm x n]
  let coeff : ℕ → ℝ := fun k ↦ qPochhammer ((q ^ n)⁻¹) q k /
    (qPochhammer q q k * qPochhammer (a * q) q k) * (a * b⁻¹ * q ^ (n + 1)) ^ k
  set A : ℝ := ∑ k ∈ Finset.range (n + 1), |coeff k| * 2 ^ n
  have hP_le : ∀ x : ℕ, (dualBigQLaguerreP q a b n x) ^ 2 ≤ A ^ 2 * ((q⁻¹) ^ (2 * n)) ^ x :=
    fun x ↦ by
      have habs : |dualBigQLaguerreP q a b n x| ≤ A * ((q⁻¹) ^ n) ^ x := by
        rw [dualBigQLaguerreP_apply, QCalculus.phi21_inv_pow_eq_sum_range h.hq0.ne']
        calc |∑ k ∈ Finset.range (n + 1), _|
            ≤ ∑ k ∈ Finset.range (n + 1), |coeff k * qPochhammer ((q ^ x)⁻¹) q k| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun k _ ↦ by dsimp [coeff]; ring_nf)
          _ ≤ ∑ k ∈ Finset.range (n + 1), (|coeff k| * 2 ^ n) * ((q⁻¹) ^ n) ^ x :=
              Finset.sum_le_sum fun k hk ↦ by
                rw [abs_mul, mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (hpoch_le x k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (abs_nonneg _)
          _ = A * ((q⁻¹) ^ n) ^ x := (Finset.sum_mul _ _ _).symm
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, mul_pow, ← pow_mul, ← pow_mul, show n * (x * 2) = 2 * n * x by ring,
        pow_mul] at hsq
  have hr_nn : 0 ≤ (-a * b⁻¹)⁻¹ * (q⁻¹) ^ (2 * n) :=
    mul_nonneg (inv_nonneg.mpr h.neg_a_binv_pos.le) (pow_nonneg (inv_nonneg.mpr h.hq0.le) _)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
    ((dbql_summable_pow_mul_pow_tri h.hq0 h.hq1 hr_nn).mul_left (M * A ^ 2))
  rw [mul_pow, h.natPhi0_sq x]
  have hx0 : (q ^ (x * (x - 1) / 2) / (-a * b⁻¹) ^ x) *
      (qPochhammer (a * q) q x / (qPochhammer q q x * qPochhammer (b * q) q x)) =
      (qPochhammer (a * q) q x / (qPochhammer q q x * qPochhammer (b * q) q x)) *
        (((-a * b⁻¹)⁻¹) ^ x * q ^ (x * (x - 1) / 2)) := by
    rw [inv_pow]; ring
  rw [hx0]
  have h1 := mul_le_mul_of_nonneg_right (hM ⟨x, rfl⟩)
    (mul_nonneg (pow_nonneg (inv_nonneg.mpr h.neg_a_binv_pos.le) x)
      (pow_nonneg h.hq0.le (x * (x - 1) / 2)))
  calc _ ≤ (M * (((-a * b⁻¹)⁻¹) ^ x * q ^ (x * (x - 1) / 2))) *
          (A ^ 2 * ((q⁻¹) ^ (2 * n)) ^ x) :=
        mul_le_mul h1 (hP_le x) (sq_nonneg _) (mul_nonneg hM_nn (mul_nonneg
          (pow_nonneg (inv_nonneg.mpr h.neg_a_binv_pos.le) x)
          (pow_nonneg h.hq0.le (x * (x - 1) / 2))))
    _ = M * A ^ 2 * (((-a * b⁻¹)⁻¹ * (q⁻¹) ^ (2 * n)) ^ x * q ^ (x * (x - 1) / 2)) := by
        rw [mul_pow]; ring

private lemma DBQLCore.dNorm_pos {s q a b : ℝ} (h : DBQLCore s q a b) (n : ℕ) :
    0 < dualBigQLaguerreDNorm q a b n := by
  rw [dualBigQLaguerreDNorm_apply]
  have habq : a * b⁻¹ * q < 1 := by linarith [mul_neg_of_neg_of_pos h.a_binv_neg h.hq0]
  exact Real.sqrt_pos.mpr (mul_pos
    (div_pos (mul_pos (pow_pos h.hq0 n)
      (qPochhammer_pos (dbql_mul_q_lt_one h.haq h.hq0) h.hq0.le h.hq1.le n))
      (mul_pos (qPochhammer_pos h.hq1 h.hq0.le h.hq1.le n)
        (qPochhammer_pos habq h.hq0.le h.hq1.le n)))
    (div_pos (dbql_qPochhammerInf_pos_of_lt_one (dbql_mul_q_lt_one h.hbq h.hq0) h.hq0 h.hq1)
      (dbql_qPochhammerInf_pos_of_lt_one (by linarith [h.ainv_b_neg]) h.hq0 h.hq1)))

private lemma DBQLCore.dNorm_sq {s q a b : ℝ} (h : DBQLCore s q a b) (n : ℕ) :
    (dualBigQLaguerreDNorm q a b n) ^ 2 =
      q ^ n * qPochhammer (a * q) q n / (qPochhammer q q n * qPochhammer (a * b⁻¹ * q) q n) *
        (qPochhammerInf (b * q) q / qPochhammerInf (a⁻¹ * b) q) := by
  have hpos := h.dNorm_pos n
  rw [dualBigQLaguerreDNorm_apply] at hpos ⊢; exact Real.sq_sqrt (Real.sqrt_pos.mp hpos).le

private lemma DBQLCore.E_inj {s q a b : ℝ} (h : DBQLCore s q a b) :
    Function.Injective (fun n ↦ s * dualBigQLaguerreE q a n) := fun m n heq ↦ by
  simp only [dualBigQLaguerreE_apply] at heq
  have hmul : (s * a) * q * (1 - q ^ m) = (s * a) * q * (1 - q ^ n) := by linear_combination heq
  have h1m : 1 - q ^ m = 1 - q ^ n := mul_left_cancel₀ (mul_pos h.hsa h.hq0).ne' hmul
  exact (pow_right_strictAnti₀ h.hq0 h.hq1).injective (by linarith)

private lemma DBQLCore.E_sep {s q a b : ℝ} (h : DBQLCore s q a b) (n m : ℕ) :
    s * dualBigQLaguerreE q a n ≠ s * (q * (a - b)) - 1 * (-s * dualBigQLaguerreE q b m) := by
  intro heq; simp only [dualBigQLaguerreE_apply] at heq
  have h1 : (s * a) * q * q ^ n = (s * b) * q * q ^ m := by linear_combination -heq
  linarith [mul_pos (mul_pos h.hsa h.hq0) (pow_pos h.hq0 n),
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h.hsb h.hq0) (pow_pos h.hq0 m)]

private lemma DBQLCore.orth_and_norm {s q a b : ℝ} (h : DBQLCore s q a b) :
    (∀ m n, m ≠ n →
      ∑' x, (natPhi0 (fun z ↦ s * dualBigQLaguerreB q a b z)
          (fun z ↦ s * dualBigQLaguerreD q a b z) x * dualBigQLaguerreP q a b m x) *
        (natPhi0 (fun z ↦ s * dualBigQLaguerreB q a b z)
          (fun z ↦ s * dualBigQLaguerreD q a b z) x * dualBigQLaguerreP q a b n x) = 0) ∧
    (∀ n, (dualBigQLaguerreDNorm q a b n) ^ 2 *
      ∑' x, (natPhi0 (fun z ↦ s * dualBigQLaguerreB q a b z)
          (fun z ↦ s * dualBigQLaguerreD q a b z) x * dualBigQLaguerreP q a b n x) ^ 2 = 1) := by
  have hBD := h.isNatContBDRates
  have hBDm := h.inv.isNatContBDRates
  have hsum_inv : ∀ x, s * dualBigQLaguerreB q a b x + s * dualBigQLaguerreD q a b x +
      1 * (-s * dualBigQLaguerreB q b a x + -s * dualBigQLaguerreD q b a x) = s * (q * (a - b)) :=
    fun x ↦ by
      rw [show -s * dualBigQLaguerreB q b a x = s * dualBigQLaguerreBMinus q a b x by
          rw [dualBigQLaguerreBMinus_eq]; ring,
        show -s * dualBigQLaguerreD q b a x = s * dualBigQLaguerreDMinus q a b x by
          rw [dualBigQLaguerreDMinus_eq]; ring]
      linear_combination s * dualBigQLaguerre_intertwine_sum q a b x
  have hBle := (natTwoComponent_rate_bounds hBD hBDm one_pos hsum_inv).2.1
  have hmem := h.memℓp; have heig := h.diff_eq
  have horth : ∀ m n, m ≠ n → ∑' x, (natPhi0 (fun z ↦ s * dualBigQLaguerreB q a b z)
      (fun z ↦ s * dualBigQLaguerreD q a b z) x * dualBigQLaguerreP q a b m x) *
      (natPhi0 (fun z ↦ s * dualBigQLaguerreB q a b z)
      (fun z ↦ s * dualBigQLaguerreD q a b z) x * dualBigQLaguerreP q a b n x) = 0 :=
    fun m n hne ↦ by
      simpa only [show ∀ x, (natPhi0 (fun z ↦ s * dualBigQLaguerreB q a b z)
          (fun z ↦ s * dualBigQLaguerreD q a b z) x) ^ 2 *
          dualBigQLaguerreP q a b m x * dualBigQLaguerreP q a b n x =
          (natPhi0 (fun z ↦ s * dualBigQLaguerreB q a b z)
          (fun z ↦ s * dualBigQLaguerreD q a b z) x * dualBigQLaguerreP q a b m x) *
          (natPhi0 (fun z ↦ s * dualBigQLaguerreB q a b z)
          (fun z ↦ s * dualBigQLaguerreD q a b z) x * dualBigQLaguerreP q a b n x)
        from fun x ↦ by ring] using
        hBD.tsum_natPhi0_sq_mul_eq_zero_of_natDiffOp_eq hBle (hmem m) (hmem n)
          (heig m) (heig n) fun hE ↦ hne (h.E_inj hE)
  refine ⟨horth, fun n ↦ ?_⟩
  let A : ℕ → ℝ := fun k ↦ b * a⁻¹ * (1 - a * q ^ (k + 1)) / q ^ (2 * k + 1)
  let C : ℕ → ℝ := fun k ↦ (1 - q ^ k) * (b * a⁻¹ - q ^ k) / q ^ (2 * k)
  have hA_ne : ∀ k, A k ≠ 0 := fun k ↦ div_ne_zero (mul_ne_zero (mul_ne_zero h.hb0
    (inv_ne_zero h.ha0)) (dbql_one_sub_mul_pow_succ_pos h.haq h.hq0 h.hq1 k).ne')
    (pow_ne_zero _ h.hq0.ne')
  have hrec : ∀ k x, dualBigQLaguerreEta q x * dualBigQLaguerreP q a b k x =
      A k * (dualBigQLaguerreP q a b (k + 1) x - dualBigQLaguerreP q a b k x) +
        C k * (dualBigQLaguerreP q a b (k - 1) x - dualBigQLaguerreP q a b k x) := fun k x ↦
    (QCalculus.phi21_dualBigQLaguerre_rec_eq (a := a) (b := b) (q := q) h.hq0.ne' h.ha0 h.hb0
      (qPochhammer_pos h.hq1 h.hq0.le h.hq1.le (k + 1)).ne'
      (qPochhammer_pos (dbql_mul_q_lt_one h.haq h.hq0) h.hq0.le h.hq1.le (k + 1)).ne' x).symm
  have hprod_eq : (∏ k ∈ Finset.range n, (C (k + 1) / A k)) *
      (dualBigQLaguerreDNorm q a b n) ^ 2 = (dualBigQLaguerreDNorm q a b 0) ^ 2 := by
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 := (dbql_one_sub_mul_pow_succ_pos h.haq h.hq0 h.hq1 k).ne'
      have h2 := (sub_pos.mpr (pow_lt_one₀ h.hq0.le h.hq1 (Nat.succ_ne_zero k))).ne'
      have h3 : 1 - a * b⁻¹ * q ^ (k + 1) ≠ 0 := by
        linarith [mul_neg_of_neg_of_pos h.a_binv_neg (pow_pos h.hq0 (k + 1))]
      have hratio : (dualBigQLaguerreDNorm q a b (k + 1)) ^ 2 =
          (dualBigQLaguerreDNorm q a b k) ^ 2 *
            (q * (1 - a * q ^ (k + 1)) / ((1 - q ^ (k + 1)) * (1 - a * b⁻¹ * q ^ (k + 1)))) := by
        rw [h.dNorm_sq k, h.dNorm_sq (k + 1), qPochhammer_succ (a * q) q k,
          qPochhammer_succ q q k, qPochhammer_succ (a * b⁻¹ * q) q k, pow_succ q k,
          show 1 - a * q * q ^ k = 1 - a * q ^ (k + 1) by rw [pow_succ']; ring,
          show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ'],
          show 1 - a * b⁻¹ * q * q ^ k = 1 - a * b⁻¹ * q ^ (k + 1) by rw [pow_succ']; ring]
        simp only [div_eq_mul_inv, mul_inv]; ring
      have hfac : C (k + 1) / A k * (q * (1 - a * q ^ (k + 1)) /
            ((1 - q ^ (k + 1)) * (1 - a * b⁻¹ * q ^ (k + 1)))) = 1 := by
        dsimp [A, C]
        rw [show b * a⁻¹ - q ^ (k + 1) = b * a⁻¹ * (1 - a * b⁻¹ * q ^ (k + 1)) by
            field_simp [h.ha0, h.hb0],
          show q ^ (2 * (k + 1)) = q ^ (2 * k + 1) * q by
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]]
        have hqpow : q ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ h.hq0.ne'
        generalize 1 - a * q ^ (k + 1) = u at h1 ⊢
        generalize 1 - q ^ (k + 1) = v at h2 ⊢
        generalize 1 - a * b⁻¹ * q ^ (k + 1) = w at h3 ⊢
        generalize q ^ (2 * k + 1) = p at hqpow ⊢
        field_simp [h.hq0.ne', h.ha0, h.hb0, h1, h2, h3, hqpow]
      calc (∏ j ∈ Finset.range (k + 1), C (j + 1) / A j) *
              (dualBigQLaguerreDNorm q a b (k + 1)) ^ 2
          = ((∏ j ∈ Finset.range k, C (j + 1) / A j) * (dualBigQLaguerreDNorm q a b k) ^ 2) *
              (C (k + 1) / A k * (q * (1 - a * q ^ (k + 1)) /
                ((1 - q ^ (k + 1)) * (1 - a * b⁻¹ * q ^ (k + 1))))) := by
            rw [Finset.prod_range_succ, hratio]; ring
        _ = (dualBigQLaguerreDNorm q a b 0) ^ 2 := by rw [ih, hfac, mul_one]
  have hd0_z : (dualBigQLaguerreDNorm q a b 0) ^ 2 *
      ∑' x, (natPhi0 (fun z ↦ s * dualBigQLaguerreB q a b z)
        (fun z ↦ s * dualBigQLaguerreD q a b z) x) ^ 2 = 1 := by
    rw [h.dNorm_sq 0, h.tsum_natPhi0_sq]
    simp only [pow_zero, qPochhammer_zero, mul_one, div_one, one_mul]
    rw [div_mul_div_cancel₀ (dbql_qPochhammerInf_pos_of_lt_one (by linarith [h.ainv_b_neg])
        h.hq0 h.hq1).ne',
      div_self (dbql_qPochhammerInf_pos_of_lt_one (dbql_mul_q_lt_one h.hbq h.hq0)
        h.hq0 h.hq1).ne']
  have hnorm_rec := (tsum_sq_mul_eq_of_threeTermRecurrence
    (fun x ↦ by simp [dualBigQLaguerreP_apply]) hA_ne hrec hmem horth).2 n
  rw [hnorm_rec, ← mul_assoc, mul_comm ((dualBigQLaguerreDNorm q a b n) ^ 2), hprod_eq, hd0_z]

end GeneralizedCore

/-! ### 3. Dual big $q$-Laguerre two-component theorems (`0 < q < 1`, `0 < a < q⁻¹`, `b < 0`) -/

section DualBigQLaguerre

private lemma dbql_core {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) : DBQLCore 1 q a b where
  hq0 := hq0; hq1 := hq1; ha0 := ha0.ne'; hb0 := hb.ne
  haq := haq; hbq := by linarith [inv_pos.mpr hq0]
  hs := Or.inl rfl
  hsa := by linarith
  hsb := by linarith

/-- Admissibility and uniform rate bounds `B + D ≤ q (a - b)` and `B^{(-)} + D^{(-)} ≤ q (a - b)`
for the dual big $q$-Laguerre primary and partner pairs. -/
theorem dualBigQLaguerre_isNatContBDRates {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) :
    IsNatContBDRates (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) ∧
    IsNatContBDRates (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) ∧
    (∀ x, dualBigQLaguerreB q a b x + dualBigQLaguerreD q a b x ≤ q * (a - b)) ∧
    (∀ x, dualBigQLaguerreBMinus q a b x + dualBigQLaguerreDMinus q a b x ≤ q * (a - b)) := by
  have h := dbql_core hq0 hq1 ha0 haq hb
  have hBD : IsNatContBDRates (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) := by
    simpa only [one_mul] using h.isNatContBDRates
  have hBDm : IsNatContBDRates (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) := by
    rw [dualBigQLaguerreBMinus_eq, dualBigQLaguerreDMinus_eq]
    simpa only [neg_one_mul] using h.inv.isNatContBDRates
  exact ⟨hBD, hBDm, (natTwoComponent_rate_bounds hBD hBDm one_pos
    (dualBigQLaguerre_intertwine_sum q a b)).2.1,
    fun x ↦ by
      simpa only [inv_one, one_mul] using (natTwoComponent_rate_bounds hBD hBDm one_pos
        (dualBigQLaguerre_intertwine_sum q a b)).2.2 x⟩

/-- Explicit squared ground-state weights `\phi_0(x)^2`, `\phi_0^{(-)}(x)^2`, and sign alternation
`(-1)^x \phi_0^{(-)}(x) > 0` for dual big $q$-Laguerre (`main.tex:1408–1415`). -/
theorem dualBigQLaguerre_natPhi0_sq {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) (x : ℕ) :
    (natPhi0 (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) x) ^ 2 =
      (q ^ (x * (x - 1) / 2) / (-a * b⁻¹) ^ x) *
        (qPochhammer (a * q) q x / (qPochhammer q q x * qPochhammer (b * q) q x)) ∧
    (natPhi0Minus (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) x) ^ 2 =
      (q ^ (x * (x - 1) / 2) / (-a⁻¹ * b) ^ x) *
        (qPochhammer (b * q) q x / (qPochhammer q q x * qPochhammer (a * q) q x)) ∧
    0 < (-1 : ℝ) ^ x *
      natPhi0Minus (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) x := by
  have h := dbql_core hq0 hq1 ha0 haq hb
  have hBDm := (dualBigQLaguerre_isNatContBDRates hq0 hq1 ha0 haq hb).2.1
  refine ⟨by simpa only [one_mul] using h.natPhi0_sq x, ?_,
    hBDm.neg_one_pow_mul_natPhi0Minus_pos x⟩
  rw [natPhi0Minus_sq, dualBigQLaguerreBMinus_eq, dualBigQLaguerreDMinus_eq]
  have hm := h.inv.natPhi0_sq x
  simp only [neg_one_mul] at hm
  rw [hm, show -b * a⁻¹ = -a⁻¹ * b by ring]

/-- Total ground-state masses `\sum_x \phi_0(x)^2` and `\sum_x \phi_0^{(-)}(x)^2` for dual big
$q$-Laguerre via `QCalculus.tsum_confluent_qGauss`. -/
theorem dualBigQLaguerre_tsum_natPhi0_sq {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) :
    (∑' x, (natPhi0 (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) x) ^ 2 =
      qPochhammerInf (a⁻¹ * b) q / qPochhammerInf (b * q) q) ∧
    (∑' x, (natPhi0Minus (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) x) ^ 2 =
      qPochhammerInf (a * b⁻¹) q / qPochhammerInf (a * q) q) := by
  have h := dbql_core hq0 hq1 ha0 haq hb
  refine ⟨by simpa only [one_mul] using h.tsum_natPhi0_sq, ?_⟩
  simp_rw [natPhi0Minus_sq]
  rw [dualBigQLaguerreBMinus_eq, dualBigQLaguerreDMinus_eq]
  have hm := h.inv.tsum_natPhi0_sq
  simp only [neg_one_mul] at hm
  rw [hm, show b⁻¹ * a = a * b⁻¹ by ring]

private lemma dbql_setup {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) :
    IsNatContBDRates (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) ∧
    IsNatContBDRates (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) ∧
    (∀ x, dualBigQLaguerreB q a b x + dualBigQLaguerreD q a b x ≤ q * (a - b)) ∧
    (∀ x, dualBigQLaguerreBMinus q a b x + dualBigQLaguerreDMinus q a b x ≤ q * (a - b)) ∧
    ((∀ x, dualBigQLaguerreP q a b 0 x = 1) ∧ (∀ n, dualBigQLaguerreP q a b n 0 = 1) ∧
      (∀ n x, natDiffOp (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b)
        (dualBigQLaguerreP q a b n) x = dualBigQLaguerreE q a n * dualBigQLaguerreP q a b n x)) ∧
    ((∀ x, dualBigQLaguerrePMinus q a b 0 x = 1) ∧ (∀ n, dualBigQLaguerrePMinus q a b n 0 = 1) ∧
      (∀ n x, natDiffOp (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b)
        (dualBigQLaguerrePMinus q a b n) x =
        dualBigQLaguerreEMinus q b n * dualBigQLaguerrePMinus q a b n x)) ∧
    (dualBigQLaguerreE q a 0 = 0 ∧ (∀ n, 1 ≤ n → 0 < dualBigQLaguerreE q a n) ∧
      Function.Injective (dualBigQLaguerreE q a) ∧
      dualBigQLaguerreEMinus q b 0 = 0 ∧ (∀ n, 1 ≤ n → 0 < dualBigQLaguerreEMinus q b n) ∧
      Function.Injective (dualBigQLaguerreEMinus q b) ∧
      (∀ n m, dualBigQLaguerreE q a n ≠ q * (a - b) - 1 * dualBigQLaguerreEMinus q b m) ∧
      (fun n ↦ q * (a - b) - 1 * dualBigQLaguerreEMinus q b n) = dualBigQLaguerreEPrime q a b ∧
      (fun n ↦ 1⁻¹ * (q * (a - b)) - 1⁻¹ * dualBigQLaguerreE q a n) =
        dualBigQLaguerreEPlusPrime q a b) ∧
    ((∀ n, 0 < dualBigQLaguerreDNorm q a b n) ∧
      (∀ n, 0 < dualBigQLaguerreDMinusNorm q a b n) ∧
      (∀ n, Memℓp (fun x ↦ natPhi0 (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) x *
        dualBigQLaguerreP q a b n x) 2) ∧
      (∀ n, (dualBigQLaguerreDNorm q a b n) ^ 2 *
        ∑' x, (natPhi0 (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) x *
          dualBigQLaguerreP q a b n x) ^ 2 = 1) ∧
      (∀ n, Memℓp (fun x ↦ natPhi0Minus (dualBigQLaguerreBMinus q a b)
          (dualBigQLaguerreDMinus q a b) x * dualBigQLaguerrePMinus q a b n x) 2) ∧
      (∀ n, (dualBigQLaguerreDMinusNorm q a b n) ^ 2 *
        ∑' x, (natPhi0Minus (dualBigQLaguerreBMinus q a b)
          (dualBigQLaguerreDMinus q a b) x * dualBigQLaguerrePMinus q a b n x) ^ 2 = 1)) := by
  have h := dbql_core hq0 hq1 ha0 haq hb
  obtain ⟨hBD, hBDm, hBle, hBmle⟩ := dualBigQLaguerre_isNatContBDRates hq0 hq1 ha0 haq hb
  refine ⟨hBD, hBDm, hBle, hBmle,
    ⟨fun _ ↦ by simp [dualBigQLaguerreP_apply], fun _ ↦ by simp [dualBigQLaguerreP_apply],
      fun n x ↦ by simpa only [one_mul] using h.diff_eq n x⟩,
    ⟨fun _ ↦ by simp [dualBigQLaguerrePMinus_apply],
      fun _ ↦ by simp [dualBigQLaguerrePMinus_apply],
      fun n x ↦ by
        rw [dualBigQLaguerreBMinus_eq, dualBigQLaguerreDMinus_eq, dualBigQLaguerrePMinus_eq]
        have hd := h.inv.diff_eq n x
        simp only [neg_one_mul, dualBigQLaguerreE_apply] at hd
        rw [hd, dualBigQLaguerreEMinus_apply]; ring⟩,
    ⟨by simp,
      fun n hn ↦ mul_pos (mul_pos ha0 hq0) (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))),
      fun m n heq ↦ h.E_inj (by simpa only [one_mul] using heq),
      by simp, fun n hn ↦ mul_pos (mul_pos (neg_pos.mpr hb) hq0)
        (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))),
      fun m n heq ↦ h.inv.E_inj (by
        simp only [dualBigQLaguerreEMinus_apply, dualBigQLaguerreE_apply] at heq ⊢
        linear_combination heq),
      fun n m heq ↦ h.E_sep n m (by
        simp only [one_mul, neg_one_mul, dualBigQLaguerreE_apply,
          dualBigQLaguerreEMinus_apply] at heq ⊢
        linear_combination heq),
      funext fun n ↦ by simp; ring, funext fun n ↦ by simp; ring⟩,
    ⟨h.dNorm_pos,
      fun n ↦ by rw [dualBigQLaguerreDMinusNorm_eq]; exact h.inv.dNorm_pos n,
      fun n ↦ by simpa only [one_mul] using h.memℓp n,
      fun n ↦ by simpa only [one_mul] using h.orth_and_norm.2 n,
      fun n ↦ by
        rw [memℓp_two_natPhi0Minus_mul_iff, dualBigQLaguerreBMinus_eq, dualBigQLaguerreDMinus_eq,
          dualBigQLaguerrePMinus_eq]
        have hm := h.inv.memℓp n; simp only [neg_one_mul] at hm; exact hm,
      fun n ↦ by
        simp_rw [mul_pow, natPhi0Minus_sq, dualBigQLaguerreBMinus_eq, dualBigQLaguerreDMinus_eq,
          dualBigQLaguerrePMinus_eq, ← mul_pow, dualBigQLaguerreDMinusNorm_eq]
        have hm := h.inv.orth_and_norm.2 n; simp only [neg_one_mul] at hm; exact hm⟩⟩

/-- Mutual and cross-orthogonality of the primary and partner dual big $q$-Laguerre eigenvectors
(`\eqref{qM:orthorel0}`–`\eqref{qM:orthorel2}`). -/
theorem dualBigQLaguerre_orthogonality {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) :
    (∀ n, 0 < dualBigQLaguerreDNorm q a b n) ∧
    (∀ n, 0 < dualBigQLaguerreDMinusNorm q a b n) ∧
    (∀ n m, ∑' x, (natPhi0 (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) x *
          dualBigQLaguerreP q a b n x) *
        (natPhi0 (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) x *
          dualBigQLaguerreP q a b m x) =
      if n = m then ((dualBigQLaguerreDNorm q a b n) ^ 2)⁻¹ else 0) ∧
    (∀ n m, ∑' x, (natPhi0Minus (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) x *
          dualBigQLaguerrePMinus q a b n x) *
        (natPhi0Minus (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) x *
          dualBigQLaguerrePMinus q a b m x) =
      if n = m then ((dualBigQLaguerreDMinusNorm q a b n) ^ 2)⁻¹ else 0) ∧
    (∀ n m, ∑' x, (natPhi0 (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) x *
          dualBigQLaguerreP q a b n x) *
        (natPhi0Minus (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) x *
          dualBigQLaguerrePMinus q a b m x) = 0) := by
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd⟩ := dbql_setup hq0 hq1 ha0 haq hb
  exact ⟨hd.1, hd.2.1, natTwoComponent_orthogonality hBD hBDm one_pos
    (dualBigQLaguerre_intertwine_prod q a b) (dualBigQLaguerre_intertwine_sum q a b)
    hP.2.2 hPm.2.2 hE.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
    hd.2.2.2.2.1 hd.2.2.2.2.2⟩

/-- Completeness `\sum_n d_n^2 + \sum_n (d_n^{(-)})^2 = 1` for dual big $q$-Laguerre via Jackson's
three-parameter `q`-beta two-series identity at `b = 0`. -/
theorem dualBigQLaguerre_dNorm_completeness {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) :
    Summable (fun n ↦ (dualBigQLaguerreDNorm q a b n) ^ 2) ∧
    Summable (fun n ↦ (dualBigQLaguerreDMinusNorm q a b n) ^ 2) ∧
    (∑' n, (dualBigQLaguerreDNorm q a b n) ^ 2) +
      (∑' n, (dualBigQLaguerreDMinusNorm q a b n) ^ 2) = 1 := by
  have h := dbql_core hq0 hq1 ha0 haq hb
  have hd_sq := fun n ↦ h.dNorm_sq n
  have hdm_sq : ∀ n, (dualBigQLaguerreDMinusNorm q a b n) ^ 2 =
      q ^ n * qPochhammer (b * q) q n / (qPochhammer q q n * qPochhammer (a⁻¹ * b * q) q n) *
        (qPochhammerInf (a * q) q / qPochhammerInf (a * b⁻¹) q) := fun n ↦ by
    rw [dualBigQLaguerreDMinusNorm_eq, h.inv.dNorm_sq n, mul_comm b a⁻¹, mul_comm b⁻¹ a]
  have hf1 : (fun n ↦ (dualBigQLaguerreDNorm q a b n) ^ 2) = fun n ↦
      (qPochhammerInf (0 * q) q * qPochhammerInf (b * q) q /
        (qPochhammerInf (a * 0 * q ^ 2) q * qPochhammerInf (a⁻¹ * b) q)) *
      (q ^ n * (qPochhammer (a * q) q n * qPochhammer (a * 0 * b⁻¹ * q) q n) /
        (qPochhammer q q n * qPochhammer (a * b⁻¹ * q) q n)) :=
    funext fun n ↦ by rw [hd_sq n]; simp; ring
  have hf2 : (fun n ↦ (dualBigQLaguerreDMinusNorm q a b n) ^ 2) = fun n ↦
      (qPochhammerInf (a * q) q * qPochhammerInf (a * 0 * b⁻¹ * q) q /
        (qPochhammerInf (a * 0 * q ^ 2) q * qPochhammerInf (a * b⁻¹) q)) *
      (q ^ n * (qPochhammer (0 * q) q n * qPochhammer (b * q) q n) /
        (qPochhammer q q n * qPochhammer (a⁻¹ * b * q) q n)) :=
    funext fun n ↦ by rw [hdm_sq n]; simp; ring
  rw [hf1, hf2]
  refine ⟨((QCalculus.summable_jackson_qBeta_two_series_left (b := 0) (c := b)
      hq0 hq1 ha0 hb).congr fun n ↦ by simp).mul_left _,
    ((QCalculus.summable_jackson_qBeta_two_series_right (b := 0) (c := b)
      hq0 hq1 ha0 hb).congr fun n ↦ by simp).mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_mul_left]
  exact QCalculus.tsum_jackson_qBeta_two_series hq0 hq1 ha0 haq le_rfl (inv_pos.mpr hq0) hb

private lemma dbql_Wm_eq {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) (x y : ℕ) :
    (natPhi0 (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) x *
        natPhi0Minus (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) x) *
      (natPhi0Minus (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) y /
        natPhi0 (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) y) =
      (-1 : ℝ) ^ (x + y) * (q ^ (x * (x - 1) / 2) / qPochhammer q q x) *
        ((-a * b⁻¹) ^ y * qPochhammer (b * q) q y / qPochhammer (a * q) q y) := by
  have h := dbql_core hq0 hq1 ha0 haq hb
  obtain ⟨hBD, hBDm, _, _⟩ := dualBigQLaguerre_isNatContBDRates hq0 hq1 ha0 haq hb
  have hp_sq := fun z ↦ (dualBigQLaguerre_natPhi0_sq hq0 hq1 ha0 haq hb z).1
  have hm_sq := fun z ↦ (dualBigQLaguerre_natPhi0_sq hq0 hq1 ha0 haq hb z).2.1
  have h1 (z : ℕ) := (qPochhammer_pos (dbql_mul_q_lt_one haq hq0) hq0.le hq1.le z).ne'
  have h2 (z : ℕ) := (qPochhammer_pos (dbql_mul_q_lt_one h.hbq hq0) hq0.le hq1.le z).ne'
  have h3 (z : ℕ) := (qPochhammer_pos hq1 hq0.le hq1.le z).ne'
  have hprod_x : natPhi0 (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) x *
      natPhi0 (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) x =
      q ^ (x * (x - 1) / 2) / qPochhammer q q x := by
    refine (sq_eq_sq₀ (mul_pos (hBD.natPhi0_pos x) (hBDm.natPhi0_pos x)).le
      (div_pos (pow_pos hq0 _) (qPochhammer_pos hq1 hq0.le hq1.le x)).le).mp ?_
    rw [mul_pow, hp_sq x, ← natPhi0Minus_sq, hm_sq x]
    have hpow2 : (-a * b⁻¹) ^ x ≠ 0 := pow_ne_zero x h.neg_a_binv_pos.ne'
    have hpow3 : (-a⁻¹ * b) ^ x ≠ 0 := pow_ne_zero x (fun hz ↦ by
      apply h.neg_a_binv_pos.ne'; rw [show (-a * b⁻¹) = (-a⁻¹ * b)⁻¹ by
        field_simp [ha0.ne', hb.ne], hz, inv_zero])
    field_simp [h1 x, h2 x, h3 x, hpow2, hpow3]
    rw [← mul_pow, show -(a / b) * -(b / a) = 1 by field_simp [ha0.ne', hb.ne], one_pow, div_one]
  have hdiv_y : natPhi0 (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) y /
      natPhi0 (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) y =
      (-a * b⁻¹) ^ y * qPochhammer (b * q) q y / qPochhammer (a * q) q y := by
    refine (sq_eq_sq₀ (div_pos (hBDm.natPhi0_pos y) (hBD.natPhi0_pos y)).le
      (div_pos (mul_pos (pow_pos h.neg_a_binv_pos y)
        (qPochhammer_pos (dbql_mul_q_lt_one h.hbq hq0) hq0.le hq1.le y))
        (qPochhammer_pos (dbql_mul_q_lt_one haq hq0) hq0.le hq1.le y)).le).mp ?_
    rw [div_pow, ← natPhi0Minus_sq, hm_sq y, hp_sq y]
    have hpow2 : (-a * b⁻¹) ^ y ≠ 0 := pow_ne_zero y h.neg_a_binv_pos.ne'
    have hpow2' : (-(a / b)) ^ y ≠ 0 := by
      rw [show -(a / b) = -a * b⁻¹ by ring]; exact hpow2
    have hpow3 : (-a⁻¹ * b) ^ y ≠ 0 := pow_ne_zero y (fun hz ↦ by
      apply h.neg_a_binv_pos.ne'; rw [show (-a * b⁻¹) = (-a⁻¹ * b)⁻¹ by
        field_simp [ha0.ne', hb.ne], hz, inv_zero])
    have hinv_eq : (-(b / a)) ^ y = ((-(a / b)) ^ y)⁻¹ := by
      rw [← inv_pow]; congr 1; field_simp [ha0.ne', hb.ne]
    field_simp [h1 y, h2 y, h3 y, hpow2, hpow3, pow_ne_zero (y * (y - 1) / 2) hq0.ne']
    rw [hinv_eq]; field_simp [hpow2']
  simp only [natPhi0Minus_apply]; rw [← hprod_x, ← hdiv_y, pow_add]; ring

/-- Continuous-time dual big $q$-Laguerre initial-value problem and transition probability
(`\label{theo51}`, `main.tex:1432–1437`). -/
theorem dualBigQLaguerre_contBD_ivp {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) :
    let B := dualBigQLaguerreB q a b; let D := dualBigQLaguerreD q a b
    let Bminus := dualBigQLaguerreBMinus q a b; let Dminus := dualBigQLaguerreDMinus q a b
    let P := dualBigQLaguerreP q a b; let Pminus := dualBigQLaguerrePMinus q a b
    let E := dualBigQLaguerreE q a; let E' := dualBigQLaguerreEPrime q a b
    let d := dualBigQLaguerreDNorm q a b; let dminus := dualBigQLaguerreDMinusNorm q a b
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let K_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φhat 0 x * (φhat 0 y)⁻¹ *
        ∑' n, (Real.exp (-E n * t) * φhat n x * φhat n y +
          Real.exp (-E' n * t) * φhat_m n x * φhat_m n y)
    (∀ n, 0 < E' n ∧ E' n ≤ 2 * (q * (a - b))) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φhat 0 y) 2 →
      let c_n : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat 0 y)
      let c_m : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat 0 y)
      let P_ct : ℝ → ℕ → ℝ := fun t x ↦
        φhat 0 x * ∑' n, (c_n n * Real.exp (-E n * t) * φhat n x +
          c_m n * Real.exp (-E' n * t) * φhat_m n x)
      (∀ x, P_ct 0 x = p₀ x) ∧
      (∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ P_ct s x)
        (natMarkovStep (natContBDKernel B D) (P_ct t) x) t) ∧
      (∀ t ≥ 0, HasSum (P_ct t) (c_n 0)) ∧
      ((∀ y, 0 ≤ p₀ y) → ∀ t ≥ 0, ∀ x, 0 ≤ P_ct t x) ∧
      (∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (c_n 0 * natStationaryDist B D x))) ∧
      (IsNatProbDist p₀ → c_n 0 = 1 ∧ (∀ t ≥ 0, IsNatProbDist (P_ct t)) ∧
        ∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (natStationaryDist B D x)))) ∧
    (∀ x y, K_ct 0 x y = if x = y then 1 else 0) ∧
    (∀ t ≥ 0, IsNatColStochastic (K_ct t)) ∧
    (∀ t ≥ 0, ∀ x y, HasDerivAt (fun s ↦ K_ct s x y)
      (natMarkovStep (natContBDKernel B D) (fun z ↦ K_ct t z y) x) t) ∧
    (∀ x y, Tendsto (fun t ↦ K_ct t x y) atTop (𝓝 (natStationaryDist B D x))) := by
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd⟩ := dbql_setup hq0 hq1 ha0 haq hb
  obtain ⟨hd_s, hdm_s, hcomp⟩ := dualBigQLaguerre_dNorm_completeness hq0 hq1 ha0 haq hb
  have h := natTwoComponent_contBD_ivp hBD hBDm one_pos
    (dualBigQLaguerre_intertwine_prod q a b) (dualBigQLaguerre_intertwine_sum q a b)
    hP.1 hP.2.1 hP.2.2 hPm.2.1 hPm.2.2 hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.2.2.1
    hE.2.2.2.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hd_s hdm_s hcomp
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2.2.2.1] at h; exact h

/-- Unconditional finitely supported initial-law corollary of `dualBigQLaguerre_contBD_ivp`. -/
theorem dualBigQLaguerre_contBD_ivp_of_support_finite {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) {p₀ : ℕ → ℝ} (hp₀_prob : IsNatProbDist p₀)
    (hp₀_fin : (Function.support p₀).Finite) :
    let B := dualBigQLaguerreB q a b; let D := dualBigQLaguerreD q a b
    let Bminus := dualBigQLaguerreBMinus q a b; let Dminus := dualBigQLaguerreDMinus q a b
    let P := dualBigQLaguerreP q a b; let Pminus := dualBigQLaguerrePMinus q a b
    let E := dualBigQLaguerreE q a; let E' := dualBigQLaguerreEPrime q a b
    let d := dualBigQLaguerreDNorm q a b; let dminus := dualBigQLaguerreDMinusNorm q a b
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let c_n : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat 0 y)
    let c_m : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat 0 y)
    let P_ct : ℝ → ℕ → ℝ := fun t x ↦ φhat 0 x *
      ∑' n, (c_n n * Real.exp (-E n * t) * φhat n x + c_m n * Real.exp (-E' n * t) * φhat_m n x)
    c_n 0 = 1 ∧ (∀ x, P_ct 0 x = p₀ x) ∧
      (∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ P_ct s x)
        (natMarkovStep (natContBDKernel B D) (P_ct t) x) t) ∧
      (∀ t ≥ 0, IsNatProbDist (P_ct t)) ∧
      (∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (natStationaryDist B D x))) := by
  obtain ⟨hinit, hode, _, _, _, hprob⟩ :=
    (dualBigQLaguerre_contBD_ivp hq0 hq1 ha0 haq hb).2.1
      (memℓp_two_div_of_support_finite hp₀_fin)
  exact ⟨(hprob hp₀_prob).1, hinit, hode, (hprob hp₀_prob).2.1, (hprob hp₀_prob).2.2⟩

/-- Discrete-time dual big $q$-Laguerre initial-value problem and transition matrix for `0 < t_S`
and `t_S * (q * (a - b)) < 1` (`\label{theo52}`, `main.tex:1432–1437`). -/
theorem dualBigQLaguerre_discreteBD_ivp {q a b t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) (ht : 0 < t_S) (htM : t_S * (q * (a - b)) < 1) :
    let B := dualBigQLaguerreB q a b; let D := dualBigQLaguerreD q a b
    let Bminus := dualBigQLaguerreBMinus q a b; let Dminus := dualBigQLaguerreDMinus q a b
    let P := dualBigQLaguerreP q a b; let Pminus := dualBigQLaguerrePMinus q a b
    let E := dualBigQLaguerreE q a; let E' := dualBigQLaguerreEPrime q a b
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let d := dualBigQLaguerreDNorm q a b; let dminus := dualBigQLaguerreDMinusNorm q a b
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n; let κ_m : ℕ → ℝ := fun n ↦ 1 - t_S * E' n
    (κ 0 = 1 ∧ (∀ n, 1 ≤ n → |κ n| < 1) ∧ ∀ n, |κ_m n| < 1) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φhat 0 y) 2 →
      let c_n : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat 0 y)
      let c_m : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat 0 y)
      (∀ ℓ x, (natMarkovStep L)^[ℓ] p₀ x =
        φhat 0 x * ∑' n, (c_n n * (κ n) ^ ℓ * φhat n x + c_m n * (κ_m n) ^ ℓ * φhat_m n x)) ∧
      (∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop
        (𝓝 (c_n 0 * natStationaryDist B D x))) ∧
      (IsNatProbDist p₀ → c_n 0 = 1 ∧ (∀ ℓ, IsNatProbDist ((natMarkovStep L)^[ℓ] p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop
          (𝓝 (natStationaryDist B D x)))) ∧
    (∀ ℓ x y, natMarkovKernelPow L ℓ x y =
      φhat 0 x * (φhat 0 y)⁻¹ *
        ∑' n, ((κ n) ^ ℓ * φhat n x * φhat n y + (κ_m n) ^ ℓ * φhat_m n x * φhat_m n y)) ∧
    (∀ x y, Tendsto (fun ℓ ↦ natMarkovKernelPow L ℓ x y) atTop
      (𝓝 (natStationaryDist B D x))) := by
  obtain ⟨hBD, hBDm, hBle, _, hP, hPm, hE, hd⟩ := dbql_setup hq0 hq1 ha0 haq hb
  obtain ⟨hd_s, hdm_s, hcomp⟩ := dualBigQLaguerre_dNorm_completeness hq0 hq1 ha0 haq hb
  have h := natTwoComponent_discreteBD_ivp hBD hBDm one_pos
    (dualBigQLaguerre_intertwine_prod q a b) (dualBigQLaguerre_intertwine_sum q a b)
    hBle ht htM hP.1 hP.2.1 hP.2.2 hPm.2.1 hPm.2.2 hE.1 hE.2.1 hE.2.2.1
    hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hd_s hdm_s hcomp
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2.2.2.1] at h; exact h

/-- Unconditional finitely supported initial-law corollary of
`dualBigQLaguerre_discreteBD_ivp`. -/
theorem dualBigQLaguerre_discreteBD_ivp_of_support_finite {q a b t_S : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) (ht : 0 < t_S)
    (htM : t_S * (q * (a - b)) < 1) {p₀ : ℕ → ℝ} (hp₀_prob : IsNatProbDist p₀)
    (hp₀_fin : (Function.support p₀).Finite) :
    let B := dualBigQLaguerreB q a b; let D := dualBigQLaguerreD q a b
    let Bminus := dualBigQLaguerreBMinus q a b; let Dminus := dualBigQLaguerreDMinus q a b
    let P := dualBigQLaguerreP q a b; let Pminus := dualBigQLaguerrePMinus q a b
    let E := dualBigQLaguerreE q a; let E' := dualBigQLaguerreEPrime q a b
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let d := dualBigQLaguerreDNorm q a b; let dminus := dualBigQLaguerreDMinusNorm q a b
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n; let κ_m : ℕ → ℝ := fun n ↦ 1 - t_S * E' n
    let c_n : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat 0 y)
    let c_m : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat 0 y)
    c_n 0 = 1 ∧
      (∀ ℓ x, (natMarkovStep L)^[ℓ] p₀ x =
        φhat 0 x * ∑' n, (c_n n * (κ n) ^ ℓ * φhat n x + c_m n * (κ_m n) ^ ℓ * φhat_m n x)) ∧
      (∀ ℓ, IsNatProbDist ((natMarkovStep L)^[ℓ] p₀)) ∧
      (∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop
        (𝓝 (natStationaryDist B D x))) := by
  obtain ⟨hiter, _, hprob⟩ :=
    (dualBigQLaguerre_discreteBD_ivp hq0 hq1 ha0 haq hb ht htM).2.1
      (memℓp_two_div_of_support_finite hp₀_fin)
  exact ⟨(hprob hp₀_prob).1, hiter, (hprob hp₀_prob).2.1, (hprob hp₀_prob).2.2⟩

/-- Spectral representations of `\mathcal H`, `L_{BD}`, and `L` for dual big $q$-Laguerre in both
orthonormal `(\hat\phi, \hat\phi^{(-)})` and explicit `(P, P^{(-)})` forms. -/
theorem dualBigQLaguerre_spectral_representations {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) (t_S : ℝ) (x y : ℕ) :
    let B := dualBigQLaguerreB q a b; let D := dualBigQLaguerreD q a b
    let Bminus := dualBigQLaguerreBMinus q a b; let Dminus := dualBigQLaguerreDMinus q a b
    let E := dualBigQLaguerreE q a; let E' := dualBigQLaguerreEPrime q a b
    let P := dualBigQLaguerreP q a b; let Pminus := dualBigQLaguerrePMinus q a b
    let d := dualBigQLaguerreDNorm q a b; let dminus := dualBigQLaguerreDMinusNorm q a b
    let φhat : ℕ → ℕ → ℝ := fun n z ↦ d n * natPhi0 B D z * P n z
    let φhat_m : ℕ → ℕ → ℝ := fun n z ↦ dminus n * natPhi0Minus Bminus Dminus z * Pminus n z
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n; let κ_m : ℕ → ℝ := fun n ↦ 1 - t_S * E' n
    let W_m : ℕ → ℕ → ℝ := fun x y ↦
      (-1 : ℝ) ^ (x + y) * (q ^ (x * (x - 1) / 2) / qPochhammer q q x) *
        ((-a * b⁻¹) ^ y * qPochhammer (b * q) q y / qPochhammer (a * q) q y)
    (natSymHamiltonianEntry B D x y =
      (∑' n, E n * φhat n x * φhat n y) + (∑' n, E' n * φhat_m n x * φhat_m n y)) ∧
    (natContBDKernel B D x y =
      -φhat 0 x * ((∑' n, E n * φhat n x * φhat n y) +
        (∑' n, E' n * φhat_m n x * φhat_m n y)) * (φhat 0 y)⁻¹) ∧
    (natContBDKernel B D x y =
      -natStationaryDist B D x * (∑' n, E n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y) -
        W_m x y * ∑' n, E' n * (dminus n) ^ 2 * Pminus n x * Pminus n y) ∧
    (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y =
      φhat 0 x * ((∑' n, κ n * φhat n x * φhat n y) +
        (∑' n, κ_m n * φhat_m n x * φhat_m n y)) * (φhat 0 y)⁻¹) ∧
    (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y =
      natStationaryDist B D x * (∑' n, κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y) +
        W_m x y * ∑' n, κ_m n * (dminus n) ^ 2 * Pminus n x * Pminus n y) := by
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd⟩ := dbql_setup hq0 hq1 ha0 haq hb
  obtain ⟨hd_s, hdm_s, hcomp⟩ := dualBigQLaguerre_dNorm_completeness hq0 hq1 ha0 haq hb
  have h := natTwoComponent_spectral_representations hBD hBDm one_pos
    (dualBigQLaguerre_intertwine_prod q a b) (dualBigQLaguerre_intertwine_sum q a b)
    hP.1 hP.2.1 hP.2.2 hPm.2.1 hPm.2.2 hE.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hd_s hdm_s hcomp t_S x y
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2.2.2.1] at h
  rw [dbql_Wm_eq hq0 hq1 ha0 haq hb x y] at h; exact h

/-- Partner discrete-time dual big $q$-Laguerre system `(B^{(-)}, D^{(-)})` for `0 < t_S` and
`t_S * (q * (a - b)) < 1` (`\label{theo53}`, `main.tex:1438–1443`). -/
theorem dualBigQLaguerre_minus_discreteBD_ivp {q a b t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) (ht : 0 < t_S) (htM : t_S * (q * (a - b)) < 1) :
    let B := dualBigQLaguerreB q a b; let D := dualBigQLaguerreD q a b
    let Bminus := dualBigQLaguerreBMinus q a b; let Dminus := dualBigQLaguerreDMinus q a b
    let P := dualBigQLaguerreP q a b; let Pminus := dualBigQLaguerrePMinus q a b
    let E := dualBigQLaguerreEMinus q b; let E_plus' := dualBigQLaguerreEPlusPrime q a b
    let d := dualBigQLaguerreDNorm q a b; let dminus := dualBigQLaguerreDMinusNorm q a b
    let Lm := natDiscreteBDKernel (fun z ↦ t_S * Bminus z) (fun z ↦ t_S * Dminus z)
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let κ_m_main : ℕ → ℝ := fun n ↦ 1 - t_S * E n
    let κ_plus : ℕ → ℝ := fun n ↦ 1 - t_S * E_plus' n
    (κ_m_main 0 = 1 ∧ (∀ n, 1 ≤ n → |κ_m_main n| < 1) ∧ ∀ n, |κ_plus n| < 1) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φhat_m 0 y) 2 →
      let cbar : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat_m 0 y)
      let c_plus : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat_m 0 y)
      (∀ ℓ x, (natMarkovStep Lm)^[ℓ] p₀ x =
        φhat_m 0 x *
          ∑' n, (cbar n * (κ_m_main n) ^ ℓ * φhat_m n x +
            c_plus n * (κ_plus n) ^ ℓ * φhat n x)) ∧
      (∀ x, Tendsto (fun ℓ ↦ (natMarkovStep Lm)^[ℓ] p₀ x) atTop
        (𝓝 (cbar 0 * natStationaryDist Bminus Dminus x))) ∧
      (IsNatProbDist p₀ → cbar 0 = 1 ∧ (∀ ℓ, IsNatProbDist ((natMarkovStep Lm)^[ℓ] p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ (natMarkovStep Lm)^[ℓ] p₀ x) atTop
          (𝓝 (natStationaryDist Bminus Dminus x)))) ∧
    (∀ ℓ x y, natMarkovKernelPow Lm ℓ x y =
      φhat_m 0 x * (φhat_m 0 y)⁻¹ *
        ∑' n, ((κ_m_main n) ^ ℓ * φhat_m n x * φhat_m n y +
          (κ_plus n) ^ ℓ * φhat n x * φhat n y)) ∧
    (∀ x y, Lm x y =
      φhat_m 0 x * ((∑' n, κ_m_main n * φhat_m n x * φhat_m n y) +
        (∑' n, κ_plus n * φhat n x * φhat n y)) * (φhat_m 0 y)⁻¹) ∧
    (∀ x y, Tendsto (fun ℓ ↦ natMarkovKernelPow Lm ℓ x y) atTop
      (𝓝 (natStationaryDist Bminus Dminus x))) := by
  obtain ⟨hBD, hBDm, _, hBmle, hP, hPm, hE, hd⟩ := dbql_setup hq0 hq1 ha0 haq hb
  obtain ⟨hd_s, hdm_s, hcomp⟩ := dualBigQLaguerre_dNorm_completeness hq0 hq1 ha0 haq hb
  have h := natTwoComponent_minus_discreteBD_ivp hBD hBDm one_pos
    (dualBigQLaguerre_intertwine_prod q a b) (dualBigQLaguerre_intertwine_sum q a b)
    hBmle ht htM hP.2.1 hP.2.2 hPm.1 hPm.2.1 hPm.2.2 hE.2.2.2.1 hE.2.2.2.2.1
    hE.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
    hd.2.2.2.2.1 hd.2.2.2.2.2 hd_s hdm_s hcomp
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2.2.2.2] at h; exact h

/-- Continuous-time partner dual big $q$-Laguerre initial-value problem and transition kernel for
`(B^{(-)}, D^{(-)})`. -/
theorem dualBigQLaguerre_minus_contBD_ivp {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb : b < 0) :
    let B := dualBigQLaguerreB q a b; let D := dualBigQLaguerreD q a b
    let Bminus := dualBigQLaguerreBMinus q a b; let Dminus := dualBigQLaguerreDMinus q a b
    let P := dualBigQLaguerreP q a b; let Pminus := dualBigQLaguerrePMinus q a b
    let E := dualBigQLaguerreEMinus q b; let E_plus' := dualBigQLaguerreEPlusPrime q a b
    let d := dualBigQLaguerreDNorm q a b; let dminus := dualBigQLaguerreDMinusNorm q a b
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let Km_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φhat_m 0 x * (φhat_m 0 y)⁻¹ *
        ∑' n, (Real.exp (-E n * t) * φhat_m n x * φhat_m n y +
          Real.exp (-E_plus' n * t) * φhat n x * φhat n y)
    (∀ n, 0 < E_plus' n ∧ E_plus' n ≤ 2 * (1⁻¹ * (q * (a - b)))) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φhat_m 0 y) 2 →
      let cbar : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat_m 0 y)
      let c_plus : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat_m 0 y)
      let P_ct : ℝ → ℕ → ℝ := fun t x ↦
        φhat_m 0 x * ∑' n, (cbar n * Real.exp (-E n * t) * φhat_m n x +
          c_plus n * Real.exp (-E_plus' n * t) * φhat n x)
      (∀ x, P_ct 0 x = p₀ x) ∧
      (∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ P_ct s x)
        (natMarkovStep (natContBDKernel Bminus Dminus) (P_ct t) x) t) ∧
      (∀ t ≥ 0, HasSum (P_ct t) (cbar 0)) ∧
      ((∀ y, 0 ≤ p₀ y) → ∀ t ≥ 0, ∀ x, 0 ≤ P_ct t x) ∧
      (∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (cbar 0 * natStationaryDist Bminus Dminus x))) ∧
      (IsNatProbDist p₀ → cbar 0 = 1 ∧ (∀ t ≥ 0, IsNatProbDist (P_ct t)) ∧
        ∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (natStationaryDist Bminus Dminus x)))) ∧
    (∀ x y, Km_ct 0 x y = if x = y then 1 else 0) ∧
    (∀ t ≥ 0, IsNatColStochastic (Km_ct t)) ∧
    (∀ t ≥ 0, ∀ x y, HasDerivAt (fun s ↦ Km_ct s x y)
      (natMarkovStep (natContBDKernel Bminus Dminus) (fun z ↦ Km_ct t z y) x) t) ∧
    (∀ x y, Tendsto (fun t ↦ Km_ct t x y) atTop (𝓝 (natStationaryDist Bminus Dminus x))) := by
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd⟩ := dbql_setup hq0 hq1 ha0 haq hb
  obtain ⟨hd_s, hdm_s, hcomp⟩ := dualBigQLaguerre_dNorm_completeness hq0 hq1 ha0 haq hb
  have h := natTwoComponent_minus_contBD_ivp hBD hBDm one_pos
    (dualBigQLaguerre_intertwine_prod q a b) (dualBigQLaguerre_intertwine_sum q a b)
    hP.2.1 hP.2.2 hPm.1 hPm.2.1 hPm.2.2 hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.1
    hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hd_s hdm_s hcomp
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2.2.2.2] at h; exact h

/-- Concrete intended-domain witness for dual big $q$-Laguerre at `q = 1 / 2`, `a = 1`, `b = -1`,
`t_S = 1 / 2`: verifies admissibility, exact rational ground-state and polynomial values,
completeness, and discrete-time convergence to `natStationaryDist` from `\delta_0`. -/
theorem dualBigQLaguerre_witness :
    let q : ℝ := 1 / 2; let a : ℝ := 1; let b : ℝ := -1; let t_S : ℝ := 1 / 2
    let B := dualBigQLaguerreB q a b; let D := dualBigQLaguerreD q a b
    let Bminus := dualBigQLaguerreBMinus q a b; let Dminus := dualBigQLaguerreDMinus q a b
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    IsNatContBDRates B D ∧ IsNatContBDRates Bminus Dminus ∧
      (natPhi0 B D 1) ^ 2 = 2 / 3 ∧ (natPhi0Minus Bminus Dminus 1) ^ 2 = 6 ∧
      dualBigQLaguerreP q a b 1 1 = 0 ∧ dualBigQLaguerreP q a b 1 2 = -2 ∧
      (∑' n, (dualBigQLaguerreDNorm q a b n) ^ 2) +
        (∑' n, (dualBigQLaguerreDMinusNorm q a b n) ^ 2) = 1 ∧
      ∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] (fun z ↦ if z = 0 then (1 : ℝ) else 0) x)
        atTop (𝓝 (natStationaryDist B D x)) := by
  intro q a b t_S B D Bminus Dminus L
  have hfin : (Function.support (fun z ↦ if z = 0 then (1 : ℝ) else 0)).Finite :=
    (Set.finite_singleton 0).subset fun z hz ↦ by
      rw [Set.mem_singleton_iff]; by_contra hne
      exact hz (by simp [ite_eq_right_iff.mpr fun h ↦ (hne h).elim])
  have hBD := dualBigQLaguerre_isNatContBDRates (q := q) (a := a) (b := b)
    (by norm_num [q]) (by norm_num [q]) (by norm_num [a]) (by norm_num [q, a]) (by norm_num [b])
  have hphi := dualBigQLaguerre_natPhi0_sq (q := q) (a := a) (b := b)
    (by norm_num [q]) (by norm_num [q]) (by norm_num [a]) (by norm_num [q, a]) (by norm_num [b]) 1
  have hP11 : dualBigQLaguerreP q a b 1 1 = 0 := by
    dsimp [q, a, b]
    rw [dualBigQLaguerreP_apply, QCalculus.phi21_inv_pow_eq_sum_range (by norm_num),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [qPochhammer_zero, qPochhammer_one]; norm_num
  have hP12 : dualBigQLaguerreP q a b 1 2 = -2 := by
    dsimp [q, a, b]
    rw [dualBigQLaguerreP_apply, QCalculus.phi21_inv_pow_eq_sum_range (by norm_num),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [qPochhammer_zero, qPochhammer_one]; norm_num
  have hcomp := dualBigQLaguerre_dNorm_completeness (q := q) (a := a) (b := b)
    (by norm_num [q]) (by norm_num [q]) (by norm_num [a]) (by norm_num [q, a]) (by norm_num [b])
  have hivp := (dualBigQLaguerre_discreteBD_ivp_of_support_finite (q := q) (a := a) (b := b)
    (t_S := t_S) (by norm_num [q]) (by norm_num [q]) (by norm_num [a]) (by norm_num [q, a])
    (by norm_num [b]) (by norm_num [t_S]) (by norm_num [t_S, q, a, b])
    (isNatProbDist_ite 0) hfin).2.2.2
  refine ⟨hBD.1, hBD.2.1, ?_, ?_, hP11, hP12, hcomp.2.2, hivp⟩
  · have h1 := hphi.1; dsimp [B, D, q, a, b] at h1 ⊢
    rw [h1, qPochhammer_one, qPochhammer_one, qPochhammer_one]; norm_num
  · have h2 := hphi.2.1; dsimp [Bminus, Dminus, q, a, b] at h2 ⊢
    rw [h2, qPochhammer_one, qPochhammer_one, qPochhammer_one]; norm_num

/-- Concrete counterexample showing that the involution `a ↔ b` (`main.tex:1428–1429`) negates
the dual big $q$-Laguerre birth rate rather than sending `B` to `B^{(-)}`: at `q = 1 / 2`,
`a = 1`, `b = -1`, all standing Section 5.4 parameter conditions and `IsNatContBDRates` hold,
yet at `x = 0` the swapped birth rate equals `-(3 / 4) < 0 < 3 / 4 = B^{(-)}(0)`. -/
theorem dualBigQLaguerre_involution_counterexample :
    let q : ℝ := 1 / 2; let a : ℝ := 1; let b : ℝ := -1
    (0 < q ∧ q < 1 ∧ 0 < a ∧ a < q⁻¹ ∧ b < 0) ∧
      IsNatContBDRates (dualBigQLaguerreB q a b) (dualBigQLaguerreD q a b) ∧
      IsNatContBDRates (dualBigQLaguerreBMinus q a b) (dualBigQLaguerreDMinus q a b) ∧
      dualBigQLaguerreB q b a 0 = -(3 / 4) ∧
      dualBigQLaguerreBMinus q a b 0 = 3 / 4 ∧
      dualBigQLaguerreB q b a 0 < 0 ∧
      0 < dualBigQLaguerreBMinus q a b 0 ∧
      dualBigQLaguerreB q b a 0 ≠ dualBigQLaguerreBMinus q a b 0 := by
  intro q a b
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have ha0 : 0 < a := by norm_num [a]
  have haq : a < q⁻¹ := by norm_num [q, a]
  have hb0 : b < 0 := by norm_num [b]
  have hBD := dualBigQLaguerre_isNatContBDRates hq0 hq1 ha0 haq hb0
  have hBswap : dualBigQLaguerreB q b a 0 = -(3 / 4) := by
    simp only [dualBigQLaguerreB_apply, q, a, b]; norm_num
  have hBminus : dualBigQLaguerreBMinus q a b 0 = 3 / 4 := by
    simp only [dualBigQLaguerreBMinus_apply, q, a, b]; norm_num
  exact ⟨⟨hq0, hq1, ha0, haq, hb0⟩, hBD.1, hBD.2.1, hBswap, hBminus,
    by linarith, by linarith, by linarith⟩

end DualBigQLaguerre

end Papers.arxiv_2106_03284
