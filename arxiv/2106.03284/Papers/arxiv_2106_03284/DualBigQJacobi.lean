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
import PaperLib.Analysis.QCalculus.SixPhiFive

/-!
# The Dual Big $q$-Jacobi Two-Component Birth-and-Death Process

Formalization under standard Lean axioms of Section 5.3 (`dual big q-Jacobi`) of Ryu Sasaki,
*Exactly solvable discrete time birth and death processes*, `arXiv:2106.03284v1`
(`main.tex`, lines 1280–1376), on `ℕ` (`ℤ_{≥ 0}`):

1. **Rates, ground states, and intertwining (`0 < q < 1`, `0 < a, b < q⁻¹`, `c < 0`,
   `a * b ≠ q⁻¹`)**: birth/death rates `(B, D)` and `(B^{(-)}, D^{(-)})`, polynomials
   `dualBigQJacobiP` and `dualBigQJacobiPMinus`, normalizations `dualBigQJacobiDNorm` and
   `dualBigQJacobiDMinusNorm`, signed involution `(a, b, c) ↔ (c, a * b * c⁻¹, a)` (`α = 1`,
   `β = q * (a - c)`), uniform rate bounds `B(x) + D(x) ≤ q * (a - c)`, and ground-state masses
   via the confluent very-well-poised `${}_5\phi_5` summation `QCalculus.tsum_confluent_5phi5`.
2. **Orthogonality, completeness, and Theorems 5.1–5.4**: `\ell^2(\mathbb N)` membership, mutual
   and cross-orthogonality, three-term recurrence norm ratios, completeness
   `\sum_n d_n^2 + \sum_n (d_n^{(-)})^2 = 1` via Jackson's three-parameter `q`-beta two-series
   identity (`QCalculus.tsum_jackson_qBeta_two_series`), continuous-time and discrete-time initial
   value problems (`\label{theo51}`–`\label{theo53}`), spectral representations, and a concrete
   rational witness at `q = 1 / 2`, `a = 1 / 2`, `b = 1`,
   `c = -1`, `t_S = 1 / 2`.

## Main declarations

* `Papers.arxiv_2106_03284.dualBigQJacobiEta`, `Papers.arxiv_2106_03284.dualBigQJacobiB`,
  `Papers.arxiv_2106_03284.dualBigQJacobiD`, `Papers.arxiv_2106_03284.dualBigQJacobiBMinus`,
  `Papers.arxiv_2106_03284.dualBigQJacobiDMinus`, `Papers.arxiv_2106_03284.dualBigQJacobiE`,
  `Papers.arxiv_2106_03284.dualBigQJacobiEPrime`,
  `Papers.arxiv_2106_03284.dualBigQJacobiEMinus`,
  `Papers.arxiv_2106_03284.dualBigQJacobiEPlusPrime`,
  `Papers.arxiv_2106_03284.dualBigQJacobiP`, `Papers.arxiv_2106_03284.dualBigQJacobiPMinus`,
  `Papers.arxiv_2106_03284.dualBigQJacobiDNorm`,
  `Papers.arxiv_2106_03284.dualBigQJacobiDMinusNorm`.
* `Papers.arxiv_2106_03284.dualBigQJacobi_intertwine`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_isNatContBDRates`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_natPhi0_sq`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_tsum_natPhi0_sq`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_orthogonality`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_dNorm_completeness`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_contBD_ivp`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_contBD_ivp_of_support_finite`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_discreteBD_ivp`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_discreteBD_ivp_of_support_finite`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_spectral_representations`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_minus_discreteBD_ivp`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_minus_contBD_ivp`,
  `Papers.arxiv_2106_03284.dualBigQJacobi_witness`.

## Source correspondence

`main.tex`, Section 5.3 (`\label{dbqj}`, lines 1280–1376):
`\eqref{bqjpararange}`–`\eqref{pmpol}` (`lines 1298–1353`), `\eqref{bqjsym}` (`line 1357`), and
Theorem 5.1–5.4 counterparts (`lines 1364–1376`). As a parameter nondegeneracy / Lean
totalization guard for the literal rate formulas (`0 / 0 = 0` at `x = 0`), we also assume
`a * b ≠ q⁻¹` (`main.tex:1298` allows `a * b = q⁻¹`, whereas `a * b = 1` at `x = 0` is already
annihilated by `1 - q ^ 0 = 0` in `D(0)` and `D^{(-)}(0)`).

## Formalization Notes

1. `main.tex:1350` prints a stray comma `(bq,cq,;q)_n` inside `d_n^{(-)2}`.
2. Under the involution `(a, b, c) ↔ (c, a * b * c⁻¹, a)` (`main.tex:1357`), `\phi_0^2`,
   `\check P_n`, and `d_n^2` interchange with their `(-)` counterparts while `(B, D, \mathcal E,
   \mathcal E')` negate to `(-B^{(-)}, -D^{(-)}, -\mathcal E^{(-)}, -\mathcal E^{(+)\prime})`.
3. As in Theorems 5.1–5.4, expanding a general `p₀` requires
   `Memℓp (fun y ↦ p₀ y / \hat\phi_0(y)) 2`.
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset TauCeti
open scoped BigOperators ENNReal InnerProductSpace Topology lp

/-! ### 1. Definitions and involution symmetries -/

section Definitions

/-- Dual big $q$-Jacobi sinusoidal coordinate `\eta(x) = (q^{-x} - 1)(1 - a b q^{x + 1})`
(`\eqref{bqjpararange}`). -/
noncomputable def dualBigQJacobiEta (q a b : ℝ) (x : ℕ) : ℝ :=
  ((q ^ x)⁻¹ - 1) * (1 - a * b * q ^ (x + 1))
lemma dualBigQJacobiEta_def (q a b : ℝ) :
    dualBigQJacobiEta q a b = fun x ↦ ((q ^ x)⁻¹ - 1) * (1 - a * b * q ^ (x + 1)) := by rfl
@[simp, grind =] lemma dualBigQJacobiEta_apply (q a b : ℝ) (x : ℕ) :
    dualBigQJacobiEta q a b x = ((q ^ x)⁻¹ - 1) * (1 - a * b * q ^ (x + 1)) := by rfl

/-- Primary dual big $q$-Jacobi birth rate `B(x)` (`\eqref{dbqJB+}`). -/
noncomputable def dualBigQJacobiB (q a b c : ℝ) (x : ℕ) : ℝ :=
  -c * q ^ (x + 1) * (1 - a * q ^ (x + 1)) * (1 - a * b * q ^ (x + 1)) *
      (1 - a * b * c⁻¹ * q ^ (x + 1)) /
    ((1 - a * b * q ^ (2 * x + 1)) * (1 - a * b * q ^ (2 * x + 2)))
lemma dualBigQJacobiB_def (q a b c : ℝ) : dualBigQJacobiB q a b c = fun x ↦
    -c * q ^ (x + 1) * (1 - a * q ^ (x + 1)) * (1 - a * b * q ^ (x + 1)) *
        (1 - a * b * c⁻¹ * q ^ (x + 1)) /
      ((1 - a * b * q ^ (2 * x + 1)) * (1 - a * b * q ^ (2 * x + 2))) := by rfl
@[simp, grind =] lemma dualBigQJacobiB_apply (q a b c : ℝ) (x : ℕ) :
    dualBigQJacobiB q a b c x = -c * q ^ (x + 1) * (1 - a * q ^ (x + 1)) *
      (1 - a * b * q ^ (x + 1)) * (1 - a * b * c⁻¹ * q ^ (x + 1)) /
      ((1 - a * b * q ^ (2 * x + 1)) * (1 - a * b * q ^ (2 * x + 2))) := by rfl

/-- Primary dual big $q$-Jacobi death rate `D(x)` (`\eqref{dbqJD+}`). -/
noncomputable def dualBigQJacobiD (q a b c : ℝ) (x : ℕ) : ℝ :=
  a * q * (1 - q ^ x) * (1 - b * q ^ x) * (1 - c * q ^ x) /
    ((1 - a * b * q ^ (2 * x)) * (1 - a * b * q ^ (2 * x + 1)))
lemma dualBigQJacobiD_def (q a b c : ℝ) : dualBigQJacobiD q a b c = fun x ↦
    a * q * (1 - q ^ x) * (1 - b * q ^ x) * (1 - c * q ^ x) /
      ((1 - a * b * q ^ (2 * x)) * (1 - a * b * q ^ (2 * x + 1))) := by rfl
@[simp, grind =] lemma dualBigQJacobiD_apply (q a b c : ℝ) (x : ℕ) :
    dualBigQJacobiD q a b c x = a * q * (1 - q ^ x) * (1 - b * q ^ x) * (1 - c * q ^ x) /
      ((1 - a * b * q ^ (2 * x)) * (1 - a * b * q ^ (2 * x + 1))) := by rfl

/-- Partner dual big $q$-Jacobi birth rate `B^{(-)}(x)` (`\eqref{dbqJB-}`). -/
noncomputable def dualBigQJacobiBMinus (q a b c : ℝ) (x : ℕ) : ℝ :=
  a * q ^ (x + 1) * (1 - b * q ^ (x + 1)) * (1 - a * b * q ^ (x + 1)) *
      (1 - c * q ^ (x + 1)) /
    ((1 - a * b * q ^ (2 * x + 1)) * (1 - a * b * q ^ (2 * x + 2)))
lemma dualBigQJacobiBMinus_def (q a b c : ℝ) : dualBigQJacobiBMinus q a b c = fun x ↦
    a * q ^ (x + 1) * (1 - b * q ^ (x + 1)) * (1 - a * b * q ^ (x + 1)) *
        (1 - c * q ^ (x + 1)) /
      ((1 - a * b * q ^ (2 * x + 1)) * (1 - a * b * q ^ (2 * x + 2))) := by rfl
@[simp, grind =] lemma dualBigQJacobiBMinus_apply (q a b c : ℝ) (x : ℕ) :
    dualBigQJacobiBMinus q a b c x = a * q ^ (x + 1) * (1 - b * q ^ (x + 1)) *
      (1 - a * b * q ^ (x + 1)) * (1 - c * q ^ (x + 1)) /
      ((1 - a * b * q ^ (2 * x + 1)) * (1 - a * b * q ^ (2 * x + 2))) := by rfl

/-- Partner dual big $q$-Jacobi death rate `D^{(-)}(x)` (`\eqref{dbqJD-}`). -/
noncomputable def dualBigQJacobiDMinus (q a b c : ℝ) (x : ℕ) : ℝ :=
  -c * q * (1 - q ^ x) * (1 - a * q ^ x) * (1 - a * b * c⁻¹ * q ^ x) /
    ((1 - a * b * q ^ (2 * x)) * (1 - a * b * q ^ (2 * x + 1)))
lemma dualBigQJacobiDMinus_def (q a b c : ℝ) : dualBigQJacobiDMinus q a b c = fun x ↦
    -c * q * (1 - q ^ x) * (1 - a * q ^ x) * (1 - a * b * c⁻¹ * q ^ x) /
      ((1 - a * b * q ^ (2 * x)) * (1 - a * b * q ^ (2 * x + 1))) := by rfl
@[simp, grind =] lemma dualBigQJacobiDMinus_apply (q a b c : ℝ) (x : ℕ) :
    dualBigQJacobiDMinus q a b c x = -c * q * (1 - q ^ x) * (1 - a * q ^ x) *
      (1 - a * b * c⁻¹ * q ^ x) /
      ((1 - a * b * q ^ (2 * x)) * (1 - a * b * q ^ (2 * x + 1))) := by rfl

/-- Primary dual big $q$-Jacobi eigenvalue `\mathcal E(n) = a q (1 - q^n)`. -/
def dualBigQJacobiE (q a : ℝ) (n : ℕ) : ℝ := a * q * (1 - q ^ n)
lemma dualBigQJacobiE_def (q a : ℝ) : dualBigQJacobiE q a = fun n ↦ a * q * (1 - q ^ n) := by rfl
@[simp, grind =] lemma dualBigQJacobiE_apply (q a : ℝ) (n : ℕ) :
    dualBigQJacobiE q a n = a * q * (1 - q ^ n) := by rfl

/-- Partner dual big $q$-Jacobi eigenvalue `\mathcal E'(n) = q (a - c q^n)`. -/
def dualBigQJacobiEPrime (q a c : ℝ) (n : ℕ) : ℝ := q * (a - c * q ^ n)
lemma dualBigQJacobiEPrime_def (q a c : ℝ) :
    dualBigQJacobiEPrime q a c = fun n ↦ q * (a - c * q ^ n) := by rfl
@[simp, grind =] lemma dualBigQJacobiEPrime_apply (q a c : ℝ) (n : ℕ) :
    dualBigQJacobiEPrime q a c n = q * (a - c * q ^ n) := by rfl

/-- Partner-system main eigenvalue `\mathcal E^{(-)}(n) = -c q (1 - q^n)`. -/
def dualBigQJacobiEMinus (q c : ℝ) (n : ℕ) : ℝ := -c * q * (1 - q ^ n)
lemma dualBigQJacobiEMinus_def (q c : ℝ) :
    dualBigQJacobiEMinus q c = fun n ↦ -c * q * (1 - q ^ n) := by rfl
@[simp, grind =] lemma dualBigQJacobiEMinus_apply (q c : ℝ) (n : ℕ) :
    dualBigQJacobiEMinus q c n = -c * q * (1 - q ^ n) := by rfl

/-- Dual-partner eigenvalue `\mathcal E^{(+)\prime}(n) = q (-c + a q^n)`. -/
def dualBigQJacobiEPlusPrime (q a c : ℝ) (n : ℕ) : ℝ := q * (-c + a * q ^ n)
lemma dualBigQJacobiEPlusPrime_def (q a c : ℝ) :
    dualBigQJacobiEPlusPrime q a c = fun n ↦ q * (-c + a * q ^ n) := by rfl
@[simp, grind =] lemma dualBigQJacobiEPlusPrime_apply (q a c : ℝ) (n : ℕ) :
    dualBigQJacobiEPlusPrime q a c n = q * (-c + a * q ^ n) := by rfl

/-- Primary dual big $q$-Jacobi polynomial `\check P_n(x)` (`\eqref{Px+}`). -/
noncomputable def dualBigQJacobiP (q a b c : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi32 ((q ^ n)⁻¹) (a * b * q ^ (x + 1)) ((q ^ x)⁻¹) (a * q) (a * b * c⁻¹ * q) q
    (a * c⁻¹ * q ^ (n + 1))
lemma dualBigQJacobiP_def (q a b c : ℝ) : dualBigQJacobiP q a b c = fun n x ↦
    QCalculus.phi32 ((q ^ n)⁻¹) (a * b * q ^ (x + 1)) ((q ^ x)⁻¹) (a * q) (a * b * c⁻¹ * q) q
      (a * c⁻¹ * q ^ (n + 1)) := by rfl
@[simp, grind =] lemma dualBigQJacobiP_apply (q a b c : ℝ) (n x : ℕ) :
    dualBigQJacobiP q a b c n x =
      QCalculus.phi32 ((q ^ n)⁻¹) (a * b * q ^ (x + 1)) ((q ^ x)⁻¹) (a * q)
        (a * b * c⁻¹ * q) q (a * c⁻¹ * q ^ (n + 1)) := by rfl

/-- Partner dual big $q$-Jacobi polynomial `\check P_n^{(-)}(x)` (`\eqref{Px-}`). -/
noncomputable def dualBigQJacobiPMinus (q a b c : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi32 ((q ^ n)⁻¹) (a * b * q ^ (x + 1)) ((q ^ x)⁻¹) (b * q) (c * q) q
    (a⁻¹ * c * q ^ (n + 1))
lemma dualBigQJacobiPMinus_def (q a b c : ℝ) : dualBigQJacobiPMinus q a b c = fun n x ↦
    QCalculus.phi32 ((q ^ n)⁻¹) (a * b * q ^ (x + 1)) ((q ^ x)⁻¹) (b * q) (c * q) q
      (a⁻¹ * c * q ^ (n + 1)) := by rfl
@[simp, grind =] lemma dualBigQJacobiPMinus_apply (q a b c : ℝ) (n x : ℕ) :
    dualBigQJacobiPMinus q a b c n x =
      QCalculus.phi32 ((q ^ n)⁻¹) (a * b * q ^ (x + 1)) ((q ^ x)⁻¹) (b * q) (c * q) q
        (a⁻¹ * c * q ^ (n + 1)) := by rfl

/-- Primary dual big $q$-Jacobi normalization constant `d_n` (`main.tex:1344–1347`). -/
noncomputable def dualBigQJacobiDNorm (q a b c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (q ^ n * (qPochhammer (a * q) q n * qPochhammer (a * b * c⁻¹ * q) q n) /
      (qPochhammer q q n * qPochhammer (a * c⁻¹ * q) q n) *
    (qPochhammerInf (b * q) q * qPochhammerInf (c * q) q /
      (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a⁻¹ * c) q)))
lemma dualBigQJacobiDNorm_def (q a b c : ℝ) : dualBigQJacobiDNorm q a b c = fun n ↦
    Real.sqrt (q ^ n * (qPochhammer (a * q) q n * qPochhammer (a * b * c⁻¹ * q) q n) /
        (qPochhammer q q n * qPochhammer (a * c⁻¹ * q) q n) *
      (qPochhammerInf (b * q) q * qPochhammerInf (c * q) q /
        (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a⁻¹ * c) q))) := by rfl
@[simp, grind =] lemma dualBigQJacobiDNorm_apply (q a b c : ℝ) (n : ℕ) :
    dualBigQJacobiDNorm q a b c n =
      Real.sqrt (q ^ n * (qPochhammer (a * q) q n * qPochhammer (a * b * c⁻¹ * q) q n) /
          (qPochhammer q q n * qPochhammer (a * c⁻¹ * q) q n) *
        (qPochhammerInf (b * q) q * qPochhammerInf (c * q) q /
          (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a⁻¹ * c) q))) := by rfl

/-- Partner dual big $q$-Jacobi normalization constant `d_n^{(-)}` (`main.tex:1349–1352`). -/
noncomputable def dualBigQJacobiDMinusNorm (q a b c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (q ^ n * (qPochhammer (b * q) q n * qPochhammer (c * q) q n) /
      (qPochhammer q q n * qPochhammer (a⁻¹ * c * q) q n) *
    (qPochhammerInf (a * q) q * qPochhammerInf (a * b * c⁻¹ * q) q /
      (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a * c⁻¹) q)))
lemma dualBigQJacobiDMinusNorm_def (q a b c : ℝ) : dualBigQJacobiDMinusNorm q a b c = fun n ↦
    Real.sqrt (q ^ n * (qPochhammer (b * q) q n * qPochhammer (c * q) q n) /
        (qPochhammer q q n * qPochhammer (a⁻¹ * c * q) q n) *
      (qPochhammerInf (a * q) q * qPochhammerInf (a * b * c⁻¹ * q) q /
        (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a * c⁻¹) q))) := by rfl
@[simp, grind =] lemma dualBigQJacobiDMinusNorm_apply (q a b c : ℝ) (n : ℕ) :
    dualBigQJacobiDMinusNorm q a b c n =
      Real.sqrt (q ^ n * (qPochhammer (b * q) q n * qPochhammer (c * q) q n) /
          (qPochhammer q q n * qPochhammer (a⁻¹ * c * q) q n) *
        (qPochhammerInf (a * q) q * qPochhammerInf (a * b * c⁻¹ * q) q /
          (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a * c⁻¹) q))) := by rfl

private lemma phi32_swap_den (a₁ a₂ a₃ b₁ b₂ q z : ℝ) :
    QCalculus.phi32 a₁ a₂ a₃ b₁ b₂ q z = QCalculus.phi32 a₁ a₂ a₃ b₂ b₁ q z := by
  rw [QCalculus.phi32_eq_tsum, QCalculus.phi32_eq_tsum]
  exact tsum_congr fun k ↦ by ring

lemma dualBigQJacobiBMinus_eq (q a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    dualBigQJacobiBMinus q a b c = fun x ↦ -dualBigQJacobiB q c (a * b * c⁻¹) a x := by
  ext x; simp only [dualBigQJacobiBMinus_apply, dualBigQJacobiB_apply]
  by_cases ha : a = 0
  · simp [ha]
  · rw [show c * (a * b * c⁻¹) * a⁻¹ = b by field_simp [ha, hc],
      show c * (a * b * c⁻¹) = a * b by field_simp [hc]]; ring

lemma dualBigQJacobiDMinus_eq (q a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    dualBigQJacobiDMinus q a b c = fun x ↦ -dualBigQJacobiD q c (a * b * c⁻¹) a x := by
  ext x; simp only [dualBigQJacobiDMinus_apply, dualBigQJacobiD_apply]
  field_simp [hc]

lemma dualBigQJacobiPMinus_eq (q b : ℝ) {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    dualBigQJacobiPMinus q a b c = dualBigQJacobiP q c (a * b * c⁻¹) a := by
  ext n x; simp only [dualBigQJacobiPMinus_apply, dualBigQJacobiP_apply]
  rw [phi32_swap_den]
  have h1 : c * (a * b * c⁻¹) * a⁻¹ * q = b * q := by field_simp [ha, hc]
  have h2 : c * (a * b * c⁻¹) = a * b := by field_simp [hc]
  have h3 : c * a⁻¹ * q ^ (n + 1) = a⁻¹ * c * q ^ (n + 1) := by ring
  rw [h1, h2, h3]

lemma dualBigQJacobiDMinusNorm_eq (q b : ℝ) {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    dualBigQJacobiDMinusNorm q a b c = dualBigQJacobiDNorm q c (a * b * c⁻¹) a := by
  ext n; simp only [dualBigQJacobiDMinusNorm_apply, dualBigQJacobiDNorm_apply]
  have h1 : c * (a * b * c⁻¹) * a⁻¹ * q = b * q := by field_simp [ha, hc]
  have h2 : c * (a * b * c⁻¹) = a * b := by field_simp [hc]
  have h3 : c * a⁻¹ * q = a⁻¹ * c * q := by ring
  have h4 : c⁻¹ * a = a * c⁻¹ := by ring
  rw [h1, h2, h3, h4, mul_comm (qPochhammer (c * q) q n) (qPochhammer (b * q) q n),
    mul_comm (qPochhammerInf (a * b * c⁻¹ * q) q) (qPochhammerInf (a * q) q)]

private lemma dualBigQJacobi_intertwine_prod (q a b c : ℝ) (x : ℕ) :
    dualBigQJacobiB q a b c x * dualBigQJacobiD q a b c (x + 1) =
      1 ^ 2 * (dualBigQJacobiBMinus q a b c x * dualBigQJacobiDMinus q a b c (x + 1)) := by
  simp only [dualBigQJacobiB_apply, dualBigQJacobiD_apply, dualBigQJacobiBMinus_apply,
    dualBigQJacobiDMinus_apply]
  ring

private lemma dbqj_one_sub_ab_pow_pos {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (habq2 : a * b * q ^ 2 < 1) {k : ℕ} (hk : 2 ≤ k) : 0 < 1 - a * b * q ^ k := by
  rcases le_or_gt (a * b) 0 with hab | hab
  · linarith [mul_nonpos_of_nonpos_of_nonneg hab (pow_nonneg hq0.le k)]
  · exact sub_pos.mpr ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hk)
      hab.le).trans_lt habq2)

private lemma dbqj_one_sub_ab_pow_ne_zero {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (habq2 : a * b * q ^ 2 < 1) (hab_qinv : a * b ≠ q⁻¹) {k : ℕ} (hk : 1 ≤ k) :
    1 - a * b * q ^ k ≠ 0 := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · rw [pow_one]; exact fun h ↦ hab_qinv (eq_inv_of_mul_eq_one_left (by linarith))
  · exact (dbqj_one_sub_ab_pow_pos hq0 hq1 habq2 hk2).ne'

private lemma dualBigQJacobi_intertwine_sum {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc0 : c ≠ 0) (habq2 : a * b * q ^ 2 < 1) (hab_qinv : a * b ≠ q⁻¹) (x : ℕ) :
    dualBigQJacobiB q a b c x + dualBigQJacobiD q a b c x +
        1 * (dualBigQJacobiBMinus q a b c x + dualBigQJacobiDMinus q a b c x) =
      q * (a - c) := by
  simp only [dualBigQJacobiB_apply, dualBigQJacobiD_apply, dualBigQJacobiBMinus_apply,
    dualBigQJacobiDMinus_apply, one_mul]
  have hd1 := dbqj_one_sub_ab_pow_ne_zero hq0 hq1 habq2 hab_qinv (k := 2 * x + 1) (by omega)
  have hd2 := dbqj_one_sub_ab_pow_ne_zero hq0 hq1 habq2 hab_qinv (k := 2 * x + 2) (by omega)
  rcases x with _ | k
  · simp only [mul_zero, zero_add, pow_one] at hd1 hd2
    simp only [pow_zero, sub_self, mul_zero, zero_mul, zero_div, add_zero, zero_add, pow_one]
    rw [← add_div, div_eq_iff (mul_ne_zero hd1 hd2)]; field_simp [hc0]; ring
  · have hd0 := dbqj_one_sub_ab_pow_ne_zero hq0 hq1 habq2 hab_qinv (k := 2 * (k + 1)) (by omega)
    have hp1 : q ^ (2 * (k + 1)) = (q ^ (k + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
    have hp2 : q ^ (2 * (k + 1) + 1) = (q ^ (k + 1)) ^ 2 * q := by rw [pow_succ, hp1]
    have hp3 : q ^ (2 * (k + 1) + 2) = (q ^ (k + 1)) ^ 2 * q ^ 2 := by
      rw [show 2 * (k + 1) + 2 = 2 * (k + 1) + 1 + 1 by omega, pow_succ, hp2]; ring
    have hp4 : q ^ (k + 1 + 1) = q ^ (k + 1) * q := pow_succ q (k + 1)
    simp only [hp1, hp2, hp3, hp4] at hd0 hd1 hd2 ⊢
    generalize q ^ (k + 1) = u at hd0 hd1 hd2 ⊢
    have hD12 := mul_ne_zero hd1 hd2; have hD01 := mul_ne_zero hd0 hd1
    rw [add_add_add_comm, ← add_div, ← add_div, div_add_div _ _ hD12 hD01,
      div_eq_iff (mul_ne_zero hD12 hD01)]
    field_simp [hc0]; ring

/-- Two-component Jacobi intertwining (`\alpha = 1`, `\beta = q (a - c)`) for dual big $q$-Jacobi:
`B(x) D(x + 1) = B^{(-)}(x) D^{(-)}(x + 1)` and
`B(x) + D(x) + B^{(-)}(x) + D^{(-)}(x) = q (a - c)`. -/
theorem dualBigQJacobi_intertwine {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc0 : c ≠ 0)
    (habq2 : a * b * q ^ 2 < 1) (hab_qinv : a * b ≠ q⁻¹) (x : ℕ) :
    dualBigQJacobiB q a b c x * dualBigQJacobiD q a b c (x + 1) =
        1 ^ 2 * (dualBigQJacobiBMinus q a b c x * dualBigQJacobiDMinus q a b c (x + 1)) ∧
      dualBigQJacobiB q a b c x + dualBigQJacobiD q a b c x +
        1 * (dualBigQJacobiBMinus q a b c x + dualBigQJacobiDMinus q a b c x) = q * (a - c) :=
  ⟨dualBigQJacobi_intertwine_prod q a b c x,
    dualBigQJacobi_intertwine_sum hq0 hq1 hc0 habq2 hab_qinv x⟩

end Definitions

/-! ### 2. Signed involution-invariant dual big $q$-Jacobi spectral core -/

section GeneralizedCore

private lemma dbqj_mul_q_lt_one {u q : ℝ} (hu : u < q⁻¹) (hq0 : 0 < q) : u * q < 1 :=
  (mul_lt_mul_of_pos_right hu hq0).trans_eq (inv_mul_cancel₀ hq0.ne')

private lemma dbqj_one_sub_mul_pow_succ_pos {u q : ℝ} (hu : u < q⁻¹) (hq0 : 0 < q) (hq1 : q < 1)
    (x : ℕ) : 0 < 1 - u * q ^ (x + 1) := by
  rcases le_or_gt u 0 with hu0 | hu0
  · linarith [mul_nonpos_of_nonpos_of_nonneg hu0 (pow_nonneg hq0.le (x + 1))]
  · have h2 : u * q ^ (x + 1) ≤ u * q := by
      rw [pow_succ', ← mul_assoc]
      exact mul_le_of_le_one_right (mul_pos hu0 hq0).le (pow_le_one₀ hq0.le hq1.le)
    linarith [dbqj_mul_q_lt_one hu hq0]

private lemma dbqj_qPochhammerInf_pos_of_lt_one {u q : ℝ} (hu : u < 1) (hq0 : 0 < q)
    (hq1 : q < 1) : 0 < qPochhammerInf u q := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hne : qPochhammerInf u q ≠ 0 := qPochhammerInf_ne_zero hq fun k _ ↦ by
    rcases le_or_gt u 0 with hu0 | hu0
    · linarith [mul_nonpos_of_nonpos_of_nonneg hu0 (pow_nonneg hq0.le k)]
    · linarith [mul_le_of_le_one_right hu0.le (pow_le_one₀ hq0.le hq1.le : q ^ k ≤ 1)]
  exact lt_of_le_of_ne (ge_of_tendsto (tendsto_qPochhammer hq u)
    (Filter.Eventually.of_forall fun m ↦ (qPochhammer_pos hu hq0.le hq1.le m).le)) hne.symm

private lemma dbqj_tri_succ (x : ℕ) : (x + 1) * x / 2 = x * (x - 1) / 2 + x := by
  rcases x with _ | k <;> [simp; rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) =
    (k + 1) * k + 2 * (k + 1) by ring, Nat.add_mul_div_left _ _ two_pos]]

private lemma dbqj_summable_pow_mul_pow_tri {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 ≤ r) :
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
        simpa [Function.comp_def, add_comm] using pow_le_pow_left₀
          (mul_nonneg hr (pow_nonneg hq0.le K)) (hK K le_rfl).le (n + (2 * K + 1))

private structure DBQJCore (s q a b c : ℝ) : Prop where
  hq0 : 0 < q
  hq1 : q < 1
  ha0 : a ≠ 0
  hb0 : b ≠ 0
  hc0 : c ≠ 0
  haq : a < q⁻¹
  hbq : b < q⁻¹
  hcq : c < q⁻¹
  habcq : a * b * c⁻¹ < q⁻¹
  habq2 : a * b * q ^ 2 < 1
  hab_qinv : a * b ≠ q⁻¹
  hs : s = 1 ∨ s = -1
  hsa : 0 < s * a
  hsc : s * c < 0

private lemma DBQJCore.inv {s q a b c : ℝ} (h : DBQJCore s q a b c) :
    DBQJCore (-s) q c (a * b * c⁻¹) a where
  hq0 := h.hq0; hq1 := h.hq1; ha0 := h.hc0
  hb0 := mul_ne_zero (mul_ne_zero h.ha0 h.hb0) (inv_ne_zero h.hc0)
  hc0 := h.ha0; haq := h.hcq; hbq := h.habcq; hcq := h.haq
  habcq := by rw [show c * (a * b * c⁻¹) * a⁻¹ = b by field_simp [h.ha0, h.hc0]]; exact h.hbq
  habq2 := by
    rw [show c * (a * b * c⁻¹) * q ^ 2 = a * b * q ^ 2 by field_simp [h.hc0]]; exact h.habq2
  hab_qinv := by rw [show c * (a * b * c⁻¹) = a * b by field_simp [h.hc0]]; exact h.hab_qinv
  hs := h.hs.elim (fun h1 ↦ Or.inr (by simp [h1])) (fun h1 ↦ Or.inl (by simp [h1]))
  hsa := by rw [neg_mul]; exact neg_pos.mpr h.hsc
  hsc := by rw [neg_mul]; exact neg_lt_zero.mpr h.hsa

private lemma DBQJCore.ac_neg {s q a b c : ℝ} (h : DBQJCore s q a b c) : a * c < 0 := by
  have hmul := mul_neg_of_pos_of_neg h.hsa h.hsc
  rcases h.hs with rfl | rfl <;> linarith

private lemma DBQJCore.neg_a_cinv_pos {s q a b c : ℝ} (h : DBQJCore s q a b c) :
    0 < -a * c⁻¹ := by
  have hdiv := div_neg_of_neg_of_pos h.ac_neg (sq_pos_of_ne_zero h.hc0)
  rw [show a * c / c ^ 2 = a * c⁻¹ by field_simp [h.hc0]] at hdiv; linarith

private lemma DBQJCore.a_cinv_neg {s q a b c : ℝ} (h : DBQJCore s q a b c) : a * c⁻¹ < 0 := by
  linarith [h.neg_a_cinv_pos]

private lemma DBQJCore.ainv_c_neg {s q a b c : ℝ} (h : DBQJCore s q a b c) : a⁻¹ * c < 0 := by
  have hinv := inv_pos.mpr h.neg_a_cinv_pos
  rw [show (-a * c⁻¹)⁻¹ = -(a⁻¹ * c) by field_simp [h.ha0, h.hc0]] at hinv; linarith

private lemma DBQJCore.s_ne {s q a b c : ℝ} (h : DBQJCore s q a b c) : s ≠ 0 :=
  h.hs.elim (fun h1 ↦ by simp [h1]) (fun h1 ↦ by simp [h1])

private lemma DBQJCore.isNatContBDRates {s q a b c : ℝ} (h : DBQJCore s q a b c) :
    IsNatContBDRates (fun x ↦ s * dualBigQJacobiB q a b c x)
      (fun x ↦ s * dualBigQJacobiD q a b c x) := by
  refine isNatContBDRates_iff.mpr ⟨by simp, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [dualBigQJacobiB_apply]
    have h1 := dbqj_one_sub_mul_pow_succ_pos h.haq h.hq0 h.hq1 x
    have h2 := dbqj_one_sub_mul_pow_succ_pos h.habcq h.hq0 h.hq1 x
    have hsc : 0 < -(s * c) := neg_pos.mpr h.hsc
    rcases x with _ | k
    · have hne := dbqj_one_sub_ab_pow_ne_zero h.hq0 h.hq1 h.habq2 h.hab_qinv (k := 1) le_rfl
      have hpos2 := dbqj_one_sub_ab_pow_pos h.hq0 h.hq1 h.habq2 (k := 2) le_rfl
      rw [pow_one] at hne; simp only [mul_zero, zero_add, pow_one]
      rw [show s * (-c * q * (1 - a * q) * (1 - a * b * q) * (1 - a * b * c⁻¹ * q) /
          ((1 - a * b * q) * (1 - a * b * q ^ 2))) =
          ((1 - a * b * q) * (-(s * c) * q * (1 - a * q) * (1 - a * b * c⁻¹ * q))) /
          ((1 - a * b * q) * (1 - a * b * q ^ 2)) by ring, mul_div_mul_left _ _ hne]
      exact div_pos (mul_pos (mul_pos (mul_pos hsc h.hq0)
        (by simpa only [zero_add, pow_one] using h1))
        (by simpa only [zero_add, pow_one] using h2)) hpos2
    · have hp1 := dbqj_one_sub_ab_pow_pos h.hq0 h.hq1 h.habq2 (k := k + 1 + 1) (by omega)
      have hp2 := dbqj_one_sub_ab_pow_pos h.hq0 h.hq1 h.habq2 (k := 2 * (k + 1) + 1) (by omega)
      have hp3 := dbqj_one_sub_ab_pow_pos h.hq0 h.hq1 h.habq2 (k := 2 * (k + 1) + 2) (by omega)
      rw [show s * (-c * q ^ (k + 1 + 1) * (1 - a * q ^ (k + 1 + 1)) *
          (1 - a * b * q ^ (k + 1 + 1)) * (1 - a * b * c⁻¹ * q ^ (k + 1 + 1)) /
          ((1 - a * b * q ^ (2 * (k + 1) + 1)) * (1 - a * b * q ^ (2 * (k + 1) + 2)))) =
          -(s * c) * q ^ (k + 1 + 1) * (1 - a * q ^ (k + 1 + 1)) *
            (1 - a * b * q ^ (k + 1 + 1)) * (1 - a * b * c⁻¹ * q ^ (k + 1 + 1)) /
            ((1 - a * b * q ^ (2 * (k + 1) + 1)) * (1 - a * b * q ^ (2 * (k + 1) + 2))) by ring]
      exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos hsc (pow_pos h.hq0 _)) h1) hp1) h2)
        (mul_pos hp2 hp3)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx
    simp only [dualBigQJacobiD_apply]
    have hq_pos : 0 < 1 - q ^ (k + 1) :=
      sub_pos.mpr (pow_lt_one₀ h.hq0.le h.hq1 (Nat.succ_ne_zero k))
    have hb_pos := dbqj_one_sub_mul_pow_succ_pos h.hbq h.hq0 h.hq1 k
    have hc_pos := dbqj_one_sub_mul_pow_succ_pos h.hcq h.hq0 h.hq1 k
    have hd0 := dbqj_one_sub_ab_pow_pos h.hq0 h.hq1 h.habq2 (k := 2 * (k + 1)) (by omega)
    have hd1 := dbqj_one_sub_ab_pow_pos h.hq0 h.hq1 h.habq2 (k := 2 * (k + 1) + 1) (by omega)
    rw [show s * (a * q * (1 - q ^ (k + 1)) * (1 - b * q ^ (k + 1)) * (1 - c * q ^ (k + 1)) /
        ((1 - a * b * q ^ (2 * (k + 1))) * (1 - a * b * q ^ (2 * (k + 1) + 1)))) =
        (s * a) * q * (1 - q ^ (k + 1)) * (1 - b * q ^ (k + 1)) * (1 - c * q ^ (k + 1)) /
          ((1 - a * b * q ^ (2 * (k + 1))) * (1 - a * b * q ^ (2 * (k + 1) + 1))) by ring]
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos h.hsa h.hq0) hq_pos) hb_pos) hc_pos)
      (mul_pos hd0 hd1)

private lemma DBQJCore.natPhi0_sq {s q a b c : ℝ} (h : DBQJCore s q a b c) (x : ℕ) :
    (natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
        (fun z ↦ s * dualBigQJacobiD q a b c z) x) ^ 2 =
      (q ^ (x * (x - 1) / 2) / (-a * c⁻¹) ^ x) *
        (qPochhammer (a * b * c⁻¹ * q) q x / qPochhammer (c * q) q x) *
        ((1 - a * b * q ^ (2 * x + 1)) / (1 - a * b * q ^ (x + 1))) *
        (qPochhammer (a * q) q x * qPochhammer (a * b * q ^ 2) q x /
          (qPochhammer q q x * qPochhammer (b * q) q x)) := by
  rw [h.isNatContBDRates.natPhi0_sq x]
  induction x with
  | zero =>
    have hne := dbqj_one_sub_ab_pow_ne_zero h.hq0 h.hq1 h.habq2 h.hab_qinv (k := 1) le_rfl
    rw [pow_one] at hne; simp [div_self hne]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, dualBigQJacobiB_apply, dualBigQJacobiD_apply,
      qPochhammer_succ (a * b * c⁻¹ * q) q k, qPochhammer_succ (c * q) q k,
      qPochhammer_succ (a * q) q k, qPochhammer_succ (a * b * q ^ 2) q k,
      qPochhammer_succ q q k, qPochhammer_succ (b * q) q k, Nat.add_sub_cancel,
      dbqj_tri_succ k, pow_add q (k * (k - 1) / 2) k, pow_succ (-a * c⁻¹) k]
    have hne (m : ℕ) (hm : 1 ≤ m) :=
      dbqj_one_sub_ab_pow_ne_zero h.hq0 h.hq1 h.habq2 h.hab_qinv hm
    have hq_k := (qPochhammer_pos h.hq1 h.hq0.le h.hq1.le k).ne'
    have hcq_k := (qPochhammer_pos (dbqj_mul_q_lt_one h.hcq h.hq0) h.hq0.le h.hq1.le k).ne'
    have hbq_k := (qPochhammer_pos (dbqj_mul_q_lt_one h.hbq h.hq0) h.hq0.le h.hq1.le k).ne'
    have h1q : 1 - q * q ^ k ≠ 0 := by
      rw [← pow_succ']; exact (sub_pos.mpr (pow_lt_one₀ h.hq0.le h.hq1 (Nat.succ_ne_zero k))).ne'
    have h1bq : 1 - b * q * q ^ k ≠ 0 := by
      rw [show 1 - b * q * q ^ k = 1 - b * q ^ (k + 1) by rw [pow_succ']; ring]
      exact (dbqj_one_sub_mul_pow_succ_pos h.hbq h.hq0 h.hq1 k).ne'
    have h1cq : 1 - c * q * q ^ k ≠ 0 := by
      rw [show 1 - c * q * q ^ k = 1 - c * q ^ (k + 1) by rw [pow_succ']; ring]
      exact (dbqj_one_sub_mul_pow_succ_pos h.hcq h.hq0 h.hq1 k).ne'
    have hpow : q ^ (k + 1) = q * q ^ k := pow_succ' q k
    have hpow2 : a * b * q ^ 2 * q ^ k = a * b * q ^ (k + 2) := by
      rw [show k + 2 = 2 + k by omega, pow_add]; ring
    rw [hpow2, show a * b * c⁻¹ * q * q ^ k = a * b * c⁻¹ * q ^ (k + 1) by rw [hpow]; ring,
      show a * q * q ^ k = a * q ^ (k + 1) by rw [hpow]; ring,
      show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) = 2 * k + 2 by omega,
      show k + 1 + 1 = k + 2 by omega,
      show 1 - c * q ^ (k + 1) = 1 - c * q * q ^ k by rw [hpow]; ring,
      show 1 - q ^ (k + 1) = 1 - q * q ^ k by rw [hpow],
      show 1 - b * q ^ (k + 1) = 1 - b * q * q ^ k by rw [hpow]; ring]
    field_simp [h.hq0.ne', h.ha0, h.hc0, h.s_ne, hne (k + 1) (by omega),
      hne (2 * k + 1) (by omega), hne (2 * k + 2) (by omega), hne (2 * k + 3) (by omega),
      hne (k + 2) (by omega), hq_k, hcq_k, hbq_k, h1q, h1bq, h1cq, pow_ne_zero k h.hq0.ne']
    ring

private lemma DBQJCore.tsum_natPhi0_sq {s q a b c : ℝ} (h : DBQJCore s q a b c) :
    ∑' x, (natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
        (fun z ↦ s * dualBigQJacobiD q a b c z) x) ^ 2 =
      qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a⁻¹ * c) q /
        (qPochhammerInf (b * q) q * qPochhammerInf (c * q) q) := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg h.hq0.le]; exact h.hq1
  have hd : 1 - a * b * q ≠ 0 := by
    simpa [pow_one] using
      dbqj_one_sub_ab_pow_ne_zero h.hq0 h.hq1 h.habq2 h.hab_qinv (k := 1) le_rfl
  have h5 := QCalculus.tsum_confluent_5phi5 (d := a * b * q) (ρ₁ := a * q)
    (ρ₂ := a * b * c⁻¹ * q) (q := q) hd hq (mul_ne_zero h.ha0 h.hq0.ne')
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h.ha0 h.hb0) (inv_ne_zero h.hc0)) h.hq0.ne')
    (by rw [show a * b * q * q = a * b * q ^ 2 by ring]
        exact (dbqj_qPochhammerInf_pos_of_lt_one h.habq2 h.hq0 h.hq1).ne')
    (by rw [show a * b * q * q / (a * q) = b * q by field_simp [h.ha0, h.hq0.ne']]
        exact (dbqj_qPochhammerInf_pos_of_lt_one (dbqj_mul_q_lt_one h.hbq h.hq0) h.hq0 h.hq1).ne')
    (by rw [show a * b * q * q / (a * b * c⁻¹ * q) = c * q by
          field_simp [h.ha0, h.hb0, h.hc0, h.hq0.ne']]
        exact (dbqj_qPochhammerInf_pos_of_lt_one (dbqj_mul_q_lt_one h.hcq h.hq0) h.hq0 h.hq1).ne')
  have h1 : a * b * q * q = a * b * q ^ 2 := by ring
  have h2 : a * b * q * q / (a * q * (a * b * c⁻¹ * q)) = a⁻¹ * c := by
    field_simp [h.ha0, h.hb0, h.hc0, h.hq0.ne']
  have h3 : a * b * q * q / (a * q) = b * q := by field_simp [h.ha0, h.hq0.ne']
  have h4 : a * b * q * q / (a * b * c⁻¹ * q) = c * q := by
    field_simp [h.ha0, h.hb0, h.hc0, h.hq0.ne']
  rw [h2, h3, h4, h1] at h5; rw [← h5]
  refine tsum_congr fun x ↦ ?_
  rw [h.natPhi0_sq x, Nat.choose_two_right]
  have hp1 : qPochhammer (a * b * q) q x * (1 - a * b * q ^ (x + 1)) =
      (1 - a * b * q) * qPochhammer (a * b * q ^ 2) q x := by
    have hs1 := TauCeti.qPochhammer_succ_left (a * b * q) q x
    have hs2 := TauCeti.qPochhammer_succ (a * b * q) q x
    rw [show a * b * q * q = a * b * q ^ 2 by ring] at hs1
    rw [show a * b * q * q ^ x = a * b * q ^ (x + 1) by rw [pow_succ']; ring] at hs2
    linarith
  have h1x : a * b * q * q ^ (2 * x) = a * b * q ^ (2 * x + 1) := by rw [pow_succ']; ring
  have hpow : (-1 : ℝ) ^ x * (a⁻¹ * c) ^ x = ((-a * c⁻¹) ^ x)⁻¹ := by
    rw [← mul_pow, ← inv_pow]; congr 1; field_simp [h.ha0, h.hc0]
  have hne_abx :=
    dbqj_one_sub_ab_pow_ne_zero h.hq0 h.hq1 h.habq2 h.hab_qinv (k := x + 1) (by omega)
  rw [h1x]
  have hmul : qPochhammer (a * b * q) q x / (1 - a * b * q) =
      qPochhammer (a * b * q ^ 2) q x / (1 - a * b * q ^ (x + 1)) := by
    field_simp [hd, hne_abx]; linear_combination hp1
  calc _ = ((1 - a * b * q ^ (2 * x + 1)) * (qPochhammer (a * b * q ^ 2) q x /
            (1 - a * b * q ^ (x + 1)))) *
          (qPochhammer (a * q) q x * qPochhammer (a * b * c⁻¹ * q) q x /
            (qPochhammer q q x * qPochhammer (b * q) q x * qPochhammer (c * q) q x)) *
          ((-a * c⁻¹) ^ x)⁻¹ * q ^ (x * (x - 1) / 2) := by ring
    _ = ((1 - a * b * q ^ (2 * x + 1)) * (qPochhammer (a * b * q) q x / (1 - a * b * q))) *
          (qPochhammer (a * q) q x * qPochhammer (a * b * c⁻¹ * q) q x /
            (qPochhammer q q x * qPochhammer (b * q) q x * qPochhammer (c * q) q x)) *
          ((-1 : ℝ) ^ x * (a⁻¹ * c) ^ x) * q ^ (x * (x - 1) / 2) := by rw [hmul, hpow]
    _ = _ := by ring

private lemma DBQJCore.diff_eq {s q a b c : ℝ} (h : DBQJCore s q a b c) (n x : ℕ) :
    natDiffOp (fun z ↦ s * dualBigQJacobiB q a b c z)
        (fun z ↦ s * dualBigQJacobiD q a b c z) (dualBigQJacobiP q a b c n) x =
      (s * dualBigQJacobiE q a n) * dualBigQJacobiP q a b c n x := by
  have hd := QCalculus.phi32_dualBigQJacobi_diff_eq (a := a) (b := b) (c := c) (q := q)
    h.hq0.ne' h.hc0 (qPochhammer_pos h.hq1 h.hq0.le h.hq1.le n).ne'
    (qPochhammer_pos (dbqj_mul_q_lt_one h.haq h.hq0) h.hq0.le h.hq1.le n).ne'
    (qPochhammer_pos (dbqj_mul_q_lt_one h.habcq h.hq0) h.hq0.le h.hq1.le n).ne'
    (dbqj_one_sub_ab_pow_ne_zero h.hq0 h.hq1 h.habq2 h.hab_qinv (k := 2 * x + 1) (by omega))
    (dbqj_one_sub_ab_pow_ne_zero h.hq0 h.hq1 h.habq2 h.hab_qinv (k := 2 * x + 2) (by omega))
    (fun hx0 ↦ dbqj_one_sub_ab_pow_ne_zero h.hq0 h.hq1 h.habq2 h.hab_qinv
      (k := 2 * x) (by omega))
  simp only [natDiffOp_apply, dualBigQJacobiB_apply, dualBigQJacobiD_apply,
    dualBigQJacobiP_apply, dualBigQJacobiE_apply]
  dsimp only at hd; linear_combination s * hd

private lemma DBQJCore.memℓp {s q a b c : ℝ} (h : DBQJCore s q a b c) (n : ℕ) :
    Memℓp (fun x ↦ natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
      (fun z ↦ s * dualBigQJacobiD q a b c z) x * dualBigQJacobiP q a b c n x) 2 := by
  rw [memℓp_two_iff_summable_sq]
  have hq_norm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg h.hq0.le]; exact h.hq1
  have hpow0 : Tendsto (fun x : ℕ ↦ q ^ x) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h.hq0.le h.hq1
  have hfrac_lim : Tendsto (fun x : ℕ ↦ (1 - a * b * q ^ (2 * x + 1)) /
      (1 - a * b * q ^ (x + 1))) atTop (𝓝 1) := by
    have hnum : Tendsto (fun x : ℕ ↦ 1 - a * b * q ^ (2 * x + 1)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun x : ℕ ↦ q ^ (2 * x + 1)) atTop (𝓝 0) :=
        hpow0.comp (tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun x hx ↦ by omega⟩)
      simpa using tendsto_const_nhds.sub (hsub.const_mul (a * b))
    have hden : Tendsto (fun x : ℕ ↦ 1 - a * b * q ^ (x + 1)) atTop (𝓝 1) := by
      simpa using
        tendsto_const_nhds.sub ((hpow0.comp (tendsto_add_atTop_nat 1)).const_mul (a * b))
    have hdiv := hnum.div hden one_ne_zero; rw [div_one] at hdiv; exact hdiv
  have hlim1 := (tendsto_qPochhammer hq_norm (a * b * c⁻¹ * q)).div
    (tendsto_qPochhammer hq_norm (c * q))
    (dbqj_qPochhammerInf_pos_of_lt_one (dbqj_mul_q_lt_one h.hcq h.hq0) h.hq0 h.hq1).ne'
  have hlim2 := ((tendsto_qPochhammer hq_norm (a * q)).mul
    (tendsto_qPochhammer hq_norm (a * b * q ^ 2))).div
    ((tendsto_qPochhammer hq_norm q).mul (tendsto_qPochhammer hq_norm (b * q)))
    (mul_ne_zero (dbqj_qPochhammerInf_pos_of_lt_one h.hq1 h.hq0 h.hq1).ne'
      (dbqj_qPochhammerInf_pos_of_lt_one (dbqj_mul_q_lt_one h.hbq h.hq0) h.hq0 h.hq1).ne')
  obtain ⟨M, hM⟩ := ((hlim1.mul hfrac_lim).mul hlim2).bddAbove_range
  have hM_nn : 0 ≤ M := by
    have h0 := hM ⟨0, rfl⟩
    have hne := dbqj_one_sub_ab_pow_ne_zero h.hq0 h.hq1 h.habq2 h.hab_qinv (k := 1) le_rfl
    rw [pow_one] at hne
    simp only [Pi.div_apply, qPochhammer_zero, mul_one, div_one, mul_zero, zero_add, pow_one,
      one_mul] at h0
    rw [div_self hne] at h0; linarith
  have h1ab : 0 ≤ 1 + |a * b * q| := add_nonneg zero_le_one (abs_nonneg _)
  have hpoch1_le : ∀ x k : ℕ, k ≤ n →
      |qPochhammer (a * b * q ^ (x + 1)) q k| ≤ (1 + |a * b * q|) ^ n := fun x k hkn ↦ by
    have hpk : |qPochhammer (a * b * q ^ (x + 1)) q k| ≤ (1 + |a * b * q|) ^ k := by
      induction k with
      | zero => simp
      | succ j ih =>
        have hterm : |a * b * q ^ (x + 1) * q ^ j| = |a * b * q| * q ^ (x + j) := by
          rw [show a * b * q ^ (x + 1) * q ^ j = (a * b * q) * q ^ (x + j) by
            rw [pow_add, pow_succ']; ring, abs_mul, abs_pow, abs_of_nonneg h.hq0.le]
        have hle1 : |a * b * q| * q ^ (x + j) ≤ |a * b * q| := by
          simpa only [mul_one] using mul_le_of_le_one_right (abs_nonneg (a * b * q))
            (pow_le_one₀ h.hq0.le h.hq1.le (n := x + j))
        have hstep : |1 - a * b * q ^ (x + 1) * q ^ j| ≤ 1 + |a * b * q| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_one, hterm]; linarith
        rw [qPochhammer_succ, abs_mul, pow_succ]
        exact mul_le_mul (ih (by omega)) hstep (abs_nonneg _) (pow_nonneg h1ab j)
    exact hpk.trans (pow_le_pow_right₀ (by linarith [abs_nonneg (a * b * q)]) hkn)
  have hpoch2_le : ∀ x k : ℕ, k ≤ n →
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
    (qPochhammer q q k * (qPochhammer (a * q) q k * qPochhammer (a * b * c⁻¹ * q) q k)) *
    (a * c⁻¹ * q ^ (n + 1)) ^ k
  set A : ℝ := ∑ k ∈ Finset.range (n + 1), |coeff k| * ((1 + |a * b * q|) ^ n * 2 ^ n)
  have hP_le : ∀ x : ℕ, (dualBigQJacobiP q a b c n x) ^ 2 ≤ A ^ 2 * ((q⁻¹) ^ (2 * n)) ^ x :=
    fun x ↦ by
      have habs : |dualBigQJacobiP q a b c n x| ≤ A * ((q⁻¹) ^ n) ^ x := by
        rw [dualBigQJacobiP_apply, QCalculus.phi32_inv_pow_eq_sum_range h.hq0.ne']
        calc |∑ k ∈ Finset.range (n + 1), _|
            ≤ ∑ k ∈ Finset.range (n + 1), |coeff k * (qPochhammer (a * b * q ^ (x + 1)) q k *
                qPochhammer ((q ^ x)⁻¹) q k)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun k _ ↦ by dsimp [coeff]; ring_nf)
          _ ≤ ∑ k ∈ Finset.range (n + 1),
                (|coeff k| * ((1 + |a * b * q|) ^ n * 2 ^ n)) * ((q⁻¹) ^ n) ^ x :=
              Finset.sum_le_sum fun k hk ↦ by
                have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                rw [abs_mul (coeff k), abs_mul (qPochhammer (a * b * q ^ (x + 1)) q k)]
                exact (mul_le_mul_of_nonneg_left (mul_le_mul (hpoch1_le x k hkn)
                  (hpoch2_le x k hkn) (abs_nonneg _) (pow_nonneg h1ab n))
                  (abs_nonneg _)).trans_eq (by ring)
          _ = A * ((q⁻¹) ^ n) ^ x := (Finset.sum_mul _ _ _).symm
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, mul_pow, ← pow_mul, ← pow_mul, show n * (x * 2) = 2 * n * x by ring,
        pow_mul] at hsq
  have hr_nn : 0 ≤ (-a * c⁻¹)⁻¹ * (q⁻¹) ^ (2 * n) :=
    mul_nonneg (inv_nonneg.mpr h.neg_a_cinv_pos.le) (pow_nonneg (inv_nonneg.mpr h.hq0.le) _)
  have hwt_nn : ∀ x : ℕ, 0 ≤ ((-a * c⁻¹)⁻¹) ^ x * q ^ (x * (x - 1) / 2) := fun x ↦
    mul_nonneg (pow_nonneg (inv_nonneg.mpr h.neg_a_cinv_pos.le) x) (pow_nonneg h.hq0.le _)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
    ((dbqj_summable_pow_mul_pow_tri h.hq0 h.hq1 hr_nn).mul_left (M * A ^ 2))
  calc (natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
          (fun z ↦ s * dualBigQJacobiD q a b c z) x * dualBigQJacobiP q a b c n x) ^ 2
      = ((qPochhammer (a * b * c⁻¹ * q) q x / qPochhammer (c * q) q x) *
          ((1 - a * b * q ^ (2 * x + 1)) / (1 - a * b * q ^ (x + 1))) *
          (qPochhammer (a * q) q x * qPochhammer (a * b * q ^ 2) q x /
            (qPochhammer q q x * qPochhammer (b * q) q x))) *
        (((-a * c⁻¹)⁻¹) ^ x * q ^ (x * (x - 1) / 2)) * dualBigQJacobiP q a b c n x ^ 2 := by
          rw [mul_pow, h.natPhi0_sq x, inv_pow]; ring
    _ ≤ (M * (((-a * c⁻¹)⁻¹) ^ x * q ^ (x * (x - 1) / 2))) *
          (A ^ 2 * ((q⁻¹) ^ (2 * n)) ^ x) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hM ⟨x, rfl⟩) (hwt_nn x))
          (hP_le x) (sq_nonneg _) (mul_nonneg hM_nn (hwt_nn x))
    _ = M * A ^ 2 * (((-a * c⁻¹)⁻¹ * (q⁻¹) ^ (2 * n)) ^ x * q ^ (x * (x - 1) / 2)) := by
        rw [mul_pow]; ring

private lemma DBQJCore.dNorm_pos {s q a b c : ℝ} (h : DBQJCore s q a b c) (n : ℕ) :
    0 < dualBigQJacobiDNorm q a b c n := by
  rw [dualBigQJacobiDNorm_apply]
  have hp (u : ℝ) (hu : u < 1) := qPochhammer_pos hu h.hq0.le h.hq1.le n
  have hi (u : ℝ) (hu : u < 1) := dbqj_qPochhammerInf_pos_of_lt_one hu h.hq0 h.hq1
  exact Real.sqrt_pos.mpr (mul_pos (div_pos (mul_pos (pow_pos h.hq0 n)
    (mul_pos (hp _ (dbqj_mul_q_lt_one h.haq h.hq0)) (hp _ (dbqj_mul_q_lt_one h.habcq h.hq0))))
    (mul_pos (hp _ h.hq1) (hp _ (by linarith [mul_neg_of_neg_of_pos h.a_cinv_neg h.hq0]))))
    (div_pos (mul_pos (hi _ (dbqj_mul_q_lt_one h.hbq h.hq0))
      (hi _ (dbqj_mul_q_lt_one h.hcq h.hq0)))
      (mul_pos (hi _ h.habq2) (hi _ (by linarith [h.ainv_c_neg])))))

private lemma DBQJCore.dNorm_sq {s q a b c : ℝ} (h : DBQJCore s q a b c) (n : ℕ) :
    (dualBigQJacobiDNorm q a b c n) ^ 2 =
      q ^ n * (qPochhammer (a * q) q n * qPochhammer (a * b * c⁻¹ * q) q n) /
        (qPochhammer q q n * qPochhammer (a * c⁻¹ * q) q n) *
      (qPochhammerInf (b * q) q * qPochhammerInf (c * q) q /
        (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a⁻¹ * c) q)) := by
  have hpos := h.dNorm_pos n
  rw [dualBigQJacobiDNorm_apply] at hpos ⊢; exact Real.sq_sqrt (Real.sqrt_pos.mp hpos).le

private lemma DBQJCore.E_inj {s q a b c : ℝ} (h : DBQJCore s q a b c) :
    Function.Injective (fun n ↦ s * dualBigQJacobiE q a n) := fun m n heq ↦ by
  simp only [dualBigQJacobiE_apply] at heq
  have hmul : (s * a) * q * (1 - q ^ m) = (s * a) * q * (1 - q ^ n) := by linear_combination heq
  have h1m : 1 - q ^ m = 1 - q ^ n := mul_left_cancel₀ (mul_pos h.hsa h.hq0).ne' hmul
  exact (pow_right_strictAnti₀ h.hq0 h.hq1).injective (by linarith)

private lemma DBQJCore.E_sep {s q a b c : ℝ} (h : DBQJCore s q a b c) (n m : ℕ) :
    s * dualBigQJacobiE q a n ≠ s * (q * (a - c)) - 1 * (-s * dualBigQJacobiE q c m) := by
  intro heq; simp only [dualBigQJacobiE_apply] at heq
  have h1 : (s * a) * q * q ^ n = (s * c) * q * q ^ m := by linear_combination -heq
  linarith [mul_pos (mul_pos h.hsa h.hq0) (pow_pos h.hq0 n),
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h.hsc h.hq0) (pow_pos h.hq0 m)]

private lemma DBQJCore.orth_and_norm {s q a b c : ℝ} (h : DBQJCore s q a b c) :
    (∀ m n, m ≠ n →
      ∑' x, (natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
          (fun z ↦ s * dualBigQJacobiD q a b c z) x * dualBigQJacobiP q a b c m x) *
        (natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
          (fun z ↦ s * dualBigQJacobiD q a b c z) x * dualBigQJacobiP q a b c n x) = 0) ∧
    (∀ n, (dualBigQJacobiDNorm q a b c n) ^ 2 *
      ∑' x, (natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
          (fun z ↦ s * dualBigQJacobiD q a b c z) x * dualBigQJacobiP q a b c n x) ^ 2 = 1) := by
  have hBD := h.isNatContBDRates
  have hBDm := h.inv.isNatContBDRates
  have hsum_inv : ∀ x, s * dualBigQJacobiB q a b c x + s * dualBigQJacobiD q a b c x +
      1 * (-s * dualBigQJacobiB q c (a * b * c⁻¹) a x +
        -s * dualBigQJacobiD q c (a * b * c⁻¹) a x) = s * (q * (a - c)) := fun x ↦ by
    rw [show -s * dualBigQJacobiB q c (a * b * c⁻¹) a x =
        s * dualBigQJacobiBMinus q a b c x by rw [dualBigQJacobiBMinus_eq q a b h.hc0]; ring,
      show -s * dualBigQJacobiD q c (a * b * c⁻¹) a x =
        s * dualBigQJacobiDMinus q a b c x by rw [dualBigQJacobiDMinus_eq q a b h.hc0]; ring]
    linear_combination s * dualBigQJacobi_intertwine_sum h.hq0 h.hq1 h.hc0 h.habq2 h.hab_qinv x
  have hBle := (natTwoComponent_rate_bounds hBD hBDm one_pos hsum_inv).2.1
  have hmem := h.memℓp; have heig := h.diff_eq
  have horth : ∀ m n, m ≠ n → ∑' x, (natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
      (fun z ↦ s * dualBigQJacobiD q a b c z) x * dualBigQJacobiP q a b c m x) *
      (natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
      (fun z ↦ s * dualBigQJacobiD q a b c z) x * dualBigQJacobiP q a b c n x) = 0 :=
    fun m n hne ↦ by
      simpa only [show ∀ x, (natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
          (fun z ↦ s * dualBigQJacobiD q a b c z) x) ^ 2 *
          dualBigQJacobiP q a b c m x * dualBigQJacobiP q a b c n x =
          (natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
          (fun z ↦ s * dualBigQJacobiD q a b c z) x * dualBigQJacobiP q a b c m x) *
          (natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
          (fun z ↦ s * dualBigQJacobiD q a b c z) x * dualBigQJacobiP q a b c n x)
        from fun x ↦ by ring] using
        hBD.tsum_natPhi0_sq_mul_eq_zero_of_natDiffOp_eq hBle (hmem m) (hmem n)
          (heig m) (heig n) fun hE ↦ hne (h.E_inj hE)
  refine ⟨horth, fun n ↦ ?_⟩
  let A : ℕ → ℝ := fun k ↦
    c * a⁻¹ * (1 - a * q ^ (k + 1)) * (1 - a * b * c⁻¹ * q ^ (k + 1)) / q ^ (2 * k + 1)
  let C : ℕ → ℝ := fun k ↦ c * a⁻¹ * (1 - q ^ k) * (1 - a * c⁻¹ * q ^ k) / q ^ (2 * k)
  have hA_ne : ∀ k, A k ≠ 0 := fun k ↦ div_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero h.hc0 (inv_ne_zero h.ha0))
    (dbqj_one_sub_mul_pow_succ_pos h.haq h.hq0 h.hq1 k).ne')
    (dbqj_one_sub_mul_pow_succ_pos h.habcq h.hq0 h.hq1 k).ne') (pow_ne_zero _ h.hq0.ne')
  have hrec : ∀ k x, dualBigQJacobiEta q a b x * dualBigQJacobiP q a b c k x =
      A k * (dualBigQJacobiP q a b c (k + 1) x - dualBigQJacobiP q a b c k x) +
        C k * (dualBigQJacobiP q a b c (k - 1) x - dualBigQJacobiP q a b c k x) := fun k x ↦
    (QCalculus.phi32_dualBigQJacobi_rec_eq (a := a) (b := b) (c := c) (q := q) h.hq0.ne' h.ha0
      h.hc0 (qPochhammer_pos h.hq1 h.hq0.le h.hq1.le (k + 1)).ne'
      (qPochhammer_pos (dbqj_mul_q_lt_one h.haq h.hq0) h.hq0.le h.hq1.le (k + 1)).ne'
      (qPochhammer_pos (dbqj_mul_q_lt_one h.habcq h.hq0) h.hq0.le h.hq1.le (k + 1)).ne' x).symm
  have hprod_eq : (∏ k ∈ Finset.range n, (C (k + 1) / A k)) *
      (dualBigQJacobiDNorm q a b c n) ^ 2 = (dualBigQJacobiDNorm q a b c 0) ^ 2 := by
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 := (dbqj_one_sub_mul_pow_succ_pos h.haq h.hq0 h.hq1 k).ne'
      have h2 := (dbqj_one_sub_mul_pow_succ_pos h.habcq h.hq0 h.hq1 k).ne'
      have h3 := (sub_pos.mpr (pow_lt_one₀ h.hq0.le h.hq1 (Nat.succ_ne_zero k))).ne'
      have h4 : 1 - a * c⁻¹ * q ^ (k + 1) ≠ 0 := by
        linarith [mul_neg_of_neg_of_pos h.a_cinv_neg (pow_pos h.hq0 (k + 1))]
      have hratio : (dualBigQJacobiDNorm q a b c (k + 1)) ^ 2 =
          (dualBigQJacobiDNorm q a b c k) ^ 2 *
            (q * ((1 - a * q ^ (k + 1)) * (1 - a * b * c⁻¹ * q ^ (k + 1))) /
              ((1 - q ^ (k + 1)) * (1 - a * c⁻¹ * q ^ (k + 1)))) := by
        rw [h.dNorm_sq k, h.dNorm_sq (k + 1), qPochhammer_succ (a * q) q k,
          qPochhammer_succ (a * b * c⁻¹ * q) q k, qPochhammer_succ q q k,
          qPochhammer_succ (a * c⁻¹ * q) q k, pow_succ q k,
          show 1 - a * q * q ^ k = 1 - a * q ^ (k + 1) by rw [pow_succ']; ring,
          show 1 - a * b * c⁻¹ * q * q ^ k = 1 - a * b * c⁻¹ * q ^ (k + 1) by
            rw [pow_succ']; ring,
          show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ'],
          show 1 - a * c⁻¹ * q * q ^ k = 1 - a * c⁻¹ * q ^ (k + 1) by rw [pow_succ']; ring]
        simp only [div_eq_mul_inv, mul_inv]; ring
      have hfac : C (k + 1) / A k *
          (q * ((1 - a * q ^ (k + 1)) * (1 - a * b * c⁻¹ * q ^ (k + 1))) /
            ((1 - q ^ (k + 1)) * (1 - a * c⁻¹ * q ^ (k + 1)))) = 1 := by
        dsimp [A, C]
        rw [show q ^ (2 * (k + 1)) = q ^ (2 * k + 1) * q by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]]
        have hqpow : q ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ h.hq0.ne'
        generalize 1 - a * q ^ (k + 1) = u at h1 ⊢; generalize 1 - q ^ (k + 1) = w at h3 ⊢
        generalize 1 - a * b * c⁻¹ * q ^ (k + 1) = v at h2 ⊢
        generalize 1 - a * c⁻¹ * q ^ (k + 1) = z at h4 ⊢
        generalize q ^ (2 * k + 1) = p at hqpow ⊢
        field_simp [h.hq0.ne', h.ha0, h.hc0, h1, h2, h3, h4, hqpow]
      calc (∏ j ∈ Finset.range (k + 1), C (j + 1) / A j) *
              (dualBigQJacobiDNorm q a b c (k + 1)) ^ 2
          = ((∏ j ∈ Finset.range k, C (j + 1) / A j) * (dualBigQJacobiDNorm q a b c k) ^ 2) *
              (C (k + 1) / A k * (q * ((1 - a * q ^ (k + 1)) * (1 - a * b * c⁻¹ * q ^ (k + 1))) /
                ((1 - q ^ (k + 1)) * (1 - a * c⁻¹ * q ^ (k + 1))))) := by
            rw [Finset.prod_range_succ, hratio]; ring
        _ = (dualBigQJacobiDNorm q a b c 0) ^ 2 := by rw [ih, hfac, mul_one]
  have hd0_z : (dualBigQJacobiDNorm q a b c 0) ^ 2 *
      ∑' x, (natPhi0 (fun z ↦ s * dualBigQJacobiB q a b c z)
        (fun z ↦ s * dualBigQJacobiD q a b c z) x) ^ 2 = 1 := by
    rw [h.dNorm_sq 0, h.tsum_natPhi0_sq]
    simp only [pow_zero, qPochhammer_zero, mul_one, div_one, one_mul]
    have hp (u : ℝ) (hu : u < 1) := (dbqj_qPochhammerInf_pos_of_lt_one hu h.hq0 h.hq1).ne'
    rw [div_mul_div_comm, mul_comm (qPochhammerInf (b * q) q * qPochhammerInf (c * q) q),
      div_self (mul_ne_zero (mul_ne_zero (hp _ h.habq2) (hp _ (by linarith [h.ainv_c_neg])))
        (mul_ne_zero (hp _ (dbqj_mul_q_lt_one h.hbq h.hq0))
          (hp _ (dbqj_mul_q_lt_one h.hcq h.hq0))))]
  have hnorm_rec := (tsum_sq_mul_eq_of_threeTermRecurrence
    (fun x ↦ by simp [dualBigQJacobiP_apply]) hA_ne hrec hmem horth).2 n
  rw [hnorm_rec, ← mul_assoc, mul_comm ((dualBigQJacobiDNorm q a b c n) ^ 2), hprod_eq, hd0_z]

end GeneralizedCore

/-! ### 3. Dual big $q$-Jacobi two-component theorems (`0 < q < 1`, `0 < a, b < q⁻¹`, `c < 0`) -/

section DualBigQJacobi

private lemma dbqj_core {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) : DBQJCore 1 q a b c where
  hq0 := hq0; hq1 := hq1; ha0 := ha0.ne'; hb0 := hb0.ne'; hc0 := hc.ne
  haq := haq; hbq := hbq; hcq := by linarith [inv_pos.mpr hq0]
  habcq := by
    have hneg : a * b * c⁻¹ < 0 := mul_neg_of_pos_of_neg (mul_pos ha0 hb0) (inv_lt_zero.mpr hc)
    linarith [inv_pos.mpr hq0]
  habq2 := by
    have h1 := dbqj_mul_q_lt_one haq hq0; have h2 := dbqj_mul_q_lt_one hbq hq0
    nlinarith [mul_pos ha0 hq0, mul_pos hb0 hq0]
  hab_qinv := hab_qinv; hs := Or.inl rfl
  hsa := by linarith
  hsc := by linarith

/-- Admissibility and uniform rate bounds `B + D ≤ q (a - c)` and `B^{(-)} + D^{(-)} ≤ q (a - c)`
for the dual big $q$-Jacobi primary and partner pairs. -/
theorem dualBigQJacobi_isNatContBDRates {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) :
    IsNatContBDRates (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) ∧
    IsNatContBDRates (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c) ∧
    (∀ x, dualBigQJacobiB q a b c x + dualBigQJacobiD q a b c x ≤ q * (a - c)) ∧
    (∀ x, dualBigQJacobiBMinus q a b c x + dualBigQJacobiDMinus q a b c x ≤ q * (a - c)) := by
  have h := dbqj_core hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  have hBD : IsNatContBDRates (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) := by
    simpa only [one_mul] using h.isNatContBDRates
  have hBDm : IsNatContBDRates (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c) := by
    rw [dualBigQJacobiBMinus_eq q a b hc.ne, dualBigQJacobiDMinus_eq q a b hc.ne]
    simpa only [neg_one_mul] using h.inv.isNatContBDRates
  exact ⟨hBD, hBDm, (natTwoComponent_rate_bounds hBD hBDm one_pos
    (dualBigQJacobi_intertwine_sum hq0 hq1 hc.ne h.habq2 hab_qinv)).2.1,
    fun x ↦ by
      simpa only [inv_one, one_mul] using (natTwoComponent_rate_bounds hBD hBDm one_pos
        (dualBigQJacobi_intertwine_sum hq0 hq1 hc.ne h.habq2 hab_qinv)).2.2 x⟩

/-- Explicit squared ground-state weights `\phi_0(x)^2`, `\phi_0^{(-)}(x)^2`, and sign alternation
`(-1)^x \phi_0^{(-)}(x) > 0` for dual big $q$-Jacobi (`main.tex:1334–1342`). -/
theorem dualBigQJacobi_natPhi0_sq {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) (x : ℕ) :
    (natPhi0 (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) x) ^ 2 =
      (q ^ (x * (x - 1) / 2) / (-a * c⁻¹) ^ x) *
        (qPochhammer (a * b * c⁻¹ * q) q x / qPochhammer (c * q) q x) *
        ((1 - a * b * q ^ (2 * x + 1)) / (1 - a * b * q ^ (x + 1))) *
        (qPochhammer (a * q) q x * qPochhammer (a * b * q ^ 2) q x /
          (qPochhammer q q x * qPochhammer (b * q) q x)) ∧
    (natPhi0Minus (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c) x) ^ 2 =
      (q ^ (x * (x - 1) / 2) / (-a⁻¹ * c) ^ x) *
        (qPochhammer (b * q) q x / qPochhammer (a * q) q x) *
        ((1 - a * b * q ^ (2 * x + 1)) / (1 - a * b * q ^ (x + 1))) *
        (qPochhammer (a * b * q ^ 2) q x * qPochhammer (c * q) q x /
          (qPochhammer q q x * qPochhammer (a * b * c⁻¹ * q) q x)) ∧
    0 < (-1 : ℝ) ^ x *
      natPhi0Minus (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c) x := by
  have h := dbqj_core hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  have hBDm := (dualBigQJacobi_isNatContBDRates hq0 hq1 ha0 haq hb0 hbq hc hab_qinv).2.1
  refine ⟨by simpa only [one_mul] using h.natPhi0_sq x, ?_,
    hBDm.neg_one_pow_mul_natPhi0Minus_pos x⟩
  rw [natPhi0Minus_sq, dualBigQJacobiBMinus_eq q a b hc.ne, dualBigQJacobiDMinus_eq q a b hc.ne]
  have hm := h.inv.natPhi0_sq x
  simp only [neg_one_mul] at hm
  rw [hm, show c * (a * b * c⁻¹) * a⁻¹ * q = b * q by field_simp [ha0.ne', hc.ne],
    show c * (a * b * c⁻¹) = a * b by field_simp [hc.ne], show -c * a⁻¹ = -a⁻¹ * c by ring,
    mul_comm (qPochhammer (c * q) q x) (qPochhammer (a * b * q ^ 2) q x)]

/-- Total ground-state masses `\sum_x \phi_0(x)^2` and `\sum_x \phi_0^{(-)}(x)^2` for dual big
$q$-Jacobi via `QCalculus.tsum_confluent_5phi5`. -/
theorem dualBigQJacobi_tsum_natPhi0_sq {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) :
    (∑' x, (natPhi0 (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) x) ^ 2 =
      qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a⁻¹ * c) q /
        (qPochhammerInf (b * q) q * qPochhammerInf (c * q) q)) ∧
    (∑' x, (natPhi0Minus (dualBigQJacobiBMinus q a b c)
        (dualBigQJacobiDMinus q a b c) x) ^ 2 =
      qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a * c⁻¹) q /
        (qPochhammerInf (a * q) q * qPochhammerInf (a * b * c⁻¹ * q) q)) := by
  have h := dbqj_core hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  refine ⟨by simpa only [one_mul] using h.tsum_natPhi0_sq, ?_⟩
  simp_rw [natPhi0Minus_sq]
  rw [dualBigQJacobiBMinus_eq q a b hc.ne, dualBigQJacobiDMinus_eq q a b hc.ne]
  have hm := h.inv.tsum_natPhi0_sq
  simp only [neg_one_mul] at hm
  rw [hm, show c * (a * b * c⁻¹) = a * b by field_simp [hc.ne], show c⁻¹ * a = a * c⁻¹ by ring,
    mul_comm (qPochhammerInf (a * b * c⁻¹ * q) q) (qPochhammerInf (a * q) q)]

/-- Completeness `\sum_n d_n^2 + \sum_n (d_n^{(-)})^2 = 1` for dual big $q$-Jacobi via Jackson's
three-parameter `q`-beta two-series identity (`QCalculus.tsum_jackson_qBeta_two_series`). -/
theorem dualBigQJacobi_dNorm_completeness {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) :
    Summable (fun n ↦ (dualBigQJacobiDNorm q a b c n) ^ 2) ∧
    Summable (fun n ↦ (dualBigQJacobiDMinusNorm q a b c n) ^ 2) ∧
    (∑' n, (dualBigQJacobiDNorm q a b c n) ^ 2) +
      (∑' n, (dualBigQJacobiDMinusNorm q a b c n) ^ 2) = 1 := by
  have h := dbqj_core hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  have hd_sq := fun n ↦ h.dNorm_sq n
  have hdm_sq : ∀ n, (dualBigQJacobiDMinusNorm q a b c n) ^ 2 =
      q ^ n * (qPochhammer (b * q) q n * qPochhammer (c * q) q n) /
        (qPochhammer q q n * qPochhammer (a⁻¹ * c * q) q n) *
      (qPochhammerInf (a * q) q * qPochhammerInf (a * b * c⁻¹ * q) q /
        (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a * c⁻¹) q)) := fun n ↦ by
    rw [dualBigQJacobiDMinusNorm_eq q b ha0.ne' hc.ne, h.inv.dNorm_sq n,
      show c * (a * b * c⁻¹) * a⁻¹ * q = b * q by field_simp [ha0.ne', hc.ne],
      show c * (a * b * c⁻¹) = a * b by field_simp [hc.ne],
      show c * a⁻¹ * q = a⁻¹ * c * q by ring, show c⁻¹ * a = a * c⁻¹ by ring,
      mul_comm (qPochhammer (c * q) q n) (qPochhammer (b * q) q n),
      mul_comm (qPochhammerInf (a * b * c⁻¹ * q) q) (qPochhammerInf (a * q) q)]
  have hf1 : (fun n ↦ (dualBigQJacobiDNorm q a b c n) ^ 2) = fun n ↦
      (qPochhammerInf (b * q) q * qPochhammerInf (c * q) q /
        (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a⁻¹ * c) q)) *
      (q ^ n * (qPochhammer (a * q) q n * qPochhammer (a * b * c⁻¹ * q) q n) /
        (qPochhammer q q n * qPochhammer (a * c⁻¹ * q) q n)) :=
    funext fun n ↦ by rw [hd_sq n]; ring
  have hf2 : (fun n ↦ (dualBigQJacobiDMinusNorm q a b c n) ^ 2) = fun n ↦
      (qPochhammerInf (a * q) q * qPochhammerInf (a * b * c⁻¹ * q) q /
        (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a * c⁻¹) q)) *
      (q ^ n * (qPochhammer (b * q) q n * qPochhammer (c * q) q n) /
        (qPochhammer q q n * qPochhammer (a⁻¹ * c * q) q n)) :=
    funext fun n ↦ by rw [hdm_sq n]; ring
  rw [hf1, hf2]
  refine ⟨(QCalculus.summable_jackson_qBeta_two_series_left hq0 hq1 ha0 hc).mul_left _,
    (QCalculus.summable_jackson_qBeta_two_series_right hq0 hq1 ha0 hc).mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_mul_left]
  exact QCalculus.tsum_jackson_qBeta_two_series hq0 hq1 ha0 haq hb0.le hbq hc

private lemma dbqj_setup {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) :
    IsNatContBDRates (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) ∧
    IsNatContBDRates (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c) ∧
    (∀ x, dualBigQJacobiB q a b c x + dualBigQJacobiD q a b c x ≤ q * (a - c)) ∧
    (∀ x, dualBigQJacobiBMinus q a b c x + dualBigQJacobiDMinus q a b c x ≤ q * (a - c)) ∧
    ((∀ x, dualBigQJacobiP q a b c 0 x = 1) ∧ (∀ n, dualBigQJacobiP q a b c n 0 = 1) ∧
      (∀ n x, natDiffOp (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c)
        (dualBigQJacobiP q a b c n) x = dualBigQJacobiE q a n * dualBigQJacobiP q a b c n x)) ∧
    ((∀ x, dualBigQJacobiPMinus q a b c 0 x = 1) ∧ (∀ n, dualBigQJacobiPMinus q a b c n 0 = 1) ∧
      (∀ n x, natDiffOp (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c)
        (dualBigQJacobiPMinus q a b c n) x =
        dualBigQJacobiEMinus q c n * dualBigQJacobiPMinus q a b c n x)) ∧
    (dualBigQJacobiE q a 0 = 0 ∧ (∀ n, 1 ≤ n → 0 < dualBigQJacobiE q a n) ∧
      Function.Injective (dualBigQJacobiE q a) ∧
      dualBigQJacobiEMinus q c 0 = 0 ∧ (∀ n, 1 ≤ n → 0 < dualBigQJacobiEMinus q c n) ∧
      Function.Injective (dualBigQJacobiEMinus q c) ∧
      (∀ n m, dualBigQJacobiE q a n ≠ q * (a - c) - 1 * dualBigQJacobiEMinus q c m) ∧
      (fun n ↦ q * (a - c) - 1 * dualBigQJacobiEMinus q c n) = dualBigQJacobiEPrime q a c ∧
      (fun n ↦ 1⁻¹ * (q * (a - c)) - 1⁻¹ * dualBigQJacobiE q a n) =
        dualBigQJacobiEPlusPrime q a c) ∧
    ((∀ n, 0 < dualBigQJacobiDNorm q a b c n) ∧
      (∀ n, 0 < dualBigQJacobiDMinusNorm q a b c n) ∧
      (∀ n, Memℓp (fun x ↦ natPhi0 (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) x *
        dualBigQJacobiP q a b c n x) 2) ∧
      (∀ n, (dualBigQJacobiDNorm q a b c n) ^ 2 *
        ∑' x, (natPhi0 (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) x *
          dualBigQJacobiP q a b c n x) ^ 2 = 1) ∧
      (∀ n, Memℓp (fun x ↦ natPhi0Minus (dualBigQJacobiBMinus q a b c)
          (dualBigQJacobiDMinus q a b c) x * dualBigQJacobiPMinus q a b c n x) 2) ∧
      (∀ n, (dualBigQJacobiDMinusNorm q a b c n) ^ 2 *
        ∑' x, (natPhi0Minus (dualBigQJacobiBMinus q a b c)
          (dualBigQJacobiDMinus q a b c) x * dualBigQJacobiPMinus q a b c n x) ^ 2 = 1)) ∧
    (Summable (fun n ↦ (dualBigQJacobiDNorm q a b c n) ^ 2) ∧
      Summable (fun n ↦ (dualBigQJacobiDMinusNorm q a b c n) ^ 2) ∧
      (∑' n, (dualBigQJacobiDNorm q a b c n) ^ 2) +
        (∑' n, (dualBigQJacobiDMinusNorm q a b c n) ^ 2) = 1) ∧
    (∀ x, dualBigQJacobiB q a b c x + dualBigQJacobiD q a b c x +
      1 * (dualBigQJacobiBMinus q a b c x + dualBigQJacobiDMinus q a b c x) = q * (a - c)) := by
  have h := dbqj_core hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  obtain ⟨hBD, hBDm, hBle, hBmle⟩ :=
    dualBigQJacobi_isNatContBDRates hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  refine ⟨hBD, hBDm, hBle, hBmle,
    ⟨fun _ ↦ by simp [dualBigQJacobiP_apply], fun _ ↦ by simp [dualBigQJacobiP_apply],
      fun n x ↦ by simpa only [one_mul] using h.diff_eq n x⟩,
    ⟨fun _ ↦ by simp [dualBigQJacobiPMinus_apply], fun _ ↦ by simp [dualBigQJacobiPMinus_apply],
      fun n x ↦ by
        rw [dualBigQJacobiBMinus_eq q a b hc.ne, dualBigQJacobiDMinus_eq q a b hc.ne,
          dualBigQJacobiPMinus_eq q b ha0.ne' hc.ne]
        have hd := h.inv.diff_eq n x
        simp only [neg_one_mul, dualBigQJacobiE_apply] at hd
        rw [hd, dualBigQJacobiEMinus_apply]; ring⟩,
    ⟨by simp,
      fun n hn ↦ mul_pos (mul_pos ha0 hq0) (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))),
      fun m n heq ↦ h.E_inj (by simpa only [one_mul] using heq),
      by simp, fun n hn ↦ mul_pos (mul_pos (neg_pos.mpr hc) hq0)
        (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))),
      fun m n heq ↦ h.inv.E_inj (by
        simp only [dualBigQJacobiEMinus_apply, dualBigQJacobiE_apply] at heq ⊢
        linear_combination heq),
      fun n m heq ↦ h.E_sep n m (by
        simp only [one_mul, neg_one_mul, dualBigQJacobiE_apply,
          dualBigQJacobiEMinus_apply] at heq ⊢
        linear_combination heq),
      funext fun n ↦ by simp; ring, funext fun n ↦ by simp; ring⟩,
    ⟨h.dNorm_pos,
      fun n ↦ by rw [dualBigQJacobiDMinusNorm_eq q b ha0.ne' hc.ne]; exact h.inv.dNorm_pos n,
      fun n ↦ by simpa only [one_mul] using h.memℓp n,
      fun n ↦ by simpa only [one_mul] using h.orth_and_norm.2 n,
      fun n ↦ by
        rw [memℓp_two_natPhi0Minus_mul_iff, dualBigQJacobiBMinus_eq q a b hc.ne,
          dualBigQJacobiDMinus_eq q a b hc.ne, dualBigQJacobiPMinus_eq q b ha0.ne' hc.ne]
        have hm := h.inv.memℓp n; simp only [neg_one_mul] at hm; exact hm,
      fun n ↦ by
        simp_rw [mul_pow, natPhi0Minus_sq, dualBigQJacobiBMinus_eq q a b hc.ne,
          dualBigQJacobiDMinus_eq q a b hc.ne, dualBigQJacobiPMinus_eq q b ha0.ne' hc.ne,
          ← mul_pow, dualBigQJacobiDMinusNorm_eq q b ha0.ne' hc.ne]
        have hm := h.inv.orth_and_norm.2 n; simp only [neg_one_mul] at hm; exact hm⟩,
    dualBigQJacobi_dNorm_completeness hq0 hq1 ha0 haq hb0 hbq hc hab_qinv,
    dualBigQJacobi_intertwine_sum hq0 hq1 hc.ne h.habq2 hab_qinv⟩

/-- Mutual and cross-orthogonality of the primary and partner dual big $q$-Jacobi eigenvectors
(`\eqref{qM:orthorel0}`–`\eqref{qM:orthorel2}`, `main.tex:1361–1362`). -/
theorem dualBigQJacobi_orthogonality {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) :
    (∀ n, 0 < dualBigQJacobiDNorm q a b c n) ∧
    (∀ n, 0 < dualBigQJacobiDMinusNorm q a b c n) ∧
    (∀ n m, ∑' x, (natPhi0 (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) x *
          dualBigQJacobiP q a b c n x) *
        (natPhi0 (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) x *
          dualBigQJacobiP q a b c m x) =
      if n = m then ((dualBigQJacobiDNorm q a b c n) ^ 2)⁻¹ else 0) ∧
    (∀ n m, ∑' x, (natPhi0Minus (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c) x *
          dualBigQJacobiPMinus q a b c n x) *
        (natPhi0Minus (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c) x *
          dualBigQJacobiPMinus q a b c m x) =
      if n = m then ((dualBigQJacobiDMinusNorm q a b c n) ^ 2)⁻¹ else 0) ∧
    (∀ n m, ∑' x, (natPhi0 (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) x *
          dualBigQJacobiP q a b c n x) *
        (natPhi0Minus (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c) x *
          dualBigQJacobiPMinus q a b c m x) = 0) := by
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd, _, hsum⟩ :=
    dbqj_setup hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  exact ⟨hd.1, hd.2.1, natTwoComponent_orthogonality hBD hBDm one_pos
    (dualBigQJacobi_intertwine_prod q a b c) hsum hP.2.2 hPm.2.2 hE.2.2.1 hE.2.2.2.2.2.1
    hE.2.2.2.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2⟩

private lemma dbqj_Wm_eq {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) (x y : ℕ) :
    (natPhi0 (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) x *
        natPhi0Minus (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c) x) *
      (natPhi0Minus (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c) y /
        natPhi0 (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) y) =
      (-1 : ℝ) ^ (x + y) *
        (q ^ (x * (x - 1) / 2) * ((1 - a * b * q ^ (2 * x + 1)) / (1 - a * b * q ^ (x + 1))) *
          (qPochhammer (a * b * q ^ 2) q x / qPochhammer q q x)) *
        ((-a * c⁻¹) ^ y * (qPochhammer (b * q) q y * qPochhammer (c * q) q y) /
          (qPochhammer (a * q) q y * qPochhammer (a * b * c⁻¹ * q) q y)) := by
  have h := dbqj_core hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  obtain ⟨hBD, hBDm, _, _⟩ := dualBigQJacobi_isNatContBDRates hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  have hp_sq := fun z ↦ (dualBigQJacobi_natPhi0_sq hq0 hq1 ha0 haq hb0 hbq hc hab_qinv z).1
  have hm_sq := fun z ↦ (dualBigQJacobi_natPhi0_sq hq0 hq1 ha0 haq hb0 hbq hc hab_qinv z).2.1
  have hp (z : ℕ) {u : ℝ} (hu : u < 1) := (qPochhammer_pos hu hq0.le hq1.le z).ne'
  have hpow2 (z : ℕ) : (-a * c⁻¹) ^ z ≠ 0 := pow_ne_zero z h.neg_a_cinv_pos.ne'
  have hpow3 (z : ℕ) : (-a⁻¹ * c) ^ z ≠ 0 := pow_ne_zero z fun hz ↦ by
    apply h.neg_a_cinv_pos.ne'
    rw [show (-a * c⁻¹) = (-a⁻¹ * c)⁻¹ by field_simp [ha0.ne', hc.ne'], hz, inv_zero]
  have hab (m : ℕ) (hm : 1 ≤ m) :=
    dbqj_one_sub_ab_pow_ne_zero hq0 hq1 h.habq2 hab_qinv hm
  have hfr_pos : ∀ z : ℕ, 0 < (1 - a * b * q ^ (2 * z + 1)) / (1 - a * b * q ^ (z + 1)) := by
    intro z; rcases z with _ | k
    · have hne := hab 1 le_rfl; rw [pow_one] at hne; simp [div_self hne]
    · exact div_pos (dbqj_one_sub_ab_pow_pos hq0 hq1 h.habq2 (by omega))
        (dbqj_one_sub_ab_pow_pos hq0 hq1 h.habq2 (by omega))
  have hprod_x : natPhi0 (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) x *
      natPhi0 (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c) x =
      q ^ (x * (x - 1) / 2) * ((1 - a * b * q ^ (2 * x + 1)) / (1 - a * b * q ^ (x + 1))) *
        (qPochhammer (a * b * q ^ 2) q x / qPochhammer q q x) := by
    refine (sq_eq_sq₀ (mul_pos (hBD.natPhi0_pos x) (hBDm.natPhi0_pos x)).le (mul_pos
      (mul_pos (pow_pos hq0 _) (hfr_pos x)) (div_pos (qPochhammer_pos h.habq2 hq0.le hq1.le x)
        (qPochhammer_pos hq1 hq0.le hq1.le x))).le).mp ?_
    rw [mul_pow, hp_sq x, ← natPhi0Minus_sq, hm_sq x]
    have h4' : qPochhammer (a * b * q / c) q x ≠ 0 := by
      convert hp x (dbqj_mul_q_lt_one h.habcq hq0) using 2; ring
    have hpow' : (-(a / c)) ^ x * (-(c / a)) ^ x = 1 := by
      rw [← mul_pow, show -(a / c) * -(c / a) = 1 by field_simp [ha0.ne', hc.ne], one_pow]
    field_simp [hp x (dbqj_mul_q_lt_one haq hq0), hp x (dbqj_mul_q_lt_one hbq hq0),
      hp x (dbqj_mul_q_lt_one h.hcq hq0), hp x (dbqj_mul_q_lt_one h.habcq hq0), h4',
      hp x hq1, hp x h.habq2, hpow2 x, hpow3 x, hab (x + 1) (by omega)]
    rw [hpow', div_one]
  have hdiv_y : natPhi0 (dualBigQJacobiBMinus q a b c) (dualBigQJacobiDMinus q a b c) y /
      natPhi0 (dualBigQJacobiB q a b c) (dualBigQJacobiD q a b c) y =
      (-a * c⁻¹) ^ y * (qPochhammer (b * q) q y * qPochhammer (c * q) q y) /
        (qPochhammer (a * q) q y * qPochhammer (a * b * c⁻¹ * q) q y) := by
    refine (sq_eq_sq₀ (div_pos (hBDm.natPhi0_pos y) (hBD.natPhi0_pos y)).le
      (div_pos (mul_pos (pow_pos h.neg_a_cinv_pos y)
        (mul_pos (qPochhammer_pos (dbqj_mul_q_lt_one hbq hq0) hq0.le hq1.le y)
          (qPochhammer_pos (dbqj_mul_q_lt_one h.hcq hq0) hq0.le hq1.le y)))
        (mul_pos (qPochhammer_pos (dbqj_mul_q_lt_one haq hq0) hq0.le hq1.le y)
          (qPochhammer_pos (dbqj_mul_q_lt_one h.habcq hq0) hq0.le hq1.le y))).le).mp ?_
    rw [div_pow, ← natPhi0Minus_sq, hm_sq y, hp_sq y]
    have hpow2' : (-(a / c)) ^ y ≠ 0 := by
      rw [show -(a / c) = -a * c⁻¹ by ring]; exact hpow2 y
    have hinv_eq : (-(c / a)) ^ y = ((-(a / c)) ^ y)⁻¹ := by
      rw [← inv_pow]; congr 1; field_simp [ha0.ne', hc.ne]
    field_simp [hp y (dbqj_mul_q_lt_one haq hq0), hp y (dbqj_mul_q_lt_one hbq hq0),
      hp y (dbqj_mul_q_lt_one h.hcq hq0), hp y (dbqj_mul_q_lt_one h.habcq hq0),
      hp y hq1, hp y h.habq2, hpow2 y, hpow3 y, hab (y + 1) (by omega),
      hab (2 * y + 1) (by omega), pow_ne_zero (y * (y - 1) / 2) hq0.ne']
    rw [hinv_eq]; field_simp [hpow2']
  simp only [natPhi0Minus_apply]; rw [← hprod_x, ← hdiv_y, pow_add]; ring

/-- Continuous-time dual big $q$-Jacobi initial-value problem and transition probability
(`\label{theo51}`, `main.tex:1364–1370`). -/
theorem dualBigQJacobi_contBD_ivp {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) :
    let B := dualBigQJacobiB q a b c; let D := dualBigQJacobiD q a b c
    let Bminus := dualBigQJacobiBMinus q a b c; let Dminus := dualBigQJacobiDMinus q a b c
    let P := dualBigQJacobiP q a b c; let Pminus := dualBigQJacobiPMinus q a b c
    let E := dualBigQJacobiE q a; let E' := dualBigQJacobiEPrime q a c
    let d := dualBigQJacobiDNorm q a b c; let dminus := dualBigQJacobiDMinusNorm q a b c
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let K_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φhat 0 x * (φhat 0 y)⁻¹ *
        ∑' n, (Real.exp (-E n * t) * φhat n x * φhat n y +
          Real.exp (-E' n * t) * φhat_m n x * φhat_m n y)
    (∀ n, 0 < E' n ∧ E' n ≤ 2 * (q * (a - c))) ∧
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
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd, ⟨hd_s, hdm_s, hcomp⟩, hsum⟩ :=
    dbqj_setup hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  have h := natTwoComponent_contBD_ivp hBD hBDm one_pos
    (dualBigQJacobi_intertwine_prod q a b c) hsum hP.1 hP.2.1 hP.2.2 hPm.2.1 hPm.2.2 hE.1
    hE.2.1 hE.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
    hd.2.2.2.2.1 hd.2.2.2.2.2 hd_s hdm_s hcomp
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2.2.2.1] at h; exact h

/-- Unconditional finitely supported initial-law corollary of `dualBigQJacobi_contBD_ivp`. -/
theorem dualBigQJacobi_contBD_ivp_of_support_finite {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) {p₀ : ℕ → ℝ} (hp₀_prob : IsNatProbDist p₀)
    (hp₀_fin : (Function.support p₀).Finite) :
    let B := dualBigQJacobiB q a b c; let D := dualBigQJacobiD q a b c
    let Bminus := dualBigQJacobiBMinus q a b c; let Dminus := dualBigQJacobiDMinus q a b c
    let P := dualBigQJacobiP q a b c; let Pminus := dualBigQJacobiPMinus q a b c
    let E := dualBigQJacobiE q a; let E' := dualBigQJacobiEPrime q a c
    let d := dualBigQJacobiDNorm q a b c; let dminus := dualBigQJacobiDMinusNorm q a b c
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
    (dualBigQJacobi_contBD_ivp hq0 hq1 ha0 haq hb0 hbq hc hab_qinv).2.1
      (memℓp_two_div_of_support_finite hp₀_fin)
  exact ⟨(hprob hp₀_prob).1, hinit, hode, (hprob hp₀_prob).2.1, (hprob hp₀_prob).2.2⟩

/-- Discrete-time dual big $q$-Jacobi initial-value problem and transition matrix for `0 < t_S`
and `t_S * (q * (a - c)) < 1` (`\label{theo52}`, `main.tex:1364–1370`). -/
theorem dualBigQJacobi_discreteBD_ivp {q a b c t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) (ht : 0 < t_S) (htM : t_S * (q * (a - c)) < 1) :
    let B := dualBigQJacobiB q a b c; let D := dualBigQJacobiD q a b c
    let Bminus := dualBigQJacobiBMinus q a b c; let Dminus := dualBigQJacobiDMinus q a b c
    let P := dualBigQJacobiP q a b c; let Pminus := dualBigQJacobiPMinus q a b c
    let E := dualBigQJacobiE q a; let E' := dualBigQJacobiEPrime q a c
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let d := dualBigQJacobiDNorm q a b c; let dminus := dualBigQJacobiDMinusNorm q a b c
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
  obtain ⟨hBD, hBDm, hBle, _, hP, hPm, hE, hd, ⟨hd_s, hdm_s, hcomp⟩, hsum⟩ :=
    dbqj_setup hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  have h := natTwoComponent_discreteBD_ivp hBD hBDm one_pos
    (dualBigQJacobi_intertwine_prod q a b c) hsum hBle ht htM hP.1 hP.2.1 hP.2.2 hPm.2.1
    hPm.2.2 hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
    hd.2.2.2.2.1 hd.2.2.2.2.2 hd_s hdm_s hcomp
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2.2.2.1] at h; exact h

/-- Unconditional finitely supported initial-law corollary of `dualBigQJacobi_discreteBD_ivp`. -/
theorem dualBigQJacobi_discreteBD_ivp_of_support_finite {q a b c t_S : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) (ht : 0 < t_S) (htM : t_S * (q * (a - c)) < 1)
    {p₀ : ℕ → ℝ} (hp₀_prob : IsNatProbDist p₀) (hp₀_fin : (Function.support p₀).Finite) :
    let B := dualBigQJacobiB q a b c; let D := dualBigQJacobiD q a b c
    let Bminus := dualBigQJacobiBMinus q a b c; let Dminus := dualBigQJacobiDMinus q a b c
    let P := dualBigQJacobiP q a b c; let Pminus := dualBigQJacobiPMinus q a b c
    let E := dualBigQJacobiE q a; let E' := dualBigQJacobiEPrime q a c
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let d := dualBigQJacobiDNorm q a b c; let dminus := dualBigQJacobiDMinusNorm q a b c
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
    (dualBigQJacobi_discreteBD_ivp hq0 hq1 ha0 haq hb0 hbq hc hab_qinv ht htM).2.1
      (memℓp_two_div_of_support_finite hp₀_fin)
  exact ⟨(hprob hp₀_prob).1, hiter, (hprob hp₀_prob).2.1, (hprob hp₀_prob).2.2⟩

/-- Spectral representations of `\mathcal H`, `L_{BD}`, and `L` for dual big $q$-Jacobi in both
orthonormal `(\hat\phi, \hat\phi^{(-)})` and explicit `(P, P^{(-)})` forms. -/
theorem dualBigQJacobi_spectral_representations {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) (t_S : ℝ) (x y : ℕ) :
    let B := dualBigQJacobiB q a b c; let D := dualBigQJacobiD q a b c
    let Bminus := dualBigQJacobiBMinus q a b c; let Dminus := dualBigQJacobiDMinus q a b c
    let E := dualBigQJacobiE q a; let E' := dualBigQJacobiEPrime q a c
    let P := dualBigQJacobiP q a b c; let Pminus := dualBigQJacobiPMinus q a b c
    let d := dualBigQJacobiDNorm q a b c; let dminus := dualBigQJacobiDMinusNorm q a b c
    let φhat : ℕ → ℕ → ℝ := fun n z ↦ d n * natPhi0 B D z * P n z
    let φhat_m : ℕ → ℕ → ℝ := fun n z ↦ dminus n * natPhi0Minus Bminus Dminus z * Pminus n z
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n; let κ_m : ℕ → ℝ := fun n ↦ 1 - t_S * E' n
    let W_m : ℕ → ℕ → ℝ := fun x y ↦
      (-1 : ℝ) ^ (x + y) *
        (q ^ (x * (x - 1) / 2) * ((1 - a * b * q ^ (2 * x + 1)) / (1 - a * b * q ^ (x + 1))) *
          (qPochhammer (a * b * q ^ 2) q x / qPochhammer q q x)) *
        ((-a * c⁻¹) ^ y * (qPochhammer (b * q) q y * qPochhammer (c * q) q y) /
          (qPochhammer (a * q) q y * qPochhammer (a * b * c⁻¹ * q) q y))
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
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd, ⟨hd_s, hdm_s, hcomp⟩, hsum⟩ :=
    dbqj_setup hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  have h := natTwoComponent_spectral_representations hBD hBDm one_pos
    (dualBigQJacobi_intertwine_prod q a b c) hsum hP.1 hP.2.1 hP.2.2 hPm.2.1 hPm.2.2 hE.2.2.1
    hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
    hd_s hdm_s hcomp t_S x y
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2.2.2.1] at h
  rw [dbqj_Wm_eq hq0 hq1 ha0 haq hb0 hbq hc hab_qinv x y] at h; exact h

/-- Partner discrete-time dual big $q$-Jacobi system `(B^{(-)}, D^{(-)})` for `0 < t_S` and
`t_S * (q * (a - c)) < 1` (`\label{theo53}`, `main.tex:1371–1376`). -/
theorem dualBigQJacobi_minus_discreteBD_ivp {q a b c t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) (ht : 0 < t_S) (htM : t_S * (q * (a - c)) < 1) :
    let B := dualBigQJacobiB q a b c; let D := dualBigQJacobiD q a b c
    let Bminus := dualBigQJacobiBMinus q a b c; let Dminus := dualBigQJacobiDMinus q a b c
    let P := dualBigQJacobiP q a b c; let Pminus := dualBigQJacobiPMinus q a b c
    let E := dualBigQJacobiEMinus q c; let E_plus' := dualBigQJacobiEPlusPrime q a c
    let d := dualBigQJacobiDNorm q a b c; let dminus := dualBigQJacobiDMinusNorm q a b c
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
  obtain ⟨hBD, hBDm, _, hBmle, hP, hPm, hE, hd, ⟨hd_s, hdm_s, hcomp⟩, hsum⟩ :=
    dbqj_setup hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  have h := natTwoComponent_minus_discreteBD_ivp hBD hBDm one_pos
    (dualBigQJacobi_intertwine_prod q a b c) hsum hBmle ht htM hP.2.1 hP.2.2 hPm.1 hPm.2.1
    hPm.2.2 hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hd.1 hd.2.1
    hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hd_s hdm_s hcomp
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2.2.2.2] at h; exact h

/-- Continuous-time partner dual big $q$-Jacobi initial-value problem and transition kernel for
`(B^{(-)}, D^{(-)})`. -/
theorem dualBigQJacobi_minus_contBD_ivp {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (haq : a < q⁻¹) (hb0 : 0 < b) (hbq : b < q⁻¹) (hc : c < 0)
    (hab_qinv : a * b ≠ q⁻¹) :
    let B := dualBigQJacobiB q a b c; let D := dualBigQJacobiD q a b c
    let Bminus := dualBigQJacobiBMinus q a b c; let Dminus := dualBigQJacobiDMinus q a b c
    let P := dualBigQJacobiP q a b c; let Pminus := dualBigQJacobiPMinus q a b c
    let E := dualBigQJacobiEMinus q c; let E_plus' := dualBigQJacobiEPlusPrime q a c
    let d := dualBigQJacobiDNorm q a b c; let dminus := dualBigQJacobiDMinusNorm q a b c
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let Km_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φhat_m 0 x * (φhat_m 0 y)⁻¹ *
        ∑' n, (Real.exp (-E n * t) * φhat_m n x * φhat_m n y +
          Real.exp (-E_plus' n * t) * φhat n x * φhat n y)
    (∀ n, 0 < E_plus' n ∧ E_plus' n ≤ 2 * (1⁻¹ * (q * (a - c)))) ∧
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
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd, ⟨hd_s, hdm_s, hcomp⟩, hsum⟩ :=
    dbqj_setup hq0 hq1 ha0 haq hb0 hbq hc hab_qinv
  have h := natTwoComponent_minus_contBD_ivp hBD hBDm one_pos
    (dualBigQJacobi_intertwine_prod q a b c) hsum hP.2.1 hP.2.2 hPm.1 hPm.2.1 hPm.2.2
    hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hd.1 hd.2.1 hd.2.2.1
    hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hd_s hdm_s hcomp
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2.2.2.2] at h; exact h

/-- Concrete intended-domain witness for dual big $q$-Jacobi at `q = 1 / 2`, `a = 1 / 2`, `b = 1`,
`c = -1`, `t_S = 1 / 2`: verifies admissibility, exact rational ground-state and polynomial
values, completeness, and discrete-time convergence to `natStationaryDist` from `\delta_0`. -/
theorem dualBigQJacobi_witness :
    let q : ℝ := 1 / 2; let a : ℝ := 1 / 2; let b : ℝ := 1; let c : ℝ := -1; let t_S : ℝ := 1 / 2
    let B := dualBigQJacobiB q a b c; let D := dualBigQJacobiD q a b c
    let Bminus := dualBigQJacobiBMinus q a b c; let Dminus := dualBigQJacobiDMinus q a b c
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    IsNatContBDRates B D ∧ IsNatContBDRates Bminus Dminus ∧
      (natPhi0 B D 1) ^ 2 = 75 / 16 ∧ (natPhi0Minus Bminus Dminus 1) ^ 2 = 3 / 4 ∧
      dualBigQJacobiP q a b c 1 1 = 23 / 30 ∧ dualBigQJacobiP q a b c 1 2 = 1 / 4 ∧
      (∑' n, (dualBigQJacobiDNorm q a b c n) ^ 2) +
        (∑' n, (dualBigQJacobiDMinusNorm q a b c n) ^ 2) = 1 ∧
      ∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] (fun z ↦ if z = 0 then (1 : ℝ) else 0) x)
        atTop (𝓝 (natStationaryDist B D x)) := by
  intro q a b c t_S B D Bminus Dminus L
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have ha0 : 0 < a := by norm_num [a]
  have haq : a < q⁻¹ := by norm_num [q, a]
  have hb0 : 0 < b := by norm_num [b]
  have hbq : b < q⁻¹ := by norm_num [q, b]
  have hc : c < 0 := by norm_num [c]
  have hab : a * b ≠ q⁻¹ := by norm_num [q, a, b]
  have hfin : (Function.support (fun z ↦ if z = 0 then (1 : ℝ) else 0)).Finite :=
    (Set.finite_singleton 0).subset fun z hz ↦ by
      rw [Set.mem_singleton_iff]; by_contra hne
      exact hz (by simp [ite_eq_right_iff.mpr fun h ↦ (hne h).elim])
  have hBD := dualBigQJacobi_isNatContBDRates hq0 hq1 ha0 haq hb0 hbq hc hab
  have hphi := dualBigQJacobi_natPhi0_sq hq0 hq1 ha0 haq hb0 hbq hc hab 1
  have hP11 : dualBigQJacobiP q a b c 1 1 = 23 / 30 := by
    dsimp [q, a, b, c]; rw [dualBigQJacobiP_apply,
      QCalculus.phi32_inv_pow_eq_sum_range (by norm_num), Finset.sum_range_succ,
      Finset.sum_range_one]; simp only [qPochhammer_zero, qPochhammer_one]; norm_num
  have hP12 : dualBigQJacobiP q a b c 1 2 = 1 / 4 := by
    dsimp [q, a, b, c]; rw [dualBigQJacobiP_apply,
      QCalculus.phi32_inv_pow_eq_sum_range (by norm_num), Finset.sum_range_succ,
      Finset.sum_range_one]; simp only [qPochhammer_zero, qPochhammer_one]; norm_num
  have hcomp := dualBigQJacobi_dNorm_completeness hq0 hq1 ha0 haq hb0 hbq hc hab
  have hivp := (dualBigQJacobi_discreteBD_ivp_of_support_finite (t_S := t_S) hq0 hq1 ha0 haq
    hb0 hbq hc hab (by norm_num [t_S]) (by norm_num [t_S, q, a, c])
    (isNatProbDist_ite 0) hfin).2.2.2
  refine ⟨hBD.1, hBD.2.1, ?_, ?_, hP11, hP12, hcomp.2.2, hivp⟩
  · dsimp [B, D, q, a, b, c]; rw [hphi.1]; simp only [qPochhammer_one]; norm_num
  · dsimp [Bminus, Dminus, q, a, b, c]; rw [hphi.2.1]; simp only [qPochhammer_one]; norm_num

end DualBigQJacobi

end Papers.arxiv_2106_03284
