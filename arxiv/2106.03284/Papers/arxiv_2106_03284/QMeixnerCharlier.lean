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
# The $q$-Meixner and $q$-Charlier Two-Component Birth-and-Death Processes

Formalization under standard Lean axioms of Sections 5.1 and 5.2 (`q-Meixner` and `q-Charlier`) of
Ryu Sasaki, *Exactly solvable discrete time birth and death processes*, `arXiv:2106.03284v1`
(`main.tex`, lines 1057–1279), on `ℕ`:

1. **$q$-Meixner (`§5.1`, lines 1057–1243)**: rates `(B, D)` and `(B^{(-)}, D^{(-)})`, polynomials
   `qMeixnerP` and `qMeixnerPMinus`, normalizations `qMeixnerDNorm` and `qMeixnerDMinusNorm`,
   involution `(b, c) ↦ (-b * c, c⁻¹)`, mutual and cross-orthogonality, completeness via
   `QCalculus.tsum_jackson_qBeta_two_series`, and Theorems 5.1–5.4.
2. **$q$-Charlier (`§5.2`, lines 1246–1278)**: specialization `b = 0, c = a`, completeness via
   `QCalculus.tsum_jackson_qBeta_confluent`, and Theorems 5.1–5.4.
3. **Geometric-law `c₁` divergence counterexample** (`qCharlier_theo51_geometric_counterexample`):
   for $q$-Charlier (`q = 1 / 2`, `a = 1`) and `p₀ x = (1 / 2) ^ (x + 1)`, `IsNatProbDist p₀`
   holds while `¬ Memℓp (fun y ↦ p₀ y / \hat\phi_0(y)) 2` and the `c₁` series in `\eqref{cnqM}`
   diverges.

## Source correspondence

`main.tex`, Sections 5.1–5.2 (`lines 1057–1279`):
`\label{qMei}`–`\label{qM:orthorel2}` (`lines 1058–1120`), `\label{theo51}`–`\label{theo53}`
(`lines 1123–1243`), and `\label{qcha}` (`lines 1246–1278`).

## Formalization Notes

Theorem 5.1 (`\label{theo51}`, `\eqref{cnqM}`) and its discrete/partner analogs omit the `ℓ²(ℕ)`
hypothesis `Memℓp (fun y ↦ p₀ y / \hat\phi_0(y)) 2`, which can fail for heavy-tailed initial
distributions such as the geometric law in `qCharlier_theo51_geometric_counterexample`.
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset TauCeti
open scoped BigOperators ENNReal InnerProductSpace Topology lp

/-! ### 1. Definitions and involution symmetries -/

section Definitions

/-- $q$-Meixner birth rate `B(x) = c q^x (1 - b q^{x + 1})`. -/
def qMeixnerB (q b c : ℝ) (x : ℕ) : ℝ := c * q ^ x * (1 - b * q ^ (x + 1))
lemma qMeixnerB_def (q b c : ℝ) :
    qMeixnerB q b c = fun x ↦ c * q ^ x * (1 - b * q ^ (x + 1)) := by rfl
@[simp, grind =] lemma qMeixnerB_apply (q b c : ℝ) (x : ℕ) :
    qMeixnerB q b c x = c * q ^ x * (1 - b * q ^ (x + 1)) := by rfl

/-- $q$-Meixner death rate `D(x) = (1 - q^x)(1 + b c q^x)`. -/
def qMeixnerD (q b c : ℝ) (x : ℕ) : ℝ := (1 - q ^ x) * (1 + b * c * q ^ x)
lemma qMeixnerD_def (q b c : ℝ) :
    qMeixnerD q b c = fun x ↦ (1 - q ^ x) * (1 + b * c * q ^ x) := by rfl
@[simp, grind =] lemma qMeixnerD_apply (q b c : ℝ) (x : ℕ) :
    qMeixnerD q b c x = (1 - q ^ x) * (1 + b * c * q ^ x) := by rfl

/-- Partner $q$-Meixner birth rate `B^{(-)}(x) = c⁻¹ q^x (1 + b c q^{x + 1})`. -/
noncomputable def qMeixnerBMinus (q b c : ℝ) (x : ℕ) : ℝ :=
  c⁻¹ * q ^ x * (1 + b * c * q ^ (x + 1))
lemma qMeixnerBMinus_def (q b c : ℝ) :
    qMeixnerBMinus q b c = fun x ↦ c⁻¹ * q ^ x * (1 + b * c * q ^ (x + 1)) := by rfl
@[simp, grind =] lemma qMeixnerBMinus_apply (q b c : ℝ) (x : ℕ) :
    qMeixnerBMinus q b c x = c⁻¹ * q ^ x * (1 + b * c * q ^ (x + 1)) := by rfl

/-- Partner $q$-Meixner death rate `D^{(-)}(x) = (1 - q^x)(1 - b q^x)`. -/
def qMeixnerDMinus (q b : ℝ) (x : ℕ) : ℝ := (1 - q ^ x) * (1 - b * q ^ x)
lemma qMeixnerDMinus_def (q b : ℝ) :
    qMeixnerDMinus q b = fun x ↦ (1 - q ^ x) * (1 - b * q ^ x) := by rfl
@[simp, grind =] lemma qMeixnerDMinus_apply (q b : ℝ) (x : ℕ) :
    qMeixnerDMinus q b x = (1 - q ^ x) * (1 - b * q ^ x) := by rfl

/-- Primary $q$-Meixner eigenvalue `\mathcal E(n) = 1 - q^n`. -/
def qMeixnerE (q : ℝ) (n : ℕ) : ℝ := 1 - q ^ n
lemma qMeixnerE_def (q : ℝ) : qMeixnerE q = fun n ↦ 1 - q ^ n := by rfl
@[simp, grind =] lemma qMeixnerE_apply (q : ℝ) (n : ℕ) : qMeixnerE q n = 1 - q ^ n := by rfl

/-- Partner $q$-Meixner eigenvalue `\mathcal E'(n) = 1 + c q^n`. -/
def qMeixnerEPrime (q c : ℝ) (n : ℕ) : ℝ := 1 + c * q ^ n
lemma qMeixnerEPrime_def (q c : ℝ) : qMeixnerEPrime q c = fun n ↦ 1 + c * q ^ n := by rfl
@[simp, grind =] lemma qMeixnerEPrime_apply (q c : ℝ) (n : ℕ) :
    qMeixnerEPrime q c n = 1 + c * q ^ n := by rfl

/-- Dual-partner $q$-Meixner eigenvalue `\mathcal E^{(+)\prime}(n) = 1 + c⁻¹ q^n`. -/
noncomputable def qMeixnerEPlusPrime (q c : ℝ) (n : ℕ) : ℝ := 1 + c⁻¹ * q ^ n
lemma qMeixnerEPlusPrime_def (q c : ℝ) :
    qMeixnerEPlusPrime q c = fun n ↦ 1 + c⁻¹ * q ^ n := by rfl
@[simp, grind =] lemma qMeixnerEPlusPrime_apply (q c : ℝ) (n : ℕ) :
    qMeixnerEPlusPrime q c n = 1 + c⁻¹ * q ^ n := by rfl

/-- Sinusoidal coordinate `\eta(x) = q^{-x} - 1`. -/
noncomputable def qMeixnerEta (q : ℝ) (x : ℕ) : ℝ := (q ^ x)⁻¹ - 1
lemma qMeixnerEta_def (q : ℝ) : qMeixnerEta q = fun x ↦ (q ^ x)⁻¹ - 1 := by rfl
@[simp, grind =] lemma qMeixnerEta_apply (q : ℝ) (x : ℕ) :
    qMeixnerEta q x = (q ^ x)⁻¹ - 1 := by rfl

/-- Primary $q$-Meixner polynomial `\check P_n(x)`. -/
noncomputable def qMeixnerP (q b c : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (b * q) q (-c⁻¹ * q ^ (n + 1))
lemma qMeixnerP_def (q b c : ℝ) : qMeixnerP q b c = fun n x ↦
    QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (b * q) q (-c⁻¹ * q ^ (n + 1)) := by rfl
@[simp, grind =] lemma qMeixnerP_apply (q b c : ℝ) (n x : ℕ) : qMeixnerP q b c n x =
    QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (b * q) q (-c⁻¹ * q ^ (n + 1)) := by rfl

/-- Partner $q$-Meixner polynomial `\check P_n^{(-)}(x)`. -/
noncomputable def qMeixnerPMinus (q b c : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (-b * c * q) q (-c * q ^ (n + 1))
lemma qMeixnerPMinus_def (q b c : ℝ) : qMeixnerPMinus q b c = fun n x ↦
    QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (-b * c * q) q (-c * q ^ (n + 1)) := by rfl
@[simp, grind =] lemma qMeixnerPMinus_apply (q b c : ℝ) (n x : ℕ) : qMeixnerPMinus q b c n x =
    QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (-b * c * q) q (-c * q ^ (n + 1)) := by rfl

/-- Primary $q$-Meixner normalization constant `d_n` (`\eqref{qMei}`). -/
noncomputable def qMeixnerDNorm (q b c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (q ^ n * qPochhammer (b * q) q n /
    (qPochhammer q q n * qPochhammer (-c⁻¹ * q) q n) *
    (qPochhammerInf (-b * c * q) q / qPochhammerInf (-c) q))
lemma qMeixnerDNorm_def (q b c : ℝ) : qMeixnerDNorm q b c = fun n ↦
    Real.sqrt (q ^ n * qPochhammer (b * q) q n /
      (qPochhammer q q n * qPochhammer (-c⁻¹ * q) q n) *
      (qPochhammerInf (-b * c * q) q / qPochhammerInf (-c) q)) := by rfl
@[simp, grind =] lemma qMeixnerDNorm_apply (q b c : ℝ) (n : ℕ) : qMeixnerDNorm q b c n =
    Real.sqrt (q ^ n * qPochhammer (b * q) q n /
      (qPochhammer q q n * qPochhammer (-c⁻¹ * q) q n) *
      (qPochhammerInf (-b * c * q) q / qPochhammerInf (-c) q)) := by rfl

/-- Partner $q$-Meixner normalization constant `d_n^{(-)}`. -/
noncomputable def qMeixnerDMinusNorm (q b c : ℝ) (n : ℕ) : ℝ := qMeixnerDNorm q (-b * c) c⁻¹ n
lemma qMeixnerDMinusNorm_def (q b c : ℝ) :
    qMeixnerDMinusNorm q b c = fun n ↦ qMeixnerDNorm q (-b * c) c⁻¹ n := by rfl
@[simp, grind =] lemma qMeixnerDMinusNorm_apply (q b c : ℝ) (n : ℕ) :
    qMeixnerDMinusNorm q b c n = qMeixnerDNorm q (-b * c) c⁻¹ n := by rfl

lemma qMeixnerBMinus_eq (q b c : ℝ) : qMeixnerBMinus q b c = qMeixnerB q (-b * c) c⁻¹ := by
  ext x; simp only [qMeixnerBMinus_apply, qMeixnerB_apply]; ring
lemma qMeixnerDMinus_eq (q b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    qMeixnerDMinus q b = qMeixnerD q (-b * c) c⁻¹ := by
  ext x; simp only [qMeixnerDMinus_apply, qMeixnerD_apply]; field_simp [hc]; ring
lemma qMeixnerPMinus_eq (q b c : ℝ) : qMeixnerPMinus q b c = qMeixnerP q (-b * c) c⁻¹ := by
  ext n x; simp only [qMeixnerPMinus_apply, qMeixnerP_apply, inv_inv]
lemma qMeixner_intertwine_prod (q b c : ℝ) (x : ℕ) :
    qMeixnerB q b c x * qMeixnerD q b c (x + 1) =
      c ^ 2 * (qMeixnerBMinus q b c x * qMeixnerDMinus q b (x + 1)) := by
  simp only [qMeixnerB_apply, qMeixnerD_apply, qMeixnerBMinus_apply, qMeixnerDMinus_apply]
  by_cases hc : c = 0 <;> [simp [hc]; field_simp [hc]]
lemma qMeixner_intertwine_sum (q b : ℝ) {c : ℝ} (hc : c ≠ 0) (x : ℕ) :
    qMeixnerB q b c x + qMeixnerD q b c x +
        c * (qMeixnerBMinus q b c x + qMeixnerDMinus q b x) = 1 + c := by
  simp only [qMeixnerB_apply, qMeixnerD_apply, qMeixnerBMinus_apply, qMeixnerDMinus_apply]
  rw [pow_succ q x]; field_simp [hc]; ring

/-- $q$-Charlier birth rate `B(x) = a q^x`. -/
def qCharlierB (q a : ℝ) (x : ℕ) : ℝ := a * q ^ x
lemma qCharlierB_def (q a : ℝ) : qCharlierB q a = fun x ↦ a * q ^ x := by rfl
@[simp, grind =] lemma qCharlierB_apply (q a : ℝ) (x : ℕ) :
    qCharlierB q a x = a * q ^ x := by rfl

/-- $q$-Charlier death rate `D(x) = 1 - q^x`. -/
def qCharlierD (q : ℝ) (x : ℕ) : ℝ := 1 - q ^ x
lemma qCharlierD_def (q : ℝ) : qCharlierD q = fun x ↦ 1 - q ^ x := by rfl
@[simp, grind =] lemma qCharlierD_apply (q : ℝ) (x : ℕ) : qCharlierD q x = 1 - q ^ x := by rfl

/-- Partner $q$-Charlier birth rate `B^{(-)}(x) = a⁻¹ q^x`. -/
noncomputable def qCharlierBMinus (q a : ℝ) (x : ℕ) : ℝ := a⁻¹ * q ^ x
lemma qCharlierBMinus_def (q a : ℝ) : qCharlierBMinus q a = fun x ↦ a⁻¹ * q ^ x := by rfl
@[simp, grind =] lemma qCharlierBMinus_apply (q a : ℝ) (x : ℕ) :
    qCharlierBMinus q a x = a⁻¹ * q ^ x := by rfl

/-- Partner $q$-Charlier death rate `D^{(-)}(x) = 1 - q^x`. -/
def qCharlierDMinus (q : ℝ) (x : ℕ) : ℝ := 1 - q ^ x
lemma qCharlierDMinus_def (q : ℝ) : qCharlierDMinus q = fun x ↦ 1 - q ^ x := by rfl
@[simp, grind =] lemma qCharlierDMinus_apply (q : ℝ) (x : ℕ) :
    qCharlierDMinus q x = 1 - q ^ x := by rfl

/-- Primary $q$-Charlier polynomial `\check P_n(x)`. -/
noncomputable def qCharlierP (q a : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) 0 q (-a⁻¹ * q ^ (n + 1))
lemma qCharlierP_def (q a : ℝ) : qCharlierP q a = fun n x ↦
    QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) 0 q (-a⁻¹ * q ^ (n + 1)) := by rfl
@[simp, grind =] lemma qCharlierP_apply (q a : ℝ) (n x : ℕ) : qCharlierP q a n x =
    QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) 0 q (-a⁻¹ * q ^ (n + 1)) := by rfl

/-- Partner $q$-Charlier polynomial `\check P_n^{(-)}(x)`. -/
noncomputable def qCharlierPMinus (q a : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) 0 q (-a * q ^ (n + 1))
lemma qCharlierPMinus_def (q a : ℝ) : qCharlierPMinus q a = fun n x ↦
    QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) 0 q (-a * q ^ (n + 1)) := by rfl
@[simp, grind =] lemma qCharlierPMinus_apply (q a : ℝ) (n x : ℕ) : qCharlierPMinus q a n x =
    QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) 0 q (-a * q ^ (n + 1)) := by rfl

/-- Primary $q$-Charlier normalization constant `d_n` (`\eqref{qCsupeig}`). -/
noncomputable def qCharlierDNorm (q a : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (q ^ n / (qPochhammer q q n * qPochhammer (-a⁻¹ * q) q n) * (qPochhammerInf (-a) q)⁻¹)
lemma qCharlierDNorm_def (q a : ℝ) : qCharlierDNorm q a = fun n ↦
    Real.sqrt (q ^ n / (qPochhammer q q n * qPochhammer (-a⁻¹ * q) q n) *
      (qPochhammerInf (-a) q)⁻¹) := by rfl
@[simp, grind =] lemma qCharlierDNorm_apply (q a : ℝ) (n : ℕ) : qCharlierDNorm q a n =
    Real.sqrt (q ^ n / (qPochhammer q q n * qPochhammer (-a⁻¹ * q) q n) *
      (qPochhammerInf (-a) q)⁻¹) := by rfl

/-- Partner $q$-Charlier normalization constant `d_n^{(-)}`. -/
noncomputable def qCharlierDMinusNorm (q a : ℝ) (n : ℕ) : ℝ := qCharlierDNorm q a⁻¹ n
lemma qCharlierDMinusNorm_def (q a : ℝ) :
    qCharlierDMinusNorm q a = fun n ↦ qCharlierDNorm q a⁻¹ n := by rfl
@[simp, grind =] lemma qCharlierDMinusNorm_apply (q a : ℝ) (n : ℕ) :
    qCharlierDMinusNorm q a n = qCharlierDNorm q a⁻¹ n := by rfl

lemma qCharlierB_eq_qMeixner (q a : ℝ) : qCharlierB q a = qMeixnerB q 0 a := by ext; simp
lemma qCharlierD_eq_qMeixner (q a : ℝ) : qCharlierD q = qMeixnerD q 0 a := by ext; simp
lemma qCharlierBMinus_eq_qMeixner (q a : ℝ) : qCharlierBMinus q a = qMeixnerBMinus q 0 a := by
  ext; simp
lemma qCharlierDMinus_eq_qMeixner (q : ℝ) : qCharlierDMinus q = qMeixnerDMinus q 0 := by ext; simp
lemma qCharlierP_eq_qMeixner (q a : ℝ) : qCharlierP q a = qMeixnerP q 0 a := by ext; simp
lemma qCharlierPMinus_eq_qMeixner (q a : ℝ) : qCharlierPMinus q a = qMeixnerPMinus q 0 a := by
  ext; simp
lemma qCharlierDNorm_eq_qMeixner (q a : ℝ) : qCharlierDNorm q a = qMeixnerDNorm q 0 a := by
  ext; simp [div_eq_mul_inv]
lemma qCharlierDMinusNorm_eq_qMeixner (q a : ℝ) :
    qCharlierDMinusNorm q a = qMeixnerDMinusNorm q 0 a := by ext; simp [div_eq_mul_inv]

end Definitions

/-! ### 2. Generalized involution-invariant $q$-Meixner spectral core -/

section GeneralizedCore

private lemma mul_q_lt_one {u q : ℝ} (hu : u < q⁻¹) (hq0 : 0 < q) : u * q < 1 :=
  (mul_lt_mul_of_pos_right hu hq0).trans_eq (inv_mul_cancel₀ hq0.ne')

private lemma neg_mul_mul_q_lt_one {b c q : ℝ} (hbc : -(b * c) < q⁻¹) (hq0 : 0 < q) :
    -b * c * q < 1 := by rw [show -b * c * q = -(b * c) * q by ring]; exact mul_q_lt_one hbc hq0

private lemma one_sub_mul_pow_succ_pos {u q : ℝ} (hu : u < q⁻¹) (hq0 : 0 < q) (hq1 : q < 1)
    (x : ℕ) : 0 < 1 - u * q ^ (x + 1) := by
  rcases le_or_gt u 0 with hu0 | hu0
  · linarith [mul_nonpos_of_nonpos_of_nonneg hu0 (pow_nonneg hq0.le (x + 1))]
  · have h2 : u * q ^ (x + 1) ≤ u * q := by
      rw [pow_succ', ← mul_assoc]
      exact mul_le_of_le_one_right (mul_pos hu0 hq0).le (pow_le_one₀ hq0.le hq1.le)
    linarith [mul_q_lt_one hu hq0]

private lemma qPochhammerInf_pos_of_lt_one {a q : ℝ} (ha : a < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < qPochhammerInf a q := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hne : qPochhammerInf a q ≠ 0 := qPochhammerInf_ne_zero hq fun k _ ↦ by
    rcases le_or_gt a 0 with ha0 | ha0
    · linarith [mul_nonpos_of_nonpos_of_nonneg ha0 (pow_nonneg hq0.le k)]
    · linarith [mul_le_of_le_one_right ha0.le (pow_le_one₀ hq0.le hq1.le : q ^ k ≤ 1)]
  exact lt_of_le_of_ne (ge_of_tendsto (tendsto_qPochhammer hq a)
    (Filter.Eventually.of_forall fun m ↦ (qPochhammer_pos ha hq0.le hq1.le m).le)) hne.symm

private lemma tri_succ (x : ℕ) : (x + 1) * x / 2 = x * (x - 1) / 2 + x := by
  rcases x with _ | k <;> [simp; rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) =
    (k + 1) * k + 2 * (k + 1) by ring, Nat.add_mul_div_left _ _ two_pos]]

private lemma summable_pow_mul_pow_tri {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 ≤ r) :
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
          pow_le_pow_left₀ (mul_nonneg hr (pow_nonneg hq0.le K)) (hK K le_rfl).le (n + (2 * K + 1))

private lemma qMeixnerGen_isNatContBDRates {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    (hb : b < q⁻¹) (hbc : -(b * c) < q⁻¹) :
    IsNatContBDRates (qMeixnerB q b c) (qMeixnerD q b c) := by
  refine isNatContBDRates_iff.mpr ⟨by simp, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · exact mul_pos (mul_pos hc (pow_pos hq0 x)) (one_sub_mul_pow_succ_pos hb hq0 hq1 x)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx
    rw [qMeixnerD_apply, show 1 + b * c * q ^ (k + 1) = 1 - (-b * c) * q ^ (k + 1) by ring]
    exact mul_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)))
      (one_sub_mul_pow_succ_pos (by linarith) hq0 hq1 k)

private lemma qMeixnerGen_natPhi0_sq {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    (hb : b < q⁻¹) (hbc : -(b * c) < q⁻¹) (x : ℕ) :
    (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x) ^ 2 =
      (qPochhammer (b * q) q x / (qPochhammer q q x * qPochhammer (-b * c * q) q x)) *
        c ^ x * q ^ (x * (x - 1) / 2) := by
  rw [(qMeixnerGen_isNatContBDRates hq0 hq1 hc hb hbc).natPhi0_sq x]
  induction x with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, qMeixnerB_apply, qMeixnerD_apply, qPochhammer_succ,
      qPochhammer_succ, qPochhammer_succ, pow_succ c k, Nat.add_sub_cancel, tri_succ k,
      pow_add q (k * (k - 1) / 2) k]
    have hq1_ne : 1 - q * q ^ k ≠ 0 := by
      rw [← pow_succ']; exact (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))).ne'
    have hbc_ne : 1 - -b * c * q * q ^ k ≠ 0 := by
      rw [show 1 - -b * c * q * q ^ k = 1 - (-b * c) * q ^ (k + 1) by rw [pow_succ']; ring]
      exact (one_sub_mul_pow_succ_pos (by linarith) hq0 hq1 k).ne'
    have hq_ne := (qPochhammer_pos hq1 hq0.le hq1.le k).ne'
    have hbc_k := (qPochhammer_pos (neg_mul_mul_q_lt_one hbc hq0) hq0.le hq1.le k).ne'
    rw [show 1 + b * c * q ^ (k + 1) = 1 - -b * c * q * q ^ k by rw [pow_succ']; ring,
      show 1 - q ^ (k + 1) = 1 - q * q ^ k by rw [pow_succ'],
      show 1 - b * q ^ (k + 1) = 1 - b * q * q ^ k by rw [pow_succ']; ring]
    field_simp [hq1_ne, hbc_ne, hq_ne, hbc_k]

private lemma qMeixnerGen_diff_eq {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    (hb : b < q⁻¹) (n x : ℕ) :
    natDiffOp (qMeixnerB q b c) (qMeixnerD q b c) (qMeixnerP q b c n) x =
      qMeixnerE q n * qMeixnerP q b c n x := by
  simpa only [natDiffOp_apply, qMeixnerB_apply, qMeixnerD_apply, qMeixnerP_apply, qMeixnerE_apply]
    using QCalculus.phi21_qMeixner_diff_eq (b := b) (c := c) (q := q) hq0.ne' hc.ne'
      (qPochhammer_pos hq1 hq0.le hq1.le n).ne'
      (qPochhammer_pos (mul_q_lt_one hb hq0) hq0.le hq1.le n).ne' x

private lemma qMeixnerGen_memℓp {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    (hb : b < q⁻¹) (hbc : -(b * c) < q⁻¹) (n : ℕ) :
    Memℓp (fun x ↦ natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x * qMeixnerP q b c n x) 2 := by
  rw [memℓp_two_iff_summable_sq]
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hden_lim := (tendsto_qPochhammer hq_norm (b * q)).div
    ((tendsto_qPochhammer hq_norm q).mul (tendsto_qPochhammer hq_norm (-b * c * q)))
    (mul_ne_zero (qPochhammerInf_pos_of_lt_one hq1 hq0 hq1).ne'
      (qPochhammerInf_pos_of_lt_one (neg_mul_mul_q_lt_one hbc hq0) hq0 hq1).ne')
  obtain ⟨M, hM⟩ := hden_lim.bddAbove_range
  have hM_nn : 0 ≤ M := by
    have h0 := hM ⟨0, rfl⟩; simp only [Pi.div_apply, qPochhammer_zero, mul_one, div_one] at h0
    linarith
  have hpoch_le : ∀ x k : ℕ, k ≤ n →
      |qPochhammer ((q ^ x)⁻¹) q k| ≤ 2 ^ n * ((q⁻¹) ^ n) ^ x := fun x k hkn ↦ by
    have hqinv : (1 : ℝ) ≤ (q ^ x)⁻¹ :=
      (one_le_inv₀ (pow_pos hq0 x)).mpr (pow_le_one₀ hq0.le hq1.le)
    have hpk : |qPochhammer ((q ^ x)⁻¹) q k| ≤ (2 * (q ^ x)⁻¹) ^ k := by
      induction k with
      | zero => simp
      | succ j ih =>
        rw [qPochhammer_succ, abs_mul, pow_succ]
        refine mul_le_mul (ih (by omega)) ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
        rw [abs_one, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hq0.le x)),
          abs_of_nonneg (pow_nonneg hq0.le j)]
        linarith [mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg hq0.le x))
          (pow_le_one₀ hq0.le hq1.le : q ^ j ≤ 1)]
    calc |qPochhammer ((q ^ x)⁻¹) q k| ≤ (2 * (q ^ x)⁻¹) ^ k := hpk
      _ ≤ (2 * (q ^ x)⁻¹) ^ n := pow_le_pow_right₀ (by linarith) hkn
      _ = 2 ^ n * ((q⁻¹) ^ n) ^ x := by simp only [mul_pow, inv_pow, ← pow_mul, mul_comm x n]
  let coeff : ℕ → ℝ := fun k ↦ qPochhammer ((q ^ n)⁻¹) q k /
    (qPochhammer q q k * qPochhammer (b * q) q k) * (-c⁻¹ * q ^ (n + 1)) ^ k
  set A : ℝ := ∑ k ∈ Finset.range (n + 1), |coeff k| * 2 ^ n
  have hP_le : ∀ x : ℕ, (qMeixnerP q b c n x) ^ 2 ≤ A ^ 2 * ((q⁻¹) ^ (2 * n)) ^ x := fun x ↦ by
    have habs : |qMeixnerP q b c n x| ≤ A * ((q⁻¹) ^ n) ^ x := by
      rw [qMeixnerP_apply, QCalculus.phi21_inv_pow_eq_sum_range hq0.ne']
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
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
    ((summable_pow_mul_pow_tri hq0 hq1 (r := c * (q⁻¹) ^ (2 * n)) (by positivity)).mul_left
      (M * A ^ 2))
  rw [mul_pow, qMeixnerGen_natPhi0_sq hq0 hq1 hc hb hbc x]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM ⟨x, rfl⟩)
    (pow_nonneg hc.le x)) (pow_nonneg hq0.le (x * (x - 1) / 2))
  calc _ ≤ (M * c ^ x * q ^ (x * (x - 1) / 2)) * (A ^ 2 * ((q⁻¹) ^ (2 * n)) ^ x) :=
        mul_le_mul h1 (hP_le x) (sq_nonneg _) (by positivity)
    _ = M * A ^ 2 * ((c * (q⁻¹) ^ (2 * n)) ^ x * q ^ (x * (x - 1) / 2)) := by rw [mul_pow]; ring

private lemma qMeixnerGen_tsum_natPhi0_sq {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    (hb : b < q⁻¹) (hbc : -(b * c) < q⁻¹) :
    ∑' x, (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x) ^ 2 =
      qPochhammerInf (-c) q / qPochhammerInf (-b * c * q) q := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have h := QCalculus.tsum_confluent_qGauss (b * q) (-c) hq
    (by rw [show b * q * -c = -b * c * q by ring]
        exact (qPochhammerInf_pos_of_lt_one (neg_mul_mul_q_lt_one hbc hq0) hq0 hq1).ne')
  rw [show b * q * -c = -b * c * q by ring] at h; rw [← h]
  refine tsum_congr fun x ↦ ?_
  rw [qMeixnerGen_natPhi0_sq hq0 hq1 hc hb hbc x, Nat.choose_two_right]
  have hpow : (-1 : ℝ) ^ x * (-c) ^ x = c ^ x := by rw [← mul_pow, neg_one_mul, neg_neg]
  rw [← hpow]; ring

private lemma qMeixnerGen_dNorm_pos {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    (hb : b < q⁻¹) (hbc : -(b * c) < q⁻¹) (n : ℕ) : 0 < qMeixnerDNorm q b c n := by
  have hcq : -c⁻¹ * q < 1 := by linarith [mul_pos (inv_pos.mpr hc) hq0]
  rw [qMeixnerDNorm_apply]
  exact Real.sqrt_pos.mpr (mul_pos
    (div_pos (mul_pos (pow_pos hq0 n) (qPochhammer_pos (mul_q_lt_one hb hq0) hq0.le hq1.le n))
      (mul_pos (qPochhammer_pos hq1 hq0.le hq1.le n) (qPochhammer_pos hcq hq0.le hq1.le n)))
    (div_pos (qPochhammerInf_pos_of_lt_one (neg_mul_mul_q_lt_one hbc hq0) hq0 hq1)
      (qPochhammerInf_pos_of_lt_one (by linarith) hq0 hq1)))

private lemma qMeixnerGen_dNorm_sq {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    (hb : b < q⁻¹) (hbc : -(b * c) < q⁻¹) (n : ℕ) :
    (qMeixnerDNorm q b c n) ^ 2 =
      q ^ n * qPochhammer (b * q) q n / (qPochhammer q q n * qPochhammer (-c⁻¹ * q) q n) *
        (qPochhammerInf (-b * c * q) q / qPochhammerInf (-c) q) := by
  have hpos := qMeixnerGen_dNorm_pos hq0 hq1 hc hb hbc n
  rw [qMeixnerDNorm_apply] at hpos ⊢; exact Real.sq_sqrt (Real.sqrt_pos.mp hpos).le

private lemma qMeixnerGen_orth_and_norm {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    (hb : b < q⁻¹) (hbc : -(b * c) < q⁻¹) :
    (∀ m n, m ≠ n →
      ∑' x, (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x * qMeixnerP q b c m x) *
        (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x * qMeixnerP q b c n x) = 0) ∧
    (∀ n, (qMeixnerDNorm q b c n) ^ 2 *
      ∑' x, (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x * qMeixnerP q b c n x) ^ 2 = 1) := by
  have hBD := qMeixnerGen_isNatContBDRates hq0 hq1 hc hb hbc
  have hBDm : IsNatContBDRates (qMeixnerBMinus q b c) (qMeixnerDMinus q b) := by
    rw [qMeixnerBMinus_eq, qMeixnerDMinus_eq _ _ hc.ne']
    exact qMeixnerGen_isNatContBDRates hq0 hq1 (inv_pos.mpr hc) (by linarith)
      (by simpa [hc.ne'] using hb)
  have hBle := (natTwoComponent_rate_bounds hBD hBDm hc (qMeixner_intertwine_sum q b hc.ne')).2.1
  have hmem := qMeixnerGen_memℓp hq0 hq1 hc hb hbc; have heig := qMeixnerGen_diff_eq hq0 hq1 hc hb
  have hEinj : Function.Injective (qMeixnerE q) := fun m n h ↦
    (pow_right_strictAnti₀ hq0 hq1).injective (by simp only [qMeixnerE_apply] at h; linarith)
  have horth : ∀ m n, m ≠ n → ∑' x, (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x *
      qMeixnerP q b c m x) * (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x *
      qMeixnerP q b c n x) = 0 := fun m n hne ↦ by
    simpa only [show ∀ x, (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x) ^ 2 *
        qMeixnerP q b c m x * qMeixnerP q b c n x = (natPhi0 (qMeixnerB q b c)
        (qMeixnerD q b c) x * qMeixnerP q b c m x) * (natPhi0 (qMeixnerB q b c)
        (qMeixnerD q b c) x * qMeixnerP q b c n x) from fun x ↦ by ring] using
      hBD.tsum_natPhi0_sq_mul_eq_zero_of_natDiffOp_eq hBle (hmem m) (hmem n)
        (heig m) (heig n) fun hE ↦ hne (hEinj hE)
  refine ⟨horth, fun n ↦ ?_⟩
  let A : ℕ → ℝ := fun k ↦ -c * (1 - b * q ^ (k + 1)) / q ^ (2 * k + 1)
  let C : ℕ → ℝ := fun k ↦ -(1 - q ^ k) * (c + q ^ k) / q ^ (2 * k)
  have hA_ne : ∀ k, A k ≠ 0 := fun k ↦ div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc.ne')
    (one_sub_mul_pow_succ_pos hb hq0 hq1 k).ne') (pow_ne_zero _ hq0.ne')
  have hrec : ∀ k x, qMeixnerEta q x * qMeixnerP q b c k x =
      A k * (qMeixnerP q b c (k + 1) x - qMeixnerP q b c k x) +
        C k * (qMeixnerP q b c (k - 1) x - qMeixnerP q b c k x) := fun k x ↦
    (QCalculus.phi21_qMeixner_rec_eq (b := b) (c := c) (q := q) hq0.ne' hc.ne'
      (qPochhammer_pos hq1 hq0.le hq1.le (k + 1)).ne'
      (qPochhammer_pos (mul_q_lt_one hb hq0) hq0.le hq1.le (k + 1)).ne' x).symm
  have hprod_eq : (∏ k ∈ Finset.range n, (C (k + 1) / A k)) * (qMeixnerDNorm q b c n) ^ 2 =
      (qMeixnerDNorm q b c 0) ^ 2 := by
    induction n with
    | zero => simp
    | succ k ih =>
      have h3 := (one_sub_mul_pow_succ_pos hb hq0 hq1 k).ne'
      have h4 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))).ne'
      have h5 := (add_pos hc (pow_pos hq0 (k + 1))).ne'
      have h1_c : 1 - -c⁻¹ * q * q ^ k = c⁻¹ * (c + q ^ (k + 1)) := by
        rw [pow_succ']; field_simp [hc.ne']; ring
      have hratio : (qMeixnerDNorm q b c (k + 1)) ^ 2 = (qMeixnerDNorm q b c k) ^ 2 *
          (q * (1 - b * q ^ (k + 1)) / ((1 - q ^ (k + 1)) * (1 - -c⁻¹ * q * q ^ k))) := by
        rw [qMeixnerGen_dNorm_sq hq0 hq1 hc hb hbc k,
          qMeixnerGen_dNorm_sq hq0 hq1 hc hb hbc (k + 1), qPochhammer_succ (b * q) q k,
          qPochhammer_succ q q k, qPochhammer_succ (-c⁻¹ * q) q k, pow_succ q k,
          show 1 - b * q * q ^ k = 1 - b * q ^ (k + 1) by rw [pow_succ']; ring,
          show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ']]
        simp only [div_eq_mul_inv, mul_inv]; ring
      have hfac : C (k + 1) / A k *
          (q * (1 - b * q ^ (k + 1)) / ((1 - q ^ (k + 1)) * (1 - -c⁻¹ * q * q ^ k))) = 1 := by
        dsimp [A, C]; rw [h1_c, show q ^ (2 * (k + 1)) = q ^ (2 * k + 1) * q by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]]
        have hqpow : q ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hq0.ne'
        generalize 1 - b * q ^ (k + 1) = u at h3 ⊢; generalize 1 - q ^ (k + 1) = v at h4 ⊢
        generalize c + q ^ (k + 1) = w at h5 ⊢; generalize q ^ (2 * k + 1) = p at hqpow ⊢
        field_simp [hq0.ne', hc.ne', h3, h4, h5, hqpow]
      calc (∏ j ∈ Finset.range (k + 1), C (j + 1) / A j) * (qMeixnerDNorm q b c (k + 1)) ^ 2
          = ((∏ j ∈ Finset.range k, C (j + 1) / A j) * (qMeixnerDNorm q b c k) ^ 2) *
              (C (k + 1) / A k * (q * (1 - b * q ^ (k + 1)) /
                ((1 - q ^ (k + 1)) * (1 - -c⁻¹ * q * q ^ k)))) := by
            rw [Finset.prod_range_succ, hratio]; ring
        _ = (qMeixnerDNorm q b c 0) ^ 2 := by rw [ih, hfac, mul_one]
  have hd0_z : (qMeixnerDNorm q b c 0) ^ 2 *
      ∑' x, (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x) ^ 2 = 1 := by
    rw [qMeixnerGen_dNorm_sq hq0 hq1 hc hb hbc 0, qMeixnerGen_tsum_natPhi0_sq hq0 hq1 hc hb hbc]
    simp only [pow_zero, qPochhammer_zero, mul_one, div_one, one_mul]
    rw [div_mul_div_cancel₀ (qPochhammerInf_pos_of_lt_one (a := -c) (by linarith) hq0 hq1).ne',
      div_self (qPochhammerInf_pos_of_lt_one (neg_mul_mul_q_lt_one hbc hq0) hq0 hq1).ne']
  have hnorm_rec := (tsum_sq_mul_eq_of_threeTermRecurrence
    (fun x ↦ by simp [qMeixnerP_apply]) hA_ne hrec hmem horth).2 n
  rw [hnorm_rec, ← mul_assoc, mul_comm ((qMeixnerDNorm q b c n) ^ 2), hprod_eq, hd0_z]

private lemma qMeixnerGen_Wm_eq {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    (hb : b < q⁻¹) (hbc : -(b * c) < q⁻¹) (x y : ℕ) :
    (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x *
        natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x) *
      (natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) y /
        natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) y) =
      (-1 : ℝ) ^ (x + y) * (q ^ (x * (x - 1) / 2) / qPochhammer q q x) *
        (c⁻¹ ^ y * qPochhammer (-b * c * q) q y / qPochhammer (b * q) q y) := by
  have hBD := qMeixnerGen_isNatContBDRates hq0 hq1 hc hb hbc
  have hbc_m : -(-b * c * c⁻¹) < q⁻¹ := by simpa [hc.ne'] using hb
  have hBDm := qMeixnerGen_isNatContBDRates hq0 hq1 (inv_pos.mpr hc) (b := -b * c)
    (by linarith) hbc_m
  rw [← qMeixnerBMinus_eq, ← qMeixnerDMinus_eq _ _ hc.ne'] at hBDm
  have hphim_sq : ∀ z, (natPhi0 (qMeixnerBMinus q b c) (qMeixnerDMinus q b) z) ^ 2 =
      (qPochhammer (-b * c * q) q z / (qPochhammer q q z * qPochhammer (b * q) q z)) *
        c⁻¹ ^ z * q ^ (z * (z - 1) / 2) := fun z ↦ by
    rw [qMeixnerBMinus_eq, qMeixnerDMinus_eq _ _ hc.ne',
      qMeixnerGen_natPhi0_sq hq0 hq1 (inv_pos.mpr hc) (b := -b * c) (by linarith) hbc_m z]
    simp [hc.ne']
  have h1 (z : ℕ) := (qPochhammer_pos (mul_q_lt_one hb hq0) hq0.le hq1.le z).ne'
  have h2 (z : ℕ) := (qPochhammer_pos (neg_mul_mul_q_lt_one hbc hq0) hq0.le hq1.le z).ne'
  have h2' (z : ℕ) : qPochhammer (-(b * q * c)) q z ≠ 0 := by
    rw [show -(b * q * c) = -b * c * q by ring]; exact h2 z
  have h3 (z : ℕ) := (qPochhammer_pos hq1 hq0.le hq1.le z).ne'
  have hprod_x : natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x *
      natPhi0 (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x =
      q ^ (x * (x - 1) / 2) / qPochhammer q q x := by
    refine (sq_eq_sq₀ (mul_pos (hBD.natPhi0_pos x) (hBDm.natPhi0_pos x)).le
      (div_pos (pow_pos hq0 _) (qPochhammer_pos hq1 hq0.le hq1.le x)).le).mp ?_
    rw [mul_pow, qMeixnerGen_natPhi0_sq hq0 hq1 hc hb hbc x, hphim_sq x, inv_pow, div_pow,
      ← pow_mul]
    field_simp [hc.ne', h1 x, h2 x, h2' x, h3 x]; ring
  have hdiv_y : natPhi0 (qMeixnerBMinus q b c) (qMeixnerDMinus q b) y /
      natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) y =
      c⁻¹ ^ y * qPochhammer (-b * c * q) q y / qPochhammer (b * q) q y := by
    refine (sq_eq_sq₀ (div_pos (hBDm.natPhi0_pos y) (hBD.natPhi0_pos y)).le
      (div_nonneg (mul_nonneg (pow_nonneg (inv_pos.mpr hc).le _)
        (qPochhammer_pos (neg_mul_mul_q_lt_one hbc hq0) hq0.le hq1.le y).le)
        (qPochhammer_pos (mul_q_lt_one hb hq0) hq0.le hq1.le y).le)).mp ?_
    rw [div_pow, hphim_sq y, qMeixnerGen_natPhi0_sq hq0 hq1 hc hb hbc y, inv_pow, div_pow, mul_pow]
    field_simp [hc.ne', h1 y, h2 y, h2' y, h3 y, pow_ne_zero (y * (y - 1) / 2) hq0.ne']
  simp only [natPhi0Minus_apply]; rw [← hprod_x, ← hdiv_y, pow_add]; ring

private lemma qMeixnerGen_completeness {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 ≤ b) (hbq : b < q⁻¹) (hc : 0 < c) :
    Summable (fun n ↦ (qMeixnerDNorm q b c n) ^ 2) ∧
    Summable (fun n ↦ (qMeixnerDMinusNorm q b c n) ^ 2) ∧
    (∑' n, (qMeixnerDNorm q b c n) ^ 2) + (∑' n, (qMeixnerDMinusNorm q b c n) ^ 2) = 1 := by
  have hbc : -(b * c) < q⁻¹ := by linarith [mul_nonneg hb0 hc.le, inv_pos.mpr hq0]
  have hd_sq := fun n ↦ qMeixnerGen_dNorm_sq hq0 hq1 hc hbq hbc n
  have hdm_sq : ∀ n, (qMeixnerDMinusNorm q b c n) ^ 2 =
      q ^ n * qPochhammer (-b * c * q) q n / (qPochhammer q q n * qPochhammer (-c * q) q n) *
        (qPochhammerInf (b * q) q / qPochhammerInf (-c⁻¹) q) := fun n ↦ by
    rw [qMeixnerDMinusNorm_apply, qMeixnerGen_dNorm_sq hq0 hq1 (inv_pos.mpr hc)
      (b := -b * c) (by linarith) (by simpa [hc.ne'] using hbq) n]
    simp [hc.ne']
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    have hσ := (qPochhammerInf_pos_of_lt_one (a := -c) (by linarith) hq0 hq1).ne'
    have hσ_inv := (qPochhammerInf_pos_of_lt_one
      (a := (-c)⁻¹) (by rw [inv_neg]; linarith [inv_pos.mpr hc]) hq0 hq1).ne'
    have hf1 : (fun n ↦ (qMeixnerDNorm q 0 c n) ^ 2) = fun n ↦
        (qPochhammerInf (-c) q)⁻¹ * (q ^ n / (qPochhammer q q n * qPochhammer (q / -c) q n)) :=
      funext fun n ↦ by rw [hd_sq n]; simp [div_eq_mul_inv, mul_comm q c⁻¹]; ring
    have hf2 : (fun n ↦ (qMeixnerDMinusNorm q 0 c n) ^ 2) = fun n ↦
        (qPochhammerInf (-c)⁻¹ q)⁻¹ * (q ^ n / (qPochhammer q q n * qPochhammer (-c * q) q n)) :=
      funext fun n ↦ by rw [hdm_sq n]; simp [div_eq_mul_inv]; ring
    rw [hf1, hf2]
    refine ⟨(QCalculus.summable_jackson_qBeta_confluent_left (q := q) (σ := -c) hq hσ_inv).mul_left
        _,
      (QCalculus.summable_jackson_qBeta_confluent_right (q := q) (σ := -c) hq hσ).mul_left _, ?_⟩
    rw [tsum_mul_left, tsum_mul_left]
    exact QCalculus.tsum_jackson_qBeta_confluent (q := q) (σ := -c) hq
      (neg_ne_zero.mpr hc.ne') hσ hσ_inv
  · have hbc_neg : -b * c < 0 := by linarith [mul_pos hb_pos hc]
    have hbb1 : b * (-b * c)⁻¹ = -c⁻¹ := by field_simp [hb_pos.ne', hc.ne']
    have hbb2 : b⁻¹ * (-b * c) = -c := by field_simp [hb_pos.ne']
    have hf1 : (fun n ↦ (qMeixnerDNorm q b c n) ^ 2) = fun n ↦
        (qPochhammerInf (0 * q) q * qPochhammerInf (-b * c * q) q /
          (qPochhammerInf (b * 0 * q ^ 2) q * qPochhammerInf (b⁻¹ * (-b * c)) q)) *
        (q ^ n * (qPochhammer (b * q) q n * qPochhammer (b * 0 * (-b * c)⁻¹ * q) q n) /
          (qPochhammer q q n * qPochhammer (b * (-b * c)⁻¹ * q) q n)) :=
      funext fun n ↦ by rw [hd_sq n, hbb1, hbb2]; simp; ring
    have hf2 : (fun n ↦ (qMeixnerDMinusNorm q b c n) ^ 2) = fun n ↦
        (qPochhammerInf (b * q) q * qPochhammerInf (b * 0 * (-b * c)⁻¹ * q) q /
          (qPochhammerInf (b * 0 * q ^ 2) q * qPochhammerInf (b * (-b * c)⁻¹) q)) *
        (q ^ n * (qPochhammer (0 * q) q n * qPochhammer (-b * c * q) q n) /
          (qPochhammer q q n * qPochhammer (b⁻¹ * (-b * c) * q) q n)) :=
      funext fun n ↦ by rw [hdm_sq n, hbb1, hbb2]; simp; ring
    rw [hf1, hf2]
    refine ⟨((QCalculus.summable_jackson_qBeta_two_series_left (b := 0) (c := -b * c) hq0 hq1
        hb_pos hbc_neg).congr fun n ↦ by simp [div_eq_mul_inv]).mul_left _,
      ((QCalculus.summable_jackson_qBeta_two_series_right (b := 0) (c := -b * c) hq0 hq1
        hb_pos hbc_neg).congr fun n ↦ by simp [hb_pos.ne', div_eq_mul_inv]).mul_left _, ?_⟩
    rw [tsum_mul_left, tsum_mul_left]
    simpa only [mul_zero, zero_mul, qPochhammerInf_zero_left, qPochhammer_zero_left,
      one_mul, mul_one] using QCalculus.tsum_jackson_qBeta_two_series hq0 hq1 hb_pos hbq le_rfl
        (inv_pos.mpr hq0) hbc_neg

private lemma qMeixnerGen_isNatContBDRates_and_bounds {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 ≤ b) (hb : b < q⁻¹) (hc : 0 < c) :
    IsNatContBDRates (qMeixnerB q b c) (qMeixnerD q b c) ∧
    IsNatContBDRates (qMeixnerBMinus q b c) (qMeixnerDMinus q b) ∧
    (∀ x, qMeixnerB q b c x + qMeixnerD q b c x ≤ 1 + c) ∧
    (∀ x, qMeixnerBMinus q b c x + qMeixnerDMinus q b x ≤ c⁻¹ * (1 + c)) := by
  have hbc : -(b * c) < q⁻¹ := by linarith [mul_nonneg hb0 hc.le, inv_pos.mpr hq0]
  have hBD := qMeixnerGen_isNatContBDRates hq0 hq1 hc hb hbc
  have hBDm : IsNatContBDRates (qMeixnerBMinus q b c) (qMeixnerDMinus q b) := by
    rw [qMeixnerBMinus_eq, qMeixnerDMinus_eq _ _ hc.ne']
    exact qMeixnerGen_isNatContBDRates hq0 hq1 (inv_pos.mpr hc) (b := -b * c) (by linarith)
      (by simpa [hc.ne'] using hb)
  exact ⟨hBD, hBDm,
    (natTwoComponent_rate_bounds hBD hBDm hc (qMeixner_intertwine_sum q b hc.ne')).2⟩

private lemma qMeixnerGen_natPhi0_and_minus_sq {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 ≤ b) (hb : b < q⁻¹) (hc : 0 < c) (x : ℕ) :
    (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x) ^ 2 =
      (qPochhammer (b * q) q x / (qPochhammer q q x * qPochhammer (-b * c * q) q x)) *
        c ^ x * q ^ (x * (x - 1) / 2) ∧
    (natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x) ^ 2 =
      (qPochhammer (-b * c * q) q x / (qPochhammer q q x * qPochhammer (b * q) q x)) *
        c⁻¹ ^ x * q ^ (x * (x - 1) / 2) ∧
    0 < (-1 : ℝ) ^ x * natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x := by
  have hbc : -(b * c) < q⁻¹ := by linarith [mul_nonneg hb0 hc.le, inv_pos.mpr hq0]
  have hBDm := (qMeixnerGen_isNatContBDRates_and_bounds hq0 hq1 hb0 hb hc).2.1
  refine ⟨qMeixnerGen_natPhi0_sq hq0 hq1 hc hb hbc x, ?_,
    hBDm.neg_one_pow_mul_natPhi0Minus_pos x⟩
  rw [natPhi0Minus_sq, qMeixnerBMinus_eq, qMeixnerDMinus_eq _ _ hc.ne',
    qMeixnerGen_natPhi0_sq hq0 hq1 (inv_pos.mpr hc) (b := -b * c) (by linarith)
      (by simpa [hc.ne'] using hb) x]
  simp [hc.ne']

private lemma qMeixnerGen_E_props {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) :
    qMeixnerE q 0 = 0 ∧ (∀ n, 1 ≤ n → 0 < qMeixnerE q n) ∧ Function.Injective (qMeixnerE q) ∧
      (∀ n m, qMeixnerE q n ≠ (1 + c) - c * qMeixnerE q m) ∧
      (fun n ↦ (1 + c) - c * qMeixnerE q n) = qMeixnerEPrime q c ∧
      (fun n ↦ c⁻¹ * (1 + c) - c⁻¹ * qMeixnerE q n) = qMeixnerEPlusPrime q c := by
  refine ⟨by simp, fun n hn ↦ sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)), fun m n h ↦ ?_,
    fun n m h ↦ ?_, funext fun n ↦ by simp; ring, funext fun n ↦ by
      simp [qMeixnerE_apply, qMeixnerEPlusPrime_apply]; field_simp [hc.ne']; ring⟩
  · simp only [qMeixnerE_apply] at h; exact (pow_right_strictAnti₀ hq0 hq1).injective (by linarith)
  · simp only [qMeixnerE_apply] at h; linarith [pow_pos hq0 n, mul_pos hc (pow_pos hq0 m)]

private lemma qMeixnerGen_setup {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 ≤ b) (hb : b < q⁻¹) (hc : 0 < c) :
    IsNatContBDRates (qMeixnerB q b c) (qMeixnerD q b c) ∧
    IsNatContBDRates (qMeixnerBMinus q b c) (qMeixnerDMinus q b) ∧
    (∀ x, qMeixnerB q b c x + qMeixnerD q b c x ≤ 1 + c) ∧
    (∀ x, qMeixnerBMinus q b c x + qMeixnerDMinus q b x ≤ c⁻¹ * (1 + c)) ∧
    ((∀ x, qMeixnerP q b c 0 x = 1) ∧ (∀ n, qMeixnerP q b c n 0 = 1) ∧
      (∀ n x, natDiffOp (qMeixnerB q b c) (qMeixnerD q b c) (qMeixnerP q b c n) x =
        qMeixnerE q n * qMeixnerP q b c n x)) ∧
    ((∀ x, qMeixnerPMinus q b c 0 x = 1) ∧ (∀ n, qMeixnerPMinus q b c n 0 = 1) ∧
      (∀ n x, natDiffOp (qMeixnerBMinus q b c) (qMeixnerDMinus q b) (qMeixnerPMinus q b c n) x =
        qMeixnerE q n * qMeixnerPMinus q b c n x)) ∧
    (qMeixnerE q 0 = 0 ∧ (∀ n, 1 ≤ n → 0 < qMeixnerE q n) ∧ Function.Injective (qMeixnerE q) ∧
      (∀ n m, qMeixnerE q n ≠ (1 + c) - c * qMeixnerE q m) ∧
      (fun n ↦ (1 + c) - c * qMeixnerE q n) = qMeixnerEPrime q c ∧
      (fun n ↦ c⁻¹ * (1 + c) - c⁻¹ * qMeixnerE q n) = qMeixnerEPlusPrime q c) ∧
    ((∀ n, 0 < qMeixnerDNorm q b c n) ∧ (∀ n, 0 < qMeixnerDMinusNorm q b c n) ∧
      (∀ n, Memℓp (fun x ↦ natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x *
        qMeixnerP q b c n x) 2) ∧
      (∀ n, (qMeixnerDNorm q b c n) ^ 2 *
        ∑' x, (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x * qMeixnerP q b c n x) ^ 2 = 1) ∧
      (∀ n, Memℓp (fun x ↦ natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x *
        qMeixnerPMinus q b c n x) 2) ∧
      (∀ n, (qMeixnerDMinusNorm q b c n) ^ 2 *
        ∑' x, (natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x *
          qMeixnerPMinus q b c n x) ^ 2 = 1)) ∧
    (Summable (fun n ↦ (qMeixnerDNorm q b c n) ^ 2) ∧
      Summable (fun n ↦ (qMeixnerDMinusNorm q b c n) ^ 2) ∧
      (∑' n, (qMeixnerDNorm q b c n) ^ 2) + (∑' n, (qMeixnerDMinusNorm q b c n) ^ 2) = 1) := by
  have hbc : -(b * c) < q⁻¹ := by linarith [mul_nonneg hb0 hc.le, inv_pos.mpr hq0]
  have hbm_inv : -(-b * c * c⁻¹) < q⁻¹ := by simpa [hc.ne'] using hb
  obtain ⟨hBD, hBDm, hBle, hBmle⟩ := qMeixnerGen_isNatContBDRates_and_bounds hq0 hq1 hb0 hb hc
  refine ⟨hBD, hBDm, hBle, hBmle,
    ⟨fun _ ↦ by simp [qMeixnerP_apply], fun _ ↦ by simp [qMeixnerP_apply],
      qMeixnerGen_diff_eq hq0 hq1 hc hb⟩,
    ⟨fun _ ↦ by simp [qMeixnerPMinus_apply], fun _ ↦ by simp [qMeixnerPMinus_apply], fun n x ↦ by
      rw [qMeixnerBMinus_eq, qMeixnerDMinus_eq _ _ hc.ne', qMeixnerPMinus_eq]
      exact qMeixnerGen_diff_eq hq0 hq1 (inv_pos.mpr hc) (by linarith) n x⟩,
    qMeixnerGen_E_props hq0 hq1 hc,
    ⟨qMeixnerGen_dNorm_pos hq0 hq1 hc hb hbc, fun n ↦ qMeixnerGen_dNorm_pos hq0 hq1
      (inv_pos.mpr hc) (b := -b * c) (by linarith) hbm_inv n, qMeixnerGen_memℓp hq0 hq1 hc hb hbc,
      (qMeixnerGen_orth_and_norm hq0 hq1 hc hb hbc).2, fun n ↦ by
        rw [memℓp_two_natPhi0Minus_mul_iff, qMeixnerBMinus_eq, qMeixnerDMinus_eq _ _ hc.ne',
          qMeixnerPMinus_eq]
        exact qMeixnerGen_memℓp hq0 hq1 (inv_pos.mpr hc) (b := -b * c) (by linarith) hbm_inv n,
      fun n ↦ by
        simp_rw [mul_pow, natPhi0Minus_sq, qMeixnerBMinus_eq, qMeixnerDMinus_eq _ _ hc.ne',
          qMeixnerPMinus_eq, ← mul_pow, qMeixnerDMinusNorm_apply]
        exact (qMeixnerGen_orth_and_norm hq0 hq1 (inv_pos.mpr hc) (b := -b * c) (by linarith)
          hbm_inv).2 n⟩,
    qMeixnerGen_completeness hq0 hq1 hb0 hb hc⟩

private lemma qMeixnerGen_orthogonality {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 ≤ b) (hb : b < q⁻¹) (hc : 0 < c) :
    (∀ n, 0 < qMeixnerDNorm q b c n) ∧ (∀ n, 0 < qMeixnerDMinusNorm q b c n) ∧
    (∀ n m, ∑' x, (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x * qMeixnerP q b c n x) *
        (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x * qMeixnerP q b c m x) =
      if n = m then ((qMeixnerDNorm q b c n) ^ 2)⁻¹ else 0) ∧
    (∀ n m, ∑' x,
        (natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x *
          qMeixnerPMinus q b c n x) *
        (natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x *
          qMeixnerPMinus q b c m x) =
      if n = m then ((qMeixnerDMinusNorm q b c n) ^ 2)⁻¹ else 0) ∧
    (∀ n m, ∑' x, (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x * qMeixnerP q b c n x) *
        (natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x *
          qMeixnerPMinus q b c m x) = 0) := by
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd, _⟩ := qMeixnerGen_setup hq0 hq1 hb0 hb hc
  exact ⟨hd.1, hd.2.1, natTwoComponent_orthogonality hBD hBDm hc (qMeixner_intertwine_prod q b c)
    (qMeixner_intertwine_sum q b hc.ne') hP.2.2 hPm.2.2 hE.2.2.1 hE.2.2.1 hE.2.2.2.1 hd.1 hd.2.1
    hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2⟩

end GeneralizedCore

/-! ### 3. $q$-Meixner birth-and-death process (`0 < q < 1`, `0 < b < q⁻¹`, `0 < c`) -/

section QMeixner

/-- Admissibility and uniform rate bounds for the $q$-Meixner primary and partner pairs. -/
theorem qMeixner_isNatContBDRates {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (hb : b < q⁻¹) (hc : 0 < c) :
    IsNatContBDRates (qMeixnerB q b c) (qMeixnerD q b c) ∧
    IsNatContBDRates (qMeixnerBMinus q b c) (qMeixnerDMinus q b) ∧
    (∀ x, qMeixnerB q b c x + qMeixnerD q b c x ≤ 1 + c) ∧
    (∀ x, qMeixnerBMinus q b c x + qMeixnerDMinus q b x ≤ c⁻¹ * (1 + c)) :=
  qMeixnerGen_isNatContBDRates_and_bounds hq0 hq1 hb0.le hb hc

/-- Explicit squared ground-state weights `\phi_0(x)^2`, `\phi_0^{(-)}(x)^2`, and sign
alternation `(-1)^x \phi_0^{(-)}(x) > 0` for $q$-Meixner (`\eqref{qMei}`, `\eqref{qMsup}`). -/
theorem qMeixner_natPhi0_sq {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (hb : b < q⁻¹) (hc : 0 < c) (x : ℕ) :
    (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x) ^ 2 =
      (qPochhammer (b * q) q x / (qPochhammer q q x * qPochhammer (-b * c * q) q x)) *
        c ^ x * q ^ (x * (x - 1) / 2) ∧
    (natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x) ^ 2 =
      (qPochhammer (-b * c * q) q x / (qPochhammer q q x * qPochhammer (b * q) q x)) *
        c⁻¹ ^ x * q ^ (x * (x - 1) / 2) ∧
    0 < (-1 : ℝ) ^ x * natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x :=
  qMeixnerGen_natPhi0_and_minus_sq hq0 hq1 hb0.le hb hc x

/-- Mutual and cross-orthogonality of the primary and partner $q$-Meixner eigenvectors
(`\eqref{qM:orthorel0}`–`\eqref{qM:orthorel2}`). -/
theorem qMeixner_orthogonality {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (hb : b < q⁻¹) (hc : 0 < c) :
    (∀ n, 0 < qMeixnerDNorm q b c n) ∧ (∀ n, 0 < qMeixnerDMinusNorm q b c n) ∧
    (∀ n m, ∑' x, (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x * qMeixnerP q b c n x) *
        (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x * qMeixnerP q b c m x) =
      if n = m then ((qMeixnerDNorm q b c n) ^ 2)⁻¹ else 0) ∧
    (∀ n m, ∑' x,
        (natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x *
          qMeixnerPMinus q b c n x) *
        (natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x *
          qMeixnerPMinus q b c m x) =
      if n = m then ((qMeixnerDMinusNorm q b c n) ^ 2)⁻¹ else 0) ∧
    (∀ n m, ∑' x, (natPhi0 (qMeixnerB q b c) (qMeixnerD q b c) x * qMeixnerP q b c n x) *
        (natPhi0Minus (qMeixnerBMinus q b c) (qMeixnerDMinus q b) x *
          qMeixnerPMinus q b c m x) = 0) :=
  qMeixnerGen_orthogonality hq0 hq1 hb0.le hb hc

/-- Completeness `\sum_n d_n^2 + \sum_n (d_n^{(-)})^2 = 1` for $q$-Meixner via Jackson's
`q`-beta two-series summation (`QCalculus.tsum_jackson_qBeta_two_series`). -/
theorem qMeixner_dNorm_completeness {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (hb : b < q⁻¹) (hc : 0 < c) :
    Summable (fun n ↦ (qMeixnerDNorm q b c n) ^ 2) ∧
    Summable (fun n ↦ (qMeixnerDMinusNorm q b c n) ^ 2) ∧
    (∑' n, (qMeixnerDNorm q b c n) ^ 2) + (∑' n, (qMeixnerDMinusNorm q b c n) ^ 2) = 1 :=
  qMeixnerGen_completeness hq0 hq1 hb0.le hb hc

/-- Continuous-time $q$-Meixner initial-value problem and transition probability
(`\label{theo51}`, `\eqref{cBDsolqM}`, `\eqref{cnqM}`, `\eqref{qMdualtranprob}`). -/
theorem qMeixner_contBD_ivp {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (hb : b < q⁻¹) (hc : 0 < c) :
    let B := qMeixnerB q b c; let D := qMeixnerD q b c; let Bminus := qMeixnerBMinus q b c
    let Dminus := qMeixnerDMinus q b; let P := qMeixnerP q b c; let Pminus := qMeixnerPMinus q b c
    let E := qMeixnerE q; let E' := qMeixnerEPrime q c
    let d := qMeixnerDNorm q b c; let dminus := qMeixnerDMinusNorm q b c
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let K_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φhat 0 x * (φhat 0 y)⁻¹ *
        ∑' n, (Real.exp (-E n * t) * φhat n x * φhat n y +
          Real.exp (-E' n * t) * φhat_m n x * φhat_m n y)
    (∀ n, 0 < E' n ∧ E' n ≤ 2 * (1 + c)) ∧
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
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd, hcomp⟩ := qMeixnerGen_setup hq0 hq1 hb0.le hb hc
  have h := natTwoComponent_contBD_ivp hBD hBDm hc (qMeixner_intertwine_prod q b c)
    (qMeixner_intertwine_sum q b hc.ne') hP.1 hP.2.1 hP.2.2 hPm.2.1 hPm.2.2 hE.1 hE.2.1
    hE.2.2.1 hE.2.2.1 hE.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
    hcomp.1 hcomp.2.1 hcomp.2.2
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.1] at h; exact h

/-- Unconditional finitely supported initial-law corollary of `qMeixner_contBD_ivp`. -/
theorem qMeixner_contBD_ivp_of_support_finite {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (hb : b < q⁻¹) (hc : 0 < c) {p₀ : ℕ → ℝ} (hp₀_prob : IsNatProbDist p₀)
    (hp₀_fin : (Function.support p₀).Finite) :
    let B := qMeixnerB q b c; let D := qMeixnerD q b c; let Bminus := qMeixnerBMinus q b c
    let Dminus := qMeixnerDMinus q b; let P := qMeixnerP q b c; let Pminus := qMeixnerPMinus q b c
    let E := qMeixnerE q; let E' := qMeixnerEPrime q c
    let d := qMeixnerDNorm q b c; let dminus := qMeixnerDMinusNorm q b c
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
    (qMeixner_contBD_ivp hq0 hq1 hb0 hb hc).2.1 (memℓp_two_div_of_support_finite hp₀_fin)
  exact ⟨(hprob hp₀_prob).1, hinit, hode, (hprob hp₀_prob).2.1, (hprob hp₀_prob).2.2⟩

/-- Discrete-time $q$-Meixner initial-value problem and transition matrix for `0 < t_S` and
`t_S * (1 + c) < 1` (`\label{theo52}`, `\eqref{DTcBDsolqM}`, `\eqref{DTqMdualtranprob}`). -/
theorem qMeixner_discreteBD_ivp {q b c t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (hb : b < q⁻¹) (hc : 0 < c) (ht : 0 < t_S) (htM : t_S * (1 + c) < 1) :
    let B := qMeixnerB q b c; let D := qMeixnerD q b c; let Bminus := qMeixnerBMinus q b c
    let Dminus := qMeixnerDMinus q b; let P := qMeixnerP q b c; let Pminus := qMeixnerPMinus q b c
    let E := qMeixnerE q; let E' := qMeixnerEPrime q c
    let d := qMeixnerDNorm q b c; let dminus := qMeixnerDMinusNorm q b c
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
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
    (∀ x y, Tendsto (fun ℓ ↦ natMarkovKernelPow L ℓ x y) atTop (𝓝 (natStationaryDist B D x))) := by
  obtain ⟨hBD, hBDm, hBle, _, hP, hPm, hE, hd, hcomp⟩ := qMeixnerGen_setup hq0 hq1 hb0.le hb hc
  have h := natTwoComponent_discreteBD_ivp hBD hBDm hc (qMeixner_intertwine_prod q b c)
    (qMeixner_intertwine_sum q b hc.ne') hBle ht htM hP.1 hP.2.1 hP.2.2 hPm.2.1 hPm.2.2 hE.1
    hE.2.1 hE.2.2.1 hE.2.2.1 hE.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hcomp.1 hcomp.2.1 hcomp.2.2
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.1] at h; exact h

/-- Unconditional finitely supported initial-law corollary of `qMeixner_discreteBD_ivp`. -/
theorem qMeixner_discreteBD_ivp_of_support_finite {q b c t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (hb : b < q⁻¹) (hc : 0 < c) (ht : 0 < t_S) (htM : t_S * (1 + c) < 1)
    {p₀ : ℕ → ℝ} (hp₀_prob : IsNatProbDist p₀) (hp₀_fin : (Function.support p₀).Finite) :
    let B := qMeixnerB q b c; let D := qMeixnerD q b c; let Bminus := qMeixnerBMinus q b c
    let Dminus := qMeixnerDMinus q b; let P := qMeixnerP q b c; let Pminus := qMeixnerPMinus q b c
    let E := qMeixnerE q; let E' := qMeixnerEPrime q c
    let d := qMeixnerDNorm q b c; let dminus := qMeixnerDMinusNorm q b c
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n; let κ_m : ℕ → ℝ := fun n ↦ 1 - t_S * E' n
    let c_n : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat 0 y)
    let c_m : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat 0 y)
    c_n 0 = 1 ∧
      (∀ ℓ x, (natMarkovStep L)^[ℓ] p₀ x =
        φhat 0 x * ∑' n, (c_n n * (κ n) ^ ℓ * φhat n x + c_m n * (κ_m n) ^ ℓ * φhat_m n x)) ∧
      (∀ ℓ, IsNatProbDist ((natMarkovStep L)^[ℓ] p₀)) ∧
      (∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop (𝓝 (natStationaryDist B D x))) := by
  obtain ⟨hiter, _, hprob⟩ :=
    (qMeixner_discreteBD_ivp hq0 hq1 hb0 hb hc ht htM).2.1
      (memℓp_two_div_of_support_finite hp₀_fin)
  exact ⟨(hprob hp₀_prob).1, hiter, (hprob hp₀_prob).2.1, (hprob hp₀_prob).2.2⟩

/-- Spectral representations of `\mathcal H`, `L_{BD}`, and `L` for $q$-Meixner in both
orthonormal `(\hat\phi, \hat\phi^{(-)})` and explicit `(P, P^{(-)})` forms. -/
theorem qMeixner_spectral_representations {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (hb : b < q⁻¹) (hc : 0 < c) (t_S : ℝ) (x y : ℕ) :
    let B := qMeixnerB q b c; let D := qMeixnerD q b c; let Bminus := qMeixnerBMinus q b c
    let Dminus := qMeixnerDMinus q b; let P := qMeixnerP q b c; let Pminus := qMeixnerPMinus q b c
    let E := qMeixnerE q; let E' := qMeixnerEPrime q c
    let d := qMeixnerDNorm q b c; let dminus := qMeixnerDMinusNorm q b c
    let φhat : ℕ → ℕ → ℝ := fun n z ↦ d n * natPhi0 B D z * P n z
    let φhat_m : ℕ → ℕ → ℝ := fun n z ↦ dminus n * natPhi0Minus Bminus Dminus z * Pminus n z
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n; let κ_m : ℕ → ℝ := fun n ↦ 1 - t_S * E' n
    let W_m : ℕ → ℕ → ℝ := fun x y ↦
      (-1 : ℝ) ^ (x + y) * (q ^ (x * (x - 1) / 2) / qPochhammer q q x) *
        (c⁻¹ ^ y * qPochhammer (-b * c * q) q y / qPochhammer (b * q) q y)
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
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd, hcomp⟩ := qMeixnerGen_setup hq0 hq1 hb0.le hb hc
  have h := natTwoComponent_spectral_representations hBD hBDm hc (qMeixner_intertwine_prod q b c)
    (qMeixner_intertwine_sum q b hc.ne') hP.1 hP.2.1 hP.2.2 hPm.2.1 hPm.2.2 hE.2.2.1 hE.2.2.1
    hE.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hcomp.1 hcomp.2.1
    hcomp.2.2 t_S x y
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.1] at h
  rw [qMeixnerGen_Wm_eq hq0 hq1 hc hb (by linarith [mul_pos hb0 hc, inv_pos.mpr hq0]) x y] at h
  exact h

/-- Partner discrete-time $q$-Meixner system `(B^{(-)}, D^{(-)})` for `0 < t_S` and
`t_S * (c⁻¹ * (1 + c)) < 1` (`\label{theo53}`, `\eqref{DTcBDsolqM-}`, `\eqref{cnqM-}`). -/
theorem qMeixner_minus_discreteBD_ivp {q b c t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (hb : b < q⁻¹) (hc : 0 < c) (ht : 0 < t_S) (htM : t_S * (c⁻¹ * (1 + c)) < 1) :
    let B := qMeixnerB q b c; let D := qMeixnerD q b c; let Bminus := qMeixnerBMinus q b c
    let Dminus := qMeixnerDMinus q b; let P := qMeixnerP q b c; let Pminus := qMeixnerPMinus q b c
    let E := qMeixnerE q; let E_plus' := qMeixnerEPlusPrime q c
    let d := qMeixnerDNorm q b c; let dminus := qMeixnerDMinusNorm q b c
    let Lm := natDiscreteBDKernel (fun z ↦ t_S * Bminus z) (fun z ↦ t_S * Dminus z)
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let κ_m_main : ℕ → ℝ := fun n ↦ 1 - t_S * E n; let κ_plus : ℕ → ℝ := fun n ↦ 1 - t_S * E_plus' n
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
  obtain ⟨hBD, hBDm, _, hBmle, hP, hPm, hE, hd, hcomp⟩ := qMeixnerGen_setup hq0 hq1 hb0.le hb hc
  have h := natTwoComponent_minus_discreteBD_ivp hBD hBDm hc (qMeixner_intertwine_prod q b c)
    (qMeixner_intertwine_sum q b hc.ne') hBmle ht htM hP.2.1 hP.2.2 hPm.1 hPm.2.1 hPm.2.2 hE.1
    hE.2.1 hE.2.2.1 hE.2.2.1 hE.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hcomp.1 hcomp.2.1 hcomp.2.2
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2] at h; exact h

/-- Continuous-time partner $q$-Meixner initial-value problem and transition kernel for
`(B^{(-)}, D^{(-)})`. -/
theorem qMeixner_minus_contBD_ivp {q b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (hb : b < q⁻¹) (hc : 0 < c) :
    let B := qMeixnerB q b c; let D := qMeixnerD q b c; let Bminus := qMeixnerBMinus q b c
    let Dminus := qMeixnerDMinus q b; let P := qMeixnerP q b c; let Pminus := qMeixnerPMinus q b c
    let E := qMeixnerE q; let E_plus' := qMeixnerEPlusPrime q c
    let d := qMeixnerDNorm q b c; let dminus := qMeixnerDMinusNorm q b c
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let Km_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φhat_m 0 x * (φhat_m 0 y)⁻¹ *
        ∑' n, (Real.exp (-E n * t) * φhat_m n x * φhat_m n y +
          Real.exp (-E_plus' n * t) * φhat n x * φhat n y)
    (∀ n, 0 < E_plus' n ∧ E_plus' n ≤ 2 * (c⁻¹ * (1 + c))) ∧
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
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd, hcomp⟩ := qMeixnerGen_setup hq0 hq1 hb0.le hb hc
  have h := natTwoComponent_minus_contBD_ivp hBD hBDm hc (qMeixner_intertwine_prod q b c)
    (qMeixner_intertwine_sum q b hc.ne') hP.2.1 hP.2.2 hPm.1 hPm.2.1 hPm.2.2 hE.1 hE.2.1
    hE.2.2.1 hE.2.2.1 hE.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
    hcomp.1 hcomp.2.1 hcomp.2.2
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2] at h; exact h

end QMeixner

/-! ### 4. $q$-Charlier birth-and-death process (`b = 0`, `c = a > 0`) -/

section QCharlier

private lemma qCharlier_setup {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    IsNatContBDRates (qCharlierB q a) (qCharlierD q) ∧
    IsNatContBDRates (qCharlierBMinus q a) (qCharlierDMinus q) ∧
    (∀ x, qCharlierB q a x + qCharlierD q x ≤ 1 + a) ∧
    (∀ x, qCharlierBMinus q a x + qCharlierDMinus q x ≤ a⁻¹ * (1 + a)) ∧
    ((∀ x, qCharlierP q a 0 x = 1) ∧ (∀ n, qCharlierP q a n 0 = 1) ∧
      (∀ n x, natDiffOp (qCharlierB q a) (qCharlierD q) (qCharlierP q a n) x =
        qMeixnerE q n * qCharlierP q a n x)) ∧
    ((∀ x, qCharlierPMinus q a 0 x = 1) ∧ (∀ n, qCharlierPMinus q a n 0 = 1) ∧
      (∀ n x, natDiffOp (qCharlierBMinus q a) (qCharlierDMinus q) (qCharlierPMinus q a n) x =
        qMeixnerE q n * qCharlierPMinus q a n x)) ∧
    (qMeixnerE q 0 = 0 ∧ (∀ n, 1 ≤ n → 0 < qMeixnerE q n) ∧ Function.Injective (qMeixnerE q) ∧
      (∀ n m, qMeixnerE q n ≠ (1 + a) - a * qMeixnerE q m) ∧
      (fun n ↦ (1 + a) - a * qMeixnerE q n) = qMeixnerEPrime q a ∧
      (fun n ↦ a⁻¹ * (1 + a) - a⁻¹ * qMeixnerE q n) = qMeixnerEPlusPrime q a) ∧
    ((∀ n, 0 < qCharlierDNorm q a n) ∧ (∀ n, 0 < qCharlierDMinusNorm q a n) ∧
      (∀ n, Memℓp (fun x ↦ natPhi0 (qCharlierB q a) (qCharlierD q) x *
        qCharlierP q a n x) 2) ∧
      (∀ n, (qCharlierDNorm q a n) ^ 2 *
        ∑' x, (natPhi0 (qCharlierB q a) (qCharlierD q) x * qCharlierP q a n x) ^ 2 = 1) ∧
      (∀ n, Memℓp (fun x ↦ natPhi0Minus (qCharlierBMinus q a) (qCharlierDMinus q) x *
        qCharlierPMinus q a n x) 2) ∧
      (∀ n, (qCharlierDMinusNorm q a n) ^ 2 *
        ∑' x, (natPhi0Minus (qCharlierBMinus q a) (qCharlierDMinus q) x *
          qCharlierPMinus q a n x) ^ 2 = 1)) ∧
    (Summable (fun n ↦ (qCharlierDNorm q a n) ^ 2) ∧
      Summable (fun n ↦ (qCharlierDMinusNorm q a n) ^ 2) ∧
      (∑' n, (qCharlierDNorm q a n) ^ 2) + (∑' n, (qCharlierDMinusNorm q a n) ^ 2) = 1) ∧
    (∀ x, qCharlierB q a x * qCharlierD q (x + 1) =
      a ^ 2 * (qCharlierBMinus q a x * qCharlierDMinus q (x + 1))) ∧
    (∀ x, qCharlierB q a x + qCharlierD q x +
      a * (qCharlierBMinus q a x + qCharlierDMinus q x) = 1 + a) := by
  simp only [qCharlierB_eq_qMeixner, qCharlierD_eq_qMeixner (a := a),
    qCharlierBMinus_eq_qMeixner, qCharlierDMinus_eq_qMeixner, qCharlierP_eq_qMeixner,
    qCharlierPMinus_eq_qMeixner, qCharlierDNorm_eq_qMeixner, qCharlierDMinusNorm_eq_qMeixner]
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    qMeixnerGen_setup hq0 hq1 le_rfl (inv_pos.mpr hq0) ha
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, qMeixner_intertwine_prod q 0 a,
    qMeixner_intertwine_sum q 0 ha.ne'⟩

/-- Admissibility and uniform rate bounds for the $q$-Charlier primary and partner pairs. -/
theorem qCharlier_isNatContBDRates {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    IsNatContBDRates (qCharlierB q a) (qCharlierD q) ∧
    IsNatContBDRates (qCharlierBMinus q a) (qCharlierDMinus q) ∧
    (∀ x, qCharlierB q a x + qCharlierD q x ≤ 1 + a) ∧
    (∀ x, qCharlierBMinus q a x + qCharlierDMinus q x ≤ a⁻¹ * (1 + a)) := by
  simp only [qCharlierB_eq_qMeixner, qCharlierD_eq_qMeixner (a := a), qCharlierBMinus_eq_qMeixner,
    qCharlierDMinus_eq_qMeixner]
  exact qMeixnerGen_isNatContBDRates_and_bounds hq0 hq1 le_rfl (inv_pos.mpr hq0) ha

/-- Explicit ground-state formulas `\phi_0(x)` and `\phi_0^{(-)}(x)` for $q$-Charlier
(`\eqref{qCsup0}`, `\eqref{qCsup}`). -/
theorem qCharlier_natPhi0_sq {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) (x : ℕ) :
    (natPhi0 (qCharlierB q a) (qCharlierD q) x) ^ 2 =
      a ^ x * q ^ (x * (x - 1) / 2) / qPochhammer q q x ∧
    (natPhi0Minus (qCharlierBMinus q a) (qCharlierDMinus q) x) ^ 2 =
      a⁻¹ ^ x * q ^ (x * (x - 1) / 2) / qPochhammer q q x ∧
    natPhi0 (qCharlierB q a) (qCharlierD q) x =
      Real.sqrt (a ^ x * q ^ (x * (x - 1) / 2) / qPochhammer q q x) ∧
    natPhi0Minus (qCharlierBMinus q a) (qCharlierDMinus q) x =
      (-1 : ℝ) ^ x * Real.sqrt (a⁻¹ ^ x * q ^ (x * (x - 1) / 2) / qPochhammer q q x) := by
  obtain ⟨hBD, hBDm, _⟩ := qCharlier_isNatContBDRates hq0 hq1 ha
  have hgen := qMeixnerGen_natPhi0_and_minus_sq hq0 hq1 le_rfl (inv_pos.mpr hq0) ha x
  simp only [← qCharlierB_eq_qMeixner, ← qCharlierD_eq_qMeixner, ← qCharlierBMinus_eq_qMeixner,
    ← qCharlierDMinus_eq_qMeixner, zero_mul, neg_zero, qPochhammer_zero_left, mul_one] at hgen
  have h1 : (natPhi0 (qCharlierB q a) (qCharlierD q) x) ^ 2 =
      a ^ x * q ^ (x * (x - 1) / 2) / qPochhammer q q x := by rw [hgen.1]; ring
  have h2 : (natPhi0Minus (qCharlierBMinus q a) (qCharlierDMinus q) x) ^ 2 =
      a⁻¹ ^ x * q ^ (x * (x - 1) / 2) / qPochhammer q q x := by rw [hgen.2.1]; ring
  exact ⟨h1, h2, by rw [← h1, Real.sqrt_sq (hBD.natPhi0_pos x).le],
    by rw [natPhi0Minus_apply, ← h2, natPhi0Minus_sq, Real.sqrt_sq (hBDm.natPhi0_pos x).le]⟩

/-- Mutual and cross-orthogonality of the primary and partner $q$-Charlier eigenvectors. -/
theorem qCharlier_orthogonality {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    (∀ n, 0 < qCharlierDNorm q a n) ∧ (∀ n, 0 < qCharlierDMinusNorm q a n) ∧
    (∀ n m, ∑' x, (natPhi0 (qCharlierB q a) (qCharlierD q) x * qCharlierP q a n x) *
        (natPhi0 (qCharlierB q a) (qCharlierD q) x * qCharlierP q a m x) =
      if n = m then ((qCharlierDNorm q a n) ^ 2)⁻¹ else 0) ∧
    (∀ n m, ∑' x,
        (natPhi0Minus (qCharlierBMinus q a) (qCharlierDMinus q) x * qCharlierPMinus q a n x) *
        (natPhi0Minus (qCharlierBMinus q a) (qCharlierDMinus q) x * qCharlierPMinus q a m x) =
      if n = m then ((qCharlierDMinusNorm q a n) ^ 2)⁻¹ else 0) ∧
    (∀ n m, ∑' x, (natPhi0 (qCharlierB q a) (qCharlierD q) x * qCharlierP q a n x) *
        (natPhi0Minus (qCharlierBMinus q a) (qCharlierDMinus q) x * qCharlierPMinus q a m x) =
      0) := by
  simp only [qCharlierB_eq_qMeixner, qCharlierD_eq_qMeixner (a := a), qCharlierBMinus_eq_qMeixner,
    qCharlierDMinus_eq_qMeixner, qCharlierP_eq_qMeixner, qCharlierPMinus_eq_qMeixner,
    qCharlierDNorm_eq_qMeixner, qCharlierDMinusNorm_eq_qMeixner]
  exact qMeixnerGen_orthogonality hq0 hq1 le_rfl (inv_pos.mpr hq0) ha

/-- Completeness `\sum_n d_n^2 + \sum_n (d_n^{(-)})^2 = 1` for $q$-Charlier via Jackson's
confluent `q`-beta summation (`QCalculus.tsum_jackson_qBeta_confluent`). -/
theorem qCharlier_dNorm_completeness {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    Summable (fun n ↦ (qCharlierDNorm q a n) ^ 2) ∧
    Summable (fun n ↦ (qCharlierDMinusNorm q a n) ^ 2) ∧
    (∑' n, (qCharlierDNorm q a n) ^ 2) + (∑' n, (qCharlierDMinusNorm q a n) ^ 2) = 1 := by
  simp only [qCharlierDNorm_eq_qMeixner, qCharlierDMinusNorm_eq_qMeixner]
  exact qMeixnerGen_completeness hq0 hq1 le_rfl (inv_pos.mpr hq0) ha

/-- Continuous-time $q$-Charlier initial-value problem and transition probability. -/
theorem qCharlier_contBD_ivp {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    let B := qCharlierB q a; let D := qCharlierD q; let Bminus := qCharlierBMinus q a
    let Dminus := qCharlierDMinus q; let P := qCharlierP q a; let Pminus := qCharlierPMinus q a
    let E := qMeixnerE q; let E' := qMeixnerEPrime q a
    let d := qCharlierDNorm q a; let dminus := qCharlierDMinusNorm q a
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let K_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φhat 0 x * (φhat 0 y)⁻¹ *
        ∑' n, (Real.exp (-E n * t) * φhat n x * φhat n y +
          Real.exp (-E' n * t) * φhat_m n x * φhat_m n y)
    (∀ n, 0 < E' n ∧ E' n ≤ 2 * (1 + a)) ∧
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
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd, hcomp, hprod, hsum⟩ := qCharlier_setup hq0 hq1 ha
  have h := natTwoComponent_contBD_ivp hBD hBDm ha hprod hsum hP.1 hP.2.1 hP.2.2 hPm.2.1
    hPm.2.2 hE.1 hE.2.1 hE.2.2.1 hE.2.2.1 hE.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
    hd.2.2.2.2.1 hd.2.2.2.2.2 hcomp.1 hcomp.2.1 hcomp.2.2
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.1] at h; exact h

/-- Unconditional finitely supported initial-law corollary of `qCharlier_contBD_ivp`. -/
theorem qCharlier_contBD_ivp_of_support_finite {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) {p₀ : ℕ → ℝ} (hp₀_prob : IsNatProbDist p₀)
    (hp₀_fin : (Function.support p₀).Finite) :
    let B := qCharlierB q a; let D := qCharlierD q; let Bminus := qCharlierBMinus q a
    let Dminus := qCharlierDMinus q; let P := qCharlierP q a; let Pminus := qCharlierPMinus q a
    let E := qMeixnerE q; let E' := qMeixnerEPrime q a
    let d := qCharlierDNorm q a; let dminus := qCharlierDMinusNorm q a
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
    (qCharlier_contBD_ivp hq0 hq1 ha).2.1 (memℓp_two_div_of_support_finite hp₀_fin)
  exact ⟨(hprob hp₀_prob).1, hinit, hode, (hprob hp₀_prob).2.1, (hprob hp₀_prob).2.2⟩

/-- Discrete-time $q$-Charlier initial-value problem and transition matrix for `0 < t_S` and
`t_S * (1 + a) < 1`. -/
theorem qCharlier_discreteBD_ivp {q a t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (ht : 0 < t_S) (htM : t_S * (1 + a) < 1) :
    let B := qCharlierB q a; let D := qCharlierD q; let Bminus := qCharlierBMinus q a
    let Dminus := qCharlierDMinus q; let P := qCharlierP q a; let Pminus := qCharlierPMinus q a
    let E := qMeixnerE q; let E' := qMeixnerEPrime q a
    let d := qCharlierDNorm q a; let dminus := qCharlierDMinusNorm q a
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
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
    (∀ x y, Tendsto (fun ℓ ↦ natMarkovKernelPow L ℓ x y) atTop (𝓝 (natStationaryDist B D x))) := by
  obtain ⟨hBD, hBDm, hBle, _, hP, hPm, hE, hd, hcomp, hprod, hsum⟩ := qCharlier_setup hq0 hq1 ha
  have h := natTwoComponent_discreteBD_ivp hBD hBDm ha hprod hsum hBle ht htM hP.1 hP.2.1
    hP.2.2 hPm.2.1 hPm.2.2 hE.1 hE.2.1 hE.2.2.1 hE.2.2.1 hE.2.2.2.1 hd.1 hd.2.1 hd.2.2.1
    hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hcomp.1 hcomp.2.1 hcomp.2.2
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.1] at h; exact h

/-- Unconditional finitely supported initial-law corollary of `qCharlier_discreteBD_ivp`. -/
theorem qCharlier_discreteBD_ivp_of_support_finite {q a t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (ht : 0 < t_S) (htM : t_S * (1 + a) < 1) {p₀ : ℕ → ℝ}
    (hp₀_prob : IsNatProbDist p₀) (hp₀_fin : (Function.support p₀).Finite) :
    let B := qCharlierB q a; let D := qCharlierD q; let Bminus := qCharlierBMinus q a
    let Dminus := qCharlierDMinus q; let P := qCharlierP q a; let Pminus := qCharlierPMinus q a
    let E := qMeixnerE q; let E' := qMeixnerEPrime q a
    let d := qCharlierDNorm q a; let dminus := qCharlierDMinusNorm q a
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n; let κ_m : ℕ → ℝ := fun n ↦ 1 - t_S * E' n
    let c_n : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat 0 y)
    let c_m : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat 0 y)
    c_n 0 = 1 ∧
      (∀ ℓ x, (natMarkovStep L)^[ℓ] p₀ x =
        φhat 0 x * ∑' n, (c_n n * (κ n) ^ ℓ * φhat n x + c_m n * (κ_m n) ^ ℓ * φhat_m n x)) ∧
      (∀ ℓ, IsNatProbDist ((natMarkovStep L)^[ℓ] p₀)) ∧
      (∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop (𝓝 (natStationaryDist B D x))) := by
  obtain ⟨hiter, _, hprob⟩ :=
    (qCharlier_discreteBD_ivp hq0 hq1 ha ht htM).2.1 (memℓp_two_div_of_support_finite hp₀_fin)
  exact ⟨(hprob hp₀_prob).1, hiter, (hprob hp₀_prob).2.1, (hprob hp₀_prob).2.2⟩

/-- Spectral representations of `\mathcal H`, `L_{BD}`, and `L` for $q$-Charlier. -/
theorem qCharlier_spectral_representations {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (t_S : ℝ) (x y : ℕ) :
    let B := qCharlierB q a; let D := qCharlierD q; let Bminus := qCharlierBMinus q a
    let Dminus := qCharlierDMinus q; let P := qCharlierP q a; let Pminus := qCharlierPMinus q a
    let E := qMeixnerE q; let E' := qMeixnerEPrime q a
    let d := qCharlierDNorm q a; let dminus := qCharlierDMinusNorm q a
    let φhat : ℕ → ℕ → ℝ := fun n z ↦ d n * natPhi0 B D z * P n z
    let φhat_m : ℕ → ℕ → ℝ := fun n z ↦ dminus n * natPhi0Minus Bminus Dminus z * Pminus n z
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n; let κ_m : ℕ → ℝ := fun n ↦ 1 - t_S * E' n
    let W_m : ℕ → ℕ → ℝ :=
      fun x y ↦ (-1 : ℝ) ^ (x + y) * (q ^ (x * (x - 1) / 2) / qPochhammer q q x) * a⁻¹ ^ y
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
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd, hcomp, hprod, hsum⟩ := qCharlier_setup hq0 hq1 ha
  have h := natTwoComponent_spectral_representations hBD hBDm ha hprod hsum hP.1 hP.2.1 hP.2.2
    hPm.2.1 hPm.2.2 hE.2.2.1 hE.2.2.1 hE.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2 hcomp.1 hcomp.2.1 hcomp.2.2 t_S x y
  have hWm := qMeixnerGen_Wm_eq hq0 hq1 ha (inv_pos.mpr hq0) (by simp [inv_pos.mpr hq0]) x y
  simp only [← qCharlierB_eq_qMeixner, ← qCharlierD_eq_qMeixner (a := a),
    ← qCharlierBMinus_eq_qMeixner, ← qCharlierDMinus_eq_qMeixner, zero_mul, neg_zero,
    qPochhammer_zero_left, mul_one, div_one] at hWm
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.1] at h; rw [hWm] at h; exact h

/-- Partner discrete-time $q$-Charlier system `(B^{(-)}, D^{(-)})` for `0 < t_S` and
`t_S * (a⁻¹ * (1 + a)) < 1`. -/
theorem qCharlier_minus_discreteBD_ivp {q a t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (ht : 0 < t_S) (htM : t_S * (a⁻¹ * (1 + a)) < 1) :
    let B := qCharlierB q a; let D := qCharlierD q; let Bminus := qCharlierBMinus q a
    let Dminus := qCharlierDMinus q; let P := qCharlierP q a; let Pminus := qCharlierPMinus q a
    let E := qMeixnerE q; let E_plus' := qMeixnerEPlusPrime q a
    let d := qCharlierDNorm q a; let dminus := qCharlierDMinusNorm q a
    let Lm := natDiscreteBDKernel (fun z ↦ t_S * Bminus z) (fun z ↦ t_S * Dminus z)
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let κ_m_main : ℕ → ℝ := fun n ↦ 1 - t_S * E n; let κ_plus : ℕ → ℝ := fun n ↦ 1 - t_S * E_plus' n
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
  obtain ⟨hBD, hBDm, _, hBmle, hP, hPm, hE, hd, hcomp, hprod, hsum⟩ := qCharlier_setup hq0 hq1 ha
  have h := natTwoComponent_minus_discreteBD_ivp hBD hBDm ha hprod hsum hBmle ht htM hP.2.1
    hP.2.2 hPm.1 hPm.2.1 hPm.2.2 hE.1 hE.2.1 hE.2.2.1 hE.2.2.1 hE.2.2.2.1 hd.1 hd.2.1 hd.2.2.1
    hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 hcomp.1 hcomp.2.1 hcomp.2.2
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2] at h; exact h

/-- Continuous-time partner $q$-Charlier initial-value problem and transition kernel for
`(B^{(-)}, D^{(-)})`. -/
theorem qCharlier_minus_contBD_ivp {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    let B := qCharlierB q a; let D := qCharlierD q; let Bminus := qCharlierBMinus q a
    let Dminus := qCharlierDMinus q; let P := qCharlierP q a; let Pminus := qCharlierPMinus q a
    let E := qMeixnerE q; let E_plus' := qMeixnerEPlusPrime q a
    let d := qCharlierDNorm q a; let dminus := qCharlierDMinusNorm q a
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x
    let Km_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φhat_m 0 x * (φhat_m 0 y)⁻¹ *
        ∑' n, (Real.exp (-E n * t) * φhat_m n x * φhat_m n y +
          Real.exp (-E_plus' n * t) * φhat n x * φhat n y)
    (∀ n, 0 < E_plus' n ∧ E_plus' n ≤ 2 * (a⁻¹ * (1 + a))) ∧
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
  obtain ⟨hBD, hBDm, _, _, hP, hPm, hE, hd, hcomp, hprod, hsum⟩ := qCharlier_setup hq0 hq1 ha
  have h := natTwoComponent_minus_contBD_ivp hBD hBDm ha hprod hsum hP.2.1 hP.2.2 hPm.1
    hPm.2.1 hPm.2.2 hE.1 hE.2.1 hE.2.2.1 hE.2.2.1 hE.2.2.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
    hd.2.2.2.2.1 hd.2.2.2.2.2 hcomp.1 hcomp.2.1 hcomp.2.2
  dsimp only at h ⊢; simp_rw [congrFun hE.2.2.2.2.2] at h; exact h

end QCharlier

/-! ### 5. Geometric-law `c₁` divergence counterexample and concrete witness -/

section CounterexampleAndWitness

/-- Geometric initial-law divergence counterexample for `\label{theo51}` (`\eqref{cnqM}`) on
the $q$-Charlier chain (`q = 1 / 2`, `a = 1`): `p₀(y) = (1 / 2) ^ (y + 1)` is a strictly positive
probability distribution on `ℕ`, yet `y ↦ p₀(y) / \hat\phi_0(y)` fails to belong to `ℓ²(ℕ)` and
the `c₁` coefficient series `\sum_y \hat\phi_1(y) (p₀(y) / \hat\phi_0(y))` diverges. -/
theorem qCharlier_theo51_geometric_counterexample :
    let q : ℝ := 1 / 2; let a : ℝ := 1
    let B := qCharlierB q a; let D := qCharlierD q
    let d := qCharlierDNorm q a; let P := qCharlierP q a
    let φhat : ℕ → ℕ → ℝ := fun n y ↦ d n * natPhi0 B D y * P n y
    let p₀ : ℕ → ℝ := fun y ↦ (1 / 2 : ℝ) ^ (y + 1)
    IsNatProbDist p₀ ∧ (∀ y, 0 < p₀ y) ∧ HasSum p₀ 1 ∧
      ¬ Memℓp (fun y ↦ p₀ y / φhat 0 y) 2 ∧
      ¬ Summable (fun y ↦ φhat 1 y * (p₀ y / φhat 0 y)) := by
  intro q a B D d P φhat p₀
  obtain ⟨hq0, hq1, ha⟩ : (0 : ℝ) < q ∧ q < 1 ∧ (0 : ℝ) < a := by norm_num [q, a]
  have hp₀_pos : ∀ y, 0 < p₀ y := fun y ↦ pow_pos (by norm_num) (y + 1)
  have hp₀_sum : HasSum p₀ 1 := by
    have hgeom :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2)
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at hgeom
    exact hgeom.congr_fun fun y ↦ by dsimp [p₀]; rw [pow_succ']
  have hBD := (qCharlier_isNatContBDRates hq0 hq1 ha).1
  have hd := (qCharlier_orthogonality hq0 hq1 ha).1
  have hP0 : ∀ y, P 0 y = 1 := fun y ↦ by simp [P, qCharlierP_apply]
  have hphi0_sq : ∀ y, (natPhi0 B D y) ^ 2 = q ^ (y * (y - 1) / 2) / qPochhammer q q y :=
    fun y ↦ by simpa [B, D, a] using (qCharlier_natPhi0_sq hq0 hq1 ha y).1
  refine ⟨isNatProbDist_iff.mpr ⟨fun y ↦ (hp₀_pos y).le, hp₀_sum⟩, hp₀_pos, hp₀_sum, ?_, ?_⟩
  · intro hmem
    have hlim := (memℓp_two_iff_summable_sq.mp hmem).tendsto_atTop_zero
    have hanti : Antitone (fun m ↦ qPochhammer q q m) := antitone_nat_of_succ_le fun m ↦ by
      rw [qPochhammer_succ]
      exact mul_le_of_le_one_right (qPochhammer_pos hq1 hq0.le hq1.le m).le
        (by linarith [mul_pos hq0 (pow_pos hq0 m)])
    have hq_norm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
    have hpoch_inf : ∀ y, qPochhammerInf q q ≤ qPochhammer q q y := fun y ↦ le_of_tendsto
      (tendsto_qPochhammer hq_norm q) (Filter.eventually_atTop.mpr ⟨y, fun m hm ↦ hanti hm⟩)
    have hinf_pos := qPochhammerInf_pos_of_lt_one hq1 hq0 hq1
    have hlb : ∀ᶠ y in atTop, qPochhammerInf q q / (d 0) ^ 2 ≤ (p₀ y / φhat 0 y) ^ 2 := by
      refine Filter.eventually_atTop.mpr ⟨6, fun y hy ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hy
      have htri : 2 * (6 + k + 1) ≤ (6 + k) * (6 + k - 1) / 2 :=
        (Nat.le_div_iff_mul_le two_pos).mpr (by rw [show 6 + k - 1 = 5 + k by omega]; nlinarith)
      have hp0_sq : (p₀ (6 + k)) ^ 2 = q ^ (2 * (6 + k + 1)) := by
        dsimp [p₀, q]; rw [← pow_mul, mul_comm (6 + k + 1) 2]
      have hval : (p₀ (6 + k) / φhat 0 (6 + k)) ^ 2 =
          (q ^ (2 * (6 + k + 1)) / q ^ ((6 + k) * (6 + k - 1) / 2)) *
            (qPochhammer q q (6 + k) / (d 0) ^ 2) := by
        dsimp [φhat]
        rw [div_pow, mul_pow, mul_pow, hP0 (6 + k), one_pow, mul_one, hp0_sq, hphi0_sq (6 + k)]
        field_simp [(hd 0).ne', (qPochhammer_pos hq1 hq0.le hq1.le (6 + k)).ne',
          pow_ne_zero ((6 + k) * (6 + k - 1) / 2) hq0.ne']
      rw [hval]
      simpa only [one_mul] using mul_le_mul
        ((one_le_div (pow_pos hq0 _)).mpr (pow_le_pow_of_le_one hq0.le hq1.le htri))
        (div_le_div_of_nonneg_right (hpoch_inf _) (sq_nonneg _))
        (div_pos hinf_pos (sq_pos_of_pos (hd 0))).le (by positivity)
    linarith [ge_of_tendsto hlim hlb, div_pos hinf_pos (sq_pos_of_pos (hd 0))]
  · intro hsum
    have hP1 : ∀ y, P 1 y = (3 - (2 : ℝ) ^ y) / 2 := fun y ↦ by
      dsimp [P, q, a]
      rw [qCharlierP_apply, QCalculus.phi21_inv_pow_eq_sum_range (by norm_num),
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [qPochhammer_zero, qPochhammer_one, one_div, inv_pow, inv_inv]; norm_num; ring
    have hub : ∀ᶠ y in atTop, φhat 1 y * (p₀ y / φhat 0 y) ≤ -(d 1 / d 0) * (1 / 16) := by
      refine Filter.eventually_atTop.mpr ⟨2, fun y hy ↦ ?_⟩
      have hphi_ne : natPhi0 B D y ≠ 0 := (hBD.natPhi0_pos y).ne'
      have hterm : φhat 1 y * (p₀ y / φhat 0 y) = (d 1 / d 0) * (P 1 y * p₀ y) := by
        dsimp [φhat]; rw [hP0 y, mul_one]; field_simp [(hd 0).ne', hphi_ne]
      have h2 : (2 : ℝ) ^ y * (1 / 2 : ℝ) ^ (y + 1) = 1 / 2 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
      have hpoly : P 1 y * p₀ y = 3 / 2 * (1 / 2 : ℝ) ^ (y + 1) - 1 / 4 := by
        dsimp [p₀]; rw [hP1 y]; linear_combination -1 / 2 * h2
      have hpow_le : (1 / 2 : ℝ) ^ (y + 1) ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hneg : P 1 y * p₀ y ≤ -(1 / 16 : ℝ) := by norm_num at hpow_le; linarith
      rw [hterm]
      exact (mul_le_mul_of_nonneg_left hneg (div_pos (hd 1) (hd 0)).le).trans_eq (by ring)
    linarith [le_of_tendsto hsum.tendsto_atTop_zero hub,
      mul_pos (div_pos (hd 1) (hd 0)) (by norm_num : (0 : ℝ) < 1 / 16)]

/-- Concrete intended-domain witness for the $q$-Meixner two-component system at
`q = 1 / 2`, `b = 1`, `c = 1`, `t_S = 1 / 4`: verifies admissibility, completeness, and
discrete-time convergence to `natStationaryDist` from the point mass `\delta_0`. -/
theorem qMeixner_witness :
    let q : ℝ := 1 / 2; let b : ℝ := 1; let c : ℝ := 1; let t_S : ℝ := 1 / 4
    let B := qMeixnerB q b c; let D := qMeixnerD q b c
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    IsNatContBDRates B D ∧
      (∑' n, (qMeixnerDNorm q b c n) ^ 2) + (∑' n, (qMeixnerDMinusNorm q b c n) ^ 2) = 1 ∧
      ∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] (fun z ↦ if z = 0 then (1 : ℝ) else 0) x)
        atTop (𝓝 (natStationaryDist B D x)) := by
  intro q b c t_S B D L
  have hfin : (Function.support (fun z ↦ if z = 0 then (1 : ℝ) else 0)).Finite :=
    (Set.finite_singleton 0).subset fun z hz ↦ by
      rw [Set.mem_singleton_iff]; by_contra hne
      exact hz (by simp [ite_eq_right_iff.mpr fun h ↦ (hne h).elim])
  exact ⟨(qMeixner_isNatContBDRates (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1,
    (qMeixner_dNorm_completeness (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2.2,
    (qMeixner_discreteBD_ivp_of_support_finite (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (isNatProbDist_ite 0) hfin).2.2.2⟩

end CounterexampleAndWitness

end Papers.arxiv_2106_03284
