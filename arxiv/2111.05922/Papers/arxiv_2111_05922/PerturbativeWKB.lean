module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syo Kamata, Tatsuhiro Misumi, Naohisa
   Sueishi, Mithat Ünsal, "Exact-WKB analysis for SUSY and quantum deformed potentials: Quantum
   mechanics with Grassmann fields and Wess-Zumino terms", arXiv:2111.05922 (v4),
   https://arxiv.org/abs/2111.05922, DOI: https://doi.org/10.1103/PhysRevD.107.045019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05922.Defs
public import PaperLib.Analysis.ODE.WkbRiccati
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Perturbative WKB Polynomial Factorization and Cycle Polynomials (arXiv:2111.05922v4)

Formalization of the perturbative WKB factorization and cycle polynomials in Section V.C of
Kamata–Misumi–Sueishi–Ünsal under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Exact Riccati polynomial factorization**: proves numerator/denominator polynomial
   factorizations `wkbBranchPoly` and `wkbOddPoly` for `ODE.wkbRiccatiCoeff` and `ODE.wkbOdd`
   (`PaperLib.Analysis.ODE.WkbRiccati`) on any polynomial superpotential derivative `W'` and
   `O(ℏ)` term `Q₁`.
2. **Laurent residue extraction**: proves finite-truncation residue extraction around simple
   zeros `W' = X * g` (`g.coeff 0 ≠ 0`) in `LaurentSeries ℚ` (`coeff_neg_one_poly_mul_wInv_pow`).
3. **Perturbative cycle polynomials `F̄_0(E), ..., F̄_4(E)`**: defines `polyParamP`,
   `evalPoly2`, `dwFbarPoly`, `twFbarOutPoly`, and `twFbarInPoly`, with explicit evaluation lemmas.

## Source correspondence

* `SUSYexactWKB.tex` (`arXiv:2111.05922v4`, §V.A, §V.C, §V.D):
  `wkbBranchPoly`, `wkbOddPoly`, `dwFbarPoly`, `twFbarOutPoly`, and `twFbarInPoly`.

## Formalization Notes

None for the WKB cycle polynomials `F̄_0(E), ..., F̄_4(E)` in this module.
-/

public section

namespace Papers.arxiv_2111_05922

open scoped BigOperators Nat
open Finset.HasAntidiagonal

noncomputable section

private theorem deriv_polyToLS
    (D : @Derivation ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule)
    (hD : ∀ f : LaurentSeries ℚ, D f = LaurentSeries.derivative ℚ f) (P : Polynomial ℚ) :
    D ((P : PowerSeries ℚ) : LaurentSeries ℚ) =
      (((Polynomial.derivative P : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) := by
  rw [hD]
  ext n
  rw [LaurentSeries.coeff_derivative]
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, PowerSeries.coeff_coe]
    rw [ite_eq_right (by omega : ¬ (k : ℤ) + 1 < 0),
      ite_eq_right (by omega : ¬ (k : ℤ) < 0),
      show ((k : ℤ) + 1).natAbs = k + 1 by omega, show (k : ℤ).natAbs = k by omega]
    simp [Polynomial.coeff_derivative, zsmul_eq_mul]; ring
  | negSucc k =>
    cases k with
    | zero =>
      simp only [Int.negSucc_eq, Nat.cast_zero, zero_add, PowerSeries.coeff_coe]
      rw [ite_eq_left (by omega : (-1 : ℤ) < 0)]; simp
    | succ m =>
      simp only [Int.negSucc_eq, PowerSeries.coeff_coe]
      rw [ite_eq_left (by omega : -(↑(m + 1) + 1 : ℤ) + 1 < 0),
        ite_eq_left (by omega : -(↑(m + 1) + 1 : ℤ) < 0), smul_zero]

private theorem deriv_pow_of_mul_eq_one
    (D : @Derivation ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule)
    (hD : ∀ f : LaurentSeries ℚ, D f = LaurentSeries.derivative ℚ f)
    {a b : LaurentSeries ℚ} (hab : a * b = 1) (m : ℕ) :
    D (b ^ m) = -(HahnSeries.C (m : ℚ) * (D a * b ^ (m + 1))) := by
  have hmulD : ∀ f g : LaurentSeries ℚ, D (f * g) = f * D g + g * D f := fun f g ↦ by
    simp only [hD, LaurentSeries.derivative_mul]; ring
  have hD1 : D 1 = 0 :=
    @Derivation.map_one_eq_zero ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule D
  have hb1 : D b = -(D a * b ^ 2) := by
    have h0 : D (a * b) = 0 := by rw [hab, hD1]
    rw [hmulD] at h0
    have hmul := congrArg (b * ·) h0
    simp only [mul_zero, mul_add] at hmul
    have h1 : b * (a * D b) = D b := by rw [← mul_assoc, mul_comm b a, hab, one_mul]
    rw [h1] at hmul
    linear_combination hmul - (b * D a) * (by ring : b * (b * D a) - D a * b ^ 2 = 0)
  induction m with
  | zero => simp [hD1]
  | succ k ih =>
    rw [pow_succ, hmulD, ih, hb1]
    have hnat : HahnSeries.C ((k + 1 : ℕ) : ℚ) = HahnSeries.C (k : ℚ) + (1 : LaurentSeries ℚ) := by
      push_cast; rw [map_add, map_one]
    rw [hnat]; ring

/-- Polynomial numerator `wkbBranchPoly W' Q₁ σ m` (`m : ℕ`) of the `(m + 1)`-st WKB Riccati
coefficient `S_{m+1} = wkbBranchPoly W' Q₁ σ m / W' ^ (2 * m + 1)` along branch `σ ∈ {1, -1}`. -/
def wkbBranchPoly (W' Q₁ : Polynomial ℚ) (σ : ℚ) : ℕ → Polynomial ℚ
  | 0 => (1 / 2 : ℚ) • (σ • Q₁ - Polynomial.derivative W')
  | j + 1 =>
    (-(σ / 2) : ℚ) •
      (Polynomial.derivative (wkbBranchPoly W' Q₁ σ j) * W' -
        ((2 * j + 1 : ℕ) : ℚ) • (wkbBranchPoly W' Q₁ σ j * Polynomial.derivative W') +
        ∑ q ∈ (antidiagonal j).attach,
          wkbBranchPoly W' Q₁ σ q.1.1 * wkbBranchPoly W' Q₁ σ q.1.2)
termination_by m => m
decreasing_by
  · omega
  · have hq := mem_antidiagonal.mp q.2; omega
  · have hq := mem_antidiagonal.mp q.2; omega

/-- Definitional unfolding of `wkbBranchPoly` at index `0`. -/
@[simp, grind =]
theorem wkbBranchPoly_zero (W' Q₁ : Polynomial ℚ) (σ : ℚ) :
    wkbBranchPoly W' Q₁ σ 0 = (1 / 2 : ℚ) • (σ • Q₁ - Polynomial.derivative W') := by
  simp [wkbBranchPoly]

/-- Definitional unfolding of `wkbBranchPoly` at `j + 1`. -/
@[simp, grind =]
theorem wkbBranchPoly_succ (W' Q₁ : Polynomial ℚ) (σ : ℚ) (j : ℕ) :
    wkbBranchPoly W' Q₁ σ (j + 1) =
      (-(σ / 2) : ℚ) •
        (Polynomial.derivative (wkbBranchPoly W' Q₁ σ j) * W' -
          ((2 * j + 1 : ℕ) : ℚ) • (wkbBranchPoly W' Q₁ σ j * Polynomial.derivative W') +
          ∑ q ∈ antidiagonal j, wkbBranchPoly W' Q₁ σ q.1 * wkbBranchPoly W' Q₁ σ q.2) := by
  rw [wkbBranchPoly]
  have hsum :
      (∑ q ∈ (antidiagonal j).attach,
        wkbBranchPoly W' Q₁ σ q.1.1 * wkbBranchPoly W' Q₁ σ q.1.2) =
      ∑ q ∈ antidiagonal j, wkbBranchPoly W' Q₁ σ q.1 * wkbBranchPoly W' Q₁ σ q.2 :=
    Finset.sum_attach (antidiagonal j) fun q ↦
      wkbBranchPoly W' Q₁ σ q.1 * wkbBranchPoly W' Q₁ σ q.2
  rw [hsum]

/-- Branch-antisymmetric polynomial numerator `wkbOddPoly W' Q₁ m` of `ODE.wkbOdd ... (m + 1)`. -/
def wkbOddPoly (W' Q₁ : Polynomial ℚ) (m : ℕ) : Polynomial ℚ :=
  (1 / 2 : ℚ) • (wkbBranchPoly W' Q₁ 1 m - wkbBranchPoly W' Q₁ (-1) m)

/-- Definitional unfolding of `wkbOddPoly`. -/
theorem wkbOddPoly_def (W' Q₁ : Polynomial ℚ) :
    wkbOddPoly W' Q₁ = fun m ↦
      (1 / 2 : ℚ) • (wkbBranchPoly W' Q₁ 1 m - wkbBranchPoly W' Q₁ (-1) m) := (rfl)

/-- Evaluation formula for `wkbOddPoly`. -/
@[simp, grind =]
theorem wkbOddPoly_apply (W' Q₁ : Polynomial ℚ) (m : ℕ) :
    wkbOddPoly W' Q₁ m =
      (1 / 2 : ℚ) • (wkbBranchPoly W' Q₁ 1 m - wkbBranchPoly W' Q₁ (-1) m) := (rfl)

private theorem alg_smul_laurent_eq_C_mul (c : ℚ) (f : LaurentSeries ℚ) :
    @HSMul.hSMul ℚ (LaurentSeries ℚ) (LaurentSeries ℚ)
      (@instHSMul ℚ (LaurentSeries ℚ) Algebra.toSMul) c f = HahnSeries.C c * f := by
  change algebraMap ℚ (LaurentSeries ℚ) c * f = HahnSeries.C c * f
  rw [TauCeti.laurentSeries_algebraMap_mul_eq_smul, HahnSeries.C_mul_eq_smul]

/-- Exact numerator/denominator factorization of `ODE.wkbRiccatiCoeff` for a polynomial
superpotential derivative `W'` and `O(ℏ)` term `Q₁`. -/
theorem wkbRiccatiCoeff_eq_wkbBranchPoly (W' Q₁ : Polynomial ℚ) {wInv : LaurentSeries ℚ}
    (hInv : ((W' : PowerSeries ℚ) : LaurentSeries ℚ) * wInv = 1) {σ : ℚ} (hσ : σ = 1 ∨ σ = -1)
    (D : @Derivation ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule)
    (hD : ∀ f : LaurentSeries ℚ, D f = LaurentSeries.derivative ℚ f) :
    let Q : ℕ → LaurentSeries ℚ := fun
      | 0 => ((W' : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2
      | 1 => ((Q₁ : PowerSeries ℚ) : LaurentSeries ℚ)
      | _ + 2 => 0
    ∀ m : ℕ,
      ODE.wkbRiccatiCoeff D Q
        (HahnSeries.C σ * ((W' : PowerSeries ℚ) : LaurentSeries ℚ))
        (HahnSeries.C σ * wInv) (m + 1) =
        (((wkbBranchPoly W' Q₁ σ m : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) *
          wInv ^ (2 * m + 1) := by
  intro Q m
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hCσ2 : HahnSeries.C σ * HahnSeries.C σ = (1 : LaurentSeries ℚ) := by
    rw [← map_mul, hσ2, map_one]
  have hDmul : ∀ f g : LaurentSeries ℚ, D (f * g) = f * D g + g * D f := fun f g ↦ by
    simp only [hD, LaurentSeries.derivative_mul]; ring
  have hDsmul : ∀ c : ℚ, ∀ f : LaurentSeries ℚ, D (HahnSeries.C c * f) = HahnSeries.C c * D f :=
    fun c f ↦ by simp only [hD, HahnSeries.C_mul_eq_smul, map_smul]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [Nat.zero_add, ODE.wkbRiccatiCoeff_one]
      have hDW : D (HahnSeries.C σ * ((W' : PowerSeries ℚ) : LaurentSeries ℚ)) =
          HahnSeries.C σ * (((Polynomial.derivative W' : Polynomial ℚ) : PowerSeries ℚ) :
            LaurentSeries ℚ) := by
        rw [hDsmul, deriv_polyToLS D hD W']
      rw [alg_smul_laurent_eq_C_mul, hDW]
      simp only [Q, wkbBranchPoly_zero, Polynomial.coe_smul, PowerSeries.coe_smul,
        HahnSeries.C_mul_eq_smul, Polynomial.coe_sub, PowerSeries.coe_sub, pow_one]
      simp only [← HahnSeries.C_mul_eq_smul, one_div]
      calc
        HahnSeries.C (2 : ℚ)⁻¹ * (HahnSeries.C σ * wInv *
            (((Q₁ : PowerSeries ℚ) : LaurentSeries ℚ) -
              HahnSeries.C σ * (((Polynomial.derivative W' : Polynomial ℚ) : PowerSeries ℚ) :
                LaurentSeries ℚ)))
          = (HahnSeries.C (2 : ℚ)⁻¹ *
              (HahnSeries.C σ * ((Q₁ : PowerSeries ℚ) : LaurentSeries ℚ) -
                (HahnSeries.C σ * HahnSeries.C σ) *
                  (((Polynomial.derivative W' : Polynomial ℚ) : PowerSeries ℚ) :
                    LaurentSeries ℚ))) * wInv := by ring
        _ = HahnSeries.C (2 : ℚ)⁻¹ *
              (HahnSeries.C σ * ((Q₁ : PowerSeries ℚ) : LaurentSeries ℚ) -
                (((Polynomial.derivative W' : Polynomial ℚ) : PowerSeries ℚ) :
                  LaurentSeries ℚ)) * wInv := by rw [hCσ2, one_mul]
    | succ j =>
      rw [show j + 1 + 1 = j + 2 by omega, ODE.wkbRiccatiCoeff_succ_succ]
      rw [alg_smul_laurent_eq_C_mul]
      have hQ0 : Q (j + 2) = 0 := rfl
      have hDj : D ((((wkbBranchPoly W' Q₁ σ j : Polynomial ℚ) : PowerSeries ℚ) :
            LaurentSeries ℚ) * wInv ^ (2 * j + 1)) =
          ((((Polynomial.derivative (wkbBranchPoly W' Q₁ σ j) * W' -
            ((2 * j + 1 : ℕ) : ℚ) • (wkbBranchPoly W' Q₁ σ j * Polynomial.derivative W') :
              Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ)) * wInv ^ (2 * j + 2) := by
        rw [hDmul, deriv_polyToLS D hD, deriv_pow_of_mul_eq_one D hD hInv, deriv_polyToLS D hD]
        simp only [Polynomial.coe_sub, PowerSeries.coe_sub, Polynomial.coe_mul,
          PowerSeries.coe_mul, Polynomial.coe_smul, PowerSeries.coe_smul,
          ← HahnSeries.C_mul_eq_smul]
        have h1 : wInv ^ (2 * j + 1) *
              (((Polynomial.derivative (wkbBranchPoly W' Q₁ σ j) : Polynomial ℚ) :
                PowerSeries ℚ) : LaurentSeries ℚ) =
            (((W' : PowerSeries ℚ) : LaurentSeries ℚ) * wInv) * wInv ^ (2 * j + 1) *
              (((Polynomial.derivative (wkbBranchPoly W' Q₁ σ j) : Polynomial ℚ) :
                PowerSeries ℚ) : LaurentSeries ℚ) := by rw [hInv, one_mul]
        rw [h1, show 2 * j + 1 + 1 = 2 * j + 2 by omega]; ring
      have hsum :
          (∑ q ∈ antidiagonal j,
            ODE.wkbRiccatiCoeff D Q
              (HahnSeries.C σ * ((W' : PowerSeries ℚ) : LaurentSeries ℚ))
              (HahnSeries.C σ * wInv) (q.1 + 1) *
            ODE.wkbRiccatiCoeff D Q
              (HahnSeries.C σ * ((W' : PowerSeries ℚ) : LaurentSeries ℚ))
              (HahnSeries.C σ * wInv) (q.2 + 1)) =
          ((((∑ q ∈ antidiagonal j,
            wkbBranchPoly W' Q₁ σ q.1 * wkbBranchPoly W' Q₁ σ q.2 : Polynomial ℚ) :
              PowerSeries ℚ) : LaurentSeries ℚ)) * wInv ^ (2 * j + 2) := by
        have hcoe : ∀ s : Finset (ℕ × ℕ), ∀ f : ℕ × ℕ → Polynomial ℚ,
            (((∑ q ∈ s, f q : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) =
              ∑ q ∈ s, (((f q : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) := by
          intro s f
          classical
          induction s using Finset.induction with
          | empty => simp
          | @insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
        rw [hcoe, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hmem := mem_antidiagonal.mp hq
        rw [ih q.1 (by omega), ih q.2 (by omega), Polynomial.coe_mul, PowerSeries.coe_mul]
        have hexp : (2 * q.1 + 1) + (2 * q.2 + 1) = 2 * j + 2 := by omega
        calc
          _ = (((wkbBranchPoly W' Q₁ σ q.1 : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) *
                (((wkbBranchPoly W' Q₁ σ q.2 : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) *
                (wInv ^ (2 * q.1 + 1) * wInv ^ (2 * q.2 + 1)) := by ring
          _ = _ := by rw [← pow_add, hexp]
      rw [hQ0, ih j (by omega), hDj, hsum, wkbBranchPoly_succ]
      simp only [Polynomial.coe_smul, PowerSeries.coe_smul, Polynomial.coe_add,
        PowerSeries.coe_add, ← HahnSeries.C_mul_eq_smul]
      have hexp2 : wInv * wInv ^ (2 * j + 2) = wInv ^ (2 * (j + 1) + 1) :=
        (pow_succ' wInv (2 * j + 2)).symm
      have hCneg : HahnSeries.C (-(σ / 2) : ℚ) =
          (-(HahnSeries.C (2 : ℚ)⁻¹ * HahnSeries.C σ) : LaurentSeries ℚ) := by
        rw [← map_mul, ← map_neg]; congr 1; ring
      rw [hCneg, ← hexp2]; ring

/-- Branch-antisymmetric factorization of `ODE.wkbOdd ... (m + 1)`. -/
theorem wkbOdd_eq_wkbOddPoly (W' Q₁ : Polynomial ℚ) {wInv : LaurentSeries ℚ}
    (hInv : ((W' : PowerSeries ℚ) : LaurentSeries ℚ) * wInv = 1) (m : ℕ)
    (D : @Derivation ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule)
    (hD : ∀ f : LaurentSeries ℚ, D f = LaurentSeries.derivative ℚ f) :
    let Q : ℕ → LaurentSeries ℚ := fun
      | 0 => ((W' : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2
      | 1 => ((Q₁ : PowerSeries ℚ) : LaurentSeries ℚ)
      | _ + 2 => 0
    ODE.wkbOdd D Q ((W' : PowerSeries ℚ) : LaurentSeries ℚ) wInv (m + 1) =
      (((wkbOddPoly W' Q₁ m : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) *
        wInv ^ (2 * m + 1) := by
  intro Q
  rw [ODE.wkbOdd_apply, alg_smul_laurent_eq_C_mul]
  have h1 := wkbRiccatiCoeff_eq_wkbBranchPoly W' Q₁ hInv (Or.inl rfl) D hD m
  have hm1 := wkbRiccatiCoeff_eq_wkbBranchPoly W' Q₁ hInv (Or.inr rfl) D hD m
  have hC1 : HahnSeries.C (1 : ℚ) = (1 : LaurentSeries ℚ) := map_one _
  have hCm1 : HahnSeries.C (-1 : ℚ) = (-1 : LaurentSeries ℚ) := by simp
  rw [hC1, one_mul, one_mul] at h1
  rw [hCm1, neg_one_mul, neg_one_mul] at hm1
  rw [h1, hm1, wkbOddPoly_apply, Polynomial.coe_smul, PowerSeries.coe_smul,
    Polynomial.coe_sub, PowerSeries.coe_sub, ← HahnSeries.C_mul_eq_smul, one_div]
  ring

/-- Finite-truncation residue extraction: for `W' = X * g` (`g.coeff 0 ≠ 0`), if `q` approximates
`g⁻¹` modulo `X ^ k` (`Polynomial.X ^ k ∣ g * q - 1`), then the `-1`-Laurent residue of
`N * wInv ^ k` equals `(N * q ^ k).coeff (k - 1)`. -/
theorem coeff_neg_one_poly_mul_wInv_pow {g q N : Polynomial ℚ} (hg0 : g.coeff 0 ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (hq : Polynomial.X ^ k ∣ g * q - 1) {wInv : LaurentSeries ℚ}
    (hInv : (((Polynomial.X * g : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) * wInv = 1) :
    ((((N : PowerSeries ℚ) : LaurentSeries ℚ) * wInv ^ k)).coeff (-1) =
      (N * q ^ k).coeff (k - 1) := by
  have hu : IsUnit ((g : PowerSeries ℚ).constantCoeff) := by
    rw [Polynomial.constantCoeff_coe]; exact Ne.isUnit hg0
  obtain ⟨u, hu_eq⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr hu
  have hmul : ((u : PowerSeries ℚ) : LaurentSeries ℚ) *
      ((↑u⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ) = 1 := by
    rw [← PowerSeries.coe_mul, Units.mul_inv, PowerSeries.coe_one]
  have hInv' : (((Polynomial.X * g : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) *
      (HahnSeries.single (-1 : ℤ) (1 : ℚ) * ((↑u⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ)) = 1 := by
    rw [Polynomial.coe_mul, PowerSeries.coe_mul,
      show (((Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) =
        HahnSeries.single (1 : ℤ) (1 : ℚ) by simp,
      show ((g : PowerSeries ℚ) : LaurentSeries ℚ) = ((u : PowerSeries ℚ) : LaurentSeries ℚ) by
        rw [hu_eq]]
    calc
      _ = (HahnSeries.single (1 : ℤ) (1 : ℚ) * HahnSeries.single (-1 : ℤ) (1 : ℚ)) *
            (((u : PowerSeries ℚ) : LaurentSeries ℚ) *
              ((↑u⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ)) := by ring
      _ = 1 := by
          rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, ← HahnSeries.C_apply,
            HahnSeries.C_one, hmul, one_mul]
  have hw_eq : wInv = HahnSeries.single (-1 : ℤ) (1 : ℚ) *
      ((↑u⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ) := by
    calc wInv = wInv * ((((Polynomial.X * g : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) *
          (HahnSeries.single (-1 : ℤ) (1 : ℚ) *
            ((↑u⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ))) := by
          rw [hInv', mul_one]
      _ = ((((Polynomial.X * g : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) * wInv) *
          (HahnSeries.single (-1 : ℤ) (1 : ℚ) * ((↑u⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ)) := by
        ring
      _ = _ := by rw [hInv, one_mul]
  rw [hw_eq, mul_pow, HahnSeries.single_pow, nsmul_eq_mul, mul_neg, mul_one, one_pow]
  have hsingle : (((N : PowerSeries ℚ) : LaurentSeries ℚ) *
      (HahnSeries.single (-(k : ℤ)) (1 : ℚ) *
        ((↑u⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ) ^ k)).coeff (-1) =
      (((N * (↑u⁻¹ : PowerSeries ℚ) ^ k : PowerSeries ℚ) : LaurentSeries ℚ)).coeff (k - 1 : ℕ) := by
    rw [show (((N : PowerSeries ℚ) : LaurentSeries ℚ) *
        (HahnSeries.single (-(k : ℤ)) (1 : ℚ) *
          ((↑u⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ) ^ k)) =
        HahnSeries.single (-(k : ℤ)) (1 : ℚ) *
          (((N * (↑u⁻¹ : PowerSeries ℚ) ^ k : PowerSeries ℚ) : LaurentSeries ℚ)) by
      simp [PowerSeries.coe_mul, PowerSeries.coe_pow]; ring]
    rw [HahnSeries.coeff_single_mul, one_mul]
    congr 1; omega
  rw [hsingle, LaurentSeries.coeff_coe_powerSeries]
  obtain ⟨r, hr⟩ := hq
  have hdvd_ps : (PowerSeries.X : PowerSeries ℚ) ^ k ∣
      ((q : PowerSeries ℚ) - (↑u⁻¹ : PowerSeries ℚ)) := by
    refine ⟨(↑u⁻¹ : PowerSeries ℚ) * (r : PowerSeries ℚ), ?_⟩
    have hmul_ps : (g : PowerSeries ℚ) * (q : PowerSeries ℚ) - 1 =
        (PowerSeries.X : PowerSeries ℚ) ^ k * (r : PowerSeries ℚ) := by
      simpa using congrArg (fun p : Polynomial ℚ ↦ (p : PowerSeries ℚ)) hr
    have hug : (↑u⁻¹ : PowerSeries ℚ) * (g : PowerSeries ℚ) = 1 := by
      rw [← hu_eq, Units.inv_mul]
    calc
      (q : PowerSeries ℚ) - (↑u⁻¹ : PowerSeries ℚ)
        = ((↑u⁻¹ : PowerSeries ℚ) * (g : PowerSeries ℚ)) * (q : PowerSeries ℚ) -
            (↑u⁻¹ : PowerSeries ℚ) := by rw [hug, one_mul]
      _ = (↑u⁻¹ : PowerSeries ℚ) * ((g : PowerSeries ℚ) * (q : PowerSeries ℚ) - 1) := by ring
      _ = (PowerSeries.X : PowerSeries ℚ) ^ k *
            ((↑u⁻¹ : PowerSeries ℚ) * (r : PowerSeries ℚ)) := by rw [hmul_ps]; ring
  have htrunc : PowerSeries.trunc k (↑u⁻¹ : PowerSeries ℚ) =
      PowerSeries.trunc k (q : PowerSeries ℚ) := by
    ext d
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
    split_ifs with hd
    · obtain ⟨s, hs⟩ := hdvd_ps
      have hcoeff : PowerSeries.coeff d ((q : PowerSeries ℚ) - (↑u⁻¹ : PowerSeries ℚ)) = 0 := by
        rw [hs, PowerSeries.coeff_X_pow_mul']
        simp [hd.not_ge]
      rw [map_sub, sub_eq_zero] at hcoeff
      exact hcoeff.symm
    · rfl
  have hklt : k - 1 < k := by omega
  rw [← PowerSeries.coeff_coe_trunc_of_lt hklt, ← PowerSeries.trunc_mul_trunc,
    ← PowerSeries.trunc_trunc_pow, htrunc, PowerSeries.trunc_trunc_pow,
    PowerSeries.trunc_mul_trunc, PowerSeries.coeff_coe_trunc_of_lt hklt,
    ← Polynomial.coe_pow, ← Polynomial.coe_mul, Polynomial.coeff_coe]

/-- The canonical polynomial variable `p` in `ℚ[p]`. -/
def polyParamP : Polynomial ℚ := Polynomial.X

/-- Definitional unfolding of `polyParamP`. -/
theorem polyParamP_def : polyParamP = Polynomial.X := (rfl)

/-- Evaluation of a bivariate polynomial `P : Polynomial (Polynomial ℚ)` over a `ℚ`-algebra `R`,
mapping the outer indeterminate (`E`, `F̄`, or `k`) to `x` and the inner deformation parameter `p`
to `pVal`. -/
def evalPoly2 {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R)
    (P : Polynomial (Polynomial ℚ)) : R :=
  (P.map (Polynomial.eval₂RingHom (algebraMap ℚ R) pVal)).eval x

/-- Definitional unfolding of `evalPoly2`. -/
theorem evalPoly2_def {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R)
    (P : Polynomial (Polynomial ℚ)) :
    evalPoly2 x pVal P = (P.map (Polynomial.eval₂RingHom (algebraMap ℚ R) pVal)).eval x := (rfl)

@[simp, grind =]
theorem evalPoly2_apply {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R)
    (P : Polynomial (Polynomial ℚ)) :
    evalPoly2 x pVal P = (P.map (Polynomial.eval₂RingHom (algebraMap ℚ R) pVal)).eval x := (rfl)

/-- Composition law for `evalPoly2`. -/
theorem evalPoly2_comp {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R)
    (P Q : Polynomial (Polynomial ℚ)) :
    evalPoly2 x pVal (P.comp Q) = evalPoly2 (evalPoly2 x pVal Q) pVal P := by
  simp only [evalPoly2_apply, Polynomial.map_comp, Polynomial.eval_comp]

/-- Double-well perturbative WKB cycle coefficients `F̄_n(E)` (`0 ≤ n ≤ 4`, `0` for `n ≥ 5`) as
polynomials in `E` over `ℚ[p]`. -/
def dwFbarPoly : ℕ → Polynomial (Polynomial ℚ)
  | 0 => -Polynomial.X
  | 1 => Polynomial.C (Polynomial.C (-1 / 4 : ℚ) + Polynomial.C (1 / 4 : ℚ) * polyParamP ^ 2) +
      Polynomial.C (Polynomial.C (-3 : ℚ)) * Polynomial.X ^ 2
  | 2 => Polynomial.C (Polynomial.C (-25 / 4 : ℚ) +
        Polynomial.C (15 / 4 : ℚ) * polyParamP ^ 2) * Polynomial.X +
      Polynomial.C (Polynomial.C (-35 : ℚ)) * Polynomial.X ^ 3
  | 3 => Polynomial.C (Polynomial.C (-175 / 32 : ℚ) +
        Polynomial.C (105 / 16 : ℚ) * polyParamP ^ 2 +
        Polynomial.C (-35 / 32 : ℚ) * polyParamP ^ 4) +
      Polynomial.C (Polynomial.C (-735 / 4 : ℚ) +
        Polynomial.C (315 / 4 : ℚ) * polyParamP ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C (-1155 / 2 : ℚ)) * Polynomial.X ^ 4
  | 4 => Polynomial.C (Polynomial.C (-31185 / 64 : ℚ) +
        Polynomial.C (12705 / 32 : ℚ) * polyParamP ^ 2 +
        Polynomial.C (-3465 / 64 : ℚ) * polyParamP ^ 4) * Polynomial.X +
      Polynomial.C (Polynomial.C (-45045 / 8 : ℚ) +
        Polynomial.C (15015 / 8 : ℚ) * polyParamP ^ 2) * Polynomial.X ^ 3 +
      Polynomial.C (Polynomial.C (-45045 / 4 : ℚ)) * Polynomial.X ^ 5
  | _ + 5 => 0

/-- Definitional unfolding of `dwFbarPoly`. -/
theorem dwFbarPoly_def (n : ℕ) :
    dwFbarPoly n = match n with
      | 0 => -Polynomial.X
      | 1 => Polynomial.C (Polynomial.C (-1 / 4 : ℚ) +
            Polynomial.C (1 / 4 : ℚ) * polyParamP ^ 2) +
          Polynomial.C (Polynomial.C (-3 : ℚ)) * Polynomial.X ^ 2
      | 2 => Polynomial.C (Polynomial.C (-25 / 4 : ℚ) +
            Polynomial.C (15 / 4 : ℚ) * polyParamP ^ 2) * Polynomial.X +
          Polynomial.C (Polynomial.C (-35 : ℚ)) * Polynomial.X ^ 3
      | 3 => Polynomial.C (Polynomial.C (-175 / 32 : ℚ) +
            Polynomial.C (105 / 16 : ℚ) * polyParamP ^ 2 +
            Polynomial.C (-35 / 32 : ℚ) * polyParamP ^ 4) +
          Polynomial.C (Polynomial.C (-735 / 4 : ℚ) +
            Polynomial.C (315 / 4 : ℚ) * polyParamP ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (Polynomial.C (-1155 / 2 : ℚ)) * Polynomial.X ^ 4
      | 4 => Polynomial.C (Polynomial.C (-31185 / 64 : ℚ) +
            Polynomial.C (12705 / 32 : ℚ) * polyParamP ^ 2 +
            Polynomial.C (-3465 / 64 : ℚ) * polyParamP ^ 4) * Polynomial.X +
          Polynomial.C (Polynomial.C (-45045 / 8 : ℚ) +
            Polynomial.C (15015 / 8 : ℚ) * polyParamP ^ 2) * Polynomial.X ^ 3 +
          Polynomial.C (Polynomial.C (-45045 / 4 : ℚ)) * Polynomial.X ^ 5
      | _ + 5 => 0 := by
  cases n with
  | zero => rfl
  | succ n => rcases n with _ | _ | _ | _ | n <;> rfl

/-- Explicit evaluation of `dwFbarPoly` over any `ℚ`-algebra `R` for `n < 5`. -/
theorem dwFbarPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (E p : R) (n : Fin 5) :
    evalPoly2 E p (dwFbarPoly n.1) = match n.1 with
      | 0 => -E
      | 1 => -(1 / 4 : ℚ) • (1 - p ^ 2) - 3 * E ^ 2
      | 2 => (-(25 / 4 : ℚ) • 1 + (15 / 4 : ℚ) • p ^ 2) * E - 35 * E ^ 3
      | 3 => -(175 / 32 : ℚ) • 1 + (105 / 16 : ℚ) • p ^ 2 - (35 / 32 : ℚ) • p ^ 4 +
          (-(735 / 4 : ℚ) • 1 + (315 / 4 : ℚ) • p ^ 2) * E ^ 2 - (1155 / 2 : ℚ) • E ^ 4
      | 4 => (-(31185 / 64 : ℚ) • 1 + (12705 / 32 : ℚ) • p ^ 2 - (3465 / 64 : ℚ) • p ^ 4) * E +
          (-(45045 / 8 : ℚ) • 1 + (15015 / 8 : ℚ) • p ^ 2) * E ^ 3 - (45045 / 4 : ℚ) • E ^ 5
      | _ => 0 := by
  fin_cases n <;>
    simp only [dwFbarPoly, polyParamP, evalPoly2_apply, Algebra.smul_def,
      Polynomial.map_add, Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_add,
      Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_add, Polynomial.eval₂_neg, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
      neg_div, map_neg, map_ofNat] <;>
    ring

/-- Triple-well outer perturbative WKB cycle coefficients `F̄_{out, n}(E)` (`0 ≤ n ≤ 4`, `0` for
`n ≥ 5`) as polynomials in `E` over `ℚ[p]`. -/
def twFbarOutPoly : ℕ → Polynomial (Polynomial ℚ)
  | 0 => -Polynomial.X
  | 1 => Polynomial.C (Polynomial.C (-3 / 8 : ℚ) + Polynomial.C (3 / 8 : ℚ) * polyParamP ^ 2) +
      Polynomial.C (Polynomial.C (-6 : ℚ)) * Polynomial.X ^ 2
  | 2 => Polynomial.C (Polynomial.C (-3 / 8 : ℚ) * polyParamP +
        Polynomial.C (3 / 8 : ℚ) * polyParamP ^ 3) +
      Polynomial.C (Polynomial.C (-15 : ℚ) + Polynomial.C 9 * polyParamP ^ 2) * Polynomial.X +
      Polynomial.C (Polynomial.C (-120 : ℚ)) * Polynomial.X ^ 3
  | 3 => Polynomial.C (Polynomial.C (-225 / 16 : ℚ) +
        Polynomial.C (135 / 8 : ℚ) * polyParamP ^ 2 +
        Polynomial.C (-45 / 16 : ℚ) * polyParamP ^ 4) +
      Polynomial.C (Polynomial.C (-15 : ℚ) * polyParamP +
        Polynomial.C 15 * polyParamP ^ 3) * Polynomial.X +
      Polynomial.C (Polynomial.C (-735 : ℚ) + Polynomial.C 315 * polyParamP ^ 2) *
        Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C (-3360 : ℚ)) * Polynomial.X ^ 4
  | 4 => Polynomial.C (Polynomial.C (-1575 / 32 : ℚ) * polyParamP +
        Polynomial.C (945 / 16 : ℚ) * polyParamP ^ 3 +
        Polynomial.C (-315 / 32 : ℚ) * polyParamP ^ 5) +
      Polynomial.C (Polynomial.C (-8505 / 4 : ℚ) +
        Polynomial.C (3465 / 2 : ℚ) * polyParamP ^ 2 +
        Polynomial.C (-945 / 4 : ℚ) * polyParamP ^ 4) * Polynomial.X +
      Polynomial.C (Polynomial.C (-630 : ℚ) * polyParamP +
        Polynomial.C 630 * polyParamP ^ 3) * Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C (-37800 : ℚ) + Polynomial.C 12600 * polyParamP ^ 2) *
        Polynomial.X ^ 3 +
      Polynomial.C (Polynomial.C (-110880 : ℚ)) * Polynomial.X ^ 5
  | _ + 5 => 0

/-- Definitional unfolding of `twFbarOutPoly`. -/
theorem twFbarOutPoly_def (n : ℕ) :
    twFbarOutPoly n = match n with
      | 0 => -Polynomial.X
      | 1 => Polynomial.C (Polynomial.C (-3 / 8 : ℚ) +
            Polynomial.C (3 / 8 : ℚ) * polyParamP ^ 2) +
          Polynomial.C (Polynomial.C (-6 : ℚ)) * Polynomial.X ^ 2
      | 2 => Polynomial.C (Polynomial.C (-3 / 8 : ℚ) * polyParamP +
            Polynomial.C (3 / 8 : ℚ) * polyParamP ^ 3) +
          Polynomial.C (Polynomial.C (-15 : ℚ) + Polynomial.C 9 * polyParamP ^ 2) * Polynomial.X +
          Polynomial.C (Polynomial.C (-120 : ℚ)) * Polynomial.X ^ 3
      | 3 => Polynomial.C (Polynomial.C (-225 / 16 : ℚ) +
            Polynomial.C (135 / 8 : ℚ) * polyParamP ^ 2 +
            Polynomial.C (-45 / 16 : ℚ) * polyParamP ^ 4) +
          Polynomial.C (Polynomial.C (-15 : ℚ) * polyParamP +
            Polynomial.C 15 * polyParamP ^ 3) * Polynomial.X +
          Polynomial.C (Polynomial.C (-735 : ℚ) + Polynomial.C 315 * polyParamP ^ 2) *
            Polynomial.X ^ 2 +
          Polynomial.C (Polynomial.C (-3360 : ℚ)) * Polynomial.X ^ 4
      | 4 => Polynomial.C (Polynomial.C (-1575 / 32 : ℚ) * polyParamP +
            Polynomial.C (945 / 16 : ℚ) * polyParamP ^ 3 +
            Polynomial.C (-315 / 32 : ℚ) * polyParamP ^ 5) +
          Polynomial.C (Polynomial.C (-8505 / 4 : ℚ) +
            Polynomial.C (3465 / 2 : ℚ) * polyParamP ^ 2 +
            Polynomial.C (-945 / 4 : ℚ) * polyParamP ^ 4) * Polynomial.X +
          Polynomial.C (Polynomial.C (-630 : ℚ) * polyParamP +
            Polynomial.C 630 * polyParamP ^ 3) * Polynomial.X ^ 2 +
          Polynomial.C (Polynomial.C (-37800 : ℚ) + Polynomial.C 12600 * polyParamP ^ 2) *
            Polynomial.X ^ 3 +
          Polynomial.C (Polynomial.C (-110880 : ℚ)) * Polynomial.X ^ 5
      | _ + 5 => 0 := by
  cases n with
  | zero => rfl
  | succ n => rcases n with _ | _ | _ | _ | n <;> rfl

/-- Explicit evaluation of `twFbarOutPoly` over any `ℚ`-algebra `R` for `n < 5`. -/
theorem twFbarOutPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (E p : R) (n : Fin 5) :
    evalPoly2 E p (twFbarOutPoly n.1) = match n.1 with
      | 0 => -E
      | 1 => (3 / 8 : ℚ) • (p ^ 2 - 1) - 6 * E ^ 2
      | 2 => (3 / 8 : ℚ) • (p ^ 3 - p) + (-15 + 9 * p ^ 2) * E - 120 * E ^ 3
      | 3 => -(225 / 16 : ℚ) • 1 + (135 / 8 : ℚ) • p ^ 2 - (45 / 16 : ℚ) • p ^ 4 +
          (-15 * p + 15 * p ^ 3) * E + (-735 + 315 * p ^ 2) * E ^ 2 - 3360 * E ^ 4
      | 4 => (-(1575 / 32 : ℚ) • p + (945 / 16 : ℚ) • p ^ 3 - (315 / 32 : ℚ) • p ^ 5) +
          (-(8505 / 4 : ℚ) • 1 + (3465 / 2 : ℚ) • p ^ 2 - (945 / 4 : ℚ) • p ^ 4) * E +
          (-630 * p + 630 * p ^ 3) * E ^ 2 + (-37800 + 12600 * p ^ 2) * E ^ 3 - 110880 * E ^ 5
      | _ => 0 := by
  fin_cases n <;>
    simp only [twFbarOutPoly, polyParamP, evalPoly2_apply, Algebra.smul_def,
      Polynomial.map_add, Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_add,
      Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_add, Polynomial.eval₂_neg, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
      neg_div, map_neg, map_ofNat] <;>
    ring

/-- Triple-well inner perturbative WKB cycle coefficients `F̄_{in, n}(E) = 2 * F̄_{out, n}(E)`. -/
def twFbarInPoly (n : ℕ) : Polynomial (Polynomial ℚ) :=
  (2 : ℚ) • twFbarOutPoly n

/-- Definitional unfolding of `twFbarInPoly`. -/
theorem twFbarInPoly_def :
    twFbarInPoly = fun n ↦ (2 : ℚ) • twFbarOutPoly n := (rfl)

/-- Evaluation formula for `twFbarInPoly`. -/
@[simp, grind =]
theorem twFbarInPoly_apply (n : ℕ) :
    twFbarInPoly n = (2 : ℚ) • twFbarOutPoly n := (rfl)

end

end Papers.arxiv_2111_05922
