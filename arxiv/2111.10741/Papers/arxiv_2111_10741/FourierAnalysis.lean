module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, Qaiser Jahan, "Dilation
   Operators in Besov Spaces over Local Fields", arXiv:2111.10741,
   https://arxiv.org/abs/2111.10741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10741.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.Support

/-!
# Fourier Analysis over Local Fields

This module develops the harmonic-analytic foundations of Ashraf and Jahan
(`arXiv:2111.10741`, Sections 2.1--2.2) over a nonarchimedean local field $K$, proved under
standard Lean axioms:

* Exact Fourier and inverse Fourier transforms of fractional ideal indicators
  $\mathbf{1}_{\mathfrak{P}^n}$, two-sided Fourier inversion on Bruhat--Schwartz test functions
  $S(K)$, $L^2$-adjointness, Plancherel isometry, and dilation/translation covariance
  (`Sections 2.1--2.2`).

## Main declarations

* `Papers.arxiv_2111_10741.fourierTest_indicator_valuationBall`,
  `Papers.arxiv_2111_10741.invFourierTest_indicator_valuationBall`: Fourier and inverse Fourier
  transforms of $\mathbf{1}_{\mathfrak{P}^n}$.
* `Papers.arxiv_2111_10741.invFourierTest_fourierTest`,
  `Papers.arxiv_2111_10741.fourierTest_invFourierTest`,
  `Papers.arxiv_2111_10741.fourierTest_adjoint`,
  `Papers.arxiv_2111_10741.invFourierTest_adjoint`,
  `Papers.arxiv_2111_10741.fourierTest_plancherel`,
  `Papers.arxiv_2111_10741.invFourierTest_plancherel`: Fourier inversion, adjointness, and
  Plancherel isometry on $S(K)$.
* `Papers.arxiv_2111_10741.fourierTest_dilate`, `Papers.arxiv_2111_10741.invFourierTest_dilate`,
  `Papers.arxiv_2111_10741.fourierTest_translate`,
  `Papers.arxiv_2111_10741.invFourierTest_translate`: dilation and translation identities.

## Source correspondence

* `main.tex` (`arXiv:2111.10741`):
  - `Sections 2.1--2.2` (lines 285--378): valuation ball transforms, Fourier inversion,
    adjointness, Plancherel, and dilation/translation identities.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2111_10741

/-! ### Self-Dual Fourier Inversion, Plancherel, and Valuation Ball Transforms -/

section FourierProperties

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma toReal_residueCard_zpow (n : ℤ) :
    ((Nat.card 𝓀[K] : ℝ≥0∞) ^ n).toReal = residueCard K ^ n := by
  rw [residueCard_def]
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    rw [zpow_natCast, zpow_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hn.le
    rw [hk, ENNReal.zpow_neg, zpow_neg, ENNReal.toReal_inv, zpow_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, ← zpow_natCast, ← zpow_neg]

theorem localAddHaar_real_valuationBall (n : ℤ) :
    (TauCeti.localAddHaar K).real (TauCeti.valuationBall K n) = residueCard K ^ (-n : ℤ) := by
  rw [Measure.real, TauCeti.localAddHaar_valuationBall, toReal_residueCard_zpow]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma mem_valuationBall_iff_forall_char_eq_one {ψ : K → ℂ}
    (hψ_int : ∀ z ∈ TauCeti.valuationBall K 0, ψ z = 1)
    (hψ_nontriv : ∃ x₀ ∈ TauCeti.valuationBall K (-1), ψ x₀ ≠ 1)
    (n : ℤ) (ξ : K) :
    (∀ x ∈ TauCeti.valuationBall K n, ψ (ξ * x) = 1) ↔ ξ ∈ TauCeti.valuationBall K (-n) := by
  refine ⟨fun hξ ↦ ?_, fun hξ x hx ↦ ?_⟩
  · by_contra hξ_not
    have hξ_ne : ξ ≠ 0 := fun h0 ↦ hξ_not (h0 ▸ TauCeti.zero_mem_valuationBall _)
    set k : ℤ := (TauCeti.normalizedValuation K (Units.mk0 ξ hξ_ne)).toAdd
    have hk_lt : k < -n := by
      by_contra hge; push Not at hge
      refine hξ_not (Or.inr ?_)
      have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 ξ hξ_ne)
      rw [Units.val_mk0] at hc
      rw [hc, ← ofAdd_toAdd (TauCeti.normalizedValuation K (Units.mk0 ξ hξ_ne)),
        ← WithZero.exp_eq_coe_ofAdd]
      exact WithZero.exp_le_exp.mpr hge
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hψ_nontriv
    set u : K := x₀ * ((Units.mk0 ξ hξ_ne)⁻¹ : Kˣ)
    have hinv_mem : (((Units.mk0 ξ hξ_ne)⁻¹ : Kˣ) : K) ∈ TauCeti.valuationBall K (-k) := by
      rw [TauCeti.mem_valuationBall_iff]; right
      rw [TauCeti.normalizedValuationWithZero_coe, map_inv,
        ← ofAdd_toAdd (TauCeti.normalizedValuation K _),
        ← ofAdd_neg, ← WithZero.exp_eq_coe_ofAdd]
    have hu_mem : u ∈ TauCeti.valuationBall K n :=
      (TauCeti.mul_mem_valuationBall hx₀_mem hinv_mem).imp id
        (WithZero.exp_le_exp.mpr (by omega : n ≤ (-1) + (-k))).trans
    have heval := hξ u hu_mem
    have hξu : ξ * u = x₀ := by
      dsimp only [u]; rw [mul_comm ξ, mul_assoc]
      change x₀ * (((Units.mk0 ξ hξ_ne)⁻¹ : Kˣ) * (Units.mk0 ξ hξ_ne : Kˣ) : K) = x₀
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    rw [hξu] at heval
    exact hx₀_ne heval
  · have hprod := TauCeti.mul_mem_valuationBall hξ hx
    rw [show -n + n = 0 by ring] at hprod
    exact hψ_int (ξ * x) hprod

private lemma integral_valuationBall_char_mul {ψ : K → ℂ}
    (hψ_add : ∀ a b : K, ψ (a + b) = ψ a * ψ b)
    (hψ_int : ∀ z ∈ TauCeti.valuationBall K 0, ψ z = 1)
    (hψ_nontriv : ∃ x₀ ∈ TauCeti.valuationBall K (-1), ψ x₀ ≠ 1)
    (n : ℤ) (ξ : K) :
    ∫ x, (TauCeti.valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) x * ψ (ξ * x)
      ∂(TauCeti.localAddHaar K) =
      ((residueCard K ^ (-n : ℤ) : ℝ) : ℂ) *
        (TauCeti.valuationBall K (-n)).indicator (fun _ ↦ (1 : ℂ)) ξ := by
  have hmeas : MeasurableSet (TauCeti.valuationBall K n) := (isOpen_valuationBall n).measurableSet
  have hind (x : K) :
      (TauCeti.valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) x * ψ (ξ * x) =
        (TauCeti.valuationBall K n).indicator (fun z ↦ ψ (ξ * z)) x := by
    by_cases hx : x ∈ TauCeti.valuationBall K n <;> simp [hx]
  simp_rw [hind]
  rw [integral_indicator hmeas]
  by_cases hξ : ξ ∈ TauCeti.valuationBall K (-n)
  · rw [Set.indicator_of_mem hξ, mul_one,
      setIntegral_congr_fun hmeas
        ((mem_valuationBall_iff_forall_char_eq_one hψ_int hψ_nontriv n ξ).mpr hξ),
      setIntegral_const, Complex.real_smul, mul_one, localAddHaar_real_valuationBall]
  · rw [Set.indicator_of_notMem hξ, mul_zero]
    have hnot := mt (mem_valuationBall_iff_forall_char_eq_one hψ_int hψ_nontriv n ξ).mp hξ
    push Not at hnot
    obtain ⟨u, hu_mem, hξu_ne⟩ := hnot
    set I : ℂ := ∫ x in TauCeti.valuationBall K n, ψ (ξ * x) ∂(TauCeti.localAddHaar K)
    have hshift : ψ (ξ * u) * I = I := by
      dsimp only [I]
      rw [← integral_const_mul]
      simp_rw [show ∀ x : K, ψ (ξ * u) * ψ (ξ * x) = ψ (ξ * (x + u)) from fun x ↦ by
        rw [mul_add, add_comm (ξ * x), hψ_add]]
      rw [← integral_indicator hmeas, ← integral_indicator hmeas]
      have hind_shift (x : K) :
          (TauCeti.valuationBall K n).indicator (fun z ↦ ψ (ξ * (z + u))) x =
            (TauCeti.valuationBall K n).indicator (fun z ↦ ψ (ξ * z)) (x + u) := by
        have hmem_iff : x ∈ TauCeti.valuationBall K n ↔ x + u ∈ TauCeti.valuationBall K n :=
          ⟨fun hx ↦ TauCeti.add_mem_valuationBall hx hu_mem, fun hxu ↦ by
            simpa using TauCeti.add_mem_valuationBall hxu (TauCeti.neg_mem_valuationBall hu_mem)⟩
        by_cases hx : x ∈ TauCeti.valuationBall K n <;> simp [hx, hmem_iff.mp, mt hmem_iff.mpr]
      simp_rw [hind_shift]
      exact integral_add_right_eq_self
        ((TauCeti.valuationBall K n).indicator fun z ↦ ψ (ξ * z)) u
    exact (mul_eq_zero.mp (show (ψ (ξ * u) - 1) * I = 0 by linear_combination hshift)).resolve_left
      (sub_ne_zero.mpr hξu_ne)

/-- The Fourier transform of $\mathbf{1}_{\mathfrak{P}^n}$ is
$q^{-n}\mathbf{1}_{\mathfrak{P}^{-n}}$. -/
theorem fourierTest_indicator_valuationBall (fc : FundamentalChar K) (n : ℤ) :
    fourierTest fc ((TauCeti.valuationBall K n).indicator 1) =
      ((residueCard K ^ (-n : ℤ) : ℝ) : ℂ) • (TauCeti.valuationBall K (-n)).indicator 1 := by
  ext ξ
  rw [fourierTest_def, Pi.smul_apply, smul_eq_mul]
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := fc.nontrivial_on_inv_prime
  exact integral_valuationBall_char_mul (ψ := fun z ↦ star (fc.χ z))
    (fun a b ↦ by rw [AddChar.map_add_eq_mul, star_mul, mul_comm])
    (fun z hz ↦ by rw [fc.trivial_on_integer z hz, star_one])
    ⟨x₀, hx₀_mem, fun h ↦ hx₀_ne (star_injective (h.trans (star_one (R := ℂ)).symm))⟩ n ξ

/-- The inverse Fourier transform of $\mathbf{1}_{\mathfrak{P}^n}$ is
$q^{-n}\mathbf{1}_{\mathfrak{P}^{-n}}$. -/
theorem invFourierTest_indicator_valuationBall (fc : FundamentalChar K) (n : ℤ) :
    invFourierTest fc ((TauCeti.valuationBall K n).indicator 1) =
      ((residueCard K ^ (-n : ℤ) : ℝ) : ℂ) • (TauCeti.valuationBall K (-n)).indicator 1 := by
  ext x
  rw [invFourierTest_def, Pi.smul_apply, smul_eq_mul]
  have hcomm :
      (∫ ξ, (TauCeti.valuationBall K n).indicator (1 : K → ℂ) ξ * fc.χ (x * ξ)
        ∂(TauCeti.localAddHaar K)) =
        ∫ ξ, (TauCeti.valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) ξ * fc.χ (x * ξ)
          ∂(TauCeti.localAddHaar K) := rfl
  rw [hcomm]
  exact integral_valuationBall_char_mul (ψ := fun z ↦ fc.χ z)
    (fun a b ↦ AddChar.map_add_eq_mul fc.χ a b)
    fc.trivial_on_integer fc.nontrivial_on_inv_prime n x

/-- The inverse Fourier transform of each canonical dyadic function $\phi_j$ is even:
$\widecheck{\phi}_j(-x) = \widecheck{\phi}_j(x)$. -/
theorem invFourierTest_canonicalDyadic_neg (fc : FundamentalChar K) (j : ℕ) (x : K) :
    invFourierTest fc (canonicalDyadic K j) (-x) =
      invFourierTest fc (canonicalDyadic K j) x := by
  have hind_neg (m : ℤ) (y : K) :
      (TauCeti.valuationBall K m).indicator (1 : K → ℂ) (-y) =
        (TauCeti.valuationBall K m).indicator (1 : K → ℂ) y := by
    by_cases hy : y ∈ TauCeti.valuationBall K m
    · rw [Set.indicator_of_mem (TauCeti.neg_mem_valuationBall hy), Set.indicator_of_mem hy]
      rfl
    · have hny : -y ∉ TauCeti.valuationBall K m := fun h ↦
        hy (by simpa using TauCeti.neg_mem_valuationBall h)
      rw [Set.indicator_of_notMem hny, Set.indicator_of_notMem hy]
  cases j with
  | zero =>
    rw [canonicalDyadic_zero, invFourierTest_indicator_valuationBall]
    simp only [Pi.smul_apply, smul_eq_mul, neg_zero]
    rw [hind_neg]
  | succ n =>
    have hsphere : canonicalDyadic K (n + 1) =
        (TauCeti.valuationBall K (-((n + 1 : ℕ) : ℤ))).indicator 1 -
          (TauCeti.valuationBall K (-(n : ℤ))).indicator 1 := by
      ext ξ
      rw [canonicalDyadic_succ, Pi.sub_apply, TauCeti.valuationSphere_eq_sdiff]
      have hball_eq :
          TauCeti.valuationBall K (-((n + 1 : ℕ) : ℤ) + 1) =
            TauCeti.valuationBall K (-(n : ℤ)) := by
        congr 1; push_cast; ring
      rw [hball_eq]
      by_cases h1 : ξ ∈ TauCeti.valuationBall K (-((n + 1 : ℕ) : ℤ))
      · by_cases h2 : ξ ∈ TauCeti.valuationBall K (-(n : ℤ))
        · rw [Set.indicator_of_notMem (fun h : ξ ∈ _ ∧ ξ ∉ _ ↦ h.2 h2),
            Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, sub_self]
        · rw [Set.indicator_of_mem (show ξ ∈ _ ∧ ξ ∉ _ from ⟨h1, h2⟩),
            Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero]
      · have h2 : ξ ∉ TauCeti.valuationBall K (-(n : ℤ)) := fun h ↦
          h1 (h.imp id (WithZero.exp_le_exp.mpr (by omega)).trans)
        rw [Set.indicator_of_notMem (fun h : ξ ∈ _ ∧ ξ ∉ _ ↦ h1 h.1),
          Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_zero]
    have hlin (y : K) : invFourierTest fc (canonicalDyadic K (n + 1)) y =
        invFourierTest fc ((TauCeti.valuationBall K (-((n + 1 : ℕ) : ℤ))).indicator 1) y -
          invFourierTest fc ((TauCeti.valuationBall K (-(n : ℤ))).indicator 1) y := by
      rw [hsphere, invFourierTest_def, invFourierTest_def, invFourierTest_def]
      simp_rw [Pi.sub_apply, sub_mul]
      have hc : Continuous (fun ξ : K ↦ fc.χ (y * ξ)) :=
        fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id)
      have hi (m : ℤ) : Integrable
          (fun ξ ↦ (TauCeti.valuationBall K m).indicator (1 : K → ℂ) ξ * fc.χ (y * ξ))
          (TauCeti.localAddHaar K) := by
        have hmem := (TauCeti.mem_localSchwartz_iff.mp
          (TauCeti.localSchwartz_indicator_isCompact_isOpen
            (isCompact_valuationBall (K := K) m) (isOpen_valuationBall (K := K) m) (1 : ℂ)))
        exact (hmem.1.continuous.mul hc).integrable_of_hasCompactSupport hmem.2.mul_right
      exact integral_sub (hi _) (hi _)
    rw [hlin (-x), hlin x, invFourierTest_indicator_valuationBall,
      invFourierTest_indicator_valuationBall]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hind_neg, hind_neg]

private noncomputable def unitBilin1 {R : Type*} [CommRing R] : LinearMap.BilinForm R (Fin 1 → R) :=
  Matrix.toBilin' (1 : Matrix (Fin 1) (Fin 1) R)

private lemma unitBilin1_apply {R : Type*} [CommRing R] (x y : Fin 1 → R) :
    unitBilin1 x y = x 0 * y 0 := by
  simp [unitBilin1, Matrix.toBilin'_apply', dotProduct]

private lemma unitBilin1_nondegenerate {F : Type*} [Field F] :
    (unitBilin1 (R := F)).Nondegenerate := by
  rw [← LinearMap.BilinForm.nondegenerate_toMatrix'_iff, Matrix.nondegenerate_iff_det_ne_zero]
  simp [unitBilin1]

private lemma unitBilin1_isSymm {R : Type*} [CommRing R] :
    (unitBilin1 (R := R)).IsSymm where
  eq x y := by simp [unitBilin1_apply, mul_comm]

private lemma invFourierTest_eq_localFourierTransform (fc : FundamentalChar K)
    (φ : K → ℂ) (x : K) :
    invFourierTest fc φ x =
      TauCeti.localFourierTransform unitBilin1 fc.χ
        ((TauCeti.localAddHaar K).map (Homeomorph.funUnique (Fin 1) K).symm)
        (φ ∘ (Homeomorph.funUnique (Fin 1) K))
        ((Homeomorph.funUnique (Fin 1) K).symm x) := by
  let e := (Homeomorph.funUnique (Fin 1) K).symm
  rw [invFourierTest_def, TauCeti.localFourierTransform_def, e.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp [e, unitBilin1_apply, mul_comm]

private lemma fourierTest_eq_localFourierTransform (fc : FundamentalChar K)
    (φ : K → ℂ) (ξ : K) :
    fourierTest fc φ ξ =
      TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ
        ((TauCeti.localAddHaar K).map (Homeomorph.funUnique (Fin 1) K).symm)
        (φ ∘ (Homeomorph.funUnique (Fin 1) K))
        ((Homeomorph.funUnique (Fin 1) K).symm ξ) := by
  let e := (Homeomorph.funUnique (Fin 1) K).symm
  rw [fourierTest_def, TauCeti.localFourierTransform_def, e.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hstar : star (fc.χ (ξ * x)) = fc.χ (-(x * ξ)) := by
    rw [← fc.isSmoothUnitary.apply_neg]; congr 1; ring
  simp [e, unitBilin1_apply, hstar, mul_comm]

private lemma selfDual_measure_eq_map_localAddHaar (fc : FundamentalChar K) :
    ∃ (μ : Measure (Fin 1 → K)), μ.IsAddHaarMeasure ∧
      μ = (TauCeti.localAddHaar K).map (Homeomorph.funUnique (Fin 1) K).symm ∧
      (∀ f ∈ TauCeti.localSchwartz (Fin 1 → K),
        TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ μ
          (TauCeti.localFourierTransform unitBilin1 fc.χ μ f) = f ∧
        TauCeti.localFourierTransform unitBilin1 fc.χ μ
          (TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ μ f) = f) := by
  let e := (Homeomorph.funUnique (Fin 1) K).symm
  let μ1 : Measure (Fin 1 → K) := (TauCeti.localAddHaar K).map e
  have hμ1 : μ1.IsAddHaarMeasure :=
    (AddEquiv.funUnique (Fin 1) K).symm.isAddHaarMeasure_map
      (TauCeti.localAddHaar K) e.continuous e.symm.continuous
  obtain ⟨μ, μ', hμ, hμ', hself, hinv, _, _, _⟩ :=
    TauCeti.poonenTate_local_fourier_plancherel (F := K) (d := 1)
      fc.isSmoothUnitary unitBilin1_nondegenerate
  have hμμ' : μ = μ' := hself (Or.inl unitBilin1_isSymm)
  subst hμμ'
  let c : ℝ≥0 := addHaarScalarFactor μ1 μ
  have hμ1_eq : μ1 = (c : ℝ≥0∞) • μ := isAddLeftInvariant_eq_smul_of_regular μ1 μ
  let φ0 : K → ℂ := (TauCeti.valuationBall K 0).indicator 1
  have hφ0_mem : φ0 ∈ TauCeti.localSchwartz K := canonicalDyadic_mem_testSpace K 0
  have hφ0_1 : φ0 ∘ e.symm ∈ TauCeti.localSchwartz (Fin 1 → K) := by
    rw [TauCeti.localSchwartz_def] at hφ0_mem ⊢
    exact TauCeti.localSchwartz_comp_homeomorph hφ0_mem e.symm
  have hft_φ0 : fourierTest fc φ0 = φ0 := by
    rw [fourierTest_indicator_valuationBall]; simp [φ0]
  have hift_φ0 : invFourierTest fc φ0 = φ0 := by
    rw [invFourierTest_indicator_valuationBall]; simp [φ0]
  have hcalc : invFourierTest fc (fourierTest fc φ0) 0 = ((c : ℝ) * (c : ℝ) : ℂ) := by
    rw [invFourierTest_eq_localFourierTransform]
    change TauCeti.localFourierTransform unitBilin1 fc.χ μ1
      (fourierTest fc φ0 ∘ e.symm) (e 0) = _
    rw [hμ1_eq, TauCeti.localFourierTransform_def,
      integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul,
      ← TauCeti.localFourierTransform_def]
    have hcomp_eq : (fourierTest fc φ0) ∘ e.symm =
        (c : ℂ) • TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ μ (φ0 ∘ e.symm) := by
      ext y
      rw [Function.comp_apply, fourierTest_eq_localFourierTransform,
        show e (e.symm y) = y from e.apply_symm_apply y]
      change TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ μ1 (φ0 ∘ e.symm) y = _
      rw [hμ1_eq, TauCeti.localFourierTransform_def, integral_smul_measure, ENNReal.coe_toReal,
        Complex.real_smul, Pi.smul_apply, smul_eq_mul, ← TauCeti.localFourierTransform_def]
    rw [hcomp_eq, TauCeti.localFourierTransform_smul, Pi.smul_apply, smul_eq_mul,
      (hinv (φ0 ∘ e.symm) hφ0_1).2.2.2, Function.comp_apply]
    have he0 : φ0 (e.symm (e 0)) = 1 := by
      rw [e.symm_apply_apply]; simp [φ0]
    rw [he0, mul_one]
  rw [hft_φ0, hift_φ0] at hcalc
  have hφ0_zero : φ0 0 = 1 := by simp [φ0]
  rw [hφ0_zero] at hcalc
  have hc_sq : (c : ℝ) * (c : ℝ) = 1 :=
    Complex.ofReal_injective (by push_cast; exact hcalc.symm)
  have hc_ge : (1 : ℝ) ≤ (c : ℝ) := by nlinarith [NNReal.coe_nonneg c, hc_sq]
  have hc_le : (c : ℝ) ≤ 1 := by nlinarith [NNReal.coe_nonneg c, hc_sq]
  have hc_one : c = 1 := NNReal.eq (le_antisymm hc_le hc_ge)
  have hμ_eq_μ1 : μ = μ1 := by rw [hμ1_eq, hc_one, ENNReal.coe_one, one_smul]
  exact ⟨μ, hμ, hμ_eq_μ1, fun f hf ↦ ⟨(hinv f hf).2.2.1, (hinv f hf).2.2.2⟩⟩

/-- Two-sided Fourier inversion $\mathcal{F}^{-1}(\mathcal{F}\phi) = \phi$ on $S(K)$. -/
theorem invFourierTest_fourierTest (fc : FundamentalChar K) {φ : K → ℂ}
    (hφ : φ ∈ TestSpace K) :
    invFourierTest fc (fourierTest fc φ) = φ := by
  obtain ⟨μ, _, hμ_eq, hinv⟩ := selfDual_measure_eq_map_localAddHaar fc
  let e := (Homeomorph.funUnique (Fin 1) K).symm
  have hφ1 : φ ∘ e.symm ∈ TauCeti.localSchwartz (Fin 1 → K) := by
    change φ ∈ TauCeti.localSchwartz K at hφ
    rw [TauCeti.localSchwartz_def] at hφ ⊢
    exact TauCeti.localSchwartz_comp_homeomorph hφ e.symm
  ext x
  rw [invFourierTest_eq_localFourierTransform]
  change TauCeti.localFourierTransform unitBilin1 fc.χ
    ((TauCeti.localAddHaar K).map e) (fourierTest fc φ ∘ e.symm) (e x) = φ x
  rw [← hμ_eq]
  have hcomp : (fourierTest fc φ) ∘ e.symm =
      TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ μ (φ ∘ e.symm) := by
    ext y
    rw [Function.comp_apply, fourierTest_eq_localFourierTransform]
    change TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ
      ((TauCeti.localAddHaar K).map e) (φ ∘ e.symm) (e (e.symm y)) = _
    rw [← hμ_eq, e.apply_symm_apply]
  rw [hcomp, (hinv (φ ∘ e.symm) hφ1).2, Function.comp_apply, e.symm_apply_apply]

/-- Two-sided Fourier inversion $\mathcal{F}(\mathcal{F}^{-1}\phi) = \phi$ on $S(K)$. -/
theorem fourierTest_invFourierTest (fc : FundamentalChar K) {φ : K → ℂ}
    (hφ : φ ∈ TestSpace K) :
    fourierTest fc (invFourierTest fc φ) = φ := by
  obtain ⟨μ, _, hμ_eq, hinv⟩ := selfDual_measure_eq_map_localAddHaar fc
  let e := (Homeomorph.funUnique (Fin 1) K).symm
  have hφ1 : φ ∘ e.symm ∈ TauCeti.localSchwartz (Fin 1 → K) := by
    change φ ∈ TauCeti.localSchwartz K at hφ
    rw [TauCeti.localSchwartz_def] at hφ ⊢
    exact TauCeti.localSchwartz_comp_homeomorph hφ e.symm
  ext ξ
  rw [fourierTest_eq_localFourierTransform]
  change TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ
    ((TauCeti.localAddHaar K).map e) (invFourierTest fc φ ∘ e.symm) (e ξ) = φ ξ
  rw [← hμ_eq]
  have hcomp : (invFourierTest fc φ) ∘ e.symm =
      TauCeti.localFourierTransform unitBilin1 fc.χ μ (φ ∘ e.symm) := by
    ext y
    rw [Function.comp_apply, invFourierTest_eq_localFourierTransform]
    change TauCeti.localFourierTransform unitBilin1 fc.χ
      ((TauCeti.localAddHaar K).map e) (φ ∘ e.symm) (e (e.symm y)) = _
    rw [← hμ_eq, e.apply_symm_apply]
  rw [hcomp, (hinv (φ ∘ e.symm) hφ1).1, Function.comp_apply, e.symm_apply_apply]

@[simp]
theorem invFourierTestElem_fourierTestElem (fc : FundamentalChar K) (φ : TestSpace K) :
    invFourierTestElem fc (fourierTestElem fc φ) = φ :=
  Subtype.ext (invFourierTest_fourierTest fc φ.2)

@[simp]
theorem fourierTestElem_invFourierTestElem (fc : FundamentalChar K) (φ : TestSpace K) :
    fourierTestElem fc (invFourierTestElem fc φ) = φ :=
  Subtype.ext (fourierTest_invFourierTest fc φ.2)

/-- Fubini adjointness $\int_K (\mathcal{F}\phi)(\xi)\,\psi(\xi)\,d\xi =
\int_K \phi(x)\,(\mathcal{F}\psi)(x)\,dx$ for $\phi, \psi \in S(K)$. -/
theorem fourierTest_adjoint (fc : FundamentalChar K) {φ ψ : K → ℂ}
    (hφ : φ ∈ TestSpace K) (hψ : ψ ∈ TestSpace K) :
    ∫ ξ, fourierTest fc φ ξ * ψ ξ ∂(TauCeti.localAddHaar K) =
      ∫ x, φ x * fourierTest fc ψ x ∂(TauCeti.localAddHaar K) := by
  let μ := TauCeti.localAddHaar K
  have hφ_int := (TauCeti.localSchwartz_integrable μ hφ).norm
  have hψ_int := (TauCeti.localSchwartz_integrable μ hψ).norm
  have hφ_cont := (TauCeti.mem_localSchwartz_iff.mp hφ).1.continuous
  have hψ_cont := (TauCeti.mem_localSchwartz_iff.mp hψ).1.continuous
  have hχ_cont : Continuous (fun p : K × K ↦ star (fc.χ (p.1 * p.2))) :=
    continuous_star.comp (fc.isSmoothUnitary.1.comp (continuous_fst.mul continuous_snd))
  have hint_prod : Integrable
      (Function.uncurry fun ξ x ↦ φ x * star (fc.χ (ξ * x)) * ψ ξ) (μ.prod μ) := by
    refine (hψ_int.mul_prod hφ_int).mono'
      ((hφ_cont.comp continuous_snd).mul hχ_cont |>.mul (hψ_cont.comp continuous_fst)
        |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    have hunit : ‖star (fc.χ (p.1 * p.2))‖ = 1 := by
      rw [norm_star]; exact fc.isSmoothUnitary.2.1 (p.1 * p.2)
    rw [norm_mul, norm_mul, hunit, mul_one, mul_comm]
  simp_rw [fourierTest_def, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [mul_comm x ξ]; ring

/-- Fubini adjointness $\int_K (\mathcal{F}^{-1}\phi)(x)\,\psi(x)\,dx =
\int_K \phi(\xi)\,(\mathcal{F}^{-1}\psi)(\xi)\,d\xi$ for $\phi, \psi \in S(K)$. -/
theorem invFourierTest_adjoint (fc : FundamentalChar K) {φ ψ : K → ℂ}
    (hφ : φ ∈ TestSpace K) (hψ : ψ ∈ TestSpace K) :
    ∫ x, invFourierTest fc φ x * ψ x ∂(TauCeti.localAddHaar K) =
      ∫ ξ, φ ξ * invFourierTest fc ψ ξ ∂(TauCeti.localAddHaar K) := by
  let μ := TauCeti.localAddHaar K
  have hφ_int := (TauCeti.localSchwartz_integrable μ hφ).norm
  have hψ_int := (TauCeti.localSchwartz_integrable μ hψ).norm
  have hφ_cont := (TauCeti.mem_localSchwartz_iff.mp hφ).1.continuous
  have hψ_cont := (TauCeti.mem_localSchwartz_iff.mp hψ).1.continuous
  have hχ_cont : Continuous (fun p : K × K ↦ fc.χ (p.1 * p.2)) :=
    fc.isSmoothUnitary.1.comp (continuous_fst.mul continuous_snd)
  have hint_prod : Integrable
      (Function.uncurry fun x ξ ↦ φ ξ * fc.χ (x * ξ) * ψ x) (μ.prod μ) := by
    refine (hψ_int.mul_prod hφ_int).mono'
      ((hφ_cont.comp continuous_snd).mul hχ_cont |>.mul (hψ_cont.comp continuous_fst)
        |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, fc.isSmoothUnitary.2.1 (p.1 * p.2), mul_one, mul_comm]
  simp_rw [invFourierTest_def, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [mul_comm ξ x]; ring

omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
private lemma star_mem_testSpace {φ : K → ℂ} (hφ : φ ∈ TestSpace K) :
    (fun x ↦ star (φ x)) ∈ TestSpace K := by
  rcases TauCeti.mem_localSchwartz_iff.mp hφ with ⟨hlc, hsupp⟩
  exact TauCeti.mem_localSchwartz_iff.mpr ⟨hlc.comp star, hsupp.comp_left (star_zero ℂ)⟩

private lemma star_fourierTest_eq_invFourierTest_star (fc : FundamentalChar K) (φ : K → ℂ) (ξ : K) :
    star (fourierTest fc φ ξ) = invFourierTest fc (fun x ↦ star (φ x)) ξ := by
  rw [fourierTest_def, invFourierTest_def]
  change (starL' ℝ : ℂ ≃L[ℝ] ℂ) (∫ x, φ x * star (fc.χ (ξ * x)) ∂(TauCeti.localAddHaar K)) = _
  rw [← (starL' ℝ : ℂ ≃L[ℝ] ℂ).integral_comp_comm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change star (φ x * star (fc.χ (ξ * x))) = star (φ x) * fc.χ (ξ * x)
  rw [star_mul, star_star, mul_comm]

private lemma star_invFourierTest_eq_fourierTest_star (fc : FundamentalChar K) (φ : K → ℂ) (x : K) :
    star (invFourierTest fc φ x) = fourierTest fc (fun ξ ↦ star (φ ξ)) x := by
  rw [invFourierTest_def, fourierTest_def]
  change (starL' ℝ : ℂ ≃L[ℝ] ℂ) (∫ ξ, φ ξ * fc.χ (x * ξ) ∂(TauCeti.localAddHaar K)) = _
  rw [← (starL' ℝ : ℂ ≃L[ℝ] ℂ).integral_comp_comm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  change star (φ ξ * fc.χ (x * ξ)) = star (φ ξ) * star (fc.χ (x * ξ))
  rw [star_mul, mul_comm]

/-- Plancherel isometry $\int_K \|(\mathcal{F}\phi)(\xi)\|^2\,d\xi = \int_K \|\phi(x)\|^2\,dx$
for $\phi \in S(K)$. -/
theorem fourierTest_plancherel (fc : FundamentalChar K) {φ : K → ℂ}
    (hφ : φ ∈ TestSpace K) :
    ∫ ξ, ‖fourierTest fc φ ξ‖ ^ 2 ∂(TauCeti.localAddHaar K) =
      ∫ x, ‖φ x‖ ^ 2 ∂(TauCeti.localAddHaar K) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, ← Complex.conj_mul', ← RCLike.star_def,
    mul_comm (star (fourierTest fc φ _)), mul_comm (star (φ _)),
    star_fourierTest_eq_invFourierTest_star]
  rw [fourierTest_adjoint fc hφ (invFourierTest_mem fc (star_mem_testSpace hφ)),
    fourierTest_invFourierTest fc (star_mem_testSpace hφ)]

/-- Plancherel isometry $\int_K \|(\mathcal{F}^{-1}\phi)(x)\|^2\,dx = \int_K \|\phi(\xi)\|^2\,d\xi$
for $\phi \in S(K)$. -/
theorem invFourierTest_plancherel (fc : FundamentalChar K) {φ : K → ℂ}
    (hφ : φ ∈ TestSpace K) :
    ∫ x, ‖invFourierTest fc φ x‖ ^ 2 ∂(TauCeti.localAddHaar K) =
      ∫ ξ, ‖φ ξ‖ ^ 2 ∂(TauCeti.localAddHaar K) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, ← Complex.conj_mul', ← RCLike.star_def,
    mul_comm (star (invFourierTest fc φ _)), mul_comm (star (φ _)),
    star_invFourierTest_eq_fourierTest_star]
  rw [invFourierTest_adjoint fc hφ (fourierTest_mem fc (star_mem_testSpace hφ)),
    invFourierTest_fourierTest fc (star_mem_testSpace hφ)]

theorem map_mulLeft_localAddHaar (u : Kˣ) :
    (TauCeti.localAddHaar K).map (Homeomorph.mulLeft₀ (u : K) u.ne_zero) =
      ENNReal.ofReal (localAbs K ((u⁻¹ : Kˣ) : K)) • TauCeti.localAddHaar K := by
  let e : K ≃ₜ K := Homeomorph.mulLeft₀ (u : K) u.ne_zero
  let e_add : K ≃+ K :=
    { toEquiv := e.toEquiv
      map_add' := fun x y ↦ mul_add (u : K) x y }
  let μ := (TauCeti.localAddHaar K).map e
  have hμ_haar : μ.IsAddHaarMeasure :=
    e_add.isAddHaarMeasure_map (TauCeti.localAddHaar K) e.continuous e.symm.continuous
  let c : ℝ≥0 := addHaarScalarFactor μ (TauCeti.localAddHaar K)
  have hμ_eq : μ = (c : ℝ≥0∞) • TauCeti.localAddHaar K :=
    isAddLeftInvariant_eq_smul_of_regular μ (TauCeti.localAddHaar K)
  have hpre : e ⁻¹' (𝒪[K] : Set K) = ((u⁻¹ : Kˣ) : K) • (𝒪[K] : Set K) := by
    ext x
    simp only [mem_preimage, mem_smul_set, SetLike.mem_coe, smul_eq_mul]
    change (u : K) * x ∈ 𝒪[K] ↔ ∃ y ∈ 𝒪[K], ((u⁻¹ : Kˣ) : K) * y = x
    refine ⟨fun hux ↦ ⟨(u : K) * x, hux, ?_⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · rw [← hyx, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]; exact hy
  have hvol : μ (𝒪[K] : Set K) =
      (TauCeti.normalizedAbsoluteValue K ((u⁻¹ : Kˣ) : K) : ℝ≥0∞) := by
    change ((TauCeti.localAddHaar K).map e) (𝒪[K] : Set K) = _
    rw [e.measurableEmbedding.map_apply, hpre,
      TauCeti.addHaar_smul_units (TauCeti.localAddHaar K) (u⁻¹),
      TauCeti.localAddHaar_integer, mul_one]
  have hc_val : (c : ℝ≥0∞) = (TauCeti.normalizedAbsoluteValue K ((u⁻¹ : Kˣ) : K) : ℝ≥0∞) := by
    have h1 := congrArg (fun ν : Measure K ↦ ν (𝒪[K] : Set K)) hμ_eq
    change μ (𝒪[K] : Set K) = ((c : ℝ≥0∞) • TauCeti.localAddHaar K) (𝒪[K] : Set K) at h1
    rw [hvol, smul_apply, smul_eq_mul, TauCeti.localAddHaar_integer, mul_one] at h1
    exact h1.symm
  have hc_real : ENNReal.ofReal (localAbs K ((u⁻¹ : Kˣ) : K)) = (c : ℝ≥0∞) := by
    rw [hc_val, localAbs_def]
    exact ENNReal.ofReal_coe_nnreal
      (p := (TauCeti.normalizedAbsoluteValue K ((u⁻¹ : Kˣ) : K) : ℝ≥0))
  rw [hc_real]; exact hμ_eq

private lemma integral_mul_left_localAddHaar (u : Kˣ) (f : K → ℂ) :
    ∫ x, f ((u : K) * x) ∂(TauCeti.localAddHaar K) =
      (localAbs K ((u⁻¹ : Kˣ) : K) : ℂ) * ∫ y, f y ∂(TauCeti.localAddHaar K) := by
  let e : K ≃ₜ K := Homeomorph.mulLeft₀ (u : K) u.ne_zero
  change ∫ x, f (e x) ∂(TauCeti.localAddHaar K) = _
  rw [← e.measurableEmbedding.integral_map, map_mulLeft_localAddHaar, integral_smul_measure,
    ENNReal.toReal_ofReal (localAbs_nonneg K _), Complex.real_smul]

omit [MeasurableSpace K] [BorelSpace K] in
theorem localAbs_zpow_uniformizer {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (m : ℤ) :
    localAbs K ((ϖ ^ m : Kˣ) : K) = residueCard K ^ (-m : ℤ) := by
  rw [localAbs_def, TauCeti.normalizedAbsoluteValue_coe,
    TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd,
    NNRat.cast_zpow, NNRat.cast_natCast, residueCard_def]

/-- Fourier transform of a dilated function:
$\mathcal{F}(T_k \phi)(\xi) = q^{-k}(\mathcal{F}\phi)(\mathfrak{p}^k \xi)$. -/
theorem fourierTest_dilate (fc : FundamentalChar K) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (k : ℤ) (φ : K → ℂ) (ξ : K) :
    fourierTest fc (dilateFn ϖ k φ) ξ =
      ((residueCard K ^ (-k : ℤ) : ℝ) : ℂ) *
        fourierTest fc φ (((ϖ ^ k : Kˣ) : K) * ξ) := by
  rw [fourierTest_def, fourierTest_def]
  set u : Kˣ := ϖ ^ (-k : ℤ)
  have hu_inv : u⁻¹ = ϖ ^ k := by dsimp only [u]; rw [← zpow_neg, neg_neg]
  have harg (x : K) :
      dilateFn ϖ k φ x * star (fc.χ (ξ * x)) =
        φ ((u : K) * x) * star (fc.χ ((((ϖ ^ k : Kˣ) : K) * ξ) * ((u : K) * x))) := by
    rw [dilateFn_apply]
    congr 3
    have hmul : (((ϖ ^ k : Kˣ) : K) * ((u : K) * x)) = x := by
      rw [← mul_assoc, ← Units.val_mul, ← hu_inv, inv_mul_cancel, Units.val_one, one_mul]
    calc ξ * x = ξ * (((ϖ ^ k : Kˣ) : K) * ((u : K) * x)) := by rw [hmul]
      _ = (((ϖ ^ k : Kˣ) : K) * ξ) * ((u : K) * x) := by ring
  simp_rw [harg]
  rw [integral_mul_left_localAddHaar u (fun y ↦ φ y * star (fc.χ ((((ϖ ^ k : Kˣ) : K) * ξ) * y))),
    hu_inv, localAbs_zpow_uniformizer hϖ k]

/-- Inverse Fourier transform of a dilated function $T_k \phi$:
$\mathcal{F}^{-1}(T_k \phi)(x) = q^{-k}(\mathcal{F}^{-1}\phi)(\mathfrak{p}^k x)$. -/
theorem invFourierTest_dilate (fc : FundamentalChar K) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (k : ℤ) (φ : K → ℂ) (x : K) :
    invFourierTest fc (dilateFn ϖ k φ) x =
      ((residueCard K ^ (-k : ℤ) : ℝ) : ℂ) *
        invFourierTest fc φ (((ϖ ^ k : Kˣ) : K) * x) := by
  rw [invFourierTest_def, invFourierTest_def]
  set u : Kˣ := ϖ ^ (-k : ℤ)
  have hu_inv : u⁻¹ = ϖ ^ k := by dsimp only [u]; rw [← zpow_neg, neg_neg]
  have harg (ξ : K) :
      dilateFn ϖ k φ ξ * fc.χ (x * ξ) =
        φ ((u : K) * ξ) * fc.χ ((((ϖ ^ k : Kˣ) : K) * x) * ((u : K) * ξ)) := by
    rw [dilateFn_apply]
    congr 2
    have hmul : (((ϖ ^ k : Kˣ) : K) * ((u : K) * ξ)) = ξ := by
      rw [← mul_assoc, ← Units.val_mul, ← hu_inv, inv_mul_cancel, Units.val_one, one_mul]
    calc x * ξ = x * (((ϖ ^ k : Kˣ) : K) * ((u : K) * ξ)) := by rw [hmul]
      _ = (((ϖ ^ k : Kˣ) : K) * x) * ((u : K) * ξ) := by ring
  simp_rw [harg]
  rw [integral_mul_left_localAddHaar u (fun η ↦ φ η * fc.χ ((((ϖ ^ k : Kˣ) : K) * x) * η)),
    hu_inv, localAbs_zpow_uniformizer hϖ k]

/-- Fourier transform of a translated function:
$\mathcal{F}(\tau_h \phi)(\xi) = \overline{\chi(\xi h)} (\mathcal{F}\phi)(\xi)$. -/
theorem fourierTest_translate (fc : FundamentalChar K) (h : K) (φ : K → ℂ) (ξ : K) :
    fourierTest fc (fun x ↦ φ (x - h)) ξ = star (fc.χ (ξ * h)) * fourierTest fc φ ξ := by
  rw [fourierTest_def, fourierTest_def, ← integral_const_mul]
  have hshift :
      ∫ x, φ (x - h) * star (fc.χ (ξ * x)) ∂(TauCeti.localAddHaar K) =
        ∫ x, φ x * star (fc.χ (ξ * (x + h))) ∂(TauCeti.localAddHaar K) := by
    have heq := integral_add_right_eq_self (μ := TauCeti.localAddHaar K)
      (fun x ↦ φ (x - h) * star (fc.χ (ξ * x))) h
    simpa [add_sub_cancel_right] using heq.symm
  rw [hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_add, AddChar.map_add_eq_mul, star_mul]
  ring

/-- Inverse Fourier transform of a translated function:
$\mathcal{F}^{-1}(\tau_h \phi)(x) = \chi(x h) (\mathcal{F}^{-1}\phi)(x)$. -/
theorem invFourierTest_translate (fc : FundamentalChar K) (h : K) (φ : K → ℂ) (x : K) :
    invFourierTest fc (fun ξ ↦ φ (ξ - h)) x = fc.χ (x * h) * invFourierTest fc φ x := by
  rw [invFourierTest_def, invFourierTest_def, ← integral_const_mul]
  have hshift :
      ∫ ξ, φ (ξ - h) * fc.χ (x * ξ) ∂(TauCeti.localAddHaar K) =
        ∫ ξ, φ ξ * fc.χ (x * (ξ + h)) ∂(TauCeti.localAddHaar K) := by
    have heq := integral_add_right_eq_self (μ := TauCeti.localAddHaar K)
      (fun ξ ↦ φ (ξ - h) * fc.χ (x * ξ)) h
    simpa [add_sub_cancel_right] using heq.symm
  rw [hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [mul_add, AddChar.map_add_eq_mul]
  ring

end FourierProperties


end Papers.arxiv_2111_10741
