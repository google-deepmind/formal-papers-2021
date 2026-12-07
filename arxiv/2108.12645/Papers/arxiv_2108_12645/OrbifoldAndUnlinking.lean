module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Ekholm, Piotr Kucharski, Pietro
   Longhi, "Knot homologies and generalized quiver partition functions", arXiv:2108.12645 (v2),
   https://arxiv.org/abs/2108.12645. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGauss
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2108_12645.QuantumOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orbifold Disk Splitting, Linked Annuli, Bott-Vortex Refinement, and Unlinking

Algebraic and formal power series identities for multiply-wrapped basic holomorphic disks,
orbifold multi-cover splitting, linked holomorphic annuli, Bott-vortex refinement, and unlinking
with multiply-wrapped disks.

## Main declarations

- `m2M5Skein_disk_solve`, `glued_disk_multiCover_contrib`, `qPochhammer_pow_eq_prod_roots`,
  `resolvedOrbifoldSeries_neg_one`: M2-M5 skein shift, `μ`-way orbifold gluing cancellation,
  root-of-unity factorization, and `O(0) ⊕ O(-2) → ℂℙ¹` orbifold limit.
- `orbifoldDiskSeries_annihilator`, `standardDenomDiskSeries_recurrence`: quantum curve
  annihilation and standard-denominator shift recurrence.
- `vortexShiftBlockOp_pow_one`, `refinedDiskSeries_vortex_recursion`, `bott_morse_single_disk`,
  `card_level2QuadrantSlice_eq_add_shifted`, `level2_distinguishable_vs_indistinguishable`,
  `unrefined_mult_denom_compensation`: nested linked annuli, Bott-vortex refinement, and vortex
  simplex/denominator identities.
- `psiSeries_pow_eq_prod_roots`, `unlinking_root_average_eq`, `unlinking_one_eq_linked_quiver`:
  dilogarithm orbifold splitting and formal power series unlinking.

## Source correspondence

Formalizes Sections 3.1.1–3.1.3 (`eq:M2-M5-skein-disk`, `eq:rootsofunity`, `eq:2-to-1-disks`,
`eq:orbifold-classical-curve`, `eq:C2-orbifold-curve`, `eq:muorbifold`, `eq:M2-M5-skein-mu-times`,
`eq:classical-curve-single`), Section 3.2 (`eq:Morse`, `eq:Bott`), and Section 3.7 of
`arXiv:2108.12645v2`, under standard Lean axioms.

## Formalization Notes notes

- In `eq:M2-M5-skein-disk`, the printed LHS `q^{2d} ξ - ξ = x^d / d` has opposite sign to Figure 1
  and the stated solution `ξ = x^d / (d (1 - q^{2d}))`; both signs are recorded below.
- In Section 3.1.3, the shift identity for `tilde P = (x^μ; q^2)_∞⁻¹` prints `(x^μ; q^{2μ})_∞⁻¹`
  in place of `(x^μ; q^2)_∞⁻¹`; `standardDenomDiskSeries_recurrence` proves the exact recurrence.
- In Section 3.7, the root-of-unity average produces `(q^μ x_2 x_1^μ)^d` rather than
  `(q x_2 x_1^μ)^d`; `unlinking_root_average_eq` proves the exact repaired series.
-/

public section

namespace Papers.arxiv_2108_12645

open QAnalogue
open MvPowerSeries (coeff monomial X_pow_eq coeff_monomial coeff_monomial_mul coeff_one coeff_smul
  monomial_mul_monomial)

/-! ### Section 1: Skein shift and orbifold multi-cover splitting -/

section OrbifoldSplitting

private lemma qPochhammer_eq_tauCeti {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    QAnalogue.qPochhammer a q n = TauCeti.qPochhammer a q n := by
  rw [QAnalogue.qPochhammer_def, TauCeti.qPochhammer_def]

/-- Exact solution of the M2-M5 skein relation `ξ - q^(2d) ξ = x^d / d`. -/
theorem m2M5Skein_disk_solve {K : Type*} [Field K] {q x ξ : K} {d : ℕ}
    (hq : q ^ (2 * d) ≠ 1) (hd : (d : K) ≠ 0) :
    ξ - q ^ (2 * d) * ξ = x ^ d / (d : K) ↔
      ξ = x ^ d / ((d : K) * (1 - q ^ (2 * d))) := by
  have h1 : 1 - q ^ (2 * d) ≠ 0 := sub_ne_zero.mpr hq.symm
  constructor <;> intro h
  · rw [eq_div_iff (mul_ne_zero hd h1)]
    have hm : (1 - q ^ (2 * d)) * ξ = x ^ d / (d : K) := by linear_combination h
    calc ξ * ((d : K) * (1 - q ^ (2 * d))) = (d : K) * ((1 - q ^ (2 * d)) * ξ) := by ring
      _ = x ^ d := by rw [hm, mul_div_cancel₀ _ hd]
  · rw [h]; field_simp [hd, h1]

/-- Opposite-sign solution of `q^(2d) ξ - ξ = x^d / d`. -/
theorem m2M5Skein_disk_solve_opp {K : Type*} [Field K] {q x ξ : K} {d : ℕ}
    (hq : q ^ (2 * d) ≠ 1) (hd : (d : K) ≠ 0) :
    q ^ (2 * d) * ξ - ξ = x ^ d / (d : K) ↔
      ξ = -(x ^ d / ((d : K) * (1 - q ^ (2 * d)))) := by
  have h := m2M5Skein_disk_solve (x := x) (ξ := -ξ) hq hd
  exact ⟨fun h0 ↦ by have h1 := h.mp (by linear_combination h0); linear_combination -h1,
    fun h0 ↦ by have h1 := h.mpr (by linear_combination -h0); linear_combination h1⟩

/-- Gluing `μ` ways cancels `1 / (μ d)` to yield `1 / (d (1 - (q^(2μ))^d))`. -/
theorem glued_disk_multiCover_contrib {K : Type*} [Field K] (q : K) {μ d : ℕ}
    (hμ : (μ : K) ≠ 0) :
    (μ : K) * (1 / ((μ : K) * (d : K)) * (1 / (1 - q ^ (2 * μ * d)))) =
      1 / (d : K) * (1 / (1 - (q ^ (2 * μ)) ^ d)) := by
  rw [← pow_mul]; field_simp [hμ]

/-- Finite skein-shift identity `(1 - x) (q^2 x; q^2)_n = (1 - x q^(2n)) (x; q^2)_n`. -/
theorem qPochhammer_shift_skein {R : Type*} [CommRing R] (x q : R) (n : ℕ) :
    (1 - x) * qPochhammer (q ^ 2 * x) (q ^ 2) n =
      (1 - x * q ^ (2 * n)) * qPochhammer x (q ^ 2) n := by
  have h1 := qPochhammer_succ_left x (q ^ 2) n
  have h2 := qPochhammer_succ_right x (q ^ 2) n
  rw [mul_comm x (q ^ 2)] at h1; rw [← pow_mul] at h2; rw [← h1, h2, mul_comm]

/-- Degree-2 orbifold splitting `(x^2; q^4)_n = (x; q^2)_n (-x; q^2)_n`. -/
theorem qPochhammer_two_eq_mul_neg {R : Type*} [CommRing R] (x q : R) (n : ℕ) :
    qPochhammer (x ^ 2) (q ^ 4) n = qPochhammer x (q ^ 2) n * qPochhammer (-x) (q ^ 2) n := by
  simp only [qPochhammer_eq_tauCeti, show q ^ 4 = (q ^ 2) ^ 2 by ring]
  exact QCalculus.qPochhammer_sq_sq x (q ^ 2) n

/-- Primitive-root factorization `∏_{k < μ} (1 - ω^k • u) = 1 - u^μ` in any commutative
`R`-algebra `A`. -/
theorem prod_one_sub_root_mul {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    {ω : R} {μ : ℕ} (hμ : 0 < μ) (hω : IsPrimitiveRoot ω μ) (u : A) :
    ∏ k ∈ Finset.range μ, (1 - (ω ^ k) • u) = 1 - u ^ μ := by
  classical
  have hωP : IsPrimitiveRoot (Polynomial.C ω) μ := hω.map_of_injective Polynomial.C_injective
  have hImg : Finset.image (fun k ↦ (Polynomial.C ω) ^ k) (Finset.range μ) =
      Polynomial.nthRootsFinset μ (1 : Polynomial R) := by
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      rw [Polynomial.mem_nthRootsFinset hμ, ← pow_mul, mul_comm, pow_mul, hωP.pow_eq_one, one_pow]
    · rw [Finset.card_image_of_injOn hωP.injOn_pow, Finset.card_range, hωP.card_nthRootsFinset]
  have hpoly : (1 : Polynomial R) - Polynomial.X ^ μ =
      ∏ k ∈ Finset.range μ, (1 - Polynomial.C (ω ^ k) * Polynomial.X) := by
    have hfac := hωP.pow_sub_pow_eq_prod_sub_mul (1 : Polynomial R) Polynomial.X hμ
    rw [one_pow, ← hImg, Finset.prod_image hωP.injOn_pow] at hfac
    simpa [map_pow] using hfac
  have heval := congrArg (Polynomial.aeval u) hpoly
  simp only [map_sub, map_one, map_prod, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    Polynomial.aeval_X, ← Algebra.smul_def] at heval
  exact heval.symm

/-- General orbifold splitting `(x^μ; q^(2μ))_n = ∏_{k < μ} (ω^k x; q^2)_n`. -/
theorem qPochhammer_pow_eq_prod_roots {R : Type*} [CommRing R] [IsDomain R]
    {ω : R} {μ : ℕ} (hμ : 0 < μ) (hω : IsPrimitiveRoot ω μ) (x q : R) (n : ℕ) :
    qPochhammer (x ^ μ) (q ^ (2 * μ)) n =
      ∏ k ∈ Finset.range μ, qPochhammer (ω ^ k * x) (q ^ 2) n := by
  simp only [qPochhammer_def]; rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpow : x ^ μ * (q ^ (2 * μ)) ^ j = (x * (q ^ 2) ^ j) ^ μ := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    exact congrArg (x ^ μ * q ^ ·) (by ring)
  rw [hpow, ← prod_one_sub_root_mul (A := R) hμ hω (x * (q ^ 2) ^ j)]
  exact Finset.prod_congr rfl fun k _ ↦ by simp [smul_eq_mul, mul_assoc]

/-- Classical mirror curve of `O(0) ⊕ O(-2) → ℂℙ¹` and its `Q = -1` orbifold limit. -/
theorem orbifold_mirror_curve_two_classical {R : Type*} [CommRing R] (x y Q : R) :
    (1 - y - (1 + Q) * x + Q * x ^ 2 = 0 ↔ y = (1 - x) * (1 - Q * x)) ∧
      (1 - x) * (1 - (-1 : R) * x) = 1 - x ^ 2 :=
  ⟨⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩, by ring⟩

/-- Quantum orbifold mirror curve factorization `(1 - x̂)(1 + x̂) = 1 - x̂^2`. -/
theorem orbifold_mirror_curve_two_op {K : Type*} [Field K] :
    ((1 - xOp 0) * (1 + xOp 0) : Module.End K (MvPowerSeries (Fin 1) K)) = 1 - xOp 0 ^ 2 := by
  ext f e
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self,
    xOp_apply, xOp_pow_apply]
  exact congrArg (coeff e) (by ring)

/-- Classical mirror curve limit for the `ℤ / μ ℤ` orbifold: `∏_{k < μ} (1 - ω^k x) = 1 - x^μ`. -/
theorem orbifold_mirror_curve_mu {R : Type*} [CommRing R] [IsDomain R]
    {ω : R} {μ : ℕ} (hμ : 0 < μ) (hω : IsPrimitiveRoot ω μ) (x : R) :
    ∏ k ∈ Finset.range μ, (1 - ω ^ k * x) = 1 - x ^ μ := by
  simpa [smul_eq_mul] using prod_one_sub_root_mul (A := R) hμ hω x

end OrbifoldSplitting

/-! ### Section 2: Semiclassical consequences of basic disk denominators -/

section DiskDenominators

variable {K : Type*} [Field K]

local notation "PS1" => MvPowerSeries (Fin 1) K
local notation "PS1End" => Module.End K (MvPowerSeries (Fin 1) K)

private lemma fin1_eq_single (e : Fin 1 →₀ ℕ) : e = Finsupp.single 0 (e 0) :=
  Finsupp.ext fun i ↦ by fin_cases i; simp

private noncomputable def multSeries (μ : ℕ+) (c : ℕ → K) : PS1 :=
  fun e ↦ if (μ : ℕ) ∣ e 0 then c (e 0 / (μ : ℕ)) else 0

private lemma coeff_multSeries (μ : ℕ+) (c : ℕ → K) (e : Fin 1 →₀ ℕ) :
    coeff e (multSeries μ c) = if (μ : ℕ) ∣ e 0 then c (e 0 / (μ : ℕ)) else 0 := by rfl

private lemma coeff_X_pow_mul_multSeries (μ : ℕ+) (c : ℕ → K) (e : Fin 1 →₀ ℕ) :
    coeff e (MvPowerSeries.X 0 ^ (μ : ℕ) * multSeries μ c) =
      if (μ : ℕ) ∣ e 0 ∧ (μ : ℕ) ≤ e 0 then c (e 0 / (μ : ℕ) - 1) else 0 := by
  rw [X_pow_eq, coeff_monomial_mul, one_mul, coeff_multSeries, Finsupp.tsub_apply,
    Finsupp.single_eq_same]
  simp only [Finsupp.single_le_iff]
  by_cases hle : (μ : ℕ) ≤ e 0
  · by_cases hdvd : (μ : ℕ) ∣ e 0
    · obtain ⟨d, hd⟩ := hdvd
      cases d with
      | zero => exfalso; have := μ.pos; omega
      | succ k =>
        have hsub : e 0 - (μ : ℕ) = (μ : ℕ) * k := by rw [hd, Nat.mul_succ]; omega
        have hdvd' : (μ : ℕ) ∣ e 0 - (μ : ℕ) := ⟨k, hsub⟩
        have hall : (μ : ℕ) ∣ e 0 ∧ (μ : ℕ) ≤ e 0 := ⟨⟨k + 1, hd⟩, hle⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hdvd' h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hall h),
          hsub, hd, Nat.mul_div_right _ μ.pos, Nat.mul_div_right _ μ.pos, Nat.add_sub_cancel]
    · have hdvd' : ¬ (μ : ℕ) ∣ e 0 - (μ : ℕ) := fun ⟨k, hk⟩ ↦
        hdvd ⟨k + 1, by rw [Nat.mul_succ]; omega⟩
      simp [hle, hdvd, hdvd']
  · simp [hle]

/-- Single `μ`-times wrapped disk series `P = ∑_{d ≥ 0} x^(μ d) / (q^(2μ); q^(2μ))_d`. -/
noncomputable def orbifoldDiskSeries (q : Kˣ) (μ : ℕ+) : PS1 :=
  multSeries μ fun d ↦ (qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) d)⁻¹

lemma orbifoldDiskSeries_def (q : Kˣ) (μ : ℕ+) :
    orbifoldDiskSeries q μ = fun e ↦ if (μ : ℕ) ∣ e 0 then
      (qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) (e 0 / (μ : ℕ)))⁻¹
    else 0 := by rfl

@[simp] lemma coeff_orbifoldDiskSeries (q : Kˣ) (μ : ℕ+) (e : Fin 1 →₀ ℕ) :
    coeff e (orbifoldDiskSeries q μ) = if (μ : ℕ) ∣ e 0 then
      (qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) (e 0 / (μ : ℕ)))⁻¹
    else 0 := by rfl

/-- Degree-`μ d` coefficient of `orbifoldDiskSeries`. -/
theorem coeff_orbifoldDiskSeries_mul (q : Kˣ) (μ : ℕ+) (d : ℕ) :
    coeff (Finsupp.single 0 ((μ : ℕ) * d)) (orbifoldDiskSeries q μ) =
      (qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) d)⁻¹ := by
  simp [Nat.mul_div_right d μ.pos]

/-- Quantum curve annihilation `(1 - ŷ - x̂^μ) P = 0` for the orbifold disk series `P`. -/
theorem orbifoldDiskSeries_annihilator {q : Kˣ} (hq : IsQGeneric q) (μ : ℕ+) :
    ((1 - yOp q 0 - xOp 0 ^ (μ : ℕ) : PS1End)) (orbifoldDiskSeries q μ) = 0 := by
  ext e
  rw [map_zero, LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self, map_sub, map_sub,
    coeff_yOp, xOp_pow_apply, orbifoldDiskSeries, coeff_X_pow_mul_multSeries, coeff_multSeries]
  by_cases hdvd : (μ : ℕ) ∣ e 0
  · obtain ⟨d, hd⟩ := hdvd
    cases d with
    | zero =>
      have he0 : e 0 = 0 := by simpa using hd
      simp [he0, show ¬ (μ : ℕ) ≤ 0 by have := μ.pos; omega]
    | succ k =>
      have hle : (μ : ℕ) ≤ e 0 := by rw [hd]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      have hne : 1 - (q : K) ^ (2 * (μ : ℕ)) * ((q : K) ^ (2 * (μ : ℕ))) ^ k ≠ 0 := by
        rw [← pow_mul, ← pow_add, sub_ne_zero,
          show 2 * (μ : ℕ) + 2 * (μ : ℕ) * k = 2 * ((μ : ℕ) * (k + 1)) by ring]
        exact (hq.pow_two_mul_ne_one (Nat.mul_pos μ.pos (Nat.succ_pos k))).symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k + 1, hd⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨⟨k + 1, hd⟩, hle⟩ h), hd,
        Nat.mul_div_right (k + 1) μ.pos, Nat.add_sub_cancel, qPochhammer_succ_right, mul_inv,
        show ((q ^ (2 * (((μ : ℕ) * (k + 1) : ℕ) : ℤ)) : Kˣ) : K) =
          (q : K) ^ (2 * (μ : ℕ)) * ((q : K) ^ (2 * (μ : ℕ))) ^ k by
            rw [Units.val_zpow_eq_zpow_val, ← pow_mul, ← pow_add, ← zpow_natCast]
            congr 1; push_cast; ring]
      field_simp [hne]; ring
  · simp [hdvd]

/-- Equivalent `ŷ`-shift form `ŷ P = (1 - x̂^μ) P` of `orbifoldDiskSeries_annihilator`. -/
theorem yOp_orbifoldDiskSeries {q : Kˣ} (hq : IsQGeneric q) (μ : ℕ+) :
    yOp q 0 (orbifoldDiskSeries q μ) =
      ((1 - xOp 0 ^ (μ : ℕ) : PS1End)) (orbifoldDiskSeries q μ) := by
  have h := orbifoldDiskSeries_annihilator hq μ
  simp only [LinearMap.sub_apply, one_apply_eq_self] at h ⊢
  exact eq_of_sub_eq_zero (by linear_combination -h)

/-- Scaled once-around disk series `(Q x; q^2)_∞⁻¹ = ∑_{d ≥ 0} Q^d x^d / (q^2; q^2)_d`. -/
noncomputable def scaledDiskSeries (Q : K) (q : Kˣ) : PS1 :=
  fun e ↦ Q ^ (e 0) * (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (e 0))⁻¹

lemma scaledDiskSeries_def (Q : K) (q : Kˣ) :
    scaledDiskSeries Q q =
      fun e ↦ Q ^ (e 0) * (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (e 0))⁻¹ := by rfl

@[simp] lemma coeff_scaledDiskSeries (Q : K) (q : Kˣ) (e : Fin 1 →₀ ℕ) :
    coeff e (scaledDiskSeries Q q) =
      Q ^ (e 0) * (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (e 0))⁻¹ := by rfl

@[simp] lemma scaledDiskSeries_one (q : Kˣ) : scaledDiskSeries 1 q = orbifoldDiskSeries q 1 := by
  ext e; simp [Nat.div_one]

private lemma yOp_scaledDiskSeries (Q : K) {q : Kˣ} (hq : IsQGeneric q) :
    yOp q 0 (scaledDiskSeries Q q) =
      ((1 : PS1) - Q • MvPowerSeries.X 0) * scaledDiskSeries Q q := by
  ext e
  rw [coeff_yOp, sub_mul, one_mul, map_sub, smul_mul_assoc, coeff_smul,
    ← pow_one (MvPowerSeries.X 0), X_pow_eq,
    coeff_monomial_mul, one_mul, coeff_scaledDiskSeries, coeff_scaledDiskSeries]
  rcases eq_or_ne (e 0) 0 with h0 | h0
  · have hnot : ¬ Finsupp.single (0 : Fin 1) 1 ≤ e := by simp [Finsupp.single_le_iff, h0]
    simp [h0, hnot]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hle : Finsupp.single (0 : Fin 1) 1 ≤ e :=
      Finsupp.single_le_iff.mpr (by omega)
    have hne : 1 - (q : K) ^ 2 * ((q : K) ^ 2) ^ k ≠ 0 := by
      rw [← pow_mul, ← pow_add, sub_ne_zero, show 2 + 2 * k = 2 * (k + 1) by ring]
      exact (hq.pow_two_mul_ne_one (Nat.succ_pos k)).symm
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), Finsupp.tsub_apply, Finsupp.single_eq_same,
      hk, Nat.succ_eq_add_one, Nat.add_sub_cancel, qPochhammer_succ_right, mul_inv, pow_succ Q k,
      show ((q ^ (2 * ((k + 1 : ℕ) : ℤ)) : Kˣ) : K) = (q : K) ^ 2 * ((q : K) ^ 2) ^ k by
        rw [Units.val_zpow_eq_zpow_val, ← pow_mul, ← pow_add, ← zpow_natCast]
        congr 1; push_cast; ring]
    field_simp [hne]; ring

private lemma yOp_mul_ps1 (q : Kˣ) (f g : PS1) :
    yOp q 0 (f * g) = yOp q 0 f * yOp q 0 g := by
  ext e
  rw [coeff_yOp, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsum := congrArg (fun u : Fin 1 →₀ ℕ ↦ u 0) (Finset.mem_antidiagonal.mp hp)
  simp only [Finsupp.add_apply] at hsum
  rw [coeff_yOp, coeff_yOp, ← hsum, Nat.cast_add, mul_add, zpow_add, Units.val_mul]
  ring

/-- Toric brane partition function `Z(x; Q, q) = (x; q^2)_∞⁻¹ (Q x; q^2)_∞⁻¹` of
`O(0) ⊕ O(-2) → ℂℙ¹`. -/
noncomputable def resolvedOrbifoldSeries (Q : K) (q : Kˣ) : PS1 :=
  orbifoldDiskSeries q 1 * scaledDiskSeries Q q

lemma resolvedOrbifoldSeries_def (Q : K) (q : Kˣ) :
    resolvedOrbifoldSeries Q q = orbifoldDiskSeries q 1 * scaledDiskSeries Q q := by rfl

/-- Quantum mirror curve annihilation `ŷ Z = (1 - x̂)(1 - Q x̂) Z` for `O(0) ⊕ O(-2) → ℂℙ¹`. -/
theorem yOp_resolvedOrbifoldSeries (Q : K) {q : Kˣ} (hq : IsQGeneric q) :
    yOp q 0 (resolvedOrbifoldSeries Q q) =
      (((1 - xOp 0) * (1 - Q • xOp 0) : PS1End)) (resolvedOrbifoldSeries Q q) := by
  rw [resolvedOrbifoldSeries_def, yOp_mul_ps1, ← scaledDiskSeries_one,
    yOp_scaledDiskSeries 1 hq, yOp_scaledDiskSeries Q hq, one_smul]
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    xOp_apply]
  simp only [Algebra.smul_def]
  ring

/-- Orbifold limit `Q = -1` of `resolvedOrbifoldSeries`:
`(x; q^2)_∞⁻¹ (-x; q^2)_∞⁻¹ = (x^2; q^4)_∞⁻¹` as formal power series. -/
theorem resolvedOrbifoldSeries_neg_one {q : Kˣ} (hq : IsQGeneric q) :
    resolvedOrbifoldSeries (-1) q = orbifoldDiskSeries q 2 := by
  let diff : PS1 := resolvedOrbifoldSeries (-1) q - orbifoldDiskSeries q 2
  have hy1 : yOp q 0 (resolvedOrbifoldSeries (-1) q) =
      ((1 - xOp 0 ^ 2 : PS1End)) (resolvedOrbifoldSeries (-1) q) := by
    rw [yOp_resolvedOrbifoldSeries (-1) hq, neg_one_smul, sub_neg_eq_add,
      orbifold_mirror_curve_two_op]
  have hy2 : yOp q 0 (orbifoldDiskSeries q 2) =
      ((1 - xOp 0 ^ 2 : PS1End)) (orbifoldDiskSeries q 2) := yOp_orbifoldDiskSeries hq 2
  have hc0 : coeff 0 diff = 0 := by
    have hanti : Finset.antidiagonal (0 : Fin 1 →₀ ℕ) = {(0, 0)} := by
      ext p; simp [Prod.ext_iff]
    dsimp only [diff]
    rw [map_sub, resolvedOrbifoldSeries_def, MvPowerSeries.coeff_mul, hanti, Finset.sum_singleton]
    simp
  suffices h : ∀ n : ℕ, ∀ e : Fin 1 →₀ ℕ, e 0 = n → coeff e diff = 0 by
    ext e; exact sub_eq_zero.mp (h (e 0) e rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e hn
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [fin1_eq_single e, hn, Finsupp.single_zero]; exact hc0
    · have hdiff : yOp q 0 diff = ((1 - xOp 0 ^ 2 : PS1End)) diff := by
        dsimp only [diff]; rw [map_sub, map_sub, hy1, hy2]
      have hev := congrArg (coeff e) hdiff
      rw [coeff_yOp, LinearMap.sub_apply, one_apply_eq_self, xOp_pow_apply,
        (coeff e).map_sub diff, X_pow_eq, coeff_monomial_mul, one_mul] at hev
      have hrhs : (if Finsupp.single 0 2 ≤ e then
          coeff (e - Finsupp.single 0 2) diff else 0) = 0 := by
        split_ifs with hle
        · refine ih (n - 2) (by omega) _ ?_
          simp [hn]
        · rfl
      rw [hrhs, sub_zero] at hev
      have hne : ((q ^ (2 * (e 0 : ℤ)) : Kˣ) : K) - 1 ≠ 0 := by
        rw [Units.val_zpow_eq_zpow_val, hn,
          show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
        exact sub_ne_zero.mpr (hq.pow_two_mul_ne_one (Nat.pos_of_ne_zero hn0))
      exact (mul_eq_zero.mp (show (((q ^ (2 * (e 0 : ℤ)) : Kˣ) : K) - 1) * coeff e diff = 0 by
          linear_combination hev)).resolve_left hne

/-- Comparison disk series `P̃ = ∑_{d ≥ 0} x^(μ d) / (q^2; q^2)_d` with standard denominator. -/
noncomputable def standardDenomDiskSeries (q : Kˣ) (μ : ℕ+) : PS1 :=
  multSeries μ fun d ↦ (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) d)⁻¹

lemma standardDenomDiskSeries_def (q : Kˣ) (μ : ℕ+) :
    standardDenomDiskSeries q μ = fun e ↦ if (μ : ℕ) ∣ e 0 then
      (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (e 0 / (μ : ℕ)))⁻¹
    else 0 := by rfl

@[simp] lemma coeff_standardDenomDiskSeries (q : Kˣ) (μ : ℕ+) (e : Fin 1 →₀ ℕ) :
    coeff e (standardDenomDiskSeries q μ) = if (μ : ℕ) ∣ e 0 then
      (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (e 0 / (μ : ℕ)))⁻¹
    else 0 := by rfl

/-- Exact shift recurrence `ŷ P̃ = (∏_{k < μ} (1 - q^(2k) x^μ)) P̃`. -/
theorem standardDenomDiskSeries_recurrence {q : Kˣ} (hq : IsQGeneric q) (μ : ℕ+) :
    yOp q 0 (standardDenomDiskSeries q μ) =
      (∏ k ∈ Finset.range (μ : ℕ),
        ((1 : PS1) - ((q : K) ^ (2 * k)) • MvPowerSeries.X 0 ^ (μ : ℕ))) *
        standardDenomDiskSeries q μ := by
  let S : K → PS1 := fun a ↦
    multSeries μ fun d ↦ a ^ d / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) d
  have h1step : ∀ a : K, ((1 : PS1) - a • MvPowerSeries.X 0 ^ (μ : ℕ)) * S a =
      S ((q : K) ^ 2 * a) := fun a ↦ by
    ext e
    rw [sub_mul, one_mul, map_sub, smul_mul_assoc, coeff_smul, coeff_X_pow_mul_multSeries,
      coeff_multSeries, coeff_multSeries]
    by_cases hdvd : (μ : ℕ) ∣ e 0
    · obtain ⟨d, hd⟩ := hdvd
      cases d with
      | zero =>
        have he0 : e 0 = 0 := by simpa using hd
        simp [he0, show ¬ (μ : ℕ) ≤ 0 by have := μ.pos; omega]
      | succ k =>
        have hle : (μ : ℕ) ≤ e 0 := by rw [hd]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        have hdvd' : (μ : ℕ) ∣ e 0 := ⟨k + 1, hd⟩
        have hne := qPochhammer_sq_ne_zero_of_isQGeneric hq (k + 1)
        have hne_k := qPochhammer_sq_ne_zero_of_isQGeneric hq k
        simp only [hdvd', hle, and_self, ↓reduceIte]
        rw [hd, Nat.mul_div_right (k + 1) μ.pos, Nat.add_sub_cancel]
        rw [qPochhammer_succ_right] at hne ⊢
        have hfac := right_ne_zero_of_mul hne
        rw [mul_pow, pow_succ a k, pow_succ ((q : K) ^ 2) k]
        field_simp [hne_k, hfac]; ring
    · simp [hdvd]
  have hstep : ∀ m : ℕ, (∏ k ∈ Finset.range m,
        ((1 : PS1) - ((q : K) ^ (2 * k)) • MvPowerSeries.X 0 ^ (μ : ℕ))) * S 1 =
      S ((q : K) ^ (2 * m)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, mul_comm (Finset.prod _ _), mul_assoc, ih, h1step,
        show (q : K) ^ 2 * (q : K) ^ (2 * m) = (q : K) ^ (2 * (m + 1)) by
          rw [← pow_add]; congr 1; ring]
  have hS1 : S 1 = standardDenomDiskSeries q μ := by
    ext e; simp [S, coeff_multSeries, div_eq_mul_inv]
  have hy : yOp q 0 (standardDenomDiskSeries q μ) = S ((q : K) ^ (2 * (μ : ℕ))) := by
    ext e; rw [coeff_yOp, coeff_standardDenomDiskSeries, coeff_multSeries]
    by_cases hdvd : (μ : ℕ) ∣ e 0
    · obtain ⟨d, hd⟩ := hdvd
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨d, hd⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨d, hd⟩ h), hd, Nat.mul_div_right d μ.pos,
        div_eq_mul_inv, Units.val_zpow_eq_zpow_val, ← pow_mul,
        show (2 : ℤ) * (((μ : ℕ) * d : ℕ) : ℤ) = ((2 * (μ : ℕ) * d : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
    · simp [hdvd]
  rw [hy, ← hS1, hstep (μ : ℕ)]

/-- Operator annihilation form of `standardDenomDiskSeries_recurrence`. -/
theorem standardDenomDiskSeries_annihilator {q : Kˣ} (hq : IsQGeneric q) (μ : ℕ+) :
    ((((List.range (μ : ℕ)).map fun k ↦
        (1 - ((q : K) ^ (2 * k)) • (xOp 0 ^ (μ : ℕ)) : PS1End)).prod - yOp q 0 : PS1End))
      (standardDenomDiskSeries q μ) = 0 := by
  have hmul : ∀ (l : List ℕ) (f : PS1),
      ((l.map fun k ↦ (1 - ((q : K) ^ (2 * k)) • (xOp 0 ^ (μ : ℕ)) : PS1End)).prod : PS1End) f =
        (l.map fun k ↦ (1 : PS1) - ((q : K) ^ (2 * k)) • MvPowerSeries.X 0 ^ (μ : ℕ)).prod * f := by
    intro l f; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, LinearMap.sub_apply,
        one_apply_eq_self, LinearMap.smul_apply, xOp_pow_apply, List.map_cons, List.prod_cons]
      simp only [sub_mul, one_mul, smul_mul_assoc, mul_assoc]
  rw [LinearMap.sub_apply, sub_eq_zero, hmul, ← List.prod_toFinset _ List.nodup_range,
    show (List.range (μ : ℕ)).toFinset = Finset.range (μ : ℕ) by ext k; simp,
    standardDenomDiskSeries_recurrence hq μ]

/-- Classical limit (`q = 1`) of the standard-denominator factor gives `(1 - x^μ)^μ`. -/
theorem standardDenomDiskSeries_classical_limit {R : Type*} [CommRing R] (x : R) (μ : ℕ+) :
    ∏ k ∈ Finset.range (μ : ℕ), (1 - (1 : R) ^ (2 * k) * x ^ (μ : ℕ)) =
      (1 - x ^ (μ : ℕ)) ^ (μ : ℕ) := by
  simp [Finset.prod_const]

end DiskDenominators

/-! ### Section 3: Linked holomorphic annuli and Bott-vortex refinement -/

section LinkedAnnuliAndBottVortices

variable {K : Type*} [Field K]

local notation "PS1" => MvPowerSeries (Fin 1) K
local notation "PS1End" => Module.End K (MvPowerSeries (Fin 1) K)

private noncomputable def diagOp (w : ℕ → K) : PS1End where
  toFun f := fun e ↦ w (e 0) * coeff e f
  map_add' _ _ := by ext e; exact mul_add _ _ _
  map_smul' _ _ := by ext e; exact mul_left_comm _ _ _

/-- Projection onto positive-degree power series (zeroing the constant term). -/
noncomputable def projPosOp : PS1End := diagOp fun n ↦ if n = 0 then 0 else 1

lemma projPosOp_def (f : PS1) :
    projPosOp f = fun e ↦ (if e 0 = 0 then 0 else 1) * coeff e f := by rfl

@[simp] lemma coeff_projPosOp (f : PS1) (e : Fin 1 →₀ ℕ) :
    coeff e (projPosOp f) = if e 0 = 0 then 0 else coeff e f := by
  change (if e 0 = 0 then 0 else 1) * coeff e f = _; split_ifs <;> simp

/-- Formal inverse `(1 - ŷ)⁻¹` on positive-degree monomials (zero on degree `0`). -/
noncomputable def invOneSubYOp (q : Kˣ) : PS1End :=
  diagOp fun n ↦ if n = 0 then 0 else (1 - (q : K) ^ (2 * n))⁻¹

lemma invOneSubYOp_def (q : Kˣ) (f : PS1) :
    invOneSubYOp q f = fun e ↦ (if e 0 = 0 then 0 else (1 - (q : K) ^ (2 * e 0))⁻¹) * coeff e f :=
  by rfl

@[simp] lemma coeff_invOneSubYOp (q : Kˣ) (f : PS1) (e : Fin 1 →₀ ℕ) :
    coeff e (invOneSubYOp q f) =
      if e 0 = 0 then 0 else (1 - (q : K) ^ (2 * e 0))⁻¹ * coeff e f := by
  change (if e 0 = 0 then 0 else (1 - (q : K) ^ (2 * e 0))⁻¹) * coeff e f = _
  split_ifs <;> simp

/-- Under `IsQGeneric q`, `(1 - ŷ) * (1 - ŷ)⁻¹ = projPosOp`. -/
theorem one_sub_yOp_mul_invOneSubYOp {q : Kˣ} (hq : IsQGeneric q) :
    ((1 - yOp q 0) * invOneSubYOp q : PS1End) = projPosOp := by
  ext f e
  rw [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, map_sub, coeff_yOp,
    coeff_invOneSubYOp, coeff_projPosOp]
  split_ifs with h0
  · simp
  · have hne : 1 - (q : K) ^ (2 * e 0) ≠ 0 :=
      sub_ne_zero.mpr (hq.pow_two_mul_ne_one (Nat.pos_of_ne_zero h0)).symm
    rw [show ((q ^ (2 * (e 0 : ℤ)) : Kˣ) : K) = (q : K) ^ (2 * e 0) by
      rw [Units.val_zpow_eq_zpow_val, show 2 * (e 0 : ℤ) = ((2 * e 0 : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast]]
    field_simp [hne]

/-- Unrefined nested linked annuli identity `((1 - ŷ)⁻¹ x̂)^r 1 = (q^2; q^2)_r⁻¹ x^r`
for generic `q`. -/
theorem unrefined_linked_annuli_pow {q : Kˣ} (hq : IsQGeneric q) (r : ℕ) :
    (((invOneSubYOp q * xOp 0) ^ r : PS1End)) 1 =
      (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r)⁻¹ • MvPowerSeries.X 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hfac : (1 - (q : K) ^ 2 * ((q : K) ^ 2) ^ r) ≠ 0 := by
      have hsr := qPochhammer_sq_ne_zero_of_isQGeneric hq (r + 1)
      rw [qPochhammer_succ_right] at hsr
      exact right_ne_zero_of_mul hsr
    have hrne : qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r ≠ 0 :=
      qPochhammer_sq_ne_zero_of_isQGeneric hq r
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, mul_apply_eq_comp, xOp_apply, ← pow_succ']
    refine MvPowerSeries.ext fun e ↦ ?_
    rw [coeff_smul, coeff_invOneSubYOp, coeff_smul, X_pow_eq, coeff_monomial]
    by_cases h1 : e = Finsupp.single 0 (r + 1)
    · subst h1
      simp only [Finsupp.single_eq_same, Nat.succ_ne_zero, ↓reduceIte, mul_one,
        qPochhammer_succ_right]
      have hfac' : 1 - (q : K) ^ (2 * (r + 1)) ≠ 0 := by
        simpa [← pow_mul, ← pow_add, show 2 * (r + 1) = 2 + 2 * r by ring] using hfac
      field_simp [hrne, hfac, hfac']
      rw [← pow_mul, ← pow_add, show 2 * (r + 1) = 2 + 2 * r by ring]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
      simp only [mul_zero, ite_self]

/-- Unrefined recursion `(1 - (1 - ŷ)⁻¹ x̂) ψ = 1` for the unknot disk series `ψ`. -/
theorem unrefined_linked_annuli_recursion {q : Kˣ} (hq : IsQGeneric q) :
    ((1 - invOneSubYOp q * xOp 0 : PS1End)) (orbifoldDiskSeries q 1) = 1 := by
  ext e
  rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, mul_apply_eq_comp, coeff_invOneSubYOp,
    coeff_xOp, coeff_orbifoldDiskSeries, coeff_one]
  by_cases h0 : e 0 = 0
  · have he : e = 0 := by rw [fin1_eq_single e, h0]; simp
    simp [he]
  · have he : e ≠ 0 := fun h ↦ h0 (by simp [h])
    have hle : Finsupp.single (0 : Fin 1) 1 ≤ e :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h0)
    obtain ⟨k, hk⟩ : ∃ k, e 0 = k + 1 := Nat.exists_eq_succ_of_ne_zero h0
    simp only [PNat.val_ofNat, one_dvd, ↓reduceIte, mul_one, Nat.div_one, hle,
      coeff_orbifoldDiskSeries, he, Finsupp.tsub_apply, Finsupp.single_eq_same, hk,
      Nat.succ_ne_zero, Nat.add_sub_cancel, qPochhammer_succ_right, mul_inv, ← pow_mul, ← pow_add]
    have hne : 1 - (q : K) ^ (2 * (k + 1)) ≠ 0 :=
      sub_ne_zero.mpr (hq.pow_two_mul_ne_one (Nat.succ_pos k)).symm
    rw [show 2 + 2 * k = 2 * (k + 1) by ring]; field_simp [hne]; ring

/-- The Bott-vortex numerator operator `1 + t^σ ŷ`. -/
noncomputable def oneAddTYOp (σ : ℤˣ) (q t : Kˣ) : PS1End :=
  (1 : PS1End) + ((t : K) ^ (σ : ℤ)) • yOp q 0

lemma oneAddTYOp_def (σ : ℤˣ) (q t : Kˣ) :
    oneAddTYOp σ q t = (1 : PS1End) + ((t : K) ^ (σ : ℤ)) • yOp q 0 := by rfl

@[simp] lemma coeff_oneAddTYOp (σ : ℤˣ) (q t : Kˣ) (f : PS1) (e : Fin 1 →₀ ℕ) :
    coeff e (oneAddTYOp σ q t f) =
      (1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * e 0)) * coeff e f := by
  rw [oneAddTYOp_def, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, map_add,
    coeff_smul, coeff_yOp, Units.val_zpow_eq_zpow_val,
    show 2 * (e 0 : ℤ) = ((2 * e 0 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  ring

/-- Formal inverse `(1 + t^σ ŷ)⁻¹` on positive-degree monomials (zero on degree `0`). -/
noncomputable def invOneAddTYOp (σ : ℤˣ) (q t : Kˣ) : PS1End :=
  diagOp fun n ↦ if n = 0 then 0 else (1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * n))⁻¹

lemma invOneAddTYOp_def (σ : ℤˣ) (q t : Kˣ) (f : PS1) :
    invOneAddTYOp σ q t f = fun e ↦
      (if e 0 = 0 then 0 else (1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * e 0))⁻¹) * coeff e f :=
  by rfl

@[simp] lemma coeff_invOneAddTYOp (σ : ℤˣ) (q t : Kˣ) (f : PS1) (e : Fin 1 →₀ ℕ) :
    coeff e (invOneAddTYOp σ q t f) = if e 0 = 0 then 0 else
      (1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * e 0))⁻¹ * coeff e f := by
  change (if e 0 = 0 then 0 else (1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * e 0))⁻¹) * coeff e f = _
  split_ifs <;> simp

private lemma one_add_t_q_ne_zero {q t : Kˣ} (hqt : IsQTGeneric q t) (σ : ℤˣ) {n : ℕ}
    (hn : 1 ≤ n) : 1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * n) ≠ 0 := fun hz ↦
  ((isQTGeneric_iff q t).mp hqt).2 n σ hn (by linear_combination -hz)

/-- Under `IsQTGeneric q t`, `(1 + t^σ ŷ) * (1 + t^σ ŷ)⁻¹ = projPosOp`. -/
theorem oneAddTYOp_mul_invOneAddTYOp (σ : ℤˣ) {q t : Kˣ} (hqt : IsQTGeneric q t) :
    oneAddTYOp σ q t * invOneAddTYOp σ q t = projPosOp := by
  ext f e
  rw [mul_apply_eq_comp, coeff_oneAddTYOp, coeff_invOneAddTYOp, coeff_projPosOp]
  split_ifs with h0
  · simp
  · field_simp [one_add_t_q_ne_zero hqt σ (Nat.pos_of_ne_zero h0)]

/-- Refined Bott-vortex shift block `(1 + t^σ ŷ)⁻¹ ((1 + t^σ ŷ) (1 - ŷ)⁻¹ x̂)^μ`. -/
noncomputable def vortexShiftBlockOp (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) : PS1End :=
  invOneAddTYOp σ q t * (oneAddTYOp σ q t * invOneSubYOp q * xOp 0) ^ (μ : ℕ)

lemma vortexShiftBlockOp_def (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) :
    vortexShiftBlockOp μ σ q t =
      invOneAddTYOp σ q t * (oneAddTYOp σ q t * invOneSubYOp q * xOp 0) ^ (μ : ℕ) := by rfl

/-- For `μ = 1` and generic `(q, t)`, `vortexShiftBlockOp` reduces to `(1 - ŷ)⁻¹ x̂`. -/
theorem vortexShiftBlockOp_one (σ : ℤˣ) {q t : Kˣ} (hqt : IsQTGeneric q t) :
    vortexShiftBlockOp 1 σ q t = invOneSubYOp q * xOp 0 := by
  ext f e
  rw [vortexShiftBlockOp_def, PNat.val_ofNat, pow_one, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, coeff_invOneAddTYOp, coeff_oneAddTYOp, coeff_invOneSubYOp,
    mul_apply_eq_comp, coeff_invOneSubYOp]
  split_ifs with h0
  · rfl
  · field_simp [one_add_t_q_ne_zero hqt σ (Nat.pos_of_ne_zero h0)]

private lemma coeff_vortexStep_pow (σ : ℤˣ) (q t : Kˣ) (k : ℕ) (f : PS1) (e : Fin 1 →₀ ℕ) :
    coeff e ((((oneAddTYOp σ q t * invOneSubYOp q * xOp 0) ^ k : PS1End)) f) =
      if k ≤ e 0 then
        (∏ j ∈ Finset.range k,
          (1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * (e 0 - k + j + 1))) /
            (1 - (q : K) ^ (2 * (e 0 - k + j + 1)))) *
          coeff (Finsupp.single 0 (e 0 - k)) f
      else 0 := by
  induction k generalizing e with
  | zero => rw [pow_zero, one_apply_eq_self]; simp [← fin1_eq_single e]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, coeff_oneAddTYOp,
      coeff_invOneSubYOp, coeff_xOp]
    have hsub0 : (e - Finsupp.single (0 : Fin 1) 1 : Fin 1 →₀ ℕ) 0 = e 0 - 1 := by simp
    by_cases hle : k + 1 ≤ e 0
    · have hle1 : Finsupp.single (0 : Fin 1) 1 ≤ e := Finsupp.single_le_iff.mpr (by omega)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd hle1 h), ih, hsub0,
        ite_eq_left_iff.mpr (fun h ↦ by omega), Finset.prod_range_succ,
        show e 0 - 1 - k = e 0 - (k + 1) by omega,
        show e 0 - (k + 1) + k + 1 = e 0 by omega, div_eq_mul_inv]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
      split_ifs with h0 hle1
      · simp
      · rw [ih, hsub0, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero, mul_zero]
      · simp

private lemma refinedFactor_succ_eq_step (μ : ℕ+) (σ : ℤˣ) {q t : Kˣ} (hqt : IsQTGeneric q t)
    (d : ℕ) :
    refinedFactor μ σ q t (d + 1) =
      (1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * ((μ : ℕ) * (d + 1))))⁻¹ *
        (∏ j ∈ Finset.range (μ : ℕ),
          (1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * ((μ : ℕ) * d + j + 1))) /
            (1 - (q : K) ^ (2 * ((μ : ℕ) * d + j + 1)))) *
        refinedFactor μ σ q t d := by
  have hexp : ∀ j : ℕ, (q : K) ^ (2 * ((μ : ℕ) * d + j + 1)) =
      (q : K) ^ 2 * ((q : K) ^ 2) ^ ((μ : ℕ) * d) * ((q : K) ^ 2) ^ j := fun j ↦ by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have h1 : qPochhammer (-((q : K) ^ 2) * (t : K) ^ (σ : ℤ) * ((q : K) ^ 2) ^ ((μ : ℕ) * d))
      ((q : K) ^ 2) (μ : ℕ) =
      ∏ j ∈ Finset.range (μ : ℕ),
        (1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * ((μ : ℕ) * d + j + 1))) := by
    rw [qPochhammer_def]; exact Finset.prod_congr rfl fun j _ ↦ by rw [hexp j]; ring
  have h2 : qPochhammer ((q : K) ^ 2 * ((q : K) ^ 2) ^ ((μ : ℕ) * d)) ((q : K) ^ 2) (μ : ℕ) =
      ∏ j ∈ Finset.range (μ : ℕ), (1 - (q : K) ^ (2 * ((μ : ℕ) * d + j + 1))) := by
    rw [qPochhammer_def]; exact Finset.prod_congr rfl fun j _ ↦ by rw [hexp j]
  have h3 : 1 - -((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ) *
      ((q : K) ^ (2 * (μ : ℕ))) ^ d =
      1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * ((μ : ℕ) * (d + 1))) := by
    rw [show (q : K) ^ (2 * ((μ : ℕ) * (d + 1))) =
      (q : K) ^ (2 * (μ : ℕ)) * ((q : K) ^ (2 * (μ : ℕ))) ^ d by
        rw [← pow_mul, ← pow_add]; congr 1; ring]; ring
  have hqden : qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) ((μ : ℕ) * (d + 1)) ≠ 0 :=
    qPochhammer_sq_ne_zero_of_isQGeneric hqt.isQGeneric _
  have hqden_mul := hqden
  rw [Nat.mul_succ, qPochhammer_add, h2] at hqden_mul
  have hprod_ne : (∏ j ∈ Finset.range (μ : ℕ),
      (1 - (q : K) ^ (2 * ((μ : ℕ) * d + j + 1)))) ≠ 0 := right_ne_zero_of_mul hqden_mul
  have hqden_d : qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) ((μ : ℕ) * d) ≠ 0 :=
    left_ne_zero_of_mul hqden_mul
  have ht_d1 : qPochhammer (-((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ))
      ((q : K) ^ (2 * (μ : ℕ))) (d + 1) ≠ 0 :=
    qPochhammer_refined_ne_zero_of_isQTGeneric hqt μ σ (d + 1)
  have ht_d1_mul := ht_d1
  rw [qPochhammer_succ_right, h3] at ht_d1_mul
  have ht_d : qPochhammer (-((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ))
      ((q : K) ^ (2 * (μ : ℕ))) d ≠ 0 := left_ne_zero_of_mul ht_d1_mul
  have ht_step : 1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * ((μ : ℕ) * (d + 1))) ≠ 0 :=
    right_ne_zero_of_mul ht_d1_mul
  have hqsplit : qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) ((μ : ℕ) * (d + 1)) =
      qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) ((μ : ℕ) * d) *
        ∏ j ∈ Finset.range (μ : ℕ), (1 - (q : K) ^ (2 * ((μ : ℕ) * d + j + 1))) := by
    rw [Nat.mul_succ, qPochhammer_add, h2]
  have htsplit :
      qPochhammer (-((q : K) ^ 2) * (t : K) ^ (σ : ℤ)) ((q : K) ^ 2) ((μ : ℕ) * (d + 1)) =
      qPochhammer (-((q : K) ^ 2) * (t : K) ^ (σ : ℤ)) ((q : K) ^ 2) ((μ : ℕ) * d) *
        ∏ j ∈ Finset.range (μ : ℕ),
          (1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * ((μ : ℕ) * d + j + 1))) := by
    rw [Nat.mul_succ, qPochhammer_add, h1]
  have htsplit2 : qPochhammer (-((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ))
      ((q : K) ^ (2 * (μ : ℕ))) (d + 1) =
      qPochhammer (-((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ))
        ((q : K) ^ (2 * (μ : ℕ))) d *
        (1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * ((μ : ℕ) * (d + 1)))) := by
    rw [qPochhammer_succ_right, h3]
  rw [refinedFactor_def, refinedFactor_def, hqsplit, htsplit, htsplit2, Finset.prod_div_distrib]
  field_simp [hqden_d, hprod_ne, ht_d, ht_step]

/-- Refined Bott-vortex power formula for generic `(q, t)`:
`((1 + t^σ ŷ)⁻¹ ((1 + t^σ ŷ) (1 - ŷ)⁻¹ x̂)^μ)^d 1 = refinedFactor μ σ q t d • x^(μ d)`. -/
theorem vortexShiftBlockOp_pow_one (μ : ℕ+) (σ : ℤˣ) {q t : Kˣ} (hqt : IsQTGeneric q t) (d : ℕ) :
    ((vortexShiftBlockOp μ σ q t) ^ d) 1 =
      refinedFactor μ σ q t d • MvPowerSeries.X 0 ^ ((μ : ℕ) * d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, vortexShiftBlockOp_def,
      refinedFactor_succ_eq_step μ σ hqt d]
    ext e
    rw [coeff_smul, mul_apply_eq_comp, coeff_invOneAddTYOp, coeff_vortexStep_pow, coeff_smul,
      X_pow_eq, coeff_monomial, X_pow_eq, coeff_monomial]
    by_cases he : e = Finsupp.single 0 ((μ : ℕ) * (d + 1))
    · subst he
      have h0 : (Finsupp.single (0 : Fin 1) ((μ : ℕ) * (d + 1))) 0 ≠ 0 := by
        simp [Nat.mul_ne_zero μ.ne_zero (Nat.succ_ne_zero d)]
      have hle_pos : (μ : ℕ) ≤ (Finsupp.single (0 : Fin 1) ((μ : ℕ) * (d + 1))) 0 := by
        simp [Nat.le_mul_of_pos_right _ (Nat.succ_pos d)]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_left_iff.mpr (fun h ↦ absurd hle_pos h)]
      simp only [Finsupp.single_eq_same,
        show (μ : ℕ) * (d + 1) - (μ : ℕ) = (μ : ℕ) * d by rw [Nat.mul_succ, Nat.add_sub_cancel],
        ↓reduceIte, mul_one]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (he h)), mul_zero]
      by_cases hsub : e 0 - (μ : ℕ) = (μ : ℕ) * d
      · by_cases hle : (μ : ℕ) ≤ e 0
        · exfalso; apply he
          rw [fin1_eq_single e, show e 0 = (μ : ℕ) * (d + 1) by rw [Nat.mul_succ]; omega]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
          split_ifs <;> simp
      · have hne_s : Finsupp.single (0 : Fin 1) (e 0 - (μ : ℕ)) ≠ Finsupp.single 0 ((μ : ℕ) * d) :=
          fun h ↦ hsub (by simpa using congrArg (fun u : Fin 1 →₀ ℕ ↦ u 0) h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_s), mul_zero]
        split_ifs <;> simp

/-- Refined single `μ`-times wrapped disk series
`ψ_{μ,σ}(x; q, t) = ∑_{d ≥ 0} refinedFactor μ σ q t d * x^(μ d)`. -/
noncomputable def refinedDiskSeries (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) : PS1 :=
  multSeries μ (refinedFactor μ σ q t)

lemma refinedDiskSeries_def (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) :
    refinedDiskSeries μ σ q t =
      fun e ↦ if (μ : ℕ) ∣ e 0 then refinedFactor μ σ q t (e 0 / (μ : ℕ)) else 0 := by rfl

@[simp] lemma coeff_refinedDiskSeries (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) (e : Fin 1 →₀ ℕ) :
    coeff e (refinedDiskSeries μ σ q t) =
      if (μ : ℕ) ∣ e 0 then refinedFactor μ σ q t (e 0 / (μ : ℕ)) else 0 := by rfl

/-- Bott-vortex recursion `(1 - vortexShiftBlockOp μ σ q t) (refinedDiskSeries μ σ q t) = 1`
for generic `(q, t)`. -/
theorem refinedDiskSeries_vortex_recursion (μ : ℕ+) (σ : ℤˣ) {q t : Kˣ} (hqt : IsQTGeneric q t) :
    ((1 - vortexShiftBlockOp μ σ q t : PS1End)) (refinedDiskSeries μ σ q t) = 1 := by
  ext e
  rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, vortexShiftBlockOp_def, mul_apply_eq_comp,
    coeff_invOneAddTYOp, coeff_vortexStep_pow, coeff_refinedDiskSeries, coeff_one]
  by_cases hdvd : (μ : ℕ) ∣ e 0
  · obtain ⟨d, hd⟩ := hdvd
    cases d with
    | zero =>
      have he : e = 0 := by rw [fin1_eq_single e, show e 0 = 0 by simpa using hd]; simp
      simp [he]
    | succ k =>
      have h0 : e 0 ≠ 0 := by rw [hd]; exact Nat.mul_ne_zero μ.ne_zero (Nat.succ_ne_zero k)
      have he : e ≠ 0 := fun h ↦ h0 (by simp [h])
      have hle : (μ : ℕ) ≤ e 0 := by rw [hd]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k + 1, hd⟩ h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
        coeff_refinedDiskSeries, Finsupp.single_eq_same, hd,
        show (μ : ℕ) * (k + 1) - (μ : ℕ) = (μ : ℕ) * k by rw [Nat.mul_succ, Nat.add_sub_cancel],
        ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right _ _) h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h he),
        Nat.mul_div_right (k + 1) μ.pos, Nat.mul_div_right k μ.pos,
        refinedFactor_succ_eq_step μ σ hqt k]
      ring
  · have h0 : e 0 ≠ 0 := fun h ↦ hdvd (by simp [h])
    have he : e ≠ 0 := fun h ↦ h0 (by simp [h])
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_right_iff.mpr (fun h ↦ absurd h he),
      zero_sub, neg_eq_zero]
    split_ifs with hle
    · rw [coeff_refinedDiskSeries, Finsupp.single_eq_same,
        ite_eq_right_iff.mpr fun hsub ↦ absurd hsub fun ⟨k, hk⟩ ↦
          hdvd ⟨k + 1, by rw [Nat.mul_succ]; omega⟩, mul_zero, mul_zero]
    · simp

/-- Bott-to-Morse formula for a single `μ`-times wrapped disk (`d = 1`):
`refinedFactor μ σ q t 1 = (1 - q^(2μ))⁻¹ * ∏_{1 ≤ k < μ} (1 + t^σ q^(2k)) / (1 - q^(2k))`. -/
theorem bott_morse_single_disk (μ : ℕ+) (σ : ℤˣ) {q t : Kˣ} (hqt : IsQTGeneric q t) :
    refinedFactor μ σ q t 1 =
      (1 - (q : K) ^ (2 * (μ : ℕ)))⁻¹ *
        ∏ k ∈ Finset.Ico 1 (μ : ℕ),
          (1 + (t : K) ^ (σ : ℤ) * (q : K) ^ (2 * k)) / (1 - (q : K) ^ (2 * k)) := by
  rw [refinedFactor_eq_unrefined_mul_ratio μ σ q t 1
    (qPochhammer_refined_ne_zero_of_isQTGeneric hqt μ σ 1), qPochhammer_one]
  refine congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
  rw [qPochhammer_one, qPochhammer_one]; congr 1; ring

/-- Level-2 vortex simplex slice `{(a, b) ∈ ℕ × ℕ | b ≤ a ∧ a + b = k}`. -/
def level2SimplexSlice (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun p ↦ p.2 ≤ p.1 ∧ p.1 + p.2 = k

/-- Level-2 mixed-vortex quadrant slice `{(a, b) ∈ ℕ × ℕ | a + b = k}`. -/
def level2QuadrantSlice (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun p ↦ p.1 + p.2 = k

/-- Decomposition of the level-2 first-quadrant vortex Hilbert space into two copies of the
simplex, one shifted by `q^2` (`k - 1`). -/
theorem card_level2QuadrantSlice_eq_add_shifted (k : ℕ) :
    (level2QuadrantSlice k).card =
      (level2SimplexSlice k).card + (if 1 ≤ k then (level2SimplexSlice (k - 1)).card else 0) := by
  rw [level2QuadrantSlice,
    ← Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ ↦ p.2 ≤ p.1)]
  have h1 : (Finset.filter (fun p : ℕ × ℕ ↦ p.2 ≤ p.1)
      (Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = k)
        (Finset.range (k + 1) ×ˢ Finset.range (k + 1)))) = level2SimplexSlice k := by
    ext p
    simp only [level2SimplexSlice, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  rw [h1]
  refine congrArg (_ + ·) ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [ite_eq_right_iff.mpr (by omega), Finset.card_eq_zero]
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.notMem_empty,
      iff_false]
    omega
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h)]
    refine Finset.card_nbij' (fun p ↦ (p.2 - 1, p.1)) (fun q ↦ (q.2, q.1 + 1))
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        level2SimplexSlice] at hp ⊢
      omega
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        level2SimplexSlice] at hq ⊢
      omega
    · simp only [Finset.mem_coe, Finset.mem_filter] at hp
      exact Prod.ext rfl (by dsimp; omega)
    · exact rfl

/-- Distinguishable vs. indistinguishable level-2 vortex denominator identity
`1 / (1 - Q)^2 = (1 + Q) / ((1 - Q)(1 - Q^2))`. -/
theorem level2_distinguishable_vs_indistinguishable {Q : K}
    (hQ2 : qPochhammer Q Q 2 ≠ 0) :
    1 / (qPochhammer Q Q 1) ^ 2 = (1 + Q) / qPochhammer Q Q 2 := by
  have h2 : qPochhammer Q Q 2 = (1 - Q) * ((1 - Q) * (1 + Q)) := by
    rw [qPochhammer_succ_right, qPochhammer_one]; ring
  rw [h2] at hQ2 ⊢
  have h1 : 1 - Q ≠ 0 := left_ne_zero_of_mul hQ2
  have h1p : 1 + Q ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hQ2)
  rw [qPochhammer_one]
  field_simp [h1, h1p]

/-- Unrefined `d`-times around denominator compensation
`1 / (1 - Q^d) = (Q; Q)_{d - 1} / (Q; Q)_d`. -/
theorem unrefined_mult_denom_compensation {Q : K} {d : ℕ} (hd : 1 ≤ d)
    (hQd : qPochhammer Q Q d ≠ 0) :
    1 / (1 - Q ^ d) = qPochhammer Q Q (d - 1) / qPochhammer Q Q d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  rw [Nat.add_sub_cancel]
  rw [qPochhammer_succ_right, ← pow_succ'] at hQd ⊢
  field_simp [left_ne_zero_of_mul hQd, right_ne_zero_of_mul hQd]

end LinkedAnnuliAndBottVortices

/-! ### Section 4: Unlinking and multiple disks -/

section UnlinkingAndMultipleDisks

variable {K : Type*} [Field K]

/-- Coefficient `q^k / (q^2; q^2)_k` of the quantum dilogarithm `Ψ_q(ξ)`. -/
noncomputable def psiCoeff (q : Kˣ) (k : ℕ) : K :=
  (q : K) ^ k / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) k

lemma psiCoeff_def (q : Kˣ) (k : ℕ) :
    psiCoeff q k = (q : K) ^ k / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) k := by rfl

@[simp] lemma psiCoeff_zero (q : Kˣ) : psiCoeff q 0 = 1 := by simp [psiCoeff_def]

/-- Formal quantum dilogarithm series `Ψ_q(ξ) = ∑_{k ≥ 0} q^k ξ^k / (q^2; q^2)_k`. -/
noncomputable def psiSeries (q : Kˣ) : PowerSeries K := PowerSeries.mk (psiCoeff q)

lemma psiSeries_def (q : Kˣ) : psiSeries q = PowerSeries.mk (psiCoeff q) := by rfl

@[simp] lemma coeff_psiSeries (q : Kˣ) (k : ℕ) :
    PowerSeries.coeff k (psiSeries q) = psiCoeff q k := by simp [psiSeries_def]

/-- Coefficient `(-1)^k q^(k^2) / (q^2; q^2)_k` of `Ψ_q⁻¹(ξ)`. -/
noncomputable def psiInvCoeff (q : Kˣ) (k : ℕ) : K :=
  (-1 : K) ^ k * (q : K) ^ (k ^ 2) / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) k

lemma psiInvCoeff_def (q : Kˣ) (k : ℕ) :
    psiInvCoeff q k =
      (-1 : K) ^ k * (q : K) ^ (k ^ 2) / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) k := by rfl

@[simp] lemma psiInvCoeff_zero (q : Kˣ) : psiInvCoeff q 0 = 1 := by simp [psiInvCoeff_def]

/-- Formal inverse quantum dilogarithm
`Ψ_q⁻¹(ξ) = ∑_{k ≥ 0} (-1)^k q^(k^2) ξ^k / (q^2; q^2)_k`. -/
noncomputable def psiInvSeries (q : Kˣ) : PowerSeries K := PowerSeries.mk (psiInvCoeff q)

lemma psiInvSeries_def (q : Kˣ) : psiInvSeries q = PowerSeries.mk (psiInvCoeff q) := by rfl

@[simp] lemma coeff_psiInvSeries (q : Kˣ) (k : ℕ) :
    PowerSeries.coeff k (psiInvSeries q) = psiInvCoeff q k := by simp [psiInvSeries_def]

private lemma psiCoeff_step {q : Kˣ} (hq : IsQGeneric q) (r : ℕ) :
    (1 - (q : K) ^ (2 * (r + 1))) * psiCoeff q (r + 1) = (q : K) * psiCoeff q r := by
  have hne := qPochhammer_sq_ne_zero_of_isQGeneric hq (r + 1)
  have hne_r := qPochhammer_sq_ne_zero_of_isQGeneric hq r
  rw [qPochhammer_succ_right] at hne
  have hfac := right_ne_zero_of_mul hne
  rw [psiCoeff_def, psiCoeff_def, qPochhammer_succ_right, pow_succ (q : K) r,
    show (q : K) ^ (2 * (r + 1)) = (q : K) ^ 2 * ((q : K) ^ 2) ^ r by
      rw [← pow_mul, ← pow_add]; congr 1; ring]
  field_simp [hne_r, hfac]

/-- Multiplicative inverse identity `Ψ_q(ξ) * Ψ_q⁻¹(ξ) = 1` via Cauchy's finite `q`-binomial
theorem. -/
theorem psiSeries_mul_psiInvSeries {q : Kˣ} (hq : IsQGeneric q) :
    psiSeries q * psiInvSeries q = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a (psiSeries q) * PowerSeries.coeff b (psiInvSeries q))]
  have hqn : TauCeti.qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) n ≠ 0 := by
    rw [← qPochhammer_eq_tauCeti]; exact qPochhammer_sq_ne_zero_of_isQGeneric hq n
  have hsum : ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k (psiSeries q) * PowerSeries.coeff (n - k) (psiInvSeries q) =
      (q : K) ^ n * ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * ((q : K) ^ 2) ^ (k.choose 2) * (1 : K) ^ k /
          (TauCeti.qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) k *
            TauCeti.qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (n - k)) := by
    rw [← Finset.sum_range_reflect _ (n + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn, coeff_psiSeries,
      coeff_psiInvSeries, psiCoeff_def, psiInvCoeff_def, qPochhammer_eq_tauCeti,
      qPochhammer_eq_tauCeti, one_pow, mul_one, ← pow_mul]
    have hexp : (q : K) ^ (n - k) * (q : K) ^ (k ^ 2) =
        (q : K) ^ n * (q : K) ^ (2 * k.choose 2) := by
      rw [← pow_add, ← pow_add]; congr 1
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
      cases k with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel]; zify [hkn]; ring
    rw [div_mul_div_comm, mul_comm (TauCeti.qPochhammer _ _ (n - k)), ← mul_div_assoc,
      mul_left_comm ((q : K) ^ (n - k)), hexp]; ring
  rw [hsum, QCalculus.sum_qBinomial_finite (1 : K) hqn]
  cases n with
  | zero => simp
  | succ m => simp [TauCeti.qPochhammer_one_left_succ]

private lemma coeff_subst_smul_X (c : K) (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst (c • (PowerSeries.X : PowerSeries K)) f) =
      c ^ n * PowerSeries.coeff n f := by
  have ha : PowerSeries.HasSubst (c • (PowerSeries.X : PowerSeries K)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.coeff_subst' ha, finsum_eq_single _ n]
  · rw [smul_pow, map_smul, PowerSeries.coeff_X_pow_self, smul_eq_mul, smul_eq_mul, mul_one,
      mul_comm]
  · intro d hd
    rw [smul_pow, map_smul, PowerSeries.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hd), smul_zero, smul_zero]

private lemma psiSeries_qShift_eq {q : Kˣ} (hq : IsQGeneric q) (c : K) :
    PowerSeries.subst (((q : K) ^ 2) • (PowerSeries.X : PowerSeries K))
        (PowerSeries.subst (c • (PowerSeries.X : PowerSeries K)) (psiSeries q)) =
      ((1 : PowerSeries K) - ((q : K) * c) • PowerSeries.X) *
        PowerSeries.subst (c • (PowerSeries.X : PowerSeries K)) (psiSeries q) := by
  ext n
  rw [coeff_subst_smul_X, coeff_subst_smul_X, sub_mul, one_mul, map_sub, smul_mul_assoc,
    map_smul, smul_eq_mul]
  cases n with
  | zero =>
    rw [coeff_subst_smul_X]; simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_subst_smul_X, coeff_subst_smul_X, coeff_psiSeries,
      coeff_psiSeries, pow_succ c k, ← pow_mul]
    have hs := congrArg (c ^ k * c * ·) (psiCoeff_step hq k)
    linear_combination -hs

/-- Root-of-unity factorization `Ψ_{q^μ}(X^μ) = ∏_{k < μ} Ψ_q(ω^k X)`. -/
theorem psiSeries_pow_eq_prod_roots {q : Kˣ} (hq : IsQGeneric q) {ω : K} {μ : ℕ}
    (hμ : 0 < μ) (hω : IsPrimitiveRoot ω μ) :
    PowerSeries.subst ((PowerSeries.X : PowerSeries K) ^ μ) (psiSeries (q ^ μ)) =
      ∏ k ∈ Finset.range μ,
        PowerSeries.subst (ω ^ k • (PowerSeries.X : PowerSeries K)) (psiSeries q) := by
  let scale : PowerSeries K →ₐ[K] PowerSeries K :=
    PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero'
      (by simp : (((q : K) ^ 2) • (PowerSeries.X : PowerSeries K)).constantCoeff = 0))
  set L : PowerSeries K :=
    PowerSeries.subst ((PowerSeries.X : PowerSeries K) ^ μ) (psiSeries (q ^ μ))
  set R : PowerSeries K := ∏ k ∈ Finset.range μ,
    PowerSeries.subst (ω ^ k • (PowerSeries.X : PowerSeries K)) (psiSeries q)
  have hsc : ∀ f, scale f =
      PowerSeries.subst (((q : K) ^ 2) • (PowerSeries.X : PowerSeries K)) f := fun f ↦
    congrFun (PowerSeries.coe_substAlgHom _) f
  have hR : scale R = ((1 : PowerSeries K) - (q : K) ^ μ • PowerSeries.X ^ μ) * R := by
    rw [map_prod, Finset.prod_congr rfl fun k _ ↦ by rw [hsc, psiSeries_qShift_eq hq (ω ^ k)],
      Finset.prod_mul_distrib]
    congr 1
    have hfac := prod_one_sub_root_mul hμ hω ((q : K) • (PowerSeries.X : PowerSeries K))
    rw [smul_pow] at hfac; simpa [smul_smul, mul_comm (q : K)] using hfac
  have hL : scale L = ((1 : PowerSeries K) - (q : K) ^ μ • PowerSeries.X ^ μ) * L := by
    have hqμ : IsQGeneric (q ^ μ) := (isQGeneric_iff _).mpr fun k hk ↦ by
      rw [Units.val_pow_eq_pow_val, ← pow_mul, show μ * (2 * k) = 2 * (μ * k) by ring]
      exact hq.pow_two_mul_ne_one (Nat.mul_pos hμ hk)
    ext n
    rw [hsc, coeff_subst_smul_X, sub_mul, one_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul,
      PowerSeries.coeff_X_pow_mul']
    by_cases hdvd : μ ∣ n
    · obtain ⟨d, rfl⟩ := hdvd
      cases d with
      | zero => simp [L, PowerSeries.coeff_subst_X_pow hμ.ne', show ¬ μ ≤ 0 by omega]
      | succ k =>
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_mul_of_pos_right μ (Nat.succ_pos k)) h),
          show μ * (k + 1) - μ = μ * k by rw [Nat.mul_succ, Nat.add_sub_cancel]]
        simp only [L, PowerSeries.coeff_subst_X_pow hμ.ne', dvd_mul_right, ↓reduceIte,
          Algebra.algebraMap_self, RingHom.id_apply, Nat.mul_div_right _ hμ, coeff_psiSeries]
        have hs := psiCoeff_step hqμ k
        rw [Units.val_pow_eq_pow_val, ← pow_mul] at hs
        rw [← pow_mul, show 2 * (μ * (k + 1)) = μ * (2 * (k + 1)) by ring]
        linear_combination -hs
    · simp only [L, PowerSeries.coeff_subst_X_pow hμ.ne', hdvd, ↓reduceIte, mul_zero, zero_sub]
      split_ifs with hle hsub
      · exfalso; obtain ⟨k, hk⟩ := hsub; exact hdvd ⟨k + 1, by rw [Nat.mul_succ]; omega⟩
      · simp
      · simp
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      have hR0 : PowerSeries.coeff 0 R = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
        exact Finset.prod_eq_one fun k _ ↦ by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_subst_smul_X]; simp
      rw [hR0]; simp [L, PowerSeries.coeff_subst_X_pow hμ.ne']
    | succ m =>
      have hstep : ∀ f : PowerSeries K,
          scale f = ((1 : PowerSeries K) - (q : K) ^ μ • PowerSeries.X ^ μ) * f →
          (1 - (q : K) ^ (2 * (m + 1))) * PowerSeries.coeff (m + 1) f =
            (q : K) ^ μ *
              if μ ≤ m + 1 then PowerSeries.coeff (m + 1 - μ) f else 0 := fun f hf ↦ by
        have hc := congrArg (PowerSeries.coeff (m + 1)) hf
        rw [hsc, coeff_subst_smul_X, sub_mul, one_mul, map_sub, smul_mul_assoc, map_smul,
          smul_eq_mul, PowerSeries.coeff_X_pow_mul', ← pow_mul] at hc
        linear_combination -hc
      apply mul_left_cancel₀ (sub_ne_zero.mpr (hq.pow_two_mul_ne_one (Nat.succ_pos m)).symm)
      rw [hstep L hL, hstep R hR]
      split_ifs with hle
      · rw [ih (m + 1 - μ) (by omega)]
      · rfl

/-- Root-of-unity orthogonality: `∑_{k < μ} ω^(k n) = μ` if `μ ∣ n`, and `0` otherwise. -/
theorem sum_root_pow_mul {R : Type*} [CommRing R] [IsDomain R] {ω : R} {μ : ℕ}
    (hω : IsPrimitiveRoot ω μ) (n : ℕ) :
    ∑ k ∈ Finset.range μ, ω ^ (k * n) = if μ ∣ n then (μ : R) else 0 := by
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm, pow_mul]]
  split_ifs with hdvd
  · obtain ⟨d, rfl⟩ := hdvd
    simp [show ω ^ (μ * d) = 1 by rw [pow_mul, hω.pow_eq_one, one_pow]]
  · have hmul : (ω ^ n - 1) * ∑ k ∈ Finset.range μ, (ω ^ n) ^ k = 0 := by
      rw [mul_comm, geom_sum_mul, ← pow_mul, mul_comm n μ, pow_mul, hω.pow_eq_one, one_pow,
        sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr fun h1 ↦ hdvd (hω.dvd_of_pow_eq_one n h1))

/-- Repaired unlinking series
`φ_μ(z) = ∑_{d ≥ 0} (-q)^(μ^2 d^2) (q^μ z)^d / (q^2; q^2)_(μ d)`. -/
noncomputable def unlinkingPhiSeries (q : Kˣ) (μ : ℕ) : PowerSeries K :=
  PowerSeries.mk fun d ↦
    (-((q : K))) ^ ((μ * d) ^ 2) * (q : K) ^ (μ * d) /
      qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (μ * d)

lemma unlinkingPhiSeries_def (q : Kˣ) (μ : ℕ) :
    unlinkingPhiSeries q μ = PowerSeries.mk fun d ↦
      (-((q : K))) ^ ((μ * d) ^ 2) * (q : K) ^ (μ * d) /
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (μ * d) := by rfl

@[simp] lemma coeff_unlinkingPhiSeries (q : Kˣ) (μ d : ℕ) :
    PowerSeries.coeff d (unlinkingPhiSeries q μ) =
      (-((q : K))) ^ ((μ * d) ^ 2) * (q : K) ^ (μ * d) /
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (μ * d) := by
  simp [unlinkingPhiSeries_def]

private lemma neg_one_pow_sq (n : ℕ) : (-1 : K) ^ (n ^ 2) = (-1 : K) ^ n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) ^ 2 = 2 * (2 * k ^ 2) by ring, show k + k = 2 * k by ring]; simp [pow_mul]
  · rw [show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring]; simp [pow_add, pow_mul]

/-- Repaired root-of-unity unlinking average `μ⁻¹ ∑_{k < μ} Ψ_q⁻¹(ω^k q X) = φ_μ(X^μ)`. -/
theorem unlinking_root_average_eq (q : Kˣ) {ω : K} {μ : ℕ}
    (hμ : 0 < μ) (hμK : (μ : K) ≠ 0) (hω : IsPrimitiveRoot ω μ) :
    (μ : K)⁻¹ • ∑ k ∈ Finset.range μ,
        PowerSeries.subst ((ω ^ k * (q : K)) • (PowerSeries.X : PowerSeries K)) (psiInvSeries q) =
      PowerSeries.subst ((PowerSeries.X : PowerSeries K) ^ μ) (unlinkingPhiSeries q μ) := by
  ext n
  rw [map_smul, map_sum, smul_eq_mul, PowerSeries.coeff_subst_X_pow hμ.ne',
    Algebra.algebraMap_self, RingHom.id_apply]
  have hsum : ∑ k ∈ Finset.range μ, PowerSeries.coeff n
      (PowerSeries.subst ((ω ^ k * (q : K)) • (PowerSeries.X : PowerSeries K)) (psiInvSeries q)) =
      (∑ k ∈ Finset.range μ, ω ^ (k * n)) * ((q : K) ^ n * psiInvCoeff q n) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [coeff_subst_smul_X, coeff_psiInvSeries, mul_pow, ← pow_mul, mul_assoc]
  rw [hsum, sum_root_pow_mul hω n]
  split_ifs with hdvd
  · obtain ⟨d, rfl⟩ := hdvd
    have hneg : (-((q : K))) ^ ((μ * d) ^ 2) = (-1 : K) ^ (μ * d) * (q : K) ^ ((μ * d) ^ 2) := by
      rw [neg_eq_neg_one_mul (q : K), mul_pow, neg_one_pow_sq]
    rw [Nat.mul_div_right d hμ, coeff_unlinkingPhiSeries, ← mul_assoc, inv_mul_cancel₀ hμK,
      one_mul, psiInvCoeff_def, hneg]
    ring
  · simp

/-- Explicit repaired `μ d`-th coefficient of the root-of-unity unlinking average. -/
theorem coeff_unlinking_root_average_mul (q : Kˣ) {ω : K} {μ : ℕ}
    (hμ : 0 < μ) (hμK : (μ : K) ≠ 0) (hω : IsPrimitiveRoot ω μ) (d : ℕ) :
    PowerSeries.coeff (μ * d) ((μ : K)⁻¹ • ∑ k ∈ Finset.range μ,
        PowerSeries.subst ((ω ^ k * (q : K)) • (PowerSeries.X : PowerSeries K))
          (psiInvSeries q)) =
      (-1 : K) ^ (μ * d) * (q : K) ^ (μ ^ 2 * d ^ 2 + μ * d) /
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (μ * d) := by
  have hneg : (-((q : K))) ^ ((μ * d) ^ 2) = (-1 : K) ^ (μ * d) * (q : K) ^ ((μ * d) ^ 2) := by
    rw [neg_eq_neg_one_mul (q : K), mul_pow, neg_one_pow_sq]
  rw [unlinking_root_average_eq q hμ hμK hω, PowerSeries.coeff_subst_X_pow hμ.ne',
    ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right μ d) h), Algebra.algebraMap_self,
    RingHom.id_apply, Nat.mul_div_right d hμ, coeff_unlinkingPhiSeries, hneg, mul_assoc,
    ← pow_add, mul_pow]

private lemma sum_unlinking_qPochhammer {Q : K} (hQ : ∀ n, qPochhammer Q Q n ≠ 0) (a b : ℕ) :
    ∑ k ∈ Finset.range (min a b + 1),
      (-1 : K) ^ k * Q ^ (k.choose 2) /
        (qPochhammer Q Q k * qPochhammer Q Q (a - k) * qPochhammer Q Q (b - k)) =
      Q ^ (a * b) / (qPochhammer Q Q a * qPochhammer Q Q b) := by
  have hfac_ne : ∀ n : ℕ, 1 - Q ^ (n + 1) ≠ 0 := fun n ↦ by
    have h := hQ (n + 1); rw [qPochhammer_succ_right, ← pow_succ'] at h
    exact right_ne_zero_of_mul h
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      apply mul_left_cancel₀ (hfac_ne a)
      rw [Finset.mul_sum]
      set g : ℕ → K := fun k ↦ if k ≤ a then (-1 : K) ^ k * Q ^ (k.choose 2) /
        (qPochhammer Q Q k * qPochhammer Q Q (a - k) * qPochhammer Q Q (b + 1 - k)) else 0
      set h : ℕ → K := fun k ↦ if k = 0 then 0 else -Q ^ a * ((-1 : K) ^ (k - 1) *
        Q ^ ((k - 1).choose 2) / (qPochhammer Q Q (k - 1) * qPochhammer Q Q (a - (k - 1)) *
          qPochhammer Q Q (b - (k - 1))))
      have hterm : ∀ k ∈ Finset.range (min (a + 1) (b + 1) + 1),
          (1 - Q ^ (a + 1)) * ((-1 : K) ^ k * Q ^ (k.choose 2) /
            (qPochhammer Q Q k * qPochhammer Q Q (a + 1 - k) * qPochhammer Q Q (b + 1 - k))) =
          g k + h k := fun k hk ↦ by
        have hkm : k ≤ min a b + 1 := by have := Finset.mem_range.mp hk; omega
        cases k with
        | zero =>
          simp only [g, h, Nat.zero_le, ↓reduceIte, pow_zero, Nat.choose_zero_succ,
            qPochhammer_zero, one_mul, Nat.sub_zero, add_zero]
          have ha1 := hQ a; have hb1 := hQ (b + 1)
          rw [qPochhammer_succ_right, ← pow_succ']; field_simp [ha1, hb1, hfac_ne a]
        | succ j =>
          have hjb : j ≤ b := by omega
          by_cases hja : j = a
          · subst hja
            simp only [g, h, show ¬ j + 1 ≤ j by omega, ↓reduceIte, Nat.succ_ne_zero,
              Nat.sub_self, Nat.sub_zero, qPochhammer_zero, mul_one,
              Nat.choose_succ_succ' j 1, Nat.choose_one_right, Nat.succ_sub_succ_eq_sub]
            have h1 : Q ^ (j + j.choose 2) = Q ^ j * Q ^ (j.choose 2) := pow_add Q _ _
            rw [qPochhammer_succ_right Q Q j, ← pow_succ', pow_succ (-1 : K) j, h1]
            have hqj := hQ j; have hqbj := hQ (b - j)
            field_simp [hqj, hqbj, hfac_ne j]; ring
          · have hlt : j < a := by omega
            have hsub : a + 1 - (j + 1) = (a - (j + 1)) + 1 := by omega
            simp only [g, h, show j + 1 ≤ a by omega, ↓reduceIte, Nat.succ_ne_zero,
              Nat.add_sub_cancel, Nat.choose_succ_succ' j 1, Nat.choose_one_right]
            have hq_aj : Q ^ (a + 1) * Q ^ j = Q ^ (j + 1) * Q ^ a := by
              rw [← pow_add, ← pow_add]; congr 1; ring
            have hq_sub : Q ^ j * Q ^ (a - j) = Q ^ a := by
              rw [← pow_add]; congr 1; omega
            have hsub2 : a - j = (a - (j + 1)) + 1 := by omega
            rw [show a + 1 - (j + 1) = a - j by omega, hsub2, qPochhammer_succ_right Q Q j,
              ← pow_succ' Q j, qPochhammer_succ_right Q Q (a - (j + 1)),
              ← pow_succ' Q (a - (j + 1)),
              ← hsub2, show b + 1 - (j + 1) = b - j by omega, pow_succ (-1 : K) j,
              pow_add Q j (j.choose 2)]
            have hqj := hQ j; have hqa := hQ (a - (j + 1)); have hqb := hQ (b - j)
            have hfj := hfac_ne j
            have hfa : 1 - Q ^ (a - j) ≠ 0 := by rw [hsub2]; exact hfac_ne _
            field_simp [hqj, hqa, hqb, hfj, hfa]
            linear_combination Q ^ (j.choose 2) * hq_aj - Q ^ (j.choose 2) * hq_sub
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hg : ∑ k ∈ Finset.range (min (a + 1) (b + 1) + 1), g k =
          Q ^ (a * (b + 1)) / (qPochhammer Q Q a * qPochhammer Q Q (b + 1)) := by
        rw [← ih (b + 1)]
        by_cases hab : a ≤ b
        · have hm1 : min (a + 1) (b + 1) = a + 1 := by omega
          have hm2 : min a (b + 1) = a := by omega
          rw [hm1, hm2, Finset.sum_range_succ]
          simp only [g, show ¬ a + 1 ≤ a by omega, ↓reduceIte, add_zero]
          exact Finset.sum_congr rfl fun k hk ↦ by
            simp [show k ≤ a from Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
        · have hm1 : min (a + 1) (b + 1) = b + 1 := by omega
          have hm2 : min a (b + 1) = b + 1 := by omega
          rw [hm1, hm2]
          exact Finset.sum_congr rfl fun k hk ↦ by
            simp [g, show k ≤ a by have := Finset.mem_range.mp hk; omega]
      have hh : ∑ k ∈ Finset.range (min (a + 1) (b + 1) + 1), h k =
          -Q ^ a * (Q ^ (a * b) / (qPochhammer Q Q a * qPochhammer Q Q b)) := by
        rw [show min (a + 1) (b + 1) + 1 = (min a b + 1) + 1 by omega, Finset.sum_range_succ',
          show h 0 = 0 by simp [h], add_zero, ← ih b, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [h]
      rw [hg, hh, qPochhammer_succ_right Q Q a, ← pow_succ' Q a,
        qPochhammer_succ_right Q Q b, ← pow_succ' Q b]
      have hqa := hQ a; have hqb := hQ b
      have hqp : Q ^ ((a + 1) * (b + 1)) = Q ^ (a * b) * Q ^ a * Q ^ b * Q := by
        rw [← pow_add, ← pow_add, ← pow_succ]; congr 1; ring
      have hqp2 : Q ^ (a * (b + 1)) = Q ^ (a * b) * Q ^ a := by
        rw [Nat.mul_succ, pow_add]
      rw [hqp, hqp2]; field_simp [hqa, hqb, hfac_ne a, hfac_ne b]; ring

private lemma coeff_subst_smul_mvX {m : ℕ} (f : PowerSeries K) (c : K) (i : Fin m)
    (e : Fin m →₀ ℕ) :
    coeff e (PowerSeries.subst (c • (MvPowerSeries.X i : MvPowerSeries (Fin m) K)) f) =
      if e = Finsupp.single i (e i) then c ^ (e i) * PowerSeries.coeff (e i) f else 0 := by
  have ha : PowerSeries.HasSubst (c • (MvPowerSeries.X i : MvPowerSeries (Fin m) K)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  rw [PowerSeries.coeff_subst ha, finsum_eq_single _ (e i)]
  · rw [smul_pow, coeff_smul, X_pow_eq, coeff_monomial, smul_eq_mul]
    split_ifs with h1 <;> [ring; simp]
  · intro d hd
    rw [smul_pow, coeff_smul, X_pow_eq, coeff_monomial,
      ite_eq_right_iff.mpr fun h ↦ False.elim (by
        have hi := congrArg (fun u : Fin m →₀ ℕ ↦ u i) h
        exact hd (by simpa using hi.symm)), mul_zero, smul_zero]

private lemma coeff_subst_smul_X0_X1 (f : PowerSeries K) (c : K) (e : Fin 2 →₀ ℕ) :
    coeff e (PowerSeries.subst
        (c • (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2))) f) =
      if e 0 = e 1 then c ^ (e 0) * PowerSeries.coeff (e 0) f else 0 := by
  have ha : PowerSeries.HasSubst
      (c • (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) :
        MvPowerSeries (Fin 2) K)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have hpow : ∀ k : ℕ,
      (c • (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) :
        MvPowerSeries (Fin 2) K)) ^ k =
        monomial (Finsupp.single 0 k + Finsupp.single 1 k) (c ^ k) := fun k ↦ by
    rw [smul_pow, mul_pow, X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul, ← map_smul,
      smul_eq_mul, mul_one]
  rw [PowerSeries.coeff_subst ha, finsum_eq_single _ (e 0)]
  · rw [hpow, coeff_monomial, smul_eq_mul]
    split_ifs with h1 h2 h2
    · ring
    · exfalso; apply h2; have := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) h1; simpa using this.symm
    · exfalso; apply h1; ext j; fin_cases j <;> simp [h2]
    · simp
  · intro d hd
    rw [hpow, coeff_monomial, ite_eq_right_iff.mpr fun h ↦ False.elim (by
      have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h; exact hd (by simpa using h0.symm)),
      smul_zero]

/-- Scaled `μ = 1` unlinking specialization for the linked 2-node quiver `C = !![0, 1; 1, 0]`. -/
theorem unlinking_one_scaled {q : Kˣ} (hq : IsQGeneric q) (c : K) (d : Fin 2 →₀ ℕ) :
    coeff d (PowerSeries.subst (c • MvPowerSeries.X (0 : Fin 2)) (psiSeries q) *
        PowerSeries.subst (c • MvPowerSeries.X (1 : Fin 2)) (psiSeries q) *
        PowerSeries.subst (c ^ 2 • (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)))
          (unlinkingPhiSeries q 1)) =
      (c * (q : K)) ^ (d 0 + d 1) *
        coeff d ((GeneralizedQuiver.ofMatrix !![(0 : ℤ), 1; 1, 0]).partitionFunction q) := by
  classical
  have hP01 : ∀ e : Fin 2 →₀ ℕ,
      coeff e (PowerSeries.subst (c • MvPowerSeries.X (0 : Fin 2)) (psiSeries q) *
          PowerSeries.subst (c • MvPowerSeries.X (1 : Fin 2)) (psiSeries q)) =
        c ^ (e 0) * psiCoeff q (e 0) * (c ^ (e 1) * psiCoeff q (e 1)) := fun e ↦ by
    rw [MvPowerSeries.coeff_mul,
      Finset.sum_eq_single (Finsupp.single 0 (e 0), Finsupp.single 1 (e 1))]
    · rw [coeff_subst_smul_mvX, coeff_subst_smul_mvX]; simp
    · intro p hp hne
      rw [coeff_subst_smul_mvX, coeff_subst_smul_mvX]
      split_ifs with h1 h2
      · exfalso; apply hne
        have hsum := Finset.mem_antidiagonal.mp hp
        have h0 : p.1 0 = e 0 := by
          have := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) hsum; rw [h2] at this; simpa using this
        have h1' : p.2 1 = e 1 := by
          have := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) hsum; rw [h1] at this; simpa using this
        exact Prod.ext (by rw [h1, h0]) (by rw [h2, h1'])
      all_goals simp
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by ext i; fin_cases i <;> simp)) hnot
  have hconv : coeff d (PowerSeries.subst (c • MvPowerSeries.X (0 : Fin 2)) (psiSeries q) *
        PowerSeries.subst (c • MvPowerSeries.X (1 : Fin 2)) (psiSeries q) *
        PowerSeries.subst (c ^ 2 • (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)))
          (unlinkingPhiSeries q 1)) =
      ∑ k ∈ Finset.range (min (d 0) (d 1) + 1),
        (c ^ (d 0 - k) * psiCoeff q (d 0 - k) * (c ^ (d 1 - k) * psiCoeff q (d 1 - k))) *
          ((c ^ 2) ^ k * PowerSeries.coeff k (unlinkingPhiSeries q 1)) := by
    rw [MvPowerSeries.coeff_mul,
      ← Finset.sum_filter_of_ne (p := fun p ↦ p.2 0 = p.2 1) fun p _ hzero ↦ by
        by_contra hne; apply hzero
        rw [coeff_subst_smul_X0_X1, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]]
    let f : ℕ → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := fun k ↦
      (Finsupp.single 0 (d 0 - k) + Finsupp.single 1 (d 1 - k),
        Finsupp.single 0 k + Finsupp.single 1 k)
    symm
    refine Finset.sum_nbij' f (fun p ↦ p.2 0) (fun k hk ↦ ?_) (fun p hp ↦ ?_)
      (fun k _ ↦ by simp [f]) (fun p hp ↦ ?_) (fun k _ ↦ ?_)
    · have hk' : k ≤ min (d 0) (d 1) := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, by simp [f]⟩
      ext i; fin_cases i <;> simp [f] <;> omega
    · rcases Finset.mem_filter.mp hp with ⟨hanti, heq⟩
      have hsum := Finset.mem_antidiagonal.mp hanti
      have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) hsum
      have h1 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) hsum
      simp only [Finsupp.add_apply] at h0 h1
      exact Finset.mem_range.mpr (by omega)
    · rcases Finset.mem_filter.mp hp with ⟨hanti, heq⟩
      have hsum := Finset.mem_antidiagonal.mp hanti
      have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) hsum
      have h1 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) hsum
      simp only [Finsupp.add_apply] at h0 h1
      refine Prod.ext (Finsupp.ext fun i ↦ ?_) (Finsupp.ext fun i ↦ ?_) <;>
        (fin_cases i <;> simp [f] <;> omega)
    · rw [hP01 (f k).1, coeff_subst_smul_X0_X1]
      simp [f]
  let Q2 : K := (q : K) ^ 2
  have hQ2 : ∀ n, qPochhammer Q2 Q2 n ≠ 0 := qPochhammer_sq_ne_zero_of_isQGeneric hq
  have hsum : ∑ k ∈ Finset.range (min (d 0) (d 1) + 1),
        (c ^ (d 0 - k) * psiCoeff q (d 0 - k) * (c ^ (d 1 - k) * psiCoeff q (d 1 - k))) *
          ((c ^ 2) ^ k * PowerSeries.coeff k (unlinkingPhiSeries q 1)) =
      (c * (q : K)) ^ (d 0 + d 1) *
        (Q2 ^ (d 0 * d 1) / (qPochhammer Q2 Q2 (d 0) * qPochhammer Q2 Q2 (d 1))) := by
    rw [← sum_unlinking_qPochhammer hQ2 (d 0) (d 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ min (d 0) (d 1) := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hc_eq : c ^ (d 0 - k) * c ^ (d 1 - k) * (c ^ 2) ^ k = c ^ (d 0 + d 1) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have hneg : (-((q : K))) ^ (k ^ 2) = (-1 : K) ^ k * (q : K) ^ (k ^ 2) := by
      rw [neg_eq_neg_one_mul (q : K), mul_pow, neg_one_pow_sq]
    have hchoose_gen : ∀ m : ℕ, 2 * m.choose 2 + m = m ^ 2 := fun m ↦ by
      induction m with
      | zero => simp
      | succ n ihn =>
        calc 2 * (n + 1).choose 2 + (n + 1)
            = (2 * n.choose 2 + n) + 2 * n + 1 := by
                rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]; ring
          _ = n ^ 2 + 2 * n + 1 := by rw [ihn]
          _ = (n + 1) ^ 2 := by ring
    have hchoose := hchoose_gen k
    have hq_eq : (q : K) ^ (d 0 - k) * (q : K) ^ (d 1 - k) * ((q : K) ^ (k ^ 2) * (q : K) ^ k) =
        (q : K) ^ (d 0 + d 1) * Q2 ^ (k.choose 2) := by
      dsimp only [Q2]
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    rw [psiCoeff_def, psiCoeff_def, coeff_unlinkingPhiSeries, one_mul, hneg, mul_pow c (q : K)]
    have hstep : (c ^ (d 0 - k) * ((q : K) ^ (d 0 - k) / qPochhammer Q2 Q2 (d 0 - k)) *
          (c ^ (d 1 - k) * ((q : K) ^ (d 1 - k) / qPochhammer Q2 Q2 (d 1 - k)))) *
          ((c ^ 2) ^ k * ((-1 : K) ^ k * (q : K) ^ (k ^ 2) * (q : K) ^ k /
            qPochhammer Q2 Q2 k)) =
        (c ^ (d 0 - k) * c ^ (d 1 - k) * (c ^ 2) ^ k) *
          ((q : K) ^ (d 0 - k) * (q : K) ^ (d 1 - k) * ((q : K) ^ (k ^ 2) * (q : K) ^ k)) *
          (-1 : K) ^ k /
          (qPochhammer Q2 Q2 k * qPochhammer Q2 Q2 (d 0 - k) * qPochhammer Q2 Q2 (d 1 - k)) := by
      ring
    change (c ^ (d 0 - k) * ((q : K) ^ (d 0 - k) / qPochhammer Q2 Q2 (d 0 - k)) *
          (c ^ (d 1 - k) * ((q : K) ^ (d 1 - k) / qPochhammer Q2 Q2 (d 1 - k)))) *
          ((c ^ 2) ^ k * ((-1 : K) ^ k * (q : K) ^ (k ^ 2) * (q : K) ^ k /
            qPochhammer Q2 Q2 k)) = _
    rw [hstep, hc_eq, hq_eq]; ring
  rw [hconv, hsum]
  congr 1
  rw [GeneralizedQuiver.coeff_partitionFunction, GeneralizedQuiver.unrefinedCoeff_def]
  have hdiag : (GeneralizedQuiver.ofMatrix !![(0 : ℤ), 1; 1, 0]).diagExp d = 0 := by
    simp [GeneralizedQuiver.diagExp_def, Fin.sum_univ_two, GeneralizedQuiver.diagWeight_ofMatrix]
  have hquad : (GeneralizedQuiver.ofMatrix !![(0 : ℤ), 1; 1, 0]).quadExp d =
      ((2 * (d 0 * d 1) : ℕ) : ℤ) := by
    simp [GeneralizedQuiver.quadExp_def, Fin.sum_univ_two,
      GeneralizedQuiver.quadWeight_of_isStandard (GeneralizedQuiver.isStandard_ofMatrix _)]
    ring
  rw [hdiag, hquad, zpow_zero, one_mul, zpow_natCast, Fin.prod_univ_two]
  simp only [GeneralizedQuiver.ofMatrix_mult, PNat.val_ofNat, mul_one, Q2, div_eq_mul_inv, mul_inv]
  rw [← pow_mul]

/-- The `μ = 1` unlinking specialization reproduces the linked 2-node quiver
(`C = !![0, 1; 1, 0]`) partition function evaluated at `(q x_0, q x_1)`. -/
theorem unlinking_one_coeff_eq_linked_quiver {q : Kˣ} (hq : IsQGeneric q) (d : Fin 2 →₀ ℕ) :
    coeff d (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) (psiSeries q) *
        PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) (psiSeries q) *
        PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2))
          (unlinkingPhiSeries q 1)) =
      (q : K) ^ (d 0 + d 1) *
        coeff d ((GeneralizedQuiver.ofMatrix !![(0 : ℤ), 1; 1, 0]).partitionFunction q) := by
  simpa using unlinking_one_scaled hq (1 : K) d

/-- Exact `MvPowerSeries (Fin 2) K` unlinking identity for the linked 2-node quiver
`C = !![0, 1; 1, 0]`: `Ψ_q(q⁻¹ x_0) Ψ_q(q⁻¹ x_1) φ_1(q⁻² x_0 x_1) = P_Q(x_0, x_1; q)`. -/
theorem unlinking_one_eq_linked_quiver {q : Kˣ} (hq : IsQGeneric q) :
    PowerSeries.subst (((q⁻¹ : Kˣ) : K) • MvPowerSeries.X (0 : Fin 2)) (psiSeries q) *
      PowerSeries.subst (((q⁻¹ : Kˣ) : K) • MvPowerSeries.X (1 : Fin 2)) (psiSeries q) *
      PowerSeries.subst
        ((((q⁻¹ : Kˣ) : K) ^ 2) • (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)))
        (unlinkingPhiSeries q 1) =
      (GeneralizedQuiver.ofMatrix !![(0 : ℤ), 1; 1, 0]).partitionFunction q := by
  ext d
  simpa [← Units.val_mul] using unlinking_one_scaled hq ((q⁻¹ : Kˣ) : K) d

end UnlinkingAndMultipleDisks

end Papers.arxiv_2108_12645
