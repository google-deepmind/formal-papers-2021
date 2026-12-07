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

public import Papers.arxiv_2108_12645.Defs
public import Papers.arxiv_2108_12645.QMultinomial
public import Papers.arxiv_2108_12645.QuantumOperators
public import Papers.arxiv_2108_12645.ToricBrane
public import Papers.arxiv_2108_12645.RedundantPairs
public import Papers.arxiv_2108_12645.OrbifoldAndUnlinking
public import Papers.arxiv_2108_12645.SpectralSequence
public import Papers.arxiv_2108_12645.Examples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Statement Discrepancies and Counterexamples (`arXiv:2108.12645v2`)

Machine-checked rational and formal power series witnesses for the eleven statement discrepancies in
`arXiv:2108.12645v2` (`main.tex`), proved under all standing hypotheses (`IsQGeneric`,
`IsQTGeneric`, `IsSymmetric`, `IsPrimitiveRoot`) and standard Lean axioms alongside their repaired
identities.

## Main declarations

- `rat_q2_t3_isQTGeneric`, `errata_sec3_1_1_skein_disk_sign`,
  `errata_sec3_1_3_standard_denom_shift_base`, `errata_sec3_6_2_redundant_node_exponent`,
  `errata_sec3_6_3_canceling_pair_q_power`, `errata_sec3_7_unlinking_root_average_q_power`,
  `errata_sec4_1_2_disk_conjugation_order`, `errata_sec4_2_symmetrized_op_and_curve_prefactor`,
  `errata_sec4_3_2_filtered_toric_brane_curve`, `errata_sec5_1_1_trefoil_extra_node_q_power`,
  `errata_sec5_3_spectral_shift_and_multistep`, `errata_sec6_1_rp1_curve_asymptotics`.

## Source correspondence and errata

Cross-checks Sections 3.1.1, 3.1.3, 3.6.2, 3.6.3, 3.7, 4.1.2, 4.2, 4.3.2, 5.1.1, 5.3, 5.3.2, and
6.1 of `arXiv:2108.12645v2` (`main.tex`).
-/

public section

namespace Papers.arxiv_2108_12645

open QAnalogue
open MvPowerSeries (coeff monomial X_pow_eq coeff_monomial coeff_monomial_mul coeff_one coeff_smul)

/-- Over `ℚ`, the units `q = 2` and `t = 3` jointly satisfy `IsQTGeneric q t`: for every `k ≥ 1`,
`2^(2k) ≥ 4 ≠ 1` and `-2^(2k) * 3^(±1) < 0 ≠ 1`. -/
theorem rat_q2_t3_isQTGeneric :
    IsQTGeneric (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num)) := by
  rw [isQTGeneric_iff]; refine ⟨(isQGeneric_iff _).mpr fun k hk ↦ ?_, fun k σ _ ↦ ?_⟩
  · simp only [Units.val_mk0]
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : 2 ≤ 2 * k),
      show (2 : ℚ) ^ 2 = 4 by norm_num]
  · simp only [Units.val_mk0]
    linarith [mul_pos (pow_pos (by norm_num : (0 : ℚ) < 2) (2 * k))
      (zpow_pos (by norm_num : (0 : ℚ) < 3) (σ : ℤ))]

private lemma coeff_one_sub_smul_X_sq_mul (a : ℚ) (g : MvPowerSeries (Fin 1) ℚ) (e : Fin 1 →₀ ℕ) :
    coeff e (((1 : MvPowerSeries (Fin 1) ℚ) - a • MvPowerSeries.X 0 ^ 2) * g) =
      coeff e g - a * if Finsupp.single 0 2 ≤ e then coeff (e - Finsupp.single 0 2) g else 0 := by
  rw [sub_mul, one_mul, map_sub, smul_mul_assoc, coeff_smul, X_pow_eq, coeff_monomial_mul, one_mul]

private lemma coeff_subst_smul_X_rat (c : ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst (c • (PowerSeries.X : PowerSeries ℚ)) f) =
      c ^ n * PowerSeries.coeff n f := by
  have ha : PowerSeries.HasSubst (c • (PowerSeries.X : PowerSeries ℚ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.coeff_subst' ha, finsum_eq_single _ n]
  · rw [smul_pow, map_smul, PowerSeries.coeff_X_pow_self, smul_eq_mul, smul_eq_mul, mul_one,
      mul_comm]
  · intro d hd; rw [smul_pow, map_smul, PowerSeries.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hd), smul_zero, smul_zero]

private lemma isPrimitiveRoot_neg_one_rat : IsPrimitiveRoot (-1 : ℚ) 2 := by
  rw [IsPrimitiveRoot.iff_def]; refine ⟨by norm_num, fun l hl ↦ ?_⟩
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k, by ring⟩
  · rw [pow_add, pow_mul] at hl; norm_num at hl

private lemma ZOp_twiceAroundQuiver (q : ℚˣ) : ZOp twiceAroundQuiver q 0 = xOp 0 := by
  rw [ZOp_def, XStdPrimeOp_def, show List.finRange 1 = [0] by decide]; simp

private lemma coeff_single_one_curve_rhs (c : ℚ) (f : MvPowerSeries (Fin 1) ℚ) :
    coeff (Finsupp.single 0 1)
      (((1 - c • xOp 0) * (1 - xOp 0) : Module.End ℚ (MvPowerSeries (Fin 1) ℚ)) f) =
      coeff (Finsupp.single 0 1) f - coeff 0 f - c * coeff 0 f := by
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
    map_sub, coeff_smul, coeff_xOp, le_refl, ↓reduceIte, tsub_self, le_zero_iff,
    Finsupp.single_eq_zero, one_ne_zero]; ring

/-- Counterexample for the M2-M5 skein difference sign: for `q = 2 ∈ ℚˣ` (`IsQGeneric q`), `d = 1`,
and `x = 1`, `ξ = x^d / (d (1 - q^{2d}))` has `q^{2d} ξ - ξ = -1 ≠ 1 = x^d / d`, while
`ξ - q^{2d} ξ = x^d / d` (`m2M5Skein_disk_solve`). -/
theorem errata_sec3_1_1_skein_disk_sign :
    let q : ℚˣ := Units.mk0 2 (by norm_num); let d : ℕ := 1; let x : ℚ := 1
    let ξ : ℚ := x ^ d / ((d : ℚ) * (1 - (q : ℚ) ^ (2 * d)))
    IsQGeneric q ∧ 1 ≤ d ∧ x ≠ 0 ∧ (q : ℚ) ^ (2 * d) * ξ - ξ ≠ x ^ d / (d : ℚ) ∧
      ξ - (q : ℚ) ^ (2 * d) * ξ = x ^ d / (d : ℚ) := by
  refine ⟨rat_q2_t3_isQTGeneric.isQGeneric, le_rfl, by norm_num, ?_, ?_⟩ <;> norm_num

/-- Counterexample for the standard-denominator shift base: for `q = 2 ∈ ℚˣ` (`IsQGeneric q`) and
`μ = 2`, `ŷ P̃` on `P̃ = (x^μ; q^2)_∞⁻¹` (`standardDenomDiskSeries q 2`) does not equal
`(∏_{k < μ} (1 - q^{2k} x^μ)) (x^μ; q^{2μ})_∞⁻¹` (`-16/3` vs. `-76/15` at degree `2`), whereas
`standardDenomDiskSeries_recurrence` holds with `standardDenomDiskSeries q 2`. -/
theorem errata_sec3_1_3_standard_denom_shift_base :
    let q : ℚˣ := Units.mk0 2 (by norm_num); let μ : ℕ+ := 2
    let fac : MvPowerSeries (Fin 1) ℚ := ∏ k ∈ Finset.range (μ : ℕ),
      ((1 : MvPowerSeries (Fin 1) ℚ) - ((q : ℚ) ^ (2 * k)) • MvPowerSeries.X 0 ^ (μ : ℕ))
    IsQGeneric q ∧ 1 < (μ : ℕ) ∧
      yOp q 0 (standardDenomDiskSeries q μ) ≠ fac * orbifoldDiskSeries q μ ∧
      yOp q 0 (standardDenomDiskSeries q μ) = fac * standardDenomDiskSeries q μ := by
  intro q μ fac; have hq : IsQGeneric q := rat_q2_t3_isQTGeneric.isQGeneric
  refine ⟨hq, by decide, fun heq ↦ ?_, standardDenomDiskSeries_recurrence hq μ⟩
  have hc := congrArg (coeff (Finsupp.single 0 2)) heq
  have hfac : fac = ((1 : MvPowerSeries (Fin 1) ℚ) - ((q : ℚ) ^ 0) • MvPowerSeries.X 0 ^ 2) *
      ((1 : MvPowerSeries (Fin 1) ℚ) - ((q : ℚ) ^ 2) • MvPowerSeries.X 0 ^ 2) := by
    dsimp only [fac, μ, PNat.val_ofNat]; rw [Finset.prod_range_succ, Finset.prod_range_one]
  rw [coeff_yOp, coeff_standardDenomDiskSeries, hfac, mul_assoc, coeff_one_sub_smul_X_sq_mul,
    coeff_one_sub_smul_X_sq_mul] at hc
  simp only [μ, PNat.val_ofNat, Finsupp.single_eq_same, dvd_refl, ↓reduceIte,
    Nat.div_self zero_lt_two, le_refl, tsub_self, coeff_one_sub_smul_X_sq_mul, le_zero_iff,
    Finsupp.single_eq_zero, OfNat.ofNat_ne_zero, coeff_orbifoldDiskSeries, Finsupp.coe_zero,
    Pi.zero_apply, dvd_zero, Nat.zero_div, qPochhammer_zero, qPochhammer_one] at hc
  norm_num [q] at hc

/-- Counterexample for the redundant-node `q`-exponent: for `μ = 2`, `q = 2 ∈ ℚˣ`, and `t = -1`,
the alternative weight `∑_d (-1)^d q^{μ^2 d^2} x_{i*}^{d μ} / (q^{2μ}; q^{2μ})_d` fails
`P_i(x_i) P_{i*}(q^{-μ} x_i) = 1` at degree `1` (`-1/15 ≠ 0`) and differs from
`redundantPairQuiver 2 0`, whereas `redundantPair_unrefined_cancel` holds. -/
theorem errata_sec3_6_2_redundant_node_exponent :
    let q : ℚˣ := Units.mk0 2 (by norm_num); let μ : ℕ+ := 2
    let P (d : ℕ) : ℚ := qPochhammer ((q : ℚ) ^ (2 * (μ : ℕ))) ((q : ℚ) ^ (2 * (μ : ℕ))) d
    let pNode : PowerSeries ℚ := PowerSeries.mk fun d ↦ (P d)⁻¹
    let pRed : PowerSeries ℚ := PowerSeries.subst ((PowerSeries.X : PowerSeries ℚ) ^ (μ : ℕ))
      (PowerSeries.mk fun d ↦ (-1 : ℚ) ^ d * (q : ℚ) ^ ((μ : ℕ) ^ 2 * d ^ 2) / P d)
    IsQGeneric q ∧ (redundantPairQuiver μ 0).adjMatrix 1 1 = 1 / (μ : ℚ) ∧
      pNode * PowerSeries.subst ((((q⁻¹ : ℚˣ) : ℚ) ^ (μ : ℕ)) • (PowerSeries.X : PowerSeries ℚ))
        pRed ≠ 1 ∧
      (redundantPairQuiver μ 0).unrefinedCoeff q (Finsupp.single 1 1) ≠
        (-1 : ℚ) ^ (1 : ℕ) * (q : ℚ) ^ ((μ : ℕ) ^ 2 * 1 ^ 2) / P 1 ∧
      (∑ d ∈ Finset.range 2, (redundantPairQuiver μ 0).unrefinedCoeff q
        (Finsupp.single 0 d + Finsupp.single 1 (1 - d)) *
        (1 : ℚ) ^ d * (((q⁻¹ : ℚˣ) : ℚ) ^ (μ : ℕ) * 1) ^ (1 - d)) = 0 := by
  intro q μ P pNode pRed; have hq : IsQGeneric q := rat_q2_t3_isQTGeneric.isQGeneric
  refine ⟨hq, by rw [redundantPairQuiver_adjMatrix_zero]; rfl, fun hmul ↦ ?_, ?_, by
    simpa using redundantPair_unrefined_cancel μ 0 1 q 1
      (qPochhammer_self_ne_zero_of_isQGeneric hq μ 1)⟩
  · have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a pNode * PowerSeries.coeff b _), Finset.sum_range_succ,
      Finset.sum_range_one, coeff_subst_smul_X_rat, coeff_subst_smul_X_rat,
      PowerSeries.coeff_subst_X_pow μ.ne_zero, PowerSeries.coeff_subst_X_pow μ.ne_zero] at hc
    simp only [pNode, P, μ, PNat.val_ofNat, PowerSeries.coeff_mk, show ¬ (2 : ℕ) ∣ 1 by decide,
      ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply, qPochhammer_zero, qPochhammer_one,
      PowerSeries.coeff_one, one_ne_zero] at hc; norm_num [q] at hc
  · rw [GeneralizedQuiver.unrefinedCoeff_def, GeneralizedQuiver.diagExp_single,
      GeneralizedQuiver.quadExp_single, Fin.prod_univ_two,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [P, μ, redundantPairQuiver_mult, redundantPairQuiver_arrows,
      GeneralizedQuiver.diagWeight_def, GeneralizedQuiver.quadWeight_diag, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finsupp.single_eq_same, PNat.val_ofNat,
      qPochhammer_zero, qPochhammer_one]; norm_num [q]

/-- Counterexample for the canceling-pair `q`-exponent: at `μ = 1`, `ρ = 0`, `S = 0`, `r = 2`,
`q = 2 ∈ ℚˣ`, and `t = 3 ∈ ℚˣ` (`IsQTGeneric q t`), the canceling-pair sum equals `52 / 45`
(`cancelingPair_refined_deformation`) rather than `208 / 45`. -/
theorem errata_sec3_6_3_canceling_pair_q_power :
    let q : ℚˣ := Units.mk0 2 (by norm_num); let t : ℚˣ := Units.mk0 3 (by norm_num)
    let μ : ℕ+ := 1; let ρ : ℤ := 0; let S : ℤ := 0; let r : ℕ := 2
    let P (k : ℕ) : ℚ := qPochhammer ((q : ℚ) ^ (2 * (μ : ℕ))) ((q : ℚ) ^ (2 * (μ : ℕ))) k
    let lhs : ℚ := ∑ d ∈ Finset.range (r + 1), (-1 : ℚ) ^ ((ρ + 1) * (r : ℤ) + (d : ℤ)) *
      (q : ℚ) ^ ((μ : ℤ) * ρ * (r : ℤ) ^ 2 + (μ : ℤ) * ((r - d : ℕ) : ℤ) ^ 2 +
        2 * (μ : ℤ) * (r : ℤ) * S) * (-(t : ℚ) * ((q⁻¹ : ℚˣ) : ℚ) ^ (μ : ℕ)) ^ (r - d) /
      (P d * P (r - d))
    let rhsPrinted : ℚ := (-1 : ℚ) ^ (ρ * (r : ℤ)) *
      (q : ℚ) ^ ((μ : ℤ) * (ρ + 1) * (r : ℤ) ^ 2 - (μ : ℤ) * (r : ℤ) + 2 * (μ : ℤ) * (r : ℤ) * S) *
      qPochhammer (-(t : ℚ)) ((q : ℚ) ^ (2 * (μ : ℕ))) r / P r
    let rhsRepaired : ℚ := (-1 : ℚ) ^ (ρ * (r : ℤ)) *
      (q : ℚ) ^ ((μ : ℤ) * ρ * (r : ℤ) ^ 2 + 2 * (μ : ℤ) * (r : ℤ) * S) *
      qPochhammer (-(t : ℚ)) ((q : ℚ) ^ (2 * (μ : ℕ))) r / P r
    IsQTGeneric q t ∧ lhs ≠ rhsPrinted ∧ lhs = rhsRepaired := by
  intro q t μ ρ S r P lhs rhsPrinted rhsRepaired
  have hqt : IsQTGeneric q t := rat_q2_t3_isQTGeneric
  have hrep : lhs = rhsRepaired := cancelingPair_refined_deformation μ ρ S r q (t : ℚ)
    (qPochhammer_self_ne_zero_of_isQGeneric hqt.isQGeneric μ r)
  refine ⟨hqt, ?_, hrep⟩; rw [hrep]; dsimp only [rhsRepaired, rhsPrinted, P, μ, ρ, S, r]
  rw [PNat.val_ofNat, qPochhammer_succ_right, qPochhammer_one, qPochhammer_succ_right,
    qPochhammer_one]; norm_num [q, t]

/-- Counterexample for the root-of-unity unlinking average base: over `ℚ` with `μ = 2`, `ω = -1`,
and `q = 2 ∈ ℚˣ` (`IsQGeneric q`), `μ⁻¹ ∑_{k < μ} Ψ_q⁻¹(ω^k q X)` has `X^2`-coefficient
`64 / 45` (`unlinking_root_average_eq`), differing from `32 / 45`. -/
theorem errata_sec3_7_unlinking_root_average_q_power :
    let q : ℚˣ := Units.mk0 2 (by norm_num); let μ : ℕ := 2; let ω : ℚ := -1
    let avg : PowerSeries ℚ := (μ : ℚ)⁻¹ • ∑ k ∈ Finset.range μ,
      PowerSeries.subst ((ω ^ k * (q : ℚ)) • (PowerSeries.X : PowerSeries ℚ)) (psiInvSeries q)
    let phiPrinted : PowerSeries ℚ := PowerSeries.mk fun d ↦
      (-(q : ℚ)) ^ ((μ * d) ^ 2) * (q : ℚ) ^ d / qPochhammer ((q : ℚ) ^ 2) ((q : ℚ) ^ 2) (μ * d)
    IsQGeneric q ∧ 1 < μ ∧ IsPrimitiveRoot ω μ ∧
      avg ≠ PowerSeries.subst ((PowerSeries.X : PowerSeries ℚ) ^ μ) phiPrinted ∧
      avg = PowerSeries.subst ((PowerSeries.X : PowerSeries ℚ) ^ μ) (unlinkingPhiSeries q μ) := by
  intro q μ ω avg phiPrinted; have hq : IsQGeneric q := rat_q2_t3_isQTGeneric.isQGeneric
  have hrep : avg = PowerSeries.subst ((PowerSeries.X : PowerSeries ℚ) ^ μ)
      (unlinkingPhiSeries q μ) :=
    unlinking_root_average_eq q (by decide) (by norm_num [μ]) isPrimitiveRoot_neg_one_rat
  refine ⟨hq, by decide, isPrimitiveRoot_neg_one_rat, fun heq ↦ ?_, hrep⟩
  have hc := congrArg (PowerSeries.coeff 2) (hrep.symm.trans heq)
  rw [PowerSeries.coeff_subst_X_pow (by decide : μ ≠ 0),
    PowerSeries.coeff_subst_X_pow (by decide : μ ≠ 0)] at hc
  simp only [μ, dvd_refl, ↓reduceIte, Nat.div_self zero_lt_two, Algebra.algebraMap_self,
    RingHom.id_apply, coeff_unlinkingPhiSeries, phiPrinted, PowerSeries.coeff_mk, mul_one] at hc
  rw [qPochhammer_succ_right, qPochhammer_one] at hc; norm_num [q] at hc

/-- Counterexample for the symmetrized `X'_i` truncation and `q^{μ_i}` curve prefactor: on
`C = !![0, 1; 1, 0]` at `q = 2 ∈ ℚˣ`, truncating `ŷ_j` in `X'_i` to `j ≥ i` fails
`[X'_0, X'_1] = 0` (unlike `commute_XPrimeOp`), and on `C = !![1]` (`μ_0 = 1`),
`1 - ŷ_0^{μ_0} - X'_0` fails to annihilate `P_Q` without `q^{μ_0}` (`unrefinedCurveOp`). -/
theorem errata_sec4_2_symmetrized_op_and_curve_prefactor :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    let Q₂ := GeneralizedQuiver.ofMatrix (Matrix.of ![![0, 1], ![1, 0]])
    let XPrimeTrunc (i : Fin 2) : Module.End ℚ (MvPowerSeries (Fin 2) ℚ) :=
      ((-1 : ℚ) ^ Q₂.diagWeight i * ((q ^ (Q₂.quadWeight i i - (Q₂.mult i : ℤ)) : ℚˣ) : ℚ)) •
        (xOp i * yZPowOp q i (Q₂.quadWeight i i) *
          (((List.finRange 2).filter (i ≤ ·)).map fun j ↦ yZPowOp q j (Q₂.quadWeight i j)).prod)
    let Q₁ := GeneralizedQuiver.ofMatrix (Matrix.of ![![(1 : ℤ)]])
    IsQGeneric q ∧ Q₂.IsSymmetric ∧ Q₁.IsSymmetric ∧
      XPrimeTrunc 0 * XPrimeTrunc 1 ≠ XPrimeTrunc 1 * XPrimeTrunc 0 ∧
      Commute (XPrimeOp Q₂ q 0) (XPrimeOp Q₂ q 1) ∧
      (1 - yOp q 0 ^ (Q₁.mult 0 : ℕ) - XPrimeOp Q₁ q 0 :
        Module.End ℚ (MvPowerSeries (Fin 1) ℚ)) (Q₁.partitionFunction q) ≠ 0 ∧
      unrefinedCurveOp Q₁ q 0 (Q₁.partitionFunction q) = 0 := by
  intro q Q₂ XPrimeTrunc Q₁; have hq : IsQGeneric q := rat_q2_t3_isQTGeneric.isQGeneric
  have hSym₂ : Q₂.IsSymmetric := (GeneralizedQuiver.isSymmetric_iff_arrows_isSymm _).mpr
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Q₂])
  have hSym₁ : Q₁.IsSymmetric := (GeneralizedQuiver.isSymmetric_iff_arrows_isSymm _).mpr
    (by ext i j; fin_cases i; fin_cases j; rfl)
  refine ⟨hq, hSym₂, hSym₁, fun hcomm ↦ ?_, commute_XPrimeOp hSym₂ q 0 1, fun hzero ↦ ?_,
    unrefinedCurveOp_apply_partitionFunction hSym₁ hq 0⟩
  · have hT0 : XPrimeTrunc 0 = ((q ^ (-1 : ℤ) : ℚˣ) : ℚ) • (xOp 0 * yZPowOp q 1 1) := by
      dsimp only [XPrimeTrunc, Q₂]
      rw [show (List.finRange 2).filter ((0 : Fin 2) ≤ ·) = [0, 1] by decide]
      simp [GeneralizedQuiver.quadWeight_of_isStandard (GeneralizedQuiver.isStandard_ofMatrix _)]
    have hT1 : XPrimeTrunc 1 = ((q ^ (-1 : ℤ) : ℚˣ) : ℚ) • xOp 1 := by
      dsimp only [XPrimeTrunc, Q₂]
      rw [show (List.finRange 2).filter ((1 : Fin 2) ≤ ·) = [1] by decide]
      simp [GeneralizedQuiver.quadWeight_of_isStandard (GeneralizedQuiver.isStandard_ofMatrix _)]
    let d11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hc := congrArg (fun T : Module.End ℚ (MvPowerSeries (Fin 2) ℚ) ↦ coeff d11 (T 1)) hcomm
    rw [hT0, hT1] at hc
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, coeff_smul, coeff_xOp, coeff_yZPowOp, d11,
      show Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single 0 1 + Finsupp.single 1 1 by simp,
      show Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 0 1 + Finsupp.single 1 1 by simp,
      add_tsub_cancel_left, add_tsub_cancel_right, le_refl, tsub_self, ↓reduceIte,
      Finsupp.single_eq_same, coeff_one] at hc; norm_num [q] at hc
  · have hrep := unrefinedCurveOp_apply_partitionFunction hSym₁ hq 0
    have hdiff := congrArg (coeff (Finsupp.single 0 1)) (sub_eq_zero.mpr (hzero.trans hrep.symm))
    rw [unrefinedCurveOp_def, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      LinearMap.sub_apply, sub_sub_sub_cancel_left, map_sub, LinearMap.smul_apply, coeff_smul,
      XPrimeOp_def, show List.finRange 1 = [0] by decide] at hdiff
    simp only [Q₁, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      GeneralizedQuiver.diagWeight_ofMatrix, GeneralizedQuiver.ofMatrix_mult,
      GeneralizedQuiver.quadWeight_of_isStandard (GeneralizedQuiver.isStandard_ofMatrix _),
      GeneralizedQuiver.ofMatrix_arrows, Matrix.of_apply, Matrix.cons_val_fin_one, PNat.val_ofNat,
      Nat.cast_one, sub_self, zpow_zero, zpow_one, Units.val_one, LinearMap.smul_apply,
      mul_apply_eq_comp, coeff_smul, coeff_xOp, le_refl, ↓reduceIte, tsub_self, coeff_yZPowOp,
      Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero,
      GeneralizedQuiver.coeff_partitionFunction, GeneralizedQuiver.unrefinedCoeff_zero,
      map_zero] at hdiff; norm_num [q] at hdiff

/-- Counterexample for the filtered `μ_i ≥ 1` recursion: on `twiceAroundQuiver` (`m = 1`, `μ_0 = 2`,
`n_max = 2`) at `q = 2 ∈ ℚˣ` (`IsQGeneric q`), the `(q^2; q^2)_1` term `-1/3` differs from
`coeff_1 P_Q = -1/15`, the filtration sum with `q^{2 n_max} Z^{(n_max)}` fails
`ZFiltered_telescoping_sum`, and neither `(1 - q^4 Z^{(2)})(1 - Z^{(1)}) P_Q` nor
`(1 - q^2 Z^{(2)})(1 - Z^{(1)}) P_Q` equals `ŷ P_Q`, while `unrefinedCurveOp` annihilates `P_Q`. -/
theorem errata_sec4_3_2_filtered_toric_brane_curve :
    let q : ℚˣ := Units.mk0 2 (by norm_num); let Q := twiceAroundQuiver
    let d₁ : Fin 1 →₀ ℕ := Finsupp.single 0 1
    Q.IsSymmetric ∧ IsQGeneric q ∧
      coeff d₁ ((qPochhammer ((q : ℚ) ^ 2) ((q : ℚ) ^ 2) 1)⁻¹ • tildePrSeries Q q 1) ≠
        coeff d₁ (Q.partitionFunction q) ∧
      ZFiltered Q q 0 + ((q : ℚ) ^ 2 - 1) • ZFiltered Q q 1 +
          (((q : ℚ) ^ 2 - 1) * (q : ℚ) ^ (2 * 2)) • ZFiltered Q q 2 ≠
        ((q : ℚ) ^ (2 * (Q.mult 0 : ℕ))) • ZOp Q q 0 ∧
      yTotalOp Q q (Q.partitionFunction q) ≠
        ((1 - ((q : ℚ) ^ (2 * 2)) • ZFiltered Q q 2) * (1 - ZFiltered Q q 1))
          (Q.partitionFunction q) ∧
      yTotalOp Q q (Q.partitionFunction q) ≠
        ((1 - ((q : ℚ) ^ 2) • ZFiltered Q q 2) * (1 - ZFiltered Q q 1)) (Q.partitionFunction q) ∧
      unrefinedCurveOp Q q 0 (Q.partitionFunction q) = 0 := by
  intro q Q d₁; have hq : IsQGeneric q := rat_q2_t3_isQTGeneric.isQGeneric
  have hSym := twiceAroundQuiver_isSymmetric; have hZ0 := ZOp_twiceAroundQuiver q
  have hZF0 : ZFiltered Q q 0 = xOp 0 := by
    rw [ZFiltered_zero_eq_ZTotal, ZTotal_def, Fin.sum_univ_one, hZ0]
  have hZF1 : ZFiltered Q q 1 = xOp 0 := by rw [← ZFiltered_zero_eq_one, hZF0]
  have hZF2 : ZFiltered Q q 2 = xOp 0 := by
    rw [ZFiltered_def, show Finset.univ.filter (fun i : Fin 1 ↦ 2 ≤ (Q.mult i : ℕ)) = Finset.univ
      by ext i; simp [Q], Fin.sum_univ_one, hZ0]
  have hP1 : coeff d₁ (Q.partitionFunction q) = -1 / 15 := by
    rw [GeneralizedQuiver.coeff_partitionFunction, GeneralizedQuiver.unrefinedCoeff_def,
      GeneralizedQuiver.diagExp_single, GeneralizedQuiver.quadExp_single, Fin.prod_univ_one]
    simp only [Q, d₁, GeneralizedQuiver.diagWeight_def, twiceAroundQuiver_arrows,
      GeneralizedQuiver.quadWeight_diag, twiceAroundQuiver_mult, Finsupp.single_eq_same,
      PNat.val_ofNat, qPochhammer_one]; norm_num [q]
  have hP0 : coeff 0 (Q.partitionFunction q) = 1 := Q.constantCoeff_partitionFunction q
  have hcur (c : ℚ) (hc0 : c ≠ 0) : yTotalOp Q q (Q.partitionFunction q) ≠
      ((1 - c • ZFiltered Q q 2) * (1 - ZFiltered Q q 1)) (Q.partitionFunction q) := fun heq ↦ by
    have hc := congrArg (coeff d₁) heq
    rw [hZF1, hZF2, coeff_yTotalOp, Fin.sum_univ_one, coeff_single_one_curve_rhs, hP1, hP0] at hc
    simp only [Q, d₁, twiceAroundQuiver_mult, PNat.val_ofNat, Finsupp.single_eq_same] at hc
    norm_num [q] at hc; exact hc0 (by linarith)
  refine ⟨hSym, hq, ?_, fun htel ↦ ?_, hcur _ (by norm_num [q]), hcur _ (by norm_num [q]),
    unrefinedCurveOp_apply_partitionFunction hSym hq 0⟩
  · rw [coeff_smul, tildePrSeries_def, pow_one, ZTotal_def, Fin.sum_univ_one, hZ0, coeff_xOp, hP1]
    simp only [d₁, le_refl, ↓reduceIte, tsub_self, coeff_one, qPochhammer_one]; norm_num [q]
  · have hc := congrArg (fun T : Module.End ℚ (MvPowerSeries (Fin 1) ℚ) ↦ coeff d₁ (T 1)) htel
    rw [hZF0, hZF1, hZF2, hZ0] at hc
    simp only [Q, d₁, twiceAroundQuiver_mult, PNat.val_ofNat, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, coeff_smul, coeff_xOp, le_refl, ↓reduceIte, tsub_self,
      coeff_one] at hc; norm_num [q] at hc

/-- Counterexample for the extra-node `q`-exponent in trefoil unlinking: at `x = 1`, `a = 1 ∈ ℚˣ`,
`q = 2 ∈ ℚˣ`, and `t = 3 ∈ ℚˣ` (`IsQTGeneric q t`), `x_* = a^2 q^{-3} (-t) = -3/8` gives
`q^{-1} x_2 x_* = -27/16 ≠ -27/8 = x_3` (`dNPairVar x_2 a q 1 t`), whereas
`x_* = a^2 q^{-2} (-t) = -3/4` matches `x_3` identically (`trefoil_unlinking_coeff_eq`). -/
theorem errata_sec5_1_1_trefoil_extra_node_q_power :
    let q : ℚˣ := Units.mk0 2 (by norm_num); let t : ℚˣ := Units.mk0 3 (by norm_num)
    let a : ℚˣ := 1; let x : ℚ := 1; let x₂ : ℚ := x * (a : ℚ) ^ 2 * (-(t : ℚ)) ^ 2
    let x₃ : ℚ := dNPairVar x₂ a q 1 (t : ℚ)
    let xStarPrinted : ℚ := (a : ℚ) ^ 2 * ((q⁻¹ : ℚˣ) : ℚ) ^ 3 * (-(t : ℚ))
    let xStarRepaired : ℚ := (a : ℚ) ^ 2 * ((q⁻¹ : ℚˣ) : ℚ) ^ 2 * (-(t : ℚ))
    IsQTGeneric q t ∧ x₃ = x * (a : ℚ) ^ 4 * ((q⁻¹ : ℚˣ) : ℚ) ^ 3 * (-(t : ℚ)) ^ 3 ∧
      ((q⁻¹ : ℚˣ) : ℚ) * x₂ * xStarPrinted ≠ x₃ ∧
      ((q⁻¹ : ℚˣ) : ℚ) * x₂ * xStarRepaired = x₃ := by
  intro q t a x x₂ x₃ xStarPrinted xStarRepaired; refine ⟨rat_q2_t3_isQTGeneric, ?_, ?_, ?_⟩
  · dsimp only [x₃, x₂]; rw [dNPairVar_one]; ring
  · dsimp only [x₃, x₂, xStarPrinted]; rw [dNPairVar_one]; norm_num [q, t, a, x]
  · dsimp only [x₃, x₂, xStarRepaired]; rw [dNPairVar_one]; ring

/-- Counterexample for the spectral sequence `n`-shift and multi-step powers on the trefoil quiver
`Q` (`m = 3`) at `q = 2 ∈ ℚˣ`: (1) mapping `w = ![2, 1]` (`Z_3 Z_2`, `d = ![0, 1, 1]`, `n = 1`) to
`w' = ![1, 1]` (`Z_2 Z_2`, `n' = 0`) shifts `n` to `n - d_1 = 0 ≠ n - 2 d_1 = -1`;
(2) `tildePrSeries Q q 2` requires `Z_{sl_1}^2` rather than `Z_{sl_1}`; and (3) at `r = l = 2` the
spectator term is `Z_1^2 P_0` rather than `Z_1 P_0`. -/
theorem errata_sec5_3_spectral_shift_and_multistep :
    let q : ℚˣ := Units.mk0 2 (by norm_num); let Q := GeneralizedQuiver.ofMatrix trefoilQuiverMatrix
    let w : Fin 2 → Fin 3 := ![2, 1]; let w' : Fin 2 → Fin 3 := ![1, 1]
    let d : Fin 3 → ℕ := ![0, 1, 1]; let d' : Fin 3 → ℕ := ![0, 2, 0]
    let Z₁ := ZOp Q q 0; let Zsl1 := ZTotal Q q - Z₁
    ZOp Q q (w 0) * ZOp Q q (w 1) =
        ((q : ℚ) ^ (2 * wordInvCount w)) • orderedMonomial (ZOp Q q) d ∧
      ZOp Q q (w' 0) * ZOp Q q (w' 1) =
        ((q : ℚ) ^ (2 * wordInvCount w')) • orderedMonomial (ZOp Q q) d' ∧
      (wordInvCount w' : ℤ) = (wordInvCount w : ℤ) - (d 1 : ℤ) ∧
      (wordInvCount w' : ℤ) ≠ (wordInvCount w : ℤ) - 2 * (d 1 : ℤ) ∧
      tildePrSeries Q q 2 ≠ (Z₁ ^ 2 + Z₁ * Zsl1 + Zsl1 * Z₁ + Zsl1) (tildePrSeries Q q 0) ∧
      tildePrSeries Q q 2 = (Z₁ ^ 2 + Z₁ * Zsl1 + Zsl1 * Z₁ + Zsl1 ^ 2) (tildePrSeries Q q 0) ∧
      (Z₁ ^ 2) (tildePrSeries Q q 0) ≠ Z₁ (tildePrSeries Q q 0) := by
  intro q Q w w' d d' Z₁ Zsl1
  have hSym : Q.IsSymmetric := by
    rw [GeneralizedQuiver.isSymmetric_iff_arrows_isSymm, GeneralizedQuiver.ofMatrix_arrows,
      ← prequiverExpand_trefoil]; exact prequiverExpand_isSymm trefoilPrequiver_isSymm
  have hw_inv : wordInvCount w = 1 := by rw [wordInvCount_def]; decide
  have hw'_inv : wordInvCount w' = 0 := by rw [wordInvCount_def]; decide
  have hrep2 : tildePrSeries Q q 2 =
      (Z₁ ^ 2 + Z₁ * Zsl1 + Zsl1 * Z₁ + Zsl1 ^ 2) (tildePrSeries Q q 0) := by
    rw [tildePrSeries_def, tildePrSeries_zero, show ZTotal Q q = Z₁ + Zsl1 by
      dsimp only [Z₁, Zsl1]; abel, sq, add_mul, mul_add, mul_add, ← sq, ← sq]; congr 1; abel
  refine ⟨?_, ?_, by simp [hw_inv, hw'_inv, d], by simp [hw_inv, hw'_inv, d], fun hbad ↦ ?_,
    hrep2, fun hl ↦ ?_⟩
  · rw [hw_inv, orderedMonomial_def, show List.finRange 3 = [0, 1, 2] by decide]
    simp [w, d, ZOp_mul_ZOp_of_lt hSym q (by decide : (1 : Fin 3) < 2)]
  · rw [hw'_inv, orderedMonomial_def, show List.finRange 3 = [0, 1, 2] by decide]; simp [w', d', sq]
  · have heq := hrep2.symm.trans hbad; simp only [LinearMap.add_apply] at heq
    have hdiff : (Zsl1 ^ 2 - Zsl1) (monomial 0 (1 : ℚ)) = 0 := by
      rw [show monomial 0 (1 : ℚ) = tildePrSeries Q q 0 by rw [tildePrSeries_zero]; rfl,
        LinearMap.sub_apply]; exact sub_eq_zero.mpr (add_left_cancel heq)
    have hZsl1 : Zsl1 = ZOp Q q 1 + ZOp Q q 2 := by
      dsimp only [Zsl1]; rw [ZTotal_def, Fin.sum_univ_three]; abel
    have hc := congrArg (coeff (Finsupp.single 1 1)) hdiff
    rw [hZsl1, sq, LinearMap.sub_apply, mul_apply_eq_comp] at hc
    simp only [LinearMap.add_apply, map_add, map_sub, ZOp_monomial, zero_add, coeff_monomial,
      map_zero] at hc
    have hne (i j : Fin 3) : Finsupp.single i 1 + Finsupp.single j 1 ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun u : Fin 3 →₀ ℕ ↦ ∑ k, u k) h
      simp [Finsupp.add_apply, Finset.sum_add_distrib] at this
    have hne2 : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 1 1 :=
      fun h ↦ by have := congrArg (fun u : Fin 3 →₀ ℕ ↦ u 2) h; simp at this
    simp only [(hne 1 1).symm, (hne 1 2).symm, (hne 2 1).symm, (hne 2 2).symm, hne2.symm,
      ↓reduceIte, Q, GeneralizedQuiver.ofMatrix_arrows, trefoilQuiverMatrix_def, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
      mul_zero, Finset.sum_const_zero, zpow_zero, Units.val_one] at hc; norm_num [q] at hc
  · rw [tildePrSeries_zero, show (1 : MvPowerSeries (Fin 3) ℚ) = monomial 0 1 from rfl, sq,
      mul_apply_eq_comp] at hl
    have hc := congrArg (coeff (Finsupp.single 0 1)) hl
    simp only [Z₁, ZOp_monomial, zero_add, coeff_monomial] at hc
    have hne00 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 0 1 ≠ Finsupp.single 0 1 :=
      fun h ↦ by have := congrArg (fun u : Fin 3 →₀ ℕ ↦ u 0) h; simp at this
    simp [hne00.symm, Q, trefoilQuiverMatrix_def] at hc

/-- Counterexample for the `ℝℙ¹ ⊂ ℝℙ³` augmentation curve asymptotics: for
`1 - y + a^2 x^2 y - x^2 + γ = 0` at `a = 2 ∈ ℚˣ` and `γ = 1`, (1) at `x = 0` the value `y = γ = 1`
does not solve the curve, whose unique `x = 0` root is `y = 1 + γ = 2`; and (2) at
`x = ± a^{-2} = ± 1/4` the `y`-coefficient `a^2 x^2 - 1 = -3/4` is nonzero with finite solution
`y = 31/12`, whereas the vertical asymptotes `a^2 x^2 - 1 = 0` (empty fiber) sit at
`x = ± a^{-1} = ± 1/2`. -/
theorem errata_sec6_1_rp1_curve_asymptotics :
    let a : ℚˣ := Units.mk0 2 (by norm_num); let γ : ℚ := 1
    rp1AugCurve (a : ℚ) 0 γ γ ≠ 0 ∧ (∀ y : ℚ, rp1AugCurve (a : ℚ) 0 y γ = 0 ↔ y = 1 + γ) ∧
      ((a : ℚ) ^ 2 * (((a : ℚ) ^ 2)⁻¹) ^ 2 - 1 ≠ 0 ∧
        rp1AugCurve (a : ℚ) (((a : ℚ) ^ 2)⁻¹) (31 / 12) γ = 0) ∧
      (∀ x : ℚ, (a : ℚ) ^ 2 * x ^ 2 - 1 = 0 ↔ x = (a : ℚ)⁻¹ ∨ x = -(a : ℚ)⁻¹) ∧
      (∀ y : ℚ, rp1AugCurve (a : ℚ) ((a : ℚ)⁻¹) y γ ≠ 0 ∧
        rp1AugCurve (a : ℚ) (-(a : ℚ)⁻¹) y γ ≠ 0) := by
  intro a γ; refine ⟨by norm_num [rp1AugCurve_def, a, γ], fun y ↦ ?_,
    ⟨by norm_num [a, Units.val_mk0], by simp only [rp1AugCurve_def, a, γ, Units.val_mk0]; norm_num⟩,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [rp1AugCurve_def, a, γ, Units.val_mk0]; constructor <;> intro h <;> linarith
  · simp only [a, Units.val_mk0]; constructor
    · intro h; rcases mul_eq_zero.mp (show (x - 2⁻¹) * (x + 2⁻¹) = 0 by linarith) with h1 | h2 <;>
        [left; right] <;> linarith
    · rintro (rfl | rfl) <;> norm_num
  · simp only [rp1AugCurve_def, a, γ, Units.val_mk0]; constructor <;> intro h <;> linarith

/-- Counterexample for the `ŷ`-disk conjugation order on `twiceAroundQuiver`: at `q = 2, t = 3`,
`refinedPsiTermPow` (`diskConjInvOp * psiTermPow * diskConjOp`) recovers the refined coefficient,
whereas `diskConjOp * psiTermPow * diskConjInvOp` produces the reciprocal ratio and fails for both
`XOp` and `XPrimeOp`. -/
theorem errata_sec4_1_2_disk_conjugation_order :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    let t : ℚˣ := Units.mk0 3 (by norm_num)
    let d : Fin 1 →₀ ℕ := Finsupp.single 0 1
    IsQTGeneric q t ∧
      coeff d (normalOrder (refinedPsiTermPow twiceAroundQuiver q t
        (XOp twiceAroundQuiver q) d)) = twiceAroundQuiver.refinedCoeff q t d ∧
      coeff d (normalOrder (diskConjOp twiceAroundQuiver q t *
        psiTermPow twiceAroundQuiver q (XOp twiceAroundQuiver q) d *
        diskConjInvOp twiceAroundQuiver q t)) ≠ twiceAroundQuiver.refinedCoeff q t d ∧
      coeff d (normalOrder (diskConjOp twiceAroundQuiver q t *
        psiTermPow twiceAroundQuiver q (XPrimeOp twiceAroundQuiver q) d *
        diskConjInvOp twiceAroundQuiver q t)) ≠ twiceAroundQuiver.refinedCoeff q t d :=
  twiceAroundQuiver_swapped_diskConj_ne_rat

end Papers.arxiv_2108_12645
