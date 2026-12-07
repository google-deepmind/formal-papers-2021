module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, "Fourier majorants
   that match norms", arXiv:2105.11642, https://arxiv.org/abs/2105.11642. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Majorant

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import PaperLib.Analysis.Fourier.MajorantLower

/-!
# Duality Conjugation, Positive-Definite $L^{2j}$ Cones, and Linearized Functional $\Phi_f$

This module formalizes the functional-analytic and Fourier-analytic setup of Sections 1–3 of
John J. F. Fournier, *Fourier majorants that match norms* (`arXiv:2105.11642`):

1. **Special conjugate exponents** $p = \frac{2j}{2j - 1}$ and $p' = 2j$ ($j \ge 1$) on
   `AddCircle T` (`[Fact (0 < T)]`, with `T = 2 * Real.pi` corresponding to $[-\pi, \pi)$).
2. **Linearized upper majorant bound** (Eq. (2.2), `main.tex:403`): for $f \in L^p(\mathbb{T}_T)$
   and $G \in L^{2j}(\mathbb{T}_T)$ with $\widehat{G} \ge 0$,
   $\sum_{n \in \mathbb{Z}} |\widehat{f}(n)|\widehat{G}(n) \le \|f\|_{L^p}\,\|G\|_{L^{2j}}$.
3. **Duality conjugation correspondence** between $L^p(\mathbb{T}_T)$ and $L^{2j}(\mathbb{T}_T)$:
   $g = |f|^{1/(2j-1)}\mathrm{sgn}(f)$ and $f = (g\overline{g})^{j-1}g$ with
   $\|f\|_{L^{2j/(2j-1)}} = \|g\|_{L^{2j}}^{2j-1}$.
4. **Positive-definite cones and functional $\Phi_f$**: $PD^{2j}$, $PD_f^{2j}$, $PD^{2j}_{(g,f)}$,
   and $\Phi_f(G) = \sum_{n \in \mathbb{Z}} |\widehat{f}(n)|\widehat{G}(n)$, together with
   convexity, closedness, boundedness, and continuity of $\Phi_f$ on $PD^{2j}$.

## Main declarations

* `Papers.arxiv_2105_11642.specialExponent`, `Papers.arxiv_2105_11642.dualEvenExponent`,
  `Papers.arxiv_2105_11642.holderConjugate_specialExponent`: conjugate pair $(2j/(2j-1), 2j)$.
* `Papers.arxiv_2105_11642.summable_norm_fourierCoeff_mul_re`,
  `Papers.arxiv_2105_11642.tsum_norm_fourierCoeff_mul_re_le`: linearized upper bound.
* `Papers.arxiv_2105_11642.complexSign`, `Papers.arxiv_2105_11642.primalPower`,
  `Papers.arxiv_2105_11642.dualConjugate`, `Papers.arxiv_2105_11642.eLpNorm_primalPower`:
  duality conjugation maps and norm identity.
* `Papers.arxiv_2105_11642.IsPosDefLp`, `Papers.arxiv_2105_11642.posDefSet`,
  `Papers.arxiv_2105_11642.posDefSuppSet`, `Papers.arxiv_2105_11642.dualConstraintSet`,
  `Papers.arxiv_2105_11642.phiFunctional`, `Papers.arxiv_2105_11642.continuousOn_phiFunctional`:
  positive-definite subsets in $L^{2j}(\mathbb{T}_T)$ and continuity of $\Phi_f$.

## Source correspondence

* `main.tex`: Eq. (2.2) (`main.tex:403`), definitions of $PD^{2j}$, $PD_f^{2j}$,
  $PD^{2j}_{(g,f)}$, and $\Phi_f$.

## Formalization Notes

None.
-/

public section

open AddCircle Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Finset NNReal

namespace Papers.arxiv_2105_11642

/-! ### 1. Conjugate Exponents $p = 2j/(2j-1)$ and $p' = 2j$ -/

section Exponents

/-- The dual even exponent $p' = 2j$ in `ℝ≥0∞`. -/
def dualEvenExponent (j : ℕ) : ℝ≥0∞ :=
  ((2 * j : ℕ) : ℝ≥0∞)

theorem dualEvenExponent_def (j : ℕ) : dualEvenExponent j = ((2 * j : ℕ) : ℝ≥0∞) := by rfl

/-- The special exponent $p = \frac{2j}{2j - 1}$ in `ℝ≥0∞`. -/
noncomputable def specialExponent (j : ℕ) : ℝ≥0∞ :=
  ((2 * j : ℕ) : ℝ≥0∞) / ((2 * j - 1 : ℕ) : ℝ≥0∞)

theorem specialExponent_def (j : ℕ) :
    specialExponent j = ((2 * j : ℕ) : ℝ≥0∞) / ((2 * j - 1 : ℕ) : ℝ≥0∞) := by rfl

@[simp] theorem dualEvenExponent_one : dualEvenExponent 1 = 2 := by
  simp [dualEvenExponent]

@[simp] theorem specialExponent_one : specialExponent 1 = 2 := by
  simp [specialExponent]

theorem dualEvenExponent_ne_zero {j : ℕ} (hj : 1 ≤ j) : dualEvenExponent j ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)

theorem dualEvenExponent_ne_top (j : ℕ) : dualEvenExponent j ≠ ∞ :=
  ENNReal.natCast_ne_top _

theorem two_le_dualEvenExponent_toReal {j : ℕ} (hj : 1 ≤ j) :
    2 ≤ (dualEvenExponent j).toReal := by
  simp only [dualEvenExponent, ENNReal.toReal_natCast]
  exact_mod_cast (show 2 ≤ 2 * j by omega)

theorem specialExponent_ne_zero {j : ℕ} (hj : 1 ≤ j) : specialExponent j ≠ 0 := by
  unfold specialExponent
  exact ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (by omega), ENNReal.natCast_ne_top _⟩

theorem specialExponent_ne_top {j : ℕ} (hj : 1 ≤ j) : specialExponent j ≠ ∞ := by
  unfold specialExponent
  exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (by omega))

theorem one_le_specialExponent {j : ℕ} (hj : 1 ≤ j) : 1 ≤ specialExponent j := by
  unfold specialExponent
  rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast (show 2 * j - 1 ≤ 2 * j by omega)

theorem one_lt_specialExponent {j : ℕ} (hj : 2 ≤ j) : 1 < specialExponent j := by
  unfold specialExponent
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast (show 2 * j - 1 < 2 * j by omega)

theorem specialExponent_toReal {j : ℕ} (hj : 1 ≤ j) :
    (specialExponent j).toReal = (2 * (j : ℝ)) / (2 * (j : ℝ) - 1) := by
  unfold specialExponent
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_sub (by omega : 1 ≤ 2 * j)]
  push_cast; ring

/-- Hölder conjugacy of $p = \frac{2j}{2j - 1}$ and $p' = 2j$ for every $j \ge 1$. -/
theorem holderConjugate_specialExponent {j : ℕ} (hj : 1 ≤ j) :
    (specialExponent j).HolderConjugate (dualEvenExponent j) := by
  rw [ENNReal.holderConjugate_iff]
  have hp_pos : 0 < (specialExponent j).toReal :=
    ENNReal.toReal_pos (specialExponent_ne_zero hj) (specialExponent_ne_top hj)
  have hq_pos : 0 < (dualEvenExponent j).toReal :=
    ENNReal.toReal_pos (dualEvenExponent_ne_zero hj) (dualEvenExponent_ne_top j)
  rw [← ENNReal.ofReal_toReal (specialExponent_ne_top hj),
    ← ENNReal.ofReal_toReal (dualEvenExponent_ne_top j),
    ← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le),
    ← ENNReal.ofReal_one]
  congr 1
  rw [specialExponent_toReal hj]
  have hq_real : (dualEvenExponent j).toReal = 2 * (j : ℝ) := by
    unfold dualEvenExponent
    rw [ENNReal.toReal_natCast]
    push_cast; ring
  rw [hq_real]
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  field_simp [hj_pos.ne']
  ring

theorem conjExponent_specialExponent {j : ℕ} (hj : 1 ≤ j) :
    (specialExponent j).conjExponent = dualEvenExponent j := by
  have hj_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    linarith
  have hp_gt1 : 1 < specialExponent j := by
    unfold specialExponent
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast (show 2 * j - 1 < 2 * j by omega)
  have hsub_ne : specialExponent j - 1 ≠ 0 := (tsub_pos_iff_lt.mpr hp_gt1).ne'
  have hq_ne_top : (specialExponent j).conjExponent ≠ ∞ := by
    change 1 + (specialExponent j - 1)⁻¹ ≠ ∞
    rw [ne_eq, ENNReal.add_eq_top]
    push Not
    exact ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hsub_ne⟩
  rw [← ENNReal.ofReal_toReal hq_ne_top, ← ENNReal.ofReal_toReal (dualEvenExponent_ne_top j)]
  congr 1
  have hq_real : (specialExponent j).conjExponent.toReal =
      1 + ((specialExponent j).toReal - 1)⁻¹ := by
    change (1 + (specialExponent j - 1)⁻¹).toReal = 1 + ((specialExponent j).toReal - 1)⁻¹
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hsub_ne),
      ENNReal.toReal_one, ENNReal.toReal_inv,
      ENNReal.toReal_sub_of_le (one_le_specialExponent hj) (specialExponent_ne_top hj),
      ENNReal.toReal_one]
  rw [hq_real, specialExponent_toReal hj]
  unfold dualEvenExponent
  rw [ENNReal.toReal_natCast]
  push_cast
  field_simp [hj_pos.ne']
  ring

theorem conjExponent_dualEvenExponent {j : ℕ} (hj : 1 ≤ j) :
    (dualEvenExponent j).conjExponent = specialExponent j := by
  have hj_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    linarith
  have h2j_gt1 : (1 : ℝ≥0∞) < dualEvenExponent j := by
    unfold dualEvenExponent; exact_mod_cast (show 1 < 2 * j by omega)
  have hsub_ne : dualEvenExponent j - 1 ≠ 0 := (tsub_pos_iff_lt.mpr h2j_gt1).ne'
  have hq_ne_top : (dualEvenExponent j).conjExponent ≠ ∞ := by
    change 1 + (dualEvenExponent j - 1)⁻¹ ≠ ∞
    rw [ne_eq, ENNReal.add_eq_top]
    push Not
    exact ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hsub_ne⟩
  rw [← ENNReal.ofReal_toReal hq_ne_top, ← ENNReal.ofReal_toReal (specialExponent_ne_top hj)]
  congr 1
  have hq_real : (dualEvenExponent j).conjExponent.toReal =
      1 + ((dualEvenExponent j).toReal - 1)⁻¹ := by
    change (1 + (dualEvenExponent j - 1)⁻¹).toReal = 1 + ((dualEvenExponent j).toReal - 1)⁻¹
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hsub_ne),
      ENNReal.toReal_one, ENNReal.toReal_inv,
      ENNReal.toReal_sub_of_le h2j_gt1.le (dualEvenExponent_ne_top j),
      ENNReal.toReal_one]
  rw [hq_real, specialExponent_toReal hj]
  unfold dualEvenExponent
  rw [ENNReal.toReal_natCast]
  push_cast
  field_simp [hj_pos.ne']
  ring

end Exponents

/-! ### 2. Linearized Upper Majorant Inequality (Eq. (2.2), `main.tex:403`) -/

section LinearizedUpper

variable {T : ℝ} [Fact (0 < T)]

private noncomputable def phaseNormalize (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / ((‖z‖ : ℝ) : ℂ)

private lemma norm_phaseNormalize (z : ℂ) : ‖phaseNormalize z‖ = 1 := by
  unfold phaseNormalize
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

private lemma mul_conj_phaseNormalize (z : ℂ) :
    z * starRingEnd ℂ (phaseNormalize z) = ((‖z‖ : ℝ) : ℂ) := by
  unfold phaseNormalize
  split_ifs with hz
  · simp [hz]
  · rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

/-- **Linearized Upper Majorant Bound (Eq. (2.2), `main.tex:403`)**: when $p = 2j / (2j - 1)$
($j \ge 1$), $f \in L^p(\mathbb{T}_T)$, and $G \in L^{2j}(\mathbb{T}_T)$ has nonnegative real
Fourier coefficients, the series
$\sum_{n \in \mathbb{Z}} |\widehat{f}(n)|\,\mathrm{Re}\,\widehat{G}(n)$ is summable and bounded by
$\|f\|_{L^p}\,\|G\|_{L^{2j}}$. -/
theorem summable_and_tsum_norm_fourierCoeff_mul_re_le {j : ℕ} (hj : 1 ≤ j)
    {f G : AddCircle T → ℂ} (hf : MemLp f (specialExponent j) haarAddCircle)
    (hG : MemLp G (dualEvenExponent j) haarAddCircle) (hG_pd : IsFourierMajorant G G) :
    (Summable fun n : ℤ ↦ ‖fourierCoeff f n‖ * (fourierCoeff G n).re) ∧
      ∑' n : ℤ, ‖fourierCoeff f n‖ * (fourierCoeff G n).re ≤
        (eLpNorm f (specialExponent j) haarAddCircle).toReal *
          (eLpNorm G (dualEvenExponent j) haarAddCircle).toReal := by
  let M : ℝ := (eLpNorm f (specialExponent j) haarAddCircle).toReal *
    (eLpNorm G (dualEvenExponent j) haarAddCircle).toReal
  have hfin_bound : ∀ S : Finset ℤ,
      ∑ n ∈ S, ‖fourierCoeff f n‖ * (fourierCoeff G n).re ≤ M := by
    intro S
    let gS : AddCircle T → ℂ :=
      trigExpSum S fun n ↦
        phaseNormalize (fourierCoeff f n) * (((fourierCoeff G n).re : ℝ) : ℂ)
    have hmaj : IsFourierMajorant gS G := by
      rw [isFourierMajorant_iff]
      refine ⟨integrable_trigExpSum S _, hG_pd.integrable_left, fun n ↦ ?_⟩
      refine ⟨(hG_pd.im_fourierCoeff_eq_zero n), ?_⟩
      dsimp only [gS]
      rw [fourierCoeff_trigExpSum]
      split_ifs with hn
      · rw [norm_mul, norm_phaseNormalize, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (hG_pd.re_fourierCoeff_nonneg n)]
      · rw [norm_zero]
        exact hG_pd.re_fourierCoeff_nonneg n
    have hgS_mem : MemLp gS (dualEvenExponent j) haarAddCircle :=
      memLp_trigExpSum S _ _
    have hgS_conj_mem :
        MemLp (fun x ↦ starRingEnd ℂ (gS x)) (dualEvenExponent j) haarAddCircle := by
      have hm : AEStronglyMeasurable (fun x ↦ starRingEnd ℂ (gS x)) haarAddCircle :=
        Complex.conjCLE.continuous.comp_aestronglyMeasurable hgS_mem.aestronglyMeasurable
      rw [MemLp, eLpNorm_congr_norm_ae hm hgS_mem.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ RCLike.norm_conj _)]
      exact hgS_mem.eLpNorm_lt_top
    have hgS_norm : eLpNorm gS (dualEvenExponent j) haarAddCircle ≤
        eLpNorm G (dualEvenExponent j) haarAddCircle :=
      hmaj.eLpNorm_pow_two_mul_le hj hgS_mem hG
    have hsum_int : ((∑ n ∈ S, ‖fourierCoeff f n‖ * (fourierCoeff G n).re : ℝ) : ℂ) =
        ∫ x : AddCircle T, f x * starRingEnd ℂ (gS x) ∂haarAddCircle := by
      have hfun : (fun x : AddCircle T ↦ f x * starRingEnd ℂ (gS x)) =
          fun x : AddCircle T ↦ ∑ n ∈ S,
            starRingEnd ℂ (phaseNormalize (fourierCoeff f n)) *
              (((fourierCoeff G n).re : ℝ) : ℂ) * (fourier (-n) x * f x) := by
        ext x
        dsimp only [gS]
        simp only [trigExpSum_apply, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hsf : starRingEnd ℂ (fourier n x) = fourier (-n) x := by
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
          rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
          congr 1
          simp only [Int.cast_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
            map_intCast, Complex.conj_ofNat]
          ring
        rw [hsf]; ring
      rw [hfun, integral_finsetSum]
      · push_cast
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_const_mul]
        change ((‖fourierCoeff f n‖ : ℝ) : ℂ) * (((fourierCoeff G n).re : ℝ) : ℂ) =
          starRingEnd ℂ (phaseNormalize (fourierCoeff f n)) *
            (((fourierCoeff G n).re : ℝ) : ℂ) * fourierCoeff f n
        calc (((‖fourierCoeff f n‖ : ℝ) : ℂ) * (((fourierCoeff G n).re : ℝ) : ℂ))
            = (fourierCoeff f n * starRingEnd ℂ (phaseNormalize (fourierCoeff f n))) *
                (((fourierCoeff G n).re : ℝ) : ℂ) := by rw [mul_conj_phaseNormalize]
          _ = starRingEnd ℂ (phaseNormalize (fourierCoeff f n)) *
                (((fourierCoeff G n).re : ℝ) : ℂ) * fourierCoeff f n := by ring
      · intro n _
        exact ((hf.integrable (one_le_specialExponent hj)).bdd_mul
          (fourier (-n)).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [fourier_apply, Circle.norm_coe])).const_mul _
    have hre_eq : ∑ n ∈ S, ‖fourierCoeff f n‖ * (fourierCoeff G n).re =
        (∫ x : AddCircle T, f x * starRingEnd ℂ (gS x) ∂haarAddCircle).re := by
      have h := congrArg Complex.re hsum_int
      simpa using h
    rw [hre_eq]
    have : ENNReal.HolderConjugate (specialExponent j) (dualEvenExponent j) :=
      holderConjugate_specialExponent hj
    have hprod_mem : MemLp (fun x ↦ f x * starRingEnd ℂ (gS x)) 1 haarAddCircle :=
      hf.mul hgS_conj_mem
    have henorm : eLpNorm (fun x ↦ f x * starRingEnd ℂ (gS x)) 1 haarAddCircle ≤
        eLpNorm f (specialExponent j) haarAddCircle *
          eLpNorm (fun x ↦ starRingEnd ℂ (gS x)) (dualEvenExponent j) haarAddCircle :=
      eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hgS_conj_mem.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hprod_mem.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (memLp_one_iff_integrable.mp hprod_mem)] at henorm
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hgS_conj_mem.eLpNorm_lt_top.ne) henorm
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul,
      eLpNorm_congr_norm_ae hgS_conj_mem.aestronglyMeasurable hgS_mem.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ RCLike.norm_conj _)] at htoReal
    calc (∫ x : AddCircle T, f x * starRingEnd ℂ (gS x) ∂haarAddCircle).re
        ≤ ‖∫ x : AddCircle T, f x * starRingEnd ℂ (gS x) ∂haarAddCircle‖ := Complex.re_le_norm _
      _ ≤ ∫ x : AddCircle T, ‖f x * starRingEnd ℂ (gS x)‖ ∂haarAddCircle :=
          norm_integral_le_integral_norm _
      _ ≤ (eLpNorm f (specialExponent j) haarAddCircle).toReal *
            (eLpNorm gS (dualEvenExponent j) haarAddCircle).toReal := htoReal
      _ ≤ M :=
          mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono hG.eLpNorm_lt_top.ne hgS_norm) ENNReal.toReal_nonneg
  have hsumm : Summable fun n : ℤ ↦ ‖fourierCoeff f n‖ * (fourierCoeff G n).re :=
    summable_of_sum_le (fun n ↦ mul_nonneg (norm_nonneg _) (hG_pd.re_fourierCoeff_nonneg n))
      hfin_bound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_bound⟩

theorem summable_norm_fourierCoeff_mul_re {j : ℕ} (hj : 1 ≤ j)
    {f G : AddCircle T → ℂ} (hf : MemLp f (specialExponent j) haarAddCircle)
    (hG : MemLp G (dualEvenExponent j) haarAddCircle) (hG_pd : IsFourierMajorant G G) :
    Summable fun n : ℤ ↦ ‖fourierCoeff f n‖ * (fourierCoeff G n).re :=
  (summable_and_tsum_norm_fourierCoeff_mul_re_le hj hf hG hG_pd).1

theorem tsum_norm_fourierCoeff_mul_re_le {j : ℕ} (hj : 1 ≤ j)
    {f G : AddCircle T → ℂ} (hf : MemLp f (specialExponent j) haarAddCircle)
    (hG : MemLp G (dualEvenExponent j) haarAddCircle) (hG_pd : IsFourierMajorant G G) :
    ∑' n : ℤ, ‖fourierCoeff f n‖ * (fourierCoeff G n).re ≤
      (eLpNorm f (specialExponent j) haarAddCircle).toReal *
        (eLpNorm G (dualEvenExponent j) haarAddCircle).toReal :=
  (summable_and_tsum_norm_fourierCoeff_mul_re_le hj hf hG hG_pd).2

end LinearizedUpper

/-! ### 3. Duality Conjugation Correspondence $g = |f|^{1/(2j-1)}\mathrm{sgn}(f)$ -/

section DualityConjugation

/-- Complex sign function $\mathrm{sgn}(z) = z / |z|$ for $z \ne 0$ and
$\mathrm{sgn}(0) = 0$. -/
noncomputable def complexSign (z : ℂ) : ℂ :=
  if z = 0 then 0 else z / ((‖z‖ : ℝ) : ℂ)

theorem complexSign_def (z : ℂ) :
    complexSign z = if z = 0 then 0 else z / ((‖z‖ : ℝ) : ℂ) := by rfl

@[simp] theorem complexSign_zero : complexSign 0 = 0 := by simp [complexSign]

theorem complexSign_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    complexSign z = z / ((‖z‖ : ℝ) : ℂ) := by
  unfold complexSign; simp [hz]

theorem norm_complexSign_of_ne_zero {z : ℂ} (hz : z ≠ 0) : ‖complexSign z‖ = 1 := by
  rw [complexSign_of_ne_zero hz, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

theorem norm_complexSign_le_one (z : ℂ) : ‖complexSign z‖ ≤ 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [norm_complexSign_of_ne_zero hz]

@[simp] theorem norm_mul_complexSign (z : ℂ) : ((‖z‖ : ℝ) : ℂ) * complexSign z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [complexSign_of_ne_zero hz,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

@[fun_prop] theorem measurable_complexSign : Measurable complexSign := by
  have h : complexSign = fun z : ℂ ↦ if z = 0 then 0 else z / ((‖z‖ : ℝ) : ℂ) := rfl
  rw [h]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact measurable_id.div (Complex.measurable_ofReal.comp measurable_norm)

/-- Pointwise primal map $z \mapsto |z|^{2(j-1)} z = (z\overline{z})^{j-1} z$. -/
noncomputable def primalOfDualPointwise (j : ℕ) (z : ℂ) : ℂ :=
  ((‖z‖ ^ (2 * (j - 1)) : ℝ) : ℂ) * z

theorem primalOfDualPointwise_def (j : ℕ) (z : ℂ) :
    primalOfDualPointwise j z = ((‖z‖ ^ (2 * (j - 1)) : ℝ) : ℂ) * z := by rfl

/-- Pointwise dual map $w \mapsto |w|^{1/(2j-1)} \mathrm{sgn}(w)$. -/
noncomputable def dualOfPrimalPointwise (j : ℕ) (w : ℂ) : ℂ :=
  ((‖w‖ ^ ((1 : ℝ) / (2 * (j : ℝ) - 1)) : ℝ) : ℂ) * complexSign w

theorem dualOfPrimalPointwise_def (j : ℕ) (w : ℂ) :
    dualOfPrimalPointwise j w =
      ((‖w‖ ^ ((1 : ℝ) / (2 * (j : ℝ) - 1)) : ℝ) : ℂ) * complexSign w := by rfl

theorem primalOfDualPointwise_eq_mul_conj (j : ℕ) (z : ℂ) :
    primalOfDualPointwise j z = (z * starRingEnd ℂ z) ^ (j - 1) * z := by
  unfold primalOfDualPointwise
  congr 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul, ← Complex.ofReal_pow, sq]

theorem norm_primalOfDualPointwise {j : ℕ} (hj : 1 ≤ j) (z : ℂ) :
    ‖primalOfDualPointwise j z‖ = ‖z‖ ^ (2 * j - 1) := by
  have hne : 2 * j - 1 ≠ 0 := by omega
  rcases eq_or_ne z 0 with rfl | hz
  · unfold primalOfDualPointwise
    simp [zero_pow hne]
  · unfold primalOfDualPointwise
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
      ← pow_succ]
    congr 1; omega

theorem norm_dualOfPrimalPointwise {j : ℕ} (hj : 1 ≤ j) (w : ℂ) :
    ‖dualOfPrimalPointwise j w‖ = ‖w‖ ^ ((1 : ℝ) / (2 * (j : ℝ) - 1)) := by
  have hj_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    linarith
  rcases eq_or_ne w 0 with rfl | hw
  · unfold dualOfPrimalPointwise
    simp only [norm_zero, one_div, Real.zero_rpow (inv_ne_zero hj_pos.ne'),
      Complex.ofReal_zero, complexSign_zero, mul_zero]
  · unfold dualOfPrimalPointwise
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      norm_complexSign_of_ne_zero hw, mul_one]

theorem primalOfDualPointwise_dualOfPrimalPointwise {j : ℕ} (hj : 1 ≤ j) (w : ℂ) :
    primalOfDualPointwise j (dualOfPrimalPointwise j w) = w := by
  have hj_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    linarith
  rcases eq_or_ne w 0 with rfl | hw
  · unfold primalOfDualPointwise dualOfPrimalPointwise
    simp only [norm_zero, one_div, Real.zero_rpow (inv_ne_zero hj_pos.ne'),
      Complex.ofReal_zero, complexSign_zero, mul_zero]
  · unfold primalOfDualPointwise dualOfPrimalPointwise
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      norm_complexSign_of_ne_zero hw, mul_one, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg w), ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add (norm_pos_iff.mpr hw)]
    have hexp : (1 : ℝ) / (2 * (j : ℝ) - 1) * ((2 * (j - 1) : ℕ) : ℝ) +
        (1 : ℝ) / (2 * (j : ℝ) - 1) = 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hj, Nat.cast_one]
      field_simp [hj_pos.ne']
      ring
    rw [hexp, Real.rpow_one, norm_mul_complexSign]

theorem dualOfPrimalPointwise_primalOfDualPointwise {j : ℕ} (hj : 1 ≤ j) (z : ℂ) :
    dualOfPrimalPointwise j (primalOfDualPointwise j z) = z := by
  have hj_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    linarith
  rcases eq_or_ne z 0 with rfl | hz
  · unfold primalOfDualPointwise dualOfPrimalPointwise
    simp only [norm_zero, mul_zero, one_div, Real.zero_rpow (inv_ne_zero hj_pos.ne'),
      Complex.ofReal_zero, complexSign_zero]
  · have hp_ne : primalOfDualPointwise j z ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_primalOfDualPointwise hj]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
    have hsign : complexSign (primalOfDualPointwise j z) = complexSign z := by
      rw [complexSign_of_ne_zero hp_ne, complexSign_of_ne_zero hz, norm_primalOfDualPointwise hj]
      have hpow : ‖z‖ ^ (2 * j - 1) = ‖z‖ ^ (2 * (j - 1)) * ‖z‖ := by
        rw [← pow_succ]; congr 1; omega
      unfold primalOfDualPointwise
      rw [hpow, Complex.ofReal_mul, mul_div_mul_left _ _
        (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)))]
    unfold dualOfPrimalPointwise
    rw [norm_primalOfDualPointwise hj, hsign, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg z)]
    have hexp : ((2 * j - 1 : ℕ) : ℝ) * ((1 : ℝ) / (2 * (j : ℝ) - 1)) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hj_pos.ne']
    rw [hexp, Real.rpow_one, norm_mul_complexSign]

theorem norm_primalOfDualPointwise_rpow {j : ℕ} (hj : 1 ≤ j) (z : ℂ) :
    ‖primalOfDualPointwise j z‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) = ‖z‖ ^ (2 * j) := by
  have hj_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    linarith
  rw [norm_primalOfDualPointwise hj, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg z)]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp [hj_pos.ne']

theorem norm_dualOfPrimalPointwise_pow {j : ℕ} (hj : 1 ≤ j) (w : ℂ) :
    ‖dualOfPrimalPointwise j w‖ ^ (2 * j) = ‖w‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) := by
  have hj_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    linarith
  rw [norm_dualOfPrimalPointwise hj, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
  congr 1
  rw [Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hj_pos.ne']

/-- Function-level primal power map $G \mapsto (G\overline{G})^{j-1} G$ on `AddCircle T`. -/
noncomputable def primalPower {T : ℝ} (j : ℕ) (G : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  primalOfDualPointwise j (G x)

theorem primalPower_apply {T : ℝ} (j : ℕ) (G : AddCircle T → ℂ) (x : AddCircle T) :
    primalPower j G x = primalOfDualPointwise j (G x) := by rfl

/-- Function-level dual conjugation map $f \mapsto |f|^{1/(2j-1)} \mathrm{sgn}(f)$ on
`AddCircle T`. -/
noncomputable def dualConjugate {T : ℝ} (j : ℕ) (f : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  dualOfPrimalPointwise j (f x)

theorem dualConjugate_apply {T : ℝ} (j : ℕ) (f : AddCircle T → ℂ) (x : AddCircle T) :
    dualConjugate j f x = dualOfPrimalPointwise j (f x) := by rfl

theorem primalPower_eq_mul_conj {T : ℝ} (j : ℕ) (G : AddCircle T → ℂ) :
    primalPower j G = fun x ↦ (G x * starRingEnd ℂ (G x)) ^ (j - 1) * G x := by
  ext x; exact primalOfDualPointwise_eq_mul_conj j (G x)

@[simp] theorem primalPower_dualConjugate {T : ℝ} {j : ℕ} (hj : 1 ≤ j) (f : AddCircle T → ℂ) :
    primalPower j (dualConjugate j f) = f := by
  ext x; exact primalOfDualPointwise_dualOfPrimalPointwise hj (f x)

@[simp] theorem dualConjugate_primalPower {T : ℝ} {j : ℕ} (hj : 1 ≤ j) (G : AddCircle T → ℂ) :
    dualConjugate j (primalPower j G) = G := by
  ext x; exact dualOfPrimalPointwise_primalOfDualPointwise hj (G x)

section CircleMaps

variable {T : ℝ} [Fact (0 < T)]

theorem memLp_primalPower {j : ℕ} (hj : 1 ≤ j) {G : AddCircle T → ℂ}
    (hG : MemLp G (dualEvenExponent j) haarAddCircle) :
    MemLp (primalPower j G) (specialExponent j) haarAddCircle := by
  have hmeas : AEStronglyMeasurable (primalPower j G) haarAddCircle := by
    have hm : Measurable (primalOfDualPointwise j) := by
      unfold primalOfDualPointwise
      exact (Complex.measurable_ofReal.comp (measurable_norm.pow_const _)).mul measurable_id
    exact (hm.comp_aemeasurable hG.aemeasurable).aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (specialExponent_ne_zero hj) (specialExponent_ne_top hj) hmeas, specialExponent_toReal hj]
  have hG_int := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (dualEvenExponent_ne_zero hj) (dualEvenExponent_ne_top j)
    hG.aestronglyMeasurable).mp hG.eLpNorm_lt_top
  simp only [dualEvenExponent, ENNReal.toReal_natCast] at hG_int
  refine lt_of_le_of_lt ?_ hG_int
  refine lintegral_mono fun x ↦ ?_
  have hr : 0 ≤ (2 * (j : ℝ)) / (2 * (j : ℝ) - 1) := by
    have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    exact div_nonneg (by positivity) (by linarith)
  dsimp [primalPower]
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr,
    norm_primalOfDualPointwise_rpow hj, ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _)]

theorem memLp_dualConjugate {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle) :
    MemLp (dualConjugate j f) (dualEvenExponent j) haarAddCircle := by
  have hmeas : AEStronglyMeasurable (dualConjugate j f) haarAddCircle := by
    have hm : Measurable (dualOfPrimalPointwise j) := by
      unfold dualOfPrimalPointwise
      exact (Complex.measurable_ofReal.comp (measurable_norm.pow_const _)).mul
        measurable_complexSign
    exact (hm.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (dualEvenExponent_ne_zero hj) (dualEvenExponent_ne_top j) hmeas]
  simp only [dualEvenExponent, ENNReal.toReal_natCast]
  have hf_int := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (specialExponent_ne_zero hj) (specialExponent_ne_top hj)
    hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top
  rw [specialExponent_toReal hj] at hf_int
  refine lt_of_le_of_lt ?_ hf_int
  refine lintegral_mono fun x ↦ ?_
  have hr : 0 ≤ (2 * (j : ℝ)) / (2 * (j : ℝ) - 1) := by
    have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    exact div_nonneg (by positivity) (by linarith)
  dsimp [dualConjugate]
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _),
    norm_dualOfPrimalPointwise_pow hj, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr]

theorem eLpNorm_primalPower {j : ℕ} (hj : 1 ≤ j) {G : AddCircle T → ℂ}
    (hG : MemLp G (dualEvenExponent j) haarAddCircle) :
    (eLpNorm (primalPower j G) (specialExponent j) haarAddCircle).toReal =
      (eLpNorm G (dualEvenExponent j) haarAddCircle).toReal ^ (2 * j - 1) := by
  have hF := memLp_primalPower hj hG
  have hj_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    linarith
  rw [hF.eLpNorm_eq_integral_rpow_norm (specialExponent_ne_zero hj) (specialExponent_ne_top hj),
    hG.eLpNorm_eq_integral_rpow_norm (dualEvenExponent_ne_zero hj) (dualEvenExponent_ne_top j),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    specialExponent_toReal hj]
  simp only [dualEvenExponent, ENNReal.toReal_natCast, Real.rpow_natCast]
  have hint_eq : (∫ x : AddCircle T,
      ‖primalPower j G x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) ∂haarAddCircle) =
      ∫ x : AddCircle T, ‖G x‖ ^ (2 * j) ∂haarAddCircle := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact norm_primalOfDualPointwise_rpow hj (G x)
  rw [hint_eq, ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp [hj_pos.ne']

theorem eLpNorm_dualConjugate {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle) :
    (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal ^ (2 * j - 1) =
      (eLpNorm f (specialExponent j) haarAddCircle).toReal := by
  have hg := memLp_dualConjugate hj hf
  have h := eLpNorm_primalPower hj hg
  rw [primalPower_dualConjugate hj] at h
  exact h.symm

end CircleMaps

end DualityConjugation

/-! ### 4. Positive-Definite Cones $PD^{2j}$, $PD_f^{2j}$, $PD^{2j}_{(g,f)}$, and $\Phi_f$ -/

section PositiveDefiniteCones

/-- Predicate asserting that $G \in L^{2j}(\mathbb{T}_T)$ has real nonnegative Fourier
coefficients ($\widehat{G}(n) \ge 0$ for all $n \in \mathbb{Z}$). -/
@[expose] def IsPosDefLp {T : ℝ} [Fact (0 < T)] (j : ℕ)
    (G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))) : Prop :=
  ∀ n : ℤ, (fourierCoeff (G : AddCircle T → ℂ) n).im = 0 ∧
    0 ≤ (fourierCoeff (G : AddCircle T → ℂ) n).re

/-- The cone $PD^{2j} \subseteq L^{2j}(\mathbb{T}_T)$ of functions with $\widehat{G} \ge 0$. -/
@[expose] def posDefSet (j : ℕ) (T : ℝ) [Fact (0 < T)] :
    Set (Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))) :=
  {G | IsPosDefLp j G}

variable {T : ℝ} [Fact (0 < T)]

/-- The subcone $PD_f^{2j} \subseteq PD^{2j}$ where $\widehat{G}$ vanishes off the support of
$\widehat{f}$. -/
@[expose] def posDefSuppSet (j : ℕ) (f : AddCircle T → ℂ) :
    Set (Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))) :=
  {G ∈ posDefSet j T | ∀ n : ℤ, fourierCoeff f n = 0 → fourierCoeff (G : AddCircle T → ℂ) n = 0}

/-- The norm-constrained subset $PD^{2j}_{(g,f)} \subseteq PD_f^{2j}$ where
$\|G\|_{L^{2j}} = \|g\|_{L^{2j}}$ for $g = |f|^{1/(2j-1)}\mathrm{sgn}(f)$. -/
@[expose] noncomputable def dualConstraintSet (j : ℕ) (f : AddCircle T → ℂ) :
    Set (Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))) :=
  {G ∈ posDefSuppSet j f |
    ‖G‖ = (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal}

/-- The linearized majorant functional
$\Phi_f(G) = \sum_{n \in \mathbb{Z}} |\widehat{f}(n)|\,\mathrm{Re}\,\widehat{G}(n)$. -/
noncomputable def phiFunctional {j : ℕ} (f : AddCircle T → ℂ)
    (G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))) : ℝ :=
  ∑' n : ℤ, ‖fourierCoeff f n‖ * (fourierCoeff (G : AddCircle T → ℂ) n).re

theorem phiFunctional_apply {j : ℕ} (f : AddCircle T → ℂ)
    (G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))) :
    phiFunctional f G =
      ∑' n : ℤ, ‖fourierCoeff f n‖ * (fourierCoeff (G : AddCircle T → ℂ) n).re := by
  rfl

@[simp] theorem phiFunctional_zero {j : ℕ} (f : AddCircle T → ℂ) :
    phiFunctional (j := j) f 0 = 0 := by
  rw [phiFunctional_apply]
  simp_rw [fourierCoeff_congr_ae (Lp.coeFn_zero _ _ _)]
  change ∑' n : ℤ, ‖fourierCoeff f n‖ * (fourierCoeff (0 : AddCircle T → ℂ) n).re = 0
  simp [fourierCoeff]

private lemma one_le_dualEvenExponent {j : ℕ} (hj : 1 ≤ j) : 1 ≤ dualEvenExponent j := by
  unfold dualEvenExponent; exact_mod_cast (show 1 ≤ 2 * j by omega)

private lemma fourierCoeff_sub_apply {u v : AddCircle T → ℂ}
    (hu : Integrable u haarAddCircle) (hv : Integrable v haarAddCircle) (n : ℤ) :
    fourierCoeff (u - v) n = fourierCoeff u n - fourierCoeff v n := by
  have hneg : fourierCoeff (-v) n = -fourierCoeff v n := by
    change ∫ x : AddCircle T, fourier (-n) x • (-v x) ∂haarAddCircle =
      -∫ x : AddCircle T, fourier (-n) x • v x ∂haarAddCircle
    simp_rw [smul_neg]
    exact integral_neg _
  rw [sub_eq_add_neg, fourierCoeff.add hu hv.neg, Pi.add_apply, hneg, sub_eq_add_neg]

theorem isPosDefLp_iff_isFourierMajorant {j : ℕ} (hj : 1 ≤ j)
    (G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))) :
    IsPosDefLp j G ↔ IsFourierMajorant (G : AddCircle T → ℂ) (G : AddCircle T → ℂ) := by
  rw [isFourierMajorant_self_iff]
  exact ⟨fun h ↦ ⟨(Lp.memLp G).integrable (one_le_dualEvenExponent hj), h⟩, fun ⟨_, h⟩ ↦ h⟩

theorem convex_posDefSet {j : ℕ} (hj : 1 ≤ j) : Convex ℝ (posDefSet j T) := by
  have : Fact (1 ≤ dualEvenExponent j) := ⟨one_le_dualEvenExponent hj⟩
  have h1le := one_le_dualEvenExponent hj
  intro G hG H hH a b ha hb _ n
  have hlin : fourierCoeff ((a • G + b • H : Lp ℂ (dualEvenExponent j) haarAddCircle) :
      AddCircle T → ℂ) n =
      (a : ℂ) * fourierCoeff (G : AddCircle T → ℂ) n +
        (b : ℂ) * fourierCoeff (H : AddCircle T → ℂ) n := by
    have hae : (⇑(a • G + b • H : Lp ℂ (dualEvenExponent j) haarAddCircle)) =ᵐ[haarAddCircle]
        ((a : ℂ) • (G : AddCircle T → ℂ)) + ((b : ℂ) • (H : AddCircle T → ℂ)) := by
      filter_upwards [Lp.coeFn_add (a • G) (b • H), Lp.coeFn_smul a G, Lp.coeFn_smul b H]
        with x hadd hsm1 hsm2
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul] at hadd hsm1 hsm2 ⊢
      rw [hadd, hsm1, hsm2]
    rw [fourierCoeff_congr_ae hae,
      fourierCoeff.add (((Lp.memLp G).integrable h1le).smul _)
        (((Lp.memLp H).integrable h1le).smul _)]
    simp only [Pi.add_apply, Pi.smul_def, smul_eq_mul, fourierCoeff.const_mul]
  rw [hlin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    (hG n).1, (hH n).1, mul_zero, zero_mul, add_zero,
    Complex.add_re, Complex.mul_re, zero_mul, sub_zero, true_and]
  exact add_nonneg (mul_nonneg ha (hG n).2) (mul_nonneg hb (hH n).2)

theorem convex_posDefSuppSet {j : ℕ} (hj : 1 ≤ j) (f : AddCircle T → ℂ) :
    Convex ℝ (posDefSuppSet j f) := by
  have : Fact (1 ≤ dualEvenExponent j) := ⟨one_le_dualEvenExponent hj⟩
  have h1le := one_le_dualEvenExponent hj
  intro G ⟨hG, hGs⟩ H ⟨hH, hHs⟩ a b ha hb hab
  refine ⟨convex_posDefSet hj hG hH ha hb hab, fun n hn ↦ ?_⟩
  have hae : (⇑(a • G + b • H : Lp ℂ (dualEvenExponent j) haarAddCircle)) =ᵐ[haarAddCircle]
      ((a : ℂ) • (G : AddCircle T → ℂ)) + ((b : ℂ) • (H : AddCircle T → ℂ)) := by
    filter_upwards [Lp.coeFn_add (a • G) (b • H), Lp.coeFn_smul a G, Lp.coeFn_smul b H]
      with x hadd hsm1 hsm2
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul] at hadd hsm1 hsm2 ⊢
    rw [hadd, hsm1, hsm2]
  rw [fourierCoeff_congr_ae hae,
    fourierCoeff.add (((Lp.memLp G).integrable h1le).smul _)
      (((Lp.memLp H).integrable h1le).smul _)]
  simp only [Pi.add_apply, Pi.smul_def, smul_eq_mul, fourierCoeff.const_mul,
    hGs n hn, hHs n hn, mul_zero, add_zero]

theorem continuous_fourierCoeff_lp {j : ℕ} [Fact (1 ≤ dualEvenExponent j)] (hj : 1 ≤ j)
    (n : ℤ) :
    Continuous fun G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T)) ↦
      fourierCoeff (G : AddCircle T → ℂ) n := by
  have h1le := one_le_dualEvenExponent hj
  rw [Metric.continuous_iff]
  intro G ε hε
  refine ⟨ε, hε, fun {H} hHG ↦ ?_⟩
  rw [dist_eq_norm] at hHG ⊢
  have hsub : fourierCoeff (H : AddCircle T → ℂ) n - fourierCoeff (G : AddCircle T → ℂ) n =
      fourierCoeff ((H - G : Lp ℂ (dualEvenExponent j) haarAddCircle) : AddCircle T → ℂ) n := by
    rw [fourierCoeff_congr_ae (Lp.coeFn_sub H G),
      fourierCoeff_sub_apply ((Lp.memLp H).integrable h1le) ((Lp.memLp G).integrable h1le)]
  rw [hsub]
  have hbound : ‖fourierCoeff ((H - G : Lp ℂ (dualEvenExponent j) haarAddCircle) :
      AddCircle T → ℂ) n‖ ≤ ‖H - G‖ := by
    calc ‖fourierCoeff ((H - G : Lp ℂ (dualEvenExponent j) haarAddCircle) :
          AddCircle T → ℂ) n‖
        ≤ ∫ x : AddCircle T,
            ‖((H - G : Lp ℂ (dualEvenExponent j) haarAddCircle) : AddCircle T → ℂ) x‖
            ∂haarAddCircle := by
          change ‖∫ x : AddCircle T, fourier (-n) x •
            ((H - G : Lp ℂ (dualEvenExponent j) haarAddCircle) : AddCircle T → ℂ) x
            ∂haarAddCircle‖ ≤ _
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          congr 1; ext x; rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      _ = (eLpNorm (H - G) 1 haarAddCircle).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm (Lp.memLp (H - G)).aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp (H - G)).integrable h1le),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      _ ≤ (eLpNorm (H - G) (dualEvenExponent j) haarAddCircle).toReal := by
          refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
          exact eLpNorm_le_eLpNorm_of_exponent_le h1le
      _ = ‖H - G‖ := by rw [Lp.norm_def]
  exact lt_of_le_of_lt hbound hHG

theorem isClosed_posDefSet {j : ℕ} [Fact (1 ≤ dualEvenExponent j)] (hj : 1 ≤ j) :
    IsClosed (posDefSet j T) := by
  have heq : posDefSet j T =
      ⋂ n : ℤ, {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T)) |
        (fourierCoeff (G : AddCircle T → ℂ) n).im = 0} ∩
        {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T)) |
          0 ≤ (fourierCoeff (G : AddCircle T → ℂ) n).re} := by
    ext G; simp [posDefSet, IsPosDefLp]
  rw [heq]
  refine isClosed_iInter fun n ↦ IsClosed.inter ?_ ?_
  · exact isClosed_eq
      (Complex.continuous_im.comp (continuous_fourierCoeff_lp hj n)) continuous_const
  · exact isClosed_le
      continuous_const (Complex.continuous_re.comp (continuous_fourierCoeff_lp hj n))

theorem isClosed_posDefSuppSet {j : ℕ} [Fact (1 ≤ dualEvenExponent j)] (hj : 1 ≤ j)
    (f : AddCircle T → ℂ) :
    IsClosed (posDefSuppSet j f) := by
  have heq : posDefSuppSet j f = posDefSet j T ∩
      ⋂ (n : ℤ) (_ : fourierCoeff f n = 0),
        {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T)) |
          fourierCoeff (G : AddCircle T → ℂ) n = 0} := by
    ext G; simp [posDefSuppSet]
  rw [heq]
  refine (isClosed_posDefSet hj).inter (isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ ?_)
  exact isClosed_eq (continuous_fourierCoeff_lp hj n) continuous_const

theorem isClosed_dualConstraintSet {j : ℕ} [Fact (1 ≤ dualEvenExponent j)] (hj : 1 ≤ j)
    (f : AddCircle T → ℂ) :
    IsClosed (dualConstraintSet j f) :=
  (isClosed_posDefSuppSet hj f).inter (isClosed_eq continuous_norm continuous_const)

theorem phiFunctional_nonneg {j : ℕ} (f : AddCircle T → ℂ)
    {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))} (hG : G ∈ posDefSet j T) :
    0 ≤ phiFunctional f G :=
  tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (hG n).2

theorem phiFunctional_le {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle)
    {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))} (hG : G ∈ posDefSet j T) :
    phiFunctional f G ≤ (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖G‖ := by
  rw [Lp.norm_def]
  exact tsum_norm_fourierCoeff_mul_re_le hj hf (Lp.memLp G)
    ((isPosDefLp_iff_isFourierMajorant hj G).mp hG)

theorem phiFunctional_smul {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))} {c : ℝ} :
    phiFunctional f (c • G) = c * phiFunctional f G := by
  have : Fact (1 ≤ dualEvenExponent j) := ⟨one_le_dualEvenExponent hj⟩
  unfold phiFunctional
  rw [← tsum_mul_left]
  congr 1; ext n
  have hae : (⇑(c • G : Lp ℂ (dualEvenExponent j) haarAddCircle)) =ᵐ[haarAddCircle]
      (c : ℂ) • (G : AddCircle T → ℂ) := by
    filter_upwards [Lp.coeFn_smul c G] with x hx
    simpa [Complex.real_smul] using hx
  rw [fourierCoeff_congr_ae hae]
  simp only [Pi.smul_def, smul_eq_mul, fourierCoeff.const_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem phiFunctional_add {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle)
    {G H : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))}
    (hG : G ∈ posDefSet j T) (hH : H ∈ posDefSet j T) :
    phiFunctional f (G + H) = phiFunctional f G + phiFunctional f H := by
  have : Fact (1 ≤ dualEvenExponent j) := ⟨one_le_dualEvenExponent hj⟩
  have h1le := one_le_dualEvenExponent hj
  have hsummG := summable_norm_fourierCoeff_mul_re hj hf (Lp.memLp G)
    ((isPosDefLp_iff_isFourierMajorant hj G).mp hG)
  have hsummH := summable_norm_fourierCoeff_mul_re hj hf (Lp.memLp H)
    ((isPosDefLp_iff_isFourierMajorant hj H).mp hH)
  unfold phiFunctional
  rw [← hsummG.tsum_add hsummH]
  congr 1; ext n
  rw [fourierCoeff_congr_ae (Lp.coeFn_add G H),
    fourierCoeff.add ((Lp.memLp G).integrable h1le) ((Lp.memLp H).integrable h1le)]
  change ‖fourierCoeff f n‖ * (fourierCoeff (G : AddCircle T → ℂ) n +
      fourierCoeff (H : AddCircle T → ℂ) n).re =
    ‖fourierCoeff f n‖ * (fourierCoeff (G : AddCircle T → ℂ) n).re +
      ‖fourierCoeff f n‖ * (fourierCoeff (H : AddCircle T → ℂ) n).re
  rw [Complex.add_re, mul_add]

/-- Continuity of $\Phi_f$ on $PD^{2j}$ for every $f \in L^{2j/(2j-1)}(\mathbb{T}_T)$. -/
theorem continuousOn_phiFunctional {j : ℕ} [Fact (1 ≤ dualEvenExponent j)] (hj : 1 ≤ j)
    {f : AddCircle T → ℂ} (hf : MemLp f (specialExponent j) haarAddCircle) :
    ContinuousOn (phiFunctional (j := j) f) (posDefSet j T) := by
  have h1le := one_le_dualEvenExponent hj
  rw [Metric.continuousOn_iff]
  intro G hG ε hε
  let R : ℝ := ‖G‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg G]
  have hcesaro : Tendsto (fun M : ℕ ↦
      (eLpNorm (f - circleCesaroMean (T := T) M f) (specialExponent j) haarAddCircle).toReal)
      atTop (𝓝 0) := by
    have ht := tendsto_eLpNorm_circleCesaroMean_sub (T := T)
      (one_le_specialExponent hj) (specialExponent_ne_top hj) hf
    have hneg : Tendsto (fun M : ℕ ↦
        eLpNorm (f - circleCesaroMean (T := T) M f) (specialExponent j) haarAddCircle)
        atTop (𝓝 0) := by
      refine ht.congr fun M ↦ ?_
      rw [← eLpNorm_neg (circleCesaroMean (T := T) M f - f), neg_sub]
    have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hneg
    rwa [ENNReal.toReal_zero] at h0
  have htail_ev : ∀ᶠ M : ℕ in atTop,
      (eLpNorm (f - circleCesaroMean (T := T) M f) (specialExponent j) haarAddCircle).toReal *
        (2 * R) < ε / 2 := by
    have hmul := hcesaro.mul_const (2 * R)
    rw [zero_mul] at hmul
    exact hmul (gt_mem_nhds (half_pos hε))
  obtain ⟨M, hM⟩ := htail_ev.exists
  let P : AddCircle T → ℂ := circleCesaroMean (T := T) M f
  have hP_mem : MemLp P (specialExponent j) haarAddCircle :=
    (continuous_circleCesaroMean M f).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hP_zero : ∀ n : ℤ, n ∉ Finset.Ioo (-(M : ℤ)) M → fourierCoeff P n = 0 := by
    intro n hn
    change ∫ x : AddCircle T, fourier (-n) x • P x ∂haarAddCircle = 0
    have hpeq : ∀ x : AddCircle T, P x = ∑ k ∈ Finset.Ioo (-(M : ℤ)) M,
        (((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * fourierCoeff f k) * fourier k x := by
      intro x
      simp only [P, circleCesaroMean_eq_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hpeq, Finset.smul_sum]
    have hint_k : ∀ k : ℤ, Integrable (fun x : AddCircle T ↦
        fourier (-n) x • ((((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * fourierCoeff f k) *
          fourier k x)) haarAddCircle := fun k ↦
      (((fourier k).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)).const_mul _).bdd_mul
        (fourier (-n)).continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [fourier_apply, Circle.norm_coe])
    have hint_sum : ∀ S₀ : Finset ℤ, Integrable (fun x : AddCircle T ↦ ∑ k ∈ S₀,
        fourier (-n) x • ((((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * fourierCoeff f k) *
          fourier k x)) haarAddCircle := by
      intro S₀
      induction S₀ using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
          simp_rw [Finset.sum_insert hks]
          exact (hint_k k).add ih
    have hsum_zero : ∀ S₀ : Finset ℤ, n ∉ S₀ →
        (∫ x : AddCircle T, ∑ k ∈ S₀,
          fourier (-n) x • ((((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * fourierCoeff f k) *
            fourier k x) ∂haarAddCircle) = 0 := by
      intro S₀ hnS₀
      induction S₀ using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
          simp only [Finset.mem_insert, not_or] at hnS₀
          simp_rw [Finset.sum_insert hks]
          rw [MeasureTheory.integral_add (hint_k k) (hint_sum s), ih hnS₀.2, add_zero]
          have hfc : fourierCoeff (fun x : AddCircle T ↦
              (((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * fourierCoeff f k) * fourier k x) n = 0 := by
            rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
            simp [hnS₀.1]
          exact hfc
    exact hsum_zero _ hn
  let S : Finset ℤ := Finset.Ioo (-(M : ℤ)) M
  let C_P : ℝ := (∑ n ∈ S, ‖fourierCoeff P n‖) + 1
  have hCP_pos : 0 < C_P := by
    dsimp [C_P]; linarith [Finset.sum_nonneg (s := S) fun n _ ↦ norm_nonneg (fourierCoeff P n)]
  let δ : ℝ := min 1 ((ε / 2) / C_P)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (half_pos hε) hCP_pos)
  refine ⟨δ, hδ_pos, fun H hH hHG ↦ ?_⟩
  rw [dist_eq_norm] at hHG ⊢
  have hH_norm : ‖H‖ ≤ R := by
    have h1 : ‖H‖ ≤ ‖G‖ + ‖H - G‖ := by simpa using norm_add_le G (H - G)
    have h2 : ‖H - G‖ < 1 := lt_of_lt_of_le hHG (min_le_left _ _)
    dsimp [R]; linarith
  have hG_norm : ‖G‖ ≤ R := by dsimp [R]; linarith
  have hsummG := summable_norm_fourierCoeff_mul_re hj hf (Lp.memLp G)
    ((isPosDefLp_iff_isFourierMajorant hj G).mp hG)
  have hsummH := summable_norm_fourierCoeff_mul_re hj hf (Lp.memLp H)
    ((isPosDefLp_iff_isFourierMajorant hj H).mp hH)
  have hsumm_diff : Summable fun n : ℤ ↦
      ‖fourierCoeff f n‖ * ((fourierCoeff (G : AddCircle T → ℂ) n).re -
        (fourierCoeff (H : AddCircle T → ℂ) n).re) := by
    simpa [mul_sub] using hsummG.sub hsummH
  have hdiff_eq : phiFunctional f G - phiFunctional f H =
      ∑' n : ℤ, ‖fourierCoeff f n‖ *
        ((fourierCoeff (G : AddCircle T → ℂ) n).re -
          (fourierCoeff (H : AddCircle T → ℂ) n).re) := by
    unfold phiFunctional
    rw [← hsummG.tsum_sub hsummH]
    congr 1; ext n; ring
  have hsumm_maj : Summable fun n : ℤ ↦
      ‖fourierCoeff (f - P) n‖ * ((fourierCoeff (G : AddCircle T → ℂ) n).re +
        (fourierCoeff (H : AddCircle T → ℂ) n).re) +
        ‖fourierCoeff P n‖ * |(fourierCoeff (G : AddCircle T → ℂ) n).re -
          (fourierCoeff (H : AddCircle T → ℂ) n).re| := by
    have h1 := (summable_norm_fourierCoeff_mul_re hj (hf.sub hP_mem) (Lp.memLp G)
      ((isPosDefLp_iff_isFourierMajorant hj G).mp hG)).add
      (summable_norm_fourierCoeff_mul_re hj (hf.sub hP_mem) (Lp.memLp H)
      ((isPosDefLp_iff_isFourierMajorant hj H).mp hH))
    have h2 : Summable fun n : ℤ ↦ ‖fourierCoeff P n‖ *
        |(fourierCoeff (G : AddCircle T → ℂ) n).re -
          (fourierCoeff (H : AddCircle T → ℂ) n).re| := by
      refine summable_of_ne_finset_zero (s := S) fun n hn ↦ ?_
      rw [hP_zero n hn, norm_zero, zero_mul]
    exact (h1.congr fun n ↦ by ring).add h2
  have hterm_le : ∀ n : ℤ,
      ‖‖fourierCoeff f n‖ * ((fourierCoeff (G : AddCircle T → ℂ) n).re -
        (fourierCoeff (H : AddCircle T → ℂ) n).re)‖ ≤
      ‖fourierCoeff (f - P) n‖ * ((fourierCoeff (G : AddCircle T → ℂ) n).re +
        (fourierCoeff (H : AddCircle T → ℂ) n).re) +
        ‖fourierCoeff P n‖ * |(fourierCoeff (G : AddCircle T → ℂ) n).re -
          (fourierCoeff (H : AddCircle T → ℂ) n).re| := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_norm]
    have htri : ‖fourierCoeff f n‖ ≤ ‖fourierCoeff (f - P) n‖ + ‖fourierCoeff P n‖ := by
      have hf_eq : fourierCoeff f n = fourierCoeff (f - P) n + fourierCoeff P n := by
        rw [fourierCoeff_sub_apply (hf.integrable (one_le_specialExponent hj))
          (hP_mem.integrable (one_le_specialExponent hj))]
        ring
      rw [hf_eq]; exact norm_add_le _ _
    have habs_le : |(fourierCoeff (G : AddCircle T → ℂ) n).re -
        (fourierCoeff (H : AddCircle T → ℂ) n).re| ≤
        (fourierCoeff (G : AddCircle T → ℂ) n).re +
          (fourierCoeff (H : AddCircle T → ℂ) n).re := by
      have h1 := (hG n).2; have h2 := (hH n).2
      rw [abs_le]; constructor <;> linarith
    calc ‖fourierCoeff f n‖ * |(fourierCoeff (G : AddCircle T → ℂ) n).re -
            (fourierCoeff (H : AddCircle T → ℂ) n).re|
        ≤ (‖fourierCoeff (f - P) n‖ + ‖fourierCoeff P n‖) *
            |(fourierCoeff (G : AddCircle T → ℂ) n).re -
              (fourierCoeff (H : AddCircle T → ℂ) n).re| :=
          mul_le_mul_of_nonneg_right htri (abs_nonneg _)
      _ = ‖fourierCoeff (f - P) n‖ * |(fourierCoeff (G : AddCircle T → ℂ) n).re -
            (fourierCoeff (H : AddCircle T → ℂ) n).re| +
          ‖fourierCoeff P n‖ * |(fourierCoeff (G : AddCircle T → ℂ) n).re -
            (fourierCoeff (H : AddCircle T → ℂ) n).re| := by ring
      _ ≤ ‖fourierCoeff (f - P) n‖ * ((fourierCoeff (G : AddCircle T → ℂ) n).re +
            (fourierCoeff (H : AddCircle T → ℂ) n).re) +
          ‖fourierCoeff P n‖ * |(fourierCoeff (G : AddCircle T → ℂ) n).re -
            (fourierCoeff (H : AddCircle T → ℂ) n).re| :=
          add_le_add_left (mul_le_mul_of_nonneg_left habs_le (norm_nonneg _)) _
  have h1_bound : (∑' n : ℤ, ‖fourierCoeff (f - P) n‖ *
      ((fourierCoeff (G : AddCircle T → ℂ) n).re +
        (fourierCoeff (H : AddCircle T → ℂ) n).re)) ≤
      (eLpNorm (f - P) (specialExponent j) haarAddCircle).toReal * (2 * R) := by
    have sG := summable_norm_fourierCoeff_mul_re hj (hf.sub hP_mem) (Lp.memLp G)
      ((isPosDefLp_iff_isFourierMajorant hj G).mp hG)
    have sH := summable_norm_fourierCoeff_mul_re hj (hf.sub hP_mem) (Lp.memLp H)
      ((isPosDefLp_iff_isFourierMajorant hj H).mp hH)
    have hsplit : (∑' n : ℤ, ‖fourierCoeff (f - P) n‖ *
        ((fourierCoeff (G : AddCircle T → ℂ) n).re +
          (fourierCoeff (H : AddCircle T → ℂ) n).re)) =
        (∑' n : ℤ, ‖fourierCoeff (f - P) n‖ * (fourierCoeff (G : AddCircle T → ℂ) n).re) +
        (∑' n : ℤ, ‖fourierCoeff (f - P) n‖ * (fourierCoeff (H : AddCircle T → ℂ) n).re) := by
      rw [← sG.tsum_add sH]; congr 1; ext n; ring
    rw [hsplit]
    have bG := phiFunctional_le hj (hf.sub hP_mem) hG
    have bH := phiFunctional_le hj (hf.sub hP_mem) hH
    unfold phiFunctional at bG bH
    have : (eLpNorm (f - P) (specialExponent j) haarAddCircle).toReal * ‖G‖ +
        (eLpNorm (f - P) (specialExponent j) haarAddCircle).toReal * ‖H‖ ≤
        (eLpNorm (f - P) (specialExponent j) haarAddCircle).toReal * (2 * R) := by
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (f - P) (specialExponent j) haarAddCircle)]
    linarith
  have h2_bound : (∑' n : ℤ, ‖fourierCoeff P n‖ *
      |(fourierCoeff (G : AddCircle T → ℂ) n).re -
        (fourierCoeff (H : AddCircle T → ℂ) n).re|) ≤ C_P * ‖G - H‖ := by
    rw [tsum_eq_sum (s := S) fun n hn ↦ by rw [hP_zero n hn, norm_zero, zero_mul]]
    have hcoeff_diff : ∀ n : ℤ,
        |(fourierCoeff (G : AddCircle T → ℂ) n).re -
          (fourierCoeff (H : AddCircle T → ℂ) n).re| ≤ ‖G - H‖ := fun n ↦ by
      have hre : (fourierCoeff (G : AddCircle T → ℂ) n).re -
          (fourierCoeff (H : AddCircle T → ℂ) n).re =
          (fourierCoeff ((G - H : Lp ℂ (dualEvenExponent j) haarAddCircle) :
            AddCircle T → ℂ) n).re := by
        rw [fourierCoeff_congr_ae (Lp.coeFn_sub G H),
          fourierCoeff_sub_apply ((Lp.memLp G).integrable h1le) ((Lp.memLp H).integrable h1le),
          Complex.sub_re]
      rw [hre]
      calc |(fourierCoeff ((G - H : Lp ℂ (dualEvenExponent j) haarAddCircle) :
            AddCircle T → ℂ) n).re|
          ≤ ‖fourierCoeff ((G - H : Lp ℂ (dualEvenExponent j) haarAddCircle) :
              AddCircle T → ℂ) n‖ := Complex.abs_re_le_norm _
        _ ≤ (eLpNorm (G - H) 1 haarAddCircle).toReal := by
            change ‖∫ x : AddCircle T, fourier (-n) x •
              ((G - H : Lp ℂ (dualEvenExponent j) haarAddCircle) : AddCircle T → ℂ) x
              ∂haarAddCircle‖ ≤ _
            rw [eLpNorm_one_eq_lintegral_eNorm (Lp.memLp (G - H)).aestronglyMeasurable,
              ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp (G - H)).integrable h1le),
              ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
            refine (norm_integral_le_integral_norm _).trans_eq ?_
            congr 1; ext x; rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
        _ ≤ (eLpNorm (G - H) (dualEvenExponent j) haarAddCircle).toReal := by
            refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
            exact eLpNorm_le_eLpNorm_of_exponent_le h1le
        _ = ‖G - H‖ := by rw [Lp.norm_def]
    calc ∑ n ∈ S, ‖fourierCoeff P n‖ *
          |(fourierCoeff (G : AddCircle T → ℂ) n).re -
            (fourierCoeff (H : AddCircle T → ℂ) n).re|
        ≤ ∑ n ∈ S, ‖fourierCoeff P n‖ * ‖G - H‖ :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hcoeff_diff n) (norm_nonneg _)
      _ = (∑ n ∈ S, ‖fourierCoeff P n‖) * ‖G - H‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ C_P * ‖G - H‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [C_P]; linarith) (norm_nonneg _)
  have h2_lt : C_P * ‖G - H‖ < ε / 2 := by
    rw [norm_sub_rev]
    calc C_P * ‖H - G‖ < C_P * δ := mul_lt_mul_of_pos_left hHG hCP_pos
      _ ≤ C_P * ((ε / 2) / C_P) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCP_pos.le
      _ = ε / 2 := mul_div_cancel₀ _ hCP_pos.ne'
  rw [Real.norm_eq_abs, abs_sub_comm, ← Real.norm_eq_abs, hdiff_eq]
  have s1 := (summable_norm_fourierCoeff_mul_re hj (hf.sub hP_mem) (Lp.memLp G)
    ((isPosDefLp_iff_isFourierMajorant hj G).mp hG)).add
    (summable_norm_fourierCoeff_mul_re hj (hf.sub hP_mem) (Lp.memLp H)
    ((isPosDefLp_iff_isFourierMajorant hj H).mp hH))
  have s2 : Summable fun n : ℤ ↦ ‖fourierCoeff P n‖ *
      |(fourierCoeff (G : AddCircle T → ℂ) n).re -
        (fourierCoeff (H : AddCircle T → ℂ) n).re| := by
    refine summable_of_ne_finset_zero (s := S) fun n hn ↦ ?_
    rw [hP_zero n hn, norm_zero, zero_mul]
  calc ‖∑' n : ℤ, ‖fourierCoeff f n‖ *
          ((fourierCoeff (G : AddCircle T → ℂ) n).re -
            (fourierCoeff (H : AddCircle T → ℂ) n).re)‖
      ≤ ∑' n : ℤ, ‖‖fourierCoeff f n‖ *
          ((fourierCoeff (G : AddCircle T → ℂ) n).re -
            (fourierCoeff (H : AddCircle T → ℂ) n).re)‖ :=
        norm_tsum_le_tsum_norm hsumm_diff.norm
    _ ≤ ∑' n : ℤ, (‖fourierCoeff (f - P) n‖ * ((fourierCoeff (G : AddCircle T → ℂ) n).re +
          (fourierCoeff (H : AddCircle T → ℂ) n).re) +
          ‖fourierCoeff P n‖ * |(fourierCoeff (G : AddCircle T → ℂ) n).re -
            (fourierCoeff (H : AddCircle T → ℂ) n).re|) :=
        hsumm_diff.norm.tsum_le_tsum hterm_le hsumm_maj
    _ = (∑' n : ℤ, ‖fourierCoeff (f - P) n‖ * ((fourierCoeff (G : AddCircle T → ℂ) n).re +
          (fourierCoeff (H : AddCircle T → ℂ) n).re)) +
          (∑' n : ℤ, ‖fourierCoeff P n‖ * |(fourierCoeff (G : AddCircle T → ℂ) n).re -
            (fourierCoeff (H : AddCircle T → ℂ) n).re|) :=
        (s1.congr fun n ↦ by ring).tsum_add s2
    _ ≤ (eLpNorm (f - P) (specialExponent j) haarAddCircle).toReal * (2 * R) + C_P * ‖G - H‖ :=
        add_le_add h1_bound h2_bound
    _ < ε / 2 + ε / 2 := add_lt_add hM h2_lt
    _ = ε := add_halves ε

end PositiveDefiniteCones

end Papers.arxiv_2105_11642
