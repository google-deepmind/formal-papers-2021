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

public import PaperLib.Analysis.Fourier.MajorantLower
public import Papers.arxiv_2105_11642.DualConjugation

import Papers.arxiv_2105_11642.CircleMaximizer
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Structural Remarks on Dual Maximizers (Remarks 2.2–2.5 and 3.1–3.4)

This module formalizes Remarks 2.2–2.5 and 3.1–3.4 of John J. F. Fournier,
*Fourier majorants that match norms* (`arXiv:2105.11642`):

1. **Remark 2.2**: for $j = 1$, the dual maximizer $G$ agrees almost
   everywhere with the $L^2$ exact majorant $\sum_n |\widehat{f}(n)| e_n$.
2. **Remark 3.1**: the maximizer $G \in PD^{2j}_{(g,f)}$ minimizes
   $\|H\|_{2j}$ among all $H \in PD_f^{2j}$ with $\Phi_f(H) = \Phi_f(G)$.
3. **Remark 3.2 (Eq. (3.4), `main.tex:885-929`)**:
   $r := \|G\|_{2j}^{2j}/\Phi_f(G) \ge 1$ and $F' = r^{-1} (G\overline{G})^{j-1}G$ achieves the
   minimal $L^p$ majorant norm $\Phi_f(G) / \|G\|_{2j}$.
4. **Remark 3.3**: when $r > 1$, $\|F'\|_p < \|f\|_p$ and adding a
   suitable positive multiple of any nontrivial $H \in L^p$ with $\widehat{H} \ge 0$ produces
   another majorant of $f$ with the exact same $L^p$ norm as $f$.
5. **Remark 3.4**: minimizing $\|H\|_{2j}$ over all $H \in PD^{2j}$
   with $\Phi_f(H) = M$ automatically forces $\widehat{H}(n) = 0$ wherever $\widehat{f}(n) = 0$.
6. **Remarks 2.3–2.4**: when forming the $L^2$ exact majorant of $g$ preserves
   its $L^{2j}$ norm — in particular whenever $\mathrm{supp}(\widehat{g})$ is a Sidon
   $B_j$ set — that $L^2$ exact majorant is the dual maximizer $G$ of Theorem 2.1.
   (See `Papers.arxiv_2105_11642.CircleSidonRemarks` for the full bidirectional
   Remark 2.3 characterization and the general-$L^{2j}$ / $L^{2j/(2j-1)}$ Sidon-$B_j$
   results of Remark 2.4.)

## Main declarations

* `Papers.arxiv_2105_11642.dualMaximizer_one_ae_eq_exactMajorantL2`: Remark 2.2.
* `Papers.arxiv_2105_11642.dualMaximizer_minimizes_norm`: Remark 3.1.
* `Papers.arxiv_2105_11642.normRatio_ge_one`,
  `Papers.arxiv_2105_11642.minimalMajorant_characterization`: Remark 3.2.
* `Papers.arxiv_2105_11642.exists_same_norm_majorant_add_of_normRatio_gt_one`: Remark 3.3.
* `Papers.arxiv_2105_11642.fourierCoeff_eq_zero_of_unconstrained_minimizer`: Remark 3.4.
* `Papers.arxiv_2105_11642.dualMaximizer_eq_exactMajorantL2_of_eLpNorm_eq`: Remark 2.3.
* `Papers.arxiv_2105_11642.IsSidonBjSet`,
  `Papers.arxiv_2105_11642.eLpNorm_exactMajorantL2_eq_of_isSidonBjSet`: Remark 2.4.

## Source correspondence

* `main.tex`: Remarks 2.2–2.5 (`main.tex:502-587`), Remarks 3.1–3.4 (`main.tex:868-968`), and
  Eq. (3.4) (`main.tex:904`).

## Formalization Notes

None.
-/

public section

open AddCircle Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Finset NNReal

namespace Papers.arxiv_2105_11642

section Remarks

variable {T : ℝ} [Fact (0 < T)]

private lemma smul_mem_posDefSuppSet_aux {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    {H : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))}
    (hH : H ∈ posDefSuppSet j f) {c : ℝ} (hc : 0 ≤ c) :
    c • H ∈ posDefSuppSet j f := by
  have : Fact (1 ≤ dualEvenExponent j) :=
    ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
  have hlin : ∀ k : ℤ, fourierCoeff ((c • H : Lp ℂ (dualEvenExponent j) haarAddCircle) :
      AddCircle T → ℂ) k = (c : ℂ) * fourierCoeff (H : AddCircle T → ℂ) k := by
    intro k
    have hae : (⇑(c • H : Lp ℂ (dualEvenExponent j) haarAddCircle)) =ᵐ[haarAddCircle]
        fun x ↦ (c : ℂ) * (H : AddCircle T → ℂ) x := by
      filter_upwards [Lp.coeFn_smul c H] with x hx
      simpa [Complex.real_smul] using hx
    rw [fourierCoeff_congr_ae hae, fourierCoeff.const_mul]
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hlin]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, (hH.1 k).1,
      mul_zero, zero_mul, add_zero, Complex.mul_re, sub_zero, true_and]
    exact mul_nonneg hc (hH.1 k).2
  · rw [hlin, hH.2 k hk, mul_zero]

private lemma eLpNorm_two_sq_eq_tsum_fourierCoeff_aux {u : AddCircle T → ℂ}
    (hu : MemLp u 2 haarAddCircle) :
    (eLpNorm u 2 haarAddCircle).toReal ^ 2 = ∑' n : ℤ, ‖fourierCoeff u n‖ ^ 2 := by
  have h1 : ‖hu.toLp u‖ ^ 2 = (eLpNorm u 2 haarAddCircle).toReal ^ 2 := by
    rw [Lp.norm_toLp u hu]
  rw [← h1, ← (fourierBasis (T := T)).repr.norm_map (hu.toLp u),
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _),
    Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num), Real.rpow_one]
  refine tsum_congr fun n ↦ ?_
  rw [fourierBasis_repr, fourierCoeff_congr_ae hu.coeFn_toLp]

private lemma summable_sq_fourierCoeff_aux {u : AddCircle T → ℂ}
    (hu : MemLp u 2 haarAddCircle) :
    Summable fun n : ℤ ↦ ‖fourierCoeff u n‖ ^ 2 := by
  have hmem : Memℓp ((fourierBasis (T := T)).repr (hu.toLp u) : ℤ → ℂ) 2 :=
    ((fourierBasis (T := T)).repr (hu.toLp u)).2
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hmem
  refine hmem.congr fun n ↦ ?_
  rw [fourierBasis_repr, fourierCoeff_congr_ae hu.coeFn_toLp]

/-- **Remark 2.2**: when $j = 1$, $f$ and $g$ coincide, $G$ and $F$
coincide, and the maximizer $G$ agrees almost everywhere with the $L^2$ exact majorant
$\sum_n |\widehat{f}(n)| e_n$. -/
theorem dualMaximizer_one_ae_eq_exactMajorantL2 {f : AddCircle T → ℂ}
    (hf : MemLp f 2 haarAddCircle)
    {G : Lp ℂ (dualEvenExponent 1) (haarAddCircle (T := T))}
    (hG : G ∈ dualConstraintSet 1 f)
    (hmax : ∀ H ∈ dualConstraintSet 1 f, phiFunctional (j := 1) f H ≤ phiFunctional (j := 1) f G) :
    (G : AddCircle T → ℂ) =ᵐ[haarAddCircle] exactMajorantL2 f hf := by
  have : Fact (1 ≤ dualEvenExponent 1) := ⟨by simp⟩
  have hf1 : MemLp f (specialExponent 1) haarAddCircle := by
    simpa [specialExponent_one] using hf
  have hF_eq : primalPower 1 (G : AddCircle T → ℂ) = (G : AddCircle T → ℂ) := by
    ext x
    rw [primalPower_apply, primalOfDualPointwise_def]
    simp
  have hG_maj : IsFourierMajorant f (G : AddCircle T → ℂ) := by
    rw [← hF_eq, isFourierMajorant_iff]
    refine ⟨hf1.integrable (one_le_specialExponent le_rfl),
      (memLp_primalPower le_rfl (Lp.memLp G)).integrable (one_le_specialExponent le_rfl),
      fun n ↦ ?_⟩
    obtain ⟨him, _, hle⟩ := over_majorize_maximizer le_rfl hf1 hG hmax n
    exact ⟨him, hle⟩
  have hG2 : MemLp (G : AddCircle T → ℂ) 2 haarAddCircle := by
    simpa only [dualEvenExponent_one] using Lp.memLp G
  have hnorm_G2 : (eLpNorm (G : AddCircle T → ℂ) 2 haarAddCircle).toReal =
      (eLpNorm f 2 haarAddCircle).toReal := by
    have h1 := hG.2
    rw [Lp.norm_def] at h1
    have hconj1 : dualConjugate 1 f = f := by
      ext x
      rw [dualConjugate_apply, dualOfPrimalPointwise_def, complexSign_def]
      split_ifs with hfx
      · simp [hfx]
      · simp only [Nat.cast_one, mul_one]
        norm_num
        rw [mul_div_cancel₀ (f x) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfx))]
    calc (eLpNorm (G : AddCircle T → ℂ) 2 haarAddCircle).toReal
        = (eLpNorm (G : AddCircle T → ℂ) (dualEvenExponent 1) haarAddCircle).toReal :=
            congrArg (fun p ↦ (eLpNorm (G : AddCircle T → ℂ) p haarAddCircle).toReal)
              dualEvenExponent_one.symm
      _ = (eLpNorm (dualConjugate 1 f) (dualEvenExponent 1) haarAddCircle).toReal := h1
      _ = (eLpNorm f 2 haarAddCircle).toReal := by rw [hconj1, dualEvenExponent_one]
  have hcoeff_eq : ∀ n : ℤ, fourierCoeff (G : AddCircle T → ℂ) n =
      fourierCoeff (exactMajorantL2 f hf) n := by
    intro n
    rw [fourierCoeff_exactMajorantL2 f hf n]
    have hge : ‖fourierCoeff f n‖ ≤ (fourierCoeff (G : AddCircle T → ℂ) n).re :=
      (hG_maj.2.2 n).2
    have him : (fourierCoeff (G : AddCircle T → ℂ) n).im = 0 :=
      (hG_maj.2.2 n).1
    have hsq_eq : ∑' k : ℤ, ‖fourierCoeff (G : AddCircle T → ℂ) k‖ ^ 2 =
        ∑' k : ℤ, ‖fourierCoeff f k‖ ^ 2 := by
      rw [← eLpNorm_two_sq_eq_tsum_fourierCoeff_aux hG2,
        ← eLpNorm_two_sq_eq_tsum_fourierCoeff_aux hf, hnorm_G2]
    have hdiff_zero : ∑' k : ℤ,
        (‖fourierCoeff (G : AddCircle T → ℂ) k‖ ^ 2 - ‖fourierCoeff f k‖ ^ 2) = 0 := by
      rw [(summable_sq_fourierCoeff_aux hG2).tsum_sub (summable_sq_fourierCoeff_aux hf),
        hsq_eq, sub_self]
    have hterm_nn : ∀ k : ℤ, 0 ≤ ‖fourierCoeff (G : AddCircle T → ℂ) k‖ ^ 2 -
        ‖fourierCoeff f k‖ ^ 2 := fun k ↦ by
      have hk := (hG_maj.2.2 k).2
      have hre : ‖fourierCoeff (G : AddCircle T → ℂ) k‖ =
          (fourierCoeff (G : AddCircle T → ℂ) k).re := by
        have hc : ((fourierCoeff (G : AddCircle T → ℂ) k).re : ℂ) =
            fourierCoeff (G : AddCircle T → ℂ) k :=
          Complex.ext rfl (hG_maj.2.2 k).1.symm
        conv_lhs => rw [← hc]
        rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (norm_nonneg _) hk)]
      rw [hre]
      nlinarith [norm_nonneg (fourierCoeff f k)]
    have hn_zero : ‖fourierCoeff (G : AddCircle T → ℂ) n‖ ^ 2 - ‖fourierCoeff f n‖ ^ 2 = 0 := by
      have hn_le : ‖fourierCoeff (G : AddCircle T → ℂ) n‖ ^ 2 - ‖fourierCoeff f n‖ ^ 2 ≤
          ∑' k : ℤ, (‖fourierCoeff (G : AddCircle T → ℂ) k‖ ^ 2 - ‖fourierCoeff f k‖ ^ 2) :=
        ((summable_sq_fourierCoeff_aux hG2).sub (summable_sq_fourierCoeff_aux hf)).le_tsum n
          (fun k _ ↦ hterm_nn k)
      linarith [hterm_nn n]
    have hre_norm : ‖fourierCoeff (G : AddCircle T → ℂ) n‖ =
        (fourierCoeff (G : AddCircle T → ℂ) n).re := by
      have hc : ((fourierCoeff (G : AddCircle T → ℂ) n).re : ℂ) =
          fourierCoeff (G : AddCircle T → ℂ) n := Complex.ext rfl him.symm
      conv_lhs => rw [← hc]
      rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (norm_nonneg _) hge)]
    rw [hre_norm] at hn_zero
    have hre_eq : (fourierCoeff (G : AddCircle T → ℂ) n).re = ‖fourierCoeff f n‖ := by
      nlinarith [norm_nonneg (fourierCoeff f n)]
    exact Complex.ext hre_eq him
  let u₁ : Lp ℂ 2 haarAddCircle := hG2.toLp (G : AddCircle T → ℂ)
  let u₂ : Lp ℂ 2 haarAddCircle := (memLp_exactMajorantL2 f hf).toLp (exactMajorantL2 f hf)
  have hu_eq : u₁ = u₂ := by
    apply (fourierBasis (T := T)).repr.injective
    ext n
    rw [fourierBasis_repr, fourierBasis_repr,
      fourierCoeff_congr_ae hG2.coeFn_toLp,
      fourierCoeff_congr_ae ((memLp_exactMajorantL2 f hf).coeFn_toLp), hcoeff_eq n]
  filter_upwards [hG2.coeFn_toLp, (memLp_exactMajorantL2 f hf).coeFn_toLp,
    Lp.ext_iff.mp hu_eq] with x h1 h2 h3
  rw [← h1, ← h2, h3]

/-- **Remark 3.1**: the maximizer $G \in PD^{2j}_{(g,f)}$ also
minimizes $\|H\|_{2j}$ among all $H \in PD_f^{2j}$ satisfying $\Phi_f(H) = \Phi_f(G)$. -/
theorem dualMaximizer_minimizes_norm {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle)
    {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))}
    (hG : G ∈ dualConstraintSet j f)
    (hmax : ∀ H ∈ dualConstraintSet j f, phiFunctional (j := j) f H ≤ phiFunctional (j := j) f G)
    {H : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))}
    (hH : H ∈ posDefSuppSet j f)
    (hH_phi : phiFunctional (j := j) f H = phiFunctional (j := j) f G) :
    ‖G‖ ≤ ‖H‖ := by
  have : Fact (1 ≤ dualEvenExponent j) :=
    ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
  by_cases hM0 : phiFunctional (j := j) f G = 0
  · have hG0 : ‖G‖ = 0 := by
      by_contra! hpos
      have hf_ne : eLpNorm f (specialExponent j) haarAddCircle ≠ 0 := by
        intro hz
        have hr0 : (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal = 0 := by
          have hp := eLpNorm_dualConjugate hj hf
          rw [hz, ENNReal.toReal_zero] at hp
          exact (pow_eq_zero_iff (by omega : 2 * j - 1 ≠ 0)).mp hp
        exact hpos (hG.2.trans hr0)
      obtain ⟨_, K, hK_mem, hK_pos⟩ :=
        dualConstraintSet_nonempty_of_eLpNorm_ne_zero hj hf hf_ne
      linarith [hmax K hK_mem]
    rw [hG0]; exact norm_nonneg H
  · have hM_pos : 0 < phiFunctional (j := j) f G :=
      lt_of_le_of_ne (phiFunctional_nonneg f hG.1.1) (Ne.symm hM0)
    have hH_pos : 0 < ‖H‖ := by
      by_contra! hle
      have hH0 : H = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg H))
      rw [hH0, phiFunctional_zero] at hH_phi
      linarith
    set r₀ : ℝ := (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal
    have hr₀_eq : r₀ = ‖G‖ := hG.2.symm
    have hr₀_pos : 0 < r₀ := by
      rw [hr₀_eq]
      by_contra! hle
      have hG0 : G = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg G))
      rw [hG0, phiFunctional_zero] at hM_pos
      linarith
    let H' : Lp ℂ (dualEvenExponent j) haarAddCircle := (r₀ / ‖H‖) • H
    have hH'_mem : H' ∈ dualConstraintSet j f := by
      refine ⟨smul_mem_posDefSuppSet_aux hj hH (div_nonneg hr₀_pos.le hH_pos.le), ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr₀_pos.le hH_pos.le),
        div_mul_cancel₀ _ hH_pos.ne']
    have hle := hmax H' hH'_mem
    have hH'_phi : phiFunctional (j := j) f H' = (r₀ / ‖H‖) * phiFunctional (j := j) f G := by
      dsimp [H']; rw [phiFunctional_smul hj (c := r₀ / ‖H‖), hH_phi]
    rw [hH'_phi] at hle
    have h1 : r₀ / ‖H‖ ≤ 1 := (mul_le_iff_le_one_left hM_pos).mp hle
    rw [← hr₀_eq]
    exact (div_le_one hH_pos).mp h1

/-- **Norm Ratio (Eq. (3.4), Remark 3.2, `main.tex:904`)**: for a nontrivial
function $f$ with dual maximizer $G$, the ratio $r := \|G\|_{2j}^{2j} / \Phi_f(G)$ satisfies
$r \ge 1$. -/
theorem normRatio_ge_one {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle)
    {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))}
    (hG : G ∈ dualConstraintSet j f)
    (hM_pos : 0 < phiFunctional (j := j) f G) :
    1 ≤ ‖G‖ ^ (2 * j) / phiFunctional (j := j) f G :=
  (one_le_div hM_pos).mpr (phiFunctional_maximizer_le_norm_pow hj hf hG)

/-- **Remark 3.2 — Lower bound for all $L^p$ majorants**: any
$J \in L^{2j/(2j-1)}(\mathbb{T}_T)$ that majorizes $f$ satisfies
$\|J\|_{2j/(2j-1)} \ge \Phi_f(G) / \|G\|_{2j}$, and $F' := r^{-1} (G\overline{G})^{j-1}G$
(where $r = \|G\|_{2j}^{2j} / \Phi_f(G)$) achieves equality and majorizes $f$. -/
theorem minimalMajorant_characterization {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle)
    {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))}
    (hG : G ∈ dualConstraintSet j f)
    (hmax : ∀ H ∈ dualConstraintSet j f, phiFunctional (j := j) f H ≤ phiFunctional (j := j) f G)
    (hM_pos : 0 < phiFunctional (j := j) f G) :
    let r : ℝ := ‖G‖ ^ (2 * j) / phiFunctional (j := j) f G
    let F' : AddCircle T → ℂ := fun x ↦ ((r⁻¹ : ℝ) : ℂ) * primalPower j (G : AddCircle T → ℂ) x
    IsFourierMajorant f F' ∧
      (eLpNorm F' (specialExponent j) haarAddCircle).toReal =
        phiFunctional (j := j) f G / ‖G‖ ∧
      ∀ J : AddCircle T → ℂ, MemLp J (specialExponent j) haarAddCircle →
        IsFourierMajorant f J →
        phiFunctional (j := j) f G / ‖G‖ ≤
          (eLpNorm J (specialExponent j) haarAddCircle).toReal := by
  intro r F'
  have : Fact (1 ≤ dualEvenExponent j) :=
    ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
  have hr_ge : 1 ≤ r := normRatio_ge_one hj hf hG hM_pos
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
  have hG_pos : 0 < ‖G‖ := by
    by_contra! hle
    have hG0 : G = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg G))
    rw [hG0, phiFunctional_zero] at hM_pos
    linarith
  have hF_mem := memLp_primalPower hj (Lp.memLp G)
  have hF'_maj : IsFourierMajorant f F' := by
    rw [isFourierMajorant_iff]
    refine ⟨hf.integrable (one_le_specialExponent hj),
      (hF_mem.integrable (one_le_specialExponent hj)).const_mul _, fun n ↦ ?_⟩
    obtain ⟨him, hover, _⟩ := over_majorize_maximizer hj hf hG hmax n
    rw [fourierCoeff.const_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      him, mul_zero, zero_mul, add_zero,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine ⟨rfl, ?_⟩
    have h1 := hover hM_pos
    rw [inv_mul_eq_div, le_div_iff₀ hr_pos, mul_comm _ r]
    exact h1
  have hF'_norm : (eLpNorm F' (specialExponent j) haarAddCircle).toReal =
      phiFunctional (j := j) f G / ‖G‖ := by
    have hF'_eq : F' = ((r⁻¹ : ℝ) : ℂ) • primalPower j (G : AddCircle T → ℂ) := rfl
    rw [hF'_eq, eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm,
      ENNReal.coe_toReal, Complex.nnNorm_real, Real.nnNorm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      NNReal.coe_mk, eLpNorm_primalPower hj (Lp.memLp G), ← Lp.norm_def]
    have h2j_eq : ‖G‖ ^ (2 * j) = ‖G‖ ^ (2 * j - 1) * ‖G‖ := by
      rw [← pow_succ]; congr 1; omega
    dsimp [r]
    rw [h2j_eq]
    field_simp [hG_pos.ne', hM_pos.ne']
  refine ⟨hF'_maj, hF'_norm, fun J hJ hJ_maj ↦ ?_⟩
  have hphi_le_J : phiFunctional (j := j) f G ≤
      (eLpNorm J (specialExponent j) haarAddCircle).toReal * ‖G‖ := by
    have hsummJ := summable_and_tsum_norm_fourierCoeff_mul_re_le hj hJ (Lp.memLp G)
      ((isPosDefLp_iff_isFourierMajorant hj G).mp hG.1.1)
    have hsummf := summable_and_tsum_norm_fourierCoeff_mul_re_le hj hf (Lp.memLp G)
      ((isPosDefLp_iff_isFourierMajorant hj G).mp hG.1.1)
    calc phiFunctional (j := j) f G
        = ∑' n : ℤ, ‖fourierCoeff f n‖ * (fourierCoeff (G : AddCircle T → ℂ) n).re :=
          phiFunctional_apply f G
      _ ≤ ∑' n : ℤ, ‖fourierCoeff J n‖ * (fourierCoeff (G : AddCircle T → ℂ) n).re := by
          refine hsummf.1.tsum_le_tsum (fun n ↦ ?_) hsummJ.1
          have hfn_le_Jn : ‖fourierCoeff f n‖ ≤ ‖fourierCoeff J n‖ := by
            have hre_J : ((fourierCoeff J n).re : ℂ) = fourierCoeff J n :=
              Complex.ext rfl (hJ_maj.2.2 n).1.symm
            rw [← hre_J, Complex.norm_real,
              Real.norm_of_nonneg (le_trans (norm_nonneg _) (hJ_maj.2.2 n).2)]
            exact (hJ_maj.2.2 n).2
          exact mul_le_mul_of_nonneg_right hfn_le_Jn (hG.1.1 n).2
      _ ≤ (eLpNorm J (specialExponent j) haarAddCircle).toReal *
            (eLpNorm G (dualEvenExponent j) haarAddCircle).toReal := hsummJ.2
      _ = (eLpNorm J (specialExponent j) haarAddCircle).toReal * ‖G‖ := by rw [Lp.norm_def]
  exact (div_le_iff₀ hG_pos).mpr hphi_le_J

/-- **Remark 3.3**: when $r = \|G\|_{2j}^{2j} / \Phi_f(G) > 1$, the
minimal majorant $F'$ satisfies $\|F'\|_p < \|f\|_p$, and for every nontrivial $H \in L^p$ with
$\widehat{H} \ge 0$, there exists $c > 0$ such that $F' + c H$ is another majorant of $f$ with
the exact same $L^p$ norm as $f$. -/
theorem exists_same_norm_majorant_add_of_normRatio_gt_one {j : ℕ} (hj : 1 ≤ j)
    {f : AddCircle T → ℂ} (hf : MemLp f (specialExponent j) haarAddCircle)
    {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))}
    (hG : G ∈ dualConstraintSet j f)
    (hmax : ∀ H ∈ dualConstraintSet j f, phiFunctional (j := j) f H ≤ phiFunctional (j := j) f G)
    (hM_pos : 0 < phiFunctional (j := j) f G)
    (hr_gt : 1 < ‖G‖ ^ (2 * j) / phiFunctional (j := j) f G)
    {H : AddCircle T → ℂ} (hH : MemLp H (specialExponent j) haarAddCircle)
    (hH_pd : IsFourierMajorant H H)
    (hH_ne : eLpNorm H (specialExponent j) haarAddCircle ≠ 0) :
    let r : ℝ := ‖G‖ ^ (2 * j) / phiFunctional (j := j) f G
    let F' : AddCircle T → ℂ := fun x ↦ ((r⁻¹ : ℝ) : ℂ) * primalPower j (G : AddCircle T → ℂ) x
    ∃ c : ℝ, 0 < c ∧
      IsFourierMajorant f (fun x ↦ F' x + (c : ℂ) * H x) ∧
      eLpNorm (fun x ↦ F' x + (c : ℂ) * H x) (specialExponent j) haarAddCircle =
        eLpNorm f (specialExponent j) haarAddCircle := by
  intro r F'
  have : Fact (1 ≤ dualEvenExponent j) :=
    ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
  have : Fact (1 ≤ specialExponent j) := ⟨one_le_specialExponent hj⟩
  obtain ⟨hF'_maj, hF'_norm, _⟩ := minimalMajorant_characterization hj hf hG hmax hM_pos
  have hF_mem := memLp_primalPower hj (Lp.memLp G)
  have hF'_mem : MemLp F' (specialExponent j) haarAddCircle := hF_mem.const_mul _
  have hG_pos : 0 < ‖G‖ := by
    by_contra! hle
    have hG0 : G = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg G))
    rw [hG0, phiFunctional_zero] at hM_pos
    linarith
  have hF'_lt_f : (eLpNorm F' (specialExponent j) haarAddCircle).toReal <
      (eLpNorm f (specialExponent j) haarAddCircle).toReal := by
    have hnorm_f : (eLpNorm f (specialExponent j) haarAddCircle).toReal = ‖G‖ ^ (2 * j - 1) := by
      rw [← eLpNorm_dualConjugate hj hf, ← hG.2]
    rw [hF'_norm, hnorm_f, div_lt_iff₀ hG_pos]
    have h1 : phiFunctional (j := j) f G < ‖G‖ ^ (2 * j) := (one_lt_div hM_pos).mp hr_gt
    have h2 : ‖G‖ ^ (2 * j - 1) * ‖G‖ = ‖G‖ ^ (2 * j) := by
      rw [← pow_succ]; congr 1; omega
    linarith
  let u : Lp ℂ (specialExponent j) haarAddCircle := hF'_mem.toLp F'
  let v : Lp ℂ (specialExponent j) haarAddCircle := hH.toLp H
  let ψ : ℝ → ℝ := fun c ↦ ‖u + c • v‖
  have hψ_eq : ∀ c : ℝ,
      (eLpNorm (fun x ↦ F' x + (c : ℂ) * H x) (specialExponent j) haarAddCircle).toReal = ψ c := by
    intro c
    dsimp [ψ]
    rw [Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [Lp.coeFn_add u (c • v), Lp.coeFn_smul c v,
      hF'_mem.coeFn_toLp, hH.coeFn_toLp] with x hadd hsm h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul] at hadd hsm ⊢
    rw [hadd, hsm, h1, h2]
  have hψ_cont : Continuous ψ :=
    continuous_norm.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hv_norm : ‖v‖ = (eLpNorm H (specialExponent j) haarAddCircle).toReal := by
    dsimp [v]; rw [Lp.norm_def, eLpNorm_congr_ae hH.coeFn_toLp]
  have hu_norm : ‖u‖ = (eLpNorm F' (specialExponent j) haarAddCircle).toReal := by
    dsimp [u]; rw [Lp.norm_def, eLpNorm_congr_ae hF'_mem.coeFn_toLp]
  have hH_pos : 0 < ‖v‖ := by
    rw [hv_norm]; exact ENNReal.toReal_pos hH_ne hH.eLpNorm_lt_top.ne
  let c₁ : ℝ := ((eLpNorm f (specialExponent j) haarAddCircle).toReal + ‖u‖ + 1) / ‖v‖
  have hc₁_pos : 0 < c₁ := by
    have hf_nn : 0 ≤ (eLpNorm f (specialExponent j) haarAddCircle).toReal := ENNReal.toReal_nonneg
    exact div_pos (by linarith [norm_nonneg u]) hH_pos
  have hψ_c₁ : (eLpNorm f (specialExponent j) haarAddCircle).toReal ≤ ψ c₁ := by
    have htri : ‖c₁ • v‖ ≤ ψ c₁ + ‖u‖ := by
      have heq : c₁ • v = (u + c₁ • v) - u := by module
      rw [heq]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg hc₁_pos.le] at htri
    have hmul : c₁ * ‖v‖ = (eLpNorm f (specialExponent j) haarAddCircle).toReal + ‖u‖ + 1 :=
      div_mul_cancel₀ _ hH_pos.ne'
    linarith
  have hψ0 : ψ 0 < (eLpNorm f (specialExponent j) haarAddCircle).toReal := by
    rw [← hψ_eq 0]
    simpa using hF'_lt_f
  obtain ⟨c, hc_mem, hc_val⟩ := intermediate_value_Icc hc₁_pos.le hψ_cont.continuousOn
    ⟨hψ0.le, hψ_c₁⟩
  have hc_pos : 0 < c := by
    rcases eq_or_lt_of_le hc_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  refine ⟨c, hc_pos, ?_, ?_⟩
  · rw [isFourierMajorant_iff]
    refine ⟨hf.integrable (one_le_specialExponent hj),
      ((hF'_mem.add (hH.const_mul (c : ℂ))).integrable (one_le_specialExponent hj)), fun n ↦ ?_⟩
    have hF'H_fc : fourierCoeff (fun x ↦ F' x + (c : ℂ) * H x) n =
        fourierCoeff F' n + (c : ℂ) * fourierCoeff H n := by
      change fourierCoeff (F' + fun x ↦ (c : ℂ) * H x) n = _
      rw [fourierCoeff.add (hF'_mem.integrable (one_le_specialExponent hj))
        ((hH.integrable (one_le_specialExponent hj)).const_mul _),
        Pi.add_apply, fourierCoeff.const_mul, fourierCoeff.const_mul]
    rw [hF'H_fc]
    have hH_re : ((fourierCoeff H n).re : ℂ) = fourierCoeff H n :=
      Complex.ext rfl (hH_pd.2.2 n).1.symm
    have hH_nn : 0 ≤ (fourierCoeff H n).re := by
      have h1 := (hH_pd.2.2 n).2
      rw [← hH_re] at h1
      simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re] at h1
      linarith [(abs_le.mp h1).1]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      (hH_pd.2.2 n).1, mul_zero, zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero]
    exact ⟨(hF'_maj.2.2 n).1, by linarith [(hF'_maj.2.2 n).2, mul_nonneg hc_pos.le hH_nn]⟩
  · have hmem_c : MemLp (fun x ↦ F' x + (c : ℂ) * H x) (specialExponent j) haarAddCircle :=
      hF'_mem.add (hH.const_mul (c : ℂ))
    rw [← ENNReal.ofReal_toReal hmem_c.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
      hψ_eq c, hc_val]

/-- **Remark 3.4**: in the unconstrained norm minimization
over $\{H \in PD^{2j} \mid \Phi_f(H) = M\}$, any minimizer $G$ automatically satisfies
$\widehat{G}(n) = 0$ whenever $\widehat{f}(n) = 0$. -/
theorem fourierCoeff_eq_zero_of_unconstrained_minimizer {j : ℕ} (hj : 1 ≤ j)
    {f : AddCircle T → ℂ}
    {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))}
    (hG : G ∈ posDefSet j T)
    (hmin : ∀ H ∈ posDefSet j T,
      phiFunctional (j := j) f H = phiFunctional (j := j) f G → ‖G‖ ≤ ‖H‖)
    {n : ℤ} (hfn : fourierCoeff f n = 0) :
    fourierCoeff (G : AddCircle T → ℂ) n = 0 := by
  have h1le_2j : (1 : ℝ≥0∞) ≤ dualEvenExponent j := by
    rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)
  have : Fact (1 ≤ dualEvenExponent j) := ⟨h1le_2j⟩
  set c : ℝ := (fourierCoeff (G : AddCircle T → ℂ) n).re
  have hc_nn : 0 ≤ c := (hG n).2
  have him : (fourierCoeff (G : AddCircle T → ℂ) n).im = 0 := (hG n).1
  suffices hc0 : c = 0 by exact Complex.ext hc0 him
  by_contra hc_ne
  have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc_ne)
  let G₀ : Lp ℂ (dualEvenExponent j) haarAddCircle := G - c • fourierLp (T := T) j n
  have hlin_all : ∀ k : ℤ, fourierCoeff (G₀ : AddCircle T → ℂ) k =
      fourierCoeff (G : AddCircle T → ℂ) k -
        (c : ℂ) * fourierCoeff (fourierLp (T := T) j n : AddCircle T → ℂ) k := by
    intro k
    have hae : (G₀ : AddCircle T → ℂ) =ᵐ[haarAddCircle]
        (G : AddCircle T → ℂ) +
          fun x ↦ (-c : ℂ) * (fourierLp (T := T) j n : AddCircle T → ℂ) x := by
      filter_upwards [Lp.coeFn_sub G (c • fourierLp j n), Lp.coeFn_smul c (fourierLp j n)]
        with x hsub hsm
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul] at hsub hsm ⊢
      rw [hsub, hsm]
      ring
    rw [fourierCoeff_congr_ae hae,
      fourierCoeff.add ((Lp.memLp G).integrable h1le_2j)
        (((Lp.memLp (fourierLp j n)).integrable h1le_2j).const_mul _),
      Pi.add_apply, fourierCoeff.const_mul]
    ring
  have hG₀_pd : G₀ ∈ posDefSet j T := by
    intro k
    rw [hlin_all k, fourierCoeff_congr_ae (fourierLp_coeFn j n), fourierCoeff_fourier,
      Pi.single_apply]
    by_cases hkn : k = n
    · subst hkn; simp [c, him]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn)]
      simp [(hG k).1, (hG k).2]
  have hG₀_phi : phiFunctional (j := j) f G₀ = phiFunctional (j := j) f G := by
    rw [phiFunctional_apply, phiFunctional_apply]
    congr 1; ext k
    by_cases hkn : k = n
    · subst hkn; simp [hfn]
    · rw [hlin_all k, fourierCoeff_congr_ae (fourierLp_coeFn j n), fourierCoeff_fourier,
        Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hkn)]
      simp
  have hG_le_G₀ : ‖G‖ ≤ ‖G₀‖ := hmin G₀ hG₀_pd hG₀_phi
  have hderiv0 := hasDerivAt_norm_add_smul_fourier hj G₀ n
  have hF₀_pd := isFourierMajorant_primalPower_self hj (Lp.memLp G₀)
    ((isPosDefLp_iff_isFourierMajorant hj G₀).mp hG₀_pd)
  have hd0_nn : 0 ≤ 2 * (j : ℝ) * (fourierCoeff (primalPower j (G₀ : AddCircle T → ℂ)) n).re :=
    mul_nonneg (by positivity) (hF₀_pd.re_fourierCoeff_nonneg n)
  let φ : ℝ → ℝ := fun t ↦ ‖G₀ + t • fourierLp (T := T) j n‖ ^ (2 * j)
  have hφ_conv : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only [φ]
    have heq : G₀ + (a • t₁ + b • t₂) • fourierLp (T := T) j n =
        a • (G₀ + t₁ • fourierLp (T := T) j n) + b • (G₀ + t₂ • fourierLp (T := T) j n) := by
      simp only [smul_eq_mul]
      calc G₀ + (a * t₁ + b * t₂) • fourierLp (T := T) j n
          = (a + b) • G₀ + (a * t₁ + b * t₂) • fourierLp (T := T) j n := by rw [hab, one_smul]
        _ = a • (G₀ + t₁ • fourierLp (T := T) j n) + b • (G₀ + t₂ • fourierLp (T := T) j n) := by
            module
    have htri : ‖G₀ + (a • t₁ + b • t₂) • fourierLp (T := T) j n‖ ≤
        a * ‖G₀ + t₁ • fourierLp (T := T) j n‖ + b * ‖G₀ + t₂ • fourierLp (T := T) j n‖ := by
      rw [heq]
      calc ‖a • (G₀ + t₁ • fourierLp (T := T) j n) + b • (G₀ + t₂ • fourierLp (T := T) j n)‖
          ≤ ‖a • (G₀ + t₁ • fourierLp (T := T) j n)‖ +
              ‖b • (G₀ + t₂ • fourierLp (T := T) j n)‖ := norm_add_le _ _
        _ = a * ‖G₀ + t₁ • fourierLp (T := T) j n‖ +
              b * ‖G₀ + t₂ • fourierLp (T := T) j n‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hpow_conv := (Even.convexOn_pow (n := 2 * j) ⟨j, two_mul j⟩).2
      (mem_univ ‖G₀ + t₁ • fourierLp (T := T) j n‖)
      (mem_univ ‖G₀ + t₂ • fourierLp (T := T) j n‖) ha hb hab
    simp only [smul_eq_mul] at hpow_conv ⊢
    exact (pow_le_pow_left₀ (norm_nonneg _) htri (2 * j)).trans hpow_conv
  have hGc_eq : G₀ + c • fourierLp (T := T) j n = G := by dsimp [G₀]; module
  have h0_le_c : φ 0 ≤ φ c := by
    have hlim : Tendsto (slope φ 0) (𝓝[>] 0)
        (𝓝 (2 * (j : ℝ) * (fourierCoeff (primalPower j (G₀ : AddCircle T → ℂ)) n).re)) := by
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv0).mono_left
        (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hx)
      refine h0.congr fun t ↦ ?_
      simp only [slope_def_field, zero_add, sub_zero, smul_eq_mul, div_eq_inv_mul]
      rfl
    have hslope_le : 2 * (j : ℝ) * (fourierCoeff (primalPower j (G₀ : AddCircle T → ℂ)) n).re ≤
        slope φ 0 c := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hc_pos] with t ht
      have hsec := hφ_conv.secant_mono_aux1 (mem_univ (0 : ℝ)) (mem_univ c) ht.1 ht.2
      simp only [slope_def_field, sub_zero]
      exact (div_le_div_iff₀ ht.1 hc_pos).mpr (by linarith)
    rw [slope_def_field, sub_zero] at hslope_le
    have h1 := (le_div_iff₀ hc_pos).mp hslope_le
    linarith [mul_nonneg hd0_nn hc_pos.le]
  have hG₀_le_G : ‖G₀‖ ≤ ‖G‖ := by
    have h1 : ‖G₀‖ ^ (2 * j) ≤ ‖G‖ ^ (2 * j) := by
      simpa [φ, hGc_eq] using h0_le_c
    exact (pow_le_pow_iff_left₀ (norm_nonneg G₀) (norm_nonneg G) (by omega : 2 * j ≠ 0)).mp h1
  have hnorm_eq : ‖G₀‖ = ‖G‖ := le_antisymm hG₀_le_G hG_le_G₀
  have hG₀_ne_G : G₀ ≠ G := by
    intro heq
    have hc0' : c • fourierLp (T := T) j n = 0 := by
      have : G - G₀ = c • fourierLp (T := T) j n := by dsimp [G₀]; module
      rw [heq, sub_self] at this
      exact this.symm
    have hnorm0 : ‖c • fourierLp (T := T) j n‖ = 0 := by rw [hc0', norm_zero]
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, norm_fourierLp hj, mul_one] at hnorm0
    linarith
  have hG_pos : 0 < ‖G‖ := by
    by_contra! hle
    have hG0 : G = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg G))
    have hG₀0 : G₀ = 0 := norm_eq_zero.mp (hnorm_eq.trans (le_antisymm hle (norm_nonneg G)))
    exact hG₀_ne_G (hG₀0.trans hG0.symm)
  have h2j_gt1 : (1 : ℝ≥0∞) < dualEvenExponent j := by
    rw [dualEvenExponent_def]; exact_mod_cast (show 1 < 2 * j by omega)
  let : UniformConvexSpace (Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))) :=
    Lp.uniformConvexSpace h2j_gt1 (dualEvenExponent_ne_top j)
  have hdiff_pos : 0 < ‖‖G‖⁻¹ • G₀ - ‖G‖⁻¹ • G‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG_pos.le)]
    exact mul_pos (inv_pos.mpr hG_pos) (norm_sub_pos_iff.mpr hG₀_ne_G)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    UniformConvexSpace.uniform_convex (E := Lp ℂ (dualEvenExponent j)
      (haarAddCircle (T := T))) hdiff_pos
  have hsum_norm : ‖‖G‖⁻¹ • G₀ + ‖G‖⁻¹ • G‖ ≤ 2 - δ := by
    refine hδ ?_ ?_ le_rfl
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG_pos.le), ← hnorm_eq,
        inv_mul_cancel₀ (hnorm_eq.symm ▸ hG_pos.ne')]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG_pos.le), inv_mul_cancel₀ hG_pos.ne']
  have hmid : (1 / 2 : ℝ) • G₀ + (1 / 2 : ℝ) • G = G₀ + (c / 2) • fourierLp (T := T) j n := by
    rw [← hGc_eq]; module
  have hstrict : ‖G₀ + (c / 2) • fourierLp (T := T) j n‖ < ‖G₀‖ := by
    rw [← hmid, hnorm_eq]
    have hsm : (1 / 2 : ℝ) • (‖G‖⁻¹ • G₀ + ‖G‖⁻¹ • G) =
        ‖G‖⁻¹ • ((1 / 2 : ℝ) • G₀ + (1 / 2 : ℝ) • G) := by module
    have hhalf_norm : ‖(1 / 2 : ℝ) • (‖G‖⁻¹ • G₀ + ‖G‖⁻¹ • G)‖ ≤ 1 - δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    rw [hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG_pos.le)] at hhalf_norm
    have hmul_lt : ‖G‖⁻¹ * ‖(1 / 2 : ℝ) • G₀ + (1 / 2 : ℝ) • G‖ < ‖G‖⁻¹ * ‖G‖ := by
      rw [inv_mul_cancel₀ hG_pos.ne']
      linarith
    exact lt_of_mul_lt_mul_left hmul_lt (inv_nonneg.mpr hG_pos.le)
  have hhalf_pos : 0 < c / 2 := half_pos hc_pos
  have hφ_half_lt : φ (c / 2) < φ 0 := by
    dsimp [φ]
    simp only [zero_smul, add_zero]
    exact pow_lt_pow_left₀ hstrict (norm_nonneg _) (by omega)
  have hlim : Tendsto (slope φ 0) (𝓝[>] 0)
      (𝓝 (2 * (j : ℝ) * (fourierCoeff (primalPower j (G₀ : AddCircle T → ℂ)) n).re)) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv0).mono_left
      (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hx)
    refine h0.congr fun t ↦ ?_
    simp only [slope_def_field, zero_add, sub_zero, smul_eq_mul, div_eq_inv_mul]
    rfl
  have hslope_half : 2 * (j : ℝ) * (fourierCoeff (primalPower j (G₀ : AddCircle T → ℂ)) n).re ≤
      slope φ 0 (c / 2) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hhalf_pos] with t ht
    have hsec := hφ_conv.secant_mono_aux1 (mem_univ (0 : ℝ)) (mem_univ (c / 2)) ht.1 ht.2
    simp only [slope_def_field, sub_zero]
    exact (div_le_div_iff₀ ht.1 hhalf_pos).mpr (by linarith)
  rw [slope_def_field, sub_zero] at hslope_half
  have h1 := (le_div_iff₀ hhalf_pos).mp hslope_half
  linarith [mul_nonneg hd0_nn hhalf_pos.le]

private lemma one_lt_specialExponent_of_one_le {j : ℕ} (hj : 1 ≤ j) :
    (1 : ℝ≥0∞) < specialExponent j := by
  rw [← ENNReal.ofReal_toReal (specialExponent_ne_top hj), ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr ?_
  rw [specialExponent_toReal hj]
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  rw [one_lt_div (by linarith : (0 : ℝ) < 2 * (j : ℝ) - 1)]
  linarith

private lemma specialExponent_conjExponent_eq {j : ℕ} (hj : 1 ≤ j) :
    (specialExponent j).conjExponent = dualEvenExponent j := by
  have hp_gt1 : (1 : ℝ≥0∞) < specialExponent j := one_lt_specialExponent_of_one_le hj
  have hp_top : specialExponent j ≠ ∞ := specialExponent_ne_top hj
  have hsub_ne : specialExponent j - 1 ≠ 0 := (tsub_pos_iff_lt.mpr hp_gt1).ne'
  have hq_top : (specialExponent j).conjExponent ≠ ∞ := by
    change 1 + (specialExponent j - 1)⁻¹ ≠ ∞
    rw [ne_eq, ENNReal.add_eq_top]
    push Not
    exact ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hsub_ne⟩
  rw [← ENNReal.ofReal_toReal hq_top]
  have hq_real : (specialExponent j).conjExponent.toReal =
      1 + ((specialExponent j).toReal - 1)⁻¹ := by
    change (1 + (specialExponent j - 1)⁻¹).toReal = 1 + ((specialExponent j).toReal - 1)⁻¹
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hsub_ne),
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hp_gt1.le hp_top,
      ENNReal.toReal_one]
  rw [hq_real, specialExponent_toReal hj]
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have hden : (2 * (j : ℝ) - 1) ≠ 0 := by linarith
  have hval : 1 + (2 * (j : ℝ) / (2 * (j : ℝ) - 1) - 1)⁻¹ = ((2 * j : ℕ) : ℝ) := by
    field_simp [hden]
    push_cast
    ring
  rw [hval, ENNReal.ofReal_natCast, dualEvenExponent_def]

/-- **Remark 2.3**: if the $L^2$ exact majorant $G_0 = \text{exactMajorantL2}(g)$
has the same $L^{2j}$ norm as $g$, then $G_0$ (viewed in $L^{2j}$) is the unique maximizer in
Theorem 2.1. -/
theorem dualMaximizer_eq_exactMajorantL2_of_eLpNorm_eq {j : ℕ} (hj : 1 ≤ j)
    {f : AddCircle T → ℂ} (hf : MemLp f (specialExponent j) haarAddCircle)
    (hg2 : MemLp (dualConjugate j f) 2 haarAddCircle)
    (hg_maj_mem : MemLp (exactMajorantL2 (dualConjugate j f) hg2)
      (dualEvenExponent j) haarAddCircle)
    (hg_norm_eq : eLpNorm (exactMajorantL2 (dualConjugate j f) hg2)
        (dualEvenExponent j) haarAddCircle =
      eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle) :
    hg_maj_mem.toLp (exactMajorantL2 (dualConjugate j f) hg2) ∈ dualConstraintSet j f ∧
      ∀ H ∈ dualConstraintSet j f,
        phiFunctional (j := j) f H ≤
          phiFunctional (j := j) f (hg_maj_mem.toLp (exactMajorantL2 (dualConjugate j f) hg2)) := by
  have : Fact (1 ≤ dualEvenExponent j) :=
    ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
  set G₀ : Lp ℂ (dualEvenExponent j) haarAddCircle :=
    hg_maj_mem.toLp (exactMajorantL2 (dualConjugate j f) hg2)
  have hg_mem : MemLp (dualConjugate j f) (specialExponent j).conjExponent haarAddCircle :=
    (specialExponent_conjExponent_eq hj).symm ▸ memLp_dualConjugate hj hf
  have hG₀_ae : (G₀ : AddCircle T → ℂ) =ᵐ[haarAddCircle]
      exactMajorantL2 (dualConjugate j f) hg2 :=
    MemLp.coeFn_toLp _
  have hG₀_pd : IsPosDefLp j G₀ := by
    intro n
    rw [fourierCoeff_congr_ae hG₀_ae, fourierCoeff_exactMajorantL2 _ hg2 n]
    simp
  set r₀ : ℝ := (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal
  have hG₀_norm : ‖G₀‖ = r₀ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hG₀_ae, hg_norm_eq]
  have hphi_ge : r₀ ^ (2 * j) ≤ phiFunctional (j := j) f G₀ := by
    have hparseval := tendsto_sum_fourierCoeff_mul_conj (T := T)
      (one_lt_specialExponent_of_one_le hj) (specialExponent_ne_top hj) hf hg_mem
    have hre_tend := Complex.continuous_re.continuousAt.tendsto.comp hparseval
    have hint_eq : (∫ x : AddCircle T,
        f x * starRingEnd ℂ (dualConjugate j f x) ∂haarAddCircle).re = r₀ ^ (2 * j) := by
      have hpt : ∀ x : AddCircle T,
          f x * starRingEnd ℂ (dualConjugate j f x) =
            ((‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) : ℝ) : ℂ) := by
        intro x
        rw [dualConjugate_apply, dualOfPrimalPointwise_def, complexSign_def]
        split_ifs with hfx
        · rw [hfx]
          have hpos : (0 : ℝ) < (2 * (j : ℝ)) / (2 * (j : ℝ) - 1) := by
            have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
            exact div_pos (by positivity) (by linarith)
          simp [Real.zero_rpow hpos.ne']
        · rw [starRingEnd_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
            map_div₀, Complex.conj_ofReal, ← mul_assoc, mul_div_assoc',
            Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfx)),
            ← Complex.ofReal_mul, mul_comm ‖f x‖,
            ← Real.rpow_add_one (norm_pos_iff.mpr hfx).ne']
          congr 2
          have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
          field_simp [show (2 * (j : ℝ) - 1) ≠ 0 by linarith]
          ring
      simp_rw [hpt]
      have hre_int : (∫ x : AddCircle T,
          ((‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) : ℝ) : ℂ) ∂haarAddCircle).re =
          ∫ x : AddCircle T, ‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) ∂haarAddCircle := by
        have hint_r : Integrable (fun x : AddCircle T ↦
            ‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1))) haarAddCircle := by
          have h1 := hf.integrable_norm_rpow
            (specialExponent_ne_zero hj) (specialExponent_ne_top hj)
          rw [specialExponent_toReal hj] at h1
          exact h1
        have hcomm := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint_r)
        change Complex.reCLM (∫ x : AddCircle T,
          Complex.ofRealCLM (‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1))) ∂haarAddCircle) = _
        rw [← hcomm]
        rfl
      rw [hre_int]
      have hfp := hf.eLpNorm_eq_integral_rpow_norm
        (specialExponent_ne_zero hj) (specialExponent_ne_top hj)
      rw [specialExponent_toReal hj] at hfp
      have hfp_r := congrArg ENNReal.toReal hfp
      rw [ENNReal.toReal_ofReal
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)] at hfp_r
      have hj_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
        have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
        linarith
      have hpow_f : (eLpNorm f (specialExponent j) haarAddCircle).toReal ^
          ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) =
          ∫ x : AddCircle T, ‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) ∂haarAddCircle := by
        rw [hfp_r, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
          inv_mul_cancel₀ (div_ne_zero (by positivity) hj_pos.ne'), Real.rpow_one]
      rw [← hpow_f, ← eLpNorm_dualConjugate hj hf]
      dsimp [r₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hj_pos.ne']
    rw [hint_eq] at hre_tend
    refine le_of_tendsto hre_tend (Eventually.of_forall fun N ↦ ?_)
    have hsumm_phi := (summable_and_tsum_norm_fourierCoeff_mul_re_le hj hf (Lp.memLp G₀)
      ((isPosDefLp_iff_isFourierMajorant hj G₀).mp hG₀_pd)).1
    calc (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          fourierCoeff f n * starRingEnd ℂ (fourierCoeff (dualConjugate j f) n)).re
        = ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
            (fourierCoeff f n * starRingEnd ℂ (fourierCoeff (dualConjugate j f) n)).re := by
          rw [Complex.re_sum]
      _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
            ‖fourierCoeff f n‖ * (fourierCoeff (G₀ : AddCircle T → ℂ) n).re := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [fourierCoeff_congr_ae hG₀_ae, fourierCoeff_exactMajorantL2 _ hg2 n, Complex.ofReal_re]
          calc (fourierCoeff f n * starRingEnd ℂ (fourierCoeff (dualConjugate j f) n)).re
              ≤ ‖fourierCoeff f n * starRingEnd ℂ (fourierCoeff (dualConjugate j f) n)‖ :=
                Complex.re_le_norm _
            _ = ‖fourierCoeff f n‖ * ‖fourierCoeff (dualConjugate j f) n‖ := by
                rw [norm_mul, RCLike.norm_conj]
      _ ≤ phiFunctional (j := j) f G₀ := by
          rw [phiFunctional_apply]
          exact hsumm_phi.sum_le_tsum _ fun n _ ↦ mul_nonneg (norm_nonneg _) (hG₀_pd n).2
  have hphi_le : phiFunctional (j := j) f G₀ ≤ r₀ ^ (2 * j) := by
    calc phiFunctional (j := j) f G₀
        ≤ (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖G₀‖ :=
          phiFunctional_le hj hf hG₀_pd
      _ = r₀ ^ (2 * j - 1) * r₀ := by
          rw [← eLpNorm_dualConjugate hj hf, hG₀_norm]
      _ = r₀ ^ (2 * j) := by rw [← pow_succ]; congr 1; omega
  have hphi_eq : phiFunctional (j := j) f G₀ = r₀ ^ (2 * j) := le_antisymm hphi_le hphi_ge
  have hG₀_supp : ∀ n : ℤ, fourierCoeff f n = 0 → fourierCoeff (G₀ : AddCircle T → ℂ) n = 0 := by
    by_cases hr₀0 : r₀ = 0
    · intro n _
      have hG₀0 : G₀ = 0 := norm_eq_zero.mp (hG₀_norm.trans hr₀0)
      rw [hG₀0, fourierCoeff_congr_ae (Lp.coeFn_zero _ _ _)]
      change ∫ x : AddCircle T, fourier (-n) x • (0 : ℂ) ∂haarAddCircle = 0
      simp
    · have hr₀_pos : 0 < r₀ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr₀0)
      refine fun n hfn ↦
        fourierCoeff_eq_zero_of_unconstrained_minimizer hj hG₀_pd (fun H hH hH_phi ↦ ?_) hfn
      have hle_H := phiFunctional_le hj hf hH
      rw [hH_phi, hphi_eq, ← eLpNorm_dualConjugate hj hf] at hle_H
      change r₀ ^ (2 * j) ≤ r₀ ^ (2 * j - 1) * ‖H‖ at hle_H
      have h2j_eq : r₀ ^ (2 * j) = r₀ ^ (2 * j - 1) * r₀ := by rw [← pow_succ]; congr 1; omega
      rw [h2j_eq] at hle_H
      rw [hG₀_norm]
      exact le_of_mul_le_mul_left hle_H (pow_pos hr₀_pos _)
  refine ⟨⟨⟨hG₀_pd, hG₀_supp⟩, hG₀_norm⟩, fun H hH ↦ ?_⟩
  calc phiFunctional (j := j) f H
      ≤ (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖H‖ := phiFunctional_le hj hf hH.1.1
    _ = r₀ ^ (2 * j - 1) * r₀ := by rw [← eLpNorm_dualConjugate hj hf, hH.2]
    _ = r₀ ^ (2 * j) := by rw [← pow_succ]; congr 1; omega
    _ = phiFunctional (j := j) f G₀ := hphi_eq.symm

/-- **Sidon $B_j$ set (Remark 2.4)**: a subset $S \subseteq \mathbb{Z}$ such
that every integer has at most one representation as a sum of $j$ elements of $S$, up to
permutation of the $j$ summands. -/
@[expose] def IsSidonBjSet (j : ℕ) (S : Set ℤ) : Prop :=
  ∀ A B : Multiset ℤ, A.card = j → B.card = j →
    (∀ x ∈ A, x ∈ S) → (∀ x ∈ B, x ∈ S) → A.sum = B.sum → A = B

omit [Fact (0 < T)] in
private lemma continuous_trigExpSum (S : Finset ℤ) (b : ℤ → ℂ) :
    Continuous (trigExpSum (T := T) S b) := by
  induction S using Finset.induction_on with
  | empty =>
      have : trigExpSum (T := T) ∅ b = fun _ ↦ 0 := by ext x; simp [trigExpSum_apply]
      rw [this]; exact continuous_const
  | @insert s S hs ih =>
      have heq : trigExpSum (T := T) (insert s S) b =
          fun x ↦ b s * fourier s x + trigExpSum (T := T) S b x := by
        ext x; simp [trigExpSum_apply, Finset.sum_insert hs]
      rw [heq]
      exact (continuous_const.mul (fourier s).continuous).add ih

private lemma eLpNorm_two_sq_eq_tsum_fourierCoeff {u : AddCircle T → ℂ}
    (hu : MemLp u 2 haarAddCircle) :
    (eLpNorm u 2 haarAddCircle).toReal ^ 2 = ∑' n : ℤ, ‖fourierCoeff u n‖ ^ 2 := by
  have h1 : ‖hu.toLp u‖ ^ 2 = (eLpNorm u 2 haarAddCircle).toReal ^ 2 := by
    rw [Lp.norm_toLp u hu]
  rw [← h1, ← (fourierBasis (T := T)).repr.norm_map (hu.toLp u),
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _),
    Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num), Real.rpow_one]
  refine tsum_congr fun n ↦ ?_
  rw [fourierBasis_repr, fourierCoeff_congr_ae hu.coeFn_toLp]

private lemma finset_sum_pow_piFinset {R : Type*} [CommSemiring R] (S : Finset ℤ)
    (f : ℤ → R) (k : ℕ) :
    (∑ s ∈ S, f s) ^ k = ∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ S), ∏ i : Fin k, f (u i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ih, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_bij
        (fun (p : ℤ × (Fin k → ℤ)) _ ↦ Fin.cons p.1 p.2)
        (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦ ?_)
        (fun u hu ↦ ?_)
        (fun p _ ↦ ?_)
      · simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
        intro i
        refine Fin.cases hp.1 (fun j ↦ hp.2 j) i
      · ext i
        · exact congrFun h 0
        · exact congrFun h i.succ
      · simp only [Fintype.mem_piFinset] at hu
        refine ⟨(u 0, Fin.tail u), ?_, Fin.cons_self_tail u⟩
        simp only [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨hu 0, fun j ↦ hu j.succ⟩
      · simp [Fin.prod_univ_succ]

/-- **Remark 2.4**: for a trigonometric polynomial $g = \sum_{s \in S} a_s e_s$
whose frequency support $S$ is a Sidon $B_j$ set, its $L^2$ exact majorant
$G_0 = \sum_{s \in S} |a_s| e_s$ has the exact same $L^{2j}$ norm as $g$ (and therefore is the
dual maximizer of Theorem 2.1 when $f = (g\overline{g})^{j-1}g$). -/
theorem eLpNorm_exactMajorantL2_eq_of_isSidonBjSet {j : ℕ} (hj : 1 ≤ j)
    (S : Finset ℤ) (hSidon : IsSidonBjSet j (S : Set ℤ)) (a : ℤ → ℂ) :
    let g : AddCircle T → ℂ := trigExpSum S a
    let G₀ : AddCircle T → ℂ := trigExpSum S fun s ↦ ((‖a s‖ : ℝ) : ℂ)
    G₀ =ᵐ[haarAddCircle] exactMajorantL2 g
      ((continuous_trigExpSum S a).memLp_of_hasCompactSupport (.of_compactSpace _)) ∧
      eLpNorm G₀ (dualEvenExponent j) haarAddCircle =
        eLpNorm g (dualEvenExponent j) haarAddCircle := by
  intro g G₀
  have hg_cont : Continuous g := continuous_trigExpSum S a
  have hG₀_cont : Continuous G₀ := continuous_trigExpSum S fun s ↦ ((‖a s‖ : ℝ) : ℂ)
  have hg2 : MemLp g 2 haarAddCircle := hg_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hG₀_ae : G₀ =ᵐ[haarAddCircle] exactMajorantL2 g hg2 := by
    let u₁ : Lp ℂ 2 haarAddCircle :=
      (hG₀_cont.memLp_of_hasCompactSupport (.of_compactSpace _)).toLp G₀
    let u₂ : Lp ℂ 2 haarAddCircle :=
      (memLp_exactMajorantL2 g hg2).toLp (exactMajorantL2 g hg2)
    have hu_eq : u₁ = u₂ := by
      apply (fourierBasis (T := T)).repr.injective
      ext n
      rw [fourierBasis_repr, fourierBasis_repr,
        fourierCoeff_congr_ae
          ((hG₀_cont.memLp_of_hasCompactSupport (.of_compactSpace _)).coeFn_toLp),
        fourierCoeff_congr_ae ((memLp_exactMajorantL2 g hg2).coeFn_toLp),
        fourierCoeff_exactMajorantL2 g hg2 n]
      rw [fourierCoeff_trigExpSum, fourierCoeff_trigExpSum]
      split_ifs <;> simp
    filter_upwards [(hG₀_cont.memLp_of_hasCompactSupport (.of_compactSpace _)).coeFn_toLp,
      (memLp_exactMajorantL2 g hg2).coeFn_toLp, Lp.ext_iff.mp hu_eq] with x h1 h2 h3
    rw [← h1, ← h2, h3]
  refine ⟨hG₀_ae, ?_⟩
  have hg_mem : MemLp g (dualEvenExponent j) haarAddCircle :=
    hg_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hG₀_mem : MemLp G₀ (dualEvenExponent j) haarAddCircle :=
    hG₀_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hfc_norm_eq : ∀ n : ℤ, ‖fourierCoeff (G₀ ^ j) n‖ = ‖fourierCoeff (g ^ j) n‖ := by
    intro n
    let PiS : Finset (Fin j → ℤ) := Fintype.piFinset fun _ : Fin j ↦ S
    have hpow_expand : ∀ (b : ℤ → ℂ) (x : AddCircle T),
        (trigExpSum S b x) ^ j =
          ∑ u ∈ PiS, (∏ i : Fin j, b (u i)) * fourier (∑ i : Fin j, u i) x := by
      intro b x
      rw [trigExpSum_apply, finset_sum_pow_piFinset]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have hprod_f : ∀ s : Finset (Fin j),
          ∏ i ∈ s, fourier (u i) x = fourier (∑ i ∈ s, u i) x := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, fourier_add]
      exact hprod_f Finset.univ
    have hfc_pow : ∀ b : ℤ → ℂ,
        fourierCoeff ((trigExpSum (T := T) S b) ^ j) n =
          ∑ u ∈ PiS.filter (fun u ↦ ∑ i : Fin j, u i = n), ∏ i : Fin j, b (u i) := by
      intro b
      change ∫ x : AddCircle T, fourier (-n) x • ((trigExpSum S b x) ^ j) ∂haarAddCircle = _
      simp_rw [hpow_expand b, Finset.smul_sum]
      have hint_u : ∀ u : Fin j → ℤ, Integrable (fun x : AddCircle T ↦
          fourier (-n) x • ((∏ i : Fin j, b (u i)) * fourier (∑ i : Fin j, u i) x))
          haarAddCircle := fun u ↦
        (((fourier _).continuous.integrable_of_hasCompactSupport
          (.of_compactSpace _)).const_mul _).bdd_mul
          (fourier (-n)).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [fourier_apply, Circle.norm_coe])
      have hint_sum : ∀ s : Finset (Fin j → ℤ), Integrable (fun x : AddCircle T ↦
          ∑ u ∈ s, fourier (-n) x • ((∏ i : Fin j, b (u i)) * fourier (∑ i : Fin j, u i) x))
          haarAddCircle := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert u s hu ih => simp_rw [Finset.sum_insert hu]; exact (hint_u u).add ih
      have hsum_eval : ∀ s : Finset (Fin j → ℤ),
          (∫ x : AddCircle T, ∑ u ∈ s,
            fourier (-n) x • ((∏ i : Fin j, b (u i)) * fourier (∑ i : Fin j, u i) x)
            ∂haarAddCircle) =
          ∑ u ∈ s.filter (fun u ↦ ∑ i : Fin j, u i = n), ∏ i : Fin j, b (u i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert u s hu ih =>
            simp_rw [Finset.sum_insert hu]
            rw [MeasureTheory.integral_add (hint_u u) (hint_sum s), ih, Finset.filter_insert]
            have hfc_u : fourierCoeff (fun x : AddCircle T ↦
                (∏ i : Fin j, b (u i)) * fourier (∑ i : Fin j, u i) x) n =
                if ∑ i : Fin j, u i = n then ∏ i : Fin j, b (u i) else 0 := by
              rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
              by_cases hsum : ∑ i : Fin j, u i = n
              · simp [hsum]
              · simp [hsum, Ne.symm hsum]
            change fourierCoeff (fun x : AddCircle T ↦
                (∏ i : Fin j, b (u i)) * fourier (∑ i : Fin j, u i) x) n + _ = _
            rw [hfc_u]
            split_ifs with hsum
            · rw [Finset.sum_insert (by simp [hu])]
            · ring
      exact hsum_eval PiS
    dsimp [g, G₀]
    rw [hfc_pow a, hfc_pow (fun s ↦ ((‖a s‖ : ℝ) : ℂ))]
    set F_n := PiS.filter (fun u ↦ ∑ i : Fin j, u i = n)
    by_cases hne : F_n.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      have hsame_prod : ∀ u ∈ F_n, ∏ i : Fin j, a (u i) = ∏ i : Fin j, a (u₀ i) := by
        intro u hu
        rw [Finset.mem_filter, Fintype.mem_piFinset] at hu hu₀
        let A : Multiset ℤ := Multiset.ofList (List.ofFn u)
        let B : Multiset ℤ := Multiset.ofList (List.ofFn u₀)
        have hAB : A = B := hSidon A B
          (by simp [A]) (by simp [B])
          (fun x hx ↦ by
            simp only [A, Multiset.mem_coe, List.mem_ofFn] at hx
            obtain ⟨i, rfl⟩ := hx
            exact Finset.mem_coe.mpr (hu.1 i))
          (fun x hx ↦ by
            simp only [B, Multiset.mem_coe, List.mem_ofFn] at hx
            obtain ⟨i, rfl⟩ := hx
            exact Finset.mem_coe.mpr (hu₀.1 i))
          (by
            have hA : A.sum = ∑ i : Fin j, u i := by simp [A, Multiset.sum_coe, List.sum_ofFn]
            have hB : B.sum = ∑ i : Fin j, u₀ i := by simp [B, Multiset.sum_coe, List.sum_ofFn]
            rw [hA, hB, hu.2, hu₀.2])
        have hmap := congrArg (fun M : Multiset ℤ ↦ (M.map a).prod) hAB
        simpa [A, B, Multiset.map_coe, Multiset.prod_coe, List.prod_ofFn] using hmap
      have hsame_norm_prod : ∀ u ∈ F_n,
          ∏ i : Fin j, ((‖a (u i)‖ : ℝ) : ℂ) = ∏ i : Fin j, ((‖a (u₀ i)‖ : ℝ) : ℂ) := by
        intro u hu
        have h1 := congrArg (fun z : ℂ ↦ ((‖z‖ : ℝ) : ℂ)) (hsame_prod u hu)
        simpa [norm_prod] using h1
      rw [Finset.sum_congr rfl hsame_norm_prod, Finset.sum_congr rfl hsame_prod,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        norm_mul, norm_mul, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_of_nonneg
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), norm_prod]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hsq2_eq : (eLpNorm (G₀ ^ j) 2 haarAddCircle).toReal ^ 2 =
      (eLpNorm (g ^ j) 2 haarAddCircle).toReal ^ 2 := by
    have hG₀j2 : MemLp (G₀ ^ j) 2 haarAddCircle :=
      (hG₀_cont.pow j).memLp_of_hasCompactSupport (.of_compactSpace _)
    have hgj2 : MemLp (g ^ j) 2 haarAddCircle :=
      (hg_cont.pow j).memLp_of_hasCompactSupport (.of_compactSpace _)
    rw [eLpNorm_two_sq_eq_tsum_fourierCoeff hG₀j2, eLpNorm_two_sq_eq_tsum_fourierCoeff hgj2]
    congr 1; ext n; rw [hfc_norm_eq n]
  have h2j_eq : (eLpNorm G₀ (dualEvenExponent j) haarAddCircle).toReal ^ (2 * j) =
      (eLpNorm g (dualEvenExponent j) haarAddCircle).toReal ^ (2 * j) := by
    have hpow_rel : ∀ u : AddCircle T → ℂ, Continuous u →
        (eLpNorm u (dualEvenExponent j) haarAddCircle).toReal ^ (2 * j) =
          (eLpNorm (u ^ j) 2 haarAddCircle).toReal ^ 2 := by
      intro u hu
      have hum : MemLp u (dualEvenExponent j) haarAddCircle :=
        hu.memLp_of_hasCompactSupport (.of_compactSpace _)
      have hujm : MemLp (u ^ j) 2 haarAddCircle :=
        (hu.pow j).memLp_of_hasCompactSupport (.of_compactSpace _)
      rw [hum.eLpNorm_eq_integral_rpow_norm
          (dualEvenExponent_ne_zero hj) (dualEvenExponent_ne_top j),
        hujm.eLpNorm_eq_integral_rpow_norm two_ne_zero (by norm_num),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
        dualEvenExponent_def]
      simp only [ENNReal.toReal_natCast, ENNReal.toReal_ofNat, Real.rpow_natCast]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : 2 * j ≠ 0)),
        Real.rpow_one]
      norm_num
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [← pow_mul, mul_comm j 2]
    rw [hpow_rel G₀ hG₀_cont, hpow_rel g hg_cont, hsq2_eq]
  have htoReal_eq : (eLpNorm G₀ (dualEvenExponent j) haarAddCircle).toReal =
      (eLpNorm g (dualEvenExponent j) haarAddCircle).toReal :=
    (pow_left_inj₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by omega : 2 * j ≠ 0)).mp h2j_eq
  rw [← ENNReal.ofReal_toReal hG₀_mem.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hg_mem.eLpNorm_ne_top,
    htoReal_eq]

end Remarks

end Papers.arxiv_2105_11642
