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

public import Papers.arxiv_2105_11642.DualConjugation

import PaperLib.Analysis.Fourier.MajorantLower
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Dual Maximizers on the Circle (Sections 2 and 3)

This module formalizes Theorem 2.1 and its variational proof in Section 3 of John J. F. Fournier,
*Fourier majorants that match norms* (`arXiv:2105.11642`):

1. **Positive-definite preservation under $(G\overline{G})^{j-1}G$**: for $G \in PD^{2j}$,
   $F = (G\overline{G})^{j-1}G \in L^{2j/(2j-1)}(\mathbb{T}_T)$ satisfies $\widehat{F}(n) \ge 0$
   and $\mathrm{Im}\,\widehat{F}(n) = 0$ for all $n \in \mathbb{Z}$.
2. **Existence and uniqueness of the dual maximizer $G \in PD^{2j}_{(g,f)}$** via uniform
   convexity of $L^{2j}(\mathbb{T}_T)$, establishing Eq. (3.1):
   $\Phi_f(G) \le \|G\|_{2j}^{2j}$.
3. **Polynomial derivative of $\|G + t e_n\|_{2j}^{2j}$ (Eq. (3.2))**:
   $\left.\frac{d}{dt}\|G + t e_n\|_{2j}^{2j}\right|_{t=0} = 2j\,\widehat{F}(n)$ via direct
   polynomial expansion in $t$.
4. **Variational quotient $Q_n(t)$ and over-majorization (Eq. (3.3))**:
   $\widehat{F}(n) \ge \frac{\|G\|_{2j}^{2j}}{\Phi_f(G)}|\widehat{f}(n)| \ge |\widehat{f}(n)|$,
   completing Theorem 2.1.

## Main declarations

* `Papers.arxiv_2105_11642.isFourierMajorant_primalPower_self`: $\widehat{F} \ge 0$ for
  $F = (G\overline{G})^{j-1}G$ when $G \in PD^{2j}$.
* `Papers.arxiv_2105_11642.existsUnique_dualMaximizer`: existence and uniqueness of the
  maximizer $G \in PD^{2j}_{(g,f)}$ of $\Phi_f$.
* `Papers.arxiv_2105_11642.hasDerivAt_norm_add_smul_fourier`: polynomial derivative formula
  Eq. (3.2).
* `Papers.arxiv_2105_11642.over_majorize_maximizer`: over-majorization inequality
  Eq. (3.3).
* `Papers.arxiv_2105_11642.theorem_maximizer`: Theorem 2.1.

## Source correspondence

* `main.tex` (Sections 2–3):
  Theorem 2.1 and equations (3.1), (3.2), and (3.3).
-/

public section

open AddCircle Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Finset NNReal

namespace Papers.arxiv_2105_11642

section DualMaximizerProof

variable {T : ℝ} [Fact (0 < T)]

private lemma memLp_two_of_memLp_dualEven {j : ℕ} (hj : 1 ≤ j) {u : AddCircle T → ℂ}
    (hu : MemLp u (dualEvenExponent j) haarAddCircle) :
    MemLp u 2 haarAddCircle := by
  have h2le : (2 : ℝ≥0∞) ≤ dualEvenExponent j := by
    rw [dualEvenExponent_def]; exact_mod_cast (show 2 ≤ 2 * j by omega)
  exact hu.mono_exponent h2le

private lemma memLp_conj_dualEven {j : ℕ} {u : AddCircle T → ℂ}
    (hu : MemLp u (dualEvenExponent j) haarAddCircle) :
    MemLp (fun x ↦ starRingEnd ℂ (u x)) (dualEvenExponent j) haarAddCircle := by
  have hm : AEStronglyMeasurable (fun x ↦ starRingEnd ℂ (u x)) haarAddCircle :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  rw [MemLp, eLpNorm_congr_norm_ae hm hu.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ RCLike.norm_conj _)]
  exact hu.eLpNorm_lt_top

private lemma memLp_two_and_isFourierMajorant_pow {j : ℕ} (hj : 1 ≤ j) {u : AddCircle T → ℂ}
    (hu : MemLp u (dualEvenExponent j) haarAddCircle)
    (hu_pd : IsFourierMajorant u u) :
    ∀ m : ℕ, m ≤ j →
      MemLp (fun x ↦ u x ^ m) 2 haarAddCircle ∧
        IsFourierMajorant (fun x ↦ u x ^ m) (fun x ↦ u x ^ m) := by
  have hu2 := memLp_two_of_memLp_dualEven hj hu
  intro m hm
  induction m with
  | zero =>
      simp only [pow_zero]
      refine ⟨(continuous_const : Continuous fun _ : AddCircle T ↦ (1 : ℂ))
        |>.memLp_of_hasCompactSupport (.of_compactSpace _), ?_⟩
      rw [isFourierMajorant_self_iff]
      refine ⟨integrable_const (1 : ℂ), fun n ↦ ?_⟩
      have h1 : fourierCoeff (fun _ : AddCircle T ↦ (1 : ℂ)) n =
          if n = 0 then 1 else 0 := by
        have heq : (fun _ : AddCircle T ↦ (1 : ℂ)) = fun x ↦ fourier (0 : ℤ) x := by
          ext x; simp
        rw [heq, fourierCoeff_fourier, Pi.single_apply]
      rw [h1]
      split_ifs <;> simp
  | succ d ih =>
      obtain ⟨hd2, hdpd⟩ := ih (Nat.le_of_succ_le hm)
      have hsucc_mem : MemLp (fun x ↦ u x ^ (d + 1)) 2 haarAddCircle := by
        have hm2 : 2 * (d + 1) ≤ 2 * j := by omega
        have hsub : ((2 * (d + 1) : ℕ) : ℝ≥0∞) ≤ dualEvenExponent j := by
          rw [dualEvenExponent_def]; exact_mod_cast hm2
        have husub : MemLp u ((2 * (d + 1) : ℕ) : ℝ≥0∞) haarAddCircle := hu.mono_exponent hsub
        have hmeas : AEStronglyMeasurable (fun x ↦ u x ^ (d + 1)) haarAddCircle :=
          hu2.aestronglyMeasurable.pow (d + 1)
        rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hmeas]
        simp only [ENNReal.toReal_ofNat]
        have hu_int := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
          (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)
          husub.aestronglyMeasurable).mp husub.eLpNorm_lt_top
        simp only [ENNReal.toReal_natCast] at hu_int
        refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hu_int
        simp only [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_mul,
          Nat.cast_ofNat]
        rw [mul_comm]
      have hstep : IsFourierMajorant (fun x ↦ u x ^ d * u x) (fun x ↦ u x ^ d * u x) :=
        hdpd.mul_of_memLp_two hd2 hd2 hu2 hu2 hu_pd
      have hfn_eq : (fun x ↦ u x ^ (d + 1)) = (fun x ↦ u x ^ d * u x) := by
        ext x; exact pow_succ (u x) d
      rw [hfn_eq]
      exact ⟨by rwa [← hfn_eq], hstep⟩

/-- When $G \in L^{2j}(\mathbb{T}_T)$ satisfies $\widehat{G} \ge 0$, its primal power
$F = (G\overline{G})^{j-1}G$ also has real nonnegative Fourier coefficients
(`IsFourierMajorant F F`). -/
theorem isFourierMajorant_primalPower_self {j : ℕ} (hj : 1 ≤ j) {G : AddCircle T → ℂ}
    (hG : MemLp G (dualEvenExponent j) haarAddCircle)
    (hG_pd : IsFourierMajorant G G) :
    IsFourierMajorant (primalPower j G) (primalPower j G) := by
  have hGc := memLp_conj_dualEven hG
  have hGc_pd : IsFourierMajorant (fun x ↦ starRingEnd ℂ (G x))
      (fun x ↦ starRingEnd ℂ (G x)) := hG_pd.conj
  obtain ⟨hGj2, hGj_pd⟩ := memLp_two_and_isFourierMajorant_pow hj hG hG_pd j le_rfl
  obtain ⟨hGcj2, hGcj_pd⟩ :=
    memLp_two_and_isFourierMajorant_pow hj hGc hGc_pd (j - 1) (Nat.sub_le j 1)
  have hprimal_eq : primalPower j G =
      fun x ↦ G x ^ j * starRingEnd ℂ (G x) ^ (j - 1) := by
    ext x
    rw [primalPower_eq_mul_conj j]
    calc (G x * starRingEnd ℂ (G x)) ^ (j - 1) * G x
        = (G x ^ (j - 1) * G x) * starRingEnd ℂ (G x) ^ (j - 1) := by rw [mul_pow]; ring
      _ = G x ^ (j - 1 + 1) * starRingEnd ℂ (G x) ^ (j - 1) := by rw [← pow_succ]
      _ = G x ^ j * starRingEnd ℂ (G x) ^ (j - 1) := by rw [Nat.sub_add_cancel hj]
  rw [hprimal_eq]
  exact hGj_pd.mul_of_memLp_two hGj2 hGj2 hGcj2 hGcj2 hGcj_pd

/-- The $n$-th Fourier character viewed as an element of $L^{2j}(\mathbb{T}_T)$. -/
noncomputable def fourierLp (j : ℕ) (n : ℤ) :
    Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T)) :=
  ((fourier n).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)).toLp
    (fun x : AddCircle T ↦ fourier n x)

lemma fourierLp_coeFn (j : ℕ) (n : ℤ) :
    (fourierLp (T := T) j n : AddCircle T → ℂ) =ᵐ[haarAddCircle] fun x ↦ fourier n x :=
  MemLp.coeFn_toLp _

lemma norm_fourierLp {j : ℕ} (hj : 1 ≤ j) (n : ℤ) :
    ‖fourierLp (T := T) j n‖ = 1 := by
  rw [Lp.norm_def, eLpNorm_congr_ae (fourierLp_coeFn j n)]
  have hmeas : AEStronglyMeasurable (fun x : AddCircle T ↦ (fourier n x : ℂ)) haarAddCircle :=
    (fourier n).continuous.aestronglyMeasurable
  have h1 : eLpNorm (fun x : AddCircle T ↦ (fourier n x : ℂ)) (dualEvenExponent j) haarAddCircle =
      eLpNorm (fun _ : AddCircle T ↦ (1 : ℂ)) (dualEvenExponent j) haarAddCircle :=
    eLpNorm_congr_norm_ae hmeas aestronglyMeasurable_const
      (Eventually.of_forall fun x ↦ by rw [fourier_apply, Circle.norm_coe, norm_one])
  rw [h1, eLpNorm_const (1 : ℂ) (dualEvenExponent_ne_zero hj)
    (NeZero.ne (haarAddCircle (T := T)))]
  simp

lemma isPosDefLp_fourierLp (j : ℕ) (n : ℤ) :
    IsPosDefLp j (fourierLp (T := T) j n) := by
  intro k
  rw [fourierCoeff_congr_ae (fourierLp_coeFn j n), fourierCoeff_fourier, Pi.single_apply]
  split_ifs <;> simp

lemma mem_posDefSuppSet_fourierLp {j : ℕ} {f : AddCircle T → ℂ} {n : ℤ}
    (hn : fourierCoeff f n ≠ 0) :
    fourierLp (T := T) j n ∈ posDefSuppSet j f := by
  refine ⟨isPosDefLp_fourierLp j n, fun k hk ↦ ?_⟩
  rw [fourierCoeff_congr_ae (fourierLp_coeFn j n), fourierCoeff_fourier, Pi.single_apply]
  split_ifs with hkn
  · subst hkn; exact absurd hk hn
  · rfl

lemma phiFunctional_fourierLp {j : ℕ} (f : AddCircle T → ℂ) (n : ℤ) :
    phiFunctional (j := j) f (fourierLp (T := T) j n) = ‖fourierCoeff f n‖ := by
  rw [phiFunctional_apply, tsum_eq_single n]
  · rw [fourierCoeff_congr_ae (fourierLp_coeFn j n), fourierCoeff_fourier, Pi.single_apply]
    simp
  · intro k hk
    rw [fourierCoeff_congr_ae (fourierLp_coeFn j n), fourierCoeff_fourier, Pi.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    simp

private lemma smul_mem_posDefSuppSet {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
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

/-- When $f \in L^{2j/(2j-1)}(\mathbb{T}_T)$ is nontrivial ($\|f\|_p \ne 0$), the constraint
set $PD^{2j}_{(g,f)}$ is nonempty and $\sup_{H \in PD^{2j}_{(g,f)}} \Phi_f(H) > 0$. -/
theorem dualConstraintSet_nonempty_of_eLpNorm_ne_zero {j : ℕ} (hj : 1 ≤ j)
    {f : AddCircle T → ℂ} (hf : MemLp f (specialExponent j) haarAddCircle)
    (hf_ne : eLpNorm f (specialExponent j) haarAddCircle ≠ 0) :
    (dualConstraintSet j f).Nonempty ∧
      ∃ H ∈ dualConstraintSet j f, 0 < phiFunctional (j := j) f H := by
  have : Fact (1 ≤ dualEvenExponent j) :=
    ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
  have hfn_ex : ∃ n : ℤ, fourierCoeff f n ≠ 0 := by
    by_contra! hall
    have h1lt : (1 : ℝ≥0∞) < specialExponent j := by
      rcases eq_or_lt_of_le hj with rfl | hj2
      · simp
      · exact one_lt_specialExponent hj2
    have htend := tendsto_eLpNorm_circlePartialSum_sub (T := T)
      h1lt (specialExponent_ne_top hj) hf
    have hconst : (fun N : ℕ ↦ eLpNorm (circlePartialSum N f - f)
        (specialExponent j) haarAddCircle) =
        fun _ : ℕ ↦ eLpNorm f (specialExponent j) haarAddCircle := by
      ext N
      have h0 : circlePartialSum N f = 0 := by
        ext x; simp [circlePartialSum_apply, hall]
      rw [h0, zero_sub, eLpNorm_neg]
    rw [hconst] at htend
    exact hf_ne (tendsto_const_nhds_iff.mp htend)
  obtain ⟨n₀, hn₀⟩ := hfn_ex
  set r₀ : ℝ := (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal
  have hr₀_pos : 0 < r₀ := by
    have hpow : r₀ ^ (2 * j - 1) = (eLpNorm f (specialExponent j) haarAddCircle).toReal :=
      eLpNorm_dualConjugate hj hf
    have hfp_pos : 0 < (eLpNorm f (specialExponent j) haarAddCircle).toReal :=
      ENNReal.toReal_pos hf_ne (hf.eLpNorm_lt_top.ne)
    by_contra! hr₀_le
    have hr₀_zero : r₀ = 0 := le_antisymm hr₀_le ENNReal.toReal_nonneg
    rw [hr₀_zero, zero_pow (by omega : 2 * j - 1 ≠ 0)] at hpow
    linarith
  let H₀ : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T)) := r₀ • fourierLp j n₀
  have hH₀_mem : H₀ ∈ dualConstraintSet j f := by
    refine ⟨?_, ?_⟩
    · exact smul_mem_posDefSuppSet hj (mem_posDefSuppSet_fourierLp hn₀) hr₀_pos.le
    · dsimp [H₀]
      rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le, norm_fourierLp hj, mul_one]
  refine ⟨⟨H₀, hH₀_mem⟩, H₀, hH₀_mem, ?_⟩
  rw [phiFunctional_smul hj, phiFunctional_fourierLp]
  exact mul_pos hr₀_pos (norm_pos_iff.mpr hn₀)

/-- **Existence and Uniqueness of the Dual Maximizer in $PD^{2j}_{(g,f)}$**: for every integer
$j \ge 1$ and $f \in L^{2j/(2j-1)}(\mathbb{T}_T)$ with $g = |f|^{1/(2j-1)}\mathrm{sgn}(f)$,
there is a unique $G \in PD^{2j}_{(g,f)}$ maximizing $\Phi_f$ on $PD^{2j}_{(g,f)}$. -/
theorem existsUnique_dualMaximizer {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle) :
    ∃! G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T)),
      G ∈ dualConstraintSet j f ∧ ∀ H ∈ dualConstraintSet j f,
        phiFunctional (j := j) f H ≤ phiFunctional (j := j) f G := by
  have : Fact (1 ≤ dualEvenExponent j) :=
    ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
  set r₀ : ℝ := (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal
  have h0_fc : ∀ k, fourierCoeff
      ((0 : Lp ℂ (dualEvenExponent j) haarAddCircle) : AddCircle T → ℂ) k = 0 := by
    intro k
    rw [fourierCoeff_congr_ae (Lp.coeFn_zero _ _ _)]
    change ∫ x : AddCircle T, fourier (-k) x • (0 : ℂ) ∂haarAddCircle = 0
    simp
  by_cases hf_zero : eLpNorm f (specialExponent j) haarAddCircle = 0
  · have hr₀_zero : r₀ = 0 := by
      have hpow : r₀ ^ (2 * j - 1) = (eLpNorm f (specialExponent j) haarAddCircle).toReal :=
        eLpNorm_dualConjugate hj hf
      rw [hf_zero, ENNReal.toReal_zero] at hpow
      exact eq_zero_of_pow_eq_zero hpow
    have h0_mem : (0 : Lp ℂ (dualEvenExponent j) haarAddCircle) ∈ dualConstraintSet j f := by
      refine ⟨⟨fun k ↦ by
          have hk := h0_fc k
          simp only [hk, Complex.zero_im, Complex.zero_re, le_rfl, and_self],
        fun k _ ↦ h0_fc k⟩, ?_⟩
      simp [r₀, hr₀_zero]
    refine ⟨0, ⟨h0_mem, fun H hH ↦ ?_⟩, fun H hH ↦ ?_⟩
    · have hH0 : H = 0 := norm_eq_zero.mp (hH.2.trans hr₀_zero)
      rw [hH0]
    · exact norm_eq_zero.mp (hH.1.2.trans hr₀_zero)
  · obtain ⟨hne, H₀, hH₀_mem, hH₀_pos⟩ :=
      dualConstraintSet_nonempty_of_eLpNorm_ne_zero hj hf hf_zero
    have hr₀_pos : 0 < r₀ := by
      have h0 : ‖H₀‖ = r₀ := hH₀_mem.2
      suffices 0 < ‖H₀‖ by linarith
      exact norm_pos_iff.mpr (fun (hH₀_zero : H₀ = 0) ↦ by
        rw [hH₀_zero, phiFunctional_zero] at hH₀_pos
        exact lt_irrefl 0 hH₀_pos)
    let S_vals : Set ℝ := phiFunctional (j := j) f '' dualConstraintSet j f
    have hS_ne : S_vals.Nonempty := hne.image _
    have hS_bdd : BddAbove S_vals := by
      refine ⟨(eLpNorm f (specialExponent j) haarAddCircle).toReal * r₀, ?_⟩
      rintro _ ⟨H, hH, rfl⟩
      calc phiFunctional (j := j) f H
          ≤ (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖H‖ :=
            phiFunctional_le hj hf hH.1.1
        _ = (eLpNorm f (specialExponent j) haarAddCircle).toReal * r₀ := by rw [hH.2]
    let M : ℝ := sSup S_vals
    have hM_pos : 0 < M := lt_of_lt_of_le hH₀_pos (le_csSup hS_bdd ⟨H₀, hH₀_mem, rfl⟩)
    have : Fact (1 ≤ dualEvenExponent j) :=
      ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
    have h2j_gt1 : (1 : ℝ≥0∞) < dualEvenExponent j := by
      rw [dualEvenExponent_def]; exact_mod_cast (show 1 < 2 * j by omega)
    let : UniformConvexSpace (Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))) :=
      Lp.uniformConvexSpace h2j_gt1 (dualEvenExponent_ne_top j)
    have h_cauchy_of_near_max : ∀ ε > 0, ∃ η > 0,
        ∀ H ∈ dualConstraintSet j f, ∀ K ∈ dualConstraintSet j f,
          M - η < phiFunctional (j := j) f H → M - η < phiFunctional (j := j) f K →
          ‖H - K‖ < ε := by
      intro ε hε
      obtain ⟨δ, hδ_pos, huc⟩ :=
        UniformConvexSpace.uniform_convex (E := Lp ℂ (dualEvenExponent j)
          (haarAddCircle (T := T))) (div_pos hε hr₀_pos)
      set η : ℝ := min (M / 2) ((δ / 4) * M)
      have hη_pos : 0 < η := lt_min (half_pos hM_pos) (mul_pos (by positivity) hM_pos)
      refine ⟨η, hη_pos, fun H hH K hK hH_phi hK_phi ↦ ?_⟩
      let G' : Lp ℂ (dualEvenExponent j) haarAddCircle := ((1 / 2 : ℝ)) • (H + K)
      have hG'_pd : G' ∈ posDefSuppSet j f := by
        have hmid := (convex_posDefSuppSet hj f) hH.1 hK.1
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simpa [G', smul_add] using hmid
      have hG'_phi : phiFunctional (j := j) f G' =
          (1 / 2 : ℝ) * (phiFunctional (j := j) f H + phiFunctional (j := j) f K) := by
        dsimp [G']
        rw [phiFunctional_smul hj, phiFunctional_add hj hf hH.1.1 hK.1.1]
      have hG'_gt : M - η < phiFunctional (j := j) f G' := by linarith
      have hG'_pos : 0 < phiFunctional (j := j) f G' := by
        have : η ≤ M / 2 := min_le_left _ _
        linarith
      have hG'_norm_pos : 0 < ‖G'‖ := by
        by_contra! hle
        have h0 : G' = (0 : Lp ℂ (dualEvenExponent j) haarAddCircle) :=
          (@norm_eq_zero (Lp ℂ (dualEvenExponent j) haarAddCircle) _ G').mp
            (le_antisymm hle (norm_nonneg _))
        rw [h0, phiFunctional_zero] at hG'_pos
        linarith
      let H_sc : Lp ℂ (dualEvenExponent j) haarAddCircle := (r₀ / ‖G'‖) • G'
      have hH_sc_mem : H_sc ∈ dualConstraintSet j f := by
        refine ⟨?_, ?_⟩
        · exact smul_mem_posDefSuppSet hj hG'_pd (div_nonneg hr₀_pos.le hG'_norm_pos.le)
        · dsimp [H_sc]
          rw [norm_smul_of_nonneg (div_nonneg hr₀_pos.le hG'_norm_pos.le),
            div_mul_cancel₀ _ hG'_norm_pos.ne']
      have hH_sc_le : phiFunctional (j := j) f H_sc ≤ M :=
        le_csSup hS_bdd ⟨H_sc, hH_sc_mem, rfl⟩
      have hG'_norm_gt : (1 - δ / 4) * r₀ < ‖G'‖ := by
        have hsc_eq : phiFunctional (j := j) f H_sc =
            (r₀ / ‖G'‖) * phiFunctional (j := j) f G' :=
          phiFunctional_smul hj
        have h1 : (M - η) * r₀ < ‖G'‖ * M := by
          have h2 : M - η < (‖G'‖ / r₀) * M := by
            calc M - η < phiFunctional (j := j) f G' := hG'_gt
              _ = (‖G'‖ / r₀) * phiFunctional (j := j) f H_sc := by
                  rw [hsc_eq, ← mul_assoc, div_mul_div_cancel₀ hr₀_pos.ne',
                    div_self hG'_norm_pos.ne', one_mul]
              _ ≤ (‖G'‖ / r₀) * M :=
                  mul_le_mul_of_nonneg_left hH_sc_le (div_nonneg hG'_norm_pos.le hr₀_pos.le)
          have h3 := (mul_lt_mul_iff_of_pos_right hr₀_pos).mpr h2
          rwa [mul_right_comm, div_mul_cancel₀ _ hr₀_pos.ne'] at h3
        have hη_le : η ≤ (δ / 4) * M := min_le_right _ _
        have hM_η_pos : 0 < M - η := by
          have : η ≤ M / 2 := min_le_left _ _
          linarith
        by_contra! hle
        have hmul : ‖G'‖ * M ≤ ((1 - δ / 4) * r₀) * M :=
          mul_le_mul_of_nonneg_right hle hM_pos.le
        have hmul2 : ((1 - δ / 4) * M) * r₀ ≤ (M - η) * r₀ :=
          mul_le_mul_of_nonneg_right (by linarith) hr₀_pos.le
        linarith [show ((1 - δ / 4) * r₀) * M = ((1 - δ / 4) * M) * r₀ by ring]
      let u : Lp ℂ (dualEvenExponent j) haarAddCircle := r₀⁻¹ • H
      let v : Lp ℂ (dualEvenExponent j) haarAddCircle := r₀⁻¹ • K
      have hu1 : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul_of_nonneg (inv_nonneg.mpr hr₀_pos.le), hH.2,
          inv_mul_cancel₀ hr₀_pos.ne']
      have hv1 : ‖v‖ = 1 := by
        dsimp [v]
        rw [norm_smul_of_nonneg (inv_nonneg.mpr hr₀_pos.le), hK.2,
          inv_mul_cancel₀ hr₀_pos.ne']
      have huv_mid : 2 - δ < ‖u + v‖ := by
        have heq : u + v = (2 * r₀⁻¹) • G' := by
          dsimp [u, v, G']
          rw [smul_smul, ← smul_add]
          congr 1; ring
        rw [heq, norm_smul_of_nonneg (by positivity)]
        have h2 := (div_lt_div_iff_of_pos_right hr₀_pos).mpr hG'_norm_gt
        rw [mul_div_cancel_right₀ _ hr₀_pos.ne'] at h2
        calc 2 - δ < 2 * (1 - δ / 4) := by linarith
          _ < 2 * (‖G'‖ / r₀) := by linarith
          _ = 2 * r₀⁻¹ * ‖G'‖ := by ring
      have huv_dist : ‖u - v‖ < ε / r₀ := by
        by_contra! hge
        have hle := huc hu1 hv1 hge
        linarith
      have hdiff : u - v = r₀⁻¹ • (H - K) := by dsimp [u, v]; rw [← smul_sub]
      rw [hdiff, norm_smul_of_nonneg (inv_nonneg.mpr hr₀_pos.le)] at huv_dist
      have hfin := (mul_lt_mul_iff_of_pos_left hr₀_pos).mpr huv_dist
      rwa [← mul_assoc, mul_inv_cancel₀ hr₀_pos.ne', one_mul,
        mul_div_cancel₀ _ hr₀_pos.ne'] at hfin
    have hex_seq : ∀ k : ℕ, ∃ G_k ∈ dualConstraintSet j f,
        M - (1 / ((k : ℝ) + 1)) < phiFunctional (j := j) f G_k := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨y, ⟨G_k, hGk_mem, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self M hk_pos)
      exact ⟨G_k, hGk_mem, hy⟩
    choose G_seq hG_seq_mem hG_seq_phi using hex_seq
    have hcauchy : CauchySeq G_seq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨η, hη_pos, hnear⟩ := h_cauchy_of_near_max ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hm_lt : 1 / ((m : ℝ) + 1) < η := by
        rw [div_lt_iff₀ (by positivity)]
        have hm' : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
        have h1 : 1 < (N : ℝ) * η := (div_lt_iff₀ hη_pos).mp hN
        nlinarith
      have hn_lt : 1 / ((n : ℝ) + 1) < η := by
        rw [div_lt_iff₀ (by positivity)]
        have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        have h1 : 1 < (N : ℝ) * η := (div_lt_iff₀ hη_pos).mp hN
        nlinarith
      exact hnear (G_seq m) (hG_seq_mem m) (G_seq n) (hG_seq_mem n)
        (by linarith [hG_seq_phi m]) (by linarith [hG_seq_phi n])
    obtain ⟨G, hG_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hG_mem : G ∈ dualConstraintSet j f :=
      (isClosed_dualConstraintSet hj f).mem_of_tendsto hG_tend (Eventually.of_forall hG_seq_mem)
    have hphi_tend : Tendsto (fun k : ℕ ↦ phiFunctional (j := j) f (G_seq k)) atTop
        (𝓝 (phiFunctional (j := j) f G)) :=
      ((continuousOn_phiFunctional hj hf).continuousWithinAt hG_mem.1.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hG_tend
          (Eventually.of_forall fun k ↦ (hG_seq_mem k).1.1))
    have hG_phi_eq : phiFunctional (j := j) f G = M := by
      apply le_antisymm (le_csSup hS_bdd ⟨G, hG_mem, rfl⟩)
      have h1 : Tendsto (fun k : ℕ ↦ M - 1 / ((k : ℝ) + 1)) atTop (𝓝 M) := by
        have hd : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub hd
      exact le_of_tendsto_of_tendsto h1 hphi_tend (Eventually.of_forall fun k ↦ (hG_seq_phi k).le)
    refine ⟨G, ⟨hG_mem, fun H hH ↦ ?_⟩, fun H hH ↦ ?_⟩
    · rw [hG_phi_eq]
      exact le_csSup hS_bdd ⟨H, hH, rfl⟩
    · have hH_phi_eq : phiFunctional (j := j) f H = M := by
        apply le_antisymm (le_csSup hS_bdd ⟨H, hH.1, rfl⟩)
        calc sSup S_vals = phiFunctional (j := j) f G := hG_phi_eq.symm
          _ ≤ phiFunctional (j := j) f H := hH.2 G hG_mem
      apply eq_of_dist_eq_zero
      rw [dist_eq_norm]
      apply le_antisymm _ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨η, hη_pos, hnear⟩ := h_cauchy_of_near_max ε hε
      have hlt := hnear H hH.1 G hG_mem (by linarith) (by linarith)
      linarith

/-- **Bound (Eq. (3.1))**: for the maximizer $G \in PD^{2j}_{(g,f)}$,
$\Phi_f(G) \le \|G\|_{2j}^{2j}$. -/
theorem phiFunctional_maximizer_le_norm_pow {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle)
    {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))}
    (hG : G ∈ dualConstraintSet j f) :
    phiFunctional (j := j) f G ≤ ‖G‖ ^ (2 * j) := by
  have hnorm_f : (eLpNorm f (specialExponent j) haarAddCircle).toReal = ‖G‖ ^ (2 * j - 1) := by
    rw [← eLpNorm_dualConjugate hj hf, ← hG.2]
  calc phiFunctional (j := j) f G
      ≤ (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖G‖ :=
        phiFunctional_le hj hf hG.1.1
    _ = ‖G‖ ^ (2 * j - 1) * ‖G‖ := by rw [hnorm_f]
    _ = ‖G‖ ^ (2 * j) := by
        rw [← pow_succ]
        congr 1; omega

/-! ### Polynomial Derivative of $\|G + t e_n\|_{2j}^{2j}$ (Eq. (3.2)) -/

private lemma norm_add_mul_unit_pow_two_mul {j : ℕ} (hj : 1 ≤ j) (z w : ℂ) (hw : ‖w‖ = 1)
    (t : ℝ) :
    ∃ R : ℝ,
      ‖z + (t : ℂ) * w‖ ^ (2 * j) =
        ‖z‖ ^ (2 * j) +
          2 * (j : ℝ) * (primalOfDualPointwise j z * starRingEnd ℂ w).re * t +
          t ^ 2 * R ∧
      (|t| ≤ 1 → |R| ≤ 2 ^ (2 * j + 1) * (‖z‖ + 1) ^ (2 * j)) := by
  have hsq : ‖z + (t : ℂ) * w‖ ^ 2 =
      ‖z‖ ^ 2 + t * (2 * (z * starRingEnd ℂ w).re + t) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hw,
      one_pow, mul_one]
    simp only [map_mul, Complex.conj_ofReal, mul_left_comm z (t : ℂ), Complex.re_ofReal_mul]
    ring
  have hpow : ‖z + (t : ℂ) * w‖ ^ (2 * j) = (‖z + (t : ℂ) * w‖ ^ 2) ^ j := by
    rw [← pow_mul, mul_comm]
  set A : ℝ := ‖z‖ ^ 2
  set B : ℝ := 2 * (z * starRingEnd ℂ w).re + t
  have hj_pos : 0 < j := hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
  have hbin : (A + t * B) ^ (d + 1) =
      A ^ (d + 1) + ((d + 1 : ℕ) : ℝ) * A ^ d * (t * B) +
        t ^ 2 * ∑ m ∈ Finset.range d,
          (A ^ m * B ^ (d + 1 - m) * t ^ (d - 1 - m) * (Nat.choose (d + 1) m : ℝ)) := by
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
    have hrest : (∑ m ∈ Finset.range d,
        A ^ m * (t * B) ^ (d + 1 - m) * (Nat.choose (d + 1) m : ℝ)) =
        t ^ 2 * ∑ m ∈ Finset.range d,
          (A ^ m * B ^ (d + 1 - m) * t ^ (d - 1 - m) * (Nat.choose (d + 1) m : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hpow_t : (t * B) ^ (d + 1 - m) = t ^ 2 * (B ^ (d + 1 - m) * t ^ (d - 1 - m)) := by
        rw [mul_pow, show d + 1 - m = 2 + (d - 1 - m) by omega, pow_add]; ring
      rw [hpow_t]; ring
    rw [hrest]; ring
  let R : ℝ := ((d + 1 : ℕ) : ℝ) * A ^ d +
    ∑ m ∈ Finset.range d, (A ^ m * B ^ (d + 1 - m) * t ^ (d - 1 - m) * (Nat.choose (d + 1) m : ℝ))
  refine ⟨R, ?_, ?_⟩
  · rw [hpow, hsq, hbin]
    have hA_pow : A ^ (d + 1) = ‖z‖ ^ (2 * (d + 1)) := by
      dsimp [A]; rw [← pow_mul, mul_comm]
    have hlin : ((d + 1 : ℕ) : ℝ) * A ^ d * (t * (2 * (z * starRingEnd ℂ w).re)) =
        2 * ((d + 1 : ℕ) : ℝ) * (primalOfDualPointwise (d + 1) z * starRingEnd ℂ w).re * t := by
      dsimp [A]
      rw [primalOfDualPointwise_def, Nat.add_sub_cancel, ← pow_mul, mul_comm 2 d,
        mul_assoc ((‖z‖ ^ (d * 2) : ℝ) : ℂ), Complex.re_ofReal_mul]
      ring
    dsimp [R, B]
    linarith [hA_pow, hlin]
  · intro ht
    have hA_le : 0 ≤ A ∧ A ≤ (‖z‖ + 1) ^ 2 := by
      dsimp [A]
      refine ⟨sq_nonneg _, ?_⟩
      nlinarith [norm_nonneg z]
    have hB_le : |B| ≤ 2 * (‖z‖ + 1) := by
      dsimp [B]
      have hre : |(z * starRingEnd ℂ w).re| ≤ ‖z‖ := by
        calc |(z * starRingEnd ℂ w).re|
            ≤ ‖z * starRingEnd ℂ w‖ := Complex.abs_re_le_norm _
          _ = ‖z‖ * ‖w‖ := by rw [norm_mul, RCLike.norm_conj]
          _ = ‖z‖ := by rw [hw, mul_one]
      have h1 := abs_add_le (2 * (z * starRingEnd ℂ w).re) t
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith
    have hterm1 : ((d + 1 : ℕ) : ℝ) * A ^ d ≤ 2 ^ (d + 1) * (‖z‖ + 1) ^ (2 * (d + 1)) := by
      have hj_le : ((d + 1 : ℕ) : ℝ) ≤ 2 ^ (d + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := d + 1)).le
      have hA_pow : A ^ d ≤ (‖z‖ + 1) ^ (2 * (d + 1)) := by
        calc A ^ d ≤ ((‖z‖ + 1) ^ 2) ^ d := pow_le_pow_left₀ hA_le.1 hA_le.2 _
          _ = (‖z‖ + 1) ^ (2 * d) := by rw [← pow_mul]
          _ ≤ (‖z‖ + 1) ^ (2 * (d + 1)) :=
              pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega)
      exact mul_le_mul hj_le hA_pow (pow_nonneg hA_le.1 _) (by positivity)
    have hsum_le : |∑ m ∈ Finset.range d,
        (A ^ m * B ^ (d + 1 - m) * t ^ (d - 1 - m) * (Nat.choose (d + 1) m : ℝ))| ≤
        2 ^ (d + 1) * 2 ^ (d + 1) * (‖z‖ + 1) ^ (2 * (d + 1)) := by
      calc |∑ m ∈ Finset.range d,
            (A ^ m * B ^ (d + 1 - m) * t ^ (d - 1 - m) * (Nat.choose (d + 1) m : ℝ))|
          ≤ ∑ m ∈ Finset.range d,
            |A ^ m * B ^ (d + 1 - m) * t ^ (d - 1 - m) * (Nat.choose (d + 1) m : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range d,
            (Nat.choose (d + 1) m : ℝ) * (‖z‖ + 1) ^ (2 * (d + 1)) * 2 ^ (d + 1) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [Finset.mem_range] at hm
            simp only [abs_mul, abs_pow,
              abs_of_nonneg (pow_nonneg hA_le.1 m),
              abs_of_nonneg (Nat.cast_nonneg ((d + 1).choose m) : (0 : ℝ) ≤ _)]
            have hAm : A ^ m ≤ (‖z‖ + 1) ^ (2 * m) := by
              calc A ^ m ≤ ((‖z‖ + 1) ^ 2) ^ m := pow_le_pow_left₀ hA_le.1 hA_le.2 _
                _ = (‖z‖ + 1) ^ (2 * m) := by rw [← pow_mul]
            have hBm : |B| ^ (d + 1 - m) ≤ 2 ^ (d + 1) * (‖z‖ + 1) ^ (d + 1 - m) := by
              calc |B| ^ (d + 1 - m) ≤ (2 * (‖z‖ + 1)) ^ (d + 1 - m) :=
                    pow_le_pow_left₀ (abs_nonneg _) hB_le _
                _ = 2 ^ (d + 1 - m) * (‖z‖ + 1) ^ (d + 1 - m) := mul_pow _ _ _
                _ ≤ 2 ^ (d + 1) * (‖z‖ + 1) ^ (d + 1 - m) :=
                    mul_le_mul_of_nonneg_right
                      (pow_le_pow_right₀ (by norm_num) (by omega))
                      (pow_nonneg (by linarith [norm_nonneg z]) _)
            have htm : |t| ^ (d - 1 - m) ≤ 1 := pow_le_one₀ (abs_nonneg _) ht
            have hAB : A ^ m * |B| ^ (d + 1 - m) ≤ 2 ^ (d + 1) * (‖z‖ + 1) ^ (2 * (d + 1)) := by
              calc A ^ m * |B| ^ (d + 1 - m)
                  ≤ (‖z‖ + 1) ^ (2 * m) * (2 ^ (d + 1) * (‖z‖ + 1) ^ (d + 1 - m)) :=
                    mul_le_mul hAm hBm (pow_nonneg (abs_nonneg _) _)
                      (pow_nonneg (by linarith [norm_nonneg z]) _)
                _ = 2 ^ (d + 1) * ((‖z‖ + 1) ^ (2 * m + (d + 1 - m))) := by
                    rw [mul_left_comm, ← pow_add, mul_comm]
                _ ≤ 2 ^ (d + 1) * (‖z‖ + 1) ^ (2 * (d + 1)) :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega)) (by positivity)
            calc A ^ m * |B| ^ (d + 1 - m) * |t| ^ (d - 1 - m) * (Nat.choose (d + 1) m : ℝ)
                ≤ A ^ m * |B| ^ (d + 1 - m) * 1 * (Nat.choose (d + 1) m : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htm (by positivity))
                    (Nat.cast_nonneg _)
              _ = (Nat.choose (d + 1) m : ℝ) * (A ^ m * |B| ^ (d + 1 - m)) := by ring
              _ ≤ (Nat.choose (d + 1) m : ℝ) * (2 ^ (d + 1) * (‖z‖ + 1) ^ (2 * (d + 1))) :=
                  mul_le_mul_of_nonneg_left hAB (Nat.cast_nonneg _)
              _ = (Nat.choose (d + 1) m : ℝ) * (‖z‖ + 1) ^ (2 * (d + 1)) * 2 ^ (d + 1) := by ring
        _ = (∑ m ∈ Finset.range d, (Nat.choose (d + 1) m : ℝ)) *
              (‖z‖ + 1) ^ (2 * (d + 1)) * 2 ^ (d + 1) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ (2 ^ (d + 1) : ℝ) * (‖z‖ + 1) ^ (2 * (d + 1)) * 2 ^ (d + 1) := by
            have hsum_choose :
                (∑ m ∈ Finset.range d, (Nat.choose (d + 1) m : ℝ)) ≤ 2 ^ (d + 1) := by
              calc (∑ m ∈ Finset.range d, (Nat.choose (d + 1) m : ℝ))
                  ≤ ∑ m ∈ Finset.range (d + 1 + 1), (Nat.choose (d + 1) m : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                      fun _ _ _ ↦ Nat.cast_nonneg _
                _ = 2 ^ (d + 1) := by exact_mod_cast Nat.sum_range_choose (d + 1)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsum_choose (by positivity)) (by positivity)
        _ = (2 ^ (d + 1) : ℝ) * 2 ^ (d + 1) * (‖z‖ + 1) ^ (2 * (d + 1)) := by ring
    dsimp [R]
    calc |((d + 1 : ℕ) : ℝ) * A ^ d +
          ∑ m ∈ Finset.range d,
            (A ^ m * B ^ (d + 1 - m) * t ^ (d - 1 - m) * (Nat.choose (d + 1) m : ℝ))|
        ≤ |((d + 1 : ℕ) : ℝ) * A ^ d| +
            |∑ m ∈ Finset.range d,
              (A ^ m * B ^ (d + 1 - m) * t ^ (d - 1 - m) * (Nat.choose (d + 1) m : ℝ))| :=
          abs_add_le _ _
      _ ≤ (2 ^ (d + 1) : ℝ) * (‖z‖ + 1) ^ (2 * (d + 1)) +
            (2 ^ (d + 1) : ℝ) * 2 ^ (d + 1) * (‖z‖ + 1) ^ (2 * (d + 1)) := by
          rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hA_le.1 _))]
          exact add_le_add hterm1 hsum_le
      _ ≤ 2 ^ (2 * (d + 1) + 1) * (‖z‖ + 1) ^ (2 * (d + 1)) := by
          have h2j : (2 ^ (d + 1) : ℝ) + (2 ^ (d + 1) : ℝ) * 2 ^ (d + 1) ≤
              2 ^ (2 * (d + 1) + 1) := by
            have h1 : (2 ^ (d + 1) : ℝ) ≤ 2 ^ (2 * (d + 1)) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have h2 : (2 : ℝ) ^ (2 * (d + 1)) = 2 ^ (d + 1) * 2 ^ (d + 1) := by
              rw [two_mul, pow_add]
            have h3 : (2 : ℝ) ^ (2 * (d + 1) + 1) = 2 ^ (2 * (d + 1)) + 2 ^ (2 * (d + 1)) := by
              rw [pow_succ]; ring
            linarith
          nlinarith [show (0 : ℝ) ≤ (‖z‖ + 1) ^ (2 * (d + 1)) by positivity]

omit [Fact (0 < T)] in
private lemma star_fourier_apply (n : ℤ) (x : AddCircle T) :
    starRingEnd ℂ (fourier n x) = fourier (-n) x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat,
    Int.cast_neg]
  ring

/-- **Polynomial Derivative Formula (Eq. (3.2))**: for $j \ge 1$,
$G \in L^{2j}(\mathbb{T}_T)$, $F = (G\overline{G})^{j-1}G$, and $n \in \mathbb{Z}$,
$$\left.\frac{d}{dt}\left(\|G + t e_n\|_{2j}\right)^{2j}\right|_{t = 0}
  = 2j\,\mathrm{Re}\,\widehat{F}(n).$$
-/
theorem hasDerivAt_norm_add_smul_fourier {j : ℕ} (hj : 1 ≤ j)
    (G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))) (n : ℤ) :
    HasDerivAt
      (fun t : ℝ ↦ ‖G + t • fourierLp (T := T) j n‖ ^ (2 * j))
      (2 * (j : ℝ) * (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h0 : ‖G + (0 : ℝ) • fourierLp (T := T) j n‖ ^ (2 * j) = ‖G‖ ^ (2 * j) := by simp
  have hexp : (dualEvenExponent j).toReal = (2 * j : ℕ) := by
    rw [dualEvenExponent_def, ENNReal.toReal_natCast]
  have hnorm_pow : ∀ H : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T)),
      ‖H‖ ^ (2 * j) = ∫ x : AddCircle T, ‖(⇑H) x‖ ^ (2 * j) ∂haarAddCircle := by
    intro H
    rw [Lp.norm_def, (Lp.memLp H).eLpNorm_eq_integral_rpow_norm
      (dualEvenExponent_ne_zero hj) (dualEvenExponent_ne_top j),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)]
    simp only [hexp, Real.rpow_natCast]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  let C_dom : ℝ := 2 ^ (2 * j + 1) * ∫ x : AddCircle T, (‖(G : AddCircle T → ℂ) x‖ + 1) ^ (2 * j)
    ∂haarAddCircle
  have hint_dom : Integrable (fun x : AddCircle T ↦ (‖(G : AddCircle T → ℂ) x‖ + 1) ^ (2 * j))
      haarAddCircle := by
    have hmem : MemLp (fun x : AddCircle T ↦ ‖(G : AddCircle T → ℂ) x‖ + 1)
        (dualEvenExponent j) haarAddCircle :=
      (Lp.memLp G).norm.add (memLp_const (1 : ℝ))
    have h2j_int := hmem.integrable_norm_rpow (dualEvenExponent_ne_zero hj)
      (dualEvenExponent_ne_top j)
    simp only [hexp, Real.rpow_natCast] at h2j_int
    refine h2j_int.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (by positivity)]
  have hslope_bound : ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
      ‖t⁻¹ • (‖G + t • fourierLp (T := T) j n‖ ^ (2 * j) -
        ‖G + (0 : ℝ) • fourierLp (T := T) j n‖ ^ (2 * j)) -
        2 * (j : ℝ) * (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re‖ ≤
      |t| * C_dom := by
    intro t ht ht1
    rw [h0, hnorm_pow (G + t • fourierLp j n), hnorm_pow G]
    have hae_gt : (⇑(G + t • fourierLp (T := T) j n)) =ᵐ[haarAddCircle]
        fun x : AddCircle T ↦ (G : AddCircle T → ℂ) x + (t : ℂ) * fourier n x := by
      filter_upwards [Lp.coeFn_add G (t • fourierLp j n), Lp.coeFn_smul t (fourierLp j n),
        fourierLp_coeFn (T := T) j n] with x hadd hsm hf
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul] at hadd hsm ⊢
      rw [hadd, hsm, hf]
    have hint_gt : Integrable (fun x : AddCircle T ↦
        ‖(G : AddCircle T → ℂ) x + (t : ℂ) * fourier n x‖ ^ (2 * j)) haarAddCircle := by
      have h1 := ((Lp.memLp (G + t • fourierLp (T := T) j n)).integrable_norm_rpow
        (dualEvenExponent_ne_zero hj) (dualEvenExponent_ne_top j))
      simp only [hexp, Real.rpow_natCast] at h1
      refine h1.congr (hae_gt.symm.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [hx]
    have hint_G : Integrable (fun x : AddCircle T ↦ ‖(G : AddCircle T → ℂ) x‖ ^ (2 * j))
        haarAddCircle := by
      have h1 := (Lp.memLp G).integrable_norm_rpow (dualEvenExponent_ne_zero hj)
        (dualEvenExponent_ne_top j)
      simp only [hexp, Real.rpow_natCast] at h1
      exact h1
    have hF_mem := memLp_primalPower hj (Lp.memLp G)
    have hF_int : Integrable (fun x : AddCircle T ↦
        2 * (j : ℝ) * (primalPower j (G : AddCircle T → ℂ) x * starRingEnd ℂ (fourier n x)).re)
        haarAddCircle := by
      have h1 : Integrable (fun x : AddCircle T ↦
          fourier (-n) x • primalPower j (G : AddCircle T → ℂ) x) haarAddCircle :=
        (hF_mem.integrable (one_le_specialExponent hj)).bdd_mul
          (fourier (-n)).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [fourier_apply, Circle.norm_coe])
      have h2 := Complex.reCLM.integrable_comp h1
      refine (h2.const_mul (2 * (j : ℝ))).congr (Eventually.of_forall fun x ↦ ?_)
      simp only [Complex.reCLM_apply, smul_eq_mul, star_fourier_apply, mul_comm (fourier (-n) x)]
    have hfc_re : (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re =
        ∫ x : AddCircle T,
          (primalPower j (G : AddCircle T → ℂ) x * starRingEnd ℂ (fourier n x)).re
          ∂haarAddCircle := by
      have hint1 : Integrable (fun x : AddCircle T ↦
          fourier (-n) x • primalPower j (G : AddCircle T → ℂ) x) haarAddCircle :=
        (hF_mem.integrable (one_le_specialExponent hj)).bdd_mul
          (fourier (-n)).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [fourier_apply, Circle.norm_coe])
      have hcomm := Complex.reCLM.integral_comp_comm hint1
      change Complex.reCLM (∫ x : AddCircle T,
        fourier (-n) x • primalPower j (G : AddCircle T → ℂ) x ∂haarAddCircle) = _
      rw [← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Complex.reCLM_apply, smul_eq_mul, star_fourier_apply, mul_comm (fourier (-n) x)]
    have hint_eq : (∫ x : AddCircle T, ‖(⇑(G + t • fourierLp (T := T) j n)) x‖ ^ (2 * j)
        ∂haarAddCircle) - (∫ x : AddCircle T, ‖(⇑G) x‖ ^ (2 * j) ∂haarAddCircle) -
        t * (2 * (j : ℝ) * (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re) =
        ∫ x : AddCircle T,
          (‖(G : AddCircle T → ℂ) x + (t : ℂ) * fourier n x‖ ^ (2 * j) -
            ‖(G : AddCircle T → ℂ) x‖ ^ (2 * j) -
            2 * (j : ℝ) *
              (primalPower j (G : AddCircle T → ℂ) x * starRingEnd ℂ (fourier n x)).re * t)
          ∂haarAddCircle := by
      have hcongr1 : (∫ x : AddCircle T,
          ‖(⇑(G + t • fourierLp (T := T) j n)) x‖ ^ (2 * j) ∂haarAddCircle) =
          ∫ x : AddCircle T, ‖(G : AddCircle T → ℂ) x + (t : ℂ) * fourier n x‖ ^ (2 * j)
            ∂haarAddCircle :=
        integral_congr_ae (hae_gt.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      have hsub1 : (∫ x : AddCircle T,
            ‖(G : AddCircle T → ℂ) x + (t : ℂ) * fourier n x‖ ^ (2 * j) ∂haarAddCircle) -
          (∫ x : AddCircle T, ‖(G : AddCircle T → ℂ) x‖ ^ (2 * j) ∂haarAddCircle) =
          ∫ x : AddCircle T, (‖(G : AddCircle T → ℂ) x + (t : ℂ) * fourier n x‖ ^ (2 * j) -
            ‖(G : AddCircle T → ℂ) x‖ ^ (2 * j)) ∂haarAddCircle :=
        (integral_sub hint_gt hint_G).symm
      have hsub2 : (∫ x : AddCircle T,
            (‖(G : AddCircle T → ℂ) x + (t : ℂ) * fourier n x‖ ^ (2 * j) -
              ‖(G : AddCircle T → ℂ) x‖ ^ (2 * j)) ∂haarAddCircle) -
          (∫ x : AddCircle T, t * (2 * (j : ℝ) *
            (primalPower j (G : AddCircle T → ℂ) x * starRingEnd ℂ (fourier n x)).re)
            ∂haarAddCircle) =
          ∫ x : AddCircle T, ((‖(G : AddCircle T → ℂ) x + (t : ℂ) * fourier n x‖ ^ (2 * j) -
            ‖(G : AddCircle T → ℂ) x‖ ^ (2 * j)) -
            t * (2 * (j : ℝ) *
              (primalPower j (G : AddCircle T → ℂ) x * starRingEnd ℂ (fourier n x)).re))
            ∂haarAddCircle :=
        (integral_sub (hint_gt.sub hint_G) (hF_int.const_mul t)).symm
      rw [hcongr1, hsub1, hfc_re, ← integral_const_mul, ← integral_const_mul, hsub2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; ring
    have hrew_slope : t⁻¹ • ((∫ x : AddCircle T,
          ‖(⇑(G + t • fourierLp (T := T) j n)) x‖ ^ (2 * j) ∂haarAddCircle) -
          (∫ x : AddCircle T, ‖(⇑G) x‖ ^ (2 * j) ∂haarAddCircle)) -
        2 * (j : ℝ) * (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re =
        t⁻¹ * ((∫ x : AddCircle T,
          ‖(⇑(G + t • fourierLp (T := T) j n)) x‖ ^ (2 * j) ∂haarAddCircle) -
          (∫ x : AddCircle T, ‖(⇑G) x‖ ^ (2 * j) ∂haarAddCircle) -
          t * (2 * (j : ℝ) * (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re)) := by
      rw [smul_eq_mul]
      calc t⁻¹ * ((∫ x : AddCircle T,
              ‖(⇑(G + t • fourierLp (T := T) j n)) x‖ ^ (2 * j) ∂haarAddCircle) -
              (∫ x : AddCircle T, ‖(⇑G) x‖ ^ (2 * j) ∂haarAddCircle)) -
            2 * (j : ℝ) * (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re
          = t⁻¹ * ((∫ x : AddCircle T,
              ‖(⇑(G + t • fourierLp (T := T) j n)) x‖ ^ (2 * j) ∂haarAddCircle) -
              (∫ x : AddCircle T, ‖(⇑G) x‖ ^ (2 * j) ∂haarAddCircle)) -
            (t⁻¹ * t) *
              (2 * (j : ℝ) * (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re) := by
            rw [inv_mul_cancel₀ ht, one_mul]
        _ = _ := by ring
    rw [hrew_slope, hint_eq, Real.norm_eq_abs, abs_mul, abs_inv]
    have hpt_bound : ∀ x : AddCircle T,
        ‖‖(G : AddCircle T → ℂ) x + (t : ℂ) * fourier n x‖ ^ (2 * j) -
          ‖(G : AddCircle T → ℂ) x‖ ^ (2 * j) -
          2 * (j : ℝ) *
            (primalPower j (G : AddCircle T → ℂ) x * starRingEnd ℂ (fourier n x)).re * t‖ ≤
        t ^ 2 * (2 ^ (2 * j + 1) * (‖(G : AddCircle T → ℂ) x‖ + 1) ^ (2 * j)) := by
      intro x
      obtain ⟨R, hR_eq, hR_le⟩ := norm_add_mul_unit_pow_two_mul hj ((G : AddCircle T → ℂ) x)
        (fourier n x) (by rw [fourier_apply, Circle.norm_coe]) t
      have hsub : ‖(G : AddCircle T → ℂ) x + (t : ℂ) * fourier n x‖ ^ (2 * j) -
          ‖(G : AddCircle T → ℂ) x‖ ^ (2 * j) -
          2 * (j : ℝ) *
            (primalPower j (G : AddCircle T → ℂ) x * starRingEnd ℂ (fourier n x)).re * t =
          t ^ 2 * R := by
        rw [primalPower_apply]
        linarith
      rw [hsub, Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (hR_le ht1) (sq_nonneg t)
    have hint_norm_le := norm_integral_le_of_norm_le
      ((hint_dom.const_mul (2 ^ (2 * j + 1))).const_mul (t ^ 2) |>.congr
        (Eventually.of_forall fun x ↦ by ring))
      (Eventually.of_forall hpt_bound)
    rw [integral_const_mul, integral_const_mul] at hint_norm_le
    calc |t|⁻¹ * ‖∫ x : AddCircle T,
          (‖(G : AddCircle T → ℂ) x + (t : ℂ) * fourier n x‖ ^ (2 * j) -
            ‖(G : AddCircle T → ℂ) x‖ ^ (2 * j) -
            2 * (j : ℝ) *
              (primalPower j (G : AddCircle T → ℂ) x * starRingEnd ℂ (fourier n x)).re * t)
          ∂haarAddCircle‖
        ≤ |t|⁻¹ * (t ^ 2 * C_dom) :=
          mul_le_mul_of_nonneg_left hint_norm_le (inv_nonneg.mpr (abs_nonneg _))
      _ = |t| * C_dom := by
          dsimp [C_dom]
          rw [← sq_abs, sq]
          field_simp [abs_ne_zero.mpr ht]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [zero_add]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using (tendsto_norm_zero.mono_left nhdsWithin_le_nhds).mul_const C_dom)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℝ) zero_lt_one)]
    with t ht_ne ht1
  rw [mem_compl_singleton_iff] at ht_ne
  rw [mem_closedBall, Real.dist_eq, sub_zero] at ht1
  have hb := hslope_bound t ht_ne ht1
  simp only [Real.norm_eq_abs] at hb ⊢
  exact hb

/-! ### Theorem 2.1 and Over-Majorization (Eq. (3.3)) -/

/-- **Over-Majorization Inequality (Eq. (3.3))**: for the unique maximizer
$G \in PD^{2j}_{(g,f)}$ of $\Phi_f$, $F = (G\overline{G})^{j-1}G$ satisfies
$$\widehat{F}(n) \ge \frac{\|G\|_{2j}^{2j}}{\Phi_f(G)}\,|\widehat{f}(n)| \ge |\widehat{f}(n)|$$
for every $n \in \mathbb{Z}$ (with the first inequality holding whenever $\Phi_f(G) > 0$). -/
theorem over_majorize_maximizer {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle)
    {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))}
    (hG : G ∈ dualConstraintSet j f)
    (hmax : ∀ H ∈ dualConstraintSet j f, phiFunctional (j := j) f H ≤ phiFunctional (j := j) f G)
    (n : ℤ) :
    (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).im = 0 ∧
      (0 < phiFunctional (j := j) f G →
        (‖G‖ ^ (2 * j) / phiFunctional (j := j) f G) * ‖fourierCoeff f n‖ ≤
          (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re) ∧
      ‖fourierCoeff f n‖ ≤ (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re := by
  have : Fact (1 ≤ dualEvenExponent j) :=
    ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
  have hF_pd := isFourierMajorant_primalPower_self hj (Lp.memLp G)
    ((isPosDefLp_iff_isFourierMajorant hj G).mp hG.1.1)
  have hover_pos : 0 < phiFunctional (j := j) f G →
      (‖G‖ ^ (2 * j) / phiFunctional (j := j) f G) * ‖fourierCoeff f n‖ ≤
        (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re := by
    intro hM_pos
    rcases eq_or_ne (fourierCoeff f n) 0 with hfn0 | hfn_ne
    · rw [hfn0, norm_zero, mul_zero]
      exact hF_pd.re_fourierCoeff_nonneg n
    · set M : ℝ := phiFunctional (j := j) f G
      set r₀ : ℝ := (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal
      have hr₀_eq : r₀ = ‖G‖ := hG.2.symm
      have hr₀_pos : 0 < r₀ := by
        rw [hr₀_eq]
        by_contra! hle
        have hG0 : G = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg G))
        change 0 < phiFunctional (j := j) f G at hM_pos
        rw [hG0, phiFunctional_zero] at hM_pos
        exact lt_irrefl 0 hM_pos
      let num : ℝ → ℝ := fun t ↦ ‖G + t • fourierLp (T := T) j n‖ ^ (2 * j)
      let den : ℝ → ℝ := fun t ↦ (M + t * ‖fourierCoeff f n‖) ^ (2 * j)
      let Q : ℝ → ℝ := fun t ↦ num t / den t
      have hden_pos : ∀ t : ℝ, 0 ≤ t → 0 < den t := fun t ht ↦
        pow_pos (add_pos_of_pos_of_nonneg hM_pos (mul_nonneg ht (norm_nonneg _))) _
      have hQ_min : ∀ t : ℝ, 0 ≤ t → Q 0 ≤ Q t := by
        intro t ht
        let Gt : Lp ℂ (dualEvenExponent j) haarAddCircle := G + t • fourierLp (T := T) j n
        have hGt_pd : Gt ∈ posDefSuppSet j f := by
          rcases eq_or_lt_of_le ht with rfl | ht_pos
          · simpa [Gt] using hG.1
          · have hs : 0 < 1 + t := by linarith
            have hconv := (convex_posDefSuppSet hj f) hG.1 (mem_posDefSuppSet_fourierLp hfn_ne)
              (div_nonneg zero_le_one hs.le) (div_nonneg ht_pos.le hs.le)
              (by field_simp [hs.ne'])
            have hsc := smul_mem_posDefSuppSet hj hconv hs.le
            have hGt_eq : (1 + t) • ((1 / (1 + t)) • G +
                (t / (1 + t)) • fourierLp (T := T) j n) = Gt := by
              dsimp [Gt]
              rw [smul_add, smul_smul, smul_smul,
                mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne', one_smul]
            rwa [hGt_eq] at hsc
        have hGt_phi : phiFunctional (j := j) f Gt = M + t * ‖fourierCoeff f n‖ := by
          have ht_pd : t • fourierLp (T := T) j n ∈ posDefSet j T :=
            (smul_mem_posDefSuppSet hj (mem_posDefSuppSet_fourierLp hfn_ne) ht).1
          change phiFunctional (j := j) f (G + t • fourierLp (T := T) j n) = _
          dsimp [M]
          rw [phiFunctional_add hj hf hG.1.1 ht_pd,
            phiFunctional_smul hj (c := t), phiFunctional_fourierLp]
        have hGt_norm_pos : 0 < ‖Gt‖ := by
          by_contra! hle
          have hGt0 : Gt = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg Gt))
          rw [hGt0, phiFunctional_zero] at hGt_phi
          have : 0 < M + t * ‖fourierCoeff f n‖ :=
            add_pos_of_pos_of_nonneg hM_pos (mul_nonneg ht (norm_nonneg _))
          linarith
        let Ht : Lp ℂ (dualEvenExponent j) haarAddCircle := (r₀ / ‖Gt‖) • Gt
        have hHt_mem : Ht ∈ dualConstraintSet j f := by
          refine ⟨smul_mem_posDefSuppSet hj hGt_pd (div_nonneg hr₀_pos.le hGt_norm_pos.le), ?_⟩
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr₀_pos.le hGt_norm_pos.le),
            div_mul_cancel₀ _ hGt_norm_pos.ne']
        have hHt_le : phiFunctional (j := j) f Ht ≤ M := hmax Ht hHt_mem
        have hHt_phi : phiFunctional (j := j) f Ht =
            (r₀ / ‖Gt‖) * (M + t * ‖fourierCoeff f n‖) := by
          dsimp [Ht]; rw [phiFunctional_smul hj (c := r₀ / ‖Gt‖), hGt_phi]
        have h1 : (r₀ / ‖Gt‖) * (M + t * ‖fourierCoeff f n‖) ≤ M := by linarith
        have h2 : M + t * ‖fourierCoeff f n‖ ≤ (‖Gt‖ / r₀) * M := by
          have h3 := (mul_le_mul_iff_of_pos_left hGt_norm_pos).mpr h1
          rw [← mul_assoc, mul_div_cancel₀ _ hGt_norm_pos.ne'] at h3
          have h4 := (div_le_div_iff_of_pos_right hr₀_pos).mpr h3
          rwa [mul_div_cancel_left₀ _ hr₀_pos.ne', mul_comm ‖Gt‖ M, mul_div_assoc, mul_comm M] at h4
        have h3 : (M + t * ‖fourierCoeff f n‖) ^ (2 * j) ≤ ((‖Gt‖ / r₀) * M) ^ (2 * j) :=
          pow_le_pow_left₀ (add_nonneg hM_pos.le (mul_nonneg ht (norm_nonneg _))) h2 _
        rw [mul_pow, div_pow] at h3
        dsimp [Q, num, den]
        have hden0 : 0 < M ^ (2 * j) := pow_pos hM_pos _
        have hr₀2j : 0 < r₀ ^ (2 * j) := pow_pos hr₀_pos _
        simp only [zero_smul, add_zero, zero_mul]
        rw [div_le_div_iff₀ hden0 (hden_pos t ht), ← hr₀_eq]
        have h4 : (M + t * ‖fourierCoeff f n‖) ^ (2 * j) * r₀ ^ (2 * j) ≤
            ‖Gt‖ ^ (2 * j) * M ^ (2 * j) := by
          have := (mul_le_mul_iff_of_pos_right hr₀2j).mpr h3
          rw [mul_right_comm, div_mul_cancel₀ _ hr₀2j.ne'] at this
          exact this
        simpa only [Gt, mul_comm (r₀ ^ (2 * j))] using h4
      have hderiv_num : HasDerivAt num
          (2 * (j : ℝ) * (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re) 0 :=
        hasDerivAt_norm_add_smul_fourier hj G n
      have hderiv_den : HasDerivAt den
          (2 * (j : ℝ) * M ^ (2 * j - 1) * ‖fourierCoeff f n‖) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ M + t * ‖fourierCoeff f n‖) ‖fourierCoeff f n‖ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖fourierCoeff f n‖ |>.const_add M
        have hpow_d := hlin.pow (2 * j)
        simp only [zero_mul, add_zero, Nat.cast_mul, Nat.cast_ofNat] at hpow_d
        exact hpow_d.congr_deriv (by ring)
      have hderiv_Q := hderiv_num.div hderiv_den (hden_pos 0 le_rfl).ne'
      have hslope_tend : Tendsto (slope Q 0) (𝓝[>] 0)
          (𝓝 (((2 * (j : ℝ) * (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re) * den 0 -
            num 0 * (2 * (j : ℝ) * M ^ (2 * j - 1) * ‖fourierCoeff f n‖)) / (den 0) ^ 2)) := by
        have hsub_ioi : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun x hx ↦ ne_of_gt hx
        have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_Q).mono_left
          (nhdsWithin_mono (0 : ℝ) hsub_ioi)
        refine h0.congr fun t ↦ ?_
        simp only [slope_def_field, zero_add, sub_zero, smul_eq_mul, Pi.div_apply, Q,
          div_eq_inv_mul]
      have hderiv_nonneg : 0 ≤
          ((2 * (j : ℝ) * (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re) * den 0 -
            num 0 * (2 * (j : ℝ) * M ^ (2 * j - 1) * ‖fourierCoeff f n‖)) / (den 0) ^ 2 := by
        refine ge_of_tendsto hslope_tend ?_
        refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
        rw [slope_def_field, sub_zero]
        exact div_nonneg (sub_nonneg.mpr (hQ_min t ht.le)) ht.le
      have hnum0 : num 0 = ‖G‖ ^ (2 * j) := by simp [num]
      have hden0 : den 0 = M ^ (2 * j) := by simp [den]
      have hden0_pos : 0 < (den 0) ^ 2 := sq_pos_of_pos (hden_pos 0 le_rfl)
      have hnum_nn : 0 ≤
          (2 * (j : ℝ) * (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re) * M ^ (2 * j) -
            ‖G‖ ^ (2 * j) * (2 * (j : ℝ) * M ^ (2 * j - 1) * ‖fourierCoeff f n‖) := by
        have h1 := (div_nonneg_iff.mp hderiv_nonneg).resolve_right (fun h ↦ by linarith)
        rw [hnum0, hden0] at h1
        exact h1.1
      have hM_split : M ^ (2 * j) = M ^ (2 * j - 1) * M := by
        rw [← pow_succ]; congr 1; omega
      have hc_pos : 0 < 2 * (j : ℝ) * M ^ (2 * j - 1) := by positivity
      have hmul_le : ‖G‖ ^ (2 * j) * ‖fourierCoeff f n‖ ≤
          (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re * M := by
        have h2 : (2 * (j : ℝ) * M ^ (2 * j - 1)) *
            (‖G‖ ^ (2 * j) * ‖fourierCoeff f n‖) ≤
            (2 * (j : ℝ) * M ^ (2 * j - 1)) *
              ((fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re * M) := by
          have h3 : (2 * (j : ℝ) * (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re) *
              (M ^ (2 * j - 1) * M) -
              ‖G‖ ^ (2 * j) * (2 * (j : ℝ) * M ^ (2 * j - 1) * ‖fourierCoeff f n‖) =
              (2 * (j : ℝ) * M ^ (2 * j - 1)) *
                ((fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re * M -
                  ‖G‖ ^ (2 * j) * ‖fourierCoeff f n‖) := by ring
          rw [hM_split, h3] at hnum_nn
          have := nonneg_of_mul_nonneg_right hnum_nn hc_pos
          linarith
        exact le_of_mul_le_mul_left h2 hc_pos
      rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
      exact hmul_le
  refine ⟨hF_pd.im_fourierCoeff_eq_zero n, hover_pos, ?_⟩
  rcases eq_or_ne (fourierCoeff f n) 0 with hfn0 | hfn_ne
  · rw [hfn0, norm_zero]
    exact hF_pd.re_fourierCoeff_nonneg n
  · have hf_ne : eLpNorm f (specialExponent j) haarAddCircle ≠ 0 := by
      intro hz
      have hae : f =ᵐ[haarAddCircle] 0 :=
        (eLpNorm_eq_zero_iff (specialExponent_ne_zero hj)).mp hz
      rw [fourierCoeff_congr_ae hae] at hfn_ne
      have h0 : fourierCoeff (0 : AddCircle T → ℂ) n = 0 := by
        change ∫ x : AddCircle T, fourier (-n) x • (0 : ℂ) ∂haarAddCircle = 0
        simp
      exact hfn_ne h0
    obtain ⟨_, H₀, hH₀_mem, hH₀_pos⟩ :=
      dualConstraintSet_nonempty_of_eLpNorm_ne_zero hj hf hf_ne
    have hM_pos : 0 < phiFunctional (j := j) f G :=
      lt_of_lt_of_le hH₀_pos (hmax H₀ hH₀_mem)
    have hM_le : phiFunctional (j := j) f G ≤ ‖G‖ ^ (2 * j) :=
      phiFunctional_maximizer_le_norm_pow hj hf hG
    have hratio_ge : 1 ≤ ‖G‖ ^ (2 * j) / phiFunctional (j := j) f G :=
      (one_le_div hM_pos).mpr hM_le
    calc ‖fourierCoeff f n‖ = 1 * ‖fourierCoeff f n‖ := (one_mul _).symm
      _ ≤ (‖G‖ ^ (2 * j) / phiFunctional (j := j) f G) * ‖fourierCoeff f n‖ :=
          mul_le_mul_of_nonneg_right hratio_ge (norm_nonneg _)
      _ ≤ (fourierCoeff (primalPower j (G : AddCircle T → ℂ)) n).re := hover_pos hM_pos

/-- **Theorem 2.1**: for every positive integer $j \ge 1$ and every
$f \in L^{2j/(2j-1)}(\mathbb{T}_T)$ with dual conjugate $g = |f|^{1/(2j-1)}\mathrm{sgn}(f)$,
there is a unique $G \in PD^{2j}_{(g,f)}$ maximizing $\Phi_f$, and $F := (G\overline{G})^{j-1}G$
satisfies $\|F\|_{2j/(2j-1)} = \|f\|_{2j/(2j-1)}$ and majorizes $f$ (`IsFourierMajorant f F`). -/
theorem theorem_maximizer {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle) :
    ∃! G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T)),
      G ∈ dualConstraintSet j f ∧
        (∀ H ∈ dualConstraintSet j f, phiFunctional (j := j) f H ≤ phiFunctional (j := j) f G) ∧
        eLpNorm (primalPower j (G : AddCircle T → ℂ)) (specialExponent j) haarAddCircle =
          eLpNorm f (specialExponent j) haarAddCircle ∧
        IsFourierMajorant f (primalPower j (G : AddCircle T → ℂ)) := by
  obtain ⟨G, ⟨hG_mem, hG_max⟩, hG_uniq⟩ := existsUnique_dualMaximizer hj hf
  have hF_norm : eLpNorm (primalPower j (G : AddCircle T → ℂ)) (specialExponent j) haarAddCircle =
      eLpNorm f (specialExponent j) haarAddCircle := by
    have hF_mem := memLp_primalPower hj (Lp.memLp G)
    rw [← ENNReal.ofReal_toReal hF_mem.eLpNorm_ne_top,
      ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
    congr 1
    rw [eLpNorm_primalPower hj (Lp.memLp G), ← Lp.norm_def, hG_mem.2,
      eLpNorm_dualConjugate hj hf]
  have hF_maj : IsFourierMajorant f (primalPower j (G : AddCircle T → ℂ)) := by
    rw [isFourierMajorant_iff]
    refine ⟨hf.integrable (one_le_specialExponent hj),
      (memLp_primalPower hj (Lp.memLp G)).integrable (one_le_specialExponent hj), fun n ↦ ?_⟩
    obtain ⟨him, _, hle⟩ := over_majorize_maximizer hj hf hG_mem hG_max n
    exact ⟨him, hle⟩
  refine ⟨G, ⟨hG_mem, hG_max, hF_norm, hF_maj⟩, fun H ⟨hH_mem, hH_max, _, _⟩ ↦ ?_⟩
  exact hG_uniq H ⟨hH_mem, hH_max⟩

end DualMaximizerProof

end Papers.arxiv_2105_11642
