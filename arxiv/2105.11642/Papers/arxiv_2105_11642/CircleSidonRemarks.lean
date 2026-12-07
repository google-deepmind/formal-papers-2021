/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

public import Papers.arxiv_2105_11642.CircleRemarks

import Papers.arxiv_2105_11642.CircleMaximizer
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Full Bidirectional Remarks 2.3 and 2.4 on Minimal Majorants and Sidon $B_j$ Sets

This module completes Remarks 2.3 and 2.4 of John J. F. Fournier,
*Fourier majorants that match norms* (`arXiv:2105.11642`, `main.tex:521-570`):

1. **Remark 2.3 (`main.tex:521-552`)**:
   - `existsUnique_minimalMajorant`: every $f \in L^{2j/(2j-1)}(\mathbb{T}_T)$ ($j \ge 1$) has a
     unique majorant $F' \in L^{2j/(2j-1)}(\mathbb{T}_T)$ of minimal $L^{2j/(2j-1)}$ norm.
   - `minimalMajorant_eq_theorem_maximizer_iff_and_norm_iff`: full bidirectional equivalence
     stating that $F' = F$ a.e. (where $F = (G\overline{G})^{j-1}G$ is the majorant from
     Theorem 2.1) iff $\|F'\|_p = \|f\|_p$, iff the $L^2$ exact majorant $G_0$ of
     $g = |f|^{1/(2j-1)}\mathrm{sgn}(f)$ lies in $L^{2j}$ with $\|G_0\|_{2j} = \|g\|_{2j}$,
     iff $G = G_0$ a.e.
2. **Remark 2.4 (`main.tex:554-570`)**:
   - `eLpNorm_exactMajorantL2_eq_of_isSidonBjSet_lp`: for every $j \ge 1$ and every
     $g \in L^{2j}(\mathbb{T}_T)$ (not restricted to finite trigonometric polynomials) whose
     Fourier support $\{n \in \mathbb{Z} \mid \widehat{g}(n) \ne 0\}$ is a Sidon $B_j$ set,
     $G_0 = \mathrm{exactMajorantL2}(g)$ lies in $L^{2j}(\mathbb{T}_T)$ with
     $\|G_0\|_{2j} = \|g\|_{2j}$.
   - `theorem_maximizer_fourierCoeff_of_isSidonBjSet`: consequently, for every
     $f \in L^{2j/(2j-1)}(\mathbb{T}_T)$ whose dual conjugate $g$ has Sidon-$B_j$ Fourier
     support, the unique dual maximizer $G$ of Theorem 2.1 satisfies
     $\widehat{G}(n) = |\widehat{g}(n)|$ for all $n \in \mathbb{Z}$ and $G = G_0$ a.e.

## Source correspondence

* `main.tex:521-552` (Remark 2.3).
* `main.tex:554-570` (Remark 2.4).
-/

public section

noncomputable section

open AddCircle Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Finset NNReal

namespace Papers.arxiv_2105_11642

section SidonRemarks

variable {T : ℝ} [Fact (0 < T)]

private lemma one_lt_specialExponent' {j : ℕ} (hj : 1 ≤ j) :
    (1 : ℝ≥0∞) < specialExponent j := by
  rw [← ENNReal.ofReal_toReal (specialExponent_ne_top hj), ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr ?_
  rw [specialExponent_toReal hj]
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  rw [one_lt_div (by linarith : (0 : ℝ) < 2 * (j : ℝ) - 1)]
  linarith

private lemma specialExponent_conj' {j : ℕ} (hj : 1 ≤ j) :
    (specialExponent j).conjExponent = dualEvenExponent j :=
  conjExponent_specialExponent hj

private lemma isFourierMajorant_congr_right {f g₁ g₂ : AddCircle T → ℂ}
    (h : IsFourierMajorant f g₁) (hg₂ : Integrable g₂ haarAddCircle)
    (hae : g₁ =ᵐ[haarAddCircle] g₂) : IsFourierMajorant f g₂ := by
  rw [isFourierMajorant_iff]
  refine ⟨h.integrable_left, hg₂, fun n ↦ ?_⟩
  rw [← fourierCoeff_congr_ae hae]
  exact h.2.2 n

private lemma isFourierMajorant_midpoint {f J₁ J₂ : AddCircle T → ℂ}
    (h1 : IsFourierMajorant f J₁) (h2 : IsFourierMajorant f J₂) :
    IsFourierMajorant f (fun x ↦ ((2⁻¹ : ℝ) : ℂ) * (J₁ x + J₂ x)) := by
  have hJ₁ := h1.integrable_right
  have hJ₂ := h2.integrable_right
  rw [isFourierMajorant_iff]
  refine ⟨h1.integrable_left, (hJ₁.add hJ₂).const_mul _, fun n ↦ ?_⟩
  have hfc_add : fourierCoeff (fun x ↦ ((2⁻¹ : ℝ) : ℂ) * (J₁ x + J₂ x)) n =
      ((2⁻¹ : ℝ) : ℂ) * (fourierCoeff J₁ n + fourierCoeff J₂ n) := by
    rw [fourierCoeff.const_mul]
    congr 1
    change ∫ x : AddCircle T, fourier (-n) x • (J₁ x + J₂ x) ∂haarAddCircle = _
    simp_rw [smul_add]
    have hi₁ : Integrable (fun x : AddCircle T ↦ fourier (-n) x • J₁ x) haarAddCircle := by
      simpa only [smul_eq_mul, mul_comm] using
        hJ₁.bdd_mul (fourier (-n)).continuous.aestronglyMeasurable
          (ae_of_all _ fun _ ↦ by rw [fourier_apply, Circle.norm_coe])
    have hi₂ : Integrable (fun x : AddCircle T ↦ fourier (-n) x • J₂ x) haarAddCircle := by
      simpa only [smul_eq_mul, mul_comm] using
        hJ₂.bdd_mul (fourier (-n)).continuous.aestronglyMeasurable
          (ae_of_all _ fun _ ↦ by rw [fourier_apply, Circle.norm_coe])
    exact integral_add hi₁ hi₂
  rw [hfc_add]
  have him₁ := h1.im_fourierCoeff_eq_zero n
  have him₂ := h2.im_fourierCoeff_eq_zero n
  have hle₁ := h1.norm_fourierCoeff_le_re n
  have hle₂ := h2.norm_fourierCoeff_le_re n
  refine ⟨?_, ?_⟩
  · simp [Complex.mul_im, him₁, him₂]
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, zero_mul, sub_zero]
    linarith

/-- **Minimal majorant existence and uniqueness (Remark 2.3, `[Ba]`)**: for every $j \ge 1$ and
$f \in L^{2j/(2j-1)}(\mathbb{T}_T)$, there exists a unique $F' \in L^{2j/(2j-1)}(\mathbb{T}_T)$
that majorizes $f$ and has minimal $L^{2j/(2j-1)}$ norm among all majorants of $f$. -/
theorem existsUnique_minimalMajorant {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle) :
    ∃! F' : Lp ℂ (specialExponent j) (haarAddCircle (T := T)),
      IsFourierMajorant f (F' : AddCircle T → ℂ) ∧
      ∀ J : AddCircle T → ℂ, MemLp J (specialExponent j) haarAddCircle →
        IsFourierMajorant f J → ‖F'‖ ≤ (eLpNorm J (specialExponent j) haarAddCircle).toReal := by
  have : Fact (1 ≤ specialExponent j) := ⟨one_le_specialExponent hj⟩
  have hp_gt1 : 1 < specialExponent j := one_lt_specialExponent' hj
  have hp_top : specialExponent j ≠ ∞ := specialExponent_ne_top hj
  have hex : ∃ F' : Lp ℂ (specialExponent j) (haarAddCircle (T := T)),
      IsFourierMajorant f (F' : AddCircle T → ℂ) ∧
      ∀ J : AddCircle T → ℂ, MemLp J (specialExponent j) haarAddCircle →
        IsFourierMajorant f J → ‖F'‖ ≤ (eLpNorm J (specialExponent j) haarAddCircle).toReal := by
    by_cases hf0 : eLpNorm f (specialExponent j) haarAddCircle = 0
    · have hf_ae : f =ᵐ[haarAddCircle] 0 :=
        (eLpNorm_eq_zero_iff (specialExponent_ne_zero hj)).mp hf0
      refine ⟨0, ?_, fun _ _ _ ↦ by rw [norm_zero]; exact ENNReal.toReal_nonneg⟩
      rw [isFourierMajorant_iff]
      refine ⟨hf.integrable (one_le_specialExponent hj),
        (Lp.memLp (0 : Lp ℂ (specialExponent j) haarAddCircle)).integrable
          (one_le_specialExponent hj), fun n ↦ ?_⟩
      have hfn : fourierCoeff f n = 0 := by
        rw [fourierCoeff_congr_ae hf_ae]
        change ∫ x : AddCircle T, fourier (-n) x • (0 : ℂ) ∂haarAddCircle = 0
        simp
      have h0n : fourierCoeff ((0 : Lp ℂ (specialExponent j) haarAddCircle) :
          AddCircle T → ℂ) n = 0 := by
        rw [fourierCoeff_congr_ae (Lp.coeFn_zero _ _ _)]
        change ∫ x : AddCircle T, fourier (-n) x • (0 : ℂ) ∂haarAddCircle = 0
        simp
      rw [hfn, h0n]
      simp
    · obtain ⟨G, hG, hmax⟩ := (existsUnique_dualMaximizer (T := T) hj hf).exists
      have hM_pos : 0 < phiFunctional (j := j) f G := by
        obtain ⟨_, H, hH, hH_pos⟩ :=
          dualConstraintSet_nonempty_of_eLpNorm_ne_zero (T := T) hj hf hf0
        exact hH_pos.trans_le (hmax H hH)
      have hchar := minimalMajorant_characterization hj hf hG hmax hM_pos
      set r : ℝ := ‖G‖ ^ (2 * j) / phiFunctional (j := j) f G
      set F'fn : AddCircle T → ℂ :=
        fun x ↦ ((r⁻¹ : ℝ) : ℂ) * primalPower j (G : AddCircle T → ℂ) x
      have hF'mem : MemLp F'fn (specialExponent j) haarAddCircle :=
        (memLp_primalPower hj (Lp.memLp G)).const_smul ((r⁻¹ : ℝ) : ℂ)
      refine ⟨hF'mem.toLp F'fn, ?_, fun J hJ hJ_maj ↦ ?_⟩
      · exact isFourierMajorant_congr_right hchar.1
          ((Lp.memLp _).integrable (one_le_specialExponent hj)) hF'mem.coeFn_toLp.symm
      · rw [Lp.norm_toLp F'fn hF'mem, hchar.2.1]
        exact hchar.2.2 J hJ hJ_maj
  obtain ⟨F₀, hF₀_maj, hF₀_min⟩ := hex
  refine ⟨F₀, ⟨hF₀_maj, hF₀_min⟩, fun F₁ ⟨hF₁_maj, hF₁_min⟩ ↦ ?_⟩
  have hnorm_eq : ‖F₁‖ = ‖F₀‖ := by
    refine le_antisymm ?_ ?_
    · rw [Lp.norm_def]
      exact hF₁_min (F₀ : AddCircle T → ℂ) (Lp.memLp F₀) hF₀_maj
    · rw [Lp.norm_def]
      exact hF₀_min (F₁ : AddCircle T → ℂ) (Lp.memLp F₁) hF₁_maj
  by_cases h0 : ‖F₀‖ = 0
  · rw [norm_eq_zero.mp (hnorm_eq.trans h0), norm_eq_zero.mp h0]
  have hmid_maj : IsFourierMajorant f
      ((((2⁻¹ : ℝ) : ℂ) • (F₁ + F₀) : Lp ℂ (specialExponent j) haarAddCircle) :
        AddCircle T → ℂ) := by
    have hae : (fun x ↦ ((2⁻¹ : ℝ) : ℂ) * ((F₁ : AddCircle T → ℂ) x + (F₀ : AddCircle T → ℂ) x))
        =ᵐ[haarAddCircle]
        ((((2⁻¹ : ℝ) : ℂ) • (F₁ + F₀) : Lp ℂ (specialExponent j) haarAddCircle) :
          AddCircle T → ℂ) := by
      filter_upwards [Lp.coeFn_smul ((2⁻¹ : ℝ) : ℂ) (F₁ + F₀),
        Lp.coeFn_add F₁ F₀] with x h1 h2
      rw [h1, Pi.smul_apply, h2, Pi.add_apply, smul_eq_mul]
    exact isFourierMajorant_congr_right (isFourierMajorant_midpoint hF₁_maj hF₀_maj)
      ((Lp.memLp _).integrable (one_le_specialExponent hj)) hae
  have hmid_ge : ‖F₀‖ ≤ ‖((2⁻¹ : ℝ) : ℂ) • (F₁ + F₀)‖ := by
    have h := hF₀_min _ (Lp.memLp _) hmid_maj
    rwa [← Lp.norm_def] at h
  have hsmul_norm : ‖((2⁻¹ : ℝ) : ℂ) • (F₁ + F₀)‖ = (2⁻¹ : ℝ) * ‖F₁ + F₀‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hsmul_norm] at hmid_ge
  have hadd_eq : ‖F₁ + F₀‖ = 2 * ‖F₀‖ :=
    le_antisymm ((norm_add_le F₁ F₀).trans (by linarith)) (by linarith)
  set p : ℝ := (specialExponent j).toReal
  have hp_pos : 0 < p := ENNReal.toReal_pos (specialExponent_ne_zero hj) hp_top
  have hsub_zero : ∀ η : ℝ, 0 < η → ‖F₁ - F₀‖ ^ p ≤ 2 * η * ‖F₀‖ ^ p := by
    intro η hη
    obtain ⟨δ, hδ_pos, huc⟩ :=
      MeasureTheory.Lp.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le
        (E := ℂ) (μ := haarAddCircle (T := T)) hp_gt1 hp_top hη
    have huc' := huc F₁ F₀
    have h2p : (2 * ‖F₀‖) ^ p = 2 ^ (p - 1) * (2 * ‖F₀‖ ^ p) := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg F₀)]
      have h2eq : (2 : ℝ) ^ p = 2 ^ (p - 1) * 2 := by
        rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
        ring_nf
      rw [h2eq]
      ring
    rw [hadd_eq, hnorm_eq, h2p] at huc'
    have hle' : δ * ‖F₁ - F₀‖ ^ p ≤ δ * (2 * η * ‖F₀‖ ^ p) := by linarith
    exact le_of_mul_le_mul_left hle' hδ_pos
  have hsub_nonneg : 0 ≤ ‖F₁ - F₀‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have hsub_pow0 : ‖F₁ - F₀‖ ^ p = 0 := by
    refine le_antisymm ?_ hsub_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hF0_pos : 0 < ‖F₀‖ ^ p :=
      Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) _
    have h1 := hsub_zero (ε / (2 * ‖F₀‖ ^ p)) (by positivity)
    have h2 : 2 * (ε / (2 * ‖F₀‖ ^ p)) * ‖F₀‖ ^ p = ε := by field_simp
    linarith
  have hsub0 : ‖F₁ - F₀‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖F₁ - F₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos p).ne' hsub_pow0
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub0)

private lemma real_young_equality_of_two_mul {j : ℕ} (hj : 1 ≤ j) {u b : ℝ}
    (hu : 0 ≤ u) (hb : 0 ≤ b)
    (heq : (2 * (j : ℝ) - 1) * u ^ (2 * j) + b ^ (2 * j) =
      2 * (j : ℝ) * (b * u ^ (2 * j - 1))) : u = b := by
  set m : ℕ := 2 * j
  have hm2 : 2 ≤ m := by omega
  have hgeom : ∀ k : ℕ, 1 ≤ k →
      b ^ k - u ^ k = (b - u) * ∑ l ∈ Finset.range k, b ^ l * u ^ (k - 1 - l) := by
    intro k _
    exact ((Commute.all b u).mul_geom_sum₂ k).symm
  have hsum_id :
      (b - u) * (∑ k ∈ Finset.range m, b ^ k * u ^ (m - 1 - k) - (m : ℝ) * u ^ (m - 1)) =
        b ^ m + ((m : ℝ) - 1) * u ^ m - (m : ℝ) * (b * u ^ (m - 1)) := by
    rw [mul_sub, (Commute.all b u).mul_geom_sum₂ m]
    have hm1 : 1 ≤ m := by omega
    have hpow : u * u ^ (m - 1) = u ^ m := by
      nth_rw 1 [← pow_one u, ← pow_add]
      congr 1; omega
    calc b ^ m - u ^ m - (b - u) * ((m : ℝ) * u ^ (m - 1))
        = b ^ m - u ^ m - (m : ℝ) * (b * u ^ (m - 1)) + (m : ℝ) * (u * u ^ (m - 1)) := by ring
      _ = b ^ m - u ^ m - (m : ℝ) * (b * u ^ (m - 1)) + (m : ℝ) * u ^ m := by rw [hpow]
      _ = b ^ m + ((m : ℝ) - 1) * u ^ m - (m : ℝ) * (b * u ^ (m - 1)) := by ring
  have hsum_diff :
      ∑ k ∈ Finset.range m, b ^ k * u ^ (m - 1 - k) - (m : ℝ) * u ^ (m - 1) =
        ∑ k ∈ Finset.range m, u ^ (m - 1 - k) * (b ^ k - u ^ k) := by
    have hm_card : (m : ℝ) * u ^ (m - 1) = ∑ _k ∈ Finset.range m, u ^ (m - 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hm_card, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hpow : u ^ (m - 1 - k) * u ^ k = u ^ (m - 1) := by
      rw [← pow_add]
      congr 1; omega
    rw [mul_sub, hpow, mul_comm (b ^ k) (u ^ (m - 1 - k))]
  let Q : ℝ := ∑ k ∈ Finset.range m,
    u ^ (m - 1 - k) * ∑ l ∈ Finset.range k, b ^ l * u ^ (k - 1 - l)
  have hQ_eq : (b - u) ^ 2 * Q =
      b ^ m + ((m : ℝ) - 1) * u ^ m - (m : ℝ) * (b * u ^ (m - 1)) := by
    rw [← hsum_id, hsum_diff, sq, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk0 : k = 0
    · simp [hk0]
    · rw [mul_left_comm, ← hgeom k (Nat.pos_of_ne_zero hk0)]
  have hQ_zero : (b - u) ^ 2 * Q = 0 := by
    rw [hQ_eq]
    have hm_cast : (m : ℝ) = 2 * (j : ℝ) := by dsimp [m]; push_cast; ring
    rw [hm_cast]
    linarith
  have hterm_nn : ∀ k ∈ Finset.range m,
      0 ≤ u ^ (m - 1 - k) * ∑ l ∈ Finset.range k, b ^ l * u ^ (k - 1 - l) :=
    fun k _ ↦ mul_nonneg (pow_nonneg hu _) (Finset.sum_nonneg fun l _ ↦
      mul_nonneg (pow_nonneg hb _) (pow_nonneg hu _))
  by_contra hne
  have hsq_pos : 0 < (b - u) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
  have hQ0 : Q = 0 := (mul_eq_zero.mp hQ_zero).resolve_left hsq_pos.ne'
  have hterm_top : u ^ (m - 1 - (m - 1)) *
      ∑ l ∈ Finset.range (m - 1), b ^ l * u ^ (m - 1 - 1 - l) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hQ0 (m - 1)
      (Finset.mem_range.mpr (by omega))
  simp only [Nat.sub_self, pow_zero, one_mul] at hterm_top
  have hinner_nn : ∀ l ∈ Finset.range (m - 1), 0 ≤ b ^ l * u ^ (m - 1 - 1 - l) :=
    fun l _ ↦ mul_nonneg (pow_nonneg hb _) (pow_nonneg hu _)
  have hl0 := (Finset.sum_eq_zero_iff_of_nonneg hinner_nn).mp hterm_top 0
    (Finset.mem_range.mpr (by omega))
  have hltop := (Finset.sum_eq_zero_iff_of_nonneg hinner_nn).mp hterm_top (m - 2)
    (Finset.mem_range.mpr (by omega))
  simp only [pow_zero, one_mul, Nat.sub_zero] at hl0
  have hsub2 : m - 1 - 1 - (m - 2) = 0 := by omega
  rw [hsub2, pow_zero, mul_one] at hltop
  rcases eq_or_lt_of_le hm2 with hm_eq2 | hm_gt2
  · rw [← hm_eq2] at hl0
    norm_num at hl0
  · have hm2_pos : 0 < m - 2 := by omega
    have hu0 : u = 0 :=
      (pow_eq_zero_iff hm2_pos.ne').mp (by rwa [show m - 1 - 1 = m - 2 by omega] at hl0)
    have hb0 : b = 0 := (pow_eq_zero_iff hm2_pos.ne').mp hltop
    exact hne (hu0.trans hb0.symm)

private noncomputable def phaseNormalize' (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / ((‖z‖ : ℝ) : ℂ)

private lemma norm_phaseNormalize' (z : ℂ) : ‖phaseNormalize' z‖ = 1 := by
  unfold phaseNormalize'
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]

private lemma mul_conj_phaseNormalize' (z : ℂ) :
    z * starRingEnd ℂ (phaseNormalize' z) = ((‖z‖ : ℝ) : ℂ) := by
  unfold phaseNormalize'
  split_ifs with hz
  · simp [hz]
  · rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

/-- Square-integrability of the dual conjugate function `dualConjugate j f` for `j ≥ 1`. -/
lemma memLp_dualConjugate_two {j : ℕ} (hj : 1 ≤ j) {f : AddCircle T → ℂ}
    (hf : MemLp f (specialExponent j) haarAddCircle) :
    MemLp (dualConjugate j f) 2 haarAddCircle :=
  (memLp_dualConjugate hj hf).mono_exponent (by
    rw [dualEvenExponent_def]
    exact_mod_cast (show 2 ≤ 2 * j by omega))

private lemma phiFunctional_exactMajorantL2_eq {j : ℕ} (hj : 1 ≤ j)
    {f : AddCircle T → ℂ} (hf : MemLp f (specialExponent j) haarAddCircle)
    (hg2 : MemLp (dualConjugate j f) 2 haarAddCircle)
    (hg_maj_mem : MemLp (exactMajorantL2 (dualConjugate j f) hg2)
      (dualEvenExponent j) haarAddCircle)
    (hg_norm_eq : eLpNorm (exactMajorantL2 (dualConjugate j f) hg2)
        (dualEvenExponent j) haarAddCircle =
      eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle) :
    phiFunctional (j := j) f (hg_maj_mem.toLp (exactMajorantL2 (dualConjugate j f) hg2)) =
      (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal ^ (2 * j) := by
  have : Fact (1 ≤ dualEvenExponent j) :=
    ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
  set G₀ : Lp ℂ (dualEvenExponent j) haarAddCircle :=
    hg_maj_mem.toLp (exactMajorantL2 (dualConjugate j f) hg2)
  have hg_mem : MemLp (dualConjugate j f) (specialExponent j).conjExponent haarAddCircle :=
    (specialExponent_conj' hj).symm ▸ memLp_dualConjugate hj hf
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
      (one_lt_specialExponent' hj) (specialExponent_ne_top hj) hf hg_mem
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
          rwa [specialExponent_toReal hj] at h1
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
  exact le_antisymm hphi_le hphi_ge

private lemma dualMaximizer_ae_eq_exactMajorantL2_of_phi_eq {j : ℕ} (hj : 1 ≤ j)
    {f : AddCircle T → ℂ} (hf : MemLp f (specialExponent j) haarAddCircle)
    {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))}
    (hG : G ∈ dualConstraintSet j f)
    (hphi : phiFunctional (j := j) f G =
      (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖G‖)
    (hg2 : MemLp (dualConjugate j f) 2 haarAddCircle) :
    (G : AddCircle T → ℂ) =ᵐ[haarAddCircle] exactMajorantL2 (dualConjugate j f) hg2 := by
  have : Fact (1 ≤ dualEvenExponent j) :=
    ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
  have : Fact (1 ≤ specialExponent j) := ⟨one_le_specialExponent hj⟩
  by_cases hG0 : ‖G‖ = 0
  · have hG_zero : G = 0 := norm_eq_zero.mp hG0
    have hg_zero : (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal = 0 :=
      hG.2.symm.trans hG0
    have hgn : eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle = 0 := by
      have hg_ne_top : eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle ≠ ∞ :=
        (memLp_dualConjugate hj hf).eLpNorm_ne_top
      rw [← ENNReal.ofReal_toReal hg_ne_top, hg_zero, ENNReal.ofReal_zero]
    have hg_ae0 : dualConjugate j f =ᵐ[haarAddCircle] 0 :=
      (eLpNorm_eq_zero_iff (dualEvenExponent_ne_zero hj)).mp hgn
    have hex_ae0 : exactMajorantL2 (dualConjugate j f) hg2 =ᵐ[haarAddCircle] 0 := by
      have hu0 :
          (memLp_exactMajorantL2 _ hg2).toLp (exactMajorantL2 (dualConjugate j f) hg2) = 0 := by
        apply (fourierBasis (T := T)).repr.injective
        ext n
        rw [fourierBasis_repr, fourierCoeff_congr_ae (memLp_exactMajorantL2 _ hg2).coeFn_toLp,
          fourierCoeff_exactMajorantL2 _ hg2 n, fourierCoeff_congr_ae hg_ae0]
        simp [fourierCoeff]
      filter_upwards [(memLp_exactMajorantL2 _ hg2).coeFn_toLp, Lp.coeFn_zero ℂ 2 haarAddCircle,
        Lp.ext_iff.mp hu0] with x hx1 hx2 hx3
      rw [← hx1, hx3, hx2]
    filter_upwards [hG_zero ▸ Lp.coeFn_zero ℂ (dualEvenExponent j) haarAddCircle,
      hex_ae0] with x hx1 hx2
    rw [hx1, hx2]
  have hG_pos : 0 < ‖G‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hG0)
  have hG2_mem : MemLp (G : AddCircle T → ℂ) 2 haarAddCircle :=
    (Lp.memLp G).mono_exponent
      (by rw [dualEvenExponent_def]; exact_mod_cast (show 2 ≤ 2 * j by omega))
  let hseq : ℤ → ℂ :=
    fun n ↦ phaseNormalize' (fourierCoeff f n) * fourierCoeff (G : AddCircle T → ℂ) n
  have hG_l2 : Memℓp (fourierCoeff (G : AddCircle T → ℂ)) 2 := by
    have h1 := lp.memℓp ((fourierBasis (T := T)).repr (hG2_mem.toLp (G : AddCircle T → ℂ)))
    refine (memℓp_gen_iff (by norm_num)).mpr ?_
    have h1' := (memℓp_gen_iff (by norm_num)).mp h1
    have heq : (fun n : ℤ ↦ ‖fourierCoeff (G : AddCircle T → ℂ) n‖ ^ (2 : ℝ≥0∞).toReal) =
        fun n : ℤ ↦
          ‖((fourierBasis (T := T)).repr (hG2_mem.toLp (G : AddCircle T → ℂ))) n‖ ^
            (2 : ℝ≥0∞).toReal := by
      ext n
      rw [fourierBasis_repr, fourierCoeff_congr_ae hG2_mem.coeFn_toLp]
    rw [heq]
    exact h1'
  have hh_l2 : Memℓp hseq 2 := by
    refine (memℓp_gen_iff (by norm_num)).mpr ?_
    have h1 := (memℓp_gen_iff (by norm_num)).mp hG_l2
    have heq : (fun n : ℤ ↦ ‖hseq n‖ ^ (2 : ℝ≥0∞).toReal) =
        fun n : ℤ ↦ ‖fourierCoeff (G : AddCircle T → ℂ) n‖ ^ (2 : ℝ≥0∞).toReal := by
      ext n
      dsimp [hseq]
      rw [norm_mul, norm_phaseNormalize', one_mul]
    rw [heq]
    exact h1
  let H₂ : Lp ℂ 2 (haarAddCircle (T := T)) := (fourierBasis (T := T)).repr.symm ⟨hseq, hh_l2⟩
  have hfc_H₂ : ∀ n : ℤ, fourierCoeff (H₂ : AddCircle T → ℂ) n = hseq n := by
    intro n
    have hcoe := congrFun (congrArg (fun v : lp (fun _ : ℤ ↦ ℂ) 2 ↦ (v : ℤ → ℂ))
      ((fourierBasis (T := T)).repr.apply_symm_apply ⟨hseq, hh_l2⟩)) n
    change ((fourierBasis (T := T)).repr H₂) n = hseq n at hcoe
    rwa [fourierBasis_repr] at hcoe
  have hpart_mem : ∀ N : ℕ, MemLp (circlePartialSum N (H₂ : AddCircle T → ℂ))
      (dualEvenExponent j) haarAddCircle := fun N ↦
    (continuous_circlePartialSum N _).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hpart_maj : ∀ N : ℕ, IsFourierMajorant
      (circlePartialSum N (H₂ : AddCircle T → ℂ)) (G : AddCircle T → ℂ) := by
    intro N
    rw [isFourierMajorant_iff]
    refine ⟨(hpart_mem N).integrable
        (by rw [dualEvenExponent_def]; exact_mod_cast (by omega : 1 ≤ 2 * j)),
      (Lp.memLp G).integrable
        (by rw [dualEvenExponent_def]; exact_mod_cast (by omega : 1 ≤ 2 * j)),
      fun n ↦ ?_⟩
    refine ⟨(hG.1.1 n).1, ?_⟩
    have hfc_s : fourierCoeff (circlePartialSum N (H₂ : AddCircle T → ℂ)) n =
        if n ∈ Finset.Icc (-(N : ℤ)) N then fourierCoeff (H₂ : AddCircle T → ℂ) n else 0 := by
      have htrig : circlePartialSum N (H₂ : AddCircle T → ℂ) =
          trigExpSum (Finset.Icc (-(N : ℤ)) N) (fourierCoeff (H₂ : AddCircle T → ℂ)) := by
        ext x
        rw [circlePartialSum_def, trigExpSum_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm]
      rw [htrig, fourierCoeff_trigExpSum]
    rw [hfc_s]
    split_ifs with hn
    · rw [hfc_H₂ n]
      dsimp [hseq]
      rw [norm_mul, norm_phaseNormalize', one_mul]
      have hre := (hG.1.1 n).2
      have him := (hG.1.1 n).1
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
        Real.sqrt_sq hre]
    · rw [norm_zero]
      exact (hG.1.1 n).2
  have hpart_norm : ∀ N : ℕ,
      eLpNorm (circlePartialSum N (H₂ : AddCircle T → ℂ)) (dualEvenExponent j) haarAddCircle ≤
        eLpNorm (G : AddCircle T → ℂ) (dualEvenExponent j) haarAddCircle := by
    intro N
    have hpm : MemLp (circlePartialSum N (H₂ : AddCircle T → ℂ)) ((2 * j : ℕ) : ℝ≥0∞)
        haarAddCircle := by
      rw [← dualEvenExponent_def]
      exact hpart_mem N
    have hGm : MemLp (G : AddCircle T → ℂ) ((2 * j : ℕ) : ℝ≥0∞) haarAddCircle := by
      rw [← dualEvenExponent_def]
      exact Lp.memLp G
    have hle := (hpart_maj N).eLpNorm_pow_two_mul_le hj hpm hGm
    rwa [← dualEvenExponent_def] at hle
  have htend_l2 : Tendsto
      (fun N : ℕ ↦ eLpNorm (circlePartialSum N (H₂ : AddCircle T → ℂ) - (H₂ : AddCircle T → ℂ))
        2 haarAddCircle) atTop (𝓝 0) :=
    tendsto_eLpNorm_circlePartialSum_sub (by norm_num) (by norm_num) (Lp.memLp H₂)
  have htend_meas : TendstoInMeasure haarAddCircle
      (fun N : ℕ ↦ circlePartialSum N (H₂ : AddCircle T → ℂ)) atTop (H₂ : AddCircle T → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) htend_l2
  obtain ⟨φ, _hφ_mono, hφ_ae⟩ := htend_meas.exists_seq_tendsto_ae
  have hH₂_mem : MemLp (H₂ : AddCircle T → ℂ) (dualEvenExponent j) haarAddCircle ∧
      eLpNorm (H₂ : AddCircle T → ℂ) (dualEvenExponent j) haarAddCircle ≤
        eLpNorm (G : AddCircle T → ℂ) (dualEvenExponent j) haarAddCircle := by
    have h2j_ne : (2 * (j : ℝ)) ≠ 0 := by positivity
    have hl_le : ∀ N : ℕ,
        (∫⁻ x : AddCircle T, ‖circlePartialSum N (H₂ : AddCircle T → ℂ) x‖ₑ ^ (2 * j : ℝ)
          ∂haarAddCircle) ≤
          (eLpNorm (G : AddCircle T → ℂ) (dualEvenExponent j) haarAddCircle) ^ (2 * j : ℝ) := by
      intro N
      have hdef : eLpNorm (circlePartialSum N (H₂ : AddCircle T → ℂ))
          (dualEvenExponent j) haarAddCircle =
          (∫⁻ x : AddCircle T, ‖circlePartialSum N (H₂ : AddCircle T → ℂ) x‖ₑ ^ (2 * j : ℝ)
            ∂haarAddCircle) ^ (1 / (2 * j : ℝ)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (dualEvenExponent_ne_zero hj)
          (dualEvenExponent_ne_top j) (hpart_mem N).aestronglyMeasurable]
        simp [dualEvenExponent_def]
      have h2 : (eLpNorm (circlePartialSum N (H₂ : AddCircle T → ℂ))
          (dualEvenExponent j) haarAddCircle) ^ (2 * j : ℝ) =
          ∫⁻ x : AddCircle T, ‖circlePartialSum N (H₂ : AddCircle T → ℂ) x‖ₑ ^ (2 * j : ℝ)
            ∂haarAddCircle := by
        rw [hdef, ← ENNReal.rpow_mul, one_div_mul_cancel h2j_ne, ENNReal.rpow_one]
      rw [← h2]
      exact ENNReal.rpow_le_rpow (hpart_norm N) (by positivity)
    have hliminf : (∫⁻ x : AddCircle T, ‖(H₂ : AddCircle T → ℂ) x‖ₑ ^ (2 * j : ℝ)
        ∂haarAddCircle) ≤
        liminf (fun k ↦ ∫⁻ x : AddCircle T,
          ‖circlePartialSum (φ k) (H₂ : AddCircle T → ℂ) x‖ₑ ^ (2 * j : ℝ) ∂haarAddCircle)
          atTop := by
      have hpt : ∀ᵐ x : AddCircle T ∂haarAddCircle,
          ‖(H₂ : AddCircle T → ℂ) x‖ₑ ^ (2 * j : ℝ) ≤
            liminf (fun k ↦ ‖circlePartialSum (φ k) (H₂ : AddCircle T → ℂ) x‖ₑ ^ (2 * j : ℝ))
              atTop := by
        filter_upwards [hφ_ae] with x hx
        have hlim : Tendsto
            (fun k ↦ ‖circlePartialSum (φ k) (H₂ : AddCircle T → ℂ) x‖ₑ ^ (2 * j : ℝ))
            atTop (𝓝 (‖(H₂ : AddCircle T → ℂ) x‖ₑ ^ (2 * j : ℝ))) :=
          (ENNReal.continuous_rpow_const.comp continuous_eNorm).continuousAt.tendsto.comp hx
        exact hlim.liminf_eq.symm.le
      exact (lintegral_mono_ae hpt).trans (MeasureTheory.lintegral_liminf_le'
        fun k ↦ (((hpart_mem (φ k)).aestronglyMeasurable.eNorm).pow_const _))
    have hbound : (∫⁻ x : AddCircle T, ‖(H₂ : AddCircle T → ℂ) x‖ₑ ^ (2 * j : ℝ) ∂haarAddCircle) ≤
        (eLpNorm (G : AddCircle T → ℂ) (dualEvenExponent j) haarAddCircle) ^ (2 * j : ℝ) := by
      have hlim := liminf_le_liminf (f := atTop) (Eventually.of_forall fun k ↦ hl_le (φ k))
      rw [liminf_const] at hlim
      exact hliminf.trans hlim
    have heLp : eLpNorm (H₂ : AddCircle T → ℂ) (dualEvenExponent j) haarAddCircle ≤
        eLpNorm (G : AddCircle T → ℂ) (dualEvenExponent j) haarAddCircle := by
      have hdef : eLpNorm (H₂ : AddCircle T → ℂ) (dualEvenExponent j) haarAddCircle =
          (∫⁻ x : AddCircle T, ‖(H₂ : AddCircle T → ℂ) x‖ₑ ^ (2 * j : ℝ)
            ∂haarAddCircle) ^ (1 / (2 * j : ℝ)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (dualEvenExponent_ne_zero hj)
          (dualEvenExponent_ne_top j) (Lp.memLp H₂).aestronglyMeasurable]
        simp [dualEvenExponent_def]
      rw [hdef]
      calc (∫⁻ x : AddCircle T, ‖(H₂ : AddCircle T → ℂ) x‖ₑ ^ (2 * j : ℝ)
            ∂haarAddCircle) ^ (1 / (2 * j : ℝ))
          ≤ ((eLpNorm (G : AddCircle T → ℂ) (dualEvenExponent j) haarAddCircle) ^
              (2 * j : ℝ)) ^ (1 / (2 * j : ℝ)) :=
            ENNReal.rpow_le_rpow hbound (by positivity)
        _ = eLpNorm (G : AddCircle T → ℂ) (dualEvenExponent j) haarAddCircle := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel h2j_ne, ENNReal.rpow_one]
    exact ⟨heLp.trans_lt (Lp.memLp G).eLpNorm_lt_top, heLp⟩
  let H : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T)) :=
    hH₂_mem.1.toLp (H₂ : AddCircle T → ℂ)
  have hH_ae : (H : AddCircle T → ℂ) =ᵐ[haarAddCircle] (H₂ : AddCircle T → ℂ) :=
    hH₂_mem.1.coeFn_toLp
  have hH_norm_le : ‖H‖ ≤ ‖G‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hH_ae]
    exact ENNReal.toReal_mono (Lp.memLp G).eLpNorm_ne_top hH₂_mem.2
  have hparseval : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      fourierCoeff f n * starRingEnd ℂ (fourierCoeff (H₂ : AddCircle T → ℂ) n)) atTop
      (𝓝 (∫ x : AddCircle T, f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x) ∂haarAddCircle)) :=
    tendsto_sum_fourierCoeff_mul_conj (one_lt_specialExponent' hj)
      (specialExponent_ne_top hj) hf ((specialExponent_conj' hj).symm ▸ hH₂_mem.1)
  have hparseval_re := Complex.continuous_re.continuousAt.tendsto.comp hparseval
  have hsum_eq_phi :
      (∫ x : AddCircle T, f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x) ∂haarAddCircle).re =
        phiFunctional (j := j) f G := by
    have hterm : ∀ n : ℤ,
        (fourierCoeff f n * starRingEnd ℂ (fourierCoeff (H₂ : AddCircle T → ℂ) n)).re =
          ‖fourierCoeff f n‖ * (fourierCoeff (G : AddCircle T → ℂ) n).re := by
      intro n
      rw [hfc_H₂ n]
      dsimp [hseq]
      rw [map_mul, ← mul_assoc, mul_conj_phaseNormalize']
      have hG_re_eq : fourierCoeff (G : AddCircle T → ℂ) n =
          (((fourierCoeff (G : AddCircle T → ℂ) n).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [(hG.1.1 n).1]
      nth_rw 1 [hG_re_eq]
      rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsumm := summable_norm_fourierCoeff_mul_re hj hf (Lp.memLp G)
      ((isPosDefLp_iff_isFourierMajorant hj G).mp hG.1.1)
    have htend_sym : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        ‖fourierCoeff f n‖ * (fourierCoeff (G : AddCircle T → ℂ) n).re) atTop
        (𝓝 (phiFunctional (j := j) f G)) := by
      have hbox : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro S
        refine ⟨S.sup Int.natAbs, fun N hN x hx ↦ ?_⟩
        rw [Finset.mem_Icc]
        have hle := Finset.le_sup (f := Int.natAbs) hx
        omega
      rw [phiFunctional_apply]
      exact hsumm.hasSum.comp hbox
    have hfn_eq : (fun N : ℕ ↦ (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        fourierCoeff f n * starRingEnd ℂ (fourierCoeff (H₂ : AddCircle T → ℂ) n)).re) =
        fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          ‖fourierCoeff f n‖ * (fourierCoeff (G : AddCircle T → ℂ) n).re := by
      ext N; rw [Complex.re_sum]; exact Finset.sum_congr rfl fun n _ ↦ hterm n
    change Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      fourierCoeff f n * starRingEnd ℂ (fourierCoeff (H₂ : AddCircle T → ℂ) n)).re) atTop
      (𝓝 (∫ x : AddCircle T,
        f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x) ∂haarAddCircle).re) at hparseval_re
    rw [hfn_eq] at hparseval_re
    exact tendsto_nhds_unique hparseval_re htend_sym
  have hconj_mem : MemLp (fun x ↦ starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x))
      (dualEvenExponent j) haarAddCircle := by
    have hm : AEStronglyMeasurable (fun x ↦ starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x))
        haarAddCircle :=
      Complex.conjCLE.continuous.comp_aestronglyMeasurable hH₂_mem.1.aestronglyMeasurable
    rw [MemLp, eLpNorm_congr_norm_ae hm hH₂_mem.1.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ RCLike.norm_conj _)]
    exact hH₂_mem.1.eLpNorm_lt_top
  have hprod_mem : MemLp (fun x ↦ f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)) 1
      haarAddCircle := by
    have : ENNReal.HolderConjugate (specialExponent j) (dualEvenExponent j) :=
      holderConjugate_specialExponent hj
    exact hf.mul hconj_mem
  have hholder_int : (∫ x : AddCircle T, ‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖ ∂haarAddCircle) ≤
      (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖H‖ := by
    have : ENNReal.HolderConjugate (specialExponent j) (dualEvenExponent j) :=
      holderConjugate_specialExponent hj
    have henorm :=
      eLpNorm_smul_le_mul_eLpNorm (p := specialExponent j) (q := dualEvenExponent j) (r := 1)
        hf.aestronglyMeasurable hconj_mem.aestronglyMeasurable
    change eLpNorm (fun x ↦ f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)) 1 haarAddCircle ≤ _
      at henorm
    rw [eLpNorm_one_eq_lintegral_eNorm hprod_mem.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (memLp_one_iff_integrable.mp hprod_mem)] at henorm
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hconj_mem.eLpNorm_lt_top.ne) henorm
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul,
      eLpNorm_congr_norm_ae hconj_mem.aestronglyMeasurable hH₂_mem.1.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ RCLike.norm_conj _),
      ← eLpNorm_congr_ae hH_ae, ← Lp.norm_def] at htoReal
    simpa [norm_mul, RCLike.norm_conj] using htoReal
  have hchain : (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖G‖ ≤
      (∫ x : AddCircle T, ‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖ ∂haarAddCircle) := by
    rw [← hphi, ← hsum_eq_phi]
    calc (∫ x : AddCircle T, f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x) ∂haarAddCircle).re
        ≤ ‖∫ x : AddCircle T, f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x) ∂haarAddCircle‖ :=
          Complex.re_le_norm _
      _ ≤ ∫ x : AddCircle T, ‖f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)‖ ∂haarAddCircle :=
          norm_integral_le_integral_norm _
      _ = ∫ x : AddCircle T, ‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖ ∂haarAddCircle := by
          simp_rw [norm_mul, RCLike.norm_conj]
  have hf_norm_pos : 0 < (eLpNorm f (specialExponent j) haarAddCircle).toReal := by
    have hf_eq : (eLpNorm f (specialExponent j) haarAddCircle).toReal = ‖G‖ ^ (2 * j - 1) := by
      rw [← eLpNorm_dualConjugate hj hf, hG.2]
    rw [hf_eq]
    exact pow_pos hG_pos _
  have hH_norm_eq : ‖H‖ = ‖G‖ := by
    have hle1 : (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖G‖ ≤
        (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖H‖ :=
      hchain.trans hholder_int
    exact le_antisymm hH_norm_le (le_of_mul_le_mul_left hle1 hf_norm_pos)
  have hre_eq_norm :
      (∫ x : AddCircle T, f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x) ∂haarAddCircle).re =
        ∫ x : AddCircle T, ‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖ ∂haarAddCircle := by
    have h2 : ∫ x : AddCircle T, ‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖ ∂haarAddCircle ≤
        (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖G‖ := by
      rw [← hH_norm_eq]; exact hholder_int
    linarith [hsum_eq_phi, hphi]
  have hae_re : ∀ᵐ x : AddCircle T ∂haarAddCircle,
      (f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)).re =
        ‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖ := by
    have hint1 : Integrable (fun x : AddCircle T ↦
        (f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)).re) haarAddCircle :=
      Complex.reCLM.integrable_comp (memLp_one_iff_integrable.mp hprod_mem)
    have hint2 : Integrable (fun x : AddCircle T ↦ ‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖)
        haarAddCircle := by
      simpa [norm_mul, RCLike.norm_conj] using (memLp_one_iff_integrable.mp hprod_mem).norm
    have hsub_int : ∫ x : AddCircle T, (‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖ -
        (f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)).re) ∂haarAddCircle = 0 := by
      rw [integral_sub hint2 hint1]
      have hre_c : ∫ x : AddCircle T, (f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)).re
          ∂haarAddCircle =
          (∫ x : AddCircle T, f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)
            ∂haarAddCircle).re :=
        Complex.reCLM.integral_comp_comm (memLp_one_iff_integrable.mp hprod_mem)
      rw [hre_c, hre_eq_norm, sub_self]
    have hnn : 0 ≤ᵐ[haarAddCircle] fun x : AddCircle T ↦ ‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖ -
        (f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)).re :=
      ae_of_all _ fun x ↦ by
        dsimp
        have h := Complex.re_le_norm (f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x))
        rw [norm_mul, RCLike.norm_conj] at h
        linarith
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (hint2.sub hint1)).mp hsub_int
    filter_upwards [hz] with x hx
    exact (sub_eq_zero.mp hx).symm
  have hint_young :
      ∫ x : AddCircle T, ‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖ ∂haarAddCircle =
        (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖G‖ := by
    have h2 : ∫ x : AddCircle T, ‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖ ∂haarAddCircle ≤
        (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖G‖ := by
      rw [← hH_norm_eq]; exact hholder_int
    exact le_antisymm h2 hchain
  set A : ℝ := (eLpNorm f (specialExponent j) haarAddCircle).toReal
  set B : ℝ := ‖G‖
  have hAB : A = B ^ (2 * j - 1) := by
    dsimp [A, B]; rw [← eLpNorm_dualConjugate hj hf, hG.2]
  have hf_int_p : ∫ x : AddCircle T, ‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) ∂haarAddCircle =
      A ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) := by
    have h1 := hf.eLpNorm_eq_integral_rpow_norm (specialExponent_ne_zero hj)
      (specialExponent_ne_top hj)
    rw [specialExponent_toReal hj] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)] at h2
    have h3 : A ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) =
        (∫ x : AddCircle T, ‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) ∂haarAddCircle) := by
      dsimp [A]
      rw [h2, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
      have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
      have hden_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
      have hne : (2 * (j : ℝ) / (2 * (j : ℝ) - 1)) ≠ 0 :=
        div_ne_zero (by positivity) hden_pos.ne'
      rw [inv_mul_cancel₀ hne, Real.rpow_one]
    exact h3.symm
  have hH_int_q : ∫ x : AddCircle T, ‖(H₂ : AddCircle T → ℂ) x‖ ^ (2 * j) ∂haarAddCircle =
      B ^ (2 * j) := by
    have h1 := hH₂_mem.1.eLpNorm_eq_integral_rpow_norm (dualEvenExponent_ne_zero hj)
      (dualEvenExponent_ne_top j)
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
      dualEvenExponent_def] at h2
    simp only [ENNReal.toReal_natCast] at h2
    have h3 : ‖H‖ ^ (2 * j) =
        ∫ x : AddCircle T, ‖(H₂ : AddCircle T → ℂ) x‖ ^ (2 * j) ∂haarAddCircle := by
      rw [Lp.norm_def, eLpNorm_congr_ae hH_ae, dualEvenExponent_def, h2, ← Real.rpow_natCast,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
      have hne : ((2 * j : ℕ) : ℝ) ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hne, Real.rpow_one]
      simp_rw [Real.rpow_natCast]
    rw [hH_norm_eq] at h3
    exact h3.symm
  have hae_norm_eq : ∀ᵐ x : AddCircle T ∂haarAddCircle,
      ‖(H₂ : AddCircle T → ℂ) x‖ = ‖dualConjugate j f x‖ := by
    let g_y : AddCircle T → ℝ := fun x ↦
      (2 * (j : ℝ) - 1) * (‖f x‖ ^ ((1 : ℝ) / (2 * (j : ℝ) - 1))) ^ (2 * j) +
        ‖(H₂ : AddCircle T → ℂ) x‖ ^ (2 * j) -
      2 * (j : ℝ) *
        (‖(H₂ : AddCircle T → ℂ) x‖ * (‖f x‖ ^ ((1 : ℝ) / (2 * (j : ℝ) - 1))) ^ (2 * j - 1))
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    have hden_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
    have hg_y_eq : ∀ x : AddCircle T,
        g_y x = (2 * (j : ℝ) - 1) * ‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) +
          ‖(H₂ : AddCircle T → ℂ) x‖ ^ (2 * j) -
          2 * (j : ℝ) * (‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖) := by
      intro x
      dsimp [g_y]
      have h1 : (‖f x‖ ^ ((1 : ℝ) / (2 * (j : ℝ) - 1))) ^ (2 * j) =
          ‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      have h2 : (‖f x‖ ^ ((1 : ℝ) / (2 * (j : ℝ) - 1))) ^ (2 * j - 1) = ‖f x‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        have hexp : ((1 : ℝ) / (2 * (j : ℝ) - 1)) * ((2 * j - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          field_simp [hden_pos.ne']
        rw [hexp, Real.rpow_one]
      rw [h1, h2, mul_comm ‖(H₂ : AddCircle T → ℂ) x‖ ‖f x‖]
    have hg_y_nn : ∀ x : AddCircle T, 0 ≤ g_y x := by
      intro x
      dsimp [g_y]
      set u := ‖f x‖ ^ ((1 : ℝ) / (2 * (j : ℝ) - 1))
      set b := ‖(H₂ : AddCircle T → ℂ) x‖
      have hu : 0 ≤ u := Real.rpow_nonneg (norm_nonneg _) _
      have hb : 0 ≤ b := norm_nonneg _
      have hconj_real : (2 * (j : ℝ)).HolderConjugate (2 * (j : ℝ) / (2 * (j : ℝ) - 1)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨by linarith, ?_⟩
        field_simp [hden_pos.ne']; ring
      have hy := Real.young_inequality_of_nonneg hb (pow_nonneg hu (2 * j - 1)) hconj_real
      have hp1 : (u ^ (2 * j - 1)) ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) = u ^ (2 * j) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu,
          Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        congr 1; field_simp [hden_pos.ne']
      have hy2 : b * u ^ (2 * j - 1) ≤
          b ^ (2 * j) / (2 * (j : ℝ)) +
            u ^ (2 * j) / ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) := by
        calc b * u ^ (2 * j - 1)
            ≤ b ^ (2 * (j : ℝ)) / (2 * (j : ℝ)) +
                (u ^ (2 * j - 1)) ^ (2 * (j : ℝ) / (2 * (j : ℝ) - 1)) /
                  (2 * (j : ℝ) / (2 * (j : ℝ) - 1)) := hy
          _ = b ^ (2 * j) / (2 * (j : ℝ)) +
                u ^ (2 * j) / (2 * (j : ℝ) / (2 * (j : ℝ) - 1)) := by
              rw [← Real.rpow_natCast b (2 * j), hp1]; push_cast; rfl
      have hmul := mul_le_mul_of_nonneg_left hy2 (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ))
      have hdiv1 : 2 * (j : ℝ) * (b ^ (2 * j) / (2 * (j : ℝ))) = b ^ (2 * j) := by field_simp
      have hdiv2 : 2 * (j : ℝ) * (u ^ (2 * j) / (2 * (j : ℝ) / (2 * (j : ℝ) - 1))) =
          (2 * (j : ℝ) - 1) * u ^ (2 * j) := by field_simp
      rw [mul_add, hdiv1, hdiv2] at hmul
      linarith
    have hint_fp : Integrable (fun x : AddCircle T ↦
        ‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1))) haarAddCircle := by
      have h1 := hf.integrable_norm_rpow (specialExponent_ne_zero hj) (specialExponent_ne_top hj)
      rwa [specialExponent_toReal hj] at h1
    have hint_Hq : Integrable (fun x : AddCircle T ↦ ‖(H₂ : AddCircle T → ℂ) x‖ ^ (2 * j))
        haarAddCircle := by
      have h1 := hH₂_mem.1.integrable_norm_rpow (dualEvenExponent_ne_zero hj)
        (dualEvenExponent_ne_top j)
      rw [dualEvenExponent_def] at h1
      simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using h1
    have hint_prod : Integrable (fun x : AddCircle T ↦ ‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖)
        haarAddCircle := by
      simpa [norm_mul, RCLike.norm_conj] using (memLp_one_iff_integrable.mp hprod_mem).norm
    have hint_gy : Integrable g_y haarAddCircle := by
      have hfun : g_y = fun x ↦
          (2 * (j : ℝ) - 1) * ‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) +
            ‖(H₂ : AddCircle T → ℂ) x‖ ^ (2 * j) -
            2 * (j : ℝ) * (‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖) := funext hg_y_eq
      rw [hfun]
      exact ((hint_fp.const_mul _).add hint_Hq).sub (hint_prod.const_mul _)
    have hint_gy0 : ∫ x : AddCircle T, g_y x ∂haarAddCircle = 0 := by
      have hfun : g_y = fun x ↦
          ((2 * (j : ℝ) - 1) * ‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) +
            ‖(H₂ : AddCircle T → ℂ) x‖ ^ (2 * j)) -
            2 * (j : ℝ) * (‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖) := funext hg_y_eq
      have hadd : Integrable (fun x : AddCircle T ↦
          (2 * (j : ℝ) - 1) * ‖f x‖ ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) +
            ‖(H₂ : AddCircle T → ℂ) x‖ ^ (2 * j)) haarAddCircle :=
        (hint_fp.const_mul _).add hint_Hq
      rw [hfun, integral_sub hadd (hint_prod.const_mul _),
        integral_add (hint_fp.const_mul _) hint_Hq, integral_const_mul, integral_const_mul,
        hf_int_p, hH_int_q, hint_young, hAB]
      have hA_p : (B ^ (2 * j - 1)) ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) = B ^ (2 * j) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hG_pos.le,
          Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        congr 1; field_simp [hden_pos.ne']
      have hAB_mul : B ^ (2 * j - 1) * B = B ^ (2 * j) := by
        rw [← pow_succ]; congr 1; omega
      rw [hA_p, hAB_mul]
      ring
    have hz_ae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_y_nn) hint_gy).mp hint_gy0
    filter_upwards [hz_ae] with x hx
    have heq_y : (2 * (j : ℝ) - 1) * (‖f x‖ ^ ((1 : ℝ) / (2 * (j : ℝ) - 1))) ^ (2 * j) +
        ‖(H₂ : AddCircle T → ℂ) x‖ ^ (2 * j) =
        2 * (j : ℝ) * (‖(H₂ : AddCircle T → ℂ) x‖ *
          (‖f x‖ ^ ((1 : ℝ) / (2 * (j : ℝ) - 1))) ^ (2 * j - 1)) :=
      sub_eq_zero.mp hx
    have hy_eq := real_young_equality_of_two_mul hj
      (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _) heq_y
    rw [dualConjugate_apply, norm_dualOfPrimalPointwise hj]
    exact hy_eq.symm
  have hH₂_ae_dual : (H₂ : AddCircle T → ℂ) =ᵐ[haarAddCircle] dualConjugate j f := by
    filter_upwards [hae_re, hae_norm_eq] with x hre hnorm
    rw [dualConjugate_apply, dualOfPrimalPointwise_def, complexSign_def]
    split_ifs with hfx
    · have h0 : ‖(H₂ : AddCircle T → ℂ) x‖ = 0 := by
        have hpos : (2 * (j : ℝ) - 1)⁻¹ ≠ 0 := by
          have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
          exact inv_ne_zero (by linarith)
        simpa [hfx, dualConjugate_apply, norm_dualOfPrimalPointwise hj,
          Real.zero_rpow hpos] using hnorm
      simp [norm_eq_zero.mp h0]
    · have hfn_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
      have hH_val : (H₂ : AddCircle T → ℂ) x =
          ((‖(H₂ : AddCircle T → ℂ) x‖ : ℝ) : ℂ) * (f x / ((‖f x‖ : ℝ) : ℂ)) := by
        have him : (f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)).im = 0 := by
          have hsq : ‖f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)‖ ^ 2 =
              (f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)).re ^ 2 +
                (f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)).im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [hre, norm_mul, RCLike.norm_conj] at hsq
          have him2 : (f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x)).im ^ 2 = 0 := by linarith
          exact sq_eq_zero_iff.mp him2
        have hfc : f x * starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x) =
            ((‖f x‖ * ‖(H₂ : AddCircle T → ℂ) x‖ : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hre, him]
        have hconj_H : starRingEnd ℂ ((H₂ : AddCircle T → ℂ) x) =
            ((‖(H₂ : AddCircle T → ℂ) x‖ : ℝ) : ℂ) *
              (starRingEnd ℂ (f x) / ((‖f x‖ : ℝ) : ℂ)) := by
          have h1 := congrArg (fun z : ℂ ↦ z / f x) hfc
          simp only [mul_div_cancel_left₀ _ hfx] at h1
          rw [h1, Complex.ofReal_mul]
          have hfx_conj : starRingEnd ℂ (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          field_simp [hfx, hfn_pos.ne']
          calc ((‖f x‖ : ℝ) : ℂ) ^ 2 * ((‖(H₂ : AddCircle T → ℂ) x‖ : ℝ) : ℂ) =
                ((‖(H₂ : AddCircle T → ℂ) x‖ : ℝ) : ℂ) * ((‖f x‖ : ℝ) : ℂ) ^ 2 := by ring
            _ = ((‖(H₂ : AddCircle T → ℂ) x‖ : ℝ) : ℂ) * (starRingEnd ℂ (f x) * f x) := by
                rw [← Complex.ofReal_pow, ← hfx_conj]
            _ = ((‖(H₂ : AddCircle T → ℂ) x‖ : ℝ) : ℂ) * f x * starRingEnd ℂ (f x) := by ring
        have h3 := congrArg (starRingEnd ℂ) hconj_H
        simpa [map_mul, map_div₀, Complex.conj_ofReal] using h3
      rw [hH_val, hnorm, dualConjugate_apply, norm_dualOfPrimalPointwise hj]
  have hG_coeff_eq : ∀ n : ℤ, fourierCoeff (G : AddCircle T → ℂ) n =
      ((‖fourierCoeff (dualConjugate j f) n‖ : ℝ) : ℂ) := by
    intro n
    have hG_re_eq : fourierCoeff (G : AddCircle T → ℂ) n =
        ((fourierCoeff (G : AddCircle T → ℂ) n).re : ℂ) := by
      apply Complex.ext <;> simp [(hG.1.1 n).1]
    have hnorm_fc : ‖fourierCoeff (H₂ : AddCircle T → ℂ) n‖ =
        (fourierCoeff (G : AddCircle T → ℂ) n).re := by
      rw [hfc_H₂ n]
      dsimp [hseq]
      rw [norm_mul, norm_phaseNormalize', one_mul, hG_re_eq, Complex.norm_real,
        Real.norm_of_nonneg (hG.1.1 n).2, Complex.ofReal_re]
    have hfc_eq : fourierCoeff (H₂ : AddCircle T → ℂ) n = fourierCoeff (dualConjugate j f) n :=
      congrFun (fourierCoeff_congr_ae hH₂_ae_dual) n
    rw [← hfc_eq, hnorm_fc]
    exact hG_re_eq
  have hG_l2_eq : hG2_mem.toLp (G : AddCircle T → ℂ) =
      (memLp_exactMajorantL2 (dualConjugate j f) hg2).toLp
        (exactMajorantL2 (dualConjugate j f) hg2) := by
    apply (fourierBasis (T := T)).repr.injective
    ext n
    rw [fourierBasis_repr, fourierBasis_repr,
      fourierCoeff_congr_ae hG2_mem.coeFn_toLp,
      fourierCoeff_congr_ae (memLp_exactMajorantL2 _ hg2).coeFn_toLp,
      fourierCoeff_exactMajorantL2 _ hg2 n, hG_coeff_eq n]
  filter_upwards [hG2_mem.coeFn_toLp, (memLp_exactMajorantL2 _ hg2).coeFn_toLp,
    Lp.ext_iff.mp hG_l2_eq] with x hx1 hx2 hx3
  rw [← hx1, hx3, hx2]

/-- **Remark 2.3 (`main.tex:521-552`)**: full bidirectional characterization.
Let $j \ge 1$, $f \in L^{2j/(2j-1)}(\mathbb{T}_T)$, $g = |f|^{1/(2j-1)}\mathrm{sgn}(f)$, let $G$
be the unique dual maximizer of Theorem 2.1, $F = (G\overline{G})^{j-1}G$, $F'$ be the unique
minimal-norm majorant of $f$, and $G_0$ be the $L^2$ exact majorant of $g$. Then:
1. $F' = F$ almost everywhere if and only if $\|F'\|_p = \|f\|_p$;
2. $\|F'\|_p = \|f\|_p$ if and only if $G_0 \in L^{2j}(\mathbb{T}_T)$ and
   $\|G_0\|_{2j} = \|g\|_{2j}$;
3. these hold if and only if $G = G_0$ almost everywhere. -/
theorem minimalMajorant_eq_theorem_maximizer_iff_and_norm_iff {j : ℕ} (hj : 1 ≤ j)
    {f : AddCircle T → ℂ} (hf : MemLp f (specialExponent j) haarAddCircle)
    {G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T))}
    (hG : G ∈ dualConstraintSet j f)
    (hmax : ∀ H ∈ dualConstraintSet j f, phiFunctional (j := j) f H ≤ phiFunctional (j := j) f G)
    {F' : Lp ℂ (specialExponent j) (haarAddCircle (T := T))}
    (hF'_maj : IsFourierMajorant f (F' : AddCircle T → ℂ))
    (hF'_min : ∀ J : AddCircle T → ℂ, MemLp J (specialExponent j) haarAddCircle →
      IsFourierMajorant f J → ‖F'‖ ≤ (eLpNorm J (specialExponent j) haarAddCircle).toReal)
    (hg2 : MemLp (dualConjugate j f) 2 haarAddCircle := memLp_dualConjugate_two hj hf) :
    ((F' : AddCircle T → ℂ) =ᵐ[haarAddCircle] primalPower j (G : AddCircle T → ℂ) ↔
      eLpNorm (F' : AddCircle T → ℂ) (specialExponent j) haarAddCircle =
        eLpNorm f (specialExponent j) haarAddCircle) ∧
    (eLpNorm (F' : AddCircle T → ℂ) (specialExponent j) haarAddCircle =
        eLpNorm f (specialExponent j) haarAddCircle ↔
      MemLp (exactMajorantL2 (dualConjugate j f) hg2) (dualEvenExponent j) haarAddCircle ∧
      eLpNorm (exactMajorantL2 (dualConjugate j f) hg2) (dualEvenExponent j) haarAddCircle =
        eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle) ∧
    (eLpNorm (F' : AddCircle T → ℂ) (specialExponent j) haarAddCircle =
        eLpNorm f (specialExponent j) haarAddCircle ↔
      (G : AddCircle T → ℂ) =ᵐ[haarAddCircle] exactMajorantL2 (dualConjugate j f) hg2) := by
  have : Fact (1 ≤ specialExponent j) := ⟨one_le_specialExponent hj⟩
  obtain ⟨G₁, ⟨hG₁, hmax₁⟩, huniq₁⟩ := existsUnique_dualMaximizer (T := T) hj hf
  have hGG₁ : G = G₁ := huniq₁ G ⟨hG, hmax⟩
  subst hGG₁
  obtain ⟨G₂, ⟨hG₂, hmax₂, hnorm₂, hmaj₂⟩, _⟩ := theorem_maximizer (T := T) hj hf
  have hGG₂ : G = G₂ := (huniq₁ G₂ ⟨hG₂, hmax₂⟩).symm
  have hnorm₁ : eLpNorm (primalPower j (G : AddCircle T → ℂ)) (specialExponent j) haarAddCircle =
      eLpNorm f (specialExponent j) haarAddCircle := by
    rw [hGG₂]; exact hnorm₂
  have hmaj₁ : IsFourierMajorant f (primalPower j (G : AddCircle T → ℂ)) := by
    rw [hGG₂]; exact hmaj₂
  have h1 : (F' : AddCircle T → ℂ) =ᵐ[haarAddCircle] primalPower j (G : AddCircle T → ℂ) ↔
      eLpNorm (F' : AddCircle T → ℂ) (specialExponent j) haarAddCircle =
        eLpNorm f (specialExponent j) haarAddCircle := by
    constructor
    · intro hae
      rw [eLpNorm_congr_ae hae, hnorm₁]
    · intro hnorm_eq
      have hFmem : MemLp (primalPower j (G : AddCircle T → ℂ)) (specialExponent j) haarAddCircle :=
        memLp_primalPower hj (Lp.memLp G)
      set Flp : Lp ℂ (specialExponent j) (haarAddCircle (T := T)) :=
        hFmem.toLp (primalPower j (G : AddCircle T → ℂ))
      have hFlp_maj : IsFourierMajorant f (Flp : AddCircle T → ℂ) :=
        isFourierMajorant_congr_right hmaj₁
          ((Lp.memLp Flp).integrable (one_le_specialExponent hj)) hFmem.coeFn_toLp.symm
      have hFlp_min : ∀ J : AddCircle T → ℂ, MemLp J (specialExponent j) haarAddCircle →
          IsFourierMajorant f J → ‖Flp‖ ≤ (eLpNorm J (specialExponent j) haarAddCircle).toReal := by
        intro J hJ hJ_maj
        rw [Lp.norm_toLp _ hFmem, hnorm₁, ← hnorm_eq, ← Lp.norm_def]
        exact hF'_min J hJ hJ_maj
      obtain ⟨_, _, huniq_F'⟩ := existsUnique_minimalMajorant (T := T) hj hf
      have hEq : F' = Flp := (huniq_F' F' ⟨hF'_maj, hF'_min⟩).trans
        (huniq_F' Flp ⟨hFlp_maj, hFlp_min⟩).symm
      filter_upwards [Lp.ext_iff.mp hEq, hFmem.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
  have h3 : eLpNorm (F' : AddCircle T → ℂ) (specialExponent j) haarAddCircle =
      eLpNorm f (specialExponent j) haarAddCircle ↔
      (G : AddCircle T → ℂ) =ᵐ[haarAddCircle] exactMajorantL2 (dualConjugate j f) hg2 := by
    constructor
    · intro hnorm_eq
      by_cases hf0 : eLpNorm f (specialExponent j) haarAddCircle = 0
      · have hfr : (eLpNorm f (specialExponent j) haarAddCircle).toReal = 0 := by simp [hf0]
        have hpow0 : (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal ^
            (2 * j - 1) = 0 := by
          rw [eLpNorm_dualConjugate hj hf, hfr]
        have hg0 : (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal = 0 :=
          (pow_eq_zero_iff (by omega : 2 * j - 1 ≠ 0)).mp hpow0
        have hG0 : ‖G‖ = 0 := hG.2.trans hg0
        have : Fact (1 ≤ dualEvenExponent j) :=
          ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
        have hG_zero : G = 0 := (norm_eq_zero (a := G)).mp hG0
        have hphi0 : phiFunctional (j := j) f G =
            (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖G‖ := by
          simp [hG_zero]
        exact dualMaximizer_ae_eq_exactMajorantL2_of_phi_eq hj hf hG hphi0 hg2
      · have hM_pos : 0 < phiFunctional (j := j) f G := by
          obtain ⟨_, H, hH, hH_pos⟩ :=
            dualConstraintSet_nonempty_of_eLpNorm_ne_zero (T := T) hj hf hf0
          exact hH_pos.trans_le (hmax H hH)
        have hchar := minimalMajorant_characterization hj hf hG hmax hM_pos
        set r : ℝ := ‖G‖ ^ (2 * j) / phiFunctional (j := j) f G
        set F'' : AddCircle T → ℂ :=
          fun x ↦ ((r⁻¹ : ℝ) : ℂ) * primalPower j (G : AddCircle T → ℂ) x
        have hF''_mem : MemLp F'' (specialExponent j) haarAddCircle :=
          (memLp_primalPower hj (Lp.memLp G)).const_smul ((r⁻¹ : ℝ) : ℂ)
        have hF'_le : ‖F'‖ ≤ phiFunctional (j := j) f G / ‖G‖ := by
          rw [← hchar.2.1]
          exact hF'_min F'' hF''_mem hchar.1
        have hF''_le : phiFunctional (j := j) f G / ‖G‖ ≤ ‖F'‖ := by
          rw [Lp.norm_def]
          exact hchar.2.2 (F' : AddCircle T → ℂ) (Lp.memLp F') hF'_maj
        have hF'_eq : ‖F'‖ = phiFunctional (j := j) f G / ‖G‖ := le_antisymm hF'_le hF''_le
        have hG_ne : ‖G‖ ≠ 0 := by
          intro h0
          rw [hG.2] at h0
          have he := eLpNorm_dualConjugate hj hf
          rw [h0] at he
          have : (2 * j - 1) ≠ 0 := by omega
          rw [zero_pow this] at he
          have htop : eLpNorm f (specialExponent j) haarAddCircle ≠ ∞ := hf.eLpNorm_ne_top
          exact hf0 (by rw [← ENNReal.ofReal_toReal htop, ← he, ENNReal.ofReal_zero])
        have hphi : phiFunctional (j := j) f G =
            (eLpNorm f (specialExponent j) haarAddCircle).toReal * ‖G‖ := by
          have h1 : ‖F'‖ = (eLpNorm f (specialExponent j) haarAddCircle).toReal := by
            rw [Lp.norm_def, hnorm_eq]
          rw [h1] at hF'_eq
          exact ((eq_div_iff hG_ne).mp hF'_eq).symm
        exact dualMaximizer_ae_eq_exactMajorantL2_of_phi_eq hj hf hG hphi hg2
    · intro hae
      have hG0_mem : MemLp (exactMajorantL2 (dualConjugate j f) hg2)
          (dualEvenExponent j) haarAddCircle :=
        (Lp.memLp G).ae_eq hae
      have hG0_norm : eLpNorm (exactMajorantL2 (dualConjugate j f) hg2)
          (dualEvenExponent j) haarAddCircle =
          eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle := by
        rw [← eLpNorm_congr_ae hae,
          ← ENNReal.ofReal_toReal (Lp.memLp G).eLpNorm_ne_top, ← Lp.norm_def, hG.2,
          ENNReal.ofReal_toReal (memLp_dualConjugate hj hf).eLpNorm_ne_top]
      obtain ⟨hmem_c, hmax_c⟩ :=
        dualMaximizer_eq_exactMajorantL2_of_eLpNorm_eq hj hf hg2 hG0_mem hG0_norm
      set G₀ := hG0_mem.toLp (exactMajorantL2 (dualConjugate j f) hg2)
      have hGG₀ : G = G₀ := (huniq₁ G₀ ⟨hmem_c, hmax_c⟩).symm
      have hF_maj : IsFourierMajorant f (primalPower j (G : AddCircle T → ℂ)) := hmaj₁
      by_cases hf0 : eLpNorm f (specialExponent j) haarAddCircle = 0
      · have he_le : ‖F'‖ ≤ 0 := by
          have := hF'_min (primalPower j (G : AddCircle T → ℂ))
            (memLp_primalPower hj (Lp.memLp G)) hF_maj
          simpa [hnorm₁, hf0] using this
        have hF'0 : ‖F'‖ = 0 := le_antisymm he_le (norm_nonneg _)
        rw [← ENNReal.ofReal_toReal (Lp.memLp F').eLpNorm_ne_top, ← Lp.norm_def, hF'0,
          ENNReal.ofReal_zero, hf0]
      · have hM_pos : 0 < phiFunctional (j := j) f G := by
          obtain ⟨_, H, hH, hH_pos⟩ :=
            dualConstraintSet_nonempty_of_eLpNorm_ne_zero (T := T) hj hf hf0
          exact hH_pos.trans_le (hmax H hH)
        have hchar := minimalMajorant_characterization hj hf hG hmax hM_pos
        have hG₀_phi := phiFunctional_exactMajorantL2_eq hj hf hg2 hG0_mem hG0_norm
        change phiFunctional (j := j) f G₀ = _ at hG₀_phi
        rw [← hGG₀] at hG₀_phi
        have hF'_norm : ‖F'‖ = (eLpNorm f (specialExponent j) haarAddCircle).toReal := by
          have h1 : ‖F'‖ = phiFunctional (j := j) f G / ‖G‖ := by
            set r : ℝ := ‖G‖ ^ (2 * j) / phiFunctional (j := j) f G
            set F'' : AddCircle T → ℂ := fun x ↦
              ((r⁻¹ : ℝ) : ℂ) * primalPower j (G : AddCircle T → ℂ) x
            have hF''_mem : MemLp F'' (specialExponent j) haarAddCircle :=
              (memLp_primalPower hj (Lp.memLp G)).const_smul ((r⁻¹ : ℝ) : ℂ)
            exact le_antisymm (hchar.2.1 ▸ hF'_min F'' hF''_mem hchar.1)
              (Lp.norm_def (f := F') ▸ hchar.2.2 _ (Lp.memLp F') hF'_maj)
          rw [h1, hG₀_phi, hG.2, ← eLpNorm_dualConjugate hj hf]
          have hr₀_pos : 0 <
              (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal := by
            by_contra hle
            have h0 :
                (eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle).toReal = 0 :=
              le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
            rw [h0, zero_pow (by omega : 2 * j ≠ 0)] at hG₀_phi
            linarith
          rw [show (2 * j : ℕ) = (2 * j - 1) + 1 by omega, pow_succ]
          exact mul_div_cancel_right₀ _ hr₀_pos.ne'
        rw [← ENNReal.ofReal_toReal (Lp.memLp F').eLpNorm_ne_top, ← Lp.norm_def, hF'_norm,
          ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  have h2 : eLpNorm (F' : AddCircle T → ℂ) (specialExponent j) haarAddCircle =
      eLpNorm f (specialExponent j) haarAddCircle ↔
      MemLp (exactMajorantL2 (dualConjugate j f) hg2) (dualEvenExponent j) haarAddCircle ∧
      eLpNorm (exactMajorantL2 (dualConjugate j f) hg2) (dualEvenExponent j) haarAddCircle =
        eLpNorm (dualConjugate j f) (dualEvenExponent j) haarAddCircle := by
    constructor
    · intro hnorm_eq
      have hae := h3.mp hnorm_eq
      refine ⟨(Lp.memLp G).ae_eq hae, ?_⟩
      rw [← eLpNorm_congr_ae hae,
        ← ENNReal.ofReal_toReal (Lp.memLp G).eLpNorm_ne_top, ← Lp.norm_def, hG.2,
        ENNReal.ofReal_toReal (memLp_dualConjugate hj hf).eLpNorm_ne_top]
    · rintro ⟨hG0_mem, hG0_norm⟩
      obtain ⟨hmem_c, hmax_c⟩ :=
        dualMaximizer_eq_exactMajorantL2_of_eLpNorm_eq hj hf hg2 hG0_mem hG0_norm
      have hGG₀ : G = hG0_mem.toLp (exactMajorantL2 (dualConjugate j f) hg2) :=
        (huniq₁ _ ⟨hmem_c, hmax_c⟩).symm
      refine h3.mpr ?_
      rw [hGG₀]
      exact hG0_mem.coeFn_toLp
  exact ⟨h1, h2, h3⟩

private lemma tendsto_eLpNorm_of_tendsto_eLpNorm_sub {q : ℝ≥0∞} [Fact (1 ≤ q)] (_hq_top : q ≠ ∞)
    {u_seq : ℕ → AddCircle T → ℂ} {u : AddCircle T → ℂ}
    (hseq : ∀ N : ℕ, MemLp (u_seq N) q haarAddCircle) (hu : MemLp u q haarAddCircle)
    (htend : Tendsto (fun N : ℕ ↦ eLpNorm (u_seq N - u) q haarAddCircle) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (u_seq N) q haarAddCircle) atTop
      (𝓝 (eLpNorm u q haarAddCircle)) := by
  have hsub_toReal : Tendsto
      (fun N : ℕ ↦ ‖(hseq N).toLp (u_seq N) - hu.toLp u‖) atTop (𝓝 0) := by
    have hconv : (fun N : ℕ ↦ ‖(hseq N).toLp (u_seq N) - hu.toLp u‖) =
        fun N : ℕ ↦ (eLpNorm (u_seq N - u) q haarAddCircle).toReal := by
      ext N
      have hae : (((hseq N).toLp (u_seq N) - hu.toLp u :
          Lp ℂ q haarAddCircle) : AddCircle T → ℂ) =ᵐ[haarAddCircle] u_seq N - u := by
        filter_upwards [Lp.coeFn_sub ((hseq N).toLp (u_seq N)) (hu.toLp u),
          (hseq N).coeFn_toLp, hu.coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
      rw [Lp.norm_def, eLpNorm_congr_ae hae]
    rw [hconv]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  have hlim_lp : Tendsto (fun N : ℕ ↦ (hseq N).toLp (u_seq N)) atTop (𝓝 (hu.toLp u)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hsub_toReal
  have hlim_norm : Tendsto (fun N : ℕ ↦ (eLpNorm (u_seq N) q haarAddCircle).toReal) atTop
      (𝓝 (eLpNorm u q haarAddCircle).toReal) := by
    simpa only [Lp.norm_toLp] using hlim_lp.norm
  have hlim_enn := (ENNReal.continuous_ofReal.tendsto _).comp hlim_norm
  have heq1 : (fun N : ℕ ↦ ENNReal.ofReal (eLpNorm (u_seq N) q haarAddCircle).toReal) =
      fun N : ℕ ↦ eLpNorm (u_seq N) q haarAddCircle := by
    ext N; exact ENNReal.ofReal_toReal (hseq N).eLpNorm_ne_top
  change Tendsto (fun N : ℕ ↦ ENNReal.ofReal (eLpNorm (u_seq N) q haarAddCircle).toReal) atTop
    (𝓝 (ENNReal.ofReal (eLpNorm u q haarAddCircle).toReal)) at hlim_enn
  rw [heq1, ENNReal.ofReal_toReal hu.eLpNorm_ne_top] at hlim_enn
  exact hlim_enn

/-- **Remark 2.4 (`main.tex:554-570`) — General $L^{2j}$ Sidon $B_j$ norm preservation**:
for any $j \ge 1$ and any function $g \in L^{2j}(\mathbb{T}_T)$ (not necessarily a finite
trigonometric polynomial) whose Fourier support $\{n \in \mathbb{Z} \mid \widehat{g}(n) \ne 0\}$
is a Sidon $B_j$ set, its $L^2$ exact majorant $G_0 = \mathrm{exactMajorantL2}(g)$ belongs to
$L^{2j}(\mathbb{T}_T)$ and satisfies $\|G_0\|_{2j} = \|g\|_{2j}$. -/
theorem eLpNorm_exactMajorantL2_eq_of_isSidonBjSet_lp {j : ℕ} (hj : 1 ≤ j)
    {g : AddCircle T → ℂ} (hg : MemLp g (dualEvenExponent j) haarAddCircle)
    (hSidon : IsSidonBjSet j {n : ℤ | fourierCoeff g n ≠ 0})
    (hg2 : MemLp g 2 haarAddCircle := hg.mono_exponent
      (by rw [dualEvenExponent_def]; exact_mod_cast (show 2 ≤ 2 * j by omega))) :
    MemLp (exactMajorantL2 g hg2) (dualEvenExponent j) haarAddCircle ∧
      eLpNorm (exactMajorantL2 g hg2) (dualEvenExponent j) haarAddCircle =
        eLpNorm g (dualEvenExponent j) haarAddCircle := by
  have : Fact (1 ≤ dualEvenExponent j) :=
    ⟨by rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)⟩
  set G₀ : AddCircle T → ℂ := exactMajorantL2 g hg2
  have hG₀_2 : MemLp G₀ 2 haarAddCircle := memLp_exactMajorantL2 g hg2
  have hpart_norm_eq : ∀ N : ℕ,
      eLpNorm (circlePartialSum N G₀) (dualEvenExponent j) haarAddCircle =
        eLpNorm (circlePartialSum N g) (dualEvenExponent j) haarAddCircle := by
    intro N
    let S_N : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).filter (fun n ↦ fourierCoeff g n ≠ 0)
    have hSidon_N : IsSidonBjSet j (S_N : Set ℤ) := by
      intro A B hA hB hAS hBS hsum
      exact hSidon A B hA hB
        (fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp (hAS x hx))).2)
        (fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp (hBS x hx))).2)
        hsum
    have hg_N : circlePartialSum N g = trigExpSum S_N (fourierCoeff g) := by
      ext x
      rw [circlePartialSum_def, trigExpSum_apply]
      dsimp only
      have hcomm : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourier n x • fourierCoeff g n =
          ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff g n * fourier n x :=
        Finset.sum_congr rfl fun n _ ↦ by rw [smul_eq_mul, mul_comm]
      rw [hcomm]
      refine (Finset.sum_filter_of_ne (s := Finset.Icc (-(N : ℤ)) N)
        (f := fun n ↦ fourierCoeff g n * fourier n x)
        (p := fun n ↦ fourierCoeff g n ≠ 0) fun n _ hn ↦ left_ne_zero_of_mul hn).symm
    have hG₀_N : circlePartialSum N G₀ =
        trigExpSum S_N (fun s ↦ ((‖fourierCoeff g s‖ : ℝ) : ℂ)) := by
      ext x
      rw [circlePartialSum_def, trigExpSum_apply]
      dsimp only
      have hcomm : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourier n x • fourierCoeff G₀ n =
          ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ((‖fourierCoeff g n‖ : ℝ) : ℂ) * fourier n x :=
        Finset.sum_congr rfl fun n _ ↦ by
          rw [smul_eq_mul, mul_comm, fourierCoeff_exactMajorantL2 g hg2 n]
      rw [hcomm]
      refine (Finset.sum_filter_of_ne (s := Finset.Icc (-(N : ℤ)) N)
        (f := fun n ↦ ((‖fourierCoeff g n‖ : ℝ) : ℂ) * fourier n x)
        (p := fun n ↦ fourierCoeff g n ≠ 0) fun n _ hn h0 ↦ hn (by simp [h0])).symm
    rw [hg_N, hG₀_N]
    exact (eLpNorm_exactMajorantL2_eq_of_isSidonBjSet (T := T) hj S_N hSidon_N
      (fourierCoeff g)).2
  have h1_lt : (1 : ℝ≥0∞) < dualEvenExponent j := by
    rw [dualEvenExponent_def]
    exact_mod_cast (show 1 < 2 * j by omega)
  have h_ne_top : dualEvenExponent j ≠ ∞ := dualEvenExponent_ne_top j
  have htend_g : Tendsto (fun N : ℕ ↦ eLpNorm (circlePartialSum N g - g)
      (dualEvenExponent j) haarAddCircle) atTop (𝓝 0) :=
    tendsto_eLpNorm_circlePartialSum_sub h1_lt h_ne_top hg
  have htend_g_norm : Tendsto (fun N : ℕ ↦
      eLpNorm (circlePartialSum N g) (dualEvenExponent j) haarAddCircle) atTop
      (𝓝 (eLpNorm g (dualEvenExponent j) haarAddCircle)) :=
    tendsto_eLpNorm_of_tendsto_eLpNorm_sub h_ne_top
      (fun N ↦ (continuous_circlePartialSum N g).memLp_of_hasCompactSupport (.of_compactSpace _))
      hg htend_g
  have htend_G₀_l2 : Tendsto
      (fun N : ℕ ↦ eLpNorm (circlePartialSum N G₀ - G₀) 2 haarAddCircle) atTop (𝓝 0) :=
    tendsto_eLpNorm_circlePartialSum_sub (by norm_num) (by norm_num) hG₀_2
  have htend_meas : TendstoInMeasure haarAddCircle
      (fun N : ℕ ↦ circlePartialSum N G₀) atTop G₀ :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) htend_G₀_l2
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := htend_meas.exists_seq_tendsto_ae
  have h2j_ne : (2 * (j : ℝ)) ≠ 0 := by positivity
  have hG₀_mem : MemLp G₀ (dualEvenExponent j) haarAddCircle := by
    have hl_le : ∀ N : ℕ,
        (∫⁻ x : AddCircle T, ‖circlePartialSum N G₀ x‖ₑ ^ (2 * j : ℝ) ∂haarAddCircle) ≤
          (eLpNorm (circlePartialSum N g) (dualEvenExponent j) haarAddCircle) ^ (2 * j : ℝ) := by
      intro N
      have hdef : eLpNorm (circlePartialSum N G₀) (dualEvenExponent j) haarAddCircle =
          (∫⁻ x : AddCircle T, ‖circlePartialSum N G₀ x‖ₑ ^ (2 * j : ℝ)
            ∂haarAddCircle) ^ (1 / (2 * j : ℝ)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (dualEvenExponent_ne_zero hj) h_ne_top
          (continuous_circlePartialSum N G₀).aestronglyMeasurable]
        simp [dualEvenExponent_def]
      have h2 : (eLpNorm (circlePartialSum N G₀) (dualEvenExponent j) haarAddCircle) ^
          (2 * j : ℝ) =
          ∫⁻ x : AddCircle T, ‖circlePartialSum N G₀ x‖ₑ ^ (2 * j : ℝ) ∂haarAddCircle := by
        rw [hdef, ← ENNReal.rpow_mul, one_div_mul_cancel h2j_ne, ENNReal.rpow_one]
      rw [← h2, hpart_norm_eq N]
    have hliminf : (∫⁻ x : AddCircle T, ‖G₀ x‖ₑ ^ (2 * j : ℝ) ∂haarAddCircle) ≤
        liminf (fun k ↦ ∫⁻ x : AddCircle T,
          ‖circlePartialSum (φ k) G₀ x‖ₑ ^ (2 * j : ℝ) ∂haarAddCircle) atTop := by
      have hpt : ∀ᵐ x : AddCircle T ∂haarAddCircle,
          ‖G₀ x‖ₑ ^ (2 * j : ℝ) ≤
            liminf (fun k ↦ ‖circlePartialSum (φ k) G₀ x‖ₑ ^ (2 * j : ℝ)) atTop := by
        filter_upwards [hφ_ae] with x hx
        have hlim : Tendsto
            (fun k ↦ ‖circlePartialSum (φ k) G₀ x‖ₑ ^ (2 * j : ℝ))
            atTop (𝓝 (‖G₀ x‖ₑ ^ (2 * j : ℝ))) :=
          (ENNReal.continuous_rpow_const.comp continuous_eNorm).continuousAt.tendsto.comp hx
        exact hlim.liminf_eq.symm.le
      exact (lintegral_mono_ae hpt).trans (MeasureTheory.lintegral_liminf_le'
        fun k ↦ ((continuous_circlePartialSum (φ k) G₀).aestronglyMeasurable.eNorm).pow_const _)
    have htend_g_pow : Tendsto (fun k ↦
        (eLpNorm (circlePartialSum (φ k) g) (dualEvenExponent j) haarAddCircle) ^ (2 * j : ℝ))
        atTop (𝓝 ((eLpNorm g (dualEvenExponent j) haarAddCircle) ^ (2 * j : ℝ))) :=
      (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp htend_g_norm).comp
        hφ_mono.tendsto_atTop
    have hbound : (∫⁻ x : AddCircle T, ‖G₀ x‖ₑ ^ (2 * j : ℝ) ∂haarAddCircle) ≤
        (eLpNorm g (dualEvenExponent j) haarAddCircle) ^ (2 * j : ℝ) := by
      have hlim := liminf_le_liminf (f := atTop) (Eventually.of_forall fun k ↦ hl_le (φ k))
      rw [htend_g_pow.liminf_eq] at hlim
      exact hliminf.trans hlim
    have heLp_le : eLpNorm G₀ (dualEvenExponent j) haarAddCircle ≤
        eLpNorm g (dualEvenExponent j) haarAddCircle := by
      have hdef : eLpNorm G₀ (dualEvenExponent j) haarAddCircle =
          (∫⁻ x : AddCircle T, ‖G₀ x‖ₑ ^ (2 * j : ℝ) ∂haarAddCircle) ^ (1 / (2 * j : ℝ)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (dualEvenExponent_ne_zero hj) h_ne_top
          hG₀_2.aestronglyMeasurable]
        simp [dualEvenExponent_def]
      rw [hdef]
      calc (∫⁻ x : AddCircle T, ‖G₀ x‖ₑ ^ (2 * j : ℝ) ∂haarAddCircle) ^ (1 / (2 * j : ℝ))
          ≤ ((eLpNorm g (dualEvenExponent j) haarAddCircle) ^ (2 * j : ℝ)) ^
              (1 / (2 * j : ℝ)) := ENNReal.rpow_le_rpow hbound (by positivity)
        _ = eLpNorm g (dualEvenExponent j) haarAddCircle := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel h2j_ne, ENNReal.rpow_one]
    exact heLp_le.trans_lt hg.eLpNorm_lt_top
  have htend_G₀ : Tendsto (fun N : ℕ ↦ eLpNorm (circlePartialSum N G₀ - G₀)
      (dualEvenExponent j) haarAddCircle) atTop (𝓝 0) :=
    tendsto_eLpNorm_circlePartialSum_sub h1_lt h_ne_top hG₀_mem
  have htend_G₀_norm : Tendsto (fun N : ℕ ↦
      eLpNorm (circlePartialSum N G₀) (dualEvenExponent j) haarAddCircle) atTop
      (𝓝 (eLpNorm G₀ (dualEvenExponent j) haarAddCircle)) :=
    tendsto_eLpNorm_of_tendsto_eLpNorm_sub h_ne_top
      (fun N ↦ (continuous_circlePartialSum N G₀).memLp_of_hasCompactSupport (.of_compactSpace _))
      hG₀_mem htend_G₀
  simp_rw [hpart_norm_eq] at htend_G₀_norm
  exact ⟨hG₀_mem, tendsto_nhds_unique htend_G₀_norm htend_g_norm⟩

/-- **Remark 2.4 (`main.tex:554-570`) — Dual maximizer on Sidon $B_j$ support**:
for any $j \ge 1$ and $f \in L^{2j/(2j-1)}(\mathbb{T}_T)$, if the Fourier support
$\{n \in \mathbb{Z} \mid \widehat{g}(n) \ne 0\}$ of $g = |f|^{1/(2j-1)}\mathrm{sgn}(f)$ is a
Sidon $B_j$ set, then the unique dual maximizer $G$ of Theorem 2.1 is the $L^2$ exact majorant
of $g$, i.e. $\widehat{G}(n) = |\widehat{g}(n)|$ for all $n \in \mathbb{Z}$ and
$G = \mathrm{exactMajorantL2}(g)$ almost everywhere. -/
theorem theorem_maximizer_fourierCoeff_of_isSidonBjSet {j : ℕ} (hj : 1 ≤ j)
    {f : AddCircle T → ℂ} (hf : MemLp f (specialExponent j) haarAddCircle)
    (hSidon : IsSidonBjSet j {n : ℤ | fourierCoeff (dualConjugate j f) n ≠ 0})
    (hg2 : MemLp (dualConjugate j f) 2 haarAddCircle := memLp_dualConjugate_two hj hf) :
    ∃! G : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T)),
      G ∈ dualConstraintSet j f ∧
      (∀ H ∈ dualConstraintSet j f, phiFunctional (j := j) f H ≤ phiFunctional (j := j) f G) ∧
      (G : AddCircle T → ℂ) =ᵐ[haarAddCircle] exactMajorantL2 (dualConjugate j f) hg2 ∧
      ∀ n : ℤ, fourierCoeff (G : AddCircle T → ℂ) n =
        ((‖fourierCoeff (dualConjugate j f) n‖ : ℝ) : ℂ) := by
  obtain ⟨hG₀_mem, hG₀_norm⟩ :=
    eLpNorm_exactMajorantL2_eq_of_isSidonBjSet_lp (T := T) hj (memLp_dualConjugate hj hf)
      hSidon hg2
  obtain ⟨hmem_c, hmax_c⟩ :=
    dualMaximizer_eq_exactMajorantL2_of_eLpNorm_eq hj hf hg2 hG₀_mem hG₀_norm
  obtain ⟨G₁, ⟨hG₁, hmax₁⟩, huniq₁⟩ := existsUnique_dualMaximizer (T := T) hj hf
  set G₀ : Lp ℂ (dualEvenExponent j) (haarAddCircle (T := T)) :=
    hG₀_mem.toLp (exactMajorantL2 (dualConjugate j f) hg2)
  have hG₁G₀ : G₁ = G₀ := (huniq₁ G₀ ⟨hmem_c, hmax_c⟩).symm
  refine ⟨G₀, ⟨hmem_c, hmax_c, hG₀_mem.coeFn_toLp, fun n ↦ ?_⟩, fun G' hG' ↦ ?_⟩
  · rw [fourierCoeff_congr_ae hG₀_mem.coeFn_toLp, fourierCoeff_exactMajorantL2 _ hg2 n]
  · exact (huniq₁ G' ⟨hG'.1, hG'.2.1⟩).trans hG₁G₀

/-- Non-vacuity witness for `IsSidonBjSet` and Remark 2.4: for $j = 2$, $g = e_1 + e_2$ has
two-point Sidon-$B_2$ Fourier support $\{1, 2\}$, so $f = |g|^2 g$ is nonzero and satisfies
all hypotheses of `theorem_maximizer_fourierCoeff_of_isSidonBjSet`. -/
theorem exists_isSidonBjSet_witness :
    ∃ f : AddCircle T → ℂ,
      MemLp f (specialExponent 2) haarAddCircle ∧
      eLpNorm f (specialExponent 2) haarAddCircle ≠ 0 ∧
      IsSidonBjSet 2 {n : ℤ | fourierCoeff (dualConjugate 2 f) n ≠ 0} ∧
      {n : ℤ | fourierCoeff (dualConjugate 2 f) n ≠ 0} = ({1, 2} : Set ℤ) := by
  let S : Finset ℤ := {1, 2}
  let g : AddCircle T → ℂ := trigExpSum S fun _ ↦ (1 : ℂ)
  let f : AddCircle T → ℂ := primalPower 2 g
  have hg_mem : MemLp g (dualEvenExponent 2) haarAddCircle :=
    memLp_trigExpSum S _ (dualEvenExponent 2)
  have hf_mem : MemLp f (specialExponent 2) haarAddCircle :=
    memLp_primalPower (by decide : 1 ≤ 2) hg_mem
  have hfc_g : ∀ n : ℤ, fourierCoeff g n = if n ∈ S then 1 else 0 := fun n ↦ by
    rw [fourierCoeff_trigExpSum]
  have hsupp_eq : {n : ℤ | fourierCoeff (dualConjugate 2 f) n ≠ 0} = ({1, 2} : Set ℤ) := by
    ext n
    change fourierCoeff (dualConjugate 2 f) n ≠ 0 ↔ n ∈ ({1, 2} : Set ℤ)
    rw [dualConjugate_primalPower (by decide : 1 ≤ 2), hfc_g n]
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    split_ifs with hn
    · exact ⟨fun _ ↦ hn, fun _ ↦ one_ne_zero⟩
    · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hn⟩
  have hSidon : IsSidonBjSet 2 ({1, 2} : Set ℤ) := by
    intro A B hA hB hAS hBS hsum
    rw [Multiset.card_eq_two] at hA hB
    rcases hA with ⟨a₁, a₂, rfl⟩
    rcases hB with ⟨b₁, b₂, rfl⟩
    have ha₁ : a₁ = 1 ∨ a₁ = 2 := by simpa using hAS a₁ (by simp)
    have ha₂ : a₂ = 1 ∨ a₂ = 2 := by simpa using hAS a₂ (by simp)
    have hb₁ : b₁ = 1 ∨ b₁ = 2 := by simpa using hBS b₁ (by simp)
    have hb₂ : b₂ = 1 ∨ b₂ = 2 := by simpa using hBS b₂ (by simp)
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;>
      rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
    all_goals first
      | rfl
      | exact Multiset.pair_comm _ _
      | omega
  have hf_ne0 : eLpNorm f (specialExponent 2) haarAddCircle ≠ 0 := by
    intro hf0
    have hf_ae : f =ᵐ[haarAddCircle] 0 :=
      (eLpNorm_eq_zero_iff (specialExponent_ne_zero (by decide : 1 ≤ 2))).mp hf0
    have hdual_ae : dualConjugate 2 f =ᵐ[haarAddCircle] 0 := by
      filter_upwards [hf_ae] with x hx
      simp [hx, dualConjugate_apply, dualOfPrimalPointwise_def]
    have hg0 : g =ᵐ[haarAddCircle] 0 := by
      simpa only [f, dualConjugate_primalPower (by decide : 1 ≤ 2)] using hdual_ae
    have h1 : fourierCoeff g 1 = 0 := by
      rw [fourierCoeff_congr_ae hg0]
      change ∫ x : AddCircle T, fourier (-1 : ℤ) x • (0 : ℂ) ∂haarAddCircle = 0
      simp
    have h1' : fourierCoeff g 1 = 1 := by
      rw [hfc_g 1]
      simp [S]
    exact one_ne_zero (h1'.symm.trans h1)
  refine ⟨f, hf_mem, hf_ne0, hsupp_eq ▸ hSidon, hsupp_eq⟩

end SidonRemarks

end Papers.arxiv_2105_11642
