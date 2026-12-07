module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Kang, Changsheng You, Rui Zhang,
   "IRS-Aided Wireless Relaying: Optimal Deployment and Capacity Scaling", arXiv:2105.08495
   (v1), https://arxiv.org/abs/2105.08495, DOI: https://doi.org/10.1109/LWC.2021.3123075.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08495.GeneralMultiIrsBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized Multi-IRS Rate-Balancing Intermediate Relay Placement

This module formalizes the intermediate relay placement claim of Footnote 2 (`you_WCL.tex:350`)
of Zhenyu Kang, Changsheng You, and Rui Zhang, *IRS-Aided Wireless Relaying: Optimal Deployment
and Capacity Scaling*, `arXiv:2105.08495v2` (`you_WCL.tex`) for the
multi-IRS deployment strategy.

## Main declarations

* `Papers.arxiv_2105_08495.genMultiIrs_sSup_SR_ge_direct`,
  `Papers.arxiv_2105_08495.genMultiIrs_sSup_RD_ge_direct`: four-sign direct-link cancellation
  lower bounds showing optimal passive beamforming always achieves at least the direct-link rate
  on each hop for arbitrary element counts.
* `Papers.arxiv_2105_08495.exists_relayDist_eq_multiIrs_rates`: intermediate value existence of
  an intermediate relay coordinate `x_R ∈ (0, 2L)` balancing the optimal `S → R` and `R → D`
  multi-IRS hop rates for arbitrary unequal powers `(P_S, P_R)`, altitudes `0 < H₂ < H₁`, and
  element counts `(M₁, M₂, M₃)`.

## Source correspondence

Formalizes the multi-IRS rate-balancing intermediate relay placement claim in Footnote 2
(`you_WCL.tex:350`).
-/

public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2105_08495

/-! ### Private Continuity, Lipschitz, and Cancellation Helpers -/

private lemma halfLog2Rate_mono_sq_p {γ x y : ℝ} (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    InformationTheory.halfLog2Rate (γ * x ^ 2) ≤ InformationTheory.halfLog2Rate (γ * y ^ 2) :=
  InformationTheory.halfLog2Rate_mono
    (by linarith [mul_nonneg hγ (sq_nonneg x)])
    (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hxy) hγ)

private lemma two_mul_halfLog2Rate_p (x : ℝ) :
    2 * InformationTheory.halfLog2Rate x = Real.logb 2 (1 + x) := by
  rw [InformationTheory.halfLog2Rate_def]; ring

private lemma exists_sign_unimodular_ge_norm {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂]
    (g₀ : ℂ) (gR₂ : m₂ → ℂ) (G₁₂ : Matrix m₂ m₁ ℂ) (gT₁ gR₁ : m₁ → ℂ) (gT₂ : m₂ → ℂ) :
    ∃ Φ₁ : Matrix m₁ m₁ ℂ, ∃ Φ₂ : Matrix m₂ m₂ ℂ,
      InformationTheory.IsUnimodularDiag Φ₁ ∧ InformationTheory.IsUnimodularDiag Φ₂ ∧
      ‖g₀‖ ≤
        ‖g₀ + InformationTheory.doubleReflectChannel gR₂ G₁₂ gT₁ Φ₁ Φ₂ +
          InformationTheory.singleReflectChannel 0 gR₁ gT₁ Φ₁ +
          InformationTheory.singleReflectChannel 0 gR₂ gT₂ Φ₂‖ := by
  classical
  let P₁ : Matrix m₁ m₁ ℂ := InformationTheory.phaseShiftDiag (fun _ ↦ (0 : ℝ))
  let N₁ : Matrix m₁ m₁ ℂ := InformationTheory.phaseShiftDiag (fun _ ↦ Real.pi)
  let P₂ : Matrix m₂ m₂ ℂ := InformationTheory.phaseShiftDiag (fun _ ↦ (0 : ℝ))
  let N₂ : Matrix m₂ m₂ ℂ := InformationTheory.phaseShiftDiag (fun _ ↦ Real.pi)
  have hP₁ : InformationTheory.IsUnimodularDiag P₁ :=
    InformationTheory.isUnimodularDiag_phaseShiftDiag _
  have hN₁ : InformationTheory.IsUnimodularDiag N₁ :=
    InformationTheory.isUnimodularDiag_phaseShiftDiag _
  have hP₂ : InformationTheory.IsUnimodularDiag P₂ :=
    InformationTheory.isUnimodularDiag_phaseShiftDiag _
  have hN₂ : InformationTheory.IsUnimodularDiag N₂ :=
    InformationTheory.isUnimodularDiag_phaseShiftDiag _
  have hdiagP₁ : ∀ i, P₁ i i = 1 := fun i ↦ by
    simp [P₁, InformationTheory.phaseShiftDiag_apply_self]
  have hdiagN₁ : ∀ i, N₁ i i = -1 := fun i ↦ by
    simp [N₁, InformationTheory.phaseShiftDiag_apply_self, mul_comm Complex.I Real.pi,
      Complex.exp_pi_mul_I]
  have hdiagP₂ : ∀ j, P₂ j j = 1 := fun j ↦ by
    simp [P₂, InformationTheory.phaseShiftDiag_apply_self]
  have hdiagN₂ : ∀ j, N₂ j j = -1 := fun j ↦ by
    simp [N₂, InformationTheory.phaseShiftDiag_apply_self, mul_comm Complex.I Real.pi,
      Complex.exp_pi_mul_I]
  let f : Matrix m₁ m₁ ℂ → Matrix m₂ m₂ ℂ → ℂ := fun Φ₁ Φ₂ ↦
    g₀ + InformationTheory.doubleReflectChannel gR₂ G₁₂ gT₁ Φ₁ Φ₂ +
      InformationTheory.singleReflectChannel 0 gR₁ gT₁ Φ₁ +
      InformationTheory.singleReflectChannel 0 gR₂ gT₂ Φ₂
  let dr₀ := InformationTheory.doubleReflectChannel gR₂ G₁₂ gT₁ P₁ P₂
  let sr₁₀ := InformationTheory.singleReflectChannel 0 gR₁ gT₁ P₁
  let sr₂₀ := InformationTheory.singleReflectChannel 0 gR₂ gT₂ P₂
  have hfPP : f P₁ P₂ = g₀ + dr₀ + sr₁₀ + sr₂₀ := rfl
  have hdr₀ : dr₀ = ∑ j : m₂, ∑ i : m₁, star (gR₂ j) * G₁₂ j i * gT₁ i := by
    simp [dr₀, InformationTheory.doubleReflectChannel_def, hdiagP₁, hdiagP₂]
  have hsr₁₀ : sr₁₀ = ∑ i : m₁, star (gR₁ i) * gT₁ i := by
    simp [sr₁₀, InformationTheory.singleReflectChannel_def, hdiagP₁]
  have hsr₂₀ : sr₂₀ = ∑ j : m₂, star (gR₂ j) * gT₂ j := by
    simp [sr₂₀, InformationTheory.singleReflectChannel_def, hdiagP₂]
  have hfNP : f N₁ P₂ = g₀ - dr₀ - sr₁₀ + sr₂₀ := by
    simp only [f, hdr₀, hsr₁₀, hsr₂₀, InformationTheory.doubleReflectChannel_def,
      InformationTheory.singleReflectChannel_def, zero_add, hdiagN₁, hdiagP₂,
      mul_one, mul_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  have hfPN : f P₁ N₂ = g₀ - dr₀ + sr₁₀ - sr₂₀ := by
    simp only [f, hdr₀, hsr₁₀, hsr₂₀, InformationTheory.doubleReflectChannel_def,
      InformationTheory.singleReflectChannel_def, zero_add, hdiagP₁, hdiagN₂,
      mul_one, mul_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  have hfNN : f N₁ N₂ = g₀ + dr₀ - sr₁₀ - sr₂₀ := by
    simp only [f, hdr₀, hsr₁₀, hsr₂₀, InformationTheory.doubleReflectChannel_def,
      InformationTheory.singleReflectChannel_def, zero_add, hdiagN₁, hdiagN₂,
      mul_one, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib]
    ring
  have hsum : f P₁ P₂ + f N₁ P₂ + f P₁ N₂ + f N₁ N₂ = 4 * g₀ := by
    rw [hfPP, hfNP, hfPN, hfNN]; ring
  have htri : 4 * ‖g₀‖ ≤ ‖f P₁ P₂‖ + ‖f N₁ P₂‖ + ‖f P₁ N₂‖ + ‖f N₁ N₂‖ := by
    have h1 := norm_add_le (f P₁ P₂ + f N₁ P₂) (f P₁ N₂)
    have h2 := norm_add_le (f P₁ P₂) (f N₁ P₂)
    calc 4 * ‖g₀‖ = ‖(4 : ℂ) * g₀‖ := by rw [norm_mul]; norm_num
      _ = ‖f P₁ P₂ + f N₁ P₂ + f P₁ N₂ + f N₁ N₂‖ := by rw [hsum]
      _ ≤ ‖f P₁ P₂ + f N₁ P₂ + f P₁ N₂‖ + ‖f N₁ N₂‖ := norm_add_le _ _
      _ ≤ ‖f P₁ P₂ + f N₁ P₂‖ + ‖f P₁ N₂‖ + ‖f N₁ N₂‖ := by linarith
      _ ≤ ‖f P₁ P₂‖ + ‖f N₁ P₂‖ + ‖f P₁ N₂‖ + ‖f N₁ N₂‖ := by linarith
  by_contra hno
  push Not at hno
  linarith [hno P₁ P₂ hP₁ hP₂, hno N₁ P₂ hN₁ hP₂, hno P₁ N₂ hP₁ hN₂, hno N₁ N₂ hN₁ hN₂]

private lemma abs_sSup_sub_sSup_le {α : Type*} (T : Set α) (hne : T.Nonempty)
    (f g : α → ℝ) (hf : BddAbove (f '' T)) (hg : BddAbove (g '' T))
    {ε : ℝ} (_hε : 0 ≤ ε) (hfg : ∀ q ∈ T, |f q - g q| ≤ ε) :
    |sSup (f '' T) - sSup (g '' T)| ≤ ε := by
  have h1 : sSup (f '' T) ≤ sSup (g '' T) + ε := by
    refine csSup_le (hne.image f) ?_
    rintro _ ⟨q, hq, rfl⟩
    have hqle : f q - g q ≤ ε := (abs_sub_le_iff.mp (hfg q hq)).1
    have hgsup : g q ≤ sSup (g '' T) := le_csSup hg ⟨q, hq, rfl⟩
    linarith
  have h2 : sSup (g '' T) ≤ sSup (f '' T) + ε := by
    refine csSup_le (hne.image g) ?_
    rintro _ ⟨q, hq, rfl⟩
    have hqle : g q - f q ≤ ε := (abs_sub_le_iff.mp (hfg q hq)).2
    have hfsup : f q ≤ sSup (f '' T) := le_csSup hf ⟨q, hq, rfl⟩
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma abs_logb_norm_sq_sub_le {γ B : ℝ} (hγ : 0 ≤ γ) (_hB : 0 ≤ B) {z w : ℂ}
    (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B) :
    |Real.logb 2 (1 + γ * ‖z‖ ^ 2) - Real.logb 2 (1 + γ * ‖w‖ ^ 2)| ≤
      (2 * γ * B / Real.log 2) * ‖z - w‖ := by
  have hlog_uv : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |Real.log (1 + u) - Real.log (1 + v)| ≤ |u - v| := by
    intro u v hu hv
    have hmono : ∀ a b : ℝ, 0 ≤ b → b ≤ a → Real.log (1 + a) - Real.log (1 + b) ≤ a - b := by
      intro a b hb hab
      rw [← Real.log_div (by linarith) (by linarith)]
      have h1 : (1 + a) / (1 + b) = 1 + (a - b) / (1 + b) := by
        have hne : 1 + b ≠ 0 := by linarith
        field_simp; linarith
      have hpos : 0 < 1 + (a - b) / (1 + b) :=
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by linarith) (by linarith))
      have hlog1 := Real.log_le_sub_one_of_pos hpos
      rw [h1]
      have hfrac : (a - b) / (1 + b) ≤ a - b := div_le_self (by linarith) (by linarith)
      linarith
    rcases le_total u v with huv | hvu
    · rw [abs_sub_comm (Real.log (1 + u)), abs_sub_comm u,
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr huv)]
      exact hmono v u hu huv
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hmono u v hv hvu
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : 0 ≤ γ * ‖z‖ ^ 2 := mul_nonneg hγ (sq_nonneg _)
  have hv : 0 ≤ γ * ‖w‖ ^ 2 := mul_nonneg hγ (sq_nonneg _)
  have hdiff : |γ * ‖z‖ ^ 2 - γ * ‖w‖ ^ 2| ≤ 2 * γ * B * ‖z - w‖ := by
    rw [show γ * ‖z‖ ^ 2 - γ * ‖w‖ ^ 2 = γ * ((‖z‖ - ‖w‖) * (‖z‖ + ‖w‖)) by ring,
      abs_mul, abs_mul, abs_of_nonneg hγ,
      abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
    have h1 := abs_norm_sub_norm_le z w
    have h2 : ‖z‖ + ‖w‖ ≤ 2 * B := by linarith
    nlinarith [mul_le_mul h1 h2 (add_nonneg (norm_nonneg z) (norm_nonneg w)) (norm_nonneg (z - w))]
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hlog2_pos]
  calc |Real.log (1 + γ * ‖z‖ ^ 2) - Real.log (1 + γ * ‖w‖ ^ 2)| / Real.log 2
      ≤ |γ * ‖z‖ ^ 2 - γ * ‖w‖ ^ 2| / Real.log 2 :=
        div_le_div_of_nonneg_right (hlog_uv _ _ hu hv) hlog2_pos.le
    _ ≤ (2 * γ * B * ‖z - w‖) / Real.log 2 := div_le_div_of_nonneg_right hdiff hlog2_pos.le
    _ = (2 * γ * B / Real.log 2) * ‖z - w‖ := by ring

private lemma continuousAt_losLinkGain_dist_at (p : GeneralChannelParams)
    (u₀ u₁ u₂ z x₀ : ℝ) (hpos : 0 < dist (!₂[u₀, u₁, u₂] : EuclideanSpace ℝ (Fin 3))
      !₂[x₀, 0, z]) :
    ContinuousAt (fun x : ℝ ↦
      losLinkGain p.base (dist (!₂[u₀, u₁, u₂] : EuclideanSpace ℝ (Fin 3)) !₂[x, 0, z])) x₀ := by
  have heq : (fun x : ℝ ↦
      dist (!₂[u₀, u₁, u₂] : EuclideanSpace ℝ (Fin 3)) !₂[x, 0, z]) =
      (fun x : ℝ ↦ Real.sqrt ((u₀ - x) ^ 2 + (u₁ - 0) ^ 2 + (u₂ - z) ^ 2)) := by
    funext x; rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]; simp [Real.dist_eq]
  have hd_cont : Continuous (fun x : ℝ ↦
      dist (!₂[u₀, u₁, u₂] : EuclideanSpace ℝ (Fin 3)) !₂[x, 0, z]) := by
    rw [heq]; exact Continuous.sqrt (by continuity)
  let d₀ := dist (!₂[u₀, u₁, u₂] : EuclideanSpace ℝ (Fin 3)) !₂[x₀, 0, z]
  have hgain_cont : ContinuousAt (fun d : ℝ ↦ losLinkGain p.base d) d₀ := by
    have hnum : ContinuousAt (fun d : ℝ ↦ ((p.base.refGain ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi / p.base.wavelength * d : ℝ) : ℂ))) d₀ := by
      refine Continuous.continuousAt ?_
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id))))
    have hden_r : ContinuousAt (fun d : ℝ ↦ d ^ (p.base.pathLossExp / 2 : ℝ)) d₀ :=
      continuousAt_id.rpow_const (Or.inl hpos.ne')
    have hden : ContinuousAt (fun d : ℝ ↦ ((d ^ (p.base.pathLossExp / 2 : ℝ) : ℝ) : ℂ)) d₀ :=
      Complex.continuous_ofReal.continuousAt.comp hden_r
    have hden_ne : ((d₀ ^ (p.base.pathLossExp / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos hpos _).ne'
    have hdiv := hnum.div hden hden_ne
    have hfun : (fun d : ℝ ↦ losLinkGain p.base d) =
        (fun d : ℝ ↦ ((p.base.refGain ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((2 * Real.pi / p.base.wavelength * d : ℝ) : ℂ))) /
        (fun d : ℝ ↦ ((d ^ (p.base.pathLossExp / 2 : ℝ) : ℝ) : ℂ)) := by
      funext d; rw [Pi.div_apply, losLinkGain_def]
    rwa [hfun]
  exact hgain_cont.comp (hd_cont.continuousAt (x := x₀))

private lemma continuousAt_losLinkGain_dist_at' (p : GeneralChannelParams)
    (u₀ u₁ u₂ z x₀ : ℝ) (hpos : 0 < dist (!₂[x₀, 0, z] : EuclideanSpace ℝ (Fin 3))
      !₂[u₀, u₁, u₂]) :
    ContinuousAt (fun x : ℝ ↦
      losLinkGain p.base (dist (!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)) !₂[u₀, u₁, u₂])) x₀ := by
  simpa only [dist_comm] using
    continuousAt_losLinkGain_dist_at p u₀ u₁ u₂ z x₀ (by simpa only [dist_comm] using hpos)

private lemma norm_doubleReflectChannel_sub_le {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂]
    (gR₂ : m₂ → ℂ) (gT₁ : m₁ → ℂ) (Φ₁ : Matrix m₁ m₁ ℂ) (Φ₂ : Matrix m₂ m₂ ℂ)
    (hΦ₁ : InformationTheory.IsUnimodularDiag Φ₁)
    (hΦ₂ : InformationTheory.IsUnimodularDiag Φ₂)
    {C : ℝ} (hC : ∀ j i, ‖gR₂ j‖ * ‖gT₁ i‖ ≤ C)
    (c c₀ : ℂ) (U : m₂ → m₁ → ℂ) (hU : ∀ j i, ‖U j i‖ = 1) :
    ‖InformationTheory.doubleReflectChannel gR₂ (Matrix.of fun j i ↦ c * U j i) gT₁ Φ₁ Φ₂ -
        InformationTheory.doubleReflectChannel gR₂ (Matrix.of fun j i ↦ c₀ * U j i)
          gT₁ Φ₁ Φ₂‖ ≤
      (Fintype.card m₂ : ℝ) * (Fintype.card m₁ : ℝ) * C * ‖c - c₀‖ := by
  rw [InformationTheory.doubleReflectChannel_def, InformationTheory.doubleReflectChannel_def,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : m₂, ‖∑ i : m₁, star (gR₂ j) * Φ₂ j j * (c * U j i) * Φ₁ i i * gT₁ i -
        ∑ i : m₁, star (gR₂ j) * Φ₂ j j * (c₀ * U j i) * Φ₁ i i * gT₁ i‖
      = ∑ j : m₂, ‖∑ i : m₁, star (gR₂ j) * Φ₂ j j * ((c - c₀) * U j i) * Φ₁ i i * gT₁ i‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        congr 2; ext i; ring
    _ ≤ ∑ j : m₂, ∑ i : m₁, ‖star (gR₂ j) * Φ₂ j j * ((c - c₀) * U j i) * Φ₁ i i * gT₁ i‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
    _ ≤ ∑ j : m₂, ∑ _i : m₁, C * ‖c - c₀‖ := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        simp only [norm_mul, norm_star, hΦ₂.norm_diag j, hΦ₁.norm_diag i, hU j i, mul_one]
        calc ‖gR₂ j‖ * ‖c - c₀‖ * ‖gT₁ i‖ = (‖gR₂ j‖ * ‖gT₁ i‖) * ‖c - c₀‖ := by ring
          _ ≤ C * ‖c - c₀‖ := mul_le_mul_of_nonneg_right (hC j i) (norm_nonneg _)
    _ = (Fintype.card m₂ : ℝ) * (Fintype.card m₁ : ℝ) * C * ‖c - c₀‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma norm_singleReflectChannel_sub_left_le {m : Type} [Fintype m]
    (gT : m → ℂ) (Φ : Matrix m m ℂ) (hΦ : InformationTheory.IsUnimodularDiag Φ)
    {C : ℝ} (hC : ∀ i, ‖gT i‖ ≤ C) (c c₀ : ℂ) (u : m → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    ‖InformationTheory.singleReflectChannel 0 (fun i ↦ star (c * u i)) gT Φ -
        InformationTheory.singleReflectChannel 0 (fun i ↦ star (c₀ * u i)) gT Φ‖ ≤
      (Fintype.card m : ℝ) * C * ‖c - c₀‖ := by
  rw [InformationTheory.singleReflectChannel_def, InformationTheory.singleReflectChannel_def,
    zero_add, zero_add, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : m, ‖star (star (c * u i)) * Φ i i * gT i -
        star (star (c₀ * u i)) * Φ i i * gT i‖
      = ∑ i : m, ‖(c - c₀) * u i * Φ i i * gT i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [star_star]; congr 1; ring
    _ ≤ ∑ _i : m, C * ‖c - c₀‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [norm_mul, hu i, hΦ.norm_diag i, mul_one]
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _)
    _ = (Fintype.card m : ℝ) * C * ‖c - c₀‖ := by simp [nsmul_eq_mul]; ring

private lemma norm_singleReflectChannel_sub_right_le {m : Type} [Fintype m]
    (gR : m → ℂ) (Φ : Matrix m m ℂ) (hΦ : InformationTheory.IsUnimodularDiag Φ)
    {C : ℝ} (hC : ∀ j, ‖gR j‖ ≤ C) (c c₀ : ℂ) (u : m → ℂ) (hu : ∀ j, ‖u j‖ = 1) :
    ‖InformationTheory.singleReflectChannel 0 gR (fun j ↦ c * u j) Φ -
        InformationTheory.singleReflectChannel 0 gR (fun j ↦ c₀ * u j) Φ‖ ≤
      (Fintype.card m : ℝ) * C * ‖c - c₀‖ := by
  rw [InformationTheory.singleReflectChannel_def, InformationTheory.singleReflectChannel_def,
    zero_add, zero_add, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : m, ‖star (gR j) * Φ j j * (c * u j) - star (gR j) * Φ j j * (c₀ * u j)‖
      = ∑ j : m, ‖star (gR j) * Φ j j * ((c - c₀) * u j)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ring
    _ ≤ ∑ _j : m, C * ‖c - c₀‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [norm_mul, norm_star, hΦ.norm_diag j, hu j, mul_one]
        exact mul_le_mul_of_nonneg_right (hC j) (norm_nonneg _)
    _ = (Fintype.card m : ℝ) * C * ‖c - c₀‖ := by simp [nsmul_eq_mul]; ring

private lemma continuousOn_sSup_unimodularRate {m₁ m₂ : Type} {a b γ B : ℝ} (hγ : 0 ≤ γ)
    (hB : 0 ≤ B)
    (ch : ℝ → Matrix m₁ m₁ ℂ → Matrix m₂ m₂ ℂ → ℂ)
    (hBnd : ∀ x ∈ Set.Icc a b,
      ∀ Φ₁ Φ₂, InformationTheory.IsUnimodularDiag Φ₁ → InformationTheory.IsUnimodularDiag Φ₂ →
        ‖ch x Φ₁ Φ₂‖ ≤ B)
    (hDiff : ∀ x₀ ∈ Set.Icc a b, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Set.Icc a b, |x - x₀| < δ →
      ∀ Φ₁ Φ₂, InformationTheory.IsUnimodularDiag Φ₁ → InformationTheory.IsUnimodularDiag Φ₂ →
        ‖ch x Φ₁ Φ₂ - ch x₀ Φ₁ Φ₂‖ ≤ ε) :
    ContinuousOn
      (fun x ↦ sSup ((fun q : Matrix m₁ m₁ ℂ × Matrix m₂ m₂ ℂ ↦
        Real.logb 2 (1 + γ * ‖ch x q.1 q.2‖ ^ 2)) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}))
      (Set.Icc a b) := by
  classical
  let S : Set (Matrix m₁ m₁ ℂ × Matrix m₂ m₂ ℂ) :=
    {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}
  have hS : S.Nonempty := ⟨(1, 1), InformationTheory.isUnimodularDiag_one,
    InformationTheory.isUnimodularDiag_one⟩
  have hBdd : ∀ x ∈ Set.Icc a b, BddAbove
      ((fun q : Matrix m₁ m₁ ℂ × Matrix m₂ m₂ ℂ ↦
        Real.logb 2 (1 + γ * ‖ch x q.1 q.2‖ ^ 2)) '' S) := by
    intro x hx
    refine bddAbove_logb_rate_m _ _ (γ * B ^ 2) (mul_nonneg hγ (sq_nonneg _)) ?_
    rintro ⟨Φ₁, Φ₂⟩ ⟨hΦ₁, hΦ₂⟩
    have hpos : 0 < 1 + γ * ‖ch x Φ₁ Φ₂‖ ^ 2 := by positivity
    exact Real.logb_le_logb_of_le one_lt_two hpos
      (add_le_add_right (mul_le_mul_of_nonneg_left (sq_le_sq'
        (by linarith [norm_nonneg (ch x Φ₁ Φ₂), hB]) (hBnd x hx Φ₁ Φ₂ hΦ₁ hΦ₂)) hγ) 1)
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  let K : ℝ := 2 * γ * B / Real.log 2 + 1
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK : 0 < K := by positivity
  obtain ⟨δ, hδ, hclose⟩ := hDiff x₀ hx₀ (ε / (2 * K)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hsup := abs_sSup_sub_sSup_le S hS _ _ (hBdd x hx) (hBdd x₀ hx₀)
    (div_nonneg hε.le zero_le_two) ?_
  · exact hsup.trans_lt (half_lt_self hε)
  · rintro ⟨Φ₁, Φ₂⟩ ⟨hΦ₁, hΦ₂⟩
    have hlip := abs_logb_norm_sq_sub_le hγ hB (hBnd x hx Φ₁ Φ₂ hΦ₁ hΦ₂)
      (hBnd x₀ hx₀ Φ₁ Φ₂ hΦ₁ hΦ₂)
    have hch := hclose x hx hdist Φ₁ Φ₂ hΦ₁ hΦ₂
    have hKge : 2 * γ * B / Real.log 2 ≤ K := by dsimp only [K]; linarith
    calc |Real.logb 2 (1 + γ * ‖ch x Φ₁ Φ₂‖ ^ 2) -
          Real.logb 2 (1 + γ * ‖ch x₀ Φ₁ Φ₂‖ ^ 2)|
        ≤ (2 * γ * B / Real.log 2) * ‖ch x Φ₁ Φ₂ - ch x₀ Φ₁ Φ₂‖ := hlip
      _ ≤ K * (ε / (2 * K)) :=
        mul_le_mul hKge hch (norm_nonneg _) hK.le
      _ = ε / 2 := by field_simp

/-! ### 1. Direct-Link Lower Bounds and Intermediate Rate-Balancing Placement (IVT) -/

section RateBalancing

/-- Four-sign direct-link cancellation lower bound on the `S → R` hop: optimal passive beamforming
always achieves at least the direct-link rate for any `(M₁, M₂)`. -/
theorem genMultiIrs_sSup_SR_ge_direct (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (angSR : MultiIrsLinkAnglesSR) :
    2 * InformationTheory.halfLog2Rate
        (snrRatioS p * (p.base.refGain ^ (1 / 2 : ℝ) /
          g.relayDist ^ (p.base.pathLossExp / 2 : ℝ)) ^ 2) ≤
      sSup ((fun q :
          Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
        genMultiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) := by
  obtain ⟨Φ₁, Φ₂, hΦ₁, hΦ₂, hge⟩ := exists_sign_unimodular_ge_norm
    (scalarLosGain p.base (genSourcePos g) (genRelayPos g)) _
    (losLinkMatrix p.base (genSourceIrsPos g) (genRelayIrsPos g) angSR.angI₁I₂ s₂ s₁) _ _ _
  have hnorm : ‖scalarLosGain p.base (genSourcePos g) (genRelayPos g)‖ =
      p.base.refGain ^ (1 / 2 : ℝ) / g.relayDist ^ (p.base.pathLossExp / 2 : ℝ) := by
    rw [scalarLosGain_def, dist_genSourcePos_genRelayPos, norm_losLinkGain p.base g.relayDist_pos]
  rw [hnorm] at hge
  have hm := halfLog2Rate_mono_sq_p (snrRatioS_pos p).le
    (div_nonneg (Real.rpow_nonneg p.base.refGain_pos.le _)
      (Real.rpow_nonneg g.relayDist_pos.le _)) hge
  have hrate : 2 * InformationTheory.halfLog2Rate
      (snrRatioS p * (p.base.refGain ^ (1 / 2 : ℝ) /
        g.relayDist ^ (p.base.pathLossExp / 2 : ℝ)) ^ 2) ≤
      genMultiIrsRateSR g p s₁ s₂ angSR Φ₁ Φ₂ := by
    rw [genMultiIrsRateSR_def, genMultiIrsChannelSR_def, ← two_mul_halfLog2Rate_p]; linarith
  exact hrate.trans (le_csSup (bddAbove_genMultiIrsRateSR g p s₁ s₂ angSR)
    ⟨(Φ₁, Φ₂), ⟨hΦ₁, hΦ₂⟩, rfl⟩)

/-- Four-sign direct-link cancellation lower bound on the `R → D` hop: optimal passive beamforming
always achieves at least the direct-link rate for any `(M₂, M₃)`. -/
theorem genMultiIrs_sSup_RD_ge_direct (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (angRD : MultiIrsLinkAnglesRD) :
    2 * InformationTheory.halfLog2Rate
        (snrRatioR p * (p.base.refGain ^ (1 / 2 : ℝ) /
          g.destRelayDist ^ (p.base.pathLossExp / 2 : ℝ)) ^ 2) ≤
      sSup ((fun q :
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
          Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
        genMultiIrsRateRD g p s₂ s₃ angRD q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) := by
  obtain ⟨Φ₂, Φ₃, hΦ₂, hΦ₃, hge⟩ := exists_sign_unimodular_ge_norm
    (scalarLosGain p.base (genRelayPos g) (genDestPos g)) _
    (losLinkMatrix p.base (genRelayIrsPos g) (genDestIrsPos g) angRD.angI₂I₃ s₃ s₂) _ _ _
  have hnorm : ‖scalarLosGain p.base (genRelayPos g) (genDestPos g)‖ =
      p.base.refGain ^ (1 / 2 : ℝ) / g.destRelayDist ^ (p.base.pathLossExp / 2 : ℝ) := by
    rw [scalarLosGain_def, dist_genRelayPos_genDestPos,
      norm_losLinkGain p.base g.destRelayDist_pos]
  rw [hnorm] at hge
  have hm := halfLog2Rate_mono_sq_p (snrRatioR_pos p).le
    (div_nonneg (Real.rpow_nonneg p.base.refGain_pos.le _)
      (Real.rpow_nonneg g.destRelayDist_pos.le _)) hge
  have hrate : 2 * InformationTheory.halfLog2Rate
      (snrRatioR p * (p.base.refGain ^ (1 / 2 : ℝ) /
        g.destRelayDist ^ (p.base.pathLossExp / 2 : ℝ)) ^ 2) ≤
      genMultiIrsRateRD g p s₂ s₃ angRD Φ₂ Φ₃ := by
    rw [genMultiIrsRateRD_def, genMultiIrsChannelRD_def, ← two_mul_halfLog2Rate_p]; linarith
  exact hrate.trans (le_csSup (bddAbove_genMultiIrsRateRD g p s₂ s₃ angRD)
    ⟨(Φ₂, Φ₃), ⟨hΦ₂, hΦ₃⟩, rfl⟩)

/-- **Footnote 2 (Rate-balancing intermediate relay placement for multi-IRS relaying)**: for
arbitrary unequal powers `(P_S, P_R)`, altitudes `0 < H₂ < H₁`, link angles, and element counts
`(M₁, M₂, M₃)`, there exists an intermediate relay coordinate `x_R ∈ (0, 2L)` balancing the optimal
`S → R` and `R → D` hop rates. -/
theorem exists_relayDist_eq_multiIrs_rates (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₁ M₂ M₃ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    ∃ xR : ℝ, ∃ hx : xR ∈ Set.Ioo 0 (2 * g.halfDist),
      sSup ((fun q :
          Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
        genMultiIrsRateSR (g.withRelayDist xR hx.1 hx.2) p s₁ s₂ angSR q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) =
      sSup ((fun q :
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
          Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
        genMultiIrsRateRD (g.withRelayDist xR hx.1 hx.2) p s₂ s₃ angRD q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) := by
  let S₁₂ : Set (Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
      Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) :=
    {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}
  let S₂₃ : Set (Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
      Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ) :=
    {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}
  let rAt : ℝ → EuclideanSpace ℝ (Fin 3) := fun x ↦ !₂[x, 0, 0]
  let riAt : ℝ → EuclideanSpace ℝ (Fin 3) := fun x ↦ !₂[x, 0, g.altRelayIrs]
  let src : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  let srcI : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, g.altEndIrs]
  let dst : EuclideanSpace ℝ (Fin 3) := !₂[2 * g.halfDist, 0, 0]
  let dstI : EuclideanSpace ℝ (Fin 3) := !₂[2 * g.halfDist, 0, g.altEndIrs]
  let chSR : ℝ → Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ →
      Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ → ℂ :=
    fun x Φ₁ Φ₂ ↦
      scalarLosGain p.base src (rAt x) +
        InformationTheory.doubleReflectChannel
          (fun j ↦ star (losLinkMatrix p.base (riAt x) (rAt x)
            angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
          (losLinkMatrix p.base srcI (riAt x) angSR.angI₁I₂ s₂ s₁)
          (fun i ↦ losLinkMatrix p.base src srcI
            angSR.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
          Φ₁ Φ₂ +
        InformationTheory.singleReflectChannel 0
          (fun i ↦ star (losLinkMatrix p.base srcI (rAt x)
            angSR.angI₁R UpaPartition.single s₁ (⟨0, by simp⟩, ⟨0, by simp⟩) i))
          (fun i ↦ losLinkMatrix p.base src srcI
            angSR.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
          Φ₁ +
        InformationTheory.singleReflectChannel 0
          (fun j ↦ star (losLinkMatrix p.base (riAt x) (rAt x)
            angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
          (fun j ↦ losLinkMatrix p.base src (riAt x)
            angSR.angSI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
          Φ₂
  let chRD : ℝ → Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ →
      Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ → ℂ :=
    fun x Φ₂ Φ₃ ↦
      scalarLosGain p.base (rAt x) dst +
        InformationTheory.doubleReflectChannel
          (fun k ↦ star (losLinkMatrix p.base dstI dst
            angRD.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
          (losLinkMatrix p.base (riAt x) dstI angRD.angI₂I₃ s₃ s₂)
          (fun j ↦ losLinkMatrix p.base (rAt x) (riAt x)
            angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
          Φ₂ Φ₃ +
        InformationTheory.singleReflectChannel 0
          (fun j ↦ star (losLinkMatrix p.base (riAt x) dst
            angRD.angI₂D UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
          (fun j ↦ losLinkMatrix p.base (rAt x) (riAt x)
            angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
          Φ₂ +
        InformationTheory.singleReflectChannel 0
          (fun k ↦ star (losLinkMatrix p.base dstI dst
            angRD.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
          (fun k ↦ losLinkMatrix p.base (rAt x) dstI
            angRD.angRI₃ s₃ UpaPartition.single k (⟨0, by simp⟩, ⟨0, by simp⟩))
          Φ₃
  let fSR : ℝ → ℝ := fun x ↦
    sSup ((fun q : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
        Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
      Real.logb 2 (1 + snrRatioS p * ‖chSR x q.1 q.2‖ ^ 2)) '' S₁₂)
  let fRD : ℝ → ℝ := fun x ↦
    sSup ((fun q : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
        Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
      Real.logb 2 (1 + snrRatioR p * ‖chRD x q.1 q.2‖ ^ 2)) '' S₂₃)
  have hlink_eval : ∀ x (hx : x ∈ Set.Ioo 0 (2 * g.halfDist)),
      (∀ Φ₁ Φ₂, chSR x Φ₁ Φ₂ =
        genMultiIrsChannelSR (g.withRelayDist x hx.1 hx.2) p s₁ s₂ angSR Φ₁ Φ₂) ∧
      (∀ Φ₂ Φ₃, chRD x Φ₂ Φ₃ =
        genMultiIrsChannelRD (g.withRelayDist x hx.1 hx.2) p s₂ s₃ angRD Φ₂ Φ₃) := by
    intro x hx
    have h1 : genSourcePos (g.withRelayDist x hx.1 hx.2) = src := by rw [genSourcePos_def]
    have h2 : genRelayPos (g.withRelayDist x hx.1 hx.2) = rAt x := by
      rw [genRelayPos_def, GeneralRelayGeometry.withRelayDist_relayDist]
    have h3 : genDestPos (g.withRelayDist x hx.1 hx.2) = dst := by
      rw [genDestPos_def, GeneralRelayGeometry.withRelayDist_halfDist]
    have h4 : genRelayIrsPos (g.withRelayDist x hx.1 hx.2) = riAt x := by
      rw [genRelayIrsPos_def, GeneralRelayGeometry.withRelayDist_relayDist,
        GeneralRelayGeometry.withRelayDist_altRelayIrs]
    have h5 : genSourceIrsPos (g.withRelayDist x hx.1 hx.2) = srcI := by
      rw [genSourceIrsPos_def, GeneralRelayGeometry.withRelayDist_altEndIrs]
    have h6 : genDestIrsPos (g.withRelayDist x hx.1 hx.2) = dstI := by
      rw [genDestIrsPos_def, GeneralRelayGeometry.withRelayDist_halfDist,
        GeneralRelayGeometry.withRelayDist_altEndIrs]
    exact ⟨fun Φ₁ Φ₂ ↦ by simp only [chSR, genMultiIrsChannelSR_def, h1, h2, h4, h5],
      fun Φ₂ Φ₃ ↦ by simp only [chRD, genMultiIrsChannelRD_def, h2, h3, h4, h6]⟩
  have heval : ∀ x (hx : x ∈ Set.Ioo 0 (2 * g.halfDist)),
      sSup ((fun q : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
        genMultiIrsRateSR (g.withRelayDist x hx.1 hx.2) p s₁ s₂ angSR q.1 q.2) '' S₁₂) = fSR x ∧
      sSup ((fun q : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
          Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
        genMultiIrsRateRD (g.withRelayDist x hx.1 hx.2) p s₂ s₃ angRD q.1 q.2) '' S₂₃) = fRD x := by
    intro x hx
    obtain ⟨hSR_ch, hRD_ch⟩ := hlink_eval x hx
    refine ⟨?_, ?_⟩
    · dsimp only [fSR]; simp_rw [genMultiIrsRateSR_def, ← hSR_ch]
    · dsimp only [fRD]; simp_rw [genMultiIrsRateRD_def, ← hRD_ch]
  let U_RD := genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs g.halfDist M₃ M₂
  let U_SR := genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs g.halfDist M₁ M₂
  let B₁ : ℝ := Real.sqrt (snrRatioR p / snrRatioS p) * (U_RD + 1) + 1
  let B₂ : ℝ := Real.sqrt (snrRatioS p / snrRatioR p) * (U_SR + 1) + 1
  let x₁ : ℝ := min (g.halfDist / 2)
    ((p.base.refGain ^ (1 / 2 : ℝ) / B₁) ^ (2 / p.base.pathLossExp))
  let y₂ : ℝ := min (g.halfDist / 2)
    ((p.base.refGain ^ (1 / 2 : ℝ) / B₂) ^ (2 / p.base.pathLossExp))
  let x₂ : ℝ := 2 * g.halfDist - y₂
  have hURD_nn : 0 ≤ U_RD :=
    genMultiIrsHopUppGain_nonneg p g.altRelayIrs_pos g.altEndIrs_pos g.halfDist_pos M₃ M₂
  have hUSR_nn : 0 ≤ U_SR :=
    genMultiIrsHopUppGain_nonneg p g.altRelayIrs_pos g.altEndIrs_pos g.halfDist_pos M₁ M₂
  have hB₁ : 0 < B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  have hx₁_pos : 0 < x₁ := lt_min (half_pos g.halfDist_pos)
    (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos p.base.refGain_pos _) hB₁) _)
  have hy₂_pos : 0 < y₂ := lt_min (half_pos g.halfDist_pos)
    (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos p.base.refGain_pos _) hB₂) _)
  have hx₁_le : x₁ ≤ g.halfDist / 2 := min_le_left _ _
  have hy₂_le : y₂ ≤ g.halfDist / 2 := min_le_left _ _
  have hx₁_dom : x₁ ∈ Set.Ioo 0 (2 * g.halfDist) := ⟨hx₁_pos, by linarith [g.halfDist_pos]⟩
  have hx₂_dom : x₂ ∈ Set.Ioo 0 (2 * g.halfDist) :=
    ⟨by dsimp only [x₂]; linarith [g.halfDist_pos], by dsimp only [x₂]; linarith⟩
  have hx₁₂ : x₁ ≤ x₂ := by dsimp only [x₂]; linarith [g.halfDist_pos]
  have hrpow_gt : ∀ (B x : ℝ), 0 < B → 0 < x →
      x ≤ (p.base.refGain ^ (1 / 2 : ℝ) / B) ^ (2 / p.base.pathLossExp) →
      B ≤ p.base.refGain ^ (1 / 2 : ℝ) / x ^ (p.base.pathLossExp / 2 : ℝ) := by
    intro B x hB hx0 hle
    have hα2 : 0 ≤ p.base.pathLossExp / 2 := (half_pos p.base.pathLossExp_pos).le
    have hxpow := Real.rpow_le_rpow hx0.le hle hα2
    have hpow_eq : ((p.base.refGain ^ (1 / 2 : ℝ) / B) ^ (2 / p.base.pathLossExp)) ^
        (p.base.pathLossExp / 2 : ℝ) = p.base.refGain ^ (1 / 2 : ℝ) / B := by
      rw [← Real.rpow_mul (div_pos (Real.rpow_pos_of_pos p.base.refGain_pos _) hB).le,
        show (2 / p.base.pathLossExp) * (p.base.pathLossExp / 2) = 1 by
          field_simp [p.base.pathLossExp_pos.ne'], Real.rpow_one]
    rw [hpow_eq] at hxpow
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)]
    have hmul := mul_le_mul_of_nonneg_left hxpow hB.le
    rwa [mul_div_cancel₀ _ hB.ne'] at hmul
  have hx₁_sign : fRD x₁ - fSR x₁ < 0 := by
    have hRD_le : fRD x₁ ≤ 2 * InformationTheory.halfLog2Rate (snrRatioR p * U_RD ^ 2) := by
      let g₁ := g.withRelayDist x₁ hx₁_dom.1 hx₁_dom.2
      rw [← (heval x₁ hx₁_dom).2]
      refine csSup_le ⟨_, ⟨(1, 1), ⟨InformationTheory.isUnimodularDiag_one,
        InformationTheory.isUnimodularDiag_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨Φ₂, Φ₃⟩, ⟨hΦ₂, hΦ₃⟩, rfl⟩
      dsimp only
      rw [genMultiIrsRateRD_def, ← two_mul_halfLog2Rate_p]
      have hanti := genMultiIrsHopUppGain_antitoneOn p g.altRelayIrs_pos g.altEndIrs_pos M₃ M₂
        g.halfDist_pos g₁.destRelayDist_pos
        (by dsimp only [g₁]; rw [GeneralRelayGeometry.withRelayDist_destRelayDist]; linarith)
      have hnorm : ‖genMultiIrsChannelRD g₁ p s₂ s₃ angRD Φ₂ Φ₃‖ ≤ U_RD := by
        have hup := norm_genMultiIrsChannelRD_le_upp g₁ p s₂ s₃ angRD hΦ₂ hΦ₃
        dsimp only [g₁] at hup
        rw [GeneralRelayGeometry.withRelayDist_altRelayIrs,
          GeneralRelayGeometry.withRelayDist_altEndIrs] at hup
        exact hup.trans hanti
      linarith [halfLog2Rate_mono_sq_p (snrRatioR_pos p).le (norm_nonneg _) hnorm]
    have hSR_ge : 2 * InformationTheory.halfLog2Rate
        (snrRatioS p * (p.base.refGain ^ (1 / 2 : ℝ) /
          x₁ ^ (p.base.pathLossExp / 2 : ℝ)) ^ 2) ≤ fSR x₁ := by
      rw [← (heval x₁ hx₁_dom).1]
      have hge := genMultiIrs_sSup_SR_ge_direct (g.withRelayDist x₁ hx₁_dom.1 hx₁_dom.2)
        p s₁ s₂ angSR
      rwa [GeneralRelayGeometry.withRelayDist_relayDist] at hge
    have hB₁_le := hrpow_gt B₁ x₁ hB₁ hx₁_pos (min_le_right _ _)
    have hlt_B : Real.sqrt (snrRatioR p / snrRatioS p) * U_RD < B₁ := by
      have hsq_pos : 0 < Real.sqrt (snrRatioR p / snrRatioS p) :=
        Real.sqrt_pos.mpr (div_pos (snrRatioR_pos p) (snrRatioS_pos p))
      dsimp only [B₁]; nlinarith
    have hsq1 : snrRatioR p * U_RD ^ 2 < snrRatioS p * B₁ ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (snrRatioR p / snrRatioS p) * U_RD :=
        mul_nonneg (Real.sqrt_nonneg _) hURD_nn
      have hsq : snrRatioR p / snrRatioS p * U_RD ^ 2 < B₁ ^ 2 := by
        calc
          snrRatioR p / snrRatioS p * U_RD ^ 2 =
              (Real.sqrt (snrRatioR p / snrRatioS p) * U_RD) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_pos (snrRatioR_pos p) (snrRatioS_pos p)).le]
          _ < B₁ ^ 2 := sq_lt_sq' (by linarith) hlt_B
      have hmul := mul_lt_mul_of_pos_left hsq (snrRatioS_pos p)
      rwa [← mul_assoc, mul_div_cancel₀ _ (snrRatioS_pos p).ne'] at hmul
    have hsq2 : snrRatioR p * U_RD ^ 2 < snrRatioS p *
        (p.base.refGain ^ (1 / 2 : ℝ) / x₁ ^ (p.base.pathLossExp / 2 : ℝ)) ^ 2 :=
      hsq1.trans_le (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hB₁_le)
        (snrRatioS_pos p).le)
    have hr := InformationTheory.halfLog2Rate_strictMono
      (lt_of_lt_of_le (by norm_num) (mul_nonneg (snrRatioR_pos p).le (sq_nonneg _))) hsq2
    linarith
  have hx₂_sign : 0 < fRD x₂ - fSR x₂ := by
    have hSR_le : fSR x₂ ≤ 2 * InformationTheory.halfLog2Rate (snrRatioS p * U_SR ^ 2) := by
      let g₂ := g.withRelayDist x₂ hx₂_dom.1 hx₂_dom.2
      rw [← (heval x₂ hx₂_dom).1]
      refine csSup_le ⟨_, ⟨(1, 1), ⟨InformationTheory.isUnimodularDiag_one,
        InformationTheory.isUnimodularDiag_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨Φ₁, Φ₂⟩, ⟨hΦ₁, hΦ₂⟩, rfl⟩
      dsimp only
      rw [genMultiIrsRateSR_def, ← two_mul_halfLog2Rate_p]
      have hanti := genMultiIrsHopUppGain_antitoneOn p g.altRelayIrs_pos g.altEndIrs_pos M₁ M₂
        g.halfDist_pos g₂.relayDist_pos
        (by dsimp only [g₂]; rw [GeneralRelayGeometry.withRelayDist_relayDist]; dsimp only [x₂]
            linarith)
      have hnorm : ‖genMultiIrsChannelSR g₂ p s₁ s₂ angSR Φ₁ Φ₂‖ ≤ U_SR := by
        have hup := norm_genMultiIrsChannelSR_le_upp g₂ p s₁ s₂ angSR hΦ₁ hΦ₂
        dsimp only [g₂] at hup
        rw [GeneralRelayGeometry.withRelayDist_altRelayIrs,
          GeneralRelayGeometry.withRelayDist_altEndIrs] at hup
        exact hup.trans hanti
      linarith [halfLog2Rate_mono_sq_p (snrRatioS_pos p).le (norm_nonneg _) hnorm]
    have hRD_ge : 2 * InformationTheory.halfLog2Rate
        (snrRatioR p * (p.base.refGain ^ (1 / 2 : ℝ) /
          y₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ 2) ≤ fRD x₂ := by
      rw [← (heval x₂ hx₂_dom).2]
      have hd := genMultiIrs_sSup_RD_ge_direct (g.withRelayDist x₂ hx₂_dom.1 hx₂_dom.2) p
        s₂ s₃ angRD
      rwa [GeneralRelayGeometry.withRelayDist_destRelayDist,
        show 2 * g.halfDist - x₂ = y₂ from by dsimp only [x₂]; ring] at hd
    have hB₂_le := hrpow_gt B₂ y₂ hB₂ hy₂_pos (min_le_right _ _)
    have hlt_B : Real.sqrt (snrRatioS p / snrRatioR p) * U_SR < B₂ := by
      have hsq_pos : 0 < Real.sqrt (snrRatioS p / snrRatioR p) :=
        Real.sqrt_pos.mpr (div_pos (snrRatioS_pos p) (snrRatioR_pos p))
      dsimp only [B₂]; nlinarith
    have hsq1 : snrRatioS p * U_SR ^ 2 < snrRatioR p * B₂ ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (snrRatioS p / snrRatioR p) * U_SR :=
        mul_nonneg (Real.sqrt_nonneg _) hUSR_nn
      have hsq : snrRatioS p / snrRatioR p * U_SR ^ 2 < B₂ ^ 2 := by
        calc
          snrRatioS p / snrRatioR p * U_SR ^ 2 =
              (Real.sqrt (snrRatioS p / snrRatioR p) * U_SR) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_pos (snrRatioS_pos p) (snrRatioR_pos p)).le]
          _ < B₂ ^ 2 := sq_lt_sq' (by linarith) hlt_B
      have hmul := mul_lt_mul_of_pos_left hsq (snrRatioR_pos p)
      rwa [← mul_assoc, mul_div_cancel₀ _ (snrRatioR_pos p).ne'] at hmul
    have hsq2 : snrRatioS p * U_SR ^ 2 < snrRatioR p *
        (p.base.refGain ^ (1 / 2 : ℝ) / y₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ 2 :=
      hsq1.trans_le (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hB₂_le)
        (snrRatioR_pos p).le)
    have hr := InformationTheory.halfLog2Rate_strictMono
      (lt_of_lt_of_le (by norm_num) (mul_nonneg (snrRatioS_pos p).le (sq_nonneg _))) hsq2
    linarith
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo 0 (2 * g.halfDist) := fun t ht ↦
    ⟨lt_of_lt_of_le hx₁_dom.1 ht.1, lt_of_le_of_lt ht.2 hx₂_dom.2⟩
  have hdist_rAt_src : ∀ t ∈ Set.Icc x₁ x₂, 0 < dist src (rAt t) := fun t ht ↦
    dist_pos.mpr (fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simp only [src, rAt, Matrix.cons_val_zero] at h0
      linarith [(hsub ht).1])
  have hdist_rAt_dst : ∀ t ∈ Set.Icc x₁ x₂, 0 < dist (rAt t) dst := fun t ht ↦
    dist_pos.mpr (fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simp only [rAt, dst, Matrix.cons_val_zero] at h0
      linarith [(hsub ht).2])
  have hdist_alt : ∀ (u₀ : ℝ) (z₁ z₂ : ℝ), z₁ ≠ z₂ → ∀ t : ℝ,
      0 < dist (!₂[u₀, 0, z₁] : EuclideanSpace ℝ (Fin 3)) !₂[t, 0, z₂] := fun u₀ z₁ z₂ hz t ↦
    dist_pos.mpr (fun h ↦ by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
      simp only [Matrix.cons_val] at h2; exact hz h2)
  have href : 0 < p.base.refGain := p.base.refGain_pos
  have halt1 : 0 < g.altRelayIrs := g.altRelayIrs_pos
  have halt2 : 0 < g.altEndIrs := g.altEndIrs_pos
  have hSR_cont : ContinuousOn fSR (Set.Icc x₁ x₂) := by
    refine continuousOn_sSup_unimodularRate (snrRatioS_pos p).le
      (genMultiIrsHopUppGain_nonneg p g.altRelayIrs_pos g.altEndIrs_pos hx₁_pos M₁ M₂) chSR ?_ ?_
    · intro x hx Φ₁ Φ₂ hΦ₁ hΦ₂
      have hxI := hsub hx
      rw [(hlink_eval x hxI).1 Φ₁ Φ₂]
      have hup := norm_genMultiIrsChannelSR_le_upp (g.withRelayDist x hxI.1 hxI.2) p s₁ s₂ angSR
        hΦ₁ hΦ₂
      rw [GeneralRelayGeometry.withRelayDist_altRelayIrs,
        GeneralRelayGeometry.withRelayDist_altEndIrs,
        GeneralRelayGeometry.withRelayDist_relayDist] at hup
      refine hup.trans ?_
      exact genMultiIrsHopUppGain_antitoneOn p g.altRelayIrs_pos g.altEndIrs_pos M₁ M₂
        hx₁_pos hxI.1 hx.1
    · intro x₀ hx₀ ε hε
      have hc0 : ContinuousAt (fun x ↦ losLinkGain p.base (dist src (rAt x))) x₀ :=
        continuousAt_losLinkGain_dist_at p 0 0 0 0 x₀ (hdist_rAt_src x₀ hx₀)
      have hc12 : ContinuousAt (fun x ↦ losLinkGain p.base (dist srcI (riAt x))) x₀ :=
        continuousAt_losLinkGain_dist_at p 0 0 g.altEndIrs g.altRelayIrs x₀
          (hdist_alt 0 g.altEndIrs g.altRelayIrs g.altEndIrs_lt_altRelayIrs.ne x₀)
      have hc1 : ContinuousAt (fun x ↦ losLinkGain p.base (dist srcI (rAt x))) x₀ :=
        continuousAt_losLinkGain_dist_at p 0 0 g.altEndIrs 0 x₀
          (hdist_alt 0 g.altEndIrs 0 g.altEndIrs_pos.ne' x₀)
      have hc2 : ContinuousAt (fun x ↦ losLinkGain p.base (dist src (riAt x))) x₀ :=
        continuousAt_losLinkGain_dist_at p 0 0 0 g.altRelayIrs x₀
          (hdist_alt 0 0 g.altRelayIrs g.altRelayIrs_pos.ne x₀)
      let C₁₂ : ℝ :=
        (p.base.refGain ^ (1 / 2 : ℝ) / g.altRelayIrs ^ (p.base.pathLossExp / 2 : ℝ)) *
          (p.base.refGain ^ (1 / 2 : ℝ) / g.altEndIrs ^ (p.base.pathLossExp / 2 : ℝ))
      let C₁ : ℝ := p.base.refGain ^ (1 / 2 : ℝ) / g.altEndIrs ^ (p.base.pathLossExp / 2 : ℝ)
      let C₂ : ℝ := p.base.refGain ^ (1 / 2 : ℝ) / g.altRelayIrs ^ (p.base.pathLossExp / 2 : ℝ)
      let K₁₂ : ℝ := (M₂ : ℝ) * (M₁ : ℝ) * C₁₂ + 1
      let K₁ : ℝ := (M₁ : ℝ) * C₁ + 1
      let K₂ : ℝ := (M₂ : ℝ) * C₂ + 1
      have hK₁₂ : 0 < K₁₂ := by positivity
      have hK₁ : 0 < K₁ := by positivity
      have hK₂ : 0 < K₂ := by positivity
      rw [Metric.continuousAt_iff] at hc0 hc12 hc1 hc2
      obtain ⟨δ₀, hδ₀, hd₀⟩ := hc0 (ε / 4) (by linarith)
      obtain ⟨δ₁₂, hδ₁₂, hd₁₂⟩ := hc12 (ε / (4 * K₁₂)) (div_pos hε (by positivity))
      obtain ⟨δ₁, hδ₁, hd₁⟩ := hc1 (ε / (4 * K₁)) (div_pos hε (by positivity))
      obtain ⟨δ₂, hδ₂, hd₂⟩ := hc2 (ε / (4 * K₂)) (div_pos hε (by positivity))
      refine ⟨min (min δ₀ δ₁₂) (min δ₁ δ₂), lt_min (lt_min hδ₀ hδ₁₂) (lt_min hδ₁ hδ₂), ?_⟩
      intro x _ hdx Φ₁ Φ₂ hΦ₁ hΦ₂
      have hdx' : dist x x₀ < min (min δ₀ δ₁₂) (min δ₁ δ₂) := by rwa [Real.dist_eq]
      have h0 : ‖losLinkGain p.base (dist src (rAt x)) -
          losLinkGain p.base (dist src (rAt x₀))‖ < ε / 4 := by
        simpa only [dist_eq_norm] using
          hd₀ (hdx'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have h12 : ‖losLinkGain p.base (dist srcI (riAt x)) -
          losLinkGain p.base (dist srcI (riAt x₀))‖ < ε / (4 * K₁₂) := by
        simpa only [dist_eq_norm] using
          hd₁₂ (hdx'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have h1 : ‖losLinkGain p.base (dist srcI (rAt x)) -
          losLinkGain p.base (dist srcI (rAt x₀))‖ < ε / (4 * K₁) := by
        simpa only [dist_eq_norm] using
          hd₁ (hdx'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : ‖losLinkGain p.base (dist src (riAt x)) -
          losLinkGain p.base (dist src (riAt x₀))‖ < ε / (4 * K₂) := by
        simpa only [dist_eq_norm] using
          hd₂ (hdx'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hdist_riAt_rAt : ∀ t : ℝ, dist (riAt t) (rAt t) = g.altRelayIrs := fun t ↦ by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
        simp [riAt, rAt, Real.sqrt_sq g.altRelayIrs_pos.le]
      have hdist_src_srcI : dist src srcI = g.altEndIrs := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
        simp [src, srcI, Real.dist_eq, Real.sqrt_sq g.altEndIrs_pos.le]
      have hbd12 := norm_doubleReflectChannel_sub_le
        (fun j ↦ star (losLinkMatrix p.base (riAt x₀) (rAt x₀)
          angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
        (fun i ↦ losLinkMatrix p.base src srcI
          angSR.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
        Φ₁ Φ₂ hΦ₁ hΦ₂
        (fun j i ↦ by
          rw [norm_star, norm_losLinkMatrix, norm_losLinkMatrix, hdist_riAt_rAt, hdist_src_srcI,
            norm_losLinkGain p.base g.altRelayIrs_pos, norm_losLinkGain p.base g.altEndIrs_pos])
        (losLinkGain p.base (dist srcI (riAt x))) (losLinkGain p.base (dist srcI (riAt x₀)))
        (fun j i ↦ InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
          angSR.angI₁I₂.azR angSR.angI₁I₂.elR s₂.horiz s₂.vert j *
          star (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
            angSR.angI₁I₂.azT angSR.angI₁I₂.elT s₁.horiz s₁.vert i))
        (fun j i ↦ by rw [norm_mul, norm_star, InformationTheory.norm_upaResponse,
          InformationTheory.norm_upaResponse, mul_one])
      have hcongr_12 : ∀ t : ℝ,
          (fun j ↦ star (losLinkMatrix p.base (riAt t) (rAt t)
            angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j)) =
          (fun j ↦ star (InformationTheory.losChannelMatrix (losLinkGain p.base g.altRelayIrs)
            p.base.elemSpacing p.base.wavelength angSR.angI₂R.azR angSR.angI₂R.elR
            angSR.angI₂R.azT angSR.angI₂R.elT
            UpaPartition.single.horiz UpaPartition.single.vert s₂.horiz s₂.vert
            (⟨0, by simp⟩, ⟨0, by simp⟩) j)) := by
        intro t; ext j; rw [losLinkMatrix_def, hdist_riAt_rAt]
      have hbd1 := norm_singleReflectChannel_sub_left_le
        (fun i ↦ losLinkMatrix p.base src srcI
          angSR.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
        Φ₁ hΦ₁
        (fun i ↦ by
          rw [norm_losLinkMatrix, hdist_src_srcI, norm_losLinkGain p.base g.altEndIrs_pos])
        (losLinkGain p.base (dist srcI (rAt x))) (losLinkGain p.base (dist srcI (rAt x₀)))
        (fun i ↦ InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
          angSR.angI₁R.azR angSR.angI₁R.elR UpaPartition.single.horiz UpaPartition.single.vert
            (⟨0, by simp⟩, ⟨0, by simp⟩) *
          star (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
            angSR.angI₁R.azT angSR.angI₁R.elT s₁.horiz s₁.vert i))
        (fun i ↦ by rw [norm_mul, norm_star, InformationTheory.norm_upaResponse,
          InformationTheory.norm_upaResponse, mul_one])
      have hbd2 := norm_singleReflectChannel_sub_right_le
        (fun j ↦ star (losLinkMatrix p.base (riAt x₀) (rAt x₀)
          angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
        Φ₂ hΦ₂
        (fun j ↦ by rw [norm_star, norm_losLinkMatrix, hdist_riAt_rAt,
          norm_losLinkGain p.base g.altRelayIrs_pos])
        (losLinkGain p.base (dist src (riAt x))) (losLinkGain p.base (dist src (riAt x₀)))
        (fun j ↦ InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
          angSR.angSI₂.azR angSR.angSI₂.elR s₂.horiz s₂.vert j *
          star (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
            angSR.angSI₂.azT angSR.angSI₂.elT UpaPartition.single.horiz UpaPartition.single.vert
            (⟨0, by simp⟩, ⟨0, by simp⟩)))
        (fun j ↦ by rw [norm_mul, norm_star, InformationTheory.norm_upaResponse,
          InformationTheory.norm_upaResponse, mul_one])
      have hterm12 :
          ‖InformationTheory.doubleReflectChannel
              (fun j ↦ star (losLinkMatrix p.base (riAt x) (rAt x)
                angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
              (losLinkMatrix p.base srcI (riAt x) angSR.angI₁I₂ s₂ s₁)
              (fun i ↦ losLinkMatrix p.base src srcI
                angSR.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
              Φ₁ Φ₂ -
            InformationTheory.doubleReflectChannel
              (fun j ↦ star (losLinkMatrix p.base (riAt x₀) (rAt x₀)
                angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
              (losLinkMatrix p.base srcI (riAt x₀) angSR.angI₁I₂ s₂ s₁)
              (fun i ↦ losLinkMatrix p.base src srcI
                angSR.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
              Φ₁ Φ₂‖ ≤ ε / 4 := by
        rw [hcongr_12 x, ← hcongr_12 x₀]
        have heq12 : ∀ t : ℝ, losLinkMatrix p.base srcI (riAt t) angSR.angI₁I₂ s₂ s₁ =
            Matrix.of fun j i ↦ losLinkGain p.base (dist srcI (riAt t)) *
              (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
                angSR.angI₁I₂.azR angSR.angI₁I₂.elR s₂.horiz s₂.vert j *
                star (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
                  angSR.angI₁I₂.azT angSR.angI₁I₂.elT s₁.horiz s₁.vert i)) := by
          intro t; ext j i; rw [Matrix.of_apply, losLinkMatrix_apply]; ring
        rw [heq12 x, heq12 x₀]
        refine hbd12.trans ?_
        rw [s₂.card_prod_eq, s₁.card_prod_eq]
        have hK : (M₂ : ℝ) * (M₁ : ℝ) * C₁₂ ≤ K₁₂ := by dsimp only [K₁₂]; linarith
        calc (M₂ : ℝ) * (M₁ : ℝ) * C₁₂ * ‖losLinkGain p.base (dist srcI (riAt x)) -
              losLinkGain p.base (dist srcI (riAt x₀))‖
            ≤ K₁₂ * (ε / (4 * K₁₂)) := mul_le_mul hK h12.le (norm_nonneg _) hK₁₂.le
          _ = ε / 4 := by field_simp
      have hterm1 :
          ‖InformationTheory.singleReflectChannel 0
              (fun i ↦ star (losLinkMatrix p.base srcI (rAt x)
                angSR.angI₁R UpaPartition.single s₁ (⟨0, by simp⟩, ⟨0, by simp⟩) i))
              (fun i ↦ losLinkMatrix p.base src srcI
                angSR.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₁ -
            InformationTheory.singleReflectChannel 0
              (fun i ↦ star (losLinkMatrix p.base srcI (rAt x₀)
                angSR.angI₁R UpaPartition.single s₁ (⟨0, by simp⟩, ⟨0, by simp⟩) i))
              (fun i ↦ losLinkMatrix p.base src srcI
                angSR.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₁‖ ≤
            ε / 4 := by
        have heq1 : ∀ t : ℝ, (fun i ↦ star (losLinkMatrix p.base srcI (rAt t)
            angSR.angI₁R UpaPartition.single s₁ (⟨0, by simp⟩, ⟨0, by simp⟩) i)) =
            (fun i ↦ star (losLinkGain p.base (dist srcI (rAt t)) *
              (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
                angSR.angI₁R.azR angSR.angI₁R.elR UpaPartition.single.horiz
                UpaPartition.single.vert (⟨0, by simp⟩, ⟨0, by simp⟩) *
                star (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
                  angSR.angI₁R.azT angSR.angI₁R.elT s₁.horiz s₁.vert i)))) := by
          intro t; ext i; rw [losLinkMatrix_apply]; ring
        rw [heq1 x, heq1 x₀]
        refine hbd1.trans ?_
        rw [s₁.card_prod_eq]
        have hK : (M₁ : ℝ) * C₁ ≤ K₁ := by dsimp only [K₁]; linarith
        calc (M₁ : ℝ) * C₁ * ‖losLinkGain p.base (dist srcI (rAt x)) -
              losLinkGain p.base (dist srcI (rAt x₀))‖
            ≤ K₁ * (ε / (4 * K₁)) := mul_le_mul hK h1.le (norm_nonneg _) hK₁.le
          _ = ε / 4 := by field_simp
      have hterm2 :
          ‖InformationTheory.singleReflectChannel 0
              (fun j ↦ star (losLinkMatrix p.base (riAt x) (rAt x)
                angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
              (fun j ↦ losLinkMatrix p.base src (riAt x)
                angSR.angSI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₂ -
            InformationTheory.singleReflectChannel 0
              (fun j ↦ star (losLinkMatrix p.base (riAt x₀) (rAt x₀)
                angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
              (fun j ↦ losLinkMatrix p.base src (riAt x₀)
                angSR.angSI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₂‖ ≤
            ε / 4 := by
        rw [hcongr_12 x, ← hcongr_12 x₀]
        have heq2 : ∀ t : ℝ, (fun j ↦ losLinkMatrix p.base src (riAt t)
            angSR.angSI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩)) =
            (fun j ↦ losLinkGain p.base (dist src (riAt t)) *
              (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
                angSR.angSI₂.azR angSR.angSI₂.elR s₂.horiz s₂.vert j *
                star (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
                  angSR.angSI₂.azT angSR.angSI₂.elT UpaPartition.single.horiz
                  UpaPartition.single.vert (⟨0, by simp⟩, ⟨0, by simp⟩)))) := by
          intro t; ext j; rw [losLinkMatrix_apply]; ring
        rw [heq2 x, heq2 x₀]
        refine hbd2.trans ?_
        rw [s₂.card_prod_eq]
        have hK : (M₂ : ℝ) * C₂ ≤ K₂ := by dsimp only [K₂]; linarith
        calc (M₂ : ℝ) * C₂ * ‖losLinkGain p.base (dist src (riAt x)) -
              losLinkGain p.base (dist src (riAt x₀))‖
            ≤ K₂ * (ε / (4 * K₂)) := mul_le_mul hK h2.le (norm_nonneg _) hK₂.le
          _ = ε / 4 := by field_simp
      have hsplit : chSR x Φ₁ Φ₂ - chSR x₀ Φ₁ Φ₂ =
          (scalarLosGain p.base src (rAt x) - scalarLosGain p.base src (rAt x₀)) +
            (InformationTheory.doubleReflectChannel
                (fun j ↦ star (losLinkMatrix p.base (riAt x) (rAt x)
                  angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
                (losLinkMatrix p.base srcI (riAt x) angSR.angI₁I₂ s₂ s₁)
                (fun i ↦ losLinkMatrix p.base src srcI
                  angSR.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
                Φ₁ Φ₂ -
              InformationTheory.doubleReflectChannel
                (fun j ↦ star (losLinkMatrix p.base (riAt x₀) (rAt x₀)
                  angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
                (losLinkMatrix p.base srcI (riAt x₀) angSR.angI₁I₂ s₂ s₁)
                (fun i ↦ losLinkMatrix p.base src srcI
                  angSR.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
                Φ₁ Φ₂) +
            (InformationTheory.singleReflectChannel 0
                (fun i ↦ star (losLinkMatrix p.base srcI (rAt x)
                  angSR.angI₁R UpaPartition.single s₁ (⟨0, by simp⟩, ⟨0, by simp⟩) i))
                (fun i ↦ losLinkMatrix p.base src srcI
                  angSR.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₁ -
              InformationTheory.singleReflectChannel 0
                (fun i ↦ star (losLinkMatrix p.base srcI (rAt x₀)
                  angSR.angI₁R UpaPartition.single s₁ (⟨0, by simp⟩, ⟨0, by simp⟩) i))
                (fun i ↦ losLinkMatrix p.base src srcI
                  angSR.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₁) +
            (InformationTheory.singleReflectChannel 0
                (fun j ↦ star (losLinkMatrix p.base (riAt x) (rAt x)
                  angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
                (fun j ↦ losLinkMatrix p.base src (riAt x)
                  angSR.angSI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₂ -
              InformationTheory.singleReflectChannel 0
                (fun j ↦ star (losLinkMatrix p.base (riAt x₀) (rAt x₀)
                  angSR.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
                (fun j ↦ losLinkMatrix p.base src (riAt x₀)
                  angSR.angSI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₂) := by
        dsimp only [chSR]; ring
      rw [hsplit]
      have h0' :
          ‖scalarLosGain p.base src (rAt x) - scalarLosGain p.base src (rAt x₀)‖ ≤ ε / 4 := by
        rw [scalarLosGain_def, scalarLosGain_def]; exact h0.le
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) hterm2).trans ?_
      refine (add_le_add (add_le_add (norm_add_le _ _) hterm1) le_rfl).trans ?_
      refine (add_le_add (add_le_add (add_le_add h0' hterm12) le_rfl) le_rfl).trans ?_
      linarith
  have hRD_cont : ContinuousOn fRD (Set.Icc x₁ x₂) := by
    refine continuousOn_sSup_unimodularRate (snrRatioR_pos p).le
      (genMultiIrsHopUppGain_nonneg p g.altRelayIrs_pos g.altEndIrs_pos hy₂_pos M₃ M₂) chRD ?_ ?_
    · intro x hx Φ₂ Φ₃ hΦ₂ hΦ₃
      have hxI := hsub hx
      rw [(hlink_eval x hxI).2 Φ₂ Φ₃]
      have hup := norm_genMultiIrsChannelRD_le_upp (g.withRelayDist x hxI.1 hxI.2) p s₂ s₃ angRD
        hΦ₂ hΦ₃
      rw [GeneralRelayGeometry.withRelayDist_altRelayIrs,
        GeneralRelayGeometry.withRelayDist_altEndIrs,
        GeneralRelayGeometry.withRelayDist_destRelayDist] at hup
      refine hup.trans ?_
      exact genMultiIrsHopUppGain_antitoneOn p g.altRelayIrs_pos g.altEndIrs_pos M₃ M₂
        hy₂_pos (sub_pos.mpr hxI.2) (by have hx2 := hx.2; dsimp only [x₂] at hx2; linarith)
    · intro x₀ hx₀ ε hε
      have hc0 : ContinuousAt (fun x ↦ losLinkGain p.base (dist (rAt x) dst)) x₀ :=
        continuousAt_losLinkGain_dist_at' p (2 * g.halfDist) 0 0 0 x₀ (hdist_rAt_dst x₀ hx₀)
      have hc23 : ContinuousAt (fun x ↦ losLinkGain p.base (dist (riAt x) dstI)) x₀ :=
        continuousAt_losLinkGain_dist_at' p (2 * g.halfDist) 0 g.altEndIrs g.altRelayIrs x₀
          (by simpa only [dist_comm] using
            hdist_alt (2 * g.halfDist) g.altEndIrs g.altRelayIrs g.altEndIrs_lt_altRelayIrs.ne x₀)
      have hc2 : ContinuousAt (fun x ↦ losLinkGain p.base (dist (riAt x) dst)) x₀ :=
        continuousAt_losLinkGain_dist_at' p (2 * g.halfDist) 0 0 g.altRelayIrs x₀
          (by simpa only [dist_comm] using
            hdist_alt (2 * g.halfDist) 0 g.altRelayIrs g.altRelayIrs_pos.ne x₀)
      have hc3 : ContinuousAt (fun x ↦ losLinkGain p.base (dist (rAt x) dstI)) x₀ :=
        continuousAt_losLinkGain_dist_at' p (2 * g.halfDist) 0 g.altEndIrs 0 x₀
          (by simpa only [dist_comm] using
            hdist_alt (2 * g.halfDist) g.altEndIrs 0 g.altEndIrs_pos.ne' x₀)
      let C₂₃ : ℝ :=
        (p.base.refGain ^ (1 / 2 : ℝ) / g.altEndIrs ^ (p.base.pathLossExp / 2 : ℝ)) *
          (p.base.refGain ^ (1 / 2 : ℝ) / g.altRelayIrs ^ (p.base.pathLossExp / 2 : ℝ))
      let C₂ : ℝ := p.base.refGain ^ (1 / 2 : ℝ) / g.altRelayIrs ^ (p.base.pathLossExp / 2 : ℝ)
      let C₃ : ℝ := p.base.refGain ^ (1 / 2 : ℝ) / g.altEndIrs ^ (p.base.pathLossExp / 2 : ℝ)
      let K₂₃ : ℝ := (M₃ : ℝ) * (M₂ : ℝ) * C₂₃ + 1
      let K₂ : ℝ := (M₂ : ℝ) * C₂ + 1
      let K₃ : ℝ := (M₃ : ℝ) * C₃ + 1
      have hK₂₃ : 0 < K₂₃ := by positivity
      have hK₂ : 0 < K₂ := by positivity
      have hK₃ : 0 < K₃ := by positivity
      rw [Metric.continuousAt_iff] at hc0 hc23 hc2 hc3
      obtain ⟨δ₀, hδ₀, hd₀⟩ := hc0 (ε / 4) (by linarith)
      obtain ⟨δ₂₃, hδ₂₃, hd₂₃⟩ := hc23 (ε / (4 * K₂₃)) (div_pos hε (by positivity))
      obtain ⟨δ₂, hδ₂, hd₂⟩ := hc2 (ε / (4 * K₂)) (div_pos hε (by positivity))
      obtain ⟨δ₃, hδ₃, hd₃⟩ := hc3 (ε / (4 * K₃)) (div_pos hε (by positivity))
      refine ⟨min (min δ₀ δ₂₃) (min δ₂ δ₃), lt_min (lt_min hδ₀ hδ₂₃) (lt_min hδ₂ hδ₃), ?_⟩
      intro x _ hdx Φ₂ Φ₃ hΦ₂ hΦ₃
      have hdx' : dist x x₀ < min (min δ₀ δ₂₃) (min δ₂ δ₃) := by rwa [Real.dist_eq]
      have h0 : ‖losLinkGain p.base (dist (rAt x) dst) -
          losLinkGain p.base (dist (rAt x₀) dst)‖ < ε / 4 := by
        simpa only [dist_eq_norm] using
          hd₀ (hdx'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have h23 : ‖losLinkGain p.base (dist (riAt x) dstI) -
          losLinkGain p.base (dist (riAt x₀) dstI)‖ < ε / (4 * K₂₃) := by
        simpa only [dist_eq_norm] using
          hd₂₃ (hdx'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have h2 : ‖losLinkGain p.base (dist (riAt x) dst) -
          losLinkGain p.base (dist (riAt x₀) dst)‖ < ε / (4 * K₂) := by
        simpa only [dist_eq_norm] using
          hd₂ (hdx'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have h3 : ‖losLinkGain p.base (dist (rAt x) dstI) -
          losLinkGain p.base (dist (rAt x₀) dstI)‖ < ε / (4 * K₃) := by
        simpa only [dist_eq_norm] using
          hd₃ (hdx'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hdist_rAt_riAt : ∀ t : ℝ, dist (rAt t) (riAt t) = g.altRelayIrs := fun t ↦ by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
        simp [rAt, riAt, Real.dist_eq, Real.sqrt_sq g.altRelayIrs_pos.le]
      have hdist_dstI_dst : dist dstI dst = g.altEndIrs := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
        simp [dstI, dst, Real.sqrt_sq g.altEndIrs_pos.le]
      have hbd23 := norm_doubleReflectChannel_sub_le
        (fun k ↦ star (losLinkMatrix p.base dstI dst
          angRD.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
        (fun j ↦ losLinkMatrix p.base (rAt x₀) (riAt x₀)
          angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
        Φ₂ Φ₃ hΦ₂ hΦ₃
        (fun k j ↦ by
          rw [norm_star, norm_losLinkMatrix, norm_losLinkMatrix, hdist_dstI_dst, hdist_rAt_riAt,
            norm_losLinkGain p.base g.altEndIrs_pos, norm_losLinkGain p.base g.altRelayIrs_pos])
        (losLinkGain p.base (dist (riAt x) dstI)) (losLinkGain p.base (dist (riAt x₀) dstI))
        (fun k j ↦ InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
          angRD.angI₂I₃.azR angRD.angI₂I₃.elR s₃.horiz s₃.vert k *
          star (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
            angRD.angI₂I₃.azT angRD.angI₂I₃.elT s₂.horiz s₂.vert j))
        (fun k j ↦ by rw [norm_mul, norm_star, InformationTheory.norm_upaResponse,
          InformationTheory.norm_upaResponse, mul_one])
      have hcongr_23 : ∀ t : ℝ,
          (fun j ↦ losLinkMatrix p.base (rAt t) (riAt t)
            angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩)) =
          (fun j ↦ InformationTheory.losChannelMatrix (losLinkGain p.base g.altRelayIrs)
            p.base.elemSpacing p.base.wavelength angRD.angRI₂.azR angRD.angRI₂.elR
            angRD.angRI₂.azT angRD.angRI₂.elT s₂.horiz s₂.vert
            UpaPartition.single.horiz UpaPartition.single.vert
            j (⟨0, by simp⟩, ⟨0, by simp⟩)) := by
        intro t; ext j; rw [losLinkMatrix_def, hdist_rAt_riAt]
      have hbd2 := norm_singleReflectChannel_sub_left_le
        (fun j ↦ losLinkMatrix p.base (rAt x₀) (riAt x₀)
          angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
        Φ₂ hΦ₂
        (fun j ↦ by rw [norm_losLinkMatrix, hdist_rAt_riAt,
          norm_losLinkGain p.base g.altRelayIrs_pos])
        (losLinkGain p.base (dist (riAt x) dst)) (losLinkGain p.base (dist (riAt x₀) dst))
        (fun j ↦ InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
          angRD.angI₂D.azR angRD.angI₂D.elR UpaPartition.single.horiz UpaPartition.single.vert
            (⟨0, by simp⟩, ⟨0, by simp⟩) *
          star (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
            angRD.angI₂D.azT angRD.angI₂D.elT s₂.horiz s₂.vert j))
        (fun j ↦ by rw [norm_mul, norm_star, InformationTheory.norm_upaResponse,
          InformationTheory.norm_upaResponse, mul_one])
      have hbd3 := norm_singleReflectChannel_sub_right_le
        (fun k ↦ star (losLinkMatrix p.base dstI dst
          angRD.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
        Φ₃ hΦ₃
        (fun k ↦ by rw [norm_star, norm_losLinkMatrix, hdist_dstI_dst,
          norm_losLinkGain p.base g.altEndIrs_pos])
        (losLinkGain p.base (dist (rAt x) dstI)) (losLinkGain p.base (dist (rAt x₀) dstI))
        (fun k ↦ InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
          angRD.angRI₃.azR angRD.angRI₃.elR s₃.horiz s₃.vert k *
          star (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
            angRD.angRI₃.azT angRD.angRI₃.elT UpaPartition.single.horiz UpaPartition.single.vert
            (⟨0, by simp⟩, ⟨0, by simp⟩)))
        (fun k ↦ by rw [norm_mul, norm_star, InformationTheory.norm_upaResponse,
          InformationTheory.norm_upaResponse, mul_one])
      have hterm23 :
          ‖InformationTheory.doubleReflectChannel
              (fun k ↦ star (losLinkMatrix p.base dstI dst
                angRD.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
              (losLinkMatrix p.base (riAt x) dstI angRD.angI₂I₃ s₃ s₂)
              (fun j ↦ losLinkMatrix p.base (rAt x) (riAt x)
                angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
              Φ₂ Φ₃ -
            InformationTheory.doubleReflectChannel
              (fun k ↦ star (losLinkMatrix p.base dstI dst
                angRD.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
              (losLinkMatrix p.base (riAt x₀) dstI angRD.angI₂I₃ s₃ s₂)
              (fun j ↦ losLinkMatrix p.base (rAt x₀) (riAt x₀)
                angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
              Φ₂ Φ₃‖ ≤ ε / 4 := by
        rw [hcongr_23 x, ← hcongr_23 x₀]
        have heq23 : ∀ t : ℝ, losLinkMatrix p.base (riAt t) dstI angRD.angI₂I₃ s₃ s₂ =
            Matrix.of fun k j ↦ losLinkGain p.base (dist (riAt t) dstI) *
              (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
                angRD.angI₂I₃.azR angRD.angI₂I₃.elR s₃.horiz s₃.vert k *
                star (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
                  angRD.angI₂I₃.azT angRD.angI₂I₃.elT s₂.horiz s₂.vert j)) := by
          intro t; ext k j; rw [Matrix.of_apply, losLinkMatrix_apply]; ring
        rw [heq23 x, heq23 x₀]
        refine hbd23.trans ?_
        rw [s₃.card_prod_eq, s₂.card_prod_eq]
        have hK : (M₃ : ℝ) * (M₂ : ℝ) * C₂₃ ≤ K₂₃ := by dsimp only [K₂₃]; linarith
        calc (M₃ : ℝ) * (M₂ : ℝ) * C₂₃ * ‖losLinkGain p.base (dist (riAt x) dstI) -
              losLinkGain p.base (dist (riAt x₀) dstI)‖
            ≤ K₂₃ * (ε / (4 * K₂₃)) := mul_le_mul hK h23.le (norm_nonneg _) hK₂₃.le
          _ = ε / 4 := by field_simp
      have hterm2 :
          ‖InformationTheory.singleReflectChannel 0
              (fun j ↦ star (losLinkMatrix p.base (riAt x) dst
                angRD.angI₂D UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
              (fun j ↦ losLinkMatrix p.base (rAt x) (riAt x)
                angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₂ -
            InformationTheory.singleReflectChannel 0
              (fun j ↦ star (losLinkMatrix p.base (riAt x₀) dst
                angRD.angI₂D UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
              (fun j ↦ losLinkMatrix p.base (rAt x₀) (riAt x₀)
                angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₂‖ ≤
            ε / 4 := by
        rw [hcongr_23 x, ← hcongr_23 x₀]
        have heq2 : ∀ t : ℝ, (fun j ↦ star (losLinkMatrix p.base (riAt t) dst
            angRD.angI₂D UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j)) =
            (fun j ↦ star (losLinkGain p.base (dist (riAt t) dst) *
              (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
                angRD.angI₂D.azR angRD.angI₂D.elR UpaPartition.single.horiz
                UpaPartition.single.vert (⟨0, by simp⟩, ⟨0, by simp⟩) *
                star (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
                  angRD.angI₂D.azT angRD.angI₂D.elT s₂.horiz s₂.vert j)))) := by
          intro t; ext j; rw [losLinkMatrix_apply]; ring
        rw [heq2 x, heq2 x₀]
        refine hbd2.trans ?_
        rw [s₂.card_prod_eq]
        have hK : (M₂ : ℝ) * C₂ ≤ K₂ := by dsimp only [K₂]; linarith
        calc (M₂ : ℝ) * C₂ * ‖losLinkGain p.base (dist (riAt x) dst) -
              losLinkGain p.base (dist (riAt x₀) dst)‖
            ≤ K₂ * (ε / (4 * K₂)) := mul_le_mul hK h2.le (norm_nonneg _) hK₂.le
          _ = ε / 4 := by field_simp
      have hterm3 :
          ‖InformationTheory.singleReflectChannel 0
              (fun k ↦ star (losLinkMatrix p.base dstI dst
                angRD.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
              (fun k ↦ losLinkMatrix p.base (rAt x) dstI
                angRD.angRI₃ s₃ UpaPartition.single k (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₃ -
            InformationTheory.singleReflectChannel 0
              (fun k ↦ star (losLinkMatrix p.base dstI dst
                angRD.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
              (fun k ↦ losLinkMatrix p.base (rAt x₀) dstI
                angRD.angRI₃ s₃ UpaPartition.single k (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₃‖ ≤
            ε / 4 := by
        have heq3 : ∀ t : ℝ, (fun k ↦ losLinkMatrix p.base (rAt t) dstI
            angRD.angRI₃ s₃ UpaPartition.single k (⟨0, by simp⟩, ⟨0, by simp⟩)) =
            (fun k ↦ losLinkGain p.base (dist (rAt t) dstI) *
              (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
                angRD.angRI₃.azR angRD.angRI₃.elR s₃.horiz s₃.vert k *
                star (InformationTheory.upaResponse p.base.elemSpacing p.base.wavelength
                  angRD.angRI₃.azT angRD.angRI₃.elT UpaPartition.single.horiz
                  UpaPartition.single.vert (⟨0, by simp⟩, ⟨0, by simp⟩)))) := by
          intro t; ext k; rw [losLinkMatrix_apply]; ring
        rw [heq3 x, heq3 x₀]
        refine hbd3.trans ?_
        rw [s₃.card_prod_eq]
        have hK : (M₃ : ℝ) * C₃ ≤ K₃ := by dsimp only [K₃]; linarith
        calc (M₃ : ℝ) * C₃ * ‖losLinkGain p.base (dist (rAt x) dstI) -
              losLinkGain p.base (dist (rAt x₀) dstI)‖
            ≤ K₃ * (ε / (4 * K₃)) := mul_le_mul hK h3.le (norm_nonneg _) hK₃.le
          _ = ε / 4 := by field_simp
      have hsplit : chRD x Φ₂ Φ₃ - chRD x₀ Φ₂ Φ₃ =
          (scalarLosGain p.base (rAt x) dst - scalarLosGain p.base (rAt x₀) dst) +
            (InformationTheory.doubleReflectChannel
                (fun k ↦ star (losLinkMatrix p.base dstI dst
                  angRD.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
                (losLinkMatrix p.base (riAt x) dstI angRD.angI₂I₃ s₃ s₂)
                (fun j ↦ losLinkMatrix p.base (rAt x) (riAt x)
                  angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
                Φ₂ Φ₃ -
              InformationTheory.doubleReflectChannel
                (fun k ↦ star (losLinkMatrix p.base dstI dst
                  angRD.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
                (losLinkMatrix p.base (riAt x₀) dstI angRD.angI₂I₃ s₃ s₂)
                (fun j ↦ losLinkMatrix p.base (rAt x₀) (riAt x₀)
                  angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
                Φ₂ Φ₃) +
            (InformationTheory.singleReflectChannel 0
                (fun j ↦ star (losLinkMatrix p.base (riAt x) dst
                  angRD.angI₂D UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
                (fun j ↦ losLinkMatrix p.base (rAt x) (riAt x)
                  angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₂ -
              InformationTheory.singleReflectChannel 0
                (fun j ↦ star (losLinkMatrix p.base (riAt x₀) dst
                  angRD.angI₂D UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
                (fun j ↦ losLinkMatrix p.base (rAt x₀) (riAt x₀)
                  angRD.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₂) +
            (InformationTheory.singleReflectChannel 0
                (fun k ↦ star (losLinkMatrix p.base dstI dst
                  angRD.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
                (fun k ↦ losLinkMatrix p.base (rAt x) dstI
                  angRD.angRI₃ s₃ UpaPartition.single k (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₃ -
              InformationTheory.singleReflectChannel 0
                (fun k ↦ star (losLinkMatrix p.base dstI dst
                  angRD.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
                (fun k ↦ losLinkMatrix p.base (rAt x₀) dstI
                  angRD.angRI₃ s₃ UpaPartition.single k (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ₃) := by
        dsimp only [chRD]; ring
      rw [hsplit]
      have h0' :
          ‖scalarLosGain p.base (rAt x) dst - scalarLosGain p.base (rAt x₀) dst‖ ≤ ε / 4 := by
        rw [scalarLosGain_def, scalarLosGain_def]; exact h0.le
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) hterm3).trans ?_
      refine (add_le_add (add_le_add (norm_add_le _ _) hterm2) le_rfl).trans ?_
      refine (add_le_add (add_le_add (add_le_add h0' hterm23) le_rfl) le_rfl).trans ?_
      linarith
  obtain ⟨xR, hxR_Ioo, hxR_eq⟩ :=
    intermediate_value_Ioo hx₁₂ (hRD_cont.sub hSR_cont) ⟨hx₁_sign, hx₂_sign⟩
  have hxR_dom : xR ∈ Set.Ioo 0 (2 * g.halfDist) := hsub (Set.Ioo_subset_Icc_self hxR_Ioo)
  refine ⟨xR, hxR_dom, ?_⟩
  rw [(heval xR hxR_dom).1, (heval xR hxR_dom).2]
  linarith [show fRD xR - fSR xR = 0 from hxR_eq]

end RateBalancing

end Papers.arxiv_2105_08495

end
