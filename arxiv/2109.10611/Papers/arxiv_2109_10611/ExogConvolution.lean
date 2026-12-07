module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab and Daniel E. Miller, "Model Reference Adaptive Control with Linear-like
Closed-loop Behavior", arXiv:2109.10611 (v2), https://arxiv.org/abs/2109.10611. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2109_10611.BetterModel
public import Papers.arxiv_2109_10611.SpectralBounds
import Papers.arxiv_2109_10611.GoodModel
import Papers.arxiv_2109_10611.Perturbation
import Papers.arxiv_2109_10611.Setup

/-!
# Section IV: Exponential Convolution Calculus and Causal Exogenous Bounds

This module formalizes the discounted exogenous input convolution sum `exogConvSum`, discrete-time
geometric convolution bounds, and uniform exponential convolution bounds for the causal reference
model output $y^*$, weighted reference output $\overline{y}^*$, filtered disturbance
$\overline{w}$, and composite exogenous envelope $\tilde{w}$ used in the proof of Theorem 1 of
Shahab and Miller (`arXiv:2109.10611v2`).

## Main declarations

- `Papers.arxiv_2109_10611.exogConvSum`: discounted exogenous input convolution sum
  $\sum_{j=t_0}^t \lambda^{t-j}(|r(j)| + |w(j)|)$ appearing in Eq. (34).
- `Papers.arxiv_2109_10611.sum_exp_mul_exogConvSum_le`: geometric convolution bound
  $\sum_{s=k_a}^{t-1} \lambda^{t-1-s} \mathrm{exogConvSum}(r, w, t_0, s + D, \sigma) \le
  \frac{1}{\lambda - \sigma} \mathrm{exogConvSum}(r, w, t_0, t + D, \lambda)$ for
  $0 < \sigma < \lambda$.
- `Papers.arxiv_2109_10611.exists_uniform_exog_conv_bounds`: uniform compact-set convolution
  bounds for $|y^*(s)|$, $|\overline{y}^*(s)|$, $|\overline{w}(s)|$, and $\tilde{w}(s)$ along
  causal trajectories.

## Source correspondence

- Section IV, Proof of Theorem 1 (lines 1533–1547, 1747–1846):
  `Papers.arxiv_2109_10611.exogConvSum`,
  `Papers.arxiv_2109_10611.sum_exp_mul_exogConvSum_le`,
  `Papers.arxiv_2109_10611.exists_uniform_exog_conv_bounds`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

/-! ### Part 1: Discounted Exogenous Input Convolution Sum -/

/-- Discounted exogenous input convolution sum
$\sum_{j=t_0}^t \lambda^{t - j} (|r(j)| + |w(j)|)$ appearing in Theorem 1. -/
@[expose] noncomputable def exogConvSum (r w : ℤ → ℝ) (t₀ t : ℤ) (lam : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc t₀ t, lam ^ (t - j).toNat * (|r j| + |w j|)

theorem exogConvSum_nonneg (r w : ℤ → ℝ) (t₀ t : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ exogConvSum r w t₀ t lam :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hlam _) (by positivity)

theorem exogConvSum_of_lt (r w : ℤ → ℝ) {t₀ t : ℤ} (ht : t < t₀) (lam : ℝ) :
    exogConvSum r w t₀ t lam = 0 := by
  have hemp : Finset.Icc t₀ t = ∅ := Finset.Icc_eq_empty (by omega)
  simp [exogConvSum, hemp]

theorem single_le_exogConvSum (r w : ℤ → ℝ) {t₀ t j : ℤ} (hj : j ∈ Finset.Icc t₀ t)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    lam ^ (t - j).toNat * (|r j| + |w j|) ≤ exogConvSum r w t₀ t lam :=
  Finset.single_le_sum (f := fun k ↦ lam ^ (t - k).toNat * (|r k| + |w k|))
    (fun _ _ ↦ mul_nonneg (pow_nonneg hlam _) (by positivity)) hj

theorem exogConvSum_mono_right (r w : ℤ → ℝ) (t₀ : ℤ) {t₁ t₂ : ℤ} (ht : t₁ ≤ t₂)
    {lam : ℝ} (hlam0 : 0 < lam) :
    exogConvSum r w t₀ t₁ lam ≤ (1 / lam) ^ (t₂ - t₁).toNat * exogConvSum r w t₀ t₂ lam := by
  have hsub : Finset.Icc t₀ t₁ ⊆ Finset.Icc t₀ t₂ := Finset.Icc_subset_Icc_right ht
  rw [exogConvSum, exogConvSum, Finset.mul_sum]
  have hstep :
      ∑ j ∈ Finset.Icc t₀ t₁, lam ^ (t₁ - j).toNat * (|r j| + |w j|) ≤
      ∑ j ∈ Finset.Icc t₀ t₁, (1 / lam) ^ (t₂ - t₁).toNat *
        (lam ^ (t₂ - j).toNat * (|r j| + |w j|)) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 := Finset.mem_Icc.mp hj
    have hexp : (t₂ - j).toNat = (t₂ - t₁).toNat + (t₁ - j).toNat := by omega
    rw [hexp, pow_add, ← mul_assoc, ← mul_assoc,
      one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hlam0.ne'), one_mul]
  exact hstep.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)

private lemma nat_succ_mul_pow_le_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * r ^ k ≤ 1 / (1 - r) := by
  have h1 : ((k + 1 : ℕ) : ℝ) * r ^ k = ∑ _j ∈ Finset.range (k + 1), r ^ k := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ∑ _j ∈ Finset.range (k + 1), r ^ k ≤ ∑ j ∈ Finset.range (k + 1), r ^ j := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact pow_le_pow_of_le_one hr0 hr1.le hj_le
  have h3 : ∑ j ∈ Finset.range (k + 1), r ^ j ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne]
    have hpos : 0 < 1 - r := sub_pos.mpr hr1
    have hrewrite : (r ^ (k + 1) - 1) / (r - 1) = (1 - r ^ (k + 1)) / (1 - r) := by
      have hne1 : 1 - r ≠ 0 := hpos.ne'
      have hne2 : r - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hrewrite]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (k + 1)]) hpos.le
  exact h1.le.trans (h2.trans h3)

private lemma nat_succ_mul_pow_le_pow {σ σ_y : ℝ} (hσ0 : 0 < σ) (hσy : σ < σ_y) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * σ ^ k ≤ (σ_y / (σ_y - σ)) * σ_y ^ k := by
  have hσy0 : 0 < σ_y := hσ0.trans hσy
  have hr0 : 0 ≤ σ / σ_y := div_nonneg hσ0.le hσy0.le
  have hr1 : σ / σ_y < 1 := (div_lt_one hσy0).mpr hσy
  have hgeom := nat_succ_mul_pow_le_geom hr0 hr1 k
  have hpow_eq : σ ^ k = (σ / σ_y) ^ k * σ_y ^ k := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hσy0.ne')]
  have h1sub_eq : 1 / (1 - σ / σ_y) = σ_y / (σ_y - σ) := by
    have h1 : σ_y ≠ 0 := hσy0.ne'
    have h2 : σ_y - σ ≠ 0 := (sub_pos.mpr hσy).ne'
    field_simp
  rw [hpow_eq, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hgeom (pow_nonneg hσy0.le k)).trans_eq (by rw [h1sub_eq])

/-- Geometric convolution bound:
$\sum_{s=k_a}^{t-1} \lambda^{t-1-s} \mathrm{exogConvSum}(r, w, t_0, s + D, \sigma) \le
\frac{1}{\lambda - \sigma} \mathrm{exogConvSum}(r, w, t_0, t + D, \lambda)$. -/
theorem sum_exp_mul_exogConvSum_le (r w : ℤ → ℝ) (t₀ ka t : ℤ)
    (D : ℕ) {σ lam : ℝ} (hσ0 : 0 < σ) (hσlam : σ < lam) :
    ∑ s ∈ Finset.Ico ka t, lam ^ (t - 1 - s).toNat * exogConvSum r w t₀ (s + D) σ ≤
      (1 / (lam - σ)) * exogConvSum r w t₀ (t + D) lam := by
  have hlam0 : 0 < lam := hσ0.trans hσlam
  have hswap :
      ∑ s ∈ Finset.Ico ka t, lam ^ (t - 1 - s).toNat * exogConvSum r w t₀ (s + D) σ =
        ∑ j ∈ Finset.Icc t₀ (t + D),
          (∑ s ∈ (Finset.Ico ka t).filter (fun s ↦ j ≤ s + D),
            lam ^ (t - 1 - s).toNat * σ ^ (s + D - j).toNat) * (|r j| + |w j|) := by
    simp only [exogConvSum, Finset.mul_sum]
    rw [Finset.sum_comm']
    · refine Finset.sum_congr (s₁ := Finset.Icc t₀ (t + D)) (s₂ := Finset.Icc t₀ (t + D)) rfl
        fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr (s₁ := _) (s₂ := _) rfl fun s _ ↦ by ring
    · intro s j
      simp only [Finset.mem_Ico, Finset.mem_Icc, Finset.mem_filter]
      omega
  rw [hswap, exogConvSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_le : j ≤ t + D := (Finset.mem_Icc.mp hj).2
  let S_idx := (Finset.Ico ka t).filter (fun s ↦ j ≤ s + D)
  have hgeom :
      ∑ s ∈ S_idx, lam ^ (t - 1 - s).toNat * σ ^ (s + D - j).toNat ≤
      (1 / (lam - σ)) * lam ^ (t + D - j).toNat := by
    have hrewrite :
        ∑ s ∈ S_idx, lam ^ (t - 1 - s).toNat * σ ^ (s + D - j).toNat =
          (lam ^ (t + D - j).toNat / lam) *
            ∑ s ∈ S_idx, (σ / lam) ^ (s + D - j).toNat := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr (s₁ := S_idx) (s₂ := S_idx) rfl fun s hs ↦ ?_
      have hs' := Finset.mem_filter.mp hs
      have hs_ico := Finset.mem_Ico.mp hs'.1
      have h1 : 0 ≤ t - 1 - s := by linarith [hs_ico.1, hs_ico.2]
      have h2 : 0 ≤ s + (D : ℤ) - j := by linarith [hs'.2]
      have h3 : 0 ≤ t + (D : ℤ) - j := by linarith [hj_le]
      have hsum_eq : (t + (D : ℤ) - j).toNat =
          (t - 1 - s).toNat + (s + (D : ℤ) - j).toNat + 1 := by
        zify
        rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3]
        ring
      have hpow_lam : lam ^ (t + D - j).toNat =
          lam ^ (t - 1 - s).toNat * lam ^ (s + D - j).toNat * lam := by
        rw [hsum_eq, pow_add, pow_add, pow_one]
      rw [hpow_lam, div_pow]
      have hne1 : lam ≠ 0 := hlam0.ne'
      have hne2 : lam ^ (s + D - j).toNat ≠ 0 := pow_ne_zero _ hlam0.ne'
      field_simp
    rw [hrewrite]
    let K_max : ℕ := (t + D - j).toNat + 1
    have hmap : ∀ s ∈ S_idx, (s + D - j).toNat ∈ Finset.range K_max := by
      intro s hs
      have hs' := Finset.mem_filter.mp hs
      have hs_ico := Finset.mem_Ico.mp hs'.1
      rw [Finset.mem_range]
      have h2 : 0 ≤ s + (D : ℤ) - j := by linarith [hs'.2]
      have h3 : 0 ≤ t + (D : ℤ) - j := by linarith [hj_le]
      dsimp only [K_max]
      zify
      rw [Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3]
      linarith [hs_ico.2]
    have hinj : Set.InjOn (fun s ↦ (s + D - j).toNat) (S_idx : Set ℤ) := by
      intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have h1 : 0 ≤ s₁ + (D : ℤ) - j := by linarith [(Finset.mem_filter.mp hs₁).2]
      have h2 : 0 ≤ s₂ + (D : ℤ) - j := by linarith [(Finset.mem_filter.mp hs₂).2]
      have heqZ : ((s₁ + (D : ℤ) - j).toNat : ℤ) = ((s₂ + (D : ℤ) - j).toNat : ℤ) :=
        congr_arg Nat.cast heq
      rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at heqZ
      linarith
    have hsum_img :
        ∑ s ∈ S_idx, (σ / lam) ^ (s + D - j).toNat =
          ∑ a ∈ S_idx.image (fun s ↦ (s + D - j).toNat), (σ / lam) ^ a :=
      (Finset.sum_image hinj).symm
    have hsum_sub :
        ∑ s ∈ S_idx, (σ / lam) ^ (s + D - j).toNat ≤
          ∑ m ∈ Finset.range K_max, (σ / lam) ^ m := by
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
        fun a _ _ ↦ pow_nonneg (div_nonneg hσ0.le hlam0.le) a
    have hratio_lt : σ / lam < 1 := (div_lt_one hlam0).mpr hσlam
    have hgeom_sum : ∑ m ∈ Finset.range K_max, (σ / lam) ^ m ≤ 1 / (1 - σ / lam) := by
      rw [geom_sum_eq hratio_lt.ne K_max]
      have hpos : 0 < 1 - σ / lam := sub_pos.mpr hratio_lt
      have hrew : ((σ / lam) ^ K_max - 1) / (σ / lam - 1) =
          (1 - (σ / lam) ^ K_max) / (1 - σ / lam) := by
        have hne1 : 1 - σ / lam ≠ 0 := hpos.ne'
        have hne2 : σ / lam - 1 ≠ 0 := by linarith
        have hne3 : σ - lam ≠ 0 := by linarith
        field_simp
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right
        (by linarith [pow_nonneg (div_nonneg hσ0.le hlam0.le) K_max]) hpos.le
    have hcomb := hsum_sub.trans hgeom_sum
    have hpref_nonneg : 0 ≤ lam ^ (t + D - j).toNat / lam := by positivity
    calc
      (lam ^ (t + D - j).toNat / lam) * ∑ s ∈ S_idx, (σ / lam) ^ (s + D - j).toNat
        ≤ (lam ^ (t + D - j).toNat / lam) * (1 / (1 - σ / lam)) :=
          mul_le_mul_of_nonneg_left hcomb hpref_nonneg
      _ = (1 / (lam - σ)) * lam ^ (t + D - j).toNat := by
          have hne_lam : lam ≠ 0 := hlam0.ne'
          have hne_sub : lam - σ ≠ 0 := (sub_pos.mpr hσlam).ne'
          field_simp
  calc
    (∑ s ∈ S_idx, lam ^ (t - 1 - s).toNat * σ ^ (s + D - j).toNat) * (|r j| + |w j|)
      ≤ ((1 / (lam - σ)) * lam ^ (t + D - j).toNat) * (|r j| + |w j|) :=
        mul_le_mul_of_nonneg_right hgeom (by positivity)
    _ = (1 / (lam - σ)) * (lam ^ (t + D - j).toNat * (|r j| + |w j|)) := by ring

/-! ### Part 2: Reference-Model and Filtered-Disturbance Convolution Bounds -/

private noncomputable def refStateVec (n' : ℕ) (yStar : ℤ → ℝ) (t : ℤ) :
    EuclideanSpace ℝ (Fin n') :=
  WithLp.toLp 2 fun idx : Fin n' ↦ yStar (t - idx.1)

private lemma refStateVec_apply (n' : ℕ) (yStar : ℤ → ℝ) (t : ℤ) (idx : Fin n') :
    (refStateVec n' yStar t).ofLp idx = yStar (t - idx.1) :=
  rfl

private lemma abs_yStar_le_norm_refStateVec {n' : ℕ} (hn' : 1 ≤ n') (yStar : ℤ → ℝ) (t : ℤ) :
    |yStar t| ≤ ‖refStateVec n' yStar t‖ := by
  have h := abs_ofLp_le_norm (refStateVec n' yStar t) ⟨0, hn'⟩
  simpa [refStateVec_apply] using h

private lemma refStateVec_eq_zero_of_causal {n' d : ℕ} {yStar : ℤ → ℝ} {t₀ : ℤ}
    (hyStar : ∀ s < t₀ + d, yStar s = 0) :
    refStateVec n' yStar (t₀ + d - 1) = 0 := by
  ext idx
  simp only [refStateVec_apply, WithLp.ofLp_zero, Pi.zero_apply]
  exact hyStar _ (by omega)

private lemma refStateVec_add_one {n' d : ℕ} (hn' : 1 ≤ n') (ref : RefModelParams n' d)
    (yStar : ℤ → ℝ) (t : ℤ) :
    refStateVec n' yStar (t + 1) =
      matMulVec (errorFilterMat ref) (refStateVec n' yStar t) +
        weightedOutput ref yStar (t + 1) • stdBasisVec n' ⟨0, by omega⟩ := by
  ext idx
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    matMulVec_ofLp, Matrix.mulVec, dotProduct, refStateVec_apply,
    stdBasisVec_apply, Fin.ext_iff]
  simp_rw [errorFilterMat_apply]
  by_cases hi0 : idx.1 = 0
  · simp only [hi0, ↓reduceIte, mul_one, Nat.cast_zero, sub_zero]
    rw [weightedOutput_eq]
    have hsum : ∑ j : Fin n', -ref.l j * yStar (t - j.1) =
        -(∑ j : Fin n', ref.l j * yStar (t + 1 - (j.1 + 1))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun j _ ↦ ?_
      have harg : t + 1 - ((j.1 : ℤ) + 1) = t - (j.1 : ℤ) := by ring
      simp only [harg]
      ring
    rw [hsum]
    ring
  · simp only [hi0, ↓reduceIte, mul_zero, add_zero]
    have hsub : t + 1 - (idx.1 : ℤ) = t - ((idx.1 - 1 : ℕ) : ℤ) := by omega
    rw [hsub]
    have huniq : ∑ j : Fin n',
        (if j.1 + 1 = idx.1 then (1 : ℝ) else 0) * yStar (t - j.1) =
        yStar (t - ((idx.1 - 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_eq_single ⟨idx.1 - 1, by omega⟩]
      · have hj1 : idx.1 - 1 + 1 = idx.1 := by omega
        simp [hj1]
      · intro j _ hjne
        have hj1 : j.1 + 1 ≠ idx.1 := fun h ↦ hjne (Fin.ext (by dsimp; omega))
        simp [hj1]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    exact huniq.symm

private lemma exists_errorFilterMat_pow_bound {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hn' : 1 ≤ n') {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d) (hrefL : HasRootsInOpenUnitDisk (refPolyL ref))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1) :
    ∃ γ_l : ℝ, 1 ≤ γ_l ∧
      ∀ k : ℕ, matOpNorm (errorFilterMat ref ^ k) ≤ γ_l * σ ^ k := by
  obtain ⟨θ_ex, hθ_ex⟩ := hSab.2.1
  have hIco := (spectralRadiusBound_mem_Ico hn hd hn' hSab hrefL).1
  have hspec : ∀ μ ∈ spectrum ℂ ((errorFilterMat ref).map Complex.ofRealHom),
      ‖μ‖ ≤ spectralRadiusBound S_ab ref := by
    intro μ hμ
    have hL : Polynomial.aeval μ (refPolyL ref) = 0 := spectrum_errorFilterMat_subset hn' ref hμ
    refine le_csSup ?_ (Set.mem_union_right _ ⟨θ_ex, μ, hθ_ex, Or.inr hL, rfl⟩)
    refine ⟨1, ?_⟩
    intro r hmem
    rcases (Set.mem_union _ _ _).mp hmem with h0 | h1
    · rw [Set.mem_singleton_iff.mp h0]
      norm_num
    · rcases h1 with ⟨θ, ν, hθ, hroot, hr⟩
      rw [hr]
      exact Or.elim hroot
        (fun hB ↦ ((hSab.2.2.1 θ hθ).2 ν hB).le)
        (fun hL' ↦ (hrefL ν hL').le)
  obtain ⟨γ_l, hγ_l, hbound⟩ :=
    exists_uniform_pow_bound_of_isCompact isCompact_singleton hIco
      (by rintro _ rfl μ hμ; exact hspec μ hμ) hσ
  exact ⟨γ_l, hγ_l, fun k ↦ hbound (errorFilterMat ref) rfl k⟩

private lemma abs_weightedOutput_yStar_le_conv {n' d : ℕ}
    (ref : RefModelParams n' d) {yStar r : ℤ → ℝ} {t₀ : ℤ}
    (hr : ∀ s < t₀, r s = 0) (hyStar : ∀ s < t₀ + d, yStar s = 0)
    (href : ∀ s ≥ t₀ + d, SatisfiesRefModel ref yStar r s)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    let H := 1 + ∑ i ∈ Finset.range (n' - d + 1), |ref.hCoeff i|
    ∀ s : ℤ, |weightedOutput ref yStar s| ≤
      (H * (1 / σ) ^ max n' d) * ∑ j ∈ Finset.Icc t₀ s, σ ^ (s - j).toNat * |r j| := by
  intro H s
  by_cases hs : s < t₀ + d
  · have hw0 : weightedOutput ref yStar s = 0 := by
      rw [weightedOutput_eq, hyStar s hs, zero_add]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hyStar (s - (j.1 + 1)) (by omega), mul_zero]
    rw [hw0, abs_zero]
    exact mul_nonneg
      (mul_nonneg
        (by
          dsimp [H]
          linarith [Finset.sum_nonneg (s := Finset.range (n' - d + 1)) fun i _ ↦
            abs_nonneg (ref.hCoeff i)])
        (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hσ0.le _) (abs_nonneg _))
  · push Not at hs
    rw [(satisfiesRefModel_iff ref yStar r s).mp (href s hs)]
    have h1 : |∑ i ∈ Finset.range (n' - d + 1), ref.hCoeff i * r (s - d - i)| ≤
        ∑ i ∈ Finset.range (n' - d + 1), |ref.hCoeff i| * |r (s - d - i)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
    have h2 : ∑ i ∈ Finset.range (n' - d + 1), |ref.hCoeff i| * |r (s - d - i)| ≤
        ∑ i ∈ Finset.range (n' - d + 1),
          |ref.hCoeff i| *
            ((1 / σ) ^ max n' d * ∑ j ∈ Finset.Icc t₀ s, σ ^ (s - j).toNat * |r j|) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_lt : i < n' - d + 1 := Finset.mem_range.mp hi
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases hsd : s - (d : ℤ) - (i : ℤ) < t₀
      · rw [hr _ hsd, abs_zero]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hσ0.le _) (abs_nonneg _))
      · push Not at hsd
        have hmem : s - (d : ℤ) - (i : ℤ) ∈ Finset.Icc t₀ s := Finset.mem_Icc.mpr ⟨hsd, by omega⟩
        have hpow_le : (1 : ℝ) ≤ (1 / σ) ^ max n' d * σ ^ (s - (s - (d : ℤ) - (i : ℤ))).toNat := by
          have hdiff : s - (s - (d : ℤ) - (i : ℤ)) = ((d + i : ℕ) : ℤ) := by
            push_cast
            ring
          rw [hdiff, Int.toNat_natCast, one_div, inv_pow]
          have hle_exp : d + i ≤ max n' d := by omega
          have hpow_mono : σ ^ max n' d ≤ σ ^ (d + i) :=
            pow_le_pow_of_le_one hσ0.le hσ1 hle_exp
          rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hσ0 (max n' d))]
          linarith
        calc
          |r (s - d - i)| = 1 * |r (s - d - i)| := (one_mul _).symm
          _ ≤ ((1 / σ) ^ max n' d * σ ^ (s - (s - (d : ℤ) - (i : ℤ))).toNat) * |r (s - d - i)| :=
              mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
          _ = (1 / σ) ^ max n' d * (σ ^ (s - (s - (d : ℤ) - (i : ℤ))).toNat * |r (s - d - i)|) := by
              ring
          _ ≤ (1 / σ) ^ max n' d * ∑ j ∈ Finset.Icc t₀ s, σ ^ (s - j).toNat * |r j| :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun k ↦ σ ^ (s - k).toNat * |r k|)
                  (fun _ _ ↦ mul_nonneg (pow_nonneg hσ0.le _) (abs_nonneg _)) hmem)
                (by positivity)
    have hsum_pull :
        ∑ i ∈ Finset.range (n' - d + 1),
          |ref.hCoeff i| *
            ((1 / σ) ^ max n' d * ∑ j ∈ Finset.Icc t₀ s, σ ^ (s - j).toNat * |r j|) =
        (∑ i ∈ Finset.range (n' - d + 1), |ref.hCoeff i|) *
          ((1 / σ) ^ max n' d * ∑ j ∈ Finset.Icc t₀ s, σ ^ (s - j).toNat * |r j|) :=
      (Finset.sum_mul _ _ _).symm
    have hH_le : ∑ i ∈ Finset.range (n' - d + 1), |ref.hCoeff i| ≤ H := by
      dsimp [H]
      linarith
    calc
      |∑ i ∈ Finset.range (n' - d + 1), ref.hCoeff i * r (s - d - i)|
        ≤ (∑ i ∈ Finset.range (n' - d + 1), |ref.hCoeff i|) *
            ((1 / σ) ^ max n' d * ∑ j ∈ Finset.Icc t₀ s, σ ^ (s - j).toNat * |r j|) :=
          h1.trans (h2.trans_eq hsum_pull)
      _ ≤ H * ((1 / σ) ^ max n' d * ∑ j ∈ Finset.Icc t₀ s, σ ^ (s - j).toNat * |r j|) :=
          mul_le_mul_of_nonneg_right hH_le
            (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hσ0.le _) (abs_nonneg _)))
      _ = (H * (1 / σ) ^ max n' d) * ∑ j ∈ Finset.Icc t₀ s, σ ^ (s - j).toNat * |r j| := by ring

private lemma abs_yStar_le_conv {n' d : ℕ} (hn' : 1 ≤ n')
    (ref : RefModelParams n' d)
    {γ_l σ σ_y : ℝ} (hγ_l : 1 ≤ γ_l) (hσ0 : 0 < σ) (hσy : σ < σ_y) (hσy1 : σ_y ≤ 1)
    (hpow : ∀ k : ℕ, matOpNorm (errorFilterMat ref ^ k) ≤ γ_l * σ ^ k)
    {yStar r : ℤ → ℝ} {t₀ : ℤ}
    (hr : ∀ s < t₀, r s = 0) (hyStar : ∀ s < t₀ + d, yStar s = 0)
    (href : ∀ s ≥ t₀ + d, SatisfiesRefModel ref yStar r s) :
    let H := 1 + ∑ i ∈ Finset.range (n' - d + 1), |ref.hCoeff i|
    let C₀ := H * (1 / σ) ^ max n' d
    let C_y := γ_l * C₀ * (σ_y / (σ_y - σ)) + C₀
    (∀ s : ℤ, |yStar s| ≤ C_y * ∑ j ∈ Finset.Icc t₀ s, σ_y ^ (s - j).toNat * |r j|) ∧
      (∀ s : ℤ, |weightedOutput ref yStar s| ≤
        C_y * ∑ j ∈ Finset.Icc t₀ s, σ_y ^ (s - j).toNat * |r j|) := by
  have hσ1 : σ < 1 := lt_of_lt_of_le hσy hσy1
  have hσy0 : 0 < σ_y := hσ0.trans hσy
  let H := 1 + ∑ i ∈ Finset.range (n' - d + 1), |ref.hCoeff i|
  let C₀ := H * (1 / σ) ^ max n' d
  have hH_pos : 0 < H := by
    have : 0 ≤ ∑ i ∈ Finset.range (n' - d + 1), |ref.hCoeff i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hC₀_pos : 0 < C₀ := by positivity
  let C_y := γ_l * C₀ * (σ_y / (σ_y - σ)) + C₀
  have hC_y_pos : 0 < C_y := by
    have : 0 < σ_y - σ := sub_pos.mpr hσy
    positivity
  have hwy := abs_weightedOutput_yStar_le_conv ref hr hyStar href hσ0 hσ1.le
  have hwy_y : ∀ s : ℤ, |weightedOutput ref yStar s| ≤
      C₀ * ∑ j ∈ Finset.Icc t₀ s, σ_y ^ (s - j).toNat * |r j| := by
    intro s
    refine (hwy s).trans (mul_le_mul_of_nonneg_left ?_ hC₀_pos.le)
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hσ0.le hσy.le _) (abs_nonneg _)
  refine ⟨?_, ?_⟩
  · intro s
    by_cases hs : s < t₀ + d
    · rw [hyStar s hs, abs_zero]
      exact mul_nonneg hC_y_pos.le
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hσy0.le _) (abs_nonneg _))
    · push Not at hs
      let τ : ℤ := t₀ + d - 1
      have hτs : τ ≤ s := by omega
      have hduh := ltv_duhamel_solution (fun _ ↦ errorFilterMat ref)
        (refStateVec n' yStar)
        (fun j ↦ weightedOutput ref yStar (j + 1) • stdBasisVec n' ⟨0, by omega⟩)
        hτs (fun j _ ↦ refStateVec_add_one hn' ref yStar j)
      rw [refStateVec_eq_zero_of_causal hyStar, map_zero, zero_add] at hduh
      have hnorm_s : ‖refStateVec n' yStar s‖ ≤
          ∑ j ∈ Finset.Ico τ s,
            γ_l * σ ^ (s - (j + 1)).toNat * |weightedOutput ref yStar (j + 1)| := by
        rw [hduh]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hj_le : j + 1 ≤ s := (Finset.mem_Ico.mp hj).2
        rw [stateTransitionMatrix_const (errorFilterMat ref) hj_le]
        change ‖matMulVec (errorFilterMat ref ^ (s - (j + 1)).toNat)
          (weightedOutput ref yStar (j + 1) • stdBasisVec n' ⟨0, by omega⟩)‖ ≤ _
        calc
          ‖matMulVec (errorFilterMat ref ^ (s - (j + 1)).toNat)
              (weightedOutput ref yStar (j + 1) • stdBasisVec n' ⟨0, by omega⟩)‖
            ≤ matOpNorm (errorFilterMat ref ^ (s - (j + 1)).toNat) *
                ‖weightedOutput ref yStar (j + 1) • stdBasisVec n' ⟨0, by omega⟩‖ :=
              norm_matMulVec_le _ _
          _ ≤ (γ_l * σ ^ (s - (j + 1)).toNat) * |weightedOutput ref yStar (j + 1)| := by
              rw [norm_smul, Real.norm_eq_abs, norm_stdBasisVec, mul_one]
              exact mul_le_mul_of_nonneg_right (hpow _) (abs_nonneg _)
      have h1 :
          ∑ j ∈ Finset.Ico τ s,
            γ_l * σ ^ (s - (j + 1)).toNat * |weightedOutput ref yStar (j + 1)| ≤
          ∑ j ∈ Finset.Ico τ s,
            γ_l * σ ^ (s - (j + 1)).toNat *
              (C₀ * ∑ m ∈ Finset.Icc t₀ (j + 1), σ ^ (j + 1 - m).toNat * |r m|) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hwy (j + 1)) (by positivity)
      have hswap :
          ∑ j ∈ Finset.Ico τ s,
            γ_l * σ ^ (s - (j + 1)).toNat *
              (C₀ * ∑ m ∈ Finset.Icc t₀ (j + 1), σ ^ (j + 1 - m).toNat * |r m|) =
          ∑ m ∈ Finset.Icc t₀ s,
            ((Finset.Ico τ s).filter (fun j ↦ m ≤ j + 1)).card *
              (γ_l * C₀ * (σ ^ (s - m).toNat * |r m|)) := by
        have h1_eq :
            ∑ j ∈ Finset.Ico τ s,
              γ_l * σ ^ (s - (j + 1)).toNat *
                (C₀ * ∑ m ∈ Finset.Icc t₀ (j + 1), σ ^ (j + 1 - m).toNat * |r m|) =
            ∑ j ∈ Finset.Ico τ s,
              ∑ m ∈ Finset.Icc t₀ s,
                if m ≤ j + 1 then γ_l * C₀ * (σ ^ (s - m).toNat * |r m|) else 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j + 1 ≤ s := (Finset.mem_Ico.mp hj).2
          have hsub_sum :
              ∑ m ∈ Finset.Icc t₀ (j + 1),
                (if m ≤ j + 1 then γ_l * C₀ * (σ ^ (s - m).toNat * |r m|) else 0) =
              ∑ m ∈ Finset.Icc t₀ s,
                (if m ≤ j + 1 then γ_l * C₀ * (σ ^ (s - m).toNat * |r m|) else 0) :=
            Finset.sum_subset (Finset.Icc_subset_Icc_right hj_le) fun m hm hnot ↦ by
              simp only [Finset.mem_Icc] at hm hnot
              have hm_gt : ¬m ≤ j + 1 := by omega
              simp [hm_gt]
          have hterm_eq : ∀ m ∈ Finset.Icc t₀ (j + 1),
              (if m ≤ j + 1 then γ_l * C₀ * (σ ^ (s - m).toNat * |r m|) else (0 : ℝ)) =
              γ_l * C₀ * (σ ^ (s - m).toNat * |r m|) := by
            intro m hm
            have hm_le : m ≤ j + 1 := (Finset.mem_Icc.mp hm).2
            simp [hm_le]
          rw [← hsub_sum]
          calc
            γ_l * σ ^ (s - (j + 1)).toNat *
                (C₀ * ∑ m ∈ Finset.Icc t₀ (j + 1), σ ^ (j + 1 - m).toNat * |r m|)
              = γ_l * σ ^ (s - (j + 1)).toNat *
                  (∑ m ∈ Finset.Icc t₀ (j + 1), C₀ * (σ ^ (j + 1 - m).toNat * |r m|)) := by
                rw [Finset.mul_sum]
            _ = ∑ m ∈ Finset.Icc t₀ (j + 1),
                  γ_l * σ ^ (s - (j + 1)).toNat * (C₀ * (σ ^ (j + 1 - m).toNat * |r m|)) :=
                Finset.mul_sum _ _ _
            _ = ∑ m ∈ Finset.Icc t₀ (j + 1),
                  if m ≤ j + 1 then γ_l * C₀ * (σ ^ (s - m).toNat * |r m|) else 0 := by
                refine Finset.sum_congr rfl fun m hm ↦ ?_
                rw [hterm_eq m hm]
                have hm_le : m ≤ j + 1 := (Finset.mem_Icc.mp hm).2
                have h0_1 : 0 ≤ s - (j + 1) := by linarith [hj_le]
                have h0_2 : 0 ≤ j + 1 - m := by linarith [hm_le]
                have h0_3 : 0 ≤ s - m := by linarith [hj_le, hm_le]
                have hexp : (s - m).toNat = (s - (j + 1)).toNat + (j + 1 - m).toNat := by
                  zify
                  rw [Int.toNat_of_nonneg h0_1, Int.toNat_of_nonneg h0_2, Int.toNat_of_nonneg h0_3]
                  ring
                rw [hexp, pow_add]
                ring
        rw [h1_eq, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hterm_le :
          ∑ m ∈ Finset.Icc t₀ s,
            ((Finset.Ico τ s).filter (fun j ↦ m ≤ j + 1)).card *
              (γ_l * C₀ * (σ ^ (s - m).toNat * |r m|)) ≤
          (γ_l * C₀ * (σ_y / (σ_y - σ))) *
            ∑ m ∈ Finset.Icc t₀ s, σ_y ^ (s - m).toNat * |r m| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_icc := Finset.mem_Icc.mp hm
        have hsub_ico : (Finset.Ico τ s).filter (fun j ↦ m ≤ j + 1) ⊆
            Finset.Ico (m - 1) s := by
          intro j hj
          have hj' := Finset.mem_filter.mp hj
          have hj_ico := Finset.mem_Ico.mp hj'.1
          exact Finset.mem_Ico.mpr ⟨by omega, hj_ico.2⟩
        have hcard1 : (((Finset.Ico τ s).filter (fun j ↦ m ≤ j + 1)).card : ℝ) ≤
            ((s - m).toNat + 1 : ℕ) := by
          have hc : ((Finset.Ico τ s).filter (fun j ↦ m ≤ j + 1)).card ≤
              (Finset.Ico (m - 1) s).card := Finset.card_le_card hsub_ico
          rw [Int.card_Ico] at hc
          exact_mod_cast (hc.trans (by omega : (s - (m - 1)).toNat ≤ (s - m).toNat + 1))
        have hpoly := nat_succ_mul_pow_le_pow hσ0 hσy (s - m).toNat
        calc
          (((Finset.Ico τ s).filter (fun j ↦ m ≤ j + 1)).card : ℝ) *
              (γ_l * C₀ * (σ ^ (s - m).toNat * |r m|))
            ≤ (((s - m).toNat + 1 : ℕ) : ℝ) *
                (γ_l * C₀ * (σ ^ (s - m).toNat * |r m|)) :=
              mul_le_mul_of_nonneg_right hcard1 (by positivity)
          _ = (γ_l * C₀ * |r m|) * ((((s - m).toNat + 1 : ℕ) : ℝ) * σ ^ (s - m).toNat) := by
              ring
          _ ≤ (γ_l * C₀ * |r m|) * ((σ_y / (σ_y - σ)) * σ_y ^ (s - m).toNat) :=
              mul_le_mul_of_nonneg_left hpoly (by positivity)
          _ = (γ_l * C₀ * (σ_y / (σ_y - σ))) * (σ_y ^ (s - m).toNat * |r m|) := by ring
      have hC_le : γ_l * C₀ * (σ_y / (σ_y - σ)) ≤ C_y := by
        dsimp [C_y]
        linarith
      exact (abs_yStar_le_norm_refStateVec hn' yStar s).trans
        (hnorm_s.trans (h1.trans (hswap.le.trans (hterm_le.trans
          (mul_le_mul_of_nonneg_right hC_le
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hσy0.le _) (abs_nonneg _)))))))
  · intro s
    have hC0_le : C₀ ≤ C_y := by
      dsimp [C_y]
      have : 0 < σ_y - σ := sub_pos.mpr hσy
      linarith [show 0 ≤ γ_l * C₀ * (σ_y / (σ_y - σ)) by positivity]
    exact (hwy_y s).trans (mul_le_mul_of_nonneg_right hC0_le
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hσy0.le _) (abs_nonneg _)))

private lemma abs_filteredDisturbance_le_conv {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (w : ℤ → ℝ) {t₀ : ℤ}
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {s : ℤ} (hs : t₀ - 1 ≤ s) :
    |filteredDisturbance θ ref w s| ≤
      ((1 + ∑ k ∈ Finset.range d, |divCoeffF θ ref k|) * (1 / σ) ^ d) *
        ∑ j ∈ Finset.Icc t₀ (s + d), σ ^ (s + d - j).toNat * |w j| := by
  let F := 1 + ∑ k ∈ Finset.range d, |divCoeffF θ ref k|
  rw [filteredDisturbance]
  have h1 : |∑ k ∈ Finset.range d, divCoeffF θ ref k * w (s + d - k)| ≤
      ∑ k ∈ Finset.range d, |divCoeffF θ ref k| * |w (s + d - k)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
  have h2 : ∑ k ∈ Finset.range d, |divCoeffF θ ref k| * |w (s + d - k)| ≤
      ∑ k ∈ Finset.range d,
        |divCoeffF θ ref k| *
          ((1 / σ) ^ d * ∑ j ∈ Finset.Icc t₀ (s + d), σ ^ (s + d - j).toNat * |w j|) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < d := Finset.mem_range.mp hk
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hmem : s + (d : ℤ) - (k : ℤ) ∈ Finset.Icc t₀ (s + d) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hpow_le : (1 : ℝ) ≤
        (1 / σ) ^ d * σ ^ (s + (d : ℤ) - (s + (d : ℤ) - (k : ℤ))).toNat := by
      have hdiff : s + (d : ℤ) - (s + (d : ℤ) - (k : ℤ)) = (k : ℤ) := by ring
      rw [hdiff, Int.toNat_natCast, one_div, inv_pow, inv_mul_eq_div,
        le_div_iff₀ (pow_pos hσ0 d)]
      linarith [pow_le_pow_of_le_one hσ0.le hσ1 hk_lt.le]
    calc
      |w (s + d - k)| = 1 * |w (s + d - k)| := (one_mul _).symm
      _ ≤ ((1 / σ) ^ d * σ ^ (s + (d : ℤ) - (s + (d : ℤ) - (k : ℤ))).toNat) * |w (s + d - k)| :=
          mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
      _ = (1 / σ) ^ d *
            (σ ^ (s + (d : ℤ) - (s + (d : ℤ) - (k : ℤ))).toNat * |w (s + d - k)|) := by
          ring
      _ ≤ (1 / σ) ^ d * ∑ j ∈ Finset.Icc t₀ (s + d), σ ^ (s + d - j).toNat * |w j| :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun m ↦ σ ^ (s + d - m).toNat * |w m|)
              (fun _ _ ↦ mul_nonneg (pow_nonneg hσ0.le _) (abs_nonneg _)) hmem)
            (by positivity)
  have hF_le : ∑ k ∈ Finset.range d, |divCoeffF θ ref k| ≤ F := by
    dsimp [F]
    linarith
  calc
    |∑ k ∈ Finset.range d, divCoeffF θ ref k * w (s + d - k)|
      ≤ (∑ k ∈ Finset.range d, |divCoeffF θ ref k|) *
          ((1 / σ) ^ d * ∑ j ∈ Finset.Icc t₀ (s + d), σ ^ (s + d - j).toNat * |w j|) :=
        h1.trans (h2.trans_eq (Finset.sum_mul _ _ _).symm)
    _ ≤ F * ((1 / σ) ^ d * ∑ j ∈ Finset.Icc t₀ (s + d), σ ^ (s + d - j).toNat * |w j|) :=
        mul_le_mul_of_nonneg_right hF_le
          (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hσ0.le _) (abs_nonneg _)))
    _ = (F * (1 / σ) ^ d) * ∑ j ∈ Finset.Icc t₀ (s + d), σ ^ (s + d - j).toNat * |w j| := by ring

/-- **Uniform Causal Exogenous Convolution Bounds**: for every $\sigma_y \in
(\underline{\lambda}, 1)$, there exists $C_{\mathrm{env}} \ge 1$ (independent of
$\theta \in \mathcal{S}_{ab}$, $t_0$, and the inputs) bounding $|y^*(s)|$,
$|\overline{y}^*(s)|$ (for all $s \in \mathbb{Z}$), and $|\overline{w}(s)|$, $\tilde{w}(s)$
(for $s \ge t_0 - 1$) in terms of `exogConvSum` without assuming $w(s) = 0$ for $s < t_0$. -/
theorem exists_uniform_exog_conv_bounds {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hn' : 1 ≤ n') {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d) (hrefL : HasRootsInOpenUnitDisk (refPolyL ref))
    {σ_y : ℝ} (hσy : σ_y ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1) :
    ∃ C_env : ℝ, 1 ≤ C_env ∧
      ∀ θ ∈ S_ab, ∀ (r w yStar : ℤ → ℝ) (t₀ : ℤ),
        (∀ s < t₀, r s = 0) →
        (∀ s < t₀ + d, yStar s = 0) → (∀ s ≥ t₀ + d, SatisfiesRefModel ref yStar r s) →
        (∀ s : ℤ, |yStar s| ≤ C_env * exogConvSum r w t₀ s σ_y) ∧
        (∀ s : ℤ, |weightedOutput ref yStar s| ≤ C_env * exogConvSum r w t₀ s σ_y) ∧
        (∀ s : ℤ, t₀ - 1 ≤ s →
          |filteredDisturbance θ ref w s| ≤ C_env * exogConvSum r w t₀ (s + d) σ_y) ∧
        (∀ s : ℤ, t₀ - 1 ≤ s →
          exogEnvelope θ ref yStar w s ≤
            C_env * exogConvSum r w t₀ (s + d + max 3 (d + 1)) σ_y) := by
  have hlam0 := (spectralRadiusBound_mem_Ico hn hd hn' hSab hrefL).1.1
  have hσy0 : 0 < σ_y := lt_of_le_of_lt hlam0 hσy.1
  let σ_e : ℝ := (spectralRadiusBound S_ab ref + σ_y) / 2
  have hσe_mem : σ_e ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1 :=
    ⟨by dsimp [σ_e]; linarith [hσy.1], by dsimp [σ_e]; linarith [hσy.1, hσy.2]⟩
  have hσe0 : 0 < σ_e := lt_of_le_of_lt hlam0 hσe_mem.1
  have hσe_lt : σ_e < σ_y := by dsimp [σ_e]; linarith [hσy.1]
  obtain ⟨γ_l, hγ_l, hpow⟩ := exists_errorFilterMat_pow_bound hn hd hn' hSab ref hrefL hσe_mem
  let fF : PlantParams n m → ℝ := fun θ ↦ 1 + ∑ k ∈ Finset.range d, |divCoeffF θ ref k|
  have hfF_cont : Continuous fF := continuous_const.add (continuous_finset_sum_vec _ fun k _ ↦
    continuous_abs.comp (continuous_divCoeffF ref k))
  obtain ⟨θm, _, hθm_max⟩ := hSab.1.exists_isMaxOn hSab.2.1 hfF_cont.continuousOn
  let C_w : ℝ := fF θm * (1 / σ_y) ^ d
  have hCw_pos : 0 < C_w := by
    have : 0 < fF θm := by
      dsimp [fF]
      linarith [Finset.sum_nonneg (s := Finset.range d) fun k _ ↦ abs_nonneg (divCoeffF θm ref k)]
    positivity
  let D : ℕ := max 3 (d + 1)
  let C_y_ub : ℝ := (1 + ∑ i ∈ Finset.range (n' - d + 1), |ref.hCoeff i|) *
    (1 / σ_e) ^ max n' d * (γ_l * (σ_y / (σ_y - σ_e)) + 1)
  let C_base : ℝ := max 1 (max C_y_ub C_w)
  have hCbase_ge1 : 1 ≤ C_base := le_max_left _ _
  have hCbase_pos : 0 < C_base := lt_of_lt_of_le zero_lt_one hCbase_ge1
  let C_env : ℝ := C_base * ((D : ℝ) * (2 * (1 / σ_y) ^ (d + D) + 2 * (1 / σ_y) ^ D) + 1)
  have hCbase_le : C_base ≤ C_env := by
    dsimp [C_env]
    have hfac : 1 ≤ (D : ℝ) * (2 * (1 / σ_y) ^ (d + D) + 2 * (1 / σ_y) ^ D) + 1 := by
      have : 0 ≤ (D : ℝ) * (2 * (1 / σ_y) ^ (d + D) + 2 * (1 / σ_y) ^ D) := by positivity
      linarith
    nlinarith
  have hCenv_ge1 : 1 ≤ C_env := hCbase_ge1.trans hCbase_le
  refine ⟨C_env, hCenv_ge1, fun θ hθ r w yStar t₀ hr hyStar href ↦ ?_⟩
  obtain ⟨hy_conv, hwy_conv⟩ :=
    abs_yStar_le_conv hn' ref hγ_l hσe0 hσe_lt hσy.2.le hpow hr hyStar href
  let C_y := γ_l * ((1 + ∑ i ∈ Finset.range (n' - d + 1), |ref.hCoeff i|) * (1 / σ_e) ^ max n' d) *
    (σ_y / (σ_y - σ_e)) +
    (1 + ∑ i ∈ Finset.range (n' - d + 1), |ref.hCoeff i|) * (1 / σ_e) ^ max n' d
  have hCy_le : C_y ≤ C_base := by
    have heq : C_y = C_y_ub := by
      dsimp [C_y, C_y_ub]
      ring
    rw [heq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hCw_le : C_w ≤ C_base := (le_max_right _ _).trans (le_max_right _ _)
  have hr_sum_le : ∀ s : ℤ,
      ∑ j ∈ Finset.Icc t₀ s, σ_y ^ (s - j).toNat * |r j| ≤ exogConvSum r w t₀ s σ_y := by
    intro s
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
      (pow_nonneg hσy0.le _)
  have hw_sum_le : ∀ s : ℤ,
      ∑ j ∈ Finset.Icc t₀ s, σ_y ^ (s - j).toNat * |w j| ≤ exogConvSum r w t₀ s σ_y := by
    intro s
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
      (pow_nonneg hσy0.le _)
  have hy_b : ∀ s : ℤ, |yStar s| ≤ C_base * exogConvSum r w t₀ s σ_y := fun s ↦
    (hy_conv s).trans ((mul_le_mul_of_nonneg_right hCy_le
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hσy0.le _) (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hr_sum_le s) hCbase_pos.le))
  have hwy_b : ∀ s : ℤ, |weightedOutput ref yStar s| ≤ C_base * exogConvSum r w t₀ s σ_y := fun s ↦
    (hwy_conv s).trans ((mul_le_mul_of_nonneg_right hCy_le
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hσy0.le _) (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hr_sum_le s) hCbase_pos.le))
  have hfw_b : ∀ s : ℤ, t₀ - 1 ≤ s →
      |filteredDisturbance θ ref w s| ≤ C_base * exogConvSum r w t₀ (s + d) σ_y := by
    intro s hs
    have hf1 := abs_filteredDisturbance_le_conv θ ref w hσy0 hσy.2.le hs
    have hf2 : fF θ * (1 / σ_y) ^ d ≤ C_w :=
      mul_le_mul_of_nonneg_right (hθm_max hθ) (by positivity)
    exact hf1.trans ((mul_le_mul_of_nonneg_right (hf2.trans hCw_le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hσy0.le _) (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hw_sum_le (s + d)) hCbase_pos.le))
  refine ⟨fun s ↦ (hy_b s).trans (mul_le_mul_of_nonneg_right hCbase_le
      (exogConvSum_nonneg r w t₀ s hσy0.le)),
    fun s ↦ (hwy_b s).trans (mul_le_mul_of_nonneg_right hCbase_le
      (exogConvSum_nonneg r w t₀ s hσy0.le)),
    fun s hs ↦ (hfw_b s hs).trans (mul_le_mul_of_nonneg_right hCbase_le
      (exogConvSum_nonneg r w t₀ (s + d) hσy0.le)),
    fun s hs ↦ ?_⟩
  have h1_le_inv : (1 : ℝ) ≤ 1 / σ_y := one_le_one_div hσy0 hσy.2.le
  have hexog_eq : exogEnvelope θ ref yStar w s =
      ∑ j ∈ Finset.Icc 1 D,
        (|yStar (s + j)| + |weightedOutput ref yStar (s + d + j)| +
          |w (s + j)| + |filteredDisturbance θ ref w (s + j)|) := rfl
  rw [hexog_eq]
  have hsum_terms :
      ∑ j ∈ Finset.Icc 1 D,
        (|yStar (s + j)| + |weightedOutput ref yStar (s + d + j)| +
          |w (s + j)| + |filteredDisturbance θ ref w (s + j)|) ≤
      ∑ _j ∈ Finset.Icc 1 D,
        (C_base * (2 * (1 / σ_y) ^ (d + D) + 2 * (1 / σ_y) ^ D) *
          exogConvSum r w t₀ (s + d + D) σ_y) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_icc := Finset.mem_Icc.mp hj
    have hmono1 : exogConvSum r w t₀ (s + j) σ_y ≤
        (1 / σ_y) ^ (d + D) * exogConvSum r w t₀ (s + d + D) σ_y := by
      refine (exogConvSum_mono_right r w t₀ (t₂ := s + d + D) (by omega) hσy0).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (exogConvSum_nonneg _ _ _ _ hσy0.le)
      exact pow_le_pow_right₀ h1_le_inv (by omega)
    have hmono2 : exogConvSum r w t₀ (s + d + j) σ_y ≤
        (1 / σ_y) ^ D * exogConvSum r w t₀ (s + d + D) σ_y := by
      refine (exogConvSum_mono_right r w t₀ (t₂ := s + d + D) (by omega) hσy0).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (exogConvSum_nonneg _ _ _ _ hσy0.le)
      exact pow_le_pow_right₀ h1_le_inv (by omega)
    have hw_j : |w (s + j)| ≤
        C_base * ((1 / σ_y) ^ (d + D) * exogConvSum r w t₀ (s + d + D) σ_y) := by
      have hmem_j : s + (j : ℤ) ∈ Finset.Icc t₀ (s + j) :=
        Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hsing := single_le_exogConvSum r w hmem_j hσy0.le
      simp only [sub_self, Int.toNat_zero, pow_zero, one_mul] at hsing
      have hle_c : |w (s + j)| ≤ C_base * exogConvSum r w t₀ (s + j) σ_y := by
        have h1 : |w (s + j)| ≤ 1 * exogConvSum r w t₀ (s + j) σ_y := by
          linarith [abs_nonneg (r (s + j))]
        exact h1.trans (mul_le_mul_of_nonneg_right hCbase_ge1
          (exogConvSum_nonneg _ _ _ _ hσy0.le))
      exact hle_c.trans (mul_le_mul_of_nonneg_left hmono1 hCbase_pos.le)
    have hy_j : |yStar (s + j)| ≤
        C_base * ((1 / σ_y) ^ (d + D) * exogConvSum r w t₀ (s + d + D) σ_y) :=
      (hy_b (s + j)).trans (mul_le_mul_of_nonneg_left hmono1 hCbase_pos.le)
    have hwy_j : |weightedOutput ref yStar (s + d + j)| ≤
        C_base * ((1 / σ_y) ^ D * exogConvSum r w t₀ (s + d + D) σ_y) :=
      (hwy_b (s + d + j)).trans (mul_le_mul_of_nonneg_left hmono2 hCbase_pos.le)
    have hfw_j : |filteredDisturbance θ ref w (s + j)| ≤
        C_base * ((1 / σ_y) ^ D * exogConvSum r w t₀ (s + d + D) σ_y) := by
      have harg : s + (j : ℤ) + (d : ℤ) = s + (d : ℤ) + (j : ℤ) := by ring
      have h1 := hfw_b (s + j) (by omega)
      rw [harg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hmono2 hCbase_pos.le)
    linarith
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_terms
  have hcard_eq : ((D + 1 - 1 : ℕ) : ℝ) = (D : ℝ) := by
    have : D + 1 - 1 = D := by omega
    exact_mod_cast this
  rw [hcard_eq] at hsum_terms
  refine hsum_terms.trans ?_
  have hcoef : (D : ℝ) * (C_base * (2 * (1 / σ_y) ^ (d + D) + 2 * (1 / σ_y) ^ D)) ≤ C_env := by
    dsimp [C_env]
    nlinarith [hCbase_pos]
  calc
    (D : ℝ) * (C_base * (2 * (1 / σ_y) ^ (d + D) + 2 * (1 / σ_y) ^ D) *
        exogConvSum r w t₀ (s + d + D) σ_y)
      = ((D : ℝ) * (C_base * (2 * (1 / σ_y) ^ (d + D) + 2 * (1 / σ_y) ^ D))) *
          exogConvSum r w t₀ (s + d + D) σ_y := by ring
    _ ≤ C_env * exogConvSum r w t₀ (s + d + D) σ_y :=
        mul_le_mul_of_nonneg_right hcoef (exogConvSum_nonneg _ _ _ _ hσy0.le)

end Papers.arxiv_2109_10611
