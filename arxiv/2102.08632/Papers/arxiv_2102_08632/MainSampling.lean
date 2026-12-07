module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Goyal, Dhiraj Patel, Sivananthan
   Sampath, "Random Sampling in Reproducing Kernel Subspace of Mixed Lebesgue Spaces",
   arXiv:2102.08632 (v2), https://arxiv.org/abs/2102.08632, DOI: https://doi.org/10.1002/mma.8821.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08632.Chaining

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Main Random Sampling Theorem

Repaired random sampling inequality (`thm4_4_sampling_repaired`) for `V^\star(R, S₀, δ)` via
dyadic chaining (`lemma4_3_chaining`) and repaired mixed-norm interpolation (`lemma4_1_1` and
`lemma4_1_3_unitConcentrated`) (`Random.tex`, Section 4).

## Main declarations

* `Papers.«arxiv-2102.08632».thm4_4_sampling_repaired`: uniform random sampling inequality on
  `V^\star(R, S₀, δ)` with repaired exponents `R^(n*q) S₀^p` (`Random.tex:507-546`).

## Source correspondence

* Section 4 (`Random.tex:507-546`): Theorem 4.5.

## Formalization notes

* Theorem 4.5 (`Random.tex:510,515,532,537,542-543`): repaired `R^{n q} S^p` replacing `R^{n p} S^q`
  inherited from Lemma 4.1(3), explicitly requires `1 ≤ R` and `1 ≤ S₀` (used implicitly at
  `Random.tex:537, 543` and necessary for the `l m (1 + μ D^{1 - p q})` upper bound), and
  explicitly handles the trivial zero/empty `unitConcentratedSet` edge case where `D = 0`.
-/

public section

namespace Papers.arxiv_2102_08632

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private abbrev Pt (n : ℕ) := (Fin n → ℝ) × ℝ
private abbrev Idx (n : ℕ) := (Fin n → ℤ) × ℤ
private noncomputable abbrev measR (n : ℕ) : Measure (Pt n) :=
  (volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)

section MainTheorem4_4

private lemma supp_cube_mixedNorm_le {n : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β R S₀ : ℝ} (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) :
    0 ≤ sSup ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀) := by
  by_cases hne :
      ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀).Nonempty
  · obtain ⟨M, hM, hKz⟩ := (sup_kernel_mixedNorm_lt_top hp hq hdec hreg).1
    obtain ⟨_, ⟨z, hz, rfl⟩⟩ := hne
    exact le_trans (mixedFunNorm_nonneg _ _ _ _) (le_csSup ⟨M.toReal, by
      rintro _ ⟨w, _, rfl⟩
      dsimp only
      rw [mixedFunNorm_def, mixedLpNorm_def, ← eMixedFunNorm_def]
      exact ENNReal.toReal_mono hM.ne (hKz w).2⟩ ⟨z, hz, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]

private lemma mixedFunNorm_smul_eq {n : ℕ} (a : ℝ) {f : Pt n → ℝ}
    (hf : AEStronglyMeasurable f (measR n)) (p q : ℝ≥0∞) :
    mixedFunNorm n (a • f) p q = |a| * mixedFunNorm n f p q := by
  rw [mixedFunNorm_def, mixedLpNorm_const_smul a hf, Real.norm_eq_abs, mixedFunNorm_def]

private lemma memMixedFun_smul {n : ℕ} (a : ℝ) {f : Pt n → ℝ} {p q : ℝ≥0∞}
    (hf : MemMixedFun n f p q) : MemMixedFun n (a • f) p q :=
  (memMixedFun_iff _ _ _ _).2 (((memMixedFun_iff _ _ _ _).1 hf).const_smul a)

private lemma reproducingSubspace_smul {n : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞}
    (a : ℝ) {f : Pt n → ℝ} (hf : f ∈ reproducingSubspace n K p q) :
    (a • f) ∈ reproducingSubspace n K p q := by
  refine ⟨memMixedFun_smul a hf.1, fun z ↦ ?_⟩
  rw [integralOp_def, show (fun w ↦ K z w * (a • f) w) = fun w ↦ a * (K z w * f w) from
    funext fun w ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring,
    integral_const_mul, ← integralOp_def, hf.2 z]
  rfl

private lemma mixedCubeNorm_smul_eq {n : ℕ} (a R S₀ : ℝ) {f : Pt n → ℝ}
    (hf : AEStronglyMeasurable f
      ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))))
    (p q : ℝ≥0∞) :
    mixedCubeNorm n R S₀ (a • f) p q = |a| * mixedCubeNorm n R S₀ f p q := by
  rw [mixedCubeNorm_def, mixedLpNorm_const_smul a hf, Real.norm_eq_abs, mixedCubeNorm_def]

private lemma concentratedSet_smul {n : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞}
    {R S₀ δ : ℝ} (a : ℝ) {f : Pt n → ℝ}
    (hf : f ∈ concentratedSet n K p q R S₀ δ) :
    (a • f) ∈ concentratedSet n K p q R S₀ δ := by
  refine ⟨reproducingSubspace_smul a hf.1, ?_⟩
  have hfm : AEStronglyMeasurable f (measR n) := ((memMixedFun_iff _ _ _ _).1 hf.1.1).1
  have hf_cube : AEStronglyMeasurable f
      ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) :=
    hfm.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  rw [mixedFunNorm_smul_eq a hfm, mixedCubeNorm_smul_eq a R S₀ hf_cube]
  calc (1 - δ) * (|a| * mixedFunNorm n f p q)
      = |a| * ((1 - δ) * mixedFunNorm n f p q) := by ring
    _ ≤ |a| * mixedCubeNorm n R S₀ f p q := mul_le_mul_of_nonneg_left hf.2 (abs_nonneg a)

private lemma unitConcentratedSet_normalize {n : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞}
    {R S₀ δ : ℝ} {f : Pt n → ℝ} (hf : f ∈ concentratedSet n K p q R S₀ δ)
    (hf_pos : 0 < mixedFunNorm n f p q) :
    ((mixedFunNorm n f p q)⁻¹ • f) ∈ unitConcentratedSet n K p q R S₀ δ := by
  refine ⟨concentratedSet_smul _ hf, ?_⟩
  have hfm : AEStronglyMeasurable f (measR n) := ((memMixedFun_iff _ _ _ _).1 hf.1.1).1
  rw [mixedFunNorm_smul_eq _ hfm, abs_of_nonneg (inv_nonneg.2 hf_pos.le),
    inv_mul_cancel₀ hf_pos.ne']

private lemma mixedFunNorm_eq_zero_imp {n : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β : ℝ} (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) {f : Pt n → ℝ} (hf : f ∈ reproducingSubspace n K p q)
    (hf0 : mixedFunNorm n f p q = 0) : ∀ z, f z = 0 := by
  obtain ⟨M, _, hUnif⟩ := abs_integralOp_le_uniform hp hq hdec hreg
  intro z
  have h := hUnif f hf.1 z
  rw [hf.2 z, hf0, mul_zero] at h
  exact abs_nonpos_iff.1 h

private lemma d_pos_of_unitConcentratedSet_nonempty {n : ℕ} {K : Pt n → Pt n → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β R S₀ δ : ℝ} (hR : 0 < R) (hS₀ : 0 < S₀)
    (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q)
    (hδ1 : δ < 1) (hn : 0 < n) (hne : (unitConcentratedSet n K p q R S₀ δ).Nonempty) :
    0 < sSup ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀) /
      (1 - δ) := by
  obtain ⟨f₀, hf₀⟩ := hne
  set D : ℝ := sSup ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀) /
    (1 - δ)
  have hD_nn : 0 ≤ D := div_nonneg (supp_cube_mixedNorm_le hp hq hdec hreg) (sub_pos.2 hδ1).le
  refine lt_of_le_of_ne hD_nn fun hD0 ↦ ?_
  have hconc := ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf₀).1
  have hfV := ((mem_concentratedSet_iff n K p q R S₀ δ).1 hconc).1
  have h1 := ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf₀).2
  have hlem33 : mixedCubeNorm n R S₀ f₀ ∞ ∞ ≤ D * mixedCubeNorm n R S₀ f₀ p q :=
    lemma3_3_repaired hp hq hdec hreg hδ1 hconc
  rw [← hD0, zero_mul] at hlem33
  have htop0 : mixedCubeNorm n R S₀ f₀ ∞ ∞ = 0 :=
    le_antisymm hlem33 (mixedCubeNorm_nonneg _ _ _ _ _ _)
  have hf₀_cont :=
    continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg hIdem hfV
  have hsup_eq := mixedCubeNorm_top_top_eq_sSup hR hS₀ hf₀_cont
  have him_bdd : BddAbove ((fun z ↦ |f₀ z|) '' cube n R S₀) :=
    ((isCompact_cube n R S₀).image hf₀_cont.abs).bddAbove
  have hf₀_cube_0 : ∀ z ∈ cube n R S₀, f₀ z = 0 := fun z hz ↦ by
    have hle : |f₀ z| ≤ 0 := by
      rw [← htop0, hsup_eq]
      exact le_csSup him_bdd ⟨z, hz, rfl⟩
    exact abs_nonpos_iff.1 hle
  have hm0 : mixedCubeNorm n R S₀ f₀ p q = 0 := by
    have h := mixedCubeNorm_le_vol_mul_top (p := p) (q := q) hR.le hS₀.le
      ((memMixedFun_iff _ _ _ _).1 hfV.1).1 le_rfl
      (fun z hz ↦ by rw [hf₀_cube_0 z hz, abs_zero])
    rw [zero_mul, zero_mul] at h
    exact le_antisymm h (mixedCubeNorm_nonneg _ _ _ _ _ _)
  have hconc_ineq := ((mem_concentratedSet_iff n K p q R S₀ δ).1 hconc).2
  rw [h1, mul_one, hm0] at hconc_ineq
  linarith

private lemma thm4_4_sample_prob_arg_le {n l m : ℕ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {R S₀ δ μ D b : ℝ} (hR1 : 1 ≤ R) (hS₀1 : 1 ≤ S₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hD_pos : 0 < D) (hl : 0 < l) (hm : 0 < m)
    (hb : 0 < b) :
    let lambda : ℝ := μ * (l * m : ℝ) * (1 - δ) ^ (p.toReal * q.toReal) *
      D ^ (1 - p.toReal * q.toReal) / (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal);
    -b * (μ ^ 2 * (l * m : ℝ) * (1 - δ) ^ (2 * (p.toReal * q.toReal)) *
        D ^ (2 * (1 - p.toReal * q.toReal)) /
        (12 * R ^ (2 * (n : ℝ) * q.toReal) * S₀ ^ (2 * p.toReal) +
          D ^ (1 - p.toReal * q.toReal) * R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal)) ≥
      -b * lambda ^ 2 /
        (12 * (l * m : ℝ) * R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal)) +
          lambda) := by
  intro lambda
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hS₀ : 0 < S₀ := zero_lt_one.trans_le hS₀1
  have hpR : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
  have hqR : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hpR
  have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hqR
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hδp : 0 < 1 - δ := sub_pos.2 hδ1
  set RqSp : ℝ := R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal
  have hRqSp_pos : 0 < RqSp := by positivity
  set del : ℝ := (1 - δ) ^ (p.toReal * q.toReal)
  have hdel_pos : 0 < del := by positivity
  have hdel_le1 : del ≤ 1 := Real.rpow_le_one hδp.le (sub_le_self 1 hδ0.le) (by positivity)
  set Dpow : ℝ := D ^ (1 - p.toReal * q.toReal)
  have hDpow_pos : 0 < Dpow := by positivity
  have hlam_eq : lambda = μ * (l * m : ℝ) * del * Dpow / RqSp := rfl
  have hR2 : RqSp ^ 2 = R ^ (2 * (n : ℝ) * q.toReal) * S₀ ^ (2 * p.toReal) := by
    dsimp only [RqSp]
    rw [mul_pow, ← Real.rpow_natCast (R ^ _), ← Real.rpow_mul hR.le,
      ← Real.rpow_natCast (S₀ ^ _), ← Real.rpow_mul hS₀.le]
    congr 2 <;> ring
  have hden_cmp :
      12 * R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal)) * RqSp ^ 2 +
        μ * del * Dpow * RqSp ≤
      12 * R ^ (2 * (n : ℝ) * q.toReal) * S₀ ^ (2 * p.toReal) + Dpow * RqSp := by
    have hR_le1 : R ^ (-((n : ℝ) / p.toReal)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hR1 (neg_nonpos.2 (by positivity))
    have hS_le1 : S₀ ^ (-(1 / q.toReal)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hS₀1 (neg_nonpos.2 (by positivity))
    have hvol_le1 : R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal)) ≤ 1 :=
      (mul_le_mul hR_le1 hS_le1 (by positivity) zero_le_one).trans_eq (one_mul 1)
    have h1 : 12 * R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal)) * RqSp ^ 2 ≤
        12 * RqSp ^ 2 := by
      have hsq : 0 ≤ RqSp ^ 2 := sq_nonneg _
      nlinarith only [hvol_le1, hsq]
    have hμdel : μ * del ≤ 1 :=
      (mul_le_mul hμ1.le hdel_le1 hdel_pos.le zero_le_one).trans_eq (one_mul 1)
    have h2 : μ * del * Dpow * RqSp ≤ Dpow * RqSp := by
      have hDR : 0 ≤ Dpow * RqSp := by positivity
      nlinarith only [hμdel, hDR]
    linarith only [h1, h2, hR2]
  have hdel2 : del ^ 2 = (1 - δ) ^ (2 * (p.toReal * q.toReal)) := by
    dsimp only [del]
    rw [← Real.rpow_natCast ((1 - δ) ^ _), ← Real.rpow_mul hδp.le]
    congr 1; ring
  have hD2 : Dpow ^ 2 = D ^ (2 * (1 - p.toReal * q.toReal)) := by
    dsimp only [Dpow]
    rw [← Real.rpow_natCast (D ^ _), ← Real.rpow_mul hD_pos.le]
    congr 1; ring
  have hrew : lambda ^ 2 /
      (12 * (l * m : ℝ) * R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal)) + lambda) =
      μ ^ 2 * (l * m : ℝ) * (1 - δ) ^ (2 * (p.toReal * q.toReal)) *
        D ^ (2 * (1 - p.toReal * q.toReal)) /
        (12 * R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal)) * RqSp ^ 2 +
          μ * del * Dpow * RqSp) := by
    rw [hlam_eq, ← hdel2, ← hD2]
    field_simp
  have hnum_nn : 0 ≤ μ ^ 2 * (l * m : ℝ) * (1 - δ) ^ (2 * (p.toReal * q.toReal)) *
      D ^ (2 * (1 - p.toReal * q.toReal)) := by positivity
  have hdenB_pos :
      0 < 12 * R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal)) * RqSp ^ 2 +
        μ * del * Dpow * RqSp := by positivity
  have hratio_ge :
      μ ^ 2 * (l * m : ℝ) * (1 - δ) ^ (2 * (p.toReal * q.toReal)) *
          D ^ (2 * (1 - p.toReal * q.toReal)) /
          (12 * R ^ (2 * (n : ℝ) * q.toReal) * S₀ ^ (2 * p.toReal) + Dpow * RqSp) ≤
        lambda ^ 2 /
          (12 * (l * m : ℝ) * R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal)) +
            lambda) := by
    rw [hrew]
    exact div_le_div_of_nonneg_left hnum_nn hdenB_pos hden_cmp
  have hmulb := mul_le_mul_of_nonneg_left hratio_ge hb.le
  rw [← neg_le_neg_iff] at hmulb
  dsimp only [Dpow, RqSp] at hmulb
  refine (hmulb.trans' (le_of_eq (by ring))).trans_eq (by ring)

private lemma mixedSeqNorm_fin_zero_left {l m : ℕ} (hl : l = 0) (c : Fin l × Fin m → ℝ)
    (p q : ℝ≥0∞) : mixedSeqNorm c p q = 0 := by
  subst hl
  rw [mixedSeqNorm_def, mixedLpNorm_def, ← eMixedSeqNorm_def, eMixedSeqNorm_def, eMixedLpNorm_def]
  have hrow : (fun j : Fin m ↦ eLpNorm (fun i : Fin 0 ↦ c (i, j)) p Measure.count) = 0 := by
    ext j
    simp [Subsingleton.elim (fun i : Fin 0 ↦ c (i, j)) 0]
  rw [hrow, eLpNorm_zero, ENNReal.toReal_zero]

private lemma mixedSeqNorm_fin_zero_right {l m : ℕ} (hm : m = 0) (c : Fin l × Fin m → ℝ)
    (p q : ℝ≥0∞) : mixedSeqNorm c p q = 0 := by
  subst hm
  rw [mixedSeqNorm_def, mixedLpNorm_def, ← eMixedSeqNorm_def, eMixedSeqNorm_def, eMixedLpNorm_def]
  simp [Subsingleton.elim (fun j : Fin 0 ↦ eLpNorm (fun i : Fin l ↦ c (i, j)) p Measure.count) 0]

private lemma mixedSeqNorm_smul_eq {ι₁ ι₂ : Type*} [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    [DiscreteMeasurableSpace ι₁] [DiscreteMeasurableSpace ι₂] [Countable ι₁] [Countable ι₂]
    (a : ℝ) (c : ι₁ × ι₂ → ℝ) (p q : ℝ≥0∞) :
    mixedSeqNorm (a • c) p q = |a| * mixedSeqNorm c p q := by
  rw [mixedSeqNorm_def, mixedLpNorm_const_smul a AEMeasurable.of_discrete.aestronglyMeasurable,
    Real.norm_eq_abs, mixedSeqNorm_def]

private lemma thm4_4_sampling_unit {Ω : Type*}
    {n l m : ℕ} (hn : 0 < n) (hl : 0 < l) (hm : 0 < m)
    {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞)
    (hqtop : q ≠ ∞) {c α β R S₀ δ μ D : ℝ} (hR1 : 1 ≤ R) (hS₀1 : 1 ≤ S₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 ≤ μ)
    (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q)
    (hD_eq : D = sSup ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀) /
      (1 - δ))
    (hD_pos : 0 < D) {W : Fin l × Fin m → Ω → Pt n}
    {f : Pt n → ℝ} (hf : f ∈ unitConcentratedSet n K p q R S₀ δ) {ω : Ω}
    (hω_bd : |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) f ω| ≤
      μ * (l * m : ℝ) * (1 - δ) ^ (p.toReal * q.toReal) *
        D ^ (1 - p.toReal * q.toReal) / (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal)) :
    (l : ℝ) ^ (1 / p.toReal) * (m : ℝ) ^ (1 / q.toReal) *
        (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
        (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ) ≤
      mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q ∧
      mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q ≤
        (l * m : ℝ) * (1 + μ * D ^ (1 - p.toReal * q.toReal)) := by
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hS₀ : 0 < S₀ := zero_lt_one.trans_le hS₀1
  have hpR : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
  have hqR : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hpR
  have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hqR
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hδp : 0 < 1 - δ := sub_pos.2 hδ1
  set lambda : ℝ := μ * (l * m : ℝ) * (1 - δ) ^ (p.toReal * q.toReal) *
    D ^ (1 - p.toReal * q.toReal) / (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal)
  have hconc := ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).1
  have hfV := ((mem_concentratedSet_iff n K p q R S₀ δ).1 hconc).1
  have hf1 := ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).2
  have hf_cont := continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg
    hIdem hfV
  have hf_int : IntegrableOn f (cube n R S₀) (measR n) :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_cube n R S₀)
  have hf_aesm : AEStronglyMeasurable f
      ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) := by
    rw [Measure.prod_restrict, ← cube_def]
    exact hf_cont.aestronglyMeasurable
  have h11_eq : (∫ z in cube n R S₀, |f z| ∂measR n) = mixedCubeNorm n R S₀ f 1 1 := by
    rw [mixedCubeNorm_def, mixedLpNorm_def, ← eMixedCubeNorm_def,
      show eMixedCubeNorm n R S₀ f 1 1 =
        eLpNorm f 1 ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) from
        eMixedLpNorm_eq_eLpNorm_prod hf_aesm 1,
      eLpNorm_one_eq_lintegral_eNorm hf_aesm,
      ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (by
        rw [Measure.prod_restrict, ← cube_def]; exact hf_int),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      Measure.prod_restrict, ← cube_def]
    simp only [Real.norm_eq_abs]
  have hsum_centered :
      ∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) f ω =
        (∑ j : Fin m, ∑ i : Fin l, |f (W (i, j) ω)|) -
          ((l * m : ℝ) / (R ^ n * S₀)) * mixedCubeNorm n R S₀ f 1 1 := by
    simp only [centeredSampleRV_def, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h11_eq]
    ring
  have hsum_bounds :
      ((l * m : ℝ) / (R ^ n * S₀)) * mixedCubeNorm n R S₀ f 1 1 - lambda ≤
        ∑ j : Fin m, ∑ i : Fin l, |f (W (i, j) ω)| ∧
      ∑ j : Fin m, ∑ i : Fin l, |f (W (i, j) ω)| ≤
        ((l * m : ℝ) / (R ^ n * S₀)) * mixedCubeNorm n R S₀ f 1 1 + lambda := by
    rw [hsum_centered, abs_le] at hω_bd
    exact ⟨by linarith [hω_bd.1], by linarith [hω_bd.2]⟩
  have hlem411 := lemma4_1_1 (ι₁ := Fin l) (ι₂ := Fin m) hp hq (fun idx ↦ f (W idx ω))
  simp only [Fintype.card_fin] at hlem411
  have hlem413 := lemma4_1_3_unitConcentrated hp hq hptop hqtop hdec hreg hR.le hS₀.le hδ1 hf
  rw [← hD_eq] at hlem413
  have h11_low :
      (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
          (R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1)) ≤
        mixedCubeNorm n R S₀ f 1 1 := by
    have hDpq : D ^ (p.toReal * q.toReal - 1) * D ^ (1 - p.toReal * q.toReal) = 1 := by
      rw [← Real.rpow_add hD_pos, show (p.toReal * q.toReal - 1) + (1 - p.toReal * q.toReal) = 0
        by ring, Real.rpow_zero]
    have hden_pos : 0 < R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1) := by positivity
    rw [div_le_iff₀ hden_pos]
    calc (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal)
        ≤ (R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1) *
            D ^ (p.toReal * q.toReal - 1) * mixedCubeNorm n R S₀ f 1 1) *
            D ^ (1 - p.toReal * q.toReal) :=
          mul_le_mul_of_nonneg_right hlem413 (Real.rpow_nonneg hD_pos.le _)
      _ = mixedCubeNorm n R S₀ f 1 1 *
            (R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1)) *
            (D ^ (p.toReal * q.toReal - 1) * D ^ (1 - p.toReal * q.toReal)) := by ring
      _ = mixedCubeNorm n R S₀ f 1 1 *
            (R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1)) := by rw [hDpq, mul_one]
  have hvol11_low :
      (l * m : ℝ) * (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
          (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) ≤
        ((l * m : ℝ) / (R ^ n * S₀)) * mixedCubeNorm n R S₀ f 1 1 := by
    have hmul := mul_le_mul_of_nonneg_left h11_low (show 0 ≤ (l * m : ℝ) / (R ^ n * S₀) by
      positivity)
    have hpow_eq : (R ^ n * S₀) * (R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1)) =
        R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal := by
      have hRn : R ^ n * R ^ ((n : ℝ) * (q.toReal - 1)) = R ^ ((n : ℝ) * q.toReal) := by
        rw [← Real.rpow_natCast R n, ← Real.rpow_add hR]
        congr 1; ring
      have hSp : S₀ * S₀ ^ (p.toReal - 1) = S₀ ^ p.toReal := by
        calc S₀ * S₀ ^ (p.toReal - 1)
            = S₀ ^ (1 : ℝ) * S₀ ^ (p.toReal - 1) := by rw [Real.rpow_one]
          _ = S₀ ^ (1 + (p.toReal - 1)) := by rw [← Real.rpow_add hS₀]
          _ = S₀ ^ p.toReal := by congr 1; ring
      calc (R ^ n * S₀) * (R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1))
          = (R ^ n * R ^ ((n : ℝ) * (q.toReal - 1))) * (S₀ * S₀ ^ (p.toReal - 1)) := by ring
        _ = R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal := by rw [hRn, hSp]
    calc (l * m : ℝ) * (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
            (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal)
        = (l * m : ℝ) / (R ^ n * S₀) *
            ((1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
              (R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1))) := by
          rw [← hpow_eq]; ring
      _ ≤ ((l * m : ℝ) / (R ^ n * S₀)) * mixedCubeNorm n R S₀ f 1 1 := hmul
  have h11_hi : mixedCubeNorm n R S₀ f 1 1 ≤
      R ^ ((n : ℝ) - (n : ℝ) / p.toReal) * S₀ ^ (1 - 1 / q.toReal) := by
    have hfin_p : eMixedCubeNorm n R S₀ f p q ≠ ∞ := by
      have h1 : eMixedCubeNorm n R S₀ f p q ≤ eMixedFunNorm n f p q := by
        rw [eMixedCubeNorm_def, eMixedFunNorm_def]
        exact eMixedLpNorm_mono_measure hf_aesm Measure.restrict_le_self Measure.restrict_le_self
          p q
      exact (h1.trans_lt ((memMixedFun_iff _ _ _ _).1 hfV.1).2).ne
    have h := lemma4_1_2 hR.le hS₀.le hp hq hf_aesm hfin_p
    have hm1 : mixedCubeNorm n R S₀ f p q ≤ 1 := by
      simpa [hf1] using mixedCubeNorm_le_mixedFunNorm hfV.1
    exact h.trans (mul_le_of_le_one_right (by positivity) hm1)
  have hvol11_hi :
      ((l * m : ℝ) / (R ^ n * S₀)) * mixedCubeNorm n R S₀ f 1 1 ≤
        (l * m : ℝ) / (R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)) := by
    have hmul := mul_le_mul_of_nonneg_left h11_hi (show 0 ≤ (l * m : ℝ) / (R ^ n * S₀) by
      positivity)
    refine hmul.trans_eq ?_
    rw [Real.rpow_sub hR, Real.rpow_sub hS₀, Real.rpow_natCast, Real.rpow_one]
    field_simp
  set seqNorm : ℝ := mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q
  have hlow_step :
      (l * m : ℝ) * (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
          (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) - lambda ≤
        (l : ℝ) ^ (1 - 1 / p.toReal) * (m : ℝ) ^ (1 - 1 / q.toReal) * seqNorm := by
    linarith [hvol11_low, hsum_bounds.1, hlem411.2]
  have hlow_final :
      (l : ℝ) ^ (1 / p.toReal) * (m : ℝ) ^ (1 / q.toReal) *
          (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
          (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ) ≤ seqNorm := by
    have hfac : 0 < (l : ℝ) ^ (1 - 1 / p.toReal) * (m : ℝ) ^ (1 - 1 / q.toReal) := by positivity
    refine (mul_le_mul_iff_left₀ hfac).1 ?_
    have hl_eq : (l : ℝ) ^ (1 - 1 / p.toReal) * (l : ℝ) ^ (1 / p.toReal) = l := by
      rw [← Real.rpow_add hl_pos, sub_add_cancel, Real.rpow_one]
    have hm_eq : (m : ℝ) ^ (1 - 1 / q.toReal) * (m : ℝ) ^ (1 / q.toReal) = m := by
      rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]
    have hlhs :
        (l : ℝ) ^ (1 - 1 / p.toReal) * (m : ℝ) ^ (1 - 1 / q.toReal) *
            ((l : ℝ) ^ (1 / p.toReal) * (m : ℝ) ^ (1 / q.toReal) *
              (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
              (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ)) =
          (l * m : ℝ) * (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
            (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) - lambda := by
      calc (l : ℝ) ^ (1 - 1 / p.toReal) * (m : ℝ) ^ (1 - 1 / q.toReal) *
              ((l : ℝ) ^ (1 / p.toReal) * (m : ℝ) ^ (1 / q.toReal) *
                (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
                (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ))
          = ((l : ℝ) ^ (1 - 1 / p.toReal) * (l : ℝ) ^ (1 / p.toReal)) *
              ((m : ℝ) ^ (1 - 1 / q.toReal) * (m : ℝ) ^ (1 / q.toReal)) *
              (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
              (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ) := by ring
        _ = (l * m : ℝ) * (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
              (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) - lambda := by
            rw [hl_eq, hm_eq]; dsimp only [lambda]; ring
    linarith only [hlhs, hlow_step]
  have hup_final : seqNorm ≤ (l * m : ℝ) * (1 + μ * D ^ (1 - p.toReal * q.toReal)) := by
    have hvol_ge1 : 1 ≤ R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hR1 (by positivity))
        (Real.one_le_rpow hS₀1 (by positivity))
    have hterm1 : (l * m : ℝ) / (R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)) ≤ (l * m : ℝ) :=
      div_le_self (by positivity) hvol_ge1
    have hRqSp_ge1 : 1 ≤ R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hR1 (by positivity))
        (Real.one_le_rpow hS₀1 (by positivity))
    have hdel_le1 : (1 - δ) ^ (p.toReal * q.toReal) ≤ 1 :=
      Real.rpow_le_one hδp.le (sub_le_self 1 hδ0.le) (by positivity)
    have hterm2 : lambda ≤ μ * (l * m : ℝ) * D ^ (1 - p.toReal * q.toReal) := by
      dsimp only [lambda]
      calc μ * (l * m : ℝ) * (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
              (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal)
          ≤ μ * (l * m : ℝ) * 1 * D ^ (1 - p.toReal * q.toReal) / 1 := by
            refine div_le_div₀ (by positivity) ?_ zero_lt_one hRqSp_ge1
            gcongr
        _ = μ * (l * m : ℝ) * D ^ (1 - p.toReal * q.toReal) := by ring
    calc seqNorm ≤ ∑ j : Fin m, ∑ i : Fin l, |f (W (i, j) ω)| := hlem411.1
      _ ≤ ((l * m : ℝ) / (R ^ n * S₀)) * mixedCubeNorm n R S₀ f 1 1 + lambda := hsum_bounds.2
      _ ≤ (l * m : ℝ) / (R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)) + lambda :=
          add_le_add hvol11_hi le_rfl
      _ ≤ (l * m : ℝ) + μ * (l * m : ℝ) * D ^ (1 - p.toReal * q.toReal) :=
          add_le_add hterm1 hterm2
      _ = (l * m : ℝ) * (1 + μ * D ^ (1 - p.toReal * q.toReal)) := by ring
  exact ⟨hlow_final, hup_final⟩

/-- Uniform random sampling inequality on `V^\star(R, S₀, δ)`: for `n > 0`, `1 ≤ p, q < ∞`,
`0 < δ, μ < 1`, `R, S₀ ≥ 1`, and i.i.d. uniform samples `W (i, j)` on `cube n R S₀`, there exist
constants `a, b > 0` (with `a = exp(G (R + S₀)^{n^2 + n})` and `b = min (√2 C₂) (3 / (4 k))`,
explicitly returning `G, C₂, k`) such that the random sampling inequality with exponents
`R^{n q} S₀^p` holds uniformly for all `f ∈ V^\star(R, S₀, δ)` with probability at least
`1 - 3 * a * exp(-b * μ^2 * l * m * (1 - δ)^(2pq) * D^(2(1 - pq)) /
  (12 * R^(2nq) * S₀^(2p) + D^(1 - pq) * R^(nq) * S₀^p))`,
including the degenerate case where `V(R, S₀, δ) = ∅` (`D = 0`). -/
theorem thm4_4_sampling_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β δ μ : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ G C₂ k : ℝ, 0 < G ∧ 0 < C₂ ∧ 1 ≤ k ∧
      ∀ {l m : ℕ} {R S₀ : ℝ}, 1 ≤ R → 1 ≤ S₀ →
        ∀ {W : Fin l × Fin m → Ω → (Fin n → ℝ) × ℝ},
          iIndepFun W P →
          (∀ idx,
            pdf.IsUniform (W idx) (cube n R S₀) P ((volume : Measure (Fin n → ℝ)).prod volume)) →
          let D : ℝ := sSup ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) ''
            cube n R S₀) / (1 - δ)
          let a : ℝ := Real.exp (G * (R + S₀) ^ (n ^ 2 + n))
          let b : ℝ := min (Real.sqrt 2 * C₂) (3 / (4 * k))
          1 - 3 * a * Real.exp
              (-b * (μ ^ 2 * (l * m : ℝ) * (1 - δ) ^ (2 * (p.toReal * q.toReal)) *
                  D ^ (2 * (1 - p.toReal * q.toReal)) /
                  (12 * R ^ (2 * (n : ℝ) * q.toReal) * S₀ ^ (2 * p.toReal) +
                    D ^ (1 - p.toReal * q.toReal) * R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal))) ≤
            P.real {ω | ∀ f ∈ concentratedSet n K p q R S₀ δ,
              ((l : ℝ) ^ (1 / p.toReal) * (m : ℝ) ^ (1 / q.toReal) *
                (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
                (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ) *
                mixedFunNorm n f p q ≤
                mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q) ∧
              (mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q ≤
                (l * m : ℝ) * (1 + μ * D ^ (1 - p.toReal * q.toReal)) *
                  mixedFunNorm n f p q)} := by
  classical
  obtain ⟨G, C₂, k, hG, hC₂, hk1, _, hchain⟩ :=
    lemma4_3_chaining (P := P) hn hp hq hptop hqtop hsym hdec hreg hIdem hδ0 hδ1
  refine ⟨G, C₂, k, hG, hC₂, hk1, ?_⟩
  intro l m R S₀ hR1 hS₀1 W hW_indep hW_unif
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hS₀ : 0 < S₀ := zero_lt_one.trans_le hS₀1
  have : IsProbabilityMeasure P := hW_indep.isProbabilityMeasure
  dsimp only
  set D : ℝ := sSup ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀) /
    (1 - δ)
  set a : ℝ := Real.exp (G * (R + S₀) ^ (n ^ 2 + n))
  set b : ℝ := min (Real.sqrt 2 * C₂) (3 / (4 * k))
  have hb_pos : 0 < b := lt_min (by positivity) (by positivity)
  have hpR : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
  have hqR : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hpR
  have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hqR
  by_cases hlm : l = 0 ∨ m = 0
  · have hprob_one : P.real {ω | ∀ f ∈ concentratedSet n K p q R S₀ δ,
        ((l : ℝ) ^ (1 / p.toReal) * (m : ℝ) ^ (1 / q.toReal) *
          (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
          (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ) * mixedFunNorm n f p q ≤
          mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q) ∧
        (mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q ≤
          (l * m : ℝ) * (1 + μ * D ^ (1 - p.toReal * q.toReal)) *
            mixedFunNorm n f p q)} = 1 := by
      have huniv : {ω | ∀ f ∈ concentratedSet n K p q R S₀ δ,
          ((l : ℝ) ^ (1 / p.toReal) * (m : ℝ) ^ (1 / q.toReal) *
            (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
            (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ) * mixedFunNorm n f p q ≤
            mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q) ∧
          (mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q ≤
            (l * m : ℝ) * (1 + μ * D ^ (1 - p.toReal * q.toReal)) *
              mixedFunNorm n f p q)} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro f _
        rcases hlm with rfl | rfl
        · have h0 : mixedSeqNorm (fun idx : Fin 0 × Fin m ↦ f (W idx ω)) p q = 0 :=
            mixedSeqNorm_fin_zero_left rfl _ p q
          have hz : (0 : ℝ) ^ (1 / p.toReal) = 0 := Real.zero_rpow (one_div_pos.2 hp_pos).ne'
          simp only [CharP.cast_eq_zero, one_div] at hz ⊢
          simp [h0, hz]
        · have h0 : mixedSeqNorm (fun idx : Fin l × Fin 0 ↦ f (W idx ω)) p q = 0 :=
            mixedSeqNorm_fin_zero_right rfl _ p q
          have hz : (0 : ℝ) ^ (1 / q.toReal) = 0 := Real.zero_rpow (one_div_pos.2 hq_pos).ne'
          simp only [CharP.cast_eq_zero, one_div] at hz ⊢
          simp [h0, hz]
      rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]
    rw [hprob_one]
    have hexp_nn : 0 ≤ 3 * a * Real.exp
        (-b * (μ ^ 2 * (l * m : ℝ) * (1 - δ) ^ (2 * (p.toReal * q.toReal)) *
          D ^ (2 * (1 - p.toReal * q.toReal)) /
          (12 * R ^ (2 * (n : ℝ) * q.toReal) * S₀ ^ (2 * p.toReal) +
            D ^ (1 - p.toReal * q.toReal) * R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal))) :=
      by positivity
    linarith only [hexp_nn]
  push Not at hlm
  obtain ⟨hl0, hm0⟩ := hlm
  have hl_pos : 0 < l := Nat.pos_of_ne_zero hl0
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  by_cases hVne : (unitConcentratedSet n K p q R S₀ δ).Nonempty
  · have hD_pos : 0 < D :=
      d_pos_of_unitConcentratedSet_nonempty hp hq hptop hqtop hR hS₀ hsym hdec hreg hIdem hδ1
        hn hVne
    set lambda : ℝ := μ * (l * m : ℝ) * (1 - δ) ^ (p.toReal * q.toReal) *
      D ^ (1 - p.toReal * q.toReal) / (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal)
    have hlam_nn : 0 ≤ lambda := by positivity
    have hc_tail := hchain hR hS₀ hlam_nn hW_indep hW_unif
    dsimp only at hc_tail
    let E : Set Ω := {ω | ∃ f ∈ unitConcentratedSet n K p q R S₀ δ,
      lambda ≤ |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) f ω|}
    let Good : Set Ω := {ω | ∀ f ∈ concentratedSet n K p q R S₀ δ,
      ((l : ℝ) ^ (1 / p.toReal) * (m : ℝ) ^ (1 / q.toReal) *
        (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
        (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ) * mixedFunNorm n f p q ≤
        mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q) ∧
      (mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q ≤
        (l * m : ℝ) * (1 + μ * D ^ (1 - p.toReal * q.toReal)) * mixedFunNorm n f p q)}
    have hEc_sub_Good : Eᶜ ⊆ Good := by
      intro ω hω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
      intro f hf
      rcases eq_or_lt_of_le (mixedFunNorm_nonneg n f p q) with hf0 | hf_pos
      · have hf_eq0 := mixedFunNorm_eq_zero_imp hp hq hdec hreg hf.1 hf0.symm
        have hseq0 : mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q = 0 := by
          rw [show (fun idx : Fin l × Fin m ↦ f (W idx ω)) = 0 from funext fun idx ↦ hf_eq0 _,
            mixedSeqNorm_def, mixedLpNorm_zero]
        simp [← hf0, hseq0]
      · set u : Pt n → ℝ := (mixedFunNorm n f p q)⁻¹ • f
        have hu_mem : u ∈ unitConcentratedSet n K p q R S₀ δ :=
          unitConcentratedSet_normalize hf hf_pos
        obtain ⟨hu_low, hu_hi⟩ := thm4_4_sampling_unit (W := W) hn hl_pos hm_pos hp hq hptop hqtop
          hR1 hS₀1 hδ0 hδ1 hμ0.le hsym hdec hreg hIdem rfl hD_pos hu_mem (hω u hu_mem).le
        have hf_eq : f = mixedFunNorm n f p q • u := by
          ext z; simp [u, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hf_pos.ne']
        have hseq_eq :
            mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q =
              mixedFunNorm n f p q *
                mixedSeqNorm (fun idx : Fin l × Fin m ↦ u (W idx ω)) p q := by
          conv_lhs => rw [hf_eq]
          rw [show (fun idx : Fin l × Fin m ↦ (mixedFunNorm n f p q • u) (W idx ω)) =
              mixedFunNorm n f p q • fun idx : Fin l × Fin m ↦ u (W idx ω) from rfl,
            mixedSeqNorm_smul_eq, abs_of_nonneg hf_pos.le]
        rw [hseq_eq]
        constructor
        · calc (l : ℝ) ^ (1 / p.toReal) * (m : ℝ) ^ (1 / q.toReal) *
                (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
                (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ) * mixedFunNorm n f p q
              = ((l : ℝ) ^ (1 / p.toReal) * (m : ℝ) ^ (1 / q.toReal) *
                  (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
                  (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ)) *
                  mixedFunNorm n f p q := by ring
            _ ≤ mixedSeqNorm (fun idx : Fin l × Fin m ↦ u (W idx ω)) p q *
                  mixedFunNorm n f p q := mul_le_mul_of_nonneg_right hu_low hf_pos.le
            _ = mixedFunNorm n f p q *
                  mixedSeqNorm (fun idx : Fin l × Fin m ↦ u (W idx ω)) p q := by ring
        · calc mixedFunNorm n f p q *
                mixedSeqNorm (fun idx : Fin l × Fin m ↦ u (W idx ω)) p q
              = mixedSeqNorm (fun idx : Fin l × Fin m ↦ u (W idx ω)) p q *
                  mixedFunNorm n f p q := by ring
            _ ≤ (l * m : ℝ) * (1 + μ * D ^ (1 - p.toReal * q.toReal)) * mixedFunNorm n f p q :=
                mul_le_mul_of_nonneg_right hu_hi hf_pos.le
    have hprob_le : 1 - P.real E ≤ P.real Good := by
      have h_univ : P Set.univ ≤ P E + P Eᶜ := by
        rw [← Set.union_compl_self E]
        exact measure_union_le E Eᶜ
      have h1 : (1 : ℝ≥0∞) ≤ P E + P Good := by
        calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
          _ ≤ P E + P Eᶜ := h_univ
          _ ≤ P E + P Good := add_le_add le_rfl (measure_mono hEc_sub_Good)
      have h1_real : 1 ≤ P.real E + P.real Good := by
        have htr := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨measure_ne_top P E, measure_ne_top P Good⟩) h1
        rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top P E) (measure_ne_top P Good)]
          at htr
        exact htr
      linarith only [h1_real]
    have hprob_ge :
        1 - 3 * a * Real.exp
            (-b * (μ ^ 2 * (l * m : ℝ) * (1 - δ) ^ (2 * (p.toReal * q.toReal)) *
              D ^ (2 * (1 - p.toReal * q.toReal)) /
              (12 * R ^ (2 * (n : ℝ) * q.toReal) * S₀ ^ (2 * p.toReal) +
                D ^ (1 - p.toReal * q.toReal) * R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal))) ≤
          1 - P.real E := by
      have h_arg := thm4_4_sample_prob_arg_le (n := n) hp hq hptop hqtop hR1 hS₀1 hδ0 hδ1 hμ0 hμ1
        hD_pos hl_pos hm_pos hb_pos
      dsimp only at h_arg
      have h_exp :
          Real.exp (-b * lambda ^ 2 /
            (12 * (l * m : ℝ) * R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal)) +
              lambda)) ≤
          Real.exp (-b * (μ ^ 2 * (l * m : ℝ) * (1 - δ) ^ (2 * (p.toReal * q.toReal)) *
            D ^ (2 * (1 - p.toReal * q.toReal)) /
            (12 * R ^ (2 * (n : ℝ) * q.toReal) * S₀ ^ (2 * p.toReal) +
              D ^ (1 - p.toReal * q.toReal) * R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal))) :=
        Real.exp_le_exp.2 h_arg
      have h_tail_le :
          P.real E ≤
            3 * a * Real.exp
              (-b * (μ ^ 2 * (l * m : ℝ) * (1 - δ) ^ (2 * (p.toReal * q.toReal)) *
                D ^ (2 * (1 - p.toReal * q.toReal)) /
                (12 * R ^ (2 * (n : ℝ) * q.toReal) * S₀ ^ (2 * p.toReal) +
                  D ^ (1 - p.toReal * q.toReal) * R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal))) :=
        hc_tail.trans (mul_le_mul_of_nonneg_left h_exp (by positivity))
      linarith only [h_tail_le]
    exact hprob_ge.trans hprob_le
  · rw [Set.not_nonempty_iff_eq_empty] at hVne
    have hprob_one : P.real {ω | ∀ f ∈ concentratedSet n K p q R S₀ δ,
        ((l : ℝ) ^ (1 / p.toReal) * (m : ℝ) ^ (1 / q.toReal) *
          (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
          (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ) * mixedFunNorm n f p q ≤
          mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q) ∧
        (mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q ≤
          (l * m : ℝ) * (1 + μ * D ^ (1 - p.toReal * q.toReal)) *
            mixedFunNorm n f p q)} = 1 := by
      have huniv : {ω | ∀ f ∈ concentratedSet n K p q R S₀ δ,
          ((l : ℝ) ^ (1 / p.toReal) * (m : ℝ) ^ (1 / q.toReal) *
            (1 - δ) ^ (p.toReal * q.toReal) * D ^ (1 - p.toReal * q.toReal) /
            (R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal) * (1 - μ) * mixedFunNorm n f p q ≤
            mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q) ∧
          (mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q ≤
            (l * m : ℝ) * (1 + μ * D ^ (1 - p.toReal * q.toReal)) *
              mixedFunNorm n f p q)} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro f hf
        have hf0 : mixedFunNorm n f p q = 0 := by
          by_contra hne0
          have hf_pos : 0 < mixedFunNorm n f p q :=
            lt_of_le_of_ne (mixedFunNorm_nonneg n f p q) (Ne.symm hne0)
          have hmem := unitConcentratedSet_normalize hf hf_pos
          simp [hVne] at hmem
        have hf_eq0 := mixedFunNorm_eq_zero_imp hp hq hdec hreg hf.1 hf0
        have hseq0 : mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) p q = 0 := by
          rw [show (fun idx : Fin l × Fin m ↦ f (W idx ω)) = 0 from funext fun idx ↦ hf_eq0 _,
            mixedSeqNorm_def, mixedLpNorm_zero]
        simp [hf0, hseq0]
      rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]
    rw [hprob_one]
    have hexp_nn : 0 ≤ 3 * a * Real.exp
        (-b * (μ ^ 2 * (l * m : ℝ) * (1 - δ) ^ (2 * (p.toReal * q.toReal)) *
          D ^ (2 * (1 - p.toReal * q.toReal)) /
          (12 * R ^ (2 * (n : ℝ) * q.toReal) * S₀ ^ (2 * p.toReal) +
            D ^ (1 - p.toReal * q.toReal) * R ^ ((n : ℝ) * q.toReal) * S₀ ^ p.toReal))) :=
      by positivity
    linarith only [hexp_nn]

end MainTheorem4_4

end Papers.arxiv_2102_08632
