module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, "The Boundary
   Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations",
   arXiv:2111.02384, https://arxiv.org/abs/2111.02384. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Geometry.BoundedSymmetricDomain.UnitBall
public import Papers.arxiv_2111_02384.Defs

import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Hilbert Half-Spaces, Antilinear Splitting, and Unit-Ball Möbius Adjoint Identities

Formalization of Section 2 preliminary Hilbert-space geometry and operator calculus for
M. Mateljević and N. Mutavdžić, *"The Boundary Schwarz lemma for harmonic and pluriharmonic
mappings and some generalisations"* (`arXiv:2111.02384v5`, source `SchNM_MM_Malay.tex`):

1. **Claim 2.3 (`\label{531-1}`)**: Normal-vector adjoint characterization
   `realAdjoint (Df a) n_b = λ • n_a` for differentiable maps preserving half-spaces, together with
   unit-ball boundary normal corollaries for complex Hilbert, real Hilbert, and mixed
   real-to-complex Hilbert mappings.
2. **Operator splitting & Claim 2.8**: Decomposition `L_ℝ(V₁, V₂) = L_ℂ(V₁, V₂) ⊕ L̄_ℂ(V₁, V₂)`
   for real-linear maps and bounded real-linear operators, `realAdjoint` vs. Hermitian adjoint
   `L†`, construction of the bounded antilinear adjoint `antilinearAdjoint` (`L₂‡`) satisfying
   `⟪L₂‡ w, z⟫ = conj ⟪w, L₂ z⟫`, and counterexample to the literal conjugate-free equation in the
   proof of Claim 2.8.
3. **Lemma 2.6 & Lemma 2.7 (`\label{LemHil}`)**: Explicit `mobiusA` operator calculus for Rudin's
   Möbius involution `Complex.unitBallMobius`, biholomorphicity on `{z | 1 - ⟪ξ, z⟫ ≠ 0}` around
   the closed unit ball, the full general identity on `closedBall 0 1`, an origin counterexample to
   the paper's interior claim on `𝔹₁`, and the repaired unit-sphere boundary identity.

## Main declarations

* `Papers.«arxiv-2111.02384».claim_2_3_tangent`,
  `Papers.«arxiv-2111.02384».claim_2_3_halfSpace`,
  `Papers.«arxiv-2111.02384».boundary_normal_eq_smul_ball`,
  `Papers.«arxiv-2111.02384».boundary_normal_eq_smul_ball_differentiableAt`,
  `Papers.«arxiv-2111.02384».real_boundary_normal_eq_smul_ball`,
  `Papers.«arxiv-2111.02384».realMixedAdjoint`,
  `Papers.«arxiv-2111.02384».mixed_boundary_normal_eq_smul_ball`: Claim 2.3 and unit-ball normal
  lemmas.
* `Papers.«arxiv-2111.02384».linearMap_complex_and_conj_eq_zero`,
  `Papers.«arxiv-2111.02384».linearMap_real_eq_complex_add_antilinear`,
  `Papers.«arxiv-2111.02384».continuousLinearMap_real_eq_complex_add_antilinear`,
  `Papers.«arxiv-2111.02384».claim_2_8_complexLinear`,
  `Papers.«arxiv-2111.02384».antilinearAdjoint`,
  `Papers.«arxiv-2111.02384».antilinearAdjoint_paper_eq_false`: operator splitting, Claim 2.8, and
  conjugate-free witness.
* `Papers.«arxiv-2111.02384».mobiusA`, `Papers.«arxiv-2111.02384».mobiusA_comp_mobiusA`,
  `Papers.«arxiv-2111.02384».mobiusA_apply_self`, `Papers.«arxiv-2111.02384».adjoint_mobiusA`,
  `Papers.«arxiv-2111.02384».unitBallMobius_eq_mobiusA`,
  `Papers.«arxiv-2111.02384».hasFDerivAt_unitBallMobius_of_ne_zero_denom`,
  `Papers.«arxiv-2111.02384».isBiholomorphicOn_nhd_closedBall_unitBallMobius`: Lemma 2.6.
* `Papers.«arxiv-2111.02384».adjoint_fderiv_unitBallMobius_apply`,
  `Papers.«arxiv-2111.02384».lemma_2_7_counterexample`,
  `Papers.«arxiv-2111.02384».adjoint_fderiv_unitBallMobius_sphere`,
  `Papers.«arxiv-2111.02384».realAdjoint_fderiv_unitBallMobius_sphere`: Lemma 2.7 general formula,
  counterexample on `𝔹₁`, and boundary repair on `∂𝔹₁`.

## Source correspondence

* `SchNM_MM_Malay.tex:406-457` (Claim 2.3 `\label{531-1}`).
* `SchNM_MM_Malay.tex:498-598` (Lemma 2.6, Lemma 2.7 `\label{LemHil}`, `L_ℝ = L_ℂ ⊕ L̄_ℂ`,
  Claim 2.8).

## Formalization notes

* `SchNM_MM_Malay.tex:530-564` (Lemma 2.7 `\label{LemHil}`): states the boundary identity
  `Dφ_ξ(z₀)† φ_ξ(z₀) = ((1 - ‖ξ‖²) / ‖1 - ⟪z₀, ξ⟫‖²) z₀` for all `z₀ ∈ 𝔹₁`, omitting the
  boundary-only term `((1 - ‖ξ‖²)(‖z₀‖² - 1) / (‖1 - ⟪ξ, z₀⟫‖² (1 - ⟪z₀, ξ⟫))) ξ`; witnessed at
  `H₁ = ℂ`, `ξ = 1/2`, `z₀ = 0` where LHS evaluates to `-3/8 ≠ 0` (`lemma_2_7_counterexample`)
  and repaired on `∂𝔹₁` (`adjoint_fderiv_unitBallMobius_sphere`).
* `SchNM_MM_Malay.tex:597` (Proof of Claim 2.8): writes `⟪L₂‡(w), z⟫ = ⟪w, L₂(z)⟫` instead of
  `⟪L₂‡(w), z⟫ = conj ⟪w, L₂(z)⟫`; witnessed on `ℂ` with `L₂ = Complex.conjCLE`
  (`antilinearAdjoint_paper_eq_false`) and proved in corrected conjugate form
  (`antilinearAdjoint_inner_left`).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02384

open InnerProductSpace Metric Set Filter
open scoped ComplexConjugate Topology

/-! ### 1. Claim 2.3 and Unit-Ball Boundary Normal Lemmas -/

section Claim23

private lemma le_of_continuous_nhdsGT {g : ℝ → ℝ} (hg : Continuous g)
    (hneg : ∀ ε : ℝ, 0 < ε → g ε ≤ 0) : g 0 ≤ 0 := by
  have htend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
    (hg.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hneg ε hε)

private lemma mem_ball_add_smul_of_real_inner_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a v : E} (ha : ‖a‖ = 1) (hv : inner ℝ v a < 0) (hv0 : v ≠ 0)
    {t : ℝ} (ht1 : 0 < t) (ht2 : t < (-inner ℝ v a) / ‖v‖ ^ 2) :
    a + t • v ∈ Metric.ball (0 : E) 1 := by
  rw [mem_ball_zero_iff]
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have hsq : ‖a + t • v‖ ^ 2 < 1 := by
    rw [norm_add_sq_real, ha, one_pow, norm_smul, Real.norm_of_nonneg ht1.le, mul_pow,
      inner_smul_right, real_inner_comm v a]
    have hlt : t * ‖v‖ ^ 2 < -inner ℝ v a := (lt_div_iff₀ hv_pos).mp ht2
    nlinarith [ht1]
  nlinarith [norm_nonneg (a + t • v)]

private lemma tendsto_slope_ball_ray {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : E₁ → E₂} {L : E₁ →L[ℝ] E₂} {a v : E₁}
    (hf : HasFDerivWithinAt f L (Metric.closedBall (0 : E₁) 1) a) {t0 : ℝ} (ht0 : 0 < t0)
    (hmaps : MapsTo (fun t : ℝ ↦ a + t • v) (Ioo 0 t0) (Metric.closedBall (0 : E₁) 1)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (f (a + t • v) - f a)) (𝓝[>] 0) (𝓝 (L v)) := by
  have hray : HasDerivWithinAt (fun t : ℝ ↦ a + t • v) v (Ioo 0 t0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a |>.hasDerivWithinAt
  have hd_within : HasDerivWithinAt (fun t : ℝ ↦ f (a + t • v)) (L v) (Ioo 0 t0) 0 :=
    hf.comp_hasDerivWithinAt_of_eq 0 hray hmaps (by simp)
  have hsl := (hasDerivWithinAt_iff_tendsto_slope'
    (fun (h : (0 : ℝ) ∈ Ioo (0 : ℝ) t0) ↦ lt_irrefl _ h.1)).mp hd_within
  have hnhds : 𝓝[Ioo (0 : ℝ) t0] 0 = 𝓝[>] (0 : ℝ) :=
    le_antisymm (nhdsWithin_mono 0 fun _ hx ↦ hx.1)
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT ht0))
  rw [hnhds] at hsl
  refine hsl.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t _ ↦ ?_)
  simp [slope, vsub_eq_sub, sub_zero]

section ComplexHilbert

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private lemma eq_smul_unit_of_re_inner_orth {x n : H₁} (hn : ‖n‖ = 1)
    (h : ∀ v : H₁, (inner ℂ n v).re = 0 → (inner ℂ x v).re = 0) :
    x = (inner ℂ n x).re • n := by
  let _ : InnerProductSpace ℝ H₁ := InnerProductSpace.complexToReal
  set lam0 : ℝ := (inner ℂ n x).re
  have hnn : inner ℝ n n = 1 := by
    rw [real_inner_eq_re_inner, inner_self_eq_norm_sq_to_K, hn]
    norm_num
  have hnx : inner ℝ n (x - lam0 • n) = 0 := by
    rw [inner_sub_right, inner_smul_right, hnn, mul_one, real_inner_eq_re_inner]
    change (inner ℂ n x).re - lam0 = 0
    ring
  have hre0 : (inner ℂ x (x - lam0 • n)).re = 0 :=
    h (x - lam0 • n) (by simpa only [real_inner_eq_re_inner, RCLike.re_to_complex] using hnx)
  have horth : inner ℝ x (x - lam0 • n) = 0 := by
    simpa only [real_inner_eq_re_inner, RCLike.re_to_complex] using hre0
  have hsq : inner ℝ (x - lam0 • n) (x - lam0 • n) = 0 := by
    rw [inner_sub_left, horth, inner_smul_left, hnx, mul_zero, sub_self]
  rw [real_inner_self_eq_norm_sq] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma hasDerivAt_re_inner_ray {f : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {a : H₁}
    (hf : HasFDerivAt f L a) (n_b : H₂) :
    HasDerivAt (fun r : ℝ ↦ (inner ℂ n_b (f (r • a))).re) (inner ℂ n_b (L a)).re 1 := by
  let φ : H₂ →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ n_b).restrictScalars ℝ)
  have hray : HasDerivAt (fun r : ℝ ↦ r • a) a 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const a
  have hcomp := (φ.hasFDerivAt.comp a hf).comp_hasDerivAt_of_eq 1 hray (by simp)
  simpa [φ] using hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by simp [φ])

private lemma hasDerivWithinAt_re_inner_ray {f : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {a : H₁}
    (ha : ‖a‖ = 1) (hf : HasFDerivWithinAt f L (Metric.closedBall (0 : H₁) 1) a) (n_b : H₂) :
    HasDerivWithinAt (fun r : ℝ ↦ (inner ℂ n_b (f (r • a))).re)
      (inner ℂ n_b (L a)).re (Set.Icc 0 1) 1 := by
  let φ : H₂ →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ n_b).restrictScalars ℝ)
  have hmaps : MapsTo (fun r : ℝ ↦ r • a) (Set.Icc (0 : ℝ) 1) (Metric.closedBall (0 : H₁) 1) := by
    intro r hr
    rw [mem_closedBall_zero_iff, norm_smul, ha, mul_one, Real.norm_of_nonneg hr.1]
    exact hr.2
  have hray : HasDerivWithinAt (fun r : ℝ ↦ r • a) a (Set.Icc (0 : ℝ) 1) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.smul_const a
  have hf' := φ.hasFDerivWithinAt.comp a hf (mapsTo_univ _ _)
  have hcomp := hf'.comp_hasDerivWithinAt_of_eq 1 hray hmaps (by simp)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_) ?_ <;>
    simp [φ]

private lemma re_inner_sub_eps_smul_neg {n X : H₁} (hn : ‖n‖ = 1)
    (hX : (inner ℂ n X).re ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    (inner ℂ n (X - ε • n)).re < 0 := by
  rw [inner_sub_right, Complex.sub_re, show ε • n = (ε : ℂ) • n from rfl, inner_smul_right,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    inner_self_eq_norm_sq_to_K, hn]
  norm_num
  linarith

section CompleteComplexHilbert

variable [CompleteSpace H₁] [CompleteSpace H₂]

private lemma claim23_conclusion {L : H₁ →L[ℝ] H₂} {n_a : H₁} {n_b : H₂}
    (hna : ‖n_a‖ = 1) (hnb : ‖n_b‖ = 1)
    (hle : ∀ v : H₁, (inner ℂ n_a v).re ≤ 0 → (inner ℂ n_b (L v)).re ≤ 0) :
    let lam : ℝ := (inner ℂ n_a (realAdjoint L n_b)).re
    0 ≤ lam ∧ realAdjoint L n_b = lam • n_a ∧ lam = ‖realAdjoint L n_b‖ ∧
      lam = (inner ℂ n_b (L n_a)).re ∧ lam ≤ ‖L n_a‖ := by
  have horth : ∀ v : H₁, (inner ℂ n_a v).re = 0 →
      (inner ℂ (realAdjoint L n_b) v).re = 0 := fun v hv ↦ by
    have h1 := hle v hv.le
    have h2 := hle (-v) (by rw [inner_neg_right, Complex.neg_re, hv, neg_zero])
    rw [map_neg, inner_neg_right, Complex.neg_re] at h2
    rw [realAdjoint_inner_left]
    exact le_antisymm h1 (by linarith)
  have hcol := eq_smul_unit_of_re_inner_orth hna horth
  set lam : ℝ := (inner ℂ n_a (realAdjoint L n_b)).re
  have hlam_eq : lam = (inner ℂ n_b (L n_a)).re := by
    dsimp [lam]
    rw [realAdjoint_inner_right, ← inner_conj_symm (L n_a) n_b, Complex.conj_re]
  have hneg_na : (inner ℂ n_a (-n_a)).re ≤ 0 := by
    rw [inner_neg_right, Complex.neg_re, inner_self_eq_norm_sq_to_K, hna]
    norm_num
  have hLneg := hle (-n_a) hneg_na
  rw [map_neg, inner_neg_right, Complex.neg_re] at hLneg
  have hlam_nn : 0 ≤ lam := by linarith [hlam_eq]
  have hnorm_adj : lam = ‖realAdjoint L n_b‖ := by
    rw [hcol, norm_smul, hna, mul_one, Real.norm_of_nonneg hlam_nn]
  have hle_norm : lam ≤ ‖L n_a‖ := by
    rw [hlam_eq]
    exact (Complex.re_le_norm (inner ℂ n_b (L n_a))).trans
      (by simpa [hnb] using norm_inner_le_norm n_b (L n_a))
  exact ⟨hlam_nn, hcol, hnorm_adj, hlam_eq, hle_norm⟩

/-- **Claim 2.3 (i) & (iii)** (`\label{531-1}`, tangent-half-space form):
if `L` maps `halfSpace 0 n_a` into `halfSpace 0 n_b`, then `realAdjoint L n_b = lam • n_a`
for a strictly positive `lam = ‖realAdjoint L n_b‖ = Re ⟪n_b, L n_a⟫ ≤ ‖L n_a‖`. -/
theorem claim_2_3_tangent {f : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {a n_a : H₁} {n_b : H₂}
    (_hf : HasFDerivAt f L a) (hna : ‖n_a‖ = 1) (hnb : ‖n_b‖ = 1)
    (hmaps : MapsTo L (halfSpace 0 n_a) (halfSpace 0 n_b)) :
    ∃ lam : ℝ, 0 < lam ∧ realAdjoint L n_b = lam • n_a ∧
      lam = ‖realAdjoint L n_b‖ ∧ lam = (inner ℂ n_b (L n_a)).re ∧ lam ≤ ‖L n_a‖ := by
  have hle_zero : ∀ X : H₁, (inner ℂ n_a X).re < 0 → (inner ℂ n_b (L X)).re < 0 := fun X hX ↦ by
    simpa [mem_halfSpace_iff] using hmaps (by simpa [mem_halfSpace_iff] using hX)
  have hle_nonpos : ∀ X : H₁, (inner ℂ n_a X).re ≤ 0 → (inner ℂ n_b (L X)).re ≤ 0 := fun X hX ↦ by
    have hcont : Continuous fun ε : ℝ ↦ (inner ℂ n_b (L (X - ε • n_a))).re :=
      Complex.continuous_re.comp (continuous_const.inner
        (L.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))))
    simpa using le_of_continuous_nhdsGT hcont fun ε hε ↦
      (hle_zero _ (re_inner_sub_eps_smul_neg hna hX hε)).le
  obtain ⟨_, hcol, hnorm, heq, hle⟩ := claim23_conclusion hna hnb hle_nonpos
  have hneg_mem : -n_a ∈ halfSpace (0 : H₁) n_a := by
    rw [mem_halfSpace_iff, sub_zero, inner_neg_right, Complex.neg_re,
      inner_self_eq_norm_sq_to_K, hna]
    norm_num
  have hneg_map := hmaps hneg_mem
  rw [mem_halfSpace_iff, sub_zero, map_neg, inner_neg_right, Complex.neg_re] at hneg_map
  exact ⟨_, by linarith [heq], hcol, hnorm, heq, hle⟩

/-- **Claim 2.3 (ii), (iii), and (iv)** (`\label{531-1}`, nonlinear half-space form):
if `HasFDerivAt f L a` and `MapsTo f (halfSpace a n_a) (halfSpace (f a) n_b)`, then
`realAdjoint L n_b = lam • n_a` with `0 ≤ lam`, `realAdjoint L n_b ≠ 0 → 0 < lam`,
`lam = ‖realAdjoint L n_b‖ = Re ⟪n_b, L n_a⟫ ≤ ‖L n_a‖`, and when `‖a‖ = 1` and `n_a = a`,
`HasDerivAt (fun r : ℝ ↦ (inner ℂ n_b (f (r • a))).re) lam 1`. -/
theorem claim_2_3_halfSpace {f : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {a n_a : H₁} {n_b : H₂}
    (hf : HasFDerivAt f L a) (hna : ‖n_a‖ = 1) (hnb : ‖n_b‖ = 1)
    (hmaps : MapsTo f (halfSpace a n_a) (halfSpace (f a) n_b)) :
    (∃ lam : ℝ, 0 ≤ lam ∧ realAdjoint L n_b = lam • n_a ∧
      (realAdjoint L n_b ≠ 0 → 0 < lam) ∧ lam = ‖realAdjoint L n_b‖ ∧
      lam = (inner ℂ n_b (L n_a)).re ∧ lam ≤ ‖L n_a‖ ∧
      (‖a‖ = 1 → n_a = a →
        HasDerivAt (fun r : ℝ ↦ (inner ℂ n_b (f (r • a))).re) lam 1)) := by
  have hle_neg : ∀ v : H₁, (inner ℂ n_a v).re < 0 → (inner ℂ n_b (L v)).re ≤ 0 := fun v hv ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ f (a + t • v)) (L v) 0 := by
      have hray : HasDerivAt (fun t : ℝ ↦ a + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
      exact (by simpa using hf : HasFDerivAt f L (a + (0 : ℝ) • v)).comp_hasDerivAt 0 hray
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (a + t • v) - f a)) (𝓝[>] 0) (𝓝 (L v)) := by
      simpa [zero_add, zero_smul, add_zero] using hd.tendsto_slope_zero_right
    have hre_tend : Tendsto (fun t : ℝ ↦ (inner ℂ n_b (t⁻¹ • (f (a + t • v) - f a))).re)
        (𝓝[>] 0) (𝓝 (inner ℂ n_b (L v)).re) :=
      (Complex.continuous_re.comp
        ((continuous_const (y := n_b)).inner (continuous_id (X := H₂)))).continuousAt.tendsto.comp
        hslope
    refine le_of_tendsto hre_tend ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmem : a + t • v ∈ halfSpace a n_a := by
      rw [mem_halfSpace_iff, add_sub_cancel_left, show t • v = (t : ℂ) • v from rfl,
        inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_neg_of_pos_of_neg ht hv
    have hfm := hmaps hmem
    rw [mem_halfSpace_iff] at hfm
    have hslope_re :
        (inner ℂ n_b (t⁻¹ • (f (a + t • v) - f a))).re =
          t⁻¹ * (inner ℂ n_b (f (a + t • v) - f a)).re := by
      rw [show t⁻¹ • (f (a + t • v) - f a) = ((t⁻¹ : ℝ) : ℂ) • (f (a + t • v) - f a) from rfl,
        inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hslope_re]
    exact (mul_neg_of_pos_of_neg (inv_pos.mpr ht) hfm).le
  have hle_nonpos : ∀ v : H₁, (inner ℂ n_a v).re ≤ 0 → (inner ℂ n_b (L v)).re ≤ 0 := fun v hv ↦ by
    have hcont : Continuous fun ε : ℝ ↦ (inner ℂ n_b (L (v - ε • n_a))).re :=
      Complex.continuous_re.comp (continuous_const.inner
        (L.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))))
    simpa using le_of_continuous_nhdsGT hcont fun ε hε ↦
      hle_neg _ (re_inner_sub_eps_smul_neg hna hv hε)
  obtain ⟨hnn, hcol, hnorm, heq, hle⟩ := claim23_conclusion hna hnb hle_nonpos
  refine ⟨_, hnn, hcol, ?_, hnorm, heq, hle, fun _ hna_eq ↦ ?_⟩
  · intro hne
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      apply hne
      rw [hcol, ← h0, zero_smul]
    · exact hpos
  · rw [heq, hna_eq]
    exact hasDerivAt_re_inner_ray hf n_b

/-- Unit-ball boundary normal characterization for a complex Hilbert mapping differentiable within
`closedBall 0 1` at `a ∈ sphere 0 1` with `f a ∈ sphere 0 1`. -/
theorem boundary_normal_eq_smul_ball {f : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {a : H₁}
    (hmaps : MapsTo f (Metric.ball (0 : H₁) 1) (Metric.ball (0 : H₂) 1))
    (ha : a ∈ Metric.sphere (0 : H₁) 1) (hfa : f a ∈ Metric.sphere (0 : H₂) 1)
    (hf : HasFDerivWithinAt f L (Metric.closedBall (0 : H₁) 1) a) :
    ∃ lam : ℝ, 0 ≤ lam ∧ realAdjoint L (f a) = lam • a ∧ lam = ‖realAdjoint L (f a)‖ ∧
      lam = (inner ℂ (f a) (L a)).re ∧ lam ≤ ‖L a‖ ∧
      HasDerivWithinAt (fun r : ℝ ↦ (inner ℂ (f a) (f (r • a))).re) lam (Set.Icc 0 1) 1 := by
  have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
  have hfa_norm : ‖f a‖ = 1 := mem_sphere_zero_iff_norm.mp hfa
  have hle_neg : ∀ v : H₁, (inner ℂ a v).re < 0 → (inner ℂ (f a) (L v)).re ≤ 0 := fun v hv ↦ by
    by_cases hv0 : v = 0
    · simp [hv0]
    let _ : InnerProductSpace ℝ H₁ := InnerProductSpace.complexToReal
    have hv_real : inner ℝ v a < 0 := by
      simpa [real_inner_comm, real_inner_eq_re_inner] using hv
    set t0 : ℝ := (-inner ℝ v a) / ‖v‖ ^ 2
    have ht0 : 0 < t0 := div_pos (neg_pos.mpr hv_real) (sq_pos_of_pos (norm_pos_iff.mpr hv0))
    have ht_ball : ∀ t : ℝ, 0 < t → t < t0 → a + t • v ∈ Metric.ball (0 : H₁) 1 :=
      fun t ht1 ht2 ↦ mem_ball_add_smul_of_real_inner_neg ha_norm hv_real hv0 ht1 ht2
    have hslope := tendsto_slope_ball_ray hf ht0
      fun t ht ↦ ball_subset_closedBall (ht_ball t ht.1 ht.2)
    have hre_tend : Tendsto (fun t : ℝ ↦ (inner ℂ (f a) (t⁻¹ • (f (a + t • v) - f a))).re)
        (𝓝[>] 0) (𝓝 (inner ℂ (f a) (L v)).re) :=
      (Complex.continuous_re.comp
        ((continuous_const (y := f a)).inner (continuous_id (X := H₂)))).continuousAt.tendsto.comp
        hslope
    refine le_of_tendsto hre_tend ?_
    filter_upwards [Ioo_mem_nhdsGT ht0] with t ht
    have hhs := ball_subset_halfSpace hfa_norm (hmaps (ht_ball t ht.1 ht.2))
    rw [mem_halfSpace_iff] at hhs
    have hslope_re :
        (inner ℂ (f a) (t⁻¹ • (f (a + t • v) - f a))).re =
          t⁻¹ * (inner ℂ (f a) (f (a + t • v) - f a)).re := by
      rw [show t⁻¹ • (f (a + t • v) - f a) = ((t⁻¹ : ℝ) : ℂ) • (f (a + t • v) - f a) from rfl,
        inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hslope_re]
    exact (mul_neg_of_pos_of_neg (inv_pos.mpr ht.1) hhs).le
  have hle_nonpos : ∀ v : H₁, (inner ℂ a v).re ≤ 0 → (inner ℂ (f a) (L v)).re ≤ 0 := fun v hv ↦ by
    have hcont : Continuous fun ε : ℝ ↦ (inner ℂ (f a) (L (v - ε • a))).re :=
      Complex.continuous_re.comp (continuous_const.inner
        (L.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))))
    simpa using le_of_continuous_nhdsGT hcont fun ε hε ↦
      hle_neg _ (re_inner_sub_eps_smul_neg ha_norm hv hε)
  obtain ⟨hnn, hcol, hnorm, heq, hle⟩ := claim23_conclusion ha_norm hfa_norm hle_nonpos
  refine ⟨_, hnn, hcol, hnorm, heq, hle, ?_⟩
  rw [heq]
  exact hasDerivWithinAt_re_inner_ray ha_norm hf (f a)

/-- `DifferentiableAt ℝ` corollary of `boundary_normal_eq_smul_ball` using `fderiv ℝ f a`. -/
theorem boundary_normal_eq_smul_ball_differentiableAt {f : H₁ → H₂} {a : H₁}
    (hmaps : MapsTo f (Metric.ball (0 : H₁) 1) (Metric.ball (0 : H₂) 1))
    (ha : a ∈ Metric.sphere (0 : H₁) 1) (hfa : f a ∈ Metric.sphere (0 : H₂) 1)
    (hf : DifferentiableAt ℝ f a) :
    ∃ lam : ℝ, 0 ≤ lam ∧ realAdjoint (fderiv ℝ f a) (f a) = lam • a ∧
      lam = ‖realAdjoint (fderiv ℝ f a) (f a)‖ ∧
      lam = (inner ℂ (f a) (fderiv ℝ f a a)).re ∧ lam ≤ ‖fderiv ℝ f a a‖ ∧
      HasDerivWithinAt (fun r : ℝ ↦ (inner ℂ (f a) (f (r • a))).re) lam (Set.Icc 0 1) 1 :=
  boundary_normal_eq_smul_ball hmaps ha hfa hf.hasFDerivAt.hasFDerivWithinAt

end CompleteComplexHilbert

end ComplexHilbert

section RealHilbert

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private lemma eq_smul_unit_of_real_inner_orth {x n : E₁} (hn : ‖n‖ = 1)
    (h : ∀ v : E₁, inner ℝ n v = 0 → inner ℝ x v = 0) :
    x = inner ℝ n x • n := by
  set lam0 : ℝ := inner ℝ n x
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hnx : inner ℝ n (x - lam0 • n) = 0 := by
    rw [inner_sub_right, inner_smul_right, hnn, mul_one]
    change inner ℝ n x - lam0 = 0
    ring
  have horth : inner ℝ x (x - lam0 • n) = 0 := h (x - lam0 • n) hnx
  have hsq : inner ℝ (x - lam0 • n) (x - lam0 • n) = 0 := by
    rw [inner_sub_left, horth, inner_smul_left, hnx, mul_zero, sub_self]
  rw [real_inner_self_eq_norm_sq] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

section CompleteRealHilbert

variable [CompleteSpace E₁] [CompleteSpace E₂]

/-- Real Hilbert-space unit-ball boundary normal characterization for a map differentiable within
`closedBall 0 1` at `a ∈ sphere 0 1` with `f a ∈ sphere 0 1`. -/
theorem real_boundary_normal_eq_smul_ball {f : E₁ → E₂} {L : E₁ →L[ℝ] E₂} {a : E₁}
    (hmaps : MapsTo f (Metric.ball (0 : E₁) 1) (Metric.ball (0 : E₂) 1))
    (ha : a ∈ Metric.sphere (0 : E₁) 1) (hfa : f a ∈ Metric.sphere (0 : E₂) 1)
    (hf : HasFDerivWithinAt f L (Metric.closedBall (0 : E₁) 1) a) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ContinuousLinearMap.adjoint L (f a) = lam • a ∧
      lam = ‖ContinuousLinearMap.adjoint L (f a)‖ ∧ lam = inner ℝ (L a) (f a) ∧
      lam ≤ ‖L a‖ ∧
      HasDerivWithinAt (fun r : ℝ ↦ inner ℝ (f (r • a)) (f a)) lam (Set.Icc 0 1) 1 := by
  have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
  have hfa_norm : ‖f a‖ = 1 := mem_sphere_zero_iff_norm.mp hfa
  have hle_neg : ∀ v : E₁, inner ℝ v a < 0 → inner ℝ (L v) (f a) ≤ 0 := fun v hv ↦ by
    by_cases hv0 : v = 0
    · simp [hv0]
    set t0 : ℝ := (-inner ℝ v a) / ‖v‖ ^ 2
    have ht0 : 0 < t0 := div_pos (neg_pos.mpr hv) (sq_pos_of_pos (norm_pos_iff.mpr hv0))
    have ht_ball : ∀ t : ℝ, 0 < t → t < t0 → a + t • v ∈ Metric.ball (0 : E₁) 1 :=
      fun t ht1 ht2 ↦ mem_ball_add_smul_of_real_inner_neg ha_norm hv hv0 ht1 ht2
    have hslope := tendsto_slope_ball_ray hf ht0
      fun t ht ↦ ball_subset_closedBall (ht_ball t ht.1 ht.2)
    have hre_tend : Tendsto (fun t : ℝ ↦ inner ℝ (t⁻¹ • (f (a + t • v) - f a)) (f a))
        (𝓝[>] 0) (𝓝 (inner ℝ (L v) (f a))) :=
      (((continuous_id (X := E₂)).inner (continuous_const (y := f a))) :
        Continuous fun w : E₂ ↦ inner ℝ w (f a)).continuousAt.tendsto.comp hslope
    refine le_of_tendsto hre_tend ?_
    filter_upwards [Ioo_mem_nhdsGT ht0] with t ht
    have hhs := ball_subset_realHalfSpace hfa_norm (hmaps (ht_ball t ht.1 ht.2))
    rw [mem_realHalfSpace_iff] at hhs
    rw [inner_smul_left, starRingEnd_apply, star_trivial]
    exact (mul_neg_of_pos_of_neg (inv_pos.mpr ht.1) hhs).le
  have hle_nonpos : ∀ v : E₁, inner ℝ v a ≤ 0 → inner ℝ (L v) (f a) ≤ 0 := fun v hv ↦ by
    have hcont : Continuous fun ε : ℝ ↦ inner ℝ (L (v - ε • a)) (f a) :=
      (L.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))).inner
        continuous_const
    have h0 := le_of_continuous_nhdsGT hcont fun ε hε ↦ hle_neg _ (by
      rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, ha_norm, one_pow, mul_one]
      linarith)
    simpa using h0
  have horth : ∀ v : E₁, inner ℝ a v = 0 →
      inner ℝ (ContinuousLinearMap.adjoint L (f a)) v = 0 := fun v hv ↦ by
    have hva : inner ℝ v a = 0 := by rwa [real_inner_comm]
    have h1 := hle_nonpos v hva.le
    have h2 := hle_nonpos (-v) (by rw [inner_neg_left, hva, neg_zero])
    rw [map_neg, inner_neg_left] at h2
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    exact le_antisymm h1 (by linarith)
  have hcol := eq_smul_unit_of_real_inner_orth ha_norm horth
  set lam : ℝ := inner ℝ a (ContinuousLinearMap.adjoint L (f a))
  have hlam_eq : lam = inner ℝ (L a) (f a) := ContinuousLinearMap.adjoint_inner_right L a (f a)
  have hLneg := hle_nonpos (-a) (by
    rw [inner_neg_left, real_inner_self_eq_norm_sq, ha_norm]; norm_num)
  rw [map_neg, inner_neg_left] at hLneg
  have hlam_nn : 0 ≤ lam := by linarith [hlam_eq]
  have hnorm_adj : lam = ‖ContinuousLinearMap.adjoint L (f a)‖ := by
    rw [hcol, norm_smul, ha_norm, mul_one, Real.norm_of_nonneg hlam_nn]
  have hle_norm : lam ≤ ‖L a‖ := by
    rw [hlam_eq]
    simpa [hfa_norm] using real_inner_le_norm (L a) (f a)
  refine ⟨lam, hlam_nn, hcol, hnorm_adj, hlam_eq, hle_norm, ?_⟩
  rw [hlam_eq]
  let φ : E₂ →L[ℝ] ℝ := (innerSL ℝ (f a)).comp (ContinuousLinearMap.id ℝ E₂)
  have hmaps_ray : MapsTo (fun r : ℝ ↦ r • a) (Set.Icc (0 : ℝ) 1) (Metric.closedBall (0 : E₁) 1) :=
    fun r hr ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, ha_norm, mul_one, Real.norm_of_nonneg hr.1]
      exact hr.2
  have hray : HasDerivWithinAt (fun r : ℝ ↦ r • a) a (Set.Icc (0 : ℝ) 1) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.smul_const a
  have hf' := φ.hasFDerivWithinAt.comp a hf (mapsTo_univ _ _)
  have hcomp := hf'.comp_hasDerivWithinAt_of_eq 1 hray hmaps_ray (by simp)
  simpa only [φ, Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, real_inner_comm] using hcomp

end CompleteRealHilbert

end RealHilbert

section MixedHilbert

variable {E₁ H₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Adjoint `H₂ →L[ℝ] E₁` of a bounded `ℝ`-linear operator `L : E₁ →L[ℝ] H₂` from a real
Hilbert space to a complex Hilbert space equipped with the real inner product `Re ⟪·, ·⟫_ℂ`. -/
def realMixedAdjoint (L : E₁ →L[ℝ] H₂) : H₂ →L[ℝ] E₁ :=
  let : InnerProductSpace ℝ H₂ := InnerProductSpace.complexToReal
  ContinuousLinearMap.adjoint L

theorem realMixedAdjoint_def (L : E₁ →L[ℝ] H₂) :
    realMixedAdjoint L =
      let : InnerProductSpace ℝ H₂ := InnerProductSpace.complexToReal
      ContinuousLinearMap.adjoint L := by
  rfl

@[simp]
theorem realMixedAdjoint_inner_left (L : E₁ →L[ℝ] H₂) (w : H₂) (x : E₁) :
    inner ℝ (realMixedAdjoint L w) x = (inner ℂ w (L x)).re := by
  let : InnerProductSpace ℝ H₂ := InnerProductSpace.complexToReal
  rw [realMixedAdjoint_def]
  dsimp only
  simpa only [real_inner_eq_re_inner, RCLike.re_to_complex] using
    ContinuousLinearMap.adjoint_inner_left L x w

@[simp]
theorem realMixedAdjoint_inner_right (L : E₁ →L[ℝ] H₂) (x : E₁) (w : H₂) :
    inner ℝ x (realMixedAdjoint L w) = (inner ℂ (L x) w).re := by
  rw [real_inner_comm, realMixedAdjoint_inner_left, ← inner_conj_symm (L x) w, Complex.conj_re]

/-- Mixed real-to-complex Hilbert unit-ball boundary normal characterization (used for harmonic
mappings `Bⁿ → 𝔹`). -/
theorem mixed_boundary_normal_eq_smul_ball {f : E₁ → H₂} {L : E₁ →L[ℝ] H₂} {a : E₁}
    (hmaps : MapsTo f (Metric.ball (0 : E₁) 1) (Metric.ball (0 : H₂) 1))
    (ha : a ∈ Metric.sphere (0 : E₁) 1) (hfa : f a ∈ Metric.sphere (0 : H₂) 1)
    (hf : HasFDerivWithinAt f L (Metric.closedBall (0 : E₁) 1) a) :
    ∃ lam : ℝ, 0 ≤ lam ∧ realMixedAdjoint L (f a) = lam • a ∧
      lam = ‖realMixedAdjoint L (f a)‖ ∧ lam = (inner ℂ (f a) (L a)).re ∧ lam ≤ ‖L a‖ ∧
      HasDerivWithinAt (fun r : ℝ ↦ (inner ℂ (f a) (f (r • a))).re) lam (Set.Icc 0 1) 1 := by
  let : InnerProductSpace ℝ H₂ := InnerProductSpace.complexToReal
  obtain ⟨lam, hlam_nn, hcol, hnorm, heq, hle, hd⟩ :=
    real_boundary_normal_eq_smul_ball (E₁ := E₁) (E₂ := H₂) hmaps ha hfa hf
  refine ⟨lam, hlam_nn, ?_, ?_, ?_, hle, ?_⟩
  · simpa only [realMixedAdjoint_def] using hcol
  · simpa only [realMixedAdjoint_def] using hnorm
  · rw [heq, real_inner_eq_re_inner, RCLike.re_to_complex, ← inner_conj_symm (f a) (L a),
      Complex.conj_re]
  · refine hd.congr (fun r _ ↦ ?_) ?_
    · rw [real_inner_eq_re_inner, RCLike.re_to_complex, ← inner_conj_symm (f a) (f (r • a)),
        Complex.conj_re]
    · rw [real_inner_eq_re_inner, RCLike.re_to_complex,
        ← inner_conj_symm (f a) (f ((1 : ℝ) • a)), Complex.conj_re]

end MixedHilbert

end Claim23

/-! ### 2. Real/Complex/Antilinear Operator Splitting & Claim 2.8 -/

section AntilinearSplitting

section VectorSpaces

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

/-- `L_ℂ(V₁, V₂) ∩ L̄_ℂ(V₁, V₂) = {0}`: a map that is both `ℂ`-linear and `ℂ`-antilinear
vanishes identically. -/
theorem linearMap_complex_and_conj_eq_zero {L : V₁ →ₗ[ℝ] V₂}
    (hlin : ∀ c : ℂ, ∀ v : V₁, L (c • v) = c • L v)
    (hconj : ∀ c : ℂ, ∀ v : V₁, L (c • v) = conj c • L v) : L = 0 := by
  ext v
  have hI := (hlin Complex.I v).symm.trans (hconj Complex.I v)
  rw [Complex.conj_I, neg_smul] at hI
  have hsum : Complex.I • L v + Complex.I • L v = 0 := by
    calc Complex.I • L v + Complex.I • L v = -(Complex.I • L v) + Complex.I • L v := by rw [← hI]
      _ = 0 := neg_add_cancel _
  have h2 : (2 : ℂ) • L v = 0 := by
    calc (2 : ℂ) • L v = -(Complex.I • (Complex.I • L v + Complex.I • L v)) := by
          rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, neg_add_eq_sub]
          module
      _ = 0 := by rw [hsum, smul_zero, neg_zero]
  have hv0 := congrArg ((2 : ℂ)⁻¹ • ·) h2
  simpa [smul_smul] using hv0

private lemma complex_smul_decomp {V : Type*} [AddCommGroup V] [Module ℂ V] (z : ℂ) (x : V) :
    z • x = (z.re : ℂ) • x + (z.im : ℂ) • (Complex.I • x) := by
  rw [smul_smul, ← add_smul]
  congr 1
  apply Complex.ext <;> simp

private lemma complex_I_smul_decomp {V : Type*} [AddCommGroup V] [Module ℂ V] (z : ℂ) (x : V) :
    Complex.I • (z • x) = -((z.im : ℂ) • x) + (z.re : ℂ) • (Complex.I • x) := by
  rw [smul_smul, smul_smul, ← neg_smul, ← add_smul]
  congr 1
  apply Complex.ext <;> simp

private def complexPartLinear (L : V₁ →ₗ[ℝ] V₂) : V₁ →ₗ[ℂ] V₂ where
  toFun ζ := (2⁻¹ : ℝ) • (L ζ - Complex.I • L (Complex.I • ζ))
  map_add' x y := by
    simp only [smul_add, map_add, smul_sub, sub_add_sub_comm]
  map_smul' z x := by
    have hre : L ((z.re : ℂ) • x) = (z.re : ℂ) • L x := L.map_smul z.re x
    have him : L ((z.im : ℂ) • (Complex.I • x)) = (z.im : ℂ) • L (Complex.I • x) :=
      L.map_smul z.im (Complex.I • x)
    have him' : L ((z.im : ℂ) • x) = (z.im : ℂ) • L x := L.map_smul z.im x
    have hre' : L ((z.re : ℂ) • (Complex.I • x)) = (z.re : ℂ) • L (Complex.I • x) :=
      L.map_smul z.re (Complex.I • x)
    simp only [RingHom.id_apply]
    rw [complex_smul_decomp z x, map_add, hre, him, ← complex_smul_decomp z x,
      complex_I_smul_decomp z x, map_add, map_neg, him', hre']
    change ((2⁻¹ : ℝ) : ℂ) • ((((z.re : ℂ) • L x + (z.im : ℂ) • L (Complex.I • x)) -
        Complex.I • (-((z.im : ℂ) • L x) + (z.re : ℂ) • L (Complex.I • x)))) =
      z • (((2⁻¹ : ℝ) : ℂ) • (L x - Complex.I • L (Complex.I • x)))
    have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by apply Complex.ext <;> simp
    have hzI : (z.re : ℂ) * Complex.I - (z.im : ℂ) = z * Complex.I := by
      apply Complex.ext <;> simp
    rw [smul_add, smul_neg, smul_smul, smul_smul]
    calc ((2⁻¹ : ℝ) : ℂ) • ((z.re : ℂ) • L x + (z.im : ℂ) • L (Complex.I • x) -
            (-((Complex.I * (z.im : ℂ)) • L x) + (Complex.I * (z.re : ℂ)) • L (Complex.I • x)))
        = ((2⁻¹ : ℝ) : ℂ) • (((z.re : ℂ) + Complex.I * (z.im : ℂ)) • L x -
            ((z.re : ℂ) * Complex.I - (z.im : ℂ)) • L (Complex.I • x)) := by module
      _ = z • ((2⁻¹ : ℝ) : ℂ) • (L x - Complex.I • L (Complex.I • x)) := by
          rw [hz, hzI]; module

private def antilinearPartLinear (L : V₁ →ₗ[ℝ] V₂) : V₁ →ₛₗ[starRingEnd ℂ] V₂ where
  toFun ζ := (2⁻¹ : ℝ) • (L ζ + Complex.I • L (Complex.I • ζ))
  map_add' x y := by
    simp only [smul_add, map_add]
    abel
  map_smul' z x := by
    have hre : L ((z.re : ℂ) • x) = (z.re : ℂ) • L x := L.map_smul z.re x
    have him : L ((z.im : ℂ) • (Complex.I • x)) = (z.im : ℂ) • L (Complex.I • x) :=
      L.map_smul z.im (Complex.I • x)
    have him' : L ((z.im : ℂ) • x) = (z.im : ℂ) • L x := L.map_smul z.im x
    have hre' : L ((z.re : ℂ) • (Complex.I • x)) = (z.re : ℂ) • L (Complex.I • x) :=
      L.map_smul z.re (Complex.I • x)
    rw [complex_smul_decomp z x, map_add, hre, him, ← complex_smul_decomp z x,
      complex_I_smul_decomp z x, map_add, map_neg, him', hre']
    change ((2⁻¹ : ℝ) : ℂ) • ((((z.re : ℂ) • L x + (z.im : ℂ) • L (Complex.I • x)) +
        Complex.I • (-((z.im : ℂ) • L x) + (z.re : ℂ) • L (Complex.I • x)))) =
      starRingEnd ℂ z • (((2⁻¹ : ℝ) : ℂ) • (L x + Complex.I • L (Complex.I • x)))
    have hcz : (z.re : ℂ) - Complex.I * (z.im : ℂ) = conj z := by apply Complex.ext <;> simp
    have hczI : (z.re : ℂ) * Complex.I + (z.im : ℂ) = conj z * Complex.I := by
      apply Complex.ext <;> simp
    calc ((2⁻¹ : ℝ) : ℂ) • ((((z.re : ℂ) • L x + (z.im : ℂ) • L (Complex.I • x)) +
            Complex.I • (-((z.im : ℂ) • L x) + (z.re : ℂ) • L (Complex.I • x))))
        = ((2⁻¹ : ℝ) : ℂ) • (((z.re : ℂ) - Complex.I * (z.im : ℂ)) • L x +
            ((z.re : ℂ) * Complex.I + (z.im : ℂ)) • L (Complex.I • x)) := by
          congr 1
          rw [smul_add, smul_neg, smul_smul, smul_smul]
          module
      _ = starRingEnd ℂ z • ((2⁻¹ : ℝ) : ℂ) • (L x + Complex.I • L (Complex.I • x)) := by
          rw [hcz, hczI]; module

private def antilinearToReal (f : V₁ →ₛₗ[starRingEnd ℂ] V₂) : V₁ →ₗ[ℝ] V₂ where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    change f (r • x) = r • f x
    simpa [Complex.conj_ofReal] using f.map_smulₛₗ (r : ℂ) x

/-- Unique decomposition `L_ℝ(V₁, V₂) = L_ℂ(V₁, V₂) ⊕ L̄_ℂ(V₁, V₂)` of any `ℝ`-linear map into
complex-linear and complex-antilinear parts. -/
theorem linearMap_real_eq_complex_add_antilinear (L : V₁ →ₗ[ℝ] V₂) :
    ∃! p : (V₁ →ₗ[ℂ] V₂) × (V₁ →ₛₗ[starRingEnd ℂ] V₂),
      ∀ ζ : V₁, L ζ = p.1 ζ + p.2 ζ := by
  have hsum : ∀ ζ : V₁, L ζ = complexPartLinear L ζ + antilinearPartLinear L ζ := fun ζ ↦ by
    change L ζ = ((2⁻¹ : ℝ) : ℂ) • (L ζ - Complex.I • L (Complex.I • ζ)) +
      ((2⁻¹ : ℝ) : ℂ) • (L ζ + Complex.I • L (Complex.I • ζ))
    module
  refine ⟨⟨complexPartLinear L, antilinearPartLinear L⟩, hsum, ?_⟩
  rintro ⟨M₁, M₂⟩ hM
  have hdiff1 : M₁.restrictScalars ℝ - (complexPartLinear L).restrictScalars ℝ =
      antilinearToReal (antilinearPartLinear L) - antilinearToReal M₂ := by
    ext ζ
    simp only [LinearMap.sub_apply, LinearMap.coe_restrictScalars]
    change M₁ ζ - complexPartLinear L ζ = antilinearPartLinear L ζ - M₂ ζ
    rw [sub_eq_sub_iff_add_eq_add]
    calc M₁ ζ + M₂ ζ = L ζ := (hM ζ).symm
      _ = complexPartLinear L ζ + antilinearPartLinear L ζ := hsum ζ
      _ = antilinearPartLinear L ζ + complexPartLinear L ζ := add_comm _ _
  set D : V₁ →ₗ[ℝ] V₂ := M₁.restrictScalars ℝ - (complexPartLinear L).restrictScalars ℝ
  have hD0 : D = 0 := linearMap_complex_and_conj_eq_zero
    (fun c v ↦ by simp [D, map_smul, smul_sub])
    (fun c v ↦ by
      rw [hdiff1]
      change antilinearPartLinear L (c • v) - M₂ (c • v) =
        conj c • (antilinearPartLinear L v - M₂ v)
      simp only [map_smulₛₗ, smul_sub])
  have hM1 : M₁ = complexPartLinear L := by
    ext ζ
    simpa [D] using sub_eq_zero.mp (LinearMap.congr_fun hD0 ζ)
  have hM2 : M₂ = antilinearPartLinear L := by
    ext ζ
    have h0 : antilinearPartLinear L ζ - M₂ ζ = 0 :=
      LinearMap.congr_fun (hdiff1.symm.trans hD0) ζ
    exact (sub_eq_zero.mp h0).symm
  exact Prod.ext hM1 hM2

end VectorSpaces

section HilbertOperators

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Reinterpret a bounded `ℂ`-antilinear operator `L₂ : H₁ →SL[starRingEnd ℂ] H₂` as a bounded
`ℝ`-linear operator `H₁ →L[ℝ] H₂`. -/
def antilinearToRealCLM (L₂ : H₁ →SL[starRingEnd ℂ] H₂) : H₁ →L[ℝ] H₂ :=
  ⟨antilinearToReal (L₂ : H₁ →ₛₗ[starRingEnd ℂ] H₂), L₂.continuous⟩

theorem antilinearToRealCLM_def (L₂ : H₁ →SL[starRingEnd ℂ] H₂) :
    (antilinearToRealCLM L₂ : H₁ → H₂) = L₂ := by
  rfl

@[simp]
theorem antilinearToRealCLM_apply (L₂ : H₁ →SL[starRingEnd ℂ] H₂) (z : H₁) :
    antilinearToRealCLM L₂ z = L₂ z := by
  rfl

/-- Unique bounded decomposition `L = L₁ + L₂` of a bounded `ℝ`-linear operator `L : H₁ →L[ℝ] H₂`
into a bounded `ℂ`-linear operator `L₁` and a bounded `ℂ`-antilinear operator `L₂`. -/
theorem continuousLinearMap_real_eq_complex_add_antilinear (L : H₁ →L[ℝ] H₂) :
    ∃! p : (H₁ →L[ℂ] H₂) × (H₁ →SL[starRingEnd ℂ] H₂),
      ∀ ζ : H₁, L ζ = p.1 ζ + p.2 ζ := by
  have hI_norm : ∀ ζ : H₁, ‖Complex.I • L (Complex.I • ζ)‖ ≤ ‖L‖ * ‖ζ‖ := fun ζ ↦ by
    rw [norm_smul, Complex.norm_I, one_mul]
    calc ‖L (Complex.I • ζ)‖ ≤ ‖L‖ * ‖Complex.I • ζ‖ := L.le_opNorm _
      _ = ‖L‖ * ‖ζ‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 : ∀ ζ : H₁, ‖complexPartLinear (L : H₁ →ₗ[ℝ] H₂) ζ‖ ≤ ‖L‖ * ‖ζ‖ := fun ζ ↦ by
    change ‖(2⁻¹ : ℝ) • (L ζ - Complex.I • L (Complex.I • ζ))‖ ≤ ‖L‖ * ‖ζ‖
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hLζ := L.le_opNorm ζ
    have hIζ := hI_norm ζ
    calc 2⁻¹ * ‖L ζ - Complex.I • L (Complex.I • ζ)‖
        ≤ 2⁻¹ * (‖L ζ‖ + ‖Complex.I • L (Complex.I • ζ)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ 2⁻¹ * (‖L‖ * ‖ζ‖ + ‖L‖ * ‖ζ‖) := by gcongr
      _ = ‖L‖ * ‖ζ‖ := by ring
  have h2 : ∀ ζ : H₁, ‖antilinearPartLinear (L : H₁ →ₗ[ℝ] H₂) ζ‖ ≤ ‖L‖ * ‖ζ‖ := fun ζ ↦ by
    change ‖(2⁻¹ : ℝ) • (L ζ + Complex.I • L (Complex.I • ζ))‖ ≤ ‖L‖ * ‖ζ‖
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hLζ := L.le_opNorm ζ
    have hIζ := hI_norm ζ
    calc 2⁻¹ * ‖L ζ + Complex.I • L (Complex.I • ζ)‖
        ≤ 2⁻¹ * (‖L ζ‖ + ‖Complex.I • L (Complex.I • ζ)‖) := by gcongr; exact norm_add_le _ _
      _ ≤ 2⁻¹ * (‖L‖ * ‖ζ‖ + ‖L‖ * ‖ζ‖) := by gcongr
      _ = ‖L‖ * ‖ζ‖ := by ring
  let C₁ : H₁ →L[ℂ] H₂ := (complexPartLinear (L : H₁ →ₗ[ℝ] H₂)).mkContinuous ‖L‖ h1
  let C₂ : H₁ →SL[starRingEnd ℂ] H₂ :=
    (antilinearPartLinear (L : H₁ →ₗ[ℝ] H₂)).mkContinuous ‖L‖ h2
  have hsum : ∀ ζ : H₁, L ζ = C₁ ζ + C₂ ζ := fun ζ ↦ by
    change L ζ = ((2⁻¹ : ℝ) : ℂ) • (L ζ - Complex.I • L (Complex.I • ζ)) +
      ((2⁻¹ : ℝ) : ℂ) • (L ζ + Complex.I • L (Complex.I • ζ))
    module
  refine ⟨⟨C₁, C₂⟩, hsum, ?_⟩
  rintro ⟨M₁, M₂⟩ hM
  have hboth := (linearMap_real_eq_complex_add_antilinear (L : H₁ →ₗ[ℝ] H₂)).unique
    (y₁ := ((M₁ : H₁ →ₗ[ℂ] H₂), (M₂ : H₁ →ₛₗ[starRingEnd ℂ] H₂)))
    (y₂ := ((C₁ : H₁ →ₗ[ℂ] H₂), (C₂ : H₁ →ₛₗ[starRingEnd ℂ] H₂)))
    (fun ζ ↦ hM ζ) (fun ζ ↦ hsum ζ)
  exact Prod.ext (ContinuousLinearMap.coe_injective (congrArg Prod.fst hboth))
    (ContinuousLinearMap.coe_injective (congrArg Prod.snd hboth))

section CompleteHilbertOperators

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- **Claim 2.8 (complex-linear part)**: for a bounded `ℂ`-linear operator `L : H₁ →L[ℂ] H₂`,
its real adjoint agrees with its Hermitian adjoint: `L^* = L^†`. -/
theorem claim_2_8_complexLinear (L : H₁ →L[ℂ] H₂) :
    realAdjoint (L.restrictScalars ℝ) = (ContinuousLinearMap.adjoint L).restrictScalars ℝ := by
  rw [realAdjoint_eq_iff]
  intro z w
  simp [ContinuousLinearMap.adjoint_inner_left]

private lemma antilinear_realAdjoint_smul (L₂ : H₁ →SL[starRingEnd ℂ] H₂) (c : ℂ) (w : H₂) :
    realAdjoint (antilinearToRealCLM L₂) (c • w) =
      conj c • realAdjoint (antilinearToRealCLM L₂) w := by
  let _ : InnerProductSpace ℝ H₁ := InnerProductSpace.complexToReal
  apply ext_inner_right ℝ
  intro z
  rw [real_inner_eq_re_inner, real_inner_eq_re_inner, RCLike.re_to_complex,
    RCLike.re_to_complex, realAdjoint_inner_left]
  change (inner ℂ (c • w) (L₂ z)).re =
    (inner ℂ (conj c • realAdjoint (antilinearToRealCLM L₂) w) z).re
  rw [inner_smul_left, inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hmulL : inner ℂ (realAdjoint (antilinearToRealCLM L₂) w) (c • z) =
      c * inner ℂ (realAdjoint (antilinearToRealCLM L₂) w) z := by
    rw [inner_smul_right]
  have hmulR : inner ℂ w (antilinearToRealCLM L₂ (c • z)) =
      conj c * inner ℂ w (L₂ z) := by
    rw [antilinearToRealCLM_apply, map_smulₛₗ, inner_smul_right]
  have hadj := realAdjoint_inner_left (antilinearToRealCLM L₂) w (c • z)
  rw [hmulR, hmulL] at hadj
  simpa [Complex.mul_re] using hadj.symm

/-- Bounded antilinear adjoint `L₂‡ : H₂ →SL[starRingEnd ℂ] H₁` of a bounded `ℂ`-antilinear
operator `L₂ : H₁ →SL[starRingEnd ℂ] H₂`, characterized by `⟪L₂‡ w, z⟫ = conj ⟪w, L₂ z⟫` and
agreeing with `realAdjoint (antilinearToRealCLM L₂)`. -/
def antilinearAdjoint (L₂ : H₁ →SL[starRingEnd ℂ] H₂) : H₂ →SL[starRingEnd ℂ] H₁ where
  toFun w := realAdjoint (antilinearToRealCLM L₂) w
  map_add' x y := map_add (realAdjoint (antilinearToRealCLM L₂)) x y
  map_smul' c w := antilinear_realAdjoint_smul L₂ c w
  cont := (realAdjoint (antilinearToRealCLM L₂)).continuous

theorem antilinearAdjoint_def (L₂ : H₁ →SL[starRingEnd ℂ] H₂) :
    (antilinearAdjoint L₂ : H₂ → H₁) = realAdjoint (antilinearToRealCLM L₂) := by
  rfl

theorem antilinearAdjoint_apply (L₂ : H₁ →SL[starRingEnd ℂ] H₂) (w : H₂) :
    antilinearAdjoint L₂ w = realAdjoint (antilinearToRealCLM L₂) w := by
  rfl

theorem realAdjoint_antilinear (L₂ : H₁ →SL[starRingEnd ℂ] H₂) :
    realAdjoint (antilinearToRealCLM L₂) = antilinearToRealCLM (antilinearAdjoint L₂) := by
  ext w
  rfl

@[simp]
theorem antilinearAdjoint_inner_left (L₂ : H₁ →SL[starRingEnd ℂ] H₂) (w : H₂) (z : H₁) :
    inner ℂ (antilinearAdjoint L₂ w) z = conj (inner ℂ w (L₂ z)) := by
  apply Complex.ext
  · rw [Complex.conj_re, antilinearAdjoint_apply]
    exact realAdjoint_inner_left (antilinearToRealCLM L₂) w z
  · have hmulL : (inner ℂ (antilinearAdjoint L₂ w) z * Complex.I).re =
        (inner ℂ (antilinearAdjoint L₂ w) (Complex.I • z)).re := by
      rw [inner_smul_right, mul_comm]
    have hmulR : (conj (inner ℂ w (L₂ z)) * Complex.I).re =
        (conj (inner ℂ w (L₂ (Complex.I • z)))).re := by
      rw [map_smulₛₗ, Complex.conj_I, inner_smul_right, map_mul, map_neg,
        Complex.conj_I, neg_neg, mul_comm]
    have him := hmulL.trans
      ((realAdjoint_inner_left (antilinearToRealCLM L₂) w (Complex.I • z)).trans hmulR.symm)
    simpa using him

@[simp]
theorem antilinearAdjoint_inner_right (L₂ : H₁ →SL[starRingEnd ℂ] H₂) (z : H₁) (w : H₂) :
    inner ℂ z (antilinearAdjoint L₂ w) = conj (inner ℂ (L₂ z) w) := by
  rw [← inner_conj_symm z (antilinearAdjoint L₂ w), antilinearAdjoint_inner_left,
    Complex.conj_conj, inner_conj_symm]

/-- **Erratum witness on `SchNM_MM_Malay.tex:597`**:
the literal equation `⟪L₂‡(w), z⟫ = ⟪w, L₂(z)⟫` written in the proof of Claim 2.8 is false on
`ℂ` with `L₂ = Complex.conjCLE` (both inner-product conventions fail at `w = 1`,
`z = Complex.I`). -/
theorem antilinearAdjoint_paper_eq_false :
    let L₂ : ℂ →SL[starRingEnd ℂ] ℂ :=
      { toFun := conj
        map_add' := map_add conj
        map_smul' := fun c x ↦ by simp
        cont := Complex.continuous_conj }
    ¬ (∃ T : ℂ →SL[starRingEnd ℂ] ℂ, ∀ z w : ℂ, inner ℂ (T w) z = inner ℂ w (L₂ z)) ∧
    ¬ (∃ T : ℂ →SL[starRingEnd ℂ] ℂ, ∀ z w : ℂ, inner ℂ z (T w) = inner ℂ (L₂ z) w) := by
  intro L₂
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hT⟩
    have h1 : conj (T 1) = L₂ 1 := by simpa [Complex.inner] using hT (1 : ℂ) (1 : ℂ)
    have hT1 : T 1 = 1 := by
      have h1' := congrArg conj h1
      simpa [L₂] using h1'
    have hI := hT Complex.I (1 : ℂ)
    rw [hT1] at hI
    have hI' : Complex.I = -Complex.I := by simpa [L₂, Complex.inner] using hI
    have him := congrArg Complex.im hI'
    norm_num at him
  · rintro ⟨T, hT⟩
    have h1 : T 1 = conj (L₂ 1) := by simpa [Complex.inner] using hT (1 : ℂ) (1 : ℂ)
    have hT1 : T 1 = 1 := by simpa [L₂] using h1
    have hI := hT Complex.I (1 : ℂ)
    rw [hT1] at hI
    have hI' : -Complex.I = Complex.I := by simpa [L₂, Complex.inner] using hI
    have him := congrArg Complex.im hI'
    norm_num at him

end CompleteHilbertOperators

end HilbertOperators

end AntilinearSplitting

/-! ### 3. Lemma 2.6 and Lemma 2.7 (`\label{LemHil}`) -/

section MobiusLemma26And27

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]

/-- Rudin's linear operator `A(v) = s_ξ v + ((1 + s_ξ)⁻¹ ⟪ξ, v⟫) ξ` (`s_ξ = √(1 - ‖ξ‖²)`) in
Lemma 2.6 (`SchNM_MM_Malay.tex:508-518`). -/
def mobiusA (ξ : H₁) : H₁ →L[ℂ] H₁ :=
  (Real.sqrt (1 - ‖ξ‖ ^ 2) : ℂ) • ContinuousLinearMap.id ℂ H₁ +
    ((1 + (Real.sqrt (1 - ‖ξ‖ ^ 2) : ℂ))⁻¹) • (innerSL ℂ ξ).smulRight ξ

theorem mobiusA_def (ξ : H₁) :
    mobiusA ξ =
      (Real.sqrt (1 - ‖ξ‖ ^ 2) : ℂ) • ContinuousLinearMap.id ℂ H₁ +
        ((1 + (Real.sqrt (1 - ‖ξ‖ ^ 2) : ℂ))⁻¹) • (innerSL ℂ ξ).smulRight ξ := by
  rfl

@[simp]
theorem mobiusA_apply (ξ v : H₁) :
    mobiusA ξ v =
      (Real.sqrt (1 - ‖ξ‖ ^ 2) : ℂ) • v +
        ((1 + (Real.sqrt (1 - ‖ξ‖ ^ 2) : ℂ))⁻¹ * inner ℂ ξ v) • ξ := by
  rw [mobiusA_def]
  simp [smul_smul]

omit [InnerProductSpace ℂ H₁] in
private lemma one_add_sqrt_one_sub_norm_sq_ne_zero {ξ : H₁} :
    (1 + (Real.sqrt (1 - ‖ξ‖ ^ 2) : ℂ)) ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by linarith [Real.sqrt_nonneg (1 - ‖ξ‖ ^ 2)])

omit [InnerProductSpace ℂ H₁] in
private lemma sqrt_one_sub_norm_sq_sq {ξ : H₁} (hξ : ξ ∈ Metric.ball (0 : H₁) 1) :
    (Real.sqrt (1 - ‖ξ‖ ^ 2) : ℂ) ^ 2 = ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [mem_ball_zero_iff] at hξ
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [norm_nonneg ξ])]

omit [InnerProductSpace ℂ H₁] in
private lemma ofReal_norm_sq_eq_one_sub_sqrt_sq {ξ : H₁} (hξ : ξ ∈ Metric.ball (0 : H₁) 1) :
    ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 - (Real.sqrt (1 - ‖ξ‖ ^ 2) : ℂ) ^ 2 := by
  rw [sqrt_one_sub_norm_sq_sq hξ, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private lemma inner_self_eq_ofReal_norm_sq (ξ : H₁) :
    inner ℂ ξ ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- **Lemma 2.6 (i)**: `A² = s_ξ² Id + ξ ⟪·, ξ⟫` for `ξ ∈ Metric.ball 0 1`. -/
theorem mobiusA_comp_mobiusA {ξ : H₁} (hξ : ξ ∈ Metric.ball (0 : H₁) 1) :
    (mobiusA ξ).comp (mobiusA ξ) =
      ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H₁ + (innerSL ℂ ξ).smulRight ξ := by
  set s : ℝ := Real.sqrt (1 - ‖ξ‖ ^ 2)
  have h1s_ne : (1 + (s : ℂ)) ≠ 0 := one_add_sqrt_one_sub_norm_sq_ne_zero
  have hs_sq : (s : ℂ) ^ 2 = ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) := sqrt_one_sub_norm_sq_sq hξ
  have hnorm : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 - (s : ℂ) ^ 2 := ofReal_norm_sq_eq_one_sub_sqrt_sq hξ
  ext v
  simp only [ContinuousLinearMap.comp_apply, mobiusA_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hinner : inner ℂ ξ ((s : ℂ) • v + ((1 + (s : ℂ))⁻¹ * inner ℂ ξ v) • ξ) =
      ((s : ℂ) + (1 + (s : ℂ))⁻¹ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * inner ℂ ξ v := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_ofReal_norm_sq]
    ring
  rw [smul_add, smul_smul, smul_smul, hinner,
    show (s : ℂ) * (s : ℂ) = ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) by rw [← sq, hs_sq], add_assoc, ← add_smul]
  congr 2
  have hc : (s : ℂ) * ((1 + (s : ℂ))⁻¹ * inner ℂ ξ v) +
      (1 + (s : ℂ))⁻¹ * (((s : ℂ) + (1 + (s : ℂ))⁻¹ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * inner ℂ ξ v) =
      inner ℂ ξ v := by
    rw [hnorm]
    field_simp [h1s_ne]
    ring
  exact hc

/-- **Lemma 2.6 (ii)**: `A ξ = ξ` for `ξ ∈ Metric.ball 0 1`. -/
theorem mobiusA_apply_self {ξ : H₁} (hξ : ξ ∈ Metric.ball (0 : H₁) 1) :
    mobiusA ξ ξ = ξ := by
  set s : ℝ := Real.sqrt (1 - ‖ξ‖ ^ 2)
  have h1s_ne : (1 + (s : ℂ)) ≠ 0 := one_add_sqrt_one_sub_norm_sq_ne_zero
  have hnorm : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 - (s : ℂ) ^ 2 := ofReal_norm_sq_eq_one_sub_sqrt_sq hξ
  rw [mobiusA_apply, inner_self_eq_ofReal_norm_sq, ← add_smul]
  have hcoeff : (s : ℂ) + (1 + (s : ℂ))⁻¹ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [hnorm]
    field_simp [h1s_ne]
    ring
  change ((s : ℂ) + (1 + (s : ℂ))⁻¹ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) • ξ = ξ
  rw [hcoeff, one_smul]

/-- **Lemma 2.6 (iii)**: `A† = A` (self-adjointness of `mobiusA ξ`). -/
theorem adjoint_mobiusA [CompleteSpace H₁] (ξ : H₁) :
    ContinuousLinearMap.adjoint (mobiusA ξ) = mobiusA ξ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [mobiusA_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    map_mul, Complex.conj_ofReal, map_inv₀, map_add, map_one, inner_conj_symm]
  ring

/-- Expression of Rudin's Möbius map `Complex.unitBallMobius ξ z` via `mobiusA ξ` for any
`ξ ∈ Metric.ball 0 1` and any `z` with `1 - ⟪ξ, z⟫_ℂ ≠ 0`. -/
theorem unitBallMobius_eq_mobiusA {ξ z : H₁} (hξ : ξ ∈ Metric.ball (0 : H₁) 1)
    (_hz : 1 - inner ℂ ξ z ≠ 0) :
    Complex.unitBallMobius ξ z = mobiusA ξ ((1 - inner ℂ ξ z)⁻¹ • (ξ - z)) := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    simp [mobiusA_apply, Complex.unitBallMobius_zero_left]
  set s : ℝ := Real.sqrt (1 - ‖ξ‖ ^ 2)
  have h1s_ne : (1 + (s : ℂ)) ≠ 0 := one_add_sqrt_one_sub_norm_sq_ne_zero
  have hnorm : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 - (s : ℂ) ^ 2 := ofReal_norm_sq_eq_one_sub_sqrt_sq hξ
  have hξ2_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hξ0)).ne'
  have h1ms2_ne : 1 - (s : ℂ) ^ 2 ≠ 0 := hnorm ▸ hξ2_ne
  rw [Complex.unitBallMobius_of_ne_zero hξ0, map_smul, mobiusA_apply]
  congr 1
  rw [inner_sub_right, inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_pow]
  have hcξ : (1 : ℂ) - (inner ℂ ξ z / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * (1 - (s : ℂ)) =
      (s : ℂ) + (1 + (s : ℂ))⁻¹ * (((‖ξ‖ ^ 2 : ℝ) : ℂ) - inner ℂ ξ z) := by
    rw [hnorm]
    field_simp [h1s_ne, h1ms2_ne]
    ring
  calc ξ - (inner ℂ ξ z / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) • ξ -
        (s : ℂ) • (z - (inner ℂ ξ z / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) • ξ)
      = ((1 : ℂ) - (inner ℂ ξ z / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * (1 - (s : ℂ))) • ξ - (s : ℂ) • z := by
        module
    _ = ((s : ℂ) + (1 + (s : ℂ))⁻¹ * (((‖ξ‖ ^ 2 : ℝ) : ℂ) - inner ℂ ξ z)) • ξ - (s : ℂ) • z := by
        rw [hcξ]
    _ = (s : ℂ) • (ξ - z) +
          ((1 + (s : ℂ))⁻¹ * (((‖ξ‖ ^ 2 : ℝ) : ℂ) - inner ℂ ξ z)) • ξ := by
        rw [add_smul, smul_sub]; abel

/-- **Lemma 2.6 (iv)**: explicit complex Fréchet derivative of `Complex.unitBallMobius ξ` on
`{z | 1 - ⟪ξ, z⟫ ≠ 0}`. -/
theorem hasFDerivAt_unitBallMobius_of_ne_zero_denom {ξ z : H₁}
    (hξ : ξ ∈ Metric.ball (0 : H₁) 1) (hz : 1 - inner ℂ ξ z ≠ 0) :
    HasFDerivAt (Complex.unitBallMobius ξ)
      ((mobiusA ξ).comp ((-(1 - inner ℂ ξ z)⁻¹) • ContinuousLinearMap.id ℂ H₁ +
        ((1 - inner ℂ ξ z)⁻¹ ^ 2) • (innerSL ℂ ξ).smulRight (ξ - z))) z := by
  let U : Set H₁ := {w | 1 - inner ℂ ξ w ≠ 0}
  have hU_open : IsOpen U :=
    (isClosed_singleton (x := (0 : ℂ))).preimage
      (continuous_const.sub (innerSL ℂ ξ).continuous) |>.isOpen_compl
  have heq : Complex.unitBallMobius ξ =ᶠ[𝓝 z]
      fun w ↦ mobiusA ξ ((1 - innerSL ℂ ξ w)⁻¹ • (ξ - w)) := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    exact unitBallMobius_eq_mobiusA hξ hw
  refine HasFDerivAt.congr_of_eventuallyEq ?_ heq
  have hd_inv : HasFDerivAt (fun w : H₁ ↦ (1 - innerSL ℂ ξ w)⁻¹)
      (((1 - inner ℂ ξ z)⁻¹ ^ 2) • innerSL ℂ ξ) z := by
    have hd_sub : HasFDerivAt (fun w : H₁ ↦ (1 : ℂ) - innerSL ℂ ξ w) (-(innerSL ℂ ξ)) z := by
      have h0 : HasFDerivAt (fun w : H₁ ↦ (1 : ℂ) - innerSL ℂ ξ w)
          ((0 : H₁ →L[ℂ] ℂ) - innerSL ℂ ξ) z :=
        (hasFDerivAt_const (1 : ℂ) z).sub (innerSL ℂ ξ).hasFDerivAt
      simpa only [zero_sub] using h0
    refine ((hasDerivAt_inv hz).comp_hasFDerivAt z hd_sub).congr_fderiv ?_
    ext v
    simp [inv_pow]
  have hd_diff : HasFDerivAt (fun w : H₁ ↦ ξ - w) (-ContinuousLinearMap.id ℂ H₁) z := by
    have h0 : HasFDerivAt (fun w : H₁ ↦ ξ - w)
        ((0 : H₁ →L[ℂ] H₁) - ContinuousLinearMap.id ℂ H₁) z :=
      (hasFDerivAt_const ξ z).sub (hasFDerivAt_id z)
    simpa only [zero_sub] using h0
  have hd_final := (mobiusA ξ).hasFDerivAt.comp z (hd_inv.smul hd_diff)
  refine hd_final.congr_fderiv ?_
  congr 1
  ext v
  simp [ContinuousLinearMap.smulRight_apply, smul_smul]

private lemma one_sub_inner_unitBallMobius_of_ne_zero {ξ z : H₁}
    (hξ : ξ ∈ Metric.ball (0 : H₁) 1) (hz : 1 - inner ℂ ξ z ≠ 0) :
    1 - inner ℂ ξ (Complex.unitBallMobius ξ z) = ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) / (1 - inner ℂ ξ z) := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    simp [Complex.unitBallMobius_zero_left]
  set s : ℝ := Real.sqrt (1 - ‖ξ‖ ^ 2)
  have h1s_ne : (1 + (s : ℂ)) ≠ 0 := one_add_sqrt_one_sub_norm_sq_ne_zero
  have hs_sq : (s : ℂ) ^ 2 = ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) := sqrt_one_sub_norm_sq_sq hξ
  have hnorm : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 - (s : ℂ) ^ 2 := ofReal_norm_sq_eq_one_sub_sqrt_sq hξ
  rw [unitBallMobius_eq_mobiusA hξ hz, map_smul, inner_smul_right, mobiusA_apply, inner_add_right,
    inner_smul_right, inner_smul_right, inner_sub_right, inner_self_eq_ofReal_norm_sq, hnorm]
  calc 1 - (1 - inner ℂ ξ z)⁻¹ * ((s : ℂ) * (1 - (s : ℂ) ^ 2 - inner ℂ ξ z) +
        (1 + (s : ℂ))⁻¹ * (1 - (s : ℂ) ^ 2 - inner ℂ ξ z) * (1 - (s : ℂ) ^ 2))
      = (s : ℂ) ^ 2 / (1 - inner ℂ ξ z) := by field_simp [hz, h1s_ne]; ring
    _ = ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) / (1 - inner ℂ ξ z) := by rw [hs_sq]

private lemma unitBallMobius_unitBallMobius_of_ne_zero {ξ z : H₁}
    (hξ : ξ ∈ Metric.ball (0 : H₁) 1) (hz : 1 - inner ℂ ξ z ≠ 0) :
    Complex.unitBallMobius ξ (Complex.unitBallMobius ξ z) = z := by
  have hξ_mem : ξ ∈ Metric.ball (0 : H₁) 1 := hξ
  rw [mem_ball_zero_iff] at hξ
  have hs_pos : 0 < 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  have hs_ne : ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hden2 : 1 - inner ℂ ξ (Complex.unitBallMobius ξ z) ≠ 0 := by
    rw [one_sub_inner_unitBallMobius_of_ne_zero hξ_mem hz]
    exact div_ne_zero hs_ne hz
  rw [unitBallMobius_eq_mobiusA hξ_mem hden2, one_sub_inner_unitBallMobius_of_ne_zero hξ_mem hz,
    unitBallMobius_eq_mobiusA hξ_mem hz]
  have hsubA : ξ - (mobiusA ξ) ((1 - inner ℂ ξ z)⁻¹ • (ξ - z)) =
      (mobiusA ξ) (ξ - (1 - inner ℂ ξ z)⁻¹ • (ξ - z)) := by
    rw [map_sub, mobiusA_apply_self hξ_mem]
  rw [hsubA, map_smul]
  have hcompA : (mobiusA ξ) ((mobiusA ξ) (ξ - (1 - inner ℂ ξ z)⁻¹ • (ξ - z))) =
      ((mobiusA ξ).comp (mobiusA ξ)) (ξ - (1 - inner ℂ ξ z)⁻¹ • (ξ - z)) := rfl
  rw [hcompA, mobiusA_comp_mobiusA hξ_mem]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [inner_sub_right, inner_smul_right, inner_sub_right, inner_self_eq_ofReal_norm_sq]
  set q : ℂ := (((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) / (1 - inner ℂ ξ z))⁻¹
  have hq_eq : q = ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * (1 - inner ℂ ξ z) := by
    dsimp [q]; rw [inv_div, div_eq_inv_mul, mul_comm]
  have hnorm : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 - ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hc1 : q * (((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) * (1 - inner ℂ ξ z)⁻¹) = 1 := by
    rw [hq_eq]; field_simp [hs_ne, hz]
  have hc2 : q * ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) +
      q * (((‖ξ‖ ^ 2 : ℝ) : ℂ) - (1 - inner ℂ ξ z)⁻¹ * (((‖ξ‖ ^ 2 : ℝ) : ℂ) - inner ℂ ξ z)) -
      q * (((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) * (1 - inner ℂ ξ z)⁻¹) = 0 := by
    rw [hq_eq, hnorm]; field_simp [hs_ne, hz]; ring
  have hcomb :
      q • (((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) • (ξ - (1 - inner ℂ ξ z)⁻¹ • (ξ - z)) +
            (((‖ξ‖ ^ 2 : ℝ) : ℂ) -
              (1 - inner ℂ ξ z)⁻¹ * (((‖ξ‖ ^ 2 : ℝ) : ℂ) - inner ℂ ξ z)) • ξ) =
        (q * ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) +
            q * (((‖ξ‖ ^ 2 : ℝ) : ℂ) -
              (1 - inner ℂ ξ z)⁻¹ * (((‖ξ‖ ^ 2 : ℝ) : ℂ) - inner ℂ ξ z)) -
            q * (((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) * (1 - inner ℂ ξ z)⁻¹)) • ξ +
          (q * (((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) * (1 - inner ℂ ξ z)⁻¹)) • z := by
    module
  rw [hcomb, hc2, hc1, zero_smul, one_smul, zero_add]

private lemma one_sub_inner_ne_zero_of_mem_ball_closedBall {ξ z : H₁}
    (hξ : ξ ∈ Metric.ball (0 : H₁) 1) (hz : z ∈ Metric.closedBall (0 : H₁) 1) :
    1 - inner ℂ ξ z ≠ 0 := by
  rw [mem_ball_zero_iff] at hξ
  rw [mem_closedBall_zero_iff] at hz
  have hnorm : ‖inner ℂ ξ z‖ < 1 := by
    calc ‖inner ℂ ξ z‖ ≤ ‖ξ‖ * ‖z‖ := norm_inner_le_norm ξ z
      _ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg ξ)
      _ = ‖ξ‖ := mul_one _
      _ < 1 := hξ
  intro h
  have h1 : inner ℂ ξ z = 1 := (sub_eq_zero.mp h).symm
  rw [h1, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- **Lemma 2.6 (v)**: `Complex.unitBallMobius ξ` is biholomorphic on the open neighborhood
`U = {z | 1 - ⟪ξ, z⟫ ≠ 0}` of `Metric.closedBall 0 1` and satisfies `φ_ξ (φ_ξ z) = z` there. -/
theorem isBiholomorphicOn_nhd_closedBall_unitBallMobius {ξ : H₁}
    (hξ : ξ ∈ Metric.ball (0 : H₁) 1) :
    let U : Set H₁ := {z : H₁ | 1 - inner ℂ ξ z ≠ 0}
    IsOpen U ∧ Metric.closedBall (0 : H₁) 1 ⊆ U ∧
      Complex.IsBiholomorphicOn (Complex.unitBallMobius ξ) U U ∧
      ∀ z ∈ U, Complex.unitBallMobius ξ (Complex.unitBallMobius ξ z) = z := by
  intro U
  have hU_open : IsOpen U :=
    (isClosed_singleton (x := (0 : ℂ))).preimage
      (continuous_const.sub (innerSL ℂ ξ).continuous) |>.isOpen_compl
  have hsub : Metric.closedBall (0 : H₁) 1 ⊆ U := fun z hz ↦
    one_sub_inner_ne_zero_of_mem_ball_closedBall hξ hz
  have hs_pos : 0 < 1 - ‖ξ‖ ^ 2 := by
    rw [mem_ball_zero_iff] at hξ
    nlinarith [norm_nonneg ξ]
  have hmaps : MapsTo (Complex.unitBallMobius ξ) U U := fun z hz ↦ by
    change 1 - inner ℂ ξ (Complex.unitBallMobius ξ z) ≠ 0
    rw [one_sub_inner_unitBallMobius_of_ne_zero hξ hz]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') hz
  have hdiff : DifferentiableOn ℂ (Complex.unitBallMobius ξ) U := fun z hz ↦
    (hasFDerivAt_unitBallMobius_of_ne_zero_denom hξ hz).differentiableAt.differentiableWithinAt
  have hinv : ∀ z ∈ U, Complex.unitBallMobius ξ (Complex.unitBallMobius ξ z) = z := fun z hz ↦
    unitBallMobius_unitBallMobius_of_ne_zero hξ hz
  refine ⟨hU_open, hsub,
    Complex.IsBiholomorphicOn.of_inv hdiff hdiff hmaps hmaps hinv hinv, hinv⟩

/-- **Lemma 2.7 (corrected general identity on `closedBall 0 1`)**:
for all `ξ ∈ Metric.ball 0 1` and `z₀ ∈ Metric.closedBall 0 1`,
`Dφ_ξ(z₀)† (φ_ξ(z₀)) = ((1 - ‖ξ‖²) / ‖1 - ⟪ξ, z₀⟫‖²) z₀ +
((1 - ‖ξ‖²)(‖z₀‖² - 1) / (‖1 - ⟪ξ, z₀⟫‖² (1 - ⟪z₀, ξ⟫))) ξ`. -/
theorem adjoint_fderiv_unitBallMobius_apply [CompleteSpace H₁] {ξ z₀ : H₁}
    (hξ : ξ ∈ Metric.ball (0 : H₁) 1) (hz₀ : z₀ ∈ Metric.closedBall (0 : H₁) 1) :
    ContinuousLinearMap.adjoint (fderiv ℂ (Complex.unitBallMobius ξ) z₀)
        (Complex.unitBallMobius ξ z₀) =
      (((1 - ‖ξ‖ ^ 2) / ‖1 - inner ℂ ξ z₀‖ ^ 2 : ℝ) : ℂ) • z₀ +
        ((((1 - ‖ξ‖ ^ 2) * (‖z₀‖ ^ 2 - 1) : ℝ) : ℂ) /
          ((((‖1 - inner ℂ ξ z₀‖ ^ 2 : ℝ) : ℂ)) * (1 - inner ℂ z₀ ξ))) • ξ := by
  have hd : 1 - inner ℂ ξ z₀ ≠ 0 :=
    one_sub_inner_ne_zero_of_mem_ball_closedBall hξ hz₀
  have hd_conj : 1 - inner ℂ z₀ ξ ≠ 0 := by
    rw [show 1 - inner ℂ z₀ ξ = conj (1 - inner ℂ ξ z₀) by rw [map_sub, map_one, inner_conj_symm]]
    exact (map_ne_zero _).mpr hd
  have hfd : fderiv ℂ (Complex.unitBallMobius ξ) z₀ =
      (mobiusA ξ).comp ((-(1 - inner ℂ ξ z₀)⁻¹) • ContinuousLinearMap.id ℂ H₁ +
        ((1 - inner ℂ ξ z₀)⁻¹ ^ 2) • (innerSL ℂ ξ).smulRight (ξ - z₀)) :=
    (hasFDerivAt_unitBallMobius_of_ne_zero_denom hξ hd).fderiv
  set Lz : H₁ →L[ℂ] H₁ :=
    (-(1 - inner ℂ z₀ ξ)⁻¹) • ContinuousLinearMap.id ℂ H₁ +
      ((1 - inner ℂ z₀ ξ)⁻¹ ^ 2) • (innerSL ℂ (ξ - z₀)).smulRight ξ
  have hadj : ContinuousLinearMap.adjoint (fderiv ℂ (Complex.unitBallMobius ξ) z₀) =
      Lz.comp (mobiusA ξ) := by
    rw [hfd, ContinuousLinearMap.adjoint_comp, adjoint_mobiusA]
    congr 1
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    simp only [Lz, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      map_neg, map_inv₀, map_sub, map_one, map_pow, inner_conj_symm]
    rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, inner_sub_right,
      map_sub, inner_conj_symm, inner_conj_symm]
    ring
  rw [hadj, ContinuousLinearMap.comp_apply, unitBallMobius_eq_mobiusA hξ hd, map_smul, map_smul]
  have hcompA : (mobiusA ξ) ((mobiusA ξ) (ξ - z₀)) =
      ((mobiusA ξ).comp (mobiusA ξ)) (ξ - z₀) := rfl
  rw [hcompA, mobiusA_comp_mobiusA hξ]
  set s2 : ℂ := ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ)
  have hs2_mul : (1 - inner ℂ ξ z₀) * (1 - inner ℂ z₀ ξ) =
      ((‖1 - inner ℂ ξ z₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [show 1 - inner ℂ z₀ ξ = conj (1 - inner ℂ ξ z₀) by rw [map_sub, map_one, inner_conj_symm],
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hξ_def : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 - s2 := by
    dsimp [s2]; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hA2_val : ((s2 • ContinuousLinearMap.id ℂ H₁ + (innerSL ℂ ξ).smulRight ξ) (ξ - z₀)) =
      (1 - inner ℂ ξ z₀) • ξ - s2 • z₀ := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sub_right, inner_self_eq_ofReal_norm_sq]
    rw [hξ_def, smul_sub]
    calc s2 • ξ - s2 • z₀ + (1 - s2 - inner ℂ ξ z₀) • ξ
        = (s2 + (1 - s2 - inner ℂ ξ z₀)) • ξ - s2 • z₀ := by rw [add_smul]; abel
      _ = (1 - inner ℂ ξ z₀) • ξ - s2 • z₀ := by
        rw [show s2 + (1 - s2 - inner ℂ ξ z₀) = 1 - inner ℂ ξ z₀ by ring]
  rw [hA2_val, smul_sub, smul_smul, inv_mul_cancel₀ hd, one_smul, smul_smul, inv_mul_eq_div]
  have hLz_apply : Lz (ξ - (s2 / (1 - inner ℂ ξ z₀)) • z₀) =
      (s2 / ((1 - inner ℂ ξ z₀) * (1 - inner ℂ z₀ ξ))) • z₀ +
        ((s2 * (((‖z₀‖ ^ 2 : ℝ) : ℂ) - 1)) /
          (((1 - inner ℂ ξ z₀) * (1 - inner ℂ z₀ ξ)) * (1 - inner ℂ z₀ ξ))) • ξ := by
    simp only [Lz, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, map_sub, map_smul]
    rw [sub_apply, sub_apply, innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply,
      innerSL_apply_apply, inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq, hξ_def]
    have hc_z₀ : -(1 - inner ℂ z₀ ξ)⁻¹ * -(s2 / (1 - inner ℂ ξ z₀)) =
        s2 / ((1 - inner ℂ ξ z₀) * (1 - inner ℂ z₀ ξ)) := by
      field_simp [hd, hd_conj]
    have hc_ξ : -(1 - inner ℂ z₀ ξ)⁻¹ +
        (1 - inner ℂ z₀ ξ)⁻¹ ^ 2 *
          (1 - s2 - inner ℂ z₀ ξ - s2 / (1 - inner ℂ ξ z₀) *
            (inner ℂ ξ z₀ - ((‖z₀‖ ^ 2 : ℝ) : ℂ))) =
        s2 * (((‖z₀‖ ^ 2 : ℝ) : ℂ) - 1) /
          ((1 - inner ℂ ξ z₀) * (1 - inner ℂ z₀ ξ) * (1 - inner ℂ z₀ ξ)) := by
      field_simp [hd, hd_conj]
      ring
    calc -(1 - inner ℂ z₀ ξ)⁻¹ • ξ +
          (1 - inner ℂ z₀ ξ)⁻¹ ^ 2 • (1 - s2 - inner ℂ z₀ ξ) • ξ -
          (s2 / (1 - inner ℂ ξ z₀)) • (-(1 - inner ℂ z₀ ξ)⁻¹ • z₀ +
            (1 - inner ℂ z₀ ξ)⁻¹ ^ 2 • (inner ℂ ξ z₀ - ((‖z₀‖ ^ 2 : ℝ) : ℂ)) • ξ)
        = (-(1 - inner ℂ z₀ ξ)⁻¹ * -(s2 / (1 - inner ℂ ξ z₀))) • z₀ +
            (-(1 - inner ℂ z₀ ξ)⁻¹ + (1 - inner ℂ z₀ ξ)⁻¹ ^ 2 *
              (1 - s2 - inner ℂ z₀ ξ - s2 / (1 - inner ℂ ξ z₀) *
                (inner ℂ ξ z₀ - ((‖z₀‖ ^ 2 : ℝ) : ℂ)))) • ξ := by
          rw [smul_add, smul_smul, smul_smul, smul_smul]
          module
      _ = (s2 / ((1 - inner ℂ ξ z₀) * (1 - inner ℂ z₀ ξ))) • z₀ +
            (s2 * (((‖z₀‖ ^ 2 : ℝ) : ℂ) - 1) /
              ((1 - inner ℂ ξ z₀) * (1 - inner ℂ z₀ ξ) * (1 - inner ℂ z₀ ξ))) • ξ := by
          rw [hc_z₀, hc_ξ]
  rw [hLz_apply, hs2_mul]
  congr 1
  · congr 1; dsimp [s2]; rw [Complex.ofReal_div]
  · congr 1
    dsimp [s2]
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]

/-- **Erratum counterexample for Lemma 2.7 (`\label{LemHil}`, `SchNM_MM_Malay.tex:530-564`)**:
at `H₁ = ℂ`, `ξ = 1 / 2 ∈ 𝔹₁`, `z₀ = 0 ∈ 𝔹₁`, the claimed formula evaluates to `0`, whereas
`Dφ_ξ(0)† (φ_ξ(0)) = -3 / 8`. -/
theorem lemma_2_7_counterexample :
    let ξ : ℂ := 1 / 2
    let z₀ : ℂ := 0
    ξ ∈ Metric.ball (0 : ℂ) 1 ∧ z₀ ∈ Metric.ball (0 : ℂ) 1 ∧
      ContinuousLinearMap.adjoint (fderiv ℂ (Complex.unitBallMobius ξ) z₀)
          (Complex.unitBallMobius ξ z₀) = -(3 / 8 : ℂ) ∧
      (-(3 / 8 : ℂ)) ≠ 0 ∧
      (((1 - ‖ξ‖ ^ 2) / ‖1 - inner ℂ ξ z₀‖ ^ 2 : ℝ) : ℂ) • z₀ = 0 := by
  intro ξ z₀
  have hξ : ξ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num [ξ]
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  refine ⟨hξ, hz₀, ?_, by norm_num, by simp [z₀]⟩
  rw [adjoint_fderiv_unitBallMobius_apply hξ (ball_subset_closedBall hz₀)]
  simp only [z₀, inner_zero_right, inner_zero_left, sub_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_one, one_pow, div_one, smul_zero,
    zero_sub, mul_neg, mul_one, zero_add]
  have hξ_norm : ‖ξ‖ = 1 / 2 := by simp [ξ]
  rw [hξ_norm]
  dsimp [ξ]
  norm_num

/-- **Lemma 2.7 (repaired boundary form on `∂𝔹₁`)**:
for `ξ ∈ Metric.ball 0 1` and `z₀ ∈ Metric.sphere 0 1`,
`Dφ_ξ(z₀)† (φ_ξ(z₀)) = ((1 - ‖ξ‖²) / ‖1 - ⟪ξ, z₀⟫‖²) z₀`. -/
theorem adjoint_fderiv_unitBallMobius_sphere [CompleteSpace H₁] {ξ z₀ : H₁}
    (hξ : ξ ∈ Metric.ball (0 : H₁) 1) (hz₀ : z₀ ∈ Metric.sphere (0 : H₁) 1) :
    ContinuousLinearMap.adjoint (fderiv ℂ (Complex.unitBallMobius ξ) z₀)
        (Complex.unitBallMobius ξ z₀) =
      (((1 - ‖ξ‖ ^ 2) / ‖1 - inner ℂ ξ z₀‖ ^ 2 : ℝ) : ℂ) • z₀ := by
  rw [adjoint_fderiv_unitBallMobius_apply hξ (sphere_subset_closedBall hz₀),
    mem_sphere_zero_iff_norm.mp hz₀]
  norm_num

/-- Real-adjoint form of Lemma 2.7 on `∂𝔹₁`, used directly in Proposition 2.9 (`\label{ProLi}`). -/
theorem realAdjoint_fderiv_unitBallMobius_sphere [CompleteSpace H₁] {ξ z₀ : H₁}
    (hξ : ξ ∈ Metric.ball (0 : H₁) 1) (hz₀ : z₀ ∈ Metric.sphere (0 : H₁) 1) :
    realAdjoint ((fderiv ℂ (Complex.unitBallMobius ξ) z₀).restrictScalars ℝ)
        (Complex.unitBallMobius ξ z₀) =
      ((1 - ‖ξ‖ ^ 2) / ‖1 - inner ℂ ξ z₀‖ ^ 2) • z₀ := by
  rw [claim_2_8_complexLinear]
  exact adjoint_fderiv_unitBallMobius_sphere hξ hz₀

end MobiusLemma26And27

end Papers.arxiv_2111_02384
end
