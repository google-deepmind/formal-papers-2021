module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchit Chaturvedi, Jonathan Luk, "Phase
   mixing for solutions to 1D transport equation in a confining potential", arXiv:2109.12402,
   https://arxiv.org/abs/2109.12402, DOI: https://doi.org/10.3934/krm.2022002. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2109_12402.PeriodicAntiderivative

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Two-Step Integration by Parts Bulk Integral Decay Estimate

This module establishes support and $L^\infty$ preservation under the angle-variable periodic
antiderivative operator `periodicAntiderivParam`, together with the abstract piecewise-smooth
two-step integration by parts $O((1 + t^2)^{-1})$ decay estimate for bulk integrals weighted by
$\min(x', \varphi(|Q'|, K))$ from Sanchit Chaturvedi and Jonathan Luk, *Phase mixing for solutions
to 1D transport equation in a confining potential* (`arXiv:2109.12402v2`).

## Main declarations

* `Papers.arxiv_2109_12402.periodicAntiderivParam_eq_zero_of_forall`: vanishing of
  `periodicAntiderivParam` when `F t · K` vanishes identically in the angle variable.
* `Papers.arxiv_2109_12402.periodicAntiderivParam_commutingField_bound`: uniform $L^\infty$ bound
for
  `(commutingField dc)^[ℓ] (periodicAntiderivParam F)` ($ℓ \le 2$) over compact intervals
  `[a, b]`.
* `Papers.arxiv_2109_12402.periodicAntiderivParam_vanish_outside`: vanishing of
  `G := periodicAntiderivParam F`, $\partial_Q G$, `commutingField dc G`, and
  $\partial_Q (\mathrm{commutingField}\, dc\, G)$ outside the $K$-support interval `[a', b']`.
* `Papers.arxiv_2109_12402.abs_integral_min_mul_deriv_Q_le_inv_sq`: abstract piecewise-smooth
two-step
  integration by parts decay estimate for
  $\left|\int_{-\pi/2}^{\pi/2} \int_a^b \min(x', \varphi(|Q'|, K))\,
    \partial_Q F(t, Q', K)\,dK\,dQ'\right|$.

## Source correspondence

* `Glassey.VP.210924.tex`:
  - Section 5, Lemma 5.6 (Eq. (5.4), lines 611–628):
    `periodicAntiderivParam_eq_zero_of_forall`, `periodicAntiderivParam_commutingField_bound`,
    `periodicAntiderivParam_vanish_outside`.
  - Section 5, Proposition 5.7 (lines 630–693):
    `abs_integral_min_mul_deriv_Q_le_inv_sq`.

## Formalization Notes

* `Glassey.VP.210924.tex` (line 686, proof of Proposition 5.7): after writing
  $\partial_Q \bar{f} = \partial_Q^2 \bar{g}$ and
  integrating by parts once in $K$ across the transition point $K = \mathfrak{H}_{Q'}$ separating
  the weights $A(Q', K) = \frac{c(K)\sqrt{2K}}{c'(K)} \int_{|Q'|}^{\pi/2} S(Q, K)\,dQ$ and
  $B(Q', K) = \frac{c(K)\sqrt{2K}}{c'(K)} \int_{\mathfrak{Q}_K}^{\pi/2} S(Q, K)\,dQ$, the first-step
  boundary terms at $K = \mathfrak{H}_{Q'}$ cancel because $\mathfrak{Q}_{\mathfrak{H}_{Q'}} = |Q'|$
  and thus $A(Q', \mathfrak{H}_{Q'}) = B(Q', \mathfrak{H}_{Q'})$. Line 686 claims "Since there is
  no boundary term we can integrate by parts ... once more", overlooking that
  $(\partial_K B - \partial_K A)$ has a nonzero jump at $K = \mathfrak{H}_{Q'}$ proportional to
  $\partial_K \mathfrak{Q}_K$ (in our abstract $\min(x', \varphi(|Q'|, K))$ setting, a jump
  proportional to $-\partial_K \varphi(|Q'|, K_*)$). On the second integration by parts, this
  produces a nonzero boundary contribution at the split point proportional to
  $t^{-2} (c'(K))^{-2} (\partial_K B - \partial_K A)\,\bar{g}$. Since this jump already carries the
  $t^{-2}$ prefactor and multiplies $\bar{g}$ (bounded uniformly via Lemma 5.6) rather than
  $\partial_Q \bar{g}$, the claimed $O((1 + t^2)^{-1})$ estimate remains valid.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2109_12402

/-! ### 1. Support and L∞ Preservation under periodicAntiderivParam -/

/-- If `F t · K` vanishes identically in the angle variable `Q`, then
`periodicAntiderivParam F t Q K` vanishes for every `Q`. -/
theorem periodicAntiderivParam_eq_zero_of_forall {F : ℝ → ℝ → ℝ → ℝ} {t K : ℝ}
    (hF : ∀ Q, F t Q K = 0) (Q : ℝ) :
    periodicAntiderivParam F t Q K = 0 := by
  rw [periodicAntiderivParam_apply]
  have hc : Continuous (fun u ↦ F t u K) :=
    continuous_const.congr fun u ↦ (hF u).symm
  have hper : Function.Periodic (fun u ↦ F t u K) (2 * Real.pi) := fun u ↦ by
    simp only [hF]
  have hle := abs_periodicAntideriv_le hc hper (M := 0) (fun u ↦ by simp [hF u]) Q
  rw [mul_zero] at hle
  exact abs_nonpos_iff.mp hle

/-- Uniform $L^\infty$ bound on iterated commuting fields of `periodicAntiderivParam F` up to order
$2$ over a compact interval `[a, b] ⊆ U`. -/
theorem periodicAntiderivParam_commutingField_bound {dc : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    (hdc : ContDiffOn ℝ ∞ dc U)
    (hper : ∀ t K, K ∈ U → Function.Periodic (fun Q ↦ F t Q K) (2 * Real.pi))
    {a b B : ℝ} (hab_sub : Icc a b ⊆ U)
    (hB : ∀ ℓ ≤ 2, ∀ t Q K, K ∈ Icc a b →
      |((commutingField dc)^[ℓ] F) t Q K| ≤ B) :
    ∀ ℓ ≤ 2, ∀ t Q K, K ∈ Icc a b →
      |((commutingField dc)^[ℓ] (periodicAntiderivParam F)) t Q K| ≤ 8 * Real.pi * B := by
  intro ℓ hℓ t Q K hK
  have hKU : K ∈ U := hab_sub hK
  rw [commutingField_iterate_periodicAntiderivParam hU hF hdc hper ℓ hKU,
    periodicAntiderivParam_apply]
  have hFl_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦ (commutingField dc)^[ℓ] F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U) :=
    contDiffOn_commutingField_iterate hU hF hdc ℓ
  have hcont : Continuous (fun u ↦ (commutingField dc)^[ℓ] F t u K) :=
    hFl_cd.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      fun _ ↦ ⟨mem_univ _, mem_univ _, hKU⟩
  have hFl_per : Function.Periodic (fun u ↦ (commutingField dc)^[ℓ] F t u K) (2 * Real.pi) :=
    periodic_commutingField_iterate hU hper ℓ hKU
  exact abs_periodicAntideriv_le hcont hFl_per (fun q ↦ hB ℓ hℓ t q K hK) Q

/-- If `F` vanishes for `K ∈ Set.Ioi 0` outside `[a', b']`, then at any `K > 0` with
`K < a'` or `b' < K`, the antiderivative `G := periodicAntiderivParam F` satisfies
`G t Q K = 0`, `∂_Q G t Q K = 0`, `commutingField dc G t Q K = 0`, and
`∂_Q (commutingField dc G) t Q K = 0`. -/
theorem periodicAntiderivParam_vanish_outside {dc : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {a' b' : ℝ} (hsupp : ∀ t Q K, K ∈ Set.Ioi (0 : ℝ) → K ∉ Set.Icc a' b' → F t Q K = 0)
    {t Q K : ℝ} (hK0 : 0 < K) (hKout : K < a' ∨ b' < K) :
    periodicAntiderivParam F t Q K = 0 ∧
      deriv (fun q ↦ periodicAntiderivParam F t q K) Q = 0 ∧
      commutingField dc (periodicAntiderivParam F) t Q K = 0 ∧
      deriv (fun q ↦ commutingField dc (periodicAntiderivParam F) t q K) Q = 0 := by
  let G : ℝ → ℝ → ℝ → ℝ := periodicAntiderivParam F
  change G t Q K = 0 ∧ deriv (fun q ↦ G t q K) Q = 0 ∧
    commutingField dc G t Q K = 0 ∧ deriv (fun q ↦ commutingField dc G t q K) Q = 0
  have hnot : K ∉ Set.Icc a' b' := by
    rintro ⟨h1, h2⟩
    rcases hKout with hlt | hgt <;> linarith
  have hG_all : ∀ q : ℝ, G t q K = 0 := fun q ↦
    periodicAntiderivParam_eq_zero_of_forall (fun u ↦ hsupp t u K hK0 hnot) q
  have hG0 : G t Q K = 0 := hG_all Q
  have hGQ0 : deriv (fun q ↦ G t q K) Q = 0 := by
    have hfun : (fun q ↦ G t q K) = fun _ ↦ 0 := funext hG_all
    rw [hfun]
    simp
  have hYG_all : ∀ q : ℝ, commutingField dc G t q K = 0 := by
    intro q
    have hqQ0 : deriv (fun q' ↦ G t q' K) q = 0 := by
      have hfun : (fun q' ↦ G t q' K) = fun _ ↦ 0 := funext hG_all
      rw [hfun]
      simp
    have hk_ev : (fun k ↦ G t q k) =ᶠ[𝓝 K] fun _ ↦ 0 := by
      rcases hKout with hlt | hgt
      · filter_upwards [Ioo_mem_nhds hK0 hlt] with k hk
        exact periodicAntiderivParam_eq_zero_of_forall
          (fun u ↦ hsupp t u k hk.1 (fun hmem ↦ by linarith [hmem.1, hk.2])) q
      · filter_upwards [Filter.inter_mem (isOpen_Ioi.mem_nhds hK0) (Ioi_mem_nhds hgt)] with k hk
        exact periodicAntiderivParam_eq_zero_of_forall
          (fun u ↦ hsupp t u k hk.1 (fun hmem ↦ by linarith [hmem.2, Set.mem_Ioi.mp hk.2])) q
    rw [commutingField_apply, hqQ0, hk_ev.deriv_eq]
    simp
  have hYG0 : commutingField dc G t Q K = 0 := hYG_all Q
  have hYGQ0 : deriv (fun q ↦ commutingField dc G t q K) Q = 0 := by
    have hfun : (fun q ↦ commutingField dc G t q K) = fun _ ↦ 0 := funext hYG_all
    rw [hfun]
    simp
  exact ⟨hG0, hGQ0, hYG0, hYGQ0⟩

/-! ### 2. Smoothness, Product Rules, and Uniform Weight/Coefficient Bounds -/

private theorem deriv_Q_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hF : ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ (univ ×ˢ univ ×ˢ V : Set (ℝ × ℝ × ℝ))) :
    deriv (fun q ↦ F p.1 q p.2.2) p.2.1 =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p (0, 1, 0) := by
  have hS : IsOpen (univ ×ˢ univ ×ˢ V : Set (ℝ × ℝ × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod hV)
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p :=
    ((hF.of_le hn).differentiableOn one_ne_zero p hp).differentiableAt (hS.mem_nhds hp)
  have hγ : HasDerivAt (fun q : ℝ ↦ (p.1, q, p.2.2)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) p.2.1 :=
    (hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
  exact (hd.hasFDerivAt.comp_hasDerivAt p.2.1 hγ).deriv

private theorem contDiffOn_deriv_Q {F : ℝ → ℝ → ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ deriv (fun q ↦ F p.1 q p.2.2) p.2.1)
      (univ ×ˢ univ ×ˢ V) := by
  have hS : IsOpen (univ ×ˢ univ ×ˢ V : Set (ℝ × ℝ × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod hV)
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2))
      (univ ×ˢ univ ×ˢ V) :=
    hF.fderiv_of_isOpen hS le_rfl
  exact (hDf.clm_apply contDiffOn_const).congr fun p hp ↦ deriv_Q_eq_fderiv hV (by simp) hF hp

private theorem commutingField_deriv_Q {dc : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {V : Set ℝ}
    (hV : IsOpen V)
    (hF : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V))
    {t Q K : ℝ} (hK : K ∈ V) :
    commutingField dc (fun s q k ↦ deriv (fun q' ↦ F s q' k) q) t Q K =
      deriv (fun q ↦ commutingField dc F t q K) Q := by
  have hS : IsOpen (univ ×ˢ univ ×ˢ V : Set (ℝ × ℝ × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod hV)
  have hQK : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F t p.1 p.2) (Q, K) :=
    (hF.contDiffAt (hS.mem_nhds ⟨mem_univ _, mem_univ _, hK⟩)).comp (Q, K)
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffAt
  have hQQ : DifferentiableAt ℝ (fun q ↦ deriv (fun q' ↦ F t q' K) q) Q := by
    have h1 : ContDiffAt ℝ 2 (fun q ↦ F t q K) Q :=
      hQK.comp Q (contDiffAt_id.prodMk contDiffAt_const)
    exact (h1.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_Q_K : HasDerivAt (fun q ↦ deriv (fun k ↦ F t q k) K)
      (deriv (fun q ↦ deriv (fun k ↦ F t q k) K) Q) Q :=
    hQK.differentiableAt_deriv_snd.hasDerivAt
  have hcomm : deriv (fun k ↦ deriv (fun q ↦ F t q k) Q) K =
      deriv (fun q ↦ deriv (fun k ↦ F t q k) K) Q :=
    (deriv_deriv_comm (𝕜 := ℝ) (by simpa using hQK)).symm
  have hd_sub : deriv (fun q ↦ t * dc K * deriv (fun q' ↦ F t q' K) q -
      deriv (fun k ↦ F t q k) K) Q = _ := ((hQQ.hasDerivAt.const_mul (t * dc K)).sub hd_Q_K).deriv
  simp only [commutingField_apply]
  rw [hd_sub, hcomm]

private theorem contDiffOn_deriv_of_open_slice {V : Set ℝ} (hV : IsOpen V) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) :
    (∀ x ∈ V, HasDerivAt f (deriv f x) x) ∧ ContinuousOn (deriv f) V := by
  have hf' : ContDiffOn ℝ ∞ (deriv f) V := hf.deriv_of_isOpen hV le_rfl
  refine ⟨fun x hx ↦ ?_, hf'.continuousOn⟩
  exact ((hf.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

private theorem deriv_mul_of_contDiffOn {V : Set ℝ} (hV : IsOpen V) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V) {K : ℝ} (hK : K ∈ V) :
    deriv (fun k ↦ f k * g k) K = deriv f K * g K + f K * deriv g K := by
  have hdf := ((hf.contDiffAt (hV.mem_nhds hK)).differentiableAt (by simp)).hasDerivAt
  have hdg := ((hg.contDiffAt (hV.mem_nhds hK)).differentiableAt (by simp)).hasDerivAt
  exact (hdf.mul hdg).deriv

private theorem deriv_mul_sq_of_contDiffOn {V : Set ℝ} (hV : IsOpen V) {w v : ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w V) (hv : ContDiffOn ℝ ∞ v V) {K : ℝ} (hK : K ∈ V) :
    deriv (fun k ↦ w k * v k * v k) K =
      deriv w K * v K * v K + 2 * w K * v K * deriv v K := by
  have h1 := deriv_mul_of_contDiffOn hV (hw.mul hv) hv hK
  have h2 := deriv_mul_of_contDiffOn hV hw hv hK
  rw [h1, h2]
  ring

private theorem deriv_deriv_mul_v_of_contDiffOn {V : Set ℝ} (hV : IsOpen V) {w v : ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w V) (hv : ContDiffOn ℝ ∞ v V) {K : ℝ} (hK : K ∈ V) :
    deriv (fun k ↦ deriv (fun r ↦ w r * v r) k * v k) K =
      (deriv (deriv w) K * v K + 2 * deriv w K * deriv v K + w K * deriv (deriv v) K) * v K +
        (deriv w K * v K + w K * deriv v K) * deriv v K := by
  have hdw : ContDiffOn ℝ ∞ (deriv w) V := hw.deriv_of_isOpen hV le_rfl
  have hdv : ContDiffOn ℝ ∞ (deriv v) V := hv.deriv_of_isOpen hV le_rfl
  have hev : (fun k ↦ deriv (fun r ↦ w r * v r) k * v k) =ᶠ[𝓝 K]
      fun k ↦ (deriv w k * v k + w k * deriv v k) * v k := by
    filter_upwards [hV.mem_nhds hK] with k hk
    rw [deriv_mul_of_contDiffOn hV hw hv hk]
  rw [hev.deriv_eq]
  have hd_sum : HasDerivAt (fun k ↦ deriv w k * v k + w k * deriv v k)
      (deriv (deriv w) K * v K + 2 * deriv w K * deriv v K + w K * deriv (deriv v) K) K := by
    have hdw_K := ((hdw.contDiffAt (hV.mem_nhds hK)).differentiableAt (by simp)).hasDerivAt
    have hv_K := ((hv.contDiffAt (hV.mem_nhds hK)).differentiableAt (by simp)).hasDerivAt
    have hw_K := ((hw.contDiffAt (hV.mem_nhds hK)).differentiableAt (by simp)).hasDerivAt
    have hdv_K := ((hdv.contDiffAt (hV.mem_nhds hK)).differentiableAt (by simp)).hasDerivAt
    have hadd := (hdw_K.mul hv_K).add (hw_K.mul hdv_K)
    convert hadd using 1
    ring
  have hv_K := ((hv.contDiffAt (hV.mem_nhds hK)).differentiableAt (by simp)).hasDerivAt
  exact (hd_sum.mul hv_K).deriv

private theorem bound_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ M ≥ 0, ∀ K ∈ Icc a b, |f K| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨max C 0, le_max_right _ _, fun K hK ↦ ?_⟩
  exact (Real.norm_eq_abs _ ▸ hC K hK).trans (le_max_left _ _)

private theorem phi_derivative_bounds {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ φ p.1 p.2) (univ ×ˢ Ioi 0))
    {a b : ℝ} (ha : 0 < a) :
    ∃ M₀ ≥ 0, ∃ M₁ ≥ 0, ∃ M₂ ≥ 0,
      ∀ q ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ K ∈ Icc a b,
        |φ q K| ≤ M₀ ∧
        |deriv (fun k ↦ φ q k) K| ≤ M₁ ∧
        |deriv (fun k ↦ deriv (fun k' ↦ φ q k') k) K| ≤ M₂ := by
  let S₂ : Set (ℝ × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  have hS₂ : IsOpen S₂ := isOpen_univ.prod isOpen_Ioi
  let Φ : ℝ × ℝ → ℝ := fun p ↦ φ p.1 p.2
  let Φ₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ Φ p (0, 1)
  let Φ₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ Φ₁ p (0, 1)
  have hΦ₁ : ContDiffOn ℝ ∞ Φ₁ S₂ :=
    (hφ.fderiv_of_isOpen hS₂ le_rfl).clm_apply contDiffOn_const
  have hΦ₂ : ContDiffOn ℝ ∞ Φ₂ S₂ :=
    (hΦ₁.fderiv_of_isOpen hS₂ le_rfl).clm_apply contDiffOn_const
  have hcomp : IsCompact (Icc (0 : ℝ) (Real.pi / 2) ×ˢ Icc a b) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub : Icc (0 : ℝ) (Real.pi / 2) ×ˢ Icc a b ⊆ S₂ := fun p hp ↦
    ⟨mem_univ _, lt_of_lt_of_le ha hp.2.1⟩
  obtain ⟨C₀, hC₀⟩ := hcomp.exists_bound_of_continuousOn (hφ.continuousOn.mono hsub)
  obtain ⟨C₁, hC₁⟩ := hcomp.exists_bound_of_continuousOn (hΦ₁.continuousOn.mono hsub)
  obtain ⟨C₂, hC₂⟩ := hcomp.exists_bound_of_continuousOn (hΦ₂.continuousOn.mono hsub)
  refine ⟨max C₀ 0, le_max_right _ _, max C₁ 0, le_max_right _ _, max C₂ 0, le_max_right _ _,
    fun q hq K hK ↦ ?_⟩
  have hmem : (q, K) ∈ Icc (0 : ℝ) (Real.pi / 2) ×ˢ Icc a b := ⟨hq, hK⟩
  have hK0 : K ∈ Ioi (0 : ℝ) := lt_of_lt_of_le ha hK.1
  have hd1 : ∀ {k : ℝ}, k ∈ Ioi (0 : ℝ) → deriv (fun r ↦ φ q r) k = Φ₁ (q, k) := by
    intro k hk
    have hmemk : (q, k) ∈ S₂ := ⟨mem_univ _, hk⟩
    have hd := ((hφ.contDiffAt (hS₂.mem_nhds hmemk)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp_hasDerivAt k ((hasDerivAt_const k q).prodMk (hasDerivAt_id k))).deriv
  have hd2 : deriv (fun k ↦ deriv (fun k' ↦ φ q k') k) K = Φ₂ (q, K) := by
    have hev : (fun k ↦ deriv (fun k' ↦ φ q k') k) =ᶠ[𝓝 K] fun k ↦ Φ₁ (q, k) := by
      filter_upwards [isOpen_Ioi.mem_nhds hK0] with k hk
      exact hd1 hk
    rw [hev.deriv_eq]
    have hmemK : (q, K) ∈ S₂ := ⟨mem_univ _, hK0⟩
    have hd := ((hΦ₁.contDiffAt (hS₂.mem_nhds hmemK)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp_hasDerivAt K ((hasDerivAt_const K q).prodMk (hasDerivAt_id K))).deriv
  refine ⟨(Real.norm_eq_abs _ ▸ hC₀ (q, K) hmem).trans (le_max_left _ _), ?_, ?_⟩
  · rw [hd1 hK0]
    exact (Real.norm_eq_abs _ ▸ hC₁ (q, K) hmem).trans (le_max_left _ _)
  · rw [hd2]
    exact (Real.norm_eq_abs _ ▸ hC₂ (q, K) hmem).trans (le_max_left _ _)

/-! ### 3. Two-Step Integration by Parts with Boundary Terms -/

private theorem ibp_step_with_boundary {c : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hc : ContDiffOn ℝ ∞ c V) (hc0 : ∀ K ∈ V, deriv c K ≠ 0)
    {H : ℝ → ℝ → ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V))
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w V)
    {u z : ℝ} (huz : u ≤ z) (huz_sub : Icc u z ⊆ V) {t Q : ℝ} (ht : t ≠ 0) :
    let v : ℝ → ℝ := fun k ↦ (deriv c k)⁻¹
    ∫ K in u..z, w K * deriv (fun q ↦ H t q K) Q =
      t⁻¹ * (w z * v z * H t Q z - w u * v u * H t Q u) +
        t⁻¹ * ∫ K in u..z, (w K * v K * commutingField (deriv c) H t Q K -
          deriv (fun k ↦ w k * v k) K * H t Q K) := by
  intro v
  have hc' : ContDiffOn ℝ ∞ (deriv c) V := hc.deriv_of_isOpen hV le_rfl
  have hv : ContDiffOn ℝ ∞ v V := hc'.inv hc0
  have hwv : ContDiffOn ℝ ∞ (fun k ↦ w k * v k) V := hw.mul hv
  have hH_K : ContDiffOn ℝ ∞ (fun k ↦ H t Q k) V :=
    hH.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun _ hk ↦ ⟨mem_univ _, mem_univ _, hk⟩
  obtain ⟨hwv_d, hwv'_c⟩ := contDiffOn_deriv_of_open_slice hV hwv
  obtain ⟨hH_d, hH'_c⟩ := contDiffOn_deriv_of_open_slice hV hH_K
  have hIcc : [[u, z]] ⊆ V := by rwa [uIcc_of_le huz]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun K hK ↦ hwv_d K (hIcc hK)) (fun K hK ↦ hH_d K (hIcc hK))
    (hwv'_c.mono hIcc).intervalIntegrable (hH'_c.mono hIcc).intervalIntegrable
  have hYH : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦ commutingField (deriv c) H p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V) :=
    contDiffOn_commutingField hV hH hc'
  have hYH_c : ContinuousOn (fun K ↦ commutingField (deriv c) H t Q K) V :=
    hYH.continuousOn.comp
      (Continuous.continuousOn (f := fun k : ℝ ↦ (t, Q, k)) (by fun_prop))
      fun _ hk ↦ ⟨mem_univ _, mem_univ _, hk⟩
  have hi1 : IntervalIntegrable (fun K ↦ w K * v K * commutingField (deriv c) H t Q K)
      volume u z :=
    ((hwv.continuousOn.mul hYH_c).mono hIcc).intervalIntegrable
  have hi2 : IntervalIntegrable (fun K ↦ w K * v K * deriv (fun k ↦ H t Q k) K) volume u z :=
    ((hwv.continuousOn.mul hH'_c).mono hIcc).intervalIntegrable
  have hi3 : IntervalIntegrable (fun K ↦ deriv (fun k ↦ w k * v k) K * H t Q K) volume u z :=
    ((hwv'_c.mul hH_K.continuousOn).mono hIcc).intervalIntegrable
  have hcongr : ∫ K in u..z, w K * deriv (fun q ↦ H t q K) Q =
      ∫ K in u..z, t⁻¹ * (w K * v K * commutingField (deriv c) H t Q K +
        w K * v K * deriv (fun k ↦ H t Q k) K) := by
    refine intervalIntegral.integral_congr fun K hK ↦ ?_
    have hck : deriv c K ≠ 0 := hc0 K (hIcc hK)
    simp only [v, commutingField_apply]
    field_simp
    ring
  have hre : ∀ x y z : ℝ, t⁻¹ * (x + (y - z)) = t⁻¹ * y + t⁻¹ * (x - z) := fun _ _ _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, hibp,
    hre, ← intervalIntegral.integral_sub hi1 hi3]

private theorem two_step_ibp_with_boundary {c : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hc : ContDiffOn ℝ ∞ c V) (hc0 : ∀ K ∈ V, deriv c K ≠ 0)
    {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V))
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w V)
    {u z : ℝ} (huz : u ≤ z) (huz_sub : Icc u z ⊆ V) {t Q : ℝ} (ht : t ≠ 0) :
    let v : ℝ → ℝ := fun k ↦ (deriv c k)⁻¹
    let G_Q : ℝ → ℝ → ℝ → ℝ := fun s q k ↦ deriv (fun q' ↦ G s q' k) q
    let α₂ : ℝ → ℝ := fun k ↦ w k * v k * v k
    let α₁ : ℝ → ℝ := fun k ↦ -deriv (fun r ↦ w r * v r * v r) k -
      deriv (fun r ↦ w r * v r) k * v k
    let α₀ : ℝ → ℝ := fun k ↦ deriv (fun r ↦ deriv (fun s ↦ w s * v s) r * v r) k
    ∫ K in u..z, w K * deriv (fun q ↦ G_Q t q K) Q =
      t⁻¹ * (w z * v z * G_Q t Q z - w u * v u * G_Q t Q u) +
        (t⁻¹) ^ 2 * (w z * v z * v z * commutingField (deriv c) G t Q z -
          w u * v u * v u * commutingField (deriv c) G t Q u) +
        (t⁻¹) ^ 2 * ((-deriv (fun r ↦ w r * v r) z * v z) * G t Q z -
          (-deriv (fun r ↦ w r * v r) u * v u) * G t Q u) +
        (t⁻¹) ^ 2 * ∫ K in u..z,
          (α₂ K * (commutingField (deriv c))^[2] G t Q K +
            α₁ K * (commutingField (deriv c))^[1] G t Q K +
            α₀ K * (commutingField (deriv c))^[0] G t Q K) := by
  intro v G_Q α₂ α₁ α₀
  have hc' : ContDiffOn ℝ ∞ (deriv c) V := hc.deriv_of_isOpen hV le_rfl
  have hv : ContDiffOn ℝ ∞ v V := hc'.inv hc0
  have hG_Q : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ G_Q p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V) :=
    contDiffOn_deriv_Q hV hG
  have hYG_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦ commutingField (deriv c) G p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V) :=
    contDiffOn_commutingField hV hG hc'
  have hY2G_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦ (commutingField (deriv c))^[2] G p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ V) :=
    contDiffOn_commutingField_iterate hV hG hc' 2
  have hwv : ContDiffOn ℝ ∞ (fun k ↦ w k * v k) V := hw.mul hv
  have hdwv_neg : ContDiffOn ℝ ∞ (fun k ↦ -deriv (fun r ↦ w r * v r) k) V :=
    (hwv.deriv_of_isOpen hV le_rfl).neg
  have hstep1 := ibp_step_with_boundary hV hc hc0 hG_Q hw huz huz_sub ht (Q := Q)
  have hstep2a := ibp_step_with_boundary hV hc hc0 hYG_cd hwv huz huz_sub ht (Q := Q)
  have hstep2b := ibp_step_with_boundary hV hc hc0 hG hdwv_neg huz huz_sub ht (Q := Q)
  have hIcc : [[u, z]] ⊆ V := by rwa [uIcc_of_le huz]
  have hsliceK : ∀ {H : ℝ → ℝ → ℝ → ℝ},
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V) →
      ContinuousOn (fun K ↦ H t Q K) V := fun hH ↦
    hH.continuousOn.comp
      (Continuous.continuousOn (f := fun k : ℝ ↦ (t, Q, k)) (by fun_prop))
      fun _ hk ↦ ⟨mem_univ _, mem_univ _, hk⟩
  have hi1 : IntervalIntegrable
      (fun K ↦ w K * v K * commutingField (deriv c) G_Q t Q K) volume u z :=
    ((hwv.continuousOn.mul (hsliceK (contDiffOn_commutingField hV hG_Q hc'))).mono
      hIcc).intervalIntegrable
  have hdwv : ContDiffOn ℝ ∞ (deriv fun k ↦ w k * v k) V := hwv.deriv_of_isOpen hV le_rfl
  have hi2 : IntervalIntegrable
      (fun K ↦ deriv (fun k ↦ w k * v k) K * G_Q t Q K) volume u z :=
    ((hdwv.continuousOn.mul (hsliceK hG_Q)).mono hIcc).intervalIntegrable
  have hcongr1 : ∫ K in u..z, w K * v K * commutingField (deriv c) G_Q t Q K =
      ∫ K in u..z, w K * v K * deriv (fun q ↦ commutingField (deriv c) G t q K) Q :=
    intervalIntegral.integral_congr fun K hK ↦ by
      rw [commutingField_deriv_Q hV (hG.of_le (by simp)) (hIcc hK)]
  have hcongr2 : (-∫ K in u..z, deriv (fun k ↦ w k * v k) K * G_Q t Q K) =
      ∫ K in u..z, (-deriv (fun k ↦ w k * v k) K) * deriv (fun q ↦ G t q K) Q := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun K _ ↦ ?_
    simp only [G_Q]
    ring
  have hα₂_cd : ContDiffOn ℝ ∞ α₂ V := hwv.mul hv
  have hdα₂_cd : ContDiffOn ℝ ∞ (deriv α₂) V := hα₂_cd.deriv_of_isOpen hV le_rfl
  have hint_a : IntervalIntegrable
      (fun K ↦ w K * v K * v K * commutingField (deriv c) (commutingField (deriv c) G) t Q K -
        deriv (fun k ↦ w k * v k * v k) K * commutingField (deriv c) G t Q K) volume u z := by
    have hmem : IntervalIntegrable
        (fun K ↦ α₂ K * (commutingField (deriv c))^[2] G t Q K -
          deriv α₂ K * commutingField (deriv c) G t Q K) volume u z :=
      (((hα₂_cd.continuousOn.mul (hsliceK hY2G_cd)).sub
        (hdα₂_cd.continuousOn.mul (hsliceK hYG_cd))).mono hIcc).intervalIntegrable
    simpa only [α₂, Function.iterate_succ_apply', Function.iterate_zero_apply] using hmem
  have hint_b : IntervalIntegrable
      (fun K ↦ -deriv (fun r ↦ w r * v r) K * v K * commutingField (deriv c) G t Q K -
        deriv (fun k ↦ -deriv (fun r ↦ w r * v r) k * v k) K * G t Q K) volume u z := by
    have hneg_wv : ContDiffOn ℝ ∞ (fun k ↦ -deriv (fun r ↦ w r * v r) k * v k) V :=
      hdwv_neg.mul hv
    have hdneg_wv : ContDiffOn ℝ ∞ (deriv fun k ↦ -deriv (fun r ↦ w r * v r) k * v k) V :=
      hneg_wv.deriv_of_isOpen hV le_rfl
    exact (((hneg_wv.continuousOn.mul (hsliceK hYG_cd)).sub
      (hdneg_wv.continuousOn.mul (hsliceK hG))).mono hIcc).intervalIntegrable
  have hderiv_neg_eq : ∀ K ∈ V,
      deriv (fun k ↦ -deriv (fun r ↦ w r * v r) k * v k) K = -α₀ K := fun K hK ↦ by
    have heq : (fun k ↦ -deriv (fun r ↦ w r * v r) k * v k) =
        fun k ↦ -(deriv (fun r ↦ w r * v r) k * v k) := by
      ext k
      ring
    rw [heq, deriv.fun_neg]
  rw [hstep1, intervalIntegral.integral_sub hi1 hi2, hcongr1]
  have hsub : (∫ K in u..z, w K * v K * deriv (fun q ↦ commutingField (deriv c) G t q K) Q) -
        ∫ K in u..z, deriv (fun k ↦ w k * v k) K * G_Q t Q K =
      (∫ K in u..z, w K * v K * deriv (fun q ↦ commutingField (deriv c) G t q K) Q) +
        ∫ K in u..z, (-deriv (fun k ↦ w k * v k) K) * deriv (fun q ↦ G t q K) Q := by
    rw [sub_eq_add_neg, hcongr2]
  rw [hsub, hstep2a, hstep2b]
  have hsum (a₀ b₁ c₁ b₂ c₂ : ℝ) :
      t⁻¹ * a₀ + t⁻¹ * ((t⁻¹ * b₁ + t⁻¹ * c₁) + (t⁻¹ * b₂ + t⁻¹ * c₂)) =
        t⁻¹ * a₀ + (t⁻¹) ^ 2 * b₁ + (t⁻¹) ^ 2 * b₂ + (t⁻¹) ^ 2 * (c₁ + c₂) := by ring
  rw [hsum, ← intervalIntegral.integral_add hint_a hint_b]
  congr 2
  refine intervalIntegral.integral_congr fun K hK ↦ ?_
  rw [hderiv_neg_eq K (hIcc hK)]
  simp only [α₂, α₁, Function.iterate_succ_apply', Function.iterate_zero_apply]
  ring

private theorem abs_two_step_ibp_integral_le {c : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hc : ContDiffOn ℝ ∞ c V) (hc0 : ∀ K ∈ V, deriv c K ≠ 0)
    {G : ℝ → ℝ → ℝ → ℝ} {a b u z : ℝ} (hau : a ≤ u) (huz : u ≤ z) (hzb : z ≤ b)
    (hab_sub : Icc a b ⊆ V) {t Q B : ℝ} (hB0 : 0 ≤ B)
    (hG_bound : ∀ ℓ ≤ 2, ∀ t Q K, K ∈ Icc a b →
      |((commutingField (deriv c))^[ℓ] G) t Q K| ≤ 8 * Real.pi * B)
    {M₀ M₁ M₂ V₀ V₁ V₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hV₀ : 0 ≤ V₀) (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hv_b : ∀ K ∈ Icc a b,
      |(deriv c K)⁻¹| ≤ V₀ ∧
      |deriv (fun k ↦ (deriv c k)⁻¹) K| ≤ V₁ ∧
      |deriv (fun k ↦ deriv (fun r ↦ (deriv c r)⁻¹) k) K| ≤ V₂)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w V)
    (hw_b : ∀ K ∈ Icc u z,
      |w K| ≤ M₀ ∧ |deriv w K| ≤ M₁ ∧ |deriv (fun k ↦ deriv w k) K| ≤ M₂) :
    let v : ℝ → ℝ := fun k ↦ (deriv c k)⁻¹
    let α₂ : ℝ → ℝ := fun k ↦ w k * v k * v k
    let α₁ : ℝ → ℝ := fun k ↦ -deriv (fun r ↦ w r * v r * v r) k -
      deriv (fun r ↦ w r * v r) k * v k
    let α₀ : ℝ → ℝ := fun k ↦ deriv (fun r ↦ deriv (fun s ↦ w s * v s) r * v r) k
    let K_coeff : ℝ :=
      M₀ * V₀ ^ 2 + (2 * M₁ * V₀ ^ 2 + 3 * M₀ * V₀ * V₁) +
        (M₂ * V₀ ^ 2 + 3 * M₁ * V₀ * V₁ + M₀ * V₀ * V₂ + M₀ * V₁ ^ 2)
    |∫ K in u..z,
        (α₂ K * (commutingField (deriv c))^[2] G t Q K +
          α₁ K * (commutingField (deriv c))^[1] G t Q K +
          α₀ K * (commutingField (deriv c))^[0] G t Q K)| ≤
      (z - u) * K_coeff * (8 * Real.pi * B) := by
  intro v α₂ α₁ α₀ K_coeff
  have hc' : ContDiffOn ℝ ∞ (deriv c) V := hc.deriv_of_isOpen hV le_rfl
  have hv : ContDiffOn ℝ ∞ v V := hc'.inv hc0
  have hpt : ∀ K ∈ Ι u z,
      ‖α₂ K * (commutingField (deriv c))^[2] G t Q K +
        α₁ K * (commutingField (deriv c))^[1] G t Q K +
        α₀ K * (commutingField (deriv c))^[0] G t Q K‖ ≤
      K_coeff * (8 * Real.pi * B) := by
    intro K hK
    have hKuz : K ∈ Icc u z := uIoc_subset_uIcc.trans (uIcc_of_le huz).subset hK
    have hKab : K ∈ Icc a b := ⟨hau.trans hKuz.1, hKuz.2.trans hzb⟩
    have hKV : K ∈ V := hab_sub hKab
    obtain ⟨hw0, hw1, hw2⟩ := hw_b K hKuz
    obtain ⟨hv0, hv1, hv2⟩ := hv_b K hKab
    have hα₂_le : |α₂ K| ≤ M₀ * V₀ ^ 2 := by
      simp only [α₂, abs_mul]
      calc |w K| * |v K| * |v K|
          ≤ M₀ * V₀ * V₀ := by gcongr
        _ = M₀ * V₀ ^ 2 := by ring
    have hdwv_le : |deriv (fun r ↦ w r * v r) K| ≤ M₁ * V₀ + M₀ * V₁ := by
      rw [deriv_mul_of_contDiffOn hV hw hv hKV]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      gcongr
    have hdwvv_le : |deriv (fun r ↦ w r * v r * v r) K| ≤ M₁ * V₀ ^ 2 + 2 * M₀ * V₀ * V₁ := by
      rw [deriv_mul_sq_of_contDiffOn hV hw hv hKV]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, Nat.abs_ofNat]
      calc |deriv w K| * |v K| * |v K| + 2 * |w K| * |v K| * |deriv v K|
          ≤ M₁ * V₀ * V₀ + 2 * M₀ * V₀ * V₁ := by gcongr
        _ = M₁ * V₀ ^ 2 + 2 * M₀ * V₀ * V₁ := by ring
    have hα₁_le : |α₁ K| ≤ 2 * M₁ * V₀ ^ 2 + 3 * M₀ * V₀ * V₁ := by
      simp only [α₁]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul]
      have hmul : |deriv (fun r ↦ w r * v r) K| * |v K| ≤ (M₁ * V₀ + M₀ * V₁) * V₀ := by gcongr
      linarith
    have hα₀_le : |α₀ K| ≤
        M₂ * V₀ ^ 2 + 3 * M₁ * V₀ * V₁ + M₀ * V₀ * V₂ + M₀ * V₁ ^ 2 := by
      simp only [α₀]
      rw [deriv_deriv_mul_v_of_contDiffOn hV hw hv hKV]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      have hA : |deriv (deriv w) K * v K + 2 * deriv w K * deriv v K + w K * deriv (deriv v) K| ≤
          M₂ * V₀ + 2 * M₁ * V₁ + M₀ * V₂ := by
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        simp only [abs_mul, Nat.abs_ofNat]
        gcongr
      have hB : |deriv w K * v K + w K * deriv v K| ≤ M₁ * V₀ + M₀ * V₁ := by
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul]
        gcongr
      calc |deriv (deriv w) K * v K + 2 * deriv w K * deriv v K + w K * deriv (deriv v) K| * |v K| +
            |deriv w K * v K + w K * deriv v K| * |deriv v K|
          ≤ (M₂ * V₀ + 2 * M₁ * V₁ + M₀ * V₂) * V₀ + (M₁ * V₀ + M₀ * V₁) * V₁ := by gcongr
        _ = M₂ * V₀ ^ 2 + 3 * M₁ * V₀ * V₁ + M₀ * V₀ * V₂ + M₀ * V₁ ^ 2 := by ring
    have hG2 := hG_bound 2 (by norm_num) t Q K hKab
    have hG1 := hG_bound 1 (by norm_num) t Q K hKab
    have hG0 := hG_bound 0 (by norm_num) t Q K hKab
    have hB8 : 0 ≤ 8 * Real.pi * B := by positivity
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [abs_mul]
    have ht2 : |α₂ K| * |((commutingField (deriv c))^[2] G) t Q K| ≤
        (M₀ * V₀ ^ 2) * (8 * Real.pi * B) := by gcongr
    have ht1 : |α₁ K| * |((commutingField (deriv c))^[1] G) t Q K| ≤
        (2 * M₁ * V₀ ^ 2 + 3 * M₀ * V₀ * V₁) * (8 * Real.pi * B) := by gcongr
    have ht0 : |α₀ K| * |((commutingField (deriv c))^[0] G) t Q K| ≤
        (M₂ * V₀ ^ 2 + 3 * M₁ * V₀ * V₁ + M₀ * V₀ * V₂ + M₀ * V₁ ^ 2) *
          (8 * Real.pi * B) := by gcongr
    exact (add_le_add (add_le_add ht2 ht1) ht0).trans_eq (by simp only [K_coeff]; ring)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huz)] at hint
  exact hint.trans_eq (by ring)

/-! ### 4. Piecewise-Smooth Bulk Integral Decay Estimate -/

private theorem abs_two_step_ibp_zero_boundary_le {c : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hc : ContDiffOn ℝ ∞ c V) (hc0 : ∀ K ∈ V, deriv c K ≠ 0)
    {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V))
    {a b : ℝ} (hab : a ≤ b) (hab_sub : Icc a b ⊆ V) {t Q B : ℝ} (ht : t ≠ 0) (hB0 : 0 ≤ B)
    (hG_bound : ∀ ℓ ≤ 2, ∀ t Q K, K ∈ Icc a b →
      |((commutingField (deriv c))^[ℓ] G) t Q K| ≤ 8 * Real.pi * B)
    (haG : G t Q a = 0) (hbG : G t Q b = 0)
    (haGQ : deriv (fun q ↦ G t q a) Q = 0) (hbGQ : deriv (fun q ↦ G t q b) Q = 0)
    (haYG : commutingField (deriv c) G t Q a = 0)
    (hbYG : commutingField (deriv c) G t Q b = 0)
    {M₀ M₁ M₂ V₀ V₁ V₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hV₀ : 0 ≤ V₀) (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hv_b : ∀ K ∈ Icc a b,
      |(deriv c K)⁻¹| ≤ V₀ ∧
      |deriv (fun k ↦ (deriv c k)⁻¹) K| ≤ V₁ ∧
      |deriv (fun k ↦ deriv (fun r ↦ (deriv c r)⁻¹) k) K| ≤ V₂)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w V)
    (hw_b : ∀ K ∈ Icc a b,
      |w K| ≤ M₀ ∧ |deriv w K| ≤ M₁ ∧ |deriv (fun k ↦ deriv w k) K| ≤ M₂) :
    let K_coeff : ℝ :=
      M₀ * V₀ ^ 2 + (2 * M₁ * V₀ ^ 2 + 3 * M₀ * V₀ * V₁) +
        (M₂ * V₀ ^ 2 + 3 * M₁ * V₀ * V₁ + M₀ * V₀ * V₂ + M₀ * V₁ ^ 2)
    |∫ K in a..b, w K * deriv (fun q ↦ deriv (fun q' ↦ G t q' K) q) Q| ≤
      (t⁻¹) ^ 2 * (b - a) * K_coeff * (8 * Real.pi * B) := by
  intro K_coeff
  have hibp := two_step_ibp_with_boundary hV hc hc0 hG hw hab hab_sub ht (Q := Q)
  dsimp only at hibp
  rw [haG, hbG, haGQ, hbGQ, haYG, hbYG] at hibp
  simp only [mul_zero, sub_self, add_zero, zero_add] at hibp
  rw [hibp, abs_mul, abs_of_nonneg (sq_nonneg t⁻¹)]
  have hint := abs_two_step_ibp_integral_le hV hc hc0 le_rfl hab le_rfl hab_sub
    (t := t) (Q := Q) hB0 hG_bound hM₀ hM₁ hM₂ hV₀ hV₁ hV₂ hv_b hw hw_b
  calc (t⁻¹) ^ 2 * |∫ K in a..b, _|
      ≤ (t⁻¹) ^ 2 * ((b - a) * K_coeff * (8 * Real.pi * B)) := by gcongr
    _ = (t⁻¹) ^ 2 * (b - a) * K_coeff * (8 * Real.pi * B) := by ring

private theorem abs_inner_min_integral_split_le {c : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hcV : ContDiffOn ℝ ∞ c V) (hc0 : ∀ K ∈ V, deriv c K ≠ 0)
    {φ : ℝ → ℝ → ℝ} {a b x' B t Q' : ℝ} (hab : a < b) (hx' : 0 < x') (ht0 : t ≠ 0) (hB0 : 0 ≤ B)
    (hIcc_U : Icc a b ⊆ Ioi 0) (hIcc_V : Icc a b ⊆ V)
    {M₀ M₁ M₂ V₀ V₁ V₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hV₀ : 0 ≤ V₀) (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hv_b : ∀ K ∈ Icc a b,
      |(deriv c K)⁻¹| ≤ V₀ ∧
      |deriv (fun k ↦ (deriv c k)⁻¹) K| ≤ V₁ ∧
      |deriv (fun k ↦ deriv (fun r ↦ (deriv c r)⁻¹) k) K| ≤ V₂)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ Ioi 0))
    {ψ : ℝ → ℝ} (hψ_eq : ∀ K, ψ K = φ |Q'| K)
    (hψ_cd_V : ContDiffOn ℝ ∞ ψ V) (hψ_cont : ContinuousOn ψ (Icc a b))
    (hψ_mono : StrictMonoOn ψ (Icc a b))
    (hψ_b : ∀ K ∈ Icc a b,
      |ψ K| ≤ M₀ ∧ |deriv ψ K| ≤ M₁ ∧ |deriv (fun k ↦ deriv ψ k) K| ≤ M₂)
    {G : ℝ → ℝ → ℝ → ℝ}
    (hG_V : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V))
    (hG_bound : ∀ ℓ ≤ 2, ∀ s q' K, K ∈ Icc a b →
      |((commutingField (deriv c))^[ℓ] G) s q' K| ≤ 8 * Real.pi * B)
    (hva : G t Q' a = 0 ∧ deriv (fun q ↦ G t q a) Q' = 0 ∧
      commutingField (deriv c) G t Q' a = 0)
    (hvb : G t Q' b = 0 ∧ deriv (fun q ↦ G t q b) Q' = 0 ∧
      commutingField (deriv c) G t Q' b = 0)
    (hF_Q_sq : ∀ K ∈ Icc a b,
      deriv (fun q' ↦ F t q' K) Q' = deriv (fun q' ↦ deriv (fun q'' ↦ G t q'' K) q') Q')
    (hxa : ψ a < x') (hbx : x' < ψ b) :
    let K_coeff : ℝ :=
      M₀ * V₀ ^ 2 + (2 * M₁ * V₀ ^ 2 + 3 * M₀ * V₀ * V₁) +
        (M₂ * V₀ ^ 2 + 3 * M₁ * V₀ * V₁ + M₀ * V₀ * V₂ + M₀ * V₁ ^ 2)
    |∫ K in a..b, min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q'| ≤
      (t⁻¹) ^ 2 * (M₁ * V₀ ^ 2 + (b - a) * K_coeff) * (8 * Real.pi * B) := by
  intro K_coeff
  obtain ⟨Kstar, hKstar_mem, hKstar_eq⟩ :=
    intermediate_value_Icc hab.le hψ_cont ⟨hxa.le, hbx.le⟩
  have hx_le_M₀ : x' ≤ M₀ :=
    (hbx.le.trans (le_abs_self (ψ b))).trans (hψ_b b (right_mem_Icc.mpr hab.le)).1
  have hconst_b : ∀ K ∈ Icc Kstar b,
      |(fun _ : ℝ ↦ x') K| ≤ M₀ ∧
      |deriv (fun _ : ℝ ↦ x') K| ≤ M₁ ∧
      |deriv (fun k ↦ deriv (fun _ : ℝ ↦ x') k) K| ≤ M₂ := fun _ _ ↦ by
    simp [abs_of_pos hx', hx_le_M₀, hM₁, hM₂]
  have hF_Q_cont : ContinuousOn (fun K ↦ deriv (fun q' ↦ F t q' K) Q') (Icc a b) := by
    refine (contDiffOn_deriv_Q isOpen_Ioi hF).continuousOn.comp
      (Continuous.continuousOn (f := fun k : ℝ ↦ (t, Q', k)) (by fun_prop)) ?_
    exact fun k hk ↦ ⟨mem_univ _, mem_univ _, hIcc_U hk⟩
  have hint_cont : ContinuousOn
      (fun K ↦ min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q') (Icc a b) := by
    have hmin : ContinuousOn (fun K ↦ min x' (φ |Q'| K)) (Icc a b) :=
      (continuousOn_const (c := x') |>.inf hψ_cont).congr fun K _ ↦ by dsimp only; rw [hψ_eq K]
    exact hmin.mul hF_Q_cont
  have hi_left : IntervalIntegrable
      (fun K ↦ min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q') volume a Kstar :=
    (hint_cont.mono (Icc_subset_Icc le_rfl hKstar_mem.2)).intervalIntegrable_of_Icc hKstar_mem.1
  have hi_right : IntervalIntegrable
      (fun K ↦ min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q') volume Kstar b :=
    (hint_cont.mono (Icc_subset_Icc hKstar_mem.1 le_rfl)).intervalIntegrable_of_Icc hKstar_mem.2
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi_left hi_right).symm
  have hleft_congr : ∫ K in a..Kstar, min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q' =
      ∫ K in a..Kstar, ψ K * deriv (fun q' ↦ deriv (fun q'' ↦ G t q'' K) q') Q' := by
    refine intervalIntegral.integral_congr fun K hK ↦ ?_
    rw [uIcc_of_le hKstar_mem.1] at hK
    have hKab : K ∈ Icc a b := ⟨hK.1, hK.2.trans hKstar_mem.2⟩
    have hle : ψ K ≤ x' := (hψ_mono.monotoneOn hKab hKstar_mem hK.2).trans hKstar_eq.le
    rw [← hψ_eq K, min_eq_right hle, hF_Q_sq K hKab]
  have hright_congr : ∫ K in Kstar..b, min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q' =
      ∫ K in Kstar..b, x' * deriv (fun q' ↦ deriv (fun q'' ↦ G t q'' K) q') Q' := by
    refine intervalIntegral.integral_congr fun K hK ↦ ?_
    rw [uIcc_of_le hKstar_mem.2] at hK
    have hKab : K ∈ Icc a b := ⟨hKstar_mem.1.trans hK.1, hK.2⟩
    have hle : x' ≤ ψ K := hKstar_eq.symm.le.trans (hψ_mono.monotoneOn hKstar_mem hKab hK.1)
    rw [← hψ_eq K, min_eq_left hle, hF_Q_sq K hKab]
  have hibp_L := two_step_ibp_with_boundary hV hcV hc0 hG_V hψ_cd_V hKstar_mem.1
    ((Icc_subset_Icc le_rfl hKstar_mem.2).trans hIcc_V) ht0 (Q := Q')
  have hibp_R := two_step_ibp_with_boundary hV hcV hc0 hG_V (contDiffOn_const (c := x'))
    hKstar_mem.2 ((Icc_subset_Icc hKstar_mem.1 le_rfl).trans hIcc_V) ht0 (Q := Q')
  dsimp only at hibp_L hibp_R
  rw [hva.1, hva.2.1, hva.2.2] at hibp_L
  rw [hvb.1, hvb.2.1, hvb.2.2] at hibp_R
  simp only [mul_zero, sub_zero, zero_sub] at hibp_L hibp_R
  have hKstar_V : Kstar ∈ V := hIcc_V hKstar_mem
  have hv_cd : ContDiffOn ℝ ∞ (fun k ↦ (deriv c k)⁻¹) V :=
    (hcV.deriv_of_isOpen hV le_rfl).inv hc0
  have hd_jump : -deriv (fun r ↦ ψ r * (deriv c r)⁻¹) Kstar * (deriv c Kstar)⁻¹ -
      (-deriv (fun r ↦ x' * (deriv c r)⁻¹) Kstar * (deriv c Kstar)⁻¹) =
      -deriv ψ Kstar * (deriv c Kstar)⁻¹ * (deriv c Kstar)⁻¹ := by
    rw [deriv_mul_of_contDiffOn hV hψ_cd_V hv_cd hKstar_V,
      deriv_mul_of_contDiffOn hV contDiffOn_const hv_cd hKstar_V]
    simp only [deriv_const', zero_mul, zero_add, hKstar_eq]
    ring
  have halg (A B₁ B₂ C₁ C₂ D₁ D₂ I₁ I₂ : ℝ)
      (hA : A = B₁) (hB : B₂ = C₁) (hD : D₁ - D₂ = C₂) :
      t⁻¹ * A + (t⁻¹) ^ 2 * B₂ + (t⁻¹) ^ 2 * D₁ + (t⁻¹) ^ 2 * I₁ +
        (t⁻¹ * -B₁ + (t⁻¹) ^ 2 * -C₁ + (t⁻¹) ^ 2 * -D₂ + (t⁻¹) ^ 2 * I₂) =
        (t⁻¹) ^ 2 * C₂ + (t⁻¹) ^ 2 * I₁ + (t⁻¹) ^ 2 * I₂ := by
    rw [hA, hB, ← hD]
    ring
  rw [hsplit, hleft_congr, hright_congr, hibp_L, hibp_R,
    halg _ _ _ _ _ _ _ _ _
      (by rw [hKstar_eq]) (by rw [hKstar_eq]) (by rw [← mul_sub_right_distrib, hd_jump])]
  have hJ : |(-deriv ψ Kstar * (deriv c Kstar)⁻¹ * (deriv c Kstar)⁻¹) * G t Q' Kstar| ≤
      M₁ * V₀ ^ 2 * (8 * Real.pi * B) := by
    obtain ⟨_, hψ1, _⟩ := hψ_b Kstar hKstar_mem
    obtain ⟨hv0, _, _⟩ := hv_b Kstar hKstar_mem
    have hG0 := hG_bound 0 (by norm_num) t Q' Kstar hKstar_mem
    simp only [Function.iterate_zero_apply] at hG0
    simp only [abs_mul, abs_neg]
    calc |deriv ψ Kstar| * |(deriv c Kstar)⁻¹| * |(deriv c Kstar)⁻¹| * |G t Q' Kstar|
        ≤ M₁ * V₀ * V₀ * (8 * Real.pi * B) := by gcongr
      _ = M₁ * V₀ ^ 2 * (8 * Real.pi * B) := by ring
  have hI_L := abs_two_step_ibp_integral_le hV hcV hc0 le_rfl hKstar_mem.1 hKstar_mem.2
    hIcc_V (t := t) (Q := Q') hB0 hG_bound hM₀ hM₁ hM₂ hV₀ hV₁ hV₂ hv_b hψ_cd_V
    (fun K hK ↦ hψ_b K ⟨hK.1, hK.2.trans hKstar_mem.2⟩)
  have hI_R := abs_two_step_ibp_integral_le hV hcV hc0 hKstar_mem.1 hKstar_mem.2 le_rfl
    hIcc_V (t := t) (Q := Q') hB0 hG_bound hM₀ hM₁ hM₂ hV₀ hV₁ hV₂ hv_b contDiffOn_const
    hconst_b
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul, abs_of_nonneg (sq_nonneg t⁻¹)]
  simp only [abs_mul] at hJ
  have h1 := mul_le_mul_of_nonneg_left hJ (sq_nonneg t⁻¹)
  have h2 := mul_le_mul_of_nonneg_left hI_L (sq_nonneg t⁻¹)
  have h3 := mul_le_mul_of_nonneg_left hI_R (sq_nonneg t⁻¹)
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

private theorem abs_inner_min_integral_le {c : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hcU : ContDiffOn ℝ ∞ c (Ioi 0)) (hcV : ContDiffOn ℝ ∞ c V)
    (hc0 : ∀ K ∈ V, deriv c K ≠ 0)
    {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ φ p.1 p.2) (univ ×ˢ Ioi 0))
    {a b a' b' x' B t Q' : ℝ} (ha : 0 < a) (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    (hx' : 0 < x') (hB0 : 0 ≤ B) (ht : 1 ≤ |t|)
    (hIcc_U : Icc a b ⊆ Ioi 0) (hIcc_V : Icc a b ⊆ V)
    (hVU : V ⊆ Ioi 0)
    {M₀ M₁ M₂ V₀ V₁ V₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hV₀ : 0 ≤ V₀) (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hφ_b : ∀ q ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ K ∈ Icc a b,
      |φ q K| ≤ M₀ ∧
      |deriv (fun k ↦ φ q k) K| ≤ M₁ ∧
      |deriv (fun k ↦ deriv (fun k' ↦ φ q k') k) K| ≤ M₂)
    (hv_b : ∀ K ∈ Icc a b,
      |(deriv c K)⁻¹| ≤ V₀ ∧
      |deriv (fun k ↦ (deriv c k)⁻¹) K| ≤ V₁ ∧
      |deriv (fun k ↦ deriv (fun r ↦ (deriv c r)⁻¹) k) K| ≤ V₂)
    (hφ_nonneg : ∀ q ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ K ∈ Icc a b, 0 ≤ φ q K)
    (hφ_mono : ∀ q ∈ Ico 0 (Real.pi / 2), StrictMonoOn (φ q) (Icc a b))
    (hQ' : Q' ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ Ioi 0))
    (hper : ∀ t K, K ∈ Ioi 0 → Function.Periodic (fun Q ↦ F t Q K) (2 * Real.pi))
    (hsupp : ∀ t Q K, K ∈ Ioi 0 → K ∉ Icc a' b' → F t Q K = 0)
    (hB : ∀ ℓ ≤ 2, ∀ t Q K, K ∈ Icc a b →
      |((commutingField (deriv c))^[ℓ] F) t Q K| ≤ B) :
    let K_coeff : ℝ :=
      M₀ * V₀ ^ 2 + (2 * M₁ * V₀ ^ 2 + 3 * M₀ * V₀ * V₁) +
        (M₂ * V₀ ^ 2 + 3 * M₁ * V₀ * V₁ + M₀ * V₀ * V₂ + M₀ * V₁ ^ 2)
    |∫ K in a..b, min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q'| ≤
      (t⁻¹) ^ 2 * (M₁ * V₀ ^ 2 + (b - a) * K_coeff) * (8 * Real.pi * B) := by
  intro K_coeff
  have hab : a < b := by linarith
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at ht
    linarith
  let q : ℝ := |Q'|
  have hq_Ico : q ∈ Ico 0 (Real.pi / 2) :=
    ⟨abs_nonneg Q', abs_lt.mpr ⟨by linarith [hQ'.1], hQ'.2⟩⟩
  have hq_Icc : q ∈ Icc 0 (Real.pi / 2) := Ico_subset_Icc_self hq_Ico
  let ψ : ℝ → ℝ := fun k ↦ φ q k
  have hψ_cd_U : ContDiffOn ℝ ∞ ψ (Ioi 0) :=
    hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hk ↦ ⟨mem_univ _, hk⟩
  have hψ_cd_V : ContDiffOn ℝ ∞ ψ V := hψ_cd_U.mono hVU
  have hψ_cont : ContinuousOn ψ (Icc a b) := hψ_cd_U.continuousOn.mono hIcc_U
  have hψ_mono : StrictMonoOn ψ (Icc a b) := hφ_mono q hq_Ico
  have hψ_nonneg : ∀ K ∈ Icc a b, 0 ≤ ψ K := fun K hK ↦ hφ_nonneg q hq_Icc K hK
  have hψ_b : ∀ K ∈ Icc a b,
      |ψ K| ≤ M₀ ∧ |deriv ψ K| ≤ M₁ ∧ |deriv (fun k ↦ deriv ψ k) K| ≤ M₂ :=
    fun K hK ↦ hφ_b q hq_Icc K hK
  let G : ℝ → ℝ → ℝ → ℝ := periodicAntiderivParam F
  have hG_U : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ Ioi 0) :=
    contDiffOn_periodicAntiderivParam isOpen_Ioi hF
  have hG_V : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V) :=
    hG_U.mono (prod_mono_right (prod_mono_right hVU))
  have hdc_U : ContDiffOn ℝ ∞ (deriv c) (Ioi 0) := hcU.deriv_of_isOpen isOpen_Ioi le_rfl
  have hG_bound : ∀ ℓ ≤ 2, ∀ s q' K, K ∈ Icc a b →
      |((commutingField (deriv c))^[ℓ] G) s q' K| ≤ 8 * Real.pi * B :=
    periodicAntiderivParam_commutingField_bound isOpen_Ioi hF hdc_U hper hIcc_U hB
  have hva := periodicAntiderivParam_vanish_outside (dc := deriv c) hsupp ha (Or.inl haa')
    (t := t) (Q := Q')
  have hvb := periodicAntiderivParam_vanish_outside (dc := deriv c) hsupp
    (lt_trans ha (lt_trans haa' (lt_trans ha'b' hb'b))) (Or.inr hb'b) (t := t) (Q := Q')
  have hva' : G t Q' a = 0 ∧ deriv (fun q ↦ G t q a) Q' = 0 ∧
      commutingField (deriv c) G t Q' a = 0 := ⟨hva.1, hva.2.1, hva.2.2.1⟩
  have hvb' : G t Q' b = 0 ∧ deriv (fun q ↦ G t q b) Q' = 0 ∧
      commutingField (deriv c) G t Q' b = 0 := ⟨hvb.1, hvb.2.1, hvb.2.2.1⟩
  have hF_Q_sq : ∀ K ∈ Icc a b,
      deriv (fun q' ↦ F t q' K) Q' =
        deriv (fun q' ↦ deriv (fun q'' ↦ G t q'' K) q') Q' := fun K hK ↦
    (deriv_Q_sq_periodicAntiderivParam (hF.of_le (by simp)) (hIcc_U hK)).symm
  by_cases hxa : x' ≤ ψ a
  · have hψa0 : 0 ≤ ψ a := hψ_nonneg a (left_mem_Icc.mpr hab.le)
    have hx_le_M₀ : x' ≤ M₀ :=
      hxa.trans ((abs_of_nonneg hψa0).symm ▸ (hψ_b a (left_mem_Icc.mpr hab.le)).1)
    have hconst_b : ∀ K ∈ Icc a b,
        |(fun _ : ℝ ↦ x') K| ≤ M₀ ∧
        |deriv (fun _ : ℝ ↦ x') K| ≤ M₁ ∧
        |deriv (fun k ↦ deriv (fun _ : ℝ ↦ x') k) K| ≤ M₂ := fun _ _ ↦ by
      simp [abs_of_pos hx', hx_le_M₀, hM₁, hM₂]
    have hcongr : ∫ K in a..b, min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q' =
        ∫ K in a..b, (fun _ : ℝ ↦ x') K * deriv (fun q' ↦ deriv (fun q'' ↦ G t q'' K) q') Q' := by
      refine intervalIntegral.integral_congr fun K hK ↦ ?_
      rw [uIcc_of_le hab.le] at hK
      have hle : x' ≤ ψ K := hxa.trans (hψ_mono.monotoneOn (left_mem_Icc.mpr hab.le) hK hK.1)
      rw [min_eq_left hle, hF_Q_sq K hK]
    rw [hcongr]
    have hle := abs_two_step_ibp_zero_boundary_le hV hcV hc0 hG_V hab.le hIcc_V ht0 hB0
      hG_bound hva'.1 hvb'.1 hva'.2.1 hvb'.2.1 hva'.2.2 hvb'.2.2 hM₀ hM₁ hM₂ hV₀ hV₁ hV₂
      hv_b contDiffOn_const hconst_b
    have hextra : 0 ≤ (t⁻¹) ^ 2 * (M₁ * V₀ ^ 2) * (8 * Real.pi * B) := by positivity
    linarith
  · push Not at hxa
    by_cases hbx : ψ b ≤ x'
    · have hcongr : ∫ K in a..b, min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q' =
          ∫ K in a..b, ψ K * deriv (fun q' ↦ deriv (fun q'' ↦ G t q'' K) q') Q' := by
        refine intervalIntegral.integral_congr fun K hK ↦ ?_
        rw [uIcc_of_le hab.le] at hK
        have hle : ψ K ≤ x' := (hψ_mono.monotoneOn hK (right_mem_Icc.mpr hab.le) hK.2).trans hbx
        rw [min_eq_right hle, hF_Q_sq K hK]
      rw [hcongr]
      have hle := abs_two_step_ibp_zero_boundary_le hV hcV hc0 hG_V hab.le hIcc_V ht0 hB0
        hG_bound hva'.1 hvb'.1 hva'.2.1 hvb'.2.1 hva'.2.2 hvb'.2.2 hM₀ hM₁ hM₂ hV₀ hV₁ hV₂
        hv_b hψ_cd_V hψ_b
      have hextra : 0 ≤ (t⁻¹) ^ 2 * (M₁ * V₀ ^ 2) * (8 * Real.pi * B) := by positivity
      linarith
    · push Not at hbx
      exact abs_inner_min_integral_split_le hV hcV hc0 hab hx' ht0 hB0 hIcc_U hIcc_V
        hM₀ hM₁ hM₂ hV₀ hV₁ hV₂ hv_b hF (fun _ ↦ rfl) hψ_cd_V hψ_cont hψ_mono hψ_b
        hG_V hG_bound hva' hvb' hF_Q_sq hxa hbx

/-- Abstract piecewise-smooth two-step integration by parts bulk integral decay estimate:
under a uniform lower bound $|c'(K)| \ge \delta > 0$ on $[a, b] \subset (0, \infty)$ and
smoothness/monotonicity/nonnegativity of $\varphi(q, K)$ for $q \in [0, \pi/2)$, there exists
$C_1 > 0$ depending only on $c, \varphi, a, b, \delta$ such that for all $x' > 0$,
$a < a' < b' < b$, $2\pi$-periodic $C^\infty$ functions $F$ supported in $K \in [a', b']$ with
$\sup_{\ell \le 2} |Y^\ell F| \le B$ on $[a, b]$, and $|t| \ge 1$,
$$\left|\int_{-\pi/2}^{\pi/2}\int_a^b
  \min\bigl(x', \varphi(|Q'|, K)\bigr)\,\partial_Q F(t, Q', K)\,dK\,dQ'\right|
  \le C_1 (1 + t^2)^{-1} B.$$ -/
theorem abs_integral_min_mul_deriv_Q_le_inv_sq
    {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c (Set.Ioi 0))
    {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Set.univ ×ˢ Set.Ioi 0))
    {a b δ : ℝ} (ha : 0 < a) (hab : a < b) (hδ0 : 0 < δ)
    (hδ : ∀ K ∈ Set.Icc a b, δ ≤ |deriv c K|)
    (hφ_nonneg : ∀ q ∈ Set.Icc 0 (Real.pi / 2), ∀ K ∈ Set.Icc a b, 0 ≤ φ q K)
    (hφ_mono : ∀ q ∈ Set.Ico 0 (Real.pi / 2), StrictMonoOn (φ q) (Set.Icc a b)) :
    ∃ C₁ > 0, ∀ {x' a' b' : ℝ}, 0 < x' → a < a' → a' < b' → b' < b →
      ∀ {F : ℝ → ℝ → ℝ → ℝ},
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
          (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) →
        (∀ t K, K ∈ Set.Ioi 0 → Function.Periodic (fun Q ↦ F t Q K) (2 * Real.pi)) →
        (∀ t Q K, K ∈ Set.Ioi 0 → K ∉ Set.Icc a' b' → F t Q K = 0) →
        ∀ {B : ℝ}, 0 ≤ B →
          (∀ ℓ ≤ 2, ∀ t Q K, K ∈ Set.Icc a b →
            |((commutingField (deriv c))^[ℓ] F) t Q K| ≤ B) →
          ∀ {t : ℝ}, 1 ≤ |t| →
            |∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
              ∫ K in a..b, min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q'| ≤
              C₁ * (1 + t ^ 2)⁻¹ * B := by
  let U : Set ℝ := Set.Ioi (0 : ℝ)
  let V : Set ℝ := U ∩ {K : ℝ | deriv c K ≠ 0}
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro K hK
    have hc_cont : ContinuousOn (deriv c) U := hc.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
    have hc_at : ContinuousAt (deriv c) K := hc_cont.continuousAt (isOpen_Ioi.mem_nhds hK.1)
    have hne : (deriv c) ⁻¹' ({0}ᶜ) ∈ 𝓝 K :=
      hc_at.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hK.2)
    exact Filter.inter_mem (isOpen_Ioi.mem_nhds hK.1) hne
  have hcV : ContDiffOn ℝ ∞ c V := hc.mono inter_subset_left
  have hc0 : ∀ K ∈ V, deriv c K ≠ 0 := fun _ hK ↦ hK.2
  have hIcc_U : Icc a b ⊆ U := fun K hK ↦ lt_of_lt_of_le ha hK.1
  have hIcc_V : Icc a b ⊆ V := fun K hK ↦ ⟨hIcc_U hK, by
    intro heq
    have hle := hδ K hK
    rw [heq, abs_zero] at hle
    linarith⟩
  obtain ⟨M₀, hM₀, M₁, hM₁, M₂, hM₂, hφ_b⟩ := phi_derivative_bounds hφ ha
  have hv_cd : ContDiffOn ℝ ∞ (fun k ↦ (deriv c k)⁻¹) V :=
    (hcV.deriv_of_isOpen hV_open le_rfl).inv hc0
  have hdv_cd : ContDiffOn ℝ ∞ (deriv fun k ↦ (deriv c k)⁻¹) V :=
    hv_cd.deriv_of_isOpen hV_open le_rfl
  have hd2v_cd : ContDiffOn ℝ ∞ (deriv fun k ↦ deriv (fun r ↦ (deriv c r)⁻¹) k) V :=
    hdv_cd.deriv_of_isOpen hV_open le_rfl
  obtain ⟨V₀, hV₀, hv₀⟩ := bound_continuousOn_Icc (hv_cd.continuousOn.mono hIcc_V)
  obtain ⟨V₁, hV₁, hv₁⟩ := bound_continuousOn_Icc (hdv_cd.continuousOn.mono hIcc_V)
  obtain ⟨V₂, hV₂, hv₂⟩ := bound_continuousOn_Icc (hd2v_cd.continuousOn.mono hIcc_V)
  have hv_b : ∀ K ∈ Icc a b,
      |(deriv c K)⁻¹| ≤ V₀ ∧
      |deriv (fun k ↦ (deriv c k)⁻¹) K| ≤ V₁ ∧
      |deriv (fun k ↦ deriv (fun r ↦ (deriv c r)⁻¹) k) K| ≤ V₂ :=
    fun K hK ↦ ⟨hv₀ K hK, hv₁ K hK, hv₂ K hK⟩
  let K_coeff : ℝ :=
    M₀ * V₀ ^ 2 + (2 * M₁ * V₀ ^ 2 + 3 * M₀ * V₀ * V₁) +
      (M₂ * V₀ ^ 2 + 3 * M₁ * V₀ * V₁ + M₀ * V₀ * V₂ + M₀ * V₁ ^ 2)
  let C₁ : ℝ := 16 * Real.pi ^ 2 * (M₁ * V₀ ^ 2 + (b - a) * K_coeff) + 1
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, fun {x' a' b'} hx' haa' ha'b' hb'b {F} hF hper hsupp {B} hB0 hB {t} ht ↦ ?_⟩
  have hinner : ∀ Q' ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      |∫ K in a..b, min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q'| ≤
        (t⁻¹) ^ 2 * (M₁ * V₀ ^ 2 + (b - a) * K_coeff) * (8 * Real.pi * B) :=
    fun Q' hQ' ↦ abs_inner_min_integral_le hV_open hc hcV hc0 hφ ha haa' ha'b' hb'b hx' hB0
      ht hIcc_U hIcc_V inter_subset_left hM₀ hM₁ hM₂ hV₀ hV₁ hV₂ hφ_b hv_b hφ_nonneg hφ_mono
      hQ' hF hper hsupp hB
  have hae : ∀ᵐ Q' : ℝ, Q' ∈ Ι (-Real.pi / 2) (Real.pi / 2) →
      ‖∫ K in a..b, min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q'‖ ≤
        (t⁻¹) ^ 2 * (M₁ * V₀ ^ 2 + (b - a) * K_coeff) * (8 * Real.pi * B) := by
    have hne : ∀ᵐ Q' : ℝ, Q' ≠ Real.pi / 2 := ae_iff.mpr (by simp)
    filter_upwards [hne] with Q' hQ'ne hQ'mem
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hQ'mem
    have hQ'oo : Q' ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨hQ'mem.1, lt_of_le_of_ne hQ'mem.2 hQ'ne⟩
    simpa [Real.norm_eq_abs] using hinner Q' hQ'oo
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
  have hlen : |Real.pi / 2 - (-Real.pi / 2)| = Real.pi := by
    rw [show Real.pi / 2 - (-Real.pi / 2) = Real.pi by ring, abs_of_pos Real.pi_pos]
  rw [Real.norm_eq_abs, hlen] at hint
  have hinv_t : (t⁻¹) ^ 2 ≤ 2 * (1 + t ^ 2)⁻¹ := by
    have h1t : 1 ≤ t ^ 2 := by
      rw [← sq_abs t]
      nlinarith [ht]
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    linarith
  have hconst_nonneg : 0 ≤ M₁ * V₀ ^ 2 + (b - a) * K_coeff := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
    positivity
  have hC₁_ge : 16 * Real.pi ^ 2 * (M₁ * V₀ ^ 2 + (b - a) * K_coeff) ≤ C₁ := by
    simp only [C₁]
    linarith
  calc |∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
        ∫ K in a..b, min x' (φ |Q'| K) * deriv (fun q ↦ F t q K) Q'|
      ≤ (t⁻¹) ^ 2 * (M₁ * V₀ ^ 2 + (b - a) * K_coeff) * (8 * Real.pi * B) * Real.pi := hint
    _ ≤ (2 * (1 + t ^ 2)⁻¹) * (M₁ * V₀ ^ 2 + (b - a) * K_coeff) * (8 * Real.pi * B) * Real.pi := by
        gcongr
    _ = (16 * Real.pi ^ 2 * (M₁ * V₀ ^ 2 + (b - a) * K_coeff)) * (1 + t ^ 2)⁻¹ * B := by ring
    _ ≤ C₁ * (1 + t ^ 2)⁻¹ * B := by gcongr

end Papers.arxiv_2109_12402
