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
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Transport Operator, Commuting Vector Field, and Origin-Integral Decay

This module formalizes the transport operator $\partial_t - c(K)\partial_Q$ in action-angle
coordinates, its commutation with the vector field $Y = t c'(K)\partial_Q - \partial_K$,
invariance along characteristics $t \mapsto (t, Q + c(K)t, K)$, and the abstract $(Q, K)$
origin-integral $O(\langle t \rangle^{-2})$ decay estimate from Sanchit Chaturvedi and
Jonathan Luk, *Phase mixing for solutions to 1D transport equation in a confining potential*
(`arXiv:2109.12402v2`).

## Main definitions

* `Papers.arxiv_2109_12402.transportOp`: the action-angle transport operator
  $(\partial_t - c(K)\partial_Q) F(t, Q, K)$.

## Main declarations

* `Papers.arxiv_2109_12402.transportOp_def`, `Papers.arxiv_2109_12402.transportOp_apply`,
  `Papers.arxiv_2109_12402.contDiffOn_transportOp`,
  `Papers.arxiv_2109_12402.periodic_transportOp`,
  `Papers.arxiv_2109_12402.transportOp_congr_of_mem`: basic API, smoothness, periodicity, and
  congruence for `transportOp`.
* `Papers.arxiv_2109_12402.transportOp_commutingField_comm`,
  `Papers.arxiv_2109_12402.transportOp_commutingField_iterate_eq_zero`: commutation of
  `transportOp c`
  with `commutingField (deriv c)` and preservation of transport solutions under $Y^\ell$
  (Lemma 4.1).
* `Papers.arxiv_2109_12402.eq_at_zero_of_transportOp_eq_zero`,
  `Papers.arxiv_2109_12402.commutingField_iterate_eval_zero`,
  `Papers.arxiv_2109_12402.abs_commutingField_iterate_eq_at_zero`: characteristic invariance along
  $t \mapsto Q + c(K)t$ and exact reduction of $|Y^\ell F(t, Q, K)|$ to $t = 0$
  (Lemma 4.2).
* `Papers.arxiv_2109_12402.abs_integral_pi_div_two_sub_le_inv_sq`: abstract $O((1 + t^2)^{-1})$
decay
  estimate for $\left|\int_a^b (F(t, \pi/2, K) - F(t, -\pi/2, K))\,dK\right|$ using
  periodicity, Poincaré's inequality (Eq. (5.2)), and step-by-step
  integration by parts (Proposition 5.3).

## Source correspondence

* `Glassey.VP.210924.tex`:
  - Section 4, Lemma 4.1 (lines 450–453):
    `transportOp_commutingField_comm`, `transportOp_commutingField_iterate_eq_zero`.
  - Section 4, Lemma 4.2 (lines 456–464):
    `eq_at_zero_of_transportOp_eq_zero`, `commutingField_iterate_eval_zero`,
    `abs_commutingField_iterate_eq_at_zero`.
  - Section 5, Proposition 5.3 (Eq. (5.2), lines 556–591): `abs_integral_pi_div_two_sub_le_inv_sq`.

## Formalization Notes

* `Glassey.VP.210924.tex` (line 584, proof of
  Proposition 5.3): the identity displayed on line 584 writes
  $$\partial_Q^2 \bar{f} = \frac{1}{|c'(K)|^2 t^2} \bigl(Y^2 \bar{f} + 2\partial_K Y \bar{f} +
    \partial_K^2 \bar{f}\bigr),$$
  omitting the commutator contribution $[\partial_K, Y]\bar{f} = t c''(K)\partial_Q \bar{f}$
  (equivalently $Y\partial_K + \partial_K Y = 2\partial_K Y - t c''(K)\partial_Q$, which adds
  $-\frac{c''(K)}{c'(K)}(Y\bar{f} + \partial_K \bar{f})$ inside the parentheses). The bound
  stated on line 585 still holds and is formalized here via step-by-step integration by parts
  using $\partial_Q^2 F = (t c'(K))^{-1}(\partial_Q (Y F) + \partial_K (\partial_Q F))$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2109_12402

/-! ### 1. Transport Operator -/

/-- The action-angle linear transport operator
$(\partial_t - c(K)\partial_Q) F(t, Q, K)$. -/
def transportOp (c : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) (t Q K : ℝ) : ℝ :=
  deriv (fun s ↦ F s Q K) t - c K * deriv (fun q ↦ F t q K) Q

/-- Defining formula for `transportOp`. -/
theorem transportOp_def (c : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) :
    transportOp c F =
      fun t Q K ↦ deriv (fun s ↦ F s Q K) t - c K * deriv (fun q ↦ F t q K) Q :=
  rfl

/-- Pointwise evaluation of `transportOp`. -/
@[simp, grind =]
theorem transportOp_apply (c : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) (t Q K : ℝ) :
    transportOp c F t Q K =
      deriv (fun s ↦ F s Q K) t - c K * deriv (fun q ↦ F t q K) Q :=
  rfl

private theorem deriv_dir_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hF : ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ)))
    {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {x₀ : ℝ}
    (hγ : HasDerivAt γ v x₀) (hγx : γ x₀ = p) :
    deriv (fun r ↦ F (γ r).1 (γ r).2.1 (γ r).2.2) x₀ =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p v := by
  have hS : IsOpen (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod hU)
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p :=
    ((hF.of_le hn).differentiableOn one_ne_zero p hp).differentiableAt (hS.mem_nhds hp)
  rw [← hγx] at hd
  exact (hd.hasFDerivAt.comp_hasDerivAt x₀ hγ).deriv.trans (by rw [hγx])

private theorem deriv_t_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hF : ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ))) :
    deriv (fun s ↦ F s p.2.1 p.2.2) p.1 =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p (1, 0, 0) :=
  deriv_dir_eq_fderiv hU hn hF hp
    ((hasDerivAt_id p.1).prodMk
      ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))) rfl

private theorem deriv_Q_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hF : ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ))) :
    deriv (fun q ↦ F p.1 q p.2.2) p.2.1 =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p (0, 1, 0) :=
  deriv_dir_eq_fderiv hU hn hF hp
    ((hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))) rfl

private theorem contDiffOn_deriv_t {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F s p.2.1 p.2.2) p.1)
      (univ ×ˢ univ ×ˢ U) := by
  have hS : IsOpen (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod hU)
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2))
      (univ ×ˢ univ ×ˢ U) :=
    hF.fderiv_of_isOpen hS le_rfl
  exact (hDf.clm_apply contDiffOn_const).congr fun p hp ↦ deriv_t_eq_fderiv hU (by simp) hF hp

private theorem contDiffOn_deriv_Q {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ deriv (fun q ↦ F p.1 q p.2.2) p.2.1)
      (univ ×ˢ univ ×ˢ U) := by
  have hS : IsOpen (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod hU)
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2))
      (univ ×ˢ univ ×ˢ U) :=
    hF.fderiv_of_isOpen hS le_rfl
  exact (hDf.clm_apply contDiffOn_const).congr fun p hp ↦ deriv_Q_eq_fderiv hU (by simp) hF hp

/-- `transportOp c` preserves $C^\infty$ smoothness on `univ ×ˢ univ ×ˢ U` when `c` is $C^\infty$ on
open `U`. -/
theorem contDiffOn_transportOp {c : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ transportOp c F p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ U) := by
  have ht := contDiffOn_deriv_t hU hF
  have hQ := contDiffOn_deriv_Q hU hF
  have hc' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ c p.2.2) (univ ×ˢ univ ×ˢ U) :=
    hc.comp (contDiff_snd.snd).contDiffOn fun _ hp ↦ hp.2.2
  exact (ht.sub (hc'.mul hQ)).congr fun _ _ ↦ rfl

/-- `transportOp c` preserves $2\pi$-periodicity in $Q$ for each $K \in U$. -/
theorem periodic_transportOp {c : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hper : ∀ t K, K ∈ U → Function.Periodic (fun Q ↦ F t Q K) (2 * Real.pi))
    {t K : ℝ} (hK : K ∈ U) :
    Function.Periodic (fun Q ↦ transportOp c F t Q K) (2 * Real.pi) := by
  intro Q
  simp only [transportOp_apply]
  have ht : (fun s ↦ F s (Q + 2 * Real.pi) K) = fun s ↦ F s Q K := by
    ext s
    exact hper s K hK Q
  have hQ : deriv (fun q ↦ F t q K) (Q + 2 * Real.pi) = deriv (fun q ↦ F t q K) Q :=
    (hper t K hK).deriv Q
  rw [ht, hQ]

/-- Congruence of `transportOp c` for functions agreeing on `univ ×ˢ univ ×ˢ U`. -/
theorem transportOp_congr_of_mem {c : ℝ → ℝ} {F₁ F₂ : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (heq : ∀ t Q K, K ∈ U → F₁ t Q K = F₂ t Q K) {t Q K : ℝ} (hK : K ∈ U) :
    transportOp c F₁ t Q K = transportOp c F₂ t Q K := by
  have ht : (fun s ↦ F₁ s Q K) = fun s ↦ F₂ s Q K := funext fun s ↦ heq s Q K hK
  have hQ : (fun q ↦ F₁ t q K) = fun q ↦ F₂ t q K := funext fun q ↦ heq t q K hK
  simp only [transportOp_apply, ht, hQ]

/-! ### 2. Commutation with Y and Characteristic Invariance -/

private theorem contDiffAt_slice₂ {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {n : ℕ∞}
    (hF : ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {φ : ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : ContDiff ℝ ∞ φ) {z : ℝ × ℝ}
    (hz : φ z ∈ (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ))) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ F (φ p).1 (φ p).2.1 (φ p).2.2) z := by
  have hS : IsOpen (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod hU)
  exact (hF.contDiffAt (hS.mem_nhds hz)).comp z
    (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

/-- The transport operator $\partial_t - c(K)\partial_Q$ commutes with
$Y = t c'(K)\partial_Q - \partial_K$ on $C^2$ functions when $c$ is $C^1$ on an open set `U`. -/
theorem transportOp_commutingField_comm {c : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hc : ContDiffOn ℝ 1 c U)
    (hF : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {t Q K : ℝ} (hK : K ∈ U) :
    transportOp c (commutingField (deriv c) F) t Q K =
      commutingField (deriv c) (transportOp c F) t Q K := by
  have htQ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2 K) (t, Q) :=
    contDiffAt_slice₂ hU hF
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)) ⟨mem_univ _, mem_univ _, hK⟩
  have hQt : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.2 p.1 K) (Q, t) :=
    contDiffAt_slice₂ hU hF
      (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)) ⟨mem_univ _, mem_univ _, hK⟩
  have htK : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 Q p.2) (t, K) :=
    contDiffAt_slice₂ hU hF
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)) ⟨mem_univ _, mem_univ _, hK⟩
  have hKt : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.2 Q p.1) (K, t) :=
    contDiffAt_slice₂ hU hF
      (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst)) ⟨mem_univ _, mem_univ _, hK⟩
  have hQK : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F t p.1 p.2) (Q, K) :=
    contDiffAt_slice₂ hU hF
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)) ⟨mem_univ _, mem_univ _, hK⟩
  have hKQ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F t p.2 p.1) (K, Q) :=
    contDiffAt_slice₂ hU hF
      (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst)) ⟨mem_univ _, mem_univ _, hK⟩
  have hQQ : DifferentiableAt ℝ (fun q ↦ deriv (fun q' ↦ F t q' K) q) Q := by
    have h1 : ContDiffAt ℝ 2 (fun q ↦ F t q K) Q :=
      hQK.comp Q (contDiffAt_id.prodMk contDiffAt_const)
    exact (h1.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hc_diff : DifferentiableAt ℝ c K :=
    (hc.contDiffAt (hU.mem_nhds hK)).differentiableAt one_ne_zero
  have hd_t_Q : HasDerivAt (fun s ↦ s * deriv c K * deriv (fun q ↦ F s q K) Q)
      (deriv c K * deriv (fun q ↦ F t q K) Q +
        t * deriv c K * deriv (fun s ↦ deriv (fun q ↦ F s q K) Q) t) t := by
    have h1 : HasDerivAt (fun s ↦ s * deriv c K) (deriv c K) t := by
      simpa using (hasDerivAt_id t).mul_const (deriv c K)
    have hmul := h1.mul htQ.differentiableAt_deriv_snd.hasDerivAt
    change HasDerivAt (fun s ↦ s * deriv c K * deriv (fun q ↦ F s q K) Q) _ t at hmul
    simpa only [mul_assoc] using hmul
  have hd_t_K : HasDerivAt (fun s ↦ deriv (fun k ↦ F s Q k) K)
      (deriv (fun s ↦ deriv (fun k ↦ F s Q k) K) t) t :=
    htK.differentiableAt_deriv_snd.hasDerivAt
  have hd_Q_Q : HasDerivAt (fun q ↦ t * deriv c K * deriv (fun q' ↦ F t q' K) q)
      (t * deriv c K * deriv (fun q ↦ deriv (fun q' ↦ F t q' K) q) Q) Q :=
    hQQ.hasDerivAt.const_mul (t * deriv c K)
  have hd_Q_K : HasDerivAt (fun q ↦ deriv (fun k ↦ F t q k) K)
      (deriv (fun q ↦ deriv (fun k ↦ F t q k) K) Q) Q :=
    hQK.differentiableAt_deriv_snd.hasDerivAt
  have hd_Q_t : HasDerivAt (fun q ↦ deriv (fun s ↦ F s q K) t)
      (deriv (fun q ↦ deriv (fun s ↦ F s q K) t) Q) Q :=
    hQt.differentiableAt_deriv_snd.hasDerivAt
  have hd_K_t : HasDerivAt (fun k ↦ deriv (fun s ↦ F s Q k) t)
      (deriv (fun k ↦ deriv (fun s ↦ F s Q k) t) K) K :=
    hKt.differentiableAt_deriv_snd.hasDerivAt
  have hd_K_cQ : HasDerivAt (fun k ↦ c k * deriv (fun q ↦ F t q k) Q)
      (deriv c K * deriv (fun q ↦ F t q K) Q +
        c K * deriv (fun k ↦ deriv (fun q ↦ F t q k) Q) K) K :=
    hc_diff.hasDerivAt.mul hKQ.differentiableAt_deriv_snd.hasDerivAt
  have hcomm_tQ : deriv (fun s ↦ deriv (fun q ↦ F s q K) Q) t =
      deriv (fun q ↦ deriv (fun s ↦ F s q K) t) Q :=
    deriv_deriv_comm (𝕜 := ℝ) (by simpa using htQ)
  have hcomm_tK : deriv (fun s ↦ deriv (fun k ↦ F s Q k) K) t =
      deriv (fun k ↦ deriv (fun s ↦ F s Q k) t) K :=
    deriv_deriv_comm (𝕜 := ℝ) (by simpa using htK)
  have hcomm_QK : deriv (fun q ↦ deriv (fun k ↦ F t q k) K) Q =
      deriv (fun k ↦ deriv (fun q ↦ F t q k) Q) K :=
    deriv_deriv_comm (𝕜 := ℝ) (by simpa using hQK)
  have hd_lhs1 : deriv (fun s ↦ s * deriv c K * deriv (fun q ↦ F s q K) Q -
      deriv (fun k ↦ F s Q k) K) t = _ := (hd_t_Q.sub hd_t_K).deriv
  have hd_lhs2 : deriv (fun q ↦ t * deriv c K * deriv (fun q' ↦ F t q' K) q -
      deriv (fun k ↦ F t q k) K) Q = _ := (hd_Q_Q.sub hd_Q_K).deriv
  have hd_rhs1 : deriv (fun q ↦ deriv (fun s ↦ F s q K) t -
      c K * deriv (fun q' ↦ F t q' K) q) Q = _ :=
    (hd_Q_t.sub (hQQ.hasDerivAt.const_mul (c K))).deriv
  have hd_rhs2 : deriv (fun k ↦ deriv (fun s ↦ F s Q k) t -
      c k * deriv (fun q ↦ F t q k) Q) K = _ := (hd_K_t.sub hd_K_cQ).deriv
  simp only [transportOp_apply, commutingField_apply]
  rw [hd_lhs1, hd_lhs2, hd_rhs1, hd_rhs2, hcomm_tQ, hcomm_tK, hcomm_QK]
  ring

/-- Every iterate $Y^\ell F$ ($\ell \in \mathbb{N}$) of a smooth solution to `transportOp c F = 0`
on `univ ×ˢ univ ×ˢ U` also satisfies `transportOp c (Y^ℓ F) = 0`. -/
theorem transportOp_commutingField_iterate_eq_zero {c : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    (htrans : ∀ t Q K, K ∈ U → transportOp c F t Q K = 0) (ℓ : ℕ) {t Q K : ℝ} (hK : K ∈ U) :
    transportOp c ((commutingField (deriv c))^[ℓ] F) t Q K = 0 := by
  induction ℓ generalizing t Q K with
  | zero => exact htrans t Q K hK
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply']
    have hdc : ContDiffOn ℝ ∞ (deriv c) U := hc.deriv_of_isOpen hU le_rfl
    have hFl : ContDiffOn ℝ 2
        (fun p : ℝ × ℝ × ℝ ↦ (commutingField (deriv c))^[ℓ] F p.1 p.2.1 p.2.2)
        (univ ×ˢ univ ×ˢ U) :=
      (contDiffOn_commutingField_iterate hU hF hdc ℓ).of_le (by simp)
    rw [transportOp_commutingField_comm hU (hc.of_le (by simp)) hFl hK, commutingField_apply]
    have hq_zero : (fun q ↦ transportOp c ((commutingField (deriv c))^[ℓ] F) t q K) =
        fun _ ↦ 0 :=
      funext fun q ↦ ih hK
    have hk_ev : (fun k ↦ transportOp c ((commutingField (deriv c))^[ℓ] F) t Q k) =ᶠ[𝓝 K]
        fun _ ↦ 0 := by
      filter_upwards [hU.mem_nhds hK] with k hk
      exact ih hk
    rw [hq_zero, hk_ev.deriv_eq]
    simp

/-- A $C^1$ solution of `transportOp c F = 0` on `univ ×ˢ univ ×ˢ U` is constant along
characteristics $s \mapsto (s, Q + c(K)(t - s), K)$, giving $F(t, Q, K) = F(0, Q + c(K)t, K)$. -/
theorem eq_at_zero_of_transportOp_eq_zero {c : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    (htrans : ∀ s q K, K ∈ U → transportOp c F s q K = 0)
    {t Q K : ℝ} (hK : K ∈ U) :
    F t Q K = F 0 (Q + c K * t) K := by
  let γ : ℝ → ℝ := fun s ↦ F s (Q + c K * (t - s)) K
  have hS : IsOpen (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod hU)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ 0 s := by
    intro s
    let q : ℝ := Q + c K * (t - s)
    let p : ℝ × ℝ × ℝ := (s, q, K)
    have hp : p ∈ (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ)) := ⟨mem_univ _, mem_univ _, hK⟩
    have hd : DifferentiableAt ℝ (fun u : ℝ × ℝ × ℝ ↦ F u.1 u.2.1 u.2.2) p :=
      (hF.differentiableOn one_ne_zero p hp).differentiableAt (hS.mem_nhds hp)
    have hq_path : HasDerivAt (fun r ↦ Q + c K * (t - r)) (-c K) s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (c K) |>.const_add Q
    have hpath : HasDerivAt (fun r ↦ (r, Q + c K * (t - r), K)) (1, -c K, 0) s :=
      (hasDerivAt_id s).prodMk (hq_path.prodMk (hasDerivAt_const s K))
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt s hpath
    have hv : ((1 : ℝ), -c K, (0 : ℝ)) =
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (-c K) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    have h0 : fderiv ℝ (fun u : ℝ × ℝ × ℝ ↦ F u.1 u.2.1 u.2.2) p (1, -c K, 0) = 0 := by
      rw [hv, map_add, map_smul, smul_eq_mul,
        ← deriv_t_eq_fderiv hU le_rfl hF hp, ← deriv_Q_eq_fderiv hU le_rfl hF hp]
      simpa [transportOp_apply, sub_eq_add_neg] using htrans s q K hK
    exact hcomp.congr_deriv h0
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hγ_deriv s).differentiableAt)
    (fun s ↦ (hγ_deriv s).deriv) t 0
  simpa [γ] using hconst

/-- Evaluating the $\ell$-th iterate of `commutingField dc` at $t = 0$ reduces to
$(-1)^\ell \partial_K^\ell F(0, Q, K)$. -/
theorem commutingField_iterate_eval_zero (dc : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) (Q K : ℝ) (ℓ : ℕ) :
    ((commutingField dc)^[ℓ] F) 0 Q K =
      (-1 : ℝ) ^ ℓ * iteratedDeriv ℓ (fun k ↦ F 0 Q k) K := by
  induction ℓ generalizing K with
  | zero => simp
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', commutingField_apply, zero_mul, zero_mul, zero_sub]
    have hfun : (fun k ↦ ((commutingField dc)^[ℓ] F) 0 Q k) =
        fun k ↦ (-1 : ℝ) ^ ℓ * iteratedDeriv ℓ (fun r ↦ F 0 Q r) k :=
      funext ih
    rw [hfun, deriv_const_mul_field, ← iteratedDeriv_succ, pow_succ]
    ring

/-- For a $C^\infty$ solution of `transportOp c F = 0` on `univ ×ˢ univ ×ˢ U`,
$|(Y^\ell F)(t, Q, K)| = |\partial_K^\ell F(0, Q + c(K)t, K)|$. -/
theorem abs_commutingField_iterate_eq_at_zero {c : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    (htrans : ∀ t Q K, K ∈ U → transportOp c F t Q K = 0)
    (ℓ : ℕ) {t Q K : ℝ} (hK : K ∈ U) :
    |((commutingField (deriv c))^[ℓ] F) t Q K| =
      |iteratedDeriv ℓ (fun k ↦ F 0 (Q + c K * t) k) K| := by
  have hdc : ContDiffOn ℝ ∞ (deriv c) U := hc.deriv_of_isOpen hU le_rfl
  have hFl : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ × ℝ ↦ (commutingField (deriv c))^[ℓ] F p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ U) :=
    (contDiffOn_commutingField_iterate hU hF hdc ℓ).of_le (by simp)
  have htr : ∀ s q k, k ∈ U →
      transportOp c ((commutingField (deriv c))^[ℓ] F) s q k = 0 :=
    fun s q k hk ↦ transportOp_commutingField_iterate_eq_zero hU hc hF htrans ℓ hk
  rw [eq_at_zero_of_transportOp_eq_zero hU hFl htr hK,
    commutingField_iterate_eval_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-! ### 3. Abstract (Q, K) Origin-Integral Decay -/

private theorem sq_intervalIntegral_le {g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hg : Continuous g) :
    (∫ x in u..v, g x) ^ 2 ≤ (v - u) * ∫ x in u..v, g x ^ 2 := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  let I : ℝ := ∫ x in u..v, g x
  let m : ℝ := (v - u)⁻¹ * I
  have hnonneg : 0 ≤ ∫ x in u..v, (g x - m) ^ 2 :=
    intervalIntegral.integral_nonneg huv fun _ _ ↦ sq_nonneg _
  have hexp : (fun x ↦ (g x - m) ^ 2) = fun x ↦ g x ^ 2 + (-2 * m * g x + m ^ 2) := by
    ext x
    ring
  have hi1 : IntervalIntegrable (fun x ↦ g x ^ 2) volume u v :=
    (hg.pow 2).intervalIntegrable u v
  have hi2 : IntervalIntegrable (fun x ↦ -2 * m * g x) volume u v :=
    (hg.const_mul _).intervalIntegrable u v
  have hi3 : IntervalIntegrable (fun _ : ℝ ↦ m ^ 2) volume u v := intervalIntegrable_const
  rw [hexp, intervalIntegral.integral_add hi1 (hi2.add hi3),
    intervalIntegral.integral_add hi2 hi3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  have hvu : v - u ≠ 0 := (sub_pos.mpr hlt).ne'
  have halg : 0 ≤ (∫ x in u..v, g x ^ 2) - (v - u)⁻¹ * I ^ 2 := by
    have heq : -2 * m * I + (v - u) * m ^ 2 = -(v - u)⁻¹ * I ^ 2 := by
      simp only [m]
      field_simp
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left halg (sub_pos.mpr hlt).le
  rw [mul_zero, mul_sub, ← mul_assoc, mul_inv_cancel₀ hvu, one_mul] at hmul
  linarith

private theorem deriv_intervalIntegral_Q {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {a b : ℝ} (hab_sub : Icc a b ⊆ U) (hab : a ≤ b) (t Q : ℝ) :
    deriv (fun q ↦ ∫ K in a..b, F t q K) Q =
      ∫ K in a..b, deriv (fun q ↦ F t q K) Q := by
  let G : ℝ × ℝ → ℝ := fun p ↦ F t p.1 p.2
  have hG : ContDiffOn ℝ 1 G (univ ×ˢ U) :=
    (hF.of_le (by simp)).comp
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
      fun p hp ↦ ⟨mem_univ _, mem_univ _, hp.2⟩
  have hsub : ({Q} : Set ℝ) ×ˢ [[a, b]] ⊆ univ ×ˢ U := by
    intro p hp
    rw [uIcc_of_le hab] at hp
    exact ⟨mem_univ _, hab_sub hp.2⟩
  have hd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (isOpen_univ.prod hU) hG hsub).2
  rw [hd.deriv]
  refine intervalIntegral.integral_congr fun K hK ↦ ?_
  rw [uIcc_of_le hab] at hK
  have hGp : DifferentiableAt ℝ G (Q, K) :=
    (hG.differentiableOn one_ne_zero (Q, K) ⟨mem_univ _, hab_sub hK⟩).differentiableAt
      ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hab_sub hK⟩)
  exact ((hGp.hasFDerivAt.comp_hasDerivAt Q
    ((hasDerivAt_id Q).prodMk (hasDerivAt_const Q K))).deriv).symm

private theorem contDiff_intervalIntegral_Q {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {a b : ℝ} (hab_sub : Icc a b ⊆ U) (hab : a ≤ b) (t : ℝ) :
    ContDiff ℝ ∞ (fun Q ↦ ∫ K in a..b, F t Q K) := by
  have hG : ContDiffOn ℝ ∞ (Function.uncurry fun Q K ↦ F t Q K) (univ ×ˢ [[a, b]]) :=
    hF.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
      fun p hp ↦ ⟨mem_univ _, mem_univ _, hab_sub (uIcc_of_le hab ▸ hp.2)⟩
  exact contDiffOn_univ.mp (hG.parametric_intervalIntegral isOpen_univ)

private theorem commutingField_deriv_Q {dc : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {t Q K : ℝ} (hK : K ∈ U) :
    commutingField dc (fun s q k ↦ deriv (fun q' ↦ F s q' k) q) t Q K =
      deriv (fun q ↦ commutingField dc F t q K) Q := by
  have hQK : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F t p.1 p.2) (Q, K) :=
    contDiffAt_slice₂ hU hF
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)) ⟨mem_univ _, mem_univ _, hK⟩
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

private theorem ibp_step {c : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hc : ContDiffOn ℝ ∞ c V) (hc0 : ∀ K ∈ V, deriv c K ≠ 0)
    {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V))
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w V)
    {a b : ℝ} (hab : a ≤ b) (hab_sub : Icc a b ⊆ V)
    {t Q : ℝ} (ht : t ≠ 0) (ha0 : G t Q a = 0) (hb0 : G t Q b = 0) :
    ∫ K in a..b, w K * deriv (fun q ↦ G t q K) Q =
      t⁻¹ * ∫ K in a..b, ((w K * (deriv c K)⁻¹) * commutingField (deriv c) G t Q K -
        deriv (fun k ↦ w k * (deriv c k)⁻¹) K * G t Q K) := by
  let ψ : ℝ → ℝ := fun k ↦ w k * (deriv c k)⁻¹
  have hc' : ContDiffOn ℝ ∞ (deriv c) V := hc.deriv_of_isOpen hV le_rfl
  have hψ : ContDiffOn ℝ ∞ ψ V := hw.mul (hc'.inv hc0)
  have hg : ContDiffOn ℝ ∞ (fun k ↦ G t Q k) V :=
    hG.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun _ hk ↦ ⟨mem_univ _, mem_univ _, hk⟩
  obtain ⟨hψ_d, hψ'_c⟩ := contDiffOn_deriv_of_open_slice hV hψ
  obtain ⟨hg_d, hg'_c⟩ := contDiffOn_deriv_of_open_slice hV hg
  have hIcc : [[a, b]] ⊆ V := by rwa [uIcc_of_le hab]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun K hK ↦ hψ_d K (hIcc hK)) (fun K hK ↦ hg_d K (hIcc hK))
    (hψ'_c.mono hIcc).intervalIntegrable (hg'_c.mono hIcc).intervalIntegrable
  rw [ha0, hb0, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hYG : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦ commutingField (deriv c) G p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V) :=
    contDiffOn_commutingField hV hG hc'
  have hYG_c : ContinuousOn (fun K ↦ commutingField (deriv c) G t Q K) V :=
    hYG.continuousOn.comp
      (Continuous.continuousOn (f := fun k : ℝ ↦ (t, Q, k)) (by fun_prop))
      fun _ hk ↦ ⟨mem_univ _, mem_univ _, hk⟩
  have hi1 : IntervalIntegrable (fun K ↦ ψ K * commutingField (deriv c) G t Q K) volume a b :=
    ((hψ.continuousOn.mul hYG_c).mono hIcc).intervalIntegrable
  have hi2 : IntervalIntegrable (fun K ↦ ψ K * deriv (fun k ↦ G t Q k) K) volume a b :=
    ((hψ.continuousOn.mul hg'_c).mono hIcc).intervalIntegrable
  have hi3 : IntervalIntegrable (fun K ↦ deriv ψ K * G t Q K) volume a b :=
    ((hψ'_c.mul hg.continuousOn).mono hIcc).intervalIntegrable
  have hcongr : ∫ K in a..b, w K * deriv (fun q ↦ G t q K) Q =
      ∫ K in a..b, t⁻¹ * (ψ K * commutingField (deriv c) G t Q K +
        ψ K * deriv (fun k ↦ G t Q k) K) := by
    refine intervalIntegral.integral_congr fun K hK ↦ ?_
    have hKV : K ∈ V := hIcc hK
    have hck : deriv c K ≠ 0 := hc0 K hKV
    simp only [ψ, commutingField_apply]
    field_simp
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, hibp,
    ← sub_eq_add_neg, ← intervalIntegral.integral_sub hi1 hi3]

private theorem ibp_second_Q_deriv {c : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hc : ContDiffOn ℝ ∞ c V) (hc0 : ∀ K ∈ V, deriv c K ≠ 0)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V))
    {a b : ℝ} (hab : a ≤ b) (hab_sub : Icc a b ⊆ V) {t Q : ℝ} (ht : t ≠ 0)
    (haF : F t Q a = 0) (hbF : F t Q b = 0)
    (haFQ : deriv (fun q ↦ F t q a) Q = 0) (hbFQ : deriv (fun q ↦ F t q b) Q = 0)
    (haYF : commutingField (deriv c) F t Q a = 0)
    (hbYF : commutingField (deriv c) F t Q b = 0) :
    let v : ℝ → ℝ := fun k ↦ (deriv c k)⁻¹
    let α₂ : ℝ → ℝ := fun k ↦ v k * v k
    let α₁ : ℝ → ℝ := fun k ↦ -deriv (fun r ↦ v r * v r) k + (-deriv v k) * v k
    let α₀ : ℝ → ℝ := fun k ↦ -deriv (fun r ↦ (-deriv v r) * v r) k
    ∫ K in a..b, deriv (fun q ↦ deriv (fun q' ↦ F t q' K) q) Q =
      (t⁻¹) ^ 2 * ∫ K in a..b,
        (α₂ K * (commutingField (deriv c))^[2] F t Q K +
          α₁ K * (commutingField (deriv c))^[1] F t Q K +
          α₀ K * (commutingField (deriv c))^[0] F t Q K) := by
  intro v α₂ α₁ α₀
  have hc' : ContDiffOn ℝ ∞ (deriv c) V := hc.deriv_of_isOpen hV le_rfl
  have hv : ContDiffOn ℝ ∞ v V := hc'.inv hc0
  have hdv : ContDiffOn ℝ ∞ (deriv v) V := hv.deriv_of_isOpen hV le_rfl
  let F_Q : ℝ → ℝ → ℝ → ℝ := fun s q k ↦ deriv (fun q' ↦ F s q' k) q
  have hF_Q : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F_Q p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V) :=
    contDiffOn_deriv_Q hV hF
  have hYF_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦ commutingField (deriv c) F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V) :=
    contDiffOn_commutingField hV hF hc'
  have hY2F_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦ (commutingField (deriv c))^[2] F p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ V) :=
    contDiffOn_commutingField_iterate hV hF hc' 2
  have hstep1 := ibp_step hV hc hc0 hF_Q (w := fun _ ↦ 1) contDiffOn_const hab hab_sub ht haFQ hbFQ
  simp only [one_mul] at hstep1
  have hIcc : [[a, b]] ⊆ V := by rwa [uIcc_of_le hab]
  have hYF_Q_eq : ∀ K ∈ V, v K * commutingField (deriv c) F_Q t Q K =
      v K * deriv (fun q ↦ commutingField (deriv c) F t q K) Q := fun K hK ↦ by
    rw [commutingField_deriv_Q hV (hF.of_le (by simp)) hK]
  have hsliceK : ∀ {G : ℝ → ℝ → ℝ → ℝ},
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V) →
      ContinuousOn (fun K ↦ G t Q K) V := fun hG ↦
    hG.continuousOn.comp
      (Continuous.continuousOn (f := fun k : ℝ ↦ (t, Q, k)) (by fun_prop))
      fun _ hk ↦ ⟨mem_univ _, mem_univ _, hk⟩
  have h1_c : ContinuousOn (fun K ↦ v K * commutingField (deriv c) F_Q t Q K) V :=
    hv.continuousOn.mul (hsliceK (contDiffOn_commutingField hV hF_Q hc'))
  have h2_c : ContinuousOn (fun K ↦ deriv v K * F_Q t Q K) V :=
    hdv.continuousOn.mul (hsliceK hF_Q)
  have hi1 : IntervalIntegrable (fun K ↦ v K * commutingField (deriv c) F_Q t Q K) volume a b :=
    (h1_c.mono hIcc).intervalIntegrable
  have hi2 : IntervalIntegrable (fun K ↦ deriv v K * F_Q t Q K) volume a b :=
    (h2_c.mono hIcc).intervalIntegrable
  have hstep2a := ibp_step hV hc hc0 hYF_cd hv hab hab_sub ht haYF hbYF
  have hstep2b := ibp_step hV hc hc0 hF hdv.neg hab hab_sub ht haF hbF
  have hY2_c : ContinuousOn (fun K ↦ (commutingField (deriv c))^[2] F t Q K) V :=
    hsliceK hY2F_cd
  have hY1_c : ContinuousOn (fun K ↦ commutingField (deriv c) F t Q K) V :=
    hsliceK hYF_cd
  have hF_c : ContinuousOn (fun K ↦ F t Q K) V := hsliceK hF
  have hint_a1 : IntervalIntegrable
      (fun K ↦ v K * (deriv c K)⁻¹ * commutingField (deriv c) (commutingField (deriv c) F) t Q K -
        deriv (fun k ↦ v k * (deriv c k)⁻¹) K * commutingField (deriv c) F t Q K) volume a b := by
    have hα₂ : ContDiffOn ℝ ∞ α₂ V := hv.mul hv
    have hdα₂ : ContDiffOn ℝ ∞ (deriv α₂) V := hα₂.deriv_of_isOpen hV le_rfl
    have hmem : IntervalIntegrable
        (fun K ↦ α₂ K * (commutingField (deriv c))^[2] F t Q K -
          deriv α₂ K * commutingField (deriv c) F t Q K) volume a b :=
      (((hα₂.continuousOn.mul hY2_c).sub (hdα₂.continuousOn.mul hY1_c)).mono
        hIcc).intervalIntegrable
    simpa only [α₂, Function.iterate_succ_apply', Function.iterate_zero_apply] using hmem
  have hint_b1 : IntervalIntegrable
      (fun K ↦ (-deriv v K * (deriv c K)⁻¹) * commutingField (deriv c) F t Q K -
        deriv (fun k ↦ -deriv v k * (deriv c k)⁻¹) K * F t Q K) volume a b := by
    have hwv : ContDiffOn ℝ ∞ (fun k ↦ -deriv v k * v k) V := hdv.neg.mul hv
    have hdwv : ContDiffOn ℝ ∞ (deriv fun k ↦ -deriv v k * v k) V :=
      hwv.deriv_of_isOpen hV le_rfl
    have hmem : IntervalIntegrable
        (fun K ↦ (-deriv v K * v K) * commutingField (deriv c) F t Q K -
          deriv (fun k ↦ -deriv v k * v k) K * F t Q K) volume a b :=
      (((hwv.continuousOn.mul hY1_c).sub (hdwv.continuousOn.mul hF_c)).mono
        hIcc).intervalIntegrable
    simpa only [v] using hmem
  rw [hstep1, intervalIntegral.integral_sub hi1 hi2]
  have hcongr1 : ∫ K in a..b, v K * commutingField (deriv c) F_Q t Q K =
      ∫ K in a..b, v K * deriv (fun q ↦ commutingField (deriv c) F t q K) Q :=
    intervalIntegral.integral_congr fun K hK ↦ hYF_Q_eq K (hIcc hK)
  have hcongr2 : (-∫ K in a..b, deriv v K * F_Q t Q K) =
      ∫ K in a..b, (-deriv v K) * deriv (fun q ↦ F t q K) Q := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun K _ ↦ ?_
    simp only [F_Q]
    ring
  rw [hcongr1, hstep2a, sub_eq_add_neg, hcongr2, hstep2b, ← mul_add, ← mul_assoc, ← sq,
    ← intervalIntegral.integral_add hint_a1 hint_b1]
  congr 1
  refine intervalIntegral.integral_congr fun K _ ↦ ?_
  simp only [α₂, α₁, α₀, Function.iterate_succ_apply', Function.iterate_zero_apply]
  ring

private theorem bound_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ M ≥ 0, ∀ K ∈ Icc a b, |f K| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨max C 0, le_max_right _ _, fun K hK ↦ ?_⟩
  exact (Real.norm_eq_abs _ ▸ hC K hK).trans (le_max_left _ _)

private theorem continuousOn_coeff_bounds {c : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hc : ContDiffOn ℝ ∞ c V) (hc0 : ∀ K ∈ V, deriv c K ≠ 0)
    {a b : ℝ} (hab_sub : Icc a b ⊆ V) :
    let v : ℝ → ℝ := fun k ↦ (deriv c k)⁻¹
    let α₂ : ℝ → ℝ := fun k ↦ v k * v k
    let α₁ : ℝ → ℝ := fun k ↦ -deriv (fun r ↦ v r * v r) k + (-deriv v k) * v k
    let α₀ : ℝ → ℝ := fun k ↦ -deriv (fun r ↦ (-deriv v r) * v r) k
    ∃ M₂ ≥ 0, ∃ M₁ ≥ 0, ∃ M₀ ≥ 0,
      (∀ K ∈ Icc a b, |α₂ K| ≤ M₂) ∧
      (∀ K ∈ Icc a b, |α₁ K| ≤ M₁) ∧
      (∀ K ∈ Icc a b, |α₀ K| ≤ M₀) := by
  intro v α₂ α₁ α₀
  have hc' : ContDiffOn ℝ ∞ (deriv c) V := hc.deriv_of_isOpen hV le_rfl
  have hv : ContDiffOn ℝ ∞ v V := hc'.inv hc0
  have hdv : ContDiffOn ℝ ∞ (deriv v) V := hv.deriv_of_isOpen hV le_rfl
  have hα₂ : ContDiffOn ℝ ∞ α₂ V := hv.mul hv
  have hα₁ : ContDiffOn ℝ ∞ α₁ V :=
    (hα₂.deriv_of_isOpen hV le_rfl).neg.add (hdv.neg.mul hv)
  have hα₀ : ContDiffOn ℝ ∞ α₀ V :=
    ((hdv.neg.mul hv).deriv_of_isOpen hV le_rfl).neg
  obtain ⟨M₂, hM₂, h₂⟩ := bound_continuousOn_Icc (hα₂.continuousOn.mono hab_sub)
  obtain ⟨M₁, hM₁, h₁⟩ := bound_continuousOn_Icc (hα₁.continuousOn.mono hab_sub)
  obtain ⟨M₀, hM₀, h₀⟩ := bound_continuousOn_Icc (hα₀.continuousOn.mono hab_sub)
  exact ⟨M₂, hM₂, M₁, hM₁, M₀, hM₀, h₂, h₁, h₀⟩

private theorem commutingField_vanish_boundary {dc : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {a' b' : ℝ} (hsupp : ∀ t Q K, K ∈ Set.Ioi (0 : ℝ) → K ∉ Set.Icc a' b' → F t Q K = 0)
    {t Q K : ℝ} (hK0 : 0 < K) (hKout : K < a' ∨ b' < K) :
    F t Q K = 0 ∧ deriv (fun q ↦ F t q K) Q = 0 ∧ commutingField dc F t Q K = 0 := by
  have hnot : K ∉ Set.Icc a' b' := by
    rintro ⟨h1, h2⟩
    rcases hKout with hlt | hgt <;> linarith
  have hF0 : F t Q K = 0 := hsupp t Q K hK0 hnot
  have hFQ0 : deriv (fun q ↦ F t q K) Q = 0 := by
    have hfun : (fun q ↦ F t q K) = fun _ ↦ 0 := funext fun q ↦ hsupp t q K hK0 hnot
    rw [hfun]
    simp
  have hFK0 : deriv (fun k ↦ F t Q k) K = 0 := by
    have hev : (fun k ↦ F t Q k) =ᶠ[𝓝 K] fun _ ↦ 0 := by
      rcases hKout with hlt | hgt
      · filter_upwards [Ioo_mem_nhds hK0 hlt] with k hk
        exact hsupp t Q k hk.1 (fun hmem ↦ by linarith [hmem.1, hk.2])
      · filter_upwards [Filter.inter_mem (isOpen_Ioi.mem_nhds hK0) (Ioi_mem_nhds hgt)] with k hk
        exact hsupp t Q k hk.1 (fun hmem ↦ by linarith [hmem.2, Set.mem_Ioi.mp hk.2])
    rw [hev.deriv_eq]
    simp
  refine ⟨hF0, hFQ0, ?_⟩
  rw [commutingField_apply, hFQ0, hFK0]
  simp

private theorem ftc_fubini_intervalIntegral_Q {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ Set.Ioi 0))
    {a b : ℝ} (hab : a < b) (hIcc_U : Icc a b ⊆ Set.Ioi 0) (t : ℝ) :
    ∫ K in a..b, (F t (Real.pi / 2) K - F t (-Real.pi / 2) K) =
      ∫ Q in (-Real.pi / 2)..(Real.pi / 2),
        deriv (fun q ↦ ∫ K in a..b, F t q K) Q := by
  have hF_Q_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦ deriv (fun q ↦ F p.1 q p.2.2) p.2.1)
      (univ ×ˢ univ ×ˢ Set.Ioi 0) :=
    contDiffOn_deriv_Q isOpen_Ioi hF
  have hftc : ∀ K ∈ [[a, b]],
      F t (Real.pi / 2) K - F t (-Real.pi / 2) K =
        ∫ Q in (-Real.pi / 2)..(Real.pi / 2), deriv (fun q ↦ F t q K) Q := by
    intro K hK
    rw [uIcc_of_le hab.le] at hK
    have hslice : ContDiff ℝ ∞ (fun q ↦ F t q K) :=
      contDiffOn_univ.mp (hF.comp
        (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
        fun _ _ ↦ ⟨mem_univ _, mem_univ _, hIcc_U hK⟩)
    have hd : ∀ q ∈ [[(-Real.pi / 2), (Real.pi / 2)]],
        HasDerivAt (fun q' ↦ F t q' K) (deriv (fun q' ↦ F t q' K) q) q := fun q _ ↦
      (hslice.differentiable (by simp) q).hasDerivAt
    have hint : IntervalIntegrable (fun q ↦ deriv (fun q' ↦ F t q' K) q) volume
        (-Real.pi / 2) (Real.pi / 2) :=
      (hslice.continuous_deriv (by simp)).intervalIntegrable _ _
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
  rw [intervalIntegral.integral_congr hftc]
  have hcont_prod : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun q ↦ F t q p.2) p.1)
      ([[-Real.pi / 2, Real.pi / 2]] ×ˢ [[a, b]]) := by
    refine hF_Q_cd.continuousOn.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn ?_
    intro p hp
    rw [uIcc_of_le hab.le] at hp
    exact ⟨mem_univ _, mem_univ _, hIcc_U hp.2⟩
  have hint_prod : IntegrableOn (Function.uncurry fun K Q ↦ deriv (fun q ↦ F t q K) Q)
      (Ι a b ×ˢ Ι (-Real.pi / 2) (Real.pi / 2)) := by
    have hswap : ContinuousOn (Function.uncurry fun K Q ↦ deriv (fun q ↦ F t q K) Q)
        ([[a, b]] ×ˢ [[-Real.pi / 2, Real.pi / 2]]) :=
      hcont_prod.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    exact (hswap.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [intervalIntegral_intervalIntegral_swap hint_prod]
  refine intervalIntegral.integral_congr fun Q _ ↦ ?_
  exact (deriv_intervalIntegral_Q isOpen_Ioi hF hIcc_U hab.le t Q).symm

private theorem abs_integral_pi_div_two_sub_le_of_one_lt_abs {c : ℝ → ℝ} {V : Set ℝ}
    (hV_open : IsOpen V) (hcV : ContDiffOn ℝ ∞ c V) (hc0 : ∀ K ∈ V, deriv c K ≠ 0)
    {a b a' b' M₂ M₁ M₀ : ℝ} (ha : 0 < a) (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    (hIcc_U : Icc a b ⊆ Set.Ioi 0) (hIcc_V : Icc a b ⊆ V)
    (hM₂ : 0 ≤ M₂) (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀)
    (hα₂_b : ∀ K ∈ Icc a b, |(deriv c K)⁻¹ * (deriv c K)⁻¹| ≤ M₂)
    (hα₁_b : ∀ K ∈ Icc a b,
      |-deriv (fun r ↦ (deriv c r)⁻¹ * (deriv c r)⁻¹) K +
        (-deriv (fun k ↦ (deriv c k)⁻¹) K) * (deriv c K)⁻¹| ≤ M₁)
    (hα₀_b : ∀ K ∈ Icc a b,
      |-deriv (fun r ↦ (-deriv (fun k ↦ (deriv c k)⁻¹) r) * (deriv c r)⁻¹) K| ≤ M₀)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ Set.Ioi 0))
    (hFV : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V))
    (hper : ∀ t K, K ∈ Set.Ioi 0 → Function.Periodic (fun Q ↦ F t Q K) (2 * Real.pi))
    (hsupp : ∀ t Q K, K ∈ Set.Ioi 0 → K ∉ Set.Icc a' b' → F t Q K = 0)
    {B t : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ℓ ≤ 2, ∀ t Q K, K ∈ Set.Icc a b → |((commutingField (deriv c))^[ℓ] F) t Q K| ≤ B)
    (ht1 : 1 < |t|) :
    |∫ K in a..b, (F t (Real.pi / 2) K - F t (-Real.pi / 2) K)| ≤
      (2 * Real.sqrt 2 * Real.pi * ((b - a) * (M₂ + M₁ + M₀))) * (1 + t ^ 2)⁻¹ * B := by
  have hab : a < b := by linarith
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at ht1
    linarith
  let K₀ : ℝ := (b - a) * (M₂ + M₁ + M₀)
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  let H : ℝ → ℝ := fun Q ↦ ∫ K in a..b, F t Q K
  have hH_cd : ContDiff ℝ ∞ H := contDiff_intervalIntegral_Q hF hIcc_U hab.le t
  have hH_per : Function.Periodic H (2 * Real.pi) := fun Q ↦ by
    simp only [H]
    refine intervalIntegral.integral_congr fun K hK ↦ ?_
    rw [uIcc_of_le hab.le] at hK
    exact hper t K (hIcc_U hK) Q
  have hF_Q_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦ deriv (fun q ↦ F p.1 q p.2.2) p.2.1) (univ ×ˢ univ ×ˢ Set.Ioi 0) :=
    contDiffOn_deriv_Q isOpen_Ioi hF
  have hH_deriv : ∀ Q : ℝ, deriv H Q = ∫ K in a..b, deriv (fun q ↦ F t q K) Q :=
    deriv_intervalIntegral_Q isOpen_Ioi hF hIcc_U hab.le t
  have hH_deriv2 : ∀ Q : ℝ,
      iteratedDeriv 2 H Q = ∫ K in a..b, deriv (fun q ↦ deriv (fun q' ↦ F t q' K) q) Q := by
    intro Q
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv H = fun q ↦ ∫ K in a..b, deriv (fun q' ↦ F t q' K) q := funext hH_deriv
    rw [hfun]
    exact deriv_intervalIntegral_Q (F := fun s q k ↦ deriv (fun q' ↦ F s q' k) q)
      isOpen_Ioi hF_Q_cd hIcc_U hab.le t Q
  have hftc_fubini := ftc_fubini_intervalIntegral_Q hF hab hIcc_U t
  have hcs := sq_intervalIntegral_le (g := deriv H) (u := -Real.pi / 2) (v := Real.pi / 2)
    (by linarith [Real.pi_pos]) (hH_cd.continuous_deriv (by simp))
  have hlen : Real.pi / 2 - (-Real.pi / 2) = Real.pi := by ring
  rw [hlen] at hcs
  have hmono_Q : ∫ Q in (-Real.pi / 2)..(Real.pi / 2), deriv H Q ^ 2 ≤
      ∫ Q in (-Real.pi)..Real.pi, deriv H Q ^ 2 := by
    have hint_pi : IntervalIntegrable (fun Q ↦ deriv H Q ^ 2) volume (-Real.pi) Real.pi :=
      ((hH_cd.continuous_deriv (by simp)).pow 2).intervalIntegrable _ _
    exact intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (Filter.Eventually.of_forall fun Q ↦ sq_nonneg _) hint_pi
  have hper_Q : ∫ Q in (-Real.pi)..Real.pi, deriv H Q ^ 2 =
      ∫ Q in (0 : ℝ)..(2 * Real.pi), deriv H Q ^ 2 := by
    have hsq_per : Function.Periodic (fun Q ↦ deriv H Q ^ 2) (2 * Real.pi) := fun Q ↦ by
      simp only [hH_per.deriv Q]
    have h1 : (-Real.pi) + 2 * Real.pi = Real.pi := by ring
    have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    simpa [h1, h2] using hsq_per.intervalIntegral_add_eq (-Real.pi) 0
  have hpoinc : ∫ Q in (0 : ℝ)..(2 * Real.pi), deriv H Q ^ 2 ≤
      ∫ Q in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 H Q ^ 2 :=
    integral_deriv_sq_le_iteratedDeriv_sq_of_periodic (by norm_num) hH_per
      (hH_cd.of_le (by simp))
  have hvan_a : ∀ Q : ℝ, F t Q a = 0 ∧ deriv (fun q ↦ F t q a) Q = 0 ∧
      commutingField (deriv c) F t Q a = 0 := fun Q ↦
    commutingField_vanish_boundary hsupp ha (Or.inl haa')
  have hvan_b : ∀ Q : ℝ, F t Q b = 0 ∧ deriv (fun q ↦ F t q b) Q = 0 ∧
      commutingField (deriv c) F t Q b = 0 := fun Q ↦
    commutingField_vanish_boundary hsupp (by linarith) (Or.inr hb'b)
  have hbound_d2 : ∀ Q : ℝ, |iteratedDeriv 2 H Q| ≤ (t⁻¹) ^ 2 * K₀ * B := by
    intro Q
    have hibp2 := ibp_second_Q_deriv hV_open hcV hc0 hFV hab.le hIcc_V ht0
      (hvan_a Q).1 (hvan_b Q).1 (hvan_a Q).2.1 (hvan_b Q).2.1 (hvan_a Q).2.2 (hvan_b Q).2.2
    rw [hH_deriv2 Q, hibp2, abs_mul, abs_of_nonneg (sq_nonneg t⁻¹)]
    have hpt : ∀ K ∈ Ι a b,
        ‖((deriv c K)⁻¹ * (deriv c K)⁻¹) * (commutingField (deriv c))^[2] F t Q K +
          (-deriv (fun r ↦ (deriv c r)⁻¹ * (deriv c r)⁻¹) K +
            (-deriv (fun k ↦ (deriv c k)⁻¹) K) * (deriv c K)⁻¹) *
            (commutingField (deriv c))^[1] F t Q K +
          (-deriv (fun r ↦ (-deriv (fun k ↦ (deriv c k)⁻¹) r) * (deriv c r)⁻¹) K) *
            (commutingField (deriv c))^[0] F t Q K‖ ≤
        (M₂ + M₁ + M₀) * B := by
      intro K hK
      have hKI : K ∈ Icc a b := uIoc_subset_uIcc.trans (uIcc_of_le hab.le).subset hK
      rw [Real.norm_eq_abs]
      have h2 := mul_le_mul (hα₂_b K hKI) (hB 2 (by norm_num) t Q K hKI) (abs_nonneg _) hM₂
      have h1 := mul_le_mul (hα₁_b K hKI) (hB 1 (by norm_num) t Q K hKI) (abs_nonneg _) hM₁
      have h0 := mul_le_mul (hα₀_b K hKI) (hB 0 (by norm_num) t Q K hKI) (abs_nonneg _) hM₀
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      simp only [abs_mul] at h2 ⊢
      linarith
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at hint_norm
    have hmul := mul_le_mul_of_nonneg_left hint_norm (sq_nonneg t⁻¹)
    have hK₀_eq : (M₂ + M₁ + M₀) * B * (b - a) = K₀ * B := by
      simp only [K₀]
      ring
    rw [hK₀_eq] at hmul
    simpa [mul_assoc] using hmul
  have hL2_d2 : ∫ Q in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 H Q ^ 2 ≤
      2 * Real.pi * ((t⁻¹) ^ 2 * K₀ * B) ^ 2 := by
    have hd2_cont : Continuous (iteratedDeriv 2 H) :=
      hH_cd.continuous_iteratedDeriv 2 (by simp)
    have hint1 : IntervalIntegrable (fun Q ↦ iteratedDeriv 2 H Q ^ 2) volume 0 (2 * Real.pi) :=
      (hd2_cont.pow 2).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ ((t⁻¹) ^ 2 * K₀ * B) ^ 2) volume
        0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hle : ∫ Q in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 H Q ^ 2 ≤
        ∫ _ in (0 : ℝ)..(2 * Real.pi), ((t⁻¹) ^ 2 * K₀ * B) ^ 2 := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint1 hint2 fun Q _ ↦ ?_
      rw [← sq_abs (iteratedDeriv 2 H Q)]
      have hnon : 0 ≤ (t⁻¹) ^ 2 * K₀ * B := by positivity
      exact sq_le_sq' (by linarith [abs_nonneg (iteratedDeriv 2 H Q), hbound_d2 Q, hnon])
        (hbound_d2 Q)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
  have hsq_bound : (∫ K in a..b, (F t (Real.pi / 2) K - F t (-Real.pi / 2) K)) ^ 2 ≤
      (Real.sqrt 2 * Real.pi * ((t⁻¹) ^ 2 * K₀ * B)) ^ 2 := by
    rw [hftc_fubini]
    have hchain : (∫ Q in (-Real.pi / 2)..(Real.pi / 2), deriv H Q) ^ 2 ≤
        Real.pi * (2 * Real.pi * ((t⁻¹) ^ 2 * K₀ * B) ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left (hmono_Q.trans (hper_Q.symm ▸ hpoinc.trans hL2_d2))
        Real.pi_pos.le)
    have heq_rhs : Real.pi * (2 * Real.pi * ((t⁻¹) ^ 2 * K₀ * B) ^ 2) =
        (Real.sqrt 2 * Real.pi * ((t⁻¹) ^ 2 * K₀ * B)) ^ 2 := by
      calc Real.pi * (2 * Real.pi * ((t⁻¹) ^ 2 * K₀ * B) ^ 2)
          = (Real.sqrt 2) ^ 2 * Real.pi ^ 2 * ((t⁻¹) ^ 2 * K₀ * B) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num)]
            ring
        _ = (Real.sqrt 2 * Real.pi * ((t⁻¹) ^ 2 * K₀ * B)) ^ 2 := by ring
    exact hchain.trans_eq heq_rhs
  have habs_le : |∫ K in a..b, (F t (Real.pi / 2) K - F t (-Real.pi / 2) K)| ≤
      Real.sqrt 2 * Real.pi * ((t⁻¹) ^ 2 * K₀ * B) :=
    abs_le.mpr (abs_le_of_sq_le_sq' hsq_bound (by positivity))
  have hinv_t : (t⁻¹) ^ 2 ≤ 2 * (1 + t ^ 2)⁻¹ := by
    have h1t : 1 ≤ t ^ 2 := by
      rw [← sq_abs t]
      nlinarith [ht1]
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    linarith
  calc |∫ K in a..b, (F t (Real.pi / 2) K - F t (-Real.pi / 2) K)|
      ≤ Real.sqrt 2 * Real.pi * K₀ * (t⁻¹) ^ 2 * B := by linarith
    _ ≤ Real.sqrt 2 * Real.pi * K₀ * (2 * (1 + t ^ 2)⁻¹) * B := by gcongr
    _ = (2 * Real.sqrt 2 * Real.pi * K₀) * (1 + t ^ 2)⁻¹ * B := by ring

/-- Abstract $(Q, K)$ origin-integral decay estimate: if $c$ is $C^\infty$ on $(0, \infty)$,
$0 < a$, $0 < \delta$, and $|c'(K)| \ge \delta$ on $[a, b]$, then there exists a constant
$C_0 > 0$ depending only on $c, a, b, \delta$ such that for every $a', b'$ with
$a < a' < b' < b$, every $C^\infty$ function $F$ on
$\mathbb{R} \times \mathbb{R} \times (0, \infty)$ that is $2\pi$-periodic in $Q$ and vanishes
in $K$ outside $[a', b']$, and every $B \ge 0$ with $\sup_{\ell \le 2} |Y^\ell F| \le B$ on
$[a, b]$,
$$\left|\int_a^b \bigl(F(t, \pi/2, K) - F(t, -\pi/2, K)\bigr)\,dK\right| \le C_0 (1 + t^2)^{-1} B$$
for all $t \in \mathbb{R}$. -/
theorem abs_integral_pi_div_two_sub_le_inv_sq {c : ℝ → ℝ}
    (hc : ContDiffOn ℝ ∞ c (Set.Ioi 0)) {a b δ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ)
    (hδ : ∀ K ∈ Set.Icc a b, δ ≤ |deriv c K|) :
    ∃ C₀ > 0, ∀ {a' b' : ℝ}, a < a' → a' < b' → b' < b →
      ∀ {F : ℝ → ℝ → ℝ → ℝ},
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
          (univ ×ˢ univ ×ˢ Set.Ioi 0) →
        (∀ t K, K ∈ Set.Ioi 0 → Function.Periodic (fun Q ↦ F t Q K) (2 * Real.pi)) →
        (∀ t Q K, K ∈ Set.Ioi 0 → K ∉ Set.Icc a' b' → F t Q K = 0) →
        ∀ {B : ℝ}, 0 ≤ B →
          (∀ ℓ ≤ 2, ∀ t Q K, K ∈ Set.Icc a b →
            |((commutingField (deriv c))^[ℓ] F) t Q K| ≤ B) →
          ∀ t : ℝ,
            |∫ K in a..b, (F t (Real.pi / 2) K - F t (-Real.pi / 2) K)| ≤
              C₀ * (1 + t ^ 2)⁻¹ * B := by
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
  obtain ⟨M₂, hM₂, M₁, hM₁, M₀, hM₀, hα₂_b, hα₁_b, hα₀_b⟩ :=
    continuousOn_coeff_bounds hV_open hcV hc0 hIcc_V
  let K₀ : ℝ := max (b - a) 0 * (M₂ + M₁ + M₀)
  let C₀ : ℝ := max (4 * max (b - a) 0 + 1) (2 * Real.sqrt 2 * Real.pi * K₀ + 1)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun {a' b'} haa' ha'b' hb'b {F} hF hper hsupp {B} hB0 hB t ↦ ?_⟩
  have hab : a < b := by linarith
  have hba_eq : max (b - a) 0 = b - a := max_eq_left (sub_nonneg.mpr hab.le)
  have hFV : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ V) :=
    hF.mono (prod_mono_right (prod_mono_right inter_subset_left))
  by_cases ht1 : |t| ≤ 1
  · have hdiff_le : ∀ K ∈ Ι a b, ‖F t (Real.pi / 2) K - F t (-Real.pi / 2) K‖ ≤ 2 * B := by
      intro K hK
      have hK_Icc : K ∈ Icc a b := uIoc_subset_uIcc.trans (uIcc_of_le hab.le).subset hK
      rw [Real.norm_eq_abs]
      have h1 := hB 0 (by norm_num) t (Real.pi / 2) K hK_Icc
      have h2 := hB 0 (by norm_num) t (-Real.pi / 2) K hK_Icc
      simp only [Function.iterate_zero_apply] at h1 h2
      exact (abs_sub _ _).trans (by linarith)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hdiff_le
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at hint
    have ht_sq : t ^ 2 ≤ 1 := by
      rw [← sq_abs t]
      nlinarith [abs_nonneg t, ht1]
    have hinv_ge : (1 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      linarith
    have hC_ge : 4 * (b - a) ≤ C₀ := by
      have hle : 4 * max (b - a) 0 + 1 ≤ C₀ := le_max_left _ _
      rw [hba_eq] at hle
      linarith
    calc |∫ K in a..b, (F t (Real.pi / 2) K - F t (-Real.pi / 2) K)|
        ≤ 2 * B * (b - a) := hint
      _ = 2 * (b - a) * B * 1 := by ring
      _ ≤ 2 * (b - a) * B * (2 * (1 + t ^ 2)⁻¹) := by gcongr
      _ = (4 * (b - a)) * (1 + t ^ 2)⁻¹ * B := by ring
      _ ≤ C₀ * (1 + t ^ 2)⁻¹ * B := by gcongr
  · push Not at ht1
    have hbound := abs_integral_pi_div_two_sub_le_of_one_lt_abs hV_open hcV hc0 ha haa' ha'b' hb'b
      hIcc_U hIcc_V hM₂ hM₁ hM₀ hα₂_b hα₁_b hα₀_b hF hFV hper hsupp hB0 hB ht1
    have hC_ge : 2 * Real.sqrt 2 * Real.pi * ((b - a) * (M₂ + M₁ + M₀)) ≤ C₀ := by
      have hle : 2 * Real.sqrt 2 * Real.pi * K₀ + 1 ≤ C₀ := le_max_right _ _
      simp only [K₀, hba_eq] at hle
      linarith
    exact hbound.trans (by gcongr)

end Papers.arxiv_2109_12402
