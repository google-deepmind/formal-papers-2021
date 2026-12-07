module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.Reconstruction

import Papers.arxiv_2109_02494.ExplicitDecay
import Papers.arxiv_2109_02494.ThetaReciprocal

/-!
# Global $L^2$ and RKHS Stability of Tensor Products in Gaussian Shift-Invariant Spaces

Formalization of the first half of Section 3.2 (`sec:stab`, `main.tex:641-711, 862-879`) of
Grohs–Liehr (*Constr. Approx.* 59 (2024), 61–111, `arXiv:2109.02494v4`) under standard Lean axioms:

- Shift-invariant embeddings $V_\beta^1(\varphi^\sigma) \subseteq V_\beta^2(\varphi^\sigma) \cap
  V_\beta^\infty(\varphi^\sigma)$ (`inShiftSpace_one_imp_two_and_top`), membership of
  $f_\omega$ in $V_{\beta/2}^2(\varphi^\sigma_\omega)$ (`memLp_two_tensorProd_of_inShiftSpace_one`,
  `tensorProd_toLp_mem_shiftInvariantSubspaceLp`), and the reproducing-kernel $L^\infty$-vs-$L^2$
  bound (`rkhs_linfNormOn_tensorProd_sub_le`).
- **Corollary 3.7** (`cor:tensor_stability`, Eq. (23), `cor_tensor_stability`,
  `cor_tensor_stability_paper_const`): global $L^2$-stability of $f_\omega - h_\omega$ on
  $V_\beta^1(\varphi^\sigma)$ controlled by $\||\mathcal{G}_\sigma f|^2 -
  |\mathcal{G}_\sigma h|^2\|_{\beta/2, 2}$, together with summability of the $\ell^2$ spectrogram
  series (`summable_spectrogram_diff_sq_of_inShiftSpace_one`).
- Positivity, boundedness, and explicit quantitative upper bound of the stability constant
  $C(\sigma, \beta)$ (`stabilityConst_pos`, `stabilityConst_bddAbove`,
  `stabilityConst_le_explicit`).

## Source note
In **Corollary 3.7** (`main.tex:651, 667`), the spectral periodization formula writes
$\Phi_{\beta/2}(t) = \frac{\sigma\beta}{2\sqrt{2}}\varphi(\omega)\vartheta_3(\pi t,
\varphi(\beta/2))$, omitting the factor $\sqrt{\pi}$ from Corollary 2.4; the exact Riesz lower
bound is `tensorGaussianRieszLowerBound σ β ω = √π * A_paper`. Since $\sqrt{\pi} > 1$, the
inequality also holds with the smaller paper constant `A_paper`
(`cor_tensor_stability_paper_const`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set InnerProductSpace
open scoped ENNReal FourierTransform ComplexConjugate Real Topology lp

namespace Papers.arxiv_2109_02494

/-! ### 1. Shift-Invariant Embeddings ($V_\beta^1 \subseteq V_\beta^2 \cap V_\beta^\infty$) and
RKHS Bounds -/

/-- Inclusion $V_\beta^1(\varphi^\sigma) \subseteq V_\beta^2(\varphi^\sigma) \cap
V_\beta^\infty(\varphi^\sigma)$ via $\ell^1(\mathbb{Z}) \subseteq \ell^2(\mathbb{Z}) \cap
\ell^\infty(\mathbb{Z})$. -/
theorem inShiftSpace_one_imp_two_and_top {σ β : ℝ} {f : ℝ → ℂ}
    (hf : InShiftSpace 1 β (gaussianPhi σ) f) :
    InShiftSpace 2 β (gaussianPhi σ) f ∧ InShiftSpace ⊤ β (gaussianPhi σ) f := by
  obtain ⟨c, hc1, hsum⟩ := hf
  exact ⟨⟨c, hc1.of_exponent_ge (by norm_num), hsum⟩,
    ⟨c, hc1.of_exponent_ge le_top, hsum⟩⟩

private lemma memWienerShiftSpace_gaussianPhi_stab {σ : ℝ} (hσ : 0 < σ) :
    Gabor.MemWienerShiftSpace (gaussianPhi σ) :=
  Gabor.memWienerShiftSpace_of_exp_decay (continuous_gaussianPhi σ).aestronglyMeasurable
    zero_lt_one (Real.exp_pos (σ ^ 2 / 2)).le fun t ↦ by
      rw [norm_gaussianPhi, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      rw [neg_div]
      have hsq : 0 ≤ (|t| - σ ^ 2) ^ 2 / (2 * σ ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
      have habs : |t| ^ 2 = t ^ 2 := sq_abs t
      have hdiff : σ ^ 2 / 2 + -1 * |t| - -(t ^ 2 / (2 * σ ^ 2)) =
          (|t| - σ ^ 2) ^ 2 / (2 * σ ^ 2) := by field_simp [hσ.ne']; linarith
      linarith

/-- Every $f \in V_\beta^\infty(\varphi^\sigma)$ is continuous and globally bounded on $\mathbb{R}$.
-/
theorem continuous_and_bdd_of_inShiftSpace_top {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ}
    (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) :
    Continuous f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖f t‖ ≤ M := by
  obtain ⟨c, hc_inf, hsum_f⟩ := hf
  obtain ⟨C_raw, hC_raw⟩ := hc_inf.bddAbove
  set C₀ : ℝ := max C_raw 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hc_bd : ∀ n : ℤ, ‖c n‖ ≤ C₀ := fun n ↦ le_max_of_le_left (hC_raw ⟨n, rfl⟩)
  obtain ⟨Mφ, hMφ0, hMφ⟩ := (memWienerShiftSpace_gaussianPhi_stab hσ).summable_shift_scaled hβ
  have hbdd : ∀ t : ℝ, ‖f t‖ ≤ C₀ * Mφ := fun t ↦ by
    have hcomp : ((fun k : ℤ ↦ ‖gaussianPhi σ (t + β * (k : ℝ))‖) ∘ Equiv.neg ℤ) =
        fun n : ℤ ↦ ‖gaussianPhi σ (t - β * (n : ℝ))‖ := by
      funext n; simp [Function.comp_apply, sub_eq_add_neg]
    have hs : Summable fun n : ℤ ↦ C₀ * ‖gaussianPhi σ (t - β * (n : ℝ))‖ := by
      refine (?_ : Summable fun n : ℤ ↦ ‖gaussianPhi σ (t - β * (n : ℝ))‖).mul_left C₀
      rw [← hcomp]; exact (Equiv.neg ℤ).summable_iff.mpr (hMφ t).1
    rw [← (hsum_f t).tsum_eq]
    have ht' : (∑' n : ℤ, ‖gaussianPhi σ (t - β * (n : ℝ))‖) =
        ∑' k : ℤ, ‖gaussianPhi σ (t + β * (k : ℝ))‖ := by
      rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ ‖gaussianPhi σ (t + β * (k : ℝ))‖)]
      exact tsum_congr fun n ↦ by simp [sub_eq_add_neg]
    exact (norm_tsum_le_tsum_norm (hsum_f t).summable.norm).trans
      (((hsum_f t).summable.norm.tsum_le_tsum (fun n ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc_bd n) (norm_nonneg _))
        hs).trans (tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left (ht' ▸ (hMφ t).2) hC₀)))
  refine ⟨?_, C₀ * Mφ, mul_nonneg hC₀ hMφ0, hbdd⟩
  rw [continuous_iff_continuousAt]; intro t₀
  let s : ℝ := |t₀| + 1
  let W : ℝ := C₀ * Real.exp (σ ^ 2 / 2) * Real.exp s
  let r : ℝ := Real.exp (-β)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hu_sum : Summable fun n : ℤ ↦ W * r ^ n.natAbs := by
    have hN := (summable_geometric_of_lt_one hr0 hr1).mul_left W
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa only [Int.natAbs_natCast] using hN,
        by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hN⟩
  have hcont_n : ∀ n : ℤ, Continuous fun t : ℝ ↦ c n * gaussianPhi σ (t - β * n) := fun n ↦
    continuous_const.mul ((continuous_gaussianPhi σ).comp (continuous_id.sub continuous_const))
  have hbd_ball : ∀ n : ℤ, ∀ t ∈ Metric.ball t₀ 1,
      ‖c n * gaussianPhi σ (t - β * n)‖ ≤ W * r ^ n.natAbs := fun n t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hts : |t| ≤ s := by
      have h1 := abs_sub_abs_le_abs_sub t t₀
      dsimp only [s]; linarith
    have hn : (n.natAbs : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have htri : β * |(n : ℝ)| ≤ |t - β * n| + |t| := by
      have h0 := abs_add_le (β * (n : ℝ) - t) t
      rw [sub_add_cancel, abs_mul, abs_of_pos hβ, abs_sub_comm] at h0; exact h0
    have hphi : ‖gaussianPhi σ (t - β * n)‖ ≤
        Real.exp (σ ^ 2 / 2) * Real.exp (-|t - β * n|) := by
      rw [norm_gaussianPhi, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      rw [neg_div]
      have hsq : 0 ≤ (|t - β * n| - σ ^ 2) ^ 2 / (2 * σ ^ 2) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have habs : |t - β * n| ^ 2 = (t - β * n) ^ 2 := sq_abs _
      have hdiff : σ ^ 2 / 2 + -|t - β * n| - -((t - β * n) ^ 2 / (2 * σ ^ 2)) =
          (|t - β * n| - σ ^ 2) ^ 2 / (2 * σ ^ 2) := by field_simp [hσ.ne']; linarith
      linarith
    rw [norm_mul]
    calc ‖c n‖ * ‖gaussianPhi σ (t - β * n)‖
        ≤ C₀ * (Real.exp (σ ^ 2 / 2) * Real.exp (-|t - β * n|)) :=
          mul_le_mul (hc_bd n) hphi (norm_nonneg _) hC₀
      _ ≤ C₀ * (Real.exp (σ ^ 2 / 2) * (Real.exp s * (Real.exp (-β)) ^ n.natAbs)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hC₀
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          rw [hn]; nlinarith
      _ = W * r ^ n.natAbs := by dsimp only [W, r]; ring
  have hcontOn : ContinuousOn (fun t : ℝ ↦ ∑' n : ℤ, c n * gaussianPhi σ (t - β * n))
      (Metric.ball t₀ 1) :=
    continuousOn_tsum (fun n ↦ (hcont_n n).continuousOn) hu_sum hbd_ball
  have heq : (fun t : ℝ ↦ ∑' n : ℤ, c n * gaussianPhi σ (t - β * n)) = f :=
    funext fun t ↦ (hsum_f t).tsum_eq
  rw [heq] at hcontOn
  exact hcontOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

private lemma gaussianPhi_shift_mul_star_shift_stab {σ : ℝ} (hσ : σ ≠ 0) (β ω t : ℝ) (n k : ℤ) :
    gaussianPhi σ (t - ω - β * n) * star (gaussianPhi σ (t - β * k)) =
      ((Real.exp (-(β * ((n : ℝ) - (k : ℝ)) + ω) ^ 2 / (4 * σ ^ 2)) *
        Real.exp (ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        tensorProd (gaussianPhi σ) ω (t - β / 2 * ((n + k : ℤ) : ℝ)) := by
  rw [star_gaussianPhi,
    show t - ω - β * (n : ℝ) = t - (β * (n : ℝ) + ω) by ring,
    gaussianPhi_mul_shift hσ (β * (n : ℝ) + ω) (β * (k : ℝ)) t,
    tensorProd_gaussianPhi hσ ω (t - β / 2 * ((n + k : ℤ) : ℝ)),
    Gabor.translateFun_apply, Complex.ofReal_mul, mul_assoc, ← mul_assoc _ _ (gaussianPhi _ _),
    ← Complex.ofReal_mul, ← Real.exp_add,
    show ω ^ 2 / (4 * σ ^ 2) + -ω ^ 2 / (4 * σ ^ 2) = 0 by ring, Real.exp_zero,
    Complex.ofReal_one, one_mul]
  congr 1
  · congr 2; ring
  · congr 1; push_cast; ring

/-- If $f \in V_\beta^1(\varphi^\sigma)$ ($\sigma > 0$), then $f_\omega \in
V_{\beta/2}^1(\varphi^\sigma_\omega)$ for every $\omega \in \mathbb{R}$. -/
theorem inShiftSpace_one_tensorProd {σ β : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℂ} (hf : InShiftSpace 1 β (gaussianPhi σ) f) (ω : ℝ) :
    InShiftSpace 1 (β / 2) (tensorProd (gaussianPhi σ) ω) (tensorProd f ω) := by
  obtain ⟨c, hc1, hsum_f⟩ := hf
  have hc_sum : Summable fun n : ℤ ↦ ‖c n‖ := by simpa using hc1.summable zero_lt_one
  let A : ℤ → ℤ → ℝ := fun n k ↦
    Real.exp (-(β * ((n : ℝ) - (k : ℝ)) + ω) ^ 2 / (4 * σ ^ 2)) * Real.exp (ω ^ 2 / (4 * σ ^ 2))
  let d : ℤ → ℂ := fun l ↦ ∑' n : ℤ, ((A n (l - n) : ℝ) : ℂ) * c n * star (c (l - n))
  have hA_nonneg : ∀ n k : ℤ, 0 ≤ A n k := fun n k ↦ by dsimp only [A]; positivity
  let Kω : ℝ := Real.exp (ω ^ 2 / (4 * σ ^ 2))
  have hA_le : ∀ n k : ℤ, A n k ≤ Kω := fun n k ↦ by
    dsimp only [A, Kω]
    refine mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)
    rw [neg_div]; exact neg_nonpos.mpr (by positivity)
  have hc_norm : Summable fun n : ℤ ↦ ‖‖c n‖‖ :=
    hc_sum.congr fun n ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
  have hprod_norm : Summable fun nk : ℤ × ℤ ↦ Kω * (‖c nk.1‖ * ‖c nk.2‖) :=
    (summable_mul_of_summable_norm hc_norm hc_norm).mul_left Kω
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun ln ↦ (ln.2, ln.1 - ln.2)
      invFun := fun nk ↦ (nk.1 + nk.2, nk.1)
      left_inv := fun ⟨l, n⟩ ↦ by ext <;> simp
      right_inv := fun ⟨n, k⟩ ↦ by ext <;> simp }
  have hreidx_norm : Summable fun ln : ℤ × ℤ ↦ Kω * (‖c ln.2‖ * ‖c (ln.1 - ln.2)‖) :=
    e.summable_iff.mpr hprod_norm
  have hrow_maj : ∀ l : ℤ, Summable fun n : ℤ ↦ Kω * (‖c n‖ * ‖c (l - n)‖) := fun l ↦
    hreidx_norm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
  have hterm_le : ∀ (l n : ℤ),
      ‖((A n (l - n) : ℝ) : ℂ) * c n * star (c (l - n))‖ ≤
        Kω * (‖c n‖ * ‖c (l - n)‖) := fun l n ↦ by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (hA_nonneg n (l - n)), mul_assoc]
    exact mul_le_mul_of_nonneg_right (hA_le n (l - n)) (by positivity)
  refine ⟨d, ?_, fun t ↦ ?_⟩
  · refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mpr ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have houter : Summable fun l : ℤ ↦ ∑' n : ℤ, Kω * (‖c n‖ * ‖c (l - n)‖) :=
      ((summable_prod_of_nonneg fun _ ↦ by positivity).mp hreidx_norm).2
    refine houter.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ ?_
    have hs_row := (hrow_maj l).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le l)
    exact (norm_tsum_le_tsum_norm hs_row).trans (hs_row.tsum_le_tsum (hterm_le l) (hrow_maj l))
  · let a : ℤ → ℂ := fun n ↦ c n * gaussianPhi σ (t - ω - β * n)
    let b : ℤ → ℂ := fun k ↦ star (c k * gaussianPhi σ (t - β * k))
    have hphi_le1 : ∀ x : ℝ, ‖gaussianPhi σ x‖ ≤ 1 := fun x ↦ by
      rw [norm_gaussianPhi]; refine Real.exp_le_one_iff.mpr ?_
      rw [neg_div]; exact neg_nonpos.mpr (by positivity)
    have ha_norm : Summable fun n : ℤ ↦ ‖a n‖ :=
      hc_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        dsimp only [a]; rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hphi_le1 _)
    have hb_norm : Summable fun k : ℤ ↦ ‖b k‖ :=
      hc_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        dsimp only [b]; rw [norm_star, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hphi_le1 _)
    have hprod_sum : HasSum (fun nk : ℤ × ℤ ↦ a nk.1 * b nk.2) (tensorProd f ω t) := by
      rw [tensorProd_apply]
      exact (hsum_f (t - ω)).mul (hsum_f t).star (summable_mul_of_summable_norm ha_norm hb_norm)
    have hreidx : HasSum (fun ln : ℤ × ℤ ↦ a (e ln).1 * b (e ln).2) (tensorProd f ω t) :=
      e.hasSum_iff.2 hprod_sum
    refine hreidx.prod_fiberwise fun l ↦ ?_
    have hterm : ∀ n : ℤ, a (e (l, n)).1 * b (e (l, n)).2 =
        (((A n (l - n) : ℝ) : ℂ) * c n * star (c (l - n))) *
          tensorProd (gaussianPhi σ) ω (t - β / 2 * l) := fun n ↦ by
      change (c n * gaussianPhi σ (t - ω - β * n)) *
          star (c (l - n) * gaussianPhi σ (t - β * ((l - n : ℤ) : ℝ))) =
        (((A n (l - n) : ℝ) : ℂ) * c n * star (c (l - n))) *
          tensorProd (gaussianPhi σ) ω (t - β / 2 * l)
      rw [star_mul']
      calc (c n * gaussianPhi σ (t - ω - β * n)) *
            (star (c (l - n)) * star (gaussianPhi σ (t - β * ((l - n : ℤ) : ℝ))))
          = (c n * star (c (l - n))) *
              (gaussianPhi σ (t - ω - β * n) *
                star (gaussianPhi σ (t - β * ((l - n : ℤ) : ℝ)))) := by ring
        _ = (c n * star (c (l - n))) * (((A n (l - n) : ℝ) : ℂ) *
              tensorProd (gaussianPhi σ) ω (t - β / 2 * ((n + (l - n) : ℤ) : ℝ))) := by
            rw [gaussianPhi_shift_mul_star_shift_stab hσ.ne' β ω t n (l - n)]
        _ = (((A n (l - n) : ℝ) : ℂ) * c n * star (c (l - n))) *
              tensorProd (gaussianPhi σ) ω (t - β / 2 * l) := by
            rw [show ((n + (l - n) : ℤ) : ℝ) = (l : ℝ) by push_cast; ring]; ring
    simp_rw [hterm]
    have hs_row : Summable fun n : ℤ ↦ ((A n (l - n) : ℝ) : ℂ) * c n * star (c (l - n)) :=
      (hrow_maj l).of_norm_bounded (hterm_le l)
    exact hs_row.hasSum.mul_right _

private lemma coeFn_sum_translateLp_stab (β : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    (⇑(∑ m ∈ s, c m • Gabor.translateLp (β * m) (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ ∑ m ∈ s, c m * Gabor.translateFun (β * m) g t := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 volume
  | cons a s' _ ih =>
    simp only [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (c a • Gabor.translateLp (β * a) (hg.toLp g))
      (∑ m ∈ s', c m • Gabor.translateLp (β * m) (hg.toLp g)),
      Lp.coeFn_smul (c a) (Gabor.translateLp (β * a) (hg.toLp g)),
      Gabor.coeFn_translateLp_toLp (β * a) hg, ih] with u h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]

private lemma tendsto_sum_Icc_of_hasSum_norm {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {v : ℤ → E} {s : E} (hv : HasSum v s) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), v n) atTop (𝓝 s) := by
  have hnat : Summable fun m : ℕ ↦ v (m : ℤ) := hv.summable.comp_injective Nat.cast_injective
  have hneg : Summable fun m : ℕ ↦ v (-(m + 1 : ℤ)) :=
    hv.summable.comp_injective fun _ _ h ↦ by omega
  have hfin : ∀ M : ℕ, (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), v n) =
      (∑ m ∈ Finset.range (M + 1), v (m : ℤ)) +
        ∑ m ∈ Finset.range M, v (-(m + 1 : ℤ)) := fun M ↦ by
    induction M with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
          insert (-((k + 1 : ℕ) : ℤ))
            (insert (((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
        Finset.sum_range_succ (fun m : ℕ ↦ v (m : ℤ)) (k + 1),
        Finset.sum_range_succ (fun m : ℕ ↦ v (-(m + 1 : ℤ))) k,
        show (-((k + 1 : ℕ) : ℤ)) = -((k : ℤ) + 1) by push_cast; ring]
      abel
  simp_rw [hfin, ← hv.tsum_eq, tsum_of_nat_of_neg_add_one hnat hneg]
  exact (hnat.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add
    hneg.hasSum.tendsto_sum_nat

private lemma memLp_two_and_mem_subspace_of_inShiftSpace_one {β : ℝ} {φ : ℝ → ℂ}
    (hφ : MemLp φ 2 volume) {g : ℝ → ℂ} (hg : InShiftSpace 1 β φ g) :
    ∃ hg₂ : MemLp g 2 volume,
      hg₂.toLp g ∈ shiftInvariantSubspaceLp β hφ ∧
        ∃ d : ℤ → ℂ, Summable (fun n : ℤ ↦ ‖d n‖) ∧
          HasSum (fun n : ℤ ↦ d n • Gabor.translateLp (β * n) (hφ.toLp φ)) (hg₂.toLp g) := by
  obtain ⟨d, hd1, hsum_pt⟩ := hg
  have hd_sum : Summable fun n : ℤ ↦ ‖d n‖ := by simpa using hd1.summable zero_lt_one
  let φLp := hφ.toLp φ
  have hvec_sum : Summable fun n : ℤ ↦ d n • Gabor.translateLp (β * n) φLp := by
    refine (hd_sum.mul_right ‖φLp‖).of_norm_bounded fun n ↦ ?_
    rw [norm_smul, (Gabor.translateLp (β * n)).norm_map]
  let uLp : Lp ℂ 2 (volume : Measure ℝ) := ∑' n : ℤ, d n • Gabor.translateLp (β * n) φLp
  have hu_mem : uLp ∈ shiftInvariantSubspaceLp β hφ :=
    (isClosed_shiftInvariantSubspaceLp β hφ).mem_of_tendsto hvec_sum.hasSum
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦
        Submodule.smul_mem _ _
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)))
  have hpartial_tend := tendsto_sum_Icc_of_hasSum_norm hvec_sum.hasSum
  have hpt_tend : ∀ t : ℝ, Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), d n * Gabor.translateFun (β * n) φ t)
      atTop (𝓝 (g t)) := fun t ↦
    tendsto_sum_Icc_of_hasSum_norm ((hsum_pt t).congr_fun fun n ↦ by rw [Gabor.translateFun_apply])
  obtain ⟨sub, hsub_mono, hsub_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hpartial_tend).exists_seq_tendsto_ae
  have hae_eq : (uLp : ℝ → ℂ) =ᵐ[volume] g := by
    have hae_all : ∀ᵐ t ∂(volume : Measure ℝ), ∀ k : ℕ,
        (⇑(∑ n ∈ Finset.Icc (-(sub k : ℤ)) (sub k : ℤ),
            d n • Gabor.translateLp (β * n) φLp) : ℝ → ℂ) t =
          ∑ n ∈ Finset.Icc (-(sub k : ℤ)) (sub k : ℤ),
            d n * Gabor.translateFun (β * n) φ t :=
      ae_all_iff.2 fun k ↦ coeFn_sum_translateLp_stab β hφ _ d
    filter_upwards [hsub_ae, hae_all] with t ht_u ht_sum
    have ht1 : Tendsto
        (fun k : ℕ ↦ ∑ n ∈ Finset.Icc (-(sub k : ℤ)) (sub k : ℤ),
          d n * Gabor.translateFun (β * n) φ t)
        atTop (𝓝 ((uLp : ℝ → ℂ) t)) :=
      ht_u.congr fun k ↦ ht_sum k
    have ht2 : Tendsto
        (fun k : ℕ ↦ ∑ n ∈ Finset.Icc (-(sub k : ℤ)) (sub k : ℤ),
          d n * Gabor.translateFun (β * n) φ t)
        atTop (𝓝 (g t)) :=
      (hpt_tend t).comp hsub_mono.tendsto_atTop
    exact tendsto_nhds_unique ht1 ht2
  have hg₂ : MemLp g 2 volume := (Lp.memLp uLp).ae_eq hae_eq
  have htoLp : hg₂.toLp g = uLp := Lp.ext (hg₂.coeFn_toLp.trans hae_eq.symm)
  exact ⟨hg₂, htoLp ▸ hu_mem, d, hd_sum, htoLp ▸ hvec_sum.hasSum⟩

/-- For $f \in V_\beta^1(\varphi^\sigma)$ ($\sigma > 0$), $f_\omega \in L^2(\mathbb{R})$. -/
theorem memLp_two_tensorProd_of_inShiftSpace_one {σ β : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℂ} (hf : InShiftSpace 1 β (gaussianPhi σ) f) (ω : ℝ) :
    MemLp (tensorProd f ω) 2 volume :=
  (memLp_two_and_mem_subspace_of_inShiftSpace_one (memLp_two_tensorProd_gaussianPhi hσ ω)
    (inShiftSpace_one_tensorProd hσ hf ω)).1

/-- For $f \in V_\beta^1(\varphi^\sigma)$ ($\sigma > 0$), the $L^2$-class of $f_\omega$ lies in
$V_{\beta/2}^2(\varphi^\sigma_\omega)$. -/
theorem tensorProd_toLp_mem_shiftInvariantSubspaceLp {σ β : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℂ} (hf : InShiftSpace 1 β (gaussianPhi σ) f) (ω : ℝ) :
    (memLp_two_tensorProd_of_inShiftSpace_one hσ hf ω).toLp (tensorProd f ω) ∈
      shiftInvariantSubspaceLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) :=
  (memLp_two_and_mem_subspace_of_inShiftSpace_one (memLp_two_tensorProd_gaussianPhi hσ ω)
    (inShiftSpace_one_tensorProd hσ hf ω)).2.1

/-- Explicit RKHS $L^\infty$-vs-$L^2$ constant for $V_{\beta/2}^2(\varphi^\sigma_\omega)$:
`rkhsTensorConst σ β ω = √(tensorGaussianRieszUpperBound σ β ω) * √2 * e^{ω²/(4σ²)} *
stabilityConst σ β`. -/
def rkhsTensorConst (σ β ω : ℝ) : ℝ :=
  Real.sqrt (tensorGaussianRieszUpperBound σ β ω) * Real.sqrt 2 *
    Real.exp (ω ^ 2 / (4 * σ ^ 2)) * stabilityConst σ β

theorem rkhsTensorConst_def (σ β ω : ℝ) :
    rkhsTensorConst σ β ω =
      Real.sqrt (tensorGaussianRieszUpperBound σ β ω) * Real.sqrt 2 *
        Real.exp (ω ^ 2 / (4 * σ ^ 2)) * stabilityConst σ β := by
  unfold rkhsTensorConst; rfl

/-- Summability and uniform upper bound for the translated dual-tensor-Gaussian series
$\sum_{n \in \mathbb{Z}} |T_{(\beta/2)n}\widetilde{\varphi^\sigma_\omega}(t)| \le
\sqrt{2} e^{\omega^2/(4\sigma^2)} C(\sigma, \beta)$. -/
theorem tsum_norm_translate_dualTensorGaussian_le {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (ω t : ℝ) :
    Summable (fun n : ℤ ↦ ‖Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t‖) ∧
      (∑' n : ℤ, ‖Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t‖) ≤
        Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * stabilityConst σ β := by
  obtain ⟨_, _, hC⟩ :=
    (memWienerShiftSpace_fourierInv_tensorDualLambda hσ hβ).summable_shift_scaled (half_pos hβ)
  let κ : ℝ := Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2))
  have hκ0 : 0 ≤ κ := by dsimp only [κ]; positivity
  have hterm_eq : ∀ n : ℤ,
      ‖Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t‖ =
        κ * ‖Gabor.translateFun (β / 2 * n) (𝓕⁻ (tensorDualLambda σ β)) (t - ω / 2)‖ := fun n ↦ by
    rw [Gabor.translateFun_apply, dualTensorGaussian_def, Gabor.translateFun_apply,
      Gabor.translateFun_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0,
      show t - β / 2 * (n : ℝ) - ω / 2 = t - ω / 2 - β / 2 * (n : ℝ) by ring]
  have hshift_sum : Summable fun n : ℤ ↦
      ‖Gabor.translateFun (β / 2 * n) (𝓕⁻ (tensorDualLambda σ β)) (t - ω / 2)‖ := by
    have hcomp : ((fun k : ℤ ↦ ‖𝓕⁻ (tensorDualLambda σ β) ((t - ω / 2) + β / 2 * (k : ℝ))‖) ∘
          Equiv.neg ℤ) =
        fun n : ℤ ↦ ‖Gabor.translateFun (β / 2 * n) (𝓕⁻ (tensorDualLambda σ β)) (t - ω / 2)‖ := by
      funext n; simp [Function.comp_apply, Gabor.translateFun_apply, sub_eq_add_neg]
    rw [← hcomp]; exact (Equiv.neg ℤ).summable_iff.mpr (hC (t - ω / 2)).1
  simp_rw [hterm_eq]
  refine ⟨hshift_sum.mul_left κ, tsum_mul_left.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left
    (le_ciSup (bddAbove_stabilityConst hσ hβ) (t - ω / 2)) hκ0

private def tensorDiffSub {σ β : ℝ} (hσ : 0 < σ) (ω : ℝ) {f h : ℝ → ℂ}
    (hf : InShiftSpace 1 β (gaussianPhi σ) f) (hh : InShiftSpace 1 β (gaussianPhi σ) h) :
    shiftInvariantSubspaceLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) :=
  ⟨(memLp_two_tensorProd_of_inShiftSpace_one hσ hf ω).toLp (tensorProd f ω) -
      (memLp_two_tensorProd_of_inShiftSpace_one hσ hh ω).toLp (tensorProd h ω),
    Submodule.sub_mem _ (tensorProd_toLp_mem_shiftInvariantSubspaceLp hσ hf ω)
      (tensorProd_toLp_mem_shiftInvariantSubspaceLp hσ hh ω)⟩

private lemma inner_shiftBasisLp_sub_eq {σ β : ℝ} (hσ : 0 < σ) (ω : ℝ)
    {f h : ℝ → ℂ} (hf : InShiftSpace 1 β (gaussianPhi σ) f)
    (hh : InShiftSpace 1 β (gaussianPhi σ) h) (n : ℤ) :
    (∫ u : ℝ, tensorProd f ω u *
        star (Gabor.translateFun (β / 2 * n) (tensorProd (gaussianPhi σ) ω) u)) -
      (∫ u : ℝ, tensorProd h ω u *
        star (Gabor.translateFun (β / 2 * n) (tensorProd (gaussianPhi σ) ω) u)) =
      ⟪shiftBasisLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) n,
        tensorDiffSub hσ ω hf hh⟫_ℂ := by
  let hφw := memLp_two_tensorProd_gaussianPhi hσ ω
  let fLp := (memLp_two_tensorProd_of_inShiftSpace_one hσ hf ω).toLp (tensorProd f ω)
  let hLp := (memLp_two_tensorProd_of_inShiftSpace_one hσ hh ω).toLp (tensorProd h ω)
  have hcoe_diff : ((fLp - hLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun u ↦ tensorProd f ω u - tensorProd h ω u := by
    filter_upwards [Lp.coeFn_sub fLp hLp,
      (memLp_two_tensorProd_of_inShiftSpace_one hσ hf ω).coeFn_toLp,
      (memLp_two_tensorProd_of_inShiftSpace_one hσ hh ω).coeFn_toLp] with u h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hcoe_phi := Gabor.coeFn_translateLp_toLp (β / 2 * n) hφw
  have hint_f : Integrable (fun u : ℝ ↦ tensorProd f ω u *
      star (Gabor.translateFun (β / 2 * n) (tensorProd (gaussianPhi σ) ω) u)) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (Gabor.translateLp (β / 2 * n) (hφw.toLp _)) fLp).congr <| by
      filter_upwards [hcoe_phi,
        (memLp_two_tensorProd_of_inShiftSpace_one hσ hf ω).coeFn_toLp] with u hp hf'
      rw [RCLike.inner_apply (𝕜 := ℂ), hp, hf', starRingEnd_apply, mul_comm]
  have hint_h : Integrable (fun u : ℝ ↦ tensorProd h ω u *
      star (Gabor.translateFun (β / 2 * n) (tensorProd (gaussianPhi σ) ω) u)) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (Gabor.translateLp (β / 2 * n) (hφw.toLp _)) hLp).congr <| by
      filter_upwards [hcoe_phi,
        (memLp_two_tensorProd_of_inShiftSpace_one hσ hh ω).coeFn_toLp] with u hp hh'
      rw [RCLike.inner_apply (𝕜 := ℂ), hp, hh', starRingEnd_apply, mul_comm]
  change _ = ⟪Gabor.translateLp (β / 2 * n) (hφw.toLp _), fLp - hLp⟫_ℂ
  rw [← integral_sub hint_f hint_h, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hcoe_phi, hcoe_diff] with u hp hd
  rw [RCLike.inner_apply (𝕜 := ℂ), hp, hd, starRingEnd_apply]; ring

/-- Reproducing-kernel $L^\infty$-vs-$L^2$ inequality for tensor products: for
$f, h \in V_\beta^1(\varphi^\sigma)$,
$\|f_\omega - h_\omega\|_{L^\infty(\mathbb{R})} \le c(\sigma, \beta, \omega)
\|f_\omega - h_\omega\|_{L^2(\mathbb{R})}$. -/
theorem rkhs_linfNormOn_tensorProd_sub_le {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ω : ℝ)
    {f h : ℝ → ℂ} (hf : InShiftSpace 1 β (gaussianPhi σ) f)
    (hh : InShiftSpace 1 β (gaussianPhi σ) h) :
    linfNormOn Set.univ (fun t ↦ tensorProd f ω t - tensorProd h ω t) ≤
      rkhsTensorConst σ β ω *
        ‖(memLp_two_tensorProd_of_inShiftSpace_one hσ hf ω).toLp (tensorProd f ω) -
          (memLp_two_tensorProd_of_inShiftSpace_one hσ hh ω).toLp (tensorProd h ω)‖ := by
  let diffSub := tensorDiffSub hσ ω hf hh
  let diffLp : Lp ℂ 2 (volume : Measure ℝ) := diffSub.1
  have hf_tp := prop_invariance_tensor_product hσ hβ (inShiftSpace_one_imp_two_and_top hf).2 ω
  have hh_tp := prop_invariance_tensor_product hσ hβ (inShiftSpace_one_imp_two_and_top hh).2 ω
  have hframe := (isRieszBasis_tensorProd_gaussianPhi hσ hβ ω).isHilbertFrame
  refine linfNormOn_le Set.univ_nonempty fun t _ ↦ ?_
  have hsum_inner : HasSum (fun n : ℤ ↦
      ⟪shiftBasisLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) n, diffSub⟫_ℂ *
        Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t)
      (tensorProd f ω t - tensorProd h ω t) :=
    ((hasSum_biorthogonal_tensorProd_gaussianPhi hσ hβ ω hf_tp t).sub
      (hasSum_biorthogonal_tensorProd_gaussianPhi hσ hβ ω hh_tp t)).congr_fun fun n ↦ by
      rw [← sub_mul, inner_shiftBasisLp_sub_eq hσ ω hf hh n]
  have hbessel_s := hframe.isBesselFamily.summable diffSub
  have hbessel_bd := hframe.isBesselFamily.tsum_le diffSub
  have hbessel_sqrt : ∀ n : ℤ,
      ‖⟪shiftBasisLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) n, diffSub⟫_ℂ‖ ≤
        Real.sqrt (tensorGaussianRieszUpperBound σ β ω) * ‖diffLp‖ := fun n ↦ by
    have h0 := Real.sqrt_le_sqrt
      ((hbessel_s.le_tsum n fun _ _ ↦ sq_nonneg _).trans hbessel_bd)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hframe.isBesselFamily.nonneg,
      Real.sqrt_sq (norm_nonneg _)] at h0
  obtain ⟨hdual_sum, hdual_le⟩ := tsum_norm_translate_dualTensorGaussian_le hσ hβ ω t
  have hmaj_sum := hdual_sum.mul_left (Real.sqrt (tensorGaussianRieszUpperBound σ β ω) * ‖diffLp‖)
  have hterm_bd : ∀ n : ℤ,
      ‖⟪shiftBasisLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) n, diffSub⟫_ℂ *
          Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t‖ ≤
        (Real.sqrt (tensorGaussianRieszUpperBound σ β ω) * ‖diffLp‖) *
          ‖Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t‖ := fun n ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbessel_sqrt n) (norm_nonneg _)
  rw [← hsum_inner.tsum_eq]
  have hs_norm := hsum_inner.summable.norm
  calc ‖∑' n : ℤ, ⟪shiftBasisLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) n, diffSub⟫_ℂ *
          Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t‖
      ≤ ∑' n : ℤ, ‖⟪shiftBasisLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) n, diffSub⟫_ℂ *
          Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t‖ :=
        norm_tsum_le_tsum_norm hs_norm
    _ ≤ (Real.sqrt (tensorGaussianRieszUpperBound σ β ω) * ‖diffLp‖) *
          ∑' n : ℤ, ‖Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t‖ :=
        (hs_norm.tsum_le_tsum hterm_bd hmaj_sum).trans_eq tsum_mul_left
    _ ≤ (Real.sqrt (tensorGaussianRieszUpperBound σ β ω) * ‖diffLp‖) *
          (Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * stabilityConst σ β) :=
        mul_le_mul_of_nonneg_left hdual_le (by positivity)
    _ = rkhsTensorConst σ β ω * ‖diffLp‖ := by rw [rkhsTensorConst_def]; ring

/-! ### 2. Global $L^2$-Stability of Tensor Products (`cor:tensor_stability`) -/

/-- Integrability and Plancherel identity for spectrogram slices $t \mapsto |\mathcal{G}_\sigma f
(x, t)|^2$ when $f \in V_\beta^\infty(\varphi^\sigma)$. -/
theorem integrable_spectrogram_slice_of_inShiftSpace_top {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f : ℝ → ℂ} (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) (x : ℝ) :
    Integrable (fun t : ℝ ↦ ‖gaborTransform σ f x t‖ ^ 2) volume ∧
      (∫ t : ℝ, ‖gaborTransform σ f x t‖ ^ 2) =
        ∫ u : ℝ, ‖f u‖ ^ 2 * ‖gaussianPhi σ (u - x)‖ ^ 2 := by
  obtain ⟨hf_cont, M, hM0, hf_bd⟩ := continuous_and_bdd_of_inShiftSpace_top hσ hβ hf
  have hint_prod : Integrable (fun u : ℝ ↦ f u * star (gaussianPhi σ (u - x))) volume := by
    have hdom : Integrable (fun u : ℝ ↦ M * ‖gaussianPhi σ (u - x)‖) volume :=
      ((integrable_gaussianPhi hσ).norm.comp_sub_right x).const_mul M
    refine hdom.mono'
      (hf_cont.aestronglyMeasurable.mul (continuous_star.comp ((continuous_gaussianPhi σ).comp
        (continuous_id.sub continuous_const))).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (hf_bd u) (norm_nonneg _)
  let hh₂ := memLp_two_mul_star_shift hf_cont.aestronglyMeasurable hf_bd
    (memLp_two_gaussianPhi hσ) x
  let uLp := hh₂.toLp (fun u : ℝ ↦ f u * star (gaussianPhi σ (u - x)))
  let FLp := Lp.fourierTransformₗᵢ ℝ ℂ uLp
  have hstft_eq : ∀ t : ℝ, gaborTransform σ f x t =
      𝓕 (fun u : ℝ ↦ f u * star (gaussianPhi σ (u - x))) t := fun t ↦ by
    rw [gaborTransform_apply, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have hexp : Complex.exp (((-2 * Real.pi * (t * u) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp]; ring
  have hae_ft : (FLp : ℝ → ℂ) =ᵐ[volume] gaborTransform σ f x := by
    filter_upwards [hint_prod.coeFn_fourier_toLp hh₂] with t ht
    have h1 : (FLp : ℝ → ℂ) t = 𝓕 (fun u : ℝ ↦ f u * star (gaussianPhi σ (u - x))) t := ht
    rw [h1, hstft_eq t]
  have hint_sq : Integrable (fun t : ℝ ↦ ‖gaborTransform σ f x t‖ ^ 2) volume :=
    (Lp.memLp FLp).norm.integrable_sq.congr (hae_ft.mono fun t ht ↦ congrArg (‖·‖ ^ 2) ht)
  have hlp_norm_sq : ∀ v : Lp ℂ 2 (volume : Measure ℝ), ‖v‖ ^ 2 = ∫ a : ℝ, ‖(v : ℝ → ℂ) a‖ ^ 2 :=
    fun v ↦ by
      have hre : ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
      rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
      exact integral_congr_ae (.of_forall fun a ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (v a))
  have hplanch : ‖FLp‖ ^ 2 = ‖uLp‖ ^ 2 := by rw [(Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]
  rw [hlp_norm_sq FLp, hlp_norm_sq uLp] at hplanch
  refine ⟨hint_sq, ?_⟩
  have hlhs : (∫ a : ℝ, ‖(FLp : ℝ → ℂ) a‖ ^ 2) = ∫ t : ℝ, ‖gaborTransform σ f x t‖ ^ 2 :=
    integral_congr_ae (hae_ft.mono fun t ht ↦ congrArg (‖·‖ ^ 2) ht)
  have hrhs : (∫ a : ℝ, ‖(uLp : ℝ → ℂ) a‖ ^ 2) =
      ∫ u : ℝ, ‖f u‖ ^ 2 * ‖gaussianPhi σ (u - x)‖ ^ 2 := by
    refine integral_congr_ae (hh₂.coeFn_toLp.mono fun u hu ↦ ?_)
    have h1 : (uLp : ℝ → ℂ) u = f u * star (gaussianPhi σ (u - x)) := hu
    change ‖(uLp : ℝ → ℂ) u‖ ^ 2 = ‖f u‖ ^ 2 * ‖gaussianPhi σ (u - x)‖ ^ 2
    rw [h1, norm_mul, norm_star, mul_pow]
  exact hlhs.symm.trans (hplanch.trans hrhs)

private lemma summable_spectrogram_l1_of_inShiftSpace_one {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f : ℝ → ℂ} (hf : InShiftSpace 1 β (gaussianPhi σ) f) :
    Summable fun n : ℤ ↦ ∫ t : ℝ, ‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 := by
  have hf_top := (inShiftSpace_one_imp_two_and_top hf).2
  obtain ⟨hf₂, _, _⟩ :=
    memLp_two_and_mem_subspace_of_inShiftSpace_one (memLp_two_gaussianPhi hσ) hf
  have hf_sq_int : Integrable (fun u : ℝ ↦ ‖f u‖ ^ 2) volume := hf₂.norm.integrable_sq
  have hσ' : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hβ' : 0 < β / 2 := half_pos hβ
  obtain ⟨Mφ, hMφ0, hMφ⟩ := (memWienerShiftSpace_gaussianPhi_stab hσ').summable_shift_scaled hβ'
  have hphi_sq : ∀ x : ℝ, ‖gaussianPhi σ x‖ ^ 2 = ‖gaussianPhi (σ / Real.sqrt 2) x‖ := fun x ↦ by
    rw [norm_gaussianPhi, norm_gaussianPhi, ← Real.exp_nat_mul,
      div_pow σ (Real.sqrt 2) 2, Real.sq_sqrt zero_le_two]
    congr 1; push_cast; field_simp [hσ.ne']
  have hsum_phi_le : ∀ (s : Finset ℤ) (u : ℝ),
      (∑ n ∈ s, ‖gaussianPhi σ (u - β / 2 * n)‖ ^ 2) ≤ Mφ := fun s u ↦ by
    have hcomp : ((fun k : ℤ ↦ ‖gaussianPhi (σ / Real.sqrt 2) (u + β / 2 * (k : ℝ))‖) ∘
          Equiv.neg ℤ) =
        fun n : ℤ ↦ ‖gaussianPhi (σ / Real.sqrt 2) (u - β / 2 * (n : ℝ))‖ := by
      funext n; simp [Function.comp_apply, sub_eq_add_neg]
    have hs : Summable fun n : ℤ ↦ ‖gaussianPhi (σ / Real.sqrt 2) (u - β / 2 * (n : ℝ))‖ := by
      rw [← hcomp]; exact (Equiv.neg ℤ).summable_iff.mpr (hMφ u).1
    have ht : (∑' n : ℤ, ‖gaussianPhi (σ / Real.sqrt 2) (u - β / 2 * (n : ℝ))‖) =
        ∑' k : ℤ, ‖gaussianPhi (σ / Real.sqrt 2) (u + β / 2 * (k : ℝ))‖ := by
      rw [← (Equiv.neg ℤ).tsum_eq]
      exact tsum_congr fun n ↦ by simp [sub_eq_add_neg]
    simp_rw [hphi_sq]
    exact (hs.sum_le_tsum s fun _ _ ↦ norm_nonneg _).trans (ht ▸ (hMφ u).2)
  refine summable_of_sum_le (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (c := Mφ * ∫ u : ℝ, ‖f u‖ ^ 2) fun s ↦ ?_
  have hslice : ∀ n : ℤ, (∫ t : ℝ, ‖gaborTransform σ f (β / 2 * n) t‖ ^ 2) =
      ∫ u : ℝ, ‖f u‖ ^ 2 * ‖gaussianPhi σ (u - β / 2 * n)‖ ^ 2 :=
    fun n ↦ (integrable_spectrogram_slice_of_inShiftSpace_top hσ hβ hf_top (β / 2 * n)).2
  have hint_n : ∀ n ∈ s,
      Integrable (fun u : ℝ ↦ ‖f u‖ ^ 2 * ‖gaussianPhi σ (u - β / 2 * n)‖ ^ 2) volume := by
    intro n _
    refine hf_sq_int.mono'
      (hf_sq_int.aestronglyMeasurable.mul
        ((((continuous_gaussianPhi σ).comp
          (continuous_id.sub continuous_const)).norm.pow 2).aestronglyMeasurable))
      (Eventually.of_forall fun u ↦ ?_)
    have hp1 : ‖gaussianPhi σ (u - β / 2 * n)‖ ^ 2 ≤ 1 := by
      rw [hphi_sq, norm_gaussianPhi]
      exact Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (sq_nonneg _) hp1
  have hsum_int : Integrable
        (fun u : ℝ ↦ ∑ n ∈ s, ‖f u‖ ^ 2 * ‖gaussianPhi σ (u - β / 2 * n)‖ ^ 2) volume ∧
      (∑ n ∈ s, ∫ u : ℝ, ‖f u‖ ^ 2 * ‖gaussianPhi σ (u - β / 2 * n)‖ ^ 2) =
        ∫ u : ℝ, ∑ n ∈ s, ‖f u‖ ^ 2 * ‖gaussianPhi σ (u - β / 2 * n)‖ ^ 2 := by
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero _ _ _, by simp⟩
    | cons a s' _ ih =>
      have hi_a := hint_n a (Finset.mem_cons_self a s')
      obtain ⟨hi_s', heq_s'⟩ := ih fun n hn ↦ hint_n n (Finset.mem_cons_of_mem hn)
      simp only [Finset.sum_cons]
      exact ⟨hi_a.add hi_s', by rw [heq_s', ← integral_add hi_a hi_s']⟩
  simp_rw [hslice]
  rw [hsum_int.2]
  refine (integral_mono hsum_int.1 (hf_sq_int.const_mul Mφ) fun u ↦ ?_).trans_eq
    (integral_const_mul Mφ _)
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (hsum_phi_le s u) (sq_nonneg _)

/-- For $f, h \in V_\beta^1(\varphi^\sigma)$, the sequence of $L^1$ spectrogram slice differences
$(\||\mathcal{G}_\sigma f(\frac{\beta}{2}n, \cdot)|^2 - |\mathcal{G}_\sigma h(\frac{\beta}{2}n,
\cdot)|^2\|_{L^1(\mathbb{R})})_{n \in \mathbb{Z}}$ is square-summable (so `mixedNorm (β / 2) 2`
is genuinely finite, not `tsum` junk `0`). -/
theorem summable_spectrogram_diff_sq_of_inShiftSpace_one {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f h : ℝ → ℂ} (hf : InShiftSpace 1 β (gaussianPhi σ) f)
    (hh : InShiftSpace 1 β (gaussianPhi σ) h) :
    Summable fun n : ℤ ↦
      (∫ t : ℝ, ‖(((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 -
        ‖gaborTransform σ h (β / 2 * n) t‖ ^ 2) : ℝ) : ℂ)‖) ^ (2 : ℝ) := by
  have hf_top := (inShiftSpace_one_imp_two_and_top hf).2
  have hh_top := (inShiftSpace_one_imp_two_and_top hh).2
  let d : ℤ → ℝ := fun n ↦
    ∫ t : ℝ, ‖(((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 -
      ‖gaborTransform σ h (β / 2 * n) t‖ ^ 2) : ℝ) : ℂ)‖
  have hd_nonneg : ∀ n : ℤ, 0 ≤ d n := fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hd_le : ∀ n : ℤ, d n ≤
      (∫ t : ℝ, ‖gaborTransform σ f (β / 2 * n) t‖ ^ 2) +
        (∫ t : ℝ, ‖gaborTransform σ h (β / 2 * n) t‖ ^ 2) := fun n ↦ by
    have hint_f := (integrable_spectrogram_slice_of_inShiftSpace_top hσ hβ hf_top (β / 2 * n)).1
    have hint_h := (integrable_spectrogram_slice_of_inShiftSpace_top hσ hβ hh_top (β / 2 * n)).1
    have hpt : ∀ t : ℝ,
        ‖(((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 -
            ‖gaborTransform σ h (β / 2 * n) t‖ ^ 2) : ℝ) : ℂ)‖ ≤
          ‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 + ‖gaborTransform σ h (β / 2 * n) t‖ ^ 2 :=
      fun t ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
    have hint_d : Integrable (fun t : ℝ ↦
        ‖(((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 -
          ‖gaborTransform σ h (β / 2 * n) t‖ ^ 2) : ℝ) : ℂ)‖) volume := by
      have hmeas_f := (hint_f.aestronglyMeasurable.sub hint_h.aestronglyMeasurable)
      exact (hint_f.add hint_h).mono'
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas_f).norm
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t)
    exact (integral_mono hint_d (hint_f.add hint_h) hpt).trans_eq (integral_add hint_f hint_h)
  have hd_sum1 : Summable d :=
    ((summable_spectrogram_l1_of_inShiftSpace_one hσ hβ hf).add
      (summable_spectrogram_l1_of_inShiftSpace_one hσ hβ hh)).of_nonneg_of_le hd_nonneg hd_le
  have hd_lp1 : Memℓp d 1 := by
    rw [memℓp_gen_iff zero_lt_one]
    exact hd_sum1.congr fun n ↦ by rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg
      (hd_nonneg n)]
  have hd_lp2 : Memℓp d 2 := hd_lp1.of_exponent_ge (by norm_num)
  have hs2 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hd_lp2
  exact hs2.congr fun n ↦ by
    rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (hd_nonneg n)]

/-- Global $L^2$-stability of tensor products: for
$f, h \in V_\beta^1(\varphi^\sigma)$ and $\omega \in \mathbb{R}$,
$\|f_\omega - h_\omega\|_{L^2(\mathbb{R})}^2 \le \frac{1}{A(\sigma, \beta, \omega)}
\||\mathcal{G}_\sigma f|^2 - |\mathcal{G}_\sigma h|^2\|_{\beta/2, 2}^2$, where
$A(\sigma, \beta, \omega)$ is `tensorGaussianRieszLowerBound σ β ω`. -/
theorem cor_tensor_stability {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ω : ℝ)
    {f h : ℝ → ℂ} (hf : InShiftSpace 1 β (gaussianPhi σ) f)
    (hh : InShiftSpace 1 β (gaussianPhi σ) h) :
    ‖(memLp_two_tensorProd_of_inShiftSpace_one hσ hf ω).toLp (tensorProd f ω) -
        (memLp_two_tensorProd_of_inShiftSpace_one hσ hh ω).toLp (tensorProd h ω)‖ ^ 2 ≤
      (1 / tensorGaussianRieszLowerBound σ β ω) *
        mixedNorm (β / 2) 2
          (fun x t ↦ (((‖gaborTransform σ f x t‖ ^ 2 -
            ‖gaborTransform σ h x t‖ ^ 2) : ℝ) : ℂ)) ^ 2 := by
  let diffSub := tensorDiffSub hσ ω hf hh
  let diffLp : Lp ℂ 2 (volume : Measure ℝ) := diffSub.1
  have hframe := (isRieszBasis_tensorProd_gaussianPhi hσ hβ ω).isHilbertFrame
  have hframe_iff := isHilbertFrame_iff.mp hframe
  have hA_pos : 0 < tensorGaussianRieszLowerBound σ β ω := hframe_iff.1
  have hlower : tensorGaussianRieszLowerBound σ β ω * ‖diffLp‖ ^ 2 ≤
      ∑' n : ℤ, ‖⟪shiftBasisLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) n, diffSub⟫_ℂ‖ ^ 2 :=
    (hframe_iff.2.2 diffSub).2.1
  have hf_top := (inShiftSpace_one_imp_two_and_top hf).2
  have hh_top := (inShiftSpace_one_imp_two_and_top hh).2
  obtain ⟨hf_cont, Mf, _, hf_bd⟩ := continuous_and_bdd_of_inShiftSpace_top hσ hβ hf_top
  obtain ⟨hh_cont, Mh, _, hh_bd⟩ := continuous_and_bdd_of_inShiftSpace_top hσ hβ hh_top
  have hinner_le : ∀ n : ℤ,
      ‖⟪shiftBasisLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) n, diffSub⟫_ℂ‖ ≤
        ∫ t : ℝ, ‖(((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 -
          ‖gaborTransform σ h (β / 2 * n) t‖ ^ 2) : ℝ) : ℂ)‖ := fun n ↦ by
    have hinner_eq : ⟪shiftBasisLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) n, diffSub⟫_ℂ =
        𝓕 (fun t : ℝ ↦ ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ)) ω -
          𝓕 (fun t : ℝ ↦ ((‖gaborTransform σ h (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ)) ω := by
      rw [prop_fourier_identity_gaussian hσ hf_cont.aestronglyMeasurable hf_bd (β / 2 * n) ω,
        prop_fourier_identity_gaussian hσ hh_cont.aestronglyMeasurable hh_bd (β / 2 * n) ω,
        inner_shiftBasisLp_sub_eq hσ ω hf hh n]
    have hint_gf : Integrable (fun t : ℝ ↦ ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ))
        volume :=
      (integrable_spectrogram_slice_of_inShiftSpace_top hσ hβ hf_top (β / 2 * n)).1.ofReal
    have hint_gh : Integrable (fun t : ℝ ↦ ((‖gaborTransform σ h (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ))
        volume :=
      (integrable_spectrogram_slice_of_inShiftSpace_top hσ hβ hh_top (β / 2 * n)).1.ofReal
    have hint_exp : ∀ {G : ℝ → ℂ}, Integrable G volume →
        Integrable (fun t : ℝ ↦
          Complex.exp (((-2 * Real.pi * (ω * t) : ℝ) : ℂ) * Complex.I) • G t) volume :=
      fun {G} hG ↦ by
        have hcont_e : Continuous fun t : ℝ ↦
            Complex.exp (((-2 * Real.pi * (ω * t) : ℝ) : ℂ) * Complex.I) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const)
        refine hG.norm.mono' (hcont_e.aestronglyMeasurable.smul hG.aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ ?_)
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hinner_eq, Real.fourier_eq', Real.fourier_eq']
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← integral_sub (hint_exp hint_gf) (hint_exp hint_gh)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt_eq : ∀ t : ℝ,
        ‖Complex.exp (((-2 * Real.pi * (ω * t) : ℝ) : ℂ) * Complex.I) •
            (((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ)) -
          Complex.exp (((-2 * Real.pi * (ω * t) : ℝ) : ℂ) * Complex.I) •
            (((‖gaborTransform σ h (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ))‖ =
          ‖(((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 -
            ‖gaborTransform σ h (β / 2 * n) t‖ ^ 2) : ℝ) : ℂ)‖ := fun t ↦ by
      rw [← smul_sub, smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.ofReal_sub]
    simp_rw [hpt_eq]; exact le_rfl
  have hs_rhs := summable_spectrogram_diff_sq_of_inShiftSpace_one hσ hβ hf hh
  have hs_lhs := hframe.isBesselFamily.summable diffSub
  have htsum_le : (∑' n : ℤ,
        ‖⟪shiftBasisLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω) n, diffSub⟫_ℂ‖ ^ 2) ≤
      ∑' n : ℤ, (∫ t : ℝ, ‖(((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 -
        ‖gaborTransform σ h (β / 2 * n) t‖ ^ 2) : ℝ) : ℂ)‖) ^ (2 : ℝ) := by
    refine hs_lhs.tsum_le_tsum (fun n ↦ ?_) hs_rhs
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) (hinner_le n) 2
  have hmixed_sq : mixedNorm (β / 2) 2
      (fun x t ↦ (((‖gaborTransform σ f x t‖ ^ 2 -
        ‖gaborTransform σ h x t‖ ^ 2) : ℝ) : ℂ)) ^ 2 =
      ∑' n : ℤ, (∫ t : ℝ, ‖(((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 -
        ‖gaborTransform σ h (β / 2 * n) t‖ ^ 2) : ℝ) : ℂ)‖) ^ (2 : ℝ) := by
    rw [mixedNorm_two]
    have hnn : 0 ≤ ∑' n : ℤ, (∫ t : ℝ, ‖(((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 -
        ‖gaborTransform σ h (β / 2 * n) t‖ ^ 2) : ℝ) : ℂ)‖) ^ (2 : ℝ) :=
      tsum_nonneg fun _ ↦ by positivity
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn,
      show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [hmixed_sq, one_div, le_inv_mul_iff₀ hA_pos]
  exact hlower.trans htsum_le

/-- The reduced lower bound
$A_{\mathrm{paper}}(\sigma, \beta, \omega) = \frac{\sigma}{\sqrt{2}}
\varphi^\sigma(\omega)\vartheta_3(\frac{\pi}{2}, \varphi^\sigma(\frac{\beta}{2}))$,
satisfying `0 < A_paper ≤ √π * A_paper = tensorGaussianRieszLowerBound σ β ω`. -/
def tensorGaussianRieszLowerBoundPaper (σ β ω : ℝ) : ℝ :=
  (σ / Real.sqrt 2) * (gaussianPhi σ ω).re *
    (jacobiTheta3 ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re

theorem tensorGaussianRieszLowerBoundPaper_def (σ β ω : ℝ) :
    tensorGaussianRieszLowerBoundPaper σ β ω =
      (σ / Real.sqrt 2) * (gaussianPhi σ ω).re *
        (jacobiTheta3 ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re := by
  unfold tensorGaussianRieszLowerBoundPaper; rfl

/-- Global $L^2$-stability of tensor products with the reduced lower bound
$A_{\mathrm{paper}}(\sigma, \beta, \omega)$ (which also holds since $\sqrt{\pi} \ge 1$, so
$1 / A \le 1 / A_{\mathrm{paper}}$). -/
theorem cor_tensor_stability_paper_const {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ω : ℝ)
    {f h : ℝ → ℂ} (hf : InShiftSpace 1 β (gaussianPhi σ) f)
    (hh : InShiftSpace 1 β (gaussianPhi σ) h) :
    ‖(memLp_two_tensorProd_of_inShiftSpace_one hσ hf ω).toLp (tensorProd f ω) -
        (memLp_two_tensorProd_of_inShiftSpace_one hσ hh ω).toLp (tensorProd h ω)‖ ^ 2 ≤
      (1 / tensorGaussianRieszLowerBoundPaper σ β ω) *
        mixedNorm (β / 2) 2
          (fun x t ↦ (((‖gaborTransform σ f x t‖ ^ 2 -
            ‖gaborTransform σ h x t‖ ^ 2) : ℝ) : ℂ)) ^ 2 := by
  have hc0 : 0 < Real.exp (-β ^ 2 / (8 * σ ^ 2)) := Real.exp_pos _
  have hc1 : Real.exp (-β ^ 2 / (8 * σ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (by positivity))
  have hth_pos := jacobiTheta3_real_re_pos hc0 hc1 (Real.pi / 2)
  have hAp_pos : 0 < tensorGaussianRieszLowerBoundPaper σ β ω := by
    rw [tensorGaussianRieszLowerBoundPaper_def]
    exact mul_pos (mul_pos (div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)) (gaussianPhi_re_pos σ ω))
      hth_pos
  have hsqrt_pi : 1 ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt zero_le_one Real.pi_pos.le]
    linarith [Real.two_le_pi]
  have hle_A : tensorGaussianRieszLowerBoundPaper σ β ω ≤ tensorGaussianRieszLowerBound σ β ω := by
    have hrel : tensorGaussianRieszLowerBound σ β ω =
        Real.sqrt Real.pi * tensorGaussianRieszLowerBoundPaper σ β ω := by
      rw [tensorGaussianRieszLowerBound_def, tensorGaussianRieszLowerBoundPaper_def]; ring
    rw [hrel]
    exact le_mul_of_one_le_left hAp_pos.le hsqrt_pi
  refine (cor_tensor_stability hσ hβ ω hf hh).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [one_div, one_div]
  exact inv_anti₀ hAp_pos hle_A

/-! ### 3. Positivity and Quantitative Bounds on $C(\sigma, \beta)$ -/

/-- Uniform boundedness above of the shift-sum family defining `stabilityConst σ β`. -/
theorem stabilityConst_bddAbove {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    BddAbove (Set.range fun p : ℝ ↦
      ∑' n : ℤ, ‖Gabor.translateFun (β / 2 * n) (𝓕⁻ (tensorDualLambda σ β)) p‖) :=
  bddAbove_stabilityConst hσ hβ

/-- Strict positivity $C(\sigma, \beta) > 0$ for all $\sigma, \beta > 0$, ensuring division by
$C(\sigma, \beta)$ in the global stability estimate is non-degenerate. -/
theorem stabilityConst_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    0 < stabilityConst σ β := by
  by_contra hle
  have hnonpos : stabilityConst σ β ≤ 0 := not_lt.mp hle
  have hzero_inv : ∀ p : ℝ, 𝓕⁻ (tensorDualLambda σ β) p = 0 := fun p ↦ by
    obtain ⟨_, _, hC⟩ :=
      (memWienerShiftSpace_fourierInv_tensorDualLambda hσ hβ).summable_shift_scaled (half_pos hβ)
    have hshift_sum : Summable fun n : ℤ ↦
        ‖Gabor.translateFun (β / 2 * n) (𝓕⁻ (tensorDualLambda σ β)) p‖ := by
      have hcomp : ((fun k : ℤ ↦ ‖𝓕⁻ (tensorDualLambda σ β) (p + β / 2 * (k : ℝ))‖) ∘
            Equiv.neg ℤ) =
          fun n : ℤ ↦ ‖Gabor.translateFun (β / 2 * n) (𝓕⁻ (tensorDualLambda σ β)) p‖ := by
        funext n; simp [Function.comp_apply, Gabor.translateFun_apply, sub_eq_add_neg]
      rw [← hcomp]; exact (Equiv.neg ℤ).summable_iff.mpr (hC p).1
    have hterm_le : ‖Gabor.translateFun (β / 2 * (0 : ℤ)) (𝓕⁻ (tensorDualLambda σ β)) p‖ ≤
        stabilityConst σ β :=
      (hshift_sum.le_tsum 0 fun _ _ ↦ norm_nonneg _).trans
        (le_ciSup (bddAbove_stabilityConst hσ hβ) p)
    have hnorm0 : ‖𝓕⁻ (tensorDualLambda σ β) p‖ ≤ 0 := by
      simpa [Gabor.translateFun_apply] using hterm_le.trans hnonpos
    exact norm_le_zero_iff.mp hnorm0
  have hae_inv : ((0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      𝓕⁻ (tensorDualLambda σ β) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp
    rw [hp, Pi.zero_apply, hzero_inv p]
  have hae_lam := coeFn_fourier_eq_of_ae_eq_fourierInv (integrable_tensorDualLambda hσ hβ) hae_inv
  rw [map_zero] at hae_lam
  have hae_zero : (0 : ℝ → ℂ) =ᵐ[volume] tensorDualLambda σ β :=
    (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm.trans hae_lam
  have hfun_eq : (0 : ℝ → ℂ) = tensorDualLambda σ β :=
    (continuous_const.ae_eq_iff_eq (μ := volume) (continuous_tensorDualLambda hσ hβ)).mp hae_zero
  have h0_eq : tensorDualLambda σ β 0 = 0 := (congrFun hfun_eq 0).symm
  rw [tensorDualLambda_def] at h0_eq
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    Complex.ofReal_zero, Complex.exp_zero] at h0_eq
  have hc0 : 0 < Real.exp (-β ^ 2 / (8 * σ ^ 2)) := Real.exp_pos _
  have hc1 : Real.exp (-β ^ 2 / (8 * σ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (by positivity))
  have hth_ne := jacobiTheta3_real_ne_zero hc0 hc1 0
  rw [Complex.ofReal_zero] at hth_ne
  exact div_ne_zero one_ne_zero hth_ne h0_eq

/-- Explicit quantitative upper bound
$C(\sigma, \beta) \le \frac{205}{\sigma}(2 + \frac{16}{\beta})$ for
$\frac{\beta}{4} \le \sigma \le \frac{\beta}{2} \le 1$. -/
theorem stabilityConst_le_explicit {σ β : ℝ} (hβ : 0 < β) (hσ_lo : β / 4 ≤ σ)
    (hσ_hi : σ ≤ β / 2) (hβ_hi : β / 2 ≤ 1) :
    stabilityConst σ β ≤ (205 / σ) * (2 + 16 / β) :=
  stabilityConst_le_of_bounds hβ hσ_lo hσ_hi hβ_hi

end Papers.arxiv_2109_02494
end
