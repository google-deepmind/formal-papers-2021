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

public import Papers.arxiv_2109_02494.TensorStability

/-!
# Local and Global Quotient-Distance Stability Under Condition **(P)**

Formalization of the second half of Section 3.2 (`sec:stab`, `main.tex:713-860`) of Grohs–Liehr
(*Constr. Approx.* 59 (2024), 61–111, `arXiv:2109.02494v4`) under standard Lean axioms:

- **Lemma 3.8** (`lma:local_stability`, `lma_local_stability_modulus`,
  `lma_local_stability_interval`, `lma_local_stability_iInf`): global modulus stability and local
  phase-aligned interval stability around non-vanishing nodes.
- **Lemma 3.9** (`lma:phase_bound`, `lma_phase_bound`, `lma_phase_bound_repaired`,
  `lma_phase_bound_f_denom`): relative phase synchronization bounds between nearby nodes.
- **Theorem 3.10** (`thm:main_stability`, `thm_main_stability`, `thm_main_stability_iInf`): main
  quotient-distance stability theorem on $I = [p_1 - r, p_J + r]$ under Condition **(P)**.

## Source note
In **Lemma 3.9** (`main.tex:770` vs. `main.tex:791`), the statement writes $|f(p_m)|$ in the
denominator of the second term whereas the proof (line 791) obtains $|g(p_m)|(|f(p_m)| +
|g(p_m)|)$ (`lma_phase_bound_repaired`). Case splitting on $|g(p_m)| \le |f(p_m)|$ versus
$|f(p_m)| \le |g(p_m)|$ combines `lma_phase_bound_f_denom` and `lma_phase_bound_repaired` to
prove the literal statement `lma_phase_bound` verbatim (and line 770 omits the closing bar on
$|f(p_m)|$ in the print typo $|f(p_m)+|g(p_m)|$). Either bound yields the stated constant
$\frac{32\sqrt{2}}{3} C(\sigma, \beta)$ in **Theorem 3.10** unchanged.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set InnerProductSpace
open scoped ENNReal FourierTransform ComplexConjugate Real Topology lp

namespace Papers.arxiv_2109_02494

/-! ### 1. Local Interval Stability (`lma:local_stability`) and Relative Phase Bound
(`lma:phase_bound`) -/

/-- For $f, g \in V_\beta^\infty(\varphi^\sigma)$, the $L^1$ spectrogram slice differences on
$\frac{\beta}{2}\mathbb{Z} \times \mathbb{R}$ are uniformly bounded above (`BddAbove`, so
`mixedNorm (β / 2) ⊤` is a genuine supremum, not `⨆` junk `0`). -/
theorem bddAbove_spectrogram_diff_l1 {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f g : ℝ → ℂ} (hf : InShiftSpace ⊤ β (gaussianPhi σ) f)
    (hg : InShiftSpace ⊤ β (gaussianPhi σ) g) :
    BddAbove (Set.range fun n : ℤ ↦
      ∫ t : ℝ, ‖(((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 -
        ‖gaborTransform σ g (β / 2 * n) t‖ ^ 2) : ℝ) : ℂ)‖) := by
  obtain ⟨_, Mf, hMf0, hf_bd⟩ := continuous_and_bdd_of_inShiftSpace_top hσ hβ hf
  obtain ⟨_, Mg, hMg0, hg_bd⟩ := continuous_and_bdd_of_inShiftSpace_top hσ hβ hg
  let Iφ2 : ℝ := ∫ u : ℝ, ‖gaussianPhi σ u‖ ^ 2
  have hphi2_int : Integrable (fun u : ℝ ↦ ‖gaussianPhi σ u‖ ^ 2) volume :=
    (memLp_two_gaussianPhi hσ).norm.integrable_sq
  have hslice_bd : ∀ {h : ℝ → ℂ} {M : ℝ}, 0 ≤ M → (∀ t : ℝ, ‖h t‖ ≤ M) →
      InShiftSpace ⊤ β (gaussianPhi σ) h → ∀ x : ℝ,
        (∫ t : ℝ, ‖gaborTransform σ h x t‖ ^ 2) ≤ M ^ 2 * Iφ2 :=
    fun {h M} hM hh_bd hh x ↦ by
      rw [(integrable_spectrogram_slice_of_inShiftSpace_top hσ hβ hh x).2]
      have hdom : Integrable (fun u : ℝ ↦ M ^ 2 * ‖gaussianPhi σ (u - x)‖ ^ 2) volume :=
        (hphi2_int.comp_sub_right x).const_mul (M ^ 2)
      obtain ⟨hh_cont, _, _, _⟩ := continuous_and_bdd_of_inShiftSpace_top hσ hβ hh
      have hpt : ∀ u : ℝ, ‖h u‖ ^ 2 * ‖gaussianPhi σ (u - x)‖ ^ 2 ≤
          M ^ 2 * ‖gaussianPhi σ (u - x)‖ ^ 2 := fun u ↦
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hh_bd u) 2) (sq_nonneg _)
      have hint_lhs : Integrable (fun u : ℝ ↦ ‖h u‖ ^ 2 * ‖gaussianPhi σ (u - x)‖ ^ 2) volume :=
        hdom.mono'
          ((hh_cont.norm.pow 2).mul
            (((continuous_gaussianPhi σ).comp
              (continuous_id.sub continuous_const)).norm.pow 2)).aestronglyMeasurable
          (Eventually.of_forall fun u ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt u)
      exact (integral_mono hint_lhs hdom hpt).trans_eq (by
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun u : ℝ ↦ ‖gaussianPhi σ u‖ ^ 2) x])
  refine ⟨Mf ^ 2 * Iφ2 + Mg ^ 2 * Iφ2, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hint_f := (integrable_spectrogram_slice_of_inShiftSpace_top hσ hβ hf (β / 2 * n)).1
  have hint_g := (integrable_spectrogram_slice_of_inShiftSpace_top hσ hβ hg (β / 2 * n)).1
  have hpt : ∀ t : ℝ,
      ‖(((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 -
          ‖gaborTransform σ g (β / 2 * n) t‖ ^ 2) : ℝ) : ℂ)‖ ≤
        ‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 + ‖gaborTransform σ g (β / 2 * n) t‖ ^ 2 :=
    fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
  have hint_d : Integrable (fun t : ℝ ↦
      ‖(((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 -
        ‖gaborTransform σ g (β / 2 * n) t‖ ^ 2) : ℝ) : ℂ)‖) volume :=
    (hint_f.add hint_g).mono'
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hint_f.aestronglyMeasurable.sub hint_g.aestronglyMeasurable)).norm
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t)
  exact ((integral_mono hint_d (hint_f.add hint_g) hpt).trans_eq
    (integral_add hint_f hint_g)).trans
    (add_le_add (hslice_bd hMf0 hf_bd hf _) (hslice_bd hMg0 hg_bd hg _))

private lemma bddAbove_norm_on_set_of_inShiftSpace_top {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (S : Set ℝ) {f : ℝ → ℂ} (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) :
    BddAbove (Set.range fun t : S ↦ ‖f t.1‖) := by
  obtain ⟨_, M, _, hbd⟩ := continuous_and_bdd_of_inShiftSpace_top hσ hβ hf
  exact ⟨M, fun _ ⟨t, ht⟩ ↦ ht ▸ hbd t.1⟩

private lemma norm_tensorProd_sub_le_mixedNorm_top {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f g : ℝ → ℂ} (hf : InShiftSpace ⊤ β (gaussianPhi σ) f)
    (hg : InShiftSpace ⊤ β (gaussianPhi σ) g) (ω t : ℝ) :
    ‖tensorProd f ω t - tensorProd g ω t‖ ≤
      Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) *
        mixedNorm (β / 2) ⊤
          (fun x s ↦ (((‖gaborTransform σ f x s‖ ^ 2 -
            ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) *
        stabilityConst σ β := by
  have hsum_f := cor_tp_expansion hσ hβ hf ω t
  have hsum_g := cor_tp_expansion hσ hβ hg ω t
  have hsum_sub := hsum_f.sub hsum_g
  let M_spec := mixedNorm (β / 2) ⊤
    (fun x s ↦ (((‖gaborTransform σ f x s‖ ^ 2 -
      ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ))
  have hM_nonneg : 0 ≤ M_spec := mixedNorm_nonneg (β / 2) ⊤ _
  have hbdd_l1 := bddAbove_spectrogram_diff_l1 hσ hβ hf hg
  have hcoeff_bd : ∀ n : ℤ,
      ‖(∫ s : ℝ, ((‖gaborTransform σ f (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ))) -
          (∫ s : ℝ, ((‖gaborTransform σ g (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ)))‖ ≤ M_spec := fun n ↦ by
    have hint_f : Integrable (fun s : ℝ ↦ ((‖gaborTransform σ f (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ))
        volume :=
      (integrable_spectrogram_slice_of_inShiftSpace_top hσ hβ hf (β / 2 * n)).1.ofReal
    have hint_g : Integrable (fun s : ℝ ↦ ((‖gaborTransform σ g (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ))
        volume :=
      (integrable_spectrogram_slice_of_inShiftSpace_top hσ hβ hg (β / 2 * n)).1.ofReal
    have hexp_eq : ∀ s : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ)) =
        Complex.exp (((-2 * Real.pi * s * ω : ℝ) : ℂ) * Complex.I) := fun s ↦ by
      congr 1; push_cast; ring
    have hint_mul : ∀ {G : ℝ → ℂ}, Integrable G volume →
        Integrable (fun s : ℝ ↦ G s *
          Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ))) volume := fun {G} hG ↦ by
      have hcont : Continuous fun s : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ)) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      refine hG.norm.mono' (hG.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ ?_)
      rw [norm_mul, hexp_eq s, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← integral_sub (hint_mul hint_f) (hint_mul hint_g)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ s : ℝ,
        ‖((‖gaborTransform σ f (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ)) -
          ((‖gaborTransform σ g (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ))‖ =
          ‖(((‖gaborTransform σ f (β / 2 * n) s‖ ^ 2 -
            ‖gaborTransform σ g (β / 2 * n) s‖ ^ 2) : ℝ) : ℂ)‖ := fun s ↦ by
      rw [← sub_mul, norm_mul, hexp_eq s, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.ofReal_sub]
    simp_rw [hpt]
    dsimp only [M_spec]
    rw [mixedNorm_top]
    exact le_ciSup hbdd_l1 n
  obtain ⟨hdual_sum, hdual_le⟩ := tsum_norm_translate_dualTensorGaussian_le hσ hβ ω t
  have hmaj := hdual_sum.mul_left M_spec
  have hterm_le : ∀ n : ℤ,
      ‖(∫ s : ℝ, ((‖gaborTransform σ f (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ))) *
            Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t -
          (∫ s : ℝ, ((‖gaborTransform σ g (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ))) *
            Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t‖ ≤
        M_spec * ‖Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t‖ := fun n ↦ by
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hcoeff_bd n) (norm_nonneg _)
  rw [← hsum_sub.tsum_eq]
  have hs_norm := hsum_sub.summable.norm
  calc ‖∑' n : ℤ, _‖
      ≤ ∑' n : ℤ, _ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ M_spec * ∑' n : ℤ, ‖Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t‖ :=
        (hs_norm.tsum_le_tsum hterm_le hmaj).trans_eq tsum_mul_left
    _ ≤ M_spec * (Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * stabilityConst σ β) :=
        mul_le_mul_of_nonneg_left hdual_le hM_nonneg
    _ = _ := by ring

/-- Local unimodular phase alignment $\tau_j = \frac{\overline{g(p_j)}|f(p_j)|}
{|g(p_j)|\overline{f(p_j)}}$ at node $p_j$. -/
def localPhaseAlign (f g : ℝ → ℂ) (pj : ℝ) : ℂ :=
  star (g pj) * (‖f pj‖ : ℂ) / ((‖g pj‖ : ℂ) * star (f pj))

theorem localPhaseAlign_def (f g : ℝ → ℂ) (pj : ℝ) :
    localPhaseAlign f g pj = star (g pj) * (‖f pj‖ : ℂ) / ((‖g pj‖ : ℂ) * star (f pj)) := by
  unfold localPhaseAlign; rfl

/-- Unimodularity $|\tau_j| = 1$ whenever $f(p_j) \neq 0$ and $g(p_j) \neq 0$. -/
theorem norm_localPhaseAlign {f g : ℝ → ℂ} {pj : ℝ} (hf : f pj ≠ 0) (hg : g pj ≠ 0) :
    ‖localPhaseAlign f g pj‖ = 1 := by
  rw [localPhaseAlign_def, norm_div, norm_mul, norm_mul, norm_star, norm_star, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
    mul_comm ‖g pj‖ ‖f pj‖,
    div_self (mul_ne_zero (norm_ne_zero_iff.mpr hf) (norm_ne_zero_iff.mpr hg))]

private lemma localPhaseAlign_eq_mul_unit {f g : ℝ → ℂ} {pj : ℝ} (hf : f pj ≠ 0) (hg : g pj ≠ 0) :
    localPhaseAlign f g pj = (f pj / (‖f pj‖ : ℂ)) * (star (g pj) / (‖g pj‖ : ℂ)) := by
  rw [localPhaseAlign_def]
  have hnf : (‖f pj‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf)
  have hng : (‖g pj‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg)
  have hs : star (f pj) ≠ 0 := star_ne_zero.mpr hf
  have hmul : f pj * star (f pj) = ((‖f pj‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [div_eq_iff (mul_ne_zero hng hs)]
  calc star (g pj) * (‖f pj‖ : ℂ)
      = star (g pj) * (‖f pj‖ : ℂ) * (((‖f pj‖ ^ 2 : ℝ) : ℂ) / ((‖f pj‖ ^ 2 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_pow, div_self (pow_ne_zero 2 hnf), mul_one]
    _ = star (g pj) * (‖f pj‖ : ℂ) * ((f pj * star (f pj)) / ((‖f pj‖ : ℂ) * (‖f pj‖ : ℂ))) := by
        rw [hmul, Complex.ofReal_pow, sq]
    _ = (f pj / (‖f pj‖ : ℂ)) * (star (g pj) / (‖g pj‖ : ℂ)) * ((‖g pj‖ : ℂ) * star (f pj)) := by
        field_simp [hnf, hng, hs]

/-- Local stability factor $c_j = \frac{1}{|g(p_j)|} \left(e^{r^2/(4\sigma^2)} +
\frac{\|f\|_{L^\infty([p_j - r, p_j + r])}}{|f(p_j)| + |g(p_j)|}\right)$. -/
def localStabilityConst (σ r : ℝ) (f g : ℝ → ℂ) (pj : ℝ) : ℝ :=
  (‖g pj‖)⁻¹ *
    (Real.exp (r ^ 2 / (4 * σ ^ 2)) +
      linfNormOn (Set.Icc (pj - r) (pj + r)) f / (‖f pj‖ + ‖g pj‖))

theorem localStabilityConst_def (σ r : ℝ) (f g : ℝ → ℂ) (pj : ℝ) :
    localStabilityConst σ r f g pj =
      (‖g pj‖)⁻¹ *
        (Real.exp (r ^ 2 / (4 * σ ^ 2)) +
          linfNormOn (Set.Icc (pj - r) (pj + r)) f / (‖f pj‖ + ‖g pj‖)) := by
  unfold localStabilityConst; rfl

/-- Global modulus-squared stability for $f, g \in V_\beta^\infty(\varphi^\sigma)$:
$\||f|^2 - |g|^2\|_{L^\infty(\mathbb{R})} \le \sqrt{2} \||\mathcal{G}_\sigma f|^2 -
|\mathcal{G}_\sigma g|^2\|_{\beta/2, \infty} C(\sigma, \beta)$. -/
theorem lma_local_stability_modulus {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f g : ℝ → ℂ} (hf : InShiftSpace ⊤ β (gaussianPhi σ) f)
    (hg : InShiftSpace ⊤ β (gaussianPhi σ) g) :
    linfNormOn Set.univ (fun t ↦ (((‖f t‖ ^ 2 - ‖g t‖ ^ 2) : ℝ) : ℂ)) ≤
      Real.sqrt 2 *
        mixedNorm (β / 2) ⊤
          (fun x s ↦ (((‖gaborTransform σ f x s‖ ^ 2 -
            ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) *
        stabilityConst σ β := by
  refine linfNormOn_le Set.univ_nonempty fun t _ ↦ ?_
  have h0 := norm_tensorProd_sub_le_mixedNorm_top hσ hβ hf hg 0 t
  rw [tensorProd_zero, tensorProd_zero, ← Complex.ofReal_sub, zero_pow two_ne_zero, zero_div,
    Real.exp_zero, mul_one] at h0
  exact h0

/-- Local phase-aligned stability on $[p_j - r, p_j + r]$:
for $f, g \in V_\beta^\infty(\varphi^\sigma)$, $r > 0$, and $p_j \in \mathbb{R}$
with $f(p_j) \neq 0$ and $g(p_j) \neq 0$,
$\|f - \tau_j g\|_{L^\infty([p_j - r, p_j + r])} \le c_j \sqrt{2}
\||\mathcal{G}_\sigma f|^2 - |\mathcal{G}_\sigma g|^2\|_{\beta/2, \infty} C(\sigma, \beta)$. -/
theorem lma_local_stability_interval {σ β r : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r)
    {f g : ℝ → ℂ} (hf : InShiftSpace ⊤ β (gaussianPhi σ) f)
    (hg : InShiftSpace ⊤ β (gaussianPhi σ) g) {pj : ℝ} (hfp : f pj ≠ 0) (hgp : g pj ≠ 0) :
    linfNormOn (Set.Icc (pj - r) (pj + r)) (fun t ↦ f t - localPhaseAlign f g pj * g t) ≤
      localStabilityConst σ r f g pj *
        (Real.sqrt 2 *
          mixedNorm (β / 2) ⊤
            (fun x s ↦ (((‖gaborTransform σ f x s‖ ^ 2 -
              ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) *
          stabilityConst σ β) := by
  set B : ℝ := Real.sqrt 2 *
    mixedNorm (β / 2) ⊤
      (fun x s ↦ (((‖gaborTransform σ f x s‖ ^ 2 -
        ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) *
    stabilityConst σ β
  let Ij : Set ℝ := Set.Icc (pj - r) (pj + r)
  have hIj_ne : Ij.Nonempty := ⟨pj, by linarith, by linarith⟩
  have hfp_pos : 0 < ‖f pj‖ := norm_pos_iff.mpr hfp
  have hgp_pos : 0 < ‖g pj‖ := norm_pos_iff.mpr hgp
  have hsum_pos : 0 < ‖f pj‖ + ‖g pj‖ := add_pos hfp_pos hgp_pos
  have hmod_pj : |‖f pj‖ ^ 2 - ‖g pj‖ ^ 2| ≤ B := by
    have h0 := norm_tensorProd_sub_le_mixedNorm_top hσ hβ hf hg 0 pj
    rw [tensorProd_zero, tensorProd_zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] at h0
    exact h0
  have hnorm_diff : |‖f pj‖ - ‖g pj‖| ≤ B / (‖f pj‖ + ‖g pj‖) := by
    rw [le_div_iff₀ hsum_pos]
    have hfac : |‖f pj‖ - ‖g pj‖| * (‖f pj‖ + ‖g pj‖) = |‖f pj‖ ^ 2 - ‖g pj‖ ^ 2| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul]; congr 1; ring
    rw [hfac]; exact hmod_pj
  have hbdd_Ij := bddAbove_norm_on_set_of_inShiftSpace_top hσ hβ Ij hf
  refine linfNormOn_le hIj_ne fun t ht ↦ ?_
  set ω : ℝ := t - pj
  have hω_abs : |ω| ≤ r := abs_le.mpr ⟨by dsimp only [ω]; linarith [ht.1],
    by dsimp only [ω]; linarith [ht.2]⟩
  have hpt_eq : pj + ω = t := by dsimp only [ω]; ring
  have hf_rec : f t = (((star (f pj))⁻¹ : ℂ)) * star (tensorProd f ω t) := by
    rw [← hpt_eq, tensorProd_apply, add_sub_cancel_right, star_mul', star_star, ← mul_assoc,
      inv_mul_cancel₀ (star_ne_zero.mpr hfp), one_mul]
  have hg_rec : g t = (((star (g pj))⁻¹ : ℂ)) * star (tensorProd g ω t) := by
    rw [← hpt_eq, tensorProd_apply, add_sub_cancel_right, star_mul', star_star, ← mul_assoc,
      inv_mul_cancel₀ (star_ne_zero.mpr hgp), one_mul]
  have htau_cancel : localPhaseAlign f g pj * ((star (g pj))⁻¹ : ℂ) =
      (f pj / (‖f pj‖ : ℂ)) * (((‖g pj‖ : ℂ))⁻¹) := by
    rw [localPhaseAlign_eq_mul_unit hfp hgp, div_eq_mul_inv (star (g pj))]
    have hs_ne : star (g pj) ≠ 0 := star_ne_zero.mpr hgp
    have hng : (‖g pj‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgp_pos.ne'
    calc (f pj / (‖f pj‖ : ℂ)) * (star (g pj) * (‖g pj‖ : ℂ)⁻¹) * (star (g pj))⁻¹
        = (f pj / (‖f pj‖ : ℂ)) * (star (g pj) * (star (g pj))⁻¹) * (‖g pj‖ : ℂ)⁻¹ := by ring
      _ = (f pj / (‖f pj‖ : ℂ)) * (‖g pj‖ : ℂ)⁻¹ := by rw [mul_inv_cancel₀ hs_ne, mul_one]
  have hf_unit : (star (f pj))⁻¹ = (f pj / (‖f pj‖ : ℂ)) * (‖f pj‖ : ℂ)⁻¹ := by
    have hs_ne : star (f pj) ≠ 0 := star_ne_zero.mpr hfp
    have hnf : (‖f pj‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfp_pos.ne'
    have hmul : f pj * star (f pj) = ((‖f pj‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hprod : (f pj / (‖f pj‖ : ℂ) * (‖f pj‖ : ℂ)⁻¹) * star (f pj) = 1 := by
      calc (f pj / (‖f pj‖ : ℂ) * (‖f pj‖ : ℂ)⁻¹) * star (f pj)
          = (f pj * star (f pj)) / ((‖f pj‖ : ℂ) * (‖f pj‖ : ℂ)) := by field_simp [hnf, hs_ne]
        _ = 1 := by rw [hmul, Complex.ofReal_pow, sq, div_self (mul_ne_zero hnf hnf)]
    calc (star (f pj))⁻¹
        = ((f pj / (‖f pj‖ : ℂ) * (‖f pj‖ : ℂ)⁻¹) * star (f pj)) * (star (f pj))⁻¹ := by
          rw [hprod, one_mul]
      _ = (f pj / (‖f pj‖ : ℂ)) * (‖f pj‖ : ℂ)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]
  have hnorm_lhs : ‖f t - localPhaseAlign f g pj * g t‖ =
      ‖((‖f pj‖ : ℂ)⁻¹) * tensorProd f ω t - ((‖g pj‖ : ℂ)⁻¹) * tensorProd g ω t‖ := by
    conv_lhs => rw [hf_rec, hg_rec, ← mul_assoc (localPhaseAlign f g pj), htau_cancel, hf_unit]
    have hu_norm : ‖f pj / (‖f pj‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hfp_pos.ne']
    have halg : (f pj / (‖f pj‖ : ℂ)) * (‖f pj‖ : ℂ)⁻¹ * star (tensorProd f ω t) -
          (f pj / (‖f pj‖ : ℂ)) * (‖g pj‖ : ℂ)⁻¹ * star (tensorProd g ω t) =
        (f pj / (‖f pj‖ : ℂ)) *
          star (((‖f pj‖ : ℂ)⁻¹) * tensorProd f ω t - ((‖g pj‖ : ℂ)⁻¹) * tensorProd g ω t) := by
      rw [star_sub, star_mul', star_mul', star_inv₀, star_inv₀, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [halg, norm_mul, hu_norm, one_mul, norm_star]
  have hsplit : ((‖f pj‖ : ℂ)⁻¹) * tensorProd f ω t - ((‖g pj‖ : ℂ)⁻¹) * tensorProd g ω t =
      ((‖g pj‖ : ℂ)⁻¹) * (tensorProd f ω t - tensorProd g ω t) +
        (((‖f pj‖ : ℂ)⁻¹) - ((‖g pj‖ : ℂ)⁻¹)) * tensorProd f ω t := by ring
  have hA_bd : ‖tensorProd f ω t - tensorProd g ω t‖ ≤ Real.exp (r ^ 2 / (4 * σ ^ 2)) * B := by
    have h0 := norm_tensorProd_sub_le_mixedNorm_top hσ hβ hf hg ω t
    have hexp_le : Real.exp (ω ^ 2 / (4 * σ ^ 2)) ≤ Real.exp (r ^ 2 / (4 * σ ^ 2)) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
      rw [← sq_abs ω]; exact pow_le_pow_left₀ (abs_nonneg ω) hω_abs 2
    have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2)
      (mixedNorm_nonneg (β / 2) ⊤ _)) (stabilityConst_pos hσ hβ).le
    refine h0.trans ?_
    calc Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * _ * stabilityConst σ β
        = Real.exp (ω ^ 2 / (4 * σ ^ 2)) * B := by dsimp only [B]; ring
      _ ≤ Real.exp (r ^ 2 / (4 * σ ^ 2)) * B := mul_le_mul_of_nonneg_right hexp_le hB_nn
  have hinv_diff : ‖((‖f pj‖ : ℂ)⁻¹) - ((‖g pj‖ : ℂ)⁻¹)‖ * ‖tensorProd f ω t‖ ≤
      (‖g pj‖)⁻¹ * (B / (‖f pj‖ + ‖g pj‖) * linfNormOn Ij f) := by
    have hinv_eq : ‖((‖f pj‖ : ℂ)⁻¹) - ((‖g pj‖ : ℂ)⁻¹)‖ =
        |‖g pj‖ - ‖f pj‖| / (‖f pj‖ * ‖g pj‖) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, inv_sub_inv hfp_pos.ne' hgp_pos.ne', abs_div,
        abs_of_pos (mul_pos hfp_pos hgp_pos)]
    have htp_norm : ‖tensorProd f ω t‖ = ‖f pj‖ * ‖f t‖ := by
      rw [tensorProd_apply, show t - ω = pj by dsimp only [ω]; ring, norm_mul, norm_star]
    rw [hinv_eq, htp_norm, abs_sub_comm]
    calc |‖f pj‖ - ‖g pj‖| / (‖f pj‖ * ‖g pj‖) * (‖f pj‖ * ‖f t‖)
        = (‖g pj‖)⁻¹ * (|‖f pj‖ - ‖g pj‖| * ‖f t‖) := by
          field_simp [hfp_pos.ne', hgp_pos.ne']
      _ ≤ (‖g pj‖)⁻¹ * (B / (‖f pj‖ + ‖g pj‖) * linfNormOn Ij f) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hgp_pos).le
          exact mul_le_mul hnorm_diff (norm_le_linfNormOn hbdd_Ij ht) (norm_nonneg _)
            (div_nonneg (abs_nonneg (‖f pj‖ ^ 2 - ‖g pj‖ ^ 2) |>.trans hmod_pj) hsum_pos.le)
  rw [hnorm_lhs, hsplit]
  refine (norm_add_le _ _).trans ?_
  have hfirst : ‖((‖g pj‖ : ℂ)⁻¹) * (tensorProd f ω t - tensorProd g ω t)‖ ≤
      (‖g pj‖)⁻¹ * (Real.exp (r ^ 2 / (4 * σ ^ 2)) * B) := by
    rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr hgp_pos).le]
    exact mul_le_mul_of_nonneg_left hA_bd (inv_pos.mpr hgp_pos).le
  have hsecond : ‖(((‖f pj‖ : ℂ)⁻¹) - ((‖g pj‖ : ℂ)⁻¹)) * tensorProd f ω t‖ ≤
      (‖g pj‖)⁻¹ * (B / (‖f pj‖ + ‖g pj‖) * linfNormOn Ij f) := by
    rwa [norm_mul]
  exact (add_le_add hfirst hsecond).trans_eq (by rw [localStabilityConst_def]; ring)

/-- Quotient-distance local phase-aligned stability on $[p_j - r, p_j + r]$:
$\inf_{\tau \in \mathbb{T}} \|f - \tau g\|_{L^\infty(I_j)} \le \|f - \tau_j g\|_{L^\infty(I_j)}
\le c_j \sqrt{2} \||\mathcal{G}_\sigma f|^2 - |\mathcal{G}_\sigma g|^2\|_{\beta/2, \infty}
C(\sigma, \beta)$. -/
theorem lma_local_stability_iInf {σ β r : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r)
    {f g : ℝ → ℂ} (hf : InShiftSpace ⊤ β (gaussianPhi σ) f)
    (hg : InShiftSpace ⊤ β (gaussianPhi σ) g) {pj : ℝ} (hfp : f pj ≠ 0) (hgp : g pj ≠ 0) :
    (⨅ τ : {z : ℂ // ‖z‖ = 1},
        linfNormOn (Set.Icc (pj - r) (pj + r)) (fun t ↦ f t - τ.1 * g t)) ≤
      localStabilityConst σ r f g pj *
        (Real.sqrt 2 *
          mixedNorm (β / 2) ⊤
            (fun x s ↦ (((‖gaborTransform σ f x s‖ ^ 2 -
              ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) *
          stabilityConst σ β) := by
  have hbdd_inf : BddBelow (Set.range fun τ : {z : ℂ // ‖z‖ = 1} ↦
      linfNormOn (Set.Icc (pj - r) (pj + r)) (fun t ↦ f t - τ.1 * g t)) :=
    ⟨0, fun _ ⟨τ, hτ⟩ ↦ hτ ▸ linfNormOn_nonneg _ _⟩
  exact (ciInf_le hbdd_inf ⟨localPhaseAlign f g pj, norm_localPhaseAlign hfp hgp⟩).trans
    (lma_local_stability_interval hσ hβ hr hf hg hfp hgp)

private abbrev specDiffBound (σ β : ℝ) (f g : ℝ → ℂ) : ℝ :=
  Real.sqrt 2 *
    mixedNorm (β / 2) ⊤
      (fun x s ↦ (((‖gaborTransform σ f x s‖ ^ 2 -
        ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) *
    stabilityConst σ β

private lemma localPhaseAlign_diff_core {σ β r : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r)
    {f g : ℝ → ℂ} (hf : InShiftSpace ⊤ β (gaussianPhi σ) f)
    (hg : InShiftSpace ⊤ β (gaussianPhi σ) g) {pj pm : ℝ}
    (hfj : f pj ≠ 0) (hgj : g pj ≠ 0) (hfm : f pm ≠ 0) (hgm : g pm ≠ 0)
    (hdist : |pj - pm| ≤ r) :
    ‖f pm - localPhaseAlign f g pj * g pm‖ ≤
        localStabilityConst σ r f g pj * specDiffBound σ β f g ∧
      |‖f pm‖ ^ 2 - ‖g pm‖ ^ 2| ≤ specDiffBound σ β f g ∧
      ‖localPhaseAlign f g pj - localPhaseAlign f g pm‖ =
        ‖f pm / (‖f pm‖ : ℂ) -
          (localPhaseAlign f g pj * g pm) / (‖localPhaseAlign f g pj * g pm‖ : ℂ)‖ := by
  have hgm_pos : 0 < ‖g pm‖ := norm_pos_iff.mpr hgm
  have hpm_mem : pm ∈ Set.Icc (pj - r) (pj + r) := by
    have h0 := abs_le.mp hdist
    exact ⟨by linarith [h0.2], by linarith [h0.1]⟩
  have hbdd_sub : BddAbove (Set.range fun t : Set.Icc (pj - r) (pj + r) ↦
      ‖f t.1 - localPhaseAlign f g pj * g t.1‖) := by
    obtain ⟨_, Mf, _, hfb⟩ := continuous_and_bdd_of_inShiftSpace_top hσ hβ hf
    obtain ⟨_, Mg, _, hgb⟩ := continuous_and_bdd_of_inShiftSpace_top hσ hβ hg
    refine ⟨Mf + Mg, fun _ ⟨t, ht⟩ ↦ ht ▸ ?_⟩
    exact (norm_sub_le _ _).trans (by
      rw [norm_mul, norm_localPhaseAlign hfj hgj, one_mul]
      exact add_le_add (hfb t.1) (hgb t.1))
  have hloc_pm : ‖f pm - localPhaseAlign f g pj * g pm‖ ≤
      localStabilityConst σ r f g pj * specDiffBound σ β f g :=
    (norm_le_linfNormOn hbdd_sub hpm_mem).trans
      (lma_local_stability_interval hσ hβ hr hf hg hfj hgj)
  have hmod_pm : |‖f pm‖ ^ 2 - ‖g pm‖ ^ 2| ≤ specDiffBound σ β f g := by
    have h0 := norm_tensorProd_sub_le_mixedNorm_top hσ hβ hf hg 0 pm
    rw [tensorProd_zero, tensorProd_zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] at h0
    exact h0
  let v : ℂ := localPhaseAlign f g pj * g pm
  have hv_norm : ‖v‖ = ‖g pm‖ := by
    dsimp only [v]; rw [norm_mul, norm_localPhaseAlign hfj hgj, one_mul]
  have htau_m_mul : localPhaseAlign f g pm * g pm = (‖g pm‖ : ℂ) * (f pm / (‖f pm‖ : ℂ)) := by
    rw [localPhaseAlign_eq_mul_unit hfm hgm]
    have hng : (‖g pm‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgm_pos.ne'
    have hmul : star (g pm) * g pm = ((‖g pm‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    calc (f pm / (‖f pm‖ : ℂ)) * (star (g pm) / (‖g pm‖ : ℂ)) * g pm
        = (f pm / (‖f pm‖ : ℂ)) * ((star (g pm) * g pm) / (‖g pm‖ : ℂ)) := by ring
      _ = (f pm / (‖f pm‖ : ℂ)) * (((‖g pm‖ : ℂ) * (‖g pm‖ : ℂ)) / (‖g pm‖ : ℂ)) := by
          rw [hmul, Complex.ofReal_pow, sq]
      _ = (‖g pm‖ : ℂ) * (f pm / (‖f pm‖ : ℂ)) := by
          rw [mul_div_cancel_right₀ _ hng, mul_comm]
  refine ⟨hloc_pm, hmod_pm, ?_⟩
  have hunit_g : ‖g pm / (‖g pm‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hgm_pos.ne']
  have hng : (‖g pm‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgm_pos.ne'
  have halg : (localPhaseAlign f g pm - localPhaseAlign f g pj) * (g pm / (‖g pm‖ : ℂ)) =
      f pm / (‖f pm‖ : ℂ) - v / (‖v‖ : ℂ) := by
    dsimp only [v]
    rw [hv_norm, sub_mul, ← mul_div_assoc (localPhaseAlign f g pm), htau_m_mul,
      mul_div_cancel_left₀ _ hng, ← mul_div_assoc]
  rw [norm_sub_rev, ← one_mul ‖localPhaseAlign f g pm - localPhaseAlign f g pj‖, ← hunit_g,
    mul_comm, ← norm_mul, halg]

private lemma unit_diff_split_one {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    {C B : ℝ} (hzw : ‖z - w‖ ≤ C) (hsq : |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ B) :
    ‖z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ)‖ ≤ C / ‖w‖ + B / (‖w‖ * (‖z‖ + ‖w‖)) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsum_pos : 0 < ‖z‖ + ‖w‖ := add_pos hz_pos hw_pos
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
  have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hident : z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ) =
      (z - w) / (‖w‖ : ℂ) +
        (z / (‖z‖ : ℂ)) * ((((‖w‖ - ‖z‖ : ℝ) : ℂ) / (‖w‖ : ℂ))) := by
    push_cast; field_simp [hnz, hnw]; ring
  rw [hident]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
    exact div_le_div_of_nonneg_right hzw hw_pos.le
  · have hunit_z : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']
    have hfac : |‖z‖ - ‖w‖| * (‖z‖ + ‖w‖) = |‖z‖ ^ 2 - ‖w‖ ^ 2| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul]; congr 1; ring
    rw [norm_mul, hunit_z, one_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hw_pos.le, abs_sub_comm,
      div_le_div_iff₀ hw_pos (mul_pos hw_pos hsum_pos)]
    calc |‖z‖ - ‖w‖| * (‖w‖ * (‖z‖ + ‖w‖))
        = (|‖z‖ - ‖w‖| * (‖z‖ + ‖w‖)) * ‖w‖ := by ring
      _ = |‖z‖ ^ 2 - ‖w‖ ^ 2| * ‖w‖ := by rw [hfac]
      _ ≤ B * ‖w‖ := mul_le_mul_of_nonneg_right hsq hw_pos.le

/-- Phase-alignment difference bound (pure $|g(p_m)|$ denominator form):
if $f, g \in V_\beta^\infty(\varphi^\sigma)$, $r > 0$, $f(p_j), g(p_j), f(p_m), g(p_m) \neq 0$,
and $|p_j - p_m| \le r$, then with $B = \sqrt{2} \||\mathcal{G}_\sigma f|^2 -
|\mathcal{G}_\sigma g|^2\|_{\beta/2, \infty} C(\sigma, \beta)$,
$|\tau_j - \tau_m| \le \frac{c_j B}{|g(p_m)|} + \frac{B}{|g(p_m)|(|f(p_m)| + |g(p_m)|)}$. -/
theorem lma_phase_bound_repaired {σ β r : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r)
    {f g : ℝ → ℂ} (hf : InShiftSpace ⊤ β (gaussianPhi σ) f)
    (hg : InShiftSpace ⊤ β (gaussianPhi σ) g) {pj pm : ℝ}
    (hfj : f pj ≠ 0) (hgj : g pj ≠ 0) (hfm : f pm ≠ 0) (hgm : g pm ≠ 0)
    (hdist : |pj - pm| ≤ r) :
    let B := Real.sqrt 2 * mixedNorm (β / 2) ⊤ (fun x s ↦
      (((‖gaborTransform σ f x s‖ ^ 2 - ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) *
      stabilityConst σ β
    ‖localPhaseAlign f g pj - localPhaseAlign f g pm‖ ≤
      localStabilityConst σ r f g pj * B / ‖g pm‖ +
        B / (‖g pm‖ * (‖f pm‖ + ‖g pm‖)) := by
  intro B
  obtain ⟨hloc_pm, hmod_pm, htau_diff_norm⟩ :=
    localPhaseAlign_diff_core hσ hβ hr hf hg hfj hgj hfm hgm hdist
  let v : ℂ := localPhaseAlign f g pj * g pm
  have hv_ne : v ≠ 0 := mul_ne_zero
    (norm_ne_zero_iff.mp (by rw [norm_localPhaseAlign hfj hgj]; exact one_ne_zero)) hgm
  have hv_norm : ‖v‖ = ‖g pm‖ := by
    dsimp only [v]; rw [norm_mul, norm_localPhaseAlign hfj hgj, one_mul]
  rw [htau_diff_norm]
  change ‖f pm / (‖f pm‖ : ℂ) - v / (‖v‖ : ℂ)‖ ≤ _
  simpa only [hv_norm] using
    unit_diff_split_one hfm hv_ne hloc_pm (by simpa only [hv_norm] using hmod_pm)

/-- Symmetric phase-alignment difference bound dividing by $|f(p_m)|$ in both terms:
$|\tau_j - \tau_m| \le \frac{c_j B}{|f(p_m)|} + \frac{B}{|f(p_m)|(|f(p_m)| + |g(p_m)|)}$.
When $|f(p_{i+1})| \ge \gamma$ while $|g(p_{i+1})| \ge \gamma/2$, this yields
the sharper factor $\frac{26\sqrt{2}}{3} C(\sigma, \beta) \le \frac{32\sqrt{2}}{3}
C(\sigma, \beta)$ in the global stability estimate. -/
theorem lma_phase_bound_f_denom {σ β r : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r)
    {f g : ℝ → ℂ} (hf : InShiftSpace ⊤ β (gaussianPhi σ) f)
    (hg : InShiftSpace ⊤ β (gaussianPhi σ) g) {pj pm : ℝ}
    (hfj : f pj ≠ 0) (hgj : g pj ≠ 0) (hfm : f pm ≠ 0) (hgm : g pm ≠ 0)
    (hdist : |pj - pm| ≤ r) :
    let B := Real.sqrt 2 * mixedNorm (β / 2) ⊤ (fun x s ↦
      (((‖gaborTransform σ f x s‖ ^ 2 - ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) *
      stabilityConst σ β
    ‖localPhaseAlign f g pj - localPhaseAlign f g pm‖ ≤
      localStabilityConst σ r f g pj * B / ‖f pm‖ +
        B / (‖f pm‖ * (‖f pm‖ + ‖g pm‖)) := by
  intro B
  obtain ⟨hloc_pm, hmod_pm, htau_diff_norm⟩ :=
    localPhaseAlign_diff_core hσ hβ hr hf hg hfj hgj hfm hgm hdist
  let v : ℂ := localPhaseAlign f g pj * g pm
  have hv_ne : v ≠ 0 := mul_ne_zero
    (norm_ne_zero_iff.mp (by rw [norm_localPhaseAlign hfj hgj]; exact one_ne_zero)) hgm
  have hv_norm : ‖v‖ = ‖g pm‖ := by
    dsimp only [v]; rw [norm_mul, norm_localPhaseAlign hfj hgj, one_mul]
  rw [htau_diff_norm]
  change ‖f pm / (‖f pm‖ : ℂ) - v / (‖v‖ : ℂ)‖ ≤ _
  rw [norm_sub_rev]
  have hres := unit_diff_split_one (C := localStabilityConst σ r f g pj * B) (B := B)
    hv_ne hfm (by rw [norm_sub_rev]; exact hloc_pm) (by rw [abs_sub_comm, hv_norm]; exact hmod_pm)
  simpa only [hv_norm, add_comm ‖g pm‖ ‖f pm‖] using hres

/-- Phase-alignment difference bound (mixed $|g(p_m)|$ and $|f(p_m)|$ denominators):
if $f, g \in V_\beta^\infty(\varphi^\sigma)$, $r > 0$, $f(p_j), g(p_j), f(p_m), g(p_m) \neq 0$,
and $|p_j - p_m| \le r$, then with $B = \sqrt{2} \||\mathcal{G}_\sigma f|^2 -
|\mathcal{G}_\sigma g|^2\|_{\beta/2, \infty} C(\sigma, \beta)$,
$|\tau_j - \tau_m| \le \frac{c_j B}{|g(p_m)|} + \frac{B}{|f(p_m)|(|f(p_m)| + |g(p_m)|)}$. -/
theorem lma_phase_bound {σ β r : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r)
    {f g : ℝ → ℂ} (hf : InShiftSpace ⊤ β (gaussianPhi σ) f)
    (hg : InShiftSpace ⊤ β (gaussianPhi σ) g) {pj pm : ℝ}
    (hfj : f pj ≠ 0) (hgj : g pj ≠ 0) (hfm : f pm ≠ 0) (hgm : g pm ≠ 0)
    (hdist : |pj - pm| ≤ r) :
    let B := Real.sqrt 2 * mixedNorm (β / 2) ⊤ (fun x s ↦
      (((‖gaborTransform σ f x s‖ ^ 2 - ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) *
      stabilityConst σ β
    ‖localPhaseAlign f g pj - localPhaseAlign f g pm‖ ≤
      localStabilityConst σ r f g pj * B / ‖g pm‖ +
        B / (‖f pm‖ * (‖f pm‖ + ‖g pm‖)) := by
  intro B
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (mixedNorm_nonneg (β / 2) ⊤ _))
      (stabilityConst_pos hσ hβ).le
  have hcj_nn : 0 ≤ localStabilityConst σ r f g pj := by
    rw [localStabilityConst_def]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (add_nonneg (Real.exp_pos _).le (div_nonneg (linfNormOn_nonneg _ _) (by positivity)))
  have hfm_pos : 0 < ‖f pm‖ := norm_pos_iff.mpr hfm
  have hgm_pos : 0 < ‖g pm‖ := norm_pos_iff.mpr hgm
  have hsum_pos : 0 < ‖f pm‖ + ‖g pm‖ := add_pos hfm_pos hgm_pos
  rcases le_total ‖g pm‖ ‖f pm‖ with hle | hle
  · have hf_bd := lma_phase_bound_f_denom hσ hβ hr hf hg hfj hgj hfm hgm hdist
    have h1 : localStabilityConst σ r f g pj * B / ‖f pm‖ ≤
        localStabilityConst σ r f g pj * B / ‖g pm‖ :=
      div_le_div_of_nonneg_left (mul_nonneg hcj_nn hB_nn) hgm_pos hle
    exact hf_bd.trans (add_le_add h1 le_rfl)
  · have hg_bd := lma_phase_bound_repaired hσ hβ hr hf hg hfj hgj hfm hgm hdist
    have h2 : B / (‖g pm‖ * (‖f pm‖ + ‖g pm‖)) ≤ B / (‖f pm‖ * (‖f pm‖ + ‖g pm‖)) :=
      div_le_div_of_nonneg_left hB_nn (mul_pos hfm_pos hsum_pos)
        (mul_le_mul_of_nonneg_right hle hsum_pos.le)
    exact hg_bd.trans (add_le_add le_rfl h2)

/-! ### 2. Main Stability Theorem Under Condition **(P)** (`thm:main_stability`) -/

/-- Node mesh $r = \max_{0 \le j < J - 1} (p_{j+1} - p_j)$ for $J \ge 2$. -/
def condPMesh {J : ℕ} (hJ : 2 ≤ J) (p : Fin J → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (J - 1))).sup'
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun j ↦ p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩)

theorem condPMesh_def {J : ℕ} (hJ : 2 ≤ J) (p : Fin J → ℝ) :
    condPMesh hJ p =
      (Finset.univ : Finset (Fin (J - 1))).sup'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j ↦ p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩) := by
  unfold condPMesh; rfl

/-- `condPMesh hJ p` agrees with the indexed supremum
$\sup_{j : \mathrm{Fin}(J - 1)} (p_{j+1} - p_j)$. -/
theorem condPMesh_eq_iSup {J : ℕ} (hJ : 2 ≤ J) (p : Fin J → ℝ) :
    condPMesh hJ p = ⨆ j : Fin (J - 1), (p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩) := by
  have : Nonempty (Fin (J - 1)) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range fun k : Fin (J - 1) ↦
      p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩)) j
  · exact ciSup_le fun j ↦
      Finset.le_sup' (fun k : Fin (J - 1) ↦ p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩)
        (Finset.mem_univ j)

/-- Strict positivity $r > 0$ of `condPMesh hJ p` when $p$ is strictly increasing. -/
theorem condPMesh_pos {J : ℕ} (hJ : 2 ≤ J) {p : Fin J → ℝ} (hp : StrictMono p) :
    0 < condPMesh hJ p := by
  have h0 : 0 < p ⟨1, by omega⟩ - p ⟨0, by omega⟩ :=
    sub_pos.mpr
      (hp (show (⟨0, by omega⟩ : Fin J) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr zero_lt_one))
  exact h0.trans_le
    (Finset.le_sup' (fun j : Fin (J - 1) ↦ p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩)
      (Finset.mem_univ ⟨0, by omega⟩))

private lemma gap_le_condPMesh {J : ℕ} (hJ : 2 ≤ J) (p : Fin J → ℝ) (i : ℕ) (hi : i + 1 < J) :
    p ⟨i + 1, hi⟩ - p ⟨i, by omega⟩ ≤ condPMesh hJ p :=
  Finset.le_sup' (fun j : Fin (J - 1) ↦ p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩)
    (Finset.mem_univ ⟨i, by omega⟩)

private lemma mem_subinterval_of_mem_Icc_condP {J : ℕ} (hJ : 2 ≤ J) {p : Fin J → ℝ}
    {r : ℝ} (hgap : ∀ (i : ℕ) (hi : i + 1 < J),
      p ⟨i + 1, hi⟩ - p ⟨i, by omega⟩ ≤ r) {t : ℝ}
    (ht : t ∈ Set.Icc (p ⟨0, by omega⟩ - r) (p ⟨J - 1, by omega⟩ + r)) :
    ∃ j : Fin J, t ∈ Set.Icc (p j - r) (p j + r) := by
  by_cases ht0 : t ≤ p ⟨0, by omega⟩ + r
  · exact ⟨⟨0, by omega⟩, ht.1, ht0⟩
  · let S : Finset (Fin J) := Finset.univ.filter fun j ↦ p j - r ≤ t
    have h0_mem : (⟨0, by omega⟩ : Fin J) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩
    let j := S.max' ⟨⟨0, by omega⟩, h0_mem⟩
    have hj_mem : j ∈ S := Finset.max'_mem S _
    have hj_lo : p j - r ≤ t := (Finset.mem_filter.mp hj_mem).2
    refine ⟨j, hj_lo, ?_⟩
    by_cases hj_last : j.1 + 1 < J
    · by_contra hgt
      have hgt' : p j + r < t := not_le.mp hgt
      have hnext_lo : p ⟨j.1 + 1, hj_last⟩ - r ≤ t := by
        linarith [hgap j.1 hj_last]
      have hnext_mem : (⟨j.1 + 1, hj_last⟩ : Fin J) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext_lo⟩
      have hle_max : (⟨j.1 + 1, hj_last⟩ : Fin J) ≤ j := Finset.le_max' S _ hnext_mem
      have hnat : j.1 + 1 ≤ j.1 := Fin.le_def.mp hle_max
      omega
    · have hj_eq : j = ⟨J - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
      rw [hj_eq]; exact ht.2

private lemma norm_sub_mul_unit_eq_conj {z w τ : ℂ} (hτ : ‖τ‖ = 1) :
    ‖z - τ * w‖ = ‖star τ * z - w‖ := by
  have hmul : τ * star τ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hτ, one_pow,
      Complex.ofReal_one]
  have heq : z - τ * w = τ * (star τ * z - w) := by
    rw [mul_sub, ← mul_assoc, hmul, one_mul]
  rw [heq, norm_mul, hτ, one_mul]

private lemma phase_telescope_le {J : ℕ} (hJ : 0 < J) (τ : Fin J → ℂ) {K : ℝ}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < J), ‖τ ⟨i, by omega⟩ - τ ⟨i + 1, hi⟩‖ ≤ K)
    (j : Fin J) :
    ‖τ ⟨0, hJ⟩ - τ j‖ ≤ (j.1 : ℝ) * K := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : k < J := by omega
    have htri := norm_sub_le_norm_sub_add_norm_sub (τ ⟨0, hJ⟩) (τ ⟨k, hk⟩) (τ ⟨k + 1, hm⟩)
    have h1 := ih hk
    have h2 := hstep k hm
    push_cast
    linarith

private lemma ratio_bounds_of_le_Mf {γ Mf Mg : ℝ} (hγ : 0 < γ) (hγ_le : γ ≤ Mf) (hMg : 0 ≤ Mg) :
    let R := max (Mf ^ 2) (Mf + Mg) / min γ (γ ^ 3)
    1 / γ ≤ R ∧ Mf / γ ^ 2 ≤ R ∧ Mf ^ 2 / γ ^ 3 ≤ R ∧ (Mf + Mg) / γ ^ 2 ≤ R := by
  intro R
  have hMf : 0 < Mf := hγ.trans_le hγ_le
  have hmin_pos : 0 < min γ (γ ^ 3) := lt_min hγ (by positivity)
  have hmax_f : Mf ≤ max (Mf ^ 2) (Mf + Mg) :=
    (le_add_of_nonneg_right hMg).trans (le_max_right _ _)
  have hmax_f2 : Mf ^ 2 ≤ max (Mf ^ 2) (Mf + Mg) := le_max_left _ _
  have hmax_fg : Mf + Mg ≤ max (Mf ^ 2) (Mf + Mg) := le_max_right _ _
  have hmin_le_sq : min γ (γ ^ 3) ≤ γ ^ 2 := by
    rcases le_total γ 1 with h1 | h1
    · exact (min_le_right _ _).trans (by nlinarith)
    · exact (min_le_left _ _).trans (by nlinarith)
  have h4 : (Mf + Mg) / γ ^ 2 ≤ R := by
    dsimp only [R]
    rw [div_le_div_iff₀ (by positivity) hmin_pos]
    exact mul_le_mul hmax_fg hmin_le_sq hmin_pos.le (by positivity)
  have h3 : Mf ^ 2 / γ ^ 3 ≤ R := by
    dsimp only [R]
    rw [div_le_div_iff₀ (by positivity) hmin_pos]
    exact mul_le_mul hmax_f2 (min_le_right _ _) hmin_pos.le (by positivity)
  refine ⟨?_, ?_, h3, h4⟩
  · dsimp only [R]
    rw [div_le_div_iff₀ hγ hmin_pos]
    rcases le_total γ 1 with h1 | h1
    · have hmin_eq : min γ (γ ^ 3) = γ ^ 3 := min_eq_right (by nlinarith)
      rw [hmin_eq, one_mul]
      calc γ ^ 3 = γ ^ 2 * γ := by ring
        _ ≤ Mf ^ 2 * γ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ.le hγ_le 2) hγ.le
        _ ≤ max (Mf ^ 2) (Mf + Mg) * γ := mul_le_mul_of_nonneg_right hmax_f2 hγ.le
    · have hmin_eq : min γ (γ ^ 3) = γ := min_eq_left (by nlinarith)
      rw [hmin_eq, one_mul]
      exact le_mul_of_one_le_left hγ.le ((h1.trans hγ_le).trans hmax_f)
  · exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right hMg) (by positivity)).trans h4

/-- Global phase-retrieval stability under Condition **(P)**:
let $f \in V_\beta^\infty(\varphi^\sigma)$ satisfy `SatisfiesCondP f p γ` at
nodes $p_0 < \dots < p_{J-1}$ with $\gamma > 0$, let $r$ be `condPMesh hJ p`, and let
$I = [p_0 - r, p_{J-1} + r]$. Then for every $g \in V_\beta^\infty(\varphi^\sigma)$, there exists
$\tau \in \mathbb{T}$ (`‖τ‖ = 1`) such that
$\|f - \tau g\|_{L^\infty(I)} \le \frac{32\sqrt{2}}{3} C(\sigma, \beta) (J - 1)
e^{r^2/(4\sigma^2)} \frac{\max\{\|f\|_{L^\infty(I)}^2, \|f\|_{L^\infty(I)} +
\|g\|_{L^\infty(I)}\}}{\min\{\gamma, \gamma^3\}}
\||\mathcal{G}_\sigma f|^2 - |\mathcal{G}_\sigma g|^2\|_{\beta/2, \infty}$. -/
theorem thm_main_stability {σ β γ : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {J : ℕ}
    {f g : ℝ → ℂ} {p : Fin J → ℝ} (hP : SatisfiesCondP f p γ)
    (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) (hg : InShiftSpace ⊤ β (gaussianPhi σ) g) :
    let hJ := hP.1
    let r := condPMesh hJ p
    let I := Set.Icc (p ⟨0, by omega⟩ - r) (p ⟨J - 1, by omega⟩ + r)
    ∃ τ : ℂ, ‖τ‖ = 1 ∧
      linfNormOn I (fun t ↦ f t - τ * g t) ≤
        (32 * Real.sqrt 2 / 3) * stabilityConst σ β * ((J : ℝ) - 1) *
          Real.exp (r ^ 2 / (4 * σ ^ 2)) *
          (max (linfNormOn I f ^ 2) (linfNormOn I f + linfNormOn I g) /
            min γ (γ ^ 3)) *
          mixedNorm (β / 2) ⊤
            (fun x s ↦ (((‖gaborTransform σ f x s‖ ^ 2 -
              ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) := by
  obtain ⟨hJ, hp_mono, hγ, hfp_ge⟩ := hP
  dsimp only
  set r : ℝ := condPMesh hJ p
  have hr : 0 < r := condPMesh_pos hJ hp_mono
  let I : Set ℝ := Set.Icc (p ⟨0, by omega⟩ - r) (p ⟨J - 1, by omega⟩ + r)
  have hp_le_last : ∀ j : Fin J, p j ≤ p ⟨J - 1, by omega⟩ := fun j ↦
    hp_mono.monotone (Fin.le_def.mpr (Nat.le_pred_of_lt j.isLt))
  have hp0_le : ∀ j : Fin J, p ⟨0, by omega⟩ ≤ p j := fun j ↦
    hp_mono.monotone (Fin.le_def.mpr (Nat.zero_le _))
  have hIj_sub_I : ∀ j : Fin J, Set.Icc (p j - r) (p j + r) ⊆ I := fun j t ht ↦
    ⟨by linarith [hp0_le j, ht.1], by linarith [hp_le_last j, ht.2]⟩
  have hp_mem_I : ∀ j : Fin J, p j ∈ I := fun j ↦
    hIj_sub_I j ⟨by linarith, by linarith⟩
  have hI_ne : I.Nonempty := ⟨p ⟨0, by omega⟩, hp_mem_I ⟨0, by omega⟩⟩
  have hbdd_If := bddAbove_norm_on_set_of_inShiftSpace_top hσ hβ I hf
  have hbdd_Ig := bddAbove_norm_on_set_of_inShiftSpace_top hσ hβ I hg
  set Mf : ℝ := linfNormOn I f
  set Mg : ℝ := linfNormOn I g
  have hMf_ge_γ : γ ≤ Mf :=
    (hfp_ge ⟨0, by omega⟩).trans (norm_le_linfNormOn hbdd_If (hp_mem_I ⟨0, by omega⟩))
  have hMf_pos : 0 < Mf := hγ.trans_le hMf_ge_γ
  have hMg_nn : 0 ≤ Mg := linfNormOn_nonneg I g
  set M_spec : ℝ := mixedNorm (β / 2) ⊤
    (fun x s ↦ (((‖gaborTransform σ f x s‖ ^ 2 -
      ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ))
  have hM_nn : 0 ≤ M_spec := mixedNorm_nonneg (β / 2) ⊤ _
  have hC_pos : 0 < stabilityConst σ β := stabilityConst_pos hσ hβ
  set B : ℝ := Real.sqrt 2 * M_spec * stabilityConst σ β
  have hB_nn : 0 ≤ B := by positivity
  set E : ℝ := Real.exp (r ^ 2 / (4 * σ ^ 2))
  have hE_ge1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hJ1_ge1 : 1 ≤ (J : ℝ) - 1 := by
    have hJ' : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith
  set R : ℝ := max (Mf ^ 2) (Mf + Mg) / min γ (γ ^ 3)
  have hmin_pos : 0 < min γ (γ ^ 3) := lt_min hγ (by positivity)
  have hR_pos : 0 < R := div_pos (lt_of_lt_of_le (sq_pos_of_pos hMf_pos) (le_max_left _ _)) hmin_pos
  obtain ⟨hR1, hR2, hR3, hR4⟩ := ratio_bounds_of_le_Mf hγ hMf_ge_γ hMg_nn
  by_cases hcase : M_spec ≤ γ ^ 2 / (2 * Real.sqrt 2 * stabilityConst σ β)
  · have hB_le : B ≤ γ ^ 2 / 2 := by
      have h0 := mul_le_mul_of_nonneg_right hcase
        (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC_pos).le
      have h1 : γ ^ 2 / (2 * Real.sqrt 2 * stabilityConst σ β) *
          (Real.sqrt 2 * stabilityConst σ β) = γ ^ 2 / 2 := by
        field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hC_pos.ne']
      calc B = M_spec * (Real.sqrt 2 * stabilityConst σ β) := by dsimp only [B]; ring
        _ ≤ γ ^ 2 / 2 := h0.trans_eq h1
    have hgp_ge : ∀ j : Fin J, γ / 2 ≤ ‖g (p j)‖ := fun j ↦ by
      have hmod : |‖f (p j)‖ ^ 2 - ‖g (p j)‖ ^ 2| ≤ B := by
        have h0 := norm_tensorProd_sub_le_mixedNorm_top hσ hβ hf hg 0 (p j)
        rw [tensorProd_zero, tensorProd_zero, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] at h0
        exact h0
      have hfj_ge := hfp_ge j
      have hfj_pos : 0 < ‖f (p j)‖ := hγ.trans_le hfj_ge
      have hsum_pos : 0 < ‖f (p j)‖ + ‖g (p j)‖ :=
        add_pos_of_pos_of_nonneg hfj_pos (norm_nonneg _)
      have hdiff : |‖f (p j)‖ - ‖g (p j)‖| ≤ γ / 2 := by
        have hfac : |‖f (p j)‖ - ‖g (p j)‖| * (‖f (p j)‖ + ‖g (p j)‖) =
            |‖f (p j)‖ ^ 2 - ‖g (p j)‖ ^ 2| := by
          rw [← abs_of_pos hsum_pos, ← abs_mul]; congr 1; ring
        have hle1 : |‖f (p j)‖ - ‖g (p j)‖| * γ ≤ γ ^ 2 / 2 := by
          calc |‖f (p j)‖ - ‖g (p j)‖| * γ
              ≤ |‖f (p j)‖ - ‖g (p j)‖| * (‖f (p j)‖ + ‖g (p j)‖) :=
                mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (g (p j))]) (abs_nonneg _)
            _ = |‖f (p j)‖ ^ 2 - ‖g (p j)‖ ^ 2| := hfac
            _ ≤ γ ^ 2 / 2 := hmod.trans hB_le
        nlinarith
      linarith [(abs_le.mp hdiff).2]
    have hfp_ne : ∀ j : Fin J, f (p j) ≠ 0 := fun j ↦
      norm_ne_zero_iff.mp (hγ.trans_le (hfp_ge j)).ne'
    have hgp_ne : ∀ j : Fin J, g (p j) ≠ 0 := fun j ↦
      norm_ne_zero_iff.mp ((half_pos hγ).trans_le (hgp_ge j)).ne'
    let τ_fn : Fin J → ℂ := fun j ↦ localPhaseAlign f g (p j)
    have hτ_norm : ∀ j : Fin J, ‖τ_fn j‖ = 1 := fun j ↦
      norm_localPhaseAlign (hfp_ne j) (hgp_ne j)
    have hlinf_Ij_le : ∀ j : Fin J, linfNormOn (Set.Icc (p j - r) (p j + r)) f ≤ Mf := fun j ↦
      linfNormOn_le (Set.nonempty_Icc.mpr (by linarith)) fun t ht ↦
        norm_le_linfNormOn hbdd_If (hIj_sub_I j ht)
    have hcj_le : ∀ j : Fin J,
        localStabilityConst σ r f g (p j) ≤ (2 / γ) * (E + 2 * Mf / (3 * γ)) := fun j ↦ by
      rw [localStabilityConst_def]
      have hinv_g : (‖g (p j)‖)⁻¹ ≤ 2 / γ := by
        rw [← one_div]
        exact (div_le_div_of_nonneg_left zero_le_one (half_pos hγ) (hgp_ge j)).trans_eq (by ring)
      have hsum_ge : 3 * γ / 2 ≤ ‖f (p j)‖ + ‖g (p j)‖ := by linarith [hfp_ge j, hgp_ge j]
      have hfrac_le : linfNormOn (Set.Icc (p j - r) (p j + r)) f / (‖f (p j)‖ + ‖g (p j)‖) ≤
          2 * Mf / (3 * γ) := by
        calc linfNormOn (Set.Icc (p j - r) (p j + r)) f / (‖f (p j)‖ + ‖g (p j)‖)
            ≤ Mf / (‖f (p j)‖ + ‖g (p j)‖) :=
              div_le_div_of_nonneg_right (hlinf_Ij_le j) (by positivity)
          _ ≤ Mf / (3 * γ / 2) :=
              div_le_div_of_nonneg_left hMf_pos.le (by positivity) hsum_ge
          _ = 2 * Mf / (3 * γ) := by ring
      exact mul_le_mul hinv_g (add_le_add le_rfl hfrac_le)
        (add_nonneg (Real.exp_pos _).le (div_nonneg (linfNormOn_nonneg _ _) (by positivity)))
        (by positivity)
    have hstep_le : ∀ (i : ℕ) (hi : i + 1 < J),
        ‖τ_fn ⟨i, by omega⟩ - τ_fn ⟨i + 1, hi⟩‖ ≤
          (2 * B / γ ^ 2) * (E + 2 * Mf / (3 * γ)) + 2 * B / (3 * γ ^ 2) := fun i hi ↦ by
      have hgap_i : |p ⟨i, by omega⟩ - p ⟨i + 1, hi⟩| ≤ r := by
        have hlt : p ⟨i, by omega⟩ < p ⟨i + 1, hi⟩ :=
          hp_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
        exact gap_le_condPMesh hJ p i hi
      have hph := lma_phase_bound_f_denom hσ hβ hr hf hg
        (hfp_ne ⟨i, by omega⟩) (hgp_ne ⟨i, by omega⟩) (hfp_ne ⟨i + 1, hi⟩) (hgp_ne ⟨i + 1, hi⟩)
        hgap_i
      dsimp only at hph
      have hgm_ge := hgp_ge ⟨i + 1, hi⟩
      have hfm_ge := hfp_ge ⟨i + 1, hi⟩
      have h1 : localStabilityConst σ r f g (p ⟨i, by omega⟩) * B / ‖f (p ⟨i + 1, hi⟩)‖ ≤
          (2 * B / γ ^ 2) * (E + 2 * Mf / (3 * γ)) := by
        have hci := mul_le_mul_of_nonneg_right (hcj_le ⟨i, by omega⟩) hB_nn
        calc localStabilityConst σ r f g (p ⟨i, by omega⟩) * B / ‖f (p ⟨i + 1, hi⟩)‖
            ≤ ((2 / γ) * (E + 2 * Mf / (3 * γ)) * B) / ‖f (p ⟨i + 1, hi⟩)‖ :=
              div_le_div_of_nonneg_right hci (by positivity)
          _ ≤ ((2 / γ) * (E + 2 * Mf / (3 * γ)) * B) / γ :=
              div_le_div_of_nonneg_left (by positivity) hγ hfm_ge
          _ = (2 * B / γ ^ 2) * (E + 2 * Mf / (3 * γ)) := by field_simp [hγ.ne']
      have h2 : B / (‖f (p ⟨i + 1, hi⟩)‖ * (‖f (p ⟨i + 1, hi⟩)‖ + ‖g (p ⟨i + 1, hi⟩)‖)) ≤
          2 * B / (3 * γ ^ 2) := by
        have hden : 3 * γ ^ 2 / 2 ≤
            ‖f (p ⟨i + 1, hi⟩)‖ * (‖f (p ⟨i + 1, hi⟩)‖ + ‖g (p ⟨i + 1, hi⟩)‖) := by
          have hsum_i : 3 * γ / 2 ≤ ‖f (p ⟨i + 1, hi⟩)‖ + ‖g (p ⟨i + 1, hi⟩)‖ := by linarith
          calc 3 * γ ^ 2 / 2 = γ * (3 * γ / 2) := by ring
            _ ≤ ‖f (p ⟨i + 1, hi⟩)‖ * (‖f (p ⟨i + 1, hi⟩)‖ + ‖g (p ⟨i + 1, hi⟩)‖) :=
              mul_le_mul hfm_ge hsum_i (by positivity) (by positivity)
        calc B / (‖f (p ⟨i + 1, hi⟩)‖ * (‖f (p ⟨i + 1, hi⟩)‖ + ‖g (p ⟨i + 1, hi⟩)‖))
            ≤ B / (3 * γ ^ 2 / 2) :=
              div_le_div_of_nonneg_left hB_nn (by positivity) hden
          _ = 2 * B / (3 * γ ^ 2) := by ring
      exact hph.trans (add_le_add h1 h2)
    refine ⟨τ_fn ⟨0, by omega⟩, hτ_norm ⟨0, by omega⟩, linfNormOn_le hI_ne fun t ht ↦ ?_⟩
    obtain ⟨j, htj⟩ := mem_subinterval_of_mem_Icc_condP hJ (gap_le_condPMesh hJ p) ht
    have hbdd_sub_j : BddAbove (Set.range fun u : Set.Icc (p j - r) (p j + r) ↦
        ‖f u.1 - τ_fn j * g u.1‖) := by
      obtain ⟨_, Kf, _, hfb⟩ := continuous_and_bdd_of_inShiftSpace_top hσ hβ hf
      obtain ⟨_, Kg, _, hgb⟩ := continuous_and_bdd_of_inShiftSpace_top hσ hβ hg
      refine ⟨Kf + Kg, fun _ ⟨u, hu⟩ ↦ hu ▸ ?_⟩
      exact (norm_sub_le _ _).trans (by
        rw [norm_mul, hτ_norm j, one_mul]; exact add_le_add (hfb u.1) (hgb u.1))
    have hloc_j : ‖f t - τ_fn j * g t‖ ≤ (2 / γ) * (E + 2 * Mf / (3 * γ)) * B :=
      ((norm_le_linfNormOn hbdd_sub_j htj).trans
        (lma_local_stability_interval hσ hβ hr hf hg (hfp_ne j) (hgp_ne j))).trans
        (mul_le_mul_of_nonneg_right (hcj_le j) hB_nn)
    have hshift_tau : ‖f t - τ_fn ⟨0, by omega⟩ * g t‖ ≤
        ‖f t - τ_fn j * g t‖ + ‖τ_fn ⟨0, by omega⟩ - τ_fn j‖ * Mf := by
      rw [norm_sub_mul_unit_eq_conj (hτ_norm ⟨0, by omega⟩),
        norm_sub_mul_unit_eq_conj (hτ_norm j)]
      have hsplit_f : star (τ_fn ⟨0, by omega⟩) * f t - g t =
          (star (τ_fn j) * f t - g t) +
            (star (τ_fn ⟨0, by omega⟩) - star (τ_fn j)) * f t := by ring
      rw [hsplit_f]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, ← star_sub, norm_star]
      exact mul_le_mul_of_nonneg_left (norm_le_linfNormOn hbdd_If ht) (norm_nonneg _)
    set K_step : ℝ := (2 * B / γ ^ 2) * (E + 2 * Mf / (3 * γ)) + 2 * B / (3 * γ ^ 2)
    have hK_nn : 0 ≤ K_step := by dsimp only [K_step]; positivity
    have htele := phase_telescope_le (by omega) τ_fn hstep_le j
    have hj_le_J1 : (j.1 : ℝ) ≤ (J : ℝ) - 1 := by
      have hj1 : j.1 + 1 ≤ J := j.2
      have hj1' : (j.1 : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast hj1
      linarith
    have htele_J1 : ‖τ_fn ⟨0, by omega⟩ - τ_fn j‖ ≤ ((J : ℝ) - 1) * K_step :=
      htele.trans (mul_le_mul_of_nonneg_right hj_le_J1 hK_nn)
    have hcomb1 : ‖f t - τ_fn ⟨0, by omega⟩ * g t‖ ≤
        (2 / γ) * (E + 2 * Mf / (3 * γ)) * B + ((J : ℝ) - 1) * K_step * Mf :=
      hshift_tau.trans (add_le_add hloc_j (mul_le_mul_of_nonneg_right htele_J1 hMf_pos.le))
    have hcomb2 : (2 / γ) * (E + 2 * Mf / (3 * γ)) * B + ((J : ℝ) - 1) * K_step * Mf ≤
        (32 / 3) * ((J : ℝ) - 1) * E * R * B := by
      have htermA : (2 / γ) * E * B ≤ 2 * ((J : ℝ) - 1) * E * R * B := by
        have h0 : 1 / γ ≤ ((J : ℝ) - 1) * R :=
          hR1.trans (le_mul_of_one_le_left hR_pos.le hJ1_ge1)
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 * E)) hB_nn
        have heq : (2 / γ) * E * B = 2 * E * (1 / γ) * B := by ring
        linarith
      have htermB : (2 / γ) * (2 * Mf / (3 * γ)) * B ≤ (4 / 3) * ((J : ℝ) - 1) * E * R * B := by
        have h0 : Mf / γ ^ 2 ≤ ((J : ℝ) - 1) * E * R := by
          calc Mf / γ ^ 2 ≤ R := hR2
            _ ≤ E * R := le_mul_of_one_le_left hR_pos.le hE_ge1
            _ ≤ ((J : ℝ) - 1) * (E * R) := le_mul_of_one_le_left (by positivity) hJ1_ge1
            _ = ((J : ℝ) - 1) * E * R := by ring
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 4 / 3)) hB_nn
        have heq : (2 / γ) * (2 * Mf / (3 * γ)) * B = (4 / 3) * (Mf / γ ^ 2) * B := by ring
        linarith
      have htermC : ((J : ℝ) - 1) * ((2 * B / γ ^ 2) * E) * Mf ≤
          2 * ((J : ℝ) - 1) * E * R * B := by
        have h1 := mul_le_mul_of_nonneg_left hR2 (by positivity : 0 ≤ 2 * ((J : ℝ) - 1) * E * B)
        have heq : ((J : ℝ) - 1) * ((2 * B / γ ^ 2) * E) * Mf =
            (2 * ((J : ℝ) - 1) * E * B) * (Mf / γ ^ 2) := by ring
        linarith
      have htermD : ((J : ℝ) - 1) * ((2 * B / γ ^ 2) * (2 * Mf / (3 * γ))) * Mf ≤
          (4 / 3) * ((J : ℝ) - 1) * E * R * B := by
        have h0 : Mf ^ 2 / γ ^ 3 ≤ E * R := hR3.trans (le_mul_of_one_le_left hR_pos.le hE_ge1)
        have h1 := mul_le_mul_of_nonneg_left h0
          (by positivity : 0 ≤ (4 / 3) * ((J : ℝ) - 1) * B)
        have heq : ((J : ℝ) - 1) * ((2 * B / γ ^ 2) * (2 * Mf / (3 * γ))) * Mf =
            ((4 / 3) * ((J : ℝ) - 1) * B) * (Mf ^ 2 / γ ^ 3) := by ring
        linarith
      have htermE : ((J : ℝ) - 1) * (2 * B / (3 * γ ^ 2)) * Mf ≤
          (2 / 3) * ((J : ℝ) - 1) * E * R * B := by
        have h0 : Mf / γ ^ 2 ≤ E * R := hR2.trans (le_mul_of_one_le_left hR_pos.le hE_ge1)
        have h1 := mul_le_mul_of_nonneg_left h0
          (by positivity : 0 ≤ (2 / 3) * ((J : ℝ) - 1) * B)
        have heq : ((J : ℝ) - 1) * (2 * B / (3 * γ ^ 2)) * Mf =
            ((2 / 3) * ((J : ℝ) - 1) * B) * (Mf / γ ^ 2) := by ring
        linarith
      have hexpand : (2 / γ) * (E + 2 * Mf / (3 * γ)) * B + ((J : ℝ) - 1) * K_step * Mf =
          (2 / γ) * E * B + (2 / γ) * (2 * Mf / (3 * γ)) * B +
            ((J : ℝ) - 1) * ((2 * B / γ ^ 2) * E) * Mf +
            ((J : ℝ) - 1) * ((2 * B / γ ^ 2) * (2 * Mf / (3 * γ))) * Mf +
            ((J : ℝ) - 1) * (2 * B / (3 * γ ^ 2)) * Mf := by
        dsimp only [K_step]; ring
      have h26_le_32 : (26 / 3 : ℝ) * (((J : ℝ) - 1) * E * R * B) ≤
          (32 / 3 : ℝ) * (((J : ℝ) - 1) * E * R * B) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      rw [hexpand]
      linarith
    exact (hcomb1.trans hcomb2).trans_eq (by dsimp only [B]; ring)
  · have hcase' : γ ^ 2 / (2 * Real.sqrt 2 * stabilityConst σ β) < M_spec := not_le.mp hcase
    have hB_gt : 1 ≤ 2 * B / γ ^ 2 := by
      have h0 : γ ^ 2 / 2 < B := by
        have hm := mul_lt_mul_of_pos_right hcase'
          (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC_pos)
        have h1 : γ ^ 2 / (2 * Real.sqrt 2 * stabilityConst σ β) *
            (Real.sqrt 2 * stabilityConst σ β) = γ ^ 2 / 2 := by
          field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hC_pos.ne']
        calc γ ^ 2 / 2
            = γ ^ 2 / (2 * Real.sqrt 2 * stabilityConst σ β) *
                (Real.sqrt 2 * stabilityConst σ β) := h1.symm
          _ < M_spec * (Real.sqrt 2 * stabilityConst σ β) := hm
          _ = B := by dsimp only [B]; ring
      rw [le_div_iff₀ (sq_pos_of_pos hγ)]
      linarith
    refine ⟨1, norm_one, linfNormOn_le hI_ne fun t ht ↦ ?_⟩
    rw [one_mul]
    have hpt : ‖f t - g t‖ ≤ Mf + Mg :=
      (norm_sub_le _ _).trans
        (add_le_add (norm_le_linfNormOn hbdd_If ht) (norm_le_linfNormOn hbdd_Ig ht))
    have hfg_le : Mf + Mg ≤ (32 / 3) * ((J : ℝ) - 1) * E * R * B := by
      calc Mf + Mg
          ≤ (Mf + Mg) * (2 * B / γ ^ 2) :=
            le_mul_of_one_le_right (add_nonneg hMf_pos.le hMg_nn) hB_gt
        _ = 2 * ((Mf + Mg) / γ ^ 2) * B := by ring
        _ ≤ 2 * R * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR4 zero_le_two) hB_nn
        _ ≤ 2 * (((J : ℝ) - 1) * E * R) * B := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) hB_nn
            calc R ≤ E * R := le_mul_of_one_le_left hR_pos.le hE_ge1
              _ ≤ ((J : ℝ) - 1) * (E * R) := le_mul_of_one_le_left (by positivity) hJ1_ge1
              _ = ((J : ℝ) - 1) * E * R := by ring
        _ ≤ (32 / 3) * ((J : ℝ) - 1) * E * R * B := by
            have hprod_nn : 0 ≤ ((J : ℝ) - 1) * E * R * B := by positivity
            nlinarith
    exact (hpt.trans hfg_le).trans_eq (by dsimp only [B]; ring)

/-- Quotient-distance formulation of global phase-retrieval stability under Condition **(P)**:
$\inf_{\tau \in \mathbb{T}} \|f - \tau g\|_{L^\infty(I)} \le \frac{32\sqrt{2}}{3}
C(\sigma, \beta) (J - 1) e^{r^2/(4\sigma^2)}
\frac{\max\{\|f\|_{L^\infty(I)}^2, \|f\|_{L^\infty(I)} + \|g\|_{L^\infty(I)}\}}
{\min\{\gamma, \gamma^3\}} \||\mathcal{G}_\sigma f|^2 -
|\mathcal{G}_\sigma g|^2\|_{\beta/2, \infty}$. -/
theorem thm_main_stability_iInf {σ β γ : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {J : ℕ}
    {f g : ℝ → ℂ} {p : Fin J → ℝ} (hP : SatisfiesCondP f p γ)
    (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) (hg : InShiftSpace ⊤ β (gaussianPhi σ) g) :
    let hJ := hP.1
    let r := condPMesh hJ p
    let I := Set.Icc (p ⟨0, by omega⟩ - r) (p ⟨J - 1, by omega⟩ + r)
    (⨅ τ : {z : ℂ // ‖z‖ = 1}, linfNormOn I (fun t ↦ f t - τ.1 * g t)) ≤
      (32 * Real.sqrt 2 / 3) * stabilityConst σ β * ((J : ℝ) - 1) *
        Real.exp (r ^ 2 / (4 * σ ^ 2)) *
        (max (linfNormOn I f ^ 2) (linfNormOn I f + linfNormOn I g) /
          min γ (γ ^ 3)) *
        mixedNorm (β / 2) ⊤
          (fun x s ↦ (((‖gaborTransform σ f x s‖ ^ 2 -
            ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) := by
  intro hJ r I
  obtain ⟨τ, hτ, hbd⟩ := thm_main_stability hσ hβ hP hf hg
  have hbdd_inf : BddBelow (Set.range fun u : {z : ℂ // ‖z‖ = 1} ↦
      linfNormOn I (fun t ↦ f t - u.1 * g t)) :=
    ⟨0, fun _ ⟨u, hu⟩ ↦ hu ▸ linfNormOn_nonneg _ _⟩
  exact (ciInf_le hbdd_inf ⟨τ, hτ⟩).trans hbd

end Papers.arxiv_2109_02494
end
