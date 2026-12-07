module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. R. Parthasarathy,
"A pedagogical note on the computation of relative entropy of two n-mode gaussian states",
arXiv:2102.06708 (v2), https://arxiv.org/abs/2102.06708. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06708.PetzRenyiLimit

import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Extended-Temperature Petz–Rényi Relative Entropy and Vacuum-Mode Divergence ($t_k \le \infty$)

This module extends the Section 6 Petz–Rényi decomposition and $\alpha \to 1^-$ convergence theory
of K. R. Parthasarathy, *"A pedagogical note on the computation of relative entropy of two $n$-mode
gaussian states"*, `arXiv:2102.06708v2`, to the full line 548 regime $0 < s_k < \infty$ and
$0 < t_k \le \infty$ (`EReal`), allowing vacuum modes $t_k = \infty$ in the reference state
$\sigma$.

## Main declarations

* `Papers.«arxiv-2102.06708».extendedThermalNormProd_pos`,
  `Papers.«arxiv-2102.06708».posDef_extendedPetzRenyiCovSum`,
  `Papers.«arxiv-2102.06708».det_extendedPetzRenyiCovSum_pos`,
  `Papers.«arxiv-2102.06708».extendedGaussianOverlapTrace_pos`:
  positivity of the extended Wigner overlap trace and combined covariance matrix for
  $0 < \alpha < 1$, $0 < s_k < \infty$, and $0 < t_k \le \infty$ (Section 6, line 548, Eq. 6.11).
* `Papers.«arxiv-2102.06708».extendedGaussianPetzRenyi_eq_neg_inv_one_sub_mul_log_overlap`,
  `Papers.«arxiv-2102.06708».extendedGaussianPetzRenyi_eq_inv_sub_one_mul_log_overlap`,
  `Papers.«arxiv-2102.06708».extendedPetzRenyiTermIII_nonneg`:
  extended four-term decomposition and nonnegativity of $\mathcal{R}_\alpha^{III}$
  (Eq. 6.12–6.16).
* `Papers.«arxiv-2102.06708».extendedTopMask`,
  `Papers.«arxiv-2102.06708».extendedPetzRenyiB_mul_cov_mul_extendedPetzRenyiB`,
  `Papers.«arxiv-2102.06708».extendedPetzRenyiTermII_add_extendedPetzRenyiTermIV`:
  block-diagonal scaling and exact cancellation of singular $\log(1 - e^{-t_k(1-\alpha)})$ terms
  across finite-temperature modes $t_k < \infty$.
* `Papers.«arxiv-2102.06708».marginalCov_symplectic_conj_thermalDiag_ne_half_one`,
  `Papers.«arxiv-2102.06708».extendedGaussianRelativeEntropy_of_exists_top`,
  `Papers.«arxiv-2102.06708».one_lt_det_add_half_one_of_isGaussianCovariance`:
  impossibility of a vacuum marginal in a finite-temperature Gaussian state $\rho$, extended
  Umegaki divergence $S(\rho \parallel \sigma) = \infty$ whenever $\exists k,\, t_k = \infty$,
  and the strict Williamson determinant bound $\det(A + \tfrac{1}{2}I) > 1$.
* `Papers.«arxiv-2102.06708».tendsto_extendedGaussianPetzRenyi_atTop_of_exists_top`,
  `Papers.«arxiv-2102.06708».tendsto_extendedGaussianPetzRenyi_nhdsLT_one`:
  divergence $S_\alpha(\rho \parallel \sigma) \to +\infty$ as $\alpha \to 1^-$ when
  $\exists k,\, t_k = \infty$, and unified convergence
  $\lim_{\alpha \to 1^-} S_\alpha(\rho \parallel \sigma) = S(\rho \parallel \sigma)$ in
  $\mathrm{EReal}$ for all $0 < s_k < \infty$ and $0 < t_k \le \infty$.

## Source correspondence

* Section 6, lines 548–708 of `arXiv:2102.06708v2` (`main.tex`).

## Formalization notes

* See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Matrix Complex Filter Topology
open scoped BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

private theorem ereal_coe_mul_pos {c : ℝ} (hc : 0 < c) {x : EReal} (hx : (0 : EReal) < x) :
    (0 : EReal) < (c : EReal) * x := by
  by_cases htop : x = ⊤
  · rw [htop, EReal.coe_mul_top_of_pos hc]; exact EReal.zero_lt_top
  · rw [← EReal.coe_toReal htop hx.ne_bot, ← EReal.coe_mul, EReal.coe_pos]
    exact mul_pos hc (EReal.toReal_pos hx htop)

private theorem ereal_coe_mul_lt_top_iff {c : ℝ} (hc : 0 < c) {x : EReal}
    (hx : (0 : EReal) < x) : (c : EReal) * x < ⊤ ↔ x < ⊤ := by
  simp only [lt_top_iff_ne_top, ne_eq]
  refine not_congr ⟨fun htop ↦ ?_, fun htop ↦ ?_⟩
  · by_contra hne
    rw [← EReal.coe_toReal hne hx.ne_bot, ← EReal.coe_mul] at htop
    exact EReal.coe_ne_top _ htop
  · rw [htop, EReal.coe_mul_top_of_pos hc]

private theorem toReal_ereal_coe_mul {c : ℝ} {x : EReal} (hx : (0 : EReal) < x)
    (htop : x < ⊤) : ((c : EReal) * x).toReal = c * x.toReal := by
  conv_lhs => rw [← EReal.coe_toReal htop.ne_top hx.ne_bot, ← EReal.coe_mul, EReal.toReal_coe]

private theorem tendsto_finset_sum_filter {α ι : Type*} {s : Finset ι}
    {l : Filter α} {f : ι → α → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem tendsto_matrix_diagonal {ι α : Type*} [DecidableEq ι] {l : Filter α}
    {d : α → ι → ℝ} {d₀ : ι → ℝ} (hd : ∀ i : ι, Tendsto (fun x ↦ d x i) l (𝓝 (d₀ i))) :
    Tendsto (fun x ↦ Matrix.diagonal (d x)) l (𝓝 (Matrix.diagonal d₀)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst hij; simpa only [Matrix.diagonal_apply_eq] using hd i
  · simpa only [Matrix.diagonal_apply_ne _ hij] using tendsto_const_nhds

private theorem tendsto_thermalDiag {α₀ : ℝ} {s : Fin n → ℝ}
    (hs : ∀ k : Fin n, 0 < α₀ * s k) {l : Filter ℝ} {f : ℝ → ℝ}
    (hf : Tendsto f l (𝓝 α₀)) :
    Tendsto (fun x : ℝ ↦ thermalDiag (fun k ↦ f x * s k)) l
      (𝓝 (thermalDiag (fun k ↦ α₀ * s k))) := by
  simp_rw [thermalDiag_eq_diagonal]
  have hcoth (k : Fin n) :
      Tendsto (fun x : ℝ ↦ cothHalf (f x * s k)) l (𝓝 (cothHalf (α₀ * s k))) := by
    have hne : 1 - Real.exp (-(α₀ * s k)) ≠ 0 := (one_sub_exp_neg_pos (hs k)).ne'
    have hc : ContinuousAt (fun x : ℝ ↦ (1 / 2) * ((1 + Real.exp (-x)) / (1 - Real.exp (-x))))
        (α₀ * s k) :=
      continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) hne)
    have h1 : ContinuousAt cothHalf (α₀ * s k) :=
      hc.congr (Filter.Eventually.of_forall fun x ↦ (cothHalf_def x).symm)
    exact h1.tendsto.comp (hf.mul tendsto_const_nhds)
  refine tendsto_matrix_diagonal ?_
  rintro (k | k) <;> exact hcoth k

private theorem continuous_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) :=
  Continuous.matrix_det continuous_id

/-! ### 1. Extended positivity, Wigner overlap, and four-term decomposition -/

/-- Positivity of the extended thermal normalization factor
$p(\mathbf{r}) = \prod_{r_k < \infty} (1 - e^{-r_k})$ for $0 < r_k \le \infty$
(Section 6, lines 548–554). -/
theorem extendedThermalNormProd_pos {r : Fin n → EReal}
    (hr : ∀ k : Fin n, (0 : EReal) < r k) : 0 < extendedThermalNormProd r := by
  rw [extendedThermalNormProd_def]
  refine Finset.prod_pos fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  exact one_sub_exp_neg_pos (EReal.toReal_pos (hr k) hk.2.ne_top)

/-- For $0 < \alpha < 1$, $0 < s_k < \infty$, and $0 < t_k \le \infty$, the extended combined
covariance sum $L_\rho^T D(\alpha \mathbf{s}) L_\rho + D((1-\alpha)\mathbf{t})$ is positive
definite (Section 6, line 548 and Eq. 6.11, 6.15, 6.16). -/
theorem posDef_extendedPetzRenyiCovSum {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    (extendedPetzRenyiCovSum α s t L_ρ).PosDef := by
  rw [extendedPetzRenyiCovSum_def]
  have h1 : (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1).PosDef :=
    ((isGaussianCovariance_thermalDiag (fun k ↦ mul_pos hα (hs k))).symplectic_conj L_ρ.2).posDef
  have ht_pos (k : Fin n) : (0 : EReal) < ((1 - α : ℝ) : EReal) * t k :=
    ereal_coe_mul_pos (sub_pos.mpr hα1) (ht k)
  have h2 : (extendedThermalDiag (fun k ↦ ((1 - α : ℝ) : EReal) * t k)).PosDef :=
    (isGaussianCovariance_extendedThermalDiag ht_pos).posDef
  exact h1.add h2

/-- Strict positivity of
$\det(L_\rho^T D(\alpha\mathbf{s}) L_\rho + D((1-\alpha)\mathbf{t}))$ for $0 < \alpha < 1$,
$0 < s_k < \infty$, and $0 < t_k \le \infty$. -/
theorem det_extendedPetzRenyiCovSum_pos {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    0 < (extendedPetzRenyiCovSum α s t L_ρ).det :=
  (posDef_extendedPetzRenyiCovSum hα hα1 hs ht L_ρ).det_pos

/-- **Extended Equation (6.11) positivity**: for $0 < \alpha < 1$, $0 < s_k < \infty$, and
$0 < t_k \le \infty$, Wigner's extended Gaussian overlap trace $\mathrm{Tr}(\rho^\alpha
\sigma^{1-\alpha})$ is strictly positive. -/
theorem extendedGaussianOverlapTrace_pos {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    0 < extendedGaussianOverlapTrace α s t m_ρ L_ρ := by
  rw [extendedGaussianOverlapTrace_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  exact mul_pos
    (mul_pos
      (div_pos (Real.rpow_pos_of_pos (thermalNormProd_pos hs) α)
        (thermalNormProd_pos fun k ↦ mul_pos hα (hs k)))
      (div_pos (Real.rpow_pos_of_pos (extendedThermalNormProd_pos ht) (1 - α))
        (extendedThermalNormProd_pos fun k ↦ ereal_coe_mul_pos h1α (ht k))))
    (div_pos (Real.exp_pos _)
      (Real.sqrt_pos.mpr (det_extendedPetzRenyiCovSum_pos hα hα1 hs ht L_ρ)))

/-- **Extended Equations (6.12)–(6.16)**: for $0 < \alpha < 1$,
$0 < s_k < \infty$, and $0 < t_k \le \infty$, taking $-\frac{1}{1-\alpha}\log$ of
`extendedGaussianOverlapTrace` yields the extended four-term decomposition. -/
theorem extendedGaussianPetzRenyi_eq_neg_inv_one_sub_mul_log_overlap {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    -(1 / (1 - α)) * Real.log (extendedGaussianOverlapTrace α s t m_ρ L_ρ) =
      extendedGaussianPetzRenyi α s t m_ρ L_ρ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_ne : 1 - α ≠ 0 := h1α.ne'
  have hps : 0 < thermalNormProd s := thermalNormProd_pos hs
  have hpαs : 0 < thermalNormProd (fun k ↦ α * s k) :=
    thermalNormProd_pos fun k ↦ mul_pos hα (hs k)
  have hpt : 0 < extendedThermalNormProd t := extendedThermalNormProd_pos ht
  have hp1αt : 0 < extendedThermalNormProd (fun k ↦ ((1 - α : ℝ) : EReal) * t k) :=
    extendedThermalNormProd_pos fun k ↦ ereal_coe_mul_pos h1α (ht k)
  have hdet : 0 < (extendedPetzRenyiCovSum α s t L_ρ).det :=
    det_extendedPetzRenyiCovSum_pos hα hα1 hs ht L_ρ
  have hratio_s : 0 < thermalNormProd s ^ α / thermalNormProd (fun k ↦ α * s k) :=
    div_pos (Real.rpow_pos_of_pos hps α) hpαs
  have hratio_t :
      0 < extendedThermalNormProd t ^ (1 - α) /
        extendedThermalNormProd (fun k ↦ ((1 - α : ℝ) : EReal) * t k) :=
    div_pos (Real.rpow_pos_of_pos hpt (1 - α)) hp1αt
  have hratio_exp :
      0 < Real.exp (-dotProduct (tildeMean m_ρ)
          ((extendedPetzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ))) /
        Real.sqrt (extendedPetzRenyiCovSum α s t L_ρ).det :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hdet)
  have hlog_ps : Real.log (thermalNormProd s ^ α / thermalNormProd (fun k ↦ α * s k)) =
      ∑ k : Fin n,
        (α * Real.log (1 - Real.exp (-s k)) - Real.log (1 - Real.exp (-(α * s k)))) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hps α).ne' hpαs.ne', Real.log_rpow hps,
      thermalNormProd_def, thermalNormProd_def,
      Real.log_prod (fun k _ ↦ (one_sub_exp_neg_pos (hs k)).ne'),
      Real.log_prod (fun k _ ↦ (one_sub_exp_neg_pos (mul_pos hα (hs k))).ne'),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hfilt :
      Finset.univ.filter (fun k : Fin n ↦ ((1 - α : ℝ) : EReal) * t k < ⊤) =
        Finset.univ.filter (fun k : Fin n ↦ t k < ⊤) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ereal_coe_mul_lt_top_iff h1α (ht k)
  have hlog_pt :
      Real.log (extendedThermalNormProd t ^ (1 - α) /
          extendedThermalNormProd (fun k ↦ ((1 - α : ℝ) : EReal) * t k)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
          ((1 - α) * Real.log (1 - Real.exp (-(t k).toReal)) -
            Real.log (1 - Real.exp (-(t k).toReal * (1 - α)))) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hpt (1 - α)).ne' hp1αt.ne', Real.log_rpow hpt,
      extendedThermalNormProd_def, extendedThermalNormProd_def, hfilt,
      Real.log_prod fun k hk ↦ ?_, Real.log_prod fun k hk ↦ ?_,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      rw [toReal_ereal_coe_mul (ht k) hk.2]
      rw [show -((1 - α) * (t k).toReal) = -(t k).toReal * (1 - α) by ring]
    · rw [Finset.mem_filter] at hk
      have hpos : 0 < (((1 - α : ℝ) : EReal) * t k).toReal := by
        rw [toReal_ereal_coe_mul (ht k) hk.2]
        exact mul_pos h1α (EReal.toReal_pos (ht k) hk.2.ne_top)
      exact (one_sub_exp_neg_pos hpos).ne'
    · rw [Finset.mem_filter] at hk
      exact (one_sub_exp_neg_pos (EReal.toReal_pos (ht k) hk.2.ne_top)).ne'
  have hlog_exp : Real.log (Real.exp (-dotProduct (tildeMean m_ρ)
      ((extendedPetzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ))) /
        Real.sqrt (extendedPetzRenyiCovSum α s t L_ρ).det) =
      -dotProduct (tildeMean m_ρ)
          ((extendedPetzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ)) -
        (1 / 2) * Real.log (extendedPetzRenyiCovSum α s t L_ρ).det := by
    rw [Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hdet).ne',
      Real.log_exp, Real.log_sqrt hdet.le]
    ring
  rw [extendedGaussianOverlapTrace_def,
    Real.log_mul (mul_pos hratio_s hratio_t).ne' hratio_exp.ne',
    Real.log_mul hratio_s.ne' hratio_t.ne', hlog_ps, hlog_pt, hlog_exp,
    extendedGaussianPetzRenyi_def, petzRenyiTermI_def, extendedPetzRenyiTermII_def,
    extendedPetzRenyiTermIII_def, extendedPetzRenyiTermIV_def]
  have htermII :
      -(1 / (1 - α)) * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
          ((1 - α) * Real.log (1 - Real.exp (-(t k).toReal)) -
            Real.log (1 - Real.exp (-(t k).toReal * (1 - α)))) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
          (-Real.log (1 - Real.exp (-(t k).toReal)) +
            (1 / (1 - α)) * Real.log (1 - Real.exp (-(t k).toReal * (1 - α)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [h1α_ne]; ring
  have htermIV :
      (1 / (2 * (1 - α))) * Real.log (extendedPetzRenyiCovSum α s t L_ρ).det =
        (1 / (1 - α)) * ((1 / 2) * Real.log (extendedPetzRenyiCovSum α s t L_ρ).det) := by
    field_simp [h1α_ne]
  rw [htermIV]
  linear_combination htermII

/-- Equivalent prefactor form
$\frac{1}{\alpha - 1}\log\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha}) =
\mathcal{R}_\alpha^I + \mathcal{R}_\alpha^{II} + \mathcal{R}_\alpha^{III} +
\mathcal{R}_\alpha^{IV}$ for $0 < \alpha < 1$, $0 < s_k < \infty$, and $0 < t_k \le \infty$
(Section 6, line 548 and Eq. 6.11–6.16). -/
theorem extendedGaussianPetzRenyi_eq_inv_sub_one_mul_log_overlap {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    (1 / (α - 1)) * Real.log (extendedGaussianOverlapTrace α s t m_ρ L_ρ) =
      extendedGaussianPetzRenyi α s t m_ρ L_ρ := by
  have h1 : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have h2 : α - 1 ≠ 0 := (sub_neg.mpr hα1).ne
  rw [show (1 : ℝ) / (α - 1) = -(1 / (1 - α)) by field_simp [h1, h2]; ring]
  exact extendedGaussianPetzRenyi_eq_neg_inv_one_sub_mul_log_overlap hα hα1 hs ht m_ρ L_ρ

/-- Nonnegativity of the extended mean-shift quadratic term $\mathcal{R}_\alpha^{III} \ge 0$ for
all $0 < \alpha < 1$, $0 < s_k < \infty$, and $0 < t_k \le \infty$. -/
theorem extendedPetzRenyiTermIII_nonneg {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    0 ≤ extendedPetzRenyiTermIII α s t m_ρ L_ρ := by
  rw [extendedPetzRenyiTermIII_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hinv_pos : (extendedPetzRenyiCovSum α s t L_ρ)⁻¹.PosDef :=
    (posDef_extendedPetzRenyiCovSum hα hα1 hs ht L_ρ).inv
  exact mul_nonneg (one_div_nonneg.mpr h1α.le)
    (hinv_pos.posSemidef.dotProduct_mulVec_nonneg (tildeMean m_ρ))

/-! ### 2. Mixed finite/infinite mode block cancellation in
$\mathcal{R}_\alpha^{II} + \mathcal{R}_\alpha^{IV}$ -/

/-- The diagonal residual mask matching `extendedPetzRenyiB * D((1-α)t) * extendedPetzRenyiB`:
$1$ on finite-temperature modes $t_k < \infty$ and $\frac{1}{2}$ on vacuum modes $t_k = \infty$. -/
def extendedTopMask (t : Fin n → EReal) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.diagonal
    (Sum.elim
      (fun k ↦ if t k < ⊤ then 1 else 1 / 2)
      (fun k ↦ if t k < ⊤ then 1 else 1 / 2))

theorem extendedTopMask_def (t : Fin n → EReal) :
    extendedTopMask t =
      Matrix.diagonal
        (Sum.elim
          (fun k ↦ if t k < ⊤ then 1 else 1 / 2)
          (fun k ↦ if t k < ⊤ then 1 else 1 / 2)) := by rfl

@[simp]
theorem extendedTopMask_coe (t : Fin n → ℝ) :
    extendedTopMask (fun k ↦ (t k : EReal)) = 1 := by
  ext (i | i) (j | j) <;>
    simp [extendedTopMask_def, EReal.coe_lt_top, Matrix.diagonal_apply, Matrix.one_apply]

private theorem extendedPetzRenyiB_mul_thermalDiag_mul_extendedPetzRenyiB {α : ℝ} (hα1 : α < 1)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k) :
    extendedPetzRenyiB α t *
        extendedThermalDiag (fun k ↦ ((1 - α : ℝ) : EReal) * t k) *
        extendedPetzRenyiB α t =
      extendedTopMask t := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [extendedPetzRenyiB_def, extendedThermalDiag_def, Matrix.williamsonDiag_eq_diagonal_sumElim,
    extendedTopMask_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext (k | k) <;>
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hfin : t k < ⊤
    · have htpos : 0 < (1 - α) * (t k).toReal :=
        mul_pos h1α (EReal.toReal_pos (ht k) hfin.ne_top)
      have hcoth : 0 < cothHalf ((1 - α) * (t k).toReal) :=
        lt_trans (by norm_num) (one_half_lt_cothHalf htpos)
      have hne : Real.sqrt (cothHalf ((1 - α) * (t k).toReal)) ≠ 0 :=
        (Real.sqrt_pos.mpr hcoth).ne'
      have hext :
          extendedCothHalf (((1 - α : ℝ) : EReal) * t k) = cothHalf ((1 - α) * (t k).toReal) := by
        conv_lhs =>
          rw [← EReal.coe_toReal hfin.ne_top (ht k).ne_bot, ← EReal.coe_mul, extendedCothHalf_coe]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hfin).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hfin).elim, hext]
      calc (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹ *
              cothHalf ((1 - α) * (t k).toReal) *
              (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹
          = (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)) *
                Real.sqrt (cothHalf ((1 - α) * (t k).toReal))) *
              ((Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹ *
                (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹) := by
            rw [Real.mul_self_sqrt hcoth.le]; ring
        _ = 1 := by field_simp [hne]
    · have htop : t k = ⊤ := top_le_iff.mp (not_lt.mp hfin)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfin,
        ite_eq_right_iff.mpr fun h ↦ absurd h hfin, htop,
        EReal.coe_mul_top_of_pos h1α, extendedCothHalf_top]
      ring

/-- Congruence of `extendedPetzRenyiCovSum` by `extendedPetzRenyiB`:
$B_\alpha (L_\rho^T D(\alpha\mathbf{s}) L_\rho + D((1-\alpha)\mathbf{t})) B_\alpha =
\mathrm{extendedTopMask}(t) + B_\alpha L_\rho^T D(\alpha\mathbf{s}) L_\rho B_\alpha$. -/
theorem extendedPetzRenyiB_mul_cov_mul_extendedPetzRenyiB {α : ℝ} (hα1 : α < 1)
    (s : Fin n → ℝ) {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedPetzRenyiB α t * extendedPetzRenyiCovSum α s t L_ρ * extendedPetzRenyiB α t =
      extendedTopMask t +
        extendedPetzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
          extendedPetzRenyiB α t := by
  rw [extendedPetzRenyiCovSum_def, Matrix.mul_add, Matrix.add_mul,
    extendedPetzRenyiB_mul_thermalDiag_mul_extendedPetzRenyiB hα1 ht, add_comm]

/-- **Extended exact finite-mode cancellation** of the singular terms in
$\mathcal{R}_\alpha^{II} + \mathcal{R}_\alpha^{IV}$ for $0 < \alpha < 1$, $0 < s_k < \infty$,
and $0 < t_k \le \infty$. -/
theorem extendedPetzRenyiTermII_add_extendedPetzRenyiTermIV {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedPetzRenyiTermII α t + extendedPetzRenyiTermIV α s t L_ρ =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
          (-Real.log (1 - Real.exp (-(t k).toReal)) +
            (1 / (1 - α)) * Real.log ((1 + Real.exp (-(t k).toReal * (1 - α))) / 2))) +
        (1 / (2 * (1 - α))) *
          Real.log
            (extendedTopMask t +
              extendedPetzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
                extendedPetzRenyiB α t).det := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let d_fin : Fin n → ℝ := fun k ↦ if t k < ⊤ then cothHalf ((1 - α) * (t k).toReal) else 1
  let D_fin : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.diagonal (Sum.elim d_fin d_fin)
  have hd_fin_pos (k : Fin n) : 0 < d_fin k := by
    dsimp only [d_fin]
    split_ifs with hfin
    · exact lt_trans (by norm_num)
        (one_half_lt_cothHalf (mul_pos h1α (EReal.toReal_pos (ht k) hfin.ne_top)))
    · exact zero_lt_one
  have hD_fin_pos : 0 < D_fin.det := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_pos fun p _ ↦ ?_
    cases p with
    | inl k => exact hd_fin_pos k
    | inr k => exact hd_fin_pos k
  have hD_fin_mul : D_fin * extendedPetzRenyiB α t * extendedPetzRenyiB α t = 1 := by
    rw [extendedPetzRenyiB_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    ext (k | k) <;>
    · dsimp only [d_fin, Sum.elim_inl, Sum.elim_inr]
      split_ifs with hfin
      · have hc : 0 < cothHalf ((1 - α) * (t k).toReal) :=
          lt_trans (by norm_num)
            (one_half_lt_cothHalf (mul_pos h1α (EReal.toReal_pos (ht k) hfin.ne_top)))
        have hne : Real.sqrt (cothHalf ((1 - α) * (t k).toReal)) ≠ 0 :=
          (Real.sqrt_pos.mpr hc).ne'
        calc cothHalf ((1 - α) * (t k).toReal) *
                (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹ *
                (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹
            = (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)) *
                  Real.sqrt (cothHalf ((1 - α) * (t k).toReal))) *
                ((Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹ *
                  (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹) := by
              rw [Real.mul_self_sqrt hc.le]; ring
          _ = 1 := by field_simp [hne]
      · simp
  have hdet_DBB : D_fin.det * (extendedPetzRenyiB α t).det * (extendedPetzRenyiB α t).det = 1 := by
    have h1 := congrArg Matrix.det hD_fin_mul
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h1
    exact h1
  have hB_cov := congrArg Matrix.det
    (extendedPetzRenyiB_mul_cov_mul_extendedPetzRenyiB hα1 s ht L_ρ)
  rw [Matrix.det_mul, Matrix.det_mul] at hB_cov
  have hfact :
      (extendedPetzRenyiCovSum α s t L_ρ).det =
        D_fin.det *
          (extendedTopMask t +
            extendedPetzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
              extendedPetzRenyiB α t).det := by
    calc (extendedPetzRenyiCovSum α s t L_ρ).det
        = (extendedPetzRenyiCovSum α s t L_ρ).det *
            (D_fin.det * (extendedPetzRenyiB α t).det * (extendedPetzRenyiB α t).det) := by
          rw [hdet_DBB, mul_one]
      _ = D_fin.det * ((extendedPetzRenyiB α t).det * (extendedPetzRenyiCovSum α s t L_ρ).det *
            (extendedPetzRenyiB α t).det) := by ring
      _ = D_fin.det *
            (extendedTopMask t +
              extendedPetzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
                extendedPetzRenyiB α t).det := by rw [hB_cov]
  have hdet_sum : 0 < (extendedPetzRenyiCovSum α s t L_ρ).det :=
    det_extendedPetzRenyiCovSum_pos hα hα1 hs ht L_ρ
  have hdet_K :
      0 < (extendedTopMask t +
          extendedPetzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
            extendedPetzRenyiB α t).det :=
    pos_of_mul_pos_right (hfact ▸ hdet_sum) hD_fin_pos.le
  have hD_fin_det : D_fin.det = ∏ k : Fin n, d_fin k ^ 2 := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [sq]
  have hlog_D :
      Real.log D_fin.det =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
          2 * (Real.log ((1 + Real.exp (-(t k).toReal * (1 - α))) / 2) -
            Real.log (1 - Real.exp (-(t k).toReal * (1 - α)))) := by
    rw [hD_fin_det, Real.log_prod fun k _ ↦ pow_ne_zero 2 (hd_fin_pos k).ne',
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hfin : t k < ⊤
    · simp only [d_fin, hfin, ↓reduceIte]
      have hpos : 0 < (1 - α) * (t k).toReal :=
        mul_pos h1α (EReal.toReal_pos (ht k) hfin.ne_top)
      have h1 : 0 < (1 + Real.exp (-(t k).toReal * (1 - α))) / 2 := by positivity
      have h2 : 0 < 1 - Real.exp (-(t k).toReal * (1 - α)) := by
        rw [show -(t k).toReal * (1 - α) = -((1 - α) * (t k).toReal) by ring]
        exact one_sub_exp_neg_pos hpos
      have hcoth : cothHalf ((1 - α) * (t k).toReal) =
          ((1 + Real.exp (-(t k).toReal * (1 - α))) / 2) /
            (1 - Real.exp (-(t k).toReal * (1 - α))) := by
        rw [cothHalf_def, show -((1 - α) * (t k).toReal) = -(t k).toReal * (1 - α) by ring]
        ring
      rw [Real.log_pow, hcoth, Real.log_div h1.ne' h2.ne']; norm_num
    · simp [d_fin, hfin]
  rw [extendedPetzRenyiTermII_def, extendedPetzRenyiTermIV_def, hfact,
    Real.log_mul hD_fin_pos.ne' hdet_K.ne', hlog_D]
  have h1α_ne : 1 - α ≠ 0 := h1α.ne'
  have hsum :
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
          (-Real.log (1 - Real.exp (-(t k).toReal)) +
            (1 / (1 - α)) * Real.log (1 - Real.exp (-(t k).toReal * (1 - α))))) +
        (1 / (2 * (1 - α))) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
            2 * (Real.log ((1 + Real.exp (-(t k).toReal * (1 - α))) / 2) -
              Real.log (1 - Real.exp (-(t k).toReal * (1 - α)))) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
          (-Real.log (1 - Real.exp (-(t k).toReal)) +
            (1 / (1 - α)) * Real.log ((1 + Real.exp (-(t k).toReal * (1 - α))) / 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [h1α_ne]; ring
  linear_combination hsum

/-! ### 3. Vacuum-marginal impossibility and strict Williamson determinant bound -/

/-- No 1-mode marginal covariance matrix of a finite-temperature Gaussian state
$C_\rho = L_\rho^T D(\mathbf{s}) L_\rho$ ($s_k > 0$) can equal the pure-vacuum covariance matrix
$\frac{1}{2} I_2$ (Section 5 Observations 3–4, Section 6 line 548). -/
theorem marginalCov_symplectic_conj_thermalDiag_ne_half_one {s : Fin n → ℝ}
    (hs : ∀ k : Fin n, 0 < s k) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) (k : Fin n) :
    marginalCov (L_ρ.1ᵀ * thermalDiag s * L_ρ.1) k ≠
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  intro heq
  set C_ρ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := L_ρ.1ᵀ * thermalDiag s * L_ρ.1
  let w : Fin n ⊕ Fin n → ℂ := Sum.elim (Pi.single k 1) (Pi.single k Complex.I)
  have hll : C_ρ (Sum.inl k) (Sum.inl k) = 1 / 2 := by
    have h := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
      M (Sum.inl 0) (Sum.inl 0)) heq
    simpa [marginalCov_def, modeEmbed_def] using h
  have hlr : C_ρ (Sum.inl k) (Sum.inr k) = 0 := by
    have h := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
      M (Sum.inl 0) (Sum.inr 0)) heq
    simpa [marginalCov_def, modeEmbed_def] using h
  have hrl : C_ρ (Sum.inr k) (Sum.inl k) = 0 := by
    have h := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
      M (Sum.inr 0) (Sum.inl 0)) heq
    simpa [marginalCov_def, modeEmbed_def] using h
  have hrr : C_ρ (Sum.inr k) (Sum.inr k) = 1 / 2 := by
    have h := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
      M (Sum.inr 0) (Sum.inr 0)) heq
    simpa [marginalCov_def, modeEmbed_def] using h
  have hdot_zero : dotProduct (star w) ((uncertaintyMatrix C_ρ).mulVec w) = 0 := by
    have hmul (a : Fin n ⊕ Fin n) :
        ((uncertaintyMatrix C_ρ).mulVec w) a =
          (uncertaintyMatrix C_ρ) a (Sum.inl k) +
            Complex.I * (uncertaintyMatrix C_ρ) a (Sum.inr k) := by
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim),
        Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp [mul_comm Complex.I]
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [w, hjk])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim),
      Finset.sum_eq_single k (fun j _ hjk ↦ by simp [w, hjk])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp only [w, Sum.elim_inl, Sum.elim_inr, Complex.star_def, hmul]
    simp only [uncertaintyMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Matrix.symplecticJ_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply,
      Matrix.neg_apply, hll, hlr, hrl, hrr]
    simp; ring_nf; simp
  have hJ : L_ρ.1ᵀ * Matrix.symplecticJ n * L_ρ.1 = Matrix.symplecticJ n :=
    Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp L_ρ.2
  have hmul_map (X Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
      X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal := by
    ext p q; simp [Matrix.mul_apply]
  have hM_ct : (L_ρ.1.map Complex.ofReal)ᴴ = L_ρ.1ᵀ.map Complex.ofReal := by ext p q; simp
  have hconj :
      uncertaintyMatrix C_ρ =
        (L_ρ.1.map Complex.ofReal)ᴴ * uncertaintyMatrix (thermalDiag s) *
          L_ρ.1.map Complex.ofReal := by
    rw [hM_ct, uncertaintyMatrix_def, uncertaintyMatrix_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hmul_map, hmul_map, hmul_map, hmul_map, hJ]
  let M_C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := L_ρ.1.map Complex.ofReal
  let u : Fin n ⊕ Fin n → ℂ := M_C.mulVec w
  have hdot_u :
      dotProduct (star w) ((uncertaintyMatrix C_ρ).mulVec w) =
        dotProduct (star u) ((uncertaintyMatrix (thermalDiag s)).mulVec u) := by
    rw [hconj, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  have hmv_inl (j : Fin n) :
      (uncertaintyMatrix (thermalDiag s)).mulVec u (Sum.inl j) =
        (cothHalf (s j) : ℂ) * u (Sum.inl j) + (Complex.I / 2) * u (Sum.inr j) := by
    simp only [uncertaintyMatrix_def, thermalDiag_eq_diagonal, Matrix.symplecticJ_def, mulVec,
      dotProduct, Fintype.sum_sum_type, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, Matrix.one_apply, smul_eq_mul, Sum.elim_inl]
    rw [Finset.sum_eq_single j (fun r _ hrj ↦ by simp [hrj.symm])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim),
      Finset.sum_eq_single j (fun r _ hrj ↦ by simp [hrj.symm])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp
  have hmv_inr (j : Fin n) :
      (uncertaintyMatrix (thermalDiag s)).mulVec u (Sum.inr j) =
        (cothHalf (s j) : ℂ) * u (Sum.inr j) - (Complex.I / 2) * u (Sum.inl j) := by
    simp only [uncertaintyMatrix_def, thermalDiag_eq_diagonal, Matrix.symplecticJ_def, mulVec,
      dotProduct, Fintype.sum_sum_type, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, smul_eq_mul, Sum.elim_inr]
    rw [Finset.sum_eq_single j (fun r _ hrj ↦ by simp [hrj.symm])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim),
      Finset.sum_eq_single j (fun r _ hrj ↦ by simp [hrj.symm])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp; ring
  have hre_u :
      (dotProduct (star u) ((uncertaintyMatrix (thermalDiag s)).mulVec u)).re =
        ∑ j : Fin n,
          ((cothHalf (s j) - 1 / 2) *
              (Complex.normSq (u (Sum.inl j)) + Complex.normSq (u (Sum.inr j))) +
            (1 / 2) * Complex.normSq (u (Sum.inl j) + Complex.I * u (Sum.inr j))) := by
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, hmv_inl, hmv_inr,
      ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.normSq_apply]; ring
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hLinv : (L_ρ⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 * L_ρ.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel L_ρ)
    have hMinv : (L_ρ⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1.map Complex.ofReal * M_C = 1 := by
      rw [hmul_map, hLinv, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
    have hw0 : w = 0 := by
      calc w = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).mulVec w := (one_mulVec w).symm
        _ = ((L_ρ⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1.map Complex.ofReal * M_C).mulVec w := by
          rw [hMinv]
        _ = ((L_ρ⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1.map Complex.ofReal).mulVec u := by
          rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hu0, mulVec_zero]
    have hwk := congrArg (fun f : Fin n ⊕ Fin n → ℂ ↦ f (Sum.inl k)) hw0
    simp [w] at hwk
  have hj0 : ∃ j₀ : Fin n, u (Sum.inl j₀) ≠ 0 ∨ u (Sum.inr j₀) ≠ 0 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hu_ne
    cases p with
    | inl j => exact ⟨j, Or.inl hp⟩
    | inr j => exact ⟨j, Or.inr hp⟩
  obtain ⟨j₀, hj₀⟩ := hj0
  have hterm_nonneg (j : Fin n) :
      0 ≤ (cothHalf (s j) - 1 / 2) *
          (Complex.normSq (u (Sum.inl j)) + Complex.normSq (u (Sum.inr j))) +
        (1 / 2) * Complex.normSq (u (Sum.inl j) + Complex.I * u (Sum.inr j)) := by
    have hc := sub_pos.mpr (one_half_lt_cothHalf (hs j))
    exact add_nonneg
      (mul_nonneg hc.le (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
      (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  have hterm_pos :
      0 < (cothHalf (s j₀) - 1 / 2) *
          (Complex.normSq (u (Sum.inl j₀)) + Complex.normSq (u (Sum.inr j₀))) +
        (1 / 2) * Complex.normSq (u (Sum.inl j₀) + Complex.I * u (Sum.inr j₀)) := by
    have hc := sub_pos.mpr (one_half_lt_cothHalf (hs j₀))
    have hns : 0 < Complex.normSq (u (Sum.inl j₀)) + Complex.normSq (u (Sum.inr j₀)) := by
      rcases hj₀ with h | h
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)
    exact add_pos_of_pos_of_nonneg (mul_pos hc hns)
      (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  have hsum_pos :
      0 < ∑ j : Fin n,
        ((cothHalf (s j) - 1 / 2) *
            (Complex.normSq (u (Sum.inl j)) + Complex.normSq (u (Sum.inr j))) +
          (1 / 2) * Complex.normSq (u (Sum.inl j) + Complex.I * u (Sum.inr j))) :=
    Finset.sum_pos' (fun j _ ↦ hterm_nonneg j) ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
  have hre_zero :
      (dotProduct (star u) ((uncertaintyMatrix (thermalDiag s)).mulVec u)).re = 0 := by
    rw [← hdot_u, hdot_zero, Complex.zero_re]
  linarith

/-- Whenever $\sigma$ has at least one vacuum mode ($t_k = \infty$) and $\rho$ has finite
temperatures ($0 < s_k < \infty$), the extended Umegaki relative entropy
$S(\rho \parallel \sigma)$ equals $\infty$ (`⊤ : EReal`). -/
theorem extendedGaussianRelativeEntropy_of_exists_top {s : Fin n → ℝ}
    (hs : ∀ k : Fin n, 0 < s k) {t : Fin n → EReal} (ht_top : ∃ k : Fin n, t k = ⊤)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedGaussianRelativeEntropy (fun k ↦ (s k : EReal)) t m_ρ
        (L_ρ.1ᵀ * thermalDiag s * L_ρ.1) = ⊤ := by
  rw [extendedGaussianRelativeEntropy_def]
  obtain ⟨k, hk⟩ := ht_top
  exact ite_eq_left_iff.mpr fun h ↦
    absurd ⟨k, hk, Or.inr (marginalCov_symplectic_conj_thermalDiag_ne_half_one hs L_ρ k)⟩ h

/-- Strict determinant lower bound: for $m \ge 1$ and any $m$-mode Gaussian covariance matrix
$A \ne \frac{1}{2}I_{2m}$, $\det\left(A + \frac{1}{2}I_{2m}\right) > 1$. -/
theorem one_lt_det_add_half_one_of_isGaussianCovariance {m : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ} (hA : IsGaussianCovariance A)
    (hAne : A ≠ (1 / 2 : ℝ) • 1) :
    1 < (A + (1 / 2 : ℝ) • 1).det := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨M, hM, d, _hd0, _hmono, hMAM⟩ := hA.posDef.exists_williamsonDiag
  have hWd : IsGaussianCovariance (Matrix.williamsonDiag d) := by
    rw [← hMAM]; exact hA.symplectic_conj hM
  have hd_half : ∀ i : Fin m, 1 / 2 ≤ d i := isGaussianCovariance_williamsonDiag_iff.mp hWd
  let P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Mᵀ * M
  have hP_posDef : P.PosDef := by
    simpa [P, Matrix.mul_one] using Matrix.PosDef.one.transpose_mul_mul_of_mem_symplecticGroup hM
  have hP_symm : P.IsSymm := hP_posDef.isHermitian.eq
  have hM_det : M.det = 1 := SymplecticGroup.det_eq_one hM
  have hP_symp : P ∈ Matrix.symplecticGroup (Fin m) ℝ :=
    mul_mem (SymplecticGroup.transpose_mem hM) hM
  have hP_inv_J : P⁻¹ = Matrix.symplecticJ m * P * (Matrix.symplecticJ m)ᵀ := by
    have h1 := Matrix.mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose.mp hP_symp
    rw [hP_symm.eq] at h1
    refine Matrix.inv_eq_left_inv ?_
    calc Matrix.symplecticJ m * P * (Matrix.symplecticJ m)ᵀ * P
        = -(Matrix.symplecticJ m * (P * Matrix.symplecticJ m * P)) := by
          rw [Matrix.symplecticJ_transpose, Matrix.mul_neg, Matrix.neg_mul]
          simp only [Matrix.mul_assoc]
      _ = -(Matrix.symplecticJ m * Matrix.symplecticJ m) := by rw [h1]
      _ = 1 := by rw [Matrix.symplecticJ_mul_symplecticJ, neg_neg]
  let B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.williamsonDiag d + (1 / 2 : ℝ) • P
  let C : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := (1 / 2 : ℝ) • (1 + P)
  have hdet_eq : (A + (1 / 2 : ℝ) • 1).det = B.det := by
    have hconj : Mᵀ * (A + (1 / 2 : ℝ) • 1) * M = B := by
      simp only [B, P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hMAM]
    rw [← hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hM_det, one_mul, mul_one]
  have hC_posDef : C.PosDef := (Matrix.PosDef.one.add hP_posDef).smul (by norm_num)
  have hC_det_pos : 0 < C.det := hC_posDef.det_pos
  have hJ_C_J :
      Matrix.symplecticJ m * C * (Matrix.symplecticJ m)ᵀ = (1 / 2 : ℝ) • (1 + P⁻¹) := by
    have hJJt : Matrix.symplecticJ m * (Matrix.symplecticJ m)ᵀ = 1 := by
      rw [Matrix.symplecticJ_transpose, Matrix.mul_neg, Matrix.symplecticJ_mul_symplecticJ, neg_neg]
    simp only [C, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hJJt, hP_inv_J]
  have hP_mul_inv : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_posDef.det_pos.ne')
  have hC_sq_mat :
      C * (Matrix.symplecticJ m * C * (Matrix.symplecticJ m)ᵀ) =
        (1 / 4 : ℝ) • ((2 : ℝ) • 1 + P + P⁻¹) := by
    rw [hJ_C_J]
    calc ((1 / 2 : ℝ) • (1 + P)) * ((1 / 2 : ℝ) • (1 + P⁻¹))
        = (1 / 4 : ℝ) • ((1 + P) * (1 + P⁻¹)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
      _ = (1 / 4 : ℝ) • ((2 : ℝ) • 1 + P + P⁻¹) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
            hP_mul_inv, two_smul]
          abel_nf
  let hH := hP_posDef.isHermitian
  let U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := hH.eigenvectorUnitary
  have hU_left : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_right : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hP_spec : P = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.spectral_theorem
  have heig_pos (i : Fin m ⊕ Fin m) : 0 < hH.eigenvalues i := hP_posDef.eigenvalues_pos i
  have hP_inv_spec : P⁻¹ = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc P * (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ)
        = (U * Matrix.diagonal hH.eigenvalues * Uᵀ) *
            (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ) := by
          nth_rw 1 [hP_spec]
      _ = U * (Matrix.diagonal hH.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hH.eigenvalues *
            Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹)) * Uᵀ := by
          rw [hU_right, Matrix.mul_one]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal,
            show (fun i ↦ hH.eigenvalues i * (hH.eigenvalues i)⁻¹) = fun _ ↦ 1 from
              funext fun i ↦ mul_inv_cancel₀ (heig_pos i).ne',
            Matrix.diagonal_one, Matrix.mul_one, hU_left]
  have hdiag_form :
      (1 / 4 : ℝ) • ((2 : ℝ) • 1 + P + P⁻¹) =
        U * Matrix.diagonal (fun i ↦ (2 + hH.eigenvalues i + (hH.eigenvalues i)⁻¹) / 4) * Uᵀ := by
    symm
    have hd_split :
        Matrix.diagonal (fun i ↦ (2 + hH.eigenvalues i + (hH.eigenvalues i)⁻¹) / 4) =
          (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) +
            Matrix.diagonal hH.eigenvalues +
            Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    rw [hd_split, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, ← hP_spec, ← hP_inv_spec, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU_left]
  have hC_sq_det :
      C.det ^ 2 = ∏ i : Fin m ⊕ Fin m, (2 + hH.eigenvalues i + (hH.eigenvalues i)⁻¹) / 4 := by
    have hU_det : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU_left, Matrix.det_one]
    have h1 := congrArg Matrix.det hC_sq_mat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_symplecticJ, one_mul, mul_one, ← sq, hdiag_form, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_diagonal] at h1
    rw [h1, mul_right_comm, hU_det, one_mul]
  have hterm_ge_one (i : Fin m ⊕ Fin m) :
      1 ≤ (2 + hH.eigenvalues i + (hH.eigenvalues i)⁻¹) / 4 := by
    have hpos : 0 < hH.eigenvalues i := heig_pos i
    have hid :
        (2 + hH.eigenvalues i + (hH.eigenvalues i)⁻¹) / 4 - 1 =
          (hH.eigenvalues i - 1) ^ 2 / (4 * hH.eigenvalues i) := by
      field_simp [hpos.ne']; ring
    linarith [show 0 ≤ (hH.eigenvalues i - 1) ^ 2 / (4 * hH.eigenvalues i) by positivity]
  have hterm_gt_one {i : Fin m ⊕ Fin m} (hi : hH.eigenvalues i ≠ 1) :
      1 < (2 + hH.eigenvalues i + (hH.eigenvalues i)⁻¹) / 4 := by
    have hpos : 0 < hH.eigenvalues i := heig_pos i
    have hid :
        (2 + hH.eigenvalues i + (hH.eigenvalues i)⁻¹) / 4 - 1 =
          (hH.eigenvalues i - 1) ^ 2 / (4 * hH.eigenvalues i) := by
      field_simp [hpos.ne']; ring
    have hsq : 0 < (hH.eigenvalues i - 1) ^ 2 / (4 * hH.eigenvalues i) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)) (by linarith)
    linarith
  have hprod_ge_one (S : Finset (Fin m ⊕ Fin m)) :
      1 ≤ ∏ i ∈ S, (2 + hH.eigenvalues i + (hH.eigenvalues i)⁻¹) / 4 := by
    classical
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha]
      nlinarith [hterm_ge_one a]
  have hC_ge_one : 1 ≤ C.det := by
    have hsq : 1 ≤ C.det ^ 2 := by
      rw [hC_sq_det]
      exact hprod_ge_one Finset.univ
    nlinarith
  have hC_gt_one_of_P_ne : P ≠ 1 → 1 < C.det := by
    intro hPne
    have hne_eig : ∃ i : Fin m ⊕ Fin m, hH.eigenvalues i ≠ 1 := by
      by_contra h_all
      push Not at h_all
      have hΛ : Matrix.diagonal hH.eigenvalues = 1 := by
        rw [← Matrix.diagonal_one]; congr 1; exact funext h_all
      exact hPne (by rw [hP_spec, hΛ, Matrix.mul_one, hU_left])
    obtain ⟨i₀, hi₀⟩ := hne_eig
    have hsq : 1 < C.det ^ 2 := by
      rw [hC_sq_det, ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ (2 + hH.eigenvalues i + (hH.eigenvalues i)⁻¹) / 4) (Finset.mem_univ i₀)]
      nlinarith [hterm_gt_one hi₀, hprod_ge_one (Finset.univ.erase i₀)]
    nlinarith
  rw [hdet_eq]
  by_cases hd_eq : ∀ i : Fin m, d i = 1 / 2
  · have hP_ne : P ≠ 1 := by
      intro hP1
      have hM_inv : Mᵀ = M⁻¹ := (Matrix.inv_eq_left_inv hP1).symm
      have hMMt : M * Mᵀ = 1 := by
        rw [hM_inv]
        exact Matrix.mul_nonsing_inv M (by rw [hM_det]; exact isUnit_one)
      have hWd_eq : Matrix.williamsonDiag d = (1 / 2 : ℝ) • 1 := by
        ext (i | i) (j | j) <;>
          simp [Matrix.williamsonDiag_eq_diagonal_sumElim, hd_eq, Matrix.diagonal_apply,
            Matrix.one_apply]
      have hA_eq : A = (1 / 2 : ℝ) • 1 := by
        calc A = (M * Mᵀ) * A * (M * Mᵀ) := by rw [hMMt, Matrix.one_mul, Matrix.mul_one]
          _ = M * (Mᵀ * A * M) * Mᵀ := by simp only [Matrix.mul_assoc]
          _ = M * ((1 / 2 : ℝ) • 1) * Mᵀ := by rw [hMAM, hWd_eq]
          _ = (1 / 2 : ℝ) • (M * Mᵀ) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          _ = (1 / 2 : ℝ) • 1 := by rw [hMMt]
      exact hAne hA_eq
    have hBC : B = C := by
      have hWd_eq : Matrix.williamsonDiag d = (1 / 2 : ℝ) • 1 := by
        ext (i | i) (j | j) <;>
          simp [Matrix.williamsonDiag_eq_diagonal_sumElim, hd_eq, Matrix.diagonal_apply,
            Matrix.one_apply]
      rw [show B = Matrix.williamsonDiag d + (1 / 2 : ℝ) • P by rfl, hWd_eq, ← smul_add]
    rw [hBC]
    exact hC_gt_one_of_P_ne hP_ne
  · push Not at hd_eq
    obtain ⟨i₀, hi₀_ne⟩ := hd_eq
    have hi₀_gt : 1 / 2 < d i₀ := lt_of_le_of_ne (hd_half i₀) hi₀_ne.symm
    let δ : ℝ := d i₀ - 1 / 2
    have hδ : 0 < δ := sub_pos.mpr hi₀_gt
    let r : Fin m ⊕ Fin m := Sum.inl i₀
    let E : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.diagonal (Pi.single r δ)
    have hE_psd : E.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro p
      by_cases hp : p = r
      · subst hp; simp [hδ.le]
      · simp [Pi.single_eq_of_ne hp]
    have hCE_posDef : (C + E).PosDef := hC_posDef.add_posSemidef hE_psd
    have hCE_det : C.det < (C + E).det := by
      have hupd : C + E = C.updateRow r (C r + Pi.single r δ) := by
        ext p q
        by_cases hp : p = r
        · subst hp
          by_cases hq : q = r
          · subst hq; simp [E, Matrix.updateRow_self]
          · simp [E, hq, Ne.symm hq, Matrix.updateRow_self]
        · rw [Matrix.updateRow_ne hp]
          by_cases hq : p = q
          · subst hq; simp [E, hp]
          · simp [E, hq]
      have hdet_upd : (C + E).det = C.det + δ * C.adjugate r r := by
        rw [hupd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
          show Pi.single r δ = δ • Pi.single r (1 : ℝ) from by
            rw [← Pi.single_smul, smul_eq_mul, mul_one],
          Matrix.det_updateRow_smul, ← Matrix.adjugate_apply]
      have hadj : C.adjugate r r = C.det * C⁻¹ r r := by
        have hinv : C⁻¹ = (C.det)⁻¹ • C.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv']
        have hrr := congrArg (fun M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ ↦ M r r) hinv
        simp only [Matrix.smul_apply, smul_eq_mul] at hrr
        rw [hrr]
        field_simp [hC_det_pos.ne']
      have hinv_diag : 0 < C⁻¹ r r := hC_posDef.inv.diag_pos
      rw [hdet_upd, hadj]
      linarith [mul_pos hδ (mul_pos hC_det_pos hinv_diag)]
    have hCE_le_B : (C + E).det ≤ B.det := by
      let R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := B - (C + E)
      have hR_diag :
          R = Matrix.diagonal (Sum.elim
            (fun i ↦ if i = i₀ then 0 else d i - 1 / 2)
            (fun i ↦ d i - 1 / 2)) := by
        have hC_split : C = Matrix.williamsonDiag (fun _ ↦ 1 / 2) + (1 / 2 : ℝ) • P := by
          have h12 : Matrix.williamsonDiag (fun _ : Fin m ↦ (1 / 2 : ℝ)) = (1 / 2 : ℝ) • 1 := by
            ext (i | i) (j | j) <;>
              simp [Matrix.williamsonDiag_eq_diagonal_sumElim, Matrix.diagonal_apply,
                Matrix.one_apply]
          rw [h12, ← smul_add]
        have hBC_diff : B - C =
            Matrix.diagonal (Sum.elim (fun i ↦ d i - 1 / 2) (fun i ↦ d i - 1 / 2)) := by
          rw [hC_split]
          ext (i | i) (j | j) <;>
            by_cases hij : i = j <;>
              simp [B, Matrix.williamsonDiag_eq_diagonal_sumElim, hij]
        rw [show R = (B - C) - E by simp only [R]; abel, hBC_diff]
        ext (i | i) (j | j)
        · by_cases hij : i = j
          · subst hij
            by_cases hi : i = i₀ <;> simp [E, r, δ, hi]
          · simp [E, r, hij]
        · simp [E, r]
        · simp [E, r]
        · by_cases hij : i = j <;> simp [E, r, hij]
      have hR_psd : R.PosSemidef := by
        rw [hR_diag, Matrix.posSemidef_diagonal_iff]
        rintro (i | i)
        · dsimp only [Sum.elim_inl]
          split_ifs
          · exact le_rfl
          · exact sub_nonneg.mpr (hd_half i)
        · exact sub_nonneg.mpr (hd_half i)
      simpa [R, add_sub_cancel] using hCE_posDef.posSemidef.det_le_det_add hR_psd
    linarith

/-! ### 4. Section 6 divergence ($t_k = \infty$) and unified $\alpha \to 1^-$ convergence -/

private theorem tendsto_atTop_mul_pos {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun x ↦ f x * g x) l atTop := by
  have hg_ev : ∀ᶠ x in l, c / 2 ≤ g x := hg.eventually (le_mem_nhds (by linarith))
  have hf_ev : ∀ᶠ x in l, 0 ≤ f x := hf.eventually (eventually_ge_atTop 0)
  refine Filter.tendsto_atTop_mono' l ?_ (hf.atTop_mul_const (by linarith : 0 < c / 2))
  filter_upwards [hg_ev, hf_ev] with x hxg hxf
  exact mul_le_mul_of_nonneg_left hxg hxf

/-- **Vacuum-mode Section 6 divergence**: whenever $0 < s_k < \infty$, $0 < t_k \le \infty$, and
the reference state $\sigma$ has at least one vacuum mode ($\exists k,\, t_k = \infty$), the
extended Petz–Rényi relative entropy $S_\alpha(\rho \parallel \sigma)$ diverges to $+\infty$ as
$\alpha \to 1^-$. -/
theorem tendsto_extendedGaussianPetzRenyi_atTop_of_exists_top
    {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k)
    (ht_top : ∃ k : Fin n, t k = ⊤) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    Tendsto (fun α : ℝ ↦ extendedGaussianPetzRenyi α s t m_ρ L_ρ) (𝓝[<] 1) atTop := by
  let C_ρ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := L_ρ.1ᵀ * thermalDiag s * L_ρ.1
  let P_top : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.diagonal
      (Sum.elim (fun k ↦ if t k = ⊤ then 1 else 0) (fun k ↦ if t k = ⊤ then 1 else 0))
  let K : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun α ↦
    extendedTopMask t +
      extendedPetzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
        extendedPetzRenyiB α t
  let K₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := extendedTopMask t + P_top * C_ρ * P_top
  let T := {k : Fin n // t k = ⊤}
  let F := {k : Fin n // t k < ⊤}
  let m : ℕ := Fintype.card T
  obtain ⟨k₀, hk₀⟩ := ht_top
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨k₀, hk₀⟩⟩
  let eT : T ≃ Fin m := Fintype.equivFin T
  let ι_T : Fin m → Fin n := fun i ↦ (eT.symm i).1
  have hι_T_inj : Function.Injective ι_T := fun i₁ i₂ h ↦
    eT.symm.injective (Subtype.ext h)
  have hι_T_top (i : Fin m) : t (ι_T i) = ⊤ := (eT.symm i).2
  let e_mode : Fin m ⊕ F ≃ Fin n :=
    { toFun := Sum.elim ι_T Subtype.val
      invFun := fun k ↦
        if h : t k = ⊤ then Sum.inl (eT ⟨k, h⟩)
        else Sum.inr ⟨k, lt_top_iff_ne_top.mpr h⟩
      left_inv := by
        rintro (i | j)
        · simp only [Sum.elim_inl, hι_T_top i, ↓reduceDIte]
          exact congrArg Sum.inl (eT.apply_symm_apply i)
        · have hne : t j.1 ≠ ⊤ := j.2.ne_top
          simp [hne]
      right_inv := fun k ↦ by
        by_cases h : t k = ⊤
        · simp [h, ι_T]
        · simp [h] }
  let e_sum : (Fin m ⊕ Fin m) ⊕ (F ⊕ F) ≃ Fin n ⊕ Fin n :=
    { toFun := fun p ↦ match p with
        | Sum.inl (Sum.inl i) => Sum.inl (ι_T i)
        | Sum.inl (Sum.inr i) => Sum.inr (ι_T i)
        | Sum.inr (Sum.inl j) => Sum.inl j.1
        | Sum.inr (Sum.inr j) => Sum.inr j.1
      invFun := fun q ↦ match q with
        | Sum.inl k => match e_mode.symm k with
          | Sum.inl i => Sum.inl (Sum.inl i)
          | Sum.inr j => Sum.inr (Sum.inl j)
        | Sum.inr k => match e_mode.symm k with
          | Sum.inl i => Sum.inl (Sum.inr i)
          | Sum.inr j => Sum.inr (Sum.inr j)
      left_inv := by
        rintro ((i | i) | (j | j))
        · have hi : e_mode.symm (ι_T i) = Sum.inl i := e_mode.symm_apply_eq.mpr rfl
          simp [hi]
        · have hi : e_mode.symm (ι_T i) = Sum.inl i := e_mode.symm_apply_eq.mpr rfl
          simp [hi]
        · have hj : e_mode.symm j.1 = Sum.inr j := e_mode.symm_apply_eq.mpr rfl
          simp [hj]
        · have hj : e_mode.symm j.1 = Sum.inr j := e_mode.symm_apply_eq.mpr rfl
          simp [hj]
      right_inv := by
        rintro (k | k)
        · cases h : e_mode.symm k with
          | inl i =>
            simp only [h]
            exact congrArg Sum.inl (e_mode.symm_apply_eq.mp h).symm
          | inr j =>
            simp only [h]
            exact congrArg Sum.inl (e_mode.symm_apply_eq.mp h).symm
        · cases h : e_mode.symm k with
          | inl i =>
            simp only [h]
            exact congrArg Sum.inr (e_mode.symm_apply_eq.mp h).symm
          | inr j =>
            simp only [h]
            exact congrArg Sum.inr (e_mode.symm_apply_eq.mp h).symm }
  let A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    C_ρ.submatrix (Sum.map ι_T ι_T) (Sum.map ι_T ι_T)
  have hC_ρ_gauss : IsGaussianCovariance C_ρ :=
    (isGaussianCovariance_thermalDiag hs).symplectic_conj L_ρ.2
  have hA_gauss : IsGaussianCovariance A := by
    have hinj : Function.Injective (Sum.map ι_T ι_T) := hι_T_inj.sumMap hι_T_inj
    refine ⟨hC_ρ_gauss.posDef.submatrix hinj, ?_⟩
    have hU : uncertaintyMatrix A =
        (uncertaintyMatrix C_ρ).submatrix (Sum.map ι_T ι_T) (Sum.map ι_T ι_T) := by
      ext (i | i) (j | j) <;>
        simp [A, uncertaintyMatrix_def, Matrix.symplecticJ_def, Matrix.one_apply, hι_T_inj.eq_iff]
    rw [hU]
    exact hC_ρ_gauss.uncertainty_posSemidef.submatrix (Sum.map ι_T ι_T)
  have hA_ne : A ≠ (1 / 2 : ℝ) • 1 := by
    intro hA_eq
    let z : Fin m := ⟨0, hm⟩
    have hmarg : marginalCov C_ρ (ι_T z) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
      have hsub := congrArg (fun M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ ↦
        M.submatrix (modeEmbed z) (modeEmbed z)) hA_eq
      have h1 : A.submatrix (modeEmbed z) (modeEmbed z) = marginalCov C_ρ (ι_T z) := by
        ext (a | a) (b | b) <;> simp [A, marginalCov_def, modeEmbed_def]
      have h2 : ((1 / 2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)).submatrix
          (modeEmbed z) (modeEmbed z) =
          (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
        ext (a | a) (b | b) <;>
          simp [modeEmbed_def, Fin.eq_zero a, Fin.eq_zero b]
      rw [h1, h2] at hsub
      exact hsub
    exact marginalCov_symplectic_conj_thermalDiag_ne_half_one hs L_ρ (ι_T z) hmarg
  have hK₁_blocks :
      K₁.submatrix e_sum e_sum = Matrix.fromBlocks (A + (1 / 2 : ℝ) • 1) 0 0 1 := by
    have hK₁_apply (p q : Fin n ⊕ Fin n) :
        K₁ p q =
          (if p = q then Sum.elim (fun k ↦ if t k < ⊤ then (1 : ℝ) else 1 / 2)
              (fun k ↦ if t k < ⊤ then (1 : ℝ) else 1 / 2) p else 0) +
            Sum.elim (fun k ↦ if t k = ⊤ then (1 : ℝ) else 0)
              (fun k ↦ if t k = ⊤ then (1 : ℝ) else 0) p *
              C_ρ p q *
              Sum.elim (fun k ↦ if t k = ⊤ then (1 : ℝ) else 0)
                (fun k ↦ if t k = ⊤ then (1 : ℝ) else 0) q := by
      simp [K₁, extendedTopMask_def, P_top, Matrix.diagonal_apply, Matrix.mul_diagonal,
        Matrix.diagonal_mul]
    have hne_TF (i : Fin m) (j : F) : ι_T i ≠ j.1 := fun h ↦ j.2.ne_top (h ▸ hι_T_top i)
    ext p q
    rcases p with (i | i) | (j | j) <;> rcases q with (i' | i') | (j' | j')
    · simp [hK₁_apply, e_sum, A, hι_T_top, hι_T_inj.eq_iff, Matrix.one_apply, add_comm]
    · simp [hK₁_apply, e_sum, A, hι_T_top]
    · simp [hK₁_apply, e_sum, hne_TF, j'.2.ne_top]
    · simp [hK₁_apply, e_sum, j'.2.ne_top]
    · simp [hK₁_apply, e_sum, A, hι_T_top]
    · simp [hK₁_apply, e_sum, A, hι_T_top, hι_T_inj.eq_iff, Matrix.one_apply, add_comm]
    · simp [hK₁_apply, e_sum, j'.2.ne_top]
    · simp [hK₁_apply, e_sum, hne_TF, j'.2.ne_top]
    · simp [hK₁_apply, e_sum, (hne_TF i' j).symm, j.2.ne_top]
    · simp [hK₁_apply, e_sum, j.2.ne_top]
    · simp [hK₁_apply, e_sum, j.2, j.2.ne_top, j'.2.ne_top, Matrix.one_apply, Subtype.coe_inj]
    · simp [hK₁_apply, e_sum, j.2.ne_top, j'.2.ne_top]
    · simp [hK₁_apply, e_sum, j.2.ne_top]
    · simp [hK₁_apply, e_sum, (hne_TF i' j).symm, j.2.ne_top]
    · simp [hK₁_apply, e_sum, j.2.ne_top, j'.2.ne_top]
    · simp [hK₁_apply, e_sum, j.2, j.2.ne_top, j'.2.ne_top, Matrix.one_apply, Subtype.coe_inj]
  have hK₁_det : 1 < K₁.det := by
    have hdet : K₁.det = (A + (1 / 2 : ℝ) • 1).det := by
      rw [← Matrix.det_reindex_self e_sum.symm K₁]
      change (K₁.submatrix e_sum e_sum).det = _
      rw [hK₁_blocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rw [hdet]
    exact one_lt_det_add_half_one_of_isGaussianCovariance hm hA_gauss hA_ne
  have hB_lim : Tendsto (fun α : ℝ ↦ extendedPetzRenyiB α t) (𝓝[<] 1) (𝓝 P_top) := by
    simp_rw [extendedPetzRenyiB_def]
    refine tendsto_matrix_diagonal ?_
    have h1α : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (𝓝 0) := by
      have hc : Continuous (fun α : ℝ ↦ 1 - α) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hdiag (k : Fin n) :
        Tendsto (fun α : ℝ ↦
            if t k < ⊤ then (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹ else 1)
          (𝓝[<] 1) (𝓝 (if t k = ⊤ then 1 else 0)) := by
      by_cases hfin : t k < ⊤
      · have htpos : 0 < (t k).toReal := EReal.toReal_pos (ht k) hfin.ne_top
        have hc_inv : Tendsto (fun α : ℝ ↦ ((1 - α) * cothHalf ((1 - α) * (t k).toReal))⁻¹)
            (𝓝[<] 1) (𝓝 (t k).toReal) :=
          tendsto_inv_one_sub_mul_cothHalf_nhdsLT_one htpos
        have hcoth_inv :
            Tendsto (fun α : ℝ ↦ (cothHalf ((1 - α) * (t k).toReal))⁻¹) (𝓝[<] 1) (𝓝 0) := by
          have hm0 := h1α.mul hc_inv
          rw [zero_mul] at hm0
          refine hm0.congr' (eventually_nhdsWithin_of_forall fun α (hα : α < 1) ↦ ?_)
          have hpos1 : 0 < 1 - α := sub_pos.mpr hα
          have hcoth_pos : 0 < cothHalf ((1 - α) * (t k).toReal) :=
            lt_trans (by norm_num) (one_half_lt_cothHalf (mul_pos hpos1 htpos))
          dsimp only
          field_simp [hpos1.ne', hcoth_pos.ne']
        have hsqrt :
            Tendsto (fun α : ℝ ↦ (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹)
              (𝓝[<] 1) (𝓝 0) := by
          have hs0 := (Real.continuous_sqrt.tendsto 0).comp hcoth_inv
          rw [Real.sqrt_zero] at hs0
          exact hs0.congr fun α ↦ by simp [Real.sqrt_inv]
        simpa [hfin, hfin.ne_top] using hsqrt
      · have htop : t k = ⊤ := top_le_iff.mp (not_lt.mp hfin)
        simp [htop]
    rintro (k | k) <;> exact hdiag k
  have hC_lim :
      Tendsto (fun α : ℝ ↦ L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1)
        (𝓝[<] 1) (𝓝 C_ρ) := by
    have h1s : ∀ k : Fin n, 0 < (1 : ℝ) * s k := fun k ↦ by simpa using hs k
    simpa [C_ρ] using
      (tendsto_const_nhds.mul
        (tendsto_thermalDiag h1s (continuous_id.continuousWithinAt (s := Set.Iio 1)))).mul
        tendsto_const_nhds
  have hK_lim : Tendsto K (𝓝[<] 1) (𝓝 K₁) :=
    tendsto_const_nhds.add ((hB_lim.mul hC_lim).mul hB_lim)
  have hlogK_lim : Tendsto (fun α : ℝ ↦ Real.log (K α).det) (𝓝[<] 1) (𝓝 (Real.log K₁.det)) :=
    ((Real.continuousAt_log (by linarith : K₁.det ≠ 0)).tendsto).comp
      ((continuous_matrix_det.tendsto K₁).comp hK_lim)
  have hinv_top : Tendsto (fun α : ℝ ↦ 1 / (2 * (1 - α))) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, eventually_nhdsWithin_of_forall fun α hα ↦ sub_pos.mpr hα⟩
      have hc : Continuous (fun α : ℝ ↦ 1 - α) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hinv : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp h1
    refine (hinv.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)).congr fun α ↦ ?_
    simp only [one_div, ← mul_inv]
    ring_nf
  have htermIV_top :
      Tendsto (fun α : ℝ ↦ (1 / (2 * (1 - α))) * Real.log (K α).det) (𝓝[<] 1) atTop :=
    tendsto_atTop_mul_pos hinv_top hlogK_lim (Real.log_pos hK₁_det)
  have htermI_lim :
      Tendsto (fun α : ℝ ↦ petzRenyiTermI α s) (𝓝[<] 1) (𝓝 (-gaussianVonNeumannEntropy s)) :=
    tendsto_petzRenyiTermI_nhdsLT_one hs
  have htermII_lim :
      Tendsto
        (fun α : ℝ ↦
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
            (-Real.log (1 - Real.exp (-(t k).toReal)) +
              (1 / (1 - α)) * Real.log ((1 + Real.exp (-(t k).toReal * (1 - α))) / 2)))
        (𝓝[<] 1)
        (𝓝 (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
            (-Real.log (1 - Real.exp (-(t k).toReal)) + -((t k).toReal / 2)))) :=
    tendsto_finset_sum_filter fun k _ ↦
      tendsto_const_nhds.add
        (tendsto_inv_one_sub_mul_log_one_add_exp_div_two_nhdsLT_one (t k).toReal)
  have hlower_top :
      Tendsto
        (fun α : ℝ ↦
          (1 / (2 * (1 - α))) * Real.log (K α).det +
            (petzRenyiTermI α s +
              ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
                (-Real.log (1 - Real.exp (-(t k).toReal)) +
                  (1 / (1 - α)) * Real.log ((1 + Real.exp (-(t k).toReal * (1 - α))) / 2))))
        (𝓝[<] 1) atTop :=
    htermIV_top.atTop_add (htermI_lim.add htermII_lim)
  have hev : ∀ᶠ α : ℝ in 𝓝[<] 1, 0 < α ∧ α < 1 := by
    refine Filter.eventually_inf_principal.mpr ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with α hα0 hα1
    exact ⟨hα0, hα1⟩
  refine Filter.tendsto_atTop_mono' (𝓝[<] 1) ?_ hlower_top
  filter_upwards [hev] with α ⟨hα0, hα1⟩
  have h3 := extendedPetzRenyiTermIII_nonneg hα0 hα1 hs ht m_ρ L_ρ
  have h24 := extendedPetzRenyiTermII_add_extendedPetzRenyiTermIV hα0 hα1 hs ht L_ρ
  rw [extendedGaussianPetzRenyi_def]
  linarith

/-- **Unified Section 6 $\alpha \to 1^-$ Convergence/Divergence Theorem**: for every pair of
Gaussian states with finite parameters $0 < s_k < \infty$ and extended parameters
$0 < t_k \le \infty$, the Petz–Rényi relative entropy converges in $\mathrm{EReal}$ to the
extended Umegaki relative entropy:
$$\lim_{\alpha \to 1^-} S_\alpha(\rho \parallel \sigma) = S(\rho \parallel \sigma).$$ -/
theorem tendsto_extendedGaussianPetzRenyi_nhdsLT_one
    {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    Tendsto (fun α : ℝ ↦ (extendedGaussianPetzRenyi α s t m_ρ L_ρ : EReal)) (𝓝[<] 1)
      (𝓝 (extendedGaussianRelativeEntropy (fun k ↦ (s k : EReal)) t m_ρ
        (L_ρ.1ᵀ * thermalDiag s * L_ρ.1))) := by
  by_cases ht_top : ∃ k : Fin n, t k = ⊤
  · rw [extendedGaussianRelativeEntropy_of_exists_top hs ht_top m_ρ L_ρ]
    exact EReal.tendsto_coe_atTop.comp
      (tendsto_extendedGaussianPetzRenyi_atTop_of_exists_top hs ht ht_top m_ρ L_ρ)
  · push Not at ht_top
    let t' : Fin n → ℝ := fun k ↦ (t k).toReal
    have ht_eq : t = fun k ↦ (t' k : EReal) :=
      funext fun k ↦ (EReal.coe_toReal (ht_top k) (ht k).ne_bot).symm
    have ht'_pos : ∀ k : Fin n, 0 < t' k := fun k ↦ EReal.toReal_pos (ht k) (ht_top k)
    have hrel :
        extendedGaussianRelativeEntropy (fun k ↦ (s k : EReal)) t m_ρ
            (L_ρ.1ᵀ * thermalDiag s * L_ρ.1) =
          ((gaussianRelativeEntropy s t' m_ρ (L_ρ.1ᵀ * thermalDiag s * L_ρ.1) : ℝ) : EReal) := by
      rw [ht_eq, extendedGaussianRelativeEntropy_def]
      have hno : ¬ ∃ k : Fin n, (t' k : EReal) = ⊤ ∧
          (m_ρ k ≠ 0 ∨ marginalCov (L_ρ.1ᵀ * thermalDiag s * L_ρ.1) k ≠
            (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
        rintro ⟨k, hk, _⟩
        exact EReal.coe_ne_top _ hk
      rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim]
      congr 1
      rw [extendedGaussianVonNeumannEntropy_coe, gaussianVonNeumannEntropy_def,
        gaussianRelativeEntropy_def, ← Finset.sum_neg_distrib]
      have hfilt :
          Finset.univ.filter (fun k : Fin n ↦ (t' k : EReal) < ⊤) = Finset.univ := by
        ext k; simp [EReal.coe_lt_top]
      rw [hfilt, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [EReal.toReal_coe]; ring
    rw [hrel]
    have hfin :=
      (continuous_coe_real_ereal.tendsto
        (gaussianRelativeEntropy s t' m_ρ (L_ρ.1ᵀ * thermalDiag s * L_ρ.1))).comp
        (tendsto_gaussianPetzRenyi_nhdsLT_one hs ht'_pos m_ρ L_ρ)
    refine hfin.congr fun α ↦ ?_
    simp only [Function.comp_apply]
    rw [ht_eq, extendedGaussianPetzRenyi_coe]

end Papers.arxiv_2102_06708
