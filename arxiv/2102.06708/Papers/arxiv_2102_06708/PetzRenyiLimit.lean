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

public import Papers.arxiv_2102_06708.ThermalStates

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Petz–Rényi Decomposition, Determinant-Derivative Limit, and Convergence as $\alpha \to 1^-$

This module formalizes the matrix, eigenvalue, and analytic limit results of Section 6
(*Petz-Rényi relative entropy $S_\alpha(\rho \parallel \sigma)$, $0 < \alpha < 1$ of two gaussian
states*) of K. R. Parthasarathy, *"A pedagogical note on the computation of relative entropy of two
$n$-mode gaussian states"*, `arXiv:2102.06708v2`.

## Main declarations

* `Papers.«arxiv-2102.06708».matrixPetzRenyiRelativeEntropy_unitary_conj`,
  `Papers.«arxiv-2102.06708».disentangleGaussian_standardForm_left`:
  **Equations (6.1)–(6.8)** — unitary conjugation invariance of the finite-matrix
  Petz–Rényi relative entropy and reduction of two $n$-mode Gaussian states in standard form.
* `Papers.«arxiv-2102.06708».thermalNormProd_pos`, `Papers.«arxiv-2102.06708».thermalFockProb_rpow`,
  `Papers.«arxiv-2102.06708».prodThermalFockProb_rpow`,
  `Papers.«arxiv-2102.06708».tildeMean_eq_neg_symplecticJ_mulVec`,
  `Papers.«arxiv-2102.06708».posDef_petzRenyiCovSum`,
  `Papers.«arxiv-2102.06708».gaussianOverlapTrace_pos`:
  **Equations (6.9)–(6.11)** — Fock fractional-power scaling, phase-space properties of
  $\widetilde{\mathbf{m}}_\rho$, and positivity of the Wigner Gaussian overlap formula.
* `Papers.«arxiv-2102.06708».gaussianPetzRenyi_eq_neg_inv_one_sub_mul_log_overlap`,
  `Papers.«arxiv-2102.06708».gaussianPetzRenyi_eq_inv_sub_one_mul_log_overlap`:
  **Equations (6.12)–(6.16)** — four-term decomposition
  $S_\alpha(\rho \parallel \sigma) = \mathcal{R}_\alpha^I + \mathcal{R}_\alpha^{II} +
  \mathcal{R}_\alpha^{III} + \mathcal{R}_\alpha^{IV}$.
* `Papers.«arxiv-2102.06708».tendsto_inv_mul_log_det_one_add_smul`:
  **Lemma 5** (Eq. 6.28–6.30; Eq. 6.29) — determinant-derivative limit
  $\lim_{\theta \to 0^+} \frac{1}{\theta}\log\det(I + \theta F_\theta) = \mathrm{Tr}\,F$.
* `Papers.«arxiv-2102.06708».tendsto_petzRenyiTermI_nhdsLT_one`,
  `Papers.«arxiv-2102.06708».tendsto_petzRenyiTermIII_nhdsLT_one`,
  `Papers.«arxiv-2102.06708».petzRenyiTermII_add_petzRenyiTermIV`,
  `Papers.«arxiv-2102.06708».tendsto_petzRenyiTermII_add_petzRenyiTermIV_nhdsLT_one`,
  `Papers.«arxiv-2102.06708».tendsto_gaussianPetzRenyi_nhdsLT_one`:
  **Equations (6.17)–(6.37)** and unnumbered lines 699–708 —
  the $\alpha \to 1^-$ limits and the main convergence theorem
  $\lim_{\alpha \to 1^-} S_\alpha(\rho \parallel \sigma) = S(\rho \parallel \sigma)$.

## Source correspondence

* Section 6, Eq. (6.1)–(6.8): `matrixPetzRenyiRelativeEntropy_unitary_conj`,
  `disentangleGaussian_standardForm_left`.
* Section 6, Eq. (6.9)–(6.11): `thermalNormProd_pos`, `thermalFockProb_rpow`,
  `prodThermalFockProb_rpow`, `tildeMean_eq_neg_symplecticJ_mulVec`, `tildeMean_sq_add_sq`,
  `dotProduct_tildeMean_diagonal_mulVec`, `posDef_petzRenyiCovSum`, `det_petzRenyiCovSum_pos`,
  `gaussianOverlapTrace_pos`.
* Section 6, Eq. (6.12)–(6.16):
  `gaussianPetzRenyi_eq_neg_inv_one_sub_mul_log_overlap`,
  `gaussianPetzRenyi_eq_inv_sub_one_mul_log_overlap`.
* Section 6, Eq. (6.17): `tendsto_petzRenyiTermI_nhdsLT_one`.
* Section 6, Eq. (6.18)–(6.20) & Eq. (6.27):
  `tendsto_inv_one_sub_mul_log_one_sub_exp_atBot`,
  `tendsto_neg_inv_one_sub_mul_log_one_sub_exp_atTop`, `tendsto_petzRenyiTermII_atBot`,
  `petzRenyiTermII_add_petzRenyiTermIV`.
* Section 6, Eq. (6.21)–(6.22):
  `tendsto_inv_one_sub_mul_cothHalf_nhdsLT_one`, `tendsto_one_sub_mul_cothHalf_nhdsLT_one`,
  `petzRenyiTermIII_eq_dotProduct_smul_inv`, `tendsto_petzRenyiTermIII_nhdsLT_one`.
* Section 6, Eq. (6.23)–(6.26):
  `petzRenyiB_mul_thermalDiag_mul_petzRenyiB`, `det_petzRenyiCovSum_eq`, `det_thermalDiag`,
  `petzRenyiTermIV_eq_add_log_det`, `tendsto_inv_one_sub_mul_log_one_add_exp_div_two_nhdsLT_one`.
* Section 6, Lemma 5 (Eq. 6.28–6.30; Eq. 6.29):
  `tendsto_inv_mul_log_det_one_add_smul`.
* Section 6, Eq. (6.35)–(6.37) & lines 699–708:
  `tendsto_inv_one_sub_smul_inv_thermalDiag_nhdsLT_one`,
  `trace_diagonal_mul_eq_sum_marginalCov`, `half_trace_diagonal_mul_lt_sum_marginalCov`,
  `tendsto_half_inv_one_sub_mul_log_det_one_add_petzRenyiB_nhdsLT_one`,
  `tendsto_petzRenyiTermII_add_petzRenyiTermIV_nhdsLT_one`,
  `tendsto_gaussianPetzRenyi_nhdsLT_one`.

## Formalization notes

* **Equations (6.18)–(6.20) and Equation (6.27)**: In
  `arXiv:2102.06708v2`, L'Hôpital's rule is applied separately to
  $\frac{1}{1-\alpha}\log(1 - e^{-t_k(1-\alpha)})$ in $\mathcal{R}_\alpha^{II}$ and its opposite in
  $\mathcal{R}_\alpha^{IV}$. For $t_k > 0$, these ratios have form $-\infty / 0^+$ and $+\infty /
  0^+$ as $\alpha \to 1^-$ and diverge individually (`tendsto_inv_one_sub_mul_log_one_sub_exp_atBot`
  and `tendsto_neg_inv_one_sub_mul_log_one_sub_exp_atTop`), while cancelling identically in
  $\mathcal{R}_\alpha^{II} + \mathcal{R}_\alpha^{IV}$ (`petzRenyiTermII_add_petzRenyiTermIV`).
* **Equation (6.37) (line 696)**: The printed second line
  $\sum_{k=1}^n t_k\,\mathrm{Tr}\,T_k$ omits the factor $\frac{1}{2}$ from
  $\frac{1}{2}\mathrm{Tr}\,\mathrm{diag}(t, t)C_\rho$, which actually equals
  $\sum_{k=1}^n \frac{t_k}{2}\,\mathrm{Tr}\,T_k$ (`half_trace_diagonal_mul_lt_sum_marginalCov`),
  and line 701 restores the $\frac{1}{2}$ factor. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Matrix Complex Filter Topology
open scoped BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

private theorem tendsto_finset_sum_univ {α ι : Type*} [Fintype ι] {l : Filter α}
    {f : ι → α → ℝ} {g : ι → ℝ} (h : ∀ i : ι, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i : ι, f i a) l (𝓝 (∑ i : ι, g i)) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

private theorem tendsto_matrix_diagonal {ι α : Type*} [DecidableEq ι] {l : Filter α}
    {d : α → ι → ℝ} {d₀ : ι → ℝ} (hd : ∀ i : ι, Tendsto (fun x ↦ d x i) l (𝓝 (d₀ i))) :
    Tendsto (fun x ↦ Matrix.diagonal (d x)) l (𝓝 (Matrix.diagonal d₀)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst hij; simpa only [Matrix.diagonal_apply_eq] using hd i
  · simpa only [Matrix.diagonal_apply_ne _ hij] using tendsto_const_nhds

private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (α : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, f i ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-! ### 1. Petz–Rényi unitary invariance and reduction to standard forms (Eq. 6.1–6.8) -/

section MatrixPetzRenyi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Equation (6.4) (line 521)**: Petz–Rényi relative entropy on finite-dimensional matrices is
invariant under simultaneous unitary conjugation
$(\rho, \sigma) \mapsto (U^\dagger \rho U, U^\dagger \sigma U)$ for every $0 < \alpha < 1$. -/
theorem matrixPetzRenyiRelativeEntropy_unitary_conj {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (ρ σ : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) :
    matrixPetzRenyiRelativeEntropy α (U.1ᴴ * ρ * U.1) (U.1ᴴ * σ * U.1) =
      matrixPetzRenyiRelativeEntropy α ρ σ := by
  have hU_right : U.1 * U.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hW : (U.1ᴴ)ᴴ * U.1ᴴ = 1 := by simpa using hU_right
  have h0_α : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα.ne'
  have h0_1α : (0 : ℝ) ^ (1 - α) = 0 := Real.zero_rpow (sub_pos.mpr hα1).ne'
  have hcfc_ρ : cfc (fun x : ℝ ↦ x ^ α) (U.1ᴴ * ρ * U.1) =
      U.1ᴴ * cfc (fun x : ℝ ↦ x ^ α) ρ * U.1 := by
    simpa using Matrix.cfc_conj_of_conjTranspose_mul_self hW h0_α ρ
  have hcfc_σ : cfc (fun x : ℝ ↦ x ^ (1 - α)) (U.1ᴴ * σ * U.1) =
      U.1ᴴ * cfc (fun x : ℝ ↦ x ^ (1 - α)) σ * U.1 := by
    simpa using Matrix.cfc_conj_of_conjTranspose_mul_self hW h0_1α σ
  have hmul :
      (U.1ᴴ * cfc (fun x : ℝ ↦ x ^ α) ρ * U.1) *
          (U.1ᴴ * cfc (fun x : ℝ ↦ x ^ (1 - α)) σ * U.1) =
        U.1ᴴ * (cfc (fun x : ℝ ↦ x ^ α) ρ * cfc (fun x : ℝ ↦ x ^ (1 - α)) σ) * U.1 := by
    calc (U.1ᴴ * cfc (fun x : ℝ ↦ x ^ α) ρ * U.1) *
            (U.1ᴴ * cfc (fun x : ℝ ↦ x ^ (1 - α)) σ * U.1)
        = U.1ᴴ * cfc (fun x : ℝ ↦ x ^ α) ρ * (U.1 * U.1ᴴ) *
            cfc (fun x : ℝ ↦ x ^ (1 - α)) σ * U.1 := by simp [Matrix.mul_assoc]
      _ = U.1ᴴ * (cfc (fun x : ℝ ↦ x ^ α) ρ * cfc (fun x : ℝ ↦ x ^ (1 - α)) σ) * U.1 := by
          rw [hU_right, Matrix.mul_one]; simp [Matrix.mul_assoc]
  have htr :
      (U.1ᴴ * (cfc (fun x : ℝ ↦ x ^ α) ρ * cfc (fun x : ℝ ↦ x ^ (1 - α)) σ) * U.1).trace =
        (cfc (fun x : ℝ ↦ x ^ α) ρ * cfc (fun x : ℝ ↦ x ^ (1 - α)) σ).trace := by
    rw [Matrix.trace_mul_cycle, hU_right, Matrix.one_mul]
  simp only [matrixPetzRenyiRelativeEntropy_def, hcfc_ρ, hcfc_σ, hmul, htr]

end MatrixPetzRenyi

/-- **Equation (6.3, first line)**: Applying the disentangling transformation
$U^{-1}(\cdot)U$ with $U = W(\mathbf{m})\Gamma(M)$ to a Gaussian state $\rho$ in standard form
$W(\pmb{\ell})\Gamma(L)(\rho(s_1) \otimes \dots \otimes \rho(s_n))(W(\pmb{\ell})\Gamma(L))^{-1}$
yields the standard form with shifted mean
$\mathbf{m}_\rho = M^{-1} \circ (\pmb{\ell} - \mathbf{m})$ and symplectic factor
$L_\rho = M^{-1} L$. -/
theorem disentangleGaussian_standardForm_left (ℓ m : Fin n → ℂ)
    (L M : Matrix.symplecticGroup (Fin n) ℝ) (s : Fin n → ℝ) (hs : ∀ k : Fin n, 0 < s k) :
    disentangleGaussian m M (standardGaussianState ℓ L s hs) =
      standardGaussianState
        (symplecticAction ((M⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) (ℓ - m))
        (M⁻¹ * L) s hs := by
  have hinv : ((M⁻¹ * L)⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 =
      (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 * M.1 := by
    rw [_root_.mul_inv_rev, inv_inv]
    rfl
  refine GaussianState.ext (by simp) ?_
  simp only [disentangleGaussian_cov, standardGaussianState_cov, hinv, transpose_mul]
  simp [Matrix.mul_assoc]

/-! ### 2. Fractional powers and Gaussian overlap formula (Eq. 6.9–6.11) -/

/-- Positivity of the product thermal normalization factor
$p(\mathbf{r}) = \prod_{k=1}^n (1 - e^{-r_k})$ for $r_k > 0$ (Section 6, line 553). -/
theorem thermalNormProd_pos {r : Fin n → ℝ} (hr : ∀ k : Fin n, 0 < r k) :
    0 < thermalNormProd r := by
  rw [thermalNormProd_def]
  exact Finset.prod_pos fun k _ ↦ one_sub_exp_neg_pos (hr k)

/-- **Equations (6.9)–(6.10)** at the single-mode Fock eigenvalue level: for $r > 0$, $\alpha > 0$,
and $k \in \mathbb{N}$, raising the thermal Fock probability $p_r(k) = (1 - e^{-r}) e^{-k r}$ to
the power $\alpha$ yields $\frac{(1 - e^{-r})^\alpha}{1 - e^{-\alpha r}} p_{\alpha r}(k)$. -/
theorem thermalFockProb_rpow {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (k : ℕ) :
    thermalFockProb r k ^ α =
      ((1 - Real.exp (-r)) ^ α / (1 - Real.exp (-(α * r)))) *
        thermalFockProb (α * r) k := by
  have h1 : 0 ≤ 1 - Real.exp (-r) := (one_sub_exp_neg_pos hr).le
  have h2 : 0 ≤ Real.exp (-(k : ℝ) * r) := (Real.exp_pos _).le
  have h3 : 1 - Real.exp (-(α * r)) ≠ 0 := (one_sub_exp_neg_pos (mul_pos hα hr)).ne'
  rw [thermalFockProb_eq_exp, thermalFockProb_eq_exp, Real.mul_rpow h1 h2, ← Real.exp_mul]
  have hexp : -(k : ℝ) * r * α = -(k : ℝ) * (α * r) := by ring
  rw [hexp, ← mul_assoc ((1 - Real.exp (-r)) ^ α / (1 - Real.exp (-(α * r)))),
    div_mul_cancel₀ _ h3]

/-- **Equations (6.9)–(6.10)** at the $n$-mode Fock product eigenvalue level: for $r_k > 0$,
$\alpha > 0$, and $\mathbf{m} \in \mathbb{N}^n$, raising the $n$-mode thermal Fock probability
$\prod_{k=1}^n p_{r_k}(m_k)$ to the power $\alpha$ yields
$\frac{p(\mathbf{r})^\alpha}{p(\alpha\mathbf{r})} \prod_{k=1}^n p_{\alpha r_k}(m_k)$. -/
theorem prodThermalFockProb_rpow {r : Fin n → ℝ} (hr : ∀ k : Fin n, 0 < r k)
    {α : ℝ} (hα : 0 < α) (m : Fin n → ℕ) :
    (prodThermalFockProb (fun k ↦ (r k : EReal)) m) ^ α =
      (thermalNormProd r ^ α / thermalNormProd (fun k ↦ α * r k)) *
        prodThermalFockProb (fun k ↦ ((α * r k : ℝ) : EReal)) m := by
  simp only [prodThermalFockProb_def, extendedThermalFockProb_coe, thermalNormProd_def]
  rw [finset_prod_rpow Finset.univ _ α (fun k _ ↦ thermalFockProb_nonneg (hr k) (m k))]
  have hterm (k : Fin n) :
      thermalFockProb (r k) (m k) ^ α =
        ((1 - Real.exp (-r k)) ^ α / (1 - Real.exp (-(α * r k)))) *
          thermalFockProb (α * r k) (m k) :=
    thermalFockProb_rpow (hr k) hα (m k)
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib,
    ← finset_prod_rpow Finset.univ _ α (fun k _ ↦ (one_sub_exp_neg_pos (hr k)).le)]

/-- The shifted phase-space mean vector $\widetilde{\mathbf{m}}_\rho$ equals
$-J\,\mathrm{toRealPhase}(\mathbf{m}_\rho)$ (Equation 6.11, line 564). -/
theorem tildeMean_eq_neg_symplecticJ_mulVec (m_ρ : Fin n → ℂ) :
    tildeMean m_ρ = -((Matrix.symplecticJ n).mulVec (toRealPhase m_ρ)) := by
  ext (k | k) <;>
    simp [toRealPhase_def, Matrix.symplecticJ_def, fromBlocks_mulVec, neg_mulVec,
      Function.comp_def]

/-- Coordinate norm-square identity
$(\widetilde{\mathbf{m}}_\rho)_k^2 + (\widetilde{\mathbf{m}}_\rho)_{k+n}^2 = |(m_\rho)_k|^2$
for each mode $k$. -/
theorem tildeMean_sq_add_sq (m_ρ : Fin n → ℂ) (k : Fin n) :
    tildeMean m_ρ (Sum.inl k) ^ 2 + tildeMean m_ρ (Sum.inr k) ^ 2 =
      Complex.normSq (m_ρ k) := by
  rw [tildeMean_inl, tildeMean_inr, Complex.normSq_apply]
  ring

/-- **Equation (6.22) quadratic identity**:
$\widetilde{\mathbf{m}}_\rho^T \mathrm{diag}(t_1, \dots, t_n; t_1, \dots, t_n)
\widetilde{\mathbf{m}}_\rho = \sum_{k=1}^n t_k |(m_\rho)_k|^2$. -/
theorem dotProduct_tildeMean_diagonal_mulVec (m_ρ : Fin n → ℂ) (t : Fin n → ℝ) :
    dotProduct (tildeMean m_ρ)
        ((Matrix.diagonal (Sum.elim t t)).mulVec (tildeMean m_ρ)) =
      ∑ k : Fin n, t k * Complex.normSq (m_ρ k) := by
  simp only [dotProduct, mulVec_diagonal, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← tildeMean_sq_add_sq]
  ring

/-- For $0 < \alpha < 1$ and positive thermal parameters $s_k, t_k > 0$, the matrix
$L_\rho^T D(\alpha \mathbf{s}) L_\rho + D((1-\alpha)\mathbf{t})$ is positive definite
(Equations 6.11, 6.15, 6.16). -/
theorem posDef_petzRenyiCovSum {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    (petzRenyiCovSum α s t L_ρ).PosDef := by
  rw [petzRenyiCovSum_def]
  have h1 : (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1).PosDef :=
    ((isGaussianCovariance_thermalDiag (fun k ↦ mul_pos hα (hs k))).symplectic_conj L_ρ.2).posDef
  have h2 : (thermalDiag (fun k ↦ (1 - α) * t k)).PosDef :=
    (isGaussianCovariance_thermalDiag (fun k ↦ mul_pos (sub_pos.mpr hα1) (ht k))).posDef
  exact h1.add h2

/-- Strict positivity of $\det(L_\rho^T D(\alpha\mathbf{s}) L_\rho + D((1-\alpha)\mathbf{t}))$
for $0 < \alpha < 1$ and $s_k, t_k > 0$. -/
theorem det_petzRenyiCovSum_pos {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    0 < (petzRenyiCovSum α s t L_ρ).det :=
  (posDef_petzRenyiCovSum hα hα1 hs ht L_ρ).det_pos

/-- **Equation (6.11) positivity**: for $0 < \alpha < 1$ and $s_k, t_k > 0$, Wigner's Gaussian
overlap trace $\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha})$ is strictly positive. -/
theorem gaussianOverlapTrace_pos {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    0 < gaussianOverlapTrace α s t m_ρ L_ρ := by
  rw [gaussianOverlapTrace_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  exact mul_pos
    (mul_pos
      (div_pos (Real.rpow_pos_of_pos (thermalNormProd_pos hs) α)
        (thermalNormProd_pos fun k ↦ mul_pos hα (hs k)))
      (div_pos (Real.rpow_pos_of_pos (thermalNormProd_pos ht) (1 - α))
        (thermalNormProd_pos fun k ↦ mul_pos h1α (ht k))))
    (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (det_petzRenyiCovSum_pos hα hα1 hs ht L_ρ)))

/-! ### 3. Four-term decomposition $S_\alpha(\rho \parallel \sigma) = \mathcal{R}_\alpha^I + \dots +
\mathcal{R}_\alpha^{IV}$ (Eq. 6.12–6.16) -/

/-- **Derivation of Equations (6.12)–(6.16) from Equation
(6.11)**: taking $-\frac{1}{1-\alpha}\log$ of the Wigner Gaussian overlap formula
`gaussianOverlapTrace` yields $\mathcal{R}_\alpha^I + \mathcal{R}_\alpha^{II} +
\mathcal{R}_\alpha^{III} + \mathcal{R}_\alpha^{IV}$. -/
theorem gaussianPetzRenyi_eq_neg_inv_one_sub_mul_log_overlap {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) {s t : Fin n → ℝ}
    (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    -(1 / (1 - α)) * Real.log (gaussianOverlapTrace α s t m_ρ L_ρ) =
      gaussianPetzRenyi α s t m_ρ L_ρ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_ne : 1 - α ≠ 0 := h1α.ne'
  have hps : 0 < thermalNormProd s := thermalNormProd_pos hs
  have hpαs : 0 < thermalNormProd (fun k ↦ α * s k) :=
    thermalNormProd_pos fun k ↦ mul_pos hα (hs k)
  have hpt : 0 < thermalNormProd t := thermalNormProd_pos ht
  have hp1αt : 0 < thermalNormProd (fun k ↦ (1 - α) * t k) :=
    thermalNormProd_pos fun k ↦ mul_pos h1α (ht k)
  have hdet : 0 < (petzRenyiCovSum α s t L_ρ).det := det_petzRenyiCovSum_pos hα hα1 hs ht L_ρ
  have hratio_s : 0 < thermalNormProd s ^ α / thermalNormProd (fun k ↦ α * s k) :=
    div_pos (Real.rpow_pos_of_pos hps α) hpαs
  have hratio_t : 0 < thermalNormProd t ^ (1 - α) / thermalNormProd (fun k ↦ (1 - α) * t k) :=
    div_pos (Real.rpow_pos_of_pos hpt (1 - α)) hp1αt
  have hratio_exp : 0 < Real.exp (-dotProduct (tildeMean m_ρ)
      ((petzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ))) /
        Real.sqrt (petzRenyiCovSum α s t L_ρ).det :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hdet)
  have hlog_ps : Real.log (thermalNormProd s ^ α / thermalNormProd (fun k ↦ α * s k)) =
      ∑ k : Fin n,
        (α * Real.log (1 - Real.exp (-s k)) - Real.log (1 - Real.exp (-(α * s k)))) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hps α).ne' hpαs.ne', Real.log_rpow hps,
      thermalNormProd_def, thermalNormProd_def,
      Real.log_prod (fun k _ ↦ (one_sub_exp_neg_pos (hs k)).ne'),
      Real.log_prod (fun k _ ↦ (one_sub_exp_neg_pos (mul_pos hα (hs k))).ne'),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hlog_pt : Real.log (thermalNormProd t ^ (1 - α) / thermalNormProd (fun k ↦ (1 - α) * t k)) =
      ∑ k : Fin n,
        ((1 - α) * Real.log (1 - Real.exp (-t k)) - Real.log (1 - Real.exp (-t k * (1 - α)))) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hpt (1 - α)).ne' hp1αt.ne', Real.log_rpow hpt,
      thermalNormProd_def, thermalNormProd_def,
      Real.log_prod (fun k _ ↦ (one_sub_exp_neg_pos (ht k)).ne'),
      Real.log_prod (fun k _ ↦ (one_sub_exp_neg_pos (mul_pos h1α (ht k))).ne'),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show -((1 - α) * t k) = -t k * (1 - α) by ring]
  have hlog_exp : Real.log (Real.exp (-dotProduct (tildeMean m_ρ)
      ((petzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ))) /
        Real.sqrt (petzRenyiCovSum α s t L_ρ).det) =
      -dotProduct (tildeMean m_ρ) ((petzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ)) -
        (1 / 2) * Real.log (petzRenyiCovSum α s t L_ρ).det := by
    rw [Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hdet).ne',
      Real.log_exp, Real.log_sqrt hdet.le]
    ring
  rw [gaussianOverlapTrace_def, Real.log_mul (mul_pos hratio_s hratio_t).ne' hratio_exp.ne',
    Real.log_mul hratio_s.ne' hratio_t.ne', hlog_ps, hlog_pt, hlog_exp,
    gaussianPetzRenyi_def, petzRenyiTermI_def, petzRenyiTermII_def, petzRenyiTermIII_def,
    petzRenyiTermIV_def]
  have htermII :
      -(1 / (1 - α)) * ∑ k : Fin n,
          ((1 - α) * Real.log (1 - Real.exp (-t k)) - Real.log (1 - Real.exp (-t k * (1 - α)))) =
        ∑ k : Fin n, (-Real.log (1 - Real.exp (-t k)) +
          (1 / (1 - α)) * Real.log (1 - Real.exp (-t k * (1 - α)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [h1α_ne]; ring
  have htermIV : (1 / (2 * (1 - α))) * Real.log (petzRenyiCovSum α s t L_ρ).det =
      (1 / (1 - α)) * ((1 / 2) * Real.log (petzRenyiCovSum α s t L_ρ).det) := by
    field_simp [h1α_ne]
  rw [htermIV]
  linear_combination htermII

/-- Equivalent prefactor form $\frac{1}{\alpha - 1}\log\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha}) =
\mathcal{R}_\alpha^I + \mathcal{R}_\alpha^{II} + \mathcal{R}_\alpha^{III} + \mathcal{R}_\alpha^{IV}$
for $0 < \alpha < 1$ (Equations 6.11–6.16). -/
theorem gaussianPetzRenyi_eq_inv_sub_one_mul_log_overlap {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) {s t : Fin n → ℝ}
    (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    (1 / (α - 1)) * Real.log (gaussianOverlapTrace α s t m_ρ L_ρ) =
      gaussianPetzRenyi α s t m_ρ L_ρ := by
  have h1 : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have h2 : α - 1 ≠ 0 := (sub_neg.mpr hα1).ne
  rw [show (1 : ℝ) / (α - 1) = -(1 / (1 - α)) by field_simp [h1, h2]; ring]
  exact gaussianPetzRenyi_eq_neg_inv_one_sub_mul_log_overlap hα hα1 hs ht m_ρ L_ρ

/-! ### 4. Limit of $\mathcal{R}_\alpha^I$ as $\alpha \to 1^-$ (Eq. 6.17) -/

/-- **Equation (6.17)**: as $\alpha \to 1^-$,
$\lim_{\alpha \to 1^-} \mathcal{R}_\alpha^I = \sum_{k=1}^n \left[\log(1 - e^{-s_k}) -
\frac{s_k e^{-s_k}}{1 - e^{-s_k}}\right] = -\sum_{k=1}^n \frac{H(e^{-s_k})}{1 - e^{-s_k}} =
-S(\rho)$. -/
theorem tendsto_petzRenyiTermI_nhdsLT_one {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) :
    Tendsto (fun α : ℝ ↦ petzRenyiTermI α s) (𝓝[<] 1)
      (𝓝 (-gaussianVonNeumannEntropy s)) := by
  rw [gaussianVonNeumannEntropy_def, ← Finset.sum_neg_distrib]
  have hsum : Tendsto (fun α : ℝ ↦ ∑ k : Fin n, -(1 / (1 - α)) *
        (α * Real.log (1 - Real.exp (-s k)) - Real.log (1 - Real.exp (-(α * s k)))))
      (𝓝[<] 1)
      (𝓝 (∑ k : Fin n, -(Real.binEntropy (Real.exp (-s k)) / (1 - Real.exp (-s k))))) := by
    refine tendsto_finset_sum_univ fun k ↦ ?_
    let f : ℝ → ℝ := fun α ↦ Real.log (1 - Real.exp (-(α * s k)))
    have h1 : 0 < 1 - Real.exp (-s k) := one_sub_exp_neg_pos (hs k)
    have hf_deriv : HasDerivAt f (s k * Real.exp (-s k) / (1 - Real.exp (-s k))) 1 := by
      have hd1 : HasDerivAt (fun α : ℝ ↦ -(α * s k)) (-(1 * s k)) 1 :=
        HasDerivAt.neg ((hasDerivAt_id (1 : ℝ)).mul_const (s k))
      rw [one_mul] at hd1
      have hd2 := ((hd1.exp).const_sub 1).log (by rw [one_mul]; exact h1.ne')
      convert hd2 using 1
      rw [one_mul]; ring
    have hslope : Tendsto (slope f 1) (𝓝[<] 1)
        (𝓝 (s k * Real.exp (-s k) / (1 - Real.exp (-s k)))) := by
      have hw := hasDerivWithinAt_iff_tendsto_slope.mp (hf_deriv.hasDerivWithinAt (s := Set.Iio 1))
      rwa [Set.sdiff_singleton_eq_self (by simp)] at hw
    have hlim := (tendsto_const_nhds (x := Real.log (1 - Real.exp (-s k)))).sub hslope
    have hval : Real.log (1 - Real.exp (-s k)) - s k * Real.exp (-s k) / (1 - Real.exp (-s k)) =
        -(Real.binEntropy (Real.exp (-s k)) / (1 - Real.exp (-s k))) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
        Real.log_exp]
      field_simp [h1.ne']; ring
    rw [hval] at hlim
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun α (hα : α < 1) ↦ ?_)
    have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα).ne'
    have hα1 : α - 1 ≠ 0 := (sub_neg.mpr hα).ne
    simp only [f, slope_def_field, one_mul]; field_simp [h1α, hα1]; ring
  refine hsum.congr fun α ↦ ?_
  rw [petzRenyiTermI_def, Finset.mul_sum]

/-! ### 5. Divergence of individual singular log terms and exact cancellation in
$\mathcal{R}_\alpha^{II} + \mathcal{R}_\alpha^{IV}$ (Eq. 6.18–6.20, 6.23–6.27) -/

/-- **Divergence witness for the printed intermediate limit in Equations (6.18)–(6.20)**
(`README.md#formalization-notes`): for any $t > 0$, as $\alpha \to 1^-$,
$\frac{1}{1-\alpha}\log(1 - e^{-t(1-\alpha)}) \to -\infty$ (`atBot`), rather than $-t$. -/
theorem tendsto_inv_one_sub_mul_log_one_sub_exp_atBot {t : ℝ} (ht : 0 < t) :
    Tendsto (fun α : ℝ ↦ (1 / (1 - α)) * Real.log (1 - Real.exp (-t * (1 - α))))
      (𝓝[<] 1) atBot := by
  have h1 : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_nhdsWithin_of_forall fun α hα ↦ sub_pos.mpr hα⟩
    have hc : Continuous (fun α : ℝ ↦ 1 - α) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun α : ℝ ↦ 1 / (1 - α)) (𝓝[<] 1) atTop := by
    simpa [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h1
  have hinner : Tendsto (fun α : ℝ ↦ 1 - Real.exp (-t * (1 - α))) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun α : ℝ ↦ 1 - Real.exp (-t * (1 - α))) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun α (hα : α < 1) ↦ ?_
      rw [Set.mem_Ioi, show -t * (1 - α) = -(t * (1 - α)) by ring]
      exact one_sub_exp_neg_pos (mul_pos ht (sub_pos.mpr hα))
  exact Filter.Tendsto.atTop_mul_atBot₀ hinv (Real.tendsto_log_nhdsGT_zero.comp hinner)

/-- **Divergence witness for the printed intermediate limit in Equation (6.27)**
(`README.md#formalization-notes`): for any $t > 0$, as $\alpha \to 1^-$,
$\frac{-1}{1-\alpha}\log(1 - e^{-t(1-\alpha)}) \to +\infty$ (`atTop`), rather than $+t$. -/
theorem tendsto_neg_inv_one_sub_mul_log_one_sub_exp_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun α : ℝ ↦ (-1 / (1 - α)) * Real.log (1 - Real.exp (-t * (1 - α))))
      (𝓝[<] 1) atTop := by
  refine (tendsto_neg_atBot_atTop.comp (tendsto_inv_one_sub_mul_log_one_sub_exp_atBot ht)).congr
    fun α ↦ ?_
  simp only [Function.comp_apply]; ring

/-- For $n \ge 1$ and $t_k > 0$, the isolated second Petz–Rényi term $\mathcal{R}_\alpha^{II}$
diverges to $-\infty$ as $\alpha \to 1^-$ (Equations 6.18–6.20,
`README.md#formalization-notes`). -/
theorem tendsto_petzRenyiTermII_atBot [NeZero n] {t : Fin n → ℝ} (ht : ∀ k : Fin n, 0 < t k) :
    Tendsto (fun α : ℝ ↦ petzRenyiTermII α t) (𝓝[<] 1) atBot := by
  have hterm (k : Fin n) :
      Tendsto (fun α : ℝ ↦ -Real.log (1 - Real.exp (-t k)) +
          (1 / (1 - α)) * Real.log (1 - Real.exp (-t k * (1 - α)))) (𝓝[<] 1) atBot :=
    tendsto_const_nhds.add_atBot (tendsto_inv_one_sub_mul_log_one_sub_exp_atBot (ht k))
  have hrest : ∀ s : Finset (Fin n), s.Nonempty →
      Tendsto (fun α : ℝ ↦ ∑ k ∈ s, (-Real.log (1 - Real.exp (-t k)) +
          (1 / (1 - α)) * Real.log (1 - Real.exp (-t k * (1 - α))))) (𝓝[<] 1) atBot := by
    intro s hs_ne
    induction hs_ne using Finset.Nonempty.cons_induction with
    | singleton k => simpa using hterm k
    | cons k s hks _ ih =>
      simp_rw [Finset.sum_cons]
      exact (hterm k).atBot_add_atBot ih
  simpa only [petzRenyiTermII_def] using hrest Finset.univ ⟨0, Finset.mem_univ 0⟩

/-- **Equation (6.24)**: $B_\alpha D((1-\alpha)\mathbf{t}) B_\alpha = I_{2n}$
for $\alpha < 1$ and $t_k > 0$. -/
theorem petzRenyiB_mul_thermalDiag_mul_petzRenyiB {α : ℝ} (hα1 : α < 1)
    {t : Fin n → ℝ} (ht : ∀ k : Fin n, 0 < t k) :
    petzRenyiB α t * thermalDiag (fun k ↦ (1 - α) * t k) * petzRenyiB α t = 1 := by
  have hcoth_pos (k : Fin n) : 0 < cothHalf ((1 - α) * t k) :=
    lt_trans (by norm_num) (one_half_lt_cothHalf (mul_pos (sub_pos.mpr hα1) (ht k)))
  have hscalar (k : Fin n) :
      (Real.sqrt (cothHalf ((1 - α) * t k)))⁻¹ * cothHalf ((1 - α) * t k) *
        (Real.sqrt (cothHalf ((1 - α) * t k)))⁻¹ = 1 := by
    have hne : Real.sqrt (cothHalf ((1 - α) * t k)) ≠ 0 := (Real.sqrt_pos.mpr (hcoth_pos k)).ne'
    calc (Real.sqrt (cothHalf ((1 - α) * t k)))⁻¹ * cothHalf ((1 - α) * t k) *
            (Real.sqrt (cothHalf ((1 - α) * t k)))⁻¹
        = (Real.sqrt (cothHalf ((1 - α) * t k)) * Real.sqrt (cothHalf ((1 - α) * t k))) *
            ((Real.sqrt (cothHalf ((1 - α) * t k)))⁻¹ *
              (Real.sqrt (cothHalf ((1 - α) * t k)))⁻¹) := by
          rw [Real.mul_self_sqrt (hcoth_pos k).le]; ring
      _ = 1 := by field_simp [hne]
  rw [petzRenyiB_def, thermalDiag_eq_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext (k | k) <;> simpa using hscalar k

/-- **Determinant factorization for Equation (6.23)**:
$\det(L_\rho^T D(\alpha\mathbf{s}) L_\rho + D((1-\alpha)\mathbf{t})) =
\det(D((1-\alpha)\mathbf{t})) \cdot \det(I_{2n} + B_\alpha L_\rho^T D(\alpha\mathbf{s}) L_\rho
B_\alpha)$. -/
theorem det_petzRenyiCovSum_eq {α : ℝ} (hα1 : α < 1)
    {t : Fin n → ℝ} (ht : ∀ k : Fin n, 0 < t k) (s : Fin n → ℝ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    (petzRenyiCovSum α s t L_ρ).det =
      (thermalDiag (fun k ↦ (1 - α) * t k)).det *
        (1 + petzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
          petzRenyiB α t).det := by
  have hB_eq : petzRenyiB α t * petzRenyiCovSum α s t L_ρ * petzRenyiB α t =
      1 + petzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
        petzRenyiB α t := by
    rw [petzRenyiCovSum_def, Matrix.mul_add, Matrix.add_mul,
      petzRenyiB_mul_thermalDiag_mul_petzRenyiB hα1 ht, add_comm]
  have hB_det :
      (thermalDiag (fun k ↦ (1 - α) * t k)).det * (petzRenyiB α t).det * (petzRenyiB α t).det =
        1 := by
    have h1 := congrArg Matrix.det (petzRenyiB_mul_thermalDiag_mul_petzRenyiB hα1 ht)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h1
    linarith
  have h2 := congrArg Matrix.det hB_eq
  rw [Matrix.det_mul, Matrix.det_mul] at h2
  calc (petzRenyiCovSum α s t L_ρ).det
      = (petzRenyiCovSum α s t L_ρ).det * ((thermalDiag (fun k ↦ (1 - α) * t k)).det *
          (petzRenyiB α t).det * (petzRenyiB α t).det) := by rw [hB_det, mul_one]
    _ = (thermalDiag (fun k ↦ (1 - α) * t k)).det *
          ((petzRenyiB α t).det * (petzRenyiCovSum α s t L_ρ).det *
            (petzRenyiB α t).det) := by ring
    _ = (thermalDiag (fun k ↦ (1 - α) * t k)).det *
          (1 + petzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
            petzRenyiB α t).det := by rw [h2]

/-- Explicit product formula $\det(D(\mathbf{r})) = \prod_{k=1}^n \mathrm{cothHalf}(r_k)^2$. -/
theorem det_thermalDiag (r : Fin n → ℝ) :
    (thermalDiag r).det = ∏ k : Fin n, (cothHalf (r k)) ^ 2 := by
  rw [thermalDiag_eq_diagonal, Matrix.det_diagonal, Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by simp [sq]

/-- **Equations (6.23) and (6.25)**: expansion of
$\mathcal{R}_\alpha^{IV}$ by factoring out $\det(D((1-\alpha)\mathbf{t}))$. -/
theorem petzRenyiTermIV_eq_add_log_det {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    petzRenyiTermIV α s t L_ρ =
      (1 / (2 * (1 - α))) *
        ((∑ k : Fin n,
            2 * (Real.log ((1 + Real.exp (-t k * (1 - α))) / 2) -
                  Real.log (1 - Real.exp (-t k * (1 - α))))) +
          Real.log
            (1 + petzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
              petzRenyiB α t).det) := by
  have hdet_sum : 0 < (petzRenyiCovSum α s t L_ρ).det := det_petzRenyiCovSum_pos hα hα1 hs ht L_ρ
  have hdet_D : 0 < (thermalDiag (fun k ↦ (1 - α) * t k)).det :=
    (isGaussianCovariance_thermalDiag (fun k ↦ mul_pos (sub_pos.mpr hα1) (ht k))).posDef.det_pos
  have hfact := det_petzRenyiCovSum_eq hα1 ht s L_ρ
  have hdet_B : 0 < (1 + petzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
      petzRenyiB α t).det :=
    pos_of_mul_pos_right (hfact ▸ hdet_sum) hdet_D.le
  have hlog_D : Real.log (thermalDiag (fun k ↦ (1 - α) * t k)).det =
      ∑ k : Fin n, 2 * (Real.log ((1 + Real.exp (-t k * (1 - α))) / 2) -
        Real.log (1 - Real.exp (-t k * (1 - α)))) := by
    rw [det_thermalDiag, Real.log_prod fun k _ ↦ pow_ne_zero 2
      (lt_trans (by norm_num) (one_half_lt_cothHalf (mul_pos (sub_pos.mpr hα1) (ht k)))).ne']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos : 0 < (1 - α) * t k := mul_pos (sub_pos.mpr hα1) (ht k)
    have h1 : 0 < (1 + Real.exp (-t k * (1 - α))) / 2 := by positivity
    have h2 : 0 < 1 - Real.exp (-t k * (1 - α)) := by
      rw [show -t k * (1 - α) = -((1 - α) * t k) by ring]
      exact one_sub_exp_neg_pos hpos
    have hcoth : cothHalf ((1 - α) * t k) =
        ((1 + Real.exp (-t k * (1 - α))) / 2) / (1 - Real.exp (-t k * (1 - α))) := by
      rw [cothHalf_def, show -((1 - α) * t k) = -t k * (1 - α) by ring]; ring
    rw [Real.log_pow, hcoth, Real.log_div h1.ne' h2.ne']; norm_num
  rw [petzRenyiTermIV_def, hfact, Real.log_mul hdet_D.ne' hdet_B.ne', hlog_D]

/-- **Exact algebraic cancellation of the divergent terms $\pm \frac{1}{1-\alpha}\log(1 -
e^{-t_k(1-\alpha)})$ in $\mathcal{R}_\alpha^{II} + \mathcal{R}_\alpha^{IV}$**: for every
$0 < \alpha < 1$, the opposite singular terms in Equations (6.14) and (6.25) cancel identically. -/
theorem petzRenyiTermII_add_petzRenyiTermIV {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    petzRenyiTermII α t + petzRenyiTermIV α s t L_ρ =
      (∑ k : Fin n,
          (-Real.log (1 - Real.exp (-t k)) +
            (1 / (1 - α)) * Real.log ((1 + Real.exp (-t k * (1 - α))) / 2))) +
        (1 / (2 * (1 - α))) *
          Real.log
            (1 + petzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
              petzRenyiB α t).det := by
  rw [petzRenyiTermII_def, petzRenyiTermIV_eq_add_log_det hα hα1 hs ht L_ρ]
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hsum :
      (∑ k : Fin n, (-Real.log (1 - Real.exp (-t k)) +
          (1 / (1 - α)) * Real.log (1 - Real.exp (-t k * (1 - α))))) +
        (1 / (2 * (1 - α))) * ∑ k : Fin n,
          2 * (Real.log ((1 + Real.exp (-t k * (1 - α))) / 2) -
            Real.log (1 - Real.exp (-t k * (1 - α)))) =
        ∑ k : Fin n, (-Real.log (1 - Real.exp (-t k)) +
          (1 / (1 - α)) * Real.log ((1 + Real.exp (-t k * (1 - α))) / 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [h1α]; ring
  linear_combination hsum

/-- **Equation (6.26)**: for every $t_k \in \mathbb{R}$,
$\lim_{\alpha \to 1^-} \frac{1}{1-\alpha}\log\left(\frac{1 + e^{-t_k(1-\alpha)}}{2}\right) =
-\frac{t_k}{2}$. -/
theorem tendsto_inv_one_sub_mul_log_one_add_exp_div_two_nhdsLT_one (t : ℝ) :
    Tendsto
      (fun α : ℝ ↦ (1 / (1 - α)) * Real.log ((1 + Real.exp (-t * (1 - α))) / 2))
      (𝓝[<] 1) (𝓝 (-(t / 2))) := by
  let g : ℝ → ℝ := fun α ↦ Real.log ((1 + Real.exp (-t * (1 - α))) / 2)
  have hg1 : g 1 = 0 := by simp [g]
  have hg_deriv : HasDerivAt g (t / 2) 1 := by
    have hd1 : HasDerivAt (fun α : ℝ ↦ -t * (1 - α)) (-t * (-1)) 1 :=
      ((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul (-t)
    have hd3 := (((hd1.exp).const_add 1).div_const 2).log (by norm_num)
    convert hd3 using 1; norm_num
  have hslope : Tendsto (slope g 1) (𝓝[<] 1) (𝓝 (t / 2)) := by
    have hw := hasDerivWithinAt_iff_tendsto_slope.mp (hg_deriv.hasDerivWithinAt (s := Set.Iio 1))
    rwa [Set.sdiff_singleton_eq_self (by simp)] at hw
  refine (hslope.neg).congr' (eventually_nhdsWithin_of_forall fun α (hα : α < 1) ↦ ?_)
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα).ne'
  have hα1 : α - 1 ≠ 0 := (sub_neg.mpr hα).ne
  simp only [slope_def_field, hg1, sub_zero, g]; field_simp [h1α, hα1]; ring

/-! ### 6. Hyperbolic limit and limit of $\mathcal{R}_\alpha^{III}$ (Eq. 6.21–6.22) -/

/-- **Equations (6.21) & (6.36) (lines 606, 683) reciprocal hyperbolic limit**: for $t > 0$,
$\lim_{\alpha \to 1^-} ((1 - \alpha)\,\mathrm{cothHalf}((1-\alpha)t))^{-1} = t$. -/
theorem tendsto_inv_one_sub_mul_cothHalf_nhdsLT_one {t : ℝ} (ht : 0 < t) :
    Tendsto (fun α : ℝ ↦ ((1 - α) * cothHalf ((1 - α) * t))⁻¹) (𝓝[<] 1) (𝓝 t) := by
  let f : ℝ → ℝ := fun α ↦ Real.exp ((α - 1) * t)
  have hf1 : f 1 = 1 := by simp [f]
  have hf_deriv : HasDerivAt f t 1 := by
    have hd1 : HasDerivAt (fun α : ℝ ↦ (α - 1) * t) t 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).mul_const t
    simpa [f] using hd1.exp
  have hslope : Tendsto (slope f 1) (𝓝[<] 1) (𝓝 t) := by
    have hw := hasDerivWithinAt_iff_tendsto_slope.mp (hf_deriv.hasDerivWithinAt (s := Set.Iio 1))
    rwa [Set.sdiff_singleton_eq_self (by simp)] at hw
  have hfac : Tendsto (fun α : ℝ ↦ 2 / (1 + Real.exp ((α - 1) * t))) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun α : ℝ ↦ 2 / (1 + Real.exp ((α - 1) * t))) 1 :=
      ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
    have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    rwa [show (2 : ℝ) / (1 + Real.exp ((1 - 1) * t)) = 1 by norm_num] at hlim
  have hprod := hfac.mul hslope
  rw [one_mul] at hprod
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun α (hα : α < 1) ↦ ?_)
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hpos : 0 < (1 - α) * t := mul_pos h1α ht
  have hexp : -((1 - α) * t) = (α - 1) * t := by ring
  have hnum : 1 + Real.exp ((α - 1) * t) ≠ 0 := by positivity
  have hden : 1 - Real.exp ((α - 1) * t) ≠ 0 := by
    rw [← hexp]; exact (one_sub_exp_neg_pos hpos).ne'
  dsimp only
  rw [cothHalf_def, hexp]
  simp only [slope_def_field, hf1, f]
  have hα1 : α - 1 ≠ 0 := (sub_neg.mpr hα).ne
  field_simp [h1α.ne', hα1, hnum, hden]; ring

/-- **Line 606 & Line 683 hyperbolic limit**: for $t > 0$,
$\lim_{\alpha \to 1^-} \frac{1-\alpha}{2}\coth\left(\frac{(1-\alpha)t}{2}\right) = \frac{1}{t}$. -/
theorem tendsto_one_sub_mul_cothHalf_nhdsLT_one {t : ℝ} (ht : 0 < t) :
    Tendsto (fun α : ℝ ↦ (1 - α) * cothHalf ((1 - α) * t)) (𝓝[<] 1) (𝓝 t⁻¹) := by
  simpa using (tendsto_inv_one_sub_mul_cothHalf_nhdsLT_one ht).inv₀ ht.ne'

private theorem continuous_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) := by
  open scoped Matrix.Norms.Operator in
  exact (Matrix.differentiable_det (n := ι) (𝕜 := ℝ)).continuous

private theorem continuous_matrix_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (Matrix.adjugate : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.adjugate_apply]
  refine continuous_matrix_det.comp (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
  by_cases h : r = j
  · subst h; simp only [Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne h]; exact (continuous_apply c).comp (continuous_apply r)

private theorem tendsto_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} {l : Filter α} {G : α → Matrix ι ι ℝ} {G₁ : Matrix ι ι ℝ}
    (hG : Tendsto G l (𝓝 G₁)) (hdet : G₁.det ≠ 0) :
    Tendsto (fun x ↦ (G x)⁻¹) l (𝓝 G₁⁻¹) := by
  have hdet_tendsto : Tendsto (fun x ↦ (G x).det) l (𝓝 G₁.det) :=
    (continuous_matrix_det.tendsto G₁).comp hG
  have hadj_tendsto : Tendsto (fun x ↦ (G x).adjugate) l (𝓝 G₁.adjugate) :=
    (continuous_matrix_adjugate.tendsto G₁).comp hG
  have hinv_eq (M : Matrix ι ι ℝ) : (M.det)⁻¹ • M.adjugate = M⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simpa only [hinv_eq] using (hdet_tendsto.inv₀ hdet).smul hadj_tendsto

/-- **Equation (6.21)**: for $0 < \alpha < 1$, bringing the factor
$\frac{1}{1-\alpha}$ inside the matrix inverse gives
$\mathcal{R}_\alpha^{III} = \widetilde{\mathbf{m}}_\rho^T
\{(1-\alpha) L_\rho^T D(\alpha\mathbf{s}) L_\rho + (1-\alpha) D((1-\alpha)\mathbf{t})\}^{-1}
\widetilde{\mathbf{m}}_\rho$. -/
theorem petzRenyiTermIII_eq_dotProduct_smul_inv {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    petzRenyiTermIII α s t m_ρ L_ρ =
      dotProduct (tildeMean m_ρ)
        (((1 - α) • petzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ)) := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hdet : IsUnit (petzRenyiCovSum α s t L_ρ).det :=
    isUnit_iff_ne_zero.mpr (det_petzRenyiCovSum_pos hα hα1 hs ht L_ρ).ne'
  have hinv : ((1 - α) • petzRenyiCovSum α s t L_ρ)⁻¹ =
      (1 - α)⁻¹ • (petzRenyiCovSum α s t L_ρ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ h1α,
      Matrix.mul_nonsing_inv _ hdet, one_smul]
  rw [petzRenyiTermIII_def, hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, one_div]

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

/-- **Equations (6.21)–(6.22)**: as $\alpha \to 1^-$,
$\lim_{\alpha \to 1^-} \mathcal{R}_\alpha^{III} = \sum_{k=1}^n t_k |(m_\rho)_k|^2$. -/
theorem tendsto_petzRenyiTermIII_nhdsLT_one {s t : Fin n → ℝ}
    (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    Tendsto (fun α : ℝ ↦ petzRenyiTermIII α s t m_ρ L_ρ) (𝓝[<] 1)
      (𝓝 (∑ k : Fin n, t k * Complex.normSq (m_ρ k))) := by
  let G₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.diagonal (Sum.elim (fun k ↦ (t k)⁻¹) (fun k ↦ (t k)⁻¹))
  have hG₁_mul : G₁ * Matrix.diagonal (Sum.elim t t) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext (k | k) <;> simp [(ht k).ne']
  have hG₁_det : G₁.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hG₁_mul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hG : Tendsto (fun α : ℝ ↦ (1 - α) • petzRenyiCovSum α s t L_ρ) (𝓝[<] 1) (𝓝 G₁) := by
    have h1 : Tendsto (fun α : ℝ ↦ (1 - α) • (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1))
        (𝓝[<] 1) (𝓝 0) := by
      have hα : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (𝓝 0) := by
        have hc : Continuous (fun α : ℝ ↦ 1 - α) := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      have h1s : ∀ k : Fin n, 0 < (1 : ℝ) * s k := fun k ↦ by simpa using hs k
      have hD : Tendsto (fun α : ℝ ↦ L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1)
          (𝓝[<] 1) (𝓝 (L_ρ.1ᵀ * thermalDiag (fun k ↦ 1 * s k) * L_ρ.1)) :=
        (tendsto_const_nhds.mul
          (tendsto_thermalDiag h1s (continuous_id.continuousWithinAt (s := Set.Iio 1)))).mul
          tendsto_const_nhds
      simpa using hα.smul hD
    have h2 : Tendsto (fun α : ℝ ↦ (1 - α) • thermalDiag (fun k ↦ (1 - α) * t k))
        (𝓝[<] 1) (𝓝 G₁) := by
      have hdiag : (fun α : ℝ ↦ (1 - α) • thermalDiag (fun k ↦ (1 - α) * t k)) =
          fun α : ℝ ↦ Matrix.diagonal (Sum.elim (fun k ↦ (1 - α) * cothHalf ((1 - α) * t k))
            (fun k ↦ (1 - α) * cothHalf ((1 - α) * t k))) := by
        ext α (i | i) (j | j) <;> simp [Matrix.diagonal_apply]
      rw [hdiag]
      refine tendsto_matrix_diagonal ?_
      rintro (k | k) <;> exact tendsto_one_sub_mul_cothHalf_nhdsLT_one (ht k)
    have hadd := h1.add h2
    rw [zero_add] at hadd
    exact hadd.congr fun α ↦ by rw [petzRenyiCovSum_def, smul_add]
  have hG_inv : Tendsto (fun α : ℝ ↦ ((1 - α) • petzRenyiCovSum α s t L_ρ)⁻¹) (𝓝[<] 1)
      (𝓝 (Matrix.diagonal (Sum.elim t t))) := by
    rw [← Matrix.inv_eq_right_inv hG₁_mul]
    exact tendsto_matrix_inv hG hG₁_det
  have hquad_cont : Continuous (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
      dotProduct (tildeMean m_ρ) (M.mulVec (tildeMean m_ρ))) := by
    simp only [dotProduct, mulVec]; fun_prop
  have hlim := (hquad_cont.tendsto (Matrix.diagonal (Sum.elim t t))).comp hG_inv
  rw [dotProduct_tildeMean_diagonal_mulVec] at hlim
  have hev : ∀ᶠ α : ℝ in 𝓝[<] 1, 0 < α ∧ α < 1 := by
    refine Filter.eventually_inf_principal.mpr ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with α hα0 hα1
    exact ⟨hα0, hα1⟩
  refine hlim.congr' ?_
  filter_upwards [hev] with α ⟨hα0, hα1⟩
  exact (petzRenyiTermIII_eq_dotProduct_smul_inv hα0 hα1 hs ht m_ρ L_ρ).symm

/-! ### 7. Lemma 5 and main limit $\lim_{\alpha \to 1^-} S_\alpha(\rho \parallel
\sigma) = S(\rho \parallel \sigma)$ -/

/-- **Lemma 5 (Eq. 6.28–6.30; Eq. 6.29)**: Let $F : \mathbb{R} \to
\mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$ be a family of finite square matrices such that
$\lim_{\theta \to 0^+} F_\theta = F_0$. Then
$$\lim_{\theta \to 0^+} \frac{1}{\theta}\log\det(I + \theta F_\theta) = \mathrm{Tr}\,F_0.$$ -/
theorem tendsto_inv_mul_log_det_one_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → Matrix ι ι ℝ} {F₀ : Matrix ι ι ℝ}
    (hF : Tendsto F (𝓝[>] 0) (𝓝 F₀)) :
    Tendsto (fun θ : ℝ ↦ θ⁻¹ * Real.log (1 + θ • F θ).det) (𝓝[>] 0) (𝓝 F₀.trace) := by
  open scoped Matrix.Norms.Operator in
  let g : ℝ → Matrix ι ι ℝ := fun θ ↦ 1 + θ • F θ
  have hg0 : g 0 = 1 := by simp [g]
  have hdiff : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := Set.sdiff_singleton_eq_self (by simp)
  have hg_slope : Tendsto (slope g 0) (𝓝[Set.Ioi 0 \ {0}] 0) (𝓝 F₀) := by
    rw [hdiff]
    refine hF.congr' (eventually_nhdsWithin_of_forall fun θ (hθ : 0 < θ) ↦ ?_)
    simp [g, slope, vsub_eq_sub, inv_smul_smul₀ hθ.ne']
  have hg : HasDerivWithinAt g F₀ (Set.Ioi 0) 0 := hasDerivWithinAt_iff_tendsto_slope.mpr hg_slope
  have hdet0 : HasFDerivAt (Matrix.det : Matrix ι ι ℝ → ℝ)
      ⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ (g 0) := by
    rw [hg0]; exact Matrix.hasFDerivAt_det_one (n := ι) (𝕜 := ℝ)
  have hdet : HasDerivWithinAt (fun θ : ℝ ↦ (g θ).det) F₀.trace (Set.Ioi 0) 0 :=
    hdet0.comp_hasDerivWithinAt 0 hg
  have hlog0 : HasDerivAt Real.log 1 ((g 0).det) := by
    rw [hg0, Matrix.det_one]; simpa using Real.hasDerivAt_log one_ne_zero
  have hlog : HasDerivWithinAt (fun θ : ℝ ↦ Real.log (g θ).det) F₀.trace (Set.Ioi 0) 0 := by
    have hcomp := hlog0.comp_hasDerivWithinAt 0 hdet
    rwa [one_mul] at hcomp
  have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hlog
  rw [hdiff] at hsl
  refine hsl.congr fun θ ↦ ?_
  simp only [g, slope_def_field, hg0, Matrix.det_one, Real.log_one, sub_zero]; ring

/-- **Equation (6.36)**: for $t_k > 0$,
$\lim_{\alpha \to 1^-} \frac{1}{1-\alpha} D((1-\alpha)\mathbf{t})^{-1} =
\mathrm{diag}(t_1, \dots, t_n; t_1, \dots, t_n)$. -/
theorem tendsto_inv_one_sub_smul_inv_thermalDiag_nhdsLT_one
    {t : Fin n → ℝ} (ht : ∀ k : Fin n, 0 < t k) :
    Tendsto (fun α : ℝ ↦ (1 - α)⁻¹ • (thermalDiag (fun k ↦ (1 - α) * t k))⁻¹)
      (𝓝[<] 1) (𝓝 (Matrix.diagonal (Sum.elim t t))) := by
  have hlim : Tendsto (fun α : ℝ ↦ Matrix.diagonal
        (Sum.elim (fun k ↦ ((1 - α) * cothHalf ((1 - α) * t k))⁻¹)
          (fun k ↦ ((1 - α) * cothHalf ((1 - α) * t k))⁻¹)))
      (𝓝[<] 1) (𝓝 (Matrix.diagonal (Sum.elim t t))) := by
    refine tendsto_matrix_diagonal ?_
    rintro (k | k) <;> exact tendsto_inv_one_sub_mul_cothHalf_nhdsLT_one (ht k)
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun α (hα : α < 1) ↦ ?_)
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hcoth_ne (k : Fin n) : cothHalf ((1 - α) * t k) ≠ 0 :=
    (lt_trans (by norm_num) (one_half_lt_cothHalf (mul_pos h1α (ht k)))).ne'
  have hinv_D : (thermalDiag (fun k ↦ (1 - α) * t k))⁻¹ =
      Matrix.diagonal (Sum.elim (fun k ↦ (cothHalf ((1 - α) * t k))⁻¹)
        (fun k ↦ (cothHalf ((1 - α) * t k))⁻¹)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [thermalDiag_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext (k | k) <;> simp [hcoth_ne k]
  dsimp only
  rw [hinv_D]
  ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply, mul_comm]

/-- **Equation (6.37) trace identity**:
$\mathrm{Tr}(\mathrm{diag}(t_1, \dots, t_n; t_1, \dots, t_n) C') =
\sum_{k=1}^n t_k\,\mathrm{Tr}\,T_k$ where $T_k = \mathrm{marginalCov}\,C'\,k$. -/
theorem trace_diagonal_mul_eq_sum_marginalCov (t : Fin n → ℝ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (Matrix.diagonal (Sum.elim t t) * C').trace =
      ∑ k : Fin n, t k * (marginalCov C' k).trace := by
  simp_rw [trace_marginalCov]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Equation (6.37) (line 696) missing-factor witness
(`README.md#formalization-notes`)**: for
every $n \ge 1$, $t_k > 0$, and Gaussian covariance matrix $C'$, the left-hand side
$\frac{1}{2}\mathrm{Tr}(\mathrm{diag}(t, t) C')$ equals
$\sum_{k=1}^n \frac{t_k}{2}\,\mathrm{Tr}\,T_k$, which is strictly smaller than the expression
$\sum_{k=1}^n t_k\,\mathrm{Tr}\,T_k$ printed on line 696 of `arXiv:2102.06708v2`. -/
theorem half_trace_diagonal_mul_lt_sum_marginalCov [NeZero n] {t : Fin n → ℝ}
    (ht : ∀ k : Fin n, 0 < t k) {C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hC' : IsGaussianCovariance C') :
    (1 / 2 : ℝ) * (Matrix.diagonal (Sum.elim t t) * C').trace =
        ∑ k : Fin n, (t k / 2) * (marginalCov C' k).trace ∧
      (1 / 2 : ℝ) * (Matrix.diagonal (Sum.elim t t) * C').trace <
        ∑ k : Fin n, t k * (marginalCov C' k).trace := by
  have heq : (1 / 2 : ℝ) * (Matrix.diagonal (Sum.elim t t) * C').trace =
      ∑ k : Fin n, (t k / 2) * (marginalCov C' k).trace := by
    rw [trace_diagonal_mul_eq_sum_marginalCov, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨heq, ?_⟩
  have htr_pos (k : Fin n) : 0 < (marginalCov C' k).trace := by
    have hpd := hC'.posDef.submatrix (modeEmbed_injective k)
    have h1 : 0 < C' (Sum.inl k) (Sum.inl k) := by
      simpa [marginalCov_def, modeEmbed_def] using hpd.diag_pos (i := Sum.inl 0)
    have h2 : 0 < C' (Sum.inr k) (Sum.inr k) := by
      simpa [marginalCov_def, modeEmbed_def] using hpd.diag_pos (i := Sum.inr 0)
    rw [trace_marginalCov]; linarith
  have hsum_pos : 0 < ∑ k : Fin n, t k * (marginalCov C' k).trace :=
    Finset.sum_pos (fun k _ ↦ mul_pos (ht k) (htr_pos k)) Finset.univ_nonempty
  rw [← trace_diagonal_mul_eq_sum_marginalCov] at hsum_pos ⊢
  linarith

/-- **Equations (6.35)–(6.37)**: applying
Lemma 5 to $\theta = 1 - \alpha$ and $B_\alpha = D((1-\alpha)\mathbf{t})^{-1/2}$
yields
$$\lim_{\alpha \to 1^-} \frac{1}{2(1-\alpha)}\log\det\left(I_{2n} +
B_\alpha L_\rho^T D(\alpha\mathbf{s}) L_\rho B_\alpha\right) =
\sum_{k=1}^n \frac{t_k}{2}\,\mathrm{Tr}\,T_k,$$
where $T_k = \mathrm{marginalCov}\,(L_\rho^T D(\mathbf{s}) L_\rho)\,k$. -/
theorem tendsto_half_inv_one_sub_mul_log_det_one_add_petzRenyiB_nhdsLT_one
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    Tendsto
      (fun α : ℝ ↦
        (1 / (2 * (1 - α))) *
          Real.log
            (1 + petzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) *
              petzRenyiB α t).det)
      (𝓝[<] 1)
      (𝓝 (∑ k : Fin n, (t k / 2) * (marginalCov (L_ρ.1ᵀ * thermalDiag s * L_ρ.1) k).trace)) := by
  let C_ρ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := L_ρ.1ᵀ * thermalDiag s * L_ρ.1
  let B₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.diagonal (Sum.elim (fun k ↦ Real.sqrt (t k)) (fun k ↦ Real.sqrt (t k)))
  let F₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := B₀ * C_ρ * B₀
  let B_θ : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun θ ↦
    Matrix.diagonal (Sum.elim (fun k ↦ (Real.sqrt (θ * cothHalf (θ * t k)))⁻¹)
      (fun k ↦ (Real.sqrt (θ * cothHalf (θ * t k)))⁻¹))
  let F : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun θ ↦
    B_θ θ * (L_ρ.1ᵀ * thermalDiag (fun k ↦ (1 - θ) * s k) * L_ρ.1) * B_θ θ
  have h1_sub : Tendsto (fun θ : ℝ ↦ 1 - θ) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun θ : ℝ ↦ 1 - θ) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hθ_to_α : Tendsto (fun θ : ℝ ↦ 1 - θ) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h1_sub, eventually_nhdsWithin_of_forall fun θ (hθ : 0 < θ) ↦ sub_lt_self 1 hθ⟩
  have hB_θ : Tendsto B_θ (𝓝[>] 0) (𝓝 B₀) := by
    have hdiag (k : Fin n) : Tendsto (fun θ : ℝ ↦ (Real.sqrt (θ * cothHalf (θ * t k)))⁻¹)
        (𝓝[>] 0) (𝓝 (Real.sqrt (t k))) := by
      have hc := (tendsto_inv_one_sub_mul_cothHalf_nhdsLT_one (ht k)).comp hθ_to_α
      refine ((Real.continuous_sqrt.tendsto (t k)).comp hc).congr fun θ ↦ ?_
      simp only [Function.comp_apply, sub_sub_cancel, Real.sqrt_inv]
    refine tendsto_matrix_diagonal ?_
    rintro (k | k) <;> exact hdiag k
  have hC_θ : Tendsto (fun θ : ℝ ↦ L_ρ.1ᵀ * thermalDiag (fun k ↦ (1 - θ) * s k) * L_ρ.1)
      (𝓝[>] 0) (𝓝 C_ρ) := by
    have h1s : ∀ k : Fin n, 0 < (1 : ℝ) * s k := fun k ↦ by simpa using hs k
    simpa [C_ρ] using (tendsto_const_nhds.mul (tendsto_thermalDiag h1s h1_sub)).mul
      tendsto_const_nhds
  have hL5 := tendsto_inv_mul_log_det_one_add_smul ((hB_θ.mul hC_θ).mul hB_θ)
  have hα_to_θ : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_nhdsWithin_of_forall fun α hα ↦ sub_pos.mpr hα⟩
    have hc : Continuous (fun α : ℝ ↦ 1 - α) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hcomp := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hL5.comp hα_to_θ)
  have htr : (1 / 2 : ℝ) * F₀.trace = ∑ k : Fin n, (t k / 2) * (marginalCov C_ρ k).trace := by
    have hB₀_sq : B₀ * B₀ = Matrix.diagonal (Sum.elim t t) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext (k | k) <;> simp [Real.mul_self_sqrt (ht k).le]
    rw [show F₀.trace = (B₀ * B₀ * C_ρ).trace by
      dsimp [F₀]; rw [Matrix.trace_mul_cycle, Matrix.mul_assoc],
      hB₀_sq, trace_diagonal_mul_eq_sum_marginalCov, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [htr] at hcomp
  refine hcomp.congr' (eventually_nhdsWithin_of_forall fun α (hα : α < 1) ↦ ?_)
  have hθ : 0 < 1 - α := sub_pos.mpr hα
  have hsmul_B : (1 - α) • F (1 - α) =
      petzRenyiB α t * (L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) * petzRenyiB α t := by
    ext i j
    have hentry (idx : Fin n ⊕ Fin n) :
        (Real.sqrt ((1 - α) * cothHalf ((1 - α) * t (Sum.elim id id idx))))⁻¹ =
          (Real.sqrt (1 - α))⁻¹ *
            (Real.sqrt (cothHalf ((1 - α) * t (Sum.elim id id idx))))⁻¹ := by
      rw [Real.sqrt_mul hθ.le, mul_inv]
    have hsqrt_sq : (1 - α) * ((Real.sqrt (1 - α))⁻¹ * (Real.sqrt (1 - α))⁻¹) = 1 := by
      have hne : Real.sqrt (1 - α) ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
      calc (1 - α) * ((Real.sqrt (1 - α))⁻¹ * (Real.sqrt (1 - α))⁻¹)
          = (Real.sqrt (1 - α) * Real.sqrt (1 - α)) *
              ((Real.sqrt (1 - α))⁻¹ * (Real.sqrt (1 - α))⁻¹) := by
            rw [Real.mul_self_sqrt hθ.le]
        _ = 1 := by field_simp [hne]
    rcases i with ki | ki <;> rcases j with kj | kj <;>
      { simp only [F, B_θ, petzRenyiB_def, sub_sub_cancel, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_diagonal, Matrix.diagonal_mul, Sum.elim_inl, Sum.elim_inr]
        have hi := hentry (Sum.inl ki)
        have hj := hentry (Sum.inl kj)
        simp only [Sum.elim_inl, id_eq] at hi hj
        rw [hi, hj]
        linear_combination
          ((L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1) _ _) *
            (Real.sqrt (cothHalf ((1 - α) * t ki)))⁻¹ *
            (Real.sqrt (cothHalf ((1 - α) * t kj)))⁻¹ * hsqrt_sq }
  dsimp only [Function.comp_apply]
  rw [hsmul_B]; field_simp [hθ.ne']

/-- **Combined limit of $\mathcal{R}_\alpha^{II} + \mathcal{R}_\alpha^{IV}$ as $\alpha \to 1^-$**
(combining Eq. 6.18–6.20, Eq. 6.23–6.27, Eq.
6.35–6.37, and lines 699–702):
$$\lim_{\alpha \to 1^-} (\mathcal{R}_\alpha^{II} + \mathcal{R}_\alpha^{IV}) =
\sum_{k=1}^n \left[-\log(1 - e^{-t_k}) + \frac{t_k}{2}(\mathrm{Tr}\,T_k - 1)\right].$$ -/
theorem tendsto_petzRenyiTermII_add_petzRenyiTermIV_nhdsLT_one
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    Tendsto (fun α : ℝ ↦ petzRenyiTermII α t + petzRenyiTermIV α s t L_ρ) (𝓝[<] 1)
      (𝓝 (∑ k : Fin n, (-Real.log (1 - Real.exp (-t k)) +
        (t k / 2) * ((marginalCov (L_ρ.1ᵀ * thermalDiag s * L_ρ.1) k).trace - 1)))) := by
  have h1 : Tendsto (fun α : ℝ ↦ ∑ k : Fin n, (-Real.log (1 - Real.exp (-t k)) +
        (1 / (1 - α)) * Real.log ((1 + Real.exp (-t k * (1 - α))) / 2))) (𝓝[<] 1)
      (𝓝 (∑ k : Fin n, (-Real.log (1 - Real.exp (-t k)) + -(t k / 2)))) :=
    tendsto_finset_sum_univ fun k ↦
      tendsto_const_nhds.add (tendsto_inv_one_sub_mul_log_one_add_exp_div_two_nhdsLT_one (t k))
  have hadd := h1.add (tendsto_half_inv_one_sub_mul_log_det_one_add_petzRenyiB_nhdsLT_one hs ht L_ρ)
  have hsum_eq :
      (∑ k : Fin n, (-Real.log (1 - Real.exp (-t k)) + -(t k / 2))) +
        (∑ k : Fin n, (t k / 2) * (marginalCov (L_ρ.1ᵀ * thermalDiag s * L_ρ.1) k).trace) =
        ∑ k : Fin n, (-Real.log (1 - Real.exp (-t k)) +
          (t k / 2) * ((marginalCov (L_ρ.1ᵀ * thermalDiag s * L_ρ.1) k).trace - 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_eq] at hadd
  have hev : ∀ᶠ α : ℝ in 𝓝[<] 1, 0 < α ∧ α < 1 := by
    refine Filter.eventually_inf_principal.mpr ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with α hα0 hα1
    exact ⟨hα0, hα1⟩
  refine hadd.congr' ?_
  filter_upwards [hev] with α ⟨hα0, hα1⟩
  exact (petzRenyiTermII_add_petzRenyiTermIV hα0 hα1 hs ht L_ρ).symm

/-- **Main Convergence Theorem of Section 6 (lines 578, 705–708)**: for any two $n$-mode Gaussian
states with finite thermal parameters $0 < s_k < \infty$ and $0 < t_k < \infty$, the Petz–Rényi
relative entropy $S_\alpha(\rho \parallel \sigma)$ converges to the Umegaki quantum relative
entropy $S(\rho \parallel \sigma)$ in the limit $\alpha \to 1^-$:
$$\lim_{\alpha \to 1^-} S_\alpha(\rho \parallel \sigma) = S(\rho \parallel \sigma).$$ -/
theorem tendsto_gaussianPetzRenyi_nhdsLT_one
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    Tendsto (fun α : ℝ ↦ gaussianPetzRenyi α s t m_ρ L_ρ) (𝓝[<] 1)
      (𝓝 (gaussianRelativeEntropy s t m_ρ (L_ρ.1ᵀ * thermalDiag s * L_ρ.1))) := by
  have hcomb := ((tendsto_petzRenyiTermI_nhdsLT_one hs).add
    (tendsto_petzRenyiTermII_add_petzRenyiTermIV_nhdsLT_one hs ht L_ρ)).add
    (tendsto_petzRenyiTermIII_nhdsLT_one hs ht m_ρ L_ρ)
  have hval :
      -gaussianVonNeumannEntropy s +
          (∑ k : Fin n, (-Real.log (1 - Real.exp (-t k)) +
            (t k / 2) * ((marginalCov (L_ρ.1ᵀ * thermalDiag s * L_ρ.1) k).trace - 1))) +
          (∑ k : Fin n, t k * Complex.normSq (m_ρ k)) =
        gaussianRelativeEntropy s t m_ρ (L_ρ.1ᵀ * thermalDiag s * L_ρ.1) := by
    rw [gaussianVonNeumannEntropy_def, gaussianRelativeEntropy_def, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hval] at hcomb
  refine hcomb.congr fun α ↦ ?_
  rw [gaussianPetzRenyi_def]; ring

end Papers.arxiv_2102_06708
