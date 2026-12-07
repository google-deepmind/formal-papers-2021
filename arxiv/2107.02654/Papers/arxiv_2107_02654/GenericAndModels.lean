module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fasma Diele, Carmela Marangi, Cristiano Tamborrino, Cristina Tarantino,
"Novel energy-preserving splitting integration for Hamiltonian Monte Carlo method",
arXiv:2107.02654 (v3), https://arxiv.org/abs/2107.02654.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2107_02654.Splitting

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Step-Size Selection, Adaptive HMC, and Perturbed Gaussian Models

Formalization of the Metropolis acceptance criterion in practical Hamiltonian Monte Carlo
(Section 2.1), generic step-size selection and classical/adaptive choices of the splitting
parameter $b$ (Sections 5 and 5.1), and the benchmark Gaussian and perturbed-Gaussian target models
(Sections 6.1 and 6.3–6.5: correlated bivariate Gaussian $S_{95}$, Log-Gaussian Cox point-process
model via Cholesky reduction, and Bayesian logistic regression) from Diele, Marangi, Tamborrino,
and Tarantino (`arXiv:2107.02654v3`).

## Main declarations
- **Metropolis acceptance criterion (Section 2.1)**:
  `Papers.arxiv_2107_02654.metropolisAcceptProb`,
  `Papers.arxiv_2107_02654.metropolisAcceptProb_eq_one_iff`,
  `Papers.arxiv_2107_02654.metropolisAcceptProb_lt_one_iff`,
  `Papers.arxiv_2107_02654.metropolisAcceptProb_pos`,
  `Papers.arxiv_2107_02654.metropolisAcceptProb_nonneg`,
  `Papers.arxiv_2107_02654.metropolisAcceptProb_le_one`,
  `Papers.arxiv_2107_02654.metropolisAcceptProb_nsp2sTildeMulti_eq_one`,
  `Papers.arxiv_2107_02654.metropolisAcceptProb_nsp2sUni_eq_one`,
  `Papers.arxiv_2107_02654.metropolisAcceptProb_lt_one_of_reversible_neg_error`.
- **Step-size selection for generic distributions (Section 5)**:
  `Papers.arxiv_2107_02654.nsp2sMulti_unit_eq_nsp2sTildeMulti`,
  `Papers.arxiv_2107_02654.nsp2sMulti_const_eq_nsp2sTildeMulti`,
  `Papers.arxiv_2107_02654.thm_multi_generic_unit`,
  `Papers.arxiv_2107_02654.thm_multi_generic_isotropic`,
  `Papers.arxiv_2107_02654.thm_multi_generic_new_counterexample`.
- **Classical and adaptive $b$-selection (Section 5.1 & Algorithm 3)**:
  `Papers.arxiv_2107_02654.bMin_lt_bMax`, `Papers.arxiv_2107_02654.bMin_bounds`,
  `Papers.arxiv_2107_02654.stepSizeHb_bMax`, `Papers.arxiv_2107_02654.stepSizeHb_bMax_bounds`,
  `Papers.arxiv_2107_02654.stepSizeHb_le_sqrt_eight_lt_three`,
  `Papers.arxiv_2107_02654.bBCS`, `Papers.arxiv_2107_02654.bBCS_mem_interval`,
  `Papers.arxiv_2107_02654.bBCS_bounds`, `Papers.arxiv_2107_02654.stepSizeHb_bBCS_sq`,
  `Papers.arxiv_2107_02654.stepSizeHb_bBCS_bounds`,
  `Papers.arxiv_2107_02654.exists_bStab`, `Papers.arxiv_2107_02654.bStab`,
  `Papers.arxiv_2107_02654.bStab_spec`, `Papers.arxiv_2107_02654.bStab_mem_interval`,
  `Papers.arxiv_2107_02654.bStab_unique`, `Papers.arxiv_2107_02654.nsp2sP_paper_2008_ne_zero`,
  `Papers.arxiv_2107_02654.k31`, `Papers.arxiv_2107_02654.k32`,
  `Papers.arxiv_2107_02654.leadingErrorObj`, `Papers.arxiv_2107_02654.hasDerivAt_leadingErrorObj`,
  `exists_bML`, `bML`, `bML_spec`,
  `Papers.arxiv_2107_02654.bML_bounds`, `Papers.arxiv_2107_02654.bML_mem_interval`,
  `Papers.arxiv_2107_02654.bML_unique`, `Papers.arxiv_2107_02654.leadingErrorObj_bML_lt`,
  `Papers.arxiv_2107_02654.adaptiveFactorStep`, `Papers.arxiv_2107_02654.adaptiveFactorSeq`,
  `Papers.arxiv_2107_02654.adaptiveParamB`, `Papers.arxiv_2107_02654.rejectionCount`,
  `Papers.arxiv_2107_02654.adaptiveFactorSeq_eq_pow_rejectionCount`,
  `Papers.arxiv_2107_02654.adaptive_b_invariant`,
  `Papers.arxiv_2107_02654.tendsto_adaptiveParamB_of_rejections`.
- **Bivariate Gaussian $S_{95}$ diagonalization (Section 6.1)**:
  `Papers.arxiv_2107_02654.bivCov95`, `Papers.arxiv_2107_02654.bivEigVec`,
  `Papers.arxiv_2107_02654.bivDiag95`, `Papers.arxiv_2107_02654.bivAlpha95`,
  `Papers.arxiv_2107_02654.bivBetaUnit`, `Papers.arxiv_2107_02654.bivEigVec_transpose_mul_self`,
  `Papers.arxiv_2107_02654.bivEigVec_mul_transpose_self`,
  `Papers.arxiv_2107_02654.bivEigVec_diag_bivCov95`, `Papers.arxiv_2107_02654.bivCov95_inv`,
  `Papers.arxiv_2107_02654.bivCov95_potential_eq_diag`,
  `Papers.arxiv_2107_02654.bivCov95_hamiltonian_eq_multivariateHamiltonian`,
  `Papers.arxiv_2107_02654.bivCov95_nsp2sTilde_energy_preserving`.
- **Perturbed Gaussian models & Log-Gaussian Cox Cholesky reduction (Sections 6.3–6.4)**:
  `Papers.arxiv_2107_02654.perturbedGaussianPotential`,
  `Papers.arxiv_2107_02654.perturbedGaussianHamiltonian`,
  `Papers.arxiv_2107_02654.dotProductCLM`,
  `Papers.arxiv_2107_02654.lgcPotentialOrig`, `Papers.arxiv_2107_02654.lgcPerturbation`,
  `Papers.arxiv_2107_02654.lgcPerturbationGrad`,
  `Papers.arxiv_2107_02654.lgcPotentialOrig_eq_perturbed`,
  `Papers.arxiv_2107_02654.hasFDerivAt_lgcPerturbation`.
- **Bayesian logistic regression reduction (Section 6.5)**:
  `Papers.arxiv_2107_02654.logReg_logLikelihood_eq`,
  `Papers.arxiv_2107_02654.logRegPotentialScaled`,
  `Papers.arxiv_2107_02654.logRegPotentialScaled_eq_unscaled`,
  `Papers.arxiv_2107_02654.logRegPotentialScaled_eq_smul_one`,
  `Papers.arxiv_2107_02654.logRegPotentialScaled_div_sigma_counterexample`,
  `Papers.arxiv_2107_02654.logRegPerturbation`, `Papers.arxiv_2107_02654.logRegPerturbationGrad`,
  `Papers.arxiv_2107_02654.logRegPotentialScaled_one_eq_perturbed`,
  `Papers.arxiv_2107_02654.hasFDerivAt_logRegPerturbation`.

## Source correspondence
- `SplittingHMC_New.tex` (`arXiv:2107.02654v3`):
  - Section 2.1 (`\label{alg:buildtreepractical}`, lines 204–242):
    `metropolisAcceptProb` through `metropolisAcceptProb_lt_one_of_reversible_neg_error`.
  - Section 5 (`\label{sec:5}`, `\label{th:multi_generic_new}`, lines 909–923):
    `nsp2sMulti_unit_eq_nsp2sTildeMulti` through `thm_multi_generic_new_counterexample`.
  - Section 5.1 (`\label{b_selection}`, `\label{alg:buildtreenovel}`, lines 924–976):
    `bMin_lt_bMax` through `tendsto_adaptiveParamB_of_rejections`.
  - Section 6.1 (`\label{sec:6.1}`, lines 980–994):
    `bivCov95` through `bivCov95_nsp2sTilde_energy_preserving`.
  - Sections 6.3–6.4 (`\label{sec:6.3}`, `\label{eq:Uperturbed}`, `\label{eq:Hperturbed}`,
    `\label{eq:Systemperturbed}`, lines 1092–1181):
    `perturbedGaussianPotential` through `hasFDerivAt_lgcPerturbation`.
  - Section 6.5 (lines 1211–1240):
    `logReg_logLikelihood_eq` through `hasFDerivAt_logRegPerturbation`.

## Formalization notes
- In `\label{th:multi_generic_new}` (Section 5, lines 911–916), the unrescaled splitting method
  `\eqref{composition_2old}` (`nsp2sMulti`) with literal step size $h = h_b$ reduces to
  `\eqref{composition_3}` (`nsp2sTildeMulti` with $\Sigma = I_d$) and preserves
  $H(\mathbf{Q}, \mathbf{P}) = \frac{1}{2}\mathbf{P}^T D_\beta^{-1}\mathbf{P} +
  \frac{1}{2}\mathbf{Q}^T D_\beta^{-1}\mathbf{Q}$ when $D_\beta = I_d$ (the unit-covariance setting
  noted on line 917 and used in Sections 6.3–6.5), or for isotropic $D_\beta = c^2 I_d$ ($c \ne 0$)
  under the scaled step size $h = c^2 h_b$. When $D_\beta = 4 I_1 \ne I_1$, unscaled $h = h_b$
  does not preserve $H$, as shown at $b = 1 / 5$ in `thm_multi_generic_new_counterexample`.
- In Section 5.1 item 3 (line 935), the unique root $b_{\mathrm{stab}} \in (b_{\min}, b_{\max})$ of
  $\mathrm{p}_{h_b} = 0$ lies in $(0.2039, 0.2040)$ (`bStab_spec`), whereas at the printed decimal
  $b = 0.2008$ one has $\mathrm{p}_{h_{0.2008}} > 19 / 100$ (`nsp2sP_paper_2008_ne_zero`).
- In Section 6.5 (line 1230), reducing `logRegPotentialScaled` from general prior standard
  deviation $\sigma$ to $\sigma = 1$ requires scaling the design matrix by $\tilde{X} = \sigma X$
  (`logRegPotentialScaled_eq_smul_one`) rather than $X / \sigma$
  (`logRegPotentialScaled_div_sigma_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2107_02654

open Matrix

/-! ### 1. Metropolis Acceptance Probability in Practical HMC -/

section MetropolisAcceptance

/-- Metropolis acceptance probability $\min(1, \exp(H_0 - H_1))$ for initial Hamiltonian energy
`H0` and proposed Hamiltonian energy `H1`. -/
noncomputable def metropolisAcceptProb (H0 H1 : ℝ) : ℝ := min 1 (Real.exp (H0 - H1))

lemma metropolisAcceptProb_def (H0 H1 : ℝ) :
    metropolisAcceptProb H0 H1 = min 1 (Real.exp (H0 - H1)) := rfl

@[simp, grind =] theorem metropolisAcceptProb_self (H : ℝ) :
    metropolisAcceptProb H H = 1 := by
  rw [metropolisAcceptProb_def, sub_self, Real.exp_zero, min_self]

/-- The Metropolis acceptance probability equals `1` if and only if the energy error `H1 - H0` is
nonpositive (`H1 ≤ H0`). -/
@[simp, grind =] theorem metropolisAcceptProb_eq_one_iff (H0 H1 : ℝ) :
    metropolisAcceptProb H0 H1 = 1 ↔ H1 ≤ H0 := by
  rw [metropolisAcceptProb_def, min_eq_left_iff, Real.one_le_exp_iff, sub_nonneg]

/-- The Metropolis acceptance probability is strictly less than `1` if and only if `H0 < H1`. -/
theorem metropolisAcceptProb_lt_one_iff (H0 H1 : ℝ) :
    metropolisAcceptProb H0 H1 < 1 ↔ H0 < H1 := by
  rw [metropolisAcceptProb_def, min_lt_iff, lt_self_iff_false, false_or, Real.exp_lt_one_iff,
    sub_neg]

/-- The Metropolis acceptance probability is strictly positive for all `H0`, `H1`. -/
theorem metropolisAcceptProb_pos (H0 H1 : ℝ) : 0 < metropolisAcceptProb H0 H1 := by
  rw [metropolisAcceptProb_def]
  exact lt_min one_pos (Real.exp_pos _)

/-- The Metropolis acceptance probability is nonnegative for all `H0`, `H1`. -/
theorem metropolisAcceptProb_nonneg (H0 H1 : ℝ) : 0 ≤ metropolisAcceptProb H0 H1 :=
  le_of_lt (metropolisAcceptProb_pos H0 H1)

/-- The Metropolis acceptance probability never exceeds `1`. -/
theorem metropolisAcceptProb_le_one (H0 H1 : ℝ) : metropolisAcceptProb H0 H1 ≤ 1 := by
  rw [metropolisAcceptProb_def]
  exact min_le_left _ _

/-- Every `n`-step proposal generated by `nsp2sTildeMulti (sigmaVec α β) b (stepSizeHb b)` for
nonzero `α`, `β` and `bMin < b ≤ 1 / 4` has Metropolis acceptance probability `1`. -/
theorem metropolisAcceptProb_nsp2sTildeMulti_eq_one {d : ℕ} {α β : Fin d → ℝ}
    (hα : ∀ j, α j ≠ 0) (hβ : ∀ j, β j ≠ 0) {b : ℝ} (hb_lo : bMin < b) (hb_hi : b ≤ 1 / 4)
    (n : ℕ) (q p : Fin d → ℝ) :
    let yn := (nsp2sTildeMulti (sigmaVec α β) b (stepSizeHb b))^[n] (q, p)
    metropolisAcceptProb (multivariateHamiltonian α β q p)
      (multivariateHamiltonian α β yn.1 yn.2) = 1 := by
  intro yn
  have heq : multivariateHamiltonian α β yn.1 yn.2 = multivariateHamiltonian α β q p :=
    (thm_multi_nsp2sTilde hα hβ hb_lo hb_hi).2.2.2.1 n q p
  rw [metropolisAcceptProb_eq_one_iff, heq]

/-- Every `n`-step proposal generated by `nsp2sUni α β b (α * β * stepSizeHb b)` for nonzero `α`,
`β` and `bMin < b ≤ 1 / 4` has Metropolis acceptance probability `1`. -/
theorem metropolisAcceptProb_nsp2sUni_eq_one {α β b : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hb_lo : bMin < b) (hb_hi : b ≤ 1 / 4) (n : ℕ) (q p : ℝ) :
    let yn := (nsp2sUni α β b (α * β * stepSizeHb b))^[n] (q, p)
    metropolisAcceptProb ((1 / 2) * (q ^ 2 / α ^ 2 + p ^ 2 / β ^ 2))
      ((1 / 2) * (yn.1 ^ 2 / α ^ 2 + yn.2 ^ 2 / β ^ 2)) = 1 := by
  intro yn
  have heq := (thm_Th2_energy_preserving hα hβ hb_lo hb_hi).2 n q p
  rw [metropolisAcceptProb_eq_one_iff]
  exact le_of_eq heq

/-- Momentum-flip energy-error duality: if a map `Ψ` maps `(q1, -p1)` back to `(q0, -p0)` for a
momentum-even Hamiltonian `H` and `(q0, p0) ↦ (q1, p1)` strictly decreases energy (`H q1 p1 <
H q0 p0`), then starting at `(q1, -p1)` produces a strictly positive energy error and acceptance
probability strictly less than `1`. -/
theorem metropolisAcceptProb_lt_one_of_reversible_neg_error {Q P : Type*} [Neg P]
    {H : Q → P → ℝ} {Ψ : Q × P → Q × P} {q0 q1 : Q} {p0 p1 : P}
    (hrev : Ψ (q1, -p1) = (q0, -p0)) (heven0 : H q0 (-p0) = H q0 p0)
    (heven1 : H q1 (-p1) = H q1 p1) (hneg : H q1 p1 < H q0 p0) :
    metropolisAcceptProb (H q1 (-p1)) (H (Ψ (q1, -p1)).1 (Ψ (q1, -p1)).2) < 1 := by
  rw [hrev, metropolisAcceptProb_lt_one_iff, heven0, heven1]
  exact hneg

end MetropolisAcceptance

/-! ### 2. Step-Size Selection for Generic Distributions (Section 5) -/

section GenericStepSize
variable {d : ℕ}

/-- When $\alpha = \beta = \mathbf{1}$ ($D_\alpha = D_\beta = I_d$), the unrescaled splitting map
`nsp2sMulti` coincides identically with `nsp2sTildeMulti` at $\sigma = \mathbf{1}$. -/
theorem nsp2sMulti_unit_eq_nsp2sTildeMulti (b h : ℝ) :
    nsp2sMulti (fun _ : Fin d ↦ (1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) b h =
      nsp2sTildeMulti (fun _ : Fin d ↦ (1 : ℝ)) b h := by
  have hQ : ∀ t y,
      phiQMulti (fun _ : Fin d ↦ (1 : ℝ)) t y =
        phiQTildeMulti (fun _ : Fin d ↦ (1 : ℝ)) t y := fun t y ↦ by
    ext j <;> simp [phiQMulti_def, phiQTildeMulti_def]
  have hP : ∀ t y,
      phiPMulti (fun _ : Fin d ↦ (1 : ℝ)) t y =
        phiPTildeMulti (fun _ : Fin d ↦ (1 : ℝ)) t y := fun t y ↦ by
    ext j <;> simp [phiPMulti_def, phiPTildeMulti_def]
  funext y
  simp only [nsp2sMulti_def, nsp2sTildeMulti_def, Function.comp_apply, hQ, hP]

/-- More generally, for any isotropic standard deviation `c ≠ 0` ($D_\alpha = D_\beta = c^2 I_d$),
`nsp2sMulti` with scaled step size `c ^ 2 * h` coincides with `nsp2sTildeMulti` at
$\sigma = \mathbf{1}$ and step size `h`. -/
theorem nsp2sMulti_const_eq_nsp2sTildeMulti {c : ℝ} (hc : c ≠ 0) (b h : ℝ) :
    nsp2sMulti (fun _ : Fin d ↦ c) (fun _ : Fin d ↦ c) b (c ^ 2 * h) =
      nsp2sTildeMulti (fun _ : Fin d ↦ (1 : ℝ)) b h := by
  have hQ : ∀ t y,
      phiQMulti (fun _ : Fin d ↦ c) (c ^ 2 * t) y =
        phiQTildeMulti (fun _ : Fin d ↦ (1 : ℝ)) t y := fun t y ↦ by
    ext j
    · rfl
    · simp only [phiQMulti_snd, phiQTildeMulti_snd, mul_one]
      field_simp [hc]
  have hP : ∀ t y,
      phiPMulti (fun _ : Fin d ↦ c) (c ^ 2 * t) y =
        phiPTildeMulti (fun _ : Fin d ↦ (1 : ℝ)) t y := fun t y ↦ by
    ext j
    · simp only [phiPMulti_fst, phiPTildeMulti_fst, inv_one, mul_one]
      field_simp [hc]
    · rfl
  funext y
  simp only [nsp2sMulti_def, nsp2sTildeMulti_def, Function.comp_apply]
  rw [show b * (c ^ 2 * h) = c ^ 2 * (b * h) by ring,
    show c ^ 2 * h / 2 = c ^ 2 * (h / 2) by ring,
    show (1 - 2 * b) * (c ^ 2 * h) = c ^ 2 * ((1 - 2 * b) * h) by ring]
  simp only [hQ, hP]

/-- Unit-covariance generic HMC splitting theorem ($D_\alpha = D_\beta = I_d$, $h = h_b$): for
`bMin < b ≤ 1 / 4`, `nsp2sMulti 1 1 b (stepSizeHb b)` reduces to
`nsp2sTildeMulti 1 b (stepSizeHb b)`, its linear matrix `M` is symplectic (`det M = 1`) and
momentum-flip reversible, all `n`-step iterates preserve `multivariateHamiltonian 1 1`, strict
stability `nsp2sP b (stepSizeHb b) ^ 2 - 1 < 0` holds for `b < 1 / 4`, and `M = -1` at
`b = 1 / 4`. -/
theorem thm_multi_generic_unit {b : ℝ} (hb_lo : bMin < b) (hb_hi : b ≤ 1 / 4) :
    let u : Fin d → ℝ := fun _ ↦ 1
    let h_b := stepSizeHb b
    let M := multiLinearMap (fun _ ↦ nsp2sP b h_b) (fun _ ↦ nsp2sQ b h_b 1)
      (fun _ ↦ nsp2sE b h_b 1) u
    nsp2sMulti u u b h_b = nsp2sTildeMulti u b h_b ∧
      M ∈ Matrix.symplecticGroup (Fin d) ℝ ∧
      M.det = 1 ∧
      M * momentumFlipMulti d * M = momentumFlipMulti d ∧
      (∀ (n : ℕ) (q p : Fin d → ℝ),
        let yn := (nsp2sMulti u u b h_b)^[n] (q, p)
        multivariateHamiltonian u u yn.1 yn.2 = multivariateHamiltonian u u q p) ∧
      (b < 1 / 4 → nsp2sP b h_b ^ 2 - 1 < 0) ∧
      (b = 1 / 4 → M = -1) := by
  intro u h_b M
  have hu : ∀ j : Fin d, u j ≠ 0 := fun _ ↦ one_ne_zero
  have hσ : sigmaVec u u = u := by funext j; simp [u]
  have hmain := thm_multi_nsp2sTilde hu hu hb_lo hb_hi
  dsimp only at hmain
  rw [hσ] at hmain
  have hred : nsp2sMulti u u b h_b = nsp2sTildeMulti u b h_b :=
    nsp2sMulti_unit_eq_nsp2sTildeMulti b h_b
  refine ⟨hred, hmain.1, hmain.2.1, hmain.2.2.1, ?_, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩
  intro n q p
  rw [hred]
  exact hmain.2.2.2.1 n q p

/-- Isotropic-covariance generic HMC splitting theorem ($D_\alpha = D_\beta = c^2 I_d$, $c \ne 0$,
$h = c^2 h_b$): for `bMin < b ≤ 1 / 4`, `nsp2sMulti` with step size `c ^ 2 * stepSizeHb b`
is symplectic, momentum-flip reversible, preserves `multivariateHamiltonian (fun _ ↦ c) (fun _ ↦ c)`
for all `n` steps, and is strictly stable for `b < 1 / 4`. -/
theorem thm_multi_generic_isotropic {c b : ℝ} (hc : c ≠ 0)
    (hb_lo : bMin < b) (hb_hi : b ≤ 1 / 4) :
    let vc : Fin d → ℝ := fun _ ↦ c
    let u : Fin d → ℝ := fun _ ↦ 1
    let h_b := stepSizeHb b
    let M := multiLinearMap (fun _ ↦ nsp2sP b h_b) (fun _ ↦ nsp2sQ b h_b 1)
      (fun _ ↦ nsp2sE b h_b 1) u
    nsp2sMulti vc vc b (c ^ 2 * h_b) = nsp2sTildeMulti u b h_b ∧
      M ∈ Matrix.symplecticGroup (Fin d) ℝ ∧
      M.det = 1 ∧
      M * momentumFlipMulti d * M = momentumFlipMulti d ∧
      (∀ (n : ℕ) (q p : Fin d → ℝ),
        let yn := (nsp2sMulti vc vc b (c ^ 2 * h_b))^[n] (q, p)
        multivariateHamiltonian vc vc yn.1 yn.2 = multivariateHamiltonian vc vc q p) ∧
      (b < 1 / 4 → nsp2sP b h_b ^ 2 - 1 < 0) ∧
      (b = 1 / 4 → M = -1) := by
  intro vc u h_b M
  have hvc : ∀ j : Fin d, vc j ≠ 0 := fun _ ↦ hc
  have hσ : sigmaVec vc vc = u := by funext j; simp [vc, u, div_self hc]
  have hmain := thm_multi_nsp2sTilde hvc hvc hb_lo hb_hi
  dsimp only at hmain
  rw [hσ] at hmain
  have hred : nsp2sMulti vc vc b (c ^ 2 * h_b) = nsp2sTildeMulti u b h_b :=
    nsp2sMulti_const_eq_nsp2sTildeMulti hc b h_b
  refine ⟨hred, hmain.1, hmain.2.1, hmain.2.2.1, ?_, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩
  intro n q p
  rw [hred]
  exact hmain.2.2.2.1 n q p

private lemma bMin_lt_one_fifth : bMin < 1 / 5 := by
  rw [bMin_def]
  have hlt : (11 / 5 : ℝ) < Real.sqrt 5 := by
    calc (11 / 5 : ℝ) = Real.sqrt ((11 / 5 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Counterexample showing that when $D_\beta = 4 I_1 \ne I_1$ ($\alpha = \beta = 2$, $d = 1$) and
$b = 1 / 5 \in (b_{\min}, b_{\max}]$, the unscaled step size $h = h_b$ does not preserve
`multivariateHamiltonian (fun _ ↦ 2) (fun _ ↦ 2)`. -/
theorem thm_multi_generic_new_counterexample :
    bMin < (1 / 5 : ℝ) ∧ (1 / 5 : ℝ) ≤ bMax ∧
      let v2 : Fin 1 → ℝ := fun _ ↦ 2
      let q0 : Fin 1 → ℝ := fun _ ↦ 1
      let p0 : Fin 1 → ℝ := fun _ ↦ 0
      let y1 := nsp2sMulti v2 v2 (1 / 5) (stepSizeHb (1 / 5)) (q0, p0)
      multivariateHamiltonian v2 v2 y1.1 y1.2 ≠ multivariateHamiltonian v2 v2 q0 p0 := by
  refine ⟨bMin_lt_one_fifth, by rw [bMax_def]; norm_num, ?_⟩
  intro v2 q0 p0 y1
  have hsq : stepSizeHb (1 / 5) ^ 2 = 5 / 3 := by
    rw [stepSizeHb_sq bMin_lt_one_fifth (by norm_num)]
    norm_num
  set h := stepSizeHb (1 / 5)
  have hy1_1 : y1.1 0 = 1 - (1 / 32) * h ^ 2 + (3 / 25600) * (h ^ 2) ^ 2 := by
    simp only [y1, h, v2, q0, p0, nsp2sMulti_def, Function.comp_apply, phiQMulti_fst,
      phiQMulti_snd, phiPMulti_fst, phiPMulti_snd]
    ring
  have hy1_2 : y1.2 0 = h * (-(1 / 4) + (1 / 400) * h ^ 2 - (3 / 512000) * (h ^ 2) ^ 2) := by
    simp only [y1, h, v2, q0, p0, nsp2sMulti_def, Function.comp_apply, phiQMulti_fst,
      phiQMulti_snd, phiPMulti_fst, phiPMulti_snd]
    ring
  have hp_sq : y1.2 0 ^ 2 =
      h ^ 2 * (-(1 / 4) + (1 / 400) * h ^ 2 - (3 / 512000) * (h ^ 2) ^ 2) ^ 2 := by
    rw [hy1_2]; ring
  rw [multivariateHamiltonian_apply, multivariateHamiltonian_apply, Fin.sum_univ_one,
    Fin.sum_univ_one, hy1_1, hp_sq, hsq]
  simp only [v2, q0, p0]
  norm_num

end GenericStepSize

/-! ### 3. Parameter Choices and Adaptive Algorithm 3 (Section 5.1) -/

section ParameterSelection

private lemma lt_sqrt_of_sq_lt {q x : ℝ} (hq : 0 ≤ q) (h : q ^ 2 < x) : q < Real.sqrt x :=
  (Real.sqrt_sq hq).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg q) h)

private lemma sqrt_lt_of_lt_sq {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (h : x < q ^ 2) :
    Real.sqrt x < q :=
  (Real.sqrt_lt_sqrt hx h).trans_eq (Real.sqrt_sq hq)

/-- The stable energy-preserving interval $(b_{\min}, b_{\max}]$ is nonempty (`bMin < bMax`). -/
theorem bMin_lt_bMax : bMin < bMax := by
  rw [bMin_def, bMax_def]
  linarith [lt_sqrt_of_sq_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ^ 2 < 5)]

/-- Tight rational enclosure `0.1909 < bMin ∧ bMin < 0.1910`. -/
theorem bMin_bounds : (1909 / 10000 : ℝ) < bMin ∧ bMin < 1910 / 10000 := by
  rw [bMin_def]
  have hhi : Real.sqrt 5 < 3 - 4 * (1909 / 10000 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hlo : 3 - 4 * (1910 / 10000 : ℝ) < Real.sqrt 5 :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Exact maximum step size `stepSizeHb bMax = Real.sqrt 8`. -/
theorem stepSizeHb_bMax : stepSizeHb bMax = Real.sqrt 8 := by
  rw [bMax_def, stepSizeHb_def]
  congr 1; norm_num

/-- Numerical enclosure `2.828 < stepSizeHb bMax ∧ stepSizeHb bMax < 2.829` (`= Real.sqrt 8`). -/
theorem stepSizeHb_bMax_bounds :
    (2828 / 1000 : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < 2829 / 1000 ∧
      (2828 / 1000 : ℝ) < stepSizeHb bMax ∧ stepSizeHb bMax < 2829 / 1000 := by
  have hlo : (2828 / 1000 : ℝ) < Real.sqrt 8 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 8 < 2829 / 1000 :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  rw [stepSizeHb_bMax]
  exact ⟨hlo, hhi, hlo, hhi⟩

/-- For every `b ∈ (bMin, bMax]`, `stepSizeHb b ≤ Real.sqrt 8 < 3`, justifying the path-length
bound `T^* ≥ 3` for `N ≥ 1`. -/
theorem stepSizeHb_le_sqrt_eight_lt_three {b : ℝ} (hb_lo : bMin < b) (hb_hi : b ≤ bMax) :
    stepSizeHb b ≤ Real.sqrt 8 ∧ Real.sqrt 8 < 3 := by
  have hlt3 : Real.sqrt 8 < 3 := lt_trans stepSizeHb_bMax_bounds.2.1 (by norm_num)
  rw [bMax_def] at hb_hi
  rcases lt_or_eq_of_le hb_hi with hlt | rfl
  · have hstab := (thm_Th2_strict_stability hb_lo hlt).1
    have hle1 : stepSizeHb b ≤ Real.sqrt (2 / (1 / 2 - b)) :=
      le_of_lt (lt_of_lt_of_le hstab (min_le_right _ _))
    have hle2 : Real.sqrt (2 / (1 / 2 - b)) ≤ Real.sqrt 8 := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 / 2 - b)]
      linarith
    exact ⟨hle1.trans hle2, hlt3⟩
  · rw [← bMax_def, stepSizeHb_bMax]
    exact ⟨le_rfl, hlt3⟩

/-- Blanes–Casas–Sanz-Serna splitting parameter $b_{\mathrm{BCS}} = (3 - \sqrt{3}) / 6$. -/
noncomputable def bBCS : ℝ := (3 - Real.sqrt 3) / 6
lemma bBCS_def : bBCS = (3 - Real.sqrt 3) / 6 := rfl

/-- `bBCS` lies strictly inside the open energy-preserving interval `(bMin, bMax)`. -/
theorem bBCS_mem_interval : bMin < bBCS ∧ bBCS < bMax := by
  rw [bMin_def, bBCS_def, bMax_def]
  have hs3_lt2 : Real.sqrt 3 < 2 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hsq : (3 + 2 * Real.sqrt 3) ^ 2 < (3 * Real.sqrt 5) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hlt_s5 : 3 + 2 * Real.sqrt 3 < 3 * Real.sqrt 5 := by
    have hs5_pos : 0 ≤ 3 * Real.sqrt 5 := by positivity
    nlinarith [sq_nonneg (3 + 2 * Real.sqrt 3 - 3 * Real.sqrt 5)]
  constructor <;> linarith

/-- Numerical enclosure `0.2113 < bBCS ∧ bBCS < 0.2114`. -/
theorem bBCS_bounds : (2113 / 10000 : ℝ) < bBCS ∧ bBCS < 2114 / 10000 := by
  rw [bBCS_def]
  have hhi : Real.sqrt 3 < 3 - 6 * (2113 / 10000 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hlo : 3 - 6 * (2114 / 10000 : ℝ) < Real.sqrt 3 :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Exact closed-form identity $h_{b_{\mathrm{BCS}}}^2 = 2 \sqrt{3}$. -/
theorem stepSizeHb_bBCS_sq : stepSizeHb bBCS ^ 2 = 2 * Real.sqrt 3 := by
  have hb_lo : bMin < bBCS := bBCS_mem_interval.1
  have hb_hi : bBCS < 1 / 2 := by
    have := bBCS_mem_interval.2; rw [bMax_def] at this; linarith
  rw [stepSizeHb_sq hb_lo hb_hi, bBCS_def]
  set s := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_lt3 : s < 3 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hden : ((3 - s) / 6) ^ 2 * (2 * ((3 - s) / 6) - 1) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 ?_) ?_ <;> linarith
  rw [div_eq_iff hden]
  linear_combination ((5 - 2 * s) / 18 + (s ^ 2 + 3) / 54) * hs2

/-- Numerical enclosure `1.861 < stepSizeHb bBCS ∧ stepSizeHb bBCS < 1.862`. -/
theorem stepSizeHb_bBCS_bounds : (1861 / 1000 : ℝ) < stepSizeHb bBCS ∧
    stepSizeHb bBCS < 1862 / 1000 := by
  have hb_lo : bMin < bBCS := bBCS_mem_interval.1
  have hb_hi : bBCS < 1 / 2 := by
    have := bBCS_mem_interval.2; rw [bMax_def] at this; linarith
  have hpos : 0 < stepSizeHb bBCS := stepSizeHb_pos hb_lo hb_hi
  have hs_lo : (1861 / 1000 : ℝ) ^ 2 / 2 < Real.sqrt 3 :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs_hi : Real.sqrt 3 < (1862 / 1000 : ℝ) ^ 2 / 2 :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hsq_lo : (1861 / 1000 : ℝ) ^ 2 < stepSizeHb bBCS ^ 2 := by
    rw [stepSizeHb_bBCS_sq]; linarith
  have hsq_hi : stepSizeHb bBCS ^ 2 < (1862 / 1000 : ℝ) ^ 2 := by
    rw [stepSizeHb_bBCS_sq]; linarith
  constructor <;> nlinarith

private def stabCubic (b : ℝ) : ℝ := (1 - 4 * b) ^ 2 - 4 * b ^ 3

private lemma stabCubic_strictAntiOn : StrictAntiOn stabCubic (Set.Icc 0 (1 / 4)) := by
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  simp only [stabCubic]
  have h1 : (1 - 4 * b) ^ 2 < (1 - 4 * a) ^ 2 := by nlinarith
  have h2 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.1 (by decide)
  linarith

private lemma nsp2sP_stepSizeHb_eq_stabCubic {b : ℝ} (hb_lo : bMin < b) (hb_hi : b < 1 / 2) :
    nsp2sP b (stepSizeHb b) = stabCubic b / (4 * b ^ 3) := by
  have hb0 : 0 < b := lt_trans (lt_trans (by norm_num) bMin_bounds.1) hb_lo
  have hadd := nsp2sP_stepSizeHb_add_one hb_lo hb_hi
  have hden : 4 * b ^ 3 ≠ 0 := ne_of_gt (by positivity)
  have hrew : nsp2sP b (stepSizeHb b) = (nsp2sP b (stepSizeHb b) + 1) - 1 := by ring
  rw [hrew, hadd]
  unfold stabCubic
  field_simp [hden]

/-- Existence of a root $b \in (0.2039, 0.2040)$ of $\mathrm{p}_{h_b} = 0$. -/
theorem exists_bStab :
    ∃ b : ℝ, (2039 / 10000 < b ∧ b < 2040 / 10000) ∧ nsp2sP b (stepSizeHb b) = 0 := by
  have hcont : ContinuousOn stabCubic (Set.Icc (2039 / 10000) (2040 / 10000)) := by
    unfold stabCubic; fun_prop
  have ha : 0 < stabCubic (2039 / 10000) := by unfold stabCubic; norm_num
  have hb : stabCubic (2040 / 10000) < 0 := by unfold stabCubic; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (stabCubic (2040 / 10000)) (stabCubic (2039 / 10000)) :=
    ⟨le_of_lt hb, le_of_lt ha⟩
  rcases intermediate_value_Icc' (by norm_num : (2039 / 10000 : ℝ) ≤ 2040 / 10000) hcont hmem with
    ⟨b, hb_icc, hb0⟩
  have hne_lo : b ≠ 2039 / 10000 := fun h ↦ by subst h; linarith
  have hne_hi : b ≠ 2040 / 10000 := fun h ↦ by subst h; linarith
  have hb_int : 2039 / 10000 < b ∧ b < 2040 / 10000 :=
    ⟨lt_of_le_of_ne hb_icc.1 hne_lo.symm, lt_of_le_of_ne hb_icc.2 hne_hi⟩
  have hb_lo : bMin < b := lt_trans bMin_bounds.2 (by linarith [hb_int.1])
  have hb_hi : b < 1 / 2 := by linarith [hb_int.2]
  refine ⟨b, hb_int, ?_⟩
  rw [nsp2sP_stepSizeHb_eq_stabCubic hb_lo hb_hi, hb0, zero_div]

/-- Optimal stability parameter $b_{\mathrm{stab}} \in (b_{\min}, b_{\max})$ satisfying
$\mathrm{p}_{h_b} = 0$. -/
noncomputable def bStab : ℝ := Classical.choose exists_bStab

/-- `bStab` satisfies `0.2039 < bStab < 0.2040` and `nsp2sP bStab (stepSizeHb bStab) = 0`. -/
theorem bStab_spec :
    (2039 / 10000 < bStab ∧ bStab < 2040 / 10000) ∧
      nsp2sP bStab (stepSizeHb bStab) = 0 :=
  Classical.choose_spec exists_bStab

/-- `bStab` lies strictly inside `(bMin, bMax)` and `(0.203, 0.205)`. -/
theorem bStab_mem_interval :
    bMin < bStab ∧ bStab < bMax ∧ (203 / 1000 : ℝ) < bStab ∧ bStab < 205 / 1000 := by
  have h := bStab_spec.1
  have hb_lo : bMin < bStab := lt_trans bMin_bounds.2 (by linarith)
  have hb_hi : bStab < bMax := by rw [bMax_def]; linarith
  exact ⟨hb_lo, hb_hi, by linarith, by linarith⟩

/-- Uniqueness of `bStab`: it is the unique root of `nsp2sP b (stepSizeHb b) = 0` in
`(bMin, bMax]`. -/
theorem bStab_unique {b : ℝ} (hb_lo : bMin < b) (hb_hi : b ≤ bMax)
    (hroot : nsp2sP b (stepSizeHb b) = 0) : b = bStab := by
  have hb_half : b < 1 / 2 := by rw [bMax_def] at hb_hi; linarith
  have hb0 : 0 < b := lt_trans (lt_trans (by norm_num) bMin_bounds.1) hb_lo
  rw [nsp2sP_stepSizeHb_eq_stabCubic hb_lo hb_half, div_eq_zero_iff] at hroot
  have hden : 4 * b ^ 3 ≠ 0 := ne_of_gt (by positivity)
  have hcub : stabCubic b = 0 := hroot.resolve_right hden
  have hs := bStab_spec
  have hs_lo : bMin < bStab := bStab_mem_interval.1
  have hs_half : bStab < 1 / 2 := by linarith [hs.1.2]
  have hs_pos : 0 < bStab := by linarith [hs.1.1]
  have hs_den : 4 * bStab ^ 3 ≠ 0 := ne_of_gt (by positivity)
  have hs_eq := hs.2
  rw [nsp2sP_stepSizeHb_eq_stabCubic hs_lo hs_half, div_eq_zero_iff] at hs_eq
  have hstab_cub : stabCubic bStab = 0 := hs_eq.resolve_right hs_den
  have hmem1 : b ∈ Set.Icc 0 (1 / 4) := ⟨le_of_lt hb0, by rwa [bMax_def] at hb_hi⟩
  have hmem2 : bStab ∈ Set.Icc 0 (1 / 4) := ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  rcases lt_trichotomy b bStab with hlt | heq | hgt
  · have := stabCubic_strictAntiOn hmem1 hmem2 hlt; linarith
  · exact heq
  · have := stabCubic_strictAntiOn hmem2 hmem1 hgt; linarith

/-- At the printed decimal `b = 0.2008`, `nsp2sP (2008 / 10000) (stepSizeHb (2008 / 10000))` is
strictly greater than `19 / 100` (hence nonzero). -/
theorem nsp2sP_paper_2008_ne_zero :
    (19 / 100 : ℝ) < nsp2sP (2008 / 10000) (stepSizeHb (2008 / 10000)) ∧
      nsp2sP (2008 / 10000) (stepSizeHb (2008 / 10000)) ≠ 0 := by
  have hb_lo : bMin < 2008 / 10000 := lt_trans bMin_bounds.2 (by norm_num)
  have hgt : (19 / 100 : ℝ) < nsp2sP (2008 / 10000) (stepSizeHb (2008 / 10000)) := by
    rw [nsp2sP_stepSizeHb_eq_stabCubic hb_lo (by norm_num)]
    unfold stabCubic; norm_num
  exact ⟨hgt, ne_of_gt (lt_trans (by norm_num) hgt)⟩

/-- First third-order error coefficient $k_{3,1}(b) = (12 b^2 - 12 b + 2) / 24$. -/
noncomputable def k31 (b : ℝ) : ℝ := (12 * b ^ 2 - 12 * b + 2) / 24
lemma k31_def (b : ℝ) : k31 b = (12 * b ^ 2 - 12 * b + 2) / 24 := rfl
@[simp, grind =] lemma k31_apply (b : ℝ) : k31 b = (12 * b ^ 2 - 12 * b + 2) / 24 := rfl

/-- Second third-order error coefficient $k_{3,2}(b) = (-6 b + 1) / 24$. -/
noncomputable def k32 (b : ℝ) : ℝ := (-6 * b + 1) / 24
lemma k32_def (b : ℝ) : k32 b = (-6 * b + 1) / 24 := rfl
@[simp, grind =] lemma k32_apply (b : ℝ) : k32 b = (-6 * b + 1) / 24 := rfl

/-- McLachlan leading-error objective $k_{3,1}(b)^2 + k_{3,2}(b)^2$. -/
noncomputable def leadingErrorObj (b : ℝ) : ℝ := k31 b ^ 2 + k32 b ^ 2
lemma leadingErrorObj_def (b : ℝ) : leadingErrorObj b = k31 b ^ 2 + k32 b ^ 2 := rfl
@[simp, grind =] lemma leadingErrorObj_apply (b : ℝ) :
    leadingErrorObj b = k31 b ^ 2 + k32 b ^ 2 := rfl

/-- Exact derivative of `leadingErrorObj`:
$\frac{d}{db}(k_{3,1}(b)^2 + k_{3,2}(b)^2) = (48 b^3 - 72 b^2 + 38 b - 5) / 48$. -/
theorem hasDerivAt_leadingErrorObj (b : ℝ) :
    HasDerivAt leadingErrorObj ((48 * b ^ 3 - 72 * b ^ 2 + 38 * b - 5) / 48) b := by
  have hk1 : HasDerivAt k31 ((12 * (2 * b ^ 1) - 12 * 1) / 24) b := by
    rw [show k31 = fun x : ℝ ↦ (12 * x ^ 2 - 12 * x + 2) / 24 from rfl]
    exact ((((hasDerivAt_pow 2 b).const_mul 12).sub
      ((hasDerivAt_id' b).const_mul 12)).add_const 2).div_const 24
  have hk2 : HasDerivAt k32 ((-6 * 1) / 24) b := by
    rw [show k32 = fun x : ℝ ↦ (-6 * x + 1) / 24 from rfl]
    exact (((hasDerivAt_id' b).const_mul (-6 : ℝ)).add_const 1).div_const 24
  have hsum := (hk1.pow 2).add (hk2.pow 2)
  change HasDerivAt leadingErrorObj _ b at hsum
  exact hsum.congr_deriv (by simp only [Nat.cast_ofNat, pow_one, k31_apply, k32_apply]; ring)

private def mlCubic (b : ℝ) : ℝ := 48 * b ^ 3 - 72 * b ^ 2 + 38 * b - 5

private lemma mlCubic_sub (a b : ℝ) :
    mlCubic b - mlCubic a = (b - a) * (36 * (a + b - 1) ^ 2 + 12 * (b - a) ^ 2 + 2) := by
  unfold mlCubic; ring

/-- Existence of a real root $b \in (0.1931, 0.1932)$ of the McLachlan stationarity polynomial
$48 b^3 - 72 b^2 + 38 b - 5 = 0$. -/
theorem exists_bML :
    ∃ b : ℝ, (1931 / 10000 < b ∧ b < 1932 / 10000) ∧
      48 * b ^ 3 - 72 * b ^ 2 + 38 * b - 5 = 0 := by
  have hcont : ContinuousOn mlCubic (Set.Icc (1931 / 10000) (1932 / 10000)) := by
    unfold mlCubic; fun_prop
  have ha : mlCubic (1931 / 10000) < 0 := by unfold mlCubic; norm_num
  have hb : 0 < mlCubic (1932 / 10000) := by unfold mlCubic; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (mlCubic (1931 / 10000)) (mlCubic (1932 / 10000)) :=
    ⟨le_of_lt ha, le_of_lt hb⟩
  rcases intermediate_value_Icc (by norm_num : (1931 / 10000 : ℝ) ≤ 1932 / 10000) hcont hmem with
    ⟨b, hb_icc, hb0⟩
  have hne_lo : b ≠ 1931 / 10000 := fun h ↦ by subst h; linarith
  have hne_hi : b ≠ 1932 / 10000 := fun h ↦ by subst h; linarith
  exact ⟨b, ⟨lt_of_le_of_ne hb_icc.1 hne_lo.symm, lt_of_le_of_ne hb_icc.2 hne_hi⟩, hb0⟩

/-- McLachlan optimal splitting parameter $b_{\mathrm{ML}}$, the unique real root of
$48 b^3 - 72 b^2 + 38 b - 5 = 0$ and unique global minimizer of `leadingErrorObj`. -/
noncomputable def bML : ℝ := Classical.choose exists_bML

/-- `bML` satisfies `0.1931 < bML < 0.1932` and
`48 * bML ^ 3 - 72 * bML ^ 2 + 38 * bML - 5 = 0`. -/
theorem bML_spec :
    (1931 / 10000 < bML ∧ bML < 1932 / 10000) ∧
      48 * bML ^ 3 - 72 * bML ^ 2 + 38 * bML - 5 = 0 :=
  Classical.choose_spec exists_bML

/-- Numerical enclosure `0.193 < bML ∧ bML < 0.194`. -/
theorem bML_bounds : (193 / 1000 : ℝ) < bML ∧ bML < 194 / 1000 := by
  have h := bML_spec.1; constructor <;> linarith

/-- `bML` lies strictly inside `(bMin, bMax)`. -/
theorem bML_mem_interval : bMin < bML ∧ bML < bMax := by
  have h := bML_spec.1
  refine ⟨lt_trans bMin_bounds.2 (by linarith), ?_⟩
  rw [bMax_def]; linarith

/-- `bML` is the unique real root of `48 * b ^ 3 - 72 * b ^ 2 + 38 * b - 5 = 0` on all of `ℝ`. -/
theorem bML_unique {b : ℝ} (hroot : 48 * b ^ 3 - 72 * b ^ 2 + 38 * b - 5 = 0) : b = bML := by
  have hdiff := mlCubic_sub bML b
  have hb : mlCubic b = 0 := hroot
  have hml : mlCubic bML = 0 := bML_spec.2
  rw [hb, hml, sub_self] at hdiff
  have hpos : 0 < 36 * (bML + b - 1) ^ 2 + 12 * (b - bML) ^ 2 + 2 := by positivity
  have hsub : b - bML = 0 := by nlinarith
  linarith

/-- `bML` strictly minimizes `leadingErrorObj` over all `b ≠ bML` in `ℝ`. -/
theorem leadingErrorObj_bML_lt {b : ℝ} (hb : b ≠ bML) :
    leadingErrorObj bML < leadingErrorObj b := by
  have hident : 576 * (leadingErrorObj b - leadingErrorObj bML) =
      12 * (48 * bML ^ 3 - 72 * bML ^ 2 + 38 * bML - 5) * (b - bML) +
        (b - bML) ^ 2 * (144 * (b + bML - 1) ^ 2 + 72 * (2 * bML - 1) ^ 2 + 12) := by
    simp only [leadingErrorObj_apply, k31_apply, k32_apply]; ring
  rw [bML_spec.2, mul_zero, zero_mul, zero_add] at hident
  have hsq : 0 < (b - bML) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hb)
  have hpos : 0 < 144 * (b + bML - 1) ^ 2 + 72 * (2 * bML - 1) ^ 2 + 12 := by positivity
  nlinarith

/-- Global optimality bound `leadingErrorObj bML ≤ leadingErrorObj b` for all `b : ℝ`. -/
theorem leadingErrorObj_bML_le (b : ℝ) : leadingErrorObj bML ≤ leadingErrorObj b := by
  by_cases hb : b = bML
  · subst hb; exact le_rfl
  · exact le_of_lt (leadingErrorObj_bML_lt hb)

/-- Single-step update of the adaptive offset `factor` in Algorithm 3: preserved upon proposal
acceptance (`true`) and scaled by `red` upon rejection (`false`). -/
def adaptiveFactorStep (red factor : ℝ) (accepted : Bool) : ℝ :=
  if accepted then factor else red * factor

lemma adaptiveFactorStep_def (red factor : ℝ) (accepted : Bool) :
    adaptiveFactorStep red factor accepted = if accepted then factor else red * factor := rfl

@[simp, grind =] lemma adaptiveFactorStep_true (red factor : ℝ) :
    adaptiveFactorStep red factor true = factor := rfl

@[simp, grind =] lemma adaptiveFactorStep_false (red factor : ℝ) :
    adaptiveFactorStep red factor false = red * factor := rfl

/-- Iterated adaptive `factor` trajectory driven by an acceptance sequence `acc : ℕ → Bool`. -/
def adaptiveFactorSeq (red factor₀ : ℝ) (acc : ℕ → Bool) : ℕ → ℝ
  | 0 => factor₀
  | k + 1 => adaptiveFactorStep red (adaptiveFactorSeq red factor₀ acc k) (acc k)

@[simp, grind =] lemma adaptiveFactorSeq_zero (red factor₀ : ℝ) (acc : ℕ → Bool) :
    adaptiveFactorSeq red factor₀ acc 0 = factor₀ := rfl

@[simp, grind =] lemma adaptiveFactorSeq_succ (red factor₀ : ℝ) (acc : ℕ → Bool) (k : ℕ) :
    adaptiveFactorSeq red factor₀ acc (k + 1) =
      adaptiveFactorStep red (adaptiveFactorSeq red factor₀ acc k) (acc k) := rfl

/-- Adaptive parameter $b = b_{\min} + \mathrm{factor}$. -/
noncomputable def adaptiveParamB (factor : ℝ) : ℝ := bMin + factor

lemma adaptiveParamB_def (factor : ℝ) : adaptiveParamB factor = bMin + factor := rfl
@[simp, grind =] lemma adaptiveParamB_apply (factor : ℝ) :
    adaptiveParamB factor = bMin + factor := rfl

/-- Cumulative number of rejected proposals among the first `k` iterations. -/
def rejectionCount (acc : ℕ → Bool) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i ↦ acc i = false).card

lemma rejectionCount_def (acc : ℕ → Bool) (k : ℕ) :
    rejectionCount acc k = ((Finset.range k).filter fun i ↦ acc i = false).card := rfl

@[simp, grind =] lemma rejectionCount_zero (acc : ℕ → Bool) : rejectionCount acc 0 = 0 := rfl

/-- Exact closed-form formula `adaptiveFactorSeq red factor₀ acc k = red ^ rejectionCount acc k *
factor₀`. -/
theorem adaptiveFactorSeq_eq_pow_rejectionCount (red factor₀ : ℝ) (acc : ℕ → Bool) (k : ℕ) :
    adaptiveFactorSeq red factor₀ acc k = red ^ rejectionCount acc k * factor₀ := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [adaptiveFactorSeq_succ, ih, rejectionCount_def acc (n + 1), Finset.range_add_one,
      Finset.filter_insert]
    cases hacc : acc n
    · have hn : n ∉ (Finset.range n).filter (fun i ↦ acc i = false) := fun hm ↦
        lt_irrefl n (Finset.mem_range.mp (Finset.mem_of_mem_filter n hm))
      simp only [↓reduceIte, adaptiveFactorStep_false, Finset.card_insert_of_notMem hn, pow_succ']
      rw [← rejectionCount_def]; ring
    · simp only [Bool.true_eq_false, ↓reduceIte, adaptiveFactorStep_true]
      rw [← rejectionCount_def]

/-- Invariants of the adaptive `b` update in Algorithm 3 for `0 < red < 1` and
`0 < factor₀ ≤ bMax - bMin`:
1. `bMin < adaptiveParamB (factor k) ≤ bMax` for every iteration `k`,
2. `factor (k + 1) ≤ factor k`, with strict decrease of `adaptiveParamB` on every rejection,
3. if at least `m` rejections have occurred by step `k`, `factor k ≤ red ^ m * factor₀`. -/
theorem adaptive_b_invariant {red factor₀ : ℝ} (hred0 : 0 < red) (hred1 : red < 1)
    (hf0 : 0 < factor₀) (hf_hi : factor₀ ≤ bMax - bMin) (acc : ℕ → Bool) :
    let factor := adaptiveFactorSeq red factor₀ acc
    (∀ k : ℕ, bMin < adaptiveParamB (factor k) ∧ adaptiveParamB (factor k) ≤ bMax) ∧
      (∀ k : ℕ, factor (k + 1) ≤ factor k) ∧
      (∀ k : ℕ, acc k = false →
        adaptiveParamB (factor (k + 1)) < adaptiveParamB (factor k)) ∧
      (∀ (k m : ℕ), m ≤ rejectionCount acc k → factor k ≤ red ^ m * factor₀) := by
  intro factor
  have hf_pos : ∀ k : ℕ, 0 < factor k := fun k ↦ by
    dsimp only [factor]; rw [adaptiveFactorSeq_eq_pow_rejectionCount]
    exact mul_pos (pow_pos hred0 _) hf0
  have hf_le0 : ∀ k : ℕ, factor k ≤ factor₀ := fun k ↦ by
    dsimp only [factor]; rw [adaptiveFactorSeq_eq_pow_rejectionCount]
    exact mul_le_of_le_one_left (le_of_lt hf0) (pow_le_one₀ (le_of_lt hred0) (le_of_lt hred1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    simp only [adaptiveParamB_apply]
    exact ⟨by linarith [hf_pos k], by linarith [hf_le0 k]⟩
  · intro k
    dsimp only [factor]
    rw [adaptiveFactorSeq_succ]
    cases acc k
    · simp only [adaptiveFactorStep_false]
      nlinarith [hf_pos k]
    · simp only [adaptiveFactorStep_true]; exact le_rfl
  · intro k hk
    simp only [adaptiveParamB_apply, factor, adaptiveFactorSeq_succ, hk, adaptiveFactorStep_false]
    nlinarith [hf_pos k]
  · intro k m hm
    dsimp only [factor]
    rw [adaptiveFactorSeq_eq_pow_rejectionCount]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (le_of_lt hred0) (le_of_lt hred1) hm)
      (le_of_lt hf0)

/-- When rejections occur infinitely often (`Tendsto (rejectionCount acc) atTop atTop`) with
`0 ≤ red < 1`, the adaptive factor converges to `0` and `adaptiveParamB` converges to `bMin`. -/
theorem tendsto_adaptiveParamB_of_rejections {red factor₀ : ℝ} (hred0 : 0 ≤ red) (hred1 : red < 1)
    {acc : ℕ → Bool} (hrej : Filter.Tendsto (rejectionCount acc) Filter.atTop Filter.atTop) :
    Filter.Tendsto (adaptiveFactorSeq red factor₀ acc) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ adaptiveParamB (adaptiveFactorSeq red factor₀ acc k))
        Filter.atTop (nhds bMin) := by
  have hpow : Filter.Tendsto (fun k ↦ red ^ rejectionCount acc k) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hred0 hred1).comp hrej
  have hfac : Filter.Tendsto (adaptiveFactorSeq red factor₀ acc) Filter.atTop (nhds 0) := by
    have hmul := hpow.mul_const factor₀
    rw [zero_mul] at hmul
    refine hmul.congr fun k ↦ ?_
    exact (adaptiveFactorSeq_eq_pow_rejectionCount red factor₀ acc k).symm
  have hb : Filter.Tendsto (fun k ↦ adaptiveParamB (adaptiveFactorSeq red factor₀ acc k))
      Filter.atTop (nhds bMin) := by
    have hadd := (tendsto_const_nhds (x := bMin)).add hfac
    rw [add_zero] at hadd
    exact hadd
  exact ⟨hfac, hb⟩

end ParameterSelection

/-! ### 4. Bivariate Gaussian $S_{95}$ Diagonalization (Section 6.1) -/

section BivariateGaussian95

private lemma matrix_fin2_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  revert i j
  rw [Fin.forall_fin_two]
  exact ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩

/-- Correlated bivariate Gaussian covariance matrix
$S_{95} = \begin{pmatrix} 1 & 0.95 \\ 0.95 & 1 \end{pmatrix}$. -/
noncomputable def bivCov95 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else (19 / 20 : ℝ)

lemma bivCov95_def :
    bivCov95 = Matrix.of fun i j ↦ if i = j then 1 else (19 / 20 : ℝ) := rfl

@[simp, grind =] lemma bivCov95_00 : bivCov95 0 0 = 1 := rfl
@[simp, grind =] lemma bivCov95_01 : bivCov95 0 1 = 19 / 20 := rfl
@[simp, grind =] lemma bivCov95_10 : bivCov95 1 0 = 19 / 20 := rfl
@[simp, grind =] lemma bivCov95_11 : bivCov95 1 1 = 1 := rfl

/-- Orthogonal eigenvector matrix
$V = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$ diagonalizing $S_{95}$. -/
noncomputable def bivEigVec : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • Matrix.of fun (i j : Fin 2) ↦
    match i.1, j.1 with
    | 0, 0 => (1 : ℝ)
    | 0, 1 => -1
    | 1, 0 => 1
    | _, _ => 1

lemma bivEigVec_def :
    bivEigVec = (1 / Real.sqrt 2) • Matrix.of fun (i j : Fin 2) ↦
      match i.1, j.1 with
      | 0, 0 => (1 : ℝ)
      | 0, 1 => -1
      | 1, 0 => 1
      | _, _ => 1 := rfl

@[simp, grind =] lemma bivEigVec_00 : bivEigVec 0 0 = 1 / Real.sqrt 2 := by simp [bivEigVec_def]
@[simp, grind =] lemma bivEigVec_01 : bivEigVec 0 1 = -(1 / Real.sqrt 2) := by simp [bivEigVec_def]
@[simp, grind =] lemma bivEigVec_10 : bivEigVec 1 0 = 1 / Real.sqrt 2 := by simp [bivEigVec_def]
@[simp, grind =] lemma bivEigVec_11 : bivEigVec 1 1 = 1 / Real.sqrt 2 := by simp [bivEigVec_def]

/-- Diagonal eigenvalue matrix $D_\alpha = \mathrm{diag}(0.05, 1.95)$ of $S_{95}$. -/
noncomputable def bivDiag95 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 20, 39 / 20]

lemma bivDiag95_def : bivDiag95 = Matrix.diagonal ![1 / 20, 39 / 20] := rfl

@[simp, grind =] lemma bivDiag95_00 : bivDiag95 0 0 = 1 / 20 := rfl
@[simp, grind =] lemma bivDiag95_01 : bivDiag95 0 1 = 0 := rfl
@[simp, grind =] lemma bivDiag95_10 : bivDiag95 1 0 = 0 := rfl
@[simp, grind =] lemma bivDiag95_11 : bivDiag95 1 1 = 39 / 20 := rfl

/-- Standard-deviation vector $\alpha = (\sqrt{0.05}, \sqrt{1.95})$ of the diagonalized bivariate
Gaussian target. -/
noncomputable def bivAlpha95 : Fin 2 → ℝ := ![Real.sqrt (1 / 20), Real.sqrt (39 / 20)]

lemma bivAlpha95_def : bivAlpha95 = ![Real.sqrt (1 / 20), Real.sqrt (39 / 20)] := rfl

@[simp, grind =] lemma bivAlpha95_zero : bivAlpha95 0 = Real.sqrt (1 / 20) := rfl
@[simp, grind =] lemma bivAlpha95_one : bivAlpha95 1 = Real.sqrt (39 / 20) := rfl

/-- Unit momentum standard-deviation vector $\beta = (1, 1)$ in the bivariate Gaussian test. -/
def bivBetaUnit : Fin 2 → ℝ := ![1, 1]

lemma bivBetaUnit_def : bivBetaUnit = ![1, 1] := rfl

@[simp, grind =] lemma bivBetaUnit_apply (j : Fin 2) : bivBetaUnit j = 1 := by
  fin_cases j <;> rfl

/-- `diagSq bivAlpha95` coincides with `bivDiag95`. -/
theorem diagSq_bivAlpha95 : diagSq bivAlpha95 = bivDiag95 := by
  apply matrix_fin2_ext
  · simp only [diagSq_apply, ↓reduceIte, bivAlpha95_zero, bivDiag95_00]
    exact Real.sq_sqrt (by norm_num)
  · simp
  · simp
  · simp only [diagSq_apply, ↓reduceIte, bivAlpha95_one, bivDiag95_11]
    exact Real.sq_sqrt (by norm_num)

/-- Left orthogonality $V^T V = I_2$ of `bivEigVec`. -/
theorem bivEigVec_transpose_mul_self : bivEigVecᵀ * bivEigVec = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  apply matrix_fin2_ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      bivEigVec_00, bivEigVec_01, bivEigVec_10, bivEigVec_11, Matrix.one_apply,
      Fin.zero_ne_one, h10, ↓reduceIte]
  · field_simp [hne]; linarith
  · ring
  · ring
  · field_simp [hne]; linarith

/-- Right orthogonality $V V^T = I_2$ of `bivEigVec`. -/
theorem bivEigVec_mul_transpose_self : bivEigVec * bivEigVecᵀ = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  apply matrix_fin2_ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      bivEigVec_00, bivEigVec_01, bivEigVec_10, bivEigVec_11, Matrix.one_apply,
      Fin.zero_ne_one, h10, ↓reduceIte]
  · field_simp [hne]; linarith
  · ring
  · ring
  · field_simp [hne]; linarith

/-- `bivEigVec` is a proper rotation (`det bivEigVec = 1`). -/
theorem det_bivEigVec : bivEigVec.det = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [Matrix.det_fin_two]
  simp only [bivEigVec_00, bivEigVec_01, bivEigVec_10, bivEigVec_11]
  field_simp [hne]; linarith

/-- Spectral decomposition $V^T D_\alpha V = S_{95}$. -/
theorem bivEigVec_diag_bivCov95 : bivEigVecᵀ * bivDiag95 * bivEigVec = bivCov95 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  apply matrix_fin2_ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      bivEigVec_00, bivEigVec_01, bivEigVec_10, bivEigVec_11,
      bivDiag95_00, bivDiag95_01, bivDiag95_10, bivDiag95_11,
      bivCov95_00, bivCov95_01, bivCov95_10, bivCov95_11] <;>
    field_simp [hne] <;> linarith

/-- Explicit inverse of `bivDiag95`. -/
theorem bivDiag95_inv : bivDiag95⁻¹ = Matrix.diagonal ![20, 20 / 39] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [bivDiag95_def, Matrix.diagonal_mul_diagonal]
  apply matrix_fin2_ext <;> simp

/-- Spectral inverse identity $S_{95}^{-1} = V^T D_\alpha^{-1} V$. -/
theorem bivCov95_inv : bivCov95⁻¹ = bivEigVecᵀ * bivDiag95⁻¹ * bivEigVec := by
  refine Matrix.inv_eq_right_inv ?_
  have hd : bivDiag95 * bivDiag95⁻¹ = 1 := by
    rw [bivDiag95_inv, bivDiag95_def, Matrix.diagonal_mul_diagonal]
    apply matrix_fin2_ext <;> simp
  calc bivCov95 * (bivEigVecᵀ * bivDiag95⁻¹ * bivEigVec)
      = (bivEigVecᵀ * bivDiag95 * bivEigVec) * (bivEigVecᵀ * bivDiag95⁻¹ * bivEigVec) := by
          rw [bivEigVec_diag_bivCov95]
    _ = bivEigVecᵀ * (bivDiag95 * ((bivEigVec * bivEigVecᵀ) * (bivDiag95⁻¹ * bivEigVec))) := by
          simp only [Matrix.mul_assoc]
    _ = bivEigVecᵀ * ((bivDiag95 * bivDiag95⁻¹) * bivEigVec) := by
          rw [bivEigVec_mul_transpose_self, Matrix.one_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hd, Matrix.one_mul, bivEigVec_transpose_mul_self]

/-- Potential energy invariance under $\mathbf{Q} = V \mathbf{X}$:
$\frac{1}{2} \mathbf{X}^T S_{95}^{-1} \mathbf{X} = \frac{1}{2} (V \mathbf{X})^T D_\alpha^{-1}
(V \mathbf{X})$. -/
theorem bivCov95_potential_eq_diag (X : Fin 2 → ℝ) :
    (1 / 2) * dotProduct X (bivCov95⁻¹ *ᵥ X) =
      (1 / 2) * dotProduct (bivEigVec *ᵥ X) (bivDiag95⁻¹ *ᵥ (bivEigVec *ᵥ X)) := by
  rw [bivCov95_inv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Exact equivalence between the correlated bivariate Gaussian Hamiltonian on `(X, P)` and
`multivariateHamiltonian bivAlpha95 bivBetaUnit (bivEigVec *ᵥ X) P`. -/
theorem bivCov95_hamiltonian_eq_multivariateHamiltonian (X P : Fin 2 → ℝ) :
    (1 / 2) * dotProduct X (bivCov95⁻¹ *ᵥ X) + (1 / 2) * dotProduct P P =
      multivariateHamiltonian bivAlpha95 bivBetaUnit (bivEigVec *ᵥ X) P := by
  rw [bivCov95_potential_eq_diag, bivDiag95_inv]
  have hsq0 : Real.sqrt (1 / 20 : ℝ) ^ 2 = 1 / 20 := Real.sq_sqrt (by norm_num)
  have hsq1 : Real.sqrt (39 / 20 : ℝ) ^ 2 = 39 / 20 := Real.sq_sqrt (by norm_num)
  simp only [multivariateHamiltonian_apply, Fin.sum_univ_two, Matrix.mulVec_diagonal,
    dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    bivAlpha95_zero, bivAlpha95_one, bivBetaUnit_apply, hsq0, hsq1]
  ring

/-- For any `bMin < b ≤ 1 / 4`, evolving `Q₀ = bivEigVec *ᵥ X` and `P₀ = P` for `n` steps of
`nsp2sTildeMulti (sigmaVec bivAlpha95 bivBetaUnit) b (stepSizeHb b)` and mapping back via
`X_n = bivEigVecᵀ *ᵥ Q_n` preserves the correlated bivariate Gaussian Hamiltonian and yields
Metropolis acceptance probability `1`. -/
theorem bivCov95_nsp2sTilde_energy_preserving {b : ℝ} (hb_lo : bMin < b) (hb_hi : b ≤ 1 / 4)
    (n : ℕ) (X P : Fin 2 → ℝ) :
    let yn := (nsp2sTildeMulti (sigmaVec bivAlpha95 bivBetaUnit) b (stepSizeHb b))^[n]
      (bivEigVec *ᵥ X, P)
    let Xn := bivEigVecᵀ *ᵥ yn.1
    let Hcorr := fun x p : Fin 2 → ℝ ↦
      (1 / 2) * dotProduct x (bivCov95⁻¹ *ᵥ x) + (1 / 2) * dotProduct p p
    Hcorr Xn yn.2 = Hcorr X P ∧ metropolisAcceptProb (Hcorr X P) (Hcorr Xn yn.2) = 1 := by
  intro yn Xn Hcorr
  have hα : ∀ j : Fin 2, bivAlpha95 j ≠ 0 := by
    intro j; fin_cases j
    · exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    · exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hβ : ∀ j : Fin 2, bivBetaUnit j ≠ 0 := fun j ↦ by simp
  have hVXn : bivEigVec *ᵥ Xn = yn.1 := by
    dsimp only [Xn]
    rw [Matrix.mulVec_mulVec, bivEigVec_mul_transpose_self, Matrix.one_mulVec]
  have heq : Hcorr Xn yn.2 = Hcorr X P := by
    dsimp only [Hcorr]
    rw [bivCov95_hamiltonian_eq_multivariateHamiltonian,
      bivCov95_hamiltonian_eq_multivariateHamiltonian, hVXn]
    exact (thm_multi_nsp2sTilde hα hβ hb_lo hb_hi).2.2.2.1 n (bivEigVec *ᵥ X) P
  exact ⟨heq, (metropolisAcceptProb_eq_one_iff _ _).mpr (le_of_eq heq)⟩

end BivariateGaussian95

/-! ### 5. Perturbed Gaussian Framework and Log-Gaussian Cox Model (Sections 6.3–6.4) -/

section LogGaussianCox
variable {N : ℕ}

/-- Perturbed standard Gaussian potential $U(\mathbf{Q}) = \frac{1}{2} \mathbf{Q}^T \mathbf{Q} +
\varepsilon f(\mathbf{Q})$. -/
noncomputable def perturbedGaussianPotential (ε : ℝ) (f : (Fin N → ℝ) → ℝ) (Q : Fin N → ℝ) : ℝ :=
  (1 / 2) * dotProduct Q Q + ε * f Q

lemma perturbedGaussianPotential_def (ε : ℝ) (f : (Fin N → ℝ) → ℝ) (Q : Fin N → ℝ) :
    perturbedGaussianPotential ε f Q = (1 / 2) * dotProduct Q Q + ε * f Q := rfl

@[simp, grind =] lemma perturbedGaussianPotential_zero (f : (Fin N → ℝ) → ℝ) (Q : Fin N → ℝ) :
    perturbedGaussianPotential 0 f Q = (1 / 2) * dotProduct Q Q := by
  simp [perturbedGaussianPotential_def]

/-- Perturbed standard Gaussian Hamiltonian
$H(\mathbf{Q}, \mathbf{P}) = \frac{1}{2} \mathbf{P}^T \mathbf{P} +
\frac{1}{2} \mathbf{Q}^T \mathbf{Q} + \varepsilon f(\mathbf{Q})$. -/
noncomputable def perturbedGaussianHamiltonian (ε : ℝ) (f : (Fin N → ℝ) → ℝ)
    (Q P : Fin N → ℝ) : ℝ :=
  (1 / 2) * dotProduct P P + perturbedGaussianPotential ε f Q

lemma perturbedGaussianHamiltonian_def (ε : ℝ) (f : (Fin N → ℝ) → ℝ) (Q P : Fin N → ℝ) :
    perturbedGaussianHamiltonian ε f Q P =
      (1 / 2) * dotProduct P P + perturbedGaussianPotential ε f Q := rfl

/-- At `ε = 0`, `perturbedGaussianHamiltonian` reduces to `multivariateHamiltonian 1 1`. -/
@[simp, grind =] theorem perturbedGaussianHamiltonian_zero_eq (f : (Fin N → ℝ) → ℝ)
    (Q P : Fin N → ℝ) :
    perturbedGaussianHamiltonian 0 f Q P =
      multivariateHamiltonian (fun _ ↦ 1) (fun _ ↦ 1) Q P := by
  simp only [perturbedGaussianHamiltonian_def, perturbedGaussianPotential_zero,
    multivariateHamiltonian_apply, dotProduct, one_pow, div_one]
  have hQ : (∑ i : Fin N, Q i * Q i) = ∑ i : Fin N, Q i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hP : (∑ i : Fin N, P i * P i) = ∑ i : Fin N, P i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hQ, hP]; ring

/-- Continuous linear functional `δ ↦ dotProduct g δ` on `Fin N → ℝ` representing a Euclidean
gradient vector `g` in `HasFDerivAt`. -/
def dotProductCLM (g : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin N, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i

lemma dotProductCLM_def (g : Fin N → ℝ) :
    dotProductCLM g =
      ∑ i : Fin N, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i := rfl

@[simp, grind =] lemma dotProductCLM_apply (g δ : Fin N → ℝ) :
    dotProductCLM g δ = dotProduct g δ := by
  simp [dotProductCLM_def, dotProduct]

/-- Original Log-Gaussian Cox negative log-posterior potential
$U(\mathbf{Y}) = \frac{1}{2}(\mathbf{Y} - \mu \mathbf{1})^T S^{-1}(\mathbf{Y} - \mu \mathbf{1}) +
m \sum_i \exp(Y_i) - \mathbf{X}^T \mathbf{Y}$. -/
noncomputable def lgcPotentialOrig (Sinv : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ)
    (cellArea μ : ℝ) (Y : Fin N → ℝ) : ℝ :=
  (1 / 2) * dotProduct (Y - fun _ ↦ μ) (Sinv *ᵥ (Y - fun _ ↦ μ)) +
    cellArea * ∑ i : Fin N, Real.exp (Y i) - dotProduct X Y

lemma lgcPotentialOrig_def (Sinv : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ)
    (cellArea μ : ℝ) (Y : Fin N → ℝ) :
    lgcPotentialOrig Sinv X cellArea μ Y =
      (1 / 2) * dotProduct (Y - fun _ ↦ μ) (Sinv *ᵥ (Y - fun _ ↦ μ)) +
        cellArea * ∑ i : Fin N, Real.exp (Y i) - dotProduct X Y := rfl

@[simp, grind =] lemma lgcPotentialOrig_apply (Sinv : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ)
    (cellArea μ : ℝ) (Y : Fin N → ℝ) :
    lgcPotentialOrig Sinv X cellArea μ Y =
      (1 / 2) * dotProduct (Y - fun _ ↦ μ) (Sinv *ᵥ (Y - fun _ ↦ μ)) +
        cellArea * ∑ i : Fin N, Real.exp (Y i) - dotProduct X Y := rfl

/-- Non-Gaussian perturbation $f(\mathbf{Q}) = m \sum_i \exp((L^{-1}\mathbf{Q})_i + \mu) -
\mathbf{X}^T (L^{-1}\mathbf{Q} + \mu \mathbf{1})$ for the Log-Gaussian Cox model. -/
noncomputable def lgcPerturbation (L : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ)
    (cellArea μ : ℝ) (Q : Fin N → ℝ) : ℝ :=
  cellArea * ∑ i : Fin N, Real.exp ((L⁻¹ *ᵥ Q) i + μ) -
    dotProduct X (L⁻¹ *ᵥ Q + fun _ ↦ μ)

lemma lgcPerturbation_def (L : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ)
    (cellArea μ : ℝ) (Q : Fin N → ℝ) :
    lgcPerturbation L X cellArea μ Q =
      cellArea * ∑ i : Fin N, Real.exp ((L⁻¹ *ᵥ Q) i + μ) -
        dotProduct X (L⁻¹ *ᵥ Q + fun _ ↦ μ) := rfl

@[simp, grind =] lemma lgcPerturbation_apply (L : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ)
    (cellArea μ : ℝ) (Q : Fin N → ℝ) :
    lgcPerturbation L X cellArea μ Q =
      cellArea * ∑ i : Fin N, Real.exp ((L⁻¹ *ᵥ Q) i + μ) -
        dotProduct X (L⁻¹ *ᵥ Q + fun _ ↦ μ) := rfl

/-- Gradient vector $\nabla_{\mathbf{Q}} f(\mathbf{Q}) = L^{-T} (m \exp(L^{-1}\mathbf{Q} +
\mu \mathbf{1}) - \mathbf{X})$ of `lgcPerturbation`. -/
noncomputable def lgcPerturbationGrad (L : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ)
    (cellArea μ : ℝ) (Q : Fin N → ℝ) : Fin N → ℝ :=
  (L⁻¹)ᵀ *ᵥ (cellArea • (fun i ↦ Real.exp ((L⁻¹ *ᵥ Q) i + μ)) - X)

lemma lgcPerturbationGrad_def (L : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ)
    (cellArea μ : ℝ) (Q : Fin N → ℝ) :
    lgcPerturbationGrad L X cellArea μ Q =
      (L⁻¹)ᵀ *ᵥ (cellArea • (fun i ↦ Real.exp ((L⁻¹ *ᵥ Q) i + μ)) - X) := rfl

@[simp, grind =] lemma lgcPerturbationGrad_apply (L : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ)
    (cellArea μ : ℝ) (Q : Fin N → ℝ) :
    lgcPerturbationGrad L X cellArea μ Q =
      (L⁻¹)ᵀ *ᵥ (cellArea • (fun i ↦ Real.exp ((L⁻¹ *ᵥ Q) i + μ)) - X) := rfl

/-- Invertible affine change-of-variables equivalence $\mathbf{Q} = L(\mathbf{Y} - \mu \mathbf{1})
\iff \mathbf{Y} = L^{-1}\mathbf{Q} + \mu \mathbf{1}$ when `IsUnit L.det`. -/
theorem lgc_change_of_variables_iff {L : Matrix (Fin N) (Fin N) ℝ} (hL : IsUnit L.det)
    (μ : ℝ) (Y Q : Fin N → ℝ) :
    Q = L *ᵥ (Y - fun _ ↦ μ) ↔ Y = L⁻¹ *ᵥ Q + fun _ ↦ μ := by
  constructor
  · intro hQ
    rw [hQ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL, Matrix.one_mulVec, sub_add_cancel]
  · intro hY
    rw [hY, add_sub_cancel_right, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL,
      Matrix.one_mulVec]

/-- Cholesky reduction of the Log-Gaussian Cox potential: when `IsUnit L.det`, `Sinv = Lᵀ * L`,
and `Q = L *ᵥ (Y - fun _ ↦ μ)`, `lgcPotentialOrig` equals `(1 / 2) * dotProduct Q Q +
lgcPerturbation L X cellArea μ Q` (`perturbedGaussianPotential 1` of `lgcPerturbation`). -/
theorem lgcPotentialOrig_eq_perturbed {Sinv L : Matrix (Fin N) (Fin N) ℝ}
    (hL : IsUnit L.det) (hSinv : Sinv = Lᵀ * L) (X : Fin N → ℝ) (cellArea μ : ℝ)
    {Y Q : Fin N → ℝ} (hQ : Q = L *ᵥ (Y - fun _ ↦ μ)) :
    lgcPotentialOrig Sinv X cellArea μ Y =
      (1 / 2) * dotProduct Q Q + lgcPerturbation L X cellArea μ Q ∧
      lgcPotentialOrig Sinv X cellArea μ Y =
        perturbedGaussianPotential 1 (lgcPerturbation L X cellArea μ) Q := by
  have hY : Y = L⁻¹ *ᵥ Q + fun _ ↦ μ := (lgc_change_of_variables_iff hL μ Y Q).mp hQ
  have hquad : dotProduct (Y - fun _ ↦ μ) (Sinv *ᵥ (Y - fun _ ↦ μ)) = dotProduct Q Q := by
    rw [hSinv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← hQ]
  have heq : lgcPotentialOrig Sinv X cellArea μ Y =
      (1 / 2) * dotProduct Q Q + lgcPerturbation L X cellArea μ Q := by
    simp only [lgcPotentialOrig_apply, lgcPerturbation_apply, hquad]
    have hYi : ∀ i : Fin N, Y i = (L⁻¹ *ᵥ Q) i + μ := fun i ↦ congrFun hY i
    simp_rw [hYi]
    rw [← hY]; ring
  exact ⟨heq, by rw [heq, perturbedGaussianPotential_def, one_mul]⟩

/-- Exact Fréchet derivative of `lgcPerturbation`: at every `Q : Fin N → ℝ`,
`lgcPerturbation L X cellArea μ` has Fréchet derivative
`δ ↦ dotProduct ((L⁻¹)ᵀ *ᵥ (cellArea • exp(L⁻¹ Q + μ) - X)) δ`. -/
theorem hasFDerivAt_lgcPerturbation (L : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ)
    (cellArea μ : ℝ) (Q : Fin N → ℝ) :
    HasFDerivAt (lgcPerturbation L X cellArea μ)
      (dotProductCLM (lgcPerturbationGrad L X cellArea μ Q)) Q := by
  set A := L⁻¹
  have hrow : ∀ i : Fin N,
      HasFDerivAt (fun q : Fin N → ℝ ↦ Real.exp ((A *ᵥ q) i + μ))
        (Real.exp ((A *ᵥ Q) i + μ) • dotProductCLM (A i)) Q := by
    intro i
    have hlin : (fun q : Fin N → ℝ ↦ (A *ᵥ q) i + μ) =
        fun q ↦ dotProductCLM (A i) q + μ := by
      funext q; simp [Matrix.mulVec]
    have haff : HasFDerivAt (fun q : Fin N → ℝ ↦ (A *ᵥ q) i + μ) (dotProductCLM (A i)) Q := by
      rw [hlin]; exact (dotProductCLM (A i)).hasFDerivAt.add_const μ
    exact (Real.hasDerivAt_exp ((A *ᵥ Q) i + μ)).comp_hasFDerivAt Q haff
  have hfn : (fun q : Fin N → ℝ ↦ ∑ i : Fin N, Real.exp ((A *ᵥ q) i + μ)) =
      ∑ i : Fin N, fun q ↦ Real.exp ((A *ᵥ q) i + μ) := by funext q; simp
  have hsum : HasFDerivAt (fun q : Fin N → ℝ ↦ ∑ i : Fin N, Real.exp ((A *ᵥ q) i + μ))
      (∑ i : Fin N, Real.exp ((A *ᵥ Q) i + μ) • dotProductCLM (A i)) Q := by
    rw [hfn]; exact HasFDerivAt.sum fun i _ ↦ hrow i
  have hterm1 : HasFDerivAt (fun q : Fin N → ℝ ↦ cellArea * ∑ i : Fin N, Real.exp ((A *ᵥ q) i + μ))
      (cellArea • ∑ i : Fin N, Real.exp ((A *ᵥ Q) i + μ) • dotProductCLM (A i)) Q :=
    hsum.const_mul cellArea
  have hterm2_eq : (fun q : Fin N → ℝ ↦ dotProduct X (A *ᵥ q + fun _ ↦ μ)) =
      fun q ↦ dotProductCLM (Aᵀ *ᵥ X) q + dotProduct X (fun _ ↦ μ) := by
    funext q
    rw [dotProduct_add, Matrix.dotProduct_mulVec, dotProductCLM_apply, Matrix.mulVec_transpose]
  have hterm2 : HasFDerivAt (fun q : Fin N → ℝ ↦ dotProduct X (A *ᵥ q + fun _ ↦ μ))
      (dotProductCLM (Aᵀ *ᵥ X)) Q := by
    rw [hterm2_eq]
    exact (dotProductCLM (Aᵀ *ᵥ X)).hasFDerivAt.add_const _
  have hfull := hterm1.sub hterm2
  change HasFDerivAt (lgcPerturbation L X cellArea μ) _ Q at hfull
  refine hfull.congr_fderiv ?_
  ext δ
  simp only [dotProductCLM_apply, lgcPerturbationGrad_apply, FunLike.coe_sub,
    Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul]
  have hAT : ∀ w : Fin N → ℝ, dotProduct (Aᵀ *ᵥ w) δ = ∑ i : Fin N, w i * dotProduct (A i) δ := by
    intro w
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec]
    simp only [dotProduct, Matrix.mulVec]
  rw [hAT, hAT]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end LogGaussianCox

/-! ### 6. Bayesian Logistic Regression Reduction (Section 6.5) -/

section LogisticRegression
variable {n d : ℕ}

private lemma log_one_add_exp_neg (z : ℝ) :
    Real.log (1 + Real.exp (-z)) = -z + Real.log (1 + Real.exp z) := by
  have hfac : 1 + Real.exp (-z) = Real.exp (-z) * (1 + Real.exp z) := by
    rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
  rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (by positivity)), Real.log_exp]

/-- Algebraic log-likelihood equivalence for Bayesian logistic regression:
$\boldsymbol{\beta}^T X^T (\mathbf{Y} - \mathbf{1}_n) - \sum_j \log(1 + \exp(-\mathbf{x}_j^T
\boldsymbol{\beta})) = \boldsymbol{\beta}^T X^T \mathbf{Y} - \sum_j \log(1 + \exp(\mathbf{x}_j^T
\boldsymbol{\beta}))$. -/
theorem logReg_logLikelihood_eq (X : Matrix (Fin n) (Fin (d + 1)) ℝ) (Y : Fin n → ℝ)
    (β : Fin (d + 1) → ℝ) :
    dotProduct β (Xᵀ *ᵥ (Y - 1)) -
        ∑ j : Fin n, Real.log (1 + Real.exp (-dotProduct (X j) β)) =
      dotProduct β (Xᵀ *ᵥ Y) -
        ∑ j : Fin n, Real.log (1 + Real.exp (dotProduct (X j) β)) := by
  have hdot : dotProduct β (Xᵀ *ᵥ (Y - 1)) =
      dotProduct β (Xᵀ *ᵥ Y) - ∑ j : Fin n, dotProduct (X j) β := by
    rw [Matrix.mulVec_sub, dotProduct_sub]
    congr 1
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, Matrix.mulVec]
  simp_rw [log_one_add_exp_neg]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hdot]
  ring

/-- Scaled Bayesian logistic regression potential energy
$U(\mathbf{Q}) = \frac{1}{2} \mathbf{Q}^T \mathbf{Q} + \sum_k \log(1 + \exp(\sigma \mathbf{x}_k^T
\mathbf{Q})) - \sigma \mathbf{Q}^T X^T \mathbf{Y}$. -/
noncomputable def logRegPotentialScaled (X : Matrix (Fin n) (Fin (d + 1)) ℝ) (Y : Fin n → ℝ)
    (σ : ℝ) (Q : Fin (d + 1) → ℝ) : ℝ :=
  (1 / 2) * dotProduct Q Q +
    ∑ k : Fin n, Real.log (1 + Real.exp (σ * dotProduct (X k) Q)) -
    σ * dotProduct Q (Xᵀ *ᵥ Y)

lemma logRegPotentialScaled_def (X : Matrix (Fin n) (Fin (d + 1)) ℝ) (Y : Fin n → ℝ)
    (σ : ℝ) (Q : Fin (d + 1) → ℝ) :
    logRegPotentialScaled X Y σ Q =
      (1 / 2) * dotProduct Q Q +
        ∑ k : Fin n, Real.log (1 + Real.exp (σ * dotProduct (X k) Q)) -
        σ * dotProduct Q (Xᵀ *ᵥ Y) := rfl

@[simp, grind =] lemma logRegPotentialScaled_apply (X : Matrix (Fin n) (Fin (d + 1)) ℝ)
    (Y : Fin n → ℝ) (σ : ℝ) (Q : Fin (d + 1) → ℝ) :
    logRegPotentialScaled X Y σ Q =
      (1 / 2) * dotProduct Q Q +
        ∑ k : Fin n, Real.log (1 + Real.exp (σ * dotProduct (X k) Q)) -
        σ * dotProduct Q (Xᵀ *ᵥ Y) := rfl

/-- Under $\mathbf{Q} = \sigma^{-1} \boldsymbol{\beta}$ with $\sigma \ne 0$,
`logRegPotentialScaled` equals the unscaled negative log-posterior potential in
$\boldsymbol{\beta}$ with prior covariance $D = \sigma^2 I_{d+1}$. -/
theorem logRegPotentialScaled_eq_unscaled (X : Matrix (Fin n) (Fin (d + 1)) ℝ) (Y : Fin n → ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {β Q : Fin (d + 1) → ℝ} (hQ : Q = σ⁻¹ • β) :
    logRegPotentialScaled X Y σ Q =
      (1 / (2 * σ ^ 2)) * dotProduct β β +
        ∑ k : Fin n, Real.log (1 + Real.exp (dotProduct (X k) β)) -
        dotProduct β (Xᵀ *ᵥ Y) := by
  subst hQ
  simp only [logRegPotentialScaled_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have h1 : (1 / 2) * (σ⁻¹ * (σ⁻¹ * dotProduct β β)) = (1 / (2 * σ ^ 2)) * dotProduct β β := by
    field_simp [hσ]
  have h2 : ∀ k : Fin n, σ * (σ⁻¹ * dotProduct (X k) β) = dotProduct (X k) β := fun k ↦ by
    field_simp [hσ]
  have h3 : σ * (σ⁻¹ * dotProduct β (Xᵀ *ᵥ Y)) = dotProduct β (Xᵀ *ᵥ Y) := by
    field_simp [hσ]
  simp_rw [h1, h2, h3]

/-- Exact design-matrix scaling invariance: `logRegPotentialScaled X Y σ Q` coincides with
`logRegPotentialScaled (σ • X) Y 1 Q` (`\tilde{X} = σ X`). -/
theorem logRegPotentialScaled_eq_smul_one (X : Matrix (Fin n) (Fin (d + 1)) ℝ) (Y : Fin n → ℝ)
    (σ : ℝ) (Q : Fin (d + 1) → ℝ) :
    logRegPotentialScaled X Y σ Q = logRegPotentialScaled (σ • X) Y 1 Q := by
  simp only [logRegPotentialScaled_apply, one_mul, Matrix.transpose_smul, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (σ • X) k = σ • X k := rfl
  rw [hk, smul_dotProduct, smul_eq_mul]

/-- Non-degenerate counterexample (`n = 1`, `d = 0`, `σ = 2 > 0`, binary label `Y = 1`) showing
that dividing the design matrix by `σ` (`\tilde{X} = X / σ`) does not preserve
`logRegPotentialScaled`. -/
theorem logRegPotentialScaled_div_sigma_counterexample :
    let X : Matrix (Fin 1) (Fin (0 + 1)) ℝ := Matrix.of fun _ _ ↦ 1
    let Y : Fin 1 → ℝ := fun _ ↦ 1
    let Q : Fin (0 + 1) → ℝ := fun _ ↦ -1
    logRegPotentialScaled X Y 2 Q ≠ logRegPotentialScaled ((2 : ℝ)⁻¹ • X) Y 1 Q := by
  intro X Y Q
  have hlhs : (5 / 2 : ℝ) < logRegPotentialScaled X Y 2 Q := by
    simp only [logRegPotentialScaled_apply, Fin.sum_univ_one, dotProduct, Matrix.mulVec,
      Matrix.transpose_apply, Matrix.of_apply, X, Y, Q]
    have hlog : 0 < Real.log (1 + Real.exp (-2 : ℝ)) :=
      Real.log_pos (by linarith [Real.exp_pos (-2 : ℝ)])
    norm_num
    linarith
  have hrhs : logRegPotentialScaled ((2 : ℝ)⁻¹ • X) Y 1 Q < 2 := by
    simp only [logRegPotentialScaled_apply, Fin.sum_univ_one, dotProduct, Matrix.mulVec,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, X, Y, Q]
    norm_num
    have hexp_lt1 : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
    have hlog_lt1 : Real.log (1 + Real.exp (-(1 / 2 : ℝ))) < 1 := by
      calc Real.log (1 + Real.exp (-(1 / 2 : ℝ))) < Real.log (Real.exp 1) :=
            Real.log_lt_log (by positivity) (by linarith)
        _ = 1 := Real.log_exp 1
    linarith
  linarith

/-- Unit-variance Bayesian logistic regression perturbation
$f(\mathbf{Q}) = \sum_k \log(1 + \exp(\mathbf{x}_k^T \mathbf{Q})) - \mathbf{Q}^T X^T \mathbf{Y}$. -/
noncomputable def logRegPerturbation (X : Matrix (Fin n) (Fin (d + 1)) ℝ) (Y : Fin n → ℝ)
    (Q : Fin (d + 1) → ℝ) : ℝ :=
  ∑ k : Fin n, Real.log (1 + Real.exp (dotProduct (X k) Q)) - dotProduct Q (Xᵀ *ᵥ Y)

lemma logRegPerturbation_def (X : Matrix (Fin n) (Fin (d + 1)) ℝ) (Y : Fin n → ℝ)
    (Q : Fin (d + 1) → ℝ) :
    logRegPerturbation X Y Q =
      ∑ k : Fin n, Real.log (1 + Real.exp (dotProduct (X k) Q)) - dotProduct Q (Xᵀ *ᵥ Y) := rfl

@[simp, grind =] lemma logRegPerturbation_apply (X : Matrix (Fin n) (Fin (d + 1)) ℝ)
    (Y : Fin n → ℝ) (Q : Fin (d + 1) → ℝ) :
    logRegPerturbation X Y Q =
      ∑ k : Fin n, Real.log (1 + Real.exp (dotProduct (X k) Q)) - dotProduct Q (Xᵀ *ᵥ Y) := rfl

/-- Gradient vector $\nabla_{\mathbf{Q}} f(\mathbf{Q}) =
-X^T (\mathbf{Y} - [\exp(\mathbf{x}_k^T \mathbf{Q}) / (1 + \exp(\mathbf{x}_k^T \mathbf{Q}))]_k)$
of `logRegPerturbation`. -/
noncomputable def logRegPerturbationGrad (X : Matrix (Fin n) (Fin (d + 1)) ℝ) (Y : Fin n → ℝ)
    (Q : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  -(Xᵀ *ᵥ (Y - fun k ↦ Real.exp (dotProduct (X k) Q) / (1 + Real.exp (dotProduct (X k) Q))))

lemma logRegPerturbationGrad_def (X : Matrix (Fin n) (Fin (d + 1)) ℝ) (Y : Fin n → ℝ)
    (Q : Fin (d + 1) → ℝ) :
    logRegPerturbationGrad X Y Q =
      -(Xᵀ *ᵥ (Y - fun k ↦
        Real.exp (dotProduct (X k) Q) / (1 + Real.exp (dotProduct (X k) Q)))) := rfl

@[simp, grind =] lemma logRegPerturbationGrad_apply (X : Matrix (Fin n) (Fin (d + 1)) ℝ)
    (Y : Fin n → ℝ) (Q : Fin (d + 1) → ℝ) :
    logRegPerturbationGrad X Y Q =
      -(Xᵀ *ᵥ (Y - fun k ↦
        Real.exp (dotProduct (X k) Q) / (1 + Real.exp (dotProduct (X k) Q)))) := rfl

/-- At `σ = 1`, `logRegPotentialScaled` decomposes into `(1 / 2) * dotProduct Q Q +
logRegPerturbation X Y Q` (`perturbedGaussianPotential 1 (logRegPerturbation X Y) Q`). -/
theorem logRegPotentialScaled_one_eq_perturbed (X : Matrix (Fin n) (Fin (d + 1)) ℝ)
    (Y : Fin n → ℝ) (Q : Fin (d + 1) → ℝ) :
    logRegPotentialScaled X Y 1 Q = (1 / 2) * dotProduct Q Q + logRegPerturbation X Y Q ∧
      logRegPotentialScaled X Y 1 Q =
        perturbedGaussianPotential 1 (logRegPerturbation X Y) Q := by
  have heq : logRegPotentialScaled X Y 1 Q =
      (1 / 2) * dotProduct Q Q + logRegPerturbation X Y Q := by
    simp only [logRegPotentialScaled_apply, logRegPerturbation_apply, one_mul]; ring
  exact ⟨heq, by rw [heq, perturbedGaussianPotential_def, one_mul]⟩

/-- Exact Fréchet derivative of `logRegPerturbation`: at every `Q : Fin (d + 1) → ℝ`,
`logRegPerturbation X Y` has Fréchet derivative
`δ ↦ dotProduct (-(Xᵀ *ᵥ (Y - fun k ↦ exp(x_k^T Q) / (1 + exp(x_k^T Q))))) δ`. -/
theorem hasFDerivAt_logRegPerturbation (X : Matrix (Fin n) (Fin (d + 1)) ℝ) (Y : Fin n → ℝ)
    (Q : Fin (d + 1) → ℝ) :
    HasFDerivAt (logRegPerturbation X Y)
      (dotProductCLM (logRegPerturbationGrad X Y Q)) Q := by
  have hrow : ∀ k : Fin n,
      HasFDerivAt (fun q : Fin (d + 1) → ℝ ↦ Real.log (1 + Real.exp (dotProduct (X k) q)))
        ((Real.exp (dotProduct (X k) Q) / (1 + Real.exp (dotProduct (X k) Q))) •
          dotProductCLM (X k)) Q := by
    intro k
    set zk := dotProduct (X k) Q
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 + Real.exp z) (Real.exp zk) zk := by
      simpa using (Real.hasDerivAt_exp zk).const_add 1
    have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (1 + Real.exp z))
        (Real.exp zk / (1 + Real.exp zk)) zk :=
      h1.log (ne_of_gt (by positivity))
    have hlin : (fun q : Fin (d + 1) → ℝ ↦ dotProduct (X k) q) = dotProductCLM (X k) := by
      funext q; simp
    have hclm : HasFDerivAt (fun q : Fin (d + 1) → ℝ ↦ dotProduct (X k) q)
        (dotProductCLM (X k)) Q := by
      rw [hlin]; exact (dotProductCLM (X k)).hasFDerivAt
    exact hlog.comp_hasFDerivAt Q hclm
  have hfn : (fun q : Fin (d + 1) → ℝ ↦
      ∑ k : Fin n, Real.log (1 + Real.exp (dotProduct (X k) q))) =
      ∑ k : Fin n, fun q ↦ Real.log (1 + Real.exp (dotProduct (X k) q)) := by funext q; simp
  have hsum : HasFDerivAt
      (fun q : Fin (d + 1) → ℝ ↦ ∑ k : Fin n, Real.log (1 + Real.exp (dotProduct (X k) q)))
      (∑ k : Fin n,
        (Real.exp (dotProduct (X k) Q) / (1 + Real.exp (dotProduct (X k) Q))) •
          dotProductCLM (X k)) Q := by
    rw [hfn]; exact HasFDerivAt.sum fun k _ ↦ hrow k
  have hlinY_eq : (fun q : Fin (d + 1) → ℝ ↦ dotProduct q (Xᵀ *ᵥ Y)) =
      dotProductCLM (Xᵀ *ᵥ Y) := by
    funext q; rw [dotProduct_comm, dotProductCLM_apply]
  have hlinY : HasFDerivAt (fun q : Fin (d + 1) → ℝ ↦ dotProduct q (Xᵀ *ᵥ Y))
      (dotProductCLM (Xᵀ *ᵥ Y)) Q := by
    rw [hlinY_eq]; exact (dotProductCLM (Xᵀ *ᵥ Y)).hasFDerivAt
  have hfull := hsum.sub hlinY
  change HasFDerivAt (logRegPerturbation X Y) _ Q at hfull
  refine hfull.congr_fderiv ?_
  ext δ
  simp only [dotProductCLM_apply, logRegPerturbationGrad_apply, FunLike.coe_sub,
    Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, neg_dotProduct]
  have hXT : ∀ w : Fin n → ℝ, dotProduct (Xᵀ *ᵥ w) δ = ∑ k : Fin n, w k * dotProduct (X k) δ := by
    intro w
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec]
    simp only [dotProduct, Matrix.mulVec]
  rw [hXT, hXT]
  simp only [Pi.sub_apply]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end LogisticRegression

end Papers.arxiv_2107_02654
