module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_04746.APosteriori
public import Papers.arxiv_2102_04746.Equilibration
public import Papers.arxiv_2102_04746.SemiMetric

/-!
# Distinguishing Modeling Error Components and Speciation Event Detection

Formalizes Sections 6.2–6.3 of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian
Stenseth, *Modeling the process of speciation using a multi-scale framework including error
estimates* (`arXiv:2102.04746v2`), under standard Lean axioms. Remark 3.6 (semi-metric zero locus
and failure of the triangle inequality) lives in `Papers/arxiv-2102.04746/SemiMetric.lean`, and
the Section 6.2 counterexample for single-species $\eta_{\Phi,i}^k$ lives in
`Papers/arxiv-2102.04746/DetectionErrata.lean`.

## Main declarations

- `paperEtaRDataSpecies`, `paperEtaRDataSpeciesGlobal`, `paperEtaGSpecies`,
  `paperEtaGSpeciesGlobal`, `paperEtaPhiSpecies`, `paperEtaRemSpeciesLocal`,
  `paperEtaRemSpeciesGlobal`: literal species-dependent error estimators.
- `etaRDataSpecies`, `etaRDataSpeciesGlobal`, `etaRDataOrthoSpecies`, `etaRDataOrthoSpeciesGlobal`,
  `etaGSpecies`, `etaGSpeciesGlobal`, `etaPhiSpecies`, `etaRemSpeciesLocal`, `etaRemSpeciesGlobal`:
  $\tau_k$-consistent and global-interaction species-dependent error estimators on general convex
  meshes `ConvexMesh`.
- `IsStronglyEquilibratedSpeciesFlux`, `h01GradL_h01OfTestFunction_ae`,
  `isStronglyEquilibratedSpeciesFlux_of_smooth`, `error_components_bound_exact_prev`,
  `error_components_bound_exact_prev_ortho`, `error_components_bound`,
  `error_components_bound_of_smooth_exact_prev`: canonical `SobolevDiv.HDiv` strong flux
  equilibration bridge and species-wise error component bounds.
- `speciesErrorBound`, `totalErrorBound`, `IsSpeciationDetected`,
  `speciation_detected_of_true_error_gt`: speciation detection criterion and soundness guarantee.

## Source correspondence

- Section 6.2, Theorem 6.3 (`\label{thm:errorcomponents}`, `\label{finalestimate}`,
  `\label{etarem}`): `paperEtaRDataSpecies`–`etaRemSpeciesGlobal`,
  `IsStronglyEquilibratedSpeciesFlux`, `isStronglyEquilibratedSpeciesFlux_of_smooth`,
  `error_components_bound_exact_prev`, `error_components_bound_exact_prev_ortho`,
  `error_components_bound`, `error_components_bound_of_smooth_exact_prev`.
- Section 6.3: `speciesErrorBound`, `totalErrorBound`, `IsSpeciationDetected`,
  `speciation_detected_of_true_error_gt`.

## Formalization notes

- In Section 6.2, Theorem 6.3 (`\label{thm:errorcomponents}`, eq. 6.12c, line 700 of
  `arXiv:2102.04746v2`), $\eta_{\Phi,i}^k$ is written as
  $\tau_k \vertiii{(\Phi^k(s_{h,i}^k) - \Phi_h^k(s_{h,i}^k)) s_{h,i}^k}_{k^\ast}$, evaluating the
  nonlinear first slot at $s_{h,i}^k$ rather than $s_h^k = \sum_{j=1}^s s_{h,j}^k$; see
  `Papers/arxiv-2102.04746/DetectionErrata.lean`.
- Theorem 6.3 also inherits the omitted $\tau_k^{-1/2}$ diffusive scaling and $s_h^{k-1}$
  mismatch from Theorem 4.3.
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746
open MeasureTheory Set Filter TopologicalSpace Bornology Matrix
open scoped Distributions ENNReal InnerProductSpace Topology NNReal Gradient ContDiff

variable {s d : ℕ} {Ω : Opens (Euc d)} {ι : Type*} [Fintype ι]

/-! ### 1. Species-level local and global error estimators -/

/-- Literal local $r$-data estimator $\tau_k \tilde{\omega}_K^k \|(r^k - r_h^k) s_{h,i}^k\|_K$ for
species $i$. -/
def paperEtaRDataSpecies (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) (K : ι) : ℝ :=
  paperEtaRData mesh c approx (s_curr i) K

/-- Definitional unfolding of `paperEtaRDataSpecies`. -/
lemma paperEtaRDataSpecies_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) (K : ι) :
    paperEtaRDataSpecies mesh c approx s_curr i K = paperEtaRData mesh c approx (s_curr i) K :=
  by rfl

/-- Literal global $r$-data estimator $\eta_{r,i}^k := (\sum_K (\eta_{r,K,i}^k)^2)^{1/2}$ for
species $i$. -/
def paperEtaRDataSpeciesGlobal (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) : ℝ :=
  Real.sqrt (∑ K : ι, paperEtaRDataSpecies mesh c approx s_curr i K ^ 2)

/-- Definitional unfolding of `paperEtaRDataSpeciesGlobal`. -/
lemma paperEtaRDataSpeciesGlobal_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) :
    paperEtaRDataSpeciesGlobal mesh c approx s_curr i =
      Real.sqrt (∑ K : ι, paperEtaRDataSpecies mesh c approx s_curr i K ^ 2) := by rfl

/-- Literal local $g$-data estimator $\tau_k G_k^{-1/2} \|(g^k - g_h^k) \nabla s_{h,i}^k\|_K$ for
species $i$. -/
def paperEtaGSpecies (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) (K : ι) : ℝ :=
  paperEtaG mesh c approx (s_curr i) K

/-- Definitional unfolding of `paperEtaGSpecies`. -/
lemma paperEtaGSpecies_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) (K : ι) :
    paperEtaGSpecies mesh c approx s_curr i K = paperEtaG mesh c approx (s_curr i) K := by rfl

/-- Literal global $g$-data estimator $\eta_{g,i}^k := (\sum_K (\eta_{g,K,i}^k)^2)^{1/2}$ for
species $i$. -/
def paperEtaGSpeciesGlobal (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) : ℝ :=
  Real.sqrt (∑ K : ι, paperEtaGSpecies mesh c approx s_curr i K ^ 2)

/-- Definitional unfolding of `paperEtaGSpeciesGlobal`. -/
lemma paperEtaGSpeciesGlobal_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) :
    paperEtaGSpeciesGlobal mesh c approx s_curr i =
      Real.sqrt (∑ K : ι, paperEtaGSpecies mesh c approx s_curr i K ^ 2) := by rfl

/-- Literal $\Phi$-data estimator
$\tau_k \vertiii{(\Phi^k(s_{h,i}^k) - \Phi_h^k(s_{h,i}^k)) s_{h,i}^k}_{k^\ast}$ evaluated at the
single-species density $s_{h,i}^k$. -/
def paperEtaPhiSpecies (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) : ℝ :=
  etaPhi c a approx (s_curr i)

/-- Definitional unfolding of `paperEtaPhiSpecies`. -/
lemma paperEtaPhiSpecies_def (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) :
    paperEtaPhiSpecies c a approx s_curr i = etaPhi c a approx (s_curr i) := by rfl

/-- Literal local remainder-flux estimator
$\eta_{\mathrm{rem},K,i}^k := \tau_k G_k^{-1/2} \|\boldsymbol{\sigma}_{h,\mathrm{rem},i}^k\|_K$. -/
def paperEtaRemSpeciesLocal (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (σ_rem : Fin s → L2Vec d Ω) (i : Fin s) (K : ι) : ℝ :=
  c.τ * (1 / Real.sqrt c.G) * cellVecL2Norm (mesh.cell K) (σ_rem i)

/-- Definitional unfolding of `paperEtaRemSpeciesLocal`. -/
lemma paperEtaRemSpeciesLocal_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (σ_rem : Fin s → L2Vec d Ω) (i : Fin s) (K : ι) :
    paperEtaRemSpeciesLocal mesh c σ_rem i K =
      c.τ * (1 / Real.sqrt c.G) * cellVecL2Norm (mesh.cell K) (σ_rem i) := by rfl

/-- Literal global remainder-flux estimator
$\eta_{\mathrm{rem},i}^k := (\sum_K (\eta_{\mathrm{rem},K,i}^k)^2)^{1/2}$. -/
def paperEtaRemSpeciesGlobal (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (σ_rem : Fin s → L2Vec d Ω) (i : Fin s) : ℝ :=
  Real.sqrt (∑ K : ι, paperEtaRemSpeciesLocal mesh c σ_rem i K ^ 2)

/-- Definitional unfolding of `paperEtaRemSpeciesGlobal`. -/
lemma paperEtaRemSpeciesGlobal_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (σ_rem : Fin s → L2Vec d Ω) (i : Fin s) :
    paperEtaRemSpeciesGlobal mesh c σ_rem i =
      Real.sqrt (∑ K : ι, paperEtaRemSpeciesLocal mesh c σ_rem i K ^ 2) := by rfl

/-- Unconditional local $r$-data estimator
$\tau_k \gamma_k^{-1/2} \|(r^k - r_h^k) s_{h,i}^k\|_K$ for species $i$. -/
def etaRDataSpecies (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : Fin s → H01 d Ω) (i : Fin s) (K : ι) : ℝ :=
  etaRData mesh c approx (s_curr i) K

/-- Unconditional global $r$-data estimator for species $i$. -/
def etaRDataSpeciesGlobal (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) : ℝ :=
  Real.sqrt (∑ K : ι, etaRDataSpecies mesh c approx s_curr i K ^ 2)

/-- Orthogonality-sharpened local $r$-data estimator
$\tau_k \omega_K^k \|(r^k - r_h^k) s_{h,i}^k\|_K$ for species $i$. -/
def etaRDataOrthoSpecies (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) (K : ι) : ℝ :=
  etaRDataOrtho mesh c approx (s_curr i) K

/-- Orthogonality-sharpened global $r$-data estimator for species $i$. -/
def etaRDataOrthoSpeciesGlobal (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) : ℝ :=
  Real.sqrt (∑ K : ι, etaRDataOrthoSpecies mesh c approx s_curr i K ^ 2)

/-- Consistent local $g$-data estimator
$\tau_k^{1/2} G_k^{-1/2} \|(g^k - g_h^k) \nabla s_{h,i}^k\|_K$ for species $i$. -/
def etaGSpecies (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : Fin s → H01 d Ω) (i : Fin s) (K : ι) : ℝ :=
  etaG mesh c approx (s_curr i) K

/-- Consistent global $g$-data estimator for species $i$. -/
def etaGSpeciesGlobal (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) : ℝ :=
  Real.sqrt (∑ K : ι, etaGSpecies mesh c approx s_curr i K ^ 2)

/-- Consistent species $\Phi$-data estimator
$\eta_{\Phi,i}^k := \tau_k \vertiii{(\Phi^k(s_h^k) - \Phi_h^k(s_h^k)) s_{h,i}^k}_{k^\ast}$
evaluated at the global reconstructed density $s_h^k = \sum_{j=1}^s s_{h,j}^k$. -/
def etaPhiSpecies (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    (s_curr : Fin s → H01 d Ω) (i : Fin s) : ℝ :=
  let s_h := globalDensityRecH01 Ω s_curr
  c.τ * energyDualNorm c (a.Φ s_h (s_curr i) - l2Functional (approx.Φ_h s_h (s_curr i)))

/-- Consistent local modeling-remainder estimator
$\eta_{\mathrm{rem},K,i}^k :=
\tau_k^{1/2} G_k^{-1/2} \|\boldsymbol{\sigma}_{h,\mathrm{rem},i}^k\|_K$. -/
def etaRemSpeciesLocal (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (σ_rem : Fin s → L2Vec d Ω) (i : Fin s) (K : ι) : ℝ :=
  Real.sqrt c.τ * (1 / Real.sqrt c.G) * cellVecL2Norm (mesh.cell K) (σ_rem i)

/-- Consistent global modeling-remainder estimator
$\eta_{\mathrm{rem},i}^k := (\sum_K (\eta_{\mathrm{rem},K,i}^k)^2)^{1/2}$. -/
def etaRemSpeciesGlobal (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (σ_rem : Fin s → L2Vec d Ω) (i : Fin s) : ℝ :=
  Real.sqrt (∑ K : ι, etaRemSpeciesLocal mesh c σ_rem i K ^ 2)

lemma etaPhiSpecies_nonneg (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (i : Fin s) :
    0 ≤ etaPhiSpecies c a approx s_curr i :=
  mul_nonneg c.τ_pos.le (energyDualNorm_nonneg c _)

lemma etaRemSpeciesLocal_nonneg (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (σ_rem : Fin s → L2Vec d Ω) (i : Fin s) (K : ι) :
    0 ≤ etaRemSpeciesLocal mesh c σ_rem i K :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (cellVecL2Norm_nonneg _ _)

/-- At unit time step $\tau_k = 1$, `etaRemSpeciesLocal` agrees with `paperEtaRemSpeciesLocal`. -/
@[simp] lemma etaRemSpeciesLocal_eq_paper_of_τ_eq_one (mesh : ConvexMesh d Ω ι) {c : StepCoeff d Ω}
    (hτ : c.τ = 1) (σ_rem : Fin s → L2Vec d Ω) (i : Fin s) (K : ι) :
    etaRemSpeciesLocal mesh c σ_rem i K = paperEtaRemSpeciesLocal mesh c σ_rem i K := by
  simp [etaRemSpeciesLocal, paperEtaRemSpeciesLocal, hτ]

/-- For a single-species system ($s = 1$), `etaPhiSpecies` agrees with `paperEtaPhiSpecies`. -/
@[simp] theorem etaPhiSpecies_eq_paperEtaPhiSpecies_of_fin_one (c : StepCoeff d Ω)
    (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω) (s_curr : Fin 1 → H01 d Ω)
    (i : Fin 1) :
    etaPhiSpecies c a approx s_curr i = paperEtaPhiSpecies c a approx s_curr i := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hsh : globalDensityRecH01 Ω s_curr = s_curr 0 := by
    rw [globalDensityRecH01_def, Fin.sum_univ_one]
  dsimp only [etaPhiSpecies, paperEtaPhiSpecies]; rw [hsh, etaPhi_def]

/-! ### 2. Strong flux equilibration bridge and species-wise error components bound -/

/-- Strong $L^2(\Omega)$ species flux equilibration: $\boldsymbol{\sigma}_h^k \in
\mathbf{H}(\mathrm{div}, \Omega)$ satisfies the strong balance
$(1 - \tau_k r_h^k) s_h^k + \tau_k \Phi_h^k(s_h^k) s_h^k + \tau_k \nabla \cdot
\boldsymbol{\sigma}_h^k = \tau_k f_h^k + u_{\mathrm{prev}}$ a.e. on $\Omega$ together with the
diffusive cancellation $g_h^k \nabla s_h^k + \boldsymbol{\sigma}_h^k = \sum_{i=1}^s
\boldsymbol{\sigma}_{h,\mathrm{rem},i}^k$ a.e. on $\Omega$. -/
structure IsStronglyEquilibratedSpeciesFlux (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (u_prev : H01 d Ω) (s_curr : Fin s → H01 d Ω) (σ_rem : Fin s → L2Vec d Ω)
    (σ_h : HDiv d Ω) : Prop where
  /-- Strong interior balance $R_h^k = 0$ a.e. on $\Omega$. -/
  strong_balance :
    cellResidualIntegrand c approx u_prev (globalDensityRecH01 Ω s_curr) (SobolevDiv.HDiv.div σ_h)
      =ᵐ[domainMeasure Ω] 0
  /-- Diffusive flux cancellation $g_h^k \nabla s_h^k + \boldsymbol{\sigma}_h^k =
  \sum_{i=1}^s \boldsymbol{\sigma}_{h,\mathrm{rem},i}^k$ a.e. on $\Omega$. -/
  flux_decomp :
    (fun x => matVec (approx.g_h x) (h01GradL (globalDensityRecH01 Ω s_curr) x) +
        SobolevDiv.HDiv.field σ_h x)
      =ᵐ[domainMeasure Ω] fun x => ∑ i : Fin s, σ_rem i x

/-- Strong species flux equilibration implies cellwise `IsEquilibratedFlux` on every
`ConvexMesh`. -/
theorem IsStronglyEquilibratedSpeciesFlux.isEquilibratedFlux
    {c : StepCoeff d Ω} {approx : DiscreteStepApprox d Ω} {u_prev : H01 d Ω}
    {s_curr : Fin s → H01 d Ω} {σ_rem : Fin s → L2Vec d Ω} {σ_h : HDiv d Ω}
    (h : IsStronglyEquilibratedSpeciesFlux c approx u_prev s_curr σ_rem σ_h)
    (mesh : ConvexMesh d Ω ι) :
    IsEquilibratedFlux mesh c approx u_prev (globalDensityRecH01 Ω s_curr) σ_h := by
  rw [isEquilibratedFlux_def]; intro K
  let s_h := globalDensityRecH01 Ω s_curr
  set Q : Set (Euc d) := (mesh.cell K : Set (Euc d))
  have hmeas := restrict_cell_le mesh K
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (mesh.volume_cell_ne_top K).lt_top⟩
  have h1 : Integrable (fun x => c.τ * approx.f_h x + h01ValueL u_prev x -
      (1 - c.τ * approx.r_h x) * h01ValueL s_h x - c.τ * approx.Φ_h s_h s_h x)
      (volume.restrict Q) :=
    ((((((Lp.memLp approx.f_h).const_mul c.τ).add (Lp.memLp (h01ValueL u_prev))).sub
      (memLp_reaction_approx c approx s_h)).sub
      ((Lp.memLp (approx.Φ_h s_h s_h)).const_mul c.τ)).mono_measure hmeas).integrable one_le_two
  have h2 : Integrable (fun x => c.τ * SobolevDiv.HDiv.div σ_h x) (volume.restrict Q) :=
    (((Lp.memLp (SobolevDiv.HDiv.div σ_h)).const_mul c.τ).mono_measure hmeas).integrable one_le_two
  have hbal_Q : cellResidualIntegrand c approx u_prev s_h (SobolevDiv.HDiv.div σ_h)
      =ᵐ[volume.restrict Q] fun _ => (0 : ℝ) :=
    (h.strong_balance.filter_mono (ae_mono hmeas)).mono fun _ hx => hx
  have hsub : ∫ x in Q, cellResidualIntegrand c approx u_prev s_h (SobolevDiv.HDiv.div σ_h) x
      ∂volume = 0 := (integral_congr_ae hbal_Q).trans (by simp)
  rw [cellResidualIntegrand_def, integral_sub h1 h2] at hsub
  exact (sub_eq_zero.mp hsub).symm

/-- Strong species flux equilibration forces the local residual estimator $\eta_{\mathrm{R},K}^k$
to vanish on every element $K \in \mathcal{Z}_h$. -/
theorem IsStronglyEquilibratedSpeciesFlux.etaR_eq_zero
    {c : StepCoeff d Ω} {approx : DiscreteStepApprox d Ω} {u_prev : H01 d Ω}
    {s_curr : Fin s → H01 d Ω} {σ_rem : Fin s → L2Vec d Ω} {σ_h : HDiv d Ω}
    (h : IsStronglyEquilibratedSpeciesFlux c approx u_prev s_curr σ_rem σ_h)
    (mesh : ConvexMesh d Ω ι) (K : ι) :
    etaR mesh c approx u_prev (globalDensityRecH01 Ω s_curr) (SobolevDiv.HDiv.div σ_h) K = 0 := by
  have hbal_K : cellResidualIntegrand c approx u_prev (globalDensityRecH01 Ω s_curr)
      (SobolevDiv.HDiv.div σ_h) =ᵐ[volume.restrict (mesh.cell K : Set (Euc d))] fun _ => (0 : ℝ) :=
    (h.strong_balance.filter_mono (ae_mono (restrict_cell_le mesh K))).mono
      fun _ hx => hx
  rw [etaR_def, cellL2Norm_congr_ae hbal_K, cellL2Norm_zero, mul_zero]

/-- Under strong species flux equilibration, $\eta_{\mathrm{DF},K}^k$ is bounded above by the sum
of single-species modeling-remainder estimators $\sum_{i=1}^s \eta_{\mathrm{rem},K,i}^k$. -/
theorem IsStronglyEquilibratedSpeciesFlux.etaDF_le_sum_etaRemSpeciesLocal
    {c : StepCoeff d Ω} {approx : DiscreteStepApprox d Ω} {u_prev : H01 d Ω}
    {s_curr : Fin s → H01 d Ω} {σ_rem : Fin s → L2Vec d Ω} {σ_h : HDiv d Ω}
    (h : IsStronglyEquilibratedSpeciesFlux c approx u_prev s_curr σ_rem σ_h)
    (mesh : ConvexMesh d Ω ι) (K : ι) :
    etaDF mesh c approx (globalDensityRecH01 Ω s_curr) (SobolevDiv.HDiv.field σ_h) K ≤
      ∑ i : Fin s, etaRemSpeciesLocal mesh c σ_rem i K := by
  have hmeas := restrict_cell_le mesh K
  rw [etaDF_def, cellVecL2Norm_congr_ae (h.flux_decomp.filter_mono (ae_mono hmeas))]
  have htri := cellVecL2Norm_finset_sum_le Finset.univ (F := fun i x => σ_rem i x)
    fun i _ => (Lp.memLp (σ_rem i)).mono_measure hmeas
  refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]; rfl

/-- Almost-everywhere evaluation of `h01GradL (h01OfTestFunction φ)` as `spatialGrad φ` on
$\Omega$. -/
theorem h01GradL_h01OfTestFunction_ae (φ : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂domainMeasure Ω,
      h01GradL (h01OfTestFunction φ) x = spatialGrad (φ : Euc d → ℝ) x := by
  rw [h01GradL_apply, toW1p0_h01OfTestFunction, TauCeti.W1p.gradient_ofTestFunctionₗ]
  refine (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).mono fun x hx =>
    hx.trans ?_
  ext j
  rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, EuclideanSpace.basisFun_apply]
  exact (spatialGrad_apply (φ : Euc d → ℝ) x j).symm

/-- Smoothness bridge: any smooth species reconstructions and discrete residuals satisfying the
regularity hypotheses of `equilibratedFluxTotalHDiv` yield an instance of
`IsStronglyEquilibratedSpeciesFlux` on bounded open $\Omega \subset \mathbb{R}^d$. -/
theorem isStronglyEquilibratedSpeciesFlux_of_smooth (hs : 0 < s) (hd : 0 < d)
    (hΩ : IsBounded (Ω : Set (Euc d))) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    {u_prev : H01 d Ω} {s_curr : Fin s → H01 d Ω}
    (f_h_fn s_prev_fn : Euc d → ℝ) (meanTrait : Fin s → Euc d)
    (Φ_h_val s_smooth : Fin s → Euc d → ℝ)
    (hs_c1 : ∀ i : Fin s, ContDiff ℝ 1 (s_smooth i))
    (hdiff_flux : ∀ i : Fin s,
      ContDiff ℝ 1 (fun y => matVec (approx.g_h y) (spatialGrad (s_smooth i) y)))
    (hr : ∀ i : Fin s, ContDiff ℝ 1
      (speciesDiscreteResidual c.τ f_h_fn s_prev_fn approx.r_h approx.g_h Φ_h_val s_smooth i))
    (hf_ae : (approx.f_h : Euc d → ℝ) =ᵐ[domainMeasure Ω] f_h_fn)
    (hprev_ae : (h01ValueL u_prev : Euc d → ℝ) =ᵐ[domainMeasure Ω] s_prev_fn)
    (hs_val_ae : ∀ i : Fin s, (h01ValueL (s_curr i) : Euc d → ℝ) =ᵐ[domainMeasure Ω] s_smooth i)
    (hs_grad_ae : ∀ i : Fin s,
      (h01GradL (s_curr i) : Euc d → Euc d) =ᵐ[domainMeasure Ω] spatialGrad (s_smooth i))
    (hΦ_ae : (approx.Φ_h (globalDensityRecH01 Ω s_curr) (globalDensityRecH01 Ω s_curr) :
        Euc d → ℝ) =ᵐ[domainMeasure Ω] fun x => ∑ i : Fin s, Φ_h_val i x) :
    let r_hi := speciesDiscreteResidual c.τ f_h_fn s_prev_fn approx.r_h approx.g_h Φ_h_val s_smooth
    let σ_rem : Fin s → L2Vec d Ω := fun i =>
      (memLp_of_contDiff_on_bounded hΩ (contDiff_remFluxSpecies c.τ meanTrait (hr i))).toLp
        (remFluxSpecies c.τ meanTrait r_hi i)
    let σ_h : HDiv d Ω := equilibratedFluxTotalHDiv c.τ hΩ meanTrait hdiff_flux hr
    IsStronglyEquilibratedSpeciesFlux c approx u_prev s_curr σ_rem σ_h := by
  intro r_hi σ_rem σ_h
  have hs_all_val : ∀ᵐ x ∂domainMeasure Ω, ∀ i : Fin s, h01ValueL (s_curr i) x = s_smooth i x :=
    eventually_all.mpr hs_val_ae
  have hs_all_grad :
      ∀ᵐ x ∂domainMeasure Ω, ∀ i : Fin s, h01GradL (s_curr i) x = spatialGrad (s_smooth i) x :=
    eventually_all.mpr hs_grad_ae
  have hdiv_coe := equilibratedFluxTotalHDiv_div_ae hs hd c.τ_pos.ne' hΩ f_h_fn s_prev_fn
    approx.r_h approx.g_h meanTrait Φ_h_val s_smooth hdiff_flux hr
  have hσ_coe := equilibratedFluxTotalHDiv_field_ae c.τ hΩ meanTrait hdiff_flux hr
  have hrem_coe : ∀ᵐ x ∂domainMeasure Ω, ∀ i : Fin s,
      σ_rem i x = remFluxSpecies c.τ meanTrait r_hi i x :=
    eventually_all.mpr fun i => MemLp.coeFn_toLp _
  refine ⟨?_, ?_⟩
  · filter_upwards [hf_ae, hprev_ae, h01ValueL_globalDensityRecH01_ae Ω s_curr, hs_all_val,
      hΦ_ae, hdiv_coe] with x hfx hpx hglob hsx hΦx hdivx
    rw [cellResidualIntegrand_apply, Pi.zero_apply, hfx, hpx, hglob, hΦx, hdivx]
    have hsum_val : (∑ i : Fin s, h01ValueL (s_curr i) x) = globalDensityRec s_smooth x := by
      rw [globalDensityRec_def]; exact Finset.sum_congr rfl fun i _ => hsx i
    rw [hsum_val]; have hτ := c.τ_pos.ne'; field_simp [hτ]; ring
  · filter_upwards [h01GradL_globalDensityRecH01_ae Ω s_curr, hs_all_grad, hσ_coe, hrem_coe]
      with x hglob hgx hσx hremx
    have hdiff_x : ∀ i : Fin s, DifferentiableAt ℝ (s_smooth i) x := fun i =>
      ((hs_c1 i).differentiable one_ne_zero) x
    have hsum_grad : (∑ i : Fin s, h01GradL (s_curr i) x) =
        spatialGrad (globalDensityRec s_smooth) x := by
      rw [spatialGrad_globalDensityRec hdiff_x]; exact Finset.sum_congr rfl fun i _ => hgx i
    rw [hglob, hsum_grad, hσx,
      matVec_grad_globalDensityRec_add_equilibratedFluxTotal c.τ approx.g_h meanTrait r_hi hdiff_x,
      remFluxTotal_def]
    exact Finset.sum_congr rfl fun i _ => (hremx i).symm

private lemma sqrt_sum_add_sq_le (f g : ι → ℝ) :
    Real.sqrt (∑ K : ι, (f K + g K) ^ 2) ≤
      Real.sqrt (∑ K : ι, f K ^ 2) + Real.sqrt (∑ K : ι, g K ^ 2) := by
  have hcs := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq_eq_abs] at hcs
  have hfg : ∑ K : ι, f K * g K ≤
      Real.sqrt (∑ K : ι, f K ^ 2) * Real.sqrt (∑ K : ι, g K ^ 2) := (le_abs_self _).trans hcs
  have hsq : ∑ K : ι, (f K + g K) ^ 2 ≤
      (Real.sqrt (∑ K : ι, f K ^ 2) + Real.sqrt (∑ K : ι, g K ^ 2)) ^ 2 := by
    have hpt : ∀ K : ι, (f K + g K) ^ 2 = f K ^ 2 + 2 * (f K * g K) + g K ^ 2 := fun _ => by ring
    have hexp : ∑ K : ι, (f K + g K) ^ 2 =
        (∑ K : ι, f K ^ 2) + 2 * (∑ K : ι, f K * g K) + (∑ K : ι, g K ^ 2) := by
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hR : (Real.sqrt (∑ K : ι, f K ^ 2) + Real.sqrt (∑ K : ι, g K ^ 2)) ^ 2 =
        (∑ K : ι, f K ^ 2) + 2 * (Real.sqrt (∑ K : ι, f K ^ 2) * Real.sqrt (∑ K : ι, g K ^ 2)) +
          (∑ K : ι, g K ^ 2) := by
      rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private lemma sqrt_sum_finset_sum_sq_le {α : Type*} (I : Finset α) (f : α → ι → ℝ) :
    Real.sqrt (∑ K : ι, (∑ i ∈ I, f i K) ^ 2) ≤ ∑ i ∈ I, Real.sqrt (∑ K : ι, f i K ^ 2) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    have heq : (∑ K : ι, (∑ i ∈ insert a J, f i K) ^ 2) =
        ∑ K : ι, (f a K + ∑ i ∈ J, f i K) ^ 2 :=
      Finset.sum_congr rfl fun K _ => by rw [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    exact (sqrt_sum_add_sq_le (f a) (fun K => ∑ i ∈ J, f i K)).trans (add_le_add le_rfl ih)

private lemma etaRData_globalDensityRecH01_le (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (K : ι) :
    etaRData mesh c approx (globalDensityRecH01 Ω s_curr) K ≤
      ∑ i : Fin s, etaRDataSpecies mesh c approx s_curr i K := by
  have hmeas := restrict_cell_le mesh K
  have hae : (fun x => (c.r x - approx.r_h x) * h01ValueL (globalDensityRecH01 Ω s_curr) x)
      =ᵐ[volume.restrict (mesh.cell K : Set (Euc d))]
      fun x => ∑ i : Fin s, (c.r x - approx.r_h x) * h01ValueL (s_curr i) x :=
    ((h01ValueL_globalDensityRecH01_ae Ω s_curr).filter_mono (ae_mono hmeas)).mono fun x hx => by
      dsimp only; rw [hx, Finset.mul_sum]
  rw [etaRData_def, cellL2Norm_congr_ae hae]
  have htri := cellL2Norm_finset_sum_le Finset.univ
    (f := fun i x => (c.r x - approx.r_h x) * h01ValueL (s_curr i) x)
    fun i _ => (memLp_r_diff_mul c approx (s_curr i)).mono_measure hmeas
  refine (mul_le_mul_of_nonneg_left htri (mul_nonneg c.τ_pos.le (by positivity))).trans_eq ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (etaRData_def _ _ _ _ _).symm

private lemma etaRDataOrtho_globalDensityRecH01_le (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (K : ι) :
    etaRDataOrtho mesh c approx (globalDensityRecH01 Ω s_curr) K ≤
      ∑ i : Fin s, etaRDataOrthoSpecies mesh c approx s_curr i K := by
  have hmeas := restrict_cell_le mesh K
  have hae : (fun x => (c.r x - approx.r_h x) * h01ValueL (globalDensityRecH01 Ω s_curr) x)
      =ᵐ[volume.restrict (mesh.cell K : Set (Euc d))]
      fun x => ∑ i : Fin s, (c.r x - approx.r_h x) * h01ValueL (s_curr i) x :=
    ((h01ValueL_globalDensityRecH01_ae Ω s_curr).filter_mono (ae_mono hmeas)).mono fun x hx => by
      dsimp only; rw [hx, Finset.mul_sum]
  rw [etaRDataOrtho_def, cellL2Norm_congr_ae hae]
  have htri := cellL2Norm_finset_sum_le Finset.univ
    (f := fun i x => (c.r x - approx.r_h x) * h01ValueL (s_curr i) x)
    fun i _ => (memLp_r_diff_mul c approx (s_curr i)).mono_measure hmeas
  refine (mul_le_mul_of_nonneg_left htri
    (mul_nonneg c.τ_pos.le (oscWeight_nonneg mesh c K))).trans_eq ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (etaRDataOrtho_def _ _ _ _ _).symm

private lemma matVec_finset_sum {α : Type*} (A : Matrix (Fin d) (Fin d) ℝ) (I : Finset α)
    (v : α → Euc d) : matVec A (∑ i ∈ I, v i) = ∑ i ∈ I, matVec A (v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => ext j; simp [matVec_def]
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext j; simp [matVec_def, Matrix.mulVec_add]

private lemma etaG_globalDensityRecH01_le (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (K : ι) :
    etaG mesh c approx (globalDensityRecH01 Ω s_curr) K ≤
      ∑ i : Fin s, etaGSpecies mesh c approx s_curr i K := by
  have hmeas := restrict_cell_le mesh K
  have hae : (fun x => matVec (c.g x - approx.g_h x)
        (h01GradL (globalDensityRecH01 Ω s_curr) x))
      =ᵐ[volume.restrict (mesh.cell K : Set (Euc d))]
      fun x => ∑ i : Fin s, matVec (c.g x - approx.g_h x) (h01GradL (s_curr i) x) :=
    ((h01GradL_globalDensityRecH01_ae Ω s_curr).filter_mono (ae_mono hmeas)).mono fun x hx => by
      dsimp only; rw [hx, matVec_finset_sum]
  have hmem : ∀ i : Fin s,
      MemLp (fun x => matVec (c.g x - approx.g_h x) (h01GradL (s_curr i) x)) 2
        (volume.restrict (mesh.cell K : Set (Euc d))) := fun i => by
    have hdom : MemLp (fun x => matVec (c.g x - approx.g_h x) (h01GradL (s_curr i) x)) 2
        (domainMeasure Ω) := by
      rw [show (fun x => matVec (c.g x - approx.g_h x) (h01GradL (s_curr i) x)) =
        fun x => matVec (c.g x) (h01GradL (s_curr i) x) -
          matVec (approx.g_h x) (h01GradL (s_curr i) x) from
        funext fun _ => matVec_sub_left _ _ _]
      exact (memLp_matVec_of_bound c.g_measurable (fun _ hx ζ => c.norm_matVec_g_le hx ζ)
        (h01GradL (s_curr i))).sub
        (memLp_matVec_of_bound approx.g_h_measurable approx.g_h_bound (h01GradL (s_curr i)))
    exact hdom.mono_measure hmeas
  rw [etaG_def, cellVecL2Norm_congr_ae hae]
  have htri := cellVecL2Norm_finset_sum_le Finset.univ
    (F := fun i x => matVec (c.g x - approx.g_h x) (h01GradL (s_curr i) x))
    fun i _ => hmem i
  refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (etaG_def _ _ _ _ _).symm

private lemma l2Functional_finset_sum {α : Type*} (I : Finset α) (w : α → L2Scalar d Ω) :
    l2Functional (∑ i ∈ I, w i) = ∑ i ∈ I, l2Functional (w i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih => rw [Finset.sum_insert ha, l2Functional_add, ih, Finset.sum_insert ha]

private lemma clm_finset_sum {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] {α : Type*} (L : E →L[ℝ] F) (I : Finset α)
    (u : α → E) : L (∑ i ∈ I, u i) = ∑ i ∈ I, L (u i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih => rw [Finset.sum_insert ha, L.map_add, ih, Finset.sum_insert ha]

private lemma etaPhi_globalDensityRecH01_le (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) :
    etaPhi c a approx (globalDensityRecH01 Ω s_curr) ≤
      ∑ i : Fin s, etaPhiSpecies c a approx s_curr i := by
  let s_h := globalDensityRecH01 Ω s_curr
  have hsh_sum : s_h = ∑ i : Fin s, s_curr i := globalDensityRecH01_def Ω s_curr
  have h1 : a.Φ s_h s_h = ∑ i : Fin s, a.Φ s_h (s_curr i) := by
    refine (congrArg (a.Φ s_h) hsh_sum).trans (clm_finset_sum (a.Φ s_h) Finset.univ s_curr)
  have h2 : l2Functional (approx.Φ_h s_h s_h) =
      ∑ i : Fin s, l2Functional (approx.Φ_h s_h (s_curr i)) := by
    rw [congrArg (approx.Φ_h s_h) hsh_sum, clm_finset_sum (approx.Φ_h s_h) Finset.univ s_curr,
      l2Functional_finset_sum]
  have hlin : a.Φ s_h s_h - l2Functional (approx.Φ_h s_h s_h) =
      ∑ i : Fin s, (a.Φ s_h (s_curr i) - l2Functional (approx.Φ_h s_h (s_curr i))) := by
    rw [h1, h2, Finset.sum_sub_distrib]
  rw [etaPhi_def]
  change c.τ * energyDualNorm c (a.Φ s_h s_h - l2Functional (approx.Φ_h s_h s_h)) ≤ _
  rw [hlin]
  refine (mul_le_mul_of_nonneg_left (energyDualNorm_finset_sum_le c Finset.univ _)
    c.τ_pos.le).trans_eq ?_
  rw [Finset.mul_sum]; rfl

private lemma sum_div_card_fin_eq {s : ℕ} (hs : 0 < s) (x : ℝ) :
    (∑ _i : Fin s, (1 / (s : ℝ)) * x) = x := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hs_ne]

private lemma sqrt_sum_species_triple_le {η_rem η_r η_g : Fin s → ι → ℝ}
    {A : ι → ℝ} (hA0 : ∀ K, 0 ≤ A K)
    (hA_le : ∀ K, A K ≤ (∑ i : Fin s, η_rem i K) + (∑ i : Fin s, η_r i K) +
      (∑ i : Fin s, η_g i K)) :
    Real.sqrt (∑ K : ι, A K ^ 2) ≤
      ∑ i : Fin s, (Real.sqrt (∑ K : ι, η_rem i K ^ 2) + Real.sqrt (∑ K : ι, η_r i K ^ 2) +
        Real.sqrt (∑ K : ι, η_g i K ^ 2)) := by
  have hsq : ∑ K : ι, A K ^ 2 ≤ ∑ K : ι,
      ((∑ i : Fin s, η_rem i K) + (∑ i : Fin s, η_r i K) + (∑ i : Fin s, η_g i K)) ^ 2 :=
    Finset.sum_le_sum fun K _ => pow_le_pow_left₀ (hA0 K) (hA_le K) 2
  have h1 := (Real.sqrt_le_sqrt hsq).trans
    ((sqrt_sum_add_sq_le (fun K => (∑ i : Fin s, η_rem i K) + (∑ i : Fin s, η_r i K))
      (fun K => ∑ i : Fin s, η_g i K)).trans
      (add_le_add (sqrt_sum_add_sq_le _ _) le_rfl))
  have h2 := add_le_add (add_le_add (sqrt_sum_finset_sum_sq_le Finset.univ η_rem)
    (sqrt_sum_finset_sum_sq_le Finset.univ η_r)) (sqrt_sum_finset_sum_sq_le Finset.univ η_g)
  exact h1.trans (h2.trans_eq (by simp only [Finset.sum_add_distrib]))

private lemma energyDualNorm_residual_le_species_sum (hs : 0 < s) (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    {u_prev : H01 d Ω} {s_curr : Fin s → H01 d Ω} {σ_rem : Fin s → L2Vec d Ω}
    {σ_h : HDiv d Ω}
    (heq : IsStronglyEquilibratedSpeciesFlux c approx u_prev s_curr σ_rem σ_h) :
    energyDualNorm c (residualFunctional c a u_prev (globalDensityRecH01 Ω s_curr)) ≤
      ∑ i : Fin s,
        (etaRemSpeciesGlobal mesh c σ_rem i + etaRDataSpeciesGlobal mesh c approx s_curr i +
          etaGSpeciesGlobal mesh c approx s_curr i + etaPhiSpecies c a approx s_curr i +
          (1 / (s : ℝ)) * etaF c approx) := by
  let s_h := globalDensityRecH01 Ω s_curr
  have hbase := energyDualNorm_residualFunctional_le mesh c a approx (heq.isEquilibratedFlux mesh)
  have hK0 : ∀ K, 0 ≤ etaR mesh c approx u_prev s_h (SobolevDiv.HDiv.div σ_h) K +
      etaRData mesh c approx s_h K + etaDF mesh c approx s_h (SobolevDiv.HDiv.field σ_h) K +
      etaG mesh c approx s_h K := fun K =>
    add_nonneg (add_nonneg (add_nonneg (etaR_nonneg _ _ _ _ _ _ K) (etaRData_nonneg _ _ _ _ K))
      (etaDF_nonneg _ _ _ _ _ K)) (etaG_nonneg _ _ _ _ K)
  have hK_le : ∀ K, etaR mesh c approx u_prev s_h (SobolevDiv.HDiv.div σ_h) K +
      etaRData mesh c approx s_h K + etaDF mesh c approx s_h (SobolevDiv.HDiv.field σ_h) K +
      etaG mesh c approx s_h K ≤
      (∑ i : Fin s, etaRemSpeciesLocal mesh c σ_rem i K) +
        (∑ i : Fin s, etaRDataSpecies mesh c approx s_curr i K) +
        (∑ i : Fin s, etaGSpecies mesh c approx s_curr i K) := fun K => by
    have h0 := heq.etaR_eq_zero mesh K
    have hr := etaRData_globalDensityRecH01_le mesh c approx s_curr K
    have hdf := heq.etaDF_le_sum_etaRemSpeciesLocal mesh K
    have hg := etaG_globalDensityRecH01_le mesh c approx s_curr K
    linarith
  have hsqrt := sqrt_sum_species_triple_le hK0 hK_le
  have hphi := etaPhi_globalDensityRecH01_le c a approx s_curr
  have hf := (sum_div_card_fin_eq hs (etaF c approx)).symm
  have htot : (∑ i : Fin s, (etaRemSpeciesGlobal mesh c σ_rem i +
        etaRDataSpeciesGlobal mesh c approx s_curr i +
        etaGSpeciesGlobal mesh c approx s_curr i)) +
      (∑ i : Fin s, etaPhiSpecies c a approx s_curr i) +
      (∑ i : Fin s, (1 / (s : ℝ)) * etaF c approx) =
      ∑ i : Fin s, (etaRemSpeciesGlobal mesh c σ_rem i +
        etaRDataSpeciesGlobal mesh c approx s_curr i +
        etaGSpeciesGlobal mesh c approx s_curr i + etaPhiSpecies c a approx s_curr i +
        (1 / (s : ℝ)) * etaF c approx) := by
    simp only [Finset.sum_add_distrib]
  dsimp only [etaRemSpeciesGlobal, etaRDataSpeciesGlobal, etaGSpeciesGlobal] at htot ⊢
  linarith

/-- **Species-wise a posteriori error bound distinguishing modeling and discretization error
components** (when $s > 0$ and the flux equilibrates against $n^{k-1}$):
$(\vertiii{n^k - s_h^k}_k^2 + \mathcal{J}^k(n^k, s_h^k))^{1/2} \le
\sum_{i=1}^s (\eta_{\mathrm{rem},i}^k + \eta_{r,i}^k + \eta_{g,i}^k + \eta_{\Phi,i}^k +
\frac{1}{s}\eta_{f_h}^k)$. -/
theorem error_components_bound_exact_prev (hs : 0 < s) (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    {n_prev n_curr : H01 d Ω} {s_curr : Fin s → H01 d Ω}
    {σ_rem : Fin s → L2Vec d Ω} {σ_h : HDiv d Ω}
    (hn : IsWeakTimeDiscreteStepSol c a n_prev n_curr)
    (heq : IsStronglyEquilibratedSpeciesFlux c approx n_prev s_curr σ_rem σ_h) :
    Real.sqrt (energyNorm c (n_curr - globalDensityRecH01 Ω s_curr) ^ 2 +
        errorSemiMetric c a n_curr (globalDensityRecH01 Ω s_curr)) ≤
      ∑ i : Fin s,
        (etaRemSpeciesGlobal mesh c σ_rem i + etaRDataSpeciesGlobal mesh c approx s_curr i +
          etaGSpeciesGlobal mesh c approx s_curr i + etaPhiSpecies c a approx s_curr i +
          (1 / (s : ℝ)) * etaF c approx) := by
  have hid := (congrArg Real.sqrt
    (residual_error_identity c a hn (globalDensityRecH01 Ω s_curr)).symm).trans
    (Real.sqrt_sq (energyDualNorm_nonneg c _))
  exact hid.trans_le (energyDualNorm_residual_le_species_sum hs mesh c a approx heq)

/-- **Orthogonality-sharpened species-wise error bound** when $(r^k - r_h^k) s_h^k$ has zero mean
on every mesh element $K \in \mathcal{Z}_h$. -/
theorem error_components_bound_exact_prev_ortho (hs : 0 < s) (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    {n_prev n_curr : H01 d Ω} {s_curr : Fin s → H01 d Ω}
    {σ_rem : Fin s → L2Vec d Ω} {σ_h : HDiv d Ω}
    (hn : IsWeakTimeDiscreteStepSol c a n_prev n_curr)
    (heq : IsStronglyEquilibratedSpeciesFlux c approx n_prev s_curr σ_rem σ_h)
    (horth : ∀ K : ι, ∫ x in (mesh.cell K : Set (Euc d)),
      (c.r x - approx.r_h x) * h01ValueL (globalDensityRecH01 Ω s_curr) x ∂volume = 0) :
    Real.sqrt (energyNorm c (n_curr - globalDensityRecH01 Ω s_curr) ^ 2 +
        errorSemiMetric c a n_curr (globalDensityRecH01 Ω s_curr)) ≤
      ∑ i : Fin s,
        (etaRemSpeciesGlobal mesh c σ_rem i + etaRDataOrthoSpeciesGlobal mesh c approx s_curr i +
          etaGSpeciesGlobal mesh c approx s_curr i + etaPhiSpecies c a approx s_curr i +
          (1 / (s : ℝ)) * etaF c approx) := by
  let s_h := globalDensityRecH01 Ω s_curr
  have hid := (congrArg Real.sqrt (residual_error_identity c a hn s_h).symm).trans
    (Real.sqrt_sq (energyDualNorm_nonneg c _))
  have hbase :=
    energyDualNorm_residualFunctional_le_ortho mesh c a approx (heq.isEquilibratedFlux mesh) horth
  have hK0 : ∀ K, 0 ≤ etaR mesh c approx n_prev s_h (SobolevDiv.HDiv.div σ_h) K +
      etaRDataOrtho mesh c approx s_h K +
      etaDF mesh c approx s_h (SobolevDiv.HDiv.field σ_h) K +
      etaG mesh c approx s_h K := fun K =>
    add_nonneg (add_nonneg (add_nonneg (etaR_nonneg _ _ _ _ _ _ K)
      (etaRDataOrtho_nonneg _ _ _ _ K)) (etaDF_nonneg _ _ _ _ _ K)) (etaG_nonneg _ _ _ _ K)
  have hK_le : ∀ K, etaR mesh c approx n_prev s_h (SobolevDiv.HDiv.div σ_h) K +
      etaRDataOrtho mesh c approx s_h K +
      etaDF mesh c approx s_h (SobolevDiv.HDiv.field σ_h) K + etaG mesh c approx s_h K ≤
      (∑ i : Fin s, etaRemSpeciesLocal mesh c σ_rem i K) +
        (∑ i : Fin s, etaRDataOrthoSpecies mesh c approx s_curr i K) +
        (∑ i : Fin s, etaGSpecies mesh c approx s_curr i K) := fun K => by
    linarith [heq.etaR_eq_zero mesh K, etaRDataOrtho_globalDensityRecH01_le mesh c approx s_curr K,
      heq.etaDF_le_sum_etaRemSpeciesLocal mesh K,
      etaG_globalDensityRecH01_le mesh c approx s_curr K]
  have hsqrt := sqrt_sum_species_triple_le hK0 hK_le
  have hphi := etaPhi_globalDensityRecH01_le c a approx s_curr
  have hf := (sum_div_card_fin_eq hs (etaF c approx)).symm
  have htot : (∑ i : Fin s, (etaRemSpeciesGlobal mesh c σ_rem i +
        etaRDataOrthoSpeciesGlobal mesh c approx s_curr i +
        etaGSpeciesGlobal mesh c approx s_curr i)) +
      (∑ i : Fin s, etaPhiSpecies c a approx s_curr i) +
      (∑ i : Fin s, (1 / (s : ℝ)) * etaF c approx) =
      ∑ i : Fin s, (etaRemSpeciesGlobal mesh c σ_rem i +
        etaRDataOrthoSpeciesGlobal mesh c approx s_curr i +
        etaGSpeciesGlobal mesh c approx s_curr i + etaPhiSpecies c a approx s_curr i +
        (1 / (s : ℝ)) * etaF c approx) := by
    simp only [Finset.sum_add_distrib]
  dsimp only [etaRemSpeciesGlobal, etaRDataOrthoSpeciesGlobal, etaGSpeciesGlobal] at htot ⊢
  linarith

/-- **General single-step species-wise error bound** for flux equilibration against an arbitrary
reconstructed previous-step density $s_h^{k-1} \in X_k$. -/
theorem error_components_bound (hs : 0 < s) (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    {n_prev n_curr s_prev : H01 d Ω} {s_curr : Fin s → H01 d Ω}
    {σ_rem : Fin s → L2Vec d Ω} {σ_h : HDiv d Ω}
    (hn : IsWeakTimeDiscreteStepSol c a n_prev n_curr)
    (heq : IsStronglyEquilibratedSpeciesFlux c approx s_prev s_curr σ_rem σ_h) :
    Real.sqrt (energyNorm c (n_curr - globalDensityRecH01 Ω s_curr) ^ 2 +
        errorSemiMetric c a n_curr (globalDensityRecH01 Ω s_curr)) ≤
      energyDualNorm c (l2PairingFunctional (n_prev - s_prev)) +
        ∑ i : Fin s,
          (etaRemSpeciesGlobal mesh c σ_rem i + etaRDataSpeciesGlobal mesh c approx s_curr i +
            etaGSpeciesGlobal mesh c approx s_curr i + etaPhiSpecies c a approx s_curr i +
            (1 / (s : ℝ)) * etaF c approx) := by
  let s_h := globalDensityRecH01 Ω s_curr
  have hid := (congrArg Real.sqrt (residual_error_identity c a hn s_h).symm).trans
    (Real.sqrt_sq (energyDualNorm_nonneg c _))
  have hsplit : residualFunctional c a n_prev s_h =
      l2PairingFunctional (n_prev - s_prev) + residualFunctional c a s_prev s_h := by
    ext v; simp only [add_apply, residualFunctional_apply, rhsFunctional_apply,
      l2PairingFunctional_apply, map_sub, inner_sub_left]; ring
  linarith [hid, congrArg (energyDualNorm c) hsplit,
    energyDualNorm_add_le c (l2PairingFunctional (n_prev - s_prev))
      (residualFunctional c a s_prev s_h),
    energyDualNorm_residual_le_species_sum hs mesh c a approx heq]

/-- **End-to-end smooth species-wise error bound** combining explicit smooth remainder-flux
equilibration (`remFluxSpecies`) directly with the species-wise error bound. -/
theorem error_components_bound_of_smooth_exact_prev (hs : 0 < s) (hd : 0 < d)
    (hΩ : IsBounded (Ω : Set (Euc d))) (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    {n_prev n_curr : H01 d Ω} {s_curr : Fin s → H01 d Ω}
    (f_h_fn s_prev_fn : Euc d → ℝ) (meanTrait : Fin s → Euc d)
    (Φ_h_val s_smooth : Fin s → Euc d → ℝ)
    (hn : IsWeakTimeDiscreteStepSol c a n_prev n_curr)
    (hs_c1 : ∀ i : Fin s, ContDiff ℝ 1 (s_smooth i))
    (hdiff_flux : ∀ i : Fin s,
      ContDiff ℝ 1 (fun y => matVec (approx.g_h y) (spatialGrad (s_smooth i) y)))
    (hr : ∀ i : Fin s, ContDiff ℝ 1
      (speciesDiscreteResidual c.τ f_h_fn s_prev_fn approx.r_h approx.g_h Φ_h_val s_smooth i))
    (hf_ae : (approx.f_h : Euc d → ℝ) =ᵐ[domainMeasure Ω] f_h_fn)
    (hprev_ae : (h01ValueL n_prev : Euc d → ℝ) =ᵐ[domainMeasure Ω] s_prev_fn)
    (hs_val_ae : ∀ i : Fin s, (h01ValueL (s_curr i) : Euc d → ℝ) =ᵐ[domainMeasure Ω] s_smooth i)
    (hs_grad_ae : ∀ i : Fin s,
      (h01GradL (s_curr i) : Euc d → Euc d) =ᵐ[domainMeasure Ω] spatialGrad (s_smooth i))
    (hΦ_ae : (approx.Φ_h (globalDensityRecH01 Ω s_curr) (globalDensityRecH01 Ω s_curr) :
        Euc d → ℝ) =ᵐ[domainMeasure Ω] fun x => ∑ i : Fin s, Φ_h_val i x) :
    let r_hi := speciesDiscreteResidual c.τ f_h_fn s_prev_fn approx.r_h approx.g_h Φ_h_val s_smooth
    let σ_rem : Fin s → L2Vec d Ω := fun i =>
      (memLp_of_contDiff_on_bounded hΩ (contDiff_remFluxSpecies c.τ meanTrait (hr i))).toLp
        (remFluxSpecies c.τ meanTrait r_hi i)
    Real.sqrt (energyNorm c (n_curr - globalDensityRecH01 Ω s_curr) ^ 2 +
        errorSemiMetric c a n_curr (globalDensityRecH01 Ω s_curr)) ≤
      ∑ i : Fin s,
        (etaRemSpeciesGlobal mesh c σ_rem i + etaRDataSpeciesGlobal mesh c approx s_curr i +
          etaGSpeciesGlobal mesh c approx s_curr i + etaPhiSpecies c a approx s_curr i +
          (1 / (s : ℝ)) * etaF c approx) :=
  error_components_bound_exact_prev hs mesh c a approx hn
    (isStronglyEquilibratedSpeciesFlux_of_smooth hs hd hΩ c approx f_h_fn s_prev_fn meanTrait
      Φ_h_val s_smooth hs_c1 hdiff_flux hr hf_ae hprev_ae hs_val_ae hs_grad_ae hΦ_ae)

/-! ### 3. Speciation event detection criterion -/

/-- Single-species step-$k$ error indicator summand
$\eta_{\mathrm{tot},i}^k := \eta_{\mathrm{rem},i}^k + \eta_{r,i}^k + \eta_{g,i}^k +
\eta_{\Phi,i}^k + \frac{1}{s}\eta_{f_h}^k$. -/
def speciesErrorBound (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω)
    (σ_rem : Fin s → L2Vec d Ω) (i : Fin s) : ℝ :=
  etaRemSpeciesGlobal mesh c σ_rem i + etaRDataSpeciesGlobal mesh c approx s_curr i +
    etaGSpeciesGlobal mesh c approx s_curr i + etaPhiSpecies c a approx s_curr i +
    (1 / (s : ℝ)) * etaF c approx

/-- Total $s$-species computable step-$k$ error bound $\sum_{i=1}^s \eta_{\mathrm{tot},i}^k$. -/
def totalErrorBound (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω)
    (σ_rem : Fin s → L2Vec d Ω) : ℝ :=
  ∑ i : Fin s, speciesErrorBound mesh c a approx s_curr σ_rem i

lemma totalErrorBound_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω) (σ_rem : Fin s → L2Vec d Ω) :
    totalErrorBound mesh c a approx s_curr σ_rem =
      ∑ i : Fin s, speciesErrorBound mesh c a approx s_curr σ_rem i := by rfl

/-- Speciation event detection predicate: triggered when the computable a posteriori error bound
exceeds a prescribed tolerance `tol`. -/
def IsSpeciationDetected (tol : ℝ) (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω) (s_curr : Fin s → H01 d Ω)
    (σ_rem : Fin s → L2Vec d Ω) : Prop :=
  tol < totalErrorBound mesh c a approx s_curr σ_rem

/-- Characterization of `IsSpeciationDetected`. -/
@[simp, grind =] lemma isSpeciationDetected_iff (tol : ℝ) (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    (s_curr : Fin s → H01 d Ω) (σ_rem : Fin s → L2Vec d Ω) :
    IsSpeciationDetected tol mesh c a approx s_curr σ_rem ↔
      tol < totalErrorBound mesh c a approx s_curr σ_rem := by rfl

/-- **Soundness of speciation detection**: whenever $s > 0$, strong species flux equilibration
holds against $n^{k-1}$, and the true step-$k$ PLM–SLM discrepancy exceeds `tol`, the detection
criterion triggers and at least one species $i$ exceeds its equal-share threshold `tol / s`. -/
theorem speciation_detected_of_true_error_gt (hs : 0 < s) (tol : ℝ) (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    {n_prev n_curr : H01 d Ω} {s_curr : Fin s → H01 d Ω}
    {σ_rem : Fin s → L2Vec d Ω} {σ_h : HDiv d Ω}
    (hn : IsWeakTimeDiscreteStepSol c a n_prev n_curr)
    (heq : IsStronglyEquilibratedSpeciesFlux c approx n_prev s_curr σ_rem σ_h)
    (htol : tol < Real.sqrt (energyNorm c (n_curr - globalDensityRecH01 Ω s_curr) ^ 2 +
      errorSemiMetric c a n_curr (globalDensityRecH01 Ω s_curr))) :
    IsSpeciationDetected tol mesh c a approx s_curr σ_rem ∧
      ∃ i : Fin s, tol / (s : ℝ) < speciesErrorBound mesh c a approx s_curr σ_rem i := by
  have hdet : tol < totalErrorBound mesh c a approx s_curr σ_rem :=
    htol.trans_le (error_components_bound_exact_prev hs mesh c a approx hn heq)
  refine ⟨hdet, ?_⟩
  by_contra hall; push Not at hall
  have hsum_le : totalErrorBound mesh c a approx s_curr σ_rem ≤ ∑ _i : Fin s, (tol / (s : ℝ)) :=
    Finset.sum_le_sum fun i _ => hall i
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hs_ne] at hsum_le
  linarith

end Papers.arxiv_2102_04746
