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
public import Papers.arxiv_2102_04746.MeshPoincare
public import Papers.arxiv_2102_04746.TimeDiscreteWellPosed
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Discrete Step Data, Equilibrated Flux Predicate, and Local/Global Error Estimators

Formalizes the data-orthogonality relation of Section 4.1 and the equilibrated-flux and local/global
estimator definitions of Section 4.2 of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils
Christian Stenseth, *Modeling the process of speciation using a multi-scale framework including
error estimates* (`arXiv:2102.04746v2`), under standard Lean axioms. The six-term residual
decomposition and guaranteed a posteriori upper bounds are proved in
`Papers/arxiv-2102.04746/APosteriori.lean`, and the Section 4.2 counterexamples on
$\Omega = (0, 1)^3$ are formalized in `Papers/arxiv-2102.04746/APosterioriErrata.lean`.

## Main declarations

- `l2Functional`, `l2Functional_h01ValueL_eq`, `energyDualNorm_l2Functional_le`: canonical
  embedding $L^2(\Omega) \hookrightarrow H^{-1}(\Omega)$ and step-$k$ dual-norm bound.
- `StepCoeff.norm_matVec_g_le`, `DiscreteStepApprox`, `DiscreteStepApprox.ofExactLinear`,
  `IsCellMeanOrthogonal`, `IsCellL2Orthogonal`: discrete step coefficient approximations and
  cellwise orthogonality on general convex meshes `ConvexMesh`.
- `DensityReconstruction`, `cellResidualIntegrand`, `IsEquilibratedFlux`,
  `IsExactPrevEquilibratedFlux`: reconstructed density and canonical `SobolevDiv.HDiv` flux
  equilibration (`\label{densityrec}`, `\label{fluxequi}`, `\label{ass:hdiv_conform}`,
  `\label{ass:equilibration}`).
- `paperOscWeight`, `paperEtaR`, `paperEtaDF`, `paperEtaRData`, `etaPhi`, `paperEtaG`, `etaF`,
  `oscWeight`, `etaR`, `etaDF`, `etaRData`, `etaRDataOrtho`, `etaG`: literal and $\tau_k$-scaled
  local and global estimators (`\label{def:loc_estimators1}`–`\label{def:loc_estimators2}`).

## Source correspondence

- Section 4.1 (`\label{ortho}`, `M140522R.tex` lines 441–444): `IsCellL2Orthogonal`,
  `IsCellMeanOrthogonal`, `IsCellL2Orthogonal.isCellMeanOrthogonal`,
  `IsCellL2Orthogonal.ae_eq_on_cell`.
- Section 4.2 (`\label{densityrec}`, `\label{fluxequi}`, `\label{ass:hdiv_conform}`,
  `\label{ass:equilibration}`, `M140522R.tex` lines 453–466): `DensityReconstruction`,
  `cellResidualIntegrand`, `IsEquilibratedFlux`, `IsExactPrevEquilibratedFlux`.
- Section 4.2 (`\label{def:loc_estimators1}`–`\label{def:loc_estimators2}`, `M140522R.tex`
  lines 469–492): `paperOscWeight`–`etaG`.

## Formalization notes

- In Section 4.1 (`\label{ortho}`, lines 441–444), full $L^2(\Omega)$ cellwise orthogonality
  forces $\varphi_h = \varphi$ a.e. (`IsCellL2Orthogonal.ae_eq_on_cell`), whereas
  $\mathbb{P}_0(K)$ projection only gives `IsCellMeanOrthogonal`.
- In Section 4.2 (lines 469–552), $\tilde{\omega}_K^k$, $\eta_{\mathrm{DF},K}^k$, and
  $\eta_{g,K}^k$ omit $\tau_k^{-1/2}$; see `Papers/arxiv-2102.04746/APosterioriErrata.lean`.
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746
open MeasureTheory Set Filter TopologicalSpace Bornology Matrix
open scoped Distributions ENNReal InnerProductSpace Topology NNReal Gradient ContDiff

variable {d : ℕ} {Ω : Opens (Euc d)} {ι : Type*} [Fintype ι]

/-! ### 1. Canonical $L^2(\Omega) \hookrightarrow H^{-1}(\Omega)$ embedding `l2Functional` -/
/-- Canonical embedding of $w \in L^2(\Omega)$ into $H^{-1}(\Omega)$ via $v \mapsto (w, v)$. -/
def l2Functional (w : L2Scalar d Ω) : HMinus1 d Ω := (innerSL ℝ w).comp h01ValueL
/-- Definitional unfolding of `l2Functional`. -/
lemma l2Functional_def (w : L2Scalar d Ω) : l2Functional w = (innerSL ℝ w).comp h01ValueL := by rfl
/-- Evaluating `l2Functional w` at $v \in H_0^1(\Omega)$ yields the $L^2(\Omega)$ inner product. -/
@[simp, grind =] lemma l2Functional_apply (w : L2Scalar d Ω) (v : H01 d Ω) :
    l2Functional w v = ⟪w, h01ValueL v⟫_ℝ := by rfl
/-- Integral representation of `l2Functional w v` over $\Omega$. -/
lemma l2Functional_integral (w : L2Scalar d Ω) (v : H01 d Ω) :
    l2Functional w v = ∫ x, w x * h01ValueL v x ∂(domainMeasure Ω) :=
  (L2.inner_def (𝕜 := ℝ) w (h01ValueL v)).trans
    (integral_congr_ae (Eventually.of_forall fun _ => by simp [RCLike.inner_apply, mul_comm]))
/-- `l2Functional` maps zero to zero. -/
@[simp] lemma l2Functional_zero : l2Functional (0 : L2Scalar d Ω) = 0 := by ext v; simp
/-- Additivity of `l2Functional`. -/
lemma l2Functional_add (w₁ w₂ : L2Scalar d Ω) :
    l2Functional (w₁ + w₂) = l2Functional w₁ + l2Functional w₂ := by ext v; simp [inner_add_left]
/-- Subtractivity of `l2Functional`. -/
lemma l2Functional_sub (w₁ w₂ : L2Scalar d Ω) :
    l2Functional (w₁ - w₂) = l2Functional w₁ - l2Functional w₂ := by ext v; simp [inner_sub_left]
/-- Scalar homogeneity of `l2Functional`. -/
lemma l2Functional_smul (a : ℝ) (w : L2Scalar d Ω) :
    l2Functional (a • w) = a • l2Functional w := by ext v; simp [inner_smul_left]
/-- Embedding `h01ValueL u` via `l2Functional` agrees with `l2PairingFunctional u`. -/
lemma l2Functional_h01ValueL_eq (u : H01 d Ω) :
    l2Functional (h01ValueL u) = l2PairingFunctional u := by ext v; simp
/-- Step-$k$ energy dual-norm bound $\vertiii{w}_{k^*} \le \gamma_k^{-1/2} \|w\|_{L^2(\Omega)}$. -/
theorem energyDualNorm_l2Functional_le (c : StepCoeff d Ω) (w : L2Scalar d Ω) :
    energyDualNorm c (l2Functional w) ≤ embeddingConst c * ‖w‖ :=
  energyDualNorm_le_of_forall_le c _ (mul_nonneg (embeddingConst_pos c).le (norm_nonneg _)) fun v =>
    (real_inner_le_norm w (h01ValueL v)).trans ((mul_le_mul_of_nonneg_left
      (norm_h01ValueL_le_embeddingConst_mul_energyNorm c v) (norm_nonneg _)).trans_eq (by ring))

/-! ### 2. Discrete step data `DiscreteStepApprox` and cellwise orthogonality -/
/-- Pointwise Euclidean operator bound $\|g^k(x) \zeta\| \le G_{\max}^k \|\zeta\|$ on $\Omega$. -/
theorem StepCoeff.norm_matVec_g_le (c : StepCoeff d Ω) {x : Euc d} (hx : x ∈ (Ω : Set (Euc d)))
    (ζ : Euc d) : ‖matVec (c.g x) ζ‖ ≤ c.G_max * ‖ζ‖ := by
  let w := matVec (c.g x) ζ
  by_cases hw : w = 0
  · change ‖w‖ ≤ _; rw [hw, norm_zero]; exact mul_nonneg c.G_max_pos.le (norm_nonneg ζ)
  · refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hw)
    calc ‖w‖ * ‖w‖ = w ⬝ᵥ ((c.g x).mulVec ζ) := by
          rw [← sq, ← real_inner_self_eq_norm_sq, inner_matVec_eq_dotProduct]
      _ ≤ (c.G_max * ‖ζ‖) * ‖w‖ := ((le_abs_self _).trans (c.g_upper x hx w ζ)).trans_eq (by ring)

/-- Discrete approximations $(r_h^k, g_h^k, f_h^k, \Phi_h^k)$ of the step-$k$ data. -/
structure DiscreteStepApprox (d : ℕ) (Ω : Opens (Euc d)) where
  /-- Discrete growth-rate approximation $r_h^k$. -/ r_h : Euc d → ℝ
  /-- Pointwise bound $R_{h, \max}^k \ge 0$ for $r_h^k$. -/ R_h_max : ℝ
  /-- Non-negativity $R_{h, \max}^k \ge 0$. -/ R_h_max_nonneg : 0 ≤ R_h_max
  /-- Measurability of $r_h^k$. -/ r_h_measurable : AEStronglyMeasurable r_h (domainMeasure Ω)
  /-- Pointwise bound $|r_h^k(x)| \le R_{h, \max}^k$ on $\Omega$. -/
  r_h_bound : ∀ x ∈ (Ω : Set (Euc d)), |r_h x| ≤ R_h_max
  /-- Discrete diffusion tensor $g_h^k$. -/ g_h : Euc d → Matrix (Fin d) (Fin d) ℝ
  /-- Operator-norm bound $G_{h, \max}^k \ge 0$ for $g_h^k$. -/ G_h_max : ℝ
  /-- Non-negativity $G_{h, \max}^k \ge 0$. -/ G_h_max_nonneg : 0 ≤ G_h_max
  /-- Measurability of $g_h^k$. -/ g_h_measurable : AEStronglyMeasurable g_h (domainMeasure Ω)
  /-- Pointwise operator bound $\|g_h^k(x) \zeta\| \le G_{h, \max}^k \|\zeta\|$ on $\Omega$. -/
  g_h_bound : ∀ x ∈ (Ω : Set (Euc d)), ∀ ζ : Euc d, ‖matVec (g_h x) ζ‖ ≤ G_h_max * ‖ζ‖
  /-- Discrete source approximation $f_h^k \in L^2(\Omega)$. -/ f_h : L2Scalar d Ω
  /-- Discrete interaction operator $\Phi_h^k$. -/ Φ_h : H01 d Ω → (H01 d Ω →L[ℝ] L2Scalar d Ω)

/-- Canonical `DiscreteStepApprox` with exact $(r^k, g^k)$ and $\Phi_h^k = 0$. -/
def DiscreteStepApprox.ofExactLinear (c : StepCoeff d Ω) (f_h : L2Scalar d Ω) :
    DiscreteStepApprox d Ω :=
  { r_h := c.r, R_h_max := c.R_max, R_h_max_nonneg := c.R_max_nonneg,
    r_h_measurable := c.r_measurable, r_h_bound := c.r_bound, g_h := c.g, G_h_max := c.G_max,
    G_h_max_nonneg := c.G_max_pos.le, g_h_measurable := c.g_measurable,
    g_h_bound := fun _ hx ζ => c.norm_matVec_g_le hx ζ, f_h := f_h, Φ_h := fun _ => 0 }
/-- Growth-rate field of `DiscreteStepApprox.ofExactLinear`. -/
@[simp] lemma DiscreteStepApprox.ofExactLinear_r_h (c : StepCoeff d Ω) (f_h : L2Scalar d Ω) :
    (DiscreteStepApprox.ofExactLinear c f_h).r_h = c.r := by rfl
/-- Diffusion-tensor field of `DiscreteStepApprox.ofExactLinear`. -/
@[simp] lemma DiscreteStepApprox.ofExactLinear_g_h (c : StepCoeff d Ω) (f_h : L2Scalar d Ω) :
    (DiscreteStepApprox.ofExactLinear c f_h).g_h = c.g := by rfl
/-- Source field of `DiscreteStepApprox.ofExactLinear`. -/
@[simp] lemma DiscreteStepApprox.ofExactLinear_f_h (c : StepCoeff d Ω) (f_h : L2Scalar d Ω) :
    (DiscreteStepApprox.ofExactLinear c f_h).f_h = f_h := by rfl
/-- Interaction field of `DiscreteStepApprox.ofExactLinear` evaluated at $(u, v)$. -/
@[simp] lemma DiscreteStepApprox.ofExactLinear_Φ_h_apply (c : StepCoeff d Ω) (f_h : L2Scalar d Ω)
    (u v : H01 d Ω) : (DiscreteStepApprox.ofExactLinear c f_h).Φ_h u v = 0 := by rfl

/-- Restricted Lebesgue measure on mesh cell $K$ is dominated by `domainMeasure Ω`. -/
lemma restrict_cell_le (mesh : ConvexMesh d Ω ι) (K : ι) :
    volume.restrict (mesh.cell K : Set (Euc d)) ≤ domainMeasure Ω :=
  Measure.restrict_mono (SetLike.coe_subset_coe.mpr (mesh.cell_le K)) le_rfl

/-- Elementwise $\mathbb{P}_0(K)$ mean-value orthogonality $\int_K (\varphi_h - \varphi) = 0$. -/
def IsCellMeanOrthogonal (mesh : ConvexMesh d Ω ι) (φ_h φ : Euc d → ℝ) : Prop :=
  ∀ K : ι, ∫ x in (mesh.cell K : Set (Euc d)), (φ_h x - φ x) ∂volume = 0
/-- Definitional unfolding of `IsCellMeanOrthogonal`. -/
lemma isCellMeanOrthogonal_def (mesh : ConvexMesh d Ω ι) (φ_h φ : Euc d → ℝ) :
    IsCellMeanOrthogonal mesh φ_h φ ↔
      ∀ K : ι, ∫ x in (mesh.cell K : Set (Euc d)), (φ_h x - φ x) ∂volume = 0 := by rfl
/-- Full $L^2(\Omega)$ cellwise orthogonality $(\varphi_h - \varphi, v)_K = 0$ for all $v$. -/
def IsCellL2Orthogonal (mesh : ConvexMesh d Ω ι) (φ_h φ : Euc d → ℝ) : Prop :=
  ∀ K : ι, ∀ v : L2Scalar d Ω,
    ∫ x in (mesh.cell K : Set (Euc d)), (φ_h x - φ x) * v x ∂volume = 0
/-- Full $L^2(\Omega)$ cell orthogonality implies $\mathbb{P}_0(K)$ cell-mean orthogonality. -/
theorem IsCellL2Orthogonal.isCellMeanOrthogonal {mesh : ConvexMesh d Ω ι} {φ_h φ : Euc d → ℝ}
    (h : IsCellL2Orthogonal mesh φ_h φ) : IsCellMeanOrthogonal mesh φ_h φ := fun K => by
  set s : Set (Euc d) := (mesh.cell K : Set (Euc d))
  have hs : MeasurableSet s := (mesh.cell K).isOpen.measurableSet
  have hμs : (domainMeasure Ω) s ≠ (⊤ : ℝ≥0∞) := by
    rw [Measure.restrict_apply hs]
    exact ne_top_of_le_ne_top (mesh.volume_cell_ne_top K) (measure_mono inter_subset_left)
  let v : L2Scalar d Ω := MeasureTheory.indicatorConstLp 2 hs hμs (1 : ℝ)
  have hv_ae : (v : Euc d → ℝ) =ᵐ[volume.restrict s] fun _ => (1 : ℝ) :=
    (MeasureTheory.indicatorConstLp_coeFn.filter_mono (ae_mono (restrict_cell_le mesh K))).trans
      ((ae_restrict_mem hs).mono fun _ hx => Set.indicator_of_mem hx _)
  exact (integral_congr_ae (hv_ae.mono fun _ hx => by dsimp only at hx ⊢; rw [hx, mul_one])).trans
    (h K v)
/-- Full $L^2(\Omega)$ cell orthogonality of an $L^2(\Omega)$ difference forces a.e. equality. -/
theorem IsCellL2Orthogonal.ae_eq_on_cell {mesh : ConvexMesh d Ω ι} {φ_h φ : Euc d → ℝ}
    (hdiff : MemLp (fun x => φ_h x - φ x) 2 (domainMeasure Ω))
    (h : IsCellL2Orthogonal mesh φ_h φ) (K : ι) :
    φ_h =ᵐ[volume.restrict (mesh.cell K : Set (Euc d))] φ := by
  set s : Set (Euc d) := (mesh.cell K : Set (Euc d)); have hmeas := restrict_cell_le mesh K
  have hv_ae : (hdiff.toLp (fun x => φ_h x - φ x) : Euc d → ℝ) =ᵐ[volume.restrict s]
      fun x => φ_h x - φ x := hdiff.coeFn_toLp.filter_mono (ae_mono hmeas)
  have hint0 : ∫ x in s, (φ_h x - φ x) ^ 2 ∂volume = 0 :=
    (integral_congr_ae (hv_ae.mono fun _ hx => by dsimp only at hx ⊢; rw [hx, sq])).symm.trans
      (h K (hdiff.toLp _))
  exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    (hdiff.mono_measure hmeas).integrable_sq).mp hint0).mono fun _ hx =>
      sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-! ### 3. Density reconstructions, cell residuals, and equilibrated fluxes -/
/-- Reconstructed step-$k$ population density $s_h^k \in X_k = H_0^1(\Omega)$. -/
abbrev DensityReconstruction (d : ℕ) (Ω : Opens (Euc d)) := H01 d Ω
/-- Pointwise interior residual integrand $R_h^k$ on $\Omega$. -/
def cellResidualIntegrand (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (u_prev s_curr : H01 d Ω) (divσ_h : L2Scalar d Ω) (x : Euc d) : ℝ :=
  c.τ * approx.f_h x + h01ValueL u_prev x - (1 - c.τ * approx.r_h x) * h01ValueL s_curr x -
    c.τ * approx.Φ_h s_curr s_curr x - c.τ * divσ_h x
/-- Definitional unfolding of `cellResidualIntegrand`. -/
lemma cellResidualIntegrand_def (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (u_prev s_curr : H01 d Ω) (divσ_h : L2Scalar d Ω) :
    cellResidualIntegrand c approx u_prev s_curr divσ_h = fun x =>
      c.τ * approx.f_h x + h01ValueL u_prev x - (1 - c.τ * approx.r_h x) * h01ValueL s_curr x -
        c.τ * approx.Φ_h s_curr s_curr x - c.τ * divσ_h x := by rfl
/-- Pointwise evaluation of `cellResidualIntegrand`. -/
@[simp, grind =] lemma cellResidualIntegrand_apply (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (u_prev s_curr : H01 d Ω) (divσ_h : L2Scalar d Ω)
    (x : Euc d) : cellResidualIntegrand c approx u_prev s_curr divσ_h x =
      c.τ * approx.f_h x + h01ValueL u_prev x - (1 - c.τ * approx.r_h x) * h01ValueL s_curr x -
        c.τ * approx.Φ_h s_curr s_curr x - c.τ * divσ_h x := by rfl

private lemma memLp_bdd_mul_scalar {b : Euc d → ℝ} {C : ℝ}
    (hb_meas : AEStronglyMeasurable b (domainMeasure Ω))
    (hb : ∀ x ∈ (Ω : Set (Euc d)), |b x| ≤ C) (u : L2Scalar d Ω) :
    MemLp (fun x => b x * u x) 2 (domainMeasure Ω) :=
  (Lp.memLp u).of_le_mul (hb_meas.mul (Lp.aestronglyMeasurable u))
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => by
      rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _))
/-- Square-integrability of $(1 - \tau_k r_h^k) s_h^k$ on $\Omega$. -/
lemma memLp_reaction_approx (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) :
    MemLp (fun x => (1 - c.τ * approx.r_h x) * h01ValueL s_curr x) 2 (domainMeasure Ω) :=
  memLp_bdd_mul_scalar (b := fun x => 1 - c.τ * approx.r_h x) (C := 1 + c.τ * approx.R_h_max)
    (aestronglyMeasurable_const.sub (approx.r_h_measurable.const_mul c.τ))
    (fun x hx => (abs_sub _ _).trans (by
      rw [abs_one, abs_mul, abs_of_nonneg c.τ_pos.le]; nlinarith [approx.r_h_bound x hx, c.τ_pos]))
    (h01ValueL s_curr)
/-- Square-integrability of $(r^k - r_h^k) s_h^k$ on $\Omega$. -/
lemma memLp_r_diff_mul (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω) (s_curr : H01 d Ω) :
    MemLp (fun x => (c.r x - approx.r_h x) * h01ValueL s_curr x) 2 (domainMeasure Ω) :=
  memLp_bdd_mul_scalar (b := fun x => c.r x - approx.r_h x) (C := c.R_max + approx.R_h_max)
    (c.r_measurable.sub approx.r_h_measurable)
    (fun x hx => (abs_sub _ _).trans (add_le_add (c.r_bound x hx) (approx.r_h_bound x hx)))
    (h01ValueL s_curr)
/-- Square-integrability of $M(x) W(x)$ for a uniformly operator-bounded matrix field $M$. -/
lemma memLp_matVec_of_bound {M : Euc d → Matrix (Fin d) (Fin d) ℝ} {C : ℝ}
    (hM : AEStronglyMeasurable M (domainMeasure Ω))
    (hb : ∀ x ∈ (Ω : Set (Euc d)), ∀ ζ : Euc d, ‖matVec (M x) ζ‖ ≤ C * ‖ζ‖) (W : L2Vec d Ω) :
    MemLp (fun x => matVec (M x) (W x)) 2 (domainMeasure Ω) := by
  have hcont : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × Euc d => matVec p.1 p.2) := by
    rw [show (fun p : Matrix (Fin d) (Fin d) ℝ × Euc d => matVec p.1 p.2) =
      (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) ∘ fun p i => ∑ j : Fin d, p.1 i j * p.2 j by
      ext p i; simp [matVec_def, Matrix.mulVec, dotProduct]]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => by fun_prop)
  exact (Lp.memLp W).of_le_mul
    (hcont.comp_aestronglyMeasurable (hM.prodMk (Lp.aestronglyMeasurable W)))
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hb x hx (W x))
/-- Square-integrability of $(g_h^k - g^k) W$ on $\Omega$. -/
lemma memLp_matVec_diff (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (W : L2Vec d Ω) : MemLp (fun x => matVec (approx.g_h x - c.g x) (W x)) 2 (domainMeasure Ω) := by
  rw [show (fun x => matVec (approx.g_h x - c.g x) (W x)) =
    fun x => matVec (approx.g_h x) (W x) - matVec (c.g x) (W x) from
    funext fun _ => matVec_sub_left _ _ _]
  exact (memLp_matVec_of_bound approx.g_h_measurable approx.g_h_bound W).sub
    (memLp_matVec_of_bound c.g_measurable (fun _ hx ζ => c.norm_matVec_g_le hx ζ) W)
/-- Integrability of the pointwise inner product of two $L^2(\mu; \mathbb{R}^d)$ fields. -/
lemma integrable_inner_of_memLp {μ : Measure (Euc d)} {F G : Euc d → Euc d}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun x => ⟪F x, G x⟫_ℝ) μ :=
  Integrable.mono' (hF.norm.integrable_mul hG.norm)
    (hF.aestronglyMeasurable.inner hG.aestronglyMeasurable)
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm (F x) _))

/-- Square-integrability of `cellResidualIntegrand` on $\Omega$. -/
theorem memLp_cellResidualIntegrand (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (u_prev s_curr : H01 d Ω) (divσ_h : L2Scalar d Ω) :
    MemLp (cellResidualIntegrand c approx u_prev s_curr divσ_h) 2 (domainMeasure Ω) :=
  ((((Lp.memLp approx.f_h).const_mul c.τ).add (Lp.memLp (h01ValueL u_prev))).sub
    (memLp_reaction_approx c approx s_curr)).sub
    ((Lp.memLp (approx.Φ_h s_curr s_curr)).const_mul c.τ) |>.sub ((Lp.memLp divσ_h).const_mul c.τ)
/-- Square-integrability of `cellResidualIntegrand` restricted to any convex mesh cell $K$. -/
theorem memLp_cellResidualIntegrand_cell (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (u_prev s_curr : H01 d Ω) (divσ_h : L2Scalar d Ω) (K : ι) :
    MemLp (cellResidualIntegrand c approx u_prev s_curr divσ_h) 2
      (volume.restrict (mesh.cell K : Set (Euc d))) :=
  (memLp_cellResidualIntegrand c approx u_prev s_curr divσ_h).mono_measure (restrict_cell_le mesh K)

/-- Equilibrated flux condition for $\boldsymbol{\sigma}_h^k \in \mathbf{H}(\mathrm{div}, \Omega)$
balanced cellwise against $s_h^{k-1}$. -/
def IsEquilibratedFlux (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_prev s_curr : H01 d Ω) (σ_h : HDiv d Ω) : Prop :=
  ∀ K : ι, ∫ x in (mesh.cell K : Set (Euc d)), c.τ * SobolevDiv.HDiv.div σ_h x ∂volume =
    ∫ x in (mesh.cell K : Set (Euc d)),
      (c.τ * approx.f_h x + h01ValueL s_prev x -
        (1 - c.τ * approx.r_h x) * h01ValueL s_curr x - c.τ * approx.Φ_h s_curr s_curr x) ∂volume
/-- Definitional unfolding of `IsEquilibratedFlux`. -/
lemma isEquilibratedFlux_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_prev s_curr : H01 d Ω) (σ_h : HDiv d Ω) :
    IsEquilibratedFlux mesh c approx s_prev s_curr σ_h ↔
      ∀ K : ι, ∫ x in (mesh.cell K : Set (Euc d)), c.τ * SobolevDiv.HDiv.div σ_h x ∂volume =
        ∫ x in (mesh.cell K : Set (Euc d)),
          (c.τ * approx.f_h x + h01ValueL s_prev x -
            (1 - c.τ * approx.r_h x) * h01ValueL s_curr x -
            c.τ * approx.Φ_h s_curr s_curr x) ∂volume := by rfl
/-- Cellwise equilibration implies zero mean of `cellResidualIntegrand` on every mesh element. -/
theorem IsEquilibratedFlux.setIntegral_cellResidualIntegrand_eq_zero {mesh : ConvexMesh d Ω ι}
    {c : StepCoeff d Ω} {approx : DiscreteStepApprox d Ω} {s_prev s_curr : H01 d Ω}
    {σ_h : HDiv d Ω} (h : IsEquilibratedFlux mesh c approx s_prev s_curr σ_h) (K : ι) :
    ∫ x in (mesh.cell K : Set (Euc d)),
      cellResidualIntegrand c approx s_prev s_curr (SobolevDiv.HDiv.div σ_h) x ∂volume = 0 := by
  set s : Set (Euc d) := (mesh.cell K : Set (Euc d)); have hmeas := restrict_cell_le mesh K
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (mesh.volume_cell_ne_top K).lt_top⟩
  have h1 : Integrable (fun x => c.τ * approx.f_h x + h01ValueL s_prev x -
      (1 - c.τ * approx.r_h x) * h01ValueL s_curr x - c.τ * approx.Φ_h s_curr s_curr x)
      (volume.restrict s) :=
    ((((((Lp.memLp approx.f_h).const_mul c.τ).add (Lp.memLp (h01ValueL s_prev))).sub
      (memLp_reaction_approx c approx s_curr)).sub
      ((Lp.memLp (approx.Φ_h s_curr s_curr)).const_mul c.τ)).mono_measure hmeas).integrable
      one_le_two
  have h2 : Integrable (fun x => c.τ * SobolevDiv.HDiv.div σ_h x) (volume.restrict s) :=
    (((Lp.memLp (SobolevDiv.HDiv.div σ_h)).const_mul c.τ).mono_measure hmeas).integrable one_le_two
  exact (integral_sub h1 h2).trans (by rw [← h K, sub_self])
/-- Equilibrated flux balanced cellwise against the exact previous-step density $n^{k-1}$. -/
abbrev IsExactPrevEquilibratedFlux (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (n_prev s_curr : H01 d Ω) (σ_h : HDiv d Ω) : Prop :=
  IsEquilibratedFlux mesh c approx n_prev s_curr σ_h

/-! ### 4. Weights and local/global oscillation and residual estimators -/
/-- Literal element weight $\tilde{\omega}_K^k := \min(\gamma_k^{-1/2}, G_k^{-1/2} h_K / \pi)$. -/
def paperOscWeight (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (K : ι) : ℝ :=
  min (1 / Real.sqrt c.γ) ((1 / Real.sqrt c.G) * (mesh.elemDiam K / Real.pi))
lemma paperOscWeight_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (K : ι) :
    paperOscWeight mesh c K =
      min (1 / Real.sqrt c.γ) ((1 / Real.sqrt c.G) * (mesh.elemDiam K / Real.pi)) := by rfl
/-- Literal local residual estimator $\eta_{\mathrm{R}, K}^k$ with `paperOscWeight`. -/
def paperEtaR (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (n_prev s_curr : H01 d Ω) (divσ_h : L2Scalar d Ω) (K : ι) : ℝ :=
  paperOscWeight mesh c K *
    cellL2Norm (mesh.cell K) (cellResidualIntegrand c approx n_prev s_curr divσ_h)
lemma paperEtaR_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (n_prev s_curr : H01 d Ω) (divσ_h : L2Scalar d Ω) (K : ι) :
    paperEtaR mesh c approx n_prev s_curr divσ_h K = paperOscWeight mesh c K *
      cellL2Norm (mesh.cell K) (cellResidualIntegrand c approx n_prev s_curr divσ_h) := by rfl
/-- Literal diffusive-flux estimator $\tau_k G_k^{-1/2} \|g_h^k \nabla s_h^k +
\boldsymbol{\sigma}_h^k\|_K$. -/
def paperEtaDF (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (σ_h : L2Vec d Ω) (K : ι) : ℝ :=
  c.τ * (1 / Real.sqrt c.G) *
    cellVecL2Norm (mesh.cell K) (fun x => matVec (approx.g_h x) (h01GradL s_curr x) + σ_h x)
lemma paperEtaDF_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (σ_h : L2Vec d Ω) (K : ι) : paperEtaDF mesh c approx s_curr σ_h K =
      c.τ * (1 / Real.sqrt c.G) *
        cellVecL2Norm (mesh.cell K) (fun x => matVec (approx.g_h x) (h01GradL s_curr x) + σ_h x) :=
  by rfl
/-- Literal $r$-data oscillation estimator $\tau_k \tilde{\omega}_K^k \|(r^k - r_h^k) s_h^k\|_K$. -/
def paperEtaRData (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (K : ι) : ℝ :=
  c.τ * paperOscWeight mesh c K *
    cellL2Norm (mesh.cell K) (fun x => (c.r x - approx.r_h x) * h01ValueL s_curr x)
lemma paperEtaRData_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : H01 d Ω) (K : ι) :
    paperEtaRData mesh c approx s_curr K = c.τ * paperOscWeight mesh c K *
      cellL2Norm (mesh.cell K) (fun x => (c.r x - approx.r_h x) * h01ValueL s_curr x) := by rfl
/-- Global $\Phi$-data oscillation estimator $\eta_{\Phi_h}^k$. -/
def etaPhi (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) : ℝ :=
  c.τ * energyDualNorm c (a.Φ s_curr s_curr - l2Functional (approx.Φ_h s_curr s_curr))
lemma etaPhi_def (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) : etaPhi c a approx s_curr =
      c.τ * energyDualNorm c (a.Φ s_curr s_curr - l2Functional (approx.Φ_h s_curr s_curr)) := by rfl
/-- Literal $g$-data oscillation estimator $\tau_k G_k^{-1/2} \|(g^k - g_h^k) \nabla s_h^k\|_K$. -/
def paperEtaG (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (K : ι) : ℝ :=
  c.τ * (1 / Real.sqrt c.G) *
    cellVecL2Norm (mesh.cell K) (fun x => matVec (c.g x - approx.g_h x) (h01GradL s_curr x))
lemma paperEtaG_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (K : ι) : paperEtaG mesh c approx s_curr K =
      c.τ * (1 / Real.sqrt c.G) *
        cellVecL2Norm (mesh.cell K) (fun x => matVec (c.g x - approx.g_h x) (h01GradL s_curr x)) :=
  by rfl
/-- Global $f$-data oscillation estimator $\eta_{f_h}^k := \tau_k \vertiii{f^k - f_h^k}_{k^*}$. -/
def etaF (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω) : ℝ :=
  c.τ * energyDualNorm c (c.f - l2Functional approx.f_h)
lemma etaF_def (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω) :
    etaF c approx = c.τ * energyDualNorm c (c.f - l2Functional approx.f_h) := by rfl
/-- Consistent weight $\omega_K^k := \min(\gamma_k^{-1/2}, (\tau_k G_k)^{-1/2} h_K / \pi)$. -/
def oscWeight (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (K : ι) : ℝ :=
  min (1 / Real.sqrt c.γ) ((1 / Real.sqrt (c.τ * c.G)) * (mesh.elemDiam K / Real.pi))
lemma oscWeight_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (K : ι) :
    oscWeight mesh c K =
      min (1 / Real.sqrt c.γ) ((1 / Real.sqrt (c.τ * c.G)) * (mesh.elemDiam K / Real.pi)) := by
  rfl
/-- Repaired local residual estimator $\eta_{\mathrm{R}, K}^k := \omega_K^k \|R_h^k\|_K$. -/
def etaR (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_prev s_curr : H01 d Ω) (divσ_h : L2Scalar d Ω) (K : ι) : ℝ :=
  oscWeight mesh c K *
    cellL2Norm (mesh.cell K) (cellResidualIntegrand c approx s_prev s_curr divσ_h)
lemma etaR_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_prev s_curr : H01 d Ω) (divσ_h : L2Scalar d Ω) (K : ι) :
    etaR mesh c approx s_prev s_curr divσ_h K = oscWeight mesh c K *
      cellL2Norm (mesh.cell K) (cellResidualIntegrand c approx s_prev s_curr divσ_h) := by rfl
/-- Repaired diffusive-flux estimator $\tau_k^{1/2} G_k^{-1/2} \|g_h^k \nabla s_h^k +
\boldsymbol{\sigma}_h^k\|_K$. -/
def etaDF (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (σ_h : L2Vec d Ω) (K : ι) : ℝ :=
  Real.sqrt c.τ * (1 / Real.sqrt c.G) *
    cellVecL2Norm (mesh.cell K) (fun x => matVec (approx.g_h x) (h01GradL s_curr x) + σ_h x)
lemma etaDF_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (σ_h : L2Vec d Ω) (K : ι) : etaDF mesh c approx s_curr σ_h K =
      Real.sqrt c.τ * (1 / Real.sqrt c.G) *
        cellVecL2Norm (mesh.cell K) (fun x => matVec (approx.g_h x) (h01GradL s_curr x) + σ_h x) :=
  by rfl
/-- Unconditional $r$-data estimator $\tau_k \gamma_k^{-1/2} \|(r^k - r_h^k) s_h^k\|_K$. -/
def etaRData (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (K : ι) : ℝ :=
  c.τ * (1 / Real.sqrt c.γ) *
    cellL2Norm (mesh.cell K) (fun x => (c.r x - approx.r_h x) * h01ValueL s_curr x)
lemma etaRData_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (K : ι) : etaRData mesh c approx s_curr K = c.τ * (1 / Real.sqrt c.γ) *
      cellL2Norm (mesh.cell K) (fun x => (c.r x - approx.r_h x) * h01ValueL s_curr x) := by rfl
/-- Orthogonality-sharpened $r$-data estimator $\tau_k \omega_K^k \|(r^k - r_h^k) s_h^k\|_K$. -/
def etaRDataOrtho (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (K : ι) : ℝ :=
  c.τ * oscWeight mesh c K *
    cellL2Norm (mesh.cell K) (fun x => (c.r x - approx.r_h x) * h01ValueL s_curr x)
lemma etaRDataOrtho_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : H01 d Ω) (K : ι) :
    etaRDataOrtho mesh c approx s_curr K = c.τ * oscWeight mesh c K *
      cellL2Norm (mesh.cell K) (fun x => (c.r x - approx.r_h x) * h01ValueL s_curr x) := by rfl
/-- Repaired $g$-data estimator $\tau_k^{1/2} G_k^{-1/2} \|(g^k - g_h^k) \nabla s_h^k\|_K$. -/
def etaG (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (K : ι) : ℝ :=
  Real.sqrt c.τ * (1 / Real.sqrt c.G) *
    cellVecL2Norm (mesh.cell K) (fun x => matVec (c.g x - approx.g_h x) (h01GradL s_curr x))
lemma etaG_def (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (K : ι) : etaG mesh c approx s_curr K = Real.sqrt c.τ * (1 / Real.sqrt c.G) *
      cellVecL2Norm (mesh.cell K) (fun x => matVec (c.g x - approx.g_h x) (h01GradL s_curr x)) :=
  by rfl

lemma paperOscWeight_nonneg (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (K : ι) :
    0 ≤ paperOscWeight mesh c K :=
  le_min (by positivity) (mul_nonneg (by positivity)
    (div_nonneg (mesh.elemDiam_nonneg K) Real.pi_pos.le))
lemma oscWeight_nonneg (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (K : ι) :
    0 ≤ oscWeight mesh c K :=
  le_min (by positivity) (mul_nonneg (by positivity)
    (div_nonneg (mesh.elemDiam_nonneg K) Real.pi_pos.le))
lemma etaR_nonneg (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_prev s_curr : H01 d Ω) (divσ_h : L2Scalar d Ω) (K : ι) :
    0 ≤ etaR mesh c approx s_prev s_curr divσ_h K :=
  mul_nonneg (oscWeight_nonneg mesh c K) (cellL2Norm_nonneg _ _)
lemma etaDF_nonneg (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (σ_h : L2Vec d Ω) (K : ι) : 0 ≤ etaDF mesh c approx s_curr σ_h K :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (cellVecL2Norm_nonneg _ _)
lemma etaRData_nonneg (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : H01 d Ω) (K : ι) :
    0 ≤ etaRData mesh c approx s_curr K :=
  mul_nonneg (mul_nonneg c.τ_pos.le (by positivity)) (cellL2Norm_nonneg _ _)
lemma etaRDataOrtho_nonneg (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : H01 d Ω) (K : ι) :
    0 ≤ etaRDataOrtho mesh c approx s_curr K :=
  mul_nonneg (mul_nonneg c.τ_pos.le (oscWeight_nonneg mesh c K)) (cellL2Norm_nonneg _ _)
lemma etaRDataOrtho_le_etaRData (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (approx : DiscreteStepApprox d Ω) (s_curr : H01 d Ω) (K : ι) :
    etaRDataOrtho mesh c approx s_curr K ≤ etaRData mesh c approx s_curr K :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left _ _) c.τ_pos.le) (cellL2Norm_nonneg _ _)
lemma etaPhi_nonneg (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) : 0 ≤ etaPhi c a approx s_curr :=
  mul_nonneg c.τ_pos.le (energyDualNorm_nonneg c _)
lemma etaG_nonneg (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω)
    (s_curr : H01 d Ω) (K : ι) : 0 ≤ etaG mesh c approx s_curr K :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (cellVecL2Norm_nonneg _ _)
lemma etaF_nonneg (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω) : 0 ≤ etaF c approx :=
  mul_nonneg c.τ_pos.le (energyDualNorm_nonneg c _)
/-- At unit time step $\tau_k = 1$, `oscWeight` agrees with `paperOscWeight`. -/
@[simp] lemma oscWeight_eq_paperOscWeight_of_τ_eq_one (mesh : ConvexMesh d Ω ι) {c : StepCoeff d Ω}
    (hτ : c.τ = 1) (K : ι) : oscWeight mesh c K = paperOscWeight mesh c K := by
  simp [oscWeight, paperOscWeight, hτ]
/-- At unit time step $\tau_k = 1$, `etaR` agrees with `paperEtaR`. -/
@[simp] lemma etaR_eq_paperEtaR_of_τ_eq_one (mesh : ConvexMesh d Ω ι) {c : StepCoeff d Ω}
    (hτ : c.τ = 1) (approx : DiscreteStepApprox d Ω) (n_prev s_curr : H01 d Ω)
    (divσ_h : L2Scalar d Ω) (K : ι) :
    etaR mesh c approx n_prev s_curr divσ_h K = paperEtaR mesh c approx n_prev s_curr divσ_h K := by
  simp [etaR, paperEtaR, hτ]
/-- At unit time step $\tau_k = 1$, `etaDF` agrees with `paperEtaDF`. -/
@[simp] lemma etaDF_eq_paperEtaDF_of_τ_eq_one (mesh : ConvexMesh d Ω ι) {c : StepCoeff d Ω}
    (hτ : c.τ = 1) (approx : DiscreteStepApprox d Ω) (s_curr : H01 d Ω) (σ_h : L2Vec d Ω) (K : ι) :
    etaDF mesh c approx s_curr σ_h K = paperEtaDF mesh c approx s_curr σ_h K := by
  simp [etaDF, paperEtaDF, hτ]
/-- At unit time step $\tau_k = 1$, `etaRDataOrtho` agrees with `paperEtaRData`. -/
@[simp] lemma etaRDataOrtho_eq_paperEtaRData_of_τ_eq_one (mesh : ConvexMesh d Ω ι)
    {c : StepCoeff d Ω} (hτ : c.τ = 1) (approx : DiscreteStepApprox d Ω) (s_curr : H01 d Ω)
    (K : ι) : etaRDataOrtho mesh c approx s_curr K = paperEtaRData mesh c approx s_curr K := by
  simp [etaRDataOrtho, paperEtaRData, hτ]
/-- At unit time step $\tau_k = 1$, `etaG` agrees with `paperEtaG`. -/
@[simp] lemma etaG_eq_paperEtaG_of_τ_eq_one (mesh : ConvexMesh d Ω ι) {c : StepCoeff d Ω}
    (hτ : c.τ = 1) (approx : DiscreteStepApprox d Ω) (s_curr : H01 d Ω) (K : ι) :
    etaG mesh c approx s_curr K = paperEtaG mesh c approx s_curr K := by
  simp [etaG, paperEtaG, hτ]

end Papers.arxiv_2102_04746
