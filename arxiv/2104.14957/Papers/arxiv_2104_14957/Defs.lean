module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions for Riemannian Newton Trust-Region Fitting of Gaussian Mixture Models

Defines the Gaussian mixture model (GMM) log-likelihood, the Hosseini–Sra augmented
positive-definite reformulation, the Wishart and Dirichlet prior penalties, the affine-invariant
Riemannian geometry on `(\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}`, the closed-form
Riemannian gradient and Hessian, the Riemannian Trust-Region (RTR) iteration specification, and
the preconditioned truncated conjugate gradient (tCG) algorithm.

## Main declarations

- **Original GMM & reformulation**: `gaussianDensity`, `IsOpenSimplex`, `gmmDensity`, `gmmLogLik`,
  `augObs`, `fullEta`, `softmaxWeight`, `qGaussian`, `compDensity`, `responsibility`,
  `reformulatedLogLik`, `embedCovMatrix`, `embedEta`, `embedParams`.
- **Penalized objective**: `wishartPsi`, `matrixPenalty`, `weightPenalty`, `totalPenalty`,
  `penalizedLogLik`.
- **Riemannian geometry**: `IsReformulatedParam`, `IsTangentVec`, `spdInner`, `riemInner`,
  `riemNorm`, `expRetraction`, `spdConnection`.
- **Riemannian gradient & Hessian**: `riemGradReformulated`, `riemGradPen`, `riemGradPenalized`,
  `riemHessReformulated`, `riemHessPen`, `riemHessPenalized`, `paperRawRiemHessPen`,
  `riemHessOpNorm`, `IsNondegenerateLocalMin`.
- **RTR & tCG algorithms**: `RTRParams`, `IsRTRSequence`, `TCgParams`, `TCgState`, `tcgStep`,
  `tcgRun`.

## Source correspondence

- `Chapters/Introduction.tex`:
  - `\label{prob_dens}` (`gaussianDensity`, `gmmDensity`), `\label{opt_original}` (`gmmLogLik`,
    `IsOpenSimplex`).
- `Chapters/RiemSetting_GMM.tex`:
  - `\label{opt_ref}`–`\label{h}` (`augObs`, `fullEta`, `softmaxWeight`, `qGaussian`, `compDensity`,
    `reformulatedLogLik`), `\label{ref_1}`–`\label{ref_2}` (`embedCovMatrix`, `embedEta`,
    `embedParams`).
  - `\label{pen_mat}`–`\label{problem_w_pen}` (`wishartPsi`, `matrixPenalty`, `weightPenalty`,
    `totalPenalty`, `penalizedLogLik`).
  - `\label{manif_pr}`–`\label{Retraction_probl}` (`IsReformulatedParam`, `IsTangentVec`,
    `spdInner`, `riemInner`, `riemNorm`, `expRetraction`), `\label{Lemma:grad}`
    (`riemGradReformulated`, `riemGradPen`, `riemGradPenalized`), `\label{Lemma:Hess}`
    (`riemHessReformulated`, `riemHessPen`, `riemHessPenalized`, `paperRawRiemHessPen`,
    `spdConnection`).
- `Chapters/RNTR.tex`: `RTRParams`, `riemHessOpNorm`, `IsRTRSequence`,
  `IsNondegenerateLocalMin`.
- `Chapters/Appendix/tCG.tex`: `TCgParams`,
  `TCgState`, `tcgStep`, `tcgRun`.

## Formalization Notes

- In `RiemSetting_GMM.tex` (`\label{Lemma:Hess}`, eqs. (19)–(20)), the displayed penalty Hessian
  terms carry positive signs (`+\beta/4` and `+K\zeta`) rather than negative signs; `riemHessPen`
  records the corrected signs while `paperRawRiemHessPen` preserves the literal displayed formula
  for the counterexample in `Papers/arxiv_2104_14957/Errata.lean`.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace Papers.arxiv_2104_14957

/-! ### Original Gaussian Mixture Model and Augmented Reformulation -/

section ModelDefinitions

/-- Multivariate Gaussian probability density $p_{\mathcal{N}}(x; \mu, \Sigma)$ on
`EuclideanSpace ℝ (Fin d)` with mean `μ` and covariance matrix `cov`. -/
def gaussianDensity {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * (cov.det) ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) * (x.ofLp - μ.ofLp) ⬝ᵥ (cov⁻¹ *ᵥ (x.ofLp - μ.ofLp)))

/-- Membership in the open probability simplex $\Delta_K = \{\alpha \in \mathbb{R}_{>0}^K :
\sum_{j=1}^K \alpha_j = 1\}$. -/
def IsOpenSimplex {K : ℕ} (α : Fin K → ℝ) : Prop :=
  (∀ j, 0 < α j) ∧ ∑ j, α j = 1

/-- Gaussian mixture density $p(x) = \sum_{j=1}^K \alpha_j p_{\mathcal{N}}(x; \mu_j, \Sigma_j)$. -/
def gmmDensity {d K : ℕ} (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (cov : Fin K → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, α j * gaussianDensity (μ j) (cov j) x

/-- Log-likelihood $\mathcal{L}((\alpha_j, \mu_j, \Sigma_j)_j)$ of a $K$-component GMM on
observations $x_1, \dots, x_m \in \mathbb{R}^d$. -/
def gmmLogLik {d K m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (cov : Fin K → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i, Real.log (gmmDensity α μ cov (x i))

/-- Homogeneous augmentation $y = (x, 1)^T \in \mathbb{R}^{d+1}$ of an observation
$x \in \mathbb{R}^d$. -/
def augObs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.snoc x.ofLp 1

/-- Extension of $\eta \in \mathbb{R}^{K-1}$ to $\mathbb{R}^K$ by setting $\eta_K = 0$. -/
def fullEta {K : ℕ} (η : Fin (K - 1) → ℝ) (j : Fin K) : ℝ :=
  if h : j.1 < K - 1 then η ⟨j.1, h⟩ else 0

/-- Softmax mixing weight $\alpha_j(\eta) = \exp(\eta_j) / \sum_{k=1}^K \exp(\eta_k)$ with
$\eta_K = 0$. -/
def softmaxWeight {K : ℕ} (η : Fin (K - 1) → ℝ) (j : Fin K) : ℝ :=
  Real.exp (fullEta η j) / ∑ k, Real.exp (fullEta η k)

/-- Scaled zero-mean $(d+1)$-dimensional Gaussian factor
$q_{\mathcal{N}}(y; S) = (2\pi)^{-d/2} \det(S)^{-1/2} \exp(\frac{1}{2}(1 - y^T S^{-1} y))$. -/
def qGaussian {d : ℕ} (y : Fin (d + 1) → ℝ)
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * (S.det) ^ (-(1 : ℝ) / 2) *
    Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ (S⁻¹ *ᵥ y)))

/-- Component weighted density $h^i(\theta_j) = \alpha_j(\eta) q_{\mathcal{N}}(y_i; S_j)$ for
observation $i$ and component $j$. -/
def compDensity {d K m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) (i : Fin m) (j : Fin K) : ℝ :=
  softmaxWeight η j * qGaussian (augObs (x i)) (S j)

/-- Posterior responsibility $f_l^i(\theta) = h^i(\theta_l) / \sum_{j=1}^K h^i(\theta_j)$. -/
def responsibility {d K m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) (i : Fin m) (l : Fin K) : ℝ :=
  compDensity x S η i l / ∑ j, compDensity x S η i j

/-- Reformulated GMM log-likelihood
$\hat{\mathcal{L}}(\theta) = \sum_{i=1}^m \log(\sum_{j=1}^K h^i(\theta_j))$. -/
def reformulatedLogLik {d K m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) : ℝ :=
  ∑ i, Real.log (∑ j, compDensity x S η i j)

/-- Augmented covariance matrix $S(\mu, \Sigma) =
\begin{pmatrix} \Sigma + \mu\mu^T & \mu \\ \mu^T & 1 \end{pmatrix}
\in \mathbb{R}^{(d+1)\times(d+1)}$. -/
def embedCovMatrix {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.lastCases (Fin.lastCases 1 μ.ofLp)
    fun i ↦ Fin.lastCases (μ.ofLp i) fun j ↦ cov i j + μ.ofLp i * μ.ofLp j)

/-- Logit weight coordinates $\eta_r(\alpha) = \log(\alpha_r / \alpha_K)$ for
$r \in \{0, \dots, K - 2\}$. -/
def embedEta {K : ℕ} (α : Fin K → ℝ) (r : Fin (K - 1)) : ℝ :=
  have hr : r.1 < K - 1 := r.2
  Real.log (α ⟨r.1, by omega⟩ / α ⟨K - 1, by omega⟩)

/-- Parameter embedding $\Phi(\alpha, \mu, \Sigma) = ((S(\mu_j, \Sigma_j))_j, \eta(\alpha))$
mapping original GMM parameters into the reformulated manifold. -/
def embedParams {d K : ℕ} (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (cov : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) :=
  (fun j ↦ embedCovMatrix (μ j) (cov j), embedEta α)

end ModelDefinitions

/-! ### Wishart and Dirichlet Prior Penalties -/

section Penalization

/-- Augmented Wishart prior scale matrix
$\Psi = \begin{pmatrix} (\gamma/\beta)\Lambda + \kappa \lambda \lambda^T & \kappa \lambda \\
\kappa \lambda^T & \kappa \end{pmatrix} \in \mathbb{R}^{(d+1)\times(d+1)}$. -/
def wishartPsi {d : ℕ} (lam : EuclideanSpace ℝ (Fin d))
    (Λ : Matrix (Fin d) (Fin d) ℝ) (γ β κ : ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.lastCases (Fin.lastCases κ (fun j ↦ κ * lam.ofLp j))
    fun i ↦ Fin.lastCases (κ * lam.ofLp i)
      fun j ↦ (γ / β) * Λ i j + κ * lam.ofLp i * lam.ofLp j)

/-- Wishart matrix prior log-penalty
$\psi(S, \Psi) = -\frac{\rho}{2} \log \det(S) - \frac{\beta}{2} \mathrm{tr}(\Psi S^{-1})$. -/
def matrixPenalty {d : ℕ} (ρ β : ℝ)
    (Ψ S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : ℝ :=
  -(ρ / 2) * Real.log S.det - (β / 2) * (Ψ * S⁻¹).trace

/-- Dirichlet mixing-weight log-penalty
$\varphi(\eta, \zeta) = \zeta \left(\sum_{j=1}^K \eta_j - K \log \sum_{k=1}^K \exp(\eta_k)\right)$
with $\eta_K = 0$. -/
def weightPenalty {K : ℕ} (ζ : ℝ) (η : Fin (K - 1) → ℝ) : ℝ :=
  ζ * (∑ j : Fin K, fullEta η j - (K : ℝ) * Real.log (∑ k : Fin K, Real.exp (fullEta η k)))

/-- Total additive prior penalty
$\mathrm{Pen}(\theta) = \sum_{j=1}^K \psi(S_j, \Psi) + \varphi(\eta, \zeta)$. -/
def totalPenalty {d K : ℕ} (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) : ℝ :=
  ∑ j, matrixPenalty ρ β Ψ (S j) + weightPenalty ζ η

/-- Penalized reformulated log-likelihood
$\hat{\mathcal{L}}_{\mathrm{pen}}(\theta; \Psi, \zeta) = \hat{\mathcal{L}}(\theta) +
\mathrm{Pen}(\theta)$. -/
def penalizedLogLik {d K m : ℕ} (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) : ℝ :=
  reformulatedLogLik x S η + totalPenalty ρ β ζ Ψ S η

end Penalization

/-! ### Riemannian Structure on $(\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$ -/

section RiemannianGeometry

/-- Predicate characterizing points on the parameter manifold
$\mathcal{M} = (\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$, requiring each $S_j \succ 0$. -/
def IsReformulatedParam {d K : ℕ}
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Prop :=
  ∀ j, (S j).PosDef

/-- Predicate characterizing tangent vectors $(\xi_S, \xi_\eta) \in T_\theta \mathcal{M} =
(\mathbb{S}^{d+1})^K \times \mathbb{R}^{K-1}$, requiring each $\xi_{S_j}$ to be symmetric. -/
def IsTangentVec {d K : ℕ}
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Prop :=
  ∀ j, (ξS j).IsSymm

/-- Affine-invariant intrinsic Riemannian inner product
$\langle \xi_S, \chi_S \rangle_S = \mathrm{tr}(S^{-1} \xi_S S^{-1} \chi_S)$ on
$T_S \mathbb{P}^{d+1}$. -/
def spdInner {n : ℕ} (S ξ χ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (S⁻¹ * ξ * S⁻¹ * χ).trace

/-- Product Riemannian inner product on $T_{(S, \eta)} \mathcal{M}$:
$\sum_{j=1}^K \mathrm{tr}(S_j^{-1} \xi_{S_j} S_j^{-1} \chi_{S_j}) + \xi_\eta^T \chi_\eta$. -/
def riemInner {d K : ℕ}
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξS χS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη χη : Fin (K - 1) → ℝ) : ℝ :=
  ∑ j, spdInner (S j) (ξS j) (χS j) + ∑ r, ξη r * χη r

/-- Riemannian tangent norm
$\|\xi_\theta\|_\theta = \sqrt{\langle \xi_\theta, \xi_\theta \rangle_\theta}$. -/
def riemNorm {d K : ℕ}
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) : ℝ :=
  Real.sqrt (riemInner S ξS ξS ξη ξη)

/-- Exponential retraction $R_{(S, \eta)}(\xi_S, \xi_\eta) =
((S_j \exp(S_j^{-1} \xi_{S_j}))_{j=1}^K, \eta + \xi_\eta)$ on $\mathcal{M}$. -/
def expRetraction {d K : ℕ}
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) :=
  (fun j ↦ S j * NormedSpace.exp ((S j)⁻¹ * ξS j), fun r ↦ η r + ξη r)

/-- Levi-Civita covariant derivative
$\nabla_{\nu_S}^{(pd)} X_S(S) = \mathrm{D} X_S(S)[\nu_S] -
\frac{1}{2}(\nu_S S^{-1} X_S(S) + X_S(S) S^{-1} \nu_S)$ on
$(\mathbb{P}^{d+1}, \langle \cdot, \cdot \rangle_S)$. -/
def spdConnection {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (S ν : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fderiv ℝ X S ν - (1 / 2 : ℝ) • (ν * S⁻¹ * X S + X S * S⁻¹ * ν)

end RiemannianGeometry

/-! ### Explicit Riemannian Gradient and Hessian Formulas -/

section GradientAndHessian

/-- Riemannian gradient $\grad \hat{\mathcal{L}}(\theta) = (\chi_S, \chi_\eta)$ of the
unpenalized reformulated log-likelihood. -/
def riemGradReformulated {d K m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) :
    (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) :=
  (fun l ↦ (1 / 2 : ℝ) • ∑ i, responsibility x S η i l •
      (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l),
   fun r ↦ ∑ i, (responsibility x S η i ⟨r.1, Nat.lt_of_lt_pred r.2⟩ -
      softmaxWeight η ⟨r.1, Nat.lt_of_lt_pred r.2⟩ * ∑ j, responsibility x S η i j))

/-- Riemannian gradient $\grad \mathrm{Pen}(\theta)$ of the additive Wishart and Dirichlet
prior penalty. -/
def riemGradPen {d K : ℕ} (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) :
    (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) :=
  (fun l ↦ -(1 / 2 : ℝ) • (ρ • S l - β • Ψ),
   fun r ↦ ζ * (1 - (K : ℝ) * softmaxWeight η ⟨r.1, Nat.lt_of_lt_pred r.2⟩))

/-- Total Riemannian gradient
$\grad \hat{\mathcal{L}}_{\mathrm{pen}}(\theta) = \grad \hat{\mathcal{L}}(\theta) +
\grad \mathrm{Pen}(\theta)$. -/
def riemGradPenalized {d K m : ℕ} (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) :
    (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) :=
  let gL := riemGradReformulated x S η
  let gP := riemGradPen ρ β ζ Ψ S η
  (fun l ↦ gL.1 l + gP.1 l, fun r ↦ gL.2 r + gP.2 r)

/-- Scalar directional coefficient $a_l^i = y_i^T S_l^{-1} \xi_{S_l} S_l^{-1} y_i -
\mathrm{tr}(S_l^{-1} \xi_{S_l}) + 2 \xi_{\eta_l}$ (with $\xi_{\eta_K} = 0$). -/
def hessCoeffA {d K : ℕ}
    (y : Fin (d + 1) → ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) (l : Fin K) : ℝ :=
  y ⬝ᵥ (((S l)⁻¹ * ξS l * (S l)⁻¹) *ᵥ y) - ((S l)⁻¹ * ξS l).trace + 2 * fullEta ξη l

/-- Matrix directional term $C_l^i = y_i y_i^T S_l^{-1} \xi_{S_l} +
\xi_{S_l} S_l^{-1} y_i y_i^T$. -/
def hessTermC {d : ℕ}
    (y : Fin (d + 1) → ℝ)
    (S ξS : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.vecMulVec y y * S⁻¹ * ξS + ξS * S⁻¹ * Matrix.vecMulVec y y

/-- Riemannian Hessian $\mathrm{Hess}(\hat{\mathcal{L}}(\theta))[\xi_\theta] =
(\zeta_S, \zeta_\eta)$ of the unpenalized reformulated log-likelihood. -/
def riemHessReformulated {d K m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) :=
  (fun l ↦ -(1 / 4 : ℝ) • ∑ i, responsibility x S η i l •
      (hessTermC (augObs (x i)) (S l) (ξS l) -
        (hessCoeffA (augObs (x i)) S ξS ξη l -
          ∑ j, responsibility x S η i j * hessCoeffA (augObs (x i)) S ξS ξη j) •
        (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l)),
   fun r ↦
     let idx : Fin K := ⟨r.1, Nat.lt_of_lt_pred r.2⟩
     (1 / 2 : ℝ) * ∑ i,
       (responsibility x S η i idx *
         (hessCoeffA (augObs (x i)) S ξS ξη idx -
           ∑ j, responsibility x S η i j * hessCoeffA (augObs (x i)) S ξS ξη j) -
         2 * softmaxWeight η idx *
           (ξη r - ∑ j : Fin (K - 1),
             softmaxWeight η ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * ξη j)))

/-- Riemannian Hessian $\mathrm{Hess}(\mathrm{Pen}(\theta))[\xi_\theta]$ of the
additive Wishart and Dirichlet prior penalty. -/
def riemHessPen {d K : ℕ} (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) :=
  (fun l ↦ -(β / 4 : ℝ) • (Ψ * (S l)⁻¹ * ξS l + ξS l * (S l)⁻¹ * Ψ),
   fun r ↦
     (let idx : Fin K := ⟨r.1, Nat.lt_of_lt_pred r.2⟩;
      -(K : ℝ) * ζ * softmaxWeight η idx *
        (ξη r - ∑ j : Fin (K - 1), softmaxWeight η ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * ξη j)))

/-- Literal displayed penalty Hessian expression from eqs. (19)–(20) of `arXiv:2104.14957v2`
with positive signs `+\beta/4` and `+K\zeta` (negated relative to `riemHessPen`). -/
def paperRawRiemHessPen {d K : ℕ} (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) :=
  let hP := riemHessPen β ζ Ψ S η ξS ξη
  (fun l ↦ -hP.1 l, fun r ↦ -hP.2 r)

/-- Total Riemannian Hessian
$\mathrm{Hess}(\hat{\mathcal{L}}_{\mathrm{pen}}(\theta))[\xi_\theta] =
\mathrm{Hess}(\hat{\mathcal{L}}(\theta))[\xi_\theta] +
\mathrm{Hess}(\mathrm{Pen}(\theta))[\xi_\theta]$. -/
def riemHessPenalized {d K m : ℕ} (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) :=
  let hL := riemHessReformulated x S η ξS ξη
  let hP := riemHessPen β ζ Ψ S η ξS ξη
  (fun l ↦ hL.1 l + hP.1 l, fun r ↦ hL.2 r + hP.2 r)

end GradientAndHessian

/-! ### Riemannian Trust-Region (RTR) and Truncated Conjugate Gradient (tCG) -/

section Algorithms

/-- Hyperparameters for the Riemannian Trust-Region method (Algorithm 1). -/
structure RTRParams where
  /-- Initial trust-region radius $\Delta_0 > 0$. -/
  delta0 : ℝ
  /-- Maximal trust-region radius $\bar{\Delta} \ge \Delta_0$. -/
  deltaBar : ℝ
  /-- Step-acceptance threshold $\rho' \in (0, 1/4)$. -/
  rhoPrime : ℝ
  /-- Radius-shrinkage threshold $\omega_1 \in [0, \omega_2]$. -/
  omega1 : ℝ
  /-- Radius-expansion threshold $\omega_2 \in [\omega_1, 1]$. -/
  omega2 : ℝ
  /-- Radius-shrinkage factor $\tau_1 \in (0, 1/4]$. -/
  tau1 : ℝ
  /-- Radius-expansion factor $\tau_2 > 1$. -/
  tau2 : ℝ
  /-- Positivity of $\Delta_0$. -/
  hdelta0 : 0 < delta0
  /-- Initial radius bounded by maximal radius. -/
  hdelta0_le : delta0 ≤ deltaBar
  /-- Positivity of $\rho'$. -/
  hrhoPrime_pos : 0 < rhoPrime
  /-- Upper bound $\rho' < 1/4$. -/
  hrhoPrime_lt : rhoPrime < 1 / 4
  /-- Nonnegativity of $\omega_1$. -/
  homega1_nonneg : 0 ≤ omega1
  /-- Ordering $\omega_1 \le \omega_2$. -/
  homega1_le_omega2 : omega1 ≤ omega2
  /-- Upper bound $\omega_2 \le 1$. -/
  homega2_le_one : omega2 ≤ 1
  /-- Positivity of $\tau_1$. -/
  htau1_pos : 0 < tau1
  /-- Upper bound $\tau_1 \le 1/4$. -/
  htau1_le : tau1 ≤ 1 / 4
  /-- Lower bound $\tau_2 > 1$. -/
  htau2_gt_one : 1 < tau2

/-- Quadratic trust-region model $\hat{m}_\theta(s) = f(\theta) + \langle g, s \rangle_\theta +
\frac{1}{2} \langle H[s], s \rangle_\theta$ for minimizing
$f = -\hat{\mathcal{L}}_{\mathrm{pen}}$. -/
def rtrQuadModel {d K : ℕ}
    (fVal : ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (gS HsS sS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (gη Hsη sη : Fin (K - 1) → ℝ) : ℝ :=
  fVal + riemInner S gS sS gη sη + (1 / 2 : ℝ) * riemInner S HsS sS Hsη sη

/-- Operator norm $\|H(\theta)\|_\theta$ of the Riemannian Hessian of
$f = -\hat{\mathcal{L}}_{\mathrm{pen}}$ on $T_\theta \mathcal{M}$ with respect to `riemNorm`. -/
def riemHessOpNorm {d K m : ℕ} (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ ξS ξη, IsTangentVec ξS ∧ riemNorm S ξS ξη ≤ 1 ∧
    let h := riemHessPenalized β ζ Ψ x S η ξS ξη
    v = riemNorm S h.1 h.2 }

/-- `(SStar, ηStar)` is a nondegenerate local minimizer of $f = -\hat{\mathcal{L}}_{\mathrm{pen}}$
on the reformulated parameter manifold $\mathcal{M} = (\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$
(`Chapters/RNTR.tex`, Theorem 6): `(SStar, ηStar) ∈ M`, `f` attains a local minimum on `M` at
`(SStar, ηStar)`, and the Riemannian Hessian operator on $T_{\theta^*} \mathcal{M}$ has trivial
kernel. -/
def IsNondegenerateLocalMin {d K m : ℕ} (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (SStar : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ηStar : Fin (K - 1) → ℝ) : Prop :=
  IsReformulatedParam SStar ∧
  IsLocalMinOn
    (fun θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
      -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2)
    {θ | IsReformulatedParam θ.1} (SStar, ηStar) ∧
  ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
    IsTangentVec ξS → riemHessPenalized β ζ Ψ x SStar ηStar ξS ξη = 0 → ξS = 0 ∧ ξη = 0

/-- Trajectory predicate encoding a sequence of iterates
$(\theta^t, \Delta_t, s^t)_{t \in \mathbb{N}}$ generated by Algorithm 1 (Riemannian
Trust-Region) on $f = -\hat{\mathcal{L}}_{\mathrm{pen}}$ with Cauchy-sufficient subproblem
steps. -/
def IsRTRSequence {d K m : ℕ} (p : RTRParams)
    (ρ β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (cCauchy : ℝ)
    (SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ηSeq : ℕ → Fin (K - 1) → ℝ)
    (deltaSeq : ℕ → ℝ)
    (sSSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (sηSeq : ℕ → Fin (K - 1) → ℝ) : Prop :=
  0 < cCauchy ∧ deltaSeq 0 = p.delta0 ∧
  ∀ t : ℕ,
    IsReformulatedParam (SSeq t) ∧
    IsTangentVec (sSSeq t) ∧
    riemNorm (SSeq t) (sSSeq t) (sηSeq t) ≤ deltaSeq t ∧
    let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
    let negGS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun l ↦ -g.1 l
    let negGη : Fin (K - 1) → ℝ := fun r ↦ -g.2 r
    let h := riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
    let negHS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun l ↦ -h.1 l
    let negHη : Fin (K - 1) → ℝ := fun r ↦ -h.2 r
    let fCur := -penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t)
    let m0 := fCur
    let ms := rtrQuadModel fCur (SSeq t) negGS negHS (sSSeq t) negGη negHη (sηSeq t)
    let predRed := m0 - ms
    let hNorm := riemHessOpNorm β ζ Ψ x (SSeq t) (ηSeq t)
    cCauchy * riemNorm (SSeq t) negGS negGη *
      min (deltaSeq t) (riemNorm (SSeq t) negGS negGη / (hNorm + 1)) ≤ predRed ∧
    let nextCand := expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
    let fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
    let rhoT := if predRed = 0 then 0 else (fCur - fNext) / predRed
    (deltaSeq (t + 1) =
      if rhoT < p.omega1 then p.tau1 * deltaSeq t
      else if p.omega2 < rhoT ∧ riemNorm (SSeq t) (sSSeq t) (sηSeq t) = deltaSeq t then
        min (p.tau2 * deltaSeq t) p.deltaBar
      else deltaSeq t) ∧
    ((SSeq (t + 1), ηSeq (t + 1)) =
      if p.rhoPrime < rhoT then nextCand else (SSeq t, ηSeq t))

/-- Parameters for the truncated Conjugate Gradient (tCG) subproblem solver (Algorithm 2). -/
structure TCgParams where
  /-- Trust-region radius $\Delta > 0$. -/
  delta : ℝ
  /-- Superlinear residual exponent $\delta_{\mathrm{tCG}} \in (0, 1)$. -/
  exponent : ℝ
  /-- Linear relative residual tolerance $\kappa > 0$. -/
  kappa : ℝ
  /-- Positivity of trust-region radius. -/
  hdelta : 0 < delta
  /-- Positivity of exponent. -/
  hexponent_pos : 0 < exponent
  /-- Upper bound $\delta_{\mathrm{tCG}} < 1$. -/
  hexponent_lt_one : exponent < 1
  /-- Positivity of $\kappa$. -/
  hkappa : 0 < kappa

/-- State of the preconditioned truncated Conjugate Gradient method in a real inner product
space `V`. -/
structure TCgState (V : Type*) where
  /-- Current trial step $s_n$. -/
  s : V
  /-- Current gradient residual $r_n = g + H s_n$. -/
  r : V
  /-- Preconditioned residual $z_n = M r_n$. -/
  z : V
  /-- Current conjugate search direction $p_n$. -/
  p : V
  /-- Whether termination has occurred (via nonpositive curvature, TR boundary, or tolerance). -/
  halted : Bool
  /-- Whether termination occurred specifically by hitting the TR boundary or nonpositive
  curvature. -/
  truncated : Bool

/-- Positive boundary root $\tau \ge 0$ solving $\|s + \tau p\| = \Delta$ when $\|s\| \le \Delta$
and $p \neq 0$. -/
def trBoundaryStep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s p : V) (delta : ℝ) : ℝ :=
  let sp := @inner ℝ V _ s p
  let pp := @inner ℝ V _ p p
  let ss := @inner ℝ V _ s s
  (-sp + Real.sqrt (sp ^ 2 + pp * (delta ^ 2 - ss))) / pp

/-- One iteration of the preconditioned truncated Conjugate Gradient method (Algorithm 2). -/
def tcgStep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H M : V →ₗ[ℝ] V) (r0Norm : ℝ) (st : TCgState V) : TCgState V :=
  if st.halted then st
  else
    let curv := @inner ℝ V _ st.p (H st.p)
    if curv ≤ 0 then
      let tau := trBoundaryStep st.s st.p prm.delta
      { st with s := st.s + tau • st.p, halted := true, truncated := true }
    else
      let rz := @inner ℝ V _ st.r st.z
      let alpha := rz / curv
      let sNext := st.s + alpha • st.p
      if prm.delta < ‖sNext‖ then
        let tau := trBoundaryStep st.s st.p prm.delta
        { st with s := st.s + tau • st.p, halted := true, truncated := true }
      else
        let rNext := st.r + alpha • H st.p
        let zNext := M rNext
        let rzNext := @inner ℝ V _ rNext zNext
        let beta := rzNext / rz
        let pNext := -zNext + beta • st.p
        let stop := decide (‖rNext‖ ≤ r0Norm * min (r0Norm ^ prm.exponent) prm.kappa)
        { s := sNext, r := rNext, z := zNext, p := pNext, halted := stop, truncated := false }

/-- Multi-step execution of `tcgStep` from initial gradient `g`. -/
def tcgRun {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H M : V →ₗ[ℝ] V) (g : V) (n : ℕ) : TCgState V :=
  Nat.repeat (tcgStep prm H M ‖g‖) n
    { s := 0, r := g, z := M g, p := -(M g), halted := decide (‖g‖ = 0), truncated := false }

end Algorithms

/-! ### Basic Unfolding and Positivity APIs -/

section BasicAPI

/-- Unfolding lemma for `gaussianDensity`. -/
theorem gaussianDensity_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity μ cov x = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (cov.det) ^ (-(1 : ℝ) / 2) *
      Real.exp (-(1 / 2 : ℝ) * (x.ofLp - μ.ofLp) ⬝ᵥ (cov⁻¹ *ᵥ (x.ofLp - μ.ofLp))) := rfl

/-- Unfolding lemma for `qGaussian`. -/
theorem qGaussian_def {d : ℕ} (y : Fin (d + 1) → ℝ)
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    qGaussian y S = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (S.det) ^ (-(1 : ℝ) / 2) *
      Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ (S⁻¹ *ᵥ y))) := rfl

/-- Unfolding lemma for `augObs`. -/
theorem augObs_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    augObs x = Fin.snoc x.ofLp 1 := rfl

/-- Unfolding lemma for `fullEta`. -/
theorem fullEta_def {K : ℕ} (η : Fin (K - 1) → ℝ) (j : Fin K) :
    fullEta η j = if h : j.1 < K - 1 then η ⟨j.1, h⟩ else 0 := rfl

/-- Unfolding lemma for `softmaxWeight`. -/
theorem softmaxWeight_def {K : ℕ} (η : Fin (K - 1) → ℝ) (j : Fin K) :
    softmaxWeight η j = Real.exp (fullEta η j) / ∑ k, Real.exp (fullEta η k) := rfl

/-- Unfolding lemma for `compDensity`. -/
theorem compDensity_def {d K m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) (i : Fin m) (j : Fin K) :
    compDensity x S η i j = softmaxWeight η j * qGaussian (augObs (x i)) (S j) := rfl

/-- Unfolding lemma for `responsibility`. -/
theorem responsibility_def {d K m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) (i : Fin m) (l : Fin K) :
    responsibility x S η i l = compDensity x S η i l / ∑ j, compDensity x S η i j := rfl

/-- Unfolding lemma for `reformulatedLogLik`. -/
theorem reformulatedLogLik_def {d K m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) :
    reformulatedLogLik x S η = ∑ i, Real.log (∑ j, compDensity x S η i j) := rfl

/-- Unfolding lemma for `matrixPenalty`. -/
theorem matrixPenalty_def {d : ℕ} (ρ β : ℝ)
    (Ψ S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    matrixPenalty ρ β Ψ S = -(ρ / 2) * Real.log S.det - (β / 2) * (Ψ * S⁻¹).trace := rfl

/-- Unfolding lemma for `weightPenalty`. -/
theorem weightPenalty_def {K : ℕ} (ζ : ℝ) (η : Fin (K - 1) → ℝ) :
    weightPenalty ζ η =
      ζ * (∑ j : Fin K, fullEta η j - (K : ℝ) * Real.log (∑ k : Fin K, Real.exp (fullEta η k))) :=
  rfl

/-- Unfolding lemma for `totalPenalty`. -/
theorem totalPenalty_def {d K : ℕ} (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) :
    totalPenalty ρ β ζ Ψ S η = ∑ j, matrixPenalty ρ β Ψ (S j) + weightPenalty ζ η := rfl

/-- Unfolding lemma for `penalizedLogLik`. -/
theorem penalizedLogLik_def {d K m : ℕ} (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) :
    penalizedLogLik ρ β ζ Ψ x S η = reformulatedLogLik x S η + totalPenalty ρ β ζ Ψ S η := rfl

/-- Unfolding lemma for `IsTangentVec`. -/
theorem IsTangentVec_def {d K : ℕ}
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    IsTangentVec ξS ↔ ∀ j, (ξS j).IsSymm := Iff.rfl

/-- Unfolding lemma for `spdInner`. -/
theorem spdInner_def {n : ℕ} (S ξ χ : Matrix (Fin n) (Fin n) ℝ) :
    spdInner S ξ χ = (S⁻¹ * ξ * S⁻¹ * χ).trace := rfl

/-- Unfolding lemma for `riemInner`. -/
theorem riemInner_def {d K : ℕ}
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξS χS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη χη : Fin (K - 1) → ℝ) :
    riemInner S ξS χS ξη χη = ∑ j, spdInner (S j) (ξS j) (χS j) + ∑ r, ξη r * χη r := rfl

/-- Unfolding lemma for `riemNorm`. -/
theorem riemNorm_def {d K : ℕ}
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    riemNorm S ξS ξη = Real.sqrt (riemInner S ξS ξS ξη ξη) := rfl

/-- Unfolding lemma for `expRetraction`. -/
theorem expRetraction_def {d K : ℕ}
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    expRetraction S η ξS ξη =
      (fun j ↦ S j * NormedSpace.exp ((S j)⁻¹ * ξS j), fun r ↦ η r + ξη r) := rfl

/-- Unfolding lemma for `spdConnection`. -/
theorem spdConnection_def {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (S ν : Matrix (Fin n) (Fin n) ℝ) :
    spdConnection X S ν = fderiv ℝ X S ν - (1 / 2 : ℝ) • (ν * S⁻¹ * X S + X S * S⁻¹ * ν) := rfl

/-- Unfolding lemma for `riemGradReformulated`. -/
theorem riemGradReformulated_def {d K m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) :
    riemGradReformulated x S η =
      (fun l ↦ (1 / 2 : ℝ) • ∑ i, responsibility x S η i l •
          (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l),
       fun r ↦ ∑ i, (responsibility x S η i ⟨r.1, Nat.lt_of_lt_pred r.2⟩ -
          softmaxWeight η ⟨r.1, Nat.lt_of_lt_pred r.2⟩ * ∑ j, responsibility x S η i j)) := rfl

/-- Unfolding lemma for `riemGradPen`. -/
theorem riemGradPen_def {d K : ℕ} (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) :
    riemGradPen ρ β ζ Ψ S η =
      (fun l ↦ -(1 / 2 : ℝ) • (ρ • S l - β • Ψ),
       fun r ↦ ζ * (1 - (K : ℝ) * softmaxWeight η ⟨r.1, Nat.lt_of_lt_pred r.2⟩)) := rfl

/-- Unfolding lemma for `riemGradPenalized`. -/
theorem riemGradPenalized_def {d K m : ℕ} (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) :
    riemGradPenalized ρ β ζ Ψ x S η =
      (fun l ↦ (riemGradReformulated x S η).1 l + (riemGradPen ρ β ζ Ψ S η).1 l,
       fun r ↦ (riemGradReformulated x S η).2 r + (riemGradPen ρ β ζ Ψ S η).2 r) := rfl

/-- Unfolding lemma for `hessCoeffA`. -/
theorem hessCoeffA_def {d K : ℕ}
    (y : Fin (d + 1) → ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) (l : Fin K) :
    hessCoeffA y S ξS ξη l =
      y ⬝ᵥ (((S l)⁻¹ * ξS l * (S l)⁻¹) *ᵥ y) - ((S l)⁻¹ * ξS l).trace + 2 * fullEta ξη l :=
  rfl

/-- Unfolding lemma for `hessTermC`. -/
theorem hessTermC_def {d : ℕ}
    (y : Fin (d + 1) → ℝ)
    (S ξS : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    hessTermC y S ξS =
      Matrix.vecMulVec y y * S⁻¹ * ξS + ξS * S⁻¹ * Matrix.vecMulVec y y := rfl

/-- Unfolding lemma for `riemHessReformulated`. -/
theorem riemHessReformulated_def {d K m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    riemHessReformulated x S η ξS ξη =
      (fun l ↦ -(1 / 4 : ℝ) • ∑ i, responsibility x S η i l •
          (hessTermC (augObs (x i)) (S l) (ξS l) -
            (hessCoeffA (augObs (x i)) S ξS ξη l -
              ∑ j, responsibility x S η i j * hessCoeffA (augObs (x i)) S ξS ξη j) •
            (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l)),
       fun r ↦
         let idx : Fin K := ⟨r.1, Nat.lt_of_lt_pred r.2⟩
         (1 / 2 : ℝ) * ∑ i,
           (responsibility x S η i idx *
             (hessCoeffA (augObs (x i)) S ξS ξη idx -
               ∑ j, responsibility x S η i j * hessCoeffA (augObs (x i)) S ξS ξη j) -
             2 * softmaxWeight η idx *
               (ξη r - ∑ j : Fin (K - 1),
                 softmaxWeight η ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * ξη j))) := rfl

/-- Unfolding lemma for `riemHessPen`. -/
theorem riemHessPen_def {d K : ℕ} (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    riemHessPen β ζ Ψ S η ξS ξη =
      (fun l ↦ -(β / 4 : ℝ) • (Ψ * (S l)⁻¹ * ξS l + ξS l * (S l)⁻¹ * Ψ),
       fun r ↦
         (let idx : Fin K := ⟨r.1, Nat.lt_of_lt_pred r.2⟩;
          -(K : ℝ) * ζ * softmaxWeight η idx *
            (ξη r - ∑ j : Fin (K - 1), softmaxWeight η ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * ξη j))) :=
  rfl

/-- Unfolding lemma for `paperRawRiemHessPen`. -/
theorem paperRawRiemHessPen_def {d K : ℕ} (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    paperRawRiemHessPen β ζ Ψ S η ξS ξη =
      (fun l ↦ -(riemHessPen β ζ Ψ S η ξS ξη).1 l,
       fun r ↦ -(riemHessPen β ζ Ψ S η ξS ξη).2 r) := rfl

/-- Unfolding lemma for `riemHessPenalized`. -/
theorem riemHessPenalized_def {d K m : ℕ} (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    riemHessPenalized β ζ Ψ x S η ξS ξη =
      (fun l ↦ (riemHessReformulated x S η ξS ξη).1 l + (riemHessPen β ζ Ψ S η ξS ξη).1 l,
       fun r ↦ (riemHessReformulated x S η ξS ξη).2 r + (riemHessPen β ζ Ψ S η ξS ξη).2 r) :=
  rfl

/-- Unfolding lemma for `rtrQuadModel`. -/
theorem rtrQuadModel_def {d K : ℕ}
    (fVal : ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (gS HsS sS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (gη Hsη sη : Fin (K - 1) → ℝ) :
    rtrQuadModel fVal S gS HsS sS gη Hsη sη =
      fVal + riemInner S gS sS gη sη + (1 / 2 : ℝ) * riemInner S HsS sS Hsη sη := rfl

/-- Unfolding lemma for `riemHessOpNorm`. -/
theorem riemHessOpNorm_def {d K m : ℕ} (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) :
    riemHessOpNorm β ζ Ψ x S η =
      sSup { v : ℝ | ∃ ξS ξη, IsTangentVec ξS ∧ riemNorm S ξS ξη ≤ 1 ∧
        let h := riemHessPenalized β ζ Ψ x S η ξS ξη
        v = riemNorm S h.1 h.2 } := rfl

/-- The Riemannian Hessian operator norm `riemHessOpNorm` is nonnegative. -/
theorem riemHessOpNorm_nonneg {d K m : ℕ} (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η : Fin (K - 1) → ℝ) :
    0 ≤ riemHessOpNorm β ζ Ψ x S η := by
  rw [riemHessOpNorm_def]
  by_cases hbdd : BddAbove { v : ℝ | ∃ ξS ξη, IsTangentVec ξS ∧ riemNorm S ξS ξη ≤ 1 ∧
      let h := riemHessPenalized β ζ Ψ x S η ξS ξη
      v = riemNorm S h.1 h.2 }
  · refine le_csSup hbdd ⟨0, 0, fun _ ↦ Matrix.isSymm_zero, ?_, ?_⟩
    · simp [riemNorm_def, riemInner_def, spdInner_def]
    · simp [riemHessPenalized_def, riemHessReformulated_def, riemHessPen_def, hessCoeffA_def,
        hessTermC_def, fullEta_def, riemNorm_def, riemInner_def, spdInner_def]
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Unfolding lemma for `IsNondegenerateLocalMin`. -/
theorem isNondegenerateLocalMin_def {d K m : ℕ} (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (SStar : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ηStar : Fin (K - 1) → ℝ) :
    IsNondegenerateLocalMin ρ β ζ Ψ x SStar ηStar ↔
      IsReformulatedParam SStar ∧
      IsLocalMinOn
        (fun θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2)
        {θ | IsReformulatedParam θ.1} (SStar, ηStar) ∧
      ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
        IsTangentVec ξS → riemHessPenalized β ζ Ψ x SStar ηStar ξS ξη = 0 →
          ξS = 0 ∧ ξη = 0 := Iff.rfl

/-- Unfolding lemma for `trBoundaryStep`. -/
theorem trBoundaryStep_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s p : V) (delta : ℝ) :
    trBoundaryStep s p delta =
      let sp := @inner ℝ V _ s p
      let pp := @inner ℝ V _ p p
      let ss := @inner ℝ V _ s s
      (-sp + Real.sqrt (sp ^ 2 + pp * (delta ^ 2 - ss))) / pp := rfl

/-- Unfolding lemma for `tcgStep`. -/
theorem tcgStep_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H M : V →ₗ[ℝ] V) (r0Norm : ℝ) (st : TCgState V) :
    tcgStep prm H M r0Norm st =
      if st.halted then st
      else
        let curv := @inner ℝ V _ st.p (H st.p)
        if curv ≤ 0 then
          let tau := trBoundaryStep st.s st.p prm.delta
          { st with s := st.s + tau • st.p, halted := true, truncated := true }
        else
          let rz := @inner ℝ V _ st.r st.z
          let alpha := rz / curv
          let sNext := st.s + alpha • st.p
          if prm.delta < ‖sNext‖ then
            let tau := trBoundaryStep st.s st.p prm.delta
            { st with s := st.s + tau • st.p, halted := true, truncated := true }
          else
            let rNext := st.r + alpha • H st.p
            let zNext := M rNext
            let rzNext := @inner ℝ V _ rNext zNext
            let beta := rzNext / rz
            let pNext := -zNext + beta • st.p
            let stop := decide (‖rNext‖ ≤ r0Norm * min (r0Norm ^ prm.exponent) prm.kappa)
            { s := sNext, r := rNext, z := zNext, p := pNext, halted := stop,
              truncated := false } :=
  rfl

/-- Unfolding lemma for `tcgRun`. -/
theorem tcgRun_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H M : V →ₗ[ℝ] V) (g : V) (n : ℕ) :
    tcgRun prm H M g n =
      Nat.repeat (tcgStep prm H M ‖g‖) n
        { s := 0, r := g, z := M g, p := -(M g), halted := decide (‖g‖ = 0),
          truncated := false } :=
  rfl

/-- `gaussianDensity` is strictly positive whenever `cov` is positive definite. -/
theorem gaussianDensity_pos {d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianDensity μ cov x := by
  rw [gaussianDensity_def]
  have hpi : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hdet : 0 < (cov.det) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hcov.det_pos _
  exact mul_pos (mul_pos hpi hdet) (Real.exp_pos _)

/-- `qGaussian` is strictly positive whenever `S` is positive definite. -/
theorem qGaussian_pos {d : ℕ} (y : Fin (d + 1) → ℝ)
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    0 < qGaussian y S := by
  rw [qGaussian_def]
  have hpi : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hdet : 0 < (S.det) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hS.det_pos _
  exact mul_pos (mul_pos hpi hdet) (Real.exp_pos _)

/-- `qGaussian y S = √(2π) * exp(1/2) * p_N(y; 0, S)` (`RiemSetting_GMM.tex`, line 115). -/
theorem qGaussian_eq_mul_gaussianDensity_zero {d : ℕ} (y : Fin (d + 1) → ℝ)
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    qGaussian y S = Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ) *
      gaussianDensity 0 S (WithLp.toLp 2 y) := by
  rw [qGaussian_def, gaussianDensity_def]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrpow : Real.sqrt (2 * Real.pi) * (2 * Real.pi) ^ (-((d + 1 : ℕ) : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h2pi]
    congr 1
    push_cast
    ring
  have hexp : Real.exp (1 / 2 : ℝ) *
      Real.exp (-(1 / 2 : ℝ) * (y - 0) ⬝ᵥ (S⁻¹ *ᵥ (y - 0))) =
      Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ (S⁻¹ *ᵥ y))) := by
    rw [← Real.exp_add]
    congr 1
    simp only [sub_zero]
    ring
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ (S⁻¹ *ᵥ y)))
      = (Real.sqrt (2 * Real.pi) * (2 * Real.pi) ^ (-((d + 1 : ℕ) : ℝ) / 2)) *
          S.det ^ (-(1 : ℝ) / 2) *
          (Real.exp (1 / 2 : ℝ) *
            Real.exp (-(1 / 2 : ℝ) * (y - 0) ⬝ᵥ (S⁻¹ *ᵥ (y - 0)))) := by
        rw [hrpow, hexp]
    _ = Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ) *
          ((2 * Real.pi) ^ (-((d + 1 : ℕ) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-(1 / 2 : ℝ) *
              ((WithLp.toLp 2 y).ofLp - (0 : EuclideanSpace ℝ (Fin (d + 1))).ofLp) ⬝ᵥ
              (S⁻¹ *ᵥ ((WithLp.toLp 2 y).ofLp - (0 : EuclideanSpace ℝ (Fin (d + 1))).ofLp)))) := by
        simp only [WithLp.ofLp_zero]
        ring

/-- Softmax denominator $\sum_{k=1}^K \exp(\eta_k)$ is strictly positive for $K \ge 1$. -/
theorem sum_exp_fullEta_pos {K : ℕ} [NeZero K] (η : Fin (K - 1) → ℝ) :
    0 < ∑ k : Fin K, Real.exp (fullEta η k) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Softmax mixing weights are strictly positive for $K \ge 1$. -/
theorem softmaxWeight_pos {K : ℕ} [NeZero K] (η : Fin (K - 1) → ℝ) (j : Fin K) :
    0 < softmaxWeight η j :=
  div_pos (Real.exp_pos _) (sum_exp_fullEta_pos η)

/-- Softmax mixing weights sum to $1$ for $K \ge 1$. -/
@[simp]
theorem sum_softmaxWeight_eq_one {K : ℕ} [NeZero K] (η : Fin (K - 1) → ℝ) :
    ∑ j : Fin K, softmaxWeight η j = 1 := by
  simp only [softmaxWeight, ← Finset.sum_div]
  exact div_self (ne_of_gt (sum_exp_fullEta_pos η))

/-- Softmax mixing weights lie in the open probability simplex $\Delta_K$ for $K \ge 1$. -/
theorem isOpenSimplex_softmaxWeight {K : ℕ} [NeZero K] (η : Fin (K - 1) → ℝ) :
    IsOpenSimplex (softmaxWeight η) :=
  ⟨softmaxWeight_pos η, sum_softmaxWeight_eq_one η⟩

/-- Component density $h^i(\theta_j)$ is strictly positive for $K \ge 1$ and $S_j \succ 0$. -/
theorem compDensity_pos {d K m : ℕ} [NeZero K]
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : IsReformulatedParam S) (η : Fin (K - 1) → ℝ) (i : Fin m) (j : Fin K) :
    0 < compDensity x S η i j :=
  mul_pos (softmaxWeight_pos η j) (qGaussian_pos (augObs (x i)) (hS j))

/-- Posterior responsibilities $f_l^i(\theta)$ are strictly positive for $K \ge 1$ and
$S_j \succ 0$. -/
theorem responsibility_pos {d K m : ℕ} [NeZero K]
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : IsReformulatedParam S) (η : Fin (K - 1) → ℝ) (i : Fin m) (l : Fin K) :
    0 < responsibility x S η i l :=
  div_pos (compDensity_pos x hS η i l)
    (Finset.sum_pos (fun j _ ↦ compDensity_pos x hS η i j) Finset.univ_nonempty)

/-- Posterior responsibilities $f_l^i(\theta)$ sum to $1$ over $l \in \mathrm{Fin}\,K$. -/
@[simp]
theorem sum_responsibility_eq_one {d K m : ℕ} [NeZero K]
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : IsReformulatedParam S) (η : Fin (K - 1) → ℝ) (i : Fin m) :
    ∑ l : Fin K, responsibility x S η i l = 1 := by
  simp only [responsibility, ← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun j _ ↦ compDensity_pos x hS η i j)
    Finset.univ_nonempty))

end BasicAPI

end Papers.arxiv_2104_14957
