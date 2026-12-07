module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youhei Akimoto, "Saddle Point Optimization
   with Approximate Minimization Oracle", arXiv:2103.15985 (v2),
   https://arxiv.org/abs/2103.15985, DOI: https://doi.org/10.1145/3449639.3459266. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.SaddlePoint

/-!
# Core Definitions for Saddle Point Optimization with Approximate Minimization Oracle

This module defines the mathematical objects from Sections 2–4 of Youhei Akimoto,
*Saddle Point Optimization with Approximate Minimization Oracle* (`arXiv:2103.15985v2`):
partial gradients, Hessian blocks, (local/global, strict) saddle points, (locally/globally)
strongly convex–concave functions, Schur-complement matrices `G_{x,x}` and `G_{y,y}`,
exact and quadratic-approximate suboptimality errors `G` and `\tilde{G}`, approximate
minimization oracles `M_{\epsilon,r}^A`, the oracle-based update algorithm, the interaction
singular value `\bar{\sigma}`, and the global function class `\mathcal{F}`.
-/

namespace Papers.arxiv_2103_15985

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology

public section

/-- Partial gradient of `f : ℝ^m × ℝ^n → ℝ` with respect to `x ∈ ℝ^m`, defined via
coordinate partial derivatives along the standard orthonormal basis of `EuclideanSpace ℝ (Fin m)`.
-/
noncomputable def gradX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m =>
    fderiv ℝ (fun x' => f (x', p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)))

/-- Partial gradient of `f : ℝ^m × ℝ^n → ℝ` with respect to `y ∈ ℝ^n`, defined via
coordinate partial derivatives along the standard orthonormal basis of `EuclideanSpace ℝ (Fin n)`.
-/
noncomputable def gradY {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n =>
    fderiv ℝ (fun y' => f (p.1, y')) p.2 (EuclideanSpace.single j (1 : ℝ)))

/-- The `x,x`-Hessian block `H_{x,x}(x, y)` whose `(i, j)` entry is
`∂²f / (∂x_i ∂x_j)` evaluated at `p = (x, y)` (Section 2, `gecco.tex:247`). -/
noncomputable def hessXX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of (fun i j =>
    (fderiv ℝ (fun x' => gradX f (x', p.2)) p.1 (EuclideanSpace.single j (1 : ℝ))).ofLp i)

/-- The `x,y`-Hessian block `H_{x,y}(x, y)` whose `(i, j)` entry is
`∂²f / (∂x_i ∂y_j)` evaluated at `p = (x, y)` (Section 2, `gecco.tex:247`). -/
noncomputable def hessXY {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of (fun i j =>
    (fderiv ℝ (fun y' => gradX f (p.1, y')) p.2 (EuclideanSpace.single j (1 : ℝ))).ofLp i)

/-- The `y,x`-Hessian block `H_{y,x}(x, y)` whose `(i, j)` entry is
`∂²f / (∂y_i ∂x_j)` evaluated at `p = (x, y)` (Section 2, `gecco.tex:247`). -/
noncomputable def hessYX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of (fun i j =>
    (fderiv ℝ (fun x' => gradY f (x', p.2)) p.1 (EuclideanSpace.single j (1 : ℝ))).ofLp i)

/-- The `y,y`-Hessian block `H_{y,y}(x, y)` whose `(i, j)` entry is
`∂²f / (∂y_i ∂y_j)` evaluated at `p = (x, y)` (Section 2, `gecco.tex:247`). -/
noncomputable def hessYY {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j =>
    (fderiv ℝ (fun y' => gradY f (p.1, y')) p.2 (EuclideanSpace.single j (1 : ℝ))).ofLp i)

/-- Jacobian matrix `J_g(z)` of `g : ℝ^ℓ → ℝ^k` whose `(i, j)` entry is `∂g_i / ∂z_j`
evaluated at `z` (Section 2, `gecco.tex:248`). -/
noncomputable def jacobianMat {ℓ k : ℕ}
    (g : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin ℓ)) : Matrix (Fin k) (Fin ℓ) ℝ :=
  Matrix.of (fun i j => (fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ))).ofLp i)

/-- A local min–max saddle point `(x*, y*)` of `f` on `ℝ^m × ℝ^n` (Section 2, `gecco.tex:255`). -/
@[expose] def IsLocalSaddlePoint {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ Ex Ey, Ex ∈ 𝓝 xStar ∧ Ey ∈ 𝓝 yStar ∧
    IsSaddlePointOn Ex Ey (Function.curry f) xStar yStar

/-- A strict local min–max saddle point `(x*, y*)` of `f` (Section 2, `gecco.tex:255`):
there exist neighborhoods `Ex` of `x*` and `Ey` of `y*` such that
`f(x, y*) > f(x*, y*)` for all `x ∈ Ex \ {x*}` and `f(x*, y*) > f(x*, y)` for all `y ∈ Ey \ {y*}`.
-/
@[expose] def IsStrictLocalSaddlePoint {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ Ex Ey, Ex ∈ 𝓝 xStar ∧ Ey ∈ 𝓝 yStar ∧
    (∀ x ∈ Ex, x ≠ xStar → f (xStar, yStar) < f (x, yStar)) ∧
    (∀ y ∈ Ey, y ≠ yStar → f (xStar, y) < f (xStar, yStar))

/-- A global min–max saddle point `(x*, y*)` of `f` (Section 2, `gecco.tex:256`). -/
@[expose] def IsGlobalSaddlePoint {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsSaddlePointOn Set.univ Set.univ (Function.curry f) xStar yStar

/-- A strict global min–max saddle point `(x*, y*)` of `f` (Section 2, `gecco.tex:256`). -/
@[expose] def IsStrictGlobalSaddlePoint {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ x, x ≠ xStar → f (xStar, yStar) < f (x, yStar)) ∧
  (∀ y, y ≠ yStar → f (xStar, y) < f (xStar, yStar))

/-- Second-order strict saddle point condition for `f ∈ C²` (Section 2, `gecco.tex:258`):
`(x*, y*)` is a critical point with `H_{x,x}(x*, y*) ≻ 0` and `H_{y,y}(x*, y*) ≺ 0`. -/
@[expose] def IsStrictC2SaddlePoint {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  gradX f (xStar, yStar) = 0 ∧ gradY f (xStar, yStar) = 0 ∧
  (hessXX f (xStar, yStar)).PosDef ∧ (-hessYY f (xStar, yStar)).PosDef

/-- `f` is `μ`-strongly convex–concave on `Ex × Ey` with `μ > 0` (Section 2, `gecco.tex:262`). -/
@[expose] def IsStrongConvexConcaveOn {m n : ℕ}
    (Ex : Set (EuclideanSpace ℝ (Fin m))) (Ey : Set (EuclideanSpace ℝ (Fin n))) (μ : ℝ)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < μ ∧
  (∀ y ∈ Ey, StrongConvexOn Ex μ (fun x => f (x, y))) ∧
  (∀ x ∈ Ex, StrongConcaveOn Ey μ (fun y => f (x, y)))

/-- `f` is globally `μ`-strongly convex–concave on `ℝ^m × ℝ^n` (Section 2, `gecco.tex:262`). -/
@[expose] def IsStrongConvexConcave {m n : ℕ} (μ : ℝ)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsStrongConvexConcaveOn Set.univ Set.univ μ f

/-- `f` is locally strongly convex–concave in an open convex neighborhood `Ex × Ey`
around `(x*, y*)` (Section 2, `gecco.tex:262`). -/
@[expose] def IsLocallyStrongConvexConcave {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ Ex Ey μ, IsOpen Ex ∧ IsOpen Ey ∧ Convex ℝ Ex ∧ Convex ℝ Ey ∧
    xStar ∈ Ex ∧ yStar ∈ Ey ∧ IsStrongConvexConcaveOn Ex Ey μ f

/-- The Schur-complement matrix `G_{x,x}(x, y) = H_{x,x} + H_{x,y} (-H_{y,y})⁻¹ H_{y,x}`
(Equation (6), `gecco.tex:296`). -/
noncomputable def schurGXX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin m) ℝ :=
  hessXX f (x, y) + hessXY f (x, y) * (-hessYY f (x, y))⁻¹ * hessYX f (x, y)

/-- The Schur-complement matrix `G_{y,y}(x, y) = (-H_{y,y}) + H_{y,x} H_{x,x}⁻¹ H_{x,y}`
(Equation (6), `gecco.tex:297`). -/
noncomputable def schurGYY {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (-hessYY f (x, y)) + hessYX f (x, y) * (hessXX f (x, y))⁻¹ * hessXY f (x, y)

/-- Squared `A`-norm `‖z‖_A² = zᵀ A z` for a matrix `A` and vector `z`
(Equation (7), `gecco.tex:303`, and Section 3, `gecco.tex:318`). -/
noncomputable def matrixNormSq {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (z : EuclideanSpace ℝ (Fin ℓ)) : ℝ :=
  z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)

/-- `A`-norm `‖z‖_A = (zᵀ A z)^{1/2}` (Equation (7), `gecco.tex:303`, and `gecco.tex:318`). -/
noncomputable def matrixNorm {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (z : EuclideanSpace ℝ (Fin ℓ)) : ℝ :=
  Real.sqrt (matrixNormSq A z)

/-- Closed `A`-norm ball `U_A(z, r) = {z' ∈ ℝ^ℓ : ‖z' - z‖_A ≤ r}` (`gecco.tex:318`).
When `r = ⊤ : WithTop ℝ`, this equals `Set.univ` (`r = ∞` in Theorem 4.1, `gecco.tex:407`). -/
def matrixBall {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (z : EuclideanSpace ℝ (Fin ℓ)) (r : WithTop ℝ) : Set (EuclideanSpace ℝ (Fin ℓ)) :=
  {z' | (matrixNorm A (z' - z) : WithTop ℝ) ≤ r}

/-- Exact (local or global) suboptimality error
`G(x, y) = sup_{y' ∈ Ey} f(x, y') - inf_{x' ∈ Ex} f(x', y)`
(Equations (3)–(4), `gecco.tex:271, 281`). -/
noncomputable def suboptErrorOn {m n : ℕ}
    (Ex : Set (EuclideanSpace ℝ (Fin m))) (Ey : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun y' => f (x, y')) '' Ey) - sInf ((fun x' => f (x', y)) '' Ex)

/-- Global suboptimality error `G(x, y) = sup_{y'} f(x, y') - inf_{x'} f(x', y)`
(Equation (3), `gecco.tex:271`). -/
noncomputable def suboptError {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  suboptErrorOn Set.univ Set.univ f x y

/-- Quadratic approximation of the suboptimality error
`\tilde{G}(x, y) = ‖x - x*‖_{G_{x,x}^*}² / 2 + ‖y - y*‖_{G_{y,y}^*}² / 2`
(Equation (5), `gecco.tex:290`). -/
noncomputable def approxSuboptError {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  matrixNormSq (schurGXX f xStar yStar) (x - xStar) / 2 +
  matrixNormSq (schurGYY f xStar yStar) (y - yStar) / 2

/-- Strict unique minimizer predicate `z* = argmin_{z' ∈ s} g(z')` (`gecco.tex:320`). -/
@[expose] def IsUniqueMinOn {ℓ : ℕ} (g : EuclideanSpace ℝ (Fin ℓ) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin ℓ))) (zStar : EuclideanSpace ℝ (Fin ℓ)) : Prop :=
  zStar ∈ s ∧ ∀ z' ∈ s, z' ≠ zStar → g zStar < g z'

/-- Approximate local minimization oracle `M_{ε, r}^A` satisfying the squared-distance contraction
condition `‖M(g, z) - z*‖_A² ≤ ε ‖z - z*‖_A²` whenever `z*` is the unique minimizer of `g` on
`U_A(z, r)` (Equation (9), `gecco.tex:324`). -/
@[expose] def IsApproxMinOracle {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (ε : ℝ) (r : WithTop ℝ)
    (M : (EuclideanSpace ℝ (Fin ℓ) → ℝ) → EuclideanSpace ℝ (Fin ℓ) →
      EuclideanSpace ℝ (Fin ℓ)) : Prop :=
  ∀ (g : EuclideanSpace ℝ (Fin ℓ) → ℝ) (z zStar : EuclideanSpace ℝ (Fin ℓ)),
    IsUniqueMinOn g (matrixBall A z r) zStar →
    matrixNormSq A (M g z - zStar) ≤ ε * matrixNormSq A (z - zStar)

/-- One iteration of the oracle-based saddle point optimization algorithm (Equation (10),
`gecco.tex:339-340`):
`x_{t+1} = (1 - η) x_t + η M_x(f(·, y_t), x_t)`,
`y_{t+1} = (1 - η) y_t + η M_y(-f(x_t, ·), y_t)`. -/
def oracleStep {m n : ℕ}
    (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : ℝ) (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  ((1 - η) • p.1 + η • Mx (fun x' => f (x', p.2)) p.1,
   (1 - η) • p.2 + η • My (fun y' => -f (p.1, y')) p.2)

/-- The `t`-th iterate `(x_t, y_t)` of Equation (10) starting from `(x_0, y_0)`. -/
def oracleIter {m n : ℕ}
    (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : ℝ) (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin m)) (y0 : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  (oracleStep Mx My η f)^[t] (x0, y0)

/-- The normalized interaction matrix
`B = √(G_{x,x}^*) (H_{x,x}^*)⁻¹ H_{x,y}^* (√(G_{y,y}^*))⁻¹` (Theorem 4.1, `gecco.tex:405`). -/
noncomputable def interactionMatrix {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  CFC.sqrt (schurGXX f xStar yStar) * (hessXX f (xStar, yStar))⁻¹ *
    hessXY f (xStar, yStar) * (CFC.sqrt (schurGYY f xStar yStar))⁻¹

/-- Greatest singular value `\bar{\sigma}` of the normalized interaction matrix
`√(G_{x,x}^*) (H_{x,x}^*)⁻¹ H_{x,y}^* (√(G_{y,y}^*))⁻¹` (Theorem 4.1, `gecco.tex:405`),
represented by the canonical `L²` operator norm `‖·‖` in `Matrix.Norms.L2Operator`. -/
noncomputable def barSigma {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖interactionMatrix f xStar yStar‖

/-- Hessian-ratio deviation
`\Delta_{x,y}(x, y) = H_{x,x}(x, y)⁻¹ H_{x,y}(x, y) - (H_{x,x}^*)⁻¹ H_{x,y}^*`
(Section 4.1, `gecco.tex:383`). -/
noncomputable def deltaXY {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  (hessXX f (x, y))⁻¹ * hessXY f (x, y) -
    (hessXX f (xStar, yStar))⁻¹ * hessXY f (xStar, yStar)

/-- Hessian-ratio deviation
`\Delta_{y,x}(x, y) = H_{y,y}(x, y)⁻¹ H_{y,x}(x, y) - (H_{y,y}^*)⁻¹ H_{y,x}^*`
(Section 4.1, `gecco.tex:384`, correcting the typographical subscript `\Delta_{x,y}`). -/
noncomputable def deltaYX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin m) ℝ :=
  (hessYY f (x, y))⁻¹ * hessYX f (x, y) -
    (hessYY f (xStar, yStar))⁻¹ * hessYX f (xStar, yStar)

/-- The function class `\mathcal{F}` with deviation parameter `δ ∈ [0, 1)`
(Section 4.1, `gecco.tex:378-396`): `f ∈ C²` is globally strongly convex–concave with global
saddle point `(x*, y*)` and satisfies the two uniform singular-value bounds in Equation (12). -/
@[expose] def InGlobalClassF {m n : ℕ} (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ δ ∧ δ < 1 ∧ ContDiff ℝ 2 f ∧
  (∃ μ, IsStrongConvexConcave μ f) ∧
  IsGlobalSaddlePoint f xStar yStar ∧
  (∀ x y,
    ‖CFC.sqrt (schurGXX f xStar yStar) * deltaXY f xStar yStar x y *
      (CFC.sqrt (schurGYY f xStar yStar))⁻¹‖ ≤ δ) ∧
  (∀ x y,
    ‖CFC.sqrt (schurGYY f xStar yStar) * deltaYX f xStar yStar x y *
      (CFC.sqrt (schurGXX f xStar yStar))⁻¹‖ ≤ δ)

/-- Maximum admissible learning rate threshold `\bar{\eta}(σ, ρ) = 2 (1 - ρ) / (1 + σ² - ρ²)`
(Equations (13) and (15), `gecco.tex:430, 459`). -/
noncomputable def etaThreshold (σ ρ : ℝ) : ℝ :=
  2 * (1 - ρ) / (1 + σ ^ 2 - ρ ^ 2)

/-- Linear convergence rate upper bound `γ(η, σ, ρ) = ((1 - η)² + η² σ²)^{1/2} + η ρ`
(Theorems 4.1 and 4.2, `gecco.tex:436-437, 461-462`). -/
noncomputable def rateBound (η σ ρ : ℝ) : ℝ :=
  Real.sqrt ((1 - η) ^ 2 + η ^ 2 * σ ^ 2) + η * ρ

/-- Repaired effective error parameter `ρ_{glc} = δ + √\bar{ε} · (√(1 + \bar{σ}²) + δ)`
for global linear convergence (Theorem 4.1 repair; see `README.md`, Formalization Notes). -/
noncomputable def repairedGlobalErr (σ εBar δ : ℝ) : ℝ :=
  δ + Real.sqrt εBar * (Real.sqrt (1 + σ ^ 2) + δ)

/-- Repaired effective oracle error parameter `ρ_{llc} = √\bar{ε} · √(1 + \bar{σ}²)`
for local linear convergence (Theorem 4.2 repair; see `README.md`, Formalization Notes). -/
noncomputable def repairedLocalErr (σ εBar : ℝ) : ℝ :=
  Real.sqrt εBar * Real.sqrt (1 + σ ^ 2)

/-! ### Basic API and Simplification Lemmas -/

lemma gradX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    gradX f p = WithLp.toLp 2 (fun i : Fin m =>
      fderiv ℝ (fun x' => f (x', p.2)) p.1 (EuclideanSpace.single i (1 : ℝ))) := by rfl

lemma gradY_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    gradY f p = WithLp.toLp 2 (fun j : Fin n =>
      fderiv ℝ (fun y' => f (p.1, y')) p.2 (EuclideanSpace.single j (1 : ℝ))) := by rfl

@[simp]
lemma gradX_ofLp {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (gradX f p).ofLp i =
      fderiv ℝ (fun x' => f (x', p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) := by rfl

@[simp]
lemma gradY_ofLp {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (gradY f p).ofLp j =
      fderiv ℝ (fun y' => f (p.1, y')) p.2 (EuclideanSpace.single j (1 : ℝ)) := by rfl

@[simp]
lemma hessXX_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (i j : Fin m) :
    hessXX f p i j =
      (fderiv ℝ (fun x' => gradX f (x', p.2)) p.1 (EuclideanSpace.single j (1 : ℝ))).ofLp i := by
  rfl

@[simp]
lemma hessXY_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    hessXY f p i j =
      (fderiv ℝ (fun y' => gradX f (p.1, y')) p.2 (EuclideanSpace.single j (1 : ℝ))).ofLp i := by
  rfl

@[simp]
lemma hessYX_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    hessYX f p i j =
      (fderiv ℝ (fun x' => gradY f (x', p.2)) p.1 (EuclideanSpace.single j (1 : ℝ))).ofLp i := by
  rfl

@[simp]
lemma hessYY_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessYY f p i j =
      (fderiv ℝ (fun y' => gradY f (p.1, y')) p.2 (EuclideanSpace.single j (1 : ℝ))).ofLp i := by
  rfl

@[simp]
lemma jacobianMat_apply {ℓ k : ℕ}
    (g : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin ℓ)) (i : Fin k) (j : Fin ℓ) :
    jacobianMat g z i j = (fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ))).ofLp i := by rfl

lemma schurGXX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    schurGXX f x y =
      hessXX f (x, y) + hessXY f (x, y) * (-hessYY f (x, y))⁻¹ * hessYX f (x, y) := by rfl

lemma schurGYY_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    schurGYY f x y =
      (-hessYY f (x, y)) + hessYX f (x, y) * (hessXX f (x, y))⁻¹ * hessXY f (x, y) := by rfl

lemma matrixNormSq_def {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (z : EuclideanSpace ℝ (Fin ℓ)) :
    matrixNormSq A z = z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) := by rfl

lemma matrixNorm_def {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (z : EuclideanSpace ℝ (Fin ℓ)) :
    matrixNorm A z = Real.sqrt (matrixNormSq A z) := by rfl

@[simp]
lemma matrixNormSq_zero {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    matrixNormSq A 0 = 0 := by
  simp [matrixNormSq_def]

@[simp]
lemma matrixNorm_zero {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    matrixNorm A 0 = 0 := by
  simp [matrixNorm_def]

@[simp]
lemma mem_matrixBall_iff {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (z z' : EuclideanSpace ℝ (Fin ℓ)) (r : WithTop ℝ) :
    z' ∈ matrixBall A z r ↔ (matrixNorm A (z' - z) : WithTop ℝ) ≤ r := by rfl

@[simp]
lemma matrixBall_top {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (z : EuclideanSpace ℝ (Fin ℓ)) :
    matrixBall A z ⊤ = Set.univ := by
  ext z'
  simp

lemma mem_matrixBall_coe_iff {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (z z' : EuclideanSpace ℝ (Fin ℓ)) (r : ℝ) :
    z' ∈ matrixBall A z (r : WithTop ℝ) ↔ matrixNorm A (z' - z) ≤ r := by
  simp [matrixBall]

lemma suboptErrorOn_def {m n : ℕ}
    (Ex : Set (EuclideanSpace ℝ (Fin m))) (Ey : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    suboptErrorOn Ex Ey f x y =
      sSup ((fun y' => f (x, y')) '' Ey) - sInf ((fun x' => f (x', y)) '' Ex) := by rfl

lemma suboptError_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    suboptError f x y = suboptErrorOn Set.univ Set.univ f x y := by rfl

lemma approxSuboptError_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    approxSuboptError f xStar yStar x y =
      matrixNormSq (schurGXX f xStar yStar) (x - xStar) / 2 +
      matrixNormSq (schurGYY f xStar yStar) (y - yStar) / 2 := by rfl

@[simp]
lemma approxSuboptError_self {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) :
    approxSuboptError f xStar yStar xStar yStar = 0 := by
  simp [approxSuboptError_def]

@[simp]
lemma oracleStep_fst {m n : ℕ}
    (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : ℝ) (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (oracleStep Mx My η f p).1 =
      (1 - η) • p.1 + η • Mx (fun x' => f (x', p.2)) p.1 := by rfl

@[simp]
lemma oracleStep_snd {m n : ℕ}
    (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : ℝ) (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (oracleStep Mx My η f p).2 =
      (1 - η) • p.2 + η • My (fun y' => -f (p.1, y')) p.2 := by rfl

@[simp]
lemma oracleIter_zero {m n : ℕ}
    (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : ℝ) (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin m)) (y0 : EuclideanSpace ℝ (Fin n)) :
    oracleIter Mx My η f x0 y0 0 = (x0, y0) := by rfl

@[simp]
lemma oracleIter_succ {m n : ℕ}
    (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : ℝ) (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin m)) (y0 : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    oracleIter Mx My η f x0 y0 (t + 1) =
      oracleStep Mx My η f (oracleIter Mx My η f x0 y0 t) := by
  exact Function.iterate_succ_apply' (oracleStep Mx My η f) t (x0, y0)

lemma interactionMatrix_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) :
    interactionMatrix f xStar yStar =
      CFC.sqrt (schurGXX f xStar yStar) * (hessXX f (xStar, yStar))⁻¹ *
        hessXY f (xStar, yStar) * (CFC.sqrt (schurGYY f xStar yStar))⁻¹ := by rfl

lemma barSigma_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) :
    barSigma f xStar yStar = ‖interactionMatrix f xStar yStar‖ := by rfl

lemma barSigma_nonneg {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) :
    0 ≤ barSigma f xStar yStar := by
  exact norm_nonneg _

lemma deltaXY_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    deltaXY f xStar yStar x y =
      (hessXX f (x, y))⁻¹ * hessXY f (x, y) -
        (hessXX f (xStar, yStar))⁻¹ * hessXY f (xStar, yStar) := by rfl

lemma deltaYX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    deltaYX f xStar yStar x y =
      (hessYY f (x, y))⁻¹ * hessYX f (x, y) -
        (hessYY f (xStar, yStar))⁻¹ * hessYX f (xStar, yStar) := by rfl

@[simp]
lemma deltaXY_self {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) :
    deltaXY f xStar yStar xStar yStar = 0 := by
  simp [deltaXY_def]

@[simp]
lemma deltaYX_self {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) :
    deltaYX f xStar yStar xStar yStar = 0 := by
  simp [deltaYX_def]

lemma etaThreshold_def (σ ρ : ℝ) :
    etaThreshold σ ρ = 2 * (1 - ρ) / (1 + σ ^ 2 - ρ ^ 2) := by rfl

lemma rateBound_def (η σ ρ : ℝ) :
    rateBound η σ ρ = Real.sqrt ((1 - η) ^ 2 + η ^ 2 * σ ^ 2) + η * ρ := by rfl

lemma repairedGlobalErr_def (σ εBar δ : ℝ) :
    repairedGlobalErr σ εBar δ = δ + Real.sqrt εBar * (Real.sqrt (1 + σ ^ 2) + δ) := by rfl

lemma repairedLocalErr_def (σ εBar : ℝ) :
    repairedLocalErr σ εBar = Real.sqrt εBar * Real.sqrt (1 + σ ^ 2) := by rfl

@[simp]
lemma repairedGlobalErr_zero (σ δ : ℝ) :
    repairedGlobalErr σ 0 δ = δ := by
  simp [repairedGlobalErr_def]

@[simp]
lemma repairedLocalErr_zero (σ : ℝ) :
    repairedLocalErr σ 0 = 0 := by
  simp [repairedLocalErr_def]

end

end Papers.arxiv_2103_15985
