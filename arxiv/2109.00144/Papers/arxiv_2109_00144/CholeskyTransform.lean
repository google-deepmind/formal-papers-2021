module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Hitting distribution of a correlated planar Brownian motion in a disk", arXiv:2109.00144
   (v1), https://arxiv.org/abs/2109.00144, DOI: https://doi.org/10.3390/math10040536. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import PaperLib.Probability.BrownianMotion.Planar.Correlated
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

/-!
# Cholesky-Rotation Linear Transformation from the Disk to the Canonical Ellipse

This module formalizes Sections 1 and 2 of Manfred Marvin Marchione and Enzo Orsingher, *Hitting
distribution of a correlated planar Brownian motion in a disk* (`arXiv:2109.00144v3`), under
standard Lean axioms.

Given a disk $C_R = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 < R^2\}$ of radius $R > 0$ and a
correlation parameter $\rho \in (-1, 1) \setminus \{0\}$, the linear transformation
$$T(\rho) = \begin{pmatrix}
  \frac{1}{\sqrt{2(1 - |\rho|)}} & -\frac{\mathrm{sgn}(\rho)}{\sqrt{2(1 - |\rho|)}} \\
  \frac{\mathrm{sgn}(\rho)}{\sqrt{2(1 + |\rho|)}} & \frac{1}{\sqrt{2(1 + |\rho|)}}
\end{pmatrix} = M(\rho) N(\rho)$$
factorizes into the Cholesky covariance factor $N(\rho)$ and a counterclockwise rotation
$M(\rho)$ of angle $\alpha = \mathrm{sgn}(\rho)\arctan\sqrt{(1 - |\rho|)/(1 + |\rho|)}$.
It maps the open disk $C_R$ onto the open canonical ellipse
$E = \{(w, z) \in \mathbb{R}^2 : w^2 / a^2 + z^2 / b^2 < 1\}$ with semi-axes
$a = R / \sqrt{1 - |\rho|}$ and $b = R / \sqrt{1 + |\rho|}$, transforms the correlated generator
$\partial_x^2 + 2\rho \partial_{xy} + \partial_y^2$ into the standard planar Laplacian
$\partial_w^2 + \partial_z^2$, and transforms a $\rho$-correlated planar Brownian motion into an
independent planar Brownian motion.

## Main declarations

* `Papers.arxiv_2109_00144.ellipseSemiMajor`, `Papers.arxiv_2109_00144.ellipseSemiMinor`,
  `Papers.arxiv_2109_00144.canonicalEllipse`,
  `Papers.arxiv_2109_00144.canonicalEllipseBoundary`: semi-axes $a, b$, open canonical ellipse
  $E$, and boundary $\partial E$.
* `Papers.arxiv_2109_00144.choleskyMatrix`, `Papers.arxiv_2109_00144.rotationMatrixM`,
  `Papers.arxiv_2109_00144.choleskyFactorN`,
  `Papers.arxiv_2109_00144.choleskyRotationAngle`,
  `Papers.arxiv_2109_00144.choleskyMatrix_eq_mul`: $2 \times 2$ transformation matrix and its
  Cholesky-rotation decomposition $T(\rho) = M(\rho) N(\rho)$.
* `Papers.arxiv_2109_00144.choleskyLinearMap`,
  `Papers.arxiv_2109_00144.choleskyLinearEquiv`,
  `Papers.arxiv_2109_00144.choleskyLinearMap_mem_canonicalEllipse_iff`,
  `Papers.arxiv_2109_00144.choleskyLinearMap_mem_canonicalEllipseBoundary_iff`: continuous linear
  equivalence on `EuclideanSpace ℝ (Fin 2)` mapping `Metric.ball 0 R` onto `canonicalEllipse R ρ`
  and `Metric.sphere 0 R` onto `canonicalEllipseBoundary R ρ`.
* `Papers.arxiv_2109_00144.correlatedLaplacian`,
  `Papers.arxiv_2109_00144.correlatedLaplacian_eq_laplacian_comp_choleskyLinearMap`,
  `Papers.arxiv_2109_00144.eqOn_of_correlatedLaplacian_eq_zero`: pullback of the correlated
  differential operator to the planar Laplacian and uniqueness of the correlated Dirichlet problem.
* `Papers.arxiv_2109_00144.choleskyDecorrelatedBM`,
  `Papers.arxiv_2109_00144.IsCorrelatedBrownian.isIndepBrownian_choleskyDecorrelatedBM`,
  `Papers.arxiv_2109_00144.firstExitTime_ball_eq_firstExitTime_canonicalEllipse`: decorrelation
  of a correlated planar Brownian motion under $T(\rho)$ and identification of disk and ellipse
  exit times.

## Source correspondence

Corresponds to Sections 1–2 (`Introduction` and `Cholesky decomposition: transforming the circle
into an ellipse`) of `MarchioneOrsingherManuscript.tex`
(`arXiv:2109.00144v3`):
* Correlated Dirichlet problem (``, ``):
  `correlatedLaplacian`, `eqOn_of_correlatedLaplacian_eq_zero`.
* Linear transformation and Cholesky-rotation factorization (``,
  ``): `choleskyMatrix`, `rotationMatrixM`, `choleskyFactorN`,
  `choleskyRotationAngle`, `choleskyMatrix_eq_mul`, `choleskyLinearMap`,
  `choleskyLinearEquiv`, `correlatedLaplacian_eq_laplacian_comp_choleskyLinearMap`.
* Canonical ellipse and transformed Dirichlet problem (``,
  ``): `ellipseSemiMajor`, `ellipseSemiMinor`, `canonicalEllipse`,
  `canonicalEllipseBoundary`, `choleskyLinearMap_mem_canonicalEllipse_iff`,
  `choleskyLinearMap_mem_canonicalEllipseBoundary_iff`,
  `IsCorrelatedBrownian.isIndepBrownian_choleskyDecorrelatedBM`,
  `firstExitTime_ball_eq_firstExitTime_canonicalEllipse`.

## Formalization Notes

None. (Note: at $\rho = 0$, `Real.sign 0 = 0` in Lean's standard convention, whereas the
non-degenerate ellipse regime $a > b > 0$ requires $\rho \in (-1, 1) \setminus \{0\}$; at
$\rho = 0$ the disk $C_R$ is already circular with $a = b = R$.)
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric PaperLib.ProbabilityTheory ProbabilityTheory Set
  Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2109_00144

/-! ### Semi-axes and Canonical Ellipse -/

/-- Major semi-axis $a = R / \sqrt{1 - |\rho|}$ of the transformed canonical ellipse. -/
noncomputable def ellipseSemiMajor (R ρ : ℝ) : ℝ :=
  R / Real.sqrt (1 - |ρ|)

/-- Definitional unfolding of `ellipseSemiMajor`. -/
theorem ellipseSemiMajor_def (R ρ : ℝ) :
    ellipseSemiMajor R ρ = R / Real.sqrt (1 - |ρ|) := rfl

/-- Minor semi-axis $b = R / \sqrt{1 + |\rho|}$ of the transformed canonical ellipse. -/
noncomputable def ellipseSemiMinor (R ρ : ℝ) : ℝ :=
  R / Real.sqrt (1 + |ρ|)

/-- Definitional unfolding of `ellipseSemiMinor`. -/
theorem ellipseSemiMinor_def (R ρ : ℝ) :
    ellipseSemiMinor R ρ = R / Real.sqrt (1 + |ρ|) := rfl

/-- For $R > 0$ and $\rho \in (-1, 1)$, `ellipseSemiMajor R ρ` is strictly positive. -/
theorem ellipseSemiMajor_pos {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < ellipseSemiMajor R ρ := by
  have habs : |ρ| < 1 := abs_lt.mpr hρ
  rw [ellipseSemiMajor_def]
  exact div_pos hR (Real.sqrt_pos.mpr (sub_pos.mpr habs))

/-- For $R > 0$ and any $\rho \in \mathbb{R}$, `ellipseSemiMinor R ρ` is strictly positive. -/
theorem ellipseSemiMinor_pos {R ρ : ℝ} (hR : 0 < R) :
    0 < ellipseSemiMinor R ρ := by
  have habs : 0 ≤ |ρ| := abs_nonneg ρ
  rw [ellipseSemiMinor_def]
  exact div_pos hR (Real.sqrt_pos.mpr (by linarith))

/-- For $R > 0$ and $\rho \in (-1, 1) \setminus \{0\}$, $b < a$. -/
theorem ellipseSemiMinor_lt_ellipseSemiMajor {R ρ : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) :
    ellipseSemiMinor R ρ < ellipseSemiMajor R ρ := by
  have habs_pos : 0 < |ρ| := abs_pos.mpr hρ0
  have habs_lt : |ρ| < 1 := abs_lt.mpr hρ
  rw [ellipseSemiMinor_def, ellipseSemiMajor_def]
  exact div_lt_div_of_pos_left hR (Real.sqrt_pos.mpr (sub_pos.mpr habs_lt))
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr habs_lt.le) (by linarith))

/-- The open canonical ellipse $E = \{(w, z) \in \mathbb{R}^2 : w^2 / a^2 + z^2 / b^2 < 1\}$. -/
def canonicalEllipse (R ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 + (p 1) ^ 2 / ellipseSemiMinor R ρ ^ 2 < 1}

/-- Membership characterization for `canonicalEllipse`. -/
@[simp, grind =]
theorem mem_canonicalEllipse_iff {R ρ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ canonicalEllipse R ρ ↔
      (p 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 + (p 1) ^ 2 / ellipseSemiMinor R ρ ^ 2 < 1 :=
  Iff.rfl

/-- The boundary ellipse $\partial E = \{(w, z) \in \mathbb{R}^2 : w^2 / a^2 + z^2 / b^2 = 1\}$. -/
def canonicalEllipseBoundary (R ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 + (p 1) ^ 2 / ellipseSemiMinor R ρ ^ 2 = 1}

/-- Membership characterization for `canonicalEllipseBoundary`. -/
@[simp, grind =]
theorem mem_canonicalEllipseBoundary_iff {R ρ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ canonicalEllipseBoundary R ρ ↔
      (p 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 + (p 1) ^ 2 / ellipseSemiMinor R ρ ^ 2 = 1 :=
  Iff.rfl

/-- `canonicalEllipse R ρ` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_canonicalEllipse (R ρ : ℝ) : IsOpen (canonicalEllipse R ρ) := by
  have heq : canonicalEllipse R ρ =
      {p : EuclideanSpace ℝ (Fin 2) |
        (p 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 + (p 1) ^ 2 / ellipseSemiMinor R ρ ^ 2 < 1} := rfl
  rw [heq]
  exact isOpen_lt (by fun_prop) continuous_const

/-- `canonicalEllipse R ρ` is bounded whenever $R > 0$ and $\rho \in (-1, 1)$. -/
theorem isBounded_canonicalEllipse {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    Bornology.IsBounded (canonicalEllipse R ρ) := by
  have ha : 0 < ellipseSemiMajor R ρ := ellipseSemiMajor_pos hR hρ
  have hb : 0 < ellipseSemiMinor R ρ := ellipseSemiMinor_pos hR
  let M : ℝ := max (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)
  have hM : 0 < M := lt_of_lt_of_le ha (le_max_left _ _)
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (r := Real.sqrt 2 * M)).subset fun p hp ↦ ?_
  rw [mem_canonicalEllipse_iff] at hp
  have hp0 : (p 0) ^ 2 ≤ M ^ 2 := by
    have h1 : (p 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 ≤ 1 := by
      have : 0 ≤ (p 1) ^ 2 / ellipseSemiMinor R ρ ^ 2 := by positivity
      linarith
    have h2 : (p 0) ^ 2 ≤ ellipseSemiMajor R ρ ^ 2 :=
      (div_le_one (sq_pos_of_pos ha)).mp h1
    exact h2.trans (pow_le_pow_left₀ ha.le (le_max_left _ _) 2)
  have hp1 : (p 1) ^ 2 ≤ M ^ 2 := by
    have h1 : (p 1) ^ 2 / ellipseSemiMinor R ρ ^ 2 ≤ 1 := by
      have : 0 ≤ (p 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 := by positivity
      linarith
    have h2 : (p 1) ^ 2 ≤ ellipseSemiMinor R ρ ^ 2 :=
      (div_le_one (sq_pos_of_pos hb)).mp h1
    exact h2.trans (pow_le_pow_left₀ hb.le (le_max_right _ _) 2)
  rw [mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg p),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq hM.le, ← Real.sqrt_mul zero_le_two]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The origin belongs to `canonicalEllipse R ρ` for all $R, \rho \in \mathbb{R}$. -/
theorem zero_mem_canonicalEllipse (R ρ : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ canonicalEllipse R ρ := by
  simp

/-- The closure of `canonicalEllipse R ρ` equals `{p | p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 ≤ 1}`
for $R > 0$ and $\rho \in (-1, 1)$. -/
theorem closure_canonicalEllipse_eq {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    closure (canonicalEllipse R ρ) =
      {p : EuclideanSpace ℝ (Fin 2) |
        (p 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 + (p 1) ^ 2 / ellipseSemiMinor R ρ ^ 2 ≤ 1} := by
  have ha : 0 < ellipseSemiMajor R ρ := ellipseSemiMajor_pos hR hρ
  have hb : 0 < ellipseSemiMinor R ρ := ellipseSemiMinor_pos hR
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    (p 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 + (p 1) ^ 2 / ellipseSemiMinor R ρ ^ 2
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  ext p
  constructor
  · intro hp
    exact (isClosed_le hf_cont continuous_const).closure_subset_iff.mpr
      (fun _ hx ↦ le_of_lt hx) hp
  · intro hp
    rw [Set.mem_ofPred_eq] at hp
    rcases lt_or_eq_of_le hp with hlt | heq
    · exact subset_closure hlt
    · rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • p, fun n ↦ ?_, ?_⟩
      · rw [mem_canonicalEllipse_iff]
        have hc : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
          have : 1 / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          linarith
        have hclt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
          have : 0 < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        have hcsq : (1 - 1 / ((n : ℝ) + 2)) ^ 2 < 1 := by nlinarith
        simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, div_eq_mul_inv]
        have hsum : (p 0) ^ 2 * (ellipseSemiMajor R ρ ^ 2)⁻¹ +
            (p 1) ^ 2 * (ellipseSemiMinor R ρ ^ 2)⁻¹ = 1 := by
          simpa [div_eq_mul_inv] using heq
        calc (1 - 1 * ((n : ℝ) + 2)⁻¹) ^ 2 * (p 0) ^ 2 * (ellipseSemiMajor R ρ ^ 2)⁻¹ +
              (1 - 1 * ((n : ℝ) + 2)⁻¹) ^ 2 * (p 1) ^ 2 * (ellipseSemiMinor R ρ ^ 2)⁻¹
            = (1 - 1 / ((n : ℝ) + 2)) ^ 2 *
                ((p 0) ^ 2 * (ellipseSemiMajor R ρ ^ 2)⁻¹ +
                  (p 1) ^ 2 * (ellipseSemiMinor R ρ ^ 2)⁻¹) := by ring
          _ = (1 - 1 / ((n : ℝ) + 2)) ^ 2 * 1 := by rw [hsum]
          _ < 1 := by linarith
      · have hlim : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
        simpa using hlim.smul (tendsto_const_nhds (x := p))

/-- The frontier of `canonicalEllipse R ρ` equals `canonicalEllipseBoundary R ρ` for $R > 0$
and $\rho \in (-1, 1)$. -/
theorem frontier_canonicalEllipse_eq {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    frontier (canonicalEllipse R ρ) = canonicalEllipseBoundary R ρ := by
  rw [(isOpen_canonicalEllipse R ρ).frontier_eq, closure_canonicalEllipse_eq hR hρ]
  ext p
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_canonicalEllipse_iff,
    mem_canonicalEllipseBoundary_iff, not_lt]
  exact ⟨fun ⟨hle, hge⟩ ↦ le_antisymm hle hge, fun heq ↦ ⟨heq.le, heq.ge⟩⟩

/-! ### Cholesky-Rotation Matrix Factorization -/

/-- The $2 \times 2$ linear transformation matrix $T(\rho)$ mapping the disk $C_R$ onto the
canonical ellipse $E$. -/
noncomputable def choleskyMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / Real.sqrt (2 * (1 - |ρ|)), -Real.sign ρ / Real.sqrt (2 * (1 - |ρ|))],
    ![Real.sign ρ / Real.sqrt (2 * (1 + |ρ|)), 1 / Real.sqrt (2 * (1 + |ρ|))]]

/-- Definitional unfolding of `choleskyMatrix`. -/
theorem choleskyMatrix_def (ρ : ℝ) :
    choleskyMatrix ρ =
      Matrix.of ![![1 / Real.sqrt (2 * (1 - |ρ|)), -Real.sign ρ / Real.sqrt (2 * (1 - |ρ|))],
        ![Real.sign ρ / Real.sqrt (2 * (1 + |ρ|)), 1 / Real.sqrt (2 * (1 + |ρ|))]] := rfl

/-- Counterclockwise rotation factor $M(\rho)$ in the decomposition $T(\rho) = M(\rho) N(\rho)$. -/
noncomputable def rotationMatrixM (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.sqrt ((1 + |ρ|) / 2), -Real.sign ρ * Real.sqrt ((1 - |ρ|) / 2)],
    ![Real.sign ρ * Real.sqrt ((1 - |ρ|) / 2), Real.sqrt ((1 + |ρ|) / 2)]]

/-- Upper-triangular Cholesky covariance factor $N(\rho)$ in $T(\rho) = M(\rho) N(\rho)$. -/
noncomputable def choleskyFactorN (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / Real.sqrt (1 - ρ ^ 2), -ρ / Real.sqrt (1 - ρ ^ 2)], ![0, 1]]

/-- Counterclockwise rotation angle
$\alpha = \mathrm{sgn}(\rho) \arctan\sqrt{(1-|\rho|)/(1+|\rho|)}$ associated with $M(\rho)$. -/
noncomputable def choleskyRotationAngle (ρ : ℝ) : ℝ :=
  Real.sign ρ * Real.arctan (Real.sqrt ((1 - |ρ|) / (1 + |ρ|)))

/-- Cosine and sine of `choleskyRotationAngle ρ` match the entries of `rotationMatrixM ρ` for
$\rho \in (-1, 1) \setminus \{0\}$. -/
theorem cos_sin_choleskyRotationAngle {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) :
    Real.cos (choleskyRotationAngle ρ) = Real.sqrt ((1 + |ρ|) / 2) ∧
      Real.sin (choleskyRotationAngle ρ) = Real.sign ρ * Real.sqrt ((1 - |ρ|) / 2) := by
  have habs_lt : |ρ| < 1 := abs_lt.mpr hρ
  have habs_nn : 0 ≤ |ρ| := abs_nonneg ρ
  have h1m : 0 < 1 - |ρ| := sub_pos.mpr habs_lt
  have h1p : 0 < 1 + |ρ| := by linarith
  let t : ℝ := Real.sqrt ((1 - |ρ|) / (1 + |ρ|))
  have ht_sq : t ^ 2 = (1 - |ρ|) / (1 + |ρ|) := Real.sq_sqrt (div_nonneg h1m.le h1p.le)
  have hden_sq : 1 + t ^ 2 = 2 / (1 + |ρ|) := by
    rw [ht_sq]
    field_simp [h1p.ne']
    ring
  have hsqrt_den : Real.sqrt (1 + t ^ 2) = Real.sqrt 2 / Real.sqrt (1 + |ρ|) := by
    rw [hden_sq, Real.sqrt_div zero_le_two]
  have hcos_t : Real.cos (Real.arctan t) = Real.sqrt ((1 + |ρ|) / 2) := by
    rw [Real.cos_arctan, hsqrt_den, Real.sqrt_div h1p.le]
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    have hsp : Real.sqrt (1 + |ρ|) ≠ 0 := Real.sqrt_ne_zero'.mpr h1p
    field_simp
  have hsin_t : Real.sin (Real.arctan t) = Real.sqrt ((1 - |ρ|) / 2) := by
    rw [Real.sin_arctan, hsqrt_den, Real.sqrt_div h1m.le]
    dsimp [t]
    rw [Real.sqrt_div h1m.le]
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    have hsp : Real.sqrt (1 + |ρ|) ≠ 0 := Real.sqrt_ne_zero'.mpr h1p
    field_simp
  rw [choleskyRotationAngle]
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, neg_one_mul, Real.cos_neg, Real.sin_neg]
    exact ⟨hcos_t, by rw [hsin_t, neg_one_mul]⟩
  · exact absurd rfl hρ0
  · rw [Real.sign_of_pos hpos, one_mul, one_mul]
    exact ⟨hcos_t, hsin_t⟩

/-- Factorization $T(\rho) = M(\rho) N(\rho)$ for every $\rho \in (-1, 1) \setminus \{0\}$. -/
theorem choleskyMatrix_eq_mul {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) :
    choleskyMatrix ρ = rotationMatrixM ρ * choleskyFactorN ρ := by
  have habs_lt : |ρ| < 1 := abs_lt.mpr hρ
  have habs_nn : 0 ≤ |ρ| := abs_nonneg ρ
  have h1m : 0 < 1 - |ρ| := sub_pos.mpr habs_lt
  have h1p : 0 < 1 + |ρ| := by linarith
  have hs_sq : Real.sign ρ ^ 2 = 1 := by
    rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
    · simp [Real.sign_of_neg hneg]
    · exact absurd rfl hρ0
    · simp [Real.sign_of_pos hpos]
  have hs_abs : Real.sign ρ * |ρ| = ρ := by
    rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
    · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
    · exact absurd rfl hρ0
    · simp [Real.sign_of_pos hpos, abs_of_pos hpos]
  have h1r2 : 1 - ρ ^ 2 = (1 - |ρ|) * (1 + |ρ|) := by
    rw [← sq_abs]
    ring
  have hsqrt_1r2 : Real.sqrt (1 - ρ ^ 2) = Real.sqrt (1 - |ρ|) * Real.sqrt (1 + |ρ|) := by
    rw [h1r2, Real.sqrt_mul h1m.le]
  have hsqrt_2m : Real.sqrt (2 * (1 - |ρ|)) = Real.sqrt 2 * Real.sqrt (1 - |ρ|) :=
    Real.sqrt_mul zero_le_two _
  have hsqrt_2p : Real.sqrt (2 * (1 + |ρ|)) = Real.sqrt 2 * Real.sqrt (1 + |ρ|) :=
    Real.sqrt_mul zero_le_two _
  have hsqrt_m2 : Real.sqrt ((1 - |ρ|) / 2) = Real.sqrt (1 - |ρ|) / Real.sqrt 2 :=
    Real.sqrt_div h1m.le _
  have hsqrt_p2 : Real.sqrt ((1 + |ρ|) / 2) = Real.sqrt (1 + |ρ|) / Real.sqrt 2 :=
    Real.sqrt_div h1p.le _
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hsm : Real.sqrt (1 - |ρ|) ≠ 0 := Real.sqrt_ne_zero'.mpr h1m
  have hsp : Real.sqrt (1 + |ρ|) ≠ 0 := Real.sqrt_ne_zero'.mpr h1p
  have hsm_sq : Real.sqrt (1 - |ρ|) ^ 2 = 1 - |ρ| := Real.sq_sqrt h1m.le
  have hsp_sq : Real.sqrt (1 + |ρ|) ^ 2 = 1 + |ρ| := Real.sq_sqrt h1p.le
  ext i j
  have hρ1 : -1 < ρ := hρ.1
  have hρ2 : ρ < 1 := hρ.2
  fin_cases i <;> fin_cases j <;>
    simp [choleskyMatrix, rotationMatrixM, choleskyFactorN, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, hsqrt_1r2, hsqrt_2m, hsqrt_2p,
      hsqrt_m2, hsqrt_p2] <;>
    field_simp <;>
    rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · simp only [Real.sign_of_neg hneg, abs_of_neg hneg]; rw [Real.sq_sqrt (by linarith)]; ring
  · exact absurd rfl hρ0
  · simp only [Real.sign_of_pos hpos, abs_of_pos hpos]; rw [Real.sq_sqrt (by linarith)]; ring
  · simp only [Real.sign_of_neg hneg, abs_of_neg hneg]; rw [Real.sq_sqrt (by linarith)]; ring
  · exact absurd rfl hρ0
  · simp only [Real.sign_of_pos hpos, abs_of_pos hpos]; rw [Real.sq_sqrt (by linarith)]; ring

/-! ### Continuous Linear Equivalence on `EuclideanSpace ℝ (Fin 2)` -/

/-- Forward coordinates $(w, z) = T(\rho)(x, y)$ of the Cholesky-rotation map. -/
noncomputable def choleskyW (ρ x y : ℝ) : ℝ :=
  (x - Real.sign ρ * y) / Real.sqrt (2 * (1 - |ρ|))

/-- Second coordinate $z = T_2(\rho)(x, y)$ of the Cholesky-rotation map. -/
noncomputable def choleskyZ (ρ x y : ℝ) : ℝ :=
  (Real.sign ρ * x + y) / Real.sqrt (2 * (1 + |ρ|))

/-- Continuous linear map $T(\rho) : \mathbb{R}^2 \to_L \mathbb{R}^2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def choleskyLinearMap (ρ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun p ↦ WithLp.toLp 2 ![choleskyW ρ (p 0) (p 1), choleskyZ ρ (p 0) (p 1)]
    map_add' := fun p q ↦ by
      ext i
      fin_cases i <;> simp [choleskyW, choleskyZ] <;> ring
    map_smul' := fun c p ↦ by
      ext i
      fin_cases i <;> simp [choleskyW, choleskyZ] <;> ring
    cont := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · change Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ choleskyW ρ (p 0) (p 1))
        unfold choleskyW
        fun_prop
      · change Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ choleskyZ ρ (p 0) (p 1))
        unfold choleskyZ
        fun_prop }

/-- Coordinate evaluation of `choleskyLinearMap`. -/
@[simp, grind =]
theorem choleskyLinearMap_apply (ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    choleskyLinearMap ρ p = WithLp.toLp 2 ![choleskyW ρ (p 0) (p 1), choleskyZ ρ (p 0) (p 1)] :=
  rfl

/-- Inverse linear map $T(\rho)^{-1}$ recovering $(x, y)$ from $(w, z)$ for
$\rho \in (-1, 1) \setminus \{0\}$. -/
noncomputable def choleskyInvLinearMap (ρ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun q ↦ WithLp.toLp 2
      ![(Real.sqrt (2 * (1 - |ρ|)) * q 0 + Real.sign ρ * Real.sqrt (2 * (1 + |ρ|)) * q 1) / 2,
        (-Real.sign ρ * Real.sqrt (2 * (1 - |ρ|)) * q 0 + Real.sqrt (2 * (1 + |ρ|)) * q 1) / 2]
    map_add' := fun p q ↦ by
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := fun c p ↦ by
      ext i
      fin_cases i <;> simp <;> ring
    cont := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i <;> dsimp only <;> fun_prop }

/-- Left-inverse property of `choleskyInvLinearMap` for $\rho \in (-1, 1) \setminus \{0\}$. -/
theorem choleskyInvLinearMap_choleskyLinearMap {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hρ0 : ρ ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    choleskyInvLinearMap ρ (choleskyLinearMap ρ p) = p := by
  have habs_lt : |ρ| < 1 := abs_lt.mpr hρ
  have h1m : 0 < 1 - |ρ| := sub_pos.mpr habs_lt
  have h1p : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
  have hdm : Real.sqrt (2 * (1 - |ρ|)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hdp : Real.sqrt (2 * (1 + |ρ|)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  ext i
  fin_cases i <;>
    simp [choleskyInvLinearMap, choleskyLinearMap_apply, choleskyW, choleskyZ,
      Fin.zero_eta, Fin.mk_one] <;>
    field_simp <;>
    rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg]; ring
  · exact absurd rfl hρ0
  · simp [Real.sign_of_pos hpos]; ring
  · simp [Real.sign_of_neg hneg]; ring
  · exact absurd rfl hρ0
  · simp [Real.sign_of_pos hpos]; ring

/-- Right-inverse property of `choleskyInvLinearMap` for $\rho \in (-1, 1) \setminus \{0\}$. -/
theorem choleskyLinearMap_choleskyInvLinearMap {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hρ0 : ρ ≠ 0) (q : EuclideanSpace ℝ (Fin 2)) :
    choleskyLinearMap ρ (choleskyInvLinearMap ρ q) = q := by
  have habs_lt : |ρ| < 1 := abs_lt.mpr hρ
  have h1m : 0 < 1 - |ρ| := sub_pos.mpr habs_lt
  have h1p : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
  have hdm : Real.sqrt (2 * (1 - |ρ|)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hdp : Real.sqrt (2 * (1 + |ρ|)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  ext i
  fin_cases i <;>
    simp [choleskyInvLinearMap, choleskyLinearMap_apply, choleskyW, choleskyZ,
      Fin.zero_eta, Fin.mk_one] <;>
    field_simp <;>
    rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg]; ring
  · exact absurd rfl hρ0
  · simp [Real.sign_of_pos hpos]; ring
  · simp [Real.sign_of_neg hneg]; ring
  · exact absurd rfl hρ0
  · simp [Real.sign_of_pos hpos]; ring

/-- Continuous linear equivalence $T(\rho) : \mathbb{R}^2 \simeq_L \mathbb{R}^2$ for
$\rho \in (-1, 1) \setminus \{0\}$. -/
noncomputable def choleskyLinearEquiv {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { choleskyLinearMap ρ with
    invFun := choleskyInvLinearMap ρ
    left_inv := choleskyInvLinearMap_choleskyLinearMap hρ hρ0
    right_inv := choleskyLinearMap_choleskyInvLinearMap hρ hρ0
    continuous_toFun := (choleskyLinearMap ρ).continuous
    continuous_invFun := (choleskyInvLinearMap ρ).continuous }

/-- Quadratic form identity: $w^2 / a^2 + z^2 / b^2 = (x^2 + y^2) / R^2$ under
$(w, z) = T(\rho)(x, y)$ for $R \neq 0$ and $\rho \in (-1, 1) \setminus \{0\}$. -/
theorem choleskyLinearMap_ellipse_quad_eq {R ρ : ℝ} (hR : R ≠ 0) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hρ0 : ρ ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    (choleskyLinearMap ρ p 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 +
      (choleskyLinearMap ρ p 1) ^ 2 / ellipseSemiMinor R ρ ^ 2 =
      ((p 0) ^ 2 + (p 1) ^ 2) / R ^ 2 := by
  have habs_lt : |ρ| < 1 := abs_lt.mpr hρ
  have h1m : 0 < 1 - |ρ| := sub_pos.mpr habs_lt
  have h1p : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
  have hs_sq : Real.sign ρ ^ 2 = 1 := by
    rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
    · simp [Real.sign_of_neg hneg]
    · exact absurd rfl hρ0
    · simp [Real.sign_of_pos hpos]
  have h2m_sq : Real.sqrt (2 * (1 - |ρ|)) ^ 2 = 2 * (1 - |ρ|) := Real.sq_sqrt (by positivity)
  have h2p_sq : Real.sqrt (2 * (1 + |ρ|)) ^ 2 = 2 * (1 + |ρ|) := Real.sq_sqrt (by positivity)
  have h1m_sq : Real.sqrt (1 - |ρ|) ^ 2 = 1 - |ρ| := Real.sq_sqrt h1m.le
  have h1p_sq : Real.sqrt (1 + |ρ|) ^ 2 = 1 + |ρ| := Real.sq_sqrt h1p.le
  simp only [choleskyLinearMap_apply, choleskyW, choleskyZ, ellipseSemiMajor_def,
    ellipseSemiMinor_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    div_pow, h2m_sq, h2p_sq, h1m_sq, h1p_sq]
  have h1m_ne : 1 - |ρ| ≠ 0 := h1m.ne'
  have h1p_ne : 1 + |ρ| ≠ 0 := h1p.ne'
  field_simp
  linear_combination ((p 0) ^ 2 + (p 1) ^ 2) * hs_sq

/-- `choleskyLinearMap ρ` maps the open disk `Metric.ball 0 R` onto `canonicalEllipse R ρ`
for $R > 0$ and $\rho \in (-1, 1) \setminus \{0\}$. -/
theorem choleskyLinearMap_mem_canonicalEllipse_iff {R ρ : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    choleskyLinearMap ρ p ∈ canonicalEllipse R ρ ↔
      p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
  rw [mem_canonicalEllipse_iff, choleskyLinearMap_ellipse_quad_eq hR.ne' hρ hρ0,
    div_lt_one (sq_pos_of_pos hR), mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg p) hR.le,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- `choleskyLinearMap ρ` maps the circle `Metric.sphere 0 R` onto `canonicalEllipseBoundary R ρ`
for $R > 0$ and $\rho \in (-1, 1) \setminus \{0\}$. -/
theorem choleskyLinearMap_mem_canonicalEllipseBoundary_iff {R ρ : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    choleskyLinearMap ρ p ∈ canonicalEllipseBoundary R ρ ↔
      p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
  rw [mem_canonicalEllipseBoundary_iff, choleskyLinearMap_ellipse_quad_eq hR.ne' hρ hρ0,
    div_eq_one_iff_eq (sq_pos_of_pos hR).ne', mem_sphere_zero_iff_norm,
    ← sq_eq_sq₀ (norm_nonneg p) hR.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-! ### Correlated Differential Operator Pullback and Uniqueness -/

/-- The correlated bivariate elliptic generator
$\mathcal{L}_\rho u = \partial_x^2 u + 2\rho \partial_{xy} u + \partial_y^2 u$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def correlatedLaplacian (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  fderiv ℝ (fderiv ℝ u) p e₀ e₀ + 2 * ρ * fderiv ℝ (fderiv ℝ u) p e₀ e₁ +
    fderiv ℝ (fderiv ℝ u) p e₁ e₁

/-- Definitional unfolding of `correlatedLaplacian`. -/
theorem correlatedLaplacian_def (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    correlatedLaplacian ρ u p =
      let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
      let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
      fderiv ℝ (fderiv ℝ u) p e₀ e₀ + 2 * ρ * fderiv ℝ (fderiv ℝ u) p e₀ e₁ +
        fderiv ℝ (fderiv ℝ u) p e₁ e₁ := rfl

private lemma second_fderiv_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {v : F → ℝ} {p : E}
    (hv : ContDiffAt ℝ 2 v (T p)) (h₁ h₂ : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ v (T x))) p h₁ h₂ =
      fderiv ℝ (fderiv ℝ v) (T p) (T h₁) (T h₂) := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hv.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hpV⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hdiff_ev : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ v (T x) := by
    filter_upwards [T.continuous.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hpV)] with x hx
    exact (hU_cd.differentiableOn two_ne_zero (T x) (hVU hx)).differentiableAt
      (Filter.mem_of_superset (hV_open.mem_nhds hx) hVU)
  have hf1 : fderiv ℝ (fun x ↦ v (T x)) =ᶠ[𝓝 p]
      fun x ↦ (fderiv ℝ v (T x)).comp T := by
    filter_upwards [hdiff_ev] with x hdx
    exact (hdx.hasFDerivAt.comp x T.hasFDerivAt).fderiv
  have hv'_diff : DifferentiableAt ℝ (fderiv ℝ v) (T p) :=
    (hv.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hcomp_inner : HasFDerivAt (fun x ↦ fderiv ℝ v (T x))
      (fderiv ℝ (fderiv ℝ v) (T p) ∘SL T) p :=
    hv'_diff.hasFDerivAt.comp p T.hasFDerivAt
  have hcomp_deriv : HasFDerivAt (fun x ↦ (fderiv ℝ v (T x)).comp T)
      ((ContinuousLinearMap.compL ℝ E F ℝ).flip T |>.comp
        (fderiv ℝ (fderiv ℝ v) (T p) ∘SL T)) p :=
    ((ContinuousLinearMap.compL ℝ E F ℝ).flip T).hasFDerivAt.comp p hcomp_inner
  rw [Filter.EventuallyEq.fderiv_eq hf1, hcomp_deriv.fderiv]
  rfl

/-- Pullback of `correlatedLaplacian ρ` under `choleskyLinearMap ρ`: for
$\rho \in (-1, 1) \setminus \{0\}$ and $v \in C^2$ at `choleskyLinearMap ρ p`,
$\mathcal{L}_\rho (v \circ T(\rho))(p) = \Delta v(T(\rho)(p))$. -/
theorem correlatedLaplacian_eq_laplacian_comp_choleskyLinearMap {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hv : ContDiffAt ℝ 2 v (choleskyLinearMap ρ p)) :
    correlatedLaplacian ρ (fun x ↦ v (choleskyLinearMap ρ x)) p =
      Laplacian.laplacian v (choleskyLinearMap ρ p) := by
  have habs_lt : |ρ| < 1 := abs_lt.mpr hρ
  have h1m : 0 < 1 - |ρ| := sub_pos.mpr habs_lt
  have h1p : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
  have hs_abs : Real.sign ρ * |ρ| = ρ := by
    rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
    · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
    · exact absurd rfl hρ0
    · simp [Real.sign_of_pos hpos, abs_of_pos hpos]
  let T := choleskyLinearMap ρ
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let H := fderiv ℝ (fderiv ℝ v) (T p)
  have hH_symm : ∀ a b : EuclideanSpace ℝ (Fin 2), H a b = H b a := fun a b ↦
    (hv.isSymmSndFDerivAt (by simp)).eq a b
  have hTe₀ : T e₀ =
      (1 / Real.sqrt (2 * (1 - |ρ|))) • e₀ + (Real.sign ρ / Real.sqrt (2 * (1 + |ρ|))) • e₁ := by
    ext i
    fin_cases i <;> simp [T, e₀, e₁, choleskyLinearMap_apply, choleskyW, choleskyZ,
      EuclideanSpace.basisFun_apply]
  have hTe₁ : T e₁ =
      (-Real.sign ρ / Real.sqrt (2 * (1 - |ρ|))) • e₀ + (1 / Real.sqrt (2 * (1 + |ρ|))) • e₁ := by
    ext i
    fin_cases i <;> simp [T, e₀, e₁, choleskyLinearMap_apply, choleskyW, choleskyZ,
      EuclideanSpace.basisFun_apply]
  have h00 := second_fderiv_comp_clm T hv e₀ e₀
  have h01 := second_fderiv_comp_clm T hv e₀ e₁
  have h11 := second_fderiv_comp_clm T hv e₁ e₁
  have hlap : Laplacian.laplacian v (T p) = H e₀ e₀ + H e₁ e₁ := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
    change (∑ i : Fin 2,
      iteratedFDeriv ℝ 2 v (T p)
        ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i]) =
      H e₀ e₀ + H e₁ e₁
    rw [Fin.sum_univ_two, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    rfl
  have hcorr : correlatedLaplacian ρ (fun x ↦ v (T x)) p =
      fderiv ℝ (fderiv ℝ (fun x ↦ v (T x))) p e₀ e₀ +
        2 * ρ * fderiv ℝ (fderiv ℝ (fun x ↦ v (T x))) p e₀ e₁ +
        fderiv ℝ (fderiv ℝ (fun x ↦ v (T x))) p e₁ e₁ := rfl
  rw [hcorr, h00, h01, h11, hlap]
  change H (T e₀) (T e₀) + 2 * ρ * H (T e₀) (T e₁) + H (T e₁) (T e₁) = H e₀ e₀ + H e₁ e₁
  rw [hTe₀, hTe₁]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hH_symm e₁ e₀]
  have hdm_sq : Real.sqrt (2 * (1 - |ρ|)) ^ 2 = 2 * (1 - |ρ|) := Real.sq_sqrt (by positivity)
  have hdp_sq : Real.sqrt (2 * (1 + |ρ|)) ^ 2 = 2 * (1 + |ρ|) := Real.sq_sqrt (by positivity)
  have hdm_ne : Real.sqrt (2 * (1 - |ρ|)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hdp_ne : Real.sqrt (2 * (1 + |ρ|)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have h2ρ : 2 * ρ = 2 * (Real.sign ρ * |ρ|) := by rw [hs_abs]
  rw [h2ρ]
  field_simp
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · simp only [Real.sign_of_neg hneg]
    linear_combination (2 - 2 * |ρ|) * (H e₀) e₀ * hdp_sq +
      (2 + 2 * |ρ|) * (H e₁) e₁ * hdm_sq -
      ((H e₀) e₀ + (H e₁) e₁) * (Real.sqrt (2 * (1 - |ρ|)) ^ 2 * hdp_sq + 2 * (1 + |ρ|) * hdm_sq)
  · exact absurd rfl hρ0
  · simp only [Real.sign_of_pos hpos]
    linear_combination (2 - 2 * |ρ|) * (H e₀) e₀ * hdp_sq +
      (2 + 2 * |ρ|) * (H e₁) e₁ * hdm_sq -
      ((H e₀) e₀ + (H e₁) e₁) * (Real.sqrt (2 * (1 - |ρ|)) ^ 2 * hdp_sq + 2 * (1 + |ρ|) * hdm_sq)

/-- Uniqueness of the correlated Dirichlet problem on the closed disk `Metric.closedBall 0 R`: any
two functions continuous on `Metric.closedBall 0 R`, $C^2$ and annihilated by
`correlatedLaplacian ρ` on `Metric.ball 0 R`, and agreeing on `Metric.sphere 0 R` coincide
throughout `Metric.closedBall 0 R`. -/
theorem eqOn_of_correlatedLaplacian_eq_zero {R ρ : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc₁ : ContinuousOn u₁ (Metric.closedBall 0 R)) (hc₂ : ContinuousOn u₂ (Metric.closedBall 0 R))
    (hs₁ : ContDiffOn ℝ 2 u₁ (Metric.ball 0 R)) (hs₂ : ContDiffOn ℝ 2 u₂ (Metric.ball 0 R))
    (hL₁ : ∀ x ∈ Metric.ball 0 R, correlatedLaplacian ρ u₁ x = 0)
    (hL₂ : ∀ x ∈ Metric.ball 0 R, correlatedLaplacian ρ u₂ x = 0)
    (hb : Set.EqOn u₁ u₂ (Metric.sphere 0 R)) :
    Set.EqOn u₁ u₂ (Metric.closedBall 0 R) := by
  let e := choleskyLinearEquiv hρ hρ0
  let v₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ u₁ (e.symm q)
  let v₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ u₂ (e.symm q)
  have he_pre_ball : e.symm ⁻¹' Metric.ball 0 R = canonicalEllipse R ρ := by
    ext q
    rw [Set.mem_preimage, ← choleskyLinearMap_mem_canonicalEllipse_iff hR hρ hρ0]
    have : choleskyLinearMap ρ (e.symm q) = q := e.apply_symm_apply q
    rw [this]
  have he_pre_sphere : e.symm ⁻¹' Metric.sphere 0 R = canonicalEllipseBoundary R ρ := by
    ext q
    rw [Set.mem_preimage, ← choleskyLinearMap_mem_canonicalEllipseBoundary_iff hR hρ hρ0]
    have : choleskyLinearMap ρ (e.symm q) = q := e.apply_symm_apply q
    rw [this]
  have he_pre_cball : e.symm ⁻¹' Metric.closedBall 0 R = closure (canonicalEllipse R ρ) := by
    have hcl := Homeomorph.preimage_closure e.symm.toHomeomorph
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
    change e.symm ⁻¹' closure (Metric.ball 0 R) = closure (e.symm ⁻¹' Metric.ball 0 R) at hcl
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) hR.ne', hcl, he_pre_ball]
  have hint_cball : interior (closure (canonicalEllipse R ρ)) = canonicalEllipse R ρ := by
    have hint := Homeomorph.preimage_interior e.symm.toHomeomorph
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    change e.symm ⁻¹' interior (Metric.closedBall 0 R) =
      interior (e.symm ⁻¹' Metric.closedBall 0 R) at hint
    rw [← he_pre_cball, ← hint,
      interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) hR.ne', he_pre_ball]
  have hfr_cball : frontier (closure (canonicalEllipse R ρ)) = canonicalEllipseBoundary R ρ := by
    have hfr := Homeomorph.preimage_frontier e.symm.toHomeomorph
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    change e.symm ⁻¹' frontier (Metric.closedBall 0 R) =
      frontier (e.symm ⁻¹' Metric.closedBall 0 R) at hfr
    rw [← he_pre_cball, ← hfr,
      frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) hR.ne', he_pre_sphere]
  have hvc₁ : ContinuousOn v₁ (closure (canonicalEllipse R ρ)) :=
    hc₁.comp e.symm.continuous.continuousOn fun q hq ↦ by rwa [← he_pre_cball] at hq
  have hvc₂ : ContinuousOn v₂ (closure (canonicalEllipse R ρ)) :=
    hc₂.comp e.symm.continuous.continuousOn fun q hq ↦ by rwa [← he_pre_cball] at hq
  have hlap_v₁ : ∀ q ∈ canonicalEllipse R ρ, Laplacian.laplacian v₁ q = 0 := by
    intro q hq
    have hq_ball : e.symm q ∈ Metric.ball 0 R := by rwa [← he_pre_ball] at hq
    have hcomp : (fun x ↦ (u₁ ∘ e.symm) (choleskyLinearMap ρ x)) = u₁ := by
      ext x
      exact congrArg u₁ (e.symm_apply_apply x)
    have hpull := correlatedLaplacian_eq_laplacian_comp_choleskyLinearMap hρ hρ0
      (p := e.symm q) (by
        have : choleskyLinearMap ρ (e.symm q) = q := e.apply_symm_apply q
        rw [this]
        exact (hs₁.contDiffAt (Metric.isOpen_ball.mem_nhds hq_ball)).comp q
          e.symm.contDiff.contDiffAt)
    rw [hcomp, hL₁ _ hq_ball] at hpull
    have : choleskyLinearMap ρ (e.symm q) = q := e.apply_symm_apply q
    rw [this] at hpull
    exact hpull.symm
  have hlap_v₂ : ∀ q ∈ canonicalEllipse R ρ, Laplacian.laplacian v₂ q = 0 := by
    intro q hq
    have hq_ball : e.symm q ∈ Metric.ball 0 R := by rwa [← he_pre_ball] at hq
    have hcomp : (fun x ↦ (u₂ ∘ e.symm) (choleskyLinearMap ρ x)) = u₂ := by
      ext x
      exact congrArg u₂ (e.symm_apply_apply x)
    have hpull := correlatedLaplacian_eq_laplacian_comp_choleskyLinearMap hρ hρ0
      (p := e.symm q) (by
        have : choleskyLinearMap ρ (e.symm q) = q := e.apply_symm_apply q
        rw [this]
        exact (hs₂.contDiffAt (Metric.isOpen_ball.mem_nhds hq_ball)).comp q
          e.symm.contDiff.contDiffAt)
    rw [hcomp, hL₂ _ hq_ball] at hpull
    have : choleskyLinearMap ρ (e.symm q) = q := e.apply_symm_apply q
    rw [this] at hpull
    exact hpull.symm
  have hvh₁ : InnerProductSpace.HarmonicOnNhd v₁ (interior (closure (canonicalEllipse R ρ))) := by
    rw [hint_cball]
    intro q hq
    have hq_ball : e.symm q ∈ Metric.ball 0 R := by rwa [← he_pre_ball] at hq
    refine ⟨(hs₁.contDiffAt (Metric.isOpen_ball.mem_nhds hq_ball)).comp q
      e.symm.contDiff.contDiffAt, ?_⟩
    exact Filter.eventuallyEq_of_mem ((isOpen_canonicalEllipse R ρ).mem_nhds hq) hlap_v₁
  have hvh₂ : InnerProductSpace.HarmonicOnNhd v₂ (interior (closure (canonicalEllipse R ρ))) := by
    rw [hint_cball]
    intro q hq
    have hq_ball : e.symm q ∈ Metric.ball 0 R := by rwa [← he_pre_ball] at hq
    refine ⟨(hs₂.contDiffAt (Metric.isOpen_ball.mem_nhds hq_ball)).comp q
      e.symm.contDiff.contDiffAt, ?_⟩
    exact Filter.eventuallyEq_of_mem ((isOpen_canonicalEllipse R ρ).mem_nhds hq) hlap_v₂
  have hcomp_cball : IsCompact (closure (canonicalEllipse R ρ)) :=
    (isBounded_canonicalEllipse hR hρ).isCompact_closure
  have hv_eq := TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier
    hcomp_cball hvc₁ hvc₂ hvh₁ hvh₂
    (fun q hq ↦ by
      rw [hfr_cball, ← he_pre_sphere] at hq
      exact hb hq)
  intro x hx
  have hq_mem : e x ∈ closure (canonicalEllipse R ρ) := by
    rw [← he_pre_cball]
    simpa [e.symm_apply_apply x] using hx
  simpa [v₁, v₂, e.symm_apply_apply x] using hv_eq hq_mem

/-! ### Decorrelation of Planar Brownian Motion and Exit-Time Identification -/

/-- Transformed planar process $W(t) = T(\rho)(B_1(t), B_2(t))$ indexed by `Fin 2`. -/
noncomputable def choleskyDecorrelatedBM {Ω : Type*} (ρ : ℝ) (B₁ B₂ : ℝ≥0 → Ω → ℝ) :
    Fin 2 → ℝ≥0 → Ω → ℝ
  | 0 => fun t ω ↦ choleskyW ρ (B₁ t ω) (B₂ t ω)
  | 1 => fun t ω ↦ choleskyZ ρ (B₁ t ω) (B₂ t ω)

private lemma isIndepBrownian_decorrelatedBMCoord_pair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ρ : ℝ} {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB : IsCorrelatedBrownian ρ B₁ B₂ P) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsIndepBrownian ![decorrelatedBMCoord ρ B₂ B₁, B₂] P := by
  have := hB.toIsCorrelatedPreBrownian.isProbabilityMeasure
  have h1r2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  let B1perp : ℝ≥0 → Ω → ℝ := decorrelatedBMCoord ρ B₂ B₁
  have hjoint_perp : IsGaussianProcess
      (fun (p : (_ : Fin 2) × ℝ≥0) ω ↦ (![B1perp, B₂] p.1) p.2 ω) P := by
    refine hB.toIsCorrelatedPreBrownian.isGaussianProcess.of_isGaussianProcess fun p ↦ ?_
    rcases p with ⟨i, t⟩
    fin_cases i
    · classical
      exact ⟨{(true, t), (false, t)},
        { toFun := fun z ↦
            (z ⟨(true, t), by simp⟩ - ρ * z ⟨(false, t), by simp⟩) /
              Real.sqrt (1 - ρ ^ 2)
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring }, fun _ ↦ rfl⟩
    · exact ⟨{(false, t)},
        { toFun := fun z ↦ z ⟨(false, t), by simp⟩
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }, fun _ ↦ rfl⟩
  have hB1perp_gp : IsGaussianProcess B1perp P := by
    refine hjoint_perp.of_isGaussianProcess fun t ↦ ?_
    exact ⟨{⟨0, t⟩},
      { toFun := fun z ↦ z ⟨⟨0, t⟩, by simp⟩
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }, fun _ ↦ rfl⟩
  have hB1_memLp : ∀ t : ℝ≥0, MemLp (B₁ t) 2 P := fun t ↦
    (hB.toIsCorrelatedPreBrownian.isPreBrownianReal_fst.isGaussianProcess.hasGaussianLaw_eval
      t).memLp_two
  have hB2_memLp : ∀ t : ℝ≥0, MemLp (B₂ t) 2 P := fun t ↦
    (hB.toIsCorrelatedPreBrownian.isPreBrownianReal_snd.isGaussianProcess.hasGaussianLaw_eval
      t).memLp_two
  have hB1perp_pre : IsPreBrownianReal B1perp P := by
    refine hB1perp_gp.isPreBrownianReal_of_covariance (fun t ↦ ?_) (fun s t hst ↦ ?_)
    · have hm1 := (hB1_memLp t).integrable one_le_two
      have hm2 := (hB2_memLp t).integrable one_le_two
      have h_eq : B1perp t = fun ω ↦ (Real.sqrt (1 - ρ ^ 2))⁻¹ * (B₁ t ω - ρ * B₂ t ω) := by
        ext ω
        simp [B1perp, decorrelatedBMCoord_def, div_eq_inv_mul]
      rw [h_eq, integral_const_mul, integral_sub hm1 (hm2.const_mul ρ), integral_const_mul,
        hB.toIsCorrelatedPreBrownian.isPreBrownianReal_fst.integral_eval,
        hB.toIsCorrelatedPreBrownian.isPreBrownianReal_snd.integral_eval]
      simp
    · have h1s := hB1_memLp s
      have h1t := hB1_memLp t
      have h2s := hB2_memLp s
      have h2t := hB2_memLp t
      have h_eq : ∀ u : ℝ≥0,
          B1perp u = fun ω ↦ (Real.sqrt (1 - ρ ^ 2))⁻¹ *
            ((B₁ u - fun ω' ↦ ρ * B₂ u ω') ω) := by
        intro u
        ext ω
        simp [B1perp, decorrelatedBMCoord_def, div_eq_inv_mul]
      rw [h_eq s, h_eq t, covariance_const_mul_left, covariance_const_mul_right,
        covariance_sub_left h1s (h2s.const_mul ρ) (h1t.sub (h2t.const_mul ρ)),
        covariance_sub_right h1s h1t (h2t.const_mul ρ),
        covariance_sub_right (h2s.const_mul ρ) h1t (h2t.const_mul ρ),
        covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_right,
        covariance_const_mul_left,
        hB.toIsCorrelatedPreBrownian.isPreBrownianReal_fst.covariance_eval,
        hB.toIsCorrelatedPreBrownian.isPreBrownianReal_snd.covariance_eval,
        hB.toIsCorrelatedPreBrownian.cov_eq s t,
        hB.toIsCorrelatedPreBrownian.symm.cov_eq s t,
        NNReal.coe_min, min_eq_left (NNReal.coe_le_coe.mpr hst)]
      have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1r2.le
      have hne : Real.sqrt (1 - ρ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr h1r2
      field_simp
      rw [hsq]
      ring
  have hcov0 : ∀ s t : ℝ≥0, cov[B1perp s, B₂ t; P] = 0 := by
    intro s t
    have h1s := hB1_memLp s
    have h2s := hB2_memLp s
    have h2t := hB2_memLp t
    have h_eq : B1perp s = fun ω ↦ (Real.sqrt (1 - ρ ^ 2))⁻¹ *
        ((B₁ s - fun ω' ↦ ρ * B₂ s ω') ω) := by
      ext ω
      simp [B1perp, decorrelatedBMCoord_def, div_eq_inv_mul]
    rw [h_eq, covariance_const_mul_left, covariance_sub_left h1s (h2s.const_mul ρ) h2t,
      covariance_const_mul_left,
      hB.toIsCorrelatedPreBrownian.isPreBrownianReal_snd.covariance_eval,
      hB.toIsCorrelatedPreBrownian.cov_eq s t, NNReal.coe_min]
    ring
  refine ⟨⟨this, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hB1perp_pre
    · exact hB.toIsCorrelatedPreBrownian.isPreBrownianReal_snd
  · refine hjoint_perp.iIndepFun_of_covariance_eq_zero
      (fun i t ↦ by fin_cases i <;>
        [exact (hB1perp_pre.aemeasurable t);
         exact (hB.toIsCorrelatedPreBrownian.isPreBrownianReal_snd.aemeasurable t)])
      fun i j hij s t ↦ ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hcov0 s t
    · rw [covariance_comm]; exact hcov0 t s
    · exact absurd rfl hij
  · intro i
    fin_cases i
    · filter_upwards [hB.ae_continuous_fst, hB.ae_continuous_snd] with ω hc1 hc2
      exact (hc1.sub (continuous_const.mul hc2)).div_const _
    · exact hB.ae_continuous_snd

/-- A correlated planar Brownian motion `(B₁, B₂)` with correlation
$\rho \in (-1, 1) \setminus \{0\}$ transforms under $T(\rho)$ into an independent standard planar
Brownian motion `choleskyDecorrelatedBM ρ B₁ B₂`. -/
theorem IsCorrelatedBrownian.isIndepBrownian_choleskyDecorrelatedBM {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ρ : ℝ} {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB : IsCorrelatedBrownian ρ B₁ B₂ P) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) :
    IsIndepBrownian (choleskyDecorrelatedBM ρ B₁ B₂) P := by
  have habs_lt : |ρ| < 1 := abs_lt.mpr hρ
  have h1m : 0 < 1 - |ρ| := sub_pos.mpr habs_lt
  have h1p : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
  have hs_sq : Real.sign ρ ^ 2 = 1 := by
    rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
    · simp [Real.sign_of_neg hneg]
    · exact absurd rfl hρ0
    · simp [Real.sign_of_pos hpos]
  have hs_abs : Real.sign ρ * |ρ| = ρ := by
    rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
    · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
    · exact absurd rfl hρ0
    · simp [Real.sign_of_pos hpos, abs_of_pos hpos]
  let B1perp : ℝ≥0 → Ω → ℝ := decorrelatedBMCoord ρ B₂ B₁
  have hind_base : IsIndepBrownian ![B1perp, B₂] P :=
    isIndepBrownian_decorrelatedBMCoord_pair hB hρ
  obtain ⟨hcos, hsin⟩ := cos_sin_choleskyRotationAngle hρ hρ0
  let α := choleskyRotationAngle ρ
  have hcs_id : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  let O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2
        ![Real.cos α * v 0 - Real.sin α * v 1, Real.sin α * v 0 + Real.cos α * v 1]
      invFun := fun v ↦ WithLp.toLp 2
        ![Real.cos α * v 0 + Real.sin α * v 1, -Real.sin α * v 0 + Real.cos α * v 1]
      left_inv := fun v ↦ by
        ext i
        fin_cases i
        · simp
          linear_combination v.ofLp 0 * hcs_id
        · simp
          linear_combination v.ofLp 1 * hcs_id
      right_inv := fun v ↦ by
        ext i
        fin_cases i
        · simp
          linear_combination v.ofLp 0 * hcs_id
        · simp
          linear_combination v.ofLp 1 * hcs_id
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change (Real.cos α * v.ofLp 0 - Real.sin α * v.ofLp 1) ^ 2 +
          (Real.sin α * v.ofLp 0 + Real.cos α * v.ofLp 1) ^ 2 =
          (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2
        linear_combination ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) * hcs_id }
  have hO0 (v : EuclideanSpace ℝ (Fin 2)) :
      O.toLinearIsometry v 0 = Real.cos α * v 0 - Real.sin α * v 1 := rfl
  have hO1 (v : EuclideanSpace ℝ (Fin 2)) :
      O.toLinearIsometry v 1 = Real.sin α * v 0 + Real.cos α * v 1 := rfl
  have hrot_eq :
      choleskyDecorrelatedBM ρ B₁ B₂ = orthRotatedProcess O.toLinearIsometry ![B1perp, B₂] := by
    ext i t ω
    have hB1_eq : B₁ t ω = Real.sign ρ * |ρ| * B₂ t ω +
        Real.sqrt (1 - |ρ|) * Real.sqrt (1 + |ρ|) * B1perp t ω := by
      rw [eq_add_mul_decorrelatedBMCoord hρ B₂ B₁ t ω, hs_abs]
      congr 2
      rw [show 1 - ρ ^ 2 = (1 - |ρ|) * (1 + |ρ|) by rw [← sq_abs]; ring, Real.sqrt_mul h1m.le]
    have h2m_eq : Real.sqrt (2 * (1 - |ρ|)) = Real.sqrt 2 * Real.sqrt (1 - |ρ|) :=
      Real.sqrt_mul zero_le_two _
    have h2p_eq : Real.sqrt (2 * (1 + |ρ|)) = Real.sqrt 2 * Real.sqrt (1 + |ρ|) :=
      Real.sqrt_mul zero_le_two _
    have hm2_eq : Real.sqrt ((1 - |ρ|) / 2) = Real.sqrt (1 - |ρ|) / Real.sqrt 2 :=
      Real.sqrt_div h1m.le _
    have hp2_eq : Real.sqrt ((1 + |ρ|) / 2) = Real.sqrt (1 + |ρ|) / Real.sqrt 2 :=
      Real.sqrt_div h1p.le _
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    have hsm : Real.sqrt (1 - |ρ|) ≠ 0 := Real.sqrt_ne_zero'.mpr h1m
    have hsp : Real.sqrt (1 + |ρ|) ≠ 0 := Real.sqrt_ne_zero'.mpr h1p
    have hsm_sq : Real.sqrt (1 - |ρ|) ^ 2 = 1 - |ρ| := Real.sq_sqrt h1m.le
    have hsp_sq : Real.sqrt (1 + |ρ|) ^ 2 = 1 + |ρ| := Real.sq_sqrt h1p.le
    fin_cases i
    · change choleskyW ρ (B₁ t ω) (B₂ t ω) =
        O.toLinearIsometry (WithLp.toLp 2 fun k ↦ ![B1perp, B₂] k t ω) 0
      rw [hO0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        choleskyW, hB1_eq, h2m_eq, α, hcos, hsin, hm2_eq, hp2_eq]
      field_simp
      linear_combination B₂ t ω * Real.sign ρ * hsm_sq
    · change choleskyZ ρ (B₁ t ω) (B₂ t ω) =
        O.toLinearIsometry (WithLp.toLp 2 fun k ↦ ![B1perp, B₂] k t ω) 1
      rw [hO1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        choleskyZ, hB1_eq, h2p_eq, α, hcos, hsin, hm2_eq, hp2_eq]
      field_simp
      linear_combination B₂ t ω * hs_sq * |ρ| - B₂ t ω * hsp_sq
  rw [hrot_eq]
  exact hind_base.orthRotatedProcess O.toLinearIsometry

/-- First exit time of the displaced correlated Brownian motion from `Metric.ball 0 R` equals the
first exit time of the displaced decorrelated Brownian motion from `canonicalEllipse R ρ`. -/
theorem firstExitTime_ball_eq_firstExitTime_canonicalEllipse {Ω : Type*} {R ρ : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) (B₁ B₂ : ℝ≥0 → Ω → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω =
      firstExitTime (euclideanDisplacedProcess (choleskyLinearMap ρ x₀)
        (choleskyDecorrelatedBM ρ B₁ B₂)) (canonicalEllipse R ρ) ω := by
  have hpath : ∀ r : ℝ≥0,
      euclideanDisplacedProcess (choleskyLinearMap ρ x₀) (choleskyDecorrelatedBM ρ B₁ B₂) r ω =
        choleskyLinearMap ρ (euclideanDisplacedProcess x₀ ![B₁, B₂] r ω) := by
    intro r
    ext i
    fin_cases i <;>
      simp [choleskyDecorrelatedBM, choleskyLinearMap_apply, choleskyW, choleskyZ] <;> ring
  simp only [firstExitTime_apply]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  rw [hpath r, choleskyLinearMap_mem_canonicalEllipse_iff hR hρ hρ0]

end Papers.arxiv_2109_00144
