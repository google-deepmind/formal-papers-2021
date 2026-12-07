module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hermann Karcher, Ekkehard-H. Tjaden,
   "ccc-Autoevolutes", arXiv:2102.00832 (v2), https://arxiv.org/abs/2102.00832. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Evolutes and Osculating Circles of Constant-Curvature Space Curves

This module formalizes the differential geometry of evolutes and osculating circles for
constant-curvature space curves in oriented Euclidean $3$-space `EuclideanSpace ℝ (Fin 3)`
($\mathbb{R}^3$) from the opening geometric development of Hermann Karcher and Ekkehard-H. Tjaden,
*ccc-Autoevolutes*, `arXiv:2102.00832v2`, under standard Lean axioms:

1. **Evolute and osculating circles of a space curve**: `curveEvolute` defines the locus of centers
   of curvature $\tilde{c}(s) = c(s) + \kappa(s)^{-1} N(s)$, together with rigid-motion
   equivariance and `osculatingCircle`, proving incidence at $\theta = 0$, constant distance
   $\kappa(s)^{-1}$ from $\tilde{c}(s)$, velocity alignment with $T(s)$, and constant Frenet
   curvature $\kappa(s)$. For curves of constant positive curvature $\kappa > 0$, we establish
   $\tilde{c}'(s) = (\tau(s) / \kappa) B(s)$ in unit speed and
   $\tilde{c}'(t) = (\|c'(t)\| \tau(t) / \kappa) B(t)$ in arbitrary regular speed.
2. **Evolute speed, Frenet frame, curvature, torsion, involutivity, and non-congruence**: we derive
   $\|\tilde{c}'(s)\| = |\tau(s)| / \kappa$, the evolute Frenet frame
   $\tilde{T}(s) = \mathrm{sign}(\tau(s)) B(s)$, $\tilde{N}(s) = -N(s)$, and
   $\tilde{B}(s) = \mathrm{sign}(\tau(s)) T(s)$, the derivative comparison identities for $-N'(s)$
   and $\tilde{N}'(s)$ (valid for both positive and negative torsion via
   $|\tau(s)| \mathrm{sign}(\tau(s)) = \tau(s)$), the curvature and torsion laws
   $\tilde{\kappa}(s) = \kappa$ and $\tilde{\tau}(s) \tau(s) = \kappa^2$, evolute involutivity
   $\tilde{\tilde{c}}(s) = c(s)$, and an explicit circular-helix witness proving that constant
   curvature space curves in general do not have congruent evolutes.

## Main declarations

- `Papers.«arxiv-2102.00832».curveEvolute`, `Papers.«arxiv-2102.00832».osculatingCircle`,
  `Papers.«arxiv-2102.00832».hasDerivAt_curveEvolute_of_frenetCurvature_eventuallyEq`,
  `Papers.«arxiv-2102.00832».deriv_curveEvolute_of_unitSpeed`: evolute, osculating circles, and
  constant-curvature evolute derivative formulas.
- `Papers.«arxiv-2102.00832».norm_deriv_curveEvolute_of_unitSpeed`,
  `Papers.«arxiv-2102.00832».curveTangent_curveEvolute`,
  `Papers.«arxiv-2102.00832».principalNormal_curveEvolute`,
  `Papers.«arxiv-2102.00832».curveBinormal_curveEvolute`,
  `Papers.«arxiv-2102.00832».deriv_principalNormal_curveEvolute_eq`,
  `Papers.«arxiv-2102.00832».frenetCurvature_curveEvolute`,
  `Papers.«arxiv-2102.00832».frenetTorsion_curveEvolute_mul_eq_sq`,
  `Papers.«arxiv-2102.00832».curveEvolute_curveEvolute`: evolute Frenet frame, derivative
  comparison, curvature, torsion product law, and involutivity.
- `Papers.«arxiv-2102.00832».curveEvolute_unitSpeedHelix_not_congruent`: concrete circular-helix
  proof that constant-curvature curves need not be congruent to their evolutes.

## Source correspondence

- `autoevolute3.tex`, lines 77–93 (`\label{eq:frenet1}`): `osculatingCircle`, `curveEvolute`,
  `deriv_curveEvolute_of_frenetCurvature_eventuallyEq`, `deriv_curveEvolute_of_unitSpeed`.
- `autoevolute3.tex`, lines 94–121 (`\label{eq:velo}`, `\label{eq:frenet2}`, `\label{eq:frenet2a}`,
  `\label{eq:frenet2b}`, unnumbered displays on lines 112–114 and 119–120):
  `norm_deriv_curveEvolute_of_unitSpeed`, `curveTangent_curveEvolute`,
  `principalNormal_curveEvolute`, `curveBinormal_curveEvolute`, `neg_deriv_principalNormal_eq`,
  `deriv_principalNormal_curveEvolute_frenet`, `deriv_principalNormal_curveEvolute_eq`,
  `frenetCurvature_curveEvolute`, `frenetTorsion_curveEvolute_mul_eq_sq`,
  `curveEvolute_curveEvolute`.
- `autoevolute3.tex`, line 135: `curveEvolute_unitSpeedHelix_not_congruent`.

## Formalization notes

None.
-/

public section

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2102_00832

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Algebraic Sign Identities and Regularity Helpers -/

private lemma abs_mul_sign_self (r : ℝ) : |r| * Real.sign r = r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [abs_of_neg hr, Real.sign_of_neg hr]; ring
  · simp
  · rw [abs_of_pos hr, Real.sign_of_pos hr]; ring

private lemma sign_sq_of_ne_zero {r : ℝ} (hr : r ≠ 0) : Real.sign r ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero r hr with h | h <;> rw [h] <;> norm_num

private lemma sign_mul_self_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    Real.sign r * Real.sign r = 1 := by
  simpa [sq] using sign_sq_of_ne_zero hr

/-- Norm smoothness at a nonzero point in `EuclideanSpace ℝ (Fin 3)`. -/
lemma contDiffAt_norm_of_ne_zero {n : WithTop ℕ∞} {f : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (h0 : f t ≠ 0) :
    ContDiffAt ℝ n (fun u ↦ ‖f u‖) t := by
  have hsq : ContDiffAt ℝ n (fun u ↦ ⟪f u, f u⟫) t := hf.inner ℝ hf
  have hne : ⟪f t, f t⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hfun : (fun u ↦ ‖f u‖) = fun u ↦ √⟪f u, f u⟫ := by
    funext u
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  exact (Real.contDiffAt_sqrt hne).comp t hsq

/-- Unit-normalization smoothness at a nonzero point in `EuclideanSpace ℝ (Fin 3)`. -/
lemma contDiffAt_inv_norm_smul {n : WithTop ℕ∞} {f : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (h0 : f t ≠ 0) :
    ContDiffAt ℝ n (fun u ↦ ‖f u‖⁻¹ • f u) t :=
  ((contDiffAt_norm_of_ne_zero hf h0).inv (norm_ne_zero_iff.mpr h0)).smul hf

/-- Cross-product smoothness in `EuclideanSpace ℝ (Fin 3)`. -/
lemma contDiffAt_cross3 {n : WithTop ℕ∞} {f g : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    ContDiffAt ℝ n (fun u ↦ cross3 (f u) (g u)) t := by
  have hfi := contDiffAt_euclidean.mp hf
  have hgi := contDiffAt_euclidean.mp hg
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross3_apply_zero]
    exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · simp only [Fin.mk_one, Fin.isValue, cross3_apply_one]
    exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_two]
    exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

/-- Smoothness of `curveTangent` at a $C^{n+1}$ regular point. -/
lemma contDiffAt_curveTangent {n : ℕ} {c : ℝ → ℝ³} {t : ℝ}
    (hc : ContDiffAt ℝ (n + 1 : ℕ) c t) (hreg : deriv c t ≠ 0) :
    ContDiffAt ℝ n (curveTangent c) t := by
  have hd : ContDiffAt ℝ n (deriv c) t :=
    hc.derivWithin (m := n) (by exact_mod_cast le_rfl)
  rw [funext (curveTangent_def c)]
  exact contDiffAt_inv_norm_smul hd hreg

/-- Smoothness of `curveNormalAccel` at a $C^{n+2}$ regular point. -/
lemma contDiffAt_curveNormalAccel {n : ℕ} {c : ℝ → ℝ³} {t : ℝ}
    (hc : ContDiffAt ℝ (n + 2 : ℕ) c t) (hreg : deriv c t ≠ 0) :
    ContDiffAt ℝ n (curveNormalAccel c) t := by
  have hd1 : ContDiffAt ℝ n (deriv c) t :=
    (hc.derivWithin (m := n + 1) (by exact_mod_cast le_rfl)).of_le (by norm_num)
  have hd2 : ContDiffAt ℝ n (deriv (deriv c)) t :=
    (hc.derivWithin (m := n + 1) (by exact_mod_cast le_rfl)).derivWithin
      (m := n) (by exact_mod_cast le_rfl)
  have hnsq : ContDiffAt ℝ n (fun u ↦ (‖deriv c u‖ ^ 2)⁻¹) t :=
    ((contDiffAt_norm_of_ne_zero hd1 hreg).pow 2).inv
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg))
  have hin : ContDiffAt ℝ n (fun u ↦ ⟪deriv (deriv c) u, deriv c u⟫) t := hd2.inner ℝ hd1
  have hfun : curveNormalAccel c = fun u ↦
      deriv (deriv c) u - (‖deriv c u‖ ^ 2)⁻¹ • ⟪deriv (deriv c) u, deriv c u⟫ • deriv c u :=
    funext (curveNormalAccel_def c)
  rw [hfun]
  exact hd2.sub (hnsq.smul (hin.smul hd1))

/-- Smoothness of `principalNormal` at a $C^{n+2}$ point with nonvanishing velocity and normal
acceleration. -/
lemma contDiffAt_principalNormal {n : ℕ} {c : ℝ → ℝ³} {t : ℝ}
    (hc : ContDiffAt ℝ (n + 2 : ℕ) c t) (hreg : deriv c t ≠ 0)
    (hacc : curveNormalAccel c t ≠ 0) :
    ContDiffAt ℝ n (principalNormal c) t := by
  rw [funext (principalNormal_def c)]
  exact contDiffAt_inv_norm_smul (contDiffAt_curveNormalAccel hc hreg) hacc

/-- Smoothness of `curveBinormal` at a $C^{n+2}$ point with nonvanishing velocity and normal
acceleration. -/
lemma contDiffAt_curveBinormal {n : ℕ} {c : ℝ → ℝ³} {t : ℝ}
    (hc : ContDiffAt ℝ (n + 2 : ℕ) c t) (hreg : deriv c t ≠ 0)
    (hacc : curveNormalAccel c t ≠ 0) :
    ContDiffAt ℝ n (curveBinormal c) t := by
  have hT : ContDiffAt ℝ n (curveTangent c) t :=
    contDiffAt_curveTangent (hc.of_le (by exact_mod_cast Nat.le_succ (n + 1))) hreg
  have hN : ContDiffAt ℝ n (principalNormal c) t :=
    contDiffAt_principalNormal hc hreg hacc
  rw [funext (curveBinormal_eq_cross3 c)]
  exact contDiffAt_cross3 hT hN

/-- Smoothness of `frenetTorsion` at a $C^{n+3}$ point with nonvanishing velocity and normal
acceleration. -/
lemma contDiffAt_frenetTorsion {n : ℕ} {c : ℝ → ℝ³} {t : ℝ}
    (hc : ContDiffAt ℝ (n + 3 : ℕ) c t) (hreg : deriv c t ≠ 0)
    (hacc : curveNormalAccel c t ≠ 0) :
    ContDiffAt ℝ n (frenetTorsion c) t := by
  have hd1 : ContDiffAt ℝ n (deriv c) t :=
    (hc.derivWithin (m := n + 2) (by exact_mod_cast le_rfl)).of_le
      (by exact_mod_cast Nat.le_add_right n 2)
  have hB : ContDiffAt ℝ (n + 1 : ℕ) (curveBinormal c) t :=
    contDiffAt_curveBinormal hc hreg hacc
  have hdB : ContDiffAt ℝ n (deriv (curveBinormal c)) t :=
    hB.derivWithin (m := n) (by exact_mod_cast le_rfl)
  have hN : ContDiffAt ℝ n (principalNormal c) t :=
    contDiffAt_principalNormal (hc.of_le (by exact_mod_cast Nat.le_succ (n + 2))) hreg hacc
  have hninv : ContDiffAt ℝ n (fun u ↦ -‖deriv c u‖⁻¹) t :=
    ((contDiffAt_norm_of_ne_zero hd1 hreg).inv (norm_ne_zero_iff.mpr hreg)).neg
  have hfun : frenetTorsion c =
      fun u ↦ -‖deriv c u‖⁻¹ * ⟪deriv (curveBinormal c) u, principalNormal c u⟫ :=
    funext (frenetTorsion_def c)
  rw [hfun]
  exact hninv.mul (hdB.inner ℝ hN)

/-- Velocity decomposition $c'(t) = \|c'(t)\| T_c(t)$. -/
lemma deriv_eq_norm_smul_curveTangent (c : ℝ → ℝ³) (t : ℝ) :
    deriv c t = ‖deriv c t‖ • curveTangent c t := by
  by_cases hreg : deriv c t = 0
  · simp [hreg, curveTangent_def]
  · rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]

/-- Unit norm of an orthonormal linear combination $a u + b v$ when $a^2 + b^2 = 1$. -/
lemma norm_sin_cos_combination {u v : ℝ³} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • u + b • v‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  rw [one_pow, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    huv, hvu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
  linear_combination hab

/-! ### Section 1: Evolute and Osculating Circles of a Space Curve -/

/-- The **evolute** (locus of centers of curvature)
$\tilde{c}(s) = c(s) + \kappa_c(s)^{-1} N_c(s)$ of a space curve
$c : \mathbb{R} \to \mathbb{R}^3$ at parameter $s \in \mathbb{R}$. -/
def curveEvolute (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  c s + (frenetCurvature c s)⁻¹ • principalNormal c s

/-- Definitional unfolding of `curveEvolute`. -/
lemma curveEvolute_def (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    curveEvolute c s = c s + (frenetCurvature c s)⁻¹ • principalNormal c s := by
  rfl

/-- Evaluation of `curveEvolute` when the Frenet curvature at $s$ equals $\kappa$. -/
lemma curveEvolute_of_frenetCurvature_eq {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hκ : frenetCurvature c s = κ) :
    curveEvolute c s = c s + κ⁻¹ • principalNormal c s := by
  rw [curveEvolute_def, hκ]

/-- The evolute of a constant space curve coincides with that constant point. -/
@[simp]
lemma curveEvolute_const (x : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    curveEvolute (fun _ ↦ x) s = x := by
  rw [curveEvolute_def]
  simp

/-- Ambient Euclidean rigid motions $x \mapsto Q(x) + b$ intertwine `curveEvolute` whenever $c$ is
$C^2$ at $s$. -/
theorem curveEvolute_rigidMotion {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (Q : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 3)) (hc : ContDiffAt ℝ 2 c s) :
    curveEvolute (fun u ↦ Q (c u) + b) s = Q (curveEvolute c s) + b := by
  rw [curveEvolute_def, curveEvolute_def, frenetCurvature_rigidMotion Q b hc,
    principalNormal_rigidMotion Q b hc, map_add, map_smul]
  abel

/-- The **osculating circle** of a space curve $c : \mathbb{R} \to \mathbb{R}^3$ at parameter $s$,
parametrized by angle $\theta \in \mathbb{R}$ around its center $\tilde{c}(s)$ in the osculating
plane $\mathrm{span}(T_c(s), N_c(s))$:
$\omega_c(s, \theta) = \tilde{c}(s) + \kappa_c(s)^{-1} (-\cos\theta\, N_c(s) +
\sin\theta\, T_c(s))$. -/
def osculatingCircle (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  curveEvolute c s +
    (frenetCurvature c s)⁻¹ • (-Real.cos θ • principalNormal c s + Real.sin θ • curveTangent c s)

/-- Definitional unfolding of `osculatingCircle`. -/
lemma osculatingCircle_def (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s θ : ℝ) :
    osculatingCircle c s θ =
      curveEvolute c s +
        (frenetCurvature c s)⁻¹ •
          (-Real.cos θ • principalNormal c s + Real.sin θ • curveTangent c s) := by
  rfl

/-- At angle $\theta = 0$, the osculating circle passes through $c(s)$. -/
@[simp, grind =]
theorem osculatingCircle_zero (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    osculatingCircle c s 0 = c s := by
  rw [osculatingCircle_def, curveEvolute_def]
  simp

/-- At angle $\theta = \pi$, the osculating circle reaches the antipodal point
$c(s) + 2 \kappa_c(s)^{-1} N_c(s)$ across the evolute center $\tilde{c}(s)$. -/
theorem osculatingCircle_pi (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    osculatingCircle c s Real.pi = c s + (2 * (frenetCurvature c s)⁻¹) • principalNormal c s := by
  rw [osculatingCircle_def, curveEvolute_def, Real.cos_pi, Real.sin_pi]
  simp [add_assoc, ← add_smul, two_mul]

/-- Every point on `osculatingCircle c s` has distance $\kappa_c(s)^{-1}$ from the evolute point
`curveEvolute c s` whenever $\kappa_c(s) > 0$. -/
theorem dist_osculatingCircle_curveEvolute {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hκ : 0 < frenetCurvature c s) (θ : ℝ) :
    dist (osculatingCircle c s θ) (curveEvolute c s) = (frenetCurvature c s)⁻¹ := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [dist_eq_norm, osculatingCircle_def, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hκ.le),
    norm_sin_cos_combination (norm_principalNormal hacc) (norm_curveTangent hreg)
      (inner_principalNormal_curveTangent c s) (-Real.cos θ) (Real.sin θ)
      (by linear_combination Real.sin_sq_add_cos_sq θ),
    mul_one]

/-- Angular derivative of `osculatingCircle c s`:
$\partial_\theta \omega_c(s, \theta) = \kappa_c(s)^{-1} (\sin\theta\, N_c(s) +
\cos\theta\, T_c(s))$. -/
theorem hasDerivAt_osculatingCircle (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s θ : ℝ) :
    HasDerivAt (osculatingCircle c s)
      ((frenetCurvature c s)⁻¹ •
        (Real.sin θ • principalNormal c s + Real.cos θ • curveTangent c s)) θ := by
  rw [funext (osculatingCircle_def c s)]
  have h1 : HasDerivAt (fun u ↦ -Real.cos u • principalNormal c s)
      (Real.sin θ • principalNormal c s) θ := by
    simpa using (Real.hasDerivAt_cos θ).neg.smul_const (principalNormal c s)
  have h2 : HasDerivAt (fun u ↦ Real.sin u • curveTangent c s)
      (Real.cos θ • curveTangent c s) θ :=
    (Real.hasDerivAt_sin θ).smul_const (curveTangent c s)
  exact ((h1.fun_add h2).fun_const_smul (frenetCurvature c s)⁻¹).const_add (curveEvolute c s)

/-- At $\theta = 0$, the angular velocity of `osculatingCircle c s` is
$\kappa_c(s)^{-1} T_c(s)$, tangent to $c$ at $c(s)$. -/
theorem deriv_osculatingCircle_zero (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    deriv (osculatingCircle c s) 0 = (frenetCurvature c s)⁻¹ • curveTangent c s := by
  simpa using (hasDerivAt_osculatingCircle c s 0).deriv

/-- When $\kappa_c(s) > 0$, `osculatingCircle c s` has constant Frenet curvature $\kappa_c(s)$
at every angle $\theta \in \mathbb{R}$. -/
theorem frenetCurvature_osculatingCircle {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hκ : 0 < frenetCurvature c s) (θ : ℝ) :
    frenetCurvature (osculatingCircle c s) θ = frenetCurvature c s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  let R := (frenetCurvature c s)⁻¹
  have hR : 0 < R := inv_pos.mpr hκ
  have hd1_all : ∀ u : ℝ, deriv (osculatingCircle c s) u =
      R • (Real.sin u • principalNormal c s + Real.cos u • curveTangent c s) :=
    fun u ↦ (hasDerivAt_osculatingCircle c s u).deriv
  have hd2_has : HasDerivAt (deriv (osculatingCircle c s))
      (R • (Real.cos θ • principalNormal c s - Real.sin θ • curveTangent c s)) θ := by
    rw [funext hd1_all]
    have h1 := (Real.hasDerivAt_sin θ).smul_const (principalNormal c s)
    have h2 : HasDerivAt (fun u ↦ Real.cos u • curveTangent c s)
        ((-Real.sin θ) • curveTangent c s) θ :=
      (Real.hasDerivAt_cos θ).smul_const (curveTangent c s)
    refine ((h1.fun_add h2).fun_const_smul R).congr_deriv ?_
    simp [sub_eq_add_neg]
  have hd1 : deriv (osculatingCircle c s) θ =
      R • (Real.sin θ • principalNormal c s + Real.cos θ • curveTangent c s) := hd1_all θ
  have hd2 : deriv (deriv (osculatingCircle c s)) θ =
      R • (Real.cos θ • principalNormal c s - Real.sin θ • curveTangent c s) := hd2_has.deriv
  have horth : ⟪deriv (deriv (osculatingCircle c s)) θ, deriv (osculatingCircle c s) θ⟫ = 0 := by
    rw [hd1, hd2, sub_eq_add_neg, ← neg_smul, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      inner_principalNormal_curveTangent, inner_curveTangent_principalNormal,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_principalNormal hacc, norm_curveTangent hreg]
    ring
  have hn1 : ‖deriv (osculatingCircle c s) θ‖ = R := by
    rw [hd1, norm_smul, Real.norm_of_nonneg hR.le,
      norm_sin_cos_combination (norm_principalNormal hacc) (norm_curveTangent hreg)
        (inner_principalNormal_curveTangent c s) (Real.sin θ) (Real.cos θ)
        (Real.sin_sq_add_cos_sq θ), mul_one]
  have hn2 : ‖deriv (deriv (osculatingCircle c s)) θ‖ = R := by
    rw [hd2, sub_eq_add_neg, ← neg_smul, norm_smul, Real.norm_of_nonneg hR.le,
      norm_sin_cos_combination (norm_principalNormal hacc) (norm_curveTangent hreg)
        (inner_principalNormal_curveTangent c s) (Real.cos θ) (-Real.sin θ)
        (by linear_combination Real.sin_sq_add_cos_sq θ), mul_one]
  rw [frenetCurvature_def, curveNormalAccel_def, horth, zero_smul, smul_zero, sub_zero,
    hn1, hn2]
  dsimp [R]
  field_simp [hκ.ne']

/-- **Arbitrary-speed constant-curvature evolute derivative** (`HasDerivAt` form): if $c$ is $C^3$
at $t$ and has constant positive curvature $\kappa > 0$ on a neighborhood of $t$, then
$\tilde{c}'(t) = (\|c'(t)\| \tau_c(t) / \kappa) B_c(t)$. -/
theorem hasDerivAt_curveEvolute_of_frenetCurvature_eventuallyEq
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 3 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) :
    HasDerivAt (curveEvolute c)
      ((‖deriv c t‖ * frenetTorsion c t / κ) • curveBinormal c t) t := by
  have hκt_eq : frenetCurvature c t = κ := hκ.self_of_nhds
  have hκt : 0 < frenetCurvature c t := hκt_eq ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκt
  have hc_has : HasDerivAt c (deriv c t) t :=
    (hc.differentiableAt (by norm_num)).hasDerivAt
  have hN_has := hasDerivAt_principalNormal hc hreg hacc
  have hev : curveEvolute c =ᶠ[nhds t] fun u ↦ c u + κ⁻¹ • principalNormal c u :=
    hκ.mono fun u hu ↦ curveEvolute_of_frenetCurvature_eq hu
  refine ((hc_has.fun_add (hN_has.fun_const_smul κ⁻¹)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hv : deriv c t = ‖deriv c t‖ • curveTangent c t := deriv_eq_norm_smul_curveTangent c t
  nth_rw 1 [hv]
  rw [hκt_eq, smul_add, smul_smul, smul_smul]
  have hcancel : κ⁻¹ * -(‖deriv c t‖ * κ) = -‖deriv c t‖ := by field_simp [hκpos.ne']
  have htau : κ⁻¹ * (‖deriv c t‖ * frenetTorsion c t) = ‖deriv c t‖ * frenetTorsion c t / κ := by
    ring
  rw [hcancel, htau, neg_smul, add_neg_cancel_left]

/-- **Arbitrary-speed constant-curvature evolute derivative**: for a $C^3$ space curve $c$ at $t$
with constant curvature $\kappa > 0$ near $t$,
$\tilde{c}'(t) = (\|c'(t)\| \tau_c(t) / \kappa) B_c(t)$. -/
theorem deriv_curveEvolute_of_frenetCurvature_eventuallyEq
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 3 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) :
    deriv (curveEvolute c) t = (‖deriv c t‖ * frenetTorsion c t / κ) • curveBinormal c t :=
  (hasDerivAt_curveEvolute_of_frenetCurvature_eventuallyEq hc hκpos hκ).deriv

/-- **Unit-speed constant-curvature evolute derivative** (`HasDerivAt` form,
`autoevolute3.tex` `\label{eq:frenet1}`): if $c$ is $C^3$ at $s$, has unit speed at $s$, and has
constant curvature $\kappa > 0$ near $s$, then $\tilde{c}'(s) = (\tau_c(s) / \kappa) B_c(s)$. -/
theorem hasDerivAt_curveEvolute_of_unitSpeed
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 3 c s) (hunit : ‖deriv c s‖ = 1) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) :
    HasDerivAt (curveEvolute c) ((frenetTorsion c s / κ) • curveBinormal c s) s := by
  simpa [hunit] using hasDerivAt_curveEvolute_of_frenetCurvature_eventuallyEq hc hκpos hκ

/-- **Unit-speed constant-curvature evolute derivative** (`autoevolute3.tex` `\label{eq:frenet1}`):
$\tilde{c}'(s) = (\tau_c(s) / \kappa) B_c(s)$. -/
theorem deriv_curveEvolute_of_unitSpeed
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 3 c s) (hunit : ‖deriv c s‖ = 1) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) :
    deriv (curveEvolute c) s = (frenetTorsion c s / κ) • curveBinormal c s :=
  (hasDerivAt_curveEvolute_of_unitSpeed hc hunit hκpos hκ).deriv

/-- Open-interval corollary of `deriv_curveEvolute_of_frenetCurvature_eventuallyEq` on $(a, b)$. -/
theorem deriv_curveEvolute_on_Ioo
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {a b t κ : ℝ} (ht : t ∈ Ioo a b)
    (hc : ContDiffOn ℝ 3 c (Ioo a b)) (hκpos : 0 < κ)
    (hκ : ∀ u ∈ Ioo a b, frenetCurvature c u = κ) :
    deriv (curveEvolute c) t = (‖deriv c t‖ * frenetTorsion c t / κ) • curveBinormal c t :=
  deriv_curveEvolute_of_frenetCurvature_eventuallyEq (hc.contDiffAt (isOpen_Ioo.mem_nhds ht))
    hκpos (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hκ)

/-- Global corollary of `deriv_curveEvolute_of_unitSpeed` on $\mathbb{R}$. -/
theorem deriv_curveEvolute_of_unitSpeed_global
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {κ : ℝ}
    (hc : ContDiff ℝ 3 c) (hunit : ∀ s : ℝ, ‖deriv c s‖ = 1) (hκpos : 0 < κ)
    (hκ : ∀ s : ℝ, frenetCurvature c s = κ) (s : ℝ) :
    deriv (curveEvolute c) s = (frenetTorsion c s / κ) • curveBinormal c s :=
  deriv_curveEvolute_of_unitSpeed hc.contDiffAt (hunit s) hκpos (Eventually.of_forall hκ)

/-! ### Section 2: Evolute Speed, Frenet Frame, Curvature, Torsion, and Non-Congruence -/

/-- Smoothness of `curveEvolute c` at a $C^{n+2}$ point with locally constant curvature
$\kappa > 0$. -/
lemma contDiffAt_curveEvolute {n : ℕ} {c : ℝ → ℝ³} {t κ : ℝ}
    (hc : ContDiffAt ℝ (n + 2 : ℕ) c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) :
    ContDiffAt ℝ n (curveEvolute c) t := by
  have hκt : 0 < frenetCurvature c t := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκt
  have hc_n : ContDiffAt ℝ n c t :=
    hc.of_le (by exact_mod_cast Nat.le_add_right n 2)
  have hN_n : ContDiffAt ℝ n (principalNormal c) t :=
    contDiffAt_principalNormal hc hreg hacc
  have hev : curveEvolute c =ᶠ[nhds t] fun u ↦ c u + κ⁻¹ • principalNormal c u :=
    hκ.mono fun u hu ↦ curveEvolute_of_frenetCurvature_eq hu
  exact (hc_n.add (hN_n.const_smul κ⁻¹)).congr_of_eventuallyEq hev

/-- **Arbitrary-speed evolute velocity norm**:
$\|\tilde{c}'(t)\| = \|c'(t)\| |\tau_c(t)| / \kappa$. -/
theorem norm_deriv_curveEvolute
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 3 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) :
    ‖deriv (curveEvolute c) t‖ = ‖deriv c t‖ * |frenetTorsion c t| / κ := by
  have hκt : 0 < frenetCurvature c t := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκt
  rw [deriv_curveEvolute_of_frenetCurvature_eventuallyEq hc hκpos hκ, norm_smul,
    norm_curveBinormal hreg hacc, mul_one, Real.norm_eq_abs, abs_div, abs_mul,
    abs_norm, abs_of_pos hκpos]

/-- **Unit-speed evolute velocity norm** (`autoevolute3.tex` `\label{eq:velo}`):
$\|\tilde{c}'(s)\| = |\tau_c(s)| / \kappa$. -/
theorem norm_deriv_curveEvolute_of_unitSpeed
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 3 c s) (hunit : ‖deriv c s‖ = 1) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) :
    ‖deriv (curveEvolute c) s‖ = |frenetTorsion c s| / κ := by
  rw [norm_deriv_curveEvolute hc hκpos hκ, hunit, one_mul]

/-- Regularity of `curveEvolute c` when $\tau_c(t) \neq 0$ and $\kappa > 0$. -/
lemma deriv_curveEvolute_ne_zero
    {c : ℝ → ℝ³} {t κ : ℝ}
    (hc : ContDiffAt ℝ 3 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) (hτ : frenetTorsion c t ≠ 0) :
    deriv (curveEvolute c) t ≠ 0 := by
  have hκt : 0 < frenetCurvature c t := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκt
  rw [← norm_ne_zero_iff, norm_deriv_curveEvolute hc hκpos hκ]
  exact div_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hreg) (abs_ne_zero.mpr hτ)) hκpos.ne'

/-- **Evolute unit tangent** (`autoevolute3.tex` `\label{eq:frenet2}`): whenever $\tau_c(t) \neq 0$,
$\tilde{T}(t) = \mathrm{sign}(\tau_c(t)) B_c(t)$. -/
theorem curveTangent_curveEvolute
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 3 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) (hτ : frenetTorsion c t ≠ 0) :
    curveTangent (curveEvolute c) t = Real.sign (frenetTorsion c t) • curveBinormal c t := by
  have hκt : 0 < frenetCurvature c t := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκt
  have hvpos : 0 < ‖deriv c t‖ := norm_pos_iff.mpr hreg
  rw [curveTangent_def, norm_deriv_curveEvolute hc hκpos hκ,
    deriv_curveEvolute_of_frenetCurvature_eventuallyEq hc hκpos hκ, smul_smul]
  congr 1
  have habs_ne : |frenetTorsion c t| ≠ 0 := abs_ne_zero.mpr hτ
  calc
    (‖deriv c t‖ * |frenetTorsion c t| / κ)⁻¹ * (‖deriv c t‖ * frenetTorsion c t / κ)
      = (‖deriv c t‖ * |frenetTorsion c t| / κ)⁻¹ *
          (‖deriv c t‖ * (|frenetTorsion c t| * Real.sign (frenetTorsion c t)) / κ) := by
          rw [abs_mul_sign_self]
    _ = Real.sign (frenetTorsion c t) := by
          field_simp [hvpos.ne', habs_ne, hκpos.ne']

/-- Normal acceleration of `curveEvolute c` at a $C^4$ point of constant curvature $\kappa > 0$:
$(\tilde{c}''(t))^\perp = -(\|c'(t)\|^2 \tau_c(t)^2 / \kappa) N_c(t)$. -/
theorem curveNormalAccel_curveEvolute
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 4 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) (hτ : frenetTorsion c t ≠ 0) :
    curveNormalAccel (curveEvolute c) t =
      -(‖deriv c t‖ ^ 2 * frenetTorsion c t ^ 2 / κ) • principalNormal c t := by
  have hc3 : ContDiffAt ℝ 3 c t := hc.of_le (by norm_num)
  have hκt : 0 < frenetCurvature c t := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκt
  have hev_deriv : deriv (curveEvolute c) =ᶠ[nhds t]
      fun u ↦ (‖deriv c u‖ * frenetTorsion c u / κ) • curveBinormal c u := by
    filter_upwards [hc3.eventually (by simp), hκ.eventually_nhds] with u hu3 huκ
    exact deriv_curveEvolute_of_frenetCurvature_eventuallyEq hu3 hκpos huκ
  let α : ℝ → ℝ := fun u ↦ ‖deriv c u‖ * frenetTorsion c u / κ
  have hα_diff : DifferentiableAt ℝ α t := by
    have hd1 : ContDiffAt ℝ 1 (deriv c) t :=
      (hc.derivWithin (m := 3) (by norm_num)).of_le (by norm_num)
    have hn_cd : ContDiffAt ℝ 1 (fun u ↦ ‖deriv c u‖) t := contDiffAt_norm_of_ne_zero hd1 hreg
    have hτ_cd : ContDiffAt ℝ 1 (frenetTorsion c) t := contDiffAt_frenetTorsion hc hreg hacc
    exact ((hn_cd.mul hτ_cd).div_const κ).differentiableAt one_ne_zero
  have hB_has := hasDerivAt_curveBinormal hc3 hreg hacc
  have hd2_has : HasDerivAt (deriv (curveEvolute c))
      (α t • (-(‖deriv c t‖ * frenetTorsion c t) • principalNormal c t) +
        deriv α t • curveBinormal c t) t :=
    (hα_diff.hasDerivAt.fun_smul hB_has).congr_of_eventuallyEq hev_deriv
  have hd1 := deriv_curveEvolute_of_frenetCurvature_eventuallyEq hc3 hκpos hκ
  have hd2 : deriv (deriv (curveEvolute c)) t =
      deriv α t • curveBinormal c t -
        (‖deriv c t‖ ^ 2 * frenetTorsion c t ^ 2 / κ) • principalNormal c t := by
    rw [hd2_has.deriv, add_comm, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    dsimp [α]
    ring
  have hα_ne : α t ≠ 0 := by
    dsimp [α]
    exact div_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hreg) hτ) hκpos.ne'
  have hBB : ⟪curveBinormal c t, curveBinormal c t⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_curveBinormal hreg hacc, one_pow]
  rw [curveNormalAccel_def, hd1, hd2]
  change deriv α t • curveBinormal c t -
      (‖deriv c t‖ ^ 2 * frenetTorsion c t ^ 2 / κ) • principalNormal c t -
      (‖α t • curveBinormal c t‖ ^ 2)⁻¹ •
        ⟪deriv α t • curveBinormal c t -
          (‖deriv c t‖ ^ 2 * frenetTorsion c t ^ 2 / κ) • principalNormal c t,
          α t • curveBinormal c t⟫ • (α t • curveBinormal c t) = _
  rw [norm_smul, norm_curveBinormal hreg hacc, mul_one, Real.norm_eq_abs, sq_abs,
    inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    hBB, inner_principalNormal_curveBinormal, mul_zero, mul_zero, sub_zero, mul_one,
    smul_smul, smul_smul]
  have hcoeff : (α t ^ 2)⁻¹ * (deriv α t * α t) * α t = deriv α t := by
    field_simp [hα_ne]
  rw [hcoeff, neg_smul]
  abel

/-- Norm of the normal acceleration of `curveEvolute c`:
$\|(\tilde{c}''(t))^\perp\| = \|c'(t)\|^2 \tau_c(t)^2 / \kappa$. -/
theorem norm_curveNormalAccel_curveEvolute
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 4 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) (hτ : frenetTorsion c t ≠ 0) :
    ‖curveNormalAccel (curveEvolute c) t‖ = ‖deriv c t‖ ^ 2 * frenetTorsion c t ^ 2 / κ := by
  have hκt : 0 < frenetCurvature c t := hκ.self_of_nhds ▸ hκpos
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκt
  rw [curveNormalAccel_curveEvolute hc hκpos hκ hτ, norm_smul,
    norm_principalNormal hacc, mul_one, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity)]

/-- **Evolute principal normal** (`autoevolute3.tex` `\label{eq:frenet2a}`): whenever
$\tau_c(t) \neq 0$, $\tilde{N}(t) = -N_c(t)$. -/
theorem principalNormal_curveEvolute
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 4 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) (hτ : frenetTorsion c t ≠ 0) :
    principalNormal (curveEvolute c) t = -principalNormal c t := by
  have hκt : 0 < frenetCurvature c t := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκt
  have hpos : 0 < ‖deriv c t‖ ^ 2 * frenetTorsion c t ^ 2 / κ :=
    div_pos (mul_pos (pow_pos (norm_pos_iff.mpr hreg) 2) (sq_pos_of_ne_zero hτ)) hκpos
  rw [principalNormal_def, norm_curveNormalAccel_curveEvolute hc hκpos hκ hτ,
    curveNormalAccel_curveEvolute hc hκpos hκ hτ, smul_smul, mul_neg,
    inv_mul_cancel₀ hpos.ne', neg_one_smul]

/-- **Evolute binormal** (`autoevolute3.tex` `\label{eq:frenet2b}`): whenever $\tau_c(t) \neq 0$,
$\tilde{B}(t) = \mathrm{sign}(\tau_c(t)) T_c(t)$. -/
theorem curveBinormal_curveEvolute
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 4 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) (hτ : frenetTorsion c t ≠ 0) :
    curveBinormal (curveEvolute c) t = Real.sign (frenetTorsion c t) • curveTangent c t := by
  have hc3 : ContDiffAt ℝ 3 c t := hc.of_le (by norm_num)
  have hκt : 0 < frenetCurvature c t := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκt
  have hframe := isRightHandedFrame3_frenetFrame hreg hacc
  rw [curveBinormal_eq_cross3, curveTangent_curveEvolute hc3 hκpos hκ hτ,
    principalNormal_curveEvolute hc hκpos hκ hτ, cross3_smul_left, cross3_neg_right,
    hframe.cross3_b_n, neg_neg]

/-- **Evolute Frenet curvature** (`autoevolute3.tex`, line 119): whenever $\tau_c(t) \neq 0$,
$\tilde{\kappa}(t) = \kappa$. -/
theorem frenetCurvature_curveEvolute
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 4 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) (hτ : frenetTorsion c t ≠ 0) :
    frenetCurvature (curveEvolute c) t = κ := by
  have hc3 : ContDiffAt ℝ 3 c t := hc.of_le (by norm_num)
  have hκt : 0 < frenetCurvature c t := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκt
  have hv_ne : ‖deriv c t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [frenetCurvature_def, norm_deriv_curveEvolute hc3 hκpos hκ,
    norm_curveNormalAccel_curveEvolute hc hκpos hκ hτ, div_pow, mul_pow, sq_abs]
  field_simp [hv_ne, hτ, hκpos.ne']

/-- **Evolute involutivity**: for a $C^4$ constant-curvature space curve $c$ ($\kappa > 0$) at a
parameter $t$ with $\tau_c(t) \neq 0$, the evolute of the evolute returns to $c(t)$:
$\tilde{\tilde{c}}(t) = c(t)$. -/
theorem curveEvolute_curveEvolute
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 4 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) (hτ : frenetTorsion c t ≠ 0) :
    curveEvolute (curveEvolute c) t = c t := by
  rw [curveEvolute_def, frenetCurvature_curveEvolute hc hκpos hκ hτ,
    principalNormal_curveEvolute hc hκpos hκ hτ,
    curveEvolute_of_frenetCurvature_eq hκ.self_of_nhds, smul_neg, add_neg_cancel_right]

/-- First comparison display (`autoevolute3.tex`, line 112) in unit speed:
$-N_c'(s) = \kappa T_c(s) - \tau_c(s) B_c(s)$. -/
theorem neg_deriv_principalNormal_eq
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 3 c s) (hunit : ‖deriv c s‖ = 1) (hκpos : 0 < κ)
    (hκ : frenetCurvature c s = κ) :
    -deriv (principalNormal c) s =
      κ • curveTangent c s - frenetTorsion c s • curveBinormal c s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ ▸ hκpos)
  rw [deriv_principalNormal hc hreg hacc, hunit, hκ, one_mul, one_mul, neg_smul]
  abel

/-- Second comparison display (`autoevolute3.tex`, line 113): Frenet expansion of $\tilde{N}'(s)$
for `curveEvolute c` at a $C^5$ point where $\tau_c(s) \neq 0$:
$\tilde{N}'(s) = \|\tilde{c}'(s)\| (-\tilde{\kappa}(s) \tilde{T}(s) +
\tilde{\tau}(s) \tilde{B}(s))$. -/
theorem deriv_principalNormal_curveEvolute_frenet
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 5 c s) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) (hτ : frenetTorsion c s ≠ 0) :
    deriv (principalNormal (curveEvolute c)) s =
      ‖deriv (curveEvolute c) s‖ •
        (-frenetCurvature (curveEvolute c) s • curveTangent (curveEvolute c) s +
          frenetTorsion (curveEvolute c) s • curveBinormal (curveEvolute c) s) := by
  have hc4 : ContDiffAt ℝ 4 c s := hc.of_le (by norm_num)
  have hce3 : ContDiffAt ℝ 3 (curveEvolute c) s := contDiffAt_curveEvolute hc hκpos hκ
  have hκce : 0 < frenetCurvature (curveEvolute c) s := by
    rw [frenetCurvature_curveEvolute hc4 hκpos hκ hτ]; exact hκpos
  obtain ⟨hreg_ce, hacc_ce⟩ := frenetCurvature_pos_iff.mp hκce
  rw [deriv_principalNormal hce3 hreg_ce hacc_ce, smul_add, smul_smul, smul_smul, mul_neg]

/-- Third comparison display (`autoevolute3.tex`, line 114): for a unit-speed $C^5$ curve $c$ at
$s$ with constant curvature $\kappa > 0$ near $s$ and $\tau_c(s) \neq 0$,
$\tilde{N}'(s) = -(\tau_c(s) \tilde{\kappa}(s) / \kappa) B_c(s) +
(\tau_c(s) \tilde{\tau}(s) / \kappa) T_c(s)$ for both positive and negative torsion. -/
theorem deriv_principalNormal_curveEvolute_eq
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 5 c s) (hunit : ‖deriv c s‖ = 1) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) (hτ : frenetTorsion c s ≠ 0) :
    deriv (principalNormal (curveEvolute c)) s =
      -(frenetTorsion c s * frenetCurvature (curveEvolute c) s / κ) • curveBinormal c s +
        (frenetTorsion c s * frenetTorsion (curveEvolute c) s / κ) • curveTangent c s := by
  have hc4 : ContDiffAt ℝ 4 c s := hc.of_le (by norm_num)
  have hc3 : ContDiffAt ℝ 3 c s := hc.of_le (by norm_num)
  rw [deriv_principalNormal_curveEvolute_frenet hc hκpos hκ hτ,
    norm_deriv_curveEvolute_of_unitSpeed hc3 hunit hκpos hκ,
    curveTangent_curveEvolute hc3 hκpos hκ hτ,
    curveBinormal_curveEvolute hc4 hκpos hκ hτ,
    smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : |frenetTorsion c s| / κ *
      -frenetCurvature (curveEvolute c) s * Real.sign (frenetTorsion c s) =
      -(frenetTorsion c s * frenetCurvature (curveEvolute c) s / κ) := by
    calc
      |frenetTorsion c s| / κ *
          -frenetCurvature (curveEvolute c) s * Real.sign (frenetTorsion c s)
        = -((|frenetTorsion c s| * Real.sign (frenetTorsion c s)) *
            frenetCurvature (curveEvolute c) s / κ) := by ring
      _ = -(frenetTorsion c s * frenetCurvature (curveEvolute c) s / κ) := by
            rw [abs_mul_sign_self]
  have h2 : |frenetTorsion c s| / κ *
      frenetTorsion (curveEvolute c) s * Real.sign (frenetTorsion c s) =
      frenetTorsion c s * frenetTorsion (curveEvolute c) s / κ := by
    calc
      |frenetTorsion c s| / κ *
          frenetTorsion (curveEvolute c) s * Real.sign (frenetTorsion c s)
        = (|frenetTorsion c s| * Real.sign (frenetTorsion c s)) *
            frenetTorsion (curveEvolute c) s / κ := by ring
      _ = frenetTorsion c s * frenetTorsion (curveEvolute c) s / κ := by
            rw [abs_mul_sign_self]
  rw [h1, h2]

/-- **Evolute torsion product identity** (`autoevolute3.tex`, line 120): for any regular $C^4$
constant-curvature curve $c$ ($\kappa > 0$) at $t$ with $\tau_c(t) \neq 0$,
$\tilde{\tau}(t) \tau_c(t) = \kappa^2$. -/
theorem frenetTorsion_curveEvolute_mul_eq_sq
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 4 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) (hτ : frenetTorsion c t ≠ 0) :
    frenetTorsion (curveEvolute c) t * frenetTorsion c t = κ ^ 2 := by
  have hc3 : ContDiffAt ℝ 3 c t := hc.of_le (by norm_num)
  have hc2 : ContDiffAt ℝ 2 c t := hc.of_le (by norm_num)
  have hκt_eq : frenetCurvature c t = κ := hκ.self_of_nhds
  have hκt : 0 < frenetCurvature c t := hκt_eq ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκt
  have hτ_cont : ContinuousAt (frenetTorsion c) t :=
    (contDiffAt_frenetTorsion hc hreg hacc).continuousAt
  have hev_B : curveBinormal (curveEvolute c) =ᶠ[nhds t]
      fun u ↦ Real.sign (frenetTorsion c t) • curveTangent c u := by
    rcases lt_trichotomy (frenetTorsion c t) 0 with hneg | hzero | hpos
    · filter_upwards [hc.eventually (by simp), hκ.eventually_nhds,
        hτ_cont.eventually_lt continuousAt_const hneg] with u hu4 huκ hu_lt
      rw [curveBinormal_curveEvolute hu4 hκpos huκ hu_lt.ne,
        Real.sign_of_neg hu_lt, Real.sign_of_neg hneg]
    · exact absurd hzero hτ
    · filter_upwards [hc.eventually (by simp), hκ.eventually_nhds,
        continuousAt_const.eventually_lt hτ_cont hpos] with u hu4 huκ hu_gt
      rw [curveBinormal_curveEvolute hu4 hκpos huκ hu_gt.ne',
        Real.sign_of_pos hu_gt, Real.sign_of_pos hpos]
  have hdB_ce : deriv (curveBinormal (curveEvolute c)) t =
      (Real.sign (frenetTorsion c t) * (‖deriv c t‖ * κ)) • principalNormal c t := by
    have hT_has := (hasDerivAt_curveTangent hc2 hreg).fun_const_smul
      (Real.sign (frenetTorsion c t))
    rw [(hT_has.congr_of_eventuallyEq hev_B).deriv, hκt_eq, smul_smul]
  have hv_ne : ‖deriv c t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have habs_ne : |frenetTorsion c t| ≠ 0 := abs_ne_zero.mpr hτ
  have hNN : ⟪principalNormal c t, principalNormal c t⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_principalNormal hacc, one_pow]
  rw [frenetTorsion_def, norm_deriv_curveEvolute hc3 hκpos hκ, hdB_ce,
    principalNormal_curveEvolute hc hκpos hκ hτ, inner_neg_right, real_inner_smul_left,
    hNN, mul_one]
  calc
    -(‖deriv c t‖ * |frenetTorsion c t| / κ)⁻¹ *
        -(Real.sign (frenetTorsion c t) * (‖deriv c t‖ * κ)) * frenetTorsion c t
      = (‖deriv c t‖ * |frenetTorsion c t| / κ)⁻¹ *
          (‖deriv c t‖ * κ * (Real.sign (frenetTorsion c t) *
            (|frenetTorsion c t| * Real.sign (frenetTorsion c t)))) := by
          nth_rw 3 [← abs_mul_sign_self (frenetTorsion c t)]
          ring
    _ = (‖deriv c t‖ * |frenetTorsion c t| / κ)⁻¹ *
          (‖deriv c t‖ * κ * (|frenetTorsion c t| *
            (Real.sign (frenetTorsion c t) * Real.sign (frenetTorsion c t)))) := by ring
    _ = (‖deriv c t‖ * |frenetTorsion c t| / κ)⁻¹ *
          (‖deriv c t‖ * κ * |frenetTorsion c t|) := by
          rw [sign_mul_self_of_ne_zero hτ, mul_one]
    _ = κ ^ 2 := by field_simp [hv_ne, habs_ne, hκpos.ne']

/-- Explicit formula for the Frenet torsion of `curveEvolute c`:
$\tilde{\tau}(t) = \kappa^2 / \tau_c(t)$. -/
theorem frenetTorsion_curveEvolute
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 4 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) (hτ : frenetTorsion c t ≠ 0) :
    frenetTorsion (curveEvolute c) t = κ ^ 2 / frenetTorsion c t :=
  (eq_div_iff hτ).mpr (frenetTorsion_curveEvolute_mul_eq_sq hc hκpos hκ hτ)

/-! ### Circular Helix Benchmark and Non-Congruence of General Constant-Curvature Evolutes -/

/-- Frenet curvature of the evolute of `unitSpeedHelix κ τ` (`0 < κ`, `τ ≠ 0`). -/
@[simp]
theorem frenetCurvature_curveEvolute_unitSpeedHelix
    {κ τ : ℝ} (hκ : 0 < κ) (hτ : τ ≠ 0) (s : ℝ) :
    frenetCurvature (curveEvolute (unitSpeedHelix κ τ)) s = κ :=
  frenetCurvature_curveEvolute (contDiff_unitSpeedHelix κ τ).contDiffAt hκ
    (Eventually.of_forall fun u ↦ frenetCurvature_unitSpeedHelix hκ τ u)
    (by rw [frenetTorsion_unitSpeedHelix hκ τ s]; exact hτ)

/-- Frenet torsion of the evolute of `unitSpeedHelix κ τ` (`0 < κ`, `τ ≠ 0`):
$\tilde{\tau}(s) = \kappa^2 / \tau$. -/
@[simp]
theorem frenetTorsion_curveEvolute_unitSpeedHelix
    {κ τ : ℝ} (hκ : 0 < κ) (hτ : τ ≠ 0) (s : ℝ) :
    frenetTorsion (curveEvolute (unitSpeedHelix κ τ)) s = κ ^ 2 / τ := by
  rw [frenetTorsion_curveEvolute (contDiff_unitSpeedHelix κ τ).contDiffAt hκ
    (Eventually.of_forall fun u ↦ frenetCurvature_unitSpeedHelix hκ τ u)
    (by rw [frenetTorsion_unitSpeedHelix hκ τ s]; exact hτ),
    frenetTorsion_unitSpeedHelix hκ τ s]

private lemma frenetTorsion_neg_curve
    {γ : ℝ → ℝ³} {t : ℝ} (hγ : ContDiffAt ℝ 3 γ t)
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    frenetTorsion (fun u ↦ -γ u) t = -frenetTorsion γ t := by
  let N : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := LinearIsometryEquiv.neg ℝ
  have hγN : ContDiffAt ℝ 3 (fun u ↦ -γ u) t := hγ.neg
  have hd1 : ∀ u, deriv (fun r ↦ -γ r) u = -deriv γ u := fun u ↦ deriv.neg (f := γ)
  have hd2 : ∀ u, deriv (deriv (fun r ↦ -γ r)) u = -deriv (deriv γ) u := fun u ↦ by
    rw [funext hd1]; exact deriv.neg (f := deriv γ)
  have hd3 : deriv (deriv (deriv (fun r ↦ -γ r))) t = -deriv (deriv (deriv γ)) t := by
    rw [funext hd2]; exact deriv.neg (f := deriv (deriv γ))
  have hregN : deriv (fun u ↦ -γ u) t ≠ 0 := by rw [hd1 t, neg_ne_zero]; exact hreg
  have hκN : 0 < frenetCurvature (fun u ↦ -γ u) t := by
    have h1 := frenetCurvature_rigidMotion N.toLinearIsometry 0 (hγ.of_le (by norm_num))
    simpa [N] using h1.trans_gt (frenetCurvature_pos_iff.mpr ⟨hreg, hacc⟩)
  have haccN : curveNormalAccel (fun u ↦ -γ u) t ≠ 0 := (frenetCurvature_pos_iff.mp hκN).2
  rw [frenetTorsion_eq_inner_crossProduct_div hγN hregN haccN,
    frenetTorsion_eq_inner_crossProduct_div hγ hreg hacc,
    hd1 t, hd2 t, hd3]
  have hcross_neg : toLp 2 (ofLp (-deriv γ t) ⨯₃ ofLp (-deriv (deriv γ) t)) =
      toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t)) := by
    ext i; fin_cases i <;> simp [cross_apply] <;> ring
  rw [hcross_neg, inner_neg_right, neg_div]

private lemma frenetTorsion_rigidMotion_abs
    {γ : ℝ → ℝ³} {t : ℝ} (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (b : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    |frenetTorsion (fun u ↦ Q (γ u) + b) t| = |frenetTorsion γ t| := by
  have hdet_or : Q.toLinearMap.det = 1 ∨ Q.toLinearMap.det = -1 := by
    have hu := Unitary.det_eq_one_or_eq_neg_one (Unitary.linearIsometryEquiv.symm Q)
    rw [Unitary.coe_symm_linearIsometryEquiv_apply, ContinuousLinearMap.det] at hu
    exact hu
  rcases hdet_or with hdet1 | hdet_neg1
  · rw [frenetTorsion_rigidMotion_of_det_one hdet1 b hγ hreg hacc]
  · let N : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := LinearIsometryEquiv.neg ℝ
    have hdetN : N.toLinearMap.det = -1 := by
      let e₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      have hmat : LinearMap.toMatrix e₀ e₀ N.toLinearMap = -(1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [N, e₀, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      rw [← LinearMap.det_toMatrix e₀, hmat, Matrix.det_neg, Fintype.card_fin]
      norm_num
    let Q' : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := N.trans Q
    have hdetQ' : Q'.toLinearMap.det = 1 := by
      change (Q.toLinearMap.comp N.toLinearMap).det = 1
      rw [LinearMap.det_comp, hdet_neg1, hdetN]; ring
    have hγN : ContDiffAt ℝ 3 (fun u ↦ -γ u) t := hγ.neg
    have hregN : deriv (fun u ↦ -γ u) t ≠ 0 := by
      have hdN : deriv (fun u ↦ -γ u) t = -deriv γ t := deriv.neg (f := γ)
      rw [hdN, neg_ne_zero]; exact hreg
    have hκN : 0 < frenetCurvature (fun u ↦ -γ u) t := by
      have h1 := frenetCurvature_rigidMotion N.toLinearIsometry 0 (hγ.of_le (by norm_num))
      simpa [N] using h1.trans_gt (frenetCurvature_pos_iff.mpr ⟨hreg, hacc⟩)
    have haccN : curveNormalAccel (fun u ↦ -γ u) t ≠ 0 := (frenetCurvature_pos_iff.mp hκN).2
    have hfn : (fun u ↦ Q (γ u) + b) = fun u ↦ Q' (-γ u) + b := by
      funext u; simp [Q', N]
    rw [hfn, frenetTorsion_rigidMotion_of_det_one hdetQ' b hγN hregN haccN,
      frenetTorsion_neg_curve hγ hreg hacc, abs_neg]

private lemma hasDerivAt_comp_affine {f : ℝ → ℝ³} {a b u : ℝ}
    (hf : DifferentiableAt ℝ f (a * u + b)) :
    HasDerivAt (fun r ↦ f (a * r + b)) (a • deriv f (a * u + b)) u := by
  have haff : HasDerivAt (fun r ↦ a * r + b) a u := by
    simpa using ((hasDerivAt_id u).const_mul a).add_const b
  simpa [Function.comp_def] using hf.hasDerivAt.scomp u haff

private lemma frenetTorsion_comp_affine
    {γ : ℝ → ℝ³} {a b t : ℝ} (ha : a ≠ 0) (hγ : ContDiff ℝ 3 γ)
    (hreg : deriv γ (a * t + b) ≠ 0) (hacc : curveNormalAccel γ (a * t + b) ≠ 0) :
    |frenetTorsion (fun u ↦ γ (a * u + b)) t| = |frenetTorsion γ (a * t + b)| := by
  have hd_diff1 : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hd_diff2 : Differentiable ℝ (deriv γ) :=
    ((hγ.contDiffOn (s := univ)).deriv_of_isOpen isOpen_univ (m := 2)
      (by norm_num)).differentiableOn (by norm_num) |> differentiableOn_univ.mp
  have hd_diff3 : Differentiable ℝ (deriv (deriv γ)) :=
    (((hγ.contDiffOn (s := univ)).deriv_of_isOpen isOpen_univ (m := 2)
      (by norm_num)).deriv_of_isOpen isOpen_univ (m := 1)
      (by norm_num)).differentiableOn one_ne_zero |> differentiableOn_univ.mp
  have hd1 : ∀ u, deriv (fun r ↦ γ (a * r + b)) u = a • deriv γ (a * u + b) :=
    fun u ↦ (hasDerivAt_comp_affine (hd_diff1 (a * u + b))).deriv
  have hd2 : ∀ u, deriv (deriv (fun r ↦ γ (a * r + b))) u =
      (a ^ 2) • deriv (deriv γ) (a * u + b) := fun u ↦ by
    rw [funext hd1]
    have hc := (hasDerivAt_comp_affine (hd_diff2 (a * u + b))).fun_const_smul a
    rw [hc.deriv, smul_smul, sq]
  have hd3 : deriv (deriv (deriv (fun r ↦ γ (a * r + b)))) t =
      (a ^ 3) • deriv (deriv (deriv γ)) (a * t + b) := by
    rw [funext hd2]
    have hc := (hasDerivAt_comp_affine (hd_diff3 (a * t + b))).fun_const_smul (a ^ 2)
    rw [hc.deriv, smul_smul, show a ^ 2 * a = a ^ 3 by ring]
  have hγ_aff : ContDiffAt ℝ 3 (fun r ↦ γ (a * r + b)) t :=
    (hγ.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffAt
  have hreg_aff : deriv (fun r ↦ γ (a * r + b)) t ≠ 0 := by
    rw [hd1 t]; exact smul_ne_zero ha hreg
  have hW_ne : toLp 2 (ofLp (deriv γ (a * t + b)) ⨯₃ ofLp (deriv (deriv γ) (a * t + b))) ≠ 0 :=
    (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  have hacc_aff : curveNormalAccel (fun r ↦ γ (a * r + b)) t ≠ 0 := by
    rw [curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg_aff, hd1 t, hd2 t,
      ofLp_smul, ofLp_smul, LinearMap.map_smul₂, map_smul, toLp_smul, toLp_smul, smul_smul]
    exact smul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 ha)) hW_ne
  rw [frenetTorsion_eq_inner_crossProduct_div hγ_aff hreg_aff hacc_aff,
    frenetTorsion_eq_inner_crossProduct_div hγ.contDiffAt hreg hacc,
    hd1 t, hd2 t, hd3, ofLp_smul, ofLp_smul, LinearMap.map_smul₂, map_smul,
    toLp_smul, toLp_smul, smul_smul, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have ha6 : a ^ 6 ≠ 0 := pow_ne_zero 6 ha
  have hnum : a * a ^ 2 * (a ^ 3 *
      ⟪toLp 2 (ofLp (deriv γ (a * t + b)) ⨯₃ ofLp (deriv (deriv γ) (a * t + b))),
        deriv (deriv (deriv γ)) (a * t + b)⟫) =
      a ^ 6 * ⟪toLp 2 (ofLp (deriv γ (a * t + b)) ⨯₃ ofLp (deriv (deriv γ) (a * t + b))),
        deriv (deriv (deriv γ)) (a * t + b)⟫ := by ring
  have hden : (a * a ^ 2) ^ 2 *
      ‖toLp 2 (ofLp (deriv γ (a * t + b)) ⨯₃ ofLp (deriv (deriv γ) (a * t + b)))‖ ^ 2 =
      a ^ 6 * ‖toLp 2 (ofLp (deriv γ (a * t + b)) ⨯₃
        ofLp (deriv (deriv γ) (a * t + b)))‖ ^ 2 := by ring
  rw [hnum, hden, mul_div_mul_left _ _ ha6]

/-- **Non-congruence of constant-curvature evolutes in general** (`autoevolute3.tex`, line 135):
when $|\tau| \neq \kappa$ (with $\kappa > 0$, $\tau \neq 0$), no Euclidean rigid motion
$x \mapsto Q(x) + b$ ($Q \in \mathrm{O}(3)$) and affine reparametrization $s \mapsto a s + s_0$
carry `unitSpeedHelix κ τ` onto its evolute `curveEvolute (unitSpeedHelix κ τ)`. -/
theorem curveEvolute_unitSpeedHelix_not_congruent
    {κ τ : ℝ} (hκ : 0 < κ) (hτ : τ ≠ 0) (hne : |τ| ≠ κ) :
    ¬ ∃ (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
        (b : EuclideanSpace ℝ (Fin 3)) (a s₀ : ℝ),
        ∀ s : ℝ, curveEvolute (unitSpeedHelix κ τ) s = Q (unitSpeedHelix κ τ (a * s + s₀)) + b := by
  rintro ⟨Q, b, a, s₀, heq⟩
  have ha : a ≠ 0 := by
    intro ha0
    have hconst : ∀ s : ℝ, curveEvolute (unitSpeedHelix κ τ) s =
        Q (unitSpeedHelix κ τ s₀) + b := fun s ↦ by simpa [ha0] using heq s
    have hd0 : deriv (curveEvolute (unitSpeedHelix κ τ)) 0 = 0 := by
      rw [funext hconst, deriv_const]
    have hne0 := deriv_curveEvolute_ne_zero (t := 0) (contDiff_unitSpeedHelix κ τ).contDiffAt hκ
      (Eventually.of_forall fun u ↦ frenetCurvature_unitSpeedHelix hκ τ u)
      (by rw [frenetTorsion_unitSpeedHelix hκ τ 0]; exact hτ)
    exact hne0 hd0
  have hfn : curveEvolute (unitSpeedHelix κ τ) =
      fun s ↦ Q (unitSpeedHelix κ τ (a * s + s₀)) + b := funext heq
  have hhelix3 : ContDiff ℝ 3 (unitSpeedHelix κ τ) := contDiff_unitSpeedHelix κ τ
  have hκ0 : 0 < frenetCurvature (unitSpeedHelix κ τ) (a * 0 + s₀) := by
    rw [frenetCurvature_unitSpeedHelix hκ τ (a * 0 + s₀)]; exact hκ
  obtain ⟨hreg0, hacc0⟩ := frenetCurvature_pos_iff.mp hκ0
  let γ_aff : ℝ → ℝ³ := fun s ↦ unitSpeedHelix κ τ (a * s + s₀)
  have hγ_aff3 : ContDiffAt ℝ 3 γ_aff 0 :=
    (hhelix3.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffAt
  have hd_diff1 : Differentiable ℝ (unitSpeedHelix κ τ) := hhelix3.differentiable (by norm_num)
  have hd_diff2 : Differentiable ℝ (deriv (unitSpeedHelix κ τ)) :=
    ((hhelix3.contDiffOn (s := univ)).deriv_of_isOpen isOpen_univ (m := 2)
      (by norm_num)).differentiableOn (by norm_num) |> differentiableOn_univ.mp
  have hd_aff0 : deriv γ_aff 0 = a • deriv (unitSpeedHelix κ τ) (a * 0 + s₀) :=
    (hasDerivAt_comp_affine (hd_diff1 (a * 0 + s₀))).deriv
  have hreg_aff : deriv γ_aff 0 ≠ 0 := by
    rw [hd_aff0]; exact smul_ne_zero ha hreg0
  have hacc_aff : curveNormalAccel γ_aff 0 ≠ 0 := by
    have hd2 : deriv (deriv γ_aff) 0 =
        (a ^ 2) • deriv (deriv (unitSpeedHelix κ τ)) (a * 0 + s₀) := by
      have hd1_all : ∀ u, deriv γ_aff u = a • deriv (unitSpeedHelix κ τ) (a * u + s₀) :=
        fun u ↦ (hasDerivAt_comp_affine (hd_diff1 (a * u + s₀))).deriv
      rw [funext hd1_all]
      have hc := (hasDerivAt_comp_affine (hd_diff2 (a * 0 + s₀))).fun_const_smul a
      rw [hc.deriv, smul_smul, sq]
    rw [curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg_aff, hd_aff0, hd2,
      ofLp_smul, ofLp_smul, LinearMap.map_smul₂, map_smul, toLp_smul, toLp_smul, smul_smul]
    exact smul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 ha))
      ((curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg0).mp hacc0)
  have hτ_eq : |frenetTorsion (curveEvolute (unitSpeedHelix κ τ)) 0| = |τ| := by
    rw [hfn, frenetTorsion_rigidMotion_abs Q b hγ_aff3 hreg_aff hacc_aff]
    change |frenetTorsion (fun u ↦ unitSpeedHelix κ τ (a * u + s₀)) 0| = |τ|
    rw [frenetTorsion_comp_affine ha hhelix3 hreg0 hacc0,
      frenetTorsion_unitSpeedHelix hκ τ (a * 0 + s₀)]
  rw [frenetTorsion_curveEvolute_unitSpeedHelix hκ hτ 0, abs_div, abs_pow,
    abs_of_pos hκ] at hτ_eq
  have hsq : κ ^ 2 = |τ| ^ 2 := by
    have habs : |τ| ≠ 0 := abs_ne_zero.mpr hτ
    field_simp [habs] at hτ_eq
    linarith
  exact hne ((sq_eq_sq₀ (abs_nonneg τ) hκ.le).mp hsq.symm)

end Papers.arxiv_2102_00832
