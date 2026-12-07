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

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import Papers.arxiv_2102_00832.EvoluteCanal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Midpoint Curve and Enveloping Canal Surface of Constant-Curvature Evolute Pairs

This module formalizes the midpoint curve, enveloping canal surface, sphere-envelope tangency, and
extrinsic and intrinsic geodesic properties of a constant-curvature space curve $c$ and its evolute
$\tilde{c}$ from Hermann Karcher and Ekkehard-H. Tjaden, *ccc-Autoevolutes*, `arXiv:2102.00832v2`,
under standard Lean axioms:

1. **Midpoint curve**: `midpointCurve` defines $m(s) = \frac{1}{2}(c(s) + \tilde{c}(s))$, proves
   $m(s) = c(s) + (2 \kappa)^{-1} N_c(s)$, and computes $m'(s)$ in both arbitrary speed and unit
   speed.
2. **Enveloping canal surface**: `characteristicTangent` defines the unit characteristic vector
   $W_{c,\kappa}(s) \propto \tau_c(s) T_c(s) - \kappa B_c(s)$ orthogonal to $m'(s)$ and
   $N_c(s)$, and `canalSurface` parametrizes the canal surface enveloping the spheres of radius
   $(2 \kappa)^{-1}$ centered along $m(s)$. We establish sphere membership, common tangent planes
   with every enveloped sphere, coincidence with $c(s)$ along $\theta = 0$ and $\tilde{c}(s)$ along
   $\theta = \pi$, immersion regularity, and surface normal alignment $\pm N_c(s)$.
3. **Geodesic property of $c$ and $\tilde{c}$**: `covariantAccel` defines the intrinsic covariant
   acceleration via `ParametricSurface.christoffelSecond`, and we prove the Gauss acceleration
   decomposition along any surface curve, the extrinsic-to-intrinsic equivalence, and both the
   extrinsic and intrinsic geodesic equations for $c$ and $\tilde{c}$ on `canalSurface`.

## Main declarations

- `Papers.«arxiv-2102.00832».midpointCurve`,
  `Papers.«arxiv-2102.00832».characteristicTangent`,
  `Papers.«arxiv-2102.00832».canalSurface`: midpoint curve and canal surface envelope.
- `Papers.«arxiv-2102.00832».canalSurface_mem_sphere`,
  `Papers.«arxiv-2102.00832».inner_paramTangent_canalSurface_sub_midpointCurve`,
  `Papers.«arxiv-2102.00832».unitNormal_canalSurface_zero`,
  `Papers.«arxiv-2102.00832».unitNormal_canalSurface_pi`: sphere-envelope tangency and normal
  alignment along $c$ and $\tilde{c}$.
- `Papers.«arxiv-2102.00832».covariantAccel`,
  `Papers.«arxiv-2102.00832».covariantAccel_eq_zero_iff_inner_paramTangent_eq_zero`,
  `Papers.«arxiv-2102.00832».covariantAccel_canalSurface_curve_zero`,
  `Papers.«arxiv-2102.00832».inner_curveNormalAccel_curveEvolute_paramTangent_canalSurface`,
  `Papers.«arxiv-2102.00832».covariantAccel_canalSurface_curveEvolute_reparam_zero`: intrinsic and
  extrinsic geodesic characterizations of $c$ and $\tilde{c}$ on the canal surface.

## Source correspondence

- `autoevolute3.tex`, lines 123–133: `midpointCurve`, `characteristicTangent`, `canalSurface`,
  `canalSurface_mem_sphere`, `inner_paramTangent_canalSurface_sub_midpointCurve`,
  `unitNormal_canalSurface_zero`, `unitNormal_canalSurface_pi`,
  `covariantAccel_canalSurface_curve_zero`,
  `inner_curveNormalAccel_curveEvolute_paramTangent_canalSurface`,
  `covariantAccel_canalSurface_curveEvolute_reparam_zero`.

## Formalization notes

None.
-/

public section

open Filter InnerProductGeometry ParametricSurface Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2102_00832

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The **midpoint curve** (`autoevolute3.tex`, line 128)
$m(s) = \frac{1}{2}(c(s) + \tilde{c}(s))$ of a space curve $c$ and its evolute $\tilde{c}$. -/
def midpointCurve (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ)⁻¹ • (c s + curveEvolute c s)

/-- Definitional unfolding of `midpointCurve`. -/
lemma midpointCurve_def (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    midpointCurve c s = (2 : ℝ)⁻¹ • (c s + curveEvolute c s) := by
  rfl

/-- Principal-normal displacement form of `midpointCurve`: when $\kappa_c(s) = \kappa$,
$m(s) = c(s) + (2 \kappa)^{-1} N_c(s)$. -/
theorem midpointCurve_eq_add_smul_principalNormal
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ} (hκ : frenetCurvature c s = κ) :
    midpointCurve c s = c s + (2 * κ)⁻¹ • principalNormal c s := by
  rw [midpointCurve_def, curveEvolute_of_frenetCurvature_eq hκ, ← add_assoc, ← two_smul ℝ (c s),
    smul_add, smul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, mul_inv_rev, mul_comm]

/-- Arbitrary-speed derivative of `midpointCurve`: for $C^3$ constant-curvature $c$ ($\kappa > 0$),
$m'(t) = \frac{1}{2} \|c'(t)\| (T_c(t) + (\tau_c(t) / \kappa) B_c(t))$. -/
theorem hasDerivAt_midpointCurve
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 3 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) :
    HasDerivAt (midpointCurve c)
      ((2 : ℝ)⁻¹ • (‖deriv c t‖ • curveTangent c t +
        (‖deriv c t‖ * frenetTorsion c t / κ) • curveBinormal c t)) t := by
  rw [funext (midpointCurve_def c)]
  have hc_has := (hc.differentiableAt (by norm_num)).hasDerivAt
  have hce_has := hasDerivAt_curveEvolute_of_frenetCurvature_eventuallyEq hc hκpos hκ
  refine ((hc_has.fun_add hce_has).fun_const_smul (2 : ℝ)⁻¹).congr_deriv ?_
  nth_rw 1 [deriv_eq_norm_smul_curveTangent c t]

/-- Unit-speed derivative of `midpointCurve`:
$m'(s) = \frac{1}{2}(T_c(s) + (\tau_c(s) / \kappa) B_c(s))$. -/
theorem deriv_midpointCurve_of_unitSpeed
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 3 c s) (hunit : ‖deriv c s‖ = 1) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) :
    deriv (midpointCurve c) s =
      (2 : ℝ)⁻¹ • (curveTangent c s + (frenetTorsion c s / κ) • curveBinormal c s) := by
  simpa [hunit] using (hasDerivAt_midpointCurve hc hκpos hκ).deriv

/-- The velocity $m'(t)$ of `midpointCurve c` is orthogonal to the principal normal $N_c(t)$. -/
theorem inner_deriv_midpointCurve_principalNormal
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t κ : ℝ}
    (hc : ContDiffAt ℝ 3 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) :
    ⟪deriv (midpointCurve c) t, principalNormal c t⟫ = 0 := by
  rw [(hasDerivAt_midpointCurve hc hκpos hκ).deriv, real_inner_smul_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, inner_curveTangent_principalNormal,
    inner_curveBinormal_principalNormal]
  ring

/-- Unit vector $W_{c,\kappa}(s) = (\kappa^2 + \tau_c(s)^2)^{-1/2} (\tau_c(s) T_c(s) -
\kappa B_c(s))$ spanning, together with $N_c(s)$, the characteristic plane orthogonal to $m'(s)$. -/
def characteristicTangent (c : ℝ → EuclideanSpace ℝ (Fin 3)) (κ s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (√(κ ^ 2 + frenetTorsion c s ^ 2))⁻¹ •
    (frenetTorsion c s • curveTangent c s - κ • curveBinormal c s)

/-- Definitional unfolding of `characteristicTangent`. -/
lemma characteristicTangent_def (c : ℝ → EuclideanSpace ℝ (Fin 3)) (κ s : ℝ) :
    characteristicTangent c κ s =
      (√(κ ^ 2 + frenetTorsion c s ^ 2))⁻¹ •
        (frenetTorsion c s • curveTangent c s - κ • curveBinormal c s) := by
  rfl

private lemma norm_characteristicTangent
    {c : ℝ → ℝ³} {t κ : ℝ} (hκpos : 0 < κ) (hreg : deriv c t ≠ 0)
    (hacc : curveNormalAccel c t ≠ 0) :
    ‖characteristicTangent c κ t‖ = 1 := by
  have hkt : 0 < κ ^ 2 + frenetTorsion c t ^ 2 := by positivity
  rw [characteristicTangent_def, sub_eq_add_neg, ← neg_smul, smul_add, smul_smul, smul_smul]
  refine norm_sin_cos_combination (norm_curveTangent hreg) (norm_curveBinormal hreg hacc)
    (inner_curveTangent_curveBinormal c t) _ _ ?_
  have hsq : √(κ ^ 2 + frenetTorsion c t ^ 2) ^ 2 = κ ^ 2 + frenetTorsion c t ^ 2 :=
    Real.sq_sqrt hkt.le
  field_simp [hkt.ne', (Real.sqrt_pos.mpr hkt).ne']
  linarith

private lemma inner_principalNormal_characteristicTangent (c : ℝ → ℝ³) (κ t : ℝ) :
    ⟪principalNormal c t, characteristicTangent c κ t⟫ = 0 := by
  rw [characteristicTangent_def, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right,
    inner_principalNormal_curveTangent, inner_principalNormal_curveBinormal]
  ring

private lemma inner_deriv_midpointCurve_characteristicTangent
    {c : ℝ → ℝ³} {t κ : ℝ}
    (hc : ContDiffAt ℝ 3 c t) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds t] fun _ ↦ κ) :
    ⟪deriv (midpointCurve c) t, characteristicTangent c κ t⟫ = 0 := by
  have hκt : 0 < frenetCurvature c t := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκt
  rw [(hasDerivAt_midpointCurve hc hκpos hκ).deriv, characteristicTangent_def,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    inner_curveTangent_curveBinormal, inner_curveBinormal_curveTangent,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_curveTangent hreg, norm_curveBinormal hreg hacc]
  field_simp [hκpos.ne']
  ring

/-- The **enveloping canal surface** (`autoevolute3.tex`, lines 123–133) of spheres of radius
$(2 \kappa)^{-1}$ centered along `midpointCurve c`, parametrized at $p = (s, \theta) \in
\mathbb{R}^2$ by the characteristic circle orthogonal to $m'(s)$:
$\Sigma_{c,\kappa}(s, \theta) = m(s) + (2 \kappa)^{-1} (-\cos\theta\, N_c(s) +
\sin\theta\, W_{c,\kappa}(s))$. -/
def canalSurface (c : ℝ → EuclideanSpace ℝ (Fin 3)) (κ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  midpointCurve c (p.ofLp 0) +
    (2 * κ)⁻¹ • (-Real.cos (p.ofLp 1) • principalNormal c (p.ofLp 0) +
      Real.sin (p.ofLp 1) • characteristicTangent c κ (p.ofLp 0))

/-- Definitional unfolding of `canalSurface`. -/
lemma canalSurface_def (c : ℝ → EuclideanSpace ℝ (Fin 3)) (κ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    canalSurface c κ p =
      midpointCurve c (p.ofLp 0) +
        (2 * κ)⁻¹ • (-Real.cos (p.ofLp 1) • principalNormal c (p.ofLp 0) +
          Real.sin (p.ofLp 1) • characteristicTangent c κ (p.ofLp 0)) := by
  rfl

/-- Along $\theta = 0$, `canalSurface c κ` traces the original curve $c(s)$ whenever
$\kappa_c(s) = \kappa$. -/
theorem canalSurface_zero {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hκ : frenetCurvature c s = κ) :
    canalSurface c κ (toLp 2 ![s, 0]) = c s := by
  rw [canalSurface_def]
  simp [midpointCurve_eq_add_smul_principalNormal hκ]

/-- Along $\theta = \pi$, `canalSurface c κ` traces the evolute $\tilde{c}(s)$ whenever
$\kappa_c(s) = \kappa > 0$. -/
theorem canalSurface_pi {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hκpos : 0 < κ) (hκ : frenetCurvature c s = κ) :
    canalSurface c κ (toLp 2 ![s, Real.pi]) = curveEvolute c s := by
  rw [canalSurface_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi, Real.sin_pi,
    neg_neg, one_smul, zero_smul, add_zero, midpointCurve_eq_add_smul_principalNormal hκ,
    curveEvolute_of_frenetCurvature_eq hκ, add_assoc, ← add_smul]
  congr 2
  field_simp [hκpos.ne']
  ring

/-- **Sphere family membership**: every point $\Sigma_{c,\kappa}(s, \theta)$ lies on the sphere of
radius $(2 \kappa)^{-1}$ centered at $m(s)$. -/
theorem canalSurface_mem_sphere
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {κ : ℝ} (hκpos : 0 < κ)
    (p : EuclideanSpace ℝ (Fin 2)) (hκ : frenetCurvature c (p.ofLp 0) = κ) :
    canalSurface c κ p ∈ Metric.sphere (midpointCurve c (p.ofLp 0)) (2 * κ)⁻¹ := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ ▸ hκpos)
  rw [Metric.mem_sphere, dist_eq_norm, canalSurface_def, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by positivity),
    norm_sin_cos_combination (norm_principalNormal hacc)
      (norm_characteristicTangent hκpos hreg hacc)
      (inner_principalNormal_characteristicTangent c κ (p.ofLp 0))
      (-Real.cos (p.ofLp 1)) (Real.sin (p.ofLp 1))
      (by linear_combination Real.sin_sq_add_cos_sq (p.ofLp 1)),
    mul_one]

private lemma contDiffAt_characteristicTangent {n : ℕ} {c : ℝ → ℝ³} {t κ : ℝ}
    (hc : ContDiffAt ℝ (n + 3 : ℕ) c t) (hκpos : 0 < κ) (hreg : deriv c t ≠ 0)
    (hacc : curveNormalAccel c t ≠ 0) :
    ContDiffAt ℝ n (characteristicTangent c κ) t := by
  have hτ : ContDiffAt ℝ n (frenetTorsion c) t := contDiffAt_frenetTorsion hc hreg hacc
  have hT : ContDiffAt ℝ n (curveTangent c) t :=
    contDiffAt_curveTangent (hc.of_le (by exact_mod_cast Nat.le_add_right (n + 1) 2)) hreg
  have hB : ContDiffAt ℝ n (curveBinormal c) t :=
    contDiffAt_curveBinormal (hc.of_le (by exact_mod_cast Nat.le_succ (n + 2))) hreg hacc
  have hkt_ne : κ ^ 2 + frenetTorsion c t ^ 2 ≠ 0 := by positivity
  have hrad : ContDiffAt ℝ n (fun u ↦ (√(κ ^ 2 + frenetTorsion c u ^ 2))⁻¹) t :=
    ((Real.contDiffAt_sqrt hkt_ne).comp t
      (contDiffAt_const.add (hτ.pow 2))).inv (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [funext (characteristicTangent_def c κ)]
  exact hrad.smul ((hτ.smul hT).sub (hB.const_smul κ))

private lemma contDiffAt_canalSurface {n : ℕ} {c : ℝ → ℝ³} {κ : ℝ} {p : ℝ²}
    (hc : ContDiffAt ℝ (n + 3 : ℕ) c (p.ofLp 0)) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds (p.ofLp 0)] fun _ ↦ κ) :
    ContDiffAt ℝ n (canalSurface c κ) p := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hκ0 : 0 < frenetCurvature c (p.ofLp 0) := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ0
  have hm : ContDiffAt ℝ n (midpointCurve c) (p.ofLp 0) := by
    rw [funext (midpointCurve_def c)]
    have hc_n : ContDiffAt ℝ n c (p.ofLp 0) :=
      hc.of_le (by exact_mod_cast Nat.le_add_right n 3)
    have hce_n : ContDiffAt ℝ n (curveEvolute c) (p.ofLp 0) :=
      contDiffAt_curveEvolute (hc.of_le (by exact_mod_cast Nat.le_succ (n + 2))) hκpos hκ
    exact (hc_n.add hce_n).const_smul (2 : ℝ)⁻¹
  have hN : ContDiffAt ℝ n (principalNormal c) (p.ofLp 0) :=
    contDiffAt_principalNormal (hc.of_le (by exact_mod_cast Nat.le_succ (n + 2))) hreg hacc
  have hW : ContDiffAt ℝ n (characteristicTangent c κ) (p.ofLp 0) :=
    contDiffAt_characteristicTangent hc hκpos hreg hacc
  have hcos : ContDiffAt ℝ n (fun q : ℝ² ↦ -Real.cos (P1 q)) p :=
    (Real.contDiff_cos.contDiffAt.comp p P1.contDiff.contDiffAt).neg
  have hsin : ContDiffAt ℝ n (fun q : ℝ² ↦ Real.sin (P1 q)) p :=
    Real.contDiff_sin.contDiffAt.comp p P1.contDiff.contDiffAt
  have hfn : canalSurface c κ = fun q ↦
      midpointCurve c (P0 q) +
        (2 * κ)⁻¹ • ((-Real.cos (P1 q)) • principalNormal c (P0 q) +
          Real.sin (P1 q) • characteristicTangent c κ (P0 q)) := by
    funext q; rw [canalSurface_def]; rfl
  rw [hfn]
  exact (hm.comp p P0.contDiff.contDiffAt).add
    (((hcos.smul (hN.comp p P0.contDiff.contDiffAt)).add
      (hsin.smul (hW.comp p P0.contDiff.contDiffAt))).const_smul (2 * κ)⁻¹)

private lemma hasDerivAt_shift_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : ℝ} (hf : DifferentiableAt ℝ f s) :
    HasDerivAt (fun t : ℝ ↦ f (s + t)) (deriv f s) 0 := by
  have h0 : HasDerivAt (fun t : ℝ ↦ s + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add s
  have hf0 : HasDerivAt f (deriv f s) (s + 0) := by simpa using hf.hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ f (s + t)) ((1 : ℝ) • deriv f s) 0 := hf0.scomp 0 h0
  simpa using h1

private lemma hasDerivAt_shift_sub_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (t : ℝ) {v : E} (hg : HasDerivAt g v 0) :
    HasDerivAt (fun u : ℝ ↦ g (u - t)) v t := by
  have hfn : (fun u : ℝ ↦ g (u - t)) = g ∘ fun u : ℝ ↦ -t + u := by
    funext u; rw [sub_eq_add_neg, add_comm]; rfl
  have h0 : HasDerivAt (fun u : ℝ ↦ -t + u) 1 t := by
    simpa using (hasDerivAt_id t).const_add (-t)
  have hg' : HasDerivAt g v (-t + t) := by rwa [neg_add_cancel]
  rw [hfn]
  simpa using hg'.scomp t h0

private lemma paramTangent_eq_deriv_line {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : DifferentiableAt ℝ σ p) (i : Fin 2) :
    paramTangent σ p i = deriv (fun t : ℝ ↦ σ (p + t • EuclideanSpace.single i 1)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    exact h0.const_add p
  have h0pt : p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = p := by simp
  have hcomp : HasDerivAt (fun t : ℝ ↦ σ (p + t • EuclideanSpace.single i 1))
      (fderiv ℝ σ p (EuclideanSpace.single i 1)) 0 := by
    have hσ' : HasFDerivAt σ (fderiv ℝ σ p) (p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      rw [h0pt]; exact hσ.hasFDerivAt
    exact hσ'.comp_hasDerivAt 0 hline
  rw [paramTangent_def, hcomp.deriv]

/-- Angular coordinate tangent $\partial_1 \Sigma_{c,\kappa}(p)$ of `canalSurface`:
$\partial_\theta \Sigma_{c,\kappa}(s, \theta) = (2 \kappa)^{-1} (\sin\theta\, N_c(s) +
\cos\theta\, W_{c,\kappa}(s))$. -/
theorem paramTangent_canalSurface_one
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hc : ContDiffAt ℝ 4 c (p.ofLp 0)) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds (p.ofLp 0)] fun _ ↦ κ) :
    paramTangent (canalSurface c κ) p 1 =
      (2 * κ)⁻¹ • (Real.sin (p.ofLp 1) • principalNormal c (p.ofLp 0) +
        Real.cos (p.ofLp 1) • characteristicTangent c κ (p.ofLp 0)) := by
  have hdiff : DifferentiableAt ℝ (canalSurface c κ) p :=
    (contDiffAt_canalSurface (n := 1) hc hκpos hκ).differentiableAt one_ne_zero
  rw [paramTangent_eq_deriv_line hdiff 1]
  let s := p.ofLp 0
  let θ := p.ofLp 1
  have hfn : (fun t : ℝ ↦ canalSurface c κ (p + t • EuclideanSpace.single 1 1)) =
      fun t : ℝ ↦ midpointCurve c s +
        (2 * κ)⁻¹ • (-Real.cos (θ + t) • principalNormal c s +
          Real.sin (θ + t) • characteristicTangent c κ s) := by
    funext t
    have h0 : (p + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = s := by
      simp [s, EuclideanSpace.single]
    have h1 : (p + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = θ + t := by
      simp [θ, EuclideanSpace.single]
    rw [canalSurface_def, h0, h1]
  rw [hfn]
  have hadd : HasDerivAt (fun t : ℝ ↦ θ + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add θ
  have hc1 : HasDerivAt (fun t : ℝ ↦ -Real.cos (θ + t) • principalNormal c s)
      (Real.sin θ • principalNormal c s) 0 := by
    simpa using ((Real.hasDerivAt_cos (θ + 0)).comp 0 hadd).neg.smul_const (principalNormal c s)
  have hs1 : HasDerivAt (fun t : ℝ ↦ Real.sin (θ + t) • characteristicTangent c κ s)
      (Real.cos θ • characteristicTangent c κ s) 0 := by
    simpa using ((Real.hasDerivAt_sin (θ + 0)).comp 0 hadd).smul_const
      (characteristicTangent c κ s)
  exact (((hc1.fun_add hs1).fun_const_smul (2 * κ)⁻¹).const_add (midpointCurve c s)).deriv

/-- Longitudinal coordinate tangent $\partial_0 \Sigma_{c,\kappa}(p)$ of `canalSurface`. -/
theorem paramTangent_canalSurface_zero
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hc : ContDiffAt ℝ 4 c (p.ofLp 0)) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds (p.ofLp 0)] fun _ ↦ κ) :
    paramTangent (canalSurface c κ) p 0 =
      deriv (midpointCurve c) (p.ofLp 0) +
        (2 * κ)⁻¹ • (-Real.cos (p.ofLp 1) • deriv (principalNormal c) (p.ofLp 0) +
          Real.sin (p.ofLp 1) • deriv (characteristicTangent c κ) (p.ofLp 0)) := by
  have hdiff : DifferentiableAt ℝ (canalSurface c κ) p :=
    (contDiffAt_canalSurface (n := 1) hc hκpos hκ).differentiableAt one_ne_zero
  rw [paramTangent_eq_deriv_line hdiff 0]
  let s := p.ofLp 0
  let θ := p.ofLp 1
  have hκ0 : 0 < frenetCurvature c s := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ0
  have hfn : (fun t : ℝ ↦ canalSurface c κ (p + t • EuclideanSpace.single 0 1)) =
      fun t : ℝ ↦ midpointCurve c (s + t) +
        (2 * κ)⁻¹ • (-Real.cos θ • principalNormal c (s + t) +
          Real.sin θ • characteristicTangent c κ (s + t)) := by
    funext t
    have h0 : (p + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = s + t := by
      simp [s, EuclideanSpace.single]
    have h1 : (p + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = θ := by
      simp [θ, EuclideanSpace.single]
    rw [canalSurface_def, h0, h1]
  rw [hfn]
  have hm_diff : DifferentiableAt ℝ (midpointCurve c) s :=
    (hasDerivAt_midpointCurve (hc.of_le (by norm_num)) hκpos hκ).differentiableAt
  have hN_diff : DifferentiableAt ℝ (principalNormal c) s :=
    (hasDerivAt_principalNormal (hc.of_le (by norm_num)) hreg hacc).differentiableAt
  have hW_diff : DifferentiableAt ℝ (characteristicTangent c κ) s :=
    (contDiffAt_characteristicTangent (n := 1) hc hκpos hreg hacc).differentiableAt one_ne_zero
  have hm1 := hasDerivAt_shift_add hm_diff
  have hN1 := (hasDerivAt_shift_add hN_diff).fun_const_smul (-Real.cos θ)
  have hW1 := (hasDerivAt_shift_add hW_diff).fun_const_smul (Real.sin θ)
  exact (hm1.fun_add ((hN1.fun_add hW1).fun_const_smul (2 * κ)⁻¹)).deriv

/-- **Envelope tangency condition**: both coordinate tangents $\partial_0 \Sigma_{c,\kappa}(p)$ and
$\partial_1 \Sigma_{c,\kappa}(p)$ are orthogonal to the radial vector
$\Sigma_{c,\kappa}(p) - m(s)$, proving that `canalSurface c κ` envelops the sphere family
$\{S(m(s), (2 \kappa)^{-1})\}_{s \in \mathbb{R}}$ with common tangent planes everywhere. -/
theorem inner_paramTangent_canalSurface_sub_midpointCurve
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {κ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hc : ContDiffAt ℝ 4 c (p.ofLp 0)) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds (p.ofLp 0)] fun _ ↦ κ) (i : Fin 2) :
    ⟪paramTangent (canalSurface c κ) p i,
      canalSurface c κ p - midpointCurve c (p.ofLp 0)⟫ = 0 := by
  let s := p.ofLp 0
  let θ := p.ofLp 1
  have hc3 : ContDiffAt ℝ 3 c s := hc.of_le (by norm_num)
  have hκ0 : 0 < frenetCurvature c s := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ0
  let U : ℝ → ℝ³ := fun u ↦
    (-Real.cos θ) • principalNormal c u + Real.sin θ • characteristicTangent c κ u
  have hsub : canalSurface c κ p - midpointCurve c s = (2 * κ)⁻¹ • U s := by
    rw [canalSurface_def, add_sub_cancel_left]
  rw [hsub]
  fin_cases i
  · change ⟪paramTangent (canalSurface c κ) p 0, (2 * κ)⁻¹ • U s⟫ = 0
    rw [paramTangent_canalSurface_zero hc hκpos hκ]
    have hU_has : HasDerivAt U
        ((-Real.cos θ) • deriv (principalNormal c) s +
          Real.sin θ • deriv (characteristicTangent c κ) s) s := by
      have hN_d := (hasDerivAt_principalNormal hc3 hreg hacc).differentiableAt.hasDerivAt
      have hW_d := ((contDiffAt_characteristicTangent (n := 1) hc hκpos hreg hacc).differentiableAt
        one_ne_zero).hasDerivAt
      exact (hN_d.fun_const_smul (-Real.cos θ)).fun_add (hW_d.fun_const_smul (Real.sin θ))
    have hU_unit : (fun u ↦ ⟪U u, U u⟫) =ᶠ[nhds s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hκ] with u hu
      obtain ⟨hreg_u, hacc_u⟩ := frenetCurvature_pos_iff.mp (hu ▸ hκpos)
      rw [real_inner_self_eq_norm_sq,
        norm_sin_cos_combination (norm_principalNormal hacc_u)
          (norm_characteristicTangent hκpos hreg_u hacc_u)
          (inner_principalNormal_characteristicTangent c κ u)
          (-Real.cos θ) (Real.sin θ) (by linear_combination Real.sin_sq_add_cos_sq θ),
        one_pow]
    have hU_orth : ⟪(-Real.cos θ) • deriv (principalNormal c) s +
        Real.sin θ • deriv (characteristicTangent c κ) s, U s⟫ = 0 := by
      have hin := (hU_has.inner ℝ hU_has).unique
        ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hU_unit)
      have hsym := real_inner_comm (U s)
        ((-Real.cos θ) • deriv (principalNormal c) s +
          Real.sin θ • deriv (characteristicTangent c κ) s)
      linarith
    have hm_orth : ⟪deriv (midpointCurve c) s, U s⟫ = 0 := by
      dsimp [U]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_deriv_midpointCurve_principalNormal hc3 hκpos hκ,
        inner_deriv_midpointCurve_characteristicTangent hc3 hκpos hκ]
      ring
    change ⟪deriv (midpointCurve c) s +
        (2 * κ)⁻¹ • ((-Real.cos θ) • deriv (principalNormal c) s +
          Real.sin θ • deriv (characteristicTangent c κ) s), (2 * κ)⁻¹ • U s⟫ = 0
    rw [real_inner_smul_right, inner_add_left, real_inner_smul_left, hm_orth, hU_orth]
    ring
  · change ⟪paramTangent (canalSurface c κ) p 1, (2 * κ)⁻¹ • U s⟫ = 0
    rw [paramTangent_canalSurface_one hc hκpos hκ]
    dsimp [U, s, θ]
    have hNW : ⟪principalNormal c (p.ofLp 0), characteristicTangent c κ (p.ofLp 0)⟫ = 0 :=
      inner_principalNormal_characteristicTangent c κ (p.ofLp 0)
    have hWN : ⟪characteristicTangent c κ (p.ofLp 0), principalNormal c (p.ofLp 0)⟫ = 0 := by
      rw [real_inner_comm, hNW]
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      hNW, hWN, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_principalNormal hacc, norm_characteristicTangent hκpos hreg hacc]
    ring

/-- Along $\theta = 0$, the longitudinal tangent $\partial_0 \Sigma_{c,\kappa}(s, 0)$ equals
$c'(s)$. -/
theorem paramTangent_canalSurface_zero_at_zero
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 4 c s) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) :
    paramTangent (canalSurface c κ) (toLp 2 ![s, 0]) 0 = deriv c s := by
  have hdiff : DifferentiableAt ℝ (canalSurface c κ) (toLp 2 ![s, 0]) :=
    (contDiffAt_canalSurface (n := 1) (p := toLp 2 ![s, 0])
      (by simpa using hc) hκpos (by simpa using hκ)).differentiableAt one_ne_zero
  rw [paramTangent_eq_deriv_line hdiff 0]
  have hev : (fun t : ℝ ↦ canalSurface c κ (toLp 2 ![s, 0] + t • EuclideanSpace.single 0 1))
      =ᶠ[nhds 0] fun t : ℝ ↦ c (s + t) := by
    have hshift : ContinuousAt (fun t : ℝ ↦ s + t) 0 := continuousAt_const.add continuousAt_id
    have hk : ∀ᶠ y : ℝ in nhds (s + 0), frenetCurvature c y = κ := by
      rw [add_zero]
      exact hκ.mono fun _ hy ↦ hy
    have hκ0 : ∀ᶠ t : ℝ in nhds 0, frenetCurvature c (s + t) = κ := hshift.eventually hk
    filter_upwards [hκ0] with t ht
    have hpt : toLp 2 ![s, (0 : ℝ)] + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
        toLp 2 ![s + t, 0] := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hpt, canalSurface_zero ht]
  rw [hev.deriv_eq]
  exact (hasDerivAt_shift_add (hc.differentiableAt (by norm_num))).deriv

/-- Along $\theta = \pi$, the longitudinal tangent $\partial_0 \Sigma_{c,\kappa}(s, \pi)$ equals
$\tilde{c}'(s)$. -/
theorem paramTangent_canalSurface_zero_at_pi
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 4 c s) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) :
    paramTangent (canalSurface c κ) (toLp 2 ![s, Real.pi]) 0 = deriv (curveEvolute c) s := by
  have hdiff : DifferentiableAt ℝ (canalSurface c κ) (toLp 2 ![s, Real.pi]) :=
    (contDiffAt_canalSurface (n := 1) (p := toLp 2 ![s, Real.pi])
      (by simpa using hc) hκpos (by simpa using hκ)).differentiableAt one_ne_zero
  rw [paramTangent_eq_deriv_line hdiff 0]
  have hev : (fun t : ℝ ↦ canalSurface c κ (toLp 2 ![s, Real.pi] +
      t • EuclideanSpace.single 0 1)) =ᶠ[nhds 0] fun t : ℝ ↦ curveEvolute c (s + t) := by
    have hshift : ContinuousAt (fun t : ℝ ↦ s + t) 0 := continuousAt_const.add continuousAt_id
    have hk : ∀ᶠ y : ℝ in nhds (s + 0), frenetCurvature c y = κ := by
      rw [add_zero]
      exact hκ.mono fun _ hy ↦ hy
    have hκ0 : ∀ᶠ t : ℝ in nhds 0, frenetCurvature c (s + t) = κ := hshift.eventually hk
    filter_upwards [hκ0] with t ht
    have hpt : toLp 2 ![s, Real.pi] + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
        toLp 2 ![s + t, Real.pi] := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hpt, canalSurface_pi hκpos ht]
  rw [hev.deriv_eq]
  have hce_d : DifferentiableAt ℝ (curveEvolute c) s :=
    (hasDerivAt_curveEvolute_of_frenetCurvature_eventuallyEq
      (hc.of_le (by norm_num)) hκpos hκ).differentiableAt
  exact (hasDerivAt_shift_add hce_d).deriv

/-- Normal cross product of `canalSurface c κ` along $\theta = 0$:
$(\partial_0 \Sigma \times \partial_1 \Sigma)(s, 0) =
(\|c'(s)\| / (2 \sqrt{\kappa^2 + \tau_c(s)^2})) N_c(s)$. -/
theorem normalCross_canalSurface_zero
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 4 c s) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) :
    normalCross (canalSurface c κ) (toLp 2 ![s, 0]) =
      (‖deriv c s‖ / (2 * √(κ ^ 2 + frenetTorsion c s ^ 2))) • principalNormal c s := by
  have hκ0 : 0 < frenetCurvature c s := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ0
  have hframe := isRightHandedFrame3_frenetFrame hreg hacc
  rw [normalCross_def, ← cross3_def, paramTangent_canalSurface_zero_at_zero hc hκpos hκ,
    paramTangent_canalSurface_one (by simpa using hc) hκpos (by simpa using hκ)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_zero, Real.cos_zero,
    zero_smul, one_smul, zero_add, characteristicTangent_def]
  nth_rw 1 [deriv_eq_norm_smul_curveTangent c s]
  rw [cross3_smul_left, cross3_smul_right, cross3_smul_right, cross3_sub_right,
    cross3_smul_right, cross3_smul_right, cross3_self, smul_zero, zero_sub,
    hframe.cross3_t_b]
  simp only [smul_neg, neg_neg, smul_smul]
  congr 1
  field_simp [hκpos.ne']

/-- Immersion regularity of `canalSurface c κ` along $\theta = 0$ (no nonvanishing assumption on
$\tau_c(s)$ needed). -/
theorem normalCross_canalSurface_zero_ne_zero
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 4 c s) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) :
    normalCross (canalSurface c κ) (toLp 2 ![s, 0]) ≠ 0 := by
  have hκ0 : 0 < frenetCurvature c s := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ0
  rw [normalCross_canalSurface_zero hc hκpos hκ]
  have hpos : 0 < ‖deriv c s‖ / (2 * √(κ ^ 2 + frenetTorsion c s ^ 2)) :=
    div_pos (norm_pos_iff.mpr hreg) (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
  have hN_ne : principalNormal c s ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_principalNormal hacc]; exact one_ne_zero
  exact smul_ne_zero hpos.ne' hN_ne

/-- **Principal-normal orthogonality along $c$** (`autoevolute3.tex`, lines 129–130): along
$\theta = 0$, the unit normal of `canalSurface c κ` equals $N_c(s)$. -/
theorem unitNormal_canalSurface_zero
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 4 c s) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) :
    unitNormal (canalSurface c κ) (toLp 2 ![s, 0]) = principalNormal c s := by
  have hκ0 : 0 < frenetCurvature c s := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ0
  have hpos : 0 < ‖deriv c s‖ / (2 * √(κ ^ 2 + frenetTorsion c s ^ 2)) :=
    div_pos (norm_pos_iff.mpr hreg) (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
  rw [unitNormal_def, normalCross_canalSurface_zero hc hκpos hκ, norm_smul,
    norm_principalNormal hacc, mul_one, Real.norm_of_nonneg hpos.le, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

/-- Normal cross product of `canalSurface c κ` along $\theta = \pi$:
$(\partial_0 \Sigma \times \partial_1 \Sigma)(s, \pi) =
-(\|c'(s)\| \tau_c(s)^2 / (2 \kappa^2 \sqrt{\kappa^2 + \tau_c(s)^2})) N_c(s)$. -/
theorem normalCross_canalSurface_pi
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 4 c s) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) :
    normalCross (canalSurface c κ) (toLp 2 ![s, Real.pi]) =
      -(‖deriv c s‖ * frenetTorsion c s ^ 2 /
        (2 * κ ^ 2 * √(κ ^ 2 + frenetTorsion c s ^ 2))) • principalNormal c s := by
  have hc3 : ContDiffAt ℝ 3 c s := hc.of_le (by norm_num)
  have hκ0 : 0 < frenetCurvature c s := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ0
  have hframe := isRightHandedFrame3_frenetFrame hreg hacc
  rw [normalCross_def, ← cross3_def, paramTangent_canalSurface_zero_at_pi hc hκpos hκ,
    deriv_curveEvolute_of_frenetCurvature_eventuallyEq hc3 hκpos hκ,
    paramTangent_canalSurface_one (by simpa using hc) hκpos (by simpa using hκ)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_pi, Real.cos_pi,
    zero_smul, zero_add, characteristicTangent_def]
  rw [cross3_smul_left, cross3_smul_right, neg_one_smul, cross3_neg_right,
    cross3_smul_right, cross3_sub_right, cross3_smul_right, cross3_smul_right,
    hframe.cross3_b_t, cross3_self, smul_zero, sub_zero]
  simp only [smul_neg, neg_smul, smul_smul]
  congr 1
  field_simp [hκpos.ne']

/-- Immersion regularity of `canalSurface c κ` along $\theta = \pi$ whenever $\tau_c(s) \neq 0$. -/
theorem normalCross_canalSurface_pi_ne_zero
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 4 c s) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) (hτ : frenetTorsion c s ≠ 0) :
    normalCross (canalSurface c κ) (toLp 2 ![s, Real.pi]) ≠ 0 := by
  have hκ0 : 0 < frenetCurvature c s := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ0
  rw [normalCross_canalSurface_pi hc hκpos hκ]
  have hpos : 0 < ‖deriv c s‖ * frenetTorsion c s ^ 2 /
      (2 * κ ^ 2 * √(κ ^ 2 + frenetTorsion c s ^ 2)) :=
    div_pos (mul_pos (norm_pos_iff.mpr hreg) (sq_pos_of_ne_zero hτ))
      (mul_pos (mul_pos two_pos (pow_pos hκpos 2)) (Real.sqrt_pos.mpr (by positivity)))
  have hN_ne : principalNormal c s ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_principalNormal hacc]; exact one_ne_zero
  exact smul_ne_zero (neg_ne_zero.mpr hpos.ne') hN_ne

/-- **Principal-normal orthogonality along $\tilde{c}$** (`autoevolute3.tex`, lines 129–130):
along $\theta = \pi$, the unit normal of `canalSurface c κ` equals
$-N_c(s) = \tilde{N}(s)$. -/
theorem unitNormal_canalSurface_pi
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 4 c s) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) (hτ : frenetTorsion c s ≠ 0) :
    unitNormal (canalSurface c κ) (toLp 2 ![s, Real.pi]) =
      principalNormal (curveEvolute c) s ∧
      unitNormal (canalSurface c κ) (toLp 2 ![s, Real.pi]) = -principalNormal c s := by
  have hκ0 : 0 < frenetCurvature c s := hκ.self_of_nhds ▸ hκpos
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ0
  have hpos : 0 < ‖deriv c s‖ * frenetTorsion c s ^ 2 /
      (2 * κ ^ 2 * √(κ ^ 2 + frenetTorsion c s ^ 2)) :=
    div_pos (mul_pos (norm_pos_iff.mpr hreg) (sq_pos_of_ne_zero hτ))
      (mul_pos (mul_pos two_pos (pow_pos hκpos 2)) (Real.sqrt_pos.mpr (by positivity)))
  have hu : unitNormal (canalSurface c κ) (toLp 2 ![s, Real.pi]) = -principalNormal c s := by
    rw [unitNormal_def, normalCross_canalSurface_pi hc hκpos hκ, norm_smul,
      norm_principalNormal hacc, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hpos.le, smul_smul, mul_neg, inv_mul_cancel₀ hpos.ne', neg_one_smul]
  exact ⟨hu.trans (principalNormal_curveEvolute hc hκpos hκ hτ).symm, hu⟩

/-- Intrinsic covariant acceleration components
$\ddot{\gamma}^k(t) + \sum_{i, j} \Gamma^k_{ij}(\gamma(t)) \dot{\gamma}^i(t) \dot{\gamma}^j(t)$
of a parameter curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ on a parametric surface
$\sigma : \mathbb{R}^2 \to \mathbb{R}^3$. -/
def covariantAccel (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) (k : Fin 2) : ℝ :=
  (deriv (deriv γ) t).ofLp k +
    ∑ i : Fin 2, ∑ j : Fin 2,
      christoffelSecond σ (γ t) k i j * (deriv γ t).ofLp i * (deriv γ t).ofLp j

/-- Definitional unfolding of `covariantAccel`. -/
lemma covariantAccel_def (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) (k : Fin 2) :
    covariantAccel σ γ t k =
      (deriv (deriv γ) t).ofLp k +
        ∑ i : Fin 2, ∑ j : Fin 2,
          christoffelSecond σ (γ t) k i j * (deriv γ t).ofLp i * (deriv γ t).ofLp j := by
  rfl

/-- **Gauss acceleration decomposition along a surface curve**: for a $C^2$ parameter curve
$\gamma : \mathbb{R} \to \mathbb{R}^2$ at a $C^2$ regular point $\gamma(t)$ of $\sigma$,
$(\sigma \circ \gamma)''(t) = \sum_k \mathrm{covariantAccel}\,\sigma\,\gamma\,t\,k \cdot
\partial_k \sigma(\gamma(t)) + (\sum_{i,j} \mathrm{II}_{ij}(\gamma(t)) \dot{\gamma}^i(t)
\dot{\gamma}^j(t)) N_\sigma(\gamma(t))$. -/
theorem deriv_deriv_comp_surface_eq_covariantAccel_add_normal
    {σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (γ t)) (hγ : ContDiffAt ℝ 2 γ t)
    (hnc : normalCross σ (γ t) ≠ 0) :
    deriv (deriv (fun u ↦ σ (γ u))) t =
      (∑ k : Fin 2, covariantAccel σ γ t k • paramTangent σ (γ t) k) +
        (∑ i : Fin 2, ∑ j : Fin 2,
          secondFundFormMat σ (γ t) i j * (deriv γ t).ofLp i * (deriv γ t).ofLp j) •
          unitNormal σ (γ t) := by
  have hd1_ev : deriv (fun u ↦ σ (γ u)) =ᶠ[nhds t]
      fun u ↦ ∑ j : Fin 2, (deriv γ u).ofLp j • paramTangent σ (γ u) j := by
    have hcont : ContinuousAt γ t := hγ.continuousAt
    filter_upwards [hcont.eventually (hσ.eventually (by simp)),
      hγ.eventually (by simp)] with u huσ huγ
    have hcomp : HasDerivAt (fun r ↦ σ (γ r)) (fderiv ℝ σ (γ u) (deriv γ u)) u :=
      (huσ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u
        (huγ.differentiableAt (by norm_num)).hasDerivAt
    rw [hcomp.deriv, fderiv_eq_sum_paramTangent]
  let shift : ℝ → ℝ² := fun r ↦ γ (t + r)
  have hshift0 : shift 0 = γ t := by simp [shift]
  have hshift_deriv : HasDerivAt shift (deriv γ t) 0 :=
    hasDerivAt_shift_add (hγ.differentiableAt (by norm_num))
  have hT_deriv : ∀ j : Fin 2, HasDerivAt (fun u ↦ paramTangent σ (γ u) j)
      (∑ i : Fin 2, (deriv γ t).ofLp i • paramSecondDeriv σ (γ t) i j) t := fun j ↦ by
    have h0 := hasDerivAt_paramTangent_comp hshift0 hshift_deriv hσ j
    have h1 : HasDerivAt (fun r ↦ paramTangent σ (γ (t + r)) j)
        (∑ l : Fin 2, (deriv γ t).ofLp l • paramSecondDeriv σ (γ t) l j) 0 := by
      simpa [shift] using h0
    have h2 := hasDerivAt_shift_sub_self t h1
    simpa [add_sub_cancel] using h2
  have hdγ_diff : DifferentiableAt ℝ (deriv γ) t :=
    (hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdγ_coord : ∀ j : Fin 2,
      HasDerivAt (fun u ↦ (deriv γ u).ofLp j) ((deriv (deriv γ) t).ofLp j) t := fun j ↦ by
    let Pj : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j
    have hc : HasDerivAt (fun u ↦ Pj (deriv γ u)) (Pj (deriv (deriv γ) t)) t :=
      Pj.hasFDerivAt.comp_hasDerivAt t hdγ_diff.hasDerivAt
    simpa [Pj] using hc
  have hsum_has : HasDerivAt
      (fun u ↦ ∑ j : Fin 2, (deriv γ u).ofLp j • paramTangent σ (γ u) j)
      (∑ j : Fin 2, (((deriv (deriv γ) t).ofLp j) • paramTangent σ (γ t) j +
        (deriv γ t).ofLp j •
          ∑ i : Fin 2, (deriv γ t).ofLp i • paramSecondDeriv σ (γ t) i j)) t := by
    rw [show (fun u ↦ ∑ j : Fin 2, (deriv γ u).ofLp j • paramTangent σ (γ u) j) =
        fun u ↦ (deriv γ u).ofLp 0 • paramTangent σ (γ u) 0 +
          (deriv γ u).ofLp 1 • paramTangent σ (γ u) 1 from
        funext fun u ↦ Fin.sum_univ_two _]
    rw [Fin.sum_univ_two]
    have h0 := ((hdγ_coord 0).fun_smul (hT_deriv 0)).congr_deriv (add_comm _ _)
    have h1 := ((hdγ_coord 1).fun_smul (hT_deriv 1)).congr_deriv (add_comm _ _)
    exact h0.fun_add h1
  rw [(hsum_has.congr_of_eventuallyEq hd1_ev).deriv]
  have h2_eq : ∀ i j : Fin 2, paramSecondDeriv σ (γ t) i j =
      (∑ k : Fin 2, christoffelSecond σ (γ t) k i j • paramTangent σ (γ t) k) +
        secondFundFormMat σ (γ t) i j • unitNormal σ (γ t) :=
    fun i j ↦ paramSecondDeriv_eq_sum_christoffel_add_secondFundForm hnc i j
  simp only [h2_eq, covariantAccel_def, Fin.sum_univ_two, smul_add, smul_smul, add_smul]
  module

/-- **Extrinsic-to-intrinsic geodesic criterion on a parametric surface**: at a $C^2$ regular point
$\gamma(t)$, the intrinsic covariant acceleration vanishes for all $k \in \{0, 1\}$ if and only if
the ambient acceleration $(\sigma \circ \gamma)''(t)$ is orthogonal to both coordinate tangents
$\partial_0 \sigma(\gamma(t))$ and $\partial_1 \sigma(\gamma(t))$. -/
theorem covariantAccel_eq_zero_iff_inner_paramTangent_eq_zero
    {σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (γ t)) (hγ : ContDiffAt ℝ 2 γ t)
    (hnc : normalCross σ (γ t) ≠ 0) :
    (∀ k : Fin 2, covariantAccel σ γ t k = 0) ↔
      ∀ m : Fin 2, ⟪deriv (deriv (fun u ↦ σ (γ u))) t, paramTangent σ (γ t) m⟫ = 0 := by
  rw [deriv_deriv_comp_surface_eq_covariantAccel_add_normal hσ hγ hnc]
  refine ⟨fun h0 m ↦ ?_, fun horth k ↦ ?_⟩
  · simp [h0, real_inner_smul_left, inner_unitNormal_paramTangent]
  · let Tvec : ℝ³ := ∑ j : Fin 2, covariantAccel σ γ t j • paramTangent σ (γ t) j
    have hTm : ∀ m : Fin 2, ⟪Tvec, paramTangent σ (γ t) m⟫ = 0 := fun m ↦ by
      have hm := horth m
      rw [inner_add_left, real_inner_smul_left, inner_unitNormal_paramTangent, mul_zero,
        add_zero] at hm
      exact hm
    have hTT : ⟪Tvec, Tvec⟫ = 0 := by
      dsimp [Tvec]
      rw [inner_sum]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [real_inner_smul_right, hTm m, mul_zero]
    have hT0 : Tvec = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((real_inner_self_eq_norm_sq Tvec).symm.trans hTT))
    have hli := (normalCross_ne_zero_iff_linearIndependent σ (γ t)).mp hnc
    exact Fintype.linearIndependent_iff.mp hli (fun j ↦ covariantAccel σ γ t j) hT0 k

/-- **Geodesic property of $c$ on `canalSurface` (intrinsic Christoffel form,
`autoevolute3.tex` lines 123–131)**: for a $C^5$ unit-speed space curve $c$ with constant positive
curvature $\kappa > 0$ near $s$, the coordinate curve $u \mapsto (u, 0)$ (whose image on
`canalSurface c κ` is $c$) has vanishing intrinsic covariant acceleration
$\ddot{u}^k + \sum_{i,j} \Gamma^k_{ij} \dot{u}^i \dot{u}^j = 0$. -/
theorem covariantAccel_canalSurface_curve_zero
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 5 c s) (hunit : ∀ᶠ u in nhds s, ‖deriv c u‖ = 1)
    (hκpos : 0 < κ) (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) (k : Fin 2) :
    covariantAccel (canalSurface c κ) (fun u ↦ toLp 2 ![u, 0]) s k = 0 := by
  let γ : ℝ → ℝ² := fun u ↦ toLp 2 ![u, 0]
  have hc4 : ContDiffAt ℝ 4 c s := hc.of_le (by norm_num)
  have hc2 : ContDiffAt ℝ 2 c s := hc.of_le (by norm_num)
  have hσ2 : ContDiffAt ℝ 2 (canalSurface c κ) (γ s) :=
    contDiffAt_canalSurface (n := 2) (by simpa [γ] using hc) hκpos (by simpa [γ] using hκ)
  have hγ2 : ContDiffAt ℝ 2 γ s := by
    refine contDiffAt_euclidean.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiffAt_id
    · exact contDiffAt_const
  have hnc : normalCross (canalSurface c κ) (γ s) ≠ 0 :=
    normalCross_canalSurface_zero_ne_zero hc4 hκpos hκ
  refine (covariantAccel_eq_zero_iff_inner_paramTangent_eq_zero hσ2 hγ2 hnc).mpr (fun m ↦ ?_) k
  have hev_c : (fun u ↦ canalSurface c κ (γ u)) =ᶠ[nhds s] c :=
    hκ.mono fun u hu ↦ canalSurface_zero hu
  have hev_d1 : deriv (fun u ↦ canalSurface c κ (γ u)) =ᶠ[nhds s] deriv c :=
    hev_c.eventually_nhds.mono fun _ h ↦ Filter.EventuallyEq.deriv_eq h
  have hdd_eq : deriv (deriv (fun u ↦ canalSurface c κ (γ u))) s = deriv (deriv c) s :=
    hev_d1.deriv_eq
  have hacc_c : deriv (deriv c) s = κ • unitNormal (canalSurface c κ) (γ s) := by
    have hnorm_dd : ‖deriv (deriv c) s‖ = κ := by
      rw [← frenetCurvature_of_unitSpeed hc2 hunit, hκ.self_of_nhds]
    have hN_def : principalNormal c s = κ⁻¹ • deriv (deriv c) s := by
      rw [principalNormal_def, curveNormalAccel_of_unitSpeed hc2 hunit, hnorm_dd]
    rw [unitNormal_canalSurface_zero hc4 hκpos hκ, hN_def, smul_smul,
      mul_inv_cancel₀ hκpos.ne', one_smul]
  rw [hdd_eq, hacc_c, real_inner_smul_left, inner_unitNormal_paramTangent, mul_zero]

/-- **Extrinsic geodesic property of $c$ on `canalSurface`**: for a unit-speed constant-curvature
curve $c$, its acceleration $c''(s) = \kappa N_c(s)$ is parallel to `unitNormal (canalSurface c κ)`
at $(s, 0)$ and orthogonal to every tangent vector of `canalSurface c κ`. -/
theorem inner_deriv_deriv_curve_paramTangent_canalSurface_zero
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 4 c s) (hunit : ∀ᶠ u in nhds s, ‖deriv c u‖ = 1)
    (hκpos : 0 < κ) (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) (m : Fin 2) :
    ⟪deriv (deriv c) s, paramTangent (canalSurface c κ) (toLp 2 ![s, 0]) m⟫ = 0 := by
  have hc2 : ContDiffAt ℝ 2 c s := hc.of_le (by norm_num)
  have hnorm_dd : ‖deriv (deriv c) s‖ = κ := by
    rw [← frenetCurvature_of_unitSpeed hc2 hunit, hκ.self_of_nhds]
  have hdd : deriv (deriv c) s = κ • unitNormal (canalSurface c κ) (toLp 2 ![s, 0]) := by
    rw [unitNormal_canalSurface_zero hc hκpos hκ, principalNormal_def,
      curveNormalAccel_of_unitSpeed hc2 hunit, hnorm_dd, smul_smul,
      mul_inv_cancel₀ hκpos.ne', one_smul]
  rw [hdd, real_inner_smul_left, inner_unitNormal_paramTangent, mul_zero]

/-- **Pregeodesic / normal-acceleration geodesic property of $\tilde{c}$ on `canalSurface`
(`autoevolute3.tex` lines 123–131)**: at every point where $\tau_c(s) \neq 0$, the normal
acceleration $(\tilde{c}''(s))^\perp$ of `curveEvolute c` is a scalar multiple of
`unitNormal (canalSurface c κ) (s, π)` and is orthogonal to the entire tangent plane of
`canalSurface c κ` at $(s, \pi)$ (vanishing geodesic curvature of $\tilde{c}$ on the canal
surface). -/
theorem inner_curveNormalAccel_curveEvolute_paramTangent_canalSurface
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s κ : ℝ}
    (hc : ContDiffAt ℝ 4 c s) (hκpos : 0 < κ)
    (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ) (hτ : frenetTorsion c s ≠ 0) (m : Fin 2) :
    ⟪curveNormalAccel (curveEvolute c) s,
      paramTangent (canalSurface c κ) (toLp 2 ![s, Real.pi]) m⟫ = 0 := by
  have hu := (unitNormal_canalSurface_pi hc hκpos hκ hτ).2
  rw [curveNormalAccel_curveEvolute hc hκpos hκ hτ, neg_smul, ← smul_neg, ← hu,
    real_inner_smul_left, inner_unitNormal_paramTangent, mul_zero]

/-- **Intrinsic geodesic equation for any unit-speed reparametrization of $\tilde{c}$ on
`canalSurface`**: if $\varphi : \mathbb{R} \to \mathbb{R}$ is a $C^2$ reparametrization with
$\varphi(u_0) = s$ such that $\tilde{c} \circ \varphi$ has unit speed near $u_0$, then the lifted
parameter curve $u \mapsto (\varphi(u), \pi)$ has vanishing intrinsic covariant acceleration
$\mathrm{covariantAccel}\,(\mathrm{canalSurface}\,c\,\kappa)\,(u \mapsto (\varphi(u), \pi))\,u_0\,k
= 0$ for all $k \in \{0, 1\}$. -/
theorem covariantAccel_canalSurface_curveEvolute_reparam_zero
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ} {u₀ s κ : ℝ}
    (hc : ContDiffAt ℝ 5 c s) (hφ : ContDiffAt ℝ 2 φ u₀) (hφ0 : φ u₀ = s)
    (hκpos : 0 < κ) (hκ : frenetCurvature c =ᶠ[nhds s] fun _ ↦ κ)
    (hτ : frenetTorsion c s ≠ 0)
    (hunit_ce : ∀ᶠ u in nhds u₀, ‖deriv (fun r ↦ curveEvolute c (φ r)) u‖ = 1)
    (k : Fin 2) :
    covariantAccel (canalSurface c κ) (fun u ↦ toLp 2 ![φ u, Real.pi]) u₀ k = 0 := by
  let γ : ℝ → ℝ² := fun u ↦ toLp 2 ![φ u, Real.pi]
  have hc4 : ContDiffAt ℝ 4 c s := hc.of_le (by norm_num)
  have hγ0 : γ u₀ = toLp 2 ![s, Real.pi] := by simp [γ, hφ0]
  have hσ2 : ContDiffAt ℝ 2 (canalSurface c κ) (γ u₀) := by
    rw [hγ0]
    exact contDiffAt_canalSurface (n := 2) (by simpa using hc) hκpos (by simpa using hκ)
  have hγ2 : ContDiffAt ℝ 2 γ u₀ := by
    refine contDiffAt_euclidean.mpr fun i ↦ ?_
    fin_cases i
    · exact hφ
    · exact contDiffAt_const
  have hnc : normalCross (canalSurface c κ) (γ u₀) ≠ 0 := by
    rw [hγ0]; exact normalCross_canalSurface_pi_ne_zero hc4 hκpos hκ hτ
  refine (covariantAccel_eq_zero_iff_inner_paramTangent_eq_zero hσ2 hγ2 hnc).mpr (fun m ↦ ?_) k
  have hev_ce : (fun u ↦ canalSurface c κ (γ u)) =ᶠ[nhds u₀] fun u ↦ curveEvolute c (φ u) := by
    have hφ_cont : ContinuousAt φ u₀ := hφ.continuousAt
    have hκ_pull : ∀ᶠ u in nhds u₀, frenetCurvature c (φ u) = κ :=
      hφ_cont.eventually (hφ0 ▸ hκ)
    filter_upwards [hκ_pull] with u hu
    exact canalSurface_pi hκpos hu
  have hev_d1 : deriv (fun u ↦ canalSurface c κ (γ u)) =ᶠ[nhds u₀]
      deriv (fun u ↦ curveEvolute c (φ u)) :=
    hev_ce.eventually_nhds.mono fun _ h ↦ Filter.EventuallyEq.deriv_eq h
  have hdd_eq : deriv (deriv (fun u ↦ canalSurface c κ (γ u))) u₀ =
      deriv (deriv (fun u ↦ curveEvolute c (φ u))) u₀ :=
    hev_d1.deriv_eq
  have hce2 : ContDiffAt ℝ 2 (curveEvolute c) s := contDiffAt_curveEvolute hc4 hκpos hκ
  have hcomp2 : ContDiffAt ℝ 2 (fun u ↦ curveEvolute c (φ u)) u₀ :=
    (hφ0 ▸ hce2).comp u₀ hφ
  rw [hdd_eq, ← curveNormalAccel_of_unitSpeed hcomp2 hunit_ce]
  have hce_d2 : DifferentiableAt ℝ (deriv (curveEvolute c)) (φ u₀) :=
    ((hφ0 ▸ hce2).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hφ_d1 : DifferentiableAt ℝ φ u₀ := hφ.differentiableAt (by norm_num)
  have hφ_d2 : DifferentiableAt ℝ (deriv φ) u₀ :=
    (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1_ev : deriv (fun u ↦ curveEvolute c (φ u)) =ᶠ[nhds u₀]
      fun u ↦ deriv φ u • deriv (curveEvolute c) (φ u) := by
    filter_upwards [hφ.eventually (by simp),
      hφ.continuousAt.eventually ((hφ0 ▸ hce2).eventually (by simp))] with u huφ huce
    have hc1 : HasDerivAt (fun r ↦ curveEvolute c (φ r))
        (deriv φ u • deriv (curveEvolute c) (φ u)) u :=
      (huce.differentiableAt (by norm_num)).hasDerivAt.scomp u
        (huφ.differentiableAt (by norm_num)).hasDerivAt
    exact hc1.deriv
  have hd2_comp : deriv (deriv (fun u ↦ curveEvolute c (φ u))) u₀ =
      deriv (deriv φ) u₀ • deriv (curveEvolute c) s +
        (deriv φ u₀ ^ 2) • deriv (deriv (curveEvolute c)) s := by
    have h1 := hφ_d2.hasDerivAt
    have h2 : HasDerivAt (fun u ↦ deriv (curveEvolute c) (φ u))
        (deriv φ u₀ • deriv (deriv (curveEvolute c)) (φ u₀)) u₀ :=
      hce_d2.hasDerivAt.scomp u₀ hφ_d1.hasDerivAt
    have hprod := (h1.fun_smul h2).congr_of_eventuallyEq hd1_ev
    rw [hprod.deriv, hφ0, add_comm, smul_smul, sq]
  have hce_reg : deriv (curveEvolute c) s ≠ 0 :=
    deriv_curveEvolute_ne_zero (hc4.of_le (by norm_num)) hκpos hκ hτ
  have hdd_ce_split : deriv (deriv (curveEvolute c)) s =
      curveNormalAccel (curveEvolute c) s +
        ((‖deriv (curveEvolute c) s‖ ^ 2)⁻¹ *
          ⟪deriv (deriv (curveEvolute c)) s, deriv (curveEvolute c) s⟫) •
          deriv (curveEvolute c) s := by
    rw [curveNormalAccel_def, smul_smul, sub_add_cancel]
  have hd1_u0 : deriv (fun u ↦ curveEvolute c (φ u)) u₀ =
      deriv φ u₀ • deriv (curveEvolute c) s := by
    have hv := hd1_ev.self_of_nhds
    dsimp only at hv
    rw [hv, hφ0]
  have hφ'_ne : deriv φ u₀ ≠ 0 := by
    intro h0
    have h1 := hunit_ce.self_of_nhds
    rw [hd1_u0, h0, zero_smul, norm_zero] at h1
    norm_num at h1
  have horth_vel : ⟪curveNormalAccel (fun u ↦ curveEvolute c (φ u)) u₀,
      deriv (curveEvolute c) s⟫ = 0 := by
    have h0 := inner_curveNormalAccel_deriv (fun u ↦ curveEvolute c (φ u)) u₀
    rw [hd1_u0, real_inner_smul_right] at h0
    exact (mul_eq_zero.mp h0).resolve_left hφ'_ne
  have hna_eq : curveNormalAccel (fun u ↦ curveEvolute c (φ u)) u₀ =
      (deriv φ u₀ ^ 2) • curveNormalAccel (curveEvolute c) s := by
    let c_tan : ℝ := deriv (deriv φ) u₀ +
      deriv φ u₀ ^ 2 * ((‖deriv (curveEvolute c) s‖ ^ 2)⁻¹ *
        ⟪deriv (deriv (curveEvolute c)) s, deriv (curveEvolute c) s⟫)
    have hexp : curveNormalAccel (fun u ↦ curveEvolute c (φ u)) u₀ =
        (deriv φ u₀ ^ 2) • curveNormalAccel (curveEvolute c) s +
          c_tan • deriv (curveEvolute c) s := by
      rw [curveNormalAccel_of_unitSpeed hcomp2 hunit_ce, hd2_comp, hdd_ce_split,
        smul_add, smul_smul]
      dsimp [c_tan]
      rw [add_smul]
      abel
    have hctan_zero : c_tan = 0 := by
      have hin := horth_vel
      rw [hexp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_curveNormalAccel_deriv, mul_zero, zero_add, real_inner_self_eq_norm_sq] at hin
      exact (mul_eq_zero.mp hin).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hce_reg))
    rw [hexp, hctan_zero, zero_smul, add_zero]
  rw [hna_eq, hγ0, real_inner_smul_left,
    inner_curveNormalAccel_curveEvolute_paramTangent_canalSurface hc4 hκpos hκ hτ m, mul_zero]

end Papers.arxiv_2102_00832
