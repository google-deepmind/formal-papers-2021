module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Confined Klein-Gordon
   oscillator from a (2+1)-dimensional G\"{u}rses to a G\"{u}rses or a pseudo-G\"{u}rses
   space-time backgrounds: Invariance and isospectrality", arXiv:2110.13833 (v2),
   https://arxiv.org/abs/2110.13833, DOI: https://doi.org/10.1140/epjc/s10052-022-10085-7.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2110_13833.KleinGordonOscillator
public import Papers.arxiv_2110_13833.Metrics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space

/-! # PDM Intertwining, `L²` Isospectrality, and Gürses / Pseudo-Gürses Deformations
Formalizes Sections 3–5 (Eqs. 22–48) and Note 2 of `Gurses-PDM.tex` (`arXiv:2110.13833v2`)
under standard Lean axioms: covariant pullback, PDM intertwining, `L²` equivalence,
Gürses-to-Gürses, pseudo-Gürses, and the Eq. (47) counterexample (`erratumPdmSol`, positive
`L²(1, ∞)` solving repaired Eq. (46) and failing literal Eq. (47) on `(1, ∞)`). -/

public section
noncomputable section
open Filter Manifold MeasureTheory TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff Manifold RealInnerProductSpace
namespace Papers.arxiv_2110_13833

/-! ### 1. Covariant (2+1)-D KG-Oscillator Pullback Invariance -/
/-- Pulled-back KG-oscillator 1-form `χ_μ(r) = (0, r̃(r) r̃'(r), 0)` in deformed coordinates. -/
def pulledChi (rt : ℝ → ℝ) (r : ℝ) (μ : Fin 3) : ℝ := if μ = 1 then rt r * deriv rt r else 0
theorem pulledChi_def (rt : ℝ → ℝ) (r : ℝ) (μ : Fin 3) :
    pulledChi rt r μ = if μ = 1 then rt r * deriv rt r else 0 := by dsimp [pulledChi]
@[simp] theorem pulledChi_zero (rt : ℝ → ℝ) (r : ℝ) : pulledChi rt r 0 = 0 := by simp [pulledChi]
@[simp] theorem pulledChi_one (rt : ℝ → ℝ) (r : ℝ) :
    pulledChi rt r 1 = rt r * deriv rt r := by simp [pulledChi_def]
@[simp] theorem pulledChi_two (rt : ℝ → ℝ) (r : ℝ) : pulledChi rt r 2 = 0 := by simp [pulledChi]
/-- Pulled-back volume density `√(-det g̃) = r̃(r) r̃'(r)` in deformed coordinates. -/
def pulledSqrtNegDet (rt : ℝ → ℝ) (r : ℝ) : ℝ := rt r * deriv rt r
theorem pulledSqrtNegDet_def (rt : ℝ → ℝ) (r : ℝ) : pulledSqrtNegDet rt r = rt r * deriv rt r :=
  by dsimp [pulledSqrtNegDet]
/-- **Covariant `(2+1)`-D KG-oscillator pullback invariance**. -/
theorem deformedKgOscillator_pullback_eq (Ω η : ℝ) {rt : ℝ → ℝ} {Ψ₀ : (ℝ × ℝ × ℝ) → ℂ}
    {t r θ : ℝ} (hr : r ≠ 0) (hrt_sm : ContDiffAt ℝ 2 rt r) (hΨ₀ : ContDiffAt ℝ 2 Ψ₀ (t, rt r, θ))
    (hrt_ne : rt r ≠ 0) (hdrt_ne : deriv rt r ≠ 0) :
    let Q_fn : ℝ → ℝ := fun s ↦ (rt s / s) ^ 2; let m_fn : ℝ → ℝ := fun s ↦ (deriv rt s) ^ 2;
    let Ψ : (ℝ × ℝ × ℝ) → ℂ := fun y ↦ Ψ₀ (y.1, rt y.2.1, y.2.2); kgOscillatorOp
      (fun s ↦ deformedGursesInvMatrix Ω (Q_fn s) (m_fn s) s) (pulledSqrtNegDet rt) (pulledChi rt)
      η Ψ (t, r, θ) = kgOscillatorOp (gursesInvMatrix Ω) id gursesChi η Ψ₀ (t, rt r, θ) := by
  intro Q_fn m_fn Ψ; let J := fun (μ : Fin 3) (y : ℝ × ℝ × ℝ) ↦ ((pulledSqrtNegDet rt y.2.1
    : ℝ) : ℂ) * ∑ ν : Fin 3, ((deformedGursesInvMatrix Ω (Q_fn y.2.1) (m_fn y.2.1) y.2.1 μ ν
    : ℝ) : ℂ) * (coordDeriv ν Ψ y - ((η * pulledChi rt y.2.1 ν : ℝ) : ℂ) * Ψ y)
  let Jt := fun (μ : Fin 3) (y : ℝ × ℝ × ℝ) ↦ ((y.2.1 : ℝ) : ℂ) * ∑ ν : Fin 3, ((gursesInvMatrix
    Ω y.2.1 μ ν : ℝ) : ℂ) * (coordDeriv ν Ψ₀ y - ((η * gursesChi y.2.1 ν : ℝ) : ℂ) * Ψ₀ y)
  have hJ02 : (∀ t', J 0 (t', r, θ) = ((deriv rt r : ℝ) : ℂ) * Jt 0 (t', rt r, θ)) ∧
      (∀ θ', J 2 (t, r, θ') = ((deriv rt r : ℝ) : ℂ) * Jt 2 (t, rt r, θ')) := by
    constructor <;> intro _ <;> simp only [J, Jt, Fin.sum_univ_three, pulledSqrtNegDet_def,
      pulledChi_zero, pulledChi_two, deformedGursesInvMatrix_apply, gursesInvMatrix_apply,
      gursesChi_zero, gursesChi_two, coordDeriv_zero, coordDeriv_two, mul_zero, Ψ, Q_fn] <;>
      push_cast <;> field_simp [Complex.ofReal_ne_zero.mpr hr] <;> ring
  let φ : ℝ → ℂ := fun u ↦ Ψ₀ (t, u, θ)
  have hφ : ContDiffAt ℝ 2 φ (rt r) := hΨ₀.comp (rt r) (by fun_prop)
  have hJ1_ev : (fun s ↦ J 1 (t, s, θ)) =ᶠ[𝓝 r] fun s ↦ Jt 1 (t, rt s, θ) := by
    filter_upwards [hrt_sm.eventually (by norm_num), hrt_sm.continuousAt.tendsto.eventually
      (hφ.eventually (by norm_num)), (hrt_sm.derivWithin (m := 1) (by norm_num)
      ).continuousAt.eventually_ne hdrt_ne] with s hs_rt hs_φ hs_ne
    simp only [J, Jt, Fin.sum_univ_three, pulledSqrtNegDet_def, deformedGursesInvMatrix_apply,
      gursesInvMatrix_apply, pulledChi_one, gursesChi_one, m_fn, Ψ, coordDeriv_one]
    rw [show deriv (fun x ↦ Ψ₀ (t, rt x, θ)) s = deriv rt s • deriv φ (rt s) from
      ((hs_φ.differentiableAt two_ne_zero).hasDerivAt.scomp s (hs_rt.differentiableAt
        two_ne_zero).hasDerivAt).deriv, Complex.real_smul]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hs_ne]; ring
  have hJ1_d : coordDeriv 1 (J 1) (t, r, θ) =
      ((deriv rt r : ℝ) : ℂ) * coordDeriv 1 (Jt 1) (t, rt r, θ) := by
    have _ := (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have _ := hφ.differentiableAt two_ne_zero
    have hJt1 (u : ℝ) : Jt 1 (t, u, θ) = (u : ℂ) * (deriv φ u - (η : ℂ) * (u : ℂ) * φ u) := by
      simp [Jt, φ, Fin.sum_univ_three, gursesInvMatrix_apply, mul_assoc]
    rw [coordDeriv_one, hJ1_ev.deriv_eq, coordDeriv_one]; simp_rw [hJt1]
    simpa only [Function.comp_def, Complex.real_smul] using ((by fun_prop : DifferentiableAt ℝ
      (fun u : ℝ ↦ (u : ℂ) * (deriv φ u - (η : ℂ) * (u : ℂ) * φ u)) (rt r)).hasDerivAt.scomp
        r (hrt_sm.differentiableAt two_ne_zero).hasDerivAt).deriv
  rw [kgOscillatorOp_def, kgOscillatorOp_def]; change ((pulledSqrtNegDet rt r : ℝ) : ℂ)⁻¹ *
    ∑ μ : Fin 3, (coordDeriv μ (J μ) (t, r, θ) + ((η * pulledChi rt r μ : ℝ) : ℂ) *
    J μ (t, r, θ)) = ((rt r : ℝ) : ℂ)⁻¹ * ∑ μ : Fin 3, (coordDeriv μ (Jt μ) (t, rt r, θ) +
    ((η * gursesChi (rt r) μ : ℝ) : ℂ) * Jt μ (t, rt r, θ))
  rw [Fin.sum_univ_three, Fin.sum_univ_three, coordDeriv_zero, funext hJ02.1,
    deriv_const_mul_field, ← coordDeriv_zero, coordDeriv_two, funext hJ02.2,
    deriv_const_mul_field, ← coordDeriv_two, hJ1_d, hJ02.1 t, hJ1_ev.eq_of_nhds, hJ02.2 θ]
  simp only [pulledSqrtNegDet_def, pulledChi_zero, pulledChi_one, pulledChi_two, gursesChi_zero,
    gursesChi_one, gursesChi_two, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hrt_ne, Complex.ofReal_ne_zero.mpr hdrt_ne]
/-- **Separated Cornell PDE invariance** for deformed Gürses metrics. -/
theorem deformedKgOscillator_cornell_separated_iff (Ω η mass E ℓ A B : ℝ) {rt R : ℝ → ℝ}
    {t r θ : ℝ} (hr : r ≠ 0) (hrt_pos : 0 < rt r) (hdrt_ne : deriv rt r ≠ 0)
    (hrt_sm : ContDiffAt ℝ 2 rt r) (hR : ContDiffAt ℝ 2 R (rt r)) :
    let Q_fn : ℝ → ℝ := fun s ↦ (rt s / s) ^ 2; let m_fn : ℝ → ℝ := fun s ↦ (deriv rt s) ^ 2;
    let Ψ : (ℝ × ℝ × ℝ) → ℂ := fun y ↦ separatedWavefun E ℓ (fun u ↦ (R u : ℂ))
      (y.1, rt y.2.1, y.2.2); kgOscillatorOp (fun s ↦ deformedGursesInvMatrix Ω (Q_fn s)
      (m_fn s) s) (pulledSqrtNegDet rt) (pulledChi rt) η Ψ (t, r, θ) - ((mass + cornellPotential
      A B (rt r) : ℝ) : ℂ) ^ 2 * Ψ (t, r, θ) = 0 ↔ cornellRadialOp (cornellTildeLambda E Ω ℓ η
      mass A B) (cornellBetaSq Ω E η A) (cornellTildeEllSq ℓ B) mass A B R (rt r) = 0 := by
  intro Q_fn m_fn Ψ; rw [deformedKgOscillator_pullback_eq Ω η hr hrt_sm
    (contDiffAt_separatedWavefun (R := fun u ↦ (R u : ℂ)) hrt_pos
      (Complex.ofRealCLM.contDiff.contDiffAt.comp (rt r) hR)) hrt_pos.ne' hdrt_ne]
  exact gursesKgOscillator_cornell_separated_iff _ _ _ _ _ _ _ hrt_pos hR

/-! ### 2. Mustafa–Mazharimusavi PDM Operator, Liouville Intertwining, and `L²` Equivalence -/
/-- One-dimensional Mustafa–Mazharimusavi / von Roos position-dependent mass operator. -/
def pdmOperator (m φ : ℝ → ℝ) (r : ℝ) : ℝ := m r ^ (-1 / 4 : ℝ) *
  deriv (fun s ↦ m s ^ (-1 / 2 : ℝ) * deriv (fun u ↦ m u ^ (-1 / 4 : ℝ) * φ u) s) r
theorem pdmOperator_def (m φ : ℝ → ℝ) (r : ℝ) : pdmOperator m φ r = m r ^ (-1 / 4 : ℝ) *
    deriv (fun s ↦ m s ^ (-1 / 2 : ℝ) * deriv (fun u ↦ m u ^ (-1 / 4 : ℝ) * φ u) s) r := by
  dsimp [pdmOperator]
/-- Effective potential `V_eff(r̃)` in the deformed radial PDM Schrödinger equation. -/
def pdmVeff (Ω E η mass A B ℓ rt_val : ℝ) : ℝ := (ℓ ^ 2 + B ^ 2 - 1 / 4) / rt_val ^ 2 +
  (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) * rt_val ^ 2 + 2 * mass * A * rt_val + 2 * mass * B / rt_val
theorem pdmVeff_def (Ω E η mass A B ℓ rt_val : ℝ) : pdmVeff Ω E η mass A B ℓ rt_val =
    (ℓ ^ 2 + B ^ 2 - 1 / 4) / rt_val ^ 2 + (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) * rt_val ^ 2 +
      2 * mass * A * rt_val + 2 * mass * B / rt_val := by dsimp [pdmVeff]
theorem pdmVeff_eq_of_sq (Ω E η mass A B ℓ Q_val r rt_val : ℝ) (hQ : 0 ≤ Q_val)
    (hrt : rt_val = Real.sqrt Q_val * r) : pdmVeff Ω E η mass A B ℓ rt_val =
      (cornellTildeEllSq ℓ B - 1 / 4) / (Q_val * r ^ 2) + cornellBetaSq Ω E η A * Q_val * r ^ 2 +
        2 * mass * A * (Real.sqrt Q_val * r) + 2 * mass * B / (Real.sqrt Q_val * r) := by
  rw [pdmVeff_def, cornellTildeEllSq_def, cornellBetaSq_def, show rt_val ^ 2 = Q_val * r ^ 2 by
    rw [hrt, mul_pow, Real.sq_sqrt hQ], hrt]; ring
/-- Liouville wave-function intertwining map `φ(r) = m(r)^{1/4} R(r̃(r))`. -/
def liouvilleTransform (m rt R : ℝ → ℝ) (r : ℝ) : ℝ := m r ^ (1 / 4 : ℝ) * R (rt r)
theorem liouvilleTransform_def (m rt R : ℝ → ℝ) (r : ℝ) :
    liouvilleTransform m rt R r = m r ^ (1 / 4 : ℝ) * R (rt r) := by dsimp [liouvilleTransform]
private lemma rpow_neg_half_sq_mul {d : ℝ} (hd : d ≠ 0) :
    (d ^ 2) ^ (-1 / 2 : ℝ) * d = if 0 < d then 1 else -1 := by
  rw [← sq_abs d, ← Real.rpow_natCast |d| 2, ← Real.rpow_mul (abs_nonneg d), show (2 : ℕ) * (-1 /
    2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; rcases hd.lt_or_gt with h | h <;> simp
    [abs_of_neg, abs_of_pos, h, h.not_gt, inv_mul_cancel₀ hd]
private lemma rpow_quarter_sq_eq_abs {a d : ℝ} (ha : 0 < a) (hsq : d ^ 2 = a) :
    a ^ (1 / 4 : ℝ) * a ^ (1 / 4 : ℝ) = |d| := by
  rw [← Real.rpow_add ha, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq_eq_abs]
/-- Pure differential intertwining identity for the PDM operator under Liouville transform. -/
theorem pdmOperator_liouvilleTransform_eq {m rt R : ℝ → ℝ} {r : ℝ} (hrt_sm : ContDiffAt ℝ 2 rt r)
    (hR : ContDiffAt ℝ 2 R (rt r)) (hm_pos : 0 < m r) (hm_eq : ∀ᶠ s in 𝓝 r, (deriv rt s) ^ 2 =
    m s) : pdmOperator m (liouvilleTransform m rt R) r = m r ^ (1 / 4 : ℝ) * deriv (deriv R)
      (rt r) := by
  have hdrt_ne : deriv rt r ≠ 0 := fun h ↦ hm_pos.ne' (by simpa [h] using hm_eq.self_of_nhds.symm)
  let sgn : ℝ := if 0 < deriv rt r then 1 else -1
  have hev_sg : ∀ᶠ s in 𝓝 r, (if 0 < deriv rt s then (1 : ℝ) else -1) = sgn ∧ deriv rt s ≠ 0 :=
    let hc := (hrt_sm.derivWithin (m := 1) (by norm_num)).continuousAt
    hdrt_ne.lt_or_gt.elim (fun h ↦ (hc.eventually (Iio_mem_nhds h)).mono fun _ s ↦ ⟨by
      simp [sgn, h.not_gt, s.not_gt], s.ne⟩) fun h ↦ (hc.eventually (Ioi_mem_nhds h)).mono
        fun _ s ↦ ⟨by simp [sgn, h, s], s.ne'⟩
  have hev_in : (fun u ↦ m u ^ (-1 / 4 : ℝ) * liouvilleTransform m rt R u) =ᶠ[𝓝 r] R ∘ rt :=
    (hm_eq.and hev_sg).mono fun u ⟨hsq, hs⟩ ↦ by dsimp; rw [liouvilleTransform_def, ← mul_assoc,
      ← Real.rpow_add (hsq ▸ sq_pos_of_ne_zero hs.2), show (-1 / 4 : ℝ) + 1 / 4 = 0 by norm_num,
      Real.rpow_zero, one_mul]
  have hev_mid : (fun s ↦ m s ^ (-1 / 2 : ℝ) * deriv (fun u ↦ m u ^ (-1 / 4 : ℝ) *
      liouvilleTransform m rt R u) s) =ᶠ[𝓝 r] fun s ↦ sgn * deriv R (rt s) := by
    filter_upwards [hev_in.eventually_nhds, hrt_sm.eventually (by norm_num),
      hrt_sm.continuousAt.tendsto.eventually (hR.eventually (by norm_num)), hm_eq, hev_sg] with
      s heq hrt hR' hsq hsg
    rw [EventuallyEq.deriv_eq heq, ((hR'.differentiableAt two_ne_zero).hasDerivAt.scomp s
      (hrt.differentiableAt two_ne_zero).hasDerivAt).deriv, smul_eq_mul, ← mul_assoc, ← hsq,
      rpow_neg_half_sq_mul hsg.2, hsg.1]
  have hout := ((((hR.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    ).hasDerivAt.scomp r (hrt_sm.differentiableAt two_ne_zero).hasDerivAt).const_mul sgn).deriv
  rw [pdmOperator_def, hev_mid.deriv_eq, show deriv (fun s ↦ sgn * deriv R (rt s)) r = _ from
    hout, show m r ^ (-1 / 4 : ℝ) = m r ^ (1 / 4 : ℝ) * m r ^ (-1 / 2 : ℝ) by
      rw [← Real.rpow_add hm_pos]; norm_num, smul_eq_mul]
  linear_combination (m r ^ (1 / 4 : ℝ) * sgn * deriv (deriv R) (rt r)) * (hm_eq.self_of_nhds ▸
    rpow_neg_half_sq_mul hdrt_ne : m r ^ (-1 / 2 : ℝ) * deriv rt r = sgn) + (m r ^ (1 / 4 : ℝ) *
    deriv (deriv R) (rt r)) * (by dsimp [sgn]; split_ifs <;> norm_num : sgn * sgn = 1)
/-- **Exact PDM–Cornell intertwining identity**. -/
theorem pdmOperator_liouvilleTransform (Ω E η mass A B ℓ lamTilde : ℝ) {m rt R : ℝ → ℝ}
    {r : ℝ} (hrt_sm : ContDiffAt ℝ 2 rt r) (hR : ContDiffAt ℝ 2 R (rt r)) (hm_pos : 0 < m r)
    (hm_eq : ∀ᶠ s in 𝓝 r, (deriv rt s) ^ 2 = m s) : pdmOperator m (liouvilleTransform m rt R) r +
      (lamTilde - pdmVeff Ω E η mass A B ℓ (rt r)) * liouvilleTransform m rt R r =
      m r ^ (1 / 4 : ℝ) * cornellRadialOp lamTilde (cornellBetaSq Ω E η A) (cornellTildeEllSq ℓ B)
        mass A B R (rt r) := by
  rw [pdmOperator_liouvilleTransform_eq hrt_sm hR hm_pos hm_eq, liouvilleTransform_def,
    pdmVeff_def, cornellRadialOp_def, cornellBetaSq_def, cornellTildeEllSq_def]; ring
/-- **Pointwise PDM–Cornell ODE equivalence** under the Liouville transform. -/
theorem pdmOperator_liouvilleTransform_ode_iff (Ω E η mass A B ℓ lamTilde : ℝ) {m rt R : ℝ → ℝ}
    {r : ℝ} (hrt_sm : ContDiffAt ℝ 2 rt r) (hR : ContDiffAt ℝ 2 R (rt r)) (hm_pos : 0 < m r)
    (hm_eq : ∀ᶠ s in 𝓝 r, (deriv rt s) ^ 2 = m s) : pdmOperator m (liouvilleTransform m rt R) r +
      (lamTilde - pdmVeff Ω E η mass A B ℓ (rt r)) * liouvilleTransform m rt R r = 0 ↔
      cornellRadialOp lamTilde (cornellBetaSq Ω E η A) (cornellTildeEllSq ℓ B) mass A B R (rt r)
      = 0 := by
  rw [pdmOperator_liouvilleTransform Ω E η mass A B ℓ lamTilde hrt_sm hR hm_pos hm_eq]
  exact mul_eq_zero_iff_left (Real.rpow_pos_of_pos hm_pos _).ne'
/-- Radial wave-function connection `R(r̃) / √r̃ = m(r)^{-1/4} φ(r) / √(√Q(r) r)`. -/
theorem wavefun_connection_eq {m Q rt R : ℝ → ℝ} {r : ℝ} (hm_pos : 0 < m r)
    (hrt_eq : rt r = Real.sqrt (Q r) * r) : R (rt r) / Real.sqrt (rt r) = m r ^ (-1 / 4 : ℝ) *
      liouvilleTransform m rt R r / Real.sqrt (Real.sqrt (Q r) * r) := by
  rw [liouvilleTransform_def, ← mul_assoc, ← Real.rpow_add hm_pos,
    show (-1 / 4 : ℝ) + 1 / 4 = 0 by norm_num, Real.rpow_zero, one_mul, hrt_eq]
private lemma liouvilleTransform_mul_eq {m rt R₁ R₂ : ℝ → ℝ} {r : ℝ} (hm : 0 < m r)
    (heq : (deriv rt r) ^ 2 = m r) : liouvilleTransform m rt R₁ r * liouvilleTransform m rt R₂ r =
      |deriv rt r| * (R₁ (rt r) * R₂ (rt r)) := by
  rw [liouvilleTransform_def, liouvilleTransform_def]
  linear_combination (R₁ (rt r) * R₂ (rt r)) * rpow_quarter_sq_eq_abs hm heq
/-- `L²` integrability equivalence under the Liouville change of variables. -/
theorem integrableOn_liouvilleTransform_mul_iff {I J : Set ℝ} {rt m R₁ R₂ : ℝ → ℝ}
    (hI : MeasurableSet I) (hrt_diff : ∀ r ∈ I, DifferentiableAt ℝ rt r)
    (hrt_inj : Set.InjOn rt I) (hrt_im : rt '' I = J) (hm_eq : ∀ r ∈ I, (deriv rt r) ^ 2 = m r)
    (hm_pos : ∀ r ∈ I, 0 < m r) : IntegrableOn (fun r ↦ liouvilleTransform m rt R₁ r *
      liouvilleTransform m rt R₂ r) I ↔ IntegrableOn (fun s ↦ R₁ s * R₂ s) J := by
  rw [← hrt_im, integrableOn_image_iff_integrableOn_abs_deriv_smul hI (fun r hr ↦
    (hrt_diff r hr).hasDerivAt.hasDerivWithinAt) hrt_inj _]; exact integrableOn_congr_fun
    (fun r hr ↦ by rw [smul_eq_mul, liouvilleTransform_mul_eq (hm_pos r hr) (hm_eq r hr)]) hI
/-- `L²` inner-product preservation under the Liouville change of variables. -/
theorem integral_liouvilleTransform_mul {I J : Set ℝ} {rt m R₁ R₂ : ℝ → ℝ} (hI : MeasurableSet I)
    (hrt_diff : ∀ r ∈ I, DifferentiableAt ℝ rt r) (hrt_inj : Set.InjOn rt I)
    (hrt_im : rt '' I = J) (hm_eq : ∀ r ∈ I, (deriv rt r) ^ 2 = m r) (hm_pos : ∀ r ∈ I, 0 < m r) :
    ∫ r in I, liouvilleTransform m rt R₁ r * liouvilleTransform m rt R₂ r =
      ∫ s in J, R₁ s * R₂ s := by
  rw [← hrt_im, integral_image_eq_integral_abs_deriv_smul hI (fun r hr ↦
    (hrt_diff r hr).hasDerivAt.hasDerivWithinAt) hrt_inj _]; exact setIntegral_congr_fun hI
    fun r hr ↦ by rw [smul_eq_mul, liouvilleTransform_mul_eq (hm_pos r hr) (hm_eq r hr)]
private lemma inj_im_of_inv {I J : Set ℝ} {rt rtInv : ℝ → ℝ}
    (hfwd : ∀ r ∈ I, rt r ∈ J ∧ rtInv (rt r) = r)
    (hbwd : ∀ s ∈ J, rtInv s ∈ I ∧ rt (rtInv s) = s) : Set.InjOn rt I ∧ rt '' I = J :=
  ⟨fun _ h₁ _ h₂ h ↦ by rw [← (hfwd _ h₁).2, h, (hfwd _ h₂).2], Set.ext fun s ↦
    ⟨fun ⟨r, hr, e⟩ ↦ e ▸ (hfwd r hr).1, fun hs ↦ ⟨_, (hbwd s hs).1, (hbwd s hs).2⟩⟩⟩
/-- **Unitary `L²` equivalence** induced by the Liouville transform on `L²(J) ≃ₗᵢ L²(I)`. -/
def pdmLiouvilleIsometry {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) (rt rtInv m : ℝ → ℝ)
    (hrt_diff : ∀ r ∈ I, DifferentiableAt ℝ rt r) (hrtInv_cont : ContinuousOn rtInv J)
    (hfwd : ∀ r ∈ I, rt r ∈ J ∧ rtInv (rt r) = r)
    (hbwd : ∀ s ∈ J, rtInv s ∈ I ∧ rt (rtInv s) = s) (hm_eq : ∀ r ∈ I, (deriv rt r) ^ 2 = m r)
    (hm_pos : ∀ r ∈ I, 0 < m r) : Lp ℝ 2 (volume.restrict J) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict I) :=
  let ⟨hrt_inj, hrt_im⟩ := inj_im_of_inv hfwd hbwd
  have hrtc : ContinuousOn rt I := fun r hr ↦ (hrt_diff r hr).continuousAt.continuousWithinAt
  have hcomp {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict J] g) :
      (fun r ↦ f (rt r)) =ᵐ[volume.restrict I] fun r ↦ g (rt r) := by
    obtain ⟨S, hNS, hSm, hS0⟩ := exists_measurable_superset_of_null
      (by rwa [EventuallyEq, ae_iff, Measure.restrict_apply' hJ.measurableSet] at hfg)
    have hl := lintegral_image_eq_lintegral_abs_deriv_mul hI.measurableSet (fun r hr ↦
      (hrt_diff r hr).hasDerivAt.hasDerivWithinAt) hrt_inj (S.indicator fun _ ↦ 1)
    rw [hrt_im, lintegral_indicator hSm, setLIntegral_measure_zero S _ (Measure.restrict_apply
      hSm ▸ measure_mono_null Set.inter_subset_left hS0)] at hl
    filter_upwards [(lintegral_eq_zero_iff' ((continuous_abs.measurable.comp
      (measurable_deriv rt)).ennreal_ofReal.aemeasurable.mul ((measurable_const.indicator
        hSm).comp_aemeasurable (hrtc.aemeasurable hI.measurableSet)))).mp hl.symm,
      ae_restrict_mem hI.measurableSet] with r hr0 hrI
    by_contra hne; suffices deriv rt r = 0 from
      (hm_pos r hrI).ne' (by simpa [this] using (hm_eq r hrI).symm)
    simpa [Set.indicator_of_mem (hNS ⟨hne, (hfwd r hrI).1⟩)] using hr0
  have hinv {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict I] g) :
      (fun s ↦ f (rtInv s)) =ᵐ[volume.restrict J] fun s ↦ g (rtInv s) := by
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' hI.measurableSet] at hfg
    have h0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (s := {a | ¬f a = g a} ∩ I) (fun r hr ↦ (hrt_diff r hr.2).differentiableWithinAt) hfg
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' hJ.measurableSet]
    refine measure_mono_null ?_ h0; exact fun s hs ↦ ⟨rtInv s, ⟨hs.1, (hbwd s hs.2).1⟩,
      (hbwd s hs.2).2⟩
  have haesm {K L : Set ℝ} (hK : IsOpen K) {g h : ℝ → ℝ} (hg : AEMeasurable g (volume.restrict K))
      (hgI : ∀ x ∈ K, g x ∈ I) (hh : AEMeasurable h (volume.restrict K)) (p : ℝ) (hhL : ∀ {f₁ f₂ :
      ℝ → ℝ}, f₁ =ᵐ[volume.restrict L] f₂ → (fun x ↦ f₁ (h x)) =ᵐ[volume.restrict K] fun x ↦
      f₂ (h x)) (u : Lp ℝ 2 (volume.restrict L)) : AEStronglyMeasurable (fun x ↦ m (g x) ^ p *
      u (h x)) (volume.restrict K) := (AEMeasurable.mul ((((measurable_deriv rt).pow_const
      2).pow_const p).comp_aemeasurable hg |>.congr (ae_restrict_of_forall_mem hK.measurableSet
      fun x hx ↦ by dsimp; rw [hm_eq _ (hgI x hx)])) (((Lp.memLp
      u).aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp_aemeasurable hh).congr
        (hhL (Lp.memLp u).aestronglyMeasurable.ae_eq_mk.symm))).aestronglyMeasurable
  have hpow_c {x : ℝ} (hx : x ∈ I) (p q : ℝ) {v : ℝ} (hpq : p + q = 0 := by norm_num) : m x ^ p *
      (m x ^ q * v) = v := by rw [← mul_assoc, ← Real.rpow_add (hm_pos x hx), hpq]; simp
  have hmem {K : Set ℝ} (u : Lp ℝ 2 (volume.restrict K)) : IntegrableOn (fun x ↦ u x ^ 2) K :=
    (memLp_two_iff_integrable_sq (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have fwd (R : Lp ℝ 2 (volume.restrict J)) : MemLp (liouvilleTransform m rt R) 2
      (volume.restrict I) := (memLp_two_iff_integrable_sq (haesm hI aemeasurable_id
    (fun _ h ↦ h) (hrtc.aemeasurable hI.measurableSet) (1 / 4) hcomp R)).mpr <| by
    change IntegrableOn (fun x ↦ liouvilleTransform m rt R x ^ 2) I
    simpa only [sq] using (integrableOn_liouvilleTransform_mul_iff hI.measurableSet
      hrt_diff hrt_inj hrt_im hm_eq hm_pos).mpr (by simpa only [sq] using hmem R)
  have bwd (φ : Lp ℝ 2 (volume.restrict I)) :
      MemLp (fun s ↦ m (rtInv s) ^ (-1 / 4 : ℝ) * φ (rtInv s)) 2 (volume.restrict J) := by
    have hm_inv := hrtInv_cont.aemeasurable (μ := volume) hJ.measurableSet
    refine (memLp_two_iff_integrable_sq (haesm hJ hm_inv (fun s hs ↦ (hbwd s hs).1) hm_inv
      (-1 / 4) hinv φ)).mpr ?_; change IntegrableOn (fun s ↦ (m (rtInv s) ^ (-1 / 4 : ℝ) *
      φ (rtInv s)) ^ 2) J; rw [← hrt_im, integrableOn_image_iff_integrableOn_abs_deriv_smul
      hI.measurableSet (fun r hr ↦ (hrt_diff r hr).hasDerivAt.hasDerivWithinAt) hrt_inj]
    exact (hmem φ).congr_fun (fun r hr ↦ by dsimp; rw [(hfwd r hr).2, sq, sq,
      ← rpow_quarter_sq_eq_abs (hm_pos r hr) (hm_eq r hr), mul_mul_mul_comm,
      hpow_c hr (1 / 4) (-1 / 4)]) hI.measurableSet
  { toFun := fun R ↦ (fwd R).toLp _, invFun := fun φ ↦ (bwd φ).toLp _
    map_add' := fun R₁ R₂ ↦ Lp.ext <| by
      filter_upwards [(fwd (R₁ + R₂)).coeFn_toLp, Lp.coeFn_add ((fwd R₁).toLp _) ((fwd R₂).toLp
        _), (fwd R₁).coeFn_toLp, (fwd R₂).coeFn_toLp, hcomp (Lp.coeFn_add R₁ R₂)] with r h1 h2 h3
        h4 h5; simp only [h1, h2, Pi.add_apply, h3, h4, liouvilleTransform_def, h5]; ring
    map_smul' := fun c R ↦ Lp.ext <| by
      filter_upwards [(fwd (c • R)).coeFn_toLp, Lp.coeFn_smul c ((fwd R).toLp _), (fwd
        R).coeFn_toLp, hcomp (Lp.coeFn_smul c R)] with r h1 h2 h3 h4; simp [h1, h2, h3, h4,
        liouvilleTransform_def]; ring
    left_inv := fun R ↦ Lp.ext <| by
      filter_upwards [(bwd ((fwd R).toLp _)).coeFn_toLp, hinv (fwd R).coeFn_toLp, ae_restrict_mem
        hJ.measurableSet] with s h1 h2 hs; rw [h1, h2, liouvilleTransform_def, (hbwd s hs).2]
      exact hpow_c (hbwd s hs).1 _ _
    right_inv := fun φ ↦ Lp.ext <| by
      filter_upwards [(fwd ((bwd φ).toLp _)).coeFn_toLp, hcomp (bwd φ).coeFn_toLp, ae_restrict_mem
        hI.measurableSet] with r h1 h2 hr; rw [h1, liouvilleTransform_def, h2, (hfwd r hr).2]
      exact hpow_c hr _ _
    norm_map' := fun R ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      dsimp; simp_rw [← real_inner_self_eq_norm_sq, L2.inner_def, RCLike.inner_apply]
      simpa using (integral_congr_ae ((fwd R).coeFn_toLp.mono fun _ h ↦ by rw [h])).trans
        (integral_liouvilleTransform_mul hI.measurableSet hrt_diff hrt_inj hrt_im hm_eq hm_pos) }
theorem pdmLiouvilleIsometry_coeFn {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (rt rtInv m : ℝ → ℝ) (hrt_diff : ∀ r ∈ I, DifferentiableAt ℝ rt r)
    (hrtInv_cont : ContinuousOn rtInv J) (hfwd : ∀ r ∈ I, rt r ∈ J ∧ rtInv (rt r) = r)
    (hbwd : ∀ s ∈ J, rtInv s ∈ I ∧ rt (rtInv s) = s) (hm_eq : ∀ r ∈ I, (deriv rt r) ^ 2 = m r)
    (hm_pos : ∀ r ∈ I, 0 < m r) (R : Lp ℝ 2 (volume.restrict J)) :
    (pdmLiouvilleIsometry hI hJ rt rtInv m hrt_diff hrtInv_cont hfwd hbwd hm_eq hm_pos R : ℝ → ℝ)
      =ᵐ[volume.restrict I] liouvilleTransform m rt R :=
  by dsimp [pdmLiouvilleIsometry]; exact MemLp.coeFn_toLp _
private lemma diffeomorph_rad_props {I J : Set ℝ} {hI : IsOpen I} {hJ : IsOpen J}
    (φ : (⟨I, hI⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (⟨J, hJ⟩ : Opens ℝ)) {rt rtInv : ℝ → ℝ}
    (h1 : ∀ r (hr : r ∈ I), (φ ⟨r, hr⟩ : ℝ) = rt r)
    (h2 : ∀ s (hs : s ∈ J), (φ.symm ⟨s, hs⟩ : ℝ) = rtInv s) : ContinuousOn rtInv J ∧
      (∀ r ∈ I, rt r ∈ J ∧ rtInv (rt r) = r) ∧ (∀ s ∈ J, rtInv s ∈ I ∧ rt (rtInv s) = s) :=
  ⟨continuousOn_iff_continuous_domRestrict.mpr ((continuous_subtype_val.comp
    (φ.symm.continuous.comp (continuous_induced_rng.mpr continuous_subtype_val))).congr
      fun s ↦ h2 s.1 s.2), fun r hr ↦ let hp := h1 r hr ▸ (φ ⟨r, hr⟩).2; ⟨hp, by
     rw [← h2 (rt r) hp, ← (Subtype.ext (h1 r hr) : φ ⟨r, hr⟩ = ⟨rt r, hp⟩)]
     exact congrArg Subtype.val (φ.symm_apply_apply ⟨r, hr⟩)⟩,
   fun s hs ↦ let hp := h2 s hs ▸ (φ.symm ⟨s, hs⟩).2; ⟨hp, by
     rw [← h1 (rtInv s) hp, ← (Subtype.ext (h2 s hs) : φ.symm ⟨s, hs⟩ = ⟨rtInv s, hp⟩)]
     exact congrArg Subtype.val (φ.apply_symm_apply ⟨s, hs⟩)⟩⟩
private def pdmLiouvilleIsometryOfDiffeomorph {I J : Set ℝ} {hI : IsOpen I} {hJ : IsOpen J}
    (φ : (⟨I, hI⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (⟨J, hJ⟩ : Opens ℝ)) (rt rtInv m : ℝ → ℝ)
    (hyps : ∀ r ∈ I, DifferentiableAt ℝ rt r ∧ (deriv rt r) ^ 2 = m r ∧ 0 < m r)
    (h1 : ∀ r (hr : r ∈ I), (φ ⟨r, hr⟩ : ℝ) = rt r := by
      intro _ h; exact radialOpenDiffeomorph_apply _ _ _ _ ⟨_, h⟩)
    (h2 : ∀ s (hs : s ∈ J), (φ.symm ⟨s, hs⟩ : ℝ) = rtInv s := by
      intro _ h; exact radialOpenDiffeomorph_symm_apply _ _ _ _ ⟨_, h⟩) :
    Lp ℝ 2 (volume.restrict J) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict I) :=
  let p := diffeomorph_rad_props φ h1 h2; pdmLiouvilleIsometry hI hJ rt rtInv m
    (fun _ h ↦ (hyps _ h).1) p.1 p.2.1 p.2.2 (fun _ h ↦ (hyps _ h).2.1) (fun _ h ↦ (hyps _ h).2.2)
private lemma pdm_l2_pack_of_diffeomorph (I₀ J₀ : Set ℝ) {I J : Set ℝ} {hI : IsOpen I}
    {hJ : IsOpen J} (φ : (⟨I, hI⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (⟨J, hJ⟩ : Opens ℝ))
    (rt rtInv m : ℝ → ℝ) (hyps : ∀ r ∈ I, DifferentiableAt ℝ rt r ∧ (deriv rt r) ^ 2 = m r ∧
      0 < m r) {lhs rhs : (ℝ → ℝ) → ℝ → Prop}
    (hode : ∀ R r, r ∈ I → ContDiffAt ℝ 2 R (rt r) → (lhs R r ↔ rhs R r))
    (hIeq : I₀ = I := by dsimp +zetaDelta; split_ifs <;> first | rfl | contradiction)
    (hJeq : J₀ = J := by dsimp +zetaDelta; split_ifs <;> first | rfl | contradiction)
    (h1 : ∀ r (hr : r ∈ I), (φ ⟨r, hr⟩ : ℝ) = rt r := by
      intro _ h; exact radialOpenDiffeomorph_apply _ _ _ _ ⟨_, h⟩)
    (h2 : ∀ s (hs : s ∈ J), (φ.symm ⟨s, hs⟩ : ℝ) = rtInv s := by
      intro _ h; exact radialOpenDiffeomorph_symm_apply _ _ _ _ ⟨_, h⟩) :
    Nonempty (Lp ℝ 2 (volume.restrict J₀) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict I₀)) ∧ (∀ R₁ R₂ : ℝ → ℝ,
      (IntegrableOn (fun r ↦ liouvilleTransform m rt R₁ r * liouvilleTransform m rt R₂ r) I₀ ↔
        IntegrableOn (fun s ↦ R₁ s * R₂ s) J₀) ∧ ∫ r in I₀, liouvilleTransform m rt R₁ r *
        liouvilleTransform m rt R₂ r = ∫ s in J₀, R₁ s * R₂ s) ∧ (∀ (R : ℝ → ℝ) (r : ℝ), r ∈ I₀ →
      ContDiffAt ℝ 2 R (rt r) → (lhs R r ↔ rhs R r)) := by
  subst I₀ J₀; let p := diffeomorph_rad_props φ h1 h2
  let ⟨hinj, him⟩ := inj_im_of_inv p.2.1 p.2.2
  exact ⟨⟨pdmLiouvilleIsometryOfDiffeomorph φ rt rtInv m hyps h1 h2⟩, fun _ _ ↦
    ⟨integrableOn_liouvilleTransform_mul_iff hI.measurableSet (fun _ h ↦ (hyps _ h).1) hinj him
      (fun _ h ↦ (hyps _ h).2.1) (fun _ h ↦ (hyps _ h).2.2),
     integral_liouvilleTransform_mul hI.measurableSet (fun _ h ↦ (hyps _ h).1) hinj him
       (fun _ h ↦ (hyps _ h).2.1) (fun _ h ↦ (hyps _ h).2.2)⟩, hode⟩
private lemma sq_gt_of_sqrt_lt {c s : ℝ} (hc : 0 ≤ c) (hs : Real.sqrt c < s) : c < s ^ 2 :=
  Real.sq_sqrt hc ▸ (sq_lt_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans_lt hs).le).mpr hs
private lemma sqrt_lt_pos {c r : ℝ} (hr : Real.sqrt c < r) : 0 < r :=
  (Real.sqrt_nonneg _).trans_lt hr

/-! ### 3. Section 4 Gürses-to-Gürses Specialization (Eqs. 42–43) -/
/-- Radial coordinate map `r̃(r) = √(e₀ r² + 3 c₀ / μ)` for Gürses-to-Gürses metrics. -/
def gursesToGursesRtilde (e₀ c₀ μ r : ℝ) : ℝ := Real.sqrt (e₀ * r ^ 2 + 3 * c₀ / μ)
theorem gursesToGursesRtilde_def (e₀ c₀ μ r : ℝ) : gursesToGursesRtilde e₀ c₀ μ r =
    Real.sqrt (e₀ * r ^ 2 + 3 * c₀ / μ) := by dsimp [gursesToGursesRtilde]
/-- Inverse radial coordinate map `r(r̃) = √((r̃² - 3 c₀ / μ) / e₀)`. -/
def gursesToGursesRtildeInv (e₀ c₀ μ s : ℝ) : ℝ := Real.sqrt ((s ^ 2 - 3 * c₀ / μ) / e₀)
theorem gursesToGursesRtildeInv_def (e₀ c₀ μ s : ℝ) : gursesToGursesRtildeInv e₀ c₀ μ s =
    Real.sqrt ((s ^ 2 - 3 * c₀ / μ) / e₀) := by dsimp [gursesToGursesRtildeInv]
theorem gursesToGursesRtilde_eq_sqrt_Q_mul (e₀ c₀ : ℝ) {μ r : ℝ} (hμ : μ ≠ 0) (hr : 0 < r) :
    gursesToGursesRtilde e₀ c₀ μ r = Real.sqrt (gursesToGursesQ e₀ c₀ μ r) * r := by
  rw [gursesToGursesRtilde_def, ← gursesToGursesQ_mul_sq e₀ c₀ hμ hr.ne', mul_comm _ (r ^ 2),
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, mul_comm]
theorem hasDerivAt_gursesToGursesRtilde (e₀ c₀ μ : ℝ) {r : ℝ} (hpos : 0 < e₀ * r ^ 2 + 3 * c₀
    / μ) : HasDerivAt (gursesToGursesRtilde e₀ c₀ μ) (e₀ * r / Real.sqrt (e₀ * r ^ 2 + 3 * c₀ /
    μ)) r := (((((hasDerivAt_pow 2 r).const_mul e₀).add_const _).sqrt
  hpos.ne').congr_of_eventuallyEq (Eventually.of_forall fun s ↦
  (gursesToGursesRtilde_def e₀ c₀ μ s).symm)).congr_deriv (by simp; ring)
theorem deriv_gursesToGursesRtilde_sq {e₀ c₀ μ r : ℝ} (hμ : μ ≠ 0)
    (hpos : 0 < e₀ * r ^ 2 + 3 * c₀ / μ) :
    (deriv (gursesToGursesRtilde e₀ c₀ μ) r) ^ 2 = gursesToGursesM e₀ c₀ μ r := by
  have hden : μ * e₀ * r ^ 2 + 3 * c₀ ≠ 0 := fun h0 ↦ hpos.ne' (by field_simp [hμ]; linarith)
  rw [(hasDerivAt_gursesToGursesRtilde e₀ c₀ μ hpos).deriv, div_pow, mul_pow,
    Real.sq_sqrt hpos.le, gursesToGursesM_def]; field_simp [hμ, hden, hpos.ne']
theorem gursesToGursesM_pos {e₀ c₀ μ r : ℝ} (he₀ : e₀ ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hpos : 0 < e₀ * r ^ 2 + 3 * c₀ / μ) : 0 < gursesToGursesM e₀ c₀ μ r := by
  rw [← deriv_gursesToGursesRtilde_sq hμ hpos, (hasDerivAt_gursesToGursesRtilde _ _ _ hpos).deriv]
  exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero he₀ hr) (Real.sqrt_pos.mpr hpos).ne')
private def gursesToGursesDiffeomorph_of {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {e₀ c₀ μ : ℝ} (he₀ : 0 < e₀) (hI_pos : ∀ r ∈ I, 0 < r ∧ 0 < e₀ * r ^ 2 + 3 * c₀ / μ)
    (hJ_pos : ∀ s ∈ J, 0 < s ∧ 0 < (s ^ 2 - 3 * c₀ / μ) / e₀) (h_fwd : ∀ r ∈ I,
    gursesToGursesRtilde e₀ c₀ μ r ∈ J) (h_bwd : ∀ s ∈ J, gursesToGursesRtildeInv e₀ c₀ μ s ∈ I) :
    (⟨I, hI⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (⟨J, hJ⟩ : Opens ℝ) :=
  radialOpenDiffeomorph hI hJ (gursesToGursesRtilde e₀ c₀ μ) (gursesToGursesRtildeInv e₀ c₀ μ)
    (((contDiffOn_const.mul (contDiffOn_id.pow 2)).add contDiffOn_const).sqrt fun _ h ↦
      (hI_pos _ h).2.ne') ((((contDiffOn_id.pow 2).sub contDiffOn_const).div_const e₀).sqrt
      fun _ h ↦ (hJ_pos _ h).2.ne') (fun r hr ↦ ⟨h_fwd r hr, by
    rw [gursesToGursesRtildeInv_def, gursesToGursesRtilde_def, Real.sq_sqrt (hI_pos r hr).2.le,
      add_sub_cancel_right, mul_div_cancel_left₀ _ he₀.ne', Real.sqrt_sq (hI_pos r hr).1.le]⟩)
    (fun s hs ↦ ⟨h_bwd s hs, by
      rw [gursesToGursesRtilde_def, gursesToGursesRtildeInv_def, Real.sq_sqrt (hJ_pos s hs).2.le,
        mul_div_cancel₀ _ he₀.ne', sub_add_cancel, Real.sqrt_sq (hJ_pos s hs).1.le]⟩)
private lemma gursesPos_hyps {e₀ c₀ μ r : ℝ} (he₀ : 0 < e₀) (hc : 0 ≤ 3 * c₀ / μ) (hr : 0 < r) :
    0 < r ∧ 0 < e₀ * r ^ 2 + 3 * c₀ / μ := ⟨hr, add_pos_of_pos_of_nonneg (by positivity) hc⟩
private lemma gursesNeg_hyps {e₀ c₀ μ r : ℝ} (he₀ : 0 < e₀) (hc : 3 * c₀ / μ < 0)
    (hr : Real.sqrt (-3 * c₀ / (μ * e₀)) < r) : 0 < r ∧ 0 < e₀ * r ^ 2 + 3 * c₀ / μ :=
  ⟨sqrt_lt_pos hr, by
    rw [show -3 * c₀ / (μ * e₀) = -(3 * c₀ / μ) / e₀ by ring] at hr
    linarith [(div_lt_iff₀ he₀).mp (sq_gt_of_sqrt_lt (div_nonneg (by linarith) he₀.le) hr)]⟩
/-- Smooth radial diffeomorphism `(0, ∞) ≃ (√(3 c₀ / μ), ∞)` for `e₀ > 0`, `3 c₀ / μ ≥ 0`. -/
def gursesToGursesDiffeomorphPos {e₀ c₀ μ : ℝ} (he₀ : 0 < e₀) (hc : 0 ≤ 3 * c₀ / μ) :
    (⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯
      (⟨Set.Ioi (Real.sqrt (3 * c₀ / μ)), isOpen_Ioi⟩ : Opens ℝ) :=
  gursesToGursesDiffeomorph_of isOpen_Ioi isOpen_Ioi he₀ (fun _ ↦ gursesPos_hyps he₀ hc)
    (fun _ hs ↦ ⟨sqrt_lt_pos hs, div_pos (sub_pos.mpr (sq_gt_of_sqrt_lt hc hs)) he₀⟩)
    (fun _ (hr : 0 < _) ↦ Real.sqrt_lt_sqrt hc (by nlinarith [sq_pos_of_pos hr]))
    (fun _ hs ↦ Real.sqrt_pos.mpr (div_pos (sub_pos.mpr (sq_gt_of_sqrt_lt hc hs)) he₀))
/-- Smooth radial diffeomorphism `(√(-3 c₀ / (μ e₀)), ∞) ≃ (0, ∞)` for `e₀ > 0, 3 c₀ / μ < 0`. -/
def gursesToGursesDiffeomorphNeg {e₀ c₀ μ : ℝ} (he₀ : 0 < e₀) (hc : 3 * c₀ / μ < 0) :
    (⟨Set.Ioi (Real.sqrt (-3 * c₀ / (μ * e₀))), isOpen_Ioi⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯
      (⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ) :=
  gursesToGursesDiffeomorph_of isOpen_Ioi isOpen_Ioi he₀ (fun _ ↦ gursesNeg_hyps he₀ hc)
    (fun _ (hs : 0 < _) ↦ ⟨hs, div_pos (sub_pos.mpr (hc.trans (sq_pos_of_pos hs))) he₀⟩)
    (fun _ hr ↦ Real.sqrt_pos.mpr (gursesNeg_hyps he₀ hc hr).2) (fun _ (hs : 0 < _) ↦ by
      rw [gursesToGursesRtildeInv_def, show -3 * c₀ / (μ * e₀) = -(3 * c₀ / μ) / e₀ by ring]
      exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) he₀.le)
        (div_lt_div_of_pos_right (by nlinarith [sq_pos_of_pos hs]) he₀))
theorem isLorentzianMetric_gursesToGurses_pos (Ω : ℝ) {e₀ c₀ μ : ℝ} (he₀ : 0 < e₀)
    (hc : 0 ≤ 3 * c₀ / μ) : IsLorentzianMetric 2 ((gursesSpacetimeMetricOn Ω isOpen_Ioi fun _ h ↦
      lt_of_le_of_lt (Real.sqrt_nonneg _) h).pullbackDiffeomorph (radialCoordDiffeomorph
        (gursesToGursesDiffeomorphPos he₀ hc))) :=
  isLorentzianMetric_pullback_radialCoordDiffeomorph _ _ _
theorem isLorentzianMetric_gursesToGurses_neg (Ω : ℝ) {e₀ c₀ μ : ℝ} (he₀ : 0 < e₀)
    (hc : 3 * c₀ / μ < 0) : IsLorentzianMetric 2 ((gursesSpacetimeMetricOn Ω isOpen_Ioi fun _ h ↦
      h).pullbackDiffeomorph (radialCoordDiffeomorph (gursesToGursesDiffeomorphNeg he₀ hc))) :=
  isLorentzianMetric_pullback_radialCoordDiffeomorph _ _ _
/-- Section 4 Gürses-to-Gürses effective potential `V(r)`. -/
def gursesToGursesV (Ω E η mass A B ℓ e₀ c₀ μ r : ℝ) : ℝ :=
  (cornellTildeEllSq ℓ B - 1 / 4) / (gursesToGursesQ e₀ c₀ μ r * r ^ 2) + cornellBetaSq Ω E η A *
    gursesToGursesQ e₀ c₀ μ r * r ^ 2 + 2 * mass * A * (Real.sqrt (gursesToGursesQ e₀ c₀ μ r) * r)
    + 2 * mass * B / (Real.sqrt (gursesToGursesQ e₀ c₀ μ r) * r)
theorem gursesToGursesV_def (Ω E η mass A B ℓ e₀ c₀ μ r : ℝ) : gursesToGursesV Ω E η mass A B ℓ
    e₀ c₀ μ r = (cornellTildeEllSq ℓ B - 1 / 4) / (gursesToGursesQ e₀ c₀ μ r * r ^ 2) +
    cornellBetaSq Ω E η A * gursesToGursesQ e₀ c₀ μ r * r ^ 2 + 2 * mass * A *
    (Real.sqrt (gursesToGursesQ e₀ c₀ μ r) * r) + 2 * mass * B /
    (Real.sqrt (gursesToGursesQ e₀ c₀ μ r) * r) := by dsimp [gursesToGursesV]
theorem gursesToGursesV_eq_pdmVeff (Ω E η mass A B ℓ e₀ c₀ : ℝ) {μ r : ℝ} (hμ : μ ≠ 0)
    (hr : 0 < r) (hpos : 0 < e₀ * r ^ 2 + 3 * c₀ / μ) : gursesToGursesV Ω E η mass A B ℓ e₀ c₀ μ r
      = pdmVeff Ω E η mass A B ℓ (gursesToGursesRtilde e₀ c₀ μ r) := by
  rw [gursesToGursesV_def, pdmVeff_eq_of_sq Ω E η mass A B ℓ _ r _ (nonneg_of_mul_nonneg_left
    (gursesToGursesQ_mul_sq e₀ c₀ hμ hr.ne' ▸ hpos.le) (sq_pos_of_pos hr))
    (gursesToGursesRtilde_eq_sqrt_Q_mul e₀ c₀ hμ hr)]
/-- **Gürses-to-Gürses radial PDM ODE equivalence**. -/
theorem gursesToGurses_pdm_ode_iff (Ω E η mass A B ℓ lamTilde e₀ c₀ : ℝ) {μ r : ℝ}
    (he₀ : 0 < e₀) (hμ : μ ≠ 0) (hr : 0 < r) (hpos : 0 < e₀ * r ^ 2 + 3 * c₀ / μ)
    {R : ℝ → ℝ} (hR : ContDiffAt ℝ 2 R (gursesToGursesRtilde e₀ c₀ μ r)) :
    let rt := gursesToGursesRtilde e₀ c₀ μ; let m := gursesToGursesM e₀ c₀ μ; pdmOperator m
      (liouvilleTransform m rt R) r + (lamTilde - gursesToGursesV Ω E η mass A B ℓ e₀ c₀ μ r) *
      liouvilleTransform m rt R r = 0 ↔ cornellRadialOp lamTilde (cornellBetaSq Ω E η A)
      (cornellTildeEllSq ℓ B) mass A B R (rt r) = 0 := by
  intro rt m; rw [gursesToGursesV_eq_pdmVeff Ω E η mass A B ℓ e₀ c₀ hμ hr hpos]
  exact pdmOperator_liouvilleTransform_ode_iff Ω E η mass A B ℓ lamTilde
    ((((contDiffAt_const (c := e₀)).mul (contDiffAt_id.pow 2)).add contDiffAt_const).sqrt
      hpos.ne') hR (gursesToGursesM_pos he₀.ne' hμ hr.ne' hpos) (((by fun_prop : ContinuousAt
        (fun s ↦ e₀ * s ^ 2 + 3 * c₀ / μ) r).eventually (Ioi_mem_nhds hpos)).mono fun _ hs ↦
          deriv_gursesToGursesRtilde_sq hμ hs)
private lemma gurses_deriv_hyps {I : Set ℝ} {e₀ c₀ μ : ℝ} (he₀ : 0 < e₀) (hμ : μ ≠ 0)
    (hI : ∀ r ∈ I, 0 < r ∧ 0 < e₀ * r ^ 2 + 3 * c₀ / μ) : ∀ r ∈ I, DifferentiableAt ℝ
      (gursesToGursesRtilde e₀ c₀ μ) r ∧ (deriv (gursesToGursesRtilde e₀ c₀ μ) r) ^ 2 =
      gursesToGursesM e₀ c₀ μ r ∧ 0 < gursesToGursesM e₀ c₀ μ r := fun r hr ↦
  ⟨(hasDerivAt_gursesToGursesRtilde e₀ c₀ μ (hI r hr).2).differentiableAt,
    deriv_gursesToGursesRtilde_sq hμ (hI r hr).2,
    gursesToGursesM_pos he₀.ne' hμ (hI r hr).1.ne' (hI r hr).2⟩
/-- Unitary `L²` equivalence for Gürses-to-Gürses with `3 c₀ / μ ≥ 0`. -/
def gursesToGursesLiouvilleIsometryPos {e₀ c₀ μ : ℝ} (he₀ : 0 < e₀) (hμ : μ ≠ 0)
    (hc : 0 ≤ 3 * c₀ / μ) : Lp ℝ 2 (volume.restrict (Set.Ioi (Real.sqrt (3 * c₀ / μ)))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
  pdmLiouvilleIsometryOfDiffeomorph (gursesToGursesDiffeomorphPos he₀ hc)
    (gursesToGursesRtilde e₀ c₀ μ) (gursesToGursesRtildeInv e₀ c₀ μ) (gursesToGursesM e₀ c₀ μ)
    (gurses_deriv_hyps he₀ hμ fun _ ↦ gursesPos_hyps he₀ hc)
/-- Unitary `L²` equivalence for Gürses-to-Gürses with `3 c₀ / μ < 0`. -/
def gursesToGursesLiouvilleIsometryNeg {e₀ c₀ μ : ℝ} (he₀ : 0 < e₀) (hc : 3 * c₀ / μ < 0) :
    Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioi (Real.sqrt (-3 * c₀ / (μ * e₀))))) :=
  pdmLiouvilleIsometryOfDiffeomorph (gursesToGursesDiffeomorphNeg he₀ hc)
    (gursesToGursesRtilde e₀ c₀ μ) (gursesToGursesRtildeInv e₀ c₀ μ) (gursesToGursesM e₀ c₀ μ)
    (gurses_deriv_hyps he₀ (fun h0 ↦ by simp [h0] at hc) fun _ ↦ gursesNeg_hyps he₀ hc)
/-- **Section 4 Gürses-to-Gürses `L²` isospectrality**. -/
theorem gursesToGurses_pdm_l2_isospectral (Ω E η mass A B ℓ lamTilde e₀ c₀ μ : ℝ) (he₀ : 0 < e₀)
    (hμ : μ ≠ 0) : let rt := gursesToGursesRtilde e₀ c₀ μ; let m := gursesToGursesM e₀ c₀ μ;
    let I := if 0 ≤ 3 * c₀ / μ then Set.Ioi 0 else Set.Ioi (Real.sqrt (-3 * c₀ / (μ * e₀)));
    let J := if 0 ≤ 3 * c₀ / μ then Set.Ioi (Real.sqrt (3 * c₀ / μ)) else Set.Ioi 0;
    Nonempty (Lp ℝ 2 (volume.restrict J) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict I)) ∧
    (∀ R₁ R₂ : ℝ → ℝ, (IntegrableOn (fun r ↦ liouvilleTransform m rt R₁ r * liouvilleTransform m
      rt R₂ r) I ↔ IntegrableOn (fun s ↦ R₁ s * R₂ s) J) ∧ ∫ r in I, liouvilleTransform m rt R₁ r
      * liouvilleTransform m rt R₂ r = ∫ s in J, R₁ s * R₂ s) ∧
    (∀ (R : ℝ → ℝ) (r : ℝ), r ∈ I → ContDiffAt ℝ 2 R (rt r) → (pdmOperator m (liouvilleTransform
      m rt R) r + (lamTilde - gursesToGursesV Ω E η mass A B ℓ e₀ c₀ μ r) * liouvilleTransform m
      rt R r = 0 ↔ cornellRadialOp lamTilde (cornellBetaSq Ω E η A) (cornellTildeEllSq ℓ B) mass
      A B R (rt r) = 0)) := by
  intro rt m I J; by_cases hc : 0 ≤ 3 * c₀ / μ
  · exact pdm_l2_pack_of_diffeomorph I J (gursesToGursesDiffeomorphPos he₀ hc) rt
      (gursesToGursesRtildeInv e₀ c₀ μ) m (gurses_deriv_hyps he₀ hμ fun _ ↦ gursesPos_hyps he₀ hc)
      fun _ _ hr hR ↦ gursesToGurses_pdm_ode_iff Ω E η mass A B ℓ lamTilde e₀ c₀ he₀ hμ
        (gursesPos_hyps he₀ hc hr).1 (gursesPos_hyps he₀ hc hr).2 hR
  · have hc' : 3 * c₀ / μ < 0 := lt_of_not_ge hc; exact pdm_l2_pack_of_diffeomorph I J
      (gursesToGursesDiffeomorphNeg he₀ hc') rt (gursesToGursesRtildeInv e₀ c₀ μ) m
      (gurses_deriv_hyps he₀ hμ fun _ ↦ gursesNeg_hyps he₀ hc') fun _ _ hr hR ↦
        gursesToGurses_pdm_ode_iff Ω E η mass A B ℓ lamTilde e₀ c₀ he₀ hμ
          (gursesNeg_hyps he₀ hc' hr).1 (gursesNeg_hyps he₀ hc' hr).2 hR

/-! ### 4. Section 5 Pseudo-Gürses Specialization (Eqs. 44–48) and Note 2 -/
/-- Inverse radial coordinate map `r(r̃) = (r̃ + √(r̃² - 4 a b)) / (2 a)` for pseudo-Gürses. -/
def pseudoGursesRtildeInv (a b s : ℝ) : ℝ := (s + Real.sqrt (s ^ 2 - 4 * a * b)) / (2 * a)
theorem pseudoGursesRtildeInv_def (a b s : ℝ) : pseudoGursesRtildeInv a b s =
    (s + Real.sqrt (s ^ 2 - 4 * a * b)) / (2 * a) := by dsimp [pseudoGursesRtildeInv]
private def pseudoGursesDiffeomorph_of {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) {a b : ℝ}
    (ha : 0 < a) (hI_pos : ∀ r ∈ I, 0 < r ∧ 0 ≤ a * r - b / r)
    (hJ_disc : ∀ s ∈ J, 0 < s ^ 2 - 4 * a * b) (h_fwd : ∀ r ∈ I, pseudoGursesRtilde a b r ∈ J)
    (h_bwd : ∀ s ∈ J, pseudoGursesRtildeInv a b s ∈ I) :
    (⟨I, hI⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (⟨J, hJ⟩ : Opens ℝ) :=
  radialOpenDiffeomorph hI hJ (pseudoGursesRtilde a b) (pseudoGursesRtildeInv a b)
    ((((contDiffOn_const (c := a)).mul contDiffOn_id).add ((contDiffOn_const (c := b)).div
      contDiffOn_id fun _ h ↦ (hI_pos _ h).1.ne')).congr fun _ _ ↦ by
        simp [pseudoGursesRtilde_def])
    (((contDiffOn_id.add (((contDiffOn_id.pow 2).sub contDiffOn_const).sqrt fun _ h ↦
      (hJ_disc _ h).ne')).div_const (2 * a)).congr fun _ _ ↦
        (pseudoGursesRtildeInv_def _ _ _).symm) (fun r hr ↦ ⟨h_fwd r hr, by
      have hr0 := (hI_pos r hr).1.ne'; rw [pseudoGursesRtildeInv_def, pseudoGursesRtilde_def,
        show (a * r + b / r) ^ 2 - 4 * a * b = (a * r - b / r) ^ 2 by field_simp [hr0]; ring,
        Real.sqrt_sq (hI_pos r hr).2]; field_simp [ha.ne', hr0]; ring⟩)
    (fun s hs ↦ ⟨h_bwd s hs, by
      rw [pseudoGursesRtilde_def]; field_simp [(hI_pos _ (h_bwd s hs)).1.ne']
      rw [pseudoGursesRtildeInv_def]; field_simp [ha.ne']; rw [add_sq, show s ^ 2 - a * 4 * b =
        s ^ 2 - 4 * a * b by ring, Real.sq_sqrt (hJ_disc s hs).le]; ring⟩)
private lemma pseudoNonneg_diff_pos {a b r : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr : Real.sqrt (b / a) < r) : 0 < a * r - b / r := sub_pos.mpr <| by
  have := (div_lt_iff₀ ha).mp (sq_gt_of_sqrt_lt (div_nonneg hb ha.le) hr)
  exact (div_lt_iff₀ (sqrt_lt_pos hr)).mpr (by linarith)
/-- Smooth radial diffeomorphism `(√(-b / a), ∞) ≃ (0, ∞)` for `a > 0, b < 0`. -/
def pseudoGursesDiffeomorphNeg {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    (⟨Set.Ioi (Real.sqrt (-b / a)), isOpen_Ioi⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯
      (⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ) :=
  pseudoGursesDiffeomorph_of isOpen_Ioi isOpen_Ioi ha
    (fun _ hr ↦ ⟨sqrt_lt_pos hr, sub_nonneg.mpr ((div_neg_of_neg_of_pos hb
      (sqrt_lt_pos hr)).le.trans (mul_pos ha (sqrt_lt_pos hr)).le)⟩)
    (fun _ (hs : 0 < _) ↦ by nlinarith [sq_pos_of_pos hs]) (fun r hr ↦ by
      have := (div_lt_iff₀ ha).mp (sq_gt_of_sqrt_lt (div_nonneg (by linarith) ha.le) hr)
      rw [Set.mem_Ioi, pseudoGursesRtilde_def, add_div' _ _ _ (sqrt_lt_pos hr).ne']
      exact div_pos (by linarith) (sqrt_lt_pos hr)) (fun s (hs : 0 < s) ↦ by
      rw [Set.mem_Ioi, pseudoGursesRtildeInv_def, lt_div_iff₀ (by positivity)]
      refine (Real.lt_sqrt_of_sq_lt ?_).trans (lt_add_of_pos_left _ hs)
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) ha.le)]
      field_simp [ha.ne']; nlinarith [sq_pos_of_pos hs])
/-- Smooth radial diffeomorphism `(√(b / a), ∞) ≃ (2 √(a b), ∞)` for `a > 0, b ≥ 0`. -/
def pseudoGursesDiffeomorphNonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (⟨Set.Ioi (Real.sqrt (b / a)), isOpen_Ioi⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯
      (⟨Set.Ioi (2 * Real.sqrt (a * b)), isOpen_Ioi⟩ : Opens ℝ) :=
  pseudoGursesDiffeomorph_of isOpen_Ioi isOpen_Ioi ha
    (fun _ hr ↦ ⟨sqrt_lt_pos hr, (pseudoNonneg_diff_pos ha hb hr).le⟩) (fun _ (hs : _ < _) ↦ by
      nlinarith [Real.sq_sqrt (mul_nonneg ha.le hb), Real.sqrt_nonneg (a * b)])
    (fun r hr ↦ (sq_lt_sq₀ (by positivity) (by
        have := sqrt_lt_pos hr; rw [pseudoGursesRtilde_def]; positivity)).mp <| by
      have hr0 := sqrt_lt_pos hr; rw [mul_pow, Real.sq_sqrt (mul_nonneg ha.le hb),
        pseudoGursesRtilde_def, show (a * r + b / r) ^ 2 = (a * r - b / r) ^ 2 + 4 * a * b by
          field_simp [hr0.ne']; ring]; nlinarith [sq_pos_of_pos (pseudoNonneg_diff_pos ha hb hr)])
    (fun s (hs : 2 * Real.sqrt (a * b) < s) ↦ by
      rw [Set.mem_Ioi, pseudoGursesRtildeInv_def, lt_div_iff₀ (by positivity)]
      rw [show a * b = a ^ 2 * (b / a) by field_simp [ha.ne'], Real.sqrt_mul (sq_nonneg a),
        Real.sqrt_sq ha.le] at hs; linarith [Real.sqrt_nonneg (s ^ 2 - 4 * a * b)])
theorem isLorentzianMetric_pseudoGurses_neg (Ω : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    IsLorentzianMetric 2 ((gursesSpacetimeMetricOn Ω isOpen_Ioi fun _ h ↦ h).pullbackDiffeomorph
      (radialCoordDiffeomorph (pseudoGursesDiffeomorphNeg ha hb))) :=
  isLorentzianMetric_pullback_radialCoordDiffeomorph _ _ _
theorem isLorentzianMetric_pseudoGurses_nonneg (Ω : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IsLorentzianMetric 2 ((gursesSpacetimeMetricOn Ω isOpen_Ioi fun _ h ↦
      lt_of_le_of_lt (by positivity) h).pullbackDiffeomorph (radialCoordDiffeomorph
        (pseudoGursesDiffeomorphNonneg ha hb))) :=
  isLorentzianMetric_pullback_radialCoordDiffeomorph _ _ _
/-- Literal Section 5 PDM operator `((a - b/r²)⁻¹/² d/dr (a - b/r²)⁻¹ d/dr (a - b/r²)⁻¹/²) φ`. -/
def pseudoGursesPdmOp (a b : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ := (a - b / r ^ 2) ^ (-1 / 2 : ℝ) *
  deriv (fun s ↦ (a - b / s ^ 2) ^ (-1 : ℝ) *
    deriv (fun u ↦ (a - b / u ^ 2) ^ (-1 / 2 : ℝ) * φ u) s) r
theorem pseudoGursesPdmOp_def (a b : ℝ) (φ : ℝ → ℝ) (r : ℝ) : pseudoGursesPdmOp a b φ r =
    (a - b / r ^ 2) ^ (-1 / 2 : ℝ) * deriv (fun s ↦ (a - b / s ^ 2) ^ (-1 : ℝ) *
      deriv (fun u ↦ (a - b / u ^ 2) ^ (-1 / 2 : ℝ) * φ u) s) r := by dsimp [pseudoGursesPdmOp]
theorem pseudoGursesPdmOp_eq_pdmOperator {a b r : ℝ} (hr : r ≠ 0) (hpos : 0 < a - b / r ^ 2)
    (φ : ℝ → ℝ) : pseudoGursesPdmOp a b φ r = pdmOperator (pseudoGursesM a b) φ r := by
  have hp {u : ℝ} (hu : 0 ≤ a - b / u ^ 2) (p : ℝ) :
      (a - b / u ^ 2) ^ (2 * p) = pseudoGursesM a b u ^ p := by
    rw [pseudoGursesM_def, ← Real.rpow_natCast (a - b / u ^ 2) 2, ← Real.rpow_mul hu]; norm_num
  have hev : ∀ᶠ s in 𝓝 r, 0 < a - b / s ^ 2 := (continuousAt_const.sub (continuousAt_const.div
    (continuousAt_id.pow 2) (pow_ne_zero 2 hr))).eventually (Ioi_mem_nhds hpos)
  have hq : (fun u ↦ (a - b / u ^ 2) ^ (-1 / 2 : ℝ) * φ u) =ᶠ[𝓝 r] fun u ↦ pseudoGursesM a b u
      ^ (-1 / 4 : ℝ) * φ u := hev.mono fun u hu ↦ by dsimp; rw [← hp hu.le (-1 / 4)]; norm_num
  have hmid : (fun s ↦ (a - b / s ^ 2) ^ (-1 : ℝ) * deriv (fun u ↦ (a - b / u ^ 2) ^ (-1 / 2 : ℝ)
      * φ u) s) =ᶠ[𝓝 r] fun s ↦ pseudoGursesM a b s ^ (-1 / 2 : ℝ) * deriv (fun u ↦
      pseudoGursesM a b u ^ (-1 / 4 : ℝ) * φ u) s := (hev.and hq.eventually_nhds).mono fun s
    ⟨hs, hqs⟩ ↦ by dsimp; rw [EventuallyEq.deriv_eq hqs, ← hp hs.le (-1 / 2)]; norm_num
  rw [pseudoGursesPdmOp_def, pdmOperator_def, hmid.deriv_eq, ← hp hpos.le (-1 / 4)]; norm_num
/-- Literal Eq. (47) pseudo-Gürses potential (omits `2 m B / (a r + b / r)`). -/
def pseudoGursesV1Literal (Ω E η mass A B ℓ a b r : ℝ) : ℝ :=
  (cornellTildeEllSq ℓ B - 1 / 4) / (a * r + b / r) ^ 2 +
    cornellBetaSq Ω E η A * (a * r + b / r) ^ 2 + 2 * mass * A * (a * r + b / r)
theorem pseudoGursesV1Literal_def (Ω E η mass A B ℓ a b r : ℝ) :
    pseudoGursesV1Literal Ω E η mass A B ℓ a b r = (cornellTildeEllSq ℓ B - 1 / 4) /
      (a * r + b / r) ^ 2 + cornellBetaSq Ω E η A * (a * r + b / r) ^ 2 +
      2 * mass * A * (a * r + b / r) := by dsimp [pseudoGursesV1Literal]
/-- Repaired Eq. (47) pseudo-Gürses potential restoring `+ 2 m B / (a r + b / r)`. -/
def pseudoGursesV1Repaired (Ω E η mass A B ℓ a b r : ℝ) : ℝ :=
  pseudoGursesV1Literal Ω E η mass A B ℓ a b r + 2 * mass * B / (a * r + b / r)
theorem pseudoGursesV1Repaired_def (Ω E η mass A B ℓ a b r : ℝ) :
    pseudoGursesV1Repaired Ω E η mass A B ℓ a b r = pseudoGursesV1Literal Ω E η mass A B ℓ a b r +
      2 * mass * B / (a * r + b / r) := by dsimp [pseudoGursesV1Repaired]
theorem pseudoGursesV1Repaired_eq_pdmVeff (Ω E η mass A B ℓ a b r : ℝ) :
    pseudoGursesV1Repaired Ω E η mass A B ℓ a b r = pdmVeff Ω E η mass A B ℓ
      (pseudoGursesRtilde a b r) := by rw [pseudoGursesV1Repaired_def, pseudoGursesV1Literal_def,
  pdmVeff_def, pseudoGursesRtilde_def, cornellTildeEllSq_def, cornellBetaSq_def]
theorem pseudoGursesV1Repaired_eq_literal_of_mul_eq_zero (Ω E η mass A B ℓ a b r : ℝ)
    (h : mass * B = 0) : pseudoGursesV1Repaired Ω E η mass A B ℓ a b r =
      pseudoGursesV1Literal Ω E η mass A B ℓ a b r := by
  rw [pseudoGursesV1Repaired_def, mul_assoc 2 mass B, h, mul_zero, zero_div, add_zero]
/-- **Repaired pseudo-Gürses radial PDM ODE equivalence**. -/
theorem pseudoGurses_pdm_repaired_ode_iff (Ω E η mass A B ℓ lamTilde a b r : ℝ) (hr : r ≠ 0)
    (hpos : 0 < a - b / r ^ 2) {R : ℝ → ℝ} (hR : ContDiffAt ℝ 2 R (pseudoGursesRtilde a b r)) :
    let rt := pseudoGursesRtilde a b; let m := pseudoGursesM a b; pseudoGursesPdmOp a b
      (liouvilleTransform m rt R) r + (lamTilde - pseudoGursesV1Repaired Ω E η mass A B ℓ a b r) *
      liouvilleTransform m rt R r = 0 ↔ cornellRadialOp lamTilde (cornellBetaSq Ω E η A)
      (cornellTildeEllSq ℓ B) mass A B R (rt r) = 0 := by
  intro rt m; rw [pseudoGursesPdmOp_eq_pdmOperator hr hpos, pseudoGursesV1Repaired_eq_pdmVeff]
  exact pdmOperator_liouvilleTransform_ode_iff Ω E η mass A B ℓ lamTilde
    (((contDiffAt_const.mul contDiffAt_id).add (contDiffAt_const.div contDiffAt_id hr
      )).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simpa [rt] using pseudoGursesRtilde_def a b s)) hR
    (by rw [pseudoGursesM_def]; exact sq_pos_of_pos hpos)
    ((continuousAt_id.eventually_ne hr).mono fun s hs ↦ deriv_pseudoGursesRtilde_sq a b hs)
private lemma pseudo_deriv_hyps {I : Set ℝ} {a b : ℝ} (hI : ∀ r ∈ I, 0 < r ∧ 0 < a - b / r ^ 2) :
    ∀ r ∈ I, DifferentiableAt ℝ (pseudoGursesRtilde a b) r ∧
      (deriv (pseudoGursesRtilde a b) r) ^ 2 = pseudoGursesM a b r ∧ 0 < pseudoGursesM a b r :=
  fun r hr ↦ ⟨(hasDerivAt_pseudoGursesRtilde a b (hI r hr).1.ne').differentiableAt,
    deriv_pseudoGursesRtilde_sq a b (hI r hr).1.ne', by
      rw [pseudoGursesM_def]; exact sq_pos_of_pos (hI r hr).2⟩
private lemma pseudoNeg_hyps {a b r : ℝ} (ha : 0 < a) (hb : b < 0)
    (hr : Real.sqrt (-b / a) < r) : 0 < r ∧ 0 < a - b / r ^ 2 := ⟨sqrt_lt_pos hr,
  sub_pos.mpr ((div_neg_of_neg_of_pos hb (sq_pos_of_pos (sqrt_lt_pos hr))).trans ha)⟩
private lemma pseudoNonneg_hyps {a b r : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr : Real.sqrt (b / a) < r) : 0 < r ∧ 0 < a - b / r ^ 2 :=
  ⟨sqrt_lt_pos hr, by rw [show a - b / r ^ 2 = (a * r - b / r) / r by field_simp
    [(sqrt_lt_pos hr).ne']]; exact div_pos (pseudoNonneg_diff_pos ha hb hr) (sqrt_lt_pos hr)⟩
/-- Unitary `L²` equivalence for pseudo-Gürses with `a > 0, b < 0`. -/
def pseudoGursesLiouvilleIsometryNeg {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioi (Real.sqrt (-b / a)))) :=
  pdmLiouvilleIsometryOfDiffeomorph (pseudoGursesDiffeomorphNeg ha hb) (pseudoGursesRtilde a b)
    (pseudoGursesRtildeInv a b) (pseudoGursesM a b)
    (pseudo_deriv_hyps fun _ ↦ pseudoNeg_hyps ha hb)
/-- Unitary `L²` equivalence for pseudo-Gürses with `a > 0, b ≥ 0`. -/
def pseudoGursesLiouvilleIsometryNonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Lp ℝ 2 (volume.restrict (Set.Ioi (2 * Real.sqrt (a * b)))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioi (Real.sqrt (b / a)))) :=
  pdmLiouvilleIsometryOfDiffeomorph (pseudoGursesDiffeomorphNonneg ha hb) (pseudoGursesRtilde a b)
    (pseudoGursesRtildeInv a b) (pseudoGursesM a b) (pseudo_deriv_hyps fun _ ↦
      pseudoNonneg_hyps ha hb)
/-- **Section 5 repaired pseudo-Gürses `L²` isospectrality**. -/
theorem pseudoGurses_pdm_repaired_l2_isospectral (Ω E η mass A B ℓ lamTilde a b : ℝ)
    (ha : 0 < a) : let rt := pseudoGursesRtilde a b; let m := pseudoGursesM a b;
    let I := if b < 0 then Set.Ioi (Real.sqrt (-b / a)) else Set.Ioi (Real.sqrt (b / a));
    let J := if b < 0 then Set.Ioi 0 else Set.Ioi (2 * Real.sqrt (a * b));
    Nonempty (Lp ℝ 2 (volume.restrict J) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict I)) ∧
    (∀ R₁ R₂ : ℝ → ℝ, (IntegrableOn (fun r ↦ liouvilleTransform m rt R₁ r * liouvilleTransform m
      rt R₂ r) I ↔ IntegrableOn (fun s ↦ R₁ s * R₂ s) J) ∧ ∫ r in I, liouvilleTransform m rt R₁ r
      * liouvilleTransform m rt R₂ r = ∫ s in J, R₁ s * R₂ s) ∧
    (∀ (R : ℝ → ℝ) (r : ℝ), r ∈ I → ContDiffAt ℝ 2 R (rt r) → (pseudoGursesPdmOp a b
      (liouvilleTransform m rt R) r + (lamTilde - pseudoGursesV1Repaired Ω E η mass A B ℓ a b r) *
      liouvilleTransform m rt R r = 0 ↔ cornellRadialOp lamTilde (cornellBetaSq Ω E η A)
      (cornellTildeEllSq ℓ B) mass A B R (rt r) = 0)) := by
  intro rt m I J; by_cases hb : b < 0
  · exact pdm_l2_pack_of_diffeomorph I J (pseudoGursesDiffeomorphNeg ha hb) rt
      (pseudoGursesRtildeInv a b) m (pseudo_deriv_hyps fun _ ↦ pseudoNeg_hyps ha hb)
      fun _ _ hr hR ↦ pseudoGurses_pdm_repaired_ode_iff Ω E η mass A B ℓ lamTilde a b _
        (pseudoNeg_hyps ha hb hr).1.ne' (pseudoNeg_hyps ha hb hr).2 hR
  · have hb' : 0 ≤ b := not_lt.mp hb; exact pdm_l2_pack_of_diffeomorph I J
      (pseudoGursesDiffeomorphNonneg ha hb') rt (pseudoGursesRtildeInv a b) m
      (pseudo_deriv_hyps fun _ ↦ pseudoNonneg_hyps ha hb') fun _ _ hr hR ↦
        pseudoGurses_pdm_repaired_ode_iff Ω E η mass A B ℓ lamTilde a b _
          (pseudoNonneg_hyps ha hb' hr).1.ne' (pseudoNonneg_hyps ha hb' hr).2 hR
/-- Explicit Cornell radial eigenfunction for the Note 2 counterexample. -/
def erratumCornellSol (s : ℝ) : ℝ := s ^ (9 / 2 : ℝ) * (1 + 2 / 3 * s) * Real.exp (-s ^ 2)
theorem erratumCornellSol_def (s : ℝ) : erratumCornellSol s =
    s ^ (9 / 2 : ℝ) * (1 + 2 / 3 * s) * Real.exp (-s ^ 2) := by dsimp [erratumCornellSol]
/-- Explicit PDM wave function on `(1, ∞)` for the Note 2 counterexample. -/
def erratumPdmSol (r : ℝ) : ℝ :=
  liouvilleTransform (pseudoGursesM 1 (-1)) (pseudoGursesRtilde 1 (-1)) erratumCornellSol r
theorem erratumPdmSol_def (r : ℝ) : erratumPdmSol r = liouvilleTransform (pseudoGursesM 1 (-1))
    (pseudoGursesRtilde 1 (-1)) erratumCornellSol r := by dsimp [erratumPdmSol]
private lemma erratumCornellSol_contDiffAt {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 2 erratumCornellSol s := by
  rw [funext erratumCornellSol_def]; fun_prop (disch := exact hs.ne')
private lemma erratumCornellSol_ode {s : ℝ} (hs : 0 < s) :
    cornellRadialOp 24 4 16 (3 / 4) 0 4 erratumCornellSol s = 0 := by
  have hd (p : ℝ) {q : ℝ → ℝ} {q' u : ℝ} (hu : 0 < u) (hq : HasDerivAt q q' u) : HasDerivAt
      (fun x ↦ x ^ (p + 1) * q x * Real.exp (-x ^ 2)) (((p + 1) * u ^ p * q u + u ^ p * u * q'
      - 2 * u * (u ^ p * u * q u)) * Real.exp (-u ^ 2)) u :=
    (((Real.hasDerivAt_rpow_const (Or.inl hu.ne')).mul hq).mul
      (hasDerivAt_pow 2 u).neg.exp).congr_deriv (by simp [Real.rpow_add_one hu.ne']; ring)
  have hev : deriv erratumCornellSol =ᶠ[𝓝 s] fun u ↦ u ^ (7 / 2 : ℝ) * (9 / 2 + 11 / 3 * u -
      2 * u ^ 2 - 4 / 3 * u ^ 3) * Real.exp (-u ^ 2) := eventually_of_mem (Ioi_mem_nhds hs)
      fun u hu ↦ (((hd (7 / 2) hu (((hasDerivAt_id' u).const_mul (2 / 3)).const_add 1)
        ).congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
          rw [erratumCornellSol_def]; norm_num)).deriv
  have hd2 := (hd (5 / 2) hs (((((hasDerivAt_id' s).const_mul (11 / 3)).const_add (9 / 2 : ℝ)).sub
    ((hasDerivAt_pow 2 s).const_mul 2)).sub ((hasDerivAt_pow 3 s).const_mul (4 / 3)))).deriv
  rw [show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num] at hd2; dsimp only [Pi.sub_apply] at hd2
  rw [cornellRadialOp_def, hev.deriv_eq, hd2, erratumCornellSol_def, show s ^ (9 / 2 : ℝ) =
    s ^ (5 / 2 : ℝ) * s ^ 2 by rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]; norm_num]
  field_simp [hs.ne']; ring
private lemma erratumCornellSol_integrableOn_sq :
    IntegrableOn (fun s ↦ erratumCornellSol s ^ 2) (Set.Ioi 0) := by
  let P : Polynomial ℝ := Polynomial.X ^ 9 * (1 + Polynomial.C (2 / 3) * Polynomial.X) ^ 2 *
    Polynomial.C (Real.exp 1)
  refine (Polynomial.integrableOn_poly_mul_laguerreWeight (α := 0) (by norm_num) P).mono'
    ((ContinuousOn.pow (s := Set.Ioi 0) (fun _ (hs : 0 < _) ↦ (erratumCornellSol_contDiffAt
      hs).continuousAt.continuousWithinAt) 2).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), erratumCornellSol_def, mul_pow, mul_pow,
    ← Real.rpow_natCast (s ^ (9 / 2 : ℝ)) 2, ← Real.rpow_mul hs.le, show (9 / 2 : ℝ) * (2 : ℕ) =
    (9 : ℕ) by norm_num, Real.rpow_natCast, ← Real.exp_nat_mul]
  suffices s ^ 9 * (1 + 2 / 3 * s) ^ 2 * Real.exp (-(2 * s ^ 2)) ≤ s ^ 9 * (1 + 2 / 3 * s) ^ 2 *
      Real.exp (1 + -s) by simpa [P, Real.rpow_zero, mul_assoc, ← Real.exp_add]
  gcongr; nlinarith [sq_nonneg (s - 1 / 4)]
/-- **Note 2 counterexample**: `erratumPdmSol` is positive and `L²(1, ∞)`, solves repaired
Eq. (46), and fails literal Eq. (47) on `(1, ∞)`. -/
theorem pseudoGurses_literal_counterexample :
    let mass : ℝ := 3 / 4; let B : ℝ := 4; let A : ℝ := 0; let Ω : ℝ := 0; let η : ℝ := 2;
    let ℓ : ℝ := 0; let a : ℝ := 1; let b : ℝ := -1; let E : ℝ := Real.sqrt 457 / 4;
    let lamTilde := cornellTildeLambda E Ω ℓ η mass A B;
    (∀ s ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ 2 erratumCornellSol s ∧ cornellRadialOp lamTilde
      (cornellBetaSq Ω E η A) (cornellTildeEllSq ℓ B) mass A B erratumCornellSol s = 0) ∧
    IntegrableOn (fun s ↦ erratumCornellSol s ^ 2) (Set.Ioi 0) ∧
    (∀ r ∈ Set.Ioi (1 : ℝ), 0 < erratumPdmSol r) ∧
    IntegrableOn (fun r ↦ erratumPdmSol r ^ 2) (Set.Ioi 1) ∧
    (∀ r ∈ Set.Ioi (1 : ℝ), pseudoGursesPdmOp a b erratumPdmSol r +
      (lamTilde - pseudoGursesV1Repaired Ω E η mass A B ℓ a b r) * erratumPdmSol r = 0) ∧
    (∀ r ∈ Set.Ioi (1 : ℝ), pseudoGursesPdmOp a b erratumPdmSol r +
      (lamTilde - pseudoGursesV1Literal Ω E η mass A B ℓ a b r) * erratumPdmSol r ≠ 0) := by
  intro mass B A Ω η ℓ a b E lamTilde
  have hode {s : ℝ} (hs : 0 < s) : cornellRadialOp lamTilde (cornellBetaSq Ω E η A)
      (cornellTildeEllSq ℓ B) mass A B erratumCornellSol s = 0 := by
    dsimp [lamTilde, mass, B, A, Ω, η, ℓ]; rw [cornellTildeLambda_def, cornellBetaSq_def,
      cornellTildeEllSq_def, show E ^ 2 = 457 / 16 by simp [E, div_pow]; norm_num]
    norm_num; exact erratumCornellSol_ode hs
  have hrt_pos {r : ℝ} (hr : 1 < r) : 0 < pseudoGursesRtilde a b r := by
    rw [pseudoGursesRtilde_def, add_div' _ _ _ (zero_lt_one.trans hr).ne']
    exact div_pos (by dsimp [a, b]; nlinarith) (zero_lt_one.trans hr)
  have hm_pos {r : ℝ} : 0 < (1 : ℝ) - (-1) / r ^ 2 := by rw [neg_div, sub_neg_eq_add]; positivity
  have hsol_pos : ∀ r ∈ Set.Ioi (1 : ℝ), 0 < erratumPdmSol r := fun r hr ↦ by
    have hrt := hrt_pos hr; have hm := hm_pos (r := r); dsimp [a, b] at hrt
    rw [erratumPdmSol_def, liouvilleTransform_def, pseudoGursesM_def, erratumCornellSol_def]
    positivity
  have hrep : ∀ r ∈ Set.Ioi (1 : ℝ), pseudoGursesPdmOp a b erratumPdmSol r + (lamTilde -
      pseudoGursesV1Repaired Ω E η mass A B ℓ a b r) * erratumPdmSol r = 0 := fun r hr ↦
    (pseudoGurses_pdm_repaired_ode_iff Ω E η mass A B ℓ lamTilde a b r (zero_lt_one.trans hr).ne'
      hm_pos (erratumCornellSol_contDiffAt (hrt_pos hr))).mpr (hode (hrt_pos hr))
  refine ⟨fun s hs ↦ ⟨erratumCornellSol_contDiffAt hs, hode hs⟩,
    erratumCornellSol_integrableOn_sq, hsol_pos, ?_, hrep, fun r hr heq ↦ ?_⟩
  · have hiso := (pseudoGurses_pdm_repaired_l2_isospectral Ω E η mass A B ℓ lamTilde a b
      one_pos).2.1 erratumCornellSol erratumCornellSol; dsimp [a, b] at hiso; norm_num at hiso
    simpa only [sq, erratumPdmSol_def] using
      hiso.1.mpr (by simpa only [sq] using erratumCornellSol_integrableOn_sq)
  · have hdiff := hrep r hr; rw [pseudoGursesV1Repaired_def] at hdiff
    have hrt := pseudoGursesRtilde_def a b r ▸ hrt_pos hr
    exact (mul_pos (div_pos (by norm_num [mass, B]) hrt) (hsol_pos r hr)).ne'
      (by linear_combination heq - hdiff : (2 * mass * B / (a * r + b / r)) * erratumPdmSol r = 0)
end Papers.arxiv_2110_13833
end
