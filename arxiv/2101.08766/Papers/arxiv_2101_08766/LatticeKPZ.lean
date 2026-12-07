module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Marguet, Elisabeth Agoritsas,
   Léonie Canet, Vivien Lecomte, "Supersymmetries in non-equilibrium Langevin dynamics",
   arXiv:2101.08766 (v4), https://arxiv.org/abs/2101.08766, DOI:
   https://doi.org/10.1103/PhysRevE.104.044120. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08766.FokkerPlanckStationary
public import Papers.arxiv_2101_08766.WardIdentitiesTimeReversal

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PaperLib.Algebra.Superalgebra.Exterior
import Papers.arxiv_2101_08766.WitnessEvaluators

/-!
# 1D Periodic Lattice Kardar–Parisi–Zhang Equation and Discretization Analysis

Formalization of Section 7 (`arXiv:2101.08766v4`, lines 1403–1473): the 1D periodic lattice KPZ
quasi-potential $\mathcal{H}[h] = \frac{\nu}{2}\sum_i (\nabla_i h)^2$, the stationary
driving force $g_i[h] = \frac{\lambda}{6}((\nabla_i h)^2 + \nabla_i h\,\nabla_{i-1} h +
(\nabla_{i-1} h)^2)$, exact orthogonality and divergence-freeness
(`kpz_fokkerPlanck_gibbs_eq_zero`), causal KPZ modified FDRs in discrete-time Berezin–Lebesgue
path integrals, and $K = 6$ (`Fin 2 × ZMod 3`) Gaussian path-integral witnesses and
counterexamples for both the naive asymmetric discretization and the literal continuum Laplacian
FDR at line 1462.

## Main declarations

* `kpzLatticeGrad`, `kpzQuasiPotential`, `kpzDriving`, `naiveKpzDriving`,
  `kpzSpacetimeGradH`, `kpzSpacetimeU`
* `coordPartial_kpzQuasiPotential`, `coordPartial_kpzQuasiPotential_eq_laplacian`,
  `coordPartial_kpzDriving_diag`
* `kpz_driving_orthogonal_grad_quasiPotential`, `kpz_driving_div_free`,
  `kpz_stationaryDivergenceCondition`, `kpz_fokkerPlanck_gibbs_eq_zero`
* `kpz_modified_fdr_driving_of_causal`, `kpz_modified_fdr_potential_of_causal`,
  `kpz_adjoint_modified_fdr_driving_of_causal`, `kpz_adjoint_modified_fdr_potential_of_causal`
* `naiveKpz_not_stationaryDivergenceCondition`, `naiveKpz_fokkerPlanck_gibbs_ne_zero`,
  `kpz_literal_laplacian_fdr_counterexample`, `kpz_modified_fdr_driving_stochastic_witness`

## Source correspondence (`KPZ_symmetries_short_8.tex`)

* Section "KPZ equation and continuous space" (lines 1403–1473).

## Formalization notes

* `KPZ_symmetries_short_8.tex:1462`: omits $-\nu$ in
  $\langle h_1 \partial_x^2 h_2 \rangle = T \langle h_1 \hat{h}_2 \rangle$;
  `kpz_modified_fdr_potential_of_causal` and `kpz_adjoint_modified_fdr_potential_of_causal` keep
  the exact $\nu$ factor, and `kpz_literal_laplacian_fdr_counterexample` refutes the unscaled
  identity at $\nu = 2, T = 1$ in a $K = 6$ (`Fin 2 × ZMod 3`) Berezin–Lebesgue path integral.
-/

public section

open scoped Matrix
open ProbabilityTheory Superalgebra CliffordAlgebra MeasureTheory

namespace Papers.arxiv_2101_08766

/-! ### 5. 1D periodic lattice KPZ equation and naive discretization counterexample -/
section LatticeKPZ

/-- Periodic discrete forward lattice gradient $\nabla_i h = h_{i+1} - h_i$ on `ZMod L`
(Section 7, line 1405). -/
def kpzLatticeGrad {L : ℕ} (h : ZMod L → ℝ) (i : ZMod L) : ℝ := h (i + 1) - h i
theorem kpzLatticeGrad_def {L : ℕ} : kpzLatticeGrad (L := L) = fun h i ↦ h (i + 1) - h i :=
  (rfl)
@[simp, grind =] theorem kpzLatticeGrad_apply {L : ℕ} (h : ZMod L → ℝ) (i : ZMod L) :
    kpzLatticeGrad h i = h (i + 1) - h i := (rfl)

/-- Periodic 1D lattice KPZ quasi-potential
$\mathcal{H}[h] = \frac{\nu}{2} \sum_{i : \mathrm{ZMod}\,L} (\nabla_i h)^2$ (line 1405). -/
noncomputable def kpzQuasiPotential {L : ℕ} [NeZero L] (ν : ℝ) (h : ZMod L → ℝ) : ℝ :=
  (ν / 2) * ∑ i : ZMod L, (kpzLatticeGrad h i) ^ 2
theorem kpzQuasiPotential_def {L : ℕ} [NeZero L] (ν : ℝ) : kpzQuasiPotential (L := L) ν =
    fun h ↦ (ν / 2) * ∑ i : ZMod L, (kpzLatticeGrad h i) ^ 2 := (rfl)
@[simp, grind =] theorem kpzQuasiPotential_apply {L : ℕ} [NeZero L] (ν : ℝ) (h : ZMod L → ℝ) :
    kpzQuasiPotential ν h = (ν / 2) * ∑ i : ZMod L, (kpzLatticeGrad h i) ^ 2 := (rfl)

/-- Exact 1D lattice KPZ non-conservative driving force
$g_i[h] = \frac{\lambda}{6}((\nabla_i h)^2 + \nabla_i h\,\nabla_{i-1} h + (\nabla_{i-1} h)^2)$
(Section 7, lines 1431–1443). -/
noncomputable def kpzDriving {L : ℕ} (lam : ℝ) (h : ZMod L → ℝ) (i : ZMod L) : ℝ := (lam / 6) *
  (kpzLatticeGrad h i ^ 2 + kpzLatticeGrad h i * kpzLatticeGrad h (i - 1) +
    kpzLatticeGrad h (i - 1) ^ 2)
theorem kpzDriving_def {L : ℕ} (lam : ℝ) : kpzDriving (L := L) lam = fun h i ↦ (lam / 6) *
    (kpzLatticeGrad h i ^ 2 + kpzLatticeGrad h i * kpzLatticeGrad h (i - 1) +
      kpzLatticeGrad h (i - 1) ^ 2) := (rfl)
@[simp, grind =] theorem kpzDriving_apply {L : ℕ} (lam : ℝ) (h : ZMod L → ℝ) (i : ZMod L) :
    kpzDriving lam h i = (lam / 6) * (kpzLatticeGrad h i ^ 2 +
      kpzLatticeGrad h i * kpzLatticeGrad h (i - 1) + kpzLatticeGrad h (i - 1) ^ 2) := (rfl)

/-- Naive asymmetric lattice KPZ discretization
$g_i^{\mathrm{naive}}[h] = \frac{\lambda}{2} (\nabla_i h)^2$ (Section 7, line 1468). -/
noncomputable def naiveKpzDriving {L : ℕ} (lam : ℝ) (h : ZMod L → ℝ) (i : ZMod L) : ℝ :=
  (lam / 2) * (kpzLatticeGrad h i) ^ 2
theorem naiveKpzDriving_def {L : ℕ} (lam : ℝ) :
    naiveKpzDriving (L := L) lam = fun h i ↦ (lam / 2) * (kpzLatticeGrad h i) ^ 2 := (rfl)
@[simp, grind =] theorem naiveKpzDriving_apply {L : ℕ} (lam : ℝ) (h : ZMod L → ℝ) (i : ZMod L) :
    naiveKpzDriving lam h i = (lam / 2) * (kpzLatticeGrad h i) ^ 2 := (rfl)

/-- Distinctness $i + 1 \neq i$ on `ZMod L` when `2 ≤ L`. -/
theorem zmod_add_one_ne_self {L : ℕ} (hL : 2 ≤ L) (i : ZMod L) : i + 1 ≠ i := fun heq ↦ by
  have h1 : ((1 : ℕ) : ZMod L) = 0 := by simpa using add_eq_left.mp heq
  rw [ZMod.natCast_eq_zero_iff] at h1; exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by omega)
/-- Distinctness $i - 1 \neq i$ on `ZMod L` when `2 ≤ L`. -/
theorem zmod_sub_one_ne_self {L : ℕ} (hL : 2 ≤ L) (i : ZMod L) : i - 1 ≠ i := fun heq ↦
  zmod_add_one_ne_self hL (i - 1) (by simpa [sub_add_cancel] using heq.symm)
/-- Distinctness $i - 1 \neq i + 1$ on `ZMod L` when `3 ≤ L`. -/
theorem zmod_sub_one_ne_add_one {L : ℕ} (hL : 3 ≤ L) (i : ZMod L) : i - 1 ≠ i + 1 := fun heq ↦ by
  have h2 : ((2 : ℕ) : ZMod L) = 0 := by
    rw [Nat.cast_ofNat, show (2 : ZMod L) = (i + 1) - (i - 1) by ring, sub_eq_zero.mpr heq.symm]
  rw [ZMod.natCast_eq_zero_iff] at h2; exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)

private lemma hasDerivAt_kpzLatticeGrad_update {L : ℕ} (h : ZMod L → ℝ) (i k : ZMod L) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ kpzLatticeGrad (Function.update h i t) k)
      ((if k + 1 = i then (1 : ℝ) else 0) - (if k = i then (1 : ℝ) else 0)) t₀ := by
  have hupd (m : ZMod L) : HasDerivAt (fun t ↦ Function.update h i t m)
      (if m = i then (1 : ℝ) else 0) t₀ := by
    by_cases hm : m = i <;> simp [hm, hasDerivAt_id', hasDerivAt_const]
  simpa only [kpzLatticeGrad_apply] using (hupd (k + 1)).fun_sub (hupd k)

private lemma hasDerivAt_kpzQuasiPotential_update {L : ℕ} [NeZero L] (ν : ℝ) (h : ZMod L → ℝ)
    (i : ZMod L) : HasDerivAt (fun t ↦ kpzQuasiPotential ν (Function.update h i t))
      (ν * (kpzLatticeGrad h (i - 1) - kpzLatticeGrad h i)) (h i) := by
  have hsq (k : ZMod L) : HasDerivAt (fun t ↦ (kpzLatticeGrad (Function.update h i t) k) ^ 2)
      (2 * kpzLatticeGrad h k * ((if k + 1 = i then (1 : ℝ) else 0) -
        (if k = i then (1 : ℝ) else 0))) (h i) := by
    have hd := hasDerivAt_kpzLatticeGrad_update h i k (h i)
    simpa [pow_two, Function.update_eq_self, two_mul, add_mul, mul_add, mul_comm] using
      hd.fun_mul hd
  have hsum := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hsq k).const_mul (ν / 2)
  rw [show (∑ k : ZMod L, 2 * kpzLatticeGrad h k * ((if k + 1 = i then (1 : ℝ) else 0) -
      (if k = i then (1 : ℝ) else 0))) = 2 * (kpzLatticeGrad h (i - 1) - kpzLatticeGrad h i) by
    simp_rw [mul_assoc (2 : ℝ), ← Finset.mul_sum]; congr 1
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      eq_sub_iff_add_eq.symm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]] at hsum
  simp only [kpzQuasiPotential_apply] at hsum ⊢; convert hsum using 1; ring

/-- Exact partial $\partial_i \mathcal{H}[h] = \nu (\nabla_{i-1} h - \nabla_i h)$. -/
theorem coordPartial_kpzQuasiPotential {L : ℕ} [NeZero L] (ν : ℝ) (h : ZMod L → ℝ)
    (i : ZMod L) : coordPartial i (kpzQuasiPotential ν) h =
      ν * (kpzLatticeGrad h (i - 1) - kpzLatticeGrad h i) :=
  (coordPartial_eq_deriv_update _ _ _).trans (hasDerivAt_kpzQuasiPotential_update ν h i).deriv

/-- Discrete Laplacian form $\partial_i \mathcal{H}[h] = \nu (2 h_i - h_{i+1} - h_{i-1})$. -/
theorem coordPartial_kpzQuasiPotential_eq_laplacian {L : ℕ} [NeZero L] (ν : ℝ) (h : ZMod L → ℝ)
    (i : ZMod L) :
    coordPartial i (kpzQuasiPotential ν) h = ν * (2 * h i - h (i + 1) - h (i - 1)) := by
  rw [coordPartial_kpzQuasiPotential]; simp only [kpzLatticeGrad_apply, sub_add_cancel]; ring

private lemma hasDerivAt_kpzDriving_update {L : ℕ} (lam : ℝ) (h : ZMod L → ℝ) (i : ZMod L) :
    HasDerivAt (fun t ↦ kpzDriving lam (Function.update h i t) i)
      ((lam / 6) * (kpzLatticeGrad h (i - 1) - kpzLatticeGrad h i)) (h i) := by
  have hd1 := hasDerivAt_kpzLatticeGrad_update h i i (h i)
  have hd2 := hasDerivAt_kpzLatticeGrad_update h i (i - 1) (h i)
  refine ((((hd1.fun_mul hd1).fun_add (hd1.fun_mul hd2)).fun_add (hd2.fun_mul hd2)).const_mul
    (lam / 6) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp only [kpzDriving_apply, pow_two])).congr_deriv ?_
  simp only [Function.update_eq_self, sub_add_cancel]
  by_cases h1 : i + 1 = i
  · have h2 : i - 1 = i := sub_eq_of_eq_add h1.symm; simp [kpzLatticeGrad_apply, h1, h2]
  · simp only [h1, show i - 1 ≠ i from fun heq ↦ h1 (sub_eq_iff_eq_add.mp heq).symm,
      ↓reduceIte]; ring

/-- Diagonal partial $\partial_i g_i[h] = \frac{\lambda}{6} (\nabla_{i-1} h - \nabla_i h)$. -/
theorem coordPartial_kpzDriving_diag {L : ℕ} (lam : ℝ) (h : ZMod L → ℝ) (i : ZMod L) :
    coordPartial i (fun y ↦ kpzDriving lam y i) h =
      (lam / 6) * (kpzLatticeGrad h (i - 1) - kpzLatticeGrad h i) :=
  (coordPartial_eq_deriv_update _ _ _).trans (hasDerivAt_kpzDriving_update lam h i).deriv

/-- Orthogonality $\sum_i g_i[h]\,\partial_i\mathcal{H}[h] = 0$ (Sec. 7, line 1453) via
$(d_i^2 + d_i d_{i-1} + d_{i-1}^2)(d_{i-1} - d_i) = d_{i-1}^3 - d_i^3$. -/
theorem kpz_driving_orthogonal_grad_quasiPotential {L : ℕ} [NeZero L] (ν lam : ℝ)
    (h : ZMod L → ℝ) :
    ∑ i : ZMod L, kpzDriving lam h i * coordPartial i (kpzQuasiPotential ν) h = 0 := by
  simp_rw [show ∀ i, kpzDriving lam h i * coordPartial i (kpzQuasiPotential ν) h =
      (lam * ν / 6) * (kpzLatticeGrad h (i - 1) ^ 3 - kpzLatticeGrad h i ^ 3) from fun i ↦ by
        rw [kpzDriving_apply, coordPartial_kpzQuasiPotential]; ring,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [show (∑ i : ZMod L, kpzLatticeGrad h (i - 1) ^ 3) = ∑ i : ZMod L, kpzLatticeGrad h i ^ 3
      from Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) (fun i : ZMod L ↦ kpzLatticeGrad h i ^ 3),
    sub_self, mul_zero]

/-- Divergence-freeness $\sum_i \partial_i g_i[h] = 0$ (Section 7, line 1455). -/
theorem kpz_driving_div_free {L : ℕ} [NeZero L] (lam : ℝ) (h : ZMod L → ℝ) :
    ∑ i : ZMod L, coordPartial i (fun y ↦ kpzDriving lam y i) h = 0 := by
  simp_rw [coordPartial_kpzDriving_diag, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [show (∑ i : ZMod L, kpzLatticeGrad h (i - 1)) = ∑ i : ZMod L, kpzLatticeGrad h i from
    Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) _, sub_self, mul_zero]

/-- The 1D lattice KPZ system satisfies `StationaryDivergenceCondition` for all $L \ge 1$. -/
theorem kpz_stationaryDivergenceCondition {L : ℕ} [NeZero L] (ν lam T : ℝ) (h : ZMod L → ℝ) :
    StationaryDivergenceCondition (kpzQuasiPotential ν) (kpzDriving lam) T h := by
  rw [stationaryDivergenceCondition_iff, kpz_driving_div_free,
    kpz_driving_orthogonal_grad_quasiPotential, mul_zero]

private lemma kpzQuasiPotential_diff_hypotheses {L : ℕ} [NeZero L] (ν : ℝ) (h : ZMod L → ℝ) :
    (∀ (y : ZMod L → ℝ) i,
      DifferentiableAt ℝ (fun t ↦ kpzQuasiPotential ν (Function.update y i t)) (y i)) ∧
    (∀ i, DifferentiableAt ℝ
      (fun t ↦ coordPartial i (kpzQuasiPotential ν) (Function.update h i t)) (h i)) := by
  refine ⟨fun y i ↦ (hasDerivAt_kpzQuasiPotential_update ν y i).differentiableAt, fun i ↦ ?_⟩
  have hd (k : ZMod L) : DifferentiableAt ℝ (fun t ↦ Function.update h i t k) (h i) := by
    by_cases hk : k = i <;> simp [hk]
  simpa only [coordPartial_kpzQuasiPotential_eq_laplacian, Function.update_self] using
    ((((hasDerivAt_id' (h i)).differentiableAt.const_mul 2).fun_sub (hd _)).fun_sub
      (hd _)).const_mul ν

/-- Exact stationarity of $P_{\mathrm{st}}[h] = Z^{-1}\exp(-\mathcal{H}[h]/T)$ under the 1D
periodic lattice KPZ Fokker–Planck operator for all `T ≠ 0` and `Z ≠ 0`. -/
theorem kpz_fokkerPlanck_gibbs_eq_zero {L : ℕ} [NeZero L] (ν lam : ℝ) {T Z : ℝ} (hT : T ≠ 0)
    (hZ : Z ≠ 0) (h : ZMod L → ℝ) :
    fokkerPlanckOperator (langevinDrift (kpzQuasiPotential ν) (kpzDriving lam))
      (isotropicDiffusionMatrix (ZMod L) T) (gibbsDensity (kpzQuasiPotential ν) T Z) h = 0 := by
  obtain ⟨hH1, hH2⟩ := kpzQuasiPotential_diff_hypotheses ν h
  exact (isotropicFokkerPlanck_gibbs_eq_zero_iff hT hZ hH1 hH2
    (fun i ↦ (hasDerivAt_kpzDriving_update lam h i).differentiableAt)).mpr
    (kpz_stationaryDivergenceCondition ν lam T h)

/-- Spacetime gradient of the 1D periodic lattice KPZ quasi-potential
$\partial_{h_{n, i}} \mathcal{H}[h_n] = \nu (2 h_{n, i} - h_{n, i+1} - h_{n, i-1})$ indexed
through `e : Fin N × ZMod L ≃ Fin K`. -/
noncomputable def kpzSpacetimeGradH {K N L : ℕ} [NeZero L] (e : Fin N × ZMod L ≃ Fin K)
    (ν : ℝ) (h : Fin K → ℝ) (p : Fin K) : ℝ :=
  let (n, i) := e.symm p
  coordPartial i (kpzQuasiPotential ν) (fun j ↦ h (e (n, j)))

theorem kpzSpacetimeGradH_def {K N L : ℕ} [NeZero L] (e : Fin N × ZMod L ≃ Fin K) (ν : ℝ) :
    kpzSpacetimeGradH e ν = fun h p ↦
      let (n, i) := e.symm p
      coordPartial i (kpzQuasiPotential ν) (fun j ↦ h (e (n, j))) := (rfl)

@[simp, grind =] theorem kpzSpacetimeGradH_apply {K N L : ℕ} [NeZero L]
    (e : Fin N × ZMod L ≃ Fin K) (ν : ℝ) (h : Fin K → ℝ) (p : Fin K) :
    kpzSpacetimeGradH e ν h p =
      coordPartial (e.symm p).2 (kpzQuasiPotential ν) (fun j ↦ h (e ((e.symm p).1, j))) :=
  (rfl)

/-- Discrete spacetime Laplacian evaluation of `kpzSpacetimeGradH`. -/
theorem kpzSpacetimeGradH_eq_laplacian {K N L : ℕ} [NeZero L] (e : Fin N × ZMod L ≃ Fin K)
    (ν : ℝ) (h : Fin K → ℝ) (n : Fin N) (i : ZMod L) :
    kpzSpacetimeGradH e ν h (e (n, i)) =
      ν * (2 * h (e (n, i)) - h (e (n, i + 1)) - h (e (n, i - 1))) := by
  simp only [kpzSpacetimeGradH_apply, Equiv.symm_apply_apply,
    coordPartial_kpzQuasiPotential_eq_laplacian]

/-- Spacetime driving velocity $u_{n, i}(h) = \dot{h}_{n, i}(h) - g_i[h_n]$ indexed through
`e : Fin N × ZMod L ≃ Fin K`. -/
noncomputable def kpzSpacetimeU {K N L : ℕ} (e : Fin N × ZMod L ≃ Fin K)
    (lam : ℝ) (hDot : (Fin K → ℝ) → Fin N → ZMod L → ℝ) (h : Fin K → ℝ) (p : Fin K) : ℝ :=
  let (n, i) := e.symm p
  hDot h n i - kpzDriving lam (fun j ↦ h (e (n, j))) i

theorem kpzSpacetimeU_def {K N L : ℕ} (e : Fin N × ZMod L ≃ Fin K) (lam : ℝ)
    (hDot : (Fin K → ℝ) → Fin N → ZMod L → ℝ) :
    kpzSpacetimeU e lam hDot = fun h p ↦
      let (n, i) := e.symm p
      hDot h n i - kpzDriving lam (fun j ↦ h (e (n, j))) i := (rfl)

@[simp, grind =] theorem kpzSpacetimeU_apply {K N L : ℕ} (e : Fin N × ZMod L ≃ Fin K)
    (lam : ℝ) (hDot : (Fin K → ℝ) → Fin N → ZMod L → ℝ) (h : Fin K → ℝ) (p : Fin K) :
    kpzSpacetimeU e lam hDot h p =
      hDot h (e.symm p).1 (e.symm p).2 -
        kpzDriving lam (fun j ↦ h (e ((e.symm p).1, j))) (e.symm p).2 := (rfl)

private noncomputable def kpzSpacetimeGradHCLM {K N L : ℕ} (e : Fin N × ZMod L ≃ Fin K)
    (ν : ℝ) : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ContinuousLinearMap.pi fun p ↦
    let (n, i) := e.symm p
    ν • ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) p -
      ContinuousLinearMap.proj (R := ℝ) (e (n, i + 1)) -
      ContinuousLinearMap.proj (R := ℝ) (e (n, i - 1)))

private lemma kpzSpacetimeGradH_eq_clm {K N L : ℕ} [NeZero L] (e : Fin N × ZMod L ≃ Fin K)
    (ν : ℝ) (h : Fin K → ℝ) :
    kpzSpacetimeGradH e ν h = kpzSpacetimeGradHCLM e ν h := by
  ext p
  have hpe : e ((e.symm p).1, (e.symm p).2) = p := e.apply_symm_apply p
  simp only [kpzSpacetimeGradH_apply, coordPartial_kpzQuasiPotential_eq_laplacian,
    kpzSpacetimeGradHCLM, ContinuousLinearMap.pi_apply, smul_apply, sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [hpe]

private lemma kpzSpacetimeGradH_differentiableAt {K N L : ℕ} [NeZero L]
    (e : Fin N × ZMod L ≃ Fin K) (ν : ℝ) (h : Fin K → ℝ) (p : Fin K) :
    DifferentiableAt ℝ (fun v ↦ kpzSpacetimeGradH e ν v p) h := by
  simp_rw [kpzSpacetimeGradH_eq_clm]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) p).comp
    (kpzSpacetimeGradHCLM e ν)).differentiableAt

private lemma kpzSpacetimeGradH_fderiv {K N L : ℕ} [NeZero L]
    (e : Fin N × ZMod L ≃ Fin K) (ν : ℝ) (h : Fin K → ℝ) (a b : Fin K) :
    fderiv ℝ (fun v ↦ kpzSpacetimeGradH e ν v a) h (Pi.single b 1) =
      kpzSpacetimeGradHCLM e ν (Pi.single b 1) a := by
  simp_rw [kpzSpacetimeGradH_eq_clm]
  change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) a).comp
    (kpzSpacetimeGradHCLM e ν)) h (Pi.single b 1) = _
  rw [ContinuousLinearMap.fderiv]; rfl

private lemma kpzSpacetimeGradH_fderiv_differentiableAt {K N L : ℕ} [NeZero L]
    (e : Fin N × ZMod L ≃ Fin K) (ν : ℝ) (h : Fin K → ℝ) (a b : Fin K) :
    DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeGradH e ν y a) v (Pi.single b 1)) h := by
  simp_rw [kpzSpacetimeGradH_fderiv]; exact differentiableAt_const _

private lemma kpzSpacetimeGradH_schwarz {K N L : ℕ} [NeZero L]
    (e : Fin N × ZMod L ≃ Fin K) (ν : ℝ) (h : Fin K → ℝ) (a b c : Fin K) :
    fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeGradH e ν y a) v (Pi.single b 1)) h
        (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeGradH e ν y a) v (Pi.single c 1)) h
        (Pi.single b 1) := by
  simp_rw [kpzSpacetimeGradH_fderiv]; simp

/-- Causal KPZ modified FDR for the driving term ($n_1 > n_2$, Sec. 7, line 1460) derived in
discrete-time Berezin–Lebesgue path integrals. -/
theorem kpz_modified_fdr_driving_of_causal {K N L : ℕ} [NeZero L]
    (e : Fin N × ZMod L ≃ Fin K) (ν lam : ℝ) {T : ℝ} (hT : T ≠ 0)
    (hDot : (Fin K → ℝ) → Fin N → ZMod L → ℝ)
    (hDetEq : ∀ h, (corrSusyMat K (fun v p ↦
        kpzSpacetimeU e lam hDot v p + kpzSpacetimeGradH e ν v p) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K,
        (kpzSpacetimeU e lam hDot h p : ℂ) * (kpzSpacetimeGradH e ν h p : ℂ)) *
        (corrAdjSusyMat K 1 (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h).det)
    (hTri : ∀ h r q, (e.symm r).1.val < (e.symm q).1.val →
      corrAdjSusyMat K 1 (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h r q = 0)
    (hDet : ∀ h,
      (corrAdjSusyMat K 1 (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h).det ≠ 0)
    {n₁ n₂ : Fin N} (hlt : n₂.val < n₁.val) (i₁ i₂ : ZMod L)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ kpzSpacetimeU e lam hDot v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeU e lam hDot y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeU e lam hDot y a) v (Pi.single b 1)) h
          (Pi.single c 1) =
        fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeU e lam hDot y a) v (Pi.single c 1)) h
          (Pi.single b 1))
    (hk₁ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K (e (n₁, i₁)) h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (kpzSpacetimeU e lam hDot h q : ℂ)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hk₂ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K (e (n₁, i₁)) h k * hHatAlg K q h k)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hk₃ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K (e (n₁, i₁)) * grassmannGen K q)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hh₁ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K (e (n₁, i₁)) h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (kpzSpacetimeU e lam hDot h q : ℂ)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hh₂ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K (e (n₁, i₁)) h k * hHatAlg K q h k)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hh₃ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K (e (n₁, i₁)) * grassmannGen K q)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hHIBP : ∀ q r, IsHIBPAdmissible K (fun h k ↦
      (corrPs1DerivDisc K 1 T (kpzSpacetimeU e lam hDot)).cH r *
        ((hAlg K (e (n₁, i₁)) h k * grassmannGen K q) *
          corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hKIBP : ∀ q r, IsKIBPAdmissible K (fun h k ↦
      (corrPs1DerivDisc K 1 T (kpzSpacetimeU e lam hDot)).cK r h *
        ((hAlg K (e (n₁, i₁)) h k * grassmannGen K q) *
          corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k))) :
    pathExpectation K (corrSusyWeight K 1 T (fun v p ↦
        kpzSpacetimeU e lam hDot v p + kpzSpacetimeGradH e ν v p))
      (fun h k ↦ hAlg K (e (n₁, i₁)) h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        ((hDot h n₂ i₂ - kpzDriving lam (fun j ↦ h (e (n₂, j))) i₂ : ℝ) : ℂ)) =
      (T : ℂ) • pathExpectation K (corrSusyWeight K 1 T (fun v p ↦
          kpzSpacetimeU e lam hDot v p + kpzSpacetimeGradH e ν v p))
        (fun h k ↦ hAlg K (e (n₁, i₁)) h k * hHatAlg K (e (n₂, i₂)) h k) := by
  have hlt' : (e.symm (e (n₂, i₂))).1.val < (e.symm (e (n₁, i₁))).1.val := by
    simpa only [Equiv.symm_apply_apply] using hlt
  have hres := modified_fdr_driving_of_causal hT (fun p ↦ (e.symm p).1.val) hDetEq hTri hDet
    hlt' hu (kpzSpacetimeGradH_differentiableAt e ν) hu₂
    (kpzSpacetimeGradH_fderiv_differentiableAt e ν) hSchwarz_u
    (kpzSpacetimeGradH_schwarz e ν) hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP
  simpa only [kpzSpacetimeU_apply, Equiv.symm_apply_apply] using hres

/-- Causal KPZ modified FDR for the Laplacian term with exact $\nu$ ($n_1 > n_2$, line 1462)
derived in discrete-time Berezin–Lebesgue path integrals. -/
theorem kpz_modified_fdr_potential_of_causal {K N L : ℕ} [NeZero L]
    (e : Fin N × ZMod L ≃ Fin K) (ν lam : ℝ) {T : ℝ} (hT : T ≠ 0)
    (hDot : (Fin K → ℝ) → Fin N → ZMod L → ℝ)
    (hDetEq : ∀ h, (corrSusyMat K (fun v p ↦
        kpzSpacetimeU e lam hDot v p + kpzSpacetimeGradH e ν v p) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K,
        (kpzSpacetimeU e lam hDot h p : ℂ) * (kpzSpacetimeGradH e ν h p : ℂ)) *
        (corrAdjSusyMat K 1 (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h).det)
    (hTri : ∀ h r q, (e.symm r).1.val < (e.symm q).1.val →
      corrAdjSusyMat K 1 (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h r q = 0)
    (hDet : ∀ h,
      (corrAdjSusyMat K 1 (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h).det ≠ 0)
    {n₁ n₂ : Fin N} (hlt : n₂.val < n₁.val) (i₁ i₂ : ZMod L)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ kpzSpacetimeU e lam hDot v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeU e lam hDot y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeU e lam hDot y a) v (Pi.single b 1)) h
          (Pi.single c 1) =
        fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeU e lam hDot y a) v (Pi.single c 1)) h
          (Pi.single b 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K (e (n₁, i₁)) h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (kpzSpacetimeGradH e ν h (e (n₂, i₂)) : ℂ)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K (e (n₁, i₁)) h k * hHatAlg K (e (n₂, i₂)) h k)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hk₃ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K (e (n₁, i₁)) * grassmannGen K (e (n₂, i₂)))) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K (e (n₁, i₁)) h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (kpzSpacetimeGradH e ν h (e (n₂, i₂)) : ℂ)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K (e (n₁, i₁)) h k * hHatAlg K (e (n₂, i₂)) h k)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hh₃ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K (e (n₁, i₁)) * grassmannGen K (e (n₂, i₂)))) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦
      (corrPs2DerivDisc K T (kpzSpacetimeGradH e ν)).cH r *
        ((hAlg K (e (n₁, i₁)) h k * grassmannGen K (e (n₂, i₂))) *
          corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hKIBP : ∀ r, IsKIBPAdmissible K (fun h k ↦
      (corrPs2DerivDisc K T (kpzSpacetimeGradH e ν)).cK r h *
        ((hAlg K (e (n₁, i₁)) h k * grassmannGen K (e (n₂, i₂))) *
          corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k))) :
    pathExpectation K (corrSusyWeight K 1 T (fun v p ↦
        kpzSpacetimeU e lam hDot v p + kpzSpacetimeGradH e ν v p))
      (fun h k ↦ hAlg K (e (n₁, i₁)) h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        ((ν * (2 * h (e (n₂, i₂)) - h (e (n₂, i₂ + 1)) - h (e (n₂, i₂ - 1))) : ℝ) : ℂ)) =
      (T : ℂ) • pathExpectation K (corrSusyWeight K 1 T (fun v p ↦
          kpzSpacetimeU e lam hDot v p + kpzSpacetimeGradH e ν v p))
        (fun h k ↦ hAlg K (e (n₁, i₁)) h k * hHatAlg K (e (n₂, i₂)) h k) := by
  have hlt' : (e.symm (e (n₂, i₂))).1.val < (e.symm (e (n₁, i₁))).1.val := by
    simpa only [Equiv.symm_apply_apply] using hlt
  have hres := modified_fdr_potential_of_causal hT (fun p ↦ (e.symm p).1.val) hDetEq hTri hDet
    hlt' hu (kpzSpacetimeGradH_differentiableAt e ν) hu₂
    (kpzSpacetimeGradH_fderiv_differentiableAt e ν) hSchwarz_u
    (kpzSpacetimeGradH_schwarz e ν) hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP
  simpa only [kpzSpacetimeGradH_eq_laplacian] using hres

/-- Adjoint-weight causal KPZ modified FDR for the driving term ($n_1 > n_2$, Sec. 7, line 1460)
derived directly under `corrAdjSusyWeight` without requiring a forward-adjoint determinant match. -/
theorem kpz_adjoint_modified_fdr_driving_of_causal {K N L : ℕ} [NeZero L]
    (e : Fin N × ZMod L ≃ Fin K) (ν lam : ℝ) {T : ℝ} (hT : T ≠ 0)
    (hDot : (Fin K → ℝ) → Fin N → ZMod L → ℝ)
    (hTri : ∀ h r q, (e.symm r).1.val < (e.symm q).1.val →
      corrAdjSusyMat K 1 (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h r q = 0)
    (hDet : ∀ h,
      (corrAdjSusyMat K 1 (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h).det ≠ 0)
    {n₁ n₂ : Fin N} (hlt : n₂.val < n₁.val) (i₁ i₂ : ZMod L)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ kpzSpacetimeU e lam hDot v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeU e lam hDot y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeU e lam hDot y a) v (Pi.single b 1)) h
          (Pi.single c 1) =
        fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeU e lam hDot y a) v (Pi.single c 1)) h
          (Pi.single b 1))
    (hk₁ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K (e (n₁, i₁)) h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (∑ l : Fin K, ((1⁻¹ : Matrix (Fin K) (Fin K) ℝ) q l : ℂ) *
            (kpzSpacetimeU e lam hDot h l : ℂ))) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hk₂ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K (e (n₁, i₁)) h k * hHatAlg K q h k)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hk₃ : ∀ q h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K (e (n₁, i₁)) * grassmannGen K q)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hh₁ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K (e (n₁, i₁)) h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (∑ l : Fin K, ((1⁻¹ : Matrix (Fin K) (Fin K) ℝ) q l : ℂ) *
            (kpzSpacetimeU e lam hDot h l : ℂ))) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hh₂ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K (e (n₁, i₁)) h k * hHatAlg K q h k)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hh₃ : ∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K (e (n₁, i₁)) * grassmannGen K q)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hHIBP : ∀ q r, IsHIBPAdmissible K (fun h k ↦
      (corrPs1DerivDisc K 1 T (kpzSpacetimeU e lam hDot)).cH r *
        ((hAlg K (e (n₁, i₁)) h k * grassmannGen K q) *
          corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hKIBP : ∀ q r, IsKIBPAdmissible K (fun h k ↦
      (corrPs1DerivDisc K 1 T (kpzSpacetimeU e lam hDot)).cK r h *
        ((hAlg K (e (n₁, i₁)) h k * grassmannGen K q) *
          corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k))) :
    pathExpectation K (corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν))
      (fun h k ↦ hAlg K (e (n₁, i₁)) h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        ((hDot h n₂ i₂ - kpzDriving lam (fun j ↦ h (e (n₂, j))) i₂ : ℝ) : ℂ)) =
      (T : ℂ) • pathExpectation K
          (corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν))
        (fun h k ↦ hAlg K (e (n₁, i₁)) h k * hHatAlg K (e (n₂, i₂)) h k) := by
  have hlt' : ∀ p₂ : Fin K, (1 : Matrix (Fin K) (Fin K) ℝ) (e (n₂, i₂)) p₂ ≠ 0 →
      (e.symm p₂).1.val < (e.symm (e (n₁, i₁))).1.val := by
    intro p₂ hp
    rw [Matrix.one_apply] at hp
    split_ifs at hp with heq
    · subst heq; simpa only [Equiv.symm_apply_apply] using hlt
    · exact absurd rfl hp
  have hres := adjoint_modified_fdr_driving_of_causal (D := (1 : Matrix (Fin K) (Fin K) ℝ))
    Matrix.isSymm_one (by simp) hT (fun p ↦ (e.symm p).1.val) hTri hDet hlt' hu
    (kpzSpacetimeGradH_differentiableAt e ν) hu₂
    (kpzSpacetimeGradH_fderiv_differentiableAt e ν) hSchwarz_u
    (kpzSpacetimeGradH_schwarz e ν) hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP
  simpa only [kpzSpacetimeU_apply, Equiv.symm_apply_apply, Matrix.one_apply,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hres

/-- Adjoint-weight causal KPZ modified FDR for the Laplacian term with exact $\nu$ ($n_1 > n_2$,
line 1462) derived directly under `corrAdjSusyWeight`. -/
theorem kpz_adjoint_modified_fdr_potential_of_causal {K N L : ℕ} [NeZero L]
    (e : Fin N × ZMod L ≃ Fin K) (ν lam : ℝ) {T : ℝ} (hT : T ≠ 0)
    (hDot : (Fin K → ℝ) → Fin N → ZMod L → ℝ)
    (hTri : ∀ h r q, (e.symm r).1.val < (e.symm q).1.val →
      corrAdjSusyMat K 1 (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h r q = 0)
    (hDet : ∀ h,
      (corrAdjSusyMat K 1 (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h).det ≠ 0)
    {n₁ n₂ : Fin N} (hlt : n₂.val < n₁.val) (i₁ i₂ : ZMod L)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ kpzSpacetimeU e lam hDot v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeU e lam hDot y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeU e lam hDot y a) v (Pi.single b 1)) h
          (Pi.single c 1) =
        fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ kpzSpacetimeU e lam hDot y a) v (Pi.single c 1)) h
          (Pi.single b 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K (e (n₁, i₁)) h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (kpzSpacetimeGradH e ν h (e (n₂, i₂)) : ℂ)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K (e (n₁, i₁)) h k * hHatAlg K (e (n₂, i₂)) h k)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hk₃ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K (e (n₁, i₁)) * grassmannGen K (e (n₂, i₂)))) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K (e (n₁, i₁)) h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (kpzSpacetimeGradH e ν h (e (n₂, i₂)) : ℂ)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K (e (n₁, i₁)) h k * hHatAlg K (e (n₂, i₂)) h k)) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hh₃ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K (e (n₁, i₁)) * grassmannGen K (e (n₂, i₂)))) *
        corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦
      (corrPs2DerivDisc K T (kpzSpacetimeGradH e ν)).cH r *
        ((hAlg K (e (n₁, i₁)) h k * grassmannGen K (e (n₂, i₂))) *
          corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k)))
    (hKIBP : ∀ r, IsKIBPAdmissible K (fun h k ↦
      (corrPs2DerivDisc K T (kpzSpacetimeGradH e ν)).cK r h *
        ((hAlg K (e (n₁, i₁)) h k * grassmannGen K (e (n₂, i₂))) *
          corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν) h k))) :
    pathExpectation K (corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν))
      (fun h k ↦ hAlg K (e (n₁, i₁)) h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        ((ν * (2 * h (e (n₂, i₂)) - h (e (n₂, i₂ + 1)) - h (e (n₂, i₂ - 1))) : ℝ) : ℂ)) =
      (T : ℂ) • pathExpectation K
          (corrAdjSusyWeight K 1 T (kpzSpacetimeU e lam hDot) (kpzSpacetimeGradH e ν))
        (fun h k ↦ hAlg K (e (n₁, i₁)) h k * hHatAlg K (e (n₂, i₂)) h k) := by
  have hlt' : (e.symm (e (n₂, i₂))).1.val < (e.symm (e (n₁, i₁))).1.val := by
    simpa only [Equiv.symm_apply_apply] using hlt
  have hres := adjoint_modified_fdr_potential_of_causal (D := (1 : Matrix (Fin K) (Fin K) ℝ))
    Matrix.isSymm_one hT (fun p ↦ (e.symm p).1.val) hTri hDet hlt' hu
    (kpzSpacetimeGradH_differentiableAt e ν) hu₂
    (kpzSpacetimeGradH_fderiv_differentiableAt e ν) hSchwarz_u
    (kpzSpacetimeGradH_schwarz e ν) hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP
  simpa only [kpzSpacetimeGradH_eq_laplacian] using hres

private lemma hasDerivAt_naiveKpzDriving_update {L : ℕ} (lam : ℝ) (h : ZMod L → ℝ) (i : ZMod L) :
    HasDerivAt (fun t ↦ naiveKpzDriving lam (Function.update h i t) i)
      (-lam * kpzLatticeGrad h i) (h i) := by
  have hd := hasDerivAt_kpzLatticeGrad_update h i i (h i)
  refine ((hd.fun_mul hd).const_mul (lam / 2) |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp only [naiveKpzDriving_apply,
      pow_two])).congr_deriv ?_
  simp only [Function.update_eq_self]; by_cases h1 : i + 1 = i <;> simp [kpzLatticeGrad_apply, h1]
  ring

/-- Exact diagonal partial $\partial_i g_i^{\mathrm{naive}}[h] = -\lambda \nabla_i h$. -/
theorem coordPartial_naiveKpzDriving_diag {L : ℕ} (lam : ℝ) (h : ZMod L → ℝ)
    (i : ZMod L) :
    coordPartial i (fun y ↦ naiveKpzDriving lam y i) h = -lam * kpzLatticeGrad h i :=
  (coordPartial_eq_deriv_update _ _ _).trans (hasDerivAt_naiveKpzDriving_update lam h i).deriv

/-- Counterexample showing `naiveKpzDriving` fails `StationaryDivergenceCondition` on $L = 3$
at $h = ![0, 1, 0]$ whenever $\nu \neq 0, \lambda \neq 0, T \neq 0$ (Section 7, line 1468). -/
theorem naiveKpz_not_stationaryDivergenceCondition (ν lam T : ℝ) (hν : ν ≠ 0) (hlam : lam ≠ 0)
    (hT : T ≠ 0) : ¬ StationaryDivergenceCondition (kpzQuasiPotential (L := 3) ν)
      (naiveKpzDriving (L := 3) lam) T (![(0 : ℝ), 1, 0] : ZMod 3 → ℝ) := by
  let h : ZMod 3 → ℝ := ![0, 1, 0]; intro hstat
  have hstat' := (stationaryDivergenceCondition_iff _ _ _ _).mp hstat
  have hlhs : (∑ i : ZMod 3, coordPartial i (fun y ↦ naiveKpzDriving lam y i) h) = 0 := by
    simp_rw [coordPartial_naiveKpzDriving_diag, ← Finset.mul_sum, kpzLatticeGrad_apply,
      Finset.sum_sub_distrib, show (∑ x : ZMod 3, h (x + 1)) = ∑ x : ZMod 3, h x from
        Equiv.sum_comp (Equiv.addRight (1 : ZMod 3)) h, sub_self, mul_zero]
  have hrhs : (∑ i : ZMod 3, naiveKpzDriving lam h i * coordPartial i (kpzQuasiPotential ν) h) =
      lam * ν / 2 := by
    simp_rw [naiveKpzDriving_apply, coordPartial_kpzQuasiPotential, kpzLatticeGrad_apply]
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hz : (0 : ZMod 3) - 1 = 2 ∧ (1 : ZMod 3) - 1 = 0 ∧ (2 : ZMod 3) - 1 = 1 ∧
        (0 : ZMod 3) + 1 = 1 ∧ (1 : ZMod 3) + 1 = 2 ∧ (2 : ZMod 3) + 1 = 0 := by decide
    simp only [hz, show h 0 = 0 ∧ h 1 = 1 ∧ h 2 = 0 from ⟨rfl, rfl, rfl⟩]; ring
  rw [hlhs, hrhs] at hstat'
  exact div_ne_zero (mul_ne_zero hlam hν) (mul_ne_zero two_ne_zero hT)
    (by rw [show lam * ν / (2 * T) = 1 / T * (lam * ν / 2) by ring, ← hstat'])

/-- Non-stationarity of Gibbs density under `naiveKpzDriving` on `ZMod 3` at $h = ![0, 1, 0]$. -/
theorem naiveKpz_fokkerPlanck_gibbs_ne_zero (ν lam T Z : ℝ) (hν : ν ≠ 0) (hlam : lam ≠ 0)
    (hT : T ≠ 0) (hZ : Z ≠ 0) :
    fokkerPlanckOperator (langevinDrift (kpzQuasiPotential (L := 3) ν)
        (naiveKpzDriving (L := 3) lam))
      (isotropicDiffusionMatrix (ZMod 3) T) (gibbsDensity (kpzQuasiPotential (L := 3) ν) T Z)
      (![(0 : ℝ), 1, 0] : ZMod 3 → ℝ) ≠ 0 := by
  let h : ZMod 3 → ℝ := ![0, 1, 0]
  obtain ⟨hH1, hH2⟩ := kpzQuasiPotential_diff_hypotheses ν h
  exact fun hzero ↦ naiveKpz_not_stationaryDivergenceCondition ν lam T hν hlam hT
    ((isotropicFokkerPlanck_gibbs_eq_zero_iff hT hZ hH1 hH2
      (fun i ↦ (hasDerivAt_naiveKpzDriving_update lam h i).differentiableAt)).mp hzero)

/-- Canonical spacetime coordinate equivalence `Fin 2 × ZMod 3 ≃ Fin 6`. -/
def kpzFin6Equiv : Fin 2 × ZMod 3 ≃ Fin 6 where
  toFun p := ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.val_lt; omega⟩
  invFun k := (⟨k.val / 3, by omega⟩, (k.val % 3 : ℕ))
  left_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  right_inv k := by fin_cases k <;> decide

/-- Block upper-triangular coupling matrix $M$ on `Fin 2 × ZMod 3` (via `kpzFin6Equiv`)
representing the discrete-time step $w_{0,i} = h_{0,i} - h_{1,i}$, $w_{1,i} = h_{1,i}$. -/
def kpzWitnessM : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun r q ↦
    let (nr, ir) := kpzFin6Equiv.symm r
    let (nq, iq) := kpzFin6Equiv.symm q
    if ir = iq then (if nr = nq then 1 else if nr = 0 ∧ nq = 1 then -1 else 0) else 0

private def kpzWitnessMinv : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun r q ↦
    let (nr, ir) := kpzFin6Equiv.symm r
    let (nq, iq) := kpzFin6Equiv.symm q
    if ir = iq then (if nr = nq then 1 else if nr = 0 ∧ nq = 1 then 1 else 0) else 0

private lemma matCLM_kpzWitnessM_apply (h : Fin 6 → ℝ) (n : Fin 2) (i : ZMod 3) :
    matCLM kpzWitnessM h (kpzFin6Equiv (n, i)) =
      if n = 0 then h (kpzFin6Equiv (0, i)) - h (kpzFin6Equiv (1, i))
      else h (kpzFin6Equiv (1, i)) := by
  rw [matCLM_apply, ← kpzFin6Equiv.sum_comp, Fintype.sum_prod_type]
  simp only [kpzWitnessM, Matrix.of_apply, Equiv.symm_apply_apply]
  fin_cases n <;> simp [Fin.sum_univ_two]; ring

private lemma matCLM_kpzWitnessMinv_apply (w : Fin 6 → ℝ) (n : Fin 2) (i : ZMod 3) :
    matCLM kpzWitnessMinv w (kpzFin6Equiv (n, i)) =
      if n = 0 then w (kpzFin6Equiv (0, i)) + w (kpzFin6Equiv (1, i))
      else w (kpzFin6Equiv (1, i)) := by
  rw [matCLM_apply, ← kpzFin6Equiv.sum_comp, Fintype.sum_prod_type]
  simp only [kpzWitnessMinv, Matrix.of_apply, Equiv.symm_apply_apply]
  fin_cases n <;> simp [Fin.sum_univ_two]

private lemma kpzWitnessM_mul_inv : kpzWitnessM * kpzWitnessMinv = 1 := by
  ext r q
  obtain ⟨n, i, rfl⟩ : ∃ n i, kpzFin6Equiv (n, i) = r :=
    ⟨(kpzFin6Equiv.symm r).1, (kpzFin6Equiv.symm r).2, kpzFin6Equiv.apply_symm_apply r⟩
  have h1 := congrFun (matCLM_comp kpzWitnessM kpzWitnessMinv (Pi.single q 1))
    (kpzFin6Equiv (n, i))
  have h2 : matCLM (kpzWitnessM * kpzWitnessMinv) (Pi.single q 1) (kpzFin6Equiv (n, i)) =
      (kpzWitnessM * kpzWitnessMinv) (kpzFin6Equiv (n, i)) q := by
    simp [matCLM_apply, Pi.single_apply]
  rw [← h2, ← h1, matCLM_kpzWitnessM_apply]
  fin_cases n <;>
    simp [matCLM_kpzWitnessMinv_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

private lemma kpzWitnessMinv_mul : kpzWitnessMinv * kpzWitnessM = 1 := by
  ext r q
  obtain ⟨n, i, rfl⟩ : ∃ n i, kpzFin6Equiv (n, i) = r :=
    ⟨(kpzFin6Equiv.symm r).1, (kpzFin6Equiv.symm r).2, kpzFin6Equiv.apply_symm_apply r⟩
  have h1 := congrFun (matCLM_comp kpzWitnessMinv kpzWitnessM (Pi.single q 1))
    (kpzFin6Equiv (n, i))
  have h2 : matCLM (kpzWitnessMinv * kpzWitnessM) (Pi.single q 1) (kpzFin6Equiv (n, i)) =
      (kpzWitnessMinv * kpzWitnessM) (kpzFin6Equiv (n, i)) q := by
    simp [matCLM_apply, Pi.single_apply]
  rw [← h2, ← h1, matCLM_kpzWitnessMinv_apply]
  fin_cases n <;>
    simp [matCLM_kpzWitnessM_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

private lemma kpzWitness_tri (h : Fin 6 → ℝ) (r q : Fin 6)
    (hlt : (kpzFin6Equiv.symm r).1.val < (kpzFin6Equiv.symm q).1.val) :
    corrAdjSusyMat 6 1 (fun v p ↦ kpzSpacetimeGradH kpzFin6Equiv 2 v p - matCLM kpzWitnessM v p)
      (kpzSpacetimeGradH kpzFin6Equiv 2) h r q = 0 := by
  rw [unitAdj_mat_eq kpzWitnessM (kpzSpacetimeGradHCLM kpzFin6Equiv 2)
    (kpzSpacetimeGradH kpzFin6Equiv 2) (kpzSpacetimeGradH_eq_clm kpzFin6Equiv 2) h]
  simp only [Matrix.map_apply, Matrix.transpose_apply, kpzWitnessM, Matrix.of_apply,
    Complex.ofReal_eq_zero]
  have hnr : (kpzFin6Equiv.symm r).1 = 0 := by
    have := (kpzFin6Equiv.symm q).1.isLt; ext; omega
  have hnq : (kpzFin6Equiv.symm q).1 = 1 := by
    have := (kpzFin6Equiv.symm r).1.isLt; ext; omega
  simp [hnr, hnq]

private lemma kpzWitness_det_ne_zero (h : Fin 6 → ℝ) :
    (corrAdjSusyMat 6 1 (fun v p ↦ kpzSpacetimeGradH kpzFin6Equiv 2 v p - matCLM kpzWitnessM v p)
      (kpzSpacetimeGradH kpzFin6Equiv 2) h).det ≠ 0 :=
  unitAdj_det_ne_zero kpzWitnessM kpzWitnessMinv kpzWitnessM_mul_inv
    (kpzSpacetimeGradHCLM kpzFin6Equiv 2) (kpzSpacetimeGradH kpzFin6Equiv 2)
    (kpzSpacetimeGradH_eq_clm kpzFin6Equiv 2) h

private lemma kpzWitness_e11_row (a : Fin 6) :
    kpzWitnessMinv (kpzFin6Equiv (1, 1)) a = if a = kpzFin6Equiv (1, 1) then 1 else 0 := by
  obtain ⟨n, i, rfl⟩ : ∃ n i, kpzFin6Equiv (n, i) = a :=
    ⟨(kpzFin6Equiv.symm a).1, (kpzFin6Equiv.symm a).2, kpzFin6Equiv.apply_symm_apply a⟩
  simp only [kpzWitnessMinv, Matrix.of_apply, Equiv.symm_apply_apply,
    kpzFin6Equiv.apply_eq_iff_eq]
  by_cases hn : n = 1 <;> by_cases hi : i = 1 <;> simp [hn, hi, eq_comm]

private lemma kpzWitness_e11_sum (q : Fin 6 → ℂ) :
    (∑ a : Fin 6, ∑ s : Fin 6, q s * (kpzWitnessMinv (kpzFin6Equiv (1, 1)) a : ℂ) *
      (kpzWitnessMinv s a : ℂ)) = q (kpzFin6Equiv (0, 1)) + q (kpzFin6Equiv (1, 1)) := by
  have h0 (a : Fin 6) : (∑ s : Fin 6, q s * (kpzWitnessMinv (kpzFin6Equiv (1, 1)) a : ℂ) *
      (kpzWitnessMinv s a : ℂ)) =
      if a = kpzFin6Equiv (1, 1) then ∑ s : Fin 6, q s * (kpzWitnessMinv s a : ℂ) else 0 := by
    rw [kpzWitness_e11_row a]
    split_ifs <;> simp
  simp only [h0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← kpzFin6Equiv.sum_comp, Fintype.sum_prod_type]
  have h_eq (n : Fin 2) (i : ZMod 3) :
      (kpzWitnessMinv (kpzFin6Equiv (n, i)) (kpzFin6Equiv (1, 1)) : ℂ) =
        if i = 1 then 1 else 0 := by
    simp only [kpzWitnessMinv, Matrix.of_apply, Equiv.symm_apply_apply]
    by_cases hi : i = 1 <;> fin_cases n <;> simp [hi]
  simp only [Fin.sum_univ_two, h_eq, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma zmod3_sum (f : ZMod 3 → ℂ) : ∑ i : ZMod 3, f i = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- Unconditional $K = 6$ (`Fin 2 × ZMod 3`, $\nu = 2, T = 1$) Berezin–Lebesgue Gaussian
path-integral counterexample showing that the literal continuum formula
$\langle h_1 \partial_x^2 h_2 \rangle = T\langle h_1 \hat{h}_2 \rangle$ (line 1462, omitting
$-\nu$) disagrees with Eq. (18) / `kpz_adjoint_modified_fdr_potential_of_causal`, whereas the
$-\nu$-scaled discrete Laplacian identity holds with non-zero partition function $Z \neq 0$,
non-zero two-time covariance, and vanishing causal Grassmann correlator. -/
theorem kpz_literal_laplacian_fdr_counterexample :
    let e := kpzFin6Equiv
    let M := kpzWitnessM
    let gradH := kpzSpacetimeGradH e 2
    let u : (Fin 6 → ℝ) → Fin 6 → ℝ := fun h p ↦ gradH h p - ∑ q : Fin 6, M p q * h q
    let timeIdx : Fin 6 → ℕ := fun p ↦ (e.symm p).1.val
    let W := corrAdjSusyWeight 6 1 1 u gradH
    let p₁ := e (1, 1)
    let p₂ := e (0, 1)
    timeIdx p₂ < timeIdx p₁ ∧
    (∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat 6 1 u gradH h r q = 0) ∧
    (∀ h, (corrAdjSusyMat 6 1 u gradH h).det ≠ 0) ∧
    pathExpectation 6 W 1 ≠ 0 ∧
    (pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * hAlg 6 p₂ h k) ≠
      pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k) *
        pathExpectation 6 W (fun h k ↦ hAlg 6 p₂ h k)) ∧
    (grassmannConjGen 6 p₁ * grassmannGen 6 p₂ ≠ 0 ∧
      pathExpectation 6 W (fun _ _ ↦ grassmannConjGen 6 p₁ * grassmannGen 6 p₂) = 0) ∧
    (pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra 6)
        (((2 : ℝ) * (2 * h (e (0, 1)) - h (e (0, 1 + 1)) - h (e (0, 1 - 1))) : ℝ) : ℂ)) =
      (1 : ℝ) • pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * hHatAlg 6 p₂ h k) ∧
      pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra 6)
        (((2 : ℝ) * (2 * h (e (0, 1)) - h (e (0, 1 + 1)) - h (e (0, 1 - 1))) : ℝ) : ℂ)) ≠ 0) ∧
    pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra 6)
        ((h (e (0, 1 + 1)) - 2 * h (e (0, 1)) + h (e (0, 1 - 1)) : ℝ) : ℂ)) ≠
      (1 : ℝ) • pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * hHatAlg 6 p₂ h k) := by
  intro e M gradH u timeIdx W p₁ p₂
  let Lgrad := kpzSpacetimeGradHCLM e 2
  have hgradH : ∀ h, gradH h = Lgrad h := kpzSpacetimeGradH_eq_clm e 2
  let LuCLM : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := Lgrad - matCLM M
  have hu_mat : u = fun h p ↦ gradH h p - matCLM M h p :=
    funext fun h ↦ funext fun p ↦ by simp [u, matCLM_apply]
  have hu_clm : u = fun h p ↦ LuCLM h p := by
    ext h p; rw [hu_mat]; simp [LuCLM, hgradH h, sub_apply]
  have hW_eq : W = corrAdjSusyWeight 6 1 1 (fun h p ↦ gradH h p - matCLM M h p) gradH := by
    simp only [W, hu_mat]
  have hlt : timeIdx p₂ < timeIdx p₁ := by
    simp only [timeIdx, p₁, p₂, Equiv.symm_apply_apply]; decide
  have hTri : ∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat 6 1 u gradH h r q = 0 := by
    intro h r q hlt'; rw [hu_mat]; exact kpzWitness_tri h r q hlt'
  have hDet : ∀ h, (corrAdjSusyMat 6 1 u gradH h).det ≠ 0 := fun h ↦ by
    rw [hu_mat]; exact kpzWitness_det_ne_zero h
  let hDot : (Fin 6 → ℝ) → Fin 2 → ZMod 3 → ℝ := fun h n i ↦
    u h (e (n, i)) + kpzDriving 6 (fun j ↦ h (e (n, j))) i
  have hu_eq : kpzSpacetimeU e 6 hDot = u := by
    ext h p; simp only [kpzSpacetimeU_apply, hDot, e.apply_symm_apply]; ring
  have hZ_ne : pathExpectation 6 W 1 ≠ 0 := by
    rw [hW_eq]
    change pathExpectation 6 _ (fun h _ ↦ algebraMap ℂ (ComplexGrassmannAlgebra 6) ((1 : ℂ))) ≠ 0
    exact unitAdj_quad_ne_zero M kpzWitnessMinv kpzWitnessM_mul_inv kpzWitnessMinv_mul Lgrad gradH
      hgradH p₁ (fun _ ↦ 1) 1 0 (fun _ ↦ by simp) (by simp)
  have hcov_ne : pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * hAlg 6 p₂ h k) ≠
      pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k) *
        pathExpectation 6 W (fun h k ↦ hAlg 6 p₂ h k) := by
    rw [hW_eq, unitAdj_odd_h_eq_zero M Lgrad gradH hgradH p₁,
      unitAdj_odd_h_eq_zero M Lgrad gradH hgradH p₂, mul_zero]
    have hprod_ne := unitAdj_quad_ne_zero M kpzWitnessMinv kpzWitnessM_mul_inv
      kpzWitnessMinv_mul Lgrad gradH hgradH p₁ (fun h ↦ (h p₁ : ℂ) * (h p₂ : ℂ)) 0
      (Pi.single p₂ 1) (fun h ↦ by simp [Pi.single_apply, ite_mul, Finset.sum_ite_eq']) (by
        dsimp only [p₁, p₂, e]; rw [kpzWitness_e11_sum]
        simp [show kpzFin6Equiv (1, 1) ≠ kpzFin6Equiv (0, 1) by decide])
    simpa only [hAlg_def, ← map_mul] using hprod_ne
  have hgrass_vanish : pathExpectation 6 W (fun _ _ ↦ grassmannConjGen 6 p₁ * grassmannGen 6 p₂) =
      0 :=
    adjoint_causal_grassmann_eq_zero 1 1 u gradH timeIdx hTri hDet hlt
  have hu_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h := fun h p ↦ by
    rw [hu_clm]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) p).comp
      LuCLM).differentiableAt
  have hu_fd (h : Fin 6 → ℝ) (a b : Fin 6) :
      fderiv ℝ (fun v ↦ u v a) h (Pi.single b 1) = LuCLM (Pi.single b 1) a := by
    simp_rw [hu_clm]
    change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) a).comp
      LuCLM) h (Pi.single b 1) = _
    rw [ContinuousLinearMap.fderiv]; rfl
  have hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h :=
    fun h a b ↦ by simp_rw [hu_fd _ a b]; exact differentiableAt_const _
  have hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1) :=
    fun h a b c ↦ by simp [hu_fd]
  have hg_int := unitAdj_scalar_int M kpzWitnessMinv kpzWitnessM_mul_inv kpzWitnessMinv_mul Lgrad
    gradH hgradH (fun h ↦ (h p₁ : ℂ) * (gradH h p₂ : ℂ))
    ((Complex.continuous_ofReal.comp (continuous_apply p₁)).mul
      (Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun h ↦
        (kpzSpacetimeGradH_differentiableAt e 2 h p₂).continuousAt)))
    (C := ‖Lgrad‖ + 1) fun h ↦ by
      have heqg := congrFun (hgradH h) p₂; rw [heqg]; exact finK_clm_quad_bd Lgrad p₁ p₂ h
  have hhat := unitAdj_hat_int M kpzWitnessMinv kpzWitnessM_mul_inv kpzWitnessMinv_mul Lgrad gradH
    hgradH p₁ p₂
  have hgrass := unitAdj_grass_int M kpzWitnessMinv kpzWitnessM_mul_inv kpzWitnessMinv_mul Lgrad
    gradH hgradH p₁ p₂
  have hhibp := unitAdj_hibp M kpzWitnessMinv kpzWitnessM_mul_inv kpzWitnessMinv_mul Lgrad gradH
    hgradH p₁ p₂
  have hD_pos : ∀ v : Fin 6 → ℝ, (1 : ℝ) * ∑ p : Fin 6, (v p) ^ 2 ≤
      ∑ p : Fin 6, ∑ q' : Fin 6, (1 : Matrix (Fin 6) (Fin 6) ℝ) p q' * v p * v q' := fun v ↦ by
    simp only [one_mul, Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, ← sq, le_refl]
  have hcorr : pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 6)
          (((2 : ℝ) * (2 * h (e (0, 1)) - h (e (0, 1 + 1)) - h (e (0, 1 - 1))) : ℝ) : ℂ)) =
      (1 : ℝ) • pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * hHatAlg 6 p₂ h k) := by
    have hraw := kpz_adjoint_modified_fdr_potential_of_causal e 2 6 one_ne_zero hDot
      (fun h r q' hlt' ↦ by rw [hu_eq]; exact hTri h r q' hlt')
      (fun h ↦ by rw [hu_eq]; exact hDet h)
      (n₁ := 1) (n₂ := 0) (by decide) 1 1
      (fun h p ↦ by rw [hu_eq]; exact hu_diff h p)
      (fun h a b ↦ by rw [hu_eq]; exact hu₂ h a b)
      (fun h a b c ↦ by rw [hu_eq]; exact hSchwarz_u h a b c)
      (fun h ↦ by rw [hu_eq, hu_mat]; simpa only [hAlg_def, ← map_mul] using hg_int.1 h)
      (fun h ↦ by rw [hu_eq, hu_mat]; simpa only [Complex.ofReal_one] using hhat.1 h)
      (fun h ↦ by rw [hu_eq, hu_mat]; simpa only [Complex.ofReal_one] using hgrass.1 h)
      (by rw [hu_eq, hu_mat]; simpa only [hAlg_def, ← map_mul] using hg_int.2)
      (by rw [hu_eq, hu_mat]; simpa only [Complex.ofReal_one] using hhat.2)
      (by rw [hu_eq, hu_mat]; simpa only [Complex.ofReal_one] using hgrass.2)
      (fun r ↦ by
        rw [hu_eq, hu_mat]
        simpa only [corrPs2DerivDisc_cH, Complex.ofReal_one] using hhibp r)
      (fun r ↦ ps2_kibp_adj Matrix.isSymm_one one_pos one_pos hD_pos _ gradH p₁ p₂ r)
    rw [hu_eq] at hraw; dsimp only [W, gradH, p₁, p₂]
    simpa only [Complex.ofReal_one, one_smul] using hraw
  have hcorr_ne : pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 6)
          (((2 : ℝ) * (2 * h (e (0, 1)) - h (e (0, 1 + 1)) - h (e (0, 1 - 1))) : ℝ) : ℂ)) ≠
      0 := by
    let qg : Fin 6 → ℂ := fun s ↦
      if s = e (0, 1) then 4 else if s = e (0, 2) then -2 else if s = e (0, 0) then -2 else 0
    have hz : (1 : ZMod 3) + 1 = 2 ∧ (1 : ZMod 3) - 1 = 0 := by decide
    have hP : ∀ h : Fin 6 → ℝ, ((h p₁ : ℂ) * (((2 : ℝ) *
          (2 * h (e (0, 1)) - h (e (0, 1 + 1)) - h (e (0, 1 - 1))) : ℝ) : ℂ)) =
        0 + (h p₁ : ℂ) * ∑ s : Fin 6, qg s * (h s : ℂ) := fun h ↦ by
      rw [← kpzFin6Equiv.sum_comp, Fintype.sum_prod_type]
      dsimp only [e, qg]; rw [hz.1, hz.2]
      simp only [Fin.sum_univ_two, zmod3_sum, kpzFin6Equiv.apply_eq_iff_eq, Prod.mk.injEq]
      rw [zero_add]; congr 1
      simp [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
        show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]; ring
    have hres : (0 : ℂ) + 2 * ∑ a : Fin 6, ∑ s : Fin 6, qg s * (kpzWitnessMinv p₁ a : ℂ) *
        (kpzWitnessMinv s a : ℂ) ≠ 0 := by
      dsimp only [p₁]; rw [kpzWitness_e11_sum]
      have h10 : kpzFin6Equiv (1, 1) ≠ kpzFin6Equiv (0, 1) := by decide
      have h12 : kpzFin6Equiv (1, 1) ≠ kpzFin6Equiv (0, 2) := by decide
      have h10' : kpzFin6Equiv (1, 1) ≠ kpzFin6Equiv (0, 0) := by decide
      dsimp only [qg, e]; simp [h10, h12, h10']
    rw [hW_eq]
    simpa only [hAlg_def, ← map_mul] using unitAdj_quad_ne_zero M kpzWitnessMinv
      kpzWitnessM_mul_inv kpzWitnessMinv_mul Lgrad gradH hgradH p₁ _ 0 qg hP hres
  refine ⟨hlt, hTri, hDet, hZ_ne, hcov_ne,
    ⟨grassmannConjGen_mul_grassmannGen_ne_zero p₁ p₂, hgrass_vanish⟩, ⟨hcorr, hcorr_ne⟩, ?_⟩
  intro heq
  have hscaled : pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 6)
          (((2 : ℝ) * (2 * h (e (0, 1)) - h (e (0, 1 + 1)) - h (e (0, 1 - 1))) : ℝ) : ℂ)) =
      (-2 : ℂ) * pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 6)
          ((h (e (0, 1 + 1)) - 2 * h (e (0, 1)) + h (e (0, 1 - 1)) : ℝ) : ℂ)) := by
    rw [← pathExpectation_const_smul]
    refine congrArg (pathExpectation 6 W) (funext fun h ↦ funext fun k ↦ ?_)
    rw [← mul_smul_comm, Algebra.smul_def, ← map_mul]
    congr 2; push_cast; ring
  have hcontr : (3 : ℂ) * pathExpectation 6 W
      (fun h k ↦ hAlg 6 p₁ h k * hHatAlg 6 p₂ h k) = 0 := by
    have h1 := hcorr.symm.trans hscaled
    rw [heq] at h1
    rw [Complex.real_smul, Complex.ofReal_one, one_mul] at h1
    rw [show (3 : ℂ) = 1 + 2 by norm_num, add_mul, one_mul]
    nth_rw 1 [h1]; ring
  have hhat_ne : pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * hHatAlg 6 p₂ h k) ≠ 0 := by
    have h1 : (1 : ℝ) • pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * hHatAlg 6 p₂ h k) ≠ 0 := by
      rwa [← hcorr]
    simpa only [Complex.real_smul, Complex.ofReal_one, one_mul] using h1
  exact mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) hhat_ne hcontr

/-- Non-degenerate $K = 6$ (`Fin 2 × ZMod 3`, $\lambda = 6, T = 1$) Berezin–Lebesgue Gaussian
path-integral witness instantiating `kpz_adjoint_modified_fdr_driving_of_causal` with non-zero
partition function $Z \neq 0$, non-zero two-time covariance, vanishing causal Grassmann correlator
for non-zero Grassmann fields, and non-zero FDR terms. -/
theorem kpz_modified_fdr_driving_stochastic_witness :
    let e := kpzFin6Equiv
    let M := kpzWitnessM
    let gradH := kpzSpacetimeGradH e 2
    let hDot : (Fin 6 → ℝ) → Fin 2 → ZMod 3 → ℝ := fun h n i ↦
      (gradH h (e (n, i)) - ∑ q : Fin 6, M (e (n, i)) q * h q) +
        kpzDriving 6 (fun j ↦ h (e (n, j))) i
    let u := kpzSpacetimeU e 6 hDot
    let timeIdx : Fin 6 → ℕ := fun p ↦ (e.symm p).1.val
    let W := corrAdjSusyWeight 6 1 1 u gradH
    let p₁ := e (1, 1)
    let p₂ := e (0, 1)
    timeIdx p₂ < timeIdx p₁ ∧
    (∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat 6 1 u gradH h r q = 0) ∧
    (∀ h, (corrAdjSusyMat 6 1 u gradH h).det ≠ 0) ∧
    pathExpectation 6 W 1 ≠ 0 ∧
    (pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * hAlg 6 p₂ h k) ≠
      pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k) *
        pathExpectation 6 W (fun h k ↦ hAlg 6 p₂ h k)) ∧
    (grassmannConjGen 6 p₁ * grassmannGen 6 p₂ ≠ 0 ∧
      pathExpectation 6 W (fun _ _ ↦ grassmannConjGen 6 p₁ * grassmannGen 6 p₂) = 0) ∧
    (pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra 6)
        ((hDot h 0 1 - kpzDriving 6 (fun j ↦ h (e (0, j))) 1 : ℝ) : ℂ)) =
      (1 : ℝ) • pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * hHatAlg 6 p₂ h k) ∧
      pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra 6)
        ((hDot h 0 1 - kpzDriving 6 (fun j ↦ h (e (0, j))) 1 : ℝ) : ℂ)) ≠ 0) := by
  intro e M gradH hDot u timeIdx W p₁ p₂
  let Lgrad := kpzSpacetimeGradHCLM e 2
  have hgradH : ∀ h, gradH h = Lgrad h := kpzSpacetimeGradH_eq_clm e 2
  let LuCLM : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := Lgrad - matCLM M
  have hu_eq : u = fun h p ↦ gradH h p - matCLM M h p := by
    ext h p; simp only [u, kpzSpacetimeU_apply, hDot, e.apply_symm_apply, matCLM_apply]; ring
  have hu_clm : u = fun h p ↦ LuCLM h p := by
    ext h p; rw [hu_eq]; simp [LuCLM, hgradH h, sub_apply]
  have hW_eq : W = corrAdjSusyWeight 6 1 1 (fun h p ↦ gradH h p - matCLM M h p) gradH := by
    simp only [W, hu_eq]
  have hlt : timeIdx p₂ < timeIdx p₁ := by
    simp only [timeIdx, p₁, p₂, Equiv.symm_apply_apply]; decide
  have hTri : ∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat 6 1 u gradH h r q = 0 := by
    intro h r q hlt'; rw [hu_eq]; exact kpzWitness_tri h r q hlt'
  have hDet : ∀ h, (corrAdjSusyMat 6 1 u gradH h).det ≠ 0 := fun h ↦ by
    rw [hu_eq]; exact kpzWitness_det_ne_zero h
  have hZ_ne : pathExpectation 6 W 1 ≠ 0 := by
    rw [hW_eq]
    change pathExpectation 6 _ (fun h _ ↦ algebraMap ℂ (ComplexGrassmannAlgebra 6) ((1 : ℂ))) ≠ 0
    exact unitAdj_quad_ne_zero M kpzWitnessMinv kpzWitnessM_mul_inv kpzWitnessMinv_mul Lgrad gradH
      hgradH p₁ (fun _ ↦ 1) 1 0 (fun _ ↦ by simp) (by simp)
  have hcov_ne : pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * hAlg 6 p₂ h k) ≠
      pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k) *
        pathExpectation 6 W (fun h k ↦ hAlg 6 p₂ h k) := by
    rw [hW_eq, unitAdj_odd_h_eq_zero M Lgrad gradH hgradH p₁,
      unitAdj_odd_h_eq_zero M Lgrad gradH hgradH p₂, mul_zero]
    have hprod_ne := unitAdj_quad_ne_zero M kpzWitnessMinv kpzWitnessM_mul_inv
      kpzWitnessMinv_mul Lgrad gradH hgradH p₁ (fun h ↦ (h p₁ : ℂ) * (h p₂ : ℂ)) 0
      (Pi.single p₂ 1) (fun h ↦ by simp [Pi.single_apply, ite_mul, Finset.sum_ite_eq']) (by
        dsimp only [p₁, p₂, e]; rw [kpzWitness_e11_sum]
        simp [show kpzFin6Equiv (1, 1) ≠ kpzFin6Equiv (0, 1) by decide])
    simpa only [hAlg_def, ← map_mul] using hprod_ne
  have hgrass_vanish : pathExpectation 6 W (fun _ _ ↦ grassmannConjGen 6 p₁ * grassmannGen 6 p₂) =
      0 :=
    adjoint_causal_grassmann_eq_zero 1 1 u gradH timeIdx hTri hDet hlt
  have hu_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h := fun h p ↦ by
    rw [hu_clm]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) p).comp
      LuCLM).differentiableAt
  have hu_fd (h : Fin 6 → ℝ) (a b : Fin 6) :
      fderiv ℝ (fun v ↦ u v a) h (Pi.single b 1) = LuCLM (Pi.single b 1) a := by
    simp_rw [hu_clm]
    change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) a).comp
      LuCLM) h (Pi.single b 1) = _
    rw [ContinuousLinearMap.fderiv]; rfl
  have hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h :=
    fun h a b ↦ by simp_rw [hu_fd _ a b]; exact differentiableAt_const _
  have hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1) :=
    fun h a b c ↦ by simp [hu_fd]
  have hsum_fn : ∀ q h, (∑ l : Fin 6, ((1⁻¹ : Matrix (Fin 6) (Fin 6) ℝ) q l : ℂ) *
        ((gradH h l - matCLM M h l : ℝ) : ℂ)) = (LuCLM h q : ℂ) := fun q h ↦ by
    simp only [inv_one, Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    exact congrArg Complex.ofReal
      ((congrFun (congrFun hu_eq h) q).symm.trans (congrFun (congrFun hu_clm h) q))
  have hu_int (q : Fin 6) := unitAdj_scalar_int M kpzWitnessMinv kpzWitnessM_mul_inv
    kpzWitnessMinv_mul Lgrad gradH hgradH (fun h ↦ (h p₁ : ℂ) *
      ∑ l : Fin 6, ((1⁻¹ : Matrix (Fin 6) (Fin 6) ℝ) q l : ℂ) *
        ((gradH h l - matCLM M h l : ℝ) : ℂ))
    (by
      have hc : Continuous (fun h : Fin 6 → ℝ ↦ (h p₁ : ℂ) * (LuCLM h q : ℂ)) :=
        (Complex.continuous_ofReal.comp (continuous_apply p₁)).mul
          (Complex.continuous_ofReal.comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) q).comp
              LuCLM).continuous)
      exact hc.congr fun h ↦ by rw [hsum_fn q h])
    (C := ‖LuCLM‖ + 1) fun h ↦ by rw [hsum_fn q h]; exact finK_clm_quad_bd LuCLM p₁ q h
  have hhat (q : Fin 6) := unitAdj_hat_int M kpzWitnessMinv kpzWitnessM_mul_inv kpzWitnessMinv_mul
    Lgrad gradH hgradH p₁ q
  have hgrass (q : Fin 6) := unitAdj_grass_int M kpzWitnessMinv kpzWitnessM_mul_inv
    kpzWitnessMinv_mul Lgrad gradH hgradH p₁ q
  have hhibp (q r : Fin 6) := unitAdj_hibp M kpzWitnessMinv kpzWitnessM_mul_inv
    kpzWitnessMinv_mul Lgrad gradH hgradH p₁ q r
  have hD_pos : ∀ v : Fin 6 → ℝ, (1 : ℝ) * ∑ p : Fin 6, (v p) ^ 2 ≤
      ∑ p : Fin 6, ∑ q' : Fin 6, (1 : Matrix (Fin 6) (Fin 6) ℝ) p q' * v p * v q' := fun v ↦ by
    simp only [one_mul, Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, ← sq, le_refl]
  have hfdr : pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 6)
          ((hDot h 0 1 - kpzDriving 6 (fun j ↦ h (e (0, j))) 1 : ℝ) : ℂ)) =
      (1 : ℝ) • pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k * hHatAlg 6 p₂ h k) := by
    have hu_eq' : kpzSpacetimeU e 6 hDot = fun h p ↦ gradH h p - matCLM M h p := hu_eq
    have hraw := kpz_adjoint_modified_fdr_driving_of_causal e 2 6 one_ne_zero hDot hTri hDet
      (n₁ := 1) (n₂ := 0) (by decide) 1 1 hu_diff hu₂ hSchwarz_u
      (fun q h ↦ by rw [hu_eq']; simpa only [hAlg_def, ← map_mul] using (hu_int q).1 h)
      (fun q h ↦ by rw [hu_eq']; simpa only [Complex.ofReal_one] using (hhat q).1 h)
      (fun q h ↦ by rw [hu_eq']; simpa only [Complex.ofReal_one] using (hgrass q).1 h)
      (fun q ↦ by rw [hu_eq']; simpa only [hAlg_def, ← map_mul] using (hu_int q).2)
      (fun q ↦ by rw [hu_eq']; simpa only [Complex.ofReal_one] using (hhat q).2)
      (fun q ↦ by rw [hu_eq']; simpa only [Complex.ofReal_one] using (hgrass q).2)
      (fun q r ↦ by
        rw [hu_eq']
        simpa only [corrPs1DerivDisc_cH, Complex.ofReal_one] using hhibp q r)
      (fun q r ↦ ps1_kibp_adj Matrix.isSymm_one one_pos one_pos hD_pos u gradH p₁ q r)
    dsimp only [W, u, gradH, p₁, p₂]
    simpa only [Complex.ofReal_one, one_smul] using hraw
  have hfdr_ne : pathExpectation 6 W (fun h k ↦ hAlg 6 p₁ h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 6)
          ((hDot h 0 1 - kpzDriving 6 (fun j ↦ h (e (0, j))) 1 : ℝ) : ℂ)) ≠ 0 := by
    let qu : Fin 6 → ℂ := fun s ↦
      if s = e (0, 1) then 3 else if s = e (0, 2) then -2 else if s = e (0, 0) then -2
      else if s = e (1, 1) then 1 else 0
    have hz : (1 : ZMod 3) + 1 = 2 ∧ (1 : ZMod 3) - 1 = 0 := by decide
    have hP : ∀ h : Fin 6 → ℝ, ((h p₁ : ℂ) *
          ((hDot h 0 1 - kpzDriving 6 (fun j ↦ h (e (0, j))) 1 : ℝ) : ℂ)) =
        0 + (h p₁ : ℂ) * ∑ s : Fin 6, qu s * (h s : ℂ) := fun h ↦ by
      have hu_p2 : hDot h 0 1 - kpzDriving 6 (fun j ↦ h (e (0, j))) 1 = u h p₂ := by
        dsimp only [p₂]; simp only [u, kpzSpacetimeU_apply, Equiv.symm_apply_apply]
      rw [hu_p2, hu_eq]; dsimp only
      have hM01 : matCLM M h p₂ = h (e (0, 1)) - h (e (1, 1)) := by
        dsimp only [p₂, M, e]; simpa using matCLM_kpzWitnessM_apply h 0 1
      have hg01 : gradH h p₂ = 2 * (2 * h (e (0, 1)) - h (e (0, 2)) - h (e (0, 0))) := by
        have hg := kpzSpacetimeGradH_eq_laplacian e 2 h 0 1
        rwa [hz.1, hz.2] at hg
      rw [hM01, hg01, ← kpzFin6Equiv.sum_comp, Fintype.sum_prod_type]
      dsimp only [e, qu]
      simp only [Fin.sum_univ_two, zmod3_sum, kpzFin6Equiv.apply_eq_iff_eq, Prod.mk.injEq]
      rw [zero_add]; congr 1
      simp [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
        show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]; ring
    have hres : (0 : ℂ) + 2 * ∑ a : Fin 6, ∑ s : Fin 6, qu s * (kpzWitnessMinv p₁ a : ℂ) *
        (kpzWitnessMinv s a : ℂ) ≠ 0 := by
      dsimp only [p₁]; rw [kpzWitness_e11_sum]
      have h10 : kpzFin6Equiv (1, 1) ≠ kpzFin6Equiv (0, 1) := by decide
      have h12 : kpzFin6Equiv (1, 1) ≠ kpzFin6Equiv (0, 2) := by decide
      have h10' : kpzFin6Equiv (1, 1) ≠ kpzFin6Equiv (0, 0) := by decide
      dsimp only [qu, e]; simp [h10, h12, h10']; norm_num
    rw [hW_eq]
    simpa only [hAlg_def, ← map_mul] using unitAdj_quad_ne_zero M kpzWitnessMinv
      kpzWitnessM_mul_inv kpzWitnessMinv_mul Lgrad gradH hgradH p₁ _ 0 qu hP hres
  refine ⟨hlt, hTri, hDet, hZ_ne, hcov_ne,
    ⟨grassmannConjGen_mul_grassmannGen_ne_zero p₁ p₂, hgrass_vanish⟩, ⟨hfdr, hfdr_ne⟩⟩
end LatticeKPZ

end Papers.arxiv_2101_08766
