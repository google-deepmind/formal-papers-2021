module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Chen, Thomas Trogdon, Shashanka
   Ubaru, "Analysis of stochastic Lanczos quadrature for spectrum approximation",
   arXiv:2105.06595 (v2), https://arxiv.org/abs/2105.06595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BetaMarchalArbel
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import Papers.arxiv_2105_06595.Defs

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Concentration of the Weighted CESM Estimator

Probabilistic analysis of the weighted cumulative empirical spectral measure (CESM) estimator
$\Psi[\mathbf{A}, \mathbf{v}]$ for `arXiv:2105.06595v2` ("Analysis of stochastic Lanczos
quadrature for spectrum approximation" by Tyler Chen, Thomas Trogdon, and Shashanka Ubaru),
formalized in Lean under standard Lean axioms:

1. **Beta Law and Unbiasedness**: `hasLaw_weightedCesm_betaMeasure`,
   `hasLaw_weightedCesm_dirac_zero`, `hasLaw_weightedCesm_dirac_one`, and
   `integral_weightedCesm_eq_cesm`.
2. **Sub-Gaussian Random Variables and Sample-Average Tails**: `IsSubgaussianRV`,
   `isSubgaussianRV_sampleAvg`, `measureReal_sampleAvg_sub_mean_ge_le`,
   `measureReal_abs_sampleAvg_sub_mean_ge_le`, and `measureReal_abs_sampleAvg_sub_mean_gt_le`.
3. **Sub-Gaussianity of Beta Distributions**: `integral_eq_of_hasLaw_betaMeasure`,
   `isSubgaussianRV_of_hasLaw_betaMeasure`, and `beta_subgaussian_optimal_symm`.
4. **Pointwise and Kolmogorov–Smirnov Concentration of the CESM Estimator**:
   `cesm_sampleAvg_weightedCesm_pointwise_tail`,
   `cesm_sampleAvg_weightedCesm_pointwise_prob_lt`, `ksDist_cesm_sampleAvg_eq_sup`,
   `cesm_sampleAvg_weightedCesm_ksDist_tail`, and `cesm_sampleAvg_weightedCesm_ksDist_prob_lt`.
5. **Added-Point Augmentation**: `augmentedMatrix`, `isHermitian_augmentedMatrix`, `augmentedVec`,
   `norm_augmentedVec`, `weightedCesm_augmentedVec_eq`, `weightedCesm_augmented_eq`,
   `integral_weightedCesm_augmented_eq`, and `augmented_weightedCesm_concentration`.

## Source correspondence

- `lanczos_spec_body.tex` lines 77, 129–133 (``), 314–327
  (``), and Section 4.1 lines 388–495 (``,
  ``, ``).
- `lanczos_spec_appendix.tex` lines 174–191 (proof of ``) and
  Appendix B.1 lines 361–422 (``).

## Formalization Notes

- **`` (`lanczos_spec_body.tex:392-399`)**: The Beta distribution
  $\mathrm{Beta}(m/2, (n - m)/2)$ requires strictly positive shape parameters $0 < m < n$. When
  $m = 0$ or $m = n$, $\Psi[\mathbf{A}, \mathbf{v}](x)$ is deterministically $0$ or $1$
  (`hasLaw_weightedCesm_dirac_zero`, `hasLaw_weightedCesm_dirac_one`), whereas `betaMeasure` with
  a zero shape parameter is the zero measure
  (`not_hasLaw_weightedCesm_betaMeasure_of_card_eq_zero`,
  `not_hasLaw_weightedCesm_betaMeasure_of_card_eq_dim`).
- **`` (`lanczos_spec_body.tex:314-327`)**: Requires positive
  matrix dimension $n \ge 1$ so the unit sphere $\mathcal{S}^{n-1}$ is nonempty and
  `uniformSphereMeasure` is a probability measure.
- **`` (`lanczos_spec_appendix.tex:367-421`)**: First, line 398 writes
  $1 - 2\exp(-n_{\mathrm{v}} (n + 2) t^{-2})$ with $t^{-2}$ in the exponent instead of $t^2$.
  Second, the unnormalized augmented vector $\bar{\mathbf{v}}_i = [\mathbf{v}_i; z]$ has squared
  norm $1 + z^2$ (giving total mass $1 + z^2$ rather than $1$ when $z \ne 0$); normalizing by
  $(1 + z^2)^{-1/2}$ produces a unit vector and true CDF whose $(1 + z^2)$-rescaling satisfies the
  exact expectation and concentration identities (`weightedCesm_augmented_eq`,
  `integral_weightedCesm_augmented_eq`, `augmented_weightedCesm_normalized_concentration`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2105_06595

/-! ### 1. Weighted CESM Law and Unbiasedness -/

section WeightedCesmLaw

/-- Expression of `cesm hA x` in terms of the number of eigenvalues at most `x`. -/
theorem cesm_eq_inv_mul_card_filter {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : ℝ) :
    cesm hA x =
      (n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x)).card : ℝ) := by
  rw [cesm_apply]
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp

/-- For $n > 0$, multiplying `cesm hA x` by $n$ recovers the number of eigenvalues at most `x`. -/
theorem mul_cesm_eq_card_filter {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 0 < n) (x : ℝ) :
    (n : ℝ) * cesm hA x =
      ((Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x)).card : ℝ) := by
  rw [cesm_eq_inv_mul_card_filter hA x, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Expression of `weightedCesm hA v x` as a sum over eigenvalues at most `x`. -/
theorem weightedCesm_eq_sum_filter {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    weightedCesm hA v x =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x),
        (inner ℝ v (hA.eigenvectorBasis i)) ^ 2 := by
  rw [weightedCesm_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- `weightedCesm hA v x` vanishes identically when no eigenvalue is at most `x`. -/
theorem weightedCesm_eq_zero_of_card_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) (x : ℝ)
    (h0 : (Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x)).card = 0) :
    weightedCesm hA v x = 0 := by
  rw [weightedCesm_eq_sum_filter, Finset.card_eq_zero.mp h0, Finset.sum_empty]

/-- For a unit vector `v`, `weightedCesm hA v x = 1` when all $n$ eigenvalues are at most `x`. -/
theorem weightedCesm_eq_one_of_card_eq_dim {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (x : ℝ)
    (hfull : (Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x)).card = n) :
    weightedCesm hA v x = 1 := by
  have huniv : Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hfull)
  rw [weightedCesm_eq_sum_filter, huniv]
  have hparseval := hA.eigenvectorBasis.sum_sq_norm_inner_right v
  simp only [Real.norm_eq_abs, sq_abs, hv, one_pow] at hparseval
  simpa only [real_inner_comm v] using hparseval

private lemma nontrivial_euclideanSpace_fin {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u ⟨0, hn⟩) h
  norm_num at h0

private lemma continuous_weightedCesm_sphere {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : ℝ) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      weightedCesm hA (u : EuclideanSpace ℝ (Fin n)) x) := by
  have hfun : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      weightedCesm hA (u : EuclideanSpace ℝ (Fin n)) x) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ∑ i : Fin n, (inner ℝ (u : EuclideanSpace ℝ (Fin n)) (hA.eigenvectorBasis i)) ^ 2 *
          if hA.eigenvalues i ≤ x then 1 else 0 := by
    ext u; exact weightedCesm_apply hA _ x
  rw [hfun]
  fun_prop

private lemma isProbabilityMeasure_of_hasLaw_uniformSphere {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv : HasLaw v (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) :
    IsProbabilityMeasure P := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin hn
  exact hv.isProbabilityMeasure

private lemma integrable_weightedCesm_of_hasLaw {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv : HasLaw v (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) (x : ℝ) :
    Integrable (fun ω ↦ weightedCesm hA (v ω : EuclideanSpace ℝ (Fin n)) x) P := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_uniformSphere hn hv
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ weightedCesm hA (v ω : EuclideanSpace ℝ (Fin n)) x) P :=
    ((continuous_weightedCesm_sphere hA x).measurable.comp_aemeasurable
      hv.aemeasurable).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 (ae_of_all _ fun ω ↦ ?_)
  have hv1 : ‖(v ω : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp (v ω).2
  have hcdf : IsCdf (weightedCesm hA (v ω : EuclideanSpace ℝ (Fin n))) :=
    isCdf_weightedCesm hA hv1
  rw [Real.norm_of_nonneg (hcdf.nonneg x)]
  exact hcdf.le_one x

/-- For a uniform unit vector `v` on the sphere in $\mathbb{R}^n$ and any $x \in \mathbb{R}$
with $0 < m < n$ eigenvalues at most $x$, the weighted CESM $\Psi[\mathbf{A}, \mathbf{v}](x)$
follows the Beta distribution $\mathrm{Beta}(m/2, (n - m)/2)$. -/
theorem hasLaw_weightedCesm_betaMeasure {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv : HasLaw v (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    (x : ℝ) {m : ℕ}
    (hm : m = (Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x)).card)
    (hm0 : 0 < m) (hmn : m < n) :
    HasLaw (fun ω ↦ weightedCesm hA (v ω : EuclideanSpace ℝ (Fin n)) x)
      (betaMeasure ((m : ℝ) / 2) (((n - m : ℕ) : ℝ) / 2)) P := by
  let U := hA.eigenvectorBasis.repr
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Subtype.map U fun u hu ↦ by simpa using hu
  have hf_law : HasLaw f (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    ⟨(U.continuous.measurable.subtype_map _).aemeasurable, U.map_uniformSphereMeasure⟩
  have hfv : HasLaw (fun ω ↦ f (v ω)) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P :=
    hf_law.fun_comp hv
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x)
  have hs_card : s.card = m := hm.symm
  have hs : s.Nonempty := Finset.card_pos.mp (hs_card.symm ▸ hm0)
  have hsc_card : sᶜ.card = n - m := by
    rw [Finset.card_compl, Fintype.card_fin, hs_card]
  have hsc : sᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hbeta := hfv.sum_sq_uniformSphereMeasure hs hsc
  rw [hs_card, hsc_card] at hbeta
  have hfun : (fun ω ↦ weightedCesm hA (v ω : EuclideanSpace ℝ (Fin n)) x) =
      fun ω ↦ ∑ i ∈ s, ((f (v ω)).val i) ^ 2 := by
    ext ω
    rw [weightedCesm_eq_sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (inner ℝ (v ω : EuclideanSpace ℝ (Fin n)) (hA.eigenvectorBasis i)) ^ 2 =
      ((hA.eigenvectorBasis.repr (v ω : EuclideanSpace ℝ (Fin n))) i) ^ 2
    rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]
  rwa [hfun]

/-- Boundary law of the weighted CESM when no eigenvalue is at most $x$: it is a point mass at
`0`. -/
theorem hasLaw_weightedCesm_dirac_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv : HasLaw v (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) (x : ℝ)
    (h0 : (Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x)).card = 0) :
    HasLaw (fun ω ↦ weightedCesm hA (v ω : EuclideanSpace ℝ (Fin n)) x) (Measure.dirac 0) P := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_uniformSphere hn hv
  exact hasLaw_dirac_of_ae_eq (ae_of_all _ fun ω ↦ weightedCesm_eq_zero_of_card_eq_zero hA _ x h0)

/-- Boundary law of the weighted CESM when all $n > 0$ eigenvalues are at most $x$: it is a point
mass at `1`. -/
theorem hasLaw_weightedCesm_dirac_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv : HasLaw v (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) (x : ℝ)
    (hfull : (Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x)).card = n) :
    HasLaw (fun ω ↦ weightedCesm hA (v ω : EuclideanSpace ℝ (Fin n)) x) (Measure.dirac 1) P := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_uniformSphere hn hv
  exact hasLaw_dirac_of_ae_eq (ae_of_all _ fun ω ↦
    weightedCesm_eq_one_of_card_eq_dim hA (mem_sphere_zero_iff_norm.mp (v ω).2) x hfull)

/-- Degenerate boundary failure: when $n > 0$ and no eigenvalue is at most $x$, the weighted CESM
does not have law `betaMeasure 0 (n / 2)` (which is the zero measure). -/
theorem not_hasLaw_weightedCesm_betaMeasure_of_card_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv : HasLaw v (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) (x : ℝ)
    (h0 : (Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x)).card = 0) :
    ¬ HasLaw (fun ω ↦ weightedCesm hA (v ω : EuclideanSpace ℝ (Fin n)) x)
        (betaMeasure 0 ((n : ℝ) / 2)) P := by
  intro hbeta
  have hdirac := hasLaw_weightedCesm_dirac_zero hA hn hv x h0
  have heq : Measure.dirac (0 : ℝ) = betaMeasure 0 ((n : ℝ) / 2) :=
    hdirac.map_eq.symm.trans hbeta.map_eq
  rw [betaMeasure_zero_left] at heq
  have h1 : (Measure.dirac (0 : ℝ)) Set.univ = (0 : Measure ℝ) Set.univ :=
    congrArg (· Set.univ) heq
  simp at h1

/-- Degenerate boundary failure: when $n > 0$ and all eigenvalues are at most $x$, the weighted
CESM does not have law `betaMeasure (n / 2) 0` (which is the zero measure). -/
theorem not_hasLaw_weightedCesm_betaMeasure_of_card_eq_dim {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv : HasLaw v (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) (x : ℝ)
    (hfull : (Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x)).card = n) :
    ¬ HasLaw (fun ω ↦ weightedCesm hA (v ω : EuclideanSpace ℝ (Fin n)) x)
        (betaMeasure ((n : ℝ) / 2) 0) P := by
  intro hbeta
  have hdirac := hasLaw_weightedCesm_dirac_one hA hn hv x hfull
  have heq : Measure.dirac (1 : ℝ) = betaMeasure ((n : ℝ) / 2) 0 :=
    hdirac.map_eq.symm.trans hbeta.map_eq
  have hzero : betaMeasure ((n : ℝ) / 2) 0 = 0 := by
    rw [← betaMeasure_map_one_sub 0 ((n : ℝ) / 2), betaMeasure_zero_left, Measure.map_zero]
  rw [hzero] at heq
  have h1 : (Measure.dirac (1 : ℝ)) Set.univ = (0 : Measure ℝ) Set.univ :=
    congrArg (· Set.univ) heq
  simp at h1

/-- Unbiasedness of the weighted CESM: for $n > 0$ and a uniform unit vector `v` on the sphere in
$\mathbb{R}^n$, $\mathbb{E}[\Psi[\mathbf{A}, \mathbf{v}](x)] = \Phi[\mathbf{A}](x)$ for all
$x \in \mathbb{R}$. -/
theorem integral_weightedCesm_eq_cesm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv : HasLaw v (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) (x : ℝ) :
    ∫ ω, weightedCesm hA (v ω : EuclideanSpace ℝ (Fin n)) x ∂P = cesm hA x := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_uniformSphere hn hv
  set m : ℕ := (Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x)).card with hm_def
  have hm_le : m ≤ n := by
    simpa [hm_def] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ hA.eigenvalues i ≤ x))
  by_cases hm0 : m = 0
  · have hzero : ∀ ω, weightedCesm hA (v ω : EuclideanSpace ℝ (Fin n)) x = 0 := fun ω ↦
      weightedCesm_eq_zero_of_card_eq_zero hA _ x hm0
    simp_rw [hzero, integral_zero]
    rw [cesm_eq_inv_mul_card_filter, ← hm_def, hm0, Nat.cast_zero, mul_zero]
  · by_cases hmn : m = n
    · have hone : ∀ ω, weightedCesm hA (v ω : EuclideanSpace ℝ (Fin n)) x = 1 := fun ω ↦
        weightedCesm_eq_one_of_card_eq_dim hA (mem_sphere_zero_iff_norm.mp (v ω).2) x hmn
      simp_rw [hone, integral_const, probReal_univ, smul_eq_mul, mul_one]
      rw [cesm_eq_inv_mul_card_filter, ← hm_def, hmn,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hm_lt : m < n := lt_of_le_of_ne hm_le hmn
      have hlaw := hasLaw_weightedCesm_betaMeasure hA hv x rfl hm_pos hm_lt
      have hα : (0 : ℝ) < (m : ℝ) / 2 := by positivity
      have hβ : (0 : ℝ) < ((n - m : ℕ) : ℝ) / 2 := by
        have : 0 < n - m := Nat.sub_pos_of_lt hm_lt
        positivity
      rw [hlaw.integral_eq, integral_id_betaMeasure hα hβ, cesm_eq_inv_mul_card_filter, ← hm_def,
        Nat.cast_sub hm_le]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn0]
      ring

end WeightedCesmLaw

/-! ### 2. Sub-Gaussian Random Variables and Sample-Average Tail Bounds -/

section SubgaussianTailBounds

/-- A real random variable `X` is $\sigma^2$-sub-Gaussian under `P` if its centered version
`X - E[X]` satisfies `HasSubgaussianMGF` with variance proxy `σSq`. -/
def IsSubgaussianRV {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (σSq : ℝ≥0)
    (P : Measure Ω) : Prop :=
  HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) σSq P

/-- Definitional unfolding of `IsSubgaussianRV`. -/
theorem isSubgaussianRV_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (σSq : ℝ≥0)
    (P : Measure Ω) :
    IsSubgaussianRV X σSq P ↔
      HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) σSq P :=
  Iff.rfl

/-- Characterization of `IsSubgaussianRV` via centered `HasSubgaussianMGF`. -/
@[simp, grind =]
theorem isSubgaussianRV_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (σSq : ℝ≥0)
    (P : Measure Ω) :
    IsSubgaussianRV X σSq P ↔
      HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) σSq P :=
  Iff.rfl

/-- A `0`-sub-Gaussian random variable is almost surely equal to its expectation. -/
theorem ae_eq_mean_of_isSubgaussianRV_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : IsSubgaussianRV X 0 P) :
    X =ᵐ[P] fun _ ↦ ∫ ω', X ω' ∂P := by
  filter_upwards [hX.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
  exact sub_eq_zero.mp hω

private lemma hasSubgaussianMGF_sampleAvg_sub_mean {nv : ℕ} (hnv : 0 < nv)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {σSq : ℝ≥0}
    (hX : IsSubgaussianRV X σSq P) {Xs : Fin nv → Ω → ℝ}
    (hIndep : iIndepFun Xs P) (hIdent : ∀ i, IdentDistrib (Xs i) X P P) :
    HasSubgaussianMGF (fun ω ↦ sampleAvg (fun i ↦ Xs i ω) - ∫ ω', X ω' ∂P)
      ((nv : ℝ≥0)⁻¹ * σSq) P := by
  set μ : ℝ := ∫ ω', X ω' ∂P
  let Ys : Fin nv → Ω → ℝ := fun i ω ↦ Xs i ω - μ
  have hIndepY : iIndepFun Ys P :=
    Kernel.iIndepFun.comp hIndep (fun _ y ↦ y - μ) (fun _ ↦ measurable_id.sub measurable_const)
  have hSubGY : ∀ i : Fin nv, HasSubgaussianMGF (Ys i) σSq P := fun i ↦
    hX.congr_identDistrib ((hIdent i).symm.comp (measurable_id.sub measurable_const))
  have hSum : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin nv, Ys i ω) (∑ _i : Fin nv, σSq) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hIndepY fun i _ ↦ hSubGY i
  have hnv0 : (nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnv.ne'
  have hfun : ∀ t ω, t * (sampleAvg (fun i ↦ Xs i ω) - μ) =
      (t * (nv : ℝ)⁻¹) * ∑ i : Fin nv, Ys i ω := by
    intro t ω
    simp only [Ys, sampleAvg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_sub]
    field_simp [hnv0]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa only [← hfun t] using hSum.integrable_exp_mul (t * (nv : ℝ)⁻¹)
  · have hmgf : mgf (fun ω ↦ sampleAvg (fun i ↦ Xs i ω) - μ) P t =
        mgf (fun ω ↦ ∑ i : Fin nv, Ys i ω) P (t * (nv : ℝ)⁻¹) := by
      simp only [mgf, hfun t]
    rw [hmgf]
    refine (hSum.mgf_le (t * (nv : ℝ)⁻¹)).trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_inv,
      NNReal.coe_natCast]
    field_simp [hnv0]

/-- The sample average of $n_{\mathrm{v}} > 0$ i.i.d. $\sigma^2$-sub-Gaussian random variables is
$(n_{\mathrm{v}}^{-1} \sigma^2)$-sub-Gaussian. -/
theorem isSubgaussianRV_sampleAvg {nv : ℕ} (hnv : 0 < nv)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {σSq : ℝ≥0}
    (hX : IsSubgaussianRV X σSq P) {Xs : Fin nv → Ω → ℝ}
    (hIndep : iIndepFun Xs P) (hIdent : ∀ i, IdentDistrib (Xs i) X P P) :
    IsSubgaussianRV (fun ω ↦ sampleAvg fun i ↦ Xs i ω) ((nv : ℝ≥0)⁻¹ * σSq) P := by
  have _ : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hXint : Integrable X P :=
    (hX.integrable.add (integrable_const (∫ ω', X ω' ∂P))).congr
      (ae_of_all _ fun ω ↦ sub_add_cancel (X ω) _)
  have hXsint : ∀ i, Integrable (Xs i) P := fun i ↦ (hIdent i).integrable_iff.mpr hXint
  have hmean : ∫ ω', sampleAvg (fun i ↦ Xs i ω') ∂P = ∫ ω', X ω' ∂P := by
    simp_rw [sampleAvg_def]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hXsint i]
    have hsum : ∑ i : Fin nv, ∫ ω', Xs i ω' ∂P = (nv : ℝ) * ∫ ω', X ω' ∂P := by
      calc ∑ i : Fin nv, ∫ ω', Xs i ω' ∂P
        _ = ∑ _i : Fin nv, ∫ ω', X ω' ∂P :=
            Finset.sum_congr rfl fun i _ ↦ (hIdent i).integral_eq
        _ = (nv : ℝ) * ∫ ω', X ω' ∂P := by simp
    have hnv0 : (nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnv.ne'
    rw [hsum, inv_mul_cancel_left₀ hnv0]
  rw [isSubgaussianRV_iff, hmean]
  exact hasSubgaussianMGF_sampleAvg_sub_mean hnv hX hIndep hIdent

/-- One-sided Chernoff upper tail bound for the sample average of $n_{\mathrm{v}} > 0$ i.i.d.
$\sigma^2$-sub-Gaussian random variables. -/
theorem measureReal_sampleAvg_sub_mean_ge_le {nv : ℕ} (hnv : 0 < nv)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σSq) (hX : IsSubgaussianRV X σSq P) {Xs : Fin nv → Ω → ℝ}
    (hIndep : iIndepFun Xs P) (hIdent : ∀ i, IdentDistrib (Xs i) X P P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ sampleAvg (fun i ↦ Xs i ω) - ∫ ω', X ω' ∂P} ≤
      Real.exp (-((nv : ℝ) / (2 * (σSq : ℝ))) * t ^ 2) := by
  have hsub := hasSubgaussianMGF_sampleAvg_sub_mean hnv hX hIndep hIdent
  refine (hsub.measure_ge_le ht).trans_eq ?_
  congr 1
  simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
  have hnv0 : (nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnv.ne'
  have hσ0 : (σSq : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hσ).ne'
  field_simp [hnv0, hσ0]

/-- Two-sided closed Chernoff tail bound for the sample average of $n_{\mathrm{v}} > 0$ i.i.d.
$\sigma^2$-sub-Gaussian random variables. -/
theorem measureReal_abs_sampleAvg_sub_mean_ge_le {nv : ℕ} (hnv : 0 < nv)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σSq) (hX : IsSubgaussianRV X σSq P) {Xs : Fin nv → Ω → ℝ}
    (hIndep : iIndepFun Xs P) (hIdent : ∀ i, IdentDistrib (Xs i) X P P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |sampleAvg (fun i ↦ Xs i ω) - ∫ ω', X ω' ∂P|} ≤
      2 * Real.exp (-((nv : ℝ) / (2 * (σSq : ℝ))) * t ^ 2) := by
  have hsub := hasSubgaussianMGF_sampleAvg_sub_mean hnv hX hIndep hIdent
  have h1 := measureReal_sampleAvg_sub_mean_ge_le hnv hσ hX hIndep hIdent ht
  have h2 : P.real {ω | t ≤ -(sampleAvg (fun i ↦ Xs i ω) - ∫ ω', X ω' ∂P)} ≤
      Real.exp (-((nv : ℝ) / (2 * (σSq : ℝ))) * t ^ 2) := by
    refine (hsub.neg.measure_ge_le ht).trans_eq ?_
    congr 1
    simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
    have hnv0 : (nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnv.ne'
    have hσ0 : (σSq : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hσ).ne'
    field_simp [hnv0, hσ0]
  calc P.real {ω | t ≤ |sampleAvg (fun i ↦ Xs i ω) - ∫ ω', X ω' ∂P|}
    _ ≤ P.real {ω | t ≤ sampleAvg (fun i ↦ Xs i ω) - ∫ ω', X ω' ∂P} +
        P.real {ω | t ≤ -(sampleAvg (fun i ↦ Xs i ω) - ∫ ω', X ω' ∂P)} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ Real.exp (-((nv : ℝ) / (2 * (σSq : ℝ))) * t ^ 2) +
        Real.exp (-((nv : ℝ) / (2 * (σSq : ℝ))) * t ^ 2) := add_le_add h1 h2
    _ = 2 * Real.exp (-((nv : ℝ) / (2 * (σSq : ℝ))) * t ^ 2) := by ring

/-- Two-sided strict Chernoff tail bound for the sample average of $n_{\mathrm{v}} > 0$ i.i.d.
$\sigma^2$-sub-Gaussian random variables. -/
theorem measureReal_abs_sampleAvg_sub_mean_gt_le {nv : ℕ} (hnv : 0 < nv)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σSq) (hX : IsSubgaussianRV X σSq P) {Xs : Fin nv → Ω → ℝ}
    (hIndep : iIndepFun Xs P) (hIdent : ∀ i, IdentDistrib (Xs i) X P P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |sampleAvg (fun i ↦ Xs i ω) - ∫ ω', X ω' ∂P|} ≤
      2 * Real.exp (-((nv : ℝ) / (2 * (σSq : ℝ))) * t ^ 2) := by
  have _ : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  exact (measureReal_mono
    (fun _ hx ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx)))
    (measure_ne_top _ _)).trans
    (measureReal_abs_sampleAvg_sub_mean_ge_le hnv hσ hX hIndep hIdent ht)

end SubgaussianTailBounds

/-! ### 3. Sub-Gaussianity of Beta Distributions -/

section BetaSubgaussianity

/-- Expectation of any random variable distributed as $\mathrm{Beta}(\alpha, \beta)$ with
$\alpha, \beta > 0$. -/
theorem integral_eq_of_hasLaw_betaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hX : HasLaw X (betaMeasure α β) P) :
    ∫ ω, X ω ∂P = α / (α + β) :=
  hX.integral_eq.trans (integral_id_betaMeasure hα hβ)

/-- Any random variable distributed as $\mathrm{Beta}(\alpha, \beta)$ with $\alpha, \beta > 0$ is
sub-Gaussian with variance proxy `betaSubgaussianProxy α β = (4 * (α + β + 1))⁻¹`. -/
theorem isSubgaussianRV_of_hasLaw_betaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hX : HasLaw X (betaMeasure α β) P) :
    IsSubgaussianRV X (betaSubgaussianProxy α β) P := by
  rw [isSubgaussianRV_iff, integral_eq_of_hasLaw_betaMeasure hα hβ hX]
  exact hX.subgaussianMGF_betaMeasure hα hβ

/-- Optimality of the sub-Gaussian variance proxy for symmetric Beta distributions
$\mathrm{Beta}(\alpha, \alpha)$ with $\alpha > 0$: no strictly smaller variance proxy is
valid. -/
theorem beta_subgaussian_optimal_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α : ℝ} (hα : 0 < α) (hX : HasLaw X (betaMeasure α α) P)
    {σSq : ℝ≥0} (hsub : IsSubgaussianRV X σSq P) :
    betaSubgaussianProxy α α ≤ σSq := by
  rw [isSubgaussianRV_iff, integral_eq_of_hasLaw_betaMeasure hα hα hX] at hsub
  have hmean : α / (α + α) = 1 / 2 := by
    field_simp [hα.ne']
    ring
  rw [hmean] at hsub
  have hident : IdentDistrib (fun ω ↦ X ω - 1 / 2) (fun x : ℝ ↦ x - 1 / 2) P (betaMeasure α α) :=
    (hX.identDistrib HasLaw.id).comp (measurable_id.sub measurable_const)
  exact betaSubgaussianProxy_le_of_hasSubgaussianMGF_symm hα (hsub.congr_identDistrib hident)

end BetaSubgaussianity

/-! ### 4. Pointwise and Kolmogorov–Smirnov Concentration of the CESM Estimator -/

section CesmConcentration

/-- Closed pointwise concentration bound for the sample average of $n_{\mathrm{v}}$ independent
weighted CESMs about `cesm hA x`. -/
theorem cesm_sampleAvg_weightedCesm_pointwise_tail_ge {n nv : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) (hnv : 0 < nv)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin nv → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |cesm hA x -
      sampleAvg (fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x)|} ≤
      2 * Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2) := by
  have _ : IsProbabilityMeasure P := hv_indep.isProbabilityMeasure
  set m : ℕ := (Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i ≤ x)).card with hm_def
  have hm_le : m ≤ n := by
    simpa [hm_def] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ hA.eigenvalues i ≤ x))
  by_cases hbdry : m = 0 ∨ m = n
  · have hzero : ∀ ω, |cesm hA x -
        sampleAvg (fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x)| = 0 := by
      intro ω
      rcases hbdry with hm0 | hmn
      · have hw : ∀ i, weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x = 0 := fun i ↦
          weightedCesm_eq_zero_of_card_eq_zero hA _ x hm0
        simp_rw [hw, sampleAvg_const hnv, cesm_eq_inv_mul_card_filter, ← hm_def, hm0]
        simp
      · have hw : ∀ i, weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x = 1 := fun i ↦
          weightedCesm_eq_one_of_card_eq_dim hA (mem_sphere_zero_iff_norm.mp (v i ω).2) x hmn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        simp_rw [hw, sampleAvg_const hnv, cesm_eq_inv_mul_card_filter, ← hm_def, hmn,
          inv_mul_cancel₀ hn0, sub_self, abs_zero]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hle1 : P.real {ω | (0 : ℝ) ≤ |cesm hA x -
          sampleAvg (fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x)|} ≤ 1 :=
        (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
      have hge2 : (1 : ℝ) ≤ 2 * Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * (0 : ℝ) ^ 2) := by norm_num
      exact hle1.trans hge2
    · have hempty : {ω | t ≤ |cesm hA x -
          sampleAvg (fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x)|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, hzero ω, mem_empty_iff_false, iff_false, not_le]
        exact ht_pos
      rw [hempty, measureReal_empty]
      positivity
  · push Not at hbdry
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hbdry.1
    have hm_lt : m < n := lt_of_le_of_ne hm_le hbdry.2
    let α : ℝ := (m : ℝ) / 2
    let β : ℝ := ((n - m : ℕ) : ℝ) / 2
    have hα : 0 < α := by positivity
    have hβ : 0 < β := by
      have : 0 < n - m := Nat.sub_pos_of_lt hm_lt
      positivity
    let Xs : Fin nv → Ω → ℝ := fun i ω ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x
    have hXs_law : ∀ i, HasLaw (Xs i) (betaMeasure α β) P := fun i ↦
      hasLaw_weightedCesm_betaMeasure hA (hv_law i) x rfl hm_pos hm_lt
    let i₀ : Fin nv := ⟨0, hnv⟩
    have hIndepX : iIndepFun Xs P :=
      Kernel.iIndepFun.comp hv_indep
        (fun _ u ↦ weightedCesm hA (u : EuclideanSpace ℝ (Fin n)) x)
        (fun _ ↦ (continuous_weightedCesm_sphere hA x).measurable)
    have hIdentX : ∀ i, IdentDistrib (Xs i) (Xs i₀) P P := fun i ↦
      (hXs_law i).identDistrib (hXs_law i₀)
    have hSubG : IsSubgaussianRV (Xs i₀) (betaSubgaussianProxy α β) P :=
      isSubgaussianRV_of_hasLaw_betaMeasure hα hβ (hXs_law i₀)
    have hσ_pos : 0 < betaSubgaussianProxy α β := betaSubgaussianProxy_pos (by linarith)
    have hmean : ∫ ω', Xs i₀ ω' ∂P = cesm hA x :=
      integral_weightedCesm_eq_cesm hA hn (hv_law i₀) x
    have htail := measureReal_abs_sampleAvg_sub_mean_ge_le hnv hσ_pos hSubG hIndepX hIdentX ht
    rw [hmean] at htail
    have hset : {ω | t ≤ |cesm hA x - sampleAvg (fun i ↦ Xs i ω)|} =
        {ω | t ≤ |sampleAvg (fun i ↦ Xs i ω) - cesm hA x|} := by
      ext ω; simp [abs_sub_comm]
    rw [hset]
    refine htail.trans_eq ?_
    congr 2
    rw [coe_betaSubgaussianProxy (by linarith)]
    have hsum : α + β + 1 = ((n : ℝ) + 2) / 2 := by
      simp only [α, β, Nat.cast_sub hm_le]
      ring
    rw [hsum]
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn2]
    ring

/-- Pointwise concentration bound for the sample average of $n_{\mathrm{v}}$ independent weighted
CESMs about `cesm hA x`. -/
theorem cesm_sampleAvg_weightedCesm_pointwise_tail {n nv : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) (hnv : 0 < nv)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin nv → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |cesm hA x -
      sampleAvg (fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x)|} ≤
      2 * Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2) := by
  have _ : IsProbabilityMeasure P := hv_indep.isProbabilityMeasure
  exact (measureReal_mono
    (fun _ hx ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx)))
    (measure_ne_top _ _)).trans
    (cesm_sampleAvg_weightedCesm_pointwise_tail_ge hA hn hnv hv_indep hv_law x ht)

/-- Sample-complexity corollary for pointwise CESM approximation: if
$n_{\mathrm{v}} > (n + 2)^{-1} t^{-2} \ln(2 \eta^{-1})$, then the pointwise error exceeds $t$
with probability strictly less than $\eta$. -/
theorem cesm_sampleAvg_weightedCesm_pointwise_prob_lt {n nv : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) (hnv : 0 < nv)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin nv → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    (x : ℝ) {t η : ℝ} (ht : 0 < t) (hη : 0 < η)
    (hsample : ((n : ℝ) + 2)⁻¹ * t⁻¹ ^ 2 * Real.log (2 * η⁻¹) < (nv : ℝ)) :
    P.real {ω | t < |cesm hA x -
      sampleAvg (fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x)|} < η := by
  refine (cesm_sampleAvg_weightedCesm_pointwise_tail hA hn hnv hv_indep hv_law x ht.le).trans_lt
    ?_
  have hpos : 0 < ((n : ℝ) + 2) * t ^ 2 := by positivity
  have hmul : Real.log (2 * η⁻¹) < (nv : ℝ) * ((n : ℝ) + 2) * t ^ 2 := by
    have h1 := mul_lt_mul_of_pos_right hsample hpos
    have hsimp : ((n : ℝ) + 2)⁻¹ * t⁻¹ ^ 2 * Real.log (2 * η⁻¹) * (((n : ℝ) + 2) * t ^ 2) =
        Real.log (2 * η⁻¹) := by
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn2, ht.ne']
    linarith
  have hexp : Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2) < η / 2 := by
    have hlog_eq : -Real.log (2 * η⁻¹) = Real.log (η / 2) := by
      rw [← Real.log_inv]
      congr 1
      field_simp [hη.ne']
    calc Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2)
      _ < Real.exp (-Real.log (2 * η⁻¹)) := Real.exp_lt_exp.mpr (by linarith)
      _ = Real.exp (Real.log (η / 2)) := by rw [hlog_eq]
      _ = η / 2 := Real.exp_log (by positivity)
  linarith

/-- Deterministic reduction of the Kolmogorov–Smirnov distance between `cesm hA` and a sample
average of weighted CESMs to the finite maximum over the eigenvalues of `A`. -/
theorem ksDist_cesm_sampleAvg_eq_sup {n nv : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 0 < n) (u : Fin nv → EuclideanSpace ℝ (Fin n)) :
    ksDist (cesm hA) (fun x ↦ sampleAvg fun i ↦ weightedCesm hA (u i) x) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ |cesm hA (hA.eigenvalues j) -
          sampleAvg (fun i ↦ weightedCesm hA (u i) (hA.eigenvalues j))|) := by
  let f : ℝ → ℝ := fun x ↦ |cesm hA x - sampleAvg (fun i ↦ weightedCesm hA (u i) x)|
  let M : ℝ :=
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ f (hA.eigenvalues j))
  have hle : ∀ x : ℝ, f x ≤ M := by
    intro x
    let Sx : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ hA.eigenvalues j ≤ x)
    by_cases hne : Sx.Nonempty
    · obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image Sx hA.eigenvalues hne
      have hj₀_le : hA.eigenvalues j₀ ≤ x := (Finset.mem_filter.mp hj₀_mem).2
      have hiff : ∀ j : Fin n, hA.eigenvalues j ≤ x ↔ hA.eigenvalues j ≤ hA.eigenvalues j₀ := by
        intro j
        refine ⟨fun hj ↦ hj₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
          fun hj ↦ hj.trans hj₀_le⟩
      have hcesm_eq : cesm hA x = cesm hA (hA.eigenvalues j₀) := by
        simp_rw [cesm_apply, hiff]
      have hw_eq : ∀ i, weightedCesm hA (u i) x = weightedCesm hA (u i) (hA.eigenvalues j₀) := by
        intro i
        simp_rw [weightedCesm_apply, hiff]
      have hfx : f x = f (hA.eigenvalues j₀) := by
        simp only [f, hcesm_eq, hw_eq]
      rw [hfx]
      exact Finset.le_sup' (fun j : Fin n ↦ f (hA.eigenvalues j)) (Finset.mem_univ j₀)
    · have hcard0 : Sx.card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hcesm0 : cesm hA x = 0 := by
        rw [cesm_eq_inv_mul_card_filter, show _ = Sx.card from rfl, hcard0, Nat.cast_zero,
          mul_zero]
      have hw0 : ∀ i, weightedCesm hA (u i) x = 0 := fun i ↦
        weightedCesm_eq_zero_of_card_eq_zero hA (u i) x hcard0
      have hfx0 : f x = 0 := by
        dsimp only [f]
        rw [hcesm0]
        simp_rw [hw0, sampleAvg_def]
        simp
      rw [hfx0]
      exact (abs_nonneg _).trans
        (Finset.le_sup' (fun j : Fin n ↦ f (hA.eigenvalues j)) (Finset.mem_univ ⟨0, hn⟩))
  have hbdd : BddAbove (Set.range f) := ⟨M, by rintro _ ⟨x, rfl⟩; exact hle x⟩
  exact le_antisymm ((ksDist_le_iff hbdd).mpr hle)
    (Finset.sup'_le _ _ fun j _ ↦ abs_sub_le_ksDist hbdd (hA.eigenvalues j))

/-- Uniform Kolmogorov–Smirnov concentration bound for the sample average of $n_{\mathrm{v}}$
independent weighted CESMs about `cesm hA`. -/
theorem cesm_sampleAvg_weightedCesm_ksDist_tail {n nv : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) (hnv : 0 < nv)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin nv → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < ksDist (cesm hA)
      (fun x ↦ sampleAvg fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x)} ≤
      2 * (n : ℝ) * Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2) := by
  have _ : IsProbabilityMeasure P := hv_indep.isProbabilityMeasure
  have hunion : {ω | t < ksDist (cesm hA)
      (fun x ↦ sampleAvg fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x)} =
      ⋃ j : Fin n, {ω | t < |cesm hA (hA.eigenvalues j) -
        sampleAvg (fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n))
          (hA.eigenvalues j))|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_iUnion]
    rw [ksDist_cesm_sampleAvg_eq_sup hA hn (fun i ↦ (v i ω : EuclideanSpace ℝ (Fin n)))]
    exact (Finset.lt_sup'_iff (s := Finset.univ)
      (H := ⟨⟨0, hn⟩, Finset.mem_univ _⟩)).trans (by simp)
  rw [hunion]
  calc P.real (⋃ j : Fin n, {ω | t < |cesm hA (hA.eigenvalues j) -
          sampleAvg (fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n))
            (hA.eigenvalues j))|})
    _ ≤ ∑ j : Fin n, P.real {ω | t < |cesm hA (hA.eigenvalues j) -
          sampleAvg (fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n))
            (hA.eigenvalues j))|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin n, 2 * Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2) :=
        Finset.sum_le_sum fun j _ ↦
          cesm_sampleAvg_weightedCesm_pointwise_tail hA hn hnv hv_indep hv_law
            (hA.eigenvalues j) ht
    _ = 2 * (n : ℝ) * Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2) := by
        simp [Finset.sum_const]
        ring

/-- Sample-complexity corollary for uniform Kolmogorov–Smirnov CESM approximation: if
$n_{\mathrm{v}} > (n + 2)^{-1} t^{-2} \ln(2 n \eta^{-1})$, then the KS error exceeds $t$ with
probability strictly less than $\eta$. -/
theorem cesm_sampleAvg_weightedCesm_ksDist_prob_lt {n nv : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) (hnv : 0 < nv)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin nv → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η)
    (hsample : ((n : ℝ) + 2)⁻¹ * t⁻¹ ^ 2 * Real.log (2 * (n : ℝ) * η⁻¹) < (nv : ℝ)) :
    P.real {ω | t < ksDist (cesm hA)
      (fun x ↦ sampleAvg fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x)} < η := by
  refine (cesm_sampleAvg_weightedCesm_ksDist_tail hA hn hnv hv_indep hv_law ht.le).trans_lt ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : 0 < ((n : ℝ) + 2) * t ^ 2 := by positivity
  have hmul : Real.log (2 * (n : ℝ) * η⁻¹) < (nv : ℝ) * ((n : ℝ) + 2) * t ^ 2 := by
    have h1 := mul_lt_mul_of_pos_right hsample hpos
    have hsimp : ((n : ℝ) + 2)⁻¹ * t⁻¹ ^ 2 * Real.log (2 * (n : ℝ) * η⁻¹) *
        (((n : ℝ) + 2) * t ^ 2) = Real.log (2 * (n : ℝ) * η⁻¹) := by
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn2, ht.ne']
    linarith
  have hexp : Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2) < η / (2 * (n : ℝ)) := by
    have hlog_eq : -Real.log (2 * (n : ℝ) * η⁻¹) = Real.log (η / (2 * (n : ℝ))) := by
      rw [← Real.log_inv]
      congr 1
      field_simp [hη.ne', hn_pos.ne']
    calc Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2)
      _ < Real.exp (-Real.log (2 * (n : ℝ) * η⁻¹)) := Real.exp_lt_exp.mpr (by linarith)
      _ = Real.exp (Real.log (η / (2 * (n : ℝ)))) := by rw [hlog_eq]
      _ = η / (2 * (n : ℝ)) := Real.exp_log (by positivity)
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  calc 2 * (n : ℝ) * Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2)
    _ < 2 * (n : ℝ) * (η / (2 * (n : ℝ))) := mul_lt_mul_of_pos_left hexp h2n
    _ = η := mul_div_cancel₀ η h2n.ne'

end CesmConcentration

/-! ### 5. Added-Point Augmentation -/

section AddedPoints

/-- Block-diagonal augmentation $\bar{\mathbf{A}} = \mathrm{diag}(\mathbf{A}, y)$ of an
$n \times n$ real matrix $\mathbf{A}$ by an additional scalar diagonal entry $y$. -/
def augmentedMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦
    Fin.lastCases
      (Fin.lastCases y (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases 0 (fun j' ↦ A i' j') j)
      i

/-- Definitional unfolding of `augmentedMatrix`. -/
theorem augmentedMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : ℝ) :
    augmentedMatrix A y =
      fun i j ↦
        Fin.lastCases
          (Fin.lastCases y (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases 0 (fun j' ↦ A i' j') j)
          i := by
  rfl

/-- Top-left block entry of `augmentedMatrix A y`. -/
@[simp, grind =]
theorem augmentedMatrix_castSucc_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : ℝ)
    (i j : Fin n) :
    augmentedMatrix A y i.castSucc j.castSucc = A i j := by
  simp [augmentedMatrix_def]

/-- Right-column off-diagonal entry of `augmentedMatrix A y`. -/
@[simp, grind =]
theorem augmentedMatrix_castSucc_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : ℝ)
    (i : Fin n) :
    augmentedMatrix A y i.castSucc (Fin.last n) = 0 := by
  simp [augmentedMatrix_def]

/-- Bottom-row off-diagonal entry of `augmentedMatrix A y`. -/
@[simp, grind =]
theorem augmentedMatrix_last_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : ℝ)
    (j : Fin n) :
    augmentedMatrix A y (Fin.last n) j.castSucc = 0 := by
  simp [augmentedMatrix_def]

/-- Bottom-right diagonal entry of `augmentedMatrix A y`. -/
@[simp, grind =]
theorem augmentedMatrix_last_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : ℝ) :
    augmentedMatrix A y (Fin.last n) (Fin.last n) = y := by
  simp [augmentedMatrix_def]

/-- The block-diagonal augmentation of a real symmetric matrix is real symmetric. -/
theorem isHermitian_augmentedMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (y : ℝ) :
    (augmentedMatrix A y).IsHermitian := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · simpa [Matrix.conjTranspose_apply] using hA.apply i' j'

/-- Augmented vector $\bar{\mathbf{v}} = [\mathbf{v}; z] \in \mathbb{R}^{n+1}$ formed by
appending scalar coordinate $z$ to $\mathbf{v} \in \mathbb{R}^n$. -/
def augmentedVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.lastCases z (fun i ↦ v i))

/-- Definitional unfolding of `augmentedVec`. -/
theorem augmentedVec_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    augmentedVec v z = WithLp.toLp 2 (Fin.lastCases z (fun i ↦ v i)) := by
  rfl

/-- Leading coordinate of `augmentedVec v z`. -/
@[simp, grind =]
theorem augmentedVec_castSucc {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (z : ℝ) (i : Fin n) :
    augmentedVec v z i.castSucc = v i := by
  simp [augmentedVec_def]

/-- Appended last coordinate of `augmentedVec v z`. -/
@[simp, grind =]
theorem augmentedVec_last {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    augmentedVec v z (Fin.last n) = z := by
  simp [augmentedVec_def]

/-- Inner product of two augmented vectors decomposes into the leading inner product plus the
product of the appended coordinates. -/
theorem inner_augmentedVec {n : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin n)) (z₁ z₂ : ℝ) :
    inner ℝ (augmentedVec v₁ z₁) (augmentedVec v₂ z₂) = inner ℝ v₁ v₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial, augmentedVec_castSucc, augmentedVec_last]
  ring

/-- Squared Euclidean norm of `augmentedVec v z`. -/
theorem norm_sq_augmentedVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    ‖augmentedVec v z‖ ^ 2 = ‖v‖ ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_augmentedVec, sq]

/-- Euclidean norm of `augmentedVec v z`. -/
theorem norm_augmentedVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    ‖augmentedVec v z‖ = Real.sqrt (‖v‖ ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (augmentedVec v z)), norm_sq_augmentedVec]

/-- Normalizing `augmentedVec v z` by `(Real.sqrt (1 + z ^ 2))⁻¹` yields a unit vector whenever
`‖v‖ = 1`. -/
theorem norm_inv_sqrt_smul_augmentedVec {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (z : ℝ) :
    ‖(Real.sqrt (1 + z ^ 2))⁻¹ • augmentedVec v z‖ = 1 := by
  have hpos : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), norm_augmentedVec, hv, one_pow,
    inv_mul_cancel₀ hpos.ne']

/-- Quadratic scaling of `weightedCesm` under scalar multiplication of the starting vector. -/
theorem weightedCesm_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    weightedCesm hA (c • v) x = c ^ 2 * weightedCesm hA v x := by
  simp_rw [weightedCesm_apply, Finset.mul_sum, inner_smul_left, RCLike.conj_to_real, mul_pow,
    mul_assoc]

/-- Exact weighted CESM decomposition for the unnormalized augmented vector `augmentedVec v z`:
appending eigenvalue `y` with weight coordinate `z` shifts `weightedCesm hA v x` by
`z ^ 2 * 1[y ≤ x]`. -/
theorem weightedCesm_augmentedVec_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (y : ℝ) (v : EuclideanSpace ℝ (Fin n)) (z x : ℝ) :
    weightedCesm (isHermitian_augmentedMatrix hA y) (augmentedVec v z) x =
      weightedCesm hA v x + z ^ 2 * if y ≤ x then 1 else 0 := by
  let bvec : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    Fin.lastCases (augmentedVec 0 1) (fun i ↦ augmentedVec (hA.eigenvectorBasis i) 0)
  let lam : Fin (n + 1) → ℝ := Fin.lastCases y hA.eigenvalues
  have hb_orth : Orthonormal ℝ bvec := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [bvec, Fin.lastCases_last, inner_augmentedVec, inner_zero_right, mul_one,
        zero_add, ↓reduceIte]
    · simp only [bvec, Fin.lastCases_last, Fin.lastCases_castSucc, inner_augmentedVec,
        inner_zero_left, mul_zero, add_zero, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
    · simp only [bvec, Fin.lastCases_last, Fin.lastCases_castSucc, inner_augmentedVec,
        inner_zero_right, zero_mul, add_zero, Fin.castSucc_ne_last, ↓reduceIte]
    · simp only [bvec, Fin.lastCases_castSucc, inner_augmentedVec, mul_zero, add_zero,
        Fin.castSucc_inj]
      exact (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) i' j'
  have hcard :
      Fintype.card (Fin (n + 1)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    simp
  let b : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    (basisOfOrthonormalOfCardEqFinrank hb_orth hcard).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hb_apply : ∀ k, b k = bvec k := fun k ↦ by
    simp [b, coe_basisOfOrthonormalOfCardEqFinrank]
  have hb_eig : ∀ k : Fin (n + 1),
      (augmentedMatrix A y) *ᵥ (b k).ofLp = lam k • (b k).ofLp := by
    intro k
    rw [hb_apply k]
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · ext j
      simp only [bvec, lam, Fin.lastCases_last, Matrix.mulVec, dotProduct, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp
    · ext j
      simp only [bvec, lam, Fin.lastCases_castSucc, Matrix.mulVec, dotProduct, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp
      · have heig := congrFun (hA.mulVec_eigenvectorBasis i) j'
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using heig
  rw [weightedCesm_eq_sum_of_orthonormalBasis (isHermitian_augmentedMatrix hA y) b lam hb_eig,
    Fin.sum_univ_castSucc]
  simp only [hb_apply, bvec, lam, Fin.lastCases_castSucc, Fin.lastCases_last, inner_augmentedVec,
    inner_zero_right, mul_zero, add_zero, zero_add, mul_one]
  rw [weightedCesm_apply]

/-- Exact weighted CESM decomposition for the normalized augmented unit vector
`(Real.sqrt (1 + z ^ 2))⁻¹ • augmentedVec v z`. -/
theorem weightedCesm_augmented_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (y : ℝ) (v : EuclideanSpace ℝ (Fin n)) (z x : ℝ) :
    weightedCesm (isHermitian_augmentedMatrix hA y)
      ((Real.sqrt (1 + z ^ 2))⁻¹ • augmentedVec v z) x =
      (1 + z ^ 2)⁻¹ * (weightedCesm hA v x + z ^ 2 * if y ≤ x then 1 else 0) := by
  rw [weightedCesm_smul, weightedCesm_augmentedVec_eq, inv_pow, Real.sq_sqrt (by positivity)]

/-- Rescaling the normalized augmented weighted CESM by `1 + z ^ 2` recovers
`weightedCesm hA v x + z ^ 2 * 1[y ≤ x]`. -/
theorem mul_weightedCesm_augmented_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (y : ℝ) (v : EuclideanSpace ℝ (Fin n)) (z x : ℝ) :
    (1 + z ^ 2) * weightedCesm (isHermitian_augmentedMatrix hA y)
      ((Real.sqrt (1 + z ^ 2))⁻¹ • augmentedVec v z) x =
      weightedCesm hA v x + z ^ 2 * if y ≤ x then 1 else 0 := by
  rw [weightedCesm_augmented_eq, mul_inv_cancel_left₀ (by positivity)]

/-- Expectation identity for the unnormalized augmented weighted CESM under a uniform unit vector
`v` on the sphere in $\mathbb{R}^n$. -/
theorem integral_weightedCesm_augmentedVec_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv : HasLaw v (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) (y z x : ℝ) :
    ∫ ω, weightedCesm (isHermitian_augmentedMatrix hA y)
      (augmentedVec (v ω : EuclideanSpace ℝ (Fin n)) z) x ∂P =
      cesm hA x + z ^ 2 * if y ≤ x then 1 else 0 := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_uniformSphere hn hv
  simp_rw [weightedCesm_augmentedVec_eq hA]
  rw [integral_add (integrable_weightedCesm_of_hasLaw hA hn hv x) (integrable_const _),
    integral_weightedCesm_eq_cesm hA hn hv x, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Expectation identity for the $(1 + z^2)$-rescaled normalized augmented weighted CESM under a
uniform unit vector `v` on the sphere in $\mathbb{R}^n$. -/
theorem integral_weightedCesm_augmented_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv : HasLaw v (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) (y z x : ℝ) :
    ∫ ω, (1 + z ^ 2) * weightedCesm (isHermitian_augmentedMatrix hA y)
      ((Real.sqrt (1 + z ^ 2))⁻¹ • augmentedVec (v ω : EuclideanSpace ℝ (Fin n)) z) x ∂P =
      cesm hA x + z ^ 2 * if y ≤ x then 1 else 0 := by
  simp_rw [mul_weightedCesm_augmented_eq hA, ← weightedCesm_augmentedVec_eq hA]
  exact integral_weightedCesm_augmentedVec_eq hA hn hv y z x

/-- Pointwise concentration bound for the sample average of unnormalized augmented weighted CESMs
about its expectation `cesm hA x + z ^ 2 * 1[y ≤ x]`. -/
theorem augmented_weightedCesm_concentration {n nv : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) (hnv : 0 < nv)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin nv → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    (y z x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |(cesm hA x + z ^ 2 * if y ≤ x then 1 else 0) -
      sampleAvg (fun i ↦ weightedCesm (isHermitian_augmentedMatrix hA y)
        (augmentedVec (v i ω : EuclideanSpace ℝ (Fin n)) z) x)|} ≤
      2 * Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2) := by
  have hnv0 : (nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnv.ne'
  have hdiff : ∀ ω, (cesm hA x + z ^ 2 * if y ≤ x then 1 else 0) -
      sampleAvg (fun i ↦ weightedCesm (isHermitian_augmentedMatrix hA y)
        (augmentedVec (v i ω : EuclideanSpace ℝ (Fin n)) z) x) =
      cesm hA x -
        sampleAvg (fun i ↦ weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x) := by
    intro ω
    simp_rw [weightedCesm_augmentedVec_eq hA, sampleAvg_def, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hnv0]
    ring
  simp_rw [hdiff]
  exact cesm_sampleAvg_weightedCesm_pointwise_tail hA hn hnv hv_indep hv_law x ht

/-- Pointwise concentration bound for the $(1 + z^2)$-rescaled sample average of normalized
augmented weighted CESMs about `cesm hA x + z ^ 2 * 1[y ≤ x]`. -/
theorem augmented_weightedCesm_normalized_concentration {n nv : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) (hnv : 0 < nv)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin nv → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    (y z x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |(cesm hA x + z ^ 2 * if y ≤ x then 1 else 0) -
      (1 + z ^ 2) * sampleAvg (fun i ↦ weightedCesm (isHermitian_augmentedMatrix hA y)
        ((Real.sqrt (1 + z ^ 2))⁻¹ •
          augmentedVec (v i ω : EuclideanSpace ℝ (Fin n)) z) x)|} ≤
      2 * Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2) := by
  have heq : ∀ ω, (1 + z ^ 2) * sampleAvg (fun i ↦ weightedCesm (isHermitian_augmentedMatrix hA y)
      ((Real.sqrt (1 + z ^ 2))⁻¹ • augmentedVec (v i ω : EuclideanSpace ℝ (Fin n)) z) x) =
      sampleAvg (fun i ↦ weightedCesm (isHermitian_augmentedMatrix hA y)
        (augmentedVec (v i ω : EuclideanSpace ℝ (Fin n)) z) x) := by
    intro ω
    simp_rw [sampleAvg_def]
    rw [← mul_assoc, mul_comm (1 + z ^ 2) (nv : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_weightedCesm_augmented_eq hA, weightedCesm_augmentedVec_eq hA]
  simp_rw [heq]
  exact augmented_weightedCesm_concentration hA hn hnv hv_indep hv_law y z x ht

end AddedPoints

end Papers.arxiv_2105_06595
