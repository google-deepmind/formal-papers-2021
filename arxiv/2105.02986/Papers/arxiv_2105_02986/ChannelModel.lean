module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayan Al-Nahhas, Mohanad Obeed, Anas
   Chaaban, Md. Jahangir Hossain, "RIS-Aided Cell-Free Massive MIMO: Performance Analysis and
   Competitiveness", arXiv:2105.02986 (v2), https://arxiv.org/abs/2105.02986. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# RIS-Aided Cell-Free Massive MIMO System and Cascaded Channel Model

This module formalizes Section II (and the RIS phase-shift invariance properties of Section IV) of
`arXiv:2105.02986v2`: the reconfigurable intelligent surface (RIS) diagonal reflection response,
the AP-to-RIS line-of-sight row channel, the cascaded RIS-plus-direct downlink channel $g_{m,k}$,
its variance $\rho_{m,k}$ and cross-AP covariance $c_{m,m',k}$, and its proper complex Gaussian
law $\mathcal{CN}(0, \rho_{m,k})$ under both deterministic and random unit-modulus RIS phase
shifts, all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.02986».risReflectionEntry`, `Papers.«arxiv-2105.02986».risReflectionVec`,
  `Papers.«arxiv-2105.02986».risPhaseShiftMatrix`,
  `Papers.«arxiv-2105.02986».risPhaseShiftMatrix_mul_conjTranspose`,
  `Papers.«arxiv-2105.02986».risPhaseShiftMatrix_mul_conjTranspose_of_unit`:
  RIS element reflection response $v_n = \alpha_n \exp(j \theta_n)$ and diagonal phase-shift
  matrix $\boldsymbol{\Theta} = \mathrm{diag}(\mathbf{v})$ satisfying
  $\boldsymbol{\Theta}\boldsymbol{\Theta}^H = I_N$ under unit amplitude $\alpha_n = 1$.
* `Papers.«arxiv-2105.02986».losChannelRow`, `Papers.«arxiv-2105.02986».totalChannelRV`,
  `Papers.«arxiv-2105.02986».totalChannelVar`, `Papers.«arxiv-2105.02986».totalChannelCov`,
  `Papers.«arxiv-2105.02986».totalChannelVar_indep_of_phase`,
  `Papers.«arxiv-2105.02986».totalChannelCov_indep_of_phase`,
  `Papers.«arxiv-2105.02986».hasLaw_totalChannelRV`,
  `Papers.«arxiv-2105.02986».hasLaw_totalChannelRV_randomPhase`:
  AP-to-RIS line-of-sight row channel, cascaded RIS-plus-direct total channel $g_{m,k}$, its
  variance $\rho_{m,k}$ and cross-AP covariance $c_{m,m',k}$, proper complex Gaussian law
  $\mathcal{CN}(0, \rho_{m,k})$, and invariance under deterministic or random unit-modulus RIS
  phase shifts.

## Source correspondence

* Section II (`ICC_B_arxiv.tex`, lines 86–95, Eq. (1)):
  `risReflectionEntry`, `risReflectionVec`, `risPhaseShiftMatrix`, `losChannelRow`,
  `totalChannelRV`, `totalChannelVar`, `totalChannelCov`, `hasLaw_totalChannelRV`.
* Section III & Section IV (`ICC_B_arxiv.tex`, lines 97 and
  166–168): `risPhaseShiftMatrix_mul_conjTranspose_of_unit`, `totalChannelVar_indep_of_phase`,
  `totalChannelCov_indep_of_phase`, `hasLaw_totalChannelRV_randomPhase`.

## Formalization notes

None in the Section II channel definitions and marginal distributions formalized in this module;
see `README.md#formalization-notes` for the cross-AP correlation analysis in downlink rate
moments when RIS cascades share user-to-RIS links.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder Matrix RealInnerProductSpace

namespace Papers.arxiv_2105_02986

/-! ### Internal Gaussian product-measure assembly helpers -/
private lemma covarianceBilin_eq_of_coord_cov {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (S : Matrix ι ι ℝ)
    (hcov : ∀ a b : ι, cov[fun z : EuclideanSpace ℝ ι ↦ z a, fun z ↦ z b; μ] = S a b)
    (x y : EuclideanSpace ℝ ι) : covarianceBilin μ x y = x.ofLp ⬝ᵥ S *ᵥ y.ofLp := by
  classical
  rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
  have hmem : ∀ c : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ z c) 2 μ :=
    fun c ↦ IsGaussian.memLp_dual μ (EuclideanSpace.proj c) 2 (by simp)
  have hx_sum : (fun z : EuclideanSpace ℝ ι ↦ ⟪x, z⟫) = ∑ a, fun z ↦ x a * z a := by
    funext z; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hy_sum : (fun z : EuclideanSpace ℝ ι ↦ ⟪y, z⟫) = ∑ b, fun z ↦ y b * z b := by
    funext z; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hy_mem : MemLp (fun z : EuclideanSpace ℝ ι ↦ ⟪y, z⟫) 2 μ :=
    IsGaussian.memLp_dual μ (innerSL ℝ y) 2 (by simp)
  rw [hx_sum, covariance_sum_left (fun a ↦ (hmem a).const_mul (x a)) hy_mem]
  have hrhs : x.ofLp ⬝ᵥ S *ᵥ y.ofLp = ∑ a, ∑ b, x a * y b * S a b := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm, mul_comm]
  rw [hrhs]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hy_sum, covariance_comm,
    covariance_sum_left (fun b ↦ (hmem b).const_mul (y b)) ((hmem a).const_mul (x a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [covariance_comm, covariance_const_mul_left, covariance_const_mul_right, mul_assoc, hcov a b]
/-- Centered diagonal proper complex Gaussian measure equals the product of coordinate
`complexGaussian1D` laws. -/
theorem properComplexGaussianMeasure_zero_diagonal_eq_pi {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun i ↦ (d i : ℂ)) =
      Measure.pi (fun i ↦ complexGaussian1D 0 (d i)) := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  let μ₀ : Measure (ι → ℂ) := Measure.pi fun i ↦ complexGaussian1D 0 (d i)
  let E := EuclideanSpace ℝ (ι ⊕ ι)
  let L : (ι → ℂ) ≃L[ℝ] E := complexToRealEuclidean ι
  have hD : D.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Complex.nonneg_iff.mpr ⟨hd i, rfl⟩
  have hmp : ∀ i : ι, MeasurePreserving (Function.eval i) μ₀ (complexGaussian1D 0 (d i)) :=
    fun i ↦ measurePreserving_eval (fun j ↦ complexGaussian1D 0 (d j)) i
  have hind := iIndepFun_pi (μ := fun i : ι ↦ complexGaussian1D 0 (d i))
    (X := fun (_ : ι) (z : ℂ) ↦ z) (fun _ ↦ aemeasurable_id)
  have hμ₀_gauss : IsGaussian μ₀ := by
    have hgl : ∀ i : ι, HasGaussianLaw (fun q : ι → ℂ ↦ q i) μ₀ :=
      fun i ↦ (hmp i).hasLaw.hasGaussianLaw
    have hmap : IsGaussian (μ₀.map id) := (iIndepFun.hasGaussianLaw hgl hind).isGaussian_map
    rwa [Measure.map_id] at hmap
  have hL_gauss : IsGaussian (μ₀.map L) := by
    change IsGaussian (μ₀.map L.toContinuousLinearMap); infer_instance
  let eL : (ι → ℂ) ≃ᵐ E := L.toHomeomorph.toMeasurableEquiv
  suffices hmap_eq : (properComplexGaussianMeasure 0 D).map eL = μ₀.map eL by
    simpa [MeasurableEquiv.map_map_symm] using congrArg (fun ν : Measure E ↦ ν.map eL.symm) hmap_eq
  change (properComplexGaussianMeasure 0 D).map L = μ₀.map L
  rw [map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  refine IsGaussian.ext ?_ ?_
  · simp only [id_eq]
    have hL_int : ∫ x : E, x ∂(μ₀.map L) = L (∫ q, q ∂μ₀) :=
      L.toContinuousLinearMap.integral_id_map (IsGaussian.integrable_id (μ := μ₀))
    have hint0 : ∫ q, q ∂μ₀ = 0 := by
      ext i
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i).integral_comp_comm
        (IsGaussian.integrable_id (μ := μ₀))
      simp only [id_eq, ContinuousLinearMap.proj_apply] at h1
      have h2 : ∫ q, q i ∂μ₀ = ∫ z, z ∂complexGaussian1D 0 (d i) := (hmp i).hasLaw.integral_eq
      rw [← h1, h2, integral_id_complexGaussian1D]; rfl
    rw [integral_id_multivariateGaussian, hL_int, hint0, map_zero]
  · ext x y
    have hS : (complexGaussianRealCovariance D).PosSemidef :=
      (posSemidef_complexGaussianRealCovariance_iff D).2 hD
    rw [covarianceBilin_multivariateGaussian hS]
    refine (covarianceBilin_eq_of_coord_cov (μ₀.map L) _ (fun a b ↦ ?_) x y).symm
    have hcov_map : cov[fun z : E ↦ z a, fun z : E ↦ z b; μ₀.map L] =
        cov[(fun z : E ↦ z a) ∘ L, (fun z : E ↦ z b) ∘ L; μ₀] :=
      covariance_map (EuclideanSpace.proj a : E →L[ℝ] ℝ).continuous.aestronglyMeasurable
        (EuclideanSpace.proj b : E →L[ℝ] ℝ).continuous.aestronglyMeasurable
        L.continuous.measurable.aemeasurable
    let idxOf : ι ⊕ ι → ι := Sum.elim id id
    let partOf : ι ⊕ ι → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    have hfactor : ∀ k : ι ⊕ ι, ((fun z : E ↦ z k) ∘ L) =
        (fun z : ℂ ↦ complexToR2 z (partOf k)) ∘ fun q : ι → ℂ ↦ q (idxOf k) := by
      intro k; funext q; dsimp only [Function.comp_apply, L]
      change (complexToRealEuclidean ι q).ofLp k = _
      rw [ofLp_complexToRealEuclidean, complexToRealPi_apply]
      rcases k with i | i <;> simp [idxOf, partOf]
    have hcov_target : complexGaussianRealCovariance D a b =
        if idxOf a = idxOf b then
          ((d (idxOf b) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (partOf a) (partOf b)
        else 0 := by
      rcases a with i | i <;> rcases b with j | j <;> by_cases hij : i = j <;>
        simp [D, idxOf, partOf, hij, complexGaussianRealCovariance_inl_inl,
          complexGaussianRealCovariance_inl_inr, complexGaussianRealCovariance_inr_inl,
          complexGaussianRealCovariance_inr_inr]
    rw [hcov_map, hfactor a, hfactor b, hcov_target]
    split_ifs with hab
    · have hma : AEStronglyMeasurable (fun z : ℂ ↦ complexToR2 z (partOf a))
          (μ₀.map fun q : ι → ℂ ↦ q (idxOf b)) := Measurable.aestronglyMeasurable (by fun_prop)
      have hmb : AEStronglyMeasurable (fun z : ℂ ↦ complexToR2 z (partOf b))
          (μ₀.map fun q : ι → ℂ ↦ q (idxOf b)) := Measurable.aestronglyMeasurable (by fun_prop)
      rw [hab, ← covariance_map hma hmb (measurable_pi_apply (idxOf b)).aemeasurable,
        (hmp (idxOf b)).map_eq]
      have hS2 : ((d (idxOf b) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
        rw [show ((d (idxOf b) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
            Matrix.diagonal (fun _ : Fin 2 ↦ d (idxOf b) / 2) by
          ext r c; by_cases hrc : r = c <;> simp [hrc]]
        exact Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ div_nonneg (hd _) (by positivity)
      have hce := covariance_eval_multivariateGaussian (μ := complexToR2 0) hS2
        (partOf a) (partOf b)
      rw [← map_complexToR2_complexGaussian1D 0 (hd (idxOf b)),
        covariance_map (by fun_prop) (by fun_prop) (by fun_prop)] at hce
      simpa [Function.comp_def] using hce
    · have hind_ab := (hind.indepFun hab).comp
        (by fun_prop : Measurable fun z : ℂ ↦ complexToR2 z (partOf a))
        (by fun_prop : Measurable fun z : ℂ ↦ complexToR2 z (partOf b))
      have hmem_k : ∀ k : ι ⊕ ι,
          MemLp ((fun z : ℂ ↦ complexToR2 z (partOf k)) ∘ fun q : ι → ℂ ↦ q (idxOf k)) 2 μ₀ := by
        intro k
        have h1 : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x (partOf k)) 2
            ((complexGaussian1D 0 (d (idxOf k))).map complexToR2) := by
          rw [map_complexToR2_complexGaussian1D 0 (hd (idxOf k))]
          exact IsGaussian.memLp_dual _ (EuclideanSpace.proj (partOf k)) 2 (by simp)
        have h2 := h1.comp_of_map complexToR2.measurable.aemeasurable
        rw [← (hmp (idxOf k)).map_eq] at h2
        exact h2.comp_of_map (measurable_pi_apply (idxOf k)).aemeasurable
      exact hind_ab.covariance_eq_zero (hmem_k a) (hmem_k b)
/-- Uncurrying an iterated finite product measure on `ℂ` preserves measure. -/
theorem measurePreserving_uncurry_pi {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → β → Measure ℂ) [∀ a b, SigmaFinite (μ a b)] :
    MeasurePreserving (fun (f : α → β → ℂ) (p : α × β) ↦ f p.1 p.2)
      (Measure.pi fun a ↦ Measure.pi fun b ↦ μ a b)
      (Measure.pi fun p : α × β ↦ μ p.1 p.2) where
  measurable := by fun_prop
  map_eq := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    have hpre : (fun (f : α → β → ℂ) (p : α × β) ↦ f p.1 p.2) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun a ↦ Set.univ.pi fun b ↦ s (a, b)) := by ext f; simp [Prod.forall]
    rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p ↦ μ p.1 p.2 (s p)).symm
private lemma measurePreserving_sumElim_prod_pi {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : ι → Measure ℂ) (ν : κ → Measure ℂ) [∀ i, SigmaFinite (μ i)] [∀ j, SigmaFinite (ν j)] :
    MeasurePreserving (fun (p : (ι → ℂ) × (κ → ℂ)) ↦ Sum.elim p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi (Sum.elim μ ν)) := by
  have : ∀ k : ι ⊕ κ, SigmaFinite (Sum.elim μ ν k) :=
    fun k ↦ by rcases k with i | j <;> dsimp <;> infer_instance
  have hmp := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : ι ⊕ κ ↦ ℂ) (Sum.elim μ ν)
  have hfun : (fun (p : (ι → ℂ) × (κ → ℂ)) ↦ Sum.elim p.1 p.2) =
      (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ ↦ ℂ).symm := by
    funext p; ext k; rcases k with i | j <;> rfl
  rw [hfun]; exact hmp
/-- Stacking two independent product-Gaussian complex vectors yields a `Sum.elim` product
Gaussian law. -/
theorem hasLaw_sumElim_complexGaussian1D {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℂ} {Y : Ω → κ → ℂ} {d₁ : ι → ℝ} {d₂ : κ → ℝ} (hXY : X ⟂ᵢ[P] Y)
    (hX : HasLaw X (Measure.pi fun i ↦ complexGaussian1D 0 (d₁ i)) P)
    (hY : HasLaw Y (Measure.pi fun j ↦ complexGaussian1D 0 (d₂ j)) P) :
    HasLaw (fun ω ↦ Sum.elim (X ω) (Y ω))
      (Measure.pi fun idx ↦ complexGaussian1D 0 (Sum.elim d₁ d₂ idx)) P := by
  have h := (measurePreserving_sumElim_prod_pi (fun i ↦ complexGaussian1D 0 (d₁ i))
    (fun j ↦ complexGaussian1D 0 (d₂ j))).fun_comp_hasLaw (hXY.hasLaw_prod hX hY)
  have hm : Sum.elim (fun i ↦ complexGaussian1D 0 (d₁ i)) (fun j ↦ complexGaussian1D 0 (d₂ j)) =
      fun idx ↦ complexGaussian1D 0 (Sum.elim d₁ d₂ idx) := by
    funext idx; rcases idx with i | j <;> rfl
  rwa [hm] at h
private lemma continuous_sum_fin {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section II: RIS phase-shift matrix and cascaded downlink channel -/
/-- Complex reflection coefficient $v_n = \alpha \exp(j \theta)$ of a single RIS reflecting
element with amplitude reflection factor $\alpha \in \mathbb{R}$ and induced phase shift
$\theta \in \mathbb{R}$. -/
noncomputable def risReflectionEntry (α θ : ℝ) : ℂ :=
  (α : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
theorem risReflectionEntry_def :
    risReflectionEntry = fun α θ : ℝ ↦ (α : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl
@[simp, grind =] theorem risReflectionEntry_apply (α θ : ℝ) :
    risReflectionEntry α θ = (α : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl
/-- Modulus of a single RIS reflection coefficient equals `|α|`. -/
theorem norm_risReflectionEntry (α θ : ℝ) : ‖risReflectionEntry α θ‖ = |α| := by
  rw [risReflectionEntry_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_I_mul_ofReal, mul_one]
/-- For nonnegative amplitude `0 ≤ α`, the modulus of `risReflectionEntry α θ` equals `α`. -/
theorem norm_risReflectionEntry_of_nonneg {α : ℝ} (hα : 0 ≤ α) (θ : ℝ) :
    ‖risReflectionEntry α θ‖ = α := by rw [norm_risReflectionEntry, abs_of_nonneg hα]
private lemma risReflectionEntry_mul_star (α θ : ℝ) :
    risReflectionEntry α θ * star (risReflectionEntry α θ) = ((α ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_risReflectionEntry,
    sq_abs]
/-- RIS reflect beamforming vector $\mathbf{v} \in \mathbb{C}^N$ with entries
$v_n = \alpha_n \exp(j \theta_n)$. -/
noncomputable def risReflectionVec {N : ℕ} (α θ : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ risReflectionEntry (α n) (θ n)
theorem risReflectionVec_def {N : ℕ} :
    risReflectionVec (N := N) = fun α θ n ↦ risReflectionEntry (α n) (θ n) := by rfl
/-- Coordinate evaluation of `risReflectionVec`. -/
@[simp, grind =] theorem risReflectionVec_apply {N : ℕ} (α θ : Fin N → ℝ) (n : Fin N) :
    risReflectionVec α θ n = risReflectionEntry (α n) (θ n) := by rfl
/-- Diagonal RIS phase-shift response matrix
$\boldsymbol{\Theta} = \mathrm{diag}(\mathbf{v}) \in \mathbb{C}^{N \times N}$. -/
noncomputable def risPhaseShiftMatrix {N : ℕ} (α θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (risReflectionVec α θ)
theorem risPhaseShiftMatrix_def {N : ℕ} :
    risPhaseShiftMatrix (N := N) = fun α θ ↦ Matrix.diagonal (risReflectionVec α θ) := by rfl
@[simp, grind =] theorem risPhaseShiftMatrix_apply {N : ℕ} (α θ : Fin N → ℝ) :
    risPhaseShiftMatrix α θ = Matrix.diagonal (risReflectionVec α θ) := by rfl
/-- Gram product $\boldsymbol{\Theta}\boldsymbol{\Theta}^H$ of the RIS phase-shift matrix equals
$\mathrm{diag}(\alpha_1^2, \dots, \alpha_N^2)$, cancelling all phase shifts $\theta_n$. -/
theorem risPhaseShiftMatrix_mul_conjTranspose {N : ℕ} (α θ : Fin N → ℝ) :
    risPhaseShiftMatrix α θ * (risPhaseShiftMatrix α θ)ᴴ =
      Matrix.diagonal (fun n ↦ ((α n ^ 2 : ℝ) : ℂ)) := by
  rw [risPhaseShiftMatrix_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1; ext n; exact risReflectionEntry_mul_star (α n) (θ n)
/-- Under unit reflection amplitudes $\alpha_n = 1$ for all $n$, the RIS phase-shift matrix is
unitary: $\boldsymbol{\Theta}\boldsymbol{\Theta}^H = I_N$. -/
theorem risPhaseShiftMatrix_mul_conjTranspose_of_unit {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ n, α n = 1) (θ : Fin N → ℝ) :
    risPhaseShiftMatrix α θ * (risPhaseShiftMatrix α θ)ᴴ = 1 := by
  rw [risPhaseShiftMatrix_mul_conjTranspose]
  convert Matrix.diagonal_one using 2; ext n; simp [hα n]
/-- Line-of-sight row channel $\mathbf{h}_{1,m}^s = \sqrt{\beta_1}\,[h_{1,1}, \dots, h_{1,N}]
\in \mathbb{C}^{1 \times N}$ between an access point and an $N$-element RIS. -/
noncomputable def losChannelRow {N : ℕ} (β₁ : ℝ) (h₁Small : Fin N → ℂ) : Matrix Unit (Fin N) ℂ :=
  Matrix.of fun _ n ↦ (Real.sqrt β₁ : ℂ) * h₁Small n
theorem losChannelRow_def {N : ℕ} : losChannelRow (N := N) =
      fun β₁ h₁Small ↦ Matrix.of fun _ n ↦ (Real.sqrt β₁ : ℂ) * h₁Small n := by rfl
/-- Entry evaluation of `losChannelRow`. -/
@[simp, grind =]
theorem losChannelRow_apply {N : ℕ} (β₁ : ℝ) (h₁Small : Fin N → ℂ) (u : Unit) (n : Fin N) :
    losChannelRow β₁ h₁Small u n = (Real.sqrt β₁ : ℂ) * h₁Small n := by rfl
/-- Total cascaded-plus-direct channel random variable
$g_{m,k}(\omega) = \sum_{s=1}^S \mathbf{h}_{1,m}^s \boldsymbol{\Theta} \mathbf{h}_{2,k}^s(\omega)
+ h_{d,k}^m(\omega)$ between access point $m$ and user $k$. -/
def totalChannelRV {Ω : Type*} {M K S N : ℕ}
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (h₂ : Fin S → Fin K → Ω → Fin N → ℂ) (hd : Fin M → Fin K → Ω → ℂ)
    (m : Fin M) (k : Fin K) (ω : Ω) : ℂ :=
  (∑ s : Fin S, ((h₁ m s * Θ) *ᵥ h₂ s k ω) ()) + hd m k ω
theorem totalChannelRV_def {Ω : Type*} {M K S N : ℕ} :
    totalChannelRV (Ω := Ω) (M := M) (K := K) (S := S) (N := N) =
      fun h₁ Θ h₂ hd m k ω ↦ (∑ s : Fin S, ((h₁ m s * Θ) *ᵥ h₂ s k ω) ()) + hd m k ω := by rfl
@[simp, grind =] theorem totalChannelRV_apply {Ω : Type*} {M K S N : ℕ}
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (h₂ : Fin S → Fin K → Ω → Fin N → ℂ) (hd : Fin M → Fin K → Ω → ℂ)
    (m : Fin M) (k : Fin K) (ω : Ω) : totalChannelRV h₁ Θ h₂ hd m k ω =
      (∑ s : Fin S, ((h₁ m s * Θ) *ᵥ h₂ s k ω) ()) + hd m k ω := by rfl
/-- Total channel variance $\rho_{m,k} = \sum_{s=1}^S \beta_{2,k}^s
\mathrm{Re}((\mathbf{h}_{1,m}^s \boldsymbol{\Theta} \boldsymbol{\Theta}^H
(\mathbf{h}_{1,m}^s)^H)_{1,1}) + \beta_{d,k}^m$. -/
def totalChannelVar {S N : ℕ} (β₂ : Fin S → ℝ) (h₁m : Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : ℝ) : ℝ :=
  (∑ s : Fin S, β₂ s * ((h₁m s * Θ * Θᴴ * (h₁m s)ᴴ) () ()).re) + βd
theorem totalChannelVar_def {S N : ℕ} : totalChannelVar (S := S) (N := N) =
      fun β₂ h₁m Θ βd ↦ (∑ s : Fin S, β₂ s * ((h₁m s * Θ * Θᴴ * (h₁m s)ᴴ) () ()).re) + βd := by
  rfl
@[simp, grind =] theorem totalChannelVar_apply {S N : ℕ} (β₂ : Fin S → ℝ)
    (h₁m : Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : ℝ) :
    totalChannelVar β₂ h₁m Θ βd =
      (∑ s : Fin S, β₂ s * ((h₁m s * Θ * Θᴴ * (h₁m s)ᴴ) () ()).re) + βd := by rfl
/-- Cross-AP channel covariance $c_{m,m',k} = \mathbb{E}[g_{m,k}\overline{g_{m',k}}]$ for user
$k$, capturing the shared user-to-RIS Rayleigh fading links across access points $m$ and $m'$. -/
def totalChannelCov {M K S N : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (βd : Fin M → Fin K → ℝ) (m m' : Fin M) (k : Fin K) : ℂ :=
  (∑ s : Fin S, (β₂ s k : ℂ) * (h₁ m s * Θ * Θᴴ * (h₁ m' s)ᴴ) () ()) +
    if m = m' then (βd m k : ℂ) else 0
theorem totalChannelCov_def {M K S N : ℕ} :
    totalChannelCov (M := M) (K := K) (S := S) (N := N) = fun β₂ h₁ Θ βd m m' k ↦
      (∑ s : Fin S, (β₂ s k : ℂ) * (h₁ m s * Θ * Θᴴ * (h₁ m' s)ᴴ) () ()) +
        if m = m' then (βd m k : ℂ) else 0 := by rfl
@[simp, grind =] theorem totalChannelCov_apply {M K S N : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (βd : Fin M → Fin K → ℝ) (m m' : Fin M) (k : Fin K) : totalChannelCov β₂ h₁ Θ βd m m' k =
      (∑ s : Fin S, (β₂ s k : ℂ) * (h₁ m s * Θ * Θᴴ * (h₁ m' s)ᴴ) () ()) +
        if m = m' then (βd m k : ℂ) else 0 := by rfl
/-- Scalar quadratic form `(h₁ * Θ * Θᴴ * h₁ᴴ) () ()` equals the real-valued squared Euclidean
row norm `∑ n, ‖(h₁ * Θ) () n‖ ^ 2` cast to `ℂ`. -/
theorem mul_ris_conjTranspose_entry_eq_sum_norm_sq {N : ℕ} (h₁s : Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    (h₁s * Θ * Θᴴ * h₁sᴴ) () () = ((∑ n : Fin N, ‖(h₁s * Θ) () n‖ ^ 2 : ℝ) : ℂ) := by
  have hassoc : h₁s * Θ * Θᴴ * h₁sᴴ = (h₁s * Θ) * (h₁s * Θ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
/-- Reformulation of `totalChannelVar` as a sum of nonnegative squared Euclidean norms. -/
theorem totalChannelVar_eq_sum_norm_sq {S N : ℕ} (β₂ : Fin S → ℝ)
    (h₁m : Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : ℝ) :
    totalChannelVar β₂ h₁m Θ βd =
      (∑ s : Fin S, β₂ s * ∑ n : Fin N, ‖(h₁m s * Θ) () n‖ ^ 2) + βd := by
  rw [totalChannelVar_apply]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_ris_conjTranspose_entry_eq_sum_norm_sq, Complex.ofReal_re]
/-- Nonnegativity of the total channel variance $\rho_{m,k}$ when all pathloss attenuation
coefficients are nonnegative. -/
theorem totalChannelVar_nonneg {S N : ℕ} {β₂ : Fin S → ℝ} (hβ₂ : ∀ s, 0 ≤ β₂ s)
    (h₁m : Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) {βd : ℝ} (hβd : 0 ≤ βd) :
    0 ≤ totalChannelVar β₂ h₁m Θ βd := by
  rw [totalChannelVar_eq_sum_norm_sq]
  exact add_nonneg
    (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hβ₂ s) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hβd
/-- Self-covariance `totalChannelCov β₂ h₁ Θ βd m m k` equals `totalChannelVar` cast to `ℂ`. -/
theorem totalChannelCov_self {M K S N : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (βd : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) : totalChannelCov β₂ h₁ Θ βd m m k =
      (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k) : ℂ) := by
  rw [totalChannelCov_apply, totalChannelVar_eq_sum_norm_sq]
  simp only [↓reduceIte, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_ris_conjTranspose_entry_eq_sum_norm_sq, Complex.ofReal_sum]
/-- Hermitian symmetry `star (c_{m,m',k}) = c_{m',m,k}` of the cross-AP channel covariance. -/
theorem star_totalChannelCov {M K S N : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (βd : Fin M → Fin K → ℝ) (m m' : Fin M) (k : Fin K) :
    star (totalChannelCov β₂ h₁ Θ βd m m' k) = totalChannelCov β₂ h₁ Θ βd m' m k := by
  rw [totalChannelCov_apply, totalChannelCov_apply, star_add, star_sum]; congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmat : star ((h₁ m s * Θ * Θᴴ * (h₁ m' s)ᴴ) () ()) =
        (h₁ m' s * Θ * Θᴴ * (h₁ m s)ᴴ) () () := by
      rw [← Matrix.conjTranspose_apply]
      refine congrArg (fun M : Matrix Unit Unit ℂ ↦ M () ()) ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        Matrix.mul_assoc]
    rw [star_mul', hmat, Complex.star_def, Complex.conj_ofReal]
  · by_cases hm : m = m' <;> simp [hm, eq_comm]
/-- Under unit RIS reflection amplitudes $\alpha_n = 1$, `totalChannelVar` is independent of the
RIS phase shifts $\theta$. -/
theorem totalChannelVar_indep_of_phase {S N : ℕ} (β₂ : Fin S → ℝ)
    (h₁m : Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    (θ : Fin N → ℝ) (βd : ℝ) :
    totalChannelVar β₂ h₁m (risPhaseShiftMatrix α θ) βd = totalChannelVar β₂ h₁m 1 βd := by
  rw [totalChannelVar_apply, totalChannelVar_apply]; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mul_assoc (h₁m s) (risPhaseShiftMatrix α θ),
    risPhaseShiftMatrix_mul_conjTranspose_of_unit hα θ]; simp
/-- Under unit RIS reflection amplitudes $\alpha_n = 1$, `totalChannelCov` is independent of the
RIS phase shifts $\theta$. -/
theorem totalChannelCov_indep_of_phase {M K S N : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    (θ : Fin N → ℝ) (βd : Fin M → Fin K → ℝ) (m m' : Fin M) (k : Fin K) :
    totalChannelCov β₂ h₁ (risPhaseShiftMatrix α θ) βd m m' k =
      totalChannelCov β₂ h₁ 1 βd m m' k := by
  rw [totalChannelCov_apply, totalChannelCov_apply]; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mul_assoc (h₁ m s) (risPhaseShiftMatrix α θ),
    risPhaseShiftMatrix_mul_conjTranspose_of_unit hα θ]; simp
/-- Proper complex Gaussian law $g_{m,k} \sim \mathcal{CN}(0, \rho_{m,k})$ of the cascaded RIS
plus direct downlink channel for deterministic RIS matrix $\boldsymbol{\Theta}$. -/
theorem hasLaw_totalChannelRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M K S N : ℕ} (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {β₂ : Fin S → Fin K → ℝ} {βd : Fin M → Fin K → ℝ}
    {h₂ : Fin S → Fin K → Ω → Fin N → ℂ} {hd : Fin M → Fin K → Ω → ℂ}
    (m : Fin M) (k : Fin K) (hβ₂ : ∀ s, 0 ≤ β₂ s k) (hβd : 0 ≤ βd m k)
    (hh₂ : ∀ s, HasLaw (h₂ s k) (properComplexGaussianMeasure 0 ((β₂ s k : ℂ) • 1)) P)
    (hhd : HasLaw (hd m k) (complexGaussian1D 0 (βd m k)) P)
    (hh₂_indep : iIndepFun (fun s ↦ h₂ s k) P) (hh₂_hd : (fun ω s ↦ h₂ s k ω) ⟂ᵢ[P] hd m k) :
    HasLaw (totalChannelRV h₁ Θ h₂ hd m k)
      (complexGaussian1D 0 (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k))) P := by
  have : IsProbabilityMeasure P := hhd.isProbabilityMeasure
  have hh₂_pi : ∀ s : Fin S,
      HasLaw (h₂ s k) (Measure.pi fun _ : Fin N ↦ complexGaussian1D 0 (β₂ s k)) P := by
    intro s
    have hdiag : ((β₂ s k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
        Matrix.diagonal (fun _ : Fin N ↦ (β₂ s k : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← properComplexGaussianMeasure_zero_diagonal_eq_pi (fun _ : Fin N ↦ hβ₂ s), ← hdiag]
    exact hh₂ s
  have hh₂_vec : HasLaw (fun ω (p : Fin S × Fin N) ↦ h₂ p.1 k ω p.2)
      (Measure.pi fun p : Fin S × Fin N ↦ complexGaussian1D 0 (β₂ p.1 k)) P :=
    (measurePreserving_uncurry_pi
      (fun s (_ : Fin N) ↦ complexGaussian1D 0 (β₂ s k))).fun_comp_hasLaw
      (hh₂_indep.hasLaw_pi hh₂_pi)
  have hhd_unit : HasLaw (fun ω (_ : Unit) ↦ hd m k ω)
      (Measure.pi fun _ : Unit ↦ complexGaussian1D 0 (βd m k)) P :=
    (measurePreserving_funUnique (complexGaussian1D 0 (βd m k)) Unit).symm.fun_comp_hasLaw hhd
  have hind_flat :
      (fun ω (p : Fin S × Fin N) ↦ h₂ p.1 k ω p.2) ⟂ᵢ[P] (fun ω (_ : Unit) ↦ hd m k ω) :=
    hh₂_hd.comp
      (by fun_prop : Measurable fun (f : Fin S → Fin N → ℂ) (p : Fin S × Fin N) ↦ f p.1 p.2)
      (by fun_prop : Measurable fun (z : ℂ) (_ : Unit) ↦ z)
  let d : (Fin S × Fin N) ⊕ Unit → ℝ := Sum.elim (fun p ↦ β₂ p.1 k) (fun _ ↦ βd m k)
  have hd_nonneg : ∀ idx, 0 ≤ d idx := by rintro (p | _); exacts [hβ₂ p.1, hβd]
  let D : Matrix ((Fin S × Fin N) ⊕ Unit) ((Fin S × Fin N) ⊕ Unit) ℂ :=
    Matrix.diagonal fun idx ↦ (d idx : ℂ)
  have hD_psd : D.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun idx ↦ Complex.nonneg_iff.mpr ⟨hd_nonneg idx, rfl⟩
  let Z : Ω → ((Fin S × Fin N) ⊕ Unit) → ℂ :=
    fun ω ↦ Sum.elim (fun p ↦ h₂ p.1 k ω p.2) (fun _ ↦ hd m k ω)
  have hZ_law : HasLaw Z (properComplexGaussianMeasure 0 D) P := by
    rw [properComplexGaussianMeasure_zero_diagonal_eq_pi hd_nonneg]
    exact hasLaw_sumElim_complexGaussian1D hind_flat hh₂_vec hhd_unit
  let L : Matrix Unit ((Fin S × Fin N) ⊕ Unit) ℂ :=
    Matrix.of fun _ idx ↦ Sum.elim (fun p : Fin S × Fin N ↦ (h₁ m p.1 * Θ) () p.2) (fun _ ↦ 1) idx
  have haff := hZ_law.affine_properComplexGaussianMeasure hD_psd L 0
  have hcov_eq : L * D * Lᴴ =
      Matrix.of (fun _ _ : Unit ↦ (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k) : ℂ)) := by
    ext ⟨⟩ ⟨⟩; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Matrix.mul_diagonal, D, L, Matrix.of_apply, Matrix.conjTranspose_apply,
      Sum.elim_inl, Sum.elim_inr, d, Fintype.sum_unique, one_mul, star_one, mul_one,
      totalChannelVar_eq_sum_norm_sq, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc (h₁ m s * Θ) () n * (β₂ s k : ℂ) * (starRingEnd ℂ) ((h₁ m s * Θ) () n)
        = (β₂ s k : ℂ) * ((h₁ m s * Θ) () n * (starRingEnd ℂ) ((h₁ m s * Θ) () n)) := by ring
      _ = (β₂ s k : ℂ) * ((‖(h₁ m s * Θ) () n‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Matrix.mulVec_zero, add_zero, hcov_eq] at haff
  have heval : HasLaw (fun u : Unit → ℂ ↦ u ())
      (complexGaussian1D 0 (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)))
      (properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Unit ↦
          (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k) : ℂ))) := by
    refine ⟨(measurable_pi_apply ()).aemeasurable, ?_⟩; rw [complexGaussian1D_def]; rfl
  convert heval.fun_comp haff using 1; funext ω
  simp only [totalChannelRV_apply, add_zero, Matrix.mulVec, dotProduct, L, Z, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    one_mul]
/-- Under random measurable RIS phase shifts $\theta(\omega)$ independent of the small-scale
fading channels $(\mathbf{h}_{2,k}^s, h_{d,k}^m)$ and unit reflection amplitudes $\alpha_n = 1$,
the total channel $g_{m,k}$ still has the exact Gaussian law $\mathcal{CN}(0, \rho_{m,k})$ with
$\boldsymbol{\Theta} = I_N$, independent of the distribution of $\theta$. -/
theorem hasLaw_totalChannelRV_randomPhase {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M K S N : ℕ} (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    {α : Fin N → ℝ} (hα : ∀ n, α n = 1) {θ : Ω → Fin N → ℝ} (hθ_meas : AEMeasurable θ P)
    {β₂ : Fin S → Fin K → ℝ} {βd : Fin M → Fin K → ℝ}
    {h₂ : Fin S → Fin K → Ω → Fin N → ℂ} {hd : Fin M → Fin K → Ω → ℂ}
    (m : Fin M) (k : Fin K) (hβ₂ : ∀ s, 0 ≤ β₂ s k) (hβd : 0 ≤ βd m k)
    (hh₂ : ∀ s, HasLaw (h₂ s k) (properComplexGaussianMeasure 0 ((β₂ s k : ℂ) • 1)) P)
    (hhd : HasLaw (hd m k) (complexGaussian1D 0 (βd m k)) P)
    (hh₂_indep : iIndepFun (fun s ↦ h₂ s k) P) (hh₂_hd : (fun ω s ↦ h₂ s k ω) ⟂ᵢ[P] hd m k)
    (hθ_indep : θ ⟂ᵢ[P] (fun ω ↦ (fun s ↦ h₂ s k ω, hd m k ω))) :
    HasLaw (fun ω ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m k ω)
      (complexGaussian1D 0 (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) 1 (βd m k))) P := by
  have : IsProbabilityMeasure P := hhd.isProbabilityMeasure
  let μθ : Measure (Fin N → ℝ) := P.map θ
  have hθ_law : HasLaw θ μθ P := hasLaw_map hθ_meas
  have : IsProbabilityMeasure μθ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hθ_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let μh₂ : Measure (Fin S → Fin N → ℂ) :=
    Measure.pi fun s ↦ properComplexGaussianMeasure 0 ((β₂ s k : ℂ) • 1)
  let μW : Measure ((Fin S → Fin N → ℂ) × ℂ) := μh₂.prod (complexGaussian1D 0 (βd m k))
  have hW_law : HasLaw (fun ω ↦ (fun s ↦ h₂ s k ω, hd m k ω)) μW P :=
    hh₂_hd.hasLaw_prod (hh₂_indep.hasLaw_pi hh₂) hhd
  have hpair_law : HasLaw (fun ω ↦ (θ ω, (fun s ↦ h₂ s k ω, hd m k ω))) (μθ.prod μW) P :=
    hθ_indep.hasLaw_prod hθ_law hW_law
  let F : (Fin N → ℝ) × ((Fin S → Fin N → ℂ) × ℂ) → ℂ :=
    fun q ↦ (∑ s : Fin S, ((h₁ m s * risPhaseShiftMatrix α q.1) *ᵥ q.2.1 s) ()) + q.2.2
  have hF_cont : Continuous F := by
    refine Continuous.add (continuous_sum_fin _ _ fun s _ ↦ ?_) (by fun_prop)
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, risPhaseShiftMatrix_apply]
    refine continuous_sum_fin _ _ fun n _ ↦ Continuous.mul (continuous_sum_fin _ _ fun l _ ↦ ?_) ?_
    · refine Continuous.mul continuous_const ?_
      have hcoord : Continuous fun q : (Fin N → ℝ) × ((Fin S → Fin N → ℂ) × ℂ) ↦ q.1 n :=
        (continuous_apply n).comp continuous_fst
      by_cases hln : l = n
      · subst hln
        simp only [Matrix.diagonal_apply_eq, risReflectionVec_apply, risReflectionEntry_apply]
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp hcoord)))
      · simp [hln, continuous_const]
    · exact (continuous_apply n).comp ((continuous_apply s).comp
        (continuous_fst.comp continuous_snd))
  have hF_meas : Measurable F := hF_cont.measurable
  let target := complexGaussian1D 0 (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) 1 (βd m k))
  have hslice : ∀ ϑ : Fin N → ℝ, μW.map (fun w ↦ F (ϑ, w)) = target := by
    intro ϑ
    let h₁Full : Fin (M + 1) → Fin S → Matrix Unit (Fin N) ℂ := fun _ s ↦ h₁ m s
    let β₂Full : Fin S → Fin (K + 1) → ℝ := fun s _ ↦ β₂ s k
    let βdFull : Fin (M + 1) → Fin (K + 1) → ℝ := fun _ _ ↦ βd m k
    let h₂W : Fin S → Fin (K + 1) → ((Fin S → Fin N → ℂ) × ℂ) → Fin N → ℂ := fun s _ w ↦ w.1 s
    let hdW : Fin (M + 1) → Fin (K + 1) → ((Fin S → Fin N → ℂ) × ℂ) → ℂ := fun _ _ w ↦ w.2
    have hmp_fst : MeasurePreserving Prod.fst μW μh₂ := measurePreserving_fst
    have hmp_snd : MeasurePreserving Prod.snd μW (complexGaussian1D 0 (βd m k)) :=
      measurePreserving_snd
    have hh₂W : ∀ s, HasLaw (h₂W s 0)
        (properComplexGaussianMeasure 0 ((β₂Full s 0 : ℂ) • 1)) μW :=
      fun s ↦ ((measurePreserving_eval _ s).comp hmp_fst).hasLaw
    have hhdW : HasLaw (hdW 0 0) (complexGaussian1D 0 (βdFull 0 0)) μW := hmp_snd.hasLaw
    have hh₂W_indep : iIndepFun (fun s ↦ h₂W s 0) μW := by
      rw [iIndepFun_iff_hasLaw_pi_pi hh₂W]; exact hmp_fst.hasLaw
    have hh₂W_hdW : (fun w s ↦ h₂W s 0 w) ⟂ᵢ[μW] hdW 0 0 := by
      rw [indepFun_iff_hasLaw_prodMk_prod hmp_fst.hasLaw hhdW]; exact HasLaw.id
    have hlaw_ϑ := hasLaw_totalChannelRV h₁Full (risPhaseShiftMatrix α ϑ) (0 : Fin (M + 1))
      (0 : Fin (K + 1)) hβ₂ hβd hh₂W hhdW hh₂W_indep hh₂W_hdW
    have hvar_eq : totalChannelVar (fun s ↦ β₂Full s 0) (h₁Full 0) (risPhaseShiftMatrix α ϑ)
        (βdFull 0 0) = totalChannelVar (fun s ↦ β₂ s k) (h₁ m) 1 (βd m k) :=
      totalChannelVar_indep_of_phase (fun s ↦ β₂ s k) (h₁ m) hα ϑ (βd m k)
    rw [hvar_eq] at hlaw_ϑ; exact hlaw_ϑ.map_eq
  have hF_law : HasLaw F target (μθ.prod μW) := by
    refine ⟨hF_meas.aemeasurable, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hF_meas hA, Measure.prod_apply (hF_meas hA)]
    have hsec : ∀ ϑ : Fin N → ℝ, μW (Prod.mk ϑ ⁻¹' (F ⁻¹' A)) = target A := by
      intro ϑ
      have hm_sec : Measurable fun w : (Fin S → Fin N → ℂ) × ℂ ↦ F (ϑ, w) :=
        hF_meas.comp (measurable_const.prodMk measurable_id)
      rw [← hslice ϑ, Measure.map_apply hm_sec hA]; rfl
    simp_rw [hsec]; simp
  convert hF_law.fun_comp hpair_law using 1; rfl

end Papers.arxiv_2105_02986
