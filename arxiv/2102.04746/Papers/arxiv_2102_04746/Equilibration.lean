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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2102_04746.MeshPoincare
public import Papers.arxiv_2102_04746.Models
public import Papers.arxiv_2102_04746.SpeciesModels
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Abundance Density Reconstruction and Smooth Flux Equilibration

Formalizes Section 6.1 of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian
Stenseth, *Modeling the process of speciation using a multi-scale framework including error
estimates* (`arXiv:2102.04746v2`), under standard Lean axioms.

## Main declarations

* `replaceCoord`, `contDiff_replaceCoord`, `spatialGrad_add`, `spatialGrad_sum`, `spatialDiv_add`,
  `spatialDiv_neg`, `spatialDiv_sum`: coordinate replacement and spatial differential linearity.
* `speciesDensityRec`, `globalDensityRec`, `globalDensityRecH01`, `contDiff_globalDensityRec`,
  `globalDensityRecH01_mem_H01Nonneg`, `h01ValueL_globalDensityRecH01_ae`,
  `h01GradL_globalDensityRecH01_ae`: species and global density reconstructions.
* `speciesDiscreteResidual`, `globalDiscreteResidual`, `discFluxSpecies`, `remFluxSpecies`,
  `discFluxTotal`, `remFluxTotal`, `equilibratedFluxTotal`,
  `equilibratedFluxTotal_eq_discFluxTotal_add_remFluxTotal`,
  `matVec_grad_globalDensityRec_add_equilibratedFluxTotal`: residuals, fluxes, and cancellation.
* `contDiff_remFluxSpecies`, `tau_mul_spatialDiv_discFluxSpecies_eq`,
  `tau_mul_spatialDiv_remFluxSpecies_eq`, `hDivTest_of_contDiff`, `hDivOfContDiff`,
  `strong_flux_equilibration`, `equilibratedFluxTotalHDiv`, `equilibratedFluxTotalHDiv_div_ae`:
  divergence identities, canonical `SobolevDiv.HDiv` conformity, and strong flux equilibration.

## Source correspondence

* Section 6.1 (`\label{sub:reconstruction}`, `\label{construct_pop_density}`,
  `\label{def:species}`): `speciesDensityRec`, `globalDensityRec`, `globalDensityRecH01`.
* Section 6.1 (`\label{addlabel1}`, `\label{def:sigma_disc}`, `\label{def:sigma_rem}`,
  `\label{def_discre_flux}`): `speciesDiscreteResidual`, `globalDiscreteResidual`,
  `discFluxSpecies`, `remFluxSpecies`, `discFluxTotal`, `remFluxTotal`, `equilibratedFluxTotal`,
  `equilibratedFluxTotal_eq_discFluxTotal_add_remFluxTotal`,
  `matVec_grad_globalDensityRec_add_equilibratedFluxTotal`.
* Section 6.1, Prop. 6.1 (`\label{Prop:StrongEquilibration}`, `\label{ass:equilibration2}`,
  eqs. 6.8a–6.8b): `tau_mul_spatialDiv_discFluxSpecies_eq`, `tau_mul_spatialDiv_remFluxSpecies_eq`,
  `hDivTest_of_contDiff`, `hDivOfContDiff`, `strong_flux_equilibration`,
  `strong_flux_equilibration_plmInteractionOp`, `equilibratedFluxTotalHDiv`,
  `equilibratedFluxTotalHDiv_field_ae`, `equilibratedFluxTotalHDiv_div_ae`,
  `setIntegral_tau_mul_div_equilibratedFluxTotal_eq`.

## Formalization notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746
open MeasureTheory Set Filter TopologicalSpace Bornology Matrix
open scoped Distributions ENNReal InnerProductSpace Topology NNReal Gradient ContDiff Interval

variable {s d : ℕ}

/-! ### 1. Coordinate replacement and pointwise spatial calculus helpers -/
private lemma contDiff_coord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {F : X → Euc d} (hF : ContDiff ℝ n F) (j : Fin d) :
    ContDiff ℝ n (fun x ↦ (F x).ofLp j) := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hF
/-- Coordinate replacement $x[j \mapsto \zeta] \in \mathbb{R}^d$, replacing coordinate $j$ with
$\zeta$. -/
def replaceCoord (x : Euc d) (j : Fin d) (ζ : ℝ) : Euc d :=
  WithLp.toLp 2 (Function.update x.ofLp j ζ)
lemma replaceCoord_def (x : Euc d) (j : Fin d) (ζ : ℝ) :
    replaceCoord x j ζ = WithLp.toLp 2 (Function.update x.ofLp j ζ) := by rfl
@[simp, grind =] lemma replaceCoord_same (x : Euc d) (j : Fin d) (ζ : ℝ) :
    replaceCoord x j ζ j = ζ := by classical simp [replaceCoord]
@[simp, grind =] lemma replaceCoord_ne (x : Euc d) {j k : Fin d} (ζ : ℝ) (h : k ≠ j) :
    replaceCoord x j ζ k = x k := by classical simp [replaceCoord, h]
@[simp, grind =] lemma replaceCoord_self (x : Euc d) (j : Fin d) : replaceCoord x j (x j) = x := by
  ext k; by_cases hk : k = j <;> simp [hk]
/-- Representation of `replaceCoord` as a rank-one affine update along the $j$-th basis vector. -/
lemma replaceCoord_eq_add_smul_single (x : Euc d) (j : Fin d) (ζ : ℝ) :
    replaceCoord x j ζ = x + (ζ - x j) • EuclideanSpace.single j (1 : ℝ) := by
  ext k; by_cases hk : k = j
  · subst hk; simp [PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same]
  · simp [hk, PiLp.add_apply, PiLp.smul_apply]
@[simp] lemma replaceCoord_add_single (x : Euc d) (j : Fin d) (t ζ : ℝ) :
    replaceCoord (x + t • EuclideanSpace.single j (1 : ℝ)) j ζ = replaceCoord x j ζ := by
  ext k; by_cases hk : k = j
  · subst hk; simp
  · simp [hk, PiLp.add_apply, PiLp.smul_apply]
/-- Joint $C^n$ smoothness of $(x, \zeta) \mapsto x[j \mapsto \zeta]$ on $\mathbb{R}^d \times
\mathbb{R}$. -/
theorem contDiff_replaceCoord {n : WithTop ℕ∞} (j : Fin d) :
    ContDiff ℝ n (fun p : Euc d × ℝ ↦ replaceCoord p.1 j p.2) := by
  have hEq : (fun p : Euc d × ℝ ↦ replaceCoord p.1 j p.2) =
      fun p : Euc d × ℝ ↦ p.1 + (p.2 - p.1.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
    ext p k; rw [replaceCoord_eq_add_smul_single]
  rw [hEq]
  exact contDiff_fst.add ((contDiff_snd.sub (contDiff_coord contDiff_fst j)).smul contDiff_const)
private lemma matVec_sum {ι : Type*} (A : Matrix (Fin d) (Fin d) ℝ) (S : Finset ι) (f : ι → Euc d) :
    matVec A (∑ i ∈ S, f i) = ∑ i ∈ S, matVec A (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, ih]
/-- Additivity of `spatialGrad` at a point where both scalar functions are differentiable. -/
theorem spatialGrad_add {u v : Euc d → ℝ} {x : Euc d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialGrad (fun y ↦ u y + v y) x = spatialGrad u x + spatialGrad v x := by
  ext j; simp only [spatialGrad_apply, PiLp.add_apply]
  rw [show (fun y ↦ u y + v y) = u + v from rfl, fderiv_add hu hv, add_apply]
/-- Linearity of `spatialGrad` over finite sums of differentiable scalar functions. -/
theorem spatialGrad_sum {ι : Type*} (S : Finset ι) {u : ι → Euc d → ℝ} {x : Euc d}
    (hu : ∀ i ∈ S, DifferentiableAt ℝ (u i) x) :
    spatialGrad (fun y ↦ ∑ i ∈ S, u i y) x = ∑ i ∈ S, spatialGrad (u i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [spatialGrad_add (hu a (Finset.mem_insert_self a S))
      (DifferentiableAt.fun_sum fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))]
/-- Additivity of `spatialDiv` at a point where all coordinate functions are differentiable. -/
theorem spatialDiv_add {F G : Euc d → Euc d} {x : Euc d}
    (hF : ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ (F y).ofLp j) x)
    (hG : ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ (G y).ofLp j) x) :
    spatialDiv (fun y ↦ F y + G y) x = spatialDiv F x + spatialDiv G x := by
  rw [spatialDiv_def, spatialDiv_def, spatialDiv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ ((fun y ↦ (F y).ofLp j) + (fun y ↦ (G y).ofLp j)) x
    (EuclideanSpace.single j 1) = _
  rw [fderiv_add (hF j) (hG j), add_apply]
/-- Pointwise spatial divergence commutes with negation of vector fields. -/
theorem spatialDiv_neg (F : Euc d → Euc d) (x : Euc d) :
    spatialDiv (fun y ↦ -F y) x = -spatialDiv F x := by
  rw [spatialDiv_def, spatialDiv_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ (-(fun y ↦ (F y).ofLp j)) x (EuclideanSpace.single j 1) = _
  rw [fderiv_neg, neg_apply]
/-- Linearity of `spatialDiv` over finite sums of coordinatewise differentiable vector fields. -/
theorem spatialDiv_sum {ι : Type*} (S : Finset ι) {F : ι → Euc d → Euc d} {x : Euc d}
    (hF : ∀ i ∈ S, ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ (F i y).ofLp j) x) :
    spatialDiv (fun y ↦ ∑ i ∈ S, F i y) x = ∑ i ∈ S, spatialDiv (F i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hs_diff : ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ (∑ i ∈ S, F i y).ofLp j) x := fun j ↦ by
      have hEq : (fun y ↦ (∑ i ∈ S, F i y).ofLp j) = fun y ↦ ∑ i ∈ S, (F i y).ofLp j := by
        ext y; simp
      rw [hEq]; exact DifferentiableAt.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi) j
    have hEq : (fun y ↦ ∑ i ∈ insert a S, F i y) = fun y ↦ F a y + ∑ i ∈ S, F i y := by
      ext y j; simp [Finset.sum_insert ha]
    rw [hEq, spatialDiv_add (hF a (Finset.mem_insert_self a S)) hs_diff, Finset.sum_insert ha,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

/-! ### 2. Single-species and global abundance density reconstructions -/
/-- Reconstructed abundance density $s_{h,i}^k(x) := (\mathcal{D}N_i^k)(x)$ of species $i$. -/
def speciesDensityRec (D : SpeciesState d → Euc d → ℝ) (N_k : EcosystemState s d) (i : Fin s)
    (x : Euc d) : ℝ := D (N_k i) x
lemma speciesDensityRec_def (D : SpeciesState d → Euc d → ℝ) (N_k : EcosystemState s d)
    (i : Fin s) (x : Euc d) : speciesDensityRec D N_k i x = D (N_k i) x := by rfl
/-- Global $s$-species reconstructed abundance density $s_h^k(x) := \sum_{i=1}^s s_{h,i}^k(x)$. -/
def globalDensityRec (s_curr : Fin s → Euc d → ℝ) (x : Euc d) : ℝ := ∑ i : Fin s, s_curr i x
lemma globalDensityRec_def (s_curr : Fin s → Euc d → ℝ) (x : Euc d) :
    globalDensityRec s_curr x = ∑ i : Fin s, s_curr i x := by rfl
/-- Global $s$-species reconstructed abundance density $s_h^k := \sum_{i=1}^s s_{h,i}^k$ in
$H_0^1(\Omega)$. -/
def globalDensityRecH01 (Ω : Opens (Euc d)) (s_curr : Fin s → H01 d Ω) : H01 d Ω :=
  ∑ i : Fin s, s_curr i
lemma globalDensityRecH01_def (Ω : Opens (Euc d)) (s_curr : Fin s → H01 d Ω) :
    globalDensityRecH01 Ω s_curr = ∑ i : Fin s, s_curr i := by rfl
/-- `globalDensityRec` preserves $C^n$ smoothness across species. -/
theorem contDiff_globalDensityRec {n : WithTop ℕ∞} {s_curr : Fin s → Euc d → ℝ}
    (hs : ∀ i : Fin s, ContDiff ℝ n (s_curr i)) : ContDiff ℝ n (globalDensityRec s_curr) := by
  rw [show globalDensityRec s_curr = fun x ↦ ∑ i : Fin s, s_curr i x from
    funext (globalDensityRec_def s_curr)]; exact ContDiff.sum fun i _ ↦ hs i
/-- Spatial gradient of the global reconstructed density $s_h^k = \sum_{i=1}^s s_{h,i}^k$. -/
theorem spatialGrad_globalDensityRec {s_curr : Fin s → Euc d → ℝ} {x : Euc d}
    (hs : ∀ i : Fin s, DifferentiableAt ℝ (s_curr i) x) :
    spatialGrad (globalDensityRec s_curr) x = ∑ i : Fin s, spatialGrad (s_curr i) x := by
  rw [show globalDensityRec s_curr = fun y ↦ ∑ i : Fin s, s_curr i y from
    funext (globalDensityRec_def s_curr)]; exact spatialGrad_sum Finset.univ fun i _ ↦ hs i
/-- The non-negative Sobolev cone $H_{0,+}^1(\Omega)$ is preserved under `globalDensityRecH01`. -/
theorem globalDensityRecH01_mem_H01Nonneg {Ω : Opens (Euc d)} {s_curr : Fin s → H01 d Ω}
    (hs : ∀ i : Fin s, s_curr i ∈ H01Nonneg d Ω) :
    globalDensityRecH01 Ω s_curr ∈ H01Nonneg d Ω := by
  rw [globalDensityRecH01_def]
  have hsum : ∀ A : Finset (Fin s), (∑ i ∈ A, s_curr i) ∈ H01Nonneg d Ω := fun A ↦ by
    induction A using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact zero_mem_H01Nonneg
    | @insert a A ha ih => rw [Finset.sum_insert ha]; exact add_mem_H01Nonneg (hs a) ih
  exact hsum Finset.univ
private lemma lp_coeFn_finset_sum {Ω : Opens (Euc d)} {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (A : Finset ι) (f : ι → MeasureTheory.Lp E 2 (domainMeasure Ω)) :
    ∀ᵐ x ∂domainMeasure Ω, (∑ i ∈ A, f i) x = ∑ i ∈ A, f i x := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 (domainMeasure Ω)] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
  | @insert a A ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ A, f i), ih] with x hadd hsum
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsum, Finset.sum_insert ha]
/-- Almost-everywhere evaluation of the $L^2(\Omega)$ value projection of `globalDensityRecH01`. -/
theorem h01ValueL_globalDensityRecH01_ae (Ω : Opens (Euc d)) (s_curr : Fin s → H01 d Ω) :
    ∀ᵐ x ∂domainMeasure Ω,
      h01ValueL (globalDensityRecH01 Ω s_curr) x = ∑ i : Fin s, h01ValueL (s_curr i) x := by
  rw [globalDensityRecH01_def, map_sum]; exact lp_coeFn_finset_sum Finset.univ fun i ↦ h01ValueL _
/-- Almost-everywhere evaluation of the $L^2(\Omega; \mathbb{R}^d)$ weak-gradient projection of
`globalDensityRecH01`. -/
theorem h01GradL_globalDensityRecH01_ae (Ω : Opens (Euc d)) (s_curr : Fin s → H01 d Ω) :
    ∀ᵐ x ∂domainMeasure Ω,
      h01GradL (globalDensityRecH01 Ω s_curr) x = ∑ i : Fin s, h01GradL (s_curr i) x := by
  rw [globalDensityRecH01_def, map_sum]; exact lp_coeFn_finset_sum Finset.univ fun i ↦ h01GradL _

/-! ### 3. Single-species discrete residual and equilibrated flux reconstructions -/
/-- Pointwise single-species discrete residual
$\mathbf{r}_{h,i}^k := \frac{1}{s}(\tau_k f_h^k + s_h^{k-1}) - (1 - \tau_k r_h^k)s_{h,i}^k -
\tau_k (\Phi_h^k(s_h^k)s_{h,i}^k) + \tau_k \nabla \cdot (g_h^k \nabla s_{h,i}^k)$. -/
def speciesDiscreteResidual (τ : ℝ) (f_h s_prev r_h : Euc d → ℝ)
    (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ) (Φ_h_val s_curr : Fin s → Euc d → ℝ)
    (i : Fin s) (x : Euc d) : ℝ :=
  (1 / (s : ℝ)) * (τ * f_h x + s_prev x) - (1 - τ * r_h x) * s_curr i x - τ * Φ_h_val i x +
    τ * spatialDiv (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)) x
lemma speciesDiscreteResidual_def (τ : ℝ) (f_h s_prev r_h : Euc d → ℝ)
    (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ) (Φ_h_val s_curr : Fin s → Euc d → ℝ)
    (i : Fin s) (x : Euc d) : speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr i x =
      (1 / (s : ℝ)) * (τ * f_h x + s_prev x) - (1 - τ * r_h x) * s_curr i x - τ * Φ_h_val i x +
        τ * spatialDiv (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)) x := by rfl
/-- Summing $\Phi_h^k(s_h^k) s_{h,i}^k$ over all $s$ species recovers $\Phi_h^k(s_h^k) s_h^k$. -/
theorem sum_plmInteractionOp_eq_globalDensityRec (b_h : Euc d → ℝ → ℝ)
    (α_h : Euc d → Euc d → ℝ → ℝ) (Ω_set : Set (Euc d)) (s_curr : Fin s → Euc d → ℝ) (t : ℝ)
    (x : Euc d) :
    (∑ i : Fin s, plmInteractionOp b_h α_h Ω_set (globalDensityRec s_curr) (s_curr i) t x) =
      plmInteractionOp b_h α_h Ω_set (globalDensityRec s_curr) (globalDensityRec s_curr) t x := by
  simp only [plmInteractionOp_def, globalDensityRec_def, ← Finset.mul_sum]
/-- Global discrete residual $\mathbf{r}_h^k(x) := \sum_{i=1}^s \mathbf{r}_{h,i}^k(x)$. -/
def globalDiscreteResidual (r_hi : Fin s → Euc d → ℝ) (x : Euc d) : ℝ := ∑ i : Fin s, r_hi i x
lemma globalDiscreteResidual_def (r_hi : Fin s → Euc d → ℝ) (x : Euc d) :
    globalDiscreteResidual r_hi x = ∑ i : Fin s, r_hi i x := by rfl
/-- Evaluation of the global discrete residual $\sum_{i=1}^s \mathbf{r}_{h,i}^k$ when $s > 0$. -/
theorem globalDiscreteResidual_speciesDiscreteResidual_eq (hs : 0 < s) (τ : ℝ)
    (f_h s_prev r_h : Euc d → ℝ) (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ)
    (Φ_h_val s_curr : Fin s → Euc d → ℝ) (x : Euc d) :
    globalDiscreteResidual (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr) x =
      τ * f_h x + s_prev x - (1 - τ * r_h x) * globalDensityRec s_curr x -
        τ * (∑ i : Fin s, Φ_h_val i x) +
        τ * ∑ i : Fin s, spatialDiv (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)) x := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  simp only [globalDiscreteResidual_def, speciesDiscreteResidual_def, globalDensityRec_def,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hs_ne]
/-- Equilibrated discretization flux $\boldsymbol{\sigma}_{h,\mathrm{disc},i}^k(x) :=
-g_h^k(x)\nabla s_{h,i}^k(x)$ for species $i$. -/
def discFluxSpecies (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ) (s_curr : Fin s → Euc d → ℝ)
    (i : Fin s) (x : Euc d) : Euc d := -matVec (g_h x) (spatialGrad (s_curr i) x)
lemma discFluxSpecies_def (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ) (s_curr : Fin s → Euc d → ℝ)
    (i : Fin s) (x : Euc d) :
    discFluxSpecies g_h s_curr i x = -matVec (g_h x) (spatialGrad (s_curr i) x) := by rfl
/-- Micro-macro remainder flux $\boldsymbol{\sigma}_{h,\mathrm{rem},i}^k(x) \in \mathbb{R}^d$ for
species $i$, with $j$-th component
$\frac{1}{d\tau_k}\int_{x_{i,j}}^{x_j} \mathbf{r}_{h,i}^k(x[j \mapsto \zeta])\,\mathrm{d}\zeta$. -/
def remFluxSpecies (τ : ℝ) (meanTrait : Fin s → Euc d) (r_hi : Fin s → Euc d → ℝ)
    (i : Fin s) (x : Euc d) : Euc d :=
  WithLp.toLp 2 fun j ↦
    (1 / ((d : ℝ) * τ)) * ∫ ζ in (meanTrait i j)..(x j), r_hi i (replaceCoord x j ζ)
lemma remFluxSpecies_def (τ : ℝ) (meanTrait : Fin s → Euc d) (r_hi : Fin s → Euc d → ℝ)
    (i : Fin s) (x : Euc d) : remFluxSpecies τ meanTrait r_hi i x = WithLp.toLp 2 fun j ↦
      (1 / ((d : ℝ) * τ)) * ∫ ζ in (meanTrait i j)..(x j), r_hi i (replaceCoord x j ζ) := by rfl
@[simp] lemma remFluxSpecies_apply (τ : ℝ) (meanTrait : Fin s → Euc d) (r_hi : Fin s → Euc d → ℝ)
    (i : Fin s) (x : Euc d) (j : Fin d) : remFluxSpecies τ meanTrait r_hi i x j =
      (1 / ((d : ℝ) * τ)) * ∫ ζ in (meanTrait i j)..(x j), r_hi i (replaceCoord x j ζ) := by rfl
@[simp, grind =] lemma remFluxSpecies_meanTrait (τ : ℝ) (meanTrait : Fin s → Euc d)
    (r_hi : Fin s → Euc d → ℝ) (i : Fin s) :
    remFluxSpecies τ meanTrait r_hi i (meanTrait i) = 0 := by ext j; simp [remFluxSpecies]
/-- Total discretization flux $\boldsymbol{\sigma}_{h,\mathrm{disc}}^k := \sum_{i=1}^s
\boldsymbol{\sigma}_{h,\mathrm{disc},i}^k$. -/
def discFluxTotal (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ) (s_curr : Fin s → Euc d → ℝ)
    (x : Euc d) : Euc d := ∑ i : Fin s, discFluxSpecies g_h s_curr i x
lemma discFluxTotal_def (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ) (s_curr : Fin s → Euc d → ℝ)
    (x : Euc d) : discFluxTotal g_h s_curr x = ∑ i : Fin s, discFluxSpecies g_h s_curr i x := by rfl
/-- Total micro-macro remainder flux $\boldsymbol{\sigma}_{h,\mathrm{rem}}^k := \sum_{i=1}^s
\boldsymbol{\sigma}_{h,\mathrm{rem},i}^k$. -/
def remFluxTotal (τ : ℝ) (meanTrait : Fin s → Euc d) (r_hi : Fin s → Euc d → ℝ) (x : Euc d) :
    Euc d := ∑ i : Fin s, remFluxSpecies τ meanTrait r_hi i x
lemma remFluxTotal_def (τ : ℝ) (meanTrait : Fin s → Euc d) (r_hi : Fin s → Euc d → ℝ) (x : Euc d) :
    remFluxTotal τ meanTrait r_hi x = ∑ i : Fin s, remFluxSpecies τ meanTrait r_hi i x := by rfl
/-- Total equilibrated flux $\boldsymbol{\sigma}_h^k := \sum_{i=1}^s
\{\boldsymbol{\sigma}_{h,\mathrm{disc},i}^k + \boldsymbol{\sigma}_{h,\mathrm{rem},i}^k\}$. -/
def equilibratedFluxTotal (τ : ℝ) (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ)
    (meanTrait : Fin s → Euc d) (r_hi s_curr : Fin s → Euc d → ℝ) (x : Euc d) : Euc d :=
  ∑ i : Fin s, (discFluxSpecies g_h s_curr i x + remFluxSpecies τ meanTrait r_hi i x)
lemma equilibratedFluxTotal_def (τ : ℝ) (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ)
    (meanTrait : Fin s → Euc d) (r_hi s_curr : Fin s → Euc d → ℝ) (x : Euc d) :
    equilibratedFluxTotal τ g_h meanTrait r_hi s_curr x =
      ∑ i : Fin s, (discFluxSpecies g_h s_curr i x + remFluxSpecies τ meanTrait r_hi i x) := by rfl
/-- Decomposition $\boldsymbol{\sigma}_h^k = \boldsymbol{\sigma}_{h,\mathrm{disc}}^k +
\boldsymbol{\sigma}_{h,\mathrm{rem}}^k$ into discretization and remainder components. -/
theorem equilibratedFluxTotal_eq_discFluxTotal_add_remFluxTotal (τ : ℝ)
    (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ) (meanTrait : Fin s → Euc d)
    (r_hi s_curr : Fin s → Euc d → ℝ) (x : Euc d) :
    equilibratedFluxTotal τ g_h meanTrait r_hi s_curr x =
      discFluxTotal g_h s_curr x + remFluxTotal τ meanTrait r_hi x := by
  rw [equilibratedFluxTotal_def, discFluxTotal_def, remFluxTotal_def, Finset.sum_add_distrib]
/-- Diffusive flux cancellation $g_h^k(x)\nabla s_h^k(x) + \boldsymbol{\sigma}_h^k(x) =
\boldsymbol{\sigma}_{h,\mathrm{rem}}^k(x)$. -/
theorem matVec_grad_globalDensityRec_add_equilibratedFluxTotal (τ : ℝ)
    (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ) (meanTrait : Fin s → Euc d)
    (r_hi : Fin s → Euc d → ℝ) {s_curr : Fin s → Euc d → ℝ} {x : Euc d}
    (hs : ∀ i : Fin s, DifferentiableAt ℝ (s_curr i) x) :
    matVec (g_h x) (spatialGrad (globalDensityRec s_curr) x) +
        equilibratedFluxTotal τ g_h meanTrait r_hi s_curr x = remFluxTotal τ meanTrait r_hi x := by
  rw [spatialGrad_globalDensityRec hs, matVec_sum,
    equilibratedFluxTotal_eq_discFluxTotal_add_remFluxTotal, discFluxTotal_def]
  simp only [discFluxSpecies_def, Finset.sum_neg_distrib]; abel

/-! ### 4. Smoothness and componentwise divergence identities -/
private def coordIntegral (r : Euc d → ℝ) (j : Fin d) (a : ℝ) (y : Euc d) : ℝ :=
  ∫ ζ in a..(y j), r (replaceCoord y j ζ)
private lemma coordIntegral_eq_unit_Ioc (r : Euc d → ℝ) (j : Fin d) (a : ℝ) (y : Euc d) :
    coordIntegral r j a y =
      (y j - a) * ∫ t in Ioc (0 : ℝ) 1, r (replaceCoord y j (a + t * (y j - a))) ∂volume := by
  have hscale := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (f := fun ζ ↦ r (replaceCoord y j ζ)) (y j - a) a
  rw [show (y j - a) * 0 + a = a by ring, show (y j - a) * 1 + a = y j by ring,
    smul_eq_mul] at hscale
  rw [coordIntegral, ← hscale]; congr 1
  rw [intervalIntegral.integral_congr fun t _ ↦ by
    change r (replaceCoord y j ((y j - a) * t + a)) = r (replaceCoord y j (a + t * (y j - a)))
    ring_nf, intervalIntegral.integral_of_le zero_le_one]
private lemma contDiff_coordIntegral {r : Euc d → ℝ} (hr : ContDiff ℝ 1 r) (j : Fin d) (a : ℝ) :
    ContDiff ℝ 1 (coordIntegral r j a) := by
  rw [show coordIntegral r j a = fun y : Euc d ↦
      (y j - a) * ∫ t in Ioc (0 : ℝ) 1, r (replaceCoord y j (a + t * (y j - a))) ∂volume from
    funext (coordIntegral_eq_unit_Ioc r j a)]
  let f : Euc d → ℝ → ℝ := fun y t ↦ r (replaceCoord y j (a + t * (y j - a)))
  have hf_c1 : ContDiff ℝ (1 : ℕ∞) f.uncurry := hr.comp
    ((contDiff_replaceCoord (n := (1 : ℕ∞)) j).comp (contDiff_fst.prodMk (contDiff_const.add
      (contDiff_snd.mul ((contDiff_coord contDiff_fst j).sub contDiff_const)))))
  have hvol : volume (Ioc (0 : ℝ) 1) ≠ (⊤ : ℝ≥0∞) := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  exact ((contDiff_coord contDiff_id j).sub contDiff_const).mul
    (ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self hvol hf_c1)
private lemma fderiv_coordIntegral_single {r : Euc d → ℝ} (hr : ContDiff ℝ 1 r) (j : Fin d)
    (a : ℝ) (x : Euc d) :
    fderiv ℝ (coordIntegral r j a) x (EuclideanSpace.single j 1) = r x := by
  have hG_diff := ((contDiff_coordIntegral hr j a).differentiable one_ne_zero) x
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)))
    rwa [zero_add, one_smul] at h0
  have hG_at : HasFDerivAt (coordIntegral r j a)
      (fderiv ℝ (coordIntegral r j a) x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    simpa using hG_diff.hasFDerivAt
  have h1 := hG_at.comp_hasDerivAt 0 hline
  let g : ℝ → ℝ := fun ζ ↦ r (replaceCoord x j ζ)
  have hg_cont : Continuous g := hr.continuous.comp
    ((contDiff_replaceCoord (n := 1) j).continuous.comp (continuous_const.prodMk continuous_id))
  have hftc : HasDerivAt (fun u : ℝ ↦ ∫ ζ in a..u, g ζ) (g (x j)) (x j + 0) := by
    simpa using (intervalIntegral.integral_hasStrictDerivAt_right
      (hg_cont.intervalIntegrable a (x j))
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (x j))) hg_cont.continuousAt).hasDerivAt
  have hshift : HasDerivAt (fun s : ℝ ↦ x j + s) 1 0 := by
    have hs0 := (hasDerivAt_const (0 : ℝ) (x j)).add (hasDerivAt_id (0 : ℝ))
    rwa [zero_add] at hs0
  have hcomp : HasDerivAt (fun s : ℝ ↦ ∫ ζ in a..(x j + s), g ζ) (r x) 0 := by
    have hc := hftc.comp 0 hshift; have hgx : g (x j) * 1 = r x := by simp [g]
    exact hgx ▸ hc
  have hfun_eq : ((coordIntegral r j a) ∘ fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ)) =
      fun s : ℝ ↦ ∫ ζ in a..(x j + s), g ζ := by
    ext s; simp [Function.comp_apply, coordIntegral, g, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_eq_same]
  rw [hfun_eq] at h1; exact h1.unique hcomp
private lemma contDiff_of_coord {n : WithTop ℕ∞} {F : Euc d → Euc d}
    (hF : ∀ j : Fin d, ContDiff ℝ n (fun x ↦ (F x).ofLp j)) : ContDiff ℝ n F := by
  have hEq : F = fun x ↦ ∑ j : Fin d, ((F x).ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
    ext x k; simp [Pi.single_apply]
  rw [hEq]; exact ContDiff.sum fun j _ ↦ (hF j).smul contDiff_const
/-- If the single-species discrete residual $\mathbf{r}_{h,i}^k$ is $C^1$ on $\mathbb{R}^d$, then
the remainder flux $\boldsymbol{\sigma}_{h,\mathrm{rem},i}^k$ is $C^1$ on $\mathbb{R}^d$. -/
theorem contDiff_remFluxSpecies (τ : ℝ) (meanTrait : Fin s → Euc d)
    {r_hi : Fin s → Euc d → ℝ} {i : Fin s} (hr : ContDiff ℝ 1 (r_hi i)) :
    ContDiff ℝ 1 (remFluxSpecies τ meanTrait r_hi i) := by
  refine contDiff_of_coord fun j ↦ ?_
  rw [show (fun x : Euc d ↦ (remFluxSpecies τ meanTrait r_hi i x).ofLp j) =
      fun x ↦ (1 / ((d : ℝ) * τ)) * coordIntegral (r_hi i) j (meanTrait i j) x from
    funext fun x ↦ remFluxSpecies_apply τ meanTrait r_hi i x j]
  exact contDiff_const.mul (contDiff_coordIntegral hr j (meanTrait i j))
/-- Divergence identity for the single-species discretization flux. -/
theorem tau_mul_spatialDiv_discFluxSpecies_eq (τ : ℝ) (f_h s_prev r_h : Euc d → ℝ)
    (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ) (Φ_h_val s_curr : Fin s → Euc d → ℝ)
    (i : Fin s) (x : Euc d) : τ * spatialDiv (discFluxSpecies g_h s_curr i) x =
      (1 / (s : ℝ)) * (τ * f_h x + s_prev x) - (1 - τ * r_h x) * s_curr i x - τ * Φ_h_val i x -
        speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr i x := by
  have hneg : spatialDiv (discFluxSpecies g_h s_curr i) x =
      -spatialDiv (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)) x := by
    rw [show discFluxSpecies g_h s_curr i = fun y ↦ -matVec (g_h y) (spatialGrad (s_curr i) y) from
      funext (discFluxSpecies_def g_h s_curr i)]; exact spatialDiv_neg _ x
  rw [hneg, speciesDiscreteResidual_def]; ring
/-- Divergence identity $\tau_k \nabla \cdot \boldsymbol{\sigma}_{h,\mathrm{rem},i}^k =
\mathbf{r}_{h,i}^k$ for $d > 0$, $\tau_k \ne 0$, and $\mathbf{r}_{h,i}^k \in C^1(\mathbb{R}^d)$. -/
theorem tau_mul_spatialDiv_remFluxSpecies_eq (hd : 0 < d) {τ : ℝ} (hτ : τ ≠ 0)
    (meanTrait : Fin s → Euc d) {r_hi : Fin s → Euc d → ℝ} {i : Fin s}
    (hr : ContDiff ℝ 1 (r_hi i)) (x : Euc d) :
    τ * spatialDiv (remFluxSpecies τ meanTrait r_hi i) x = r_hi i x := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [spatialDiv_def]
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ (remFluxSpecies τ meanTrait r_hi i y).ofLp j) x
        (EuclideanSpace.single j 1) = (1 / ((d : ℝ) * τ)) * r_hi i x := fun j ↦ by
    have hG_diff := ((contDiff_coordIntegral hr j (meanTrait i j)).differentiable one_ne_zero) x
    rw [show (fun y : Euc d ↦ (remFluxSpecies τ meanTrait r_hi i y).ofLp j) =
        fun y ↦ (1 / ((d : ℝ) * τ)) * coordIntegral (r_hi i) j (meanTrait i j) y from
      funext fun y ↦ remFluxSpecies_apply τ meanTrait r_hi i y j,
      fderiv_const_mul hG_diff, smul_apply, smul_eq_mul,
      fderiv_coordIntegral_single hr j (meanTrait i j) x]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_ne, hτ]

/-! ### 5. $\mathbf{H}(\mathrm{div}, \Omega)$ conformity of $C^1$ fields and flux equilibration -/
private lemma gradient_coord_eq_fderiv_single (ψ : Euc d → ℝ) (x : Euc d) (j : Fin d) :
    ∇ ψ x j = fderiv ℝ ψ x (EuclideanSpace.single j 1) := by
  rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, EuclideanSpace.basisFun_apply]
/-- For any $C^1$ vector field $F : \mathbb{R}^d \to \mathbb{R}^d$, $\nabla \cdot F$ is continuous
on $\mathbb{R}^d$. -/
theorem continuous_spatialDiv {F : Euc d → Euc d} (hF : ContDiff ℝ 1 F) :
    Continuous (spatialDiv F) := by
  rw [show spatialDiv F =
      fun x ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ (F y).ofLp j) x (EuclideanSpace.single j 1) from
    funext (spatialDiv_def F)]
  have hcj : ∀ j : Fin d, Continuous (fun x : Euc d ↦
      fderiv ℝ (fun y ↦ (F y).ofLp j) x (EuclideanSpace.single j 1)) := fun j ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
      ((contDiff_coord hF j).continuous_fderiv one_ne_zero)
  fun_prop
private lemma memLp_of_continuous_on_bounded {Ω : Opens (Euc d)}
    (hΩ : IsBounded (Ω : Set (Euc d))) {E : Type*} [NormedAddCommGroup E] {g : Euc d → E}
    (hg : Continuous g) : MemLp g 2 (domainMeasure Ω) := by
  have hcpt : IsCompact (closure (Ω : Set (Euc d))) := hΩ.isCompact_closure
  have hfin : IsFiniteMeasure (domainMeasure Ω) :=
    ⟨lt_of_le_of_lt (by rw [Measure.restrict_apply_univ]; exact measure_mono subset_closure)
      hcpt.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hC x (subset_closure hx))
/-- Every $C^1$ vector field $F : \mathbb{R}^d \to \mathbb{R}^d$ belongs to $L^2(\Omega;
\mathbb{R}^d)$ on any bounded open domain $\Omega \subset \mathbb{R}^d$. -/
theorem memLp_of_contDiff_on_bounded {Ω : Opens (Euc d)} (hΩ : IsBounded (Ω : Set (Euc d)))
    {F : Euc d → Euc d} (hF : ContDiff ℝ 1 F) : MemLp F 2 (domainMeasure Ω) :=
  memLp_of_continuous_on_bounded hΩ hF.continuous
/-- For every $C^1$ vector field $F : \mathbb{R}^d \to \mathbb{R}^d$, $\nabla \cdot F \in
L^2(\Omega)$ on any bounded open domain $\Omega \subset \mathbb{R}^d$. -/
theorem memLp_spatialDiv_of_contDiff_on_bounded {Ω : Opens (Euc d)}
    (hΩ : IsBounded (Ω : Set (Euc d))) {F : Euc d → Euc d} (hF : ContDiff ℝ 1 F) :
    MemLp (spatialDiv F) 2 (domainMeasure Ω) :=
  memLp_of_continuous_on_bounded hΩ (continuous_spatialDiv hF)
/-- Weak-divergence integration-by-parts identity for any $C^1$ vector field $F$ against test
functions $\varphi \in \mathcal{D}(\Omega)$. -/
theorem hDivTest_of_contDiff {Ω : Opens (Euc d)} {F : Euc d → Euc d}
    (hF : ContDiff ℝ 1 F) (hF_lp : MemLp F 2 (domainMeasure Ω))
    (hdiv_lp : MemLp (spatialDiv F) 2 (domainMeasure Ω)) (φ : 𝓓(Ω, ℝ)) :
    (∫ x in (Ω : Set (Euc d)), ⟪(hF_lp.toLp F) x, _root_.gradient (φ : Euc d → ℝ) x⟫_ℝ ∂volume) +
      ∫ x in (Ω : Set (Euc d)), (hdiv_lp.toLp (spatialDiv F)) x * φ x ∂volume = 0 := by
  let ψ : Euc d → ℝ := φ
  let dφ : 𝓓(Ω, Euc d →L[ℝ] ℝ) := TestFunction.fderivCLM ℝ ⊤ ⊤ φ
  have hdφ_eq : (dφ : Euc d → Euc d →L[ℝ] ℝ) = fderiv ℝ ψ :=
    TestFunction.fderivCLM_apply_of_le φ le_top
  have hψ_c1 : ContDiff ℝ 1 ψ := φ.contDiff.of_le (by simp)
  have hgrad_cont : Continuous (fun x : Euc d ↦ ∇ ψ x) := by
    have hEq : (fun x : Euc d ↦ ∇ ψ x) = fun x ↦
        ∑ j : Fin d, (dφ x (EuclideanSpace.single j 1)) • EuclideanSpace.single j (1 : ℝ) := by
      ext x k; rw [gradient_coord_eq_fderiv_single, ← hdφ_eq]; simp [Pi.single_apply]
    have hcj : ∀ j : Fin d, Continuous (fun x : Euc d ↦
        (dφ x (EuclideanSpace.single j 1)) • EuclideanSpace.single j (1 : ℝ)) := fun j ↦
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
        dφ.continuous).smul continuous_const
    rw [hEq]; fun_prop
  have hgrad_zero_compl : ∀ x ∉ (Ω : Set (Euc d)), ∇ ψ x = 0 := fun x hx ↦ by
    ext j; rw [gradient_coord_eq_fderiv_single, ← hdφ_eq, dφ.zero_on_compl hx]; simp
  have hLHS_vol : ∫ x, ⟪(hF_lp.toLp F) x, ∇ ψ x⟫_ℝ ∂(domainMeasure Ω) =
      ∫ x : Euc d, ⟪F x, ∇ ψ x⟫_ℝ ∂volume :=
    (integral_congr_ae (hF_lp.coeFn_toLp.mono fun x hx ↦ congrArg (⟪·, ∇ ψ x⟫_ℝ) hx)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hgrad_zero_compl x hx, inner_zero_right])
  have hRHS_vol : ∫ x, (hdiv_lp.toLp (spatialDiv F)) x * ψ x ∂(domainMeasure Ω) =
      ∫ x : Euc d, spatialDiv F x * ψ x ∂volume :=
    (integral_congr_ae (hdiv_lp.coeFn_toLp.mono fun x hx ↦ congrArg (· * ψ x) hx)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [show ψ x = 0 from φ.zero_on_compl hx, mul_zero])
  have hint1 : Integrable (fun x : Euc d ↦ ⟪F x, ∇ ψ x⟫_ℝ) volume := by
    refine (hF.continuous.inner hgrad_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact dφ.hasCompactSupport fun x hx ↦ ?_)
    rw [Function.mem_support] at hx
    refine subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ hx ?_)
    have hgz : ∇ ψ x = 0 := by ext j; rw [gradient_coord_eq_fderiv_single, ← hdφ_eq, h0]; simp
    rw [hgz, inner_zero_right]
  have hint2 : Integrable (fun x : Euc d ↦ spatialDiv F x * ψ x) volume :=
    ((continuous_spatialDiv hF).mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  let u : Fin d → Euc d → ℝ := fun j y ↦ (F y).ofLp j * ψ y
  have hu_c1 : ∀ j : Fin d, ContDiff ℝ 1 (u j) := fun j ↦ (contDiff_coord hF j).mul hψ_c1
  have hu_supp : ∀ j : Fin d, HasCompactSupport (u j) := fun _ ↦ φ.hasCompactSupport.mul_left
  have hpt : ∀ x : Euc d, ⟪F x, ∇ ψ x⟫_ℝ + spatialDiv F x * ψ x =
      ∑ j : Fin d, fderiv ℝ (u j) x (EuclideanSpace.single j 1) := fun x ↦ by
    rw [PiLp.inner_apply, spatialDiv_def, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : fderiv ℝ (u j) x (EuclideanSpace.single j 1) =
        (F x).ofLp j * fderiv ℝ ψ x (EuclideanSpace.single j 1) +
          fderiv ℝ (fun y ↦ (F y).ofLp j) x (EuclideanSpace.single j 1) * ψ x := by
      change fderiv ℝ ((fun y : Euc d ↦ (F y).ofLp j) * ψ) x (EuclideanSpace.single j 1) = _
      rw [fderiv_mul (((contDiff_coord hF j).differentiable one_ne_zero) x)
        ((hψ_c1.differentiable one_ne_zero) x)]
      simp [add_apply, smul_apply, smul_eq_mul, mul_comm]
    rw [hmul, gradient_coord_eq_fderiv_single, RCLike.inner_apply, conj_trivial]; ring
  have hsum_zero : (∫ x : Euc d, (⟪F x, ∇ ψ x⟫_ℝ + spatialDiv F x * ψ x) ∂volume) = 0 := by
    simp_rw [hpt]
    have hrec : ∀ A : Finset (Fin d),
        Integrable (fun x ↦ ∑ j ∈ A, fderiv ℝ (u j) x (EuclideanSpace.single j 1)) volume ∧
          (∫ x : Euc d, (∑ j ∈ A, fderiv ℝ (u j) x (EuclideanSpace.single j 1)) ∂volume) = 0 := by
      intro A; induction A using Finset.induction_on with
      | empty => simp
      | @insert a A ha ih =>
        have hint_a : Integrable (fun x ↦ fderiv ℝ (u a) x (EuclideanSpace.single a 1)) volume :=
          TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hu_c1 a) (hu_supp a) _
        have hzero_a : (∫ x, fderiv ℝ (u a) x (EuclideanSpace.single a 1) ∂volume) = 0 :=
          TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hu_c1 a) (hu_supp a) _
        simp only [Finset.sum_insert ha]
        exact ⟨hint_a.add ih.1, by rw [integral_add hint_a ih.1, hzero_a, ih.2, add_zero]⟩
    exact (hrec Finset.univ).2
  rw [integral_add hint1 hint2] at hsum_zero
  change (∫ x, ⟪(hF_lp.toLp F) x, ∇ ψ x⟫_ℝ ∂(domainMeasure Ω)) +
    ∫ x, (hdiv_lp.toLp (spatialDiv F)) x * ψ x ∂(domainMeasure Ω) = 0
  rw [hLHS_vol, hRHS_vol]; exact hsum_zero
/-- Canonical $\mathbf{H}(\mathrm{div}, \Omega)$ lift of any $C^1$ vector field
$F : \mathbb{R}^d \to \mathbb{R}^d$ on a bounded open domain $\Omega \subset \mathbb{R}^d$. -/
def hDivOfContDiff {Ω : Opens (Euc d)} (hΩ : IsBounded (Ω : Set (Euc d)))
    {F : Euc d → Euc d} (hF : ContDiff ℝ 1 F) : HDiv d Ω :=
  SobolevDiv.HDiv.mkOfTest
    ((memLp_of_contDiff_on_bounded hΩ hF).toLp F)
    ((memLp_spatialDiv_of_contDiff_on_bounded hΩ hF).toLp (spatialDiv F))
    (hDivTest_of_contDiff hF (memLp_of_contDiff_on_bounded hΩ hF)
      (memLp_spatialDiv_of_contDiff_on_bounded hΩ hF))
/-- The `L²` vector field of `hDivOfContDiff` equals the $L^2(\Omega)$ projection of $F$. -/
@[simp, grind =] lemma hDivOfContDiff_field {Ω : Opens (Euc d)} (hΩ : IsBounded (Ω : Set (Euc d)))
    {F : Euc d → Euc d} (hF : ContDiff ℝ 1 F) :
    SobolevDiv.HDiv.field (hDivOfContDiff hΩ hF) = (memLp_of_contDiff_on_bounded hΩ hF).toLp F :=
  SobolevDiv.HDiv.field_mkOfTest _ _ _
/-- The `L²` weak divergence of `hDivOfContDiff` equals the $L^2(\Omega)$ projection of
$\nabla \cdot F$. -/
@[simp, grind =] lemma hDivOfContDiff_div {Ω : Opens (Euc d)} (hΩ : IsBounded (Ω : Set (Euc d)))
    {F : Euc d → Euc d} (hF : ContDiff ℝ 1 F) :
    SobolevDiv.HDiv.div (hDivOfContDiff hΩ hF) =
      (memLp_spatialDiv_of_contDiff_on_bounded hΩ hF).toLp (spatialDiv F) :=
  SobolevDiv.HDiv.div_mkOfTest _ _ _
/-- Almost-everywhere evaluation of `SobolevDiv.HDiv.field (hDivOfContDiff hΩ hF)`. -/
theorem hDivOfContDiff_field_ae {Ω : Opens (Euc d)} (hΩ : IsBounded (Ω : Set (Euc d)))
    {F : Euc d → Euc d} (hF : ContDiff ℝ 1 F) :
    (SobolevDiv.HDiv.field (hDivOfContDiff hΩ hF) : Euc d → Euc d) =ᵐ[domainMeasure Ω] F := by
  rw [hDivOfContDiff_field]; exact MemLp.coeFn_toLp _
/-- Almost-everywhere evaluation of `SobolevDiv.HDiv.div (hDivOfContDiff hΩ hF)`. -/
theorem hDivOfContDiff_div_ae {Ω : Opens (Euc d)} (hΩ : IsBounded (Ω : Set (Euc d)))
    {F : Euc d → Euc d} (hF : ContDiff ℝ 1 F) :
    (SobolevDiv.HDiv.div (hDivOfContDiff hΩ hF) : Euc d → ℝ)
      =ᵐ[domainMeasure Ω] spatialDiv F := by
  rw [hDivOfContDiff_div]; exact MemLp.coeFn_toLp _
/-- `equilibratedFluxTotal` is $C^1$ when each species diffusive flux and residual are $C^1$. -/
theorem contDiff_equilibratedFluxTotal (τ : ℝ) {g_h : Euc d → Matrix (Fin d) (Fin d) ℝ}
    (meanTrait : Fin s → Euc d) {r_hi s_curr : Fin s → Euc d → ℝ}
    (hdiff_flux : ∀ i : Fin s, ContDiff ℝ 1 (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)))
    (hr : ∀ i : Fin s, ContDiff ℝ 1 (r_hi i)) :
    ContDiff ℝ 1 (equilibratedFluxTotal τ g_h meanTrait r_hi s_curr) := by
  rw [show equilibratedFluxTotal τ g_h meanTrait r_hi s_curr =
      fun x ↦ ∑ i : Fin s, (discFluxSpecies g_h s_curr i x + remFluxSpecies τ meanTrait r_hi i x)
    from funext (equilibratedFluxTotal_def τ g_h meanTrait r_hi s_curr)]
  refine ContDiff.sum fun i _ ↦ ?_
  have hdisc : ContDiff ℝ 1 (discFluxSpecies g_h s_curr i) := by
    rw [show discFluxSpecies g_h s_curr i = fun y ↦ -matVec (g_h y) (spatialGrad (s_curr i) y) from
      funext (discFluxSpecies_def g_h s_curr i)]; exact (hdiff_flux i).neg
  exact hdisc.add (contDiff_remFluxSpecies τ meanTrait (hr i))
/-- **Strong flux equilibration**: when $s > 0$, $d > 0$, $\tau_k \ne 0$, and the species diffusive
fluxes $g_h^k \nabla s_{h,i}^k$ and discrete residuals $\mathbf{r}_{h,i}^k$ are $C^1$ on
$\mathbb{R}^d$, the reconstructed flux $\boldsymbol{\sigma}_h^k$ satisfies
$(1 - \tau_k r_h^k)s_h^k + \tau_k \sum_{i=1}^s \Phi_{h,i}^k + \tau_k \nabla \cdot
\boldsymbol{\sigma}_h^k = \tau_k f_h^k + s_h^{k-1}$ everywhere on $\mathbb{R}^d$. -/
theorem strong_flux_equilibration (hs : 0 < s) (hd : 0 < d) {τ : ℝ} (hτ : τ ≠ 0)
    (f_h s_prev r_h : Euc d → ℝ) (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ)
    (meanTrait : Fin s → Euc d) (Φ_h_val s_curr : Fin s → Euc d → ℝ)
    (hdiff_flux : ∀ i : Fin s, ContDiff ℝ 1 (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)))
    (hr : ∀ i : Fin s,
      ContDiff ℝ 1 (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr i)) (x : Euc d) :
    (1 - τ * r_h x) * globalDensityRec s_curr x + τ * (∑ i : Fin s, Φ_h_val i x) +
        τ * spatialDiv (equilibratedFluxTotal τ g_h meanTrait
          (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr) s_curr) x =
      τ * f_h x + s_prev x := by
  let r_hi := speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr
  have hdisc_c1 : ∀ i : Fin s, ContDiff ℝ 1 (discFluxSpecies g_h s_curr i) := fun i ↦ by
    rw [show discFluxSpecies g_h s_curr i = fun y ↦ -matVec (g_h y) (spatialGrad (s_curr i) y) from
      funext (discFluxSpecies_def g_h s_curr i)]; exact (hdiff_flux i).neg
  have hdisc_diff : ∀ i : Fin s, ∀ j : Fin d,
      DifferentiableAt ℝ (fun y ↦ (discFluxSpecies g_h s_curr i y).ofLp j) x := fun i j ↦
    ((contDiff_coord (hdisc_c1 i) j).differentiable one_ne_zero) x
  have hrem_diff : ∀ i : Fin s, ∀ j : Fin d,
      DifferentiableAt ℝ (fun y ↦ (remFluxSpecies τ meanTrait r_hi i y).ofLp j) x := fun i j ↦
    ((contDiff_coord (contDiff_remFluxSpecies τ meanTrait (hr i)) j).differentiable one_ne_zero) x
  have hdiv : τ * spatialDiv (equilibratedFluxTotal τ g_h meanTrait r_hi s_curr) x =
      ∑ i : Fin s, (τ * spatialDiv (discFluxSpecies g_h s_curr i) x +
        τ * spatialDiv (remFluxSpecies τ meanTrait r_hi i) x) := by
    rw [show equilibratedFluxTotal τ g_h meanTrait r_hi s_curr =
        fun y ↦ ∑ i : Fin s, (discFluxSpecies g_h s_curr i y + remFluxSpecies τ meanTrait r_hi i y)
      from funext (equilibratedFluxTotal_def τ g_h meanTrait r_hi s_curr),
      spatialDiv_sum Finset.univ (fun i _ j ↦ (hdisc_diff i j).add (hrem_diff i j)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spatialDiv_add (hdisc_diff i) (hrem_diff i), mul_add]
  have hspecies : ∀ i : Fin s, τ * spatialDiv (discFluxSpecies g_h s_curr i) x +
        τ * spatialDiv (remFluxSpecies τ meanTrait r_hi i) x =
      (1 / (s : ℝ)) * (τ * f_h x + s_prev x) - (1 - τ * r_h x) * s_curr i x - τ * Φ_h_val i x :=
    fun i ↦ by
      rw [tau_mul_spatialDiv_discFluxSpecies_eq τ f_h s_prev r_h g_h Φ_h_val s_curr i x,
        tau_mul_spatialDiv_remFluxSpecies_eq hd hτ meanTrait (hr i) x]; ring
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [hdiv]
  simp only [hspecies, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← globalDensityRec_def]
  field_simp [hs_ne]; ring
/-- Strong flux equilibration specialized to $\Phi_{h,i}^k = \Phi_h^k(s_h^k)s_{h,i}^k$. -/
theorem strong_flux_equilibration_plmInteractionOp (hs : 0 < s) (hd : 0 < d) {τ : ℝ} (hτ : τ ≠ 0)
    (f_h s_prev r_h : Euc d → ℝ) (b_h : Euc d → ℝ → ℝ) (α_h : Euc d → Euc d → ℝ → ℝ)
    (Ω_set : Set (Euc d)) (t : ℝ) (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ)
    (meanTrait : Fin s → Euc d) (s_curr : Fin s → Euc d → ℝ)
    (hdiff_flux : ∀ i : Fin s, ContDiff ℝ 1 (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)))
    (hr : ∀ i : Fin s, ContDiff ℝ 1 (speciesDiscreteResidual τ f_h s_prev r_h g_h
      (fun j ↦ plmInteractionOp b_h α_h Ω_set (globalDensityRec s_curr) (s_curr j) t) s_curr i))
    (x : Euc d) :
    (1 - τ * r_h x) * globalDensityRec s_curr x +
        τ * plmInteractionOp b_h α_h Ω_set (globalDensityRec s_curr) (globalDensityRec s_curr) t x +
        τ * spatialDiv (equilibratedFluxTotal τ g_h meanTrait
          (speciesDiscreteResidual τ f_h s_prev r_h g_h
            (fun j ↦ plmInteractionOp b_h α_h Ω_set (globalDensityRec s_curr) (s_curr j) t)
            s_curr) s_curr) x = τ * f_h x + s_prev x := by
  rw [← sum_plmInteractionOp_eq_globalDensityRec]
  exact strong_flux_equilibration hs hd hτ f_h s_prev r_h g_h meanTrait _ s_curr hdiff_flux hr x
/-- Pointwise divergence formula for `equilibratedFluxTotal`. -/
theorem spatialDiv_equilibratedFluxTotal_eq (hs : 0 < s) (hd : 0 < d) {τ : ℝ} (hτ : τ ≠ 0)
    (f_h s_prev r_h : Euc d → ℝ) (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ)
    (meanTrait : Fin s → Euc d) (Φ_h_val s_curr : Fin s → Euc d → ℝ)
    (hdiff_flux : ∀ i : Fin s, ContDiff ℝ 1 (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)))
    (hr : ∀ i : Fin s,
      ContDiff ℝ 1 (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr i)) :
    spatialDiv (equilibratedFluxTotal τ g_h meanTrait
        (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr) s_curr) =
      fun x ↦ (1 / τ) * (τ * f_h x + s_prev x - (1 - τ * r_h x) * globalDensityRec s_curr x -
        τ * ∑ i : Fin s, Φ_h_val i x) := by
  ext x
  have heq := strong_flux_equilibration hs hd hτ f_h s_prev r_h g_h meanTrait Φ_h_val s_curr
    hdiff_flux hr x
  have hdiv_x : spatialDiv (equilibratedFluxTotal τ g_h meanTrait
      (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr) s_curr) x =
      (1 / τ) * (τ * spatialDiv (equilibratedFluxTotal τ g_h meanTrait
        (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr) s_curr) x) := by
    field_simp [hτ]
  rw [hdiv_x]; congr 1; linarith
/-- Canonical $\mathbf{H}(\mathrm{div}, \Omega)$ bundle of `equilibratedFluxTotal` on any bounded
open domain $\Omega \subset \mathbb{R}^d$. -/
def equilibratedFluxTotalHDiv (τ : ℝ) {Ω : Opens (Euc d)} (hΩ : IsBounded (Ω : Set (Euc d)))
    {g_h : Euc d → Matrix (Fin d) (Fin d) ℝ} (meanTrait : Fin s → Euc d)
    {r_hi s_curr : Fin s → Euc d → ℝ}
    (hdiff_flux : ∀ i : Fin s,
      ContDiff ℝ 1 (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)))
    (hr : ∀ i : Fin s, ContDiff ℝ 1 (r_hi i)) : HDiv d Ω :=
  hDivOfContDiff hΩ (contDiff_equilibratedFluxTotal τ meanTrait hdiff_flux hr)
/-- Almost-everywhere evaluation of the field component of `equilibratedFluxTotalHDiv`. -/
theorem equilibratedFluxTotalHDiv_field_ae (τ : ℝ) {Ω : Opens (Euc d)}
    (hΩ : IsBounded (Ω : Set (Euc d))) {g_h : Euc d → Matrix (Fin d) (Fin d) ℝ}
    (meanTrait : Fin s → Euc d) {r_hi s_curr : Fin s → Euc d → ℝ}
    (hdiff_flux : ∀ i : Fin s,
      ContDiff ℝ 1 (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)))
    (hr : ∀ i : Fin s, ContDiff ℝ 1 (r_hi i)) :
    (SobolevDiv.HDiv.field (equilibratedFluxTotalHDiv τ hΩ meanTrait hdiff_flux hr) :
      Euc d → Euc d) =ᵐ[domainMeasure Ω] equilibratedFluxTotal τ g_h meanTrait r_hi s_curr :=
  hDivOfContDiff_field_ae hΩ (contDiff_equilibratedFluxTotal τ meanTrait hdiff_flux hr)
/-- Almost-everywhere evaluation of the weak divergence of `equilibratedFluxTotalHDiv`. -/
theorem equilibratedFluxTotalHDiv_div_ae (hs : 0 < s) (hd : 0 < d) {τ : ℝ} (hτ : τ ≠ 0)
    {Ω : Opens (Euc d)} (hΩ : IsBounded (Ω : Set (Euc d))) (f_h s_prev r_h : Euc d → ℝ)
    (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ) (meanTrait : Fin s → Euc d)
    (Φ_h_val s_curr : Fin s → Euc d → ℝ)
    (hdiff_flux : ∀ i : Fin s,
      ContDiff ℝ 1 (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)))
    (hr : ∀ i : Fin s,
      ContDiff ℝ 1 (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr i)) :
    (SobolevDiv.HDiv.div (equilibratedFluxTotalHDiv τ hΩ meanTrait hdiff_flux hr) :
      Euc d → ℝ) =ᵐ[domainMeasure Ω]
      fun x ↦ (1 / τ) * (τ * f_h x + s_prev x - (1 - τ * r_h x) * globalDensityRec s_curr x -
        τ * ∑ i : Fin s, Φ_h_val i x) := by
  have hrhs := spatialDiv_equilibratedFluxTotal_eq hs hd hτ f_h s_prev r_h g_h meanTrait Φ_h_val
    s_curr hdiff_flux hr
  exact (hDivOfContDiff_div_ae hΩ _).mono fun x hx ↦ hx.trans (congrFun hrhs x)
/-- Elementwise integral flux equilibration over any subset $K \subseteq \mathbb{R}^d$. -/
theorem setIntegral_tau_mul_div_equilibratedFluxTotal_eq (hs : 0 < s) (hd : 0 < d)
    {τ : ℝ} (hτ : τ ≠ 0) (K : Set (Euc d)) (f_h s_prev r_h : Euc d → ℝ)
    (g_h : Euc d → Matrix (Fin d) (Fin d) ℝ) (meanTrait : Fin s → Euc d)
    (Φ_h_val s_curr : Fin s → Euc d → ℝ)
    (hdiff_flux : ∀ i : Fin s, ContDiff ℝ 1 (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)))
    (hr : ∀ i : Fin s,
      ContDiff ℝ 1 (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr i)) :
    ∫ x in K, τ * spatialDiv (equilibratedFluxTotal τ g_h meanTrait
        (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr) s_curr) x ∂volume =
      ∫ x in K, (τ * f_h x + s_prev x - (1 - τ * r_h x) * globalDensityRec s_curr x -
        τ * ∑ i : Fin s, Φ_h_val i x) ∂volume :=
  integral_congr_ae (Eventually.of_forall fun x ↦ by
    linarith [strong_flux_equilibration hs hd hτ f_h s_prev r_h g_h meanTrait Φ_h_val s_curr
      hdiff_flux hr x])

/-! ### 6. Intended-domain joint non-vacuity on the 3D unit cube $\Omega = (0, 1)^3$ -/
/-- Joint non-vacuity verification on $\Omega = (0, 1)^3 \subset \mathbb{R}^3$ for a two-species
($s = 2$, $d = 3$) ecosystem with $\tau = 1/20$, unit diffusion $g_h = I_3$, and non-constant
smooth species reconstructions. -/
theorem exists_twoSpecies_unitCube3D_equilibration_witness :
    ∃ (τ : ℝ) (f_h s_prev r_h : Euc 3 → ℝ) (g_h : Euc 3 → Matrix (Fin 3) (Fin 3) ℝ)
      (meanTrait : Fin 2 → Euc 3) (Φ_h_val s_curr : Fin 2 → Euc 3 → ℝ)
      (σ : HDiv 3 unitCube3D),
      0 < τ ∧
      remFluxTotal τ meanTrait
          (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr)
          (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) ≠ 0 ∧
      (SobolevDiv.HDiv.field σ : Euc 3 → Euc 3) =ᵐ[domainMeasure unitCube3D]
        equilibratedFluxTotal τ g_h meanTrait
          (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr) s_curr ∧
      (∀ v : H01 3 unitCube3D,
        ∫ x, ⟪SobolevDiv.HDiv.field σ x, h01GradL v x⟫_ℝ ∂(domainMeasure unitCube3D) +
          ∫ x, SobolevDiv.HDiv.div σ x * h01ValueL v x ∂(domainMeasure unitCube3D) = 0) ∧
      ∀ x : Euc 3,
        (1 - τ * r_h x) * globalDensityRec s_curr x + τ * (∑ i : Fin 2, Φ_h_val i x) +
          τ * spatialDiv (equilibratedFluxTotal τ g_h meanTrait
            (speciesDiscreteResidual τ f_h s_prev r_h g_h Φ_h_val s_curr) s_curr) x =
        τ * f_h x + s_prev x := by
  let τ : ℝ := 1 / 20
  let g_h : Euc 3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  let meanTrait : Fin 2 → Euc 3 := fun _ ↦ 0
  let s_curr : Fin 2 → Euc 3 → ℝ := fun _ x ↦ x.ofLp 0
  have hgrad_eq : ∀ i : Fin 2, (fun y : Euc 3 ↦ matVec (g_h y) (spatialGrad (s_curr i) y)) =
      fun _ ↦ EuclideanSpace.single 0 (1 : ℝ) := fun i ↦ by
    ext y j
    have hfd : fderiv ℝ (s_curr i) y = EuclideanSpace.proj (𝕜 := ℝ) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.fderiv
    rw [matVec_def]
    change (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (spatialGrad (s_curr i) y).ofLp j = _
    rw [Matrix.one_mulVec]; change spatialGrad (s_curr i) y j = _; rw [spatialGrad_apply, hfd]
    change (EuclideanSpace.single j (1 : ℝ)).ofLp 0 = _; by_cases hj : j = 0 <;> simp [hj]
  have hdiff : ∀ i : Fin 2, ContDiff ℝ 1 (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)) :=
    fun i ↦ by rw [hgrad_eq i]; exact contDiff_const
  have hr_eq : ∀ i : Fin 2,
      speciesDiscreteResidual τ (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) g_h (fun _ _ ↦ 0) s_curr i =
        fun x ↦ (11 / 20 : ℝ) - (19 / 20 : ℝ) * x.ofLp 0 := fun i ↦ by
    ext x
    have hdiv0 : spatialDiv (fun y ↦ matVec (g_h y) (spatialGrad (s_curr i) y)) x = 0 := by
      rw [hgrad_eq i, spatialDiv_def]; simp
    rw [speciesDiscreteResidual_def, hdiv0]; simp only [τ, s_curr, Nat.cast_ofNat]; ring
  have hr : ∀ i : Fin 2, ContDiff ℝ 1
      (speciesDiscreteResidual τ (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) g_h (fun _ _ ↦ 0) s_curr i) :=
    fun i ↦ by
      rw [hr_eq i]; exact contDiff_const.sub (contDiff_const.mul (contDiff_coord contDiff_id 0))
  let σ : HDiv 3 unitCube3D :=
    equilibratedFluxTotalHDiv τ isBounded_unitCube3D meanTrait hdiff hr
  refine ⟨τ, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 1, g_h, meanTrait, fun _ _ ↦ 0, s_curr, σ,
    by norm_num [τ], ?_,
    equilibratedFluxTotalHDiv_field_ae τ isBounded_unitCube3D meanTrait hdiff hr,
    fun v ↦ hDiv_integral_inner_grad_add_mul_value_eq_zero σ v,
    strong_flux_equilibration (by decide) (by decide) (by norm_num [τ]) _ _ _ g_h meanTrait _
      s_curr hdiff hr⟩
  intro hzero
  let x1 : Euc 3 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let r_hi := speciesDiscreteResidual τ (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) g_h (fun _ _ ↦ 0) s_curr
  have hcoord1 : (remFluxTotal τ meanTrait r_hi x1).ofLp 1 = 0 := by rw [hzero]; simp
  have hval : ∀ i : Fin 2, (remFluxSpecies τ meanTrait r_hi i x1).ofLp 1 = -(8 / 3 : ℝ) :=
    fun i ↦ by
      rw [remFluxSpecies_apply]
      have hrep : ∀ ζ : ℝ, r_hi i (replaceCoord x1 1 ζ) = -(2 / 5 : ℝ) := fun ζ ↦ by
        have hx0 : (replaceCoord x1 1 ζ).ofLp 0 = 1 := replaceCoord_ne x1 ζ (by decide)
        change speciesDiscreteResidual τ (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) g_h (fun _ _ ↦ 0)
          s_curr i (replaceCoord x1 1 ζ) = _
        rw [hr_eq i]; dsimp only; rw [hx0]; norm_num
      simp only [hrep, meanTrait, x1, PiLp.zero_apply, intervalIntegral.integral_const,
        smul_eq_mul, τ]; norm_num
  have hsum : (remFluxTotal τ meanTrait r_hi x1).ofLp 1 = -(16 / 3 : ℝ) := by
    rw [remFluxTotal_def]; simp only [Fin.sum_univ_two, PiLp.add_apply, hval]; norm_num
  linarith

end Papers.arxiv_2102_04746
