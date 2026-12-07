module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On Fundamental Solutions
   of Higher-Order Space-Fractional Dirac equations", arXiv:2104.01500,
   https://arxiv.org/abs/2104.01500, DOI: https://doi.org/10.1002/mma.7714. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.RieszPrincipalValue
public import Papers.arxiv_2104_01500.DiracCauchy
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Singular-Integral Representation of $\Phi_\alpha(x, t; \theta)$ (Section 4.2)

This module formalizes Section 4.2 (Eqs. 34–38) of Nelson Faustino, *On Fundamental Solutions of
Higher-Order Space-Fractional Dirac equations* (`arXiv:2104.01500v2`):

* `rieszKernel_stdBasisVec_apply`: explicit Euclidean formula
  $E_j(x) = \frac{\Gamma((n+1)/2)}{\pi^{(n+1)/2}} \frac{x_j}{|x|^{n+1}}$ (Eq. 35).
* `rieszHilbertTruncatedLeft`, `rieszHilbertTruncatedRight`,
  `rieszHilbertTruncatedRight_algebraMap`: left- and right-multiplying $\varepsilon$-truncated
  Clifford Riesz–Hilbert singular integrals and their coincidence on scalar-valued kernels.
* `rieszHilbertFun_eq_sum`, `tendsto_rieszHilbertTruncatedLeft`: component decomposition
  $\mathcal{H}\Psi = \sum_{j=1}^n \mathbf{e}_j R_j\Psi$ and pointwise Stein–Weiss principal-value
  convergence for $C^1$ functions in $L^1 \cap L^2$ with $\mathcal{F}\Psi \in L^1$.
* `exists_schwartz_rieszHilbertTruncatedRight_ne_left`: $n = 2$ Schwartz counterexample
  demonstrating that Eq. (37) requires left multiplication by $y/|y|^{n+1}$ on general
  Clifford-valued inputs (while coinciding with right multiplication on scalar $K_{\alpha,n}$).
* `spaceFracDiracKernel_eq_pv_singular_integral`: principal-value singular integral representation
  of $\Phi_\alpha(x, t; \theta)$ (Eq. 38).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_01500

open MeasureTheory Complex Filter Set
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal SchwartzMap TemperedDistribution
  FourierTransform Topology

/-! ### 1. Riesz Kernels and Truncated Clifford Riesz–Hilbert Integrals (Eqs. 35–37) -/

/-- Explicit Euclidean formula for the Riesz kernel (Eq. 35):
$E_j(x) = \frac{\Gamma((n+1)/2)}{\pi^{(n+1)/2}} \frac{x_j}{|x|^{n+1}}$. -/
theorem rieszKernel_stdBasisVec_apply {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.rieszKernel (stdBasisVec n j) x =
      Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) *
        x j / ‖x‖ ^ (n + 1) := by
  rw [TauCeti.rieszKernel_apply, TauCeti.rieszConst_def, finrank_euclideanSpace_fin]
  have hinner : ⟪x, stdBasisVec n j⟫_ℝ = x j := by
    rw [stdBasisVec_def, EuclideanSpace.inner_single_right]; simp
  rw [hinner]

/-- Left-multiplying $\varepsilon$-truncated Clifford Riesz–Hilbert singular integral
$\frac{\Gamma((n+1)/2)}{\pi^{(n+1)/2}}
\int_{|y| > \varepsilon} \frac{y}{|y|^{n+1}} \Psi(x - y)\,dy$. -/
noncomputable def rieszHilbertTruncatedLeft (n : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ComplexClifford n :=
  ((Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) •
    ∫ y in {y : EuclideanSpace ℝ (Fin n) | ε < ‖y‖},
      ((‖y‖ ^ (n + 1))⁻¹ : ℝ) • (cliffordVec n y * Ψ (x - y))

theorem rieszHilbertTruncatedLeft_def (n : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) (ε : ℝ) :
    rieszHilbertTruncatedLeft n Ψ ε = fun x ↦
      ((Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) •
        ∫ y in {y : EuclideanSpace ℝ (Fin n) | ε < ‖y‖},
          ((‖y‖ ^ (n + 1))⁻¹ : ℝ) • (cliffordVec n y * Ψ (x - y)) := by rfl

@[simp] theorem rieszHilbertTruncatedLeft_apply (n : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszHilbertTruncatedLeft n Ψ ε x =
      ((Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) •
        ∫ y in {y : EuclideanSpace ℝ (Fin n) | ε < ‖y‖},
          ((‖y‖ ^ (n + 1))⁻¹ : ℝ) • (cliffordVec n y * Ψ (x - y)) := by rfl

/-- Right-multiplying $\varepsilon$-truncated Clifford Riesz–Hilbert singular integral (as written
in Eq. 37):
$\frac{\Gamma((n+1)/2)}{\pi^{(n+1)/2}}
\int_{|y| > \varepsilon} \Psi(x - y)\frac{y}{|y|^{n+1}}\,dy$. -/
noncomputable def rieszHilbertTruncatedRight (n : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ComplexClifford n :=
  ((Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) •
    ∫ y in {y : EuclideanSpace ℝ (Fin n) | ε < ‖y‖},
      ((‖y‖ ^ (n + 1))⁻¹ : ℝ) • (Ψ (x - y) * cliffordVec n y)

theorem rieszHilbertTruncatedRight_def (n : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) (ε : ℝ) :
    rieszHilbertTruncatedRight n Ψ ε = fun x ↦
      ((Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) •
        ∫ y in {y : EuclideanSpace ℝ (Fin n) | ε < ‖y‖},
          ((‖y‖ ^ (n + 1))⁻¹ : ℝ) • (Ψ (x - y) * cliffordVec n y) := by rfl

@[simp] theorem rieszHilbertTruncatedRight_apply (n : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszHilbertTruncatedRight n Ψ ε x =
      ((Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) •
        ∫ y in {y : EuclideanSpace ℝ (Fin n) | ε < ‖y‖},
          ((‖y‖ ^ (n + 1))⁻¹ : ℝ) • (Ψ (x - y) * cliffordVec n y) := by rfl

/-- Coincidence of right and left Clifford multiplication on scalar-valued functions
$\Psi(y) = \mathrm{algebraMap}\,\mathbb{C}\,(\mathbb{C} \otimes \mathcal{C}\ell_{0,n})$
applied to $g(y)$. -/
theorem rieszHilbertTruncatedRight_algebraMap (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszHilbertTruncatedRight n (fun y ↦ algebraMap ℂ (ComplexClifford n) (g y)) ε x =
      rieszHilbertTruncatedLeft n (fun y ↦ algebraMap ℂ (ComplexClifford n) (g y)) ε x := by
  simp only [rieszHilbertTruncatedRight_apply, rieszHilbertTruncatedLeft_apply, Algebra.commutes]

/-- Exact sum identity linking `rieszHilbertTruncatedLeft` and
`MeasureTheory.rieszTruncatedIntegral` along the orthonormal basis $\mathbf{e}_1, \ldots,
\mathbf{e}_n$. -/
theorem rieszHilbertTruncatedLeft_eq_sum {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n} {ε : ℝ}
    (x : EuclideanSpace ℝ (Fin n))
    (hInt : ∀ j : Fin n, IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.rieszKernel (stdBasisVec n j) y • Ψ (x - y)) {y : EuclideanSpace ℝ (Fin n) | ε < ‖y‖}
      volume) :
    rieszHilbertTruncatedLeft n Ψ ε x =
      ∑ j : Fin n, cliffordGen n j *
        MeasureTheory.rieszTruncatedIntegral (stdBasisVec n j) Ψ ε x := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {y | ε < ‖y‖}
  let c : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)
  have hterm : ∀ j : Fin n,
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        c • (((‖y‖ ^ (n + 1))⁻¹ : ℝ) • (y j • (cliffordGen n j * Ψ (x - y))))) =
      fun y ↦ mulLeftCLM n (cliffordGen n j)
        (TauCeti.rieszKernel (stdBasisVec n j) y • Ψ (x - y)) :=
    fun j ↦ funext fun y ↦ by
      rw [mulLeftCLM_apply, rieszKernel_stdBasisVec_apply, smul_smul, smul_smul,
        Algebra.mul_smul_comm]
      congr 1; dsimp [c]; ring
  have heq_integrand : (fun y : EuclideanSpace ℝ (Fin n) ↦
      c • (((‖y‖ ^ (n + 1))⁻¹ : ℝ) • (cliffordVec n y * Ψ (x - y)))) =
      fun y ↦ ∑ j : Fin n, mulLeftCLM n (cliffordGen n j)
        (TauCeti.rieszKernel (stdBasisVec n j) y • Ψ (x - y)) := by
    ext y
    rw [cliffordVec_eq_sum, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc]; exact congr_fun (hterm j) y
  rw [rieszHilbertTruncatedLeft_apply]
  have hc_eq : ((c : ℂ) • ∫ y in S, ((‖y‖ ^ (n + 1))⁻¹ : ℝ) •
        (cliffordVec n y * Ψ (x - y))) =
      c • ∫ y in S, ((‖y‖ ^ (n + 1))⁻¹ : ℝ) • (cliffordVec n y * Ψ (x - y)) :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) c _).symm
  change ((c : ℂ) • ∫ y in S, ((‖y‖ ^ (n + 1))⁻¹ : ℝ) • (cliffordVec n y * Ψ (x - y))) = _
  rw [hc_eq, ← integral_smul, heq_integrand,
    MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      (mulLeftCLM n (cliffordGen n j)).integrable_comp (hInt j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.rieszTruncatedIntegral_apply, ← mulLeftCLM_apply]
  exact (mulLeftCLM n (cliffordGen n j)).integral_comp_comm (hInt j)

private theorem integrable_comp_two_pi_smul' {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → E} (hg : Integrable g volume) :
    Integrable (fun η ↦ g ((2 * Real.pi) • η)) volume := by
  have hc : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  let h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smul (Units.mk0 (2 * Real.pi) hc)
  have hh : (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = ((2 * Real.pi) • ·) := rfl
  rw [show (fun η ↦ g ((2 * Real.pi) • η)) = g ∘ h from rfl,
    ← h.measurableEmbedding.integrable_map_iff, hh, Measure.map_addHaar_smul volume hc]
  exact hg.smul_measure ENNReal.ofReal_ne_top

private theorem integrableOn_rieszKernel_smul_sub {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : EuclideanSpace ℝ (Fin n)} {Ψ : EuclideanSpace ℝ (Fin n) → F}
    (hΨ : Integrable Ψ volume) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun y ↦ TauCeti.rieszKernel v y • Ψ (x - y))
      {y : EuclideanSpace ℝ (Fin n) | ε < ‖y‖} volume := by
  let C : ℝ := TauCeti.rieszConst (EuclideanSpace ℝ (Fin n)) * ‖v‖ / ε ^ n
  have hc_nn : 0 ≤ TauCeti.rieszConst (EuclideanSpace ℝ (Fin n)) := TauCeti.rieszConst_nonneg _
  have hbound : ∀ y : EuclideanSpace ℝ (Fin n), ε < ‖y‖ →
      ‖TauCeti.rieszKernel v y • Ψ (x - y)‖ ≤ C * ‖Ψ (x - y)‖ := fun y hy ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((TauCeti.abs_rieszKernel_le v y).trans ?_) (norm_nonneg _)
    rw [finrank_euclideanSpace_fin]
    exact div_le_div_of_nonneg_left (mul_nonneg hc_nn (norm_nonneg v))
      (pow_pos hε n) (pow_le_pow_left₀ hε.le hy.le n)
  have hmeas : AEStronglyMeasurable (fun y ↦ TauCeti.rieszKernel v y • Ψ (x - y))
      (volume.restrict {y | ε < ‖y‖}) :=
    ((TauCeti.measurable_rieszKernel v).aestronglyMeasurable.smul
      (hΨ.comp_sub_left x).aestronglyMeasurable).restrict
  exact ((hΨ.comp_sub_left x).norm.const_mul C).integrableOn.mono' hmeas
    (ae_restrict_of_forall_mem (measurableSet_lt measurable_const measurable_norm) hbound)

/-- Component decomposition of the Fourier-multiplier Riesz–Hilbert operator:
$\mathcal{H}\Psi(x) = \sum_{j=1}^n \mathbf{e}_j (R_j \Psi)(x)$. -/
theorem rieszHilbertFun_eq_sum {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n}
    (hFΨ : Integrable (paperFourier Ψ) volume) (x : EuclideanSpace ℝ (Fin n)) :
    rieszHilbertFun n Ψ x =
      ∑ j : Fin n, cliffordGen n j *
        𝓕⁻ (fun η ↦ TauCeti.rieszSymbol (stdBasisVec n j) η • 𝓕 Ψ η) x := by
  rw [rieszHilbertFun_apply, paperFourierInv_eq_fourierInv, Real.fourierInv_eq']
  have hintegrand : (fun η : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (↑(2 * Real.pi * ⟪η, x⟫_ℝ) * Complex.I) •
        (rieszHilbertSymbol n ((2 * Real.pi) • η) * paperFourier Ψ ((2 * Real.pi) • η))) =
      fun η ↦ ∑ j : Fin n, mulLeftCLM n (cliffordGen n j)
        (Complex.exp (↑(2 * Real.pi * ⟪η, x⟫_ℝ) * Complex.I) •
          (TauCeti.rieszSymbol (stdBasisVec n j) η • 𝓕 Ψ η)) := by
    ext η
    rw [rieszHilbertSymbol_smul n Real.two_pi_pos η, rieszHilbertSymbol_eq_sum, Finset.sum_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← fourier_eq_paperFourier, mulLeftCLM_apply, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  have hF_int : Integrable (𝓕 Ψ) volume := by
    rw [show 𝓕 Ψ = fun η ↦ paperFourier Ψ ((2 * Real.pi) • η) from
      funext (fourier_eq_paperFourier Ψ)]
    exact integrable_comp_two_pi_smul' hFΨ
  have hterm_int : ∀ j : Fin n, Integrable (fun η : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (↑(2 * Real.pi * ⟪η, x⟫_ℝ) * Complex.I) •
        (TauCeti.rieszSymbol (stdBasisVec n j) η • 𝓕 Ψ η)) volume := fun j ↦ by
    refine hF_int.norm.mono' ?_ (Eventually.of_forall fun η ↦ ?_)
    · refine (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul
          continuous_const)).aestronglyMeasurable.smul ?_
      exact (TauCeti.measurable_rieszSymbol (stdBasisVec n j)).aestronglyMeasurable.smul
        hF_int.aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp, norm_smul,
        show (↑(2 * Real.pi * ⟪η, x⟫_ℝ) * Complex.I).re = 0 by simp, Real.exp_zero, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((TauCeti.norm_rieszSymbol_le (stdBasisVec n j) η).trans_eq (norm_stdBasisVec n j))
  rw [hintegrand, integral_finsetSum Finset.univ fun j _ ↦
    (mulLeftCLM n (cliffordGen n j)).integrable_comp (hterm_int j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(mulLeftCLM n (cliffordGen n j)).integral_comp_comm (hterm_int j), mulLeftCLM_apply,
    Real.fourierInv_eq']

/-- Pointwise Stein–Weiss principal-value convergence of `rieszHilbertTruncatedLeft` to
`rieszHilbertFun n Ψ x` for every $C^1$ function $\Psi \in L^1 \cap L^2$ with
$\mathcal{F}\Psi \in L^1$. -/
theorem tendsto_rieszHilbertTruncatedLeft {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n} (hΨ_diff : ContDiff ℝ 1 Ψ)
    (hΨ₁ : Integrable Ψ volume) (hΨ₂ : MemLp Ψ 2 volume)
    (hFΨ : Integrable (paperFourier Ψ) volume) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε : ℝ ↦ rieszHilbertTruncatedLeft n Ψ ε x) (𝓝[>] 0)
      (𝓝 (rieszHilbertFun n Ψ x)) := by
  have hF_int : Integrable (𝓕 Ψ) volume := by
    rw [show 𝓕 Ψ = fun η ↦ paperFourier Ψ ((2 * Real.pi) • η) from
      funext (fourier_eq_paperFourier Ψ)]
    exact integrable_comp_two_pi_smul' hFΨ
  have hcongr : (fun ε : ℝ ↦ rieszHilbertTruncatedLeft n Ψ ε x) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ∑ j : Fin n, mulLeftCLM n (cliffordGen n j)
        (MeasureTheory.rieszTruncatedIntegral (stdBasisVec n j) Ψ ε x) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [rieszHilbertTruncatedLeft_eq_sum x fun j ↦
      integrableOn_rieszKernel_smul_sub hΨ₁ (mem_Ioi.mp hε) x]
    simp only [mulLeftCLM_apply]
  refine Tendsto.congr' hcongr.symm ?_
  rw [rieszHilbertFun_eq_sum hFΨ x]
  simp_rw [← mulLeftCLM_apply]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  exact ((mulLeftCLM n (cliffordGen n j)).continuous.tendsto _).comp
    (MeasureTheory.tendsto_rieszTruncatedIntegral_fourierInv (stdBasisVec n j)
      hΨ_diff hΨ₁ hΨ₂ hF_int x)

/-- Schwartz counterexample in dimension $n = 2$ showing that the right-multiplying singular
integral in Eq. (37) ($\int_{|y| > \varepsilon} \Psi(x - y) \frac{y}{|y|^{n+1}}\,dy$) does not
coincide with `rieszHilbertTruncatedLeft` or $\mathcal{H}\Psi$ on general Clifford-valued
functions (whereas they agree on scalar-valued $K_{\alpha,n}$). -/
theorem exists_schwartz_rieszHilbertTruncatedRight_ne_left :
    ∃ Ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ComplexClifford 2),
      (∀ᶠ ε : ℝ in 𝓝[>] 0,
        rieszHilbertTruncatedRight 2 Ψ ε 0 ≠ rieszHilbertTruncatedLeft 2 Ψ ε 0) ∧
      ∃ L : ComplexClifford 2,
        Tendsto (fun ε : ℝ ↦ rieszHilbertTruncatedRight 2 Ψ ε 0) (𝓝[>] 0) (𝓝 L) ∧
        L ≠ rieszHilbertFun 2 Ψ 0 := by
  let c : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • stdBasisVec 2 0
  let b : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let χ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := paperFourierInvSchwartz ℂ 2 χ
  let mulE1CLM : ℂ →L[ℂ] ComplexClifford 2 :=
    ((LinearMap.toSpanSingleton ℂ (ComplexClifford 2) (cliffordGen 2 1))).toContinuousLinearMap
  let Ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ComplexClifford 2) := g.postcompCLM (𝕜 := ℂ) mulE1CLM
  have hg_four : 𝓕 (g : EuclideanSpace ℝ (Fin 2) → ℂ) =
      fun η ↦ (χ ((2 * Real.pi) • η) : ℂ) := funext fun η ↦ by
    rw [fourier_eq_paperFourier, show (g : EuclideanSpace ℝ (Fin 2) → ℂ) =
        paperFourierInv (χ : EuclideanSpace ℝ (Fin 2) → ℂ) from coe_paperFourierInvSchwartz χ,
      paperFourier_paperFourierInv_schwartz]
  have hFg_int : Integrable (𝓕 (g : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
    rw [hg_four]
    exact integrable_comp_two_pi_smul' (χ.integrable (μ := volume))
  have hR0_ne : 𝓕⁻ (fun η ↦ TauCeti.rieszSymbol (stdBasisVec 2 0) η •
      𝓕 (g : EuclideanSpace ℝ (Fin 2) → ℂ) η) 0 ≠ 0 := by
    rw [Real.fourierInv_eq']
    let f_real : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun η ↦ ⟪η, stdBasisVec 2 0⟫_ℝ / ‖η‖ * b ((2 * Real.pi) • η)
    have hcongr : (fun η : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (↑(2 * Real.pi * ⟪η, (0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ) * Complex.I) •
          (TauCeti.rieszSymbol (stdBasisVec 2 0) η • 𝓕 (g : EuclideanSpace ℝ (Fin 2) → ℂ) η)) =
        fun η ↦ (-Complex.I) • ((f_real η : ℝ) : ℂ) := funext fun η ↦ by
      rw [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
        TauCeti.rieszSymbol_apply, hg_four]
      dsimp only [f_real]
      change -Complex.I * ((⟪η, stdBasisVec 2 0⟫_ℝ / ‖η‖ : ℝ) : ℂ) * (b ((2 * Real.pi) • η) : ℂ) =
        -Complex.I * (((⟪η, stdBasisVec 2 0⟫_ℝ / ‖η‖ * b ((2 * Real.pi) • η) : ℝ) : ℂ))
      push_cast; ring
    rw [hcongr]
    have hf_real_int : Integrable f_real volume := by
      refine (integrable_comp_two_pi_smul' (χ.integrable (μ := volume))).norm.mono' ?_
        (Eventually.of_forall fun η ↦ ?_)
      · exact (((continuous_id.inner continuous_const).measurable.div measurable_norm).mul
          (b.continuous.comp
            (continuous_id.const_smul (2 * Real.pi))).measurable).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        have hratio : |⟪η, stdBasisVec 2 0⟫_ℝ / ‖η‖| ≤ 1 := by
          rw [abs_div, abs_norm]
          by_cases hη : ‖η‖ = 0
          · simp [hη]
          · exact (div_le_one (lt_of_le_of_ne (norm_nonneg η) (Ne.symm hη))).mpr
              ((abs_real_inner_le_norm η (stdBasisVec 2 0)).trans_eq (by simp))
        have hbn : |b ((2 * Real.pi) • η)| = b ((2 * Real.pi) • η) :=
          abs_of_nonneg b.nonneg
        have hχn : ‖(χ ((2 * Real.pi) • η) : ℂ)‖ = b ((2 * Real.pi) • η) := by
          change ‖(b ((2 * Real.pi) • η) : ℂ)‖ = _
          rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
        rw [hbn, hχn]
        exact mul_le_of_le_one_left b.nonneg hratio
    have hf_real_pos : 0 < ∫ η : EuclideanSpace ℝ (Fin 2), f_real η := by
      let η₀ : EuclideanSpace ℝ (Fin 2) := (2 * Real.pi)⁻¹ • c
      have hcoord_pos : ∀ η : EuclideanSpace ℝ (Fin 2), b ((2 * Real.pi) • η) ≠ 0 →
          0 < ⟪η, stdBasisVec 2 0⟫_ℝ := fun η hne ↦ by
        have hmem : (2 * Real.pi) • η ∈ Function.support b := hne
        rw [b.support_eq] at hmem
        have hdist : ‖(2 * Real.pi) • η - c‖ < 1 := Metric.mem_ball.mp hmem
        have hcomp : |((2 * Real.pi) • η - c) 0| < 1 := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le ((2 * Real.pi) • η - c) 0).trans_lt hdist
        have hval : ((2 * Real.pi) • η - c) 0 = 2 * Real.pi * η 0 - 2 := by
          simp [c, stdBasisVec_apply]
        have hlt1 : 1 < 2 * Real.pi * η 0 := by linarith [(abs_lt.mp (hval ▸ hcomp)).1]
        have hη0 : 0 < η 0 := by nlinarith [Real.two_pi_pos]
        rwa [show ⟪η, stdBasisVec 2 0⟫_ℝ = η 0 by
          rw [stdBasisVec_def, EuclideanSpace.inner_single_right]; simp]
      have hf_nn : 0 ≤ f_real := fun η ↦ by
        dsimp [f_real]
        by_cases h0 : b ((2 * Real.pi) • η) = 0
        · simp [h0]
        · exact mul_nonneg (div_nonneg (hcoord_pos η h0).le (norm_nonneg η)) b.nonneg
      have hf_η₀ : f_real η₀ ≠ 0 := by
        have hsc : (2 * Real.pi) • η₀ = c := smul_inv_smul₀ Real.two_pi_pos.ne' c
        have hb1 : b ((2 * Real.pi) • η₀) = 1 := by
          rw [hsc]; exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
        have hinn : ⟪η₀, stdBasisVec 2 0⟫_ℝ = (2 * Real.pi)⁻¹ * 2 := by
          dsimp [η₀, c]; rw [real_inner_smul_left, real_inner_smul_left, inner_stdBasisVec]; simp
        have hnorm : ‖η₀‖ = (2 * Real.pi)⁻¹ * 2 := by
          dsimp [η₀, c]
          rw [norm_smul, norm_smul, norm_stdBasisVec, mul_one,
            Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le),
            Real.norm_of_nonneg zero_le_two]
        dsimp [f_real]; rw [hb1, hinn, hnorm, mul_one, div_self (by positivity)]
        exact one_ne_zero
      have hf_cont : Continuous f_real := by
        refine continuous_iff_continuousAt.mpr fun η ↦ ?_
        by_cases h0 : η = 0
        · subst h0
          have hev : f_real =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] fun _ ↦ 0 := by
            have hball_mem : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * Real.pi)⁻¹ ∈
                𝓝 (0 : EuclideanSpace ℝ (Fin 2)) :=
              Metric.ball_mem_nhds 0 (inv_pos.mpr Real.two_pi_pos)
            filter_upwards [hball_mem] with y hy
            have hny : ‖(2 * Real.pi) • y - c‖ ≥ 1 := by
              have hlt : ‖(2 * Real.pi) • y‖ < 1 := by
                rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
                calc 2 * Real.pi * ‖y‖ < 2 * Real.pi * (2 * Real.pi)⁻¹ :=
                      mul_lt_mul_of_pos_left
                        (by simpa [dist_zero_right] using Metric.mem_ball.mp hy) Real.two_pi_pos
                  _ = 1 := mul_inv_cancel₀ Real.two_pi_pos.ne'
              have hc2 : ‖c‖ = 2 := by
                dsimp [c]
                rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_of_nonneg zero_le_two]
              linarith [norm_sub_norm_le c ((2 * Real.pi) • y), norm_sub_rev ((2 * Real.pi) • y) c]
            have hb0 : b ((2 * Real.pi) • y) = 0 :=
              Function.notMem_support.mp fun hm ↦
                not_le.mpr (Metric.mem_ball.mp (b.support_eq ▸ hm)) hny
            simp [f_real, hb0]
          exact EventuallyEq.continuousAt hev
        · exact ((ContinuousAt.div (continuous_id.inner continuous_const).continuousAt
            continuous_norm.continuousAt (norm_ne_zero_iff.mpr h0)).mul
            (b.continuous.comp (continuous_id.const_smul (2 * Real.pi))).continuousAt)
      exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hf_cont hf_real_int hf_nn hf_η₀
    rw [integral_smul, show (∫ η : EuclideanSpace ℝ (Fin 2), ((f_real η : ℝ) : ℂ)) =
        ((∫ η : EuclideanSpace ℝ (Fin 2), f_real η : ℝ) : ℂ) from integral_complex_ofReal]
    exact smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hf_real_pos.ne')
  have hL_eq : ∀ {ε : ℝ}, 0 < ε → rieszHilbertTruncatedLeft 2 Ψ ε 0 =
      ∑ j : Fin 2, MeasureTheory.rieszTruncatedIntegral (stdBasisVec 2 j) g ε 0 •
        (cliffordGen 2 j * cliffordGen 2 1) := fun {ε} hε ↦ by
    have hΨ_eq : (Ψ : EuclideanSpace ℝ (Fin 2) → ComplexClifford 2) =
        fun x ↦ g x • cliffordGen 2 1 := rfl
    rw [hΨ_eq]
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | ε < ‖y‖}
    let L := ((LinearMap.toSpanSingleton ℂ (ComplexClifford 2)
      (cliffordGen 2 1))).toContinuousLinearMap
    have hInt : ∀ j : Fin 2, IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.rieszKernel (stdBasisVec 2 j) y • (g (0 - y) • cliffordGen 2 1)) S volume :=
      fun j ↦ by
        have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            TauCeti.rieszKernel (stdBasisVec 2 j) y • (g (0 - y) • cliffordGen 2 1)) =
            fun y ↦ L (TauCeti.rieszKernel (stdBasisVec 2 j) y • g (0 - y)) := by
          ext y; simp [L, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
        rw [hcomp]
        exact L.integrableOn_comp
          (integrableOn_rieszKernel_smul_sub (g.integrable (μ := volume)) hε 0)
    rw [rieszHilbertTruncatedLeft_eq_sum 0 hInt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.rieszTruncatedIntegral_apply, MeasureTheory.rieszTruncatedIntegral_apply]
    have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.rieszKernel (stdBasisVec 2 j) y • (g (0 - y) • cliffordGen 2 1)) =
        fun y ↦ L (TauCeti.rieszKernel (stdBasisVec 2 j) y • g (0 - y)) := by
      ext y; simp [L, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    rw [hcomp, L.integral_comp_comm
      (integrableOn_rieszKernel_smul_sub (g.integrable (μ := volume)) hε 0), ← mulLeftCLM_apply]
    change mulLeftCLM 2 (cliffordGen 2 j)
      ((∫ y in S, TauCeti.rieszKernel (stdBasisVec 2 j) y • g (0 - y)) • cliffordGen 2 1) = _
    rw [ContinuousLinearMap.map_smul, mulLeftCLM_apply]
  have hR_eq : ∀ {ε : ℝ}, 0 < ε → rieszHilbertTruncatedRight 2 Ψ ε 0 =
      ∑ j : Fin 2, MeasureTheory.rieszTruncatedIntegral (stdBasisVec 2 j) g ε 0 •
        (cliffordGen 2 1 * cliffordGen 2 j) := fun {ε} hε ↦ by
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | ε < ‖y‖}
    let c₀ : ℝ := Real.Gamma (((2 : ℝ) + 1) / 2) / Real.pi ^ (((2 : ℝ) + 1) / 2)
    have hc₀_pos : 0 < c₀ := div_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.rpow_pos_of_pos Real.pi_pos _)
    have hkern_eq : ∀ (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
        c₀⁻¹ * TauCeti.rieszKernel (stdBasisVec 2 j) y = (‖y‖ ^ (2 + 1))⁻¹ * y j := fun j y ↦ by
      rw [rieszKernel_stdBasisVec_apply]; dsimp [c₀]; field_simp [hc₀_pos.ne']
    have hintegrand : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ((‖y‖ ^ (2 + 1))⁻¹ : ℝ) • (Ψ (0 - y) * cliffordVec 2 y)) =
        fun y ↦ ∑ j : Fin 2,
          c₀⁻¹ • (TauCeti.rieszKernel (stdBasisVec 2 j) y •
            (g (0 - y) • (cliffordGen 2 1 * cliffordGen 2 j))) := by
      ext y
      have hΨy : Ψ (0 - y) = (g (0 - y) : ℂ) • cliffordGen 2 1 := rfl
      rw [hΨy, cliffordVec_eq_sum, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc,
        show (‖y‖ ^ (2 + 1))⁻¹ • y j • g (0 - y) • (cliffordGen 2 1 * cliffordGen 2 j) =
            ((‖y‖ ^ (2 + 1))⁻¹ * y j) • (g (0 - y) • (cliffordGen 2 1 * cliffordGen 2 j)) by
          rw [smul_smul],
        ← hkern_eq j y, ← smul_smul]
    have hg_int : ∀ j : Fin 2, IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.rieszKernel (stdBasisVec 2 j) y • g (0 - y)) S volume := fun j ↦
      integrableOn_rieszKernel_smul_sub (g.integrable (μ := volume)) hε 0
    have hterm_int : ∀ j : Fin 2, IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
        c₀⁻¹ • (TauCeti.rieszKernel (stdBasisVec 2 j) y •
          (g (0 - y) • (cliffordGen 2 1 * cliffordGen 2 j)))) S volume := fun j ↦ by
      let L := ((LinearMap.toSpanSingleton ℂ (ComplexClifford 2)
        (cliffordGen 2 1 * cliffordGen 2 j))).toContinuousLinearMap
      have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          c₀⁻¹ • (TauCeti.rieszKernel (stdBasisVec 2 j) y •
            (g (0 - y) • (cliffordGen 2 1 * cliffordGen 2 j)))) =
          fun y ↦ c₀⁻¹ • L (TauCeti.rieszKernel (stdBasisVec 2 j) y • g (0 - y)) := by
        ext y; simp [L, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      rw [hcomp]
      exact (L.integrableOn_comp (hg_int j)).smul c₀⁻¹
    rw [rieszHilbertTruncatedRight_apply, hintegrand,
      MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
    have hc₀_val : ((Real.Gamma ((((2 : ℕ) : ℝ) + 1) / 2) /
          Real.pi ^ ((((2 : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ) = (c₀ : ℂ) := rfl
    rw [hc₀_val, Complex.coe_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul, smul_smul, mul_inv_cancel₀ hc₀_pos.ne', one_smul,
      MeasureTheory.rieszTruncatedIntegral_apply]
    let L := ((LinearMap.toSpanSingleton ℂ (ComplexClifford 2)
      (cliffordGen 2 1 * cliffordGen 2 j))).toContinuousLinearMap
    have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.rieszKernel (stdBasisVec 2 j) y •
          (g (0 - y) • (cliffordGen 2 1 * cliffordGen 2 j))) =
        fun y ↦ L (TauCeti.rieszKernel (stdBasisVec 2 j) y • g (0 - y)) := by
      ext y; simp [L, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    rw [hcomp, L.integral_comp_comm (hg_int j)]; rfl
  have hL_lim : Tendsto (fun ε : ℝ ↦ rieszHilbertTruncatedLeft 2 Ψ ε 0) (𝓝[>] 0)
      (𝓝 (rieszHilbertFun 2 Ψ 0)) :=
    tendsto_rieszHilbertTruncatedLeft (Ψ.smooth 1) Ψ.integrable (Ψ.memLp 2)
      ((coe_paperFourierSchwartz Ψ) ▸ (paperFourierSchwartz (ComplexClifford 2) 2 Ψ).integrable) 0
  let L_left : ComplexClifford 2 :=
    ∑ j : Fin 2, 𝓕⁻ (fun η ↦ TauCeti.rieszSymbol (stdBasisVec 2 j) η •
        𝓕 (g : EuclideanSpace ℝ (Fin 2) → ℂ) η) 0 •
      (cliffordGen 2 j * cliffordGen 2 1)
  have hL_eq_lim : rieszHilbertFun 2 Ψ 0 = L_left := by
    refine tendsto_nhds_unique hL_lim (Tendsto.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hL_eq (mem_Ioi.mp hε)).symm) ?_)
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    exact (MeasureTheory.tendsto_rieszTruncatedIntegral_schwartz
      (stdBasisVec 2 j) g 0).smul_const _
  let L : ComplexClifford 2 :=
    ∑ j : Fin 2, 𝓕⁻ (fun η ↦ TauCeti.rieszSymbol (stdBasisVec 2 j) η •
        𝓕 (g : EuclideanSpace ℝ (Fin 2) → ℂ) η) 0 •
      (cliffordGen 2 1 * cliffordGen 2 j)
  have hR_lim : Tendsto (fun ε : ℝ ↦ rieszHilbertTruncatedRight 2 Ψ ε 0) (𝓝[>] 0) (𝓝 L) := by
    refine Tendsto.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hR_eq (mem_Ioi.mp hε)).symm) ?_
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    exact (MeasureTheory.tendsto_rieszTruncatedIntegral_schwartz
      (stdBasisVec 2 j) g 0).smul_const _
  have hL_ne : L ≠ rieszHilbertFun 2 Ψ 0 := by
    intro heq
    rw [hL_eq_lim] at heq
    have hcoeff := congrArg (fun x ↦ (multivectorBasis 2).repr x {0, 1}) heq
    have he01 : cliffordGen 2 0 * cliffordGen 2 1 = multivectorBasis 2 {0, 1} := by
      rw [multivectorBasis_eq_prod_sort]
      have hs : Finset.sort (({0, 1} : Finset (Fin 2))) (· ≤ ·) = [(0 : Fin 2), 1] := by
        change Finset.sort (insert (0 : Fin 2) {1}) (· ≤ ·) = [0, 1]
        rw [Finset.sort_insert (· ≤ ·) (by simp) (by decide), Finset.sort_singleton]
      rw [hs]; simp
    have he10 : cliffordGen 2 1 * cliffordGen 2 0 = -(multivectorBasis 2 {0, 1}) := by
      rw [← he01]; exact cliffordGen_mul_comm_of_ne 2 (by decide)
    have h11 : cliffordGen 2 1 * cliffordGen 2 1 = -(multivectorBasis 2 ∅) := by
      rw [cliffordGen_sq, multivectorBasis_empty]
    have hlhs : (multivectorBasis 2).repr L {0, 1} =
        -(𝓕⁻ (fun η ↦ TauCeti.rieszSymbol (stdBasisVec 2 0) η •
          𝓕 (g : EuclideanSpace ℝ (Fin 2) → ℂ) η) 0) := by
      dsimp [L]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, he10, h11, map_neg, map_neg,
        Module.Basis.repr_self, Module.Basis.repr_self]
      simp
    have hrhs : (multivectorBasis 2).repr L_left {0, 1} =
        𝓕⁻ (fun η ↦ TauCeti.rieszSymbol (stdBasisVec 2 0) η •
          𝓕 (g : EuclideanSpace ℝ (Fin 2) → ℂ) η) 0 := by
      dsimp [L_left]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, he01, h11, map_neg,
        Module.Basis.repr_self, Module.Basis.repr_self]
      simp
    rw [hlhs, hrhs] at hcoeff
    have h2 : (2 : ℂ) * 𝓕⁻ (fun η ↦ TauCeti.rieszSymbol (stdBasisVec 2 0) η •
        𝓕 (g : EuclideanSpace ℝ (Fin 2) → ℂ) η) 0 = 0 := by
      linear_combination -hcoeff
    exact hR0_ne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hev_ne : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      rieszHilbertTruncatedRight 2 Ψ ε 0 ≠ rieszHilbertTruncatedLeft 2 Ψ ε 0 := by
    by_contra hnot
    have hfreq : ∃ᶠ ε in 𝓝[>] 0,
        rieszHilbertTruncatedRight 2 Ψ ε 0 = rieszHilbertTruncatedLeft 2 Ψ ε 0 := by
      simpa only [Filter.frequently_iff, not_eventually, not_not] using hnot
    have heq : L = rieszHilbertFun 2 Ψ 0 :=
      tendsto_nhds_unique_of_frequently_eq hR_lim hL_lim hfreq
    exact hL_ne heq
  exact ⟨Ψ, hev_ne, L, hR_lim, hL_ne⟩

/-! ### 2. Principal-Value Representation of $\Phi_\alpha(x, t; \theta)$ (Eq. 38) -/

private theorem contDiff_levyKernel_im_skewTime {α : ℝ} (hα : 1 < α) (n : ℕ) {t θ : ℝ}
    (ht : 0 < t) (hθ : |θ| < 1) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦
      algebraMap ℂ (ComplexClifford n)
        (((levyKernel α n y ((t : ℂ) *
          Complex.exp (Complex.I * Real.pi * θ / 2))).im : ℝ) : ℂ)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hτ₁ : 0 < ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)).re := re_skewTime_pos ht hθ
  have hcd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦
      levyKernel α n y ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))) :=
    (contDiff_levyKernel hα0 n hτ₁).of_le (by simp)
  let L : ℂ →L[ℝ] ComplexClifford n :=
    ((Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap.restrictScalars ℝ).comp
      (Complex.ofRealCLM.comp Complex.imCLM)
  exact L.contDiff.comp hcd

private theorem integrable_levyKernel_im_skewTime {α : ℝ} (hα : 1 < α) (n : ℕ) {t θ : ℝ}
    (ht : 0 < t) (hθ : |θ| < 1) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      algebraMap ℂ (ComplexClifford n)
        (((levyKernel α n y ((t : ℂ) *
          Complex.exp (Complex.I * Real.pi * θ / 2))).im : ℝ) : ℂ)) volume := by
  let L : ℂ →L[ℝ] ComplexClifford n :=
    ((Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap.restrictScalars ℝ).comp
      (Complex.ofRealCLM.comp Complex.imCLM)
  exact L.integrable_comp (integrable_levyKernel hα n (re_skewTime_pos ht hθ))

private theorem memLp_two_levyKernel_im_skewTime {α : ℝ} (hα : 1 < α) (n : ℕ) {t θ : ℝ}
    (ht : 0 < t) (hθ : |θ| < 1) :
    MemLp (fun y : EuclideanSpace ℝ (Fin n) ↦
      algebraMap ℂ (ComplexClifford n)
        (((levyKernel α n y ((t : ℂ) *
          Complex.exp (Complex.I * Real.pi * θ / 2))).im : ℝ) : ℂ)) 2 volume := by
  let L : ℂ →L[ℝ] ComplexClifford n :=
    ((Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap.restrictScalars ℝ).comp
      (Complex.ofRealCLM.comp Complex.imCLM)
  exact L.comp_memLp' (memLp_levyKernel hα n (re_skewTime_pos ht hθ) (by norm_num))

private theorem paperFourier_levyKernelClifford_eq' {α : ℝ} (hα : 1 < α) (n : ℕ) {τ : ℂ}
    (hτ : 0 < τ.re) (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier (fun y ↦ levyKernelClifford α n y τ) ξ =
      algebraMap ℂ (ComplexClifford n) (levySymbol α n τ ξ) := by
  let algCLM := (Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap
  have hint : Integrable (fun y ↦ Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) •
      levyKernel α n y τ) volume := by
    refine (integrable_levyKernel hα n hτ).norm.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))).aestronglyMeasurable.smul
        (continuous_levyKernel (zero_lt_one.trans hα) n hτ).aestronglyMeasurable)
    · rw [norm_smul, Complex.norm_exp,
        show (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
  have hcomp := algCLM.integral_comp_comm hint
  rw [paperFourier_apply]
  have heq : (fun y ↦ Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • levyKernelClifford α n y τ) =
      fun y ↦ algCLM (Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • levyKernel α n y τ) := by
    ext y; simp [algCLM, levyKernelClifford_apply, Algebra.algebraMap_eq_smul_one, smul_smul]
  rw [heq, hcomp]
  have hpf := paperFourier_levyKernel_eq hα n hτ ξ
  rw [paperFourier_apply] at hpf
  change algCLM (∫ x, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • levyKernel α n x τ) = _
  rw [hpf]; rfl

private theorem integrable_paperFourier_levyKernel_im_skewTime {α : ℝ} (hα : 1 < α) (n : ℕ)
    {t θ : ℝ} (ht : 0 < t) (hθ : |θ| < 1) :
    Integrable (paperFourier (fun y : EuclideanSpace ℝ (Fin n) ↦
      algebraMap ℂ (ComplexClifford n)
        (((levyKernel α n y ((t : ℂ) *
          Complex.exp (Complex.I * Real.pi * θ / 2))).im : ℝ) : ℂ))) volume := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let τ₁ : ℂ := (t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)
  let τ₂ : ℂ := (t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)
  have hτ₁ : 0 < τ₁.re := re_skewTime_pos ht hθ
  have hτ₂ : 0 < τ₂.re := re_skewTime_neg_pos ht hθ
  let algCLM := (Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap
  have hF₁ : Integrable (paperFourier (fun y ↦ levyKernelClifford α n y τ₁)) volume := by
    rw [funext (paperFourier_levyKernelClifford_eq' hα n hτ₁)]
    exact algCLM.integrable_comp (integrable_levySymbol hα0 n hτ₁)
  have hF₂ : Integrable (paperFourier (fun y ↦ levyKernelClifford α n y τ₂)) volume := by
    rw [funext (paperFourier_levyKernelClifford_eq' hα n hτ₂)]
    exact algCLM.integrable_comp (integrable_levySymbol hα0 n hτ₂)
  have hdiff : paperFourier (fun y : EuclideanSpace ℝ (Fin n) ↦
        algebraMap ℂ (ComplexClifford n) (((levyKernel α n y τ₁).im : ℝ) : ℂ)) =
      fun ξ ↦ (2 * Complex.I)⁻¹ •
        (paperFourier (fun y ↦ levyKernelClifford α n y τ₁) ξ -
          paperFourier (fun y ↦ levyKernelClifford α n y τ₂) ξ) := by
    ext ξ
    have heq_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
        algebraMap ℂ (ComplexClifford n) (((levyKernel α n y τ₁).im : ℝ) : ℂ)) =
        fun y ↦ (2 * Complex.I)⁻¹ •
          (levyKernelClifford α n y τ₁ - levyKernelClifford α n y τ₂) := funext fun y ↦ by
      rw [levyKernelClifford_apply, levyKernelClifford_apply, ← map_sub,
        ← sub_levyKernel_skewTime_div_two_I, div_eq_inv_mul, map_mul]
      change (algebraMap ℂ (ComplexClifford n)) (2 * Complex.I)⁻¹ *
          (algebraMap ℂ (ComplexClifford n)) (levyKernel α n y τ₁ - levyKernel α n y τ₂) = _
      rw [← Algebra.smul_def]
    rw [heq_y, paperFourier_apply, paperFourier_apply, paperFourier_apply]
    have hexp_int : ∀ {τ : ℂ}, 0 < τ.re → Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • levyKernelClifford α n y τ) volume :=
      fun {τ} hτ ↦ by
        refine (integrable_levyKernelClifford hα n hτ).norm.mono' ?_
          (Eventually.of_forall fun y ↦ ?_)
        · exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_id.inner continuous_const)))).aestronglyMeasurable.smul
            (integrable_levyKernelClifford hα n hτ).aestronglyMeasurable)
        · rw [norm_smul, Complex.norm_exp,
            show (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
    rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) •
            ((2 * Complex.I)⁻¹ • (levyKernelClifford α n y τ₁ - levyKernelClifford α n y τ₂))) =
        fun y ↦ (2 * Complex.I)⁻¹ •
          (Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • levyKernelClifford α n y τ₁ -
            Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) •
              levyKernelClifford α n y τ₂) from
      funext fun y ↦ by rw [smul_comm, smul_sub],
      integral_smul, integral_sub (hexp_int hτ₁) (hexp_int hτ₂)]
  rw [hdiff]
  exact ((hF₁.sub hF₂).smul (2 * Complex.I)⁻¹)

/-- Singular-integral principal-value representation of $\Phi_\alpha(x, t; \theta)$ (Eq. 38),
valid for all $\alpha > 1$, $t > 0$, $|\theta| < 1$, and $x \in \mathbb{R}^n$:
$$\Phi_\alpha(x, t; \theta) = \mathrm{Re}\,K_{\alpha,n}(x, t e^{i\pi\theta/2}) +
i \frac{\Gamma((n+1)/2)}{\pi^{(n+1)/2}} \lim_{\varepsilon \to 0^+}
\int_{|y| > \varepsilon} \mathrm{Im}\,K_{\alpha,n}(x - y, t e^{i\pi\theta/2})
\frac{y}{|y|^{n+1}}\,dy.$$ -/
theorem spaceFracDiracKernel_eq_pv_singular_integral {α : ℝ} (hα : 1 < α) (n : ℕ) {t θ : ℝ}
    (ht : 0 < t) (hθ : |θ| < 1) (x : EuclideanSpace ℝ (Fin n)) :
    let τ₁ : ℂ := (t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)
    Tendsto
      (fun ε : ℝ ↦
        algebraMap ℂ (ComplexClifford n) (((levyKernel α n x τ₁).re : ℝ) : ℂ) +
          Complex.I • rieszHilbertTruncatedRight n
            (fun y ↦ algebraMap ℂ (ComplexClifford n) (((levyKernel α n y τ₁).im : ℝ) : ℂ)) ε x)
      (𝓝[>] 0)
      (𝓝 (spaceFracDiracKernel α n x t θ)) := by
  intro τ₁
  have hα0 : 0 < α := zero_lt_one.trans hα
  let τ₂ : ℂ := (t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)
  have hτ₁ : 0 < τ₁.re := re_skewTime_pos ht hθ
  have hτ₂ : 0 < τ₂.re := re_skewTime_neg_pos ht hθ
  let imK : EuclideanSpace ℝ (Fin n) → ComplexClifford n :=
    fun y ↦ algebraMap ℂ (ComplexClifford n) (((levyKernel α n y τ₁).im : ℝ) : ℂ)
  have him_lim : Tendsto (fun ε : ℝ ↦ rieszHilbertTruncatedRight n imK ε x) (𝓝[>] 0)
      (𝓝 (rieszHilbertFun n imK x)) := by
    have hcongr : (fun ε : ℝ ↦ rieszHilbertTruncatedRight n imK ε x) =
        fun ε : ℝ ↦ rieszHilbertTruncatedLeft n imK ε x := funext fun ε ↦
      rieszHilbertTruncatedRight_algebraMap n (fun y ↦ ((levyKernel α n y τ₁).im : ℝ)) ε x
    rw [hcongr]
    exact tendsto_rieszHilbertTruncatedLeft
      (contDiff_levyKernel_im_skewTime hα n ht hθ)
      (integrable_levyKernel_im_skewTime hα n ht hθ)
      (memLp_two_levyKernel_im_skewTime hα n ht hθ)
      (integrable_paperFourier_levyKernel_im_skewTime hα n ht hθ) x
  have halg_split : algebraMap ℂ (ComplexClifford n) (((levyKernel α n x τ₁).re : ℝ) : ℂ) +
      Complex.I • rieszHilbertFun n imK x = spaceFracDiracKernel α n x t θ := by
    let algCLM := (Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap
    have hF₁_eq := paperFourier_levyKernelClifford_eq' hα n hτ₁
    have hF₂_eq := paperFourier_levyKernelClifford_eq' hα n hτ₂
    have hH_split : rieszHilbertFun n imK x = (2 * Complex.I)⁻¹ •
        (rieszHilbertFun n (fun y ↦ levyKernelClifford α n y τ₁) x -
          rieszHilbertFun n (fun y ↦ levyKernelClifford α n y τ₂) x) := by
      have him_eq : imK = fun y ↦ (2 * Complex.I)⁻¹ •
          (levyKernelClifford α n y τ₁ - levyKernelClifford α n y τ₂) := funext fun y ↦ by
        dsimp [imK]
        rw [levyKernelClifford_apply, levyKernelClifford_apply, ← map_sub,
          ← sub_levyKernel_skewTime_div_two_I, div_eq_inv_mul, map_mul]
        change (algebraMap ℂ (ComplexClifford n)) (2 * Complex.I)⁻¹ *
            (algebraMap ℂ (ComplexClifford n)) (levyKernel α n y τ₁ - levyKernel α n y τ₂) = _
        rw [← Algebra.smul_def]
      have hF_split : ∀ ξ : EuclideanSpace ℝ (Fin n),
          rieszHilbertSymbol n ξ * paperFourier imK ξ = (2 * Complex.I)⁻¹ •
            (rieszHilbertSymbol n ξ * paperFourier (fun y ↦ levyKernelClifford α n y τ₁) ξ -
              rieszHilbertSymbol n ξ * paperFourier (fun y ↦ levyKernelClifford α n y τ₂) ξ) := by
        intro ξ
        have hF_im : paperFourier imK ξ = (2 * Complex.I)⁻¹ •
            (paperFourier (fun y ↦ levyKernelClifford α n y τ₁) ξ -
              paperFourier (fun y ↦ levyKernelClifford α n y τ₂) ξ) := by
          rw [him_eq, paperFourier_apply, paperFourier_apply, paperFourier_apply]
          have hexp_int : ∀ {τ : ℂ}, 0 < τ.re → Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
              Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • levyKernelClifford α n y τ) volume :=
            fun {τ} hτ ↦ by
              refine (integrable_levyKernelClifford hα n hτ).norm.mono' ?_
                (Eventually.of_forall fun y ↦ ?_)
              · exact ((Complex.continuous_exp.comp (continuous_const.mul
                    (Complex.continuous_ofReal.comp
                      (continuous_id.inner continuous_const)))).aestronglyMeasurable.smul
                  (integrable_levyKernelClifford hα n hτ).aestronglyMeasurable)
              · rw [norm_smul, Complex.norm_exp,
                  show (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
          rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦
                Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • ((2 * Complex.I)⁻¹ •
                  (levyKernelClifford α n y τ₁ - levyKernelClifford α n y τ₂))) =
              fun y ↦ (2 * Complex.I)⁻¹ •
                (Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • levyKernelClifford α n y τ₁ -
                  Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • levyKernelClifford α n y τ₂) from
            funext fun y ↦ by rw [smul_comm, smul_sub],
            integral_smul, integral_sub (hexp_int hτ₁) (hexp_int hτ₂)]
        rw [hF_im, mul_smul_comm, mul_sub]
      have hint_sym : ∀ {τ : ℂ}, 0 < τ.re → Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (rieszHilbertSymbol n ξ *
            paperFourier (fun y ↦ levyKernelClifford α n y τ) ξ)) volume := fun {τ} hτ ↦ by
        rw [funext (paperFourier_levyKernelClifford_eq' hα n hτ)]
        refine (integrable_levySymbol hα0 n hτ).norm.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
        · exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_id)))).aestronglyMeasurable.smul
            ((measurable_rieszHilbertSymbol n).aestronglyMeasurable.mul
              (algCLM.continuous.comp
                (continuous_levySymbol hα0 n τ)).aestronglyMeasurable))
        · rw [norm_smul, Complex.norm_exp,
            show (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
          refine (norm_rieszHilbertSymbol_mul_le n ξ _).trans ?_
          rw [norm_algebraMap_complexClifford]
      rw [rieszHilbertFun_apply, rieszHilbertFun_apply, rieszHilbertFun_apply,
        paperFourierInv_apply, paperFourierInv_apply, paperFourierInv_apply,
        show (fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
            (rieszHilbertSymbol n ξ * paperFourier imK ξ)) =
          fun ξ ↦ (2 * Complex.I)⁻¹ • (Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
              (rieszHilbertSymbol n ξ * paperFourier (fun y ↦ levyKernelClifford α n y τ₁) ξ) -
            Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
              (rieszHilbertSymbol n ξ * paperFourier (fun y ↦ levyKernelClifford α n y τ₂) ξ)) from
          funext fun ξ ↦ by rw [hF_split ξ, smul_comm, smul_sub],
        integral_smul, integral_sub (hint_sym hτ₁) (hint_sym hτ₂), smul_comm, smul_sub]
    rw [spaceFracDiracKernel_eq_rieszHilbert_levyKernel_of_one_lt hα n hθ ht x, hH_split,
      smul_smul]
    have hre_eq : algebraMap ℂ (ComplexClifford n) (((levyKernel α n x τ₁).re : ℝ) : ℂ) =
        (2⁻¹ : ℂ) • (levyKernelClifford α n x τ₁ + levyKernelClifford α n x τ₂) := by
      rw [levyKernelClifford_apply, levyKernelClifford_apply, ← map_add,
        ← add_levyKernel_skewTime_div_two, div_eq_inv_mul, map_mul]
      change (algebraMap ℂ (ComplexClifford n)) (2⁻¹ : ℂ) *
          (algebraMap ℂ (ComplexClifford n)) (levyKernel α n x τ₁ + levyKernel α n x τ₂) = _
      rw [← Algebra.smul_def]
    have hc_eq : Complex.I * (2 * Complex.I)⁻¹ = (2⁻¹ : ℂ) := by
      field_simp [Complex.I_ne_zero]
    have hneg_exp : -Complex.I * (Real.pi : ℂ) * (θ : ℂ) / 2 =
        -(Complex.I * (Real.pi : ℂ) * (θ : ℂ) / 2) := by ring
    rw [hre_eq, hc_eq]
    dsimp only [τ₁, τ₂]
    simp only [hneg_exp, smul_add, smul_sub]
    abel
  rw [← halg_split]
  exact tendsto_const_nhds.add (him_lim.const_smul Complex.I)

end Papers.arxiv_2104_01500
