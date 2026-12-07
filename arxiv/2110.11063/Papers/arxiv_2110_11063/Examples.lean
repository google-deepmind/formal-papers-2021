module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Covi, "Uniqueness for the
   Fractional Calderón Problem with Quasilocal Perturbations", arXiv:2110.11063v1 (submitted
   2021-10-21), https://arxiv.org/abs/2110.11063 (subsequently published in SIAM J. Math. Anal.,
   DOI: https://doi.org/10.1137/22m1478641). Original preprint copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11063.Quasilocal
public import Papers.arxiv_2110_11063.LogStability
public import TauCeti.Analysis.Pseudodifferential.Symbol.Basic
public import TauCeti.Analysis.Pseudodifferential.Quantization

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier

/-!
# Section 7 Examples and Compiling Counterexamples for Errata 2 and 3

Formalization of Section 7 (Examples 1--4) and compiling counterexamples plus sharp repaired
statements for Errata 2 and 3 of Giovanni Covi, *Uniqueness for the Fractional Calderón Problem
with Quasilocal Perturbations* (`arXiv:2110.11063v1`), proved under standard Lean axioms.

## Main declarations

* **Hilbert--Schmidt operators**: `hilbertSchmidtOp`, `norm_hilbertSchmidtOp_le`,
  `norm_restrictToDomainLp_exterior_hilbertSchmidtOp_le`, `realGaussianSchwartz`.
* **Example 1**: `example1Op`, `l2Propagation_example1Op`,
  `propagation_l2OpToHsNegCLM_example1Op`, `example1_exists_operator`.
* **Example 2 & Erratum 2**: `erratum2Decay`, `erratum2_counterexample_local_of_vanishing_at_zero`,
  `erratum2_counterexample_l2_local_of_vanishing_at_zero`,
  `exists_quasilocal_not_finitePropagation_of_locally_bounded_below`,
  `exists_quasilocal_not_finitePropagation_iff`, `exists_l2Quasilocal_not_finitePropagation_iff`,
  `exists_quasilocal_not_local_iff`.
* **Example 3**: `example3Decay`, `satisfiesDecayCondition_example3Decay`,
  `example3_exists_perturbation`, `example3_exists_perturbation_two_sets`.
* **Example 4 & Erratum 3**: `convOp`, `hasL2PropagationBound_convOp`, `convSymbol`,
  `quantizeSchwartzValue_convSymbol_eq_conv`, `varConvOp`, `varConvSymbol`,
  `quantizeSchwartzValue_varConvSymbol_eq`, `example4_repaired_tail_integral`,
  `repairedVarConvDecay`, `isL2Quasilocal_varConvOp`, `literalVarConvDecay`,
  `erratum3_counterexample_tail_identity`, `erratum3_counterexample_unsquared_decay`.

## Source correspondence

`MAIN.tex` (`arXiv:2110.11063v1`, Section 7):
Example 1 (lines 660--666), Example 2 (lines 668--686), Example 3 (lines 688--689), and Example 4
(lines 691--717).

## Formalization notes

* **Erratum 2 (Example 2, lines 668--686)**: `erratum2Decay r = r / (1 + r ^ 2)` is positive on
  `(0, ∞)` and tends to `0`, yet every `erratum2Decay`-quasilocal operator is local; a
  non-finite-propagation `μ`-quasilocal operator exists iff `μ` is locally bounded below on every
  `(0, R]`.
* **Erratum 3 (Example 4, lines 714--716)**: the tail integral of `k₁(x) k₂(x - y)` equals
  `‖k₁‖_{L²}² ‖k₂‖_{L²(B_rᶜ)}²` (decay `repairedVarConvDecay`); the literal unsquared identity and
  `literalVarConvDecay` fail for large multiples of a Gaussian.
-/

public section
noncomputable section
namespace Papers.arxiv_2110_11063

open Filter FourierTransform FractionalSobolev MeasureTheory Metric PaperLib
  PaperLib.FractionalSobolev PaperLib.RealFracSobolev Set TauCeti TauCeti.RealFracSobolev
  TopologicalSpace
open scoped ContDiff Convolution ENNReal FourierTransform InnerProductSpace NNReal Real
  SchwartzMap Topology

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Part 0: Hilbert--Schmidt Integral Operators on `L²(E)` -/

private theorem norm_restrictToDomainLp_sq_eq' (U : Set E) (f : Lp ℝ 2 (volume : Measure E)) :
    ‖restrictToDomainLp U f‖ ^ 2 = ∫ x in U, (f x) ^ 2 ∂volume := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictToDomainLp U f] with x hx
  change inner ℝ ((restrictToDomainLp U f) x) ((restrictToDomainLp U f) x) = (f x) ^ 2
  rw [RCLike.inner_apply, conj_trivial, hx, sq]
private theorem norm_lp_sq_eq (f : Lp ℝ 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ x : E, (f x) ^ 2 ∂volume := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change inner ℝ (f x) (f x) = (f x) ^ 2; rw [RCLike.inner_apply, conj_trivial, sq]
private theorem ae_memLp_kernel_slice {K : E × E → ℝ}
    (hK : MemLp K 2 ((volume : Measure E).prod (volume : Measure E))) :
    ∀ᵐ x ∂(volume : Measure E), MemLp (fun y ↦ K (x, y)) 2 volume := by
  filter_upwards [hK.aestronglyMeasurable.prodMk_left, hK.integrable_sq.prod_right_ae] with _ hm hi
  exact (memLp_two_iff_integrable_sq hm).mpr hi
private theorem ae_integrable_kernel_mul {K : E × E → ℝ}
    (hK : MemLp K 2 ((volume : Measure E).prod (volume : Measure E)))
    (u : Lp ℝ 2 (volume : Measure E)) :
    ∀ᵐ x ∂(volume : Measure E), Integrable (fun y ↦ K (x, y) * u y) volume :=
  (ae_memLp_kernel_slice hK).mono fun _ hKx ↦ hKx.integrable_mul (Lp.memLp u)
private theorem ae_sq_integral_kernel_mul_le {K : E × E → ℝ}
    (hK : MemLp K 2 ((volume : Measure E).prod (volume : Measure E)))
    (u : Lp ℝ 2 (volume : Measure E)) :
    ∀ᵐ x ∂(volume : Measure E),
      (∫ y : E, K (x, y) * u y ∂volume) ^ 2 ≤
        ‖u‖ ^ 2 * ∫ y in l2Support u, (K (x, y)) ^ 2 ∂volume := by
  set S : Set E := l2Support u
  have hu_out : ∀ᵐ y ∂(volume : Measure E), y ∉ S → u y = 0 :=
    (l2Support_subset_iff_ae_eq_zero_compl (isClosed_l2Support u) u).mp Subset.rfl
  filter_upwards [ae_memLp_kernel_slice hK, ae_integrable_kernel_mul hK u] with x hKx hint
  have hres : (∫ y : E, K (x, y) * u y ∂volume) = ∫ y in S, K (x, y) * u y ∂volume := by
    rw [← integral_add_compl (isClosed_l2Support u).measurableSet hint,
      setIntegral_eq_zero_of_ae_eq_zero (t := Sᶜ) (hu_out.mono fun _ hy h ↦ by simp [hy h]),
      add_zero]
  set f := (hKx.restrict S).toLp (fun y ↦ K (x, y)); set uS := restrictToDomainLp S u
  have hinner : ⟪f, uS⟫_ℝ = ∫ y in S, K (x, y) * u y ∂volume := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hKx.restrict S).coeFn_toLp, coeFn_restrictToDomainLp S u] with y h1 h2
    change inner ℝ (f y) (uS y) = K (x, y) * u y
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  have hf_sq : ‖f‖ ^ 2 = ∫ y in S, (K (x, y)) ^ 2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hKx.restrict S).coeFn_toLp] with y hy
    change inner ℝ (f y) (f y) = (K (x, y)) ^ 2; rw [RCLike.inner_apply, conj_trivial, hy, sq]
  calc (∫ y : E, K (x, y) * u y ∂volume) ^ 2 = |⟪f, uS⟫_ℝ| ^ 2 := by rw [hres, ← hinner, sq_abs]
    _ ≤ (‖f‖ * ‖uS‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm f uS) 2
    _ = ‖uS‖ ^ 2 * ‖f‖ ^ 2 := by ring
    _ ≤ ‖u‖ ^ 2 * ∫ y in S, (K (x, y)) ^ 2 ∂volume := by
        rw [hf_sq]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_restrictToDomainLp_le S u) 2)
          (integral_nonneg fun _ ↦ sq_nonneg _)
private theorem memLp_integral_kernel_mul {K : E × E → ℝ}
    (hK : MemLp K 2 ((volume : Measure E).prod (volume : Measure E)))
    (u : Lp ℝ 2 (volume : Measure E)) :
    MemLp (fun x : E ↦ ∫ y : E, K (x, y) * u y ∂volume) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : E ↦ ∫ y : E, K (x, y) * u y ∂volume) volume :=
    (hK.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u).comp_snd).integral_prod_right'
  refine (memLp_two_iff_integrable_sq hm).mpr
    (((hK.integrable_sq.integral_prod_left).const_mul (‖u‖ ^ 2)).mono' (hm.pow 2) ?_)
  filter_upwards [ae_sq_integral_kernel_mul_le hK u, ae_memLp_kernel_slice hK] with _ hx hKx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hx.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hKx.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)) (sq_nonneg _))
/-- The **Hilbert--Schmidt integral operator** on `L²(E)` associated to `K ∈ L²(E × E)`, acting
a.e. by `(hilbertSchmidtOp hK u) x = ∫ y, K (x, y) * u y ∂volume`. -/
def hilbertSchmidtOp {K : E × E → ℝ}
    (hK : MemLp K 2 ((volume : Measure E).prod (volume : Measure E))) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_integral_kernel_mul hK u).toLp _
      map_add' := fun u v ↦ Lp.ext (by
        filter_upwards [(memLp_integral_kernel_mul hK (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_integral_kernel_mul hK u).toLp _)
            ((memLp_integral_kernel_mul hK v).toLp _),
          (memLp_integral_kernel_mul hK u).coeFn_toLp, (memLp_integral_kernel_mul hK v).coeFn_toLp,
          ae_integrable_kernel_mul hK u, ae_integrable_kernel_mul hK v] with x h1 h2 h3 h4 hu hv
        rw [h1, h2, Pi.add_apply, h3, h4, ← integral_add hu hv]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with y hy; rw [hy, Pi.add_apply, mul_add])
      map_smul' := fun c u ↦ Lp.ext (by
        filter_upwards [(memLp_integral_kernel_mul hK (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_integral_kernel_mul hK u).toLp _),
          (memLp_integral_kernel_mul hK u).coeFn_toLp] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with y hy; rw [hy, Pi.smul_apply, smul_eq_mul]; ring) }
    ((∫ p : E × E, (K p) ^ 2 ∂((volume : Measure E).prod (volume : Measure E))) ^ (1 / 2 : ℝ))
    (fun u ↦ by
      set I : ℝ := ∫ p : E × E, (K p) ^ 2 ∂((volume : Measure E).prod (volume : Measure E))
      have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.rpow_nonneg hI_nn _) (norm_nonneg u))
      rw [norm_lp_sq_eq, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hI_nn,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, mul_comm I,
        integral_congr_ae (g := fun x ↦ (∫ y : E, K (x, y) * u y ∂volume) ^ 2)
          ((memLp_integral_kernel_mul hK u).coeFn_toLp.mono fun x hx ↦ by
            change ((memLp_integral_kernel_mul hK u).toLp _) x ^ 2 = _; rw [hx])]
      rw [show I = ∫ x : E, ∫ y : E, (K (x, y)) ^ 2 ∂volume ∂volume from
        integral_prod _ hK.integrable_sq, ← integral_const_mul]
      refine integral_mono_ae (memLp_integral_kernel_mul hK u).integrable_sq
        (hK.integrable_sq.integral_prod_left.const_mul _) ?_
      filter_upwards [ae_sq_integral_kernel_mul_le hK u, ae_memLp_kernel_slice hK] with _ hx hKx
      exact hx.trans (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hKx.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)) (sq_nonneg _)))
/-- Almost-everywhere integral formula for `hilbertSchmidtOp`. -/
theorem hilbertSchmidtOp_ae {K : E × E → ℝ}
    (hK : MemLp K 2 ((volume : Measure E).prod (volume : Measure E)))
    (u : Lp ℝ 2 (volume : Measure E)) :
    ∀ᵐ x ∂(volume : Measure E), (hilbertSchmidtOp hK u) x = ∫ y : E, K (x, y) * u y ∂volume :=
  (memLp_integral_kernel_mul hK u).coeFn_toLp
/-- **Hilbert--Schmidt operator-norm bound**:
`‖hilbertSchmidtOp hK‖ ≤ (∫ p, (K p) ^ 2) ^ (1 / 2)`. -/
theorem norm_hilbertSchmidtOp_le {K : E × E → ℝ}
    (hK : MemLp K 2 ((volume : Measure E).prod (volume : Measure E))) :
    ‖hilbertSchmidtOp hK‖ ≤
      (∫ p : E × E, (K p) ^ 2 ∂((volume : Measure E).prod (volume : Measure E))) ^ (1 / 2 : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _) _
private theorem integrable_setIntegral_kernel_sq {K : E × E → ℝ}
    (hK : MemLp K 2 ((volume : Measure E).prod (volume : Measure E))) {S : Set E}
    (hS : MeasurableSet S) : Integrable (fun x : E ↦ ∫ y in S, (K (x, y)) ^ 2 ∂volume) volume := by
  refine (hK.integrable_sq.indicator (MeasurableSet.univ.prod hS)).integral_prod_left.congr
    (.of_forall fun _ ↦ ?_)
  dsimp only; rw [← integral_indicator hS]
  exact integral_congr_ae (.of_forall fun y ↦ by by_cases hy : y ∈ S <;> simp [hy])
/-- **Localized Hilbert--Schmidt estimate**:
`‖(hilbertSchmidtOp hK u)|_U‖² ≤ ‖u‖² * ∫_{x ∈ U} ∫_{y ∈ supp u} K(x, y)² dy dx`. -/
theorem norm_restrictToDomainLp_hilbertSchmidtOp_le {K : E × E → ℝ}
    (hK : MemLp K 2 ((volume : Measure E).prod (volume : Measure E)))
    (U : Set E) (u : Lp ℝ 2 (volume : Measure E)) :
    ‖restrictToDomainLp U (hilbertSchmidtOp hK u)‖ ^ 2 ≤
      ‖u‖ ^ 2 * ∫ x in U, ∫ y in l2Support u, (K (x, y)) ^ 2 ∂volume ∂volume := by
  rw [norm_restrictToDomainLp_sq_eq', ← integral_const_mul]
  refine integral_mono_ae (Lp.memLp (hilbertSchmidtOp hK u)).integrable_sq.integrableOn
    (((integrable_setIntegral_kernel_sq hK (isClosed_l2Support u).measurableSet).const_mul
      (‖u‖ ^ 2)).integrableOn) ?_
  filter_upwards [ae_restrict_of_ae (hilbertSchmidtOp_ae hK u),
    ae_restrict_of_ae (ae_sq_integral_kernel_mul_le hK u)] with _ h1 h2; rw [h1]; exact h2
/-- **Exterior-tail Hilbert--Schmidt estimate**:
`‖(hilbertSchmidtOp hK u)|_{N(supp u, r)_e}‖² ≤ ‖u‖² * ∫_x ∫_{y ∉ B_r(x)} K(x, y)² dy dx`. -/
theorem norm_restrictToDomainLp_exterior_hilbertSchmidtOp_le {K : E × E → ℝ}
    (hK : MemLp K 2 ((volume : Measure E).prod (volume : Measure E)))
    (u : Lp ℝ 2 (volume : Measure E)) (r : ℝ) :
    ‖restrictToDomainLp (exterior (closedNeighborhood (l2Support u) r))
        (hilbertSchmidtOp hK u)‖ ^ 2 ≤
      ‖u‖ ^ 2 * ∫ x : E, ∫ y in (closedBall x r)ᶜ, (K (x, y)) ^ 2 ∂volume ∂volume := by
  have hint_far : Integrable (fun x : E ↦ ∫ y in (closedBall x r)ᶜ, (K (x, y)) ^ 2 ∂volume)
      volume := by
    refine (hK.integrable_sq.indicator (isOpen_lt (continuous_const (y := r))
      (continuous_fst.dist continuous_snd)).measurableSet).integral_prod_left.congr
      (.of_forall fun x ↦ ?_)
    dsimp only; rw [← integral_indicator isClosed_closedBall.isOpen_compl.measurableSet]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    have hiff : y ∈ (closedBall x r)ᶜ ↔ r < dist x y := by
      rw [mem_compl_iff, mem_closedBall, not_le, dist_comm]
    by_cases hy : r < dist x y
    · rw [indicator_of_mem (show (x, y) ∈ {p : E × E | r < dist p.1 p.2} from hy),
        indicator_of_mem (hiff.mpr hy)]
    · rw [indicator_of_notMem (show (x, y) ∉ {p : E × E | r < dist p.1 p.2} from hy),
        indicator_of_notMem (mt hiff.mp hy)]
  refine (norm_restrictToDomainLp_hilbertSchmidtOp_le hK _ u).trans
    (mul_le_mul_of_nonneg_left ((integral_mono_ae
      (integrable_setIntegral_kernel_sq hK (isClosed_l2Support u).measurableSet).integrableOn
      hint_far.integrableOn ?_).trans (setIntegral_le_integral hint_far
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))) (sq_nonneg _))
  filter_upwards [ae_restrict_mem isOpen_exterior.measurableSet,
    ae_restrict_of_ae (ae_memLp_kernel_slice hK)] with x hxU hKx
  refine setIntegral_mono_set hKx.integrable_sq.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun y hyS ↦ ?_)
  rw [mem_compl_iff, mem_closedBall, not_le, dist_comm]
  exact dist_gt_of_mem_exterior_closedNeighborhood hxU hyS

/-! #### Separable Translation Kernels, Gaussian, and Bump-Pairing Helpers -/

private theorem integrable_sq_separableKernel_sub_left {ψ₁ ψ₂ : E → ℝ}
    (h₁ : MemLp ψ₁ 2 volume) (h₂ : MemLp ψ₂ 2 volume) :
    Integrable (fun p : E × E ↦ (ψ₁ p.1 * ψ₂ (p.1 - p.2)) ^ 2)
      ((volume : Measure E).prod (volume : Measure E)) := by
  have hm : AEStronglyMeasurable (fun p : E × E ↦ (ψ₁ p.1 * ψ₂ (p.1 - p.2)) ^ 2)
      ((volume : Measure E).prod (volume : Measure E)) :=
    ((h₁.aestronglyMeasurable.comp_fst).mul (h₂.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume))).pow 2
  refine (integrable_prod_iff hm).mpr ⟨.of_forall fun x ↦ by
    simpa only [mul_pow] using (h₂.integrable_sq.comp_sub_left x).const_mul ((ψ₁ x) ^ 2),
    (h₁.integrable_sq.mul_const (∫ z : E, (ψ₂ z) ^ 2 ∂volume)).congr (.of_forall fun x ↦ ?_)⟩
  simp_rw [show ∀ y : E, ‖(ψ₁ x * ψ₂ (x - y)) ^ 2‖ = (ψ₁ x) ^ 2 * (ψ₂ (x - y)) ^ 2 from fun y ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow],
    integral_const_mul, integral_sub_left_eq_self (fun z ↦ (ψ₂ z) ^ 2) volume x]
/-- `L²(E × E)` membership for `(x, y) ↦ ψ₁ x * ψ₂ (x - y)`. -/
theorem memLp_separableKernel_sub_left {ψ₁ ψ₂ : E → ℝ}
    (h₁ : MemLp ψ₁ 2 volume) (h₂ : MemLp ψ₂ 2 volume) :
    MemLp (fun p : E × E ↦ ψ₁ p.1 * ψ₂ (p.1 - p.2)) 2
      ((volume : Measure E).prod (volume : Measure E)) :=
  (memLp_two_iff_integrable_sq ((h₁.aestronglyMeasurable.comp_fst).mul
    (h₂.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume)))).mpr
    (integrable_sq_separableKernel_sub_left h₁ h₂)
/-- Product-integral factorization for `(x, y) ↦ (ψ₁ x * ψ₂ (x - y)) ^ 2`. -/
theorem integral_sq_separableKernel_sub_left {ψ₁ ψ₂ : E → ℝ}
    (h₁ : MemLp ψ₁ 2 volume) (h₂ : MemLp ψ₂ 2 volume) :
    ∫ p : E × E, (ψ₁ p.1 * ψ₂ (p.1 - p.2)) ^ 2 ∂((volume : Measure E).prod (volume : Measure E)) =
      (∫ x : E, (ψ₁ x) ^ 2 ∂volume) * ∫ z : E, (ψ₂ z) ^ 2 ∂volume := by
  rw [integral_prod _ (integrable_sq_separableKernel_sub_left h₁ h₂)]
  simp_rw [mul_pow, integral_const_mul, integral_sub_left_eq_self (fun z ↦ (ψ₂ z) ^ 2) volume]
  rw [integral_mul_const]
/-- Translation-invariance tail factorization for `(x, y) ↦ (ψ₁ x * ψ₂ (x - y)) ^ 2`. -/
theorem tail_integral_separableKernel_sub_left (ψ₁ ψ₂ : E → ℝ) (r : ℝ) :
    ∫ x : E, ∫ y in (closedBall x r)ᶜ, (ψ₁ x * ψ₂ (x - y)) ^ 2 ∂volume ∂volume =
      (∫ x : E, (ψ₁ x) ^ 2 ∂volume) * ∫ z in (closedBall (0 : E) r)ᶜ, (ψ₂ z) ^ 2 ∂volume := by
  simp_rw [show ∀ x : E, ∫ y in (closedBall x r)ᶜ, (ψ₁ x * ψ₂ (x - y)) ^ 2 ∂volume =
    (ψ₁ x) ^ 2 * ∫ z in (closedBall (0 : E) r)ᶜ, (ψ₂ z) ^ 2 ∂volume from fun x ↦ by
    simp_rw [mul_pow, integral_const_mul]; congr 1
    rw [← integral_indicator isClosed_closedBall.isOpen_compl.measurableSet,
      ← integral_indicator isClosed_closedBall.isOpen_compl.measurableSet,
      ← integral_sub_left_eq_self
        (fun z : E ↦ (closedBall (0 : E) r)ᶜ.indicator (fun w ↦ (ψ₂ w) ^ 2) z) volume x]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    have hiff : y ∈ (closedBall x r)ᶜ ↔ x - y ∈ (closedBall (0 : E) r)ᶜ := by
      simp [mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_cases hy : y ∈ (closedBall x r)ᶜ
    · rw [indicator_of_mem hy, indicator_of_mem (hiff.mp hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hiff.mpr hy)], integral_mul_const]
variable (E) in
/-- The real standard Gaussian `x ↦ Real.exp (-‖x‖ ^ 2)` as a Schwartz function `𝓢(E, ℝ)`. -/
def realGaussianSchwartz : 𝓢(E, ℝ) :=
  (SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by simp)).postcompCLM Complex.reCLM
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =] theorem realGaussianSchwartz_apply (x : E) :
    realGaussianSchwartz E x = Real.exp (-‖x‖ ^ 2) := by
  rw [realGaussianSchwartz, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply]
  change (Complex.exp (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2)).re = Real.exp (-‖x‖ ^ 2)
  rw [neg_one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.ofReal_re]
private theorem memLp_exp_neg_norm_sq : MemLp (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) 2 volume :=
  (funext realGaussianSchwartz_apply : (realGaussianSchwartz E : E → ℝ) = _) ▸
    (realGaussianSchwartz E).memLp 2 volume
private theorem integral_exp_neg_norm_sq_sq_pos :
    0 < ∫ x : E, (Real.exp (-‖x‖ ^ 2)) ^ 2 ∂volume := by
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
    memLp_exp_neg_norm_sq.integrable_sq).mpr ?_
  rw [show Function.support (fun x : E ↦ (Real.exp (-‖x‖ ^ 2)) ^ 2) = Set.univ from
    Set.ext fun _ ↦ by simp [ne_of_gt (Real.exp_pos _)]]
  exact lt_of_lt_of_le (measure_ball_pos volume (0 : E) zero_lt_one) (measure_mono (subset_univ _))
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_unit_vec [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem ball_subset_exterior_closedNeighborhood_of_norm {A : Set E} {x₀ : E}
    {r δ₁ δ₂ : ℝ} (hr : 0 ≤ r) (hA : A ⊆ closedBall (0 : E) δ₁) (hsep : δ₁ + δ₂ + r < ‖x₀‖) :
    ball x₀ δ₂ ⊆ exterior (closedNeighborhood A r) := by
  refine subset_exterior_closedNeighborhood_of_isOpen_of_forall_dist_gt hr isOpen_ball
    fun z hz x hx ↦ ?_
  have hz_le : ‖z‖ ≤ δ₁ := by simpa [mem_closedBall, dist_zero_right] using hA hz
  have hx_lt : ‖x - x₀‖ < δ₂ := by simpa [mem_ball, dist_eq_norm] using hx
  have h1 : x₀ = (x₀ - x) + (x - z) + z := by abel
  have h2 : ‖x₀‖ ≤ ‖(x₀ - x) + (x - z)‖ + ‖z‖ := by
    simpa only [← h1] using norm_add_le ((x₀ - x) + (x - z)) z
  have htri : ‖x₀‖ ≤ ‖x₀ - x‖ + ‖x - z‖ + ‖z‖ := by linarith [norm_add_le (x₀ - x) (x - z)]
  rw [dist_eq_norm, norm_sub_rev z x]; rw [norm_sub_rev x₀ x] at htri; linarith
private theorem hilbertSchmidt_bump_pairing_pos {s : ℝ} {K : E × E → ℝ}
    (hK : MemLp K 2 ((volume : Measure E).prod (volume : Measure E)))
    (hK_nn : ∀ x y, 0 ≤ K (x, y)) {x₀ : E} (φ : ContDiffBump (0 : E)) (ψ : ContDiffBump x₀)
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x ∈ closedBall x₀ ψ.rIn, ∀ y ∈ closedBall (0 : E) φ.rIn, c ≤ K (x, y)) :
    0 < l2OpToHsNegCLM E s (hilbertSchmidtOp hK) (ofCompactSupport φ.contDiff φ.hasCompactSupport)
      (ofCompactSupport ψ.contDiff ψ.hasCompactSupport) := by
  let u : RealFracSobolev E s := ofCompactSupport φ.contDiff φ.hasCompactSupport
  let v : RealFracSobolev E s := ofCompactSupport ψ.contDiff ψ.hasCompactSupport
  have hinner_eq : ∀ᵐ x ∂(volume : Measure E),
      inner ℝ ((hilbertSchmidtOp hK u.toLp) x) (v.toLp x) =
        (∫ y : E, K (x, y) * φ y ∂volume) * ψ x := by
    filter_upwards [hilbertSchmidtOp_ae hK u.toLp,
      ofCompactSupport_toLp_ae (s := s) ψ.contDiff ψ.hasCompactSupport] with x hx1 hx2
    rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]; congr 1
    exact integral_congr_ae ((ofCompactSupport_toLp_ae (s := s) φ.contDiff
      φ.hasCompactSupport).mono fun _ hy ↦ by dsimp only; rw [hy])
  have hint_outer : Integrable (fun x : E ↦ (∫ y : E, K (x, y) * φ y ∂volume) * ψ x) volume :=
    (L2.integrable_inner (𝕜 := ℝ) (hilbertSchmidtOp hK u.toLp) v.toLp).congr hinner_eq
  have hint_y_ae : ∀ᵐ x ∂(volume : Measure E), Integrable (fun y : E ↦ K (x, y) * φ y) volume :=
    (ae_integrable_kernel_mul hK u.toLp).mono fun _ hx ↦
      hx.congr ((ofCompactSupport_toLp_ae (s := s) φ.contDiff φ.hasCompactSupport).mono
        fun _ hy ↦ by dsimp only; rw [hy])
  set c_low : ℝ := c * (volume (closedBall (0 : E) φ.rIn)).toReal
  have hvol : ∀ (p : E) {r : ℝ}, 0 < r → 0 < (volume (closedBall p r)).toReal := fun p r hr ↦
    ENNReal.toReal_pos (lt_of_lt_of_le (measure_ball_pos volume p hr)
      (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  have hset_ge : c_low * (volume (closedBall x₀ ψ.rIn)).toReal ≤
      ∫ x in closedBall x₀ ψ.rIn, (∫ y : E, K (x, y) * φ y ∂volume) * ψ x ∂volume := by
    rw [← show ∫ _x in closedBall x₀ ψ.rIn, c_low ∂volume =
      c_low * (volume (closedBall x₀ ψ.rIn)).toReal by
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl]
    refine integral_mono_ae (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      hint_outer.integrableOn ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet,
      ae_restrict_of_ae hint_y_ae] with x hx hint_y
    rw [ψ.one_of_mem_closedBall hx, mul_one]
    refine le_trans ?_ (setIntegral_le_integral (s := closedBall (0 : E) φ.rIn) hint_y
      (.of_forall fun y ↦ mul_nonneg (hK_nn x y) φ.nonneg))
    rw [← show ∫ _y in closedBall (0 : E) φ.rIn, c ∂volume = c_low by
      rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      hint_y.integrableOn isClosed_closedBall.measurableSet fun y hy ↦ by
        rw [φ.one_of_mem_closedBall hy, mul_one]; exact hlow x hx y hy
  rw [l2OpToHsNegCLM_apply_apply, L2.inner_def, integral_congr_ae hinner_eq]
  exact lt_of_lt_of_le (mul_pos (mul_pos hc (hvol 0 φ.rIn_pos)) (hvol x₀ ψ.rIn_pos))
    (hset_ge.trans (setIntegral_le_integral hint_outer (.of_forall fun x ↦
      mul_nonneg (integral_nonneg fun y ↦ mul_nonneg (hK_nn x y) φ.nonneg) ψ.nonneg)))

/-! ### Part 1: Example 1 (Finite-Propagation Operators of Prescribed Propagation `R`) -/

/-- Nonnegative `L²(E × E)` kernel `K_R(x, y) = exp (-‖x‖²) · 1_{‖x - y‖ ≤ R}` of exact
propagation `R`. -/
def example1Kernel (R : ℝ) (p : E × E) : ℝ :=
  Real.exp (-‖p.1‖ ^ 2) * (closedBall (0 : E) R).indicator (fun _ ↦ (1 : ℝ)) (p.1 - p.2)
/-- `example1Kernel R` belongs to `L²(E × E)` for every `R : ℝ`. -/
theorem memLp_example1Kernel (R : ℝ) :
    MemLp (example1Kernel (E := E) R) 2 ((volume : Measure E).prod (volume : Measure E)) :=
  memLp_separableKernel_sub_left memLp_exp_neg_norm_sq <|
    (memLp_two_iff_integrable_sq
      (aestronglyMeasurable_const.indicator isClosed_closedBall.measurableSet)).mpr <| by
      rw [show (fun z : E ↦ ((closedBall (0 : E) R).indicator (fun _ ↦ (1 : ℝ)) z) ^ 2) =
        (closedBall (0 : E) R).indicator (fun _ ↦ (1 : ℝ)) from funext fun z ↦ by
          by_cases hz : z ∈ closedBall (0 : E) R <;> simp [hz],
        integrable_indicator_iff isClosed_closedBall.measurableSet]
      exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
variable (E) in
/-- Concrete Hilbert--Schmidt operator `Ψ_R : L²(E) →L[ℝ] L²(E)` with kernel `example1Kernel R`. -/
def example1Op (R : ℝ) : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  hilbertSchmidtOp (memLp_example1Kernel (E := E) R)
/-- `example1Op E R` has `L²` propagation bound `R` for every `R ≥ 0`. -/
theorem hasL2PropagationBound_example1Op {R : ℝ} (hR : 0 ≤ R) :
    HasL2PropagationBound (example1Op E R) R := by
  rw [hasL2PropagationBound_iff]; refine ⟨hR, fun u ↦ ?_⟩
  rw [l2Support_subset_iff_ae_eq_zero_compl isClosed_closedNeighborhood]
  change ∀ᵐ x ∂volume, x ∈ (closedNeighborhood (l2Support u) R)ᶜ → (example1Op E R u) x = 0
  rw [← restrictToDomainLp_eq_zero_iff_ae isClosed_closedNeighborhood.isOpen_compl.measurableSet,
    ← exterior_closedNeighborhood_eq_compl]
  have hb := norm_restrictToDomainLp_exterior_hilbertSchmidtOp_le (memLp_example1Kernel R) u R
  have htail : ∫ x : E, ∫ y in (closedBall x R)ᶜ, (example1Kernel R (x, y)) ^ 2 ∂volume ∂volume =
      0 := by
    change ∫ x : E, ∫ y in (closedBall x R)ᶜ,
      (Real.exp (-‖x‖ ^ 2) * (closedBall (0 : E) R).indicator (fun _ ↦ (1 : ℝ)) (x - y)) ^ 2
        ∂volume ∂volume = 0
    rw [tail_integral_separableKernel_sub_left, setIntegral_eq_zero_of_ae_eq_zero
      (.of_forall fun _ hz ↦ by rw [indicator_of_notMem hz, zero_pow two_ne_zero]), mul_zero]
  rw [htail, mul_zero] at hb
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _)))
private theorem smul_example1Op_props [Nontrivial E] {s t R : ℝ}
    (hs : 0 ≤ s) (ht : 0 < t) (hR : 0 < R) :
    HasL2PropagationBound (t • example1Op E R) R ∧ l2Propagation (t • example1Op E R) = R ∧
      propagation hs (l2OpToHsNegCLM E s (t • example1Op E R)) = R ∧
      ¬ IsLocalOp hs (l2OpToHsNegCLM E s (t • example1Op E R)) := by
  have hlb : ∀ {s' r : ℝ} (hs' : 0 ≤ s'),
      HasPropagationBound hs' (l2OpToHsNegCLM E s' (t • example1Op E R)) r → R ≤ r :=
    fun {s' r} hs' hb ↦ by
      by_contra hlt; push Not at hlt
      have hb' := (hasPropagationBound_iff hs' _ r).mp hb
      set δ : ℝ := (R - r) / 4; have hδ : 0 < δ := by dsimp only [δ]; linarith
      obtain ⟨e, he⟩ := exists_unit_vec (E := E)
      set x₀ : E := (R - δ) • e
      have hx₀ : ‖x₀‖ = R - δ := by
        rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by dsimp only [δ]; linarith)]
      let φ : ContDiffBump (0 : E) :=
        { rIn := δ / 2, rOut := δ, rIn_pos := half_pos hδ, rIn_lt_rOut := by linarith }
      let ψ : ContDiffBump x₀ :=
        { rIn := δ / 6, rOut := δ / 3, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
      have hzero : l2OpToHsNegCLM E s' (t • example1Op E R)
          (ofCompactSupport φ.contDiff φ.hasCompactSupport)
          (ofCompactSupport ψ.contDiff ψ.hasCompactSupport) = 0 :=
        pairing_eq_zero_of_hasPropagationBound hb (U := ball (0 : E) (5 * δ / 4))
          (V := ball x₀ (δ / 2))
          (ofCompactSupport_mem_tildeSubmodule φ.contDiff φ.hasCompactSupport
            (by rw [φ.tsupport_eq]; exact closedBall_subset_ball (by dsimp only [φ]; linarith)))
          (ofCompactSupport_mem_tildeSubmodule ψ.contDiff ψ.hasCompactSupport
            (by rw [ψ.tsupport_eq]; exact closedBall_subset_ball (by dsimp only [ψ]; linarith)))
          (ball_subset_exterior_closedNeighborhood_of_norm hb'.1 ball_subset_closedBall
            (by rw [hx₀]; dsimp only [δ]; linarith))
      have hpos := hilbertSchmidt_bump_pairing_pos (s := s') (memLp_example1Kernel (E := E) R)
        (fun x y ↦ mul_nonneg (Real.exp_pos _).le (by
          by_cases h : x - y ∈ closedBall (0 : E) R <;> simp [h]))
        φ ψ (Real.exp_pos (-R ^ 2)) fun x hx y hy ↦ by
          have hx_d : ‖x - x₀‖ ≤ δ / 6 := by simpa [ψ, mem_closedBall, dist_eq_norm] using hx
          have hy_le : ‖y‖ ≤ δ / 2 := by simpa [φ, mem_closedBall, dist_zero_right] using hy
          have hx_le : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
            simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
          have hxy : x - y ∈ closedBall (0 : E) R := by
            rw [mem_closedBall, dist_zero_right]; linarith [norm_sub_le x y]
          simp only [example1Kernel, indicator_of_mem hxy, mul_one]
          exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])
      rw [example1Op, map_smul, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul] at hzero
      linarith [mul_pos ht hpos]
  have h1 := (hasL2PropagationBound_iff _ R).mp (hasL2PropagationBound_example1Op (E := E) hR.le)
  have hbd : HasL2PropagationBound (t • example1Op E R) R := (hasL2PropagationBound_iff _ R).mpr
    ⟨h1.1, fun u ↦ (l2Support_smul_subset t _).trans (h1.2 u)⟩
  have hbd_hs := hasPropagationBound_l2OpToHsNegCLM hs hbd
  have hprop_hs : propagation hs (l2OpToHsNegCLM E s (t • example1Op E R)) = R :=
    le_antisymm (propagation_le_of_hasPropagationBound hbd_hs)
      (hlb hs (hasPropagationBound_propagation ((hasFinitePropagation_iff hs _).mpr ⟨R, hbd_hs⟩)))
  refine ⟨hbd, le_antisymm (l2Propagation_le_of_hasL2PropagationBound hbd)
    (hlb (le_refl 0) (hasPropagationBound_l2OpToHsNegCLM (le_refl 0)
      (hasL2PropagationBound_l2Propagation ((hasL2FinitePropagation_iff _).mpr ⟨R, hbd⟩)))),
    hprop_hs, fun hloc ↦ by
      have h0 := propagation_eq_zero_of_isLocalOp hloc; rw [hprop_hs] at h0; linarith⟩
/-- Exact `L²` propagation of `example1Op E R` for `R > 0`. -/
theorem l2Propagation_example1Op [Nontrivial E] {R : ℝ} (hR : 0 < R) :
    l2Propagation (example1Op E R) = R := by
  simpa only [one_smul] using (smul_example1Op_props (E := E) (le_refl 0) zero_lt_one hR).2.1
/-- Exact `B(H^s, H^{-s})` propagation of `l2OpToHsNegCLM E s (example1Op E R)`. -/
theorem propagation_l2OpToHsNegCLM_example1Op [Nontrivial E] {s R : ℝ} (hs : 0 ≤ s) (hR : 0 < R) :
    propagation hs (l2OpToHsNegCLM E s (example1Op E R)) = R := by
  simpa only [one_smul] using (smul_example1Op_props (E := E) hs zero_lt_one hR).2.2.1
/-- **Example 1**: for `[Nontrivial E]`, `0 ≤ s`, `M > 0`, `R > 0`, there exists a nonlocal
bounded `Ψ : L²(E) →L[ℝ] L²(E)` with `‖Ψ‖ ≤ M` and exact propagation `R` in `L²` and
`B(H^s, H^{-s})`. -/
theorem example1_exists_operator [Nontrivial E] {s M R : ℝ}
    (hs : 0 ≤ s) (hM : 0 < M) (hR : 0 < R) :
    ∃ Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E),
      ‖Ψ‖ ≤ M ∧ HasL2PropagationBound Ψ R ∧ l2Propagation Ψ = R ∧
      propagation hs (l2OpToHsNegCLM E s Ψ) = R ∧ ¬ IsLocalOp hs (l2OpToHsNegCLM E s Ψ) := by
  set t : ℝ := M / (‖example1Op E R‖ + 1)
  have ht : 0 < t := div_pos hM (by linarith [norm_nonneg (example1Op E R)])
  obtain ⟨h1, h2, h3, h4⟩ := smul_example1Op_props (E := E) hs ht hR
  refine ⟨t • example1Op E R, ?_, h1, h2, h3, h4⟩
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  exact (mul_le_mul_of_nonneg_left (by linarith) ht.le).trans_eq
    (div_mul_cancel₀ M (by linarith [norm_nonneg (example1Op E R)]))

/-! ### Part 2: Example 2 and Erratum 2 (Counterexample + Sharp Characterization) -/

/-- Counterexample decay `μ(r) = r / (1 + r ^ 2)` for Erratum 2: positive on `(0, ∞)`, vanishing
at `∞` and `0⁺`. -/
def erratum2Decay (r : ℝ) : ℝ := r / (1 + r ^ 2)
theorem erratum2Decay_pos {r : ℝ} (hr : 0 < r) : 0 < erratum2Decay r := div_pos hr (by positivity)
theorem tendsto_erratum2Decay_atTop : Tendsto erratum2Decay atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun r : ℝ ↦ r⁻¹)
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ (erratum2Decay_pos hr).le)
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_) tendsto_inv_atTop_zero
  rw [erratum2Decay, div_le_iff₀ (by positivity),
    show r⁻¹ * (1 + r ^ 2) = r⁻¹ + r by
      rw [mul_add, mul_one, sq, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]]
  linarith [inv_pos.mpr hr]
/-- If `Ψ` is `μ`-quasilocal and `inf_{r ∈ (0, R₀]} μ(r) = 0` (`R₀ > 0`), then `Ψ` has
propagation bound `R₀`. -/
theorem hasPropagationBound_of_isQuasilocal_of_inf_zero {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {μ : ℝ → ℝ}
    (hΨ : IsQuasilocal hs Ψ μ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hinf : ∀ c > 0, ∃ r ∈ Set.Ioc 0 R₀, μ r < c) : HasPropagationBound hs Ψ R₀ := by
  have hΨ' := (isQuasilocal_iff hs Ψ μ).mp hΨ
  rw [hasPropagationBound_iff]; refine ⟨hR₀.le, fun u ↦ ?_⟩
  rw [negSupport_subset_iff_restrictNegCLM_compl_eq_zero hs isClosed_closedNeighborhood,
    ← exterior_closedNeighborhood_eq_compl]
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  have hc : 0 < ε / (‖u‖ + 1) := div_pos hε (by linarith [norm_nonneg u])
  obtain ⟨r, ⟨hr_pos, hr_le⟩, hμr⟩ := hinf _ hc
  exact ((norm_restrictNegCLM_mono (exterior_anti (closedNeighborhood_mono_radius _ hr_le))
    (Ψ u)).trans (hΨ'.2.2 u r hr_pos)).trans ((mul_le_mul hμr.le (by linarith) (norm_nonneg u)
      hc.le).trans_eq (div_mul_cancel₀ ε (by linarith [norm_nonneg u])))
/-- `L²` version of `hasPropagationBound_of_isQuasilocal_of_inf_zero`. -/
theorem hasL2PropagationBound_of_isL2Quasilocal_of_inf_zero
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {μ : ℝ → ℝ}
    (hΨ : IsL2Quasilocal Ψ μ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hinf : ∀ c > 0, ∃ r ∈ Set.Ioc 0 R₀, μ r < c) : HasL2PropagationBound Ψ R₀ := by
  have hΨ' := (isL2Quasilocal_iff Ψ μ).mp hΨ
  rw [hasL2PropagationBound_iff]; refine ⟨hR₀.le, fun u ↦ ?_⟩
  rw [l2Support_subset_iff_ae_eq_zero_compl isClosed_closedNeighborhood]
  change ∀ᵐ x ∂volume, x ∈ (closedNeighborhood (l2Support u) R₀)ᶜ → (Ψ u) x = 0
  rw [← restrictToDomainLp_eq_zero_iff_ae isClosed_closedNeighborhood.isOpen_compl.measurableSet,
    ← exterior_closedNeighborhood_eq_compl]
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  have hc : 0 < ε / (‖u‖ + 1) := div_pos hε (by linarith [norm_nonneg u])
  obtain ⟨r, ⟨hr_pos, hr_le⟩, hμr⟩ := hinf _ hc
  have hmono : ‖restrictToDomainLp (exterior (closedNeighborhood (l2Support u) R₀)) (Ψ u)‖ ≤
      ‖restrictToDomainLp (exterior (closedNeighborhood (l2Support u) r)) (Ψ u)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_restrictToDomainLp_sq_eq', norm_restrictToDomainLp_sq_eq']
    exact setIntegral_mono_set (Lp.memLp (Ψ u)).integrable_sq.integrableOn
      (.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (exterior_anti (closedNeighborhood_mono_radius _ hr_le)))
  exact (hmono.trans (hΨ'.2.2 u r hr_pos)).trans ((mul_le_mul hμr.le (by linarith) (norm_nonneg u)
    hc.le).trans_eq (div_mul_cancel₀ ε (by linarith [norm_nonneg u])))
private theorem erratum2Decay_inf_zero {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∀ c > 0, ∃ r ∈ Set.Ioc 0 R₀, erratum2Decay r < c := fun c hc ↦
  ⟨min R₀ (c / 2), ⟨lt_min hR₀ (half_pos hc), min_le_left _ _⟩,
    (div_le_div_of_nonneg_left (lt_min hR₀ (half_pos hc)).le zero_lt_one
      (by nlinarith [sq_nonneg (min R₀ (c / 2))])).trans_lt (by linarith [min_le_right R₀ (c / 2)])⟩
private theorem isLocalOp_of_forall_hasPropagationBound {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hall : ∀ R₀ > 0, HasPropagationBound hs Ψ R₀) :
    IsLocalOp hs Ψ ∧ HasFinitePropagation hs Ψ ∧ propagation hs Ψ = 0 := by
  have hfin : HasFinitePropagation hs Ψ :=
    (hasFinitePropagation_iff hs Ψ).mpr ⟨1, hall 1 zero_lt_one⟩
  have hp0 : propagation hs Ψ = 0 := le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]; exact propagation_le_of_hasPropagationBound (hall ε hε))
    (propagation_nonneg hs Ψ)
  have h0 := (hasPropagationBound_iff hs Ψ 0).mp (hp0 ▸ hasPropagationBound_propagation hfin)
  exact ⟨(isLocalOp_iff hs Ψ).mpr fun u ↦ by
    have h := h0.2 u; rwa [closedNeighborhood_zero, (isClosed_hsSupport hs u).closure_eq] at h,
    hfin, hp0⟩
/-- **Erratum 2 counterexample (`B(H^s, H^{-s})`)**: every `erratum2Decay`-quasilocal operator
`Ψ : H^s(E) →L[ℝ] H^{-s}(E)` (`s ≥ 0`) is local, hence has finite propagation `0`. -/
theorem erratum2_counterexample_local_of_vanishing_at_zero {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (hΨ : IsQuasilocal hs Ψ erratum2Decay) :
    IsLocalOp hs Ψ ∧ HasFinitePropagation hs Ψ ∧ propagation hs Ψ = 0 :=
  isLocalOp_of_forall_hasPropagationBound fun _ hR₀ ↦
    hasPropagationBound_of_isQuasilocal_of_inf_zero hΨ hR₀ (erratum2Decay_inf_zero hR₀)
/-- **Erratum 2 counterexample (`L²`)**: every `erratum2Decay`-quasilocal operator on `L²(E)` has
`L²` propagation bound `0` (hence finite `L²` propagation `0`). -/
theorem erratum2_counterexample_l2_local_of_vanishing_at_zero
    (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hΨ : IsL2Quasilocal Ψ erratum2Decay) :
    HasL2PropagationBound Ψ 0 ∧ HasL2FinitePropagation Ψ ∧ l2Propagation Ψ = 0 := by
  have hall : ∀ R₀ > 0, HasL2PropagationBound Ψ R₀ := fun _ hR₀ ↦
    hasL2PropagationBound_of_isL2Quasilocal_of_inf_zero hΨ hR₀ (erratum2Decay_inf_zero hR₀)
  have hfin : HasL2FinitePropagation Ψ := (hasL2FinitePropagation_iff Ψ).mpr ⟨1, hall 1 zero_lt_one⟩
  have hp0 : l2Propagation Ψ = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    rw [zero_add]; exact l2Propagation_le_of_hasL2PropagationBound (hall ε hε))
    (l2Propagation_nonneg Ψ)
  exact ⟨hp0 ▸ hasL2PropagationBound_l2Propagation hfin, hfin, hp0⟩

/-! #### Radial Step-Shell Construction for Sharp Repaired Example 2 -/

private def unitShell (k : ℕ) : Set E := {z : E | Nat.floor ‖z‖ = k}
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem measurableSet_unitShell (k : ℕ) : MeasurableSet (unitShell (E := E) k) := by
  rw [show unitShell (E := E) k = {z : E | (k : ℝ) ≤ ‖z‖} ∩ {z : E | ‖z‖ < (k : ℝ) + 1} by
    ext z; simp only [unitShell, Set.mem_ofPred_eq, mem_inter_iff,
      Nat.floor_eq_iff (norm_nonneg z)]]
  exact (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)
private theorem volume_unitShell_lt_top (k : ℕ) : (volume : Measure E) (unitShell k) < ⊤ :=
  lt_of_le_of_lt (measure_mono (t := closedBall (0 : E) ((k : ℝ) + 1)) fun z hz ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact ((Nat.floor_eq_iff (norm_nonneg z)).mp hz).2.le) measure_closedBall_lt_top
private theorem volume_unitShell_pos [Nontrivial E] (k : ℕ) :
    0 < (volume : Measure E) (unitShell (E := E) k) := by
  obtain ⟨e, he⟩ := exists_unit_vec (E := E)
  set c : E := ((k : ℝ) + 1 / 2) • e
  have hc : ‖c‖ = (k : ℝ) + 1 / 2 := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  refine lt_of_lt_of_le (measure_ball_pos volume c (by norm_num : (0 : ℝ) < 1 / 4))
    (measure_mono fun z hz ↦ ?_)
  have hzc : ‖z - c‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hz
  have h1 : ‖c‖ ≤ ‖c - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (c - z) z
  have h2 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa [sub_add_cancel] using norm_add_le (z - c) c
  rw [norm_sub_rev c z] at h1
  exact (Nat.floor_eq_iff (norm_nonneg z)).mpr ⟨by linarith, by linarith⟩
private def decSeq (M : ℝ) (γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => min M (γ 0)
  | k + 1 => min (decSeq M γ k / 2) (γ (k + 1))
private theorem decSeq_pos {M : ℝ} (hM : 0 < M) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) :
    ∀ k, 0 < decSeq M γ k
  | 0 => lt_min hM (hγ 0)
  | k + 1 => lt_min (half_pos (decSeq_pos hM hγ k)) (hγ (k + 1))
private theorem decSeq_le_div_two_pow {M : ℝ} (hM : 0 < M) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) :
    ∀ k, decSeq M γ k ≤ decSeq M γ 0 / (2 : ℝ) ^ k
  | 0 => by simp
  | k + 1 => (min_le_left _ _).trans <|
      (div_le_div_of_nonneg_right (decSeq_le_div_two_pow hM hγ k) zero_le_two).trans_eq
        (by rw [pow_succ, div_div])
private theorem tendsto_decSeq_zero {M : ℝ} (hM : 0 < M) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) :
    Tendsto (decSeq M γ) atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (decSeq_pos hM hγ k).le) (decSeq_le_div_two_pow hM hγ) ?_
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).const_mul (decSeq M γ 0)
  rw [mul_zero] at h2; exact h2.congr fun k ↦ by rw [one_div, inv_pow, ← div_eq_mul_inv]

/-- **Sharp Repaired Example 2**: for `[Nontrivial E]`, `0 ≤ s`, `M > 0`, and `μ → 0` locally
bounded below on every `(0, R]`, there exists a Hilbert--Schmidt operator `Ψ : L²(E) →L[ℝ] L²(E)`
with `‖Ψ‖ ≤ M` that is `μ`-quasilocal and lacks finite propagation in `L²` and `B(H^s, H^{-s})`. -/
theorem exists_quasilocal_not_finitePropagation_of_locally_bounded_below [Nontrivial E]
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M) {μ : ℝ → ℝ}
    (hμ_tendsto : Tendsto μ atTop (𝓝 0))
    (hμ_lb : ∀ R > 0, ∃ c > 0, ∀ r ∈ Set.Ioc 0 R, c ≤ μ r) :
    ∃ Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E),
      ‖Ψ‖ ≤ M ∧ IsL2Quasilocal Ψ μ ∧ IsQuasilocal hs (l2OpToHsNegCLM E s Ψ) μ ∧
      ¬ HasL2FinitePropagation Ψ ∧ ¬ HasFinitePropagation hs (l2OpToHsNegCLM E s Ψ) := by
  classical
  choose γ hγ_pos hγ_le using fun k : ℕ ↦ hμ_lb ((k : ℝ) + 1) (by positivity)
  set d := decSeq M γ; have hd_pos := decSeq_pos hM hγ_pos
  have hd_diff : ∀ k, 0 < (d k) ^ 2 - (d (k + 1)) ^ 2 := fun k ↦ by
    have : d (k + 1) < d k := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hd_pos k))
    nlinarith [hd_pos k, hd_pos (k + 1)]
  have hd_le_μ : ∀ r > 0, d (Nat.floor r) ≤ μ r := fun r hr ↦
    (match Nat.floor r with | 0 => min_le_right _ _ | _ + 1 => min_le_right _ _ :
      d (Nat.floor r) ≤ γ (Nat.floor r)).trans
      (hγ_le (Nat.floor r) r ⟨hr, (Nat.lt_floor_add_one r).le⟩)
  set m : ℕ → ℝ := fun k ↦ ((volume : Measure E) (unitShell k)).toReal
  have hm_pos : ∀ k, 0 < m k := fun k ↦
    ENNReal.toReal_pos (volume_unitShell_pos (E := E) k).ne' (volume_unitShell_lt_top (E := E) k).ne
  set a : ℕ → ℝ := fun k ↦ Real.sqrt (((d k) ^ 2 - (d (k + 1)) ^ 2) / m k)
  have ha_pos : ∀ k, 0 < a k := fun k ↦ Real.sqrt_pos.mpr (div_pos (hd_diff k) (hm_pos k))
  set ψ₂ : E → ℝ := fun z ↦ a (Nat.floor ‖z‖)
  have hψ₂_meas : Measurable ψ₂ :=
    (measurable_of_countable a).comp (measurable_to_countable' fun k ↦ measurableSet_unitShell k)
  have htele : ∀ k₀ : ℕ,
      HasSum (fun j : ℕ ↦ (d (k₀ + j)) ^ 2 - (d (k₀ + j + 1)) ^ 2) ((d k₀) ^ 2) := fun k₀ ↦ by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ (hd_diff (k₀ + j)).le)]
    simp_rw [show ∀ N : ℕ, ∑ j ∈ Finset.range N, ((d (k₀ + j)) ^ 2 - (d (k₀ + j + 1)) ^ 2) =
      (d k₀) ^ 2 - (d (k₀ + N)) ^ 2 from fun N ↦ by
        simpa only [add_zero, add_assoc] using Finset.sum_range_sub' (fun j ↦ (d (k₀ + j)) ^ 2) N]
    have hshift : Tendsto (fun N : ℕ ↦ d (k₀ + N)) atTop (𝓝 0) :=
      ((tendsto_decSeq_zero hM hγ_pos).comp (tendsto_add_atTop_nat k₀)).congr fun N ↦ by
        dsimp only [Function.comp_def, d]; rw [add_comm]
    simpa only [zero_pow two_ne_zero, sub_zero] using tendsto_const_nhds.sub (hshift.pow 2)
  have hlint : ∀ k₀ : ℕ,
      ∫⁻ z in ⋃ j : ℕ, unitShell (E := E) (k₀ + j), ENNReal.ofReal ((ψ₂ z) ^ 2) ∂volume =
        ENNReal.ofReal ((d k₀) ^ 2) := fun k₀ ↦ by
    rw [lintegral_iUnion (fun j ↦ measurableSet_unitShell (k₀ + j)) (fun i j hij ↦
      Set.disjoint_left.mpr fun z hzi hzj ↦ hij (by
        have h1 : Nat.floor ‖z‖ = k₀ + i := hzi; have h2 : Nat.floor ‖z‖ = k₀ + j := hzj; omega))]
    simp_rw [show ∀ j : ℕ,
      ∫⁻ z in unitShell (E := E) (k₀ + j), ENNReal.ofReal ((ψ₂ z) ^ 2) ∂volume =
        ENNReal.ofReal ((d (k₀ + j)) ^ 2 - (d (k₀ + j + 1)) ^ 2) from fun j ↦ by
      rw [setLIntegral_congr_fun (measurableSet_unitShell (k₀ + j))
          (g := fun _ ↦ ENNReal.ofReal ((a (k₀ + j)) ^ 2))
          fun z (hz : Nat.floor ‖z‖ = _) ↦ by simp [ψ₂, hz],
        setLIntegral_const, ← ENNReal.ofReal_toReal (volume_unitShell_lt_top (k₀ + j)).ne,
        ← ENNReal.ofReal_mul (sq_nonneg _), Real.sq_sqrt (div_pos (hd_diff _) (hm_pos _)).le,
        div_mul_cancel₀ _ (hm_pos _).ne']]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hd_diff (k₀ + j)).le)
      (htele k₀).summable, (htele k₀).tsum_eq]
  have h0_lint : ∫⁻ z : E, ENNReal.ofReal ((ψ₂ z) ^ 2) ∂volume = ENNReal.ofReal ((d 0) ^ 2) := by
    have h0 := hlint 0
    rwa [show (⋃ j : ℕ, unitShell (E := E) (0 + j)) = Set.univ by ext z; simp [unitShell],
      Measure.restrict_univ] at h0
  have hψ₂_int : Integrable (fun z : E ↦ (ψ₂ z) ^ 2) volume :=
    ⟨(hψ₂_meas.pow_const 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _), h0_lint]
      exact ENNReal.ofReal_lt_top⟩
  have hψ₂_memLp : MemLp ψ₂ 2 volume :=
    (memLp_two_iff_integrable_sq hψ₂_meas.aestronglyMeasurable).mpr hψ₂_int
  have hψ₂_tail : ∀ r > 0,
      ∫ z in (closedBall (0 : E) r)ᶜ, (ψ₂ z) ^ 2 ∂volume ≤ (μ r) ^ 2 := fun r hr ↦ by
    set k₀ := Nat.floor r
    exact ((setIntegral_mono_set (t := ⋃ j : ℕ, unitShell (E := E) (k₀ + j))
      hψ₂_int.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun z hz ↦ by
        have hle : k₀ ≤ Nat.floor ‖z‖ := Nat.floor_mono
          (by simpa [mem_closedBall, dist_zero_right, not_le] using hz : r < ‖z‖).le
        exact mem_iUnion.mpr ⟨Nat.floor ‖z‖ - k₀, by
          change Nat.floor ‖z‖ = k₀ + (Nat.floor ‖z‖ - k₀); omega⟩)).trans_eq (by
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
          (hψ₂_meas.pow_const 2).aestronglyMeasurable.restrict, hlint k₀,
          ENNReal.toReal_ofReal (sq_nonneg _)])).trans
      (pow_le_pow_left₀ (hd_pos k₀).le (hd_le_μ r hr) 2)
  set G : ℝ := ∫ t : E, (Real.exp (-‖t‖ ^ 2)) ^ 2 ∂volume
  have hG : 0 < G := integral_exp_neg_norm_sq_sq_pos (E := E)
  set ψ₁ : E → ℝ := fun x ↦ (Real.sqrt G)⁻¹ * Real.exp (-‖x‖ ^ 2)
  have hψ₁_memLp : MemLp ψ₁ 2 volume := memLp_exp_neg_norm_sq.const_mul _
  have hψ₁_norm : ∫ x : E, (ψ₁ x) ^ 2 ∂volume = 1 := by
    simp_rw [ψ₁, mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hG.le]
    exact inv_mul_cancel₀ hG.ne'
  have hK := memLp_separableKernel_sub_left hψ₁_memLp hψ₂_memLp
  set Ψ := hilbertSchmidtOp hK
  have hΨ_ql : IsL2Quasilocal Ψ μ := (isL2Quasilocal_iff Ψ μ).mpr
    ⟨fun r hr ↦ (hd_pos _).le.trans (hd_le_μ r hr), hμ_tendsto, fun u r hr ↦ le_of_sq_le_sq
      ((norm_restrictToDomainLp_exterior_hilbertSchmidtOp_le hK u r).trans (by
        rw [tail_integral_separableKernel_sub_left, hψ₁_norm, one_mul, mul_pow,
          mul_comm ((μ r) ^ 2)]
        exact mul_le_mul_of_nonneg_left (hψ₂_tail r hr) (sq_nonneg _)))
      (mul_nonneg ((hd_pos _).le.trans (hd_le_μ r hr)) (norm_nonneg u))⟩
  have hnot_fp : ¬ HasFinitePropagation hs (l2OpToHsNegCLM E s Ψ) := fun hfin ↦ by
    obtain ⟨R, hR⟩ := (hasFinitePropagation_iff hs _).mp hfin
    have hR' := (hasPropagationBound_iff hs _ R).mp hR
    let φ : ContDiffBump (0 : E) :=
      { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
    obtain ⟨e, he⟩ := exists_unit_vec (E := E)
    set x₀ : E := (R + 4) • e
    have hx₀ : ‖x₀‖ = R + 4 := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith [hR'.1])]
    let ψ : ContDiffBump x₀ :=
      { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
    have hzero : l2OpToHsNegCLM E s Ψ (ofCompactSupport φ.contDiff φ.hasCompactSupport)
        (ofCompactSupport ψ.contDiff ψ.hasCompactSupport) = 0 :=
      pairing_eq_zero_of_hasPropagationBound hR (U := ball (0 : E) (3 / 2)) (V := ball x₀ (3 / 2))
        (ofCompactSupport_mem_tildeSubmodule φ.contDiff φ.hasCompactSupport
          (by rw [φ.tsupport_eq]; exact closedBall_subset_ball (by dsimp only [φ]; norm_num)))
        (ofCompactSupport_mem_tildeSubmodule ψ.contDiff ψ.hasCompactSupport
          (by rw [ψ.tsupport_eq]; exact closedBall_subset_ball (by dsimp only [ψ]; norm_num)))
        (ball_subset_exterior_closedNeighborhood_of_norm hR'.1 ball_subset_closedBall
          (by rw [hx₀]; linarith))
    set m_a := (Finset.range (Nat.floor (R + 5) + 1)).inf' Finset.nonempty_range_add_one a
    have hm_a : 0 < m_a := (Finset.lt_inf'_iff _).mpr fun k _ ↦ ha_pos k
    set c₁ := (Real.sqrt G)⁻¹ * Real.exp (-(R + 5) ^ 2)
    have hc₁ : 0 < c₁ := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hG)) (Real.exp_pos _)
    have hpos := hilbertSchmidt_bump_pairing_pos (s := s) hK
      (fun _ _ ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
        (ha_pos _).le) φ ψ (mul_pos hc₁ hm_a) fun x hx y hy ↦ by
      have hx_d : ‖x - x₀‖ ≤ 1 / 2 := by simpa [ψ, mem_closedBall, dist_eq_norm] using hx
      have hy_le : ‖y‖ ≤ 1 / 2 := by simpa [φ, mem_closedBall, dist_zero_right] using hy
      have hx_tri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
      have hψ₁_ge : c₁ ≤ ψ₁ x := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      exact mul_le_mul hψ₁_ge (Finset.inf'_le a (Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (by linarith [norm_sub_le x y] : ‖x - y‖ ≤ R + 5)))))
        hm_a.le (hc₁.le.trans hψ₁_ge)
    linarith
  exact ⟨Ψ, (norm_hilbertSchmidtOp_le hK).trans <| by
      rw [integral_sq_separableKernel_sub_left hψ₁_memLp hψ₂_memLp, hψ₁_norm, one_mul,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
          (hψ₂_meas.pow_const 2).aestronglyMeasurable, h0_lint, ENNReal.toReal_ofReal (sq_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul (hd_pos 0).le,
        show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      exact min_le_left M (γ 0),
    hΨ_ql, isQuasilocal_l2OpToHsNegCLM hs hΨ_ql,
    fun hfin ↦ hnot_fp (hasFinitePropagation_l2OpToHsNegCLM hs hfin), hnot_fp⟩

/-- **Sharp characterization of Example 2 in `B(H^s, H^{-s})`**: for `[Nontrivial E]`, `0 ≤ s`,
and `μ → 0`, a `μ`-quasilocal operator without finite propagation exists iff `μ` is locally bounded
away from `0` on every `(0, R]`. -/
theorem exists_quasilocal_not_finitePropagation_iff [Nontrivial E] {s : ℝ} (hs : 0 ≤ s)
    {μ : ℝ → ℝ} (hμ_tendsto : Tendsto μ atTop (𝓝 0)) :
    (∃ Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s,
        IsQuasilocal hs Ψ μ ∧ ¬ HasFinitePropagation hs Ψ) ↔
      ∀ R > 0, ∃ c > 0, ∀ r ∈ Set.Ioc 0 R, c ≤ μ r := by
  constructor
  · rintro ⟨Ψ, hΨ, hnot_fp⟩; by_contra h; push Not at h; obtain ⟨R₀, hR₀, hinf⟩ := h
    exact hnot_fp ((hasFinitePropagation_iff hs Ψ).mpr
      ⟨R₀, hasPropagationBound_of_isQuasilocal_of_inf_zero hΨ hR₀ hinf⟩)
  · intro hlb
    obtain ⟨Ψ, _, _, hql, _, hnot_fp⟩ :=
      exists_quasilocal_not_finitePropagation_of_locally_bounded_below (E := E) hs zero_lt_one
        hμ_tendsto hlb
    exact ⟨l2OpToHsNegCLM E s Ψ, hql, hnot_fp⟩
/-- **Sharp characterization of Example 2 in `B(L², L²)`**: a `μ`-quasilocal operator on `L²(E)`
without finite propagation exists iff `μ` is locally bounded away from `0` on every `(0, R]`. -/
theorem exists_l2Quasilocal_not_finitePropagation_iff [Nontrivial E]
    {μ : ℝ → ℝ} (hμ_tendsto : Tendsto μ atTop (𝓝 0)) :
    (∃ Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E),
        IsL2Quasilocal Ψ μ ∧ ¬ HasL2FinitePropagation Ψ) ↔
      ∀ R > 0, ∃ c > 0, ∀ r ∈ Set.Ioc 0 R, c ≤ μ r := by
  constructor
  · rintro ⟨Ψ, hΨ, hnot_fp⟩; by_contra h; push Not at h; obtain ⟨R₀, hR₀, hinf⟩ := h
    exact hnot_fp ((hasL2FinitePropagation_iff Ψ).mpr
      ⟨R₀, hasL2PropagationBound_of_isL2Quasilocal_of_inf_zero hΨ hR₀ hinf⟩)
  · intro hlb
    obtain ⟨Ψ, _, hql, _, hnot_fp, _⟩ :=
      exists_quasilocal_not_finitePropagation_of_locally_bounded_below (E := E) (le_refl 0)
        zero_lt_one hμ_tendsto hlb
    exact ⟨Ψ, hql, hnot_fp⟩
/-- **Sharp characterization of non-local `μ`-quasilocal operators**: for `[Nontrivial E]`,
`0 ≤ s`, and `μ ≥ 0` on `(0, ∞)` with `μ → 0`, a non-local `μ`-quasilocal operator exists iff `μ`
is bounded away from `0` on some interval `(0, R]`. -/
theorem exists_quasilocal_not_local_iff [Nontrivial E] {s : ℝ} (hs : 0 ≤ s)
    {μ : ℝ → ℝ} (hμ_nn : ∀ r > 0, 0 ≤ μ r) (hμ_tendsto : Tendsto μ atTop (𝓝 0)) :
    (∃ Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s,
        IsQuasilocal hs Ψ μ ∧ ¬ IsLocalOp hs Ψ) ↔
      ∃ R > 0, ∃ c > 0, ∀ r ∈ Set.Ioc 0 R, c ≤ μ r := by
  constructor
  · rintro ⟨Ψ, hΨ, hnot_loc⟩; by_contra hnot; push Not at hnot
    exact hnot_loc (isLocalOp_of_forall_hasPropagationBound fun R₀ hR₀ ↦
      hasPropagationBound_of_isQuasilocal_of_inf_zero hΨ hR₀ (hnot R₀ hR₀)).1
  · rintro ⟨R, hR, c, hc, hlb⟩
    obtain ⟨Ψ, hΨ_norm, hΨ_prop, _, _, hnot_loc⟩ := example1_exists_operator (E := E) hs hc hR
    refine ⟨l2OpToHsNegCLM E s Ψ,
      (isQuasilocal_iff hs _ μ).mpr ⟨hμ_nn, hμ_tendsto, fun u r hr ↦ ?_⟩, hnot_loc⟩
    by_cases hrR : r ≤ R
    · exact ((norm_restrictNegCLM_apply_le _).trans (((l2OpToHsNegCLM E s Ψ).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right ((norm_l2OpToHsNegCLM_apply_le Ψ).trans hΨ_norm)
          (norm_nonneg u)))).trans (mul_le_mul_of_nonneg_right (hlb r ⟨hr, hrR⟩) (norm_nonneg u))
    · push Not at hrR
      have hbound := (hasPropagationBound_iff hs _ r).mp
        ((hasPropagationBound_l2OpToHsNegCLM hs hΨ_prop).mono hrR.le)
      rw [show restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs u) r))
          (l2OpToHsNegCLM E s Ψ u) = 0 by
        rw [exterior_closedNeighborhood_eq_compl]
        exact (negSupport_subset_iff_restrictNegCLM_compl_eq_zero hs
          isClosed_closedNeighborhood _).mp (hbound.2 u), norm_zero]
      exact mul_nonneg (hμ_nn r hr) (norm_nonneg u)

/-! ### Part 3: Example 3 (Perturbations Verifying `‖Ψ‖ ≤ M` and the Decay Condition) -/

variable (E) in
/-- Example 3 decay function `μ(r) = exp (-(c_M(r) · max 1 (f r)) ^ (σ(r)⁻¹))`. -/
def example3Decay (s : ℝ) (Ω W : Set E) (M : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (-((radialLogConst E s Ω W M r * max 1 (f r)) ^ (radialLogExp E s Ω W r)⁻¹))
theorem example3Decay_pos (s : ℝ) (Ω W : Set E) (M : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    0 < example3Decay E s Ω W M f r := Real.exp_pos _
/-- Pointwise exponential upper bound `example3Decay ≤ exp (-max 1 (f r))`. -/
theorem example3Decay_le_exp_neg_max (s : ℝ) (Ω W : Set E) (M : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    example3Decay E s Ω W M f r ≤ Real.exp (-max 1 (f r)) := by
  rw [example3Decay]; refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have hX : max 1 (f r) ≤ radialLogConst E s Ω W M r * max 1 (f r) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_radialLogConst s Ω W M r)
      (by linarith [le_max_left 1 (f r)])
  exact hX.trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le
    ((le_max_left 1 (f r)).trans hX)
    ((one_le_inv₀ (radialLogExp_pos s Ω W r)).mpr (radialLogExp_lt_one s Ω W r).le)))
/-- `example3Decay` vanishes as `r → ∞` whenever `f → ∞`. -/
theorem tendsto_example3Decay (s : ℝ) (Ω W : Set E) (M : ℝ) {f : ℝ → ℝ}
    (hf : Tendsto f atTop atTop) : Tendsto (example3Decay E s Ω W M f) atTop (𝓝 0) :=
  squeeze_zero (fun r ↦ (example3Decay_pos s Ω W M f r).le)
    (example3Decay_le_exp_neg_max s Ω W M f) (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_atTop_mono (fun r ↦ le_max_right 1 (f r)) hf)))
/-- `example3Decay` satisfies `SatisfiesDecayCondition E s Ω W M` whenever `f → ∞`. -/
theorem satisfiesDecayCondition_example3Decay (s : ℝ) (Ω W : Set E) (M : ℝ) {f : ℝ → ℝ}
    (hf : Tendsto f atTop atTop) :
    SatisfiesDecayCondition E s Ω W M (example3Decay E s Ω W M f) := by
  rw [satisfiesDecayCondition_iff]
  refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun r ↦ le_max_right 1 (f r)) hf)).congr
    fun r ↦ ?_
  set c := radialLogConst E s Ω W M r; set σ := radialLogExp E s Ω W r; set m := max 1 (f r)
  have hc := radialLogConst_pos s Ω W M r; have hσ := radialLogExp_pos s Ω W r
  have hcm : 0 < c * m := mul_pos hc (lt_of_lt_of_le zero_lt_one (le_max_left 1 (f r)))
  change m⁻¹ = c * |Real.log (Real.exp (-((c * m) ^ σ⁻¹)))| ^ (-σ)
  rw [Real.log_exp, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hcm _), ← Real.rpow_mul hcm.le,
    mul_neg, inv_mul_cancel₀ hσ.ne', Real.rpow_neg_one, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hc.ne', one_mul]
/-- `example3Decay` is locally bounded below on every `(0, R]` when `f` is bounded above there. -/
theorem locally_bounded_below_example3Decay (s : ℝ) (Ω W : Set E) (M : ℝ) {f : ℝ → ℝ}
    (hbdd : ∀ R > 0, BddAbove (f '' Set.Ioc 0 R)) :
    ∀ R > 0, ∃ c > 0, ∀ r ∈ Set.Ioc 0 R, c ≤ example3Decay E s Ω W M f r := fun R hR ↦ by
  obtain ⟨B, hB⟩ := hbdd R hR
  refine ⟨Real.exp (-((radialLogConst E s Ω W M R * max 1 B) ^ (radialLogExp E s Ω W R)⁻¹)),
    Real.exp_pos _, fun r hr ↦ Real.exp_le_exp.mpr (neg_le_neg ?_)⟩
  have hX_ge : 1 ≤ radialLogConst E s Ω W M r * max 1 (f r) :=
    one_le_mul_of_one_le_of_one_le (one_le_radialLogConst s Ω W M r) (le_max_left 1 (f r))
  exact (Real.rpow_le_rpow_of_exponent_le hX_ge
    (inv_anti₀ (radialLogExp_pos s Ω W R) (radialLogExp_anti s Ω W hr.2))).trans
    (Real.rpow_le_rpow (by linarith) (mul_le_mul (radialLogConst_mono s Ω W M hr.2)
      (max_le_max_left 1 (hB ⟨r, hr, rfl⟩)) (by linarith [le_max_left 1 (f r)])
      (radialLogConst_pos s Ω W M R).le) (inv_nonneg.mpr (radialLogExp_pos s Ω W R).le))
private theorem satisfiesDecayCondition_of_eventually_le {s : ℝ} {Ω W : Set E} {M : ℝ}
    {μ μ₁ : ℝ → ℝ} (hμ₁_tendsto : Tendsto μ₁ atTop (𝓝 0))
    (hdecay₁ : SatisfiesDecayCondition E s Ω W M μ₁)
    (hpos : ∀ᶠ r in atTop, 0 < μ r) (hle : ∀ᶠ r in atTop, μ r ≤ μ₁ r) :
    SatisfiesDecayCondition E s Ω W M μ := by
  rw [satisfiesDecayCondition_iff] at hdecay₁ ⊢
  refine squeeze_zero' (.of_forall fun r ↦
    mul_nonneg (radialLogConst_pos s Ω W M r).le (Real.rpow_nonneg (abs_nonneg _) _)) ?_ hdecay₁
  filter_upwards [hpos, hle, hμ₁_tendsto.eventually (Iio_mem_nhds zero_lt_one)] with
    r hμ_pos hμ_le hμ₁_lt
  have hlog₁ : Real.log (μ₁ r) < 0 := Real.log_neg (lt_of_lt_of_le hμ_pos hμ_le) hμ₁_lt
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hlog₁.ne) ?_
    (neg_nonpos.mpr (radialLogExp_pos s Ω W r).le)) (radialLogConst_pos s Ω W M r).le
  rw [abs_of_neg hlog₁, abs_of_neg (Real.log_neg hμ_pos (lt_of_le_of_lt hμ_le hμ₁_lt))]
  exact neg_le_neg (Real.log_le_log hμ_pos hμ_le)
/-- **Example 3**: for `[Nontrivial E]`, `0 ≤ s`, `M > 0`, and `f → ∞` bounded above on each
`(0, R]`, there exists a family `t • Ψ` (`t ∈ (0, 1]`, pairwise distinct) of non-finite-propagation
perturbations satisfying `‖t • Ψ‖ ≤ M`, quasilocality, and `SatisfiesDecayCondition`. -/
theorem example3_exists_perturbation [Nontrivial E] {s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M)
    (Ω W : Set E) {f : ℝ → ℝ} (hf : Tendsto f atTop atTop)
    (hbdd : ∀ R > 0, BddAbove (f '' Set.Ioc 0 R)) :
    ∃ Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E),
      ‖Ψ‖ ≤ M ∧ IsL2Quasilocal Ψ (example3Decay E s Ω W M f) ∧
      IsQuasilocal hs (l2OpToHsNegCLM E s Ψ) (example3Decay E s Ω W M f) ∧
      SatisfiesDecayCondition E s Ω W M (example3Decay E s Ω W M f) ∧
      ¬ HasL2FinitePropagation Ψ ∧ ¬ HasFinitePropagation hs (l2OpToHsNegCLM E s Ψ) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ‖t • Ψ‖ ≤ M ∧ IsL2Quasilocal (t • Ψ) (example3Decay E s Ω W M f) ∧
        ¬ HasFinitePropagation hs (l2OpToHsNegCLM E s (t • Ψ))) ∧
      Function.Injective (fun t : ℝ ↦ t • Ψ) := by
  set μ := example3Decay E s Ω W M f
  obtain ⟨Ψ, hΨ_norm, hΨ_l2, hΨ_hs, hnot_l2, hnot_hs⟩ :=
    exists_quasilocal_not_finitePropagation_of_locally_bounded_below (E := E) hs hM
      (tendsto_example3Decay s Ω W M hf) (locally_bounded_below_example3Decay s Ω W M hbdd)
  have hΨ_l2' := (isL2Quasilocal_iff Ψ μ).mp hΨ_l2
  have hΨ_ne : Ψ ≠ 0 := fun h0 ↦ hnot_l2 ((hasL2FinitePropagation_iff Ψ).mpr
    ⟨0, (hasL2PropagationBound_iff Ψ 0).mpr ⟨le_rfl, fun u ↦ by simp [h0]⟩⟩)
  refine ⟨Ψ, hΨ_norm, hΨ_l2, hΨ_hs, satisfiesDecayCondition_example3Decay s Ω W M hf,
    hnot_l2, hnot_hs, fun t ht ↦ ⟨?_, (isL2Quasilocal_iff (t • Ψ) μ).mpr
      ⟨hΨ_l2'.1, hΨ_l2'.2.1, fun u r hr ↦ ?_⟩, fun hfin ↦ hnot_hs ?_⟩, fun t₁ t₂ h ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul ht.2 hΨ_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
  · rw [FunLike.coe_smul, Pi.smul_apply, map_smul, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul ht.2 (hΨ_l2'.2.2 u r hr) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · obtain ⟨R, hR⟩ := (hasFinitePropagation_iff hs _).mp hfin
    have hR' := (hasPropagationBound_iff hs _ R).mp hR
    refine (hasFinitePropagation_iff hs _).mpr ⟨R, (hasPropagationBound_iff hs _ R).mpr
      ⟨hR'.1, fun u ↦ ?_⟩⟩
    rw [show l2OpToHsNegCLM E s Ψ u = t⁻¹ • l2OpToHsNegCLM E s (t • Ψ) u by
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, inv_smul_smul₀ ht.1.ne']]
    exact (negSupport_smul_subset hs t⁻¹ _).trans (hR'.2 u)
  · by_contra hne
    exact hΨ_ne ((smul_eq_zero.mp (by rw [sub_smul, show t₁ • Ψ = t₂ • Ψ from h, sub_self] :
      (t₁ - t₂) • Ψ = 0)).resolve_left (sub_ne_zero.mpr hne))
/-- **Two-set Example 3**: simultaneous non-finite-propagation quasilocal perturbation with
`‖Ψ‖ ≤ M` satisfying `SatisfiesDecayCondition` for both `W₁` and `W₂`. -/
theorem example3_exists_perturbation_two_sets [Nontrivial E] {s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M)
    (Ω W₁ W₂ : Set E) :
    ∃ (μ : ℝ → ℝ) (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)),
      (∀ r > 0, 0 < μ r) ∧ Tendsto μ atTop (𝓝 0) ∧
      SatisfiesDecayCondition E s Ω W₁ M μ ∧ SatisfiesDecayCondition E s Ω W₂ M μ ∧
      ‖Ψ‖ ≤ M ∧ IsL2Quasilocal Ψ μ ∧ IsQuasilocal hs (l2OpToHsNegCLM E s Ψ) μ ∧
      ¬ HasL2FinitePropagation Ψ ∧ ¬ HasFinitePropagation hs (l2OpToHsNegCLM E s Ψ) := by
  set μ : ℝ → ℝ := fun r ↦ min (example3Decay E s Ω W₁ M id r) (example3Decay E s Ω W₂ M id r)
  have hbdd : ∀ R > 0, BddAbove ((id : ℝ → ℝ) '' Set.Ioc 0 R) := fun R _ ↦
    ⟨R, by rintro _ ⟨_, hr, rfl⟩; exact hr.2⟩
  have h1t := tendsto_example3Decay s Ω W₁ M tendsto_id
  have hpos : ∀ r, 0 < μ r := fun r ↦
    lt_min (example3Decay_pos s Ω W₁ M id r) (example3Decay_pos s Ω W₂ M id r)
  have ht : Tendsto μ atTop (𝓝 0) :=
    squeeze_zero (fun r ↦ (hpos r).le) (fun r ↦ min_le_left _ _) h1t
  obtain ⟨Ψ, hΨ_norm, hΨ_l2, hΨ_hs, hnot_l2, hnot_hs⟩ :=
    exists_quasilocal_not_finitePropagation_of_locally_bounded_below (E := E) hs hM ht fun R hR ↦ by
      obtain ⟨c₁, hc₁, h₁⟩ := locally_bounded_below_example3Decay s Ω W₁ M (f := id) hbdd R hR
      obtain ⟨c₂, hc₂, h₂⟩ := locally_bounded_below_example3Decay s Ω W₂ M (f := id) hbdd R hR
      exact ⟨min c₁ c₂, lt_min hc₁ hc₂, fun r hr ↦
        le_min ((min_le_left c₁ c₂).trans (h₁ r hr)) ((min_le_right c₁ c₂).trans (h₂ r hr))⟩
  exact ⟨μ, Ψ, fun r _ ↦ hpos r, ht, satisfiesDecayCondition_of_eventually_le h1t
    (satisfiesDecayCondition_example3Decay s Ω W₁ M tendsto_id) (.of_forall hpos)
    (.of_forall fun _ ↦ min_le_left _ _), satisfiesDecayCondition_of_eventually_le
    (tendsto_example3Decay s Ω W₂ M tendsto_id)
    (satisfiesDecayCondition_example3Decay s Ω W₂ M tendsto_id) (.of_forall hpos)
    (.of_forall fun _ ↦ min_le_right _ _), hΨ_norm, hΨ_l2, hΨ_hs, hnot_l2, hnot_hs⟩

end GeneralSpace

/-! ### Part 4: Example 4 and Erratum 3 (Pseudodifferential Operators) -/

section Example4AndErratum3

private theorem hasCompactSupport_of_tsupport_subset_ball {n : ℕ} {k : CoordinateSpace n → ℝ}
    {R : ℝ} (hk_supp : tsupport k ⊆ ball (0 : CoordinateSpace n) R) : HasCompactSupport k :=
  (isCompact_closedBall (0 : CoordinateSpace n) R).of_isClosed_subset (isClosed_tsupport k)
    (hk_supp.trans ball_subset_closedBall)
private def smulIdCLM : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) := (ContinuousLinearMap.lsmul ℂ ℂ).restrictScalars ℝ
private theorem norm_iteratedFDeriv_rescaled_schwartz_le {n : ℕ}
    (σ : 𝓢(CoordinateSpace n, ℂ)) (k : ℕ) :
    ∃ C : ℝ, ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ k (fun η : CoordinateSpace n ↦ smulIdCLM (σ ((2 * π)⁻¹ • η))) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - (k : ℝ)) / 2) := by
  let A : CoordinateSpace n →L[ℝ] CoordinateSpace n :=
    (2 * π)⁻¹ • ContinuousLinearMap.id ℝ (CoordinateSpace n)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hA : ‖A‖ ≤ (2 * π)⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun _ ↦ by
    simp [A, norm_smul]
  refine ⟨‖smulIdCLM‖ * ((2 * π)⁻¹) ^ k * (2 * (2 * π)) ^ k *
    (SchwartzMap.seminorm ℝ 0 k σ + SchwartzMap.seminorm ℝ k k σ), fun ξ ↦ ?_⟩
  have hD1 : ‖iteratedFDeriv ℝ k (smulIdCLM ∘ (σ ∘ A)) ξ‖ ≤
      ‖smulIdCLM‖ * ‖iteratedFDeriv ℝ k (σ ∘ A) ξ‖ := by
    rw [smulIdCLM.iteratedFDeriv_comp_left ((σ.smooth ⊤).comp A.contDiff).contDiffAt (by simp)]
    exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
  have hD2 : ‖iteratedFDeriv ℝ k (σ ∘ A) ξ‖ ≤ ‖iteratedFDeriv ℝ k σ (A ξ)‖ * ((2 * π)⁻¹) ^ k := by
    rw [A.iteratedFDeriv_comp_right (σ.smooth ⊤) ξ (by simp)]
    have h1 : ‖(iteratedFDeriv ℝ k σ (A ξ)).compContinuousLinearMap (fun _ : Fin k ↦ A)‖ ≤
        ‖iteratedFDeriv ℝ k σ (A ξ)‖ * ‖A‖ ^ k := by
      simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ k σ (A ξ)) (fun _ : Fin k ↦ A)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hA k) (norm_nonneg _))
  have hξ : ‖ξ‖ = (2 * π) * ‖A ξ‖ := by
    simp only [A, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr h2pi.le)]
    rw [← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul]
  have hw : 0 < (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by positivity
  have hpow : (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) ≤ (2 * (2 * π)) ^ k * (1 + ‖A ξ‖ ^ k) := by
    have h1 : (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) ≤ (1 + ‖ξ‖) ^ k :=
      (Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg ξ] :
        1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2) (by positivity)).trans_eq <| by
        rw [← Real.rpow_natCast (1 + ‖ξ‖) 2, ← Real.rpow_mul (by positivity),
          show (2 : ℕ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]
    have h3 : (1 + ‖A ξ‖) ^ k ≤ 2 ^ k * (1 + ‖A ξ‖ ^ k) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      rcases le_total ‖A ξ‖ 1 with _ | _
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖A ξ‖ ≤ 2) k).trans
          (by nlinarith [pow_nonneg (norm_nonneg (A ξ)) k])
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖A ξ‖ ≤ 2 * ‖A ξ‖) k).trans
          (by rw [mul_pow]; nlinarith)
    calc (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) ≤ (1 + ‖ξ‖) ^ k := h1
      _ ≤ (2 * π) ^ k * (1 + ‖A ξ‖) ^ k := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
            (by rw [hξ]; nlinarith [Real.two_le_pi, norm_nonneg (A ξ)]) k
      _ ≤ (2 * π) ^ k * (2 ^ k * (1 + ‖A ξ‖ ^ k)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2 * (2 * π)) ^ k * (1 + ‖A ξ‖ ^ k) := by rw [← mul_assoc, ← mul_pow]; congr 2; ring
  have hsch : (1 + ‖A ξ‖ ^ k) * ‖iteratedFDeriv ℝ k σ (A ξ)‖ ≤
      SchwartzMap.seminorm ℝ 0 k σ + SchwartzMap.seminorm ℝ k k σ := by
    rw [add_mul, one_mul]
    exact add_le_add (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ σ k (A ξ))
      (SchwartzMap.le_seminorm ℝ k k σ (A ξ))
  rw [zero_sub, neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hw, mul_comm]
  have hstep1 : (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) *
      ‖iteratedFDeriv ℝ k (smulIdCLM ∘ (σ ∘ A)) ξ‖ ≤
      ‖smulIdCLM‖ * ((2 * π)⁻¹) ^ k *
        ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖iteratedFDeriv ℝ k σ (A ξ)‖) := by
    linarith [mul_le_mul_of_nonneg_left
      (hD1.trans (mul_le_mul_of_nonneg_left hD2 (norm_nonneg _))) hw.le]
  have hstep2 : ‖smulIdCLM‖ * ((2 * π)⁻¹) ^ k *
      ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖iteratedFDeriv ℝ k σ (A ξ)‖) ≤
      ‖smulIdCLM‖ * ((2 * π)⁻¹) ^ k * (2 * (2 * π)) ^ k *
        ((1 + ‖A ξ‖ ^ k) * ‖iteratedFDeriv ℝ k σ (A ξ)‖) := by
    linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg (iteratedFDeriv ℝ k σ (A ξ))))
      (by positivity : (0 : ℝ) ≤ ‖smulIdCLM‖ * ((2 * π)⁻¹) ^ k)]
  exact (hstep1.trans hstep2).trans (mul_le_mul_of_nonneg_left hsch (by positivity))
private def freqConvSymbol {n : ℕ} (k : 𝓢(CoordinateSpace n, ℝ)) : Symbol n ℂ ℂ 0 :=
  let σ : 𝓢(CoordinateSpace n, ℂ) := 𝓕 (k.postcompCLM Complex.ofRealCLM)
  Symbol.ofFrequency (fun ξ : CoordinateSpace n ↦ smulIdCLM (σ ((2 * π)⁻¹ • ξ)))
    (smulIdCLM.contDiff.comp ((σ.smooth ⊤).comp
      (((2 * π)⁻¹ • ContinuousLinearMap.id ℝ (CoordinateSpace n)).contDiff)))
    (norm_iteratedFDeriv_rescaled_schwartz_le σ)
private theorem quantizeSchwartzValue_freqConvSymbol_eq {n : ℕ}
    (k : 𝓢(CoordinateSpace n, ℝ)) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (freqConvSymbol k).coefficient u x =
      ∫ y : CoordinateSpace n, (k (x - y) : ℂ) * u y ∂volume := by
  let kℂ : 𝓢(CoordinateSpace n, ℂ) := k.postcompCLM Complex.ofRealCLM
  let σ : 𝓢(CoordinateSpace n, ℂ) := 𝓕 kℂ
  have hcoeff : (freqConvSymbol k).coefficient =
      fun p : CoordinateSpace n × CoordinateSpace n ↦
        σ ((2 * π)⁻¹ • p.2) • ContinuousLinearMap.id ℂ ℂ := by
    ext p; simp [freqConvSymbol, smulIdCLM, σ, kℂ]
  have hg : (fun ξ : CoordinateSpace n ↦ σ ((2 * π)⁻¹ • ξ)).HasTemperateGrowth :=
    σ.hasTemperateGrowth.comp
      (((2 * π)⁻¹ • ContinuousLinearMap.id ℝ (CoordinateSpace n)).hasTemperateGrowth)
  rw [hcoeff, quantizeSchwartzValue_eq_fourierMultiplierCLM hg,
    show (fun ζ : CoordinateSpace n ↦ σ ((2 * π)⁻¹ • (2 * π) • ζ)) = (σ : _ → ℂ) from
      funext fun ζ ↦ by rw [inv_smul_smul₀ (by positivity : (2 * π : ℝ) ≠ 0)],
    SchwartzMap.fourierMultiplierCLM_apply_eq_integral σ u x,
    show 𝓕⁻ σ = kℂ from FourierPair.fourierInv_fourier_eq kℂ]
  exact integral_congr_ae (.of_forall fun y ↦ by
    change (k (x - y) : ℂ) • u y = (k (x - y) : ℂ) * u y; rw [smul_eq_mul])

/-! #### Part 4a: Compactly Supported Smooth Convolution Operators -/

private theorem opENorm_mul_real_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun _ _ ↦ by
    simp [Real.norm_eq_abs])
private theorem memLp_conv_compact {n : ℕ} {k : CoordinateSpace n → ℝ}
    (hk_cd : ContDiff ℝ (⊤ : ℕ∞) k) (hk_cs : HasCompactSupport k)
    (u : Lp ℝ 2 (volume : Measure (CoordinateSpace n))) :
    MemLp (k ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) 2 volume :=
  lt_of_le_of_lt (MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
    hk_cd.continuous.aestronglyMeasurable (Lp.aestronglyMeasurable u) (p := 2) one_le_two)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (lt_of_le_of_lt opENorm_mul_real_le_one ENNReal.one_lt_top)
      (memLp_one_iff_integrable.mpr
        (hk_cd.continuous.integrable_of_hasCompactSupport hk_cs)).eLpNorm_lt_top)
      (Lp.memLp u).eLpNorm_lt_top)
/-- Bounded `L²` convolution operator `u ↦ k ⋆ u` for smooth `k` with `tsupport k ⊆ ball 0 R`. -/
def convOp {n : ℕ} {k : CoordinateSpace n → ℝ} {R : ℝ}
    (hk_cd : ContDiff ℝ (⊤ : ℕ∞) k) (hk_supp : tsupport k ⊆ ball (0 : CoordinateSpace n) R) :
    Lp ℝ 2 (volume : Measure (CoordinateSpace n)) →L[ℝ]
      Lp ℝ 2 (volume : Measure (CoordinateSpace n)) :=
  have hk_cs : HasCompactSupport k := hasCompactSupport_of_tsupport_subset_ball hk_supp
  let kS : 𝓢(CoordinateSpace n, ℝ) := hk_cs.toSchwartzMap hk_cd
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_conv_compact hk_cd hk_cs u).toLp _
      map_add' := fun u v ↦ Lp.ext (by
        filter_upwards [(memLp_conv_compact hk_cd hk_cs (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_conv_compact hk_cd hk_cs u).toLp _)
            ((memLp_conv_compact hk_cd hk_cs v).toLp _),
          (memLp_conv_compact hk_cd hk_cs u).coeFn_toLp,
          (memLp_conv_compact hk_cd hk_cs v).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, MeasureTheory.convolution_eq_swap,
          MeasureTheory.convolution_eq_swap, MeasureTheory.convolution_eq_swap]
        simp only [ContinuousLinearMap.mul_apply']
        have hu : Integrable (fun t ↦ k (x - t) * u t) volume :=
          kS.integrable_sub_smul one_le_two (Lp.memLp u) x
        have hv : Integrable (fun t ↦ k (x - t) * v t) volume :=
          kS.integrable_sub_smul one_le_two (Lp.memLp v) x
        rw [← integral_add hu hv]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with y hy; rw [hy, Pi.add_apply, mul_add])
      map_smul' := fun c u ↦ Lp.ext (by
        filter_upwards [(memLp_conv_compact hk_cd hk_cs (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_conv_compact hk_cd hk_cs u).toLp _),
          (memLp_conv_compact hk_cd hk_cs u).coeFn_toLp] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, smul_eq_mul,
          MeasureTheory.convolution_eq_swap, MeasureTheory.convolution_eq_swap]
        simp only [ContinuousLinearMap.mul_apply']; rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with y hy; rw [hy, Pi.smul_apply, smul_eq_mul]; ring) }
    (∫ x : CoordinateSpace n, |k x| ∂volume)
    (fun u ↦ by
      refine (Lp.norm_toLp _ (memLp_conv_compact hk_cd hk_cs u)).trans_le ?_
      rw [Lp.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) ENNReal.toReal_nonneg) ?_
      rw [ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _),
        ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_lt_top.ne]
      refine (MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
        hk_cd.continuous.aestronglyMeasurable (Lp.aestronglyMeasurable u) (p := 2)
        one_le_two).trans ?_
      rw [eLpNorm_one_eq_lintegral_eNorm hk_cd.continuous.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm
          (hk_cd.continuous.integrable_of_hasCompactSupport hk_cs)]
      simp only [Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right opENorm_mul_real_le_one zero_le) zero_le).trans_eq
        (by rw [one_mul]))
/-- Almost-everywhere convolution formula for `convOp`. -/
theorem convOp_ae {n : ℕ} {k : CoordinateSpace n → ℝ} {R : ℝ}
    (hk_cd : ContDiff ℝ (⊤ : ℕ∞) k) (hk_supp : tsupport k ⊆ ball (0 : CoordinateSpace n) R)
    (u : Lp ℝ 2 (volume : Measure (CoordinateSpace n))) :
    ∀ᵐ x ∂(volume : Measure (CoordinateSpace n)),
      (convOp hk_cd hk_supp u) x = ∫ y : CoordinateSpace n, k (x - y) * u y ∂volume := by
  unfold convOp
  filter_upwards [(memLp_conv_compact hk_cd (hasCompactSupport_of_tsupport_subset_ball hk_supp)
    u).coeFn_toLp] with x hx
  change ((memLp_conv_compact hk_cd (hasCompactSupport_of_tsupport_subset_ball hk_supp) u).toLp _) x
    = _
  rw [hx, MeasureTheory.convolution_eq_swap]; rfl
/-- Young's `L¹` operator-norm bound for `convOp`. -/
theorem norm_convOp_le {n : ℕ} {k : CoordinateSpace n → ℝ} {R : ℝ}
    (hk_cd : ContDiff ℝ (⊤ : ℕ∞) k) (hk_supp : tsupport k ⊆ ball (0 : CoordinateSpace n) R) :
    ‖convOp hk_cd hk_supp‖ ≤ ∫ x : CoordinateSpace n, |k x| ∂volume := by
  unfold convOp; exact LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ abs_nonneg _) _
/-- **Example 4a (finite propagation)**: `convOp` for `tsupport k ⊆ ball 0 R` (`R ≥ 0`) has `L²`
propagation bound `R`. -/
theorem hasL2PropagationBound_convOp {n : ℕ} {k : CoordinateSpace n → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hk_cd : ContDiff ℝ (⊤ : ℕ∞) k)
    (hk_supp : tsupport k ⊆ ball (0 : CoordinateSpace n) R) :
    HasL2PropagationBound (convOp hk_cd hk_supp) R := by
  rw [hasL2PropagationBound_iff]; refine ⟨hR, fun u ↦ ?_⟩
  rw [l2Support_subset_iff_ae_eq_zero_compl isClosed_closedNeighborhood]
  have hu_out : ∀ᵐ y ∂(volume : Measure (CoordinateSpace n)), y ∉ l2Support u → u y = 0 :=
    (l2Support_subset_iff_ae_eq_zero_compl (isClosed_l2Support u) u).mp Subset.rfl
  filter_upwards [convOp_ae hk_cd hk_supp u] with x hx hx_not
  rw [hx]; refine integral_eq_zero_of_ae ?_
  filter_upwards [hu_out] with y hy; change k (x - y) * u y = 0
  by_cases hyS : y ∈ l2Support u
  · have hgt : R < dist x y := dist_gt_of_mem_exterior_closedNeighborhood
      (by rwa [exterior_closedNeighborhood_eq_compl]) hyS
    have hnot : x - y ∉ ball (0 : CoordinateSpace n) R := by
      rw [mem_ball, dist_zero_right, not_lt]; rw [dist_eq_norm] at hgt; exact hgt.le
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hk_supp hm), zero_mul]
  · rw [hy hyS, mul_zero]
/-- Order-`0` pseudodifferential symbol `a(x, ξ) = (𝓕 kℂ)(ξ / 2π)` of `convOp`. -/
def convSymbol {n : ℕ} {k : CoordinateSpace n → ℝ} {R : ℝ}
    (hk_cd : ContDiff ℝ (⊤ : ℕ∞) k) (hk_supp : tsupport k ⊆ ball (0 : CoordinateSpace n) R) :
    Symbol n ℂ ℂ 0 :=
  freqConvSymbol ((hasCompactSupport_of_tsupport_subset_ball hk_supp).toSchwartzMap hk_cd)
/-- `convSymbol` satisfies uniform order-`0` Hörmander symbol estimates (`S^0`). -/
theorem isUniform_convSymbol {n : ℕ} {k : CoordinateSpace n → ℝ} {R : ℝ}
    (hk_cd : ContDiff ℝ (⊤ : ℕ∞) k) (hk_supp : tsupport k ⊆ ball (0 : CoordinateSpace n) R) :
    (convSymbol hk_cd hk_supp).IsUniform := by
  unfold convSymbol freqConvSymbol; exact Symbol.isUniform_ofFrequency _ _
/-- **Example 4a (quantization)**: Kohn--Nirenberg quantization of `convSymbol` on `u` equals
convolution with `k`. -/
theorem quantizeSchwartzValue_convSymbol_eq_conv {n : ℕ} {k : CoordinateSpace n → ℝ} {R : ℝ}
    (hk_cd : ContDiff ℝ (⊤ : ℕ∞) k) (hk_supp : tsupport k ⊆ ball (0 : CoordinateSpace n) R)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (convSymbol hk_cd hk_supp).coefficient u x =
      ∫ y : CoordinateSpace n, (k (x - y) : ℂ) * u y ∂volume :=
  quantizeSchwartzValue_freqConvSymbol_eq _ u x
/-! #### Part 4b: Variable-Coefficient Schwartz Convolution Operators -/
/-- Variable-coefficient Schwartz convolution kernel `K(x, y) = k₁(x) k₂(x - y)`. -/
def varConvKernel {n : ℕ} (k₁ k₂ : 𝓢(CoordinateSpace n, ℝ))
    (p : CoordinateSpace n × CoordinateSpace n) : ℝ := k₁ p.1 * k₂ (p.1 - p.2)
/-- `varConvKernel k₁ k₂` belongs to `L²(ℝⁿ × ℝⁿ)`. -/
theorem memLp_varConvKernel {n : ℕ} (k₁ k₂ : 𝓢(CoordinateSpace n, ℝ)) :
    MemLp (varConvKernel k₁ k₂) 2
      ((volume : Measure (CoordinateSpace n)).prod (volume : Measure (CoordinateSpace n))) :=
  memLp_separableKernel_sub_left (k₁.memLp 2 volume) (k₂.memLp 2 volume)
/-- Variable-coefficient Schwartz convolution operator `Ψ u(x) = k₁(x) (k₂ ⋆ u)(x)` on `L²`. -/
def varConvOp {n : ℕ} (k₁ k₂ : 𝓢(CoordinateSpace n, ℝ)) :
    Lp ℝ 2 (volume : Measure (CoordinateSpace n)) →L[ℝ]
      Lp ℝ 2 (volume : Measure (CoordinateSpace n)) :=
  hilbertSchmidtOp (memLp_varConvKernel k₁ k₂)
private def spatialSchwartzSymbol {n : ℕ} (k₁ : 𝓢(CoordinateSpace n, ℝ)) : Symbol n ℂ ℂ 0 :=
  Symbol.ofSpatial (fun x : CoordinateSpace n ↦ smulIdCLM (k₁ x : ℂ))
    (smulIdCLM.contDiff.comp (Complex.ofRealCLM.contDiff.comp (k₁.smooth ⊤)))
/-- Order-`0` pseudodifferential symbol `a(x, ξ) = k₁(x) (𝓕 k₂ℂ)(ξ / 2π)` of `varConvOp k₁ k₂`. -/
def varConvSymbol {n : ℕ} (k₁ k₂ : 𝓢(CoordinateSpace n, ℝ)) : Symbol n ℂ ℂ 0 :=
  Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0)
    ((spatialSchwartzSymbol k₁).comp (freqConvSymbol k₂))
/-- `varConvSymbol k₁ k₂` satisfies uniform order-`0` Hörmander symbol estimates (`S^0`). -/
theorem isUniform_varConvSymbol {n : ℕ} (k₁ k₂ : 𝓢(CoordinateSpace n, ℝ)) :
    (varConvSymbol k₁ k₂).IsUniform := by
  have hsp : (spatialSchwartzSymbol k₁).IsUniform := by
    unfold spatialSchwartzSymbol; rw [Symbol.isUniform_ofSpatial_iff]; intro α
    let L : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) := smulIdCLM.comp Complex.ofRealCLM
    refine ⟨‖L‖ * SchwartzMap.seminorm ℝ 0 α.length k₁, fun x ↦ ?_⟩
    have h1 := norm_coordinateDeriv_le α ((L.contDiff.comp (k₁.smooth ⊤)).of_le (mod_cast le_top)) x
    rw [L.iteratedFDeriv_comp_left (k₁.smooth ⊤).contDiffAt (by simp)] at h1
    exact h1.trans ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul_of_nonneg_left
        (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ k₁ α.length x) (norm_nonneg _)))
  have hcomp := Symbol.isUniform_iff.mp (hsp.comp (show (freqConvSymbol k₂).IsUniform by
    unfold freqConvSymbol; exact Symbol.isUniform_ofFrequency _ _))
  rw [Symbol.isUniform_iff]; intro α β; obtain ⟨C, hC0, hC⟩ := hcomp α β
  exact ⟨C, hC0, fun x ξ ↦ by
    simpa only [varConvSymbol, Symbol.coefficient_inclusion, add_zero] using hC x ξ⟩
/-- **Example 4b (quantization)**: Kohn--Nirenberg quantization of `varConvSymbol k₁ k₂` on `u`
equals `x ↦ k₁(x) ∫ k₂(x - y) u(y) dy`. -/
theorem quantizeSchwartzValue_varConvSymbol_eq {n : ℕ} (k₁ k₂ : 𝓢(CoordinateSpace n, ℝ))
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (varConvSymbol k₁ k₂).coefficient u x =
      (k₁ x : ℂ) * ∫ y : CoordinateSpace n, (k₂ (x - y) : ℂ) * u y ∂volume := by
  have h1 : quantizeSchwartzValue (varConvSymbol k₁ k₂).coefficient u x =
      (k₁ x : ℂ) • quantizeSchwartzValue (freqConvSymbol k₂).coefficient u x := by
    rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def, ← integral_smul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_); dsimp only
    rw [show (varConvSymbol k₁ k₂).coefficient (x, (2 * π) • ζ) (𝓕 u ζ) =
      (k₁ x : ℂ) • (freqConvSymbol k₂).coefficient (x, (2 * π) • ζ) (𝓕 u ζ) by
        simp [varConvSymbol, spatialSchwartzSymbol, smulIdCLM], smul_comm]
  rw [h1, smul_eq_mul, quantizeSchwartzValue_freqConvSymbol_eq k₂ u x]
/-- **Repaired Example 4 tail integral**: squared-kernel tail integral equals
`‖k₁‖_{L²}² * ‖k₂|_{B_rᶜ}‖_{L²}²`. -/
theorem example4_repaired_tail_integral {n : ℕ} (k₁ k₂ : 𝓢(CoordinateSpace n, ℝ)) (r : ℝ) :
    ∫ x : CoordinateSpace n,
        ∫ y in (closedBall x r)ᶜ, (varConvKernel k₁ k₂ (x, y)) ^ 2 ∂volume ∂volume =
      ‖k₁.toLp 2 volume‖ ^ 2 *
        ‖restrictToDomainLp (closedBall (0 : CoordinateSpace n) r)ᶜ (k₂.toLp 2 volume)‖ ^ 2 := by
  have h1 : ‖k₁.toLp 2 volume‖ ^ 2 = ∫ x : CoordinateSpace n, (k₁ x) ^ 2 ∂volume := by
    rw [norm_lp_sq_eq]; exact integral_congr_ae
      ((k₁.coeFn_toLp 2 volume).mono fun _ h ↦ by dsimp only; rw [h])
  have h2 : ‖restrictToDomainLp (closedBall (0 : CoordinateSpace n) r)ᶜ (k₂.toLp 2 volume)‖ ^ 2 =
      ∫ z in (closedBall (0 : CoordinateSpace n) r)ᶜ, (k₂ z) ^ 2 ∂volume := by
    rw [norm_restrictToDomainLp_sq_eq']; exact integral_congr_ae
      ((ae_restrict_of_ae (k₂.coeFn_toLp 2 volume)).mono fun _ h ↦ by dsimp only; rw [h])
  rw [h1, h2]; exact tail_integral_separableKernel_sub_left k₁ k₂ r
/-- Repaired quasilocal decay function `‖k₁‖_{L²} * ‖k₂|_{B_rᶜ}‖_{L²}` for `varConvOp k₁ k₂`. -/
def repairedVarConvDecay {n : ℕ} (k₁ k₂ : 𝓢(CoordinateSpace n, ℝ)) (r : ℝ) : ℝ :=
  ‖k₁.toLp 2 volume‖ *
    ‖restrictToDomainLp (closedBall (0 : CoordinateSpace n) r)ᶜ (k₂.toLp 2 volume)‖
/-- `repairedVarConvDecay k₁ k₂ r` vanishes as `r → ∞`. -/
theorem tendsto_repairedVarConvDecay {n : ℕ} (k₁ k₂ : 𝓢(CoordinateSpace n, ℝ)) :
    Tendsto (repairedVarConvDecay k₁ k₂) atTop (𝓝 0) := by
  have hsq : Tendsto (fun r : ℝ ↦
      ‖restrictToDomainLp (closedBall (0 : CoordinateSpace n) r)ᶜ (k₂.toLp 2 volume)‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [show ∀ r : ℝ,
      ‖restrictToDomainLp (closedBall (0 : CoordinateSpace n) r)ᶜ (k₂.toLp 2 volume)‖ ^ 2 =
        ∫ z : CoordinateSpace n,
          (closedBall (0 : CoordinateSpace n) r)ᶜ.indicator (fun w ↦ (k₂ w) ^ 2) z ∂volume
      from fun r ↦ by
        rw [norm_restrictToDomainLp_sq_eq',
          ← integral_indicator isClosed_closedBall.isOpen_compl.measurableSet]
        refine integral_congr_ae ?_
        filter_upwards [k₂.coeFn_toLp 2 volume] with z hz
        by_cases hm : z ∈ (closedBall (0 : CoordinateSpace n) r)ᶜ <;> simp [hm, hz]]
    rw [← integral_zero (CoordinateSpace n) ℝ]
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ (k₂ z) ^ 2)
      (.of_forall fun r ↦ ((k₂.continuous.pow 2).aestronglyMeasurable.indicator
        isClosed_closedBall.isOpen_compl.measurableSet))
      (.of_forall fun r ↦ .of_forall fun z ↦ by
        by_cases hz : z ∈ (closedBall (0 : CoordinateSpace n) r)ᶜ
        · rw [indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [indicator_of_notMem hz, norm_zero]; exact sq_nonneg _)
      (k₂.memLp 2 volume).integrable_sq (.of_forall fun z ↦ tendsto_const_nhds.congr' <|
        (eventually_ge_atTop ‖z‖).mono fun r hr ↦ by
          dsimp only; rw [indicator_of_notMem (not_not.mpr (by simpa [mem_closedBall] using hr))])
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq; rw [Real.sqrt_zero] at hsqrt
  have hmul := (hsqrt.congr fun r ↦ Real.sqrt_sq (norm_nonneg _)).const_mul ‖k₁.toLp 2 volume‖
  rw [mul_zero] at hmul; exact hmul.congr fun _ ↦ rfl
/-- **Repaired Example 4b (`L²` quasilocality)**: `varConvOp k₁ k₂` is `L²`-quasilocal with decay
`repairedVarConvDecay k₁ k₂`. -/
theorem isL2Quasilocal_varConvOp {n : ℕ} (k₁ k₂ : 𝓢(CoordinateSpace n, ℝ)) :
    IsL2Quasilocal (varConvOp k₁ k₂) (repairedVarConvDecay k₁ k₂) :=
  (isL2Quasilocal_iff _ _).mpr ⟨fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _),
    tendsto_repairedVarConvDecay k₁ k₂, fun u r _ ↦ le_of_sq_le_sq
      ((norm_restrictToDomainLp_exterior_hilbertSchmidtOp_le (memLp_varConvKernel k₁ k₂) u r).trans
        (by rw [example4_repaired_tail_integral k₁ k₂ r, repairedVarConvDecay]
            ring_nf; exact le_rfl))
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg u))⟩
/-- **Repaired Example 4b (`B(H^s, H^{-s})` quasilocality)** for `varConvOp k₁ k₂`. -/
theorem isQuasilocal_l2OpToHsNegCLM_varConvOp {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (k₁ k₂ : 𝓢(CoordinateSpace n, ℝ)) :
    IsQuasilocal hs (l2OpToHsNegCLM (CoordinateSpace n) s (varConvOp k₁ k₂))
      (repairedVarConvDecay k₁ k₂) :=
  isQuasilocal_l2OpToHsNegCLM hs (isL2Quasilocal_varConvOp k₁ k₂)
/-! #### Part 4c: Erratum 3 Compiling Counterexamples -/
/-- Literal Example 4 decay formula `(‖k₁‖_{L²} * ‖k₂|_{B_rᶜ}‖_{L²}) ^ (1 / 2)` from the source. -/
def literalVarConvDecay {n : ℕ} (k₁ k₂ : 𝓢(CoordinateSpace n, ℝ)) (r : ℝ) : ℝ :=
  Real.sqrt (‖k₁.toLp 2 volume‖ *
    ‖restrictToDomainLp (closedBall (0 : CoordinateSpace n) r)ᶜ (k₂.toLp 2 volume)‖)
private theorem norm_smul_schwartz_toLp {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (g : 𝓢(CoordinateSpace n, ℝ)) :
    ‖(C • g).toLp 2 (volume : Measure (CoordinateSpace n))‖ = C * ‖g.toLp 2 volume‖ := by
  rw [show (C • g).toLp 2 (volume : Measure (CoordinateSpace n)) = C • g.toLp 2 volume from
    Lp.ext (by filter_upwards [(C • g).coeFn_toLp 2 volume, Lp.coeFn_smul C (g.toLp 2 volume),
      g.coeFn_toLp 2 volume] with x h1 h2 h3; rw [h1, h2, Pi.smul_apply, h3]; rfl),
    norm_smul, Real.norm_of_nonneg hC]
private theorem nontrivial_coordinateSpace {n : ℕ} [NeZero n] : Nontrivial (CoordinateSpace n) :=
  ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), 0, fun h ↦ by
    have := congrArg (fun v : CoordinateSpace n ↦ v ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) h
    simp at this⟩⟩
/-- **Erratum 3 counterexample (tail integral identity)**: for every `n ≥ 1`, there exist Schwartz
functions `k₁, k₂` whose tail integral strictly exceeds `‖k₁‖_{L²} * ‖k₂|_{B₁ᶜ}‖_{L²}`. -/
theorem erratum3_counterexample_tail_identity {n : ℕ} [NeZero n] :
    ∃ k₁ k₂ : 𝓢(CoordinateSpace n, ℝ),
      ‖k₁.toLp 2 volume‖ *
          ‖restrictToDomainLp (closedBall (0 : CoordinateSpace n) 1)ᶜ (k₂.toLp 2 volume)‖ <
        ∫ x : CoordinateSpace n,
          ∫ y in (closedBall x 1)ᶜ, (varConvKernel k₁ k₂ (x, y)) ^ 2 ∂volume ∂volume := by
  have : Nontrivial (CoordinateSpace n) := nontrivial_coordinateSpace
  set g : 𝓢(CoordinateSpace n, ℝ) := realGaussianSchwartz (CoordinateSpace n)
  have hpos_of_sq : ∀ {x : ℝ}, 0 ≤ x → 0 < x ^ 2 → 0 < x := fun hx hsq ↦
    lt_of_le_of_ne hx (fun h0 ↦ by rw [← h0, zero_pow two_ne_zero] at hsq; linarith)
  have hg1 : 0 < ‖g.toLp 2 volume‖ := hpos_of_sq (norm_nonneg _) <| by
    rw [norm_lp_sq_eq, integral_congr_ae (g := fun x ↦ (Real.exp (-‖x‖ ^ 2)) ^ 2)
      ((g.coeFn_toLp 2 volume).mono fun _ h ↦ by dsimp only; rw [h, realGaussianSchwartz_apply])]
    exact integral_exp_neg_norm_sq_sq_pos
  have hg2 : 0 < ‖restrictToDomainLp (closedBall (0 : CoordinateSpace n) 1)ᶜ
      (g.toLp 2 volume)‖ := hpos_of_sq (norm_nonneg _) <| by
    obtain ⟨e, he⟩ := exists_unit_vec (E := CoordinateSpace n)
    have hsub : ball ((2 : ℝ) • e) (1 / 2) ⊆ (closedBall (0 : CoordinateSpace n) 1)ᶜ := fun z h ↦ by
      have hzd : ‖z - (2 : ℝ) • e‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using h
      have h2e : ‖(2 : ℝ) • e‖ = 2 := by rw [norm_smul, he, mul_one]; norm_num
      have htri : ‖(2 : ℝ) • e‖ ≤ ‖(2 : ℝ) • e - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le ((2 : ℝ) • e - z) z
      rw [norm_sub_rev] at htri
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; linarith
    rw [norm_restrictToDomainLp_sq_eq', integral_congr_ae (g := fun x ↦ (Real.exp (-‖x‖ ^ 2)) ^ 2)
      ((ae_restrict_of_ae (g.coeFn_toLp 2 volume)).mono fun _ h ↦ by
        dsimp only; rw [h, realGaussianSchwartz_apply])]
    refine (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
      memLp_exp_neg_norm_sq.integrable_sq.integrableOn).mpr ?_
    rw [show Function.support (fun x : CoordinateSpace n ↦ (Real.exp (-‖x‖ ^ 2)) ^ 2) =
      Set.univ from Set.ext fun _ ↦ by simp [ne_of_gt (Real.exp_pos _)],
      Measure.restrict_apply_univ]
    exact lt_of_lt_of_le (measure_ball_pos volume ((2 : ℝ) • e) (by norm_num)) (measure_mono hsub)
  set A := ‖g.toLp 2 volume‖ *
    ‖restrictToDomainLp (closedBall (0 : CoordinateSpace n) 1)ᶜ (g.toLp 2 volume)‖
  have hA : 0 < A := mul_pos hg1 hg2
  refine ⟨(2 / A) • g, g, ?_⟩
  rw [example4_repaired_tail_integral _ g 1, norm_smul_schwartz_toLp (div_pos zero_lt_two hA).le g,
    show (2 / A) * ‖g.toLp 2 volume‖ *
      ‖restrictToDomainLp (closedBall (0 : CoordinateSpace n) 1)ᶜ (g.toLp 2 volume)‖ = (2 / A) * A
      by dsimp only [A]; ring,
    show ((2 / A) * ‖g.toLp 2 volume‖) ^ 2 *
      ‖restrictToDomainLp (closedBall (0 : CoordinateSpace n) 1)ᶜ (g.toLp 2 volume)‖ ^ 2 =
      ((2 / A) * A) ^ 2 by dsimp only [A]; ring,
    div_mul_cancel₀ 2 hA.ne']; norm_num
/-- **Erratum 3 counterexample (unsquared decay failure)**: for every `n ≥ 1` and `s ≥ 0`, there
exist Schwartz functions `k₁, k₂` for which `literalVarConvDecay` fails to be a valid decay
function for `varConvOp k₁ k₂` in both `B(L², L²)` and `B(H^s, H^{-s})`. -/
theorem erratum3_counterexample_unsquared_decay {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 ≤ s) :
    ∃ k₁ k₂ : 𝓢(CoordinateSpace n, ℝ),
      ¬ IsL2Quasilocal (varConvOp k₁ k₂) (literalVarConvDecay k₁ k₂) ∧
      ¬ IsQuasilocal hs (l2OpToHsNegCLM (CoordinateSpace n) s (varConvOp k₁ k₂))
          (literalVarConvDecay k₁ k₂) := by
  have : Nontrivial (CoordinateSpace n) := nontrivial_coordinateSpace
  set g : 𝓢(CoordinateSpace n, ℝ) := realGaussianSchwartz (CoordinateSpace n)
  let φ : ContDiffBump (0 : CoordinateSpace n) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let u : RealFracSobolev (CoordinateSpace n) s := ofCompactSupport φ.contDiff φ.hasCompactSupport
  obtain ⟨e, he⟩ := exists_unit_vec (E := CoordinateSpace n)
  set x₀ : CoordinateSpace n := (4 : ℝ) • e
  have hx₀ : ‖x₀‖ = 4 := by rw [norm_smul, he, mul_one]; norm_num
  let ψ : ContDiffBump x₀ :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let v : RealFracSobolev (CoordinateSpace n) s := ofCompactSupport ψ.contDiff ψ.hasCompactSupport
  have hv_mem : v ∈ tildeSubmodule (CoordinateSpace n) s
      (exterior (closedNeighborhood (hsSupport hs u) 1)) :=
    tildeSubmodule_mono (ball_subset_exterior_closedNeighborhood_of_norm (δ₂ := 3 / 2) zero_le_one
        ((hsSupport_ofCompactSupport_subset hs φ.contDiff φ.hasCompactSupport).trans
          (by rw [φ.tsupport_eq])) (by rw [hx₀]; norm_num))
      (ofCompactSupport_mem_tildeSubmodule ψ.contDiff ψ.hasCompactSupport
        (by rw [ψ.tsupport_eq]; exact closedBall_subset_ball (by dsimp only [ψ]; norm_num)))
  set c₀ := l2OpToHsNegCLM (CoordinateSpace n) s (varConvOp g g) u v
  have hc₀ : 0 < c₀ := hilbertSchmidt_bump_pairing_pos (s := s) (memLp_varConvKernel g g)
    (fun _ _ ↦ mul_nonneg (by rw [realGaussianSchwartz_apply]; exact (Real.exp_pos _).le)
      (by rw [realGaussianSchwartz_apply]; exact (Real.exp_pos _).le))
    φ ψ (mul_pos (Real.exp_pos (-25)) (Real.exp_pos (-25))) fun x hx y hy ↦ by
      have hx_d : ‖x - x₀‖ ≤ 1 / 2 := by simpa [ψ, mem_closedBall, dist_eq_norm] using hx
      have hy_le : ‖y‖ ≤ 1 / 2 := by simpa [φ, mem_closedBall, dist_zero_right] using hy
      have hx_tri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
      have hxy : ‖x - y‖ ≤ 5 := by linarith [norm_sub_le x y]
      have hg_le : ∀ w : CoordinateSpace n, ‖w‖ ≤ 5 → Real.exp (-25) ≤ g w := fun w hw ↦ by
        rw [realGaussianSchwartz_apply]; exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg w])
      exact mul_le_mul (hg_le x (by linarith)) (hg_le (x - y) hxy) (Real.exp_pos _).le
        ((Real.exp_pos _).le.trans (hg_le x (by linarith)))
  set K := literalVarConvDecay g g 1 * ‖u‖ * ‖v‖
  have hK_nn : 0 ≤ K :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)) (norm_nonneg v)
  set C := ((K + 1) / c₀) ^ 2; have hC : 0 < C := sq_pos_of_pos (div_pos (by linarith) hc₀)
  have hsmul : varConvOp (C • g) g = C • varConvOp g g := by
    ext1 w; refine Lp.ext ?_
    filter_upwards [hilbertSchmidtOp_ae (memLp_varConvKernel (C • g) g) w,
      Lp.coeFn_smul C (varConvOp g g w),
      hilbertSchmidtOp_ae (memLp_varConvKernel g g) w] with x h1 h2 h3
    change (hilbertSchmidtOp (memLp_varConvKernel (C • g) g) w) x = (C • varConvOp g g w) x
    rw [h1, h2, Pi.smul_apply, show (varConvOp g g w) x = _ from h3, smul_eq_mul,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by
      change (C * g x) * g (x - y) * w y = C * (g x * g (x - y) * w y); ring)
  have hnot_hs : ¬ IsQuasilocal hs (l2OpToHsNegCLM (CoordinateSpace n) s (varConvOp (C • g) g))
      (literalVarConvDecay (C • g) g) := fun hql ↦ by
    have heval := (restrictNegCLM (CoordinateSpace n) s
      (exterior (closedNeighborhood (hsSupport hs u) 1))
      (l2OpToHsNegCLM (CoordinateSpace n) s (varConvOp (C • g) g) u)).le_opNorm ⟨v, hv_mem⟩
    rw [restrictNegCLM_apply_coe, Real.norm_eq_abs] at heval
    have hev := heval.trans (mul_le_mul_of_nonneg_right
      (((isQuasilocal_iff hs _ _).mp hql).2.2 u 1 zero_lt_one) (norm_nonneg v))
    change |l2OpToHsNegCLM (CoordinateSpace n) s (varConvOp (C • g) g) u v| ≤
      literalVarConvDecay (C • g) g 1 * ‖u‖ * ‖v‖ at hev
    rw [show |l2OpToHsNegCLM (CoordinateSpace n) s (varConvOp (C • g) g) u v| = C * c₀ by
          rw [hsmul, map_smul, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
            smul_eq_mul, abs_of_pos (mul_pos hC hc₀)],
      show literalVarConvDecay (C • g) g 1 = Real.sqrt C * literalVarConvDecay g g 1 by
          rw [literalVarConvDecay, literalVarConvDecay,
            norm_smul_schwartz_toLp hC.le g, mul_assoc, Real.sqrt_mul hC.le],
      show Real.sqrt C * literalVarConvDecay g g 1 * ‖u‖ * ‖v‖ = Real.sqrt C * K by
          dsimp only [K]; ring] at hev
    have hC_sq : C = Real.sqrt C * Real.sqrt C := (Real.mul_self_sqrt hC.le).symm
    have hlin : Real.sqrt C * c₀ ≤ K := by
      have : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC; nlinarith
    rw [show Real.sqrt C = (K + 1) / c₀ from Real.sqrt_sq (div_pos (by linarith) hc₀).le,
      div_mul_cancel₀ (K + 1) hc₀.ne'] at hlin; linarith
  exact ⟨C • g, g, fun hl2 ↦ hnot_hs (isQuasilocal_l2OpToHsNegCLM hs hl2), hnot_hs⟩

end Example4AndErratum3

end Papers.arxiv_2110_11063
