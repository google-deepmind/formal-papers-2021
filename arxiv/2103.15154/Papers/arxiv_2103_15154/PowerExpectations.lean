module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v8), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_15154.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

/-!
# Active RIS Power-Domain Expectations

Formalizes the probabilistic derivations of the active RIS power expressions:
1. single-element power-domain model validation `scalar_activeRIS_power_eq` (Eq. (35));
2. MU-MISO base-station transmit power expectation `integral_bsPower_eq` and
   `integral_bsPower_eq_properComplex` (Eq. (10a));
3. active RIS reflect power expectation `integral_risPower_eq` and
   `integral_risPower_eq_properComplex` (Eq. (10b)).

## Main declarations

* `scalar_activeRIS_power_eq`
* `integral_bsPower_eq`, `integral_bsPower_eq_properComplex`
* `integral_risPower_eq`, `integral_risPower_eq_properComplex`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section IV-A: power expectations Eqs. (10a)-(10b).
* Section VII-A: single-element power decomposition Eq. (35).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

private lemma complex_norm_add_sq (u y : ℂ) :
    ‖u + y‖ ^ 2 = ‖u‖ ^ 2 + ‖y‖ ^ 2 + 2 * (u * star y).re := by
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]

private lemma integral_re_mul_star_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : Ω → ℂ} (ha : MemLp a 2 P) (hb : MemLp b 2 P)
    (hab : IndepFun a b P) (hb0 : ∫ ω, b ω ∂P = 0) :
    ∫ ω, (a ω * star (b ω)).re ∂P = 0 := by
  have hint : Integrable (fun ω ↦ a ω * star (b ω)) P := ha.integrable_mul hb.star
  have hind : IndepFun a (fun ω ↦ star (b ω)) P :=
    hab.comp measurable_id continuous_star.measurable
  have hmul := hind.integral_fun_mul_eq_mul_integral ha.aestronglyMeasurable
    hb.star.aestronglyMeasurable
  have hstar_int : ∫ ω, star (b ω) ∂P = 0 := by
    change ∫ ω, (Complex.conjCLE : ℂ →L[ℝ] ℂ) (b ω) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ (hb.integrable one_le_two), hb0, map_zero]
  have hzero : ∫ ω, a ω * star (b ω) ∂P = 0 := by
    rw [hmul, hstar_int, mul_zero]
  change ∫ ω, Complex.reCLM (a ω * star (b ω)) ∂P = 0
  rw [Complex.reCLM.integral_comp_comm hint, hzero, map_zero]

/-- Power-domain decomposition `E[‖y‖^2] = p^2 E[‖x‖^2] + p^2 E[‖v‖^2] + E[‖n_s‖^2]` for a
single active RIS element `y = p e^{j θ} (x + v) + n_s` under independent zero-mean noise. -/
theorem scalar_activeRIS_power_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x v ns : Ω → ℂ}
    (hx : MemLp x 2 P) (hv : MemLp v 2 P) (hns : MemLp ns 2 P)
    (hxv : IndepFun x v P) (hxns : IndepFun x ns P) (hvns : IndepFun v ns P)
    (hmean_v : ∫ ω, v ω ∂P = 0) (hmean_ns : ∫ ω, ns ω ∂P = 0)
    (p θ : ℝ) :
    ∫ ω, ‖(p : ℂ) * Complex.exp (Complex.I * θ) * (x ω + v ω) + ns ω‖ ^ 2 ∂P =
      p ^ 2 * (∫ ω, ‖x ω‖ ^ 2 ∂P) + p ^ 2 * (∫ ω, ‖v ω‖ ^ 2 ∂P) +
        (∫ ω, ‖ns ω‖ ^ 2 ∂P) := by
  set c : ℂ := (p : ℂ) * Complex.exp (Complex.I * θ)
  have hc_norm : ‖c‖ = |p| := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (Complex.I),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hc_sq : ‖c‖ ^ 2 = p ^ 2 := by rw [hc_norm, sq_abs]
  have hx_int : Integrable (fun ω ↦ ‖x ω‖ ^ 2) P := hx.norm.integrable_sq
  have hv_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P := hv.norm.integrable_sq
  have hns_int : Integrable (fun ω ↦ ‖ns ω‖ ^ 2) P := hns.norm.integrable_sq
  have hxv_int : Integrable (fun ω ↦ (x ω * star (v ω)).re) P :=
    (hx.integrable_mul hv.star).re
  have hxns_int : Integrable (fun ω ↦ (c * x ω * star (ns ω)).re) P :=
    ((hx.const_mul c).integrable_mul hns.star).re
  have hvns_int : Integrable (fun ω ↦ (c * v ω * star (ns ω)).re) P :=
    ((hv.const_mul c).integrable_mul hns.star).re
  have hexpand (ω : Ω) :
      ‖c * (x ω + v ω) + ns ω‖ ^ 2 =
        p ^ 2 * ‖x ω‖ ^ 2 + p ^ 2 * ‖v ω‖ ^ 2 + ‖ns ω‖ ^ 2 +
          2 * p ^ 2 * (x ω * star (v ω)).re +
          2 * (c * x ω * star (ns ω)).re + 2 * (c * v ω * star (ns ω)).re := by
    have hcstar : c * star c = (p ^ 2 : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_sq,
        Complex.ofReal_pow]
    have hre1 : (c * x ω * star (c * v ω)).re = p ^ 2 * (x ω * star (v ω)).re := by
      have hcomm : c * x ω * star (c * v ω) = (c * star c) * (x ω * star (v ω)) := by
        rw [star_mul']; ring
      rw [hcomm, hcstar, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [mul_add, complex_norm_add_sq, complex_norm_add_sq, norm_mul, mul_pow, hc_sq,
      norm_mul, mul_pow, hc_sq, hre1, add_mul, Complex.add_re]
    ring
  simp_rw [hexpand]
  have hi1 : Integrable (fun ω ↦ p ^ 2 * ‖x ω‖ ^ 2 + p ^ 2 * ‖v ω‖ ^ 2) P :=
    (hx_int.const_mul (p ^ 2)).add (hv_int.const_mul (p ^ 2))
  have hi2 : Integrable
      (fun ω ↦ p ^ 2 * ‖x ω‖ ^ 2 + p ^ 2 * ‖v ω‖ ^ 2 + ‖ns ω‖ ^ 2) P :=
    hi1.add hns_int
  have hi3 : Integrable
      (fun ω ↦ p ^ 2 * ‖x ω‖ ^ 2 + p ^ 2 * ‖v ω‖ ^ 2 + ‖ns ω‖ ^ 2 +
        2 * p ^ 2 * (x ω * star (v ω)).re) P :=
    hi2.add (hxv_int.const_mul (2 * p ^ 2))
  have hi4 : Integrable
      (fun ω ↦ p ^ 2 * ‖x ω‖ ^ 2 + p ^ 2 * ‖v ω‖ ^ 2 + ‖ns ω‖ ^ 2 +
        2 * p ^ 2 * (x ω * star (v ω)).re + 2 * (c * x ω * star (ns ω)).re) P :=
    hi3.add (hxns_int.const_mul 2)
  rw [integral_add hi4 (hvns_int.const_mul 2), integral_add hi3 (hxns_int.const_mul 2),
    integral_add hi2 (hxv_int.const_mul (2 * p ^ 2)), integral_add hi1 hns_int,
    integral_add (hx_int.const_mul (p ^ 2)) (hv_int.const_mul (p ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  rw [integral_re_mul_star_eq_zero hx hv hxv hmean_v,
    integral_re_mul_star_eq_zero (hx.const_mul c) hns
      (hxns.comp (measurable_const_mul c) measurable_id) hmean_ns,
    integral_re_mul_star_eq_zero (hv.const_mul c) hns
      (hvns.comp (measurable_const_mul c) measurable_id) hmean_ns]
  ring

private lemma integral_vecNormSq_linear_of_cov {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {s : Ω → ι → ℂ}
    (hs_lp : ∀ k, MemLp (fun ω ↦ s ω k) 2 P)
    (hs_cov : ∀ i j, ∫ ω, s ω i * star (s ω j) ∂P = if i = j then 1 else 0)
    {κ : Type*} [Fintype κ] (u : ι → κ → ℂ) :
    ∫ ω, vecNormSq (∑ k, s ω k • u k) ∂P = ∑ k, vecNormSq (u k) := by
  have hmul_int (i j : ι) : Integrable (fun ω ↦ s ω i * star (s ω j)) P :=
    (hs_lp i).integrable_mul (hs_lp j).star
  have hmul_val (i j : ι) : ∫ ω, s ω i * star (s ω j) ∂P = (1 : Matrix ι ι ℂ) i j := by
    rw [hs_cov i j, Matrix.one_apply]
  have hcoord (m : κ) :
      ∫ ω, ‖∑ k, s ω k * u k m‖ ^ 2 ∂P = ∑ k, ‖u k m‖ ^ 2 := by
    have hre_eq (ω : Ω) :
        ‖∑ k, s ω k * u k m‖ ^ 2 =
          (∑ i, ∑ j, (u i m * star (u j m)) * (s ω i * star (s ω j))).re := by
      have hsq : ((‖∑ k, s ω k * u k m‖ ^ 2 : ℝ) : ℂ) =
          (∑ i, s ω i * u i m) * star (∑ j, s ω j * u j m) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hre := congrArg Complex.re hsq
      rw [Complex.ofReal_re] at hre
      rw [hre, Finset.sum_mul]
      simp only [star_sum, star_mul', Finset.mul_sum]
      have hcomm : ∑ i, ∑ j, (s ω i * u i m) * (star (s ω j) * star (u j m)) =
          ∑ i, ∑ j, (u i m * star (u j m)) * (s ω i * star (s ω j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomm, Complex.re_sum]
    have hint_sum : Integrable
        (fun ω ↦ ∑ i, ∑ j, (u i m * star (u j m)) * (s ω i * star (s ω j))) P :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hmul_int i j).const_mul _
    simp_rw [hre_eq]
    change (∫ ω, Complex.reCLM
      (∑ i, ∑ j, (u i m * star (u j m)) * (s ω i * star (s ω j))) ∂P) = ∑ k, ‖u k m‖ ^ 2
    rw [Complex.reCLM.integral_comp_comm hint_sum, Complex.reCLM_apply,
      integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (hmul_int i j).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ ↦ (hmul_int _ j).const_mul _,
      integral_const_mul, hmul_val]
    have hinner (i : ι) :
        ∑ j : ι, (u i m * star (u j m)) * (1 : Matrix ι ι ℂ) i j = u i m * star (u i m) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Matrix.one_apply_ne hji.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hint_m (m : κ) : Integrable (fun ω ↦ ‖(∑ k, s ω k • u k) m‖ ^ 2) P := by
    have hmem_m : MemLp (fun ω ↦ ∑ k, s ω k * u k m) 2 P :=
      memLp_finsetSum _ fun k _ ↦ (hs_lp k).mul_const (u k m)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hmem_m.norm.integrable_sq
  simp only [vecNormSq_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun m _ ↦
    by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hint_m m]
  simp_rw [hcoord]
  exact Finset.sum_comm

private lemma properComplex_memLp_and_cov {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {s : Ω → ι → ℂ}
    (hs : HasLaw s (properComplexGaussianMeasure (0 : ι → ℂ) 1) P) :
    (∀ k, MemLp (fun ω ↦ s ω k) 2 P) ∧
      (∀ i j, ∫ ω, s ω i * star (s ω j) ∂P = if i = j then 1 else 0) := by
  refine ⟨fun k ↦ hs.memLp_comp (memLp_apply_properComplexGaussianMeasure 0 1 k 2 (by simp)),
    fun i j ↦ ?_⟩
  have hmap := hs.integral_comp (f := fun z : ι → ℂ ↦ z i * star (z j))
    (by fun_prop : Continuous fun z : ι → ℂ ↦ z i * star (z j)).aestronglyMeasurable
  have hint := integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : ι → ℂ) (Matrix.PosSemidef.one (n := ι) (R := ℂ)) i j
  simp only [Pi.zero_apply, sub_zero] at hint
  exact (hmap.trans hint).trans Matrix.one_apply

/-- Probabilistic derivation of BS transmit power `P_BS` for uncorrelated unit-power symbols
satisfying `E[s sᴴ] = I_K`. -/
theorem integral_bsPower_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ) {s : Ω → Fin sys.K → ℂ}
    (hs_lp : ∀ k, MemLp (fun ω ↦ s ω k) 2 P)
    (hs_cov : ∀ i j, ∫ ω, s ω i * star (s ω j) ∂P = if i = j then 1 else 0) :
    ∫ ω, vecNormSq (∑ k, s ω k • w k) ∂P = bsPower sys w := by
  rw [bsPower_apply]
  exact integral_vecNormSq_linear_of_cov hs_lp hs_cov w

/-- Specialization of `integral_bsPower_eq` to circularly symmetric Gaussian signaling
`s ~ CN(0, I_K)`. -/
theorem integral_bsPower_eq_properComplex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ) {s : Ω → Fin sys.K → ℂ}
    (hs : HasLaw s (properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1) P) :
    ∫ ω, vecNormSq (∑ k, s ω k • w k) ∂P = bsPower sys w :=
  let h := properComplex_memLp_and_cov hs
  integral_bsPower_eq sys w h.1 h.2

private lemma integral_coord_zero_of_properComplex_zero {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {v : Ω → ι → ℂ} {σvsq : ℝ}
    (hv : HasLaw v (properComplexGaussianMeasure (0 : ι → ℂ)
      ((σvsq : ℂ) • (1 : Matrix ι ι ℂ))) P) (j : ι) :
    ∫ ω, v ω j ∂P = 0 := by
  have hmap := hv.integral_comp (f := fun z : ι → ℂ ↦ z j)
    (memLp_apply_properComplexGaussianMeasure 0 _ j 1 (by simp)).aestronglyMeasurable
  have hid_int : Integrable (id : (ι → ℂ) → (ι → ℂ))
      (properComplexGaussianMeasure (0 : ι → ℂ) ((σvsq : ℂ) • 1)) :=
    (IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
  have hproj := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ι ↦ ℂ) j).integral_comp_comm hid_int
  have hid_val := integral_id_properComplexGaussianMeasure
    (0 : ι → ℂ) ((σvsq : ℂ) • 1)
  change ∫ ω, ((fun z : ι → ℂ ↦ z j) ∘ v) ω ∂P = 0
  rw [hmap]
  change ∫ z : ι → ℂ, (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ι ↦ ℂ) j) (id z) ∂properComplexGaussianMeasure 0
      ((σvsq : ℂ) • 1) = 0
  rw [hproj, show (∫ z : ι → ℂ, id z ∂properComplexGaussianMeasure 0
    ((σvsq : ℂ) • 1)) = 0 from hid_val]
  simp

private lemma integral_matrix_mulVec_noise_power {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Ψ : Matrix (Fin N) (Fin N) ℂ) {v : Ω → Fin N → ℂ} {σvsq : ℝ}
    (hσv : 0 ≤ σvsq)
    (hv : HasLaw v (properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((σvsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) P) :
    ∫ ω, vecNormSq (Ψ *ᵥ v ω) ∂P = frobNormSq Ψ * σvsq := by
  have hC : ((σvsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
    simpa [Complex.real_smul] using Matrix.PosSemidef.one.smul hσv
  have hmem_v (n : Fin N) : MemLp (fun ω ↦ v ω n) 2 P :=
    hv.memLp_comp (memLp_apply_properComplexGaussianMeasure 0 _ n 2 (by simp))
  have hmem_noise (n : Fin N) : MemLp (fun ω ↦ (Ψ *ᵥ v ω) n) 2 P := by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ ↦ (hmem_v j).const_mul _
  have hmul_int (i j : Fin N) : Integrable (fun ω ↦ v ω i * star (v ω j)) P :=
    (hmem_v i).integrable_mul (hmem_v j).star
  have hmul_val (i j : Fin N) :
      ∫ ω, v ω i * star (v ω j) ∂P =
        ((σvsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j := by
    have hmap := hv.integral_comp (f := fun z : Fin N → ℂ ↦ z i * star (z j))
      (by fun_prop : Continuous fun z : Fin N → ℂ ↦ z i * star (z j)).aestronglyMeasurable
    have hint := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin N → ℂ) hC i j
    simp only [Pi.zero_apply, sub_zero] at hint
    exact hmap.trans hint
  have hcoord (i : Fin N) :
      ∫ ω, ‖(Ψ *ᵥ v ω) i‖ ^ 2 ∂P = (∑ j, ‖Ψ i j‖ ^ 2) * σvsq := by
    have hre_eq (ω : Ω) :
        ‖(Ψ *ᵥ v ω) i‖ ^ 2 =
          (∑ j, ∑ l, (Ψ i j * star (Ψ i l)) * (v ω j * star (v ω l))).re := by
      have hsq : ((‖(Ψ *ᵥ v ω) i‖ ^ 2 : ℝ) : ℂ) =
          (∑ j, Ψ i j * v ω j) * star (∑ l, Ψ i l * v ω l) := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hre := congrArg Complex.re hsq
      rw [Complex.ofReal_re] at hre
      rw [hre, Finset.sum_mul]
      simp only [star_sum, star_mul', Finset.mul_sum]
      have hcomm : ∑ j, ∑ l, (Ψ i j * v ω j) * (star (Ψ i l) * star (v ω l)) =
          ∑ j, ∑ l, (Ψ i j * star (Ψ i l)) * (v ω j * star (v ω l)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hcomm, Complex.re_sum]
    have hint_sum : Integrable
        (fun ω ↦ ∑ j, ∑ l, (Ψ i j * star (Ψ i l)) * (v ω j * star (v ω l))) P :=
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦
        (hmul_int j l).const_mul _
    simp_rw [hre_eq]
    change (∫ ω, Complex.reCLM
      (∑ j, ∑ l, (Ψ i j * star (Ψ i l)) * (v ω j * star (v ω l))) ∂P) =
      (∑ j, ‖Ψ i j‖ ^ 2) * σvsq
    rw [Complex.reCLM.integral_comp_comm hint_sum, Complex.reCLM_apply,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦
        (hmul_int j l).const_mul _]
    simp_rw [integral_finsetSum _ fun l _ ↦ (hmul_int _ l).const_mul _, integral_const_mul,
      hmul_val]
    have hinner (j : Fin N) :
        ∑ l : Fin N, (Ψ i j * star (Ψ i l)) *
          ((σvsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) j l =
          (Ψ i j * star (Ψ i j)) * (σvsq : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [Matrix.one_apply_ne hlj.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    simp_rw [hinner, Complex.re_sum, Complex.star_def, Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Finset.sum_mul]
  rw [vecNormSq_def, integral_finsetSum _ fun i _ ↦ (hmem_noise i).norm.integrable_sq]
  simp_rw [hcoord]
  rw [← Finset.sum_mul, frobNormSq_apply]

/-- Probabilistic derivation of active RIS reflect power `P_A` for uncorrelated unit-power
symbols (`E[s sᴴ] = I_K`) and independent noise `v ~ CN(0, σ_v^2 I_N)`. -/
theorem integral_risPower_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) {s : Ω → Fin sys.K → ℂ} {v : Ω → Fin sys.N → ℂ}
    (hs_lp : ∀ k, MemLp (fun ω ↦ s ω k) 2 P)
    (hs_cov : ∀ i j, ∫ ω, s ω i * star (s ω j) ∂P = if i = j then 1 else 0)
    (hv : HasLaw v (properComplexGaussianMeasure (0 : Fin sys.N → ℂ)
      ((sys.σvsq : ℂ) • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ))) P)
    (hsv : IndepFun s v P) :
    ∫ ω, vecNormSq (Ψ *ᵥ (sys.G *ᵥ (∑ k, s ω k • w k) + v ω)) ∂P = risPower sys Ψ w := by
  have hlin (ω : Ω) :
      Ψ *ᵥ (sys.G *ᵥ (∑ k, s ω k • w k) + v ω) =
        (∑ k, s ω k • (Ψ *ᵥ (sys.G *ᵥ w k))) + Ψ *ᵥ v ω := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  have hmem_v (n : Fin sys.N) : MemLp (fun ω ↦ v ω n) 2 P :=
    hv.memLp_comp (memLp_apply_properComplexGaussianMeasure 0 _ n 2 (by simp))
  have hmem_sig (n : Fin sys.N) :
      MemLp (fun ω ↦ (∑ k, s ω k • (Ψ *ᵥ (sys.G *ᵥ w k))) n) 2 P := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact memLp_finsetSum _ fun k _ ↦ (hs_lp k).mul_const _
  have hmem_noise (n : Fin sys.N) : MemLp (fun ω ↦ (Ψ *ᵥ v ω) n) 2 P := by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ ↦ (hmem_v j).const_mul _
  have hind_coord (n : Fin sys.N) :
      IndepFun (fun ω ↦ (∑ k, s ω k • (Ψ *ᵥ (sys.G *ᵥ w k))) n)
        (fun ω ↦ (Ψ *ᵥ v ω) n) P :=
    hsv.comp
      (by fun_prop : Measurable fun z : Fin sys.K → ℂ ↦ (∑ k, z k • (Ψ *ᵥ (sys.G *ᵥ w k))) n)
      (by fun_prop : Measurable fun z : Fin sys.N → ℂ ↦ (Ψ *ᵥ z) n)
  have hmean_noise_zero (n : Fin sys.N) : ∫ ω, (Ψ *ᵥ v ω) n ∂P = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum _ fun j _ ↦ ((hmem_v j).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, integral_coord_zero_of_properComplex_zero hv j, mul_zero]
  have hcross_zero (n : Fin sys.N) :
      ∫ ω, ((∑ k, s ω k • (Ψ *ᵥ (sys.G *ᵥ w k))) n * star ((Ψ *ᵥ v ω) n)).re ∂P = 0 :=
    integral_re_mul_star_eq_zero (hmem_sig n) (hmem_noise n) (hind_coord n)
      (hmean_noise_zero n)
  have hnoise_pow := integral_matrix_mulVec_noise_power Ψ sys.hσvsq.le hv
  have hsig_pow :
      ∫ ω, vecNormSq (∑ k, s ω k • (Ψ *ᵥ (sys.G *ᵥ w k))) ∂P =
        ∑ k, vecNormSq (Ψ *ᵥ (sys.G *ᵥ w k)) :=
    integral_vecNormSq_linear_of_cov hs_lp hs_cov fun k ↦ Ψ *ᵥ (sys.G *ᵥ w k)
  have hsplit (ω : Ω) :
      vecNormSq (Ψ *ᵥ (sys.G *ᵥ (∑ k, s ω k • w k) + v ω)) =
        vecNormSq (∑ k, s ω k • (Ψ *ᵥ (sys.G *ᵥ w k))) + vecNormSq (Ψ *ᵥ v ω) +
          2 * ∑ n, ((∑ k, s ω k • (Ψ *ᵥ (sys.G *ᵥ w k))) n * star ((Ψ *ᵥ v ω) n)).re := by
    rw [hlin ω, vecNormSq_apply, vecNormSq_apply, vecNormSq_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Pi.add_apply, complex_norm_add_sq]
  have hint_sig : Integrable (fun ω ↦ vecNormSq (∑ k, s ω k • (Ψ *ᵥ (sys.G *ᵥ w k)))) P := by
    simpa [vecNormSq_apply] using integrable_finsetSum _ fun n _ ↦ (hmem_sig n).norm.integrable_sq
  have hint_noise : Integrable (fun ω ↦ vecNormSq (Ψ *ᵥ v ω)) P := by
    simpa [vecNormSq_apply] using integrable_finsetSum _ fun n _ ↦ (hmem_noise n).norm.integrable_sq
  have hint_sig_noise :
      Integrable (fun ω ↦ vecNormSq (∑ k, s ω k • (Ψ *ᵥ (sys.G *ᵥ w k))) +
        vecNormSq (Ψ *ᵥ v ω)) P :=
    hint_sig.add hint_noise
  have hint_cn (n : Fin sys.N) :
      Integrable (fun ω ↦ ((∑ k, s ω k • (Ψ *ᵥ (sys.G *ᵥ w k))) n * star ((Ψ *ᵥ v ω) n)).re) P :=
    ((hmem_sig n).integrable_mul (hmem_noise n).star).re
  have hint_cross : Integrable
      (fun ω ↦ 2 * ∑ n, ((∑ k, s ω k • (Ψ *ᵥ (sys.G *ᵥ w k))) n * star ((Ψ *ᵥ v ω) n)).re) P :=
    (integrable_finsetSum _ fun n _ ↦ hint_cn n).const_mul 2
  simp_rw [hsplit]
  rw [integral_add hint_sig_noise hint_cross, integral_add hint_sig hint_noise,
    integral_const_mul, integral_finsetSum _ fun n _ ↦ hint_cn n]
  simp_rw [hcross_zero]
  rw [Finset.sum_const_zero, mul_zero, add_zero, hsig_pow, hnoise_pow, risPower_apply]

/-- Specialization of `integral_risPower_eq` to circularly symmetric Gaussian signaling
`s ~ CN(0, I_K)`. -/
theorem integral_risPower_eq_properComplex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) {s : Ω → Fin sys.K → ℂ} {v : Ω → Fin sys.N → ℂ}
    (hs : HasLaw s (properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1) P)
    (hv : HasLaw v (properComplexGaussianMeasure (0 : Fin sys.N → ℂ)
      ((sys.σvsq : ℂ) • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ))) P)
    (hsv : IndepFun s v P) :
    ∫ ω, vecNormSq (Ψ *ᵥ (sys.G *ᵥ (∑ k, s ω k • w k) + v ω)) ∂P = risPower sys Ψ w :=
  let h := properComplex_memLp_and_cov hs
  integral_risPower_eq sys Ψ w h.1 h.2 hv hsv

end Papers.arxiv_2103_15154
