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

public import Papers.arxiv_2101_08766.DiscreteTimeReversal

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reusable Finite-Dimensional Gaussian and Berezin Witness Helpers

Dimension-polymorphic Berezin–Lebesgue admissibility and Gaussian moment lemmas over `Fin K → ℝ`
supporting the unconditional non-vacuity witnesses in `WardIdentitiesTimeReversal`,
`CorrelatedNoise`, and `LatticeKPZ`:

1. `shear0_integral_eq`: volume-preserving coordinate-0 shear invariance on `Fin (n + 1) → ℝ`.
2. `diag_cexp_k_int`, `diag_k_affine_int`, `poly_cexp_quad_int`: closed-form Gaussian `k`-moments
   and `h`-integrability for diagonal diffusion `Matrix.diagonal d`.
3. `hibp_const_mul_h_diag`, `kibp_const_adj`, `kibp_const_susy`, `adj_int_scalar_diag`,
   `adj_int_hat_diag`, `adj_int_grass_diag`, `brst_const_mat_diag`: generic `IsHIBPAdmissible`,
   `IsKIBPAdmissible`, `Integrable`, and BRST Ward identity instantiators for linear fields.
-/

public section

open scoped Matrix
open MeasureTheory Superalgebra

namespace Papers.arxiv_2101_08766

section GaussianWitnessHelpers

private lemma measurePreserving_prod_shear {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {c : α → ℝ} (hc : Measurable c) :
    MeasurePreserving (fun p : ℝ × α ↦ (p.1 + c p.2, p.2)) (volume.prod μ) (volume.prod μ) where
  measurable := (measurable_fst.add (hc.comp measurable_snd)).prodMk measurable_snd
  map_eq := by
    let f : ℝ × α → ℝ × α := fun p ↦ (p.1 + c p.2, p.2)
    have hf : Measurable f := (measurable_fst.add (hc.comp measurable_snd)).prodMk measurable_snd
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hf (hs.prod ht), Measure.prod_apply_symm (hf (hs.prod ht))]
    have hslice (a : α) : volume ((fun x : ℝ ↦ (x, a)) ⁻¹' (f ⁻¹' (s ×ˢ t))) =
        t.indicator (fun _ ↦ volume s) a := by
      by_cases hat : a ∈ t
      · simp only [Set.indicator_of_mem hat]
        have hpre : (fun x : ℝ ↦ (x, a)) ⁻¹' (f ⁻¹' (s ×ˢ t)) =
            (fun x : ℝ ↦ x + c a) ⁻¹' s := by
          ext x; simp [f, hat]
        rw [hpre]
        exact measure_preimage_add_right volume (c a) s
      · simp only [Set.indicator_of_notMem hat]
        have hpre : (fun x : ℝ ↦ (x, a)) ⁻¹' (f ⁻¹' (s ×ˢ t)) = ∅ := by
          ext x; simp [f, hat]
        rw [hpre, measure_empty]
    simp_rw [hslice, lintegral_indicator ht, setLIntegral_const]

/-- Invariance of Bochner integrals on `Fin (n + 1) → ℝ` under a shear of coordinate `0` by any
measurable function `c` of the remaining coordinates `Fin.tail v`. -/
theorem shear0_integral_eq {n : ℕ} {c : (Fin n → ℝ) → ℝ} (hc : Measurable c)
    {f : (Fin (n + 1) → ℝ) → ℂ} (hf : Integrable f) :
    (∫ v : Fin (n + 1) → ℝ, f (Function.update v 0 (v 0 + c (Fin.tail v)))) =
      ∫ v : Fin (n + 1) → ℝ, f v := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have he : MeasurePreserving (⇑e) (volume.prod (volume : Measure (Fin n → ℝ))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hsh := measurePreserving_prod_shear (volume : Measure (Fin n → ℝ)) hc
  have hcomp : MeasurePreserving (fun p : ℝ × (Fin n → ℝ) ↦ e (p.1 + c p.2, p.2))
      (volume.prod (volume : Measure (Fin n → ℝ))) volume := he.comp hsh
  have heq_f : (fun v : Fin (n + 1) → ℝ ↦ f (Function.update v 0 (v 0 + c (Fin.tail v)))) ∘ ⇑e =
      fun p : ℝ × (Fin n → ℝ) ↦ f (e (p.1 + c p.2, p.2)) := by
    ext p
    have hupd : Function.update (e p) 0 (e p 0 + c (Fin.tail (e p))) = e (p.1 + c p.2, p.2) := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
    exact congrArg f hupd
  rw [← he.integral_comp' (g := fun v ↦ f (Function.update v 0 (v 0 + c (Fin.tail v))))]
  change (∫ x : ℝ × (Fin n → ℝ),
      ((fun v ↦ f (Function.update v 0 (v 0 + c (Fin.tail v)))) ∘ ⇑e) x ∂volume.prod volume) = _
  rw [heq_f]
  have hf_map : AEStronglyMeasurable f (Measure.map (fun p : ℝ × (Fin n → ℝ) ↦
      e (p.1 + c p.2, p.2)) (volume.prod volume)) := by
    rw [hcomp.map_eq]; exact hf.aestronglyMeasurable
  rw [← integral_map hcomp.measurable.aemeasurable hf_map, hcomp.map_eq]

private lemma continuous_sum_of {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem sum_abs_sq_le_card {K : ℕ} (v : Fin K → ℝ) :
    (∑ q : Fin K, |v q|) ^ 2 ≤ (K : ℝ) * ∑ q : Fin K, (v q) ^ 2 := by
  have h1 : 2 * (∑ q : Fin K, |v q|) ^ 2 ≤ 2 * (K : ℝ) * ∑ q : Fin K, (v q) ^ 2 := by
    have hbd : ∑ p : Fin K, ∑ q : Fin K, 2 * |v p| * |v q| ≤
        ∑ p : Fin K, ∑ q : Fin K, ((v p) ^ 2 + (v q) ^ 2) := by
      refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
      rw [← sq_abs (v p), ← sq_abs (v q)]
      nlinarith [sq_nonneg (|v p| - |v q|)]
    have hl : ∑ p : Fin K, ∑ q : Fin K, 2 * |v p| * |v q| = 2 * (∑ q : Fin K, |v q|) ^ 2 := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hr : ∑ p : Fin K, ∑ q : Fin K, ((v p) ^ 2 + (v q) ^ 2) =
        2 * (K : ℝ) * ∑ q : Fin K, (v q) ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    linarith
  linarith

theorem diag_pos_quad {K : ℕ} {d : Fin K → ℝ} {dmin : ℝ} (hd : ∀ p, dmin ≤ d p)
    (v : Fin K → ℝ) :
    dmin * ∑ p : Fin K, (v p) ^ 2 ≤
      ∑ p : Fin K, ∑ q : Fin K, (Matrix.diagonal d p q : ℝ) * v p * v q := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Finset.sum_eq_single p]
  · simp only [Matrix.diagonal_apply_eq]
    nlinarith [hd p, sq_nonneg (v p)]
  · intro q _ hq; simp [Matrix.diagonal_apply_ne _ hq.symm]
  · intro h'; exact (h' (Finset.mem_univ p)).elim

theorem diag_cexp_k_int {K : ℕ} {d : Fin K → ℝ} (hd : ∀ p, 0 < d p) {T : ℝ} (hT : 0 < T)
    (η : (Fin K → ℝ) → Fin K → ℝ) (h : Fin K → ℝ) :
    (∫ k : Fin K → ℝ, Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η h k)) =
      (∏ p : Fin K, (Real.pi / ((T : ℂ) * (d p : ℂ))) ^ (1 / 2 : ℂ)) *
        Complex.exp (-∑ p : Fin K, (η h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ))) := by
  have heq (k : Fin K → ℝ) : Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η h k) =
      Complex.exp (-∑ p : Fin K, ((T : ℂ) * (d p : ℂ)) * (k p : ℂ) ^ 2 +
        ∑ p : Fin K, (-Complex.I * (η h p : ℂ)) * (k p : ℂ)) := by
    rw [neg_corrSusyBos_diag]
  simp_rw [heq]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun p ↦ (T : ℂ) * (d p : ℂ))
      (fun p ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]; exact mul_pos hT (hd p))
      (fun p ↦ -Complex.I * (η h p : ℂ)),
    Finset.prod_mul_distrib]
  congr 1
  rw [← Complex.exp_sum]; congr 1; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_pow, neg_sq, Complex.I_sq]; ring

theorem diag_k_affine_int {K : ℕ} {d : Fin K → ℝ} (hd : ∀ p, 0 < d p) {T : ℝ} (hT : 0 < T)
    (η : (Fin K → ℝ) → Fin K → ℝ) (h : Fin K → ℝ) (a : ℂ) (b : Fin K → ℂ) :
    Integrable (fun k : Fin K → ℝ ↦
      (a + ∑ q : Fin K, b q * (k q : ℂ)) *
        Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η h k)) ∧
    (∫ k : Fin K → ℝ,
      (a + ∑ q : Fin K, b q * (k q : ℂ)) *
        Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η h k)) =
      (∏ p : Fin K, (Real.pi / ((T : ℂ) * (d p : ℂ))) ^ (1 / 2 : ℂ)) *
        (a - Complex.I / (2 * (T : ℂ)) *
          ∑ q : Fin K, b q * (η h q : ℂ) / (d q : ℂ)) *
        Complex.exp (-∑ p : Fin K, (η h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ))) := by
  let G : (Fin K → ℝ) → ℂ := fun k ↦ Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η h k)
  have hG_eq (k : Fin K → ℝ) : G k = Complex.exp
      (-∑ p : Fin K, ((T : ℂ) * (d p : ℂ)) * (k p : ℂ) ^ 2 +
        ∑ p : Fin K, (-Complex.I * (η h p : ℂ)) * (k p : ℂ)) := by
    dsimp only [G]; rw [neg_corrSusyBos_diag]
  have hTd_pos (p : Fin K) : 0 < T * d p := mul_pos hT (hd p)
  have hG_int : Integrable G := by
    dsimp only [G]; simp_rw [neg_corrSusyBos_diag]
    exact GaussianFourier.integrable_cexp_neg_sum_mul_add
      (fun p ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]; exact hTd_pos p) _
  have hq_int (q : Fin K) : Integrable (fun k ↦ b q * ((k q : ℂ) * G k)) := by
    have := integrable_kr_cexp hTd_pos (η h) q
    simp_rw [Complex.ofReal_mul, ← hG_eq] at this
    exact this.const_mul (b q)
  have hq_val (q : Fin K) : (∫ k : Fin K → ℝ, (k q : ℂ) * G k) =
      (-Complex.I * (η h q : ℂ) / (2 * (T : ℂ) * (d q : ℂ))) * ∫ k : Fin K → ℝ, G k := by
    have := cexp_linear_moment hTd_pos (η h) q
    simp_rw [Complex.ofReal_mul, ← hG_eq] at this
    simpa [mul_assoc] using this
  have hrew (k : Fin K → ℝ) : (a + ∑ q : Fin K, b q * (k q : ℂ)) * G k =
      a * G k + ∑ q : Fin K, b q * ((k q : ℂ) * G k) := by
    rw [add_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hsum_int_s (s : Finset (Fin K)) :
      Integrable (fun k : Fin K → ℝ ↦ ∑ q ∈ s, b q * ((k q : ℂ) * G k)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert q s hq ih =>
      simp only [Finset.sum_insert hq]
      exact (hq_int q).add ih
  have hint_s (s : Finset (Fin K)) :
      (∫ k : Fin K → ℝ, ∑ q ∈ s, b q * ((k q : ℂ) * G k)) =
        ∑ q ∈ s, ∫ k : Fin K → ℝ, b q * ((k q : ℂ) * G k) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert q s hq ih =>
      simp only [Finset.sum_insert hq]
      rw [integral_add (hq_int q) (hsum_int_s s), ih]
  have hsum_int : Integrable (fun k : Fin K → ℝ ↦ ∑ q : Fin K, b q * ((k q : ℂ) * G k)) :=
    hsum_int_s Finset.univ
  have hrew' (k : Fin K → ℝ) :
      (a + ∑ q : Fin K, b q * (k q : ℂ)) *
          Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η h k) =
        a * G k + ∑ q : Fin K, b q * ((k q : ℂ) * G k) := hrew k
  simp_rw [hrew']
  refine ⟨(hG_int.const_mul a).add hsum_int, ?_⟩
  rw [integral_add (hG_int.const_mul a) hsum_int, integral_const_mul, hint_s Finset.univ]
  simp_rw [integral_const_mul, hq_val, ← mul_assoc, ← Finset.sum_mul]
  dsimp only [G]
  rw [diag_cexp_k_int hd hT η h]
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hsum_eq : (∑ q : Fin K, b q * (-Complex.I * (η h q : ℂ) / (2 * (T : ℂ) * (d q : ℂ)))) =
      -(Complex.I / (2 * (T : ℂ)) * ∑ q : Fin K, b q * (η h q : ℂ) / (d q : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hd0 : (d q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd q).ne'
    field_simp [hT0, hd0]
  rw [hsum_eq]; ring

theorem poly_cexp_quad_int {K : ℕ} {d : Fin K → ℝ} (_hd : ∀ p, 0 < d p) {T : ℝ} (_hT : 0 < T)
    (η' : (Fin K → ℝ) → Fin K → ℝ) (hη_c : Continuous η') {b C : ℝ} (hb : 0 < b)
    (hη_lb : ∀ h : Fin K → ℝ,
      b * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, (η' h p) ^ 2 / (4 * T * d p))
    {f : (Fin K → ℝ) → ℂ} (hf_cont : Continuous f)
    (hbd : ∀ h, ‖f h‖ ≤ C * (1 + ∑ p : Fin K, (h p) ^ 2)) :
    Integrable (fun h : Fin K → ℝ ↦
      f h * Complex.exp (-∑ p : Fin K, (η' h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ)))) := by
  have hexp_c : Continuous fun h : Fin K → ℝ ↦
      -∑ p : Fin K, (η' h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ)) :=
    (continuous_sum_of Finset.univ
      (fun p (h : Fin K → ℝ) ↦ (η' h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ))) fun p _ ↦
      ((Complex.continuous_ofReal.comp ((continuous_apply p).comp hη_c)).pow 2).div_const _).neg
  refine integrable_quad_cexp_fin hb ((hf_cont.mul hexp_c.cexp).aestronglyMeasurable) C
    fun h ↦ ?_
  rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_sum]
  have hre (p : Fin K) :
      ((η' h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ))).re = (η' h p) ^ 2 / (4 * T * d p) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, Complex.ofReal_re]
  simp_rw [hre]
  exact mul_le_mul (hbd h) (Real.exp_le_exp.mpr (by linarith [hη_lb h])) (Real.exp_nonneg _)
    (by linarith [norm_nonneg (f h), hbd h])

theorem hibp_const_mul_h_diag {K : ℕ} {d : Fin K → ℝ} (hd : ∀ p, 0 < d p)
    {dmin T : ℝ} (hdmin : 0 < dmin) (hT : 0 < T) (hd_min : ∀ p, dmin ≤ d p)
    (η' : (Fin K → ℝ) → Fin K → ℝ) (F : Superfield K) (α : ℂ) (p₁ : Fin K)
    (hF : ∀ h k, berezinIntegral K (F h k) =
      (α * (h p₁ : ℂ)) * Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η' h k))
    (hη_diff : ∀ h p, DifferentiableAt ℝ (fun u ↦ η' u p) h)
    (dη : Fin K → Fin K → ℝ)
    (hdη : ∀ h p r, fderiv ℝ (fun v ↦ η' v p) h (Pi.single r 1) = dη p r)
    {b Cη : ℝ} (hb : 0 < b) (hCη : 0 ≤ Cη)
    (hη_bd : ∀ h p, |η' h p| ≤ Cη * ∑ q : Fin K, |h q|)
    (hη_lb : ∀ h : Fin K → ℝ,
      b * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, (η' h p) ^ 2 / (4 * T * d p)) :
    IsHIBPAdmissible K F := by
  let a : (Fin K → ℝ) → ℂ := fun h ↦ α * (h p₁ : ℂ)
  let cK : ℂ := ∏ p : Fin K, (Real.pi / ((T : ℂ) * (d p : ℂ))) ^ (1 / 2 : ℂ)
  have ha_lin : a = α • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) p₁)) := rfl
  have ha_diff : ∀ h, DifferentiableAt ℝ a h := fun h ↦ by
    rw [ha_lin]
    exact ContinuousLinearMap.differentiableAt _
  have ha_fd (h : Fin K → ℝ) (idx : Fin K) :
      fderiv ℝ a h (Pi.single idx 1) = if p₁ = idx then α else 0 := by
    rw [ha_lin, ContinuousLinearMap.fderiv]
    simp [Pi.single_apply, apply_ite Complex.ofReal]
  have ha_cont : ∀ r, Continuous fun h ↦ fderiv ℝ a h (Pi.single r 1) := fun r ↦ by
    simp_rw [ha_fd _ r]; exact continuous_const
  have hη_cont : ∀ p r, Continuous fun h ↦ fderiv ℝ (fun u ↦ η' u p) h (Pi.single r 1) :=
    fun p r ↦ by simp_rw [hdη _ p r]; exact continuous_const
  have hη_c : Continuous η' := continuous_pi fun p ↦
    continuous_iff_continuousAt.mpr fun h ↦ (hη_diff h p).continuousAt
  have ha_c : Continuous a := continuous_iff_continuousAt.mpr fun h ↦ (ha_diff h).continuousAt
  have hk_val (h : Fin K → ℝ) :
      (∫ k : Fin K → ℝ, berezinIntegral K (F h k)) =
        (cK * a h) * Complex.exp (-∑ p : Fin K, (η' h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ))) := by
    have hh := (diag_k_affine_int hd hT η' h (α * (h p₁ : ℂ)) 0).2
    dsimp only [a]; simpa [hF, cK, mul_assoc] using hh
  have hd_eq (r : Fin K) (h k : Fin K → ℝ) :
      berezinIntegral K (dH K r F h k) =
        (fderiv ℝ a h (Pi.single r 1) + ∑ p : Fin K,
          (-(a h * Complex.I * (dη p r : ℂ))) * (k p : ℂ)) *
          Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η' h k) := by
    have hη_chfd (p : Fin K) : HasFDerivAt (fun v ↦ (η' v p : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η' v p) h)) h :=
      Complex.ofRealCLM.hasFDerivAt.comp h (hη_diff h p).hasFDerivAt
    have hbos : HasFDerivAt (fun u' ↦ -corrSusyBos K (Matrix.diagonal d) T η' u' k)
        (-(Complex.I • ∑ p : Fin K, (k p : ℂ) •
          (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η' v p) h)))) h := by
      have h1 : HasFDerivAt (fun u' ↦ Complex.I * ∑ p : Fin K, (k p : ℂ) * (η' u' p : ℂ))
          (Complex.I • ∑ p : Fin K, (k p : ℂ) •
            (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η' v p) h))) h :=
        (HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
          (hη_chfd p).const_mul (k p : ℂ)).const_mul Complex.I
      have hc : HasFDerivAt (fun _ : Fin K → ℝ ↦
          (T : ℂ) * ∑ p : Fin K, ∑ q : Fin K, ((Matrix.diagonal d p q : ℝ) : ℂ) *
            (k p : ℂ) * (k q : ℂ)) (0 : (Fin K → ℝ) →L[ℝ] ℂ) h := hasFDerivAt_const _ h
      have heq : (fun u' ↦ -corrSusyBos K (Matrix.diagonal d) T η' u' k) =
          fun u' ↦ -(Complex.I * ∑ p : Fin K, (k p : ℂ) * (η' u' p : ℂ) +
            (T : ℂ) * ∑ p : Fin K, ∑ q : Fin K, ((Matrix.diagonal d p q : ℝ) : ℂ) *
              (k p : ℂ) * (k q : ℂ)) := funext fun u' ↦ by simp [corrSusyBos_def]
      rw [heq]; convert (h1.add hc).fun_neg using 1; simp
    have hF_hfd := ((ha_diff h).hasFDerivAt.mul hbos.cexp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u' ↦ hF u' k)
    rw [berezinIntegral_dH, hF_hfd.fderiv]
    simp only [add_apply, smul_apply, neg_apply, sum_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, hdη]
    rw [add_mul, add_comm ((fderiv ℝ a h) (Pi.single r 1) * _)]
    congr 1
    · calc a h * (Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η' h k) *
            -(Complex.I * ∑ x : Fin K, (k x : ℂ) * (dη x r : ℂ)))
          = (-(a h * Complex.I) * Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η' h k)) *
              ∑ x : Fin K, (k x : ℂ) * (dη x r : ℂ) := by ring
        _ = ∑ p : Fin K, (-(a h * Complex.I) *
              Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η' h k)) *
              ((k p : ℂ) * (dη p r : ℂ)) := Finset.mul_sum _ _ _
        _ = (∑ p : Fin K, -(a h * Complex.I * (dη p r : ℂ)) * (k p : ℂ)) *
              Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η' h k) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
    · ring
  have hk_d_val (r : Fin K) (h : Fin K → ℝ) :
      (∫ k : Fin K → ℝ, berezinIntegral K (dH K r F h k)) =
        (cK * (fderiv ℝ a h (Pi.single r 1) - (a h / (2 * (T : ℂ))) *
          ∑ p : Fin K, (η' h p : ℂ) * (dη p r : ℂ) / (d p : ℂ))) *
          Complex.exp (-∑ p : Fin K, (η' h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ))) := by
    have hk := (diag_k_affine_int hd hT η' h (fderiv ℝ a h (Pi.single r 1))
      (fun p ↦ -(a h * Complex.I * (dη p r : ℂ)))).2
    simp_rw [hd_eq r h]; rw [hk]
    congr 1; congr 1
    have hsum : (Complex.I / (2 * (T : ℂ)) *
        ∑ q : Fin K, -(a h * Complex.I * (dη q r : ℂ)) * (η' h q : ℂ) / (d q : ℂ)) =
        (a h / (2 * (T : ℂ))) * ∑ q : Fin K, (η' h q : ℂ) * (dη q r : ℂ) / (d q : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hd0 : (d q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd q).ne'
      have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
      calc Complex.I / (2 * (T : ℂ)) *
            (-(a h * Complex.I * (dη q r : ℂ)) * (η' h q : ℂ) / (d q : ℂ))
          = -(Complex.I ^ 2) *
              (a h / (2 * (T : ℂ)) * ((η' h q : ℂ) * (dη q r : ℂ) / (d q : ℂ))) := by
            field_simp [hd0, hT0]
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hsum]
  refine isHIBPAdmissible_of_factor_corrSusyBos hT hdmin (diag_pos_quad hd_min) η' F a
    hF ha_diff ha_cont hη_diff hη_cont ?_ fun r ↦ ?_
  · simp_rw [hk_val]
    exact poly_cexp_quad_int hd hT η' hη_c hb hη_lb (continuous_const.mul ha_c)
      (C := ‖cK‖ * ‖α‖) fun h ↦ by
      have hp1 : |h p₁| ≤ 1 + ∑ q : Fin K, (h q) ^ 2 := by
        have hq : |h p₁| ≤ 1 + (h p₁) ^ 2 := by nlinarith [sq_abs (h p₁), sq_nonneg (|h p₁| - 1)]
        linarith [Finset.single_le_sum (fun q _ ↦ sq_nonneg (h q)) (Finset.mem_univ p₁)]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖cK‖ * (‖α‖ * |h p₁|) = (‖cK‖ * ‖α‖) * |h p₁| := by ring
        _ ≤ (‖cK‖ * ‖α‖) * (1 + ∑ q : Fin K, (h q) ^ 2) := by gcongr
  · simp_rw [hk_d_val r]
    have hcont_sum : Continuous fun h : Fin K → ℝ ↦
        ∑ p : Fin K, (η' h p : ℂ) * (dη p r : ℂ) / (d p : ℂ) :=
      continuous_sum_of Finset.univ
        (fun p (h : Fin K → ℝ) ↦ (η' h p : ℂ) * (dη p r : ℂ) / (d p : ℂ)) fun p _ ↦
        ((Complex.continuous_ofReal.comp ((continuous_apply p).comp hη_c)).mul
          continuous_const).div_const _
    let S : ℝ := ∑ p : Fin K, |dη p r| / d p
    let M : ℝ := ‖cK‖ * (‖α‖ + (‖α‖ * Cη * S / (2 * T)) * (K : ℝ))
    refine poly_cexp_quad_int hd hT η' hη_c hb hη_lb
      (continuous_const.mul ((ha_cont r).sub ((ha_c.div_const _).mul hcont_sum)))
      (C := M) fun h ↦ ?_
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun p _ ↦ div_nonneg (abs_nonneg _) (hd p).le
    have hp1 : |h p₁| ≤ ∑ q : Fin K, |h q| :=
      Finset.single_le_sum (fun q _ ↦ abs_nonneg (h q)) (Finset.mem_univ p₁)
    have hfa : ‖fderiv ℝ a h (Pi.single r 1)‖ ≤ ‖α‖ := by
      rw [ha_fd h r]; split_ifs <;> simp [norm_nonneg]
    have hsum_bd : ‖∑ p : Fin K, (η' h p : ℂ) * (dη p r : ℂ) / (d p : ℂ)‖ ≤
        Cη * (∑ q : Fin K, |h q|) * S := by
      refine (norm_sum_le _ _).trans ?_
      have hterm (p : Fin K) : ‖(η' h p : ℂ) * (dη p r : ℂ) / (d p : ℂ)‖ ≤
          (Cη * ∑ q : Fin K, |h q|) * (|dη p r| / d p) := by
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (hd p).le, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (hη_bd h p) (div_nonneg (abs_nonneg _) (hd p).le)
      calc ∑ p : Fin K, ‖(η' h p : ℂ) * (dη p r : ℂ) / (d p : ℂ)‖
          ≤ ∑ p : Fin K, (Cη * ∑ q : Fin K, |h q|) * (|dη p r| / d p) :=
            Finset.sum_le_sum fun p _ ↦ hterm p
        _ = Cη * (∑ q : Fin K, |h q|) * S := by rw [← Finset.mul_sum]
    have hprod : ‖(a h / (2 * (T : ℂ))) *
        ∑ p : Fin K, (η' h p : ℂ) * (dη p r : ℂ) / (d p : ℂ)‖ ≤
        (‖α‖ * Cη * S / (2 * T)) * (K : ℝ) * (1 + ∑ q : Fin K, (h q) ^ 2) := by
      have ha2 : ‖a h / (2 * (T : ℂ))‖ = ‖α‖ * |h p₁| / (2 * T) := by
        simp [a, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hT.le]
      rw [norm_mul, ha2]
      have hsq_K := sum_abs_sq_le_card h
      have hsum_nn : 0 ≤ ∑ q : Fin K, (h q) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc (‖α‖ * |h p₁| / (2 * T)) * ‖∑ p, (η' h p : ℂ) * (dη p r : ℂ) / (d p : ℂ)‖
          ≤ (‖α‖ * (∑ q, |h q|) / (2 * T)) * (Cη * (∑ q, |h q|) * S) := by
            gcongr
        _ = (‖α‖ * Cη * S / (2 * T)) * (∑ q, |h q|) ^ 2 := by ring
        _ ≤ (‖α‖ * Cη * S / (2 * T)) * ((K : ℝ) * (1 + ∑ q, (h q) ^ 2)) := by
            gcongr; linarith
        _ = _ := by ring
    have hsum_nn : 0 ≤ ∑ q : Fin K, (h q) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [norm_mul]
    calc ‖cK‖ * ‖fderiv ℝ a h (Pi.single r 1) - (a h / (2 * (T : ℂ))) *
          ∑ p, (η' h p : ℂ) * (dη p r : ℂ) / (d p : ℂ)‖
        ≤ ‖cK‖ * (‖α‖ + (‖α‖ * Cη * S / (2 * T)) * (K : ℝ) * (1 + ∑ q, (h q) ^ 2)) := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add hfa hprod)
      _ ≤ ‖cK‖ * (‖α‖ * (1 + ∑ q, (h q) ^ 2) +
            (‖α‖ * Cη * S / (2 * T)) * (K : ℝ) * (1 + ∑ q, (h q) ^ 2)) := by
          gcongr; exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)
      _ = M * (1 + ∑ q, (h q) ^ 2) := by dsimp only [M]; ring

theorem kibp_const_adj {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ} (hD : D.IsSymm)
    {T dmin : ℝ} (hT : 0 < T) (hdmin : 0 < dmin)
    (hD_pos : ∀ v : Fin K → ℝ, dmin * ∑ p : Fin K, (v p) ^ 2 ≤
      ∑ p : Fin K, ∑ q : Fin K, D p q * v p * v q)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (ω : (Fin K → ℝ) → ComplexGrassmannAlgebra K) :
    IsKIBPAdmissible K (fun h k ↦ ω h * corrAdjSusyWeight K D T u gradH h k) := by
  refine isKIBPAdmissible_of_affine_k_corrAdjSusyBos hD hT hdmin hD_pos u gradH _
    (fun h ↦ berezinIntegral K (ω h * grassmannExp K (∑ p : Fin K, ∑ q : Fin K,
      corrAdjSusyMat K D u gradH h p q • (grassmannConjGen K p * grassmannGen K q)))) 0
    fun h k ↦ ?_
  rw [corrAdjSusyWeight_eq_smul_exp, mul_smul_comm, map_smul, smul_eq_mul]
  simp [mul_comm]

theorem kibp_const_susy {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ} (hD : D.IsSymm)
    {T dmin : ℝ} (hT : 0 < T) (hdmin : 0 < dmin)
    (hD_pos : ∀ v : Fin K → ℝ, dmin * ∑ p : Fin K, (v p) ^ 2 ≤
      ∑ p : Fin K, ∑ q : Fin K, D p q * v p * v q)
    (η : (Fin K → ℝ) → Fin K → ℝ) (ω : (Fin K → ℝ) → ComplexGrassmannAlgebra K) :
    IsKIBPAdmissible K (fun h k ↦ ω h * corrSusyWeight K D T η h k) := by
  refine isKIBPAdmissible_of_affine_k_corrSusyBos hD hT hdmin hD_pos η _
    (fun h ↦ berezinIntegral K (ω h * grassmannExp K (∑ p : Fin K, ∑ q : Fin K,
      corrSusyMat K η h p q • (grassmannConjGen K p * grassmannGen K q)))) 0
    fun h k ↦ ?_
  rw [corrSusyWeight_eq_smul_exp, mul_smul_comm, map_smul, smul_eq_mul]
  simp [mul_comm]

theorem brst_const_mat_diag {K : ℕ} {d : Fin K → ℝ} (hd : ∀ p, 0 < d p)
    {dmin T : ℝ} (hdmin : 0 < dmin) (hT : 0 < T) (hd_min : ∀ p, dmin ≤ d p)
    (η' : (Fin K → ℝ) → Fin K → ℝ) (M' : Matrix (Fin K) (Fin K) ℂ)
    (hM' : ∀ h, corrSusyMat K η' h = M') (hη'_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ η' v p) h)
    (dη' : Fin K → Fin K → ℝ)
    (hdη' : ∀ h p r, fderiv ℝ (fun v ↦ η' v p) h (Pi.single r 1) = dη' p r)
    {b Cη : ℝ} (hb : 0 < b) (hCη : 0 ≤ Cη)
    (hη'_bd : ∀ h p, |η' h p| ≤ Cη * ∑ q : Fin K, |h q|)
    (hη'_lb : ∀ h : Fin K → ℝ,
      b * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, (η' h p) ^ 2 / (4 * T * d p))
    (p₁ p₂ : Fin K) :
    pathExpectation K (corrSusyWeight K (Matrix.diagonal d) T η')
        (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) =
      -pathExpectation K (corrSusyWeight K (Matrix.diagonal d) T η')
        (fun _ _ ↦ grassmannGen K p₁ * grassmannConjGen K p₂) := by
  let cK : ℂ := ∏ p : Fin K, (Real.pi / ((T : ℂ) * (d p : ℂ))) ^ (1 / 2 : ℂ)
  have hη'_c : Continuous η' := continuous_pi fun p ↦
    continuous_iff_continuousAt.mpr fun h ↦ (hη'_diff h p).continuousAt
  refine pathExpectation_brst_ward (Matrix.diagonal d) T p₁ p₂ hη'_diff
    (fun _ p r ↦ by simp_rw [hdη' _ p r]; exact differentiableAt_const _)
    (fun _ p q r ↦ by simp [hdη']) (fun h ↦ ?_) (fun h ↦ ?_) ?_ ?_ fun r ↦ ?_
  · have hber (k : Fin K → ℝ) : berezinIntegral K
        ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K (Matrix.diagonal d) T η' h k) =
        (0 + ∑ q : Fin K, (if q = p₂ then Complex.I * (h p₁ : ℂ) * M'.det else 0) * (k q : ℂ)) *
          Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η' h k) := by
      rw [hAlg_def, hHatAlg_def, ← map_mul, ← Algebra.smul_def, corrSusyWeight_eq_smul_exp,
        map_smul, map_smul, berezinIntegral_exp_quadratic, smul_eq_mul, smul_eq_mul, hM' h,
        zero_add, Finset.sum_eq_single p₂]
      · simp; ring
      · intro q _ hq; simp [hq]
      · intro hp; exact (hp (Finset.mem_univ p₂)).elim
    simp_rw [hber]; exact (diag_k_affine_int hd hT η' h _ _).1
  · have hber (k : Fin K → ℝ) : berezinIntegral K
        ((grassmannGen K p₁ * grassmannConjGen K p₂) *
          corrSusyWeight K (Matrix.diagonal d) T η' h k) =
        (-M'.adjugate p₁ p₂) * Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η' h k) := by
      rw [corrSusyWeight_eq_smul_exp, mul_smul_comm, map_smul,
        berezinIntegral_gen_mul_conjGen_exp_quadratic, smul_eq_mul, hM' h]; ring
    simp_rw [hber]; simpa using (diag_k_affine_int hd hT η' h _ 0).1
  · have hk (h : Fin K → ℝ) : ∫ k, berezinIntegral K
        ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K (Matrix.diagonal d) T η' h k) =
        (cK / (2 * (T : ℂ) * (d p₂ : ℂ)) * M'.det * (h p₁ : ℂ) * (η' h p₂ : ℂ)) *
          Complex.exp (-∑ p : Fin K, (η' h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ))) := by
      have hber (k : Fin K → ℝ) : berezinIntegral K
          ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K (Matrix.diagonal d) T η' h k) =
          (0 + ∑ q : Fin K, (if q = p₂ then Complex.I * (h p₁ : ℂ) * M'.det else 0) * (k q : ℂ)) *
            Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η' h k) := by
        rw [hAlg_def, hHatAlg_def, ← map_mul, ← Algebra.smul_def, corrSusyWeight_eq_smul_exp,
          map_smul, map_smul, berezinIntegral_exp_quadratic, smul_eq_mul, smul_eq_mul, hM' h,
          zero_add, Finset.sum_eq_single p₂]
        · simp; ring
        · intro q _ hq; simp [hq]
        · intro hp; exact (hp (Finset.mem_univ p₂)).elim
      simp_rw [hber]; rw [(diag_k_affine_int hd hT η' h _ _).2]
      have hd0 : (d p₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd p₂).ne'
      have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
      simp only [zero_sub, ite_mul, zero_mul, ite_div, zero_div, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      dsimp only [cK]
      congr 1; calc cK * -(Complex.I / (2 * (T : ℂ)) *
            (Complex.I * (h p₁ : ℂ) * M'.det * (η' h p₂ : ℂ) / (d p₂ : ℂ)))
          = -(Complex.I ^ 2) * (cK / (2 * (T : ℂ) * (d p₂ : ℂ)) * M'.det * (h p₁ : ℂ) *
              (η' h p₂ : ℂ)) := by field_simp [hd0, hT0]
        _ = _ := by rw [Complex.I_sq]; ring
    simp_rw [hk]
    let C := ‖cK / (2 * (T : ℂ) * (d p₂ : ℂ))‖ * ‖M'.det‖
    refine poly_cexp_quad_int hd hT η' hη'_c hb hη'_lb ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply p₁))).mul
      (Complex.continuous_ofReal.comp ((continuous_apply p₂).comp hη'_c)))
      (C := C * Cη * (K : ℝ)) fun h ↦ ?_
    have hsqK := sum_abs_sq_le_card h
    have hp1 : |h p₁| ≤ ∑ q : Fin K, |h q| :=
      Finset.single_le_sum (fun q _ ↦ abs_nonneg (h q)) (Finset.mem_univ p₁)
    have hsum_nn : 0 ≤ ∑ q : Fin K, (h q) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    change C * |h p₁| * |η' h p₂| ≤ (C * Cη * (K : ℝ)) * (1 + ∑ q, (h q) ^ 2)
    calc C * |h p₁| * |η' h p₂|
        ≤ C * (∑ q, |h q|) * (Cη * ∑ q, |h q|) := by gcongr; exact hη'_bd h p₂
      _ = (C * Cη) * (∑ q, |h q|) ^ 2 := by ring
      _ ≤ (C * Cη) * ((K : ℝ) * (1 + ∑ q, (h q) ^ 2)) := by gcongr; linarith
      _ = (C * Cη * (K : ℝ)) * (1 + ∑ q, (h q) ^ 2) := by ring
  · have hk (h : Fin K → ℝ) : ∫ k, berezinIntegral K
        ((grassmannGen K p₁ * grassmannConjGen K p₂) *
          corrSusyWeight K (Matrix.diagonal d) T η' h k) =
        (cK * (-M'.adjugate p₁ p₂)) *
          Complex.exp (-∑ p : Fin K, (η' h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ))) := by
      have hber (k : Fin K → ℝ) : berezinIntegral K
          ((grassmannGen K p₁ * grassmannConjGen K p₂) *
            corrSusyWeight K (Matrix.diagonal d) T η' h k) =
          (-M'.adjugate p₁ p₂) * Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η' h k) := by
        rw [corrSusyWeight_eq_smul_exp, mul_smul_comm, map_smul,
          berezinIntegral_gen_mul_conjGen_exp_quadratic, smul_eq_mul, hM' h]; ring
      simp_rw [hber]
      simpa [cK, mul_assoc] using (diag_k_affine_int hd hT η' h (-M'.adjugate p₁ p₂) 0).2
    simp_rw [hk]
    exact poly_cexp_quad_int hd hT η' hη'_c hb hη'_lb continuous_const fun h ↦
      le_mul_of_one_le_right (norm_nonneg _)
        (by linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ sq_nonneg (h p)])
  · refine hibp_const_mul_h_diag hd hdmin hT hd_min η' _ (-M'.adjugate r p₂) p₁ (fun h k ↦ ?_)
      hη'_diff dη' hdη' hb hCη hη'_bd hη'_lb
    have hcomm : grassmannGen K r * ((hAlg K p₁ h k * grassmannConjGen K p₂) *
        corrSusyWeight K (Matrix.diagonal d) T η' h k) =
        ((h p₁ : ℂ) • (grassmannGen K r * grassmannConjGen K p₂)) *
          corrSusyWeight K (Matrix.diagonal d) T η' h k := by
      rw [hAlg_def, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
        ← smul_mul_assoc]
    rw [hcomm, corrSusyWeight_eq_smul_exp, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
      berezinIntegral_gen_mul_conjGen_exp_quadratic, smul_eq_mul, smul_eq_mul, hM' h]; ring

private lemma corrAdjSusyBos_diag_eq {K : ℕ} (d : Fin K → ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ)
    (hsum0 : ∀ h, (∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) = 0) (h k : Fin K → ℝ) :
    corrAdjSusyBos K (Matrix.diagonal d) T u gradH h k =
      corrSusyBos K (Matrix.diagonal d) T (fun v p ↦ u v p + d p * gradH v p) h k := by
  rw [corrAdjSusyBos_def, corrSusyBos_def, hsum0 h, mul_zero, sub_zero]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p]
  · simp [Complex.ofReal_add, Complex.ofReal_mul]
  · intro q _ hq; simp [Matrix.diagonal_apply_ne _ hq.symm]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

theorem adj_int_scalar_diag {K : ℕ} {d : Fin K → ℝ} (hd : ∀ p, 0 < d p) {T : ℝ} (hT : 0 < T)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℂ)
    (hB : ∀ h, corrAdjSusyMat K (Matrix.diagonal d) u gradH h = B)
    (hsum0 : ∀ h, (∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) = 0)
    (hη_c : Continuous fun h p ↦ u h p + d p * gradH h p)
    {b Cf : ℝ} (hb : 0 < b)
    (hη_lb : ∀ h : Fin K → ℝ,
      b * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, (u h p + d p * gradH h p) ^ 2 / (4 * T * d p))
    (p₁ : Fin K) (f : (Fin K → ℝ) → ℝ) (hf : Continuous f)
    (hbd : ∀ h, |h p₁ * f h| ≤ Cf * (1 + ∑ p : Fin K, (h p) ^ 2)) :
    (∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (f h : ℂ)) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k))) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (f h : ℂ)) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k)) := by
  let η : (Fin K → ℝ) → Fin K → ℝ := fun h p ↦ u h p + d p * gradH h p
  let cK : ℂ := ∏ p : Fin K, (Real.pi / ((T : ℂ) * (d p : ℂ))) ^ (1 / 2 : ℂ)
  have hber (h k : Fin K → ℝ) :
      berezinIntegral K ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (f h : ℂ)) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k) =
      ((h p₁ : ℂ) * (f h : ℂ) * B.det) *
        Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η h k) := by
    rw [hAlg_def, ← map_mul, ← Algebra.smul_def, corrAdjSusyWeight_eq_smul_exp,
      map_smul, map_smul, berezinIntegral_exp_quadratic, smul_eq_mul, smul_eq_mul, hB h,
      corrAdjSusyBos_diag_eq d T u gradH hsum0 h k]
    ring
  refine ⟨fun h ↦ by simp_rw [hber h]; simpa using (diag_k_affine_int hd hT η h _ 0).1, ?_⟩
  have hk (h : Fin K → ℝ) :
      (∫ k, berezinIntegral K ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (f h : ℂ)) * corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k)) =
      (cK * B.det * ((h p₁ : ℂ) * (f h : ℂ))) *
        Complex.exp (-∑ p : Fin K, (η h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ))) := by
    simp_rw [hber h]; simpa [cK, mul_assoc, mul_left_comm, mul_comm] using
      (diag_k_affine_int hd hT η h ((h p₁ : ℂ) * (f h : ℂ) * B.det) 0).2
  simp_rw [hk]
  exact poly_cexp_quad_int hd hT η hη_c hb hη_lb (continuous_const.mul
    ((Complex.continuous_ofReal.comp (continuous_apply p₁)).mul
      (Complex.continuous_ofReal.comp hf))) (C := ‖cK‖ * ‖B.det‖ * Cf) fun h ↦ by
    rw [norm_mul, norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    calc ‖cK‖ * (‖B.det‖ * |h p₁ * f h|)
        ≤ ‖cK‖ * (‖B.det‖ * (Cf * (1 + ∑ p : Fin K, (h p) ^ 2))) := by gcongr; exact hbd h
      _ = _ := by ring

theorem adj_int_hat_diag {K : ℕ} {d : Fin K → ℝ} (hd : ∀ p, 0 < d p) {T : ℝ} (hT : 0 < T)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℂ)
    (hB : ∀ h, corrAdjSusyMat K (Matrix.diagonal d) u gradH h = B)
    (hsum0 : ∀ h, (∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) = 0)
    (hη_c : Continuous fun h p ↦ u h p + d p * gradH h p)
    {b Cη : ℝ} (hb : 0 < b) (hCη : 0 ≤ Cη)
    (hη_bd : ∀ h p, |u h p + d p * gradH h p| ≤ Cη * ∑ q : Fin K, |h q|)
    (hη_lb : ∀ h : Fin K → ℝ,
      b * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, (u h p + d p * gradH h p) ^ 2 / (4 * T * d p))
    (c : ℂ) (p₁ q : Fin K) :
    (∀ h, Integrable (fun k ↦ berezinIntegral K
      ((c • (hAlg K p₁ h k * hHatAlg K q h k)) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k))) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((c • (hAlg K p₁ h k * hHatAlg K q h k)) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k)) := by
  let η : (Fin K → ℝ) → Fin K → ℝ := fun h p ↦ u h p + d p * gradH h p
  let cK : ℂ := ∏ p : Fin K, (Real.pi / ((T : ℂ) * (d p : ℂ))) ^ (1 / 2 : ℂ)
  have hber (h k : Fin K → ℝ) :
      berezinIntegral K ((c • (hAlg K p₁ h k * hHatAlg K q h k)) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k) =
      (0 + ∑ j : Fin K, (if j = q then c * Complex.I * (h p₁ : ℂ) * B.det else 0) * (k j : ℂ)) *
        Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η h k) := by
    rw [smul_mul_assoc, hAlg_def, hHatAlg_def, ← map_mul, ← Algebra.smul_def,
      corrAdjSusyWeight_eq_smul_exp, map_smul, map_smul, map_smul,
      berezinIntegral_exp_quadratic, smul_eq_mul, smul_eq_mul, smul_eq_mul, hB h,
      corrAdjSusyBos_diag_eq d T u gradH hsum0 h k, zero_add, Finset.sum_eq_single q]
    · simp; ring
    · intro j _ hj; simp [hj]
    · intro hq; exact (hq (Finset.mem_univ q)).elim
  refine ⟨fun h ↦ by simp_rw [hber h]; exact (diag_k_affine_int hd hT η h _ _).1, ?_⟩
  have hk (h : Fin K → ℝ) :
      (∫ k, berezinIntegral K ((c • (hAlg K p₁ h k * hHatAlg K q h k)) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k)) =
      (cK * (c / (2 * (T : ℂ) * (d q : ℂ))) * B.det * (h p₁ : ℂ) * (η h q : ℂ)) *
        Complex.exp (-∑ p : Fin K, (η h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ))) := by
    simp_rw [hber h]; rw [(diag_k_affine_int hd hT η h _ _).2]
    have hd0 : (d q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd q).ne'
    have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    simp only [zero_sub, ite_mul, zero_mul, ite_div, zero_div, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    dsimp only [cK]
    congr 1; calc cK * -(Complex.I / (2 * (T : ℂ)) *
          (c * Complex.I * (h p₁ : ℂ) * B.det * (η h q : ℂ) / (d q : ℂ)))
        = -(Complex.I ^ 2) * (cK * (c / (2 * (T : ℂ) * (d q : ℂ))) * B.det *
            (h p₁ : ℂ) * (η h q : ℂ)) := by field_simp [hd0, hT0]
      _ = _ := by rw [Complex.I_sq]; ring
  simp_rw [hk]
  let C := ‖cK * (c / (2 * (T : ℂ) * (d q : ℂ))) * B.det‖
  refine poly_cexp_quad_int hd hT η hη_c hb hη_lb ((continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_apply p₁))).mul
    (Complex.continuous_ofReal.comp ((continuous_apply q).comp hη_c)))
    (C := C * Cη * (K : ℝ)) fun h ↦ ?_
  have hsqK := sum_abs_sq_le_card h
  have hp1 : |h p₁| ≤ ∑ j : Fin K, |h j| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (h j)) (Finset.mem_univ p₁)
  have hsum_nn : 0 ≤ ∑ j : Fin K, (h j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc C * |h p₁| * |η h q|
      ≤ C * (∑ j, |h j|) * (Cη * ∑ j, |h j|) := by gcongr; exact hη_bd h q
    _ = (C * Cη) * (∑ j, |h j|) ^ 2 := by ring
    _ ≤ (C * Cη) * ((K : ℝ) * (1 + ∑ j, (h j) ^ 2)) := by gcongr; linarith
    _ = (C * Cη * (K : ℝ)) * (1 + ∑ j, (h j) ^ 2) := by ring

theorem adj_int_grass_diag {K : ℕ} {d : Fin K → ℝ} (hd : ∀ p, 0 < d p) {T : ℝ} (hT : 0 < T)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℂ)
    (hB : ∀ h, corrAdjSusyMat K (Matrix.diagonal d) u gradH h = B)
    (hsum0 : ∀ h, (∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) = 0)
    (hη_c : Continuous fun h p ↦ u h p + d p * gradH h p)
    {b : ℝ} (hb : 0 < b)
    (hη_lb : ∀ h : Fin K → ℝ,
      b * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, (u h p + d p * gradH h p) ^ 2 / (4 * T * d p))
    (c : ℂ) (p₁ q : Fin K) :
    (∀ h, Integrable (fun k ↦ berezinIntegral K
      ((c • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k))) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((c • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k)) := by
  let η : (Fin K → ℝ) → Fin K → ℝ := fun h p ↦ u h p + d p * gradH h p
  let cK : ℂ := ∏ p : Fin K, (Real.pi / ((T : ℂ) * (d p : ℂ))) ^ (1 / 2 : ℂ)
  have hber (h k : Fin K → ℝ) :
      berezinIntegral K ((c • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k) =
      (c * B.adjugate q p₁) * Complex.exp (-corrSusyBos K (Matrix.diagonal d) T η h k) := by
    rw [smul_mul_assoc, corrAdjSusyWeight_eq_smul_exp, mul_smul_comm, map_smul, map_smul,
      berezinIntegral_conjGen_mul_gen_exp_quadratic, smul_eq_mul, smul_eq_mul, hB h,
      corrAdjSusyBos_diag_eq d T u gradH hsum0 h k]
    ring
  refine ⟨fun h ↦ by simp_rw [hber h]; simpa using (diag_k_affine_int hd hT η h _ 0).1, ?_⟩
  have hk (h : Fin K → ℝ) :
      (∫ k, berezinIntegral K ((c • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k)) =
      (cK * (c * B.adjugate q p₁)) *
        Complex.exp (-∑ p : Fin K, (η h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ))) := by
    simp_rw [hber h]
    simpa [cK, mul_assoc] using (diag_k_affine_int hd hT η h (c * B.adjugate q p₁) 0).2
  simp_rw [hk]
  exact poly_cexp_quad_int hd hT η hη_c hb hη_lb continuous_const fun h ↦
    le_mul_of_one_le_right (norm_nonneg _)
      (by linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ sq_nonneg (h p)])

theorem ps1_kibp_adj {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ} (hD : D.IsSymm)
    {T dmin : ℝ} (hT : 0 < T) (hdmin : 0 < dmin)
    (hD_pos : ∀ v : Fin K → ℝ, dmin * ∑ p : Fin K, (v p) ^ 2 ≤
      ∑ p : Fin K, ∑ q : Fin K, D p q * v p * v q)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (p₁ q r : Fin K) :
    IsKIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K D T u).cK r h *
      ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K D T u gradH h k)) := by
  have heq : (fun h k ↦ (corrPs1DerivDisc K D T u).cK r h *
        ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K D T u gradH h k)) =
      fun h k ↦ ((h p₁ : ℂ) • ((corrPs1DerivDisc K D T u).cK r h * grassmannGen K q)) *
        corrAdjSusyWeight K D T u gradH h k := by
    ext h k
    rw [hAlg_def, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, ← mul_assoc, smul_mul_assoc]
  rw [heq]
  exact kibp_const_adj hD hT hdmin hD_pos u gradH _

theorem ps2_kibp_adj {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ} (hD : D.IsSymm)
    {T dmin : ℝ} (hT : 0 < T) (hdmin : 0 < dmin)
    (hD_pos : ∀ v : Fin K → ℝ, dmin * ∑ p : Fin K, (v p) ^ 2 ≤
      ∑ p : Fin K, ∑ q : Fin K, D p q * v p * v q)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (p₁ q r : Fin K) :
    IsKIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cK r h *
      ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K D T u gradH h k)) := by
  have heq : (fun h k ↦ (corrPs2DerivDisc K T gradH).cK r h *
        ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K D T u gradH h k)) =
      fun h k ↦ ((h p₁ : ℂ) • ((corrPs2DerivDisc K T gradH).cK r h * grassmannGen K q)) *
        corrAdjSusyWeight K D T u gradH h k := by
    ext h k
    rw [hAlg_def, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, ← mul_assoc, smul_mul_assoc]
  rw [heq]
  exact kibp_const_adj hD hT hdmin hD_pos u gradH _

theorem ps_hibp_adj_diag {K : ℕ} {d : Fin K → ℝ} (hd : ∀ p, 0 < d p)
    {dmin T : ℝ} (hdmin : 0 < dmin) (hT : 0 < T) (hd_min : ∀ p, dmin ≤ d p)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℂ)
    (hB : ∀ h, corrAdjSusyMat K (Matrix.diagonal d) u gradH h = B)
    (hsum0 : ∀ h, (∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) = 0)
    (hη_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p + d p * gradH v p) h)
    (dη : Fin K → Fin K → ℝ)
    (hdη : ∀ h p r, fderiv ℝ (fun v ↦ u v p + d p * gradH v p) h (Pi.single r 1) = dη p r)
    {b Cη : ℝ} (hb : 0 < b) (hCη : 0 ≤ Cη)
    (hη_bd : ∀ h p, |u h p + d p * gradH h p| ≤ Cη * ∑ q : Fin K, |h q|)
    (hη_lb : ∀ h : Fin K → ℝ,
      b * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, (u h p + d p * gradH h p) ^ 2 / (4 * T * d p))
    (p₁ q r : Fin K) :
    IsHIBPAdmissible K (fun h k ↦ ((T : ℂ) • grassmannConjGen K r) *
      ((hAlg K p₁ h k * grassmannGen K q) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k)) := by
  let η : (Fin K → ℝ) → Fin K → ℝ := fun h p ↦ u h p + d p * gradH h p
  refine hibp_const_mul_h_diag hd hdmin hT hd_min η _ ((T : ℂ) * B.adjugate q r) p₁
    (fun h k ↦ ?_) hη_diff dη hdη hb hCη hη_bd hη_lb
  have hcomm : ((T : ℂ) • grassmannConjGen K r) *
      ((hAlg K p₁ h k * grassmannGen K q) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k) =
      (((T : ℂ) * (h p₁ : ℂ)) • (grassmannConjGen K r * grassmannGen K q)) *
        corrAdjSusyWeight K (Matrix.diagonal d) T u gradH h k := by
    rw [hAlg_def, ← Algebra.smul_def, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← mul_assoc, smul_mul_assoc]
  rw [hcomm, corrAdjSusyWeight_eq_smul_exp, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
    berezinIntegral_conjGen_mul_gen_exp_quadratic, smul_eq_mul, smul_eq_mul, hB h,
    corrAdjSusyBos_diag_eq d T u gradH hsum0 h k]
  ring

theorem grassmannConjGen_mul_grassmannGen_ne_zero {K : ℕ} (p q : Fin K) :
    grassmannConjGen K p * grassmannGen K q ≠ 0 := by
  intro h0
  let σ : Equiv.Perm (Fin K) := Equiv.swap p q
  let A : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun a b ↦ if σ a = b then (1 : ℂ) else 0
  have hAA : A * A = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, A, σ]
    rw [Finset.sum_eq_single (Equiv.swap p q a)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet0 : A.det ≠ 0 := by
    intro hdet
    have h1 : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = (1 : Matrix (Fin K) (Fin K) ℂ).det := Matrix.det_one.symm
        _ = (A * A).det := by rw [hAA]
        _ = A.det * A.det := Matrix.det_mul A A
        _ = 0 := by rw [hdet, zero_mul]
    exact one_ne_zero h1
  have hinv : A⁻¹ = A := Matrix.inv_eq_right_inv hAA
  have hadj : A.adjugate q p = A.det := by
    have hm := Matrix.mul_adjugate A
    have hinv_eq : A.adjugate = A.det • A⁻¹ := by
      have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet0
      calc A.adjugate = (A⁻¹ * A) * A.adjugate := by
            rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mul]
        _ = A⁻¹ * (A * A.adjugate) := Matrix.mul_assoc _ _ _
        _ = A⁻¹ * (A.det • (1 : Matrix (Fin K) (Fin K) ℂ)) := by rw [hm]
        _ = A.det • A⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [hinv_eq, hinv, Matrix.smul_apply, smul_eq_mul]
    change A.det * (if σ q = p then (1 : ℂ) else 0) = A.det
    simp [σ]
  have hber := congr_arg (fun x ↦ berezinIntegral K (x * grassmannExp K
      (∑ a : Fin K, ∑ b : Fin K, A a b • (grassmannConjGen K a * grassmannGen K b)))) h0
  rw [zero_mul, map_zero, berezinIntegral_conjGen_mul_gen_exp_quadratic, hadj] at hber
  exact hdet0 hber

theorem susy_brst_admissible_one {K : ℕ} (η' : (Fin K → ℝ) → Fin K → ℝ)
    (M' : Matrix (Fin K) (Fin K) ℂ) (hM' : ∀ h, corrSusyMat K η' h = M')
    (hη'_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ η' v p) h) (dη' : Fin K → Fin K → ℝ)
    (hdη' : ∀ h p r, fderiv ℝ (fun v ↦ η' v p) h (Pi.single r 1) = dη' p r)
    {b Cη : ℝ} (hb : 0 < b) (hCη : 0 ≤ Cη)
    (hη'_bd : ∀ h p, |η' h p| ≤ Cη * ∑ q : Fin K, |h q|)
    (hη'_lb : ∀ h : Fin K → ℝ,
      b * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, (η' h p) ^ 2 / (4 * 1 * 1))
    (p₁ p₂ : Fin K) :
    (∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K 1 1 η' h k))) ∧
    (∀ h, Integrable (fun k ↦ berezinIntegral K
      ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K 1 1 η' h k))) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K 1 1 η' h k)) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K 1 1 η' h k)) ∧
    ∀ r, IsHIBPAdmissible K (fun h k ↦ grassmannGen K r *
      ((hAlg K p₁ h k * grassmannConjGen K p₂) * corrSusyWeight K 1 1 η' h k)) := by
  let d : Fin K → ℝ := fun _ ↦ 1
  have hd : ∀ p, (0 : ℝ) < d p := fun _ ↦ one_pos
  have hd_min : ∀ p, (1 : ℝ) ≤ d p := fun _ ↦ le_rfl
  have hη'_c : Continuous η' := continuous_pi fun p ↦
    continuous_iff_continuousAt.mpr fun h ↦ (hη'_diff h p).continuousAt
  let cK : ℂ := ∏ p : Fin K, (Real.pi / ((1 : ℂ) * (d p : ℂ))) ^ (1 / 2 : ℂ)
  have hber1 (h k : Fin K → ℝ) : berezinIntegral K
      ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K 1 1 η' h k) =
      (0 + ∑ q : Fin K, (if q = p₂ then Complex.I * (h p₁ : ℂ) * M'.det else 0) * (k q : ℂ)) *
        Complex.exp (-corrSusyBos K (Matrix.diagonal d) 1 η' h k) := by
    rw [hAlg_def, hHatAlg_def, ← map_mul, ← Algebra.smul_def, corrSusyWeight_eq_smul_exp,
      map_smul, map_smul, berezinIntegral_exp_quadratic, smul_eq_mul, smul_eq_mul, hM' h,
      show (1 : Matrix (Fin K) (Fin K) ℝ) = Matrix.diagonal d from Matrix.diagonal_one.symm]
    simp [Finset.sum_ite_eq']; ring
  have hber2 (h k : Fin K → ℝ) : berezinIntegral K
      ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K 1 1 η' h k) =
      (-M'.adjugate p₁ p₂ + ∑ j : Fin K, (0 : ℂ) * (k j : ℂ)) *
        Complex.exp (-corrSusyBos K (Matrix.diagonal d) 1 η' h k) := by
    rw [corrSusyWeight_eq_smul_exp, mul_smul_comm, map_smul,
      berezinIntegral_gen_mul_conjGen_exp_quadratic, smul_eq_mul, hM' h,
      show (1 : Matrix (Fin K) (Fin K) ℝ) = Matrix.diagonal d from Matrix.diagonal_one.symm]
    simp; ring
  refine ⟨fun h ↦ by simp_rw [hber1 h]; exact (diag_k_affine_int hd one_pos η' h _ _).1,
    fun h ↦ by simp_rw [hber2 h]; exact (diag_k_affine_int hd one_pos η' h _ _).1, ?_, ?_,
    fun r ↦ ?_⟩
  · have hk (h : Fin K → ℝ) : ∫ k, berezinIntegral K
        ((hAlg K p₁ h k * hHatAlg K p₂ h k) * corrSusyWeight K 1 1 η' h k) =
        (cK / 2 * M'.det * (h p₁ : ℂ) * (η' h p₂ : ℂ)) *
          Complex.exp (-∑ p : Fin K, (η' h p : ℂ) ^ 2 / (4 * (1 : ℂ) * (d p : ℂ))) := by
      simp_rw [hber1 h]; rw [(diag_k_affine_int hd one_pos η' h _ _).2]
      simp only [zero_sub, ite_mul, zero_mul, ite_div, zero_div, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      dsimp only [cK, d]
      simp only [Complex.ofReal_one, mul_one, div_one]
      rw [show Complex.I / 2 * (Complex.I * (h p₁ : ℂ) * M'.det * (η' h p₂ : ℂ)) =
          (Complex.I * Complex.I) * ((h p₁ : ℂ) * M'.det * (η' h p₂ : ℂ)) / 2 by ring,
        Complex.I_mul_I]
      ring
    simp_rw [hk]
    let C := ‖cK / 2 * M'.det‖ * Cη
    refine poly_cexp_quad_int hd one_pos η' hη'_c hb (by simpa [d] using hη'_lb)
      ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply p₁))).mul
        (Complex.continuous_ofReal.comp ((continuous_apply p₂).comp hη'_c)))
      (C := C * (K : ℝ)) fun h ↦ ?_
    have hsqK := sum_abs_sq_le_card h
    have hp1 : |h p₁| ≤ ∑ q : Fin K, |h q| :=
      Finset.single_le_sum (fun q _ ↦ abs_nonneg (h q)) (Finset.mem_univ p₁)
    have hsum_nn : 0 ≤ ∑ q : Fin K, (h q) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [norm_mul (cK / 2 * M'.det * _), norm_mul (cK / 2 * M'.det), Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    change ‖cK / 2 * M'.det‖ * |h p₁| * |η' h p₂| ≤ (C * (K : ℝ)) * (1 + ∑ q : Fin K, (h q) ^ 2)
    calc ‖cK / 2 * M'.det‖ * |h p₁| * |η' h p₂|
        ≤ ‖cK / 2 * M'.det‖ * (∑ q, |h q|) * (Cη * ∑ q, |h q|) := by
          gcongr; exact hη'_bd h p₂
      _ = C * (∑ q, |h q|) ^ 2 := by dsimp only [C]; ring
      _ ≤ C * ((K : ℝ) * (1 + ∑ q, (h q) ^ 2)) := by gcongr; linarith
      _ = (C * (K : ℝ)) * (1 + ∑ q, (h q) ^ 2) := by ring
  · have hk (h : Fin K → ℝ) : ∫ k, berezinIntegral K
        ((grassmannGen K p₁ * grassmannConjGen K p₂) * corrSusyWeight K 1 1 η' h k) =
        (cK * (-M'.adjugate p₁ p₂)) *
          Complex.exp (-∑ p : Fin K, (η' h p : ℂ) ^ 2 / (4 * (1 : ℂ) * (d p : ℂ))) := by
      simp_rw [hber2 h]
      change ∫ k : Fin K → ℝ, (-M'.adjugate p₁ p₂ + ∑ q : Fin K, (0 : Fin K → ℂ) q * (k q : ℂ)) *
        Complex.exp (-corrSusyBos K (Matrix.diagonal d) 1 η' h k) = _
      rw [(diag_k_affine_int hd one_pos η' h (-M'.adjugate p₁ p₂) 0).2]
      simp [cK, d]
    simp_rw [hk]
    exact poly_cexp_quad_int hd one_pos η' hη'_c hb (by simpa [d] using hη'_lb) continuous_const
      fun h ↦ le_mul_of_one_le_right (norm_nonneg _)
        (by linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ sq_nonneg (h p)])
  · refine hibp_const_mul_h_diag hd one_pos one_pos hd_min η' _ (-M'.adjugate r p₂) p₁
      (fun h k ↦ ?_) hη'_diff dη' hdη' hb hCη hη'_bd (by simpa [d] using hη'_lb)
    have hcomm : grassmannGen K r * ((hAlg K p₁ h k * grassmannConjGen K p₂) *
        corrSusyWeight K 1 1 η' h k) = ((h p₁ : ℂ) • (grassmannGen K r * grassmannConjGen K p₂)) *
        corrSusyWeight K 1 1 η' h k := by
      rw [hAlg_def, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, ← mul_assoc, smul_mul_assoc]
    rw [hcomm, corrSusyWeight_eq_smul_exp, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
      berezinIntegral_gen_mul_conjGen_exp_quadratic, smul_eq_mul, smul_eq_mul, hM' h,
      show (1 : Matrix (Fin K) (Fin K) ℝ) = Matrix.diagonal d from Matrix.diagonal_one.symm]
    ring

theorem adj_ps1_admissible_one {K : ℕ} (u gradH : (Fin K → ℝ) → Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℂ) (hB : ∀ h, corrAdjSusyMat K 1 u gradH h = B)
    (hsum0 : ∀ h, (∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) = 0)
    (hu_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hg_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (dη : Fin K → Fin K → ℝ)
    (hdη : ∀ h p r, fderiv ℝ (fun v ↦ u v p + gradH v p) h (Pi.single r 1) = dη p r)
    {b Cη Cf : ℝ} (hb : 0 < b) (hCη : 0 ≤ Cη)
    (hη_bd : ∀ h p, |u h p + gradH h p| ≤ Cη * ∑ q : Fin K, |h q|)
    (hη_lb : ∀ h : Fin K → ℝ,
      b * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, (u h p + gradH h p) ^ 2 / (4 * 1 * 1))
    (p₁ : Fin K) (hbd_u : ∀ q h, |h p₁ * u h q| ≤ Cf * (1 + ∑ p : Fin K, (h p) ^ 2)) :
    (∀ q h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (∑ l : Fin K, ((1⁻¹ : Matrix (Fin K) (Fin K) ℝ) q l : ℂ) * (u h l : ℂ))) *
        corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    (∀ q h, Integrable (fun k ↦ berezinIntegral K
      (((1 : ℂ) • (hAlg K p₁ h k * hHatAlg K q h k)) * corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    (∀ q h, Integrable (fun k ↦ berezinIntegral K
      (((1 : ℂ) • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    (∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (∑ l : Fin K, ((1⁻¹ : Matrix (Fin K) (Fin K) ℝ) q l : ℂ) * (u h l : ℂ))) *
        corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    (∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((1 : ℂ) • (hAlg K p₁ h k * hHatAlg K q h k)) * corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    (∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((1 : ℂ) • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    (∀ q r, IsHIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K 1 1 u).cH r *
      ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    (∀ q r, IsKIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K 1 1 u).cK r h *
      ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K 1 1 u gradH h k))) := by
  let d : Fin K → ℝ := fun _ ↦ 1
  have hd : ∀ p, (0 : ℝ) < d p := fun _ ↦ one_pos
  have hd_min : ∀ p, (1 : ℝ) ≤ d p := fun _ ↦ le_rfl
  have hD_pos := diag_pos_quad (K := K) hd_min
  have hB_diag : ∀ h, corrAdjSusyMat K (Matrix.diagonal d) u gradH h = B := fun h ↦ by
    rw [Matrix.diagonal_one]; exact hB h
  have hη_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p + d p * gradH v p) h := fun h p ↦
    (hu_diff h p).fun_add ((hg_diff h p).const_mul (d p))
  have hη_c : Continuous fun h p ↦ u h p + d p * gradH h p := continuous_pi fun p ↦
    continuous_iff_continuousAt.mpr fun h ↦ (hη_diff h p).continuousAt
  have h_u (q : Fin K) := adj_int_scalar_diag hd one_pos u gradH B hB_diag hsum0 hη_c hb
    (by simpa [d] using hη_lb) p₁ (fun h ↦ u h q)
    (continuous_iff_continuousAt.mpr fun h ↦ (hu_diff h q).continuousAt) (hbd_u q)
  have h_hat (q : Fin K) := adj_int_hat_diag hd one_pos u gradH B hB_diag hsum0 hη_c hb hCη
    (by simpa [d] using hη_bd) (by simpa [d] using hη_lb) 1 p₁ q
  have h_grass (q : Fin K) := adj_int_grass_diag hd one_pos u gradH B hB_diag hsum0 hη_c hb
    (by simpa [d] using hη_lb) 1 p₁ q
  have h1inv : (1⁻¹ : Matrix (Fin K) (Fin K) ℝ) = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  refine ⟨fun q h ↦ by
      simpa only [d, Matrix.diagonal_one, h1inv, Matrix.one_apply, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using (h_u q).1 h,
    fun q h ↦ by simpa [d, Matrix.diagonal_one] using (h_hat q).1 h,
    fun q h ↦ by simpa [d, Matrix.diagonal_one] using (h_grass q).1 h,
    fun q ↦ by
      simpa only [d, Matrix.diagonal_one, h1inv, Matrix.one_apply, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using (h_u q).2,
    fun q ↦ by simpa [d, Matrix.diagonal_one] using (h_hat q).2,
    fun q ↦ by simpa [d, Matrix.diagonal_one] using (h_grass q).2,
    fun q r ↦ ?_,
    fun q r ↦ ps1_kibp_adj Matrix.isSymm_one one_pos one_pos hD_pos u gradH p₁ q r⟩
  have h0 := ps_hibp_adj_diag hd one_pos one_pos hd_min u gradH B hB_diag hsum0 hη_diff dη
    (fun h p r ↦ by simpa [d] using hdη h p r) hb hCη (by simpa [d] using hη_bd)
    (by simpa [d] using hη_lb) p₁ q r
  simpa only [d, Matrix.diagonal_one, corrPs1DerivDisc_cH, Complex.ofReal_one] using h0

theorem adj_ps2_admissible_one {K : ℕ} (u gradH : (Fin K → ℝ) → Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℂ) (hB : ∀ h, corrAdjSusyMat K 1 u gradH h = B)
    (hsum0 : ∀ h, (∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) = 0)
    (hu_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hg_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (dη : Fin K → Fin K → ℝ)
    (hdη : ∀ h p r, fderiv ℝ (fun v ↦ u v p + gradH v p) h (Pi.single r 1) = dη p r)
    {b Cη Cf : ℝ} (hb : 0 < b) (hCη : 0 ≤ Cη)
    (hη_bd : ∀ h p, |u h p + gradH h p| ≤ Cη * ∑ q : Fin K, |h q|)
    (hη_lb : ∀ h : Fin K → ℝ,
      b * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, (u h p + gradH h p) ^ 2 / (4 * 1 * 1))
    (p₁ p₂ : Fin K) (hbd_g : ∀ h, |h p₁ * gradH h p₂| ≤ Cf * (1 + ∑ p : Fin K, (h p) ^ 2)) :
    (∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    (∀ h, Integrable (fun k ↦ berezinIntegral K
      (((1 : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    (∀ h, Integrable (fun k ↦ berezinIntegral K
      (((1 : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K 1 1 u gradH h k)) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((1 : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K 1 1 u gradH h k)) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((1 : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K 1 1 u gradH h k)) ∧
    (∀ r, IsHIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K 1 gradH).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    (∀ r, IsKIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K 1 gradH).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K 1 1 u gradH h k))) := by
  let d : Fin K → ℝ := fun _ ↦ 1
  have hd : ∀ p, (0 : ℝ) < d p := fun _ ↦ one_pos
  have hd_min : ∀ p, (1 : ℝ) ≤ d p := fun _ ↦ le_rfl
  have hD_pos := diag_pos_quad (K := K) hd_min
  have hB_diag : ∀ h, corrAdjSusyMat K (Matrix.diagonal d) u gradH h = B := fun h ↦ by
    rw [Matrix.diagonal_one]; exact hB h
  have hη_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p + d p * gradH v p) h := fun h p ↦
    (hu_diff h p).fun_add ((hg_diff h p).const_mul (d p))
  have hη_c : Continuous fun h p ↦ u h p + d p * gradH h p := continuous_pi fun p ↦
    continuous_iff_continuousAt.mpr fun h ↦ (hη_diff h p).continuousAt
  have h_g := adj_int_scalar_diag hd one_pos u gradH B hB_diag hsum0 hη_c hb
    (by simpa [d] using hη_lb) p₁ (fun h ↦ gradH h p₂)
    (continuous_iff_continuousAt.mpr fun h ↦ (hg_diff h p₂).continuousAt) hbd_g
  have h_hat := adj_int_hat_diag hd one_pos u gradH B hB_diag hsum0 hη_c hb hCη
    (by simpa [d] using hη_bd) (by simpa [d] using hη_lb) 1 p₁ p₂
  have h_grass := adj_int_grass_diag hd one_pos u gradH B hB_diag hsum0 hη_c hb
    (by simpa [d] using hη_lb) 1 p₁ p₂
  refine ⟨fun h ↦ by simpa [d, Matrix.diagonal_one] using h_g.1 h,
    fun h ↦ by simpa [d, Matrix.diagonal_one] using h_hat.1 h,
    fun h ↦ by simpa [d, Matrix.diagonal_one] using h_grass.1 h,
    by simpa [d, Matrix.diagonal_one] using h_g.2,
    by simpa [d, Matrix.diagonal_one] using h_hat.2,
    by simpa [d, Matrix.diagonal_one] using h_grass.2,
    fun r ↦ ?_,
    ps2_kibp_adj Matrix.isSymm_one one_pos one_pos hD_pos u gradH p₁ p₂⟩
  have h0 := ps_hibp_adj_diag hd one_pos one_pos hd_min u gradH B hB_diag hsum0 hη_diff dη
    (fun h p r ↦ by simpa [d] using hdη h p r) hb hCη (by simpa [d] using hη_bd)
    (by simpa [d] using hη_lb) p₁ p₂ r
  simpa only [d, Matrix.diagonal_one, corrPs2DerivDisc_cH, Complex.ofReal_one] using h0

theorem fin2_c2_eq_pi :
    (∏ _p : Fin 2, (Real.pi / ((1 : ℂ) * (1 : ℝ))) ^ (1 / 2 : ℂ)) = (Real.pi : ℂ) := by
  rw [Fin.prod_univ_two, Complex.ofReal_one, mul_one, div_one,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  norm_num

theorem fin2_integral_cexp_quad_ne_zero (η : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hη_c : Continuous η) {b M : ℝ} (hb : 0 < b) (hM : 0 < M)
    (hη_lb : ∀ h : Fin 2 → ℝ, b * ∑ p : Fin 2, (h p) ^ 2 ≤ ∑ p : Fin 2, (η h p) ^ 2 / 4)
    (hη_ub : ∀ h : Fin 2 → ℝ, ∑ p : Fin 2, (η h p) ^ 2 / 4 ≤ M * ∑ p : Fin 2, (h p) ^ 2) :
    (∫ h : Fin 2 → ℝ, Complex.exp (-∑ p : Fin 2, (η h p : ℂ) ^ 2 / 4)) ≠ 0 := by
  let d : Fin 2 → ℝ := fun _ ↦ 1
  have hG_re (h : Fin 2 → ℝ) :
      Complex.exp (-∑ p : Fin 2, (η h p : ℂ) ^ 2 / 4) =
        (Real.exp (-∑ p : Fin 2, (η h p) ^ 2 / 4) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
  have hG_int : Integrable (fun h : Fin 2 → ℝ ↦
      Complex.exp (-∑ p : Fin 2, (η h p : ℂ) ^ 2 / 4)) := by
    have h0 := poly_cexp_quad_int (d := d) (fun _ ↦ one_pos) one_pos η hη_c hb
      (by simpa [d] using hη_lb) continuous_const (C := 1) fun h ↦ by
        rw [norm_one, one_mul]
        linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ sq_nonneg (h p)]
    simpa [d] using h0
  simp_rw [hG_re, integral_complex_ofReal, Complex.ofReal_ne_zero]
  have hrew (v : Fin 2 → ℝ) :
      Complex.exp (-∑ i : Fin 2, (M : ℂ) * (v i : ℂ) ^ 2 +
          ∑ i : Fin 2, (0 : Fin 2 → ℂ) i * (v i : ℂ)) =
        (Real.exp (-M * ∑ i : Fin 2, (v i) ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast
    simp only [Fin.sum_univ_two, Pi.zero_apply, zero_mul, add_zero]; ring
  have hlow_int : Integrable (fun h : Fin 2 → ℝ ↦ Real.exp (-M * ∑ p : Fin 2, (h p) ^ 2)) := by
    have hc := GaussianFourier.integrable_cexp_neg_sum_mul_add
      (b := fun _ : Fin 2 ↦ (M : ℂ)) (fun _ ↦ by simpa using hM) 0
    simp_rw [hrew] at hc
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.integrable_comp hc
  have hlow_val : (∫ h : Fin 2 → ℝ, Real.exp (-M * ∑ p : Fin 2, (h p) ^ 2)) =
      Real.pi / M := by
    have hv := GaussianFourier.integral_cexp_neg_sum_mul_add
      (b := fun _ : Fin 2 ↦ (M : ℂ)) (fun _ ↦ by simpa using hM) 0
    simp_rw [hrew, integral_complex_ofReal] at hv
    simp only [Pi.zero_apply, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_div, Complex.exp_zero, mul_one, Fin.prod_univ_two] at hv
    have hsq : ((Real.pi : ℂ) / (M : ℂ)) ^ (1 / 2 : ℂ) *
        ((Real.pi : ℂ) / (M : ℂ)) ^ (1 / 2 : ℂ) = ((Real.pi / M : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ (by simp [Real.pi_ne_zero, hM.ne'])]
      norm_num
    rw [hsq] at hv; exact Complex.ofReal_injective hv
  have hG_r_int : Integrable (fun h : Fin 2 → ℝ ↦ Real.exp (-∑ p : Fin 2, (η h p) ^ 2 / 4)) := by
    have hg : Integrable (fun h : Fin 2 → ℝ ↦ (Real.exp (-∑ p : Fin 2, (η h p) ^ 2 / 4) : ℂ)) :=
      by simpa [hG_re] using hG_int
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.integrable_comp hg
  have hmono := integral_mono hlow_int hG_r_int fun h ↦ Real.exp_le_exp.mpr (by linarith [hη_ub h])
  rw [hlow_val] at hmono
  exact (div_pos Real.pi_pos hM |>.trans_le hmono).ne'

theorem fin2_ibp_linear_int (η : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hη_c : Continuous η) (dη : Fin 2 → Fin 2 → ℝ)
    {b Cη : ℝ} (hb : 0 < b) (hCη : 0 ≤ Cη)
    (hη_bd : ∀ h p, |η h p| ≤ Cη * ∑ j : Fin 2, |h j|)
    (hη_lb : ∀ h : Fin 2 → ℝ, b * ∑ p : Fin 2, (h p) ^ 2 ≤ ∑ p : Fin 2, (η h p) ^ 2 / 4)
    (q r : Fin 2) :
    Integrable (fun h : Fin 2 → ℝ ↦ ((if q = r then (1 : ℂ) else 0) -
        (1 / 2 : ℂ) * (h q : ℂ) * ∑ p : Fin 2, (η h p : ℂ) * (dη p r : ℂ)) *
      Complex.exp (-∑ p : Fin 2, (η h p : ℂ) ^ 2 / 4)) := by
  let d : Fin 2 → ℝ := fun _ ↦ 1
  have hcont_sum : Continuous fun h : Fin 2 → ℝ ↦ ∑ p : Fin 2, (η h p : ℂ) * (dη p r : ℂ) :=
    continuous_sum_of Finset.univ (fun p (h : Fin 2 → ℝ) ↦ (η h p : ℂ) * (dη p r : ℂ))
      fun p _ ↦ (Complex.continuous_ofReal.comp ((continuous_apply p).comp hη_c)).mul
        continuous_const
  let C := 1 + Cη * (|dη 0 r| + |dη 1 r|)
  have h0 : Integrable (fun h : Fin 2 → ℝ ↦ ((if q = r then (1 : ℂ) else 0) -
        (1 / 2 : ℂ) * (h q : ℂ) * ∑ p : Fin 2, (η h p : ℂ) * (dη p r : ℂ)) *
      Complex.exp (-∑ p : Fin 2, (η h p : ℂ) ^ 2 / (4 * (1 : ℂ) * (d p : ℂ)))) := by
    refine poly_cexp_quad_int (d := d) (fun _ ↦ one_pos) one_pos η hη_c hb
      (by simpa [d] using hη_lb) (continuous_const.sub ((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply q))).mul hcont_sum)) (C := C)
      fun h ↦ ?_
    have hq : |h q| ≤ ∑ j : Fin 2, |h j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (h j)) (Finset.mem_univ q)
    have hsq2 : (∑ j : Fin 2, |h j|) ^ 2 ≤ 2 * (1 + ∑ j : Fin 2, (h j) ^ 2) := by
      have := sum_abs_sq_le_card h; push_cast at this; linarith
    have hsum_nn : 0 ≤ ∑ j : Fin 2, (h j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : ‖if q = r then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    have h2 : ‖(1 / 2 : ℂ) * (h q : ℂ) * ∑ p : Fin 2, (η h p : ℂ) * (dη p r : ℂ)‖ ≤
        Cη * (|dη 0 r| + |dη 1 r|) * (1 + ∑ j : Fin 2, (h j) ^ 2) := by
      have hs : ‖∑ p : Fin 2, (η h p : ℂ) * (dη p r : ℂ)‖ ≤
          Cη * (∑ j : Fin 2, |h j|) * (|dη 0 r| + |dη 1 r|) := by
        rw [Fin.sum_univ_two]; refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h0' := mul_le_mul_of_nonneg_right (hη_bd h 0) (abs_nonneg (dη 0 r))
        have h1' := mul_le_mul_of_nonneg_right (hη_bd h 1) (abs_nonneg (dη 1 r))
        nlinarith
      rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_real,
        Real.norm_eq_abs]
      calc (1 / 2 : ℝ) * |h q| * ‖∑ p : Fin 2, (η h p : ℂ) * (dη p r : ℂ)‖
          ≤ (1 / 2 : ℝ) * (∑ j, |h j|) * (Cη * (∑ j, |h j|) * (|dη 0 r| + |dη 1 r|)) := by gcongr
        _ = (Cη * (|dη 0 r| + |dη 1 r|) / 2) * (∑ j, |h j|) ^ 2 := by ring
        _ ≤ (Cη * (|dη 0 r| + |dη 1 r|) / 2) * (2 * (1 + ∑ j, (h j) ^ 2)) := by gcongr
        _ = _ := by ring
    exact (norm_sub_le _ _).trans (by
      calc ‖if q = r then (1 : ℂ) else 0‖ +
            ‖(1 / 2 : ℂ) * (h q : ℂ) * ∑ p, (η h p : ℂ) * (dη p r : ℂ)‖
          ≤ 1 + Cη * (|dη 0 r| + |dη 1 r|) * (1 + ∑ j, (h j) ^ 2) := add_le_add h1 h2
        _ ≤ C * (1 + ∑ j, (h j) ^ 2) := by dsimp only [C]; nlinarith [hsum_nn])
  simpa [d] using h0

theorem fin2_ibp_linear_cexp (η : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hη_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ η v p) h) (dη : Fin 2 → Fin 2 → ℝ)
    (hdη : ∀ h p r, fderiv ℝ (fun v ↦ η v p) h (Pi.single r 1) = dη p r)
    {b Cη : ℝ} (hb : 0 < b) (hCη : 0 ≤ Cη)
    (hη_bd : ∀ h p, |η h p| ≤ Cη * ∑ j : Fin 2, |h j|)
    (hη_lb : ∀ h : Fin 2 → ℝ, b * ∑ p : Fin 2, (h p) ^ 2 ≤ ∑ p : Fin 2, (η h p) ^ 2 / 4)
    (q r : Fin 2) :
    (∫ h : Fin 2 → ℝ, ((if q = r then (1 : ℂ) else 0) -
        (1 / 2 : ℂ) * (h q : ℂ) * ∑ p : Fin 2, (η h p : ℂ) * (dη p r : ℂ)) *
      Complex.exp (-∑ p : Fin 2, (η h p : ℂ) ^ 2 / 4)) = 0 := by
  let d : Fin 2 → ℝ := fun _ ↦ 1
  let G : (Fin 2 → ℝ) → ℂ := fun h ↦ Complex.exp (-∑ p : Fin 2, (η h p : ℂ) ^ 2 / 4)
  let f : (Fin 2 → ℝ) → ℂ := fun h ↦ (h q : ℂ) * G h
  have hη_c : Continuous η := continuous_pi fun p ↦
    continuous_iff_continuousAt.mpr fun h ↦ (hη_diff h p).continuousAt
  have hq_fd (h : Fin 2 → ℝ) : HasFDerivAt (fun v : Fin 2 → ℝ ↦ (v q : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q)) h :=
    Complex.ofRealCLM.hasFDerivAt.comp h
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q).hasFDerivAt
  have hG_fd (h : Fin 2 → ℝ) : HasFDerivAt G
      (G h • (-(1 / 2 : ℂ) • ∑ p : Fin 2, (η h p : ℂ) •
        (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η v p) h)))) h := by
    have hsum : HasFDerivAt (fun v ↦ -∑ p : Fin 2, (η v p : ℂ) ^ 2 / 4)
        (-(1 / 2 : ℂ) • ∑ p : Fin 2, (η h p : ℂ) •
          (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η v p) h))) h := by
      have hterm (p : Fin 2) : HasFDerivAt (fun v ↦ (η v p : ℂ) ^ 2 / 4)
          (((η h p : ℂ) / 2) • (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η v p) h))) h := by
        have hηc := Complex.ofRealCLM.hasFDerivAt.comp h (hη_diff h p).hasFDerivAt
        have heq : (fun v ↦ (η v p : ℂ) ^ 2 / 4) =
            fun v ↦ (η v p : ℂ) * (η v p : ℂ) * (1 / 4 : ℂ) := funext fun v ↦ by ring
        rw [heq]
        refine ((hηc.mul hηc).mul_const (1 / 4 : ℂ)).congr_fderiv ?_
        ext v; simp [smul_eq_mul]; ring
      have hs := (HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hterm p).fun_neg
      refine hs.congr_fderiv ?_
      ext v
      simp only [FunLike.coe_neg, FunLike.coe_smul, FunLike.coe_sum, Pi.neg_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
    simpa [G] using hsum.cexp
  have hf_fd (h : Fin 2 → ℝ) := (hq_fd h).mul (hG_fd h)
  have hf_fd_eq (h : Fin 2 → ℝ) : fderiv ℝ f h (Pi.single r 1) =
      ((if q = r then (1 : ℂ) else 0) -
        (1 / 2 : ℂ) * (h q : ℂ) * ∑ p : Fin 2, (η h p : ℂ) * (dη p r : ℂ)) * G h := by
    change fderiv ℝ ((fun v : Fin 2 → ℝ ↦ (v q : ℂ)) * G) h (Pi.single r 1) = _
    rw [(hf_fd h).fderiv]
    simp only [add_apply, FunLike.coe_smul, FunLike.coe_sum, ContinuousLinearMap.comp_apply,
      Pi.smul_apply, Finset.sum_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
      smul_eq_mul, hdη]
    ring
  have hf_int : Integrable f := by
    have h0 := poly_cexp_quad_int (d := d) (fun _ ↦ one_pos) one_pos η hη_c hb
      (by simpa [d] using hη_lb) (Complex.continuous_ofReal.comp (continuous_apply q)) (C := 1)
      fun h ↦ by
        have hq : |h q| ≤ 1 + (h q) ^ 2 := by nlinarith [sq_abs (h q), sq_nonneg (|h q| - 1)]
        have hs : (h q) ^ 2 ≤ ∑ p : Fin 2, (h p) ^ 2 :=
          Finset.single_le_sum (fun p _ ↦ sq_nonneg (h p)) (Finset.mem_univ q)
        simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, one_mul]
        linarith
    simpa [f, G, d] using h0
  have hdf_int : Integrable (fun h ↦ fderiv ℝ f h (Pi.single r 1)) := by
    simp_rw [hf_fd_eq]
    exact fin2_ibp_linear_int η hη_c dη hb hCη hη_bd hη_lb q r
  have hf_diff : ∀ h : Fin 2 → ℝ, DifferentiableAt ℝ f h := fun h ↦
    (hf_fd h).differentiableAt
  have hibp := integral_fderiv_coord_eq_zero r hf_diff hf_int hdf_int
  simp_rw [hf_fd_eq] at hibp
  exact hibp

theorem fin2_linear_diff_fd (A : Fin 2 → Fin 2 → ℝ) :
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦
      ![A 0 0 * h 0 + A 0 1 * h 1, A 1 0 * h 0 + A 1 1 * h 1]
    (∀ h p, DifferentiableAt ℝ (fun v ↦ f v p) h) ∧
    (∀ h a b, fderiv ℝ (fun v ↦ f v a) h (Pi.single b 1) = A a b) ∧
    (∀ h a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ f y a) v (Pi.single b 1)) h) ∧
    (∀ h a b c, fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ f y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ f y a) v (Pi.single c 1)) h (Pi.single b 1)) := by
  intro f
  let L0 : (Fin 2 → ℝ) →L[ℝ] ℝ := (A 0 0 : ℝ) • ContinuousLinearMap.proj (R := ℝ) 0 +
    (A 0 1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) 1
  let L1 : (Fin 2 → ℝ) →L[ℝ] ℝ := (A 1 0 : ℝ) • ContinuousLinearMap.proj (R := ℝ) 0 +
    (A 1 1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) 1
  have hd : ∀ h p, DifferentiableAt ℝ (fun v ↦ f v p) h := fun h p ↦ by
    fin_cases p
    · change DifferentiableAt ℝ L0 h; exact L0.differentiableAt
    · change DifferentiableAt ℝ L1 h; exact L1.differentiableAt
  have hfd (h : Fin 2 → ℝ) (a b : Fin 2) :
      fderiv ℝ (fun v ↦ f v a) h (Pi.single b 1) = A a b := by
    fin_cases a
    · change (fderiv ℝ L0 h) (Pi.single b 1) = A 0 b
      rw [L0.fderiv]; fin_cases b <;> simp [L0]
    · change (fderiv ℝ L1 h) (Pi.single b 1) = A 1 b
      rw [L1.fderiv]; fin_cases b <;> simp [L1]
  exact ⟨hd, hfd, fun h a b ↦ by simp_rw [hfd]; exact differentiableAt_const _,
    fun h a b c ↦ by simp [hfd]⟩

theorem fin2_pathExpectation_h1_lin_ne_zero (η : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ h, corrSusyMat 2 η h = M) (hM_det : M.det ≠ 0)
    (hη_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ η v p) h) (dη : Fin 2 → Fin 2 → ℝ)
    (hdη : ∀ h p r, fderiv ℝ (fun v ↦ η v p) h (Pi.single r 1) = dη p r)
    {b m Cη Cf : ℝ} (hb : 0 < b) (hm : 0 < m) (hCη : 0 ≤ Cη)
    (hη_bd : ∀ h p, |η h p| ≤ Cη * ∑ j : Fin 2, |h j|)
    (hη_lb : ∀ h : Fin 2 → ℝ, b * ∑ p : Fin 2, (h p) ^ 2 ≤ ∑ p : Fin 2, (η h p) ^ 2 / 4)
    (hη_ub : ∀ h : Fin 2 → ℝ, ∑ p : Fin 2, (η h p) ^ 2 / 4 ≤ m * ∑ p : Fin 2, (h p) ^ 2)
    (f : (Fin 2 → ℝ) → ℝ) (hf_c : Continuous f)
    (hf_bd : ∀ h, |h 1 * f h| ≤ Cf * (1 + ∑ p : Fin 2, (h p) ^ 2))
    (α β γ : ℂ) (hγ : γ ≠ 0)
    (hlin : ∀ h : Fin 2 → ℝ, (h 1 : ℂ) * (f h : ℂ) + γ =
      α * (1 - (1 / 2 : ℂ) * (h 1 : ℂ) * ∑ p : Fin 2, (η h p : ℂ) * (dη p 1 : ℂ)) +
      β * (0 - (1 / 2 : ℂ) * (h 1 : ℂ) * ∑ p : Fin 2, (η h p : ℂ) * (dη p 0 : ℂ))) :
    pathExpectation 2 (corrSusyWeight 2 1 1 η) (fun h k ↦
      hAlg 2 1 h k * algebraMap ℂ (ComplexGrassmannAlgebra 2) (f h : ℂ)) ≠ 0 := by
  let d : Fin 2 → ℝ := fun _ ↦ 1
  have hd : ∀ p, (0 : ℝ) < d p := fun _ ↦ one_pos
  have hη_c : Continuous η := continuous_pi fun p ↦
    continuous_iff_continuousAt.mpr fun h ↦ (hη_diff h p).continuousAt
  let G : (Fin 2 → ℝ) → ℂ := fun h ↦ Complex.exp (-∑ p : Fin 2, (η h p : ℂ) ^ 2 / 4)
  have hk (h : Fin 2 → ℝ) : ∫ k, berezinIntegral 2 ((hAlg 2 1 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (f h : ℂ)) * corrSusyWeight 2 1 1 η h k) =
      (M.det * (Real.pi : ℂ)) * ((h 1 : ℂ) * (f h : ℂ) * G h) := by
    have hber (k : Fin 2 → ℝ) : berezinIntegral 2 ((hAlg 2 1 h k *
          algebraMap ℂ (ComplexGrassmannAlgebra 2) (f h : ℂ)) * corrSusyWeight 2 1 1 η h k) =
        (M.det * (h 1 : ℂ) * (f h : ℂ) + ∑ j : Fin 2, (0 : ℂ) * (k j : ℂ)) *
          Complex.exp (-corrSusyBos 2 (Matrix.diagonal d) 1 η h k) := by
      rw [hAlg_def, ← map_mul, ← Algebra.smul_def, corrSusyWeight_eq_smul_exp, map_smul, map_smul,
        berezinIntegral_exp_quadratic, smul_eq_mul, smul_eq_mul, hM h,
        show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal d from Matrix.diagonal_one.symm]
      simp; ring
    simp_rw [hber]
    have hk2 := (diag_k_affine_int hd one_pos η h (M.det * (h 1 : ℂ) * (f h : ℂ)) 0).2
    simp only [Pi.zero_apply, zero_mul, zero_div, Finset.sum_const_zero, d,
      Fin.prod_univ_two] at hk2
    norm_num at hk2
    rw [← Complex.cpow_add _ _ (by simp [Real.pi_ne_zero])] at hk2
    norm_num at hk2
    simpa [G, d] using hk2.trans (by ring)
  have hG_int : Integrable G := by
    have h0 := poly_cexp_quad_int hd one_pos η hη_c hb (by simpa [d] using hη_lb)
      continuous_const (C := 1) fun h ↦ by
        rw [norm_one, one_mul]
        linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ sq_nonneg (h p)]
    simpa [G, d] using h0
  have hf_int : Integrable (fun h : Fin 2 → ℝ ↦ (h 1 : ℂ) * (f h : ℂ) * G h) := by
    have h0 := poly_cexp_quad_int hd one_pos η hη_c hb (by simpa [d] using hη_lb)
      ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul
        (Complex.continuous_ofReal.comp hf_c)) (C := Cf) fun h ↦ by
          simp only [Pi.mul_apply, Function.comp_apply, ← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_eq_abs]; exact hf_bd h
    simpa [G, d] using h0
  have hint1 := fin2_ibp_linear_int η hη_c dη hb hCη hη_bd hη_lb 1 1
  have hint0 := fin2_ibp_linear_int η hη_c dη hb hCη hη_bd hη_lb 1 0
  have hibp1 := fin2_ibp_linear_cexp η hη_diff dη hdη hb hCη hη_bd hη_lb 1 1
  have hibp0 := fin2_ibp_linear_cexp η hη_diff dη hdη hb hCη hη_bd hη_lb 1 0
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hint1 hint0 hibp1 hibp0
  have hzero : (∫ h : Fin 2 → ℝ, ((h 1 : ℂ) * (f h : ℂ) + γ) * G h) = 0 := by
    have hrw : (fun h : Fin 2 → ℝ ↦ ((h 1 : ℂ) * (f h : ℂ) + γ) * G h) = fun h ↦
        α * ((1 - (1 / 2 : ℂ) * (h 1 : ℂ) * ∑ p : Fin 2, (η h p : ℂ) * (dη p 1 : ℂ)) * G h) +
        β * ((0 - (1 / 2 : ℂ) * (h 1 : ℂ) * ∑ p : Fin 2, (η h p : ℂ) * (dη p 0 : ℂ)) * G h) :=
      funext fun h ↦ by
        have hl := hlin h
        calc ((h 1 : ℂ) * (f h : ℂ) + γ) * G h = (α * _ + β * _) * G h := by rw [hl]
          _ = _ := by ring
    rw [hrw, integral_add (hint1.const_mul α) (hint0.const_mul β), integral_const_mul,
      integral_const_mul, hibp1, hibp0]; ring
  have hsplit : (∫ h : Fin 2 → ℝ, ((h 1 : ℂ) * (f h : ℂ) + γ) * G h) =
      (∫ h : Fin 2 → ℝ, (h 1 : ℂ) * (f h : ℂ) * G h) + γ * ∫ h : Fin 2 → ℝ, G h := by
    simp_rw [add_mul]
    rw [integral_add hf_int (hG_int.const_mul γ), integral_const_mul]
  have hint_eq : (∫ h : Fin 2 → ℝ, (h 1 : ℂ) * (f h : ℂ) * G h) = -γ * ∫ h : Fin 2 → ℝ, G h :=
    eq_neg_of_add_eq_zero_left (by rw [← hsplit, hzero]) |>.trans (by ring)
  rw [pathExpectation_def, pathIntegral_def]; simp_rw [hk, integral_const_mul, hint_eq]
  exact mul_ne_zero (mul_ne_zero hM_det (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (mul_ne_zero (neg_ne_zero.mpr hγ) (fin2_integral_cexp_quad_ne_zero η hη_c hb hm hη_lb hη_ub))

theorem fin3_shear1_integral_eq {c : (Fin 3 → ℝ) → ℝ}
    (hc : ∀ v w : Fin 3 → ℝ, v 0 = w 0 → v 2 = w 2 → c v = c w)
    (hc_m : Measurable fun x : Fin 2 → ℝ ↦ c ![x 0, 0, x 1])
    {f : (Fin 3 → ℝ) → ℂ} (hf : Integrable f) :
    (∫ v : Fin 3 → ℝ, f (Function.update v 1 (v 1 + c v))) = ∫ v : Fin 3 → ℝ, f v := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let e : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) σ
  have he : MeasurePreserving (⇑e) volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ ℝ) σ
  have hsh := shear0_integral_eq hc_m (he.integrable_comp_of_integrable hf)
  have he_app (v : Fin 3 → ℝ) (i : Fin 3) : e v i = v (σ.symm i) := by
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
  have hpre (v : Fin 3 → ℝ) :
      e (Function.update v 0 (v 0 + c ![Fin.tail v 0, 0, Fin.tail v 1])) =
        Function.update (e v) 1 ((e v) 1 + c (e v)) := by
    ext i; fin_cases i
    · change e (Function.update v 0 (v 0 + c ![Fin.tail v 0, 0, Fin.tail v 1])) 0 =
        Function.update (e v) 1 ((e v) 1 + c (e v)) 0
      simp [he_app, σ]
    · change e (Function.update v 0 (v 0 + c ![Fin.tail v 0, 0, Fin.tail v 1])) 1 =
        Function.update (e v) 1 ((e v) 1 + c (e v)) 1
      rw [he_app, he_app]
      have hs1 : σ.symm 1 = 0 := by decide
      rw [hs1, Function.update_self, Function.update_self]
      congr 1
      refine hc _ _ ?_ ?_
      · simp [he_app, σ, Fin.tail]
      · simp [he_app, σ, Fin.tail, Equiv.swap_apply_of_ne_of_ne]
    · change e (Function.update v 0 (v 0 + c ![Fin.tail v 0, 0, Fin.tail v 1])) 2 =
        Function.update (e v) 1 ((e v) 1 + c (e v)) 2
      simp [he_app, σ, Equiv.swap_apply_of_ne_of_ne]
  dsimp only [Function.comp_apply] at hsh
  simp_rw [hpre] at hsh
  rwa [he.integral_comp' (g := fun w ↦ f (Function.update w 1 (w 1 + c w))),
    he.integral_comp' (g := f)] at hsh

theorem fin3_neg0_integral_eq {f : (Fin 3 → ℝ) → ℂ} (_hf : Integrable f) :
    (∫ v : Fin 3 → ℝ, f (Function.update v 0 (-v 0))) = ∫ v : Fin 3 → ℝ, f v := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  let neg0 : (ℝ × (Fin 2 → ℝ)) ≃ᵐ (ℝ × (Fin 2 → ℝ)) :=
    ⟨Equiv.prodCongr (Equiv.neg ℝ) (Equiv.refl (Fin 2 → ℝ)),
      ((continuous_neg.comp continuous_fst).prodMk continuous_snd).measurable,
      ((continuous_neg.comp continuous_fst).prodMk continuous_snd).measurable⟩
  have hneg : MeasurePreserving (⇑neg0) volume volume :=
    ⟨neg0.measurable, by
      rw [Measure.volume_eq_prod]
      exact ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)).map_eq⟩
  have heq : (fun p : ℝ × (Fin 2 → ℝ) ↦ f (Function.update (e p) 0 (-e p 0))) =
      fun p : ℝ × (Fin 2 → ℝ) ↦ f (e (neg0 p)) := by
    ext p; congr 1; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e, neg0] <;> rfl
  rw [← he.integral_comp' (g := fun v ↦ f (Function.update v 0 (-v 0)))]
  rw [heq, hneg.integral_comp' (g := fun p ↦ f (e p)), he.integral_comp' (g := f)]

theorem fin3_lin_diff (A : Fin 3 → Fin 3 → ℝ) (f : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hf : f = fun h ↦ ![A 0 0 * h 0 + A 0 1 * h 1 + A 0 2 * h 2,
      A 1 0 * h 0 + A 1 1 * h 1 + A 1 2 * h 2, A 2 0 * h 0 + A 2 1 * h 1 + A 2 2 * h 2]) :
    (∀ h p, DifferentiableAt ℝ (fun v ↦ f v p) h) ∧
    (∀ h a b, fderiv ℝ (fun v ↦ f v a) h (Pi.single b 1) = A a b) ∧
    (∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ f y a) v (Pi.single b 1)) h) ∧
    (∀ h a b c, fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ f y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ f y a) v (Pi.single c 1)) h (Pi.single b 1)) := by
  let L (a : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := (A a 0 : ℝ) • ContinuousLinearMap.proj (R := ℝ) 0 +
    (A a 1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) 1 +
    (A a 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) 2
  have hfeq (a : Fin 3) : (fun v ↦ f v a) = L a := by
    rw [hf]; ext v; fin_cases a <;> simp [L, add_assoc]
  have hfd (h : Fin 3 → ℝ) (a b : Fin 3) : fderiv ℝ (fun v ↦ f v a) h (Pi.single b 1) = A a b := by
    rw [hfeq a, (L a).fderiv]; fin_cases b <;> simp [L]
  exact ⟨fun h p ↦ by rw [hfeq p]; exact (L p).differentiableAt, hfd,
    fun h a b ↦ by simp_rw [hfd]; exact differentiableAt_const _, fun h a b c ↦ by simp [hfd]⟩

/-- Explicit `3 × 3` symmetric positive-definite diffusion matrix for the `K = 3` correlated-noise
witness. -/
noncomputable def fin3CorrD : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(2 : ℝ), 1, 0; 1, 2, 0; 0, 0, 1]

theorem fin3CorrD_eq : fin3CorrD = !![(2 : ℝ), 1, 0; 1, 2, 0; 0, 0, 1] := by
  unfold fin3CorrD; rfl

theorem fin3CorrD_pos_quad (v : Fin 3 → ℝ) :
    (1 : ℝ) * ∑ p : Fin 3, (v p) ^ 2 ≤
      ∑ p : Fin 3, ∑ q : Fin 3, fin3CorrD p q * v p * v q := by
  simp [Fin.sum_univ_three, fin3CorrD]
  nlinarith [sq_nonneg (v 0 + v 1)]

theorem fin3_poly_cexp_k_int (η : (Fin 3 → ℝ) → Fin 3 → ℝ) (h : Fin 3 → ℝ) (a b₀ b₁ b₂ : ℂ) :
    Integrable (fun k : Fin 3 → ℝ ↦
      (a + (b₀ * (k 0 : ℂ) + b₁ * (k 1 : ℂ) + b₂ * (k 2 : ℂ))) *
        Complex.exp (-corrSusyBos 3 fin3CorrD 1 η h k)) := by
  refine integrable_quad_cexp_fin (b := 1) one_pos ?_ (‖a‖ + ‖b₀‖ + ‖b₁‖ + ‖b₂‖ + 1) fun k ↦ ?_
  · simp_rw [corrSusyBos_def]; exact Continuous.aestronglyMeasurable (by fun_prop)
  rw [norm_mul, norm_cexp_neg_corrSusyBos]
  have hdk := fin3CorrD_pos_quad k
  have hk (q : Fin 3) : |k q| ≤ 1 + ∑ p : Fin 3, (k p) ^ 2 := by
    have hq : |k q| ≤ 1 + (k q) ^ 2 := by nlinarith [sq_abs (k q), sq_nonneg (|k q| - 1)]
    linarith [Finset.single_le_sum (fun p _ ↦ sq_nonneg (k p)) (Finset.mem_univ q)]
  have hsum_nn : 0 ≤ ∑ p : Fin 3, (k p) ^ 2 := Finset.sum_nonneg fun p _ ↦ sq_nonneg (k p)
  have hpoly : ‖a + (b₀ * (k 0 : ℂ) + b₁ * (k 1 : ℂ) + b₂ * (k 2 : ℂ))‖ ≤
      (‖a‖ + ‖b₀‖ + ‖b₁‖ + ‖b₂‖ + 1) * (1 + ∑ p : Fin 3, (k p) ^ 2) := by
    have h0 := norm_add_le a (b₀ * (k 0 : ℂ) + b₁ * (k 1 : ℂ) + b₂ * (k 2 : ℂ))
    have h1 := norm_add_le (b₀ * (k 0 : ℂ) + b₁ * (k 1 : ℂ)) (b₂ * (k 2 : ℂ))
    have h2 := norm_add_le (b₀ * (k 0 : ℂ)) (b₁ * (k 1 : ℂ))
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1 h2
    nlinarith [hk 0, hk 1, hk 2, norm_nonneg a, norm_nonneg b₀, norm_nonneg b₁, norm_nonneg b₂]
  have hexp : Real.exp (-1 * ∑ p : Fin 3, ∑ q : Fin 3, fin3CorrD p q * k p * k q) ≤
      Real.exp (-(1 : ℝ) * ∑ p : Fin 3, (k p) ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

theorem fin3_k_affine_int (η : (Fin 3 → ℝ) → Fin 3 → ℝ) (h : Fin 3 → ℝ) (a b₀ b₁ b₂ : ℂ) :
    let d' : Fin 3 → ℝ := ![2, 3 / 2, 1]
    let η' : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v ↦ ![η v 0, η v 1 - η v 0 / 2, η v 2]
    (∫ k : Fin 3 → ℝ, (a + (b₀ * (k 0 : ℂ) + b₁ * (k 1 : ℂ) + b₂ * (k 2 : ℂ))) *
        Complex.exp (-corrSusyBos 3 fin3CorrD 1 η h k)) =
      (∏ p : Fin 3, (Real.pi / (1 * (d' p : ℂ))) ^ (1 / 2 : ℂ)) *
        (a - Complex.I / 2 * (b₀ * (η' h 0 : ℂ) / 2 +
          (b₁ - b₀ / 2) * (η' h 1 : ℂ) / (3 / 2 : ℂ) + b₂ * (η' h 2 : ℂ))) *
        Complex.exp (-∑ p : Fin 3, (η' h p : ℂ) ^ 2 / (4 * 1 * (d' p : ℂ))) := by
  intro d' η'
  have hd' : ∀ p : Fin 3, (0 : ℝ) < d' p := fun p ↦ by fin_cases p <;> norm_num [d']
  let b : Fin 3 → ℂ := ![b₀, b₁ - b₀ / 2, b₂]
  have hcb (k : Fin 3 → ℝ) :
      corrSusyBos 3 fin3CorrD 1 η h (Function.update k 0 (k 0 + -(Fin.tail k 0 / 2))) =
        corrSusyBos 3 (Matrix.diagonal d') 1 η' h k := by
    simp [corrSusyBos_def, Fin.sum_univ_three, fin3CorrD, d', η', Fin.tail]
    ring
  have heq : (fun k : Fin 3 → ℝ ↦
      (a + (b₀ * ((Function.update k 0 (k 0 + -(Fin.tail k 0 / 2)) 0 : ℝ) : ℂ) +
        b₁ * ((Function.update k 0 (k 0 + -(Fin.tail k 0 / 2)) 1 : ℝ) : ℂ) +
        b₂ * ((Function.update k 0 (k 0 + -(Fin.tail k 0 / 2)) 2 : ℝ) : ℂ))) *
      Complex.exp (-corrSusyBos 3 fin3CorrD 1 η h
        (Function.update k 0 (k 0 + -(Fin.tail k 0 / 2))))) =
      fun k : Fin 3 → ℝ ↦ (a + ∑ q : Fin 3, b q * (k q : ℂ)) *
        Complex.exp (-corrSusyBos 3 (Matrix.diagonal d') 1 η' h k) := by
    ext k; rw [hcb k]
    simp [Fin.sum_univ_three, b, Fin.tail]
    ring
  have h2 : (∫ k : Fin 3 → ℝ, (a + (b₀ * ((Function.update k 0 (k 0 + -(Fin.tail k 0 / 2)) 0 :
        ℝ) : ℂ) + b₁ * ((Function.update k 0 (k 0 + -(Fin.tail k 0 / 2)) 1 : ℝ) : ℂ) +
        b₂ * ((Function.update k 0 (k 0 + -(Fin.tail k 0 / 2)) 2 : ℝ) : ℂ))) *
      Complex.exp (-corrSusyBos 3 fin3CorrD 1 η h
        (Function.update k 0 (k 0 + -(Fin.tail k 0 / 2))))) =
      ∫ k : Fin 3 → ℝ, (a + ∑ q : Fin 3, b q * (k q : ℂ)) *
        Complex.exp (-corrSusyBos 3 (Matrix.diagonal d') 1 η' h k) :=
    congrArg (fun g : (Fin 3 → ℝ) → ℂ ↦ ∫ k : Fin 3 → ℝ, g k) heq
  rw [← shear0_integral_eq (n := 2) (c := fun t ↦ -(t 0 / 2)) (by fun_prop)
      (fin3_poly_cexp_k_int η h a b₀ b₁ b₂), h2, (diag_k_affine_int hd' one_pos η' h a b).2]
  simp [Fin.sum_univ_three, b, d']

end GaussianWitnessHelpers

end Papers.arxiv_2101_08766
