module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, David Aulicino, Harry
   Richman, "Counting Tripods on the Torus", arXiv:2111.01891v1,
   https://arxiv.org/abs/2111.01891, DOI: https://doi.org/10.1007/s40598-022-00216-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Algebra.Group.Matrix
public import Papers.arxiv_2111_01891.NonReducedGeneric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Generic Absence of Non-Reduced Tripods for Haar-Almost Every `SL(2, ℝ)` Lattice

Proves Theorem 1.2 of `arXiv:2111.01891v1` directly with respect to any Borel left-Haar measure
`μ` on `Matrix.SpecialLinearGroup (Fin 2) ℝ` under standard Lean axioms: for `μ`-almost every
`g ∈ SL(2, ℝ)`, the lattice `sl2ComplexLattice g` admits zero non-reduced tripods and hence
satisfies `N^{nr}(g, R) = o(R ^ 4)` and `N^{nr, prim}(g, R) = o(R ^ 4)`.

## Source correspondence

Formalizes the `SL(2, ℝ)` Haar-measure statement of `\label{theorem:AEreduced}`
(`arXiv:2111.01891v1`).
-/

public section
open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology Asymptotics
namespace Papers.arxiv_2111_01891
namespace TorusTripod
open EuclideanGeometry MeasureTheory Filter ENNReal

section SL2HaarGeneric
/-- Subtype measurable space instance on `SL(2, ℝ)` inherited from `Matrix (Fin 2) (Fin 2) ℝ`. -/
scoped instance instMeasurableSpaceSL2 :
    MeasurableSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
  Subtype.instMeasurableSpace

/-- Borel measurable space instance on `SL(2, ℝ)` inherited from `Matrix (Fin 2) (Fin 2) ℝ`. -/
scoped instance instBorelSpaceSL2 :
    BorelSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
  Subtype.borelSpace (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.det = 1)

private noncomputable def sl2Col0 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
    ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I

private noncomputable def sl2Col1 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) +
    ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) * Complex.I

private noncomputable def sl2Tau (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  sl2Col1 g / sl2Col0 g

private lemma sl2Col0_ne_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : sl2Col0 g ≠ 0 := by
  intro h0
  have him := (sl2ComplexLattice_eq_rotatedUnimodularTauLattice g).1
  change 0 < (sl2Col1 g * (sl2Col0 g)⁻¹).im at him
  rw [h0] at him
  norm_num at him

private noncomputable def sl2K (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination Real.cos_sq_add_sin_sq θ⟩

private noncomputable def sl2A {r : ℝ} (hr : 0 < r) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![r, 0; 0, r⁻¹], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, sub_zero, mul_inv_cancel₀ hr.ne']⟩

private noncomputable def sl2N (s : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, s; 0, 1], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, sub_zero]⟩

private noncomputable def sl2Iwasawa (θ s u : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  sl2K θ * sl2A (Real.exp_pos (-u / 2)) * sl2N s

private lemma sl2Col_iwasawa (θ s u : ℝ) :
    sl2Col0 (sl2Iwasawa θ s u) =
      Complex.exp ((θ : ℂ) * Complex.I) * ((Real.exp (-u / 2) : ℝ) : ℂ) ∧
    sl2Col1 (sl2Iwasawa θ s u) =
      sl2Col0 (sl2Iwasawa θ s u) * ((s : ℂ) + Complex.I * (Real.exp u : ℂ)) := by
  have hexp : Real.exp (-u / 2) * Real.exp u = (Real.exp (-u / 2))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hc0 : sl2Col0 (sl2Iwasawa θ s u) =
      Complex.exp ((θ : ℂ) * Complex.I) * ((Real.exp (-u / 2) : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I, sl2Col0, sl2Iwasawa, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul]
    simp [sl2K, sl2A, sl2N, -Complex.ofReal_exp]; ring
  refine ⟨hc0, ?_⟩
  rw [hc0, Complex.exp_mul_I, sl2Col1, sl2Iwasawa, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  simp only [sl2K, sl2A, sl2N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add, mul_one]
  have hexp_c : ((Real.exp (-u / 2) : ℝ) : ℂ) * ((Real.exp u : ℝ) : ℂ) =
      (((Real.exp (-u / 2))⁻¹ : ℝ) : ℂ) := by exact_mod_cast hexp
  push_cast [-Complex.ofReal_exp] at hexp_c ⊢
  rw [← hexp_c]; ring_nf; rw [Complex.I_sq]; ring

private lemma sl2Tau_iwasawa_mul (θ s u : ℝ) (h : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2Tau (sl2Iwasawa θ s u * h) =
      ((h.1 0 1 : ℂ) + (h.1 1 1 : ℂ) * ((s : ℂ) + Complex.I * (Real.exp u : ℂ))) /
        ((h.1 0 0 : ℂ) + (h.1 1 0 : ℂ) * ((s : ℂ) + Complex.I * (Real.exp u : ℂ))) := by
  obtain ⟨hc0_eq, hc1_eq⟩ := sl2Col_iwasawa θ s u
  have hc0_ne : sl2Col0 (sl2Iwasawa θ s u) ≠ 0 :=
    hc0_eq ▸ mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have hcol0 : sl2Col0 (sl2Iwasawa θ s u * h) = sl2Col0 (sl2Iwasawa θ s u) *
      ((h.1 0 0 : ℂ) + (h.1 1 0 : ℂ) * ((s : ℂ) + Complex.I * (Real.exp u : ℂ))) := by
    simp only [sl2Col0, sl2Col1, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at hc1_eq ⊢
    push_cast; simp only [← Complex.ofReal_exp] at hc1_eq ⊢
    linear_combination (h.1 1 0 : ℂ) * hc1_eq
  have hcol1 : sl2Col1 (sl2Iwasawa θ s u * h) = sl2Col0 (sl2Iwasawa θ s u) *
      ((h.1 0 1 : ℂ) + (h.1 1 1 : ℂ) * ((s : ℂ) + Complex.I * (Real.exp u : ℂ))) := by
    simp only [sl2Col0, sl2Col1, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at hc1_eq ⊢
    push_cast; simp only [← Complex.ofReal_exp] at hc1_eq ⊢
    linear_combination (h.1 1 1 : ℂ) * hc1_eq
  rw [sl2Tau, hcol0, hcol1, mul_div_mul_left _ _ hc0_ne]

private lemma volume_preimage_mobius_exp_null {E : Set ℂ} (hE : volume E = 0)
    (h : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    volume { q : ℝ × ℝ | ((h.1 0 1 : ℂ) + (h.1 1 1 : ℂ) * ((q.1 : ℂ) +
      Complex.I * (Real.exp q.2 : ℂ))) / ((h.1 0 0 : ℂ) + (h.1 1 0 : ℂ) *
        ((q.1 : ℂ) + Complex.I * (Real.exp q.2 : ℂ))) ∈ E } = 0 := by
  let p := h.1 0 0; let q := h.1 0 1; let r := h.1 1 0; let w := h.1 1 1
  have hpqr : p * w - q * r = 1 := by
    have hdet := Matrix.SpecialLinearGroup.det_coe h
    rwa [Matrix.det_fin_two] at hdet
  let H : Set ℂ := { z : ℂ | 0 < z.im }
  let M : ℂ → ℂ := fun z ↦ ((q : ℂ) + (w : ℂ) * z) / ((p : ℂ) + (r : ℂ) * z)
  let M_inv : ℂ → ℂ := fun z ↦ (-(q : ℂ) + (p : ℂ) * z) / ((w : ℂ) - (r : ℂ) * z)
  have hden1 : ∀ z ∈ H, (p : ℂ) + (r : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
    have him := congrArg Complex.im h0; have hre := congrArg Complex.re h0
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add, Complex.zero_im,
      Complex.zero_re] at him hre
    have hr0 : r = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt hz)
    rw [hr0, zero_mul, add_zero] at hre
    rw [hre, hr0, zero_mul, mul_zero, sub_self] at hpqr; exact zero_ne_one hpqr
  have hden2 : ∀ z ∈ H, (w : ℂ) - (r : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
    have him := congrArg Complex.im h0; have hre := congrArg Complex.re h0
    simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_im,
      Complex.zero_re] at him hre
    have hr0 : r = 0 := (mul_eq_zero.mp (sub_eq_zero.mp him).symm).resolve_right (ne_of_gt hz)
    rw [hr0, zero_mul, sub_zero] at hre
    rw [hre, hr0, mul_zero, mul_zero, sub_zero] at hpqr; exact zero_ne_one hpqr
  have hMH : ∀ z ∈ H, M z ∈ H := fun z hz ↦ by
    have hd := hden1 z hz
    have hd2 : 0 < Complex.normSq ((p : ℂ) + (r : ℂ) * z) := Complex.normSq_pos.mpr hd
    have hconj : ((p : ℂ) + (r : ℂ) * z) * starRingEnd ℂ ((p : ℂ) + (r : ℂ) * z) =
        ((Complex.normSq ((p : ℂ) + (r : ℂ) * z) : ℝ) : ℂ) := Complex.mul_conj _
    have hMeq : M z = (((q : ℂ) + (w : ℂ) * z) * starRingEnd ℂ ((p : ℂ) + (r : ℂ) * z)) /
        ((Complex.normSq ((p : ℂ) + (r : ℂ) * z) : ℝ) : ℂ) := by
      rw [← hconj, mul_div_mul_right _ _ (mt (map_eq_zero (starRingEnd ℂ)).mp hd)]
    change 0 < (M z).im; rw [hMeq, Complex.div_ofReal_im]
    have him_num : (((q : ℂ) + (w : ℂ) * z) * starRingEnd ℂ ((p : ℂ) + (r : ℂ) * z)).im =
        (p * w - q * r) * z.im := by
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero,
        zero_add, mul_neg]
      ring
    rw [him_num, hpqr, one_mul]; exact div_pos hz hd2
  have hMinv_diff : DifferentiableOn ℝ M_inv H :=
    (DifferentiableOn.div
      ((differentiable_const _).add
        ((differentiable_const _).mul differentiable_id)).differentiableOn
      ((differentiable_const _).sub
        ((differentiable_const _).mul differentiable_id)).differentiableOn
      hden2).restrictScalars ℝ
  have hS_vol : volume { z ∈ H | M z ∈ E } = 0 := by
    have hsub : { z ∈ H | M z ∈ E } ⊆ M_inv '' (E ∩ H) := fun z ⟨hzH, hzE⟩ ↦
      ⟨M z, ⟨hzE, hMH z hzH⟩, by
        have hd1 := hden1 z hzH
        have hpqr_c : (p : ℂ) * (w : ℂ) - (q : ℂ) * (r : ℂ) = 1 := by exact_mod_cast hpqr
        have hnum : (-(q : ℂ) + (p : ℂ) * (((q : ℂ) + (w : ℂ) * z) / ((p : ℂ) + (r : ℂ) * z))) *
            ((p : ℂ) + (r : ℂ) * z) =
            -(q : ℂ) * ((p : ℂ) + (r : ℂ) * z) + (p : ℂ) * ((q : ℂ) + (w : ℂ) * z) := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd1]
        have hden : ((w : ℂ) - (r : ℂ) * (((q : ℂ) + (w : ℂ) * z) / ((p : ℂ) + (r : ℂ) * z))) *
            ((p : ℂ) + (r : ℂ) * z) =
            (w : ℂ) * ((p : ℂ) + (r : ℂ) * z) - (r : ℂ) * ((q : ℂ) + (w : ℂ) * z) := by
          rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hd1]
        calc M_inv (M z)
            = (-(q : ℂ) + (p : ℂ) * (((q : ℂ) + (w : ℂ) * z) / ((p : ℂ) + (r : ℂ) * z))) /
                ((w : ℂ) - (r : ℂ) * (((q : ℂ) + (w : ℂ) * z) / ((p : ℂ) + (r : ℂ) * z))) := rfl
          _ = (-(q : ℂ) * ((p : ℂ) + (r : ℂ) * z) + (p : ℂ) * ((q : ℂ) + (w : ℂ) * z)) /
                ((w : ℂ) * ((p : ℂ) + (r : ℂ) * z) - (r : ℂ) * ((q : ℂ) + (w : ℂ) * z)) := by
              rw [← mul_div_mul_right _ _ hd1, hnum, hden]
          _ = (((p : ℂ) * (w : ℂ) - (q : ℂ) * (r : ℂ)) * z) /
                ((p : ℂ) * (w : ℂ) - (q : ℂ) * (r : ℂ)) := by congr 1 <;> ring
          _ = z := by rw [hpqr_c, one_mul, div_one]⟩
    exact measure_mono_null hsub (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume (hMinv_diff.mono Set.inter_subset_right) (measure_mono_null Set.inter_subset_left hE))
  let g_log : ℂ → ℂ := fun z ↦ (z.re : ℂ) + (Real.log z.im : ℂ) * Complex.I
  have hg_diff : DifferentiableOn ℝ g_log H := fun z hz ↦
    ((Complex.ofRealCLM.differentiableAt.comp z Complex.reCLM.differentiableAt).add
      ((Complex.ofRealCLM.differentiableAt.comp z
        ((Real.differentiableAt_log (ne_of_gt hz)).comp z
          Complex.imCLM.differentiableAt)).mul_const Complex.I)).differentiableWithinAt
  have hlog_vol : volume (Complex.measurableEquivRealProd ''
      (g_log '' { z ∈ H | M z ∈ E })) = 0 := by
    rw [show Complex.measurableEquivRealProd '' (g_log '' { z ∈ H | M z ∈ E }) =
        Complex.measurableEquivRealProd.symm ⁻¹' (g_log '' { z ∈ H | M z ∈ E }) from
      Complex.measurableEquivRealProd.toEquiv.image_eq_preimage_symm _]
    exact (Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
      (NullMeasurableSet.of_null
        (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
          volume (hg_diff.mono (Set.sep_subset H fun z ↦ M z ∈ E)) hS_vol))).trans
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
        volume (hg_diff.mono (Set.sep_subset H fun z ↦ M z ∈ E)) hS_vol)
  refine measure_mono_null (fun x hx ↦ ?_) hlog_vol
  let z : ℂ := (x.1 : ℂ) + Complex.I * (Real.exp x.2 : ℂ)
  have hzH : z ∈ H := by
    change 0 < ((x.1 : ℂ) + Complex.I * (Real.exp x.2 : ℂ)).im
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, Complex.ofReal_re, zero_add]
    exact Real.exp_pos x.2
  refine ⟨g_log z, ⟨z, ⟨hzH, hx⟩, rfl⟩, ?_⟩
  ext <;> simp only [g_log, z, Complex.measurableEquivRealProd_apply, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, sub_zero, Complex.I_im, zero_mul,
    add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im, one_mul, mul_one, zero_add,
    Real.log_exp]

private lemma sl2Iwasawa_continuous :
    Continuous (fun x : ℝ × (ℝ × ℝ) ↦ sl2Iwasawa x.1 x.2.1 x.2.2) := by
  have hK : Continuous sl2K := continuous_induced_rng.mpr <| by
    change Continuous (fun θ : ℝ ↦ !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ])
    exact continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> fun_prop
  have hA : Continuous (fun u : ℝ ↦ sl2A (Real.exp_pos (-u / 2))) :=
    continuous_induced_rng.mpr <| by
      change Continuous (fun u : ℝ ↦
        ((sl2A (Real.exp_pos (-u / 2)) : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ))
      have h_eq : (fun u : ℝ ↦
          ((sl2A (Real.exp_pos (-u / 2)) : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ)) =
          fun u : ℝ ↦ !![Real.exp (-u / 2), 0; 0, Real.exp (u / 2)] := by
        ext u i j
        fin_cases i <;> fin_cases j <;>
          simp [sl2A, Matrix.of_apply, ← Real.exp_neg, neg_div]
      rw [h_eq]
      exact continuous_matrix fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> fun_prop
  have hN : Continuous sl2N := continuous_induced_rng.mpr <| by
    change Continuous (fun s : ℝ ↦ !![1, s; 0, 1])
    exact continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> fun_prop
  exact ((hK.comp continuous_fst).mul (hA.comp continuous_snd.snd)).mul
    (hN.comp continuous_snd.fst)

private lemma sl2Tau_continuous : Continuous sl2Tau := by
  have hc0 : Continuous sl2Col0 := by
    change Continuous fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I
    fun_prop
  have hc1 : Continuous sl2Col1 := by
    change Continuous fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) +
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) * Complex.I
    fun_prop
  exact hc1.div hc0 sl2Col0_ne_zero

private lemma measure_sl2Tau_preimage_zero
    (μ : Measure (Matrix.SpecialLinearGroup (Fin 2) ℝ)) [μ.IsHaarMeasure]
    {E_τ : Set ℂ} (hE_meas : MeasurableSet E_τ) (hE_vol : volume E_τ = 0) :
    μ (sl2Tau ⁻¹' E_τ) = 0 := by
  have _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have _ : SigmaCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SigmaCompactSpace (Fin 2 → Fin 2 → ℝ))
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  have _ : SigmaCompactSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.sigmaCompactSpace
  let B : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ) := sl2Tau ⁻¹' E_τ
  have hB_meas : MeasurableSet B := hE_meas.preimage sl2Tau_continuous.measurable
  let K : Set (ℝ × (ℝ × ℝ)) := Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  let ν : Measure (ℝ × (ℝ × ℝ)) := volume.restrict K
  have hν1 : ν Set.univ = 1 := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    change (volume.prod (volume.prod volume)) K = 1
    rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      one_mul, one_mul]
  let Φ : ℝ × (ℝ × ℝ) → Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    fun x ↦ sl2Iwasawa x.1 x.2.1 x.2.2
  let ρ : Measure (Matrix.SpecialLinearGroup (Fin 2) ℝ) := Measure.map Φ ν
  have hρ_univ : ρ Set.univ = 1 := by
    rw [Measure.map_apply sl2Iwasawa_continuous.measurable MeasurableSet.univ, Set.preimage_univ,
      hν1]
  have hf_meas : Measurable (fun p : Matrix.SpecialLinearGroup (Fin 2) ℝ ×
      Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 * p.2)) :=
    (measurable_const.indicator hB_meas).comp measurable_mul
  have hEq : μ B = ∫⁻ h, ∫⁻ g, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g * h) ∂ρ ∂μ := by
    rw [← MeasureTheory.lintegral_prod_symm _ hf_meas.aemeasurable,
      MeasureTheory.lintegral_prod _ hf_meas.aemeasurable]
    dsimp only
    have hconst : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (∫⁻ h, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g * h) ∂μ) = μ B := fun g ↦ by
      have hpre : (fun h ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g * h)) =
          ((fun h ↦ g * h) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) := rfl
      rw [hpre, lintegral_indicator (hB_meas.preimage (measurable_const_mul g)),
        setLIntegral_one, measure_preimage_mul]
    rw [lintegral_congr_ae (ae_of_all ρ hconst), lintegral_const, hρ_univ, mul_one]
  have hinner : ∀ h : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∫⁻ g, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g * h) ∂ρ) = 0 := by
    intro h
    have hmeas_h : MeasurableSet
        { x : ℝ × (ℝ × ℝ) | sl2Tau (sl2Iwasawa x.1 x.2.1 x.2.2 * h) ∈ E_τ } :=
      hE_meas.preimage (sl2Tau_continuous.comp (sl2Iwasawa_continuous.mul_const h)).measurable
    have hle : (∫⁻ g, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g * h) ∂ρ) ≤ (0 : ℝ≥0∞) := by
      calc (∫⁻ g, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g * h) ∂ρ)
          = ∫⁻ x, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ x * h) ∂ν :=
            lintegral_map ((measurable_const.indicator hB_meas).comp (measurable_mul_const h))
              sl2Iwasawa_continuous.measurable
        _ ≤ ∫⁻ x, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ x * h) ∂volume :=
            lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ∫⁻ x, { x : ℝ × (ℝ × ℝ) | sl2Tau (sl2Iwasawa x.1 x.2.1 x.2.2 * h) ∈ E_τ }.indicator
              (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume := rfl
        _ = volume { x : ℝ × (ℝ × ℝ) | sl2Tau (sl2Iwasawa x.1 x.2.1 x.2.2 * h) ∈ E_τ } := by
            rw [lintegral_indicator hmeas_h, setLIntegral_one]
        _ = 0 := by
            have hset : { x : ℝ × (ℝ × ℝ) | sl2Tau (sl2Iwasawa x.1 x.2.1 x.2.2 * h) ∈ E_τ } =
                Set.univ ×ˢ { q : ℝ × ℝ | ((h.1 0 1 : ℂ) + (h.1 1 1 : ℂ) *
                  ((q.1 : ℂ) + Complex.I * (Real.exp q.2 : ℂ))) / ((h.1 0 0 : ℂ) +
                    (h.1 1 0 : ℂ) * ((q.1 : ℂ) + Complex.I * (Real.exp q.2 : ℂ))) ∈ E_τ } := by
              ext x; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and,
                sl2Tau_iwasawa_mul]
            change (volume.prod volume) _ = 0
            rw [hset, Measure.prod_prod, volume_preimage_mobius_exp_null hE_vol h, mul_zero]
    exact le_antisymm hle bot_le
  rw [hEq, lintegral_congr_ae (ae_of_all μ hinner), lintegral_zero]

/-- **Theorem 1.2 (`SL(2, ℝ)` Haar-measure formulation)**: for any Borel left-Haar measure `μ` on
`SL(2, ℝ)`, `μ`-almost every `g ∈ SL(2, ℝ)` defines a unit-covolume lattice `sl2ComplexLattice g`
with zero non-reduced tripods, so `N^{nr}(g, R) = o(R ^ 4)` and `N^{nr, prim}(g, R) = o(R ^ 4)`. -/
theorem ae_sl2_nonReducedTripodCount_isLittleO
    (μ : Measure (Matrix.SpecialLinearGroup (Fin 2) ℝ)) [μ.IsHaarMeasure] :
    ∀ᵐ g ∂μ, (∀ R : ℝ, nonReducedTripodCount (sl2ComplexLattice g) R = 0) ∧
      (fun R : ℝ ↦ (nonReducedTripodCount (sl2ComplexLattice g) R : ℝ)) =o[Filter.atTop]
        (fun R : ℝ ↦ R ^ 4) ∧
      (fun R : ℝ ↦ (nonReducedPrimitiveTripodCount (sl2ComplexLattice g) R : ℝ)) =o[Filter.atTop]
        (fun R : ℝ ↦ R ^ 4) := by
  obtain ⟨E_τ, hE_sub, hE_meas, hE_vol⟩ :=
    exists_measurable_superset_of_null volume_setOf_exists_nonReduced_tauLattice
  have hB_null : μ (sl2Tau ⁻¹' E_τ) = 0 := measure_sl2Tau_preimage_zero μ hE_meas hE_vol
  filter_upwards [compl_mem_ae_iff.mpr hB_null] with g hg
  have hg_not : ¬ ∃ ⅄ : TorusTripod (tauLattice (sl2Tau g)), IsNonReducedImmersed ⅄ :=
    fun hnr ↦ hg (hE_sub ⟨(sl2ComplexLattice_eq_rotatedUnimodularTauLattice g).1, hnr⟩)
  have hz_tau : ∀ R : ℝ, nonReducedTripodCount (tauLattice (sl2Tau g)) R = 0 := fun R ↦ by
    have h1 : nonReducedTripodCount (tauLattice (sl2Tau g)) R =
        (nonReducedTripodSet (tauLattice (sl2Tau g)) R).ncard := rfl
    rw [h1, show nonReducedTripodSet (tauLattice (sl2Tau g)) R = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun ⅄ h⅄ ↦ hg_not ⟨⅄, h⅄.1⟩, Set.ncard_empty]
  have hz_sl2 : ∀ R : ℝ, nonReducedTripodCount (sl2ComplexLattice g) R = 0 := fun R ↦ by
    have him := (sl2ComplexLattice_eq_rotatedUnimodularTauLattice g).1
    have hlat := (sl2ComplexLattice_eq_rotatedUnimodularTauLattice g).2
    change sl2ComplexLattice g = rotatedUnimodularTauLattice (sl2Col0 g).arg (sl2Tau g) at hlat
    let c : ℂ := Complex.exp (((sl2Col0 g).arg : ℂ) * Complex.I) *
      (((Real.sqrt (sl2Tau g).im)⁻¹ : ℝ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr him).ne'))
    rw [hlat, rotatedUnimodularTauLattice_def, unimodularTauLattice_eq_complexScaleLattice,
      ← complexScaleLattice_mul,
      show R = ‖c‖ * (‖c‖⁻¹ * R) by rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hc)],
      nonReducedTripodCount_complexScaleLattice hc, hz_tau]
  have hz_prim : ∀ R : ℝ, nonReducedPrimitiveTripodCount (sl2ComplexLattice g) R = 0 := fun R ↦ by
    have h1 : nonReducedTripodCount (sl2ComplexLattice g) R =
        (nonReducedTripodSet (sl2ComplexLattice g) R).ncard := rfl
    have h2 : nonReducedPrimitiveTripodCount (sl2ComplexLattice g) R =
        (nonReducedPrimitiveTripodSet (sl2ComplexLattice g) R).ncard := rfl
    rw [h2, show nonReducedPrimitiveTripodSet (sl2ComplexLattice g) R = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun ⅄ h⅄ ↦ by
        have hm : ⅄ ∈ nonReducedTripodSet (sl2ComplexLattice g) R := ⟨h⅄.2.1, h⅄.2.2⟩
        rwa [(Set.ncard_eq_zero (nonReducedTripodSet_finite _ R)).mp (h1 ▸ hz_sl2 R)] at hm,
      Set.ncard_empty]
  exact ⟨hz_sl2, by simp [hz_sl2], by simp [hz_prim]⟩
end SL2HaarGeneric
end TorusTripod
end Papers.arxiv_2111_01891
