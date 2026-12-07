module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10880.RCLikeTensorBridge
public import Papers.arxiv_2109_10880.StrongLogMajorizationIntegral

import Mathlib.Analysis.Normed.Algebra.Exponential
import Papers.arxiv_2109_10880.AntisymProduct
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Hirschman Compound Interpolation for T-Product Tensor Products

Formalizes §§1–2 of `\label{thm:Multivaraite Tensor Norm Inequalities}` (`arXiv:2109.10880v2`,
lines 1406–1490):

1. **Block-circulant and determinant identities**:
   `bcirc_foldl_tProd`, `bcirc_sum`, `isTPD_tAbs_prod_tCpow`, `tDet_tAbs_prod_tCpow_complex`,
   `tDet_tRpow_tAbs_prod_tCpow_complex`.
2. **Hirschman compound interpolation**:
   `hirschman_tCompound_opNorm_le` and `strongLogMajorizedBy_tRpow_tAbs_prod_tRpow_hirschman`.
3. **Pre-limit unitarily invariant norm inequalities**:
   `tUINorm_tCfc_tRpow_tAbs_prod_le_hirschman`, `tUINorm_tCfc_tRpow_tAbs_prod_add_le_hirschman`.

## Formalization Notes

* Line 1469 prints an extra `1 / θ` exponent inside the right-hand integral
  `\log \vec{\lambda} | \prod C_i^{1 + \iota t} |^{1 / \theta}`; the sharp factor cancels with
  the `θ` coefficient in Hirschman's strip theorem, leaving
  `\log \vec{\lambda} |\prod C_i^{1 + \iota t}|`.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Complex Filter Finset Function MeasureTheory Matrix Topology
open scoped BigOperators ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Determinant Identities and Matrix Exponential Strip Estimates -/

section StripAndDetHelpers

/-- `bcirc` sends `l.foldl tProd acc` to `bcirc acc * (l.map bcirc).prod`. -/
theorem bcirc_foldl_tProd {p d : ℕ} {R : Type*} [CommRing R]
    (l : List (Tensor3D (Fin d) (Fin d) p R)) (acc : Tensor3D (Fin d) (Fin d) p R) :
    bcirc (l.foldl tProd acc) = bcirc acc * (l.map bcirc).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, bcirc_tProd, Matrix.mul_assoc]

/-- `bcirc` commutes with finite sums of tensors. -/
theorem bcirc_sum {p d : ℕ} {R : Type*} [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → Tensor3D (Fin d) (Fin d) p R) :
    bcirc (∑ i ∈ s, f i) = ∑ i ∈ s, bcirc (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma tCpow_ofReal_complex {p m : ℕ} [NeZero p] {E : Tensor3D (Fin m) (Fin m) p ℂ}
    (hE : IsTPD E) (q : ℝ) : tCpow E (q : ℂ) = tRpow E q := by
  refine bcirc_injective ?_
  have hE_herm : IsHermitian E := ((isTPD_def E).mp hE).1
  have hM : (bcirc E).PosDef := isTPD_iff_bcirc_posDef.mp hE
  rw [bcirc_tCpow hE_herm (q : ℂ), bcirc_tRpow hE.isTPSD q,
    Matrix.PosDef.rpow_eq_exp_smul_cfc_log hM q]
  congr 1

private lemma isUnit_bcirc_tCpow {p m : ℕ} [NeZero p] {E : Tensor3D (Fin m) (Fin m) p ℂ}
    (hE : IsTPD E) (z : ℂ) : IsUnit (bcirc (tCpow E z)) := by
  rw [bcirc_tCpow ((isTPD_def E).mp hE).1 z]
  let : NormedAlgebra ℚ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :=
    .restrictScalars ℚ ℂ _
  exact NormedSpace.isUnit_exp _

private lemma isUnit_bcirc_foldl_tProd {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (l : List (Tensor3D (Fin m) (Fin m) p 𝕜)) (acc : Tensor3D (Fin m) (Fin m) p 𝕜),
      IsUnit (bcirc acc) → (∀ X ∈ l, IsUnit (bcirc X)) → IsUnit (bcirc (l.foldl tProd acc))
  | [], _, hacc, _ => hacc
  | X :: l, acc, hacc, hl => by
    rw [List.foldl_cons]
    refine isUnit_bcirc_foldl_tProd l (tProd acc X) ?_ (fun Y hY ↦ hl Y (List.mem_cons_of_mem X hY))
    rw [bcirc_tProd]
    exact hacc.mul (hl X (List.mem_cons_self ..))

private lemma isTPD_tAbs_of_isUnit_bcirc {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {P : Tensor3D (Fin m) (Fin m) p 𝕜} (hP : IsUnit (bcirc P)) : IsTPD (tAbs P) := by
  have hgram : IsTPD (tProd (tConjTranspose P) P) := by
    rw [isTPD_iff_bcirc_posDef, bcirc_tProd, bcirc_tConjTranspose]
    exact Matrix.PosDef.conjTranspose_mul_self (bcirc P) (Matrix.mulVec_injective_iff_isUnit.mpr hP)
  rw [tAbs_eq_tRpow_half P]
  exact isTPD_tRpow hgram (1 / 2 : ℝ)

/-- Modulus of a finite product of complex powers `tCpow (C i) (z i)` of TPD tensors is TPD. -/
theorem isTPD_tAbs_prod_tCpow {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i)) (z : Fin n → ℂ) :
    IsTPD (tAbs ((List.ofFn fun i : Fin n ↦ tCpow (C i) (z i)).foldl tProd tIdentity)) := by
  refine isTPD_tAbs_of_isUnit_bcirc (isUnit_bcirc_foldl_tProd _ tIdentity ?_ ?_)
  · rw [bcirc_tIdentity]; exact isUnit_one
  · intro X hX; rcases List.mem_ofFn.mp hX with ⟨i, rfl⟩; exact isUnit_bcirc_tCpow (hC i) (z i)

/-- Modulus of a finite product of real powers `tRpow (C i) q` of complex TPD tensors is TPD. -/
theorem isTPD_tAbs_prod_tRpow_complex {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i)) (q : ℝ) :
    IsTPD (tAbs ((List.ofFn fun i : Fin n ↦ tRpow (C i) q).foldl tProd tIdentity)) := by
  have heq : (List.ofFn fun i : Fin n ↦ tRpow (C i) q) =
      List.ofFn fun i : Fin n ↦ tCpow (C i) (q : ℂ) :=
    congrArg List.ofFn (funext fun i ↦ (tCpow_ofReal_complex (hC i) q).symm)
  rw [heq]; exact isTPD_tAbs_prod_tCpow C hC (fun _ ↦ (q : ℂ))

private lemma list_prod_norm_le {𝔸 : Type*} [NormedRing 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) :
    ∀ xs : List 𝔸, ‖xs.prod‖ ≤ (xs.map norm).prod
  | [] => by simpa using h1
  | a :: xs => by
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (list_prod_norm_le h1 xs)
      (norm_nonneg _))

private lemma list_prod_mul_reverse_inv {R : Type*} [Monoid R] :
    ∀ l : List (R × R), (∀ p ∈ l, p.1 * p.2 = 1) →
      (l.map Prod.fst).prod * (l.map Prod.snd).reverse.prod = 1
  | [], _ => by simp
  | a :: l, h => by
    have h1 : a.1 * a.2 = 1 := h a (List.mem_cons_self ..)
    have ih := list_prod_mul_reverse_inv l fun p hp ↦ h p (List.mem_cons_of_mem a hp)
    simp only [List.map_cons, List.reverse_cons, List.prod_cons, List.prod_append,
      List.prod_nil, mul_one]
    calc a.1 * (l.map Prod.fst).prod * ((l.map Prod.snd).reverse.prod * a.2)
        = a.1 * ((l.map Prod.fst).prod * (l.map Prod.snd).reverse.prod) * a.2 := by
            simp only [mul_assoc]
      _ = a.1 * 1 * a.2 := by rw [ih]
      _ = 1 := by simpa only [mul_one] using h1

private lemma exp_imag_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℂ} (hL : L.IsHermitian) (y : ℝ) :
    NormedSpace.exp (((y : ℂ) * Complex.I) • L) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hconj : (((y : ℂ) * Complex.I) • L)ᴴ = -(((y : ℂ) * Complex.I) • L) := by
    rw [Matrix.conjTranspose_smul, hL.eq, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_smul]
  rw [← Matrix.exp_conjTranspose, hconj]
  simp [Matrix.exp_mul_exp_neg]

private lemma norm_exp_smul_hermitian_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℂ} (hL : L.IsHermitian) {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    ‖NormedSpace.exp (((x : ℂ) + (y : ℂ) * Complex.I) • L)‖ ≤ Real.exp ‖L‖ := by
  rw [NormedSpace.exp_add_smul (𝕂 := ℂ) L (x : ℂ) ((y : ℂ) * Complex.I)]
  have hU : NormedSpace.exp (((y : ℂ) * Complex.I) • L) ∈ Matrix.unitaryGroup ι ℂ :=
    exp_imag_mem_unitaryGroup hL y
  have hU_le : ‖NormedSpace.exp (((y : ℂ) * Complex.I) • L)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty ι with _ | _
    · have h0 : NormedSpace.exp (((y : ℂ) * Complex.I) • L) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]; exact zero_le_one
    · rw [← mul_one (NormedSpace.exp _), CStarRing.norm_coe_unitary_mul ⟨_, hU⟩]
      exact Matrix.l2_opNorm_one_le
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) hU_le).trans ?_
  refine (TauCeti.norm_exp_smul_le Matrix.l2_opNorm_one_le L (x : ℂ)).trans ?_
  rw [Real.exp_le_exp, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg L) hx

private lemma differentiable_strip_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (L : Fin n → Matrix ι ι ℂ) :
    Differentiable ℂ (fun z : ℂ ↦
      (List.ofFn fun i : Fin n ↦ NormedSpace.exp (z • L i)).prod) := by
  have hitem : ∀ i : Fin n, Differentiable ℂ (fun z : ℂ ↦ NormedSpace.exp (z • L i)) := fun i z ↦
    (NormedSpace.exp_analytic (z • L i)).differentiableAt.comp z
      ((differentiableAt_id).smul_const (L i))
  suffices hprod : ∀ xs : List (ℂ → Matrix ι ι ℂ),
      (∀ f ∈ xs, Differentiable ℂ f) → Differentiable ℂ (fun z ↦ (xs.map (· z)).prod) by
    have hfn := hprod (List.ofFn fun i : Fin n ↦ fun z : ℂ ↦ NormedSpace.exp (z • L i))
      fun f hf ↦ by
        rcases List.mem_ofFn.mp hf with ⟨i, rfl⟩
        exact hitem i
    simpa only [List.map_ofFn, Function.comp_def] using hfn
  intro xs
  induction xs with
  | nil => intro _; simp [differentiable_const]
  | cons f xs ih =>
    intro h
    simp only [List.map_cons, List.prod_cons]
    exact (h f (List.mem_cons_self ..)).mul
      (ih fun g hg ↦ h g (List.mem_cons_of_mem f hg))

private lemma strip_prod_entry_cont_diff {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (L : Fin n → Matrix ι ι ℂ) (a b : ι) :
    ContinuousOn (fun z : ℂ ↦
        (List.ofFn fun i : Fin n ↦ NormedSpace.exp (z • L i)).prod a b)
        {z : ℂ | z.re ∈ Set.Icc 0 1} ∧
      DifferentiableOn ℂ (fun z : ℂ ↦
        (List.ofFn fun i : Fin n ↦ NormedSpace.exp (z • L i)).prod a b)
        {z : ℂ | z.re ∈ Set.Ioo 0 1} := by
  let eval : Matrix ι ι ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A a b
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      1 fun A ↦ by
        change ‖A a b‖ ≤ 1 * ‖A‖
        rw [one_mul]
        exact Matrix.norm_apply_le_l2_opNorm A a b
  have hdiff : Differentiable ℂ (fun z : ℂ ↦
      eval ((List.ofFn fun i : Fin n ↦ NormedSpace.exp (z • L i)).prod)) :=
    eval.differentiable.comp (differentiable_strip_prod L)
  exact ⟨hdiff.continuous.continuousOn, hdiff.differentiableOn⟩

private lemma strip_prod_hirschman_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} (L : Fin n → Matrix ι ι ℂ) (hL : ∀ i, (L i).IsHermitian)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    let H : ℂ → Matrix ι ι ℂ := fun z ↦
      (List.ofFn fun i : Fin n ↦ NormedSpace.exp (z • L i)).prod
    Integrable (fun t : ℝ ↦ Real.log ‖H (1 + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t) volume ∧
      0 < ‖H (θ : ℂ)‖ ∧
      (1 / θ) * Real.log ‖H (θ : ℂ)‖ ≤
        ∫ t : ℝ, Real.log ‖H (1 + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t := by
  intro H
  let M : ℝ := ∏ i : Fin n, Real.exp ‖L i‖
  have hM_pos : 0 < M := Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hH_cont : ∀ a b : ι, ContinuousOn (fun z : ℂ ↦ H z a b) {z : ℂ | z.re ∈ Set.Icc 0 1} :=
    fun a b ↦ (strip_prod_entry_cont_diff L a b).1
  have hH_diff : ∀ a b : ι, DifferentiableOn ℂ (fun z : ℂ ↦ H z a b) {z : ℂ | z.re ∈ Set.Ioo 0 1} :=
    fun a b ↦ (strip_prod_entry_cont_diff L a b).2
  have hH_bdd : ∃ B : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 0 1 → ‖H z‖ ≤ B := by
    refine ⟨M, fun z hz ↦ ?_⟩
    refine (list_prod_norm_le Matrix.l2_opNorm_one_le _).trans ?_
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have hre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
    conv_lhs => rw [hz_eq]
    exact norm_exp_smul_hermitian_le (hL i) hre z.im
  have hH_imag : ∀ t : ℝ, ‖H ((t : ℂ) * Complex.I)‖ ≤ 1 := fun t ↦ by
    have hmem : H ((t : ℂ) * Complex.I) ∈ Matrix.unitaryGroup ι ℂ :=
      list_prod_mem fun X hX ↦ by
        rcases List.mem_ofFn.mp hX with ⟨i, rfl⟩
        exact exp_imag_mem_unitaryGroup (hL i) t
    rw [← mul_one (H ((t : ℂ) * Complex.I)), CStarRing.norm_coe_unitary_mul ⟨_, hmem⟩]
    exact Matrix.l2_opNorm_one_le
  have h_inv_norm : ∀ x : ℝ, |x| ≤ 1 → ∀ y : ℝ,
      M⁻¹ ≤ ‖H ((x : ℂ) + (y : ℂ) * Complex.I)‖ := fun x hx y ↦ by
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    let G : Matrix ι ι ℂ :=
      (List.ofFn fun i : Fin n ↦ NormedSpace.exp ((-z) • L i)).reverse.prod
    have hmul : H z * G = 1 := by
      have hpair := list_prod_mul_reverse_inv
        (List.ofFn fun i : Fin n ↦
          (NormedSpace.exp (z • L i), NormedSpace.exp ((-z) • L i)))
        (fun p hp ↦ by
          rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
          dsimp only
          simpa only [← neg_smul] using Matrix.exp_mul_exp_neg (z • L i))
      simpa only [List.map_ofFn, Function.comp_def, neg_smul, H, G] using hpair
    have hG_le : ‖G‖ ≤ M := by
      refine (list_prod_norm_le Matrix.l2_opNorm_one_le _).trans ?_
      rw [List.map_reverse, List.prod_reverse]
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      have hnz : -z = ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by
        dsimp [z]; push_cast; ring
      rw [hnz]
      exact norm_exp_smul_hermitian_le (hL i) (by rwa [abs_neg]) (-y)
    have h1 : (1 : ℝ) ≤ ‖H z‖ * ‖G‖ := by
      have hn1 : (1 : ℝ) ≤ ‖(1 : Matrix ι ι ℂ)‖ := by simp
      exact hn1.trans (hmul ▸ Matrix.l2_opNorm_mul _ _)
    have h1' : 1 ≤ ‖H z‖ * M := h1.trans (mul_le_mul_of_nonneg_left hG_le (norm_nonneg _))
    rw [inv_eq_one_div, div_le_iff₀ hM_pos]
    exact h1'
  have hH_one : ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ t : ℝ, m₁ ≤ ‖H (1 + (t : ℂ) * Complex.I)‖ :=
    ⟨M⁻¹, inv_pos.mpr hM_pos, fun t ↦ by simpa using h_inv_norm 1 (by simp) t⟩
  have hHθ_pos : 0 < ‖H (θ : ℂ)‖ := (inv_pos.mpr hM_pos).trans_le (by
    simpa using h_inv_norm θ (abs_le.mpr ⟨by linarith [hθ.1], hθ.2.le⟩) 0)
  obtain ⟨hint, _, hlog⟩ :=
    hirschman_strip_matrix_opNorm_of_norm_imag_le_one hH_cont hH_diff hH_bdd hH_imag hH_one hθ
  exact ⟨hint, hHθ_pos, hlog hHθ_pos⟩

private lemma tDet_tAbs_eq_norm_tDet {p m : ℕ} [NeZero p]
    (P : Tensor3D (Fin m) (Fin m) p ℂ) : tDet (tAbs P) = (‖tDet P‖ : ℂ) := by
  rw [tDet_def, bcirc_tAbs, tDet_def]
  have hM := (Matrix.posSemidef_abs (bcirc P)).isHermitian
  have h1 : (CFC.abs (bcirc P) * CFC.abs (bcirc P)).det = ((bcirc P)ᴴ * bcirc P).det :=
    congrArg Matrix.det (Matrix.abs_mul_self (bcirc P))
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, ← sq] at h1
  have hdet_eq : (CFC.abs (bcirc P)).det = ((∏ i, hM.eigenvalues i : ℝ) : ℂ) := by
    rw [hM.det_eq_prod_eigenvalues]
    change (∏ i, ((hM.eigenvalues i : ℝ) : ℂ)) = _
    push_cast; rfl
  have hnonneg : 0 ≤ (CFC.abs (bcirc P)).det.re := by
    rw [hdet_eq, Complex.ofReal_re]
    exact Finset.prod_nonneg fun i _ ↦ (Matrix.posSemidef_abs (bcirc P)).eigenvalues_nonneg i
  have hreal : (CFC.abs (bcirc P)).det = ((CFC.abs (bcirc P)).det.re : ℂ) := by
    rw [hdet_eq, Complex.ofReal_re]
  rw [hreal] at h1 ⊢
  have hsq : (CFC.abs (bcirc P)).det.re ^ 2 = ‖(bcirc P).det‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
  rw [(sq_eq_sq₀ hnonneg (norm_nonneg _)).mp hsq]

private lemma tDet_foldl_tProd {p m : ℕ} (l : List (Tensor3D (Fin m) (Fin m) p ℂ))
    (acc : Tensor3D (Fin m) (Fin m) p ℂ) :
    tDet (l.foldl tProd acc) = tDet acc * (l.map tDet).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, tDet_tProd]
    ring

private lemma re_tDet_isTPD_pos {p m : ℕ} [NeZero p] {E : Tensor3D (Fin m) (Fin m) p ℂ}
    (hE : IsTPD E) : 0 < (tDet E).re ∧ tDet E = ((tDet E).re : ℂ) := by
  have hpd := isTPD_iff_bcirc_posDef.mp hE
  have hdet_eq : tDet E = ((∏ j, hpd.isHermitian.eigenvalues j : ℝ) : ℂ) := by
    rw [tDet_def, hpd.isHermitian.det_eq_prod_eigenvalues]
    push_cast; rfl
  refine ⟨?_, ?_⟩
  · rw [hdet_eq, Complex.ofReal_re]
    exact Finset.prod_pos fun j _ ↦ hpd.eigenvalues_pos j
  · rw [hdet_eq, Complex.ofReal_re]

/-- Determinant invariance for the modulus of complex TPD power products. -/
theorem tDet_tAbs_prod_tCpow_complex {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i)) (t : ℝ) :
    tDet (tAbs ((List.ofFn fun i : Fin n ↦
        tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity)) =
      ∏ i : Fin n, tDet (C i) := by
  set P : Tensor3D (Fin m) (Fin m) p ℂ :=
    (List.ofFn fun i : Fin n ↦ tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
  have hdet_pos : ∀ i : Fin n, 0 < (tDet (C i)).re ∧ tDet (C i) = ((tDet (C i)).re : ℂ) :=
    fun i ↦ re_tDet_isTPD_pos (hC i)
  have hdetP : tDet P = tDet (tIdentity (α := Fin m) (p := p) (R := ℂ)) *
      ((List.ofFn fun i : Fin n ↦ tCpow (C i) (1 + (t : ℂ) * Complex.I)).map tDet).prod := by
    simpa [P] using tDet_foldl_tProd
      (List.ofFn fun i : Fin n ↦ tCpow (C i) (1 + (t : ℂ) * Complex.I)) tIdentity
  have hdet_single : ∀ i : Fin n,
      ‖tDet (tCpow (C i) (1 + (t : ℂ) * Complex.I))‖ = (tDet (C i)).re := by
    intro i
    have hCiHerm : IsHermitian (C i) := ((isTPD_def _).mp (hC i)).1
    have hMc := (isTPD_iff_bcirc_posDef.mp (hC i)).isHermitian
    rw [tDet_def, bcirc_tCpow hCiHerm, Matrix.det_exp]
    have htr : ((1 + (t : ℂ) * Complex.I) • cfc Real.log (bcirc (C i))).trace =
        (1 + (t : ℂ) * Complex.I) * (cfc Real.log (bcirc (C i))).trace := by
      rw [Matrix.trace_smul, smul_eq_mul]
    have hre_tr : ((cfc Real.log (bcirc (C i))).trace).re = Real.log (tDet (C i)).re := by
      rw [hMc.trace_cfc Real.log]
      change (∑ j, ((Real.log (hMc.eigenvalues j) : ℝ) : ℂ)).re = Real.log (tDet (C i)).re
      simp only [Complex.re_sum, Complex.ofReal_re]
      have hpos_eig : ∀ j, 0 < hMc.eigenvalues j :=
        (isTPD_iff_bcirc_posDef.mp (hC i)).eigenvalues_pos
      rw [← Real.log_prod (fun j _ ↦ (hpos_eig j).ne')]
      have hdetC : ((tDet (C i)).re : ℂ) = ((∏ j, hMc.eigenvalues j : ℝ) : ℂ) := by
        rw [← (hdet_pos i).2, tDet_def, hMc.det_eq_prod_eigenvalues]
        push_cast; rfl
      rw [Complex.ofReal_injective hdetC]
    have him_tr : ((cfc Real.log (bcirc (C i))).trace).im = 0 := by
      rw [hMc.trace_cfc Real.log]
      simp [Complex.im_sum]
    have hnorm_exp :
        ‖NormedSpace.exp ((1 + (t : ℂ) * Complex.I) • cfc Real.log (bcirc (C i))).trace‖ =
          Real.exp (Real.log (tDet (C i)).re) := by
      rw [htr, ← congrFun Complex.exp_eq_exp_ℂ _, Complex.norm_exp, Complex.mul_re]
      simp [hre_tr, him_tr]
    rw [hnorm_exp, Real.exp_log (hdet_pos i).1]
  have hnorm_prod_list : ∀ xs : List ℂ, ‖xs.prod‖ = (xs.map norm).prod := fun xs ↦ by
    induction xs with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [tDet_tAbs_eq_norm_tDet P, hdetP, tDet_tIdentity, one_mul, hnorm_prod_list, List.map_map]
  simp only [List.map_ofFn, Function.comp_apply, hdet_single, List.prod_ofFn]
  push_cast
  exact Finset.prod_congr rfl fun i _ ↦ (hdet_pos i).2.symm

/-- Determinant invariance for `|∏ C_i ^ θ| ^ (1 / θ)`. -/
theorem tDet_tRpow_tAbs_prod_tCpow_complex {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i)) {θ : ℝ} (hθ : θ ≠ 0) :
    tDet (tRpow (tAbs ((List.ofFn fun i : Fin n ↦
        tRpow (C i) θ).foldl tProd tIdentity)) (1 / θ)) =
      ∏ i : Fin n, tDet (C i) := by
  set P : Tensor3D (Fin m) (Fin m) p ℂ :=
    (List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity
  have hdet_pos : ∀ i : Fin n, 0 < (tDet (C i)).re ∧ tDet (C i) = ((tDet (C i)).re : ℂ) :=
    fun i ↦ re_tDet_isTPD_pos (hC i)
  have hdetP : tDet P = ((∏ i : Fin n, (tDet (C i)).re ^ θ : ℝ) : ℂ) := by
    have h0 := tDet_foldl_tProd (List.ofFn fun i : Fin n ↦ tRpow (C i) θ) tIdentity
    dsimp only [P]
    rw [h0, tDet_tIdentity, one_mul, List.map_ofFn, List.prod_ofFn]
    simp_rw [Function.comp_apply, fun i ↦ tDet_tRpow (hC i).isTPSD θ, RCLike.re_eq_complex_re]
    push_cast; rfl
  have hdet_abs : (tDet (tAbs P)).re = ∏ i : Fin n, (tDet (C i)).re ^ θ := by
    rw [tDet_tAbs_eq_norm_tDet P, hdetP, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hdet_pos i).1.le θ)]
  rw [tDet_tRpow (isTPSD_tAbs P) (1 / θ), RCLike.re_eq_complex_re, hdet_abs]
  have hrpow : (∏ i : Fin n, (tDet (C i)).re ^ θ) ^ (1 / θ) = ∏ i : Fin n, (tDet (C i)).re := by
    rw [← Real.finsetProd_rpow Finset.univ (fun i ↦ (tDet (C i)).re ^ θ)
      (fun i _ ↦ Real.rpow_nonneg (hdet_pos i).1.le θ) (1 / θ)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hdet_pos i).1.le, mul_one_div_cancel hθ, Real.rpow_one]
  rw [hrpow]
  push_cast
  exact Finset.prod_congr rfl fun i _ ↦ (hdet_pos i).2.symm

end StripAndDetHelpers

/-! ### 2. Hirschman Compound Interpolation, Eq. 112, Eq. 114, and Eq. 115 -/

section HirschmanCompoundInequalities

private lemma l2_opNorm_prod_exp_complex_one_add_mul_I {p m n k : ℕ} [NeZero p]
    [DecidableEq (Fin k ↪o Fin (p * m))] (hk : k ≤ p * m)
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i)) (t : ℝ) :
    ‖(List.ofFn fun i : Fin n ↦ NormedSpace.exp ((1 + (t : ℂ) * Complex.I) •
        cfc Real.log (tCompound k (C i)))).prod‖ =
      ∏ j : Fin k, tSingVec ((List.ofFn fun i : Fin n ↦
        tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity) (Fin.castLE hk j) := by
  let P := (List.ofFn fun i : Fin n ↦
    tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
  rw [← Matrix.norm_abs, ← tCompound_tAbs_prod_tCpow k C hC (fun _ ↦ 1 + (t : ℂ) * Complex.I),
    l2_opNorm_tCompound (𝕜 := ℂ) hk (tAbs P)]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [← tSingVec_def (tAbs P), tSingVec_tAbs]

private lemma l2_opNorm_prod_exp_complex_real_rpow {p m n k : ℕ} [NeZero p]
    [DecidableEq (Fin k ↪o Fin (p * m))] (hk : k ≤ p * m)
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {θ : ℝ} (hθ : 0 < θ) :
    ‖(List.ofFn fun i : Fin n ↦ NormedSpace.exp ((θ : ℂ) •
        cfc Real.log (tCompound k (C i)))).prod‖ ^ (1 / θ) =
      ∏ j : Fin k, tSingVec (tRpow (tAbs ((List.ofFn fun i : Fin n ↦
        tRpow (C i) θ).foldl tProd tIdentity)) (1 / θ)) (Fin.castLE hk j) := by
  let P := (List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity
  let Hθ := (List.ofFn fun i : Fin n ↦
    NormedSpace.exp ((θ : ℂ) • cfc Real.log (tCompound k (C i)))).prod
  have hC_tpsd : ∀ i, IsTPSD (C i) := fun i ↦ (hC i).isTPSD
  have hcomp_eq : (List.ofFn fun i : Fin n ↦
      NormedSpace.exp ((θ : ℂ) • cfc Real.log (tCompound k (C i)))).prod =
      (List.ofFn fun i : Fin n ↦ (tCompound k (C i)) ^ θ).prod := by
    congr 1; refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hcomp_pd : (tCompound k (C i)).PosDef := posDef_tCompound k (hC i)
    rw [Matrix.PosDef.rpow_eq_exp_smul_cfc_log hcomp_pd θ]
    congr 1
  change ‖Hθ‖ ^ (1 / θ) = _
  rw [← Matrix.norm_abs Hθ, ← Matrix.norm_rpow_of_pos (Matrix.posSemidef_abs Hθ)
    (one_div_pos.mpr hθ), show Hθ = (List.ofFn fun i : Fin n ↦ (tCompound k (C i)) ^ θ).prod from
      hcomp_eq,
    ← tCompound_tRpow_tAbs_prod_tRpow k C hC_tpsd θ (1 / θ),
    l2_opNorm_tCompound (𝕜 := ℂ) hk (tRpow (tAbs P) (1 / θ))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← tSingVec_def (tRpow (tAbs P) (1 / θ))]

/-- **Equation (109)**: Hirschman compound spectral norm inequality for
complex TPD tensors. -/
theorem hirschman_tCompound_opNorm_le {p m n k : ℕ} [NeZero p] (hk : k ≤ p * m)
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    let Pθ := (List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity
    let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
      tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
    Integrable (fun t : ℝ ↦
        Real.log (∏ j : Fin k, tSingVec (P₁ t) (Fin.castLE hk j)) * hirschmanBeta θ t) volume ∧
      Real.log (∏ j : Fin k, tSingVec (tRpow (tAbs Pθ) (1 / θ)) (Fin.castLE hk j)) ≤
        ∫ t : ℝ,
          Real.log (∏ j : Fin k, tSingVec (P₁ t) (Fin.castLE hk j)) * hirschmanBeta θ t := by
  classical
  intro Pθ P₁
  have : Nonempty (Fin k ↪o Fin (p * m)) := ⟨⟨Fin.castLEEmb hk, Iff.rfl⟩⟩
  let L : Fin n → Matrix (Fin k ↪o Fin (p * m)) (Fin k ↪o Fin (p * m)) ℂ := fun i ↦
    cfc Real.log (tCompound k (C i))
  have hL : ∀ i, (L i).IsHermitian := fun i ↦
    Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
  obtain ⟨hint, hHθ_pos, hlog⟩ := strip_prod_hirschman_bound L hL hθ
  have h1_pt : ∀ t : ℝ, ‖(List.ofFn fun i : Fin n ↦
        NormedSpace.exp ((1 + (t : ℂ) * Complex.I) • L i)).prod‖ =
      ∏ j : Fin k, tSingVec (P₁ t) (Fin.castLE hk j) :=
    fun t ↦ l2_opNorm_prod_exp_complex_one_add_mul_I hk C hC t
  have hθ_eq : ‖(List.ofFn fun i : Fin n ↦ NormedSpace.exp ((θ : ℂ) • L i)).prod‖ ^ (1 / θ) =
      ∏ j : Fin k, tSingVec (tRpow (tAbs Pθ) (1 / θ)) (Fin.castLE hk j) :=
    l2_opNorm_prod_exp_complex_real_rpow hk C hC hθ.1
  dsimp only at hint hlog
  simp_rw [h1_pt] at hint hlog
  rw [← hθ_eq, Real.log_rpow hHθ_pos]
  exact ⟨hint, hlog⟩

/-- Uniform positive lower and upper singular-value bounds for `|∏ C_i^{1 + i t}|`. -/
theorem uniform_bounds_tAbs_prod_tCpow {p m n : ℕ} [NeZero p] [NeZero m]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i)) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ (t : ℝ) (j : Fin (p * m)),
      let P₁ := (List.ofFn fun i : Fin n ↦
        tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
      δ ≤ tSingVec (tAbs P₁) j ∧ tSingVec (tAbs P₁) j ≤ M := by
  let L : Fin n → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := fun i ↦ cfc Real.log (bcirc (C i))
  have hL : ∀ i, (L i).IsHermitian := fun i ↦
    Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
  let K : ℝ := ∏ i : Fin n, Real.exp ‖L i‖
  have hK_pos : 0 < K := Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  refine ⟨K⁻¹, K, inv_pos.mpr hK_pos, fun t j ↦ ?_⟩
  let P₁ := (List.ofFn fun i : Fin n ↦
    tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
  have hbcircP : bcirc P₁ = (List.ofFn fun i : Fin n ↦
      NormedSpace.exp ((1 + (t : ℂ) * Complex.I) • L i)).prod := by
    rw [bcirc_foldl_tProd, bcirc_tIdentity, Matrix.one_mul, List.map_ofFn]
    congr 1; refine congrArg List.ofFn (funext fun i ↦ ?_)
    exact bcirc_tCpow ((isTPD_def _).mp (hC i)).1 _
  have hP_le : ‖bcirc P₁‖ ≤ K := by
    rw [hbcircP]
    refine (list_prod_norm_le Matrix.l2_opNorm_one_le _).trans ?_
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have h := norm_exp_smul_hermitian_le (hL i) (by norm_num : |(1 : ℝ)| ≤ 1) t
    simpa only [Complex.ofReal_one] using h
  have hhi : tSingVec (tAbs P₁) j ≤ K := by
    rw [tSingVec_tAbs]
    exact (tSingVec_le_tOpNorm P₁ j).trans (by rw [tOpNorm_def]; exact hP_le)
  let G : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    (List.ofFn fun i : Fin n ↦
      NormedSpace.exp (-(1 + (t : ℂ) * Complex.I) • L i)).reverse.prod
  have hmulPG : bcirc P₁ * G = 1 := by
    rw [hbcircP]
    have hpair := list_prod_mul_reverse_inv
      (List.ofFn fun i : Fin n ↦
        (NormedSpace.exp ((1 + (t : ℂ) * Complex.I) • L i),
          NormedSpace.exp (-(1 + (t : ℂ) * Complex.I) • L i)))
      (fun q hq ↦ by
        rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩
        simpa only [← neg_smul] using
          Matrix.exp_mul_exp_neg ((1 + (t : ℂ) * Complex.I) • L i))
    simpa only [List.map_ofFn, Function.comp_def, G] using hpair
  have hmulGP : G * bcirc P₁ = 1 := by
    rw [hbcircP]
    have hpair := list_prod_mul_reverse_inv
      (List.ofFn fun i : Fin n ↦
        (NormedSpace.exp (-(1 + (t : ℂ) * Complex.I) • L i),
          NormedSpace.exp ((1 + (t : ℂ) * Complex.I) • L i))).reverse
      (fun q hq ↦ by
        rcases List.mem_reverse.mp hq |> List.mem_ofFn.mp with ⟨i, rfl⟩
        simpa only [← neg_smul] using
          Matrix.exp_neg_mul_exp ((1 + (t : ℂ) * Complex.I) • L i))
    have h1 : (List.map Prod.fst (List.ofFn fun i : Fin n ↦
        (NormedSpace.exp (-(1 + (t : ℂ) * Complex.I) • L i),
          NormedSpace.exp ((1 + (t : ℂ) * Complex.I) • L i))).reverse).prod = G := by
      rw [List.map_reverse]; simp [List.map_ofFn, Function.comp_def, G]
    have h2 : (List.map Prod.snd (List.ofFn fun i : Fin n ↦
        (NormedSpace.exp (-(1 + (t : ℂ) * Complex.I) • L i),
          NormedSpace.exp ((1 + (t : ℂ) * Complex.I) • L i))).reverse).reverse.prod =
        (List.ofFn fun i : Fin n ↦
          NormedSpace.exp ((1 + (t : ℂ) * Complex.I) • L i)).prod := by
      rw [List.map_reverse, List.reverse_reverse]; simp [List.map_ofFn, Function.comp_def]
    rwa [h1, h2] at hpair
  have hG_le : ‖G‖ ≤ K := by
    refine (list_prod_norm_le Matrix.l2_opNorm_one_le _).trans ?_
    rw [List.map_reverse, List.prod_reverse]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have hnz : -(1 + (t : ℂ) * Complex.I) = ((-1 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hnz]
    exact norm_exp_smul_hermitian_le (hL i) (by norm_num) (-t)
  let A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := bcirc (tAbs P₁)
  have hA_pd : A.PosDef := isTPD_iff_bcirc_posDef.mp (isTPD_tAbs_prod_tCpow C hC _)
  have hAA : A * A = (bcirc P₁)ᴴ * bcirc P₁ := by
    dsimp [A]; rw [bcirc_tAbs]; exact Matrix.abs_mul_self (bcirc P₁)
  have hGGH : (A * A) * (G * Gᴴ) = 1 := by
    calc (A * A) * (G * Gᴴ)
        = (bcirc P₁)ᴴ * (bcirc P₁ * G) * Gᴴ := by rw [hAA]; simp only [Matrix.mul_assoc]
      _ = (bcirc P₁)ᴴ * Gᴴ := by rw [hmulPG, Matrix.mul_one]
      _ = (G * bcirc P₁)ᴴ := (Matrix.conjTranspose_mul G (bcirc P₁)).symm
      _ = 1 := by rw [hmulGP, Matrix.conjTranspose_one]
  have hAinv_sq : A⁻¹ * A⁻¹ = G * Gᴴ := by
    have hAu : IsUnit A.det := hA_pd.det_pos.ne'.isUnit
    have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAu
    calc A⁻¹ * A⁻¹ = (A⁻¹ * A⁻¹) * ((A * A) * (G * Gᴴ)) := by rw [hGGH, Matrix.mul_one]
      _ = A⁻¹ * ((A⁻¹ * A) * (A * (G * Gᴴ))) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * (G * Gᴴ)) := by rw [hA_inv, Matrix.one_mul]
      _ = (A⁻¹ * A) * (G * Gᴴ) := by simp only [Matrix.mul_assoc]
      _ = G * Gᴴ := by rw [hA_inv, Matrix.one_mul]
  have hAinv_norm : ‖A⁻¹‖ ≤ K := by
    have hsq : ‖A⁻¹‖ * ‖A⁻¹‖ ≤ K * K := by
      have hstar : A⁻¹ * A⁻¹ = (A⁻¹)ᴴ * A⁻¹ := by rw [hA_pd.inv.isHermitian.eq]
      have hnorm_sq : ‖A⁻¹‖ * ‖A⁻¹‖ = ‖star A⁻¹ * A⁻¹‖ := CStarRing.norm_star_mul_self.symm
      rw [hnorm_sq, Matrix.star_eq_conjTranspose, ← hstar, hAinv_sq]
      refine (Matrix.l2_opNorm_mul G Gᴴ).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul hG_le hG_le (norm_nonneg G) hK_pos.le
    by_contra hlt
    exact (not_le_of_gt (mul_self_lt_mul_self hK_pos.le (not_le.mp hlt))) hsq
  let j' : Fin (Fintype.card (Fin p × Fin m)) :=
    Fin.cast (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) j
  have hsing_j : tSingVec (tAbs P₁) j = hA_pd.isHermitian.eigenvalues₀ j' := by
    rw [tSingVec_of_isTPSD (isTPSD_tAbs P₁), IsHermitian.tEigVec_def]
  have hinv_le : (tSingVec (tAbs P₁) j)⁻¹ ≤ K := by
    conv_lhs =>
      rw [hsing_j, ← Fin.rev_rev j',
        ← congr_fun (Matrix.PosDef.eigenvalues₀_inv hA_pd) (Fin.rev j')]
    have : Nonempty (Fin p × Fin m) := ⟨(0, 0)⟩
    have hle0 : hA_pd.inv.isHermitian.eigenvalues₀ (Fin.rev j') ≤
        hA_pd.inv.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hA_pd.inv.isHermitian.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le _))
    have heq0 : ‖A⁻¹‖ = hA_pd.inv.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hA_pd.inv.posSemidef.l2_opNorm_eq_eigenvalues₀_zero
    exact hle0.trans (heq0 ▸ hAinv_norm)
  have hj_pos : 0 < tSingVec (tAbs P₁) j :=
    (isTPD_iff_tSingVec_pos (isTPSD_tAbs P₁)).mp (isTPD_tAbs_prod_tCpow C hC _) j
  exact ⟨inv_le_of_inv_le₀ hj_pos hinv_le, hhi⟩

/-- Continuity of `t ↦ tSingVec |∏ C_i^{1 + i t}|`. -/
theorem continuous_tSingVec_prod_tCpow {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i)) :
    Continuous (fun t : ℝ ↦ tSingVec (tAbs ((List.ofFn fun i : Fin n ↦
      tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity))) := by
  let L : Fin n → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := fun i ↦ cfc Real.log (bcirc (C i))
  have hbcirc : Continuous (fun t : ℝ ↦ bcirc ((List.ofFn fun i : Fin n ↦
      tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity)) := by
    have heq : (fun t : ℝ ↦ bcirc ((List.ofFn fun i : Fin n ↦
          tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity)) =
        fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
          NormedSpace.exp ((1 + (t : ℂ) * Complex.I) • L i)).prod := funext fun t ↦ by
      rw [bcirc_foldl_tProd, bcirc_tIdentity, Matrix.one_mul, List.map_ofFn]
      congr 1; refine congrArg List.ofFn (funext fun i ↦ ?_)
      exact bcirc_tCpow ((isTPD_def _).mp (hC i)).1 _
    rw [heq]
    have hdiff := differentiable_strip_prod L
    have hline : Continuous (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact hdiff.continuous.comp hline
  have hbcircInv_cont : Continuous (bcircInv (α := Fin m) (β := Fin m) (p := p) (R := ℂ)) :=
    continuous_pi fun k ↦ continuous_pi fun a ↦ continuous_pi fun b ↦ by
      simp only [bcircInv_apply]; exact (continuous_apply (0, b)).comp (continuous_apply (k, a))
  have heq_sing : (fun t : ℝ ↦ tSingVec (tAbs ((List.ofFn fun i : Fin n ↦
        tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity))) =
      fun t : ℝ ↦ tSingVec (bcircInv (bcirc ((List.ofFn fun i : Fin n ↦
        tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity))) := funext fun t ↦ by
    rw [tSingVec_tAbs, bcircInv_bcirc]
  rw [heq_sing]
  exact (continuous_tSingVec.comp hbcircInv_cont).comp hbcirc

private lemma re_prod_tDet_tpd_pos {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i)) :
    0 < (∏ i : Fin n, tDet (C i)).re ∧
      ∏ i : Fin n, tDet (C i) = ((∏ i : Fin n, tDet (C i)).re : ℂ) := by
  have hdet_eq : ∀ i : Fin n, tDet (C i) = ((∏ j : Fin (p * m), tSingVec (C i) j : ℝ) : ℂ) :=
    fun i ↦ tDet_eq_ofReal_prod_tSingVec (hC i).isTPSD
  have hprod : ∏ i : Fin n, tDet (C i) =
      ((∏ i : Fin n, ∏ j : Fin (p * m), tSingVec (C i) j : ℝ) : ℂ) := by
    simp_rw [hdet_eq]; push_cast; rfl
  have hpos : 0 < ∏ i : Fin n, ∏ j : Fin (p * m), tSingVec (C i) j :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
      (isTPD_iff_tSingVec_pos (hC i).isTPSD).mp (hC i) j
  rw [hprod, Complex.ofReal_re]
  exact ⟨hpos, rfl⟩

private lemma finset_integrable_sum {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun τ ↦ ∑ i ∈ s, f i τ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    exact (hf j (mem_insert_self j t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma finset_integral_sum {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ τ, (∑ i ∈ s, f i τ) ∂ν = ∑ i ∈ s, ∫ τ, f i τ ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    rw [integral_add (hf j (mem_insert_self j t))
      (finset_integrable_sum fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-- **Equation (112)**: Hirschman strong log-majorization against
`hirschmanMeasure θ` for complex TPD tensors. -/
theorem strongLogMajorizedBy_tRpow_tAbs_prod_tRpow_hirschman {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    let Pθ := (List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity
    let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
      tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
    StrongLogMajorizedBy (tSingVec (tRpow (tAbs Pθ) (1 / θ)))
      (fun j ↦ expIntegralLog (hirschmanMeasure θ) (fun t ↦ tSingVec (tAbs (P₁ t)) j)) := by
  intro Pθ P₁
  have : IsProbabilityMeasure (hirschmanMeasure θ) := isProbabilityMeasure_hirschmanMeasure hθ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [strongLogMajorizedBy_iff, TauCeti.isLogMajorizedBy_iff]
    refine ⟨⟨fun i _ _ ↦ Fin.elim0 (Fin.cast (mul_zero p) i),
      fun i _ _ ↦ Fin.elim0 (Fin.cast (mul_zero p) i),
      fun i ↦ Fin.elim0 (Fin.cast (mul_zero p) i),
      fun i ↦ Fin.elim0 (Fin.cast (mul_zero p) i), fun k ↦ by simp⟩, by simp⟩
  · have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨δ, M, hδ_pos, hbdd⟩ := uniform_bounds_tAbs_prod_tCpow C hC
    have hcont : Continuous (fun t : ℝ ↦ tSingVec (tAbs (P₁ t))) :=
      continuous_tSingVec_prod_tCpow C hC
    have hw_meas : ∀ j : Fin (p * m),
        AEStronglyMeasurable (fun t : ℝ ↦ tSingVec (tAbs (P₁ t)) j) (hirschmanMeasure θ) :=
      fun j ↦ ((continuous_apply j).comp hcont).measurable.aestronglyMeasurable
    have hy_eq : ∀ j : Fin (p * m),
        expIntegralLog (hirschmanMeasure θ) (fun t ↦ tSingVec (tAbs (P₁ t)) j) =
          Real.exp (∫ t : ℝ, Real.log (tSingVec (tAbs (P₁ t)) j) * hirschmanBeta θ t) := by
      intro j
      have hint_m : Integrable (fun t ↦ Real.log (tSingVec (tAbs (P₁ t)) j))
          (hirschmanMeasure θ) :=
        (expIntegralLog_of_pos_bdd (M := M) (hirschmanMeasure θ) (hw_meas j) hδ_pos
          (Eventually.of_forall fun t ↦ hbdd t j)).1
      rw [expIntegralLog_eq_exp_of_ae_pos_integrable
        (Eventually.of_forall fun t ↦ hδ_pos.trans_le (hbdd t j).1) hint_m,
        integral_hirschmanMeasure hθ]
      simp only [smul_eq_mul, mul_comm (hirschmanBeta θ _)]; rfl
    have hy_int : ∀ j : Fin (p * m),
        Integrable (fun t : ℝ ↦ Real.log (tSingVec (tAbs (P₁ t)) j) * hirschmanBeta θ t) volume :=
      fun j ↦ by
        have hint_m := (expIntegralLog_of_pos_bdd (M := M) (hirschmanMeasure θ) (hw_meas j)
          hδ_pos (Eventually.of_forall fun t ↦ hbdd t j)).1
        simpa only [smul_eq_mul, mul_comm (hirschmanBeta θ _)] using
          (integrable_hirschmanMeasure_iff hθ).mp hint_m
    have hy_anti : Antitone (fun j : Fin (p * m) ↦
        expIntegralLog (hirschmanMeasure θ) (fun t ↦ tSingVec (tAbs (P₁ t)) j)) :=
      antitone_expIntegralLog_vec (hirschmanMeasure θ)
        (fun t _ _ h ↦ tSingVec_antitone _ h) hw_meas
        (Eventually.of_forall fun t j ↦ ⟨hδ_pos.le.trans (hbdd t j).1, (hbdd t j).2⟩)
    have hprefix_le : ∀ {k : ℕ} (hk : k ≤ p * m),
        (∏ j : Fin k, tSingVec (tRpow (tAbs Pθ) (1 / θ)) (Fin.castLE hk j)) ≤
          ∏ j : Fin k, expIntegralLog (hirschmanMeasure θ)
            (fun t ↦ tSingVec (tAbs (P₁ t)) (Fin.castLE hk j)) := by
      intro k hk
      classical
      obtain ⟨_, hlog⟩ := hirschman_tCompound_opNorm_le hk C hC hθ
      have hrhs_eq : (∏ j : Fin k, expIntegralLog (hirschmanMeasure θ)
          (fun t ↦ tSingVec (tAbs (P₁ t)) (Fin.castLE hk j))) =
          Real.exp (∫ t : ℝ, Real.log (∏ j : Fin k, tSingVec (P₁ t) (Fin.castLE hk j)) *
            hirschmanBeta θ t) := by
        simp_rw [hy_eq, ← Real.exp_sum]
        congr 1
        rw [← finset_integral_sum fun j _ ↦ hy_int (Fin.castLE hk j)]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [← Finset.sum_mul]
        congr 1
        have hpos_j : ∀ j : Fin k, tSingVec (tAbs (P₁ t)) (Fin.castLE hk j) ≠ 0 := fun j ↦
          (hδ_pos.trans_le (hbdd t (Fin.castLE hk j)).1).ne'
        rw [← Real.log_prod fun j _ ↦ hpos_j j]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [tSingVec_tAbs]
      have hlhs_pos : 0 < ∏ j : Fin k, tSingVec (tRpow (tAbs Pθ) (1 / θ)) (Fin.castLE hk j) :=
        Finset.prod_pos fun j _ ↦
          (isTPD_iff_tSingVec_pos (isTPD_tRpow (isTPD_tAbs_prod_tRpow_complex C hC θ) _).isTPSD).mp
            (isTPD_tRpow (isTPD_tAbs_prod_tRpow_complex C hC θ) _) _
      rw [hrhs_eq, ← Real.exp_log hlhs_pos, Real.exp_le_exp]
      exact hlog
    have hfilt_eq : ∀ {k : ℕ} (hk : k ≤ p * m),
        ∀ v : Fin (p * m) → ℝ,
          (∏ j : Fin (p * m) with j.val < k, v j) = ∏ j : Fin k, v (Fin.castLE hk j) := by
      intro k hk v
      have hmap : (Finset.univ.filter fun j : Fin (p * m) ↦ j.val < k) =
          Finset.univ.map (Fin.castLEEmb hk) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
      rw [hmap, Finset.prod_map]; rfl
    have hprod_eq : (∏ j : Fin (p * m), tSingVec (tRpow (tAbs Pθ) (1 / θ)) j) =
        ∏ j : Fin (p * m), expIntegralLog (hirschmanMeasure θ)
          (fun t ↦ tSingVec (tAbs (P₁ t)) j) := by
      obtain ⟨hdet_pos, _⟩ := re_prod_tDet_tpd_pos C hC
      have hlhs_det : (∏ j : Fin (p * m), tSingVec (tRpow (tAbs Pθ) (1 / θ)) j) =
          (∏ i : Fin n, tDet (C i)).re := by
        rw [← re_tDet_eq_prod_tSingVec (isTPSD_tRpow (isTPSD_tAbs Pθ) _),
          tDet_tRpow_tAbs_prod_tCpow_complex C hC hθ.1.ne', RCLike.re_eq_complex_re]
      have hrhs_det : (∏ j : Fin (p * m), expIntegralLog (hirschmanMeasure θ)
          (fun t ↦ tSingVec (tAbs (P₁ t)) j)) = (∏ i : Fin n, tDet (C i)).re := by
        simp_rw [hy_eq, ← Real.exp_sum]
        rw [← finset_integral_sum fun j _ ↦ hy_int j]
        have heq_const : (fun t : ℝ ↦ ∑ j : Fin (p * m),
            Real.log (tSingVec (tAbs (P₁ t)) j) * hirschmanBeta θ t) =
            fun t : ℝ ↦ Real.log (∏ i : Fin n, tDet (C i)).re * hirschmanBeta θ t :=
          funext fun t ↦ by
            rw [← Finset.sum_mul, ← Real.log_prod fun j _ ↦ (hδ_pos.trans_le (hbdd t j).1).ne',
              ← re_tDet_eq_prod_tSingVec (isTPSD_tAbs (P₁ t)), tDet_tAbs_prod_tCpow_complex C hC t,
              RCLike.re_eq_complex_re]
        rw [heq_const, integral_const_mul, integral_hirschmanBeta_eq_one hθ, mul_one,
          Real.exp_log hdet_pos]
      exact hlhs_det.trans hrhs_det.symm
    rw [strongLogMajorizedBy_iff, TauCeti.isLogMajorizedBy_iff]
    refine ⟨⟨tSingVec_antitone _, hy_anti, tSingVec_nonneg _,
      fun j ↦ expIntegralLog_nonneg _ _, fun k ↦ ?_⟩, hprod_eq⟩
    rcases le_total k (p * m) with hk | hk
    · simpa only [hfilt_eq hk] using hprefix_le hk
    · have hfilt_univ : (Finset.univ.filter fun j : Fin (p * m) ↦ j.val < k) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      rw [hfilt_univ, hprod_eq]

/-- **Equation (114)**: pre-limit `tUINorm` inequality for log-convex `f`
against `hirschmanMeasure θ`. -/
theorem tUINorm_tCfc_tRpow_tAbs_prod_le_hirschman {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    let Pθ := (List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity
    let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
      tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
    Integrable (fun t : ℝ ↦ Real.log (tUINorm ρ (tCfc f (tAbs (P₁ t)))) * hirschmanBeta θ t)
        volume ∧
      tUINorm ρ (tCfc f (tRpow (tAbs Pθ) (1 / θ))) ≤
        expIntegralLog (hirschmanMeasure θ) (fun t ↦ tUINorm ρ (tCfc f (tAbs (P₁ t)))) := by
  intro Pθ P₁
  have : IsProbabilityMeasure (hirschmanMeasure θ) := isProbabilityMeasure_hirschmanMeasure hθ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ∀ v : Fin (p * 0) → ℝ, ρ v = 0 := fun v ↦ by
      rw [show v = 0 from funext fun i ↦ Fin.elim0 (Fin.cast (mul_zero p) i), map_zero]
    simp [tUINorm_def, h0]
  · have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨δ, M, hδ_pos, hbdd⟩ := uniform_bounds_tAbs_prod_tCpow C hC
    have hmaj := strongLogMajorizedBy_tRpow_tAbs_prod_tRpow_hirschman C hC hθ
    have hmeas : AEStronglyMeasurable (fun t ↦ tSingVec (tAbs (P₁ t))) (hirschmanMeasure θ) :=
      (continuous_tSingVec_prod_tCpow C hC).measurable.aestronglyMeasurable
    have hres := strongLogMajorized_integral_tUINorm_le_of_pos_bdd (hirschmanMeasure θ)
      (isTPD_tRpow (isTPD_tAbs_prod_tRpow_complex C hC θ) (1 / θ))
      (fun t ↦ isTPSD_tAbs (P₁ t)) hmeas ⟨δ, M, hδ_pos, Eventually.of_forall hbdd⟩ hmaj
      hρ hf_pos hf_conv
    exact ⟨by simpa only [smul_eq_mul, mul_comm (hirschmanBeta θ _)] using
        (integrable_hirschmanMeasure_iff hθ).mp hres.1,
      hres.2.2⟩

/-- **Equation (115)**: pre-limit `tUINorm` inequality for convex `g`
against `hirschmanMeasure θ`. -/
theorem tUINorm_tCfc_tRpow_tAbs_prod_add_le_hirschman {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : ℝ → ℝ} (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    let Pθ := (List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity
    let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
      tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
    Integrable (fun t : ℝ ↦ tUINorm ρ (tCfc g (tAbs (P₁ t))) * hirschmanBeta θ t) volume ∧
      tUINorm ρ (tCfc g (tRpow (tAbs Pθ) (1 / θ))) ≤
        ∫ t : ℝ, tUINorm ρ (tCfc g (tAbs (P₁ t))) * hirschmanBeta θ t := by
  intro Pθ P₁
  have : IsProbabilityMeasure (hirschmanMeasure θ) := isProbabilityMeasure_hirschmanMeasure hθ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ∀ v : Fin (p * 0) → ℝ, ρ v = 0 := fun v ↦ by
      rw [show v = 0 from funext fun i ↦ Fin.elim0 (Fin.cast (mul_zero p) i), map_zero]
    simp [tUINorm_def, h0]
  · have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨δ, M, hδ_pos, hbdd⟩ := uniform_bounds_tAbs_prod_tCpow C hC
    have hmaj := strongLogMajorizedBy_tRpow_tAbs_prod_tRpow_hirschman C hC hθ
    have hmeas : AEStronglyMeasurable (fun t ↦ tSingVec (tAbs (P₁ t))) (hirschmanMeasure θ) :=
      (continuous_tSingVec_prod_tCpow C hC).measurable.aestronglyMeasurable
    have hres := strongLogMajorized_integral_tUINorm_add_le_of_pos_bdd (hirschmanMeasure θ)
      (isTPD_tRpow (isTPD_tAbs_prod_tRpow_complex C hC θ) (1 / θ))
      (fun t ↦ isTPSD_tAbs (P₁ t)) hmeas ⟨δ, M, hδ_pos, Eventually.of_forall hbdd⟩ hmaj
      hρ hg_nn hg_conv
    refine ⟨by simpa only [smul_eq_mul, mul_comm (hirschmanBeta θ _)] using
        (integrable_hirschmanMeasure_iff hθ).mp hres.1, ?_⟩
    have heq := integral_hirschmanMeasure hθ (fun t ↦ tUINorm ρ (tCfc g (tAbs (P₁ t))))
    simp only [smul_eq_mul, mul_comm (hirschmanBeta θ _)] at heq
    exact heq ▸ hres.2

end HirschmanCompoundInequalities

end Papers.arxiv_2109_10880
