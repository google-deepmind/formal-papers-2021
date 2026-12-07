module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Benjamin Unger, "Passivity
   preserving model reduction via spectral factorization", arXiv:2103.13194,
   https://arxiv.org/abs/2103.13194. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import Papers.arxiv_2103_13194.Defs
public import Papers.arxiv_2103_13194.HardyErrorBound

import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# MIMO `H₂`-Optimality Conditions (`thm:H2optimal`)

This module formalizes the MIMO `H₂`-optimality conditions (Theorem 2.6, `\label{thm:H2optimal}`)
for pole-residue and real Hurwitz state-space reduced-order models from Tobias Breiten and
Benjamin Unger, *Passivity preserving model reduction via spectral factorization*
(`arXiv:2103.13194v3`).
-/

open Complex Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius

public section

noncomputable section

namespace Papers.arxiv_2103_13194

/-! ### Private Matrix and Analytic Helpers -/

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_finset_sum_real s hfs), ih hfs]

private lemma map_star_mul {p q r : Type*} [Fintype q]
    (A : Matrix p q ℂ) (B : Matrix q r ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_star_inv {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    M⁻¹.map star = (M.map star)⁻¹ := by
  have hdet : (M.map star).det = star M.det := by
    change (M.map (starRingEnd ℂ)).det = (starRingEnd ℂ) M.det
    exact (RingHom.map_det (starRingEnd ℂ) M).symm
  by_cases hM : IsUnit M.det
  · refine (Matrix.inv_eq_right_inv ?_).symm
    calc M.map star * M⁻¹.map star = (M * M⁻¹).map star := (map_star_mul M M⁻¹).symm
      _ = (1 : Matrix n n ℂ).map star := by rw [Matrix.mul_nonsing_inv M hM]
      _ = 1 := by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · have hM' : ¬ IsUnit (M.map star).det := by
      rw [hdet]; exact fun hu ↦ hM (by simpa using hu.star)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.nonsing_inv_apply_not_isUnit _ hM']
    ext i j; simp

private lemma deriv_matrix_apply {p m : Type*} [Finite p] [Finite m]
    {F : ℂ → Matrix p m ℂ} {s₀ : ℂ}
    (hdiff : ∀ (i : p) (j : m), DifferentiableAt ℂ (fun z ↦ F z i j) s₀) (i : p) (j : m) :
    deriv F s₀ i j = deriv (fun z ↦ F z i j) s₀ := by
  have _ : Fintype p := Fintype.ofFinite p
  have _ : Fintype m := Fintype.ofFinite m
  let φ : (p → m → ℂ) →L[ℂ] Matrix p m ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hpi : HasDerivAt (fun z (a : p) (b : m) ↦ F z a b)
      (fun a b ↦ deriv (fun z ↦ F z a b) s₀) s₀ :=
    hasDerivAt_pi.mpr fun a ↦ hasDerivAt_pi.mpr fun b ↦ (hdiff a b).hasDerivAt
  have hd : HasDerivAt F (Matrix.of fun a b ↦ deriv (fun z ↦ F z a b) s₀) s₀ :=
    φ.hasFDerivAt.comp_hasDerivAt s₀ hpi
  exact congrFun (congrFun hd.deriv i) j

private lemma star_deriv_of_realSymm {f : ℂ → ℂ} {s₀ : ℂ}
    (hs₀ : s₀ ∈ openRightHalfPlane) (hdiff : DifferentiableOn ℂ f openRightHalfPlane)
    (hsym : ∀ z ∈ openRightHalfPlane, star (f z) = f (star z)) :
    star (deriv f s₀) = deriv f (star s₀) := by
  have hlim : Tendsto (fun h : ℂ ↦ h⁻¹ * (f (s₀ + h) - f s₀)) (𝓝[≠] (0 : ℂ))
      (𝓝 (deriv f s₀)) := by
    simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul] using
      (hdiff.differentiableAt (isOpen_openRightHalfPlane.mem_nhds hs₀)).hasDerivAt
  have hstar_map : Tendsto (star : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_star.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds |>.trans (by simp))
      (eventually_nhdsWithin_of_forall fun h hh ↦ by simpa using hh)
  have hcomp := (continuous_star.tendsto _).comp (hlim.comp hstar_map)
  have hev : (fun h : ℂ ↦ star ((star h)⁻¹ * (f (s₀ + star h) - f s₀))) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun h : ℂ ↦ h⁻¹ * (f (star s₀ + h) - f (star s₀)) := by
    have hopen : {h : ℂ | s₀ + star h ∈ openRightHalfPlane} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_openRightHalfPlane.preimage (continuous_const.add continuous_star)).mem_nhds
        (by simpa using hs₀)
    filter_upwards [nhdsWithin_le_nhds hopen] with h hh
    simp only [star_mul', star_inv₀, star_star, star_sub, hsym _ hh, hsym _ hs₀, star_add]
  exact (hasDerivAt_iff_tendsto_slope_zero.mpr (by simpa [smul_eq_mul] using hcomp.congr' hev)
    |>.deriv).symm

private lemma eq_zero_of_quad_nonneg {a b ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ, |t| < ε → 0 ≤ -2 * t * a + t ^ 2 * b) : a = 0 := by
  by_contra ha
  set C : ℝ := max b 0 + 1
  have hC : 0 < C := by positivity
  set δ : ℝ := min (ε / 2) (|a| / C)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (div_pos (abs_pos.mpr ha) hC)
  have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδb : δ * b < |a| := lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_left b 0) (lt_add_one _)) hδ_pos)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le).trans_eq (div_mul_cancel₀ |a| hC.ne'))
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have := h (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_lt)
    rw [abs_of_neg ha_neg] at hδb; nlinarith
  · have := h δ (by rw [abs_of_pos hδ_pos]; exact hδ_lt)
    rw [abs_of_pos ha_pos] at hδb; nlinarith

private lemma eq_zero_of_forall_star_dotProduct_re_eq_zero {p : Type*} [Fintype p] {x : p → ℂ}
    (h : ∀ u : p → ℂ, (star u ⬝ᵥ x).re = 0) : x = 0 := by
  classical
  ext i
  have hsingle : ∀ c : ℂ, star (Pi.single i c) ⬝ᵥ x = star c * x i := fun c ↦ by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp
    · intro a _ ha; simp [Pi.single_eq_of_ne ha]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have h1 := h (Pi.single i 1); rw [hsingle] at h1
  have hI := h (Pi.single i I); rw [hsingle] at hI
  exact Complex.ext (by simpa using h1) (by simpa [Complex.star_def, Complex.conj_I] using hI)

private lemma eq_zero_of_forall_star_mul_re_eq_zero {z : ℂ}
    (h : ∀ δ : ℂ, (star δ * (-z)).re = 0) : z = 0 := by
  have h1 := h 1; have hI := h I
  simp only [star_one, one_mul, Complex.neg_re, neg_eq_zero] at h1
  simp only [Complex.star_def, Complex.conj_I, neg_mul, mul_neg, neg_neg,
    Complex.I_mul_re, neg_eq_zero] at hI
  exact Complex.ext h1 hI

private lemma isInH2Right_entry {p m : Type*} {F : ℂ → Matrix p m ℂ} (hF : IsInH2Right F)
    (i : p) (j : m) : Complex.IsInHalfPlaneHardy (fun s ↦ F s i j) :=
  isInH2Right_iff.mp hF i j

private lemma isInH2Right_add {p m : Type*} {F G : ℂ → Matrix p m ℂ}
    (hF : IsInH2Right F) (hG : IsInH2Right G) : IsInH2Right (fun s ↦ F s + G s) :=
  isInH2Right_iff.mpr fun i j ↦ (isInH2Right_entry hF i j).add (isInH2Right_entry hG i j)

private lemma isInH2Right_sub {p m : Type*} {F G : ℂ → Matrix p m ℂ}
    (hF : IsInH2Right F) (hG : IsInH2Right G) : IsInH2Right (fun s ↦ F s - G s) :=
  isInH2Right_iff.mpr fun i j ↦ (isInH2Right_entry hF i j).sub (isInH2Right_entry hG i j)

private lemma isInH2Right_smul {p m : Type*} {F : ℂ → Matrix p m ℂ}
    (c : ℂ) (hF : IsInH2Right F) : IsInH2Right (fun s ↦ c • F s) :=
  isInH2Right_iff.mpr fun i j ↦ (isInH2Right_entry hF i j).smul c

private lemma isInH2Right_rankOne {p m : Type*} {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane)
    (u : p → ℂ) (v : m → ℂ) :
    IsInH2Right (fun s ↦ (s - lam)⁻¹ • Matrix.vecMulVec u v) :=
  isInH2Right_iff.mpr fun i j ↦ by
    simpa only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_comm] using
      (Complex.isInHalfPlaneHardy_inv_sub hlam).smul (u i * v j)

/-! ### Pole-Residue Definitions, Hardy Norm, and Cauchy Reproducing Formulas -/

section H2Optimality

variable {p m idx : Type*}

/-- Pole-residue transfer function `G̃(s) = ∑ k, (s - lam k)⁻¹ • (l k) (r k)ᵀ`. -/
def poleResidueTransfer [Fintype idx] (lam : idx → ℂ) (l : idx → p → ℂ) (r : idx → m → ℂ)
    (s : ℂ) : Matrix p m ℂ :=
  ∑ k : idx, (s - lam k)⁻¹ • Matrix.vecMulVec (l k) (r k)

/-- Definitional expansion of `poleResidueTransfer`. -/
theorem poleResidueTransfer_def [Fintype idx] (lam : idx → ℂ) (l : idx → p → ℂ) (r : idx → m → ℂ)
    (s : ℂ) :
    poleResidueTransfer lam l r s =
      ∑ k : idx, (s - lam k)⁻¹ • Matrix.vecMulVec (l k) (r k) := by rfl

@[simp]
theorem poleResidueTransfer_apply [Fintype idx] (lam : idx → ℂ) (l : idx → p → ℂ)
    (r : idx → m → ℂ) (s : ℂ) (i : p) (j : m) :
    poleResidueTransfer lam l r s i j = ∑ k : idx, (s - lam k)⁻¹ * (l k i * r k j) := by
  simp [poleResidueTransfer_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- A pole-residue family `(lam, l, r)` is *conjugate-closed* under an involution `σ : idx ≃ idx`
if `σ (σ k) = k` and `σ` acts by complex conjugation on poles and left/right residue vectors. -/
def IsConjugateClosed (σ : idx ≃ idx) (lam : idx → ℂ) (l : idx → p → ℂ) (r : idx → m → ℂ) :
    Prop :=
  (∀ k, σ (σ k) = k) ∧ (∀ k, lam (σ k) = star (lam k)) ∧
    (∀ k, l (σ k) = star (l k)) ∧ (∀ k, r (σ k) = star (r k))

/-- Definitional expansion of `IsConjugateClosed`. -/
theorem isConjugateClosed_def (σ : idx ≃ idx) (lam : idx → ℂ) (l : idx → p → ℂ)
    (r : idx → m → ℂ) :
    IsConjugateClosed σ lam l r =
      ((∀ k, σ (σ k) = k) ∧ (∀ k, lam (σ k) = star (lam k)) ∧
        (∀ k, l (σ k) = star (l k)) ∧ (∀ k, r (σ k) = star (r k))) := by rfl

@[simp]
theorem isConjugateClosed_iff {σ : idx ≃ idx} {lam : idx → ℂ} {l : idx → p → ℂ}
    {r : idx → m → ℂ} :
    IsConjugateClosed σ lam l r ↔
      (∀ k, σ (σ k) = k) ∧ (∀ k, lam (σ k) = star (lam k)) ∧
        (∀ k, l (σ k) = star (l k)) ∧ (∀ k, r (σ k) = star (r k)) := by exact Iff.rfl

/-- Conjugate symmetry `(G s).map star = G (star s)` on the open right half-plane, satisfied by
every real-coefficient transfer function. -/
def IsRealSymmOnRHP (G : ℂ → Matrix p m ℂ) : Prop :=
  ∀ s ∈ openRightHalfPlane, (G s).map star = G (star s)

/-- Definitional expansion of `IsRealSymmOnRHP`. -/
theorem isRealSymmOnRHP_def (G : ℂ → Matrix p m ℂ) :
    IsRealSymmOnRHP G = ∀ s ∈ openRightHalfPlane, (G s).map star = G (star s) := by rfl

@[simp]
theorem isRealSymmOnRHP_iff {G : ℂ → Matrix p m ℂ} :
    IsRealSymmOnRHP G ↔ ∀ s ∈ openRightHalfPlane, (G s).map star = G (star s) := by exact Iff.rfl

/-- Relation between the paper's unnormalized squared `H₂(ℂ_+)` norm and the normalized
`Complex.halfPlaneHardyNormSq` summed over matrix entries. -/
theorem h2RightNormSq_eq_two_pi_mul_sum [Fintype p] [Fintype m] {F : ℂ → Matrix p m ℂ}
    (hF : IsInH2Right F) :
    h2RightNormSq F =
      (2 * Real.pi) * ∑ i : p, ∑ j : m, Complex.halfPlaneHardyNormSq (fun s ↦ F s i j) := by
  rw [h2RightNormSq_eq_l2ImagNormSq hF, l2ImagNormSq_def]
  simp only [frobNormSq_def]
  rw [integral_finset_sum_real _ fun i _ ↦
    integrable_finset_sum_real _ fun j _ ↦ (isInH2Right_entry hF i j).integrable_sq_boundary]
  simp_rw [Complex.halfPlaneHardyNormSq_eq_integral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum_real _ fun j _ ↦ (isInH2Right_entry hF i j).integrable_sq_boundary]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Every pole-residue transfer function with poles in `openLeftHalfPlane` belongs to `H₂(ℂ_+)`. -/
theorem isInH2Right_poleResidueTransfer [Fintype idx] {lam : idx → ℂ}
    (hlam : ∀ k, lam k ∈ openLeftHalfPlane) (l : idx → p → ℂ) (r : idx → m → ℂ) :
    IsInH2Right (poleResidueTransfer lam l r) := by
  refine isInH2Right_iff.mpr fun i j ↦ ?_
  have hfun : (fun s ↦ poleResidueTransfer lam l r s i j) =
      fun s ↦ ∑ k : idx, (l k i * r k j) • (s - lam k)⁻¹ := by
    ext s; simp only [poleResidueTransfer_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hfun]
  induction (Finset.univ : Finset idx) using Finset.cons_induction with
  | empty => simpa using Complex.isInHalfPlaneHardy_zero (E := ℂ)
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    exact ((Complex.isInHalfPlaneHardy_inv_sub (hlam a)).smul (l a i * r a j)).add ih

/-- Conjugate-closed pole-residue transfer functions are real-symmetric on `openRightHalfPlane`. -/
theorem isRealSymmOnRHP_poleResidueTransfer [Fintype idx] {σ : idx ≃ idx}
    {lam : idx → ℂ} {l : idx → p → ℂ} {r : idx → m → ℂ} (hcc : IsConjugateClosed σ lam l r) :
    IsRealSymmOnRHP (poleResidueTransfer lam l r) := by
  intro s _; ext i j
  simp only [Matrix.map_apply, poleResidueTransfer_apply, star_sum, star_mul', star_inv₀, star_sub]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcc.2.1 k, show l (σ k) i = star (l k i) from congrFun (hcc.2.2.1 k) i,
    show r (σ k) j = star (r k j) from congrFun (hcc.2.2.2 k) j,
    star_star, star_star, star_star]

/-- Equivalence between `Matrix.IsHurwitzStable A` and `Matrix.IsHurwitzPencil 1 (A.map ofReal)`. -/
theorem isHurwitzStable_iff_isHurwitzPencil {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    A.IsHurwitzStable ↔ Matrix.IsHurwitzPencil (1 : Matrix n n ℂ) (A.map Complex.ofReal) := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector, Matrix.isHurwitzPencil_iff,
    and_iff_right isUnit_one]
  change (∀ (z : ℂ) (v : n → ℂ), v ≠ 0 → A.map Complex.ofReal *ᵥ v = z • v → z.re < 0) ↔ _
  constructor
  · intro hA s hs
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul
    exact not_lt_of_ge hs (hA s v hv hmul.symm)
  · intro hP z v hv heig
    by_contra hge; rw [not_lt] at hge
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (hP z hge)
    exact (isUnit_iff_ne_zero.mp hu) (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]⟩)

/-- Every real LTI transfer function `transferFun A B C D` satisfies conjugate symmetry
`(G s).map star = G (star s)` on `openRightHalfPlane`. -/
theorem isRealSymmOnRHP_transferFun {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    IsRealSymmOnRHP (transferFun A B C D) := by
  intro s _
  have hC : (C.map Complex.ofReal).map star = C.map Complex.ofReal := by ext a b; simp
  have hB : (B.map Complex.ofReal).map star = B.map Complex.ofReal := by ext a b; simp
  have hD : (D.map Complex.ofReal).map star = D.map Complex.ofReal := by ext a b; simp
  have hpen : (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal).map star =
      star s • (1 : Matrix n n ℂ) - A.map Complex.ofReal := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  have hadd : ∀ (X Y : Matrix p m ℂ), (X + Y).map star = X.map star + Y.map star := fun _ _ ↦ by
    ext a b; simp
  rw [transferFun_eq, transferFun_eq, hadd, map_star_mul, map_star_mul, map_star_inv, hpen,
    hC, hB, hD]

/-- Cauchy reproducing inner-product formula for a rank-one pole basis function
`(s - lam)⁻¹ • u vᵀ` against any `E ∈ H₂(ℂ_+; ℂ^{p×m})`. -/
theorem cauchy_frob_inner_pole [Fintype p] [Fintype m] {E : ℂ → Matrix p m ℂ}
    (hE : IsInH2Right E) {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane)
    (u : p → ℂ) (v : m → ℂ) :
    ∑ i : p, ∑ j : m,
        ∫ s : ℂ, star (((s - lam)⁻¹ • Matrix.vecMulVec u v) i j) * E s i j ∂imagAxisMeasure =
      star u ⬝ᵥ (E (-star lam) *ᵥ star v) := by
  have hentry : ∀ (i : p) (j : m),
      ∫ s : ℂ, star (((s - lam)⁻¹ • Matrix.vecMulVec u v) i j) * E s i j ∂imagAxisMeasure =
        star (u i) * (E (-star lam) i j * star (v j)) := fun i j ↦ by
    rw [show (fun s : ℂ ↦ star (((s - lam)⁻¹ • Matrix.vecMulVec u v) i j) * E s i j) =
        fun s : ℂ ↦ (star (u i) * star (v j)) * ((star (s - lam))⁻¹ • E s i j) by
          ext s; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, star_mul',
            star_inv₀]; ring,
      integral_const_mul,
      Complex.integral_inv_star_sub_smul_imagAxisMeasure (isInH2Right_entry hE i j) hlam]
    ring
  simp_rw [hentry, dotProduct, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]

/-- Cauchy derivative reproducing inner-product formula for a double-pole rank-one function
`((s - lam)²)⁻¹ • u vᵀ` against any `E ∈ H₂(ℂ_+; ℂ^{p×m})`. -/
theorem cauchy_frob_inner_pole_deriv [Fintype p] [Fintype m] {E : ℂ → Matrix p m ℂ}
    (hE : IsInH2Right E) {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane)
    (u : p → ℂ) (v : m → ℂ) :
    ∑ i : p, ∑ j : m,
        ∫ s : ℂ, star ((((s - lam) ^ 2)⁻¹ • Matrix.vecMulVec u v) i j) * E s i j
          ∂imagAxisMeasure =
      -(star u ⬝ᵥ (deriv E (-star lam) *ᵥ star v)) := by
  have hdiff : ∀ (i : p) (j : m), DifferentiableAt ℂ (fun z ↦ E z i j) (-star lam) := fun i j ↦
    (isInH2Right_entry hE i j).differentiableOn.differentiableAt (isOpen_openRightHalfPlane.mem_nhds
      (Complex.neg_star_mem_openRightHalfPlane_iff.mpr hlam))
  have hentry : ∀ (i : p) (j : m),
      ∫ s : ℂ, star ((((s - lam) ^ 2)⁻¹ • Matrix.vecMulVec u v) i j) * E s i j ∂imagAxisMeasure =
        -(star (u i) * (deriv E (-star lam) i j * star (v j))) := fun i j ↦ by
    rw [show (fun s : ℂ ↦ star ((((s - lam) ^ 2)⁻¹ • Matrix.vecMulVec u v) i j) * E s i j) =
        fun s : ℂ ↦ (star (u i) * star (v j)) * (((star (s - lam)) ^ 2)⁻¹ • E s i j) by
          ext s; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, star_mul',
            star_inv₀, star_pow]; ring,
      integral_const_mul,
      Complex.integral_inv_star_sub_sq_smul_imagAxisMeasure (isInH2Right_entry hE i j) hlam,
      deriv_matrix_apply hdiff i j]
    ring
  simp_rw [hentry, Finset.sum_neg_distrib, dotProduct, Matrix.mulVec, dotProduct, Pi.star_apply,
    Finset.mul_sum]

private lemma integrable_star_mul_imagAxis {f g : ℂ → ℂ}
    (hf : Complex.IsInHalfPlaneHardy f) (hg : Complex.IsInHalfPlaneHardy g) :
    Integrable (fun s : ℂ ↦ star (f s) * g s) imagAxisMeasure := by
  rw [Complex.integrable_imagAxisMeasure_iff]
  refine ((hf.integrable_sq_boundary.add hg.integrable_sq_boundary).div_const 2).mono'
    ((Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable_boundary).mul
      hg.aestronglyMeasurable_boundary) (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, norm_mul, norm_star]
  nlinarith [sq_nonneg (‖f (I * (ω : ℂ))‖ - ‖g (I * (ω : ℂ))‖)]

private lemma h2_sub_expand [Fintype p] [Fintype m] {E Δ : ℂ → Matrix p m ℂ}
    (hE : IsInH2Right E) (hΔ : IsInH2Right Δ) :
    (2 * Real.pi)⁻¹ * (h2RightNormSq (fun s ↦ E s - Δ s) - h2RightNormSq E) =
      -2 * (∑ i : p, ∑ j : m, ∫ s : ℂ, star (Δ s i j) * E s i j ∂imagAxisMeasure).re +
        ∑ i : p, ∑ j : m, Complex.halfPlaneHardyNormSq (fun s ↦ Δ s i j) := by
  rw [h2RightNormSq_eq_two_pi_mul_sum (isInH2Right_sub hE hΔ), h2RightNormSq_eq_two_pi_mul_sum hE,
    ← mul_sub, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hentry : ∀ (i : p) (j : m),
      Complex.halfPlaneHardyNormSq (fun s ↦ (E s - Δ s) i j) -
        Complex.halfPlaneHardyNormSq (fun s ↦ E s i j) =
      -2 * (∫ s : ℂ, star (Δ s i j) * E s i j ∂imagAxisMeasure).re +
        Complex.halfPlaneHardyNormSq (fun s ↦ Δ s i j) := fun i j ↦ by
    have hE2 := (isInH2Right_entry hE i j).integrable_sq_imagAxisMeasure
    have hΔ2 := (isInH2Right_entry hΔ i j).integrable_sq_imagAxisMeasure
    have hcross := integrable_star_mul_imagAxis (isInH2Right_entry hΔ i j)
      (isInH2Right_entry hE i j)
    have hre : Integrable (fun s : ℂ ↦ (star (Δ s i j) * E s i j).re) imagAxisMeasure :=
      Complex.reCLM.integrable_comp hcross
    simp only [Complex.halfPlaneHardyNormSq_def, Matrix.sub_apply]
    have hfun : (fun s : ℂ ↦ ‖E s i j - Δ s i j‖ ^ 2) =
        fun s : ℂ ↦ (‖E s i j‖ ^ 2 - 2 * (star (Δ s i j) * E s i j).re) + ‖Δ s i j‖ ^ 2 := by
      ext s
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub]
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hfun]
    have hadd_int : ∫ s : ℂ, ((‖E s i j‖ ^ 2 - 2 * (star (Δ s i j) * E s i j).re) +
          ‖Δ s i j‖ ^ 2) ∂imagAxisMeasure =
        (∫ s : ℂ, (‖E s i j‖ ^ 2 - 2 * (star (Δ s i j) * E s i j).re) ∂imagAxisMeasure) +
          ∫ s : ℂ, ‖Δ s i j‖ ^ 2 ∂imagAxisMeasure :=
      integral_add (hE2.sub (hre.const_mul 2)) hΔ2
    have hsub_int : ∫ s : ℂ, (‖E s i j‖ ^ 2 - 2 * (star (Δ s i j) * E s i j).re) ∂imagAxisMeasure =
        (∫ s : ℂ, ‖E s i j‖ ^ 2 ∂imagAxisMeasure) -
          ∫ s : ℂ, 2 * (star (Δ s i j) * E s i j).re ∂imagAxisMeasure :=
      integral_sub hE2 (hre.const_mul 2)
    have hcomm : ∫ s : ℂ, (star (Δ s i j) * E s i j).re ∂imagAxisMeasure =
        (∫ s : ℂ, star (Δ s i j) * E s i j ∂imagAxisMeasure).re :=
      Complex.reCLM.integral_comp_comm hcross
    rw [hadd_int, hsub_int, integral_const_mul, hcomm]; ring
  rw [← Finset.sum_sub_distrib]
  trans ∑ i : p, ∑ j : m, (-2 * (∫ s : ℂ, star (Δ s i j) * E s i j ∂imagAxisMeasure).re +
      Complex.halfPlaneHardyNormSq (fun s ↦ Δ s i j))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hentry i j
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Complex.re_sum]

private lemma re_inner_eq_zero_of_linear_min [Fintype p] [Fintype m]
    {E Δ0 : ℂ → Matrix p m ℂ} (hE : IsInH2Right E) (hΔ0 : IsInH2Right Δ0)
    (hmin : ∀ t : ℝ, h2RightNormSq E ≤ h2RightNormSq (fun s ↦ E s - (t : ℂ) • Δ0 s)) :
    (∑ i : p, ∑ j : m, ∫ s : ℂ, star (Δ0 s i j) * E s i j ∂imagAxisMeasure).re = 0 := by
  refine eq_zero_of_quad_nonneg (b := ∑ i : p, ∑ j : m,
      Complex.halfPlaneHardyNormSq (fun s ↦ Δ0 s i j)) zero_lt_one fun t _ ↦ ?_
  have hle : 0 ≤ (2 * Real.pi)⁻¹ *
      (h2RightNormSq (fun s ↦ E s - (t : ℂ) • Δ0 s) - h2RightNormSq E) :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (sub_nonneg.mpr (hmin t))
  rw [h2_sub_expand hE (isInH2Right_smul (t : ℂ) hΔ0)] at hle
  have h1 : (∑ i : p, ∑ j : m,
      ∫ s : ℂ, star (((t : ℂ) • Δ0 s) i j) * E s i j ∂imagAxisMeasure).re =
      t * (∑ i : p, ∑ j : m, ∫ s : ℂ, star (Δ0 s i j) * E s i j ∂imagAxisMeasure).re := by
    have heq : ∑ i : p, ∑ j : m,
        ∫ s : ℂ, star (((t : ℂ) • Δ0 s) i j) * E s i j ∂imagAxisMeasure =
        (t : ℂ) * ∑ i : p, ∑ j : m, ∫ s : ℂ, star (Δ0 s i j) * E s i j ∂imagAxisMeasure := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      simp only [Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
        Complex.conj_ofReal]; ring
    rw [heq, Complex.re_ofReal_mul]
  have h2 : ∑ i : p, ∑ j : m, Complex.halfPlaneHardyNormSq (fun s ↦ ((t : ℂ) • Δ0 s) i j) =
      t ^ 2 * ∑ i : p, ∑ j : m, Complex.halfPlaneHardyNormSq (fun s ↦ Δ0 s i j) := by
    simp_rw [Matrix.smul_apply, Complex.halfPlaneHardyNormSq_smul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
  rw [h1, h2] at hle; linarith

private lemma isInHalfPlaneHardy_pole_remainder {lam lam' : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hlam' : lam' ∈ openLeftHalfPlane) :
    Complex.IsInHalfPlaneHardy (fun s : ℂ ↦ ((s - lam) ^ 2 * (s - lam'))⁻¹) := by
  have hre_l : lam.re < 0 := Complex.mem_openLeftHalfPlane_iff.mp hlam
  have hre_l' : lam'.re < 0 := Complex.mem_openLeftHalfPlane_iff.mp hlam'
  have ha : 0 < -lam.re := neg_pos.mpr hre_l
  have hb : 0 < -lam'.re := neg_pos.mpr hre_l'
  have hne1 : ∀ s ∈ closedRightHalfPlane, s - lam ≠ 0 := fun s hs h0 ↦ by
    have := congrArg Complex.re h0; simp only [Complex.sub_re, Complex.zero_re] at this
    linarith [Complex.mem_closedRightHalfPlane_iff.mp hs]
  have hne2 : ∀ s ∈ closedRightHalfPlane, s - lam' ≠ 0 := fun s hs h0 ↦ by
    have := congrArg Complex.re h0; simp only [Complex.sub_re, Complex.zero_re] at this
    linarith [Complex.mem_closedRightHalfPlane_iff.mp hs]
  have hne : ∀ s ∈ closedRightHalfPlane, (s - lam) ^ 2 * (s - lam') ≠ 0 := fun s hs ↦
    mul_ne_zero (pow_ne_zero 2 (hne1 s hs)) (hne2 s hs)
  refine Complex.isInHalfPlaneHardy_of_norm_le_div
    ((((continuousOn_id.sub continuousOn_const).pow 2).mul
      (continuousOn_id.sub continuousOn_const)).inv₀ hne)
    (fun s hs ↦ ((((differentiableAt_id.sub (differentiableAt_const lam)).pow 2).mul
      (differentiableAt_id.sub (differentiableAt_const lam'))).inv
      (hne s (openRightHalfPlane_subset_closedRightHalfPlane hs))).differentiableWithinAt)
    ⟨((-lam.re)⁻¹ * (-lam'.re)⁻¹) * ((1 + ‖lam‖) / (-lam.re) + 1), fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s.re := Complex.mem_closedRightHalfPlane_iff.mp hs
  have hre1 : -lam.re ≤ ‖s - lam‖ :=
    (show -lam.re ≤ (s - lam).re by simp only [Complex.sub_re]; linarith).trans
      (Complex.re_le_norm _)
  have hre2 : -lam'.re ≤ ‖s - lam'‖ :=
    (show -lam'.re ≤ (s - lam').re by simp only [Complex.sub_re]; linarith).trans
      (Complex.re_le_norm _)
  have hinv1 : ‖(s - lam)⁻¹‖ ≤ (-lam.re)⁻¹ := by rw [norm_inv]; exact inv_anti₀ ha hre1
  have hinv2 : ‖(s - lam')⁻¹‖ ≤ (-lam'.re)⁻¹ := by rw [norm_inv]; exact inv_anti₀ hb hre2
  have hinv1_dec : ‖(s - lam)⁻¹‖ ≤ ((1 + ‖lam‖) / (-lam.re) + 1) / (1 + ‖s‖) := by
    have htri : ‖s‖ ≤ ‖s - lam‖ + ‖lam‖ := by simpa [sub_add_cancel] using norm_add_le (s - lam) lam
    have hmul : 1 + ‖lam‖ ≤ (1 + ‖lam‖) / (-lam.re) * ‖s - lam‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith [norm_nonneg lam]
    rw [norm_inv, inv_eq_one_div]
    exact (div_le_div_iff₀ (ha.trans_le hre1) (by positivity)).mpr (by linarith)
  rw [show ‖((s - lam) ^ 2 * (s - lam'))⁻¹‖ = ‖(s - lam)⁻¹‖ * ‖(s - lam')⁻¹‖ * ‖(s - lam)⁻¹‖ by
    rw [mul_inv, norm_mul, norm_inv, norm_pow, sq, mul_inv, ← norm_inv]; ring]
  calc ‖(s - lam)⁻¹‖ * ‖(s - lam')⁻¹‖ * ‖(s - lam)⁻¹‖
      ≤ ((-lam.re)⁻¹ * (-lam'.re)⁻¹) * (((1 + ‖lam‖) / (-lam.re) + 1) / (1 + ‖s‖)) := by gcongr
    _ = ((-lam.re)⁻¹ * (-lam'.re)⁻¹ * ((1 + ‖lam‖) / (-lam.re) + 1)) / (1 + ‖s‖) := by ring

private lemma pole_perturbation_bound [Fintype p] [Fintype m] {E : ℂ → Matrix p m ℂ}
    (hE : IsInH2Right E) {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) (u : p → ℂ) (v : m → ℂ)
    (δ : ℂ) :
    ∃ ε > 0, ∃ C1 C2 : ℝ, ∀ t : ℝ, |t| < ε →
      (lam + (t : ℂ) * δ) ∈ openLeftHalfPlane ∧
        let Δ : ℂ → Matrix p m ℂ := fun s ↦
          ((s - (lam + (t : ℂ) * δ))⁻¹ - (s - lam)⁻¹) • Matrix.vecMulVec u v
        IsInH2Right Δ ∧
        -2 * (∑ i : p, ∑ j : m, ∫ s : ℂ, star (Δ s i j) * E s i j ∂imagAxisMeasure).re ≤
          -2 * t * (star δ * (-(star u ⬝ᵥ (deriv E (-star lam) *ᵥ star v)))).re + t ^ 2 * C1 ∧
        ∑ i : p, ∑ j : m, Complex.halfPlaneHardyNormSq (fun s ↦ Δ s i j) ≤ t ^ 2 * C2 := by
  have hre_l : lam.re < 0 := Complex.mem_openLeftHalfPlane_iff.mp hlam
  have ha : 0 < -lam.re := neg_pos.mpr hre_l
  set ε : ℝ := (-lam.re) / (2 * (‖δ‖ + 1))
  have hε : 0 < ε := div_pos ha (by positivity)
  have hinv_int : Integrable (fun s : ℂ ↦ ‖(s - lam)⁻¹‖ ^ 2) imagAxisMeasure :=
    (Complex.isInHalfPlaneHardy_inv_sub hlam).integrable_sq_imagAxisMeasure
  set I0 : ℝ := ∫ s : ℂ, ‖(s - lam)⁻¹‖ ^ 2 ∂imagAxisMeasure
  set M_uv : ℝ := ∑ i : p, ∑ j : m, ‖u i * v j‖ ^ 2
  set M_E : ℝ := ∑ i : p, ∑ j : m,
    (‖u i * v j‖ ^ 2 * I0 + Complex.halfPlaneHardyNormSq (fun s ↦ E s i j))
  set K1 : ℝ := ‖δ‖ ^ 2 * (-lam.re)⁻¹ * ((-lam.re) / 2)⁻¹
  set K2 : ℝ := ‖δ‖ ^ 2 * ((-lam.re) / 2)⁻¹ ^ 2
  refine ⟨ε, hε, K1 * M_E, K2 * M_uv * I0, fun t ht ↦ ?_⟩
  have hlam'_re : (lam + (t : ℂ) * δ).re < lam.re / 2 := by
    have hre : |((t : ℂ) * δ).re| ≤ |t| * ‖δ‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    have hbd : |t| * ‖δ‖ < (-lam.re) / 2 := calc
      |t| * ‖δ‖ ≤ |t| * (‖δ‖ + 1) := by gcongr; linarith
      _ < ε * (‖δ‖ + 1) := mul_lt_mul_of_pos_right ht (by positivity)
      _ = (-lam.re) / 2 := by dsimp [ε]; field_simp [(show ‖δ‖ + 1 ≠ 0 by positivity)]
    simp only [Complex.add_re]; linarith [(abs_le.mp hre).2, hbd]
  have hlam' : lam + (t : ℂ) * δ ∈ openLeftHalfPlane :=
    Complex.mem_openLeftHalfPlane_iff.mpr (by linarith)
  refine ⟨hlam', ?_⟩; dsimp only
  set Δ : ℂ → Matrix p m ℂ := fun s ↦
    ((s - (lam + (t : ℂ) * δ))⁻¹ - (s - lam)⁻¹) • Matrix.vecMulVec u v
  have hΔ : IsInH2Right Δ := isInH2Right_iff.mpr fun i j ↦ by
    rw [show (fun s ↦ Δ s i j) =
        fun s ↦ (u i * v j) • ((s - (lam + (t : ℂ) * δ))⁻¹ - (s - lam)⁻¹) by
          ext s; simp only [Δ, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]; ring]
    exact ((Complex.isInHalfPlaneHardy_inv_sub hlam').sub
      (Complex.isInHalfPlaneHardy_inv_sub hlam)).smul _
  let R : ℂ → Matrix p m ℂ := fun s ↦
    (δ ^ 2 * ((s - lam) ^ 2 * (s - (lam + (t : ℂ) * δ)))⁻¹) • Matrix.vecMulVec u v
  have hR_hardy : IsInH2Right R := isInH2Right_iff.mpr fun i j ↦ by
    rw [show (fun s ↦ R s i j) =
        fun s ↦ (δ ^ 2 * (u i * v j)) • ((s - lam) ^ 2 * (s - (lam + (t : ℂ) * δ)))⁻¹ by
          ext s; simp only [R, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]; ring]
    exact (isInHalfPlaneHardy_pole_remainder hlam hlam').smul _
  have hinv_ae : ∀ᵐ s ∂imagAxisMeasure,
      ‖(s - lam)⁻¹‖ ≤ (-lam.re)⁻¹ ∧ ‖(s - (lam + (t : ℂ) * δ))⁻¹‖ ≤ ((-lam.re) / 2)⁻¹ ∧
        s - lam ≠ 0 ∧ s - (lam + (t : ℂ) * δ) ≠ 0 := by
    filter_upwards [Complex.ae_mem_imagAxisSet] with s hs
    have hsre : s.re = 0 := Complex.mem_imagAxisSet_iff.mp hs
    have h1 : -lam.re ≤ ‖s - lam‖ :=
      (show -lam.re ≤ (s - lam).re by simp only [Complex.sub_re, hsre]; linarith).trans
        (Complex.re_le_norm _)
    have h2 : (-lam.re) / 2 ≤ ‖s - (lam + (t : ℂ) * δ)‖ :=
      (show (-lam.re) / 2 ≤ (s - (lam + (t : ℂ) * δ)).re by
        simp only [Complex.sub_re, hsre]; linarith [hlam'_re]).trans (Complex.re_le_norm _)
    refine ⟨by rw [norm_inv]; exact inv_anti₀ ha h1,
      by rw [norm_inv]; exact inv_anti₀ (half_pos ha) h2,
      norm_pos_iff.mp (ha.trans_le h1), norm_pos_iff.mp ((half_pos ha).trans_le h2)⟩
  have hcross_eq :
      ∑ i : p, ∑ j : m, ∫ s : ℂ, star (Δ s i j) * E s i j ∂imagAxisMeasure =
        (t : ℂ) * (star δ * (-(star u ⬝ᵥ (deriv E (-star lam) *ᵥ star v)))) +
          ((t ^ 2 : ℝ) : ℂ) *
            ∑ i : p, ∑ j : m, ∫ s : ℂ, star (R s i j) * E s i j ∂imagAxisMeasure := by
    have hentry : ∀ (i : p) (j : m),
        ∫ s : ℂ, star (Δ s i j) * E s i j ∂imagAxisMeasure =
          (t : ℂ) * star δ * (∫ s : ℂ, star ((((s - lam) ^ 2)⁻¹ • Matrix.vecMulVec u v) i j) *
              E s i j ∂imagAxisMeasure) +
          ((t ^ 2 : ℝ) : ℂ) * (∫ s : ℂ, star (R s i j) * E s i j ∂imagAxisMeasure) := fun i j ↦ by
      have hint1 : Integrable (fun s : ℂ ↦ ((t : ℂ) * star δ) *
          (star ((((s - lam) ^ 2)⁻¹ • Matrix.vecMulVec u v) i j) * E s i j)) imagAxisMeasure := by
        rw [show (fun s : ℂ ↦ ((t : ℂ) * star δ) *
            (star ((((s - lam) ^ 2)⁻¹ • Matrix.vecMulVec u v) i j) * E s i j)) =
            fun s : ℂ ↦ ((t : ℂ) * star δ * star (u i) * star (v j)) *
              (((star (s - lam)) ^ 2)⁻¹ • E s i j) by
              ext s; simp [Matrix.vecMulVec_apply, star_mul', star_inv₀, star_pow]; ring]
        exact (Complex.integrable_inv_star_sub_sq_smul_imagAxisMeasure
          (isInH2Right_entry hE i j) hlam).const_mul _
      have hae : (fun s : ℂ ↦ star (Δ s i j) * E s i j) =ᵐ[imagAxisMeasure]
          fun s : ℂ ↦ ((t : ℂ) * star δ) * (star ((((s - lam) ^ 2)⁻¹ • Matrix.vecMulVec u v) i j) *
            E s i j) + ((t ^ 2 : ℝ) : ℂ) * (star (R s i j) * E s i j) := by
        filter_upwards [hinv_ae] with s ⟨_, _, h1, h2⟩
        have hsp : (s - (lam + (t : ℂ) * δ))⁻¹ - (s - lam)⁻¹ =
            (t : ℂ) * δ * ((s - lam) ^ 2)⁻¹ +
              ((t ^ 2 : ℝ) : ℂ) * (δ ^ 2 * ((s - lam) ^ 2 * (s - (lam + (t : ℂ) * δ)))⁻¹) := by
          push_cast; field_simp [h1, h2]; ring
        simp only [Δ, R, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hsp, star_add,
          star_mul', Complex.star_def, Complex.conj_ofReal]; ring
      rw [integral_congr_ae hae, integral_add hint1
        ((integrable_star_mul_imagAxis (isInH2Right_entry hR_hardy i j)
          (isInH2Right_entry hE i j)).const_mul _),
        integral_const_mul, integral_const_mul]
    simp_rw [hentry, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    rw [cauchy_frob_inner_pole_deriv hE hlam u v]
  have hR_sum : -2 * (∑ i : p, ∑ j : m,
      ∫ s : ℂ, star (R s i j) * E s i j ∂imagAxisMeasure).re ≤ K1 * M_E := by
    have hR_bound : ∀ (i : p) (j : m),
        |(∫ s : ℂ, star (R s i j) * E s i j ∂imagAxisMeasure).re| ≤
          (K1 / 2) * (‖u i * v j‖ ^ 2 * I0 + Complex.halfPlaneHardyNormSq (fun s ↦ E s i j)) := by
      intro i j
      have hdom : Integrable (fun s : ℂ ↦ (K1 / 2) *
          (‖u i * v j‖ ^ 2 * ‖(s - lam)⁻¹‖ ^ 2 + ‖E s i j‖ ^ 2)) imagAxisMeasure :=
        ((hinv_int.const_mul (‖u i * v j‖ ^ 2)).add
          (isInH2Right_entry hE i j).integrable_sq_imagAxisMeasure).const_mul (K1 / 2)
      have hle_int : ∫ s : ℂ, ‖star (R s i j) * E s i j‖ ∂imagAxisMeasure ≤
          ∫ s : ℂ, (K1 / 2) * (‖u i * v j‖ ^ 2 * ‖(s - lam)⁻¹‖ ^ 2 + ‖E s i j‖ ^ 2)
            ∂imagAxisMeasure := by
        refine integral_mono_ae (integrable_star_mul_imagAxis (isInH2Right_entry hR_hardy i j)
          (isInH2Right_entry hE i j)).norm hdom ?_
        filter_upwards [hinv_ae] with s ⟨hinv1, hinv2, _, _⟩
        have hRnorm : ‖R s i j‖ ≤ K1 * (‖u i * v j‖ * ‖(s - lam)⁻¹‖) := by
          rw [show ‖R s i j‖ = ‖δ‖ ^ 2 * ‖(s - lam)⁻¹‖ * ‖(s - (lam + (t : ℂ) * δ))⁻¹‖ *
              (‖u i * v j‖ * ‖(s - lam)⁻¹‖) by
            simp only [R, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_inv,
              norm_mul, sq]; ring]
          exact mul_le_mul_of_nonneg_right (by dsimp [K1]; gcongr) (by positivity)
        rw [norm_mul, norm_star]
        have hK1 : 0 ≤ K1 := by dsimp [K1]; positivity
        have ham : (‖u i * v j‖ * ‖(s - lam)⁻¹‖) * ‖E s i j‖ ≤
            (1 / 2 : ℝ) * (‖u i * v j‖ ^ 2 * ‖(s - lam)⁻¹‖ ^ 2 + ‖E s i j‖ ^ 2) := by
          nlinarith [sq_nonneg (‖u i * v j‖ * ‖(s - lam)⁻¹‖ - ‖E s i j‖)]
        calc ‖R s i j‖ * ‖E s i j‖ ≤ (K1 * (‖u i * v j‖ * ‖(s - lam)⁻¹‖)) * ‖E s i j‖ := by gcongr
          _ = K1 * ((‖u i * v j‖ * ‖(s - lam)⁻¹‖) * ‖E s i j‖) := by ring
          _ ≤ K1 * ((1 / 2 : ℝ) * (‖u i * v j‖ ^ 2 * ‖(s - lam)⁻¹‖ ^ 2 + ‖E s i j‖ ^ 2)) := by
                gcongr
          _ = (K1 / 2) * (‖u i * v j‖ ^ 2 * ‖(s - lam)⁻¹‖ ^ 2 + ‖E s i j‖ ^ 2) := by ring
      have heval : ∫ s : ℂ, (K1 / 2) * (‖u i * v j‖ ^ 2 * ‖(s - lam)⁻¹‖ ^ 2 + ‖E s i j‖ ^ 2)
            ∂imagAxisMeasure =
          (K1 / 2) * (‖u i * v j‖ ^ 2 * I0 + Complex.halfPlaneHardyNormSq (fun s ↦ E s i j)) := by
        rw [integral_const_mul, integral_add (hinv_int.const_mul _)
          (isInH2Right_entry hE i j).integrable_sq_imagAxisMeasure, integral_const_mul,
          Complex.halfPlaneHardyNormSq_def]
      exact ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)).trans
        (hle_int.trans_eq heval)
    rw [Complex.re_sum]
    have h1 : |∑ i : p, (∑ j : m, ∫ s : ℂ, star (R s i j) * E s i j ∂imagAxisMeasure).re| ≤
        (K1 / 2) * M_E := calc
      _ ≤ ∑ i : p, |(∑ j : m, ∫ s : ℂ, star (R s i j) * E s i j ∂imagAxisMeasure).re| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : p, ∑ j : m, |(∫ s : ℂ, star (R s i j) * E s i j ∂imagAxisMeasure).re| :=
            Finset.sum_le_sum fun i _ ↦ by rw [Complex.re_sum]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : p, ∑ j : m,
            (K1 / 2) * (‖u i * v j‖ ^ 2 * I0 + Complex.halfPlaneHardyNormSq (fun s ↦ E s i j)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hR_bound i j
      _ = (K1 / 2) * M_E := by simp_rw [← Finset.mul_sum, M_E]
    linarith [(abs_le.mp h1).1]
  have hΔ_bound : ∑ i : p, ∑ j : m, Complex.halfPlaneHardyNormSq (fun s ↦ Δ s i j) ≤
      t ^ 2 * (K2 * M_uv * I0) := by
    have hentry_sq : ∀ (i : p) (j : m), Complex.halfPlaneHardyNormSq (fun s ↦ Δ s i j) ≤
        t ^ 2 * (K2 * ‖u i * v j‖ ^ 2 * I0) := fun i j ↦ by
      rw [Complex.halfPlaneHardyNormSq_def]
      refine (integral_mono_ae (isInH2Right_entry hΔ i j).integrable_sq_imagAxisMeasure
        (hinv_int.const_mul (t ^ 2 * (K2 * ‖u i * v j‖ ^ 2))) ?_).trans_eq
        (by rw [integral_const_mul]; dsimp only [I0]; ring)
      filter_upwards [hinv_ae] with s ⟨_, hinv2, h1, h2⟩
      have hdiff_eq : (s - (lam + (t : ℂ) * δ))⁻¹ - (s - lam)⁻¹ =
          (t : ℂ) * δ * (s - (lam + (t : ℂ) * δ))⁻¹ * (s - lam)⁻¹ := by field_simp [h1, h2]; ring
      rw [show ‖Δ s i j‖ ^ 2 = t ^ 2 * ((‖δ‖ ^ 2 * ‖(s - (lam + (t : ℂ) * δ))⁻¹‖ ^ 2) *
          ‖u i * v j‖ ^ 2) * ‖(s - lam)⁻¹‖ ^ 2 by
        simp only [Δ, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hdiff_eq,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring]
      have hle_K2 : ‖δ‖ ^ 2 * ‖(s - (lam + (t : ℂ) * δ))⁻¹‖ ^ 2 ≤ K2 := by dsimp [K2]; gcongr
      gcongr
    calc _ ≤ ∑ i : p, ∑ j : m, t ^ 2 * (K2 * ‖u i * v j‖ ^ 2 * I0) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_sq i j
      _ = t ^ 2 * (K2 * M_uv * I0) := by
          dsimp only [M_uv]
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine ⟨hΔ, ?_, hΔ_bound⟩
  rw [hcross_eq, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  nlinarith [sq_nonneg t, hR_sum]

private lemma poleResidueTransfer_update_sub_single [Fintype idx]
    (lam lam' : idx → ℂ) (l l' : idx → p → ℂ) (r r' : idx → m → ℂ) (k : idx)
    (hother : ∀ a, a ≠ k → lam' a = lam a ∧ l' a = l a ∧ r' a = r a) (s : ℂ) :
    poleResidueTransfer lam' l' r' s - poleResidueTransfer lam l r s =
      (s - lam' k)⁻¹ • Matrix.vecMulVec (l' k) (r' k) -
        (s - lam k)⁻¹ • Matrix.vecMulVec (l k) (r k) := by
  simp only [poleResidueTransfer_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single k (fun a _ ha ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
  obtain ⟨h1, h2, h3⟩ := hother a ha; rw [h1, h2, h3, sub_self]

private lemma poleResidueTransfer_update_sub_pair [Fintype idx]
    (lam lam' : idx → ℂ) (l l' : idx → p → ℂ) (r r' : idx → m → ℂ) {k k' : idx} (hne : k ≠ k')
    (hother : ∀ a, a ≠ k → a ≠ k' → lam' a = lam a ∧ l' a = l a ∧ r' a = r a) (s : ℂ) :
    poleResidueTransfer lam' l' r' s - poleResidueTransfer lam l r s =
      ((s - lam' k)⁻¹ • Matrix.vecMulVec (l' k) (r' k) -
        (s - lam k)⁻¹ • Matrix.vecMulVec (l k) (r k)) +
      ((s - lam' k')⁻¹ • Matrix.vecMulVec (l' k') (r' k') -
        (s - lam k')⁻¹ • Matrix.vecMulVec (l k') (r k')) := by
  classical
  simp only [poleResidueTransfer_def, ← Finset.sum_sub_distrib]
  have hsub : ∑ a : idx, ((s - lam' a)⁻¹ • Matrix.vecMulVec (l' a) (r' a) -
        (s - lam a)⁻¹ • Matrix.vecMulVec (l a) (r a)) =
      ∑ a ∈ ({k, k'} : Finset idx), ((s - lam' a)⁻¹ • Matrix.vecMulVec (l' a) (r' a) -
        (s - lam a)⁻¹ • Matrix.vecMulVec (l a) (r a)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨h1, h2, h3⟩ := hother a ha.1 ha.2; rw [h1, h2, h3, sub_self]
  rw [hsub, Finset.sum_pair hne]

private lemma deriv_sub_at_rhp [Finite p] [Finite m] {G Gtilde : ℂ → Matrix p m ℂ}
    (hG : IsInH2Right G) (hGt : IsInH2Right Gtilde) {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) :
    deriv (fun s ↦ G s - Gtilde s) s₀ = deriv G s₀ - deriv Gtilde s₀ := by
  have hG_d : ∀ i j, DifferentiableAt ℂ (fun z ↦ G z i j) s₀ := fun i j ↦
    (isInH2Right_entry hG i j).differentiableOn.differentiableAt
      (isOpen_openRightHalfPlane.mem_nhds hs₀)
  have hGt_d : ∀ i j, DifferentiableAt ℂ (fun z ↦ Gtilde z i j) s₀ := fun i j ↦
    (isInH2Right_entry hGt i j).differentiableOn.differentiableAt
      (isOpen_openRightHalfPlane.mem_nhds hs₀)
  ext i j
  rw [deriv_matrix_apply (F := fun s ↦ G s - Gtilde s) (fun a b ↦ (hG_d a b).sub (hGt_d a b)),
    Matrix.sub_apply, deriv_matrix_apply hG_d, deriv_matrix_apply hGt_d]
  exact ((hG_d i j).hasDerivAt.sub (hGt_d i j).hasDerivAt).deriv

/-- Complex MIMO `H₂`-optimality conditions for a pole-residue approximation
`G̃(s) = ∑ k, (s - lam k)⁻¹ • l_k r_kᵀ` minimizing `h2RightNormSq (G - G̃)` over pole-residue
approximations with poles in `openLeftHalfPlane`. -/
theorem thm_H2optimal_poleResidue_complex [Fintype p] [Fintype m] [Fintype idx]
    {G : ℂ → Matrix p m ℂ} (hG : IsInH2Right G)
    {lam : idx → ℂ} (hlam : ∀ k, lam k ∈ openLeftHalfPlane)
    (l : idx → p → ℂ) (r : idx → m → ℂ)
    (hmin : ∀ (lam' : idx → ℂ) (l' : idx → p → ℂ) (r' : idx → m → ℂ),
      (∀ k, lam' k ∈ openLeftHalfPlane) →
      h2RightNormSq (fun s ↦ G s - poleResidueTransfer lam l r s) ≤
        h2RightNormSq (fun s ↦ G s - poleResidueTransfer lam' l' r' s))
    (k : idx) :
    let Gtilde := poleResidueTransfer lam l r
    G (-star (lam k)) *ᵥ star (r k) = Gtilde (-star (lam k)) *ᵥ star (r k) ∧
      star (l k) ᵥ* G (-star (lam k)) = star (l k) ᵥ* Gtilde (-star (lam k)) ∧
      star (l k) ⬝ᵥ (deriv G (-star (lam k)) *ᵥ star (r k)) =
        star (l k) ⬝ᵥ (deriv Gtilde (-star (lam k)) *ᵥ star (r k)) := by
  classical
  dsimp only
  set Gtilde := poleResidueTransfer lam l r
  set E : ℂ → Matrix p m ℂ := fun s ↦ G s - Gtilde s
  have hGt : IsInH2Right Gtilde := isInH2Right_poleResidueTransfer hlam l r
  have hE : IsInH2Right E := isInH2Right_sub hG hGt
  have hright : E (-star (lam k)) *ᵥ star (r k) = 0 := by
    refine eq_zero_of_forall_star_dotProduct_re_eq_zero fun u ↦ ?_
    rw [← cauchy_frob_inner_pole hE (hlam k) u (r k)]
    refine re_inner_eq_zero_of_linear_min hE (isInH2Right_rankOne (hlam k) u (r k)) fun t ↦ ?_
    let l' := Function.update l k (l k + (t : ℂ) • u)
    have hdiff : (fun s ↦ G s - poleResidueTransfer lam l' r s) =
        fun s ↦ E s - (t : ℂ) • ((s - lam k)⁻¹ • Matrix.vecMulVec u (r k)) := by
      ext s i j
      have hu := congrFun (congrFun (poleResidueTransfer_update_sub_single lam lam l l' r r k
        (fun a ha ↦ ⟨rfl, by simp [l', ha], rfl⟩) s) i) j
      simp only [E, Gtilde, l', Function.update_self, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu ⊢
      linear_combination -hu
    rw [← hdiff]; exact hmin lam l' r hlam
  have hleft : star (l k) ᵥ* E (-star (lam k)) = 0 := by
    refine eq_zero_of_forall_star_dotProduct_re_eq_zero fun v ↦ ?_
    have hvec : star v ⬝ᵥ (star (l k) ᵥ* E (-star (lam k))) =
        star (l k) ⬝ᵥ (E (-star (lam k)) *ᵥ star v) := by
      rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    rw [hvec, ← cauchy_frob_inner_pole hE (hlam k) (l k) v]
    refine re_inner_eq_zero_of_linear_min hE (isInH2Right_rankOne (hlam k) (l k) v) fun t ↦ ?_
    let r' := Function.update r k (r k + (t : ℂ) • v)
    have hdiff : (fun s ↦ G s - poleResidueTransfer lam l r' s) =
        fun s ↦ E s - (t : ℂ) • ((s - lam k)⁻¹ • Matrix.vecMulVec (l k) v) := by
      ext s i j
      have hu := congrFun (congrFun (poleResidueTransfer_update_sub_single lam lam l l r r' k
        (fun a ha ↦ ⟨rfl, rfl, by simp [r', ha]⟩) s) i) j
      simp only [E, Gtilde, r', Function.update_self, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu ⊢
      linear_combination -hu
    rw [← hdiff]; exact hmin lam l r' hlam
  have hderiv_zero : star (l k) ⬝ᵥ (deriv E (-star (lam k)) *ᵥ star (r k)) = 0 := by
    refine eq_zero_of_forall_star_mul_re_eq_zero fun δ ↦ ?_
    obtain ⟨ε, hε, C1, C2, hbound⟩ := pole_perturbation_bound hE (hlam k) (l k) (r k) δ
    refine eq_zero_of_quad_nonneg (b := C1 + C2) hε fun t ht ↦ ?_
    obtain ⟨hlam'_k, hΔ, hle1, hle2⟩ := hbound t ht
    let lam' := Function.update lam k (lam k + (t : ℂ) * δ)
    have hlam' : ∀ a, lam' a ∈ openLeftHalfPlane := fun a ↦ by
      by_cases ha : a = k
      · subst ha; simpa [lam'] using hlam'_k
      · simpa [lam', ha] using hlam a
    have hdiff : (fun s ↦ G s - poleResidueTransfer lam' l r s) =
        fun s ↦ E s - ((s - (lam k + (t : ℂ) * δ))⁻¹ - (s - lam k)⁻¹) •
          Matrix.vecMulVec (l k) (r k) := by
      ext s i j
      have hu := congrFun (congrFun (poleResidueTransfer_update_sub_single lam lam' l l r r k
        (fun a ha ↦ ⟨by simp [lam', ha], rfl, rfl⟩) s) i) j
      simp only [E, Gtilde, lam', Function.update_self, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul] at hu ⊢
      linear_combination -hu
    have hnn : 0 ≤ (2 * Real.pi)⁻¹ *
        (h2RightNormSq (fun s ↦ G s - poleResidueTransfer lam' l r s) - h2RightNormSq E) :=
      mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (sub_nonneg.mpr (hmin lam' l r hlam'))
    rw [hdiff, h2_sub_expand hE hΔ] at hnn; nlinarith [hle1, hle2]
  have hs₀ : -star (lam k) ∈ openRightHalfPlane :=
    Complex.neg_star_mem_openRightHalfPlane_iff.mpr (hlam k)
  refine ⟨by simpa [E, Matrix.sub_mulVec, sub_eq_zero] using hright,
    by simpa [E, Matrix.vecMul_sub, sub_eq_zero] using hleft, ?_⟩
  rw [deriv_sub_at_rhp hG hGt hs₀, Matrix.sub_mulVec, dotProduct_sub, sub_eq_zero] at hderiv_zero
  exact hderiv_zero

private lemma isConjugateClosed_update_fixed {α : Type*} [DecidableEq idx] [InvolutiveStar α]
    {σ : idx ≃ idx} (hσ : ∀ a, σ (σ a) = a) {f : idx → α} (hf : ∀ a, f (σ a) = star (f a))
    {k : idx} (hfix : σ k = k) {v : α} (hv : star v = v) (a : idx) :
    Function.update f k v (σ a) = star (Function.update f k v a) := by
  by_cases ha : a = k
  · subst ha; simp [hfix, hv]
  · have hσa : σ a ≠ k := fun h ↦ ha (by rw [← hσ a, h, hfix])
    simp [ha, hσa, hf a]

private lemma isConjugateClosed_update_pair {α : Type*} [DecidableEq idx] [InvolutiveStar α]
    {σ : idx ≃ idx} (hσ : ∀ a, σ (σ a) = a) {f : idx → α} (hf : ∀ a, f (σ a) = star (f a))
    {k : idx} (hne : σ k ≠ k) (v : α) (a : idx) :
    Function.update (Function.update f k v) (σ k) (star v) (σ a) =
      star (Function.update (Function.update f k v) (σ k) (star v) a) := by
  by_cases ha : a = k
  · subst ha; simp [Function.update_self, Function.update_of_ne (Ne.symm hne)]
  · by_cases hσa : a = σ k
    · subst hσa; simp [hσ k, Function.update_self, Function.update_of_ne (Ne.symm hne)]
    · have h1 : σ a ≠ σ k := fun h ↦ ha (σ.injective h)
      have h2 : σ a ≠ k := fun h ↦ hσa (by rw [← hσ a, h])
      simp [ha, hσa, h1, h2, hf a]

/-- Real-symmetric MIMO `H₂`-optimality conditions: for a real-symmetric `G ∈ H₂(ℂ_+)` and a
conjugate-closed pole-residue approximation `G̃` minimizing `h2RightNormSq (G - G̃)` among
conjugate-closed pole-residue approximations with poles in `openLeftHalfPlane`, the tangential
value and Hermite derivative conditions hold at every mirror point `-lam k`. -/
theorem thm_H2optimal_poleResidue_real [Fintype p] [Fintype m] [Fintype idx]
    {G : ℂ → Matrix p m ℂ} (hG : IsInH2Right G) (hGsym : IsRealSymmOnRHP G)
    {σ : idx ≃ idx} {lam : idx → ℂ} (hlam : ∀ k, lam k ∈ openLeftHalfPlane)
    (l : idx → p → ℂ) (r : idx → m → ℂ) (hcc : IsConjugateClosed σ lam l r)
    (hmin : ∀ (lam' : idx → ℂ) (l' : idx → p → ℂ) (r' : idx → m → ℂ),
      (∀ k, lam' k ∈ openLeftHalfPlane) → IsConjugateClosed σ lam' l' r' →
      h2RightNormSq (fun s ↦ G s - poleResidueTransfer lam l r s) ≤
        h2RightNormSq (fun s ↦ G s - poleResidueTransfer lam' l' r' s))
    (k : idx) :
    let Gtilde := poleResidueTransfer lam l r
    G (-lam k) *ᵥ r k = Gtilde (-lam k) *ᵥ r k ∧
      l k ᵥ* G (-lam k) = l k ᵥ* Gtilde (-lam k) ∧
      l k ⬝ᵥ (deriv G (-lam k) *ᵥ r k) = l k ⬝ᵥ (deriv Gtilde (-lam k) *ᵥ r k) := by
  classical
  dsimp only
  set Gtilde := poleResidueTransfer lam l r
  set E : ℂ → Matrix p m ℂ := fun s ↦ G s - Gtilde s
  have hGt : IsInH2Right Gtilde := isInH2Right_poleResidueTransfer hlam l r
  have hE : IsInH2Right E := isInH2Right_sub hG hGt
  have hGtsym : IsRealSymmOnRHP Gtilde := isRealSymmOnRHP_poleResidueTransfer hcc
  have hEsym : IsRealSymmOnRHP E := fun s hs ↦ by
    ext i j
    have h1 := congrFun (congrFun (hGsym s hs) i) j
    have h2 := congrFun (congrFun (hGtsym s hs) i) j
    simp only [E, Matrix.map_apply, Matrix.sub_apply, star_sub] at h1 h2 ⊢
    rw [h1, h2]
  have hs₀ : -star (lam k) ∈ openRightHalfPlane :=
    Complex.neg_star_mem_openRightHalfPlane_iff.mpr (hlam k)
  have hs₁ : -lam k ∈ openRightHalfPlane := by
    have h := hlam (σ k); rw [hcc.2.1 k] at h
    simpa [Complex.neg_star_mem_openRightHalfPlane_iff] using h
  have hE_star_eq : (E (-star (lam k))).map star = E (-lam k) := by
    simpa [star_neg] using hEsym (-star (lam k)) hs₀
  have hderivE_star_eq : (deriv E (-star (lam k))).map star = deriv E (-lam k) := by
    have hd₀ : ∀ i j, DifferentiableAt ℂ (fun z ↦ E z i j) (-star (lam k)) := fun i j ↦
      (isInH2Right_entry hE i j).differentiableOn.differentiableAt
        (isOpen_openRightHalfPlane.mem_nhds hs₀)
    have hd₁ : ∀ i j, DifferentiableAt ℂ (fun z ↦ E z i j) (-lam k) := fun i j ↦
      (isInH2Right_entry hE i j).differentiableOn.differentiableAt
        (isOpen_openRightHalfPlane.mem_nhds hs₁)
    ext i j; rw [Matrix.map_apply, deriv_matrix_apply hd₀, deriv_matrix_apply hd₁]
    simpa [star_neg] using star_deriv_of_realSymm hs₀ (isInH2Right_entry hE i j).differentiableOn
      fun z hz ↦ congrFun (congrFun (hEsym z hz) i) j
  have hpair_lin : ∀ (u : p → ℂ) (v : m → ℂ),
      (∀ t : ℝ, h2RightNormSq E ≤ h2RightNormSq (fun s ↦ E s - (t : ℂ) •
        (if σ k = k then (s - lam k)⁻¹ • Matrix.vecMulVec u v
        else (s - lam k)⁻¹ • Matrix.vecMulVec u v +
          (s - lam (σ k))⁻¹ • Matrix.vecMulVec (star u) (star v)))) →
      (star u ⬝ᵥ (E (-star (lam k)) *ᵥ star v)).re = 0 := fun u v hle ↦ by
    let Δk : ℂ → Matrix p m ℂ := fun s ↦ (s - lam k)⁻¹ • Matrix.vecMulVec u v
    let Δsk : ℂ → Matrix p m ℂ := fun s ↦ (s - lam (σ k))⁻¹ • Matrix.vecMulVec (star u) (star v)
    have hΔk : IsInH2Right Δk := isInH2Right_rankOne (hlam k) u v
    have hΔsk : IsInH2Right Δsk := isInH2Right_rankOne (hlam (σ k)) (star u) (star v)
    by_cases hfix : σ k = k
    · have h0 := re_inner_eq_zero_of_linear_min hE hΔk (by simpa [Δk, hfix] using hle)
      rwa [cauchy_frob_inner_pole hE (hlam k) u v] at h0
    · have h0 := re_inner_eq_zero_of_linear_min hE (isInH2Right_add hΔk hΔsk)
        (by simpa [Δk, Δsk, hfix] using hle)
      have hconj : star (star u) ⬝ᵥ (E (-star (lam (σ k))) *ᵥ star (star v)) =
          star (star u ⬝ᵥ (E (-star (lam k)) *ᵥ star v)) := by
        rw [star_star, star_star, hcc.2.1 k, star_star, ← hE_star_eq]
        simp [dotProduct, Matrix.mulVec, star_sum, star_mul']
      have hsum : ∑ i : p, ∑ j : m,
          ∫ s : ℂ, star ((Δk s + Δsk s) i j) * E s i j ∂imagAxisMeasure =
          (star u ⬝ᵥ (E (-star (lam k)) *ᵥ star v)) +
            star (star u ⬝ᵥ (E (-star (lam k)) *ᵥ star v)) := by
        rw [← hconj, ← cauchy_frob_inner_pole hE (hlam k) u v,
          ← cauchy_frob_inner_pole hE (hlam (σ k)) (star u) (star v), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_add (integrable_star_mul_imagAxis (isInH2Right_entry hΔk i j)
              (isInH2Right_entry hE i j))
            (integrable_star_mul_imagAxis (isInH2Right_entry hΔsk i j) (isInH2Right_entry hE i j))]
        exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [star_add, add_mul])
      have h0' : ((star u ⬝ᵥ (E (-star (lam k)) *ᵥ star v)) +
          star (star u ⬝ᵥ (E (-star (lam k)) *ᵥ star v))).re = 0 := by
        rw [← hsum]; exact h0
      have hre_star : (star (star u ⬝ᵥ (E (-star (lam k)) *ᵥ star v))).re =
          (star u ⬝ᵥ (E (-star (lam k)) *ᵥ star v)).re := Complex.conj_re _
      rw [Complex.add_re, hre_star] at h0'; linarith
  have hright_star : E (-star (lam k)) *ᵥ star (r k) = 0 := by
    by_cases hfix : σ k = k
    · have hlam_r : star (lam k) = lam k := by rw [← hcc.2.1 k, hfix]
      have hl_r : star (l k) = l k := by rw [← hcc.2.2.1 k, hfix]
      have hr_r : star (r k) = r k := by rw [← hcc.2.2.2 k, hfix]
      ext i
      have hre0 : ((E (-star (lam k)) *ᵥ star (r k)) i).re = 0 := by
        have hu := hpair_lin (Pi.single i 1) (r k) fun t ↦ by
          let l' := Function.update l k (l k + (t : ℂ) • Pi.single i 1)
          have hcc' : IsConjugateClosed σ lam l' r :=
            ⟨hcc.1, hcc.2.1, isConjugateClosed_update_fixed hcc.1 hcc.2.2.1 hfix (by
              ext x; simp only [Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add,
                star_mul', Complex.star_def, Complex.conj_ofReal]
              rw [show (starRingEnd ℂ) (l k x) = l k x from congrFun hl_r x]
              by_cases hx : x = i <;> simp [hx]), hcc.2.2.2⟩
          have hdiff : (fun s ↦ G s - poleResidueTransfer lam l' r s) =
              fun s ↦ E s - (t : ℂ) • ((s - lam k)⁻¹ • Matrix.vecMulVec (Pi.single i 1) (r k)) := by
            ext s a b
            have hd := congrFun (congrFun (poleResidueTransfer_update_sub_single lam lam l l' r r k
              (fun c hc ↦ ⟨rfl, by simp [l', hc], rfl⟩) s) a) b
            simp only [E, Gtilde, l', Function.update_self, Matrix.sub_apply, Matrix.smul_apply,
              Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd ⊢
            linear_combination -hd
          simp only [hfix, ↓reduceIte]; rw [← hdiff]; exact hmin lam l' r hlam hcc'
        have hsing : star (Pi.single i (1 : ℂ)) ⬝ᵥ (E (-star (lam k)) *ᵥ star (r k)) =
            (E (-star (lam k)) *ᵥ star (r k)) i := by
          rw [dotProduct, Finset.sum_eq_single i]
          · simp
          · intro a _ ha; simp [Pi.single_eq_of_ne ha]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rwa [hsing] at hu
      have hreal : star ((E (-star (lam k)) *ᵥ star (r k)) i) =
          (E (-star (lam k)) *ᵥ star (r k)) i := by
        rw [hlam_r, hr_r]; simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have he := congrFun (congrFun hE_star_eq i) j; rw [hlam_r] at he
        have he' : star (E (-lam k) i j) = E (-lam k) i j := he
        have hrj : star (r k j) = r k j := congrFun hr_r j
        rw [he', hrj]
      exact Complex.ext hre0 (Complex.conj_eq_iff_im.mp hreal)
    · refine eq_zero_of_forall_star_dotProduct_re_eq_zero fun u ↦ hpair_lin u (r k) fun t ↦ ?_
      let l' := Function.update (Function.update l k (l k + (t : ℂ) • u)) (σ k)
        (star (l k + (t : ℂ) • u))
      have hcc' : IsConjugateClosed σ lam l' r :=
        ⟨hcc.1, hcc.2.1, isConjugateClosed_update_pair hcc.1 hcc.2.2.1 hfix _, hcc.2.2.2⟩
      have hdiff : (fun s ↦ G s - poleResidueTransfer lam l' r s) =
          fun s ↦ E s - (t : ℂ) • ((s - lam k)⁻¹ • Matrix.vecMulVec u (r k) +
            (s - lam (σ k))⁻¹ • Matrix.vecMulVec (star u) (star (r k))) := by
        ext s a b
        have hd := congrFun (congrFun (poleResidueTransfer_update_sub_pair lam lam l l' r r
          (Ne.symm hfix) (fun c hc1 hc2 ↦ ⟨rfl, by simp [l', hc1, hc2], rfl⟩) s) a) b
        simp only [E, Gtilde, l', Function.update_self, Function.update_of_ne (Ne.symm hfix),
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul',
          Complex.star_def, Complex.conj_ofReal] at hd ⊢
        rw [show l (σ k) a = star (l k a) from congrFun (hcc.2.2.1 k) a,
          show r (σ k) b = star (r k b) from congrFun (hcc.2.2.2 k) b] at hd
        simp only [Complex.star_def] at hd ⊢
        linear_combination -hd
      simp only [hfix, ↓reduceIte]; rw [← hdiff]; exact hmin lam l' r hlam hcc'
  have hleft_star : star (l k) ᵥ* E (-star (lam k)) = 0 := by
    by_cases hfix : σ k = k
    · have hlam_r : star (lam k) = lam k := by rw [← hcc.2.1 k, hfix]
      have hl_r : star (l k) = l k := by rw [← hcc.2.2.1 k, hfix]
      have hr_r : star (r k) = r k := by rw [← hcc.2.2.2 k, hfix]
      ext j
      have hre0 : ((star (l k) ᵥ* E (-star (lam k))) j).re = 0 := by
        have hv := hpair_lin (l k) (Pi.single j 1) fun t ↦ by
          let r' := Function.update r k (r k + (t : ℂ) • Pi.single j 1)
          have hcc' : IsConjugateClosed σ lam l r' :=
            ⟨hcc.1, hcc.2.1, hcc.2.2.1, isConjugateClosed_update_fixed hcc.1 hcc.2.2.2 hfix (by
              ext x; simp only [Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add,
                star_mul', Complex.star_def, Complex.conj_ofReal]
              rw [show (starRingEnd ℂ) (r k x) = r k x from congrFun hr_r x]
              by_cases hx : x = j <;> simp [hx])⟩
          have hdiff : (fun s ↦ G s - poleResidueTransfer lam l r' s) =
              fun s ↦ E s - (t : ℂ) • ((s - lam k)⁻¹ • Matrix.vecMulVec (l k) (Pi.single j 1)) := by
            ext s a b
            have hd := congrFun (congrFun (poleResidueTransfer_update_sub_single lam lam l l r r' k
              (fun c hc ↦ ⟨rfl, rfl, by simp [r', hc]⟩) s) a) b
            simp only [E, Gtilde, r', Function.update_self, Matrix.sub_apply, Matrix.smul_apply,
              Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd ⊢
            linear_combination -hd
          simp only [hfix, ↓reduceIte]; rw [← hdiff]; exact hmin lam l r' hlam hcc'
        have hsing : star (l k) ⬝ᵥ (E (-star (lam k)) *ᵥ star (Pi.single j (1 : ℂ))) =
            (star (l k) ᵥ* E (-star (lam k))) j := by
          rw [Matrix.dotProduct_mulVec, dotProduct, Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        rwa [hsing] at hv
      have hreal : star ((star (l k) ᵥ* E (-star (lam k))) j) =
          (star (l k) ᵥ* E (-star (lam k))) j := by
        rw [hlam_r, hl_r]; simp only [Matrix.vecMul, dotProduct, star_sum, star_mul']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have he := congrFun (congrFun hE_star_eq i) j; rw [hlam_r] at he
        have he' : star (E (-lam k) i j) = E (-lam k) i j := he
        have hli : star (l k i) = l k i := congrFun hl_r i
        rw [he', hli]
      exact Complex.ext hre0 (Complex.conj_eq_iff_im.mp hreal)
    · refine eq_zero_of_forall_star_dotProduct_re_eq_zero fun v ↦ ?_
      have hvec : star v ⬝ᵥ (star (l k) ᵥ* E (-star (lam k))) =
          star (l k) ⬝ᵥ (E (-star (lam k)) *ᵥ star v) := by
        rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
      rw [hvec]
      refine hpair_lin (l k) v fun t ↦ ?_
      let r' := Function.update (Function.update r k (r k + (t : ℂ) • v)) (σ k)
        (star (r k + (t : ℂ) • v))
      have hcc' : IsConjugateClosed σ lam l r' :=
        ⟨hcc.1, hcc.2.1, hcc.2.2.1, isConjugateClosed_update_pair hcc.1 hcc.2.2.2 hfix _⟩
      have hdiff : (fun s ↦ G s - poleResidueTransfer lam l r' s) =
          fun s ↦ E s - (t : ℂ) • ((s - lam k)⁻¹ • Matrix.vecMulVec (l k) v +
            (s - lam (σ k))⁻¹ • Matrix.vecMulVec (star (l k)) (star v)) := by
        ext s a b
        have hd := congrFun (congrFun (poleResidueTransfer_update_sub_pair lam lam l l r r'
          (Ne.symm hfix) (fun c hc1 hc2 ↦ ⟨rfl, rfl, by simp [r', hc1, hc2]⟩) s) a) b
        simp only [E, Gtilde, r', Function.update_self, Function.update_of_ne (Ne.symm hfix),
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul',
          Complex.star_def, Complex.conj_ofReal] at hd ⊢
        rw [show l (σ k) a = star (l k a) from congrFun (hcc.2.2.1 k) a,
          show r (σ k) b = star (r k b) from congrFun (hcc.2.2.2 k) b] at hd
        simp only [Complex.star_def] at hd ⊢
        linear_combination -hd
      simp only [hfix, ↓reduceIte]; rw [← hdiff]; exact hmin lam l r' hlam hcc'
  have hderiv_star : star (l k) ⬝ᵥ (deriv E (-star (lam k)) *ᵥ star (r k)) = 0 := by
    by_cases hfix : σ k = k
    · have hlam_r : star (lam k) = lam k := by rw [← hcc.2.1 k, hfix]
      have hl_r : star (l k) = l k := by rw [← hcc.2.2.1 k, hfix]
      have hr_r : star (r k) = r k := by rw [← hcc.2.2.2 k, hfix]
      obtain ⟨ε, hε, C1, C2, hbound⟩ := pole_perturbation_bound hE (hlam k) (l k) (r k) 1
      have hre0 : (-(star (l k) ⬝ᵥ (deriv E (-star (lam k)) *ᵥ star (r k)))).re = 0 := by
        refine eq_zero_of_quad_nonneg (b := C1 + C2) hε fun t ht ↦ ?_
        obtain ⟨hlam'_k, hΔ, hle1, hle2⟩ := hbound t ht
        let lam' := Function.update lam k (lam k + (t : ℂ) * 1)
        have hlam' : ∀ a, lam' a ∈ openLeftHalfPlane := fun a ↦ by
          by_cases ha : a = k
          · subst ha; simpa [lam'] using hlam'_k
          · simpa [lam', ha] using hlam a
        have hcc' : IsConjugateClosed σ lam' l r :=
          ⟨hcc.1, isConjugateClosed_update_fixed hcc.1 hcc.2.1 hfix
            (by simp [hlam_r]), hcc.2.2.1, hcc.2.2.2⟩
        have hdiff : (fun s ↦ G s - poleResidueTransfer lam' l r s) =
            fun s ↦ E s - ((s - (lam k + (t : ℂ) * 1))⁻¹ - (s - lam k)⁻¹) •
              Matrix.vecMulVec (l k) (r k) := by
          ext s a b
          have hd := congrFun (congrFun (poleResidueTransfer_update_sub_single lam lam' l l r r k
            (fun c hc ↦ ⟨by simp [lam', hc], rfl, rfl⟩) s) a) b
          simp only [E, Gtilde, lam', Function.update_self, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.vecMulVec_apply, smul_eq_mul] at hd ⊢
          linear_combination -hd
        have hnn : 0 ≤ (2 * Real.pi)⁻¹ *
            (h2RightNormSq (fun s ↦ G s - poleResidueTransfer lam' l r s) - h2RightNormSq E) :=
          mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
            (sub_nonneg.mpr (hmin lam' l r hlam' hcc'))
        rw [hdiff, h2_sub_expand hE hΔ] at hnn
        simp only [star_one, one_mul] at hle1
        nlinarith [hle1, hle2]
      have hreal : star (star (l k) ⬝ᵥ (deriv E (-star (lam k)) *ᵥ star (r k))) =
          star (l k) ⬝ᵥ (deriv E (-star (lam k)) *ᵥ star (r k)) := by
        rw [hlam_r, hl_r, hr_r]; simp only [dotProduct, Matrix.mulVec, star_sum, star_mul']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hli : star (l k i) = l k i := congrFun hl_r i
        rw [hli]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hd := congrFun (congrFun hderivE_star_eq i) j; rw [hlam_r] at hd
        have hd' : star (deriv E (-lam k) i j) = deriv E (-lam k) i j := hd
        have hrj : star (r k j) = r k j := congrFun hr_r j
        rw [hd', hrj]
      exact Complex.ext (by simpa using hre0) (Complex.conj_eq_iff_im.mp hreal)
    · refine eq_zero_of_forall_star_mul_re_eq_zero fun δ ↦ ?_
      obtain ⟨ε1, hε1, C11, C12, hb1⟩ := pole_perturbation_bound hE (hlam k) (l k) (r k) δ
      obtain ⟨ε2, hε2, C21, C22, hb2⟩ :=
        pole_perturbation_bound hE (hlam (σ k)) (l (σ k)) (r (σ k)) (star δ)
      have hsym_term : (star (star δ) *
            (-(star (l (σ k)) ⬝ᵥ (deriv E (-star (lam (σ k))) *ᵥ star (r (σ k)))))).re =
          (star δ * (-(star (l k) ⬝ᵥ (deriv E (-star (lam k)) *ᵥ star (r k))))).re := by
        have hconj : star (l (σ k)) ⬝ᵥ (deriv E (-star (lam (σ k))) *ᵥ star (r (σ k))) =
            star (star (l k) ⬝ᵥ (deriv E (-star (lam k)) *ᵥ star (r k))) := by
          rw [hcc.2.1 k, hcc.2.2.1 k, hcc.2.2.2 k, star_star, star_star, star_star,
            ← hderivE_star_eq]
          simp [dotProduct, Matrix.mulVec, star_sum, star_mul']
        rw [hconj, ← star_neg, ← star_mul', Complex.star_def, Complex.conj_re]
      have h2zero : 2 * (star δ * (-(star (l k) ⬝ᵥ
          (deriv E (-star (lam k)) *ᵥ star (r k))))).re = 0 := by
        refine eq_zero_of_quad_nonneg (b := C11 + C21 + 2 * C12 + 2 * C22) (lt_min hε1 hε2)
          fun t ht ↦ ?_
        obtain ⟨hlam'_k, hΔ1, hle11, hle12⟩ := hb1 t (lt_of_lt_of_le ht (min_le_left _ _))
        obtain ⟨hlam'_sk, hΔ2, hle21, hle22⟩ := hb2 t (lt_of_lt_of_le ht (min_le_right _ _))
        let lam' := Function.update (Function.update lam k (lam k + (t : ℂ) * δ)) (σ k)
          (star (lam k + (t : ℂ) * δ))
        have hlam'_sk' : star (lam k + (t : ℂ) * δ) = lam (σ k) + (t : ℂ) * star δ := by
          simp [hcc.2.1 k]
        have hlam' : ∀ a, lam' a ∈ openLeftHalfPlane := fun a ↦ by
          by_cases ha : a = σ k
          · subst ha; simpa [lam', hlam'_sk'] using hlam'_sk
          · by_cases hak : a = k
            · subst hak; simpa [lam', ha] using hlam'_k
            · simpa [lam', ha, hak] using hlam a
        have hcc' : IsConjugateClosed σ lam' l r :=
          ⟨hcc.1, isConjugateClosed_update_pair hcc.1 hcc.2.1 hfix _, hcc.2.2.1, hcc.2.2.2⟩
        set Δ1 : ℂ → Matrix p m ℂ := fun s ↦
          ((s - (lam k + (t : ℂ) * δ))⁻¹ - (s - lam k)⁻¹) • Matrix.vecMulVec (l k) (r k)
        set Δ2 : ℂ → Matrix p m ℂ := fun s ↦
          ((s - (lam (σ k) + (t : ℂ) * star δ))⁻¹ - (s - lam (σ k))⁻¹) •
            Matrix.vecMulVec (l (σ k)) (r (σ k))
        have hdiff : (fun s ↦ G s - poleResidueTransfer lam' l r s) =
            fun s ↦ E s - (Δ1 s + Δ2 s) := by
          ext s a b
          have hd := congrFun (congrFun (poleResidueTransfer_update_sub_pair lam lam' l l r r
            (Ne.symm hfix) (fun c hc1 hc2 ↦ ⟨by simp [lam', hc1, hc2], rfl, rfl⟩) s) a) b
          simp only [E, Gtilde, Δ1, Δ2, lam', Function.update_self,
            Function.update_of_ne (Ne.symm hfix), hlam'_sk', Matrix.sub_apply, Matrix.add_apply,
            Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at hd ⊢
          linear_combination -hd
        have hΔ12 : IsInH2Right (fun s ↦ Δ1 s + Δ2 s) := isInH2Right_add hΔ1 hΔ2
        have hnn : 0 ≤ (2 * Real.pi)⁻¹ *
            (h2RightNormSq (fun s ↦ E s - (Δ1 s + Δ2 s)) - h2RightNormSq E) := by
          rw [← hdiff]
          exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
            (sub_nonneg.mpr (hmin lam' l r hlam' hcc'))
        rw [h2_sub_expand hE hΔ12] at hnn
        have hcross : (∑ i : p, ∑ j : m,
            ∫ s : ℂ, star ((Δ1 s + Δ2 s) i j) * E s i j ∂imagAxisMeasure).re =
            (∑ i : p, ∑ j : m, ∫ s : ℂ, star (Δ1 s i j) * E s i j ∂imagAxisMeasure).re +
            (∑ i : p, ∑ j : m, ∫ s : ℂ, star (Δ2 s i j) * E s i j ∂imagAxisMeasure).re := by
          rw [← Complex.add_re, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_add (integrable_star_mul_imagAxis (isInH2Right_entry hΔ1 i j)
                (isInH2Right_entry hE i j))
              (integrable_star_mul_imagAxis (isInH2Right_entry hΔ2 i j)
                (isInH2Right_entry hE i j))]
          exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [star_add, add_mul])
        have hnorm : ∑ i : p, ∑ j : m, Complex.halfPlaneHardyNormSq (fun s ↦ (Δ1 s + Δ2 s) i j) ≤
            2 * ∑ i : p, ∑ j : m, Complex.halfPlaneHardyNormSq (fun s ↦ Δ1 s i j) +
            2 * ∑ i : p, ∑ j : m, Complex.halfPlaneHardyNormSq (fun s ↦ Δ2 s i j) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          simp only [Complex.halfPlaneHardyNormSq_def]
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add ((isInH2Right_entry hΔ1 i j).integrable_sq_imagAxisMeasure.const_mul 2)
              ((isInH2Right_entry hΔ2 i j).integrable_sq_imagAxisMeasure.const_mul 2)]
          refine integral_mono (isInH2Right_entry hΔ12 i j).integrable_sq_imagAxisMeasure
            (((isInH2Right_entry hΔ1 i j).integrable_sq_imagAxisMeasure.const_mul 2).add
              ((isInH2Right_entry hΔ2 i j).integrable_sq_imagAxisMeasure.const_mul 2)) fun s ↦ ?_
          simp only [Matrix.add_apply]
          have htri := norm_add_le (Δ1 s i j) (Δ2 s i j)
          nlinarith [sq_nonneg (‖Δ1 s i j‖ - ‖Δ2 s i j‖), norm_nonneg (Δ1 s i j + Δ2 s i j), htri]
        rw [hcross] at hnn; rw [hsym_term] at hle21
        nlinarith [hnn, hnorm, hle11, hle12, hle21, hle22]
      exact (mul_eq_zero.mp h2zero).resolve_left two_ne_zero
  have hright : E (-lam k) *ᵥ r k = 0 := by
    have h := congrArg star hright_star; rw [star_zero] at h
    ext i; rw [← hE_star_eq]
    simpa [Matrix.mulVec, dotProduct, star_sum, star_mul'] using congrFun h i
  have hleft : l k ᵥ* E (-lam k) = 0 := by
    have h := congrArg star hleft_star; rw [star_zero] at h
    ext j; rw [← hE_star_eq]
    simpa [Matrix.vecMul, dotProduct, star_sum, star_mul'] using congrFun h j
  have hderiv : l k ⬝ᵥ (deriv E (-lam k) *ᵥ r k) = 0 := by
    have h := congrArg star hderiv_star; rw [star_zero] at h
    rw [← hderivE_star_eq]; simpa [dotProduct, Matrix.mulVec, star_sum, star_mul'] using h
  refine ⟨by simpa [E, Matrix.sub_mulVec, sub_eq_zero] using hright,
    by simpa [E, Matrix.vecMul_sub, sub_eq_zero] using hleft, ?_⟩
  rw [deriv_sub_at_rhp hG hGt hs₁, Matrix.sub_mulVec, dotProduct_sub, sub_eq_zero] at hderiv
  exact hderiv

private lemma sum_eq_pair_of_support [Fintype idx]
    {f : idx → ℂ} {a b : idx} (hne : a ≠ b) (hzero : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : idx, f x = f a + f b := by
  classical
  rw [← Finset.sum_pair hne]
  exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hzero x hx.1 hx.2).symm

/-- Real state-space realization of any conjugate-closed pole-residue transfer function with poles
in `openLeftHalfPlane`: there exists a Hurwitz-stable real triple `(A', B', C')` whose transfer
function `transferFun A' B' C' 0` agrees with `poleResidueTransfer lam l r` away from `lam`. -/
theorem exists_real_system_of_conjugateClosed [Fintype idx] [DecidableEq idx]
    {σ : idx ≃ idx} {lam : idx → ℂ} (hlam : ∀ k, lam k ∈ openLeftHalfPlane)
    (l : idx → p → ℂ) (r : idx → m → ℂ) (hcc : IsConjugateClosed σ lam l r) :
    ∃ (A' : Matrix idx idx ℝ) (B' : Matrix idx m ℝ) (C' : Matrix p idx ℝ),
      A'.IsHurwitzStable ∧
        ∀ s : ℂ, (∀ k, s ≠ lam k) →
          transferFun A' B' C' (0 : Matrix p m ℝ) s = poleResidueTransfer lam l r s := by
  classical
  let e : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  let A' : Matrix idx idx ℝ := Matrix.of fun a b ↦
    if σ a = a then if b = a then (lam a).re else 0
    else if e a < e (σ a) then
      if b = a then (lam a).re else if b = σ a then -(lam a).im else 0
    else if b = σ a then (lam (σ a)).im else if b = a then (lam (σ a)).re else 0
  let B' : Matrix idx m ℝ := Matrix.of fun a j ↦
    if σ a = a then (r a j).re
    else if e a < e (σ a) then 2 * (r a j).re else 2 * (r (σ a) j).im
  let C' : Matrix p idx ℝ := Matrix.of fun i b ↦
    if σ b = b then (l b i).re
    else if e b < e (σ b) then (l b i).re else -(l (σ b) i).im
  let T : Matrix idx idx ℂ := Matrix.of fun a b ↦
    if σ a = a then if b = a then 1 else 0
    else if e a < e (σ a) then if b = a then 1 else if b = σ a then 1 else 0
    else if b = σ a then -I else if b = a then I else 0
  let Sleft : Matrix idx idx ℂ := Matrix.of fun a b ↦
    if σ a = a then if b = a then 1 else 0
    else if e a < e (σ a) then
      if b = a then (2 : ℂ)⁻¹ else if b = σ a then (2 : ℂ)⁻¹ * I else 0
    else if b = σ a then (2 : ℂ)⁻¹ else if b = a then -((2 : ℂ)⁻¹ * I) else 0
  have hreal_re : ∀ {z : ℂ}, star z = z → ((z.re : ℝ) : ℂ) = z := fun hz ↦
    Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hz])
  have hpair_ord : ∀ {a : idx}, σ a ≠ a → e a < e (σ a) ∨ e (σ a) < e a := fun hne ↦
    lt_or_gt_of_ne (fun h ↦ hne (e.injective h).symm)
  have hS_supp : ∀ a x, σ a ≠ a → x ≠ a → x ≠ σ a → Sleft a x = 0 := fun a x hne h1 h2 ↦ by
    rcases hpair_ord hne with h | h <;> simp [Sleft, hne, h, not_lt.mpr h.le, h1, h2]
  have hA_supp : ∀ a x, σ a ≠ a → x ≠ a → x ≠ σ a → A' a x = 0 := fun a x hne h1 h2 ↦ by
    rcases hpair_ord hne with h | h <;> simp [A', hne, h, not_lt.mpr h.le, h1, h2]
  have hT_supp : ∀ k x, x ≠ k → x ≠ σ k → T x k = 0 := fun k x h1 h2 ↦ by
    have hσx : σ x ≠ k := fun h ↦ h2 (by rw [← hcc.1 x, h])
    by_cases hxf : σ x = x
    · simp [T, hxf, Ne.symm h1]
    · rcases hpair_ord hxf with h | h <;>
        simp [T, hxf, h, not_lt.mpr h.le, Ne.symm h1, Ne.symm hσx]
  have hpair_val : ∀ {u v : idx}, σ u = v → e u < e v →
      (σ u ≠ u ∧ σ v ≠ v ∧ u ≠ v ∧ σ v = u) ∧
      (∀ b, T u b = (if b = u then 1 else if b = v then 1 else 0) ∧
            T v b = (if b = u then -I else if b = v then I else 0) ∧
            Sleft u b = (if b = u then (2 : ℂ)⁻¹ else if b = v then (2 : ℂ)⁻¹ * I else 0) ∧
            Sleft v b = (if b = u then (2 : ℂ)⁻¹ else if b = v then -((2 : ℂ)⁻¹ * I) else 0) ∧
            A' u b = (if b = u then (lam u).re else if b = v then -(lam u).im else 0) ∧
            A' v b = (if b = u then (lam u).im else if b = v then (lam u).re else 0)) ∧
      (∀ i, C' i u = (l u i).re ∧ C' i v = -(l u i).im) ∧
      (∀ j, B' u j = 2 * (r u j).re ∧ B' v j = 2 * (r u j).im) := by
    intro u v huv hlt
    have hvu : σ v = u := by rw [← huv, hcc.1 u]
    have hne : u ≠ v := fun h ↦ (h ▸ hlt).false
    have hu : σ u ≠ u := by rw [huv]; exact hne.symm
    have hv : σ v ≠ v := by rw [hvu]; exact hne
    have hnl : ¬ e v < e u := not_lt.mpr hlt.le
    refine ⟨⟨hu, hv, hne, hvu⟩, fun b ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · refine ⟨by simp [T, huv, hne.symm, hlt], by simp [T, hvu, hne, hnl],
        by simp [Sleft, huv, hne.symm, hlt], by simp [Sleft, hvu, hne, hnl],
        by simp [A', huv, hne.symm, hlt], by simp [A', hvu, hne, hnl]⟩
    · exact ⟨by simp [C', huv, hne.symm, hlt], by simp [C', hvu, hne, hnl]⟩
    · exact ⟨by simp [B', huv, hne.symm, hlt], by simp [B', hvu, hne, hnl]⟩
  have hST : Sleft * T = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hfix : σ a = a
    · rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [Sleft, hfix, hx])
        (fun h ↦ (h (Finset.mem_univ a)).elim)]
      by_cases hab : a = b
      · subst hab; simp [Sleft, T, hfix]
      · simp [Sleft, T, hfix, hab, Ne.symm hab]
    · rcases hpair_ord hfix with hlt | hgt
      · obtain ⟨⟨_, _, hne, _⟩, hval, _, _⟩ := hpair_val rfl hlt
        rw [sum_eq_pair_of_support hne (fun x h1 h2 ↦ by rw [hS_supp a x hfix h1 h2, zero_mul])]
        rw [(hval a).2.2.1, (hval (σ a)).2.2.1, (hval b).1, (hval b).2.1]
        by_cases hba : b = a
        · subst hba; simp [hne.symm]; ring_nf; simp [Complex.I_sq]; norm_num
        · by_cases hbs : b = σ a
          · subst hbs; simp [hne, hne.symm]; ring_nf; simp [Complex.I_sq]
          · simp [hne.symm, hba, hbs, Ne.symm hba]
      · obtain ⟨⟨_, _, hne, hvu⟩, hval, _, _⟩ := hpair_val (hcc.1 a) hgt
        rw [sum_eq_pair_of_support hne (fun x h1 h2 ↦ by rw [hS_supp a x hfix h2 h1, zero_mul])]
        rw [(hval (σ a)).2.2.2.1, (hval a).2.2.2.1, (hval b).1, (hval b).2.1]
        by_cases hbs : b = σ a
        · subst hbs; simp [hne.symm]; ring_nf; simp [Complex.I_sq]
        · by_cases hba : b = a
          · subst hba; simp [hne.symm]; ring_nf; simp [Complex.I_sq]; norm_num
          · simp [hne.symm, hba, hbs, Ne.symm hba]
  have hAT : A'.map Complex.ofReal * T = T * Matrix.diagonal lam := by
    ext a b; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    by_cases hfix : σ a = a
    · rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [A', hfix, hx])
        (fun h ↦ (h (Finset.mem_univ a)).elim)]
      have hlam_re := hreal_re (by rw [← hcc.2.1 a, hfix])
      by_cases hba : b = a <;> simp [A', T, hfix, hba, hlam_re]
    · rcases hpair_ord hfix with hlt | hgt
      · obtain ⟨⟨_, _, hne, _⟩, hval, _, _⟩ := hpair_val rfl hlt
        rw [sum_eq_pair_of_support hne (fun x h1 h2 ↦ by
          simp [hA_supp a x hfix h1 h2])]
        simp only [Matrix.map_apply, (hval a).2.2.2.2.1, (hval (σ a)).2.2.2.2.1,
          (hval b).1, (hval b).2.1]
        by_cases hba : b = a
        · subst hba; simp [hne.symm]
        · by_cases hbs : b = σ a
          · subst hbs
            simp only [hne.symm, ↓reduceIte, mul_one, one_mul, hcc.2.1 a]
            apply Complex.ext <;> simp
          · simp [hne.symm, hba, hbs]
      · obtain ⟨⟨_, _, hne, hvu⟩, hval, _, _⟩ := hpair_val (hcc.1 a) hgt
        rw [sum_eq_pair_of_support hne (fun x h1 h2 ↦ by
          simp [hA_supp a x hfix h2 h1])]
        have hlam_a : lam a = star (lam (σ a)) := by
          have := hcc.2.1 (σ a); rwa [hcc.1 a] at this
        simp only [Matrix.map_apply, (hval (σ a)).2.2.2.2.2, (hval a).2.2.2.2.2,
          (hval b).1, (hval b).2.1]
        by_cases hbs : b = σ a
        · subst hbs
          simp only [hne.symm, ↓reduceIte, mul_one, mul_neg, neg_mul]
          apply Complex.ext <;> simp
        · by_cases hba : b = a
          · subst hba
            simp only [hne.symm, ↓reduceIte, mul_one, hlam_a]
            apply Complex.ext <;> simp
          · simp [hne.symm, hba, hbs]
  have hbio : Matrix.IsBiorthogonalPencil (1 : Matrix idx idx ℂ) (A'.map Complex.ofReal)
      Sleftᴴ T lam := by
    rw [Matrix.isBiorthogonalPencil_iff, Matrix.conjTranspose_conjTranspose, Matrix.mul_one]
    exact ⟨hST, by rw [Matrix.mul_assoc, hAT, ← Matrix.mul_assoc, hST, Matrix.one_mul]⟩
  have hCT : ∀ (k : idx) (i : p), (C'.map Complex.ofReal * T) i k = l k i := fun k i ↦ by
    rw [Matrix.mul_apply]
    by_cases hfix : σ k = k
    · rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hT_supp k x hx (by rwa [hfix])])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]
      have hl_re := hreal_re
        (by have := congrFun (hcc.2.2.1 k) i; rw [hfix] at this; exact this.symm)
      simp [C', T, hfix, hl_re]
    · rcases hpair_ord hfix with hlt | hgt
      · obtain ⟨⟨_, _, hne, _⟩, hval, hC, _⟩ := hpair_val rfl hlt
        rw [sum_eq_pair_of_support hne (fun x h1 h2 ↦ by rw [hT_supp k x h1 h2, mul_zero])]
        simp only [Matrix.map_apply, (hC i).1, (hC i).2, (hval k).1, (hval k).2.1, ↓reduceIte]
        apply Complex.ext <;> simp
      · obtain ⟨⟨_, _, hne, _⟩, hval, hC, _⟩ := hpair_val (hcc.1 k) hgt
        rw [sum_eq_pair_of_support hne (fun x h1 h2 ↦ by rw [hT_supp k x h2 h1, mul_zero])]
        have hl_k : l k i = star (l (σ k) i) := by
          have := congrFun (hcc.2.2.1 (σ k)) i; rwa [hcc.1 k] at this
        simp only [Matrix.map_apply, (hC i).1, (hC i).2, (hval k).1, (hval k).2.1, hne.symm,
          ↓reduceIte, hl_k]
        apply Complex.ext <;> simp
  have hSB : ∀ (k : idx) (j : m), (Sleft * B'.map Complex.ofReal) k j = r k j := fun k j ↦ by
    rw [Matrix.mul_apply]
    by_cases hfix : σ k = k
    · rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [Sleft, hfix, hx])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]
      have hr_re := hreal_re
        (by have := congrFun (hcc.2.2.2 k) j; rw [hfix] at this; exact this.symm)
      simp [Sleft, B', hfix, hr_re]
    · rcases hpair_ord hfix with hlt | hgt
      · obtain ⟨⟨_, _, hne, _⟩, hval, _, hB⟩ := hpair_val rfl hlt
        rw [sum_eq_pair_of_support hne (fun x h1 h2 ↦ by rw [hS_supp k x hfix h1 h2, zero_mul])]
        simp only [Matrix.map_apply, (hval k).2.2.1, (hval (σ k)).2.2.1, (hB j).1, (hB j).2,
          hne.symm, ↓reduceIte]
        apply Complex.ext <;> simp
      · obtain ⟨⟨_, _, hne, _⟩, hval, _, hB⟩ := hpair_val (hcc.1 k) hgt
        rw [sum_eq_pair_of_support hne (fun x h1 h2 ↦ by rw [hS_supp k x hfix h2 h1, zero_mul])]
        have hr_k : r k j = star (r (σ k) j) := by
          have := congrFun (hcc.2.2.2 (σ k)) j; rwa [hcc.1 k] at this
        simp only [Matrix.map_apply, (hval (σ k)).2.2.2.1, (hval k).2.2.2.1, (hB j).1, (hB j).2,
          hne.symm, ↓reduceIte, hr_k]
        apply Complex.ext <;> simp
  refine ⟨A', B', C', (isHurwitzStable_iff_isHurwitzPencil A').mpr
    ((Matrix.isHurwitzPencil_iff_re_neg hbio).mpr
      fun k ↦ Complex.mem_openLeftHalfPlane_iff.mp (hlam k)), fun s hs ↦ ?_⟩
  have hzero : (0 : Matrix p m ℝ).map Complex.ofReal = 0 := by ext a b; simp
  rw [transferFun_def, hzero, Matrix.pencilTransferWithFeedthrough_zero_feedthrough,
    Matrix.pencilTransfer_eq_sum_vecMulVec hbio (B'.map Complex.ofReal) (C'.map Complex.ofReal) hs,
    poleResidueTransfer_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.col_apply, Matrix.conjTranspose_conjTranspose,
    hCT k i, hSB k j]

/-- State-space MIMO `H₂`-optimality conditions for real Hurwitz LTI systems: if a real Hurwitz
reduced-order model `(Atilde, Btilde, Ctilde, 0)` with semi-simple eigen-decomposition
`IsBiorthogonalPencil 1 (Atilde.map ofReal) S T lam` and conjugate-closed pole-residue expansion
minimizes the `H₂(ℂ_+)` error against `(A, B, C, 0)` over all real Hurwitz systems of the same
order, then the three tangential value and Hermite derivative conditions hold at every mirror
point `-lam k`. -/
theorem thm_H2optimal {n : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype m] [Fintype idx] [DecidableEq idx]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    {Atilde : Matrix idx idx ℝ} (Btilde : Matrix idx m ℝ) (Ctilde : Matrix p idx ℝ)
    {S T : Matrix idx idx ℂ} {lam : idx → ℂ} {σ : idx ≃ idx}
    (hbio : Matrix.IsBiorthogonalPencil (1 : Matrix idx idx ℂ) (Atilde.map Complex.ofReal) S T lam)
    (hlam : ∀ k, lam k ∈ openLeftHalfPlane)
    (hcc : IsConjugateClosed σ lam (fun k ↦ (Ctilde.map Complex.ofReal * T).col k)
      (fun k j ↦ (Sᴴ * Btilde.map Complex.ofReal) k j))
    (hmin : ∀ (A' : Matrix idx idx ℝ) (B' : Matrix idx m ℝ) (C' : Matrix p idx ℝ),
      A'.IsHurwitzStable →
      h2RightNormSq (fun s ↦ transferFun A B C 0 s - transferFun Atilde Btilde Ctilde 0 s) ≤
        h2RightNormSq (fun s ↦ transferFun A B C 0 s - transferFun A' B' C' 0 s))
    (k : idx) :
    let l_k := (Ctilde.map Complex.ofReal * T).col k
    let r_k := fun j ↦ (Sᴴ * Btilde.map Complex.ofReal) k j
    transferFun A B C 0 (-lam k) *ᵥ r_k =
        transferFun Atilde Btilde Ctilde 0 (-lam k) *ᵥ r_k ∧
      l_k ᵥ* transferFun A B C 0 (-lam k) =
        l_k ᵥ* transferFun Atilde Btilde Ctilde 0 (-lam k) ∧
      l_k ⬝ᵥ (deriv (transferFun A B C 0) (-lam k) *ᵥ r_k) =
        l_k ⬝ᵥ (deriv (transferFun Atilde Btilde Ctilde 0) (-lam k) *ᵥ r_k) := by
  dsimp only
  let l : idx → p → ℂ := fun a ↦ (Ctilde.map Complex.ofReal * T).col a
  let r : idx → m → ℂ := fun a j ↦ (Sᴴ * Btilde.map Complex.ofReal) a j
  have hzero : (0 : Matrix p m ℝ).map Complex.ofReal = 0 := by ext a b; simp
  have hEqOn : EqOn (transferFun Atilde Btilde Ctilde 0) (poleResidueTransfer lam l r)
      closedRightHalfPlane := fun s hs ↦ by
    rw [transferFun_def, hzero, Matrix.pencilTransferWithFeedthrough_zero_feedthrough,
      Matrix.pencilTransfer_eq_sum_vecMulVec hbio _ _ (fun a heq ↦
        (Complex.mem_openLeftHalfPlane_iff.mp (hlam a)).not_ge
          (heq ▸ Complex.mem_closedRightHalfPlane_iff.mp hs)),
      poleResidueTransfer_def]
  have hnorm_eq : ∀ (F₁ F₂ : ℂ → Matrix p m ℂ), EqOn F₁ F₂ openRightHalfPlane →
      h2RightNormSq (fun s ↦ transferFun A B C 0 s - F₁ s) =
        h2RightNormSq (fun s ↦ transferFun A B C 0 s - F₂ s) := fun F₁ F₂ h12 ↦ by
    simp only [h2RightNormSq_def]
    congr 1; ext x; refine exists_congr fun τ ↦ and_congr_right fun hτ ↦ ?_
    rw [integral_congr_ae (ae_of_all _ fun ω ↦ by
      rw [h12 (by simpa [mem_openRightHalfPlane_iff] using hτ)])]
  have hmin_pr : ∀ (lam' : idx → ℂ) (l' : idx → p → ℂ) (r' : idx → m → ℂ),
      (∀ a, lam' a ∈ openLeftHalfPlane) → IsConjugateClosed σ lam' l' r' →
      h2RightNormSq (fun s ↦ transferFun A B C 0 s - poleResidueTransfer lam l r s) ≤
        h2RightNormSq (fun s ↦ transferFun A B C 0 s - poleResidueTransfer lam' l' r' s) := by
    intro lam' l' r' hlam' hcc'
    obtain ⟨A', B', C', hA', hEq'⟩ := exists_real_system_of_conjugateClosed hlam' l' r' hcc'
    rw [← hnorm_eq _ _ (hEqOn.mono openRightHalfPlane_subset_closedRightHalfPlane),
      ← hnorm_eq (transferFun A' B' C' 0) (poleResidueTransfer lam' l' r') (fun s hs ↦
        hEq' s fun a heq ↦ (Complex.mem_openLeftHalfPlane_iff.mp (hlam' a)).not_ge
          (heq ▸ le_of_lt (Complex.mem_openRightHalfPlane_iff.mp hs)))]
    exact hmin A' B' C' hA'
  have hres := thm_H2optimal_poleResidue_real (isInH2Right_transferFun_zero_feedthrough hA B C)
    (isRealSymmOnRHP_transferFun A B C 0) hlam l r hcc hmin_pr k
  dsimp only at hres
  have hs₁ : -lam k ∈ openRightHalfPlane := by
    have h := hlam (σ k); rw [hcc.2.1 k] at h
    simpa [Complex.neg_star_mem_openRightHalfPlane_iff] using h
  have hGt_at : poleResidueTransfer lam l r (-lam k) =
      transferFun Atilde Btilde Ctilde 0 (-lam k) :=
    (hEqOn (openRightHalfPlane_subset_closedRightHalfPlane hs₁)).symm
  have hGt_deriv_at : deriv (poleResidueTransfer lam l r) (-lam k) =
      deriv (transferFun Atilde Btilde Ctilde 0) (-lam k) :=
    Filter.EventuallyEq.deriv_eq <| Filter.eventually_of_mem
      (isOpen_openRightHalfPlane.mem_nhds hs₁) fun s hs ↦
        (hEqOn (openRightHalfPlane_subset_closedRightHalfPlane hs)).symm
  rwa [hGt_at, hGt_deriv_at] at hres

end H2Optimality

end Papers.arxiv_2103_13194
