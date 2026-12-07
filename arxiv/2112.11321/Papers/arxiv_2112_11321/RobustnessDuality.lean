module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bartosz Regula, "Tight constraints on probabilistic convertibility of quantum states",
arXiv:2112.11321 (v4), https://arxiv.org/abs/2112.11321 (Quantum 6, 817 (2022),
DOI: 10.22331/q-2022-09-22-817). Original paper copyright (c) 2021 Bartosz Regula, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2112_11321.Monotones
public import Papers.arxiv_2112_11321.Operations
public import TauCeti.Analysis.Matrix.Order

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Topology.Instances.Matrix

/-!
# SDP Instantiations, State Overlaps, and Conic Duality of Robustness (`arXiv:2112.11321v4`)

Formalization of SDP instantiations for projective robustness (coherence, imaginarity, singleton
free states, and positive partial transpose), state and affine overlaps `V_F(ρ)` and
`V_{aff(F)}(ρ)`, conic Slater strong duality for generalised robustness `R_F(ρ)`, and Regula's
golden-state identity `R_F(φ_★) = F_F(φ_★)⁻¹` from Bartosz Regula,
*"Tight constraints on probabilistic convertibility of quantum states"* (`arXiv:2112.11321v4`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2112_11321`:

- **Computability SDP instantiations**:
  `dephaseMatrix`, `coherenceFreeStates`, `isAffineResourceSet_coherenceFreeStates`,
  `projRobustness_coherence_eq_sInf`, `entrywiseReMatrix`, `imaginarityFreeStates`,
  `isAffineResourceSet_imaginarityFreeStates`, `projRobustness_imaginarity_eq_sInf`,
  `isAffineResourceSet_singleton`, `projRobustness_singleton_eq_sInf`,
  `freeProjRobustness_singleton_eq_sInf`, `partialTranspose`, `pptFreeStates`,
  `isConvexResourceSet_pptFreeStates`, `projRobustness_ppt_eq_sInf`,
  `freeProjRobustness_ppt_eq_sInf`.
- **State overlap and affine overlap**:
  `stateOverlap`, `stateOverlap_def`, `stateOverlap_le_one`, `exists_stateOverlap_eq`,
  `stateOverlap_pureState`, `stateOverlap_lt_one_of_isPureState_of_notMem`,
  `stateOverlap_eq_one_iff`, `stateOverlap_eq_one_iff_zero_lt_weight`,
  `affineOverlap`, `affineOverlap_def`, `affineOverlap_eq_of_forall_eq`,
  `affineOverlap_eq_top_of_not_const`.
- **Conic dual SDP of robustness and golden-state identity**:
  `inv_robustness_le_stateOverlap_of_isPureState`, `robustness_eq_sSup_dual`,
  `robustness_eq_inv_stateOverlap_of_isMax`, `zero_lt_stateOverlap_of_isMax`.

## Source correspondence

- `probabilistic_long_quantum.tex`, Section 3.1
  (`\subsubsection*{Computability}`, lines 725–742, Eqs. 26–28):
  `coherenceFreeStates`, `projRobustness_coherence_eq_sInf` (Eq. 26),
  `imaginarityFreeStates`, `projRobustness_imaginarity_eq_sInf`,
  `isAffineResourceSet_singleton`, `projRobustness_singleton_eq_sInf`,
  `freeProjRobustness_singleton_eq_sInf`, `pptFreeStates`,
  `projRobustness_ppt_eq_sInf` (Eq. 27), `freeProjRobustness_ppt_eq_sInf` (Eq. 28).
- Section 4.1 (`\label{app:proj_distillation}`, line 1058, Eq. 38) and Section 5.1
  (lines 1394–1416 & 1451–1458, Eqs. 48, 51):
  `stateOverlap`, `stateOverlap_pureState` (Eq. 38), `stateOverlap_eq_one_iff` (line 1415),
  `affineOverlap`, `affineOverlap_eq_of_forall_eq`, `affineOverlap_eq_top_of_not_const` (Eq. 51).
- Section 4.1 (lines 1283 & 1301) and Section 5.2 (line 1532), citing Regula [27, Thm. 4]:
  `inv_robustness_le_stateOverlap_of_isPureState`, `robustness_eq_sSup_dual`,
  `robustness_eq_inv_stateOverlap_of_isMax`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexOrder ENNReal Matrix MatrixOrder Pointwise

namespace Papers.arxiv_2112_11321

/-! ### 1. Computability SDP Instantiations -/

section ComputabilityHelpers

private lemma posSemidef_trace_eq_re {m : Type*} [Fintype m]
    {X : Matrix m m ℂ} (hX : X.PosSemidef) : X.trace = (X.trace.re : ℂ) :=
  Complex.ext rfl (by simp only [Complex.ofReal_im]; exact Complex.conj_eq_iff_im.mp (by
    rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, hX.isHermitian.eq]))

private lemma isDensityMatrix_inv_re_trace_smul {m : Type*} [Fintype m]
    {X : Matrix m m ℂ} (hX : X.PosSemidef) (hX0 : X ≠ 0) :
    ((X.trace.re)⁻¹ • X).IsDensityMatrix := by
  have hc : 0 < X.trace.re := hX.re_trace_pos_of_ne_zero hX0
  refine Matrix.isDensityMatrix_iff.mpr ⟨hX.smul (inv_nonneg.mpr hc.le), ?_⟩
  rw [Matrix.trace_smul, Complex.real_smul]; nth_rw 2 [posSemidef_trace_eq_re hX]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one]

private lemma isDensityMatrix_inv_card_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    (hm : Nonempty m) :
    (((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ))).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    by rw [Matrix.trace_smul, Complex.real_smul,
        show (1 : Matrix m m ℂ).trace = (Fintype.card m : ℂ) by simp [Matrix.trace]]
       push_cast; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')⟩

private lemma nonempty_of_isDensityMatrix {m : Type*} [Fintype m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) : Nonempty m := by
  by_contra! hempty; have htr := hρ.trace; simp [Matrix.trace] at htr

private lemma ne_zero_of_isDensityMatrix_le {m : Type*} [Fintype m]
    {ρ X : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hle : ρ ≤ X) : X ≠ 0 := by
  intro h0; subst h0
  have htr : 0 ≤ ((0 : Matrix m m ℂ) - ρ).trace.re :=
    (RCLike.nonneg_iff.mp (Matrix.le_iff.mp hle).trace_nonneg).1
  have hre : ρ.trace.re = 1 := hρ.re_trace
  rw [zero_sub, Matrix.trace_neg, Complex.neg_re, hre] at htr; linarith

private lemma isConvex_setOf_isDensityMatrix {m : Type*} [Fintype m] :
    Convex ℝ {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} := by
  rintro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, Matrix.isDensityMatrix_iff] at h₁ h₂ ⊢
  exact ⟨(h₁.1.smul ha).add (h₂.1.smul hb), by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h₁.2, h₂.2,
      Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add,
      hab, Complex.ofReal_one]⟩

private lemma isAffineResourceSet_of_submodule {m : Type*} [Fintype m]
    (V : Submodule ℝ (Matrix m m ℂ)) :
    IsAffineResourceSet {σ : Matrix m m ℂ | σ.IsDensityMatrix ∧ σ ∈ V} :=
  isAffineResourceSet_iff.mpr ⟨⟨isResourceSet_iff.mpr ⟨fun _ h ↦ (Set.mem_ofPred_eq.mp h).1,
    (isCompact_setOf_isDensityMatrix m).isClosed.inter V.isClosed_of_finiteDimensional⟩,
    isConvex_setOf_isDensityMatrix.inter V.convex⟩,
    Set.Subset.antisymm (fun _ hσ ↦ ⟨subset_affineSpan ℝ _ hσ, hσ.1⟩)
      fun _ ⟨hX_aff, hX_dm⟩ ↦ ⟨hX_dm, (affineSpan_le (Q := V.toAffineSubspace)).mpr
        (fun _ h ↦ (Set.mem_ofPred_eq.mp h).2) hX_aff⟩⟩

private lemma isAffineResourceSet_of_linearMap_eq {m : Type*} [Fintype m]
    (f : Matrix m m ℂ →ₗ[ℝ] Matrix m m ℂ) :
    IsAffineResourceSet {σ : Matrix m m ℂ | σ.IsDensityMatrix ∧ f σ = σ} := by
  rw [show {σ : Matrix m m ℂ | σ.IsDensityMatrix ∧ f σ = σ} =
    {σ | σ.IsDensityMatrix ∧ σ ∈ LinearMap.ker (f - LinearMap.id)} by ext σ; simp [sub_eq_zero]]
  exact isAffineResourceSet_of_submodule _

private lemma projRobustness_eq_sInf_of_pred {m : Type*} [Fintype m]
    {P : Matrix m m ℂ → Prop}
    (hP_smul : ∀ (c : ℝ) (X : Matrix m m ℂ), 0 ≤ c → P X → P (c • X))
    (hP_inv : ∀ (c : ℝ) (X : Matrix m m ℂ), 0 < c → P X → P (c⁻¹ • X))
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness {σ : Matrix m m ℂ | σ.IsDensityMatrix ∧ P σ} ρ =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X : Matrix m m ℂ, ρ ≤ X ∧ X ≤ γ • ρ ∧ X.PosSemidef ∧ P X} := by
  rw [projRobustness_eq_sInf_freeCone (fun _ h ↦ (Set.mem_ofPred_eq.mp h).1) hρ]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨X, hX_cone, h1, h2⟩
    obtain ⟨c, hc, σ, hσ, rfl⟩ := mem_freeCone_iff.mp hX_cone
    exact ⟨c • σ, h1, h2, hσ.1.posSemidef.smul hc, hP_smul c σ hc hσ.2⟩
  · rintro ⟨X, h1, h2, hX_psd, hPX⟩
    have hX0 := ne_zero_of_isDensityMatrix_le hρ h1
    have hc : 0 < X.trace.re := hX_psd.re_trace_pos_of_ne_zero hX0
    exact ⟨X, mem_freeCone_iff.mpr ⟨X.trace.re, hc.le, (X.trace.re)⁻¹ • X,
      ⟨isDensityMatrix_inv_re_trace_smul hX_psd hX0, hP_inv X.trace.re X hc hPX⟩,
      by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩, h1, h2⟩

private lemma projRobustness_eq_sInf_of_linearMap_eq {m : Type*} [Fintype m]
    (f : Matrix m m ℂ →ₗ[ℝ] Matrix m m ℂ) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness {σ : Matrix m m ℂ | σ.IsDensityMatrix ∧ f σ = σ} ρ =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X : Matrix m m ℂ, ρ ≤ X ∧ X ≤ γ • ρ ∧ X.PosSemidef ∧ f X = X} :=
  projRobustness_eq_sInf_of_pred
    (fun c X _ hX ↦ by rw [map_smul, hX]) (fun c X _ hX ↦ by rw [map_smul, hX]) hρ

private lemma freeProjRobustness_eq_sInf_freeCone {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : ∀ σ ∈ F, σ.IsDensityMatrix)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    freeProjRobustness F ρ =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X ∈ freeCone F, X - ρ ∈ freeCone F ∧ X ≤ γ • ρ} := by
  rw [freeProjRobustness_eq_sInf hF hρ]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨σ, hσ, lam, mu, hlam, hmu, hr, hdiff, hle⟩ ↦
    ⟨lam * mu, mul_nonneg hlam hmu, hr, lam • σ,
      mem_freeCone_iff.mpr ⟨lam, hlam, σ, hσ, rfl⟩, hdiff, Matrix.le_iff.mpr
        (by have h' := (Matrix.le_iff.mp hle).smul hlam; rwa [smul_sub, smul_smul] at h')⟩,
    fun ⟨γ, hγ, hr, X, hX_cone, hdiff, hle⟩ ↦ ?_⟩
  obtain ⟨lam, hlam, σ, hσ, rfl⟩ := mem_freeCone_iff.mp hX_cone
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam fun h0 ↦ ne_zero_of_isDensityMatrix_le hρ
    (by simpa [← h0] using Matrix.le_iff.mpr (freeCone_posSemidef hF hdiff)) rfl
  exact ⟨σ, hσ, lam, lam⁻¹ * γ, hlam_pos.le, mul_nonneg (inv_nonneg.mpr hlam_pos.le) hγ,
    hr.trans (congrArg ENNReal.ofReal (by rw [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul])),
    hdiff, Matrix.le_iff.mpr (by
      have h' := (Matrix.le_iff.mp hle).smul (inv_nonneg.mpr hlam_pos.le)
      rwa [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul] at h')⟩

end ComputabilityHelpers

section CoherenceAndImaginarity

/-- Completely dephasing channel `Δ(X) = diag(X)` in the standard basis. -/
def dephaseMatrix {m : Type*} [DecidableEq m] (X : Matrix m m ℂ) : Matrix m m ℂ :=
  Matrix.diagonal X.diag

/-- Definitional unfolding of `dephaseMatrix`. -/
theorem dephaseMatrix_def {m : Type*} [DecidableEq m] (X : Matrix m m ℂ) :
    dephaseMatrix X = Matrix.diagonal X.diag := rfl

/-- Entrywise evaluation of `dephaseMatrix`. -/
@[simp, grind =]
theorem dephaseMatrix_apply {m : Type*} [DecidableEq m] (X : Matrix m m ℂ) (i j : m) :
    dephaseMatrix X i j = if i = j then X i i else 0 := by
  simp [dephaseMatrix_def, Matrix.diagonal_apply]

private def dephaseLin (m : Type*) [DecidableEq m] : Matrix m m ℂ →ₗ[ℝ] Matrix m m ℂ :=
  ⟨⟨dephaseMatrix, fun _ _ ↦ by ext i j; by_cases h : i = j <;> simp [dephaseMatrix, h]⟩,
    fun _ _ ↦ by ext i j; by_cases h : i = j <;> simp [dephaseMatrix, h, Complex.real_smul]⟩

/-- Set of incoherent (diagonal) density matrices in a fixed basis. -/
def coherenceFreeStates (m : Type*) [Fintype m] [DecidableEq m] : Set (Matrix m m ℂ) :=
  {σ | σ.IsDensityMatrix ∧ dephaseMatrix σ = σ}

/-- Membership characterization for `coherenceFreeStates`. -/
@[simp, grind =]
theorem mem_coherenceFreeStates_iff {m : Type*} [Fintype m] [DecidableEq m]
    {σ : Matrix m m ℂ} :
    σ ∈ coherenceFreeStates m ↔ σ.IsDensityMatrix ∧ dephaseMatrix σ = σ := Iff.rfl

/-- The set of incoherent states forms an affine resource set. -/
theorem isAffineResourceSet_coherenceFreeStates (m : Type*) [Fintype m] [DecidableEq m] :
    IsAffineResourceSet (coherenceFreeStates m) :=
  isAffineResourceSet_of_linearMap_eq (dephaseLin m)

/-- Semidefinite programming characterization of projective robustness for quantum coherence
(Eq. 26). -/
theorem projRobustness_coherence_eq_sInf {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness (coherenceFreeStates m) ρ =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X : Matrix m m ℂ, ρ ≤ X ∧ X ≤ γ • ρ ∧ X.PosSemidef ∧ dephaseMatrix X = X} :=
  projRobustness_eq_sInf_of_linearMap_eq (dephaseLin m) hρ

/-- Entrywise real-part map `X ↦ Re X` on complex matrices. -/
def entrywiseReMatrix {m : Type*} (X : Matrix m m ℂ) : Matrix m m ℂ :=
  X.map (fun z ↦ (z.re : ℂ))

/-- Definitional unfolding of `entrywiseReMatrix`. -/
theorem entrywiseReMatrix_def {m : Type*} (X : Matrix m m ℂ) :
    entrywiseReMatrix X = X.map (fun z ↦ (z.re : ℂ)) := rfl

/-- Entrywise evaluation of `entrywiseReMatrix`. -/
@[simp, grind =]
theorem entrywiseReMatrix_apply {m : Type*} (X : Matrix m m ℂ) (i j : m) :
    entrywiseReMatrix X i j = ((X i j).re : ℂ) := rfl

private def entrywiseReLin (m : Type*) : Matrix m m ℂ →ₗ[ℝ] Matrix m m ℂ :=
  ⟨⟨entrywiseReMatrix, fun _ _ ↦ by ext i j; simp [entrywiseReMatrix]⟩,
    fun _ _ ↦ by ext i j; simp [entrywiseReMatrix, Complex.real_smul]⟩

/-- Set of real-entry density matrices (free states in the resource theory of imaginarity). -/
def imaginarityFreeStates (m : Type*) [Fintype m] : Set (Matrix m m ℂ) :=
  {σ | σ.IsDensityMatrix ∧ entrywiseReMatrix σ = σ}

/-- Membership characterization for `imaginarityFreeStates`. -/
@[simp, grind =]
theorem mem_imaginarityFreeStates_iff {m : Type*} [Fintype m] {σ : Matrix m m ℂ} :
    σ ∈ imaginarityFreeStates m ↔ σ.IsDensityMatrix ∧ entrywiseReMatrix σ = σ := Iff.rfl

/-- The set of real-entry density matrices forms an affine resource set. -/
theorem isAffineResourceSet_imaginarityFreeStates (m : Type*) [Fintype m] :
    IsAffineResourceSet (imaginarityFreeStates m) :=
  isAffineResourceSet_of_linearMap_eq (entrywiseReLin m)

/-- Semidefinite programming characterization of projective robustness for imaginarity. -/
theorem projRobustness_imaginarity_eq_sInf {m : Type*} [Fintype m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness (imaginarityFreeStates m) ρ =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X : Matrix m m ℂ, ρ ≤ X ∧ X ≤ γ • ρ ∧ X.PosSemidef ∧ entrywiseReMatrix X = X} :=
  projRobustness_eq_sInf_of_linearMap_eq (entrywiseReLin m) hρ

end CoherenceAndImaginarity

section SingletonAndPPT

/-- Any singleton `{σ₀}` of a density matrix `σ₀` forms an affine resource set (as in the
resource theories of athermality and purity). -/
theorem isAffineResourceSet_singleton {m : Type*} [Fintype m]
    {σ₀ : Matrix m m ℂ} (hσ₀ : σ₀.IsDensityMatrix) :
    IsAffineResourceSet ({σ₀} : Set (Matrix m m ℂ)) := by
  rw [show ({σ₀} : Set (Matrix m m ℂ)) = {σ | σ.IsDensityMatrix ∧ σ ∈ Submodule.span ℝ {σ₀}} by
    ext σ; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by rw [h]; exact ⟨hσ₀, Submodule.subset_span (Set.mem_singleton σ₀)⟩,
      fun ⟨hσ, hspan⟩ ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    rw [Complex.ofReal_eq_one.mp (by
      simpa [Matrix.trace_smul, Complex.real_smul, hσ₀.trace] using hσ.trace : (c : ℂ) = 1),
      one_smul]]
  exact isAffineResourceSet_of_submodule _

/-- Semidefinite programming characterization of projective robustness for a singleton free
state `{σ₀}`. -/
theorem projRobustness_singleton_eq_sInf {m : Type*} [Fintype m]
    {σ₀ ρ : Matrix m m ℂ} (hσ₀ : σ₀.IsDensityMatrix) (hρ : ρ.IsDensityMatrix) :
    projRobustness ({σ₀} : Set (Matrix m m ℂ)) ρ =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ lam : ℝ, 0 ≤ lam ∧ ρ ≤ lam • σ₀ ∧ lam • σ₀ ≤ γ • ρ} := by
  rw [projRobustness_eq_sInf_freeCone (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hσ₀) hρ]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨X, hX, h1, h2⟩ ↦ let ⟨lam, hlam, _, hσ, hX_eq⟩ := mem_freeCone_iff.mp hX
      ⟨lam, hlam, hσ ▸ hX_eq ▸ h1, hσ ▸ hX_eq ▸ h2⟩,
     fun ⟨lam, hlam, h1, h2⟩ ↦ ⟨lam • σ₀, mem_freeCone_iff.mpr
      ⟨lam, hlam, σ₀, Set.mem_singleton σ₀, rfl⟩, h1, h2⟩⟩

/-- Semidefinite programming characterization of free projective robustness for a singleton free
state `{σ₀}`. -/
theorem freeProjRobustness_singleton_eq_sInf {m : Type*} [Fintype m]
    {σ₀ ρ : Matrix m m ℂ} (hσ₀ : σ₀.IsDensityMatrix) (hρ : ρ.IsDensityMatrix) :
    freeProjRobustness ({σ₀} : Set (Matrix m m ℂ)) ρ =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ lam c : ℝ, 0 ≤ lam ∧ 0 ≤ c ∧ lam • σ₀ - ρ = c • σ₀ ∧ lam • σ₀ ≤ γ • ρ} := by
  rw [freeProjRobustness_eq_sInf_freeCone (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hσ₀) hρ]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨X, hX, hdiff, hle⟩ ↦
      let ⟨lam, hlam, _, hσ, hX_eq⟩ := mem_freeCone_iff.mp hX
      let ⟨c, hc, _, hτ, hdiff_eq⟩ := mem_freeCone_iff.mp hdiff
      ⟨lam, c, hlam, hc,
        by simpa only [hX_eq, Set.mem_singleton_iff.mp hσ, Set.mem_singleton_iff.mp hτ]
          using hdiff_eq,
        by simpa only [hX_eq, Set.mem_singleton_iff.mp hσ] using hle⟩,
     fun ⟨lam, c, hlam, hc, hdiff_eq, hle⟩ ↦ ⟨lam • σ₀,
      mem_freeCone_iff.mpr ⟨lam, hlam, σ₀, Set.mem_singleton σ₀, rfl⟩,
      mem_freeCone_iff.mpr ⟨c, hc, σ₀, Set.mem_singleton σ₀, hdiff_eq⟩, hle⟩⟩

/-- Partial transposition `X^Γ` on bipartite matrices `Matrix (m₁ × m₂) (m₁ × m₂) ℂ`. -/
def partialTranspose {m₁ m₂ : Type*} (X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    Matrix (m₁ × m₂) (m₁ × m₂) ℂ :=
  fun p q ↦ X (p.1, q.2) (q.1, p.2)

/-- Definitional unfolding of `partialTranspose`. -/
theorem partialTranspose_def {m₁ m₂ : Type*} (X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    partialTranspose X = fun p q ↦ X (p.1, q.2) (q.1, p.2) := rfl

/-- Entrywise evaluation of `partialTranspose`. -/
@[simp, grind =]
theorem partialTranspose_apply {m₁ m₂ : Type*} (X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ)
    (p q : m₁ × m₂) :
    partialTranspose X p q = X (p.1, q.2) (q.1, p.2) := rfl

private def partialTransposeLin (m₁ m₂ : Type*) :
    Matrix (m₁ × m₂) (m₁ × m₂) ℂ →ₗ[ℝ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ where
  toFun := partialTranspose
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma partialTransposeLin_apply {m₁ m₂ : Type*} (X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    partialTransposeLin m₁ m₂ X = partialTranspose X := rfl

private lemma partialTranspose_smul {m₁ m₂ : Type*} (c : ℝ)
    (X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    partialTranspose (c • X) = c • partialTranspose X :=
  (partialTransposeLin m₁ m₂).map_smul c X

private lemma partialTranspose_one {m₁ m₂ : Type*} [DecidableEq m₁] [DecidableEq m₂] :
    partialTranspose (1 : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [partialTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2, eq_comm]

/-- Set of bipartite density matrices with positive partial transpose (PPT states). -/
def pptFreeStates (m₁ m₂ : Type*) [Fintype m₁] [Fintype m₂] :
    Set (Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :=
  {σ | σ.IsDensityMatrix ∧ (partialTranspose σ).PosSemidef}

/-- Membership characterization for `pptFreeStates`. -/
@[simp, grind =]
theorem mem_pptFreeStates_iff {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {σ : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} :
    σ ∈ pptFreeStates m₁ m₂ ↔ σ.IsDensityMatrix ∧ (partialTranspose σ).PosSemidef := Iff.rfl

/-- The set of positive partial transpose (PPT) states forms a convex resource set. -/
theorem isConvexResourceSet_pptFreeStates (m₁ m₂ : Type*) [Fintype m₁] [Fintype m₂] :
    IsConvexResourceSet (pptFreeStates m₁ m₂) := by
  rw [isConvexResourceSet_iff, isResourceSet_iff]
  refine ⟨⟨fun _ h ↦ h.1, (isCompact_setOf_isDensityMatrix (m₁ × m₂)).isClosed.inter
    (isClosed_setOfPred_posSemidef.preimage
      (LinearMap.continuous_of_finiteDimensional (partialTransposeLin m₁ m₂)))⟩, ?_⟩
  rintro σ₁ ⟨h₁_dm, h₁_pt⟩ σ₂ ⟨h₂_dm, h₂_pt⟩ a b ha hb hab
  exact ⟨isConvex_setOf_isDensityMatrix h₁_dm h₂_dm ha hb hab, by
    rw [← partialTransposeLin_apply, map_add, map_smul, map_smul,
      partialTransposeLin_apply, partialTransposeLin_apply]
    exact (h₁_pt.smul ha).add (h₂_pt.smul hb)⟩

private lemma pptFreeStates_nonempty_of_isDensityMatrix {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {ρ : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hρ : ρ.IsDensityMatrix) :
    (pptFreeStates m₁ m₂).Nonempty := by
  classical
  have hω₀_dm := isDensityMatrix_inv_card_smul_one (nonempty_of_isDensityMatrix hρ)
  exact ⟨_, hω₀_dm, by rw [partialTranspose_smul, partialTranspose_one]; exact hω₀_dm.posSemidef⟩

private lemma mem_freeCone_ppt_of_posSemidef {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (hne : (pptFreeStates m₁ m₂).Nonempty) {Y : Matrix (m₁ × m₂) (m₁ × m₂) ℂ}
    (hY : Y.PosSemidef) (hY_pt : (partialTranspose Y).PosSemidef) :
    Y ∈ freeCone (pptFreeStates m₁ m₂) := by
  by_cases hY0 : Y = 0
  · subst hY0; exact zero_mem_freeCone hne
  · have hc : 0 < Y.trace.re := hY.re_trace_pos_of_ne_zero hY0
    exact mem_freeCone_iff.mpr ⟨Y.trace.re, hc.le, (Y.trace.re)⁻¹ • Y,
      ⟨isDensityMatrix_inv_re_trace_smul hY hY0,
        by rw [partialTranspose_smul]; exact hY_pt.smul (inv_nonneg.mpr hc.le)⟩,
      by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩

/-- Semidefinite programming characterization of projective robustness for PPT states (Eq. 27). -/
theorem projRobustness_ppt_eq_sInf {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {ρ : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness (pptFreeStates m₁ m₂) ρ =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ,
          ρ ≤ X ∧ X ≤ γ • ρ ∧ X.PosSemidef ∧ (partialTranspose X).PosSemidef} :=
  projRobustness_eq_sInf_of_pred
    (fun c X hc hX ↦ by rw [partialTranspose_smul]; exact hX.smul hc)
    (fun c X hc hX ↦ by rw [partialTranspose_smul]; exact hX.smul (inv_nonneg.mpr hc.le))
    hρ

/-- Semidefinite programming characterization of free projective robustness for PPT states
(Eq. 28). -/
theorem freeProjRobustness_ppt_eq_sInf {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {ρ : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hρ : ρ.IsDensityMatrix) :
    freeProjRobustness (pptFreeStates m₁ m₂) ρ =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ,
          ρ ≤ X ∧ X ≤ γ • ρ ∧ partialTranspose ρ ≤ partialTranspose X ∧
          X.PosSemidef ∧ (partialTranspose X).PosSemidef} := by
  have hF : ∀ σ ∈ pptFreeStates m₁ m₂, σ.IsDensityMatrix := fun _ h ↦ h.1
  rw [freeProjRobustness_eq_sInf_freeCone hF hρ]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨X, hX_cone, hdiff_cone, hle⟩
    obtain ⟨c, hc, σ, hσ, rfl⟩ := mem_freeCone_iff.mp hX_cone
    obtain ⟨d, hd, τ, hτ, hdiff_eq⟩ := mem_freeCone_iff.mp hdiff_cone
    exact ⟨c • σ, Matrix.le_iff.mpr (freeCone_posSemidef hF hdiff_cone), hle, by
      rw [Matrix.le_iff, show partialTranspose (c • σ) - partialTranspose ρ =
        d • partialTranspose τ by rw [← partialTransposeLin_apply (c • σ),
          ← partialTransposeLin_apply ρ, ← map_sub, hdiff_eq, map_smul, partialTransposeLin_apply]]
      exact hτ.2.smul hd, freeCone_posSemidef hF hX_cone,
      by rw [partialTranspose_smul]; exact hσ.2.smul hc⟩
  · rintro ⟨X, h1, h2, hpt, hX_psd, hX_pt⟩
    have hne := pptFreeStates_nonempty_of_isDensityMatrix hρ
    exact ⟨X, mem_freeCone_ppt_of_posSemidef hne hX_psd hX_pt,
      mem_freeCone_ppt_of_posSemidef hne (Matrix.le_iff.mp h1) (Matrix.le_iff.mp hpt), h2⟩

end SingletonAndPPT

/-! ### 2. State Overlap `stateOverlap` and Affine Overlap `affineOverlap` -/

section Overlaps

private def hermTraceInnerLeftLin {m : Type*} [Fintype m] (A : Matrix m m ℂ) :
    Matrix m m ℂ →ₗ[ℝ] ℝ :=
  ⟨⟨fun B ↦ Matrix.hermTraceInner A B, Matrix.hermTraceInner_add_right A⟩,
    fun r B ↦ Matrix.hermTraceInner_smul_right r A B⟩

private def hermTraceInnerRightLin {m : Type*} [Fintype m] (B : Matrix m m ℂ) :
    Matrix m m ℂ →ₗ[ℝ] ℝ :=
  ⟨⟨fun A ↦ Matrix.hermTraceInner A B, fun A₁ A₂ ↦ Matrix.hermTraceInner_add_left A₁ A₂ B⟩,
    fun r A ↦ Matrix.hermTraceInner_smul_left r A B⟩

/-- State overlap `V_F(ρ) = sup_{σ ∈ F} Re Tr(Π_ρ σ)` with the support projection of `ρ`
(Eq. 48; reduces to `F_F(φ)` of Eq. 38 on pure states). -/
noncomputable def stateOverlap {m : Type*} [Fintype m] [DecidableEq m]
    (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) : ℝ≥0∞ :=
  ⨆ σ ∈ F, ENNReal.ofReal (Matrix.hermTraceInner (suppProj ρ) σ)

/-- Definitional unfolding of `stateOverlap`. -/
theorem stateOverlap_def {m : Type*} [Fintype m] [DecidableEq m]
    (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) :
    stateOverlap F ρ = ⨆ σ ∈ F, ENNReal.ofReal (Matrix.hermTraceInner (suppProj ρ) σ) := rfl

private lemma stateOverlap_le_iff {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} {ρ : Matrix m m ℂ} {a : ℝ≥0∞} :
    stateOverlap F ρ ≤ a ↔
      ∀ σ ∈ F, ENNReal.ofReal (Matrix.hermTraceInner (suppProj ρ) σ) ≤ a :=
  iSup₂_le_iff

private lemma hermTraceInner_suppProj_le_stateOverlap {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} {ρ σ : Matrix m m ℂ} (hσ : σ ∈ F) :
    ENNReal.ofReal (Matrix.hermTraceInner (suppProj ρ) σ) ≤ stateOverlap F ρ :=
  le_iSup_of_le σ (le_iSup (fun _ : σ ∈ F ↦ _) hσ)

/-- Whenever `F` consists of density matrices, `stateOverlap F ρ ≤ 1`. -/
theorem stateOverlap_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : ∀ σ ∈ F, σ.IsDensityMatrix) (ρ : Matrix m m ℂ) :
    stateOverlap F ρ ≤ 1 :=
  stateOverlap_le_iff.mpr fun σ hσ ↦
    ENNReal.ofReal_le_one.mpr (hermTraceInner_suppProj_le_one ρ (hF σ hσ))

private lemma stateOverlap_eq_one_of_inner {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : ∀ σ ∈ F, σ.IsDensityMatrix)
    {ρ σ : Matrix m m ℂ} (hσ : σ ∈ F) (hinner : Matrix.hermTraceInner (suppProj ρ) σ = 1) :
    stateOverlap F ρ = 1 :=
  le_antisymm (stateOverlap_le_one hF ρ)
    (by simpa [hinner] using hermTraceInner_suppProj_le_stateOverlap (ρ := ρ) hσ)

/-- Attainment of `stateOverlap F ρ` over a nonempty closed set `F` of density matrices. -/
theorem exists_stateOverlap_eq {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : ∀ σ ∈ F, σ.IsDensityMatrix)
    (hclosed : IsClosed F) (hne : F.Nonempty) (ρ : Matrix m m ℂ) :
    ∃ σ ∈ F, stateOverlap F ρ = ENNReal.ofReal (Matrix.hermTraceInner (suppProj ρ) σ) := by
  obtain ⟨σ, hσ, hmax⟩ := (isCompact_of_isClosed_subset_isDensityMatrix hF hclosed).exists_isMaxOn
    hne (ENNReal.continuous_ofReal.comp
      (LinearMap.continuous_of_finiteDimensional (hermTraceInnerLeftLin (suppProj ρ)))).continuousOn
  exact ⟨σ, hσ, le_antisymm (stateOverlap_le_iff.mpr fun _ hτ ↦ hmax hτ)
    (hermTraceInner_suppProj_le_stateOverlap hσ)⟩

/-- On a pure state `φ`, `stateOverlap F φ` equals `F_F(φ) = sup_{σ ∈ F} Re Tr(φ σ)` (Eq. 38). -/
theorem stateOverlap_pureState {m : Type*} [Fintype m] [DecidableEq m]
    (F : Set (Matrix m m ℂ)) {φ : Matrix m m ℂ} (hφ : IsPureState φ) :
    stateOverlap F φ = ⨆ σ ∈ F, ENNReal.ofReal (Matrix.hermTraceInner φ σ) :=
  by rw [stateOverlap_def, hφ.suppProj_eq]

private lemma eq_pureState_of_mul_eq {m : Type*} [Fintype m]
    {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) {σ : Matrix m m ℂ}
    (hσ : σ.IsDensityMatrix) (hmul : pureState ψ * σ = σ) :
    σ = pureState ψ := by
  have hmul_right : σ * pureState ψ = σ := by
    have h := congrArg Matrix.conjTranspose hmul
    rwa [Matrix.conjTranspose_mul, hσ.isHermitian.eq, (pureState_posSemidef ψ).isHermitian.eq] at h
  have hsandwich : pureState ψ * σ * pureState ψ = (σ * pureState ψ).trace • pureState ψ := by
    ext i j; simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.trace, Matrix.diag_apply]
    conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by
      conv_rhs => rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  have heq : σ = (σ * pureState ψ).trace • pureState ψ := by rw [← hsandwich, hmul, hmul_right]
  have htr : (σ * pureState ψ).trace = 1 := by
    have h := congrArg Matrix.trace heq
    rw [hσ.trace, Matrix.trace_smul, smul_eq_mul,
      (isDensityMatrix_pureState hψ).trace, mul_one] at h; exact h.symm
  rwa [htr, one_smul] at heq

/-- Any pure state `φ ∉ F` outside a resource set `F` has strictly sub-unit overlap
`stateOverlap F φ < 1`. -/
theorem stateOverlap_lt_one_of_isPureState_of_notMem {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F) {φ : Matrix m m ℂ}
    (hφ : IsPureState φ) (hnot : φ ∉ F) :
    stateOverlap F φ < 1 := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [stateOverlap_def]; simp
  · obtain ⟨σ, hσ, heq⟩ := exists_stateOverlap_eq hF.1 hF.2 hne φ
    refine lt_of_le_of_ne (stateOverlap_le_one hF.1 φ) fun h1 ↦ hnot ?_
    rw [heq, ENNReal.ofReal_eq_one] at h1
    have hmul := (suppProj_mul_eq_iff_ker_le hφ.posSemidef.isHermitian
      (hF.isDensityMatrix hσ).isHermitian).mpr
      ((hermTraceInner_suppProj_eq_one_iff hφ.isDensityMatrix (hF.isDensityMatrix hσ)).mp h1)
    rw [hφ.suppProj_eq] at hmul; obtain ⟨ψ, hψ, rfl⟩ := hφ
    exact (eq_pureState_of_mul_eq hψ (hF.isDensityMatrix hσ) hmul) ▸ hσ

private lemma suppProj_mul_suppProj_eq_iff_ker_le {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    suppProj σ * suppProj ρ = suppProj σ ↔
      LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker σ.mulVecLin := by
  have hcomm : suppProj σ * suppProj ρ = suppProj σ ↔ suppProj ρ * suppProj σ = suppProj σ := by
    constructor <;> intro h <;>
      · have hct := congrArg Matrix.conjTranspose h
        rwa [Matrix.conjTranspose_mul, (suppProj_isHermitian _).eq,
          (suppProj_isHermitian _).eq] at hct
  rw [hcomm, suppProj_mul_eq_iff_ker_le hρ.isHermitian (suppProj_isHermitian σ),
    show LinearMap.ker (suppProj σ).mulVecLin = LinearMap.ker σ.mulVecLin from
      le_antisymm (fun x hx ↦ by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
        rw [← mul_suppProj hσ.isHermitian, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero])
        ((suppProj_mul_eq_iff_ker_le hσ.isHermitian (suppProj_isHermitian σ)).mp
          (suppProj_mul_self σ))]

/-- Characterization of unit state overlap `stateOverlap F ρ = 1` by support inclusion
`suppProj σ * suppProj ρ = suppProj σ` for some `σ ∈ F` (line 1415). -/
theorem stateOverlap_eq_one_iff {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F) (hne : F.Nonempty)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    stateOverlap F ρ = 1 ↔ ∃ σ ∈ F, suppProj σ * suppProj ρ = suppProj σ := by
  constructor
  · intro h1; obtain ⟨σ, hσ, heq⟩ := exists_stateOverlap_eq hF.1 hF.2 hne ρ
    rw [heq, ENNReal.ofReal_eq_one] at h1
    exact ⟨σ, hσ, (suppProj_mul_suppProj_eq_iff_ker_le hρ (hF.isDensityMatrix hσ)).mpr
      ((hermTraceInner_suppProj_eq_one_iff hρ (hF.isDensityMatrix hσ)).mp h1)⟩
  · rintro ⟨σ, hσ, hsupp⟩
    exact stateOverlap_eq_one_of_inner hF.1 hσ
      ((hermTraceInner_suppProj_eq_one_iff hρ (hF.isDensityMatrix hσ)).mpr
        ((suppProj_mul_suppProj_eq_iff_ker_le hρ (hF.isDensityMatrix hσ)).mp hsupp))

/-- Characterization of unit state overlap `stateOverlap F ρ = 1` by strict positivity of the
resource weight `0 < weight F ρ` (line 1415). -/
theorem stateOverlap_eq_one_iff_zero_lt_weight {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F) (hne : F.Nonempty)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    stateOverlap F ρ = 1 ↔ 0 < weight F ρ := by
  refine ⟨fun h1 ↦ ?_, fun hw_pos ↦ ?_⟩
  · obtain ⟨σ, hσ, hsupp⟩ := (stateOverlap_eq_one_iff hF hne hρ).mp h1
    obtain ⟨c, hc, hle⟩ := (exists_pos_smul_ge_iff_ker_le hρ.posSemidef
      (hF.isDensityMatrix hσ).posSemidef).mpr
      ((suppProj_mul_suppProj_eq_iff_ker_le hρ (hF.isDensityMatrix hσ)).mp hsupp)
    exact (ENNReal.inv_pos.mpr
      ((rMax_le_of_le hc.le hle).trans_lt ENNReal.ofReal_lt_top).ne).trans_le
        (rMax_inv_le_weight hσ)
  · obtain ⟨σ, hσ, hw_eq⟩ := exists_weight_eq hF.1 hF.2 hne ρ
    rw [hw_eq, ENNReal.inv_pos] at hw_pos
    obtain ⟨c, hc_nn, _, hle⟩ := exists_le_of_rMax_lt_top (lt_top_iff_ne_top.mpr hw_pos)
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nn fun h0 ↦
      ne_zero_of_isDensityMatrix_le (hF.isDensityMatrix hσ) (by simpa [← h0] using hle) rfl
    exact stateOverlap_eq_one_of_inner hF.1 hσ
      ((hermTraceInner_suppProj_eq_one_iff hρ (hF.isDensityMatrix hσ)).mpr
        ((exists_pos_smul_ge_iff_ker_le hρ.posSemidef
          (hF.isDensityMatrix hσ).posSemidef).mp ⟨c, hc_pos, hle⟩))

/-- Affine overlap `V_{aff(F)}(ρ) = sup_{X ∈ aff(F)} Re Tr(Π_ρ X)` (Eq. 51). -/
noncomputable def affineOverlap {m : Type*} [Fintype m] [DecidableEq m]
    (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ X ∈ affineSpan ℝ F,
    r = ENNReal.ofReal (Matrix.hermTraceInner (suppProj ρ) X)}

/-- When `Re Tr(Π_ρ σ) = c` is constant across all `σ ∈ F` (with `F` nonempty),
`affineOverlap F ρ = ENNReal.ofReal c` (Eq. 51, first branch). -/
theorem affineOverlap_eq_of_forall_eq {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hne : F.Nonempty) (ρ : Matrix m m ℂ) (c : ℝ)
    (hc : ∀ σ ∈ F, Matrix.hermTraceInner (suppProj ρ) σ = c) :
    affineOverlap F ρ = ENNReal.ofReal c := by
  obtain ⟨σ₀, hσ₀⟩ := hne
  let f : Matrix m m ℂ →ₗ[ℝ] ℝ := hermTraceInnerLeftLin (suppProj ρ)
  have hsub : affineSpan ℝ F ≤ AffineSubspace.mk' σ₀ (LinearMap.ker f) :=
    affineSpan_le.mpr fun σ hσ ↦ by
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub]
      change Matrix.hermTraceInner (suppProj ρ) σ - Matrix.hermTraceInner (suppProj ρ) σ₀ = 0
      rw [hc σ hσ, hc σ₀ hσ₀, sub_self]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨σ₀, subset_affineSpan ℝ F hσ₀, by rw [hc σ₀ hσ₀]⟩)
  rintro _ ⟨X, hX, rfl⟩
  have hXQ := hsub hX
  rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero] at hXQ
  exact le_of_eq (congrArg ENNReal.ofReal ((hXQ : f X = f σ₀).trans (hc σ₀ hσ₀)))

private lemma sSup_eq_top_of_forall_ofReal_le {S : Set ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → ∃ x ∈ S, ENNReal.ofReal t ≤ x) :
    sSup S = ⊤ := by
  by_contra hne
  let t : ℝ := (sSup S).toReal + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  obtain ⟨x, hx, htx⟩ := h t ht
  exact not_lt_of_ge (htx.trans (le_sSup hx))
    ((ENNReal.ofReal_toReal hne) ▸ (ENNReal.ofReal_lt_ofReal_iff ht).mpr (lt_add_one _))

/-- When `σ ↦ Re Tr(Π_ρ σ)` is not constant on `F`, `affineOverlap F ρ = ⊤` (Eq. 51, second
branch). -/
theorem affineOverlap_eq_top_of_not_const {m : Type*} [Fintype m] [DecidableEq m]
    (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ)
    (hnot : ¬ ∃ c : ℝ, ∀ σ ∈ F, Matrix.hermTraceInner (suppProj ρ) σ = c) :
    affineOverlap F ρ = ⊤ := by
  obtain ⟨σ₁, hσ₁⟩ : F.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl; exact hnot ⟨0, fun _ h ↦ False.elim h⟩
  obtain ⟨σ₂, hσ₂, hne_val⟩ : ∃ σ₂ ∈ F, Matrix.hermTraceInner (suppProj ρ) σ₂ ≠
      Matrix.hermTraceInner (suppProj ρ) σ₁ := by
    by_contra! hall; exact hnot ⟨Matrix.hermTraceInner (suppProj ρ) σ₁, hall⟩
  let f : Matrix m m ℂ →ₗ[ℝ] ℝ := hermTraceInnerLeftLin (suppProj ρ)
  obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hlt_Z⟩ : ∃ Z₁ ∈ F, ∃ Z₂ ∈ F, f Z₂ < f Z₁ := by
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact ⟨σ₁, hσ₁, σ₂, hσ₂, hlt⟩
    · exact ⟨σ₂, hσ₂, σ₁, hσ₁, hgt⟩
  refine sSup_eq_top_of_forall_ofReal_le fun M _ ↦ ?_
  let t : ℝ := (M - f Z₁) / (f Z₂ - f Z₁)
  exact ⟨ENNReal.ofReal M, ⟨AffineMap.lineMap Z₁ Z₂ t, AffineMap.lineMap_mem
    (Q := affineSpan ℝ F) t (subset_affineSpan ℝ F hZ₁) (subset_affineSpan ℝ F hZ₂),
    congrArg ENNReal.ofReal (by
      change M = f (AffineMap.lineMap Z₁ Z₂ t)
      rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc M = f Z₁ + (M - f Z₁) := by ring
        _ = f Z₁ + t * (f Z₂ - f Z₁) := by
          dsimp only [t]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_Z.ne)]
        _ = (1 - t) * f Z₁ + t * f Z₂ := by ring)⟩, le_rfl⟩

end Overlaps

/-! ### 3. Conic Dual SDP of Robustness and Golden-State Identity -/

section RobustnessDuality

/-- Weak lower bound `(robustness F φ)⁻¹ ≤ stateOverlap F φ` for any pure state `φ`. -/
theorem inv_robustness_le_stateOverlap_of_isPureState {m : Type*} [Fintype m] [DecidableEq m]
    (F : Set (Matrix m m ℂ)) {φ : Matrix m m ℂ} (hφ : IsPureState φ) :
    (robustness F φ)⁻¹ ≤ stateOverlap F φ := by
  rw [ENNReal.inv_le_iff_inv_le, le_robustness_iff]
  intro σ hσ; rw [ENNReal.inv_le_iff_inv_le]
  rcases eq_or_lt_of_le (le_top : rMax φ σ ≤ ⊤) with htop | hlt
  · rw [htop, ENNReal.inv_top]; exact bot_le
  · obtain ⟨c, hc_nn, hceq, hle⟩ := exists_le_of_rMax_lt_top hlt
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nn fun h0 ↦
      ne_zero_of_isDensityMatrix_le hφ.isDensityMatrix (by simpa [← h0] using hle) rfl
    have hinner_nn := hφ.posSemidef.hermTraceInner_nonneg (Matrix.le_iff.mp hle)
    have hre : φ.trace.re = 1 := hφ.isDensityMatrix.re_trace
    rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_smul_right] at hinner_nn
    nth_rw 2 [Matrix.hermTraceInner_def] at hinner_nn
    rw [hφ.mul_self, hre] at hinner_nn
    rw [← hceq, ← ENNReal.ofReal_inv_of_pos hc_pos]
    exact (ENNReal.ofReal_le_ofReal (by
      rw [hφ.suppProj_eq, inv_le_iff_one_le_mul₀ hc_pos]; linarith)).trans
        (hermTraceInner_suppProj_le_stateOverlap hσ)

private lemma toENNReal_sInf_real_eq_sInf_ofReal {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x) :
    (sInf ((fun x : ℝ ↦ (x : EReal)) '' S)).toENNReal =
      sInf {r : ℝ≥0∞ | ∃ x ∈ S, r = ENNReal.ofReal x} := by
  have hp_coe : ((sInf ((fun x : ℝ ↦ (x : EReal)) '' S)).toENNReal : EReal) =
      sInf ((fun x : ℝ ↦ (x : EReal)) '' S) :=
    EReal.coe_toENNReal (le_sInf <| by rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_nonneg.mpr (hS x hx))
  refine le_antisymm (le_sInf <| by
    rintro _ ⟨x, hx, rfl⟩
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, hp_coe, EReal.coe_ennreal_ofReal,
      max_eq_left (hS x hx)]
    exact sInf_le ⟨x, hx, rfl⟩) (by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, hp_coe]
    refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
    have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (sInf_le (s := {r | ∃ x ∈ S,
      r = ENNReal.ofReal x}) ⟨x, hx, rfl⟩)
    rwa [EReal.coe_ennreal_ofReal, max_eq_left (hS x hx)] at h1)

private lemma toENNReal_sSup_real_eq_sSup_ofReal {T : Set ℝ} (hT : ∃ x₀ ∈ T, 0 ≤ x₀) :
    (sSup ((fun x : ℝ ↦ (x : EReal)) '' T)).toENNReal =
      sSup {r : ℝ≥0∞ | ∃ x ∈ T, r = ENNReal.ofReal x} := by
  let r : ℝ≥0∞ := sSup {r : ℝ≥0∞ | ∃ x ∈ T, r = ENNReal.ofReal x}
  change (sSup ((fun x : ℝ ↦ (x : EReal)) '' T)).toENNReal = r
  have hd_coe : ((sSup ((fun x : ℝ ↦ (x : EReal)) '' T)).toENNReal : EReal) =
      sSup ((fun x : ℝ ↦ (x : EReal)) '' T) := EReal.coe_toENNReal (by
    obtain ⟨x₀, hx₀, hx₀_nn⟩ := hT
    exact (EReal.coe_nonneg.mpr hx₀_nn).trans (le_sSup ⟨x₀, hx₀, rfl⟩))
  refine le_antisymm (by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, hd_coe]
    refine sSup_le ?_; rintro _ ⟨x, hx, rfl⟩
    calc (x : EReal) ≤ ((max x 0 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (le_max_left x 0)
      _ = (ENNReal.ofReal x : EReal) := EReal.coe_ennreal_ofReal.symm
      _ ≤ (r : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_sSup ⟨x, hx, rfl⟩))
    (sSup_le <| by
      rintro _ ⟨x, hx, rfl⟩
      rw [← EReal.real_coe_toENNReal x]; exact EReal.toENNReal_le_toENNReal (le_sSup ⟨x, hx, rfl⟩))

private def freeProperCone {m : Type*} [Fintype m] {F : Set (Matrix m m ℂ)}
    (hF : IsConvexResourceSet F) (hne : F.Nonempty) :
    ProperCone ℝ (Matrix.HermFrobenius m) where
  carrier := {X | X.toMatrix ∈ freeCone F}
  add_mem' hX hY := add_mem_freeCone hF.convex hX hY
  zero_mem' := zero_mem_freeCone hne
  smul_mem' c _ hX := smul_mem_freeCone c.2 hX
  isClosed' := (isClosed_freeCone hF.toIsResourceSet.1 hF.toIsResourceSet.2).preimage
    Matrix.HermFrobenius.continuous_toMatrix

private lemma robustness_eq_sSup_dual_of_nonempty {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F) (hne : F.Nonempty)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    robustness F ρ =
      sSup {r : ℝ≥0∞ | ∃ W : Matrix m m ℂ, W.PosSemidef ∧
        (∀ σ ∈ F, Matrix.hermTraceInner W σ ≤ 1) ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner W ρ)} := by
  classical
  have hF_dm : ∀ σ ∈ F, σ.IsDensityMatrix := hF.toIsResourceSet.1
  let H := Matrix.HermFrobenius m; let E := WithLp 2 (H × H)
  let K_F : ProperCone ℝ H := freeProperCone hF hne
  let K : ProperCone ℝ E := K_F.prodLp (ProperCone.hermPsdCone m)
  let A : E →L[ℝ] H := WithLp.fstL 2 ℝ H H - WithLp.sndL 2 ℝ H H
  let I_H : H := Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
  let c_vec : E := WithLp.toLp 2 (I_H, 0)
  let b_vec : H := Matrix.HermFrobenius.ofIsHermitian ρ hρ.isHermitian
  have hslack : ∀ Y : H, c_vec - A.adjoint Y = WithLp.toLp 2 (I_H - Y, Y) := fun Y ↦ by
    rw [show A.adjoint Y = WithLp.toLp 2 (Y, -Y) by
      apply ext_inner_left ℝ; intro z; rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℝ (z.fst - z.snd) Y = inner ℝ z (WithLp.toLp 2 (Y, -Y))
      rw [WithLp.prod_inner_apply, inner_sub_left, inner_neg_right, sub_eq_add_neg]; rfl]
    exact (WithLp.equiv 2 (H × H)).injective (Prod.ext rfl (by change (0 : H) - -Y = Y; abel))
  have hSlater : K.HasDualSlater A c_vec := ⟨(1 / 2 : ℝ) • I_H, by
    rw [hslack, ProperCone.innerDual_prodLp, ProperCone.mem_interior_prodLp_iff,
      ProperCone.innerDual_hermPsdCone, show I_H - (1 / 2 : ℝ) • I_H = (1 / 2 : ℝ) • I_H by
        nth_rw 1 [← one_smul ℝ I_H]; rw [← sub_smul]; norm_num]
    have hhalf_int : (1 / 2 : ℝ) • I_H ∈ interior (ProperCone.hermPsdCone m : Set H) :=
      ProperCone.mem_interior_hermPsdCone_iff.mpr (Matrix.PosDef.one.smul (by norm_num))
    exact ⟨interior_mono (t := (ProperCone.innerDual (K_F : Set H) : Set H))
      (fun Y hY X hX ↦ ProperCone.inner_nonneg_of_mem_hermPsdCone (freeCone_posSemidef hF_dm hX) hY)
      hhalf_int, hhalf_int⟩⟩
  have hinner_c : ∀ {c : ℝ} {σ : Matrix m m ℂ}, σ ∈ F →
      ∀ {X S : H}, X.toMatrix = c • σ → inner ℝ c_vec (WithLp.toLp 2 (X, S)) = c := by
    intro c σ hσ X S hX_eq; have hre : σ.trace.re = 1 := (hF_dm σ hσ).re_trace
    change inner ℝ (WithLp.toLp 2 (I_H, (0 : H))) (WithLp.toLp 2 (X, S)) = c
    rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, inner_zero_left, add_zero,
      Matrix.HermFrobenius.inner_eq_re_trace_mul]
    change (1 * X.toMatrix).trace.re = c
    rw [Matrix.one_mul, hX_eq, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
      hre, mul_one]
  have hinner_b : ∀ Y : H, inner ℝ b_vec Y = Matrix.hermTraceInner Y.toMatrix ρ := fun Y ↦ by
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def,
      Matrix.hermTraceInner_comm]; rfl
  let P_set : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∃ σ ∈ F, ρ ≤ c • σ}
  have hP_img : (fun x : E ↦ (inner ℝ c_vec x : EReal)) '' K.primalFeasible A b_vec =
      (fun c : ℝ ↦ (c : EReal)) '' P_set := by
    ext v; simp only [Set.mem_image]
    refine ⟨fun ⟨z, ⟨hzK, hzA⟩, hv⟩ ↦ ?_, fun ⟨c, ⟨hc, σ, hσ, hle⟩, hv⟩ ↦ ?_⟩
    · have hdiff : z.fst.toMatrix - z.snd.toMatrix = ρ :=
        congrArg Matrix.HermFrobenius.toMatrix hzA
      obtain ⟨c', hc', σ, hσ, hX_eq⟩ := mem_freeCone_iff.mp hzK.1
      exact ⟨c', ⟨hc', σ, hσ, by
        rw [Matrix.le_iff, ← hX_eq, show z.fst.toMatrix - ρ = z.snd.toMatrix by
          rw [← hdiff]; abel]; exact hzK.2⟩,
        (congrArg ((↑) : ℝ → EReal) (hinner_c hσ hX_eq (S := z.snd)).symm).trans hv⟩
    · exact ⟨WithLp.toLp 2 (Matrix.HermFrobenius.ofIsHermitian (c • σ)
          ((hF_dm σ hσ).posSemidef.smul hc).isHermitian,
        Matrix.HermFrobenius.ofIsHermitian (c • σ - ρ) (Matrix.le_iff.mp hle).isHermitian),
        ⟨⟨mem_freeCone_iff.mpr ⟨c, hc, σ, hσ, rfl⟩, Matrix.le_iff.mp hle⟩,
          Matrix.HermFrobenius.toMatrix_injective (by change c • σ - (c • σ - ρ) = ρ; abel)⟩,
        (congrArg ((↑) : ℝ → EReal) (hinner_c hσ rfl)).trans hv⟩
  let T_set : Set ℝ :=
    {x : ℝ | ∃ W : Matrix m m ℂ, W.PosSemidef ∧
      (∀ σ ∈ F, Matrix.hermTraceInner W σ ≤ 1) ∧ x = Matrix.hermTraceInner W ρ}
  have hT_img : (fun y : H ↦ (inner ℝ b_vec y : EReal)) '' K.dualFeasible A c_vec =
      (fun x : ℝ ↦ (x : EReal)) '' T_set := by
    have hdm : ∀ Y : H, Y ∈ K.dualFeasible A c_vec ↔
        Y.toMatrix.PosSemidef ∧ ∀ σ ∈ F, Matrix.hermTraceInner Y.toMatrix σ ≤ 1 := fun Y ↦ by
      have hpair_eq : ∀ {c : ℝ} {σ : Matrix m m ℂ} (hσ : σ ∈ F) (X : H), X.toMatrix = c • σ →
          inner ℝ X (I_H - Y) = c * (1 - Matrix.hermTraceInner Y.toMatrix σ) := by
        intro c σ hσ X hX_eq; have hre : σ.trace.re = 1 := (hF_dm σ hσ).re_trace
        rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]
        change Matrix.hermTraceInner X.toMatrix (1 - Y.toMatrix) = _
        rw [hX_eq, Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_sub_right,
          Matrix.hermTraceInner_def, Matrix.mul_one, hre, Matrix.hermTraceInner_comm]
      rw [ProperCone.mem_dualFeasible_iff, hslack, ProperCone.innerDual_prodLp,
        ProperCone.mem_prodLp_iff, ProperCone.innerDual_hermPsdCone,
        ProperCone.mem_hermPsdCone_iff, ProperCone.mem_innerDual]
      refine and_comm.trans (and_congr_right fun _ ↦ ⟨fun h σ hσ ↦ ?_, fun h X hX ↦ ?_⟩)
      · let Xσ : H := Matrix.HermFrobenius.ofIsHermitian σ (hF_dm σ hσ).isHermitian
        have h0 : 0 ≤ inner ℝ Xσ (I_H - Y) := h (x := Xσ) (subset_freeCone F hσ)
        rw [hpair_eq hσ Xσ (one_smul ℝ σ).symm] at h0; linarith
      · obtain ⟨c, hc, σ, hσ, hX_eq⟩ := mem_freeCone_iff.mp hX
        change 0 ≤ inner ℝ X (I_H - Y)
        rw [hpair_eq hσ X hX_eq]; exact mul_nonneg hc (sub_nonneg.mpr (h σ hσ))
    ext v; exact ⟨fun ⟨Y, hy, hv⟩ ↦ let ⟨h1, h2⟩ := (hdm Y).mp hy;
      ⟨Matrix.hermTraceInner Y.toMatrix ρ, ⟨Y.toMatrix, h1, h2, rfl⟩,
        (congrArg ((↑) : ℝ → EReal) (hinner_b Y).symm).trans hv⟩,
      fun ⟨x, ⟨W, hW_psd, hW_le, hx⟩, hv⟩ ↦
        let Y : H := Matrix.HermFrobenius.ofIsHermitian W hW_psd.isHermitian
        ⟨Y, (hdm Y).mpr ⟨hW_psd, hW_le⟩,
          (congrArg ((↑) : ℝ → EReal) ((hinner_b Y).trans hx.symm)).trans hv⟩⟩
  have hprimal_eq : (K.primalOptVal A b_vec c_vec).toENNReal = robustness F ρ := by
    rw [ProperCone.primalOptVal_def, hP_img,
      toENNReal_sInf_real_eq_sInf_ofReal (S := P_set) (fun _ h ↦ h.1), robustness_eq_sInf]
    congr 1; ext r; simp only [Set.mem_ofPred_eq, P_set]
    exact exists_congr fun c ↦
      ⟨fun ⟨⟨hc, hσ⟩, hr⟩ ↦ ⟨hc, hr, hσ⟩, fun ⟨hc, hr, hσ⟩ ↦ ⟨⟨hc, hσ⟩, hr⟩⟩
  have hdual_eq : (K.dualOptVal A b_vec c_vec).toENNReal =
      sSup {r : ℝ≥0∞ | ∃ W : Matrix m m ℂ, W.PosSemidef ∧
        (∀ σ ∈ F, Matrix.hermTraceInner W σ ≤ 1) ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner W ρ)} := by
    rw [ProperCone.dualOptVal_def, hT_img,
      toENNReal_sSup_real_eq_sSup_ofReal (T := T_set)
        ⟨0, ⟨0, Matrix.PosSemidef.zero, fun _ _ ↦ by simp, by simp⟩, le_rfl⟩]
    congr 1; ext r; simp only [Set.mem_ofPred_eq, T_set]
    exact ⟨fun ⟨_, ⟨W, hW_psd, hW_le, rfl⟩, hr⟩ ↦ ⟨W, hW_psd, hW_le, hr⟩,
      fun ⟨W, hW_psd, hW_le, hr⟩ ↦ ⟨_, ⟨W, hW_psd, hW_le, rfl⟩, hr⟩⟩
  rw [← hprimal_eq, ← hdual_eq, hSlater.dualOptVal_eq_primalOptVal]

/-- Conic dual semidefinite programming representation of `robustness F ρ` for any convex
resource set `F` and density matrix `ρ` (via Slater strict feasibility at `W = (1 / 2) • 1`). -/
theorem robustness_eq_sSup_dual {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    robustness F ρ =
      sSup {r : ℝ≥0∞ | ∃ W : Matrix m m ℂ, W.PosSemidef ∧
        (∀ σ ∈ F, Matrix.hermTraceInner W σ ≤ 1) ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner W ρ)} := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [show robustness (∅ : Set (Matrix m m ℂ)) ρ = ⊤ by simp [robustness_def]]
    refine (sSup_eq_top_of_forall_ofReal_le fun t ht ↦ ?_).symm
    have hre : ρ.trace.re = 1 := hρ.re_trace
    exact ⟨ENNReal.ofReal t, ⟨t • 1, Matrix.PosSemidef.one.smul ht.le, fun _ h ↦ False.elim h,
      congrArg ENNReal.ofReal (by rw [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_def,
        Matrix.one_mul, hre, mul_one])⟩, le_rfl⟩
  · exact robustness_eq_sSup_dual_of_nonempty hF hne hρ

private lemma posSemidef_le_smul_one_of_pureState {m : Type*} [Fintype m] [DecidableEq m]
    {W : Matrix m m ℂ} (hW : W.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpure : ∀ ψ : EuclideanSpace ℂ m, ‖ψ‖ = 1 → Matrix.hermTraceInner W (pureState ψ) ≤ lam) :
    W ≤ lam • (1 : Matrix m m ℂ) := by
  rw [Matrix.le_iff]
  have hA_herm : (lam • (1 : Matrix m m ℂ) - W).IsHermitian :=
    (Matrix.PosSemidef.one.smul hlam).isHermitian.sub hW.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA_herm fun x ↦ ?_
  rw [← Complex.re_nonneg_iff_nonneg (hA_herm.star_dotProduct_mulVec_comm x x)]
  by_cases hx : x = 0
  · subst hx; simp
  · let v : EuclideanSpace ℂ m := WithLp.toLp 2 x
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    let ψ : EuclideanSpace ℂ m := ‖v‖⁻¹ • v
    have hψ_le : (star ψ.ofLp ⬝ᵥ W *ᵥ ψ.ofLp).re ≤ lam := by
      rw [← hermTraceInner_pureState_right W ψ]
      exact hpure ψ (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne'])
    have hquad_re : (star ψ.ofLp ⬝ᵥ W *ᵥ ψ.ofLp).re =
        (‖v‖⁻¹ * ‖v‖⁻¹) * (star x ⬝ᵥ W *ᵥ x).re := by
      have hψ_ofLp : ψ.ofLp = ‖v‖⁻¹ • x := rfl
      have hstar_ψ : star ψ.ofLp = ‖v‖⁻¹ • star x := by ext i; simp [hψ_ofLp, Complex.real_smul]
      rw [show star ψ.ofLp ⬝ᵥ W *ᵥ ψ.ofLp =
        ((‖v‖⁻¹ * ‖v‖⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ W *ᵥ x) by
          rw [hstar_ψ, hψ_ofLp]
          simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast; ring, Complex.re_ofReal_mul]
    have hnorm_sq : (star x ⬝ᵥ x).re = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq v, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change (star (x i) * x i).re = ‖x i‖ ^ 2
        rw [RCLike.star_def, mul_comm, RCLike.mul_conj, ← map_pow]; rfl
    have hne0 : ‖v‖ ≠ 0 := hv_pos.ne'
    have hx_le : (star x ⬝ᵥ W *ᵥ x).re ≤ lam * ‖v‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hquad_re ▸ hψ_le) (sq_pos_of_pos hv_pos).le
      linarith [show ‖v‖ ^ 2 * ((‖v‖⁻¹ * ‖v‖⁻¹) * (star x ⬝ᵥ W *ᵥ x).re) =
        (star x ⬝ᵥ W *ᵥ x).re by field_simp [hne0]]
    rw [show star x ⬝ᵥ (lam • (1 : Matrix m m ℂ) - W) *ᵥ x =
      (lam : ℂ) * (star x ⬝ᵥ x) - star x ⬝ᵥ W *ᵥ x by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, Complex.real_smul],
      Complex.sub_re, Complex.re_ofReal_mul, hnorm_sq]; linarith

/-- **Regula's golden-state identity** (`arXiv:1911.09725`, Theorem 4; cited at lines 1283 & 1301):
in any convex resource theory, any pure state `φ_★` of finite robustness maximizing `robustness F`
over all density matrices satisfies `robustness F φ_★ = (stateOverlap F φ_★)⁻¹`. -/
theorem robustness_eq_inv_stateOverlap_of_isMax {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F)
    {φ : Matrix m m ℂ} (hφ : IsPureState φ) (hlt : robustness F φ < ⊤)
    (hmax : ∀ ω : Matrix m m ℂ, ω.IsDensityMatrix → robustness F ω ≤ robustness F φ) :
    robustness F φ = (stateOverlap F φ)⁻¹ := by
  have hF_dm : ∀ σ ∈ F, σ.IsDensityMatrix := hF.toIsResourceSet.1
  let lam : ℝ := (robustness F φ).toReal
  have hlam_nn : 0 ≤ lam := ENNReal.toReal_nonneg
  have hlam_eq : ENNReal.ofReal lam = robustness F φ := ENNReal.ofReal_toReal hlt.ne
  have hlam_pos : 0 < lam := zero_lt_one.trans_le ((ENNReal.ofReal_le_ofReal_iff hlam_nn).mp
    (by rw [ENNReal.ofReal_one, hlam_eq]; exact one_le_robustness hF_dm hφ.isDensityMatrix))
  have hm_ne := nonempty_of_isDensityMatrix hφ.isDensityMatrix
  have hω₀ := isDensityMatrix_inv_card_smul_one hm_ne
  obtain ⟨σ₀, hσ₀, hrob_ω₀⟩ := exists_robustness_eq hF_dm hF.toIsResourceSet.2
    (by rw [Set.nonempty_iff_ne_empty]; rintro rfl; rw [robustness_def] at hlt; simp at hlt) _
  obtain ⟨c, hc_nn, _, hω₀_le⟩ :=
    exists_le_of_rMax_lt_top (hrob_ω₀ ▸ (hmax _ hω₀).trans_lt hlt)
  have hc_pos : 0 < c := lt_of_le_of_ne hc_nn fun h0 ↦
    ne_zero_of_isDensityMatrix_le hω₀ (by simpa [← h0] using hω₀_le) rfl
  let α : ℝ := c⁻¹ * (Fintype.card m : ℝ)⁻¹
  have hα_pos : 0 < α := mul_pos (inv_pos.mpr hc_pos)
    (inv_pos.mpr (Nat.cast_pos.mpr (@Fintype.card_pos m _ hm_ne)))
  have hα_le : α • (1 : Matrix m m ℂ) ≤ σ₀ := Matrix.le_iff.mpr (by
    have h1 := (Matrix.le_iff.mp hω₀_le).smul (inv_nonneg.mpr hc_pos.le)
    rwa [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] at h1)
  let D : Set (Matrix m m ℂ) := {W | W.PosSemidef ∧ ∀ σ ∈ F, Matrix.hermTraceInner W σ ≤ 1}
  have hD_closed : IsClosed D := by
    rw [show D = {W : Matrix m m ℂ | W.PosSemidef} ∩
      ⋂ σ ∈ F, {W | Matrix.hermTraceInner W σ ≤ 1} by ext W; simp [D]]
    exact isClosed_setOfPred_posSemidef.inter (isClosed_biInter fun σ _ ↦
      isClosed_le (LinearMap.continuous_of_finiteDimensional (hermTraceInnerRightLin σ))
        continuous_const)
  have hD_sub : D ⊆ Set.Icc (0 : Matrix m m ℂ) (α⁻¹ • (1 : Matrix m m ℂ)) := fun W ⟨hW_psd, hW_le⟩ ↦
    ⟨hW_psd.nonneg, (posSemidef_le_trace_smul_one hW_psd).trans (by
      rw [Matrix.le_iff, ← sub_smul]
      refine Matrix.PosSemidef.smul Matrix.PosSemidef.one (sub_nonneg.mpr ?_)
      have hpair := hW_psd.hermTraceInner_nonneg (Matrix.le_iff.mp hα_le)
      rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_smul_right,
        Matrix.hermTraceInner_def W 1, Matrix.mul_one] at hpair
      rw [← one_mul α⁻¹, le_mul_inv_iff₀ hα_pos]; linarith [hW_le σ₀ hσ₀])⟩
  obtain ⟨W₀, hW_mem, hW_max⟩ := (isCompact_Icc.of_isClosed_subset hD_closed hD_sub).exists_isMaxOn
    ⟨0, Matrix.PosSemidef.zero, fun _ _ ↦ by simp⟩
    (LinearMap.continuous_of_finiteDimensional (hermTraceInnerRightLin φ)).continuousOn
  have hdual := robustness_eq_sSup_dual hF hφ.isDensityMatrix
  have hW_φ : Matrix.hermTraceInner W₀ φ = lam :=
    le_antisymm ((ENNReal.ofReal_le_ofReal_iff hlam_nn).mp
      (by rw [hlam_eq, hdual]; exact le_sSup ⟨W₀, hW_mem.1, hW_mem.2, rfl⟩)) (by
      by_contra! hlt_lam
      have hlt_enn := (ENNReal.ofReal_lt_ofReal_iff hlam_pos).mpr hlt_lam
      rw [hlam_eq, hdual] at hlt_enn
      obtain ⟨_, ⟨W, hW_psd, hW_le, rfl⟩, hW_gt⟩ := lt_sSup_iff.mp hlt_enn
      exact not_lt_of_ge (hW_max ⟨hW_psd, hW_le⟩) ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (hW_mem.1.hermTraceInner_nonneg hφ.posSemidef)).mp hW_gt))
  have hW_le_lam : W₀ ≤ lam • (1 : Matrix m m ℂ) :=
    posSemidef_le_smul_one_of_pureState hW_mem.1 hlam_nn fun ψ hψ ↦
      (ENNReal.ofReal_le_ofReal_iff hlam_nn).mp (by
        rw [hlam_eq]; exact ((le_sSup (s := {r : ℝ≥0∞ | ∃ W : Matrix m m ℂ, W.PosSemidef ∧
          (∀ σ ∈ F, Matrix.hermTraceInner W σ ≤ 1) ∧
          r = ENNReal.ofReal (Matrix.hermTraceInner W (pureState ψ))})
          ⟨W₀, hW_mem.1, hW_mem.2, rfl⟩).trans_eq
          (robustness_eq_sSup_dual hF (isDensityMatrix_pureState hψ)).symm).trans
          (hmax _ (isDensityMatrix_pureState hψ)))
  have hW_mul_φ : W₀ * φ = lam • φ := by
    have hre : φ.trace.re = 1 := hφ.isDensityMatrix.re_trace
    have hmul0 := ((Matrix.le_iff.mp hW_le_lam).hermTraceInner_eq_zero_iff_mul_eq_zero
      hφ.posSemidef).mp (by rw [Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_smul_left,
        Matrix.hermTraceInner_def, Matrix.one_mul, hre, mul_one, hW_φ, sub_self])
    rw [Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul, sub_eq_zero] at hmul0; exact hmul0.symm
  have hlam_φ_le : lam • φ ≤ W₀ := by
    rw [Matrix.le_iff]
    have hφ_mul_W : φ * W₀ = lam • φ := by
      have hct := congrArg Matrix.conjTranspose hW_mul_φ
      rwa [Matrix.conjTranspose_mul, hW_mem.1.isHermitian.eq, Matrix.conjTranspose_smul,
        star_trivial, hφ.posSemidef.isHermitian.eq] at hct
    have hconj := hW_mem.1.conjTranspose_mul_mul_same (1 - φ)
    rwa [show (1 - φ)ᴴ * W₀ * (1 - φ) = W₀ - lam • φ by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hφ.posSemidef.isHermitian.eq,
        show (1 - φ) * W₀ * (1 - φ) = W₀ - φ * W₀ - W₀ * φ + φ * (W₀ * φ) by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel,
        hW_mul_φ, hφ_mul_W, Algebra.mul_smul_comm, hφ.mul_self]; abel] at hconj
  refine le_antisymm ((inv_inv (robustness F φ)).symm.trans_le (ENNReal.inv_le_inv.mpr ?_))
    (ENNReal.inv_le_iff_inv_le.mp (inv_robustness_le_stateOverlap_of_isPureState F hφ))
  rw [← hlam_eq, ← ENNReal.ofReal_inv_of_pos hlam_pos, stateOverlap_le_iff]
  intro σ hσ
  have hpair := (Matrix.le_iff.mp hlam_φ_le).hermTraceInner_nonneg (hF_dm σ hσ).posSemidef
  rw [Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_smul_left] at hpair
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hφ.suppProj_eq, ← one_mul lam⁻¹, le_mul_inv_iff₀ hlam_pos]; linarith [hW_mem.2 σ hσ]

/-- Strict positivity `0 < stateOverlap F φ_★` for any maximally resourceful pure state `φ_★`
with finite robustness in a convex resource theory. -/
theorem zero_lt_stateOverlap_of_isMax {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F)
    {φ : Matrix m m ℂ} (hφ : IsPureState φ) (hlt : robustness F φ < ⊤)
    (hmax : ∀ ω : Matrix m m ℂ, ω.IsDensityMatrix → robustness F ω ≤ robustness F φ) :
    0 < stateOverlap F φ := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ hlt.ne ?_
  rw [robustness_eq_inv_stateOverlap_of_isMax hF hφ hlt hmax, h0, ENNReal.inv_zero]

end RobustnessDuality

end Papers.arxiv_2112_11321
