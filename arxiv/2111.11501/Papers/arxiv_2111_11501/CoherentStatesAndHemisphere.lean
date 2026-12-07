module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Emmanuel Frion,
   Jean-Pierre Gazeau, "Quantum Description of Angles in the Plane", arXiv:2111.11501 (v2),
   https://arxiv.org/abs/2111.11501, DOI: https://doi.org/10.14311/AP.2022.62.0008. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11501.IsomorphismsAndCatStates
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import Mathlib.Analysis.Quaternion

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Spin-1/2 Coherent States, Quaternions, and the Upper Hemisphere Parameterization

Formalization of Section 4.3 (and the quaternion isomorphism completing Eq. `seqiso`) of Beneduci,
Frion, and Gazeau, *Quantum Description of Angles in the Plane* (`arXiv:2111.11501v2`), under
standard Lean axioms.

## Main declarations

- Spin-1/2 coherent states and `SU(2) → SO(3)` (`\eqref{operatorD}`, `\eqref{flipcol}`):
  `spinHalfCoherent`, `norm_spinHalfCoherent`, `coherentSU2`, `coherentSU2_mulVec_ketUp`,
  `coherentSU2_col_one`, `toSO3_coherentSU2_mulVec_northPole`.
- Quaternions and polar `SU(2)` (`\eqref{seqiso}`, `\eqref{C2H}`, `\eqref{HRSU2 }`): `quatToC2`,
  `quatPaperBasisEquiv`, `quatToPaperMatrix`, `quatToPaperMatrix_eq_toComplexMatrix`,
  `quatToPaperMatrix_injective`, `posRealProdSU2EquivQuat`,
  `quatToPaperMatrix_posRealProdSU2EquivQuat`, `quatToPaperMatrix_coherentSU2`, `tensorToQuat`.
- Coherent states in `ℝ² ⊗ ℝ²` and upper hemisphere (`\eqref{entangstates}`, Fig. `\ref{halfsph}`):
  `tensorToC2_symm_spinHalfCoherent`, `paper_entangstates_counterexample`,
  `tensorToC2_symm_spinHalfCoherent_entangled_iff`, `UpperHemisphere`, `coherentToHemi`,
  `coherentToHemi_mem_upperHemisphere`, `coherentToHemi_surjOn_upperHemisphere`,
  `upperHemisphereToQuot`, `upperHemisphereToQuot_surjective`,
  `upperHemisphereToQuot_eq_iff`, `coherentToHemi_equator_add_pi`.

## Source correspondence & errata

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Sections 4 & 4.3:
`\eqref{operatorD}`/`\eqref{flipcol}` (`spinHalfCoherent`, `coherentSU2`),
`\eqref{C2H}`/`\eqref{HRSU2 }` (`quatToC2`, `quatToPaperMatrix`, `posRealProdSU2EquivQuat`),
`\eqref{entangstates}` & lines 925–927 (`tensorToC2_symm_spinHalfCoherent`,
`paper_entangstates_counterexample`), Fig. `\ref{halfsph}` (`UpperHemisphere`, `coherentToHemi`).

Erratum (`arXiv:2111.11501v2`, Eq. `\eqref{entangstates}`, lines 925–926): the paper swaps the
`i e₁ = |0⟩ ⊗ |π/2⟩` and `i e₂ = |π/2⟩ ⊗ |0⟩` components relative to line 782 and Eq.
`\eqref{operatorD}`; `paper_entangstates_counterexample` proves the mismatch at `θ = φ = π / 2`,
and `tensorToC2_symm_spinHalfCoherent` gives the exact expansion.
-/

public section

open scoped ComplexConjugate InnerProductSpace Matrix Quaternion RealInnerProductSpace
  TensorProduct

namespace Papers.arxiv_2111_11501

section SpinHalfCoherentStates

/-- Spin-1/2 coherent state `|θ, φ⟩ = cos(θ/2) |↑⟩ + e^{i φ} sin(θ/2) |↓⟩` in `ℂ²`
(Eq. `operatorD`). -/
noncomputable def spinHalfCoherent (θ φ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (Real.cos (θ / 2) : ℂ) • ketUp +
    (Complex.exp ((φ : ℂ) * Complex.I) * Real.sin (θ / 2)) • ketDown

lemma spinHalfCoherent_def (θ φ : ℝ) :
    spinHalfCoherent θ φ =
      (Real.cos (θ / 2) : ℂ) • ketUp +
        (Complex.exp ((φ : ℂ) * Complex.I) * Real.sin (θ / 2)) • ketDown := by rfl

@[simp] lemma spinHalfCoherent_zero_idx (θ φ : ℝ) :
    spinHalfCoherent θ φ 0 = (Real.cos (θ / 2) : ℂ) := by simp [spinHalfCoherent_def]
@[simp] lemma spinHalfCoherent_one_idx (θ φ : ℝ) :
    spinHalfCoherent θ φ 1 = Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin (θ / 2) : ℂ) := by
  simp [spinHalfCoherent_def]

@[simp] theorem norm_spinHalfCoherent (θ φ : ℝ) : ‖spinHalfCoherent θ φ‖ = 1 := by
  have hsq : ‖spinHalfCoherent θ φ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [spinHalfCoherent_zero_idx, spinHalfCoherent_one_idx, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (spinHalfCoherent θ φ)]

private noncomputable def coherentSU2Mat (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Complex.exp (-((φ : ℂ) * Complex.I)) * (Real.sin (θ / 2) : ℂ));
    Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

private lemma coherentSU2Mat_mem (θ φ : ℝ) :
    coherentSU2Mat θ φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hexp_mul :
      Complex.exp (-((φ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, coherentSU2Mat, ← Complex.exp_conj,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination hexp_mul * (Real.sin (θ / 2) : ℂ) ^ 2 + hcs
    · ring
    · ring
    · linear_combination hexp_mul * (Real.sin (θ / 2) : ℂ) ^ 2 + hcs
  · rw [coherentSU2Mat, Matrix.det_fin_two_of]
    linear_combination hexp_mul * (Real.sin (θ / 2) : ℂ) ^ 2 + hcs

/-- The `SU(2)` representative `D^{1/2}(ξ_{\hat n}^{-1})` generating `|θ, φ⟩` (Eq. `operatorD`). -/
noncomputable def coherentSU2 (θ φ : ℝ) : TauCeti.SU2 :=
  ⟨coherentSU2Mat θ φ, coherentSU2Mat_mem θ φ⟩

@[simp] lemma coherentSU2_00 (θ φ : ℝ) :
    (coherentSU2 θ φ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (Real.cos (θ / 2) : ℂ) := by rfl
@[simp] lemma coherentSU2_01 (θ φ : ℝ) :
    (coherentSU2 θ φ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      -(Complex.exp (-((φ : ℂ) * Complex.I)) * (Real.sin (θ / 2) : ℂ)) := by rfl
@[simp] lemma coherentSU2_10 (θ φ : ℝ) :
    (coherentSU2 θ φ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin (θ / 2) : ℂ) := by rfl
@[simp] lemma coherentSU2_11 (θ φ : ℝ) :
    (coherentSU2 θ φ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (Real.cos (θ / 2) : ℂ) := by rfl

theorem coherentSU2_mulVec_ketUp (θ φ : ℝ) :
    (coherentSU2 θ φ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ketUp.ofLp = (spinHalfCoherent θ φ).ofLp := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem coherentSU2_col_zero (θ φ : ℝ) :
    (fun i ↦ (coherentSU2 θ φ : Matrix (Fin 2) (Fin 2) ℂ) i 0) = (spinHalfCoherent θ φ).ofLp := by
  ext i; fin_cases i <;> simp

/-- The second column of `D^{1/2}(ξ_{\hat n}^{-1})` is the flip `F |θ, φ⟩` (Eq. `flipcol`). -/
theorem coherentSU2_col_one (θ φ : ℝ) :
    (fun i ↦ (coherentSU2 θ φ : Matrix (Fin 2) (Fin 2) ℂ) i 1) =
      (flipOp (spinHalfCoherent θ φ)).ofLp := by
  ext i; fin_cases i <;> simp [← Complex.exp_conj, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Under the double cover `SU(2) → SO(3)`, `coherentSU2 θ φ` sends `(0, 0, 1)` to
`(sin θ cos φ, sin θ sin φ, cos θ)`. -/
theorem toSO3_coherentSU2_mulVec_northPole (θ φ : ℝ) :
    (TauCeti.SU2.toSO3 (coherentSU2 θ φ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1] =
      ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := by
  have hnorth : (![0, 0, 1] : Fin 3 → ℝ) = Pi.single 2 1 := by ext i; fin_cases i <;> simp
  rw [hnorth, TauCeti.SU2.coe_toSO3, TauCeti.pauliRotation_mulVec_single_two]
  simp only [Submonoid.coe_inclusion, coherentSU2_10, coherentSU2_00, Complex.conj_ofReal,
    Complex.exp_ofReal_mul_I, Complex.normSq_ofReal]
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_add (θ / 2) (θ / 2); rw [add_halves] at h; linarith
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h1 := Real.cos_add (θ / 2) (θ / 2); have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    rw [add_halves] at h1; linarith [sq (Real.cos (θ / 2)), sq (Real.sin (θ / 2))]
  ext i; fin_cases i
  · simp [hsin, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
  · simp [hsin, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
  · simp [hcos, sq]

end SpinHalfCoherentStates

section QuaternionsAndPolarSU2

/-- Real-linear isometric isomorphism `ℍ[ℝ] ≃ₗᵢ[ℝ] ℂ²` sending
`q₀ + q₁ i + q₂ j + q₃ k ↦ (q₀ + i q₃, q₂ + i q₁)` (Eq. `C2H`). -/
noncomputable def quatToC2 : ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun q := WithLp.toLp 2
    ![(q.re : ℂ) + (q.imK : ℂ) * Complex.I, (q.imJ : ℂ) + (q.imI : ℂ) * Complex.I]
  invFun z := ⟨(z 0).re, (z 1).im, (z 1).re, (z 0).im⟩
  left_inv q := by ext <;> simp
  right_inv z := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r q := by ext i; fin_cases i <;> simp [Complex.real_smul] <;> ring
  norm_map' q := by
    change ‖WithLp.toLp 2
      ![(q.re : ℂ) + (q.imK : ℂ) * Complex.I, (q.imJ : ℂ) + (q.imI : ℂ) * Complex.I]‖ = ‖q‖
    have hq : ‖q‖ ^ 2 = Quaternion.normSq q := by rw [sq, Quaternion.normSq_eq_norm_mul_self]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hq,
      Quaternion.normSq_def']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]; ring

@[simp] lemma quatToC2_apply (q : ℍ[ℝ]) :
    quatToC2 q = WithLp.toLp 2
      ![(q.re : ℂ) + (q.imK : ℂ) * Complex.I, (q.imJ : ℂ) + (q.imI : ℂ) * Complex.I] := by rfl

@[simp] lemma quatToC2_symm_apply (z : EuclideanSpace ℂ (Fin 2)) :
    quatToC2.symm z = ⟨(z 0).re, (z 1).im, (z 1).re, (z 0).im⟩ := by rfl

/-- Involutive star-algebra automorphism of `ℍ[ℝ]` swapping `i ↔ k` and negating `j`. -/
def quatPaperBasisEquiv : ℍ[ℝ] ≃⋆ₐ[ℝ] ℍ[ℝ] where
  toFun q := ⟨q.re, q.imK, -q.imJ, q.imI⟩
  invFun q := ⟨q.re, q.imK, -q.imJ, q.imI⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' p q := by ext <;> simp <;> ring
  map_add' p q := by ext <;> simp; ring
  map_smul' r q := by ext <;> simp
  map_star' q := by ext <;> simp

@[simp] lemma quatPaperBasisEquiv_apply (q : ℍ[ℝ]) :
    quatPaperBasisEquiv q = ⟨q.re, q.imK, -q.imJ, q.imI⟩ := by rfl
lemma quatPaperBasisEquiv_symm : quatPaperBasisEquiv.symm = quatPaperBasisEquiv := by rfl
@[simp] lemma quatPaperBasisEquiv_symm_apply (q : ℍ[ℝ]) :
    quatPaperBasisEquiv.symm q = quatPaperBasisEquiv q := by rfl

private lemma quatPaperBasisEquiv_invol (q : ℍ[ℝ]) :
    quatPaperBasisEquiv (quatPaperBasisEquiv q) = q := by ext <;> simp

lemma quatPaperBasisEquiv_normSq (q : ℍ[ℝ]) :
    Quaternion.normSq (quatPaperBasisEquiv q) = Quaternion.normSq q := by
  simp only [Quaternion.normSq_def', quatPaperBasisEquiv_apply]; ring

/-- Paper's quaternion matrix embedding `q ↦ (Z_q, F Z_q)` (Eq. `HRSU2 `). -/
noncomputable def quatToPaperMatrix : ℍ[ℝ] →⋆ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  Quaternion.toComplexMatrix.comp quatPaperBasisEquiv.toStarAlgHom

theorem quatToPaperMatrix_eq_toComplexMatrix (q : ℍ[ℝ]) :
    quatToPaperMatrix q = Quaternion.toComplexMatrix ⟨q.re, q.imK, -q.imJ, q.imI⟩ := by rfl

theorem quatToPaperMatrix_apply (q : ℍ[ℝ]) :
    quatToPaperMatrix q =
      !![(q.re : ℂ) + (q.imK : ℂ) * Complex.I, -((q.imJ : ℂ)) + (q.imI : ℂ) * Complex.I;
        (q.imJ : ℂ) + (q.imI : ℂ) * Complex.I, (q.re : ℂ) - (q.imK : ℂ) * Complex.I] := by
  rw [quatToPaperMatrix_eq_toComplexMatrix, Quaternion.toComplexMatrix_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem quatToPaperMatrix_col_zero (q : ℍ[ℝ]) :
    (fun i ↦ quatToPaperMatrix q i 0) = (quatToC2 q).ofLp := by
  ext i; fin_cases i <;> simp [quatToPaperMatrix_apply]

theorem quatToPaperMatrix_col_one (q : ℍ[ℝ]) :
    (fun i ↦ quatToPaperMatrix q i 1) = (flipOp (quatToC2 q)).ofLp := by
  ext i; fin_cases i <;> simp [quatToPaperMatrix_apply, sub_eq_add_neg, add_comm]

theorem quatToPaperMatrix_injective : Function.Injective quatToPaperMatrix :=
  Quaternion.toComplexMatrix_injective.comp quatPaperBasisEquiv.injective

@[simp] theorem det_quatToPaperMatrix (q : ℍ[ℝ]) :
    (quatToPaperMatrix q).det = ((Quaternion.normSq q : ℝ) : ℂ) := by
  rw [quatToPaperMatrix_eq_toComplexMatrix, Quaternion.det_toComplexMatrix,
    ← quatPaperBasisEquiv_apply, quatPaperBasisEquiv_normSq]

theorem mem_specialUnitaryGroup_quatToPaperMatrix_iff (q : ℍ[ℝ]) :
    quatToPaperMatrix q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ q ∈ unitary ℍ[ℝ] := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp h).2
    rwa [det_quatToPaperMatrix, ← Complex.ofReal_one, Complex.ofReal_inj] at hdet
  · rw [quatToPaperMatrix_eq_toComplexMatrix]
    apply Quaternion.mem_specialUnitaryGroup_toComplexMatrix
    rw [Quaternion.mem_unitary_iff_normSq_eq_one, ← quatPaperBasisEquiv_apply,
      quatPaperBasisEquiv_normSq, h]

private lemma unitary_smul_ne_zero {r : ℝ} (hr : 0 < r) {u : ℍ[ℝ]} (hu : u ∈ unitary ℍ[ℝ]) :
    r • u ≠ 0 := by
  intro h0
  have hu0 : u = 0 := (smul_eq_zero.mp h0).resolve_left hr.ne'
  have h1 := (Quaternion.mem_unitary_iff_normSq_eq_one u).mp hu
  rw [hu0, map_zero] at h1; exact zero_ne_one h1

private lemma inv_norm_smul_mem_unitary {q : ℍ[ℝ]} (hq : q ≠ 0) :
    (‖q‖⁻¹ : ℝ) • q ∈ unitary ℍ[ℝ] := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_smul,
    Quaternion.normSq_eq_norm_mul_self, ← sq, inv_pow]
  exact inv_mul_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hq)).ne'

private lemma mem_unitary_quatPaperBasisEquiv {q : ℍ[ℝ]} (hq : q ∈ unitary ℍ[ℝ]) :
    quatPaperBasisEquiv q ∈ unitary ℍ[ℝ] := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one, quatPaperBasisEquiv_normSq]
  exact (Quaternion.mem_unitary_iff_normSq_eq_one q).mp hq

/-- Polar isomorphism `ℝ₊ × SU(2) ≃ {q : ℍ[ℝ] // q ≠ 0}` (Eq. `HRSU2 `). -/
noncomputable def posRealProdSU2EquivQuat :
    {r : ℝ // 0 < r} × TauCeti.SU2 ≃ {q : ℍ[ℝ] // q ≠ 0} where
  toFun p :=
    let u := (Quaternion.unitaryEquivSpecialUnitaryGroup.symm p.2 : unitary ℍ[ℝ])
    ⟨p.1.1 • quatPaperBasisEquiv (u : ℍ[ℝ]),
      unitary_smul_ne_zero p.1.2 (mem_unitary_quatPaperBasisEquiv u.2)⟩
  invFun q :=
    let u : unitary ℍ[ℝ] :=
      ⟨quatPaperBasisEquiv ((‖q.1‖⁻¹ : ℝ) • q.1),
        mem_unitary_quatPaperBasisEquiv (inv_norm_smul_mem_unitary q.2)⟩
    (⟨‖q.1‖, norm_pos_iff.mpr q.2⟩, Quaternion.unitaryEquivSpecialUnitaryGroup u)
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, U⟩; dsimp only
    set u := (Quaternion.unitaryEquivSpecialUnitaryGroup.symm U : unitary ℍ[ℝ])
    have hu_norm : ‖quatPaperBasisEquiv (u : ℍ[ℝ])‖ = 1 := by
      have hsq : ‖quatPaperBasisEquiv (u : ℍ[ℝ])‖ ^ 2 = 1 := by
        rw [sq, ← Quaternion.normSq_eq_norm_mul_self, quatPaperBasisEquiv_normSq,
          Quaternion.normSq_coe_unitary_eq_one]
      nlinarith [norm_nonneg (quatPaperBasisEquiv (u : ℍ[ℝ]))]
    have hnorm : ‖r • quatPaperBasisEquiv (u : ℍ[ℝ])‖ = r := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr.le]
    refine Prod.ext (Subtype.ext hnorm) ?_
    have hsub : (⟨quatPaperBasisEquiv ((‖r • quatPaperBasisEquiv (u : ℍ[ℝ])‖⁻¹) •
        (r • quatPaperBasisEquiv (u : ℍ[ℝ]))),
        mem_unitary_quatPaperBasisEquiv (inv_norm_smul_mem_unitary
          (unitary_smul_ne_zero hr (mem_unitary_quatPaperBasisEquiv u.2)))⟩ :
        unitary ℍ[ℝ]) = u := by
      apply Subtype.ext
      change quatPaperBasisEquiv ((‖r • quatPaperBasisEquiv (u : ℍ[ℝ])‖⁻¹) •
        (r • quatPaperBasisEquiv (u : ℍ[ℝ]))) = (u : ℍ[ℝ])
      rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, quatPaperBasisEquiv_invol]
    rw [hsub]; exact Quaternion.unitaryEquivSpecialUnitaryGroup.apply_symm_apply U
  right_inv q := by
    ext1; dsimp only; rw [Quaternion.unitaryEquivSpecialUnitaryGroup.symm_apply_apply]
    rw [quatPaperBasisEquiv_invol, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr q.2).ne', one_smul]

theorem quatToPaperMatrix_posRealProdSU2EquivQuat (r : {r : ℝ // 0 < r}) (U : TauCeti.SU2) :
    quatToPaperMatrix (posRealProdSU2EquivQuat (r, U)).1 =
      (r.1 : ℂ) • (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  dsimp only [posRealProdSU2EquivQuat, Equiv.coe_fn_mk]; rw [map_smul]
  change (r.1 : ℂ) • Quaternion.toComplexMatrix (quatPaperBasisEquiv (quatPaperBasisEquiv _)) = _
  rw [quatPaperBasisEquiv_invol, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply]

theorem quatToPaperMatrix_coherentSU2 (θ φ : ℝ) :
    quatToPaperMatrix ⟨Real.cos (θ / 2), Real.sin (θ / 2) * Real.sin φ,
      Real.sin (θ / 2) * Real.cos φ, 0⟩ = (coherentSU2 θ φ : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [quatToPaperMatrix_apply]
  have hexp1 : Complex.exp ((φ : ℂ) * Complex.I) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by rw [Complex.exp_ofReal_mul_I]
  have hexp2 : Complex.exp (-((φ : ℂ) * Complex.I)) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [show -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  ext i j; fin_cases i <;> fin_cases j
  · simp [coherentSU2, coherentSU2Mat]
  · dsimp [coherentSU2, coherentSU2Mat]; rw [hexp2]; push_cast; ring
  · dsimp [coherentSU2, coherentSU2Mat]; rw [hexp1]; push_cast; ring
  · simp [coherentSU2, coherentSU2Mat]

/-- Full isomorphism chain `ℝ² ⊗ ℝ² ≃ₗᵢ[ℝ] ℍ[ℝ]` completing Eq. `seqiso`. -/
noncomputable def tensorToQuat :
    (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  tensorToC2.trans quatToC2.symm

end QuaternionsAndPolarSU2

section CoherentStatesAndUpperHemisphere

/-- Exact representation of `|θ, φ⟩` inside `ℝ² ⊗ ℝ²` induced by `tensorToC2.symm`. -/
theorem tensorToC2_symm_spinHalfCoherent (θ φ : ℝ) :
    tensorToC2.symm (spinHalfCoherent θ φ) =
      Real.cos (θ / 2) • (pureKet 0 ⊗ₜ[ℝ] pureKet 0) -
        (Real.sin (θ / 2) * Real.cos φ) • (pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2)) +
        (Real.sin (θ / 2) * Real.sin φ) • (pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet 0) := by
  rw [tensorToC2_symm_apply]
  simp only [spinHalfCoherent_zero_idx, spinHalfCoherent_one_idx, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im, mul_one, add_zero, zero_smul]
  simp [sub_eq_add_neg, neg_smul, mul_comm]

/-- Counterexample showing Eq. `entangstates` / lines 925–926 swap the 3rd and 4th tensor basis
terms relative to line 782 and Eq. `operatorD`, evaluated at `θ = π / 2, φ = π / 2`. -/
theorem paper_entangstates_counterexample :
    let θ := Real.pi / 2
    let φ := Real.pi / 2
    let paperState : EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Real.cos (θ / 2) • (pureKet 0 ⊗ₜ[ℝ] pureKet 0) -
        (Real.sin (θ / 2) * Real.cos φ) • (pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2)) +
        (Real.sin (θ / 2) * Real.sin φ) • (pureKet 0 ⊗ₜ[ℝ] pureKet (Real.pi / 2))
    paperState ≠ tensorToC2.symm (spinHalfCoherent θ φ) ∧
      tensorToC2 paperState ≠ spinHalfCoherent θ φ := by
  intro θ φ paperState
  have h1 : tensorToC2 paperState ≠ spinHalfCoherent θ φ := by
    intro heq
    have hcomp := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ (z 1).im) heq
    have hne : Real.sqrt 2 / 2 ≠ 0 := by positivity
    simp only [paperState, θ, φ, map_add, map_sub, map_smul, tensorToC2_pureKet_zero_zero,
      tensorToC2_pureKet_pi_pi, tensorToC2_pureKet_zero_pi, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, Complex.real_smul, smul_eq_mul, ketUp_one, mul_zero,
      spinHalfCoherent_one_idx, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two,
      show (Real.pi / 2) / 2 = Real.pi / 4 by ring] at hcomp
    simp at hcomp; exact hne hcomp.symm
  refine ⟨fun h ↦ h1 ?_, h1⟩; rw [h, tensorToC2.apply_symm_apply]

/-- `|θ, φ⟩` is entangled (non-separable in `ℝ² ⊗ ℝ²`) iff `sin θ * cos φ ≠ 0`. -/
theorem tensorToC2_symm_spinHalfCoherent_entangled_iff (θ φ : ℝ) :
    (¬ ∃ u v : EuclideanSpace ℝ (Fin 2),
      tensorToC2.symm (spinHalfCoherent θ φ) = u ⊗ₜ[ℝ] v) ↔
      Real.sin θ * Real.cos φ ≠ 0 := by
  have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_add (θ / 2) (θ / 2); rw [add_halves] at h; linarith
  constructor
  · intro hnot hzero; apply hnot; rw [tensorToC2_symm_spinHalfCoherent]
    have hcases : Real.sin (θ / 2) = 0 ∨ Real.cos (θ / 2) = 0 ∨ Real.cos φ = 0 := by
      rw [hsin_eq] at hzero
      rcases mul_eq_zero.mp hzero with h1 | hcosφ
      · rcases mul_eq_zero.mp h1 with h2 | hc
        · exact Or.inl ((mul_eq_zero.mp h2).resolve_left (by norm_num))
        · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hcosφ)
    rcases hcases with hs | hc | hφ
    · refine ⟨Real.cos (θ / 2) • pureKet 0, pureKet 0, ?_⟩; simp [hs, TensorProduct.smul_tmul]
    · refine ⟨pureKet (Real.pi / 2), (Real.sin (θ / 2) * Real.sin φ) • pureKet 0 -
        (Real.sin (θ / 2) * Real.cos φ) • pureKet (Real.pi / 2), ?_⟩
      simp only [hc, zero_smul, zero_sub, TensorProduct.tmul_sub, TensorProduct.tmul_smul]; abel
    · refine ⟨Real.cos (θ / 2) • pureKet 0 +
        (Real.sin (θ / 2) * Real.sin φ) • pureKet (Real.pi / 2), pureKet 0, ?_⟩
      simp [hφ, TensorProduct.add_tmul, TensorProduct.smul_tmul]
  · intro hne ⟨u, v, huv⟩
    have h00 := congrArg (fun x ↦ ⟪pureKet 0 ⊗ₜ[ℝ] pureKet 0, x⟫_ℝ) huv
    have h11 := congrArg (fun x ↦ ⟪pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2), x⟫_ℝ) huv
    have h01 := congrArg (fun x ↦ ⟪pureKet 0 ⊗ₜ[ℝ] pureKet (Real.pi / 2), x⟫_ℝ) huv
    rw [tensorToC2_symm_spinHalfCoherent] at h00 h11 h01
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, TensorProduct.inner_tmul,
      inner_pureKet, sub_zero, Real.cos_zero, sub_self, zero_sub, Real.cos_neg,
      Real.cos_pi_div_two, mul_one, mul_zero, add_zero, sub_zero] at h00 h11 h01
    have h00' : Real.cos (θ / 2) = u 0 * v 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two] using h00
    have h11' : -(Real.sin (θ / 2) * Real.cos φ) = u 1 * v 1 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two] using h11
    have h01' : (0 : ℝ) = u 0 * v 1 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two] using h01
    have hdet : Real.cos (θ / 2) * -(Real.sin (θ / 2) * Real.cos φ) = 0 := by
      calc Real.cos (θ / 2) * -(Real.sin (θ / 2) * Real.cos φ)
          = (u 0 * v 1) * (u 1 * v 0) := by rw [h00', h11']; ring
        _ = 0 := by rw [← h01', zero_mul]
    exact hne (by rw [hsin_eq]; linear_combination -2 * hdet)

/-- Upper closed hemisphere `S²_+ = {x ∈ ℝ³ | ‖x‖ = 1 ∧ 0 ≤ x 0}` (Fig. `halfsph`). -/
def UpperHemisphere : Set (EuclideanSpace ℝ (Fin 3)) := {x | ‖x‖ = 1 ∧ 0 ≤ x 0}
lemma mem_upperHemisphere_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ UpperHemisphere ↔ ‖x‖ = 1 ∧ 0 ≤ x 0 := Iff.rfl

/-- Mapping `(θ, φ)` to the point `(cos(θ/2), -sin(θ/2) cos φ, sin(θ/2) sin φ)` on `S²`. -/
noncomputable def coherentToHemi (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (θ / 2), -Real.sin (θ / 2) * Real.cos φ, Real.sin (θ / 2) * Real.sin φ]

@[simp] lemma coherentToHemi_zero (θ φ : ℝ) : coherentToHemi θ φ 0 = Real.cos (θ / 2) := by rfl
@[simp] lemma coherentToHemi_one (θ φ : ℝ) :
    coherentToHemi θ φ 1 = -Real.sin (θ / 2) * Real.cos φ := by rfl
@[simp] lemma coherentToHemi_two (θ φ : ℝ) :
    coherentToHemi θ φ 2 = Real.sin (θ / 2) * Real.sin φ := by rfl

@[simp] theorem norm_coherentToHemi (θ φ : ℝ) : ‖coherentToHemi θ φ‖ = 1 := by
  have hsq : ‖coherentToHemi θ φ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [coherentToHemi_zero, coherentToHemi_one, coherentToHemi_two, Real.norm_eq_abs,
      sq_abs]
    calc Real.cos (θ / 2) ^ 2 + (-Real.sin (θ / 2) * Real.cos φ) ^ 2 +
          (Real.sin (θ / 2) * Real.sin φ) ^ 2
        = Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
          ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (coherentToHemi θ φ)]

theorem coherentToHemi_mem_upperHemisphere {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (φ : ℝ) :
    coherentToHemi θ φ ∈ UpperHemisphere :=
  ⟨norm_coherentToHemi θ φ, Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩⟩

lemma coherentToHemi_zero_eq_inner (θ φ : ℝ) :
    coherentToHemi θ φ 0 = ⟪canonicalTensorBasis 0, tensorToC2.symm (spinHalfCoherent θ φ)⟫_ℝ := by
  rw [tensorToC2_symm_spinHalfCoherent, canonicalTensorBasis_zero]
  simp [inner_add_right, inner_sub_right, real_inner_smul_right, TensorProduct.inner_tmul]
lemma coherentToHemi_one_eq_inner (θ φ : ℝ) :
    coherentToHemi θ φ 1 = ⟪canonicalTensorBasis 1, tensorToC2.symm (spinHalfCoherent θ φ)⟫_ℝ := by
  rw [tensorToC2_symm_spinHalfCoherent, canonicalTensorBasis_one]
  simp [inner_add_right, inner_sub_right, real_inner_smul_right, TensorProduct.inner_tmul]
lemma coherentToHemi_two_eq_inner (θ φ : ℝ) :
    coherentToHemi θ φ 2 = ⟪canonicalTensorBasis 3, tensorToC2.symm (spinHalfCoherent θ φ)⟫_ℝ := by
  rw [tensorToC2_symm_spinHalfCoherent, canonicalTensorBasis_three]
  simp [inner_add_right, inner_sub_right, real_inner_smul_right, TensorProduct.inner_tmul]

theorem coherentToHemi_surjOn_upperHemisphere :
    ∀ x ∈ UpperHemisphere,
      ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        coherentToHemi θ φ = x := by
  rintro x ⟨hxnorm, hx0⟩
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hxnorm; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hx0_le : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  set θ : ℝ := 2 * Real.arccos (x 0)
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.arccos_nonneg (x 0)], by linarith [Real.arccos_le_pi_div_two.mpr hx0]⟩
  have hcos_θ : Real.cos (θ / 2) = x 0 := by
    rw [show θ / 2 = Real.arccos (x 0) by dsimp [θ]; ring]
    exact Real.cos_arccos (by linarith) hx0_le
  have hsin_θ : Real.sin (θ / 2) = Real.sqrt (1 - x 0 ^ 2) := by
    rw [show θ / 2 = Real.arccos (x 0) by dsimp [θ]; ring]; exact Real.sin_arccos (x 0)
  set r : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
  have hr_eq : Real.sin (θ / 2) = r := by rw [hsin_θ]; congr 1; linarith
  by_cases hr0 : r = 0
  · have hxy : x 1 ^ 2 + x 2 ^ 2 = 0 := by
      have := congrArg (· ^ 2) hr0
      rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    refine ⟨θ, hθ_mem, 0, ⟨le_rfl, Real.two_pi_pos⟩, ?_⟩
    ext i; fin_cases i <;> simp [hcos_θ, hr_eq, hr0, hx1, hx2]
  · have hpos : 0 < x 1 ^ 2 + x 2 ^ 2 :=
      lt_of_le_of_ne (by positivity) fun h ↦ hr0 (by simp [r, ← h])
    set z : ℂ := (-x 1 : ℝ) + (x 2 : ℝ) * Complex.I
    have hz : z ≠ 0 := by
      intro h0
      have hre : -x 1 = 0 := by simpa [z] using congrArg Complex.re h0
      have him : x 2 = 0 := by simpa [z] using congrArg Complex.im h0
      simp [show x 1 = 0 by linarith, him] at hpos
    have hnormz : ‖z‖ = r := by rw [Complex.norm_def, Complex.normSq_apply]; simp [z, r, sq]
    let φ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else 2 * Real.pi + Complex.arg z
    have hφ_mem : φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      dsimp only [φ]; split_ifs with harg
      · exact ⟨harg, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
      · exact ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], by linarith [not_le.mp harg]⟩
    have hcosφ : Real.cos φ = -x 1 / r := by
      dsimp only [φ]; split_ifs
      · rw [Complex.cos_arg hz, hnormz]; simp [z]
      · rw [add_comm (2 * Real.pi), Real.cos_add_two_pi, Complex.cos_arg hz, hnormz]; simp [z]
    have hsinφ : Real.sin φ = x 2 / r := by
      dsimp only [φ]; split_ifs
      · rw [Complex.sin_arg, hnormz]; simp [z]
      · rw [add_comm (2 * Real.pi), Real.sin_add_two_pi, Complex.sin_arg, hnormz]; simp [z]
    refine ⟨θ, hθ_mem, φ, hφ_mem, ?_⟩
    ext i; fin_cases i
    · simp [hcos_θ]
    · simp [hr_eq, hcosφ, mul_div_cancel₀ _ hr0]
    · simp [hr_eq, hsinφ, mul_div_cancel₀ _ hr0]

/-- Quotient projection from `UpperHemisphere` to `S² / ℤ₂ = ℝℙ²`. -/
noncomputable def upperHemisphereToQuot (x : UpperHemisphere) : TauCeti.RealProjectiveSpace 2 :=
  TauCeti.RealProjectiveSpace.mk 2 ⟨x.1, mem_sphere_zero_iff_norm.mpr x.2.1⟩

theorem upperHemisphereToQuot_surjective : Function.Surjective upperHemisphereToQuot := by
  intro q
  rcases TauCeti.RealProjectiveSpace.mk_surjective 2 q with ⟨y, rfl⟩
  have hynorm : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  by_cases hy0 : 0 ≤ y.1 0
  · exact ⟨⟨y.1, hynorm, hy0⟩, rfl⟩
  · refine ⟨⟨-y.1, by simp [hynorm], by simp; linarith⟩, ?_⟩
    rw [upperHemisphereToQuot]
    have hneg :
        (⟨-y.1, mem_sphere_zero_iff_norm.mpr (by simp [hynorm])⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = -y :=
      Subtype.ext (by simp)
    rw [hneg, TauCeti.RealProjectiveSpace.mk_neg]

theorem upperHemisphereToQuot_eq_iff (x y : UpperHemisphere) :
    upperHemisphereToQuot x = upperHemisphereToQuot y ↔
      x = y ∨ (x.1 0 = 0 ∧ y.1 0 = 0 ∧ x.1 = -y.1) := by
  rw [upperHemisphereToQuot, upperHemisphereToQuot, TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext (by simpa [Subtype.ext_iff] using h))
    · have hval : x.1 = -y.1 := by simpa [Subtype.ext_iff] using h
      have hx0 : 0 ≤ x.1 0 := x.2.2
      have hy0 : 0 ≤ y.1 0 := y.2.2
      have h0 : x.1 0 = -y.1 0 := congrFun (congrArg WithLp.ofLp hval) 0
      exact Or.inr ⟨by linarith, by linarith, hval⟩
  · rintro (rfl | ⟨_, _, h⟩)
    · exact Or.inl rfl
    · exact Or.inr (Subtype.ext (by simpa [Subtype.ext_iff] using h))

/-- On the equator `θ = π`, shifting `φ ↦ φ + π` gives the antipodal point on `S²`. -/
theorem coherentToHemi_equator_add_pi (φ : ℝ) :
    coherentToHemi Real.pi (φ + Real.pi) = -coherentToHemi Real.pi φ := by
  ext i; fin_cases i <;> simp [Real.cos_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]

end CoherentStatesAndUpperHemisphere

end Papers.arxiv_2111_11501

end
