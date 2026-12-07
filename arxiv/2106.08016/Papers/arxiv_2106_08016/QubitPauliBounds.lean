module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dariusz Chruscinski, Ryohei Fujii, Gen
   Kimura, Hiromichi Ohno, "Constraints for the spectra of generators of quantum dynamical
   semigroups", arXiv:2106.08016 (v2), https://arxiv.org/abs/2106.08016, DOI:
   https://doi.org/10.1016/j.laa.2021.08.012. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08016.QubitPauliExpansion

/-!
# Direct Pauli-Basis Proofs of Qubit Relaxation Functional Bounds

This module formalizes Section 5 of Appendix A (``) of
Chruściński–Fujii–Kimura–Ohno, *Constraints for the spectra of generators of quantum dynamical
semigroups* (`RFunctDynamicalSemigroup_LAA.tex`,
`arXiv:2106.08016v2`), strictly inside `namespace Papers.arxiv_2106_08016` and building on the
normalized Pauli expansion in `Papers.arxiv_2106_08016.QubitPauliExpansion`.

## Main declarations

- **Traceless $2 \times 2$ bounds and canonical Pauli witnesses (`\eqref{eq:topt2}`,
  `\eqref{eq:gBexTr0}`)**:
  `relaxationFunctional_pauliMatrix_zero_left`,
  `qubit_relaxationFunctional_nonneg_of_trace_eq_zero`,
  `qubit_relaxationFunctional_le_of_trace_eq_zero`,
  `qubit_relaxationFunctional_bounds_of_trace_eq_zero`,
  `qubit_relaxationFunctional_pauli_single_zero_self`,
  `qubit_relaxationFunctional_pauli_single_zero_one`,
  `exists_qubit_isHermitian_trace_eq_zero_relaxationFunctional_eq_zero`,
  `exists_qubit_isHermitian_trace_eq_zero_relaxationFunctional_eq_norm_sq_mul`.
- **General $2 \times 2$ bounds and sharpness witnesses (`\eqref{eq:kopt2-2}`)**:
  `qubit_relaxationFunctional_le`, `qubit_le_relaxationFunctional`,
  `qubit_relaxationFunctional_bounds`, `qubitUpperWitnessA`, `qubitUpperWitnessB`,
  `relaxationFunctional_qubitUpperWitness`, `exists_qubit_relaxationFunctional_eq_upper_bound`,
  `qubitLowerWitnessA`, `qubitLowerWitnessB`, `relaxationFunctional_qubitLowerWitness`,
  `exists_qubit_relaxationFunctional_eq_lower_bound`,
  `qubit_leftHanded_lower_witness_ne_lower_bound`.

## Source correspondence

- `RFunctDynamicalSemigroup_LAA.tex` (``, lines
  541–587):
  - Traceless specialization `\eqref{eq:topt2}`, `\eqref{eq:gBexTr0}` (lines 541–551):
    `relaxationFunctional_pauliMatrix_zero_left`,
    `qubit_relaxationFunctional_bounds_of_trace_eq_zero`,
    `exists_qubit_isHermitian_trace_eq_zero_relaxationFunctional_eq_zero`,
    `exists_qubit_isHermitian_trace_eq_zero_relaxationFunctional_eq_norm_sq_mul`.
  - General $2 \times 2$ bounds `\eqref{eq:kopt2-2}` via orthogonal projection onto
    $\mathrm{span}_{\mathbb{C}}\{{\bm b}_R, {\bm b}_I\}$ and explicit witnesses (lines 553–587):
    `qubit_relaxationFunctional_le`, `qubit_le_relaxationFunctional`,
    `qubit_relaxationFunctional_bounds`, `relaxationFunctional_qubitUpperWitness`,
    `exists_qubit_relaxationFunctional_eq_upper_bound`,
    `relaxationFunctional_qubitLowerWitness`,
    `exists_qubit_relaxationFunctional_eq_lower_bound`,
    `qubit_leftHanded_lower_witness_ne_lower_bound`.

## Formalization notes

- **Frame orientation in the lower-bound witness (line 581)**:
  Line 581 states that taking a left-handed orthonormal frame $\{{\bm a}, {\bm b}_R, {\bm b}_I\}$
  with $a_0 = \sqrt{2} + 1$ and $b_0 = 0$ attains the lower bound
  $\frac{1 - \sqrt{2}}{2}\|A\|^2\|B\|^2$. With the cross-product sign convention of
  `\eqref{eq:gBex}` and `\eqref{eq:gBex2}`, keeping the left-handed frame
  `({\bm e}_0, {\bm e}_2, {\bm e}_1)` with $a_0 = \sqrt{2} + 1$, $b_0 = 0$ yields
  $r(A, B) = 4 + 2\sqrt{2} > 0$ (`qubit_leftHanded_lower_witness_ne_lower_bound`), whereas a
  right-handed orthonormal frame `({\bm e}_0, {\bm e}_1, {\bm e}_2)` attains
  $\frac{1 - \sqrt{2}}{2}\|A\|^2\|B\|^2$ (`relaxationFunctional_qubitLowerWitness`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2106_08016

open Matrix EuclideanSpace

private lemma norm_inner_sq_le_complex (u v : EuclideanSpace ℂ (Fin 3)) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mpr
    (norm_inner_le_norm (𝕜 := ℂ) u v)
  simpa [mul_pow] using h

private lemma norm_mul_inner_cross_le (a₀ : ℂ) (w b : EuclideanSpace ℂ (Fin 3)) :
    ‖a₀ * ⟪w, ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))⟫_ℂ‖ ≤
      ‖a₀‖ * ‖w‖ * ‖vecRe b‖ * ‖vecIm b‖ := by
  let c := ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))
  calc
    ‖a₀ * ⟪w, c⟫_ℂ‖ = ‖a₀‖ * ‖⟪w, c⟫_ℂ‖ := norm_mul _ _
    _ ≤ ‖a₀‖ * (‖w‖ * ‖c‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) w c) (norm_nonneg a₀)
    _ ≤ ‖a₀‖ * (‖w‖ * (‖vecRe b‖ * ‖vecIm b‖)) := by
      dsimp only [c]; rw [norm_ofRealVec3]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_crossProduct_real_le (vecRe b) (vecIm b))
          (norm_nonneg w)) (norm_nonneg a₀)
    _ = ‖a₀‖ * ‖w‖ * ‖vecRe b‖ * ‖vecIm b‖ := by ring

/-- When `A = pauliMatrix 0 a` is traceless, the third term in the Pauli expansion vanishes. -/
theorem relaxationFunctional_pauliMatrix_zero_left (b₀ : ℂ) (a b : EuclideanSpace ℂ (Fin 3)) :
    relaxationFunctional (pauliMatrix 0 a) (pauliMatrix b₀ b) =
      ‖a‖ ^ 2 * ‖b‖ ^ 2 - (1 / 2) * (‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪vecConj a, b⟫_ℂ‖ ^ 2) := by
  rw [relaxationFunctional_pauliMatrix]; simp

/-- Direct Pauli-basis proof of nonnegativity `0 ≤ relaxationFunctional A B` for traceless
$2 \times 2$ complex matrices `A` (`\eqref{eq:topt2}`). -/
theorem qubit_relaxationFunctional_nonneg_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.trace = 0) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ relaxationFunctional A B := by
  rw [← pauliMatrix_pauliScalarCoord_pauliVecCoord A,
    ← pauliMatrix_pauliScalarCoord_pauliVecCoord B,
    (pauliScalarCoord_eq_zero_iff_trace_eq_zero A).mpr hA,
    relaxationFunctional_pauliMatrix_zero_left]
  have h1 := norm_inner_sq_le_complex (pauliVecCoord A) (pauliVecCoord B)
  have h2 := norm_inner_sq_le_complex (vecConj (pauliVecCoord A)) (pauliVecCoord B)
  rw [norm_vecConj] at h2; linarith

/-- Direct Pauli-basis proof of the upper bound `relaxationFunctional A B ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2`
for traceless $2 \times 2$ complex matrices `A` (`\eqref{eq:gBexTr0}`). -/
theorem qubit_relaxationFunctional_le_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.trace = 0) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    relaxationFunctional A B ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [← pauliMatrix_pauliScalarCoord_pauliVecCoord A,
    ← pauliMatrix_pauliScalarCoord_pauliVecCoord B,
    (pauliScalarCoord_eq_zero_iff_trace_eq_zero A).mpr hA,
    relaxationFunctional_pauliMatrix_zero_left, norm_pauliMatrix_sq, norm_pauliMatrix_sq]
  have h1 : 0 ≤ ‖⟪pauliVecCoord A, pauliVecCoord B⟫_ℂ‖ ^ 2 +
      ‖⟪vecConj (pauliVecCoord A), pauliVecCoord B⟫_ℂ‖ ^ 2 := by positivity
  have h2 : 0 ≤ ‖pauliVecCoord A‖ ^ 2 * ‖pauliScalarCoord B‖ ^ 2 := by positivity
  rw [norm_zero, zero_pow two_ne_zero, zero_add]; linarith

/-- Direct Pauli-basis proof of the sharp two-sided traceless qubit bounds:
`0 ≤ relaxationFunctional A B ∧ relaxationFunctional A B ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2` whenever
`A.trace = 0` (`\eqref{eq:topt2}`, `\eqref{eq:gBexTr0}`). -/
theorem qubit_relaxationFunctional_bounds_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.trace = 0) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ relaxationFunctional A B ∧ relaxationFunctional A B ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  ⟨qubit_relaxationFunctional_nonneg_of_trace_eq_zero hA B,
    qubit_relaxationFunctional_le_of_trace_eq_zero hA B⟩

private lemma pauli_single_ne_zero (i : Fin 3) : TauCeti.pauli (Pi.single i 1) ≠ 0 := by
  intro h
  have h0 : Pi.single i (1 : ℝ) = 0 := TauCeti.pauli_injective (by simpa using h)
  simpa using congrFun h0 i

/-- Parallel real spatial Pauli matrices `TauCeti.pauli (Pi.single 0 1)` attain `r(A, B) = 0`. -/
theorem qubit_relaxationFunctional_pauli_single_zero_self :
    relaxationFunctional (TauCeti.pauli (Pi.single 0 1)) (TauCeti.pauli (Pi.single 0 1)) = 0 := by
  rw [pauli_single_eq_pauliMatrix 0, relaxationFunctional_pauliMatrix_zero_left]
  simp [PiLp.norm_single, PiLp.inner_apply, PiLp.single_apply]; ring

/-- Orthogonal real spatial Pauli matrices `TauCeti.pauli (Pi.single 0 1)` and
`TauCeti.pauli (Pi.single 1 1)` attain `r(A, B) = ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem qubit_relaxationFunctional_pauli_single_zero_one :
    relaxationFunctional (TauCeti.pauli (Pi.single 0 1)) (TauCeti.pauli (Pi.single 1 1)) =
      ‖TauCeti.pauli (Pi.single 0 1)‖ ^ 2 * ‖TauCeti.pauli (Pi.single 1 1)‖ ^ 2 := by
  rw [pauli_single_eq_pauliMatrix 0, pauli_single_eq_pauliMatrix 1,
    relaxationFunctional_pauliMatrix_zero_left, norm_pauliMatrix_sq, norm_pauliMatrix_sq]
  simp [PiLp.inner_apply, PiLp.single_apply]

/-- Explicit nonzero Hermitian traceless $2 \times 2$ witness attaining `r(A, B) = 0`. -/
theorem exists_qubit_isHermitian_trace_eq_zero_relaxationFunctional_eq_zero :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.IsHermitian ∧ B.IsHermitian ∧ A.trace = 0 ∧ B.trace = 0 ∧
        relaxationFunctional A B = 0 :=
  ⟨TauCeti.pauli (Pi.single 0 1), TauCeti.pauli (Pi.single 0 1),
    pauli_single_ne_zero 0, pauli_single_ne_zero 0,
    TauCeti.isHermitian_pauli _, TauCeti.isHermitian_pauli _,
    TauCeti.trace_pauli _, TauCeti.trace_pauli _,
    qubit_relaxationFunctional_pauli_single_zero_self⟩

/-- Explicit nonzero Hermitian traceless $2 \times 2$ witness attaining
`r(A, B) = ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem exists_qubit_isHermitian_trace_eq_zero_relaxationFunctional_eq_norm_sq_mul :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.IsHermitian ∧ B.IsHermitian ∧ A.trace = 0 ∧ B.trace = 0 ∧
        relaxationFunctional A B = ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  ⟨TauCeti.pauli (Pi.single 0 1), TauCeti.pauli (Pi.single 1 1),
    pauli_single_ne_zero 0, pauli_single_ne_zero 1,
    TauCeti.isHermitian_pauli _, TauCeti.isHermitian_pauli _,
    TauCeti.trace_pauli _, TauCeti.trace_pauli _,
    qubit_relaxationFunctional_pauli_single_zero_one⟩

/-- Direct Pauli-basis proof of the general qubit upper bound:
`relaxationFunctional A B ≤ ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2` for all
`A, B : Matrix (Fin 2) (Fin 2) ℂ` (`\eqref{eq:kopt2-2}`). -/
theorem qubit_relaxationFunctional_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    relaxationFunctional A B ≤ ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [← pauliMatrix_pauliScalarCoord_pauliVecCoord A,
    ← pauliMatrix_pauliScalarCoord_pauliVecCoord B,
    relaxationFunctional_pauliMatrix_eq_re_crossProduct,
    norm_pauliMatrix_sq, norm_pauliMatrix_sq]
  let a₀ := pauliScalarCoord A
  let a := pauliVecCoord A
  let b₀ := pauliScalarCoord B
  let b := pauliVecCoord B
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * (‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪vecConj a, b⟫_ℂ‖ ^ 2) := by positivity
  have hre_le :
      -(a₀ * ⟪a, ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))⟫_ℂ).re ≤
        ‖a₀‖ * ‖a‖ * ‖vecRe b‖ * ‖vecIm b‖ := by
    refine (Complex.neg_re _ ▸ Complex.re_le_norm _).trans ?_
    rw [norm_neg]; exact norm_mul_inner_cross_le a₀ a b
  have hlem1 := qubit_upper_quadratic_le a b ‖a₀‖
  have hb0_nonneg : 0 ≤ ((1 + √2) / 2) * (‖a₀‖ ^ 2 + ‖a‖ ^ 2) * ‖b₀‖ ^ 2 := by positivity
  linarith

/-- Direct Pauli-basis proof of the general qubit lower bound via orthogonal projection
`Submodule.starProjection` onto `span ℂ {ofRealVec3 (vecRe b), ofRealVec3 (vecIm b)}`:
`((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B` for all
`A, B : Matrix (Fin 2) (Fin 2) ℂ` (`\eqref{eq:kopt2-2}`). -/
theorem qubit_le_relaxationFunctional (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B := by
  rw [← pauliMatrix_pauliScalarCoord_pauliVecCoord A,
    ← pauliMatrix_pauliScalarCoord_pauliVecCoord B,
    relaxationFunctional_pauliMatrix_eq_re_crossProduct,
    norm_pauliMatrix_sq, norm_pauliMatrix_sq]
  let a₀ := pauliScalarCoord A
  let a := pauliVecCoord A
  let b₀ := pauliScalarCoord B
  let b := pauliVecCoord B
  let uR := ofRealVec3 (vecRe b)
  let uI := ofRealVec3 (vecIm b)
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {uR, uI}
  let aPar := V.starProjection a
  let aPerp := a - V.starProjection a
  let c := ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))
  have huR_mem : uR ∈ V := Submodule.subset_span (by simp)
  have huI_mem : uI ∈ V := Submodule.subset_span (by simp)
  have hb_mem : b ∈ V :=
    eq_ofRealVec3_vecRe_add_I_smul_vecIm b ▸ V.add_mem huR_mem (V.smul_mem Complex.I huI_mem)
  have hcb_mem : vecConj b ∈ V :=
    vecConj_eq_ofRealVec3_vecRe_sub_I_smul_vecIm b ▸
      V.sub_mem huR_mem (V.smul_mem Complex.I huI_mem)
  have ha_decomp : a = aPar + aPerp := (add_sub_cancel _ _).symm
  have ha_pyth : ‖a‖ ^ 2 = ‖aPar‖ ^ 2 + ‖aPerp‖ ^ 2 := by
    have horth : ⟪aPar, aPerp⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (V.starProjection_inner_eq_zero a aPar (V.starProjection_apply_mem a))
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero aPar aPerp horth
    rw [← ha_decomp] at h; linarith
  have hinner_b : ⟪a, b⟫_ℂ = ⟪aPar, b⟫_ℂ := by
    conv_lhs => rw [ha_decomp]
    rw [inner_add_left, V.starProjection_inner_eq_zero a b hb_mem, add_zero]
  have hinner_cb : ‖⟪vecConj a, b⟫_ℂ‖ = ‖⟪aPar, vecConj b⟫_ℂ‖ := by
    have h1 : ⟪a, vecConj b⟫_ℂ = ⟪aPar, vecConj b⟫_ℂ := by
      conv_lhs => rw [ha_decomp]
      rw [inner_add_left, V.starProjection_inner_eq_zero a (vecConj b) hcb_mem, add_zero]
    rw [← norm_star, ← inner_vecConj_right, h1]
  have hcs_par :
      (1 / 2 : ℝ) * (‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪vecConj a, b⟫_ℂ‖ ^ 2) ≤ ‖aPar‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [hinner_b, hinner_cb]
    have h1 := norm_inner_sq_le_complex aPar b
    have h2 := norm_inner_sq_le_complex aPar (vecConj b)
    rw [norm_vecConj] at h2; linarith
  have hc_orth_V : V ≤ (ℂ ∙ c)ᗮ := by
    refine Submodule.span_le.mpr fun x hx ↦ ?_
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · dsimp only [uR, c]
      rw [inner_ofRealVec3, inner_crossProduct_real_left, Complex.ofReal_zero]
    · rw [Set.mem_singleton_iff.mp hx']
      dsimp only [uI, c]
      rw [inner_ofRealVec3, inner_crossProduct_real_right, Complex.ofReal_zero]
  have hinner_c : ⟪a, c⟫_ℂ = ⟪aPerp, c⟫_ℂ := by
    have hpar_c : ⟪aPar, c⟫_ℂ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp
        (hc_orth_V (V.starProjection_apply_mem a))
    conv_lhs => rw [ha_decomp]; rw [inner_add_left, hpar_c, zero_add]
  have hre_le : (a₀ * ⟪a, c⟫_ℂ).re ≤ ‖aPerp‖ * ‖uR‖ * ‖uI‖ * ‖a₀‖ := by
    rw [hinner_c]
    refine (Complex.re_le_norm _).trans ((norm_mul_inner_cross_le a₀ aPerp b).trans_eq ?_)
    simp only [uR, uI, norm_ofRealVec3]; ring
  have hlem2 := qubit_lower_quadratic_le ‖a₀‖ uR uI aPerp
  have hbsq : ‖uR‖ ^ 2 + ‖uI‖ ^ 2 = ‖b‖ ^ 2 := by
    simp only [uR, uI, norm_ofRealVec3]
    exact (norm_sq_eq_norm_vecRe_sq_add_norm_vecIm_sq b).symm
  rw [hbsq] at hlem2
  have hsqrt_gt : 1 < √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hextra : 0 ≤ ((√2 - 1) / 2) * (‖aPar‖ ^ 2 * ‖b‖ ^ 2 +
      (‖a₀‖ ^ 2 + ‖a‖ ^ 2) * ‖b₀‖ ^ 2) := mul_nonneg (by linarith) (by positivity)
  rw [ha_pyth] at hextra ⊢; linarith

/-- Direct Pauli-basis proof of the sharp two-sided general qubit bounds for all
`A, B : Matrix (Fin 2) (Fin 2) ℂ` (`\eqref{eq:kopt2-2}`). -/
theorem qubit_relaxationFunctional_bounds (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B ∧
      relaxationFunctional A B ≤ ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  ⟨qubit_le_relaxationFunctional A B, qubit_relaxationFunctional_le A B⟩

private lemma eval_pauli_orthonormal_witness (x s : ℝ) (j k : Fin 3) (hj0 : j ≠ 0) (hk0 : k ≠ 0)
    (hjk : j ≠ k)
    (hcross : WithLp.toLp 2 ((EuclideanSpace.single j (1 : ℝ)).ofLp ⨯₃
        (EuclideanSpace.single k (1 : ℝ)).ofLp) =
      s • EuclideanSpace.single 0 1) :
    let A := pauliMatrix (x : ℂ) (EuclideanSpace.single 0 1)
    let B := pauliMatrix 0 (EuclideanSpace.single j 1 + EuclideanSpace.single k Complex.I)
    relaxationFunctional A B = 2 - 2 * x * s ∧
      ‖A‖ ^ 2 = x ^ 2 + 1 ∧ ‖B‖ ^ 2 = 2 ∧ A ≠ 0 ∧ B ≠ 0 ∧ A.IsHermitian ∧ B.trace = 0 := by
  intro A B
  let a : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let b : EuclideanSpace ℂ (Fin 3) :=
    EuclideanSpace.single j 1 + EuclideanSpace.single k Complex.I
  have ha_norm : ‖a‖ ^ 2 = 1 := by simp [a, PiLp.norm_single]
  have hb_re : vecRe b = EuclideanSpace.single j 1 := by
    ext i; simp [b, PiLp.single_apply, apply_ite Complex.re]
  have hb_im : vecIm b = EuclideanSpace.single k 1 := by
    ext i; simp [b, PiLp.single_apply, apply_ite Complex.im]
  have hb_norm : ‖b‖ ^ 2 = 2 := by
    rw [norm_sq_eq_norm_vecRe_sq_add_norm_vecIm_sq, hb_re, hb_im]
    simp [PiLp.norm_single]; norm_num
  have hab : ⟪a, b⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [b, hj0.symm, hk0.symm]
  have hcab : ⟪vecConj a, b⟫_ℂ = 0 := by
    have hconj_a : vecConj a = a := by ext i; simp [a, PiLp.single_apply, apply_ite star]
    rw [hconj_a, hab]
  have hinner_c :
      ⟪a, ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))⟫_ℂ = (s : ℂ) := by
    rw [hb_re, hb_im, hcross, EuclideanSpace.inner_single_left]; simp
  have hr : relaxationFunctional A B = 2 - 2 * x * s := by
    dsimp only [A, B]
    rw [relaxationFunctional_pauliMatrix_eq_re_crossProduct]
    change ‖a‖ ^ 2 * ‖b‖ ^ 2 - (1 / 2) * (‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪vecConj a, b⟫_ℂ‖ ^ 2) -
        2 * ((x : ℂ) *
          ⟪a, ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))⟫_ℂ).re = _
    rw [ha_norm, hb_norm, hab, hcab, hinner_c, ← Complex.ofReal_mul, Complex.ofReal_re]
    norm_num; ring
  have hAnorm : ‖A‖ ^ 2 = x ^ 2 + 1 := by
    dsimp only [A]; rw [norm_pauliMatrix_sq, ha_norm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hBnorm : ‖B‖ ^ 2 = 2 := by
    dsimp only [B]; rw [norm_pauliMatrix_sq, hb_norm, norm_zero]; ring
  have hA_ne : A ≠ 0 := fun h ↦ by
    have hc := congrArg (fun M ↦ pauliVecCoord M 0) h; simp [A] at hc
  have hB_ne : B ≠ 0 := fun h ↦ by
    have hc := congrArg (fun M ↦ pauliVecCoord M j) h; simp [B, hjk.symm] at hc
  have hA_herm : A.IsHermitian := by
    have ha_real : a = ofRealVec3 (EuclideanSpace.single 0 1) := by
      ext i; fin_cases i <;> simp [a]
    dsimp only [A]; change (pauliMatrix (x : ℂ) a).IsHermitian
    rw [ha_real]; exact isHermitian_pauliMatrix_ofReal x _
  have hB_tr : B.trace = 0 := by simp [B]
  exact ⟨hr, hAnorm, hBnorm, hA_ne, hB_ne, hA_herm, hB_tr⟩

/-- First matrix in the Pauli-basis upper-bound witness (`a₀ = √2 - 1`, `a = (1, 0, 0)`). -/
def qubitUpperWitnessA : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliMatrix ((√2 - 1 : ℝ) : ℂ) (EuclideanSpace.single 0 1)

/-- Definitional expansion of `qubitUpperWitnessA`. -/
theorem qubitUpperWitnessA_def :
    qubitUpperWitnessA = pauliMatrix ((√2 - 1 : ℝ) : ℂ) (EuclideanSpace.single 0 1) := by rfl

/-- Second matrix in the Pauli-basis upper-bound witness (`b₀ = 0`, `b = (0, i, 1)`). -/
def qubitUpperWitnessB : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliMatrix 0 (EuclideanSpace.single 2 1 + EuclideanSpace.single 1 Complex.I)

/-- Definitional expansion of `qubitUpperWitnessB`. -/
theorem qubitUpperWitnessB_def :
    qubitUpperWitnessB =
      pauliMatrix 0 (EuclideanSpace.single 2 1 + EuclideanSpace.single 1 Complex.I) := by rfl

private lemma cross_e2_e1 :
    WithLp.toLp 2 ((EuclideanSpace.single 2 (1 : ℝ)).ofLp ⨯₃
        (EuclideanSpace.single 1 (1 : ℝ)).ofLp) =
      (-1 : ℝ) • EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [cross_apply]

private lemma cross_e1_e2 :
    WithLp.toLp 2 ((EuclideanSpace.single 1 (1 : ℝ)).ofLp ⨯₃
        (EuclideanSpace.single 2 (1 : ℝ)).ofLp) =
      (1 : ℝ) • EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [cross_apply]

/-- Exact attainment of the general upper bound `((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2` by
`(qubitUpperWitnessA, qubitUpperWitnessB)`. -/
theorem relaxationFunctional_qubitUpperWitness :
    relaxationFunctional qubitUpperWitnessA qubitUpperWitnessB =
      ((1 + √2) / 2) * ‖qubitUpperWitnessA‖ ^ 2 * ‖qubitUpperWitnessB‖ ^ 2 := by
  obtain ⟨hr, hA, hB, -⟩ :=
    eval_pauli_orthonormal_witness (√2 - 1) (-1) 2 1 (by decide) (by decide) (by decide)
      cross_e2_e1
  rw [qubitUpperWitnessA_def, qubitUpperWitnessB_def, hr, hA, hB]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  linear_combination -(√2 - 1) * hsq2

/-- Existence of nonzero $2 \times 2$ complex matrices (with `A` Hermitian and `B` traceless)
attaining the sharp general upper bound `((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem exists_qubit_relaxationFunctional_eq_upper_bound :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.IsHermitian ∧ B.trace = 0 ∧
        relaxationFunctional A B = ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  obtain ⟨_, _, _, hA_ne, hB_ne, hA_herm, hB_tr⟩ :=
    eval_pauli_orthonormal_witness (√2 - 1) (-1) 2 1 (by decide) (by decide) (by decide)
      cross_e2_e1
  exact ⟨qubitUpperWitnessA, qubitUpperWitnessB, hA_ne, hB_ne, hA_herm, hB_tr,
    relaxationFunctional_qubitUpperWitness⟩

/-- First matrix in the Pauli-basis lower-bound witness (`a₀ = √2 + 1`, `a = (1, 0, 0)`). -/
def qubitLowerWitnessA : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliMatrix ((√2 + 1 : ℝ) : ℂ) (EuclideanSpace.single 0 1)

/-- Definitional expansion of `qubitLowerWitnessA`. -/
theorem qubitLowerWitnessA_def :
    qubitLowerWitnessA = pauliMatrix ((√2 + 1 : ℝ) : ℂ) (EuclideanSpace.single 0 1) := by rfl

/-- Second matrix in the Pauli-basis lower-bound witness (`b₀ = 0`, `b = (0, 1, i)`). -/
def qubitLowerWitnessB : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliMatrix 0 (EuclideanSpace.single 1 1 + EuclideanSpace.single 2 Complex.I)

/-- Definitional expansion of `qubitLowerWitnessB`. -/
theorem qubitLowerWitnessB_def :
    qubitLowerWitnessB =
      pauliMatrix 0 (EuclideanSpace.single 1 1 + EuclideanSpace.single 2 Complex.I) := by rfl

/-- Exact attainment of the general lower bound `((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2` by
`(qubitLowerWitnessA, qubitLowerWitnessB)`. -/
theorem relaxationFunctional_qubitLowerWitness :
    relaxationFunctional qubitLowerWitnessA qubitLowerWitnessB =
      ((1 - √2) / 2) * ‖qubitLowerWitnessA‖ ^ 2 * ‖qubitLowerWitnessB‖ ^ 2 := by
  obtain ⟨hr, hA, hB, -⟩ :=
    eval_pauli_orthonormal_witness (√2 + 1) 1 1 2 (by decide) (by decide) (by decide)
      cross_e1_e2
  rw [qubitLowerWitnessA_def, qubitLowerWitnessB_def, hr, hA, hB]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  linear_combination (√2 + 1) * hsq2

/-- Existence of nonzero $2 \times 2$ complex matrices (with `A` Hermitian and `B` traceless)
attaining the sharp general lower bound `((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem exists_qubit_relaxationFunctional_eq_lower_bound :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.IsHermitian ∧ B.trace = 0 ∧
        relaxationFunctional A B = ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  obtain ⟨_, _, _, hA_ne, hB_ne, hA_herm, hB_tr⟩ :=
    eval_pauli_orthonormal_witness (√2 + 1) 1 1 2 (by decide) (by decide) (by decide)
      cross_e1_e2
  exact ⟨qubitLowerWitnessA, qubitLowerWitnessB, hA_ne, hB_ne, hA_herm, hB_tr,
    relaxationFunctional_qubitLowerWitness⟩

/-- Pairing `qubitLowerWitnessA` (`a₀ = √2 + 1`, `a = e₀`) with the left-handed `B` matrix
`qubitUpperWitnessB` (`b_R = e₂`, `b_I = e₁`, `b₀ = 0`) yields `4 + 2 * √2 > 0` rather than
the negative lower bound `((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem qubit_leftHanded_lower_witness_ne_lower_bound :
    relaxationFunctional qubitLowerWitnessA qubitUpperWitnessB ≠
      ((1 - √2) / 2) * ‖qubitLowerWitnessA‖ ^ 2 * ‖qubitUpperWitnessB‖ ^ 2 := by
  obtain ⟨hr, hA, hB, -⟩ :=
    eval_pauli_orthonormal_witness (√2 + 1) (-1) 2 1 (by decide) (by decide) (by decide)
      cross_e2_e1
  rw [qubitLowerWitnessA_def, qubitUpperWitnessB_def, hr, hA, hB]
  have hsqrt_gt : 1 < √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hrhs_le : ((1 - √2) / 2) * ((√2 + 1) ^ 2 + 1) * 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) zero_le_two
  intro heq; linarith

end Papers.arxiv_2106_08016
