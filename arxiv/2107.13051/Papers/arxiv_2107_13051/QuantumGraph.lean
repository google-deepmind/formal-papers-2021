module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Engelthaler, Isaac Hellerman, Tori
   Hudgins, "A combinatorial approach to counting primitive periodic and primitive pseudo orbits
   on circulant graphs", arXiv:2107.13051, https://arxiv.org/abs/2107.13051. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2107_13051.Basic
public import Papers.arxiv_2107_13051.QuantumMeanValue

import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Order.Interval.Finset.Nat

/-!
# Directed 4-Regular DFT Quantum Graphs and the Characteristic-Polynomial Variance Theorem

Formalizes the general 4-regular directed quantum graph model, secular equation, characteristic
polynomial, Riemann–Siegel lookalike symmetry, existence of positive `ℚ`-linearly independent
metric bond lengths, and the first-principles Harrison–Hudgins coefficient-variance formula from
Section 5 (`Quantum Circulant Graphs`) of Engelthaler, Hellerman, and Hudgins
(`arXiv:2107.13051v2`):

1. **Port labelings (`FourRegularPortLabeling`) and `C_n^+(a₁, a₂)` instantiation**: indexes the
   two outgoing and two incoming bonds at each vertex by `Fin 2`, proves `Fintype.card (Bond D) =
   2 * Fintype.card V`, and constructs `twoArcPortLabeling` on `Digraph.twoArcCirculant n a₁ a₂`.
2. **DFT bond scattering matrix (`dftBondScattering`)**: assembles local `2 × 2` DFT vertex
   scattering matrices into the `B × B` bond scattering matrix `S`, proving `S * Sᴴ = 1`,
   `Sᴴ * S = 1`, and `S ∈ Matrix.unitaryGroup (Bond D) ℂ`.
3. **Phase matrix, quantum evolution, secular equation, and characteristic polynomial**: defines
   `bondPhaseMatrix`, `quantumEvolution`, `quantumSpectrum`, `quantumCharPoly`, and
   `quantumCharCoeff`; proves the secular equation equivalence, `a_0(k) = 1`, `‖a_B(k)‖ = 1`,
   mean-value vanishing for `1 ≤ l ≤ B`, and the Riemann–Siegel lookalike formula
   `a_l(k) = a_B(k) * star (a_{B - l}(k))` and `‖a_l(k)‖ ^ 2 = ‖a_{B - l}(k)‖ ^ 2`.
4. **Existence of positive `ℚ`-linearly independent bond lengths**: proves
   `exists_pos_linearIndependent_bondLengths` via a `ℚ`-basis of `ℝ` (`Real.rank_rat_real`), and
   deduces injectivity of subset metric lengths.
5. **First-principles proof of the variance formula (`\eqref{eq:varianceeq}`)**: proves
   `tendsto_timeAvg_norm_quantumCharCoeff_sq` expressing `⟨|a_l|^2⟩` in terms of primitive
   self-intersection-free pseudo orbits and primitive pseudo orbits with only `N` 2-encounters of
   length zero.

All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13051.FourRegularPortLabeling`,
  `Papers.arxiv_2107_13051.twoArcPortLabeling`
- `Papers.arxiv_2107_13051.dftBondScattering`,
  `Papers.arxiv_2107_13051.dftBondScattering_mul_conjTranspose`,
  `Papers.arxiv_2107_13051.dftBondScattering_conjTranspose_mul`,
  `Papers.arxiv_2107_13051.dftBondScattering_mem_unitaryGroup`
- `Papers.arxiv_2107_13051.bondPhaseMatrix`, `Papers.arxiv_2107_13051.quantumEvolution`,
  `Papers.arxiv_2107_13051.quantumSpectrum`, `Papers.arxiv_2107_13051.quantumCharPoly`,
  `Papers.arxiv_2107_13051.quantumCharCoeff`
- `Papers.arxiv_2107_13051.tendsto_timeAvg_quantumCharCoeff_zero`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_quantumCharCoeff_of_pos`,
  `Papers.arxiv_2107_13051.not_tendsto_timeAvg_quantumCharCoeff_of_pos_one`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_norm_quantumCharCoeff_top_sq`,
  `Papers.arxiv_2107_13051.unitary_charpoly_coeff_sub`,
  `Papers.arxiv_2107_13051.quantumCharCoeff_eq_top_mul_star`,
  `Papers.arxiv_2107_13051.norm_quantumCharCoeff_sq_symm`
- `Papers.arxiv_2107_13051.exists_pos_linearIndependent_bondLengths`,
  `Papers.arxiv_2107_13051.quantumCharCoeff_top_mean_discrepancy_five`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_norm_quantumCharCoeff_sq`

## Source correspondence

- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 5, lines 945–978,
  `\eqref{eq:DFTmatrix}`–`\eqref{eq:secularequation}`): `FourRegularPortLabeling`,
  `twoArcPortLabeling`, `dftBondScattering`, `bondPhaseMatrix`, `quantumEvolution`,
  `quantumSpectrum`, `quantumCharPoly`, `quantumCharCoeff`,
  `quantumCharPoly_eval_one_eq_zero_iff`, `tendsto_timeAvg_quantumCharCoeff_zero`,
  `tendsto_timeAvg_quantumCharCoeff_of_pos`,
  `not_tendsto_timeAvg_quantumCharCoeff_of_pos_one`,
  `tendsto_timeAvg_norm_quantumCharCoeff_top_sq`,
  `quantumCharCoeff_top_mean_discrepancy_five`.
- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 5, lines 979–990 & 1142–1143,
  `\eqref{eq:varianceeq}`): `unitary_charpoly_coeff_sub`, `quantumCharCoeff_eq_top_mul_star`,
  `norm_quantumCharCoeff_sq_symm`, `exists_pos_linearIndependent_bondLengths`,
  `tendsto_timeAvg_norm_quantumCharCoeff_sq`, `card_primNoSelfInt_length_zero`.

## Formalization Notes

- In Section 5 (line 978 of `arXiv:2107.13051v2`), the introductory summary of
  Band–Harrison–Joyner writes `\langle a_0 \rangle = \langle a_B \rangle = 1`. Since
  `a_B(k) = (-1) ^ B * det(U(k)) = (-1) ^ B * det(S) * exp(i * (∑_b L_b) * k)`, for strictly
  positive bond lengths `L_b > 0` on a graph with `B ≥ 1` bonds the `k`-average satisfies
  `\langle a_B \rangle = 0` (`tendsto_timeAvg_quantumCharCoeff_of_pos`,
  `not_tendsto_timeAvg_quantumCharCoeff_of_pos_one`, and the `C_5^+(1, 2)` witness
  `quantumCharCoeff_top_mean_discrepancy_five`), whereas `\langle a_0 \rangle = 1`
  (`tendsto_timeAvg_quantumCharCoeff_zero`) and
  `\langle |a_0|^2 \rangle = \langle |a_B|^2 \rangle = 1`
  (`tendsto_timeAvg_norm_quantumCharCoeff_top_sq`, matching line 1143 of `arXiv:2107.13051v2`).
-/

public section

namespace Papers.arxiv_2107_13051

open Complex Filter Matrix MeasureTheory Polynomial Topology
open scoped Matrix

/-! ### 1. Port Labelings for 4-Regular Digraphs and Two-Arc Circulants -/

/-- Local port labeling at each vertex of a 2-in, 2-out (`4`-regular) digraph `D`, indexing the
two outgoing bonds and two incoming bonds at every vertex `v` by `Fin 2`. -/
structure FourRegularPortLabeling {V : Type*} (D : Digraph V) where
  /-- Local bijection indexing the two outgoing bonds at each vertex `v`. -/
  outPort : ∀ v : V, { b : Bond D // b.origin = v } ≃ Fin 2
  /-- Local bijection indexing the two incoming bonds at each vertex `v`. -/
  inPort : ∀ v : V, { b : Bond D // b.term = v } ≃ Fin 2

/-- Every finite digraph admitting a `FourRegularPortLabeling` has `2 * Fintype.card V` bonds. -/
theorem FourRegularPortLabeling.card_bond {V : Type*} {D : Digraph V} [Fintype V]
    [DecidableRel D.Adj] (P : FourRegularPortLabeling D) :
    Fintype.card (Bond D) = 2 * Fintype.card V := by
  classical
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv Bond.origin).symm, Fintype.card_sigma]
  have hfib : ∀ v : V, Fintype.card { b : Bond D // b.origin = v } = 2 := fun v ↦ by
    rw [Fintype.card_congr (P.outPort v), Fintype.card_fin]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private lemma twoArcInBondLeft_ne_right {n a₁ a₂ : ℕ} (ha₁₂ : a₁ < a₂) (ha₂ : a₂ < n)
    (v : ZMod n) :
    twoArcBondLeft (a₁ := a₁) (a₂ := a₂) (v - (a₁ : ZMod n)) ≠
      twoArcBondRight (a₁ := a₁) (a₂ := a₂) (v - (a₂ : ZMod n)) := fun h ↦ by
  have harc := congrArg Bond.arc h
  rw [twoArcBondLeft_arc (ha₁₂.trans ha₂), twoArcBondRight_arc ha₂] at harc; omega

/-- Canonical `FourRegularPortLabeling` on `Digraph.twoArcCirculant n a₁ a₂` for `a₁ < a₂ < n`,
assigning port `0` to step-`a₁` bonds and port `1` to step-`a₂` bonds. -/
def twoArcPortLabeling {n a₁ a₂ : ℕ} (ha₁₂ : a₁ < a₂) (ha₂ : a₂ < n) :
    FourRegularPortLabeling (Digraph.twoArcCirculant n a₁ a₂) where
  outPort v :=
    { toFun := fun b ↦ if b.1 = twoArcBondLeft v then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨twoArcBondLeft v, rfl⟩ else ⟨twoArcBondRight v, rfl⟩
      left_inv := fun ⟨b, hb⟩ ↦ by
        rcases bond_eq_twoArcBondLeft_or_right b with h | h
        · ext1; simp [h.trans (congrArg twoArcBondLeft hb)]
        · ext1; simp [h.trans (congrArg twoArcBondRight hb),
            (twoArcBondLeft_ne_twoArcBondRight ha₁₂ ha₂ v).symm]
      right_inv := fun i ↦ by
        fin_cases i <;> simp [(twoArcBondLeft_ne_twoArcBondRight ha₁₂ ha₂ v).symm] }
  inPort v :=
    { toFun := fun b ↦ if b.1 = twoArcBondLeft (v - (a₁ : ZMod n)) then 0 else 1
      invFun := fun i ↦
        if i = 0 then ⟨twoArcBondLeft (v - (a₁ : ZMod n)), sub_add_cancel v _⟩
        else ⟨twoArcBondRight (v - (a₂ : ZMod n)), sub_add_cancel v _⟩
      left_inv := fun ⟨b, hb⟩ ↦ by
        rcases bond_eq_twoArcBondLeft_or_right b with h | h
        · have horig : b.origin = v - (a₁ : ZMod n) := eq_sub_of_add_eq <| by
            rw [← twoArcBondLeft_term (a₁ := a₁) (a₂ := a₂), ← h, hb]
          ext1; simp [h.trans (congrArg twoArcBondLeft horig)]
        · have horig : b.origin = v - (a₂ : ZMod n) := eq_sub_of_add_eq <| by
            rw [← twoArcBondRight_term (a₁ := a₁) (a₂ := a₂), ← h, hb]
          ext1; simp [h.trans (congrArg twoArcBondRight horig),
            (twoArcInBondLeft_ne_right ha₁₂ ha₂ v).symm]
      right_inv := fun i ↦ by
        fin_cases i <;> simp [(twoArcInBondLeft_ne_right ha₁₂ ha₂ v).symm] }

section TwoArcPortSimp
variable {n a₁ a₂ : ℕ} (ha₁₂ : a₁ < a₂) (ha₂ : a₂ < n) (v : ZMod n)

@[simp] theorem twoArcPortLabeling_outPort_left :
    (twoArcPortLabeling ha₁₂ ha₂).outPort v ⟨twoArcBondLeft v, rfl⟩ = 0 := by
  simp [twoArcPortLabeling]

@[simp] theorem twoArcPortLabeling_outPort_right :
    (twoArcPortLabeling ha₁₂ ha₂).outPort v ⟨twoArcBondRight v, rfl⟩ = 1 := by
  simp [twoArcPortLabeling, (twoArcBondLeft_ne_twoArcBondRight ha₁₂ ha₂ v).symm]

@[simp] theorem twoArcPortLabeling_outPort_symm_zero :
    ((twoArcPortLabeling ha₁₂ ha₂).outPort v).symm 0 = ⟨twoArcBondLeft v, rfl⟩ := by rfl

@[simp] theorem twoArcPortLabeling_outPort_symm_one :
    ((twoArcPortLabeling ha₁₂ ha₂).outPort v).symm 1 = ⟨twoArcBondRight v, rfl⟩ := by rfl

@[simp] theorem twoArcPortLabeling_inPort_left :
    (twoArcPortLabeling ha₁₂ ha₂).inPort v
      ⟨twoArcBondLeft (v - (a₁ : ZMod n)), sub_add_cancel v _⟩ = 0 := by
  simp [twoArcPortLabeling]

@[simp] theorem twoArcPortLabeling_inPort_right :
    (twoArcPortLabeling ha₁₂ ha₂).inPort v
      ⟨twoArcBondRight (v - (a₂ : ZMod n)), sub_add_cancel v _⟩ = 1 := by
  simp [twoArcPortLabeling, (twoArcInBondLeft_ne_right ha₁₂ ha₂ v).symm]

@[simp] theorem twoArcPortLabeling_inPort_symm_zero :
    ((twoArcPortLabeling ha₁₂ ha₂).inPort v).symm 0 =
      ⟨twoArcBondLeft (v - (a₁ : ZMod n)), sub_add_cancel v _⟩ := by rfl

@[simp] theorem twoArcPortLabeling_inPort_symm_one :
    ((twoArcPortLabeling ha₁₂ ha₂).inPort v).symm 1 =
      ⟨twoArcBondRight (v - (a₂ : ZMod n)), sub_add_cancel v _⟩ := by rfl

end TwoArcPortSimp

/-! ### 2. The DFT Bond Scattering Matrix -/

/-- The `B × B` DFT bond scattering matrix collecting the `2 × 2` DFT vertex scattering matrices
across all vertices of a 4-regular digraph `D`. -/
noncomputable def dftBondScattering {V : Type*} {D : Digraph V} [DecidableEq V]
    (P : FourRegularPortLabeling D) : Matrix (Bond D) (Bond D) ℂ :=
  Matrix.of fun b' b ↦
    if h : b.term = b'.origin then
      dft2 (P.outPort b'.origin ⟨b', rfl⟩) (P.inPort b'.origin ⟨b, h⟩)
    else 0

@[simp] theorem dftBondScattering_apply {V : Type*} {D : Digraph V} [DecidableEq V]
    (P : FourRegularPortLabeling D) (b' b : Bond D) :
    dftBondScattering P b' b =
      if h : b.term = b'.origin then
        dft2 (P.outPort b'.origin ⟨b', rfl⟩) (P.inPort b'.origin ⟨b, h⟩)
      else 0 := by rfl

/-- When `b.term = b'.origin`, `dftBondScattering P b' b` equals the corresponding `dft2` entry. -/
theorem dftBondScattering_of_eq {V : Type*} {D : Digraph V} [DecidableEq V]
    (P : FourRegularPortLabeling D) {b' b : Bond D} (h : b.term = b'.origin) :
    dftBondScattering P b' b =
      dft2 (P.outPort b'.origin ⟨b', rfl⟩) (P.inPort b'.origin ⟨b, h⟩) := by
  exact dite_eq_left h

/-- When `b.term ≠ b'.origin`, `dftBondScattering P b' b` vanishes. -/
theorem dftBondScattering_of_ne {V : Type*} {D : Digraph V} [DecidableEq V]
    (P : FourRegularPortLabeling D) {b' b : Bond D} (h : b.term ≠ b'.origin) :
    dftBondScattering P b' b = 0 := by
  exact dite_eq_right h

private lemma dftBondScattering_eq_of_vertex {V : Type*} {D : Digraph V} [DecidableEq V]
    (P : FourRegularPortLabeling D) {b' b : Bond D} {v : V}
    (ho : b'.origin = v) (ht : b.term = v) :
    dftBondScattering P b' b = dft2 (P.outPort v ⟨b', ho⟩) (P.inPort v ⟨b, ht⟩) := by
  subst ho; exact dite_eq_left ht

section Unitarity
variable {V : Type*} {D : Digraph V} [Fintype V] [DecidableEq V] [DecidableRel D.Adj]

/-- The DFT bond scattering matrix satisfies `S * Sᴴ = 1`. -/
theorem dftBondScattering_mul_conjTranspose (P : FourRegularPortLabeling D) :
    dftBondScattering P * (dftBondScattering P)ᴴ = 1 := by
  ext b₁ b₂; rw [Matrix.mul_apply]
  by_cases horig : b₁.origin = b₂.origin
  · let v := b₁.origin
    have ho₁ : b₁.origin = v := rfl
    have ho₂ : b₂.origin = v := horig.symm
    have h1 : (∑ b : Bond D, dftBondScattering P b₁ b * (dftBondScattering P)ᴴ b b₂) =
        ∑ b ∈ Finset.univ.filter (fun b : Bond D ↦ b.term = v),
          dftBondScattering P b₁ b * (dftBondScattering P)ᴴ b b₂ := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
      rw [dftBondScattering_of_ne P (by simpa [v] using hb), zero_mul]
    have h2 : (∑ b ∈ Finset.univ.filter (fun b : Bond D ↦ b.term = v),
          dftBondScattering P b₁ b * (dftBondScattering P)ᴴ b b₂) =
        ∑ b : { b : Bond D // b.term = v },
          dftBondScattering P b₁ b.1 * (dftBondScattering P)ᴴ b.1 b₂ :=
      Finset.sum_subtype _ (fun _ ↦ by simp) _
    have hreindex : (∑ b : { b : Bond D // b.term = v },
          dftBondScattering P b₁ b.1 * (dftBondScattering P)ᴴ b.1 b₂) =
        ∑ j : Fin 2, dft2 (P.outPort v ⟨b₁, ho₁⟩) j * (dft2ᴴ j (P.outPort v ⟨b₂, ho₂⟩)) := by
      refine Fintype.sum_equiv (P.inPort v) _ _ fun b ↦ ?_
      simp only [Matrix.conjTranspose_apply]
      rw [dftBondScattering_eq_of_vertex P ho₁ b.2, dftBondScattering_eq_of_vertex P ho₂ b.2]
    rw [h1, h2, hreindex, ← Matrix.mul_apply, dft2_mul_conjTranspose, Matrix.one_apply,
      Matrix.one_apply]
    simp [(P.outPort v).injective.eq_iff, Subtype.ext_iff]
  · have hsum : (∑ b : Bond D, dftBondScattering P b₁ b * (dftBondScattering P)ᴴ b b₂) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases ht : b.term = b₁.origin
      · rw [Matrix.conjTranspose_apply,
          dftBondScattering_of_ne P (fun h2 ↦ horig (ht.symm.trans h2)), star_zero, mul_zero]
      · rw [dftBondScattering_of_ne P ht, zero_mul]
    rw [hsum, Matrix.one_apply_ne (fun h ↦ horig (congrArg Bond.origin h))]

/-- The DFT bond scattering matrix belongs to `Matrix.unitaryGroup (Bond D) ℂ`. -/
theorem dftBondScattering_mem_unitaryGroup (P : FourRegularPortLabeling D) :
    dftBondScattering P ∈ Matrix.unitaryGroup (Bond D) ℂ :=
  (Matrix.mem_unitaryGroup_iff).2 <| by
    rw [Matrix.star_eq_conjTranspose, dftBondScattering_mul_conjTranspose]

/-- The DFT bond scattering matrix satisfies `Sᴴ * S = 1`. -/
theorem dftBondScattering_conjTranspose_mul (P : FourRegularPortLabeling D) :
    (dftBondScattering P)ᴴ * dftBondScattering P = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff').mp (dftBondScattering_mem_unitaryGroup P)

end Unitarity

/-! ### 3. Phase Matrix, Quantum Evolution, Secular Equation, and Characteristic Polynomial -/

/-- Diagonal bond-phase matrix `diag(e^{i k L_b})` for metric bond lengths `L : Bond D → ℝ`. -/
noncomputable def bondPhaseMatrix {V : Type*} {D : Digraph V} [DecidableEq V]
    (L : Bond D → ℝ) (k : ℝ) : Matrix (Bond D) (Bond D) ℂ :=
  Matrix.diagonal fun b ↦ Complex.exp (Complex.I * (k : ℂ) * (L b : ℂ))

lemma bondPhaseMatrix_def {V : Type*} {D : Digraph V} [DecidableEq V]
    (L : Bond D → ℝ) (k : ℝ) :
    bondPhaseMatrix L k =
      Matrix.diagonal fun b ↦ Complex.exp (Complex.I * (k : ℂ) * (L b : ℂ)) := by rfl

@[simp] theorem bondPhaseMatrix_apply_same {V : Type*} {D : Digraph V} [DecidableEq V]
    (L : Bond D → ℝ) (k : ℝ) (b : Bond D) :
    bondPhaseMatrix L k b b = Complex.exp (Complex.I * (k : ℂ) * (L b : ℂ)) := by
  rw [bondPhaseMatrix_def, Matrix.diagonal_apply_eq]

theorem bondPhaseMatrix_apply_of_ne {V : Type*} {D : Digraph V} [DecidableEq V]
    (L : Bond D → ℝ) (k : ℝ) {b' b : Bond D} (h : b' ≠ b) :
    bondPhaseMatrix L k b' b = 0 := by
  rw [bondPhaseMatrix_def, Matrix.diagonal_apply_ne _ h]

section EvolutionAndCharPoly
variable {V : Type*} {D : Digraph V} [Fintype V] [DecidableEq V] [DecidableRel D.Adj]

/-- The diagonal bond-phase matrix `bondPhaseMatrix L k` is unitary. -/
theorem bondPhaseMatrix_mem_unitaryGroup (L : Bond D → ℝ) (k : ℝ) :
    bondPhaseMatrix L k ∈ Matrix.unitaryGroup (Bond D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, bondPhaseMatrix_def,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  suffices (fun b : Bond D ↦
      Complex.exp (Complex.I * (k : ℂ) * (L b : ℂ)) *
        (star fun b : Bond D ↦ Complex.exp (Complex.I * (k : ℂ) * (L b : ℂ))) b) =
      fun _ ↦ 1 by rw [this, Matrix.diagonal_one]
  funext b
  simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h0 : Complex.I * (k : ℂ) * (L b : ℂ) +
      (starRingEnd ℂ) (Complex.I * (k : ℂ) * (L b : ℂ)) = 0 := by
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [h0, Complex.exp_zero]

/-- Quantum bond evolution matrix `U(k) = S * diag(e^{i k L_b})` of a 4-regular quantum graph. -/
noncomputable def quantumEvolution (P : FourRegularPortLabeling D) (L : Bond D → ℝ) (k : ℝ) :
    Matrix (Bond D) (Bond D) ℂ :=
  dftBondScattering P * bondPhaseMatrix L k

lemma quantumEvolution_def (P : FourRegularPortLabeling D) (L : Bond D → ℝ) (k : ℝ) :
    quantumEvolution P L k = dftBondScattering P * bondPhaseMatrix L k := by rfl

@[simp] theorem quantumEvolution_apply (P : FourRegularPortLabeling D) (L : Bond D → ℝ) (k : ℝ)
    (b' b : Bond D) :
    quantumEvolution P L k b' b =
      dftBondScattering P b' b * Complex.exp (Complex.I * (k : ℂ) * (L b : ℂ)) := by
  rw [quantumEvolution_def, bondPhaseMatrix_def, Matrix.mul_diagonal]

/-- The quantum evolution matrix `quantumEvolution P L k` is unitary for every `k : ℝ`. -/
theorem quantumEvolution_mem_unitaryGroup (P : FourRegularPortLabeling D) (L : Bond D → ℝ)
    (k : ℝ) : quantumEvolution P L k ∈ Matrix.unitaryGroup (Bond D) ℂ :=
  Submonoid.mul_mem _ (dftBondScattering_mem_unitaryGroup P) (bondPhaseMatrix_mem_unitaryGroup L k)

/-- The quantum spectrum of `(D, P, L)`: the set of values `k ^ 2` where `k : ℝ` satisfies the
secular equation `det (1 - U(k)) = 0`. -/
def quantumSpectrum (P : FourRegularPortLabeling D) (L : Bond D → ℝ) : Set ℝ :=
  { E : ℝ | ∃ k : ℝ,
      k ^ 2 = E ∧ ((1 : Matrix (Bond D) (Bond D) ℂ) - quantumEvolution P L k).det = 0 }

@[simp] theorem mem_quantumSpectrum_iff (P : FourRegularPortLabeling D) (L : Bond D → ℝ)
    (E : ℝ) :
    E ∈ quantumSpectrum P L ↔ ∃ k : ℝ,
      k ^ 2 = E ∧ ((1 : Matrix (Bond D) (Bond D) ℂ) - quantumEvolution P L k).det = 0 := by rfl

/-- Characteristic polynomial `F_ζ(k) = det(ζ I - U(k))` of the quantum evolution matrix `U(k)`. -/
noncomputable def quantumCharPoly (P : FourRegularPortLabeling D) (L : Bond D → ℝ) (k : ℝ) :
    Polynomial ℂ :=
  (quantumEvolution P L k).charpoly

lemma quantumCharPoly_def (P : FourRegularPortLabeling D) (L : Bond D → ℝ) (k : ℝ) :
    quantumCharPoly P L k = (quantumEvolution P L k).charpoly := by rfl

/-- The `l`-th characteristic polynomial coefficient `a_l(k)` (the coefficient of `ζ ^ (B - l)` in
`quantumCharPoly P L k`, where `B = Fintype.card (Bond D)`). -/
noncomputable def quantumCharCoeff (P : FourRegularPortLabeling D) (L : Bond D → ℝ) (l : ℕ)
    (k : ℝ) : ℂ :=
  (quantumCharPoly P L k).coeff (Fintype.card (Bond D) - l)

lemma quantumCharCoeff_def (P : FourRegularPortLabeling D) (L : Bond D → ℝ) (l : ℕ) (k : ℝ) :
    quantumCharCoeff P L l k = (quantumCharPoly P L k).coeff (Fintype.card (Bond D) - l) := by rfl

/-- Evaluating `quantumCharPoly P L k` at `ζ : ℂ` yields `det (ζ • 1 - quantumEvolution P L k)`. -/
theorem eval_quantumCharPoly (P : FourRegularPortLabeling D) (L : Bond D → ℝ) (k : ℝ) (ζ : ℂ) :
    (quantumCharPoly P L k).eval ζ =
      (ζ • (1 : Matrix (Bond D) (Bond D) ℂ) - quantumEvolution P L k).det := by
  rw [quantumCharPoly_def, Matrix.eval_charpoly]
  congr 2; ext b' b; by_cases h : b' = b <;> simp [h]

/-- Expansion of `F_ζ(k)` in powers `ζ ^ (B - l)` with coefficients `quantumCharCoeff P L l k`. -/
theorem eval_quantumCharPoly_eq_sum (P : FourRegularPortLabeling D) (L : Bond D → ℝ) (k : ℝ)
    (ζ : ℂ) :
    (quantumCharPoly P L k).eval ζ =
      ∑ l ∈ Finset.range (Fintype.card (Bond D) + 1),
        quantumCharCoeff P L l k * ζ ^ (Fintype.card (Bond D) - l) := by
  have hdeg : (quantumCharPoly P L k).natDegree = Fintype.card (Bond D) := by
    rw [quantumCharPoly_def]; exact Matrix.charpoly_natDegree_eq_dim _
  rw [Polynomial.eval_eq_sum_range, hdeg, ← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [quantumCharCoeff_def]

/-- Secular equation characterization: `(quantumCharPoly P L k).eval 1 = 0` holds if and only if
`det (1 - quantumEvolution P L k) = 0`. -/
theorem quantumCharPoly_eval_one_eq_zero_iff (P : FourRegularPortLabeling D) (L : Bond D → ℝ)
    (k : ℝ) :
    (quantumCharPoly P L k).eval 1 = 0 ↔
      ((1 : Matrix (Bond D) (Bond D) ℂ) - quantumEvolution P L k).det = 0 := by
  rw [eval_quantumCharPoly, one_smul]

/-- The leading coefficient `a_0(k)` of the characteristic polynomial is identically `1`. -/
@[simp] theorem quantumCharCoeff_zero (P : FourRegularPortLabeling D) (L : Bond D → ℝ) (k : ℝ) :
    quantumCharCoeff P L 0 k = 1 := by
  rw [quantumCharCoeff_def, Nat.sub_zero, quantumCharPoly_def,
    ← Matrix.charpoly_natDegree_eq_dim (quantumEvolution P L k)]
  exact (Matrix.charpoly_monic (quantumEvolution P L k)).leadingCoeff

/-- The top-index coefficient `a_B(k)` equals `(-1) ^ B * det(U(k))`. -/
theorem quantumCharCoeff_top (P : FourRegularPortLabeling D) (L : Bond D → ℝ) (k : ℝ) :
    quantumCharCoeff P L (Fintype.card (Bond D)) k =
      (-1 : ℂ) ^ Fintype.card (Bond D) * (quantumEvolution P L k).det := by
  rw [quantumCharCoeff_def, Nat.sub_self, quantumCharPoly_def,
    Matrix.det_eq_sign_charpoly_coeff (quantumEvolution P L k), ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]

end EvolutionAndCharPoly

private lemma norm_det_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U.det‖ = 1 := by
  have hmul : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
  have hdet : U.det * star U.det = 1 := by
    have h1 := congrArg Matrix.det hmul
    rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
  have hnorm_sq : ‖U.det‖ * ‖U.det‖ = 1 := by
    have h2 := congrArg norm hdet
    rwa [norm_mul, norm_star, norm_one] at h2
  nlinarith [norm_nonneg U.det]

/-- Riemann–Siegel lookalike coefficient identity for any finite-dimensional unitary matrix
`U ∈ Matrix.unitaryGroup ι ℂ`: for `l ≤ B` (`B = Fintype.card ι`),
`U.charpoly.coeff (B - l) = U.charpoly.coeff 0 * star (U.charpoly.coeff l)`. -/
theorem unitary_charpoly_coeff_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) {l : ℕ} (hl : l ≤ Fintype.card ι) :
    U.charpoly.coeff (Fintype.card ι - l) =
      U.charpoly.coeff 0 * star (U.charpoly.coeff l) := by
  have hmul : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
  have hchar_conj : (Uᴴ).charpoly = U.charpoly.map (starRingEnd ℂ) := by
    have hUH_eq : Uᴴ = Uᵀ.map (starRingEnd ℂ) := by ext i j; simp
    rw [hUH_eq, Matrix.charpoly_map, Matrix.charpoly_transpose]
  have hpoly : Polynomial.C U.det * (Uᴴ).charpoly =
      (-1 : ℂ[X]) ^ Fintype.card ι * U.charpoly.reverse := by
    calc
      Polynomial.C U.det * (Uᴴ).charpoly
          = ((Polynomial.C : ℂ →+* ℂ[X]).mapMatrix U).det *
              (Matrix.scalar ι Polynomial.X - (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix Uᴴ).det := by
            rw [← RingHom.map_det]; rfl
      _ = (((Polynomial.C : ℂ →+* ℂ[X]).mapMatrix U) *
            (Matrix.scalar ι Polynomial.X - (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix Uᴴ)).det :=
          (Matrix.det_mul _ _).symm
      _ = ((Polynomial.C : ℂ →+* ℂ[X]).mapMatrix U * Matrix.scalar ι Polynomial.X -
            (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix (U * Uᴴ)).det := by rw [mul_sub, ← map_mul]
      _ = (Matrix.scalar ι Polynomial.X * (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix U - 1).det := by
          rw [hmul, map_one, Matrix.scalar_comm Polynomial.X commute_X]
      _ = (-(1 - Matrix.scalar ι Polynomial.X *
            (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix U)).det := by rw [neg_sub]
      _ = (-1 : ℂ[X]) ^ Fintype.card ι * U.charpolyRev := by
          rw [Matrix.det_neg]; simp [Matrix.charpolyRev, Matrix.smul_eq_diagonal_mul]
      _ = (-1 : ℂ[X]) ^ Fintype.card ι * U.charpoly.reverse := by rw [U.reverse_charpoly]
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff l) hpoly
  have hrev : U.charpoly.reverse.coeff l = U.charpoly.coeff (Fintype.card ι - l) := by
    simp [Polynomial.coeff_reverse, U.charpoly_natDegree_eq_dim, hl]
  have hlhs : (Polynomial.C U.det * (Uᴴ).charpoly).coeff l = U.det * star (U.charpoly.coeff l) := by
    rw [Polynomial.coeff_C_mul, hchar_conj, Polynomial.coeff_map, RCLike.star_def]
  have hrhs : ((-1 : ℂ[X]) ^ Fintype.card ι * U.charpoly.reverse).coeff l =
      (-1 : ℂ) ^ Fintype.card ι * U.charpoly.coeff (Fintype.card ι - l) := by
    have hneg : ((-1 : ℂ[X]) ^ Fintype.card ι) = Polynomial.C ((-1 : ℂ) ^ Fintype.card ι) := by
      simp
    rw [hneg, Polynomial.coeff_C_mul, hrev]
  rw [hlhs, hrhs, U.det_eq_sign_charpoly_coeff] at hcoeff
  calc
    U.charpoly.coeff (Fintype.card ι - l)
        = (-1 : ℂ) ^ Fintype.card ι *
            ((-1 : ℂ) ^ Fintype.card ι * U.charpoly.coeff (Fintype.card ι - l)) := by
          rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1 : ℂ) ^ Fintype.card ι *
          ((-1 : ℂ) ^ Fintype.card ι * U.charpoly.coeff 0 * star (U.charpoly.coeff l)) := by
        rw [← hcoeff]
    _ = U.charpoly.coeff 0 * star (U.charpoly.coeff l) := by
        rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

section MeanValueAndSymmetry
variable {V : Type*} {D : Digraph V} [Fintype V] [DecidableEq V] [DecidableRel D.Adj]

/-- The constant-term coefficient `a_B(k)` has modulus `1` for every `k : ℝ`. -/
@[simp] theorem norm_quantumCharCoeff_top (P : FourRegularPortLabeling D) (L : Bond D → ℝ)
    (k : ℝ) : ‖quantumCharCoeff P L (Fintype.card (Bond D)) k‖ = 1 := by
  rw [quantumCharCoeff_top, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_det_of_mem_unitaryGroup (quantumEvolution_mem_unitaryGroup P L k)

private lemma det_quantumEvolution_submatrix (P : FourRegularPortLabeling D) (L : Bond D → ℝ)
    (k : ℝ) (J : Finset (Bond D)) :
    ((quantumEvolution P L k).submatrix (Subtype.val : J → Bond D)
      (Subtype.val : J → Bond D)).det =
      ((dftBondScattering P).submatrix (Subtype.val : J → Bond D)
        (Subtype.val : J → Bond D)).det *
        Complex.exp (Complex.I * ((∑ b ∈ J, L b : ℝ) : ℂ) * (k : ℂ)) := by
  have hsub : (quantumEvolution P L k).submatrix (Subtype.val : J → Bond D)
      (Subtype.val : J → Bond D) =
      ((dftBondScattering P).submatrix (Subtype.val : J → Bond D) (Subtype.val : J → Bond D)) *
        Matrix.diagonal (fun b : J ↦ Complex.exp (Complex.I * (k : ℂ) * (L b.1 : ℂ))) := by
    ext x y; simp [Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, ← Complex.exp_sum]
  congr 2
  rw [Finset.sum_coe_sort J (fun b ↦ Complex.I * (k : ℂ) * (L b : ℂ)), Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Expansion of `quantumCharCoeff P L l k` (`l ≤ B`) as a sum of `l × l` principal scattering
minors weighted by metric phases `exp(i * (∑ b ∈ J, L b) * k)`. -/
theorem quantumCharCoeff_eq_sum_minors (P : FourRegularPortLabeling D) (L : Bond D → ℝ) {l : ℕ}
    (hl : l ≤ Fintype.card (Bond D)) (k : ℝ) :
    quantumCharCoeff P L l k =
      ∑ J ∈ (Finset.univ : Finset (Bond D)).powersetCard l,
        ((-1 : ℂ) ^ l * ((dftBondScattering P).submatrix (Subtype.val : J → Bond D)
          (Subtype.val : J → Bond D)).det) *
          Complex.exp (Complex.I * ((∑ b ∈ J, L b : ℝ) : ℂ) * (k : ℂ)) := by
  rw [quantumCharCoeff_def, quantumCharPoly_def,
    Matrix.charpoly_coeff_eq_sum_minors (quantumEvolution P L k) l hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [det_quantumEvolution_submatrix]; ring

/-- The `k`-time average of `a_0(k)` tends to `1` as `T → +∞`. -/
theorem tendsto_timeAvg_quantumCharCoeff_zero (P : FourRegularPortLabeling D) (L : Bond D → ℝ) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T : ℂ) * ∫ k in (0 : ℝ)..T, quantumCharCoeff P L 0 k)
      Filter.atTop (nhds 1) := by
  simpa using tendsto_timeAvg_exp_zero

/-- For positive bond lengths (`∀ b, 0 < L b`) and `1 ≤ l ≤ Fintype.card (Bond D)`, the `k`-time
average of `quantumCharCoeff P L l k` vanishes as `T → +∞`. -/
theorem tendsto_timeAvg_quantumCharCoeff_of_pos (P : FourRegularPortLabeling D) {L : Bond D → ℝ}
    (hL : ∀ b : Bond D, 0 < L b) {l : ℕ} (hl_pos : 1 ≤ l) (hl : l ≤ Fintype.card (Bond D)) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T : ℂ) * ∫ k in (0 : ℝ)..T, quantumCharCoeff P L l k)
      Filter.atTop (nhds 0) := by
  let s := (Finset.univ : Finset (Bond D)).powersetCard l
  let c : Finset (Bond D) → ℂ := fun J ↦
    (-1 : ℂ) ^ l * ((dftBondScattering P).submatrix (Subtype.val : J → Bond D)
      (Subtype.val : J → Bond D)).det
  have hrewrite : ∀ T : ℝ,
      (1 / T : ℂ) * ∫ k in (0 : ℝ)..T, quantumCharCoeff P L l k =
        ∑ J ∈ s, c J * ((1 / T : ℂ) * ∫ k in (0 : ℝ)..T,
          Complex.exp (Complex.I * ((∑ b ∈ J, L b : ℝ) : ℂ) * (k : ℂ))) := fun T ↦ by
    simp_rw [quantumCharCoeff_eq_sum_minors P L hl]
    have hint : ∀ J ∈ s, IntervalIntegrable
        (fun k : ℝ ↦ c J * Complex.exp (Complex.I * ((∑ b ∈ J, L b : ℝ) : ℂ) * (k : ℂ)))
        volume 0 T := fun J _ ↦
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [hrewrite]
  have h0 : (0 : ℂ) = ∑ J ∈ s, c J * 0 := by simp
  rw [h0]
  refine tendsto_finsetSum s fun J hJ ↦ tendsto_const_nhds.mul ?_
  have hcard : J.card = l := (Finset.mem_powersetCard.mp hJ).2
  have hsum_pos : 0 < ∑ b ∈ J, L b :=
    Finset.sum_pos (fun b _ ↦ hL b) (Finset.card_pos.mp (by omega))
  exact tendsto_timeAvg_exp_of_ne_zero hsum_pos.ne'

/-- For positive bond lengths (`∀ b, 0 < L b`) and `1 ≤ l ≤ Fintype.card (Bond D)`, the `k`-time
average of `quantumCharCoeff P L l k` does not converge to `1` as `T → +∞`. -/
theorem not_tendsto_timeAvg_quantumCharCoeff_of_pos_one (P : FourRegularPortLabeling D)
    {L : Bond D → ℝ} (hL : ∀ b : Bond D, 0 < L b) {l : ℕ} (hl_pos : 1 ≤ l)
    (hl : l ≤ Fintype.card (Bond D)) :
    ¬ Filter.Tendsto
      (fun T : ℝ ↦ (1 / T : ℂ) * ∫ k in (0 : ℝ)..T, quantumCharCoeff P L l k)
      Filter.atTop (nhds 1) := fun h1 ↦
  zero_ne_one (tendsto_nhds_unique (tendsto_timeAvg_quantumCharCoeff_of_pos P hL hl_pos hl) h1)

/-- The `k`-time average of `‖a_B(k)‖ ^ 2` tends to `1` as `T → +∞`. -/
theorem tendsto_timeAvg_norm_quantumCharCoeff_top_sq (P : FourRegularPortLabeling D)
    (L : Bond D → ℝ) :
    Filter.Tendsto
      (fun T : ℝ ↦
        (1 / T) * ∫ k in (0 : ℝ)..T, ‖quantumCharCoeff P L (Fintype.card (Bond D)) k‖ ^ 2)
      Filter.atTop (nhds 1) := by
  have h_eq : ∀ᶠ T : ℝ in Filter.atTop,
      (1 / T) * ∫ k in (0 : ℝ)..T, ‖quantumCharCoeff P L (Fintype.card (Bond D)) k‖ ^ 2 = 1 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    simp [hT.ne']
  exact Filter.Tendsto.congr' (EventuallyEq.symm h_eq) tendsto_const_nhds

/-- Riemann–Siegel lookalike formula for the quantum characteristic polynomial coefficients:
`a_l(k) = a_B(k) * star (a_{B - l}(k))` for all `l ≤ B`. -/
theorem quantumCharCoeff_eq_top_mul_star (P : FourRegularPortLabeling D) (L : Bond D → ℝ)
    {l : ℕ} (hl : l ≤ Fintype.card (Bond D)) (k : ℝ) :
    quantumCharCoeff P L l k =
      quantumCharCoeff P L (Fintype.card (Bond D)) k *
        star (quantumCharCoeff P L (Fintype.card (Bond D) - l) k) := by
  simp only [quantumCharCoeff_def, quantumCharPoly_def, Nat.sub_self, Nat.sub_sub_self hl]
  exact unitary_charpoly_coeff_sub (quantumEvolution_mem_unitaryGroup P L k) hl

/-- Symmetry of squared coefficient moduli about `B / 2`:
`‖a_l(k)‖ ^ 2 = ‖a_{B - l}(k)‖ ^ 2` for all `l ≤ B`. -/
theorem norm_quantumCharCoeff_sq_symm (P : FourRegularPortLabeling D) (L : Bond D → ℝ) {l : ℕ}
    (hl : l ≤ Fintype.card (Bond D)) (k : ℝ) :
    ‖quantumCharCoeff P L l k‖ ^ 2 =
      ‖quantumCharCoeff P L (Fintype.card (Bond D) - l) k‖ ^ 2 := by
  rw [quantumCharCoeff_eq_top_mul_star P L hl k, norm_mul, norm_quantumCharCoeff_top, one_mul,
    norm_star]

end MeanValueAndSymmetry

/-! ### 4. Existence of Positive `ℚ`-Linearly Independent Metric Bond Lengths -/

/-- Every finite type `ι` admits a family `L : ι → ℝ` of strictly positive real numbers that are
linearly independent over `ℚ`. -/
theorem exists_pos_linearIndependent_bondLengths (ι : Type*) [Finite ι] :
    ∃ L : ι → ℝ, (∀ i, 0 < L i) ∧ LinearIndependent ℚ L := by
  let I := Module.Basis.ofVectorSpaceIndex ℚ ℝ
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have hinf : Infinite I := Cardinal.aleph0_le_mk_iff.mp <| by
    rw [b.mk_eq_rank'', Real.rank_rat_real]; exact Cardinal.aleph0_lt_continuum.le
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let g : ι → I := fun i ↦ Infinite.natEmbedding I (e i).val
  have hginj : Function.Injective g := fun i j hij ↦
    e.injective (Fin.ext ((Infinite.natEmbedding I).injective hij))
  let v : ι → ℝ := fun i ↦ b (g i)
  have hv_li : LinearIndependent ℚ v := b.linearIndependent.comp g hginj
  let L : ι → ℝ := fun i ↦ |v i|
  refine ⟨L, fun i ↦ abs_pos.mpr (hv_li.ne_zero i), ?_⟩
  rw [linearIndependent_iff'] at hv_li ⊢
  intro s c hsum i hi
  let ε : ι → ℚ := fun j ↦ if 0 ≤ v j then 1 else -1
  have hL_eq : ∀ j : ι, L j = ε j • v j := fun j ↦ by
    dsimp [L, ε]; by_cases h0 : 0 ≤ v j <;>
      [simp [h0, abs_of_nonneg h0]; simp [h0, abs_of_neg (not_le.mp h0)]]
  have hsum' : (∑ j ∈ s, (c j * ε j) • v j) = 0 := by
    calc (∑ j ∈ s, (c j * ε j) • v j)
        = ∑ j ∈ s, c j • (ε j • v j) := Finset.sum_congr rfl fun j _ ↦ mul_smul (c j) (ε j) (v j)
      _ = ∑ j ∈ s, c j • L j := Finset.sum_congr rfl fun j _ ↦ by rw [← hL_eq j]
      _ = 0 := hsum
  have hε_ne : ε i ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
  exact (mul_eq_zero.mp (hv_li s (fun j ↦ c j * ε j) hsum' i hi)).resolve_right hε_ne

/-- On `Digraph.twoArcCirculant 5 1 2` equipped with its canonical port labeling, there exist
strictly positive `ℚ`-linearly independent bond lengths `L` for which the `k`-time average of the
top-index coefficient `a_B(k)` (`B = 10`) converges to `0` (and hence not to `1`), whereas the
`k`-time average of `‖a_B(k)‖ ^ 2` converges to `1`. -/
theorem quantumCharCoeff_top_mean_discrepancy_five :
    ∃ L : Bond (Digraph.twoArcCirculant 5 1 2) → ℝ,
      (∀ b, 0 < L b) ∧ LinearIndependent ℚ L ∧
      Filter.Tendsto
        (fun T : ℝ ↦ (1 / T : ℂ) * ∫ k in (0 : ℝ)..T,
          quantumCharCoeff
            (twoArcPortLabeling (n := 5) (a₁ := 1) (a₂ := 2) (by decide) (by decide))
            L (Fintype.card (Bond (Digraph.twoArcCirculant 5 1 2))) k)
        Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto
        (fun T : ℝ ↦ (1 / T : ℂ) * ∫ k in (0 : ℝ)..T,
          quantumCharCoeff
            (twoArcPortLabeling (n := 5) (a₁ := 1) (a₂ := 2) (by decide) (by decide))
            L (Fintype.card (Bond (Digraph.twoArcCirculant 5 1 2))) k)
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff
            (twoArcPortLabeling (n := 5) (a₁ := 1) (a₂ := 2) (by decide) (by decide))
            L (Fintype.card (Bond (Digraph.twoArcCirculant 5 1 2))) k‖ ^ 2)
        Filter.atTop (nhds 1) := by
  let P := twoArcPortLabeling (n := 5) (a₁ := 1) (a₂ := 2) (by decide) (by decide)
  obtain ⟨L, hLpos, hLli⟩ :=
    exists_pos_linearIndependent_bondLengths (Bond (Digraph.twoArcCirculant 5 1 2))
  have hcard : 1 ≤ Fintype.card (Bond (Digraph.twoArcCirculant 5 1 2)) := by
    rw [P.card_bond, ZMod.card]; omega
  exact ⟨L, hLpos, hLli,
    tendsto_timeAvg_quantumCharCoeff_of_pos P hLpos hcard le_rfl,
    not_tendsto_timeAvg_quantumCharCoeff_of_pos_one P hLpos hcard le_rfl,
    tendsto_timeAvg_norm_quantumCharCoeff_top_sq P L⟩

/-- If `L : ι → ℝ` is `ℚ`-linearly independent, then distinct `Finset`s of `ι` have distinct
subset sums `∑ b ∈ J, L b`. -/
theorem sum_finset_injective_of_linearIndependent_rat {ι : Type*} {L : ι → ℝ}
    (hL : LinearIndependent ℚ L) :
    Function.Injective (fun J : Finset ι ↦ ∑ b ∈ J, L b) := by
  classical
  intro J₁ J₂ hsum_eq; dsimp only at hsum_eq
  let s := J₁ ∪ J₂
  let c : ι → ℚ := fun b ↦ (if b ∈ J₁ then 1 else 0) - (if b ∈ J₂ then 1 else 0)
  have hsub : ∀ J : Finset ι, J ⊆ s →
      (∑ b ∈ s, (if b ∈ J then (1 : ℚ) else 0) • L b) = ∑ b ∈ J, L b := fun J hJs ↦ by
    calc (∑ b ∈ s, (if b ∈ J then (1 : ℚ) else 0) • L b)
        = ∑ b ∈ s, if b ∈ J then L b else 0 :=
          Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
      _ = ∑ b ∈ s.filter (· ∈ J), L b := (Finset.sum_filter _ _).symm
      _ = ∑ b ∈ J, L b := by
          congr 1; ext b; simp only [Finset.mem_filter]
          exact ⟨And.right, fun hb ↦ ⟨hJs hb, hb⟩⟩
  have hlin : (∑ b ∈ s, c b • L b) = 0 := by
    simp only [c, sub_smul, Finset.sum_sub_distrib]
    rw [hsub J₁ Finset.subset_union_left, hsub J₂ Finset.subset_union_right, hsum_eq, sub_self]
  have hc0 := (linearIndependent_iff'.mp hL) s c hlin
  ext b; constructor <;> intro hb
  · have h0 := hc0 b (Finset.mem_union_left _ hb); by_contra hb₂; simp [c, hb, hb₂] at h0
  · have h0 := hc0 b (Finset.mem_union_right _ hb); by_contra hb₁; simp [c, hb₁, hb] at h0

/-! ### 5. First-Principles Proof of the Characteristic-Polynomial Variance Formula -/

section VarianceFormula

private lemma card_filter_subtype_eq_count_map {V : Type*} {D : Digraph V} [DecidableEq V]
    (J : Finset (Bond D)) (f : Bond D → V) (v : V) :
    (Finset.univ.filter fun b : J ↦ f b.1 = v).card = (J.val.map f).count v := by
  have h2 : (J.filter fun b ↦ f b = v).card = (J.val.map f).count v := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      by_cases hfa : f a = v
      · simp only [Finset.filter_insert, hfa, ↓reduceIte, Finset.insert_val_of_notMem ha,
          Multiset.map_cons]
        rw [Finset.card_insert_of_notMem (by simp [ha]), ih, Multiset.count_cons_self]
      · simp only [Finset.filter_insert, hfa, ↓reduceIte, Finset.insert_val_of_notMem ha,
          Multiset.map_cons]
        rw [ih, Multiset.count_cons_of_ne (Ne.symm hfa)]
  have h1 : (Finset.univ.filter fun b : J ↦ f b.1 = v).card =
      (J.filter fun b ↦ f b = v).card := by
    refine Finset.card_bij (fun b _ ↦ b.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact ⟨b.2, hb⟩
    · intro b hb; simp only [Finset.mem_filter] at hb
      exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩
  exact h1.trans h2

private lemma outCount_le_two_of_portLabeling {V : Type*} {D : Digraph V} [DecidableEq V]
    (P : FourRegularPortLabeling D) (J : Finset (Bond D)) (v : V) :
    (J.val.map Bond.origin).count v ≤ 2 := by
  rw [← card_filter_subtype_eq_count_map J Bond.origin v, ← Fintype.card_subtype]
  let f : { b : J // b.1.origin = v } → Fin 2 := fun x ↦ P.outPort v ⟨x.1.1, x.2⟩
  have hinj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (Subtype.ext
      (congrArg (fun z : { b : Bond D // b.origin = v } ↦ z.1) ((P.outPort v).injective hxy)))
  simpa using Fintype.card_le_of_injective f hinj

private def twoEncBondCount {V : Type*} {D : Digraph V} [DecidableEq V]
    (J : Finset (Bond D)) : ℕ :=
  ((J.val.map Bond.origin).toFinset.filter (fun v ↦ (J.val.map Bond.origin).count v = 2)).card

private lemma twoEncBondCount_eq_univ_filter {V : Type*} {D : Digraph V} [Fintype V]
    [DecidableEq V] (J : Finset (Bond D)) :
    twoEncBondCount J =
      (Finset.univ.filter fun v : V ↦
        (Finset.univ.filter fun b : J ↦ b.1.origin = v).card = 2).card := by
  rw [twoEncBondCount]; congr 1; ext v
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_univ, true_and,
    card_filter_subtype_eq_count_map]
  exact ⟨And.right, fun h2 ↦ ⟨Multiset.count_pos.mp (by omega), h2⟩⟩

private lemma two_mul_twoEncBondCount_le_card {V : Type*} {D : Digraph V} [DecidableEq V]
    (J : Finset (Bond D)) : 2 * twoEncBondCount J ≤ J.card := by
  let m := J.val.map Bond.origin
  let S2 := m.toFinset.filter fun v ↦ m.count v = 2
  have hcard : m.card = J.card := by simp [m]
  rw [← hcard, ← Multiset.toFinset_sum_count_eq m]
  calc 2 * S2.card = ∑ _ ∈ S2, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ v ∈ S2, m.count v :=
        Finset.sum_congr rfl fun v hv ↦ ((Finset.mem_filter.mp hv).2).symm
    _ ≤ ∑ v ∈ m.toFinset, m.count v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private lemma norm_dft2_entry (i j : Fin 2) : ‖dft2 i j‖ = 1 / Real.sqrt 2 := by
  rw [dft2_apply, norm_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have h2 : ‖(if i = 1 ∧ j = 1 then (-1 : ℂ) else 1)‖ = 1 := by split_ifs <;> simp
  rw [h2, mul_one]

private lemma norm_det_dftBondScattering_submatrix_sq {V : Type*} {D : Digraph V} [Finite V]
    [DecidableEq V] (P : FourRegularPortLabeling D) (J : Finset (Bond D)) :
    ‖((dftBondScattering P).submatrix (Subtype.val : J → Bond D)
      (Subtype.val : J → Bond D)).det‖ ^ 2 =
      if J.val.map Bond.origin = J.val.map Bond.term then
        (1 / 2 : ℝ) ^ (J.card - 2 * twoEncBondCount J)
      else 0 := by
  cases nonempty_fintype V
  let SJ : Matrix J J ℂ :=
    (dftBondScattering P).submatrix (Subtype.val : J → Bond D) (Subtype.val : J → Bond D)
  have hsupp : ∀ b' b : J, b.1.term ≠ b'.1.origin → SJ b' b = 0 := fun _ _ hne ↦
    dftBondScattering_of_ne P hne
  by_cases hbal : J.val.map Bond.origin = J.val.map Bond.term
  · rw [ite_eq_left hbal]
    have hbal' : ∀ v : V, (Finset.univ.filter fun b : J ↦ b.1.origin = v).card =
        (Finset.univ.filter fun b : J ↦ b.1.term = v).card := fun v ↦ by
      rw [card_filter_subtype_eq_count_map, card_filter_subtype_eq_count_map, hbal]
    have hle : ∀ v : V, (Finset.univ.filter fun b : J ↦ b.1.origin = v).card ≤ 2 := fun v ↦ by
      rw [card_filter_subtype_eq_count_map]; exact outCount_le_two_of_portLabeling P J v
    have hdeg1 : ∀ v : V, ∀ b_out b_in : J,
        (Finset.univ.filter fun b : J ↦ b.1.origin = v).card = 1 →
          b_out.1.origin = v → b_in.1.term = v → ‖SJ b_out b_in‖ = 1 / Real.sqrt 2 := by
      intro v b_out b_in _ ho ht
      change ‖dftBondScattering P b_out.1 b_in.1‖ = 1 / Real.sqrt 2
      rw [dftBondScattering_eq_of_vertex P ho ht]; exact norm_dft2_entry _ _
    have hdeg2 : ∀ v : V, ∀ b_out₁ b_out₂ b_in₁ b_in₂ : J,
        (Finset.univ.filter fun b : J ↦ b.1.origin = v).card = 2 →
          b_out₁.1.origin = v → b_out₂.1.origin = v → b_out₁ ≠ b_out₂ →
          b_in₁.1.term = v → b_in₂.1.term = v → b_in₁ ≠ b_in₂ →
          ‖(Matrix.of fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then SJ b_out₁ b_in₁ else SJ b_out₁ b_in₂)
            else (if j = 0 then SJ b_out₂ b_in₁ else SJ b_out₂ b_in₂)).det‖ = 1 := by
      intro v b_out₁ b_out₂ b_in₁ b_in₂ _ ho₁ ho₂ hne_out ht₁ ht₂ hne_in
      let f_out : Fin 2 → Fin 2 := fun i ↦
        if i = 0 then P.outPort v ⟨b_out₁.1, ho₁⟩ else P.outPort v ⟨b_out₂.1, ho₂⟩
      have h01_out : f_out 0 ≠ f_out 1 := fun h ↦ hne_out <| Subtype.ext <|
        congrArg (fun z : { b : Bond D // b.origin = v } ↦ z.1) ((P.outPort v).injective h)
      have hf_out : Function.Injective f_out := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          [rfl; exact (h01_out hij).elim; exact (h01_out hij.symm).elim; rfl]
      let f_in : Fin 2 → Fin 2 := fun j ↦
        if j = 0 then P.inPort v ⟨b_in₁.1, ht₁⟩ else P.inPort v ⟨b_in₂.1, ht₂⟩
      have h01_in : f_in 0 ≠ f_in 1 := fun h ↦ hne_in <| Subtype.ext <|
        congrArg (fun z : { b : Bond D // b.term = v } ↦ z.1) ((P.inPort v).injective h)
      have hf_in : Function.Injective f_in := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          [rfl; exact (h01_in hij).elim; exact (h01_in hij.symm).elim; rfl]
      let e₁ : Fin 2 ≃ Fin 2 := Equiv.ofBijective f_out ((Finite.injective_iff_bijective).mp hf_out)
      let e₂ : Fin 2 ≃ Fin 2 := Equiv.ofBijective f_in ((Finite.injective_iff_bijective).mp hf_in)
      have hmat : (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then SJ b_out₁ b_in₁ else SJ b_out₁ b_in₂)
          else (if j = 0 then SJ b_out₂ b_in₁ else SJ b_out₂ b_in₂)) = dft2.submatrix e₁ e₂ := by
        ext i j
        simp only [Matrix.of_apply, Matrix.submatrix_apply, e₁, e₂, Equiv.ofBijective_apply]
        fin_cases i <;> fin_cases j
        · exact dftBondScattering_eq_of_vertex P ho₁ ht₁
        · exact dftBondScattering_eq_of_vertex P ho₁ ht₂
        · exact dftBondScattering_eq_of_vertex P ho₂ ht₁
        · exact dftBondScattering_eq_of_vertex P ho₂ ht₂
      rw [hmat]; exact norm_det_submatrix_dft2 e₁ e₂
    rw [norm_det_sq_of_fourRegular_scattering (fun b : J ↦ b.1.origin) (fun b : J ↦ b.1.term)
      SJ hsupp hbal' hle hdeg1 hdeg2, Fintype.card_coe, twoEncBondCount_eq_univ_filter]
  · rw [ite_eq_right hbal]
    have hne : ∃ v : V, (Finset.univ.filter fun b : J ↦ b.1.origin = v).card ≠
        (Finset.univ.filter fun b : J ↦ b.1.term = v).card := by
      by_contra hall; push Not at hall; apply hbal; ext v
      rw [← card_filter_subtype_eq_count_map, ← card_filter_subtype_eq_count_map]; exact hall v
    simp [SJ, det_eq_zero_of_outCount_ne_inCount (fun b : J ↦ b.1.origin) (fun b : J ↦ b.1.term)
      SJ hsupp hne]

private def balancedBondsWithEnc {V : Type*} (D : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel D.Adj] (l N : ℕ) : Finset (Finset (Bond D)) :=
  ((Finset.univ : Finset (Bond D)).powersetCard l).filter fun J ↦
    J.val.map Bond.origin = J.val.map Bond.term ∧ twoEncBondCount J = N

private lemma card_primTwoEnc_eq_balancedBonds_mul {V : Type*} {D : Digraph V} [Fintype V]
    [DecidableEq V] [DecidableRel D.Adj] (P : FourRegularPortLabeling D) (l N : ℕ) :
    Fintype.card { p : PseudoOrbit D //
      p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } =
      (balancedBondsWithEnc D l N).card * 2 ^ N := by
  let e : { p : PseudoOrbit D //
      p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } ≃
      Σ J : balancedBondsWithEnc D l N, { p : PseudoOrbit D // p.bonds = J.1.val } :=
    { toFun := fun p ↦
        have hval : p.1.bonds.toFinset.val = p.1.bonds := Multiset.dedup_eq_self.mpr p.2.2.2.1
        have hmem : p.1.bonds.toFinset ∈ balancedBondsWithEnc D l N := by
          rw [balancedBondsWithEnc, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_, ?_⟩
          · rw [Finset.card_def, hval, p.1.card_bonds, p.2.1]
          · rw [hval, p.1.map_origin_bonds, p.1.map_term_bonds]
          · simp only [twoEncBondCount, hval, p.1.map_origin_bonds]; exact p.2.2.2.2.2
        ⟨⟨p.1.bonds.toFinset, hmem⟩, ⟨p.1, hval.symm⟩⟩
      invFun := fun ⟨⟨J, hJ⟩, ⟨p, hp⟩⟩ ↦
        have hJf := Finset.mem_filter.mp hJ
        have hcard : J.card = l := (Finset.mem_powersetCard.mp hJf.1).2
        ⟨p, by rw [← p.card_bonds, hp, ← Finset.card_def, hcard],
          PseudoOrbit.isPrimitive_of_nodup_bonds (hp ▸ J.nodup),
          onlyTwoEncountersOfLengthZero_of_bonds_eq hp
            (outCount_le_two_of_portLabeling P J) hJf.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨J, _⟩, ⟨p, hp⟩⟩ ↦ by
        have hto : J = p.bonds.toFinset := by rw [hp, Finset.val_toFinset]
        subst hto; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ J : balancedBondsWithEnc D l N,
      Fintype.card { p : PseudoOrbit D // p.bonds = J.1.val } = 2 ^ N := fun ⟨J, hJ⟩ ↦ by
    have hJf := Finset.mem_filter.mp hJ
    rw [card_pseudoOrbits_of_bonds_eq J hJf.2.1 (outCount_le_two_of_portLabeling P J)]
    exact congrArg (2 ^ ·) hJf.2.2
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

/-- The null pseudo orbit is the unique primitive self-intersection-free pseudo orbit of length
zero on any finite digraph. -/
theorem card_primNoSelfInt_length_zero {V : Type*} (D : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel D.Adj] :
    Fintype.card { p : PseudoOrbit D //
      p.length = 0 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨nullPseudoOrbit D, PseudoOrbit.nullPseudoOrbit_length D,
    PseudoOrbit.nullPseudoOrbit_isPrimitive D,
    PseudoOrbit.nullPseudoOrbit_noSelfIntersection D⟩, fun ⟨p, hlen, _, _⟩ ↦ ?_⟩
  ext1; apply PseudoOrbit.ext
  have hcard0 : p.orbits.card = 0 := by have := p.card_orbits_le_length; omega
  simpa using Multiset.card_eq_zero.mp hcard0

/-- First-principles proof of the Harrison–Hudgins variance formula for 4-regular directed DFT
quantum graphs: for `ℚ`-linearly independent metric bond lengths `L : Bond D → ℝ` and
`l ≤ Fintype.card (Bond D)`, the `k`-time average of `‖quantumCharCoeff P L l k‖ ^ 2` converges
to `(1 / 2 ^ l) * (|P_0^l| + ∑_{N=1}^l 2 ^ N * |P̂_N^l|)`. -/
theorem tendsto_timeAvg_norm_quantumCharCoeff_sq
    {V : Type*} {D : Digraph V} [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (P : FourRegularPortLabeling D) {L : Bond D → ℝ} (hL : LinearIndependent ℚ L)
    {l : ℕ} (hl : l ≤ Fintype.card (Bond D)) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T, ‖quantumCharCoeff P L l k‖ ^ 2)
      Filter.atTop
      (nhds ((1 / (2 : ℝ) ^ l) *
        ((Fintype.card { p : PseudoOrbit D //
            p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } : ℝ) +
          ∑ N ∈ Finset.Icc 1 l,
            (2 : ℝ) ^ N *
              (Fintype.card { p : PseudoOrbit D //
                p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } : ℝ)))) := by
  let s := (Finset.univ : Finset (Bond D)).powersetCard l
  let c : Finset (Bond D) → ℂ := fun J ↦
    (-1 : ℂ) ^ l * ((dftBondScattering P).submatrix (Subtype.val : J → Bond D)
      (Subtype.val : J → Bond D)).det
  let ω : Finset (Bond D) → ℝ := fun J ↦ ∑ b ∈ J, L b
  have hlim := tendsto_timeAvg_norm_sum_exp_sq_real s c ω
    (sum_finset_injective_of_linearIndependent_rat hL).injOn
  have hfun : ∀ t : ℝ,
      ∑ j ∈ s, c j * Complex.exp (Complex.I * (ω j : ℂ) * t) = quantumCharCoeff P L l t :=
    fun t ↦ (quantumCharCoeff_eq_sum_minors P L hl t).symm
  simp_rw [hfun] at hlim
  suffices hcomb : (∑ J ∈ s, ‖c J‖ ^ 2) =
      (1 / (2 : ℝ) ^ l) *
        ((Fintype.card { p : PseudoOrbit D //
            p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } : ℝ) +
          ∑ N ∈ Finset.Icc 1 l,
            (2 : ℝ) ^ N *
              (Fintype.card { p : PseudoOrbit D //
                p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } : ℝ)) by
    rwa [hcomb] at hlim
  have hc_norm : ∀ J : Finset (Bond D), ‖c J‖ ^ 2 =
      ‖((dftBondScattering P).submatrix (Subtype.val : J → Bond D)
        (Subtype.val : J → Bond D)).det‖ ^ 2 := fun J ↦ by simp [c]
  simp_rw [hc_norm, norm_det_dftBondScattering_submatrix_sq P]
  let sBal := s.filter fun J ↦ J.val.map Bond.origin = J.val.map Bond.term
  rw [← Finset.sum_filter (s := s) (p := fun J ↦ J.val.map Bond.origin = J.val.map Bond.term)]
  have hmaps : ∀ J ∈ sBal, twoEncBondCount J ∈ Finset.range (l + 1) := fun J hJ ↦ by
    have hcard : J.card = l := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).2
    have h2 := two_mul_twoEncBondCount_le_card J; rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib_eq : ∀ N : ℕ, sBal.filter (fun J ↦ twoEncBondCount J = N) =
      balancedBondsWithEnc D l N := fun N ↦ by
    ext J; simp [sBal, s, balancedBondsWithEnc, and_assoc]
  simp_rw [hfib_eq]
  have hcard0 : Fintype.card { p : PseudoOrbit D //
      p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } =
      Fintype.card { p : PseudoOrbit D //
        p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 0 } :=
    Fintype.card_congr
      { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1,
          (PseudoOrbit.noSelfIntersection_iff_onlyTwoEncounters_zero p.1).mp p.2.2.2⟩
        invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1,
          (PseudoOrbit.noSelfIntersection_iff_onlyTwoEncounters_zero p.1).mpr p.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hrng : Finset.range (l + 1) = insert 0 (Finset.Icc 1 l) := by
    ext N; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hcard0, hrng, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 l), mul_add, Finset.mul_sum]
  congr 1
  · rw [card_primTwoEnc_eq_balancedBonds_mul P l 0, pow_zero, mul_one]
    have h0term : ∀ J ∈ balancedBondsWithEnc D l 0,
        (1 / 2 : ℝ) ^ (J.card - 2 * twoEncBondCount J) = 1 / (2 : ℝ) ^ l := fun J hJ ↦ by
      have hJf := Finset.mem_filter.mp hJ
      rw [(Finset.mem_powersetCard.mp hJf.1).2, hJf.2.2, mul_zero, Nat.sub_zero, div_pow, one_pow]
    rw [Finset.sum_congr rfl h0term, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [card_primTwoEnc_eq_balancedBonds_mul P l N]; push_cast
    have hterm : ∀ J ∈ balancedBondsWithEnc D l N,
        (1 / 2 : ℝ) ^ (J.card - 2 * twoEncBondCount J) =
          (1 / (2 : ℝ) ^ l) * (2 : ℝ) ^ (2 * N) := fun J hJ ↦ by
      have hJf := Finset.mem_filter.mp hJ
      have hcard : J.card = l := (Finset.mem_powersetCard.mp hJf.1).2
      have hle2 : 2 * N ≤ l := by
        have h2 := two_mul_twoEncBondCount_le_card J; rw [hcard, hJf.2.2] at h2; exact h2
      rw [hcard, hJf.2.2, div_pow, one_pow]
      have hpow : (2 : ℝ) ^ l = (2 : ℝ) ^ (l - 2 * N) * (2 : ℝ) ^ (2 * N) := by
        rw [← pow_add, Nat.sub_add_cancel hle2]
      rw [hpow]; field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, two_mul, pow_add]; ring

end VarianceFormula

end Papers.arxiv_2107_13051
