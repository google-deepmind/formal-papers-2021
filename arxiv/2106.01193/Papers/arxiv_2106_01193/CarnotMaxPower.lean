module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Lal Bera, Sergi Julià-Farré, Maciej
   Lewenstein, Manabendra Nath Bera, "Quantum Heat Engines with Carnot Efficiency at Maximum
   Power", arXiv:2106.01193 (v3), https://arxiv.org/abs/2106.01193, DOI:
   https://doi.org/10.1103/PhysRevResearch.4.013157. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import PaperLib.LinearAlgebra.QuantumInformation.FubiniStudySpeed
public import Papers.arxiv_2106_01193.CompactEngineCarnot

/-!
# Tripartite Entanglement, Quantum Speed Limit, and Maximum Power at Carnot Efficiency

This module completes the formalization of Section III of `arXiv:2106.01193v3` by establishing
genuine tripartite entanglement along the coherent Rabi trajectory (`tripartiteKet`,
`tripartite_entanglement_and_cycle_transfer`), constant saturation of the energy uncertainty
`Δ H_in = ħ g` and Fubini–Study geodesic speed `g`, optimality of the minimum cycle time
`τ = π / (2 g)` and maximum power `P_max = 2 g W_ext / π`, and an explicit concrete bosonic
witness `bosonic_carnot_max_power_engine` satisfying all SLTO and entanglement hypotheses jointly
under standard Lean axioms.

## Main declarations

- **Tripartite entanglement & cycle transfer**: `tripartiteKet`,
  `tripartite_entanglement_and_cycle_transfer`.
- **Quantum speed limit & maximum power optimality**:
  `observableUncertainty_drivingInteractionHamiltonian`,
  `observableUncertainty_le_drivingInteractionHamiltonian`, `fubiniStudyAngle_driving_add`,
  `hasDerivWithinAt_fubiniStudyAngle_driving`, `engineCycleTime_le_and_power_le_engineMaxPower`.
- **Concrete bosonic witness**: `bosonic_carnot_max_power_engine`.

## Source correspondence

`QuantSup_PowerEff_PRR_V22.tex` (`arXiv:2106.01193v3`), Section III: Eqs. (11)–(13) and lines
256–260. Here the genuine projective Fubini–Study angle `QuantumInformation.fubiniStudyAngle`
replaces the half-squared chordal expression `s = (1 / 2)(1 - |⟨ψ|φ⟩|²)` (analyzed in
`ErrataCounterexamples`) to establish exact geodesic speed `g` and optimality
`engineCycleTime_le_and_power_le_engineMaxPower`.
-/

public section

namespace Papers.arxiv_2106_01193

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### 1. Tripartite Entanglement, Speed Limit Saturation, and Concrete Bosonic Engine -/

section TripartiteEntanglementAndMaxPower

/-- Product ket `(e₁ ⊗ e₂) ⊗ |i⟩` on `(B₁ × B₂) × Fin 2`. -/
def tripartiteKet {B₁ B₂ : Type*} (e₁ : B₁ → ℂ) (e₂ : B₂ → ℂ) (i : Fin 2) :
    (B₁ × B₂) × Fin 2 → ℂ := fun x ↦ e₁ x.1.1 * e₂ x.1.2 * if x.2 = i then 1 else 0
theorem tripartiteKet_def {B₁ B₂ : Type*} (e₁ : B₁ → ℂ) (e₂ : B₂ → ℂ) (i : Fin 2) :
    tripartiteKet e₁ e₂ i = fun x ↦ e₁ x.1.1 * e₂ x.1.2 * if x.2 = i then 1 else 0 := by rfl
@[simp, grind =] theorem tripartiteKet_apply {B₁ B₂ : Type*} (e₁ : B₁ → ℂ) (e₂ : B₂ → ℂ)
    (i : Fin 2) (x : (B₁ × B₂) × Fin 2) :
    tripartiteKet e₁ e₂ i x = e₁ x.1.1 * e₂ x.1.2 * if x.2 = i then 1 else 0 := by rfl

private lemma dotProduct_tripartiteKet {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (e₁ e₁' : B₁ → ℂ) (e₂ e₂' : B₂ → ℂ) (i j : Fin 2) :
    star (tripartiteKet e₁ e₂ i) ⬝ᵥ tripartiteKet e₁' e₂' j =
      (star e₁ ⬝ᵥ e₁') * (star e₂ ⬝ᵥ e₂') * if i = j then 1 else 0 := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, tripartiteKet_apply,
    Pi.star_apply, star_mul']
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  · rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [star_one, mul_one]; ring
  · simp
  · simp
  · rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [star_one, mul_one]; ring

private lemma orthogonal_eigenvectors_of_isHermitian {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {e e' : n → ℂ} {E E' : ℝ}
    (he : H *ᵥ e = (E : ℂ) • e) (he' : H *ᵥ e' = (E' : ℂ) • e') (hEE' : E ≠ E') :
    star e ⬝ᵥ e' = 0 := by
  have h1 : star (H *ᵥ e) ⬝ᵥ e' = (E : ℂ) * (star e ⬝ᵥ e') := by
    rw [he, show star ((E : ℂ) • e) = (E : ℂ) • star e by ext i; simp, smul_dotProduct]; rfl
  have h2 : star (H *ᵥ e) ⬝ᵥ e' = star e ⬝ᵥ (H *ᵥ e') := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (H j i) = H i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun₂ hH.eq i j
    rw [hij]; ring
  have h3 : star e ⬝ᵥ (H *ᵥ e') = (E' : ℂ) * (star e ⬝ᵥ e') := by rw [he', dotProduct_smul]; rfl
  have hdiff : ((E - E' : ℝ) : ℂ) * (star e ⬝ᵥ e') = 0 := by
    rw [Complex.ofReal_sub]; linear_combination h1.symm.trans (h2.trans h3)
  exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hEE'))

private lemma cos_ne_zero_and_sin_ne_zero_of_ne_int_mul_pi_div_two {θ : ℝ}
    (hθ : ∀ z : ℤ, θ ≠ z * (Real.pi / 2)) : Real.cos θ ≠ 0 ∧ Real.sin θ ≠ 0 := by
  refine ⟨fun hcos ↦ ?_, fun hsin ↦ ?_⟩
  · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp (by rw [Real.sin_add_pi_div_two, hcos])
    exact hθ (2 * n - 1) (by push_cast; linarith)
  · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    exact hθ (2 * n) (by push_cast; linarith)

private lemma purity_pair_eq {m : Type*} [Fintype m] {c s : ℝ} {w z : m → ℂ}
    (hw : star w ⬝ᵥ w = 1) (hz : star z ⬝ᵥ z = 1) (hwz : star w ⬝ᵥ z = 0) :
    (((c : ℂ) ^ 2 • Matrix.vecMulVec w (star w) +
        (s : ℂ) ^ 2 • Matrix.vecMulVec z (star z)) *
      ((c : ℂ) ^ 2 • Matrix.vecMulVec w (star w) +
        (s : ℂ) ^ 2 • Matrix.vecMulVec z (star z))).trace = ((c ^ 4 + s ^ 4 : ℝ) : ℂ) := by
  have hzw : star z ⬝ᵥ w = 0 := by simpa [dotProduct, star_sum, mul_comm] using congrArg star hwz
  have hmul : ∀ p q p' q' : m → ℂ, star q ⬝ᵥ p' = 0 →
      Matrix.vecMulVec p (star q) * Matrix.vecMulVec p' (star q') = 0 := fun p q p' q' hpq ↦ by
    ext a b; rw [Matrix.vecMulVec_mul_vecMulVec, hpq, zero_smul]; simp
  have hidem : ∀ p : m → ℂ, star p ⬝ᵥ p = 1 →
      Matrix.vecMulVec p (star p) * Matrix.vecMulVec p (star p) = Matrix.vecMulVec p (star p) :=
    fun p hp ↦ by rw [Matrix.vecMulVec_mul_vecMulVec, hp, one_smul]
  have htr : ∀ p : m → ℂ, star p ⬝ᵥ p = 1 → (Matrix.vecMulVec p (star p)).trace = 1 :=
    fun p hp ↦ by simpa [Matrix.trace_vecMulVec, dotProduct, mul_comm] using hp
  rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    hidem w hw, hidem z hz, hmul w w z z hwz, hmul z z w w hzw]
  simp only [smul_zero, add_zero, zero_add, Matrix.trace_add, Matrix.trace_smul, htr w hw,
    htr z hz, smul_eq_mul, mul_one, Complex.ofReal_add, Complex.ofReal_pow]; ring

private lemma not_prod_of_reduced_purity_lt_one {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {ψ : p → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (e : p ≃ m × n) {R : Matrix m m ℂ}
    (hpt : Matrix.partialTraceRight (Matrix.vecMulVec (ψ ∘ e.symm) (star (ψ ∘ e.symm))) = R)
    (hlt : RCLike.re (R * R).trace < 1) {f : m → ℂ} {h : n → ℂ}
    (hprod : ψ ∘ e.symm = fun q ↦ f q.1 * h q.2) : False := by
  let ψ' := ψ ∘ e.symm
  have hψ' : star ψ' ⬝ᵥ ψ' = 1 := (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).trans hψ
  have hsum : (star f ⬝ᵥ f) * (star h ⬝ᵥ h) = 1 := by
    rw [← hψ', show ψ' = ψ ∘ e.symm from rfl, hprod]
    simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
      Pi.star_apply, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR : R = (star h ⬝ᵥ h) • Matrix.vecMulVec f (star f) := by
    rw [← hpt]; ext i j
    rw [Matrix.partialTraceRight_apply, Matrix.smul_apply, smul_eq_mul, hprod]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul', dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htr : (Matrix.vecMulVec f (star f) * Matrix.vecMulVec f (star f)).trace =
      (star f ⬝ᵥ f) ^ 2 := by
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, Matrix.trace_smul,
      Matrix.trace_vecMulVec, smul_eq_mul,
      show f ⬝ᵥ star f = star f ⬝ᵥ f by simp [dotProduct, mul_comm], sq]
  have hp1 : (R * R).trace = 1 := by
    rw [hR, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, htr]
    calc (star h ⬝ᵥ h) * ((star h ⬝ᵥ h) * (star f ⬝ᵥ f) ^ 2)
        = ((star f ⬝ᵥ f) * (star h ⬝ᵥ h)) ^ 2 := by ring
      _ = 1 := by rw [hsum, one_pow]
  have hre := congrArg RCLike.re hp1
  rw [RCLike.re_eq_complex_re, Complex.one_re] at hre
  rw [RCLike.re_eq_complex_re] at hlt; linarith

private lemma sum_k_mul_star_eq {X : Type*} [Fintype X] (k : ℂ) (a : X → ℂ) (z₁ z₂ : ℂ) :
    (∑ x : X, (k * z₁ * a x) * star (k * z₂ * a x)) =
      (k * star k) * (z₁ * star z₂) * (star a ⬝ᵥ a) := by
  simp only [star_mul', dotProduct, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_k_mul_mid_star_eq {X : Type*} [Fintype X] (k : ℂ) (a : X → ℂ) (z₁ z₂ : ℂ) :
    (∑ x : X, (k * a x * z₁) * star (k * a x * z₂)) =
      (k * star k) * (z₁ * star z₂) * (star a ⬝ᵥ a) := by
  simp only [star_mul', dotProduct, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_prod_tri_entry {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (k₁ k₂ : ℂ) (a₁ a₂ : B₁ → ℂ) (b₁ b₂ : B₂ → ℂ) :
    (∑ x : B₁, ∑ y : B₂, (k₁ * a₁ x * b₁ y) * star (k₂ * a₂ x * b₂ y)) =
      k₁ * star k₂ * (star a₂ ⬝ᵥ a₁) * (star b₂ ⬝ᵥ b₁) := by
  simp only [star_mul', dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tripartite_rabi_reduced_states {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {e₁ e₁' : B₁ → ℂ} {e₂ e₂' : B₂ → ℂ}
    (he₁ : star e₁ ⬝ᵥ e₁ = 1) (he₁' : star e₁' ⬝ᵥ e₁' = 1)
    (he₂ : star e₂ ⬝ᵥ e₂ = 1) (he₂' : star e₂' ⬝ᵥ e₂' = 1)
    (horth₁ : star e₁ ⬝ᵥ e₁' = 0) (horth₂ : star e₂ ⬝ᵥ e₂' = 0)
    (c s : ℝ) (ψ : (B₁ × B₂) × Fin 2 → ℂ)
    (hψ : ψ = (c : ℂ) • tripartiteKet e₁ e₂ 0 - (Complex.I * (s : ℂ)) • tripartiteKet e₁' e₂' 1)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc_ne : c ≠ 0) (hs_ne : s ≠ 0) :
    let ρ := Matrix.vecMulVec ψ (star ψ)
    let ρB₁ := ρ.partialTraceRight.partialTraceRight
    let ρB₂ := ρ.partialTraceRight.partialTraceLeft
    let ρS := ρ.partialTraceLeft
    (ρB₁ * ρB₁).trace = ((c ^ 4 + s ^ 4 : ℝ) : ℂ) ∧
    (ρB₂ * ρB₂).trace = ((c ^ 4 + s ^ 4 : ℝ) : ℂ) ∧
    (ρS * ρS).trace = ((c ^ 4 + s ^ 4 : ℝ) : ℂ) ∧
    RCLike.re (ρB₁ * ρB₁).trace < 1 ∧
    (∀ (f : B₁ → ℂ) (h : B₂ × Fin 2 → ℂ), ψ ≠ fun p ↦ f p.1.1 * h (p.1.2, p.2)) ∧
    (∀ (f : B₂ → ℂ) (h : B₁ × Fin 2 → ℂ), ψ ≠ fun p ↦ f p.1.2 * h (p.1.1, p.2)) ∧
    (∀ (f : B₁ × B₂ → ℂ) (h : Fin 2 → ℂ), ψ ≠ fun p ↦ f p.1 * h p.2) := by
  intro ρ ρB₁ ρB₂ ρS
  have horth₁' : star e₁' ⬝ᵥ e₁ = 0 := by
    simpa [dotProduct, star_sum, mul_comm] using congrArg star horth₁
  have horth₂' : star e₂' ⬝ᵥ e₂ = 0 := by
    simpa [dotProduct, star_sum, mul_comm] using congrArg star horth₂
  have hval : ∀ b₁ b₂, ψ ((b₁, b₂), 0) = (c : ℂ) * e₁ b₁ * e₂ b₂ ∧
      ψ ((b₁, b₂), 1) = -(Complex.I * (s : ℂ)) * e₁' b₁ * e₂' b₂ := fun b₁ b₂ ↦ by
    simp [hψ, tripartiteKet_apply, mul_assoc]
  have hcs_sq : (c : ℂ) * star (c : ℂ) = (c : ℂ) ^ 2 ∧
      (-(Complex.I * (s : ℂ))) * star (-(Complex.I * (s : ℂ))) = (s : ℂ) ^ 2 := by
    refine ⟨by simp [Complex.conj_ofReal, sq], ?_⟩
    simp only [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    rw [show -(Complex.I * (s : ℂ)) * -((-Complex.I) * (s : ℂ)) =
      -(Complex.I ^ 2) * (s : ℂ) ^ 2 by ring, Complex.I_sq]; ring
  have hρB₁ : ρB₁ = (c : ℂ) ^ 2 • Matrix.vecMulVec e₁ (star e₁) +
      (s : ℂ) ^ 2 • Matrix.vecMulVec e₁' (star e₁') := by
    ext i j
    simp only [ρB₁, ρ, Matrix.partialTraceRight_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply, (hval _ _).1, (hval _ _).2,
      Finset.sum_add_distrib]
    change (∑ x : B₂, ((c : ℂ) * e₁ i * e₂ x) * star ((c : ℂ) * e₁ j * e₂ x)) +
      (∑ x : B₂, (-(Complex.I * (s : ℂ)) * e₁' i * e₂' x) *
        star (-(Complex.I * (s : ℂ)) * e₁' j * e₂' x)) = _
    rw [sum_k_mul_star_eq (c : ℂ) e₂, sum_k_mul_star_eq (-(Complex.I * (s : ℂ))) e₂',
      he₂, he₂', mul_one, mul_one, hcs_sq.1, hcs_sq.2]
  have hρB₂ : ρB₂ = (c : ℂ) ^ 2 • Matrix.vecMulVec e₂ (star e₂) +
      (s : ℂ) ^ 2 • Matrix.vecMulVec e₂' (star e₂') := by
    ext i j
    simp only [ρB₂, ρ, Matrix.partialTraceLeft_apply, Matrix.partialTraceRight_apply,
      Matrix.vecMulVec_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.star_apply, (hval _ _).1, (hval _ _).2, Finset.sum_add_distrib]
    change (∑ x : B₁, ((c : ℂ) * e₁ x * e₂ i) * star ((c : ℂ) * e₁ x * e₂ j)) +
      (∑ x : B₁, (-(Complex.I * (s : ℂ)) * e₁' x * e₂' i) *
        star (-(Complex.I * (s : ℂ)) * e₁' x * e₂' j)) = _
    rw [sum_k_mul_mid_star_eq (c : ℂ) e₁, sum_k_mul_mid_star_eq (-(Complex.I * (s : ℂ))) e₁',
      he₁, he₁', mul_one, mul_one, hcs_sq.1, hcs_sq.2]
  have hρS : ρS = (c : ℂ) ^ 2 • qubitKetBra 0 + (s : ℂ) ^ 2 • qubitKetBra 1 := by
    ext i j
    simp only [ρS, ρ, Matrix.partialTraceLeft_apply, Matrix.vecMulVec_apply,
      Fintype.sum_prod_type, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
    fin_cases i <;> fin_cases j <;> simp only [qubitKetBra_apply, Fin.zero_eta, Fin.mk_one]
    · simp_rw [show ∀ x y, ψ ((x, y), 0) = (c : ℂ) * e₁ x * e₂ y from fun x y ↦ (hval x y).1]
      rw [sum_prod_tri_entry, he₁, he₂, hcs_sq.1]; simp
    · simp_rw [show ∀ x y, ψ ((x, y), 0) = (c : ℂ) * e₁ x * e₂ y from fun x y ↦ (hval x y).1,
        show ∀ x y, ψ ((x, y), 1) = -(Complex.I * (s : ℂ)) * e₁' x * e₂' y from
          fun x y ↦ (hval x y).2]
      rw [sum_prod_tri_entry, horth₁', horth₂']; simp
    · simp_rw [show ∀ x y, ψ ((x, y), 1) = -(Complex.I * (s : ℂ)) * e₁' x * e₂' y from
          fun x y ↦ (hval x y).2,
        show ∀ x y, ψ ((x, y), 0) = (c : ℂ) * e₁ x * e₂ y from fun x y ↦ (hval x y).1]
      rw [sum_prod_tri_entry, horth₁, horth₂]; simp
    · simp_rw [show ∀ x y, ψ ((x, y), 1) = -(Complex.I * (s : ℂ)) * e₁' x * e₂' y from
          fun x y ↦ (hval x y).2]
      rw [sum_prod_tri_entry, he₁', he₂', hcs_sq.2]; simp
  have hp₁ : (ρB₁ * ρB₁).trace = ((c ^ 4 + s ^ 4 : ℝ) : ℂ) := hρB₁ ▸ purity_pair_eq he₁ he₁' horth₁
  have hp₂ : (ρB₂ * ρB₂).trace = ((c ^ 4 + s ^ 4 : ℝ) : ℂ) := hρB₂ ▸ purity_pair_eq he₂ he₂' horth₂
  have hpS : (ρS * ρS).trace = ((c ^ 4 + s ^ 4 : ℝ) : ℂ) := by
    rw [hρS, add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      qubitKetBra_mul_self, qubitKetBra_mul_self, qubitKetBra_mul_of_ne (by decide),
      qubitKetBra_mul_of_ne (by decide)]
    simp only [smul_zero, add_zero, zero_add, Matrix.trace_add, Matrix.trace_smul,
      trace_qubitKetBra, smul_eq_mul, mul_one, Complex.ofReal_add, Complex.ofReal_pow]; ring
  have hpurity_lt : c ^ 4 + s ^ 4 < 1 := by
    have hpos : 0 < 2 * (c ^ 2 * s ^ 2) :=
      mul_pos (by norm_num) (mul_pos (sq_pos_of_ne_zero hc_ne) (sq_pos_of_ne_zero hs_ne))
    nlinarith [show c ^ 4 + s ^ 4 = (c ^ 2 + s ^ 2) ^ 2 - 2 * (c ^ 2 * s ^ 2) by ring, hcs]
  have hre_lt : RCLike.re (ρB₁ * ρB₁).trace < 1 := by
    rw [hp₁, RCLike.re_eq_complex_re, Complex.ofReal_re]; exact hpurity_lt
  have hre₂ : RCLike.re (ρB₂ * ρB₂).trace < 1 := by
    rw [hp₂, RCLike.re_eq_complex_re, Complex.ofReal_re]; exact hpurity_lt
  have hreS : RCLike.re (ρS * ρS).trace < 1 := by
    rw [hpS, RCLike.re_eq_complex_re, Complex.ofReal_re]; exact hpurity_lt
  have hψ_unit : star ψ ⬝ᵥ ψ = 1 := by
    have hstar : star ψ = (c : ℂ) • star (tripartiteKet e₁ e₂ 0) +
        (Complex.I * (s : ℂ)) • star (tripartiteKet e₁' e₂' 1) := by
      rw [hψ]; ext x
      rcases x with ⟨⟨b₁, b₂⟩, s'⟩
      fin_cases s' <;> simp [Complex.conj_ofReal]
    rw [hstar, hψ, sub_eq_add_neg]
    simp only [add_dotProduct, dotProduct_add, dotProduct_neg, smul_dotProduct, dotProduct_smul,
      dotProduct_tripartiteKet, he₁, he₂, he₁', he₂', smul_eq_mul, mul_one, ↓reduceIte]
    norm_num [Fin.ext_iff]
    rw [show (c : ℂ) * (c : ℂ) + -(Complex.I * (s : ℂ) * (Complex.I * (s : ℂ))) =
      (c : ℂ) ^ 2 - Complex.I ^ 2 * (s : ℂ) ^ 2 by ring, Complex.I_sq, neg_one_mul, sub_neg_eq_add,
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hcs, Complex.ofReal_one]
  refine ⟨hp₁, hp₂, hpS, hre_lt, ?_, ?_, ?_⟩
  · intro f h hprod
    let e : (B₁ × B₂) × Fin 2 ≃ B₁ × (B₂ × Fin 2) :=
      { toFun := fun p ↦ (p.1.1, (p.1.2, p.2)), invFun := fun q ↦ ((q.1, q.2.1), q.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    refine not_prod_of_reduced_purity_lt_one hψ_unit e ?_ hre_lt
      (by ext ⟨a, ⟨b, i⟩⟩; exact congr_fun hprod ((a, b), i))
    ext i j; dsimp only [ρB₁, ρ]
    rw [Matrix.partialTraceRight_apply, Matrix.partialTraceRight_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.partialTraceRight_apply, Fin.sum_univ_two]; simp [e, Matrix.vecMulVec_apply]
  · intro f h hprod
    let e : (B₁ × B₂) × Fin 2 ≃ B₂ × (B₁ × Fin 2) :=
      { toFun := fun p ↦ (p.1.2, (p.1.1, p.2)), invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    refine not_prod_of_reduced_purity_lt_one hψ_unit e ?_ hre₂
      (by ext ⟨b, ⟨a, i⟩⟩; exact congr_fun hprod ((a, b), i))
    ext i j; dsimp only [ρB₂, ρ]
    rw [Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.partialTraceRight_apply, Fin.sum_univ_two]; simp [e, Matrix.vecMulVec_apply]
  · intro f h hprod
    let e : (B₁ × B₂) × Fin 2 ≃ Fin 2 × (B₁ × B₂) := Equiv.prodComm (B₁ × B₂) (Fin 2)
    refine not_prod_of_reduced_purity_lt_one hψ_unit e ?_ hreS
      (by ext ⟨i, b⟩; exact (congr_fun hprod (b, i)).trans (mul_comm _ _))
    ext i j; dsimp only [ρS, ρ]
    rw [Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply]
    simp [e, Matrix.vecMulVec_apply]

/-- **Genuine Tripartite Entanglement and Exact Cycle Transfer (Eq. (11), L243)**. -/
theorem tripartite_entanglement_and_cycle_transfer {B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian)
    {β₁ β₂ a₀ a₁ EB₁ EB₂ EB₁' EB₂' : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (ha : a₀ < a₁)
    (hE : EB₁ + EB₂ + a₀ = EB₁' + EB₂' + a₁)
    (hK : β₁ * EB₁ + β₂ * EB₂ = β₁ * EB₁' + β₂ * EB₂')
    {e₁ e₁' : B₁ → ℂ} {e₂ e₂' : B₂ → ℂ}
    (he₁_norm : star e₁ ⬝ᵥ e₁ = 1) (he₁'_norm : star e₁' ⬝ᵥ e₁' = 1)
    (he₂_norm : star e₂ ⬝ᵥ e₂ = 1) (he₂'_norm : star e₂' ⬝ᵥ e₂' = 1)
    (he₁ : HB₁ *ᵥ e₁ = (EB₁ : ℂ) • e₁) (he₁' : HB₁ *ᵥ e₁' = (EB₁' : ℂ) • e₁')
    (he₂ : HB₂ *ᵥ e₂ = (EB₂ : ℂ) • e₂) (he₂' : HB₂ *ᵥ e₂' = (EB₂' : ℂ) • e₂')
    {ħ g : ℝ} (hħ : ħ ≠ 0) (hg : 0 < g) :
    let u := fun _ : Unit ↦ tripartiteKet e₁ e₂ 0
    let v := fun _ : Unit ↦ tripartiteKet e₁' e₂' 1
    let H_in := drivingInteractionHamiltonian ħ g Finset.univ u v
    EB₁ ≠ EB₁' ∧ EB₂ ≠ EB₂' ∧ star e₁ ⬝ᵥ e₁' = 0 ∧ star e₂ ⬝ᵥ e₂' = 0 ∧
      (∀ t : ℝ, (∀ z : ℤ, g * t ≠ z * (Real.pi / 2)) →
        let ψt := drivingUnitary H_in ħ t *ᵥ u ()
        let ρt := Matrix.vecMulVec ψt (star ψt)
        let ρB₁ := ρt.partialTraceRight.partialTraceRight
        let ρB₂ := ρt.partialTraceRight.partialTraceLeft
        let ρS := ρt.partialTraceLeft
        (ρB₁ * ρB₁).trace = ((Real.cos (g * t) ^ 4 + Real.sin (g * t) ^ 4 : ℝ) : ℂ) ∧
        (ρB₂ * ρB₂).trace = ((Real.cos (g * t) ^ 4 + Real.sin (g * t) ^ 4 : ℝ) : ℂ) ∧
        (ρS * ρS).trace = ((Real.cos (g * t) ^ 4 + Real.sin (g * t) ^ 4 : ℝ) : ℂ) ∧
        RCLike.re (ρB₁ * ρB₁).trace < 1 ∧
        (∀ (f : B₁ → ℂ) (h : B₂ × Fin 2 → ℂ), ψt ≠ fun p ↦ f p.1.1 * h (p.1.2, p.2)) ∧
        (∀ (f : B₂ → ℂ) (h : B₁ × Fin 2 → ℂ), ψt ≠ fun p ↦ f p.1.2 * h (p.1.1, p.2)) ∧
        (∀ (f : B₁ × B₂ → ℂ) (h : Fin 2 → ℂ), ψt ≠ fun p ↦ f p.1 * h p.2)) ∧
      drivingUnitary H_in ħ (engineCycleTime g) *ᵥ u () = (-Complex.I) • v () ∧
      drivingUnitary H_in ħ (engineCycleTime g) * Matrix.vecMulVec (u ()) (star (u ())) *
        (drivingUnitary H_in ħ (engineCycleTime g))ᴴ = Matrix.vecMulVec (v ()) (star (v ())) := by
  intro u v H_in
  have hβ₂ : 0 < β₂ := hβ₁.trans hβ
  have hEB₁ : EB₁ ≠ EB₁' := sub_ne_zero.mp (pos_of_mul_pos_right
    ((by nlinarith : (β₂ - β₁) * (EB₁ - EB₁') = β₂ * (a₁ - a₀)) ▸
      mul_pos hβ₂ (sub_pos.mpr ha)) (sub_pos.mpr hβ).le).ne'
  have hEB₂ : EB₂ ≠ EB₂' := (sub_ne_zero.mp (pos_of_mul_pos_right
    ((by nlinarith : (β₂ - β₁) * (EB₂' - EB₂) = β₁ * (a₁ - a₀)) ▸
      mul_pos hβ₁ (sub_pos.mpr ha)) (sub_pos.mpr hβ).le).ne').symm
  have horth₁ : star e₁ ⬝ᵥ e₁' = 0 := orthogonal_eigenvectors_of_isHermitian hHB₁ he₁ he₁' hEB₁
  have horth₂ : star e₂ ⬝ᵥ e₂' = 0 := orthogonal_eigenvectors_of_isHermitian hHB₂ he₂ he₂' hEB₂
  have horth : IsOrthonormalBlockPairs (Finset.univ : Finset Unit) u v := by
    rw [isOrthonormalBlockPairs_iff]
    refine ⟨fun α _ β _ ↦ ?_, fun α _ β _ ↦ ?_, fun _ b ↦ by simp [u], fun _ b ↦ by simp [v]⟩
    · rw [Subsingleton.elim α β]; simp [u, dotProduct_tripartiteKet, he₁_norm, he₂_norm]
    · rw [Subsingleton.elim α β]; simp [v, dotProduct_tripartiteKet, he₁'_norm, he₂'_norm]
  refine ⟨hEB₁, hEB₂, horth₁, horth₂, ?_,
    drivingUnitary_at_engineCycleTime_mulVec hħ hg.ne' horth (Finset.mem_univ ()),
    drivingUnitary_at_engineCycleTime_conj_vecMulVec hħ hg.ne' horth (Finset.mem_univ ())⟩
  intro t ht ψt ρt ρB₁ ρB₂ ρS
  obtain ⟨hc_ne, hs_ne⟩ := cos_ne_zero_and_sin_ne_zero_of_ne_int_mul_pi_div_two ht
  exact tripartite_rabi_reduced_states he₁_norm he₁'_norm he₂_norm he₂'_norm horth₁ horth₂
    (Real.cos (g * t)) (Real.sin (g * t)) ψt
    (drivingUnitary_mulVec_eq_rabi hħ g horth (Finset.mem_univ ()) t)
    (Real.cos_sq_add_sin_sq (g * t)) hc_ne hs_ne

private lemma inner_toLp_eq_dotProduct_local {n : Type*} [Fintype n] (w z : n → ℂ) :
    ⟪WithLp.toLp 2 w, WithLp.toLp 2 z⟫_ℂ = star w ⬝ᵥ z := by
  rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]

private lemma norm_toLp_eq_one_of_dotProduct_local {n : Type*} [Fintype n] {w : n → ℂ}
    (hw : star w ⬝ᵥ w = 1) : ‖WithLp.toLp 2 w‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = 1 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) (WithLp.toLp 2 w)
    rw [inner_toLp_eq_dotProduct_local, hw, RCLike.one_re] at h; exact h.symm
  nlinarith [norm_nonneg (WithLp.toLp 2 w)]

private lemma orthonormal_toLp_pair {ι B₁ B₂ : Type*} [DecidableEq ι] [Fintype B₁] [Fintype B₂]
    {s : Finset ι} {u v : ι → (B₁ × B₂) × Fin 2 → ℂ}
    (horth : IsOrthonormalBlockPairs s u v) {α : ι} (hα : α ∈ s) :
    ‖WithLp.toLp 2 (u α)‖ = 1 ∧ ‖WithLp.toLp 2 (v α)‖ = 1 ∧
      ⟪WithLp.toLp 2 (u α), WithLp.toLp 2 (v α)⟫_ℂ = 0 := by
  have h := isOrthonormalBlockPairs_iff.mp horth
  exact ⟨norm_toLp_eq_one_of_dotProduct_local (by simpa using h.1 α hα α hα),
    norm_toLp_eq_one_of_dotProduct_local (by simpa using h.2.1 α hα α hα),
    by rw [inner_toLp_eq_dotProduct_local]; exact horth.dotProduct_u_v hα hα⟩

/-- **Time-Independent Energy Uncertainty `Δ H_in = ħ g` (Eq. (13), L258)**. -/
theorem observableUncertainty_drivingInteractionHamiltonian {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {ħ g : ℝ} (hħ : 0 < ħ) (hg : 0 ≤ g) {s : Finset ι} {u v : ι → (B₁ × B₂) × Fin 2 → ℂ}
    (horth : IsOrthonormalBlockPairs s u v) {α : ι} (hα : α ∈ s) (t : ℝ) :
    let H_in := drivingInteractionHamiltonian ħ g s u v
    let ψt := WithLp.toLp 2 (drivingUnitary H_in ħ t *ᵥ u α)
    QuantumInformation.observableUncertainty (Matrix.toEuclideanCLM (𝕜 := ℂ) H_in) ψt = ħ * g := by
  intro H_in ψt
  let uLp : EuclideanSpace ℂ ((B₁ × B₂) × Fin 2) := WithLp.toLp 2 (u α)
  let vLp : EuclideanSpace ℂ ((B₁ × B₂) × Fin 2) := WithLp.toLp 2 (v α)
  obtain ⟨hu1, hv1, huv⟩ := orthonormal_toLp_pair horth hα
  have hvu : ⟪vLp, uLp⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have huu : ⟪uLp, uLp⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu1]; norm_num
  have hvv : ⟪vLp, vLp⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv1]; norm_num
  have hψt_rabi : ψt = QuantumInformation.rabiGeodesic uLp vLp g t := by
    rw [show ψt = Matrix.toEuclideanCLM (𝕜 := ℂ) (drivingUnitary H_in ħ t) uLp from
      (Matrix.toEuclideanCLM_toLp _ _).symm]
    exact drivingUnitary_toEuclideanCLM_eq_rabiGeodesic hħ.ne' g horth hα t
  have hψ1 : ‖ψt‖ = 1 := hψt_rabi ▸ QuantumInformation.norm_rabiGeodesic hu1 hv1 huv g t
  have hTu : Matrix.toEuclideanCLM (𝕜 := ℂ) H_in uLp = (ħ * g : ℂ) • vLp := by
    rw [show uLp = WithLp.toLp 2 (u α) from rfl, Matrix.toEuclideanCLM_toLp,
      drivingInteractionHamiltonian_mulVec_u ħ g horth hα]; rfl
  have hTv : Matrix.toEuclideanCLM (𝕜 := ℂ) H_in vLp = (ħ * g : ℂ) • uLp := by
    rw [show vLp = WithLp.toLp 2 (v α) from rfl, Matrix.toEuclideanCLM_toLp,
      drivingInteractionHamiltonian_mulVec_v ħ g horth hα]; rfl
  let w := QuantumInformation.rabiGeodesic vLp uLp g t
  have hTψ : Matrix.toEuclideanCLM (𝕜 := ℂ) H_in ψt = ((ħ * g : ℝ) : ℂ) • w := by
    rw [hψt_rabi, QuantumInformation.rabiGeodesic_def, map_sub, map_smul, map_smul, hTu, hTv,
      show w = QuantumInformation.rabiGeodesic vLp uLp g t from rfl,
      QuantumInformation.rabiGeodesic_def]
    ext i; simp; ring
  have hinner0 : ⟪ψt, Matrix.toEuclideanCLM (𝕜 := ℂ) H_in ψt⟫_ℂ = 0 := by
    rw [hTψ, hψt_rabi, QuantumInformation.rabiGeodesic_def,
      show w = QuantumInformation.rabiGeodesic vLp uLp g t from rfl,
      QuantumInformation.rabiGeodesic_def, inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, huv, hvu, huu, hvv]
    simp only [mul_zero, mul_one, sub_zero, zero_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I, neg_mul]; ring
  have hnorm_Tψ : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_in ψt‖ = ħ * g := by
    rw [hTψ, norm_smul, QuantumInformation.norm_rabiGeodesic hv1 hu1 hvu g t, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hħ.le hg)]
  have hsq := QuantumInformation.observableUncertainty_sq_of_norm_eq_one
    (Matrix.toEuclideanCLM (𝕜 := ℂ) H_in) hψ1
  rw [hinner0, norm_zero, zero_pow two_ne_zero, sub_zero, hnorm_Tψ] at hsq
  nlinarith [QuantumInformation.observableUncertainty_nonneg
    (Matrix.toEuclideanCLM (𝕜 := ℂ) H_in) ψt, mul_nonneg hħ.le hg]

/-- **Maximum Attainable Uncertainty**: every bounded observable `K` with `‖K‖ ≤ ħ * g` satisfies
`observableUncertainty K φ ≤ ħ * g` on unit states. -/
theorem observableUncertainty_le_drivingInteractionHamiltonian {n : Type*} [Fintype n]
    (K : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) {ħ g : ℝ} (hnorm : ‖K‖ ≤ ħ * g)
    {φ : EuclideanSpace ℂ n} (hφ : ‖φ‖ = 1) :
    QuantumInformation.observableUncertainty K φ ≤ ħ * g :=
  (QuantumInformation.observableUncertainty_le_norm K hφ).trans hnorm

/-- **Exact Geodesic Angle Growth and Speed `g` (L256–260)**. -/
theorem fubiniStudyAngle_driving_add {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {ħ g δt : ℝ} (hħ : ħ ≠ 0) (hg : 0 ≤ g) (hδt : 0 ≤ δt) (hle : g * δt ≤ Real.pi / 2)
    {s : Finset ι} {u v : ι → (B₁ × B₂) × Fin 2 → ℂ} (horth : IsOrthonormalBlockPairs s u v)
    {α : ι} (hα : α ∈ s) (t : ℝ) :
    let U := fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
      (drivingUnitary (drivingInteractionHamiltonian ħ g s u v) ħ τ) (WithLp.toLp 2 (u α))
    QuantumInformation.fubiniStudyAngle (U t) (U (t + δt)) = g * δt := by
  intro U; obtain ⟨hu1, hv1, huv⟩ := orthonormal_toLp_pair horth hα
  simp only [U, drivingUnitary_toEuclideanCLM_eq_rabiGeodesic hħ g horth hα]
  exact QuantumInformation.fubiniStudyAngle_rabiGeodesic_add hu1 hv1 huv hg hδt hle t

/-- Right-sided derivative of the Fubini–Study angle along `drivingUnitary` equals `g`. -/
theorem hasDerivWithinAt_fubiniStudyAngle_driving {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {ħ g : ℝ} (hħ : ħ ≠ 0) (hg : 0 < g) {s : Finset ι} {u v : ι → (B₁ × B₂) × Fin 2 → ℂ}
    (horth : IsOrthonormalBlockPairs s u v) {α : ι} (hα : α ∈ s) (t : ℝ) :
    let U := fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
      (drivingUnitary (drivingInteractionHamiltonian ħ g s u v) ħ τ) (WithLp.toLp 2 (u α))
    HasDerivWithinAt (fun τ ↦ QuantumInformation.fubiniStudyAngle (U t) (U τ)) g
      (Set.Ici t) t := by
  intro U; obtain ⟨hu1, hv1, huv⟩ := orthonormal_toLp_pair horth hα
  simp only [U, drivingUnitary_toEuclideanCLM_eq_rabiGeodesic hħ g horth hα]
  exact QuantumInformation.hasDerivWithinAt_fubiniStudyAngle_rabiGeodesic hu1 hv1 huv hg t

/-- **Minimum Transformation Time and Maximum Power Optimality (Eq. (12), L256–260)**. -/
theorem engineCycleTime_le_and_power_le_engineMaxPower {B₁ B₂ : Type*}
    [Fintype B₁] [Fintype B₂]
    {φ : ℝ → EuclideanSpace ℂ ((B₁ × B₂) × Fin 2)}
    {K : ℝ → (EuclideanSpace ℂ ((B₁ × B₂) × Fin 2) →L[ℂ]
      EuclideanSpace ℂ ((B₁ × B₂) × Fin 2))}
    {τ' ħ g a₀ a₁ : ℝ} (hτ' : 0 < τ') (hħ : 0 < ħ) (hg : 0 < g) (ha : a₀ < a₁)
    (hunit : ∀ t ∈ Set.Icc 0 τ', ‖φ t‖ = 1)
    (hschrod : ∀ t ∈ Set.Icc 0 τ', HasDerivAt φ (((-Complex.I / ħ) : ℂ) • K t (φ t)) t)
    (hnorm : ∀ t ∈ Set.Icc 0 τ', ‖K t‖ ≤ ħ * g)
    (horth : ⟪φ 0, φ τ'⟫_ℂ = 0) :
    engineCycleTime g ≤ τ' ∧ (a₁ - a₀) / τ' ≤ engineMaxPower g (a₁ - a₀) := by
  have hle : engineCycleTime g ≤ τ' := by
    rw [engineCycleTime_def]
    exact QuantumInformation.orthogonal_time_ge_pi_div_two hτ'.le hħ hg hunit hschrod hnorm horth
  refine ⟨hle, ?_⟩
  rw [← work_div_engineCycleTime hg.ne' (a₁ - a₀)]
  exact div_le_div_of_nonneg_left (sub_pos.mpr ha).le
    (by rw [engineCycleTime_def]; positivity) hle

private lemma bosonNumber_eigenvec (N : ℕ) (k : Fin N) :
    QuantumInformation.bosonNumber N *ᵥ Pi.single k 1 = (((k : ℕ) : ℝ) : ℂ) • Pi.single k 1 := by
  rw [QuantumInformation.bosonNumber_eq_diagonal]
  ext j; by_cases hj : j = k <;> simp [Matrix.mulVec_diagonal, hj]

private lemma tripartiteKet_boson_eigenpair (n m : Fin 3) :
    let HB₁ := (2 : ℂ) • QuantumInformation.bosonNumber 4
    let HB₂ := QuantumInformation.bosonNumber 4
    let u₀ := tripartiteKet (Pi.single n.succ 1) (Pi.single m.castSucc 1) 0
    let v₀ := tripartiteKet (Pi.single n.castSucc 1) (Pi.single m.succ 1) 1
    let Etot : ℝ := 2 * ((n : ℕ) + 1 : ℝ) + (m : ℕ) + 1
    let Ktot : ℝ := 1 * (2 * ((n : ℕ) + 1 : ℝ)) + 2 * (m : ℕ)
    compactTotalHamiltonian HB₁ HB₂ 1 2 *ᵥ u₀ = (Etot : ℂ) • u₀ ∧
    compactTotalHamiltonian HB₁ HB₂ 1 2 *ᵥ v₀ = (Etot : ℂ) • v₀ ∧
    compactBathWeightedHamiltonian HB₁ HB₂ 1 2 *ᵥ u₀ = (Ktot : ℂ) • u₀ ∧
    compactBathWeightedHamiltonian HB₁ HB₂ 1 2 *ᵥ v₀ = (Ktot : ℂ) • v₀ := by
  intro HB₁ HB₂ u₀ v₀ Etot Ktot
  have htri : ∀ (e₁ e₂ : Fin 4 → ℂ) (E₁ E₂ : ℝ) (s : Fin 2),
      HB₁ *ᵥ e₁ = (E₁ : ℂ) • e₁ → HB₂ *ᵥ e₂ = (E₂ : ℂ) • e₂ →
      compactTotalHamiltonian HB₁ HB₂ 1 2 *ᵥ tripartiteKet e₁ e₂ s =
        ((E₁ + E₂ + if s = 0 then (1 : ℝ) else 2 : ℝ) : ℂ) • tripartiteKet e₁ e₂ s ∧
      compactBathWeightedHamiltonian HB₁ HB₂ 1 2 *ᵥ tripartiteKet e₁ e₂ s =
        ((1 * E₁ + 2 * E₂ : ℝ) : ℂ) • tripartiteKet e₁ e₂ s := by
    intro e₁ e₂ E₁ E₂ s hs₁ hs₂
    have hHB : Matrix.kroneckerSum HB₁ HB₂ *ᵥ (fun b : Fin 4 × Fin 4 ↦ e₁ b.1 * e₂ b.2) =
        ((E₁ + E₂ : ℝ) : ℂ) • fun b : Fin 4 × Fin 4 ↦ e₁ b.1 * e₂ b.2 := by
      simpa [Complex.ofReal_add] using Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul hs₁ hs₂
    have hHS : compactSystemHamiltonian 1 2 *ᵥ (fun i : Fin 2 ↦ if i = s then (1 : ℂ) else 0) =
        ((if s = 0 then (1 : ℝ) else 2 : ℝ) : ℂ) •
          fun i : Fin 2 ↦ if i = s then (1 : ℂ) else 0 := by
      rw [compactSystemHamiltonian_def]
      ext i; rw [Matrix.mulVec_diagonal]; fin_cases s <;> fin_cases i <;> simp
    have hK : Matrix.kroneckerSum ((1 : ℝ) • HB₁) ((2 : ℝ) • HB₂) *ᵥ
        (fun b : Fin 4 × Fin 4 ↦ e₁ b.1 * e₂ b.2) =
        ((1 * E₁ + 2 * E₂ : ℝ) : ℂ) • fun b : Fin 4 × Fin 4 ↦ e₁ b.1 * e₂ b.2 := by
      have hs₁' : ((1 : ℝ) • HB₁) *ᵥ e₁ = ((1 * E₁ : ℝ) : ℂ) • e₁ := by
        rw [Matrix.smul_mulVec, hs₁]; ext i; simp [Complex.real_smul]
      have hs₂' : ((2 : ℝ) • HB₂) *ᵥ e₂ = ((2 * E₂ : ℝ) : ℂ) • e₂ := by
        rw [Matrix.smul_mulVec, hs₂]; ext i; simp [Complex.real_smul]; ring
      simpa [Complex.ofReal_add] using Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul hs₁' hs₂'
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (fun i : Fin 2 ↦ if i = s then (1 : ℂ) else 0) =
        (1 : ℂ) • fun i : Fin 2 ↦ if i = s then (1 : ℂ) else 0 := by simp
    have htk : tripartiteKet e₁ e₂ s = fun ij : (Fin 4 × Fin 4) × Fin 2 ↦
        (fun b : Fin 4 × Fin 4 ↦ e₁ b.1 * e₂ b.2) ij.1 * (if ij.2 = s then 1 else 0) := by
      ext ij; simp [tripartiteKet_apply]
    refine ⟨?_, ?_⟩
    · rw [compactTotalHamiltonian_def, htk]
      simpa [Complex.ofReal_add] using Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul hHB hHS
    · rw [compactBathWeightedHamiltonian_def, htk]
      simpa [mul_one] using Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul hK h1
  have heig₁ : ∀ k : Fin 4, HB₁ *ᵥ Pi.single k 1 = ((2 * (k : ℕ) : ℝ) : ℂ) • Pi.single k 1 :=
    fun k ↦ by
      rw [show HB₁ = (2 : ℂ) • QuantumInformation.bosonNumber 4 from rfl, Matrix.smul_mulVec,
        bosonNumber_eigenvec, smul_smul]; ext i; simp
  have hu := htri _ _ (2 * (n.succ : ℕ)) (m.castSucc : ℕ) 0
    (heig₁ n.succ) (bosonNumber_eigenvec 4 m.castSucc)
  have hv := htri _ _ (2 * (n.castSucc : ℕ)) (m.succ : ℕ) 1
    (heig₁ n.castSucc) (bosonNumber_eigenvec 4 m.succ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hu.1 using 2; simp [Etot, Fin.val_succ]
  · convert hv.1 using 2; simp [Etot, Fin.val_succ]; ring
  · convert hu.2 using 2; simp [Ktot, Fin.val_succ]
  · convert hv.2 using 2; simp [Ktot, Fin.val_succ]; ring

/-- **Concrete Non-Degenerate Bosonic Witness**: explicit Carnot-at-maximum-power engine on
`B₁ = Fin 4`, `B₂ = Fin 4` with `HB₁ = 2 n̂_4`, `HB₂ = n̂_4`, `β₁ = 1`, `β₂ = 2`, `a = 1`,
`EW₁ = 1`, `EW₂ = 0` (`a₀ = 1`, `a₁ = 2`, `ħ = 1`, `g = 1`), pairing `(n+1, m, 0) ↔ (n, m+1, 1)`
for `n, m < 3`. -/
theorem bosonic_carnot_max_power_engine :
    let HB₁ := (2 : ℂ) • QuantumInformation.bosonNumber 4
    let HB₂ := QuantumInformation.bosonNumber 4
    let u : Fin 3 × Fin 3 → (Fin 4 × Fin 4) × Fin 2 → ℂ := fun p ↦
      tripartiteKet (Pi.single p.1.succ 1) (Pi.single p.2.castSucc 1) 0
    let v : Fin 3 × Fin 3 → (Fin 4 × Fin 4) × Fin 2 → ℂ := fun p ↦
      tripartiteKet (Pi.single p.1.castSucc 1) (Pi.single p.2.succ 1) 1
    let H_in := drivingInteractionHamiltonian 1 1 Finset.univ u v
    let U := drivingUnitary H_in 1 (engineCycleTime 1)
    HB₁.IsHermitian ∧ HB₂.IsHermitian ∧ H_in.IsHermitian ∧ H_in ≠ 0 ∧
      Commute H_in (compactTotalHamiltonian HB₁ HB₂ 1 2) ∧
      Commute H_in (compactBathWeightedHamiltonian HB₁ HB₂ 1 2) ∧
      IsSLTOUnitary HB₁ HB₂ (qubitHamiltonian 1) (qubitHamiltonian 1)
        (qubitHamiltonian 1) (qubitHamiltonian 0) 1 2 (liftCompactUnitaryToSLTO U) ∧
      (∀ (p : Fin 3 × Fin 3) (t : ℝ), (∀ z : ℤ, 1 * t ≠ z * (Real.pi / 2)) →
        let ψt := drivingUnitary H_in 1 t *ᵥ u p
        let ρt := Matrix.vecMulVec ψt (star ψt)
        RCLike.re (ρt.partialTraceRight.partialTraceRight *
          ρt.partialTraceRight.partialTraceRight).trace < 1) ∧
      U *ᵥ u (0, 0) = (-Complex.I) • v (0, 0) ∧
      carnotEfficiency 1 2 = 1 / 2 ∧ engineCycleTime 1 = Real.pi / 2 ∧
      engineMaxPower 1 1 = 2 / Real.pi := by
  intro HB₁ HB₂ u v H_in U
  have hHB₁ : HB₁.IsHermitian :=
    (QuantumInformation.bosonNumber_isHermitian 4).smul (show IsSelfAdjoint (2 : ℂ) by simp)
  have hHB₂ : HB₂.IsHermitian := QuantumInformation.bosonNumber_isHermitian 4
  have heig₁ : ∀ k : Fin 4, HB₁ *ᵥ Pi.single k 1 = ((2 * (k : ℕ) : ℝ) : ℂ) • Pi.single k 1 :=
    fun k ↦ by
      rw [show HB₁ = (2 : ℂ) • QuantumInformation.bosonNumber 4 from rfl, Matrix.smul_mulVec,
        bosonNumber_eigenvec, smul_smul]; ext i; simp
  have hsingle_norm : ∀ k : Fin 4, star (Pi.single k (1 : ℂ)) ⬝ᵥ Pi.single k (1 : ℂ) = 1 :=
    fun k ↦ by
      rw [dotProduct, Fintype.sum_eq_single k]
      · simp
      · intro j hj; simp [hj]
  let Etot : Fin 3 × Fin 3 → ℝ := fun p ↦ 2 * ((p.1 : ℕ) + 1 : ℝ) + (p.2 : ℕ) + 1
  let Ktot : Fin 3 × Fin 3 → ℝ := fun p ↦ 1 * (2 * ((p.1 : ℕ) + 1 : ℝ)) + 2 * (p.2 : ℕ)
  have hu_E : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
      compactTotalHamiltonian HB₁ HB₂ 1 2 *ᵥ u p = (Etot p : ℂ) • u p :=
    fun p _ ↦ (tripartiteKet_boson_eigenpair p.1 p.2).1
  have hv_E : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
      compactTotalHamiltonian HB₁ HB₂ 1 2 *ᵥ v p = (Etot p : ℂ) • v p :=
    fun p _ ↦ (tripartiteKet_boson_eigenpair p.1 p.2).2.1
  have hu_K : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
      compactBathWeightedHamiltonian HB₁ HB₂ 1 2 *ᵥ u p = (Ktot p : ℂ) • u p :=
    fun p _ ↦ (tripartiteKet_boson_eigenpair p.1 p.2).2.2.1
  have hv_K : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
      compactBathWeightedHamiltonian HB₁ HB₂ 1 2 *ᵥ v p = (Ktot p : ℂ) • v p :=
    fun p _ ↦ (tripartiteKet_boson_eigenpair p.1 p.2).2.2.2
  have horth : IsOrthonormalBlockPairs (Finset.univ : Finset (Fin 3 × Fin 3)) u v := by
    rw [isOrthonormalBlockPairs_iff]
    have hdot : ∀ i j : Fin 4, star (Pi.single i (1 : ℂ)) ⬝ᵥ Pi.single j (1 : ℂ) =
        if i = j then 1 else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, dotProduct, Pi.single_apply]
    refine ⟨fun a _ b _ ↦ ?_, fun a _ b _ ↦ ?_, fun _ b ↦ by simp [u], fun _ b ↦ by simp [v]⟩ <;>
      simp only [u, v, dotProduct_tripartiteKet, hdot] <;>
      by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;>
        simp [Prod.ext_iff, Fin.ext_iff, h1, h2] <;> omega
  have hH_herm := isHermitian_drivingInteractionHamiltonian 1 1 Finset.univ u v
  have hH_ne : H_in ≠ 0 := fun h0 ↦ by
    have h1 := drivingInteractionHamiltonian_mulVec_u 1 1 horth
      (Finset.mem_univ ((0, 0) : Fin 3 × Fin 3))
    rw [show drivingInteractionHamiltonian 1 1 Finset.univ u v = H_in from rfl, h0,
      Matrix.zero_mulVec, Complex.ofReal_one, one_mul, one_smul] at h1
    have hval := congr_fun h1 ((0, 1), 1); simp [v, tripartiteKet_apply] at hval
  have hSLTO := isSLTOUnitary_liftCompactUnitaryToSLTO (drivingUnitary_mem_unitaryGroup hH_herm 1 _)
    (by rw [show (1 : ℝ) + 1 + 0 = 2 by norm_num]
        exact commute_drivingUnitary_total hHB₁ hHB₂ 1 2 1 1 (engineCycleTime 1) Finset.univ u v
          hu_E hv_E)
    (commute_drivingUnitary_weighted hHB₁ hHB₂ 1 2 1 1 (engineCycleTime 1)
      Finset.univ u v hu_K hv_K) (by norm_num)
  have hent : ∀ (p : Fin 3 × Fin 3) (t : ℝ), (∀ z : ℤ, 1 * t ≠ z * (Real.pi / 2)) →
      let ψt := drivingUnitary H_in 1 t *ᵥ u p
      let ρt := Matrix.vecMulVec ψt (star ψt)
      RCLike.re (ρt.partialTraceRight.partialTraceRight *
        ρt.partialTraceRight.partialTraceRight).trace < 1 := by
    intro p t ht ψt ρt
    have horth₁ := orthogonal_eigenvectors_of_isHermitian hHB₁ (heig₁ p.1.succ)
      (heig₁ p.1.castSucc) (by simp [Fin.val_succ] : (2 * (p.1.succ : ℕ) : ℝ) ≠ _)
    have horth₂ := orthogonal_eigenvectors_of_isHermitian hHB₂ (bosonNumber_eigenvec 4 p.2.castSucc)
      (bosonNumber_eigenvec 4 p.2.succ) (by simp [Fin.val_succ] : ((p.2.castSucc : ℕ) : ℝ) ≠ _)
    obtain ⟨hc_ne, hs_ne⟩ := cos_ne_zero_and_sin_ne_zero_of_ne_int_mul_pi_div_two ht
    exact (tripartite_rabi_reduced_states (hsingle_norm p.1.succ) (hsingle_norm p.1.castSucc)
      (hsingle_norm p.2.castSucc) (hsingle_norm p.2.succ) horth₁ horth₂
      (Real.cos (1 * t)) (Real.sin (1 * t)) ψt
      (by simpa [u, v] using
        drivingUnitary_mulVec_eq_rabi one_ne_zero 1 horth (Finset.mem_univ p) t)
      (Real.cos_sq_add_sin_sq (1 * t)) hc_ne hs_ne).2.2.2.1
  refine ⟨hHB₁, hHB₂, hH_herm, hH_ne,
    commute_drivingInteractionHamiltonian_total hHB₁ hHB₂ 1 2 1 1 Finset.univ u v hu_E hv_E,
    commute_drivingInteractionHamiltonian_weighted hHB₁ hHB₂ 1 2 1 1 Finset.univ u v hu_K hv_K,
    hSLTO, hent,
    drivingUnitary_at_engineCycleTime_mulVec one_ne_zero one_ne_zero horth (Finset.mem_univ _),
    by simp [carnotEfficiency_def]; norm_num, by simp, by simp⟩

end TripartiteEntanglementAndMaxPower

end

end Papers.arxiv_2106_01193
