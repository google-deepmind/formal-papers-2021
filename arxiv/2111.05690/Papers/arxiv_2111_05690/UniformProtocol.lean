module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hüseyin Talha Şenyaşa and Gökhan Torun, "Golden states in resource theory of superposition",
arXiv:2111.05690 (v2), https://arxiv.org/abs/2111.05690, Phys. Rev. A 105, 042410 (2022),
DOI: 10.1103/PhysRevA.105.042410. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2111_05690.Defs

/-!
# Uniform $S_1 \cup S_2$ Conversion Protocol and Majorization Vector

Defines the uniform $S_1 \cup S_2$ superposition-free conversion protocol
(`uniformProtocolS1Matrix`, `IsS2RowSupportedMatrix`, `IsUniformProtocolConvertible`,
`IsUniformProtocolMaximal`), its majorization vector (`majorizationVec`), and the closed-form
diagonal and off-diagonal Gram sum evaluations (`uniformS1GramSum_diag`, `uniformS1GramSum_offDiag`,
`sum_s2_conjTranspose_mul_gram_mul`).

## Main declarations

- Uniform protocol and majorization: `uniformProtocolS1Matrix`,
  `uniformProtocolS1Matrix_mulVec_self`, `IsS2RowSupportedMatrix`, `IsUniformProtocolConvertible`,
  `IsUniformProtocolMaximal`, `IsUniformProtocolConvertible.superpositionConvertible`,
  `IsUniformProtocolMaximal.isMaximalSuperpositionState`, `majorizationVec`,
  `sum_majorizationVec_eq_dotProduct`, `sum_majorizationVec_eq_one`, `majorizationVec_one_apply`,
  `uniformDoublyStochastic`, `uniformDoublyStochastic_mulVec_majorizationVec`.
- Completeness sums: `uniformS1GramSum`, `uniformS1GramSum_def`, `uniformS1GramSum_apply`,
  `uniformS1GramSum_diag`, `uniformS1GramSum_offDiag`, `sum_s2_conjTranspose_mul_gram_mul`.

## Source correspondence

Formalizes the uniform $S_1 \cup S_2$ operator ansatz and majorization vector of Section II
(``, ``) and the uniform doubly stochastic matrix
relation (lines 247–248) and completeness sum evaluations of Section III
(``, ``, ``,
``, ``) of `arXiv:2111.05690v2`.

## Formalization Notes

None.
-/

@[expose] public section

open Module
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2111_05690

private noncomputable abbrev ketBra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : H →ₗ[ℂ] H := InnerProductSpace.rankOne ℂ x y

private lemma ketBra_smul_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℂ) (v : H) : ketBra (a • v) (a • v) = ((‖a‖ ^ 2 : ℝ) : ℂ) • ketBra v v := by
  ext z; simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
    LinearMap.smul_apply, smul_smul, Complex.ofReal_pow]; rw [mul_right_comm, RCLike.conj_mul]; rfl

private lemma star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow]
    rfl
  exact h

/-! ### Explicit Uniform $S_1 \cup S_2$ Conversion Protocol -/

section UniformProtocol

variable {d : ℕ}

/-- Coordinate matrix of an $S_1$ uniform-protocol Kraus operator for `σ : Equiv.Perm (Fin d)`. -/
noncomputable def uniformProtocolS1Matrix (σ : Equiv.Perm (Fin d)) (ψ φ : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦
  if σ j = i then ((Real.sqrt (Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) * (φ (σ j) / ψ j) else 0

@[simp, grind =] lemma uniformProtocolS1Matrix_apply (σ : Equiv.Perm (Fin d))
    (ψ φ : Fin d → ℂ) (i j : Fin d) : uniformProtocolS1Matrix σ ψ φ i j =
      if σ j = i then ((Real.sqrt (Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) * (φ (σ j) / ψ j) else 0 :=
  rfl

/-- When all components of `ψ` are nonzero, each $S_1$ matrix maps `ψ` to `(d!)⁻¹/² • φ`. -/
theorem uniformProtocolS1Matrix_mulVec_self (σ : Equiv.Perm (Fin d)) {ψ φ : Fin d → ℂ}
    (hψ : ∀ j, ψ j ≠ 0) :
    uniformProtocolS1Matrix σ ψ φ *ᵥ ψ = ((Real.sqrt (Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) • φ := by
  ext i; simp only [Matrix.mulVec, dotProduct, uniformProtocolS1Matrix_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [show (∑ j : Fin d, (if σ j = i then ((Real.sqrt (Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) *
      (φ (σ j) / ψ j) else 0) * ψ j) = ∑ j : Fin d, if j = σ.symm i then
        ((Real.sqrt (Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) * φ i else 0 from
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j = σ.symm i
      · subst hj; simp [mul_assoc, div_mul_cancel₀ _ (hψ (σ.symm i))]
      · have hne : σ j ≠ i := fun h ↦ hj (h ▸ (σ.symm_apply_apply j).symm); simp [hne, hj]]
  simp

/-- A matrix `F` is $S_2$ row-supported at row `m` if all entries outside row `m` vanish. -/
def IsS2RowSupportedMatrix (F : Matrix (Fin d) (Fin d) ℂ) (m : Fin d) : Prop :=
  ∀ i j, i ≠ m → F i j = 0

@[simp, grind =] lemma isS2RowSupportedMatrix_iff (F : Matrix (Fin d) (Fin d) ℂ) (m : Fin d) :
    IsS2RowSupportedMatrix F m ↔ ∀ i j, i ≠ m → F i j = 0 := Iff.rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Convertibility of `ψ` to `φ` via the uniform $S_1 \cup S_2$ protocol. -/
def IsUniformProtocolConvertible (c : Fin d → H) (ψ φ : Fin d → ℂ) : Prop :=
  ∃ F : Fin d → Matrix (Fin d) (Fin d) ℂ, (∀ m, IsS2RowSupportedMatrix (F m) m) ∧
    (∀ m, F m *ᵥ ψ = 0) ∧ (∑ σ : Equiv.Perm (Fin d), (uniformProtocolS1Matrix σ ψ φ)ᴴ *
      superpositionGramMatrix c * uniformProtocolS1Matrix σ ψ φ) +
        ∑ m : Fin d, (F m)ᴴ * superpositionGramMatrix c * F m = superpositionGramMatrix c

@[simp, grind =] lemma isUniformProtocolConvertible_iff (c : Fin d → H) (ψ φ : Fin d → ℂ) :
    IsUniformProtocolConvertible c ψ φ ↔ ∃ F : Fin d → Matrix (Fin d) (Fin d) ℂ,
      (∀ m, IsS2RowSupportedMatrix (F m) m) ∧ (∀ m, F m *ᵥ ψ = 0) ∧
      (∑ σ : Equiv.Perm (Fin d), (uniformProtocolS1Matrix σ ψ φ)ᴴ * superpositionGramMatrix c *
        uniformProtocolS1Matrix σ ψ φ) + ∑ m : Fin d, (F m)ᴴ * superpositionGramMatrix c * F m =
          superpositionGramMatrix c := Iff.rfl

/-- A normalized nowhere-vanishing `ketVec c ψ` is uniform-protocol maximal if convertible to all
normalized `ketVec c φ`. -/
def IsUniformProtocolMaximal (c : Fin d → H) (ψ : Fin d → ℂ) : Prop := ‖ketVec c ψ‖ = 1 ∧
  (∀ j, ψ j ≠ 0) ∧ ∀ φ : Fin d → ℂ, ‖ketVec c φ‖ = 1 → IsUniformProtocolConvertible c ψ φ

@[simp, grind =] lemma isUniformProtocolMaximal_iff (c : Fin d → H) (ψ : Fin d → ℂ) :
    IsUniformProtocolMaximal c ψ ↔ ‖ketVec c ψ‖ = 1 ∧ (∀ j, ψ j ≠ 0) ∧
      ∀ φ : Fin d → ℂ, ‖ketVec c φ‖ = 1 → IsUniformProtocolConvertible c ψ φ := Iff.rfl

private lemma eq_freeKrausMatrix_of_isS2RowSupported {F : Matrix (Fin d) (Fin d) ℂ}
    {m : Fin d} (hF : IsS2RowSupportedMatrix F m) :
    F = freeKrausMatrix (fun _ ↦ m) (fun j ↦ F m j) := by
  ext i j; rw [freeKrausMatrix_apply]; split_ifs with h
  · subst h; rfl
  · exact hF i j (Ne.symm h)

/-- Uniform-protocol convertibility implies deterministic superposition convertibility. -/
theorem IsUniformProtocolConvertible.superpositionConvertible [FiniteDimensional ℂ H]
    {c : Fin d → H} {ψ φ : Fin d → ℂ} (hconv : IsUniformProtocolConvertible c ψ φ)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    (hψ : ∀ j, ψ j ≠ 0) :
    SuperpositionConvertible c
      (InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ))
      (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ)) := by
  obtain ⟨F, hF_supp, hF_zero, htp⟩ := hconv; set ι := Equiv.Perm (Fin d) ⊕ Fin d
  let f : ι → Fin d → Fin d := Sum.elim (fun σ j ↦ σ j) (fun m _ ↦ m)
  let α : ι → Fin d → ℂ := Sum.elim
    (fun (σ : Equiv.Perm (Fin d)) (j : Fin d) ↦
      ((Real.sqrt (Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) * (φ (σ j) / ψ j))
    (fun (m : Fin d) (j : Fin d) ↦ F m m j)
  let K₀ : ι → (H →ₗ[ℂ] H) := fun idx ↦ ∑ k : Fin d, α idx k •
    (InnerProductSpace.rankOne ℂ (c (f idx k)) (dualBasis c hc_li hc_span k) : H →ₗ[ℂ] H)
  have hK₀_basis : ∀ idx j, K₀ idx (c j) = α idx j • c (f idx j) := fun idx j ↦ by simp [K₀]
  have hM_inr (m : Fin d) : freeKrausMatrix (f (Sum.inr m)) (α (Sum.inr m)) = F m :=
    (eq_freeKrausMatrix_of_isS2RowSupported (hF_supp m)).symm
  have htp₀ : QuantumInformation.IsTracePreservingKraus K₀ := by
    rw [isTracePreservingKraus_iff_matrix c hc_span K₀ f α hK₀_basis, Fintype.sum_sum_type]
    simp_rw [hM_inr]; exact htp
  refine superpositionConvertible_of_fintype K₀ ⟨htp₀, fun idx ↦ ⟨f idx, α idx, hK₀_basis idx⟩⟩ ?_
  rw [QuantumInformation.krausApply_rankOne, Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin d))) (fun m _ ↦ by
    simp [ketVec_freeKrausMatrix_mulVec c (K₀ (Sum.inr m)) _ _ (hK₀_basis (Sum.inr m)),
      hM_inr m, hF_zero m]), add_zero]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      ketBra (K₀ (Sum.inl σ) (ketVec c ψ)) (K₀ (Sum.inl σ) (ketVec c ψ)) =
        (((Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) • ketBra (ketVec c φ) (ketVec c φ) := fun σ ↦ by
    rw [ketVec_freeKrausMatrix_mulVec c (K₀ (Sum.inl σ)) _ _ (hK₀_basis (Sum.inl σ))]
    change ketBra (ketVec c (uniformProtocolS1Matrix σ ψ φ *ᵥ ψ))
      (ketVec c (uniformProtocolS1Matrix σ ψ φ *ᵥ ψ)) = _
    rw [uniformProtocolS1Matrix_mulVec_self σ hψ, ketVec_smul, ketBra_smul_self,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  rw [mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr (Nat.factorial_ne_zero d)),
    Complex.ofReal_one, one_smul]

/-- Uniform-protocol maximality implies pure-state maximality when `c` is a basis. -/
theorem IsUniformProtocolMaximal.isMaximalSuperpositionState [FiniteDimensional ℂ H]
    {c : Fin d → H} {ψ : Fin d → ℂ} (hmax : IsUniformProtocolMaximal c ψ)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤) :
    IsMaximalSuperpositionState c ψ :=
  ⟨hmax.1, fun φ hφ ↦ (hmax.2.2 φ hφ).superpositionConvertible hc_li hc_span hmax.2.1⟩

end UniformProtocol

/-! ### Majorization Vector and Uniform $S_1 \cup S_2$ Completeness Sums -/

section MajorizationAndSums

variable {d : ℕ}

/-- Majorization vector `x̃_i = x_i^* (G x)_i` associated with a matrix `G` and vector `x`. -/
def majorizationVec (G : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) : Fin d → ℂ :=
  fun i ↦ star (x i) * (G *ᵥ x) i

@[simp, grind =] lemma majorizationVec_apply (G : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ)
    (i : Fin d) : majorizationVec G x i = star (x i) * (G *ᵥ x) i := rfl

/-- Sum of the entries of `majorizationVec G x` equals `star x ⬝ᵥ (G *ᵥ x)`. -/
theorem sum_majorizationVec_eq_dotProduct (G : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    ∑ i : Fin d, majorizationVec G x i = star x ⬝ᵥ (G *ᵥ x) := by simp [dotProduct]

/-- For a normalized state `star x ⬝ᵥ (G *ᵥ x) = 1`, `majorizationVec G x` sums to `1`. -/
theorem sum_majorizationVec_eq_one (G : Matrix (Fin d) (Fin d) ℂ) {x : Fin d → ℂ}
    (hx : star x ⬝ᵥ (G *ᵥ x) = 1) : ∑ i : Fin d, majorizationVec G x i = 1 := by
  rw [sum_majorizationVec_eq_dotProduct, hx]

/-- Orthonormal specialization `G = 1`: `majorizationVec 1 x i = ‖x i‖ ^ 2`. -/
theorem majorizationVec_one_apply (x : Fin d → ℂ) (i : Fin d) :
    majorizationVec (1 : Matrix (Fin d) (Fin d) ℂ) x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp [majorizationVec_apply, RCLike.conj_mul]

/-- The uniform `d × d` doubly stochastic matrix with all entries equal to `1 / d`. -/
noncomputable def uniformDoublyStochastic (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun _ _ ↦ 1 / (d : ℂ)

@[simp, grind =] lemma uniformDoublyStochastic_apply (d : ℕ) (i j : Fin d) :
    uniformDoublyStochastic d i j = 1 / (d : ℂ) := rfl

/-- The uniform `d × d` matrix `uniformDoublyStochastic d` has nonnegative real entries, unit row
and column sums when `[NeZero d]`, and maps the majorization vector `majorizationVec G φ` of every
normalized vector `star φ ⬝ᵥ (G *ᵥ φ) = 1` (including complex-valued entries) to
`(1 / d, …, 1 / d)`. -/
theorem uniformDoublyStochastic_mulVec_majorizationVec [NeZero d]
    (G : Matrix (Fin d) (Fin d) ℂ) {φ : Fin d → ℂ} (hφ : star φ ⬝ᵥ (G *ᵥ φ) = 1) :
    (∀ i j : Fin d, 0 ≤ (uniformDoublyStochastic d i j).re ∧
      (uniformDoublyStochastic d i j).im = 0) ∧
    (∀ i : Fin d, ∑ j : Fin d, uniformDoublyStochastic d i j = 1) ∧
    (∀ j : Fin d, ∑ i : Fin d, uniformDoublyStochastic d i j = 1) ∧
    uniformDoublyStochastic d *ᵥ majorizationVec G φ = fun _ ↦ 1 / (d : ℂ) := by
  refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, ?_⟩
  · rw [uniformDoublyStochastic_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨div_nonneg zero_le_one (Nat.cast_nonneg d), rfl⟩
  · simp [uniformDoublyStochastic_apply]
  · simp [uniformDoublyStochastic_apply]
  · ext i
    rw [Matrix.mulVec, dotProduct]
    simp only [uniformDoublyStochastic_apply]
    rw [← Finset.mul_sum, sum_majorizationVec_eq_one G hφ, mul_one]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Diagonal vs. off-diagonal expansion of `star x ⬝ᵥ (superpositionGramMatrix c *ᵥ x)` when
all basis vectors `c i` have unit norm. -/
lemma star_dotProduct_gram_mulVec_split {c : Fin d → H} (hc : ∀ i, ‖c i‖ = 1)
    (x : Fin d → ℂ) :
    star x ⬝ᵥ (superpositionGramMatrix c *ᵥ x) =
      ((∑ j : Fin d, ‖x j‖ ^ 2 : ℝ) : ℂ) +
      ∑ j : Fin d, ∑ k : Fin d,
        if j ≠ k then star (x j) * superpositionGramMatrix c j k * x k else 0 := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
    Complex.ofReal_sum, Complex.ofReal_pow, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hjj : ((‖x j‖ : ℂ) ^ 2) =
      starRingEnd ℂ (x j) * (superpositionGramMatrix c j j * x j) := by
    rw [superpositionGramMatrix_diag_eq_one c hc j, one_mul, RCLike.conj_mul]
    norm_cast
  have hjne : (∑ k : Fin d,
      if j ≠ k then starRingEnd ℂ (x j) * superpositionGramMatrix c j k * x k else 0) =
      ∑ k ∈ Finset.univ.erase j,
        starRingEnd ℂ (x j) * (superpositionGramMatrix c j k * x k) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext k; simp [ne_comm]) fun k _ ↦ by ring
  rw [hjj, hjne]

/-- Sum of conjugated Gram matrices `∑ σ, K_σᴴ G K_σ` over the uniform $S_1$ permutation
ensemble. -/
noncomputable def uniformS1GramSum (c : Fin d → H) (ψ φ : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ σ : Equiv.Perm (Fin d),
    (uniformProtocolS1Matrix σ ψ φ)ᴴ * superpositionGramMatrix c *
      uniformProtocolS1Matrix σ ψ φ

/-- Definitional equation for `uniformS1GramSum`. -/
theorem uniformS1GramSum_def (c : Fin d → H) (ψ φ : Fin d → ℂ) :
    uniformS1GramSum c ψ φ = ∑ σ : Equiv.Perm (Fin d),
      (uniformProtocolS1Matrix σ ψ φ)ᴴ * superpositionGramMatrix c *
        uniformProtocolS1Matrix σ ψ φ := rfl

/-- Entrywise evaluation of `uniformS1GramSum`. -/
@[simp, grind =]
theorem uniformS1GramSum_apply (c : Fin d → H) (ψ φ : Fin d → ℂ) (i l : Fin d) :
    uniformS1GramSum c ψ φ i l = ∑ σ : Equiv.Perm (Fin d),
      ((uniformProtocolS1Matrix σ ψ φ)ᴴ * superpositionGramMatrix c *
        uniformProtocolS1Matrix σ ψ φ) i l := by
  rw [uniformS1GramSum_def, Matrix.sum_apply]

private lemma s1_term_apply (σ : Equiv.Perm (Fin d)) (c : Fin d → H) (ψ φ : Fin d → ℂ)
    (i l : Fin d) :
    ((uniformProtocolS1Matrix σ ψ φ)ᴴ * superpositionGramMatrix c *
        uniformProtocolS1Matrix σ ψ φ) i l =
      (((Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) *
        (star (φ (σ i)) * superpositionGramMatrix c (σ i) (σ l) * φ (σ l)) /
        (star (ψ i) * ψ l) := by
  set s : ℂ := ((Real.sqrt (Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ)
  have hss : s * s = (((Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hs_star : star ((Real.sqrt (Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt (Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [Matrix.mul_apply]
  have hinner : ∀ k : Fin d,
      ((uniformProtocolS1Matrix σ ψ φ)ᴴ * superpositionGramMatrix c) i k =
        s * (star (φ (σ i)) / star (ψ i)) * superpositionGramMatrix c (σ i) k := fun k ↦ by
    rw [Matrix.mul_apply]
    have hterm : ∀ j : Fin d, (uniformProtocolS1Matrix σ ψ φ)ᴴ i j * superpositionGramMatrix c j k =
        if σ i = j then s * (star (φ (σ i)) / star (ψ i)) * superpositionGramMatrix c (σ i) k
        else 0 := fun j ↦ by
      rw [Matrix.conjTranspose_apply, uniformProtocolS1Matrix_apply]
      split_ifs with h
      · subst h
        simp only [star_mul, hs_star, star_div₀]
        ring
      · simp
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [hinner, uniformProtocolS1Matrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  have hring : s * (star (φ (σ i)) / star (ψ i)) * superpositionGramMatrix c (σ i) (σ l) *
      (s * (φ (σ l) / ψ l)) =
      (s * s) * (star (φ (σ i)) * superpositionGramMatrix c (σ i) (σ l) * φ (σ l)) /
        (star (ψ i) * ψ l) := by ring
  rw [hring, hss]

private lemma card_perm_apply_eq (i j : Fin d) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ i = j)).card * d = Nat.factorial d := by
  let count : Fin d → ℕ := fun k ↦
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ i = k)).card
  have hconst : ∀ k : Fin d, count k = count j := fun k ↦
    Finset.card_bij (fun σ _ ↦ Equiv.swap k j * σ)
      (fun σ hσ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; simp [hσ])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun τ hτ ↦ ⟨Equiv.swap k j * τ,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; simp [hτ],
        by simp [← mul_assoc]⟩)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
    (t := (Finset.univ : Finset (Fin d))) (f := fun σ ↦ σ i) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  calc
    count j * d = ∑ _k : Fin d, count j := by simp [mul_comm]
    _ = ∑ k : Fin d, count k := Finset.sum_congr rfl fun k _ ↦ (hconst k).symm
    _ = Nat.factorial d := hsum.symm

private lemma two_step_perm (j₁ k₁ j₂ k₂ : Fin d) (h₁ : j₁ ≠ k₁) (h₂ : j₂ ≠ k₂) :
    ∃ π : Equiv.Perm (Fin d), π j₁ = j₂ ∧ π k₁ = k₂ := by
  by_cases hj : j₁ = j₂
  · subst hj
    exact ⟨Equiv.swap k₁ k₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂, Equiv.swap_apply_left k₁ k₂⟩
  · let π₁ := Equiv.swap j₁ j₂
    have hne1 : π₁ k₁ ≠ j₂ := fun h ↦
      h₁ (π₁.injective (h.trans (Equiv.swap_apply_left j₁ j₂).symm)).symm
    refine ⟨Equiv.swap (π₁ k₁) k₂ * π₁, ?_, ?_⟩
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, π₁, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hne1.symm h₂
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]

private lemma card_perm_pair_eq {i l : Fin d} (hil : i ≠ l) {j k : Fin d} (hjk : j ≠ k) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ i = j ∧ σ l = k)).card *
      (d * (d - 1)) = Nat.factorial d := by
  let offPairs : Finset (Fin d × Fin d) := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)
  let count₂ : Fin d × Fin d → ℕ := fun p ↦
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ i = p.1 ∧ σ l = p.2)).card
  have hconst : ∀ p ∈ offPairs, count₂ p = count₂ (j, k) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨π, hπ1, hπ2⟩ := two_step_perm p.1 p.2 j k hp.2 hjk
    refine Finset.card_bij (fun σ _ ↦ π * σ) (fun σ hσ ↦ ?_) (fun σ₁ _ σ₂ _ h ↦ ?_)
      (fun τ hτ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨by simp [hσ.1, hπ1], by simp [hσ.2, hπ2]⟩
    · exact mul_left_cancel h
    · refine ⟨π⁻¹ * τ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        exact ⟨by simp [hτ.1, ← hπ1], by simp [hτ.2, ← hπ2]⟩
      · simp [← mul_assoc]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Equiv.Perm (Fin d)))) (t := offPairs)
    (f := fun σ ↦ (σ i, σ l)) (fun σ _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h ↦ hil (σ.injective h)⟩)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  have hsum_eq : ∑ p ∈ offPairs, count₂ p =
      ∑ p ∈ offPairs, (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (σ i, σ l) = p)).card :=
    Finset.sum_congr rfl fun p _ ↦ congrArg Finset.card (by ext σ; simp [Prod.ext_iff])
  have hcard_off : offPairs.card = d * (d - 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hrow : ∀ a : Fin d, (∑ b : Fin d, if a ≠ b then 1 else 0) = d - 1 := fun a ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt : Finset.univ.filter (fun b : Fin d ↦ a ≠ b) = Finset.univ.erase a := by
        ext b; simp [ne_comm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    simp_rw [hrow]
    simp
  calc
    count₂ (j, k) * (d * (d - 1)) = count₂ (j, k) * offPairs.card := by rw [hcard_off]
    _ = ∑ _p ∈ offPairs, count₂ (j, k) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ p ∈ offPairs, count₂ p := Finset.sum_congr rfl fun p hp ↦ (hconst p hp).symm
    _ = Nat.factorial d := hsum_eq.trans hsum.symm

/-- Diagonal entry of the uniform $S_1$ Gram sum:
`(uniformS1GramSum c ψ φ) i i = (∑ j, ‖φ j‖ ^ 2) / (d * ‖ψ i‖ ^ 2)`. -/
theorem uniformS1GramSum_diag {c : Fin d → H} (hc : ∀ i, ‖c i‖ = 1)
    {ψ : Fin d → ℂ} (hψ : ∀ j, ψ j ≠ 0) (φ : Fin d → ℂ) (i : Fin d) :
    uniformS1GramSum c ψ φ i i =
      ((∑ j : Fin d, ‖φ j‖ ^ 2 : ℝ) : ℂ) / ((d : ℂ) * ((‖ψ i‖ ^ 2 : ℝ) : ℂ)) := by
  rw [uniformS1GramSum_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      ((uniformProtocolS1Matrix σ ψ φ)ᴴ * superpositionGramMatrix c *
          uniformProtocolS1Matrix σ ψ φ) i i =
        (((Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) * ((‖φ (σ i)‖ ^ 2 : ℝ) : ℂ) /
          ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := fun σ ↦ by
    rw [s1_term_apply, superpositionGramMatrix_diag_eq_one c hc (σ i), mul_one,
      star_mul_self_eq_ofReal_norm_sq, star_mul_self_eq_ofReal_norm_sq]
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
  have hfib : (∑ σ : Equiv.Perm (Fin d), ((‖φ (σ i)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ j : Fin d, ((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ i = j)).card : ℂ) *
        ((‖φ j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
      (g := fun σ ↦ σ i) (f := fun σ ↦ ((‖φ (σ i)‖ ^ 2 : ℝ) : ℂ))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hfact_ne : (((Nat.factorial d : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have _ := hψ i
  have hcoeff : ∀ j : Fin d,
      (((Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) *
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ i = j)).card : ℂ) =
        1 / (d : ℂ) := fun j ↦ by
    have hcard : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ i = j)).card : ℂ) *
        (d : ℂ) = ((Nat.factorial d : ℝ) : ℂ) := by exact_mod_cast card_perm_apply_eq i j
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp
    linear_combination hcard
  have hsum_j : (((Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ j : Fin d, ((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ i = j)).card : ℂ) *
        ((‖φ j‖ ^ 2 : ℝ) : ℂ) =
      ((∑ j : Fin d, ‖φ j‖ ^ 2 : ℝ) : ℂ) / (d : ℂ) := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, hcoeff, one_div_mul_eq_div, ← Finset.sum_div, ← Complex.ofReal_sum]
  rw [hsum_j, div_div]

/-- Off-diagonal entry of the uniform $S_1$ Gram sum for `2 ≤ d` and `i ≠ l`. -/
theorem uniformS1GramSum_offDiag (hd : 2 ≤ d) (c : Fin d → H)
    {ψ : Fin d → ℂ} (hψ : ∀ j, ψ j ≠ 0) (φ : Fin d → ℂ) {i l : Fin d} (hil : i ≠ l) :
    uniformS1GramSum c ψ φ i l =
      (∑ j : Fin d, ∑ k : Fin d,
        if j ≠ k then star (φ j) * superpositionGramMatrix c j k * φ k else 0) /
      ((d : ℂ) * ((d - 1 : ℕ) : ℂ) * star (ψ i) * ψ l) := by
  rw [uniformS1GramSum_apply]
  simp_rw [s1_term_apply, ← Finset.sum_div, ← Finset.mul_sum]
  let offPairs : Finset (Fin d × Fin d) := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)
  let g : Fin d × Fin d → ℂ := fun p ↦
    star (φ p.1) * superpositionGramMatrix c p.1 p.2 * φ p.2
  have hfib : (∑ σ : Equiv.Perm (Fin d), g (σ i, σ l)) =
      ∑ p ∈ offPairs,
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (σ i, σ l) = p)).card : ℂ) * g p := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
      (t := offPairs) (g := fun σ ↦ (σ i, σ l))
      (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hil (σ.injective h)⟩)
      (f := fun σ ↦ g (σ i, σ l))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : ((d - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfact_ne : (((Nat.factorial d : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have _ := hψ i
  have hcoeff : ∀ p ∈ offPairs,
      (((Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) *
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (σ i, σ l) = p)).card : ℂ) =
        1 / ((d : ℂ) * ((d - 1 : ℕ) : ℂ)) := fun p hp ↦ by
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hcard_eq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (σ i, σ l) = p)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ i = p.1 ∧ σ l = p.2)).card :=
      congrArg Finset.card (by ext σ; simp [Prod.ext_iff])
    have hcard : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (σ i, σ l) = p)).card : ℂ) *
        ((d : ℂ) * ((d - 1 : ℕ) : ℂ)) = ((Nat.factorial d : ℝ) : ℂ) := by
      rw [hcard_eq]; exact_mod_cast card_perm_pair_eq hil hp_ne
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp
    linear_combination hcard
  have hsum_off : (∑ p ∈ offPairs, g p) =
      ∑ j : Fin d, ∑ k : Fin d,
        if j ≠ k then star (φ j) * superpositionGramMatrix c j k * φ k else 0 := by
    rw [← Fintype.sum_prod_type']
    simp only [offPairs, g, Finset.sum_filter]
  have hnum : (((Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) *
      (∑ σ : Equiv.Perm (Fin d), star (φ (σ i)) * superpositionGramMatrix c (σ i) (σ l) * φ (σ l)) =
      (∑ j : Fin d, ∑ k : Fin d,
        if j ≠ k then star (φ j) * superpositionGramMatrix c j k * φ k else 0) /
      ((d : ℂ) * ((d - 1 : ℕ) : ℂ)) := by
    change (((Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) * (∑ σ : Equiv.Perm (Fin d), g (σ i, σ l)) = _
    rw [hfib, Finset.mul_sum]
    have hterm_eq : ∀ p ∈ offPairs,
        (((Nat.factorial d : ℝ)⁻¹ : ℝ) : ℂ) *
            (((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (σ i, σ l) = p)).card : ℂ) *
              g p) =
          g p / ((d : ℂ) * ((d - 1 : ℕ) : ℂ)) := fun p hp ↦ by
      rw [← mul_assoc, hcoeff p hp, one_div_mul_eq_div]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div, hsum_off]
  rw [hnum, div_div]; congr 1; ring

/-- Entrywise evaluation of the $S_2$ completeness sum `∑ m, F_mᴴ G F_m` for row-supported
matrices `F_m` when all basis vectors `c m` have unit norm. -/
theorem sum_s2_conjTranspose_mul_gram_mul {c : Fin d → H} (hc : ∀ m, ‖c m‖ = 1)
    {F : Fin d → Matrix (Fin d) (Fin d) ℂ} (hF : ∀ m, IsS2RowSupportedMatrix (F m) m)
    (i l : Fin d) :
    (∑ m : Fin d, (F m)ᴴ * superpositionGramMatrix c * F m) i l =
      ∑ m : Fin d, star (F m m i) * F m m l := by
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mul_apply]
  have hinner : ∀ k : Fin d, ((F m)ᴴ * superpositionGramMatrix c) i k =
      star (F m m i) * superpositionGramMatrix c m k := fun k ↦ by
    rw [Matrix.mul_apply]
    have hterm : ∀ j : Fin d, (F m)ᴴ i j * superpositionGramMatrix c j k =
        if m = j then star (F m m i) * superpositionGramMatrix c m k else 0 := fun j ↦ by
      rw [Matrix.conjTranspose_apply]
      split_ifs with hj
      · subst hj; rfl
      · rw [(isS2RowSupportedMatrix_iff _ _).mp (hF m) j i (Ne.symm hj), star_zero, zero_mul]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [hinner]
  have hterm2 : ∀ k : Fin d, star (F m m i) * superpositionGramMatrix c m k * F m k l =
      if m = k then star (F m m i) * F m m l else 0 := fun k ↦ by
    split_ifs with hk
    · subst hk; rw [superpositionGramMatrix_diag_eq_one c hc m, mul_one]
    · rw [(isS2RowSupportedMatrix_iff _ _).mp (hF m) k l (Ne.symm hk), mul_zero]
  simp only [hterm2, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end MajorizationAndSums

end Papers.arxiv_2111_05690
