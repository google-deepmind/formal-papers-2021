module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Sanda Lefteriu, "An
   efficient, memory-saving approach for the Loewner framework", arXiv:2103.07146 (v1),
   https://arxiv.org/abs/2103.07146. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07146.Defs

/-!
# Algebraic Foundations of the Loewner Framework (`arXiv:2103.07146v1`)

Algebraic properties for Section 2 (including Remarks 1–2, lines 209–215)
and Subsection 3.1 (lines 366–508)
of Palitta and Lefteriu (*An efficient, memory-saving approach for the Loewner framework*,
`arXiv:2103.07146v1`, `main.tex`) over standard Lean axioms,
building on `Papers.arxiv_2103_07146.Defs`:

1. **Cauchy, Loewner, and shifted Loewner matrices**: Cauchy determinant/invertibility, tangential
   dot-product formulas, Hadamard factorizations, congruence, and linearity.
2. **Frequency partitions and tangential measurements**: `pairPerm`, `Half&Half` and `Odd&Even`
   conjugate-pair partitions, divided-difference formulas, SISO/block-MIMO specializations, and
   conjugate-pair symmetry.
3. **Sylvester equations and shift identities**: diagonal Sylvester equations (Eq. (20)),
   existence/uniqueness, and pencil shift relations (Eq. (21)).
-/

public section

namespace Papers.arxiv_2103_07146

open scoped Matrix

/-! ### 1. Cauchy Difference, Loewner, and Shifted Loewner Matrices -/

section Matrices

variable {ι ι' κ_q κ_p K : Type*} [Field K]

/-- Transposing `cauchyDiffMatrix mu lam` negates and swaps the node families. -/
@[simp] theorem cauchyDiffMatrix_transpose (mu : ι → K) (lam : ι' → K) :
    (cauchyDiffMatrix mu lam)ᵀ = -cauchyDiffMatrix lam mu := by
  ext k h; simp only [Matrix.transpose_apply, Matrix.neg_apply, cauchyDiffMatrix_apply]
  rw [← neg_sub (lam k) (mu h), inv_neg]

/-- Reindexing `cauchyDiffMatrix mu lam` composes `mu` and `lam` with the index maps. -/
theorem cauchyDiffMatrix_submatrix {α β : Type*} (mu : ι → K) (lam : ι' → K)
    (f : α → ι) (g : β → ι') :
    (cauchyDiffMatrix mu lam).submatrix f g = cauchyDiffMatrix (mu ∘ f) (lam ∘ g) := by
  ext a b; simp only [Matrix.submatrix_apply, cauchyDiffMatrix_apply, Function.comp_apply]

/-- On `Fin N`, `cauchyDiffMatrix` coincides with `Matrix.cauchySubMatrix`. -/
theorem cauchyDiffMatrix_eq_cauchySubMatrix {N : ℕ} (mu lam : Fin N → K) :
    cauchyDiffMatrix mu lam = Matrix.cauchySubMatrix mu lam := by
  ext h k; simp only [cauchyDiffMatrix_apply, Matrix.cauchySubMatrix_apply]

/-- Closed-form Cauchy determinant for `cauchyDiffMatrix mu lam` on `Fin N` under disjointness. -/
theorem det_cauchyDiffMatrix {N : ℕ} {mu lam : Fin N → K} (hdisj : ∀ h k, mu h ≠ lam k) :
    (cauchyDiffMatrix mu lam).det =
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (mu j - mu i) * (lam i - lam j)) /
        (∏ i : Fin N, ∏ j : Fin N, (mu i - lam j)) :=
  cauchyDiffMatrix_eq_cauchySubMatrix mu lam ▸
    Matrix.det_cauchySubMatrix fun i j ↦ sub_ne_zero.mpr (hdisj i j)

/-- Nonvanishing determinant criterion for `cauchyDiffMatrix mu lam` on `Fin N`. -/
theorem det_cauchyDiffMatrix_ne_zero_iff {N : ℕ} {mu lam : Fin N → K}
    (hdisj : ∀ h k, mu h ≠ lam k) :
    (cauchyDiffMatrix mu lam).det ≠ 0 ↔ Function.Injective mu ∧ Function.Injective lam :=
  cauchyDiffMatrix_eq_cauchySubMatrix mu lam ▸
    Matrix.det_cauchySubMatrix_ne_zero_iff fun i j ↦ sub_ne_zero.mpr (hdisj i j)

/-- Invertibility criterion for `cauchyDiffMatrix mu lam` on `Fin N` under node disjointness. -/
theorem isUnit_cauchyDiffMatrix_iff {N : ℕ} {mu lam : Fin N → K}
    (hdisj : ∀ h k, mu h ≠ lam k) :
    IsUnit (cauchyDiffMatrix mu lam) ↔ Function.Injective mu ∧ Function.Injective lam :=
  cauchyDiffMatrix_eq_cauchySubMatrix mu lam ▸
    Matrix.isUnit_cauchySubMatrix_iff fun i j ↦ sub_ne_zero.mpr (hdisj i j)

section TangentialBlocks

variable [Fintype κ_q] [Fintype κ_p] (mu : ι → K) (lam : ι' → K)

section BasicIdentities

variable (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K)

/-- Row-and-column tangential inner-product formula for entries of `loewnerMatrix`. -/
theorem loewnerMatrix_apply_dotProduct (h : ι) (k : ι') :
    loewnerMatrix mu lam V R L W h k =
      (V.row h ⬝ᵥ R.col k - L.row h ⬝ᵥ W.col k) / (mu h - lam k) := by rw [loewnerMatrix_apply]; rfl

/-- Row-and-column tangential inner-product formula for entries of `shiftedLoewnerMatrix`. -/
theorem shiftedLoewnerMatrix_apply_dotProduct (h : ι) (k : ι') :
    shiftedLoewnerMatrix mu lam V R L W h k =
      (mu h * (V.row h ⬝ᵥ R.col k) - lam k * (L.row h ⬝ᵥ W.col k)) / (mu h - lam k) := by
  rw [shiftedLoewnerMatrix_apply]; rfl

/-- Hadamard factorization `loewnerMatrix = cauchyDiffMatrix ⊙ (V * R - L * W)`. -/
theorem loewnerMatrix_eq_cauchy_hadamard :
    loewnerMatrix mu lam V R L W = cauchyDiffMatrix mu lam ⊙ (V * R - L * W) := by
  ext h k; simp [div_eq_inv_mul]

/-- Hadamard factorization
`shiftedLoewnerMatrix = cauchyDiffMatrix ⊙ (diagonal mu * V * R - L * W * diagonal lam)`. -/
theorem shiftedLoewnerMatrix_eq_cauchy_hadamard [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] :
    shiftedLoewnerMatrix mu lam V R L W =
      cauchyDiffMatrix mu lam ⊙ (Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam) := by
  rw [Matrix.mul_assoc (Matrix.diagonal mu) V R]; ext h k
  simp only [shiftedLoewnerMatrix_apply, Matrix.hadamard_apply, cauchyDiffMatrix_apply,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring

end BasicIdentities

/-- `loewnerMatrix` depends on `(V, R, L, W)` solely through `V * R` and `L * W`. -/
theorem loewnerMatrix_congr_mul {κ_q' κ_p' : Type*} [Fintype κ_q'] [Fintype κ_p']
    {V₁ : Matrix ι κ_q K} {R₁ : Matrix κ_q ι' K} {L₁ : Matrix ι κ_p K} {W₁ : Matrix κ_p ι' K}
    {V₂ : Matrix ι κ_q' K} {R₂ : Matrix κ_q' ι' K} {L₂ : Matrix ι κ_p' K} {W₂ : Matrix κ_p' ι' K}
    (hVR : V₁ * R₁ = V₂ * R₂) (hLW : L₁ * W₁ = L₂ * W₂) :
    loewnerMatrix mu lam V₁ R₁ L₁ W₁ = loewnerMatrix mu lam V₂ R₂ L₂ W₂ := by
  rw [loewnerMatrix_eq_cauchy_hadamard, loewnerMatrix_eq_cauchy_hadamard, hVR, hLW]

/-- `shiftedLoewnerMatrix` depends on `(V, R, L, W)` solely through `V * R` and `L * W`. -/
theorem shiftedLoewnerMatrix_congr_mul {κ_q' κ_p' : Type*} [Fintype κ_q'] [Fintype κ_p']
    {V₁ : Matrix ι κ_q K} {R₁ : Matrix κ_q ι' K} {L₁ : Matrix ι κ_p K} {W₁ : Matrix κ_p ι' K}
    {V₂ : Matrix ι κ_q' K} {R₂ : Matrix κ_q' ι' K} {L₂ : Matrix ι κ_p' K} {W₂ : Matrix κ_p' ι' K}
    (hVR : V₁ * R₁ = V₂ * R₂) (hLW : L₁ * W₁ = L₂ * W₂) :
    shiftedLoewnerMatrix mu lam V₁ R₁ L₁ W₁ = shiftedLoewnerMatrix mu lam V₂ R₂ L₂ W₂ := by
  ext h k; simp [congr_fun (congr_fun hVR h) k, congr_fun (congr_fun hLW h) k]

@[simp, grind =] theorem loewnerMatrix_zero_left (R : Matrix κ_q ι' K) (W : Matrix κ_p ι' K) :
    loewnerMatrix mu lam (0 : Matrix ι κ_q K) R (0 : Matrix ι κ_p K) W = 0 := by ext h k; simp

@[simp, grind =] theorem loewnerMatrix_zero_right (V : Matrix ι κ_q K) (L : Matrix ι κ_p K) :
    loewnerMatrix mu lam V (0 : Matrix κ_q ι' K) L (0 : Matrix κ_p ι' K) = 0 := by ext h k; simp

@[simp, grind =] theorem shiftedLoewnerMatrix_zero_left (R : Matrix κ_q ι' K)
    (W : Matrix κ_p ι' K) :
    shiftedLoewnerMatrix mu lam (0 : Matrix ι κ_q K) R (0 : Matrix ι κ_p K) W = 0 := by
  ext h k; simp

@[simp, grind =] theorem shiftedLoewnerMatrix_zero_right (V : Matrix ι κ_q K)
    (L : Matrix ι κ_p K) :
    shiftedLoewnerMatrix mu lam V (0 : Matrix κ_q ι' K) L (0 : Matrix κ_p ι' K) = 0 := by
  ext h k; simp

/-- Additivity of `loewnerMatrix` in `(V, L)` for fixed `(R, W)`. -/
theorem loewnerMatrix_add_left (V₁ V₂ : Matrix ι κ_q K) (R : Matrix κ_q ι' K)
    (L₁ L₂ : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    loewnerMatrix mu lam (V₁ + V₂) R (L₁ + L₂) W =
      loewnerMatrix mu lam V₁ R L₁ W + loewnerMatrix mu lam V₂ R L₂ W := by
  ext h k; simp only [loewnerMatrix_apply, Matrix.add_mul, Matrix.add_apply]; ring

/-- Additivity of `shiftedLoewnerMatrix` in `(V, L)` for fixed `(R, W)`. -/
theorem shiftedLoewnerMatrix_add_left (V₁ V₂ : Matrix ι κ_q K) (R : Matrix κ_q ι' K)
    (L₁ L₂ : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    shiftedLoewnerMatrix mu lam (V₁ + V₂) R (L₁ + L₂) W =
      shiftedLoewnerMatrix mu lam V₁ R L₁ W + shiftedLoewnerMatrix mu lam V₂ R L₂ W := by
  ext h k; simp only [shiftedLoewnerMatrix_apply, Matrix.add_mul, Matrix.add_apply]; ring

section SmulLinearity

variable (c : K) (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K)
  (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K)

/-- Scalar linearity of `loewnerMatrix` in `(V, L)`. -/
theorem loewnerMatrix_smul_left :
    loewnerMatrix mu lam (c • V) R (c • L) W = c • loewnerMatrix mu lam V R L W := by
  ext h k; simp only [loewnerMatrix_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring

/-- Scalar linearity of `loewnerMatrix` in `(R, W)`. -/
theorem loewnerMatrix_smul_right :
    loewnerMatrix mu lam V (c • R) L (c • W) = c • loewnerMatrix mu lam V R L W := by
  ext h k; simp only [loewnerMatrix_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; ring

/-- Scalar linearity of `shiftedLoewnerMatrix` in `(V, L)`. -/
theorem shiftedLoewnerMatrix_smul_left :
    shiftedLoewnerMatrix mu lam (c • V) R (c • L) W = c • shiftedLoewnerMatrix mu lam V R L W := by
  ext h k; simp only [shiftedLoewnerMatrix_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Scalar linearity of `shiftedLoewnerMatrix` in `(R, W)`. -/
theorem shiftedLoewnerMatrix_smul_right :
    shiftedLoewnerMatrix mu lam V (c • R) L (c • W) = c • shiftedLoewnerMatrix mu lam V R L W := by
  ext h k; simp only [shiftedLoewnerMatrix_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  ring

end SmulLinearity

end TangentialBlocks

end Matrices

/-! ### 2. Complex-Conjugate Frequency Partitions and Tangential Measurements -/

section FrequencyPartitions

/-- `pairPerm m` is an involution on `Fin (2 * m)`. -/
theorem pairPerm_involutive (m : ℕ) : Function.Involutive (pairPerm m) := fun i ↦ by
  simpa [pairPerm_symm] using (pairPerm m).left_inv i

@[simp, grind =] theorem pairPerm_apply_pairPerm (m : ℕ) (i : Fin (2 * m)) :
    pairPerm m (pairPerm m i) = i := pairPerm_involutive m i

/-- `pairPerm m` has no fixed points on `Fin (2 * m)`. -/
theorem pairPerm_ne_self (m : ℕ) (i : Fin (2 * m)) : pairPerm m i ≠ i := fun h ↦ by
  have hval := congr_arg Fin.val h; rw [pairPerm_def] at hval; dsimp at hval
  split_ifs at hval <;> omega

/-- On even indices `2 * r` (`r < m`), `pairPerm m` advances to `2 * r + 1`. -/
theorem pairPerm_two_mul {m r : ℕ} (hr : r < m) :
    pairPerm m ⟨2 * r, by omega⟩ = ⟨2 * r + 1, by omega⟩ := by
  ext; rw [pairPerm_def]; dsimp; split_ifs <;> omega

/-- On odd indices `2 * r + 1` (`r < m`), `pairPerm m` steps back to `2 * r`. -/
theorem pairPerm_two_mul_add_one {m r : ℕ} (hr : r < m) :
    pairPerm m ⟨2 * r + 1, by omega⟩ = ⟨2 * r, by omega⟩ := by
  ext; rw [pairPerm_def]; dsimp; split_ifs <;> omega

section Partitions

variable {m : ℕ}

private noncomputable def conjPairFreq (idx : Fin m → Fin (2 * m)) (ω : Fin (2 * m) → ℝ)
    (i : Fin (2 * m)) : ℂ :=
  (if i.1 % 2 = 0 then Complex.I else -Complex.I) * ω (idx ⟨i.1 / 2, by omega⟩)

private lemma conjPairFreq_two_mul {r : ℕ} (hr : r < m) (idx : Fin m → Fin (2 * m))
    (ω : Fin (2 * m) → ℝ) :
    conjPairFreq idx ω ⟨2 * r, by omega⟩ = Complex.I * ω (idx ⟨r, hr⟩) := by
  have hdiv : (⟨(2 * r) / 2, by omega⟩ : Fin m) = ⟨r, hr⟩ := by ext; dsimp; omega
  dsimp [conjPairFreq]; rw [hdiv]; split_ifs <;> first | rfl | omega

private lemma conjPairFreq_two_mul_add_one {r : ℕ} (hr : r < m) (idx : Fin m → Fin (2 * m))
    (ω : Fin (2 * m) → ℝ) :
    conjPairFreq idx ω ⟨2 * r + 1, by omega⟩ = -Complex.I * ω (idx ⟨r, hr⟩) := by
  have hdiv : (⟨(2 * r + 1) / 2, by omega⟩ : Fin m) = ⟨r, hr⟩ := by ext; dsimp; omega
  dsimp [conjPairFreq]; rw [hdiv]; split_ifs <;> first | rfl | omega

private lemma re_conjPairFreq (idx : Fin m → Fin (2 * m)) (ω : Fin (2 * m) → ℝ)
    (i : Fin (2 * m)) : (conjPairFreq idx ω i).re = 0 := by
  dsimp [conjPairFreq]; split_ifs <;> simp
private lemma norm_conjPairFreq (idx : Fin m → Fin (2 * m)) {ω : Fin (2 * m) → ℝ}
    (hpos : ∀ j, 0 < ω j) (i : Fin (2 * m)) :
    ‖conjPairFreq idx ω i‖ = ω (idx ⟨i.1 / 2, by omega⟩) := by
  dsimp [conjPairFreq]; split_ifs <;> simp [abs_of_nonneg (hpos _).le]
private lemma star_conjPairFreq_pairPerm (idx : Fin m → Fin (2 * m)) (ω : Fin (2 * m) → ℝ)
    (i : Fin (2 * m)) : star (conjPairFreq idx ω (pairPerm m i)) = conjPairFreq idx ω i := by
  have hdiv : (⟨(pairPerm m i).1 / 2, by omega⟩ : Fin m) = ⟨i.1 / 2, by omega⟩ := by
    ext; dsimp; rw [pairPerm_def]; dsimp; split_ifs <;> omega
  dsimp [conjPairFreq]; rw [hdiv]
  by_cases heven : i.1 % 2 = 0
  · have hodd : (pairPerm m i).1 % 2 ≠ 0 := by rw [pairPerm_def]; dsimp; split_ifs; omega
    simp [heven, hodd]
  · have heven' : (pairPerm m i).1 % 2 = 0 := by rw [pairPerm_def]; dsimp; split_ifs; omega
    simp [heven, heven']
private lemma injective_conjPairFreq {idx : Fin m → Fin (2 * m)} {ω : Fin (2 * m) → ℝ}
    (hidx : Function.Injective idx) (hpos : ∀ j, 0 < ω j) (hinj : Function.Injective ω) :
    Function.Injective (conjPairFreq idx ω) := fun i j hij ↦ by
  have hn := congr_arg norm hij; rw [norm_conjPairFreq idx hpos, norm_conjPairFreq idx hpos] at hn
  have hidx_eq : idx ⟨i.1 / 2, by omega⟩ = idx ⟨j.1 / 2, by omega⟩ := hinj hn
  have hq : i.1 / 2 = j.1 / 2 := congr_arg Fin.val (hidx hidx_eq)
  have hne : (ω (idx ⟨j.1 / 2, by omega⟩) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos _).ne'
  dsimp [conjPairFreq] at hij; rw [hidx_eq] at hij
  have him := congr_arg Complex.im (mul_right_cancel₀ hne hij)
  by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
  · ext; omega
  · simp only [hi, hj, ↓reduceIte, Complex.I_im, Complex.neg_im] at him; norm_num at him
  · simp only [hi, hj, ↓reduceIte, Complex.I_im, Complex.neg_im] at him; norm_num at him
  · ext; omega

private lemma conjPairFreq_ne_conjPairFreq {idx₁ idx₂ : Fin m → Fin (2 * m)} {ω : Fin (2 * m) → ℝ}
    (hdisj_idx : ∀ r s, idx₁ r ≠ idx₂ s) (hpos : ∀ j, 0 < ω j) (hinj : Function.Injective ω)
    (h k : Fin (2 * m)) : conjPairFreq idx₁ ω h ≠ conjPairFreq idx₂ ω k := fun heq ↦ by
  have hn := congr_arg norm heq; rw [norm_conjPairFreq idx₁ hpos, norm_conjPairFreq idx₂ hpos] at hn
  exact hdisj_idx _ _ (hinj hn)

private lemma halfHalfRightFreq_eq_conjPairFreq (ω : Fin (2 * m) → ℝ) :
    halfHalfRightFreq ω = conjPairFreq (fun s ↦ ⟨s.1, by omega⟩) ω :=
  funext (halfHalfRightFreq_def ω)
private lemma halfHalfLeftFreq_eq_conjPairFreq (ω : Fin (2 * m) → ℝ) :
    halfHalfLeftFreq ω = conjPairFreq (fun s ↦ ⟨m + s.1, by omega⟩) ω :=
  funext (halfHalfLeftFreq_def ω)
private lemma oddEvenRightFreq_eq_conjPairFreq (ω : Fin (2 * m) → ℝ) :
    oddEvenRightFreq ω = conjPairFreq (fun s ↦ ⟨2 * s.1, by omega⟩) ω :=
  funext (oddEvenRightFreq_def ω)
private lemma oddEvenLeftFreq_eq_conjPairFreq (ω : Fin (2 * m) → ℝ) :
    oddEvenLeftFreq ω = conjPairFreq (fun s ↦ ⟨2 * s.1 + 1, by omega⟩) ω :=
  funext (oddEvenLeftFreq_def ω)

/-- Evaluation of `halfHalfRightFreq` at even index `2 * r` (`r < m`). -/
theorem halfHalfRightFreq_two_mul {r : ℕ} (hr : r < m) (ω : Fin (2 * m) → ℝ) :
    halfHalfRightFreq ω ⟨2 * r, by omega⟩ = Complex.I * ω ⟨r, by omega⟩ :=
  halfHalfRightFreq_eq_conjPairFreq ω ▸ conjPairFreq_two_mul hr _ ω
/-- Evaluation of `halfHalfRightFreq` at odd index `2 * r + 1` (`r < m`). -/
theorem halfHalfRightFreq_two_mul_add_one {r : ℕ} (hr : r < m) (ω : Fin (2 * m) → ℝ) :
    halfHalfRightFreq ω ⟨2 * r + 1, by omega⟩ = -Complex.I * ω ⟨r, by omega⟩ :=
  halfHalfRightFreq_eq_conjPairFreq ω ▸ conjPairFreq_two_mul_add_one hr _ ω
@[simp, grind =] theorem re_halfHalfRightFreq (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) :
    (halfHalfRightFreq ω k).re = 0 := halfHalfRightFreq_eq_conjPairFreq ω ▸ re_conjPairFreq _ ω k
/-- Conjugate-pair symmetry of `halfHalfRightFreq` under `pairPerm m`. -/
@[simp] theorem star_halfHalfRightFreq_pairPerm (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) :
    star (halfHalfRightFreq ω (pairPerm m k)) = halfHalfRightFreq ω k :=
  halfHalfRightFreq_eq_conjPairFreq ω ▸ star_conjPairFreq_pairPerm _ ω k
/-- If `ω` is strictly positive and injective, `halfHalfRightFreq ω` is injective. -/
theorem injective_halfHalfRightFreq {ω : Fin (2 * m) → ℝ}
    (hpos : ∀ i, 0 < ω i) (hinj : Function.Injective ω) :
    Function.Injective (halfHalfRightFreq ω) :=
  halfHalfRightFreq_eq_conjPairFreq ω ▸
    injective_conjPairFreq (fun _ _ h ↦ Fin.ext (congr_arg (Fin.val (n := 2 * m)) h)) hpos hinj

/-- Evaluation of `halfHalfLeftFreq` at even index `2 * r` (`r < m`). -/
theorem halfHalfLeftFreq_two_mul {r : ℕ} (hr : r < m) (ω : Fin (2 * m) → ℝ) :
    halfHalfLeftFreq ω ⟨2 * r, by omega⟩ = Complex.I * ω ⟨m + r, by omega⟩ :=
  halfHalfLeftFreq_eq_conjPairFreq ω ▸ conjPairFreq_two_mul hr _ ω
/-- Evaluation of `halfHalfLeftFreq` at odd index `2 * r + 1` (`r < m`). -/
theorem halfHalfLeftFreq_two_mul_add_one {r : ℕ} (hr : r < m) (ω : Fin (2 * m) → ℝ) :
    halfHalfLeftFreq ω ⟨2 * r + 1, by omega⟩ = -Complex.I * ω ⟨m + r, by omega⟩ :=
  halfHalfLeftFreq_eq_conjPairFreq ω ▸ conjPairFreq_two_mul_add_one hr _ ω
@[simp, grind =] theorem re_halfHalfLeftFreq (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) :
    (halfHalfLeftFreq ω h).re = 0 := halfHalfLeftFreq_eq_conjPairFreq ω ▸ re_conjPairFreq _ ω h
/-- Conjugate-pair symmetry of `halfHalfLeftFreq` under `pairPerm m`. -/
@[simp] theorem star_halfHalfLeftFreq_pairPerm (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) :
    star (halfHalfLeftFreq ω (pairPerm m h)) = halfHalfLeftFreq ω h :=
  halfHalfLeftFreq_eq_conjPairFreq ω ▸ star_conjPairFreq_pairPerm _ ω h
/-- If `ω` is strictly positive and injective, `halfHalfLeftFreq ω` is injective. -/
theorem injective_halfHalfLeftFreq {ω : Fin (2 * m) → ℝ}
    (hpos : ∀ i, 0 < ω i) (hinj : Function.Injective ω) :
    Function.Injective (halfHalfLeftFreq ω) :=
  halfHalfLeftFreq_eq_conjPairFreq ω ▸ injective_conjPairFreq
    (fun r s h ↦ Fin.ext (by have h' : m + r.1 = m + s.1 := congr_arg Fin.val h; omega)) hpos hinj
/-- Mutual disjointness of `halfHalfLeftFreq ω` and `halfHalfRightFreq ω`. -/
theorem halfHalfLeftFreq_ne_halfHalfRightFreq {ω : Fin (2 * m) → ℝ}
    (hpos : ∀ i, 0 < ω i) (hinj : Function.Injective ω) (h k : Fin (2 * m)) :
    halfHalfLeftFreq ω h ≠ halfHalfRightFreq ω k := by
  rw [halfHalfLeftFreq_eq_conjPairFreq, halfHalfRightFreq_eq_conjPairFreq]
  exact conjPairFreq_ne_conjPairFreq
    (fun r s heq ↦ by have h' : m + r.1 = s.1 := congr_arg Fin.val heq; omega) hpos hinj h k

/-- Evaluation of `oddEvenRightFreq` at even index `2 * r` (`r < m`). -/
theorem oddEvenRightFreq_two_mul {r : ℕ} (hr : r < m) (ω : Fin (2 * m) → ℝ) :
    oddEvenRightFreq ω ⟨2 * r, by omega⟩ = Complex.I * ω ⟨2 * r, by omega⟩ :=
  oddEvenRightFreq_eq_conjPairFreq ω ▸ conjPairFreq_two_mul hr _ ω
/-- Evaluation of `oddEvenRightFreq` at odd index `2 * r + 1` (`r < m`). -/
theorem oddEvenRightFreq_two_mul_add_one {r : ℕ} (hr : r < m) (ω : Fin (2 * m) → ℝ) :
    oddEvenRightFreq ω ⟨2 * r + 1, by omega⟩ = -Complex.I * ω ⟨2 * r, by omega⟩ :=
  oddEvenRightFreq_eq_conjPairFreq ω ▸ conjPairFreq_two_mul_add_one hr _ ω
@[simp, grind =] theorem re_oddEvenRightFreq (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) :
    (oddEvenRightFreq ω k).re = 0 := oddEvenRightFreq_eq_conjPairFreq ω ▸ re_conjPairFreq _ ω k
/-- Conjugate-pair symmetry of `oddEvenRightFreq` under `pairPerm m`. -/
@[simp] theorem star_oddEvenRightFreq_pairPerm (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) :
    star (oddEvenRightFreq ω (pairPerm m k)) = oddEvenRightFreq ω k :=
  oddEvenRightFreq_eq_conjPairFreq ω ▸ star_conjPairFreq_pairPerm _ ω k
/-- If `ω` is strictly positive and injective, `oddEvenRightFreq ω` is injective. -/
theorem injective_oddEvenRightFreq {ω : Fin (2 * m) → ℝ}
    (hpos : ∀ i, 0 < ω i) (hinj : Function.Injective ω) :
    Function.Injective (oddEvenRightFreq ω) :=
  oddEvenRightFreq_eq_conjPairFreq ω ▸ injective_conjPairFreq
    (fun r s h ↦ Fin.ext (by have h' : 2 * r.1 = 2 * s.1 := congr_arg Fin.val h; omega)) hpos hinj

/-- Evaluation of `oddEvenLeftFreq` at even index `2 * r` (`r < m`). -/
theorem oddEvenLeftFreq_two_mul {r : ℕ} (hr : r < m) (ω : Fin (2 * m) → ℝ) :
    oddEvenLeftFreq ω ⟨2 * r, by omega⟩ = Complex.I * ω ⟨2 * r + 1, by omega⟩ :=
  oddEvenLeftFreq_eq_conjPairFreq ω ▸ conjPairFreq_two_mul hr _ ω
/-- Evaluation of `oddEvenLeftFreq` at odd index `2 * r + 1` (`r < m`). -/
theorem oddEvenLeftFreq_two_mul_add_one {r : ℕ} (hr : r < m) (ω : Fin (2 * m) → ℝ) :
    oddEvenLeftFreq ω ⟨2 * r + 1, by omega⟩ = -Complex.I * ω ⟨2 * r + 1, by omega⟩ :=
  oddEvenLeftFreq_eq_conjPairFreq ω ▸ conjPairFreq_two_mul_add_one hr _ ω
@[simp, grind =] theorem re_oddEvenLeftFreq (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) :
    (oddEvenLeftFreq ω h).re = 0 := oddEvenLeftFreq_eq_conjPairFreq ω ▸ re_conjPairFreq _ ω h
/-- Conjugate-pair symmetry of `oddEvenLeftFreq` under `pairPerm m`. -/
@[simp] theorem star_oddEvenLeftFreq_pairPerm (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) :
    star (oddEvenLeftFreq ω (pairPerm m h)) = oddEvenLeftFreq ω h :=
  oddEvenLeftFreq_eq_conjPairFreq ω ▸ star_conjPairFreq_pairPerm _ ω h
/-- If `ω` is strictly positive and injective, `oddEvenLeftFreq ω` is injective. -/
theorem injective_oddEvenLeftFreq {ω : Fin (2 * m) → ℝ}
    (hpos : ∀ i, 0 < ω i) (hinj : Function.Injective ω) :
    Function.Injective (oddEvenLeftFreq ω) :=
  oddEvenLeftFreq_eq_conjPairFreq ω ▸ injective_conjPairFreq
    (fun r s h ↦ Fin.ext (by have h' : 2 * r.1 + 1 = 2 * s.1 + 1 := congr_arg Fin.val h; omega))
    hpos hinj
/-- Mutual disjointness of `oddEvenLeftFreq ω` and `oddEvenRightFreq ω`. -/
theorem oddEvenLeftFreq_ne_oddEvenRightFreq {ω : Fin (2 * m) → ℝ}
    (hpos : ∀ i, 0 < ω i) (hinj : Function.Injective ω) (h k : Fin (2 * m)) :
    oddEvenLeftFreq ω h ≠ oddEvenRightFreq ω k := by
  rw [oddEvenLeftFreq_eq_conjPairFreq, oddEvenRightFreq_eq_conjPairFreq]
  exact conjPairFreq_ne_conjPairFreq
    (fun r s heq ↦ by have h' : 2 * r.1 + 1 = 2 * s.1 := congr_arg Fin.val heq; omega)
    hpos hinj h k

end Partitions

end FrequencyPartitions

section TangentialMeasurements

/-- Divided-difference entry formula for the Loewner matrix built from tangential samples of `H`. -/
theorem loewnerMatrix_tangentialVal_apply {ι ι' κ_p κ_q : Type*} [Fintype κ_p] [Fintype κ_q]
    (H : ℂ → Matrix κ_p κ_q ℂ) (mu : ι → ℂ) (lam : ι' → ℂ)
    (R : Matrix κ_q ι' ℂ) (L : Matrix ι κ_p ℂ) (h : ι) (k : ι') :
    loewnerMatrix mu lam (leftTangentialVal H mu L) R L (rightTangentialVal H lam R) h k =
      (L.row h ⬝ᵥ ((H (mu h) - H (lam k)) *ᵥ R.col k)) / (mu h - lam k) := by
  rw [loewnerMatrix_apply_dotProduct, row_leftTangentialVal, col_rightTangentialVal,
    ← Matrix.dotProduct_mulVec, ← dotProduct_sub, ← Matrix.sub_mulVec]

/-- Divided-difference entry formula for the shifted Loewner matrix from tangential samples. -/
theorem shiftedLoewnerMatrix_tangentialVal_apply {ι ι' κ_p κ_q : Type*} [Fintype κ_p] [Fintype κ_q]
    (H : ℂ → Matrix κ_p κ_q ℂ) (mu : ι → ℂ) (lam : ι' → ℂ)
    (R : Matrix κ_q ι' ℂ) (L : Matrix ι κ_p ℂ) (h : ι) (k : ι') :
    shiftedLoewnerMatrix mu lam (leftTangentialVal H mu L) R L (rightTangentialVal H lam R) h k =
      (L.row h ⬝ᵥ ((mu h • H (mu h) - lam k • H (lam k)) *ᵥ R.col k)) / (mu h - lam k) := by
  rw [shiftedLoewnerMatrix_apply_dotProduct, row_leftTangentialVal, col_rightTangentialVal,
    ← Matrix.dotProduct_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- SISO specialization of `loewnerMatrix` with unit tangential directions `R = 1` and `L = 1`. -/
theorem loewnerMatrix_siso_apply {ι ι' : Type*}
    (H : ℂ → Matrix (Fin 1) (Fin 1) ℂ) (mu : ι → ℂ) (lam : ι' → ℂ) (h : ι) (k : ι') :
    loewnerMatrix mu lam (leftTangentialVal H mu (Matrix.of fun _ _ ↦ 1))
        (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
        (rightTangentialVal H lam (Matrix.of fun _ _ ↦ 1)) h k =
      (H (mu h) 0 0 - H (lam k) 0 0) / (mu h - lam k) := by
  rw [loewnerMatrix_tangentialVal_apply]; simp [dotProduct, Matrix.mulVec, Matrix.row, Matrix.col]

/-- SISO specialization of `shiftedLoewnerMatrix` with unit tangential directions. -/
theorem shiftedLoewnerMatrix_siso_apply {ι ι' : Type*}
    (H : ℂ → Matrix (Fin 1) (Fin 1) ℂ) (mu : ι → ℂ) (lam : ι' → ℂ) (h : ι) (k : ι') :
    shiftedLoewnerMatrix mu lam (leftTangentialVal H mu (Matrix.of fun _ _ ↦ 1))
        (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
        (rightTangentialVal H lam (Matrix.of fun _ _ ↦ 1)) h k =
      (mu h * H (mu h) 0 0 - lam k * H (lam k) 0 0) / (mu h - lam k) := by
  rw [shiftedLoewnerMatrix_tangentialVal_apply]
  simp [dotProduct, Matrix.mulVec, Matrix.row, Matrix.col]

/-- Block-MIMO Loewner entry formula with repeated frequencies and identity directions. -/
theorem loewnerMatrix_block_apply {ι ι' κ_p κ_q : Type*}
    [Fintype κ_p] [DecidableEq κ_p] [Fintype κ_q] [DecidableEq κ_q]
    (H : ℂ → Matrix κ_p κ_q ℂ) (mu : ι → ℂ) (lam : ι' → ℂ) (h : ι) (i : κ_p) (k : ι') (j : κ_q) :
    loewnerMatrix (mu ∘ Prod.fst) (lam ∘ Prod.fst)
        (leftTangentialVal H (mu ∘ Prod.fst) (Matrix.of fun p r ↦ (1 : Matrix κ_p κ_p ℂ) p.2 r))
        (Matrix.of fun c q ↦ (1 : Matrix κ_q κ_q ℂ) c q.2)
        (Matrix.of fun p r ↦ (1 : Matrix κ_p κ_p ℂ) p.2 r)
        (rightTangentialVal H (lam ∘ Prod.fst) (Matrix.of fun c q ↦ (1 : Matrix κ_q κ_q ℂ) c q.2))
        (h, i) (k, j) =
      (H (mu h) i j - H (lam k) i j) / (mu h - lam k) := by
  rw [loewnerMatrix_tangentialVal_apply]
  simp [dotProduct, Matrix.mulVec, Matrix.row, Matrix.col, Matrix.one_apply]

/-- Block-MIMO shifted Loewner entry formula with repeated frequencies and identity directions. -/
theorem shiftedLoewnerMatrix_block_apply {ι ι' κ_p κ_q : Type*}
    [Fintype κ_p] [DecidableEq κ_p] [Fintype κ_q] [DecidableEq κ_q]
    (H : ℂ → Matrix κ_p κ_q ℂ) (mu : ι → ℂ) (lam : ι' → ℂ) (h : ι) (i : κ_p) (k : ι') (j : κ_q) :
    shiftedLoewnerMatrix (mu ∘ Prod.fst) (lam ∘ Prod.fst)
        (leftTangentialVal H (mu ∘ Prod.fst) (Matrix.of fun p r ↦ (1 : Matrix κ_p κ_p ℂ) p.2 r))
        (Matrix.of fun c q ↦ (1 : Matrix κ_q κ_q ℂ) c q.2)
        (Matrix.of fun p r ↦ (1 : Matrix κ_p κ_p ℂ) p.2 r)
        (rightTangentialVal H (lam ∘ Prod.fst) (Matrix.of fun c q ↦ (1 : Matrix κ_q κ_q ℂ) c q.2))
        (h, i) (k, j) =
      (mu h * H (mu h) i j - lam k * H (lam k) i j) / (mu h - lam k) := by
  rw [shiftedLoewnerMatrix_tangentialVal_apply]
  simp [dotProduct, Matrix.mulVec, Matrix.row, Matrix.col, Matrix.one_apply]

section ConjugateSymmetry

variable {m : ℕ} {κ_p κ_q : Type*} {H : ℂ → Matrix κ_p κ_q ℂ}

/-- Conjugate-pair symmetry of columns of `rightTangentialVal H lam R` under `pairPerm m`. -/
theorem star_col_rightTangentialVal_pairPerm [Fintype κ_q] {lam : Fin (2 * m) → ℂ}
    {R : Matrix κ_q (Fin (2 * m)) ℂ} (hH : ∀ s, H (star s) = (H s).map star) {k : Fin (2 * m)}
    (hlam : star (lam (pairPerm m k)) = lam k) (hR : star (R.col (pairPerm m k)) = R.col k) :
    star ((rightTangentialVal H lam R).col (pairPerm m k)) =
      (rightTangentialVal H lam R).col k := by
  have hlam' : lam (pairPerm m k) = star (lam k) := by simpa using congr_arg star hlam
  have hR' : R.col (pairPerm m k) = star (R.col k) := by simpa using congr_arg star hR
  rw [col_rightTangentialVal, col_rightTangentialVal, hlam', hH (lam k), hR']
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Entrywise conjugate-pair symmetry of `rightTangentialVal H lam R` under `pairPerm m`. -/
theorem star_rightTangentialVal_pairPerm [Fintype κ_q] {lam : Fin (2 * m) → ℂ}
    {R : Matrix κ_q (Fin (2 * m)) ℂ} (hH : ∀ s, H (star s) = (H s).map star) {k : Fin (2 * m)}
    (hlam : star (lam (pairPerm m k)) = lam k) (hR : star (R.col (pairPerm m k)) = R.col k)
    (i : κ_p) :
    star (rightTangentialVal H lam R i (pairPerm m k)) = rightTangentialVal H lam R i k :=
  congr_fun (star_col_rightTangentialVal_pairPerm hH hlam hR) i

/-- Conjugate-pair symmetry of rows of `leftTangentialVal H mu L` under `pairPerm m`. -/
theorem star_row_leftTangentialVal_pairPerm [Fintype κ_p] {mu : Fin (2 * m) → ℂ}
    {L : Matrix (Fin (2 * m)) κ_p ℂ} (hH : ∀ s, H (star s) = (H s).map star) {h : Fin (2 * m)}
    (hmu : star (mu (pairPerm m h)) = mu h) (hL : star (L.row (pairPerm m h)) = L.row h) :
    star ((leftTangentialVal H mu L).row (pairPerm m h)) = (leftTangentialVal H mu L).row h := by
  have hmu' : mu (pairPerm m h) = star (mu h) := by simpa using congr_arg star hmu
  have hL' : L.row (pairPerm m h) = star (L.row h) := by simpa using congr_arg star hL
  rw [row_leftTangentialVal, row_leftTangentialVal, hmu', hH (mu h), hL']
  ext j; simp [Matrix.vecMul, dotProduct]

/-- Entrywise conjugate-pair symmetry of `leftTangentialVal H mu L` under `pairPerm m`. -/
theorem star_leftTangentialVal_pairPerm [Fintype κ_p] {mu : Fin (2 * m) → ℂ}
    {L : Matrix (Fin (2 * m)) κ_p ℂ} (hH : ∀ s, H (star s) = (H s).map star) {h : Fin (2 * m)}
    (hmu : star (mu (pairPerm m h)) = mu h) (hL : star (L.row (pairPerm m h)) = L.row h)
    (j : κ_q) :
    star (leftTangentialVal H mu L (pairPerm m h) j) = leftTangentialVal H mu L h j :=
  congr_fun (star_row_leftTangentialVal_pairPerm hH hmu hL) j

end ConjugateSymmetry

end TangentialMeasurements

/-! ### 3. Sylvester Equations, Uniqueness, and Shift Identities -/

section SylvesterEquations

variable {ι ι' κ_q κ_p K : Type*} [Field K] [Fintype κ_q] [Fintype κ_p] {mu : ι → K} {lam : ι' → K}

section ShiftRelations

variable (hdisj : ∀ h k, mu h ≠ lam k) (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K)
  (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K)
include hdisj

/-- First shift relation: `shiftedLoewnerMatrix - loewnerMatrix * diagonal lam = V * R`. -/
theorem shiftedLoewnerMatrix_sub_mul_diagonal [Fintype ι'] [DecidableEq ι'] :
    shiftedLoewnerMatrix mu lam V R L W -
        loewnerMatrix mu lam V R L W * Matrix.diagonal lam = V * R := by
  ext h k
  simp only [Matrix.sub_apply, shiftedLoewnerMatrix_apply, Matrix.mul_diagonal, loewnerMatrix_apply]
  have hne : mu h - lam k ≠ 0 := sub_ne_zero.mpr (hdisj h k); field_simp; ring

/-- Second shift relation: `shiftedLoewnerMatrix - diagonal mu * loewnerMatrix = L * W`. -/
theorem shiftedLoewnerMatrix_sub_diagonal_mul [Fintype ι] [DecidableEq ι] :
    shiftedLoewnerMatrix mu lam V R L W -
        Matrix.diagonal mu * loewnerMatrix mu lam V R L W = L * W := by
  ext h k
  simp only [Matrix.sub_apply, shiftedLoewnerMatrix_apply, Matrix.diagonal_mul, loewnerMatrix_apply]
  have hne : mu h - lam k ≠ 0 := sub_ne_zero.mpr (hdisj h k); field_simp; ring

/-- Right pencil shift identity `𝕊 - x • 𝕃 = 𝕃 * (diagonal lam - x • 1) + V * R`. -/
theorem shiftedLoewnerMatrix_sub_smul_loewnerMatrix [Fintype ι'] [DecidableEq ι'] (x : K) :
    shiftedLoewnerMatrix mu lam V R L W - x • loewnerMatrix mu lam V R L W =
      loewnerMatrix mu lam V R L W * (Matrix.diagonal lam - x • 1) + V * R := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    ← shiftedLoewnerMatrix_sub_mul_diagonal hdisj V R L W]; abel

/-- Left pencil shift identity `𝕊 - x • 𝕃 = (diagonal mu - x • 1) * 𝕃 + L * W`. -/
theorem shiftedLoewnerMatrix_sub_smul_loewnerMatrix_left [Fintype ι] [DecidableEq ι] (x : K) :
    shiftedLoewnerMatrix mu lam V R L W - x • loewnerMatrix mu lam V R L W =
      (Matrix.diagonal mu - x • 1) * loewnerMatrix mu lam V R L W + L * W := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    ← shiftedLoewnerMatrix_sub_diagonal_mul hdisj V R L W]; abel

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- **Diagonal Sylvester equation for the Loewner matrix** under `∀ h k, mu h ≠ lam k`. -/
theorem sylvester_loewnerMatrix :
    Matrix.diagonal mu * loewnerMatrix mu lam V R L W -
        loewnerMatrix mu lam V R L W * Matrix.diagonal lam = V * R - L * W := by
  rw [← shiftedLoewnerMatrix_sub_mul_diagonal hdisj V R L W,
    ← shiftedLoewnerMatrix_sub_diagonal_mul hdisj V R L W]; abel

/-- Operator form of the Loewner Sylvester equation via `Matrix.sylvesterMap`. -/
theorem sylvesterMap_loewnerMatrix :
    Matrix.sylvesterMap (Matrix.diagonal mu) (Matrix.diagonal lam)
        (loewnerMatrix mu lam V R L W) = V * R - L * W := by
  rw [Matrix.sylvesterMap_apply]; exact sylvester_loewnerMatrix hdisj V R L W

/-- **Diagonal Sylvester equation for the shifted Loewner matrix** under `∀ h k, mu h ≠ lam k`. -/
theorem sylvester_shiftedLoewnerMatrix :
    Matrix.diagonal mu * shiftedLoewnerMatrix mu lam V R L W -
        shiftedLoewnerMatrix mu lam V R L W * Matrix.diagonal lam =
      Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam := by
  rw [Matrix.mul_assoc (Matrix.diagonal mu) V R]; ext h k
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, shiftedLoewnerMatrix_apply]
  have hne : mu h - lam k ≠ 0 := sub_ne_zero.mpr (hdisj h k); field_simp

/-- Operator form of the shifted Loewner Sylvester equation via `Matrix.sylvesterMap`. -/
theorem sylvesterMap_shiftedLoewnerMatrix :
    Matrix.sylvesterMap (Matrix.diagonal mu) (Matrix.diagonal lam)
        (shiftedLoewnerMatrix mu lam V R L W) =
      Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam := by
  rw [Matrix.sylvesterMap_apply]; exact sylvester_shiftedLoewnerMatrix hdisj V R L W

end ShiftRelations

section BothFinite

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (hdisj : ∀ h k, mu h ≠ lam k)
include hdisj

section Uniqueness

variable {V : Matrix ι κ_q K} {R : Matrix κ_q ι' K} {L : Matrix ι κ_p K} {W : Matrix κ_p ι' K}

/-- **Uniqueness for the Loewner Sylvester equation** under `∀ h k, mu h ≠ lam k`. -/
theorem eq_loewnerMatrix_of_sylvester {X : Matrix ι ι' K}
    (hX : Matrix.diagonal mu * X - X * Matrix.diagonal lam = V * R - L * W) :
    X = loewnerMatrix mu lam V R L W := by
  ext h k; have hhk := congr_fun (congr_fun hX h) k
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hhk
  rw [loewnerMatrix_apply, eq_div_iff (sub_ne_zero.mpr (hdisj h k)), mul_comm]
  linear_combination hhk

/-- **Uniqueness for the shifted Loewner Sylvester equation** under `∀ h k, mu h ≠ lam k`. -/
theorem eq_shiftedLoewnerMatrix_of_sylvester {X : Matrix ι ι' K}
    (hX : Matrix.diagonal mu * X - X * Matrix.diagonal lam =
      Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam) :
    X = shiftedLoewnerMatrix mu lam V R L W := by
  rw [Matrix.mul_assoc (Matrix.diagonal mu) V R] at hX; ext h k
  have hhk := congr_fun (congr_fun hX h) k
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hhk
  rw [shiftedLoewnerMatrix_apply, eq_div_iff (sub_ne_zero.mpr (hdisj h k)), mul_comm]
  linear_combination hhk

/-- Shift identity `S_mat - x • L_mat = L_mat * (diagonal lam - x • 1) + V * R` for any matrices
`L_mat` and `S_mat` solving the Loewner Sylvester equations under `∀ h k, mu h ≠ lam k`. -/
theorem sub_smul_eq_of_sylvester {L_mat S_mat : Matrix ι ι' K}
    (hL : Matrix.diagonal mu * L_mat - L_mat * Matrix.diagonal lam = V * R - L * W)
    (hS : Matrix.diagonal mu * S_mat - S_mat * Matrix.diagonal lam =
      Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam) (x : K) :
    S_mat - x • L_mat = L_mat * (Matrix.diagonal lam - x • 1) + V * R := by
  rw [eq_loewnerMatrix_of_sylvester hdisj hL, eq_shiftedLoewnerMatrix_of_sylvester hdisj hS]
  exact shiftedLoewnerMatrix_sub_smul_loewnerMatrix hdisj V R L W x

end Uniqueness

/-- **Existence and uniqueness for the Loewner Sylvester equation** under `∀ h k, mu h ≠ lam k`. -/
theorem existsUnique_sylvester_loewnerMatrix (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K)
    (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    ∃! X : Matrix ι ι' K, Matrix.diagonal mu * X - X * Matrix.diagonal lam = V * R - L * W :=
  ⟨loewnerMatrix mu lam V R L W, sylvester_loewnerMatrix hdisj V R L W,
    fun _ hX ↦ eq_loewnerMatrix_of_sylvester hdisj hX⟩

/-- **Existence and uniqueness for the shifted Loewner Sylvester equation**. -/
theorem existsUnique_sylvester_shiftedLoewnerMatrix (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K)
    (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    ∃! X : Matrix ι ι' K,
      Matrix.diagonal mu * X - X * Matrix.diagonal lam =
        Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam :=
  ⟨shiftedLoewnerMatrix mu lam V R L W, sylvester_shiftedLoewnerMatrix hdisj V R L W,
    fun _ hX ↦ eq_shiftedLoewnerMatrix_of_sylvester hdisj hX⟩

end BothFinite

end SylvesterEquations

end Papers.arxiv_2103_07146
