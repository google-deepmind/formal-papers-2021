module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Habib Zadeh, Suvrit Sra,
   "Introducing discrepancy values of matrices with application to bounding norms of
   commutators", arXiv:2111.11855v3, https://arxiv.org/abs/2111.11855v3, DOI:
   https://doi.org/10.1016/j.laa.2022.06.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import Papers.arxiv_2111_11855.HermitianInterlacing

/-!
# X Matrices and the Centrosymmetric X Decomposition

Appendix A (`appendix.tex`, lines
91--218) of *Introducing discrepancy values of matrices with application to bounding norms of
commutators* (`arXiv:2111.11855v3`): X matrices (`IsXMatrix`), block-diagonal permutation unitary
similarity (Remark A.2), centrosymmetric X matrices (`Matrix.IsCentrosymmetric`,
`centrosymmetricXMatrix`), and the centrosymmetric X decomposition for Hermitian matrices
(Proposition A.3).

## Main declarations

* `IsXMatrix`, `isXMatrix_diagonal`, `isXMatrix_exchangeMatrix`, `isXMatrix_pairedRotation`,
  `IsXMatrix.mul`
* `blockOrderEquiv`, `blockOrderEquiv_apply_inl`, `blockOrderEquiv_apply_inr`,
  `exists_perm_unitary_conj_xMatrix_blockDiagonal` (Remark A.2)
* `centrosymmetricXMatrix`, `centrosymmetricXMatrix_apply_eq_star_rev`,
  `isCentrosymmetric_centrosymmetricXMatrix_of_real`
* `hermitian_xMatrix_decomposition_pi_div_four` (Proposition A.3, $\theta = \pi / 4$)
* `hermitian_xMatrix_decomposition_neg_pi_div_four` (Proposition A.3, $\theta = -\pi / 4$)
* `exists_hermitian_xMatrix_decomposition` (Proposition A.3 existential form)

## Formalization notes

* Canonical centrosymmetry `Matrix.IsCentrosymmetric` ($\forall i j,\; X_{ij} = X_{n-1-i,\,n-1-j}$)
  coincides with `centrosymmetricXMatrix n a b c` (`appendix.tex:136-160`) whenever `a` and `b`
  are real (`isCentrosymmetric_centrosymmetricXMatrix_of_real`), which holds in Proposition A.3.
* In `appendix.tex:202`, using $\theta = \pi / 4$ gives $X = R_n(\pi/4)^* \Lambda J_n
  R_n(\pi/4)^*$ with $-\delta$ on the top-left main diagonal
  (`hermitian_xMatrix_decomposition_pi_div_four`), whereas $\theta = -\pi / 4$
  (`hermitian_xMatrix_decomposition_neg_pi_div_four`) produces $+\delta$ on the top-left main
  diagonal as written in `appendix.tex:208-216`. In `appendix.tex:208-216`, $\alpha_1^*,
  \alpha_3^*, \dots$ denote the 1-based paired midpoints $(\lambda_r + \lambda_{n-1-r}) / 2$ while
  $\alpha_n^*$ denotes the middle eigenvalue $\lambda_{(n+1)/2}$ (0-based index `n / 2`).
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

section XDecomposition
variable {n : ℕ}

/-- An $n \times n$ complex matrix $X$ is an **X matrix** (`appendix.tex`, Def. A.1) if all entries
outside the main diagonal and antidiagonal vanish: $j \ne i$ and $j \ne i.\mathrm{rev}$ implies
$X_{ij} = 0$. -/
def IsXMatrix (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, j ≠ i → j ≠ i.rev → X i j = 0

theorem isXMatrix_def (X : Matrix (Fin n) (Fin n) ℂ) :
    IsXMatrix X ↔ ∀ i j : Fin n, j ≠ i → j ≠ i.rev → X i j = 0 := Iff.rfl

@[simp, grind =] theorem isXMatrix_iff (X : Matrix (Fin n) (Fin n) ℂ) :
    IsXMatrix X ↔ ∀ i j : Fin n, j ≠ i → j ≠ i.rev → X i j = 0 := Iff.rfl

theorem isXMatrix_diagonal (d : Fin n → ℂ) : IsXMatrix (diagonal d) := fun _ _ h _ ↦
  diagonal_apply_ne d h.symm

theorem isXMatrix_exchangeMatrix (n : ℕ) : IsXMatrix (exchangeMatrix n ℂ) := fun i j _ hrev ↦ by
  rw [exchangeMatrix_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hrev

theorem isXMatrix_pairedRotation (n : ℕ) (θ : ℝ) : IsXMatrix (pairedRotation n θ) :=
  fun i j h1 h2 ↦ by simp [pairedRotation_apply, h1.symm, h2]

theorem IsXMatrix.mul {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : IsXMatrix X) (hY : IsXMatrix Y) :
    IsXMatrix (X * Y) := fun i j h1 h2 ↦ by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; rw [hY k j h1 h2, mul_zero]
  · by_cases hkrev : k = i.rev
    · subst hkrev
      have h1' : j ≠ i.rev := h2
      have h2' : j ≠ i.rev.rev := by rwa [Fin.rev_rev]
      rw [hY i.rev j h1' h2', mul_zero]
    · rw [hX i k hki hkrev, zero_mul]

private def xBlockEquiv (n : ℕ) : (Fin 2 × Fin (n / 2)) ⊕ Fin (n % 2) ≃ Fin n where
  toFun s := match s with
    | Sum.inl (0, r) =>
        ⟨(r : ℕ), by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩
    | Sum.inl (1, r) =>
        ⟨n - 1 - (r : ℕ), by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩
    | Sum.inr c =>
        ⟨n / 2, by have := c.isLt; have := Nat.div_add_mod n 2; omega⟩
  invFun i :=
    if h1 : (i : ℕ) < n / 2 then Sum.inl (0, ⟨(i : ℕ), h1⟩)
    else if h2 : n - 1 - (i : ℕ) < n / 2 then Sum.inl (1, ⟨n - 1 - (i : ℕ), h2⟩)
    else Sum.inr ⟨0, by
      have := i.isLt; have := Nat.div_add_mod n 2; have := Nat.mod_lt n zero_lt_two; omega⟩
  left_inv s := by
    have hdiv := Nat.div_add_mod n 2
    have hmod := Nat.mod_lt n zero_lt_two
    rcases s with ⟨p, r⟩ | c
    · have := r.isLt
      fin_cases p
      · simp [r.isLt]
      · have h1 : ¬ n - 1 - (r : ℕ) < n / 2 := by omega
        have h2 : n - 1 - (n - 1 - (r : ℕ)) < n / 2 := by omega
        simp only [h1, ↓reduceDIte, h2, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
        exact ⟨rfl, by omega⟩
    · have := c.isLt
      have hc : (c : ℕ) = 0 := by omega
      have h2 : ¬ n - 1 - n / 2 < n / 2 := by omega
      simp [h2, Fin.ext_iff, hc]
  right_inv i := by
    have := i.isLt; have := Nat.div_add_mod n 2; have := Nat.mod_lt n zero_lt_two
    dsimp only; split_ifs with h1 h2
    · ext; rfl
    · ext; dsimp; omega
    · ext; dsimp; omega

/-- Contiguous $2 \times 2$ block-diagonal ordering equivalence placing each $(0, r), (1, r)$ pair
at adjacent coordinates $2r, 2r + 1$ and the odd singleton at $2 \lfloor n / 2 \rfloor$. -/
def blockOrderEquiv (n : ℕ) : (Fin 2 × Fin (n / 2)) ⊕ Fin (n % 2) ≃ Fin n where
  toFun s := match s with
    | Sum.inl (p, r) =>
        ⟨2 * (r : ℕ) + (p : ℕ), by
          have := p.isLt; have := r.isLt; have := Nat.mul_div_le n 2; omega⟩
    | Sum.inr c =>
        ⟨2 * (n / 2), by have := c.isLt; have := Nat.div_add_mod n 2; omega⟩
  invFun i :=
    if h : (i : ℕ) / 2 < n / 2 then
      Sum.inl (⟨(i : ℕ) % 2, Nat.mod_lt _ zero_lt_two⟩, ⟨(i : ℕ) / 2, h⟩)
    else Sum.inr ⟨0, by
      have := i.isLt; have := Nat.div_add_mod n 2; have := Nat.mod_lt n zero_lt_two; omega⟩
  left_inv s := by
    have hdiv := Nat.div_add_mod n 2; have hmod := Nat.mod_lt n zero_lt_two
    rcases s with ⟨p, r⟩ | c
    · have := p.isLt; have := r.isLt
      have h : (2 * (r : ℕ) + (p : ℕ)) / 2 < n / 2 := by omega
      simp only [h, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
      omega
    · have := c.isLt; have hc : (c : ℕ) = 0 := by omega
      simp [Fin.ext_iff, hc]
  right_inv i := by
    have := i.isLt; have := Nat.div_add_mod n 2; have := Nat.mod_lt n zero_lt_two
    dsimp only; split_ifs with h
    · ext; dsimp; omega
    · ext; dsimp; omega

theorem blockOrderEquiv_apply_inl (n : ℕ) (p : Fin 2) (r : Fin (n / 2)) :
    (blockOrderEquiv n (Sum.inl (p, r)) : ℕ) = 2 * (r : ℕ) + (p : ℕ) := by rfl

theorem blockOrderEquiv_apply_inr (n : ℕ) (c : Fin (n % 2)) :
    (blockOrderEquiv n (Sum.inr c) : ℕ) = 2 * (n / 2) := by rfl

/-- **Remark A.2** (`appendix.tex`, lines 107--118): every X matrix $X \in M_n(\mathbb{C})$ is
permutation-unitarily similar to the contiguous block-diagonal matrix consisting of
$\lfloor n / 2 \rfloor$ blocks of size $2 \times 2$ paired across $(r, n - 1 - r)$ plus one
$1 \times 1$ central scalar block when $n$ is odd. -/
theorem exists_perm_unitary_conj_xMatrix_blockDiagonal {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsXMatrix X) :
    let e := blockOrderEquiv n
    let B : Fin (n / 2) → Matrix (Fin 2) (Fin 2) ℂ := fun r ↦
      Matrix.of ![![X ⟨(r : ℕ), by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩
          ⟨(r : ℕ), by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩,
          X ⟨(r : ℕ), by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩
          ⟨n - 1 - (r : ℕ), by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩],
        ![X ⟨n - 1 - (r : ℕ), by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩
          ⟨(r : ℕ), by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩,
          X ⟨n - 1 - (r : ℕ), by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩
          ⟨n - 1 - (r : ℕ), by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩]]
    let C : Matrix (Fin (n % 2)) (Fin (n % 2)) ℂ :=
      Matrix.of fun _ _ ↦
        if hn : n % 2 = 1 then
          X ⟨n / 2, by have := Nat.div_add_mod n 2; omega⟩
            ⟨n / 2, by have := Nat.div_add_mod n 2; omega⟩
        else 0
    ∃ P : unitaryGroup (Fin n) ℂ,
      (P : Matrix (Fin n) (Fin n) ℂ) * X * (P : Matrix (Fin n) (Fin n) ℂ)ᴴ =
        Matrix.reindex e e (Matrix.fromBlocks (Matrix.blockDiagonal B) 0 0 C) := by
  intro e B C
  let σ : Equiv.Perm (Fin n) := (xBlockEquiv n).symm.trans e
  let P : unitaryGroup (Fin n) ℂ := permUnitary σ
  refine ⟨P, ?_⟩
  ext i j
  have hPX : (P.1 * X * P.1ᴴ) i j = X (σ.symm i) (σ.symm j) := by
    have hmul (a : Fin n) : (P.1 * X) a (σ.symm j) = X (σ.symm a) (σ.symm j) := by
      simp only [P, permUnitary_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (σ.symm a)]
      · simp
      · intro k _ hk
        have hne : a ≠ σ k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ∑ k : Fin n, (P.1 * X) i k * star (P.1 j k) = X (σ.symm i) (σ.symm j)
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp only [hmul, P, permUnitary_apply, Equiv.apply_symm_apply, ↓reduceIte, star_one, mul_one]
    · intro k _ hk
      have hne : j ≠ σ k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
      simp [P, permUnitary_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hPX, reindex_apply, submatrix_apply]
  have hσ_eq (a : Fin n) : σ.symm a = xBlockEquiv n (e.symm a) := rfl
  rw [hσ_eq i, hσ_eq j]
  have hdiv := Nat.div_add_mod n 2
  have hmod := Nat.mod_lt n zero_lt_two
  rcases e.symm i with ⟨p₁, r₁⟩ | c₁ <;> rcases e.symm j with ⟨p₂, r₂⟩ | c₂
  · rw [fromBlocks_apply₁₁, blockDiagonal_apply]
    by_cases hr : r₁ = r₂
    · subst hr; fin_cases p₁ <;> fin_cases p₂ <;> simp [B, xBlockEquiv]
    · simp only [hr, ↓reduceIte]
      have hlt1 := r₁.isLt; have hlt2 := r₂.isLt
      refine hX _ _ ?_ ?_ <;> (fin_cases p₁ <;> fin_cases p₂ <;>
        simp only [xBlockEquiv, Equiv.coe_fn_mk, ne_eq, Fin.ext_iff, Fin.val_rev] <;>
        (intro h; exact hr (Fin.ext (by omega))))
  · rw [fromBlocks_apply₁₂, Matrix.zero_apply]
    have hlt1 := r₁.isLt; have hltc := c₂.isLt
    refine hX _ _ ?_ ?_ <;> (fin_cases p₁ <;>
      simp only [xBlockEquiv, Equiv.coe_fn_mk, ne_eq, Fin.ext_iff, Fin.val_rev] <;> omega)
  · rw [fromBlocks_apply₂₁, Matrix.zero_apply]
    have hlt2 := r₂.isLt; have hltc := c₁.isLt
    refine hX _ _ ?_ ?_ <;> (fin_cases p₂ <;>
      simp only [xBlockEquiv, Equiv.coe_fn_mk, ne_eq, Fin.ext_iff, Fin.val_rev] <;> omega)
  · have hn1 : n % 2 = 1 := by have := c₁.isLt; omega
    simp [fromBlocks_apply₂₂, C, hn1, xBlockEquiv]

/-- Canonical centrosymmetric X matrix $CX(a)(c)(b) \in M_n(\mathbb{C})$ (`appendix.tex`,
lines 136--160), with paired main-diagonal entries $a_r, \overline{a_r}$, paired antidiagonal
entries $\overline{b_r}, b_r$, and central diagonal entry $(c : \mathbb{R})$ when $n$ is odd. -/
def centrosymmetricXMatrix (n : ℕ) (a b : Fin (n / 2) → ℂ) (c : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (i j : Fin n) ↦
    if i = j then
      if hi : (i : ℕ) < n / 2 then a ⟨i, hi⟩
      else if hi' : n - 1 - (i : ℕ) < n / 2 then star (a ⟨n - 1 - (i : ℕ), hi'⟩)
      else (c : ℂ)
    else if j = i.rev then
      if hi : (i : ℕ) < n / 2 then star (b ⟨i, hi⟩)
      else if hi' : n - 1 - (i : ℕ) < n / 2 then b ⟨n - 1 - (i : ℕ), hi'⟩
      else 0
    else 0

theorem centrosymmetricXMatrix_def (n : ℕ) (a b : Fin (n / 2) → ℂ) (c : ℝ) :
    centrosymmetricXMatrix n a b c = Matrix.of fun (i j : Fin n) ↦
      if i = j then
        if hi : (i : ℕ) < n / 2 then a ⟨i, hi⟩
        else if hi' : n - 1 - (i : ℕ) < n / 2 then star (a ⟨n - 1 - (i : ℕ), hi'⟩)
        else (c : ℂ)
      else if j = i.rev then
        if hi : (i : ℕ) < n / 2 then star (b ⟨i, hi⟩)
        else if hi' : n - 1 - (i : ℕ) < n / 2 then b ⟨n - 1 - (i : ℕ), hi'⟩
        else 0
      else 0 := by rfl

@[simp, grind =] theorem centrosymmetricXMatrix_apply (n : ℕ) (a b : Fin (n / 2) → ℂ) (c : ℝ)
    (i j : Fin n) :
    centrosymmetricXMatrix n a b c i j =
      if i = j then
        if hi : (i : ℕ) < n / 2 then a ⟨i, hi⟩
        else if hi' : n - 1 - (i : ℕ) < n / 2 then star (a ⟨n - 1 - (i : ℕ), hi'⟩)
        else (c : ℂ)
      else if j = i.rev then
        if hi : (i : ℕ) < n / 2 then star (b ⟨i, hi⟩)
        else if hi' : n - 1 - (i : ℕ) < n / 2 then b ⟨n - 1 - (i : ℕ), hi'⟩
        else 0
      else 0 := by rfl

theorem isXMatrix_centrosymmetricXMatrix (n : ℕ) (a b : Fin (n / 2) → ℂ) (c : ℝ) :
    IsXMatrix (centrosymmetricXMatrix n a b c) := fun i j h1 h2 ↦ by
  simp [centrosymmetricXMatrix_apply, h1.symm, h2]

/-- Entrywise conjugate-reversal symmetry $X_{ij} = \overline{X_{n-1-i,\,n-1-j}}$ of
`centrosymmetricXMatrix n a b c` (`appendix.tex`, lines 136--160). -/
theorem centrosymmetricXMatrix_apply_eq_star_rev (n : ℕ) (a b : Fin (n / 2) → ℂ) (c : ℝ)
    (i j : Fin n) :
    centrosymmetricXMatrix n a b c i j = star (centrosymmetricXMatrix n a b c i.rev j.rev) := by
  have hi_lt := i.isLt; have hdiv := Nat.div_add_mod n 2; have hmod := Nat.mod_lt n zero_lt_two
  have hrev_i : (i.rev : ℕ) = n - 1 - (i : ℕ) := by rw [Fin.val_rev]; omega
  rw [centrosymmetricXMatrix_apply, centrosymmetricXMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases h1 : (i : ℕ) < n / 2
    · have h1r : ¬ (i.rev : ℕ) < n / 2 := by rw [hrev_i]; omega
      have h2r : n - 1 - (i.rev : ℕ) < n / 2 := by rw [hrev_i]; omega
      simp only [h1, ↓reduceDIte, h1r, h2r, star_star]
      exact congrArg a (Fin.ext (by dsimp; omega))
    · by_cases h2 : n - 1 - (i : ℕ) < n / 2
      · have h1r : (i.rev : ℕ) < n / 2 := by rw [hrev_i]; omega
        simp only [h1, ↓reduceDIte, h2, h1r]
        exact congrArg (fun x ↦ star (a x)) (Fin.ext (by dsimp; omega))
      · have h1r : ¬ (i.rev : ℕ) < n / 2 := by rw [hrev_i]; omega
        have h2r : ¬ n - 1 - (i.rev : ℕ) < n / 2 := by rw [hrev_i]; omega
        simp only [h1, ↓reduceDIte, h2, h1r, h2r, RCLike.star_def, Complex.conj_ofReal]
  · have hij' : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_inj.mp h)
    simp only [eq_false hij, eq_false hij', ↓reduceIte]
    by_cases hjrev : j = i.rev
    · subst hjrev
      have hne_rev : i.rev ≠ i := fun h ↦ hij h.symm
      have hrr : i.rev.rev = i := Fin.rev_rev i
      rw [hrr]
      simp only [eq_self, ↓reduceIte]
      by_cases h1 : (i : ℕ) < n / 2
      · have h1r : ¬ (i.rev : ℕ) < n / 2 := by rw [hrev_i]; omega
        have h2r : n - 1 - (i.rev : ℕ) < n / 2 := by rw [hrev_i]; omega
        simp only [h1, ↓reduceDIte, h1r, h2r]
        exact congrArg (fun x ↦ star (b x)) (Fin.ext (by dsimp; omega))
      · by_cases h2 : n - 1 - (i : ℕ) < n / 2
        · have h1r : (i.rev : ℕ) < n / 2 := by rw [hrev_i]; omega
          simp only [h1, ↓reduceDIte, h2, h1r, star_star]
          exact congrArg b (Fin.ext (by dsimp; omega))
        · have h1r : ¬ (i.rev : ℕ) < n / 2 := by rw [hrev_i]; omega
          have h2r : ¬ n - 1 - (i.rev : ℕ) < n / 2 := by rw [hrev_i]; omega
          simp only [h1, ↓reduceDIte, h2, h1r, h2r, star_zero]
    · have hjrev' : j.rev ≠ i.rev.rev := fun h ↦ hjrev (Fin.rev_inj.mp h)
      simp only [eq_false hjrev, eq_false hjrev', ↓reduceIte, star_zero]

/-- When its diagonal parameters `a` and antidiagonal parameters `b` are real,
`centrosymmetricXMatrix n a b c` is centrosymmetric in the canonical sense
`Matrix.IsCentrosymmetric` (`∀ i j, X i j = X i.rev j.rev`). -/
theorem isCentrosymmetric_centrosymmetricXMatrix_of_real {n : ℕ} {a b : Fin (n / 2) → ℂ} (c : ℝ)
    (ha : ∀ r, (a r).im = 0) (hb : ∀ r, (b r).im = 0) :
    Matrix.IsCentrosymmetric (centrosymmetricXMatrix n a b c) := by
  intro i j
  have him : (centrosymmetricXMatrix n a b c i.rev j.rev).im = 0 := by
    rw [centrosymmetricXMatrix_apply]
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact ha _
    · simp [ha _]
    · simp
    · simp [hb _]
    · exact hb _
    · simp
    · simp
  rw [centrosymmetricXMatrix_apply_eq_star_rev, RCLike.star_def, Complex.conj_eq_iff_im.mpr him]

private lemma exchangeMatrix_mul_pairedRotation_neg_mul_exchangeMatrix (n : ℕ) (θ : ℝ) :
    exchangeMatrix n ℂ * pairedRotation n (-θ) * exchangeMatrix n ℂ = pairedRotation n θ := by
  ext i j
  have hrev_mul :
      (exchangeMatrix n ℂ * pairedRotation n (-θ) * exchangeMatrix n ℂ) i j =
        pairedRotation n (-θ) i.rev j.rev := by
    simp only [Matrix.mul_apply, exchangeMatrix_apply]
    rw [Finset.sum_eq_single j.rev]
    · rw [Finset.sum_eq_single i.rev]
      · simp only [Fin.rev_rev, ↓reduceIte, one_mul, mul_one]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl
      have hne : j ≠ l.rev := fun h ↦ hl (by rw [h, Fin.rev_rev])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrev_mul, pairedRotation_apply, pairedRotation_apply]
  by_cases hij : i = j
  · subst hij
    have hrev_self : (i.rev = i.rev.rev) ↔ (i = i.rev) := by rw [Fin.rev_rev]; exact eq_comm
    by_cases hi_r : i = i.rev
    · have hir' : i.rev = i.rev.rev := hrev_self.mpr hi_r
      simp only [↓reduceIte, eq_true hi_r, eq_true hir']
    · have hir' : i.rev ≠ i.rev.rev := fun h ↦ hi_r (hrev_self.mp h)
      simp only [↓reduceIte, eq_false hi_r, eq_false hir', Real.cos_neg]
  · by_cases hjrev : j = i.rev
    · subst hjrev
      have hne_rev : i.rev ≠ i := Ne.symm hij
      rw [Fin.rev_rev]
      simp only [eq_false hij, eq_false hne_rev, eq_self, ↓reduceIte,
        Real.sin_neg, Complex.ofReal_neg]
      by_cases hlt : i < i.rev
      · have hnot : ¬ i.rev < i := fun h ↦ lt_asymm hlt h
        simp [hlt, hnot]
      · have hgt : i.rev < i := lt_of_le_of_ne (not_lt.mp hlt) hne_rev
        simp [hlt, hgt]
    · have hij' : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_inj.mp h)
      have hjrev' : j.rev ≠ i.rev.rev := fun h ↦ hjrev (Fin.rev_inj.mp h)
      simp only [eq_false hij, eq_false hij', eq_false hjrev, eq_false hjrev', ↓reduceIte]

private lemma pairedRotation_conjTranspose_mul_diagonal_mul_exchange_mul_pairedRotation
    {n : ℕ} (d : Fin n → ℝ) (θ s : ℝ) (hc : Real.cos θ ^ 2 = 1 / 2)
    (hs : Real.sin θ ^ 2 = 1 / 2) (hsc : Real.cos θ * Real.sin θ = s / 2) :
    (pairedRotation n θ)ᴴ * diagonal (fun i ↦ (d i : ℂ)) * exchangeMatrix n ℂ *
        (pairedRotation n θ)ᴴ =
      centrosymmetricXMatrix n
        (fun r ↦ ((-s * ((d ⟨r, by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩ -
          d ⟨n - 1 - r, by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩) / 2) : ℝ) : ℂ))
        (fun r ↦ (((d ⟨r, by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩ +
          d ⟨n - 1 - r, by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩) / 2 : ℝ) : ℂ))
        (if hn : n % 2 = 1 then d ⟨n / 2, by have := Nat.div_add_mod n 2; omega⟩ else 0) := by
  let R := pairedRotation n θ
  let J := exchangeMatrix n ℂ
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (d i : ℂ)
  change Rᴴ * D * J * Rᴴ = _
  have hsum2 (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n)
      (hzero : ∀ k : Fin n, k ≠ j → k ≠ j.rev → M₂ k j = 0) :
      (M₁ * M₂) i j =
        if j = j.rev then M₁ i j * M₂ j j
        else M₁ i j * M₂ j j + M₁ i j.rev * M₂ j.rev j := by
    rw [Matrix.mul_apply]
    by_cases hc_j : j = j.rev
    · rw [Finset.sum_eq_single j]
      · simp only [eq_true hc_j, ↓reduceIte]
      · intro k _ hkj; rw [hzero k hkj (hc_j ▸ hkj), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(Ne.symm hc_j), Finset.mem_univ j.rev⟩)]
      have hrem : ∑ k ∈ (Finset.univ.erase j).erase j.rev, M₁ i k * M₂ k j = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          obtain ⟨hkrev, hkj⟩ := Finset.mem_erase.mp hk
          rw [hzero k (Finset.mem_erase.mp hkj).1 hkrev, mul_zero]
      rw [hrem, add_zero]
      simp only [eq_false hc_j, ↓reduceIte]
  have hRh_zero (k j : Fin n) (h1 : k ≠ j) (h2 : k ≠ j.rev) : Rᴴ k j = 0 := by
    have h2' : j ≠ k.rev := fun h ↦ h2 (by rw [h, Fin.rev_rev])
    rw [pairedRotation_conjTranspose, pairedRotation_apply]
    simp [h1, h2']
  have hRh_pair (j : Fin n) : Rᴴ j j = (if j = j.rev then 1 else (Real.cos θ : ℂ)) ∧
      (j ≠ j.rev → Rᴴ j.rev j = if j < j.rev then -(Real.sin θ : ℂ) else (Real.sin θ : ℂ)) := by
    constructor
    · rw [pairedRotation_conjTranspose, pairedRotation_apply]
      simp only [↓reduceIte, Real.cos_neg]
    · intro hj
      have hneq : j.rev ≠ j := Ne.symm hj
      rw [pairedRotation_conjTranspose, pairedRotation_apply]
      rw [Fin.rev_rev]
      simp only [eq_false hneq, eq_self, ↓reduceIte, Real.sin_neg, Complex.ofReal_neg, neg_neg]
      by_cases hlt : j < j.rev
      · have hnot : ¬ j.rev < j := fun h ↦ lt_asymm hlt h
        simp [hlt, hnot]
      · have hgt : j.rev < j := lt_of_le_of_ne (not_lt.mp hlt) hneq
        simp [hlt, hgt]
  have hM_entry (i j : Fin n) :
      (Rᴴ * D * J * Rᴴ) i j =
        if j = j.rev then
          if i = j then (d j : ℂ) else 0
        else
          (d j.rev : ℂ) * Rᴴ i j.rev * Rᴴ j j + (d j : ℂ) * Rᴴ i j * Rᴴ j.rev j := by
    have hass : Rᴴ * D * J * Rᴴ = Rᴴ * ((D * J) * Rᴴ) := by simp only [Matrix.mul_assoc]
    rw [hass]
    by_cases hjc : j = j.rev
    · have hDJR : ∀ k : Fin n, ((D * J) * Rᴴ) k j = if k = j then (d j : ℂ) else 0 := fun k ↦ by
        rw [hsum2 (D * J) Rᴴ k j (fun m ↦ hRh_zero m j)]
        rw [(hRh_pair j).1]
        simp only [eq_true hjc, ↓reduceIte, mul_one]
        simp only [D, J, diagonal_mul, exchangeMatrix_apply]
        by_cases hkj : k = j
        · subst hkj
          simp only [eq_true hjc, eq_self, ↓reduceIte, mul_one]
        · have hkr : j ≠ k.rev := fun h ↦ hkj (by rw [← Fin.rev_rev k, ← h, ← hjc])
          simp [hkj, hkr]
      rw [Matrix.mul_apply]; simp_rw [hDJR]
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [eq_self, eq_true hjc, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        rw [(hRh_pair i).1]
        simp only [eq_true hjc, eq_self, ↓reduceIte, one_mul]
      · simp only [eq_false hij, ↓reduceIte, hRh_zero i j hij (hjc ▸ hij), zero_mul]
    · have hjr_ne : j.rev ≠ j := Ne.symm hjc
      have hDJR (k : Fin n) : ((D * J) * Rᴴ) k j =
          if k = j.rev then (d k : ℂ) * Rᴴ j j
          else if k = j then (d k : ℂ) * Rᴴ j.rev j else 0 := by
        rw [hsum2 (D * J) Rᴴ k j (fun m ↦ hRh_zero m j)]
        simp only [eq_false hjc, ↓reduceIte]
        simp only [D, J, diagonal_mul, exchangeMatrix_apply]
        by_cases hkr : k = j.rev
        · subst hkr; simp [hjr_ne, Fin.rev_rev]
        · by_cases hkj : k = j
          · subst hkj; simp [hjc]
          · have hrev1 : j ≠ k.rev := fun h ↦ hkr (by rw [h, Fin.rev_rev])
            have hrev2 : j.rev ≠ k.rev := fun h ↦ hkj (Fin.rev_inj.mp h.symm)
            simp [hkr, hkj, hrev1, hrev2]
      rw [Matrix.mul_apply]; simp_rw [hDJR]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjr_ne, Finset.mem_univ j.rev⟩)]
      have hrem : ∑ k ∈ (Finset.univ.erase j).erase j.rev,
          Rᴴ i k * (if k = j.rev then (d k : ℂ) * Rᴴ j j
            else if k = j then (d k : ℂ) * Rᴴ j.rev j else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          obtain ⟨hkrev, hkj⟩ := Finset.mem_erase.mp hk
          simp [(Finset.mem_erase.mp hkj).1, hkrev]
      rw [hrem, add_zero]
      simp only [eq_false hjc, ↓reduceIte]
      ring
  ext i j; rw [hM_entry i j, centrosymmetricXMatrix_apply]
  have hdiv := Nat.div_add_mod n 2; have hmod := Nat.mod_lt n zero_lt_two
  have hc2 : (Real.cos θ : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, hc]; norm_num
  have hs2 : (Real.sin θ : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, hs]; norm_num
  have hscC : (Real.cos θ : ℂ) * (Real.sin θ : ℂ) = (s / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, hsc]; push_cast; rfl
  by_cases hjc : j = j.rev
  · simp only [eq_true hjc, ↓reduceIte]
    have hrev_j : (j.rev : ℕ) = n - 1 - (j : ℕ) := by
      have := j.isLt; rw [Fin.val_rev]; omega
    by_cases hij : i = j
    · subst hij
      have hn1 : n % 2 = 1 := by
        have := congrArg Fin.val hjc; rw [hrev_j] at this; omega
      have hieq : i = ⟨n / 2, by have := i.isLt; omega⟩ := Fin.ext (by
        have := congrArg Fin.val hjc; rw [hrev_j] at this; dsimp; omega)
      have h1 : ¬ n / 2 < n / 2 := Nat.lt_irrefl _
      have h2 : ¬ n - 1 - n / 2 < n / 2 := by omega
      simp only [hieq, ↓reduceIte, Fin.val_mk, h1, ↓reduceDIte, h2, hn1]
    · have hijr : j ≠ i.rev := fun h ↦ hij (Fin.rev_inj.mp (h.symm.trans hjc))
      simp [hij, hijr]
  · simp only [eq_false hjc, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      have hi_lt := i.isLt
      have hrev_idx : (i.rev : ℕ) = n - 1 - (i : ℕ) := by rw [Fin.val_rev]; omega
      have hRii_r : Rᴴ i i.rev = if i.rev < i then -(Real.sin θ : ℂ) else (Real.sin θ : ℂ) := by
        have h := (hRh_pair i.rev).2 fun h ↦ hjc (by rw [Fin.rev_rev] at h; exact h.symm)
        rwa [Fin.rev_rev] at h
      rw [(hRh_pair i).1, (hRh_pair i).2 hjc, hRii_r]
      simp only [eq_false hjc, eq_self, ↓reduceIte]
      by_cases hlt : i < i.rev
      · have h1 : (i : ℕ) < n / 2 := by
          have := hlt; rw [Fin.lt_def, hrev_idx] at this; omega
        have hnot : ¬ i.rev < i := fun h ↦ lt_asymm hlt h
        simp only [hlt, hnot, ↓reduceIte, h1, ↓reduceDIte]
        have hd1 : d ⟨(⟨(i : ℕ), h1⟩ : Fin (n / 2)),
            by have := Nat.mul_div_le n 2; omega⟩ = d i := congrArg d (Fin.ext rfl)
        have hd2 : d ⟨n - 1 - (⟨(i : ℕ), h1⟩ : Fin (n / 2)),
            by have := Nat.mul_div_le n 2; omega⟩ = d i.rev :=
          congrArg d (Fin.ext hrev_idx.symm)
        rw [hd1, hd2]
        calc (d i.rev : ℂ) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) +
              (d i : ℂ) * (Real.cos θ : ℂ) * -(Real.sin θ : ℂ)
            = ((d i.rev : ℂ) - (d i : ℂ)) * ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) := by ring
          _ = ((-s * ((d i - d i.rev) / 2) : ℝ) : ℂ) := by
              rw [hscC]; push_cast; ring
      · have hgt : i.rev < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hjc)
        have h1 : ¬ (i : ℕ) < n / 2 := by
          have := hgt; rw [Fin.lt_def, hrev_idx] at this; omega
        have h2 : n - 1 - (i : ℕ) < n / 2 := by
          have := hgt; rw [Fin.lt_def, hrev_idx] at this; omega
        simp only [hlt, hgt, ↓reduceIte, h1, ↓reduceDIte, h2]
        have hd1 : d ⟨(⟨n - 1 - (i : ℕ), h2⟩ : Fin (n / 2)),
            by have := Nat.mul_div_le n 2; omega⟩ = d i.rev :=
          congrArg d (Fin.ext hrev_idx.symm)
        have hd2 : d ⟨n - 1 - (⟨n - 1 - (i : ℕ), h2⟩ : Fin (n / 2)),
            by have := Nat.mul_div_le n 2; omega⟩ = d i :=
          congrArg d (Fin.ext (by dsimp; omega))
        rw [hd1, hd2]
        calc (d i.rev : ℂ) * -(Real.sin θ : ℂ) * (Real.cos θ : ℂ) +
              (d i : ℂ) * (Real.cos θ : ℂ) * (Real.sin θ : ℂ)
            = ((d i : ℂ) - (d i.rev : ℂ)) * ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) := by ring
          _ = star ((-s * ((d i.rev - d i) / 2) : ℝ) : ℂ) := by
              rw [RCLike.star_def, Complex.conj_ofReal, hscC]; push_cast; ring
    · by_cases hjrev : j = i.rev
      · subst hjrev
        have hi_lt := i.isLt
        have hrev_idx : (i.rev : ℕ) = n - 1 - (i : ℕ) := by rw [Fin.val_rev]; omega
        have hijr : i.rev ≠ i := fun h ↦ hij h.symm
        have hself_i : ¬ i = i.rev := hijr.symm
        have hRii : Rᴴ i i = (Real.cos θ : ℂ) := by
          rw [(hRh_pair i).1]; simp only [eq_false hself_i, ↓reduceIte]
        have hRii_r : Rᴴ i i.rev = if i.rev < i then -(Real.sin θ : ℂ) else (Real.sin θ : ℂ) := by
          have h := (hRh_pair i.rev).2 hjc
          rwa [Fin.rev_rev] at h
        rw [(hRh_pair i.rev).1, (hRh_pair i.rev).2 hjc, Fin.rev_rev, hRii, hRii_r]
        simp only [eq_false hij, eq_false hijr, eq_self, ↓reduceIte]
        by_cases hlt : i < i.rev
        · have h1 : (i : ℕ) < n / 2 := by
            have := hlt; rw [Fin.lt_def, hrev_idx] at this; omega
          have hnot : ¬ i.rev < i := fun h ↦ lt_asymm hlt h
          simp only [hnot, ↓reduceIte, h1, ↓reduceDIte]
          have hd1 : d ⟨(⟨(i : ℕ), h1⟩ : Fin (n / 2)),
              by have := Nat.mul_div_le n 2; omega⟩ = d i := congrArg d (Fin.ext rfl)
          have hd2 : d ⟨n - 1 - (⟨(i : ℕ), h1⟩ : Fin (n / 2)),
              by have := Nat.mul_div_le n 2; omega⟩ = d i.rev :=
            congrArg d (Fin.ext hrev_idx.symm)
          rw [hd1, hd2]
          calc (d i : ℂ) * (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
                (d i.rev : ℂ) * (Real.sin θ : ℂ) * (Real.sin θ : ℂ)
              = (d i : ℂ) * ((Real.cos θ : ℂ) ^ 2) +
                  (d i.rev : ℂ) * ((Real.sin θ : ℂ) ^ 2) := by ring
            _ = star (((d i + d i.rev) / 2 : ℝ) : ℂ) := by
                rw [hc2, hs2, RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
        · have hgt : i.rev < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
          have h1 : ¬ (i : ℕ) < n / 2 := by
            have := hgt; rw [Fin.lt_def, hrev_idx] at this; omega
          have h2 : n - 1 - (i : ℕ) < n / 2 := by
            have := hgt; rw [Fin.lt_def, hrev_idx] at this; omega
          simp only [hgt, ↓reduceIte, h1, ↓reduceDIte, h2]
          have hd1 : d ⟨(⟨n - 1 - (i : ℕ), h2⟩ : Fin (n / 2)),
              by have := Nat.mul_div_le n 2; omega⟩ = d i.rev :=
            congrArg d (Fin.ext hrev_idx.symm)
          have hd2 : d ⟨n - 1 - (⟨n - 1 - (i : ℕ), h2⟩ : Fin (n / 2)),
              by have := Nat.mul_div_le n 2; omega⟩ = d i :=
            congrArg d (Fin.ext (by dsimp; omega))
          rw [hd1, hd2]
          calc (d i : ℂ) * (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
                (d i.rev : ℂ) * -(Real.sin θ : ℂ) * -(Real.sin θ : ℂ)
              = (d i : ℂ) * ((Real.cos θ : ℂ) ^ 2) +
                  (d i.rev : ℂ) * ((Real.sin θ : ℂ) ^ 2) := by ring
            _ = (((d i.rev + d i) / 2 : ℝ) : ℂ) := by
                rw [hc2, hs2]; push_cast; ring
      · have hij_r : i ≠ j.rev := fun h ↦ hjrev (by rw [h, Fin.rev_rev])
        have hne_rr : i ≠ j.rev.rev := by rwa [Fin.rev_rev]
        rw [hRh_zero i j hij hij_r, hRh_zero i j.rev hij_r hne_rr]
        simp [hij, hjrev]

private lemma hermitian_spectral_perm_unitary_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    let e := finCongr (Fintype.card_fin n)
    let eqc := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let Q := hA.eigenvectorUnitary * permUnitary (e.symm.trans eqc)
    let Λ : Matrix (Fin n) (Fin n) ℂ :=
      diagonal fun i : Fin n ↦ (hA.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩ : ℂ)
    A = Q.1 * Λ * Q.1ᴴ := by
  intro e eqc Q Λ
  let σ : Equiv.Perm (Fin n) := e.symm.trans eqc
  let P : Matrix (Fin n) (Fin n) ℂ := (permUnitary σ : Matrix (Fin n) (Fin n) ℂ)
  have hPconj : P * Λ * Pᴴ = diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    ext i j
    change ∑ r : Fin n, (P * Λ) i r * (Pᴴ) r j = diagonal (RCLike.ofReal ∘ hA.eigenvalues) i j
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [P, Λ, permUnitary_apply, mul_diagonal, conjTranspose_apply, Equiv.apply_symm_apply,
        ↓reduceIte, one_mul, diagonal_apply, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, star_one, mul_one, Matrix.IsHermitian.eigenvalues, σ, e,
          Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_apply]
        exact congrArg (fun x : Fin (Fintype.card (Fin n)) ↦ (hA.eigenvalues₀ x : ℂ))
          (Fin.ext rfl)
      · simp [hij, Ne.symm hij]
    · intro r _ hr
      have hne : i ≠ σ r := fun h ↦ hr (by rw [h, Equiv.symm_apply_apply])
      simp [P, Λ, permUnitary_apply, mul_diagonal, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hspec
  rw [hspec, ← hPconj]
  simp [Q, P, σ, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- Explicit **Proposition A.3** (`appendix.tex`, eq. in proof, lines 202--205) with
$\theta = \pi/4$: every Hermitian $A \in M_n(\mathbb{C})$ decomposes as $A = U X V^*$ where
$U = Q R_n(\pi/4)$, $V = Q J_n R_n(\pi/4)^*$, $U^* V = J_n$, and $X$ is a centrosymmetric X
matrix (`IsXMatrix X` and `Matrix.IsCentrosymmetric X`). -/
theorem hermitian_xMatrix_decomposition_pi_div_four {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    let Q := hA.eigenvectorUnitary * permUnitary
      ((finCongr (Fintype.card_fin n)).symm.trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))))
    let R : unitaryGroup (Fin n) ℂ :=
      ⟨pairedRotation n (Real.pi / 4), pairedRotation_mem_unitaryGroup n (Real.pi / 4)⟩
    let J : unitaryGroup (Fin n) ℂ :=
      ⟨exchangeMatrix n ℂ, exchangeMatrix_mem_unitaryGroup n ℂ⟩
    let U : unitaryGroup (Fin n) ℂ := Q * R
    let V : unitaryGroup (Fin n) ℂ := Q * J * star R
    let Λ : Matrix (Fin n) (Fin n) ℂ :=
      diagonal fun i : Fin n ↦ (hA.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩ : ℂ)
    let X : Matrix (Fin n) (Fin n) ℂ := R.1ᴴ * Λ * J.1 * R.1ᴴ
    A = U.1 * X * V.1ᴴ ∧ U.1ᴴ * V.1 = J.1 ∧ IsXMatrix X ∧ Matrix.IsCentrosymmetric X := by
  intro Q R J U V Λ X
  have hQQ : Q.1ᴴ * Q.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
  have hRRh : R.1 * R.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self R
  have hRhR : R.1ᴴ * R.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self R
  have hJJ : J.1 * J.1 = 1 := exchangeMatrix_mul_self n ℂ
  have hJh : J.1ᴴ = J.1 := exchangeMatrix_conjTranspose n ℂ
  have hJRJ : J.1 * R.1ᴴ * J.1 = R.1 := by
    change exchangeMatrix n ℂ * (pairedRotation n (Real.pi / 4))ᴴ * exchangeMatrix n ℂ =
      pairedRotation n (Real.pi / 4)
    rw [pairedRotation_conjTranspose]
    exact exchangeMatrix_mul_pairedRotation_neg_mul_exchangeMatrix n (Real.pi / 4)
  have hA_eq : A = U.1 * X * V.1ᴴ := by
    calc A = Q.1 * Λ * Q.1ᴴ := hermitian_spectral_perm_unitary_eq hA
      _ = Q.1 * (R.1 * R.1ᴴ) * Λ * (J.1 * (R.1ᴴ * R.1) * J.1) * Q.1ᴴ := by
          rw [hRRh, mul_one, hRhR, mul_one, hJJ, mul_one]
      _ = (Q.1 * R.1) * (R.1ᴴ * Λ * J.1 * R.1ᴴ) * (Q.1 * J.1 * R.1ᴴ)ᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, hJh, Matrix.mul_assoc]
      _ = U.1 * X * V.1ᴴ := by simp [U, V, X, Submonoid.coe_mul, Unitary.coe_star,
          star_eq_conjTranspose, Matrix.mul_assoc]
  have hUV : U.1ᴴ * V.1 = J.1 := by
    calc U.1ᴴ * V.1 = R.1ᴴ * (Q.1ᴴ * Q.1) * J.1 * R.1ᴴ := by
          simp [U, V, Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_mul,
            Matrix.mul_assoc]
      _ = (J.1 * J.1) * (R.1ᴴ * J.1 * R.1ᴴ) := by rw [hQQ, mul_one, hJJ, one_mul]
      _ = J.1 * (J.1 * R.1ᴴ * J.1) * R.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = J.1 * (R.1 * R.1ᴴ) := by rw [hJRJ]; simp only [Matrix.mul_assoc]
      _ = J.1 := by rw [hRRh, mul_one]
  let d : Fin n → ℝ := fun i ↦ hA.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩
  have hcos : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsin : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcs : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; ring_nf; norm_num
  have hX_cx : X = centrosymmetricXMatrix n
      (fun r ↦ ((-1 * ((d ⟨r, by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩ -
        d ⟨n - 1 - r, by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩) / 2) : ℝ) : ℂ))
      (fun r ↦ (((d ⟨r, by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩ +
        d ⟨n - 1 - r, by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩) / 2 : ℝ) : ℂ))
      (if hn : n % 2 = 1 then d ⟨n / 2, by have := Nat.div_add_mod n 2; omega⟩ else 0) :=
    pairedRotation_conjTranspose_mul_diagonal_mul_exchange_mul_pairedRotation d (Real.pi / 4) 1
      hcos hsin hcs
  exact ⟨hA_eq, hUV, hX_cx ▸ isXMatrix_centrosymmetricXMatrix _ _ _ _,
    hX_cx ▸ isCentrosymmetric_centrosymmetricXMatrix_of_real _
      (fun _ ↦ Complex.ofReal_im _) (fun _ ↦ Complex.ofReal_im _)⟩

/-- Explicit **Proposition A.3** (`appendix.tex`, lines 208--216) with $\theta = -\pi/4$:
choosing $R_n(-\pi/4)$ makes the paired main diagonal of $X$ equal $+\delta_{2r}(A)$ and the
antidiagonal equal the midpoints $\alpha_{2r}^*(A) = (\lambda_r + \lambda_{n - 1 - r}) / 2$
(note: compiled `appendix.tex:202` writes $\theta = \pi/4$, which yields $-\delta_{2r}(A)$ on
the main diagonal as proved in `hermitian_xMatrix_decomposition_pi_div_four`, while lines
210--216 display $+\delta$ and write $\alpha_n^*$ for $\lambda_{\lfloor n/2\rfloor}$). -/
theorem hermitian_xMatrix_decomposition_neg_pi_div_four {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    let Q := hA.eigenvectorUnitary * permUnitary
      ((finCongr (Fintype.card_fin n)).symm.trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))))
    let R : unitaryGroup (Fin n) ℂ :=
      ⟨pairedRotation n (-Real.pi / 4), pairedRotation_mem_unitaryGroup n (-Real.pi / 4)⟩
    let J : unitaryGroup (Fin n) ℂ :=
      ⟨exchangeMatrix n ℂ, exchangeMatrix_mem_unitaryGroup n ℂ⟩
    let U : unitaryGroup (Fin n) ℂ := Q * R
    let V : unitaryGroup (Fin n) ℂ := Q * J * star R
    let a : Fin (n / 2) → ℂ := fun r ↦
      (discrepancyValues A ⟨2 * (r : ℕ), by have := r.isLt; have := Nat.mul_div_le n 2; omega⟩ : ℂ)
    let b : Fin (n / 2) → ℂ := fun r ↦
      (((hA.eigenvalues₀ ⟨r, by
            rw [Fintype.card_fin]; have := r.isLt; have := Nat.mul_div_le n 2; omega⟩ +
          hA.eigenvalues₀ ⟨n - 1 - r, by
            rw [Fintype.card_fin]; have := r.isLt; have := Nat.mul_div_le n 2; omega⟩) / 2 : ℝ) : ℂ)
    let c : ℝ :=
      if hn : n % 2 = 1 then
        hA.eigenvalues₀ ⟨n / 2, by rw [Fintype.card_fin]; have := Nat.div_add_mod n 2; omega⟩
      else 0
    let X := centrosymmetricXMatrix n a b c
    A = U.1 * X * V.1ᴴ ∧ U.1ᴴ * V.1 = J.1 ∧ IsXMatrix X ∧ Matrix.IsCentrosymmetric X := by
  intro Q R J U V a b c X
  let Λ : Matrix (Fin n) (Fin n) ℂ :=
    diagonal fun i : Fin n ↦ (hA.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩ : ℂ)
  let d : Fin n → ℝ := fun i ↦ hA.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩
  have hQQ : Q.1ᴴ * Q.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
  have hRRh : R.1 * R.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self R
  have hRhR : R.1ᴴ * R.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self R
  have hJJ : J.1 * J.1 = 1 := exchangeMatrix_mul_self n ℂ
  have hJh : J.1ᴴ = J.1 := exchangeMatrix_conjTranspose n ℂ
  have hJRJ : J.1 * R.1ᴴ * J.1 = R.1 := by
    change exchangeMatrix n ℂ * (pairedRotation n (-Real.pi / 4))ᴴ * exchangeMatrix n ℂ =
      pairedRotation n (-Real.pi / 4)
    rw [pairedRotation_conjTranspose]
    exact exchangeMatrix_mul_pairedRotation_neg_mul_exchangeMatrix n (-Real.pi / 4)
  have hcos : Real.cos (-Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hsin : Real.sin (-Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.sin_neg, neg_sq, Real.sin_pi_div_four,
      div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcs : Real.cos (-Real.pi / 4) * Real.sin (-Real.pi / 4) = -1 / 2 := by
    rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring_nf; norm_num
  have hX_eq : R.1ᴴ * Λ * J.1 * R.1ᴴ = X := by
    have h := pairedRotation_conjTranspose_mul_diagonal_mul_exchange_mul_pairedRotation
      d (-Real.pi / 4) (-1) hcos hsin hcs
    refine h.trans ?_
    congr 1; funext r
    have ha := (discrepancyValues_of_isHermitian_pair hA r).1
    rw [spectralSpread_apply] at ha
    simp only [a, ha, d, neg_neg, one_mul]
  have hA_eq : A = U.1 * X * V.1ᴴ := by
    rw [← hX_eq]
    calc A = Q.1 * Λ * Q.1ᴴ := hermitian_spectral_perm_unitary_eq hA
      _ = Q.1 * (R.1 * R.1ᴴ) * Λ * (J.1 * (R.1ᴴ * R.1) * J.1) * Q.1ᴴ := by
          rw [hRRh, mul_one, hRhR, mul_one, hJJ, mul_one]
      _ = (Q.1 * R.1) * (R.1ᴴ * Λ * J.1 * R.1ᴴ) * (Q.1 * J.1 * R.1ᴴ)ᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, hJh, Matrix.mul_assoc]
      _ = U.1 * (R.1ᴴ * Λ * J.1 * R.1ᴴ) * V.1ᴴ := by simp [U, V, Submonoid.coe_mul,
          Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc]
  have hUV : U.1ᴴ * V.1 = J.1 := by
    calc U.1ᴴ * V.1 = R.1ᴴ * (Q.1ᴴ * Q.1) * J.1 * R.1ᴴ := by
          simp [U, V, Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_mul,
            Matrix.mul_assoc]
      _ = (J.1 * J.1) * (R.1ᴴ * J.1 * R.1ᴴ) := by rw [hQQ, mul_one, hJJ, one_mul]
      _ = J.1 * (J.1 * R.1ᴴ * J.1) * R.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = J.1 * (R.1 * R.1ᴴ) := by rw [hJRJ]; simp only [Matrix.mul_assoc]
      _ = J.1 := by rw [hRRh, mul_one]
  exact ⟨hA_eq, hUV, isXMatrix_centrosymmetricXMatrix _ _ _ _,
    isCentrosymmetric_centrosymmetricXMatrix_of_real _
      (fun _ ↦ Complex.ofReal_im _) (fun _ ↦ Complex.ofReal_im _)⟩

/-- **Proposition A.3 (X decomposition)** (`appendix.tex`, lines 195--198, 208--216): every
Hermitian matrix $A \in M_n(\mathbb{C})$ decomposes as $A = U X V^*$ with
$U, V \in \mathbf{U}(n)$, $U^* V = J_n$, `IsXMatrix X`, `Matrix.IsCentrosymmetric X`, and
explicit `centrosymmetricXMatrix` form. -/
theorem exists_hermitian_xMatrix_decomposition {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    ∃ (U V : unitaryGroup (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ),
      A = (U : Matrix (Fin n) (Fin n) ℂ) * X * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V : Matrix (Fin n) (Fin n) ℂ) = exchangeMatrix n ℂ ∧
      IsXMatrix X ∧ Matrix.IsCentrosymmetric X ∧
      ∃ (a b : Fin (n / 2) → ℝ) (c : ℝ),
        X = centrosymmetricXMatrix n (fun r ↦ (a r : ℂ)) (fun r ↦ (b r : ℂ)) c := by
  let h := hermitian_xMatrix_decomposition_neg_pi_div_four hA
  refine ⟨_, _, _, h.1, h.2.1, h.2.2.1, h.2.2.2,
    fun r ↦ discrepancyValues A ⟨2 * (r : ℕ), by
      have := r.isLt; have := Nat.mul_div_le n 2; omega⟩,
    fun r ↦ (hA.eigenvalues₀ ⟨r, by
        rw [Fintype.card_fin]; have := r.isLt; have := Nat.mul_div_le n 2; omega⟩ +
      hA.eigenvalues₀ ⟨n - 1 - r, by
        rw [Fintype.card_fin]; have := r.isLt; have := Nat.mul_div_le n 2; omega⟩) / 2,
    _, rfl⟩

end XDecomposition

end Papers.arxiv_2111_11855
