module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshuo Guo, Fang-Wei Fu, "Two Public-Key
   Cryptosystems Based on Expanded Gabidulin Codes", arXiv:2107.01610 (v3),
   https://arxiv.org/abs/2107.01610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2107_01610.RankMetricGabidulin

import TauCeti.InformationTheory.Coding.Matrix

/-!
# Expanded Gabidulin Codes and Syndrome Decoding Reduction

This module formalizes Section 3 of Wenshuo Guo and Fang-Wei Fu,
*"Two Public Key Cryptosystems Based on Expanded Gabidulin Codes"* (`arXiv:2107.01610v3`):

1. **Basis coordinate isomorphism $\phi_{\mathcal{B}}$ and matrix representation
   $\Phi_{\mathcal{B}}$ (Section 3.1, `main.tex` lines 188–205)**:
   - `phiBasis B`: the $F$-linear coordinate isomorphism $\phi_{\mathcal{B}} : E \simeq_F F^\iota$
     with respect to an $F$-basis $\mathcal{B} = (\alpha_i)_{i \in \iota}$ of $E$, extended
     componentwise to `phiVecBasis B κ : (κ → E) ≃ₗ[F] (κ × ι → F)` and to codes
     `expandedCode B C`.
   - `phiMatBasis B : E →ₐ[F] Matrix ι ι F`: the $F$-algebra embedding $\Phi_{\mathcal{B}}$
     representing multiplication by $\alpha \in E$ in the basis $\mathcal{B}$, with block extension
     `phiMatMatBasis B`.
2. **Trace dual basis (Theorem 8 and Remark 2, `main.tex` lines 208–226)**:
   - `traceDualBasis_orthogonality`, `existsUnique_traceDualBasis`: existence and uniqueness of
     the dual basis $\mathcal{B}^*$ satisfying
     $\mathrm{Tr}_{E/F}(\alpha_i \alpha_j^*) = \delta_{ij}$.
   - `phiBasis_apply_eq_trace_mul_traceDual`: explicit coordinate recovery
     $\phi_{\mathcal{B}}(\alpha)_j = \mathrm{Tr}_{E/F}(\alpha \alpha_j^*)$.
3. **Expanded Gabidulin codes and algebraic properties (Section 3.1, `main.tex` lines 229–270)**:
   - `expandedGabidulinCode B k g`: the $[nm, km]$ expanded code $\widehat{\mathcal{G}} =
     \phi_{\mathcal{B}}(\mathrm{Gab}_{n, k}(\bm{g}))$.
   - **Proposition 2 (`main.tex` line 234)**:
     `isGeneratorMatrix_phiMatMatBasis` and `isParityCheckMatrix_phiMatMatBasis` constructing the
     normal generator matrix $\widehat{G} = \Phi_{\mathcal{B}}(G)$ and parity-check matrix
     $\widehat{H} = \Phi_{\mathcal{B}}(H^T)^T$.
   - **Proposition 3 (`main.tex` line 259)**:
     `card_sub_add_one_le_hammingMinDist_expandedGabidulinCode`,
     `hammingMinDist_expandedGabidulinCode_le`,
     `hammingMinDist_expandedGabidulinCode_eq_of_subset`, and
     `exists_basis_hammingMinDist_expandedGabidulinCode_eq` proving
     $n - k + 1 \le d_H(\widehat{\mathcal{G}}) \le m(n - k) + 1$ with sharp attainment.
4. **Decoding expanded Gabidulin codes (Section 3.2, `main.tex` lines 271–285)**:
   - `errorMatrix`, `IsDecodableExpandedError`
     ($\mathrm{Rank}(E) \le \lfloor (n - k) / 2 \rfloor$),
     `rankWeight_phiVecBasis_symm_eq_rank`,
     `expanded_syndrome_eq_phiVecBasis`, and `expandedGabidulin_unique_decoding`.

## Main declarations

* `Papers.arxiv_2107_01610.phiBasis`, `Papers.arxiv_2107_01610.phiVecBasis`,
  `Papers.arxiv_2107_01610.expandedCode`, `Papers.arxiv_2107_01610.phiMatBasis`,
  `Papers.arxiv_2107_01610.phiMatMatBasis`: basis expansion and matrix representation.
* `Papers.arxiv_2107_01610.existsUnique_traceDualBasis`,
  `Papers.arxiv_2107_01610.phiBasis_apply_eq_trace_mul_traceDual`: trace dual basis formula.
* `Papers.arxiv_2107_01610.expandedGabidulinCode`,
  `Papers.arxiv_2107_01610.isGeneratorMatrix_phiMatMatBasis`,
  `Papers.arxiv_2107_01610.isParityCheckMatrix_phiMatMatBasis`: expanded Gabidulin codes and
  normal generator/parity-check matrices.
* `Papers.arxiv_2107_01610.card_sub_add_one_le_hammingMinDist_expandedGabidulinCode`,
  `Papers.arxiv_2107_01610.hammingMinDist_expandedGabidulinCode_le`,
  `Papers.arxiv_2107_01610.exists_basis_hammingMinDist_expandedGabidulinCode_eq`: minimum
  Hamming distance bounds and attainment.
* `Papers.arxiv_2107_01610.errorMatrix`, `Papers.arxiv_2107_01610.IsDecodableExpandedError`,
  `Papers.arxiv_2107_01610.expandedGabidulin_unique_decoding`: decodable condition and unique
  decoding reduction.

## Source correspondence

* `main.tex` (`arXiv:2107.01610v3`), Section 3:
  * Section 3.1 (lines 187–270): $\phi_{\mathcal{B}}$, $\Phi_{\mathcal{B}}$, Theorem 8, Remark
    2, Definition of expanded Gabidulin codes,
    Proposition 2, and Proposition 3.
  * Section 3.2 (lines 271–285): decodable condition $\mathrm{Rank}(E) \le \lfloor (n-k)/2 \rfloor$
    and reduction to parent Gabidulin syndrome decoding.
-/

public section

noncomputable section

open Matrix Submodule TauCeti

namespace Papers.arxiv_2107_01610

/-! ### 1. Basis coordinate isomorphism $\phi_{\mathcal{B}}$ and code expansion -/

section BasisExpansion

variable {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]

/-- The $F$-linear coordinate isomorphism $\phi_{\mathcal{B}} : E \simeq_F F^\iota$ induced by
an $F$-basis $\mathcal{B} = (\alpha_i)_{i \in \iota}$ of $E$ (`main.tex` line 189). -/
@[expose] def phiBasis [Finite ι] (B : Module.Basis ι F E) : E ≃ₗ[F] (ι → F) :=
  B.equivFun

/-- Coordinate formula $\phi_{\mathcal{B}}(\alpha)_i = \mathcal{B}.\mathrm{repr}(\alpha)_i$. -/
@[simp, grind =]
theorem phiBasis_apply [Finite ι] (B : Module.Basis ι F E) (α : E) (i : ι) :
    phiBasis B α i = B.repr α i := rfl

/-- Inverse coordinate formula $\phi_{\mathcal{B}}^{-1}(a) = \sum_{i \in \iota} a_i \alpha_i$. -/
@[simp, grind =]
theorem phiBasis_symm_apply [Fintype ι] (B : Module.Basis ι F E) (a : ι → F) :
    (phiBasis B).symm a = ∑ i : ι, a i • B i := by
  simp [phiBasis, Module.Basis.equivFun_symm_apply]

/-- On a basis element $\alpha_j$, $\phi_{\mathcal{B}}(\alpha_j)$ is the $j$-th standard basis
vector $\delta_j$. -/
@[simp]
theorem phiBasis_self [Finite ι] [DecidableEq ι] (B : Module.Basis ι F E) (j : ι) :
    phiBasis B (B j) = Pi.single j 1 := by
  ext i
  simp [phiBasis, Pi.single_apply, eq_comm]

/-- A nonzero element $\alpha \in E^\times$ has nonzero coordinate vector
$\phi_{\mathcal{B}}(\alpha) \neq 0$, hence Hamming weight
$w_H(\phi_{\mathcal{B}}(\alpha)) \ge 1$. -/
theorem one_le_hammingNorm_phiBasis [Fintype ι] [DecidableEq F]
    (B : Module.Basis ι F E) {α : E} (hα : α ≠ 0) :
    1 ≤ hammingNorm (phiBasis B α) := by
  have hne : phiBasis B α ≠ 0 := by
    intro h0
    exact hα ((phiBasis B).injective (h0.trans (map_zero _).symm))
  exact Nat.pos_iff_ne_zero.mpr (hammingNorm_ne_zero_iff.mpr hne)

/-- On a basis element $\alpha_j \in \mathcal{B}$, $w_H(\phi_{\mathcal{B}}(\alpha_j)) = 1$. -/
theorem hammingNorm_phiBasis_self [Fintype ι] [DecidableEq F]
    (B : Module.Basis ι F E) (j : ι) :
    hammingNorm (phiBasis B (B j)) = 1 := by
  classical
  rw [phiBasis_self]
  have hsupp :
      (Finset.univ.filter fun x : ι ↦ (Pi.single (M := fun _ ↦ F) j 1) x ≠ 0) = {j} := by
    ext x
    simp [Pi.single_apply, eq_comm]
  rw [hammingNorm, hsupp, Finset.card_singleton]

/-- Componentwise $F$-linear isomorphism
$\phi_{\mathcal{B}} : E^\kappa \simeq_F F^{\kappa \times \iota}$
defined by $\phi_{\mathcal{B}}(\bm{v})_{(j, i)} = \phi_{\mathcal{B}}(v_j)_i$
(`main.tex` line 193). -/
@[expose] def phiVecBasis [Finite ι] (B : Module.Basis ι F E) (κ : Type*) :
    (κ → E) ≃ₗ[F] (κ × ι → F) where
  toFun v p := phiBasis B (v p.1) p.2
  invFun w j := (phiBasis B).symm fun i ↦ w (j, i)
  map_add' u v := by
    ext ⟨j, i⟩
    simp [map_add]
  map_smul' c v := by
    ext ⟨j, i⟩
    simp [map_smul]
  left_inv v := by
    ext j
    simp only [LinearEquiv.symm_apply_apply]
  right_inv w := by
    ext ⟨j, i⟩
    simp only [LinearEquiv.apply_symm_apply]

/-- Entry formula for `phiVecBasis`. -/
@[simp, grind =]
theorem phiVecBasis_apply [Finite ι] (B : Module.Basis ι F E) (κ : Type*) (v : κ → E)
    (j : κ) (i : ι) :
    phiVecBasis B κ v (j, i) = phiBasis B (v j) i := rfl

/-- Inverse formula for `phiVecBasis`. -/
@[simp, grind =]
theorem phiVecBasis_symm_apply [Finite ι] (B : Module.Basis ι F E) (κ : Type*) (w : κ × ι → F)
    (j : κ) :
    (phiVecBasis B κ).symm w j = (phiBasis B).symm fun i ↦ w (j, i) := rfl

/-- Hamming weight of $\phi_{\mathcal{B}}(\bm{v})$ decomposes as the sum of Hamming weights of
each block $\phi_{\mathcal{B}}(v_j)$. -/
theorem hammingNorm_phiVecBasis [Fintype ι] [Fintype κ] [DecidableEq F]
    (B : Module.Basis ι F E) (v : κ → E) :
    hammingNorm (phiVecBasis B κ v) = ∑ j : κ, hammingNorm (phiBasis B (v j)) := by
  classical
  have hcard :
      (Finset.univ.filter fun p : κ × ι ↦ phiVecBasis B κ v p ≠ 0).card =
        (Finset.univ.biUnion fun j : κ ↦
          (Finset.univ.filter fun i : ι ↦ phiBasis B (v j) i ≠ 0).image (Prod.mk j)).card := by
    congr 1
    ext ⟨j, i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · intro h
      exact ⟨j, i, h, rfl⟩
    · rintro ⟨a, x, h, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact h
  rw [hammingNorm, hcard, Finset.card_biUnion]
  · simp only [hammingNorm, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  · intro j₁ _ j₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rintro _ ⟨i₁, -, rfl⟩ ⟨i₂, -, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

/-- The **expanded code** $\widehat{\mathcal{C}} = \phi_{\mathcal{B}}(\mathcal{C}) \subseteq
F^{\kappa \times \iota}$ of an $E$-linear code $\mathcal{C} \subseteq E^\kappa$ with respect to
an $F$-basis $\mathcal{B}$ of $E$ (`main.tex` lines 193, 230). -/
def expandedCode [Finite ι] (B : Module.Basis ι F E) (C : LinearCode E κ) :
    LinearCode F (κ × ι) :=
  (C.restrictScalars F).map (phiVecBasis B κ).toLinearMap

/-- Membership characterization for `expandedCode`:
$\bm{c} \in \widehat{\mathcal{C}} \iff \exists \bm{v} \in \mathcal{C},\
\phi_{\mathcal{B}}(\bm{v}) = \bm{c}$. -/
@[simp, grind =]
theorem mem_expandedCode_iff [Finite ι] (B : Module.Basis ι F E) (C : LinearCode E κ)
    (c : κ × ι → F) :
    c ∈ expandedCode B C ↔ ∃ v ∈ C, phiVecBasis B κ v = c :=
  Iff.rfl

/-- Applying `phiVecBasis B κ` to $\bm{v} \in \mathcal{C}$ produces a codeword of
`expandedCode B C`. -/
theorem phiVecBasis_mem_expandedCode [Finite ι] (B : Module.Basis ι F E) {C : LinearCode E κ}
    {v : κ → E} (hv : v ∈ C) :
    phiVecBasis B κ v ∈ expandedCode B C :=
  ⟨v, hv, rfl⟩

/-- Dimension of an expanded code: if $\dim_F E = m$ and $\dim_E \mathcal{C} = k$, then
$\dim_F(\phi_{\mathcal{B}}(\mathcal{C})) = m \cdot k$ (`main.tex` line 233). -/
theorem finrank_expandedCode [Fintype ι] (B : Module.Basis ι F E)
    (C : LinearCode E κ) :
    Module.finrank F (expandedCode B C) = Fintype.card ι * Module.finrank E C := by
  have h1 : Module.finrank F (expandedCode B C) = Module.finrank F (C.restrictScalars F) :=
    (Submodule.equivMapOfInjective (phiVecBasis B κ).toLinearMap
      (phiVecBasis B κ).injective (C.restrictScalars F)).finrank_eq.symm
  have h2 : Module.finrank F (C.restrictScalars F) = Module.finrank F E * Module.finrank E C :=
    (Module.finrank_mul_finrank F E C).symm
  rw [h1, h2, Module.finrank_eq_card_basis B]

end BasisExpansion

/-! ### 2. Matrix representation $\Phi_{\mathcal{B}}$ and block matrix expansion -/

section MatrixRepresentation

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι]

/-- The $F$-algebra homomorphism $\Phi_{\mathcal{B}} : E \toₐ[F] \mathcal{M}_{\iota, \iota}(F)$
representing multiplication by $\alpha \in E$ in the basis $\mathcal{B} = (\alpha_i)_{i \in \iota}$,
whose $i$-th row is $\phi_{\mathcal{B}}(\alpha \alpha_i)$ (`main.tex` lines 195–203). -/
@[expose] def phiMatBasis (B : Module.Basis ι F E) : E →ₐ[F] Matrix ι ι F where
  toFun α := Matrix.of fun i j ↦ phiBasis B (α * B i) j
  map_one' := by
    ext i j
    simp [Matrix.one_apply, Finsupp.single_apply]
  map_mul' α β := by
    ext i k
    simp only [Matrix.of_apply, Matrix.mul_apply]
    have hmul : α * β * B i = ∑ j : ι, phiBasis B (α * B i) j • (β * B j) := by
      have hdecomp : α * B i = ∑ j : ι, phiBasis B (α * B i) j • B j := by
        simp [phiBasis]
      calc α * β * B i
          = β * (α * B i) := by ring
        _ = β * ∑ j : ι, phiBasis B (α * B i) j • B j := congrArg (β * ·) hdecomp
        _ = ∑ j : ι, phiBasis B (α * B i) j • (β * B j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Algebra.mul_smul_comm]
    rw [hmul, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  map_zero' := by
    ext i j
    simp
  map_add' α β := by
    ext i j
    simp [add_mul, map_add]
  commutes' c := by
    ext i j
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Finsupp.single_apply]

/-- Entry formula $\Phi_{\mathcal{B}}(\alpha)_{i, j} = \phi_{\mathcal{B}}(\alpha \alpha_i)_j$. -/
@[simp, grind =]
theorem phiMatBasis_apply (B : Module.Basis ι F E) (α : E) (i j : ι) :
    phiMatBasis B α i j = phiBasis B (α * B i) j := rfl

/-- Row $i$ of $\Phi_{\mathcal{B}}(\alpha)$ is $\phi_{\mathcal{B}}(\alpha \alpha_i)$. -/
@[simp]
theorem row_phiMatBasis (B : Module.Basis ι F E) (α : E) (i : ι) :
    (phiMatBasis B α).row i = phiBasis B (α * B i) := rfl

/-- $\Phi_{\mathcal{B}}$ is injective (`main.tex` line 195). -/
theorem phiMatBasis_injective (B : Module.Basis ι F E) :
    Function.Injective (phiMatBasis B) := by
  have : Nonempty ι := B.index_nonempty
  exact RingHom.injective (phiMatBasis B).toRingHom

/-- For any $\alpha \neq 0$, $\Phi_{\mathcal{B}}(\alpha) \in GL_\iota(F)$ is invertible with
inverse $\Phi_{\mathcal{B}}(\alpha^{-1})$ (`main.tex` line 195). -/
theorem isUnit_phiMatBasis (B : Module.Basis ι F E) {α : E} (hα : α ≠ 0) :
    IsUnit (phiMatBasis B α) := by
  refine ⟨⟨phiMatBasis B α, phiMatBasis B α⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← map_mul, mul_inv_cancel₀ hα, map_one]
  · rw [← map_mul, inv_mul_cancel₀ hα, map_one]

/-- Uniqueness characterization of $\Phi_{\mathcal{B}}(\alpha)$ (`main.tex` line 195):
$M = \Phi_{\mathcal{B}}(\alpha)$ if and only if $\alpha \alpha_i = \sum_j M_{i, j} \alpha_j$
for every $i \in \iota$. -/
theorem eq_phiMatBasis_iff (B : Module.Basis ι F E) (α : E) (M : Matrix ι ι F) :
    M = phiMatBasis B α ↔ ∀ i : ι, α * B i = ∑ j : ι, M i j • B j := by
  constructor
  · rintro rfl i
    simp [phiBasis]
  · intro h
    ext i j
    rw [phiMatBasis_apply, h i, map_sum]
    simp [Pi.single_apply]

/-- Compatibility of $\phi_{\mathcal{B}}$ and $\Phi_{\mathcal{B}}$ with multiplication in $E$:
$\phi_{\mathcal{B}}(u \cdot \alpha) = \phi_{\mathcal{B}}(u) \, \Phi_{\mathcal{B}}(\alpha)$. -/
theorem phiBasis_mul_eq_vecMul_phiMatBasis (B : Module.Basis ι F E) (u α : E) :
    phiBasis B (u * α) = phiBasis B u ᵥ* phiMatBasis B α := by
  have hu : u = ∑ i : ι, phiBasis B u i • B i := by
    simp [phiBasis]
  have hua : u * α = ∑ i : ι, phiBasis B u i • (α * B i) := by
    calc u * α
        = (∑ i : ι, phiBasis B u i • B i) * α := by rw [← hu]
      _ = ∑ i : ι, (phiBasis B u i • B i) * α := Finset.sum_mul _ _ _
      _ = ∑ i : ι, phiBasis B u i • (α * B i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_mul_assoc, mul_comm]
  ext j
  rw [hua, map_sum, Matrix.vecMul_apply, dotProduct]
  simp

/-- Matrix expansion $\Phi_{\mathcal{B}}(M) \in
\mathcal{M}_{\rho \times \iota, \kappa \times \iota}(F)$
obtained by replacing each entry $M_{r, c} \in E$ with the $\iota \times \iota$ block
$\Phi_{\mathcal{B}}(M_{r, c})$ (`main.tex` line 204). -/
@[expose] def phiMatMatBasis {ρ κ : Type*} (B : Module.Basis ι F E) (M : Matrix ρ κ E) :
    Matrix (ρ × ι) (κ × ι) F :=
  Matrix.of fun p q ↦ phiMatBasis B (M p.1 q.1) p.2 q.2

/-- Block-entry formula for `phiMatMatBasis`. -/
@[simp, grind =]
theorem phiMatMatBasis_apply {ρ κ : Type*} (B : Module.Basis ι F E) (M : Matrix ρ κ E)
    (r : ρ) (i : ι) (c : κ) (j : ι) :
    phiMatMatBasis B M (r, i) (c, j) = phiMatBasis B (M r c) i j := rfl

/-- Row $(r, i)$ of $\Phi_{\mathcal{B}}(M)$ is
$\phi_{\mathcal{B}}(\alpha_i \cdot \mathrm{row}_r(M))$ (`main.tex` line 245). -/
@[simp]
theorem row_phiMatMatBasis {ρ κ : Type*} (B : Module.Basis ι F E) (M : Matrix ρ κ E)
    (r : ρ) (i : ι) :
    (phiMatMatBasis B M).row (r, i) = phiVecBasis B κ (B i • M.row r) := by
  ext ⟨c, j⟩
  simp [phiMatMatBasis_apply, phiVecBasis_apply, phiMatBasis_apply, mul_comm]

/-- Fundamental block vector-matrix multiplication identity:
$\phi_{\mathcal{B}}(\bm{a} M) = \phi_{\mathcal{B}}(\bm{a}) \Phi_{\mathcal{B}}(M)$. -/
theorem phiVecBasis_vecMul_eq_vecMul_phiMatMatBasis {ρ κ : Type*} [Fintype ρ]
    (B : Module.Basis ι F E) (a : ρ → E) (M : Matrix ρ κ E) :
    phiVecBasis B κ (a ᵥ* M) = phiVecBasis B ρ a ᵥ* phiMatMatBasis B M := by
  ext ⟨c, j⟩
  rw [phiVecBasis_apply, Matrix.vecMul_apply, dotProduct, map_sum]
  simp only [Finset.sum_apply, phiBasis_mul_eq_vecMul_phiMatBasis,
    Matrix.vecMul_apply, dotProduct, Matrix.col_apply]
  rw [Fintype.sum_prod_type]
  symm
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [phiVecBasis_apply, phiMatMatBasis_apply, phiMatBasis_apply]

/-- Block matrix multiplication compatibility:
$\Phi_{\mathcal{B}}(A B) = \Phi_{\mathcal{B}}(A) \Phi_{\mathcal{B}}(B)$. -/
theorem phiMatMatBasis_mul {ρ σ κ : Type*} [Fintype σ]
    (B : Module.Basis ι F E) (A : Matrix ρ σ E) (M : Matrix σ κ E) :
    phiMatMatBasis B (A * M) = phiMatMatBasis B A * phiMatMatBasis B M := by
  ext ⟨r, i⟩ ⟨c, j⟩
  simp only [phiMatMatBasis_apply, Matrix.mul_apply, map_sum, Matrix.sum_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmul : A r s * M s c * B i = (A r s * B i) * M s c := by ring
  rw [phiMatBasis_apply, hmul, phiBasis_mul_eq_vecMul_phiMatBasis,
    Matrix.vecMul_apply, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [phiMatBasis_apply]

/-- Block transpose compatibility:
$\Phi_{\mathcal{B}}(M^T)^T$ has entries $\Phi_{\mathcal{B}}(M_{r, c})_{j, i}$ at
$((r, i), (c, j))$. -/
theorem transpose_phiMatMatBasis_transpose_apply {ρ κ : Type*}
    (B : Module.Basis ι F E) (M : Matrix ρ κ E) (r : ρ) (i : ι) (c : κ) (j : ι) :
    (phiMatMatBasis B Mᵀ)ᵀ (r, i) (c, j) = phiMatBasis B (M r c) j i := rfl

end MatrixRepresentation

/-! ### 3. Theorem 8 and Remark 2: Trace dual basis -/

section TraceDual

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E] [Finite ι] [DecidableEq ι]

/-- **Theorem 8 (`main.tex` line 208)**:
The trace dual basis $\mathcal{B}^* = (\alpha_1^*, \dots, \alpha_m^*)$ (`Module.Basis.traceDual`)
satisfies $\mathrm{Tr}_{E/F}(\alpha_i \alpha_j^*) = \delta_{ij}$. -/
theorem traceDualBasis_orthogonality (B : Module.Basis ι F E) (i j : ι) :
    Algebra.trace F E (B i * B.traceDual j) = if i = j then 1 else 0 := by
  have h := (Module.Basis.traceDual_eq_iff (b := B)).mp rfl j i
  simp only [Algebra.traceForm_apply, mul_comm] at h ⊢
  exact h

/-- **Theorem 8 & Remark 2 (`main.tex` lines 208–221)**:
For any $F$-basis $\mathcal{B}$ of $E$, there exists a unique $F$-basis $\mathcal{B}^*$ of $E$
satisfying $\mathrm{Tr}_{E/F}(\alpha_i \alpha_j^*) = \delta_{ij}$. -/
theorem existsUnique_traceDualBasis (B : Module.Basis ι F E) :
    ∃! B' : Module.Basis ι F E,
      ∀ i j : ι, Algebra.trace F E (B i * B' j) = if i = j then 1 else 0 := by
  refine ⟨B.traceDual, traceDualBasis_orthogonality B, fun B' hB' ↦ ?_⟩
  have hfn : (⇑B.traceDual : ι → E) = ⇑B' := by
    rw [Module.Basis.traceDual_eq_iff]
    intro j i
    simpa [Algebra.traceForm_apply, mul_comm] using hB' i j
  exact DFunLike.ext B' B.traceDual fun j ↦ (congrFun hfn j).symm

/-- **Remark 2 (`main.tex` line 225)**:
Every element $\alpha \in E$ has coordinate expansion
$\phi_{\mathcal{B}}(\alpha)_j = \mathrm{Tr}_{E/F}(\alpha \alpha_j^*)$ with respect to the dual
basis $\mathcal{B}^*$. -/
theorem phiBasis_apply_eq_trace_mul_traceDual (B : Module.Basis ι F E) (α : E) (j : ι) :
    phiBasis B α j = Algebra.trace F E (α * B.traceDual j) := by
  have h := Module.Basis.traceDual_repr_apply (b := B.traceDual) α j
  rw [Module.Basis.traceDual_traceDual] at h
  simpa [phiBasis, Algebra.traceForm_apply] using h

end TraceDual

/-! ### 4. Expanded Gabidulin codes, Proposition 2, and
Proposition 3 -/

section ExpandedGabidulin

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]

/-- **Definition (Expanded Gabidulin codes, `main.tex` line 229)**:
For an $[n, k]$ Gabidulin code $\mathcal{G} = \mathrm{Gab}_{n, k}(\bm{g}) \subseteq
E^{\mathrm{Fin}\ n}$ and an $F$-basis $\mathcal{B}$ of $E$, the expanded Gabidulin code
$\widehat{\mathcal{G}}$ is $\phi_{\mathcal{B}}(\mathcal{G}) \subseteq
F^{\mathrm{Fin}\ n \times \iota}$. -/
@[expose] def expandedGabidulinCode [Fintype F] [Finite ι] (B : Module.Basis ι F E) {n : ℕ} (k : ℕ)
    (g : Fin n → E) :
    LinearCode F (Fin n × ι) :=
  expandedCode B (gabidulinCode F k g)

/-- Definitional unfolding of `expandedGabidulinCode`. -/
theorem expandedGabidulinCode_def [Fintype F] [Finite ι] (B : Module.Basis ι F E) {n : ℕ} (k : ℕ)
    (g : Fin n → E) :
    expandedGabidulinCode B k g = expandedCode B (gabidulinCode F k g) := rfl

/-- An expanded $[n, k]$ Gabidulin code over a basis of size $m = |\iota|$ has $F$-dimension
$km$ (`main.tex` line 233). -/
theorem finrank_expandedGabidulinCode [Fintype F] [Fintype ι] (B : Module.Basis ι F E)
    {n k : ℕ} {g : Fin n → E} (hg : rankWeight F g = n) (hkn : k ≤ n) :
    Module.finrank F (expandedGabidulinCode B k g) = k * Fintype.card ι := by
  rw [expandedGabidulinCode_def, finrank_expandedCode, finrank_gabidulinCode F hg hkn, mul_comm]

/-- **Proposition 2(1) (`main.tex` line 237)**:
If $G \in \mathcal{M}_{\rho, \kappa}(E)$ is a generator matrix of $\mathcal{C}$, then the
normal matrix $\widehat{G} = \Phi_{\mathcal{B}}(G)$ is a generator matrix of
$\widehat{\mathcal{C}} = \phi_{\mathcal{B}}(\mathcal{C})$. -/
theorem isGeneratorMatrix_phiMatMatBasis {ρ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    (B : Module.Basis ι F E) {C : LinearCode E κ} {G : Matrix ρ κ E}
    (hG : C.IsGeneratorMatrix G) :
    (expandedCode B C).IsGeneratorMatrix (phiMatMatBasis B G) := by
  classical
  rw [LinearCode.isGeneratorMatrix_iff_forall] at hG ⊢
  constructor
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := (mem_expandedCode_iff B C c).mp hc
    obtain ⟨a, rfl⟩ := hG.1 v hv
    exact ⟨phiVecBasis B ρ a, (phiVecBasis_vecMul_eq_vecMul_phiMatMatBasis B a G).symm⟩
  · intro b
    rw [← (phiVecBasis B ρ).apply_symm_apply b, ← phiVecBasis_vecMul_eq_vecMul_phiMatMatBasis]
    exact phiVecBasis_mem_expandedCode B (hG.2 ((phiVecBasis B ρ).symm b))

/-- If the rows of $G$ are $E$-linearly independent, then the rows of
$\widehat{G} = \Phi_{\mathcal{B}}(G)$ are $F$-linearly independent. -/
theorem linearIndependent_row_phiMatMatBasis {ρ κ : Type*} [Fintype ι] [DecidableEq ι] [Finite ρ]
    (B : Module.Basis ι F E) {G : Matrix ρ κ E} (hli : LinearIndependent E G.row) :
    LinearIndependent F (phiMatMatBasis B G).row := by
  classical
  let instRho := Fintype.ofFinite ρ
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro b hb
  have hvec : b ᵥ* phiMatMatBasis B G = 0 := by
    rw [Matrix.vecMul_eq_sum]
    exact hb
  rw [← (phiVecBasis B ρ).apply_symm_apply b, ← phiVecBasis_vecMul_eq_vecMul_phiMatMatBasis] at hvec
  have hzero : (phiVecBasis B ρ).symm b ᵥ* G = 0 :=
    (phiVecBasis B κ).injective (hvec.trans (map_zero _).symm)
  rw [Matrix.vecMul_eq_sum] at hzero
  have ha := hli ((phiVecBasis B ρ).symm b) hzero
  intro ⟨r, i⟩
  have hr : (phiVecBasis B ρ).symm b r = 0 := ha r
  have hri : b (r, i) = phiBasis B ((phiVecBasis B ρ).symm b r) i := by
    simp [phiBasis, Finsupp.single_apply]
  rw [hr, map_zero, Pi.zero_apply] at hri
  exact hri

/-- **Proposition 2(2) (`main.tex` line 250)**:
If $H \in \mathcal{M}_{\sigma, \kappa}(E)$ is a parity-check matrix of $\mathcal{C}$, then
$\widehat{H} = \Phi_{\mathcal{B}}(H^T)^T$ is a parity-check matrix of
$\widehat{\mathcal{C}} = \phi_{\mathcal{B}}(\mathcal{C})$. -/
theorem isParityCheckMatrix_phiMatMatBasis {σ κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite σ] [Fintype κ]
    (B : Module.Basis ι F E) {C : LinearCode E κ} {H : Matrix σ κ E}
    (hH : C.IsParityCheckMatrix H) :
    (expandedCode B C).IsParityCheckMatrix (phiMatMatBasis B Hᵀ)ᵀ := by
  classical
  let instSig := Fintype.ofFinite σ
  rw [LinearCode.isParityCheckMatrix_iff_mem] at hH ⊢
  intro c
  rw [mem_expandedCode_iff]
  have hsyndrome : ∀ v : κ → E,
      (phiMatMatBasis B Hᵀ)ᵀ *ᵥ phiVecBasis B κ v = phiVecBasis B σ (H *ᵥ v) := by
    intro v
    rw [Matrix.mulVec_transpose, ← Matrix.vecMul_transpose]
    exact (phiVecBasis_vecMul_eq_vecMul_phiMatMatBasis B v Hᵀ).symm
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hsyndrome, (hH v).mp hv, map_zero]
  · intro h0
    refine ⟨(phiVecBasis B κ).symm c, (hH _).mpr ?_, (phiVecBasis B κ).apply_symm_apply c⟩
    apply (phiVecBasis B σ).injective
    rw [← hsyndrome, (phiVecBasis B κ).apply_symm_apply, h0, map_zero]

/-- **Proposition 3, lower bound (`main.tex` line 261)**:
For any $[n, k]$ Gabidulin code $\mathcal{G}$ ($1 \le k \le n$, $w_R(\bm{g}) = n$) and any
$F$-basis $\mathcal{B}$ of $E$, $n - k + 1 \le d_H(\widehat{\mathcal{G}})$. -/
theorem card_sub_add_one_le_hammingMinDist_expandedGabidulinCode [Fintype F] [Fintype ι]
    [DecidableEq F] (B : Module.Basis ι F E) {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    n - k + 1 ≤
      (expandedGabidulinCode B k g : Set (Fin n × ι → F)).hammingMinDist := by
  classical
  have hne_G : gabidulinCode F k g ≠ ⊥ := gabidulinCode_ne_bot F hg hk hkn
  have hne_hat : (expandedGabidulinCode B k g).toAddSubgroup ≠ ⊥ := by
    intro hbot
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_G
    have hmem : phiVecBasis B (Fin n) v ∈ (expandedGabidulinCode B k g).toAddSubgroup :=
      phiVecBasis_mem_expandedCode B hv
    rw [hbot] at hmem
    exact hv0 ((phiVecBasis B (Fin n)).injective (hmem.trans (map_zero _).symm))
  obtain ⟨c, hc, hc0, hwt⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist
      (E := (expandedGabidulinCode B k g).toAddSubgroup) hne_hat
  have hc' : c ∈ expandedGabidulinCode B k g := hc
  rw [Submodule.coe_toAddSubgroup] at hwt
  obtain ⟨u, hu, rfl⟩ := (mem_expandedCode_iff B _ c).mp hc'
  have hu0 : u ≠ 0 := fun h0 ↦ hc0 (by simp [h0])
  have hmds := hammingMinDist_gabidulinCode F hg hk hkn
  have hu_wt : n - k + 1 ≤ hammingNorm u := by
    rw [← hmds]
    exact Set.hammingMinDist_le_hammingNorm (gabidulinCode F k g).zero_mem hu hu0
  have hle : hammingNorm u ≤ hammingNorm (phiVecBasis B (Fin n) u) := by
    rw [hammingNorm_phiVecBasis, hammingNorm]
    calc (Finset.univ.filter fun j : Fin n ↦ u j ≠ 0).card
        = ∑ _j ∈ Finset.univ.filter fun j : Fin n ↦ u j ≠ 0, 1 := by simp
      _ ≤ ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ u j ≠ 0, hammingNorm (phiBasis B (u j)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        exact one_le_hammingNorm_phiBasis B hj.2
      _ ≤ ∑ j : Fin n, hammingNorm (phiBasis B (u j)) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [← hwt]
  exact hu_wt.trans hle

/-- **Proposition 3, upper bound (`main.tex` line 261)**:
For any $[n, k]$ Gabidulin code $\mathcal{G}$ ($1 \le k \le n$, $w_R(\bm{g}) = n$) and any
$F$-basis $\mathcal{B}$ of $E$ of size $m = |\iota|$,
$d_H(\widehat{\mathcal{G}}) \le m(n - k) + 1$. -/
theorem hammingMinDist_expandedGabidulinCode_le [Fintype F] [Fintype ι] [DecidableEq F]
    (B : Module.Basis ι F E) {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (expandedGabidulinCode B k g : Set (Fin n × ι → F)).hammingMinDist ≤
      Fintype.card ι * (n - k) + 1 := by
  have hne : expandedGabidulinCode B k g ≠ ⊥ := by
    intro hbot
    have hdim := finrank_expandedGabidulinCode B hg hkn
    rw [hbot, finrank_bot] at hdim
    have hm : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr B.index_nonempty
    nlinarith
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hne
  rw [finrank_expandedGabidulinCode B hg hkn, Fintype.card_prod, Fintype.card_fin] at hsing
  have hmul : k * Fintype.card ι + Fintype.card ι * (n - k) = n * Fintype.card ι := by
    calc k * Fintype.card ι + Fintype.card ι * (n - k)
        = Fintype.card ι * (k + (n - k)) := by ring
      _ = Fintype.card ι * n := by congr 1; omega
      _ = n * Fintype.card ι := mul_comm _ _
  omega

/-- **Proposition 3, attainment (`main.tex` line 268)**:
If $\bm{v} \in \mathrm{Gab}_{n, k}(\bm{g})$ has $w_H(\bm{v}) = n - k + 1$ and every nonzero
coordinate of $\bm{v}$ lies in the basis $\mathcal{B}$,
then $d_H(\widehat{\mathcal{G}}) = n - k + 1$. -/
theorem hammingMinDist_expandedGabidulinCode_eq_of_subset [Fintype F] [Fintype ι]
    [DecidableEq F] [DecidableEq E] (B : Module.Basis ι F E) {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {v : Fin n → E} (hv : v ∈ gabidulinCode F k g) (hwt : hammingNorm v = n - k + 1)
    (hsub : ∀ j : Fin n, v j ≠ 0 → ∃ i : ι, v j = B i) :
    (expandedGabidulinCode B k g : Set (Fin n × ι → F)).hammingMinDist = n - k + 1 := by
  classical
  apply le_antisymm _ (card_sub_add_one_le_hammingMinDist_expandedGabidulinCode B hg hk hkn)
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hwt
    omega
  have hc_ne : phiVecBasis B (Fin n) v ≠ 0 := by
    intro h0
    exact hv_ne ((phiVecBasis B (Fin n)).injective (h0.trans (map_zero _).symm))
  have hc_wt : hammingNorm (phiVecBasis B (Fin n) v) = n - k + 1 := by
    rw [hammingNorm_phiVecBasis]
    have hsum : ∑ j : Fin n, hammingNorm (phiBasis B (v j)) =
        ∑ _j ∈ Finset.univ.filter fun j : Fin n ↦ v j ≠ 0, 1 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin n ↦ v j ≠ 0) Finset.univ)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        obtain ⟨i, hi⟩ := hsub j hj.2
        rw [hi, hammingNorm_phiBasis_self]
      · intro j _ hj
        rw [Finset.mem_filter, not_and, not_not] at hj
        simp [hj (Finset.mem_univ j)]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
    exact hwt
  rw [← hc_wt]
  exact Set.hammingMinDist_le_hammingNorm (expandedGabidulinCode B k g).zero_mem
    (phiVecBasis_mem_expandedCode B hv) hc_ne

/-- **Proposition 3, existential attainment (`main.tex` line 262)**:
For any $[n, k]$ Gabidulin code $\mathcal{G}$ ($1 \le k \le n \le \dim_F E$, $w_R(\bm{g}) = n$),
there exists an $F$-basis $\mathcal{B}$ of $E$ such that
$d_H(\widehat{\mathcal{G}}) = n - k + 1$. -/
theorem exists_basis_hammingMinDist_expandedGabidulinCode_eq [Fintype F] [DecidableEq F]
    [FiniteDimensional F E] {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ B : Module.Basis (Fin (Module.finrank F E)) F E,
      (expandedGabidulinCode B k g : Set (Fin n × Fin (Module.finrank F E) → F)).hammingMinDist =
        n - k + 1 := by
  classical
  have hG_ne : (gabidulinCode F k g).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hne := gabidulinCode_ne_bot F hg hk hkn
    exact hne (Submodule.toAddSubgroup_injective hbot)
  obtain ⟨v, hv, hv_ne, hwt_v⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := (gabidulinCode F k g).toAddSubgroup) hG_ne
  have hv' : v ∈ gabidulinCode F k g := hv
  rw [Submodule.coe_toAddSubgroup, hammingMinDist_gabidulinCode F hg hk hkn] at hwt_v
  have hmds_G := isMRD_gabidulinCode F hg hk hkn
  have hpair := hmds_G.rankWeight_and_hammingNorm_eq_of_hammingNorm_eq_minDist F hv' hv_ne
    (by rw [hammingMinDist_gabidulinCode F hg hk hkn, hwt_v])
  rw [finrank_gabidulinCode F hg hkn, Fintype.card_fin] at hpair
  let supp : Finset (Fin n) := Finset.univ.filter fun j ↦ v j ≠ 0
  have hsupp_card : supp.card = n - k + 1 := hpair.2
  have hv_inj : Set.InjOn v supp := by
    intro j₁ hj₁ j₂ hj₂ hEq
    by_contra hne
    have hspan_le : rankSupport F v ≤
        Submodule.span F (v '' ((supp.erase j₂ : Finset (Fin n)) : Set (Fin n))) := by
      rw [rankSupport_eq_span_image_support, Submodule.span_le]
      rintro _ ⟨j, hj_supp, rfl⟩
      have hj_mem : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_supp⟩
      by_cases hj2 : j = j₂
      · subst hj2
        rw [← hEq]
        exact Submodule.subset_span
          ⟨j₁, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hj₁⟩), rfl⟩
      · exact Submodule.subset_span
          ⟨j, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hj2, hj_mem⟩), rfl⟩
    have himg_eq : (v '' ((supp.erase j₂ : Finset (Fin n)) : Set (Fin n))).toFinset =
        (supp.erase j₂).image v := by
      ext x
      simp only [Set.mem_toFinset, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
        Finset.mem_image]
    have hdim_le : rankWeight F v ≤ (supp.erase j₂).card := by
      rw [rankWeight_def]
      refine (Submodule.finrank_mono hspan_le).trans ((finrank_span_le_card _).trans ?_)
      rw [himg_eq]
      exact Finset.card_image_le
    have herase : (supp.erase j₂).card = n - k := by
      rw [Finset.card_erase_of_mem hj₂, hsupp_card]
      omega
    omega
  let u : supp → E := fun j ↦ v j.1
  have hrange_u : Set.range u = v '' Function.support v := by
    ext x
    simp [u, supp, Function.mem_support]
  have hspan_u : Submodule.span F (Set.range u) = rankSupport F v := by
    rw [hrange_u, ← rankSupport_eq_span_image_support]
  have hli_u : LinearIndependent F u := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe, hsupp_card, Set.finrank,
      hspan_u, ← rankWeight_def, hpair.1]
  have hli_set : LinearIndepOn F id (Set.range u) :=
    (linearIndepOn_id_range_iff hli_u.injective).mpr hli_u
  let B_ext := Module.Basis.extend hli_set
  have hfin_ext : Finite _ :=
    Module.Basis.finite_index_of_rank_lt_aleph0 B_ext (Module.rank_lt_aleph0 F E)
  let instFin : Fintype _ := @Fintype.ofFinite _ hfin_ext
  have hcard_ext : @Fintype.card _ instFin = Module.finrank F E :=
    (@Module.finrank_eq_card_basis _ _ _ _ _ _ _ instFin B_ext).symm
  let B : Module.Basis (Fin (Module.finrank F E)) F E :=
    B_ext.reindex (@Fintype.equivFinOfCardEq _ instFin _ hcard_ext)
  refine ⟨B, hammingMinDist_expandedGabidulinCode_eq_of_subset B hg hk hkn hv' hwt_v ?_⟩
  intro j hj
  have hj_mem : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hv_mem : v j ∈ hli_set.extend (Set.subset_univ _) :=
    Module.Basis.subset_extend hli_set ⟨⟨j, hj_mem⟩, rfl⟩
  refine ⟨@Fintype.equivFinOfCardEq _ instFin _ hcard_ext ⟨v j, hv_mem⟩, ?_⟩
  dsimp [B]
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.extend_apply_self]

end ExpandedGabidulin

/-! ### 5. Section 3.2: Decoding expanded Gabidulin codes -/

section ExpandedDecoding

/-- **Section 3.2 (`main.tex` line 274)**:
The $n \times m$ error matrix $E \in \mathcal{M}_{n, \iota}(F)$ corresponding to an error vector
$\bm{e} \in F^{\mathrm{Fin}\ n \times \iota}$, whose $j$-th row is
$\bm{e}_j = (e_{(j, i)})_{i \in \iota}$. -/
@[expose] def errorMatrix {F ι : Type*} {n : ℕ} (e : Fin n × ι → F) : Matrix (Fin n) ι F :=
  Matrix.of fun j i ↦ e (j, i)

/-- Entry formula for `errorMatrix`. -/
@[simp, grind =]
theorem errorMatrix_apply {F ι : Type*} {n : ℕ} (e : Fin n × ι → F) (j : Fin n) (i : ι) :
    errorMatrix e j i = e (j, i) := rfl

/-- Linearity of `errorMatrix` under subtraction. -/
theorem errorMatrix_sub {F ι : Type*} [Sub F] {n : ℕ} (e₁ e₂ : Fin n × ι → F) :
    errorMatrix (e₁ - e₂) = errorMatrix e₁ - errorMatrix e₂ := rfl

/-- **Section 3.2 (`main.tex` line 275)**:
The **decodable condition** $\mathrm{Rank}(E) \le \lfloor \frac{n - k}{2} \rfloor$ for an error
vector $\bm{e} \in F^{\mathrm{Fin}\ n \times \iota}$ with corresponding error matrix $E$. -/
def IsDecodableExpandedError {F ι : Type*} [Field F] [Fintype ι] (k n : ℕ)
    (e : Fin n × ι → F) : Prop :=
  (errorMatrix e).rank ≤ (n - k) / 2

/-- Definitional unfolding of `IsDecodableExpandedError`. -/
@[simp, grind =]
theorem isDecodableExpandedError_iff {F ι : Type*} [Field F] [Fintype ι] (k n : ℕ)
    (e : Fin n × ι → F) :
    IsDecodableExpandedError k n e ↔ (errorMatrix e).rank ≤ (n - k) / 2 := Iff.rfl

/-- **Section 3.2 (`main.tex` line 282)**:
For $\bm{e}^* = \phi_{\mathcal{B}}^{-1}(\bm{e}) \in E^{\mathrm{Fin}\ n}$ (so
$e^*_j = \sum_{i \in \iota} e_{j, i} \alpha_i$), the rank weight of $\bm{e}^*$ over $F$ equals
the matrix rank of $E$: $w_R(\bm{e}^*) = \mathrm{Rank}(E)$. -/
theorem rankWeight_phiVecBasis_symm_eq_rank {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (B : Module.Basis ι F E) {n : ℕ} (e : Fin n × ι → F) :
    rankWeight F ((phiVecBasis B (Fin n)).symm e) = (errorMatrix e).rank := by
  let L : (ι → F) →ₗ[F] E := (phiBasis B).symm.toLinearMap
  have hsupp : rankSupport F ((phiVecBasis B (Fin n)).symm e) =
      (Submodule.span F (Set.range (errorMatrix e).row)).map L := by
    rw [rankSupport_def, Submodule.map_span, ← Set.range_comp]
    rfl
  have hfin : Module.finrank F (rankSupport F ((phiVecBasis B (Fin n)).symm e)) =
      Module.finrank F (Submodule.span F (Set.range (errorMatrix e).row)) := by
    rw [hsupp]
    exact LinearEquiv.finrank_map_eq (phiBasis B).symm _
  rw [rankWeight_def, hfin, ← Matrix.generatedBy_eq_span_rows, Matrix.finrank_generatedBy]

/-- **Section 3.2 (`main.tex` line 280)**:
If $\widehat{H} = \Phi_{\mathcal{B}}(H^T)^T$ is the expanded parity-check matrix and
$\bm{y} = \bm{c} + \bm{e}$ with $\bm{c} \in \widehat{\mathcal{C}}$ (where $H$ is a parity-check
matrix of $\mathcal{C}$), then
$\widehat{H} *ᵥ \bm{y} = \widehat{H} *ᵥ \bm{e} = \phi_{\mathcal{B}}(H *ᵥ \bm{e}^*)$ where
$\bm{e}^* = \phi_{\mathcal{B}}^{-1}(\bm{e})$. -/
theorem expanded_syndrome_eq_phiVecBasis {F E ι σ κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] [Finite σ] [Fintype κ] (B : Module.Basis ι F E)
    {C : LinearCode E κ} {H : Matrix σ κ E} (hH : C.IsParityCheckMatrix H) {c e : κ × ι → F}
    (hc : c ∈ expandedCode B C) :
    (phiMatMatBasis B Hᵀ)ᵀ *ᵥ (c + e) =
      phiVecBasis B σ (H *ᵥ (phiVecBasis B κ).symm e) := by
  classical
  let instSig := Fintype.ofFinite σ
  have hHhat := isParityCheckMatrix_phiMatMatBasis B hH
  rw [LinearCode.isParityCheckMatrix_iff_mem] at hHhat
  rw [Matrix.mulVec_add, (hHhat c).mp hc, zero_add]
  have h1 := phiVecBasis_vecMul_eq_vecMul_phiMatMatBasis B ((phiVecBasis B κ).symm e) Hᵀ
  rw [Matrix.vecMul_transpose, ← Matrix.mulVec_transpose,
    (phiVecBasis B κ).apply_symm_apply] at h1
  exact h1.symm

/-- **Section 3.2 (`main.tex` lines 274–283)**:
Unique decoding of an expanded Gabidulin code
$\widehat{\mathcal{G}} = \phi_{\mathcal{B}}(\mathcal{G})$
for all error vectors $\bm{e}$ satisfying the decodable condition
$\mathrm{Rank}(E) \le \lfloor \frac{n - k}{2} \rfloor$: if $\bm{c}_1 + \bm{e}_1 =
\bm{c}_2 + \bm{e}_2$ with $\bm{c}_1, \bm{c}_2 \in \widehat{\mathcal{G}}$ and both $\bm{e}_1,
\bm{e}_2$ decodable, then $\bm{e}_1 = \bm{e}_2$ and $\bm{c}_1 = \bm{c}_2$. -/
theorem expandedGabidulin_unique_decoding {F E ι : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Fintype ι] (B : Module.Basis ι F E) {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hkn : k ≤ n)
    {c₁ c₂ e₁ e₂ : Fin n × ι → F}
    (hc₁ : c₁ ∈ expandedGabidulinCode B k g) (hc₂ : c₂ ∈ expandedGabidulinCode B k g)
    (he₁ : IsDecodableExpandedError k n e₁) (he₂ : IsDecodableExpandedError k n e₂)
    (hy : c₁ + e₁ = c₂ + e₂) :
    e₁ = e₂ ∧ c₁ = c₂ := by
  obtain ⟨u₁, hu₁, rfl⟩ := (mem_expandedCode_iff B _ c₁).mp hc₁
  obtain ⟨u₂, hu₂, rfl⟩ := (mem_expandedCode_iff B _ c₂).mp hc₂
  let e₁' := (phiVecBasis B (Fin n)).symm e₁
  let e₂' := (phiVecBasis B (Fin n)).symm e₂
  have hrk₁ : rankWeight F e₁' ≤ (n - k) / 2 := by
    rw [rankWeight_phiVecBasis_symm_eq_rank]
    exact he₁
  have hrk₂ : rankWeight F e₂' ≤ (n - k) / 2 := by
    rw [rankWeight_phiVecBasis_symm_eq_rank]
    exact he₂
  have hy' : u₁ + e₁' = u₂ + e₂' := by
    apply (phiVecBasis B (Fin n)).injective
    rw [map_add, map_add]
    simpa [e₁', e₂'] using hy
  obtain ⟨he_eq, hu_eq⟩ := gabidulin_unique_rank_decoding F hg hkn hu₁ hu₂ hrk₁ hrk₂ hy'
  refine ⟨?_, congrArg (phiVecBasis B (Fin n)) hu_eq⟩
  calc e₁
      = phiVecBasis B (Fin n) e₁' := ((phiVecBasis B (Fin n)).apply_symm_apply e₁).symm
    _ = phiVecBasis B (Fin n) e₂' := congrArg (phiVecBasis B (Fin n)) he_eq
    _ = e₂ := (phiVecBasis B (Fin n)).apply_symm_apply e₂

/-- Syndrome-decoding version for expanded Gabidulin codes (`main.tex` lines 278–283):
given $\bm{y} = \bm{c} + \bm{e}$ with $\bm{c} \in \widehat{\mathcal{G}}$ and
$\mathrm{Rank}(E) \le \lfloor \frac{n - k}{2} \rfloor$, $\bm{e}^* = \phi_{\mathcal{B}}^{-1}(\bm{e})$
is the unique vector in $E^{\mathrm{Fin}\ n}$ of rank weight $\le \lfloor \frac{n - k}{2} \rfloor$
with syndrome $H *ᵥ \bm{e}^* = \phi_{\mathcal{B}}^{-1}(\widehat{H} *ᵥ \bm{y})$, and
$\bm{e} = \phi_{\mathcal{B}}(\bm{e}^*)$, $\bm{c} = \bm{y} - \bm{e}$. -/
theorem expandedGabidulin_syndrome_decoding_recovery {F E ι σ : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] [Finite σ]
    (B : Module.Basis ι F E) {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hkn : k ≤ n)
    {H : Matrix σ (Fin n) E} (hH : (gabidulinCode F k g).IsParityCheckMatrix H)
    {c e y : Fin n × ι → F} (hc : c ∈ expandedGabidulinCode B k g)
    (he : IsDecodableExpandedError k n e) (hy : y = c + e) :
    let eStar := (phiVecBasis B (Fin n)).symm e
    rankWeight F eStar ≤ (n - k) / 2 ∧
      H *ᵥ eStar = (phiVecBasis B σ).symm ((phiMatMatBasis B Hᵀ)ᵀ *ᵥ y) ∧
      (∀ w : Fin n → E, rankWeight F w ≤ (n - k) / 2 →
        H *ᵥ w = (phiVecBasis B σ).symm ((phiMatMatBasis B Hᵀ)ᵀ *ᵥ y) → w = eStar) ∧
      phiVecBasis B (Fin n) eStar = e ∧
      y - phiVecBasis B (Fin n) eStar = c := by
  intro eStar
  have hrk : rankWeight F eStar ≤ (n - k) / 2 := by
    rw [rankWeight_phiVecBasis_symm_eq_rank]
    exact he
  have hsyn : H *ᵥ eStar = (phiVecBasis B σ).symm ((phiMatMatBasis B Hᵀ)ᵀ *ᵥ y) := by
    rw [hy, expanded_syndrome_eq_phiVecBasis B hH hc, LinearEquiv.symm_apply_apply]
  refine ⟨hrk, hsyn, ?_, (phiVecBasis B (Fin n)).apply_symm_apply e, ?_⟩
  · intro w hw hwsyn
    exact gabidulin_unique_syndrome_decoding F hg hkn hH hw hrk (hwsyn.trans hsyn.symm)
  · rw [(phiVecBasis B (Fin n)).apply_symm_apply, hy, add_sub_cancel_right]

end ExpandedDecoding

end Papers.arxiv_2107_01610

end
